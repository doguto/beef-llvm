// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for ELF
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

struct BlockSectionRange
{
	public MBBSectionID mSection;
	public MCSymbol mBegin;
	public MCSymbol mEnd;

	public this(MBBSectionID section, MCSymbol begin, MCSymbol end)
	{
		mSection = section;
		mBegin = begin;
		mEnd = end;
	}
}

extension AsmPrinter
{
	/// Whether something refers to the start and the end of a function.
	bool NeedsFunctionLabels(MachineFunction func)
	{
		if (mHasDebugInfo || func.TargetMachine.mOptions.mEmitStackSizeSection || func.TargetMachine.mOptions.mEmitCallGraphSection || func.TargetMachine.mOptions.mBlockAddressMap || func.mSource.HasFnAttribute("patchable-function-entry") || func.mSource.HasFnAttribute("function-instrument") ||
			func.mSource.HasFnAttribute("xray-instruction-threshold") || !func.mLandingPads.IsEmpty || func.mHasEHFunclets ||
			(func.mSource.GetMetadata((.)MDKind.PCSections) != null))
			return true;
		// We might emit an EH table that uses function begin and end labels even if we don't have any landingpads.
		let personality = func.mSource.Personality;
		return (personality != null) && !EHPersonality.Classify(personality).IsNoOpWithoutInvoke;
	}

	/// Whether a function asks to keep its frame pointer, even if it would not need it.
	public static bool KeepsFramePointer(MachineFunction func)
	{
		let kind = func.mSource.GetFnAttribute("frame-pointer")?.mString;
		return (kind == "all") || (((kind == "non-leaf") || (kind == "non-leaf-no-reserve")) && func.mFrame.mHasCalls);
	}

	/// Whether the unwinder has to know about a function.
	public static bool NeedsUnwindTable(IRFunction func) =>
		func.HasFnAttribute(.UWTable) || !func.HasFnAttribute(.NoUnwind) || (func.Personality != null);

	/// The part of the current function that a block belongs to.
	public BlockSectionRange GetSectionRange(MachineBasicBlock block) => GetSectionRange(block.mSection);

	public BlockSectionRange GetSectionRange(MBBSectionID section)
	{
		for (let range in mSectionRanges)
		{
			if (range.mSection == section)
				return range;
		}
		Runtime.FatalError("the section has not been emitted");
	}

	/// Ends the section of a block if it is the last one there.
	protected void EndBlockSection(MachineBasicBlock block)
	{
		if (!block.mIsEndSection)
			return;
		mCodeViewDebug?.EndBlockSection();
		mDwarfDebug?.EndBlockSection();
		mExceptions.EndFrame();
	}

	public void EmitFunction(MachineFunction func)
	{
		mFunc = func;
		mHasSplitStack |= func.ShouldSplitStack;
		mHasNoSplitStack |= !func.ShouldSplitStack || !func.mFrame.NeedsSplitStackPrologue;
		mFunctionSymbol = GetSymbol(func.mSource);
		mStreamer.mMaxNopSize = func.mSubtarget.MaxNopSize;
		mFunctionBegin = NeedsFunctionLabels(func) ? mContext.CreateTempSymbol("func_begin") : null;
		mFunctionLocal = null;
		EmitFunctionDefinition();
		StartSections();
		mSectionRanges.Add(.((func.FirstBlock != null) ? func.FirstBlock.mSection : .(.Default), mFunctionBegin, null));
		EmitFunctionHeader();
		EmitFunctionBodyStart();
		if (mIsVerbose)
		{
			DeleteAndNullify!(mLoops);
			DeleteAndNullify!(mDominators);
			mDominators = new .(func);
			mLoops = new .(mDominators);
		}
		for (let block in func.Blocks)
		{
			EmitBlockStart(block);
			EmitBlockInstructions(block);
			FinishBlockSection(block);
			EmitBlockEnd(block);
		}
		EmitFunctionEnd();
		if (func.mGCInfo != null)
		{
			mGCInfos[func.mSource] = func.mGCInfo;
			func.mGCInfo = null;
		}
		mFunc = null;
	}

	MCSection mFunctionSection;
	/// Where the function can be patched, or null.
	protected MCSymbol mPatchableEntry;

	/// The value of an attribute that is a number, or 0.
	protected int GetCount(StringView attribute)
	{
		let text = mFunc.mSource.GetFnAttribute(attribute)?.mString;
		if (text == null)
			return 0;
		return int.Parse(text).GetValueOrDefault();
	}

	void EmitPatchableEntries()
	{
		if (mPatchableEntry == null)
			return;
		StringView name = mFunc.mSource.GetFnAttribute("patchable-function-entry-section")?.mString ?? "";
		if (name.IsEmpty)
			name = "__patchable_function_entries";
		uint32 flags = ELF.SHF_WRITE | ELF.SHF_ALLOC;
		// Older linkers cannot mix sections that belong to another one with others.
		let isLinked = mMachine.mOptions.HasAssembler(236);
		if (isLinked)
			flags |= ELF.SHF_LINK_ORDER;
		let comdat = isLinked ? mFunc.mSource.mComdat : null;
		if (comdat != null)
			flags |= ELF.SHF_GROUP;
		mStreamer.SwitchSection(mContext.GetELFSection(name, ELF.SHT_PROGBITS, flags, 0, (comdat != null) ? StringView(comdat.mName) : "", comdat != null,
			MCSection.cNonUniqueID, isLinked ? mFunctionSymbol : null));
		EmitAlignment((.)mContext.mAsmInfo.mCodePointerSize);
		mStreamer.EmitSymbolValue(mPatchableEntry, mContext.mAsmInfo.mCodePointerSize);
	}

	void EmitStackSizeSection()
	{
		// Don't emit functions with dynamic stack allocations.
		if (!mMachine.mOptions.mEmitStackSizeSection || mFunc.mFrame.mHasVariableSizedObjects)
			return;
		uint32 flags = ELF.SHF_LINK_ORDER;
		StringView group = "";
		if (mFunctionSection.mGroup != null)
		{
			group = mFunctionSection.mGroup.mName;
			flags |= ELF.SHF_GROUP;
		}
		mStreamer.PushSection();
		mStreamer.SwitchSection(mContext.GetELFSection(".stack_sizes", ELF.SHT_PROGBITS, flags, 0, group, true, mFunctionSection.mUniqueID, mFunctionSection.mBegin));
		mStreamer.EmitSymbolValue(mFunctionBegin, mContext.mAsmInfo.mCodePointerSize);
		mStreamer.EmitULEB128IntValue((uint64)mFunc.mFrame.mStackSize + mFunc.mFrame.mUnsafeStackSize);
		mStreamer.PopSection();
	}

	/// For directives of the target around the code.
	protected virtual void EmitFunctionBodyStart()
	{
	}

	protected virtual void EmitFunctionBodyEnd()
	{
	}

	void EmitFunctionHeader()
	{
		let source = mFunc.mSource;
		if (mIsVerbose)
			Comment(scope $"-- Begin function {source.Name.StartsWith('\x01') ? source.Name.Substring(1) : source.Name}");
		// Print out constants referenced by the function.
		EmitConstantPool();
		mFunctionSection = mObjectFile.GetSection(source, .Text, (mFunc.FirstBlock != null) && mFunc.FirstBlock.mIsBeginSection);
		mStreamer.SwitchSection(mFunctionSection);
		EmitVisibility(mFunctionSymbol, source.mVisibility);
		EmitLinkage(source, mFunctionSymbol);
		EmitAlignment(mFunc.mAlign, source);
		mStreamer.EmitSymbolAttribute(mFunctionSymbol, .TypeFunction);
		if (source.PrefixData != null)
			EmitConstant(source.PrefixData);
		EmitKCFIType();
		// The no-ops in front of the function follow prefix data.
		let prefixCount = GetCount("patchable-function-prefix");
		mPatchableEntry = null;
		if (prefixCount > 0)
		{
			mPatchableEntry = mContext.CreateLinkerPrivateTempSymbol();
			mStreamer.EmitLabel(mPatchableEntry);
			EmitNops(prefixCount);
		}
		else if (GetCount("patchable-function-entry") > 0)
			mPatchableEntry = mFunctionBegin;
		if (source.mMetadata != null)
		{
			for (let attachment in source.mMetadata)
			{
				if (attachment.mKind != (.)MDKind.FuncSanitize)
					continue;
				for (let operand in attachment.mNode.mOperands)
					EmitConstant((Constant)((ValueAsMetadata)operand).Value);
			}
		}
		CommentName(source);
		// Emit the CurrentFnSym. This is a virtual function to allow targets to do their wild and crazy things as required.
		mFunctionSymbol.RedefineIfPossible();
		mStreamer.EmitLabel(mFunctionSymbol);
		let local = GetSymbolPreferLocal(source);
		if (local != mFunctionSymbol)
		{
			mFunctionLocal = local;
			mStreamer.EmitLabel(local);
			mStreamer.EmitSymbolAttribute(local, .TypeFunction);
		}
		if (mFunctionBegin != null)
			mStreamer.EmitLabel(mFunctionBegin);
		mCodeViewDebug?.BeginFunction(mFunc);
		mDwarfDebug?.BeginFunction(mFunc);
		mExceptions.BeginFunction(mFunc);
		if (source.PrologueData != null)
			EmitConstant(source.PrologueData);
	}

	void EmitFunctionEnd()
	{
		// Don't emit empty functions on Windows. It can lead to duplicate entries (two functions with the same RVA) in the Guard CF Table after linking,
		// causing the kernel not to load the binary.
		if (IsCOFF && !mHasRealCode)
		{
			Comment("avoids zero-length function");
			EmitNops(1);
		}
		// Switch to the original section in case basic block sections was used.
		mStreamer.SwitchSection(mFunctionSection);
		// Constants may still contain the addresses of blocks that were deleted.
		for (let block in mFunc.mSource.Blocks)
		{
			if (!IsAddressTaken(block))
				continue;
			let symbol = GetBlockAddressSymbol(block);
			if (symbol.IsDefined)
				continue;
			Comment("Address of block that was removed by CodeGen");
			mStreamer.EmitLabel(symbol);
		}
		EmitFunctionBodyEnd();
		// The end is only for the size in most functions.
		if (!IsCOFF || (mFunctionBegin != null))
		{
			mFunctionEnd = mContext.CreateTempSymbol("func_end");
			mStreamer.EmitLabel(mFunctionEnd);
		}
		else
			mFunctionEnd = null;
		let size = IsCOFF ? null : MCBinaryExpr.CreateSub(mFunctionEnd, mFunctionSymbol, mContext);
		if (!IsCOFF)
			mStreamer.EmitELFSize(mFunctionSymbol, size);
		if (mFunctionLocal != null)
			mStreamer.EmitELFSize(mFunctionLocal, size);
		mSectionRanges[0].mEnd = mFunctionEnd;
		if ((mFunc.LastBlock == null) || !mFunc.LastBlock.mIsEndSection)
			mExceptions.EndFrame();
		EmitJumpTables();
		mCodeViewDebug?.EndFunction(mFunc);
		mDwarfDebug?.EndFunction(mFunc);
		mExceptions.EndFunction(mFunc);
		mControlFlowGuard?.EndFunction(mFunc);
		EmitAddressMap();
		EmitPCSections();
		EmitStackSizeSection();
		EmitCallGraphSection();
		EmitPatchableEntries();
		Comment("-- End function");
		mStreamer.AddBlankLine();
		EmitXRayTable();
	}

	/// Puts constants in the same section next to each other.
	void EmitConstantPool()
	{
		let pool = mFunc.mConstantPool;
		if ((pool == null) || pool.mEntries.IsEmpty)
			return;
		let sections = scope List<MCSection>();
		let owners = scope List<MCSection>();
		let alignments = scope List<uint64>();
		for (let entry in pool.mEntries)
		{
			var entryAlign = entry.mAlign;
			let section = mObjectFile.GetConstantSection(entry.mValue, ref entryAlign);
			alignments.Add(entryAlign);
			owners.Add(section);
			if (!sections.Contains(section))
				sections.Add(section);
		}
		for (let section in sections)
		{
			uint64 alignment = 1, offset = 0;
			for (let entry in pool.mEntries)
			{
				if (owners[@entry.Index] == section)
					alignment = Math.Max(alignment, alignments[@entry.Index]);
			}
			bool isStarted = false;
			for (let entry in pool.mEntries)
			{
				if (owners[@entry.Index] != section)
					continue;
				let symbol = GetConstantSymbol(@entry.Index);
				if (!symbol.IsUndefined)
					continue;
				if (!isStarted)
				{
					mStreamer.SwitchSection(section);
					EmitAlignment(alignment);
					isStarted = true;
				}
				// Emit inter-object padding for alignment.
				let start = MathExtras.AlignTo(offset, entry.mAlign);
				if (start != offset)
					mStreamer.EmitZeros(start - offset);
				offset = start + mLayout.AllocSize(entry.mValue.mType);
				mStreamer.EmitLabel(symbol);
				EmitConstant(entry.mValue);
			}
		}
	}

	void EmitJumpTables()
	{
		let tables = mFunc.mJumpTables;
		if ((tables == null) || (tables.mKind == .Inline) || tables.mTables.IsEmpty)
			return;
		let hot = scope List<int>();
		let cold = scope List<int>();
		for (int i < tables.mTables.Count)
			((mMachine.mOptions.mPartitionsStaticData && (tables.GetHotness(i) == .Cold)) ? cold : hot).Add(i);
		EmitJumpTables(tables, hot);
		EmitJumpTables(tables, cold);
	}

	/// Those with these indexes go into the same section.
	void EmitJumpTables(MachineJumpTableInfo tables, List<int> indexes)
	{
		if (indexes.IsEmpty)
			return;
		// Pick the directive to use to print the jump table entries, and switch to the appropriate section.
		// COFF other than for x86-64 has no relocation for the difference between sections, so the table goes into the section of the function.
		let isInFunctionSection = IsCOFF && (mContext.mAsmInfo.mCodePointerSize == 4) && ((tables.mKind == .LabelDifference32) || (tables.mKind == .LabelDifference64) || mFunc.mSource.mLinkage.IsWeakForLinker);
		if (!isInFunctionSection)
			mStreamer.SwitchSection(mObjectFile.GetJumpTableSection(mFunc.mSource, mMachine.mOptions.mPartitionsStaticData ? tables.GetHotness(indexes[0]) : .Unknown));
		let entrySize = tables.GetEntrySize(mLayout);
		EmitAlignment((.)entrySize);
		for (let index in indexes)
		{
			let table = tables.mTables[index];
			// If this jump table was deleted, ignore it.
			if (table.IsEmpty)
				continue;
			let baseExpr = GetPICJumpTableBaseExpr(index);
			mStreamer.EmitLabel(mFunc.GetJTISymbol(index));
			for (let block in table)
			{
				switch (tables.mKind)
				{
				case .BlockAddress: mStreamer.EmitSymbolValue(block.Symbol, entrySize);
				case .LabelDifference32, .LabelDifference64:
					mStreamer.EmitValue(MCBinaryExpr.CreateSub(MCSymbolRefExpr.Create(block.Symbol, mContext), baseExpr, mContext), entrySize);
				case .Custom32: mStreamer.EmitValue(LowerCustomJumpTableEntry(block), entrySize);
				default: CodeGenError.Fatal(scope $"'{mFunc.mSource.Name}': this kind of jump table is not supported yet");
				}
			}
		}
		if (CodeGenTuning.sEmitsJumpTableSizes)
			EmitJumpTableSizes();
	}

	/// The offsets are relative to the table itself.
	public virtual MCExpr GetPICJumpTableBaseExpr(int index) => MCSymbolRefExpr.Create(mFunc.GetJTISymbol(index), mContext);

	/// What CodeView calls a register.
	public virtual uint16 GetCodeViewRegNum(MCRegister register)
	{
		CodeGenError.Fatal("the target does not support CodeView");
	}

	/// Refers to the unwind information of a function for debuggers, if the target has it.
	public virtual void EmitFPOData(MCSymbol symbol)
	{
	}

	/// The value of an entry in a jump table of a kind that the target defines.
	protected virtual MCExpr LowerCustomJumpTableEntry(MachineBasicBlock block)
	{
		CodeGenError.Fatal("the target has no jump tables of its own");
	}

	/// The address and the number of the entries of each table, for tools.
	void EmitJumpTableSizes()
	{
		let comdat = mFunc.mSource.mComdat;
		if (IsCOFF)
		{
			let flags = COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_MEM_DISCARDABLE;
			mStreamer.SwitchSection((comdat == null) ? mContext.GetCOFFSection(".llvm_jump_table_sizes", flags) :
				mContext.GetCOFFSection(".llvm_jump_table_sizes", flags | COFF.IMAGE_SCN_LNK_COMDAT, comdat.mName, COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE));
		}
		else
			mStreamer.SwitchSection(mContext.GetELFSection(".llvm_jump_table_sizes", ELF.SHT_LLVM_JT_SIZES, 0, 0, (comdat != null) ? comdat.mName : "",
			comdat != null, MCSection.cNonUniqueID, GetSymbol(mFunc.mSource)));
		for (int i < mFunc.mJumpTables.mTables.Count)
		{
			mStreamer.EmitSymbolValue(mFunc.GetJTISymbol(i), mContext.mAsmInfo.mCodePointerSize);
			mStreamer.EmitIntValue((.)mFunc.mJumpTables.mTables[i].Count, mContext.mAsmInfo.mCodePointerSize);
		}
	}

	// Blocks

	/// Whether the only way into a block is from the end of the one in front.
	static bool IsOnlyReachableByFallthrough(MachineBasicBlock block)
	{
		// If this is a landing pad, it isn't a fall through. If it has no preds, then nothing falls through to it.
		if (block.mIsEHPad || (block.mPredecessors.Count != 1))
			return false;
		// The predecessor has to be immediately before this block.
		let predecessor = block.mPredecessors[0];
		if (!predecessor.IsLayoutSuccessor(block))
			return false;
		if (predecessor.IsEmpty)
			return true;
		// Check the terminators in the previous blocks.
		for (let inst in MachineBasicBlock.Range(predecessor.FirstTerminator, null))
		{
			// If it is not a simple branch, we are in a table somewhere.
			if (!inst.IsBranch || inst.IsIndirectBranch)
				return false;
			// If we are the operands of one of the branches, this is not a fall through.
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsJumpTable || (operand.IsBlock && (operand.Block == block)))
					return false;
			}
		}
		return true;
	}

	void EmitBlockStart(MachineBasicBlock block)
	{
		if (block.mIsEHFuncletEntry)
		{
			// End the previous funclet and start a new one.
			mExceptions.EndFunclet();
			mExceptions.BeginFunclet(block);
		}
		SwitchToBlockSection(block);
		mDwarfDebug?.BeginCodeAlignment(block);
		// Emit an alignment directive for this block, if needed.
		EmitAlignment(block.mAlign, null, block.mMaxBytesForAlignment);
		// If the block has its address taken, emit any labels that were used to reference the block. It is possible that there is more than one label
		// here, because multiple LLVM BB's may have been RAUW'd to this block after the references were generated.
		if (block.IsIRBlockAddressTaken)
		{
			Comment("Block address taken");
			mStreamer.EmitLabel(GetBlockAddressSymbol(block.mAddressTakenSource));
		}
		else if (block.mIsMachineBlockAddressTaken)
			Comment("Block address taken");
		else if (block.mIsInlineAsmBrIndirectTarget)
			Comment("Inline asm indirect target");
		// Print some verbose block comments.
		if (mIsVerbose)
		{
			if ((block.mSource != null) && !block.mSource.Name.IsEmpty)
				CommentName(block.mSource);
			EmitLoopComments(block);
		}
		// Print the main label for the block.
		if (((MapsAddresses || block.mIsBeginSection) && !block.IsEntry) || (!block.mPredecessors.IsEmpty && (!IsOnlyReachableByFallthrough(block) || block.mIsEHFuncletEntry || block.mIsLabelMustBeEmitted)))
		{
			if (block.mIsLabelMustBeEmitted)
				Comment("Label of block must be emitted");
			mStreamer.EmitLabel(block.Symbol);
		}
		else if (mIsVerbose)
			// NOTE: Want this comment at start of line, don't emit with AddComment.
			mStreamer.EmitRawComment(scope $" %bb.{block.mNumber}:", false);
		if (block.mIsEHContTarget && (mMachine.mOptions.mExceptionModel == .WinEH))
			mStreamer.EmitLabel(block.EHContSymbol);
		// With BB sections, each basic block must handle CFI information on its own if it begins a section.
		if (StartsOtherSection(block))
		{
			mCodeViewDebug?.BeginBlockSection(block);
			mDwarfDebug?.BeginBlockSection(block);
			mExceptions.BeginSection(block);
		}
	}

	/// Tells where a block is in the loops around it.
	void EmitLoopComments(MachineBasicBlock block)
	{
		let loop = mLoops.GetLoop(block);
		if (loop == null)
			return;
		let number = mFunc.mNumber;
		// If this block is not a loop header, just print out what is the loop header and return.
		if (loop.Header != block)
		{
			Comment(scope $"  in Loop: Header=BB{number}_{loop.Header.mNumber} Depth={loop.Depth}");
			return;
		}
		// Otherwise, it is a loop header. Print out information about child and parent loops.
		void PrintParents(MachineLoop parent)
		{
			if (parent == null)
				return;
			PrintParents(parent.Parent);
			Comment(scope String()..Append(' ', parent.Depth * 2)..AppendF($"Parent Loop BB{number}_{parent.Header.mNumber} Depth={parent.Depth}"));
		}
		void PrintChildren(MachineLoop parent)
		{
			for (let inner in parent.mSubLoops)
			{
				let child = (MachineLoop)inner;
				Comment(scope String()..Append(' ', child.Depth * 2)..AppendF($"Child Loop BB{number}_{child.Header.mNumber} Depth {child.Depth}"));
				PrintChildren(child);
			}
		}
		PrintParents(loop.Parent);
		let isInner = loop.mSubLoops.IsEmpty;
		Comment(scope String("=>")..Append(' ', loop.Depth * 2 - 2)..AppendF($"This {isInner ? "Inner " : ""}Loop Header: Depth={loop.Depth}"));
		PrintChildren(loop);
	}

	// Instructions

	void EmitAnyInstruction(MachineInstr inst)
	{
		if (inst.PreSymbol != null)
			mStreamer.EmitLabel(inst.PreSymbol);
		if (inst.PCSections != null)
			EmitPCSectionsLabel(inst.PCSections);
		mCodeViewDebug?.BeginInstruction(inst);
		mDwarfDebug?.BeginInstruction(inst);
		if (mIsVerbose)
			EmitSpillComments(inst);
		switch (inst.Opcode)
		{
		case TargetOpcode.CFI_INSTRUCTION: EmitCFI(inst);
		case TargetOpcode.ANNOTATION_LABEL, TargetOpcode.GC_LABEL: mStreamer.EmitLabel(inst[0].Symbol);
		case TargetOpcode.EH_LABEL:
			Comment("EH_LABEL");
			mStreamer.EmitLabel(inst[0].Symbol);
			// For AsynchEH, insert a Nop if followed by a trap inst. Or the exception won't be caught.
			let trapping = inst.mNext;
			if ((trapping != null) && (trapping.MayLoadOrStore || trapping.MayRaiseFPException) && (mModule.GetModuleFlag("eh-asynch") != null))
				EmitNops(1);
		case TargetOpcode.INLINEASM, TargetOpcode.INLINEASM_BR: EmitInlineAsm(inst);
		case TargetOpcode.DBG_VALUE, TargetOpcode.DBG_VALUE_LIST:
			if (mIsVerbose)
				EmitDebugValueComment(inst);
		// These have become debug values.
		case TargetOpcode.DBG_INSTR_REF, TargetOpcode.DBG_PHI:
		case TargetOpcode.DBG_LABEL:
			if (mIsVerbose)
				EmitDebugLabelComment(inst);
		case TargetOpcode.IMPLICIT_DEF:
			if (mIsVerbose)
				CommentLine(scope String("implicit-def: ")..PrintRegister(inst[0].Reg, mFunc.mRegisterInfo));
		case TargetOpcode.KILL:
			if (!mIsVerbose)
				break;
			let text = scope String("kill:");
			for (let operand in ref inst.mOperands)
				text..Append(operand.IsDef ? " def " : " killed ")..PrintRegister(operand.Reg, mFunc.mRegisterInfo);
			CommentLine(text);
		case TargetOpcode.FAKE_USE:
			if (!mIsVerbose)
				break;
			let uses = scope String("fake_use:");
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg)
					uses..Append(' ')..PrintRegister(operand.Reg, mFunc.mRegisterInfo);
			}
			CommentLine(uses);
		case TargetOpcode.ARITH_FENCE:
			if (mIsVerbose)
				mStreamer.EmitRawComment("ARITH_FENCE");
		case TargetOpcode.MEMBARRIER: mStreamer.EmitRawComment("MEMBARRIER");
		// This instruction is only used to note jump table debug info, it's purely meta information.
		case TargetOpcode.JUMP_TABLE_DEBUG_INFO, TargetOpcode.INIT_UNDEF:
		case TargetOpcode.PSEUDO_PROBE: EmitPseudoProbe(inst);
		case TargetOpcode.LOCAL_ESCAPE:
			// The operands are the MCSymbol and the frame offset of the allocation.
			mStreamer.EmitAssignment(inst[0].Symbol, MCConstantExpr.Create(inst[1].Imm, mContext));
		case TargetOpcode.RELOC_NONE:
			CodeGenError.Fatal(scope $"'{mFunc.mSource.Name}': output for {mFunc.mInstrInfo.GetName(inst.Opcode)} is not supported yet");
		default: EmitInstruction(inst);
		}
		if (mMachine.mOptions.mEmitCallGraphSection && inst.IsCall)
			AddCallGraphEntry(inst);
		// If there is a post-instruction symbol, emit a label for it here.
		if (inst.PostSymbol != null)
			mStreamer.EmitLabel(inst.PostSymbol);
		mCodeViewDebug?.EndInstruction();
		mDwarfDebug?.EndInstruction();
	}

	/// Explains where a variable is.
	void EmitDebugValueComment(MachineInstr inst)
	{
		let text = scope String("DEBUG_VALUE: ");
		let variable = (MDNode)inst.DebugVariable.Metadata;
		if (variable.ScopeNode.Is("DISubprogram") && !variable.ScopeNode.Name.IsEmpty)
			text.Append(variable.ScopeNode.Name, ":");
		text.Append(variable.Name, " <- ");
		let expression = (MDNode)inst.DebugExpression.Metadata;
		let elements = scope List<uint64>();
		// First convert this to a non-variadic expression if possible, to simplify the output.
		if (!DIExpr.GetSingleLocationElements(expression, elements))
			DIExpr.GetElements(expression, elements);
		if (!elements.IsEmpty)
		{
			text.Append('[');
			for (int i = 0; i < elements.Count; i += DIExpr.SizeAt(elements, i))
			{
				if (i != 0)
					text.Append(", ");
				text.Append(BeefLLVM.BinaryFormat.Dwarf.OperationName((.)elements[i]));
				for (int j = 1; j < DIExpr.SizeAt(elements, i); j++)
					text.AppendF($" {elements[i + j]}");
			}
			text.Append("] ");
		}
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (i != first)
				text.Append(", ");
			let operand = inst[i];
			switch (operand.mKind)
			{
			case .FPImmediate:
				let constant = operand.FPImm;
				if (constant.mValue.mBits.Width > 64)
					text.Append("(long double) ");
				let number = constant.mValue.ToDouble().ToString(.. scope String(), "e", null);
				// C has only two digits in an exponent if that is enough.
				let exponent = number.LastIndexOf('e');
				if ((exponent >= 0) && (number.Length == exponent + 5) && (number[exponent + 2] == '0'))
					number.Remove(exponent + 2, 1);
				text.Append(number);
			case .Immediate: operand.Imm.ToString(text);
			case .CImmediate: operand.CImm.mValue.ToString(text, 10, false);
			case .TargetIndex: text.AppendF($"!target-index({operand.Index},{operand.Offset})");
			case .Register, .FrameIndex:
				Register register;
				int64? offset = null;
				if (operand.IsReg)
					register = operand.Reg;
				else
				{
					offset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, operand.Index, let base_);
					register = .(base_);
				}
				if (!register.IsValid)
				{
					// Suppress offset, it is not meaningful here.
					text.Append("undef");
					break;
				}
				// The second operand is only an offset if it's an immediate.
				if (inst.IsNonListDebugValue && inst[1].IsImm)
					offset = inst[1].Imm;
				if (offset.HasValue)
					text.Append('[');
				text.PrintRegister(register, mFunc.mRegisterInfo);
				if (offset.HasValue)
					text.AppendF($"+{offset.Value}]");
			default: Runtime.FatalError("unexpected operand of a DBG_VALUE");
			}
		}
		// NOTE: Want this comment at start of line, don't emit with AddComment.
		mStreamer.EmitRawComment(text);
	}

	void EmitDebugLabelComment(MachineInstr inst)
	{
		let text = scope String("DEBUG_LABEL: ");
		let label = (MDNode)inst[0].Metadata;
		let scopeNode = label.ScopeNode.NonLexicalBlockFileScope;
		if (scopeNode.Is("DISubprogram") && !scopeNode.Name.IsEmpty)
			text.Append(scopeNode.Name, ":");
		text.Append(label.Name);
		mStreamer.EmitRawComment(text);
	}

	void CommentLine(StringView text)
	{
		Comment(text);
		mStreamer.AddBlankLine();
	}

	/// Tells which instructions access the slots of registers that were spilled.
	void EmitSpillComments(MachineInstr inst)
	{
		let instrInfo = mFunc.mInstrInfo;
		/// The size of all accesses to such slots, or null if one is not known.
		uint64? SumSizes(bool isLoad, out bool isFound)
		{
			isFound = false;
			uint64 size = 0;
			bool isKnown = true;
			for (let memory in inst.MemOperands)
			{
				let pseudo = memory.mPointer.mPseudo;
				if ((isLoad ? !memory.IsLoad : !memory.IsStore) || (pseudo == null) || (pseudo.mKind != .FixedStack))
					continue;
				isFound = true;
				if (!mFunc.mFrame[pseudo.mFrameIndex].mIsSpillSlot)
					continue;
				if (!memory.Size.HasValue)
					isKnown = false;
				else
					size += memory.Size.Value;
			}
			return isKnown ? size : null;
		}
		void Print(bool isLoad, StringView name)
		{
			let size = SumSizes(isLoad, let isFound);
			if (size == null)
				Comment(scope $"Unknown-size Folded {name}");
			else if (size.Value != 0)
				Comment(scope $"{size.Value}-byte Folded {name}");
		}
		if (instrInfo.IsLoadFromStackSlotPostFE(inst, let loadSlot).IsValid && mFunc.mFrame[loadSlot].mIsSpillSlot)
			Comment(scope $"{inst.MemOperands[0].Size.Value}-byte Reload");
		else if (HasStackAccess(inst, true))
			Print(true, "Reload");
		else if (instrInfo.IsStoreToStackSlotPostFE(inst, let storeSlot).IsValid && mFunc.mFrame[storeSlot].mIsSpillSlot)
			Comment(scope $"{inst.MemOperands[0].Size.Value}-byte Spill");
		else if (HasStackAccess(inst, false))
			Print(false, "Spill");
	}

	static bool HasStackAccess(MachineInstr inst, bool isLoad)
	{
		for (let memory in inst.MemOperands)
		{
			if ((isLoad ? memory.IsLoad : memory.IsStore) && (memory.mPointer.mPseudo != null) && (memory.mPointer.mPseudo.mKind == .FixedStack))
				return true;
		}
		return false;
	}

	void EmitCFI(MachineInstr inst)
	{
		if ((mMachine.mOptions.mExceptionModel != .DwarfCFI) || (GetCFISection(mFunc.mSource) == .None))
			return;
		// If there is no "real" instruction following this CFI instruction, skip emitting it; it would be beyond the end of the function's FDE range.
		if (inst.mParent == mFunc.LastBlock)
		{
			var next = inst.mNext;
			while ((next != null) && next.IsMetaInstruction)
				next = next.mNext;
			if (next == null)
				return;
		}
		let instruction = mFunc.mFrameInstructions[inst[0].Index];
		// Upstream has a place for a comment on these, which is always empty here.
		if (instruction.mOperation == .Escape)
			Comment("");
		mStreamer.EmitCFI(instruction);
	}
}

static
{
	static void PrintRegister(this String self, Register register, TargetRegisterInfo registers) => registers.PrintRegister(register, self);
}
