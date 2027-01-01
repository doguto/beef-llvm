// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineFunction.h and llvm/lib/CodeGen/MachineFunction.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// What holds for a function between passes.
enum MachineFunctionProperties : uint16
{
	case None = 0;
	/// Each virtual register has one definition.
	case IsSSA = 1 << 0;
	case NoPHIs = 1 << 1;
	/// Live-in lists and flags of last uses are right.
	case TracksLiveness = 1 << 2;
	case NoVRegs = 1 << 3;
	case FailedISel = 1 << 4;
	case Legalized = 1 << 5;
	case RegBankSelected = 1 << 6;
	case Selected = 1 << 7;
	/// Tied operands are the same register.
	case TiedOpsRewritten = 1 << 8;
	case FailsVerification = 1 << 9;
	case FailedRegAlloc = 1 << 10;
	case TracksDebugUserValues = 1 << 11;
}

/// Gets to know changes of a function, for example to keep an analysis up to date.
abstract class MachineFunctionObserver
{
	public abstract void OnInsert(MachineInstr inst);
	/// The instruction is still in its place.
	public abstract void OnRemove(MachineInstr inst);
	public virtual void OnChangeDesc(MachineInstr inst, MCInstrDesc desc)
	{
	}
}

/// Makes an instruction out of parts of others: a new number for a value stands for a part of an old one.
struct DebugSubstitution
{
	public int32 mSourceInst;
	public int32 mSourceOperand;
	public int32 mDestInst;
	public int32 mDestOperand;
	public int32 mSubReg;
}

/// A variable that lives in one place for the whole function.
struct VariableDbgInfo
{
	public MDNode mVariable;
	public Metadata mExpression;
	public MDNode mLocation;
	/// Otherwise mRegister holds the variable on entry.
	public bool mIsInStackSlot;
	public int32 mSlot;
	public MCRegister mRegister;
}

/// The machine code of a function. Blocks are a linked list, in which null stands for the place behind the last one.
class MachineFunction
{
	public readonly IRFunction mSource;
	public readonly MCContext mContext;
	public readonly TargetSubtargetInfo mSubtarget;
	public readonly TargetInstrInfo mInstrInfo;
	public readonly TargetRegisterInfo mRegisterInfo;
	public readonly TargetFrameLowering mFrameLowering;
	public int mNumber;
	/// Memory that lives as long as the function.
	public BumpAllocator mAlloc = new .() ~ delete _;
	public MachineRegisterInfo mRegInfo;
	public MachineFrameInfo mFrame ~ delete _;
	/// For a garbage collector, null for functions without one.
	public GCFunctionInfo mGCInfo ~ delete _;
	public MachineConstantPool mConstantPool ~ delete _;
	/// Null if there are no jump tables.
	public MachineJumpTableInfo mJumpTables ~ delete _;
	/// Of the target, or null.
	public MachineFunctionInfo mInfo ~ delete _;
	public PseudoSourceValueManager mPseudoSourceValues = new .() ~ delete _;
	public MachineFunctionProperties mProperties = .IsSSA | .TracksLiveness;
	public MachineFunctionObserver mObserver;
	public uint64 mAlign;

	/// The label of a jump table.
	/// Marks the place that position-independent addresses are relative to.
	public MCSymbol PICBaseSymbol => mContext.GetOrCreateSymbol(scope $"{mContext.mAsmInfo.mPrivateGlobalPrefix}{mNumber}$pb");
	public MCSymbol GetJTISymbol(int index) => mContext.GetOrCreateSymbol(scope $"{mContext.mAsmInfo.mPrivateGlobalPrefix}JTI{mNumber}_{index}");

	MachineBasicBlock mFirst;
	MachineBasicBlock mLast;
	/// By number; null for blocks that are gone.
	List<MachineBasicBlock> mNumbering = new .() ~ delete _;
	/// Changes when blocks get new numbers.
	public int32 mNumberingEpoch;

	/// What CFI_INSTRUCTION operands refer to.
	public List<MCCFIInstruction> mFrameInstructions = new .() ~ DeleteContainerAndItems!(_);
	public Dictionary<MachineInstr, CallSiteInfo> mCallSites = new .() ~ DeleteDictionaryAndValues!(_);
	public List<VariableDbgInfo> mVariables = new .() ~ delete _;
	/// What llvm.codeview.annotation attaches to places.
	public List<(MCSymbol label, MDNode strings)> mCodeViewAnnotations = new .() ~ delete _;
	public List<DebugSubstitution> mDebugSubstitutions = new .() ~ delete _;
	public int32 mDebugInstrCount;
	public bool mUseDebugInstrRef;
	public bool mHasInlineAsm;
	/// Calls of llvm.fake.use.
	public bool mHasFakeUses;
	/// Calls whose target the linker needs to know, with its target flags.
	public List<(MachineInstr mCall, GlobalValue mCallee, uint32 mFlags)> mCalledGlobals = new .() ~ delete _;
	public bool mExposesReturnsTwice;
	public bool mHasWinCFI;
	/// Labels behind calls that longjmp may return to, for Control Flow Guard.
	public List<MCSymbol> mLongjmpTargets = new .() ~ delete _;
	public bool mHasEHContTarget;
	public bool mHasEHScopes;
	/// Only for personalities that make functions of their own from handlers.
	public WinEHFuncInfo mWinEHInfo ~ delete _;
	public bool mHasEHFunclets;
	public bool mCallsEHReturn;
	public bool mCallsUnwindInit;
	public bool mIsOutlined;
	/// Whether blocks go to more than one section.
	public bool mHasSections;

	// Exceptions
	public List<LandingPadInfo> mLandingPads = new .() ~ DeleteContainerAndItems!(_);
	/// The types that landing pads catch; null stands for all of them.
	public List<GlobalValue> mTypeInfos = new .() ~ delete _;
	/// Lists of types, each ended by 0.
	public List<int> mFilterIDs = new .() ~ delete _;
	List<int> mFilterEnds = new .() ~ delete _;

	/// Names of library functions.
	public List<String> mStrings = new .() ~ DeleteContainerAndItems!(_);
	/// Of the simple pipeline: largest space for the arguments of a call.
	public int64 mMaxCallFrameSize;
	/// Of the simple pipeline: callee-saved registers that the register allocator used.
	public List<MCRegister> mSavedRegisters = new .() ~ delete _;

	public this(IRFunction source, MCContext context, TargetSubtargetInfo subtarget)
	{
		mSource = source;
		mContext = context;
		mSubtarget = subtarget;
		mInstrInfo = subtarget.InstrInfo;
		mRegisterInfo = subtarget.RegisterInfo;
		mFrameLowering = subtarget.FrameLowering;
		mRegInfo = new .(this);
		let stackAlign = source.GetFnAttribute(.StackAlignment);
		let canRealign = mFrameLowering.mIsStackRealignable && !source.HasFnAttribute("no-realign-stack");
		mFrame = new .((stackAlign != null) ? stackAlign.mInt : mFrameLowering.mStackAlign, canRealign,
			canRealign && ((stackAlign != null) || source.HasFnAttribute("stackrealign")));
		if (stackAlign != null)
			mFrame.EnsureMaxAlign(stackAlign.mInt);
		mConstantPool = new .(source.mModule.mDataLayout);
		mAlign = subtarget.MinFunctionAlign;
		if (!source.HasOptSize)
			mAlign = Math.Max(mAlign, subtarget.PrefFunctionAlign);
		if (EHPersonality.Classify(source.Personality).IsFunclet)
			mWinEHInfo = new .();
		mInfo = subtarget.CreateFunctionInfo(this);
	}

	public ~this()
	{
		var block = mFirst;
		while (block != null)
		{
			let next = block.mNext;
			delete block;
			block = next;
		}
		delete mRegInfo;
	}

	public TargetMachine TargetMachine => mSubtarget.TargetMachine;
	public DataLayout DataLayout => mSource.mModule.mDataLayout;

	/// Whether passes that are not needed for correct code leave the function alone.
	public bool SkipsOptimizations => mSource.mAttributes.HasFn(.OptimizeNone);
	/// The level is that of -O2 unless the target machine says otherwise.
	public CodeGenOptLevel OptLevel => (TargetMachine != null) ? TargetMachine.mOptLevel : .Default;

	public bool Has(MachineFunctionProperties property) => (mProperties & property) == property;
	public void SetProperty(MachineFunctionProperties property, bool value = true)
	{
		if (value)
			mProperties |= property;
		else
			mProperties &= ~property;
	}

	/// Whether unwind information is needed for every instruction of prologues.
	public bool NeedsFrameMoves
	{
		get
		{
			if (mSource.HasFnAttribute(.UWTable) || !mSource.HasFnAttribute(.NoUnwind) || (mSource.Personality != null))
				return true;
			return HasDebugInfo || ((TargetMachine != null) && TargetMachine.mOptions.mForceDwarfFrameSection);
		}
	}

	/// Whether a compile unit of the module wants debug information.
	public bool HasDebugInfo => AsmPrinter.HasDebugInfo(mSource.mModule);

	// Blocks

	/// Whether the function gets its stack in small chunks.
	public bool ShouldSplitStack => mSource.HasFnAttribute("split-stack");
	public MachineBasicBlock FirstBlock => mFirst;
	public MachineBasicBlock LastBlock => mLast;
	/// In the order they are emitted. The current one may be erased.
	public BlockEnumerator Blocks => .(mFirst);
	/// All numbers are less than this.
	public int NumBlockIDs => mNumbering.Count;
	/// The block with a number, or null.
	public MachineBasicBlock GetBlock(int number) => mNumbering[number];
	public int BlockCount
	{
		get
		{
			int count = 0;
			for (var block = mFirst; block != null; block = block.mNext)
				count++;
			return count;
		}
	}

	public struct BlockEnumerator : IEnumerator<MachineBasicBlock>, IEnumerable<MachineBasicBlock>
	{
		MachineBasicBlock mNext;

		public this(MachineBasicBlock first)
		{
			mNext = first;
		}

		public Self GetEnumerator() => this;

		public Result<MachineBasicBlock> GetNext() mut
		{
			if (mNext == null)
				return .Err;
			let block = mNext;
			mNext = block.mNext;
			return block;
		}
	}

	/// A block that is not in the function yet. Belongs to the caller until it is inserted.
	public MachineBasicBlock CreateBlock(BasicBlock source = null) => CreateBlock(source, null);

	int32 mNextBlockID;

	/// Whether blocks have numbers that stay the same.
	public bool HasUniqueBlockIDs => TargetMachine.mOptions.mBlockAddressMap || (TargetMachine.mOptions.mBlockSections == .List);

	/// Gives a block a new number if blocks have some.
	public void AssignUniqueID(MachineBasicBlock block)
	{
		if (HasUniqueBlockIDs)
			block.mUniqueID = UniqueBBID() { mBase = mNextBlockID++ };
	}

	/// The number is a new one if it is null.
	public MachineBasicBlock CreateBlock(BasicBlock source, UniqueBBID? id)
	{
		let block = new MachineBasicBlock();
		block.mFunc = this;
		block.mSource = source;
		if (HasUniqueBlockIDs)
			block.mUniqueID = id ?? UniqueBBID() { mBase = mNextBlockID++ };
		return block;
	}

	void Link(MachineBasicBlock block, MachineBasicBlock before)
	{
		block.mNext = before;
		block.mPrev = (before != null) ? before.mPrev : mLast;
		if (block.mPrev != null)
			block.mPrev.mNext = block;
		else
			mFirst = block;
		if (before != null)
			before.mPrev = block;
		else
			mLast = block;
	}

	void Unlink(MachineBasicBlock block)
	{
		if (block.mPrev != null)
			block.mPrev.mNext = block.mNext;
		else
			mFirst = block.mNext;
		if (block.mNext != null)
			block.mNext.mPrev = block.mPrev;
		else
			mLast = block.mPrev;
		block.mPrev = block.mNext = null;
	}

	/// Inserts a new block before another one, or at the end if that is null.
	public void InsertBlock(MachineBasicBlock block, MachineBasicBlock before = null)
	{
		Link(block, before);
		block.mNumber = mNumbering.Count;
		mNumbering.Add(block);
	}

	/// Adds a new block after another one, or at the end.
	public MachineBasicBlock AddBlock(BasicBlock source = null, MachineBasicBlock after = null)
	{
		let block = CreateBlock(source);
		InsertBlock(block, after?.mNext);
		return block;
	}

	/// Changes only the order.
	public void MoveBlock(MachineBasicBlock block, MachineBasicBlock before)
	{
		if ((block == before) || (block.mNext == before))
			return;
		Unlink(block);
		Link(block, before);
	}

	/// Deletes a block. Nothing must refer to it any more, apart from the edges to its successors.
	public void EraseBlock(MachineBasicBlock block)
	{
		while (!block.mSuccessors.IsEmpty)
			block.RemoveSuccessor(block.mSuccessors.Count - 1);
		block.Clear();
		Unlink(block);
		mNumbering[block.mNumber] = null;
		delete block;
	}

	/// Gives the blocks numbers in their order, starting with one of them if it is not null.
	public void RenumberBlocks(MachineBasicBlock start = null)
	{
		var block = start ?? mFirst;
		int number = (block?.mPrev != null) ? block.mPrev.mNumber + 1 : 0;
		for (; block != null; block = block.mNext)
		{
			if (block.mNumber != number)
			{
				if (block.mNumber != -1)
					mNumbering[block.mNumber] = null;
				if (mNumbering[number] != null)
					mNumbering[number].mNumber = -1;
				mNumbering[number] = block;
				block.mNumber = number;
			}
			number++;
		}
		mNumbering.Count = number;
		mNumberingEpoch++;
	}

	// Instructions

	/// A new instruction with the implicit operands of its opcode.
	public MachineInstr CreateInstr(int opcode, MDNode debugLoc = null) => new .(mInstrInfo.Get(opcode), true, debugLoc);

	public MachineInstr Build(MachineBasicBlock block, MachineInstr before, int opcode, MDNode debugLoc = null)
	{
		let inst = CreateInstr(opcode, debugLoc);
		block.Insert(inst, before);
		return inst;
	}

	/// A DBG_VALUE that is not in a block yet.
	public MachineInstr CreateDebugValue(MDNode debugLoc, bool isIndirect, MachineOperand location, MDNode variable, MDNode expression)
	{
		let inst = CreateInstr(TargetOpcode.DBG_VALUE, debugLoc);
		inst.Add(location);
		if (isIndirect)
			inst.Imm(0);
		else
			inst.Use(.None);
		inst.Add(.Metadata(variable));
		inst.Add(.Metadata(expression));
		return inst;
	}

	/// Copies an instruction with those that follow it in its bundle.
	public MachineInstr CloneBundle(MachineBasicBlock block, MachineInstr before, MachineInstr original)
	{
		MachineInstr first = null;
		for (let inst in original.Bundle)
		{
			let copy = inst.Clone();
			block.Insert(copy, before);
			if (first == null)
				first = copy;
			else
				copy.BundleWithPred();
		}
		if (original.ShouldUpdateAdditionalCallInfo)
			CopyCallSite(original, first);
		return first;
	}

	/// The instruction of a bundle that has the additional information about a call.
	static MachineInstr CallOf(MachineInstr inst)
	{
		if (!inst.IsBundle)
			return inst;
		for (let part in inst.Bundle)
		{
			if (part.IsCandidateForAdditionalCallInfo())
				return part;
		}
		return inst;
	}
	public void CopyCallSite(MachineInstr old, MachineInstr added)
	{
		if (mCallSites.TryGetValue(CallOf(old), let info))
			AddCallSite(added, info);
	}
	/// Remembers a copy of the information about a call.
	public void AddCallSite(MachineInstr added, CallSiteInfo info)
	{
		let copy = new CallSiteInfo();
		copy.mArgRegs.AddRange(info.mArgRegs);
		copy.mCalleeTypeIDs.AddRange(info.mCalleeTypeIDs);
		mCallSites[CallOf(added)] = copy;
	}
	public void MoveCallSite(MachineInstr old, MachineInstr added)
	{
		if (mCallSites.GetAndRemove(CallOf(old)) case .Ok(let entry))
			mCallSites[CallOf(added)] = entry.value;
	}
	public void EraseCallSite(MachineInstr inst)
	{
		if (mCallSites.GetAndRemove(CallOf(inst)) case .Ok(let entry))
			delete entry.value;
	}

	public MachineMemOperand CreateMemOperand(MachinePointerInfo pointer, MachineMemOperand.Flags flags, LLT type, uint64 baseAlign, AAMDNodes aaInfo = default,
		MDNode ranges = null, String syncScope = null, AtomicOrdering ordering = .NotAtomic, AtomicOrdering failureOrdering = .NotAtomic) =>
		new:mAlloc MachineMemOperand(pointer, flags, type, baseAlign, aaInfo, ranges, syncScope, ordering, failureOrdering);

	/// The same access with other flags.
	public MachineMemOperand CreateMemOperand(MachineMemOperand memory, MachineMemOperand.Flags flags) => CreateMemOperand(memory.mPointer, flags, memory.mType,
		memory.mBaseAlign, memory.mAAInfo, memory.mRanges, memory.mSyncScope, memory.mOrdering, memory.mFailureOrdering);

	/// A part of an access: at an offset, and with another type.
	public MachineMemOperand CreateMemOperand(MachineMemOperand memory, int64 offset, LLT type)
	{
		// Without a base the alignment cannot be told from the offset.
		var align = memory.mBaseAlign;
		if (memory.mPointer.IsUnknown)
		{
			let bits = memory.mBaseAlign | (uint64)offset;
			align = bits & (0 &- bits);
		}
		return CreateMemOperand(memory.mPointer.WithOffset(offset), memory.mFlags, type, align, memory.mAAInfo, null, memory.mSyncScope,
			memory.mOrdering, memory.mFailureOrdering);
	}

	/// The same access to an address of which something else is known.
	public MachineMemOperand CreateMemOperand(MachineMemOperand memory, MachinePointerInfo pointer, LLT type) =>
		CreateMemOperand(pointer, memory.mFlags, type, memory.mBaseAlign, default, null, memory.mSyncScope, memory.mOrdering, memory.mFailureOrdering);

	/// A name that lives as long as the function, for MachineOperand.External.
	public String CreateSymbolName(StringView name)
	{
		let copy = new String(name);
		mStrings.Add(copy);
		return copy;
	}

	/// Marks the first and last blocks of each run in the same section.
	public void AssignSectionEnds()
	{
		if (mFirst == null)
			return;
		mFirst.mIsBeginSection = true;
		mLast.mIsEndSection = true;
		for (var block = mFirst.mNext; block != null; block = block.mNext)
			block.mIsBeginSection = block.mPrev.mIsEndSection = block.mSection != block.mPrev.mSection;
	}

	/// Mask without any preserved register.
	public uint8* CreateRegisterMask()
	{
		let mask = new:mAlloc uint8[mRegisterInfo.MaskSize]*;
		Internal.MemSet(mask, 0, mRegisterInfo.MaskSize);
		return mask;
	}

	/// The function deletes the instruction. Returns the index for a CFI_INSTRUCTION.
	public int AddFrameInst(MCCFIInstruction instruction)
	{
		mFrameInstructions.Add(instruction);
		return mFrameInstructions.Count - 1;
	}

	/// Number for an instruction that a debug instruction refers to.
	public int32 GetDebugInstrNum(MachineInstr inst)
	{
		if (inst.mDebugInstrNum == 0)
			inst.mDebugInstrNum = ++mDebugInstrCount;
		return inst.mDebugInstrNum;
	}

	public MachineJumpTableInfo GetOrCreateJumpTables(MachineJumpTableInfo.EntryKind kind) => mJumpTables ?? (mJumpTables = new .(kind));

	// Shortcuts

	public Register CreateVirtual(TargetRegisterClass regClass) => mRegInfo.CreateVirtual(regClass);
	public TargetRegisterClass GetClass(Register register) => mRegInfo.GetClass(register);
	public bool IsImmutableObject(int frameIndex) => mFrame.IsImmutable(frameIndex);
	public bool IsSpillSlotObject(int frameIndex) => mFrame[frameIndex].mIsSpillSlot;
	public bool IsAliasedObject(int frameIndex) => mFrame[frameIndex].mIsAliased;

	// Exceptions

	/// In the SjLj model, the numbers of the calls that lead to the landing pad that starts with a label.
	public Dictionary<MCSymbol, List<int>> mCallSiteLandingPads = new .() ~ DeleteDictionaryAndValues!(_);
	/// The numbers of calls by the label in front of them.
	public Dictionary<MCSymbol, int> mCallSiteBeginLabels = new .() ~ delete _;

	/// Notes what a block does with exceptions, and returns the label for its start.
	public MCSymbol AddLandingPad(MachineBasicBlock block, LandingPadInst inst)
	{
		let pad = GetLandingPad(block);
		pad.mLabel = mContext.CreateTempSymbol();
		// Number 0 is for cleanups. Without any other clause, they need no number.
		if (inst.mCleanup && (inst.NumOperands != 0))
			pad.mTypeIDs.Add(0);
		// The actions form a chain that starts at the last clause.
		for (int i = inst.NumOperands - 1; i >= 0; i--)
		{
			let clause = (Constant)inst.GetOperand(i);
			if (!clause.mType.IsArray)
			{
				pad.mTypeIDs.Add(GetTypeID(clause.StripPointerCasts() as GlobalValue));
				continue;
			}
			let filter = scope List<int>();
			for (int j < (int)clause.mType.NumElements)
				filter.Add(GetTypeID(clause.GetElement(j).StripPointerCasts() as GlobalValue));
			pad.mTypeIDs.Add(GetFilterID(filter));
		}
		return pad.mLabel;
	}

	public LandingPadInfo GetLandingPad(MachineBasicBlock block)
	{
		for (let pad in mLandingPads)
		{
			if (pad.mBlock == block)
				return pad;
		}
		let pad = new LandingPadInfo();
		pad.mBlock = block;
		mLandingPads.Add(pad);
		return pad;
	}

	public int GetTypeID(GlobalValue typeInfo)
	{
		let index = mTypeInfos.IndexOf(typeInfo);
		if (index >= 0)
			return index + 1;
		mTypeInfos.Add(typeInfo);
		return mTypeInfos.Count;
	}

	/// Filters that are the tail of a known filter share its place.
	public int GetFilterID(List<int> types)
	{
		for (let end in mFilterEnds)
		{
			let start = end - types.Count;
			if (start < 0)
				continue;
			bool isSame = true;
			for (int i < types.Count)
				isSame &= mFilterIDs[start + i] == types[i];
			if (isSame)
				return -(1 + start);
		}
		let id = -(1 + mFilterIDs.Count);
		mFilterIDs.AddRange(types);
		mFilterEnds.Add(mFilterIDs.Count);
		mFilterIDs.Add(0);
		return id;
	}
}
