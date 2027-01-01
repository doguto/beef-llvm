// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for sections of blocks and the map from blocks to addresses
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension AsmPrinter
{
	/// The labels at the start and the end of each section of the function. The end of the first one is only known after all blocks.
	public Dictionary<MBBSectionID, (MCSymbol mBegin, MCSymbol mEnd)> mSectionRanges = new .() ~ delete _;
	/// The label at the start of the current section, unless it is that of the function.
	MCSymbol mSectionBegin;
	/// The labels behind the calls of blocks.
	Dictionary<MachineBasicBlock, List<MCSymbol>> mCallEnds = new .() ~ DeleteDictionaryAndValues!(_);
	/// Whether the function has more than labels and comments.
	bool mHasRealCode;

	bool MapsAddresses => mMachine.mOptions.mBlockAddressMap;

	void StartSections()
	{
		mSectionRanges.Clear();
		mSectionBegin = null;
		mHasRealCode = false;
		for (let labels in mCallEnds.Values)
			delete labels;
		mCallEnds.Clear();
	}

	/// The entry block is always placed in the function section and is handled separately.
	static bool StartsOtherSection(MachineBasicBlock block) => block.mIsBeginSection && !block.IsEntry;

	void SwitchToBlockSection(MachineBasicBlock block)
	{
		if (!StartsOtherSection(block))
			return;
		mStreamer.SwitchSection(mObjectFile.GetBlockSection(block, mFunctionSection));
		mSectionBegin = block.Symbol;
	}

	void FinishBlockSection(MachineBasicBlock block)
	{
		// We must emit temporary symbol for the end of this basic block, if either we have BBLabels enabled or if this basic blocks marks the end of a section.
		if (MapsAddresses || block.mIsEndSection)
			mStreamer.EmitLabel(block.EndSymbol);
		if (!block.mIsEndSection)
			return;
		// The size directive for the section containing the entry block is handled separately by the function section.
		if (block.mSection != mFunc.FirstBlock.mSection)
		{
			mStreamer.EmitELFSize(mSectionBegin, MCBinaryExpr.CreateSub(block.EndSymbol, mSectionBegin, mContext));
			mSectionRanges[block.mSection] = (mBegin: mSectionBegin, mEnd: block.EndSymbol);
		}
		mExceptions.EndFrame();
	}

	/// Marks code that something else in the program prefetches.
	void EmitPrefetchTarget(MachineBasicBlock block, int32 call)
	{
		let symbol = mContext.GetOrCreateSymbol(scope $"__llvm_prefetch_target_{mFunc.mSource.Name}_{block.mUniqueID.Value.mBase}_{call}");
		// If the function is weak-linkage it may be replaced by a strong version, in which case the prefetch targets should also be replaced.
		mStreamer.EmitSymbolAttribute(symbol, mFunc.mSource.mLinkage.IsWeakForLinker ? .Weak : .Global);
		mStreamer.EmitLabel(symbol);
	}

	void EmitBlockInstructions(MachineBasicBlock block)
	{
		let targets = block.mPrefetchTargets;
		int nextTarget = 0;
		int32 calls = 0;
		void EmitTarget()
		{
			if ((targets != null) && (nextTarget < targets.Count) && (targets[nextTarget] == calls))
				EmitPrefetchTarget(block, targets[nextTarget++]);
		}
		for (let inst in block.Instructions)
		{
			EmitTarget();
			mHasRealCode |= !inst.IsPosition && !inst.IsImplicitDef && !inst.IsKill && !inst.IsDebugInstr;
			EmitAnyInstruction(inst);
			if (!inst.IsCall)
				continue;
			if (MapsAddresses)
			{
				let label = mContext.CreateTempSymbol(scope $"BB{mFunc.mNumber}_{block.mNumber}_CS");
				mStreamer.EmitLabel(label);
				if (mCallEnds.TryAdd(block, ?, var labels))
					*labels = new .();
				(*labels).Add(label);
			}
			calls++;
		}
		// Emit the last prefetch target in case the last instruction was a call.
		EmitTarget();
	}

	void EmitDifference(MCSymbol hi, MCSymbol lo) => mStreamer.EmitULEB128Value(MCBinaryExpr.CreateSub(hi, lo, mContext));

	/// Tells more about the end of a block, which helps to make sense of samples of addresses.
	static uint32 GetBlockMetadata(MachineBasicBlock block)
	{
		let last = block.mLast;
		uint32 result = block.IsReturnBlock ? 1 : 0;
		if ((last != null) && block.mFunc.mInstrInfo.IsTailCall(last))
			result |= 2;
		if (block.mIsEHPad)
			result |= 4;
		if (block.CanFallThrough)
			result |= 8;
		if ((last != null) && last.IsIndirectBranch)
			result |= 16;
		return result;
	}

	void EmitAddressMap()
	{
		if (!mHasRealCode)
			return;
		if (!MapsAddresses)
		{
			if (CodeGenTuning.sAsksForProfileInMap)
				Console.Error.WriteLine(scope $"warning: <unknown>:0: pgo-analysis-map is enabled for function {mFunc.mSource.Name} but it does not have labels");
			return;
		}
		uint32 flags = ELF.SHF_LINK_ORDER;
		StringView group = "";
		if (mFunctionSection.mGroup != null)
		{
			group = mFunctionSection.mGroup.mName;
			flags |= ELF.SHF_GROUP;
		}
		CFGProfile profile = null;
		if ((mMachine.mOptions.mBlockSections == .List) && CodeGenTuning.sMapsProfile)
			profile = mMachine.GetBlockSectionsProfile(mFunc.mSource.mModule).Get(mFunc.mSource.Name)?.mCFG;
		let hasFrequencies = CodeGenTuning.sMapsFrequencies, hasProbabilities = CodeGenTuning.sMapsProbabilities;
		let skipsBlocks = CodeGenTuning.sSkipsBlocksInMap;
		if ((hasFrequencies || hasProbabilities) && skipsBlocks)
		{
			ReportError("BB entries info is required for BBFreq and BrProb features");
			return;
		}
		let hasRanges = mFunc.mHasSections && (mSectionRanges.Count > 1);
		let hasCalls = !mCallEnds.IsEmpty;
		int features = 0;
		void AddFeature(int bit, bool isEnabled)
		{
			if (isEnabled)
				features |= 1 << bit;
		}
		AddFeature(0, CodeGenTuning.sMapsEntryCount);
		AddFeature(1, hasFrequencies);
		AddFeature(2, hasProbabilities);
		AddFeature(3, hasRanges);
		AddFeature(4, skipsBlocks);
		AddFeature(5, hasCalls);
		AddFeature(7, profile != null);

		mStreamer.PushSection();
		mStreamer.SwitchSection(mContext.GetELFSection(".llvm_bb_addr_map", ELF.SHT_LLVM_BB_ADDR_MAP, flags, 0, group, true, mFunctionSection.mUniqueID, mFunctionSection.mBegin));
		Comment("version");
		mStreamer.EmitInt8(5);
		Comment("feature");
		mStreamer.EmitIntValue((.)features, 2);
		MCSymbol previousEnd = mFunctionBegin;
		if (hasRanges)
		{
			Comment("number of basic block ranges");
			mStreamer.EmitULEB128IntValue((.)mSectionRanges.Count);
		}
		else
		{
			Comment("function address");
			mStreamer.EmitSymbolValue(mFunctionBegin, mContext.mAsmInfo.mCodePointerSize);
			Comment("number of basic blocks");
			mStreamer.EmitULEB128IntValue((.)mFunc.BlockCount);
		}
		for (let block in mFunc.Blocks)
		{
			let symbol = block.IsEntry ? mFunctionBegin : block.Symbol;
			if (hasRanges && (block.mIsBeginSection || block.IsEntry))
			{
				Comment("base address");
				mStreamer.EmitSymbolValue(symbol, mContext.mAsmInfo.mCodePointerSize);
				Comment("number of basic blocks");
				uint64 count = 1;
				for (var other = block; !other.mIsEndSection; other = other.mNext)
					count++;
				mStreamer.EmitULEB128IntValue(count);
				previousEnd = symbol;
			}
			if (!skipsBlocks)
			{
				Comment("BB id");
				mStreamer.EmitULEB128IntValue((.)block.mUniqueID.Value.mBase);
				// Emit the basic block offset relative to the end of the previous block. This is zero unless the block is padded due to alignment.
				EmitDifference(symbol, previousEnd);
				MCSymbol current = symbol;
				if (hasCalls)
				{
					mCallEnds.TryGetValue(block, let labels);
					Comment("number of callsites");
					mStreamer.EmitULEB128IntValue((.)(labels?.Count ?? 0));
					if (labels != null)
					{
						for (let label in labels)
						{
							EmitDifference(label, current);
							current = label;
						}
					}
				}
				// Emit the offset to the end of the block, which can be used to compute the total block size.
				EmitDifference(block.EndSymbol, current);
				mStreamer.EmitULEB128IntValue(GetBlockMetadata(block));
			}
			previousEnd = block.EndSymbol;
		}
		if (CodeGenTuning.sMapsEntryCount)
		{
			Comment("function entry count");
			mStreamer.EmitULEB128IntValue(mFunc.mSource.EntryCount?.mValue.ZExtValue ?? 0);
		}
		if (hasFrequencies || hasProbabilities)
			EmitMapProfile(hasFrequencies, hasProbabilities, profile);
		mStreamer.PopSection();
	}

	void EmitMapProfile(bool hasFrequencies, bool hasProbabilities, CFGProfile profile)
	{
		let dominators = scope MachineDominatorTree(mFunc);
		let loops = scope MachineLoopInfo(dominators);
		let frequencies = scope MachineBlockFrequencyInfo(mFunc, loops);
		for (let block in mFunc.Blocks)
		{
			if (hasFrequencies)
			{
				Comment("basic block frequency");
				mStreamer.EmitULEB128IntValue(frequencies[block].mValue);
				if (profile != null)
				{
					Comment("basic block frequency (propeller)");
					mStreamer.EmitULEB128IntValue(profile.GetBlockCount(block.mUniqueID.Value));
				}
			}
			if (!hasProbabilities)
				continue;
			Comment("basic block successor count");
			mStreamer.EmitULEB128IntValue((.)block.mSuccessors.Count);
			for (let successor in block.mSuccessors)
			{
				Comment("successor BB ID");
				mStreamer.EmitULEB128IntValue((.)successor.mUniqueID.Value.mBase);
				Comment("successor branch probability");
				mStreamer.EmitULEB128IntValue(block.GetSuccessorProbability(block.mSuccessors.IndexOf(successor)).Numerator);
				if (profile != null)
				{
					Comment("successor branch frequency (propeller)");
					mStreamer.EmitULEB128IntValue(profile.GetEdgeCount(block.mUniqueID.Value, successor.mUniqueID.Value));
				}
			}
		}
	}
}
