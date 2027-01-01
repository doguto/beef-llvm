// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/BranchFolding.cpp and llvm/lib/CodeGen/BranchFolding.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Merges the same instructions at the ends of blocks, removes needless branches and blocks, and moves instructions that both successors of a block
/// start with into that block.
class BranchFolder
{
	const int cMinTailLength = 3;

	/// A block whose end may be the same as that of others.
	struct Candidate
	{
		public uint32 mHash;
		public MachineBasicBlock mBlock;
		/// The position of the branch that was removed from it.
		public MDNode mBranchLocation;
	}

	/// The common end of a candidate, given by its index.
	struct Tail
	{
		public int mCandidate;
		public MachineInstr mStart;
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MachineRegisterInfo mRegInfo;
	readonly MachineBlockFrequencyInfo mFrequencies;
	readonly bool mMergesTails, mHoists;
	readonly int mMinTailLength;
	/// Null unless the loops must be kept up to date.
	MachineLoopInfo mLoops;
	bool mIsAfterPlacement;
	bool mUpdatesLiveIns;
	LivePhysRegs mLiveRegs ~ delete _;
	/// The funclet of each block. Empty if there are none.
	Dictionary<MachineBasicBlock, int32> mScopes = new .() ~ delete _;
	List<Candidate> mCandidates = new .() ~ delete _;
	List<Tail> mTails = new .() ~ delete _;
	/// Blocks that were one of too many candidates.
	HashSet<MachineBasicBlock> mTried = new .() ~ delete _;

	public this(MachineFunction func, MachineBlockFrequencyInfo frequencies, bool mergesTails, bool hoists, int minTailLength = 0)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
		mFrequencies = frequencies;
		mMergesTails = CodeGenTuning.sEnableTailMerge ?? mergesTails;
		mHoists = hoists;
		mMinTailLength = (minTailLength != 0) ? minTailLength : cMinTailLength;
		mLiveRegs = new .(mRegisterInfo);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations)
			scope BranchFolder(func, manager.Frequencies, true, true).Optimize();
	}

	/// Returns whether something changed.
	public bool Optimize(MachineLoopInfo loops = null, bool isAfterPlacement = false)
	{
		EHScopes.GetMembership(mFunc, mScopes);
		mTried.Clear();
		mLoops = loops;
		mIsAfterPlacement = isAfterPlacement;
		mUpdatesLiveIns = mFunc.Has(.TracksLiveness);
		bool hasChanged = false;
		bool changed = true;
		while (changed)
		{
			changed = mMergesTails && MergeTails();
			if (!mIsAfterPlacement || changed)
				changed |= OptimizeBranches();
			if (mHoists)
			{
				MachineBasicBlock next = null;
				for (var block = mFunc.FirstBlock; block != null; block = next)
				{
					next = block.mNext;
					changed |= HoistCommonCode(block);
				}
			}
			hasChanged |= changed;
		}
		return RemoveDeadJumpTables() || hasChanged;
	}

	bool RemoveDeadJumpTables()
	{
		if (mFunc.mJumpTables == null)
			return false;
		let tables = mFunc.mJumpTables.mTables;
		let used = scope BitVector(tables.Count);
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsJumpTable)
						used.Add(operand.Index);
				}
			}
		}
		for (int i < tables.Count)
		{
			if (!used[i])
				tables[i].Clear();
		}
		return !used.IsFull;
	}

	void RemoveDeadBlock(MachineBasicBlock block)
	{
		mTried.Remove(block);
		mScopes.Remove(block);
		mLoops?.RemoveBlock(block);
		block.Erase();
	}

	// Common ends of blocks

	/// The order of the candidates depends on this.
	static uint32 GetHash(MachineBasicBlock block)
	{
		var inst = block.LastBundle;
		while ((inst != null) && inst.IsDebugInstr)
			inst = inst.PrevBundle;
		if (inst == null)
			return 0;
		var hash = (uint32)inst.Opcode;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			uint32 value = 0;
			switch (operand.mKind)
			{
			case .Register: value = operand.Reg.mID;
			case .Immediate: value = (uint32)operand.Imm;
			case .Block: value = (uint32)operand.Block.mNumber;
			case .FrameIndex, .ConstantPoolIndex, .JumpTable: value = (uint32)operand.Index;
			case .Global, .ExternalSymbol: value = (uint32)operand.Offset;
			default:
			}
			hash &+= ((value << 3) | (uint32)operand.mKind.Underlying) << (i & 31);
		}
		return hash;
	}

	static bool IsReal(MachineInstr inst) => !inst.IsDebugInstr && !inst.IsCFIInstruction;

	/// The real instruction in front of one, where null stands for the end of the block. Null if there is none.
	static MachineInstr GetPreviousReal(MachineBasicBlock block, MachineInstr inst)
	{
		var previous = block.GetPrevious(inst);
		while ((previous != null) && !IsReal(previous))
			previous = previous.PrevBundle;
		return previous;
	}

	/// Returns how many instructions at the end are the same, and the first ones of them.
	static int GetCommonLength(MachineBasicBlock a, MachineBasicBlock b, out MachineInstr startA, out MachineInstr startB)
	{
		startA = startB = null;
		int length = 0;
		while (true)
		{
			let instA = GetPreviousReal(a, startA);
			let instB = GetPreviousReal(b, startB);
			// Merging inline assembly would only lead to surprises.
			if ((instA == null) || (instB == null) || !instA.IsIdenticalTo(instB) || instA.IsInlineAsm || instA.mFlags.HasFlag(.NoMerge) ||
				instB.mFlags.HasFlag(.NoMerge))
				return length;
			startA = instA;
			startB = instB;
			length++;
		}
	}

	static int GetTerminatorCount(MachineBasicBlock block)
	{
		int count = 0;
		for (var inst = block.LastBundle; (inst != null) && inst.IsTerminator; inst = inst.PrevBundle)
			count++;
		return count;
	}

	static bool EndsInUnreachable(MachineBasicBlock block)
	{
		if (!block.mSuccessors.IsEmpty)
			return false;
		let last = block.LastBundle;
		return (last == null) || (!last.IsReturn && !last.IsIndirectBranch);
	}

	static bool FallsThroughOnBothSides(MachineBasicBlock block) =>
		(block.mSuccessors.IsEmpty || block.CanFallThrough) && (block.mPrev != null) && block.mPrev.CanFallThrough;

	bool IsWorthMerging(MachineBasicBlock a, MachineBasicBlock b, MachineBasicBlock successor, MachineBasicBlock pred, out int length,
		out MachineInstr startA, out MachineInstr startB)
	{
		// It is never profitable to merge blocks from two different funclets.
		if (!mScopes.IsEmpty && (mScopes[a] != mScopes[b]))
		{
			length = 0;
			startA = null;
			startB = null;
			return false;
		}
		length = GetCommonLength(a, b, out startA, out startB);
		if (length == 0)
			return false;
		// Debug instructions at the start of the block go with the rest.
		if (MachineBasicBlock.SkipDebugForward(a.mFirst, false) == startA)
			startA = a.mFirst;
		if (MachineBasicBlock.SkipDebugForward(b.mFirst, false) == startB)
			startB = b.mFirst;
		let isWholeA = startA == a.mFirst, isWholeB = startB == b.mFirst;
		// More than terminators in common with the block that falls through: no new branch is needed.
		if (((a == pred) || (b == pred)) && (!mIsAfterPlacement || (a.mSuccessors.Count == 1)) && (length > GetTerminatorCount((a == pred) ? b : a)))
			return true;
		if (isWholeA && isWholeB && EndsInUnreachable(a) && EndsInUnreachable(b))
			return true;
		// One block can fall through into the other one.
		if ((a.IsLayoutSuccessor(b) && isWholeB) || (b.IsLayoutSuccessor(a) && isWholeA))
			return true;
		if (mIsAfterPlacement && isWholeA && isWholeB && (!FallsThroughOnBothSides(a) || !FallsThroughOnBothSides(b)))
			return true;
		// The branch to the successor becomes common as well.
		int effective = length;
		if ((successor != null) && (a != pred) && (b != pred) && ((a.mSuccessors.Count == 1) || !mIsAfterPlacement) && !a.LastBundle.IsBarrier &&
			!b.LastBundle.IsBarrier)
			effective++;
		return (effective >= mMinTailLength) || ((effective >= 2) && (isWholeA || isWholeB) && a.ShouldOptimizeForSize(mFrequencies) && b.ShouldOptimizeForSize(mFrequencies));
	}

	/// Finds the candidates with the hash that have the longest end in common with one of them.
	void FindSameTails(uint32 hash, MachineBasicBlock successor, MachineBasicBlock pred)
	{
		int longest = 0;
		mTails.Clear();
		int best = mCandidates.Count - 1;
		for (int i = mCandidates.Count - 1; (i > 0) && (mCandidates[i].mHash == hash); i--)
		{
			for (int k = i - 1; (k >= 0) && (mCandidates[k].mHash == hash); k--)
			{
				if (!IsWorthMerging(mCandidates[i].mBlock, mCandidates[k].mBlock, successor, pred, let length, let startA, let startB))
					continue;
				if (length > longest)
				{
					mTails.Clear();
					longest = length;
					best = i;
					mTails.Add(.() { mCandidate = i, mStart = startA });
				}
				if ((best == i) && (length == longest))
					mTails.Add(.() { mCandidate = k, mStart = startB });
			}
		}
	}

	/// Gives a block its branch to the successor back.
	void FixTail(MachineBasicBlock block, MachineBasicBlock successor, MDNode branchLocation)
	{
		let condition = scope List<MachineOperand>();
		let location = block.FindBranchDebugLoc() ?? branchLocation;
		if ((block.mNext != null) && !mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition, true) && (target == block.mNext) &&
			!condition.IsEmpty && (otherwise == null) && !mInstrInfo.ReverseBranchCondition(condition))
		{
			mInstrInfo.RemoveBranch(block);
			mInstrInfo.InsertBranch(block, successor, null, condition, location);
			return;
		}
		mInstrInfo.InsertBranch(block, successor, null, .(), location);
	}

	void RemoveCandidates(uint32 hash, MachineBasicBlock successor, MachineBasicBlock pred, MDNode branchLocation)
	{
		while (!mCandidates.IsEmpty && (mCandidates.Back.mHash == hash))
		{
			let block = mCandidates.PopBack().mBlock;
			if ((successor != null) && (block != pred))
				FixTail(block, successor, branchLocation);
		}
	}

	bool IsWholeBlock(Tail tail) => tail.mStart == mCandidates[tail.mCandidate].mBlock.mFirst;

	static int EstimateTime(MachineBasicBlock block, MachineInstr end)
	{
		int time = 0;
		for (var inst = block.mFirst; inst != end; inst = inst.NextBundle)
		{
			if (IsReal(inst))
				time += inst.IsCall ? 10 : inst.MayLoadOrStore ? 2 : 1;
		}
		return time;
	}

	MachineBasicBlock Split(MachineBasicBlock block, MachineInstr start, BasicBlock source)
	{
		if (!mInstrInfo.IsLegalToSplitBlockAt(block, start))
			return null;
		let added = mFunc.CreateBlock(source);
		mFunc.InsertBlock(added, block.mNext);
		added.TransferSuccessors(block);
		block.AddSuccessor(added);
		added.Splice(null, block, start, null);
		if (let loop = mLoops?.GetLoop(block))
			mLoops.AddBlock(added, loop);
		mFrequencies[added] = mFrequencies[block];
		if (mScopes.TryGetValue(block, let scopeNumber))
			mScopes[added] = scopeNumber;
		if (mUpdatesLiveIns)
			mLiveRegs.ComputeAndAddLiveIns(added);
		return added;
	}

	/// Splits one of the blocks so that the common end is a block of its own. Returns its index, or -1.
	int CreateTailBlock(ref MachineBasicBlock pred, MachineBasicBlock successor)
	{
		int chosen = 0;
		int leastTime = int.MaxValue;
		for (int i < mTails.Count)
		{
			// The block that falls through is best.
			let block = mCandidates[mTails[i].mCandidate].mBlock;
			if (block == pred)
			{
				chosen = i;
				break;
			}
			let time = EstimateTime(block, mTails[i].mStart);
			if (time <= leastTime)
			{
				leastTime = time;
				chosen = i;
			}
		}
		var candidate = ref mCandidates[mTails[chosen].mCandidate];
		let source = ((successor != null) && (candidate.mBlock.mSuccessors.Count == 1)) ? successor.mSource : candidate.mBlock.mSource;
		let added = Split(candidate.mBlock, mTails[chosen].mStart, source);
		if (added == null)
			return -1;
		if (pred == candidate.mBlock)
			pred = added;
		candidate.mBlock = added;
		mTails[chosen].mStart = added.mFirst;
		return chosen;
	}

	/// The successors of the common block are as probable as they were for all blocks together.
	void SetEdgeProbabilities(MachineBasicBlock block)
	{
		let frequencies = scope BlockFrequency[block.mSuccessors.Count];
		var sum = BlockFrequency(0);
		for (let tail in mTails)
		{
			let source = mCandidates[tail.mCandidate].mBlock;
			let frequency = mFrequencies[source];
			sum = sum + frequency;
			if (frequencies.Count <= 1)
				continue;
			for (int i < frequencies.Count)
				frequencies[i] = frequencies[i] + frequency * source.GetSuccessorProbability(source.mSuccessors.IndexOf(block.mSuccessors[i]));
		}
		mFrequencies[block] = sum;
		if (frequencies.Count <= 1)
			return;
		var edgeSum = BlockFrequency(0);
		for (let frequency in frequencies)
			edgeSum = edgeSum + frequency;
		if (edgeSum.mValue == 0)
			return;
		for (int i < frequencies.Count)
			block.SetSuccessorProbability(i, .Get(frequencies[i].mValue, edgeSum.mValue));
	}

	/// Lets the instructions of the common block stand for those of another one as well.
	void MergeOperations(MachineInstr start, MachineBasicBlock common)
	{
		let block = start.mParent;
		var kept = common.LastBundle;
		for (var inst = block.LastBundle; inst != start.PrevBundle; inst = inst.PrevBundle)
		{
			if (!IsReal(inst))
				continue;
			while (!IsReal(kept))
				kept = kept.PrevBundle;
			if (kept.MayLoadOrStore)
				kept.CloneMergedMemOperands(scope .() { kept, inst }, mFunc);
			for (int i < kept.NumOperands)
			{
				if (kept[i].IsReg && kept[i].IsUndef && !inst[i].IsUndef)
					kept[i].IsUndef = false;
			}
			kept = kept.PrevBundle;
		}
	}

	void MergeCommonTails(int chosen)
	{
		let common = mCandidates[mTails[chosen].mCandidate].mBlock;
		// The next instruction of each block.
		let next = scope MachineInstr[mTails.Count];
		for (int i < mTails.Count)
		{
			next[i] = mTails[i].mStart;
			if (i != chosen)
				MergeOperations(mTails[i].mStart, common);
		}
		for (let inst in common.Instructions)
		{
			if (!IsReal(inst))
				continue;
			var location = inst.mDebugLoc;
			for (int i < next.Count)
			{
				if (i == chosen)
					continue;
				while (!IsReal(next[i]))
					next[i] = next[i].NextBundle;
				location = DebugInfo.GetMergedLocation(location, next[i].mDebugLoc);
				next[i] = next[i].NextBundle;
			}
			inst.mDebugLoc = location;
		}
		if (!mUpdatesLiveIns)
			return;
		// An operand may have been undefined in some blocks only.
		let liveIns = scope LivePhysRegs(mRegisterInfo);
		liveIns.ComputeLiveIns(common);
		for (let pred in common.mPredecessors)
		{
			mLiveRegs.Clear();
			mLiveRegs.AddLiveOuts(pred);
			let before = pred.FirstTerminator;
			for (let register in liveIns)
			{
				if (!mLiveRegs.IsAvailable(mRegInfo, register))
					continue;
				bool isPart = false;
				for (let outer in mRegisterInfo.SuperRegs(register))
					isPart |= liveIns.Contains(outer) && !mRegInfo.IsReserved(outer);
				if (!isPart)
					mFunc.Build(pred, before, TargetOpcode.IMPLICIT_DEF).Def(.(register));
			}
		}
		common.mLiveIns.Clear();
		liveIns.AddToLiveIns(common);
	}

	void ReplaceTail(MachineInstr start, MachineBasicBlock target)
	{
		if (mUpdatesLiveIns)
		{
			// What the target needs must be defined on this way as well.
			let block = start.mParent;
			mLiveRegs.Clear();
			mLiveRegs.AddLiveOuts(block);
			for (var inst = block.LastBundle; inst != start.PrevBundle; inst = inst.PrevBundle)
				mLiveRegs.StepBackward(inst);
			for (let liveIn in target.mLiveIns)
			{
				if (mLiveRegs.IsAvailable(mRegInfo, liveIn.mRegister))
					mFunc.Build(block, start, TargetOpcode.IMPLICIT_DEF).Def(.(liveIn.mRegister));
			}
		}
		mInstrInfo.ReplaceTailWithBranchTo(start, target);
	}

	/// Which of the common ends the other blocks should branch to, or -1 if there is no suitable whole block.
	int ChooseTail(MachineBasicBlock pred)
	{
		if (mTails.Count == 2)
		{
			// No branch is needed between neighbors.
			for (int i = 1; i >= 0; i--)
			{
				let block = mCandidates[mTails[i].mCandidate].mBlock;
				if (mCandidates[mTails[1 - i].mCandidate].mBlock.IsLayoutSuccessor(block) && IsWholeBlock(mTails[i]) && !block.mIsEHPad)
					return i;
			}
		}
		int chosen = -1;
		for (int i < mTails.Count)
		{
			let block = mCandidates[mTails[i].mCandidate].mBlock;
			let isWhole = IsWholeBlock(mTails[i]);
			if (((block == mFunc.FirstBlock) || block.mIsEHPad) && isWhole)
				continue;
			if (block == pred)
				return isWhole ? i : -1;
			if (isWhole)
				chosen = i;
		}
		return chosen;
	}

	/// Merges the ends of the candidates, which lead to the successor, or nowhere if it is null. pred is the block that falls through to it.
	bool MergeCandidates(MachineBasicBlock successor, MachineBasicBlock fallThrough)
	{
		var pred = fallThrough;
		bool changed = false;
		mCandidates.Sort(scope (a, b) => (a.mHash != b.mHash) ? a.mHash <=> b.mHash : a.mBlock.mNumber <=> b.mBlock.mNumber);
		while (mCandidates.Count > 1)
		{
			let hash = mCandidates.Back.mHash;
			let location = mCandidates.Back.mBranchLocation;
			FindSameTails(hash, successor, pred);
			if (mTails.IsEmpty)
			{
				RemoveCandidates(hash, successor, pred, location);
				continue;
			}
			var chosen = ChooseTail(pred);
			if (chosen < 0)
				chosen = CreateTailBlock(ref pred, successor);
			if (chosen < 0)
			{
				RemoveCandidates(hash, successor, pred, location);
				continue;
			}
			let common = mCandidates[mTails[chosen].mCandidate].mBlock;
			SetEdgeProbabilities(common);
			MergeCommonTails(chosen);
			// They are sorted by their index, the highest first.
			for (int i < mTails.Count)
			{
				if (i == chosen)
					continue;
				ReplaceTail(mTails[i].mStart, common);
				mCandidates.RemoveAt(mTails[i].mCandidate);
			}
			changed = true;
		}
		return changed;
	}

	void LimitCandidates()
	{
		if (mCandidates.Count < CodeGenTuning.sTailMergeThreshold)
			return;
		for (let candidate in mCandidates)
			mTried.Add(candidate.mBlock);
	}

	bool MergeTails()
	{
		bool changed = false;
		// Blocks without successors, like those that return.
		mCandidates.Clear();
		for (let block in mFunc.Blocks)
		{
			if (mCandidates.Count == CodeGenTuning.sTailMergeThreshold)
				break;
			if (block.mSuccessors.IsEmpty && !mTried.Contains(block))
				mCandidates.Add(.() { mHash = GetHash(block), mBlock = block, mBranchLocation = block.FindBranchDebugLoc() });
		}
		LimitCandidates();
		if (mCandidates.Count >= 2)
			changed |= MergeCandidates(null, null);

		// The predecessors of each block, whose branches to it are removed for the comparison.
		let seen = scope HashSet<MachineBasicBlock>();
		for (var block = mFunc.FirstBlock.mNext; block != null; block = block.mNext)
		{
			if (block.mPredecessors.Count < 2)
				continue;
			mCandidates.Clear();
			MachineLoop loop = null;
			if (mIsAfterPlacement && (mLoops != null))
			{
				loop = mLoops.GetLoop(block);
				if ((loop != null) && (loop.Header == block))
					continue;
			}
			seen.Clear();
			for (let pred in block.mPredecessors)
			{
				if (mCandidates.Count == CodeGenTuning.sTailMergeThreshold)
					break;
				if (mTried.Contains(pred) || (pred == block) || !seen.Add(pred) || pred.HasEHPadSuccessor || pred.MayHaveInlineAsmBr ||
					(mIsAfterPlacement && (mLoops != null) && (mLoops.GetLoop(pred) != loop)))
					continue;
				AddPredecessor(pred, block);
			}
			LimitCandidates();
			if (mCandidates.Count >= 2)
				changed |= MergeCandidates(block, block.mPrev);
			// The merge may have changed the previous block.
			if ((mCandidates.Count == 1) && (mCandidates[0].mBlock != block.mPrev))
				FixTail(mCandidates[0].mBlock, block, mCandidates[0].mBranchLocation);
		}
		return changed;
	}

	void AddPredecessor(MachineBasicBlock pred, MachineBasicBlock block)
	{
		let condition = scope List<MachineOperand>();
		if (mInstrInfo.AnalyzeBranch(pred, let target, var otherwise, condition, true))
			return;
		if (!condition.IsEmpty && (target == block))
		{
			if (mInstrInfo.ReverseBranchCondition(condition))
				return;
			if (otherwise == null)
				otherwise = pred.mNext;
		}
		let location = pred.FindBranchDebugLoc();
		if ((target != null) && (condition.IsEmpty || (otherwise != null)))
		{
			mInstrInfo.RemoveBranch(pred);
			if (!condition.IsEmpty)
				mInstrInfo.InsertBranch(pred, (target == block) ? otherwise : target, null, condition, location);
		}
		mCandidates.Add(.() { mHash = GetHash(pred), mBlock = pred, mBranchLocation = location });
	}

	// Branches

	bool OptimizeBranches()
	{
		bool changed = false;
		mFunc.RenumberBlocks();
		MachineBasicBlock next = null;
		for (var block = mFunc.FirstBlock.mNext; block != null; block = next)
		{
			next = block.mNext;
			changed |= OptimizeBlock(block);
			if (block.mPredecessors.IsEmpty && !block.mIsMachineBlockAddressTaken && !block.mIsEHPad)
			{
				RemoveDeadBlock(block);
				changed = true;
			}
		}
		return changed;
	}

	static bool IsEmpty(MachineBasicBlock block) => block.FirstNonDebug == null;

	/// Whether it is better if the block at the end of the function is a and not b.
	static bool IsBetterFallThrough(MachineBasicBlock a, MachineBasicBlock b)
	{
		let lastA = a.LastNonDebug, lastB = b.LastNonDebug;
		if ((lastA == null) || (lastB == null))
			return false;
		// A successor should come behind the other one.
		if (a.IsSuccessor(b))
			return true;
		// A call at the end is probably to a function that does not return.
		return !b.IsSuccessor(a) && lastB.IsCall && !lastA.IsCall;
	}

	void CopyDebugInstrs(MachineBasicBlock from, MachineBasicBlock to, MachineInstr before)
	{
		for (let inst in from.AllInstructions)
		{
			if (inst.IsDebugInstr)
				mInstrInfo.Duplicate(to, before, inst);
		}
	}

	/// The neighbors keep what the debug instructions of an empty block say.
	void SalvageDebugInstrs(MachineBasicBlock block)
	{
		if (block.mFirst == null)
			return;
		for (let successor in block.mSuccessors)
		{
			if (successor.mPredecessors.Count == 1)
				CopyDebugInstrs(block, successor, successor.SkipPHIsAndLabels(successor.mFirst));
		}
		for (let pred in block.mPredecessors)
		{
			if (pred.mSuccessors.Count == 1)
				CopyDebugInstrs(block, pred, pred.FirstTerminator);
		}
	}

	/// Adds the landing pads and the like among the successors of a block to those of another one.
	static void CopyOtherSuccessors(MachineBasicBlock from, MachineBasicBlock to)
	{
		for (int i < from.mSuccessors.Count)
		{
			let successor = from.mSuccessors[i];
			if ((successor != to) && !to.IsSuccessor(successor))
				to.CopySuccessor(from, i);
		}
	}

	void ReplaceInJumpTables(MachineBasicBlock old, MachineBasicBlock replacement)
	{
		if (mFunc.mJumpTables == null)
			return;
		for (let table in mFunc.mJumpTables.mTables)
		{
			for (var target in ref table)
			{
				if (target == old)
					target = replacement;
			}
		}
	}

	/// Replaces the branches at the end of a block.
	void SetBranch(MachineBasicBlock block, MachineBasicBlock target, MachineBasicBlock otherwise, List<MachineOperand> condition)
	{
		let location = block.FindBranchDebugLoc();
		mInstrInfo.RemoveBranch(block);
		mInstrInfo.InsertBranch(block, target, otherwise, condition, location);
	}

	bool OptimizeBlock(MachineBasicBlock block)
	{
		bool changed = false;
		while (OptimizeBlock(block, ref changed))
			changed = true;
		return changed;
	}

	/// Does one step. Returns whether the block should be looked at again.
	bool OptimizeBlock(MachineBasicBlock block, ref bool changed)
	{
		let next = block.mNext;
		let condition = scope List<MachineOperand>();
		let isUnknown = mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition, true);

		// Make sure that the block and the next one belong to the same funclet.
		let isSameScope = mScopes.IsEmpty || (next == null) || (mScopes[block] == mScopes[next]);
		if (IsEmpty(block) && !block.mIsEHPad && !block.HasAddressTaken && isSameScope)
		{
			SalvageDebugInstrs(block);
			// Dead blocks go elsewhere.
			if (block.mPredecessors.IsEmpty || (next == null) || next.mIsEHPad || !block.IsSuccessor(next))
				return false;
			while (!block.mPredecessors.IsEmpty)
				block.mPredecessors.Back.ReplaceUsesOfBlockWith(block, next);
			CopyOtherSuccessors(block, next);
			ReplaceInJumpTables(block, next);
			changed = true;
			return false;
		}

		let previous = block.mPrev;
		let priorCondition = scope List<MachineOperand>();
		let isPriorUnknown = mInstrInfo.AnalyzeBranch(previous, var priorTarget, var priorOtherwise, priorCondition, true);
		if (!isPriorUnknown)
		{
			// Both ways lead to the same block.
			if ((priorTarget != null) && (priorTarget == priorOtherwise))
			{
				let location = previous.FindBranchDebugLoc();
				mInstrInfo.RemoveBranch(previous);
				if (priorTarget != block)
					mInstrInfo.InsertBranch(previous, priorTarget, null, .(), location);
				return true;
			}
			// The previous block only leads here, and nobody else does.
			if (priorCondition.IsEmpty && (priorTarget == null) && (block.mPredecessors.Count == 1) && (previous.mSuccessors.Count == 1) &&
				previous.IsSuccessor(block) && !block.HasAddressTaken && !block.mIsEHPad)
			{
				RemoveDuplicateDebugInstrs(previous, block);
				previous.Splice(null, block, block.mFirst, null);
				previous.RemoveSuccessor(0);
				previous.TransferSuccessors(block);
				changed = true;
				return false;
			}
			// A branch to the next block is not needed.
			if ((priorTarget == block) && (priorOtherwise == null))
			{
				mInstrInfo.RemoveBranch(previous);
				return true;
			}
			if (priorOtherwise == block)
			{
				SetBranch(previous, priorTarget, null, priorCondition);
				return true;
			}
			let reversed = scope List<MachineOperand>();
			reversed.AddRange(priorCondition);
			if ((priorTarget == block) && !mInstrInfo.ReverseBranchCondition(reversed))
			{
				SetBranch(previous, priorOtherwise, null, reversed);
				return true;
			}
			// The previous block could fall through to its other successor if this block, which leads nowhere, was not between them.
			if (block.mSuccessors.IsEmpty && !priorCondition.IsEmpty && (priorOtherwise == null) && (priorTarget == next) && !block.CanFallThrough)
			{
				if ((next != mFunc.LastBlock) || IsBetterFallThrough(priorTarget, block))
				{
					reversed.Clear();
					reversed.AddRange(priorCondition);
					if (!mInstrInfo.ReverseBranchCondition(reversed))
					{
						SetBranch(previous, block, null, reversed);
						block.MoveAfter(mFunc.LastBlock);
						changed = true;
						return false;
					}
				}
			}
		}

		if (UseConditionalTailCalls(block))
		{
			changed = true;
			return false;
		}

		if (!isUnknown)
		{
			// The branch at the end of a loop of one block should be the conditional one.
			if ((target != null) && (otherwise == block) && (target != block))
			{
				let reversed = scope List<MachineOperand>();
				reversed.AddRange(condition);
				if (!mInstrInfo.ReverseBranchCondition(reversed))
				{
					SetBranch(block, otherwise, target, reversed);
					return true;
				}
			}
			// Predecessors can go to where the only branch leads at once.
			if ((target != null) && condition.IsEmpty && (otherwise == null) && block.FirstNonDebug.IsBranch && (target != block) &&
				!block.HasAddressTaken && !block.mIsEHPad)
			{
				let location = block.FindBranchDebugLoc();
				mInstrInfo.RemoveBranch(block);
				if (IsEmpty(block))
					block.Erase(block.mFirst, null);
				if ((block.mFirst == null) && BypassBlock(block, target, isPriorUnknown, ref priorTarget, ref priorOtherwise, priorCondition, ref changed))
					return false;
				mInstrInfo.InsertBranch(block, target, null, condition, location);
			}
		}

		return !previous.CanFallThrough && FindBetterPlace(block, next, isUnknown, target, otherwise, ref changed);
	}

	/// Lets the predecessors of a block that has become empty branch to its target. Returns whether nobody needs it any more.
	bool BypassBlock(MachineBasicBlock block, MachineBasicBlock target, bool isPriorUnknown, ref MachineBasicBlock priorTarget,
		ref MachineBasicBlock priorOtherwise, List<MachineOperand> priorCondition, ref bool changed)
	{
		let previous = block.mPrev;
		let fallsThrough = previous.CanFallThrough;
		if (fallsThrough && isPriorUnknown && previous.IsSuccessor(block))
			return false;
		if (fallsThrough && previous.IsSuccessor(block) && (priorTarget != block) && (priorOtherwise != block))
		{
			// The previous block needs a branch to be able to go elsewhere.
			if (priorTarget == null)
				priorTarget = block;
			else
				priorOtherwise = block;
			SetBranch(previous, priorTarget, priorOtherwise, priorCondition);
		}
		int index = 0;
		bool hasSelfLoop = false, isBypassed = false;
		let condition = scope List<MachineOperand>();
		while (index < block.mPredecessors.Count)
		{
			let pred = block.mPredecessors[index];
			if (pred == block)
			{
				index++;
				hasSelfLoop = true;
				continue;
			}
			isBypassed = true;
			pred.ReplaceUsesOfBlockWith(block, target);
			CopyOtherSuccessors(block, target);
			// Now both ways may lead to the same block.
			condition.Clear();
			if (!mInstrInfo.AnalyzeBranch(pred, let newTarget, let newOtherwise, condition, true) && (newTarget != null) && (newTarget == newOtherwise))
			{
				condition.Clear();
				SetBranch(pred, newTarget, null, condition);
				changed = true;
			}
		}
		ReplaceInJumpTables(block, target);
		changed |= isBypassed;
		return isBypassed && !hasSelfLoop;
	}

	/// Blocks that meet may start and end with the same debug instructions.
	static void RemoveDuplicateDebugInstrs(MachineBasicBlock previous, MachineBasicBlock block)
	{
		var last = previous.LastBundle;
		var first = block.mFirst;
		while ((last != null) && (last != previous.mFirst) && (first != null) && last.IsDebugInstr && first.IsDebugInstr && first.IsIdenticalTo(last))
		{
			let duplicate = first;
			first = first.NextBundle;
			last = last.PrevBundle;
			duplicate.Erase();
		}
	}

	/// If the block only has a tail call, conditional branches to it can become tail calls themselves.
	bool UseConditionalTailCalls(MachineBasicBlock block)
	{
		let call = block.FirstNonDebug;
		if ((call == null) || !mInstrInfo.IsUnconditionalTailCall(call))
			return false;
		let changed = scope List<MachineBasicBlock>();
		let condition = scope List<MachineOperand>();
		for (let pred in block.mPredecessors)
		{
			condition.Clear();
			if (mInstrInfo.AnalyzeBranch(pred, let target, let otherwise, condition, true) || condition.IsEmpty || (target != block) || (otherwise == block) ||
				!mInstrInfo.CanMakeTailCallConditional(condition, call))
				continue;
			mInstrInfo.ReplaceBranchWithTailCall(pred, condition, call);
			changed.Add(pred);
		}
		for (let pred in changed)
			pred.RemoveSuccessor(block);
		return !changed.IsEmpty;
	}

	/// Moves a block to which the previous one does not fall through. Returns whether it should be looked at again.
	bool FindBetterPlace(MachineBasicBlock block, MachineBasicBlock next, bool isUnknown, MachineBasicBlock target, MachineBasicBlock otherwise,
		ref bool changed)
	{
		let fallsThrough = block.CanFallThrough;
		let condition = scope List<MachineOperand>();
		if (!block.mIsEHPad)
		{
			// Behind a predecessor that has a branch to it.
			for (let pred in block.mPredecessors)
			{
				condition.Clear();
				if ((pred == block) || pred.CanFallThrough)
					continue;
				if (mInstrInfo.AnalyzeBranch(pred, let predTarget, let predOtherwise, condition, true) || ((predTarget != block) && (predOtherwise != block)) ||
					(fallsThrough && (target != null) && (otherwise != null)) ||
					(fallsThrough && (block.mNumber < pred.mNumber)))
					continue;
				// This removes a branch and adds one if the block falls through.
				if (fallsThrough)
					mInstrInfo.InsertBranch(block, block.mNext, null, .(), null);
				block.MoveAfter(pred);
				return true;
			}
		}
		if (fallsThrough)
			return false;
		if (!isUnknown)
		{
			// In front of a successor.
			for (let successor in MachineBasicBlock[?](otherwise, target))
			{
				if ((successor == null) || (successor == block) || (successor.mPrev == null) || (successor.mPrev == block) || successor.mPrev.CanFallThrough)
					continue;
				block.MoveBefore(successor);
				return true;
			}
		}
		// At the end, if the previous block can fall through to the next one then.
		if ((next != null) && !next.mIsEHPad && !next.mIsInlineAsmBrIndirectTarget)
		{
			condition.Clear();
			if (!mInstrInfo.AnalyzeBranch(block.mPrev, ?, ?, condition, true) && block.mPrev.IsSuccessor(next))
			{
				block.MoveAfter(mFunc.LastBlock);
				changed = true;
			}
		}
		return false;
	}

	// Common starts of successors

	void AddWithAliases(BitVector set, MCRegister register)
	{
		for (let alias in mRegisterInfo.Aliases(register))
			set.Add(alias);
	}
	void RemoveWithAliases(BitVector set, MCRegister register)
	{
		for (let alias in mRegisterInfo.Aliases(register))
			set.Remove(alias);
	}

	/// Finds the place in front of the terminator for the common code, and what is used and defined behind that. False if there is no place.
	bool FindHoistPlace(MachineBasicBlock block, BitVector uses, BitVector defs, out MachineInstr place)
	{
		let terminator = place = block.FirstTerminator;
		if ((terminator == null) || !mInstrInfo.IsUnpredicatedTerminator(terminator))
			return false;
		for (let operand in ref terminator.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.IsDef && !operand.IsDead)
				return false;
			AddWithAliases(operand.IsDef ? defs : uses, operand.Reg.Physical);
		}
		if (uses.IsEmpty)
			return true;
		// The instruction that sets the flags should stay next to the branch.
		let compare = (terminator.PrevBundle != null) ? MachineBasicBlock.SkipDebugBackward(terminator.PrevBundle) : null;
		if (compare == null)
			return true;
		bool isDef = false;
		for (let operand in ref compare.mOperands)
		{
			if (operand.IsRegMask)
				return true;
			if (operand.IsReg && operand.IsDef && operand.Reg.IsValid && uses[operand.Reg.Physical])
			{
				isDef = true;
				break;
			}
		}
		if (!isDef)
			return true;
		bool crossesStore = true;
		if (!compare.IsSafeToMove(ref crossesStore) || mInstrInfo.IsPredicated(compare))
			return false;
		for (let operand in ref compare.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg.Physical;
			if (operand.IsUse)
			{
				AddWithAliases(uses, register);
				continue;
			}
			if (uses[register])
			{
				uses.Remove(register);
				for (let part in mRegisterInfo.SubRegs(register))
					uses.Remove(part);
			}
			AddWithAliases(defs, register);
		}
		place = compare;
		return true;
	}

	/// Whether an instruction at the start of a successor can go to the place that FindHoistPlace returned. active has the registers that instructions
	/// moved before define.
	bool CanHoist(MachineInstr inst, BitVector uses, BitVector defs, BitVector active)
	{
		for (var operand in ref inst.mOperands)
		{
			if (operand.IsRegMask)
				return false;
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg.Physical;
			if (operand.IsDef)
			{
				if (uses[register] || (defs[register] && !operand.IsDead))
					return false;
			}
			else if (!active[register])
			{
				if (defs[register])
					return false;
				// The terminator still reads it.
				if (operand.IsKill && uses[register])
					operand.IsKill = false;
			}
		}
		bool crossesStore = true;
		return inst.IsSafeToMove(ref crossesStore);
	}

	static void HoistDebugInstr(MachineInstr inst, MachineInstr place)
	{
		if (inst.IsDebugRef)
		{
			// The reference itself stays where it is.
			let func = inst.mParent.mFunc;
			place.mParent.Insert(func.CreateDebugValue(inst.mDebugLoc, false, .Use(.None), (MDNode)inst.DebugVariable.Metadata,
				(MDNode)inst.DebugExpression.Metadata), place);
			return;
		}
		if (inst.IsDebugPHI)
		{
			inst.Erase();
			return;
		}
		// The value is only right in one of the blocks.
		if (!inst.IsDebugLabel)
			inst.SetDebugValueUndef();
		inst.MoveBefore(place);
	}

	bool HoistCommonCode(MachineBasicBlock block)
	{
		let condition = scope List<MachineOperand>();
		if (mInstrInfo.AnalyzeBranch(block, let target, var otherwise, condition, true) || (target == null) || condition.IsEmpty)
			return false;
		if (otherwise == null)
		{
			for (let successor in block.mSuccessors)
			{
				if (successor != target)
				{
					otherwise = successor;
					break;
				}
			}
		}
		if ((otherwise == null) || (target.mPredecessors.Count > 1) || (otherwise.mPredecessors.Count > 1))
			return false;
		let count = mRegisterInfo.NumRegisters;
		let uses = scope BitVector(count);
		let defs = scope BitVector(count);
		if (!FindHoistPlace(block, uses, defs, let place))
			return false;
		bool found = false;
		let active = scope BitVector(count);
		let all = scope BitVector(count);
		var a = target.mFirst, b = otherwise.mFirst;
		while (true)
		{
			a = MachineBasicBlock.SkipDebugForward(a, false);
			b = MachineBasicBlock.SkipDebugForward(b, false);
			if ((a == null) || (b == null) || !a.IsIdenticalTo(b, .KillDead) || mInstrInfo.IsPredicated(a) || !CanHoist(a, uses, defs, active))
				break;
			for (let operand in ref a.mOperands)
			{
				if (operand.IsUse && operand.IsKill && operand.Reg.IsValid && all[operand.Reg.Physical])
					RemoveWithAliases(active, operand.Reg.Physical);
			}
			for (let operand in ref a.mOperands)
			{
				if (operand.IsReg && operand.IsDef && !operand.IsDead && operand.Reg.IsValid)
				{
					AddWithAliases(active, operand.Reg.Physical);
					AddWithAliases(all, operand.Reg.Physical);
				}
			}
			found = true;
			a = a.NextBundle;
			b = b.NextBundle;
		}
		if (!found)
			return false;
		if (target == otherwise)
			block.Splice(place, target, target.mFirst, a);
		else
		{
			var other = otherwise.mFirst;
			MachineInstr next = null;
			for (var inst = target.mFirst; inst != a; inst = next)
			{
				next = inst.NextBundle;
				while ((other != b) && other.IsDebugInstr)
				{
					let debug = other;
					other = other.NextBundle;
					HoistDebugInstr(debug, place);
				}
				if (inst.IsDebugInstr)
				{
					HoistDebugInstr(inst, place);
					continue;
				}
				inst.mDebugLoc = DebugInfo.GetMergedLocation(inst.mDebugLoc, other.mDebugLoc);
				inst.MoveBefore(place);
				other = other.NextBundle;
			}
		}
		otherwise.Erase(otherwise.mFirst, b);
		if (mUpdatesLiveIns)
			LivePhysRegs.RecomputeLiveIns(MachineBasicBlock[?](target, otherwise));
		return true;
	}
}
