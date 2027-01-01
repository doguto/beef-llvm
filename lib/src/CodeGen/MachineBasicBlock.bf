// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineBasicBlock.h and llvm/lib/CodeGen/MachineBasicBlock.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A physical register of which some parts have a value at the start of a block.
struct RegisterMaskPair
{
	public MCRegister mRegister;
	public LaneBitmask mLanes;
}

/// The section that a block is emitted to.
struct MBBSectionID : IHashable
{
	public enum Type : uint8
	{
		case Default, Exception, Cold;
	}

	public Type mType;
	public int32 mNumber;

	public this(Type type, int number = 0)
	{
		mType = type;
		mNumber = (.)number;
	}

	public static bool operator==(Self a, Self b) => (a.mType == b.mType) && (a.mNumber == b.mNumber);
	public int GetHashCode() => mNumber * 4 + mType.Underlying;
}

/// Number of a block that stays the same when blocks are moved or copied.
struct UniqueBBID : IHashable
{
	public int32 mBase;
	public int32 mClone;

	public static bool operator==(Self a, Self b) => (a.mBase == b.mBase) && (a.mClone == b.mClone);
	public int GetHashCode() => (int)mBase * 1024 + mClone;
}

/// Straight code. Instructions are a linked list through MachineInstr.mNext, in which null stands for the place behind the last one.
class MachineBasicBlock : IHashable, IGraphNode<MachineBasicBlock>
{
	public MachineFunction mFunc;
	/// Index in MachineFunction.GetBlock, not the position. -1 while the block is not in the function.
	public int mNumber = -1;
	/// The block this was made from; null for blocks without a counterpart.
	public BasicBlock mSource;
	/// Neighbors in the function, in the order blocks are emitted.
	public MachineBasicBlock mPrev;
	public MachineBasicBlock mNext;
	public MachineInstr mFirst;
	public MachineInstr mLast;
	/// Usually each successor once.
	public List<MachineBasicBlock> mSuccessors = new .() ~ delete _;
	/// Of the successors; empty if nothing is known.
	List<BranchProbability> mProbabilities = new .() ~ delete _;
	public List<MachineBasicBlock> mPredecessors = new .() ~ delete _;
	/// Physical registers that have a value at the start.
	public List<RegisterMaskPair> mLiveIns = new .() ~ delete _;
	/// Address of an indirect branch in IR, or null.
	public BasicBlock mAddressTakenSource;
	public MBBSectionID mSection = .(.Default);
	/// Only if a profile or a map to addresses needs it.
	public UniqueBBID? mUniqueID;
	/// The calls behind which there is something to prefetch, with 0 for the start of the block. Null if there are none.
	public List<int32> mPrefetchTargets ~ delete _;
	/// Irreducible loop headers have the weight of their profile.
	public uint64? mIrrLoopHeaderWeight;
	public uint64 mAlign = 1;
	/// The most bytes to spend on the alignment, 0 for no limit.
	public int32 mMaxBytesForAlignment;
	/// What calls that surround the block pushed so far.
	public int32 mCallFrameSize;
	public bool mIsEHPad;
	public bool mIsMachineBlockAddressTaken;
	public bool mIsEHScopeEntry;
	public bool mIsEHFuncletEntry;
	public bool mIsEHContTarget;
	public bool mIsCleanupFuncletEntry;
	public bool mIsInlineAsmBrIndirectTarget;
	public bool mIsBeginSection;
	public bool mIsEndSection;
	public bool mIsLabelMustBeEmitted;

	public ~this()
	{
		var inst = mFirst;
		while (inst != null)
		{
			let next = inst.mNext;
			delete inst;
			inst = next;
		}
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;
	public void GetSuccessors(List<MachineBasicBlock> successors) => successors.AddRange(mSuccessors);
	public void GetPredecessors(List<MachineBasicBlock> predecessors) => predecessors.AddRange(mPredecessors);
	public void PrintName(String strBuffer) => strBuffer.AppendF($"%bb.{mNumber}");

	public int GetNumber(out int end)
	{
		end = mNumber + 1;
		return mNumber;
	}
	public override void ToString(String strBuffer) => PrintName(strBuffer);

	public bool IsEmpty => mFirst == null;
	public bool IsEntry => mFunc.FirstBlock == this;
	/// The label of the block in assembly.
	/// Marks a place where the guard for exception handling allows to continue.
	public MCSymbol EHContSymbol => mFunc.mContext.GetOrCreateSymbol(scope $"$ehgcr_{mFunc.mNumber}_{mNumber}");

	public MCSymbol Symbol
	{
		get
		{
			if (!mFunc.mHasSections || !mIsBeginSection)
				return mFunc.mContext.GetOrCreateSymbol(scope $"{mFunc.mContext.mAsmInfo.mPrivateGlobalPrefix}BB{mFunc.mNumber}_{mNumber}");
			// We emit a non-temporary symbol -- with a descriptive name -- if it begins a section. The part of the name tells symbolizers that this is a part
			// of another function.
			let suffix = scope String();
			if (mSection.mType == .Cold)
				suffix.Append(".cold");
			else if (mSection.mType == .Exception)
				suffix.Append(".eh");
			else
				suffix.AppendF($".__part.{mSection.mNumber}");
			return mFunc.mContext.GetOrCreateSymbol(scope $"{mFunc.mSource.Name}{suffix}");
		}
	}
	/// The label behind the block.
	public MCSymbol EndSymbol => mFunc.mContext.GetOrCreateSymbol(scope $"{mFunc.mContext.mAsmInfo.mPrivateGlobalPrefix}BB_END{mFunc.mNumber}_{mNumber}");
	public bool IsIRBlockAddressTaken => mAddressTakenSource != null;
	public bool HasAddressTaken => mIsMachineBlockAddressTaken || IsIRBlockAddressTaken || mIsInlineAsmBrIndirectTarget;
	public bool IsReturnBlock => (mLast != null) && mLast.BundleStart.IsReturn;
	public bool IsEHScopeReturnBlock => (mLast != null) && mLast.BundleStart.IsEHScopeReturn;

	// Walking

	/// The instructions, with bundles as one. The current one may be erased.
	public MachineInstrEnumerator Instructions => .(mFirst, null);
	/// The same from one instruction up to, but not including, another one.
	public static MachineInstrEnumerator Range(MachineInstr first, MachineInstr end) => .(first, end);
	/// All instructions, also those inside of bundles.
	public AllInstrEnumerator AllInstructions => .(mFirst);
	/// The phis at the start.
	public PHIEnumerator PHIs => .(mFirst);

	/// The last instruction, or the bundle that ends the block.
	public MachineInstr LastBundle => mLast?.BundleStart;
	/// The one in front of an instruction, where null stands for the end of the block.
	public MachineInstr GetPrevious(MachineInstr inst) => (inst == null) ? LastBundle : inst.PrevBundle;

	/// The instruction behind the phis, or null.
	public MachineInstr FirstNonPHI
	{
		get
		{
			var inst = mFirst;
			while ((inst != null) && inst.IsPHI)
				inst = inst.mNext;
			return inst;
		}
	}

	public MachineInstr SkipPHIsAndLabels(MachineInstr start)
	{
		var inst = start;
		while ((inst != null) && (inst.IsPHI || inst.IsPosition || mFunc.mInstrInfo.IsBasicBlockPrologue(inst, .None)))
			inst = inst.NextBundle;
		return inst;
	}

	/// The register is the one that the caller is about to define.
	public MachineInstr SkipPHIsLabelsAndDebug(MachineInstr start, Register register = .None, bool skipPseudo = true)
	{
		var inst = start;
		while ((inst != null) && (inst.IsPHI || inst.IsPosition || inst.IsDebugInstr || (skipPseudo && inst.IsPseudoProbe) ||
			mFunc.mInstrInfo.IsBasicBlockPrologue(inst, register)))
			inst = inst.NextBundle;
		return inst;
	}

	/// The first of the instructions that leave the block, or null. There can be debug instructions between them.
	public MachineInstr FirstTerminator
	{
		get
		{
			MachineInstr result = null;
			for (var inst = LastBundle; (inst != null) && (inst.IsTerminator || inst.IsDebugInstr); inst = inst.PrevBundle)
			{
				if (inst.IsTerminator)
					result = inst;
			}
			return result;
		}
	}

	/// The same without treating a bundle as one.
	public MachineInstr FirstInstrTerminator
	{
		get
		{
			MachineInstr result = null;
			for (var inst = mLast; (inst != null) && (inst.IsTerminator || inst.IsDebugInstr); inst = inst.mPrev)
			{
				if (inst.IsTerminator)
					result = inst;
			}
			return result;
		}
	}

	/// The first terminator from the start, which differs if something else follows it.
	public MachineInstr FirstTerminatorForward
	{
		get
		{
			for (var inst = mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.IsTerminator)
					return inst;
			}
			return null;
		}
	}

	public static MachineInstr SkipDebugForward(MachineInstr start, bool skipPseudo = true)
	{
		var inst = start;
		while ((inst != null) && (inst.IsDebugInstr || (skipPseudo && inst.IsPseudoProbe)))
			inst = inst.NextBundle;
		return inst;
	}
	/// Goes back while there are debug instructions, but not beyond the start of the block, whose first instruction it returns then.
	public static MachineInstr SkipDebugBackward(MachineInstr start, bool skipPseudo = true)
	{
		var inst = start;
		while ((inst.mPrev != null) && (inst.IsDebugInstr || (skipPseudo && inst.IsPseudoProbe)))
			inst = inst.PrevBundle;
		return inst;
	}

	public MachineInstr FirstNonDebug => SkipDebugForward(mFirst);
	/// Null if there is none.
	public MachineInstr LastNonDebug
	{
		get
		{
			for (var inst = LastBundle; inst != null; inst = inst.PrevBundle)
			{
				if (!inst.IsDebugInstr && !inst.IsPseudoProbe)
					return inst;
			}
			return null;
		}
	}

	// Instructions

	void Link(MachineInstr inst, MachineInstr before)
	{
		inst.mNext = before;
		inst.mPrev = (before != null) ? before.mPrev : mLast;
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst;
		else
			mFirst = inst;
		if (before != null)
			before.mPrev = inst;
		else
			mLast = inst;
	}

	void Unlink(MachineInstr inst)
	{
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst.mNext;
		else
			mFirst = inst.mNext;
		if (inst.mNext != null)
			inst.mNext.mPrev = inst.mPrev;
		else
			mLast = inst.mPrev;
		inst.mPrev = inst.mNext = null;
	}

	bool IsInFunction => mNumber >= 0;

	/// Inserts before an instruction, or at the end if that is null. In the middle of a bundle the instruction becomes part of it.
	public void Insert(MachineInstr inst, MachineInstr before = null)
	{
		if ((before != null) && before.IsBundledWithPred)
			inst.mFlags |= .BundledPred | .BundledSucc;
		Link(inst, before);
		inst.mParent = this;
		inst.AddToUseLists(mFunc.mRegInfo);
		if (mFunc.mObserver != null)
			mFunc.mObserver.OnInsert(inst);
	}
	public void InsertAfter(MachineInstr inst, MachineInstr position) => Insert(inst, position.NextBundle);

	static void Unbundle(MachineInstr inst)
	{
		if (inst.IsBundledWithSucc && !inst.IsBundledWithPred)
			inst.UnbundleFromSucc();
		else if (inst.IsBundledWithPred && !inst.IsBundledWithSucc)
			inst.UnbundleFromPred();
	}

	/// Takes an instruction out of the block and of its bundle. It belongs to the caller then.
	public void Remove(MachineInstr inst)
	{
		if (inst.IsBundled)
		{
			Unbundle(inst);
			inst.mFlags &= ~(MachineInstr.Flags)(.BundledPred | .BundledSucc);
		}
		if (mFunc.mObserver != null)
			mFunc.mObserver.OnRemove(inst);
		inst.RemoveFromUseLists(mFunc.mRegInfo);
		Unlink(inst);
		inst.mParent = null;
	}

	public void EraseFromBundle(MachineInstr inst)
	{
		Remove(inst);
		if (mFunc.mCallSites.GetAndRemove(inst) case .Ok(let entry))
			delete entry.value;
		delete inst;
	}

	/// Deletes an instruction and all that follow it in its bundle.
	public void Erase(MachineInstr inst)
	{
		var inst;
		bool isMore = true;
		while (isMore)
		{
			isMore = inst.IsBundledWithSucc;
			let next = inst.mNext;
			EraseFromBundle(inst);
			inst = next;
		}
	}

	/// Deletes from an instruction up to, but not including, another one.
	public void Erase(MachineInstr first, MachineInstr end)
	{
		var inst = first;
		while (inst != end)
		{
			let next = inst.NextBundle;
			Erase(inst);
			inst = next;
		}
	}

	public void Clear() => Erase(mFirst, null);

	/// Moves instructions of a block, also of this one, in front of another instruction of this one.
	public void Splice(MachineInstr before, MachineBasicBlock from, MachineInstr first, MachineInstr end)
	{
		if ((first == end) || ((before == end) && (from == this)) || (first == before))
			return;
		let last = (end != null) ? end.mPrev : from.mLast;
		if (first.mPrev != null)
			first.mPrev.mNext = end;
		else
			from.mFirst = end;
		if (end != null)
			end.mPrev = first.mPrev;
		else
			from.mLast = first.mPrev;
		let previous = (before != null) ? before.mPrev : mLast;
		first.mPrev = previous;
		if (previous != null)
			previous.mNext = first;
		else
			mFirst = first;
		last.mNext = before;
		if (before != null)
			before.mPrev = last;
		else
			mLast = last;
		if (from == this)
			return;
		for (var inst = first; inst != before; inst = inst.mNext)
			inst.mParent = this;
	}
	/// Moves all instructions of another block.
	public void Splice(MachineInstr before, MachineBasicBlock from) => Splice(before, from, from.mFirst, null);

	// Successors

	public bool HasSuccessorProbabilities => !mProbabilities.IsEmpty;

	public void AddSuccessor(MachineBasicBlock block, BranchProbability probability = .Unknown)
	{
		// The list stays empty once successors without probabilities have been added.
		if (!mProbabilities.IsEmpty || mSuccessors.IsEmpty)
			mProbabilities.Add(probability);
		mSuccessors.Add(block);
		block.mPredecessors.Add(this);
	}
	public void AddSuccessorWithoutProbability(MachineBasicBlock block)
	{
		mProbabilities.Clear();
		mSuccessors.Add(block);
		block.mPredecessors.Add(this);
	}

	public void NormalizeProbabilities() => BranchProbability.Normalize(mProbabilities);

	public void RemoveSuccessor(int index, bool normalize = false)
	{
		if (!mProbabilities.IsEmpty)
		{
			mProbabilities.RemoveAt(index);
			if (normalize)
				NormalizeProbabilities();
		}
		mSuccessors[index].mPredecessors.Remove(this);
		mSuccessors.RemoveAt(index);
	}
	public void RemoveSuccessor(MachineBasicBlock block, bool normalize = false) => RemoveSuccessor(mSuccessors.IndexOf(block), normalize);

	/// Adds a successor with the probability of another one, which the caller changes afterwards.
	public void SplitSuccessor(MachineBasicBlock old, MachineBasicBlock added, bool normalize = false)
	{
		AddSuccessor(added, mProbabilities.IsEmpty ? .Unknown : mProbabilities[mSuccessors.IndexOf(old)]);
		if (normalize)
			NormalizeProbabilities();
	}

	public void ReplaceSuccessor(MachineBasicBlock old, MachineBasicBlock replacement)
	{
		if (old == replacement)
			return;
		let oldIndex = mSuccessors.IndexOf(old);
		let newIndex = mSuccessors.IndexOf(replacement);
		if (newIndex < 0)
		{
			old.mPredecessors.Remove(this);
			replacement.mPredecessors.Add(this);
			mSuccessors[oldIndex] = replacement;
			return;
		}
		if (!mProbabilities.IsEmpty && !mProbabilities[newIndex].IsUnknown)
			mProbabilities[newIndex] = mProbabilities[newIndex] + mProbabilities[oldIndex];
		RemoveSuccessor(oldIndex);
	}

	/// Adds a successor of another block with its probability.
	public void CopySuccessor(MachineBasicBlock from, int index)
	{
		if (from.mProbabilities.IsEmpty)
			AddSuccessorWithoutProbability(from.mSuccessors[index]);
		else
			AddSuccessor(from.mSuccessors[index], from.GetSuccessorProbability(index));
	}

	/// Takes over all successors of a block.
	public void TransferSuccessors(MachineBasicBlock from)
	{
		if (from == this)
			return;
		while (!from.mSuccessors.IsEmpty)
		{
			let successor = from.mSuccessors[0];
			if (from.mProbabilities.IsEmpty)
				AddSuccessorWithoutProbability(successor);
			else
				AddSuccessor(successor, from.mProbabilities[0]);
			from.RemoveSuccessor(0);
		}
	}
	/// The same, with the phis of the successors.
	public void TransferSuccessorsAndUpdatePHIs(MachineBasicBlock from)
	{
		if (from == this)
			return;
		while (!from.mSuccessors.IsEmpty)
		{
			let successor = from.mSuccessors[0];
			if (from.mProbabilities.IsEmpty)
				AddSuccessorWithoutProbability(successor);
			else
				AddSuccessor(successor, from.mProbabilities[0]);
			from.RemoveSuccessor(0);
			successor.ReplacePHIUsesWith(from, this);
		}
		NormalizeProbabilities();
	}

	/// If the probability is not known, the known ones and equal parts for the others decide.
	public BranchProbability GetSuccessorProbability(int index)
	{
		if (mProbabilities.IsEmpty)
			return .Get(1, (.)mSuccessors.Count);
		if (!mProbabilities[index].IsUnknown)
			return mProbabilities[index];
		int known = 0;
		var sum = BranchProbability.Zero;
		for (let probability in mProbabilities)
		{
			if (probability.IsUnknown)
				continue;
			sum = sum + probability;
			known++;
		}
		return sum.Complement / (mProbabilities.Count - known);
	}
	/// What is stored, which may be unknown.
	public BranchProbability GetRawProbability(int index) => mProbabilities[index];
	public void SetSuccessorProbability(int index, BranchProbability probability)
	{
		if (!mProbabilities.IsEmpty)
			mProbabilities[index] = probability;
	}

	/// Whether the probabilities are those that follow from the blocks alone.
	public bool CanPredictBranchProbabilities
	{
		get
		{
			if ((mSuccessors.Count <= 1) || !HasSuccessorProbabilities)
				return true;
			let normalized = scope List<BranchProbability>(mProbabilities.GetEnumerator());
			BranchProbability.Normalize(normalized);
			let equal = scope List<BranchProbability>();
			for (int i < normalized.Count)
				equal.Add(.Unknown);
			BranchProbability.Normalize(equal);
			for (int i < normalized.Count)
			{
				if (normalized[i] != equal[i])
					return false;
			}
			return true;
		}
	}

	public bool IsSuccessor(MachineBasicBlock block) => mSuccessors.Contains(block);
	public bool IsPredecessor(MachineBasicBlock block) => mPredecessors.Contains(block);
	/// Whether the block follows this one in the function. Null stands for the end.
	public bool IsLayoutSuccessor(MachineBasicBlock block) => mNext == block;
	public MachineBasicBlock SingleSuccessor => (mSuccessors.Count == 1) ? mSuccessors[0] : null;
	public MachineBasicBlock SinglePredecessor => (mPredecessors.Count == 1) ? mPredecessors[0] : null;

	public bool HasEHPadSuccessor
	{
		get
		{
			for (let successor in mSuccessors)
			{
				if (successor.mIsEHPad)
					return true;
			}
			return false;
		}
	}
	public bool MayHaveInlineAsmBr
	{
		get
		{
			for (let successor in mSuccessors)
			{
				if (successor.mIsInlineAsmBrIndirectTarget)
					return true;
			}
			return false;
		}
	}
	public bool IsLegalToHoistInto => !IsReturnBlock && !HasEHPadSuccessor && !MayHaveInlineAsmBr;

	/// Changes the branches of this block and its successor, but no phis.
	public void ReplaceUsesOfBlockWith(MachineBasicBlock old, MachineBasicBlock replacement)
	{
		for (var inst = mLast; (inst != null) && inst.IsTerminator; inst = inst.mPrev)
		{
			for (var operand in ref inst.mOperands)
			{
				if (operand.IsBlock && (operand.Block == old))
					operand.Block = replacement;
			}
		}
		ReplaceSuccessor(old, replacement);
	}

	public void ReplacePHIUsesWith(MachineBasicBlock old, MachineBasicBlock replacement)
	{
		for (let phi in PHIs)
		{
			for (int i = 2; i < phi.NumOperands; i += 2)
			{
				if (phi[i].Block == old)
					phi[i].Block = replacement;
			}
		}
	}

	/// Drops the values that PHI instructions have for a predecessor.
	public void RemovePHIValuesFor(MachineBasicBlock predecessor)
	{
		for (let phi in PHIs)
			phi.RemovePHIValuesFor(predecessor);
	}

	// Live registers

	public void AddLiveIn(MCRegister register, LaneBitmask lanes = LaneBitmask.MaxValue) => mLiveIns.Add(.() { mRegister = register, mLanes = lanes });

	/// Whether any of the lanes is live.
	/// Calls func for each live-in register of the successors. Those that the unwinder sets for a landing pad are not live here.
	public void ForEachLiveOut(delegate void(RegisterMaskPair liveOut) func)
	{
		let source = mFunc.mSource;
		let registerInfo = mFunc.mRegisterInfo;
		for (let successor in mSuccessors)
		{
			for (let liveIn in successor.mLiveIns)
			{
				if (successor.mIsEHPad && (source.Personality != null) &&
					((liveIn.mRegister == registerInfo.GetExceptionPointer(source)) || (liveIn.mRegister == registerInfo.GetExceptionSelector(source))))
					continue;
				func(liveIn);
			}
		}
	}

	public bool IsLiveIn(MCRegister register, LaneBitmask lanes = LaneBitmask.MaxValue)
	{
		for (let liveIn in mLiveIns)
		{
			if (liveIn.mRegister == register)
				return (liveIn.mLanes & lanes) != 0;
		}
		return false;
	}

	public void RemoveLiveIn(MCRegister register, LaneBitmask lanes = LaneBitmask.MaxValue)
	{
		for (int i < mLiveIns.Count)
		{
			if (mLiveIns[i].mRegister != register)
				continue;
			mLiveIns[i].mLanes &= ~lanes;
			if (mLiveIns[i].mLanes == 0)
				mLiveIns.RemoveAt(i);
			return;
		}
	}

	public void SortUniqueLiveIns()
	{
		mLiveIns.Sort(scope (a, b) => a.mRegister <=> b.mRegister);
		int count = 0;
		for (let liveIn in mLiveIns)
		{
			if ((count > 0) && (mLiveIns[count - 1].mRegister == liveIn.mRegister))
				mLiveIns[count - 1].mLanes |= liveIn.mLanes;
			else
				mLiveIns[count++] = liveIn;
		}
		mLiveIns.Count = count;
	}

	/// The virtual register that a live-in one is copied to at the start of the block. Makes the copy if there is none.
	public Register AddLiveInCopy(MCRegister physical, TargetRegisterClass regClass)
	{
		let isLiveIn = IsLiveIn(physical);
		var position = SkipPHIsAndLabels(mFirst);
		let regInfo = mFunc.mRegInfo;
		if (isLiveIn)
		{
			for (; (position != null) && position.IsCopy; position = position.NextBundle)
			{
				if (position[1].Reg != physical)
					continue;
				Runtime.Assert(regInfo.ConstrainClass(position[0].Reg, regClass) != null, "incompatible class of a live-in register");
				return position[0].Reg;
			}
		}
		let register = regInfo.CreateVirtual(regClass);
		mFunc.Build(this, position, TargetOpcode.COPY).Def(register).Use(physical, .Kill);
		if (!isLiveIn)
			AddLiveIn(physical);
		return register;
	}

	public enum LivenessResult : uint8
	{
		case Dead, Live, Unknown;
	}

	/// Looks at some instructions around a place, null for the end of the block, to find out whether a register is live there.
	public LivenessResult ComputeRegisterLiveness(TargetRegisterInfo registerInfo, MCRegister register, MachineInstr before, int neighborhood = 10)
	{
		var left = neighborhood;
		var inst = before;
		for (; (inst != null) && (left > 0); inst = inst.NextBundle)
		{
			if (inst.IsDebugOrPseudoInstr)
				continue;
			left--;
			let info = PhysRegInfo(inst, register, registerInfo);
			if (info.mRead)
				return .Live;
			// Later uses need a value from here.
			if (info.mFullyDefined || info.mClobbered)
				return .Dead;
		}
		if (inst == null)
		{
			for (let successor in mSuccessors)
			{
				for (let liveIn in successor.mLiveIns)
				{
					if (registerInfo.Overlap(liveIn.mRegister, register))
						return .Live;
				}
			}
			return .Dead;
		}
		left = neighborhood;
		inst = before;
		var previous = GetPrevious(inst);
		while ((previous != null) && (left > 0))
		{
			inst = previous;
			previous = inst.PrevBundle;
			if (inst.IsDebugOrPseudoInstr)
				continue;
			left--;
			let info = PhysRegInfo(inst, register, registerInfo);
			if (info.mDeadDef)
				return .Dead;
			if (info.mDefined)
			{
				if (!info.mPartialDeadDef)
					return .Live;
				// Partly dead, partly live.
				break;
			}
			if (info.mKilled || info.mClobbered)
				return .Dead;
			if (info.mRead)
				return .Live;
		}
		while ((previous != null) && previous.IsDebugOrPseudoInstr)
			previous = previous.PrevBundle;
		if (previous != null)
			return .Unknown;
		for (let liveIn in mLiveIns)
		{
			if (registerInfo.Overlap(liveIn.mRegister, register))
				return .Live;
		}
		return .Dead;
	}

	// Branches

	/// Makes the branches fit to the block that follows now. Afterwards the block may fall through.
	public void UpdateTerminator(MachineBasicBlock previousLayoutSuccessor)
	{
		let instrInfo = mFunc.mInstrInfo;
		if (mSuccessors.IsEmpty)
			return;
		let condition = scope List<MachineOperand>();
		let location = FindBranchDebugLoc();
		Runtime.Assert(!instrInfo.AnalyzeBranch(this, let target, let otherwise, condition), "UpdateTerminator needs branches that can be analyzed");
		if (condition.IsEmpty)
		{
			if (target != null)
			{
				if (IsLayoutSuccessor(target))
					instrInfo.RemoveBranch(this);
			}
			else
			{
				// The block fell through, or its end cannot be reached.
				if ((previousLayoutSuccessor == null) || !IsSuccessor(previousLayoutSuccessor) || previousLayoutSuccessor.mIsEHPad)
					return;
				if (!IsLayoutSuccessor(previousLayoutSuccessor))
					instrInfo.InsertBranch(this, previousLayoutSuccessor, null, condition, location);
			}
			return;
		}
		if (otherwise != null)
		{
			if (IsLayoutSuccessor(target))
			{
				if (instrInfo.ReverseBranchCondition(condition))
					return;
				instrInfo.RemoveBranch(this);
				instrInfo.InsertBranch(this, otherwise, null, condition, location);
			}
			else if (IsLayoutSuccessor(otherwise))
			{
				instrInfo.RemoveBranch(this);
				instrInfo.InsertBranch(this, target, null, condition, location);
			}
			return;
		}
		Runtime.Assert((previousLayoutSuccessor != null) && !previousLayoutSuccessor.mIsEHPad && IsSuccessor(previousLayoutSuccessor));
		if (previousLayoutSuccessor == target)
		{
			// Both ways lead to the same block.
			instrInfo.RemoveBranch(this);
			if (!IsLayoutSuccessor(target))
			{
				condition.Clear();
				instrInfo.InsertBranch(this, target, null, condition, location);
			}
			return;
		}
		if (IsLayoutSuccessor(target))
		{
			if (instrInfo.ReverseBranchCondition(condition))
			{
				condition.Clear();
				instrInfo.InsertBranch(this, previousLayoutSuccessor, null, condition, location);
				return;
			}
			instrInfo.RemoveBranch(this);
			instrInfo.InsertBranch(this, previousLayoutSuccessor, null, condition, location);
		}
		else if (!IsLayoutSuccessor(previousLayoutSuccessor))
		{
			instrInfo.RemoveBranch(this);
			instrInfo.InsertBranch(this, target, previousLayoutSuccessor, condition, location);
		}
	}

	/// The next block if the end of this one can be reached, or null. Without jumpToFallThrough a branch to the next block does not count.
	public MachineBasicBlock GetFallThrough(bool jumpToFallThrough = true)
	{
		let next = mNext;
		if ((next == null) || !IsSuccessor(next))
			return null;
		let condition = scope List<MachineOperand>();
		let instrInfo = mFunc.mInstrInfo;
		if (instrInfo.AnalyzeBranch(this, let target, let otherwise, condition))
		{
			// Something like an indirect branch. It falls through unless the last instruction is a barrier.
			let last = LastBundle;
			return ((last == null) || !last.IsBarrier || instrInfo.IsPredicated(last)) ? next : null;
		}
		if ((target == null) || (jumpToFallThrough && ((target == next) || (otherwise == next))))
			return next;
		return (condition.IsEmpty || (otherwise != null)) ? null : next;
	}
	public bool CanFallThrough => GetFallThrough() != null;

	/// Puts everything behind an instruction into a new block, which this one falls through to.
	public MachineBasicBlock SplitAt(MachineInstr inst)
	{
		let first = inst.NextBundle;
		if (first == null)
			return this;
		let block = mFunc.CreateBlock(mSource);
		mFunc.InsertBlock(block, mNext);
		block.Splice(null, this, first, null);
		block.TransferSuccessorsAndUpdatePHIs(this);
		AddSuccessor(block);
		return block;
	}

	// Source positions

	/// The position of the next real instruction, or null.
	public static MDNode FindDebugLoc(MachineInstr start) => SkipDebugForward(start)?.mDebugLoc;

	/// The position of the real instruction in front of one, where null stands for the end.
	public MDNode FindPrevDebugLoc(MachineInstr start)
	{
		var inst = GetPrevious(start);
		if (inst == null)
			return null;
		inst = SkipDebugBackward(inst);
		return inst.IsDebugInstr ? null : inst.mDebugLoc;
	}

	/// What all branches of the block have in common.
	public MDNode FindBranchDebugLoc()
	{
		MDNode result = null;
		bool isFirst = true;
		for (var inst = FirstTerminator; inst != null; inst = inst.NextBundle)
		{
			if (!inst.IsBranch)
				continue;
			result = isFirst ? inst.mDebugLoc : DebugInfo.GetMergedLocation(result, inst.mDebugLoc);
			isFirst = false;
		}
		return result;
	}

	// Place

	public void MoveBefore(MachineBasicBlock block) => mFunc.MoveBlock(this, block);
	public void MoveAfter(MachineBasicBlock block) => mFunc.MoveBlock(this, block.mNext);
	public void Erase() => mFunc.EraseBlock(this);
}

/// Walks a block with bundles as one. The current instruction may be erased.
struct MachineInstrEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
{
	MachineInstr mNext;
	MachineInstr mEnd;

	public this(MachineInstr first, MachineInstr end)
	{
		mNext = first;
		mEnd = end;
	}

	public Self GetEnumerator() => this;

	public Result<MachineInstr> GetNext() mut
	{
		if (mNext == mEnd)
			return .Err;
		let inst = mNext;
		mNext = inst.NextBundle;
		return inst;
	}
}

/// Walks a block with all instructions of its bundles. The current instruction may be erased.
struct AllInstrEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
{
	MachineInstr mNext;

	public this(MachineInstr first)
	{
		mNext = first;
	}

	public Self GetEnumerator() => this;

	public Result<MachineInstr> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let inst = mNext;
		mNext = inst.mNext;
		return inst;
	}
}

/// Walks the phis at the start of a block. The current one may be erased.
struct PHIEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
{
	MachineInstr mNext;

	public this(MachineInstr first)
	{
		mNext = first;
	}

	public Self GetEnumerator() => this;

	public Result<MachineInstr> GetNext() mut
	{
		if ((mNext == null) || !mNext.IsPHI)
			return .Err;
		let inst = mNext;
		mNext = inst.mNext;
		return inst;
	}
}
