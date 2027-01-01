// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/EarlyIfConversion.cpp without the conversion with predicates, which no supported target has, and without remarks
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Moves the instructions of short branches in front of the condition, and replaces the PHIs behind them by selects. Works on triangles, where one side
/// is empty, and diamonds. It does not know whether that is a good idea.
class SSAIfConverter
{
	public struct PHI
	{
		public MachineInstr mInst;
		/// The values from the two sides.
		public Register mTrue, mFalse;
		/// How long a select takes from the condition and the values to its result.
		public int32 mConditionCycles, mTrueCycles, mFalseCycles;
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MachineRegisterInfo mRegInfo;

	/// The block with the branch, and the one where both sides meet.
	public MachineBasicBlock mHead, mTail;
	/// The successors for the condition. One can be the tail.
	public MachineBasicBlock mTrue, mFalse;
	public List<MachineOperand> mCondition = new .() ~ delete _;
	public List<PHI> mPHIs = new .() ~ delete _;

	/// Instructions of the head that the sides need.
	HashSet<MachineInstr> mNeeded = new .() ~ delete _;
	/// Register units that the sides write.
	BitVector mClobbered = new .() ~ delete _;
	/// Where the instructions of the sides go.
	MachineInstr mPlace;

	public this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
	}

	/// The predecessors of the tail.
	public MachineBasicBlock TruePred => (mTrue == mTail) ? mHead : mTrue;
	public MachineBasicBlock FalsePred => (mFalse == mTail) ? mHead : mFalse;

	/// Whether all instructions but the terminators can run always.
	bool CanSpeculate(MachineBasicBlock block)
	{
		// These are probably flags, and hard to get right.
		if (!block.mLiveIns.IsEmpty)
			return false;
		int count = 0;
		let end = block.FirstTerminator;
		for (var inst = block.mFirst; inst != end; inst = inst.NextBundle)
		{
			if (inst.IsDebugInstr)
				continue;
			if ((++count > CodeGenTuning.sEarlyIfConversionLimit) && !CodeGenTuning.sStressEarlyIfConversion)
				return false;
			var sawStore = true;
			if (inst.IsPHI || inst.MayLoad || !inst.IsSafeToMove(ref sawStore) || !FindDependencies(inst))
				return false;
		}
		return true;
	}

	/// Notes what an instruction of a side needs and writes. Returns false if it cannot be moved.
	bool FindDependencies(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsRegMask)
				return false;
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg;
			if (operand.IsDef && register.IsPhysical)
			{
				for (let part in mRegisterInfo.GetUnits(register.Physical))
					mClobbered.Add(part.mUnit);
			}
			if (!operand.ReadsReg || !register.IsVirtual)
				continue;
			let def = mRegInfo.GetVirtualDef(register);
			if ((def == null) || (def.mParent != mHead))
				continue;
			mNeeded.Add(def);
			if (def.IsTerminator)
				return false;
		}
		return true;
	}

	/// The place has to be in front of the terminators, behind what the sides need, and where nothing that they write is live.
	bool FindPlace()
	{
		let live = scope HashSet<int>();
		let reads = scope List<MCRegister>();
		let terminator = mHead.FirstTerminator;
		for (var inst = mHead.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (mNeeded.Contains(inst))
				return false;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsPhysical)
					continue;
				if (operand.IsDef)
				{
					for (let part in mRegisterInfo.GetUnits(operand.Reg.Physical))
						live.Remove(part.mUnit);
				}
				if (operand.ReadsReg)
					reads.Add(operand.Reg.Physical);
			}
			while (!reads.IsEmpty)
			{
				for (let part in mRegisterInfo.GetUnits(reads.PopBack()))
				{
					if (mClobbered[part.mUnit])
						live.Add(part.mUnit);
				}
			}
			if (((inst != terminator) && inst.IsTerminator) || !live.IsEmpty)
				continue;
			mPlace = inst;
			return true;
		}
		return false;
	}

	/// Whether the branch at the end of a block can be converted.
	public bool CanConvert(MachineBasicBlock block)
	{
		mHead = block;
		mTrue = mFalse = mTail = null;
		if (block.mSuccessors.Count != 2)
			return false;
		var side = block.mSuccessors[0], other = block.mSuccessors[1];
		if (side.mPredecessors.Count != 1)
			Swap!(side, other);
		if ((side.mPredecessors.Count != 1) || (side.mSuccessors.Count != 1))
			return false;
		mTail = side.mSuccessors[0];
		if ((mTail != other) &&
			((other.mPredecessors.Count != 1) || (other.mSuccessors.Count != 1) || (other.mSuccessors[0] != mTail) || !mTail.mLiveIns.IsEmpty))
			return false;
		// Without PHIs, the sides must do something else that has to stay conditional.
		if (!(mTail.mFirst?.IsPHI ?? false))
			return false;
		mCondition.Clear();
		if (mInstrInfo.AnalyzeBranch(block, out mTrue, out mFalse, mCondition) || (mTrue == null) || mCondition.IsEmpty)
			return false;
		// It is not set if the block falls through to it.
		mFalse = (mTrue == side) ? other : side;

		mPHIs.Clear();
		for (var inst = mTail.mFirst; (inst != null) && inst.IsPHI; inst = inst.NextBundle)
		{
			var phi = PHI() { mInst = inst };
			for (int i = 1; i < inst.NumOperands; i += 2)
			{
				if (inst[i + 1].Block == TruePred)
					phi.mTrue = inst[i].Reg;
				if (inst[i + 1].Block == FalsePred)
					phi.mFalse = inst[i].Reg;
			}
			if (!mInstrInfo.CanInsertSelect(block, mCondition, inst[0].Reg, phi.mTrue, phi.mFalse, out phi.mConditionCycles, out phi.mTrueCycles, out phi.mFalseCycles))
				return false;
			mPHIs.Add(phi);
		}

		mNeeded.Clear();
		mClobbered.Clear();
		if ((mTrue != mTail) && !CanSpeculate(mTrue))
			return false;
		if ((mFalse != mTail) && !CanSpeculate(mFalse))
			return false;
		return FindPlace();
	}

	/// Whether both registers are known to have the same value.
	bool HaveSameValue(Register a, Register b)
	{
		if (a == b)
			return true;
		let defA = mRegInfo.GetVirtualDef(a), defB = mRegInfo.GetVirtualDef(b);
		if ((defA == null) || (defB == null) || defA.HasUnmodeledSideEffects || (defA.MayLoadOrStore && !defA.IsDereferenceableInvariantLoad))
			return false;
		// A physical register can change in between.
		for (int i = defA.NumExplicitDefs; i < defA.NumOperands; i++)
		{
			if (defA[i].IsReg && defA[i].Reg.IsPhysical)
				return false;
		}
		if (!mInstrInfo.ProduceSameValue(defA, defB))
			return false;
		let index = defA.FindDef(a, null);
		return (index >= 0) && (index == defB.FindDef(b, null));
	}

	/// The PHIs are not needed if nothing else goes to the tail.
	void ReplacePHIs()
	{
		let terminator = mHead.FirstTerminator;
		let debugLoc = terminator.mDebugLoc;
		for (let phi in mPHIs)
		{
			let result = phi.mInst[0].Reg;
			if (HaveSameValue(phi.mTrue, phi.mFalse))
				mFunc.Build(mHead, terminator, TargetOpcode.COPY, debugLoc).Def(result).Reg(phi.mTrue);
			else
				mInstrInfo.InsertSelect(mHead, terminator, debugLoc, result, mCondition, phi.mTrue, phi.mFalse);
			phi.mInst.Erase();
		}
	}

	void RewritePHIs()
	{
		let terminator = mHead.FirstTerminator;
		let debugLoc = terminator.mDebugLoc;
		for (let phi in mPHIs)
		{
			let inst = phi.mInst;
			var result = phi.mTrue;
			if (!HaveSameValue(phi.mTrue, phi.mFalse))
			{
				result = mRegInfo.CreateVirtual(mRegInfo.GetClass(inst[0].Reg));
				mInstrInfo.InsertSelect(mHead, terminator, debugLoc, result, mCondition, phi.mTrue, phi.mFalse);
			}
			for (int i = inst.NumOperands; i != 1; i -= 2)
			{
				let pred = inst[i - 1].Block;
				if (pred == TruePred)
				{
					inst[i - 1].Block = mHead;
					inst[i - 2].Reg = result;
				}
				else if (pred == FalsePred)
				{
					inst.RemoveOperand(i - 1);
					inst.RemoveOperand(i - 2);
				}
			}
		}
	}

	/// A register that both sides kill is only killed by the second one afterwards.
	void RemoveRepeatedKills()
	{
		let killed = scope HashSet<Register>();
		for (let inst in mFalse.AllInstructions)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsKill && operand.Reg.IsVirtual)
					killed.Add(operand.Reg);
			}
		}
		for (let inst in mTrue.AllInstructions)
		{
			for (var operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsKill && killed.Contains(operand.Reg))
					operand.IsKill = false;
			}
		}
	}

	/// Converts the branch that CanConvert has been called with. Adds the blocks that can be deleted then.
	public void Convert(List<MachineBasicBlock> removed)
	{
		if ((mTrue != mTail) && (mFalse != mTail))
			RemoveRepeatedKills();
		if (mTrue != mTail)
			mHead.Splice(mPlace, mTrue, mTrue.mFirst, mTrue.FirstTerminator);
		if (mFalse != mTail)
			mHead.Splice(mPlace, mFalse, mFalse.mFirst, mFalse.FirstTerminator);
		let hasOtherPreds = mTail.mPredecessors.Count != 2;
		if (hasOtherPreds)
			RewritePHIs();
		else
			ReplacePHIs();

		mHead.RemoveSuccessor(mTrue);
		mHead.RemoveSuccessor(mFalse, true);
		if (mTrue != mTail)
			mTrue.RemoveSuccessor(mTail, true);
		if (mFalse != mTail)
			mFalse.RemoveSuccessor(mTail, true);
		let debugLoc = mHead.FirstTerminator.mDebugLoc;
		mInstrInfo.RemoveBranch(mHead);

		// The head may be right in front of the tail once the sides are at the end.
		void Remove(MachineBasicBlock block)
		{
			removed.Add(block);
			if (block != mFunc.LastBlock)
				block.MoveAfter(mFunc.LastBlock);
		}
		if (mTrue != mTail)
			Remove(mTrue);
		if (mFalse != mTail)
			Remove(mFalse);
		if (!hasOtherPreds && mHead.IsLayoutSuccessor(mTail))
		{
			mHead.Splice(null, mTail);
			mHead.TransferSuccessorsAndUpdatePHIs(mTail);
			Remove(mTail);
			return;
		}
		mInstrInfo.InsertBranch(mHead, mTail, null, .(), debugLoc);
		mHead.AddSuccessor(mTail);
	}
}

/// Removes branches that are hard to predict where the processor can do the work of both sides at the same time.
class EarlyIfConversion
{
	readonly MachineRegisterInfo mRegInfo;
	readonly MachineDominatorTree mDominators;
	readonly MachineLoopInfo mLoops;
	readonly TargetSchedModel mModel ~ delete _;
	readonly MachineTraceMetrics mTraces ~ delete _;
	readonly SSAIfConverter mConverter ~ delete _;

	this(MachineFunction func, MachinePassManager manager)
	{
		mRegInfo = func.mRegInfo;
		mDominators = manager.Dominators;
		mLoops = manager.Loops;
		mModel = new .(func.mSubtarget);
		mTraces = new .(func, mLoops, mModel);
		mConverter = new .(func);
	}

	bool IsInvariant(MachineLoop loop, Register register) => loop.IsInvariant(mRegInfo.GetVirtualDef(register));

	/// A condition that is the same in all iterations can be predicted. So can one that is made of such values, for example a load from the same address.
	bool IsPredictable()
	{
		let loop = mLoops.GetLoop(mConverter.mHead);
		if (loop == null)
			return false;
		for (let operand in ref mConverter.mCondition)
		{
			if (!operand.IsReg || !operand.IsUse || operand.Reg.IsPhysical)
				continue;
			let def = mRegInfo.GetVirtualDef(operand.Reg);
			if (loop.IsInvariant(def))
				return true;
			bool isInvariant = true;
			for (let part in ref def.mOperands)
			{
				if (part.IsReg && part.IsUse && (part.Reg.IsPhysical || !IsInvariant(loop, part.Reg)))
				{
					isInvariant = false;
					break;
				}
			}
			if (isInvariant)
				return true;
		}
		return false;
	}

	/// Not below 0.
	static uint32 Adjust(uint32 cycles, int32 delta)
	{
		let result = cycles &+ (uint32)delta;
		return ((delta < 0) && (result > cycles)) ? 0 : result;
	}

	bool ShouldConvert()
	{
		if (CodeGenTuning.sStressEarlyIfConversion)
			return true;
		if (IsPredictable())
			return false;
		let truePred = mConverter.TruePred, falsePred = mConverter.FalsePred;
		mTraces.Compute(truePred);
		mTraces.Compute(falsePred);
		let criticalPath = Math.Min(mTraces.GetCriticalPath(truePred), mTraces.GetCriticalPath(falsePred));
		// How much longer the critical path may become.
		let limit = (uint32)mModel.mModel.mMispredictPenalty / 2;
		// It takes longer if there is not enough to do at the same time.
		if (mTraces.GetResourceLengthWith(falsePred, (mConverter.mTrue != mConverter.mTail) ? mConverter.mTrue : null) > criticalPath + limit)
			return false;

		// The selects have to wait for the flags, just as the branch.
		mTraces.Compute(mConverter.mHead);
		let branchDepth = mTraces.GetCycles(mConverter.mHead.FirstTerminator).mDepth;
		mTraces.Compute(mConverter.mTail);
		for (let phi in mConverter.mPHIs)
		{
			let maxDepth = mTraces.GetSlack(phi.mInst) + mTraces.GetCycles(phi.mInst).mDepth;
			if ((Adjust(branchDepth, phi.mConditionCycles) > maxDepth + limit) ||
				(Adjust(mTraces.GetPHIDepth(phi.mInst, truePred), phi.mTrueCycles) > maxDepth + limit) ||
				(Adjust(mTraces.GetPHIDepth(phi.mInst, falsePred), phi.mFalseCycles) > maxDepth + limit))
				return false;
		}
		return true;
	}

	bool Convert(MachineBasicBlock block)
	{
		bool hasChanged = false;
		let removed = scope List<MachineBasicBlock>();
		while (mConverter.CanConvert(block) && ShouldConvert())
		{
			for (let changed in scope MachineBasicBlock[](mConverter.mHead, mConverter.mTail, mConverter.mTrue, mConverter.mFalse))
				mTraces.Invalidate(changed, true);
			removed.Clear();
			mConverter.Convert(removed);
			hasChanged = true;
			for (let old in removed)
			{
				// Only the tail can dominate other blocks.
				let node = mDominators.GetNode(old);
				while (!node.mChildren.IsEmpty)
					mDominators.ChangeImmediateDominator(node.mChildren.Back.mBlock, mConverter.mHead);
				mDominators.EraseNode(old);
				mLoops.RemoveBlock(old);
				old.mFunc.EraseBlock(old);
			}
		}
		return hasChanged;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || !func.mSubtarget.EnableEarlyIfConversion)
			return;
		let pass = scope EarlyIfConversion(func, manager);
		// Inner branches come first. What a conversion removes is below its block, and has been visited already.
		let order = scope List<MachineBasicBlock>();
		void AddTree(DomTreeNode<MachineBasicBlock> node)
		{
			for (let child in node.mChildren)
				AddTree(child);
			order.Add(node.mBlock);
		}
		AddTree(pass.mDominators.mRootNode);
		bool hasChanged = false;
		for (let block in order)
			hasChanged |= pass.Convert(block);
		if (hasChanged)
			manager.Forget(.PostDominators | .BlockFrequencies);
	}
}
