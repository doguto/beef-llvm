// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopDeletion.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// loop-deletion: deletes loops without effect, and cuts back edges that are never taken.
class LoopDeletionPass : LoopPass
{
	typealias FirstValues = Dictionary<Value, Value>;

	Loop mLoop;
	DominatorTree mTree;
	LoopInfo mLoops;
	ScalarEvolution mEvolution;
	bool mUseSymbolicExecution;

	public override bool Run(Loop loop, LoopPassContext context)
	{
		mLoop = loop;
		mTree = context.mTree;
		mLoops = context.mLoops;
		mEvolution = context.mEvolution;
		mUseSymbolicExecution = context.mAnalyses.GetOption("loop-deletion-enable-symbolic-execution", 1) != 0;
		bool changed = false;
		if (IsDead(ref changed))
			LoopUtils.DeleteDeadLoop(loop, mTree, mEvolution, mLoops, context.mMemory);
		else if (IsBackedgeNeverTaken())
			LoopUtils.BreakLoopBackedge(loop, mTree, mEvolution, mLoops, context.mMemory);
		else
			return changed;
		context.MarkDeleted(loop);
		return true;
	}

	/// Whether the loop can be deleted as a whole. May move invariant values out of it.
	bool IsDead(ref bool changed)
	{
		let preheader = mLoop.Preheader;
		if ((preheader == null) || !mLoop.HasDedicatedExits)
			return false;
		let exit = mLoop.UniqueExitBlock;
		if (exit != null)
		{
			if (exit.FirstNonPhi.IsEHPad)
				return false;
			if (IsNeverEntered(preheader))
			{
				mEvolution.ForgetLoop(mLoop);
				for (let phi in exit.Phis)
				{
					for (int i < phi.NumIncoming)
						phi.SetIncomingValue(i, PoisonValue.Get(phi.mType));
				}
				return true;
			}
		}
		else if (!mLoop.GetExitBlocks(.. scope .()).IsEmpty)
			return false;
		return HasNoEffect(exit, preheader, ref changed);
	}

	/// Every branch to the preheader goes elsewhere because of a constant condition.
	static bool IsNeverEntered(BasicBlock preheader)
	{
		if (preheader.IsEntry)
			return false;
		for (let pred in preheader.GetPredecessors(.. scope .()))
		{
			let branch = pred.Terminator;
			if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2))
				return false;
			let condition = branch.GetOperand(0) as ConstantInt;
			if ((condition == null) || (branch.GetSuccessor(condition.IsNullValue ? 1 : 0) == preheader))
				return false;
		}
		return true;
	}

	bool HasNoEffect(BasicBlock exit, BasicBlock preheader, ref bool changed)
	{
		// In LCSSA form, what is used behind the loop goes through phi nodes in the exit.
		if (exit != null)
		{
			let exiting = mLoop.GetExitingBlocks(.. scope .());
			for (let phi in exit.Phis)
			{
				let value = phi.GetValueFor(exiting[0]);
				for (let block in exiting)
				{
					if (phi.GetValueFor(block) != value)
						return false;
				}
				if (!mLoop.MakeInvariant(value, ref changed, preheader.Terminator, null, mEvolution))
					return false;
			}
		}
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayHaveSideEffects && ((inst as CallBase)?.IsDroppable != true))
					return false;
			}
		}

		// Without a duty to make progress, an endless loop is an effect.
		if (preheader.mFunc.mAttributes.HasFn(.MustProgress) || preheader.mFunc.mAttributes.HasFn(.WillReturn))
			return true;
		if (scope LoopBlocksDFS(mLoop, mLoops).HasIrreducibleCFG(mLoops))
			return false;
		let work = scope List<Loop>();
		work.Add(mLoop);
		while (!work.IsEmpty)
		{
			let loop = work.PopBack();
			if (loop.HasMustProgress)
				continue;
			if (mEvolution.GetConstantMaxBackedgeTakenCount(loop) is SCEVCouldNotCompute)
				return false;
			for (let inner in loop.mSubLoops)
				work.Add((Loop)inner);
		}
		return true;
	}

	bool IsBackedgeNeverTaken()
	{
		if (mLoop.Latch == null)
			return false;
		if (mEvolution.GetConstantMaxBackedgeTakenCount(mLoop).IsZero)
			return true;
		let count = mEvolution.GetBackedgeTakenCount(mLoop);
		if (count.IsZero)
			return true;
		if (!(count is SCEVCouldNotCompute) && mEvolution.IsKnownNonZero(count))
			return false;
		return ExitsInFirstIteration();
	}

	/// What the value is in the first iteration, as far as known.
	static Value GetFirstValue(Value value, FirstValues values, SimplifyQuery query)
	{
		let inst = value as Instruction;
		if (inst == null)
			return value;
		if (values.TryGetValue(value, let known))
			return known;
		Value first = null;
		if (inst.mOpcode.IsBinaryOp)
			first = InstructionSimplify.SimplifyBinOp(inst.mOpcode, GetFirstValue(inst.GetOperand(0), values, query), GetFirstValue(inst.GetOperand(1), values, query), query);
		else if (inst.mOpcode == .ICmp)
			first = InstructionSimplify.SimplifyICmpInst(((CmpInst)inst).CmpPredicate, GetFirstValue(inst.GetOperand(0), values, query),
				GetFirstValue(inst.GetOperand(1), values, query), query);
		else if (inst.mOpcode == .Select)
		{
			if (let condition = GetFirstValue(inst.GetOperand(0), values, query) as ConstantInt)
				first = GetFirstValue(inst.GetOperand(condition.mValue.IsAllOnes ? 1 : 2), values, query);
		}
		return values[value] = first ?? value;
	}

	/// Follows the branches of the first iteration as far as their conditions are known. True if that does not lead to the
	/// back edge.
	bool ExitsInFirstIteration()
	{
		if (!mUseSymbolicExecution)
			return false;
		let predecessor = mLoop.Predecessor;
		if (predecessor == null)
			return false;
		let header = mLoop.Header;
		let latch = mLoop.Latch;
		// Every block must come after its predecessors apart from latches.
		let order = scope LoopBlocksDFS(mLoop, mLoops);
		if (order.HasIrreducibleCFG(mLoops))
			return false;

		let liveBlocks = scope HashSet<BasicBlock>();
		let liveEdges = scope HashSet<BasicBlockEdge>();
		let values = scope FirstValues();
		let query = SimplifyQuery(header.mFunc.mModule.mDataLayout);
		liveBlocks.Add(header);

		void MarkLive(BasicBlock from, BasicBlock to)
		{
			liveBlocks.Add(to);
			liveEdges.Add(.(from, to));
		}

		/// The value from the live predecessors, if there is only one.
		Value GetOnlyInput(PHINode phi)
		{
			let block = phi.mParent;
			if (block == header)
				return phi.GetValueFor(predecessor);
			Value only = null;
			for (int i < phi.NumIncoming)
			{
				if (!liveEdges.Contains(.(phi.GetIncomingBlock(i), block)))
					continue;
				let value = phi.GetIncomingValue(i);
				if (value is PoisonValue)
					continue;
				if ((only != null) && (only != value))
					return null;
				only = value;
			}
			return only ?? PoisonValue.Get(phi.mType);
		}

		for (int index < order.Count)
		{
			let block = order.GetRPO(index);
			if (!liveBlocks.Contains(block))
				continue;
			let terminator = block.Terminator;
			BasicBlock target = null;
			bool isKnown = false;
			if (mLoops.GetLoop(block) == mLoop)
			{
				for (let phi in block.Phis)
				{
					if (!phi.mType.IsInteger)
						continue;
					let input = GetOnlyInput(phi);
					if ((input != null) && mTree.Dominates(input, terminator))
						values[phi] = GetFirstValue(input, values, query);
				}
				if ((terminator.mOpcode == .Br) && (terminator.NumSuccessors == 2))
				{
					let compare = terminator.GetOperand(0) as Instruction;
					if ((compare != null) && (compare.mOpcode == .ICmp))
					{
						let known = GetFirstValue(compare, values, query);
						if (known is UndefValue)
						{
							isKnown = true;
							// Take it that the branch leaves the loop if it can.
							if (mLoop.Contains(terminator.GetSuccessor(0)) && mLoop.Contains(terminator.GetSuccessor(1)))
								target = terminator.GetSuccessor(0);
						}
						else if (let constant = known as ConstantInt)
						{
							isKnown = true;
							target = terminator.GetSuccessor(constant.mValue.IsAllOnes ? 0 : 1);
						}
					}
				}
				else if (terminator.mOpcode == .Switch)
				{
					if (let constant = GetFirstValue(terminator.GetOperand(0), values, query) as ConstantInt)
					{
						isKnown = true;
						let found = terminator.FindCaseValue(constant);
						target = (found >= 0) ? terminator.GetCaseBlock(found) : terminator.SwitchDefault;
					}
				}
			}
			if (target != null)
				MarkLive(block, target);
			else if (!isKnown)
			{
				for (int i < terminator.NumSuccessors)
					MarkLive(block, terminator.GetSuccessor(i));
			}
		}
		return !liveEdges.Contains(.(latch, header));
	}
}
