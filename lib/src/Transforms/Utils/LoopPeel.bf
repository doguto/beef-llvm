// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopPeel.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Finds after how many iterations the phi nodes of a loop do not change any more (or only as induction variables).
class PhiAnalyzer
{
	struct Counter
	{
		public int mCount;
		public bool mIsInduction;
	}

	Loop mLoop;
	int mMax;
	bool mPeelForIV;
	Dictionary<Value, Counter?> mCounters = new .() ~ delete _;

	public this(Loop loop, int max, bool peelForIV)
	{
		mLoop = loop;
		mMax = max;
		mPeelForIV = peelForIV;
	}

	public int GetCount()
	{
		int result = 0;
		for (let phi in mLoop.Header.Phis)
		{
			if (let counter = Calculate(phi))
				result = Math.Max(result, counter.mCount);
			if (result == mMax)
				break;
		}
		return result;
	}

	/// Whether the phi node changes by constants through casts, additions and subtractions.
	bool IsInduction(PHINode phi)
	{
		var current = phi.GetValueFor(mLoop.Latch);
		let visited = scope HashSet<Value>();
		bool hasStep = false;
		while (current != phi)
		{
			let inst = current as Instruction;
			if (!visited.Add(current) || (inst == null) || !mLoop.Contains(inst.mParent))
				return false;
			if (!inst.IsCast)
			{
				if (((inst.mOpcode != .Add) && (inst.mOpcode != .Sub)) || !(inst.GetOperand(1) is ConstantInt))
					return false;
				hasStep = true;
			}
			current = inst.GetOperand(0);
		}
		return hasStep;
	}

	Counter? Calculate(Value value)
	{
		if (mCounters.TryGetValue(value, let known))
			return known;
		// Cycles are unknown.
		mCounters[value] = null;
		let result = CalculateNew(value);
		mCounters[value] = result;
		return result;
	}

	Counter? CalculateNew(Value value)
	{
		if (mLoop.IsInvariant(value))
			return Counter();
		if (let phi = value as PHINode)
		{
			if (phi.mParent != mLoop.Header)
				return null;
			if (mPeelForIV && IsInduction(phi))
				return Counter() { mIsInduction = true };
			let input = Calculate(phi.GetValueFor(mLoop.Latch));
			if ((input == null) || (input.Value.mCount >= mMax))
				return null;
			return Counter() { mCount = input.Value.mCount + 1, mIsInduction = input.Value.mIsInduction };
		}
		let inst = value as Instruction;
		if (inst == null)
			return null;
		if (inst.IsCast)
			return Calculate(inst.GetOperand(0));
		if (!(inst is CmpInst) && !inst.IsBinaryOp)
			return null;
		let left = Calculate(inst.GetOperand(0));
		if (left == null)
			return null;
		let right = Calculate(inst.GetOperand(1));
		if (right == null)
			return null;
		let isInduction = left.Value.mIsInduction || right.Value.mIsInduction;
		if (isInduction && (inst.mOpcode != .Add) && (inst.mOpcode != .Sub))
			return null;
		return Counter() { mCount = Math.Max(left.Value.mCount, right.Value.mCount), mIsInduction = isInduction };
	}
}

/// Finds how many iterations at the start or end of a loop make comparisons in the rest have a known result.
/// (countToEliminateCompares)
class PeelForCompares
{
	const int cMaxDepth = 4;

	Loop mLoop;
	ScalarEvolution mEvolution;
	TargetTransformInfo mTarget;
	uint32 mMax;
	public uint32 mCount, mCountLast;

	public this(Loop loop, int max, ScalarEvolution evolution, TargetTransformInfo target)
	{
		mLoop = loop;
		mEvolution = evolution;
		mTarget = target;
		mMax = (uint32)max;
		if (let backedges = evolution.GetConstantMaxBackedgeTakenCount(loop) as SCEVConstant)
			mMax = Math.Min((uint32)backedges.mValue.mValue.LimitedValue() &- 1, mMax);
	}

	public void Run()
	{
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Select)
					VisitCondition(inst.GetOperand(0), 0);
				if (let minMax = InstCast.AsMinMaxIntrinsic(inst))
					VisitMinMax(minMax);
			}
			let branch = block.Terminator;
			// The comparison in the latch is needed in any case.
			if ((branch.mOpcode == .Br) && (branch.NumSuccessors == 2) && (block != mLoop.Latch))
				VisitCondition(branch.GetOperand(0), 0);
		}
	}

	/// Moves on while the predicate holds. Returns whether it is known to be false then.
	bool PeelWhileKnown(ref uint32 count, ref SCEV value, SCEV bound, SCEV step, CmpPredicate predicate)
	{
		while ((count < mMax) && mEvolution.IsKnownPredicate(predicate, value, bound))
		{
			value = mEvolution.GetAddExpr(value, step);
			count++;
		}
		return mEvolution.IsKnownPredicate(predicate.Inverse, value, bound);
	}

	void VisitCondition(Value condition, int depth)
	{
		if (!condition.mType.IsInteger || (depth >= cMaxDepth))
			return;
		Value a = null, b = null;
		if (Match(condition, m_And(m_Value(ref a), m_Value(ref b))) || Match(condition, m_Or(m_Value(ref a), m_Value(ref b))))
		{
			VisitCondition(a, depth + 1);
			VisitCondition(b, depth + 1);
			return;
		}
		let compare = condition as CmpInst;
		if (compare?.mOpcode != .ICmp)
			return;
		var predicate = SameSignPredicate(compare.mPredicate, compare.HasSameSign);
		var left = mEvolution.GetSCEV(compare.GetOperand(0)), right = mEvolution.GetSCEV(compare.GetOperand(1));
		if (mEvolution.EvaluatePredicate(predicate, left, right) != null)
			return;
		if (!(left is SCEVAddRecExpr))
		{
			if (!(right is SCEVAddRecExpr))
				return;
			Swap!(left, right);
			predicate = predicate.mPredicate.Swapped;
		}
		let rec = (SCEVAddRecExpr)left;
		// Peeling must not leave the predicate unknown again later.
		if (!rec.IsAffine || (rec.mLoop != mLoop)
			|| (!(predicate.IsEquality && rec.mFlags.HasFlag(.NW)) && (mEvolution.GetMonotonicPredicateType(rec, predicate.mPredicate) == null)))
			return;

		var count = mCount;
		var value = rec.EvaluateAtIteration(mEvolution.GetConstant(rec.mType, count), mEvolution);
		if (!mEvolution.IsKnownPredicate(predicate, value, right))
			predicate = predicate.mPredicate.Inverse;
		let step = rec.GetStepRecurrence(mEvolution);
		if (!PeelWhileKnown(ref count, ref value, right, step, predicate.mPredicate))
		{
			if (ShouldPeelLast(predicate, rec, right))
				mCountLast = 1;
			return;
		}
		// An equality may hold for one iteration in the middle.
		let next = mEvolution.GetAddExpr(value, step);
		if (predicate.IsEquality && !mEvolution.IsKnownPredicate(predicate.mPredicate.Inverse, next, right) && !mEvolution.IsKnownPredicate(predicate, value, right)
			&& mEvolution.IsKnownPredicate(predicate, next, right))
		{
			if (count >= mMax)
				return;
			count++;
		}
		mCount = Math.Max(mCount, count);
		mCountLast = Math.Max(mCountLast, count);
	}

	void VisitMinMax(CallBase minMax)
	{
		if (!minMax.mType.IsInteger)
			return;
		var bound = minMax.GetOperand(0), changing = minMax.GetOperand(1);
		if (!mLoop.IsInvariant(bound))
		{
			Swap!(bound, changing);
			if (!mLoop.IsInvariant(bound))
				return;
		}
		let rec = mEvolution.GetSCEV(changing) as SCEVAddRecExpr;
		if ((rec == null) || !rec.IsAffine || (rec.mLoop != mLoop))
			return;
		let limit = mEvolution.GetSCEV(bound);
		let step = rec.GetStepRecurrence(mEvolution);
		let isSigned = (minMax.IntrinsicID == .Smax) || (minMax.IntrinsicID == .Smin);
		CmpPredicate predicate;
		if (mEvolution.IsKnownPositive(step))
			predicate = isSigned ? .ISLT : .IULT;
		else if (mEvolution.IsKnownNegative(step))
			predicate = isSigned ? .ISGT : .IUGT;
		else
			return;
		if (!(isSigned ? rec.mFlags.HasFlag(.NSW) : rec.mFlags.HasFlag(.NUW)))
			return;
		var count = mCount;
		var value = rec.EvaluateAtIteration(mEvolution.GetConstant(rec.mType, count), mEvolution);
		if (PeelWhileKnown(ref count, ref value, limit, step, predicate))
			mCount = count;
		else if (ShouldPeelLast(predicate, rec, limit))
			mCountLast = 1;
	}

	/// Whether the predicate changes in the last iteration.
	bool ShouldPeelLast(SameSignPredicate predicate, SCEVAddRecExpr rec, SCEV right)
	{
		if (!LoopPeeler.CanPeelLast(mLoop, mEvolution))
			return false;
		var backedges = mEvolution.GetBackedgeTakenCount(mLoop);
		if (!mEvolution.IsKnownNonZero(backedges))
		{
			// The count has to be computed in front of the loop then.
			let expander = scope SCEVExpander(mEvolution, "loop-peel");
			if (expander.IsHighCostExpansion(scope SCEV[](backedges), mLoop, InductionUserSimplifier.cCheapExpansionBudget, mTarget,
				mLoop.Predecessor.Terminator))
				return false;
		}
		let guards = scope LoopGuards(mEvolution);
		LoopGuards.Collect(mLoop, mEvolution, guards);
		backedges = mEvolution.ApplyLoopGuards(backedges, guards);
		let bound = mEvolution.ApplyLoopGuards(right, guards);
		let last = rec.EvaluateAtIteration(backedges, mEvolution);
		let beforeLast = rec.EvaluateAtIteration(mEvolution.GetMinusSCEV(backedges, mEvolution.GetOne(backedges.mType)), mEvolution);
		return mEvolution.IsKnownPredicate(predicate.mPredicate.Inverse, last, bound) && mEvolution.IsKnownPredicate(predicate, beforeLast, bound);
	}
}

struct PeelOptions
{
	public int mCount;
	public bool mAllow = true;
	public bool mAllowNests;
	/// Peel the last iteration instead of the first ones.
	public bool mLast;
	/// The count comes from the profile, or may do so.
	public bool mProfiled = true;
}

/// Moves iterations out of a loop.
class LoopPeeler
{
	const String cPeeledCount = "llvm.loop.peeled.count";

	struct Edge
	{
		public BasicBlock mFrom, mTo;
	}

	struct NewDominator
	{
		public BasicBlock mBlock, mDominator;
	}

	LoopUnroller mUnroller;
	Loop mLoop;
	DominatorTree mTree;
	LoopInfo mLoops;
	ScalarEvolution mEvolution;

	public this(LoopUnroller unroller, Loop loop)
	{
		mUnroller = unroller;
		mLoop = loop;
		mTree = unroller.mTree;
		mLoops = unroller.mLoops;
		mEvolution = unroller.mEvolution;
	}

	// Whether to do it

	/// (BasicBlock::getTerminatingDeoptimizeCall)
	public static bool EndsWithDeoptimize(BasicBlock block) =>
		(block.Terminator.mOpcode == .Ret) && ((block.Terminator.mPrev as CallBase)?.IntrinsicID == .ExperimentalDeoptimize);

	/// Whether a block only leads to deoptimization or undefined behavior.
	static bool LeadsToDeoptimize(BasicBlock block)
	{
		var current = block;
		let visited = scope HashSet<BasicBlock>();
		for (int depth = 0; (depth < 8) && (current != null) && visited.Add(current); depth++)
		{
			if ((current.Terminator.mOpcode == .Unreachable) || EndsWithDeoptimize(current))
				return true;
			current = current.UniqueSuccessor;
		}
		return false;
	}

	/// The blocks reached by leaving the loop from another block than the latch.
	public static void GetNonLatchExits(Loop loop, List<BasicBlock> result)
	{
		let latch = loop.Latch;
		let visited = scope HashSet<BasicBlock>();
		for (let block in loop.mBlocks)
		{
			if (block == latch)
				continue;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (!loop.Contains(successor) && visited.Add(successor))
					result.Add(successor);
			}
		}
	}

	bool CanPeel()
	{
		if (!mLoop.IsSimplifyForm)
			return false;
		if (mUnroller.GetFlag("disable-advanced-peeling"))
		{
			for (let exit in GetNonLatchExits(mLoop, .. scope .()))
			{
				if (!LeadsToDeoptimize(exit))
					return false;
			}
		}
		return true;
	}

	/// The comparison at the end of the only exiting block, the latch, must count to a bound in steps of one.
	public static bool CanPeelLast(Loop loop, ScalarEvolution evolution)
	{
		let latch = loop.Latch;
		if ((evolution.GetBackedgeTakenCount(loop) is SCEVCouldNotCompute) || (latch == null) || (latch != loop.ExitingBlock))
			return false;
		let branch = latch.Terminator;
		if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2))
			return false;
		let compare = branch.GetOperand(0) as CmpInst;
		if ((compare?.mOpcode != .ICmp) || !compare.HasOneUse)
			return false;
		let bound = compare.GetOperand(1);
		if (!((compare.mPredicate == .IEQ) && (branch.GetSuccessor(1) == loop.Header)) && !((compare.mPredicate == .INE) && (branch.GetSuccessor(0) == loop.Header)))
			return false;
		if (!bound.mType.IsInteger || !evolution.IsLoopInvariant(evolution.GetSCEV(bound), loop))
			return false;
		let rec = evolution.GetSCEV(compare.GetOperand(0)) as SCEVAddRecExpr;
		return (rec != null) && rec.IsAffine && (rec.mLoop == loop) && rec.GetStepRecurrence(evolution).IsOne;
	}

	/// Whether loads that are only safe because of an earlier exit would control the exits.
	/// (peelToTurnInvariantLoadsDereferenceable)
	bool HelpsInvariantLoads()
	{
		if (mLoop.ExitingBlock != null)
			return false;
		for (let exit in GetNonLatchExits(mLoop, .. scope .()))
		{
			if (exit.Terminator.mOpcode != .Unreachable)
				return false;
		}
		let layout = mLoop.Header.mFunc.mModule.mDataLayout;
		let users = scope HashSet<Value>();
		void AddUsers(Instruction inst)
		{
			for (let use in inst.Uses)
				users.Add(use.mUser);
		}
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (inst.MayWriteMemory && ((call == null) || !ModRefEffects(call.MemoryEffects).OnlyAccessesInaccessibleMem))
					return false;
				if (users.Contains(inst))
					AddUsers(inst);
				if ((block == mLoop.Header) || (inst.mOpcode != .Load))
					continue;
				let pointer = ((MemoryInst)inst).Pointer;
				if (mTree.Dominates(block, mLoop.Latch) && mLoop.IsInvariant(pointer)
					&& !Loads.IsDereferenceableAndAligned(pointer, inst.mType, 1, layout, inst, mUnroller.mAssumptions, mTree))
					AddUsers(inst);
			}
		}
		for (let block in mLoop.GetExitingBlocks(.. scope .()))
		{
			if (users.Contains(block.Terminator))
				return true;
		}
		return false;
	}

	/// The profile is only used for loops that have no exits but the latch and to deoptimization.
	bool HasOtherExits()
	{
		let latch = mLoop.Latch;
		if ((latch.Terminator.mOpcode != .Br) || (latch.Terminator.NumSuccessors != 2) || !mLoop.IsExiting(latch))
			return true;
		for (let exit in GetNonLatchExits(mLoop, .. scope .()))
		{
			if (!EndsWithDeoptimize(exit))
				return true;
		}
		return false;
	}

	/// Sets the count and what follows from it. (computePeelCount)
	public void ComputeCount(ref PeelOptions options, int loopSize, int tripCount, uint32 threshold)
	{
		let targetCount = options.mCount;
		options.mCount = 0;
		options.mLast = false;
		if (!CanPeel() || (!options.mAllowNests && !mLoop.IsInnermost))
			return;
		if (let forced = mUnroller.GetOption("unroll-force-peel-count"))
		{
			options.mCount = forced;
			options.mProfiled = true;
			return;
		}
		// Peeling at least doubles the size.
		if (!options.mAllow || (2 * loopSize > threshold))
			return;
		let limit = mUnroller.GetOption("unroll-peel-max-count") ?? 7;
		let already = mLoop.GetIntOption(cPeeledCount) ?? 0;
		if (already >= limit)
			return;
		let max = Math.Min(limit, threshold / loopSize - 1);

		int desired = targetCount;
		if (max > desired)
			desired = Math.Max(desired, scope PhiAnalyzer(mLoop, max, mUnroller.GetFlag("enable-peeling-for-iv")).GetCount());
		let compares = scope PeelForCompares(mLoop, max, mEvolution, mUnroller.mTarget)..Run();
		desired = Math.Max(desired, compares.mCount);
		if ((desired == 0) && HelpsInvariantLoads())
			desired = 1;
		if (desired > 0)
		{
			desired = Math.Min(desired, max);
			if (desired + already <= limit)
			{
				options.mCount = desired;
				options.mProfiled = false;
				return;
			}
		}
		if (compares.mCountLast > 0)
		{
			let last = Math.Min(compares.mCountLast, max);
			if (last + already <= limit)
			{
				options.mCount = last;
				options.mProfiled = false;
				options.mLast = true;
				return;
			}
		}
		// Loops with a known count are unrolled instead.
		if ((tripCount != 0) || !options.mProfiled || !mLoop.Header.mFunc.HasProfileData || HasOtherExits())
			return;
		if (let estimate = mLoop.EstimatedTripCount)
		{
			if (estimate + already <= max)
				options.mCount = estimate;
		}
	}

	// Doing it

	Value MapFromLoop(ValueMap map, Value value) => LoopUnroller.MapFromLoop(mLoop, map, value);

	/// Copies a loop inside the peeled one with its blocks. (cloneLoop)
	void CloneInner(Loop original, Loop parent, ValueMap map)
	{
		let result = new Loop(map.Map(original.Header));
		mUnroller.AddLoop(result, parent);
		for (let block in original.mBlocks)
		{
			if ((block != original.Header) && (mLoops.GetLoop(block) == original))
				mLoops.AddBlock(map.Map(block), result);
		}
		for (let inner in original.mSubLoops)
			CloneInner((Loop)inner, result, map);
	}

	/// Puts one more iteration between top and bottom. last maps to the values of the iteration before.
	/// (cloneLoopBlocks)
	void CloneIteration(int iteration, bool isLast, BasicBlock top, BasicBlock bottom, BasicBlock skippingBlock, List<Edge> exits, List<BasicBlock> newBlocks,
		LoopBlocksDFS order, ValueMap map, ValueMap last, List<MDNode> scopeLists)
	{
		let header = mLoop.Header, latch = mLoop.Latch, preheader = mLoop.Preheader;
		let parent = mLoop.Parent;
		for (int i < order.Count)
		{
			let block = order.GetRPO(i);
			let clone = Cloning.CloneBasicBlock(block, map, ".peel");
			newBlocks.Add(clone);
			if ((parent != null) && (mLoops.GetLoop(block) == mLoop))
				mLoops.AddBlock(clone, parent);
			map.Set(block, clone);
			mTree.AddNewBlock(clone, (block == header) ? top : map.Map(mTree.GetNode(block).mIDom.mBlock));
		}
		Cloning.CloneAndAdaptScopes(scopeLists, newBlocks, scope $"Peel{iteration}");
		for (let inner in mLoop.mSubLoops)
			CloneInner((Loop)inner, parent, map);

		top.Terminator.SetSuccessor(0, map.Map(header));
		let newLatch = map.Map(latch);
		let end = newLatch.Terminator;
		for (int i < end.NumSuccessors)
		{
			if (isLast)
				end.SetSuccessor(i, bottom);
			else if (end.GetSuccessor(i) == header)
			{
				end.SetSuccessor(i, bottom);
				break;
			}
		}
		mTree.ChangeImmediateDominator(bottom, newLatch);

		for (let phi in header.Phis)
		{
			let copy = (PHINode)map.Find(phi);
			if (isLast)
			{
				// It starts with what the loop ended with, or was skipped with.
				copy.EraseFromParent();
				let start = LoopUnroller.InsertPhi(top, phi.mType, "");
				if (skippingBlock != null)
					start.AddIncoming(phi.GetValueFor(preheader), skippingBlock);
				start.AddIncoming(phi.GetValueFor(latch), latch);
				map.Set(phi, start);
				continue;
			}
			map.Set(phi, (iteration == 0) ? copy.GetValueFor(preheader) : MapFromLoop(last, copy.GetValueFor(latch)));
			copy.EraseFromParent();
		}
		for (let edge in exits)
		{
			for (let phi in edge.mTo.Phis)
			{
				phi.AddIncoming(MapFromLoop(map, phi.GetValueFor(edge.mFrom)), map.Map(edge.mFrom));
				mEvolution.ForgetLcssaPhiWithNewPredecessor(mLoop, phi);
			}
		}
		last.AddAll(map);
	}

	/// (peelLoop)
	public void Peel(int count, bool isLast)
	{
		let loop = mLoop;
		let order = scope LoopBlocksDFS(loop, mLoops);
		let header = loop.Header, preheader = loop.Preheader, latch = loop.Latch;
		let exits = scope List<Edge>();
		for (let block in loop.mBlocks)
		{
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (!loop.Contains(successor))
					exits.Add(.() { mFrom = block, mTo = successor });
			}
		}
		// Blocks outside that the loop dominates can be reached from the copies.
		let dominators = scope List<NewDominator>();
		for (let block in loop.mBlocks)
		{
			let dominator = mTree.FindNearestCommonDominator(block, latch);
			for (let child in mTree.GetNode(block).mChildren)
			{
				if (!loop.Contains(child.mBlock))
					dominators.Add(.() { mBlock = child.mBlock, mDominator = dominator });
			}
		}

		BasicBlock top, bottom, newPreheader = null;
		let exitPhis = scope List<PHINode>();
		let exitValues = scope List<Value>();
		if (isLast)
		{
			let exit = loop.ExitBlock;
			for (let phi in exit.Phis)
			{
				exitPhis.Add(phi);
				exitValues.Add(phi.GetValueFor(latch));
			}
			let backedges = mEvolution.GetBackedgeTakenCount(loop);
			top = BasicBlockUtils.SplitEdge(latch, exit, mTree, mLoops);
			bottom = BasicBlockUtils.SplitBlock(top, top.Terminator, mTree, mLoops);
			top.SetName(scope $"{exit.Name}.peel.begin");
			bottom.SetName(scope $"{exit.Name}.peel.next");
			if (mEvolution.IsKnownNonZero(backedges))
			{
				let probability = loop.BackedgeProbability;
				if (!probability.IsUnknown && !probability.Complement.IsZero)
					loop.BackedgeProbability = .FromDouble(1 - 1 / Math.Max(1 / probability.Complement.ToDouble() - 1, 1.0));
			}
			else
				newPreheader = GuardLoop(backedges, preheader, top);
		}
		else
		{
			top = BasicBlockUtils.SplitEdge(preheader, header, mTree, mLoops);
			bottom = BasicBlockUtils.SplitBlock(top, top.Terminator, mTree, mLoops);
			newPreheader = BasicBlockUtils.SplitBlock(bottom, bottom.Terminator, mTree, mLoops);
			top.SetName(scope $"{header.Name}.peel.begin");
			bottom.SetName(scope $"{header.Name}.peel.next");
			newPreheader.SetName(scope $"{preheader.Name}.peel.newph");
		}

		let end = latch.Terminator;
		let scopeLists = Cloning.FindDeclaredScopes(loop.mBlocks, .. scope .());
		let map = scope ValueMap(), last = scope ValueMap();
		for (int iteration < count)
		{
			let newBlocks = scope List<BasicBlock>();
			CloneIteration(iteration, isLast, top, bottom, (newPreheader != null) ? preheader : null, exits, newBlocks, order, map, last, scopeLists);
			for (let block in newBlocks)
			{
				for (let inst in block.Instructions)
					map.RemapWithRecords(inst);
			}
			if (isLast)
			{
				let compare = (Instruction)end.GetOperand(0);
				let bound = compare.GetOperand(1);
				let builder = scope FoldingBuilder(compare);
				compare.SetOperand(1, builder.Binary(.Sub, bound, builder.GetInt(bound.mType, 1)));
			}
			else if (iteration == 0)
			{
				for (let change in dominators)
					mTree.ChangeImmediateDominator(change.mBlock, last.Map(change.mDominator));
			}
			((Instruction)map.Find(end)).SetMetadata((.)MDKind.Loop, null);

			top = bottom;
			bottom = BasicBlockUtils.SplitBlock(bottom, bottom.Terminator, mTree, mLoops);
			bottom.SetName(scope $"{header.Name}.peel.next");
			for (let block in newBlocks)
				BasicBlockUtils.MoveBefore(block, top);
		}

		if (isLast)
		{
			for (int i < exitPhis.Count)
			{
				exitPhis[i].ReplaceAllUsesWith(MapFromLoop(map, exitValues[i]));
				exitPhis[i].EraseFromParent();
			}
			scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.Form(loop);
		}
		else
		{
			for (let phi in header.Phis)
				LoopUnroller.SetValueFor(phi, newPreheader, MapFromLoop(last, phi.GetValueFor(latch)));
		}

		let total = (loop.GetIntOption(cPeeledCount) ?? 0) + count;
		loop.SetIntOption(cPeeledCount, (uint32)total);
		if (let estimate = loop.EstimatedTripCount)
			loop.SetEstimatedTripCount((estimate < total) ? 0 : (uint32)(estimate - total));
		let outer = loop.Parent ?? loop;
		mEvolution.ForgetTopmostLoop(outer);
		mEvolution.ForgetBlockAndLoopDispositions();
		mUnroller.Canonicalize(outer);
	}

	/// Skips the loop when only the last iteration is to be done. Returns the new preheader.
	BasicBlock GuardLoop(SCEV backedges, BasicBlock preheader, BasicBlock lastIteration)
	{
		let result = BasicBlockUtils.SplitEdge(preheader, mLoop.Header, mTree, mLoops);
		let oldBranch = preheader.Terminator;
		let count = scope SCEVExpander(mEvolution, "loop-peel").ExpandCodeFor(backedges, backedges.mType, oldBranch);
		let builder = scope FoldingBuilder(oldBranch);
		let branch = builder.CondBr(builder.Compare(.INE, count, builder.GetInt(count.mType, 0)), result, lastIteration);
		let end = mLoop.Latch.Terminator;
		if (ProfData.Extract(end, var first, var second))
		{
			if (!mLoop.Contains(end.GetSuccessor(0)))
				Swap!(first, second);
			ProfData.Set(branch, scope uint64[](first, second));
		}
		oldBranch.EraseFromParent();
		mTree.ChangeImmediateDominator(lastIteration, preheader);
		return result;
	}
}
