// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SimpleLoopUnswitch.cpp and hasPartialIVCondition of llvm/lib/Transforms/Utils/LoopUtils.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// simple-loop-unswitch: takes decisions that do not change in a loop in front of it. Decisions to leave the loop only move there
/// (trivial); for others there are two versions of the loop afterwards.
class SimpleLoopUnswitchPass : LoopPass
{
	bool mNonTrivial, mTrivial;

	public this(bool nonTrivial, bool trivial)
	{
		mNonTrivial = nonTrivial;
		mTrivial = trivial;
	}

	public override bool Run(Loop loop, LoopPassContext context) => scope LoopUnswitch(loop, context).Run(mTrivial, mNonTrivial);
}

class LoopUnswitch
{
	readonly int mThreshold, mSiblingsTopLevelDivisor, mParentBlocksDivisor, mInitialUnscaledCandidates, mMemoryThreshold;
	readonly bool mUseCostMultiplier, mUnswitchGuards, mInjectConditions, mEstimateProfile, mFreezes;
	const uint32 cInjectionHotness = 16;
	const String cName = "simple-loop-unswitch";

	/// A decision that could be taken in front of the loop.
	class Candidate
	{
		public Instruction mInst;
		public List<Value> mInvariants = new .() ~ delete _;
		public InstructionCost mCost;
		/// The invariant comparison mInvariants[0] <= mInvariants[1], which must be added to the loop first, goes here.
		public BasicBlock mInjectedSuccessor;

		public this(Instruction inst, params Span<Value> invariants)
		{
			mInst = inst;
			mInvariants.AddRange(invariants);
		}
	}

	Loop mLoop;
	LoopPassContext mContext;
	IRFunction mFunc;
	DominatorTree mTree;
	LoopInfo mLoops;
	ScalarEvolution mEvolution;
	MemorySSAUpdater mMemory ~ delete _;
	List<Candidate> mCandidates = new .() ~ DeleteContainerAndItems!(_);
	/// The instructions that compute the branch condition in the header, which stays the same as long as the branch has
	/// a certain result.
	List<Value> mPartial = new .() ~ delete _;
	bool mPartialResult;

	public this(Loop loop, LoopPassContext context)
	{
		mLoop = loop;
		mContext = context;
		mFunc = context.mFunc;
		mTree = context.mTree;
		mLoops = context.mLoops;
		mEvolution = context.mEvolution;
		if (context.mMemory != null)
			mMemory = new .(context.mMemory);
		let analyses = context.mAnalyses;
		mThreshold = analyses.GetOption("unswitch-threshold", 50);
		mUseCostMultiplier = analyses.GetOption("enable-unswitch-cost-multiplier", 1) != 0;
		mSiblingsTopLevelDivisor = analyses.GetOption("unswitch-siblings-toplevel-div", 2);
		mParentBlocksDivisor = analyses.GetOption("unswitch-parent-blocks-div", 8);
		mInitialUnscaledCandidates = analyses.GetOption("unswitch-num-initial-unscaled-candidates", 8);
		mUnswitchGuards = analyses.GetOption("simple-loop-unswitch-guards", 1) != 0;
		mMemoryThreshold = analyses.GetOption("simple-loop-unswitch-memoryssa-threshold", 100);
		mInjectConditions = analyses.GetOption("simple-loop-unswitch-inject-invariant-conditions", 1) != 0;
		mEstimateProfile = analyses.GetOption("simple-loop-unswitch-estimate-profile", 1) != 0;
		mFreezes = analyses.GetOption("freeze-loop-unswitch-cond", 1) != 0;
	}

	public bool Run(bool trivial, bool nonTrivial)
	{
		if (!mLoop.IsSimplifyForm)
			return false;
		if (trivial && UnswitchAllTrivial())
		{
			Finish(true, false, false, scope .());
			return true;
		}
		return (nonTrivial || mContext.mAnalyses.HasFlag("enable-nontrivial-unswitch")) && !mFunc.HasOptSize && IsSafeForNonTrivial() && UnswitchBest();
	}

	/// select i1 x, true, false is x.
	static Value SkipTrivialSelect(Value value)
	{
		var current = value;
		while (true)
		{
			let select = current as Instruction;
			if ((select == null) || (select.mOpcode != .Select) || !Match(select.GetOperand(1), m_One()) || !Match(select.GetOperand(2), m_Zero()))
				return current;
			current = select.GetOperand(0);
		}
	}

	/// The invariant operands of a tree of nothing but and or nothing but or.
	void CollectInvariants(Instruction root, List<Value> result)
	{
		let isAnd = Match(root, m_LogicalAnd()), isOr = Match(root, m_LogicalOr());
		let work = scope List<Instruction>()..Add(root);
		let visited = scope HashSet<Instruction>()..Add(root);
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i);
				if (operand is Constant)
					continue;
				if (mLoop.IsInvariant(operand))
				{
					result.Add(operand);
					continue;
				}
				let next = SkipTrivialSelect(operand) as Instruction;
				if ((next != null) && ((isAnd && Match(next, m_LogicalAnd())) || (isOr && Match(next, m_LogicalOr()))) && visited.Add(next))
					work.Add(next);
			}
		}
	}

	void ReplaceUsesInLoop(Value invariant, Constant replacement)
	{
		for (let use in invariant.Uses)
		{
			let user = use.mUser as Instruction;
			if ((user != null) && mLoop.Contains(user.mParent))
				use.Set(replacement);
		}
	}

	bool ArePhisInvariant(BasicBlock exiting, BasicBlock exit)
	{
		for (let phi in exit.Phis)
		{
			if (!mLoop.IsInvariant(phi.GetValueFor(exiting)))
				return false;
		}
		return true;
	}

	/// Ends a block, whose terminator the branch replaces, with a branch on the invariants to toUnswitched if one of them is true or,
	/// with !direction, false.
	Instruction BuildPartialBranch(BasicBlock block, List<Value> invariants, bool direction, BasicBlock toUnswitched, BasicBlock toNormal,
		Instruction context, Instruction old)
	{
		let weights = scope List<uint64>();
		var hasWeights = mEstimateProfile && ProfData.Extract(old, weights);
		if (hasWeights && ((double)weights[direction ? 0 : 1] / (double)(weights[0] + weights[1]) > 0.5))
			hasWeights = false;
		let end = block.Terminator;
		let builder = scope FoldingBuilder(end);
		builder.mLocation = null;
		Value condition = null;
		let frozen = scope List<Value>();
		for (var invariant in invariants)
		{
			if (mFreezes && !ValueTracking.IsGuaranteedNotToBeUndefOrPoison(invariant, null, context, mTree))
				invariant = Freeze(invariant, end);
			frozen.Add(invariant);
		}
		for (let value in frozen)
			condition = (condition == null) ? value : builder.Binary(direction ? .Or : .And, condition, value);
		return ReplaceByBranch(end, condition, direction ? toUnswitched : toNormal, direction ? toNormal : toUnswitched,
			hasWeights ? old.GetMetadata((.)MDKind.Prof) : null, true);
	}

	Instruction Freeze(Value value, Instruction before)
	{
		let freeze = Instruction.CreateFreeze(value);
		freeze.InsertBefore(before);
		mFunc.mSymbols.SetName(freeze, scope $"{value.Name}.fr");
		return freeze;
	}

	Instruction ReplaceByBranch(Instruction end, Value condition, BasicBlock ifTrue, BasicBlock ifFalse, MDNode weights, bool noteUnknown)
	{
		let branch = new Instruction(.Br, mFunc.Context.VoidType, condition, ifTrue, ifFalse);
		branch.InsertBefore(end);
		if (weights != null)
			branch.SetMetadata((.)MDKind.Prof, weights);
		else if (noteUnknown)
			ProfData.SetUnknownIfProfiled(branch, cName);
		end.EraseFromParent();
		return branch;
	}

	static Instruction Jump(BasicBlock from, BasicBlock to, MDNode location)
	{
		let jump = new Instruction(.Br, to.Context.VoidType, to);
		from.Insert(jump);
		jump.DebugLoc = location;
		return jump;
	}

	/// The exit had only edges from the loop, which now come from the old preheader.
	static void MovePhis(BasicBlock block, BasicBlock oldPreheader)
	{
		for (let phi in block.Phis)
		{
			for (int i < phi.NumIncoming)
				phi.SetIncomingBlock(i, oldPreheader);
		}
	}

	/// The split off exit is entered from the exit and the old preheader.
	void SplitPhis(BasicBlock exit, BasicBlock unswitched, BasicBlock exiting, BasicBlock oldPreheader, bool isFull)
	{
		let position = unswitched.mFirst;
		for (let phi in exit.Phis)
		{
			let copy = new PHINode(phi.mType, 2);
			unswitched.Insert(copy, position);
			mFunc.mSymbols.SetName(copy, scope $"{phi.Name}.split");
			for (int i = phi.NumIncoming - 1; i >= 0; i--)
			{
				if (phi.GetIncomingBlock(i) != exiting)
					continue;
				let value = phi.GetIncomingValue(i);
				if (isFull)
					phi.RemoveIncoming(i);
				copy.AddIncoming(value, oldPreheader);
			}
			phi.ReplaceAllUsesWith(copy);
			copy.AddIncoming(phi, exit);
		}
	}

	void UpdateLoop(Loop loop)
	{
		scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.Form(loop);
		LoopUtils.FormDedicatedExitBlocks(loop, mTree, mLoops, true, mMemory);
	}

	/// The loop may no longer be entered again from loops around it whose exits it leads to.
	void HoistToNewParent(BasicBlock preheader)
	{
		let old = mLoop.Parent;
		if (old == null)
			return;
		Loop parent = null;
		for (let exit in mLoop.GetExitBlocks(.. scope .()))
		{
			let loop = mLoops.GetLoop(exit);
			if ((loop != null) && ((parent == null) || parent.Contains(loop)))
				parent = loop;
		}
		if (parent == old)
			return;
		SetLoop(preheader, parent);
		old.RemoveChild(mLoop);
		AddLoop(mLoop, parent);
		for (var loop = old; loop != parent; loop = loop.Parent)
		{
			RemoveBlocks(loop, scope (block) => (block == preheader) || mLoop.Contains(block));
			UpdateLoop(loop);
		}
	}

	void SetLoop(BasicBlock block, Loop loop)
	{
		if (loop == null)
			mLoops.mLoops.Remove(block);
		else
			mLoops.mLoops[block] = loop;
	}

	void AddLoop(Loop loop, Loop parent)
	{
		if (parent != null)
			parent.AddChild(loop);
		else
		{
			loop.mParent = null;
			mLoops.mTopLevel.Add(loop);
		}
	}

	static void RemoveBlocks(Loop loop, delegate bool(BasicBlock) isGone)
	{
		for (let block in loop.mBlocks)
		{
			if (isGone(block))
				loop.[Friend]mBlockSet.Remove(block);
		}
		loop.mBlocks.RemoveAll(isGone);
	}

	/// The outermost loop that has an edge out of the block, or else the innermost around it.
	Loop GetTopMostExitingLoop(BasicBlock exit)
	{
		let innermost = mLoops.GetLoop(exit);
		var result = innermost;
		for (var loop = innermost; loop != null; loop = loop.Parent)
		{
			if (loop.IsExiting(exit))
				result = loop;
		}
		return result;
	}

	// Trivial cases

	BasicBlock SplitExit(BasicBlock exit)
	{
		let result = BasicBlockUtils.SplitBlock(exit, exit.mFirst, mTree, mLoops);
		mMemory?.MoveAllAfterSplit(exit, result, result.mFirst);
		return result;
	}

	bool UnswitchTrivialBranch(Instruction branch)
	{
		let invariants = scope List<Value>();
		let condition = SkipTrivialSelect(branch.GetOperand(0));
		let isFull = mLoop.IsInvariant(condition);
		if (isFull)
			invariants.Add(condition);
		else if (let inst = condition as Instruction)
			CollectInvariants(inst, invariants);
		if (invariants.IsEmpty)
			return false;
		int exitIndex = 0;
		if (mLoop.Contains(branch.GetSuccessor(0)))
		{
			exitIndex = 1;
			if (mLoop.Contains(branch.GetSuccessor(1)))
				return false;
		}
		let direction = exitIndex == 0;
		let exit = branch.GetSuccessor(exitIndex), next = branch.GetSuccessor(1 - exitIndex), block = branch.mParent;
		if (!ArePhisInvariant(block, exit))
			return false;
		if (!isFull && !(direction ? Match(condition, m_LogicalOr()) : Match(condition, m_LogicalAnd())))
			return false;

		if (let exitLoop = GetTopMostExitingLoop(exit))
			mEvolution.ForgetLoop(exitLoop);
		else
			mEvolution.ForgetTopmostLoop(mLoop);
		mEvolution.ForgetBlockAndLoopDispositions();

		let oldPreheader = mLoop.Preheader;
		let preheader = BasicBlockUtils.SplitEdge(oldPreheader, mLoop.Header, mTree, mLoops, mMemory);
		let unswitched = (isFull && (exit.UniquePredecessor != null)) ? exit : SplitExit(exit);
		if (isFull)
		{
			oldPreheader.Terminator.EraseFromParent();
			let location = branch.DebugLoc;
			// MemorySSA must first see the graph with only the new edges.
			let temporary = branch.Clone();
			block.Insert(temporary);
			branch.MoveTo(oldPreheader, null);
			branch.SetOperand(0, condition);
			branch.SetSuccessor(exitIndex, unswitched);
			branch.SetSuccessor(1 - exitIndex, preheader);
			mTree.InsertEdge(oldPreheader, unswitched);
			mMemory?.ApplyUpdates(scope CFGUpdate[](.Insert(oldPreheader, unswitched)), mTree);
			Jump(block, next, location);
			temporary.EraseFromParent();
			mMemory?.RemoveEdge(block, exit);
			mTree.DeleteEdge(block, exit);
		}
		else
		{
			BuildPartialBranch(oldPreheader, invariants, direction, unswitched, preheader, null, branch);
			mTree.InsertEdge(oldPreheader, unswitched);
			mMemory?.ApplyUpdates(scope CFGUpdate[](.Insert(oldPreheader, unswitched)), mTree);
		}
		if (unswitched == exit)
			MovePhis(unswitched, oldPreheader);
		else
			SplitPhis(exit, unswitched, block, oldPreheader, isFull);
		let replacement = mFunc.Context.GetBool(!direction);
		for (let invariant in invariants)
			ReplaceUsesInLoop(invariant, replacement);
		if (isFull)
			HoistToNewParent(preheader);
		return true;
	}

	bool UnswitchTrivialSwitch(Instruction inst)
	{
		let condition = inst.GetOperand(0);
		if (!mLoop.IsInvariant(condition))
			return false;
		let block = inst.mParent;
		bool IsUnswitchable(BasicBlock exit)
		{
			if (mLoop.Contains(exit) || !ArePhisInvariant(block, exit))
				return false;
			let end = exit.Terminator;
			return (end.mOpcode != .Unreachable) || (exit.FirstNonPhi != end);
		}
		let indices = scope List<int>();
		for (int i < inst.NumCases)
		{
			if (IsUnswitchable(inst.GetCaseBlock(i)))
				indices.Add(i);
		}
		var defaultExit = IsUnswitchable(inst.SwitchDefault) ? inst.SwitchDefault : null;
		if ((defaultExit == null) && indices.IsEmpty)
			return false;

		var outer = mLoop;
		void Widen(BasicBlock exit)
		{
			let loop = GetTopMostExitingLoop(exit);
			if ((loop == null) || ((outer != null) && loop.Contains(outer)))
				outer = loop;
		}
		if (defaultExit != null)
			Widen(defaultExit);
		for (let index in indices)
		{
			if (outer != null)
				Widen(inst.GetCaseBlock(index));
		}
		if (outer != null)
			mEvolution.ForgetLoop(outer);
		else
			mEvolution.ForgetTopmostLoop(mLoop);

		let profile = scope SwitchProfile(inst);
		let defaultWeight = profile.GetWeight(0);
		if (defaultExit != null)
			inst.SetOperand(1, null);
		let exitCases = scope List<(ConstantInt value, BasicBlock block, uint64? weight)>();
		for (int i = indices.Count - 1; i >= 0; i--)
		{
			let index = indices[i];
			exitCases.Add((inst.GetCaseValue(index), inst.GetCaseBlock(index), profile.GetWeight(index + 1)));
			profile.RemoveCase(index);
		}
		// All that remains may go to one block.
		BasicBlock common = null;
		if (inst.NumCases > 0)
		{
			common = inst.GetCaseBlock(0);
			for (int i = 1; i < inst.NumCases; i++)
			{
				if (inst.GetCaseBlock(i) != common)
					common = null;
			}
		}
		if (defaultExit == null)
		{
			if (inst.NumCases == 0)
				common = inst.SwitchDefault;
			else if (inst.SwitchDefault != common)
				common = null;
		}

		let oldPreheader = mLoop.Preheader;
		let preheader = BasicBlockUtils.SplitEdge(oldPreheader, mLoop.Header, mTree, mLoops, mMemory);
		let location = inst.DebugLoc;
		oldPreheader.Terminator.EraseFromParent();
		let moved = new Instruction(.Switch, inst.mType, condition, preheader);
		moved.ReserveCases(exitCases.Count);
		oldPreheader.Insert(moved);
		moved.DebugLoc = location;

		let whole = scope SetVector<BasicBlock>();
		let splits = scope List<(BasicBlock exit, BasicBlock split)>();
		{
			let newProfile = scope SwitchProfile(moved);
			BasicBlock Prepare(BasicBlock exit)
			{
				if (!exit.HasPredecessors)
				{
					if (whole.Add(exit))
						MovePhis(exit, oldPreheader);
					return exit;
				}
				for (let entry in splits)
				{
					if (entry.exit == exit)
						return entry.split;
				}
				let split = SplitExit(exit);
				SplitPhis(exit, split, block, oldPreheader, true);
				splits.Add((exit, split));
				return split;
			}
			if (defaultExit != null)
				defaultExit = Prepare(defaultExit);
			for (int i = exitCases.Count - 1; i >= 0; i--)
				exitCases[i].block = Prepare(exitCases[i].block);
			for (int i = exitCases.Count - 1; i >= 0; i--)
				newProfile.AddCase(exitCases[i].value, exitCases[i].block, exitCases[i].weight);
			if (defaultExit != null)
			{
				moved.SetSuccessor(0, defaultExit);
				newProfile.SetWeight(0, defaultWeight);
				for (int i < inst.NumCases)
					newProfile.AddCase(inst.GetCaseValue(i), preheader, profile.GetWeight(i + 1));
			}
			else if (defaultWeight != null)
			{
				var sum = defaultWeight.Value;
				for (int i < inst.NumCases)
					sum += profile.GetWeight(i + 1).Value;
				newProfile.SetWeight(0, sum);
			}
		}

		if (common != null)
		{
			for (int i = (defaultExit == null) ? 0 : 1; i < inst.NumCases; i++)
				common.RemovePredecessor(block);
			profile.Erase();
			Jump(block, common, location);
		}
		else if (defaultExit != null)
		{
			let last = inst.NumCases - 1;
			inst.SetOperand(1, inst.GetCaseBlock(last));
			profile.SetWeight(0, profile.GetWeight(last + 1));
			profile.RemoveCase(last);
		}
		let updates = scope List<CFGUpdate>();
		void Move(BasicBlock from, BasicBlock to)
		{
			updates.Add(.Delete(block, from));
			updates.Add(.Insert(oldPreheader, to));
		}
		for (let exit in whole)
			Move(exit, exit);
		for (let (exit, split) in splits)
			Move(exit, split);
		if (mMemory != null)
			mMemory.ApplyUpdates(updates, mTree, true);
		else
			mTree.ApplyUpdates(updates);
		HoistToNewParent(preheader);
		return true;
	}

	/// Follows the path from the header as long as nothing happens on it.
	bool UnswitchAllTrivial()
	{
		bool changed = false;
		let visited = scope HashSet<BasicBlock>();
		var block = mLoop.Header;
		while (mLoop.Contains(block) && visited.Add(block))
		{
			if (let first = mMemory?.mMemory.GetFirstDef(block))
			{
				if (!(first is MemoryPhi) || (first != mMemory.mMemory.GetLastDef(block)))
					return changed;
			}
			for (let inst in block.Instructions)
			{
				if (inst.MayHaveSideEffects)
					return changed;
			}
			let end = block.Terminator;
			if (end.mOpcode == .Switch)
			{
				if ((end.GetOperand(0) is Constant) || !UnswitchTrivialSwitch(end))
					return changed;
			}
			else if (!end.IsConditional || (SkipTrivialSelect(end.GetOperand(0)) is Constant) || !UnswitchTrivialBranch(end))
				return changed;
			changed = true;
			let jump = block.Terminator;
			if ((jump.mOpcode != .Br) || jump.IsConditional)
				return changed;
			block = jump.GetSuccessor(0);
		}
		return changed;
	}

	// Candidates

	bool IsSafeForNonTrivial()
	{
		if (!LoopUnroller.IsSafeToClone(mLoop))
			return false;
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mType.mKind == .Token) && inst.IsUsedOutsideOfBlock(block))
					return false;
				if ((let call = inst as CallBase) && call.IsConvergent)
					return false;
			}
		}
		if (scope LoopBlocksDFS(mLoop, mLoops).HasIrreducibleCFG(mLoops))
			return false;
		for (let exit in mLoop.GetUniqueExitBlocks(.. scope .()))
		{
			let opcode = exit.FirstNonPhi.mOpcode;
			if ((opcode == .CleanupPad) || (opcode == .CatchSwitch))
				return false;
		}
		return true;
	}

	void AddCandidate(Instruction inst, Value condition)
	{
		let value = SkipTrivialSelect(condition);
		if (value is Constant)
			return;
		if (mLoop.IsInvariant(value))
		{
			mCandidates.Add(new .(inst, value));
			return;
		}
		if (Match(value, m_LogicalAnd()) || Match(value, m_LogicalOr()))
		{
			let invariants = scope List<Value>();
			CollectInvariants((Instruction)value, invariants);
			if (!invariants.IsEmpty)
				mCandidates.Add(new .(inst, params invariants));
		}
	}

	void CollectCandidates()
	{
		for (let block in mLoop.mBlocks)
		{
			if (mLoops.GetLoop(block) != mLoop)
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Select)
				{
					let condition = inst.GetOperand(0);
					if (condition.mType.IsIntegerOf(1) && !inst.mType.IsIntegerOf(1))
						AddCandidate(inst, condition);
				}
				else if (mUnswitchGuards && InstCast.IsGuard(inst))
				{
					let condition = SkipTrivialSelect(inst.GetOperand(0));
					if (!(condition is Constant) && mLoop.IsInvariant(condition))
						mCandidates.Add(new .(inst, condition));
				}
			}
			let end = block.Terminator;
			if (end.mOpcode == .Switch)
			{
				let condition = end.GetOperand(0);
				if (!(condition is Constant) && mLoop.IsInvariant(condition) && (block.UniqueSuccessor == null))
					mCandidates.Add(new .(end, condition));
			}
			else if (end.IsConditional && (end.GetSuccessor(0) != end.GetSuccessor(1)))
				AddCandidate(end, end.GetOperand(0));
		}
		if ((mMemory == null) || (mLoop.FindOption("llvm.loop.unswitch.partial.disable") != null))
			return;
		let end = mLoop.Header.Terminator;
		for (let candidate in mCandidates)
		{
			if (candidate.mInst == end)
				return;
		}
		if (FindPartialCondition())
			mCandidates.Add(new .(end, params mPartial));
	}

	/// Whether the condition of the header is computed only from loads that nothing changes while control stays on one side of the
	/// branch on it.
	bool FindPartialCondition()
	{
		let end = mLoop.Header.Terminator;
		if (!end.IsConditional)
			return false;
		let condition = end.GetOperand(0) as Instruction;
		if ((condition == null) || !((condition is CmpInst) || (condition.mOpcode == .Trunc)) || !mLoop.Contains(condition.mParent))
			return false;
		mPartial.Add(condition);
		let work = scope List<Value>();
		void AddOperands(Instruction inst)
		{
			for (int i < inst.NumOperands)
				work.Add(inst.GetOperand(i));
		}
		AddOperands(condition);
		let accesses = scope List<MemoryAccess>();
		let locations = scope List<MemoryLocation>();
		while (!work.IsEmpty)
		{
			let inst = work.PopBack() as Instruction;
			if ((inst == null) || !mLoop.Contains(inst.mParent))
				continue;
			if (let load = inst as MemoryInst)
			{
				if ((load.mOpcode != .Load) || load.IsVolatile || load.IsAtomic)
				{
					mPartial.Clear();
					return false;
				}
			}
			else if (inst.mOpcode != .GetElementPtr)
			{
				mPartial.Clear();
				return false;
			}
			mPartial.Add(inst);
			if (let access = mMemory.mMemory.GetAccess(inst))
			{
				let use = access as MemoryUse;
				if (use == null)
				{
					mPartial.Clear();
					return false;
				}
				accesses.Add(use.Defining);
				locations.Add(MemoryLocation.Get(inst));
			}
			AddOperands(inst);
		}
		if (end.GetSuccessor(0) != end.GetSuccessor(1))
		{
			for (int i < 2)
			{
				if (HasNoClobbersOnPath(end.GetSuccessor(i), accesses, locations))
				{
					mPartialResult = i == 0;
					return true;
				}
			}
		}
		mPartial.Clear();
		return false;
	}

	bool HasNoClobbersOnPath(BasicBlock successor, List<MemoryAccess> starts, List<MemoryLocation> locations)
	{
		let seen = scope HashSet<BasicBlock>()..Add(mLoop.Header);
		let blocks = scope List<BasicBlock>()..Add(successor);
		while (!blocks.IsEmpty)
		{
			let block = blocks.PopBack();
			if (mLoop.Contains(block) && seen.Add(block))
				block.GetSuccessors(blocks);
		}
		// The value would be needed only once.
		if (seen.Count < 2)
			return false;
		let analysis = mContext.mAnalyses.Get<AAResults>(mFunc);
		let work = scope List<MemoryAccess>(starts.GetEnumerator());
		let visited = scope HashSet<MemoryAccess>();
		while (!work.IsEmpty)
		{
			let access = work.PopBack();
			if (!visited.Add(access) || !seen.Contains(access.mBlock))
				continue;
			if (visited.Count >= mMemoryThreshold)
				return false;
			if (access is MemoryUse)
				continue;
			if (let def = access as MemoryDef)
			{
				for (let location in locations)
				{
					if (analysis.GetModRefInfo(def.mInst, location).HasFlag(.Mod))
						return false;
				}
			}
			for (let use in access.Uses)
				work.Add((MemoryAccess)use.mUser);
		}
		return true;
	}

	/// i < x and i < y with x <= y decided in front of the loop make the second comparison superfluous.
	void CollectInjections()
	{
		if (!mTree.IsReachable(mLoop.Header))
			return;
		let latch = mLoop.Latch;
		if (latch == null)
			return;
		let groups = scope List<(Value value, List<(Instruction branch, Value invariant, BasicBlock successor)> compares)>();
		defer { for (let group in groups) delete group.compares; }
		void AddInjection(Instruction branch, CmpInst compare)
		{
			var predicate = compare.mPredicate;
			Value a = compare.GetOperand(0), b = compare.GetOperand(1);
			var ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
			if (!mLoop.Contains(ifTrue))
			{
				predicate = predicate.Inverse;
				Swap!(ifTrue, ifFalse);
			}
			if (mLoop.IsInvariant(a))
			{
				predicate = predicate.Swapped;
				Swap!(a, b);
			}
			if ((predicate == .ISGE) && Match(b, m_Zero()))
			{
				predicate = .IULT;
				b = ConstantInt.Get(b.mType, APInt.SignedMin(b.mType.ScalarSizeInBits));
			}
			if (mLoop.IsInvariant(a) || !mLoop.IsInvariant(b) || (predicate != .IULT) || !mLoop.Contains(ifTrue) || mLoop.Contains(ifFalse) ||
				(mLoop.Header == ifTrue))
				return;
			// It must be very likely that the loop goes on.
			if (!ProfData.Extract(branch, let trueWeight, let falseWeight))
				return;
			let sum = trueWeight + falseWeight;
			if ((sum == 0) || (BranchProbability.Get(cInjectionHotness - 1, cInjectionHotness).Numerator >
				BranchProbability.Get((branch.GetSuccessor(0) == ifTrue) ? trueWeight : falseWeight, sum).Numerator))
				return;
			while ((a as Instruction)?.mOpcode == .ZExt)
				a = ((Instruction)a).GetOperand(0);
			for (let group in groups)
			{
				if (group.value == a)
				{
					group.compares.Add((branch, b, ifTrue));
					return;
				}
			}
			let compares = new List<(Instruction branch, Value invariant, BasicBlock successor)>();
			compares.Add((branch, b, ifTrue));
			groups.Add((a, compares));
		}
		for (var node = mTree.GetNode(latch); mLoop.Contains(node.mBlock); node = node.mIDom)
		{
			let block = node.mBlock;
			let end = block.Terminator;
			if ((mLoops.GetLoop(block) == mLoop) && end.IsConditional)
			{
				if (let compare = end.GetOperand(0) as CmpInst)
				{
					if ((compare.mOpcode == .ICmp) && compare.GetOperand(0).mType.IsInteger)
						AddInjection(end, compare);
				}
			}
			if (node.mIDom == null)
				break;
		}
		for (let group in groups)
		{
			for (int i = 1; i < group.compares.Count; i++)
			{
				let previous = group.compares[i - 1];
				mCandidates.Add(new .(previous.branch, group.compares[i].invariant, previous.invariant) { mInjectedSuccessor = previous.successor });
			}
		}
	}

	/// Adds the comparison and a branch on it to the loop.
	void Inject(Candidate candidate)
	{
		let preheader = mLoop.Preheader;
		var a = candidate.mInvariants[0], b = candidate.mInvariants[1];
		let old = candidate.mInst;
		let block = old.mParent, inside = candidate.mInjectedSuccessor;
		let outside = (inside == old.GetSuccessor(0)) ? old.GetSuccessor(1) : old.GetSuccessor(0);
		let symbols = mFunc.mSymbols;
		Value Widen(Value value, IRType type)
		{
			let builder = scope FoldingBuilder(preheader.Terminator);
			let wide = builder.Cast(.ZExt, value, type);
			if (wide is Instruction)
				symbols.SetName(wide, scope $"{value.Name}.wide");
			return wide;
		}
		if (a.mType != b.mType)
		{
			if (a.mType.ScalarSizeInBits < b.mType.ScalarSizeInBits)
				a = Widen(a, b.mType);
			else
				b = Widen(b, a.mType);
		}
		let compare = CmpInst.Create(.IULE, a, b);
		compare.InsertBefore(preheader.Terminator);
		symbols.SetName(compare, "injected.cond");
		let check = new BasicBlock(mFunc.Context);
		mFunc.Insert(check, inside);
		symbols.SetName(check, scope $"{block.Name}.check");
		let branch = new Instruction(.Br, mFunc.Context.VoidType, compare, inside, check);
		branch.InsertBefore(old);
		branch.DebugLoc = old.DebugLoc;
		ProfData.SetUnknownIfProfiled(branch, cName);
		let copy = new Instruction(.Br, mFunc.Context.VoidType, old.GetOperand(0), old.GetSuccessor(0), old.GetSuccessor(1));
		check.Insert(copy);
		// The builder is at the end of the new block, but still has the location of the old branch.
		copy.DebugLoc = old.DebugLoc;
		copy.SetMetadata((.)MDKind.Prof, old.GetMetadata((.)MDKind.Prof));
		old.EraseFromParent();
		for (let phi in inside.Phis)
			phi.AddIncoming(phi.GetValueFor(block), check);
		for (let phi in outside.Phis)
		{
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) == block)
					phi.SetIncomingBlock(i, check);
			}
		}
		let updates = scope CFGUpdate[](.Insert(block, check), .Insert(check, inside), .Insert(check, outside), .Delete(block, outside));
		mTree.ApplyUpdates(updates);
		mMemory?.ApplyUpdates(updates, mTree);
		mLoops.AddBlock(check, mLoop);
		candidate.mInst = branch;
		candidate.mInvariants..Clear().Add(compare);
		candidate.mInjectedSuccessor = null;
	}

	// Costs

	InstructionCost GetSubtreeCost(DomTreeNode<BasicBlock> node, Dictionary<BasicBlock, InstructionCost> costs)
	{
		if (!costs.TryGetValue(node.mBlock, var cost))
			return 0;
		for (let child in node.mChildren)
			cost = cost + GetSubtreeCost(child, costs);
		return cost;
	}

	/// Whether the edge to successor dominates it.
	bool IsOnlyEntry(BasicBlock block, BasicBlock successor)
	{
		if (successor.UniquePredecessor != null)
			return true;
		for (let pred in successor.GetPredecessors(.. scope .()))
		{
			if ((pred != block) && !mTree.Dominates(successor, pred))
				return false;
		}
		return true;
	}

	/// What unswitching adds.
	InstructionCost GetCost(Instruction inst, bool isFull, InstructionCost loopCost, Dictionary<BasicBlock, InstructionCost> costs)
	{
		if (inst.mOpcode == .Select)
			return loopCost;
		let block = inst.mParent;
		let visited = scope HashSet<BasicBlock>();
		InstructionCost saved = 0;
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			if (!visited.Add(successor))
				continue;
			if (!isFull)
			{
				// One side stays in both versions.
				let condition = SkipTrivialSelect(inst.GetOperand(0));
				int kept;
				if (Match(condition, m_LogicalAnd()))
					kept = 1;
				else if (Match(condition, m_LogicalOr()))
					kept = 0;
				else
					kept = mPartialResult ? 0 : 1;
				if (successor == inst.GetSuccessor(kept))
					continue;
			}
			if (IsOnlyEntry(block, successor))
				saved = saved + GetSubtreeCost(mTree.GetNode(successor), costs);
		}
		let count = InstCast.IsGuard(inst) ? 2 : visited.Count;
		return (loopCost - saved) * (count - 1);
	}

	/// -1 for 0.
	static int Log2(int value) => MathExtras.Log2((uint64)value);

	/// Many candidates in many loops would make the function explode.
	int GetCostMultiplier(Instruction inst)
	{
		let latch = mLoop.Latch;
		int CountInside(Instruction end)
		{
			int count = 0;
			for (int i < end.NumSuccessors)
				count += mLoop.Contains(end.GetSuccessor(i)) ? 1 : 0;
			return count;
		}
		// Unswitching an exit makes no copies.
		if (mTree.Dominates(inst.mParent, latch) && (InstCast.IsGuard(inst) || (inst.IsTerminator && (CountInside(inst) <= 1))))
			return 1;
		let parent = mLoop.Parent;
		let parentMultiplier = (parent != null) ? Math.Max(parent.mBlocks.Count / mParentBlocksDivisor, 1) : 1;
		let siblings = (parent != null) ? parent.mSubLoops.Count : mLoops.mTopLevel.Count;
		int clones = 0;
		for (let candidate in mCandidates)
		{
			let other = candidate.mInst;
			let skipExits = mTree.Dominates(other.mParent, latch);
			if (other.mOpcode == .Select)
				clones++;
			else if (InstCast.IsGuard(other))
				clones += skipExits ? 0 : 1;
			else
			{
				let end = other.mParent.Terminator;
				clones += Log2(skipExits ? CountInside(end) : end.NumSuccessors);
			}
		}
		let power = Math.Max(clones - mInitialUnscaledCandidates, 0);
		let siblingsMultiplier = Math.Max((parent != null) ? siblings : siblings / mSiblingsTopLevelDivisor, 1);
		if ((power > Log2(mThreshold)) || (siblingsMultiplier > mThreshold) || (parentMultiplier > mThreshold))
			return mThreshold;
		return Math.Min(siblingsMultiplier * (1 << power), mThreshold);
	}

	Candidate FindBest()
	{
		let ephemeral = scope HashSet<Value>();
		CodeMetrics.GetEphemeralValues(mLoop, mContext.mAnalyses.Get<AssumptionCache>(mFunc), ephemeral);
		let target = mContext.mAnalyses.Get<TargetTransformInfo>(mFunc);
		let kind = mFunc.HasMinSize ? TargetCostKind.CodeSize : TargetCostKind.SizeAndLatency;
		let costs = scope Dictionary<BasicBlock, InstructionCost>();
		InstructionCost loopCost = 0;
		for (let block in mLoop.mBlocks)
		{
			InstructionCost cost = 0;
			for (let inst in block.Instructions)
			{
				if (!ephemeral.Contains(inst))
					cost = cost + target.GetInstructionCost(inst, kind);
			}
			loopCost = loopCost + cost;
			costs[block] = cost;
		}
		Candidate best = null;
		for (let candidate in mCandidates)
		{
			let inst = candidate.mInst;
			let isFull = (inst.mOpcode != .Br) || (candidate.mInjectedSuccessor != null) ||
				((candidate.mInvariants.Count == 1) && (candidate.mInvariants[0] == SkipTrivialSelect(inst.GetOperand(0))));
			candidate.mCost = GetCost(inst, isFull, loopCost, costs) * (mUseCostMultiplier ? GetCostMultiplier(inst) : 1);
			if ((best == null) || (candidate.mCost < best.mCost))
				best = candidate;
		}
		return best;
	}

	bool IsWellDefinedAtPreheader(Value value) =>
		ValueTracking.IsGuaranteedNotToBeUndefOrPoison(value, mContext.mAnalyses.Get<AssumptionCache>(mFunc), mLoop.Preheader.Terminator, mTree);

	bool UnswitchBest()
	{
		CollectCandidates();
		if (mInjectConditions && (mLoop.FindOption("llvm.loop.unswitch.injection.disable") == null))
			CollectInjections();
		if (mCandidates.IsEmpty)
			return false;
		let best = FindBest();
		if (best.mCost >= mThreshold)
			return false;
		let isInjected = best.mInjectedSuccessor != null;
		let partialBranch = mLoop.Header.Terminator;
		if (isInjected)
			Inject(best);
		if (best.mInst != partialBranch)
			mPartial.Clear();
		bool freeze;
		if (best.mInst.mOpcode == .Select)
		{
			freeze = !IsWellDefinedAtPreheader(best.mInst.GetOperand(0));
			best.mInst = TurnSelectIntoBranch(best.mInst);
		}
		else
		{
			if (InstCast.IsGuard(best.mInst))
				best.mInst = TurnGuardIntoBranch((CallBase)best.mInst);
			freeze = mFreezes && !scope LoopSafetyInfo(mLoop).IsGuaranteedToExecute(best.mInst, mTree, mLoop) &&
				!IsWellDefinedAtPreheader(SkipTrivialSelect(best.mInst.GetOperand(0)));
		}
		Unswitch(best.mInst, best.mInvariants, freeze, isInjected);
		return true;
	}

	/// Splits the block in front of the instruction with a new block for the case that the condition holds.
	void SplitAndBranch(Value condition, Instruction before, MDNode weights, out BasicBlock newBlock, out BasicBlock tail)
	{
		let head = before.mParent;
		let old = head.GetSuccessors(.. scope .());
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, before, false, weights, out newBlock, out tail);
		let updates = scope List<CFGUpdate>()..Add(.Insert(head, newBlock))..Add(.Insert(head, tail));
		let seen = scope HashSet<BasicBlock>();
		for (let successor in old)
		{
			if (!seen.Add(successor))
				continue;
			updates.Add(.Insert(tail, successor));
			updates.Add(.Delete(head, successor));
		}
		updates.Add(.Insert(newBlock, tail));
		mTree.ApplyUpdates(updates);
	}

	Instruction TurnSelectIntoBranch(Instruction select)
	{
		let head = select.mParent;
		SplitAndBranch(select.GetOperand(0), select, select.GetMetadata((.)MDKind.Prof), let newBlock, let tail);
		mLoops.AddBlock(newBlock, mLoop);
		mLoops.AddBlock(tail, mLoop);
		mMemory?.MoveAllAfterSplit(head, tail, select);
		let phi = new PHINode(select.mType, 2);
		tail.Insert(phi, select);
		mFunc.mSymbols.SetName(phi, "unswitched.select");
		phi.AddIncoming(select.GetOperand(1), newBlock);
		phi.AddIncoming(select.GetOperand(2), head);
		phi.DebugLoc = select.DebugLoc;
		select.ReplaceAllUsesWith(phi);
		select.EraseFromParent();
		return head.Terminator;
	}

	/// The guard moves to a block that never goes on.
	Instruction TurnGuardIntoBranch(CallBase guard)
	{
		let block = guard.mParent;
		let context = mFunc.Context;
		SplitAndBranch(guard.GetOperand(0), guard, mEstimateProfile ? ProfData.CreateBranchWeights(context, scope uint64[](1, (1 << 20) - 1)) : null, let deoptimize, let guarded);
		let jump = deoptimize.Terminator;
		let unreachable = new Instruction(.Unreachable, context.VoidType);
		unreachable.InsertBefore(jump);
		unreachable.DebugLoc = jump.DebugLoc;
		jump.EraseFromParent();
		mTree.DeleteEdge(deoptimize, guarded);
		mLoops.AddBlock(guarded, mLoop);
		let branch = block.Terminator;
		branch.SwapSuccessors();
		mFunc.mSymbols.SetName(guarded, "guarded");
		mFunc.mSymbols.SetName(deoptimize, "deopt");
		mMemory?.MoveAllAfterSplit(block, guarded, guard);
		guard.MoveTo(deoptimize, unreachable, true);
		guard.SetOperand(0, context.GetBool(false));
		mMemory?.MoveToPlace(mMemory.mMemory.GetAccess(guard), deoptimize, .BeforeTerminator);
		return branch;
	}

	/// Queues what is new and decides what happens next to the current loop.
	void Finish(bool isValid, bool isPartial, bool isInjected, List<Loop> newLoops)
	{
		if (!newLoops.IsEmpty)
		{
			GraphUtils.Reverse(newLoops);
			mContext.AddReversed(newLoops);
		}
		if (!isValid)
			return;
		if (isPartial)
			mLoop.ReplaceOptions("llvm.loop.unswitch.partial", "llvm.loop.unswitch.partial.disable");
		else if (isInjected)
			mLoop.ReplaceOptions("llvm.loop.unswitch.injection", "llvm.loop.unswitch.injection.disable");
		else
			mContext.RevisitCurrent();
	}
}
