// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopUtils.cpp (rewriteLoopExitValues)
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

enum ReplaceExitValue
{
	Never, OnlyCheap, NoHardUse,
	/// Cheap values of induction variables that the loop itself does not need.
	UnusedIV,
	Always
}

extension LoopUtils
{
	/// A value that a phi node behind the loop gets from it.
	struct ExitValue : this(PHINode phi, int index, SCEV expr, Instruction before, bool isHighCost);

	/// Whether something with side effects in the loop depends on the instruction.
	static bool HasHardUser(Loop loop, Instruction inst)
	{
		let seen = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		seen.Add(inst);
		work.Add(inst);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			if (!loop.Contains(current.mParent))
				continue;
			if (current.MayHaveSideEffects)
				return true;
			for (let user in current.Users)
			{
				if (seen.Add((Instruction)user))
					work.Add((Instruction)user);
			}
		}
		return false;
	}

	/// Whether loop-deletion could delete the loop once the exit values are replaced.
	static bool CanBeDeletedAfterRewrite(Loop loop, List<ExitValue> values)
	{
		let exiting = loop.GetExitingBlocks(.. scope .());
		let exits = loop.GetUniqueExitBlocks(.. scope .());
		if ((loop.Preheader == null) || (exits.Count != 1) || (exiting.Count != 1))
			return false;
		for (let phi in exits[0].Phis)
		{
			let incoming = phi.GetValueFor(exiting[0]) as Instruction;
			if (incoming == null)
				continue;
			bool isRewritten = false;
			for (let value in values)
			{
				if ((value.phi == phi) && (phi.GetIncomingValue(value.index) == incoming))
				{
					isRewritten = true;
					break;
				}
			}
			if (!isRewritten && !loop.HasInvariantOperands(incoming))
				return false;
		}
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayHaveSideEffects)
					return false;
			}
		}
		return true;
	}

	/// Whether the phi node is an integer or pointer induction of the loop. An integer one has a binary operator that increments
	/// it, which is null otherwise and stays as it was if there is no induction.
	static bool IsInductionPhi(PHINode phi, Loop loop, ScalarEvolution evolution, ref Instruction increment)
	{
		if ((phi == null) || (loop.Preheader == null) || (phi.mParent != loop.Header) || (loop.Latch == null) || !evolution.IsSCEVable(phi.mType))
			return false;
		let recurrence = evolution.GetSCEV(phi) as SCEVAddRecExpr;
		if ((recurrence == null) || !recurrence.IsAffine || (recurrence.mLoop != loop))
			return false;
		let next = phi.mType.IsInteger ? phi.GetValueFor(loop.Latch) as Instruction : null;
		increment = ((next != null) && next.mOpcode.IsBinaryOp) ? next : null;
		return true;
	}

	/// Whether an induction variable or its increment has no other uses than each other and phi nodes, with exitPhi among them.
	static bool IsUnusedInduction(Instruction inst, PHINode exitPhi, Loop loop, ScalarEvolution evolution)
	{
		Instruction increment = null;
		if (let phi = inst as PHINode)
		{
			if (!IsInductionPhi(phi, loop, evolution, ref increment))
				return false;
			for (let use in inst.Uses)
			{
				let user = use.mUser as Instruction;
				if ((user == null) || (!(user is PHINode) && (!user.mOpcode.IsBinaryOp || (user != increment))))
					return false;
			}
			return true;
		}
		if (!inst.mOpcode.IsBinaryOp)
			return false;
		for (let use in inst.Uses)
		{
			let phi = use.mUser as PHINode;
			if ((phi != exitPhi) && !IsInductionPhi(phi, loop, evolution, ref increment))
				return false;
		}
		return inst == increment;
	}

	/// Computes values that are used behind the loop there, if they are known as an expression. Returns how many.
	public static int RewriteLoopExitValues(Loop loop, LoopInfo loops, TargetLibraryInfo library, ScalarEvolution evolution, TargetTransformInfo target,
		SCEVExpander expander, ReplaceExitValue mode, WeakValueList dead, int budget = InductionUserSimplifier.cCheapExpansionBudget)
	{
		bool CanExpand(SCEV s) => !(s is SCEVCouldNotCompute) && evolution.IsLoopInvariant(s, loop) && expander.IsSafeToExpand(s);

		let values = scope List<ExitValue>();
		for (let exit in loop.GetUniqueExitBlocks(.. scope .()))
		{
			for (let phi in exit.Phis)
			{
				if (!phi.HasUses || !evolution.IsSCEVable(phi.mType))
					continue;
				for (int i < phi.NumIncoming)
				{
					let inst = phi.GetIncomingValue(i) as Instruction;
					if ((inst == null) || (loops.GetLoop(phi.GetIncomingBlock(i)) != loop) || !loop.Contains(inst.mParent))
						continue;
					if ((mode == .UnusedIV) && !IsUnusedInduction(inst, phi, loop, evolution))
						continue;
					// One value for all exits is more likely to be shared than one for each.
					var value = evolution.GetSCEVAtScope(inst, (Loop)loop.Parent);
					if (!CanExpand(value))
					{
						let count = evolution.GetExitCount(loop, phi.GetIncomingBlock(i));
						if (count is SCEVCouldNotCompute)
							continue;
						let recurrence = evolution.GetSCEV(inst) as SCEVAddRecExpr;
						if ((recurrence != null) && (recurrence.mLoop == loop))
							value = recurrence.EvaluateAtIteration(count, evolution);
						if (!CanExpand(value))
							continue;
					}
					if ((mode != .Always) && !(value is SCEVConstant) && !(value is SCEVUnknown) && HasHardUser(loop, inst))
						continue;
					// Expanding one value now would change the costs of the others.
					let isHighCost = expander.IsHighCostExpansion(scope SCEV[](value), loop, budget, target, inst);
					let before = ((inst is PHINode) || (inst.mOpcode == .LandingPad)) ? inst.mParent.FirstInsertionPoint : inst;
					values.Add(.(phi, i, value, before, isHighCost));
				}
			}
		}

		let canBeDeleted = CanBeDeletedAfterRewrite(loop, values);
		int count = 0;
		for (let value in values)
		{
			if (((mode == .OnlyCheap) || (mode == .UnusedIV)) && !canBeDeleted && value.isHighCost)
				continue;
			let phi = value.phi;
			let replacement = expander.ExpandCodeFor(value.expr, phi.mType, value.before);
			count++;
			let inst = (Instruction)phi.GetIncomingValue(value.index);
			phi.SetIncomingValue(value.index, replacement);
			// Users of the phi node may have expressions that refer to the loop.
			evolution.ForgetValue(phi);
			if (Local.IsTriviallyDead(inst, library))
				dead.Add(inst);
			if ((phi.NumIncoming == 1) && loops.ReplacementPreservesLCSSA(phi, replacement))
			{
				phi.ReplaceAllUsesWith(replacement);
				phi.EraseFromParent();
			}
		}
		return count;
	}
}
