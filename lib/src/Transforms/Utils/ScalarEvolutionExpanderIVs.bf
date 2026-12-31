// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/ScalarEvolutionExpander.cpp (hoistIVInc, replaceCongruentIVs)
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

extension SCEVExpander
{
	/// The previous value of an increment whose step is known in front of before, or null. Getelementptr with another
	/// element type than i8 has to be allowed.
	Instruction GetIncrementedValue(Instruction inst, Instruction before, bool allowScale)
	{
		if (inst == before)
			return null;
		switch (inst.mOpcode)
		{
		case .Add, .Sub:
			let step = inst.GetOperand(1) as Instruction;
			return ((step == null) || mSE.mTree.Dominates(step, before)) ? inst.GetOperand(0) as Instruction : null;
		case .BitCast: return inst.GetOperand(0) as Instruction;
		case .GetElementPtr:
			for (int i = 1; i < inst.NumOperands; i++)
			{
				let index = inst.GetOperand(i);
				if (index is Constant)
					continue;
				if ((index is Instruction) && !mSE.mTree.Dominates((Instruction)index, before))
					return null;
				if (allowScale)
					continue;
				if (!inst.GEPSourceType.IsIntegerOf(8))
					return null;
				break;
			}
			return inst.GetOperand(0) as Instruction;
		default: return null;
		}
	}

	/// No insertion point may be in front of an instruction that moves away.
	void FixupInsertPoints(Instruction inst)
	{
		if (mBuilder.mBefore == inst)
			mBuilder.SetInsertPoint(inst.mNext);
		for (let point in mSavedPoints)
		{
			if (point.mBefore == inst)
				point.mBefore = inst.mNext;
		}
	}

	/// Flags may hold only where the instruction was.
	void RecomputeFlags(Instruction inst)
	{
		RememberFlags(inst);
		inst.DropPoisonGeneratingFlags();
		RestoreProvenFlags(inst);
	}

	/// Moves an increment, and those it depends on, in front of another instruction unless it is there already.
	public bool HoistIncrement(Instruction increment, Instruction before, bool recomputeFlags)
	{
		let tree = mSE.mTree;
		if (tree.Dominates(increment, before))
		{
			if (recomputeFlags)
				RecomputeFlags(increment);
			return true;
		}
		// Uses of the increment have to stay behind it.
		if ((before is PHINode) || !tree.Dominates(before.mParent, increment.mParent) || !mSE.mLI.MovementPreservesLCSSA(increment, before))
			return false;
		let chain = scope List<Instruction>();
		for (var inst = increment; !tree.Dominates(inst, before);)
		{
			let source = GetIncrementedValue(inst, before, true);
			if (source == null)
				return false;
			chain.Add(inst);
			inst = source;
		}
		for (int i = chain.Count - 1; i >= 0; i--)
		{
			let inst = chain[i];
			FixupInsertPoints(inst);
			inst.MoveBefore(before);
			if (recomputeFlags)
				RecomputeFlags(inst);
		}
		return true;
	}

	/// Whether the wide increment does the same as the original one, only wider.
	public static bool CanReuseFlagsFromOriginalIncrement(PHINode original, PHINode wide, Instruction originalInc, Instruction wideInc) =>
		Match(originalInc, m_c_BinOp(m_Specific(original), m_Value())) && Match(wideInc, m_c_BinOp(m_Specific(wide), m_Value())) &&
		(originalInc.mOpcode == wideInc.mOpcode);

	/// Whether the phi node looks like one made for a recurrence.
	bool IsExpandedAddRec(PHINode phi, Instruction increment, Loop loop)
	{
		let before = loop.Preheader.Terminator;
		var inst = increment;
		while (true)
		{
			inst = GetIncrementedValue(inst, before, false);
			if (inst == null)
				return false;
			if (inst == phi)
				return true;
		}
	}

	/// Replaces the increment of phi by that of original. The two may change places.
	void ReplaceCongruentIncrement(ref PHINode phi, ref PHINode original, Loop loop, WeakValueList dead)
	{
		let latch = loop.Latch;
		if (latch == null)
			return;
		var kept = original.GetValueFor(latch) as Instruction;
		var replaced = phi.GetValueFor(latch) as Instruction;
		if ((kept == null) || (replaced == null))
			return;
		let isChained = mChainedPhis.Contains(phi);
		if ((original.mType == phi.mType) && !(isChained || IsExpandedAddRec(original, kept, loop)) && (isChained || IsExpandedAddRec(phi, replaced, loop)))
		{
			Swap!(original, phi);
			Swap!(kept, replaced);
		}

		// Phi nodes in a cycle with their increment can only be deleted once that has no other uses.
		if ((kept == replaced) || (mSE.GetTruncateOrNoop(mSE.GetSCEV(kept), replaced.mType) != mSE.GetSCEV(replaced)) ||
			!mSE.mLI.ReplacementPreservesLCSSA(replaced, kept))
			return;
		let common = (IsOverflowing(kept.mOpcode) && IsOverflowing(replaced.mOpcode)) ? kept.mFlags & replaced.mFlags & (.NUW | .NSW) : InstFlags.None;
		if (!HoistIncrement(kept, replaced, true))
			return;
		// The narrower one would have wrapped first.
		kept.mFlags |= common;

		Value value = kept;
		if (kept.mType != replaced.mType)
		{
			let builder = scope FoldingBuilder(replaced);
			if (kept is PHINode)
				builder.SetInsertPoint(kept.mParent.FirstInsertionPoint, true);
			else
				builder.SetInsertPoint(kept.mNext);
			builder.mLocation = replaced.DebugLoc;
			value = builder.CreateTruncOrBitCast(kept, replaced.mType, mName);
		}
		replaced.ReplaceAllUsesWith(value);
		dead.Add(replaced);
	}

	/// Replaces phi nodes in the header by others with the same value or the lower bits of it. Returns how many.
	public int ReplaceCongruentIVs(Loop loop, WeakValueList dead, TargetTransformInfo target)
	{
		let phis = scope List<PHINode>();
		for (let phi in loop.Header.Phis)
		{
			// Pointers and others, then integers from wide to narrow.
			int at = phis.Count;
			while ((target != null) && (at > 0) && phis[at - 1].mType.IsInteger && (!phi.mType.IsInteger || (phis[at - 1].mType.BitWidth < phi.mType.BitWidth)))
				at--;
			phis.Insert(at, phi);
		}
		let narrowest = phis.IsEmpty ? null : phis.Back.mType;
		int count = 0;
		let known = scope Dictionary<SCEV, PHINode>();
		for (var phi in phis)
		{
			var constant = InstructionSimplify.Simplify(phi, .(mLayout, mSE.mLibrary, mSE.mTree, mSE.mAssumptions));
			if ((constant == null) && mSE.IsSCEVable(phi.mType))
				constant = (mSE.GetSCEV(phi) as SCEVConstant)?.mValue;
			if (constant != null)
			{
				if (constant.mType != phi.mType)
					continue;
				mSE.ForgetValue(phi);
				phi.ReplaceAllUsesWith(constant);
				dead.Add(phi);
				count++;
				continue;
			}
			if (!mSE.IsSCEVable(phi.mType))
				continue;

			let expr = mSE.GetSCEV(phi);
			if (!known.TryGetValue(expr, var original))
			{
				known[expr] = phi;
				// Other phi nodes could keep the number of iterations from being known.
				if (phi.mType.IsInteger && (target != null) && narrowest.IsInteger && target.IsTruncateFree(phi.mType, narrowest) && (expr is SCEVAddRecExpr))
					known[mSE.GetTruncateExpr(expr, narrowest)] = phi;
				continue;
			}
			if (original.mType.IsPointer != phi.mType.IsPointer)
				continue;
			ReplaceCongruentIncrement(ref phi, ref original, loop, dead);
			known[expr] = original;
			count++;
			Value value = original;
			if (original.mType != phi.mType)
			{
				let builder = scope FoldingBuilder(loop.Header.FirstInsertionPoint);
				builder.SetInsertPoint(loop.Header.FirstInsertionPoint, true);
				builder.mLocation = phi.DebugLoc;
				value = builder.CreateTruncOrBitCast(original, phi.mType, mName);
			}
			phi.ReplaceAllUsesWith(value);
			dead.Add(phi);
		}
		return count;
	}
}
