// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (rewriting the uses for the solution)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

extension LSRInstance
{
	/// Helper for AdjustInsertPosition. Climb up the dominator tree far as we can go while still being dominated by the input
	/// positions. This helps canonicalize the insert position, which encourages sharing.
	Instruction HoistInsertPosition(Instruction lowest, List<Instruction> inputs)
	{
		var place = lowest;
		var tentative = lowest;
		while (true)
		{
			// Don't bother attempting to insert before a catchswitch, their basic block cannot have other non-PHI instructions.
			if (tentative.mOpcode == .CatchSwitch)
				return place;
			Instruction better = null;
			for (let input in inputs)
			{
				if ((input == tentative) || !mTree.Dominates(input, tentative))
					return place;
				// Attempt to find an insert position in the middle of the block, instead of at the end, so that it can be used for other
				// expansions.
				if ((tentative.mParent == input.mParent) && ((better == null) || !mTree.Dominates(input, better)))
					better = input.mNext;
			}
			place = better ?? tentative;

			let loop = mLI.GetLoop(place.mParent);
			let depth = (loop != null) ? loop.Depth : 0;
			var rung = mTree.GetNode(place.mParent);
			while (true)
			{
				rung = rung?.mIDom;
				if (rung == null)
					return place;
				// Don't climb into a loop though.
				let outer = mLI.GetLoop(rung.mBlock);
				let outerDepth = (outer != null) ? outer.Depth : 0;
				if ((outerDepth <= depth) && ((outerDepth != depth) || (outer == loop)))
					break;
			}
			tentative = rung.mBlock.Terminator;
		}
	}

	/// Determine an input position which will be dominated by the operands and which will dominate the result.
	Instruction AdjustInsertPosition(Instruction lowest, LSRFixup fixup, LSRUse use)
	{
		// Collect some instructions which must be dominated by the expanding replacement. These must be dominated by any operands that
		// will be required in the expansion.
		let inputs = scope List<Instruction>();
		if (let inst = fixup.mOperand as Instruction)
			inputs.Add(inst);
		if (use.mKind == .ICmpZero)
		{
			if (let inst = fixup.mUser.GetOperand(1) as Instruction)
				inputs.Add(inst);
		}
		if (fixup.mPostIncLoops.Contains(mLoop))
			inputs.Add(fixup.IsFullyOutside(mLoop) ? mLoop.Latch.Terminator : mIncrementPos);
		// The expansion must also be dominated by the increment positions of any loops it for which it is using post-inc mode.
		for (let loop in fixup.mPostIncLoops)
		{
			if (loop == mLoop)
				continue;
			// Be dominated by the loop exit.
			let exitings = loop.GetExitingBlocks(.. scope .());
			if (exitings.IsEmpty)
				continue;
			var block = exitings[0];
			for (int i = 1; i < exitings.Count; i++)
				block = mTree.FindNearestCommonDominator(block, exitings[i]);
			inputs.Add(block.Terminator);
		}

		// Then, climb up the immediate dominator tree as far as we can go while still being dominated by the input positions.
		var place = HoistInsertPosition(lowest, inputs);
		// Don't insert instructions before PHI nodes, and ignore landingpad instructions.
		while (place is PHINode)
			place = place.mNext;
		while (place.IsEHPad)
			place = place.mNext;
		// Set IP below instructions recently inserted by SCEVExpander. This keeps the IP consistent across expansions and allows the
		// previously inserted instructions to be reused by subsequent expansion.
		while ((place != lowest) && mExpander.IsInserted(place))
			place = place.mNext;
		return place;
	}

	static Constant GetConstant(IRType type, int64 value) => ConstantInt.Get(type.mContext, APInt(64, (uint64)value).SExtOrTrunc(type.BitWidth));

	/// Emit instructions for the leading candidate expression for this LSRUse (this is called "expanding").
	Value Expand(LSRUse use, LSRFixup fixup, Formula formula, Instruction lowest, WeakValueList dead)
	{
		if (use.mIsRigid)
			return fixup.mOperand;

		// Determine an input position which will be dominated by the operands and which will dominate the result.
		mExpander.SetInsertPoint(AdjustInsertPosition(lowest, fixup, use));
		// Inform the Rewriter if we have a post-increment use, so that it can perform an advantageous expansion.
		mExpander.SetPostInc(fixup.mPostIncLoops);

		// This is the type that the user actually needs.
		let opType = fixup.mOperand.mType;
		// This will be the type that we'll initially expand to: directly the ultimate type if none is known or it's the right size.
		var type = formula.Type;
		if ((type == null) || (mSE.GetEffectiveSCEVType(type) == mSE.GetEffectiveSCEVType(opType)))
			type = opType;
		// This is the type to do integer arithmetic in.
		let intType = mSE.GetEffectiveSCEVType(type);

		// Build up a list of operands to add together to form the full base.
		let parts = scope List<SCEV>();
		void Flush(IRType sumType)
		{
			if (parts.IsEmpty)
				return;
			let value = mExpander.ExpandCodeFor(mSE.GetAddExpr(parts), sumType);
			parts.Clear();
			parts.Add(mSE.GetUnknown(value));
		}

		// Expand the BaseRegs portion.
		for (let reg in formula.mBaseRegs)
		{
			// If we're expanding for a post-inc user, make the post-inc adjustment.
			let expr = mSE.DenormalizeForPostIncUse(reg, fixup.mPostIncLoops);
			parts.Add(mSE.GetUnknown(mExpander.ExpandCodeFor(expr, null)));
		}

		// Expand the ScaledReg portion.
		Value scaledOperand = null;
		if (formula.mScale != 0)
		{
			let expr = mSE.DenormalizeForPostIncUse(formula.mScaledReg, fixup.mPostIncLoops);
			if (use.mKind == .ICmpZero)
			{
				// Expand ScaleReg as if it was part of the base regs. An interesting way of "folding" with an icmp is to use a negated
				// scale, which we'll implement by inserting it into the other operand of the icmp.
				let value = mExpander.ExpandCodeFor(expr, null);
				if (formula.mScale == 1)
					parts.Add(mSE.GetUnknown(value));
				else
				{
					Runtime.Assert(formula.mScale == -1, "The only scale supported by ICmpZero uses is -1!");
					scaledOperand = value;
				}
			}
			else
			{
				// Otherwise just expand the scaled register and an explicit scale, which is expected to be matched as part of the
				// address.

				// Flush the operand list to suppress SCEVExpander hoisting address modes. Unless the addressing mode will not be folded.
				if ((use.mKind == .Address) && IsFolded(use, formula))
					Flush(null);
				var scaled = mSE.GetUnknown(mExpander.ExpandCodeFor(expr, null));
				if (formula.mScale != 1)
					scaled = mSE.GetMulExpr(scaled, mSE.GetConstant(scaled.mType, (uint64)formula.mScale));
				parts.Add(scaled);
			}
		}

		// Expand the GV portion.
		if (formula.mBaseGV != null)
		{
			// Flush the operand list to suppress SCEVExpander hoisting.
			Flush(intType);
			parts.Add(mSE.GetUnknown(formula.mBaseGV));
		}

		// Flush the operand list to suppress SCEVExpander hoisting of both folded and unfolded offsets. LSR assumes they both live
		// next to their uses.
		Flush(type);

		// Expand the immediate portion.
		Runtime.Assert(formula.mBaseOffset.IsCompatible(fixup.mOffset), "Expanding mismatched offsets");
		let offset = formula.mBaseOffset.AddUnsigned(fixup.mOffset);
		if (!offset.IsZero)
		{
			if (use.mKind != .ICmpZero)
			{
				// Just add the immediate values. These again are expected to be matched as part of the address.
				parts.Add(offset.GetUnknownSCEV(mSE, intType));
			}
			// The other interesting way of "folding" with an ICmpZero is to use a negated immediate.
			else if (scaledOperand == null)
				scaledOperand = GetConstant(intType, 0 &- offset.FixedValue);
			else
			{
				parts.Add(mSE.GetUnknown(scaledOperand));
				scaledOperand = GetConstant(intType, offset.FixedValue);
			}
		}
		// Expand the unfolded offset portion.
		if (!formula.mUnfoldedOffset.IsZero)
			parts.Add(formula.mUnfoldedOffset.GetUnknownSCEV(mSE, intType));

		// Emit instructions summing all the operands.
		let sum = parts.IsEmpty ? mSE.GetConstant(intType, 0) : mSE.GetAddExpr(parts);
		let result = mExpander.ExpandCodeFor(sum, type);
		// We're done expanding now, so reset the rewriter.
		mExpander.ClearPostInc();

		// An ICmpZero Formula represents an ICmp which we're handling as a comparison against zero. Now that we've expanded an
		// expression for that form, update the ICmp's other operand.
		if (use.mKind == .ICmpZero)
		{
			let compare = fixup.mUser;
			if (compare.GetOperand(1) is Instruction)
				dead.Add(compare.GetOperand(1));
			if (formula.mScale == -1)
				compare.SetOperand(1, CastTo(scaledOperand, opType, compare));
			else
			{
				// A scale of 1 means that the scale has been expanded as part of the base regs.
				var constant = GetConstant(mSE.GetEffectiveSCEVType(opType), 0 &- offset.FixedValue);
				if (constant.mType != opType)
					constant = ConstantFolding.ConstantFoldCastOperand(Instruction.GetCastOpcode(constant, false, opType, false), constant, opType, mSE.mLayout);
				compare.SetOperand(1, constant);
			}
		}
		return result;
	}

	/// If this is reuse-by-noop-cast, insert the noop cast.
	static Value CastTo(Value value, IRType type, Instruction before)
	{
		if (value.mType == type)
			return value;
		let cast = new Instruction(Instruction.GetCastOpcode(value, false, type, false), type, value);
		cast.InsertBefore(before);
		cast.SetName("tmp");
		return cast;
	}

	/// Puts a block on a critical edge to a phi node. Null if there is no need or no way to.
	BasicBlock SplitEdgeToPhi(PHINode phi, BasicBlock block)
	{
		let terminator = block.Terminator;
		if ((phi.NumIncoming == 1) || (terminator.NumSuccessors <= 1) || (terminator.mOpcode == .IndirectBr) || (terminator.mOpcode == .CatchSwitch))
			return null;
		// Don't do this for the canonical backedge for this loop, which complicates post-inc users.
		let parent = phi.mParent;
		let phiLoop = mLI.GetLoop(parent);
		if ((phiLoop != null) && (parent == phiLoop.Header))
			return null;
		BasicBlock split;
		if (parent.IsLandingPad)
			split = BasicBlockUtils.SplitLandingPadPredecessors(parent, scope BasicBlock[](block), "", "", mTree, mLI, false, null);
		else
		{
			var options = CriticalEdgeOptions(mTree, mLI, mUpdater);
			options.mMergeIdenticalEdges = true;
			split = CriticalEdges.Split(block, parent, options);
		}
		// If PN is outside of the loop and BB is in the loop, we want to move the block to be immediately before the PHI block, not
		// immediately after BB.
		if ((split != null) && mLoop.Contains(block) && !mLoop.Contains(phi.mParent))
			BasicBlockUtils.MoveBefore(split, phi.mParent);
		return split;
	}

	/// If LSR splits critical edge and phi node has other pending fixup operands, we need to update those pending fixups. Otherwise
	/// formulae will not be implemented completely and some instructions will not be eliminated.
	void UpdateFixupsAfterSplit(PHINode phi)
	{
		static bool HasIncoming(PHINode phi, Value value)
		{
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingValue(i) == value)
					return true;
			}
			return false;
		}
		for (let use in mUses)
		{
			for (let fixup in use.mFixups)
			{
				// If fixup is supposed to rewrite some operand in the phi that was just updated, it may be already moved to another phi
				// node. Such fixup requires update.
				if ((fixup.mUser != phi) || HasIncoming(phi, fixup.mOperand))
					continue;
				// If fixup operand not found in any of the incoming blocks that means we have already rewritten it - nothing to do.
				for (int i < phi.NumIncoming)
				{
					for (let moved in phi.GetIncomingBlock(i).Phis)
					{
						if (HasIncoming(moved, fixup.mOperand))
							fixup.mUser = moved;
					}
				}
			}
		}
	}

	/// Helper for Rewrite. PHI nodes are special because the use of their operands effectively happens in their predecessor blocks, so
	/// the expression may need to be expanded in multiple places.
	void RewriteForPhi(PHINode phi, LSRUse use, LSRFixup fixup, Formula formula, WeakValueList dead)
	{
		let inserted = scope Dictionary<BasicBlock, Value>();
		for (int i = 0; i < phi.NumIncoming; i++)
		{
			if (phi.GetIncomingValue(i) != fixup.mOperand)
				continue;
			var block = phi.GetIncomingBlock(i);
			// If this is a critical edge, split the edge so that we do not insert the code on all predecessor/successor paths.
			let split = SplitEdgeToPhi(phi, block);
			if (split != null)
			{
				// Splitting the edge can reduce the number of PHI entries we have.
				block = split;
				i = phi.GetBlockIndex(block);
			}
			if (inserted.TryGetValue(block, let known))
				phi.SetIncomingValue(i, known);
			else
			{
				let terminator = block.Terminator;
				let value = CastTo(Expand(use, fixup, formula, terminator, dead), fixup.mOperand.mType, terminator);
				// If the incoming block for this value is not in the loop, it means the current PHI is not in a loop exit, so we must
				// create a LCSSA PHI for the inserted value.
				let inst = value as Instruction;
				if ((inst != null) && mLoop.Contains(inst.mParent) && !mLoop.Contains(block))
					mInsertedNonLCSSA.Add(inst);
				phi.SetIncomingValue(i, value);
				inserted[block] = value;
			}
			if (split != null)
				UpdateFixupsAfterSplit(phi);
		}
	}

	/// Emit instructions for the leading candidate expression for this LSRUse (this is called "expanding"), and update the UserInst
	/// to reference the newly expanded value.
	void Rewrite(LSRUse use, LSRFixup fixup, Formula formula, WeakValueList dead)
	{
		// First, find an insertion point that dominates UserInst. For PHI nodes, find the nearest block which dominates all the
		// relevant uses.
		if (let phi = fixup.mUser as PHINode)
			RewriteForPhi(phi, use, fixup, formula, dead);
		else
		{
			let user = fixup.mUser;
			let value = CastTo(Expand(use, fixup, formula, user, dead), fixup.mOperand.mType, user);
			// Update the user. ICmpZero is handled specially here (for now) because Expand may have updated one of the operands of the
			// icmp already, and its new value may happen to be equal to LF.OperandValToReplace, in which case doing ReplaceUsesOfWith
			// leads to replacing both operands with the same value.
			if (use.mKind == .ICmpZero)
				user.SetOperand(0, value);
			else
				user.ReplaceUsesOfWith(fixup.mOperand, value);
		}
		if (fixup.mOperand is Instruction)
			dead.Add(fixup.mOperand);
	}

	/// Determine where to insert the transformed IV increment instruction for this fixup. By default this is the default insert
	/// position, but if this is a postincrement opportunity then we try to insert it in the same block as the fixup user
	/// instruction, as this is needed for a postincrement instruction to be generated.
	Instruction GetIncrementPos(LSRFixup fixup, LSRUse use)
	{
		// Only address uses can be postincremented
		if (use.mKind != .Address)
			return mIncrementPos;
		// Don't try to postincrement if it's not legal
		let user = fixup.mUser;
		if (!((user.mOpcode == .Load) && mTTI.IsIndexedLoadLegal(user.mType)) && !((user.mOpcode == .Store) && mTTI.IsIndexedStoreLegal(user.mType)))
			return mIncrementPos;
		// It's only legal to hoist to the user block if it dominates the default insert position.
		return mTree.Dominates(user, mIncrementPos.mParent) ? user.mParent.Terminator : mIncrementPos;
	}

	/// Rewrite all the fixup locations with new values, following the chosen solution.
	void ImplementSolution(List<Formula> solution)
	{
		// Keep track of instructions we may have made dead, so that we can remove them after we are done working.
		let dead = scope WeakValueList();

		// Mark phi nodes that terminate chains so the expander tries to reuse them.
		for (let chain in mChains)
		{
			if (let phi = chain.Tail as PHINode)
				mExpander.SetChainedPhi(phi);
		}

		// Expand the new value definitions and update the users.
		for (int i < mUses.Count)
		{
			for (let fixup in mUses[i].mFixups)
			{
				mExpander.SetIncrementPosition(mLoop, GetIncrementPos(fixup, mUses[i]));
				Rewrite(mUses[i], fixup, solution[i], dead);
				mChanged = true;
			}
		}
		if (!mInsertedNonLCSSA.IsEmpty)
		{
			let lcssa = scope LCSSA(mTree, mLI);
			lcssa.mEvolution = mSE;
			lcssa.FormFor(mInsertedNonLCSSA.mItems);
		}

		for (let chain in mChains)
		{
			GenerateIVChain(chain, dead);
			mChanged = true;
		}

		for (let phi in mExpander.InsertedIVs)
			mInsertedIVs.Add(new .(phi));
		// Clean up after ourselves. This must be done before deleting any instructions.
		mExpander.Clear();
		while (!dead.IsEmpty)
			mChanged |= Local.RecursivelyDeleteTriviallyDeadInstructions(dead.PopBack(), mLibrary, mAboutToDelete);

		// In our cost analysis above, we assume that each addrec consumes exactly one register, and arrange to have increments inserted
		// just before the latch to maximimize the chance this is true. However, if we reused existing IVs, we now need to move the
		// increments to match our expectations. Otherwise, our cost modeling results in us having a chosen a non-optimal result for the
		// actual schedule. (And yes, this scheduling decision does impact later codegen.)
		for (let phi in mLoop.Header.Phis)
		{
			Instruction increment = null;
			Value start = null, step = null;
			if (!ValueTracking.MatchSimpleRecurrence(phi, ref increment, ref start, ref step))
				continue;
			// sub is non-commutative - match handling elsewhere in LSR
			if ((increment.mOpcode != .Add) && ((increment.mOpcode != .Sub) || (increment.GetOperand(0) != phi)))
				continue;
			// If not a constant step, might increase register pressure. Only bother moving across blocks. Isel can handle block local
			// case.
			if (!(step is Constant) || (increment.mParent == mIncrementPos.mParent))
				continue;
			// Can we legally schedule inc at the desired point?
			bool canMove = true;
			for (let use in increment.Uses)
				canMove &= mTree.Dominates(mIncrementPos, use);
			if (!canMove)
				continue;
			increment.MoveBefore(mIncrementPos);
			mChanged = true;
		}
	}
}
