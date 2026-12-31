// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for extensions and truncated loads in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// Check if all the uses of \p Val are equivalent (or free) zero or
	/// sign extensions.
	static bool HasSameExtUse(Value val, TargetLowering tli)
	{
		let firstUser = (Instruction)val.UserBack;
		let isSExt = IsSExtInst(firstUser);
		let extTy = firstUser.mType;
		for (let u in val.Users)
		{
			let ui = (Instruction)u;
			if ((isSExt && !IsSExtInst(ui)) || (!isSExt && !IsZExtInst(ui)))
				return false;
			let curTy = ui.mType;
			// Same input and output types: Same instruction after CSE.
			if (curTy == extTy)
				continue;
			// If IsSExt is true, we are in this situation:
			// a = Val
			// b = sext ty1 a to ty2
			// c = sext ty1 a to ty3
			// Assuming ty2 is shorter than ty3, this could be turned into:
			// a = Val
			// b = sext ty1 a to ty2
			// c = sext ty2 b to ty3
			// However, the last sext is not free.
			if (isSExt)
				return false;
			// This is a ZExt, maybe this is free to extend from one type to another.
			// In that case, we would not account for a different use.
			IRType narrowTy = null;
			IRType largeTy = null;
			if (extTy.ScalarType.BitWidth > curTy.ScalarType.BitWidth)
			{
				narrowTy = curTy;
				largeTy = extTy;
			}
			else
			{
				narrowTy = extTy;
				largeTy = curTy;
			}
			if (!tli.IsZExtFree(narrowTy, largeTy))
				return false;
		}
		// All uses are the same or can be derived from one another for free.
		return true;
	}

	/// Try to speculatively promote extensions in \p Exts and continue
	/// promoting through newly promoted operands recursively as far as doing so is
	/// profitable. Save extensions profitably moved up, in \p ProfitablyMovedExts.
	/// When some promotion happened, \p TPT contains the proper state to revert
	/// them.
	/// \return true if some promotion happened, false otherwise.
	bool TryToPromoteExts(TypePromotionTransaction tpt, List<Instruction> exts, List<Instruction> profitablyMovedExts, int createdInstsCost = 0)
	{
		var promoted = false;
		// Iterate over all the extensions to try to promote them.
		for (let i in exts)
		{
			// Early check if we directly have ext(load).
			if (IsLoadInst(i.GetOperand(0)))
			{
				profitablyMovedExts.Add(i);
				continue;
			}
			// Check whether or not we want to do any promotion.  The reason we have
			// this check inside the for loop is to catch the case where an extension
			// is directly fed by a load because in such case the extension can be moved
			// up without any promotion on its operands.
			if (!mTLI.EnableExtLdPromotion)
				return false;
			// Save the current state.
			let lastKnownGood = tpt.GetRestorationPoint();
			let newExts = scope List<Instruction>();
			int extCost = !mTLI.IsExtFree(i) ? 1 : 0;
			// Promote.
			let promotedVal = AddressingModeMatcher.Promote(i, mInsertedInsts, tpt, mPromotedInsts, let newCreatedInstsCost, newExts, null, mTLI);
			if (promotedVal == null)
			{
				// Save the current extension as we cannot move up through its operand.
				profitablyMovedExts.Add(i);
				continue;
			}
			// We would be able to merge only one extension in a load.
			// Therefore, if we have more than 1 new extension we heuristically
			// cut this search path, because it means we degrade the code quality.
			// With exactly 2, the transformation is neutral, because we will merge
			// one extension but leave one. However, we optimistically keep going,
			// because the new extension may be removed too. Also avoid replacing a
			// single free extension with multiple extensions, as this increases the
			// number of IR instructions while not providing any savings.
			int totalCreatedInstsCost = createdInstsCost + newCreatedInstsCost;
			// FIXME: It would be possible to propagate a negative value instead of
			// conservatively ceiling it to 0.
			totalCreatedInstsCost = Math.Max(0, totalCreatedInstsCost - extCost);
			if ((totalCreatedInstsCost > 1) || !AddressingModeMatcher.IsPromotedInstructionLegal(mTLI, mDL, promotedVal) || ((extCost == 0) && (newExts.Count > 1)))
			{
				// This promotion is not profitable, rollback to the previous state, and
				// save the current extension in ProfitablyMovedExts as the latest
				// speculative promotion turned out to be unprofitable.
				tpt.Rollback(lastKnownGood);
				profitablyMovedExts.Add(i);
				continue;
			}
			// Continue promoting NewExts as far as doing so is profitable.
			let newlyMovedExts = scope List<Instruction>();
			TryToPromoteExts(tpt, newExts, newlyMovedExts, totalCreatedInstsCost);
			var newPromoted = false;
			for (let extInst in newlyMovedExts)
			{
				let movedExt = extInst;
				let extOperand = movedExt.GetOperand(0);
				// If we have reached to a load, we need this extra profitability check
				// as it could potentially be merged into an ext(load).
				if (IsLoadInst(extOperand) && !((newCreatedInstsCost <= extCost) || (extOperand.HasOneUse || HasSameExtUse(extOperand, mTLI))))
					continue;
				profitablyMovedExts.Add(movedExt);
				newPromoted = true;
			}
			// If none of speculative promotions for NewExts is profitable, rollback
			// and save the current extension (I) as the last profitable extension.
			if (!newPromoted)
			{
				tpt.Rollback(lastKnownGood);
				profitablyMovedExts.Add(i);
				continue;
			}
			// The promotion is profitable.
			promoted = true;
		}
		return promoted;
	}

	/// Return true, if an ext(load) can be formed from an extension in
	/// \p MovedExts.
	bool CanFormExtLd(List<Instruction> movedExts, out MemoryInst li, out Instruction inst, bool hasPromoted)
	{
		li = null;
		inst = null;
		for (let movedExtInst in movedExts)
		{
			if (IsLoadInst(movedExtInst.GetOperand(0)))
			{
				li = (MemoryInst)movedExtInst.GetOperand(0);
				inst = movedExtInst;
				break;
			}
		}
		if (li == null)
			return false;
		// If they're already in the same block, there's nothing to do.
		// Make the cheap checks first if we did not promote.
		// If we promoted, we need to check if it is indeed profitable.
		if (!hasPromoted && (li.mParent == inst.mParent))
			return false;
		return mTLI.IsExtLoad(li, inst, mDL);
	}

	/// Move a zext or sext fed by a load into the same basic block as the load,
	/// unless conditions are unfavorable. This allows SelectionDAG to fold the
	/// extend into the load.
	/// E.g.,
	/// \code
	/// %ld = load i32* %addr
	/// %add = add nuw i32 %ld, 4
	/// %zext = zext i32 %add to i64
	/// \endcode
	/// =>
	/// \code
	/// %ld = load i32* %addr
	/// %zext = zext i32 %ld to i64
	/// %add = add nuw i64 %zext, 4
	/// \encode
	/// Note that the promotion in %add to i64 is done in tryToPromoteExts(), which
	/// allow us to match zext(load i32*) to i64.
	/// Also, try to promote the computations used to obtain a sign extended
	/// value used into memory accesses.
	/// E.g.,
	/// \code
	/// a = add nsw i32 b, 3
	/// d = sext i32 a to i64
	/// e = getelementptr ..., i64 d
	/// \endcode
	/// =>
	/// \code
	/// f = sext i32 b to i64
	/// a = add nsw i64 f, 3
	/// e = getelementptr ..., i64 a
	/// \endcode
	/// \p Inst[in/out] the extension may be modified during the process if some
	/// promotions apply.
	bool OptimizeExt(ref Instruction inst)
	{
		/// See if it is an interesting sext operations for the address type
		/// promotion before trying to promote it, e.g., the ones with the right
		/// type and used in memory accesses.
		let atpConsiderable = mTTI.ShouldConsiderAddressTypePromotion(inst, ?);
		let tpt = scope TypePromotionTransaction(mRemovedInsts);
		let lastKnownGood = tpt.GetRestorationPoint();
		let exts = scope List<Instruction>();
		let speculativelyMovedExts = scope List<Instruction>();
		exts.Add(inst);
		let hasPromoted = TryToPromoteExts(tpt, exts, speculativelyMovedExts);
		// Look for a load being extended.
		// Try to promote a chain of computation if it allows to form an extended
		// load.
		if (CanFormExtLd(speculativelyMovedExts, let li, let extFedByLoad, hasPromoted))
		{
			tpt.Commit();
			// Move the extend into the same block as the load.
			extFedByLoad.MoveAfter(li);
			inst = extFedByLoad;
			return true;
		}
		// Continue promoting SExts if known as considerable depending on targets.
		if (atpConsiderable)
			CodeGenError.Fatal("promotion of extended addresses");
		tpt.Rollback(lastKnownGood);
		return false;
	}

	bool OptimizeExtUses(Instruction i)
	{
		let defBB = i.mParent;
		// If the result of a {s|z}ext and its source are both live out, rewrite all
		// other uses of the source with result of extension.
		let src = i.GetOperand(0);
		if (src.HasOneUse)
			return false;
		// Only do this xform if truncating is free.
		if (!mTLI.IsTruncateFree(i.mType, src.mType))
			return false;
		// Only safe to perform the optimization if the source is also defined in
		// this block.
		if (!(src is Instruction) || (defBB != ((Instruction)src).mParent))
			return false;
		var defIsLiveOut = false;
		for (let u in i.Users)
		{
			let ui = (Instruction)u;
			// Figure out which BB this ext is used in.
			let userBB = ui.mParent;
			if (userBB == defBB)
				continue;
			defIsLiveOut = true;
			break;
		}
		if (!defIsLiveOut)
			return false;
		// Make sure none of the uses are PHI nodes.
		for (let u in src.Users)
		{
			let ui = (Instruction)u;
			let userBB = ui.mParent;
			if (userBB == defBB)
				continue;
			// Be conservative. We don't want this xform to end up introducing
			// reloads just before load / store instructions.
			if ((ui is PHINode) || IsLoadInst(ui) || IsStoreInst(ui))
				return false;
		}
		// InsertedTruncs - Only insert one trunc in each block once.
		let insertedTruncs = scope Dictionary<BasicBlock, Instruction>();
		var madeChange = false;
		let uses = scope List<Use*>();
		for (let use in src.Uses)
			uses.Add(use);
		for (let u in uses)
		{
			let user = (Instruction)u.mUser;
			// Figure out which BB this ext is used in.
			let userBB = user.mParent;
			if (userBB == defBB)
				continue;
			// Both src and def are live in this block. Rewrite the use.
			if (!insertedTruncs.TryGetValue(userBB, var insertedTrunc))
			{
				let insertPt = userBB.FirstInsertionPoint;
				insertedTrunc = new Instruction(.Trunc, src.mType, i);
				userBB.Insert(insertedTrunc, insertPt, true);
				insertedTruncs[userBB] = insertedTrunc;
				mInsertedInsts.Add(insertedTrunc);
			}
			// Replace a use of the {s|z}ext source with a use of the result.
			u.Set(insertedTrunc);
			madeChange = true;
			// Upstream's loop goes on with the uses of the new instruction, where there are no others. The next round
			// changes the next use.
			break;
		}
		return madeChange;
	}

	/// Find loads whose uses only use some of the loaded value's bits.  Add an "and"
	/// just after the load if the target can fold this into one extload instruction,
	/// with the hope of eliminating some of the other later "and" instructions using
	/// the loaded value.  "and"s that are made trivially redundant by the insertion
	/// of the new "and" are removed by this function, while others (e.g. those whose
	/// path from the load goes through a phi) are left for isel to potentially
	/// remove.
	/// For example:
	/// b0:
	///   x = load i32
	///   ...
	/// b1:
	///   y = and x, 0xff
	///   z = use y
	/// becomes:
	/// b0:
	///   x = load i32
	///   x' = and x, 0xff
	///   ...
	/// b1:
	///   z = use x'
	/// whereas:
	/// b0:
	///   x1 = load i32
	///   ...
	/// b1:
	///   x2 = load i32
	///   ...
	/// b2:
	///   x = phi x1, x2
	///   y = and x, 0xff
	/// becomes (after a call to optimizeLoadExt for each load):
	/// b0:
	///   x1 = load i32
	///   x1' = and x1, 0xff
	///   ...
	/// b1:
	///   x2 = load i32
	///   x2' = and x2, 0xff
	///   ...
	/// b2:
	///   x = phi x1', x2'
	///   y = and x, 0xff
	bool OptimizeLoadExt(MemoryInst load)
	{
		if (!load.IsSimpleAccess || !(load.mType.IsInteger || load.mType.IsPointer))
			return false;
		// Skip loads we've already transformed.
		if (load.HasOneUse && (mInsertedInsts.Contains((Instruction)load.UserBack)))
			return false;
		// Look at all uses of Load, looking through phis, to determine how many bits
		// of the loaded value are needed.
		let workList = scope List<Instruction>();
		let visited = scope HashSet<Instruction>();
		let andsToMaybeRemove = scope List<Instruction>();
		let dropFlags = scope List<Instruction>();
		for (let u in load.Users)
			workList.Add((Instruction)u);
		let loadResultVT = mTLI.GetValueType(mDL, load.mType);
		int bitWidth = loadResultVT.Bits;
		// If the BitWidth is 0, do not try to optimize the type
		if (bitWidth == 0)
			return false;
		var demandBits = APInt(bitWidth, 0);
		var widestAndBits = APInt(bitWidth, 0);
		while (!workList.IsEmpty)
		{
			let i = workList.PopBack();
			// Break use-def graph loops.
			if (!visited.Add(i))
				continue;
			// For a PHI node, push all of its users.
			if (let phi = i as PHINode)
			{
				for (let u in phi.Users)
					workList.Add((Instruction)u);
				continue;
			}
			switch (i.mOpcode)
			{
			case .And:
				let andC = i.GetOperand(1) as ConstantInt;
				if (andC == null)
					return false;
				let andBits = andC.mValue;
				demandBits |= andBits;
				// Keep track of the widest and mask we see.
				if (andBits.UGt(widestAndBits))
					widestAndBits = andBits;
				if ((andBits == widestAndBits) && (i.GetOperand(0) == load))
					andsToMaybeRemove.Add(i);
			case .Shl:
				let shlC = i.GetOperand(1) as ConstantInt;
				if (shlC == null)
					return false;
				let shiftAmt = shlC.mValue.LimitedValue((uint64)(bitWidth - 1));
				demandBits.SetLowBits((int)((uint64)bitWidth - shiftAmt));
				dropFlags.Add(i);
			case .Trunc:
				let truncVT = mTLI.GetValueType(mDL, i.mType);
				int truncBitWidth = truncVT.Bits;
				demandBits.SetLowBits(truncBitWidth);
				dropFlags.Add(i);
			default:
				return false;
			}
		}
		uint32 activeBits = (uint32)demandBits.ActiveBits;
		// Avoid hoisting (and (load x) 1) since it is unlikely to be folded by the
		// target even if isLoadExtLegal says an i1 EXTLOAD is valid.  For example,
		// for the AArch64 target isLoadExtLegal(ZEXTLOAD, i32, i1) returns true, but
		// (and (load x) 1) is not matched as a single instruction, rather as a LDR
		// followed by an AND.
		// TODO: Look into removing this restriction by fixing backends to either
		// return false for isLoadExtLegal for i1 or have them select this pattern to
		// a single instruction.
		// Also avoid hoisting if we didn't see any ands with the exact DemandBits
		// mask, since these are the only ands that will be removed by isel.
		if ((activeBits <= 1) || !demandBits.IsMask || (widestAndBits != demandBits))
			return false;
		let ctx = load.Context;
		let truncTy = ctx.GetInt((.)activeBits);
		let truncVT = mTLI.GetValueType(mDL, truncTy);
		// Reject cases that won't be matched as extloads.
		if (!loadResultVT.BitsGT(truncVT) || !truncVT.IsRound || !mTLI.IsLoadExtLegal(.ZExtLoad, loadResultVT, truncVT))
			return false;
		let builder = scope FoldingBuilder(load.mNext);
		let newAnd = (Instruction)builder.Binary(.And, load, ConstantInt.Get(load.mType, demandBits));
		// Mark this instruction as "inserted by CGP", so that other
		// optimizations don't touch it.
		mInsertedInsts.Add(newAnd);
		// Replace all uses of load with new and (except for the use of load in the
		// new and itself).
		ReplaceAllUses(load, newAnd);
		newAnd.SetOperand(0, load);
		// Remove any and instructions that are now redundant.
		for (let and in andsToMaybeRemove)
		{
			if (((ConstantInt)and.GetOperand(1)).mValue == demandBits)
			{
				ReplaceAllUses(and, newAnd);
				if (mCurInstIterator == and)
					mCurInstIterator = and.mNext;
				and.EraseFromParent();
			}
		}
		// NSW flags may not longer hold.
		for (let inst in dropFlags)
			inst.SetHasNoSignedWrap(false);
		return true;
	}
}
