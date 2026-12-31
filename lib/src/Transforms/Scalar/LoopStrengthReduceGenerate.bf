// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (fixups, and the generation of formulae)
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

extension LSRInstance
{
	/// Test whether this fixup will be executed each time the corresponding IV increment instruction is executed.
	///
	/// If the fixup block dominates the IV increment block then there is no path through the loop to the increment that doesn't pass
	/// through the fixup.
	bool IsExecutedEachIncrement(LSRFixup fixup) => mTree.Dominates(fixup.mUser.mParent, mIncrementPos.mParent);

	/// Adds a fixup to a use. The offset is among those that the use knows already.
	LSRFixup AddFixup(LSRUse use, Instruction user, Value operand, List<Loop> postIncLoops, Immediate offset)
	{
		let fixup = new LSRFixup();
		use.mFixups.Add(fixup);
		fixup.mUser = user;
		fixup.mOperand = operand;
		if (postIncLoops != null)
			fixup.mPostIncLoops.AddRange(postIncLoops);
		fixup.mOffset = offset;
		use.mAllOutsideLoop &= fixup.IsFullyOutside(mLoop);
		use.mAllUnconditional &= IsExecutedEachIncrement(fixup);
		return fixup;
	}

	void WidenFixupType(LSRUse use, IRType type)
	{
		if ((use.mWidestFixupType == null) || (mSE.GetTypeSizeInBits(use.mWidestFixupType) < mSE.GetTypeSizeInBits(type)))
			use.mWidestFixupType = type;
	}

	void CollectFixupsAndInitialFormulae()
	{
		// Targets that would not need the comparison of the loop, because of hardware loops, are not asked.

		// For calculating baseline cost
		let regs = scope HashSet<SCEV>();
		let visited = scope HashSet<SCEV>();
		let ratedUses = scope HashSet<int>();

		for (let stride in mIU.mUses)
		{
			let user = stride.User;
			let operand = stride.Operand;
			// Skip IV users that are part of profitable IV Chains.
			if (!mChainedOperands.IsEmpty && mChainedOperands.Contains(ChainedOperand.Find(user, operand)))
				continue;

			LSRUseKind kind = .Basic;
			var accessTy = MemAccessTy(null);
			if (IsAddressUse(user, operand))
			{
				kind = .Address;
				accessTy = GetAccessType(user, operand);
			}

			var s = mIU.GetExpr(stride);
			if (s == null)
				continue;
			// Equality (== and !=) ICmps are special. We can rewrite (i == N) as (N - i == 0), and this allows (N - i) to be the
			// expression that we work with rather than just N or i, so we can consider the register requirements for both N and i at
			// the same time. Limiting this code to equality icmps is not a problem because all interesting loops use equality icmps,
			// thanks to IndVarSimplify.
			let compare = (user.mOpcode == .ICmp) ? (CmpInst)user : null;
			if ((compare != null) && ((compare.mPredicate == .IEQ) || (compare.mPredicate == .INE)))
			{
				// Swap the operands if needed to put the OperandValToReplace on the left, for consistency.
				var other = compare.GetOperand(1);
				if (other == operand)
				{
					compare.SetOperand(1, compare.GetOperand(0));
					compare.SetOperand(0, other);
					other = compare.GetOperand(1);
					mChanged = true;
				}

				// x == y  -->  x - y == 0
				var bound = mSE.GetSCEV(other);
				bool isZeroCompare = false;
				if (mSE.IsLoopInvariant(bound, mLoop) && mExpander.IsSafeToExpand(bound) &&
					(!other.mType.IsPointer || (mSE.GetPointerBase(bound) == mSE.GetPointerBase(s))))
					isZeroCompare = true;
				else if (mLoop.IsInvariant(other) && (!(other is Instruction) || mTree.Dominates((Instruction)other, mLoop.Header)) && !other.mType.IsPointer)
				{
					// If we can't generally expand the expression (e.g. it contains a divide), but it is already at a loop invariant point
					// before the loop, wrap it in an unknown (to prevent the expander from trying to re-expand in a potentially unsafe way.)
					// The restriction to integer types is required because the unknown hides the base, and SCEV can't compute the
					// difference of two unknown pointers.
					bound = mSE.GetUnknown(other);
					isZeroCompare = true;
				}
				if (isZeroCompare)
				{
					// S is normalized, so normalize N before folding it into S to keep the result normalized.
					bound = mSE.NormalizeForPostIncUse(bound, stride.mPostIncLoops);
					if (bound == null)
						continue;
					kind = .ICmpZero;
					s = mSE.GetMinusSCEV(bound, s);
				}

				// -1 and the negations of all interesting strides (except the negation of -1) are now also interesting.
				let count = mFactors.Count;
				for (int i < count)
				{
					if (mFactors[i] != -1)
						mFactors.Add(0 &- mFactors[i]);
				}
				mFactors.Add(-1);
			}

			// Get or create an LSRUse, and record the fixup.
			let index = GetUse(ref s, kind, accessTy, let offset);
			let use = mUses[index];
			let fixup = AddFixup(use, user, operand, stride.mPostIncLoops, offset);

			// Create SCEV as Formula for calculating baseline cost
			if (!ratedUses.Contains(index) && !fixup.IsFullyOutside(mLoop))
			{
				let formula = scope Formula();
				formula.InitialMatch(s, mLoop, mSE);
				RateFormula(ref mBaselineCost, formula, regs, visited, use);
				ratedUses.Add(index);
			}
			WidenFixupType(use, operand.mType);

			// If this is the first use of this LSRUse, give it a formula.
			if (use.mFormulae.IsEmpty)
			{
				InsertInitialFormula(s, use, index);
				CountRegisters(use.mFormulae.Back, index);
			}
		}
	}

	/// Insert a formula for the given expression into the given use, separating out loop-variant portions from loop-invariant and
	/// loop-computable portions.
	void InsertInitialFormula(SCEV s, LSRUse use, int index)
	{
		// Mark uses whose expressions cannot be expanded.
		if (!mExpander.IsSafeToExpand(s))
			use.mIsRigid = true;
		let formula = scope Formula();
		formula.InitialMatch(s, mLoop, mSE);
		let isInserted = InsertFormula(use, index, formula);
		Runtime.Assert(isInserted, "Initial formula already exists!");
	}

	/// Note which registers are used by the given formula, updating RegUses.
	void CountRegisters(Formula formula, int index)
	{
		if (formula.mScaledReg != null)
			mRegUses.Count(formula.mScaledReg, index);
		for (let reg in formula.mBaseRegs)
			mRegUses.Count(reg, index);
	}

	/// If the given formula has not yet been inserted, add it to the list, and return true. Return false otherwise.
	bool InsertFormula(LSRUse use, int index, Formula formula)
	{
		// Do not insert formula that we will not be able to expand.
		Debug.Assert(IsLegalUse(use, formula), "Formula is illegal");
		if (!use.InsertFormula(formula, mLoop))
			return false;
		CountRegisters(formula, index);
		return true;
	}

	/// The first use of a value, tracked in a register, that would keep it alive besides the loop.
	Use* FindOutsideUse(Value value, SCEV expr, List<SCEV> work)
	{
		let header = mLoop.Header;
		for (let use in value.Uses)
		{
			// Ignore non-instructions, and instructions in other functions (as can happen with Constants). Don't bother if the
			// instruction is an EHPad.
			let user = use.mUser as Instruction;
			if ((user == null) || user.IsEHPad || (user.mParent.mFunc != header.mFunc))
				continue;
			// Ignore instructions not dominated by the loop, and those in a BB which ends in an EHPad.
			let useBlock = DominatorTree.GetUseBlock(use);
			if (!mTree.Dominates(header, useBlock) || useBlock.Terminator.IsEHPad)
				continue;
			// Ignore cases in which the currently-examined value could come from a basic block terminated with an EHPad. This checks
			// all incoming blocks of the phi node since it is possible that the same incoming value comes from multiple basic blocks,
			// only some of which may end in an EHPad. If any of them do, a subsequent rewrite attempt by this pass would try to insert
			// instructions into an EHPad.
			if (let phi = user as PHINode)
			{
				bool isIncompatible = false;
				for (int i < phi.NumIncoming)
					isIncompatible |= (phi.GetIncomingValue(i) == value) && phi.GetIncomingBlock(i).Terminator.IsEHPad;
				if (isIncompatible)
					continue;
			}
			// Don't bother rewriting PHIs in catchswitch blocks.
			if (user.mParent.Terminator.mOpcode == .CatchSwitch)
				continue;
			// Ignore uses which are part of other SCEV expressions, to avoid analyzing them multiple times.
			if (mSE.IsSCEVable(user.mType))
			{
				let userExpr = mSE.GetSCEV(user);
				if (!(userExpr is SCEVUnknown))
					continue;
				// If the user is a no-op, look through to its uses.
				if (userExpr == expr)
				{
					work.Add(mSE.GetUnknown(user));
					continue;
				}
			}
			// Ignore icmp instructions which are already being analyzed.
			if (user.mOpcode == .ICmp)
			{
				let other = user.GetOperand((use.OperandIndex == 0) ? 1 : 0);
				if (mSE.HasComputableLoopEvolution(mSE.GetSCEV(other), mLoop))
					continue;
			}
			// Do not consider uses inside lifetime intrinsics. These are not actually materialized.
			if (user.IsLifetimeStartOrEnd)
				continue;
			return use;
		}
		return null;
	}

	/// Check for other uses of loop-invariant values which we're tracking. These other uses will pin these values in registers,
	/// making them less profitable for elimination.
	void CollectLoopInvariantFixupsAndFormulae()
	{
		// Don't collect outside uses if we are favoring postinc - the instructions in the loop are more important than the ones
		// outside of it.
		if (mAMK == .PostIndexed)
			return;
		let work = scope List<SCEV>()..AddRange(mRegUses.mSequence);
		let visited = scope HashSet<SCEV>();
		while (!work.IsEmpty)
		{
			let s = work.PopBack();
			// Don't process the same SCEV twice
			if (!visited.Add(s))
				continue;
			let unknown = s as SCEVUnknown;
			if (unknown == null)
			{
				if (s.mKind != .PtrToInt)
					work.AddRange(s.mOperands);
				continue;
			}
			let value = unknown.mValue;
			// Look for instructions defined outside the loop. Constants can be re-materialized.
			if ((value is Constant) || ((value is Instruction) && mLoop.Contains(((Instruction)value).mParent)))
				continue;
			let outside = FindOutsideUse(value, s, work);
			if (outside == null)
				continue;
			var expr = s;
			let index = GetUse(ref expr, .Basic, .(null), let offset);
			let use = mUses[index];
			AddFixup(use, (Instruction)outside.mUser, value, null, offset);
			WidenFixupType(use, value.mType);

			// Insert a simple single-register formula for the given expression into the given use.
			let formula = scope Formula();
			formula.mBaseRegs.Add(s);
			formula.mHasBaseReg = true;
			let isInserted = InsertFormula(use, index, formula);
			Runtime.Assert(isInserted, "Supplemental formula already exists!");
			CountRegisters(use.mFormulae.Back, mUses.Count - 1);
		}
	}

	// Generation

	/// Split S into subexpressions which can be pulled out into separate registers. If C is non-null, multiply each subexpression
	/// by C.
	///
	/// Return remainder expression after factoring the subexpressions captured by Ops. If Ops is complete, return NULL.
	SCEV CollectSubexprs(SCEV s, SCEVConstant factor, List<SCEV> parts, int depth = 0)
	{
		// Arbitrarily cap recursion to protect compile time.
		if (depth >= 3)
			return s;
		SCEV Scaled(SCEV part) => (factor != null) ? mSE.GetMulExpr(factor, part) : part;
		if (s is SCEVAddExpr)
		{
			// Break out add operands.
			for (let operand in s.mOperands)
			{
				let remainder = CollectSubexprs(operand, factor, parts, depth + 1);
				if (remainder != null)
					parts.Add(Scaled(remainder));
			}
			return null;
		}
		let recurrence = s as SCEVAddRecExpr;
		if ((recurrence != null) && recurrence.IsAffine)
		{
			let start = recurrence.mOperands[0];
			// Split a non-zero base out of an addrec.
			if (start.IsZero)
				return s;
			var remainder = CollectSubexprs(start, factor, parts, depth + 1);
			// Split the non-zero AddRec unless it is part of a nested recurrence that does not pertain to this loop.
			if ((remainder != null) && ((recurrence.mLoop == mLoop) || !(remainder is SCEVAddRecExpr)))
			{
				parts.Add(Scaled(remainder));
				remainder = null;
			}
			if (remainder != start)
			{
				if (remainder == null)
					remainder = mSE.GetConstant(s.mType, 0);
				return mSE.GetAddRecExpr(remainder, recurrence.mOperands[1], recurrence.mLoop, .AnyWrap);
			}
		}
		else if ((s is SCEVMulExpr) && (s.mOperands.Length == 2) && (s.mOperands[0] is SCEVConstant))
		{
			// Break (C * (a + b + c)) into C*a + C*b + C*c.
			let product = (factor != null) ? (SCEVConstant)mSE.GetMulExpr(factor, s.mOperands[0]) : (SCEVConstant)s.mOperands[0];
			let remainder = CollectSubexprs(s.mOperands[1], product, parts, depth + 1);
			if (remainder != null)
				parts.Add(mSE.GetMulExpr(product, remainder));
			return null;
		}
		return s;
	}

	/// Return true if the SCEV represents a value that may end up as a post-increment operation.
	bool MayUsePostIncMode(LSRUse use, SCEV s)
	{
		if ((use.mKind != .Address) || !use.mAccessTy.mType.IsIntOrIntVector)
			return false;
		let recurrence = s as SCEVAddRecExpr;
		if ((recurrence == null) || !recurrence.IsAffine || !(recurrence.mOperands[1] is SCEVConstant))
			return false;
		// Check if a post-indexed load/store can be used.
		let start = recurrence.mOperands[0];
		return (mTTI.IsIndexedLoadLegal(s.mType) || mTTI.IsIndexedStoreLegal(s.mType)) && !(start is SCEVConstant) && mSE.IsLoopInvariant(start, mLoop);
	}

	/// Whether the constant can go into the unfolded offset, which it is then added to.
	bool TryAddToUnfoldedOffset(Formula formula, SCEV s)
	{
		let constant = s as SCEVConstant;
		if ((constant == null) || (mSE.GetTypeSizeInBits(s.mType) > 64))
			return false;
		let sum = formula.mUnfoldedOffset.mValue &+ (int64)constant.mValue.mValue.ZExtValue;
		if (!mTTI.IsLegalAddImmediate(sum))
			return false;
		formula.mUnfoldedOffset = .(sum);
		return true;
	}

	/// Splits a base register, or the scaled one for index -1.
	void GenerateReassociations(LSRUse use, int useIndex, Formula original, int depth, int index)
	{
		let isScaled = index == -1;
		let reg = isScaled ? original.mScaledReg : original.mBaseRegs[index];
		// Don't generate reassociations for the base register of a value that may generate a post-increment operator. The reason is
		// that the reassociations cause extra base+register formula to be created, and possibly chosen, but the post-increment is
		// more efficient.
		if ((mAMK == .PostIndexed) && MayUsePostIncMode(use, reg))
			return;
		let parts = scope List<SCEV>();
		let remainder = CollectSubexprs(reg, null, parts);
		if (remainder != null)
			parts.Add(remainder);
		if (parts.Count == 1)
			return;

		let inner = scope List<SCEV>();
		for (int i < parts.Count)
		{
			let part = parts[i];
			// Loop-variant "unknown" values are uninteresting; we won't be able to do anything meaningful with them.
			if ((part is SCEVUnknown) && !mSE.IsLoopInvariant(part, mLoop))
				continue;
			// Don't pull a constant into a register if the constant could be folded into an immediate field.
			let hasBase = original.NumRegs > 1;
			if (IsAlwaysFoldable(use.mMinOffset, use.mMaxOffset, use.mKind, use.mAccessTy, part, hasBase))
				continue;
			// Collect all operands except *J.
			inner.Clear();
			for (int j < parts.Count)
			{
				if (j != i)
					inner.Add(parts[j]);
			}
			// Don't leave just a constant behind in a register if the constant could be folded into an immediate field.
			if ((inner.Count == 1) && IsAlwaysFoldable(use.mMinOffset, use.mMaxOffset, use.mKind, use.mAccessTy, inner[0], hasBase))
				continue;
			let sum = mSE.GetAddExpr(inner);
			if (sum.IsZero || original.mUnfoldedOffset.mIsScalable)
				continue;

			// Add the remaining pieces of the add back into the new formula.
			let formula = scope Formula(original);
			if (TryAddToUnfoldedOffset(formula, sum))
			{
				if (isScaled)
				{
					formula.mScaledReg = null;
					formula.mScale = 0;
				}
				else
					formula.mBaseRegs.RemoveAt(index);
			}
			else if (isScaled)
				formula.mScaledReg = sum;
			else
				formula.mBaseRegs[index] = sum;
			// Add J as its own register, or an unfolded immediate.
			if (!TryAddToUnfoldedOffset(formula, part))
				formula.mBaseRegs.Add(part);
			// We may have changed the number of register in base regs, adjust the formula accordingly.
			formula.Canonicalize(mLoop);

			// If that formula hadn't been seen before, recurse to find more like it. Add check on Log16(AddOps.size()) - same as
			// Log2_32(AddOps.size()) >> 2) because just Depth is not enough to bound compile time. This means that every time
			// AddOps.size() is greater 16^x we will add x to Depth.
			if (InsertFormula(use, useIndex, formula))
			{
				int log = 0;
				while ((parts.Count >> (log + 1)) != 0)
					log++;
				GenerateReassociations(use, useIndex, use.mFormulae.Back, depth + 1 + (log >> 2));
			}
		}
	}

	/// Split out subexpressions from adds and the bases of addrecs.
	void GenerateReassociations(LSRUse use, int useIndex, Formula original, int depth = 0)
	{
		// Arbitrarily cap recursion to protect compile time.
		if (depth >= 3)
			return;
		for (int i < original.mBaseRegs.Count)
			GenerateReassociations(use, useIndex, original, depth, i);
		if (original.mScale == 1)
			GenerateReassociations(use, useIndex, original, depth, -1);
	}

	/// Generate a formula consisting of all of the loop-dominating registers added into a single register.
	void GenerateCombinations(LSRUse use, int useIndex, Formula original)
	{
		// This method is only interesting on a plurality of registers.
		if (original.mBaseRegs.Count + ((original.mScale == 1) ? 1 : 0) + (original.mUnfoldedOffset.IsZero ? 0 : 1) <= 1)
			return;
		// Flatten the representation, i.e., reg1 + 1*reg2 => reg1 + reg2, before processing the formula.
		let rest = scope Formula(original);
		rest.Unscale();
		let regs = scope List<SCEV>();
		let combined = scope List<SCEV>();
		IRType type = null;
		for (let reg in rest.mBaseRegs)
		{
			if (mSE.ProperlyDominates(reg, mLoop.Header) && !mSE.HasComputableLoopEvolution(reg, mLoop))
			{
				if (type == null)
					type = mSE.GetEffectiveSCEVType(reg.mType);
				combined.Add(reg);
			}
			else
				regs.Add(reg);
		}
		// If no register is relevant, we're done.
		if (combined.IsEmpty)
			return;
		rest.mBaseRegs.Clear();
		rest.mBaseRegs.AddRange(regs);

		// Generates the required variants of the combined registers.
		void Generate(SCEV sum)
		{
			// If Sum is zero, it probably means ScalarEvolution missed an opportunity to fold something. For now, just ignore such cases
			// rather than proceed with zero in a register.
			if (sum.IsZero)
				return;
			let formula = scope Formula(rest);
			formula.mBaseRegs.Add(sum);
			formula.Canonicalize(mLoop);
			InsertFormula(use, useIndex, formula);
		}
		// If we collected at least two registers, generate a formula combining them.
		if (combined.Count > 1)
			Generate(mSE.GetAddExpr(scope List<SCEV>()..AddRange(combined)));
		// If we have an unfolded offset, generate a formula combining it with the registers collected.
		if (!rest.mUnfoldedOffset.IsZero && !rest.mUnfoldedOffset.mIsScalable)
		{
			combined.Add(mSE.GetConstant(type, (uint64)rest.mUnfoldedOffset.mValue, true));
			rest.mUnfoldedOffset = .Zero;
			Generate(mSE.GetAddExpr(combined));
		}
	}

	/// Replaces a base register, or the scaled one for index -1.
	static void SetReg(Formula formula, int index, SCEV reg)
	{
		if (index == -1)
			formula.mScaledReg = reg;
		else
			formula.mBaseRegs[index] = reg;
	}

	/// Generate reuse formulae using symbolic offsets.
	void GenerateSymbolicOffsets(LSRUse use, int useIndex, Formula original)
	{
		// We can't add a symbolic offset if the address already contains one.
		if (original.mBaseGV != null)
			return;
		void Generate(int index)
		{
			var reg = (index == -1) ? original.mScaledReg : original.mBaseRegs[index];
			let global = LSRExpressions.ExtractSymbol(ref reg, mSE);
			if (reg.IsZero || (global == null))
				return;
			let formula = scope Formula(original);
			formula.mBaseGV = global;
			if (!IsLegalUse(use, formula))
				return;
			SetReg(formula, index, reg);
			InsertFormula(use, useIndex, formula);
		}
		for (int i < original.mBaseRegs.Count)
			Generate(i);
		if (original.mScale == 1)
			Generate(-1);
	}

	/// Moves constants between a register, the scaled one for index -1, and the offset.
	void GenerateConstantOffsets(LSRUse use, int useIndex, Formula original, List<Immediate> offsets, int index)
	{
		var reg = (index == -1) ? original.mScaledReg : original.mBaseRegs[index];
		void Generate(Immediate offset)
		{
			if (!original.mBaseOffset.IsCompatible(offset))
				return;
			let formula = scope Formula(original);
			formula.mBaseOffset = original.mBaseOffset.SubUnsigned(offset);
			if (!IsLegalUse(use, formula))
				return;
			// Add the offset to the base register.
			let sum = mSE.GetAddExpr(offset.GetSCEV(mSE, reg.mType), reg);
			// If it cancelled out, drop the base register, otherwise update it.
			if (sum.IsZero)
			{
				if (index == -1)
				{
					formula.mScale = 0;
					formula.mScaledReg = null;
				}
				else
					formula.DeleteBaseReg(index);
				formula.Canonicalize(mLoop);
			}
			else
				SetReg(formula, index, sum);
			InsertFormula(use, useIndex, formula);
		}

		// With constant offsets and constant steps, we can generate pre-inc accesses by having the offset equal the step. So, for
		// access #0 with a step of 8, we generate a G - 8 base which would require the first access to be ((G - 8) + 8),+,8. The
		// pre-indexed access then updates the pointer for itself and hopefully becomes the base for other accesses. This means means
		// that a single pre-indexed access can be generated to become the new base pointer for each iteration of the loop, resulting
		// in no extra add/sub instructions for pointer updating.
		if (mAMK.HasFlag(.PreIndexed) && (use.mKind == .Address))
		{
			let recurrence = reg as SCEVAddRecExpr;
			if ((recurrence != null) && recurrence.IsAffine && (let step = recurrence.mOperands[1] as SCEVConstant))
			{
				let value = step.mValue.mValue.IsNegative ? step.mValue.mValue.SExtValue : (int64)step.mValue.mValue.ZExtValue;
				for (let offset in offsets)
				{
					if (!offset.mIsScalable)
						Generate(.(offset.mValue &- value));
				}
			}
		}
		for (let offset in offsets)
			Generate(offset);

		let immediate = ExtractImmediate(ref reg);
		if (reg.IsZero || immediate.IsZero || !original.mBaseOffset.IsCompatible(immediate))
			return;
		let formula = scope Formula(original);
		formula.mBaseOffset = formula.mBaseOffset.AddUnsigned(immediate);
		if (!IsLegalUse(use, formula))
			return;
		SetReg(formula, index, reg);
		// We may generate non canonical Formula if G is a recurrent expr reg related with current loop while F.ScaledReg is not.
		if (index != -1)
			formula.Canonicalize(mLoop);
		InsertFormula(use, useIndex, formula);
	}

	/// Generate reuse formulae using constant offsets.
	void GenerateConstantOffsets(LSRUse use, int useIndex, Formula original)
	{
		// For now, just add the min and max offset, because it usually isn't worthwhile looking at everything inbetween.
		let offsets = scope List<Immediate>();
		offsets.Add(use.mMinOffset);
		if (use.mMaxOffset != use.mMinOffset)
			offsets.Add(use.mMaxOffset);
		for (int i < original.mBaseRegs.Count)
			GenerateConstantOffsets(use, useIndex, original, offsets, i);
		if (original.mScale == 1)
			GenerateConstantOffsets(use, useIndex, original, offsets, -1);
	}

	/// Whether an integer type has room for the signed value. (ConstantInt::isValueValidForType)
	static bool FitsType(IRType type, int64 value)
	{
		let bits = type.BitWidth;
		if (bits == 1)
			return (value == 0) || (value == 1) || (value == -1);
		return (bits >= 64) || ((value >= -((int64)1 << (bits - 1))) && (value < ((int64)1 << (bits - 1))));
	}

	/// Multiplies the offset, unless that would overflow or not fit into the type.
	static bool TryScale(ref Immediate offset, int64 factor, IRType type)
	{
		if ((offset.mValue == int64.MinValue) && (factor == -1))
			return false;
		let scaled = offset.MulUnsigned(factor);
		if ((scaled.mValue / factor != offset.mValue) || (!type.IsPointer && !FitsType(type, scaled.mValue)))
			return false;
		offset = scaled;
		return true;
	}

	/// For ICmpZero, check to see if we can scale up the comparison. For example, x == y -> x*c == y*c.
	void GenerateICmpZeroScales(LSRUse use, int useIndex, Formula original)
	{
		if (use.mKind != .ICmpZero)
			return;
		// Determine the integer type for the base formula.
		let type = original.Type;
		if ((type == null) || (mSE.GetTypeSizeInBits(type) > 64))
			return;
		// Don't do this if there is more than one offset.
		if (use.mMinOffset != use.mMaxOffset)
			return;
		// Check if transformation is valid. It is illegal to multiply pointer.
		if ((original.mScaledReg != null) && original.mScaledReg.mType.IsPointer)
			return;
		for (let reg in original.mBaseRegs)
		{
			if (reg.mType.IsPointer)
				return;
		}

		// Multiplies a register if that doesn't overflow.
		bool TryScaleReg(ref SCEV reg, SCEV factor)
		{
			let old = reg;
			reg = mSE.GetMulExpr(reg, factor);
			return LSRExpressions.GetExactSDiv(reg, factor, mSE) == old;
		}

		// Check each interesting stride.
		FactorLoop: for (let factor in mFactors)
		{
			if (!FitsType(type, factor))
				continue;
			// Not supporting scalable immediates.
			if (!original.mBaseOffset.IsZero && original.mBaseOffset.mIsScalable)
				continue;
			let formula = scope Formula(original);
			// Check that multiplying with the offsets doesn't overflow.
			var offset = use.mMinOffset;
			if (!TryScale(ref formula.mBaseOffset, factor, type) || !TryScale(ref offset, factor, type))
				continue;
			// Check that this scale is legal.
			if (!IsLegalUse(offset, offset, use.mKind, use.mAccessTy, formula))
				continue;
			// Compensate for the use having MinOffset built into it.
			formula.mBaseOffset = formula.mBaseOffset.AddUnsigned(offset).SubUnsigned(use.mMinOffset);

			let factorExpr = mSE.GetConstant(type, (uint64)factor);
			// Check that multiplying with the registers doesn't overflow.
			for (int i < formula.mBaseRegs.Count)
			{
				if (!TryScaleReg(ref formula.mBaseRegs[i], factorExpr))
					continue FactorLoop;
			}
			if ((formula.mScaledReg != null) && !TryScaleReg(ref formula.mScaledReg, factorExpr))
				continue;
			// Check that multiplying with the unfolded offset doesn't overflow.
			if (!formula.mUnfoldedOffset.IsZero && !TryScale(ref formula.mUnfoldedOffset, factor, type))
				continue;
			// If we make it here and it's legal, add it.
			InsertFormula(use, useIndex, formula);
		}
	}

	/// Generate stride factor reuse formulae by making use of scaled-offset address modes, for example.
	void GenerateScales(LSRUse use, int useIndex, Formula original)
	{
		// Determine the integer type for the base formula.
		let type = original.Type;
		if (type == null)
			return;
		// If this Formula already has a scaled register, we can't add another one. Try to unscale the formula to generate a better
		// scale.
		let scaled = scope Formula(original);
		if ((scaled.mScale != 0) && !scaled.Unscale())
			return;

		// Check each interesting stride.
		for (let factor in mFactors)
		{
			scaled.mScale = factor;
			scaled.mHasBaseReg = scaled.mBaseRegs.Count > 1;
			// Check whether this scale is going to be legal.
			if (!IsLegalUse(use, scaled))
			{
				// As a special-case, handle special out-of-loop Basic users specially.
				if ((use.mKind == .Basic) && use.mAllOutsideLoop && IsLegalUse(use.mMinOffset, use.mMaxOffset, .Special, use.mAccessTy, scaled))
					use.mKind = .Special;
				else
					continue;
			}
			// For an ICmpZero, negating a solitary base register won't lead to new solutions.
			if ((use.mKind == .ICmpZero) && !scaled.mHasBaseReg && scaled.mBaseOffset.IsZero && (scaled.mBaseGV == null))
				continue;
			// For each addrec base reg, if its loop is current loop, apply the scale.
			for (int i < scaled.mBaseRegs.Count)
			{
				let recurrence = scaled.mBaseRegs[i] as SCEVAddRecExpr;
				if ((recurrence == null) || ((recurrence.mLoop != mLoop) && !use.mAllOutsideLoop))
					continue;
				let factorExpr = mSE.GetConstant(type, (uint64)factor);
				if (factorExpr.IsZero)
					continue;
				// Divide out the factor, ignoring high bits, since we'll be scaling the value back up in the end.
				let quotient = LSRExpressions.GetExactSDiv(recurrence, factorExpr, mSE, true);
				if ((quotient == null) || quotient.IsZero)
					continue;
				let formula = scope Formula(scaled);
				formula.mScaledReg = quotient;
				formula.DeleteBaseReg(i);
				// The canonical representation of 1*reg is reg, which is already in Base. In that case, do not try to insert the formula,
				// it will be rejected anyway.
				if ((formula.mScale == 1) && (formula.mBaseRegs.IsEmpty || ((recurrence.mLoop != mLoop) && use.mAllOutsideLoop)))
					continue;
				// If AllFixupsOutsideLoop is true and F.Scale is 1, we may generate non canonical Formula with ScaledReg's loop not being
				// L.
				if ((formula.mScale == 1) && use.mAllOutsideLoop)
					formula.Canonicalize(mLoop);
				InsertFormula(use, useIndex, formula);
			}
		}
	}

	/// Extend/Truncate Expr to ToTy considering post-inc uses of all fixups. For all of them, first de-normalize Expr, then perform
	/// the extension/truncate and normalize again, as the normalized form can result in folds that are not valid in the post-inc use
	/// contexts. The expressions for all must match, otherwise return null.
	SCEV GetAnyExtendForFixups(LSRUse use, SCEV expr, IRType type)
	{
		SCEV result = null;
		for (let fixup in use.mFixups)
		{
			let extended = mSE.GetAnyExtendExpr(mSE.DenormalizeForPostIncUse(expr, fixup.mPostIncLoops), type);
			let normalized = mSE.NormalizeForPostIncUse(extended, fixup.mPostIncLoops);
			if ((normalized == null) || ((result != null) && (normalized != result)))
				return null;
			result = normalized;
		}
		return result;
	}

	/// Generate reuse formulae from different IV types.
	void GenerateTruncates(LSRUse use, int useIndex, Formula original)
	{
		// Don't bother truncating symbolic values.
		if (original.mBaseGV != null)
			return;
		// Determine the integer type for the base formula. It is invalid to extend a pointer type so exit early if ScaledReg or any
		// of the BaseRegs are pointers.
		let type = original.Type;
		if ((type == null) || type.IsPointer || ((original.mScaledReg != null) && original.mScaledReg.mType.IsPointer))
			return;
		for (let reg in original.mBaseRegs)
		{
			if (reg.mType.IsPointer)
				return;
		}

		TypeLoop: for (let source in mTypes)
		{
			if ((source == type) || !mTTI.IsTruncateFree(source, type))
				continue;
			let formula = scope Formula(original);
			// Sometimes SCEV is able to prove zero during ext transform. It may happen if SCEV did not do all possible transforms while
			// creating the initial node (maybe due to depth limitations), but it can do them while taking ext.
			if (formula.mScaledReg != null)
			{
				formula.mScaledReg = GetAnyExtendForFixups(use, formula.mScaledReg, source);
				if ((formula.mScaledReg == null) || formula.mScaledReg.IsZero)
					continue;
			}
			for (int i < formula.mBaseRegs.Count)
			{
				let extended = GetAnyExtendForFixups(use, formula.mBaseRegs[i], source);
				if ((extended == null) || extended.IsZero)
					continue TypeLoop;
				formula.mBaseRegs[i] = extended;
			}
			// This assumes we've done basic processing on all uses and have an idea what the register usage is.
			if (!formula.HasRegsUsedByOthers(useIndex, mRegUses))
				continue;
			formula.Canonicalize(mLoop);
			InsertFormula(use, useIndex, formula);
		}
	}

	/// The registers that differ from an expression by constants, in the order of these.
	class OffsetGroup
	{
		public List<(Immediate offset, SCEV reg)> mRegs = new .() ~ delete _;
		public BitVector mUses = new .() ~ delete _;

		/// The first place with an offset that does not come before the given one.
		public int LowerBound(Immediate offset)
		{
			int index = 0;
			while ((index < mRegs.Count) && mRegs[index].offset.IsBefore(offset))
				index++;
			return index;
		}
	}

	/// Used to defer modifications so that the search phase doesn't have to worry about the data structures moving underneath it.
	struct WorkItem : this(int mUse, Immediate mOffset, SCEV mReg);

	/// Look for registers which are a constant distance apart and try to form reuse opportunities between them.
	void GenerateCrossUseConstantOffsets()
	{
		// Group the registers by their value without any added constant offset.
		let groups = scope Dictionary<SCEV, OffsetGroup>();
		let sequence = scope List<OffsetGroup>();
		defer { ClearAndDeleteItems!(sequence); }
		for (let original in mRegUses.mSequence)
		{
			var reg = original;
			let offset = ExtractImmediate(ref reg);
			if (!groups.TryGetValue(reg, var group))
			{
				group = new .();
				groups[reg] = group;
				sequence.Add(group);
			}
			let index = group.LowerBound(offset);
			if ((index == group.mRegs.Count) || (group.mRegs[index].offset != offset))
				group.mRegs.Insert(index, (offset, original));
			group.mUses.Add(mRegUses.GetUses(original));
		}

		// Now examine each set of registers with the same base value. Build up a list of work to do and do the work in a separate
		// step so that we're not adding formulae and register counts while we're searching.
		let work = scope List<WorkItem>();
		let known = scope HashSet<UseOffset>();
		for (let group in sequence)
		{
			let regs = group.mRegs;
			// It's not worthwhile looking for reuse if there's only one offset.
			if (regs.Count == 1)
				continue;
			// Examine each offset.
			for (int i < regs.Count)
			{
				let original = regs[i].reg;
				if (!(original is SCEVConstant) && (group.mUses.SetCount == 1))
					continue;
				// Conservatively examine offsets between this orig reg a few selected other orig regs.
				let first = regs[0].offset;
				let last = regs.Back.offset;
				if (!first.IsCompatible(last))
					continue;
				// Compute (First + Last) / 2 without overflow using the fact that First + Last = 2 * (First + Last) + (First ^ Last).
				var average = (first.mValue & last.mValue) + ((first.mValue ^ last.mValue) >> 1);
				// If the result is negative and FI is odd and LI even (or vice versa), we rounded towards -inf. Add 1 in that case, to
				// round towards 0.
				average = average + ((first.mValue ^ last.mValue) & (int64)((uint64)average >> 63));
				let middle = group.LowerBound(.(average, first.mIsScalable || last.mIsScalable));
				for (let j in int[?](0, regs.Count - 1, middle))
				{
					if ((j == i) || (j == regs.Count) || !regs[i].offset.IsCompatible(regs[j].offset))
						continue;
					// Compute the difference between the two, and make a memo of this use, offset, and register tuple.
					let difference = regs[i].offset.SubUnsigned(regs[j].offset);
					for (let use in mRegUses.GetUses(original))
					{
						if (known.Add(.(use, difference)))
							work.Add(.(use, difference, original));
					}
				}
			}
		}

		// Now iterate through the worklist and add new formulae.
		for (let item in work)
		{
			let use = mUses[item.mUse];
			let type = mSE.GetEffectiveSCEVType(item.mReg.mType);
			let negated = item.mOffset.GetNegativeSCEV(mSE, type);
			let count = use.mFormulae.Count;
			for (int i < count)
			{
				let formula = scope Formula(use.mFormulae[i]);
				formula.Unscale();
				if (formula.mScaledReg == item.mReg)
					MoveOffsetToScaledReg(use, item, formula, negated, type);
				else
				{
					// Use the immediate in a base register.
					for (int j < formula.mBaseRegs.Count)
					{
						if ((formula.mBaseRegs[j] == item.mReg) && MoveOffsetToBaseReg(use, item, formula, negated, j))
							break;
					}
				}
			}
		}
	}

	struct UseOffset : IHashable
	{
		int mUse;
		Immediate mOffset;

		public this(int use, Immediate offset)
		{
			mUse = use;
			mOffset = offset;
		}

		public int GetHashCode() => mOffset.GetHashCode() * 31 + mUse;
		public static bool operator==(Self a, Self b) => (a.mUse == b.mUse) && (a.mOffset == b.mOffset);
	}

	/// The magnitude as an unsigned number.
	static uint64 Magnitude(int64 value) => (value < 0) ? 0 &- (uint64)value : (uint64)value;

	/// Use the immediate in the scaled register.
	void MoveOffsetToScaledReg(LSRUse use, WorkItem item, Formula formula, SCEV negated, IRType type)
	{
		if (!formula.mBaseOffset.IsCompatible(item.mOffset))
			return;
		let offset = formula.mBaseOffset.AddUnsigned(item.mOffset.MulUnsigned(formula.mScale));
		// Don't create 50 + reg(-50).
		if (formula.References(offset.GetNegativeSCEV(mSE, type)))
			return;
		let result = scope Formula(formula);
		result.mBaseOffset = offset;
		if (!IsLegalUse(use, result))
			return;
		result.mScaledReg = mSE.GetAddExpr(negated, result.mScaledReg);
		// If the new scale is a constant in a register, and adding the constant value to the immediate would produce a value closer
		// to zero than the immediate itself, then the formula isn't worthwhile.
		if (let constant = result.mScaledReg as SCEVConstant)
		{
			if (!offset.IsZero && offset.mIsScalable)
				return;
			let value = constant.mValue.mValue;
			if (value.IsNegative != (offset.mValue < 0))
			{
				let product = value.Abs() * APInt(value.Width, (uint64)formula.mScale, true);
				if ((product.ActiveBits <= 64) && (product.ZExtValue <= Magnitude(offset.mValue)))
					return;
			}
		}
		// OK, looks good.
		result.Canonicalize(mLoop);
		InsertFormula(use, item.mUse, result);
	}

	/// The same for a base register. False if another place of the register may do.
	bool MoveOffsetToBaseReg(LSRUse use, WorkItem item, Formula formula, SCEV negated, int index)
	{
		if (!formula.mBaseOffset.IsCompatible(item.mOffset) || !formula.mUnfoldedOffset.IsCompatible(item.mOffset) ||
			!formula.mBaseOffset.IsCompatible(formula.mUnfoldedOffset))
			return false;
		let result = scope Formula(formula);
		result.mBaseOffset = formula.mBaseOffset.AddUnsigned(item.mOffset);
		if (!IsLegalUse(use, result))
		{
			if ((mAMK == .PostIndexed) && MayUsePostIncMode(use, item.mReg))
				return false;
			let unfolded = formula.mUnfoldedOffset.AddUnsigned(item.mOffset);
			if (!IsLegalAddImmediate(unfolded))
				return false;
			result.mBaseOffset = formula.mBaseOffset;
			result.mUnfoldedOffset = unfolded;
		}
		result.mBaseRegs[index] = mSE.GetAddExpr(negated, item.mReg);

		// If the new formula has a constant in a register, and adding the constant value to the immediate would produce a value closer
		// to zero than the immediate itself, then the formula isn't worthwhile.
		let offset = result.mBaseOffset;
		for (let reg in result.mBaseRegs)
		{
			let constant = reg as SCEVConstant;
			if (constant == null)
				continue;
			if (!offset.IsZero && offset.mIsScalable)
				return false;
			let value = constant.mValue.mValue;
			let sum = value + APInt(value.Width, (uint64)offset.mValue);
			let distance = sum.Abs();
			let magnitude = (int64)Magnitude(offset.mValue);
			let isCloser = (distance.SignificantBits > 64) ? distance.IsNegative : (distance.SExtValue < magnitude);
			if (isCloser && (sum.CountTrailingZeros() >= APInt(64, (uint64)offset.mValue).CountTrailingZeros()))
				return false;
		}
		// Ok, looks good.
		result.Canonicalize(mLoop);
		InsertFormula(use, item.mUse, result);
		return true;
	}

	/// Generate formulae for each use.
	void GenerateAllReuseFormulae()
	{
		// The number of formulae grows, but the new ones are not looked at in the same step.
		void ForEach(int index, delegate void(LSRUse, int, Formula) generate)
		{
			let use = mUses[index];
			let count = use.mFormulae.Count;
			for (int i < count)
				generate(use, index, use.mFormulae[i]);
		}
		// This is split into multiple loops so that hasRegsUsedByUsesOtherThan queries are more precise.
		for (int i < mUses.Count)
		{
			ForEach(i, scope (use, index, formula) => GenerateReassociations(use, index, formula));
			ForEach(i, scope => GenerateCombinations);
		}
		for (int i < mUses.Count)
		{
			ForEach(i, scope => GenerateSymbolicOffsets);
			ForEach(i, scope (use, index, formula) => GenerateConstantOffsets(use, index, formula));
			ForEach(i, scope => GenerateICmpZeroScales);
			ForEach(i, scope => GenerateScales);
		}
		for (int i < mUses.Count)
			ForEach(i, scope => GenerateTruncates);
		GenerateCrossUseConstantOffsets();
	}
}
