// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineSimplifyDemanded.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{


	/// Check to see if the specified operand of the specified instruction is a
	/// constant integer. If so, check to see if there are any bits set in the
	/// constant that are not demanded. If so, shrink the constant and return true.
	static bool ShrinkDemandedConstant(Instruction inst, int opNo, APInt demanded)
	{
		// The operand must be a constant integer or splat integer.
		let op = inst.GetOperand(opNo);
		APInt c = default;
		if (!Match(op, m_APInt(ref c)))
			return false;

		// If there are no bits set that aren't demanded, nothing to do.
		if (c.IsSubsetOf(demanded))
			return false;

		// This instruction is producing bits that are not demanded. Shrink the RHS.
		inst.SetOperand(opNo, ConstantInt.Get(op.mType, c & demanded));

		return true;
	}

	/// Let N = 2 * M.
	/// Given an N-bit integer representing a pack of two M-bit integers,
	/// we can select one of the packed integers by right-shifting by either
	/// zero or M (which is the most straightforward to check if M is a power
	/// of 2), and then isolating the lower M bits. In this case, we can
	/// represent the shift as a select on whether the shr amount is nonzero.
	static Value SimplifyShiftSelectingPackedElement(Instruction inst, APInt demandedMask, InstCombiner ic, int depth)
	{
		uint64 shlAmt = 0;
		Value upper = null;
		Value lower = null;
		if (!Match(inst.GetOperand(0), m_OneUse(m_c_DisjointOr(m_OneUse(m_Shl(m_Value(ref upper), m_ConstantInt(ref shlAmt))), m_Value(ref lower)))))
			return null;

		if (!MathExtras.IsPowerOf2(shlAmt))
			return null;

		uint64 demandedBitWidth = (uint64)demandedMask.ActiveBits;
		if (demandedBitWidth > shlAmt)
			return null;

		// Check that upper demanded bits are not lost from lshift.
		if (((uint64)upper.mType.ScalarSizeInBits) < (shlAmt + demandedBitWidth))
			return null;

		let knownLowerBits = ic.ComputeKnownBits(lower, inst, depth);
		if (!knownLowerBits.MaxValue.IsIntN((int)shlAmt))
			return null;

		let shrAmt = inst.GetOperand(1);
		let knownShrBits = ic.ComputeKnownBits(shrAmt, inst, depth);

		// Verify that ShrAmt is either exactly ShlAmt (which is a power of 2) or
		// zero.
		if (!(~knownShrBits.mZero).IsValue(shlAmt))
			return null;

		let guard = scope InsertPointGuard(ic.mBuilder);
		ic.mBuilder.SetInsertPoint(inst);
		let shrAmtZ = ic.mBuilder.CreateICmpEQ(shrAmt, Constant.NullValue(shrAmt.mType), scope $"{shrAmt.Name}.z");
		// There is no existing !prof metadata we can derive the !prof metadata for
		// this select.
		let select = ic.mBuilder.CreateSelectWithUnknownProfile(shrAmtZ, lower, upper, cPassName);
		select.TakeName(inst);
		return select;
	}

	/// Returns the bitwidth of the given scalar or pointer type. For vector types,
	/// returns the element type's bitwidth.
	static int GetBitWidth(IRType ty, DataLayout dl)
	{
		{
			int bitWidth = ty.ScalarSizeInBits;
			if (bitWidth != 0)
				return bitWidth;
		}

		return dl.PointerBits(ty.AddressSpace);
	}

	/// For floating-point classes that resolve to a single bit pattern, return that
	/// value.
	static Constant GetFPClassConstant(IRType ty, FPClassTest mask, bool isCanonicalizing = false)
	{
		if (mask == .None)
			return PoisonValue.Get(ty);

		if (mask == .PosZero)
			return Constant.NullValue(ty);

		// Turn any possible snans into quiet if we can.
		if ((mask == .NaN) && isCanonicalizing)
			return ConstantFP.NaN(ty);

		// TODO: Support aggregate types that are allowed by FPMathOperator.
		if (ty.IsAggregate)
			return null;

		switch (mask)
		{
		case .NegZero:
			return ConstantFP.Zero(ty, true);
		case .PosInf:
			return ConstantFP.Infinity(ty);
		case .NegInf:
			return ConstantFP.Infinity(ty, true);
		default:
			return null;
		}
	}

	/// Inst is an integer instruction that SimplifyDemandedBits knows about. See if
	/// the instruction has any properties that allow us to simplify its operands.
	public bool SimplifyDemandedInstructionBits(Instruction inst, ref KnownBits known)
	{
		let demandedMask = APInt.AllOnes(known.BitWidth);
		let v = SimplifyDemandedUseBits(inst, demandedMask, ref known, mSQ.GetWithInstruction(inst));
		if (v == null)
			return false;
		if (v == inst)
			return true;
		ReplaceInstUsesWith(inst, v);
		return true;
	}

	/// Inst is an integer instruction that SimplifyDemandedBits knows about. See if
	/// the instruction has any properties that allow us to simplify its operands.
	public bool SimplifyDemandedInstructionBits(Instruction inst)
	{
		var known = KnownBits(GetBitWidth(inst.mType, mLayout));
		return SimplifyDemandedInstructionBits(inst, ref known);
	}

	/// This form of SimplifyDemandedBits simplifies the specified instruction
	/// operand if possible, updating it in place. It returns true if it made any
	/// change and false otherwise.
	public bool SimplifyDemandedBits(Instruction inst, int opNo, APInt demandedMask, ref KnownBits known, SimplifyQuery q, int depth = 0)
	{
		let u = inst.GetOperandUse(opNo);
		let v = u.mValue;
		if (v is Constant)
		{
			ValueTracking.ComputeKnownBits(v, ref known, q, depth);
			return false;
		}

		known.ResetAll();
		if (demandedMask.IsZero)
		{
			// Not demanding any bits from V.
			ReplaceUse(u, UndefValue.Get(v.mType));
			return true;
		}

		let vInst = v as Instruction;
		if (vInst == null)
		{
			ValueTracking.ComputeKnownBits(v, ref known, q, depth);
			return false;
		}

		if (depth == cMaxAnalysisRecursionDepth)
			return false;

		Value newVal = null;
		if (vInst.HasOneUse)
		{
			// If the instruction has one use, we can directly simplify it.
			newVal = SimplifyDemandedUseBits(vInst, demandedMask, ref known, q, depth);
		}
		else
		{
			// If there are multiple uses of this instruction, then we can simplify
			// VInst to some other value, but not modify the instruction.
			newVal = SimplifyMultipleUseDemandedBits(vInst, demandedMask, ref known, q, depth);
		}
		if (newVal == null)
			return false;
		if (let opInst = v as Instruction)
			Local.SalvageDebugInfo(opInst);

		ReplaceUse(u, newVal);
		return true;
	}

	/// This function attempts to replace V with a simpler value based on the
	/// demanded bits. When this function is called, it is known that only the bits
	/// set in DemandedMask of the result of V are ever used downstream.
	/// Consequently, depending on the mask and V, it may be possible to replace V
	/// with a constant or one of its operands. In such cases, this function does
	/// the replacement and returns true. In all other cases, it returns false after
	/// analyzing the expression and setting KnownOne and known to be one in the
	/// expression. Known.Zero contains all the bits that are known to be zero in
	/// the expression. These are provided to potentially allow the caller (which
	/// might recursively be SimplifyDemandedBits itself) to simplify the
	/// expression.
	/// Known.One and Known.Zero always follow the invariant that:
	///   Known.One & Known.Zero == 0.
	/// That is, a bit can't be both 1 and 0. The bits in Known.One and Known.Zero
	/// are accurate even for bits not in DemandedMask. Note
	/// also that the bitwidth of V, DemandedMask, Known.Zero and Known.One must all
	/// be the same.
	///
	/// This returns null if it did not change anything and it permits no
	/// simplification.  This returns V itself if it did some simplification of V's
	/// operands based on the information about what bits are demanded. This returns
	/// some other non-null value if it found out that V is equal to another value
	/// in the context where the specified bits are demanded, but not for all users.
	public Value SimplifyDemandedUseBits(Instruction inst, APInt demandedMask, ref KnownBits known, SimplifyQuery q, int depth = 0)
	{
		int bitWidth = demandedMask.Width;
		let vTy = inst.mType;

		var lhsKnown = KnownBits(bitWidth);
		var rhsKnown = KnownBits(bitWidth);

		// Update flags after simplifying an operand based on the fact that some high
		// order bits are not demanded.
		Instruction DisableWrapFlagsBasedOnUnusedHighBits(Instruction inst, int nlz)
		{
			if (nlz > 0)
			{
				// Disable the nsw and nuw flags here: We can no longer guarantee that
				// we won't wrap after simplification. Removing the nsw/nuw flags is
				// legal here because the top bit is not demanded.
				inst.SetHasNoSignedWrap(false);
				inst.SetHasNoUnsignedWrap(false);
			}
			return inst;
		}

		// If the high-bits of an ADD/SUB/MUL are not demanded, then we do not care
		// about the high bits of the operands.
		bool SimplifyOperandsBasedOnUnusedHighBits(ref APInt demandedFromOps)
		{
			int nlz = demandedMask.CountLeadingZeros();
			// Right fill the mask of bits for the operands to demand the most
			// significant bit and all those below it.
			demandedFromOps = APInt.LowBitsSet(bitWidth, bitWidth - nlz);
			if (ShrinkDemandedConstant(inst, 0, demandedFromOps) || SimplifyDemandedBits(inst, 0, demandedFromOps, ref lhsKnown, q, depth + 1) ||
				ShrinkDemandedConstant(inst, 1, demandedFromOps) || SimplifyDemandedBits(inst, 1, demandedFromOps, ref rhsKnown, q, depth + 1))
			{
				DisableWrapFlagsBasedOnUnusedHighBits(inst, nlz);
				return true;
			}
			return false;
		}

		switch (inst.mOpcode)
		{
		case .And:
			// If either the LHS or the RHS are Zero, the result is zero.
			if (SimplifyDemandedBits(inst, 1, demandedMask, ref rhsKnown, q, depth + 1) ||
				SimplifyDemandedBits(inst, 0, demandedMask & (~rhsKnown.mZero), ref lhsKnown, q, depth + 1))
				return inst;

			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(vTy, known.mOne);

			// If all of the demanded bits are known 1 on one side, return the other.
			// These bits cannot contribute to the result of the 'and'.
			if (demandedMask.IsSubsetOf(lhsKnown.mZero | rhsKnown.mOne))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(rhsKnown.mZero | lhsKnown.mOne))
				return inst.GetOperand(1);

			// If the RHS is a constant, see if we can simplify it.
			if (ShrinkDemandedConstant(inst, 1, demandedMask & (~lhsKnown.mZero)))
				return inst;
		case .Or:
			// If either the LHS or the RHS are One, the result is One.
			if (SimplifyDemandedBits(inst, 1, demandedMask, ref rhsKnown, q, depth + 1) ||
				SimplifyDemandedBits(inst, 0, demandedMask & (~rhsKnown.mOne), ref lhsKnown, q, depth + 1))
			{
				// Disjoint flag may not longer hold.
				inst.DropPoisonGeneratingFlags();
				return inst;
			}

			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(vTy, known.mOne);

			// If all of the demanded bits are known zero on one side, return the other.
			// These bits cannot contribute to the result of the 'or'.
			if (demandedMask.IsSubsetOf(lhsKnown.mOne | rhsKnown.mZero))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(rhsKnown.mOne | lhsKnown.mZero))
				return inst.GetOperand(1);

			// If the RHS is a constant, see if we can simplify it.
			if (ShrinkDemandedConstant(inst, 1, demandedMask))
				return inst;

			// Infer disjoint flag if no common bits are set.
			if (!inst.IsDisjoint && HaveNoCommonBitsSet(inst.GetOperand(0), lhsKnown, inst.GetOperand(1), rhsKnown, q))
			{
				inst.SetIsDisjoint(true);
				return inst;
			}
		case .Xor:
			if (SimplifyDemandedBits(inst, 1, demandedMask, ref rhsKnown, q, depth + 1) ||
				SimplifyDemandedBits(inst, 0, demandedMask, ref lhsKnown, q, depth + 1))
				return inst;
			Value lhs = null;
			Value rhs = null;
			if (demandedMask.IsValue(1) && Match(inst.GetOperand(0), m_Intrinsic(.Ctpop, m_Value(ref lhs))) &&
				Match(inst.GetOperand(1), m_Intrinsic(.Ctpop, m_Value(ref rhs))))
			{
				// (ctpop(X) ^ ctpop(Y)) & 1 --> ctpop(X^Y) & 1
				let guard = scope InsertPointGuard(mBuilder);
				mBuilder.SetInsertPoint(inst);
				let xor = mBuilder.CreateXor(lhs, rhs);
				return mBuilder.CreateUnaryIntrinsic(IntrinsicID.Ctpop, xor);
			}

			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(vTy, known.mOne);

			// If all of the demanded bits are known zero on one side, return the other.
			// These bits cannot contribute to the result of the 'xor'.
			if (demandedMask.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(lhsKnown.mZero))
				return inst.GetOperand(1);

			// If all of the demanded bits are known to be zero on one side or the
			// other, turn this into an *inclusive* or.
			//    e.g. (A & C1)^(B & C2) -> (A & C1)|(B & C2) iff C1&C2 == 0
			if (demandedMask.IsSubsetOf(rhsKnown.mZero | lhsKnown.mZero))
			{
				let or = Instruction.CreateOr(inst.GetOperand(0), inst.GetOperand(1));
				if (demandedMask.IsAllOnes)
					or.SetIsDisjoint(true);
				or.TakeName(inst);
				return InsertNewInstWith(or, inst);
			}

			// If all of the demanded bits on one side are known, and all of the set
			// bits on that side are also known to be set on the other side, turn this
			// into an AND, as we know the bits will be cleared.
			//    e.g. (X | C1) ^ C2 --> (X | C1) & ~C2 iff (C1&C2) == C2
			if (demandedMask.IsSubsetOf(rhsKnown.mZero | rhsKnown.mOne) && rhsKnown.mOne.IsSubsetOf(lhsKnown.mOne))
			{
				let andC = Constant.IntegerValue(vTy, (~rhsKnown.mOne) & demandedMask);
				let and = Instruction.CreateAnd(inst.GetOperand(0), andC);
				return InsertNewInstWith(and, inst);
			}

			// If the RHS is a constant, see if we can change it. Don't alter a -1
			// constant because that's a canonical 'not' op, and that is better for
			// combining, SCEV, and codegen.
			APInt c = default;
			if (Match(inst.GetOperand(1), m_APInt(ref c)) && !c.IsAllOnes)
			{
				if ((c | (~demandedMask)).IsAllOnes)
				{
					// Force bits to 1 to create a 'not' op.
					inst.SetOperand(1, Constant.AllOnesValue(vTy));
					return inst;
				}
				// If we can't turn this into a 'not', try to shrink the constant.
				if (ShrinkDemandedConstant(inst, 1, demandedMask))
					return inst;
			}

			// If our LHS is an 'and' and if it has one use, and if any of the bits we
			// are flipping are known to be set, then the xor is just resetting those
			// bits to zero.  We can just knock out bits from the 'and' and the 'xor',
			// simplifying both of them.
			if (let lhsInst = inst.GetOperand(0) as Instruction)
			{
				ConstantInt andRHS = null;
				ConstantInt xorRHS = null;
				if ((lhsInst.mOpcode == .And) && lhsInst.HasOneUse && Match(inst.GetOperand(1), m_ConstantInt(ref xorRHS)) &&
					Match(lhsInst.GetOperand(1), m_ConstantInt(ref andRHS)) && (!((lhsKnown.mOne & rhsKnown.mOne) & demandedMask).IsValue(0)))
				{
					let newMask = ~((lhsKnown.mOne & rhsKnown.mOne) & demandedMask);

					let andC = ConstantInt.Get(vTy, newMask & andRHS.mValue);
					let newAnd = Instruction.CreateAnd(inst.GetOperand(0), andC);
					InsertNewInstWith(newAnd, inst);

					let xorC = ConstantInt.Get(vTy, newMask & xorRHS.mValue);
					let newXor = Instruction.CreateXor(newAnd, xorC);
					return InsertNewInstWith(newXor, inst);
				}
			}
		case .Select:
			if (SimplifyDemandedBits(inst, 2, demandedMask, ref rhsKnown, q, depth + 1) ||
				SimplifyDemandedBits(inst, 1, demandedMask, ref lhsKnown, q, depth + 1))
				return inst;

			// If the operands are constants, see if we can simplify them.
			// This is similar to ShrinkDemandedConstant, but for a select we want to
			// try to keep the selected constants the same as icmp value constants, if
			// we can. This helps not break apart (or helps put back together)
			// canonical patterns like min and max.
			bool CanonicalizeSelectConstant(Instruction inst, int opNo, APInt demandedMask)
			{
				APInt selC = default;
				if (!Match(inst.GetOperand(opNo), m_APInt(ref selC)))
					return false;

				// Get the constant out of the ICmp, if there is one.
				// Only try this when exactly 1 operand is a constant (if both operands
				// are constant, the icmp should eventually simplify). Otherwise, we may
				// invert the transform that reduces set bits and infinite-loop.
				Value x = null;
				APInt cmpC = default;
				if ((!Match(inst.GetOperand(0), m_ICmp(m_Value(ref x), m_APInt(ref cmpC)))) || (x is Constant) || (cmpC.Width != selC.Width))
					return ShrinkDemandedConstant(inst, opNo, demandedMask);

				// If the constant is already the same as the ICmp, leave it as-is.
				if (cmpC == selC)
					return false;
				// If the constants are not already the same, but can be with the demand
				// mask, use the constant value from the ICmp.
				if ((cmpC & demandedMask) == (selC & demandedMask))
				{
					inst.SetOperand(opNo, ConstantInt.Get(inst.mType, cmpC));
					return true;
				}
				return ShrinkDemandedConstant(inst, opNo, demandedMask);
			}
			if (CanonicalizeSelectConstant(inst, 1, demandedMask) || CanonicalizeSelectConstant(inst, 2, demandedMask))
				return inst;

			// Only known if known in both the LHS and RHS.
			AdjustKnownBitsForSelectArm(ref lhsKnown, inst.GetOperand(0), inst.GetOperand(1), false, q, depth);
			AdjustKnownBitsForSelectArm(ref rhsKnown, inst.GetOperand(0), inst.GetOperand(2), true, q, depth);
			known = lhsKnown.IntersectWith(rhsKnown);
		case .Trunc:
			{
				// If we do not demand the high bits of a right-shifted and truncated value,
				// then we may be able to truncate it before the shift.
				Value x = null;
				APInt c = default;
				if (Match(inst.GetOperand(0), m_OneUse(m_LShr(m_Value(ref x), m_APInt(ref c)))))
				{
					// The shift amount must be valid (not poison) in the narrow type, and
					// it must not be greater than the high bits demanded of the result.
					if (c.ULt((uint64)vTy.ScalarSizeInBits) && c.ULe((uint64)demandedMask.CountLeadingZeros()))
					{
						// trunc (lshr X, C) --> lshr (trunc X), C
						let guard = scope InsertPointGuard(mBuilder);
						mBuilder.SetInsertPoint(inst);
						let trunc = mBuilder.CreateTrunc(x, vTy);
						return mBuilder.CreateLShr(trunc, c.ZExtValue);
					}
				}
			}
			fallthrough;
		case .ZExt:
			int srcBitWidth = inst.GetOperand(0).mType.ScalarSizeInBits;

			let inputDemandedMask = demandedMask.ZExtOrTrunc(srcBitWidth);
			var inputKnown = KnownBits(srcBitWidth);
			if (SimplifyDemandedBits(inst, 0, inputDemandedMask, ref inputKnown, q, depth + 1))
			{
				// For zext nneg, we may have dropped the instruction which made the
				// input non-negative.
				inst.DropPoisonGeneratingFlags();
				return inst;
			}
			if ((inst.mOpcode == .ZExt) && inst.HasNonNeg && !inputKnown.IsNegative)
				inputKnown.MakeNonNegative();
			known = inputKnown.ZExtOrTrunc(bitWidth);
		case .SExt:
			// Compute the bits in the result that are not present in the input.
			int srcBitWidth = inst.GetOperand(0).mType.ScalarSizeInBits;

			var inputDemandedBits = demandedMask.Trunc(srcBitWidth);

			// If any of the sign extended bits are demanded, we know that the sign
			// bit is demanded.
			if (demandedMask.ActiveBits > srcBitWidth)
				inputDemandedBits.SetBit(srcBitWidth - 1);

			var inputKnown = KnownBits(srcBitWidth);
			if (SimplifyDemandedBits(inst, 0, inputDemandedBits, ref inputKnown, q, depth + 1))
				return inst;

			// If the input sign bit is known zero, or if the NewBits are not demanded
			// convert this into a zero extension.
			if (inputKnown.IsNonNegative || (demandedMask.ActiveBits <= srcBitWidth))
			{
				// Convert to ZExt cast.
				let newCast = Instruction.CreateCast(.ZExt, inst.GetOperand(0), vTy);
				newCast.TakeName(inst);
				return InsertNewInstWith(newCast, inst);
			}

			// If the sign bit of the input is known set or clear, then we know the
			// top bits of the result.
			known = inputKnown.SExt(bitWidth);
		case .Add:
			if (!demandedMask[0])
			{
				// If we do not need the low bit, try to convert bool math to logic:
				// add iN (zext i1 X), (sext i1 Y) --> sext (~X & Y) to iN
				Value x = null;
				Value y = null;
				if (Match(inst, m_c_Add(m_OneUse(m_ZExt(m_Value(ref x))), m_OneUse(m_SExt(m_Value(ref y))))) && x.mType.IsIntOrIntVectorOf(1) &&
					(x.mType == y.mType))
				{
					// Truth table for inputs and output signbits:
					//       X:0 | X:1
					//      ----------
					// Y:0  |  0 | 0 |
					// Y:1  | -1 | 0 |
					//      ----------
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(inst);
					let andNot = mBuilder.CreateAnd(mBuilder.CreateNot(x), y);
					return mBuilder.CreateSExt(andNot, vTy);
				}

				// add iN (sext i1 X), (sext i1 Y) --> sext (X | Y) to iN
				if (Match(inst, m_Add(m_SExt(m_Value(ref x)), m_SExt(m_Value(ref y)))) && x.mType.IsIntOrIntVectorOf(1) && (x.mType == y.mType) &&
					(inst.GetOperand(0).HasOneUse || inst.GetOperand(1).HasOneUse))
				{
					// Truth table for inputs and output signbits:
					//       X:0 | X:1
					//      -----------
					// Y:0  | -1 | -1 |
					// Y:1  | -1 |  0 |
					//      -----------
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(inst);
					let or = mBuilder.CreateOr(x, y);
					return mBuilder.CreateSExt(or, vTy);
				}
			}

			// Right fill the mask of bits for the operands to demand the most
			// significant bit and all those below it.
			int nlz = demandedMask.CountLeadingZeros();
			let demandedFromOps = APInt.LowBitsSet(bitWidth, bitWidth - nlz);
			if (ShrinkDemandedConstant(inst, 1, demandedFromOps) || SimplifyDemandedBits(inst, 1, demandedFromOps, ref rhsKnown, q, depth + 1))
				return DisableWrapFlagsBasedOnUnusedHighBits(inst, nlz);

			// If low order bits are not demanded and known to be zero in one operand,
			// then we don't need to demand them from the other operand, since they
			// can't cause overflow into any bits that are demanded in the result.
			int ntz = ((~demandedMask) & rhsKnown.mZero).CountTrailingOnes();
			var demandedFromLHS = demandedFromOps;
			demandedFromLHS.ClearLowBits(ntz);
			if (ShrinkDemandedConstant(inst, 0, demandedFromLHS) || SimplifyDemandedBits(inst, 0, demandedFromLHS, ref lhsKnown, q, depth + 1))
				return DisableWrapFlagsBasedOnUnusedHighBits(inst, nlz);

			// If we are known to be adding zeros to every bit below
			// the highest demanded bit, we just return the other side.
			if (demandedFromOps.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);
			if (demandedFromOps.IsSubsetOf(lhsKnown.mZero))
				return inst.GetOperand(1);

			{
				// (add X, C) --> (xor X, C) IFF C is equal to the top bit of the DemandMask
				APInt c = default;
				if (Match(inst.GetOperand(1), m_APInt(ref c)) && c.IsOneBitSet(demandedMask.ActiveBits - 1))
				{
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(inst);
					return mBuilder.CreateXor(inst.GetOperand(0), ConstantInt.Get(vTy, c));
				}
			}

			// Otherwise just compute the known bits of the result.
			bool nsw = ((User)inst).HasNoSignedWrap;
			bool nuw = ((User)inst).HasNoUnsignedWrap;
			known = KnownBits.Add(lhsKnown, rhsKnown, nsw, nuw);
		case .Sub:
			// Right fill the mask of bits for the operands to demand the most
			// significant bit and all those below it.
			int nlz = demandedMask.CountLeadingZeros();
			let demandedFromOps = APInt.LowBitsSet(bitWidth, bitWidth - nlz);
			if (ShrinkDemandedConstant(inst, 1, demandedFromOps) || SimplifyDemandedBits(inst, 1, demandedFromOps, ref rhsKnown, q, depth + 1))
				return DisableWrapFlagsBasedOnUnusedHighBits(inst, nlz);

			// If low order bits are not demanded and are known to be zero in RHS,
			// then we don't need to demand them from LHS, since they can't cause a
			// borrow from any bits that are demanded in the result.
			int ntz = ((~demandedMask) & rhsKnown.mZero).CountTrailingOnes();
			var demandedFromLHS = demandedFromOps;
			demandedFromLHS.ClearLowBits(ntz);
			if (ShrinkDemandedConstant(inst, 0, demandedFromLHS) || SimplifyDemandedBits(inst, 0, demandedFromLHS, ref lhsKnown, q, depth + 1))
				return DisableWrapFlagsBasedOnUnusedHighBits(inst, nlz);

			// If we are known to be subtracting zeros from every bit below
			// the highest demanded bit, we just return the other side.
			if (demandedFromOps.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);
			// We can't do this with the LHS for subtraction, unless we are only
			// demanding the LSB.
			if (demandedFromOps.IsOne && demandedFromOps.IsSubsetOf(lhsKnown.mZero))
				return inst.GetOperand(1);

			// Canonicalize sub mask, X -> ~X
			APInt lhsc = default;
			if (Match(inst.GetOperand(0), m_LowBitMask(ref lhsc)) && demandedFromOps.IsSubsetOf(lhsc))
			{
				let guard = scope InsertPointGuard(mBuilder);
				mBuilder.SetInsertPoint(inst);
				return mBuilder.CreateNot(inst.GetOperand(1));
			}

			// Otherwise just compute the known bits of the result.
			bool nsw = ((User)inst).HasNoSignedWrap;
			bool nuw = ((User)inst).HasNoUnsignedWrap;
			known = KnownBits.Sub(lhsKnown, rhsKnown, nsw, nuw);
		case .Mul:
			APInt demandedFromOps = default;
			if (SimplifyOperandsBasedOnUnusedHighBits(ref demandedFromOps))
				return inst;

			if (demandedMask.IsPowerOf2)
			{
				// The LSB of X*Y is set only if (X & 1) == 1 and (Y & 1) == 1.
				// If we demand exactly one bit N and we have "X * (C' << N)" where C' is
				// odd (has LSB set), then the left-shifted low bit of X is the answer.
				int ctz = demandedMask.CountTrailingZeros();
				APInt c = default;
				if (Match(inst.GetOperand(1), m_APInt(ref c)) && (c.CountTrailingZeros() == ctz))
				{
					let shiftC = ConstantInt.Get(vTy, (uint64)ctz);
					let shl = Instruction.CreateShl(inst.GetOperand(0), shiftC);
					return InsertNewInstWith(shl, inst);
				}
			}
			// For a squared value "X * X", the bottom 2 bits are 0 and X[0] because:
			// X * X is odd iff X is odd.
			// 'Quadratic Reciprocity': X * X -> 0 for bit[1]
			if ((inst.GetOperand(0) == inst.GetOperand(1)) && demandedMask.ULt(4))
			{
				let one = ConstantInt.Get(vTy, 1);
				let and1 = Instruction.CreateAnd(inst.GetOperand(0), one);
				return InsertNewInstWith(and1, inst);
			}

			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		case .Shl:
			APInt sa = default;
			if (Match(inst.GetOperand(1), m_APInt(ref sa)))
			{
				APInt shrAmt = default;
				if (Match(inst.GetOperand(0), m_Shr(m_Value(), m_APInt(ref shrAmt))))
				{
					if (let shr = inst.GetOperand(0) as Instruction)
					{
						if (let r = SimplifyShrShlDemandedBits(shr, shrAmt, inst, sa, demandedMask, ref known))
							return r;
					}
				}

				// Do not simplify if shl is part of funnel-shift pattern
				if (inst.HasOneUse)
				{
					let inst2 = inst.UserBack as Instruction;
					if ((inst2 != null) && (inst2.mOpcode == .Or))
					{
						let fShiftArgs = scope List<Value>();
						if (let iid = ConvertOrOfShiftsToFunnelShift(inst2, fShiftArgs))
						{
							if (((iid == .Fshl) || (iid == .Fshr)) && (fShiftArgs[0] == fShiftArgs[1]))
							{
								ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
								break;
							}
						}
					}
				}

				// We only want bits that already match the signbit then we don't
				// need to shift.
				uint64 shiftAmt = sa.LimitedValue((uint64)(bitWidth - 1));
				if (((uint64)demandedMask.CountTrailingZeros()) >= shiftAmt)
				{
					if (inst.HasNoSignedWrap)
					{
						int numHiDemandedBits = bitWidth - demandedMask.CountTrailingZeros();
						int signBits = ComputeNumSignBits(inst.GetOperand(0), q.mContext, depth + 1);
						if ((((uint64)signBits) > shiftAmt) && ((((uint64)signBits) - shiftAmt) >= ((uint64)numHiDemandedBits)))
							return inst.GetOperand(0);
					}

					// If we can pre-shift a right-shifted constant to the left without
					// losing any high bits and we don't demand the low bits, then eliminate
					// the left-shift:
					// (C >> X) << LeftShiftAmtC --> (C << LeftShiftAmtC) >> X
					Value x = null;
					Constant c = null;
					if (Match(inst.GetOperand(0), m_LShr(m_ImmConstant(ref c), m_Value(ref x))))
					{
						let leftShiftAmtC = ConstantInt.Get(vTy, shiftAmt);
						let newC = ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, c, leftShiftAmtC, mLayout);
						if (ConstantFolding.ConstantFoldBinaryOpOperands(.LShr, newC, leftShiftAmtC, mLayout) == c)
						{
							let lshr = Instruction.CreateLShr(newC, x);
							return InsertNewInstWith(lshr, inst);
						}
					}
				}

				var demandedMaskIn = demandedMask.LShr((int)shiftAmt);

				// If the shift is NUW/NSW, then it does demand the high bits.
				let iOp = inst;
				if (iOp.HasNoSignedWrap)
					demandedMaskIn.SetHighBits((int)(shiftAmt + 1));
				else if (iOp.HasNoUnsignedWrap)
					demandedMaskIn.SetHighBits((int)shiftAmt);

				if (SimplifyDemandedBits(inst, 0, demandedMaskIn, ref known, q, depth + 1))
					return inst;

				known = KnownBits.Shl(known, KnownBits.MakeConstant(APInt(bitWidth, (uint64)shiftAmt)), iOp.HasNoUnsignedWrap, iOp.HasNoSignedWrap);
			}
			else
			{
				// This is a variable shift, so we can't shift the demand mask by a known
				// amount. But if we are not demanding high bits, then we are not
				// demanding those bits from the pre-shifted operand either.
				{
					int ctlz = demandedMask.CountLeadingZeros();
					if (ctlz != 0)
					{
						let demandedFromOp = APInt.LowBitsSet(bitWidth, bitWidth - ctlz);
						if (SimplifyDemandedBits(inst, 0, demandedFromOp, ref known, q, depth + 1))
						{
							// We can't guarantee that nsw/nuw hold after simplifying the operand.
							inst.DropPoisonGeneratingFlags();
							return inst;
						}
					}
				}
				ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
			}
		case .LShr:
			APInt sa = default;
			if (Match(inst.GetOperand(1), m_APInt(ref sa)))
			{
				uint64 shiftAmt = sa.LimitedValue((uint64)(bitWidth - 1));

				// Do not simplify if lshr is part of funnel-shift pattern
				if (inst.HasOneUse)
				{
					let inst2 = inst.UserBack as Instruction;
					if ((inst2 != null) && (inst2.mOpcode == .Or))
					{
						let fShiftArgs = scope List<Value>();
						if (let iid = ConvertOrOfShiftsToFunnelShift(inst2, fShiftArgs))
						{
							if (((iid == .Fshl) || (iid == .Fshr)) && (fShiftArgs[0] == fShiftArgs[1]))
							{
								ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
								break;
							}
						}
					}
				}

				// If we are just demanding the shifted sign bit and below, then this can
				// be treated as an ASHR in disguise.
				if (((uint64)demandedMask.CountLeadingZeros()) >= shiftAmt)
				{
					// If we only want bits that already match the signbit then we don't
					// need to shift.
					int numHiDemandedBits = bitWidth - demandedMask.CountTrailingZeros();
					int signBits = ComputeNumSignBits(inst.GetOperand(0), q.mContext, depth + 1);
					if (signBits >= numHiDemandedBits)
						return inst.GetOperand(0);

					// If we can pre-shift a left-shifted constant to the right without
					// losing any low bits (we already know we don't demand the high bits),
					// then eliminate the right-shift:
					// (C << X) >> RightShiftAmtC --> (C >> RightShiftAmtC) << X
					Value x = null;
					Constant c = null;
					if (Match(inst.GetOperand(0), m_Shl(m_ImmConstant(ref c), m_Value(ref x))))
					{
						let rightShiftAmtC = ConstantInt.Get(vTy, shiftAmt);
						let newC = ConstantFolding.ConstantFoldBinaryOpOperands(.LShr, c, rightShiftAmtC, mLayout);
						if (ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, newC, rightShiftAmtC, mLayout) == c)
						{
							let shl = Instruction.CreateShl(newC, x);
							return InsertNewInstWith(shl, inst);
						}
					}

					APInt factor = default;
					if (Match(inst.GetOperand(0), m_OneUse(m_Mul(m_Value(ref x), m_APInt(ref factor)))) &&
						(((uint64)factor.CountTrailingZeros()) >= shiftAmt))
					{
						let mul = Instruction.CreateMul(x, ConstantInt.Get(x.mType, factor.LShr((int)shiftAmt)));
						return InsertNewInstWith(mul, inst);
					}
				}

				// Unsigned shift right.
				let demandedMaskIn = demandedMask.Shl((int)shiftAmt);
				if (SimplifyDemandedBits(inst, 0, demandedMaskIn, ref known, q, depth + 1))
				{
					// exact flag may not longer hold.
					inst.DropPoisonGeneratingFlags();
					return inst;
				}
				known >>= ((int)shiftAmt);
				if (shiftAmt != 0)
					known.mZero.SetHighBits((int)shiftAmt);
				// high bits known zero.
				break;
			}
			if (let v = SimplifyShiftSelectingPackedElement(inst, demandedMask, this, depth))
				return v;

			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		case .AShr:
			int signBits = ComputeNumSignBits(inst.GetOperand(0), q.mContext, depth + 1);

			// If we only want bits that already match the signbit then we don't need
			// to shift.
			int numHiDemandedBits = bitWidth - demandedMask.CountTrailingZeros();
			if (signBits >= numHiDemandedBits)
				return inst.GetOperand(0);

			// If this is an arithmetic shift right and only the low-bit is set, we can
			// always convert this into a logical shr, even if the shift amount is
			// variable.  The low bit of the shift cannot be an input sign bit unless
			// the shift amount is >= the size of the datatype, which is undefined.
			if (demandedMask.IsOne)
			{
				// Perform the logical shift right.
				let newVal = Instruction.CreateLShr(inst.GetOperand(0), inst.GetOperand(1), inst.Name);
				return InsertNewInstWith(newVal, inst);
			}

			APInt sa = default;
			if (Match(inst.GetOperand(1), m_APInt(ref sa)))
			{
				int shiftAmt = (int)sa.LimitedValue((uint64)(bitWidth - 1));

				// Signed shift right.
				var demandedMaskIn = demandedMask.Shl(shiftAmt);
				// If any of the bits being shifted in are demanded, then we should set
				// the sign bit as demanded.
				bool shiftedInBitsDemanded = demandedMask.CountLeadingZeros() < shiftAmt;
				if (shiftedInBitsDemanded)
					demandedMaskIn.SetSignBit();
				if (SimplifyDemandedBits(inst, 0, demandedMaskIn, ref known, q, depth + 1))
				{
					// exact flag may not longer hold.
					inst.DropPoisonGeneratingFlags();
					return inst;
				}

				// If the input sign bit is known to be zero, or if none of the shifted in
				// bits are demanded, turn this into an unsigned shift right.
				if (known.mZero[bitWidth - 1] || !shiftedInBitsDemanded)
				{
					let lShr = Instruction.CreateLShr(inst.GetOperand(0), inst.GetOperand(1));
					lShr.SetIsExact(inst.IsExact);
					lShr.TakeName(inst);
					return InsertNewInstWith(lShr, inst);
				}

				known = KnownBits.AShr(known, KnownBits.MakeConstant(APInt(bitWidth, (uint64)shiftAmt)), shiftAmt != 0, inst.IsExact);
			}
			else
				ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		case .UDiv:
			// UDiv doesn't demand low bits that are zero in the divisor.
			APInt sa = default;
			if (Match(inst.GetOperand(1), m_APInt(ref sa)))
			{
				// TODO: Take the demanded mask of the result into account.
				int rhsTrailingZeros = sa.CountTrailingZeros();
				let demandedMaskIn = APInt.HighBitsSet(bitWidth, bitWidth - rhsTrailingZeros);
				if (SimplifyDemandedBits(inst, 0, demandedMaskIn, ref lhsKnown, q, depth + 1))
				{
					// We can't guarantee that "exact" is still true after changing the
					// the dividend.
					inst.DropPoisonGeneratingFlags();
					return inst;
				}

				known = KnownBits.UDiv(lhsKnown, KnownBits.MakeConstant(sa), inst.IsExact);
			}
			else
				ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		case .SRem:
			APInt rem = default;
			if (Match(inst.GetOperand(1), m_APInt(ref rem)) && rem.IsPowerOf2)
			{
				if (demandedMask.ULt(rem))
				{
					// srem won't affect demanded bits
					return inst.GetOperand(0);
				}

				let lowBits = rem - APInt(rem.Width, 1);
				let mask2 = lowBits | APInt.SignedMin(bitWidth);
				if (SimplifyDemandedBits(inst, 0, mask2, ref lhsKnown, q, depth + 1))
					return inst;
				known = KnownBits.SRem(lhsKnown, KnownBits.MakeConstant(rem));
				break;
			}

			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		case .Call:
			bool knownBitsComputed = false;
			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				case .Abs:
					if (demandedMask.IsValue(1))
						return ii.GetOperand(0);
				case .Ctpop:
					// Checking if the number of clear bits is odd (parity)? If the type has
					// an even number of bits, that's the same as checking if the number of
					// set bits is odd, so we can eliminate the 'not' op.
					Value x = null;
					if (demandedMask.IsValue(1) && ((vTy.ScalarSizeInBits % 2) == 0) && Match(ii.GetOperand(0), m_Not(m_Value(ref x))))
					{
						let ctpop = Intrinsic.Get(IntrinsicID.Ctpop).Declare(ii.Module, params scope IRType[](vTy));
						return InsertNewInstWith(CallBase.Create(ctpop, scope Value[](x)), inst);
					}
				case .Bswap:
					// If the only bits demanded come from one byte of the bswap result,
					// just shift the input byte into position to eliminate the bswap.
					int nlz = demandedMask.CountLeadingZeros();
					int ntz = demandedMask.CountTrailingZeros();

					// Round NTZ down to the next byte.  If we have 11 trailing zeros, then
					// we need all the bits down to bit 8.  Likewise, round NLZ.  If we
					// have 14 leading zeros, round to 8.
					nlz = nlz & ~7;
					ntz = ntz & ~7;
					// If we need exactly one byte, we can do this transformation.
					if (((bitWidth - nlz) - ntz) == 8)
					{
						// Replace this with either a left or right shift to get the byte into
						// the right place.
						Instruction newVal = null;
						if (nlz > ntz)
							newVal = Instruction.CreateLShr(ii.GetOperand(0), ConstantInt.Get(vTy, (uint64)(nlz - ntz)));
						else
							newVal = Instruction.CreateShl(ii.GetOperand(0), ConstantInt.Get(vTy, (uint64)(ntz - nlz)));
						newVal.TakeName(inst);
						return InsertNewInstWith(newVal, inst);
					}
				case .Ptrmask:
					int maskWidth = inst.GetOperand(1).mType.ScalarSizeInBits;
					rhsKnown = KnownBits(maskWidth);
					// If either the LHS or the RHS are Zero, the result is zero.
					if (SimplifyDemandedBits(inst, 0, demandedMask, ref lhsKnown, q, depth + 1) ||
						SimplifyDemandedBits(inst, 1, (demandedMask & (~lhsKnown.mZero)).ZExtOrTrunc(maskWidth), ref rhsKnown, q, depth + 1))
						return inst;

					// TODO: Should be 1-extend
					rhsKnown = rhsKnown.AnyExtOrTrunc(bitWidth);

					known = lhsKnown & rhsKnown;
					knownBitsComputed = true;

					// If the client is only demanding bits we know to be zero, return
					// `llvm.ptrmask(p, 0)`. We can't return `null` here due to pointer
					// provenance, but making the mask zero will be easily optimizable in
					// the backend.
					if (demandedMask.IsSubsetOf(known.mZero) && !Match(inst.GetOperand(1), m_Zero()))
						return ReplaceOperand(inst, 1, Constant.NullValue(inst.GetOperand(1).mType));

					// Mask in demanded space does nothing.
					// NOTE: We may have attributes associated with the return value of the
					// llvm.ptrmask intrinsic that will be lost when we just return the
					// operand. We should try to preserve them.
					if (demandedMask.IsSubsetOf(rhsKnown.mOne | lhsKnown.mZero))
						return inst.GetOperand(0);

					// If the RHS is a constant, see if we can simplify it.
					if (ShrinkDemandedConstant(inst, 1, (demandedMask & (~lhsKnown.mZero)).ZExtOrTrunc(maskWidth)))
						return inst;

					// Combine:
					// (ptrmask (getelementptr i8, ptr p, imm i), imm mask)
					//   -> (ptrmask (getelementptr i8, ptr p, imm (i & mask)), imm mask)
					// where only the low bits known to be zero in the pointer are changed
					Value innerPtr = null;
					uint64 gepIndex = 0;
					uint64 ptrMaskImmediate = 0;
					if (Match(inst, m_Intrinsic(.Ptrmask, m_PtrAdd(m_Value(ref innerPtr), m_ConstantInt(ref gepIndex)),
						m_ConstantInt(ref ptrMaskImmediate))))
					{
						lhsKnown = ComputeKnownBits(innerPtr, inst, depth + 1);
						if (!lhsKnown.IsZero)
						{
							int trailingZeros = lhsKnown.CountMinTrailingZeros;
							uint64 pointerAlignBits = (((uint64)1) << trailingZeros) - 1;

							uint64 highBitsGEPIndex = gepIndex & (~pointerAlignBits);
							uint64 maskedLowBitsGEPIndex = (gepIndex & pointerAlignBits) & ptrMaskImmediate;

							uint64 maskedGEPIndex = highBitsGEPIndex | maskedLowBitsGEPIndex;

							if (maskedGEPIndex != gepIndex)
							{
								let gep = (User)ii.GetOperand(0);
								mBuilder.SetInsertPoint(inst);
								let gepIndexType = mLayout.GetIndexType(gep.GetOperand(0).mType);
								let maskedGEP = mBuilder.CreateGEP(gep.GEPSourceType, innerPtr,
									scope Value[](ConstantInt.Get(gepIndexType, maskedGEPIndex)), gep.Name, gep.IsInBounds ? .InBounds : .None);

								ReplaceOperand(inst, 0, maskedGEP);
								return inst;
							}
						}
					}
				case .Fshr, .Fshl:
					APInt sa = default;
					if (!Match(inst.GetOperand(2), m_APInt(ref sa)))
						break;

					// Normalize to funnel shift left. APInt shifts of BitWidth are well-
					// defined, so no need to special-case zero shifts here.
					uint64 shiftAmt = sa.URem((uint64)bitWidth);
					if (ii.IntrinsicID == .Fshr)
						shiftAmt = ((uint64)bitWidth) - shiftAmt;

					let demandedMaskLHS = demandedMask.LShr((int)shiftAmt);
					let demandedMaskRHS = demandedMask.Shl((int)(((uint64)bitWidth) - shiftAmt));
					if (inst.GetOperand(0) != inst.GetOperand(1))
					{
						if (SimplifyDemandedBits(inst, 0, demandedMaskLHS, ref lhsKnown, q, depth + 1) ||
							SimplifyDemandedBits(inst, 1, demandedMaskRHS, ref rhsKnown, q, depth + 1))
						{
							// Range attribute or metadata may no longer hold.
							inst.DropPoisonGeneratingAnnotations();
							return inst;
						}
					}
					else
					{
						// fshl is a rotate
						// Avoid converting rotate into funnel shift.
						// Only simplify if one operand is constant.
						lhsKnown = ComputeKnownBits(inst.GetOperand(0), inst, depth + 1);
						if (demandedMaskLHS.IsSubsetOf(lhsKnown.mZero | lhsKnown.mOne) && !Match(inst.GetOperand(0), m_SpecificInt(lhsKnown.mOne)))
						{
							ReplaceOperand(inst, 0, Constant.IntegerValue(vTy, lhsKnown.mOne));
							return inst;
						}

						rhsKnown = ComputeKnownBits(inst.GetOperand(1), inst, depth + 1);
						if (demandedMaskRHS.IsSubsetOf(rhsKnown.mZero | rhsKnown.mOne) && !Match(inst.GetOperand(1), m_SpecificInt(rhsKnown.mOne)))
						{
							ReplaceOperand(inst, 1, Constant.IntegerValue(vTy, rhsKnown.mOne));
							return inst;
						}
					}

					lhsKnown <<= ((int)shiftAmt);
					rhsKnown >>= ((int)(((uint64)bitWidth) - shiftAmt));
					known = lhsKnown.UnionWith(rhsKnown);
					knownBitsComputed = true;
				case .Umax:
					// UMax(A, C) == A if ...
					// The lowest non-zero bit of DemandMask is higher than the highest
					// non-zero bit of C.
					APInt c = default;
					int ctz = demandedMask.CountTrailingZeros();
					if (Match(ii.GetOperand(1), m_APInt(ref c)) && (ctz >= c.ActiveBits))
						return ii.GetOperand(0);
				case .Umin:
					// UMin(A, C) == A if ...
					// The lowest non-zero bit of DemandMask is higher than the highest
					// non-one bit of C.
					// This comes from using DeMorgans on the above umax example.
					APInt c = default;
					int ctz = demandedMask.CountTrailingZeros();
					if (Match(ii.GetOperand(1), m_APInt(ref c)) && (ctz >= (c.Width - c.CountLeadingOnes())))
						return ii.GetOperand(0);
				default:
					// Handle target specific intrinsics
					Value v = null;
					if ((mTarget != null) && mTarget.SimplifyDemandedUseBitsIntrinsic(this, ii, demandedMask, ref known, ref knownBitsComputed, out v))
						return v;
				}
			}

			if (!knownBitsComputed)
				ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		default:
			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);
		}

		if (inst.mType.IsPointer)
		{
			let alignment = inst.GetPointerAlignment(mLayout);
			known.mZero.SetLowBits(MathExtras.Log2(alignment));
		}

		// If the client is only demanding bits that we know, return the known
		// constant. We can't directly simplify pointers as a constant because of
		// pointer provenance.
		// TODO: We could return `(inttoptr const)` for pointers.
		if (!inst.mType.IsPointer && demandedMask.IsSubsetOf(known.mZero | known.mOne))
			return Constant.IntegerValue(vTy, known.mOne);

		return null;
	}

	/// Helper routine of SimplifyDemandedUseBits. It computes Known
	/// bits. It also tries to handle simplifications that can be done based on
	/// DemandedMask, but without modifying the Instruction.
	public Value SimplifyMultipleUseDemandedBits(Instruction inst, APInt demandedMask, ref KnownBits known, SimplifyQuery q, int depth = 0)
	{
		int bitWidth = demandedMask.Width;
		let iTy = inst.mType;

		var lhsKnown = KnownBits(bitWidth);
		var rhsKnown = KnownBits(bitWidth);

		// Despite the fact that we can't simplify this instruction in all User's
		// context, we can at least compute the known bits, and we can
		// do simplifications that apply to *just* the one user if we know that
		// this instruction has a simpler value in that context.
		switch (inst.mOpcode)
		{
		case .And:
			ValueTracking.ComputeKnownBits(inst.GetOperand(1), ref rhsKnown, q, depth + 1);
			ValueTracking.ComputeKnownBits(inst.GetOperand(0), ref lhsKnown, q, depth + 1);
			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);
			ComputeKnownBitsFromContext(inst, ref known, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(iTy, known.mOne);

			// If all of the demanded bits are known 1 on one side, return the other.
			// These bits cannot contribute to the result of the 'and' in this context.
			if (demandedMask.IsSubsetOf(lhsKnown.mZero | rhsKnown.mOne))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(rhsKnown.mZero | lhsKnown.mOne))
				return inst.GetOperand(1);
		case .Or:
			ValueTracking.ComputeKnownBits(inst.GetOperand(1), ref rhsKnown, q, depth + 1);
			ValueTracking.ComputeKnownBits(inst.GetOperand(0), ref lhsKnown, q, depth + 1);
			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);
			ComputeKnownBitsFromContext(inst, ref known, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(iTy, known.mOne);

			// We can simplify (X|Y) -> X or Y in the user's context if we know that
			// only bits from X or Y are demanded.
			// If all of the demanded bits are known zero on one side, return the other.
			// These bits cannot contribute to the result of the 'or' in this context.
			if (demandedMask.IsSubsetOf(lhsKnown.mOne | rhsKnown.mZero))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(rhsKnown.mOne | lhsKnown.mZero))
				return inst.GetOperand(1);
		case .Xor:
			ValueTracking.ComputeKnownBits(inst.GetOperand(1), ref rhsKnown, q, depth + 1);
			ValueTracking.ComputeKnownBits(inst.GetOperand(0), ref lhsKnown, q, depth + 1);
			known = AnalyzeKnownBitsFromAndXorOr((User)inst, lhsKnown, rhsKnown, q, depth);
			ComputeKnownBitsFromContext(inst, ref known, q, depth);

			// If the client is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(iTy, known.mOne);

			// We can simplify (X^Y) -> X or Y in the user's context if we know that
			// only bits from X or Y are demanded.
			// If all of the demanded bits are known zero on one side, return the other.
			if (demandedMask.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);
			if (demandedMask.IsSubsetOf(lhsKnown.mZero))
				return inst.GetOperand(1);
		case .Add:
			int nlz = demandedMask.CountLeadingZeros();
			let demandedFromOps = APInt.LowBitsSet(bitWidth, bitWidth - nlz);

			// If an operand adds zeros to every bit below the highest demanded bit,
			// that operand doesn't change the result. Return the other side.
			ValueTracking.ComputeKnownBits(inst.GetOperand(1), ref rhsKnown, q, depth + 1);
			if (demandedFromOps.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);

			ValueTracking.ComputeKnownBits(inst.GetOperand(0), ref lhsKnown, q, depth + 1);
			if (demandedFromOps.IsSubsetOf(lhsKnown.mZero))
				return inst.GetOperand(1);

			bool nsw = ((User)inst).HasNoSignedWrap;
			bool nuw = ((User)inst).HasNoUnsignedWrap;
			known = KnownBits.Add(lhsKnown, rhsKnown, nsw, nuw);
			ComputeKnownBitsFromContext(inst, ref known, q, depth);
		case .Sub:
			int nlz = demandedMask.CountLeadingZeros();
			let demandedFromOps = APInt.LowBitsSet(bitWidth, bitWidth - nlz);

			// If an operand subtracts zeros from every bit below the highest demanded
			// bit, that operand doesn't change the result. Return the other side.
			ValueTracking.ComputeKnownBits(inst.GetOperand(1), ref rhsKnown, q, depth + 1);
			if (demandedFromOps.IsSubsetOf(rhsKnown.mZero))
				return inst.GetOperand(0);

			bool nsw = ((User)inst).HasNoSignedWrap;
			bool nuw = ((User)inst).HasNoUnsignedWrap;
			ValueTracking.ComputeKnownBits(inst.GetOperand(0), ref lhsKnown, q, depth + 1);
			known = KnownBits.Sub(lhsKnown, rhsKnown, nsw, nuw);
			ComputeKnownBitsFromContext(inst, ref known, q, depth);
		case .AShr:
			// Compute the Known bits to simplify things downstream.
			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);

			// If this user is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(iTy, known.mOne);

			// If the right shift operand 0 is a result of a left shift by the same
			// amount, this is probably a zero/sign extension, which may be unnecessary,
			// if we do not demand any of the new sign bits. So, return the original
			// operand instead.
			APInt shiftRC = default;
			APInt shiftLC = default;
			Value x = null;
			int bitWidth = demandedMask.Width;
			if (Match(inst, m_AShr(m_Shl(m_Value(ref x), m_APInt(ref shiftLC)), m_APInt(ref shiftRC))) && (shiftLC == shiftRC) &&
				shiftLC.ULt((uint64)bitWidth) && demandedMask.IsSubsetOf(APInt.LowBitsSet(bitWidth, (int)(((uint64)bitWidth) - shiftRC.ZExtValue))))
				return x;
		default:
			// Compute the Known bits to simplify things downstream.
			ValueTracking.ComputeKnownBits(inst, ref known, q, depth);

			// If this user is only demanding bits that we know, return the known
			// constant.
			if (demandedMask.IsSubsetOf(known.mZero | known.mOne))
				return Constant.IntegerValue(iTy, known.mOne);
		}

		return null;
	}

	/// Helper routine of SimplifyDemandedUseBits. It tries to simplify
	/// "E1 = (X lsr C1) << C2", where the C1 and C2 are constant, into
	/// "E2 = X << (C2 - C1)" or "E2 = X >> (C1 - C2)", depending on the sign
	/// of "C2-C1".
	///
	/// Suppose E1 and E2 are generally different in bits S={bm, bm+1,
	/// ..., bn}, without considering the specific value X is holding.
	/// This transformation is legal iff one of following conditions is hold:
	///  1) All the bit in S are 0, in this case E1 == E2.
	///  2) We don't care those bits in S, per the input DemandedMask.
	///  3) Combination of 1) and 2). Some bits in S are 0, and we don't care the
	///     rest bits.
	///
	/// Currently we only test condition 2).
	///
	/// As with SimplifyDemandedUseBits, it returns NULL if the simplification was
	/// not successful.
	public Value SimplifyShrShlDemandedBits(Instruction shr, APInt shrOp1, Instruction shl, APInt shlOp1, APInt demandedMask, ref KnownBits known)
	{
		if (shlOp1.IsZero || shrOp1.IsZero)
			return null;

		// No-op.
		let varX = shr.GetOperand(0);
		let ty = varX.mType;
		int bitWidth = ty.ScalarSizeInBits;
		if (shlOp1.UGe((uint64)bitWidth) || shrOp1.UGe((uint64)bitWidth))
			return null;

		// Undef.
		int shlAmt = (int)shlOp1.ZExtValue;
		int shrAmt = (int)shrOp1.ZExtValue;

		known.mOne.ClearAllBits();
		known.mZero.SetLowBits(shlAmt - 1);
		known.mZero &= demandedMask;

		var bitMask1 = APInt.AllOnes(bitWidth);
		var bitMask2 = APInt.AllOnes(bitWidth);

		bool isLshr = shr.mOpcode == .LShr;
		bitMask1 = isLshr ? bitMask1.LShr(shrAmt).Shl(shlAmt) : bitMask1.AShr(shrAmt).Shl(shlAmt);

		if (shrAmt <= shlAmt)
			bitMask2 = bitMask2.Shl(shlAmt - shrAmt);
		else
			bitMask2 = isLshr ? bitMask2.LShr(shrAmt - shlAmt) : bitMask2.AShr(shrAmt - shlAmt);

		// Check if condition-2 (see the comment to this function) is satified.
		if ((bitMask1 & demandedMask) == (bitMask2 & demandedMask))
		{
			if (shrAmt == shlAmt)
				return varX;

			if (!shr.HasOneUse)
				return null;

			Instruction new_ = null;
			if (shrAmt < shlAmt)
			{
				let amt = ConstantInt.Get(varX.mType, (uint64)(shlAmt - shrAmt));
				new_ = Instruction.CreateShl(varX, amt);
				let orig = shl;
				new_.SetHasNoSignedWrap(orig.HasNoSignedWrap);
				new_.SetHasNoUnsignedWrap(orig.HasNoUnsignedWrap);
			}
			else
			{
				let amt = ConstantInt.Get(varX.mType, (uint64)(shrAmt - shlAmt));
				new_ = isLshr ? Instruction.CreateLShr(varX, amt) : Instruction.CreateAShr(varX, amt);
				if (shr.IsExact)
					new_.SetIsExact(true);
			}

			return InsertNewInstWith(new_, shl);
		}

		return null;
	}

	/// The specified value produces a vector with any number of elements.
	/// This method analyzes which elements of the operand are poison and
	/// returns that information in PoisonElts.
	///
	/// DemandedElts contains the set of elements that are actually used by the
	/// caller, and by default (AllowMultipleUsers equals false) the value is
	/// simplified only if it has a single caller. If AllowMultipleUsers is set
	/// to true, DemandedElts refers to the union of sets of elements that are
	/// used by all callers.
	///
	/// If the information about demanded elements can be used to simplify the
	/// operation, the operation is simplified, then the resultant value is
	/// returned.  This returns null if no change was made.
	public Value SimplifyDemandedVectorElts(Value v, APInt demandedElts, ref APInt poisonElts, int depth = 0, bool allowMultipleUsers = false)
	{
		var demandedElts;
		// Cannot analyze scalable type. The number of vector elements is not a
		// compile-time constant.
		if (v.mType.IsScalableVector)
			return null;

		int vWidth = (int)v.mType.NumElements;
		let eltMask = APInt.AllOnes(vWidth);

		if (Match(v, m_Poison()))
		{
			// If the entire vector is poison, just return this info.
			poisonElts = eltMask;
			return null;
		}

		if (demandedElts.IsZero)
		{
			// If nothing is demanded, provide poison.
			poisonElts = eltMask;
			return PoisonValue.Get(v.mType);
		}

		poisonElts = APInt(vWidth, 0);

		if (let c = v as Constant)
		{
			// Check if this is identity. If so, return 0 since we are not simplifying
			// anything.
			if (demandedElts.IsAllOnes)
				return null;

			let eltTy = v.mType.ElementType;
			let poison = PoisonValue.Get(eltTy);
			let elts = scope List<Constant>();
			for (int i = 0; i != vWidth; i++)
			{
				if (!demandedElts[i])
				{
					// If not demanded, set to poison.
					elts.Add(poison);
					poisonElts.SetBit(i);
					continue;
				}

				let elt = c.GetAggregateElement(i);
				if (elt == null)
					return null;

				elts.Add(elt);
				if (elt is PoisonValue)
				{
					// Already poison.
					poisonElts.SetBit(i);
				}
			}

			// If we changed the constant, return it.
			let newCV = ConstantAggregate.Get(elts);
			return (newCV != c) ? newCV : null;
		}

		// Limit search depth.
		if (depth == 10)
			return null;

		if (!allowMultipleUsers)
		{
			// If multiple users are using the root value, proceed with
			// simplification conservatively assuming that all elements
			// are needed.
			if (!v.HasOneUse)
			{
				// Quit if we find multiple users of a non-root value though.
				// They'll be handled when it's their turn to be visited by
				// the main instcombine process.
				if (depth != 0)
				{
					// TODO: Just compute the PoisonElts information recursively.
					return null;
				}

				// Conservatively assume that all elements are needed.
				demandedElts = eltMask;
			}
		}

		let inst = v as Instruction;
		if (inst == null)
			return null;

		// Only analyze instructions.
		bool madeChange = false;
		void SimplifyAndSetOp(Instruction inst2, int opNum, in APInt demanded, ref APInt undef)
		{
			let ii = AsIntrinsicInst(inst2);
			let op = (ii != null) ? ii.GetOperand(opNum) : inst2.GetOperand(opNum);
			if (let v = SimplifyDemandedVectorElts(op, demanded, ref undef, depth + 1))
			{
				ReplaceOperand(inst2, opNum, v);
				madeChange = true;
			}
		}

		var poisonElts2 = APInt(vWidth, 0);
		var poisonElts3 = APInt(vWidth, 0);
		switch (inst.mOpcode)
		{
		case .GetElementPtr:
			// The LangRef requires that struct geps have all constant indices.  As
			// such, we can't convert any operand to partial undef.
			bool MayIndexStructType(GetElementPtrInst gep)
			{
				for (var inst = GepTypeBegin(gep), var e = GepTypeEnd(gep); inst != e; inst++)
				{
					if (inst.IsStruct)
						return true;
				}
				return false;
			}
			if (MayIndexStructType((GetElementPtrInst)inst))
				break;

			// Conservatively track the demanded elements back through any vector
			// operands we may have.  We know there must be at least one, or we
			// wouldn't have a vector result to get here. Note that we intentionally
			// merge the undef bits here since gepping with either an poison base or
			// index results in poison.
			for (int i = 0; i < inst.NumOperands; i++)
			{
				if ((i == 0) ? Match(inst.GetOperand(i), m_Undef()) : Match(inst.GetOperand(i), m_Poison()))
				{
					// If the entire vector is undefined, just return this info.
					poisonElts = eltMask;
					return null;
				}
				if (inst.GetOperand(i).mType.IsVector)
				{
					var poisonEltsOp = APInt(vWidth, 0);
					SimplifyAndSetOp(inst, i, demandedElts, ref poisonEltsOp);
					// gep(x, undef) is not undef, so skip considering idx ops here
					// Note that we could propagate poison, but we can't distinguish between
					// undef & poison bits ATM
					if (i == 0)
						poisonElts |= poisonEltsOp;
				}
			}
		case .InsertElement:
			// If this is a variable index, we don't know which element it overwrites.
			// demand exactly the same input as we produce.
			let idx = inst.GetOperand(2) as ConstantInt;
			if (idx == null)
			{
				// Note that we can't propagate undef elt info, because we don't know
				// which elt is getting updated.
				SimplifyAndSetOp(inst, 0, demandedElts, ref poisonElts2);
				break;
			}

			// The element inserted overwrites whatever was there, so the input demanded
			// set is simpler than the output set.
			int idxNo = (int)idx.ZExtValue;
			var preInsertDemandedElts = demandedElts;
			if (idxNo < vWidth)
				preInsertDemandedElts.ClearBit(idxNo);

			// If we only demand the element that is being inserted and that element
			// was extracted from the same index in another vector with the same type,
			// replace this insert with that other vector.
			// Note: This is attempted before the call to simplifyAndSetOp because that
			//       may change PoisonElts to a value that does not match with Vec.
			Value vec = null;
			if (preInsertDemandedElts.IsValue(0) && Match(inst.GetOperand(1), m_ExtractElt(m_Value(ref vec), m_SpecificInt((uint64)idxNo))) &&
				(vec.mType == inst.mType))
				return vec;

			SimplifyAndSetOp(inst, 0, preInsertDemandedElts, ref poisonElts);

			// If this is inserting an element that isn't demanded, remove this
			// insertelement.
			if ((idxNo >= vWidth) || (!demandedElts[idxNo]))
			{
				mWorklist.Push(inst);
				return inst.GetOperand(0);
			}

			// The inserted element is defined.
			poisonElts.ClearBit(idxNo);
		case .ShuffleVector:
			let shuffle = (ShuffleVectorInst)inst;
			int opWidth = (int)shuffle.GetOperand(0).mType.NumElements;
			// Handle trivial case of a splat. Only check the first element of LHS
			// operand.
			if (AllOf(shuffle.mMask, scope (elt) => elt == 0) && demandedElts.IsAllOnes)
			{
				if (!(inst.GetOperand(1) is PoisonValue))
				{
					inst.SetOperand(1, PoisonValue.Get(inst.GetOperand(1).mType));
					madeChange = true;
				}
				let leftDemanded = APInt(opWidth, 1);
				var lhsPoisonElts = APInt(opWidth, 0);
				SimplifyAndSetOp(inst, 0, leftDemanded, ref lhsPoisonElts);
				if (lhsPoisonElts[0])
					poisonElts = eltMask;
				else
					poisonElts.ClearAllBits();
				break;
			}

			var leftDemanded = APInt(opWidth, 0);
			var rightDemanded = APInt(opWidth, 0);
			for (int i = 0; i < vWidth; i++)
			{
				if (demandedElts[i])
				{
					int maskVal = shuffle.mMask[i];
					if (maskVal != (-1))
					{
						if (maskVal < opWidth)
							leftDemanded.SetBit(maskVal);
						else
							rightDemanded.SetBit(maskVal - opWidth);
					}
				}
			}

			var lhsPoisonElts = APInt(opWidth, 0);
			SimplifyAndSetOp(inst, 0, leftDemanded, ref lhsPoisonElts);

			var rhsPoisonElts = APInt(opWidth, 0);
			SimplifyAndSetOp(inst, 1, rightDemanded, ref rhsPoisonElts);

			// If this shuffle does not change the vector length and the elements
			// demanded by this shuffle are an identity mask, then this shuffle is
			// unnecessary.
			//
			// We are assuming canonical form for the mask, so the source vector is
			// operand 0 and operand 1 is not used.
			//
			// Note that if an element is demanded and this shuffle mask is undefined
			// for that element, then the shuffle is not considered an identity
			// operation. The shuffle prevents poison from the operand vector from
			// leaking to the result by replacing poison with an undefined value.
			if (vWidth == opWidth)
			{
				bool isIdentityShuffle = true;
				for (int i = 0; i < vWidth; i++)
				{
					int maskVal = shuffle.mMask[i];
					if (demandedElts[i] && (i != maskVal))
					{
						isIdentityShuffle = false;
						break;
					}
				}
				if (isIdentityShuffle)
					return shuffle.GetOperand(0);
			}

			bool newPoisonElts = false;
			int lhsIdx = -1;
			int lhsValIdx = -1;
			int rhsIdx = -1;
			int rhsValIdx = -1;
			bool lhsUniform = true;
			bool rhsUniform = true;
			for (int i = 0; i < vWidth; i++)
			{
				int maskVal = shuffle.mMask[i];
				if (maskVal == (-1))
					poisonElts.SetBit(i);
				else if (!demandedElts[i])
				{
					newPoisonElts = true;
					poisonElts.SetBit(i);
				}
				else if (maskVal < opWidth)
				{
					if (lhsPoisonElts[maskVal])
					{
						newPoisonElts = true;
						poisonElts.SetBit(i);
					}
					else
					{
						lhsIdx = (lhsIdx == (-1)) ? i : opWidth;
						lhsValIdx = (lhsValIdx == (-1)) ? maskVal : opWidth;
						lhsUniform = lhsUniform && (maskVal == i);
					}
				}
				else
				{
					if (rhsPoisonElts[maskVal - opWidth])
					{
						newPoisonElts = true;
						poisonElts.SetBit(i);
					}
					else
					{
						rhsIdx = (rhsIdx == (-1)) ? i : opWidth;
						rhsValIdx = (rhsValIdx == (-1)) ? maskVal - opWidth : opWidth;
						rhsUniform = rhsUniform && ((maskVal - opWidth) == i);
					}
				}
			}

			// Try to transform shuffle with constant vector and single element from
			// this constant vector to single insertelement instruction.
			// shufflevector V, C, <v1, v2, .., ci, .., vm> ->
			// insertelement V, C[ci], ci-n
			if (opWidth == ((int)shuffle.mType.NumElements))
			{
				Value op = null;
				Constant value_ = null;
				int idx = -1;

				// Find constant vector with the single element in shuffle (LHS or RHS).
				if ((lhsIdx < opWidth) && rhsUniform)
				{
					if (let cv = AsConstantVector(shuffle.GetOperand(0)))
					{
						op = shuffle.GetOperand(1);
						value_ = cv.GetOperand(lhsValIdx);
						idx = lhsIdx;
					}
				}
				if ((rhsIdx < opWidth) && lhsUniform)
				{
					if (let cv = AsConstantVector(shuffle.GetOperand(1)))
					{
						op = shuffle.GetOperand(0);
						value_ = cv.GetOperand(rhsValIdx);
						idx = rhsIdx;
					}
				}
				// Found constant vector with single element - convert to insertelement.
				if ((op != null) && (value_ != null))
				{
					let new_ = Instruction.CreateInsertElement(op, value_, ConstantInt.Get(inst.Context.Int64Type, (uint64)idx), shuffle.Name);
					InsertNewInstWith(new_, shuffle);
					return new_;
				}
			}
			if (newPoisonElts)
			{
				// Add additional discovered undefs.
				let elts = scope List<int32>();
				for (int i = 0; i < vWidth; i++)
				{
					if (poisonElts[i])
						elts.Add(-1);
					else
						elts.Add(shuffle.mMask[i]);
				}
				shuffle.SetMask(elts);
				madeChange = true;
			}
		case .Select:
			// If this is a vector select, try to transform the select condition based
			// on the current demanded elements.
			let sel = inst;
			if (sel.GetOperand(0).mType.IsVector)
			{
				// TODO: We are not doing anything with PoisonElts based on this call.
				// It is overwritten below based on the other select operands. If an
				// element of the select condition is known undef, then we are free to
				// choose the output value from either arm of the select. If we know that
				// one of those values is undef, then the output can be undef.
				SimplifyAndSetOp(inst, 0, demandedElts, ref poisonElts);
			}

			// Next, see if we can transform the arms of the select.
			var demandedLHS = demandedElts;
			var demandedRHS = demandedElts;
			if (let cv = AsConstantVector(sel.GetOperand(0)))
			{
				for (int i = 0; i < vWidth; i++)
				{
					let cElt = cv.GetAggregateElement(i);

					// isNullValue() always returns false when called on a ConstantExpr.
					if (cElt.IsNullValue)
						demandedLHS.ClearBit(i);
					else if (cElt.IsOneValue)
						demandedRHS.ClearBit(i);
				}
			}

			SimplifyAndSetOp(inst, 1, demandedLHS, ref poisonElts2);
			SimplifyAndSetOp(inst, 2, demandedRHS, ref poisonElts3);

			// Output elements are undefined if the element from each arm is undefined.
			// TODO: This can be improved. See comment in select condition handling.
			poisonElts = poisonElts2 & poisonElts3;
		case .BitCast:
			// Vector->vector casts only.
			let vTy = inst.GetOperand(0).mType.AsVector;
			if (vTy == null)
				break;
			int inVWidth = (int)vTy.NumElements;
			var inputDemandedElts = APInt(inVWidth, 0);
			poisonElts2 = APInt(inVWidth, 0);
			int ratio = 0;

			if (vWidth == inVWidth)
			{
				// If we are converting from <4 x i32> -> <4 x f32>, we demand the same
				// elements as are demanded of us.
				ratio = 1;
				inputDemandedElts = demandedElts;
			}
			else if ((vWidth % inVWidth) == 0)
			{
				// If the number of elements in the output is a multiple of the number of
				// elements in the input then an input element is live if any of the
				// corresponding output elements are live.
				ratio = vWidth / inVWidth;
				for (int outIdx = 0; outIdx != vWidth; outIdx++)
				{
					if (demandedElts[outIdx])
						inputDemandedElts.SetBit(outIdx / ratio);
				}
			}
			else if ((inVWidth % vWidth) == 0)
			{
				// If the number of elements in the input is a multiple of the number of
				// elements in the output then an input element is live if the
				// corresponding output element is live.
				ratio = inVWidth / vWidth;
				for (int inIdx = 0; inIdx != inVWidth; inIdx++)
				{
					if (demandedElts[inIdx / ratio])
						inputDemandedElts.SetBit(inIdx);
				}
			}
			else
			{
				// Unsupported so far.
				break;
			}

			SimplifyAndSetOp(inst, 0, inputDemandedElts, ref poisonElts2);

			if (vWidth == inVWidth)
				poisonElts = poisonElts2;
			else if ((vWidth % inVWidth) == 0)
			{
				// If the number of elements in the output is a multiple of the number of
				// elements in the input then an output element is undef if the
				// corresponding input element is undef.
				for (int outIdx = 0; outIdx != vWidth; outIdx++)
				{
					if (poisonElts2[outIdx / ratio])
						poisonElts.SetBit(outIdx);
				}
			}
			else if ((inVWidth % vWidth) == 0)
			{
				// If the number of elements in the input is a multiple of the number of
				// elements in the output then an output element is undef if all of the
				// corresponding input elements are undef.
				for (int outIdx = 0; outIdx != vWidth; outIdx++)
				{
					let subUndef = poisonElts2.LShr(outIdx * ratio).ZExtOrTrunc(ratio);
					if (subUndef.PopCount() == ratio)
						poisonElts.SetBit(outIdx);
				}
			}
			else
				Runtime.FatalError("Unimp");
		case .FPTrunc, .FPExt:
			SimplifyAndSetOp(inst, 0, demandedElts, ref poisonElts);
		case .Call:
			let ii = AsIntrinsicInst(inst);
			if (ii == null)
				break;
			switch (ii.IntrinsicID)
			{
			case .MaskedGather, .MaskedLoad:
				// fallthrough
				// Subtlety: If we load from a pointer, the pointer must be valid
				// regardless of whether the element is demanded.  Doing otherwise risks
				// segfaults which didn't exist in the original program.
				var demandedPtrs = APInt.AllOnes(vWidth);
				var demandedPassThrough = demandedElts;
				if (let cMask = ii.GetOperand(1) as Constant)
				{
					for (int i = 0; i < vWidth; i++)
					{
						if (let cElt = cMask.GetAggregateElement(i))
						{
							if (cElt.IsNullValue)
								demandedPtrs.ClearBit(i);
							else if (cElt.IsAllOnesValue)
								demandedPassThrough.ClearBit(i);
						}
					}
				}

				if (ii.IntrinsicID == .MaskedGather)
					SimplifyAndSetOp(ii, 0, demandedPtrs, ref poisonElts2);
				SimplifyAndSetOp(ii, 2, demandedPassThrough, ref poisonElts3);

				// Output elements are undefined if the element from both sources are.
				// TODO: can strengthen via mask as well.
				poisonElts = poisonElts2 & poisonElts3;
			default:
				// Handle target specific intrinsics
				Value v = null;
				bool handled = (mTarget != null) && mTarget.SimplifyDemandedVectorEltsIntrinsic(this, ii, demandedElts, ref poisonElts, ref poisonElts2,
					ref poisonElts3, scope => SimplifyAndSetOp, out v);
				if (handled)
					return v;
			}
		default:
			break;
		// switch on IntrinsicID
		// case Call
		}

		// switch on Opcode
		// TODO: We bail completely on integer div/rem and shifts because they have
		// UB/poison potential, but that should be refined.
		Instruction bo = null;
		if (Match(inst, m_BinOp(ref bo)) && !bo.IsIntDivRem && !bo.IsShift)
		{
			let x = bo.GetOperand(0);
			let y = bo.GetOperand(1);

			// Look for an equivalent binop except that one operand has been shuffled.
			// If the demand for this binop only includes elements that are the same as
			// the other binop, then we may be able to replace this binop with a use of
			// the earlier one.
			//
			// Example:
			// %other_bo = bo (shuf X, {0}), Y
			// %this_extracted_bo = extelt (bo X, Y), 0
			// -->
			// %other_bo = bo (shuf X, {0}), Y
			// %this_extracted_bo = extelt %other_bo, 0
			//
			// TODO: Handle demand of an arbitrary single element or more than one
			//       element instead of just element 0.
			// TODO: Unlike general demanded elements transforms, this should be safe
			//       for any (div/rem/shift) opcode too.
			if (demandedElts.IsValue(1) && !x.HasOneUse && !y.HasOneUse && bo.HasOneUse)
			{
				User FindShufBO(bool matchShufAsOp0)
				{
					// Try to use shuffle-of-operand in place of an operand:
					// bo X, Y --> bo (shuf X), Y
					// bo X, Y --> bo X, (shuf Y)
					var otherOp = matchShufAsOp0 ? y : x;
					Opcode opcode = bo.mOpcode;
					var shufOp = matchShufAsOp0 ? x : y;

					for (let u in otherOp.Users)
					{
						Span<int32> mask = default;
						var shuf = m_Shuffle(m_Specific(shufOp), m_Value(), m_Mask(ref mask));
						if (bo.IsCommutative ? Match(u, m_c_BinOp(opcode, shuf, m_Specific(otherOp))) : matchShufAsOp0 ?
							Match(u, m_BinOp(opcode, shuf, m_Specific(otherOp))) : Match(u, m_BinOp(opcode, m_Specific(otherOp), shuf)))
						{
							if (Match(mask, m_ZeroMask()) && (mask[0] != ShuffleVectorInst.cPoison))
							{
								if (mTree.Dominates(u, inst))
									return u;
							}
						}
					}
					return null;
				}

				if (let shufBO = FindShufBO(true))
					return shufBO;
				if (let shufBO = FindShufBO(false))
					return shufBO;
			}

			SimplifyAndSetOp(inst, 0, demandedElts, ref poisonElts);
			SimplifyAndSetOp(inst, 1, demandedElts, ref poisonElts2);

			// Output elements are undefined if both are undefined. Consider things
			// like undef & 0. The result is known zero, not undef.
			poisonElts &= poisonElts2;
		}

		// If we've proven all of the lanes poison, return a poison value.
		// TODO: Intersect w/demanded lanes
		if (poisonElts.IsAllOnes)
			return PoisonValue.Get(inst.mType);

		return madeChange ? inst : null;
	}

	/// Attempts to replace V with a simpler value based on the demanded
	/// floating-point classes
	public Value SimplifyDemandedUseFPClass(Instruction inst, FPClassTest demandedMask, ref KnownFPClass known, Instruction cxtI, int depth = 0)
	{
		var demandedMask;
		let vTy = inst.mType;

		FastMathFlags fmf = .();
		if (let fpOp = AsFPMathOperator(inst))
		{
			fmf = fpOp.FastMathFlags;
			if (fmf.NoNaNs)
				demandedMask &= ~FPClassTest.NaN;

			if (fmf.NoInfs)
				demandedMask &= ~FPClassTest.Inf;
		}

		switch (inst.mOpcode)
		{
		case .FNeg:
			if (SimplifyDemandedFPClass(inst, 0, FPClasses.Fneg(demandedMask), ref known, depth + 1))
				return inst;
			known.Fneg();
		case .FMul:
			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();

			let x = inst.GetOperand(0);
			let y = inst.GetOperand(1);

			FPClassTest srcDemandedMask = demandedMask & (((FPClassTest.NaN | FPClassTest.Zero) | FPClassTest.Subnormal) | FPClassTest.Normal);

			if ((demandedMask & FPClassTest.Inf) != 0)
			{
				// mul x, inf = inf
				// mul large_x, large_y = inf
				srcDemandedMask |= (FPClassTest.Subnormal | FPClassTest.Normal) | FPClassTest.Inf;
			}

			if ((demandedMask & FPClassTest.NaN) != 0)
			{
				// mul +/-inf, 0 => nan
				srcDemandedMask |= FPClassTest.Zero | FPClassTest.Inf;

				// TODO: Mode check
				// mul +/-inf, sub => nan if daz
				srcDemandedMask |= FPClassTest.Subnormal;
			}

			// mul normal, subnormal = normal
			// Normal inputs may result in underflow.
			if ((demandedMask & (FPClassTest.Normal | FPClassTest.Subnormal)) != 0)
				srcDemandedMask |= FPClassTest.Normal | FPClassTest.Subnormal;

			if ((demandedMask & FPClassTest.Zero) != 0)
				srcDemandedMask |= FPClassTest.Normal | FPClassTest.Subnormal;

			let sq = SimplifyQuery;
			if ((x == y) && IsGuaranteedNotToBeUndef(x, sq.mAssumptions, cxtI, sq.mTree, depth + 1))
			{
				if (SimplifyDemandedFPClass(inst, 0, srcDemandedMask, ref knownLHS, depth + 1))
					return inst;
				let eltTy = vTy.ScalarType;

				let mode = mFunc.GetDenormalMode(eltTy.FloatKind);
				known = KnownFPClass.Square(knownLHS, mode);

				// Propagate known result to simplify edge case checks.
				if ((demandedMask & FPClassTest.NaN) == .None)
					known.KnownNot(.NaN);
				if ((demandedMask & FPClassTest.PosInf) == .None)
					known.KnownNot(.Inf);

				FPClassTest validResults = demandedMask & known.mKnownFPClasses;
				if (let folded = GetFPClassConstant(vTy, validResults, true))
					return folded;

				if (known.IsKnownAlways((FPClassTest.PosZero | FPClassTest.PosInf) | FPClassTest.NaN))
				{
					// We can skip the fabs if the source was already known positive.
					if (knownLHS.IsKnownAlways(.Positive))
						return x;

					// => fabs(x), in case this was a -inf or -0.
					// Note: Dropping canonicalize.
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(inst);
					let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, fmf);
					fabs.TakeName(inst);
					return fabs;
				}

				return null;
			}

			if (SimplifyDemandedFPClass(inst, 1, srcDemandedMask, ref knownRHS, depth + 1) ||
				SimplifyDemandedFPClass(inst, 0, srcDemandedMask, ref knownLHS, depth + 1))
				return inst;

			// Propagate nnan-ness to sources to simplify source checks.
			if ((demandedMask & FPClassTest.NaN) == .None)
			{
				knownLHS.KnownNot(.NaN);
				knownRHS.KnownNot(.NaN);
			}

			if (fmf.NoInfs)
			{
				// Flag implies inputs cannot be infinity.
				knownLHS.KnownNot(.Inf);
				knownRHS.KnownNot(.Inf);
			}

			bool nonNanResult = (demandedMask & FPClassTest.NaN) == .None;

			// With no-nans/no-infs:
			// X * 0.0 --> copysign(0.0, X)
			// X * -0.0 --> copysign(0.0, -X)
			if ((nonNanResult || knownLHS.IsKnownNeverInfOrNaN) && knownRHS.IsKnownAlways(FPClassTest.PosZero | FPClassTest.NaN))
			{
				// => copysign(+0, lhs)
				// Note: Dropping canonicalize
				let copysign = mBuilder.CreateCopySign(y, x, fmf);
				copysign.TakeName(inst);
				return copysign;
			}

			if (knownLHS.IsKnownAlways(FPClassTest.PosZero | FPClassTest.NaN) && (nonNanResult || knownRHS.IsKnownNeverInfOrNaN))
			{
				// => copysign(+0, rhs)
				// Note: Dropping canonicalize
				let copysign = mBuilder.CreateCopySign(x, y, fmf);
				copysign.TakeName(inst);
				return copysign;
			}

			if ((nonNanResult || knownLHS.IsKnownNeverInfOrNaN) && knownRHS.IsKnownAlways(FPClassTest.NegZero | FPClassTest.NaN))
			{
				// => copysign(0, fneg(lhs))
				// Note: Dropping canonicalize
				let copysign = mBuilder.CreateCopySign(y, mBuilder.CreateFNegFMF(x, fmf), fmf);
				copysign.TakeName(inst);
				return copysign;
			}

			if (knownLHS.IsKnownAlways(FPClassTest.NegZero | FPClassTest.NaN) && (nonNanResult || knownRHS.IsKnownNeverInfOrNaN))
			{
				// => copysign(+0, fneg(rhs))
				// Note: Dropping canonicalize
				let copysign = mBuilder.CreateCopySign(x, mBuilder.CreateFNegFMF(y, fmf), fmf);
				copysign.TakeName(inst);
				return copysign;
			}

			let eltTy = vTy.ScalarType;
			let mode = mFunc.GetDenormalMode(eltTy.FloatKind);

			if (knownLHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN) &&
				(knownRHS.IsKnownNeverNaN && knownRHS.CannotBeOrderedGreaterEqZero(mode)))
			{
				// Note: Dropping canonicalize
				let neg = mBuilder.CreateFNegFMF(x, fmf);
				neg.TakeName(inst);
				return neg;
			}

			if (knownRHS.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN) &&
				(knownLHS.IsKnownNeverNaN && knownLHS.CannotBeOrderedGreaterEqZero(mode)))
			{
				// Note: Dropping canonicalize
				let neg = mBuilder.CreateFNegFMF(y, fmf);
				neg.TakeName(inst);
				return neg;
			}

			known = KnownFPClass.Fmul(knownLHS, knownRHS, mode);

			FPClassTest validResults = demandedMask & known.mKnownFPClasses;
			return GetFPClassConstant(vTy, validResults, true);
		case .FPExt:
			FPClassTest srcDemandedMask = demandedMask;

			// No subnormal result does not imply not-subnormal in the source type.
			if ((demandedMask & FPClassTest.NegNormal) != .None)
				srcDemandedMask |= FPClassTest.NegSubnormal;
			if ((demandedMask & FPClassTest.PosNormal) != .None)
				srcDemandedMask |= FPClassTest.PosSubnormal;

			var knownSrc = KnownFPClass();
			if (SimplifyDemandedFPClass(inst, 0, srcDemandedMask, ref knownSrc, depth + 1))
				return inst;

			let dstTy = vTy.ScalarType.FloatKind;
			let srcTy = inst.GetOperand(0).mType.ScalarType.FloatKind;

			known = KnownFPClass.Fpext(knownSrc, dstTy, srcTy);
			FPClassTest validResults = demandedMask & known.mKnownFPClasses;

			return GetFPClassConstant(vTy, validResults, true);
		case .Call:
			let ci = (CallBase)inst;
			IntrinsicID iid = ci.IntrinsicID;
			switch (iid)
			{
			case .Fabs:
				if (SimplifyDemandedFPClass(inst, 0, FPClasses.InverseFabs(demandedMask), ref known, depth + 1))
					return inst;

				if ((known.mSignBit == false) || (((demandedMask & FPClassTest.NaN) == .None) && known.IsKnownNever(.Negative)))
					return ci.GetOperand(0);

				known.Fabs();
			case .ArithmeticFence:
				if (SimplifyDemandedFPClass(inst, 0, demandedMask, ref known, depth + 1))
					return inst;
			case .Copysign:
				// Flip on more potentially demanded classes
				FPClassTest demandedMaskAnySign = FPClasses.UnknownSign(demandedMask);
				if (SimplifyDemandedFPClass(inst, 0, demandedMaskAnySign, ref known, depth + 1))
					return inst;

				if ((demandedMask & FPClassTest.Negative) == demandedMask)
				{
					// Roundabout way of replacing with fneg(fabs)
					ci.SetOperand(1, ConstantFP.Get(vTy, -1.0));
					return inst;
				}

				if ((demandedMask & FPClassTest.Positive) == demandedMask)
				{
					// Roundabout way of replacing with fabs
					ci.SetOperand(1, ConstantFP.Zero(vTy));
					return inst;
				}

				var knownSign = ComputeKnownFPClass(ci.GetOperand(1), .All, cxtI, depth + 1);

				if (known.mSignBit.HasValue && knownSign.mSignBit.HasValue && (known.mSignBit.Value == knownSign.mSignBit.Value))
					return ci.GetOperand(0);

				// TODO: Call argument attribute not considered
				// Input implied not-nan from flag.
				if (fmf.NoNaNs)
					knownSign.KnownNot(.NaN);

				if (knownSign.mSignBit == false)
				{
					ci.DropUBImplyingMetadata();
					ci.SetOperand(1, ConstantFP.Zero(vTy));
					return inst;
				}

				if (knownSign.mSignBit == true)
				{
					ci.DropUBImplyingMetadata();
					ci.SetOperand(1, ConstantFP.Get(vTy, -1.0));
					return inst;
				}

				known.Copysign(knownSign);
			case .Maximum, .Minimum, .Maximumnum, .Minimumnum:
				bool propagateNaN = (iid == .Maximum) || (iid == .Minimum);

				// We can't tell much based on the demanded result without inspecting the
				// operands (e.g., a known-positive result could have been clamped), but
				// we can still prune known-nan inputs.
				FPClassTest srcDemandedMask = propagateNaN ? demandedMask | (~FPClassTest.NaN) : FPClassTest.All;

				var knownLHS = KnownFPClass();
				var knownRHS = KnownFPClass();
				if (SimplifyDemandedFPClass(ci, 1, srcDemandedMask, ref knownRHS, depth + 1) ||
					SimplifyDemandedFPClass(ci, 0, srcDemandedMask, ref knownLHS, depth + 1))
					return inst;

				// Propagate nnan-ness to simplify edge case checks.
				if (propagateNaN && ((demandedMask & FPClassTest.NaN) == .None))
				{
					knownLHS.KnownNot(.NaN);
					knownRHS.KnownNot(.NaN);
				}

				KnownFPClass.MinMaxKind opKind = default;

				switch (iid)
				{
				case .Maximum:
					opKind = .Maximum;

					// If at least one operand is known to be positive and the other
					// negative, the result must be the positive (unless the other operand
					// may be propagating a nan).
					if (knownLHS.IsKnownNever(.Negative) && knownRHS.IsKnownNever(FPClassTest.Positive | FPClassTest.NaN))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownNever(.Negative) && knownLHS.IsKnownNever(FPClassTest.Positive | FPClassTest.NaN))
						return ci.GetOperand(1);

					// If one value must be pinf, the result is pinf or a propagated nan.
					if (knownLHS.IsKnownAlways(FPClassTest.PosInf | FPClassTest.NaN) && knownRHS.IsKnownNever(.NaN))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownAlways(FPClassTest.PosInf | FPClassTest.NaN) && knownLHS.IsKnownNever(.NaN))
						return ci.GetOperand(1);
				case .Minimum:
					opKind = .Minimum;

					// If one operand is known to be negative, and the other positive, the
					// result must be the negative (unless the other operand may be
					// propagating a nan).
					if (knownLHS.IsKnownNever(.Positive) && knownRHS.IsKnownNever(FPClassTest.Negative | FPClassTest.NaN))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownNever(.Positive) && knownLHS.IsKnownNever(FPClassTest.Negative | FPClassTest.NaN))
						return ci.GetOperand(1);

					// If one value must be ninf, the result is ninf or a propagated nan.
					if (knownLHS.IsKnownAlways(FPClassTest.NegInf | FPClassTest.NaN) && knownRHS.IsKnownNever(.NaN))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownAlways(FPClassTest.NegInf | FPClassTest.NaN) && knownLHS.IsKnownNever(.NaN))
						return ci.GetOperand(1);
				case .Maximumnum:
					opKind = .Maximumnum;

					// If at least one operand is known to be positive and the other
					// negative, the result must be the positive.
					if (knownLHS.IsKnownNever(FPClassTest.Negative | FPClassTest.NaN) && knownRHS.IsKnownNever(.Positive))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownNever(FPClassTest.Negative | FPClassTest.NaN) && knownLHS.IsKnownNever(.Positive))
						return ci.GetOperand(1);

					// If one value must be ninf or nan, the other value must be returned
					if (knownLHS.IsKnownAlways(FPClassTest.NegInf | FPClassTest.NaN) && knownRHS.IsKnownNever(.NaN))
						return ci.GetOperand(1);

					if (knownRHS.IsKnownAlways(FPClassTest.NegInf | FPClassTest.NaN) && knownLHS.IsKnownNever(.NaN))
						return ci.GetOperand(0);
				case .Minimumnum:
					opKind = .Minimumnum;

					// If at least one operand is known to be negative and the other
					// positive, the result must be the negative
					if (knownLHS.IsKnownNever(FPClassTest.Positive | FPClassTest.NaN) && knownRHS.IsKnownNever(.Negative))
						return ci.GetOperand(0);

					if (knownRHS.IsKnownNever(FPClassTest.Positive | FPClassTest.NaN) && knownLHS.IsKnownNever(.Negative))
						return ci.GetOperand(1);

					// If one value must be pinf or nan, the other value must be returned
					if (knownLHS.IsKnownAlways(FPClassTest.PosInf | FPClassTest.NaN) && knownRHS.IsKnownNever(.NaN))
						return ci.GetOperand(1);

					if (knownRHS.IsKnownAlways(FPClassTest.PosInf | FPClassTest.NaN) && knownLHS.IsKnownNever(.NaN))
						return ci.GetOperand(0);
				default:
					Runtime.FatalError("not a min/max intrinsic");
				}

				let eltTy = vTy.ScalarType;
				let mode = mFunc.GetDenormalMode(eltTy.FloatKind);
				known = KnownFPClass.MinMaxLike(knownLHS, knownRHS, opKind, mode);

				FPClassTest validResults = demandedMask & known.mKnownFPClasses;

				if (let singleVal = GetFPClassConstant(vTy, validResults, true))
					return singleVal;

				let fpOp = (User)ci;

				bool changedFlags = false;

				// TODO: Add NSZ flag if we know the result will not be sensitive on the
				// sign of 0.
				if (!fpOp.HasNoNaNs &&
					((propagateNaN && ((validResults & FPClassTest.NaN) == .None)) || (knownLHS.IsKnownNeverNaN && knownRHS.IsKnownNeverNaN)))
				{
					ci.DropUBImplyingMetadata();
					ci.SetHasNoNaNs(true);
					changedFlags = true;
				}

				if (changedFlags)
					return fpOp;

				return null;
			case .Exp, .Exp2, .Exp10:
				if ((demandedMask & FPClassTest.Positive) == .None)
				{
					// Only returns positive values or nans.
					if ((demandedMask & FPClassTest.NaN) == .None)
						return PoisonValue.Get(vTy);

					// Only need nan propagation.
					if ((demandedMask & (~FPClassTest.NaN)) == .None)
						return ConstantFP.NaN(vTy);

					return ci.GetOperand(0);
				}

				FPClassTest srcDemandedMask = demandedMask & FPClassTest.NaN;

				if ((demandedMask & FPClassTest.Zero) != 0)
				{
					// exp(-infinity) = 0
					srcDemandedMask |= FPClassTest.NegInf;

					// exp(-largest_normal) = 0
					//
					// Negative numbers of sufficiently large magnitude underflow to 0. No
					// subnormal input has a 0 result.
					srcDemandedMask |= FPClassTest.NegNormal;
				}

				if ((demandedMask & FPClassTest.PosSubnormal) != 0)
				{
					// Negative numbers of sufficiently large magnitude underflow to 0. No
					// subnormal input has a 0 result.
					srcDemandedMask |= FPClassTest.NegNormal;
				}

				if ((demandedMask & FPClassTest.PosNormal) != 0)
				{
					// exp(0) = 1
					// exp(+/- smallest_normal) = 1
					// exp(+/- largest_denormal) = 1
					// exp(+/- smallest_denormal) = 1
					// exp(-1) = pos normal
					srcDemandedMask |= (FPClassTest.Normal | FPClassTest.Subnormal) | FPClassTest.Zero;
				}

				// exp(inf), exp(largest_normal) = inf
				if ((demandedMask & FPClassTest.PosInf) != 0)
					srcDemandedMask |= FPClassTest.PosInf | FPClassTest.PosNormal;

				var knownSrc = KnownFPClass();

				// TODO: This could really make use of KnownFPClass of specific value
				// range, (i.e., close enough to 1)
				if (SimplifyDemandedFPClass(inst, 0, srcDemandedMask, ref knownSrc, depth + 1))
					return inst;

				// Propagate nnan-ness to simplify edge case checks.
				if ((demandedMask & FPClassTest.NaN) == .None)
					knownSrc.KnownNot(.NaN);

				// exp(+/-0) = 1
				if (knownSrc.IsKnownAlways(.Zero))
					return ConstantFP.Get(vTy, 1.0);

				// Only perform nan propagation.
				// Note: Dropping canonicalize / quiet of signaling nan.
				if (knownSrc.IsKnownAlways(.NaN))
					return ci.GetOperand(0);

				// exp(0 | nan) => x == 0.0 ? 1.0 : x
				if (knownSrc.IsKnownAlways(FPClassTest.Zero | FPClassTest.NaN))
				{
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(ci);

					// fadd +/-0, 1.0 => 1.0
					// fadd nan, 1.0 => nan
					return mBuilder.CreateFAddFMF(ci.GetOperand(0), ConstantFP.Get(vTy, 1.0), fmf);
				}

				if (knownSrc.IsKnownAlways(FPClassTest.Inf | FPClassTest.NaN))
				{
					// exp(-inf) = 0
					// exp(+inf) = +inf
					let guard = scope InsertPointGuard(mBuilder);
					mBuilder.SetInsertPoint(ci);

					// Note: Dropping canonicalize / quiet of signaling nan.
					let x = ci.GetOperand(0);
					let isPosInfOrNan = mBuilder.CreateFCmpFMF(.UEQ, x, ConstantFP.Infinity(vTy), fmf);
					// We do not know whether an infinity or a NaN is more likely here,
					// so mark the branch weights as unkown.
					let zeroOrInf = mBuilder.CreateSelectFMFWithUnknownProfile(isPosInfOrNan, x, ConstantFP.Zero(vTy), fmf, cPassName);
					return zeroOrInf;
				}

				known = KnownFPClass.Exp(knownSrc);

				FPClassTest validResults = demandedMask & known.mKnownFPClasses;
				return GetFPClassConstant(vTy, validResults, true);
			case .Log, .Log2, .Log10:
				FPClassTest demandedSrcMask = demandedMask & (FPClassTest.NaN | FPClassTest.PosInf);

				let eltTy = vTy.ScalarType;
				let mode = mFunc.GetDenormalMode(eltTy.FloatKind);

				// log(x < 0) = nan
				if ((demandedMask & FPClassTest.NaN) != 0)
					demandedSrcMask |= FPClassTest.Negative & (~FPClassTest.NegZero);

				// log(0) = -inf
				if ((demandedMask & FPClassTest.NegInf) != 0)
				{
					demandedSrcMask |= FPClassTest.Zero;

					// No value produces subnormal result.
					if (mode.InputsMayBeZero)
						demandedSrcMask |= FPClassTest.Subnormal;
				}

				if ((demandedMask & FPClassTest.Normal) != 0)
					demandedSrcMask |= FPClassTest.Normal | FPClassTest.Subnormal;

				// log(1) = 0
				if ((demandedMask & FPClassTest.Zero) != 0)
					demandedSrcMask |= FPClassTest.PosNormal;

				var knownSrc = KnownFPClass();
				if (SimplifyDemandedFPClass(inst, 0, demandedSrcMask, ref knownSrc, depth + 1))
					return inst;

				known = KnownFPClass.Log(knownSrc, mode);

				FPClassTest validResults = demandedMask & known.mKnownFPClasses;
				return GetFPClassConstant(vTy, validResults, true);
			case .Sqrt:
				FPClassTest demandedSrcMask = demandedMask & ((FPClassTest.NegZero | FPClassTest.Positive) | FPClassTest.NaN);

				if ((demandedMask & FPClassTest.NaN) != 0)
					demandedSrcMask |= FPClassTest.Negative & (~FPClassTest.NegZero);

				// sqrt(max_subnormal) is a normal value
				if ((demandedMask & FPClassTest.PosNormal) != 0)
					demandedSrcMask |= FPClassTest.PosSubnormal;

				var knownSrc = KnownFPClass();
				if (SimplifyDemandedFPClass(inst, 0, demandedSrcMask, ref knownSrc, depth + 1))
					return inst;

				let eltTy = vTy.ScalarType;
				let mode = mFunc.GetDenormalMode(eltTy.FloatKind);

				// sqrt(-x) = nan, but be careful of negative subnormals flushed to 0.
				if (knownSrc.IsKnownNever(.Positive) && knownSrc.IsKnownNeverLogicalZero(mode))
					return ConstantFP.NaN(vTy);

				known = KnownFPClass.Sqrt(knownSrc, mode);
				FPClassTest validResults = demandedMask & known.mKnownFPClasses;

				if (validResults == .Zero)
				{
					if (fmf.NoSignedZeros)
						return ConstantFP.Zero(vTy);

					let copysign = mBuilder.CreateCopySign(ConstantFP.Zero(vTy), ci.GetOperand(0), fmf);
					copysign.TakeName(ci);
					return copysign;
				}

				return GetFPClassConstant(vTy, validResults, true);
			case .Trunc, .Floor, .Ceil, .Rint, .Nearbyint, .Round, .Roundeven:
				FPClassTest demandedSrcMask = demandedMask;

				// Zero results imply valid subnormal sources.
				if ((demandedMask & FPClassTest.NegZero) != 0)
					demandedSrcMask |= FPClassTest.NegSubnormal | FPClassTest.NegNormal;

				if ((demandedMask & FPClassTest.PosZero) != 0)
					demandedSrcMask |= FPClassTest.PosSubnormal | FPClassTest.PosNormal;

				var knownSrc = KnownFPClass();
				if (SimplifyDemandedFPClass(ci, 0, demandedSrcMask, ref knownSrc, depth + 1))
					return inst;

				// Note: Possibly dropping snan quiet.
				if (knownSrc.IsKnownAlways((FPClassTest.Inf | FPClassTest.NaN) | FPClassTest.Zero))
					return ci.GetOperand(0);

				// Propagate nnan-ness to source to simplify source checks.
				if ((demandedMask & FPClassTest.NaN) == .None)
					knownSrc.KnownNot(.NaN);

				bool isRoundNearestOrTrunc = (iid == .Round) || (iid == .Roundeven) || (iid == .Nearbyint) || (iid == .Rint) || (iid == .Trunc);

				// Ignore denormals-as-zero, as canonicalization is not mandated.
				if (((iid == .Floor) || isRoundNearestOrTrunc) && knownSrc.IsKnownAlways(FPClassTest.PosZero | FPClassTest.PosSubnormal))
					return ConstantFP.Zero(vTy);

				if (((iid == .Ceil) || isRoundNearestOrTrunc) && knownSrc.IsKnownAlways(FPClassTest.NegZero | FPClassTest.NegSubnormal))
					return ConstantFP.Zero(vTy, true);

				if ((iid == .Floor) && knownSrc.IsKnownAlways(.NegSubnormal))
					return ConstantFP.Get(vTy, -1.0);

				if ((iid == .Ceil) && knownSrc.IsKnownAlways(.PosSubnormal))
					return ConstantFP.Get(vTy, 1.0);

				known = KnownFPClass.RoundToIntegral(knownSrc, iid == .Trunc, vTy.ScalarType.IsMultiUnitFP);

				FPClassTest validResults = demandedMask & known.mKnownFPClasses;
				if (let singleVal = GetFPClassConstant(vTy, validResults, true))
					return singleVal;

				if (((iid == .Trunc) || isRoundNearestOrTrunc) && knownSrc.IsKnownAlways(FPClassTest.Zero | FPClassTest.Subnormal))
				{
					let copysign = mBuilder.CreateCopySign(ConstantFP.Zero(vTy), ci.GetOperand(0));
					copysign.TakeName(ci);
					return copysign;
				}

				return null;
			case .Canonicalize:
				let eltTy = vTy.ScalarType;

				// TODO: This could have more refined support for PositiveZero denormal
				// mode.
				if (eltTy.IsIEEELikeFPTy)
				{
					let mode = mFunc.GetDenormalMode(eltTy.FloatKind);

					FPClassTest srcDemandedMask = demandedMask;

					// A demanded quiet nan result may have come from a signaling nan, so we
					// need to expand the demanded mask.
					if ((demandedMask & FPClassTest.QNaN) != .None)
						srcDemandedMask |= FPClassTest.SNaN;

					if (mode != DenormalMode.IEEE())
					{
						// Any zero results may have come from flushed denormals.
						if ((demandedMask & FPClassTest.PosZero) != 0)
							srcDemandedMask |= FPClassTest.PosSubnormal;
						if ((demandedMask & FPClassTest.NegZero) != 0)
							srcDemandedMask |= FPClassTest.NegSubnormal;
					}

					if (mode == DenormalMode.PreserveSign())
					{
						// If a denormal input will be flushed, and we don't need zeros, we
						// don't need denormals either.
						if ((demandedMask & FPClassTest.PosZero) == .None)
							srcDemandedMask &= ~FPClassTest.PosSubnormal;

						if ((demandedMask & FPClassTest.NegZero) == .None)
							srcDemandedMask &= ~FPClassTest.NegSubnormal;
					}

					var knownSrc = KnownFPClass();

					// Simplify upstream operations before trying to simplify this call.
					if (SimplifyDemandedFPClass(inst, 0, srcDemandedMask, ref knownSrc, depth + 1))
						return inst;

					// Perform the canonicalization to see if this folded to a constant.
					known = KnownFPClass.Canonicalize(knownSrc, mode);

					if (let singleVal = GetFPClassConstant(vTy, demandedMask & known.mKnownFPClasses))
						return singleVal;

					// For IEEE handling, there is only a bit change for nan inputs, so we
					// can drop it if we do not demand nan results or we know the input
					// isn't a nan.
					// Otherwise, we also need to avoid denormal inputs to drop the
					// canonicalize.
					if ((knownSrc.IsKnownNeverNaN || ((demandedMask & FPClassTest.NaN) == .None)) &&
						((mode == DenormalMode.IEEE()) || knownSrc.IsKnownNeverSubnormal))
						return ci.GetOperand(0);

					return null;
				}

				fallthrough;
			default:
				known = ComputeKnownFPClass(inst, demandedMask, cxtI, depth + 1);
			}
		case .Select:
			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();
			if (SimplifyDemandedFPClass(inst, 2, demandedMask, ref knownRHS, depth + 1) ||
				SimplifyDemandedFPClass(inst, 1, demandedMask, ref knownLHS, depth + 1))
				return inst;

			if (knownLHS.IsKnownNever(demandedMask))
				return inst.GetOperand(2);
			if (knownRHS.IsKnownNever(demandedMask))
				return inst.GetOperand(1);

			let sq = SimplifyQuery;
			AdjustKnownFPClassForSelectArm(ref knownLHS, inst.GetOperand(0), inst.GetOperand(1), false, sq, depth);
			AdjustKnownFPClassForSelectArm(ref knownRHS, inst.GetOperand(0), inst.GetOperand(2), true, sq, depth);
			known = knownLHS.IntersectWith(knownRHS);
		case .ExtractElement:
			// TODO: Handle demanded element mask
			if (SimplifyDemandedFPClass(inst, 0, demandedMask, ref known, depth + 1))
				return inst;
		case .InsertElement:
			var knownInserted = KnownFPClass();
			var knownVec = KnownFPClass();
			if (SimplifyDemandedFPClass(inst, 1, demandedMask, ref knownInserted, depth + 1) ||
				SimplifyDemandedFPClass(inst, 0, demandedMask, ref knownVec, depth + 1))
				return inst;

			// TODO: Use demanded elements logic from computeKnownFPClass
			known = knownVec | knownInserted;
		case .ShuffleVector:
			var knownLHS = KnownFPClass();
			var knownRHS = KnownFPClass();
			if (SimplifyDemandedFPClass(inst, 1, demandedMask, ref knownRHS, depth + 1) ||
				SimplifyDemandedFPClass(inst, 0, demandedMask, ref knownLHS, depth + 1))
				return inst;

			// TODO: This is overly conservative and should consider demanded elements,
			// and splats.
			known = knownLHS | knownRHS;
		default:
			known = ComputeKnownFPClass(inst, demandedMask, cxtI, depth + 1);
		}

		return GetFPClassConstant(vTy, demandedMask & known.mKnownFPClasses);
	}

	/// Helper routine of SimplifyDemandedUseFPClass. It computes Known
	/// floating-point classes. It also tries to handle simplifications that can be
	/// done based on DemandedMask, but without modifying the Instruction.
	public Value SimplifyMultipleUseDemandedFPClass(Instruction inst, FPClassTest demandedMask, ref KnownFPClass known, Instruction cxtI, int depth)
	{
		switch (inst.mOpcode)
		{
		case .Select:
			// TODO: Can we infer which side it came from based on adjusted result
			// class?
			var knownRHS = ComputeKnownFPClass(inst.GetOperand(2), demandedMask, cxtI, depth + 1);
			if (knownRHS.IsKnownNever(demandedMask))
				return inst.GetOperand(1);

			var knownLHS = ComputeKnownFPClass(inst.GetOperand(1), demandedMask, cxtI, depth + 1);
			if (knownLHS.IsKnownNever(demandedMask))
				return inst.GetOperand(2);

			let sq = SimplifyQuery;
			AdjustKnownFPClassForSelectArm(ref knownLHS, inst.GetOperand(0), inst.GetOperand(1), false, sq, depth);
			AdjustKnownFPClassForSelectArm(ref knownRHS, inst.GetOperand(0), inst.GetOperand(2), true, sq, depth);
			known = knownLHS.IntersectWith(knownRHS);
		default:
			known = ComputeKnownFPClass(inst, demandedMask, cxtI, depth + 1);
		}

		return GetFPClassConstant(inst.mType, demandedMask & known.mKnownFPClasses);
	}

	public bool SimplifyDemandedFPClass(Instruction inst, int opNo, FPClassTest demandedMask, ref KnownFPClass known, int depth = 0)
	{
		let u = inst.GetOperandUse(opNo);
		let v = u.mValue;
		let vTy = v.mType;

		// The complement of a class set in callers has other bits too.
		var demandedMask;
		demandedMask &= .All;
		if (demandedMask == .None)
		{
			if (v is UndefValue)
				return false;
			ReplaceUse(u, PoisonValue.Get(vTy));
			return true;
		}

		// Handle constant
		let vInst = v as Instruction;
		if (vInst == null)
		{
			// Handle constants and arguments
			known = ComputeKnownFPClass(v, .All, inst, depth);

			FPClassTest validResults = demandedMask & known.mKnownFPClasses;
			if (validResults == .None)
			{
				if (v is UndefValue)
					return false;
				ReplaceUse(u, PoisonValue.Get(vTy));
				return true;
			}

			// Do not try to replace values which are already constants (unless we are
			// folding to poison). Doing so could promote poison elements to non-poison
			// constants.
			if (v is Constant)
				return false;

			let foldedToConst = GetFPClassConstant(vTy, validResults);
			if ((foldedToConst == null) || (foldedToConst == v))
				return false;

			ReplaceUse(u, foldedToConst);
			return true;
		}

		if (depth == cMaxAnalysisRecursionDepth)
			return false;

		Value newVal = null;

		if (vInst.HasOneUse)
		{
			// If the instruction has one use, we can directly simplify it.
			newVal = SimplifyDemandedUseFPClass(vInst, demandedMask, ref known, inst, depth);
		}
		else
		{
			// If there are multiple uses of this instruction, then we can simplify
			// VInst to some other value, but not modify the instruction.
			newVal = SimplifyMultipleUseDemandedFPClass(vInst, demandedMask, ref known, inst, depth);
		}

		if (newVal == null)
			return false;
		if (let opInst = v as Instruction)
			Local.SalvageDebugInfo(opInst);

		ReplaceUse(u, newVal);
		return true;
	}
}
