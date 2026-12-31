// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (division by constants)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// Determines the constraint code and constraint type to use for the specific
	/// AsmOperandInfo, setting OpInfo.ConstraintCode and OpInfo.ConstraintType.
	/// Single-letter constraints ('r') are very common.
	/// If we're out of constraints, just pick the first one.
	/// 'X' matches anything.
	/// Constants are handled elsewhere.  For Functions, the type here is the
	/// type of the result, which is not what we want to look at; leave them
	/// alone.
	/// Otherwise, try to resolve it to something we know about by looking at
	/// the actual operand type.
	/// Given an exact SDIV by a constant, create a multiplication
	/// with the multiplicative inverse of the constant.
	/// Ref: "Hacker's Delight" by Henry Warren, 2nd Edition, p. 242
	public static SDValue BuildExactSDIV(TargetLowering tli, SDNode n, SDLoc loc, SelectionDAG dag, List<SDNode> created)
	{
		let op0 = n[0];
		let op1 = n[1];
		let type = n.GetType(0);
		let shVT = tli.GetShiftAmountTy(type, dag.mDataLayout);
		let shSVT = shVT.Scalar;
		var useSRA = false;
		let shifts = scope List<SDValue>();
		let factors = scope List<SDValue>();
		bool BuildSDIVPattern(ConstantSDNode c)
		{
			if (c.IsZero)
				return false;
			let ct = c.GetType(0);
			var divisor = c.APIntValue;
			let shift = divisor.CountTrailingZeros();
			if (shift != 0)
			{
				divisor.AshrInPlace(shift);
				useSRA = true;
			}
			let factor = divisor.MultiplicativeInverse();
			shifts.Add(dag.GetConstant((uint64)shift, loc, shSVT));
			factors.Add(dag.GetConstant(factor, loc, ct));
			return true;
		}
		// Collect all magic values from the build vector.
		if (!SDPattern.MatchUnaryPredicate(op1, scope => BuildSDIVPattern, false, true))
			return default;
		SDValue shift = default;
		SDValue factor = default;
		if (op1.Opcode == ISD.BUILD_VECTOR)
		{
			shift = dag.GetBuildVector(shVT, loc, shifts);
			factor = dag.GetBuildVector(type, loc, factors);
		}
		else if (op1.Opcode == ISD.SPLAT_VECTOR)
		{
			shift = dag.GetSplatVector(shVT, loc, shifts[0]);
			factor = dag.GetSplatVector(type, loc, factors[0]);
		}
		else
		{
			shift = shifts[0];
			factor = factors[0];
		}
		var res = op0;
		if (useSRA)
		{
			res = dag.GetNode(ISD.SRA, loc, type, res, shift, .Exact);
			created.Add(res.mNode);
		}
		return dag.GetNode(ISD.MUL, loc, type, res, factor);
	}

	/// Given an exact UDIV by a constant, create a multiplication
	/// with the multiplicative inverse of the constant.
	/// Ref: "Hacker's Delight" by Henry Warren, 2nd Edition, p. 242
	public static SDValue BuildExactUDIV(TargetLowering tli, SDNode n, SDLoc loc, SelectionDAG dag, List<SDNode> created)
	{
		let type = n.GetType(0);
		let shVT = tli.GetShiftAmountTy(type, dag.mDataLayout);
		let shSVT = shVT.Scalar;
		var useSRL = false;
		let shifts = scope List<SDValue>();
		let factors = scope List<SDValue>();
		bool BuildUDIVPattern(ConstantSDNode c)
		{
			if (c.IsZero)
				return false;
			let ct = c.GetType(0);
			var divisor = c.APIntValue;
			let shift = divisor.CountTrailingZeros();
			if (shift != 0)
			{
				divisor.LshrInPlace(shift);
				useSRL = true;
			}
			// Calculate the multiplicative inverse modulo BW.
			let factor = divisor.MultiplicativeInverse();
			shifts.Add(dag.GetConstant((uint64)shift, loc, shSVT));
			factors.Add(dag.GetConstant(factor, loc, ct));
			return true;
		}
		let op1 = n[1];
		// Collect all magic values from the build vector.
		if (!SDPattern.MatchUnaryPredicate(op1, scope => BuildUDIVPattern, false, true))
			return default;
		SDValue shift = default;
		SDValue factor = default;
		if (op1.Opcode == ISD.BUILD_VECTOR)
		{
			shift = dag.GetBuildVector(shVT, loc, shifts);
			factor = dag.GetBuildVector(type, loc, factors);
		}
		else if (op1.Opcode == ISD.SPLAT_VECTOR)
		{
			shift = dag.GetSplatVector(shVT, loc, shifts[0]);
			factor = dag.GetSplatVector(type, loc, factors[0]);
		}
		else
		{
			shift = shifts[0];
			factor = factors[0];
		}
		var res = n[0];
		if (useSRL)
		{
			res = dag.GetNode(ISD.SRL, loc, type, res, shift, .Exact);
			created.Add(res.mNode);
		}
		return dag.GetNode(ISD.MUL, loc, type, res, factor);
	}

	public virtual SDValue BuildSDIVPow2(SDNode n, APInt divisor, SelectionDAG dag, List<SDNode> created)
	{
		let attr = dag.mMF.mSource.mAttributes;
		if (IsIntDivCheap(n.GetType(0), attr))
			return SDValue(n, 0);
		// Lower SDIV as SDIV
		return default;
	}

	public virtual SDValue BuildSREMPow2(SDNode n, APInt divisor, SelectionDAG dag, List<SDNode> created)
	{
		let attr = dag.mMF.mSource.mAttributes;
		if (IsIntDivCheap(n.GetType(0), attr))
			return SDValue(n, 0);
		// Lower SREM as SREM
		return default;
	}

	/// Build sdiv by power-of-2 with conditional move instructions
	/// Ref: "Hacker's Delight" by Henry Warren 10-1
	/// If conditional move/branch is preferred, we lower sdiv x, +/-2**k into:
	///   bgez x, label
	///   add x, x, 2**k-1
	/// label:
	///   sra res, x, k
	///   neg res, res (when the divisor is negative)
	public SDValue BuildSDIVPow2WithCMov(SDNode n, APInt divisor, SelectionDAG dag, List<SDNode> created)
	{
		let lg2 = divisor.CountTrailingZeros();
		let type = n.GetType(0);
		SDLoc loc = n;
		let n0 = n[0];
		let zero = dag.GetConstant(0, loc, type);
		let lg2Mask = APInt.LowBitsSet(type.Bits, lg2);
		let pow2MinusOne = dag.GetConstant(lg2Mask, loc, type);
		// If N0 is negative, we need to add (Pow2 - 1) to it before shifting right.
		let ccvt = GetSetCCResultType(dag.mDataLayout, type);
		let cmp = dag.GetSetCC(loc, ccvt, n0, zero, CondCode.SETLT);
		let add = dag.GetNode(ISD.ADD, loc, type, n0, pow2MinusOne);
		let cMov = dag.GetNode(ISD.SELECT, loc, type, cmp, add, n0);
		created.Add(cmp.mNode);
		created.Add(add.mNode);
		created.Add(cMov.mNode);
		// Divide by pow2.
		let sra = dag.GetNode(ISD.SRA, loc, type, cMov, dag.GetShiftAmountConstant((uint64)lg2, type, loc));
		// If we're dividing by a positive value, we're done.  Otherwise, we must
		// negate the result.
		if (divisor.IsNegative == false)
			return sra;
		created.Add(sra.mNode);
		return dag.GetNode(ISD.SUB, loc, type, zero, sra);
	}

	/// Given an ISD::SDIV node expressing a divide by constant,
	/// return a DAG expression to select that will generate the same value by
	/// multiplying by a magic number.
	/// Ref: "Hacker's Delight" or "The PowerPC Compiler Writer's Guide".
	public SDValue BuildSDIV(SDNode n, SelectionDAG dag, bool isAfterLegalization, bool isAfterLegalTypes, List<SDNode> created)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let svt = type.Scalar;
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		let shSVT = shVT.Scalar;
		int eltBits = type.ScalarBits;
		EVT mulVT = default;
		// Check to see if we can do this.
		// FIXME: We should be more aggressive here.
		if (!IsTypeLegal(type))
		{
			// Limit this to simple scalars for now.
			if (type.IsVector || !type.IsSimple)
				return default;
			// If this type will be promoted to a large enough type with a legal
			// multiply operation, we can go ahead and do this transform.
			if (GetTypeAction(type.Simple) != LegalizeTypeAction.PromoteInteger)
				return default;
			mulVT = GetTypeToTransformTo(type);
			if ((mulVT.Bits < (2 * eltBits)) || !IsOperationLegal(ISD.MUL, mulVT))
				return default;
		}
		// If the sdiv has an 'exact' bit we can use a simpler lowering.
		if (n.mFlags.Has(.Exact))
			return BuildExactSDIV(this, n, loc, dag, created);
		let magicFactors = scope List<SDValue>();
		let factors = scope List<SDValue>();
		let shifts = scope List<SDValue>();
		let shiftMasks = scope List<SDValue>();
		bool BuildSDIVPattern(ConstantSDNode c)
		{
			if (c.IsZero)
				return false;
			// Truncate the divisor to the target scalar type in case it was promoted
			// during type legalization.
			let divisor = c.APIntValue.Trunc(eltBits);
			var magics = SignedDivisionByConstantInfo.Get(divisor);
			int numeratorFactor = 0;
			int shiftMask = -1;
			if (divisor.IsOne || divisor.IsAllOnes)
			{
				// If d is +1/-1, we just multiply the numerator by +1/-1.
				numeratorFactor = divisor.SExtValue;
				magics.mMagic = APInt.Zero(divisor.Width);
				magics.mShiftAmount = 0;
				shiftMask = 0;
			}
			else if (divisor.IsStrictlyPositive && magics.mMagic.IsNegative)
			{
				// If d > 0 and m < 0, add the numerator.
				numeratorFactor = 1;
			}
			else if (divisor.IsNegative && magics.mMagic.IsStrictlyPositive)
			{
				// If d < 0 and m > 0, subtract the numerator.
				numeratorFactor = -1;
			}
			magicFactors.Add(dag.GetConstant(magics.mMagic, loc, svt));
			factors.Add(dag.GetSignedConstant(numeratorFactor, loc, svt));
			shifts.Add(dag.GetConstant((uint64)magics.mShiftAmount, loc, shSVT));
			shiftMasks.Add(dag.GetSignedConstant(shiftMask, loc, svt));
			return true;
		}
		let n0 = n[0];
		let n1 = n[1];
		// Collect the shifts / magic values from each element.
		if (!SDPattern.MatchUnaryPredicate(n1, scope => BuildSDIVPattern, false, true))
			return default;
		SDValue magicFactor = default;
		SDValue factor = default;
		SDValue shift = default;
		SDValue shiftMask = default;
		if (n1.Opcode == ISD.BUILD_VECTOR)
		{
			magicFactor = dag.GetBuildVector(type, loc, magicFactors);
			factor = dag.GetBuildVector(type, loc, factors);
			shift = dag.GetBuildVector(shVT, loc, shifts);
			shiftMask = dag.GetBuildVector(type, loc, shiftMasks);
		}
		else if (n1.Opcode == ISD.SPLAT_VECTOR)
		{
			magicFactor = dag.GetSplatVector(type, loc, magicFactors[0]);
			factor = dag.GetSplatVector(type, loc, factors[0]);
			shift = dag.GetSplatVector(shVT, loc, shifts[0]);
			shiftMask = dag.GetSplatVector(type, loc, shiftMasks[0]);
		}
		else
		{
			magicFactor = magicFactors[0];
			factor = factors[0];
			shift = shifts[0];
			shiftMask = shiftMasks[0];
		}
		// Multiply the numerator (operand 0) by the magic value.
		// FIXME: We should support doing a MUL in a wider type.
		SDValue GetMULHS(SDValue x, SDValue y)
		{
			var y;
			var x;
			// If the type isn't legal, use a wider mul of the type calculated
			// earlier.
			if (!IsTypeLegal(type))
			{
				x = dag.GetNode(ISD.SIGN_EXTEND, loc, mulVT, x);
				y = dag.GetNode(ISD.SIGN_EXTEND, loc, mulVT, y);
				y = dag.GetNode(ISD.MUL, loc, mulVT, x, y);
				y = dag.GetNode(ISD.SRL, loc, mulVT, y, dag.GetShiftAmountConstant((uint64)eltBits, mulVT, loc));
				return dag.GetNode(ISD.TRUNCATE, loc, type, y);
			}
			if (IsOperationLegalOrCustom(ISD.MULHS, type, isAfterLegalization))
				return dag.GetNode(ISD.MULHS, loc, type, x, y);
			if (IsOperationLegalOrCustom(ISD.SMUL_LOHI, type, isAfterLegalization))
			{
				let loHi = dag.GetNode(ISD.SMUL_LOHI, loc, dag.GetVTList(type, type), SDValue[2](x, y));
				return SDValue(loHi.mNode, 1);
			}
			// If type twice as wide legal, widen and use a mul plus a shift.
			int size = type.ScalarBits;
			let wideVT = type.ChangeElementType(EVT.Integer(size * 2));
			// Some targets like AMDGPU try to go from SDIV to SDIVREM which is then
			// custom lowered. This is very expensive so avoid it at all costs for
			// constant divisors.
			if ((!isAfterLegalTypes && IsOperationExpand(ISD.SDIV, type) &&
				IsOperationCustom(ISD.SDIVREM, type.Scalar)) || IsOperationLegalOrCustom(ISD.MUL, wideVT))
			{
				x = dag.GetNode(ISD.SIGN_EXTEND, loc, wideVT, x);
				y = dag.GetNode(ISD.SIGN_EXTEND, loc, wideVT, y);
				y = dag.GetNode(ISD.MUL, loc, wideVT, x, y);
				y = dag.GetNode(ISD.SRL, loc, wideVT, y, dag.GetShiftAmountConstant((uint64)eltBits, wideVT, loc));
				return dag.GetNode(ISD.TRUNCATE, loc, type, y);
			}
			return default;
		}
		var q = GetMULHS(n0, magicFactor);
		if (!q.IsValid)
			return default;
		created.Add(q.mNode);
		// (Optionally) Add/subtract the numerator using Factor.
		factor = dag.GetNode(ISD.MUL, loc, type, n0, factor);
		created.Add(factor.mNode);
		q = dag.GetNode(ISD.ADD, loc, type, q, factor);
		created.Add(q.mNode);
		// Shift right algebraic by shift value.
		q = dag.GetNode(ISD.SRA, loc, type, q, shift);
		created.Add(q.mNode);
		// Extract the sign bit, mask it and add it to the quotient.
		let signShift = dag.GetConstant((uint64)(eltBits - 1), loc, shVT);
		var t = dag.GetNode(ISD.SRL, loc, type, q, signShift);
		created.Add(t.mNode);
		t = dag.GetNode(ISD.AND, loc, type, t, shiftMask);
		created.Add(t.mNode);
		return dag.GetNode(ISD.ADD, loc, type, q, t);
	}

	/// Given an ISD::UDIV node expressing a divide by constant,
	/// return a DAG expression to select that will generate the same value by
	/// multiplying by a magic number.
	/// Ref: "Hacker's Delight" or "The PowerPC Compiler Writer's Guide".
	public SDValue BuildUDIV(SDNode n, SelectionDAG dag, bool isAfterLegalization, bool isAfterLegalTypes, List<SDNode> created)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var svt = type.Scalar;
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		var shSVT = shVT.Scalar;
		int eltBits = type.ScalarBits;
		EVT mulVT = default;
		// Check to see if we can do this.
		// FIXME: We should be more aggressive here.
		if (!IsTypeLegal(type))
		{
			// Limit this to simple scalars for now.
			if (type.IsVector || !type.IsSimple)
				return default;
			// If this type will be promoted to a large enough type with a legal
			// multiply operation, we can go ahead and do this transform.
			if (GetTypeAction(type.Simple) != LegalizeTypeAction.PromoteInteger)
				return default;
			mulVT = GetTypeToTransformTo(type);
			if ((mulVT.Bits < (2 * eltBits)) || !IsOperationLegal(ISD.MUL, mulVT))
				return default;
		}
		// If the udiv has an 'exact' bit we can use a simpler lowering.
		if (n.mFlags.Has(.Exact))
			return BuildExactUDIV(this, n, loc, dag, created);
		let n0 = n[0];
		let n1 = n[1];
		// Try to use leading zeros of the dividend to reduce the multiplier and
		// avoid expensive fixups.
		let knownLeadingZeros = dag.ComputeKnownBits(n0).CountMinLeadingZeros;
		// If we're after type legalization and SVT is not legal, use the
		// promoted type for creating constants to avoid creating nodes with
		// illegal types.
		if (isAfterLegalTypes && type.IsVector)
		{
			svt = GetTypeToTransformTo(svt);
			if (svt.BitsLT(type.Scalar))
				return default;
			shSVT = GetTypeToTransformTo(shSVT);
			if (shSVT.BitsLT(shVT.Scalar))
				return default;
		}
		int svtBits = svt.Bits;
		var useNPQ = false;
		var usePreShift = false;
		var usePostShift = false;
		let preShifts = scope List<SDValue>();
		let postShifts = scope List<SDValue>();
		let magicFactors = scope List<SDValue>();
		let npqFactors = scope List<SDValue>();
		bool BuildUDIVPattern(ConstantSDNode c)
		{
			if (c.IsZero)
				return false;
			// Truncate the divisor to the target scalar type in case it was promoted
			// during type legalization.
			let divisor = c.APIntValue.Trunc(eltBits);
			SDValue preShift = default;
			SDValue magicFactor = default;
			SDValue npqFactor = default;
			SDValue postShift = default;
			// Magic algorithm doesn't work for division by 1. We need to emit a select
			// at the end.
			if (divisor.IsOne)
			{
				preShift = postShift = dag.GetUndef(shSVT);
				magicFactor = npqFactor = dag.GetUndef(svt);
			}
			else
			{
				let magics = UnsignedDivisionByConstantInfo.Get(divisor, Math.Min(knownLeadingZeros, divisor.CountLeadingZeros()));
				magicFactor = dag.GetConstant(magics.mMagic.ZExt(svtBits), loc, svt);
				preShift = dag.GetConstant((uint64)magics.mPreShift, loc, shSVT);
				postShift = dag.GetConstant((uint64)magics.mPostShift, loc, shSVT);
				npqFactor = dag.GetConstant(magics.mIsAdd ? APInt.OneBit(svtBits, eltBits - 1) : APInt.Zero(svtBits), loc, svt);
				useNPQ |= magics.mIsAdd;
				usePreShift |= magics.mPreShift != 0;
				usePostShift |= magics.mPostShift != 0;
			}
			preShifts.Add(preShift);
			magicFactors.Add(magicFactor);
			npqFactors.Add(npqFactor);
			postShifts.Add(postShift);
			return true;
		}
		// Collect the shifts/magic values from each element.
		if (!SDPattern.MatchUnaryPredicate(n1, scope => BuildUDIVPattern, false, true))
			return default;
		SDValue preShift = default;
		SDValue postShift = default;
		SDValue magicFactor = default;
		SDValue npqFactor = default;
		if (n1.Opcode == ISD.BUILD_VECTOR)
		{
			preShift = dag.GetBuildVector(shVT, loc, preShifts);
			magicFactor = dag.GetBuildVector(type, loc, magicFactors);
			npqFactor = dag.GetBuildVector(type, loc, npqFactors);
			postShift = dag.GetBuildVector(shVT, loc, postShifts);
		}
		else if (n1.Opcode == ISD.SPLAT_VECTOR)
		{
			preShift = dag.GetSplatVector(shVT, loc, preShifts[0]);
			magicFactor = dag.GetSplatVector(type, loc, magicFactors[0]);
			npqFactor = dag.GetSplatVector(type, loc, npqFactors[0]);
			postShift = dag.GetSplatVector(shVT, loc, postShifts[0]);
		}
		else
		{
			preShift = preShifts[0];
			magicFactor = magicFactors[0];
			postShift = postShifts[0];
		}
		var q = n0;
		if (usePreShift)
		{
			q = dag.GetNode(ISD.SRL, loc, type, q, preShift);
			created.Add(q.mNode);
		}
		// FIXME: We should support doing a MUL in a wider type.
		SDValue GetMULHU(SDValue x, SDValue y)
		{
			var y;
			var x;
			// If the type isn't legal, use a wider mul of the type calculated
			// earlier.
			if (!IsTypeLegal(type))
			{
				x = dag.GetNode(ISD.ZERO_EXTEND, loc, mulVT, x);
				y = dag.GetNode(ISD.ZERO_EXTEND, loc, mulVT, y);
				y = dag.GetNode(ISD.MUL, loc, mulVT, x, y);
				y = dag.GetNode(ISD.SRL, loc, mulVT, y, dag.GetShiftAmountConstant((uint64)eltBits, mulVT, loc));
				return dag.GetNode(ISD.TRUNCATE, loc, type, y);
			}
			if (IsOperationLegalOrCustom(ISD.MULHU, type, isAfterLegalization))
				return dag.GetNode(ISD.MULHU, loc, type, x, y);
			if (IsOperationLegalOrCustom(ISD.UMUL_LOHI, type, isAfterLegalization))
			{
				let loHi = dag.GetNode(ISD.UMUL_LOHI, loc, dag.GetVTList(type, type), SDValue[2](x, y));
				return SDValue(loHi.mNode, 1);
			}
			// If type twice as wide legal, widen and use a mul plus a shift.
			int size = type.ScalarBits;
			let wideVT = type.ChangeElementType(EVT.Integer(size * 2));
			// Some targets like AMDGPU try to go from UDIV to UDIVREM which is then
			// custom lowered. This is very expensive so avoid it at all costs for
			// constant divisors.
			if ((!isAfterLegalTypes && IsOperationExpand(ISD.UDIV, type) &&
				IsOperationCustom(ISD.UDIVREM, type.Scalar)) || IsOperationLegalOrCustom(ISD.MUL, wideVT))
			{
				x = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, x);
				y = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, y);
				y = dag.GetNode(ISD.MUL, loc, wideVT, x, y);
				y = dag.GetNode(ISD.SRL, loc, wideVT, y, dag.GetShiftAmountConstant((uint64)eltBits, wideVT, loc));
				return dag.GetNode(ISD.TRUNCATE, loc, type, y);
			}
			return default;
			// No mulhu or equivalent
		}
		// Multiply the numerator (operand 0) by the magic value.
		q = GetMULHU(q, magicFactor);
		if (!q.IsValid)
			return default;
		created.Add(q.mNode);
		if (useNPQ)
		{
			var npq = dag.GetNode(ISD.SUB, loc, type, n0, q);
			created.Add(npq.mNode);
			// For vectors we might have a mix of non-NPQ/NPQ paths, so use
			// MULHU to act as a SRL-by-1 for NPQ, else multiply by zero.
			if (type.IsVector)
				npq = GetMULHU(npq, npqFactor);
			else
				npq = dag.GetNode(ISD.SRL, loc, type, npq, dag.GetConstant(1, loc, shVT));
			created.Add(npq.mNode);
			q = dag.GetNode(ISD.ADD, loc, type, npq, q);
			created.Add(q.mNode);
		}
		if (usePostShift)
		{
			q = dag.GetNode(ISD.SRL, loc, type, q, postShift);
			created.Add(q.mNode);
		}
		let setCCVT = GetSetCCResultType(dag.mDataLayout, type);
		let one = dag.GetConstant(1, loc, type);
		let isOne = dag.GetSetCC(loc, setCCVT, n1, one, CondCode.SETEQ);
		return dag.GetSelect(loc, type, isOne, n0, q);
	}

	/// If all values in Values that *don't* match the predicate are same 'splat'
	/// value, then replace all values with that splat value.
	/// Else, if AlternativeReplacement was provided, then replace all values that
	/// do match predicate with AlternativeReplacement value.
	public static void TurnVectorIntoSplatVector(Span<SDValue> values, delegate bool(SDValue) predicate, SDValue alternativeReplacement = default)
	{
		SDValue replacement = default;
		// Is there a value for which the Predicate does *NOT* match? What is it?
		SDValue splatValue = default;
		for (let value in values)
		{
			if (!predicate(value))
			{
				splatValue = value;
				break;
			}
		}
		if (splatValue.IsValid)
		{
			// Does Values consist only of SplatValue's and values matching Predicate?
			replacement = splatValue;
			for (let value in values)
			{
				if ((value != splatValue) && !predicate(value))
				{
					replacement = default;
					break;
				}
			}
		}
		if (!replacement.IsValid)
		{
			// Oops, we did not find the "baseline" splat value.
			if (!alternativeReplacement.IsValid)
				return;
			// Nothing to do.
			// Let's replace with provided value then.
			replacement = alternativeReplacement;
		}
		for (var value in ref values)
		{
			if (predicate(value))
				value = replacement;
		}
	}

	/// Given an ISD::UREM used only by an ISD::SETEQ or ISD::SETNE
	/// where the divisor is constant and the comparison target is zero,
	/// return a DAG expression that will generate the same comparison result
	/// using only multiplications, additions and shifts/rotations.
	/// Ref: "Hacker's Delight" 10-17.
	public SDValue BuildUREMEqFold(EVT setccvt, SDValue remNode, SDValue compTargetNode, CondCode cond, DAGCombinerInfo dci, SDLoc loc)
	{
		let built = scope List<SDNode>();
		let folded = PrepareUREMEqFold(setccvt, remNode, compTargetNode, cond, dci, loc, built);
		if (folded.IsValid)
		{
			for (let n in built)
				dci.AddToWorklist(n);
			return folded;
		}
		return default;
	}

	public SDValue PrepareUREMEqFold(EVT setccvt, SDValue remNode, SDValue compTargetNode, CondCode cond, DAGCombinerInfo dci, SDLoc loc, List<SDNode> created)
	{
		// fold (seteq/ne (urem N, D), 0) -> (setule/ugt (rotr (mul N, P), K), Q)
		// - D must be constant, with D = D0 * 2^K where D0 is odd
		// - P is the multiplicative inverse of D0 modulo 2^W
		// - Q = floor(((2^W) - 1) / D)
		// where W is the width of the common type of N and D.
		let dag = dci.mDAG;
		let type = remNode.Type;
		let svt = type.Scalar;
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		let shSVT = shVT.Scalar;
		// If MUL is unavailable, we cannot proceed in any case.
		if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.MUL, type))
			return default;
		var comparingWithAllZeros = true;
		var allComparisonsWithNonZerosAreTautological = true;
		var hadTautologicalLanes = false;
		var allLanesAreTautological = true;
		var hadEvenDivisor = false;
		var allDivisorsArePowerOfTwo = true;
		var hadTautologicalInvertedLanes = false;
		let pAmts = scope List<SDValue>();
		let kAmts = scope List<SDValue>();
		let qAmts = scope List<SDValue>();
		bool BuildUREMPattern(ConstantSDNode cDiv, ConstantSDNode cCmp)
		{
			// Division by 0 is UB. Leave it to be constant-folded elsewhere.
			if (cDiv.IsZero)
				return false;
			let d = cDiv.APIntValue;
			let cmp = cCmp.APIntValue;
			comparingWithAllZeros &= cmp.IsZero;
			// x u% C1` is *always* less than C1. So given `x u% C1 == C2`,
			// if C2 is not less than C1, the comparison is always false.
			// But we will only be able to produce the comparison that will give the
			// opposive tautological answer. So this lane would need to be fixed up.
			let tautologicalInvertedLane = d.ULe(cmp);
			hadTautologicalInvertedLanes |= tautologicalInvertedLane;
			// If all lanes are tautological (either all divisors are ones, or divisor
			// is not greater than the constant we are comparing with),
			// we will prefer to avoid the fold.
			let tautologicalLane = d.IsOne || tautologicalInvertedLane;
			hadTautologicalLanes |= tautologicalLane;
			allLanesAreTautological &= tautologicalLane;
			// If we are comparing with non-zero, we need'll need  to subtract said
			// comparison value from the LHS. But there is no point in doing that if
			// every lane where we are comparing with non-zero is tautological..
			if (!cmp.IsZero)
				allComparisonsWithNonZerosAreTautological &= tautologicalLane;
			// Decompose D into D0 * 2^K
			var k = d.CountTrailingZeros();
			let d0 = d.LShr(k);
			// D is even if it has trailing zeros.
			hadEvenDivisor |= k != 0;
			// D is a power-of-two if D0 is one.
			// If all divisors are power-of-two, we will prefer to avoid the fold.
			allDivisorsArePowerOfTwo &= d0.IsOne;
			// P = inv(D0, 2^W)
			// 2^W requires W + 1 bits, so we have to extend and then truncate.
			let w = d.Width;
			var p = d0.MultiplicativeInverse();
			// Q = floor((2^W - 1) u/ D)
			// R = ((2^W - 1) u% D)
			APInt q = default;
			APInt r = default;
			APInt.UDivRem(APInt.AllOnes(w), d, out q, out r);
			// If we are comparing with zero, then that comparison constant is okay,
			// else it may need to be one less than that.
			if (cmp.UGt(r))
				q -= APInt(w, 1);
			// If the lane is tautological the result can be constant-folded.
			if (tautologicalLane)
			{
				// Set P and K amount to a bogus values so we can try to splat them.
				p = APInt.Zero(w);
				k = -1;
				// And ensure that comparison constant is tautological,
				// it will always compare true/false.
				q = APInt.AllOnes(w);
			}
			pAmts.Add(dag.GetConstant(p, loc, svt));
			kAmts.Add(dag.GetConstant(APInt(shSVT.Bits, (uint64)k), loc, shSVT));
			qAmts.Add(dag.GetConstant(q, loc, svt));
			return true;
		}
		var n = remNode[0];
		let d = remNode[1];
		// Collect the values from each element.
		if (!SDPattern.MatchBinaryPredicate(d, compTargetNode, scope => BuildUREMPattern))
			return default;
		// If all lanes are tautological, the result can be constant-folded.
		if (allLanesAreTautological)
			return default;
		// If this is a urem by a powers-of-two, avoid the fold since it can be
		// best implemented as a bit test.
		if (allDivisorsArePowerOfTwo)
			return default;
		SDValue pVal = default;
		SDValue kVal = default;
		SDValue qVal = default;
		if (d.Opcode == ISD.BUILD_VECTOR)
		{
			if (hadTautologicalLanes)
			{
				// Try to turn PAmts into a splat, since we don't care about the values
				// that are currently '0'. If we can't, just keep '0'`s.
				TurnVectorIntoSplatVector(pAmts, scope => SDPattern.IsNullConstant);
				// Try to turn KAmts into a splat, since we don't care about the values
				// that are currently '-1'. If we can't, change them to '0'`s.
				TurnVectorIntoSplatVector(kAmts, scope => SDPattern.IsAllOnesConstant, dag.GetConstant(0, loc, shSVT));
			}
			pVal = dag.GetBuildVector(type, loc, pAmts);
			kVal = dag.GetBuildVector(shVT, loc, kAmts);
			qVal = dag.GetBuildVector(type, loc, qAmts);
		}
		else if (d.Opcode == ISD.SPLAT_VECTOR)
		{
			pVal = dag.GetSplatVector(type, loc, pAmts[0]);
			kVal = dag.GetSplatVector(shVT, loc, kAmts[0]);
			qVal = dag.GetSplatVector(type, loc, qAmts[0]);
		}
		else
		{
			pVal = pAmts[0];
			kVal = kAmts[0];
			qVal = qAmts[0];
		}
		if (!comparingWithAllZeros && !allComparisonsWithNonZerosAreTautological)
		{
			if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.SUB, type))
				return default;
			// FIXME: Could/should use `ISD::ADD`?
			n = dag.GetNode(ISD.SUB, loc, type, n, compTargetNode);
		}
		// (mul N, P)
		var op0 = dag.GetNode(ISD.MUL, loc, type, n, pVal);
		created.Add(op0.mNode);
		// Rotate right only if any divisor was even. We avoid rotates for all-odd
		// divisors as a performance improvement, since rotating by 0 is a no-op.
		if (hadEvenDivisor)
		{
			// We need ROTR to do this.
			if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.ROTR, type))
				return default;
			// UREM: (rotr (mul N, P), K)
			op0 = dag.GetNode(ISD.ROTR, loc, type, op0, kVal);
			created.Add(op0.mNode);
		}
		// UREM: (setule/setugt (rotr (mul N, P), K), Q)
		let newCC = dag.GetSetCC(loc, setccvt, op0, qVal, (cond == CondCode.SETEQ) ? CondCode.SETULE : CondCode.SETUGT);
		if (!hadTautologicalInvertedLanes)
			return newCC;
		// If any lanes previously compared always-false, the NewCC will give
		// always-true result for them, so we need to fixup those lanes.
		// Or the other way around for inequality predicate.
		created.Add(newCC.mNode);
		// x u% C1` is *always* less than C1. So given `x u% C1 == C2`,
		// if C2 is not less than C1, the comparison is always false.
		// But we have produced the comparison that will give the
		// opposive tautological answer. So these lanes would need to be fixed up.
		let tautologicalInvertedChannels = dag.GetSetCC(loc, setccvt, d, compTargetNode, CondCode.SETULE);
		created.Add(tautologicalInvertedChannels.mNode);
		// NOTE: we avoid letting illegal types through even if we're before legalize
		// ops – legalization has a hard time producing good code for this.
		if (IsOperationLegalOrCustom(ISD.VSELECT, setccvt))
		{
			// If we have a vector select, let's replace the comparison results in the
			// affected lanes with the correct tautological result.
			let replacement = dag.GetBoolConstant((cond == CondCode.SETEQ) ? false : true, loc, setccvt, setccvt);
			return dag.GetNode(ISD.VSELECT, loc, setccvt, tautologicalInvertedChannels, replacement, newCC);
		}
		// Else, we can just invert the comparison result in the appropriate lanes.
		// NOTE: see the note above VSELECT above.
		if (IsOperationLegalOrCustom(ISD.XOR, setccvt))
			return dag.GetNode(ISD.XOR, loc, setccvt, newCC, tautologicalInvertedChannels);
		return default;
		// Don't know how to lower.
	}

	/// Given an ISD::SREM used only by an ISD::SETEQ or ISD::SETNE
	/// where the divisor is constant and the comparison target is zero,
	/// return a DAG expression that will generate the same comparison result
	/// using only multiplications, additions and shifts/rotations.
	/// Ref: "Hacker's Delight" 10-17.
	public SDValue BuildSREMEqFold(EVT setccvt, SDValue remNode, SDValue compTargetNode, CondCode cond, DAGCombinerInfo dci, SDLoc loc)
	{
		let built = scope List<SDNode>();
		let folded = PrepareSREMEqFold(setccvt, remNode, compTargetNode, cond, dci, loc, built);
		if (folded.IsValid)
		{
			for (let n in built)
				dci.AddToWorklist(n);
			return folded;
		}
		return default;
	}

	public SDValue PrepareSREMEqFold(EVT setccvt, SDValue remNode, SDValue compTargetNode, CondCode cond, DAGCombinerInfo dci, SDLoc loc, List<SDNode> created)
	{
		// Derived from Hacker's Delight, 2nd Edition, by Hank Warren. Section 10-17.
		// Fold:
		//   (seteq/ne (srem N, D), 0)
		// To:
		//   (setule/ugt (rotr (add (mul N, P), A), K), Q)
		// - D must be constant, with D = D0 * 2^K where D0 is odd
		// - P is the multiplicative inverse of D0 modulo 2^W
		// - A = bitwiseand(floor((2^(W - 1) - 1) / D0), (-(2^k)))
		// - Q = floor((2 * A) / (2^K))
		// where W is the width of the common type of N and D.
		// When D is a power of two (and thus D0 is 1), the normal
		// formula for A and Q don't apply, because the derivation
		// depends on D not dividing 2^(W-1), and thus theorem ZRS
		// does not apply. This specifically fails when N = INT_MIN.
		// Instead, for power-of-two D, we use:
		// - A = 2^(W-1)
		// |-> Order-preserving map from [-2^(W-1), 2^(W-1) - 1] to [0,2^W - 1])
		// - Q = 2^(W-K) - 1
		// |-> Test that the top K bits are zero after rotation
		let dag = dci.mDAG;
		let type = remNode.Type;
		let svt = type.Scalar;
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		let shSVT = shVT.Scalar;
		// If we are after ops legalization, and MUL is unavailable, we can not
		// proceed.
		if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.MUL, type))
			return default;
		// TODO: Could support comparing with non-zero too.
		let compTarget = SDPattern.IsConstOrConstSplat(compTargetNode);
		if ((compTarget == null) || !compTarget.IsZero)
			return default;
		var hadIntMinDivisor = false;
		var hadOneDivisor = false;
		var allDivisorsAreOnes = true;
		var hadEvenDivisor = false;
		var needToApplyOffset = false;
		var allDivisorsArePowerOfTwo = true;
		let pAmts = scope List<SDValue>();
		let aAmts = scope List<SDValue>();
		let kAmts = scope List<SDValue>();
		let qAmts = scope List<SDValue>();
		bool BuildSREMPattern(ConstantSDNode c)
		{
			// Division by 0 is UB. Leave it to be constant-folded elsewhere.
			if (c.IsZero)
				return false;
			// FIXME: we don't fold `rem %X, -C` to `rem %X, C` in DAGCombine.
			// WARNING: this fold is only valid for positive divisors!
			var d = c.APIntValue;
			if (d.IsNegative)
				d.Negate();
			//  `rem %X, -C` is equivalent to `rem %X, C`
			hadIntMinDivisor |= d.IsSignedMin;
			// If all divisors are ones, we will prefer to avoid the fold.
			hadOneDivisor |= d.IsOne;
			allDivisorsAreOnes &= d.IsOne;
			// Decompose D into D0 * 2^K
			var k = d.CountTrailingZeros();
			let d0 = d.LShr(k);
			if (!d.IsSignedMin)
			{
				// D is even if it has trailing zeros; unless it's INT_MIN, in which case
				// we don't care about this lane in this fold, we'll special-handle it.
				hadEvenDivisor |= k != 0;
			}
			// D is a power-of-two if D0 is one. This includes INT_MIN.
			// If all divisors are power-of-two, we will prefer to avoid the fold.
			allDivisorsArePowerOfTwo &= d0.IsOne;
			// P = inv(D0, 2^W)
			// 2^W requires W + 1 bits, so we have to extend and then truncate.
			let w = d.Width;
			var p = d0.MultiplicativeInverse();
			// A = floor((2^(W - 1) - 1) / D0) & -2^K
			var a = APInt.SignedMax(w).UDiv(d0);
			a.ClearLowBits(k);
			if (!d.IsSignedMin)
			{
				// If divisor INT_MIN, then we don't care about this lane in this fold,
				// we'll special-handle it.
				needToApplyOffset |= !a.IsZero;
			}
			// Q = floor((2 * A) / (2^K))
			var q = APInt(w, 2) * a.UDiv(APInt.OneBit(w, k));
			// If D was a power of two, apply the alternate constant derivation.
			if (d0.IsOne)
			{
				// A = 2^(W-1)
				a = APInt.SignedMin(w);
				// - Q = 2^(W-K) - 1
				q = APInt.AllOnes(w - k).ZExt(w);
			}
			// If the divisor is 1 the result can be constant-folded. Likewise, we
			// don't care about INT_MIN lanes, those can be set to undef if appropriate.
			if (d.IsOne)
			{
				// Set P, A and K to a bogus values so we can try to splat them.
				p = APInt.Zero(w);
				a = APInt.AllOnes(w);
				k = -1;
				// x ?% 1 == 0  <-->  true  <-->  x u<= -1
				q = APInt.AllOnes(w);
			}
			pAmts.Add(dag.GetConstant(p, loc, svt));
			aAmts.Add(dag.GetConstant(a, loc, svt));
			kAmts.Add(dag.GetConstant(APInt(shSVT.Bits, (uint64)k), loc, shSVT));
			qAmts.Add(dag.GetConstant(q, loc, svt));
			return true;
		}
		let n = remNode[0];
		let d = remNode[1];
		// Collect the values from each element.
		if (!SDPattern.MatchUnaryPredicate(d, scope => BuildSREMPattern))
			return default;
		// If this is a srem by a one, avoid the fold since it can be constant-folded.
		if (allDivisorsAreOnes)
			return default;
		// If this is a srem by a powers-of-two (including INT_MIN), avoid the fold
		// since it can be best implemented as a bit test.
		if (allDivisorsArePowerOfTwo)
			return default;
		SDValue pVal = default;
		SDValue aVal = default;
		SDValue kVal = default;
		SDValue qVal = default;
		if (d.Opcode == ISD.BUILD_VECTOR)
		{
			if (hadOneDivisor)
			{
				// Try to turn PAmts into a splat, since we don't care about the values
				// that are currently '0'. If we can't, just keep '0'`s.
				TurnVectorIntoSplatVector(pAmts, scope => SDPattern.IsNullConstant);
				// Try to turn AAmts into a splat, since we don't care about the
				// values that are currently '-1'. If we can't, change them to '0'`s.
				TurnVectorIntoSplatVector(aAmts, scope => SDPattern.IsAllOnesConstant, dag.GetConstant(0, loc, svt));
				// Try to turn KAmts into a splat, since we don't care about the values
				// that are currently '-1'. If we can't, change them to '0'`s.
				TurnVectorIntoSplatVector(kAmts, scope => SDPattern.IsAllOnesConstant, dag.GetConstant(0, loc, shSVT));
			}
			pVal = dag.GetBuildVector(type, loc, pAmts);
			aVal = dag.GetBuildVector(type, loc, aAmts);
			kVal = dag.GetBuildVector(shVT, loc, kAmts);
			qVal = dag.GetBuildVector(type, loc, qAmts);
		}
		else if (d.Opcode == ISD.SPLAT_VECTOR)
		{
			pVal = dag.GetSplatVector(type, loc, pAmts[0]);
			aVal = dag.GetSplatVector(type, loc, aAmts[0]);
			kVal = dag.GetSplatVector(shVT, loc, kAmts[0]);
			qVal = dag.GetSplatVector(type, loc, qAmts[0]);
		}
		else
		{
			pVal = pAmts[0];
			aVal = aAmts[0];
			kVal = kAmts[0];
			qVal = qAmts[0];
		}
		// (mul N, P)
		var op0 = dag.GetNode(ISD.MUL, loc, type, n, pVal);
		created.Add(op0.mNode);
		if (needToApplyOffset)
		{
			// We need ADD to do this.
			if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.ADD, type))
				return default;
			// (add (mul N, P), A)
			op0 = dag.GetNode(ISD.ADD, loc, type, op0, aVal);
			created.Add(op0.mNode);
		}
		// Rotate right only if any divisor was even. We avoid rotates for all-odd
		// divisors as a performance improvement, since rotating by 0 is a no-op.
		if (hadEvenDivisor)
		{
			// We need ROTR to do this.
			if (!dci.IsBeforeLegalizeOps && !IsOperationLegalOrCustom(ISD.ROTR, type))
				return default;
			// SREM: (rotr (add (mul N, P), A), K)
			op0 = dag.GetNode(ISD.ROTR, loc, type, op0, kVal);
			created.Add(op0.mNode);
		}
		// SREM: (setule/setugt (rotr (add (mul N, P), A), K), Q)
		let fold = dag.GetSetCC(loc, setccvt, op0, qVal, (cond == CondCode.SETEQ) ? CondCode.SETULE : CondCode.SETUGT);
		// If we didn't have lanes with INT_MIN divisor, then we're done.
		if (!hadIntMinDivisor)
			return fold;
		// That fold is only valid for positive divisors. Which effectively means,
		// it is invalid for INT_MIN divisors. So if we have such a lane,
		// we must fix-up results for said lanes.
		// NOTE: we avoid letting illegal types through even if we're before legalize
		// ops – legalization has a hard time producing good code for the code that
		// follows.
		if (!IsOperationLegalOrCustom(ISD.SETCC, setccvt) || !IsOperationLegalOrCustom(ISD.AND, type) || !IsCondCodeLegalOrCustom(cond, type.Simple) ||
			!IsOperationLegalOrCustom(ISD.VSELECT, setccvt))
			return default;
		created.Add(fold.mNode);
		let intMin = dag.GetConstant(APInt.SignedMin(svt.ScalarBits), loc, type);
		let intMax = dag.GetConstant(APInt.SignedMax(svt.ScalarBits), loc, type);
		let zero = dag.GetConstant(APInt.Zero(svt.ScalarBits), loc, type);
		// Which lanes had INT_MIN divisors? Divisor is constant, so const-folded.
		let divisorIsIntMin = dag.GetSetCC(loc, setccvt, d, intMin, CondCode.SETEQ);
		created.Add(divisorIsIntMin.mNode);
		// (N s% INT_MIN) ==/!= 0  <-->  (N & INT_MAX) ==/!= 0
		let masked = dag.GetNode(ISD.AND, loc, type, n, intMax);
		created.Add(masked.mNode);
		let maskedIsZero = dag.GetSetCC(loc, setccvt, masked, zero, cond);
		created.Add(maskedIsZero.mNode);
		// To produce final result we need to blend 2 vectors: 'SetCC' and
		// 'MaskedIsZero'. If the divisor for channel was *NOT* INT_MIN, we pick
		// from 'Fold', else pick from 'MaskedIsZero'. Since 'DivisorIsIntMin' is
		// constant-folded, select can get lowered to a shuffle with constant mask.
		let blended = dag.GetNode(ISD.VSELECT, loc, setccvt, divisorIsIntMin, maskedIsZero, fold);
		return blended;
	}

	public virtual SDValue GetSqrtInputTest(SDValue op, SelectionDAG dag, DenormalMode mode)
	{
		SDLoc loc = op;
		let type = op.Type;
		let ccvt = GetSetCCResultType(dag.mDataLayout, type);
		let fpZero = dag.GetConstantFP(0.0, loc, type);
		// This is specifically a check for the handling of denormal inputs, not the
		// result.
		if ((mode.mInput == DenormalModeKind.PreserveSign) || (mode.mInput == DenormalModeKind.PositiveZero))
		{
			// Test = X == 0.0
			return dag.GetSetCC(loc, ccvt, op, fpZero, CondCode.SETEQ);
		}
		// Testing it with denormal inputs to avoid wrong estimate.
		// Test = fabs(X) < SmallestNormal
		let fltSem = type.FloatKind;
		let smallestNorm = APFloat.SmallestNormalized(fltSem);
		let normC = dag.GetConstantFP(smallestNorm, loc, type);
		let fabs = dag.GetNode(ISD.FABS, loc, type, op);
		return dag.GetSetCC(loc, ccvt, fabs, normC, CondCode.SETLT);
	}
}
