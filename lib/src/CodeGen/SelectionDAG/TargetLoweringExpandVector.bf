// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (expansion of saturating, vector and other operations)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	public SDValue LowerCmpEqZeroToCtlzSrl(SDValue op, SelectionDAG dag)
	{
		if (!IsCtlzFast())
			return default;
		let cc = ((CondCodeSDNode)op[2].mNode).mCondition;
		SDLoc loc = op;
		if (SDPattern.IsNullConstant(op[1]) && (cc == CondCode.SETEQ))
		{
			var type = op[0].Type;
			var zext = op[0];
			if (type.BitsLT(MVT.i32))
			{
				type = MVT.i32;
				zext = dag.GetNode(ISD.ZERO_EXTEND, loc, type, op[0]);
			}
			let log2b = MathExtras.Log2((uint32)type.Bits);
			let clz = dag.GetNode(ISD.CTLZ, loc, type, zext);
			let scc = dag.GetNode(ISD.SRL, loc, type, clz, dag.GetConstant((uint64)log2b, loc, MVT.i32));
			return dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, scc);
		}
		return default;
	}

	public SDValue ExpandIntMINMAX(SDNode node, SelectionDAG dag)
	{
		var op0 = node[0];
		let op1 = node[1];
		let type = op0.Type;
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		int32 opcode = node.mOpcode;
		SDLoc loc = node;
		// If both sign bits are zero, flip UMIN/UMAX <-> SMIN/SMAX if legal.
		int32 altOpcode = 0;
		switch (opcode)
		{
		case ISD.SMIN:
			altOpcode = ISD.UMIN;
		case ISD.SMAX:
			altOpcode = ISD.UMAX;
		case ISD.UMIN:
			altOpcode = ISD.SMIN;
		case ISD.UMAX:
			altOpcode = ISD.SMAX;
		default:
			Runtime.FatalError("Unknown MINMAX opcode");
		}
		if (IsOperationLegal(altOpcode, type) && dag.SignBitIsZero(op0) && dag.SignBitIsZero(op1))
			return dag.GetNode(altOpcode, loc, type, op0, op1);
		// umax(x,1) --> sub(x,cmpeq(x,0)) iff cmp result is allbits
		if ((opcode == ISD.UMAX) && SDPattern.IsOneOrOneSplat(op1, true) && (boolVT == type) && (GetBooleanContents(type) == BooleanContent.ZeroOrNegativeOne))
		{
			op0 = dag.GetFreeze(op0);
			let zero = dag.GetConstant(0, loc, type);
			return dag.GetNode(ISD.SUB, loc, type, op0, dag.GetSetCC(loc, type, op0, zero, CondCode.SETEQ));
		}
		// umin(x,y) -> sub(x,usubsat(x,y))
		// TODO: Missing freeze(Op0)?
		if ((opcode == ISD.UMIN) && IsOperationLegal(ISD.SUB, type) && IsOperationLegal(ISD.USUBSAT, type))
			return dag.GetNode(ISD.SUB, loc, type, op0, dag.GetNode(ISD.USUBSAT, loc, type, op0, op1));
		// umax(x,y) -> add(x,usubsat(y,x))
		// TODO: Missing freeze(Op0)?
		if ((opcode == ISD.UMAX) && IsOperationLegal(ISD.ADD, type) && IsOperationLegal(ISD.USUBSAT, type))
			return dag.GetNode(ISD.ADD, loc, type, op0, dag.GetNode(ISD.USUBSAT, loc, type, op1, op0));
		// FIXME: Should really try to split the vector in case it's legal on a
		// subvector.
		if (type.IsVector && !IsOperationLegalOrCustom(ISD.VSELECT, type))
			return dag.UnrollVectorOp(node);
		// Attempt to find an existing SETCC node that we can reuse.
		// TODO: Do we need a generic doesSETCCNodeExist?
		// TODO: Missing freeze(Op0)/freeze(Op1)?
		SDValue BuildMinMax(CondCode prefCC, CondCode altCC, CondCode prefCommuteCC, CondCode altCommuteCC)
		{
			let boolVTList = dag.GetVTList(boolVT);
			for (let cc in CondCode[?](prefCC, altCC))
			{
				if (dag.DoesNodeExist(ISD.SETCC, boolVTList, SDValue[?](op0, op1, dag.GetCondCode(cc))))
				{
					let cond = dag.GetSetCC(loc, boolVT, op0, op1, cc);
					return dag.GetSelect(loc, type, cond, op0, op1);
				}
			}
			for (let cc in CondCode[?](prefCommuteCC, altCommuteCC))
			{
				if (dag.DoesNodeExist(ISD.SETCC, boolVTList, SDValue[?](op0, op1, dag.GetCondCode(cc))))
				{
					let cond = dag.GetSetCC(loc, boolVT, op0, op1, cc);
					return dag.GetSelect(loc, type, cond, op1, op0);
				}
			}
			let cond = dag.GetSetCC(loc, boolVT, op0, op1, prefCC);
			return dag.GetSelect(loc, type, cond, op0, op1);
		}
		// Expand Y = MAX(A, B) -> Y = (A > B) ? A : B
		//                      -> Y = (A < B) ? B : A
		//                      -> Y = (A >= B) ? A : B
		//                      -> Y = (A <= B) ? B : A
		switch (opcode)
		{
		case ISD.SMAX:
			return BuildMinMax(CondCode.SETGT, CondCode.SETGE, CondCode.SETLT, CondCode.SETLE);
		case ISD.SMIN:
			return BuildMinMax(CondCode.SETLT, CondCode.SETLE, CondCode.SETGT, CondCode.SETGE);
		case ISD.UMAX:
			return BuildMinMax(CondCode.SETUGT, CondCode.SETUGE, CondCode.SETULT, CondCode.SETULE);
		case ISD.UMIN:
			return BuildMinMax(CondCode.SETULT, CondCode.SETULE, CondCode.SETUGT, CondCode.SETUGE);
		}
		Runtime.FatalError("How did we get here?");
	}

	public SDValue ExpandAddSubSat(SDNode node, SelectionDAG dag)
	{
		int32 opcode = node.mOpcode;
		var lhs = node[0];
		let rhs = node[1];
		let type = lhs.Type;
		SDLoc loc = node;
		// usub.sat(a, b) -> umax(a, b) - b
		if ((opcode == ISD.USUBSAT) && IsOperationLegal(ISD.UMAX, type))
		{
			let max = dag.GetNode(ISD.UMAX, loc, type, lhs, rhs);
			return dag.GetNode(ISD.SUB, loc, type, max, rhs);
		}
		// usub.sat(a, 1) -> sub(a, zext(a != 0))
		if ((opcode == ISD.USUBSAT) && SDPattern.IsOneOrOneSplat(rhs))
		{
			lhs = dag.GetFreeze(lhs);
			let zero = dag.GetConstant(0, loc, type);
			let boolVT = GetSetCCResultType(dag.mDataLayout, type);
			let isNonZero = dag.GetSetCC(loc, boolVT, lhs, zero, CondCode.SETNE);
			var subtrahend = dag.GetBoolExtOrTrunc(isNonZero, loc, type, boolVT);
			subtrahend = dag.GetNode(ISD.AND, loc, type, subtrahend, dag.GetConstant(1, loc, type));
			return dag.GetNode(ISD.SUB, loc, type, lhs, subtrahend);
		}
		// uadd.sat(a, b) -> umin(a, ~b) + b
		if ((opcode == ISD.UADDSAT) && IsOperationLegal(ISD.UMIN, type))
		{
			let invRHS = dag.GetNot(loc, rhs, type);
			let min = dag.GetNode(ISD.UMIN, loc, type, lhs, invRHS);
			return dag.GetNode(ISD.ADD, loc, type, min, rhs);
		}
		int32 overflowOp = 0;
		switch (opcode)
		{
		case ISD.SADDSAT:
			overflowOp = ISD.SADDO;
		case ISD.UADDSAT:
			overflowOp = ISD.UADDO;
		case ISD.SSUBSAT:
			overflowOp = ISD.SSUBO;
		case ISD.USUBSAT:
			overflowOp = ISD.USUBO;
		default:
			Runtime.FatalError("Expected method to receive signed or unsigned saturation addition or subtraction node.");
		}
		// FIXME: Should really try to split the vector in case it's legal on a
		// subvector.
		if (type.IsVector && !IsOperationLegalOrCustom(ISD.VSELECT, type))
			return dag.UnrollVectorOp(node);
		int bitWidth = lhs.ScalarBits;
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		var result = dag.GetNode(overflowOp, loc, dag.GetVTList(type, boolVT), lhs, rhs);
		let sumDiff = result.GetValue(0);
		let overflow = result.GetValue(1);
		let zero = dag.GetConstant(0, loc, type);
		let allOnes = dag.GetAllOnesConstant(loc, type);
		if (opcode == ISD.UADDSAT)
		{
			if (GetBooleanContents(type) == BooleanContent.ZeroOrNegativeOne)
			{
				// (LHS + RHS) | OverflowMask
				let overflowMask = dag.GetSExtOrTrunc(overflow, loc, type);
				return dag.GetNode(ISD.OR, loc, type, sumDiff, overflowMask);
			}
			// Overflow ? 0xffff.... : (LHS + RHS)
			return dag.GetSelect(loc, type, overflow, allOnes, sumDiff);
		}
		if (opcode == ISD.USUBSAT)
		{
			if (GetBooleanContents(type) == BooleanContent.ZeroOrNegativeOne)
			{
				// (LHS - RHS) & ~OverflowMask
				let overflowMask = dag.GetSExtOrTrunc(overflow, loc, type);
				let not = dag.GetNot(loc, overflowMask, type);
				return dag.GetNode(ISD.AND, loc, type, sumDiff, not);
			}
			// Overflow ? 0 : (LHS - RHS)
			return dag.GetSelect(loc, type, overflow, zero, sumDiff);
		}
		if ((opcode == ISD.SADDSAT) || (opcode == ISD.SSUBSAT))
		{
			let minVal = APInt.SignedMin(bitWidth);
			let maxVal = APInt.SignedMax(bitWidth);
			let knownLHS = dag.ComputeKnownBits(lhs);
			let knownRHS = dag.ComputeKnownBits(rhs);
			// If either of the operand signs are known, then they are guaranteed to
			// only saturate in one direction. If non-negative they will saturate
			// towards SIGNED_MAX, if negative they will saturate towards SIGNED_MIN.
			// In the case of ISD::SSUBSAT, 'x - y' is equivalent to 'x + (-y)', so the
			// sign of 'y' has to be flipped.
			let lhsIsNonNegative = knownLHS.IsNonNegative;
			let rhsIsNonNegative = (opcode == ISD.SADDSAT) ? knownRHS.IsNonNegative : knownRHS.IsNegative;
			if (lhsIsNonNegative || rhsIsNonNegative)
			{
				let satMax = dag.GetConstant(maxVal, loc, type);
				return dag.GetSelect(loc, type, overflow, satMax, sumDiff);
			}
			let lhsIsNegative = knownLHS.IsNegative;
			let rhsIsNegative = (opcode == ISD.SADDSAT) ? knownRHS.IsNegative : knownRHS.IsNonNegative;
			if (lhsIsNegative || rhsIsNegative)
			{
				let satMin = dag.GetConstant(minVal, loc, type);
				return dag.GetSelect(loc, type, overflow, satMin, sumDiff);
			}
		}
		// Overflow ? (SumDiff >> BW) ^ MinVal : SumDiff
		let minVal = APInt.SignedMin(bitWidth);
		let satMin = dag.GetConstant(minVal, loc, type);
		let shift = dag.GetNode(ISD.SRA, loc, type, sumDiff, dag.GetConstant((uint64)(bitWidth - 1), loc, type));
		result = dag.GetNode(ISD.XOR, loc, type, shift, satMin);
		return dag.GetSelect(loc, type, overflow, result, sumDiff);
	}

	public SDValue ExpandCMP(SDNode node, SelectionDAG dag)
	{
		int32 opcode = node.mOpcode;
		let lhs = node[0];
		let rhs = node[1];
		let type = lhs.Type;
		let resVT = node.GetType(0);
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		SDLoc loc = node;
		let ltPredicate = (opcode == ISD.UCMP) ? CondCode.SETULT : CondCode.SETLT;
		let gtPredicate = (opcode == ISD.UCMP) ? CondCode.SETUGT : CondCode.SETGT;
		var isLT = dag.GetSetCC(loc, boolVT, lhs, rhs, ltPredicate);
		var isGT = dag.GetSetCC(loc, boolVT, lhs, rhs, gtPredicate);
		// We can't perform arithmetic on i1 values. Extending them would
		// probably result in worse codegen, so let's just use two selects instead.
		// Some targets are also just better off using selects rather than subtraction
		// because one of the conditions can be merged with one of the selects.
		// And finally, if we don't know the contents of high bits of a boolean value
		// we can't perform any arithmetic either.
		if (PreferSelectsOverBooleanArithmetic(type) || (boolVT.ScalarBits == 1) || (GetBooleanContents(boolVT) == BooleanContent.Undefined))
		{
			let selectZeroOrOne = dag.GetSelect(loc, resVT, isGT, dag.GetConstant(1, loc, resVT), dag.GetConstant(0, loc, resVT));
			return dag.GetSelect(loc, resVT, isLT, dag.GetAllOnesConstant(loc, resVT), selectZeroOrOne);
		}
		if (GetBooleanContents(boolVT) == BooleanContent.ZeroOrNegativeOne)
			Swap!(isGT, isLT);
		return dag.GetSExtOrTrunc(dag.GetNode(ISD.SUB, loc, boolVT, isGT, isLT), loc, resVT);
	}

	public SDValue ExpandShlSat(SDNode node, SelectionDAG dag)
	{
		int32 opcode = node.mOpcode;
		let isSigned = opcode == ISD.SSHLSAT;
		let lhs = node[0];
		let rhs = node[1];
		let type = lhs.Type;
		SDLoc loc = node;
		if (type.IsVector && !IsOperationLegalOrCustom(ISD.VSELECT, type))
			return dag.UnrollVectorOp(node);
		// If LHS != (LHS << RHS) >> RHS, we have overflow and must saturate.
		int bw = type.ScalarBits;
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		let result = dag.GetNode(ISD.SHL, loc, type, lhs, rhs);
		let orig = dag.GetNode(isSigned ? ISD.SRA : ISD.SRL, loc, type, result, rhs);
		SDValue satVal = default;
		if (isSigned)
		{
			let satMin = dag.GetConstant(APInt.SignedMin(bw), loc, type);
			let satMax = dag.GetConstant(APInt.SignedMax(bw), loc, type);
			let cond = dag.GetSetCC(loc, boolVT, lhs, dag.GetConstant(0, loc, type), CondCode.SETLT);
			satVal = dag.GetSelect(loc, type, cond, satMin, satMax);
		}
		else
			satVal = dag.GetConstant(APInt.AllOnes(bw), loc, type);
		let cond = dag.GetSetCC(loc, boolVT, lhs, orig, CondCode.SETNE);
		return dag.GetSelect(loc, type, cond, satVal, result);
	}

	public void ForceExpandMultiply(SelectionDAG dag, SDLoc loc, bool signed, ref SDValue lo, ref SDValue hi, SDValue lhs, SDValue rhs, SDValue hiLHS = default,
		SDValue hiRHS = default)
	{
		let type = lhs.Type;
		// We'll expand the multiplication by brute force because we have no other
		// options. This is a trivially-generalized version of the code from
		// Hacker's Delight (itself derived from Knuth's Algorithm M from section
		// 4.3.1). If Signed is set, we can use arithmetic right shifts to propagate
		// sign bits while calculating the Hi half.
		int bits = type.Bits;
		int halfBits = bits / 2;
		let mask = dag.GetConstant(APInt.LowBitsSet(bits, halfBits), loc, type);
		let ll = dag.GetNode(ISD.AND, loc, type, lhs, mask);
		let rl = dag.GetNode(ISD.AND, loc, type, rhs, mask);
		let t = dag.GetNode(ISD.MUL, loc, type, ll, rl);
		let tl = dag.GetNode(ISD.AND, loc, type, t, mask);
		let shift = dag.GetShiftAmountConstant((uint64)halfBits, type, loc);
		// This is always an unsigned shift.
		let th = dag.GetNode(ISD.SRL, loc, type, t, shift);
		int32 shiftOpc = signed ? ISD.SRA : ISD.SRL;
		let lh = dag.GetNode(shiftOpc, loc, type, lhs, shift);
		let rh = dag.GetNode(shiftOpc, loc, type, rhs, shift);
		let u = dag.GetNode(ISD.ADD, loc, type, dag.GetNode(ISD.MUL, loc, type, lh, rl), th);
		let ul = dag.GetNode(ISD.AND, loc, type, u, mask);
		let uh = dag.GetNode(shiftOpc, loc, type, u, shift);
		let v = dag.GetNode(ISD.ADD, loc, type, dag.GetNode(ISD.MUL, loc, type, ll, rh), ul);
		let vh = dag.GetNode(shiftOpc, loc, type, v, shift);
		lo = dag.GetNode(ISD.ADD, loc, type, tl, dag.GetNode(ISD.SHL, loc, type, v, shift));
		hi = dag.GetNode(ISD.ADD, loc, type, dag.GetNode(ISD.MUL, loc, type, lh, rh), dag.GetNode(ISD.ADD, loc, type, uh, vh));
		// If HiLHS and HiRHS are set, multiply them by the opposite low part and add
		// the products to Hi.
		if (hiLHS.IsValid)
		{
			let rhll = dag.GetNode(ISD.MUL, loc, type, hiRHS, lhs);
			let rllh = dag.GetNode(ISD.MUL, loc, type, rhs, hiLHS);
			hi = dag.GetNode(ISD.ADD, loc, type, hi, dag.GetNode(ISD.ADD, loc, type, rhll, rllh));
		}
	}

	public void ForceExpandWideMUL(SelectionDAG dag, SDLoc loc, bool signed, SDValue lhs, SDValue rhs, ref SDValue lo, ref SDValue hi)
	{
		let type = lhs.Type;
		let wideVT = EVT.Integer(type.Bits * 2);
		// We can fall back to a libcall with an illegal type for the MUL if we
		// have a libcall big enough.
		var lc = RTLIB.UNKNOWN_LIBCALL;
		if (wideVT == MVT.i16)
			lc = RTLIB.MUL_I16;
		else if (wideVT == MVT.i32)
			lc = RTLIB.MUL_I32;
		else if (wideVT == MVT.i64)
			lc = RTLIB.MUL_I64;
		else if (wideVT == MVT.i128)
			lc = RTLIB.MUL_I128;
		let libcallImpl = lc;
		if (!HasLibcall(libcallImpl))
		{
			ForceExpandMultiply(dag, loc, signed, ref lo, ref hi, lhs, rhs);
			return;
		}
		SDValue hiLHS = default;
		SDValue hiRHS = default;
		if (signed)
		{
			// The high part is obtained by SRA'ing all but one of the bits of low
			// part.
			int loSize = type.Bits;
			let shift = dag.GetShiftAmountConstant((uint64)(loSize - 1), type, loc);
			hiLHS = dag.GetNode(ISD.SRA, loc, type, lhs, shift);
			hiRHS = dag.GetNode(ISD.SRA, loc, type, rhs, shift);
		}
		else
		{
			hiLHS = dag.GetConstant(0, loc, type);
			hiRHS = dag.GetConstant(0, loc, type);
		}
		// Attempt a libcall.
		SDValue ret = default;
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = signed;
		callOptions.mIsPostTypeLegalization = true;
		if (ShouldSplitFunctionArgumentsAsLittleEndian(dag.mDataLayout))
		{
			// Halves of WideVT are packed into registers in different order
			// depending on platform endianness. This is usually handled by
			// the C calling convention, but we can't defer to it in
			// the legalizer.
			SDValue[?] args = .(lhs, hiLHS, rhs, hiRHS);
			ret = MakeLibCall(dag, lc, wideVT, args, callOptions, loc).result;
		}
		else
		{
			SDValue[?] args = .(hiLHS, lhs, hiRHS, rhs);
			ret = MakeLibCall(dag, lc, wideVT, args, callOptions, loc).result;
		}
		if (!dag.mDataLayout.mBigEndian)
		{
			// Same as above.
			lo = ret[0];
			hi = ret[1];
		}
		else
		{
			lo = ret[1];
			hi = ret[0];
		}
	}

	public SDValue ExpandFixedPointMul(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let lhs = node[0];
		let rhs = node[1];
		let type = lhs.Type;
		int scale = (int)node.GetConstantOperand(2);
		let saturating = (node.mOpcode == ISD.SMULFIXSAT) || (node.mOpcode == ISD.UMULFIXSAT);
		let signed = (node.mOpcode == ISD.SMULFIX) || (node.mOpcode == ISD.SMULFIXSAT);
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		int vtSize = type.ScalarBits;
		if (scale == 0)
		{
			// [us]mul.fix(a, b, 0) -> mul(a, b)
			if (!saturating)
			{
				if (IsOperationLegalOrCustom(ISD.MUL, type))
					return dag.GetNode(ISD.MUL, loc, type, lhs, rhs);
			}
			else if (signed && IsOperationLegalOrCustom(ISD.SMULO, type))
			{
				var result = dag.GetNode(ISD.SMULO, loc, dag.GetVTList(type, boolVT), lhs, rhs);
				let product = result.GetValue(0);
				let overflow = result.GetValue(1);
				let zero = dag.GetConstant(0, loc, type);
				let minVal = APInt.SignedMin(vtSize);
				let maxVal = APInt.SignedMax(vtSize);
				let satMin = dag.GetConstant(minVal, loc, type);
				let satMax = dag.GetConstant(maxVal, loc, type);
				// Xor the inputs, if resulting sign bit is 0 the product will be
				// positive, else negative.
				let xor = dag.GetNode(ISD.XOR, loc, type, lhs, rhs);
				let prodNeg = dag.GetSetCC(loc, boolVT, xor, zero, CondCode.SETLT);
				result = dag.GetSelect(loc, type, prodNeg, satMin, satMax);
				return dag.GetSelect(loc, type, overflow, result, product);
			}
			else if (!signed && IsOperationLegalOrCustom(ISD.UMULO, type))
			{
				let result = dag.GetNode(ISD.UMULO, loc, dag.GetVTList(type, boolVT), lhs, rhs);
				let product = result.GetValue(0);
				let overflow = result.GetValue(1);
				let maxVal = APInt.AllOnes(vtSize);
				let satMax = dag.GetConstant(maxVal, loc, type);
				return dag.GetSelect(loc, type, overflow, satMax, product);
			}
		}
		// Get the upper and lower bits of the result.
		SDValue lo = default;
		SDValue hi = default;
		int32 loHiOp = signed ? ISD.SMUL_LOHI : ISD.UMUL_LOHI;
		int32 hiOp = signed ? ISD.MULHS : ISD.MULHU;
		var wideVT = EVT.Integer(vtSize * 2);
		if (type.IsVector)
			wideVT = EVT.Vector(wideVT, type.Count);
		if (IsOperationLegalOrCustom(loHiOp, type))
		{
			let result = dag.GetNode(loHiOp, loc, dag.GetVTList(type, type), lhs, rhs);
			lo = result.GetValue(0);
			hi = result.GetValue(1);
		}
		else if (IsOperationLegalOrCustom(hiOp, type))
		{
			lo = dag.GetNode(ISD.MUL, loc, type, lhs, rhs);
			hi = dag.GetNode(hiOp, loc, type, lhs, rhs);
		}
		else if (IsOperationLegalOrCustom(ISD.MUL, wideVT))
		{
			// Try for a multiplication using a wider type.
			int32 ext = signed ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			let lhsExt = dag.GetNode(ext, loc, wideVT, lhs);
			let rhsExt = dag.GetNode(ext, loc, wideVT, rhs);
			let res = dag.GetNode(ISD.MUL, loc, wideVT, lhsExt, rhsExt);
			lo = dag.GetNode(ISD.TRUNCATE, loc, type, res);
			let shifted = dag.GetNode(ISD.SRA, loc, wideVT, res, dag.GetShiftAmountConstant((uint64)vtSize, wideVT, loc));
			hi = dag.GetNode(ISD.TRUNCATE, loc, type, shifted);
		}
		else if (type.IsVector)
			return default;
		else
			ForceExpandWideMUL(dag, loc, signed, lhs, rhs, ref lo, ref hi);
		if (scale == vtSize)
			return hi;
		// The result will need to be shifted right by the scale since both operands
		// are scaled. The result is given to us in 2 halves, so we only want part of
		// both in the result.
		var result = dag.GetNode(ISD.FSHR, loc, type, hi, lo, dag.GetShiftAmountConstant((uint64)scale, type, loc));
		if (!saturating)
			return result;
		if (!signed)
		{
			// Unsigned overflow happened if the upper (VTSize - Scale) bits (of the
			// widened multiplication) aren't all zeroes.
			// Saturate to max if ((Hi >> Scale) != 0),
			// which is the same as if (Hi > ((1 << Scale) - 1))
			let maxVal = APInt.AllOnes(vtSize);
			let lowMask = dag.GetConstant(APInt.LowBitsSet(vtSize, scale), loc, type);
			result = dag.GetSelectCC(loc, hi, lowMask, dag.GetConstant(maxVal, loc, type), result, CondCode.SETUGT);
			return result;
		}
		// Signed overflow happened if the upper (VTSize - Scale + 1) bits (of the
		// widened multiplication) aren't all ones or all zeroes.
		let satMin = dag.GetConstant(APInt.SignedMin(vtSize), loc, type);
		let satMax = dag.GetConstant(APInt.SignedMax(vtSize), loc, type);
		if (scale == 0)
		{
			let sign = dag.GetNode(ISD.SRA, loc, type, lo, dag.GetShiftAmountConstant((uint64)(vtSize - 1), type, loc));
			let overflow = dag.GetSetCC(loc, boolVT, hi, sign, CondCode.SETNE);
			// Saturated to SatMin if wide product is negative, and SatMax if wide
			// product is positive ...
			let zero = dag.GetConstant(0, loc, type);
			let resultIfOverflow = dag.GetSelectCC(loc, hi, zero, satMin, satMax, CondCode.SETLT);
			// ... but only if we overflowed.
			return dag.GetSelect(loc, type, overflow, resultIfOverflow, result);
		}
		//  We handled Scale==0 above so all the bits to examine is in Hi.
		// Saturate to max if ((Hi >> (Scale - 1)) > 0),
		// which is the same as if (Hi > (1 << (Scale - 1)) - 1)
		let lowMask = dag.GetConstant(APInt.LowBitsSet(vtSize, scale - 1), loc, type);
		result = dag.GetSelectCC(loc, hi, lowMask, satMax, result, CondCode.SETGT);
		// Saturate to min if (Hi >> (Scale - 1)) < -1),
		// which is the same as if (HI < (-1 << (Scale - 1))
		let highMask = dag.GetConstant(APInt.HighBitsSet(vtSize, (vtSize - scale) + 1), loc, type);
		result = dag.GetSelectCC(loc, hi, highMask, satMin, result, CondCode.SETLT);
		return result;
	}

	public SDValue ExpandFixedPointDiv(int32 opcode, SDLoc loc, SDValue lhs, SDValue rhs, int scale, SelectionDAG dag)
	{
		var lhs;
		var rhs;
		let type = lhs.Type;
		let signed = (opcode == ISD.SDIVFIX) || (opcode == ISD.SDIVFIXSAT);
		let saturating = (opcode == ISD.SDIVFIXSAT) || (opcode == ISD.UDIVFIXSAT);
		let boolVT = GetSetCCResultType(dag.mDataLayout, type);
		// If there is enough room in the type to upscale the LHS or downscale the
		// RHS before the division, we can perform it in this type without having to
		// resize. For signed operations, the LHS headroom is the number of
		// redundant sign bits, and for unsigned ones it is the number of zeroes.
		// The headroom for the RHS is the number of trailing zeroes.
		int lhsLead = signed ? (dag.ComputeNumSignBits(lhs) - 1) : dag.ComputeKnownBits(lhs).CountMinLeadingZeros;
		let rhsTrail = dag.ComputeKnownBits(rhs).CountMinTrailingZeros;
		// For signed saturating operations, we need to be able to detect true integer
		// division overflow; that is, when you have MIN / -EPS. However, this
		// is undefined behavior and if we emit divisions that could take such
		// values it may cause undesired behavior (arithmetic exceptions on x86, for
		// example).
		// Avoid this by requiring an extra bit so that we never get this case.
		// FIXME: This is a bit unfortunate as it means that for an 8-bit 7-scale
		// signed saturating division, we need to emit a whopping 32-bit division.
		if ((lhsLead + rhsTrail) < (scale + ((saturating && signed) ? 1 : 0)))
			return default;
		let lhsShift = Math.Min(lhsLead, scale);
		int rhsShift = scale - lhsShift;
		// At this point, we know that if we shift the LHS up by LHSShift and the
		// RHS down by RHSShift, we can emit a regular division with a final scaling
		// factor of Scale.
		if (lhsShift != 0)
			lhs = dag.GetNode(ISD.SHL, loc, type, lhs, dag.GetShiftAmountConstant((uint64)lhsShift, type, loc));
		if (rhsShift != 0)
			rhs = dag.GetNode(signed ? ISD.SRA : ISD.SRL, loc, type, rhs, dag.GetShiftAmountConstant((uint64)rhsShift, type, loc));
		SDValue quot = default;
		if (signed)
		{
			// For signed operations, if the resulting quotient is negative and the
			// remainder is nonzero, subtract 1 from the quotient to round towards
			// negative infinity.
			SDValue rem = default;
			// FIXME: Ideally we would always produce an SDIVREM here, but if the
			// type isn't legal, SDIVREM cannot be expanded. There is no reason why
			// we couldn't just form a libcall, but the type legalizer doesn't do it.
			if (IsTypeLegal(type) && IsOperationLegalOrCustom(ISD.SDIVREM, type))
			{
				quot = dag.GetNode(ISD.SDIVREM, loc, dag.GetVTList(type, type), lhs, rhs);
				rem = quot.GetValue(1);
				quot = quot.GetValue(0);
			}
			else
			{
				quot = dag.GetNode(ISD.SDIV, loc, type, lhs, rhs);
				rem = dag.GetNode(ISD.SREM, loc, type, lhs, rhs);
			}
			let zero = dag.GetConstant(0, loc, type);
			let remNonZero = dag.GetSetCC(loc, boolVT, rem, zero, CondCode.SETNE);
			let lhsNeg = dag.GetSetCC(loc, boolVT, lhs, zero, CondCode.SETLT);
			let rhsNeg = dag.GetSetCC(loc, boolVT, rhs, zero, CondCode.SETLT);
			let quotNeg = dag.GetNode(ISD.XOR, loc, boolVT, lhsNeg, rhsNeg);
			let sub1 = dag.GetNode(ISD.SUB, loc, type, quot, dag.GetConstant(1, loc, type));
			quot = dag.GetSelect(loc, type, dag.GetNode(ISD.AND, loc, boolVT, remNonZero, quotNeg), sub1, quot);
		}
		else
			quot = dag.GetNode(ISD.UDIV, loc, type, lhs, rhs);
		return quot;
	}

	public void ExpandUADDSUBO(SDNode node, ref SDValue result, ref SDValue overflow, SelectionDAG dag)
	{
		SDLoc loc = node;
		let lhs = node[0];
		let rhs = node[1];
		let isAdd = node.mOpcode == ISD.UADDO;
		// If UADDO_CARRY/SUBO_CARRY is legal, use that instead.
		int32 opcCarry = isAdd ? ISD.UADDO_CARRY : ISD.USUBO_CARRY;
		if (IsOperationLegalOrCustom(opcCarry, node.GetType(0)))
		{
			let carryIn = dag.GetConstant(0, loc, node.GetType(1));
			let nodeCarry = dag.GetNode(opcCarry, loc, node.mTypes, SDValue[?](lhs, rhs, carryIn));
			result = SDValue(nodeCarry.mNode, 0);
			overflow = SDValue(nodeCarry.mNode, 1);
			return;
		}
		result = dag.GetNode(isAdd ? ISD.ADD : ISD.SUB, loc, lhs.Type, lhs, rhs);
		let resultType = node.GetType(1);
		let setCCType = GetSetCCResultType(dag.mDataLayout, node.GetType(0));
		SDValue setCC = default;
		if (isAdd && SDPattern.IsOneConstant(rhs))
		{
			// Special case: uaddo X, 1 overflowed if X+1 is 0. This potential reduces
			// the live range of X. We assume comparing with 0 is cheap.
			// The general case (X + C) < C is not necessarily beneficial. Although we
			// reduce the live range of X, we may introduce the materialization of
			// constant C.
			setCC = dag.GetSetCC(loc, setCCType, result, dag.GetConstant(0, loc, node.GetType(0)), CondCode.SETEQ);
		}
		else if (isAdd && SDPattern.IsAllOnesConstant(rhs))
		{
			// Special case: uaddo X, -1 overflows if X != 0.
			setCC = dag.GetSetCC(loc, setCCType, lhs, dag.GetConstant(0, loc, node.GetType(0)), CondCode.SETNE);
		}
		else
		{
			let cc = isAdd ? CondCode.SETULT : CondCode.SETUGT;
			setCC = dag.GetSetCC(loc, setCCType, result, lhs, cc);
		}
		overflow = dag.GetBoolExtOrTrunc(setCC, loc, resultType, resultType);
	}

	public void ExpandSADDSUBO(SDNode node, ref SDValue result, ref SDValue overflow, SelectionDAG dag)
	{
		SDLoc loc = node;
		let lhs = node[0];
		let rhs = node[1];
		let isAdd = node.mOpcode == ISD.SADDO;
		result = dag.GetNode(isAdd ? ISD.ADD : ISD.SUB, loc, lhs.Type, lhs, rhs);
		let resultType = node.GetType(1);
		let oType = GetSetCCResultType(dag.mDataLayout, node.GetType(0));
		// If SADDSAT/SSUBSAT is legal, compare results to detect overflow.
		int32 opcSat = isAdd ? ISD.SADDSAT : ISD.SSUBSAT;
		if (IsOperationLegal(opcSat, lhs.Type))
		{
			let sat = dag.GetNode(opcSat, loc, lhs.Type, lhs, rhs);
			let setCC = dag.GetSetCC(loc, oType, result, sat, CondCode.SETNE);
			overflow = dag.GetBoolExtOrTrunc(setCC, loc, resultType, resultType);
			return;
		}
		let zero = dag.GetConstant(0, loc, lhs.Type);
		// For an addition, the result should be less than one of the operands (LHS)
		// if and only if the other operand (RHS) is negative, otherwise there will
		// be overflow.
		// For a subtraction, the result should be less than one of the operands
		// (LHS) if and only if the other operand (RHS) is (non-zero) positive,
		// otherwise there will be overflow.
		let resultLowerThanLHS = dag.GetSetCC(loc, oType, result, lhs, CondCode.SETLT);
		let conditionRHS = dag.GetSetCC(loc, oType, rhs, zero, isAdd ? CondCode.SETLT : CondCode.SETGT);
		overflow = dag.GetBoolExtOrTrunc(dag.GetNode(ISD.XOR, loc, oType, conditionRHS, resultLowerThanLHS), loc, resultType, resultType);
	}

	public bool ExpandMULO(SDNode node, ref SDValue result, ref SDValue overflow, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let setCCVT = GetSetCCResultType(dag.mDataLayout, type);
		var lhs = node[0];
		var rhs = node[1];
		let isSigned = node.mOpcode == ISD.SMULO;
		// For power-of-two multiplications we can use a simpler shift expansion.
		let rhsc = SDPattern.IsConstOrConstSplat(rhs);
		if (rhsc != null)
		{
			let c = rhsc.APIntValue;
			// mulo(X, 1 << S) -> { X << S, (X << S) >> S != X }
			if (c.IsPowerOf2)
			{
				// smulo(x, signed_min) is same as umulo(x, signed_min).
				let useArithShift = isSigned && !c.IsSignedMin;
				let shiftAmt = dag.GetShiftAmountConstant((uint64)c.LogBase2, type, loc);
				result = dag.GetNode(ISD.SHL, loc, type, lhs, shiftAmt);
				overflow = dag.GetSetCC(loc, setCCVT, dag.GetNode(useArithShift ? ISD.SRA : ISD.SRL, loc, type, result, shiftAmt), lhs, CondCode.SETNE);
				return true;
			}
		}
		var wideVT = EVT.Integer(type.ScalarBits * 2);
		if (type.IsVector)
			wideVT = EVT.Vector(wideVT, type.Count);
		SDValue bottomHalf = default;
		SDValue topHalf = default;
		int32[3] ops = isSigned ? .(ISD.MULHS, ISD.SMUL_LOHI, ISD.SIGN_EXTEND) : .(ISD.MULHU, ISD.UMUL_LOHI, ISD.ZERO_EXTEND);
		if (IsOperationLegalOrCustom(ops[0], type))
		{
			bottomHalf = dag.GetNode(ISD.MUL, loc, type, lhs, rhs);
			topHalf = dag.GetNode(ops[0], loc, type, lhs, rhs);
		}
		else if (IsOperationLegalOrCustom(ops[1], type))
		{
			bottomHalf = dag.GetNode(ops[1], loc, dag.GetVTList(type, type), lhs, rhs);
			topHalf = bottomHalf.GetValue(1);
		}
		else if (IsTypeLegal(wideVT))
		{
			lhs = dag.GetNode(ops[2], loc, wideVT, lhs);
			rhs = dag.GetNode(ops[2], loc, wideVT, rhs);
			let mul = dag.GetNode(ISD.MUL, loc, wideVT, lhs, rhs);
			bottomHalf = dag.GetNode(ISD.TRUNCATE, loc, type, mul);
			let shiftAmt = dag.GetShiftAmountConstant((uint64)type.ScalarBits, wideVT, loc);
			topHalf = dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetNode(ISD.SRL, loc, wideVT, mul, shiftAmt));
		}
		else
		{
			if (type.IsVector)
				return false;
			ForceExpandWideMUL(dag, loc, isSigned, lhs, rhs, ref bottomHalf, ref topHalf);
		}
		result = bottomHalf;
		if (isSigned)
		{
			let shiftAmt = dag.GetShiftAmountConstant((uint64)(type.ScalarBits - 1), bottomHalf.Type, loc);
			let sign = dag.GetNode(ISD.SRA, loc, type, bottomHalf, shiftAmt);
			overflow = dag.GetSetCC(loc, setCCVT, topHalf, sign, CondCode.SETNE);
		}
		else
			overflow = dag.GetSetCC(loc, setCCVT, topHalf, dag.GetConstant(0, loc, type), CondCode.SETNE);
		// Truncate the result if SetCC returns a larger type than needed.
		let rType = node.GetType(1);
		if (rType.BitsLT(overflow.Type))
			overflow = dag.GetNode(ISD.TRUNCATE, loc, rType, overflow);
		return true;
	}

	public SDValue ExpandVecReduce(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		int32 baseOpcode = SDPattern.GetVecReduceBaseOpcode(node.mOpcode);
		var op = node[0];
		var type = op.Type;
		// Try to use a shuffle reduction for power of two vectors.
		if (type.IsPow2Vector)
		{
			while ((type.Count % 2 == 0))
			{
				let halfVT = type.HalfCount;
				if (!IsOperationLegalOrCustom(baseOpcode, halfVT))
					break;
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = dag.SplitVector(op, loc);
				op = dag.GetNode(baseOpcode, loc, halfVT, lo, hi, node.mFlags);
				type = halfVT;
				// Stop if splitting is enough to make the reduction legal.
				if (IsOperationLegalOrCustom(node.mOpcode, halfVT))
					return dag.GetNode(node.mOpcode, loc, node.GetType(0), op, node.mFlags);
			}
		}
		if (type.IsScalableVector)
			CodeGenError.Fatal("Expanding reductions for scalable vectors is undefined.");
		let eltVT = type.Scalar;
		let numElts = type.Count;
		let ops = scope List<SDValue>();
		dag.ExtractVectorElements(op, ops, 0, numElts);
		var res = ops[0];
		for (int i = 1; i < numElts; i++)
			res = dag.GetNode(baseOpcode, loc, eltVT, res, ops[i], node.mFlags);
		// Result type may be wider than element type.
		if (eltVT != node.GetType(0))
			res = dag.GetNode(ISD.ANY_EXTEND, loc, node.GetType(0), res);
		return res;
	}

	public SDValue ExpandVecReduceSeq(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let accOp = node[0];
		let vecOp = node[1];
		let flags = node.mFlags;
		let type = vecOp.Type;
		let eltVT = type.Scalar;
		if (type.IsScalableVector)
			Runtime.FatalError("Expanding reductions for scalable vectors is undefined.");
		let numElts = type.Count;
		let ops = scope List<SDValue>();
		dag.ExtractVectorElements(vecOp, ops, 0, numElts);
		int32 baseOpcode = SDPattern.GetVecReduceBaseOpcode(node.mOpcode);
		var res = accOp;
		for (int i < numElts)
			res = dag.GetNode(baseOpcode, loc, eltVT, res, ops[i], flags);
		return res;
	}

	public bool ExpandREM(SDNode node, ref SDValue result, SelectionDAG dag)
	{
		let type = node.GetType(0);
		SDLoc loc = node;
		let isSigned = node.mOpcode == ISD.SREM;
		int32 divOpc = isSigned ? ISD.SDIV : ISD.UDIV;
		int32 divRemOpc = isSigned ? ISD.SDIVREM : ISD.UDIVREM;
		let dividend = node[0];
		let divisor = node[1];
		if (IsOperationLegalOrCustom(divRemOpc, type))
		{
			let vts = dag.GetVTList(type, type);
			result = dag.GetNode(divRemOpc, loc, vts, dividend, divisor).GetValue(1);
			return true;
		}
		if (IsOperationLegalOrCustom(divOpc, type))
		{
			// X % Y -> X-X/Y*Y
			let divide = dag.GetNode(divOpc, loc, type, dividend, divisor);
			let mul = dag.GetNode(ISD.MUL, loc, type, divide, divisor);
			result = dag.GetNode(ISD.SUB, loc, type, dividend, mul);
			return true;
		}
		return false;
	}

	public SDValue ExpandFPTOINTSAT(SDNode node, SelectionDAG dag)
	{
		let isSigned = node.mOpcode == ISD.FP_TO_SINT_SAT;
		SDLoc loc = SDValue(node, 0);
		var src = node[0];
		// DstVT is the result type, while SatVT is the size to which we saturate
		var srcVT = src.Type;
		let dstVT = node.GetType(0);
		let satVT = ((VTSDNode)node[1].mNode).mVT;
		int satWidth = satVT.ScalarBits;
		int dstWidth = dstVT.ScalarBits;
		// Determine minimum and maximum integer values and their corresponding
		// floating-point values.
		APInt minInt = default;
		APInt maxInt = default;
		if (isSigned)
		{
			minInt = APInt.SignedMin(satWidth).SExt(dstWidth);
			maxInt = APInt.SignedMax(satWidth).SExt(dstWidth);
		}
		else
		{
			minInt = APInt.Zero(satWidth).ZExt(dstWidth);
			maxInt = APInt.AllOnes(satWidth).ZExt(dstWidth);
		}
		// We cannot risk emitting FP_TO_XINT nodes with a source VT of [b]f16, as
		// libcall emission cannot handle this. Large result types will fail.
		if ((srcVT == MVT.f16) || (srcVT == MVT.bf16))
		{
			src = dag.GetNode(ISD.FP_EXTEND, loc, MVT.f32, src);
			srcVT = src.Type;
		}
		let sem = srcVT.FloatKind;
		let minFloat = APFloat.FromInt(sem, minInt, isSigned, .TowardZero);
		let maxFloat = APFloat.FromInt(sem, maxInt, isSigned, .TowardZero);
		bool IsExact(APFloat rounded, APInt integer) => (rounded.ToInt(dstWidth, isSigned) case .Ok(let back)) && (back == integer);
		let areExactFloatBounds = IsExact(minFloat, minInt) && IsExact(maxFloat, maxInt);
		let minFloatNode = dag.GetConstantFP(minFloat, loc, srcVT);
		let maxFloatNode = dag.GetConstantFP(maxFloat, loc, srcVT);
		// If the integer bounds are exactly representable as floats and min/max are
		// legal, emit a min+max+fptoi sequence. Otherwise we have to use a sequence
		// of comparisons and selects.
		let minMaxLegal = IsOperationLegal(ISD.FMINNUM, srcVT) && IsOperationLegal(ISD.FMAXNUM, srcVT);
		if (areExactFloatBounds && minMaxLegal)
		{
			var clamped = src;
			// Clamp Src by MinFloat from below. If Src is NaN the result is MinFloat.
			clamped = dag.GetNode(ISD.FMAXNUM, loc, srcVT, clamped, minFloatNode);
			// Clamp by MaxFloat from above. NaN cannot occur.
			clamped = dag.GetNode(ISD.FMINNUM, loc, srcVT, clamped, maxFloatNode);
			// Convert clamped value to integer.
			let fpToInt = dag.GetNode(isSigned ? ISD.FP_TO_SINT : ISD.FP_TO_UINT, loc, dstVT, clamped);
			// In the unsigned case we're done, because we mapped NaN to MinFloat,
			// which will cast to zero.
			if (!isSigned)
				return fpToInt;
			// Otherwise, select 0 if Src is NaN.
			let zeroInt = dag.GetConstant(0, loc, dstVT);
			let setCCVT = GetSetCCResultType(dag.mDataLayout, srcVT);
			let isNan = dag.GetSetCC(loc, setCCVT, src, src, CondCode.SETUO);
			return dag.GetSelect(loc, dstVT, isNan, zeroInt, fpToInt);
		}
		let minIntNode = dag.GetConstant(minInt, loc, dstVT);
		let maxIntNode = dag.GetConstant(maxInt, loc, dstVT);
		// Result of direct conversion. The assumption here is that the operation is
		// non-trapping and it's fine to apply it to an out-of-range value if we
		// select it away later.
		let fpToInt = dag.GetNode(isSigned ? ISD.FP_TO_SINT : ISD.FP_TO_UINT, loc, dstVT, src);
		var select = fpToInt;
		let setCCVT = GetSetCCResultType(dag.mDataLayout, srcVT);
		// If Src ULT MinFloat, select MinInt. In particular, this also selects
		// MinInt if Src is NaN.
		let ult = dag.GetSetCC(loc, setCCVT, src, minFloatNode, CondCode.SETULT);
		select = dag.GetSelect(loc, dstVT, ult, minIntNode, select);
		// If Src OGT MaxFloat, select MaxInt.
		let ogt = dag.GetSetCC(loc, setCCVT, src, maxFloatNode, CondCode.SETOGT);
		select = dag.GetSelect(loc, dstVT, ogt, maxIntNode, select);
		// In the unsigned case we are done, because we mapped NaN to MinInt, which
		// is already zero.
		if (!isSigned)
			return select;
		// Otherwise, select 0 if Src is NaN.
		let zeroInt = dag.GetConstant(0, loc, dstVT);
		let isNan = dag.GetSetCC(loc, setCCVT, src, src, CondCode.SETUO);
		return dag.GetSelect(loc, dstVT, isNan, zeroInt, select);
	}

	public SDValue ExpandRoundInexactToOdd(EVT resultVT, SDValue op, SDLoc loc, SelectionDAG dag)
	{
		var op;
		let operandVT = op.Type;
		if (operandVT.Scalar == resultVT.Scalar)
			return op;
		let resultIntVT = resultVT.ChangeTypeToInteger();
		// We are rounding binary64/binary128 -> binary32 -> bfloat16. This
		// can induce double-rounding which may alter the results. We can
		// correct for this using a trick explained in: Boldo, Sylvie, and
		// Guillaume Melquiond. "When double rounding is odd." 17th IMACS
		// World Congress. 2005.
		let narrow = dag.GetFPExtendOrRound(op, loc, resultVT);
		let narrowAsWide = dag.GetFPExtendOrRound(narrow, loc, operandVT);
		// We can keep the narrow value as-is if narrowing was exact (no
		// rounding error), the wide value was NaN (the narrow value is also
		// NaN and should be preserved) or if we rounded to the odd value.
		let narrowBits = dag.GetNode(ISD.BITCAST, loc, resultIntVT, narrow);
		let one = dag.GetConstant(1, loc, resultIntVT);
		let negativeOne = dag.GetAllOnesConstant(loc, resultIntVT);
		let and = dag.GetNode(ISD.AND, loc, resultIntVT, narrowBits, one);
		let resultIntVTCCVT = GetSetCCResultType(dag.mDataLayout, and.Type);
		let zero = dag.GetConstant(0, loc, resultIntVT);
		// The result is already odd so we don't need to do anything.
		let alreadyOdd = dag.GetSetCC(loc, resultIntVTCCVT, and, zero, CondCode.SETNE);
		let wideSetCCVT = GetSetCCResultType(dag.mDataLayout, op.Type);
		// We keep results which are exact, odd or NaN.
		var keepNarrow = dag.GetSetCC(loc, wideSetCCVT, op, narrowAsWide, CondCode.SETUEQ);
		keepNarrow = dag.GetNode(ISD.OR, loc, wideSetCCVT, keepNarrow, alreadyOdd);
		// We morally performed a round-down if AbsNarrow is smaller than
		// AbsWide.
		let absWide = dag.GetNode(ISD.FABS, loc, operandVT, op);
		let absNarrowAsWide = dag.GetNode(ISD.FABS, loc, operandVT, narrowAsWide);
		let narrowIsRd = dag.GetSetCC(loc, wideSetCCVT, absWide, absNarrowAsWide, CondCode.SETOGT);
		// If the narrow value is odd or exact, pick it.
		// Otherwise, narrow is even and corresponds to either the rounded-up
		// or rounded-down value. If narrow is the rounded-down value, we want
		// the rounded-up value as it will be odd.
		let adjust = dag.GetSelect(loc, resultIntVT, narrowIsRd, one, negativeOne);
		let adjusted = dag.GetNode(ISD.ADD, loc, resultIntVT, narrowBits, adjust);
		op = dag.GetSelect(loc, resultIntVT, keepNarrow, narrowBits, adjusted);
		return dag.GetNode(ISD.BITCAST, loc, resultVT, op);
	}

	public SDValue ExpandFPROUND(SDNode node, SelectionDAG dag)
	{
		var op = node[0];
		let type = node.GetType(0);
		SDLoc loc = node;
		if (type.Scalar == MVT.bf16)
		{
			if (node.GetConstantOperand(1) == 1)
				return dag.GetNode(ISD.FP_TO_BF16, loc, type, node[0]);
			let operandVT = op.Type;
			let isNaN = dag.GetSetCC(loc, GetSetCCResultType(dag.mDataLayout, operandVT), op, op, CondCode.SETUO);
			// We are rounding binary64/binary128 -> binary32 -> bfloat16. This
			// can induce double-rounding which may alter the results. We can
			// correct for this using a trick explained in: Boldo, Sylvie, and
			// Guillaume Melquiond. "When double rounding is odd." 17th IMACS
			// World Congress. 2005.
			let f32 = type.ChangeElementType(MVT.f32);
			let i32 = f32.ChangeTypeToInteger();
			op = ExpandRoundInexactToOdd(f32, op, loc, dag);
			op = dag.GetNode(ISD.BITCAST, loc, i32, op);
			// Conversions should set NaN's quiet bit. This also prevents NaNs from
			// turning into infinities.
			let naN = dag.GetNode(ISD.OR, loc, i32, op, dag.GetConstant(0x400000, loc, i32));
			// Factor in the contribution of the low 16 bits.
			let one = dag.GetConstant(1, loc, i32);
			var lsb = dag.GetNode(ISD.SRL, loc, i32, op, dag.GetShiftAmountConstant(16, i32, loc));
			lsb = dag.GetNode(ISD.AND, loc, i32, lsb, one);
			let roundingBias = dag.GetNode(ISD.ADD, loc, i32, dag.GetConstant(0x7fff, loc, i32), lsb);
			let add = dag.GetNode(ISD.ADD, loc, i32, op, roundingBias);
			// Don't round if we had a NaN, we don't want to turn 0x7fffffff into
			// 0x80000000.
			op = dag.GetSelect(loc, i32, isNaN, naN, add);
			// Now that we have rounded, shift the bits into position.
			op = dag.GetNode(ISD.SRL, loc, i32, op, dag.GetShiftAmountConstant(16, i32, loc));
			op = dag.GetNode(ISD.BITCAST, loc, i32, op);
			let i16 = i32.ChangeElementType(MVT.i16);
			op = dag.GetNode(ISD.TRUNCATE, loc, i16, op);
			return dag.GetNode(ISD.BITCAST, loc, type, op);
		}
		return default;
	}

	public SDValue ExpandVectorSplice(SDNode node, SelectionDAG dag)
	{
		let type = node.GetType(0);
		let v1 = node[0];
		let v2 = node[1];
		let imm = node.GetConstantOperand(2);
		SDLoc loc = node;
		// Expand through memory thusly:
		//  Alloca CONCAT_VECTORS_TYPES(V1, V2) Ptr
		//  Store V1, Ptr
		//  Store V2, Ptr + sizeof(V1)
		//  If (Imm < 0)
		//    TrailingElts = -Imm
		//    Ptr = Ptr + sizeof(V1) - (TrailingElts * sizeof(VT.Elt))
		//  else
		//    Ptr = Ptr + (Imm * sizeof(VT.Elt))
		//  Res = Load Ptr
		let alignment = dag.GetReducedAlign(type, false);
		let memVT = EVT.Vector(type.Scalar, type.Count * 2);
		var stackPtr = dag.CreateStackTemporary(memVT.StoreSize, alignment);
		let ptrVT = stackPtr.Type;
		let mf = dag.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		// Store the lo part of CONCAT_VECTORS(V1, V2)
		let storeV1 = dag.GetStore(dag.EntryNode, loc, v1, stackPtr, ptrInfo);
		// Store the hi part of CONCAT_VECTORS(V1, V2)
		let vtBytes = dag.GetStoreSize(loc, ptrVT, type);
		var stackPtr2 = dag.GetNode(ISD.ADD, loc, ptrVT, stackPtr, vtBytes);
		let storeV2 = dag.GetStore(storeV1, loc, v2, stackPtr2, ptrInfo);
		if (node.mOpcode == ISD.VECTOR_SPLICE_LEFT)
		{
			// Load back the required element. getVectorElementPointer takes care of
			// clamping the index if it's out-of-bounds.
			stackPtr = GetVectorElementPointer(dag, stackPtr, type, node[2]);
			// Load the spliced result
			return dag.GetLoad(type, loc, storeV2, stackPtr, MachinePointerInfo.UnknownStack(mf));
		}
		// NOTE: TrailingElts must be clamped so as not to read outside of V1:V2.
		let eltByteSize = type.Scalar.StoreSize;
		var trailingBytes = dag.GetConstant(imm * (uint64)eltByteSize, loc, ptrVT);
		if (imm > (uint64)type.Count)
			trailingBytes = dag.GetNode(ISD.UMIN, loc, ptrVT, trailingBytes, vtBytes);
		// Calculate the start address of the spliced result.
		stackPtr2 = dag.GetNode(ISD.SUB, loc, ptrVT, stackPtr2, trailingBytes);
		// Load the spliced result
		return dag.GetLoad(type, loc, storeV2, stackPtr2, MachinePointerInfo.UnknownStack(mf));
	}

	public SDValue ExpandVECTORCOMPRESS(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let vec = node[0];
		let mask = node[1];
		let passthru = node[2];
		let vecVT = vec.Type;
		let scalarVT = vecVT.Scalar;
		let maskVT = mask.Type;
		let maskScalarVT = maskVT.Scalar;
		// Needs to be handled by targets that have scalable vector types.
		if (vecVT.IsScalableVector)
			Runtime.FatalError("Cannot expand masked_compress for scalable vectors.");
		let stackPtr = dag.CreateStackTemporary(vecVT.StoreSize, dag.GetReducedAlign(vecVT, false));
		let fi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(dag.mMF, fi);
		let positionVT = GetVectorIdxTy(dag.mDataLayout);
		var chain = dag.EntryNode;
		var outPos = dag.GetConstant(0, loc, positionVT);
		let hasPassthru = !passthru.IsUndef;
		// If we have a passthru vector, store it on the stack, overwrite the matching
		// positions and then re-write the last element that was potentially
		// overwritten even though mask[i] = false.
		if (hasPassthru)
			chain = dag.GetStore(chain, loc, passthru, stackPtr, ptrInfo);
		SDValue lastWriteVal = default;
		APInt passthruSplatVal = default;
		let isSplatPassthru = SDPattern.IsConstantSplatVector(passthru.mNode, out passthruSplatVal);
		if (isSplatPassthru)
		{
			// As we do not know which position we wrote to last, we cannot simply
			// access that index from the passthru vector. So we first check if passthru
			// is a splat vector, to use any element ...
			lastWriteVal = dag.GetConstant(passthruSplatVal, loc, scalarVT);
		}
		else if (hasPassthru)
		{
			// ... if it is not a splat vector, we need to get the passthru value at
			// position = popcount(mask) and re-load it from the stack before it is
			// overwritten in the loop below.
			let popcountVT = scalarVT.ChangeTypeToInteger();
			var popcount = dag.GetNode(ISD.TRUNCATE, loc, maskVT.ChangeVectorElementType(MVT.i1), mask);
			popcount = dag.GetNode(ISD.ZERO_EXTEND, loc, maskVT.ChangeVectorElementType(popcountVT), popcount);
			popcount = dag.GetNode(ISD.VECREDUCE_ADD, loc, popcountVT, popcount);
			let lastElmtPtr = GetVectorElementPointer(dag, stackPtr, vecVT, popcount);
			lastWriteVal = dag.GetLoad(scalarVT, loc, chain, lastElmtPtr, MachinePointerInfo.UnknownStack(dag.mMF));
			chain = lastWriteVal.GetValue(1);
		}
		let numElms = vecVT.Count;
		for (int i < numElms)
		{
			let valI = dag.GetExtractVectorElt(loc, scalarVT, vec, i);
			var outPtr = GetVectorElementPointer(dag, stackPtr, vecVT, outPos);
			chain = dag.GetStore(chain, loc, valI, outPtr, MachinePointerInfo.UnknownStack(dag.mMF));
			// Get the mask value and add it to the current output position. This
			// either increments by 1 if MaskI is true or adds 0 otherwise.
			// Freeze in case we have poison/undef mask entries.
			var maskI = dag.GetExtractVectorElt(loc, maskScalarVT, mask, i);
			maskI = dag.GetFreeze(maskI);
			maskI = dag.GetNode(ISD.TRUNCATE, loc, MVT.i1, maskI);
			maskI = dag.GetNode(ISD.ZERO_EXTEND, loc, positionVT, maskI);
			outPos = dag.GetNode(ISD.ADD, loc, positionVT, outPos, maskI);
			if (hasPassthru && (i == (numElms - 1)))
			{
				let endOfVector = dag.GetConstant((uint64)(vecVT.Count - 1), loc, positionVT);
				let allLanesSelected = dag.GetSetCC(loc, MVT.i1, outPos, endOfVector, CondCode.SETUGT);
				outPos = dag.GetNode(ISD.UMIN, loc, positionVT, outPos, endOfVector);
				outPtr = GetVectorElementPointer(dag, stackPtr, vecVT, outPos);
				// Re-write the last ValI if all lanes were selected. Otherwise,
				// overwrite the last write it with the passthru value.
				lastWriteVal = dag.GetSelect(loc, scalarVT, allLanesSelected, valI, lastWriteVal, (SDNodeFlags.Unpredictable));
				chain = dag.GetStore(chain, loc, lastWriteVal, outPtr, MachinePointerInfo.UnknownStack(dag.mMF));
			}
		}
		return dag.GetLoad(vecVT, loc, chain, stackPtr, ptrInfo);
	}

	public SDValue ExpandPartialReduceMLA(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let acc = n[0];
		var mulLHS = n[1];
		var mulRHS = n[2];
		let accVT = acc.Type;
		let mulOpVT = mulLHS.Type;
		let extMulOpVT = EVT.Vector(accVT.Scalar, mulOpVT.Count);
		int32 extOpcLHS = 0;
		int32 extOpcRHS = 0;
		switch (n.mOpcode)
		{
		case ISD.PARTIAL_REDUCE_UMLA:
			extOpcLHS = extOpcRHS = ISD.ZERO_EXTEND;
		case ISD.PARTIAL_REDUCE_SMLA:
			extOpcLHS = extOpcRHS = ISD.SIGN_EXTEND;
		case ISD.PARTIAL_REDUCE_FMLA:
			extOpcLHS = extOpcRHS = ISD.FP_EXTEND;
		default:
			Runtime.FatalError("Unexpected opcode");
		}
		if (extMulOpVT != mulOpVT)
		{
			mulLHS = dag.GetNode(extOpcLHS, loc, extMulOpVT, mulLHS);
			mulRHS = dag.GetNode(extOpcRHS, loc, extMulOpVT, mulRHS);
		}
		var input = mulLHS;
		if (n.mOpcode == ISD.PARTIAL_REDUCE_FMLA)
		{
			if (!SDPattern.IsOneOrOneSplatFP(mulRHS))
				input = dag.GetNode(ISD.FMUL, loc, extMulOpVT, mulLHS, mulRHS);
		}
		else if (!SDPattern.IsOneOrOneSplat(mulRHS))
			input = dag.GetNode(ISD.MUL, loc, extMulOpVT, mulLHS, mulRHS);
		let stride = accVT.Count;
		int scaleFactor = mulOpVT.Count / stride;
		// Collect all of the subvectors
		let subvectors = scope List<SDValue>();
		subvectors.Add(acc);
		for (int i < scaleFactor)
			subvectors.Add(dag.GetExtractSubvector(loc, accVT, input, i * stride));
		int32 flatNode = (n.mOpcode == ISD.PARTIAL_REDUCE_FMLA) ? ISD.FADD : ISD.ADD;
		// Flatten the subvector tree
		while (subvectors.Count > 1)
		{
			subvectors.Add(dag.GetNode(flatNode, loc, accVT, subvectors[0], subvectors[1]));
			subvectors.RemoveRange(0, 2);
		}
		return subvectors[0];
	}

	/// Given a store node \p StoreNode, return true if it is safe to fold that node
	/// into \p FPNode, which expands to a library call with output pointers.
	public static bool CanFoldStoreIntoLibCallOutputPointers(StoreSDNode storeNode, SDNode fpNode)
	{
		let worklist = scope List<SDNode>();
		let deferredNodes = scope List<SDNode>();
		let visited = scope HashSet<SDNode>();
		// Skip FPNode use by StoreNode (that's the use we want to fold into FPNode).
		for (let op in storeNode.Operands)
		{
			if (op.mNode != fpNode)
				worklist.Add(op.mNode);
		}
		let maxSteps = SelectionDAG.cHasPredecessorMaxSteps;
		while (!worklist.IsEmpty)
		{
			let node = worklist.PopBack();
			if (!visited.Add(node))
				continue;
			if ((maxSteps > 0) && (visited.Count >= maxSteps))
				return false;
			// Reached the FPNode (would result in a cycle).
			// OR Reached CALLSEQ_START (would result in nested call sequences).
			if ((node == fpNode) || (node.mOpcode == ISD.CALLSEQ_START))
				return false;
			if (node.mOpcode == ISD.CALLSEQ_END)
			{
				// Defer looking into call sequences (so we can check we're outside one).
				// We still need to look through these for the predecessor check.
				deferredNodes.Add(node);
				continue;
			}
			for (let op in node.Operands)
				worklist.Add(op.mNode);
		}
		// True if we're outside a call sequence and don't have the FPNode as a
		// predecessor. No cycles or nested call sequences possible.
		return !SDNode.HasPredecessorHelper(fpNode, visited, deferredNodes, maxSteps);
	}

	public bool ExpandMultipleResultFPLibCall(SelectionDAG dag, RTLIB lc, SDNode node, List<SDValue> results, int? callRetResNo = default)
	{
		if (lc == RTLIB.UNKNOWN_LIBCALL)
			return false;
		let libcallImpl = lc;
		if (!HasLibcall(libcallImpl))
			return false;
		let ctx = dag.mContext;
		let type = node.GetType(0);
		let numResults = node.NumValues;
		// Find users of the node that store the results (and share input chains). The
		// destination pointers can be used instead of creating stack allocations.
		SDValue storesInChain = default;
		let resultStores = scope List<StoreSDNode>()..Resize(numResults);
		for (let user in node.Users)
		{
			if (!SDPattern.IsNormalStore(user))
				continue;
			let st = (StoreSDNode)user;
			let storeValue = st.Val;
			let resNo = storeValue.mResNo;
			// Ensure the store corresponds to an output pointer.
			if (callRetResNo == resNo)
				continue;
			// Ensure the store to the default address space and not atomic or volatile.
			if (!st.IsSimple || (st.AddressSpace != 0))
				continue;
			// Ensure all store chains are the same (so they don't alias).
			if (storesInChain.IsValid && (st.Chain != storesInChain))
				continue;
			// Ensure the store is properly aligned.
			let storeType = storeValue.Type.GetType(ctx);
			if (st.Align < dag.mDataLayout.ABIAlign(storeType.ScalarType))
				continue;
			// Avoid:
			//  1. Creating cyclic dependencies.
			//  2. Expanding the node to a call within a call sequence.
			if (!CanFoldStoreIntoLibCallOutputPointers(st, node))
				continue;
			resultStores[resNo] = st;
			storesInChain = st.Chain;
		}
		let args = scope List<ArgListEntry>();
		// Pass the arguments.
		for (let op in node.Operands)
		{
			let argVT = op.Type;
			let argTy = argVT.GetType(ctx);
			args.Add(.(op, argTy));
		}
		// Pass the output pointers.
		let resultPtrs = scope List<SDValue>()..Resize(numResults);
		let pointerTy = ctx.GetPointer();
		for (int resNo < numResults)
		{
			let st = resultStores[resNo];
			if (resNo == callRetResNo)
				continue;
			let resVT = node.GetType((int)resNo);
			var resultPtr = (st != null) ? st.BasePtr : dag.CreateStackTemporary(resVT);
			resultPtrs[resNo] = resultPtr;
			args.Add(.(resultPtr, pointerTy));
		}
		SDLoc loc = node;
		let retType = callRetResNo.HasValue ? node.GetType(callRetResNo.Value).GetType(ctx) : ctx.VoidType;
		let inChain = storesInChain.IsValid ? storesInChain : dag.EntryNode;
		let callee = dag.GetExternalSymbol(GetLibcallName(libcallImpl), GetPointerTy(dag.mDataLayout));
		let cli = scope CallLoweringInfo(dag);
		cli.mLoc = loc;
		cli.mChain = inChain;
		cli.mArgs.AddRange(args);
		cli.SetLibCallee(GetLibcallCallingConv(libcallImpl), retType, callee);
		let (call, callChain) = LowerCallTo(cli);
		for (int resNo < numResults)
		{
			let resultPtr = resultPtrs[resNo];
			if (resNo == callRetResNo)
			{
				results.Add(call);
				continue;
			}
			MachinePointerInfo ptrInfo = default;
			let loadResult = dag.GetLoad(node.GetType((int)resNo), loc, callChain, resultPtr, ptrInfo);
			let outChain = loadResult.GetValue(1);
			let st = resultStores[resNo];
			if (st != null)
			{
				// Replace store with the library call.
				dag.ReplaceAllUsesOfValueWith(SDValue(st, 0), outChain);
				ptrInfo = st.PointerInfo;
			}
			else
				ptrInfo = MachinePointerInfo.FixedStack(dag.mMF, ((FrameIndexSDNode)resultPtr.mNode).mIndex);
			results.Add(loadResult);
		}
		return true;
	}

	public bool LegalizeSetCCCondCode(SelectionDAG dag, EVT type, ref SDValue lhs, ref SDValue rhs, ref SDValue cc, SDValue mask, SDValue evl, ref bool needInvert,
		SDLoc loc, ref SDValue chain, bool isSignaling = false)
	{
		let opVT = lhs.SimpleType;
		let ccCode = ((CondCodeSDNode)cc.mNode).mCondition;
		needInvert = false;
		let isNonVP = !evl.IsValid;
		switch (GetCondCodeAction(ccCode, opVT))
		{
		case LegalizeAction.Legal:
			break;
		case LegalizeAction.Expand:
			var invCC = ccCode.Swapped;
			if (IsCondCodeLegalOrCustom(invCC, opVT))
			{
				Swap!(lhs, rhs);
				cc = dag.GetCondCode(invCC);
				return true;
			}
			// Swapping operands didn't work. Try inverting the condition.
			var needSwap = false;
			invCC = ccCode.GetInverse(opVT);
			if (!IsCondCodeLegalOrCustom(invCC, opVT))
			{
				// If inverting the condition is not enough, try swapping operands
				// on top of it.
				invCC = invCC.Swapped;
				needSwap = true;
			}
			if (IsCondCodeLegalOrCustom(invCC, opVT))
			{
				cc = dag.GetCondCode(invCC);
				needInvert = true;
				if (needSwap)
					Swap!(lhs, rhs);
				return true;
			}
			// Special case: expand i1 comparisons using logical operations.
			if (opVT == MVT.i1)
			{
				SDValue ret = default;
				switch (ccCode)
				{
				case CondCode.SETEQ:
					ret = dag.GetNot(loc, dag.GetNode(ISD.XOR, loc, MVT.i1, lhs, rhs), MVT.i1);
				case CondCode.SETNE:
					ret = dag.GetNode(ISD.XOR, loc, MVT.i1, lhs, rhs);
				case CondCode.SETGT, CondCode.SETULT:
					ret = dag.GetNode(ISD.AND, loc, MVT.i1, rhs, dag.GetNot(loc, lhs, MVT.i1));
				case CondCode.SETLT, CondCode.SETUGT:
					ret = dag.GetNode(ISD.AND, loc, MVT.i1, lhs, dag.GetNot(loc, rhs, MVT.i1));
				case CondCode.SETULE, CondCode.SETGE:
					ret = dag.GetNode(ISD.OR, loc, MVT.i1, rhs, dag.GetNot(loc, lhs, MVT.i1));
				case CondCode.SETUGE, CondCode.SETLE:
					ret = dag.GetNode(ISD.OR, loc, MVT.i1, lhs, dag.GetNot(loc, rhs, MVT.i1));
				default:
					Runtime.FatalError("Unknown integer setcc!");
				}
				lhs = dag.GetZExtOrTrunc(ret, loc, type);
				rhs = default;
				cc = default;
				return true;
			}
			var cc1 = CondCode.SETCC_INVALID;
			var cc2 = CondCode.SETCC_INVALID;
			int32 opc = 0;
			switch (ccCode)
			{
			case CondCode.SETUO:
				if (IsCondCodeLegal(CondCode.SETUNE, opVT))
				{
					cc1 = CondCode.SETUNE;
					cc2 = CondCode.SETUNE;
					opc = ISD.OR;
					break;
				}
				needInvert = true;
				fallthrough;
			case CondCode.SETO:
				cc1 = CondCode.SETOEQ;
				cc2 = CondCode.SETOEQ;
				opc = ISD.AND;
			case CondCode.SETONE, CondCode.SETUEQ:
				cc2 = ((((int)ccCode) & 0x8) != 0) ? CondCode.SETUO : CondCode.SETO;
				if (!IsCondCodeLegal(cc2, opVT) && (IsCondCodeLegal(CondCode.SETOGT, opVT) || IsCondCodeLegal(CondCode.SETOLT, opVT)))
				{
					cc1 = CondCode.SETOGT;
					cc2 = CondCode.SETOLT;
					opc = ISD.OR;
					needInvert = (((int)ccCode) & 0x8) != 0;
					break;
				}
				fallthrough;
			case CondCode.SETOEQ, CondCode.SETOGT, CondCode.SETOGE, CondCode.SETOLT, CondCode.SETOLE, CondCode.SETUNE, CondCode.SETUGT, CondCode.SETUGE,
				CondCode.SETULT, CondCode.SETULE:
				if (!opVT.IsInteger)
				{
					// We can use the 4th bit to tell if we are the unordered
					// or ordered version of the opcode.
					cc2 = ((((int)ccCode) & 0x8) != 0) ? CondCode.SETUO : CondCode.SETO;
					opc = ((((int)ccCode) & 0x8) != 0) ? ISD.OR : ISD.AND;
					cc1 = (CondCode)((((int)ccCode) & 0x7) | 0x10);
					break;
				}
				// Fallthrough if we are unsigned integer.
				fallthrough;
			case CondCode.SETLE, CondCode.SETGT, CondCode.SETGE, CondCode.SETLT, CondCode.SETNE, CondCode.SETEQ:
				Runtime.FatalError("Don't know how to expand this condition!");
			default:
				Runtime.FatalError("Don't know how to expand this condition!");
			}
			SDValue setCC1 = default;
			SDValue setCC2 = default;
			if ((ccCode != CondCode.SETO) && (ccCode != CondCode.SETUO))
			{
				// If we aren't the ordered or unorder operation,
				// then the pattern is (LHS CC1 RHS) Opc (LHS CC2 RHS).
				if (isNonVP)
				{
					setCC1 = dag.GetSetCC(loc, type, lhs, rhs, cc1, chain, isSignaling);
					setCC2 = dag.GetSetCC(loc, type, lhs, rhs, cc2, chain, isSignaling);
				}
				else
				{
					setCC1 = dag.GetSetCCVP(loc, type, lhs, rhs, cc1, mask, evl);
					setCC2 = dag.GetSetCCVP(loc, type, lhs, rhs, cc2, mask, evl);
				}
			}
			else
			{
				// Otherwise, the pattern is (LHS CC1 LHS) Opc (RHS CC2 RHS)
				if (isNonVP)
				{
					setCC1 = dag.GetSetCC(loc, type, lhs, lhs, cc1, chain, isSignaling);
					setCC2 = dag.GetSetCC(loc, type, rhs, rhs, cc2, chain, isSignaling);
				}
				else
				{
					setCC1 = dag.GetSetCCVP(loc, type, lhs, lhs, cc1, mask, evl);
					setCC2 = dag.GetSetCCVP(loc, type, rhs, rhs, cc2, mask, evl);
				}
			}
			if (chain.IsValid)
				chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, setCC1.GetValue(1), setCC2.GetValue(1));
			if (isNonVP)
				lhs = dag.GetNode(opc, loc, type, setCC1, setCC2);
			else
			{
				// Transform the binary opcode to the VP equivalent.
				opc = (opc == ISD.OR) ? ISD.VP_OR : ISD.VP_AND;
				lhs = dag.GetNode(opc, loc, type, setCC1, setCC2, mask, evl);
			}
			rhs = default;
			cc = default;
			return true;
		default:
			Runtime.FatalError("Unknown condition code action!");
		}
		return false;
	}

	public SDValue ExpandVectorNaryOpBySplitting(SDNode node, SelectionDAG dag)
	{
		let type = node.GetType(0);
		// Despite its documentation, GetSplitDestVTs will assert if VT cannot be
		// split into two equal parts.
		if (!type.IsVector || !(type.Count % 2 == 0))
			return default;
		// Restrict expansion to cases where both parts can be concatenated.
		let (loVT, hiVT) = dag.GetSplitDestVTs(type);
		if ((loVT != hiVT) || !IsTypeLegal(loVT))
			return default;
		SDLoc loc = node;
		int32 opcode = node.mOpcode;
		// Don't expand if the result is likely to be unrolled anyway.
		if (!IsOperationLegalOrCustomOrPromote(opcode, loVT))
			return default;
		let loOps = scope List<SDValue>();
		let hiOps = scope List<SDValue>();
		for (let v in node.Operands)
		{
			let (lo, hi) = dag.SplitVector(v, loc, loVT, hiVT);
			loOps.Add(lo);
			hiOps.Add(hi);
		}
		let splitOpLo = dag.GetNode(opcode, loc, loVT, loOps);
		let splitOpHi = dag.GetNode(opcode, loc, hiVT, hiOps);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, splitOpLo, splitOpHi);
	}

	public SDValue ScalarizeExtractedVectorLoad(EVT resultVT, SDLoc loc, EVT inVecVT, SDValue eltNo, LoadSDNode originalLoad, SelectionDAG dag)
	{
		var eltNo;
		let vecEltVT = inVecVT.Scalar;
		// If the vector element type is not a multiple of a byte then we are unable
		// to correctly compute an address to load only the extracted element as a
		// scalar.
		if (!vecEltVT.IsByteSized)
			return default;
		let extTy = resultVT.BitsGT(vecEltVT) ? LoadExtType.ExtLoad : LoadExtType.NonExtLoad;
		if (!IsOperationLegalOrCustom(ISD.LOAD, vecEltVT))
			return default;
		int? byteOffset = null;
		var alignment = originalLoad.Align;
		MachinePointerInfo mpi = default;
		if (let constEltNo = eltNo.mNode as ConstantSDNode)
		{
			int elt = (int)constEltNo.ZExtValue;
			byteOffset = vecEltVT.Bits * elt / 8;
			mpi = originalLoad.PointerInfo.WithOffset(byteOffset.Value);
			alignment = MathExtras.CommonAlignment(alignment, (uint64)byteOffset.Value);
		}
		else
		{
			// Discard the pointer info except the address space because the memory
			// operand can't represent this new access since the offset is variable.
			mpi = .();
			mpi.mAddressSpace = originalLoad.PointerInfo.mAddressSpace;
			alignment = MathExtras.CommonAlignment(alignment, (uint64)(vecEltVT.Bits / 8));
		}
		if (!ShouldReduceLoadWidth(originalLoad, extTy, vecEltVT, byteOffset))
			return default;
		int isFast;
		if (!AllowsMemoryAccess(dag.mContext, dag.mDataLayout, vecEltVT, originalLoad.AddressSpace, alignment, originalLoad.mMMO.mFlags, out isFast) ||
			(isFast == 0))
			return default;
		// The original DAG loaded the entire vector from memory, so arithmetic
		// within it must be inbounds.
		let newPtr = GetInboundsVectorElementPointer(dag, originalLoad.BasePtr, inVecVT, eltNo);
		// We are replacing a vector load with a scalar load. The new load must have
		// identical memory op ordering to the original.
		SDValue load = default;
		if (resultVT.BitsGT(vecEltVT))
		{
			// If the result type of vextract is wider than the load, then issue an
			// extending load instead.
			let extType = IsLoadExtLegal(LoadExtType.ZExtLoad, resultVT, vecEltVT) ? LoadExtType.ZExtLoad : LoadExtType.ExtLoad;
			load = dag.GetExtLoad(extType, loc, resultVT, originalLoad.Chain, newPtr, mpi, vecEltVT, alignment, originalLoad.mMMO.mFlags, originalLoad.AAInfo);
			dag.MakeEquivalentMemoryOrdering(originalLoad, load);
		}
		else
		{
			// The result type is narrower or the same width as the vector element
			load = dag.GetLoad(vecEltVT, loc, originalLoad.Chain, newPtr, mpi, alignment, originalLoad.mMMO.mFlags, originalLoad.AAInfo);
			dag.MakeEquivalentMemoryOrdering(originalLoad, load);
			if (resultVT.BitsLT(vecEltVT))
				load = dag.GetNode(ISD.TRUNCATE, loc, resultVT, load);
			else
				load = dag.GetBitcast(resultVT, load);
		}
		return load;
	}
}
