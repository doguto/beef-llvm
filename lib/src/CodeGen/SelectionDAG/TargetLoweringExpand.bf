// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (expansion of integer operations)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	public bool ExpandMUL(SDNode n, ref SDValue lo, ref SDValue hi, EVT hiLoVT, SelectionDAG dag, MulExpansionKind kind, SDValue ll = default, SDValue lh = default,
		SDValue rl = default, SDValue rh = default)
	{
		let result = scope List<SDValue>();
		let ok = ExpandMULLOHI(n.mOpcode, n.GetType(0), n, n[0], n[1], result, hiLoVT, dag, kind, ll, lh, rl, rh);
		if (ok)
		{
			lo = result[0];
			hi = result[1];
		}
		return ok;
	}

	/// Optimize unsigned division or remainder by constants for types twice as large
	/// as a legal VT.
	/// If (1 << (BitWidth / 2)) % Constant == 1, then the remainder
	/// can be computed
	/// as:
	///   Sum += __builtin_uadd_overflow(Lo, High, &Sum);
	///   Remainder = Sum % Constant
	/// This is based on "Remainder by Summing Digits" from Hacker's Delight.
	/// For division, we can compute the remainder using the algorithm described
	/// above, subtract it from the dividend to get an exact multiple of Constant.
	/// Then multiply that exact multiply by the multiplicative inverse modulo
	/// (1 << (BitWidth / 2)) to get the quotient.
	/// If Constant is even, we can shift right the dividend and the divisor by the
	/// number of trailing zeros in Constant before applying the remainder algorithm.
	/// If we're after the quotient, we can subtract this value from the shifted
	/// dividend and multiply by the multiplicative inverse of the shifted divisor.
	/// If we want the remainder, we shift the value left by the number of trailing
	/// zeros and add the bits that were shifted out of the dividend.
	public bool ExpandDIVREMByConstant(SDNode n, List<SDValue> result, EVT hiLoVT, SelectionDAG dag, SDValue ll = default, SDValue lh = default)
	{
		var ll;
		var lh;
		int32 opcode = n.mOpcode;
		let type = n.GetType(0);
		// TODO: Support signed division/remainder.
		if ((opcode == ISD.SREM) || (opcode == ISD.SDIV) || (opcode == ISD.SDIVREM))
			return false;
		let cn = n[1].mNode as ConstantSDNode;
		if (cn == null)
			return false;
		var divisor = cn.APIntValue;
		let bitWidth = divisor.Width;
		int hBitWidth = bitWidth / 2;
		// Divisor needs to less than (1 << HBitWidth).
		let halfMaxPlus1 = APInt.OneBit(bitWidth, hBitWidth);
		if (divisor.UGe(halfMaxPlus1))
			return false;
		// We depend on the UREM by constant optimization in DAGCombiner that requires
		// high multiply.
		if (!IsOperationLegalOrCustom(ISD.MULHU, hiLoVT) && !IsOperationLegalOrCustom(ISD.UMUL_LOHI, hiLoVT))
			return false;
		// Don't expand if optimizing for size.
		if (dag.ShouldOptForSize)
			return false;
		// Early out for 0 or 1 divisors.
		if (divisor.ULe(1))
			return false;
		// If the divisor is even, shift it until it becomes odd.
		int trailingZeros = 0;
		if (!divisor[0])
		{
			trailingZeros = divisor.CountTrailingZeros();
			divisor.LshrInPlace(trailingZeros);
		}
		SDLoc loc = n;
		SDValue sum = default;
		SDValue partialRem = default;
		// If (1 << HBitWidth) % divisor == 1, we can add the two halves together and
		// then add in the carry.
		// TODO: If we can't split it in half, we might be able to split into 3 or
		// more pieces using a smaller bit width.
		if (halfMaxPlus1.URem(divisor).IsOne)
		{
			if (!ll.IsValid)
				(ll, lh) = dag.SplitScalar(n[0], loc, hiLoVT, hiLoVT);
			// Shift the input by the number of TrailingZeros in the divisor. The
			// shifted out bits will be added to the remainder later.
			if (trailingZeros != 0)
			{
				// Save the shifted off bits if we need the remainder.
				if (opcode != ISD.UDIV)
				{
					let mask = APInt.LowBitsSet(hBitWidth, trailingZeros);
					partialRem = dag.GetNode(ISD.AND, loc, hiLoVT, ll, dag.GetConstant(mask, loc, hiLoVT));
				}
				ll = dag.GetNode(ISD.OR, loc, hiLoVT, dag.GetNode(ISD.SRL, loc, hiLoVT, ll, dag.GetShiftAmountConstant((uint64)trailingZeros, hiLoVT, loc)),
					dag.GetNode(ISD.SHL, loc, hiLoVT, lh, dag.GetShiftAmountConstant((uint64)(hBitWidth - trailingZeros), hiLoVT, loc)));
				lh = dag.GetNode(ISD.SRL, loc, hiLoVT, lh, dag.GetShiftAmountConstant((uint64)trailingZeros, hiLoVT, loc));
			}
			// Use uaddo_carry if we can, otherwise use a compare to detect overflow.
			let setCCType = GetSetCCResultType(dag.mDataLayout, hiLoVT);
			if (IsOperationLegalOrCustom(ISD.UADDO_CARRY, hiLoVT))
			{
				let vtList = dag.GetVTList(hiLoVT, setCCType);
				sum = dag.GetNode(ISD.UADDO, loc, vtList, ll, lh);
				sum = dag.GetNode(ISD.UADDO_CARRY, loc, vtList, sum, dag.GetConstant(0, loc, hiLoVT), sum.GetValue(1));
			}
			else
			{
				sum = dag.GetNode(ISD.ADD, loc, hiLoVT, ll, lh);
				var carry = dag.GetSetCC(loc, setCCType, sum, ll, CondCode.SETULT);
				// If the boolean for the target is 0 or 1, we can add the setcc result
				// directly.
				if (GetBooleanContents(hiLoVT) == BooleanContent.ZeroOrOne)
					carry = dag.GetZExtOrTrunc(carry, loc, hiLoVT);
				else
					carry = dag.GetSelect(loc, hiLoVT, carry, dag.GetConstant(1, loc, hiLoVT), dag.GetConstant(0, loc, hiLoVT));
				sum = dag.GetNode(ISD.ADD, loc, hiLoVT, sum, carry);
			}
		}
		// If we didn't find a sum, we can't do the expansion.
		if (!sum.IsValid)
			return false;
		// Perform a HiLoVT urem on the Sum using truncated divisor.
		var remL = dag.GetNode(ISD.UREM, loc, hiLoVT, sum, dag.GetConstant(divisor.Trunc(hBitWidth), loc, hiLoVT));
		let remH = dag.GetConstant(0, loc, hiLoVT);
		if (opcode != ISD.UREM)
		{
			// Subtract the remainder from the shifted dividend.
			var dividend = dag.GetNode(ISD.BUILD_PAIR, loc, type, ll, lh);
			let rem = dag.GetNode(ISD.BUILD_PAIR, loc, type, remL, remH);
			dividend = dag.GetNode(ISD.SUB, loc, type, dividend, rem);
			// Multiply by the multiplicative inverse of the divisor modulo
			// (1 << BitWidth).
			let mulFactor = divisor.MultiplicativeInverse();
			let quotient = dag.GetNode(ISD.MUL, loc, type, dividend, dag.GetConstant(mulFactor, loc, type));
			// Split the quotient into low and high parts.
			SDValue quotL = default;
			SDValue quotH = default;
			(quotL, quotH) = dag.SplitScalar(quotient, loc, hiLoVT, hiLoVT);
			result.Add(quotL);
			result.Add(quotH);
		}
		if (opcode != ISD.UDIV)
		{
			// If we shifted the input, shift the remainder left and add the bits we
			// shifted off the input.
			if (trailingZeros != 0)
			{
				remL = dag.GetNode(ISD.SHL, loc, hiLoVT, remL, dag.GetShiftAmountConstant((uint64)trailingZeros, hiLoVT, loc));
				remL = dag.GetNode(ISD.ADD, loc, hiLoVT, remL, partialRem);
			}
			result.Add(remL);
			result.Add(dag.GetConstant(0, loc, hiLoVT));
		}
		return true;
	}

	/// Check that (every element of) Z is undef or not an exact multiple of BW.
	public static bool IsNonZeroModBitWidthOrUndef(SDValue z, int bw) => SDPattern.MatchUnaryPredicate(z, scope (c) => (c == null) ||
		(c.APIntValue.URem((uint64)bw) != 0), true, true);

	public static SDValue ExpandVPFunnelShift(SDNode node, SelectionDAG dag)
	{
		let type = node.GetType(0);
		SDValue shX = default;
		SDValue shY = default;
		SDValue shAmt = default;
		SDValue invShAmt = default;
		let x = node[0];
		let y = node[1];
		let z = node[2];
		let mask = node[3];
		let vl = node[4];
		int bw = type.ScalarBits;
		let isFSHL = node.mOpcode == ISD.VP_FSHL;
		SDLoc loc = SDValue(node, 0);
		let shVT = z.Type;
		if (IsNonZeroModBitWidthOrUndef(z, bw))
		{
			// fshl: X << C | Y >> (BW - C)
			// fshr: X << (BW - C) | Y >> C
			// where C = Z % BW is not zero
			let bitWidthC = dag.GetConstant((uint64)bw, loc, shVT);
			shAmt = dag.GetNode(ISD.VP_UREM, loc, shVT, z, bitWidthC, mask, vl);
			invShAmt = dag.GetNode(ISD.VP_SUB, loc, shVT, bitWidthC, shAmt, mask, vl);
			shX = dag.GetNode(ISD.VP_SHL, loc, type, x, isFSHL ? shAmt : invShAmt, mask, vl);
			shY = dag.GetNode(ISD.VP_SRL, loc, type, y, isFSHL ? invShAmt : shAmt, mask, vl);
		}
		else
		{
			// fshl: X << (Z % BW) | Y >> 1 >> (BW - 1 - (Z % BW))
			// fshr: X << 1 << (BW - 1 - (Z % BW)) | Y >> (Z % BW)
			let bitMask = dag.GetConstant((uint64)(bw - 1), loc, shVT);
			if (MathExtras.IsPowerOf2((uint32)bw))
			{
				// Z % BW -> Z & (BW - 1)
				shAmt = dag.GetNode(ISD.VP_AND, loc, shVT, z, bitMask, mask, vl);
				// (BW - 1) - (Z % BW) -> ~Z & (BW - 1)
				let notZ = dag.GetNode(ISD.VP_XOR, loc, shVT, z, dag.GetAllOnesConstant(loc, shVT), mask, vl);
				invShAmt = dag.GetNode(ISD.VP_AND, loc, shVT, notZ, bitMask, mask, vl);
			}
			else
			{
				let bitWidthC = dag.GetConstant((uint64)bw, loc, shVT);
				shAmt = dag.GetNode(ISD.VP_UREM, loc, shVT, z, bitWidthC, mask, vl);
				invShAmt = dag.GetNode(ISD.VP_SUB, loc, shVT, bitMask, shAmt, mask, vl);
			}
			let one = dag.GetConstant(1, loc, shVT);
			if (isFSHL)
			{
				shX = dag.GetNode(ISD.VP_SHL, loc, type, x, shAmt, mask, vl);
				let shY1 = dag.GetNode(ISD.VP_SRL, loc, type, y, one, mask, vl);
				shY = dag.GetNode(ISD.VP_SRL, loc, type, shY1, invShAmt, mask, vl);
			}
			else
			{
				let shX1 = dag.GetNode(ISD.VP_SHL, loc, type, x, one, mask, vl);
				shX = dag.GetNode(ISD.VP_SHL, loc, type, shX1, invShAmt, mask, vl);
				shY = dag.GetNode(ISD.VP_SRL, loc, type, y, shAmt, mask, vl);
			}
		}
		return dag.GetNode(ISD.VP_OR, loc, type, shX, shY, mask, vl);
	}

	public SDValue ExpandFunnelShift(SDNode node, SelectionDAG dag)
	{
		if (node.IsVPOpcode)
			return ExpandVPFunnelShift(node, dag);
		let type = node.GetType(0);
		if (type.IsVector && (!IsOperationLegalOrCustom(ISD.SHL, type) || !IsOperationLegalOrCustom(ISD.SRL, type) ||
			!IsOperationLegalOrCustom(ISD.SUB, type) || !IsOperationLegalOrCustomOrPromote(ISD.OR, type)))
			return default;
		var x = node[0];
		var y = node[1];
		var z = node[2];
		int bw = type.ScalarBits;
		let isFSHL = node.mOpcode == ISD.FSHL;
		SDLoc loc = SDValue(node, 0);
		let shVT = z.Type;
		// If a funnel shift in the other direction is more supported, use it.
		int32 revOpcode = isFSHL ? ISD.FSHR : ISD.FSHL;
		if (!IsOperationLegalOrCustom(node.mOpcode, type) && IsOperationLegalOrCustom(revOpcode, type) && MathExtras.IsPowerOf2((uint32)bw))
		{
			if (IsNonZeroModBitWidthOrUndef(z, bw))
			{
				// fshl X, Y, Z -> fshr X, Y, -Z
				// fshr X, Y, Z -> fshl X, Y, -Z
				z = dag.GetNegative(z, loc, shVT);
			}
			else
			{
				// fshl X, Y, Z -> fshr (srl X, 1), (fshr X, Y, 1), ~Z
				// fshr X, Y, Z -> fshl (fshl X, Y, 1), (shl Y, 1), ~Z
				let one = dag.GetConstant(1, loc, shVT);
				if (isFSHL)
				{
					y = dag.GetNode(revOpcode, loc, type, x, y, one);
					x = dag.GetNode(ISD.SRL, loc, type, x, one);
				}
				else
				{
					x = dag.GetNode(revOpcode, loc, type, x, y, one);
					y = dag.GetNode(ISD.SHL, loc, type, y, one);
				}
				z = dag.GetNot(loc, z, shVT);
			}
			return dag.GetNode(revOpcode, loc, type, x, y, z);
		}
		SDValue shX = default;
		SDValue shY = default;
		SDValue shAmt = default;
		SDValue invShAmt = default;
		if (IsNonZeroModBitWidthOrUndef(z, bw))
		{
			// fshl: X << C | Y >> (BW - C)
			// fshr: X << (BW - C) | Y >> C
			// where C = Z % BW is not zero
			let bitWidthC = dag.GetConstant((uint64)bw, loc, shVT);
			shAmt = dag.GetNode(ISD.UREM, loc, shVT, z, bitWidthC);
			invShAmt = dag.GetNode(ISD.SUB, loc, shVT, bitWidthC, shAmt);
			shX = dag.GetNode(ISD.SHL, loc, type, x, isFSHL ? shAmt : invShAmt);
			shY = dag.GetNode(ISD.SRL, loc, type, y, isFSHL ? invShAmt : shAmt);
		}
		else
		{
			// fshl: X << (Z % BW) | Y >> 1 >> (BW - 1 - (Z % BW))
			// fshr: X << 1 << (BW - 1 - (Z % BW)) | Y >> (Z % BW)
			let mask = dag.GetConstant((uint64)(bw - 1), loc, shVT);
			if (MathExtras.IsPowerOf2((uint32)bw))
			{
				// Z % BW -> Z & (BW - 1)
				shAmt = dag.GetNode(ISD.AND, loc, shVT, z, mask);
				// (BW - 1) - (Z % BW) -> ~Z & (BW - 1)
				invShAmt = dag.GetNode(ISD.AND, loc, shVT, dag.GetNot(loc, z, shVT), mask);
			}
			else
			{
				let bitWidthC = dag.GetConstant((uint64)bw, loc, shVT);
				shAmt = dag.GetNode(ISD.UREM, loc, shVT, z, bitWidthC);
				invShAmt = dag.GetNode(ISD.SUB, loc, shVT, mask, shAmt);
			}
			let one = dag.GetConstant(1, loc, shVT);
			if (isFSHL)
			{
				shX = dag.GetNode(ISD.SHL, loc, type, x, shAmt);
				let shY1 = dag.GetNode(ISD.SRL, loc, type, y, one);
				shY = dag.GetNode(ISD.SRL, loc, type, shY1, invShAmt);
			}
			else
			{
				let shX1 = dag.GetNode(ISD.SHL, loc, type, x, one);
				shX = dag.GetNode(ISD.SHL, loc, type, shX1, invShAmt);
				shY = dag.GetNode(ISD.SRL, loc, type, y, shAmt);
			}
		}
		return dag.GetNode(ISD.OR, loc, type, shX, shY);
	}

	/// TODO: Merge with expandFunnelShift.
	public SDValue ExpandROT(SDNode node, bool allowVectorOps, SelectionDAG dag)
	{
		let type = node.GetType(0);
		int eltSizeInBits = type.ScalarBits;
		let isLeft = node.mOpcode == ISD.ROTL;
		let op0 = node[0];
		let op1 = node[1];
		SDLoc loc = SDValue(node, 0);
		let shVT = op1.Type;
		let zero = dag.GetConstant(0, loc, shVT);
		// If a rotate in the other direction is more supported, use it.
		int32 revRot = isLeft ? ISD.ROTR : ISD.ROTL;
		if (!IsOperationLegalOrCustom(node.mOpcode, type) && IsOperationLegalOrCustom(revRot, type) && MathExtras.IsPowerOf2((uint32)eltSizeInBits))
		{
			let sub = dag.GetNode(ISD.SUB, loc, shVT, zero, op1);
			return dag.GetNode(revRot, loc, type, op0, sub);
		}
		if (!allowVectorOps && type.IsVector && (!IsOperationLegalOrCustom(ISD.SHL, type) || !IsOperationLegalOrCustom(ISD.SRL, type) ||
			!IsOperationLegalOrCustom(ISD.SUB, type) || !IsOperationLegalOrCustomOrPromote(ISD.OR, type) || !IsOperationLegalOrCustomOrPromote(ISD.AND, type)))
			return default;
		int32 shOpc = isLeft ? ISD.SHL : ISD.SRL;
		int32 hsOpc = isLeft ? ISD.SRL : ISD.SHL;
		let bitWidthMinusOneC = dag.GetConstant((uint64)(eltSizeInBits - 1), loc, shVT);
		SDValue shVal = default;
		SDValue hsVal = default;
		if (MathExtras.IsPowerOf2((uint32)eltSizeInBits))
		{
			// (rotl x, c) -> x << (c & (w - 1)) | x >> (-c & (w - 1))
			// (rotr x, c) -> x >> (c & (w - 1)) | x << (-c & (w - 1))
			let negOp1 = dag.GetNode(ISD.SUB, loc, shVT, zero, op1);
			let shAmt = dag.GetNode(ISD.AND, loc, shVT, op1, bitWidthMinusOneC);
			shVal = dag.GetNode(shOpc, loc, type, op0, shAmt);
			let hsAmt = dag.GetNode(ISD.AND, loc, shVT, negOp1, bitWidthMinusOneC);
			hsVal = dag.GetNode(hsOpc, loc, type, op0, hsAmt);
		}
		else
		{
			// (rotl x, c) -> x << (c % w) | x >> 1 >> (w - 1 - (c % w))
			// (rotr x, c) -> x >> (c % w) | x << 1 << (w - 1 - (c % w))
			let bitWidthC = dag.GetConstant((uint64)eltSizeInBits, loc, shVT);
			let shAmt = dag.GetNode(ISD.UREM, loc, shVT, op1, bitWidthC);
			shVal = dag.GetNode(shOpc, loc, type, op0, shAmt);
			let hsAmt = dag.GetNode(ISD.SUB, loc, shVT, bitWidthMinusOneC, shAmt);
			let one = dag.GetConstant(1, loc, shVT);
			hsVal = dag.GetNode(hsOpc, loc, type, dag.GetNode(hsOpc, loc, type, op0, one), hsAmt);
		}
		return dag.GetNode(ISD.OR, loc, type, shVal, hsVal);
	}

	public SDValue ExpandCLMUL(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let x = node[0];
		let y = node[1];
		int bw = type.ScalarBits;
		int32 opcode = node.mOpcode;
		switch (opcode)
		{
		case ISD.CLMUL:
			var res = dag.GetConstant(0, loc, type);
			for (int i < bw)
			{
				let mask = dag.GetConstant(APInt.OneBit(bw, i), loc, type);
				let yMasked = dag.GetNode(ISD.AND, loc, type, y, mask);
				let mul = dag.GetNode(ISD.MUL, loc, type, x, yMasked);
				res = dag.GetNode(ISD.XOR, loc, type, res, mul);
			}
			return res;
		case ISD.CLMULR, ISD.CLMULH:
			let extVT = type.ChangeElementType(EVT.Integer(2 * bw));
			// For example, ExtVT = i64 based operations aren't legal on a 32-bit
			// target; use bitreverse-based lowering in this case.
			if (!IsOperationLegalOrCustom(ISD.ZERO_EXTEND, extVT) || !IsOperationLegalOrCustom(ISD.SRL, extVT))
			{
				let xRev = dag.GetNode(ISD.BITREVERSE, loc, type, x);
				let yRev = dag.GetNode(ISD.BITREVERSE, loc, type, y);
				let clMul = dag.GetNode(ISD.CLMUL, loc, type, xRev, yRev);
				var res = dag.GetNode(ISD.BITREVERSE, loc, type, clMul);
				if (opcode == ISD.CLMULH)
					res = dag.GetNode(ISD.SRL, loc, type, res, dag.GetShiftAmountConstant(1, type, loc));
				return res;
			}
			let xExt = dag.GetNode(ISD.ZERO_EXTEND, loc, extVT, x);
			let yExt = dag.GetNode(ISD.ZERO_EXTEND, loc, extVT, y);
			let clMul = dag.GetNode(ISD.CLMUL, loc, extVT, xExt, yExt);
			int shAmt = (opcode == ISD.CLMULR) ? (bw - 1) : bw;
			let hiBits = dag.GetNode(ISD.SRL, loc, extVT, clMul, dag.GetShiftAmountConstant((uint64)shAmt, extVT, loc));
			return dag.GetNode(ISD.TRUNCATE, loc, type, hiBits);
		}
		Runtime.FatalError("Expected CLMUL, CLMULR, or CLMULH");
	}

	public void ExpandShiftParts(SDNode node, ref SDValue lo, ref SDValue hi, SelectionDAG dag)
	{
		let type = node.GetType(0);
		int vtBits = type.ScalarBits;
		let isSHL = node.mOpcode == ISD.SHL_PARTS;
		let isSRA = node.mOpcode == ISD.SRA_PARTS;
		let shOpLo = node[0];
		let shOpHi = node[1];
		let shAmt = node[2];
		let shAmtVT = shAmt.Type;
		let shAmtCCVT = GetSetCCResultType(dag.mDataLayout, shAmtVT);
		SDLoc loc = node;
		// ISD::FSHL and ISD::FSHR have defined overflow behavior but ISD::SHL and
		// ISD::SRA/L nodes haven't. Insert an AND to be safe, it's usually optimized
		// away during isel.
		let safeShAmt = dag.GetNode(ISD.AND, loc, shAmtVT, shAmt, dag.GetConstant((uint64)(vtBits - 1), loc, shAmtVT));
		let tmp1 = isSRA ? dag.GetNode(ISD.SRA, loc, type, shOpHi, dag.GetConstant((uint64)(vtBits - 1), loc, shAmtVT)) : dag.GetConstant(0, loc, type);
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		if (isSHL)
		{
			tmp2 = dag.GetNode(ISD.FSHL, loc, type, shOpHi, shOpLo, shAmt);
			tmp3 = dag.GetNode(ISD.SHL, loc, type, shOpLo, safeShAmt);
		}
		else
		{
			tmp2 = dag.GetNode(ISD.FSHR, loc, type, shOpHi, shOpLo, shAmt);
			tmp3 = dag.GetNode(isSRA ? ISD.SRA : ISD.SRL, loc, type, shOpHi, safeShAmt);
		}
		// If the shift amount is larger or equal than the width of a part we don't
		// use the result from the FSHL/FSHR. Insert a test and select the appropriate
		// values for large shift amounts.
		let andNode = dag.GetNode(ISD.AND, loc, shAmtVT, shAmt, dag.GetConstant((uint64)vtBits, loc, shAmtVT));
		let cond = dag.GetSetCC(loc, shAmtCCVT, andNode, dag.GetConstant(0, loc, shAmtVT), CondCode.SETNE);
		if (isSHL)
		{
			hi = dag.GetNode(ISD.SELECT, loc, type, cond, tmp3, tmp2);
			lo = dag.GetNode(ISD.SELECT, loc, type, cond, tmp1, tmp3);
		}
		else
		{
			lo = dag.GetNode(ISD.SELECT, loc, type, cond, tmp3, tmp2);
			hi = dag.GetNode(ISD.SELECT, loc, type, cond, tmp1, tmp3);
		}
	}

	public bool ExpandFPTOSINT(SDNode node, ref SDValue result, SelectionDAG dag)
	{
		int opNo = node.IsStrictFPOpcode ? 1 : 0;
		let src = node[opNo];
		let srcVT = src.Type;
		let dstVT = node.GetType(0);
		SDLoc loc = SDValue(node, 0);
		// FIXME: Only f32 to i64 conversions are supported.
		if ((srcVT != MVT.f32) || (dstVT != MVT.i64))
			return false;
		if (node.IsStrictFPOpcode)
			return false;
		// Expand f32 -> i64 conversion
		// This algorithm comes from compiler-rt's implementation of fixsfdi:
		// https://github.com/llvm/llvm-project/blob/main/compiler-rt/lib/builtins/fixsfdi.c
		int srcEltBits = srcVT.ScalarBits;
		let intVT = srcVT.ChangeTypeToInteger();
		let intShVT = GetShiftAmountTy(intVT, dag.mDataLayout);
		let exponentMask = dag.GetConstant(0x7F800000, loc, intVT);
		let exponentLoBit = dag.GetConstant(23, loc, intVT);
		let bias = dag.GetConstant(127, loc, intVT);
		let signMask = dag.GetConstant(APInt.SignedMin(srcEltBits), loc, intVT);
		let signLowBit = dag.GetConstant((uint64)(srcEltBits - 1), loc, intVT);
		let mantissaMask = dag.GetConstant(0x007FFFFF, loc, intVT);
		let bits = dag.GetNode(ISD.BITCAST, loc, intVT, src);
		let exponentBits = dag.GetNode(ISD.SRL, loc, intVT, dag.GetNode(ISD.AND, loc, intVT, bits, exponentMask), dag.GetZExtOrTrunc(exponentLoBit, loc,
			intShVT));
		let exponent = dag.GetNode(ISD.SUB, loc, intVT, exponentBits, bias);
		var sign = dag.GetNode(ISD.SRA, loc, intVT, dag.GetNode(ISD.AND, loc, intVT, bits, signMask), dag.GetZExtOrTrunc(signLowBit, loc, intShVT));
		sign = dag.GetSExtOrTrunc(sign, loc, dstVT);
		var r = dag.GetNode(ISD.OR, loc, intVT, dag.GetNode(ISD.AND, loc, intVT, bits, mantissaMask), dag.GetConstant(0x00800000, loc, intVT));
		r = dag.GetZExtOrTrunc(r, loc, dstVT);
		r = dag.GetSelectCC(loc, exponent, exponentLoBit, dag.GetNode(ISD.SHL, loc, dstVT, r, dag.GetZExtOrTrunc(dag.GetNode(ISD.SUB, loc, intVT, exponent,
			exponentLoBit), loc, intShVT)), dag.GetNode(ISD.SRL, loc, dstVT, r, dag.GetZExtOrTrunc(dag.GetNode(ISD.SUB, loc, intVT, exponentLoBit, exponent), loc,
			intShVT)), CondCode.SETGT);
		let ret = dag.GetNode(ISD.SUB, loc, dstVT, dag.GetNode(ISD.XOR, loc, dstVT, r, sign), sign);
		result = dag.GetSelectCC(loc, exponent, dag.GetConstant(0, loc, intVT), dag.GetConstant(0, loc, dstVT), ret, CondCode.SETLT);
		return true;
	}

	public bool ExpandFPTOUINT(SDNode node, ref SDValue result, ref SDValue chain, SelectionDAG dag)
	{
		SDLoc loc = SDValue(node, 0);
		int opNo = node.IsStrictFPOpcode ? 1 : 0;
		let src = node[opNo];
		let srcVT = src.Type;
		let dstVT = node.GetType(0);
		let setCCVT = GetSetCCResultType(dag.mDataLayout, srcVT);
		let dstSetCCVT = GetSetCCResultType(dag.mDataLayout, dstVT);
		// Only expand vector types if we have the appropriate vector bit operations.
		int32 sIntOpcode = node.IsStrictFPOpcode ? ISD.STRICT_FP_TO_SINT : ISD.FP_TO_SINT;
		if (dstVT.IsVector && (!IsOperationLegalOrCustom(sIntOpcode, dstVT) || !IsOperationLegalOrCustomOrPromote(ISD.XOR, srcVT)))
			return false;
		// If the maximum float value is smaller then the signed integer range,
		// the destination signmask can't be represented by the float, so we can
		// just use FP_TO_SINT directly.
		let apfSem = srcVT.FloatKind;
		let signMask = APInt.SignedMin(dstVT.ScalarBits);
		if (APFloat.FromInt(apfSem, signMask, false).IsInfinity)
		{
			if (node.IsStrictFPOpcode)
			{
				result = dag.GetNode(ISD.STRICT_FP_TO_SINT, loc, EVT[?](dstVT, MVT.Other), SDValue[?](node[0], src));
				chain = result.GetValue(1);
			}
			else
				result = dag.GetNode(ISD.FP_TO_SINT, loc, dstVT, src);
			return true;
		}
		// Don't expand it if there isn't cheap fsub instruction.
		if (!IsOperationLegalOrCustom(node.IsStrictFPOpcode ? ISD.STRICT_FSUB : ISD.FSUB, srcVT))
			return false;
		let cst = dag.GetConstantFP(APFloat.FromInt(apfSem, signMask, false), loc, srcVT);
		SDValue sel = default;
		if (node.IsStrictFPOpcode)
		{
			sel = dag.GetSetCC(loc, setCCVT, src, cst, CondCode.SETLT, node[0], true);
			chain = sel.GetValue(1);
		}
		else
			sel = dag.GetSetCC(loc, setCCVT, src, cst, CondCode.SETLT);
		let strict = node.IsStrictFPOpcode || ShouldUseStrictFPTOINT(srcVT, dstVT, false);
		if (strict)
		{
			// Expand based on maximum range of FP_TO_SINT, if the value exceeds the
			// signmask then offset (the result of which should be fully representable).
			// Sel = Src < 0x8000000000000000
			// FltOfs = select Sel, 0, 0x8000000000000000
			// IntOfs = select Sel, 0, 0x8000000000000000
			// Result = fp_to_sint(Src - FltOfs) ^ IntOfs
			// TODO: Should any fast-math-flags be set for the FSUB?
			let fltOfs = dag.GetSelect(loc, srcVT, sel, dag.GetConstantFP(0.0, loc, srcVT), cst);
			sel = dag.GetBoolExtOrTrunc(sel, loc, dstSetCCVT, dstVT);
			let intOfs = dag.GetSelect(loc, dstVT, sel, dag.GetConstant(0, loc, dstVT), dag.GetConstant(signMask, loc, dstVT));
			SDValue sInt = default;
			if (node.IsStrictFPOpcode)
			{
				let val = dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](srcVT, MVT.Other), SDValue[?](chain, src, fltOfs));
				sInt = dag.GetNode(ISD.STRICT_FP_TO_SINT, loc, EVT[?](dstVT, MVT.Other), SDValue[?](val.GetValue(1), val));
				chain = sInt.GetValue(1);
			}
			else
			{
				let val = dag.GetNode(ISD.FSUB, loc, srcVT, src, fltOfs);
				sInt = dag.GetNode(ISD.FP_TO_SINT, loc, dstVT, val);
			}
			result = dag.GetNode(ISD.XOR, loc, dstVT, sInt, intOfs);
		}
		else
		{
			// Expand based on maximum range of FP_TO_SINT:
			// True = fp_to_sint(Src)
			// False = 0x8000000000000000 + fp_to_sint(Src - 0x8000000000000000)
			// Result = select (Src < 0x8000000000000000), True, False
			let trueValue = dag.GetNode(ISD.FP_TO_SINT, loc, dstVT, src);
			// TODO: Should any fast-math-flags be set for the FSUB?
			var falseValue = dag.GetNode(ISD.FP_TO_SINT, loc, dstVT, dag.GetNode(ISD.FSUB, loc, srcVT, src, cst));
			falseValue = dag.GetNode(ISD.XOR, loc, dstVT, falseValue, dag.GetConstant(signMask, loc, dstVT));
			sel = dag.GetBoolExtOrTrunc(sel, loc, dstSetCCVT, dstVT);
			result = dag.GetSelect(loc, dstVT, sel, trueValue, falseValue);
		}
		return true;
	}

	public bool ExpandUINTTOFP(SDNode node, ref SDValue result, ref SDValue chain, SelectionDAG dag)
	{
		// This transform is not correct for converting 0 when rounding mode is set
		// to round toward negative infinity which will produce -0.0. So disable
		// under strictfp.
		if (node.IsStrictFPOpcode)
			return false;
		let src = node[0];
		let srcVT = src.Type;
		let dstVT = node.GetType(0);
		// If the input is known to be non-negative and SINT_TO_FP is legal then use
		// it.
		if (node.mFlags.Has(.NonNeg) && IsOperationLegalOrCustom(ISD.SINT_TO_FP, srcVT))
		{
			result = dag.GetNode(ISD.SINT_TO_FP, node, dstVT, node[0]);
			return true;
		}
		if ((srcVT.Scalar != MVT.i64) || (dstVT.Scalar != MVT.f64))
			return false;
		// Only expand vector types if we have the appropriate vector bit
		// operations.
		if (srcVT.IsVector && (!IsOperationLegalOrCustom(ISD.SRL, srcVT) || !IsOperationLegalOrCustom(ISD.FADD, dstVT) ||
			!IsOperationLegalOrCustom(ISD.FSUB, dstVT) || !IsOperationLegalOrCustomOrPromote(ISD.OR, srcVT) || !IsOperationLegalOrCustomOrPromote(ISD.AND, srcVT)))
			return false;
		SDLoc loc = SDValue(node, 0);
		// Implementation of unsigned i64 to f64 following the algorithm in
		// __floatundidf in compiler_rt.  This implementation performs rounding
		// correctly in all rounding modes with the exception of converting 0
		// when rounding toward negative infinity. In that case the fsub will
		// produce -0.0. This will be added to +0.0 and produce -0.0 which is
		// incorrect.
		let twoP52 = dag.GetConstant(4841369599423283200, loc, srcVT);
		let twoP84PlusTwoP52 = dag.GetConstantFP(BitConverter.Convert<uint64, double>(0x4530000000100000), loc, dstVT);
		let twoP84 = dag.GetConstant(4985484787499139072, loc, srcVT);
		let loMask = dag.GetConstant(4294967295, loc, srcVT);
		let hiShift = dag.GetShiftAmountConstant(32, srcVT, loc);
		let lo = dag.GetNode(ISD.AND, loc, srcVT, src, loMask);
		let hi = dag.GetNode(ISD.SRL, loc, srcVT, src, hiShift);
		let loOr = dag.GetNode(ISD.OR, loc, srcVT, lo, twoP52);
		let hiOr = dag.GetNode(ISD.OR, loc, srcVT, hi, twoP84);
		let loFlt = dag.GetBitcast(dstVT, loOr);
		let hiFlt = dag.GetBitcast(dstVT, hiOr);
		let hiSub = dag.GetNode(ISD.FSUB, loc, dstVT, hiFlt, twoP84PlusTwoP52);
		result = dag.GetNode(ISD.FADD, loc, dstVT, loFlt, hiSub);
		return true;
	}

	public SDValue CreateSelectForFMINNUMFMAXNUM(SDNode node, SelectionDAG dag)
	{
		int32 opcode = node.mOpcode;
		if (node.mFlags.Has(.NoNaNs))
		{
			let pred = (opcode == ISD.FMINNUM) ? CondCode.SETLT : CondCode.SETGT;
			let type = node.GetType(0);
			if ((!IsCondCodeLegal(pred, type.Simple) || !IsOperationLegalOrCustom(ISD.VSELECT, type)) && type.IsVector)
				return default;
			let op1 = node[0];
			let op2 = node[1];
			return dag.GetSelectCC(node, op1, op2, op1, op2, pred, node.mFlags);
		}
		return default;
	}

	public SDValue ExpandFMINNUMFMAXNUM(SDNode node, SelectionDAG dag)
	{
		let expanded = ExpandVectorNaryOpBySplitting(node, dag);
		if (expanded.IsValid)
			return expanded;
		let type = node.GetType(0);
		if (type.IsScalableVector)
			Runtime.FatalError("Expanding fminnum/fmaxnum for scalable vectors is undefined.");
		SDLoc loc = node;
		int32 newOp = (node.mOpcode == ISD.FMINNUM) ? ISD.FMINNUM_IEEE : ISD.FMAXNUM_IEEE;
		if (IsOperationLegalOrCustom(newOp, type))
		{
			var quiet0 = node[0];
			var quiet1 = node[1];
			if (!node.mFlags.Has(.NoNaNs))
			{
				// Insert canonicalizes if it's possible we need to quiet to get correct
				// sNaN behavior.
				if (!dag.IsKnownNeverSNaN(quiet0))
					quiet0 = dag.GetNode(ISD.FCANONICALIZE, loc, type, quiet0, node.mFlags);
				if (!dag.IsKnownNeverSNaN(quiet1))
					quiet1 = dag.GetNode(ISD.FCANONICALIZE, loc, type, quiet1, node.mFlags);
			}
			return dag.GetNode(newOp, loc, type, quiet0, quiet1, node.mFlags);
		}
		// If the target has FMINIMUM/FMAXIMUM but not FMINNUM/FMAXNUM use that
		// instead if there are no NaNs and there can't be an incompatible zero
		// compare: at least one operand isn't +/-0, or there are no signed-zeros.
		if ((node.mFlags.Has(.NoNaNs) || (dag.IsKnownNeverNaN(node[0]) && dag.IsKnownNeverNaN(node[1]))) &&
			(node.mFlags.Has(.NoSignedZeros) || dag.IsKnownNeverZeroFloat(node[0]) || dag.IsKnownNeverZeroFloat(node[1])))
		{
			int32 ieee2018Op = (node.mOpcode == ISD.FMINNUM) ? ISD.FMINIMUM : ISD.FMAXIMUM;
			if (IsOperationLegalOrCustom(ieee2018Op, type))
				return dag.GetNode(ieee2018Op, loc, type, node[0], node[1], node.mFlags);
		}
		let selCC = CreateSelectForFMINNUMFMAXNUM(node, dag);
		if (selCC.IsValid)
			return selCC;
		return default;
	}

	public SDValue ExpandFMINIMUMFMAXIMUM(SDNode n, SelectionDAG dag)
	{
		let expanded = ExpandVectorNaryOpBySplitting(n, dag);
		if (expanded.IsValid)
			return expanded;
		SDLoc loc = n;
		let lhs = n[0];
		let rhs = n[1];
		int32 opc = n.mOpcode;
		let type = n.GetType(0);
		let ccvt = GetSetCCResultType(dag.mDataLayout, type);
		let isMax = opc == ISD.FMAXIMUM;
		let flags = n.mFlags;
		// First, implement comparison not propagating NaN. If no native fmin or fmax
		// available, use plain select with setcc instead.
		SDValue minMax = default;
		int32 compOpcIeee = isMax ? ISD.FMAXNUM_IEEE : ISD.FMINNUM_IEEE;
		int32 compOpc = isMax ? ISD.FMAXNUM : ISD.FMINNUM;
		// FIXME: We should probably define fminnum/fmaxnum variants with correct
		// signed zero behavior.
		var minMaxMustRespectOrderedZero = false;
		if (IsOperationLegalOrCustom(compOpcIeee, type))
		{
			minMax = dag.GetNode(compOpcIeee, loc, type, lhs, rhs, flags);
			minMaxMustRespectOrderedZero = true;
		}
		else if (IsOperationLegalOrCustom(compOpc, type))
			minMax = dag.GetNode(compOpc, loc, type, lhs, rhs, flags);
		else
		{
			if (type.IsVector && !IsOperationLegalOrCustom(ISD.VSELECT, type))
				return dag.UnrollVectorOp(n);
			// NaN (if exists) will be propagated later, so orderness doesn't matter.
			let compare = dag.GetSetCC(loc, ccvt, lhs, rhs, isMax ? CondCode.SETOGT : CondCode.SETOLT);
			minMax = dag.GetSelect(loc, type, compare, lhs, rhs, flags);
		}
		// Propagate any NaN of both operands
		if (!n.mFlags.Has(.NoNaNs) && (!dag.IsKnownNeverNaN(rhs) || !dag.IsKnownNeverNaN(lhs)))
		{
			let fpNaN = APFloat.QuietNaN(type.Scalar.FloatKind);
			minMax = dag.GetSelect(loc, type, dag.GetSetCC(loc, ccvt, lhs, rhs, CondCode.SETUO), dag.GetConstantFP(fpNaN, loc, type), minMax, flags);
		}
		// fminimum/fmaximum requires -0.0 less than +0.0
		if (!minMaxMustRespectOrderedZero && !n.mFlags.Has(.NoSignedZeros) && !dag.IsKnownNeverZeroFloat(rhs) && !dag.IsKnownNeverZeroFloat(lhs))
		{
			let isZero = dag.GetSetCC(loc, ccvt, minMax, dag.GetConstantFP(0.0, loc, type), CondCode.SETOEQ);
			let testZero = dag.GetTargetConstant((uint64)(isMax ? FPClassTest.PosZero : FPClassTest.NegZero), loc, MVT.i32);
			let lCmp = dag.GetSelect(loc, type, dag.GetNode(ISD.IS_FPCLASS, loc, ccvt, lhs, testZero), lhs, minMax, flags);
			let rCmp = dag.GetSelect(loc, type, dag.GetNode(ISD.IS_FPCLASS, loc, ccvt, rhs, testZero), rhs, lCmp, flags);
			minMax = dag.GetSelect(loc, type, isZero, rCmp, minMax, flags);
		}
		return minMax;
	}

	public SDValue ExpandFMINIMUMNUMFMAXIMUMNUM(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		var lhs = node[0];
		var rhs = node[1];
		int32 opc = node.mOpcode;
		let type = node.GetType(0);
		let ccvt = GetSetCCResultType(dag.mDataLayout, type);
		let isMax = opc == ISD.FMAXIMUMNUM;
		let flags = node.mFlags;
		int32 newOp = (opc == ISD.FMINIMUMNUM) ? ISD.FMINNUM_IEEE : ISD.FMAXNUM_IEEE;
		if (IsOperationLegalOrCustom(newOp, type))
		{
			if (!flags.Has(.NoNaNs))
			{
				// Insert canonicalizes if it's possible we need to quiet to get correct
				// sNaN behavior.
				if (!dag.IsKnownNeverSNaN(lhs))
					lhs = dag.GetNode(ISD.FCANONICALIZE, loc, type, lhs, flags);
				if (!dag.IsKnownNeverSNaN(rhs))
					rhs = dag.GetNode(ISD.FCANONICALIZE, loc, type, rhs, flags);
			}
			return dag.GetNode(newOp, loc, type, lhs, rhs, flags);
		}
		// We can use FMINIMUM/FMAXIMUM if there is no NaN, since it has
		// same behaviors for all of other cases: +0.0 vs -0.0 included.
		if (flags.Has(.NoNaNs) || (dag.IsKnownNeverNaN(lhs) && dag.IsKnownNeverNaN(rhs)))
		{
			int32 ieee2019Op = (opc == ISD.FMINIMUMNUM) ? ISD.FMINIMUM : ISD.FMAXIMUM;
			if (IsOperationLegalOrCustom(ieee2019Op, type))
				return dag.GetNode(ieee2019Op, loc, type, lhs, rhs, flags);
		}
		// FMINNUM/FMAXMUM returns qNaN if either operand is sNaN, and it may return
		// either one for +0.0 vs -0.0.
		if ((flags.Has(.NoNaNs) || (dag.IsKnownNeverSNaN(lhs) && dag.IsKnownNeverSNaN(rhs))) &&
			(flags.Has(.NoSignedZeros) || dag.IsKnownNeverZeroFloat(lhs) || dag.IsKnownNeverZeroFloat(rhs)))
		{
			int32 ieee2008Op = (opc == ISD.FMINIMUMNUM) ? ISD.FMINNUM : ISD.FMAXNUM;
			if (IsOperationLegalOrCustom(ieee2008Op, type))
				return dag.GetNode(ieee2008Op, loc, type, lhs, rhs, flags);
		}
		if (type.IsVector && (IsOperationLegalOrCustomOrPromote(opc, type.Scalar) || !IsOperationLegalOrCustom(ISD.VSELECT, type)))
			return dag.UnrollVectorOp(node);
		// If only one operand is NaN, override it with another operand.
		if (!flags.Has(.NoNaNs) && !dag.IsKnownNeverNaN(lhs))
			lhs = dag.GetSelectCC(loc, lhs, lhs, rhs, lhs, CondCode.SETUO);
		if (!flags.Has(.NoNaNs) && !dag.IsKnownNeverNaN(rhs))
			rhs = dag.GetSelectCC(loc, rhs, rhs, lhs, rhs, CondCode.SETUO);
		// Always prefer RHS if equal.
		let minMax = dag.GetSelectCC(loc, lhs, rhs, lhs, rhs, isMax ? CondCode.SETGT : CondCode.SETLT);
		// TODO: We need quiet sNaN if strictfp.
		// Fixup signed zero behavior.
		if (flags.Has(.NoSignedZeros) || dag.IsKnownNeverZeroFloat(lhs) || dag.IsKnownNeverZeroFloat(rhs))
			return minMax;
		let testZero = dag.GetTargetConstant((uint64)(isMax ? FPClassTest.PosZero : FPClassTest.NegZero), loc, MVT.i32);
		let isZero = dag.GetSetCC(loc, ccvt, minMax, dag.GetConstantFP(0.0, loc, type), CondCode.SETEQ);
		let intVT = type.ChangeTypeToInteger();
		let floatVT = type.ChangeElementType(MVT.f32);
		var lhsTrunc = lhs;
		if (!IsTypeLegal(intVT) && !IsOperationLegalOrCustom(ISD.IS_FPCLASS, type))
			lhsTrunc = dag.GetNode(ISD.FP_ROUND, loc, floatVT, lhs, dag.GetIntPtrConstant(0, loc, true));
		// It's OK to select from LHS and MinMax, with only one ISD::IS_FPCLASS, as
		// we preferred RHS when generate MinMax, if the operands are equal.
		let retZero = dag.GetSelect(loc, type, dag.GetNode(ISD.IS_FPCLASS, loc, ccvt, lhsTrunc, testZero), lhs, minMax, flags);
		return dag.GetSelect(loc, type, isZero, retZero, minMax, flags);
	}

	/// Evaluates if the specified FP class test is better performed as the inverse (i.e. fewer instructions should be required to lower it). Returns
	/// the inverse, or None if it is not. (Of llvm/lib/CodeGen/CodeGenCommonISel.cpp.)
	public static FPClassTest InvertFPClassTestIfSimpler(FPClassTest test, bool useFCmp)
	{
		let inverted = ~test & .All;
		// Pick the direction with fewer tests
		switch (inverted)
		{
		case .NaN, .SNaN, .QNaN, .Inf, .PosInf, .NegInf, .Normal, .PosNormal, .NegNormal, .Subnormal, .PosSubnormal, .NegSubnormal, .Zero, .PosZero, .NegZero, .Finite,
			.PosFinite, .NegFinite, .Zero | .NaN, .Subnormal | .Zero, .Subnormal | .Zero | .NaN:
			return inverted;
		case .Inf | .NaN, .PosInf | .NaN, .NegInf | .NaN:
			// If we're trying to use fcmp, we can take advantage of the nan check behavior of the compare (but this is more instructions in the integer
			// expansion).
			return useFCmp ? inverted : .None;
		default:
			return .None;
		}
	}

	/// Returns a true value if if this FPClassTest can be performed with an ordered
	/// fcmp to 0, and a false value if it's an unordered fcmp to 0. Returns
	/// std::nullopt if it cannot be performed as a compare with 0.
	public static bool? IsFCmpEqualZero(FPClassTest test, FloatKind semantics, MachineFunction mf)
	{
		let orderedMask = test & ~FPClassTest.NaN;
		let nanTest = test & FPClassTest.NaN;
		let isOrdered = nanTest == FPClassTest.None;
		let isUnordered = nanTest == FPClassTest.NaN;
		// Skip cases that are testing for only a qnan or snan.
		if (!isOrdered && !isUnordered)
			return null;
		if ((orderedMask == FPClassTest.Zero) && (mf.mSource.GetDenormalMode(semantics).mInput == DenormalModeKind.IEEE))
			return isOrdered;
		if ((orderedMask == (FPClassTest.Zero | FPClassTest.Subnormal)) && mf.mSource.GetDenormalMode(semantics).InputsAreZero)
			return isOrdered;
		return null;
	}

	public SDValue ExpandISFPCLASS(EVT resultVT, SDValue op, FPClassTest origTestMask, SDNodeFlags flags, SDLoc loc, SelectionDAG dag)
	{
		var op;
		var operandVT = op.Type;
		var test = origTestMask;
		// Degenerated cases.
		if (test == FPClassTest.None)
			return dag.GetBoolConstant(false, loc, resultVT, operandVT);
		if (test == FPClassTest.All)
			return dag.GetBoolConstant(true, loc, resultVT, operandVT);
		// PPC double double is a pair of doubles, of which the higher part determines
		// the value class.
		if (operandVT == MVT.ppcf128)
		{
			op = dag.GetNode(ISD.EXTRACT_ELEMENT, loc, MVT.f64, op, dag.GetConstant(1, loc, MVT.i32));
			operandVT = MVT.f64;
		}
		// Floating-point type properties.
		let scalarFloatVT = operandVT.Scalar;
		let semantics = scalarFloatVT.FloatKind;
		let isF80 = scalarFloatVT == MVT.f80;
		// Some checks can be implemented using float comparisons, if floating point
		// exceptions are ignored.
		if (flags.Has(.NoFPExcept) && IsOperationLegalOrCustom(ISD.SETCC, operandVT.Scalar))
		{
			var fpTestMask = test;
			var isInvertedFP = false;
			let invertedFPCheck = InvertFPClassTestIfSimpler(fpTestMask, true);
			if (invertedFPCheck != .None)
			{
				fpTestMask = invertedFPCheck;
				isInvertedFP = true;
			}
			let orderedCmpOpcode = isInvertedFP ? CondCode.SETUNE : CondCode.SETOEQ;
			let unorderedCmpOpcode = isInvertedFP ? CondCode.SETONE : CondCode.SETUEQ;
			// See if we can fold an | fcNan into an unordered compare.
			var orderedFPTestMask = fpTestMask & ~FPClassTest.NaN;
			// Can't fold the ordered check if we're only testing for snan or qnan
			// individually.
			if ((fpTestMask & FPClassTest.NaN) != FPClassTest.NaN)
				orderedFPTestMask = fpTestMask;
			let isOrdered = fpTestMask == orderedFPTestMask;
			let isCmp0 = IsFCmpEqualZero(fpTestMask, semantics, dag.mMF);
			if (isCmp0.HasValue && IsCondCodeLegalOrCustom(isCmp0.Value ? orderedCmpOpcode : unorderedCmpOpcode, operandVT.Scalar.Simple))
			{
				// If denormals could be implicitly treated as 0, this is not equivalent
				// to a compare with 0 since it will also be true for denormals.
				return dag.GetSetCC(loc, resultVT, op, dag.GetConstantFP(0.0, loc, operandVT), isCmp0.Value ? orderedCmpOpcode : unorderedCmpOpcode);
			}
			if ((fpTestMask == FPClassTest.NaN) && IsCondCodeLegalOrCustom(isInvertedFP ? CondCode.SETO : CondCode.SETUO, operandVT.Scalar.Simple))
				return dag.GetSetCC(loc, resultVT, op, op, isInvertedFP ? CondCode.SETO : CondCode.SETUO);
			let isOrderedInf = fpTestMask == FPClassTest.Inf;
			if (((fpTestMask == FPClassTest.Inf) || (fpTestMask == (FPClassTest.Inf | FPClassTest.NaN))) &&
				IsCondCodeLegalOrCustom(isOrderedInf ? orderedCmpOpcode : unorderedCmpOpcode, operandVT.Scalar.Simple) &&
				IsOperationLegalOrCustom(ISD.FABS, operandVT.Scalar) && (IsOperationLegal(ISD.ConstantFP, operandVT.Scalar) || (operandVT.IsVector &&
				IsOperationLegalOrCustom(ISD.BUILD_VECTOR, operandVT))))
			{
				// isinf(x) --> fabs(x) == inf
				let abs = dag.GetNode(ISD.FABS, loc, operandVT, op);
				let inf = dag.GetConstantFP(APFloat.Infinity(semantics), loc, operandVT);
				return dag.GetSetCC(loc, resultVT, abs, inf, isOrderedInf ? orderedCmpOpcode : unorderedCmpOpcode);
			}
			if (((orderedFPTestMask == FPClassTest.PosInf) || (orderedFPTestMask == FPClassTest.NegInf)) &&
				IsCondCodeLegalOrCustom(isOrdered ? orderedCmpOpcode : unorderedCmpOpcode, operandVT.Simple))
			{
				// isposinf(x) --> x == inf
				// isneginf(x) --> x == -inf
				// isposinf(x) || nan --> x u== inf
				// isneginf(x) || nan --> x u== -inf
				let inf = dag.GetConstantFP(APFloat.Infinity(semantics, orderedFPTestMask == FPClassTest.NegInf), loc, operandVT);
				return dag.GetSetCC(loc, resultVT, op, inf, isOrdered ? orderedCmpOpcode : unorderedCmpOpcode);
			}
			if ((orderedFPTestMask == (FPClassTest.Subnormal | FPClassTest.Zero)) && !isOrdered)
			{
				// TODO: Could handle ordered case, but it produces worse code for
				// x86. Maybe handle ordered if fabs is free?
				let orderedOp = isInvertedFP ? CondCode.SETUGE : CondCode.SETOLT;
				let unorderedOp = isInvertedFP ? CondCode.SETOGE : CondCode.SETULT;
				if (IsCondCodeLegalOrCustom(isOrdered ? orderedOp : unorderedOp, operandVT.Scalar.Simple))
				{
					// (issubnormal(x) || iszero(x)) --> fabs(x) < smallest_normal
					// TODO: Maybe only makes sense if fabs is free. Integer test of
					// exponent bits seems better for x86.
					let abs = dag.GetNode(ISD.FABS, loc, operandVT, op);
					let smallestNormal = dag.GetConstantFP(APFloat.SmallestNormalized(semantics), loc, operandVT);
					return dag.GetSetCC(loc, resultVT, abs, smallestNormal, isOrdered ? orderedOp : unorderedOp);
				}
			}
			if (fpTestMask == FPClassTest.Normal)
			{
				// TODO: Handle unordered
				let isFiniteOp = isInvertedFP ? CondCode.SETUGE : CondCode.SETOLT;
				let isNormalOp = isInvertedFP ? CondCode.SETOLT : CondCode.SETUGE;
				if (IsCondCodeLegalOrCustom(isFiniteOp, operandVT.Scalar.Simple) && IsCondCodeLegalOrCustom(isNormalOp, operandVT.Scalar.Simple) &&
					IsFAbsFree(operandVT))
				{
					// isnormal(x) --> fabs(x) < infinity && !(fabs(x) < smallest_normal)
					let inf = dag.GetConstantFP(APFloat.Infinity(semantics), loc, operandVT);
					let smallestNormal = dag.GetConstantFP(APFloat.SmallestNormalized(semantics), loc, operandVT);
					let abs = dag.GetNode(ISD.FABS, loc, operandVT, op);
					let isFinite = dag.GetSetCC(loc, resultVT, abs, inf, isFiniteOp);
					let isNormal = dag.GetSetCC(loc, resultVT, abs, smallestNormal, isNormalOp);
					int32 logicOp = isInvertedFP ? ISD.OR : ISD.AND;
					return dag.GetNode(logicOp, loc, resultVT, isFinite, isNormal);
				}
			}
		}
		// Some checks may be represented as inversion of simpler check, for example
		// "inf|normal|subnormal|zero" => !"nan".
		var isInverted = false;
		let invertedCheck = InvertFPClassTestIfSimpler(test, false);
		if (invertedCheck != .None)
		{
			test = invertedCheck;
			isInverted = true;
		}
		// In the general case use integer operations.
		int bitSize = operandVT.ScalarBits;
		let intVT = operandVT.ChangeElementType(EVT.Integer(bitSize));
		let opAsInt = dag.GetBitcast(intVT, op);
		// Various masks.
		let signBit = APInt.SignedMin(bitSize);
		let valueMask = APInt.SignedMax(bitSize);
		// All bits but sign.
		let inf = APFloat.Infinity(semantics).mBits;
		// Exp and int bit.
		int explicitIntBitInF80 = 63;
		var expMask = inf;
		if (isF80)
			expMask.ClearBit(explicitIntBitInF80);
		let allOneMantissa = APFloat.Largest(semantics).mBits & ~inf;
		let qNaNBitMask = APInt.OneBit(bitSize, allOneMantissa.ActiveBits - 1);
		let inversionMask = APInt.AllOnes(resultVT.ScalarBits);
		let valueMaskV = dag.GetConstant(valueMask, loc, intVT);
		let signBitV = dag.GetConstant(signBit, loc, intVT);
		let expMaskV = dag.GetConstant(expMask, loc, intVT);
		let zeroV = dag.GetConstant(0, loc, intVT);
		let infV = dag.GetConstant(inf, loc, intVT);
		let resultInversionMask = dag.GetConstant(inversionMask, loc, resultVT);
		SDValue res = default;
		void AppendResult(SDValue partialRes)
		{
			if (partialRes.IsValid)
			{
				if (res.IsValid)
					res = dag.GetNode(ISD.OR, loc, resultVT, res, partialRes);
				else
					res = partialRes;
			}
		}
		SDValue intBitIsSetV = default;
		// Explicit integer bit in f80 mantissa is set.
		SDValue GetIntBitIsSet()
		{
			if (!intBitIsSetV.IsValid)
			{
				var intBitMask = APInt(bitSize, 0);
				intBitMask.SetBit(explicitIntBitInF80);
				let intBitMaskV = dag.GetConstant(intBitMask, loc, intVT);
				let intBitV = dag.GetNode(ISD.AND, loc, intVT, opAsInt, intBitMaskV);
				intBitIsSetV = dag.GetSetCC(loc, resultVT, intBitV, zeroV, CondCode.SETNE);
			}
			return intBitIsSetV;
		}
		// Split the value into sign bit and absolute value.
		let absV = dag.GetNode(ISD.AND, loc, intVT, opAsInt, valueMaskV);
		let signV = dag.GetSetCC(loc, resultVT, opAsInt, dag.GetConstant(0, loc, intVT), CondCode.SETLT);
		// Tests that involve more than one class should be processed first.
		SDValue partialRes = default;
		if (isF80)
		{
		}
		else if ((test & FPClassTest.Finite) == FPClassTest.Finite)
		{
			// finite(V) ==> abs(V) < exp_mask
			partialRes = dag.GetSetCC(loc, resultVT, absV, expMaskV, CondCode.SETLT);
			test &= ~FPClassTest.Finite;
		}
		else if ((test & FPClassTest.Finite) == FPClassTest.PosFinite)
		{
			// finite(V) && V > 0 ==> V < exp_mask
			partialRes = dag.GetSetCC(loc, resultVT, opAsInt, expMaskV, CondCode.SETULT);
			test &= ~FPClassTest.PosFinite;
		}
		else if ((test & FPClassTest.Finite) == FPClassTest.NegFinite)
		{
			// finite(V) && V < 0 ==> abs(V) < exp_mask && signbit == 1
			partialRes = dag.GetSetCC(loc, resultVT, absV, expMaskV, CondCode.SETLT);
			partialRes = dag.GetNode(ISD.AND, loc, resultVT, partialRes, signV);
			test &= ~FPClassTest.NegFinite;
		}
		AppendResult(partialRes);
		let partialCheck = test & (FPClassTest.Zero | FPClassTest.Subnormal);
		if (partialCheck != .None)
		{
			// fcZero | fcSubnormal => test all exponent bits are 0
			// TODO: Handle sign bit specific cases
			if (partialCheck == (FPClassTest.Zero | FPClassTest.Subnormal))
			{
				let expBits = dag.GetNode(ISD.AND, loc, intVT, opAsInt, expMaskV);
				let expIsZero = dag.GetSetCC(loc, resultVT, expBits, zeroV, CondCode.SETEQ);
				AppendResult(expIsZero);
				test &= (~partialCheck & FPClassTest.All);
			}
		}
		// Check for individual classes.
		FPClassTest partialCheck = test & FPClassTest.Zero;
		if (partialCheck != .None)
		{
			if (partialCheck == FPClassTest.PosZero)
				partialRes = dag.GetSetCC(loc, resultVT, opAsInt, zeroV, CondCode.SETEQ);
			else if (partialCheck == FPClassTest.Zero)
				partialRes = dag.GetSetCC(loc, resultVT, absV, zeroV, CondCode.SETEQ);
			else
				partialRes = dag.GetSetCC(loc, resultVT, opAsInt, signBitV, CondCode.SETEQ);
			AppendResult(partialRes);
		}
		partialCheck = test & FPClassTest.Subnormal;
		if (partialCheck != .None)
		{
			// issubnormal(V) ==> unsigned(abs(V) - 1) < (all mantissa bits set)
			// issubnormal(V) && V>0 ==> unsigned(V - 1) < (all mantissa bits set)
			let v = (partialCheck == FPClassTest.PosSubnormal) ? opAsInt : absV;
			let mantissaV = dag.GetConstant(allOneMantissa, loc, intVT);
			let vMinusOneV = dag.GetNode(ISD.SUB, loc, intVT, v, dag.GetConstant(1, loc, intVT));
			partialRes = dag.GetSetCC(loc, resultVT, vMinusOneV, mantissaV, CondCode.SETULT);
			if (partialCheck == FPClassTest.NegSubnormal)
				partialRes = dag.GetNode(ISD.AND, loc, resultVT, partialRes, signV);
			AppendResult(partialRes);
		}
		partialCheck = test & FPClassTest.Inf;
		if (partialCheck != .None)
		{
			if (partialCheck == FPClassTest.PosInf)
				partialRes = dag.GetSetCC(loc, resultVT, opAsInt, infV, CondCode.SETEQ);
			else if (partialCheck == FPClassTest.Inf)
				partialRes = dag.GetSetCC(loc, resultVT, absV, infV, CondCode.SETEQ);
			else
			{
				// ISD::fcNegInf
				let negInf = APFloat.Infinity(semantics, true).mBits;
				let negInfV = dag.GetConstant(negInf, loc, intVT);
				partialRes = dag.GetSetCC(loc, resultVT, opAsInt, negInfV, CondCode.SETEQ);
			}
			AppendResult(partialRes);
		}
		partialCheck = test & FPClassTest.NaN;
		if (partialCheck != .None)
		{
			let infWithQnanBit = inf | qNaNBitMask;
			let infWithQnanBitV = dag.GetConstant(infWithQnanBit, loc, intVT);
			if (partialCheck == FPClassTest.NaN)
			{
				// isnan(V) ==> abs(V) > int(inf)
				partialRes = dag.GetSetCC(loc, resultVT, absV, infV, CondCode.SETGT);
				if (isF80)
				{
					// Recognize unsupported values as NaNs for compatibility with glibc.
					// In them (exp(V)==0) == int_bit.
					let expBits = dag.GetNode(ISD.AND, loc, intVT, absV, expMaskV);
					let expIsZero = dag.GetSetCC(loc, resultVT, expBits, zeroV, CondCode.SETEQ);
					let isPseudo = dag.GetSetCC(loc, resultVT, GetIntBitIsSet(), expIsZero, CondCode.SETEQ);
					partialRes = dag.GetNode(ISD.OR, loc, resultVT, partialRes, isPseudo);
				}
			}
			else if (partialCheck == FPClassTest.QNaN)
			{
				// isquiet(V) ==> abs(V) >= (unsigned(Inf) | quiet_bit)
				partialRes = dag.GetSetCC(loc, resultVT, absV, infWithQnanBitV, CondCode.SETGE);
			}
			else
			{
				// ISD::fcSNan
				// issignaling(V) ==> abs(V) > unsigned(Inf) &&
				//                    abs(V) < (unsigned(Inf) | quiet_bit)
				let isNan = dag.GetSetCC(loc, resultVT, absV, infV, CondCode.SETGT);
				let isNotQnan = dag.GetSetCC(loc, resultVT, absV, infWithQnanBitV, CondCode.SETLT);
				partialRes = dag.GetNode(ISD.AND, loc, resultVT, isNan, isNotQnan);
			}
			AppendResult(partialRes);
		}
		partialCheck = test & FPClassTest.Normal;
		if (partialCheck != .None)
		{
			// isnormal(V) ==> (0 < exp < max_exp) ==> (unsigned(exp-1) < (max_exp-1))
			let expLSB = expMask & ~expMask.Shl(1);
			let expLSBV = dag.GetConstant(expLSB, loc, intVT);
			let expMinus1 = dag.GetNode(ISD.SUB, loc, intVT, absV, expLSBV);
			let expLimit = expMask - expLSB;
			let expLimitV = dag.GetConstant(expLimit, loc, intVT);
			partialRes = dag.GetSetCC(loc, resultVT, expMinus1, expLimitV, CondCode.SETULT);
			if (partialCheck == FPClassTest.NegNormal)
				partialRes = dag.GetNode(ISD.AND, loc, resultVT, partialRes, signV);
			else if (partialCheck == FPClassTest.PosNormal)
			{
				let posSignV = dag.GetNode(ISD.XOR, loc, resultVT, signV, resultInversionMask);
				partialRes = dag.GetNode(ISD.AND, loc, resultVT, partialRes, posSignV);
			}
			if (isF80)
				partialRes = dag.GetNode(ISD.AND, loc, resultVT, partialRes, GetIntBitIsSet());
			AppendResult(partialRes);
		}
		if (!res.IsValid)
			return dag.GetConstant(isInverted ? 1 : 0, loc, resultVT);
		if (isInverted)
			res = dag.GetNode(ISD.XOR, loc, resultVT, res, resultInversionMask);
		return res;
	}

	/// Only expand vector types if we have the appropriate vector bit operations.
	public static bool CanExpandVectorCTPOP(TargetLowering tli, EVT type)
	{
		int len = type.ScalarBits;
		return tli.IsOperationLegalOrCustom(ISD.ADD, type) && tli.IsOperationLegalOrCustom(ISD.SUB, type) && tli.IsOperationLegalOrCustom(ISD.SRL, type) &&
			((len == 8) || tli.IsOperationLegalOrCustom(ISD.MUL, type)) && tli.IsOperationLegalOrCustomOrPromote(ISD.AND, type);
	}

	public SDValue ExpandCTPOP(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		var op = node[0];
		int len = type.ScalarBits;
		// TODO: Add support for irregular type lengths.
		if (!((len <= 128) && ((len % 8) == 0)))
			return default;
		// Only expand vector types if we have the appropriate vector bit operations.
		if (type.IsVector && !CanExpandVectorCTPOP(this, type))
			return default;
		// This is the "best" algorithm from
		// http://graphics.stanford.edu/~seander/bithacks.html#CountBitsSetParallel
		let mask55 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x55)), loc, type);
		let mask33 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x33)), loc, type);
		let mask0F = dag.GetConstant(APInt.Splat(len, APInt(8, 0x0F)), loc, type);
		// v = v - ((v >> 1) & 0x55555555...)
		op = dag.GetNode(ISD.SUB, loc, type, op, dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(1, loc, shVT)), mask55));
		// v = (v & 0x33333333...) + ((v >> 2) & 0x33333333...)
		op = dag.GetNode(ISD.ADD, loc, type, dag.GetNode(ISD.AND, loc, type, op, mask33), dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.SRL, loc, type, op,
			dag.GetConstant(2, loc, shVT)), mask33));
		// v = (v + (v >> 4)) & 0x0F0F0F0F...
		op = dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.ADD, loc, type, op, dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(4, loc, shVT))), mask0F);
		if (len <= 8)
			return op;
		// Avoid the multiply if we only have 2 bytes to add.
		// TODO: Only doing this for scalars because vectors weren't as obviously
		// improved.
		if ((len == 16) && !type.IsVector)
		{
			// v = (v + (v >> 8)) & 0x00FF;
			return dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.ADD, loc, type, op, dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(8, loc, shVT))),
				dag.GetConstant(0xFF, loc, type));
		}
		// v = (v * 0x01010101...) >> (Len - 8)
		SDValue v = default;
		if (IsOperationLegalOrCustomOrPromote(ISD.MUL, GetTypeToTransformTo(type)))
		{
			let mask01 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x01)), loc, type);
			v = dag.GetNode(ISD.MUL, loc, type, op, mask01);
		}
		else
		{
			v = op;
			for (int shift = 8; shift < len; shift *= 2)
			{
				let shiftC = dag.GetShiftAmountConstant((uint64)shift, type, loc);
				v = dag.GetNode(ISD.ADD, loc, type, v, dag.GetNode(ISD.SHL, loc, type, v, shiftC));
			}
		}
		return dag.GetNode(ISD.SRL, loc, type, v, dag.GetConstant((uint64)(len - 8), loc, shVT));
	}

	public SDValue ExpandVPCTPOP(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		var op = node[0];
		let mask = node[1];
		let vl = node[2];
		int len = type.ScalarBits;
		// TODO: Add support for irregular type lengths.
		if (!((len <= 128) && ((len % 8) == 0)))
			return default;
		// This is same algorithm of expandCTPOP from
		// http://graphics.stanford.edu/~seander/bithacks.html#CountBitsSetParallel
		let mask55 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x55)), loc, type);
		let mask33 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x33)), loc, type);
		let mask0F = dag.GetConstant(APInt.Splat(len, APInt(8, 0x0F)), loc, type);
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		SDValue tmp5 = default;
		// v = v - ((v >> 1) & 0x55555555...)
		tmp1 = dag.GetNode(ISD.VP_AND, loc, type, dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(1, loc, shVT), mask, vl), mask55, mask, vl);
		op = dag.GetNode(ISD.VP_SUB, loc, type, op, tmp1, mask, vl);
		// v = (v & 0x33333333...) + ((v >> 2) & 0x33333333...)
		tmp2 = dag.GetNode(ISD.VP_AND, loc, type, op, mask33, mask, vl);
		tmp3 = dag.GetNode(ISD.VP_AND, loc, type, dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(2, loc, shVT), mask, vl), mask33, mask, vl);
		op = dag.GetNode(ISD.VP_ADD, loc, type, tmp2, tmp3, mask, vl);
		// v = (v + (v >> 4)) & 0x0F0F0F0F...
		tmp4 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(4, loc, shVT), mask, vl);
			tmp5 = dag.GetNode(ISD.VP_ADD, loc, type, op, tmp4, mask, vl);
		op = dag.GetNode(ISD.VP_AND, loc, type, tmp5, mask0F, mask, vl);
		if (len <= 8)
			return op;
		// v = (v * 0x01010101...) >> (Len - 8)
		SDValue v = default;
		if (IsOperationLegalOrCustomOrPromote(ISD.VP_MUL, GetTypeToTransformTo(type)))
		{
			let mask01 = dag.GetConstant(APInt.Splat(len, APInt(8, 0x01)), loc, type);
			v = dag.GetNode(ISD.VP_MUL, loc, type, op, mask01, mask, vl);
		}
		else
		{
			v = op;
			for (int shift = 8; shift < len; shift *= 2)
			{
				let shiftC = dag.GetShiftAmountConstant((uint64)shift, type, loc);
				v = dag.GetNode(ISD.VP_ADD, loc, type, v, dag.GetNode(ISD.VP_SHL, loc, type, v, shiftC, mask, vl), mask, vl);
			}
		}
		return dag.GetNode(ISD.VP_SRL, loc, type, v, dag.GetConstant((uint64)(len - 8), loc, shVT), mask, vl);
	}

	public SDValue ExpandCTLZ(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		var op = node[0];
		int numBitsPerElt = type.ScalarBits;
		// If the non-ZERO_UNDEF version is supported we can use that instead.
		if ((node.mOpcode == ISD.CTLZ_ZERO_UNDEF) && IsOperationLegalOrCustom(ISD.CTLZ, type))
			return dag.GetNode(ISD.CTLZ, loc, type, op);
		// If the ZERO_UNDEF version is supported use that and handle the zero case.
		if (IsOperationLegalOrCustom(ISD.CTLZ_ZERO_UNDEF, type))
		{
			let setCCVT = GetSetCCResultType(dag.mDataLayout, type);
			let ctlz = dag.GetNode(ISD.CTLZ_ZERO_UNDEF, loc, type, op);
			let zero = dag.GetConstant(0, loc, type);
			let srcIsZero = dag.GetSetCC(loc, setCCVT, op, zero, CondCode.SETEQ);
			return dag.GetSelect(loc, type, srcIsZero, dag.GetConstant((uint64)numBitsPerElt, loc, type), ctlz);
		}
		// Only expand vector types if we have the appropriate vector bit operations.
		// This includes the operations needed to expand CTPOP if it isn't supported.
		if (type.IsVector && (!MathExtras.IsPowerOf2((uint32)numBitsPerElt) || (!IsOperationLegalOrCustom(ISD.CTPOP, type) &&
			!CanExpandVectorCTPOP(this, type)) || !IsOperationLegalOrCustom(ISD.SRL, type) || !IsOperationLegalOrCustomOrPromote(ISD.OR, type)))
			return default;
		// for now, we do this:
		// x = x | (x >> 1);
		// x = x | (x >> 2);
		// ...
		// x = x | (x >>16);
		// x = x | (x >>32); // for 64-bit input
		// return popcount(~x);
		// Ref: "Hacker's Delight" by Henry Warren
		for (int i = 0; (1 << i) < numBitsPerElt; i++)
		{
			let tmp = dag.GetConstant(((uint64)1) << i, loc, shVT);
			op = dag.GetNode(ISD.OR, loc, type, op, dag.GetNode(ISD.SRL, loc, type, op, tmp));
		}
		op = dag.GetNot(loc, op, type);
		return dag.GetNode(ISD.CTPOP, loc, type, op);
	}

	public SDValue ExpandVPCTLZ(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let shVT = GetShiftAmountTy(type, dag.mDataLayout);
		var op = node[0];
		let mask = node[1];
		let vl = node[2];
		int numBitsPerElt = type.ScalarBits;
		// do this:
		// x = x | (x >> 1);
		// x = x | (x >> 2);
		// ...
		// x = x | (x >>16);
		// x = x | (x >>32); // for 64-bit input
		// return popcount(~x);
		for (int i = 0; (1 << i) < numBitsPerElt; i++)
		{
			let tmp = dag.GetConstant(((uint64)1) << i, loc, shVT);
			op = dag.GetNode(ISD.VP_OR, loc, type, op, dag.GetNode(ISD.VP_SRL, loc, type, op, tmp, mask, vl), mask, vl);
		}
		op = dag.GetNode(ISD.VP_XOR, loc, type, op, dag.GetAllOnesConstant(loc, type), mask, vl);
		return dag.GetNode(ISD.VP_CTPOP, loc, type, op, mask, vl);
	}

	public SDValue CTTZTableLookup(SDNode node, SelectionDAG dag, SDLoc loc, EVT type, SDValue op, int bitWidth)
	{
		if ((bitWidth != 32) && (bitWidth != 64))
			return default;
		let deBruijn = (bitWidth == 32) ? APInt(32, 0x077CB531) : APInt(64, 0x0218A392CD3D5DBF);
		let td = dag.mDataLayout;
		let ptrInfo = MachinePointerInfo.ConstantPool(dag.mMF);
		int shiftAmt = bitWidth - MathExtras.Log2((uint32)bitWidth);
		let neg = dag.GetNode(ISD.SUB, loc, type, dag.GetConstant(0, loc, type), op);
		var lookup = dag.GetNode(ISD.SRL, loc, type, dag.GetNode(ISD.MUL, loc, type, dag.GetNode(ISD.AND, loc, type, op, neg), dag.GetConstant(deBruijn, loc,
			type)), dag.GetShiftAmountConstant((uint64)shiftAmt, type, loc));
		lookup = dag.GetSExtOrTrunc(lookup, loc, GetPointerTy(td));
		let table = scope List<uint8>()..Resize(bitWidth);
		for (int i < bitWidth)
		{
			let shl = deBruijn.Shl(i);
			let lshr = shl.LShr(shiftAmt);
			table[(int)lshr.ZExtValue] = (uint8)i;
		}
		// Create a ConstantArray in Constant Pool
		let ca = dag.mContext.GetString(.((char8*)table.Ptr, table.Count));
		let cpIdx = dag.GetConstantPool(ca, GetPointerTy(td), td.PreferredAlign(ca.mType));
		let extLoad = dag.GetExtLoad(LoadExtType.ZExtLoad, loc, type, dag.EntryNode, dag.GetMemBasePlusOffset(cpIdx, lookup, loc), ptrInfo, MVT.i8);
		if (node.mOpcode == ISD.CTTZ_ZERO_UNDEF)
			return extLoad;
		let setCCVT = GetSetCCResultType(dag.mDataLayout, type);
		let zero = dag.GetConstant(0, loc, type);
		let srcIsZero = dag.GetSetCC(loc, setCCVT, op, zero, CondCode.SETEQ);
		return dag.GetSelect(loc, type, srcIsZero, dag.GetConstant((uint64)bitWidth, loc, type), extLoad);
	}

	public SDValue ExpandCTTZ(SDNode node, SelectionDAG dag)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let op = node[0];
		int numBitsPerElt = type.ScalarBits;
		// If the non-ZERO_UNDEF version is supported we can use that instead.
		if ((node.mOpcode == ISD.CTTZ_ZERO_UNDEF) && IsOperationLegalOrCustom(ISD.CTTZ, type))
			return dag.GetNode(ISD.CTTZ, loc, type, op);
		// If the ZERO_UNDEF version is supported use that and handle the zero case.
		if (IsOperationLegalOrCustom(ISD.CTTZ_ZERO_UNDEF, type))
		{
			let setCCVT = GetSetCCResultType(dag.mDataLayout, type);
			let cttz = dag.GetNode(ISD.CTTZ_ZERO_UNDEF, loc, type, op);
			let zero = dag.GetConstant(0, loc, type);
			let srcIsZero = dag.GetSetCC(loc, setCCVT, op, zero, CondCode.SETEQ);
			return dag.GetSelect(loc, type, srcIsZero, dag.GetConstant((uint64)numBitsPerElt, loc, type), cttz);
		}
		// Only expand vector types if we have the appropriate vector bit operations.
		// This includes the operations needed to expand CTPOP if it isn't supported.
		if (type.IsVector && (!MathExtras.IsPowerOf2((uint32)numBitsPerElt) || (!IsOperationLegalOrCustom(ISD.CTPOP, type) &&
			!IsOperationLegalOrCustom(ISD.CTLZ, type) && !CanExpandVectorCTPOP(this, type)) || !IsOperationLegalOrCustom(ISD.SUB, type) ||
			!IsOperationLegalOrCustomOrPromote(ISD.AND, type) || !IsOperationLegalOrCustomOrPromote(ISD.XOR, type)))
			return default;
		// Emit Table Lookup if ISD::CTPOP used in the fallback path below is going
		// to be expanded or converted to a libcall.
		if (!type.IsVector && !IsOperationLegalOrCustomOrPromote(ISD.CTPOP, type) && !IsOperationLegal(ISD.CTLZ, type))
		{
			let v = CTTZTableLookup(node, dag, loc, type, op, numBitsPerElt);
			if (v.IsValid)
				return v;
		}
		// for now, we use: { return popcount(~x & (x - 1)); }
		// unless the target has ctlz but not ctpop, in which case we use:
		// { return 32 - nlz(~x & (x-1)); }
		// Ref: "Hacker's Delight" by Henry Warren
		let tmp = dag.GetNode(ISD.AND, loc, type, dag.GetNot(loc, op, type), dag.GetNode(ISD.SUB, loc, type, op, dag.GetConstant(1, loc, type)));
		// If ISD::CTLZ is legal and CTPOP isn't, then do that instead.
		if (IsOperationLegal(ISD.CTLZ, type) && !IsOperationLegal(ISD.CTPOP, type))
			return dag.GetNode(ISD.SUB, loc, type, dag.GetConstant((uint64)numBitsPerElt, loc, type), dag.GetNode(ISD.CTLZ, loc, type, tmp));
		return dag.GetNode(ISD.CTPOP, loc, type, tmp);
	}

	public SDValue ExpandVPCTTZ(SDNode node, SelectionDAG dag)
	{
		let op = node[0];
		let mask = node[1];
		let vl = node[2];
		SDLoc loc = node;
		let type = node.GetType(0);
		// Same as the vector part of expandCTTZ, use: popcount(~x & (x - 1))
		let not = dag.GetNode(ISD.VP_XOR, loc, type, op, dag.GetAllOnesConstant(loc, type), mask, vl);
		let minusOne = dag.GetNode(ISD.VP_SUB, loc, type, op, dag.GetConstant(1, loc, type), mask, vl);
		let tmp = dag.GetNode(ISD.VP_AND, loc, type, not, minusOne, mask, vl);
		return dag.GetNode(ISD.VP_CTPOP, loc, type, tmp, mask, vl);
	}

	public SDValue ExpandVPCTTZElements(SDNode n, SelectionDAG dag)
	{
		// %cond = to_bool_vec %source
		// %splat = splat /*val=*/VL
		// %tz = step_vector
		// %v = vp.select %cond, /*true=*/tz, /*false=*/%splat
		// %r = vp.reduce.umin %v
		SDLoc loc = n;
		var source = n[0];
		let mask = n[1];
		let evl = n[2];
		var srcVT = source.Type;
		let resVT = n.GetType(0);
		let resVecVT = EVT.Vector(resVT, srcVT.Count);
		// Convert to boolean vector.
		if (srcVT.Scalar != MVT.i1)
		{
			let allZero = dag.GetConstant(0, loc, srcVT);
			srcVT = EVT.Vector(MVT.i1, srcVT.Count);
			source = dag.GetNode(ISD.VP_SETCC, loc, srcVT, source, allZero, dag.GetCondCode(CondCode.SETNE), mask, evl);
		}
		let extEVL = dag.GetZExtOrTrunc(evl, loc, resVT);
		let splat = dag.GetSplat(resVecVT, loc, extEVL);
		let stepVec = dag.GetStepVector(loc, resVecVT);
		let select = dag.GetNode(ISD.VP_SELECT, loc, resVecVT, source, stepVec, splat, evl);
		return dag.GetNode(ISD.VP_REDUCE_UMIN, loc, resVT, extEVL, select, mask, evl);
	}

	public SDValue ExpandVectorFindLastActive(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		var mask = n[0];
		let maskVT = mask.Type;
		let boolVT = maskVT.Scalar;
		// Find a suitable type for a stepvector.
		var vScaleRange = ConstantRange.GetFull(1);
		// Fixed length default.
		if (maskVT.IsScalableVector)
			vScaleRange = ValueTracking.GetVScaleRange(dag.mMF.mSource, 64);
		let tli = dag.mTLI;
		let eltWidth = tli.GetBitWidthForCttzElements(boolVT.GetType(dag.mContext), maskVT.Count, maskVT.IsScalableVector, true, vScaleRange);
		var stepVT = MVT.Integer(eltWidth);
		var stepVecVT = maskVT.ChangeVectorElementType(stepVT);
		// If promotion or widening is required to make the type legal, do it here.
		// Promotion of integers within LegalizeVectorOps is looking for types of
		// the same size but with a smaller number of larger elements, not the usual
		// larger size with the same number of larger elements.
		let typeAction = tli.GetTypeAction(stepVecVT.Simple);
		SDValue stepVec = default;
		if (typeAction == LegalizeTypeAction.PromoteInteger)
		{
			stepVecVT = tli.GetTypeToTransformTo(stepVecVT);
			stepVT = stepVecVT.Scalar.Simple;
			stepVec = dag.GetStepVector(loc, stepVecVT);
		}
		else if (typeAction == LegalizeTypeAction.WidenVector)
		{
			// For widening, the element count changes. Create a step vector with only
			// the original elements valid and zeros for padding. Also widen the mask.
			let wideVecVT = tli.GetTypeToTransformTo(stepVecVT);
			let wideNumElts = wideVecVT.Count;
			// Build widened step vector: <0, 1, ..., OrigNumElts-1, poison, poison, ..>
			let origStepVec = dag.GetStepVector(loc, stepVecVT);
			let undefStep = dag.GetPoison(wideVecVT);
			stepVec = dag.GetInsertSubvector(loc, undefStep, origStepVec, 0);
			// Widen mask: pad with zeros.
			let wideMaskVT = EVT.Vector(boolVT, wideNumElts);
			let zeroMask = dag.GetConstant(0, loc, wideMaskVT);
			mask = dag.GetInsertSubvector(loc, zeroMask, mask, 0);
			stepVecVT = wideVecVT;
			stepVT = wideVecVT.Scalar.Simple;
		}
		else
			stepVec = dag.GetStepVector(loc, stepVecVT);
		// Zero out lanes with inactive elements, then find the highest remaining
		// value from the stepvector.
		let zeroes = dag.GetConstant(0, loc, stepVecVT);
		let activeElts = dag.GetSelect(loc, stepVecVT, mask, stepVec, zeroes);
		let highestIdx = dag.GetNode(ISD.VECREDUCE_UMAX, loc, stepVT, activeElts);
		return dag.GetZExtOrTrunc(highestIdx, loc, n.GetType(0));
	}

	public SDValue ExpandABS(SDNode n, SelectionDAG dag, bool isNegative = false)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var op = n[0];
		// abs(x) -> smax(x,sub(0,x))
		if (!isNegative && IsOperationLegal(ISD.SUB, type) && IsOperationLegal(ISD.SMAX, type))
		{
			let zero = dag.GetConstant(0, loc, type);
			op = dag.GetFreeze(op);
			return dag.GetNode(ISD.SMAX, loc, type, op, dag.GetNode(ISD.SUB, loc, type, zero, op));
		}
		// abs(x) -> umin(x,sub(0,x))
		if (!isNegative && IsOperationLegal(ISD.SUB, type) && IsOperationLegal(ISD.UMIN, type))
		{
			let zero = dag.GetConstant(0, loc, type);
			op = dag.GetFreeze(op);
			return dag.GetNode(ISD.UMIN, loc, type, op, dag.GetNode(ISD.SUB, loc, type, zero, op));
		}
		// 0 - abs(x) -> smin(x, sub(0,x))
		if (isNegative && IsOperationLegal(ISD.SUB, type) && IsOperationLegal(ISD.SMIN, type))
		{
			let zero = dag.GetConstant(0, loc, type);
			op = dag.GetFreeze(op);
			return dag.GetNode(ISD.SMIN, loc, type, op, dag.GetNode(ISD.SUB, loc, type, zero, op));
		}
		// Only expand vector types if we have the appropriate vector operations.
		if (type.IsVector && (!IsOperationLegalOrCustom(ISD.SRA, type) || (!isNegative && !IsOperationLegalOrCustom(ISD.ADD, type)) || (isNegative &&
			!IsOperationLegalOrCustom(ISD.SUB, type)) || !IsOperationLegalOrCustomOrPromote(ISD.XOR, type)))
			return default;
		op = dag.GetFreeze(op);
		let shift = dag.GetNode(ISD.SRA, loc, type, op, dag.GetShiftAmountConstant((uint64)(type.ScalarBits - 1), type, loc));
		let xor = dag.GetNode(ISD.XOR, loc, type, op, shift);
		// abs(x) -> Y = sra (X, size(X)-1); sub (xor (X, Y), Y)
		if (!isNegative)
			return dag.GetNode(ISD.SUB, loc, type, xor, shift);
		// 0 - abs(x) -> Y = sra (X, size(X)-1); sub (Y, xor (X, Y))
		return dag.GetNode(ISD.SUB, loc, type, shift, xor);
	}

	public SDValue ExpandABD(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var lhs = n[0];
		var rhs = n[1];
		let isSigned = n.mOpcode == ISD.ABDS;
		// abds(lhs, rhs) -> sub(smax(lhs,rhs), smin(lhs,rhs))
		// abdu(lhs, rhs) -> sub(umax(lhs,rhs), umin(lhs,rhs))
		int32 maxOpc = isSigned ? ISD.SMAX : ISD.UMAX;
		int32 minOpc = isSigned ? ISD.SMIN : ISD.UMIN;
		if (IsOperationLegal(maxOpc, type) && IsOperationLegal(minOpc, type))
		{
			lhs = dag.GetFreeze(lhs);
			rhs = dag.GetFreeze(rhs);
			let max = dag.GetNode(maxOpc, loc, type, lhs, rhs);
			let min = dag.GetNode(minOpc, loc, type, lhs, rhs);
			return dag.GetNode(ISD.SUB, loc, type, max, min);
		}
		// abdu(lhs, rhs) -> or(usubsat(lhs,rhs), usubsat(rhs,lhs))
		if (!isSigned && IsOperationLegal(ISD.USUBSAT, type))
		{
			lhs = dag.GetFreeze(lhs);
			rhs = dag.GetFreeze(rhs);
			return dag.GetNode(ISD.OR, loc, type, dag.GetNode(ISD.USUBSAT, loc, type, lhs, rhs), dag.GetNode(ISD.USUBSAT, loc, type, rhs, lhs));
		}
		// If the subtract doesn't overflow then just use abs(sub())
		let isNonNegative = dag.SignBitIsZero(lhs) && dag.SignBitIsZero(rhs);
		if (dag.WillNotOverflowSub(isSigned || isNonNegative, lhs, rhs))
			return dag.GetNode(ISD.ABS, loc, type, dag.GetNode(ISD.SUB, loc, type, lhs, rhs));
		if (dag.WillNotOverflowSub(isSigned || isNonNegative, rhs, lhs))
			return dag.GetNode(ISD.ABS, loc, type, dag.GetNode(ISD.SUB, loc, type, rhs, lhs));
		let ccvt = GetSetCCResultType(dag.mDataLayout, type);
		let cc = isSigned ? CondCode.SETGT : CondCode.SETUGT;
		lhs = dag.GetFreeze(lhs);
		rhs = dag.GetFreeze(rhs);
		let cmp = dag.GetSetCC(loc, ccvt, lhs, rhs, cc);
		// Branchless expansion iff cmp result is allbits:
		// abds(lhs, rhs) -> sub(sgt(lhs, rhs), xor(sgt(lhs, rhs), sub(lhs, rhs)))
		// abdu(lhs, rhs) -> sub(ugt(lhs, rhs), xor(ugt(lhs, rhs), sub(lhs, rhs)))
		if ((ccvt == type) && (GetBooleanContents(type) == BooleanContent.ZeroOrNegativeOne))
		{
			let diff = dag.GetNode(ISD.SUB, loc, type, lhs, rhs);
			let xor = dag.GetNode(ISD.XOR, loc, type, diff, cmp);
			return dag.GetNode(ISD.SUB, loc, type, cmp, xor);
		}
		// Similar to the branchless expansion, if we don't prefer selects, use the
		// (sign-extended) usubo overflow flag if the (scalar) type is illegal as this
		// is more likely to legalize cleanly: abdu(lhs, rhs) -> sub(xor(sub(lhs,
		// rhs), uof(lhs, rhs)), uof(lhs, rhs))
		if (!isSigned && type.IsScalarInteger && !IsTypeLegal(type) && !PreferSelectsOverBooleanArithmetic(type))
		{
			let uSubO = dag.GetNode(ISD.USUBO, loc, dag.GetVTList(type, MVT.i1), SDValue[?](lhs, rhs));
			let cmp = dag.GetNode(ISD.SIGN_EXTEND, loc, type, uSubO.GetValue(1));
			let xor = dag.GetNode(ISD.XOR, loc, type, uSubO.GetValue(0), cmp);
			return dag.GetNode(ISD.SUB, loc, type, xor, cmp);
		}
		// FIXME: Should really try to split the vector in case it's legal on a
		// subvector.
		if (type.IsVector && !IsOperationLegalOrCustom(ISD.VSELECT, type))
			return dag.UnrollVectorOp(n);
		// abds(lhs, rhs) -> select(sgt(lhs,rhs), sub(lhs,rhs), sub(rhs,lhs))
		// abdu(lhs, rhs) -> select(ugt(lhs,rhs), sub(lhs,rhs), sub(rhs,lhs))
		return dag.GetSelect(loc, type, cmp, dag.GetNode(ISD.SUB, loc, type, lhs, rhs), dag.GetNode(ISD.SUB, loc, type, rhs, lhs));
	}

	public SDValue ExpandAVG(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var lhs = n[0];
		var rhs = n[1];
		int32 opc = n.mOpcode;
		let isFloor = (opc == ISD.AVGFLOORS) || (opc == ISD.AVGFLOORU);
		let isSigned = (opc == ISD.AVGCEILS) || (opc == ISD.AVGFLOORS);
		int32 sumOpc = isFloor ? ISD.ADD : ISD.SUB;
		int32 signOpc = isFloor ? ISD.AND : ISD.OR;
		int32 shiftOpc = isSigned ? ISD.SRA : ISD.SRL;
		int32 extOpc = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
		// If the operands are already extended, we can add+shift.
		let isExt = (isSigned && (dag.ComputeNumSignBits(lhs) >= 2) && (dag.ComputeNumSignBits(rhs) >= 2)) || (!isSigned &&
			(dag.ComputeKnownBits(lhs).CountMinLeadingZeros >= 1) && (dag.ComputeKnownBits(rhs).CountMinLeadingZeros >= 1));
		if (isExt)
		{
			var sum = dag.GetNode(ISD.ADD, loc, type, lhs, rhs);
			if (!isFloor)
				sum = dag.GetNode(ISD.ADD, loc, type, sum, dag.GetConstant(1, loc, type));
			return dag.GetNode(shiftOpc, loc, type, sum, dag.GetShiftAmountConstant(1, type, loc));
		}
		// For scalars, see if we can efficiently extend/truncate to use add+shift.
		if (type.IsScalarInteger)
		{
			int bw = type.ScalarBits;
			let extVT = EVT.Integer(2 * bw);
			if (IsTypeLegal(extVT) && IsTruncateFree(extVT, type))
			{
				lhs = dag.GetNode(extOpc, loc, extVT, lhs);
				rhs = dag.GetNode(extOpc, loc, extVT, rhs);
				var avg = dag.GetNode(ISD.ADD, loc, extVT, lhs, rhs);
				if (!isFloor)
					avg = dag.GetNode(ISD.ADD, loc, extVT, avg, dag.GetConstant(1, loc, extVT));
				// Just use SRL as we will be truncating away the extended sign bits.
				avg = dag.GetNode(ISD.SRL, loc, extVT, avg, dag.GetShiftAmountConstant(1, extVT, loc));
				return dag.GetNode(ISD.TRUNCATE, loc, type, avg);
			}
		}
		// avgflooru(lhs, rhs) -> or(lshr(add(lhs, rhs),1),shl(overflow, typesize-1))
		if ((opc == ISD.AVGFLOORU) && type.IsScalarInteger && !IsTypeLegal(type))
		{
			let uAddWithOverflow = dag.GetNode(ISD.UADDO, loc, dag.GetVTList(type, MVT.i1), SDValue[?](rhs, lhs));
			let sum = uAddWithOverflow.GetValue(0);
			let overflow = uAddWithOverflow.GetValue(1);
			// Right shift the sum by 1
			let lShrVal = dag.GetNode(ISD.SRL, loc, type, sum, dag.GetShiftAmountConstant(1, type, loc));
			let zeroExtOverflow = dag.GetNode(ISD.ANY_EXTEND, loc, type, overflow);
			let overflowShl = dag.GetNode(ISD.SHL, loc, type, zeroExtOverflow, dag.GetShiftAmountConstant((uint64)(type.ScalarBits - 1), type, loc));
			return dag.GetNode(ISD.OR, loc, type, lShrVal, overflowShl);
		}
		// avgceils(lhs, rhs) -> sub(or(lhs,rhs),ashr(xor(lhs,rhs),1))
		// avgceilu(lhs, rhs) -> sub(or(lhs,rhs),lshr(xor(lhs,rhs),1))
		// avgfloors(lhs, rhs) -> add(and(lhs,rhs),ashr(xor(lhs,rhs),1))
		// avgflooru(lhs, rhs) -> add(and(lhs,rhs),lshr(xor(lhs,rhs),1))
		lhs = dag.GetFreeze(lhs);
		rhs = dag.GetFreeze(rhs);
		let sign = dag.GetNode(signOpc, loc, type, lhs, rhs);
		let xor = dag.GetNode(ISD.XOR, loc, type, lhs, rhs);
		let shift = dag.GetNode(shiftOpc, loc, type, xor, dag.GetShiftAmountConstant(1, type, loc));
		return dag.GetNode(sumOpc, loc, type, sign, shift);
	}

	public SDValue ExpandBSWAP(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let op = n[0];
		if (!type.IsSimple)
			return default;
		let shvt = GetShiftAmountTy(type, dag.mDataLayout);
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		SDValue tmp5 = default;
		SDValue tmp6 = default;
		SDValue tmp7 = default;
		SDValue tmp8 = default;
		switch (type.Scalar.Simple)
		{
		case MVT.i16:
			return dag.GetNode(ISD.ROTL, loc, type, op, dag.GetConstant(8, loc, shvt));
		case MVT.i32:
			if (IsOperationLegalOrCustom(ISD.ROTR, type))
			{
				let mask = dag.GetConstant(0x00FF00FF, loc, type);
				// (x & 0x00FF00FF) rotr 8 | (x rotl 8) & 0x00FF00FF
				let and = dag.GetNode(ISD.AND, loc, type, op, mask);
				let rotr = dag.GetNode(ISD.ROTR, loc, type, and, dag.GetConstant(8, loc, shvt));
				let rotl = dag.GetNode(ISD.ROTR, loc, type, op, dag.GetConstant(24, loc, shvt));
				let and2 = dag.GetNode(ISD.AND, loc, type, rotl, mask);
				return dag.GetNode(ISD.OR, loc, type, rotr, and2);
			}
			tmp4 = dag.GetNode(ISD.SHL, loc, type, op, dag.GetConstant(24, loc, shvt));
			tmp3 = dag.GetNode(ISD.AND, loc, type, op, dag.GetConstant(0xFF00, loc, type));
			tmp3 = dag.GetNode(ISD.SHL, loc, type, tmp3, dag.GetConstant(8, loc, shvt));
			tmp2 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(8, loc, shvt));
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(0xFF00, loc, type));
			tmp1 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(24, loc, shvt));
			tmp4 = dag.GetNode(ISD.OR, loc, type, tmp4, tmp3);
			tmp2 = dag.GetNode(ISD.OR, loc, type, tmp2, tmp1);
			return dag.GetNode(ISD.OR, loc, type, tmp4, tmp2);
		case MVT.i64:
			tmp8 = dag.GetNode(ISD.SHL, loc, type, op, dag.GetConstant(56, loc, shvt));
			tmp7 = dag.GetNode(ISD.AND, loc, type, op, dag.GetConstant(((uint64)255) << 8, loc, type));
			tmp7 = dag.GetNode(ISD.SHL, loc, type, tmp7, dag.GetConstant(40, loc, shvt));
			tmp6 = dag.GetNode(ISD.AND, loc, type, op, dag.GetConstant(((uint64)255) << 16, loc, type));
			tmp6 = dag.GetNode(ISD.SHL, loc, type, tmp6, dag.GetConstant(24, loc, shvt));
			tmp5 = dag.GetNode(ISD.AND, loc, type, op, dag.GetConstant(((uint64)255) << 24, loc, type));
			tmp5 = dag.GetNode(ISD.SHL, loc, type, tmp5, dag.GetConstant(8, loc, shvt));
			tmp4 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(8, loc, shvt));
			tmp4 = dag.GetNode(ISD.AND, loc, type, tmp4, dag.GetConstant(((uint64)255) << 24, loc, type));
			tmp3 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(24, loc, shvt));
			tmp3 = dag.GetNode(ISD.AND, loc, type, tmp3, dag.GetConstant(((uint64)255) << 16, loc, type));
			tmp2 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(40, loc, shvt));
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(((uint64)255) << 8, loc, type));
			tmp1 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant(56, loc, shvt));
			tmp8 = dag.GetNode(ISD.OR, loc, type, tmp8, tmp7);
			tmp6 = dag.GetNode(ISD.OR, loc, type, tmp6, tmp5);
			tmp4 = dag.GetNode(ISD.OR, loc, type, tmp4, tmp3);
			tmp2 = dag.GetNode(ISD.OR, loc, type, tmp2, tmp1);
			tmp8 = dag.GetNode(ISD.OR, loc, type, tmp8, tmp6);
			tmp4 = dag.GetNode(ISD.OR, loc, type, tmp4, tmp2);
			return dag.GetNode(ISD.OR, loc, type, tmp8, tmp4);
		default:
			return default;
		}
	}

	public SDValue ExpandVPBSWAP(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let op = n[0];
		let mask = n[1];
		let evl = n[2];
		if (!type.IsSimple)
			return default;
		let shvt = GetShiftAmountTy(type, dag.mDataLayout);
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		SDValue tmp5 = default;
		SDValue tmp6 = default;
		SDValue tmp7 = default;
		SDValue tmp8 = default;
		switch (type.Scalar.Simple)
		{
		case MVT.i16:
			tmp1 = dag.GetNode(ISD.VP_SHL, loc, type, op, dag.GetConstant(8, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(8, loc, shvt), mask, evl);
			return dag.GetNode(ISD.VP_OR, loc, type, tmp1, tmp2, mask, evl);
		case MVT.i32:
			tmp4 = dag.GetNode(ISD.VP_SHL, loc, type, op, dag.GetConstant(24, loc, shvt), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_AND, loc, type, op, dag.GetConstant(0xFF00, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_SHL, loc, type, tmp3, dag.GetConstant(8, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(8, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_AND, loc, type, tmp2, dag.GetConstant(0xFF00, loc, type), mask, evl);
			tmp1 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(24, loc, shvt), mask, evl);
			tmp4 = dag.GetNode(ISD.VP_OR, loc, type, tmp4, tmp3, mask, evl);
			tmp2 = dag.GetNode(ISD.VP_OR, loc, type, tmp2, tmp1, mask, evl);
			return dag.GetNode(ISD.VP_OR, loc, type, tmp4, tmp2, mask, evl);
		case MVT.i64:
			tmp8 = dag.GetNode(ISD.VP_SHL, loc, type, op, dag.GetConstant(56, loc, shvt), mask, evl);
			tmp7 = dag.GetNode(ISD.VP_AND, loc, type, op, dag.GetConstant(((uint64)255) << 8, loc, type), mask, evl);
			tmp7 = dag.GetNode(ISD.VP_SHL, loc, type, tmp7, dag.GetConstant(40, loc, shvt), mask, evl);
			tmp6 = dag.GetNode(ISD.VP_AND, loc, type, op, dag.GetConstant(((uint64)255) << 16, loc, type), mask, evl);
			tmp6 = dag.GetNode(ISD.VP_SHL, loc, type, tmp6, dag.GetConstant(24, loc, shvt), mask, evl);
			tmp5 = dag.GetNode(ISD.VP_AND, loc, type, op, dag.GetConstant(((uint64)255) << 24, loc, type), mask, evl);
			tmp5 = dag.GetNode(ISD.VP_SHL, loc, type, tmp5, dag.GetConstant(8, loc, shvt), mask, evl);
			tmp4 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(8, loc, shvt), mask, evl);
			tmp4 = dag.GetNode(ISD.VP_AND, loc, type, tmp4, dag.GetConstant(((uint64)255) << 24, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(24, loc, shvt), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_AND, loc, type, tmp3, dag.GetConstant(((uint64)255) << 16, loc, type), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(40, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_AND, loc, type, tmp2, dag.GetConstant(((uint64)255) << 8, loc, type), mask, evl);
			tmp1 = dag.GetNode(ISD.VP_SRL, loc, type, op, dag.GetConstant(56, loc, shvt), mask, evl);
			tmp8 = dag.GetNode(ISD.VP_OR, loc, type, tmp8, tmp7, mask, evl);
			tmp6 = dag.GetNode(ISD.VP_OR, loc, type, tmp6, tmp5, mask, evl);
			tmp4 = dag.GetNode(ISD.VP_OR, loc, type, tmp4, tmp3, mask, evl);
			tmp2 = dag.GetNode(ISD.VP_OR, loc, type, tmp2, tmp1, mask, evl);
			tmp8 = dag.GetNode(ISD.VP_OR, loc, type, tmp8, tmp6, mask, evl);
			tmp4 = dag.GetNode(ISD.VP_OR, loc, type, tmp4, tmp2, mask, evl);
			return dag.GetNode(ISD.VP_OR, loc, type, tmp8, tmp4, mask, evl);
		default:
			return default;
		}
	}

	public SDValue ExpandBITREVERSE(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let op = n[0];
		let shvt = GetShiftAmountTy(type, dag.mDataLayout);
		int sz = type.ScalarBits;
		SDValue tmp = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		// If we can, perform BSWAP first and then the mask+swap the i4, then i2
		// and finally the i1 pairs.
		// TODO: We can easily support i4/i2 legal types if any target ever does.
		if ((sz >= 8) && MathExtras.IsPowerOf2((uint32)sz))
		{
			// Create the masks - repeating the pattern every byte.
			let mask4 = APInt.Splat(sz, APInt(8, 0x0F));
			let mask2 = APInt.Splat(sz, APInt(8, 0x33));
			let mask1 = APInt.Splat(sz, APInt(8, 0x55));
			// BSWAP if the type is wider than a single byte.
			tmp = (sz > 8) ? dag.GetNode(ISD.BSWAP, loc, type, op) : op;
			// swap i4: ((V >> 4) & 0x0F) | ((V & 0x0F) << 4)
			tmp2 = dag.GetNode(ISD.SRL, loc, type, tmp, dag.GetConstant(4, loc, shvt));
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(mask4, loc, type));
			tmp3 = dag.GetNode(ISD.AND, loc, type, tmp, dag.GetConstant(mask4, loc, type));
			tmp3 = dag.GetNode(ISD.SHL, loc, type, tmp3, dag.GetConstant(4, loc, shvt));
			tmp = dag.GetNode(ISD.OR, loc, type, tmp2, tmp3);
			// swap i2: ((V >> 2) & 0x33) | ((V & 0x33) << 2)
			tmp2 = dag.GetNode(ISD.SRL, loc, type, tmp, dag.GetConstant(2, loc, shvt));
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(mask2, loc, type));
			tmp3 = dag.GetNode(ISD.AND, loc, type, tmp, dag.GetConstant(mask2, loc, type));
			tmp3 = dag.GetNode(ISD.SHL, loc, type, tmp3, dag.GetConstant(2, loc, shvt));
			tmp = dag.GetNode(ISD.OR, loc, type, tmp2, tmp3);
			// swap i1: ((V >> 1) & 0x55) | ((V & 0x55) << 1)
			tmp2 = dag.GetNode(ISD.SRL, loc, type, tmp, dag.GetConstant(1, loc, shvt));
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(mask1, loc, type));
			tmp3 = dag.GetNode(ISD.AND, loc, type, tmp, dag.GetConstant(mask1, loc, type));
			tmp3 = dag.GetNode(ISD.SHL, loc, type, tmp3, dag.GetConstant(1, loc, shvt));
			tmp = dag.GetNode(ISD.OR, loc, type, tmp2, tmp3);
			return tmp;
		}
		tmp = dag.GetConstant(0, loc, type);
		int j = sz - 1;
		for (int i = 0; i < sz; i++, j--)
		{
			if (i < j)
				tmp2 = dag.GetNode(ISD.SHL, loc, type, op, dag.GetConstant((uint64)(j - i), loc, shvt));
			else
				tmp2 = dag.GetNode(ISD.SRL, loc, type, op, dag.GetConstant((uint64)(i - j), loc, shvt));
			let shift = APInt.OneBit(sz, j);
			tmp2 = dag.GetNode(ISD.AND, loc, type, tmp2, dag.GetConstant(shift, loc, type));
			tmp = dag.GetNode(ISD.OR, loc, type, tmp, tmp2);
		}
		return tmp;
	}

	public SDValue ExpandVPBITREVERSE(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let op = n[0];
		let mask = n[1];
		let evl = n[2];
		let shvt = GetShiftAmountTy(type, dag.mDataLayout);
		int sz = type.ScalarBits;
		SDValue tmp = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		// If we can, perform BSWAP first and then the mask+swap the i4, then i2
		// and finally the i1 pairs.
		// TODO: We can easily support i4/i2 legal types if any target ever does.
		if ((sz >= 8) && MathExtras.IsPowerOf2((uint32)sz))
		{
			// Create the masks - repeating the pattern every byte.
			let mask4 = APInt.Splat(sz, APInt(8, 0x0F));
			let mask2 = APInt.Splat(sz, APInt(8, 0x33));
			let mask1 = APInt.Splat(sz, APInt(8, 0x55));
			// BSWAP if the type is wider than a single byte.
			tmp = (sz > 8) ? dag.GetNode(ISD.VP_BSWAP, loc, type, op, mask, evl) : op;
			// swap i4: ((V >> 4) & 0x0F) | ((V & 0x0F) << 4)
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, tmp, dag.GetConstant(4, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_AND, loc, type, tmp2, dag.GetConstant(mask4, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_AND, loc, type, tmp, dag.GetConstant(mask4, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_SHL, loc, type, tmp3, dag.GetConstant(4, loc, shvt), mask, evl);
			tmp = dag.GetNode(ISD.VP_OR, loc, type, tmp2, tmp3, mask, evl);
			// swap i2: ((V >> 2) & 0x33) | ((V & 0x33) << 2)
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, tmp, dag.GetConstant(2, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_AND, loc, type, tmp2, dag.GetConstant(mask2, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_AND, loc, type, tmp, dag.GetConstant(mask2, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_SHL, loc, type, tmp3, dag.GetConstant(2, loc, shvt), mask, evl);
			tmp = dag.GetNode(ISD.VP_OR, loc, type, tmp2, tmp3, mask, evl);
			// swap i1: ((V >> 1) & 0x55) | ((V & 0x55) << 1)
			tmp2 = dag.GetNode(ISD.VP_SRL, loc, type, tmp, dag.GetConstant(1, loc, shvt), mask, evl);
			tmp2 = dag.GetNode(ISD.VP_AND, loc, type, tmp2, dag.GetConstant(mask1, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_AND, loc, type, tmp, dag.GetConstant(mask1, loc, type), mask, evl);
			tmp3 = dag.GetNode(ISD.VP_SHL, loc, type, tmp3, dag.GetConstant(1, loc, shvt), mask, evl);
			tmp = dag.GetNode(ISD.VP_OR, loc, type, tmp2, tmp3, mask, evl);
			return tmp;
		}
		return default;
	}

	public (SDValue, SDValue) ScalarizeVectorLoad(LoadSDNode ld, SelectionDAG dag)
	{
		SDLoc sl = ld;
		let chain = ld.Chain;
		var basePTR = ld.BasePtr;
		let srcVT = ld.mMemoryVT;
		let dstVT = ld.GetType(0);
		let extType = ld.ExtensionType;
		if (srcVT.IsScalableVector)
			Runtime.FatalError("Cannot scalarize scalable vector loads");
		let numElem = srcVT.Count;
		let srcEltVT = srcVT.Scalar;
		let dstEltVT = dstVT.Scalar;
		// A vector must always be stored in memory as-is, i.e. without any padding
		// between the elements, since various code depend on it, e.g. in the
		// handling of a bitcast of a vector type to int, which may be done with a
		// vector store followed by an integer load. A vector that does not have
		// elements that are byte-sized must therefore be stored as an integer
		// built out of the extracted vector elements.
		if (!srcEltVT.IsByteSized)
		{
			int numLoadBits = srcVT.StoreSizeInBits;
			let loadVT = EVT.Integer(numLoadBits);
			int numSrcBits = srcVT.Bits;
			let srcIntVT = EVT.Integer(numSrcBits);
			int srcEltBits = srcEltVT.Bits;
			let srcEltBitMask = dag.GetConstant(APInt.LowBitsSet(numLoadBits, srcEltBits), sl, loadVT);
			// Load the whole vector and avoid masking off the top bits as it makes
			// the codegen worse.
			let load = dag.GetExtLoad(LoadExtType.ExtLoad, sl, loadVT, chain, basePTR, ld.PointerInfo, srcIntVT, ld.BaseAlign, ld.mMMO.mFlags, ld.AAInfo);
			let vals = scope List<SDValue>();
			for (int idx < numElem)
			{
				int shiftIntoIdx = dag.mDataLayout.mBigEndian ? ((numElem - 1) - idx) : idx;
				let shiftAmount = dag.GetShiftAmountConstant((uint64)(shiftIntoIdx * srcEltVT.Bits), loadVT, sl);
				let shiftedElt = dag.GetNode(ISD.SRL, sl, loadVT, load, shiftAmount);
				let elt = dag.GetNode(ISD.AND, sl, loadVT, shiftedElt, srcEltBitMask);
				var scalar = dag.GetNode(ISD.TRUNCATE, sl, srcEltVT, elt);
				if (extType != LoadExtType.NonExtLoad)
				{
					int32 extendOp = SDPattern.GetExtForLoadExtType(false, extType);
					scalar = dag.GetNode(extendOp, sl, dstEltVT, scalar);
				}
				vals.Add(scalar);
			}
			var value = dag.GetBuildVector(dstVT, sl, vals);
			return (value, load.GetValue(1));
		}
		int stride = srcEltVT.Bits / 8;
		let vals = scope List<SDValue>();
		let loadChains = scope List<SDValue>();
		for (int idx < numElem)
		{
			let scalarLoad = dag.GetExtLoad(extType, sl, dstEltVT, chain, basePTR, ld.PointerInfo.WithOffset(idx * stride), srcEltVT, ld.BaseAlign, ld.mMMO.mFlags,
				ld.AAInfo);
			basePTR = dag.GetObjectPtrOffset(sl, basePTR, (uint64)stride);
			vals.Add(scalarLoad.GetValue(0));
			loadChains.Add(scalarLoad.GetValue(1));
		}
		var newChain = dag.GetNode(ISD.TokenFactor, sl, MVT.Other, loadChains);
		var value = dag.GetBuildVector(dstVT, sl, vals);
		return (value, newChain);
	}
}
