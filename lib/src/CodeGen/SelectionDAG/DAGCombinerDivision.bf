// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	/// Return true if divmod libcall is available.
	bool IsDivRemLibcallAvailable(SDNode node, bool isSigned, TargetLowering tli)
	{
		RTLIB lc;
		let nodeType = node.GetType(0);
		if (!nodeType.IsSimple)
			return false;
		switch (nodeType.Simple)
		{
		// No libcall for vector types.
		case MVT.i8:
			lc = isSigned ? RTLIB.SDIVREM_I8 : RTLIB.UDIVREM_I8;
		case MVT.i16:
			lc = isSigned ? RTLIB.SDIVREM_I16 : RTLIB.UDIVREM_I16;
		case MVT.i32:
			lc = isSigned ? RTLIB.SDIVREM_I32 : RTLIB.UDIVREM_I32;
		case MVT.i64:
			lc = isSigned ? RTLIB.SDIVREM_I64 : RTLIB.UDIVREM_I64;
		case MVT.i128:
			lc = isSigned ? RTLIB.SDIVREM_I128 : RTLIB.UDIVREM_I128;
		default:
			return false;
		}
		return tli.HasLibcall(lc);
	}

	/// Issue divrem if both quotient and remainder are needed.
	SDValue UseDivRem(SDNode node)
	{
		if (node.UseEmpty)
			return default;
		// This is a dead node, leave it alone.
		int32 opcode = node.mOpcode;
		let isSigned = (opcode == ISD.SDIV) || (opcode == ISD.SREM);
		int32 divRemOpc = isSigned ? ISD.SDIVREM : ISD.UDIVREM;
		// DivMod lib calls can still work on non-legal types if using lib-calls.
		let type = node.GetType(0);
		if (type.IsVector || !type.IsInteger)
			return default;
		if (!mTLI.IsTypeLegal(type) && !mTLI.IsOperationCustom(divRemOpc, type))
			return default;
		// If DIVREM is going to get expanded into a libcall,
		// but there is no libcall available, then don't combine.
		if (!mTLI.IsOperationLegalOrCustom(divRemOpc, type) && !IsDivRemLibcallAvailable(node, isSigned, mTLI))
			return default;
		// If div is legal, it's better to do the normal expansion
		int32 otherOpcode = 0;
		if ((opcode == ISD.SDIV) || (opcode == ISD.UDIV))
		{
			otherOpcode = isSigned ? ISD.SREM : ISD.UREM;
			if (mTLI.IsOperationLegalOrCustom(opcode, type))
				return default;
		}
		else
		{
			otherOpcode = isSigned ? ISD.SDIV : ISD.UDIV;
			if (mTLI.IsOperationLegalOrCustom(otherOpcode, type))
				return default;
		}
		let op0 = node[0];
		let op1 = node[1];
		SDValue combined = default;
		for (let user in op0.mNode.Users)
		{
			if ((user == node) || (user.mOpcode == ISD.DELETED_NODE) || user.UseEmpty)
				continue;
			// Convert the other matching node(s), too;
			// otherwise, the DIVREM may get target-legalized into something
			// target-specific that we won't be able to recognize.
			int32 userOpc = user.mOpcode;
			if (((userOpc == opcode) || (userOpc == otherOpcode) || (userOpc == divRemOpc)) && (user[0] == op0) && (user[1] == op1))
			{
				if (!combined.IsValid)
				{
					if (userOpc == otherOpcode)
					{
						let vts = mDAG.GetVTList(type, type);
						combined = mDAG.GetNode(divRemOpc, node, vts, op0, op1);
					}
					else if (userOpc == divRemOpc)
						combined = SDValue(user, 0);
					else
						continue;
				}
				if ((userOpc == ISD.SDIV) || (userOpc == ISD.UDIV))
					CombineTo(user, combined);
				else if ((userOpc == ISD.SREM) || (userOpc == ISD.UREM))
					CombineTo(user, combined.GetValue(1));
			}
		}
		return combined;
	}

	SDValue SimplifyDivRem(SDNode n, SelectionDAG dag)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		int32 opc = n.mOpcode;
		let isDiv = (ISD.SDIV == opc) || (ISD.UDIV == opc);
		// X / undef -> undef
		// X % undef -> undef
		// X / 0 -> undef
		// X % 0 -> undef
		// NOTE: This includes vectors where any divisor element is zero/undef.
		if (SelectionDAG.IsUndef(opc, n1))
			return dag.GetUndef(type);
		// undef / X -> 0
		// undef % X -> 0
		if (n0.IsUndef)
			return dag.GetConstant(0, loc, type);
		// 0 / X -> 0
		// 0 % X -> 0
		let n0c = SDPattern.IsConstOrConstSplat(n0);
		if ((n0c != null) && n0c.IsZero)
			return n0;
		// X / X -> 1
		// X % X -> 0
		if (n0 == n1)
			return dag.GetConstant(isDiv ? 1 : 0, loc, type);
		// X / 1 -> X
		// X % 1 -> 0
		// If this is a boolean op (single-bit element type), we can't have
		// division-by-zero or remainder-by-zero, so assume the divisor is 1.
		// TODO: Similarly, if we're zero-extending a boolean divisor, then assume
		// it's a 1.
		if (SDPattern.IsOneOrOneSplat(n1) || (type.Scalar == MVT.i1))
			return isDiv ? n0 : dag.GetConstant(0, loc, type);
		return default;
	}

	SDValue VisitSDIV(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		let ccvt = GetSetCCResultType(type);
		SDLoc loc = n;
		// fold (sdiv c1, c2) -> c1/c2
		let c = mDAG.FoldConstantArithmetic(ISD.SDIV, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// fold (sdiv X, -1) -> 0-X
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if ((n1c != null) && n1c.IsAllOnes)
			return mDAG.GetNegative(n0, loc, type);
		// fold (sdiv X, MIN_SIGNED) -> select(X == MIN_SIGNED, 1, 0)
		if ((n1c != null) && n1c.IsMinSignedValue)
			return mDAG.GetSelect(loc, type, mDAG.GetSetCC(loc, ccvt, n0, n1, CondCode.SETEQ), mDAG.GetConstant(1, loc, type), mDAG.GetConstant(0, loc, type));
		let v = SimplifyDivRem(n, mDAG);
		if (v.IsValid)
			return v;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// If we know the sign bits of both operands are zero, strength reduce to a
		// udiv instead.  Handles (X&15) /s 4 -> X&15 >> 2
		if (mDAG.SignBitIsZero(n1) && mDAG.SignBitIsZero(n0))
			return mDAG.GetNode(ISD.UDIV, loc, n1.Type, n0, n1);
		let v = VisitSDIVLike(n0, n1, n);
		if (v.IsValid)
		{
			// If the corresponding remainder node exists, update its users with
			// (Dividend - (Quotient * Divisor).
			let remNode = mDAG.GetNodeIfExists(ISD.SREM, n.mTypes, SDValue[?](n0, n1));
			if (remNode != null)
			{
				// If the sdiv has the exact flag we shouldn't propagate it to the
				// remainder node.
				if (!n.mFlags.Has(.Exact))
				{
					let mul = mDAG.GetNode(ISD.MUL, loc, type, v, n1);
					let sub = mDAG.GetNode(ISD.SUB, loc, type, n0, mul);
					AddToWorklist(mul.mNode);
					AddToWorklist(sub.mNode);
					CombineTo(remNode, sub);
				}
			}
			return v;
		}
		// sdiv, srem -> sdivrem
		// If the divisor is constant, then return DIVREM only if isIntDivCheap() is
		// true.  Otherwise, we break the simplification logic in visitREM().
		let attr = mDAG.mMF.mSource.mAttributes;
		if ((n1c == null) || mTLI.IsIntDivCheap(n.GetType(0), attr))
		{
			let divRem = UseDivRem(n);
			if (divRem.IsValid)
				return divRem;
		}
		return default;
	}

	bool IsDivisorPowerOfTwo(SDValue divisor)
	{
		// Helper for determining whether a value is a power-2 constant scalar or a
		// vector of such elements.
		bool IsPowerOfTwo(ConstantSDNode c)
		{
			if (c.IsZero || c.IsOpaque)
				return false;
			if (c.APIntValue.IsPowerOf2)
				return true;
			if (c.APIntValue.IsNegatedPowerOf2)
				return true;
			return false;
		}
		return SDPattern.MatchUnaryPredicate(divisor, scope => IsPowerOfTwo, false, true);
	}

	SDValue VisitSDIVLike(SDValue n0, SDValue n1, SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let ccvt = GetSetCCResultType(type);
		int bitWidth = type.ScalarBits;
		// fold (sdiv X, pow2) -> simple ops after legalize
		// FIXME: We check for the exact bit here because the generic lowering gives
		// better results in that case. The target-specific lowering should learn how
		// to handle exact sdivs efficiently.
		if (!n.mFlags.Has(.Exact) && IsDivisorPowerOfTwo(n1))
		{
			// Target-specific implementation of sdiv x, pow2.
			let res = BuildSDIVPow2(n);
			if (res.IsValid)
				return res;
			// Create constants that are functions of the shift amount value.
			let shiftAmtTy = GetShiftAmountTy(n0.Type);
			let bits = mDAG.GetConstant((uint64)bitWidth, loc, shiftAmtTy);
			var c1 = mDAG.GetNode(ISD.CTTZ, loc, type, n1);
			c1 = mDAG.GetZExtOrTrunc(c1, loc, shiftAmtTy);
			let inexact = mDAG.GetNode(ISD.SUB, loc, shiftAmtTy, bits, c1);
			if (!IsConstantOrConstantVector(inexact))
				return default;
			// Splat the sign bit into the register
			let sign = mDAG.GetNode(ISD.SRA, loc, type, n0, mDAG.GetConstant((uint64)(bitWidth - 1), loc, shiftAmtTy));
			AddToWorklist(sign.mNode);
			// Add (N0 < 0) ? abs2 - 1 : 0;
			let srl = mDAG.GetNode(ISD.SRL, loc, type, sign, inexact);
			AddToWorklist(srl.mNode);
			let add = mDAG.GetNode(ISD.ADD, loc, type, n0, srl);
			AddToWorklist(add.mNode);
			var sra = mDAG.GetNode(ISD.SRA, loc, type, add, c1);
			AddToWorklist(sra.mNode);
			// Special case: (sdiv X, 1) -> X
			// Special Case: (sdiv X, -1) -> 0-X
			let one = mDAG.GetConstant(1, loc, type);
			let allOnes = mDAG.GetAllOnesConstant(loc, type);
			let isOne = mDAG.GetSetCC(loc, ccvt, n1, one, CondCode.SETEQ);
			let isAllOnes = mDAG.GetSetCC(loc, ccvt, n1, allOnes, CondCode.SETEQ);
			let isOneOrAllOnes = mDAG.GetNode(ISD.OR, loc, ccvt, isOne, isAllOnes);
			sra = mDAG.GetSelect(loc, type, isOneOrAllOnes, n0, sra);
			// If dividing by a positive value, we're done. Otherwise, the result must
			// be negated.
			let zero = mDAG.GetConstant(0, loc, type);
			let sub = mDAG.GetNode(ISD.SUB, loc, type, zero, sra);
			// FIXME: Use SELECT_CC once we improve SELECT_CC constant-folding.
			let isNeg = mDAG.GetSetCC(loc, ccvt, n1, zero, CondCode.SETLT);
			let res = mDAG.GetSelect(loc, type, isNeg, sub, sra);
			return res;
		}
		// If integer divide is expensive and we satisfy the requirements, emit an
		// alternate sequence.  Targets may check function attributes for size/speed
		// trade-offs.
		let attr = mDAG.mMF.mSource.mAttributes;
		if (IsConstantOrConstantVector(n1, false, true) && !mTLI.IsIntDivCheap(n.GetType(0), attr))
		{
			let op = BuildSDIV(n);
			if (op.IsValid)
				return op;
		}
		return default;
	}

	SDValue VisitUDIV(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		let ccvt = GetSetCCResultType(type);
		SDLoc loc = n;
		// fold (udiv c1, c2) -> c1/c2
		let c = mDAG.FoldConstantArithmetic(ISD.UDIV, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// fold (udiv X, -1) -> select(X == -1, 1, 0)
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if ((n1c != null) && n1c.IsAllOnes && (ccvt.IsVector == type.IsVector))
			return mDAG.GetSelect(loc, type, mDAG.GetSetCC(loc, ccvt, n0, n1, CondCode.SETEQ), mDAG.GetConstant(1, loc, type), mDAG.GetConstant(0, loc, type));
		let v = SimplifyDivRem(n, mDAG);
		if (v.IsValid)
			return v;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		let v = VisitUDIVLike(n0, n1, n);
		if (v.IsValid)
		{
			// If the corresponding remainder node exists, update its users with
			// (Dividend - (Quotient * Divisor).
			let remNode = mDAG.GetNodeIfExists(ISD.UREM, n.mTypes, SDValue[?](n0, n1));
			if (remNode != null)
			{
				// If the udiv has the exact flag we shouldn't propagate it to the
				// remainder node.
				if (!n.mFlags.Has(.Exact))
				{
					let mul = mDAG.GetNode(ISD.MUL, loc, type, v, n1);
					let sub = mDAG.GetNode(ISD.SUB, loc, type, n0, mul);
					AddToWorklist(mul.mNode);
					AddToWorklist(sub.mNode);
					CombineTo(remNode, sub);
				}
			}
			return v;
		}
		// sdiv, srem -> sdivrem
		// If the divisor is constant, then return DIVREM only if isIntDivCheap() is
		// true.  Otherwise, we break the simplification logic in visitREM().
		let attr = mDAG.mMF.mSource.mAttributes;
		if ((n1c == null) || mTLI.IsIntDivCheap(n.GetType(0), attr))
		{
			let divRem = UseDivRem(n);
			if (divRem.IsValid)
				return divRem;
		}
		// Simplify the operands using demanded-bits information.
		// We don't have demanded bits support for UDIV so this just enables constant
		// folding based on known bits.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}

	SDValue VisitUDIVLike(SDValue n0, SDValue n1, SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		// fold (udiv x, (1 << c)) -> x >>u c
		if (IsConstantOrConstantVector(n1, true, true))
		{
			let logBase2 = BuildLogBase2(n1, loc);
			if (logBase2.IsValid)
			{
				AddToWorklist(logBase2.mNode);
				let shiftVT = GetShiftAmountTy(n0.Type);
				let trunc = mDAG.GetZExtOrTrunc(logBase2, loc, shiftVT);
				AddToWorklist(trunc.mNode);
				return mDAG.GetNode(ISD.SRL, loc, type, n0, trunc);
			}
		}
		// fold (udiv x, (shl c, y)) -> x >>u (log2(c)+y) iff c is power of 2
		if (n1.Opcode == ISD.SHL)
		{
			let n10 = n1[0];
			if (IsConstantOrConstantVector(n10, true, true))
			{
				let logBase2 = BuildLogBase2(n10, loc);
				if (logBase2.IsValid)
				{
					AddToWorklist(logBase2.mNode);
					let addvt = n1[1].Type;
					let trunc = mDAG.GetZExtOrTrunc(logBase2, loc, addvt);
					AddToWorklist(trunc.mNode);
					let add = mDAG.GetNode(ISD.ADD, loc, addvt, n1[1], trunc);
					AddToWorklist(add.mNode);
					return mDAG.GetNode(ISD.SRL, loc, type, n0, add);
				}
			}
		}
		// fold (udiv x, c) -> alternate
		let attr = mDAG.mMF.mSource.mAttributes;
		if (IsConstantOrConstantVector(n1, false, true) && !mTLI.IsIntDivCheap(n.GetType(0), attr))
		{
			let op = BuildUDIV(n);
			if (op.IsValid)
				return op;
		}
		return default;
	}

	SDValue BuildOptimizedSREM(SDValue n0, SDValue n1, SDNode n)
	{
		if (!n.mFlags.Has(.Exact) && IsDivisorPowerOfTwo(n1) && !mDAG.DoesNodeExist(ISD.SDIV, n.mTypes, SDValue[?](n0, n1)))
		{
			// Target-specific implementation of srem x, pow2.
			let res = BuildSREMPow2(n);
			if (res.IsValid)
				return res;
		}
		return default;
	}

	/// handles ISD::SREM and ISD::UREM
	SDValue VisitREM(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		let ccvt = GetSetCCResultType(type);
		let isSigned = opcode == ISD.SREM;
		SDLoc loc = n;
		// fold (rem c1, c2) -> c1%c2
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold (urem X, -1) -> select(FX == -1, 0, FX)
		// Freeze the numerator to avoid a miscompile with an undefined value.
		if (!isSigned && SDPattern.IsAllOnesOrAllOnesSplat(n1, false) && (ccvt.IsVector == type.IsVector))
		{
			let f0 = mDAG.GetFreeze(n0);
			let equalsNeg1 = mDAG.GetSetCC(loc, ccvt, f0, n1, CondCode.SETEQ);
			return mDAG.GetSelect(loc, type, equalsNeg1, mDAG.GetConstant(0, loc, type), f0);
		}
		let v = SimplifyDivRem(n, mDAG);
		if (v.IsValid)
			return v;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		if (isSigned)
		{
			// If we know the sign bits of both operands are zero, strength reduce to a
			// urem instead.  Handles (X & 0x0FFFFFFF) %s 16 -> X&15
			if (mDAG.SignBitIsZero(n1) && mDAG.SignBitIsZero(n0))
				return mDAG.GetNode(ISD.UREM, loc, type, n0, n1);
		}
		else
		{
			if (mDAG.IsKnownToBeAPowerOfTwo(n1))
			{
				// fold (urem x, pow2) -> (and x, pow2-1)
				let negOne = mDAG.GetAllOnesConstant(loc, type);
				let add = mDAG.GetNode(ISD.ADD, loc, type, n1, negOne);
				AddToWorklist(add.mNode);
				return mDAG.GetNode(ISD.AND, loc, type, n0, add);
			}
			// fold (urem x, (shl pow2, y)) -> (and x, (add (shl pow2, y), -1))
			// fold (urem x, (lshr pow2, y)) -> (and x, (add (lshr pow2, y), -1))
			// TODO: We should sink the following into isKnownToBePowerOfTwo
			// using a OrZero parameter analogous to our handling in ValueTracking.
			if (((n1.Opcode == ISD.SHL) || (n1.Opcode == ISD.SRL)) && mDAG.IsKnownToBeAPowerOfTwo(n1[0]))
			{
				let negOne = mDAG.GetAllOnesConstant(loc, type);
				let add = mDAG.GetNode(ISD.ADD, loc, type, n1, negOne);
				AddToWorklist(add.mNode);
				return mDAG.GetNode(ISD.AND, loc, type, n0, add);
			}
		}
		let attr = mDAG.mMF.mSource.mAttributes;
		// If X/C can be simplified by the division-by-constant logic, lower
		// X%C to the equivalent of X-X/C*C.
		// Reuse the SDIVLike/UDIVLike combines - to avoid mangling nodes, the
		// speculative DIV must not cause a DIVREM conversion.  We guard against this
		// by skipping the simplification if isIntDivCheap().  When div is not cheap,
		// combine will not return a DIVREM.  Regardless, checking cheapness here
		// makes sense since the simplification results in fatter code.
		if (mDAG.IsKnownNeverZero(n1) && !mTLI.IsIntDivCheap(type, attr))
		{
			if (isSigned)
			{
				// check if we can build faster implementation for srem
				let optimizedRem = BuildOptimizedSREM(n0, n1, n);
				if (optimizedRem.IsValid)
					return optimizedRem;
			}
			let optimizedDiv = isSigned ? VisitSDIVLike(n0, n1, n) : VisitUDIVLike(n0, n1, n);
			if ((optimizedDiv.mNode != null) && (optimizedDiv.mNode != n))
			{
				// If the equivalent Div node also exists, update its users.
				int32 divOpcode = isSigned ? ISD.SDIV : ISD.UDIV;
				let divNode = mDAG.GetNodeIfExists(divOpcode, n.mTypes, SDValue[?](n0, n1));
				if (divNode != null)
					CombineTo(divNode, optimizedDiv);
				let mul = mDAG.GetNode(ISD.MUL, loc, type, optimizedDiv, n1);
				let sub = mDAG.GetNode(ISD.SUB, loc, type, n0, mul);
				AddToWorklist(optimizedDiv.mNode);
				AddToWorklist(mul.mNode);
				return sub;
			}
		}
		// sdiv, srem -> sdivrem
		let divRem = UseDivRem(n);
		if (divRem.IsValid)
			return divRem.GetValue(1);
		// fold urem(urem(A, BCst), Op1Cst) -> urem(A, Op1Cst)
		// iff urem(BCst, Op1Cst) == 0
		SDValue a = default;
		APInt op1Cst = default;
		APInt bCst = default;
		if (SDMatch(n, m_URem(m_URem(m_Value(ref a), m_ConstInt(ref bCst)), m_ConstInt(ref op1Cst))) && bCst.URem(op1Cst).IsZero)
			return mDAG.GetNode(ISD.UREM, loc, type, a, mDAG.GetConstant(op1Cst, loc, type));
		// fold srem(srem(A, BCst), Op1Cst) -> srem(A, Op1Cst)
		// iff srem(BCst, Op1Cst) == 0 && Op1Cst != 1
		if (SDMatch(n, m_SRem(m_SRem(m_Value(ref a), m_ConstInt(ref bCst)), m_ConstInt(ref op1Cst))) && bCst.SRem(op1Cst).IsZero && !op1Cst.IsAllOnes)
			return mDAG.GetNode(ISD.SREM, loc, type, a, mDAG.GetConstant(op1Cst, loc, type));
		return default;
	}
}
