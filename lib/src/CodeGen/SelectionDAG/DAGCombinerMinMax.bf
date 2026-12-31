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
	SDValue VisitMULHS(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (mulhs c1, c2)
		let c = mDAG.FoldConstantArithmetic(ISD.MULHS, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.MULHS, loc, n.mTypes, n1, n0);
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (mulhs x, 0) -> 0
			// do not return N1, because undef node may exist.
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return mDAG.GetConstant(0, loc, type);
		}
		// fold (mulhs x, 0) -> 0
		if (SDPattern.IsNullConstant(n1))
			return n1;
		// fold (mulhs x, 1) -> (sra x, size(x)-1)
		if (SDPattern.IsOneConstant(n1))
			return mDAG.GetNode(ISD.SRA, loc, type, n0, mDAG.GetShiftAmountConstant((uint64)(n0.ScalarBits - 1), type, loc));
		// fold (mulhs x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// If the type twice as wide is legal, transform the mulhs to a wider multiply
		// plus a shift.
		if (!mTLI.IsOperationLegalOrCustom(ISD.MULHS, type) && type.IsSimple && !type.IsVector)
		{
			let simple = type.Simple;
			int simpleSize = simple.Bits;
			let newVT = EVT.Integer(simpleSize * 2);
			if (mTLI.IsOperationLegal(ISD.MUL, newVT))
			{
				n0 = mDAG.GetNode(ISD.SIGN_EXTEND, loc, newVT, n0);
				n1 = mDAG.GetNode(ISD.SIGN_EXTEND, loc, newVT, n1);
				n1 = mDAG.GetNode(ISD.MUL, loc, newVT, n0, n1);
				n1 = mDAG.GetNode(ISD.SRL, loc, newVT, n1, mDAG.GetShiftAmountConstant((uint64)simpleSize, newVT, loc));
				return mDAG.GetNode(ISD.TRUNCATE, loc, type, n1);
			}
		}
		return default;
	}

	SDValue VisitMULHU(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (mulhu c1, c2)
		let c = mDAG.FoldConstantArithmetic(ISD.MULHU, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.MULHU, loc, n.mTypes, n1, n0);
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (mulhu x, 0) -> 0
			// do not return N1, because undef node may exist.
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return mDAG.GetConstant(0, loc, type);
		}
		// fold (mulhu x, 0) -> 0
		if (SDPattern.IsNullConstant(n1))
			return n1;
		// fold (mulhu x, 1) -> 0
		if (SDPattern.IsOneConstant(n1))
			return mDAG.GetConstant(0, loc, type);
		// fold (mulhu x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (mulhu x, (1 << c)) -> x >> (bitwidth - c)
		if (IsConstantOrConstantVector(n1, true, true) && HasOperation(ISD.SRL, type))
		{
			let logBase2 = BuildLogBase2(n1, loc);
			if (logBase2.IsValid)
			{
				int numEltBits = type.ScalarBits;
				let srlAmt = mDAG.GetNode(ISD.SUB, loc, type, mDAG.GetConstant((uint64)numEltBits, loc, type), logBase2);
				let shiftVT = GetShiftAmountTy(n0.Type);
				let trunc = mDAG.GetZExtOrTrunc(srlAmt, loc, shiftVT);
				return mDAG.GetNode(ISD.SRL, loc, type, n0, trunc);
			}
		}
		// If the type twice as wide is legal, transform the mulhu to a wider multiply
		// plus a shift.
		if (!mTLI.IsOperationLegalOrCustom(ISD.MULHU, type) && type.IsSimple && !type.IsVector)
		{
			let simple = type.Simple;
			int simpleSize = simple.Bits;
			let newVT = EVT.Integer(simpleSize * 2);
			if (mTLI.IsOperationLegal(ISD.MUL, newVT))
			{
				n0 = mDAG.GetNode(ISD.ZERO_EXTEND, loc, newVT, n0);
				n1 = mDAG.GetNode(ISD.ZERO_EXTEND, loc, newVT, n1);
				n1 = mDAG.GetNode(ISD.MUL, loc, newVT, n0, n1);
				n1 = mDAG.GetNode(ISD.SRL, loc, newVT, n1, mDAG.GetShiftAmountConstant((uint64)simpleSize, newVT, loc));
				return mDAG.GetNode(ISD.TRUNCATE, loc, type, n1);
			}
		}
		// Simplify the operands using demanded-bits information.
		// We don't have demanded bits support for MULHU so this just enables constant
		// folding based on known bits.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}

	SDValue VisitAVG(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		let isSigned = (opcode == ISD.AVGCEILS) || (opcode == ISD.AVGFLOORS);
		// fold (avg c1, c2)
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(opcode, loc, n.mTypes, n1, n0);
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// fold (avg x, undef) -> x
		if (n0.IsUndef)
			return n1;
		if (n1.IsUndef)
			return n0;
		// fold (avg x, x) --> x
		if ((n0 == n1) && (mLevel >= CombineLevel.AfterLegalizeTypes))
			return n0;
		// fold (avgfloor x, 0) -> x >> 1
		SDValue x = default;
		SDValue y = default;
		if (SDMatch(n, m_c_BinOp(ISD.AVGFLOORS, m_Value(ref x), m_Zero())))
			return mDAG.GetNode(ISD.SRA, loc, type, x, mDAG.GetShiftAmountConstant(1, type, loc));
		if (SDMatch(n, m_c_BinOp(ISD.AVGFLOORU, m_Value(ref x), m_Zero())))
			return mDAG.GetNode(ISD.SRL, loc, type, x, mDAG.GetShiftAmountConstant(1, type, loc));
		// fold avgu(zext(x), zext(y)) -> zext(avgu(x, y))
		// fold avgs(sext(x), sext(y)) -> sext(avgs(x, y))
		if (!isSigned && SDMatch(n, m_BinOp(opcode, m_ZExt(m_Value(ref x)), m_ZExt(m_Value(ref y)))) && (x.Type == y.Type) && HasOperation(opcode, x.Type))
		{
			let avgU = mDAG.GetNode(opcode, loc, x.Type, x, y);
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, avgU);
		}
		if (isSigned && SDMatch(n, m_BinOp(opcode, m_SExt(m_Value(ref x)), m_SExt(m_Value(ref y)))) && (x.Type == y.Type) && HasOperation(opcode, x.Type))
		{
			let avgS = mDAG.GetNode(opcode, loc, x.Type, x, y);
			return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, avgS);
		}
		// Fold avgflooru(x,y) -> avgceilu(x,y-1) iff y != 0
		// Fold avgflooru(x,y) -> avgceilu(x-1,y) iff x != 0
		// Check if avgflooru isn't legal/custom but avgceilu is.
		if ((opcode == ISD.AVGFLOORU) && !HasOperation(ISD.AVGFLOORU, type) && (!mLegalOperations || HasOperation(ISD.AVGCEILU, type)))
		{
			if (mDAG.IsKnownNeverZero(n1))
				return mDAG.GetNode(ISD.AVGCEILU, loc, type, n0, mDAG.GetNode(ISD.ADD, loc, type, n1, mDAG.GetAllOnesConstant(loc, type)));
			if (mDAG.IsKnownNeverZero(n0))
				return mDAG.GetNode(ISD.AVGCEILU, loc, type, n1, mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetAllOnesConstant(loc, type)));
		}
		// Fold avgfloor((add nw x,y), 1) -> avgceil(x,y)
		// Fold avgfloor((add nw x,1), y) -> avgceil(x,y)
		if (((opcode == ISD.AVGFLOORU) && HasOperation(ISD.AVGCEILU, type)) || ((opcode == ISD.AVGFLOORS) && HasOperation(ISD.AVGCEILS, type)))
		{
			SDValue add = default;
			if (SDMatch(n, m_c_BinOp(opcode, m_AllOf(m_Value(ref add), m_Add(m_Value(ref x), m_Value(ref y))), m_One())) ||
				SDMatch(n, m_c_BinOp(opcode, m_AllOf(m_Value(ref add), m_Add(m_Value(ref x), m_One())), m_Value(ref y))))
			{
				if (isSigned && add.mNode.mFlags.Has(.NoSignedWrap))
					return mDAG.GetNode(ISD.AVGCEILS, loc, type, x, y);
				if (!isSigned && add.mNode.mFlags.Has(.NoUnsignedWrap))
					return mDAG.GetNode(ISD.AVGCEILU, loc, type, x, y);
			}
		}
		// Fold avgfloors(x,y) -> avgflooru(x,y) if both x and y are non-negative
		if ((opcode == ISD.AVGFLOORS) && HasOperation(ISD.AVGFLOORU, type))
		{
			if (mDAG.SignBitIsZero(n0) && mDAG.SignBitIsZero(n1))
				return mDAG.GetNode(ISD.AVGFLOORU, loc, type, n0, n1);
		}
		return default;
	}

	SDValue VisitABD(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (abd c1, c2)
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(opcode, loc, n.mTypes, n1, n0);
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// fold (abd x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (abd x, x) -> 0
		if (n0 == n1)
			return mDAG.GetConstant(0, loc, type);
		SDValue x = default;
		SDValue y = default;
		// fold (abds x, 0) -> abs x
		if (SDMatch(n, m_c_BinOp(ISD.ABDS, m_Value(ref x), m_Zero())) && (!mLegalOperations || HasOperation(ISD.ABS, type)))
			return mDAG.GetNode(ISD.ABS, loc, type, x);
		// fold (abdu x, 0) -> x
		if (SDMatch(n, m_c_BinOp(ISD.ABDU, m_Value(ref x), m_Zero())))
			return x;
		// fold (abds x, y) -> (abdu x, y) iff both args are known positive
		if ((opcode == ISD.ABDS) && HasOperation(ISD.ABDU, type) && mDAG.SignBitIsZero(n0) && mDAG.SignBitIsZero(n1))
			return mDAG.GetNode(ISD.ABDU, loc, type, n1, n0);
		// fold (abd? (?ext x), (?ext y)) -> (zext (abd? x, y))
		if (SDMatch(n, m_BinOp(ISD.ABDU, m_ZExt(m_Value(ref x)), m_ZExt(m_Value(ref y)))) ||
			SDMatch(n, m_BinOp(ISD.ABDS, m_SExt(m_Value(ref x)), m_SExt(m_Value(ref y)))))
		{
			let smallVT = (x.ScalarBits > y.ScalarBits) ? x.Type : y.Type;
			if (!mLegalOperations || HasOperation(opcode, smallVT))
			{
				let extedX = mDAG.GetExtOrTrunc(x, x, smallVT, n0.mNode.mOpcode);
				let extedY = mDAG.GetExtOrTrunc(y, y, smallVT, n0.mNode.mOpcode);
				let smallABD = mDAG.GetNode(opcode, loc, smallVT, SDValue[?](extedX, extedY));
				let zExted = mDAG.GetZExtOrTrunc(smallABD, loc, type);
				return zExted;
			}
		}
		return default;
	}

	/// Perform optimizations common to nodes that compute two values. LoOp and HiOp
	/// give the opcodes for the two computations that are being performed. Return
	/// true if a simplification was made.
	SDValue SimplifyNodeWithTwoResults(SDNode n, int32 loOp, int32 hiOp)
	{
		// If the high half is not needed, just compute the low half.
		let hiExists = n.HasAnyUseOfValue(1);
		if (!hiExists && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(loOp, n.GetType(0))))
		{
			let res = mDAG.GetNode(loOp, n, n.GetType(0), n.Operands);
			return CombineTo(n, res, res);
		}
		// If the low half is not needed, just compute the high half.
		let loExists = n.HasAnyUseOfValue(0);
		if (!loExists && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(hiOp, n.GetType(1))))
		{
			let res = mDAG.GetNode(hiOp, n, n.GetType(1), n.Operands);
			return CombineTo(n, res, res);
		}
		// If both halves are used, return as it is.
		if (loExists && hiExists)
			return default;
		// If the two computed results can be simplified separately, separate them.
		if (loExists)
		{
			let lo = mDAG.GetNode(loOp, n, n.GetType(0), n.Operands);
			AddToWorklist(lo.mNode);
			let loOpt = Combine(lo.mNode);
			if ((loOpt.mNode != null) && (loOpt.mNode != lo.mNode) && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(loOpt.Opcode, loOpt.Type)))
				return CombineTo(n, loOpt, loOpt);
		}
		if (hiExists)
		{
			let hi = mDAG.GetNode(hiOp, n, n.GetType(1), n.Operands);
			AddToWorklist(hi.mNode);
			let hiOpt = Combine(hi.mNode);
			if ((hiOpt.mNode != null) && (hiOpt != hi) && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(hiOpt.Opcode, hiOpt.Type)))
				return CombineTo(n, hiOpt, hiOpt);
		}
		return default;
	}

	SDValue VisitSMULLOHI(SDNode n)
	{
		let res = SimplifyNodeWithTwoResults(n, ISD.MUL, ISD.MULHS);
		if (res.IsValid)
			return res;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Constant fold.
		if ((n0.mNode is ConstantSDNode) && (n1.mNode is ConstantSDNode))
			return mDAG.GetNode(ISD.SMUL_LOHI, loc, n.mTypes, n0, n1);
		// canonicalize constant to RHS (vector doesn't have to splat)
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.SMUL_LOHI, loc, n.mTypes, n1, n0);
		// If the type is twice as wide is legal, transform the mulhu to a wider
		// multiply plus a shift.
		if (type.IsSimple && !type.IsVector)
		{
			let simple = type.Simple;
			int simpleSize = simple.Bits;
			let newVT = EVT.Integer(simpleSize * 2);
			if (mTLI.IsOperationLegal(ISD.MUL, newVT))
			{
				var lo = mDAG.GetNode(ISD.SIGN_EXTEND, loc, newVT, n0);
				var hi = mDAG.GetNode(ISD.SIGN_EXTEND, loc, newVT, n1);
				lo = mDAG.GetNode(ISD.MUL, loc, newVT, lo, hi);
				// Compute the high part as N1.
				hi = mDAG.GetNode(ISD.SRL, loc, newVT, lo, mDAG.GetShiftAmountConstant((uint64)simpleSize, newVT, loc));
				hi = mDAG.GetNode(ISD.TRUNCATE, loc, type, hi);
				// Compute the low part as N0.
				lo = mDAG.GetNode(ISD.TRUNCATE, loc, type, lo);
				return CombineTo(n, lo, hi);
			}
		}
		return default;
	}

	SDValue VisitUMULLOHI(SDNode n)
	{
		let res = SimplifyNodeWithTwoResults(n, ISD.MUL, ISD.MULHU);
		if (res.IsValid)
			return res;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Constant fold.
		if ((n0.mNode is ConstantSDNode) && (n1.mNode is ConstantSDNode))
			return mDAG.GetNode(ISD.UMUL_LOHI, loc, n.mTypes, n0, n1);
		// canonicalize constant to RHS (vector doesn't have to splat)
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.UMUL_LOHI, loc, n.mTypes, n1, n0);
		// (umul_lohi N0, 0) -> (0, 0)
		if (SDPattern.IsNullConstant(n1))
		{
			let zero = mDAG.GetConstant(0, loc, type);
			return CombineTo(n, zero, zero);
		}
		// (umul_lohi N0, 1) -> (N0, 0)
		if (SDPattern.IsOneConstant(n1))
		{
			let zero = mDAG.GetConstant(0, loc, type);
			return CombineTo(n, n0, zero);
		}
		// If the type is twice as wide is legal, transform the mulhu to a wider
		// multiply plus a shift.
		if (type.IsSimple && !type.IsVector)
		{
			let simple = type.Simple;
			int simpleSize = simple.Bits;
			let newVT = EVT.Integer(simpleSize * 2);
			if (mTLI.IsOperationLegal(ISD.MUL, newVT))
			{
				var lo = mDAG.GetNode(ISD.ZERO_EXTEND, loc, newVT, n0);
				var hi = mDAG.GetNode(ISD.ZERO_EXTEND, loc, newVT, n1);
				lo = mDAG.GetNode(ISD.MUL, loc, newVT, lo, hi);
				// Compute the high part as N1.
				hi = mDAG.GetNode(ISD.SRL, loc, newVT, lo, mDAG.GetShiftAmountConstant((uint64)simpleSize, newVT, loc));
				hi = mDAG.GetNode(ISD.TRUNCATE, loc, type, hi);
				// Compute the low part as N0.
				lo = mDAG.GetNode(ISD.TRUNCATE, loc, type, lo);
				return CombineTo(n, lo, hi);
			}
		}
		return default;
	}

	SDValue VisitMULO(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		let isSigned = ISD.SMULO == n.mOpcode;
		let carryVT = n.GetType(1);
		SDLoc loc = n;
		let n0c = SDPattern.IsConstOrConstSplat(n0);
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		// fold operation with constant operands.
		// TODO: Move this to FoldConstantArithmetic when it supports nodes with
		// multiple results.
		if ((n0c != null) && (n1c != null))
		{
			bool overflow = false;
			let result = isSigned ? n0c.APIntValue.SMulOv(n1c.APIntValue, out overflow) : n0c.APIntValue.UMulOv(n1c.APIntValue, out overflow);
			return CombineTo(n, mDAG.GetConstant(result, loc, type), mDAG.GetBoolConstant(overflow, loc, carryVT, carryVT));
		}
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(n.mOpcode, loc, n.mTypes, n1, n0);
		// fold (mulo x, 0) -> 0 + no carry out
		if (SDPattern.IsNullOrNullSplat(n1))
			return CombineTo(n, mDAG.GetConstant(0, loc, type), mDAG.GetConstant(0, loc, carryVT));
		// (mulo x, 2) -> (addo x, x)
		// FIXME: This needs a freeze.
		if ((n1c != null) && (n1c.APIntValue == 2) && (!isSigned || (type.ScalarBits > 2)))
			return mDAG.GetNode(isSigned ? ISD.SADDO : ISD.UADDO, loc, n.mTypes, n0, n0);
		// A 1 bit SMULO overflows if both inputs are 1.
		if (isSigned && (type.ScalarBits == 1))
		{
			let and = mDAG.GetNode(ISD.AND, loc, type, n0, n1);
			let cmp = mDAG.GetSetCC(loc, carryVT, and, mDAG.GetConstant(0, loc, type), CondCode.SETNE);
			return CombineTo(n, and, cmp);
		}
		// If it cannot overflow, transform into a mul.
		if (mDAG.WillNotOverflowMul(isSigned, n0, n1))
			return CombineTo(n, mDAG.GetNode(ISD.MUL, loc, type, n0, n1), mDAG.GetConstant(0, loc, carryVT));
		return default;
	}

	/// Function to calculate whether the Min/Max pair of SDNodes (potentially
	/// swapped around) make a signed saturate pattern, clamping to between a signed
	/// saturate of -2^(BW-1) and 2^(BW-1)-1, or an unsigned saturate of 0 and 2^BW.
	/// Returns the node being clamped and the bitwidth of the clamp in BW. Should
	/// work with both SMIN/SMAX nodes and setcc/select combo. The operands are the
	/// same as SimplifySelectCC. N0<N1 ? N2 : N3.
	SDValue IsSaturatingMinMax(SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc, ref int bw, ref bool unsigned, SelectionDAG dag)
	{
		int IsSignedMinMax(SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc)
		{
			// The compare and select operand should be the same or the select operands
			// should be truncated versions of the comparison.
			if ((n0 != n2) && ((n2.Opcode != ISD.TRUNCATE) || (n0 != n2[0])))
				return 0;
			// The constants need to be the same or a truncated version of each other.
			let n1c = SDPattern.IsConstOrConstSplat(SDPattern.PeekThroughTruncates(n1));
			let n3c = SDPattern.IsConstOrConstSplat(SDPattern.PeekThroughTruncates(n3));
			if ((n1c == null) || (n3c == null))
				return 0;
			let c1 = n1c.APIntValue.Trunc(n1.ScalarBits);
			let c2 = n3c.APIntValue.Trunc(n3.ScalarBits);
			if ((c1.Width < c2.Width) || (c1 != c2.SExt(c1.Width)))
				return 0;
			return (cc == CondCode.SETLT) ? ISD.SMIN : ((cc == CondCode.SETGT) ? ISD.SMAX : 0);
		}
		// Check the initial value is a SMIN/SMAX equivalent.
		int32 opcode0 = (int32)IsSignedMinMax(n0, n1, n2, n3, cc);
		if (opcode0 == 0)
			return default;
		// We could only need one range check, if the fptosi could never produce
		// the upper value.
		if ((n0.Opcode == ISD.FP_TO_SINT) && (opcode0 == ISD.SMAX))
		{
			if (SDPattern.IsNullOrNullSplat(n3))
			{
				let intVT = n0.Type.Scalar;
				let fpvt = n0[0].Type.Scalar;
				if (fpvt.IsSimple)
				{
					// The largest finite value is below 2^(MaxExponent + 1); one more bit is for the sign.
					let minBitWidth = fpvt.FloatKind.MaxExponent + 2;
					if (intVT.Bits >= minBitWidth)
					{
						unsigned = true;
						bw = MathExtras.PowerOf2Ceil(minBitWidth);
						return n0;
					}
				}
			}
		}
		SDValue n00 = default;
		SDValue n01 = default;
		SDValue n02 = default;
		SDValue n03 = default;
		CondCode n0cc = default;
		switch (n0.Opcode)
		{
		case ISD.SMIN, ISD.SMAX:
			n00 = n02 = n0[0];
			n01 = n03 = n0[1];
			n0cc = (n0.Opcode == ISD.SMIN) ? CondCode.SETLT : CondCode.SETGT;
		case ISD.SELECT_CC:
			n00 = n0[0];
			n01 = n0[1];
			n02 = n0[2];
			n03 = n0[3];
			n0cc = ((CondCodeSDNode)n0[4].mNode).mCondition;
		case ISD.SELECT, ISD.VSELECT:
			if (n0[0].Opcode != ISD.SETCC)
				return default;
			n00 = n0[0][0];
			n01 = n0[0][1];
			n02 = n0[1];
			n03 = n0[2];
			n0cc = ((CondCodeSDNode)n0[0][2].mNode).mCondition;
		default:
			return default;
		}
		int32 opcode1 = (int32)IsSignedMinMax(n00, n01, n02, n03, n0cc);
		if ((opcode1 == 0) || (opcode0 == opcode1))
			return default;
		let minCOp = SDPattern.IsConstOrConstSplat((opcode0 == ISD.SMIN) ? n1 : n01);
		let maxCOp = SDPattern.IsConstOrConstSplat((opcode0 == ISD.SMIN) ? n01 : n1);
		if ((minCOp == null) || (maxCOp == null) || (minCOp.GetType(0) != maxCOp.GetType(0)))
			return default;
		let minC = minCOp.APIntValue;
		let maxC = maxCOp.APIntValue;
		let minCPlus1 = minC + 1;
		if ((-maxC == minCPlus1) && minCPlus1.IsPowerOf2)
		{
			bw = minCPlus1.ExactLogBase2 + 1;
			unsigned = false;
			return n02;
		}
		if ((maxC == 0) && (minC != 0) && minCPlus1.IsPowerOf2)
		{
			bw = minCPlus1.ExactLogBase2;
			unsigned = true;
			return n02;
		}
		return default;
	}

	SDValue PerformMinMaxFpToSatCombine(SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc, SelectionDAG dag)
	{
		int bw = 0;
		bool unsigned = false;
		let fp = IsSaturatingMinMax(n0, n1, n2, n3, cc, ref bw, ref unsigned, dag);
		if (!fp.IsValid || (fp.Opcode != ISD.FP_TO_SINT))
			return default;
		let fpvt = fp[0].Type;
		let newVT = fpvt.ChangeElementType(EVT.Integer(bw));
		int32 newOpc = unsigned ? ISD.FP_TO_UINT_SAT : ISD.FP_TO_SINT_SAT;
		if (!dag.mTLI.ShouldConvertFpToSat(newOpc, fpvt, newVT))
			return default;
		SDLoc loc = fp;
		let sat = dag.GetNode(newOpc, loc, newVT, fp[0], dag.GetValueType(newVT.Scalar));
		return dag.GetExtOrTrunc(!unsigned, sat, loc, n2.mNode.GetType(0));
	}

	SDValue PerformUMinFpToSatCombine(SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc, SelectionDAG dag)
	{
		// We are looking for UMIN(FPTOUI(X), (2^n)-1), which may have come via a
		// select/vselect/select_cc. The two operands pairs for the select (N2/N3) may
		// be truncated versions of the setcc (N0/N1).
		if (((n0 != n2) && ((n2.Opcode != ISD.TRUNCATE) || (n0 != n2[0]))) || (n0.Opcode != ISD.FP_TO_UINT) || (cc != CondCode.SETULT))
			return default;
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		let n3c = SDPattern.IsConstOrConstSplat(n3);
		if ((n1c == null) || (n3c == null))
			return default;
		let c1 = n1c.APIntValue;
		let c3 = n3c.APIntValue;
		if (!((c1 + 1).IsPowerOf2) || (c1.Width < c3.Width) || (c1 != c3.ZExt(c1.Width)))
			return default;
		int bw = (c1 + 1).ExactLogBase2;
		let fpvt = n0[0].Type;
		let newVT = fpvt.ChangeElementType(EVT.Integer(bw));
		if (!dag.mTLI.ShouldConvertFpToSat(ISD.FP_TO_UINT_SAT, fpvt, newVT))
			return default;
		let sat = dag.GetNode(ISD.FP_TO_UINT_SAT, n0, newVT, n0[0], dag.GetValueType(newVT.Scalar));
		return dag.GetZExtOrTrunc(sat, n0, n3.Type);
	}

	SDValue VisitIMINMAX(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		// fold operation with constant operands.
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// If the operands are the same, this is a no-op.
		if (n0 == n1)
			return n0;
		// Fold operation with vscale operands.
		if ((n0.Opcode == ISD.VSCALE) && (n1.Opcode == ISD.VSCALE))
		{
			let c0 = n0.mNode.GetConstantOperand(0);
			let c1 = n1.mNode.GetConstantOperand(0);
			if (opcode == ISD.UMAX)
				return (c0 > c1) ? n0 : n1;
			else if (opcode == ISD.UMIN)
				return (c0 > c1) ? n1 : n0;
		}
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(opcode, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// reassociate minmax
		let rminmax = ReassociateOps(opcode, loc, n0, n1, n.mFlags);
		if (rminmax.IsValid)
			return rminmax;
		// Is sign bits are zero, flip between UMIN/UMAX and SMIN/SMAX.
		// Only do this if:
		// 1. The current op isn't legal and the flipped is.
		// 2. The saturation pattern is broken by canonicalization in InstCombine.
		let isOpIllegal = !mTLI.IsOperationLegal(opcode, type);
		let isSatBroken = (opcode == ISD.UMIN) && (n0.Opcode == ISD.SMAX);
		if ((isSatBroken || isOpIllegal) && (n0.IsUndef || mDAG.SignBitIsZero(n0)) && (n1.IsUndef || mDAG.SignBitIsZero(n1)))
		{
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
			if ((isSatBroken && isOpIllegal) || mTLI.IsOperationLegal(altOpcode, type))
				return mDAG.GetNode(altOpcode, loc, type, n0, n1);
		}
		if ((opcode == ISD.SMIN) || (opcode == ISD.SMAX))
		{
			let s = PerformMinMaxFpToSatCombine(n0, n1, n0, n1, (opcode == ISD.SMIN) ? CondCode.SETLT : CondCode.SETGT, mDAG);
			if (s.IsValid)
				return s;
		}
		if (opcode == ISD.UMIN)
		{
			let s = PerformUMinFpToSatCombine(n0, n1, n0, n1, CondCode.SETULT, mDAG);
			if (s.IsValid)
				return s;
		}
		// Fold min/max(vecreduce(x), vecreduce(y)) -> vecreduce(min/max(x, y))
		int32 ReductionOpcode(int32 opcode)
		{
			switch (opcode)
			{
			case ISD.SMIN:
				return ISD.VECREDUCE_SMIN;
			case ISD.SMAX:
				return ISD.VECREDUCE_SMAX;
			case ISD.UMIN:
				return ISD.VECREDUCE_UMIN;
			case ISD.UMAX:
				return ISD.VECREDUCE_UMAX;
			default:
				Runtime.FatalError("Unexpected opcode");
			}
		}
		let sd = ReassociateReduction(ReductionOpcode(opcode), opcode, n, type, n0, n1);
		if (sd.IsValid)
			return sd;
		// Simplify the operands using demanded-bits information.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}
}
