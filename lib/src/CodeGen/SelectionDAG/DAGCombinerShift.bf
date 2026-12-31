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
	/// If we have a shift-by-constant of a bitwise logic op that itself has a
	/// shift-by-constant operand with identical opcode, we may be able to convert
	/// that into 2 independent shifts followed by the logic op. This is a
	/// throughput improvement.
	SDValue CombineShiftOfShiftedLogic(SDNode shift, SelectionDAG dag)
	{
		// Match a one-use bitwise logic op.
		let logicOp = shift[0];
		if (!logicOp.HasOneUse)
			return default;
		int32 logicOpcode = logicOp.Opcode;
		if ((logicOpcode != ISD.AND) && (logicOpcode != ISD.OR) && (logicOpcode != ISD.XOR))
			return default;
		// Find a matching one-use shift by constant.
		int32 shiftOpcode = shift.mOpcode;
		let c1 = shift[1];
		let c1Node = SDPattern.IsConstOrConstSplat(c1);
		let c1Val = c1Node.APIntValue;
		bool MatchFirstShift(SDValue v, ref SDValue shiftOp, ref APInt shiftAmtVal)
		{
			if ((v.Opcode != shiftOpcode) || !v.HasOneUse)
				return false;
			let shiftCNode = SDPattern.IsConstOrConstSplat(v[1]);
			if (shiftCNode == null)
				return false;
			// Capture the shifted operand and shift amount value.
			shiftOp = v[0];
			shiftAmtVal = shiftCNode.APIntValue;
			// Shift amount types do not have to match their operand type, so check that
			// the constants are the same width.
			if (shiftAmtVal.Width != c1Val.Width)
				return false;
			// The fold is not valid if the sum of the shift values doesn't fit in the
			// given shift amount type.
			var overflow = false;
			let newShiftAmt = c1Val.UAddOv(shiftAmtVal, out overflow);
			if (overflow)
				return false;
			// The fold is not valid if the sum of the shift values exceeds bitwidth.
			if (newShiftAmt.UGe((uint64)v.ScalarBits))
				return false;
			return true;
		}
		// Logic ops are commutative, so check each operand for a match.
		SDValue x = default;
		SDValue y = default;
		APInt c0Val = default;
		if (MatchFirstShift(logicOp[0], ref x, ref c0Val))
			y = logicOp[1];
		else if (MatchFirstShift(logicOp[1], ref x, ref c0Val))
			y = logicOp[0];
		else
			return default;
		// shift (logic (shift X, C0), Y), C1 -> logic (shift X, C0+C1), (shift Y, C1)
		SDLoc loc = shift;
		let type = shift.GetType(0);
		let shiftAmtVT = shift[1].Type;
		let shiftSumC = dag.GetConstant(c0Val + c1Val, loc, shiftAmtVT);
		let newShift1 = dag.GetNode(shiftOpcode, loc, type, x, shiftSumC);
		let newShift2 = dag.GetNode(shiftOpcode, loc, type, y, c1);
		return dag.GetNode(logicOpcode, loc, type, newShift1, newShift2, logicOp.mNode.mFlags);
	}

	/// Handle transforms common to the three shifts, when the shift amount is a
	/// constant.
	/// We are looking for: (shift being one of shl/sra/srl)
	///   shift (binop X, C0), C1
	/// And want to transform into:
	///   binop (shift X, C1), (shift C0, C1)
	SDValue VisitShiftByConstant(SDNode n)
	{
		// Do not turn a 'not' into a regular xor.
		if (SDPattern.IsBitwiseNot(n[0]))
			return default;
		// The inner binop must be one-use, since we want to replace it.
		let lhs = n[0];
		if (!lhs.HasOneUse || !mTLI.IsDesirableToCommuteWithShift(n, mLevel))
			return default;
		// Fold shift(bitop(shift(x,c1),y), c2) -> bitop(shift(x,c1+c2),shift(y,c2)).
		let r = CombineShiftOfShiftedLogic(n, mDAG);
		if (r.IsValid)
			return r;
		// We want to pull some binops through shifts, so that we have (and (shift))
		// instead of (shift (and)), likewise for add, or, xor, etc.  This sort of
		// thing happens with address calculations, so it's important to canonicalize
		// it.
		switch (lhs.Opcode)
		{
		case ISD.OR, ISD.XOR, ISD.AND:
			break;
		case ISD.ADD:
			if (n.mOpcode != ISD.SHL)
				return default;
			// only shl(add) not sr[al](add).
		default:
			return default;
		}
		// FIXME: disable this unless the input to the binop is a shift by a constant
		// or is copy/select. Enable this in other cases when figure out it's exactly
		// profitable.
		let binOpLHSVal = lhs[0];
		let isShiftByConstant = ((binOpLHSVal.Opcode == ISD.SHL) || (binOpLHSVal.Opcode == ISD.SRA) || (binOpLHSVal.Opcode == ISD.SRL)) &&
			(binOpLHSVal[1].mNode is ConstantSDNode);
		let isCopyOrSelect = (binOpLHSVal.Opcode == ISD.CopyFromReg) || (binOpLHSVal.Opcode == ISD.SELECT);
		if (!isShiftByConstant && !isCopyOrSelect)
			return default;
		if (isCopyOrSelect && n.HasOneUse)
			return default;
		// Attempt to fold the constants, shifting the binop RHS by the shift amount.
		SDLoc loc = n;
		let type = n.GetType(0);
		let newRHS = mDAG.FoldConstantArithmetic(n.mOpcode, loc, type, SDValue[?](lhs[1], n[1]));
		if (newRHS.IsValid)
		{
			let newShift = mDAG.GetNode(n.mOpcode, loc, type, lhs[0], n[1]);
			return mDAG.GetNode(lhs.Opcode, loc, type, newShift, newRHS);
		}
		return default;
	}

	SDValue DistributeTruncateThroughAnd(SDNode n)
	{
		// (truncate:TruncVT (and N00, N01C)) -> (and (truncate:TruncVT N00), TruncC)
		let truncVT = n.GetType(0);
		if (n.HasOneUse && n[0].HasOneUse && mTLI.IsTypeDesirableForOp(ISD.AND, truncVT))
		{
			let n01 = n[0][1];
			if (IsConstantOrConstantVector(n01, true))
			{
				SDLoc loc = n;
				let n00 = n[0][0];
				let trunc00 = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, n00);
				let trunc01 = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, n01);
				AddToWorklist(trunc00.mNode);
				AddToWorklist(trunc01.mNode);
				return mDAG.GetNode(ISD.AND, loc, truncVT, trunc00, trunc01);
			}
		}
		return default;
	}

	SDValue VisitRotate(SDNode n)
	{
		SDLoc loc = n;
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		int bitsize = type.ScalarBits;
		// fold (rot x, 0) -> x
		if (SDPattern.IsNullOrNullSplat(n1))
			return n0;
		// fold (rot x, c) -> x iff (c % BitSize) == 0
		if (MathExtras.IsPowerOf2((uint32)bitsize) && (bitsize > 1))
		{
			let moduloMask = APInt(n1.ScalarBits, (uint64)(bitsize - 1));
			if (mDAG.MaskedValueIsZero(n1, moduloMask))
				return n0;
		}
		// fold (rot x, c) -> (rot x, c % BitSize)
		var outOfRange = false;
		bool MatchOutOfRange(ConstantSDNode c)
		{
			outOfRange |= c.APIntValue.UGe((uint64)bitsize);
			return true;
		}
		if (SDPattern.MatchUnaryPredicate(n1, scope => MatchOutOfRange) && outOfRange)
		{
			let amtVT = n1.Type;
			let bits = mDAG.GetConstant((uint64)bitsize, loc, amtVT);
			let amt = mDAG.FoldConstantArithmetic(ISD.UREM, loc, amtVT, SDValue[?](n1, bits));
			if (amt.IsValid)
				return mDAG.GetNode(n.mOpcode, loc, type, n0, amt);
		}
		// rot i16 X, 8 --> bswap X
		let rotAmtC = SDPattern.IsConstOrConstSplat(n1);
		if ((rotAmtC != null) && (rotAmtC.APIntValue == 8) && (type.ScalarBits == 16) && HasOperation(ISD.BSWAP, type))
			return mDAG.GetNode(ISD.BSWAP, loc, type, n0);
		// Simplify the operands using demanded-bits information.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// fold (rot* x, (trunc (and y, c))) -> (rot* x, (and (trunc y), (trunc c))).
		if ((n1.Opcode == ISD.TRUNCATE) && (n1[0].Opcode == ISD.AND))
		{
			let newOp1 = DistributeTruncateThroughAnd(n1.mNode);
			if (newOp1.IsValid)
				return mDAG.GetNode(n.mOpcode, loc, type, n0, newOp1);
		}
		let nextOp = n0.Opcode;
		// fold (rot* (rot* x, c2), c1)
		//   -> (rot* x, ((c1 % bitsize) +- (c2 % bitsize) + bitsize) % bitsize)
		if ((nextOp == ISD.ROTL) || (nextOp == ISD.ROTR))
		{
			let c1 = mDAG.IsConstantIntBuildVectorOrConstantInt(n1);
			let c2 = mDAG.IsConstantIntBuildVectorOrConstantInt(n0[1]);
			if (c1 && c2 && (n1.Type == n0[1].Type))
			{
				let shiftVT = n1.Type;
				let sameSide = n.mOpcode == nextOp;
				int32 combineOp = sameSide ? ISD.ADD : ISD.SUB;
				let bitsizeC = mDAG.GetConstant((uint64)bitsize, loc, shiftVT);
				let norm1 = mDAG.FoldConstantArithmetic(ISD.UREM, loc, shiftVT, SDValue[?](n1, bitsizeC));
				let norm2 = mDAG.FoldConstantArithmetic(ISD.UREM, loc, shiftVT, SDValue[?](n0[1], bitsizeC));
				if (norm1.IsValid && norm2.IsValid)
				{
					var combinedShift = mDAG.FoldConstantArithmetic(combineOp, loc, shiftVT, SDValue[?](norm1, norm2));
					if (combinedShift.IsValid)
					{
						combinedShift = mDAG.FoldConstantArithmetic(ISD.ADD, loc, shiftVT, SDValue[?](combinedShift, bitsizeC));
						let combinedShiftNorm = mDAG.FoldConstantArithmetic(ISD.UREM, loc, shiftVT, SDValue[?](combinedShift, bitsizeC));
						return mDAG.GetNode(n.mOpcode, loc, type, n0.mNode[0], combinedShiftNorm);
					}
				}
			}
		}
		return default;
	}

	SDValue VisitSHL(SDNode n)
	{
		let n0 = n[0];
		var n1 = n[1];
		let v = mDAG.SimplifyShift(n0, n1);
		if (v.IsValid)
			return v;
		SDLoc loc = n;
		let type = n0.Type;
		let shiftVT = n1.Type;
		int opSizeInBits = type.ScalarBits;
		// fold (shl c1, c2) -> c1<<c2
		let c = mDAG.FoldConstantArithmetic(ISD.SHL, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			let n1cv = n1.mNode as BuildVectorSDNode;
			// If setcc produces all-one true value then:
			// (shl (and (setcc) N01CV) N1CV) -> (and (setcc) N01CV<<N1CV)
			if ((n1cv != null) && n1cv.IsConstant)
			{
				if (n0.Opcode == ISD.AND)
				{
					let n00 = n0.mNode[0];
					var n01 = n0.mNode[1];
					let n01cv = n01.mNode as BuildVectorSDNode;
					if ((n01cv != null) && n01cv.IsConstant && (n00.Opcode == ISD.SETCC) && (mTLI.GetBooleanContents(n00[0].Type) == BooleanContent.ZeroOrNegativeOne))
					{
						let c = mDAG.FoldConstantArithmetic(ISD.SHL, loc, type, SDValue[?](n01, n1));
						if (c.IsValid)
							return mDAG.GetNode(ISD.AND, loc, type, n00, c);
					}
				}
			}
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// if (shl x, c) is known to be zero, return 0
		if (mDAG.MaskedValueIsZero(SDValue(n, 0), APInt.AllOnes(opSizeInBits)))
			return mDAG.GetConstant(0, loc, type);
		// fold (shl x, (trunc (and y, c))) -> (shl x, (and (trunc y), (trunc c))).
		if ((n1.Opcode == ISD.TRUNCATE) && (n1[0].Opcode == ISD.AND))
		{
			let newOp1 = DistributeTruncateThroughAnd(n1.mNode);
			if (newOp1.IsValid)
				return mDAG.GetNode(ISD.SHL, loc, type, n0, newOp1);
		}
		// fold (shl (shl x, c1), c2) -> 0 or (shl x, (add c1, c2))
		if (n0.Opcode == ISD.SHL)
		{
			bool MatchOutOfRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return (c1 + c2).UGe((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchOutOfRange))
				return mDAG.GetConstant(0, loc, type);
			bool MatchInRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return (c1 + c2).ULt((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchInRange))
			{
				let sum = mDAG.GetNode(ISD.ADD, loc, shiftVT, n1, n0[1]);
				return mDAG.GetNode(ISD.SHL, loc, type, n0[0], sum);
			}
		}
		// fold (shl (ext (shl x, c1)), c2) -> (shl (ext x), (add c1, c2))
		// For this to be valid, the second form must not preserve any of the bits
		// that are shifted out by the inner shift in the first form.  This means
		// the outer shift size must be >= the number of bits added by the ext.
		// As a corollary, we don't care what kind of ext it is.
		if (((n0.Opcode == ISD.ZERO_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND) || (n0.Opcode == ISD.SIGN_EXTEND)) && (n0[0].Opcode == ISD.SHL))
		{
			let n0Op0 = n0[0];
			let innerShiftAmt = n0Op0[1];
			let innerVT = n0Op0.Type;
			let innerBitwidth = (uint64)innerVT.ScalarBits;
			bool MatchOutOfRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return c2.UGe((uint64)opSizeInBits - innerBitwidth) && (c1 + c2).UGe((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(innerShiftAmt, n1, scope => MatchOutOfRange, false, true))
				return mDAG.GetConstant(0, loc, type);
			bool MatchInRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return c2.UGe((uint64)opSizeInBits - innerBitwidth) && (c1 + c2).ULt((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(innerShiftAmt, n1, scope => MatchInRange, false, true))
			{
				let ext = mDAG.GetNode(n0.Opcode, loc, type, n0Op0[0]);
				var sum = mDAG.GetZExtOrTrunc(innerShiftAmt, loc, shiftVT);
				sum = mDAG.GetNode(ISD.ADD, loc, shiftVT, sum, n1);
				return mDAG.GetNode(ISD.SHL, loc, type, ext, sum);
			}
		}
		// fold (shl (zext (srl x, C)), C) -> (zext (shl (srl x, C), C))
		// Only fold this if the inner zext has no other uses to avoid increasing
		// the total number of instructions.
		if ((n0.Opcode == ISD.ZERO_EXTEND) && n0.HasOneUse && (n0[0].Opcode == ISD.SRL))
		{
			let n0Op0 = n0[0];
			let innerShiftAmt = n0Op0[1];
			bool MatchEqual(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2);
				return c1.ULt((uint64)type.ScalarBits) && (c1 == c2);
			}
			if (SDPattern.MatchBinaryPredicate(innerShiftAmt, n1, scope => MatchEqual, false, true))
			{
				let innerShiftAmtVT = n0Op0[1].Type;
				var newSHL = mDAG.GetZExtOrTrunc(n1, loc, innerShiftAmtVT);
				newSHL = mDAG.GetNode(ISD.SHL, loc, n0Op0.Type, n0Op0, newSHL);
				AddToWorklist(newSHL.mNode);
				return mDAG.GetNode(ISD.ZERO_EXTEND, n0, type, newSHL);
			}
		}
		if ((n0.Opcode == ISD.SRL) || (n0.Opcode == ISD.SRA))
		{
			bool MatchShiftAmount(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				let lhsc = lhs.APIntValue;
				let rhsc = rhs.APIntValue;
				return lhsc.ULt((uint64)opSizeInBits) && rhsc.ULt((uint64)opSizeInBits) && (lhsc.ZExtValue <= rhsc.ZExtValue);
			}
			// fold (shl (sr[la] exact X,  C1), C2) -> (shl    X, (C2-C1)) if C1 <= C2
			// fold (shl (sr[la] exact X,  C1), C2) -> (sr[la] X, (C2-C1)) if C1 >= C2
			if (n0.mNode.mFlags.Has(.Exact))
			{
				if (SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n1, n01);
					return mDAG.GetNode(ISD.SHL, loc, type, n0[0], diff);
				}
				if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n01, n1);
					return mDAG.GetNode(n0.Opcode, loc, type, n0[0], diff);
				}
			}
			// fold (shl (srl x, c1), c2) -> (and (shl x, (sub c2, c1), MASK) or
			//                               (and (srl x, (sub c1, c2), MASK)
			// Only fold this if the inner shift has no other uses -- if it does,
			// folding this will increase the total number of instructions.
			if ((n0.Opcode == ISD.SRL) && ((n0[1] == n1) || n0.HasOneUse) && mTLI.ShouldFoldConstantShiftPairToMask(n))
			{
				if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n01, n1);
					var mask = mDAG.GetAllOnesConstant(loc, type);
					mask = mDAG.GetNode(ISD.SHL, loc, type, mask, n01);
					mask = mDAG.GetNode(ISD.SRL, loc, type, mask, diff);
					let shift = mDAG.GetNode(ISD.SRL, loc, type, n0[0], diff);
					return mDAG.GetNode(ISD.AND, loc, type, shift, mask);
				}
				if (SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n1, n01);
					var mask = mDAG.GetAllOnesConstant(loc, type);
					mask = mDAG.GetNode(ISD.SHL, loc, type, mask, n1);
					let shift = mDAG.GetNode(ISD.SHL, loc, type, n0[0], diff);
					return mDAG.GetNode(ISD.AND, loc, type, shift, mask);
				}
			}
		}
		// fold (shl (sra x, c1), c1) -> (and x, (shl -1, c1))
		if ((n0.Opcode == ISD.SRA) && (n1 == n0[1]) && IsConstantOrConstantVector(n1, true))
		{
			let allBits = mDAG.GetAllOnesConstant(loc, type);
			let hiBitsMask = mDAG.GetNode(ISD.SHL, loc, type, allBits, n1);
			return mDAG.GetNode(ISD.AND, loc, type, n0[0], hiBitsMask);
		}
		// fold (shl (add x, c1), c2) -> (add (shl x, c2), c1 << c2)
		// fold (shl (or x, c1), c2) -> (or (shl x, c2), c1 << c2)
		// Variant of version done on multiply, except mul by a power of 2 is turned
		// into a shift.
		if (((n0.Opcode == ISD.ADD) || (n0.Opcode == ISD.OR)) && mTLI.IsDesirableToCommuteWithShift(n, mLevel))
		{
			let n01 = n0[1];
			let shl1 = mDAG.FoldConstantArithmetic(ISD.SHL, n1, type, SDValue[?](n01, n1));
			if (shl1.IsValid)
			{
				let shl0 = mDAG.GetNode(ISD.SHL, n0, type, n0[0], n1);
				AddToWorklist(shl0.mNode);
				SDNodeFlags flags = default;
				// Preserve the disjoint flag for Or.
				if ((n0.Opcode == ISD.OR) && n0.mNode.mFlags.Has(.Disjoint))
					flags |= SDNodeFlags.Disjoint;
				return mDAG.GetNode(n0.Opcode, loc, type, shl0, shl1, flags);
			}
		}
		// fold (shl (sext (add_nsw x, c1)), c2) -> (add (shl (sext x), c2), c1 << c2)
		// TODO: Add zext/add_nuw variant with suitable test coverage
		// TODO: Should we limit this with isLegalAddImmediate?
		if ((n0.Opcode == ISD.SIGN_EXTEND) && (n0[0].Opcode == ISD.ADD) && n0[0].mNode.mFlags.Has(.NoSignedWrap) &&
			mTLI.IsDesirableToCommuteWithShift(n, mLevel))
		{
			let add = n0[0];
			SDLoc loc = n0;
			let extC = mDAG.FoldConstantArithmetic(n0.Opcode, loc, type, SDValue[?](add[1]));
			if (extC.IsValid)
			{
				let shlC = mDAG.FoldConstantArithmetic(ISD.SHL, loc, type, SDValue[?](extC, n1));
				if (shlC.IsValid)
				{
					let extX = mDAG.GetNode(n0.Opcode, loc, type, add[0]);
					let shlX = mDAG.GetNode(ISD.SHL, loc, type, extX, n1);
					return mDAG.GetNode(ISD.ADD, loc, type, shlX, shlC);
				}
			}
		}
		// fold (shl (mul x, c1), c2) -> (mul x, c1 << c2)
		if ((n0.Opcode == ISD.MUL) && n0.mNode.HasOneUse)
		{
			let n01 = n0[1];
			let shl = mDAG.FoldConstantArithmetic(ISD.SHL, n1, type, SDValue[?](n01, n1));
			if (shl.IsValid)
				return mDAG.GetNode(ISD.MUL, loc, type, n0[0], shl);
		}
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if ((n1c != null) && !n1c.IsOpaque)
		{
			let newSHL = VisitShiftByConstant(n);
			if (newSHL.IsValid)
				return newSHL;
		}
		// fold (shl X, cttz(Y)) -> (mul (Y & -Y), X) if cttz is unsupported on the
		// target.
		if ((((n1.Opcode == ISD.CTTZ) && (type.ScalarBits <= shiftVT.ScalarBits)) || (n1.Opcode == ISD.CTTZ_ZERO_UNDEF)) && n1.HasOneUse &&
			!mTLI.IsOperationLegalOrCustom(ISD.CTTZ, shiftVT) && mTLI.IsOperationLegalOrCustom(ISD.MUL, type))
		{
			let y = n1[0];
			SDLoc loc = n;
			let negY = mDAG.GetNegative(y, loc, shiftVT);
			let and = mDAG.GetZExtOrTrunc(mDAG.GetNode(ISD.AND, loc, shiftVT, y, negY), loc, type);
			return mDAG.GetNode(ISD.MUL, loc, type, and, n0);
		}
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// Fold (shl (vscale * C0), C1) to (vscale * (C0 << C1)).
		if ((n0.Opcode == ISD.VSCALE) && (n1c != null))
		{
			let c0 = n0.GetConstantOperandAPInt(0);
			let c1 = n1c.APIntValue;
			return mDAG.GetVScale(loc, type, c0.Shl(c1));
		}
		SDValue x = default;
		APInt vs0 = default;
		// fold (shl (X * vscale(VS0)), C1) -> (X * vscale(VS0 << C1))
		if ((n1c != null) && SDMatch(n0, m_Mul(m_Value(ref x), m_VScale(m_ConstInt(ref vs0)))))
		{
			SDNodeFlags flags = default;
			flags = flags.With(.NoUnsignedWrap, n.mFlags.Has(.NoUnsignedWrap) && n0.mNode.mFlags.Has(.NoUnsignedWrap));
			let vScale = mDAG.GetVScale(loc, type, vs0.Shl(n1c.APIntValue));
			return mDAG.GetNode(ISD.MUL, loc, type, x, vScale, flags);
		}
		// Fold (shl step_vector(C0), C1) to (step_vector(C0 << C1)).
		APInt shlVal = default;
		if ((n0.Opcode == ISD.STEP_VECTOR) && SDPattern.IsConstantSplatVector(n1.mNode, out shlVal))
		{
			let c0 = n0.GetConstantOperandAPInt(0);
			if (shlVal.ULt((uint64)c0.Width))
			{
				let newStep = c0.Shl(shlVal);
				return mDAG.GetStepVector(loc, type, newStep);
			}
		}
		return default;
	}

	/// Transform a right shift of a multiply into a multiply-high.
	/// Examples:
	/// (srl (mul (zext i32:$a to i64), (zext i32:$a to i64)), 32) -> (mulhu $a, $b)
	/// (sra (mul (sext i32:$a to i64), (sext i32:$a to i64)), 32) -> (mulhs $a, $b)
	SDValue CombineShiftToMULH(SDNode n, SDLoc loc, SelectionDAG dag, TargetLowering tli)
	{
		// Check the shift amount. Proceed with the transformation if the shift
		// amount is constant.
		let shiftAmtSrc = SDPattern.IsConstOrConstSplat(n[1]);
		if (shiftAmtSrc == null)
			return default;
		// The operation feeding into the shift must be a multiply.
		let shiftOperand = n[0];
		if (shiftOperand.Opcode != ISD.MUL)
			return default;
		// Both operands must be equivalent extend nodes.
		let leftOp = shiftOperand[0];
		let rightOp = shiftOperand[1];
		let isSignExt = leftOp.Opcode == ISD.SIGN_EXTEND;
		let isZeroExt = leftOp.Opcode == ISD.ZERO_EXTEND;
		if (!isSignExt && !isZeroExt)
			return default;
		let narrowVT = leftOp[0].Type;
		int narrowVTSize = narrowVT.ScalarBits;
		// return true if U may use the lower bits of its operands
		bool UserOfLowerBits(SDNode u)
		{
			if ((u.mOpcode != ISD.SRL) && (u.mOpcode != ISD.SRA))
				return true;
			let uShiftAmtSrc = SDPattern.IsConstOrConstSplat(u[1]);
			if (uShiftAmtSrc == null)
				return true;
			int uShiftAmt = (int)uShiftAmtSrc.ZExtValue;
			return uShiftAmt < narrowVTSize;
		}
		// If the lower part of the MUL is also used and MUL_LOHI is supported
		// do not introduce the MULH in favor of MUL_LOHI
		int32 mulLoHiOp = isSignExt ? ISD.SMUL_LOHI : ISD.UMUL_LOHI;
		if (!shiftOperand.HasOneUse && tli.IsOperationLegalOrCustom(mulLoHiOp, narrowVT) && Algorithms.AnyOf(shiftOperand.mNode.Users, scope => UserOfLowerBits))
			return default;
		SDValue mulhRightOp = default;
		let constant = SDPattern.IsConstOrConstSplat(rightOp);
		if (constant != null)
		{
			int activeBits = isSignExt ? constant.APIntValue.SignificantBits : constant.APIntValue.ActiveBits;
			if (activeBits > narrowVTSize)
				return default;
			mulhRightOp = dag.GetConstant(constant.APIntValue.Trunc(narrowVT.ScalarBits), loc, narrowVT);
		}
		else
		{
			if (leftOp.Opcode != rightOp.Opcode)
				return default;
			// Check that the two extend nodes are the same type.
			if (narrowVT != rightOp[0].Type)
				return default;
			mulhRightOp = rightOp[0];
		}
		let wideVT = leftOp.Type;
		// Proceed with the transformation if the wide types match.
		// Proceed with the transformation if the wide type is twice as large
		// as the narrow type.
		if (wideVT.ScalarBits != (2 * narrowVTSize))
			return default;
		// Check the shift amount with the narrow type size.
		// Proceed with the transformation if the shift amount is the width
		// of the narrow type.
		int shiftAmt = (int)shiftAmtSrc.ZExtValue;
		if (shiftAmt != narrowVTSize)
			return default;
		// If the operation feeding into the MUL is a sign extend (sext),
		// we use mulhs. Othewise, zero extends (zext) use mulhu.
		int32 mulhOpcode = isSignExt ? ISD.MULHS : ISD.MULHU;
		// Combine to mulh if mulh is legal/custom for the narrow type on the target
		// or if it is a vector type then we could transform to an acceptable type and
		// rely on legalization to split/combine the result.
		var transformVT = narrowVT;
		if (narrowVT.IsVector)
		{
			transformVT = tli.GetLegalTypeToTransformTo(narrowVT);
			if (transformVT.Scalar != narrowVT.Scalar)
				return default;
		}
		if (!tli.IsOperationLegalOrCustom(mulhOpcode, transformVT))
			return default;
		let result = dag.GetNode(mulhOpcode, loc, narrowVT, leftOp[0], mulhRightOp);
		let isSigned = n.mOpcode == ISD.SRA;
		return dag.GetExtOrTrunc(isSigned, result, loc, wideVT);
	}

	/// fold (bswap (logic_op(bswap(x),y))) -> logic_op(x,bswap(y))
	/// This helper function accept SDNode with opcode ISD::BSWAP and ISD::BITREVERSE
	SDValue FoldBitOrderCrossLogicOp(SDNode n, SelectionDAG dag)
	{
		int32 opcode = n.mOpcode;
		if ((opcode != ISD.BSWAP) && (opcode != ISD.BITREVERSE))
			return default;
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		SDValue x = default;
		SDValue y = default;
		// If both operands are bswap/bitreverse, ignore the multiuse
		if (SDMatch(n0, m_OneUse(m_BitwiseLogic(m_UnaryOp(opcode, m_Value(ref x)), m_UnaryOp(opcode, m_Value(ref y))))))
			return dag.GetNode(n0.Opcode, loc, type, x, y);
		// Otherwise need to ensure logic_op and bswap/bitreverse(x) have one use.
		if (SDMatch(n0, m_OneUse(m_BitwiseLogic(m_OneUse(m_UnaryOp(opcode, m_Value(ref x))), m_Value(ref y)))))
		{
			let newBitReorder = dag.GetNode(opcode, loc, type, y);
			return dag.GetNode(n0.Opcode, loc, type, x, newBitReorder);
		}
		return default;
	}

	SDValue VisitSRA(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let v = mDAG.SimplifyShift(n0, n1);
		if (v.IsValid)
			return v;
		SDLoc loc = n;
		let type = n0.Type;
		int opSizeInBits = type.ScalarBits;
		// fold (sra c1, c2) -> (sra c1, c2)
		let c = mDAG.FoldConstantArithmetic(ISD.SRA, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// Arithmetic shifting an all-sign-bit value is a no-op.
		// fold (sra 0, x) -> 0
		// fold (sra -1, x) -> -1
		if (mDAG.ComputeNumSignBits(n0) == opSizeInBits)
			return n0;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		// fold (sra (sra x, c1), c2) -> (sra x, (add c1, c2))
		// clamp (add c1, c2) to max shift.
		if (n0.Opcode == ISD.SRA)
		{
			let shiftVT = n1.Type;
			let shiftSVT = shiftVT.Scalar;
			let shiftValues = scope List<SDValue>();
			bool SumOfShifts(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				let sum = c1 + c2;
				int shiftSum = sum.UGe((uint64)opSizeInBits) ? opSizeInBits - 1 : (int)sum.ZExtValue;
				shiftValues.Add(mDAG.GetConstant((uint64)shiftSum, loc, shiftSVT));
				return true;
			}
			if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => SumOfShifts))
			{
				SDValue shiftValue = default;
				if (n1.Opcode == ISD.BUILD_VECTOR)
					shiftValue = mDAG.GetBuildVector(shiftVT, loc, shiftValues);
				else if (n1.Opcode == ISD.SPLAT_VECTOR)
					shiftValue = mDAG.GetSplatVector(shiftVT, loc, shiftValues[0]);
				else
					shiftValue = shiftValues[0];
				return mDAG.GetNode(ISD.SRA, loc, type, n0[0], shiftValue);
			}
		}
		// fold (sra (xor (sra x, c1), -1), c2) -> (xor (sra x, c3), -1)
		// This allows merging two arithmetic shifts even when there's a NOT in
		// between.
		SDValue x = default;
		APInt c1 = default;
		if ((n1c != null) && SDMatch(n0, m_OneUse(m_Not(m_OneUse(m_Sra(m_Value(ref x), m_ConstInt(ref c1)))))))
		{
			var c2 = n1c.APIntValue;
			ZeroExtendToMatch(ref c1, ref c2, 1);
			let sum = c1 + c2;
			int shiftSum = (int)sum.LimitedValue((uint64)(opSizeInBits - 1));
			let newShift = mDAG.GetNode(ISD.SRA, loc, type, x, mDAG.GetShiftAmountConstant((uint64)shiftSum, type, loc));
			return mDAG.GetNot(loc, newShift, type);
		}
		// fold (sra (shl X, m), (sub result_size, n))
		// -> (sign_extend (trunc (shl X, (sub (sub result_size, n), m)))) for
		// result_size - n != m.
		// If truncate is free for the target sext(shl) is likely to result in better
		// code.
		if ((n0.Opcode == ISD.SHL) && (n1c != null))
		{
			// Get the two constants of the shifts, CN0 = m, CN = n.
			let n01c = SDPattern.IsConstOrConstSplat(n0[1]);
			if (n01c != null)
			{
				let ctx = mDAG.mContext;
				// Determine what the truncate's result bitsize and type would be.
				let truncVT = type.ChangeElementType(EVT.Integer((int)((uint64)opSizeInBits - n1c.ZExtValue)));
				// Determine the residual right-shift amount.
				int shiftAmt = (int)(n1c.ZExtValue - n01c.ZExtValue);
				// If the shift is not a no-op (in which case this should be just a sign
				// extend already), the truncated to type is legal, sign_extend is legal
				// on that type, and the truncate to that type is both legal and free,
				// perform the transform.
				if ((shiftAmt > 0) && mTLI.IsOperationLegalOrCustom(ISD.SIGN_EXTEND, truncVT) && mTLI.IsOperationLegalOrCustom(ISD.TRUNCATE, type) &&
					mTLI.IsTruncateFree(type, truncVT))
				{
					let amt = mDAG.GetShiftAmountConstant((uint64)shiftAmt, type, loc);
					let shift = mDAG.GetNode(ISD.SRL, loc, type, n0[0], amt);
					let trunc = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, shift);
					return mDAG.GetNode(ISD.SIGN_EXTEND, loc, n.GetType(0), trunc);
				}
			}
		}
		// We convert trunc/ext to opposing shifts in IR, but casts may be cheaper.
		//   sra (add (shl X, N1C), AddC), N1C -->
		//   sext (add (trunc X to (width - N1C)), AddC')
		//   sra (sub AddC, (shl X, N1C)), N1C -->
		//   sext (sub AddC1',(trunc X to (width - N1C)))
		if (((n0.Opcode == ISD.ADD) || (n0.Opcode == ISD.SUB)) && (n1c != null) && n0.HasOneUse)
		{
			let isAdd = n0.Opcode == ISD.ADD;
			let shl = n0[isAdd ? 0 : 1];
			if ((shl.Opcode == ISD.SHL) && (shl[1] == n1) && shl.HasOneUse)
			{
				// TODO: AddC does not need to be a splat.
				let addC = SDPattern.IsConstOrConstSplat(n0[isAdd ? 1 : 0]);
				if (addC != null)
				{
					// Determine what the truncate's type would be and ask the target if
					// that is a free operation.
					let ctx = mDAG.mContext;
					int shiftAmt = (int)n1c.ZExtValue;
					let truncVT = type.ChangeElementType(EVT.Integer(opSizeInBits - shiftAmt));
					// TODO: The simple type check probably belongs in the default hook
					//       implementation and/or target-specific overrides (because
					//       non-simple types likely require masking when legalized), but
					//       that restriction may conflict with other transforms.
					if (truncVT.IsSimple && IsTypeLegal(truncVT) && mTLI.IsTruncateFree(type, truncVT))
					{
						let trunc = mDAG.GetZExtOrTrunc(shl[0], loc, truncVT);
						let shiftC = mDAG.GetConstant(addC.APIntValue.LShr(shiftAmt).Trunc(truncVT.ScalarBits), loc, truncVT);
						SDValue add = default;
						if (isAdd)
							add = mDAG.GetNode(ISD.ADD, loc, truncVT, trunc, shiftC);
						else
							add = mDAG.GetNode(ISD.SUB, loc, truncVT, shiftC, trunc);
						return mDAG.GetSExtOrTrunc(add, loc, type);
					}
				}
			}
		}
		// fold (sra x, (trunc (and y, c))) -> (sra x, (and (trunc y), (trunc c))).
		if ((n1.Opcode == ISD.TRUNCATE) && (n1[0].Opcode == ISD.AND))
		{
			let newOp1 = DistributeTruncateThroughAnd(n1.mNode);
			if (newOp1.IsValid)
				return mDAG.GetNode(ISD.SRA, loc, type, n0, newOp1);
		}
		// fold (sra (trunc (sra x, c1)), c2) -> (trunc (sra x, c1 + c2))
		// fold (sra (trunc (srl x, c1)), c2) -> (trunc (sra x, c1 + c2))
		//      if c1 is equal to the number of bits the trunc removes
		// TODO - support non-uniform vector shift amounts.
		if ((n0.Opcode == ISD.TRUNCATE) && ((n0[0].Opcode == ISD.SRL) || (n0[0].Opcode == ISD.SRA)) && n0[0].HasOneUse && n0[0][1].HasOneUse && (n1c != null))
		{
			let n0Op0 = n0[0];
			let largeShift = SDPattern.IsConstOrConstSplat(n0Op0[1]);
			if (largeShift != null)
			{
				let largeVT = n0Op0.Type;
				int truncBits = largeVT.ScalarBits - opSizeInBits;
				if (largeShift.APIntValue == ((uint64)truncBits))
				{
					let largeShiftVT = GetShiftAmountTy(largeVT);
					var amt = mDAG.GetZExtOrTrunc(n1, loc, largeShiftVT);
					amt = mDAG.GetNode(ISD.ADD, loc, largeShiftVT, amt, mDAG.GetConstant((uint64)truncBits, loc, largeShiftVT));
					let sra = mDAG.GetNode(ISD.SRA, loc, largeVT, n0Op0[0], amt);
					return mDAG.GetNode(ISD.TRUNCATE, loc, type, sra);
				}
			}
		}
		// Simplify, based on bits shifted out of the LHS.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// If the sign bit is known to be zero, switch this to a SRL.
		if (mDAG.SignBitIsZero(n0))
			return mDAG.GetNode(ISD.SRL, loc, type, n0, n1);
		if ((n1c != null) && !n1c.IsOpaque)
		{
			let newSRA = VisitShiftByConstant(n);
			if (newSRA.IsValid)
				return newSRA;
		}
		// Try to transform this shift into a multiply-high if
		// it matches the appropriate pattern detected in combineShiftToMULH.
		let mulh = CombineShiftToMULH(n, loc, mDAG, mTLI);
		if (mulh.IsValid)
			return mulh;
		// Attempt to convert a sra of a load into a narrower sign-extending load.
		let narrowLoad = ReduceLoadWidth(n);
		if (narrowLoad.IsValid)
			return narrowLoad;
		let avg = FoldShiftToAvg(n, loc);
		if (avg.IsValid)
			return avg;
		return default;
	}

	SDValue VisitSRL(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let v = mDAG.SimplifyShift(n0, n1);
		if (v.IsValid)
			return v;
		SDLoc loc = n;
		let type = n0.Type;
		let shiftVT = n1.Type;
		int opSizeInBits = type.ScalarBits;
		// fold (srl c1, c2) -> c1 >>u c2
		let c = mDAG.FoldConstantArithmetic(ISD.SRL, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// if (srl x, c) is known to be zero, return 0
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if ((n1c != null) && mDAG.MaskedValueIsZero(SDValue(n, 0), APInt.AllOnes(opSizeInBits)))
			return mDAG.GetConstant(0, loc, type);
		// fold (srl (srl x, c1), c2) -> 0 or (srl x, (add c1, c2))
		if (n0.Opcode == ISD.SRL)
		{
			bool MatchOutOfRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return (c1 + c2).UGe((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchOutOfRange))
				return mDAG.GetConstant(0, loc, type);
			bool MatchInRange(ConstantSDNode lhs, ConstantSDNode rhs)
			{
				var c1 = lhs.APIntValue;
				var c2 = rhs.APIntValue;
				ZeroExtendToMatch(ref c1, ref c2, 1);
				return (c1 + c2).ULt((uint64)opSizeInBits);
			}
			if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchInRange))
			{
				let sum = mDAG.GetNode(ISD.ADD, loc, shiftVT, n1, n0[1]);
				return mDAG.GetNode(ISD.SRL, loc, type, n0[0], sum);
			}
		}
		if ((n1c != null) && (n0.Opcode == ISD.TRUNCATE) && (n0[0].Opcode == ISD.SRL))
		{
			let innerShift = n0[0];
			// TODO - support non-uniform vector shift amounts.
			let n001c = SDPattern.IsConstOrConstSplat(innerShift[1]);
			if (n001c != null)
			{
				let c1 = n001c.ZExtValue;
				let c2 = n1c.ZExtValue;
				let innerShiftVT = innerShift.Type;
				let shiftAmtVT = innerShift[1].Type;
				let innerShiftSize = (uint64)innerShiftVT.ScalarBits;
				// srl (trunc (srl x, c1)), c2 --> 0 or (trunc (srl x, (add c1, c2)))
				// This is only valid if the OpSizeInBits + c1 = size of inner shift.
				if ((c1 + (uint64)opSizeInBits) == innerShiftSize)
				{
					if ((c1 + c2) >= innerShiftSize)
						return mDAG.GetConstant(0, loc, type);
					let newShiftAmt = mDAG.GetConstant(c1 + c2, loc, shiftAmtVT);
					let newShift = mDAG.GetNode(ISD.SRL, loc, innerShiftVT, innerShift[0], newShiftAmt);
					return mDAG.GetNode(ISD.TRUNCATE, loc, type, newShift);
				}
				// In the more general case, we can clear the high bits after the shift:
				// srl (trunc (srl x, c1)), c2 --> trunc (and (srl x, (c1+c2)), Mask)
				if (n0.HasOneUse && innerShift.HasOneUse && ((c1 + c2) < innerShiftSize))
				{
					let newShiftAmt = mDAG.GetConstant(c1 + c2, loc, shiftAmtVT);
					let newShift = mDAG.GetNode(ISD.SRL, loc, innerShiftVT, innerShift[0], newShiftAmt);
					let mask = mDAG.GetConstant(APInt.LowBitsSet((int)innerShiftSize, (int)((uint64)opSizeInBits - c2)), loc, innerShiftVT);
					let and = mDAG.GetNode(ISD.AND, loc, innerShiftVT, newShift, mask);
					return mDAG.GetNode(ISD.TRUNCATE, loc, type, and);
				}
			}
		}
		if (n0.Opcode == ISD.SHL)
		{
			// fold (srl (shl nuw x, c), c) -> x
			if ((n0[1] == n1) && n0.mNode.mFlags.Has(.NoUnsignedWrap))
				return n0[0];
			// fold (srl (shl x, c1), c2) -> (and (shl x, (sub c1, c2), MASK) or
			//                               (and (srl x, (sub c2, c1), MASK)
			if (((n0[1] == n1) || n0.mNode.HasOneUse) && mTLI.ShouldFoldConstantShiftPairToMask(n))
			{
				bool MatchShiftAmount(ConstantSDNode lhs, ConstantSDNode rhs)
				{
					let lhsc = lhs.APIntValue;
					let rhsc = rhs.APIntValue;
					return lhsc.ULt((uint64)opSizeInBits) && rhsc.ULt((uint64)opSizeInBits) && (lhsc.ZExtValue <= rhsc.ZExtValue);
				}
				if (SDPattern.MatchBinaryPredicate(n1, n0[1], scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n01, n1);
					var mask = mDAG.GetAllOnesConstant(loc, type);
					mask = mDAG.GetNode(ISD.SRL, loc, type, mask, n01);
					mask = mDAG.GetNode(ISD.SHL, loc, type, mask, diff);
					let shift = mDAG.GetNode(ISD.SHL, loc, type, n0[0], diff);
					return mDAG.GetNode(ISD.AND, loc, type, shift, mask);
				}
				if (SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchShiftAmount, false, true))
				{
					let n01 = mDAG.GetZExtOrTrunc(n0[1], loc, shiftVT);
					let diff = mDAG.GetNode(ISD.SUB, loc, shiftVT, n1, n01);
					var mask = mDAG.GetAllOnesConstant(loc, type);
					mask = mDAG.GetNode(ISD.SRL, loc, type, mask, n1);
					let shift = mDAG.GetNode(ISD.SRL, loc, type, n0[0], diff);
					return mDAG.GetNode(ISD.AND, loc, type, shift, mask);
				}
			}
		}
		// fold (srl (anyextend x), c) -> (and (anyextend (srl x, c)), mask)
		// TODO - support non-uniform vector shift amounts.
		if ((n1c != null) && (n0.Opcode == ISD.ANY_EXTEND))
		{
			// Shifting in all undef bits?
			let smallVT = n0[0].Type;
			int bitSize = smallVT.ScalarBits;
			if (n1c.APIntValue.UGe((uint64)bitSize))
				return mDAG.GetUndef(type);
			if (!mLegalTypes || mTLI.IsTypeDesirableForOp(ISD.SRL, smallVT))
			{
				let shiftAmt = n1c.ZExtValue;
				SDLoc dl0 = n0;
				let smallShift = mDAG.GetNode(ISD.SRL, dl0, smallVT, n0[0], mDAG.GetShiftAmountConstant(shiftAmt, smallVT, dl0));
				AddToWorklist(smallShift.mNode);
				let mask = APInt.LowBitsSet(opSizeInBits, (int)((uint64)opSizeInBits - shiftAmt));
				return mDAG.GetNode(ISD.AND, loc, type, mDAG.GetNode(ISD.ANY_EXTEND, loc, type, smallShift), mDAG.GetConstant(mask, loc, type));
			}
		}
		// fold (srl (sra X, Y), 31) -> (srl X, 31).  This srl only looks at the sign
		// bit, which is unmodified by sra.
		if ((n1c != null) && (n1c.APIntValue == ((uint64)(opSizeInBits - 1))))
		{
			if (n0.Opcode == ISD.SRA)
				return mDAG.GetNode(ISD.SRL, loc, type, n0[0], n1);
		}
		// fold (srl (ctlz x), "5") -> x  iff x has one bit set (the low bit), and x has a power
		// of two bitwidth. The "5" represents (log2 (bitwidth x)).
		if ((n1c != null) && (n0.Opcode == ISD.CTLZ) && MathExtras.IsPowerOf2((uint32)opSizeInBits) &&
			(n1c.APIntValue == ((uint64)MathExtras.Log2((uint32)opSizeInBits))))
		{
			let known = mDAG.ComputeKnownBits(n0[0]);
			// If any of the input bits are KnownOne, then the input couldn't be all
			// zeros, thus the result of the srl will always be zero.
			if (!known.mOne.IsZero)
				return mDAG.GetConstant(0, n0, type);
			// If all of the bits input the to ctlz node are known to be zero, then
			// the result of the ctlz is "32" and the result of the shift is one.
			let unknownBits = ~known.mZero;
			if (unknownBits == 0)
				return mDAG.GetConstant(1, n0, type);
			// Otherwise, check to see if there is exactly one bit input to the ctlz.
			if (unknownBits.IsPowerOf2)
			{
				// Okay, we know that only that the single bit specified by UnknownBits
				// could be set on input to the CTLZ node. If this bit is set, the SRL
				// will return 0, if it is clear, it returns 1. Change the CTLZ/SRL pair
				// to an SRL/XOR pair, which is likely to simplify more.
				let shAmt = unknownBits.CountTrailingZeros();
				var op = n0[0];
				if (shAmt != 0)
				{
					SDLoc loc = n0;
					op = mDAG.GetNode(ISD.SRL, loc, type, op, mDAG.GetShiftAmountConstant((uint64)shAmt, type, loc));
					AddToWorklist(op.mNode);
				}
				return mDAG.GetNode(ISD.XOR, loc, type, op, mDAG.GetConstant(1, loc, type));
			}
		}
		// fold (srl x, (trunc (and y, c))) -> (srl x, (and (trunc y), (trunc c))).
		if ((n1.Opcode == ISD.TRUNCATE) && (n1[0].Opcode == ISD.AND))
		{
			let newOp1 = DistributeTruncateThroughAnd(n1.mNode);
			if (newOp1.IsValid)
				return mDAG.GetNode(ISD.SRL, loc, type, n0, newOp1);
		}
		// fold (srl (logic_op x, (shl (zext y), c1)), c1)
		//   -> (logic_op (srl x, c1), (zext y))
		// c1 <= leadingzeros(zext(y))
		SDValue x = default;
		SDValue zExtY = default;
		if ((n1c != null) && SDMatch(n0, m_OneUse(m_BitwiseLogic(m_Value(ref x), m_OneUse(m_Shl(m_AllOf(m_Value(ref zExtY), m_Opc(ISD.ZERO_EXTEND)),
			m_Specific(n1)))))))
		{
			int numLeadingZeros = zExtY.ScalarBits - zExtY[0].ScalarBits;
			if (n1c.ZExtValue <= (uint64)numLeadingZeros)
				return mDAG.GetNode(n0.Opcode, n0, type, mDAG.GetNode(ISD.SRL, n0, type, x, n1), zExtY);
		}
		// fold operands of srl based on knowledge that the low bits are not
		// demanded.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		if ((n1c != null) && !n1c.IsOpaque)
		{
			let newSRL = VisitShiftByConstant(n);
			if (newSRL.IsValid)
				return newSRL;
		}
		// Attempt to convert a srl of a load into a narrower zero-extending load.
		let narrowLoad = ReduceLoadWidth(n);
		if (narrowLoad.IsValid)
			return narrowLoad;
		// Here is a common situation. We want to optimize:
		//   %a = ...
		//   %b = and i32 %a, 2
		//   %c = srl i32 %b, 1
		//   brcond i32 %c ...
		// into
		//   %a = ...
		//   %b = and %a, 2
		//   %c = setcc eq %b, 0
		//   brcond %c ...
		// However when after the source operand of SRL is optimized into AND, the SRL
		// itself may not be optimized further. Look for it and add the BRCOND into
		// the worklist.
		// The also tends to happen for binary operations when SimplifyDemandedBits
		// is involved.
		// FIXME: This is unecessary if we process the DAG in topological order,
		// which we plan to do. This workaround can be removed once the DAG is
		// processed in topological order.
		if (n.HasOneUse)
		{
			var user = n.FirstUser;
			// Look pass the truncate.
			if ((user.mOpcode == ISD.TRUNCATE) && user.HasOneUse)
				user = user.FirstUser;
			if ((user.mOpcode == ISD.BRCOND) || (user.mOpcode == ISD.AND) || (user.mOpcode == ISD.OR) || (user.mOpcode == ISD.XOR))
				AddToWorklist(user);
		}
		// Try to transform this shift into a multiply-high if
		// it matches the appropriate pattern detected in combineShiftToMULH.
		let mulh = CombineShiftToMULH(n, loc, mDAG, mTLI);
		if (mulh.IsValid)
			return mulh;
		let avg = FoldShiftToAvg(n, loc);
		if (avg.IsValid)
			return avg;
		SDValue y = default;
		if (((type.ScalarBits % 2) == 0) && (n1c != null))
		{
			// Fold clmul(zext(x), zext(y)) >> (BW - 1 | BW) -> clmul(r|h)(x, y).
			int halfBW = type.ScalarBits / 2;
			if (SDMatch(n0, m_Clmul(m_ZExt(m_Value(ref x)), m_ZExt(m_Value(ref y)))) && (x.ScalarBits == halfBW) && (y.ScalarBits == halfBW))
			{
				if (n1c.ZExtValue == (uint64)(halfBW - 1))
					return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, mDAG.GetNode(ISD.CLMULR, loc, x.Type, x, y));
				if (n1c.ZExtValue == (uint64)halfBW)
					return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, mDAG.GetNode(ISD.CLMULH, loc, x.Type, x, y));
			}
		}
		// Fold bitreverse(clmul(bitreverse(x), bitreverse(y))) >> 1 ->
		// clmulh(x, y).
		if ((n1c != null) && (n1c.ZExtValue == 1) && SDMatch(n0, m_BitReverse(m_Clmul(m_BitReverse(m_Value(ref x)), m_BitReverse(m_Value(ref y))))))
			return mDAG.GetNode(ISD.CLMULH, loc, type, x, y);
		return default;
	}

	SDValue VisitFunnelShift(SDNode n)
	{
		let type = n.GetType(0);
		var n0 = n[0];
		var n1 = n[1];
		let n2 = n[2];
		let isFSHL = n.mOpcode == ISD.FSHL;
		int bitWidth = type.ScalarBits;
		SDLoc loc = n;
		// fold (fshl/fshr C0, C1, C2) -> C3
		let c = mDAG.FoldConstantArithmetic(n.mOpcode, loc, type, SDValue[?](n0, n1, n2));
		if (c.IsValid)
			return c;
		// fold (fshl N0, N1, 0) -> N0
		// fold (fshr N0, N1, 0) -> N1
		if (MathExtras.IsPowerOf2((uint32)bitWidth))
		{
			if (mDAG.MaskedValueIsZero(n2, APInt(n2.ScalarBits, (uint64)(bitWidth - 1))))
				return isFSHL ? n0 : n1;
		}
		bool IsUndefOrZero(SDValue v) => v.IsUndef || SDPattern.IsNullOrNullSplat(v, true);
		// TODO - support non-uniform vector shift amounts.
		let cst = SDPattern.IsConstOrConstSplat(n2);
		if (cst != null)
		{
			let shAmtTy = n2.Type;
			// fold (fsh* N0, N1, c) -> (fsh* N0, N1, c % BitWidth)
			if (cst.APIntValue.UGe((uint64)bitWidth))
			{
				let rotAmt = cst.APIntValue.URem((uint64)bitWidth);
				return mDAG.GetNode(n.mOpcode, loc, type, n0, n1, mDAG.GetConstant(rotAmt, loc, shAmtTy));
			}
			int shAmt = (int)cst.ZExtValue;
			if (shAmt == 0)
				return isFSHL ? n0 : n1;
			// fold fshl(undef_or_zero, N1, C) -> lshr(N1, BW-C)
			// fold fshr(undef_or_zero, N1, C) -> lshr(N1, C)
			// fold fshl(N0, undef_or_zero, C) -> shl(N0, C)
			// fold fshr(N0, undef_or_zero, C) -> shl(N0, BW-C)
			if (IsUndefOrZero(n0))
				return mDAG.GetNode(ISD.SRL, loc, type, n1, mDAG.GetConstant(isFSHL ? (uint64)(bitWidth - shAmt) : (uint64)shAmt, loc, shAmtTy));
			if (IsUndefOrZero(n1))
				return mDAG.GetNode(ISD.SHL, loc, type, n0, mDAG.GetConstant(isFSHL ? (uint64)shAmt : (uint64)(bitWidth - shAmt), loc, shAmtTy));
			// fold (fshl ld1, ld0, c) -> (ld0[ofs]) iff ld0 and ld1 are consecutive.
			// fold (fshr ld1, ld0, c) -> (ld0[ofs]) iff ld0 and ld1 are consecutive.
			// TODO - bigendian support once we have test coverage.
			// TODO - can we merge this with CombineConseutiveLoads/MatchLoadCombine?
			// TODO - permit LHS EXTLOAD if extensions are shifted out.
			if (((bitWidth % 8) == 0) && ((shAmt % 8) == 0) && !type.IsVector && !mDAG.mDataLayout.mBigEndian)
			{
				let lhs = n0.mNode as LoadSDNode;
				let rhs = n1.mNode as LoadSDNode;
				if ((lhs != null) && (rhs != null) && lhs.IsSimple && rhs.IsSimple && (lhs.AddressSpace == rhs.AddressSpace) &&
					(lhs.HasNUsesOfValue(1, 0) || rhs.HasNUsesOfValue(1, 0)) && SDPattern.IsNonExtLoad(rhs) && SDPattern.IsNonExtLoad(lhs))
				{
					if (mDAG.AreNonVolatileConsecutiveLoads(lhs, rhs, bitWidth / 8, 1))
					{
						SDLoc loc = rhs;
						uint64 ptrOff = isFSHL ? (uint64)(((bitWidth - shAmt) % bitWidth) / 8) : (uint64)(shAmt / 8);
						let newAlign = MathExtras.CommonAlignment(rhs.Align, ptrOff);
						int fast = 0;
						if (mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, type, rhs.AddressSpace, newAlign, rhs.mMMO.mFlags, out fast) && (fast != 0))
						{
							let newPtr = mDAG.GetMemBasePlusOffset(rhs.BasePtr, ptrOff, loc);
							AddToWorklist(newPtr.mNode);
							let load = mDAG.GetLoad(type, loc, rhs.Chain, newPtr, rhs.PointerInfo.WithOffset((int64)ptrOff), newAlign, rhs.mMMO.mFlags, rhs.AAInfo);
							mDAG.MakeEquivalentMemoryOrdering(lhs, load.GetValue(1));
							mDAG.MakeEquivalentMemoryOrdering(rhs, load.GetValue(1));
							return load;
						}
					}
				}
			}
		}
		// fold fshr(undef_or_zero, N1, N2) -> lshr(N1, N2)
		// fold fshl(N0, undef_or_zero, N2) -> shl(N0, N2)
		// iff We know the shift amount is in range.
		// TODO: when is it worth doing SUB(BW, N2) as well?
		if (MathExtras.IsPowerOf2((uint32)bitWidth))
		{
			let moduloBits = APInt(n2.ScalarBits, (uint64)(bitWidth - 1));
			if (IsUndefOrZero(n0) && !isFSHL && mDAG.MaskedValueIsZero(n2, ~moduloBits))
				return mDAG.GetNode(ISD.SRL, loc, type, n1, n2);
			if (IsUndefOrZero(n1) && isFSHL && mDAG.MaskedValueIsZero(n2, ~moduloBits))
				return mDAG.GetNode(ISD.SHL, loc, type, n0, n2);
		}
		// fold (fshl N0, N0, N2) -> (rotl N0, N2)
		// fold (fshr N0, N0, N2) -> (rotr N0, N2)
		// TODO: Investigate flipping this rotate if only one is legal.
		// If funnel shift is legal as well we might be better off avoiding
		// non-constant (BW - N2).
		int32 rotOpc = isFSHL ? ISD.ROTL : ISD.ROTR;
		if ((n0 == n1) && HasOperation(rotOpc, type))
			return mDAG.GetNode(rotOpc, loc, type, n0, n2);
		// Simplify, based on bits shifted out of N0/N1.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}

	SDValue VisitSHLSAT(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let v = mDAG.SimplifyShift(n0, n1);
		if (v.IsValid)
			return v;
		SDLoc loc = n;
		let type = n0.Type;
		// fold (*shlsat c1, c2) -> c1<<c2
		let c = mDAG.FoldConstantArithmetic(n.mOpcode, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.SHL, type))
		{
			// fold (sshlsat x, c) -> (shl x, c)
			if ((n.mOpcode == ISD.SSHLSAT) && (n1c != null) && n1c.APIntValue.ULt((uint64)mDAG.ComputeNumSignBits(n0)))
				return mDAG.GetNode(ISD.SHL, loc, type, n0, n1);
			// fold (ushlsat x, c) -> (shl x, c)
			if ((n.mOpcode == ISD.USHLSAT) && (n1c != null) && n1c.APIntValue.ULe((uint64)mDAG.ComputeKnownBits(n0).CountMinLeadingZeros))
				return mDAG.GetNode(ISD.SHL, loc, type, n0, n1);
		}
		return default;
	}

	/// Given a ABS node, detect the following patterns:
	/// (ABS (SUB (EXTEND a), (EXTEND b))).
	/// (TRUNC (ABS (SUB (EXTEND a), (EXTEND b)))).
	/// Generates UABD/SABD instruction.
	SDValue FoldABSToABD(SDNode n, SDLoc loc)
	{
		var n;
		let srcVT = n.GetType(0);
		if (n.mOpcode == ISD.TRUNCATE)
			n = n[0].mNode;
		let type = n.GetType(0);
		SDValue op0 = default;
		SDValue op1 = default;
		if (!SDMatch(n, m_Abs(m_Sub(m_Value(ref op0), m_Value(ref op1)))))
			return default;
		let absOp0 = n[0];
		int32 opc0 = op0.Opcode;
		// Check if the operands of the sub are (zero|sign)-extended, otherwise
		// fallback to ValueTracking.
		if ((opc0 != op1.Opcode) || ((opc0 != ISD.ZERO_EXTEND) && (opc0 != ISD.SIGN_EXTEND) && (opc0 != ISD.SIGN_EXTEND_INREG)))
		{
			// fold (abs (sub nsw x, y)) -> abds(x, y)
			// Don't fold this for unsupported types as we lose the NSW handling.
			if (HasOperation(ISD.ABDS, type) && mTLI.PreferABDSToABSWithNSW(type) &&
				(absOp0.mNode.mFlags.Has(.NoSignedWrap) || mDAG.WillNotOverflowSub(true, op0, op1)))
			{
				let abd = mDAG.GetNode(ISD.ABDS, loc, type, op0, op1);
				return mDAG.GetZExtOrTrunc(abd, loc, srcVT);
			}
			// fold (abs (sub x, y)) -> abdu(x, y)
			if (HasOperation(ISD.ABDU, type) && mDAG.SignBitIsZero(op0) && mDAG.SignBitIsZero(op1))
			{
				let abd = mDAG.GetNode(ISD.ABDU, loc, type, op0, op1);
				return mDAG.GetZExtOrTrunc(abd, loc, srcVT);
			}
			return default;
		}
		EVT vt0 = default;
		EVT vt1 = default;
		if (opc0 == ISD.SIGN_EXTEND_INREG)
		{
			vt0 = ((VTSDNode)op0[1].mNode).mVT;
			vt1 = ((VTSDNode)op1[1].mNode).mVT;
		}
		else
		{
			vt0 = op0[0].Type;
			vt1 = op1[0].Type;
		}
		int32 abdOpcode = (opc0 == ISD.ZERO_EXTEND) ? ISD.ABDU : ISD.ABDS;
		// fold abs(sext(x) - sext(y)) -> zext(abds(x, y))
		// fold abs(zext(x) - zext(y)) -> zext(abdu(x, y))
		let maxVT = vt0.BitsGT(vt1) ? vt0 : vt1;
		if (((vt0 == maxVT) || op0.mNode.HasOneUse) && ((vt1 == maxVT) || op1.mNode.HasOneUse) && (!mLegalTypes || HasOperation(abdOpcode, maxVT)))
		{
			var abd = mDAG.GetNode(abdOpcode, loc, maxVT, mDAG.GetNode(ISD.TRUNCATE, loc, maxVT, op0), mDAG.GetNode(ISD.TRUNCATE, loc, maxVT, op1));
			abd = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, abd);
			return mDAG.GetZExtOrTrunc(abd, loc, srcVT);
		}
		// fold abs(sext(x) - sext(y)) -> abds(sext(x), sext(y))
		// fold abs(zext(x) - zext(y)) -> abdu(zext(x), zext(y))
		if (!mLegalOperations || HasOperation(abdOpcode, type))
		{
			let abd = mDAG.GetNode(abdOpcode, loc, type, op0, op1);
			return mDAG.GetZExtOrTrunc(abd, loc, srcVT);
		}
		return default;
	}

	SDValue VisitABS(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (abs c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.ABS, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold (abs (abs x)) -> (abs x)
		if (n0.Opcode == ISD.ABS)
			return n0;
		// fold (abs x) -> x iff not-negative
		if (mDAG.SignBitIsZero(n0))
			return n0;
		let abd = FoldABSToABD(n, loc);
		if (abd.IsValid)
			return abd;
		// fold (abs (sign_extend_inreg x)) -> (zero_extend (abs (truncate x)))
		// iff zero_extend/truncate are free.
		if (n0.Opcode == ISD.SIGN_EXTEND_INREG)
		{
			let extVT = ((VTSDNode)n0[1].mNode).mVT;
			if (mTLI.IsTruncateFree(type, extVT) && mTLI.IsZExtFree(extVT, type) && mTLI.IsTypeDesirableForOp(ISD.ABS, extVT) && HasOperation(ISD.ABS, extVT))
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, mDAG.GetNode(ISD.ABS, loc, extVT, mDAG.GetNode(ISD.TRUNCATE, loc, extVT, n0[0])));
		}
		return default;
	}

	SDValue VisitBSWAP(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (bswap c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.BSWAP, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold (bswap (bswap x)) -> x
		if (n0.Opcode == ISD.BSWAP)
			return n0[0];
		// Canonicalize bswap(bitreverse(x)) -> bitreverse(bswap(x)). If bitreverse
		// isn't supported, it will be expanded to bswap followed by a manual reversal
		// of bits in each byte. By placing bswaps before bitreverse, we can remove
		// the two bswaps if the bitreverse gets expanded.
		if ((n0.Opcode == ISD.BITREVERSE) && n0.HasOneUse)
		{
			let bSwap = mDAG.GetNode(ISD.BSWAP, loc, type, n0[0]);
			return mDAG.GetNode(ISD.BITREVERSE, loc, type, bSwap);
		}
		// fold (bswap shl(x,c)) -> (zext(bswap(trunc(shl(x,sub(c,bw/2))))))
		// iff x >= bw/2 (i.e. lower half is known zero)
		int bw = type.ScalarBits;
		if ((bw >= 32) && (n0.Opcode == ISD.SHL) && n0.HasOneUse)
		{
			let shAmt = n0[1].mNode as ConstantSDNode;
			let halfVT = EVT.Integer(bw / 2);
			if ((shAmt != null) && shAmt.APIntValue.ULt((uint64)bw) && (shAmt.ZExtValue >= (uint64)(bw / 2)) && ((shAmt.ZExtValue % 16) == 0) &&
				mTLI.IsTypeLegal(halfVT) && mTLI.IsTruncateFree(type, halfVT) && (!mLegalOperations || HasOperation(ISD.BSWAP, halfVT)))
			{
				var res = n0[0];
				uint64 newShAmt = shAmt.ZExtValue - (uint64)(bw / 2);
				if (newShAmt != 0)
					res = mDAG.GetNode(ISD.SHL, loc, type, res, mDAG.GetShiftAmountConstant(newShAmt, type, loc));
				res = mDAG.GetZExtOrTrunc(res, loc, halfVT);
				res = mDAG.GetNode(ISD.BSWAP, loc, halfVT, res);
				return mDAG.GetZExtOrTrunc(res, loc, type);
			}
		}
		// Try to canonicalize bswap-of-logical-shift-by-8-bit-multiple as
		// inverse-shift-of-bswap:
		// bswap (X u<< C) --> (bswap X) u>> C
		// bswap (X u>> C) --> (bswap X) u<< C
		if (((n0.Opcode == ISD.SHL) || (n0.Opcode == ISD.SRL)) && n0.HasOneUse)
		{
			let shAmt = n0[1].mNode as ConstantSDNode;
			if ((shAmt != null) && shAmt.APIntValue.ULt((uint64)bw) && ((shAmt.ZExtValue % 8) == 0))
			{
				let newSwap = mDAG.GetNode(ISD.BSWAP, loc, type, n0[0]);
				int32 inverseShift = (n0.Opcode == ISD.SHL) ? ISD.SRL : ISD.SHL;
				return mDAG.GetNode(inverseShift, loc, type, newSwap, n0[1]);
			}
		}
		let v = FoldBitOrderCrossLogicOp(n, mDAG);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue VisitBITREVERSE(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (bitreverse c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.BITREVERSE, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold (bitreverse (bitreverse x)) -> x
		if (n0.Opcode == ISD.BITREVERSE)
			return n0[0];
		SDValue x = default;
		SDValue y = default;
		// fold (bitreverse (lshr (bitreverse x), y)) -> (shl x, y)
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.SHL, type)) && SDMatch(n0, m_Srl(m_BitReverse(m_Value(ref x)), m_Value(ref y))))
			return mDAG.GetNode(ISD.SHL, loc, type, x, y);
		// fold (bitreverse (shl (bitreverse x), y)) -> (lshr x, y)
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.SRL, type)) && SDMatch(n0, m_Shl(m_BitReverse(m_Value(ref x)), m_Value(ref y))))
			return mDAG.GetNode(ISD.SRL, loc, type, x, y);
		// fold bitreverse(clmul(bitreverse(x), bitreverse(y))) -> clmulr(x, y)
		if (SDMatch(n0, m_Clmul(m_BitReverse(m_Value(ref x)), m_BitReverse(m_Value(ref y)))))
			return mDAG.GetNode(ISD.CLMULR, loc, type, x, y);
		return default;
	}

	/// Fold (ctlz (xor x, (sra x, bitwidth-1))) -> (add (ctls x), 1).
	/// Fold (ctlz (or (shl (xor x, (sra x, bitwidth-1)), 1), 1) -> (ctls x)
	SDValue FoldCTLZToCTLS(SDValue src, SDLoc loc)
	{
		var src;
		let type = src.Type;
		let action = mTLI.GetTypeConversion(type, let actionType);
		if (((action != .Legal) && (action != .PromoteInteger)) || !mTLI.IsOperationLegalOrCustom(ISD.CTLS, actionType))
			return default;
		int bitWidth = type.ScalarBits;
		var needAdd = true;
		SDValue x = default;
		if (SDMatch(src, m_OneUse(m_Or(m_OneUse(m_Shl(m_Value(ref x), m_SpecificInt(1))), m_SpecificInt(1)))))
		{
			needAdd = false;
			src = x;
		}
		if (!SDMatch(src, m_OneUse(m_Xor(m_Value(ref x), m_OneUse(m_Sra(m_Deferred(ref x), m_SpecificInt((uint64)(bitWidth - 1))))))))
			return default;
		let res = mDAG.GetNode(ISD.CTLS, loc, type, x);
		if (!needAdd)
			return res;
		return mDAG.GetNode(ISD.ADD, loc, type, res, mDAG.GetConstant(1, loc, type));
	}

	SDValue VisitCTLZ(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (ctlz c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.CTLZ, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// If the value is known never to be zero, switch to the undef version.
		if (!mLegalOperations || mTLI.IsOperationLegal(ISD.CTLZ_ZERO_UNDEF, type))
		{
			if (mDAG.IsKnownNeverZero(n0))
				return mDAG.GetNode(ISD.CTLZ_ZERO_UNDEF, loc, type, n0);
		}
		let v = FoldCTLZToCTLS(n0, loc);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue VisitCTLZZEROUNDEF(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (ctlz_zero_undef c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.CTLZ_ZERO_UNDEF, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		let v = FoldCTLZToCTLS(n0, loc);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue VisitCTTZ(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (cttz c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.CTTZ, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// If the value is known never to be zero, switch to the undef version.
		if (!mLegalOperations || mTLI.IsOperationLegal(ISD.CTTZ_ZERO_UNDEF, type))
		{
			if (mDAG.IsKnownNeverZero(n0))
				return mDAG.GetNode(ISD.CTTZ_ZERO_UNDEF, loc, type, n0);
		}
		return default;
	}

	SDValue VisitCTTZZEROUNDEF(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (cttz_zero_undef c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.CTTZ_ZERO_UNDEF, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return default;
	}

	SDValue VisitCTPOP(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		int numBits = type.ScalarBits;
		SDLoc loc = n;
		// fold (ctpop c1) -> c2
		let c = mDAG.FoldConstantArithmetic(ISD.CTPOP, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// If the source is being shifted, but doesn't affect any active bits,
		// then we can call CTPOP on the shift source directly.
		if ((n0.Opcode == ISD.SRL) || (n0.Opcode == ISD.SHL))
		{
			let amtC = SDPattern.IsConstOrConstSplat(n0[1]);
			if (amtC != null)
			{
				let amt = amtC.APIntValue;
				if (amt.ULt((uint64)numBits))
				{
					let knownSrc = mDAG.ComputeKnownBits(n0[0]);
					if (((n0.Opcode == ISD.SRL) && amt.ULe((uint64)knownSrc.CountMinTrailingZeros)) || ((n0.Opcode == ISD.SHL) &&
						amt.ULe((uint64)knownSrc.CountMinLeadingZeros)))
						return mDAG.GetNode(ISD.CTPOP, loc, type, n0[0]);
				}
			}
		}
		// If the upper bits are known to be zero, then see if its profitable to
		// only count the lower bits.
		if (type.IsScalarInteger && (numBits > 8) && ((numBits & 1) == 0))
		{
			let halfVT = EVT.Integer(numBits / 2);
			if (HasOperation(ISD.CTPOP, halfVT) && mTLI.IsTypeDesirableForOp(ISD.CTPOP, halfVT) && mTLI.IsTruncateFree(n0, halfVT) && mTLI.IsZExtFree(halfVT, type))
			{
				let upperBits = APInt.HighBitsSet(numBits, numBits / 2);
				if (mDAG.MaskedValueIsZero(n0, upperBits))
				{
					let popCnt = mDAG.GetNode(ISD.CTPOP, loc, halfVT, mDAG.GetZExtOrTrunc(n0, loc, halfVT));
					return mDAG.GetZExtOrTrunc(popCnt, loc, type);
				}
			}
		}
		return default;
	}
}
