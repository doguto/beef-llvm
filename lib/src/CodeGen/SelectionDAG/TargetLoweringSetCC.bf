// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (comparisons)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// FIXME: Ideally, this would use ISD::isConstantSplatVector(), but that must
	/// work with truncating build vectors and vectors with elements of less than
	/// 8 bits.
	public bool IsConstTrueVal(SDValue n)
	{
		if (!n.IsValid)
			return false;
		int eltWidth = 0;
		APInt cVal = default;
		let cn = SDPattern.IsConstOrConstSplat(n, false, true);
		if (cn != null)
		{
			cVal = cn.APIntValue;
			eltWidth = n.Type.ScalarBits;
		}
		else
			return false;
		// If this is a truncating splat, truncate the splat value.
		// Otherwise, we may fail to match the expected values below.
		if (eltWidth < cVal.Width)
			cVal = cVal.Trunc(eltWidth);
		switch (GetBooleanContents(n.Type))
		{
		case BooleanContent.Undefined:
			return cVal[0];
		case BooleanContent.ZeroOrOne:
			return cVal.IsOne;
		case BooleanContent.ZeroOrNegativeOne:
			return cVal.IsAllOnes;
		}
		Runtime.FatalError("Invalid boolean contents");
	}

	public bool IsConstFalseVal(SDValue n)
	{
		var n;
		if (!n.IsValid)
			return false;
		var cn = n.mNode as ConstantSDNode;
		if (cn == null)
		{
			let bv = n.mNode as BuildVectorSDNode;
			if (bv == null)
				return false;
			// Only interested in constant splats, we don't care about undef
			// elements in identifying boolean constants and getConstantSplatNode
			// returns NULL if all ops are undef;
			cn = bv.GetConstantSplatNode();
			if (cn == null)
				return false;
		}
		if (GetBooleanContents(n.mNode.GetType(0)) == BooleanContent.Undefined)
			return !cn.APIntValue[0];
		return cn.IsZero;
	}

	public bool IsExtendedTrueVal(ConstantSDNode n, EVT type, bool sExt)
	{
		if (type == MVT.i1)
			return n.IsOne;
		let cnt = GetBooleanContents(type);
		switch (cnt)
		{
		case BooleanContent.ZeroOrOne:
			return (n.IsOne && !sExt) || (sExt && (n.GetType(0) != MVT.i1));
		case BooleanContent.Undefined, BooleanContent.ZeroOrNegativeOne:
			return n.IsAllOnes && sExt;
		}
		Runtime.FatalError("Unexpected enumeration.");
	}

	/// This helper function of SimplifySetCC tries to optimize the comparison when
	/// either operand of the SetCC node is a bitwise-and instruction.
	public SDValue FoldSetCCWithAnd(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, DAGCombinerInfo dci)
	{
		var n0;
		var n1;
		var cond;
		if ((n1.Opcode == ISD.AND) && (n0.Opcode != ISD.AND))
			Swap!(n0, n1);
		let dag = dci.mDAG;
		let opVT = n0.Type;
		if ((n0.Opcode != ISD.AND) || !opVT.IsInteger || ((cond != CondCode.SETEQ) && (cond != CondCode.SETNE)))
			return default;
		// (X & Y) != 0 --> zextOrTrunc(X & Y)
		// iff everything but LSB is known zero:
		if ((cond == CondCode.SETNE) && SDPattern.IsNullConstant(n1) &&
			((GetBooleanContents(opVT) == BooleanContent.Undefined) || (GetBooleanContents(opVT) == BooleanContent.ZeroOrOne)))
		{
			int numEltBits = opVT.ScalarBits;
			let upperBits = APInt.HighBitsSet(numEltBits, numEltBits - 1);
			if (dag.MaskedValueIsZero(n0, upperBits))
				return dag.GetBoolExtOrTrunc(n0, loc, type, opVT);
		}
		// Try to eliminate a power-of-2 mask constant by converting to a signbit
		// test in a narrow type that we can truncate to with no cost. Examples:
		// (i32 X & 32768) == 0 --> (trunc X to i16) >= 0
		// (i32 X & 32768) != 0 --> (trunc X to i16) < 0
		// TODO: This conservatively checks for type legality on the source and
		//       destination types. That may inhibit optimizations, but it also
		//       allows setcc->shift transforms that may be more beneficial.
		let andC = n0[1].mNode as ConstantSDNode;
		if ((andC != null) && SDPattern.IsNullConstant(n1) && andC.APIntValue.IsPowerOf2 && IsTypeLegal(opVT) && n0.HasOneUse)
		{
			let narrowVT = EVT.Integer(andC.APIntValue.ActiveBits);
			if (IsTruncateFree(opVT, narrowVT) && IsTypeLegal(narrowVT))
			{
				let trunc = dag.GetZExtOrTrunc(n0[0], loc, narrowVT);
				let zero = dag.GetConstant(0, loc, narrowVT);
				return dag.GetSetCC(loc, type, trunc, zero, (cond == CondCode.SETEQ) ? CondCode.SETGE : CondCode.SETLT);
			}
		}
		// Match these patterns in any of their permutations:
		// (X & Y) == Y
		// (X & Y) != Y
		SDValue x = default;
		SDValue y = default;
		if (n0[0] == n1)
		{
			x = n0[1];
			y = n0[0];
		}
		else if (n0[1] == n1)
		{
			x = n0[0];
			y = n0[1];
		}
		else
			return default;
		// TODO: We should invert (X & Y) eq/ne 0 -> (X & Y) ne/eq Y if
		// `isXAndYEqZeroPreferableToXAndYEqY` is false. This is a bit difficult as
		// its liable to create and infinite loop.
		let zero = dag.GetConstant(0, loc, opVT);
		if (IsXAndYEqZeroPreferableToXAndYEqY(cond, opVT) && dag.IsKnownToBeAPowerOfTwo(y))
		{
			// Simplify X & Y == Y to X & Y != 0 if Y has exactly one bit set.
			// Note that where Y is variable and is known to have at most one bit set
			// (for example, if it is Z & 1) we cannot do this; the expressions are not
			// equivalent when Y == 0.
			cond = cond.GetInverse(opVT);
			if (dci.IsBeforeLegalizeOps || IsCondCodeLegal(cond, n0.SimpleType))
				return dag.GetSetCC(loc, type, n0, zero, cond);
		}
		else if (n0.HasOneUse && HasAndNotCompare(y))
		{
			// If the target supports an 'and-not' or 'and-complement' logic operation,
			// try to use that to make a comparison operation more efficient.
			// But don't do this transform if the mask is a single bit because there are
			// more efficient ways to deal with that case (for example, 'bt' on x86 or
			// 'rlwinm' on PPC).
			// Bail out if the compare operand that we want to turn into a zero is
			// already a zero (otherwise, infinite loop).
			if (SDPattern.IsNullConstant(y))
				return default;
			// Transform this into: ~X & Y == 0.
			let notX = dag.GetNot(x, x, opVT);
			let newAnd = dag.GetNode(ISD.AND, n0, opVT, notX, y);
			return dag.GetSetCC(loc, type, newAnd, zero, cond);
		}
		return default;
	}

	/// This helper function of SimplifySetCC tries to optimize the comparison when
	/// either operand of the SetCC node is a bitwise-or instruction.
	/// For now, this just transforms (X | Y) ==/!= Y into X & ~Y ==/!= 0.
	public SDValue FoldSetCCWithOr(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, DAGCombinerInfo dci)
	{
		var n0;
		var n1;
		if ((n1.Opcode == ISD.OR) && (n0.Opcode != ISD.OR))
			Swap!(n0, n1);
		let dag = dci.mDAG;
		let opVT = n0.Type;
		if (!n0.HasOneUse || !opVT.IsInteger || ((cond != CondCode.SETEQ) && (cond != CondCode.SETNE)))
			return default;
		// (X | Y) == Y
		// (X | Y) != Y
		SDValue x = default;
		if ((n0.Opcode == ISD.OR) && ((n0[0] == n1) || (n0[1] == n1)) && HasAndNotCompare(x = (n0[1] == n1) ? n0[0] : n0[1]))
		{
			// If the target supports an 'and-not' or 'and-complement' logic operation,
			// try to use that to make a comparison operation more efficient.
			// Bail out if the compare operand that we want to turn into a zero is
			// already a zero (otherwise, infinite loop).
			if (SDPattern.IsNullConstant(n1))
				return default;
			// Transform this into: X & ~Y ==/!= 0.
			let notY = dag.GetNot(n1, n1, opVT);
			let newAnd = dag.GetNode(ISD.AND, n0, opVT, x, notY);
			return dag.GetSetCC(loc, type, newAnd, dag.GetConstant(0, loc, opVT), cond);
		}
		return default;
	}

	/// There are multiple IR patterns that could be checking whether certain
	/// truncation of a signed number would be lossy or not. The pattern which is
	/// best at IR level, may not lower optimally. Thus, we want to unfold it.
	/// We are looking for the following pattern: (KeptBits is a constant)
	///   (add %x, (1 << (KeptBits-1))) srccond (1 << KeptBits)
	/// KeptBits won't be bitwidth(x), that will be constant-folded to true/false.
	/// KeptBits also can't be 1, that would have been folded to  %x dstcond 0
	/// We will unfold it into the natural trunc+sext pattern:
	///   ((%x << C) a>> C) dstcond %x
	/// Where  C = bitwidth(x) - KeptBits  and  C u< bitwidth(x)
	public SDValue OptimizeSetCCOfSignedTruncationCheck(EVT sccvt, SDValue n0, SDValue n1, CondCode cond, DAGCombinerInfo dci, SDLoc loc)
	{
		var n1;
		// We must be comparing with a constant.
		ConstantSDNode c1 = null;
		if ((c1 = n1.mNode as ConstantSDNode) == null)
			return default;
		// N0 should be:  add %x, (1 << (KeptBits-1))
		if (n0.mNode.mOpcode != ISD.ADD)
			return default;
		// And we must be 'add'ing a constant.
		ConstantSDNode c01 = null;
		if ((c01 = n0.mNode[1].mNode as ConstantSDNode) == null)
			return default;
		let x = n0.mNode[0];
		let xvt = x.Type;
		// Validate constants ...
		var i1 = c1.APIntValue;
		CondCode newCond = default;
		if (cond == CondCode.SETULT)
			newCond = CondCode.SETEQ;
		else if (cond == CondCode.SETULE)
		{
			newCond = CondCode.SETEQ;
			// But need to 'canonicalize' the constant.
			i1 = i1 + 1;
		}
		else if (cond == CondCode.SETUGT)
		{
			newCond = CondCode.SETNE;
			// But need to 'canonicalize' the constant.
			i1 = i1 + 1;
		}
		else if (cond == CondCode.SETUGE)
			newCond = CondCode.SETNE;
		else
			return default;
		var i01 = c01.APIntValue;
		bool CheckConstants() => i1.UGt(i01) && i1.IsPowerOf2 && i01.IsPowerOf2;
		if (CheckConstants())
		{
			// Great, e.g. got  icmp ult i16 (add i16 %x, 128), 256
		}
		else
		{
			// What if we invert constants? (and the target predicate)
			i1.Negate();
			i01.Negate();
			newCond = newCond.GetInverse(xvt);
			if (!CheckConstants())
				return default;
			// Great, e.g. got  icmp uge i16 (add i16 %x, -128), -256
		}
		// They are power-of-two, so which bit is set?
		let keptBits = i1.LogBase2;
		let keptBitsMinusOne = i01.LogBase2;
		// Magic!
		if (keptBits != (keptBitsMinusOne + 1))
			return default;
		// We don't want to do this in every single case.
		let dag = dci.mDAG;
		if (!ShouldTransformSignedTruncationCheck(xvt, keptBits))
			return default;
		// Unfold into:  sext_inreg(%x) cond %x
		// Where 'cond' will be either 'eq' or 'ne'.
		let sExtInReg = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, xvt, x, dag.GetValueType(EVT.Integer(keptBits)));
		return dag.GetSetCC(loc, sccvt, sExtInReg, x, newCond);
	}

	/// (X & (C l>>/<< Y)) ==/!= 0  -->  ((X <</l>> Y) & C) ==/!= 0
	public SDValue OptimizeSetCCByHoistingAndByConstFromLogicalShift(EVT sccvt, SDValue n0, SDValue n1c, CondCode cond, DAGCombinerInfo dci, SDLoc loc)
	{
		int32 newShiftOpcode = 0;
		SDValue x = default;
		SDValue c = default;
		SDValue y = default;
		let dag = dci.mDAG;
		// Look for '(C l>>/<< Y)'.
		bool Match(SDValue v)
		{
			// The shift should be one-use.
			if (!v.HasOneUse)
				return false;
			int32 oldShiftOpcode = v.Opcode;
			switch (oldShiftOpcode)
			{
			case ISD.SHL:
				newShiftOpcode = ISD.SRL;
			case ISD.SRL:
				newShiftOpcode = ISD.SHL;
			default:
				return false;
			// must be a logical shift.
			}
			// We should be shifting a constant.
			// FIXME: best to use isConstantOrConstantVector().
			c = v[0];
			let cc = SDPattern.IsConstOrConstSplat(c, true, true);
			if (cc == null)
				return false;
			y = v[1];
			let xc = SDPattern.IsConstOrConstSplat(x, true, true);
			return ShouldProduceAndByConstByHoistingConstFromShiftsLHSOfAnd(x, xc, cc, y, oldShiftOpcode, newShiftOpcode, dag);
		}
		// LHS of comparison should be an one-use 'and'.
		if ((n0.Opcode != ISD.AND) || !n0.HasOneUse)
			return default;
		x = n0[0];
		var mask = n0[1];
		// 'and' is commutative!
		if (!Match(mask))
		{
			Swap!(x, mask);
			if (!Match(mask))
				return default;
		}
		let type = x.Type;
		// Produce:
		// ((X 'OppositeShiftOpcode' Y) & C) Cond 0
		let t0 = dag.GetNode(newShiftOpcode, loc, type, x, y);
		let t1 = dag.GetNode(ISD.AND, loc, type, t0, c);
		let t2 = dag.GetSetCC(loc, sccvt, t1, n1c, cond);
		return t2;
	}

	/// Try to fold an equality comparison with a {add/sub/xor} binary operation as
	/// the 1st operand (N0). Callers are expected to swap the N0/N1 parameters to
	/// handle the commuted versions of these patterns.
	public SDValue FoldSetCCWithBinOp(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, DAGCombinerInfo dci)
	{
		int32 bOpcode = n0.Opcode;
		// (X + Y) == X --> Y == 0
		// (X - Y) == X --> Y == 0
		// (X ^ Y) == X --> Y == 0
		let dag = dci.mDAG;
		let opVT = n0.Type;
		let x = n0[0];
		let y = n0[1];
		if (x == n1)
			return dag.GetSetCC(loc, type, y, dag.GetConstant(0, loc, opVT), cond);
		if (y != n1)
			return default;
		// (X + Y) == Y --> X == 0
		// (X ^ Y) == Y --> X == 0
		if ((bOpcode == ISD.ADD) || (bOpcode == ISD.XOR))
			return dag.GetSetCC(loc, type, x, dag.GetConstant(0, loc, opVT), cond);
		// The shift would not be valid if the operands are boolean (i1).
		if (!n0.HasOneUse || (opVT.ScalarBits == 1))
			return default;
		// (X - Y) == Y --> X == Y << 1
		let one = dag.GetShiftAmountConstant(1, opVT, loc);
		let yShl1 = dag.GetNode(ISD.SHL, loc, n1.Type, y, one);
		if (!dci.mIsCalledByLegalizer)
			dci.AddToWorklist(yShl1.mNode);
		return dag.GetSetCC(loc, type, x, yShl1, cond);
	}

	public static SDValue SimplifySetCCWithCTPOP(TargetLowering tli, EVT type, SDValue n0, APInt c1, CondCode cond, SDLoc loc, SelectionDAG dag)
	{
		// Look through truncs that don't change the value of a ctpop.
		// FIXME: Add vector support? Need to be careful with setcc result type below.
		var ctpop = n0;
		if ((n0.Opcode == ISD.TRUNCATE) && n0.HasOneUse && !type.IsVector && (n0.ScalarBits > MathExtras.Log2((uint32)n0[0].ScalarBits)))
			ctpop = n0[0];
		if ((ctpop.Opcode != ISD.CTPOP) || !ctpop.HasOneUse)
			return default;
		let ctvt = ctpop.Type;
		let ctOp = ctpop[0];
		// Expand a power-of-2-or-zero comparison based on ctpop:
		// (ctpop x) u< 2 -> (x & x-1) == 0
		// (ctpop x) u> 1 -> (x & x-1) != 0
		if ((cond == CondCode.SETULT) || (cond == CondCode.SETUGT))
		{
			// Keep the CTPOP if it is a cheap vector op.
			if (ctvt.IsVector && tli.IsCtpopFast(ctvt))
				return default;
			let costLimit = tli.GetCustomCtpopCost(ctvt, cond);
			if (c1.UGt((uint64)(costLimit + ((cond == CondCode.SETULT) ? 1 : 0))))
				return default;
			if ((c1 == 0) && (cond == CondCode.SETULT))
				return default;
			// This is handled elsewhere.
			int passes = (int)(c1.LimitedValue() - ((cond == CondCode.SETULT) ? 1 : 0));
			let negOne = dag.GetAllOnesConstant(loc, ctvt);
			var result = ctOp;
			for (int i < passes)
			{
				let add = dag.GetNode(ISD.ADD, loc, ctvt, result, negOne);
				result = dag.GetNode(ISD.AND, loc, ctvt, result, add);
			}
			let cc = (cond == CondCode.SETULT) ? CondCode.SETEQ : CondCode.SETNE;
			return dag.GetSetCC(loc, type, result, dag.GetConstant(0, loc, ctvt), cc);
		}
		// Expand a power-of-2 comparison based on ctpop
		if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && (c1 == 1))
		{
			// Keep the CTPOP if it is cheap.
			if (tli.IsCtpopFast(ctvt))
				return default;
			let zero = dag.GetConstant(0, loc, ctvt);
			let negOne = dag.GetAllOnesConstant(loc, ctvt);
			let add = dag.GetNode(ISD.ADD, loc, ctvt, ctOp, negOne);
			// Its not uncommon for known-never-zero X to exist in (ctpop X) eq/ne 1, so
			// check before emitting a potentially unnecessary op.
			if (dag.IsKnownNeverZero(ctOp))
			{
				// (ctpop x) == 1 --> (x & x-1) == 0
				// (ctpop x) != 1 --> (x & x-1) != 0
				let and = dag.GetNode(ISD.AND, loc, ctvt, ctOp, add);
				let rhs = dag.GetSetCC(loc, type, and, zero, cond);
				return rhs;
			}
			// (ctpop x) == 1 --> (x ^ x-1) >  x-1
			// (ctpop x) != 1 --> (x ^ x-1) <= x-1
			let xor = dag.GetNode(ISD.XOR, loc, ctvt, ctOp, add);
			let cmpCond = (cond == CondCode.SETEQ) ? CondCode.SETUGT : CondCode.SETULE;
			return dag.GetSetCC(loc, type, xor, add, cmpCond);
		}
		return default;
	}

	public static SDValue FoldSetCCWithRotate(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, SelectionDAG dag)
	{
		if ((cond != CondCode.SETEQ) && (cond != CondCode.SETNE))
			return default;
		let c1 = SDPattern.IsConstOrConstSplat(n1, true);
		if ((c1 == null) || !(c1.IsZero || c1.IsAllOnes))
			return default;
		SDValue GetRotateSource(SDValue x)
		{
			if ((x.Opcode == ISD.ROTL) || (x.Opcode == ISD.ROTR))
				return x[0];
			return default;
		}
		// Peek through a rotated value compared against 0 or -1:
		// (rot X, Y) == 0/-1 --> X == 0/-1
		// (rot X, Y) != 0/-1 --> X != 0/-1
		let r = GetRotateSource(n0);
		if (r.IsValid)
			return dag.GetSetCC(loc, type, r, n1, cond);
		// Peek through an 'or' of a rotated value compared against 0:
		// or (rot X, Y), Z ==/!= 0 --> (or X, Z) ==/!= 0
		// or Z, (rot X, Y) ==/!= 0 --> (or X, Z) ==/!= 0
		// TODO: Add the 'and' with -1 sibling.
		// TODO: Recurse through a series of 'or' ops to find the rotate.
		let opVT = n0.Type;
		if (n0.HasOneUse && (n0.Opcode == ISD.OR) && c1.IsZero)
		{
			let r = GetRotateSource(n0[0]);
			if (r.IsValid)
			{
				let newOr = dag.GetNode(ISD.OR, loc, opVT, r, n0[1]);
				return dag.GetSetCC(loc, type, newOr, n1, cond);
			}
			let r = GetRotateSource(n0[1]);
			if (r.IsValid)
			{
				let newOr = dag.GetNode(ISD.OR, loc, opVT, r, n0[0]);
				return dag.GetSetCC(loc, type, newOr, n1, cond);
			}
		}
		return default;
	}

	public static SDValue FoldSetCCWithFunnelShift(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, SelectionDAG dag)
	{
		// If we are testing for all-bits-clear, we might be able to do that with
		// less shifting since bit-order does not matter.
		if ((cond != CondCode.SETEQ) && (cond != CondCode.SETNE))
			return default;
		let c1 = SDPattern.IsConstOrConstSplat(n1, true);
		if ((c1 == null) || !c1.IsZero)
			return default;
		if (!n0.HasOneUse || ((n0.Opcode != ISD.FSHL) && (n0.Opcode != ISD.FSHR)))
			return default;
		int bitWidth = n0.ScalarBits;
		let shAmtC = SDPattern.IsConstOrConstSplat(n0[2]);
		if (shAmtC == null)
			return default;
		var shAmt = shAmtC.APIntValue.URem((uint64)bitWidth);
		if (shAmt == 0)
			return default;
		// Canonicalize fshr as fshl to reduce pattern-matching.
		if (n0.Opcode == ISD.FSHR)
			shAmt = (uint64)bitWidth - shAmt;
		// Match an 'or' with a specific operand 'Other' in either commuted variant.
		SDValue x = default;
		SDValue y = default;
		bool MatchOr(SDValue or, SDValue other)
		{
			if ((or.Opcode != ISD.OR) || !or.HasOneUse)
				return false;
			if (or[0] == other)
			{
				x = or[0];
				y = or[1];
				return true;
			}
			if (or[1] == other)
			{
				x = or[1];
				y = or[0];
				return true;
			}
			return false;
		}
		let opVT = n0.Type;
		let shAmtVT = n0[2].Type;
		let f0 = n0[0];
		let f1 = n0[1];
		if (MatchOr(f0, f1))
		{
			// fshl (or X, Y), X, C ==/!= 0 --> or (shl Y, C), X ==/!= 0
			let newShAmt = dag.GetConstant(shAmt, loc, shAmtVT);
			let shift = dag.GetNode(ISD.SHL, loc, opVT, y, newShAmt);
			let newOr = dag.GetNode(ISD.OR, loc, opVT, shift, x);
			return dag.GetSetCC(loc, type, newOr, n1, cond);
		}
		if (MatchOr(f1, f0))
		{
			// fshl X, (or X, Y), C ==/!= 0 --> or (srl Y, BW-C), X ==/!= 0
			let newShAmt = dag.GetConstant((uint64)bitWidth - shAmt, loc, shAmtVT);
			let shift = dag.GetNode(ISD.SRL, loc, opVT, y, newShAmt);
			let newOr = dag.GetNode(ISD.OR, loc, opVT, shift, x);
			return dag.GetSetCC(loc, type, newOr, n1, cond);
		}
		return default;
	}

	/// Try to simplify a setcc built with the specified operands and cc. If it is
	/// unable to simplify it, return a null SDValue.
	public SDValue SimplifySetCC(EVT type, SDValue n0, SDValue n1, CondCode cond, bool foldBooleans, DAGCombinerInfo dci, SDLoc loc)
	{
		var n0;
		var n1;
		var cond;
		let dag = dci.mDAG;
		let layout = dag.mDataLayout;
		let opVT = n0.Type;
		let attr = dag.mMF.mSource.mAttributes;
		// Constant fold or commute setcc.
		let fold = dag.FoldSetCC(type, n0, n1, cond, loc);
		if (fold.IsValid)
			return fold;
		let n0ConstOrSplat = SDPattern.IsConstOrConstSplat(n0, false, true) != null;
		let n1ConstOrSplat = SDPattern.IsConstOrConstSplat(n1, false, true) != null;
		// Canonicalize toward having the constant on the RHS.
		// TODO: Handle non-splat vector constants. All undef causes trouble.
		// FIXME: We can't yet fold constant scalable vector splats, so avoid an
		// infinite loop here when we encounter one.
		let swappedCC = cond.Swapped;
		if (n0ConstOrSplat && !n1ConstOrSplat && (dci.IsBeforeLegalizeOps || IsCondCodeLegal(swappedCC, n0.SimpleType)))
			return dag.GetSetCC(loc, type, n1, n0, swappedCC);
		// If we have a subtract with the same 2 non-constant operands as this setcc
		// -- but in reverse order -- then try to commute the operands of this setcc
		// to match. A matching pair of setcc (cmp) and sub may be combined into 1
		// instruction on some targets.
		if (!n0ConstOrSplat && !n1ConstOrSplat && (dci.IsBeforeLegalizeOps || IsCondCodeLegal(swappedCC, n0.SimpleType)) &&
			dag.DoesNodeExist(ISD.SUB, dag.GetVTList(opVT), SDValue[?](n1, n0)) && !dag.DoesNodeExist(ISD.SUB, dag.GetVTList(opVT), SDValue[?](n0, n1)))
			return dag.GetSetCC(loc, type, n1, n0, swappedCC);
		let v = FoldSetCCWithRotate(type, n0, n1, cond, loc, dag);
		if (v.IsValid)
			return v;
		let v = FoldSetCCWithFunnelShift(type, n0, n1, cond, loc, dag);
		if (v.IsValid)
			return v;
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if (n1c != null)
		{
			let c1 = n1c.APIntValue;
			// Optimize some CTPOP cases.
			let v = SimplifySetCCWithCTPOP(this, type, n0, c1, cond, loc, dag);
			if (v.IsValid)
				return v;
			// For equality to 0 of a no-wrap multiply, decompose and test each op:
			// X * Y == 0 --> (X == 0) || (Y == 0)
			// X * Y != 0 --> (X != 0) && (Y != 0)
			// TODO: This bails out if minsize is set, but if the target doesn't have a
			//       single instruction multiply for this type, it would likely be
			//       smaller to decompose.
			if (c1.IsZero && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && (n0.Opcode == ISD.MUL) && n0.HasOneUse &&
				(n0.mNode.mFlags.Has(.NoUnsignedWrap) || n0.mNode.mFlags.Has(.NoSignedWrap)) && !attr.HasFn(.MinSize))
			{
				let isXZero = dag.GetSetCC(loc, type, n0[0], n1, cond);
				let isYZero = dag.GetSetCC(loc, type, n0[1], n1, cond);
				int32 logicOp = (cond == CondCode.SETEQ) ? ISD.OR : ISD.AND;
				return dag.GetNode(logicOp, loc, type, isXZero, isYZero);
			}
			// If the LHS is '(srl (ctlz x), 5)', the RHS is 0/1, and this is an
			// equality comparison, then we're just comparing whether X itself is
			// zero.
			if ((n0.Opcode == ISD.SRL) && (c1.IsZero || c1.IsOne) && (n0[0].Opcode == ISD.CTLZ) && MathExtras.IsPowerOf2((uint64)n0.ScalarBits))
			{
				let shAmt = SDPattern.IsConstOrConstSplat(n0[1]);
				if (shAmt != null)
				{
					if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && (shAmt.APIntValue == ((uint64)MathExtras.Log2((uint32)n0.ScalarBits))))
					{
						if ((c1 == 0) == (cond == CondCode.SETEQ))
						{
							// (srl (ctlz x), 5) == 0  -> X != 0
							// (srl (ctlz x), 5) != 1  -> X != 0
							cond = CondCode.SETNE;
						}
						else
						{
							// (srl (ctlz x), 5) != 0  -> X == 0
							// (srl (ctlz x), 5) == 1  -> X == 0
							cond = CondCode.SETEQ;
						}
						let zero = dag.GetConstant(0, loc, n0.Type);
						return dag.GetSetCC(loc, type, n0[0][0], zero, cond);
					}
				}
			}
		}
		// FIXME: Support vectors.
		if (let n1c = n1.mNode as ConstantSDNode)
		{
			let c1 = n1c.APIntValue;
			// (zext x) == C --> x == (trunc C)
			// (sext x) == C --> x == (trunc C)
			if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && dci.IsBeforeLegalize && n0.mNode.HasOneUse)
			{
				int minBits = n0.Bits;
				SDValue preExt = default;
				var signed = false;
				if (n0.mNode.mOpcode == ISD.ZERO_EXTEND)
				{
					// ZExt
					minBits = n0.mNode[0].Bits;
					preExt = n0.mNode[0];
				}
				else if (n0.mNode.mOpcode == ISD.AND)
				{
					// DAGCombine turns costly ZExts into ANDs
					if (let c = n0.mNode[1].mNode as ConstantSDNode)
					{
						if ((c.APIntValue + 1).IsPowerOf2)
						{
							minBits = c.APIntValue.CountTrailingOnes();
							preExt = n0.mNode[0];
						}
					}
				}
				else if (n0.mNode.mOpcode == ISD.SIGN_EXTEND)
				{
					// SExt
					minBits = n0.mNode[0].Bits;
					preExt = n0.mNode[0];
					signed = true;
				}
				else if (let ln0 = n0.mNode as LoadSDNode)
				{
					// ZEXTLOAD / SEXTLOAD
					if (ln0.ExtensionType == LoadExtType.ZExtLoad)
					{
						minBits = ln0.mMemoryVT.Bits;
						preExt = n0;
					}
					else if (ln0.ExtensionType == LoadExtType.SExtLoad)
					{
						signed = true;
						minBits = ln0.mMemoryVT.Bits;
						preExt = n0;
					}
				}
				// Figure out how many bits we need to preserve this constant.
				int reqdBits = signed ? c1.SignificantBits : c1.ActiveBits;
				// Make sure we're not losing bits from the constant.
				if ((minBits > 0) && (minBits < c1.Width) && (minBits >= reqdBits))
				{
					let minVT = EVT.Integer(minBits);
					if (IsTypeDesirableForOp(ISD.SETCC, minVT))
					{
						// Will get folded away.
						let trunc = dag.GetNode(ISD.TRUNCATE, loc, minVT, preExt);
						if ((minBits == 1) && (c1 == 1))
							return dag.GetSetCC(loc, type, trunc, dag.GetConstant(0, loc, MVT.i1), (cond == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ);
						let c = dag.GetConstant(c1.Trunc(minBits), loc, minVT);
						return dag.GetSetCC(loc, type, trunc, c, cond);
					}
					// If truncating the setcc operands is not desirable, we can still
					// simplify the expression in some cases:
					// setcc ([sz]ext (setcc x, y, cc)), 0, setne) -> setcc (x, y, cc)
					// setcc ([sz]ext (setcc x, y, cc)), 0, seteq) -> setcc (x, y, inv(cc))
					// setcc (zext (setcc x, y, cc)), 1, setne) -> setcc (x, y, inv(cc))
					// setcc (zext (setcc x, y, cc)), 1, seteq) -> setcc (x, y, cc)
					// setcc (sext (setcc x, y, cc)), -1, setne) -> setcc (x, y, inv(cc))
					// setcc (sext (setcc x, y, cc)), -1, seteq) -> setcc (x, y, cc)
					let topSetCC = n0.mNode[0];
					int32 n0Opc = n0.mNode.mOpcode;
					let sExt = n0Opc == ISD.SIGN_EXTEND;
					if ((topSetCC.Type == MVT.i1) && (type == MVT.i1) && (topSetCC.Opcode == ISD.SETCC) && ((n0Opc == ISD.ZERO_EXTEND) || (n0Opc == ISD.SIGN_EXTEND)) &&
						(IsConstFalseVal(n1) || IsExtendedTrueVal(n1c, n0.mNode.GetType(0), sExt)))
					{
						let inverse = (n1c.IsZero && (cond == CondCode.SETEQ)) || (!n1c.IsZero && (cond == CondCode.SETNE));
						if (!inverse)
							return topSetCC;
						let invCond = ((CondCodeSDNode)topSetCC[2].mNode).mCondition.GetInverse(topSetCC[0].Type);
						return dag.GetSetCC(loc, type, topSetCC[0], topSetCC[1], invCond);
					}
				}
			}
			// If the LHS is '(and load, const)', the RHS is 0, the test is for
			// equality or unsigned, and all 1 bits of the const are in the same
			// partial word, see if we can shorten the load.
			if (dci.IsBeforeLegalize && !cond.IsSignedInt && (n0.Opcode == ISD.AND) && (c1 == 0) && n0.mNode.HasOneUse && (n0[0].mNode is LoadSDNode) &&
				n0[0].mNode.HasOneUse && (n0[1].mNode is ConstantSDNode))
			{
				let lod = (LoadSDNode)n0[0].mNode;
				APInt bestMask = default;
				int bestWidth = 0;
				int bestOffset = 0;
				if (lod.IsSimple && lod.IsUnindexed && (lod.mMemoryVT.IsByteSized || IsPaddedAtMostSignificantBitsWhenStored(lod.mMemoryVT)))
				{
					int memWidth = lod.mMemoryVT.StoreSizeInBits;
					int origWidth = n0.Bits;
					let maskWidth = origWidth;
					// We can narrow (e.g.) 16-bit extending loads on 32-bit target to
					// 8 bits, but have to be careful...
					if (lod.ExtensionType != LoadExtType.NonExtLoad)
						origWidth = lod.mMemoryVT.Bits;
					let mask = n0.GetConstantOperandAPInt(1);
					// Only consider power-of-2 widths (and at least one byte) as candiates
					// for the narrowed load.
					for (int width = 8; width < origWidth; width *= 2)
					{
						let newVT = EVT.Integer(width);
						var newMask = APInt.LowBitsSet(maskWidth, width);
						// Avoid accessing any padding here for now (we could use memWidth
						// instead of origWidth here otherwise).
						int maxOffset = origWidth - width;
						for (int offset = 0; offset <= maxOffset; offset += 8)
						{
							if (mask.IsSubsetOf(newMask))
							{
								int ptrOffset = !layout.mBigEndian ? offset : ((memWidth - width) - offset);
								int isFast;
								let newAlign = MathExtras.CommonAlignment(lod.Align, (uint64)(ptrOffset / 8));
								if (ShouldReduceLoadWidth(lod, LoadExtType.NonExtLoad, newVT, ptrOffset / 8) &&
									AllowsMemoryAccess(dag.mContext, layout, newVT, lod.AddressSpace, newAlign, lod.mMMO.mFlags, out isFast) && (isFast != 0))
								{
									bestOffset = ptrOffset / 8;
									bestMask = mask.LShr(offset);
									bestWidth = width;
									break;
								}
							}
							newMask <<= 8;
						}
						if (bestWidth != 0)
							break;
					}
				}
				if (bestWidth != 0)
				{
					let newVT = EVT.Integer(bestWidth);
					var ptr = lod.BasePtr;
					if (bestOffset != 0)
						ptr = dag.GetObjectPtrOffset(loc, ptr, (uint64)bestOffset);
					let newLoad = dag.GetLoad(newVT, loc, lod.Chain, ptr, lod.PointerInfo.WithOffset(bestOffset), lod.BaseAlign);
					let and = dag.GetNode(ISD.AND, loc, newVT, newLoad, dag.GetConstant(bestMask.Trunc(bestWidth), loc, newVT));
					return dag.GetSetCC(loc, type, and, dag.GetConstant(0, loc, newVT), cond);
				}
			}
			// If the LHS is a ZERO_EXTEND, perform the comparison on the input.
			if (n0.Opcode == ISD.ZERO_EXTEND)
			{
				int inSize = n0[0].Bits;
				// If the comparison constant has bits in the upper part, the
				// zero-extended value could never match.
				if (c1.Intersects(APInt.HighBitsSet(c1.Width, c1.Width - inSize)))
				{
					switch (cond)
					{
					case CondCode.SETUGT, CondCode.SETUGE, CondCode.SETEQ:
						return dag.GetConstant(0, loc, type);
					case CondCode.SETULT, CondCode.SETULE, CondCode.SETNE:
						return dag.GetConstant(1, loc, type);
					case CondCode.SETGT, CondCode.SETGE:
						return dag.GetConstant(c1.IsNegative ? 1 : 0, loc, type);
					case CondCode.SETLT, CondCode.SETLE:
						return dag.GetConstant(c1.IsNegative == false ? 1 : 0, loc, type);
					default:
						break;
					}
				}
				// Otherwise, we can perform the comparison with the low bits.
				switch (cond)
				{
				case CondCode.SETEQ, CondCode.SETNE, CondCode.SETUGT, CondCode.SETUGE, CondCode.SETULT, CondCode.SETULE:
					let newVT = n0[0].Type;
					// FIXME: Should use isNarrowingProfitable.
					if (dci.IsBeforeLegalizeOps || (IsOperationLegal(ISD.SETCC, newVT) && IsCondCodeLegal(cond, newVT.Simple) && IsTypeDesirableForOp(ISD.SETCC, newVT)))
					{
						let newSetCCVT = GetSetCCResultType(layout, newVT);
						let newConst = dag.GetConstant(c1.Trunc(inSize), loc, newVT);
						let newSetCC = dag.GetSetCC(loc, newSetCCVT, n0[0], newConst, cond);
						return dag.GetBoolExtOrTrunc(newSetCC, loc, type, n0.Type);
					}
				default:
					break;
				// todo, be more careful with signed comparisons
				}
			}
			else if ((n0.Opcode == ISD.SIGN_EXTEND_INREG) && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) &&
				!IsSExtCheaperThanZExt(((VTSDNode)n0[1].mNode).mVT, opVT))
			{
				let extSrcTy = ((VTSDNode)n0[1].mNode).mVT;
				int extSrcTyBits = extSrcTy.Bits;
				let extDstTy = n0.Type;
				int extDstTyBits = extDstTy.Bits;
				// If the constant doesn't fit into the number of bits for the source of
				// the sign extension, it is impossible for both sides to be equal.
				if (c1.SignificantBits > extSrcTyBits)
					return dag.GetBoolConstant(cond == CondCode.SETNE, loc, type, opVT);
				let imm = APInt.LowBitsSet(extDstTyBits, extSrcTyBits);
				let zextOp = dag.GetNode(ISD.AND, loc, extDstTy, n0[0], dag.GetConstant(imm, loc, extDstTy));
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(zextOp.mNode);
				// Otherwise, make this a use of a zext.
				return dag.GetSetCC(loc, type, zextOp, dag.GetConstant(c1 & imm, loc, extDstTy), cond);
			}
			else if ((n1c.IsZero || n1c.IsOne) && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)))
			{
				// SETCC (X), [0|1], [EQ|NE]  -> X if X is known 0/1. i1 types are
				// excluded as they are handled below whilst checking for foldBooleans.
				if (((n0.Opcode == ISD.SETCC) || (type.Scalar != MVT.i1)) && IsTypeLegal(type) && type.BitsLE(n0.Type) &&
					((n0.Type == MVT.i1) || (GetBooleanContents(n0.Type) == BooleanContent.ZeroOrOne)) && dag.MaskedValueIsZero(n0, APInt.BitsSetFrom(n0.Bits, 1)))
				{
					let trueWhenTrue = (cond == CondCode.SETEQ) != !n1c.IsOne;
					if (trueWhenTrue)
						return dag.GetNode(ISD.TRUNCATE, loc, type, n0);
					// Invert the condition.
					if (n0.Opcode == ISD.SETCC)
					{
						var cc = ((CondCodeSDNode)n0[2].mNode).mCondition;
						cc = cc.GetInverse(n0[0].Type);
						if (dci.IsBeforeLegalizeOps || IsCondCodeLegal(cc, n0[0].SimpleType))
							return dag.GetSetCC(loc, type, n0[0], n0[1], cc);
					}
				}
				if (((n0.Opcode == ISD.XOR) || ((n0.Opcode == ISD.AND) && (n0[0].Opcode == ISD.XOR) && (n0[1] == n0[0][1]))) && SDPattern.IsOneConstant(n0[1]))
				{
					// If this is (X^1) == 0/1, swap the RHS and eliminate the xor.  We
					// can only do this if the top bits are known zero.
					int bitWidth = n0.Bits;
					if (dag.MaskedValueIsZero(n0, APInt.HighBitsSet(bitWidth, bitWidth - 1)))
					{
						// Okay, get the un-inverted input value.
						SDValue val = default;
						if (n0.Opcode == ISD.XOR)
							val = n0[0];
						else
						{
							// ((X^1)&1)^1 -> X & 1
							val = dag.GetNode(ISD.AND, loc, n0.Type, n0[0][0], n0[1]);
						}
						return dag.GetSetCC(loc, type, val, n1, (cond == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ);
					}
				}
				else if (n1c.IsOne)
				{
					var op0 = n0;
					if (op0.Opcode == ISD.TRUNCATE)
						op0 = op0[0];
					if ((op0.Opcode == ISD.XOR) && (op0[0].Opcode == ISD.SETCC) && (op0[1].Opcode == ISD.SETCC))
					{
						let xorLHS = op0[0];
						let xorRHS = op0[1];
						// Ensure that the input setccs return an i1 type or 0/1 value.
						if ((op0.Type == MVT.i1) || ((GetBooleanContents(xorLHS[0].Type) == BooleanContent.ZeroOrOne) &&
							(GetBooleanContents(xorRHS[0].Type) == BooleanContent.ZeroOrOne)))
						{
							// (xor (setcc), (setcc)) == / != 1 -> (setcc) != / == (setcc)
							cond = (cond == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ;
							return dag.GetSetCC(loc, type, xorLHS, xorRHS, cond);
						}
					}
					if ((op0.Opcode == ISD.AND) && SDPattern.IsOneConstant(op0[1]))
					{
						// If this is (X&1) == / != 1, normalize it to (X&1) != / == 0.
						if (op0.Type.BitsGT(type))
							op0 = dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.TRUNCATE, loc, type, op0[0]), dag.GetConstant(1, loc, type));
						else if (op0.Type.BitsLT(type))
							op0 = dag.GetNode(ISD.AND, loc, type, dag.GetNode(ISD.ANY_EXTEND, loc, type, op0[0]), dag.GetConstant(1, loc, type));
						return dag.GetSetCC(loc, type, op0, dag.GetConstant(0, loc, op0.Type), (cond == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ);
					}
					if ((op0.Opcode == ISD.AssertZext) && (((VTSDNode)op0[1].mNode).mVT == MVT.i1))
						return dag.GetSetCC(loc, type, op0, dag.GetConstant(0, loc, op0.Type), (cond == CondCode.SETEQ) ? CondCode.SETNE : CondCode.SETEQ);
				}
			}
			// Given:
			//   icmp eq/ne (urem %x, %y), 0
			// Iff %x has 0 or 1 bits set, and %y has at least 2 bits set, omit 'urem':
			//   icmp eq/ne %x, 0
			if ((n0.Opcode == ISD.UREM) && n1c.IsZero && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)))
			{
				let xKnown = dag.ComputeKnownBits(n0[0]);
				let yKnown = dag.ComputeKnownBits(n0[1]);
				if ((xKnown.CountMaxPopulation == 1) && (yKnown.CountMinPopulation >= 2))
					return dag.GetSetCC(loc, type, n0[0], n1, cond);
			}
			// Fold set_cc seteq (ashr X, BW-1), -1 -> set_cc setlt X, 0
			//  and set_cc setne (ashr X, BW-1), -1 -> set_cc setge X, 0
			if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && (n0.Opcode == ISD.SRA) && (n0[1].mNode is ConstantSDNode) &&
				(n0.GetConstantOperandAPInt(1) == (uint64)(opVT.ScalarBits - 1)) && n1c.IsAllOnes)
				return dag.GetSetCC(loc, type, n0[0], dag.GetConstant(0, loc, opVT), (cond == CondCode.SETEQ) ? CondCode.SETLT : CondCode.SETGE);
			// fold (setcc (trunc x) c) -> (setcc x c)
			if ((n0.Opcode == ISD.TRUNCATE) && ((n0.mNode.mFlags.Has(.NoUnsignedWrap) && !cond.IsSignedInt) || (n0.mNode.mFlags.Has(.NoSignedWrap) &&
				!cond.IsUnsignedInt)) && IsTypeDesirableForOp(ISD.SETCC, n0[0].Type))
			{
				let newVT = n0[0].Type;
				let newConst = dag.GetConstant((n0.mNode.mFlags.Has(.NoSignedWrap) && !cond.IsUnsignedInt) ? c1.SExt(newVT.Bits) : c1.ZExt(newVT.Bits), loc, newVT);
				return dag.GetSetCC(loc, type, n0[0], newConst, cond);
			}
			let v = OptimizeSetCCOfSignedTruncationCheck(type, n0, n1, cond, dci, loc);
			if (v.IsValid)
				return v;
		}
		// These simplifications apply to splat vectors as well.
		// TODO: Handle more splat vector cases.
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if (n1c != null)
		{
			let c1 = n1c.APIntValue;
			APInt minVal = default;
			APInt maxVal = default;
			int operandBitSize = n1c.GetType(0).ScalarBits;
			if (cond.IsSignedInt)
			{
				minVal = APInt.SignedMin(operandBitSize);
				maxVal = APInt.SignedMax(operandBitSize);
			}
			else
			{
				minVal = APInt.Zero(operandBitSize);
				maxVal = APInt.AllOnes(operandBitSize);
			}
			// Canonicalize GE/LE comparisons to use GT/LT comparisons.
			if ((cond == CondCode.SETGE) || (cond == CondCode.SETUGE))
			{
				// X >= MIN --> true
				if (c1 == minVal)
					return dag.GetBoolConstant(true, loc, type, opVT);
				if (!type.IsVector)
				{
					// TODO: Support this for vectors.
					// X >= C0 --> X > (C0 - 1)
					let c = c1 - 1;
					let newCC = (cond == CondCode.SETGE) ? CondCode.SETGT : CondCode.SETUGT;
					if ((dci.IsBeforeLegalizeOps || IsCondCodeLegal(newCC, opVT.Simple)) && (!n1c.IsOpaque || ((c.Width <= 64) && IsLegalICmpImmediate(c.SExtValue))))
						return dag.GetSetCC(loc, type, n0, dag.GetConstant(c, loc, n1.Type), newCC);
				}
			}
			if ((cond == CondCode.SETLE) || (cond == CondCode.SETULE))
			{
				// X <= MAX --> true
				if (c1 == maxVal)
					return dag.GetBoolConstant(true, loc, type, opVT);
				// X <= C0 --> X < (C0 + 1)
				if (!type.IsVector)
				{
					// TODO: Support this for vectors.
					let c = c1 + 1;
					let newCC = (cond == CondCode.SETLE) ? CondCode.SETLT : CondCode.SETULT;
					if ((dci.IsBeforeLegalizeOps || IsCondCodeLegal(newCC, opVT.Simple)) && (!n1c.IsOpaque || ((c.Width <= 64) && IsLegalICmpImmediate(c.SExtValue))))
						return dag.GetSetCC(loc, type, n0, dag.GetConstant(c, loc, n1.Type), newCC);
				}
			}
			if ((cond == CondCode.SETLT) || (cond == CondCode.SETULT))
			{
				if (c1 == minVal)
					return dag.GetBoolConstant(false, loc, type, opVT);
				// X < MIN --> false
				// TODO: Support this for vectors after legalize ops.
				if (!type.IsVector || dci.IsBeforeLegalizeOps)
				{
					// Canonicalize setlt X, Max --> setne X, Max
					if (c1 == maxVal)
						return dag.GetSetCC(loc, type, n0, n1, CondCode.SETNE);
					// If we have setult X, 1, turn it into seteq X, 0
					if (c1 == (minVal + 1))
						return dag.GetSetCC(loc, type, n0, dag.GetConstant(minVal, loc, n0.Type), CondCode.SETEQ);
				}
			}
			if ((cond == CondCode.SETGT) || (cond == CondCode.SETUGT))
			{
				if (c1 == maxVal)
					return dag.GetBoolConstant(false, loc, type, opVT);
				// X > MAX --> false
				// TODO: Support this for vectors after legalize ops.
				if (!type.IsVector || dci.IsBeforeLegalizeOps)
				{
					// Canonicalize setgt X, Min --> setne X, Min
					if (c1 == minVal)
						return dag.GetSetCC(loc, type, n0, n1, CondCode.SETNE);
					// If we have setugt X, Max-1, turn it into seteq X, Max
					if (c1 == (maxVal - 1))
						return dag.GetSetCC(loc, type, n0, dag.GetConstant(maxVal, loc, n0.Type), CondCode.SETEQ);
				}
			}
			if ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE))
			{
				// (X & (C l>>/<< Y)) ==/!= 0  -->  ((X <</l>> Y) & C) ==/!= 0
				if (c1.IsZero)
				{
					let cc = OptimizeSetCCByHoistingAndByConstFromLogicalShift(type, n0, n1, cond, dci, loc);
					if (cc.IsValid)
						return cc;
				}
				// For all/any comparisons, replace or(x,shl(y,bw/2)) with and/or(x,y).
				// For example, when high 32-bits of i64 X are known clear:
				// all bits clear: (X | (Y<<32)) ==  0 --> (X | Y) ==  0
				// all bits set:   (X | (Y<<32)) == -1 --> (X & Y) == -1
				let cmpZero = n1c.IsZero;
				let cmpNegOne = n1c.IsAllOnes;
				if ((cmpZero || cmpNegOne) && n0.HasOneUse)
				{
					// Match or(lo,shl(hi,bw/2)) pattern.
					bool IsConcat(SDValue v, ref SDValue lo, ref SDValue hi)
					{
						int eltBits = v.ScalarBits;
						if ((v.Opcode != ISD.OR) || ((eltBits % 2) != 0))
							return false;
						let lhs = v[0];
						let rhs = v[1];
						let hiBits = APInt.HighBitsSet(eltBits, eltBits / 2);
						// Unshifted element must have zero upperbits.
						if ((rhs.Opcode == ISD.SHL) && (rhs[1].mNode is ConstantSDNode) && (rhs.GetConstantOperandAPInt(1) == ((uint64)(eltBits / 2))) &&
							dag.MaskedValueIsZero(lhs, hiBits))
						{
							lo = lhs;
							hi = rhs[0];
							return true;
						}
						if ((lhs.Opcode == ISD.SHL) && (lhs[1].mNode is ConstantSDNode) && (lhs.GetConstantOperandAPInt(1) == ((uint64)(eltBits / 2))) &&
							dag.MaskedValueIsZero(rhs, hiBits))
						{
							lo = rhs;
							hi = lhs[0];
							return true;
						}
						return false;
					}
					SDValue MergeConcat(SDValue lo, SDValue hi)
					{
						int eltBits = n0.ScalarBits;
						int halfBits = eltBits / 2;
						let hiBits = APInt.HighBitsSet(eltBits, halfBits);
						let loBits = dag.GetConstant(~hiBits, loc, opVT);
						let hiMask = dag.GetNode(ISD.AND, loc, opVT, hi, loBits);
						let newN0 = dag.GetNode(cmpZero ? ISD.OR : ISD.AND, loc, opVT, lo, hiMask);
						let newN1 = cmpZero ? dag.GetConstant(0, loc, opVT) : loBits;
						return dag.GetSetCC(loc, type, newN0, newN1, cond);
					}
					SDValue lo = default;
					SDValue hi = default;
					if (IsConcat(n0, ref lo, ref hi))
						return MergeConcat(lo, hi);
					if ((n0.Opcode == ISD.AND) || (n0.Opcode == ISD.OR))
					{
						SDValue lo0 = default;
						SDValue lo1 = default;
						SDValue hi0 = default;
						SDValue hi1 = default;
						if (IsConcat(n0[0], ref lo0, ref hi0) && IsConcat(n0[1], ref lo1, ref hi1))
							return MergeConcat(dag.GetNode(n0.Opcode, loc, opVT, lo0, lo1), dag.GetNode(n0.Opcode, loc, opVT, hi0, hi1));
					}
				}
			}
			// If we have "setcc X, C0", check to see if we can shrink the immediate
			// by changing cc.
			// TODO: Support this for vectors after legalize ops.
			if (!type.IsVector || dci.IsBeforeLegalizeOps)
			{
				// SETUGT X, SINTMAX  -> SETLT X, 0
				// SETUGE X, SINTMIN -> SETLT X, 0
				if (((cond == CondCode.SETUGT) && c1.IsSignedMax) || ((cond == CondCode.SETUGE) && c1.IsSignedMin))
					return dag.GetSetCC(loc, type, n0, dag.GetConstant(0, loc, n1.Type), CondCode.SETLT);
				// SETULT X, SINTMIN  -> SETGT X, -1
				// SETULE X, SINTMAX  -> SETGT X, -1
				if (((cond == CondCode.SETULT) && c1.IsSignedMin) || ((cond == CondCode.SETULE) && c1.IsSignedMax))
					return dag.GetSetCC(loc, type, n0, dag.GetAllOnesConstant(loc, n1.Type), CondCode.SETGT);
			}
		}
		// Back to non-vector simplifications.
		// TODO: Can we do these for vector splats?
		if (let n1c = n1.mNode as ConstantSDNode)
		{
			let c1 = n1c.APIntValue;
			let shValTy = n0.Type;
			// Fold bit comparisons when we can. This will result in an
			// incorrect value when boolean false is negative one, unless
			// the bitsize is 1 in which case the false value is the same
			// in practice regardless of the representation.
			if (((type.Bits == 1) || (GetBooleanContents(n0.Type) == BooleanContent.ZeroOrOne)) && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) &&
				((type == shValTy) || (IsTypeLegal(type) && type.BitsLE(shValTy))) && (n0.Opcode == ISD.AND))
			{
				if (let andRHS = n0[1].mNode as ConstantSDNode)
				{
					if ((cond == CondCode.SETNE) && (c1 == 0))
					{
						// (X & 8) != 0  -->  (X & 8) >> 3
						// Perform the xform if the AND RHS is a single bit.
						let shCt = andRHS.APIntValue.LogBase2;
						if (andRHS.APIntValue.IsPowerOf2 && !ShouldAvoidTransformToShift(shValTy, shCt))
							return dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetNode(ISD.SRL, loc, shValTy, n0, dag.GetShiftAmountConstant((uint64)shCt, shValTy, loc)));
					}
					else if ((cond == CondCode.SETEQ) && (c1 == andRHS.APIntValue))
					{
						// (X & 8) == 8  -->  (X & 8) >> 3
						// Perform the xform if C1 is a single bit.
						let shCt = c1.LogBase2;
						if (c1.IsPowerOf2 && !ShouldAvoidTransformToShift(shValTy, shCt))
							return dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetNode(ISD.SRL, loc, shValTy, n0, dag.GetShiftAmountConstant((uint64)shCt, shValTy, loc)));
					}
				}
			}
			if ((c1.SignificantBits <= 64) && !IsLegalICmpImmediate(c1.SExtValue))
			{
				// (X & -256) == 256 -> (X >> 8) == 1
				if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && (n0.Opcode == ISD.AND) && n0.HasOneUse)
				{
					if (let andRHS = n0[1].mNode as ConstantSDNode)
					{
						let andRHSC = andRHS.APIntValue;
						if (andRHSC.IsNegatedPowerOf2 && c1.IsSubsetOf(andRHSC))
						{
							let shiftBits = andRHSC.CountTrailingZeros();
							if (!ShouldAvoidTransformToShift(shValTy, shiftBits))
							{
								// If using an unsigned shift doesn't yield a legal compare
								// immediate, try using sra instead.
								let newC = c1.LShr(shiftBits);
								if ((newC.SignificantBits <= 64) && !IsLegalICmpImmediate(newC.SExtValue))
								{
									let signedC = c1.AShr(shiftBits);
									if ((signedC.SignificantBits <= 64) && IsLegalICmpImmediate(signedC.SExtValue))
									{
										let shift = dag.GetNode(ISD.SRA, loc, shValTy, n0[0], dag.GetShiftAmountConstant((uint64)shiftBits, shValTy, loc));
										let cmpRHS = dag.GetConstant(signedC, loc, shValTy);
										return dag.GetSetCC(loc, type, shift, cmpRHS, cond);
									}
								}
								let shift = dag.GetNode(ISD.SRL, loc, shValTy, n0[0], dag.GetShiftAmountConstant((uint64)shiftBits, shValTy, loc));
								let cmpRHS = dag.GetConstant(newC, loc, shValTy);
								return dag.GetSetCC(loc, type, shift, cmpRHS, cond);
							}
						}
					}
				}
				else if ((cond == CondCode.SETULT) || (cond == CondCode.SETUGE) || (cond == CondCode.SETULE) || (cond == CondCode.SETUGT))
				{
					let adjOne = (cond == CondCode.SETULE) || (cond == CondCode.SETUGT);
					// X <  0x100000000 -> (X >> 32) <  1
					// X >= 0x100000000 -> (X >> 32) >= 1
					// X <= 0x0ffffffff -> (X >> 32) <  1
					// X >  0x0ffffffff -> (X >> 32) >= 1
					int shiftBits = 0;
					var newC = c1;
					var newCond = cond;
					if (adjOne)
					{
						shiftBits = c1.CountTrailingOnes();
						newC = newC + 1;
						newCond = (cond == CondCode.SETULE) ? CondCode.SETULT : CondCode.SETUGE;
					}
					else
						shiftBits = c1.CountTrailingZeros();
					newC.LshrInPlace(shiftBits);
					if ((shiftBits != 0) && (newC.SignificantBits <= 64) && IsLegalICmpImmediate(newC.SExtValue) && !ShouldAvoidTransformToShift(shValTy, shiftBits))
					{
						let shift = dag.GetNode(ISD.SRL, loc, shValTy, n0, dag.GetShiftAmountConstant((uint64)shiftBits, shValTy, loc));
						let cmpRHS = dag.GetConstant(newC, loc, shValTy);
						return dag.GetSetCC(loc, type, shift, cmpRHS, newCond);
					}
				}
			}
		}
		if (!(n0.mNode is ConstantFPSDNode) && (n1.mNode is ConstantFPSDNode))
		{
			let cfp = (ConstantFPSDNode)n1.mNode;
			// Otherwise, we know the RHS is not a NaN.  Simplify the node to drop the
			// constant if knowing that the operand is non-nan is enough.  We prefer to
			// have SETO(x,x) instead of SETO(x, 0.0) because this avoids having to
			// materialize 0.0.
			if ((cond == CondCode.SETO) || (cond == CondCode.SETUO))
				return dag.GetSetCC(loc, type, n0, n0, cond);
			// setcc (fneg x), C -> setcc swap(pred) x, -C
			if (n0.Opcode == ISD.FNEG)
			{
				let swapCond = cond.Swapped;
				if (dci.IsBeforeLegalizeOps || IsCondCodeLegal(swapCond, n0.SimpleType))
				{
					let negN1 = dag.GetNode(ISD.FNEG, loc, n0.Type, n1);
					return dag.GetSetCC(loc, type, n0[0], negN1, swapCond);
				}
			}
			// setueq/setoeq X, (fabs Inf) -> is_fpclass X, fcInf
			if (IsOperationLegalOrCustom(ISD.IS_FPCLASS, n0.Type) && !IsFPImmLegal(cfp.APFValue))
			{
				let isFabs = n0.Opcode == ISD.FABS;
				let op = isFabs ? n0[0] : n0;
				if (((cond == CondCode.SETOEQ) || (cond == CondCode.SETUEQ)) && cfp.IsInfinity)
				{
					var flag = cfp.IsNegative ? (isFabs ? FPClassTest.None : FPClassTest.NegInf) : (isFabs ? FPClassTest.Inf : FPClassTest.PosInf);
					if (cond == CondCode.SETUEQ)
						flag |= FPClassTest.NaN;
					return dag.GetNode(ISD.IS_FPCLASS, loc, type, op, dag.GetTargetConstant((uint64)flag, loc, MVT.i32));
				}
			}
			// If the condition is not legal, see if we can find an equivalent one
			// which is legal.
			if (!IsCondCodeLegal(cond, n0.SimpleType))
			{
				// If the comparison was an awkward floating-point == or != and one of
				// the comparison operands is infinity or negative infinity, convert the
				// condition to a less-awkward <= or >=.
				if (cfp.APFValue.IsInfinity)
				{
					let isNegInf = cfp.APFValue.IsNegative;
					var newCond = CondCode.SETCC_INVALID;
					switch (cond)
					{
					case CondCode.SETOEQ:
						newCond = isNegInf ? CondCode.SETOLE : CondCode.SETOGE;
					case CondCode.SETUEQ:
						newCond = isNegInf ? CondCode.SETULE : CondCode.SETUGE;
					case CondCode.SETUNE:
						newCond = isNegInf ? CondCode.SETUGT : CondCode.SETULT;
					case CondCode.SETONE:
						newCond = isNegInf ? CondCode.SETOGT : CondCode.SETOLT;
					default:
						break;
					}
					if ((newCond != CondCode.SETCC_INVALID) && IsCondCodeLegal(newCond, n0.SimpleType))
						return dag.GetSetCC(loc, type, n0, n1, newCond);
				}
			}
		}
		if (n0 == n1)
		{
			// The sext(setcc()) => setcc() optimization relies on the appropriate
			// constant being emitted.
			let eqTrue = cond.IsTrueWhenEqual;
			let uof = cond.UnorderedFlavor;
			if (uof == 2)
				return dag.GetBoolConstant(eqTrue, loc, type, opVT);
			if (uof == (eqTrue ? 1 : 0))
				return dag.GetBoolConstant(eqTrue, loc, type, opVT);
			// Otherwise, we can't fold it.  However, we can simplify it to SETUO/SETO
			// if it is not already.
			let newCond = (uof == 0) ? CondCode.SETO : CondCode.SETUO;
			if ((newCond != cond) && (dci.IsBeforeLegalizeOps || IsCondCodeLegal(newCond, n0.SimpleType)))
				return dag.GetSetCC(loc, type, n0, n1, newCond);
		}
		// ~X > ~Y --> Y > X
		// ~X < ~Y --> Y < X
		// ~X < C --> X > ~C
		// ~X > C --> X < ~C
		if ((cond.IsSignedInt || cond.IsUnsignedInt) && n0.Type.IsInteger)
		{
			if (SDPattern.IsBitwiseNot(n0))
			{
				if (SDPattern.IsBitwiseNot(n1))
					return dag.GetSetCC(loc, type, n1[0], n0[0], cond);
				if (dag.IsConstantIntBuildVectorOrConstantInt(n1) && !dag.IsConstantIntBuildVectorOrConstantInt(n0[0]))
				{
					let not = dag.GetNot(loc, n1, opVT);
					return dag.GetSetCC(loc, type, not, n0[0], cond);
				}
			}
		}
		if (((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) && n0.Type.IsInteger)
		{
			if ((n0.Opcode == ISD.ADD) || (n0.Opcode == ISD.SUB) || (n0.Opcode == ISD.XOR))
			{
				// Simplify (X+Y) == (X+Z) -->  Y == Z
				if (n0.Opcode == n1.Opcode)
				{
					if (n0[0] == n1[0])
						return dag.GetSetCC(loc, type, n0[1], n1[1], cond);
					if (n0[1] == n1[1])
						return dag.GetSetCC(loc, type, n0[0], n1[0], cond);
					if (IsCommutativeBinOp(n0.Opcode))
					{
						// If X op Y == Y op X, try other combinations.
						if (n0[0] == n1[1])
							return dag.GetSetCC(loc, type, n0[1], n1[0], cond);
						if (n0[1] == n1[0])
							return dag.GetSetCC(loc, type, n0[0], n1[1], cond);
					}
				}
				// If RHS is a legal immediate value for a compare instruction, we need
				// to be careful about increasing register pressure needlessly.
				var legalRHSImm = false;
				if (let rhsc = n1.mNode as ConstantSDNode)
				{
					if (let lhsr = n0[1].mNode as ConstantSDNode)
					{
						// Turn (X+C1) == C2 --> X == C2-C1
						if ((n0.Opcode == ISD.ADD) && n0.mNode.HasOneUse)
							return dag.GetSetCC(loc, type, n0[0], dag.GetConstant(rhsc.APIntValue - lhsr.APIntValue, loc, n0.Type), cond);
						// Turn (X^C1) == C2 --> X == C1^C2
						if ((n0.Opcode == ISD.XOR) && n0.mNode.HasOneUse)
							return dag.GetSetCC(loc, type, n0[0], dag.GetConstant(lhsr.APIntValue ^ rhsc.APIntValue, loc, n0.Type), cond);
					}
					// Turn (C1-X) == C2 --> X == C1-C2
					if (let subc = n0[0].mNode as ConstantSDNode)
					{
						if ((n0.Opcode == ISD.SUB) && n0.mNode.HasOneUse)
							return dag.GetSetCC(loc, type, n0[1], dag.GetConstant(subc.APIntValue - rhsc.APIntValue, loc, n0.Type), cond);
					}
					// Could RHSC fold directly into a compare?
					if (rhsc.GetType(0).Bits <= 64)
						legalRHSImm = IsLegalICmpImmediate(rhsc.SExtValue);
				}
				// (X+Y) == X --> Y == 0 and similar folds.
				// Don't do this if X is an immediate that can fold into a cmp
				// instruction and X+Y has other uses. It could be an induction variable
				// chain, and the transform would increase register pressure.
				if (!legalRHSImm || n0.HasOneUse)
				{
					let v = FoldSetCCWithBinOp(type, n0, n1, cond, loc, dci);
					if (v.IsValid)
						return v;
				}
			}
			if ((n1.Opcode == ISD.ADD) || (n1.Opcode == ISD.SUB) || (n1.Opcode == ISD.XOR))
			{
				let v = FoldSetCCWithBinOp(type, n1, n0, cond, loc, dci);
				if (v.IsValid)
					return v;
			}
			let v = FoldSetCCWithAnd(type, n0, n1, cond, loc, dci);
			if (v.IsValid)
				return v;
			let v = FoldSetCCWithOr(type, n0, n1, cond, loc, dci);
			if (v.IsValid)
				return v;
		}
		// Fold remainder of division by a constant.
		if (((n0.Opcode == ISD.UREM) || (n0.Opcode == ISD.SREM)) && n0.HasOneUse && ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)))
		{
			// When division is cheap or optimizing for minimum size,
			// fall through to DIVREM creation by skipping this fold.
			if (!IsIntDivCheap(type, attr) && !attr.HasFn(.MinSize))
			{
				if (n0.Opcode == ISD.UREM)
				{
					let folded = BuildUREMEqFold(type, n0, n1, cond, dci, loc);
					if (folded.IsValid)
						return folded;
				}
				else if (n0.Opcode == ISD.SREM)
				{
					let folded = BuildSREMEqFold(type, n0, n1, cond, dci, loc);
					if (folded.IsValid)
						return folded;
				}
			}
		}
		// Fold away ALL boolean setcc's.
		if ((n0.Type.Scalar == MVT.i1) && foldBooleans)
		{
			SDValue temp = default;
			switch (cond)
			{
			case CondCode.SETEQ:
				temp = dag.GetNode(ISD.XOR, loc, opVT, n0, n1);
				n0 = dag.GetNot(loc, temp, opVT);
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(temp.mNode);
			case CondCode.SETNE:
				n0 = dag.GetNode(ISD.XOR, loc, opVT, n0, n1);
			case CondCode.SETGT, CondCode.SETULT:
				temp = dag.GetNot(loc, n0, opVT);
				n0 = dag.GetNode(ISD.AND, loc, opVT, n1, temp);
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(temp.mNode);
			case CondCode.SETLT, CondCode.SETUGT:
				temp = dag.GetNot(loc, n1, opVT);
				n0 = dag.GetNode(ISD.AND, loc, opVT, n0, temp);
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(temp.mNode);
			case CondCode.SETULE, CondCode.SETGE:
				temp = dag.GetNot(loc, n0, opVT);
				n0 = dag.GetNode(ISD.OR, loc, opVT, n1, temp);
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(temp.mNode);
			case CondCode.SETUGE, CondCode.SETLE:
				temp = dag.GetNot(loc, n1, opVT);
				n0 = dag.GetNode(ISD.OR, loc, opVT, n0, temp);
			default:
				Runtime.FatalError("Unknown integer setcc!");
			}
			if (type.Scalar != MVT.i1)
			{
				if (!dci.mIsCalledByLegalizer)
					dci.AddToWorklist(n0.mNode);
				// FIXME: If running after legalize, we probably can't do this.
				let extendCode = GetExtendForContent(GetBooleanContents(opVT));
				n0 = dag.GetNode(extendCode, loc, type, n0);
			}
			return n0;
		}
		// Fold (setcc (trunc x) (trunc y)) -> (setcc x y)
		if ((n0.Opcode == ISD.TRUNCATE) && (n1.Opcode == ISD.TRUNCATE) && (n0[0].Type == n1[0].Type) && ((!cond.IsSignedInt &&
			n0.mNode.mFlags.Has(.NoUnsignedWrap) && n1.mNode.mFlags.Has(.NoUnsignedWrap)) || (!cond.IsUnsignedInt && n0.mNode.mFlags.Has(.NoSignedWrap) &&
			n1.mNode.mFlags.Has(.NoSignedWrap))) && IsTypeDesirableForOp(ISD.SETCC, n0[0].Type))
			return dag.GetSetCC(loc, type, n0[0], n1[0], cond);
		// Could not fold it.
		return default;
	}

	/// Returns true (and the GlobalValue and the offset) if the node is a
	/// GlobalAddress + offset.
	public bool IsGAPlusOffset(SDNode wn, GlobalValue ga, ref int64 offset)
	{
		var ga;
		let n = UnwrapAddress(SDValue(wn, 0)).mNode;
		if (let gasd = n as GlobalAddressSDNode)
		{
			ga = gasd.mGlobal;
			offset += gasd.mOffset;
			return true;
		}
		if (n.IsAnyAdd)
		{
			var n1 = n[0];
			var n2 = n[1];
			if (IsGAPlusOffset(n1.mNode, ga, ref offset))
			{
				if (let v = n2.mNode as ConstantSDNode)
				{
					offset += v.SExtValue;
					return true;
				}
			}
			else if (IsGAPlusOffset(n2.mNode, ga, ref offset))
			{
				if (let v = n1.mNode as ConstantSDNode)
				{
					offset += v.SExtValue;
					return true;
				}
			}
		}
		return false;
	}
}
