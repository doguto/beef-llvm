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
	/// If the target has andn, bsl, or a similar bit-select instruction,
	/// we want to unfold masked merge, with canonical pattern of:
	///   |        A  |  |B|
	///   ((x ^ y) & m) ^ y
	///    |  D  |
	/// Into:
	///   (x & m) | (y & ~m)
	/// If y is a constant, m is not a 'not', and the 'andn' does not work with
	/// immediates, we unfold into a different pattern:
	///   ~(~x & m) & (m | y)
	/// If x is a constant, m is a 'not', and the 'andn' does not work with
	/// immediates, we unfold into a different pattern:
	///   (x | ~m) & ~(~m & ~y)
	/// NOTE: we don't unfold the pattern if 'xor' is actually a 'not', because at
	///       the very least that breaks andnpd / andnps patterns, and because those
	///       patterns are simplified in IR and shouldn't be created in the DAG
	SDValue UnfoldMaskedMerge(SDNode n)
	{
		// Don't touch 'not' (i.e. where y = -1).
		if (SDPattern.IsAllOnesOrAllOnesSplat(n[1]))
			return default;
		let type = n.GetType(0);
		// There are 3 commutable operators in the pattern,
		// so we have to deal with 8 possible variants of the basic pattern.
		SDValue x = default;
		SDValue y = default;
		SDValue m = default;
		bool MatchAndXor(SDValue and, int xorIdx, SDValue other)
		{
			if ((and.Opcode != ISD.AND) || !and.HasOneUse)
				return false;
			let xor = and[xorIdx];
			if ((xor.Opcode != ISD.XOR) || !xor.HasOneUse)
				return false;
			var xor0 = xor[0];
			var xor1 = xor[1];
			// Don't touch 'not' (i.e. where y = -1).
			if (SDPattern.IsAllOnesOrAllOnesSplat(xor1))
				return false;
			if (other == xor0)
				Swap!(xor0, xor1);
			if (other != xor1)
				return false;
			x = xor0;
			y = xor1;
			m = and[(xorIdx != 0) ? 0 : 1];
			return true;
		}
		let n0 = n[0];
		let n1 = n[1];
		if (!MatchAndXor(n0, 0, n1) && !MatchAndXor(n0, 1, n1) && !MatchAndXor(n1, 0, n0) && !MatchAndXor(n1, 1, n0))
			return default;
		// Don't do anything if the mask is constant. This should not be reachable.
		// InstCombine should have already unfolded this pattern, and DAGCombiner
		// probably shouldn't produce it, too.
		if (m.mNode is ConstantSDNode)
			return default;
		// We can transform if the target has AndNot
		if (!mTLI.HasAndNot(m))
			return default;
		SDLoc loc = n;
		// If Y is a constant, check that 'andn' works with immediates. Unless M is
		// a bitwise not that would already allow ANDN to be used.
		if (!mTLI.HasAndNot(y) && !SDPattern.IsBitwiseNot(m))
		{
			// If not, we need to do a bit more work to make sure andn is still used.
			let notX = mDAG.GetNot(loc, x, type);
			let lhs = mDAG.GetNode(ISD.AND, loc, type, notX, m);
			let notLHS = mDAG.GetNot(loc, lhs, type);
			let rhs = mDAG.GetNode(ISD.OR, loc, type, m, y);
			return mDAG.GetNode(ISD.AND, loc, type, notLHS, rhs);
		}
		// If X is a constant and M is a bitwise not, check that 'andn' works with
		// immediates.
		if (!mTLI.HasAndNot(x) && SDPattern.IsBitwiseNot(m))
		{
			// If not, we need to do a bit more work to make sure andn is still used.
			let notM = m[0];
			let lhs = mDAG.GetNode(ISD.OR, loc, type, x, notM);
			let notY = mDAG.GetNot(loc, y, type);
			let rhs = mDAG.GetNode(ISD.AND, loc, type, notM, notY);
			let notRHS = mDAG.GetNot(loc, rhs, type);
			return mDAG.GetNode(ISD.AND, loc, type, lhs, notRHS);
		}
		let lhs = mDAG.GetNode(ISD.AND, loc, type, x, m);
		let notM = mDAG.GetNot(loc, m, type);
		let rhs = mDAG.GetNode(ISD.AND, loc, type, y, notM);
		return mDAG.GetNode(ISD.OR, loc, type, lhs, rhs);
	}

	SDValue VisitXOR(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		SDLoc loc = n;
		// fold (xor undef, undef) -> 0. This is a common idiom (misuse).
		if (n0.IsUndef && n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (xor x, undef) -> undef
		if (n0.IsUndef)
			return n0;
		if (n1.IsUndef)
			return n1;
		// fold (xor c1, c2) -> c1^c2
		let c = mDAG.FoldConstantArithmetic(ISD.XOR, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.XOR, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (xor x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
		}
		// fold (xor x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// reassociate xor
		let rxor = ReassociateOps(ISD.XOR, loc, n0, n1, n.mFlags);
		if (rxor.IsValid)
			return rxor;
		// Fold xor(vecreduce(x), vecreduce(y)) -> vecreduce(xor(x, y))
		let sd = ReassociateReduction(ISD.VECREDUCE_XOR, ISD.XOR, loc, type, n0, n1);
		if (sd.IsValid)
			return sd;
		// fold (a^b) -> (a|b) iff a and b share no bits.
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.OR, type)) && mDAG.HaveNoCommonBitsSet(n0, n1))
			return mDAG.GetNode(ISD.OR, loc, type, n0, n1, SDNodeFlags.Disjoint);
		// look for 'add-like' folds:
		// XOR(N0,MIN_SIGNED_VALUE) == ADD(N0,MIN_SIGNED_VALUE)
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.ADD, type)) && SDPattern.IsMinSignedConstant(n1))
		{
			let combined = VisitADDLike(n);
			if (combined.IsValid)
				return combined;
		}
		// fold not (setcc x, y, cc) -> setcc x y !cc
		// Avoid breaking: and (not(setcc x, y, cc), z) -> andn for vec
		int32 n0Opcode = n0.Opcode;
		SDValue lhs = default;
		SDValue rhs = default;
		SDValue cc = default;
		if (mTLI.IsConstTrueVal(n1) && IsSetCCEquivalent(n0, ref lhs, ref rhs, ref cc, true) && !(type.IsVector && mTLI.HasAndNot(SDValue(n, 0)) &&
			n.HasOneUse && (n.FirstUser.mOpcode == ISD.AND)))
		{
			let notCC = ((CondCodeSDNode)cc.mNode).mCondition.GetInverse(lhs.Type);
			if (!mLegalOperations || mTLI.IsCondCodeLegal(notCC, lhs.SimpleType))
			{
				switch (n0Opcode)
				{
				case ISD.SETCC:
					return mDAG.GetSetCC(n0, type, lhs, rhs, notCC);
				case ISD.SELECT_CC:
					return mDAG.GetSelectCC(n0, lhs, rhs, n0[2], n0[3], notCC);
				case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
					if (n0.HasOneUse)
					{
						// FIXME Can we handle multiple uses? Could we token factor the chain
						// results from the new/old setcc?
						let setCC = mDAG.GetSetCC(n0, type, lhs, rhs, notCC, n0[0], n0Opcode == ISD.STRICT_FSETCCS);
						CombineTo(n, setCC);
						mDAG.ReplaceAllUsesOfValueWith(n0.GetValue(1), setCC.GetValue(1));
						RecursivelyDeleteUnusedNodes(n0.mNode);
						return SDValue(n, 0);
						// Return N so it doesn't get rechecked!
					}
				default:
					Runtime.FatalError("Unhandled SetCC Equivalent!");
				}
			}
		}
		// fold (not (zext (setcc x, y))) -> (zext (not (setcc x, y)))
		if (SDPattern.IsOneConstant(n1) && (n0Opcode == ISD.ZERO_EXTEND) && n0.HasOneUse && IsSetCCEquivalent(n0[0], ref lhs, ref rhs, ref cc))
		{
			var v = n0[0];
			SDLoc dl0 = n0;
			v = mDAG.GetNode(ISD.XOR, dl0, v.Type, v, mDAG.GetConstant(1, dl0, v.Type));
			AddToWorklist(v.mNode);
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, v);
		}
		// fold (not (or x, y)) -> (and (not x), (not y)) iff x or y are setcc
		// fold (not (and x, y)) -> (or (not x), (not y)) iff x or y are setcc
		if (SDPattern.IsOneConstant(n1) && (type == MVT.i1) && n0.HasOneUse && ((n0Opcode == ISD.OR) || (n0Opcode == ISD.AND)))
		{
			var n00 = n0[0];
			var n01 = n0[1];
			if (IsOneUseSetCC(n01) || IsOneUseSetCC(n00))
			{
				int32 newOpcode = (n0Opcode == ISD.AND) ? ISD.OR : ISD.AND;
				n00 = mDAG.GetNode(ISD.XOR, n00, type, n00, n1);
				// N00 = ~N00
				n01 = mDAG.GetNode(ISD.XOR, n01, type, n01, n1);
				// N01 = ~N01
				AddToWorklist(n00.mNode);
				AddToWorklist(n01.mNode);
				return mDAG.GetNode(newOpcode, loc, type, n00, n01);
			}
		}
		// fold (not (or x, y)) -> (and (not x), (not y)) iff x or y are constants
		// fold (not (and x, y)) -> (or (not x), (not y)) iff x or y are constants
		if (SDPattern.IsAllOnesConstant(n1) && n0.HasOneUse && ((n0Opcode == ISD.OR) || (n0Opcode == ISD.AND)))
		{
			var n00 = n0[0];
			var n01 = n0[1];
			if ((n01.mNode is ConstantSDNode) || (n00.mNode is ConstantSDNode))
			{
				int32 newOpcode = (n0Opcode == ISD.AND) ? ISD.OR : ISD.AND;
				n00 = mDAG.GetNode(ISD.XOR, n00, type, n00, n1);
				// N00 = ~N00
				n01 = mDAG.GetNode(ISD.XOR, n01, type, n01, n1);
				// N01 = ~N01
				AddToWorklist(n00.mNode);
				AddToWorklist(n01.mNode);
				return mDAG.GetNode(newOpcode, loc, type, n00, n01);
			}
		}
		// fold (not (sub Y, X)) -> (add X, ~Y) if Y is a constant
		if ((n0.Opcode == ISD.SUB) && SDPattern.IsAllOnesConstant(n1))
		{
			var y = n0[0];
			let x = n0[1];
			if (let yConst = y.mNode as ConstantSDNode)
			{
				let notYValue = ~yConst.APIntValue;
				let notY = mDAG.GetConstant(notYValue, loc, type);
				return mDAG.GetNode(ISD.ADD, loc, type, x, notY, n.mFlags);
			}
		}
		// fold (not (add X, -1)) -> (neg X)
		if ((n0.Opcode == ISD.ADD) && n0.HasOneUse && SDPattern.IsAllOnesConstant(n1) && SDPattern.IsAllOnesOrAllOnesSplat(n0[1]))
			return mDAG.GetNegative(n0[0], loc, type);
		// fold (xor (and x, y), y) -> (and (not x), y)
		if ((n0Opcode == ISD.AND) && n0.HasOneUse && (n0.mNode[1] == n1))
		{
			let x = n0[0];
			let notX = mDAG.GetNot(x, x, type);
			AddToWorklist(notX.mNode);
			return mDAG.GetNode(ISD.AND, loc, type, notX, n1);
		}
		// fold Y = sra (X, size(X)-1); xor (add (X, Y), Y) -> (abs X)
		if (!mLegalOperations || HasOperation(ISD.ABS, type))
		{
			let a = (n0Opcode == ISD.ADD) ? n0 : n1;
			let s = (n0Opcode == ISD.SRA) ? n0 : n1;
			if ((a.Opcode == ISD.ADD) && (s.Opcode == ISD.SRA))
			{
				let a0 = a[0];
				let a1 = a[1];
				let s0 = s[0];
				if (((a0 == s) && (a1 == s0)) || ((a1 == s) && (a0 == s0)))
				{
					let c = SDPattern.IsConstOrConstSplat(s[1]);
					if (c != null)
					{
						if (c.APIntValue == (uint64)(type.ScalarBits - 1))
							return mDAG.GetNode(ISD.ABS, loc, type, s0);
					}
				}
			}
		}
		// fold (xor x, x) -> 0
		if (n0 == n1)
			return TryFoldToZero(loc, mTLI, type, mDAG, mLegalOperations);
		// fold (xor (shl 1, x), -1) -> (rotl ~1, x)
		// Here is a concrete example of this equivalence:
		// i16   x ==  14
		// i16 shl ==   1 << 14  == 16384 == 0b0100000000000000
		// i16 xor == ~(1 << 14) == 49151 == 0b1011111111111111
		// =>
		// i16     ~1      == 0b1111111111111110
		// i16 rol(~1, 14) == 0b1011111111111111
		// Some additional tips to help conceptualize this transform:
		// - Try to see the operation as placing a single zero in a value of all ones.
		// - There exists no value for x which would allow the result to contain zero.
		// - Values of x larger than the bitwidth are undefined and do not require a
		//   consistent result.
		// - Pushing the zero left requires shifting one bits in from the right.
		// A rotate left of ~1 is a nice way of achieving the desired result.
		if (mTLI.IsOperationLegalOrCustom(ISD.ROTL, type) && (n0Opcode == ISD.SHL) && SDPattern.IsAllOnesConstant(n1) && SDPattern.IsOneConstant(n0[0]))
			return mDAG.GetNode(ISD.ROTL, loc, type, mDAG.GetSignedConstant(~1, loc, type), n0[1]);
		// Simplify: xor (op x...), (op y...)  -> (op (xor x, y))
		if (n0Opcode == n1.Opcode)
		{
			let v = HoistLogicOpWithSameOpcodeHands(n);
			if (v.IsValid)
				return v;
		}
		let r = FoldLogicOfShifts(n, n0, n1, mDAG);
		if (r.IsValid)
			return r;
		let r = FoldLogicOfShifts(n, n1, n0, mDAG);
		if (r.IsValid)
			return r;
		let r = FoldLogicTreeOfShifts(n, n0, n1, mDAG);
		if (r.IsValid)
			return r;
		// Unfold  ((x ^ y) & m) ^ y  into  (x & m) | (y & ~m)  if profitable
		let mm = UnfoldMaskedMerge(n);
		if (mm.IsValid)
			return mm;
		// Simplify the expression using non-local knowledge.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		let combined = CombineCarryDiamond(mDAG, mTLI, n0, n1, n);
		if (combined.IsValid)
			return combined;
		// fold (xor (smin(x, C), C)) -> select (x < C), xor(x, C), 0
		// fold (xor (smax(x, C), C)) -> select (x > C), xor(x, C), 0
		// fold (xor (umin(x, C), C)) -> select (x < C), xor(x, C), 0
		// fold (xor (umax(x, C), C)) -> select (x > C), xor(x, C), 0
		SDValue op0 = default;
		if (SDMatch(n0, m_OneUse(m_AnyOf(m_SMin(m_Value(ref op0), m_Specific(n1)), m_SMax(m_Value(ref op0), m_Specific(n1)), m_UMin(m_Value(ref op0),
			m_Specific(n1)), m_UMax(m_Value(ref op0), m_Specific(n1))))))
		{
			if ((n1.mNode is ConstantSDNode) || SDPattern.IsBuildVectorOfConstants(n1.mNode))
			{
				// For vectors, only optimize when the constant is zero or all-ones to
				// avoid generating more instructions
				if (type.IsVector)
				{
					let n1c = SDPattern.IsConstOrConstSplat(n1);
					if ((n1c == null) || (!n1c.IsZero && !n1c.IsAllOnes))
						return default;
				}
				// Avoid the fold if the minmax operation is legal and select is expensive
				if (mTLI.IsOperationLegal(n0.Opcode, type) && mTLI.IsPredictableSelectExpensive)
					return default;
				let ccvt = GetSetCCResultType(type);
				CondCode cc = default;
				switch (n0.Opcode)
				{
				case ISD.SMIN:
					cc = CondCode.SETLT;
				case ISD.SMAX:
					cc = CondCode.SETGT;
				case ISD.UMIN:
					cc = CondCode.SETULT;
				case ISD.UMAX:
					cc = CondCode.SETUGT;
				}
				let fn1 = mDAG.GetFreeze(n1);
				let cmp = mDAG.GetSetCC(loc, ccvt, op0, fn1, cc);
				let xorXC = mDAG.GetNode(ISD.XOR, loc, type, op0, fn1);
				let zero = mDAG.GetConstant(0, loc, type);
				return mDAG.GetSelect(loc, type, cmp, xorXC, zero);
			}
		}
		return default;
	}
}
