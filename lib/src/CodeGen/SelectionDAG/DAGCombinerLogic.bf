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
	/// If this is a bitwise logic instruction and both operands have the same
	/// opcode, try to sink the other opcode after the logic instruction.
	SDValue HoistLogicOpWithSameOpcodeHands(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		int32 logicOpcode = n.mOpcode;
		int32 handOpcode = n0.Opcode;
		// Bail early if none of these transforms apply.
		if (n0.NumOperands == 0)
			return default;
		// FIXME: We should check number of uses of the operands to not increase
		//        the instruction count for all transforms.
		// Handle size-changing casts (or sign_extend_inreg).
		let x = n0[0];
		let y = n1[0];
		let xvt = x.Type;
		SDLoc loc = n;
		if (SDPattern.IsExtOpcode(handOpcode) || SDPattern.IsExtVecInRegOpcode(handOpcode) || ((handOpcode == ISD.SIGN_EXTEND_INREG) && (n0[1] == n1[1])))
		{
			// If both operands have other uses, this transform would create extra
			// instructions without eliminating anything.
			if (!n0.HasOneUse && !n1.HasOneUse)
				return default;
			// We need matching integer source types.
			if (xvt != y.Type)
				return default;
			// Don't create an illegal op during or after legalization. Don't ever
			// create an unsupported vector op.
			if ((type.IsVector || mLegalOperations) && !mTLI.IsOperationLegalOrCustom(logicOpcode, xvt))
				return default;
			// Avoid infinite looping with PromoteIntBinOp.
			// TODO: Should we apply desirable/legal constraints to all opcodes?
			if (((handOpcode == ISD.ANY_EXTEND) || (handOpcode == ISD.ANY_EXTEND_VECTOR_INREG)) && mLegalTypes && !mTLI.IsTypeDesirableForOp(logicOpcode, xvt))
				return default;
			// logic_op (hand_op X), (hand_op Y) --> hand_op (logic_op X, Y)
			SDNodeFlags logicFlags = default;
			logicFlags = logicFlags.With(.Disjoint, n.mFlags.Has(.Disjoint) && SDPattern.IsExtOpcode(handOpcode));
			let logic = mDAG.GetNode(logicOpcode, loc, xvt, x, y, logicFlags);
			if (handOpcode == ISD.SIGN_EXTEND_INREG)
				return mDAG.GetNode(handOpcode, loc, type, logic, n0[1]);
			return mDAG.GetNode(handOpcode, loc, type, logic);
		}
		// logic_op (truncate x), (truncate y) --> truncate (logic_op x, y)
		if (handOpcode == ISD.TRUNCATE)
		{
			// If both operands have other uses, this transform would create extra
			// instructions without eliminating anything.
			if (!n0.HasOneUse && !n1.HasOneUse)
				return default;
			// We need matching source types.
			if (xvt != y.Type)
				return default;
			// Don't create an illegal op during or after legalization.
			if (mLegalOperations && !mTLI.IsOperationLegal(logicOpcode, xvt))
				return default;
			// Be extra careful sinking truncate. If it's free, there's no benefit in
			// widening a binop. Also, don't create a logic op on an illegal type.
			if (mTLI.IsZExtFree(type, xvt) && mTLI.IsTruncateFree(xvt, type))
				return default;
			if (!mTLI.IsTypeLegal(xvt))
				return default;
			let logic = mDAG.GetNode(logicOpcode, loc, xvt, x, y);
			return mDAG.GetNode(handOpcode, loc, type, logic);
		}
		// For binops SHL/SRL/SRA/AND:
		//   logic_op (OP x, z), (OP y, z) --> OP (logic_op x, y), z
		if (((handOpcode == ISD.SHL) || (handOpcode == ISD.SRL) || (handOpcode == ISD.SRA) || (handOpcode == ISD.AND)) && (n0[1] == n1[1]))
		{
			// If either operand has other uses, this transform is not an improvement.
			if (!n0.HasOneUse || !n1.HasOneUse)
				return default;
			let logic = mDAG.GetNode(logicOpcode, loc, xvt, x, y);
			return mDAG.GetNode(handOpcode, loc, type, logic, n0[1]);
		}
		// Unary ops: logic_op (bswap x), (bswap y) --> bswap (logic_op x, y)
		if (handOpcode == ISD.BSWAP)
		{
			// If either operand has other uses, this transform is not an improvement.
			if (!n0.HasOneUse || !n1.HasOneUse)
				return default;
			let logic = mDAG.GetNode(logicOpcode, loc, xvt, x, y);
			return mDAG.GetNode(handOpcode, loc, type, logic);
		}
		// For funnel shifts FSHL/FSHR:
		// logic_op (OP x, x1, s), (OP y, y1, s) -->
		// --> OP (logic_op x, y), (logic_op, x1, y1), s
		if (((handOpcode == ISD.FSHL) || (handOpcode == ISD.FSHR)) && (n0[2] == n1[2]))
		{
			if (!n0.HasOneUse || !n1.HasOneUse)
				return default;
			let x1 = n0[1];
			let y1 = n1[1];
			let s = n0[2];
			let logic0 = mDAG.GetNode(logicOpcode, loc, type, x, y);
			let logic1 = mDAG.GetNode(logicOpcode, loc, type, x1, y1);
			return mDAG.GetNode(handOpcode, loc, type, logic0, logic1, s);
		}
		// Simplify xor/and/or (bitcast(A), bitcast(B)) -> bitcast(op (A,B))
		// Only perform this optimization up until type legalization, before
		// LegalizeVectorOprs. LegalizeVectorOprs promotes vector operations by
		// adding bitcasts. For example (xor v4i32) is promoted to (v2i64), and
		// we don't want to undo this promotion.
		// We also handle SCALAR_TO_VECTOR because xor/or/and operations are cheaper
		// on scalars.
		if (((handOpcode == ISD.BITCAST) || (handOpcode == ISD.SCALAR_TO_VECTOR)) && (mLevel <= CombineLevel.AfterLegalizeTypes))
		{
			// Input types must be integer and the same.
			if (xvt.IsInteger && (xvt == y.Type) && !(type.IsVector && mTLI.IsTypeLegal(type) && !xvt.IsVector && !mTLI.IsTypeLegal(xvt)))
			{
				let logic = mDAG.GetNode(logicOpcode, loc, xvt, x, y);
				return mDAG.GetNode(handOpcode, loc, type, logic);
			}
		}
		// Xor/and/or are indifferent to the swizzle operation (shuffle of one value).
		// Simplify xor/and/or (shuff(A), shuff(B)) -> shuff(op (A,B))
		// If both shuffles use the same mask, and both shuffle within a single
		// vector, then it is worthwhile to move the swizzle after the operation.
		// The type-legalizer generates this pattern when loading illegal
		// vector types from memory. In many cases this allows additional shuffle
		// optimizations.
		// There are other cases where moving the shuffle after the xor/and/or
		// is profitable even if shuffles don't perform a swizzle.
		// If both shuffles use the same mask, and both shuffles have the same first
		// or second operand, then it might still be profitable to move the shuffle
		// after the xor/and/or operation.
		if ((handOpcode == ISD.VECTOR_SHUFFLE) && (mLevel < CombineLevel.AfterLegalizeDAG))
		{
			let svn0 = (ShuffleVectorSDNode)n0.mNode;
			let svn1 = (ShuffleVectorSDNode)n1.mNode;
			// Check that both shuffles use the same mask. The masks are known to be of
			// the same length because the result vector type is the same.
			// Check also that shuffles have only one use to avoid introducing extra
			// instructions.
			if (!svn0.HasOneUse || !svn1.HasOneUse || !Algorithms.Equal(svn0.Mask, svn1.Mask))
				return default;
			// Don't try to fold this node if it requires introducing a
			// build vector of all zeros that might be illegal at this stage.
			var shOp = n0[1];
			if ((logicOpcode == ISD.XOR) && !shOp.IsUndef)
				shOp = TryFoldToZero(loc, mTLI, type, mDAG, mLegalOperations);
			// (logic_op (shuf (A, C), shuf (B, C))) --> shuf (logic_op (A, B), C)
			if ((n0[1] == n1[1]) && (shOp.mNode != null))
			{
				let logic = mDAG.GetNode(logicOpcode, loc, type, n0[0], n1[0]);
				return mDAG.GetVectorShuffle(type, loc, logic, shOp, svn0.Mask);
			}
			// Don't try to fold this node if it requires introducing a
			// build vector of all zeros that might be illegal at this stage.
			shOp = n0[0];
			if ((logicOpcode == ISD.XOR) && !shOp.IsUndef)
				shOp = TryFoldToZero(loc, mTLI, type, mDAG, mLegalOperations);
			// (logic_op (shuf (C, A), shuf (C, B))) --> shuf (C, logic_op (A, B))
			if ((n0[0] == n1[0]) && (shOp.mNode != null))
			{
				let logic = mDAG.GetNode(logicOpcode, loc, type, n0[1], n1[1]);
				return mDAG.GetVectorShuffle(type, loc, shOp, logic, svn0.Mask);
			}
		}
		return default;
	}

	/// Try to make (and/or setcc (LL, LR), setcc (RL, RR)) more efficient.
	SDValue FoldLogicOfSetCCs(bool isAnd, SDValue n0, SDValue n1, SDLoc loc)
	{
		SDValue ll = default;
		SDValue lr = default;
		SDValue rl = default;
		SDValue rr = default;
		SDValue n0cc = default;
		SDValue n1cc = default;
		if (!IsSetCCEquivalent(n0, ref ll, ref lr, ref n0cc) || !IsSetCCEquivalent(n1, ref rl, ref rr, ref n1cc))
			return default;
		// If we're here post-legalization or the logic op type is not i1, the logic
		// op type must match a setcc result type. Also, all folds require new
		// operations on the left and right operands, so those types must match.
		let type = n0.Type;
		let opVT = ll.Type;
		if (mLegalOperations || (type.Scalar != MVT.i1))
		{
			if (type != GetSetCCResultType(opVT))
				return default;
		}
		if (opVT != rl.Type)
			return default;
		let cc0 = ((CondCodeSDNode)n0cc.mNode).mCondition;
		var cc1 = ((CondCodeSDNode)n1cc.mNode).mCondition;
		let isInteger = opVT.IsInteger;
		if ((lr == rr) && (cc0 == cc1) && isInteger)
		{
			let isZero = SDPattern.IsNullOrNullSplat(lr);
			let isNeg1 = SDPattern.IsAllOnesOrAllOnesSplat(lr);
			// All bits clear?
			let andEqZero = isAnd && (cc1 == CondCode.SETEQ) && isZero;
			// All sign bits clear?
			let andGtNeg1 = isAnd && (cc1 == CondCode.SETGT) && isNeg1;
			// Any bits set?
			let orNeZero = !isAnd && (cc1 == CondCode.SETNE) && isZero;
			// Any sign bits set?
			let orLtZero = !isAnd && (cc1 == CondCode.SETLT) && isZero;
			// (and (seteq X,  0), (seteq Y,  0)) --> (seteq (or X, Y),  0)
			// (and (setgt X, -1), (setgt Y, -1)) --> (setgt (or X, Y), -1)
			// (or  (setne X,  0), (setne Y,  0)) --> (setne (or X, Y),  0)
			// (or  (setlt X,  0), (setlt Y,  0)) --> (setlt (or X, Y),  0)
			if (andEqZero || andGtNeg1 || orNeZero || orLtZero)
			{
				let or = mDAG.GetNode(ISD.OR, n0, opVT, ll, rl);
				AddToWorklist(or.mNode);
				return mDAG.GetSetCC(loc, type, or, lr, cc1);
			}
			// All bits set?
			let andEqNeg1 = isAnd && (cc1 == CondCode.SETEQ) && isNeg1;
			// All sign bits set?
			let andLtZero = isAnd && (cc1 == CondCode.SETLT) && isZero;
			// Any bits clear?
			let orNeNeg1 = !isAnd && (cc1 == CondCode.SETNE) && isNeg1;
			// Any sign bits clear?
			let orGtNeg1 = !isAnd && (cc1 == CondCode.SETGT) && isNeg1;
			// (and (seteq X, -1), (seteq Y, -1)) --> (seteq (and X, Y), -1)
			// (and (setlt X,  0), (setlt Y,  0)) --> (setlt (and X, Y),  0)
			// (or  (setne X, -1), (setne Y, -1)) --> (setne (and X, Y), -1)
			// (or  (setgt X, -1), (setgt Y  -1)) --> (setgt (and X, Y), -1)
			if (andEqNeg1 || andLtZero || orNeNeg1 || orGtNeg1)
			{
				let and = mDAG.GetNode(ISD.AND, n0, opVT, ll, rl);
				AddToWorklist(and.mNode);
				return mDAG.GetSetCC(loc, type, and, lr, cc1);
			}
		}
		// TODO: What is the 'or' equivalent of this fold?
		// (and (setne X, 0), (setne X, -1)) --> (setuge (add X, 1), 2)
		if (isAnd && (ll == rl) && (cc0 == cc1) && (opVT.ScalarBits > 1) && isInteger && (cc0 == CondCode.SETNE) && ((SDPattern.IsNullConstant(lr) &&
			SDPattern.IsAllOnesConstant(rr)) || (SDPattern.IsAllOnesConstant(lr) && SDPattern.IsNullConstant(rr))))
		{
			let one = mDAG.GetConstant(1, loc, opVT);
			let two = mDAG.GetConstant(2, loc, opVT);
			let add = mDAG.GetNode(ISD.ADD, n0, opVT, ll, one);
			AddToWorklist(add.mNode);
			return mDAG.GetSetCC(loc, type, add, two, CondCode.SETUGE);
		}
		// Try more general transforms if the predicates match and the only user of
		// the compares is the 'and' or 'or'.
		if (isInteger && mTLI.ConvertSetCCLogicToBitwiseLogic(opVT) && (cc0 == cc1) && n0.HasOneUse && n1.HasOneUse)
		{
			// and (seteq A, B), (seteq C, D) --> seteq (or (xor A, B), (xor C, D)), 0
			// or  (setne A, B), (setne C, D) --> setne (or (xor A, B), (xor C, D)), 0
			if ((isAnd && (cc1 == CondCode.SETEQ)) || (!isAnd && (cc1 == CondCode.SETNE)))
			{
				let xorL = mDAG.GetNode(ISD.XOR, n0, opVT, ll, lr);
				let xorR = mDAG.GetNode(ISD.XOR, n1, opVT, rl, rr);
				let or = mDAG.GetNode(ISD.OR, loc, opVT, xorL, xorR);
				let zero = mDAG.GetConstant(0, loc, opVT);
				return mDAG.GetSetCC(loc, type, or, zero, cc1);
			}
			// Turn compare of constants whose difference is 1 bit into add+and+setcc.
			if ((isAnd && (cc1 == CondCode.SETNE)) || (!isAnd && (cc1 == CondCode.SETEQ)))
			{
				// Match a shared variable operand and 2 non-opaque constant operands.
				bool MatchDiffPow2(ConstantSDNode c0, ConstantSDNode c1)
				{
					// The difference of the constants must be a single bit.
					let cMax = APInt.UMax(c0.APIntValue, c1.APIntValue);
					let cMin = APInt.UMin(c0.APIntValue, c1.APIntValue);
					return !c0.IsOpaque && !c1.IsOpaque && (cMax - cMin).IsPowerOf2;
				}
				if ((ll == rl) && SDPattern.MatchBinaryPredicate(lr, rr, scope => MatchDiffPow2))
				{
					// and/or (setcc X, CMax, ne), (setcc X, CMin, ne/eq) -->
					// setcc ((sub X, CMin), ~(CMax - CMin)), 0, ne/eq
					let max = mDAG.GetNode(ISD.UMAX, loc, opVT, lr, rr);
					let min = mDAG.GetNode(ISD.UMIN, loc, opVT, lr, rr);
					let offset = mDAG.GetNode(ISD.SUB, loc, opVT, ll, min);
					let diff = mDAG.GetNode(ISD.SUB, loc, opVT, max, min);
					let mask = mDAG.GetNot(loc, diff, opVT);
					let and = mDAG.GetNode(ISD.AND, loc, opVT, offset, mask);
					let zero = mDAG.GetConstant(0, loc, opVT);
					return mDAG.GetSetCC(loc, type, and, zero, cc0);
				}
			}
		}
		// Canonicalize equivalent operands to LL == RL.
		if ((ll == rr) && (lr == rl))
		{
			cc1 = cc1.Swapped;
			Swap!(rl, rr);
		}
		// (and (setcc X, Y, CC0), (setcc X, Y, CC1)) --> (setcc X, Y, NewCC)
		// (or  (setcc X, Y, CC0), (setcc X, Y, CC1)) --> (setcc X, Y, NewCC)
		if ((ll == rl) && (lr == rr))
		{
			let newCC = isAnd ? CondCode.And(cc0, cc1, opVT) : CondCode.Or(cc0, cc1, opVT);
			if ((newCC != CondCode.SETCC_INVALID) && (!mLegalOperations || (mTLI.IsCondCodeLegal(newCC, ll.SimpleType) && mTLI.IsOperationLegal(ISD.SETCC, opVT))))
				return mDAG.GetSetCC(loc, type, ll, lr, newCC);
		}
		return default;
	}

	bool ArebothOperandsNotSNan(SDValue operand1, SDValue operand2, SelectionDAG dag) => dag.IsKnownNeverSNaN(operand2) &&
		dag.IsKnownNeverSNaN(operand1);

	bool ArebothOperandsNotNan(SDValue operand1, SDValue operand2, SelectionDAG dag) => dag.IsKnownNeverNaN(operand2) && dag.IsKnownNeverNaN(operand1);

	/// Returns an appropriate FP min/max opcode for clamping operations.
	int GetMinMaxOpcodeForClamp(bool isMin, SDValue operand1, SDValue operand2, SelectionDAG dag, TargetLowering tli)
	{
		let type = operand1.Type;
		int32 ieeeOp = isMin ? ISD.FMINNUM_IEEE : ISD.FMAXNUM_IEEE;
		if (tli.IsOperationLegalOrCustom(ieeeOp, type) && ArebothOperandsNotNan(operand1, operand2, dag))
			return ieeeOp;
		int32 preferredOp = isMin ? ISD.FMINNUM : ISD.FMAXNUM;
		if (tli.IsOperationLegalOrCustom(preferredOp, type))
			return preferredOp;
		return ISD.DELETED_NODE;
	}

	/// FIXME: use FMINIMUMNUM if possible, such as for RISC-V.
	int GetMinMaxOpcodeForCompareFold(SDValue operand1, SDValue operand2, CondCode cc, int32 orAndOpcode, SelectionDAG dag, bool isFMAXNUMFMINNUMIEEE,
		bool isFMAXNUMFMINNUM)
	{
		// The optimization cannot be applied for all the predicates because
		// of the way FMINNUM/FMAXNUM and FMINNUM_IEEE/FMAXNUM_IEEE handle
		// NaNs. For FMINNUM_IEEE/FMAXNUM_IEEE, the optimization cannot be
		// applied at all if one of the operands is a signaling NaN.
		// It is safe to use FMINNUM_IEEE/FMAXNUM_IEEE if all the operands
		// are non NaN values.
		if ((((cc == CondCode.SETLT) || (cc == CondCode.SETLE)) && (orAndOpcode == ISD.OR)) || (((cc == CondCode.SETGT) || (cc == CondCode.SETGE)) &&
			(orAndOpcode == ISD.AND)))
			return (ArebothOperandsNotNan(operand1, operand2, dag) && isFMAXNUMFMINNUMIEEE) ? ISD.FMINNUM_IEEE : ISD.DELETED_NODE;
		if ((((cc == CondCode.SETGT) || (cc == CondCode.SETGE)) && (orAndOpcode == ISD.OR)) || (((cc == CondCode.SETLT) || (cc == CondCode.SETLE)) &&
			(orAndOpcode == ISD.AND)))
			return (ArebothOperandsNotNan(operand1, operand2, dag) && isFMAXNUMFMINNUMIEEE) ? ISD.FMAXNUM_IEEE : ISD.DELETED_NODE;
		// Both FMINNUM/FMAXNUM and FMINNUM_IEEE/FMAXNUM_IEEE handle quiet
		// NaNs in the same way. But, FMINNUM/FMAXNUM and FMINNUM_IEEE/
		// FMAXNUM_IEEE handle signaling NaNs differently. If we cannot prove
		// that there are not any sNaNs, then the optimization is not valid
		// for FMINNUM_IEEE/FMAXNUM_IEEE. In the presence of sNaNs, we apply
		// the optimization using FMINNUM/FMAXNUM for the following cases. If
		// we can prove that we do not have any sNaNs, then we can do the
		// optimization using FMINNUM_IEEE/FMAXNUM_IEEE for the following
		// cases.
		if ((((cc == CondCode.SETOLT) || (cc == CondCode.SETOLE)) && (orAndOpcode == ISD.OR)) || (((cc == CondCode.SETUGT) || (cc == CondCode.SETUGE)) &&
			(orAndOpcode == ISD.AND)))
		{
			return isFMAXNUMFMINNUM ? ISD.FMINNUM : ((ArebothOperandsNotSNan(operand1, operand2, dag) &&
				isFMAXNUMFMINNUMIEEE) ? ISD.FMINNUM_IEEE : ISD.DELETED_NODE);
		}
		if ((((cc == CondCode.SETOGT) || (cc == CondCode.SETOGE)) && (orAndOpcode == ISD.OR)) || (((cc == CondCode.SETULT) || (cc == CondCode.SETULE)) &&
			(orAndOpcode == ISD.AND)))
		{
			return isFMAXNUMFMINNUM ? ISD.FMAXNUM : ((ArebothOperandsNotSNan(operand1, operand2, dag) &&
				isFMAXNUMFMINNUMIEEE) ? ISD.FMAXNUM_IEEE : ISD.DELETED_NODE);
		}
		return ISD.DELETED_NODE;
	}

	SDValue FoldAndOrOfSETCC(SDNode logicOp, SelectionDAG dag)
	{
		// TODO: Search past casts/truncates.
		let lhs = logicOp[0];
		let rhs = logicOp[1];
		if ((lhs.mNode.mOpcode != ISD.SETCC) || (rhs.mNode.mOpcode != ISD.SETCC) || !lhs.mNode.HasOneUse || !rhs.mNode.HasOneUse)
			return default;
		let tli = dag.mTLI;
		let targetPreference = tli.IsDesirableToCombineLogicOpOfSETCC(logicOp, lhs.mNode, rhs.mNode);
		let lhs0 = lhs.mNode[0];
		let rhs0 = rhs.mNode[0];
		let lhs1 = lhs.mNode[1];
		let rhs1 = rhs.mNode[1];
		// TODO: We don't actually need a splat here, for vectors we just need the
		// invariants to hold for each element.
		let lhs1c = SDPattern.IsConstOrConstSplat(lhs1);
		let rhs1c = SDPattern.IsConstOrConstSplat(rhs1);
		let ccl = ((CondCodeSDNode)lhs[2].mNode).mCondition;
		let ccr = ((CondCodeSDNode)rhs[2].mNode).mCondition;
		let type = logicOp.GetType(0);
		let opVT = lhs0.Type;
		SDLoc loc = logicOp;
		// Check if the operands of an and/or operation are comparisons and if they
		// compare against the same value. Replace the and/or-cmp-cmp sequence with
		// min/max cmp sequence. If LHS1 is equal to RHS1, then the or-cmp-cmp
		// sequence will be replaced with min-cmp sequence:
		// (LHS0 < LHS1) | (RHS0 < RHS1) -> min(LHS0, RHS0) < LHS1
		// and and-cmp-cmp will be replaced with max-cmp sequence:
		// (LHS0 < LHS1) & (RHS0 < RHS1) -> max(LHS0, RHS0) < LHS1
		// The optimization does not work for `==` or `!=` .
		// The two comparisons should have either the same predicate or the
		// predicate of one of the comparisons is the opposite of the other one.
		let isFMAXNUMFMINNUMIEEE = tli.IsOperationLegal(ISD.FMAXNUM_IEEE, opVT) && tli.IsOperationLegal(ISD.FMINNUM_IEEE, opVT);
		let isFMAXNUMFMINNUM = tli.IsOperationLegalOrCustom(ISD.FMAXNUM, opVT) && tli.IsOperationLegalOrCustom(ISD.FMINNUM, opVT);
		if (((opVT.IsInteger && tli.IsOperationLegal(ISD.UMAX, opVT) && tli.IsOperationLegal(ISD.SMAX, opVT) && tli.IsOperationLegal(ISD.UMIN, opVT) &&
			tli.IsOperationLegal(ISD.SMIN, opVT)) || (opVT.IsFloatingPoint && (isFMAXNUMFMINNUMIEEE || isFMAXNUMFMINNUM))) && !ccl.IsIntEquality &&
			!ccl.IsFPEquality && (ccl != CondCode.SETFALSE) && (ccl != CondCode.SETO) && (ccl != CondCode.SETUO) && (ccl != CondCode.SETTRUE) &&
			((ccl == ccr) || (ccl == ccr.Swapped)))
		{
			SDValue commonValue = default;
			SDValue operand1 = default;
			SDValue operand2 = default;
			var cc = CondCode.SETCC_INVALID;
			if (ccl == ccr)
			{
				if (lhs0 == rhs0)
				{
					commonValue = lhs0;
					operand1 = lhs1;
					operand2 = rhs1;
					cc = ccl.Swapped;
				}
				else if (lhs1 == rhs1)
				{
					commonValue = lhs1;
					operand1 = lhs0;
					operand2 = rhs0;
					cc = ccl;
				}
			}
			else
			{
				if (lhs0 == rhs1)
				{
					commonValue = lhs0;
					operand1 = lhs1;
					operand2 = rhs0;
					cc = ccr;
				}
				else if (rhs0 == lhs1)
				{
					commonValue = lhs1;
					operand1 = lhs0;
					operand2 = rhs1;
					cc = ccl;
				}
			}
			// Don't do this transform for sign bit tests. Let foldLogicOfSetCCs
			// handle it using OR/AND.
			if ((cc == CondCode.SETLT) && SDPattern.IsNullOrNullSplat(commonValue))
				cc = CondCode.SETCC_INVALID;
			else if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesOrAllOnesSplat(commonValue))
				cc = CondCode.SETCC_INVALID;
			if (cc != CondCode.SETCC_INVALID)
			{
				int32 newOpcode = ISD.DELETED_NODE;
				let isSigned = cc.IsSignedInt;
				if (opVT.IsInteger)
				{
					let isLess = (cc == CondCode.SETLE) || (cc == CondCode.SETULE) || (cc == CondCode.SETLT) || (cc == CondCode.SETULT);
					let isOr = logicOp.mOpcode == ISD.OR;
					if (isLess == isOr)
						newOpcode = isSigned ? ISD.SMIN : ISD.UMIN;
					else
						newOpcode = isSigned ? ISD.SMAX : ISD.UMAX;
				}
				else if (opVT.IsFloatingPoint)
					newOpcode = (int32)(GetMinMaxOpcodeForCompareFold(operand1, operand2, cc, logicOp.mOpcode, dag, isFMAXNUMFMINNUMIEEE, isFMAXNUMFMINNUM));
				if (newOpcode != ISD.DELETED_NODE)
				{
					let minMaxValue = dag.GetNode(newOpcode, loc, opVT, operand1, operand2);
					return dag.GetSetCC(loc, type, minMaxValue, commonValue, cc);
				}
			}
		}
		if ((lhs0 == lhs1) && (rhs0 == rhs1) && (ccl == ccr) && (lhs0.Type == rhs0.Type) && (((logicOp.mOpcode == ISD.AND) &&
			(ccl == CondCode.SETO)) || ((logicOp.mOpcode == ISD.OR) && (ccl == CondCode.SETUO))))
			return dag.GetSetCC(loc, type, lhs0, rhs0, ccl);
		if (targetPreference == .None)
			return default;
		if ((ccl == ccr) && (ccl == ((logicOp.mOpcode == ISD.AND) ? CondCode.SETNE : CondCode.SETEQ)) && (lhs0 == rhs0) && (lhs1c != null) &&
			(rhs1c != null) && opVT.IsInteger)
		{
			let apLhs = lhs1c.APIntValue;
			let apRhs = rhs1c.APIntValue;
			// Preference is to use ISD::ABS or we already have an ISD::ABS (in which
			// case this is just a compare).
			if ((apLhs == -apRhs) && ((targetPreference.Has(.ABS)) || dag.DoesNodeExist(ISD.ABS, dag.GetVTList(opVT), SDValue[?](lhs0))))
			{
				let c = apLhs.IsNegative ? apRhs : apLhs;
				// (icmp eq A, C) | (icmp eq A, -C)
				//    -> (icmp eq Abs(A), C)
				// (icmp ne A, C) & (icmp ne A, -C)
				//    -> (icmp ne Abs(A), C)
				let absOp = dag.GetNode(ISD.ABS, loc, opVT, lhs0);
				return dag.GetNode(ISD.SETCC, loc, type, absOp, dag.GetConstant(c, loc, opVT), lhs[2]);
			}
			else if (targetPreference.Has(.AddAnd | .NotAnd))
			{
				// AndOrSETCCFoldKind::AddAnd:
				// A == C0 | A == C1
				//  IF IsPow2(smax(C0, C1)-smin(C0, C1))
				//    -> ((A - smin(C0, C1)) & ~(smax(C0, C1)-smin(C0, C1))) == 0
				// A != C0 & A != C1
				//  IF IsPow2(smax(C0, C1)-smin(C0, C1))
				//    -> ((A - smin(C0, C1)) & ~(smax(C0, C1)-smin(C0, C1))) != 0
				// AndOrSETCCFoldKind::NotAnd:
				// A == C0 | A == C1
				//  IF smax(C0, C1) == -1 AND IsPow2(smax(C0, C1) - smin(C0, C1))
				//    -> ~A & smin(C0, C1) == 0
				// A != C0 & A != C1
				//  IF smax(C0, C1) == -1 AND IsPow2(smax(C0, C1) - smin(C0, C1))
				//    -> ~A & smin(C0, C1) != 0
				let maxC = APInt.SMax(apRhs, apLhs);
				let minC = APInt.SMin(apRhs, apLhs);
				let dif = maxC - minC;
				if (!dif.IsZero && dif.IsPowerOf2)
				{
					if (maxC.IsAllOnes && (targetPreference.Has(.NotAnd)))
					{
						let notOp = dag.GetNot(loc, lhs0, opVT);
						let andOp = dag.GetNode(ISD.AND, loc, opVT, notOp, dag.GetConstant(minC, loc, opVT));
						return dag.GetNode(ISD.SETCC, loc, type, andOp, dag.GetConstant(0, loc, opVT), lhs[2]);
					}
					else if (targetPreference.Has(.AddAnd))
					{
						let addOp = dag.GetNode(ISD.ADD, loc, opVT, lhs0, dag.GetConstant(-minC, loc, opVT));
						let andOp = dag.GetNode(ISD.AND, loc, opVT, addOp, dag.GetConstant(~dif, loc, opVT));
						return dag.GetNode(ISD.SETCC, loc, type, andOp, dag.GetConstant(0, loc, opVT), lhs[2]);
					}
				}
			}
		}
		return default;
	}

	/// Combine `(select c, (X & 1), 0)` -> `(and (zext c), X)`.
	/// We canonicalize to the `select` form in the middle end, but the `and` form
	/// gets better codegen and all tested targets (arm, x86, riscv)
	SDValue CombineSelectAsExtAnd(SDValue cond, SDValue t, SDValue f, SDLoc loc, SelectionDAG dag)
	{
		let tli = dag.mTLI;
		if (!SDPattern.IsNullConstant(f))
			return default;
		let condVT = cond.Type;
		if (tli.GetBooleanContents(condVT) != BooleanContent.ZeroOrOne)
			return default;
		if (t.Opcode != ISD.AND)
			return default;
		if (!SDPattern.IsOneConstant(t[1]))
			return default;
		let opVT = t.Type;
		let condMask = (opVT == condVT) ? cond : dag.GetBoolExtOrTrunc(cond, loc, opVT, condVT);
		return dag.GetNode(ISD.AND, loc, opVT, condMask, t[0]);
	}

	/// This contains all DAGCombine rules which reduce two values combined by
	/// an And operation to a single value. This makes them reusable in the context
	/// of visitSELECT(). Rules involving constants are not included as
	/// visitSELECT() already handles those cases.
	SDValue VisitANDLike(SDValue n0, SDValue n1, SDNode n)
	{
		var n0;
		var n1;
		let type = n1.Type;
		SDLoc loc = n;
		// fold (and x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		let v = FoldLogicOfSetCCs(true, n0, n1, loc);
		if (v.IsValid)
			return v;
		// Canonicalize:
		//   and(x, add) -> and(add, x)
		if (n1.Opcode == ISD.ADD)
			Swap!(n0, n1);
		// TODO: Rewrite this to return a new 'AND' instead of using CombineTo.
		if ((n0.Opcode == ISD.ADD) && (n1.Opcode == ISD.SRL) && type.IsScalarInteger && (type.Bits <= 64) && n0.mNode.HasOneUse)
		{
			if (let addi = n0[1].mNode as ConstantSDNode)
			{
				if (let srli = n1[1].mNode as ConstantSDNode)
				{
					// Look for (and (add x, c1), (lshr y, c2)). If C1 wasn't a legal
					// immediate for an add, but it is legal if its top c2 bits are set,
					// transform the ADD so the immediate doesn't need to be materialized
					// in a register.
					var addc = addi.APIntValue;
					let srlc = srli.APIntValue;
					if ((addc.SignificantBits <= 64) && srlc.ULt((uint64)type.Bits) && !mTLI.IsLegalAddImmediate(addc.SExtValue))
					{
						let mask = APInt.HighBitsSet(type.Bits, (int)srlc.ZExtValue);
						if (mDAG.MaskedValueIsZero(n0[1], mask))
						{
							addc |= mask;
							if (mTLI.IsLegalAddImmediate(addc.SExtValue))
							{
								SDLoc dl0 = n0;
								let newAdd = mDAG.GetNode(ISD.ADD, dl0, type, n0[0], mDAG.GetConstant(addc, loc, type));
								CombineTo(n0.mNode, newAdd);
								// Return N so it doesn't get rechecked!
								return SDValue(n, 0);
							}
						}
					}
				}
			}
		}
		return default;
	}

	bool IsAndLoadExtLoad(ConstantSDNode andC, LoadSDNode loadN, EVT loadResultTy, ref EVT extVT)
	{
		if (!andC.APIntValue.IsMask)
			return false;
		let activeBits = andC.APIntValue.CountTrailingOnes();
		extVT = EVT.Integer(activeBits);
		let loadedVT = loadN.mMemoryVT;
		if ((extVT == loadedVT) && (!mLegalOperations || mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, loadResultTy, extVT)))
		{
			// ZEXTLOAD will match without needing to change the size of the value being
			// loaded.
			return true;
		}
		// Do not change the width of a volatile or atomic loads.
		if (!loadN.IsSimple)
			return false;
		// Do not generate loads of non-round integer types since these can
		// be expensive (and would be wrong if the type is not byte sized).
		if (!loadedVT.BitsGT(extVT) || !extVT.IsRound)
			return false;
		if (mLegalOperations && !mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, loadResultTy, extVT))
			return false;
		if (!mTLI.ShouldReduceLoadWidth(loadN, LoadExtType.ZExtLoad, extVT, 0))
			return false;
		return true;
	}

	bool IsLegalNarrowLdSt(LSBaseSDNode ldst, LoadExtType extType, ref EVT memVT, int shAmt = 0)
	{
		if (ldst == null)
			return false;
		// Only allow byte offsets.
		if ((shAmt % 8) != 0)
			return false;
		int byteShAmt = shAmt / 8;
		// Do not generate loads of non-round integer types since these can
		// be expensive (and would be wrong if the type is not byte sized).
		if (!memVT.IsRound)
			return false;
		// Don't change the width of a volatile or atomic loads.
		if (!ldst.IsSimple)
			return false;
		let ldStMemVT = ldst.mMemoryVT;
		// Bail out when changing the scalable property, since we can't be sure that
		// we're actually narrowing here.
		if (ldStMemVT.IsScalableVector != memVT.IsScalableVector)
			return false;
		// Verify that we are actually reducing a load width here.
		if (ldStMemVT.BitsLT(memVT))
			return false;
		// Ensure that this isn't going to produce an unsupported memory access.
		if (shAmt != 0)
		{
			let ldstAlign = ldst.Align;
			let narrowAlign = MathExtras.CommonAlignment(ldstAlign, (uint64)byteShAmt);
			if (!mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, memVT, ldst.AddressSpace, narrowAlign, ldst.mMMO.mFlags, ?))
				return false;
		}
		// It's not possible to generate a constant of extended or untyped type.
		let ptrType = ldst.BasePtr.Type;
		if ((ptrType == MVT.Untyped) || ptrType.IsExtended)
			return false;
		if (ldst is LoadSDNode)
		{
			let load = (LoadSDNode)ldst;
			// Don't transform one with multiple uses, this would require adding a new
			// load.
			if (!(SDValue(load, 0).HasOneUse))
				return false;
			if (mLegalOperations && !mTLI.IsLoadExtLegal(extType, load.GetType(0), memVT))
				return false;
			// For the transform to be legal, the load must produce only two values
			// (the value loaded and the chain).  Don't transform a pre-increment
			// load, for example, which produces an extra value.  Otherwise the
			// transformation is not equivalent, and the downstream logic to replace
			// uses gets things wrong.
			if (load.NumValues > 2)
				return false;
			// If the load that we're shrinking is an extload and we're not just
			// discarding the extension we can't simply shrink the load. Bail.
			// TODO: It would be possible to merge the extensions in some cases.
			if ((load.ExtensionType != LoadExtType.NonExtLoad) && (load.mMemoryVT.Bits < (memVT.Bits + shAmt)))
				return false;
			if (!mTLI.ShouldReduceLoadWidth(load, extType, memVT, byteShAmt))
				return false;
		}
		else
		{
			let store = (StoreSDNode)ldst;
			// Can't write outside the original store
			if (store.mMemoryVT.Bits < (memVT.Bits + shAmt))
				return false;
			if (mLegalOperations && !mTLI.IsTruncStoreLegal(store.Val.Type, memVT))
				return false;
		}
		return true;
	}

	bool SearchForAndLoads(SDNode n, List<LoadSDNode> loads, HashSet<SDNode> nodesWithConsts, ConstantSDNode mask, ref SDNode nodeToMask)
	{
		// Recursively search for the operands, looking for loads which can be
		// narrowed.
		for (let op in n.Operands)
		{
			if (op.Type.IsVector)
				return false;
			// Some constants may need fixing up later if they are too large.
			if (let c = op.mNode as ConstantSDNode)
			{
				if (!c.APIntValue.IsSubsetOf(mask.APIntValue))
					nodesWithConsts.Add(n);
				continue;
			}
			if (!op.HasOneUse)
				return false;
			switch (op.Opcode)
			{
			case ISD.LOAD:
				let load = (LoadSDNode)op.mNode;
				EVT extVT = default;
				if (IsAndLoadExtLoad(mask, load, load.GetType(0), ref extVT) && IsLegalNarrowLdSt(load, LoadExtType.ZExtLoad, ref extVT))
				{
					// ZEXTLOAD is already small enough.
					if ((load.ExtensionType == LoadExtType.ZExtLoad) && extVT.BitsGE(load.mMemoryVT))
						continue;
					// Use LE to convert equal sized loads to zext.
					if (extVT.BitsLE(load.mMemoryVT))
						loads.Add(load);
					continue;
				}
				return false;
			case ISD.ZERO_EXTEND, ISD.AssertZext:
				let activeBits = mask.APIntValue.CountTrailingOnes();
				let extVT = EVT.Integer(activeBits);
				let type = (op.Opcode == ISD.AssertZext) ? ((VTSDNode)op[1].mNode).mVT : op[0].Type;
				// We can accept extending nodes if the mask is wider or an equal
				// width to the original type.
				if (extVT.BitsGE(type))
					continue;
			case ISD.OR, ISD.XOR, ISD.AND:
				if (!SearchForAndLoads(op.mNode, loads, nodesWithConsts, mask, ref nodeToMask))
					return false;
				continue;
			}
			// Allow one node which will masked along with any loads found.
			if (nodeToMask != null)
				return false;
			// Also ensure that the node to be masked only produces one data result.
			nodeToMask = op.mNode;
			if (nodeToMask.NumValues > 1)
			{
				var hasValue = false;
				let e = nodeToMask.NumValues;
				for (int i = 0; i < e; i++)
				{
					let type = SDValue(nodeToMask, i).SimpleType;
					if ((type != MVT.Glue) && (type != MVT.Other))
					{
						if (hasValue)
						{
							nodeToMask = null;
							return false;
						}
						hasValue = true;
					}
				}
			}
		}
		return true;
	}

	bool BackwardsPropagateMask(SDNode n)
	{
		let mask = n[1].mNode as ConstantSDNode;
		if (mask == null)
			return false;
		if (!mask.APIntValue.IsMask)
			return false;
		// No need to do anything if the and directly uses a load.
		if (n[0].mNode is LoadSDNode)
			return false;
		let loads = scope List<LoadSDNode>();
		let nodesWithConsts = scope HashSet<SDNode>();
		SDNode fixupNode = null;
		if (SearchForAndLoads(n, loads, nodesWithConsts, mask, ref fixupNode))
		{
			if (loads.IsEmpty)
				return false;
			let maskOp = n[1];
			// If it exists, fixup the single node we allow in the tree that needs
			// masking.
			if (fixupNode != null)
			{
				let and = mDAG.GetNode(ISD.AND, fixupNode, fixupNode.GetType(0), SDValue(fixupNode, 0), maskOp);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(fixupNode, 0), and);
				if (and.Opcode == ISD.AND)
					mDAG.UpdateNodeOperands(and.mNode, SDValue(fixupNode, 0), maskOp);
			}
			// Narrow any constants that need it.
			for (let logicN in nodesWithConsts)
			{
				var op0 = logicN[0];
				var op1 = logicN[1];
				// We only need to fix AND if both inputs are constants. And we only need
				// to fix one of the constants.
				if ((logicN.mOpcode == ISD.AND) && (!(op0.mNode is ConstantSDNode) || !(op1.mNode is ConstantSDNode)))
					continue;
				if ((op0.mNode is ConstantSDNode) && (logicN.mOpcode != ISD.AND))
					op0 = mDAG.GetNode(ISD.AND, op0, op0.Type, op0, maskOp);
				if (op1.mNode is ConstantSDNode)
					op1 = mDAG.GetNode(ISD.AND, op1, op1.Type, op1, maskOp);
				if ((op0.mNode is ConstantSDNode) && !(op1.mNode is ConstantSDNode))
					Swap!(op0, op1);
				mDAG.UpdateNodeOperands(logicN, op0, op1);
			}
			// Create narrow loads.
			for (let load in loads)
			{
				var and = mDAG.GetNode(ISD.AND, load, load.GetType(0), SDValue(load, 0), maskOp);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(load, 0), and);
				if (and.Opcode == ISD.AND)
					and = SDValue(mDAG.UpdateNodeOperands(and.mNode, SDValue(load, 0), maskOp), 0);
				let newLoad = ReduceLoadWidth(and.mNode);
				CombineTo(load, newLoad, newLoad.GetValue(1));
			}
			mDAG.ReplaceAllUsesWith(n, n[0].mNode);
			return true;
		}
		return false;
	}

	/// Unfold
	///    x &  (-1 'logical shift' y)
	/// To
	///    (x 'opposite logical shift' y) 'logical shift' y
	/// if it is better for performance.
	SDValue UnfoldExtremeBitClearingToShifts(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		// Do we actually prefer shifts over mask?
		if (!mTLI.ShouldFoldMaskToVariableShiftPair(n0))
			return default;
		// Try to match  (-1 '[outer] logical shift' y)
		int32 outerShift = 0;
		int32 innerShift = 0;
		// The opposite direction to the OuterShift.
		SDValue y = default;
		// Shift amount.
		bool MatchMask(SDValue m)
		{
			if (!m.HasOneUse)
				return false;
			outerShift = m.mNode.mOpcode;
			if (outerShift == ISD.SHL)
				innerShift = ISD.SRL;
			else if (outerShift == ISD.SRL)
				innerShift = ISD.SHL;
			else
				return false;
			if (!SDPattern.IsAllOnesConstant(m.mNode[0]))
				return false;
			y = m.mNode[1];
			return true;
		}
		SDValue x = default;
		if (MatchMask(n1))
			x = n0;
		else if (MatchMask(n0))
			x = n1;
		else
			return default;
		SDLoc loc = n;
		let type = n.GetType(0);
		//     tmp = x   'opposite logical shift' y
		let t0 = mDAG.GetNode(innerShift, loc, type, x, y);
		//     ret = tmp 'logical shift' y
		let t1 = mDAG.GetNode(outerShift, loc, type, t0, y);
		return t1;
	}

	/// Try to replace shift/logic that tests if a bit is clear with mask + setcc.
	/// For a target with a bit test, this is expected to become test + set and save
	/// at least 1 instruction.
	SDValue CombineShiftAnd1ToBitTest(SDNode and, SelectionDAG dag)
	{
		// Look through an optional extension.
		var and0 = and[0];
		let and1 = and[1];
		if ((and0.Opcode == ISD.ANY_EXTEND) && and0.HasOneUse)
			and0 = and0[0];
		if (!SDPattern.IsOneConstant(and1) || !and0.HasOneUse)
			return default;
		var src = and0;
		// Attempt to find a 'not' op.
		// TODO: Should we favor test+set even without the 'not' op?
		var foundNot = false;
		if (SDPattern.IsBitwiseNot(src))
		{
			foundNot = true;
			src = src[0];
			// Look though an optional truncation. The source operand may not be the
			// same type as the original 'and', but that is ok because we are masking
			// off everything but the low bit.
			if ((src.Opcode == ISD.TRUNCATE) && src.HasOneUse)
				src = src[0];
		}
		// Match a shift-right by constant.
		if ((src.Opcode != ISD.SRL) || !src.HasOneUse)
			return default;
		// This is probably not worthwhile without a supported type.
		let srcVT = src.Type;
		let tli = dag.mTLI;
		if (!tli.IsTypeLegal(srcVT))
			return default;
		// We might have looked through casts that make this transform invalid.
		int bitWidth = srcVT.ScalarBits;
		var shiftAmt = src[1];
		let shiftAmtC = shiftAmt.mNode as ConstantSDNode;
		if ((shiftAmtC == null) || !shiftAmtC.APIntValue.ULt((uint64)bitWidth))
			return default;
		// Set source to shift source.
		src = src[0];
		// Try again to find a 'not' op.
		// TODO: Should we favor test+set even with two 'not' ops?
		if (!foundNot)
		{
			if (!SDPattern.IsBitwiseNot(src))
				return default;
			src = src[0];
		}
		if (!tli.HasBitTest(src, shiftAmt))
			return default;
		// Turn this into a bit-test pattern using mask op + setcc:
		// and (not (srl X, C)), 1 --> (and X, 1<<C) == 0
		// and (srl (not X), C)), 1 --> (and X, 1<<C) == 0
		SDLoc loc = and;
		let x = dag.GetZExtOrTrunc(src, loc, srcVT);
		let ccvt = tli.GetSetCCResultType(dag.mDataLayout, srcVT);
		let mask = dag.GetConstant(APInt.OneBit(bitWidth, (int)shiftAmtC.ZExtValue), loc, srcVT);
		let newAnd = dag.GetNode(ISD.AND, loc, srcVT, x, mask);
		let zero = dag.GetConstant(0, loc, srcVT);
		let setcc = dag.GetSetCC(loc, ccvt, newAnd, zero, CondCode.SETEQ);
		return dag.GetZExtOrTrunc(setcc, loc, and.GetType(0));
	}

	/// For targets that support usubsat, match a bit-hack form of that operation
	/// that ends in 'and' and convert it.
	SDValue FoldAndToUsubsat(SDNode n, SelectionDAG dag, SDLoc loc)
	{
		let type = n.GetType(0);
		int bitWidth = type.ScalarBits;
		let signMask = APInt.SignedMin(bitWidth);
		// (i8 X ^ 128) & (i8 X s>> 7) --> usubsat X, 128
		// (i8 X + 128) & (i8 X s>> 7) --> usubsat X, 128
		// xor/add with SMIN (signmask) are logically equivalent.
		SDValue x = default;
		if (!SDMatch(n, m_And(m_OneUse(m_Xor(m_Value(ref x), m_SpecificInt(signMask))), m_OneUse(m_Sra(m_Deferred(ref x),
			m_SpecificInt((uint64)(bitWidth - 1)))))) && !SDMatch(n, m_And(m_OneUse(m_Add(m_Value(ref x), m_SpecificInt(signMask))),
			m_OneUse(m_Sra(m_Deferred(ref x), m_SpecificInt((uint64)(bitWidth - 1)))))))
			return default;
		return dag.GetNode(ISD.USUBSAT, loc, type, x, dag.GetConstant(signMask, loc, type));
	}

	/// Given a bitwise logic operation N with a matching bitwise logic operand,
	/// fold a pattern where 2 of the source operands are identically shifted
	/// values. For example:
	/// ((X0 << Y) | Z) | (X1 << Y) --> ((X0 | X1) << Y) | Z
	SDValue FoldLogicOfShifts(SDNode n, SDValue logicOp, SDValue shiftOp, SelectionDAG dag)
	{
		int32 logicOpcode = n.mOpcode;
		if (!logicOp.HasOneUse || !shiftOp.HasOneUse)
			return default;
		// Match another bitwise logic op and a shift.
		int32 shiftOpcode = shiftOp.Opcode;
		if ((logicOp.Opcode != logicOpcode) || !((shiftOpcode == ISD.SHL) || (shiftOpcode == ISD.SRL) || (shiftOpcode == ISD.SRA)))
			return default;
		// Match another shift op inside the first logic operand. Handle both commuted
		// possibilities.
		// LOGIC (LOGIC (SH X0, Y), Z), (SH X1, Y) --> LOGIC (SH (LOGIC X0, X1), Y), Z
		// LOGIC (LOGIC Z, (SH X0, Y)), (SH X1, Y) --> LOGIC (SH (LOGIC X0, X1), Y), Z
		let x1 = shiftOp[0];
		let y = shiftOp[1];
		SDValue x0 = default;
		SDValue z = default;
		if ((logicOp[0].Opcode == shiftOpcode) && (logicOp[0][1] == y))
		{
			x0 = logicOp[0][0];
			z = logicOp[1];
		}
		else if ((logicOp[1].Opcode == shiftOpcode) && (logicOp[1][1] == y))
		{
			x0 = logicOp[1][0];
			z = logicOp[0];
		}
		else
			return default;
		let type = n.GetType(0);
		SDLoc loc = n;
		let logicX = dag.GetNode(logicOpcode, loc, type, x0, x1);
		let newShift = dag.GetNode(shiftOpcode, loc, type, logicX, y);
		return dag.GetNode(logicOpcode, loc, type, newShift, z);
	}

	/// Given a tree of logic operations with shape like
	/// (LOGIC (LOGIC (X, Y), LOGIC (Z, Y)))
	/// try to match and fold shift operations with the same shift amount.
	/// For example:
	/// LOGIC (LOGIC (SH X0, Y), Z), (LOGIC (SH X1, Y), W) -->
	/// --> LOGIC (SH (LOGIC X0, X1), Y), (LOGIC Z, W)
	SDValue FoldLogicTreeOfShifts(SDNode n, SDValue leftHand, SDValue rightHand, SelectionDAG dag)
	{
		int32 logicOpcode = n.mOpcode;
		if ((leftHand.Opcode != logicOpcode) || (rightHand.Opcode != logicOpcode))
			return default;
		if (!leftHand.HasOneUse || !rightHand.HasOneUse)
			return default;
		// Try to match one of following patterns:
		// LOGIC (LOGIC (SH X0, Y), Z), (LOGIC (SH X1, Y), W)
		// LOGIC (LOGIC (SH X0, Y), Z), (LOGIC W, (SH X1, Y))
		// Note that foldLogicOfShifts will handle commuted versions of the left hand
		// itself.
		SDValue combinedShifts = default;
		SDValue w = default;
		let r0 = rightHand[0];
		let r1 = rightHand[1];
		if ((combinedShifts = FoldLogicOfShifts(n, leftHand, r0, dag)).IsValid)
			w = r1;
		else if ((combinedShifts = FoldLogicOfShifts(n, leftHand, r1, dag)).IsValid)
			w = r0;
		else
			return default;
		let type = n.GetType(0);
		SDLoc loc = n;
		return dag.GetNode(logicOpcode, loc, type, combinedShifts, w);
	}

	/// Fold "masked merge" expressions like `(m & x) | (~m & y)` and its DeMorgan
	/// variant `(~m | x) & (m | y)` into the equivalent `((x ^ y) & m) ^ y)`
	/// pattern. This is typically a better representation for targets without a
	/// fused "and-not" operation.
	SDValue FoldMaskedMerge(SDNode node, SelectionDAG dag, TargetLowering tli, SDLoc loc)
	{
		// Note that masked-merge variants using XOR or ADD expressions are
		// normalized to OR by InstCombine so we only check for OR or AND.
		// If the target supports and-not, don't fold this.
		if (tli.HasAndNot(SDValue(node, 0)))
			return default;
		SDValue m = default;
		SDValue x = default;
		SDValue y = default;
		if (SDMatch(node, m_Or(m_OneUse(m_And(m_OneUse(m_Not(m_Value(ref m))), m_Value(ref y))), m_OneUse(m_And(m_Deferred(ref m), m_Value(ref x))))) ||
			SDMatch(node, m_And(m_OneUse(m_Or(m_OneUse(m_Not(m_Value(ref m))), m_Value(ref x))), m_OneUse(m_Or(m_Deferred(ref m), m_Value(ref y))))))
		{
			let type = m.Type;
			let xor = dag.GetNode(ISD.XOR, loc, type, x, y);
			let and = dag.GetNode(ISD.AND, loc, type, xor, m);
			return dag.GetNode(ISD.XOR, loc, type, and, y);
		}
		return default;
	}

	SDValue VisitAND(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n1.Type;
		SDLoc loc = n;
		// x & x --> x
		if (n0 == n1)
			return n0;
		// fold (and c1, c2) -> c1&c2
		let c = mDAG.FoldConstantArithmetic(ISD.AND, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.AND, loc, type, n1, n0);
		if (AreBitwiseNotOfEachother(n0, n1))
			return mDAG.GetConstant(APInt.Zero(type.ScalarBits), loc, type);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (and x, 0) -> 0, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return mDAG.GetConstant(APInt.Zero(n1.ScalarBits), loc, n1.Type);
			// fold (and x, -1) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllOnes(n1.mNode))
				return n0;
			// fold (and (masked_load) (splat_vec (x, ...))) to zext_masked_load
			let frozen = n0.Opcode == ISD.FREEZE;
			let mLoad = (frozen ? n0[0] : n0).mNode as MaskedLoadSDNode;
			let splat = SDPattern.IsConstOrConstSplat(n1, true, true);
			if ((mLoad != null) && (mLoad.ExtensionType == LoadExtType.ExtLoad) && (splat != null))
			{
				let memVT = mLoad.mMemoryVT;
				if (mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, type, memVT))
				{
					// For this AND to be a zero extension of the masked load the elements
					// of the BuildVec must mask the bottom bits of the extended element
					// type
					if (splat.APIntValue.IsMaskOf(memVT.ScalarBits))
					{
						let newLoad = mDAG.GetMaskedLoad(type, loc, mLoad.Chain, mLoad.BasePtr, mLoad.Offset, mLoad.Mask, mLoad.PassThru, memVT, mLoad.mMMO,
							mLoad.AddressingMode, LoadExtType.ZExtLoad, mLoad.IsExpandingLoad);
						CombineTo(n, frozen ? n0 : newLoad);
						CombineTo(mLoad, newLoad, newLoad.GetValue(1));
						return SDValue(n, 0);
					}
				}
			}
		}
		// fold (and x, -1) -> x
		if (SDPattern.IsAllOnesConstant(n1))
			return n0;
		// if (and x, c) is known to be zero, return 0
		int bitWidth = type.ScalarBits;
		let n1c = SDPattern.IsConstOrConstSplat(n1);
		if ((n1c != null) && mDAG.MaskedValueIsZero(SDValue(n, 0), APInt.AllOnes(bitWidth)))
			return mDAG.GetConstant(0, loc, type);
		let r = FoldAndOrOfSETCC(n, mDAG);
		if (r.IsValid)
			return r;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// reassociate and
		let rand = ReassociateOps(ISD.AND, loc, n0, n1, n.mFlags);
		if (rand.IsValid)
			return rand;
		// Fold and(vecreduce(x), vecreduce(y)) -> vecreduce(and(x, y))
		let sd = ReassociateReduction(ISD.VECREDUCE_AND, ISD.AND, loc, type, n0, n1);
		if (sd.IsValid)
			return sd;
		// fold (and (or x, C), D) -> D if (C & D) == D
		bool MatchSubset(ConstantSDNode lhs, ConstantSDNode rhs) => rhs.APIntValue.IsSubsetOf(lhs.APIntValue);
		if ((n0.Opcode == ISD.OR) && SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchSubset))
			return n1;
		if ((n1c != null) && (n0.Opcode == ISD.ANY_EXTEND))
		{
			let n0Op0 = n0[0];
			let srcVT = n0Op0.Type;
			int srcBitWidth = srcVT.ScalarBits;
			var mask = ~n1c.APIntValue;
			mask = mask.Trunc(srcBitWidth);
			// fold (and (any_ext V), c) -> (zero_ext V) if 'and' only clears top bits.
			if (mDAG.MaskedValueIsZero(n0Op0, mask))
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0Op0);
			// fold (and (any_ext V), c) -> (zero_ext (and (trunc V), c)) if profitable.
			if ((n1c.APIntValue.CountLeadingZeros() >= (bitWidth - srcBitWidth)) && mTLI.IsTruncateFree(type, srcVT) && mTLI.IsZExtFree(srcVT, type) &&
				mTLI.IsTypeDesirableForOp(ISD.AND, srcVT) && mTLI.IsNarrowingProfitable(n, type, srcVT))
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, mDAG.GetNode(ISD.AND, loc, srcVT, n0Op0, mDAG.GetZExtOrTrunc(n1, loc, srcVT)));
		}
		// fold (and (ext (and V, c1)), c2) -> (and (ext V), (and c1, (ext c2)))
		if (SDPattern.IsExtOpcode(n0.Opcode))
		{
			int32 extOpc = n0.Opcode;
			let n0Op0 = n0[0];
			if ((n0Op0.Opcode == ISD.AND) && ((extOpc != ISD.ZERO_EXTEND) || !mTLI.IsZExtFree(n0Op0, type)) && n0.mNode.HasOneUse && n0Op0.mNode.HasOneUse)
			{
				let newExt = mDAG.FoldConstantArithmetic(extOpc, loc, type, SDValue[?](n0Op0[1]));
				if (newExt.IsValid)
				{
					let newMask = mDAG.FoldConstantArithmetic(ISD.AND, loc, type, SDValue[?](n1, newExt));
					if (newMask.IsValid)
						return mDAG.GetNode(ISD.AND, loc, type, mDAG.GetNode(extOpc, loc, type, n0Op0[0]), newMask);
				}
			}
		}
		// similarly fold (and (X (load ([non_ext|any_ext|zero_ext] V))), c) ->
		// (X (load ([non_ext|zero_ext] V))) if 'and' only clears top bits which must
		// already be zero by virtue of the width of the base type of the load.
		// the 'X' node here can either be nothing or an extract_vector_elt to catch
		// more cases.
		if (((n0.Opcode == ISD.EXTRACT_VECTOR_ELT) && (n0.Bits == n0[0].ScalarBits) && (n0[0].Opcode == ISD.LOAD) &&
			(n0[0].mResNo == 0)) || ((n0.Opcode == ISD.LOAD) && (n0.mResNo == 0)))
		{
			let load = (LoadSDNode)((n0.Opcode == ISD.LOAD) ? n0 : n0[0]).mNode;
			// Get the constant (if applicable) the zero'th operand is being ANDed with.
			// This can be a pure constant or a vector splat, in which case we treat the
			// vector as a scalar and use the splat value.
			var constant = APInt.Zero(1);
			let c = SDPattern.IsConstOrConstSplat(n1, false, true);
			if (c != null)
				constant = c.APIntValue;
			else if (let vector = n1.mNode as BuildVectorSDNode)
			{
				int eltBitWidth = vector.GetType(0).ScalarBits;
				APInt splatValue = default;
				APInt splatUndef = default;
				int splatBitSize = 0;
				bool hasAnyUndefs = false;
				// Endianness should not matter here. Code below makes sure that we only
				// use the result if the SplatBitSize is a multiple of the vector element
				// size. And after that we AND all element sized parts of the splat
				// together. So the end result should be the same regardless of in which
				// order we do those operations.
				let isBigEndian = false;
				let isSplat = vector.IsConstantSplat(out splatValue, out splatUndef, out splatBitSize, out hasAnyUndefs, eltBitWidth, isBigEndian);
				// Make sure that variable 'Constant' is only set if 'SplatBitSize' is a
				// multiple of 'BitWidth'. Otherwise, we could propagate a wrong value.
				if (isSplat && ((splatBitSize % eltBitWidth) == 0))
				{
					// Undef bits can contribute to a possible optimisation if set, so
					// set them.
					splatValue |= splatUndef;
					// The splat value may be something like "0x00FFFFFF", which means 0 for
					// the first vector value and FF for the rest, repeating. We need a mask
					// that will apply equally to all members of the vector, so AND all the
					// lanes of the constant together.
					constant = APInt.AllOnes(eltBitWidth);
					int n = splatBitSize / eltBitWidth;
					for (int i = 0; i < n; i++)
						constant &= splatValue.Extract(eltBitWidth, i * eltBitWidth);
				}
			}
			// If we want to change an EXTLOAD to a ZEXTLOAD, ensure a ZEXTLOAD is
			// actually legal and isn't going to get expanded, else this is a false
			// optimisation.
			let canZextLoadProfitably = mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, load.GetType(0), load.mMemoryVT);
			// Resize the constant to the same size as the original memory access before
			// extension. If it is still the AllOnesValue then this AND is completely
			// unneeded.
			constant = constant.ZExtOrTrunc(load.mMemoryVT.ScalarBits);
			bool b = false;
			switch (load.ExtensionType)
			{
			case LoadExtType.ExtLoad:
				b = canZextLoadProfitably;
			case LoadExtType.ZExtLoad, LoadExtType.NonExtLoad:
				b = true;
			default:
				b = false;
			}
			if (b && constant.IsAllOnes)
			{
				// If the load type was an EXTLOAD, convert to ZEXTLOAD in order to
				// preserve semantics once we get rid of the AND.
				var newLoad = SDValue(load, 0);
				// Fold the AND away. NewLoad may get replaced immediately.
				CombineTo(n, (n0.mNode == load) ? newLoad : n0);
				if (load.ExtensionType == LoadExtType.ExtLoad)
				{
					newLoad = mDAG.GetLoad(load.AddressingMode, LoadExtType.ZExtLoad, load.GetType(0), load, load.Chain, load.BasePtr, load.Offset, load.mMemoryVT,
						load.mMMO);
					// Replace uses of the EXTLOAD with the new ZEXTLOAD.
					if (load.NumValues == 3)
					{
						// PRE/POST_INC loads have 3 values.
						SDValue[?] to = .(newLoad.GetValue(0), newLoad.GetValue(1), newLoad.GetValue(2));
						CombineTo(load, to);
					}
					else
						CombineTo(load, newLoad.GetValue(0), newLoad.GetValue(1));
				}
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// Try to convert a constant mask AND into a shuffle clear mask.
		if (type.IsVector)
		{
			let shuffle = XformToShuffleWithZero(n);
			if (shuffle.IsValid)
				return shuffle;
		}
		let combined = CombineCarryDiamond(mDAG, mTLI, n0, n1, n);
		if (combined.IsValid)
			return combined;
		if ((n0.Opcode == ISD.EXTRACT_SUBVECTOR) && n0.HasOneUse && (n1c != null) && SDPattern.IsExtOpcode(n0[0].Opcode))
		{
			let ext = n0[0];
			let extVT = ext.mNode.GetType(0);
			let extendee = ext.mNode[0];
			int scalarWidth = extendee.Type.ScalarBits;
			if (n1c.APIntValue.IsMaskOf(scalarWidth) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.ZERO_EXTEND, extVT)))
			{
				//    (and (extract_subvector (zext|anyext|sext v) _) iN_mask)
				// => (extract_subvector (iN_zeroext v))
				let zeroExtExtendee = mDAG.GetNode(ISD.ZERO_EXTEND, loc, extVT, extendee);
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, zeroExtExtendee, n0[1]);
			}
		}
		// fold (and (masked_gather x)) -> (zext_masked_gather x)
		if (let gn0 = n0.mNode as MaskedGatherSDNode)
		{
			let memVT = gn0.mMemoryVT;
			let scalarVT = memVT.Scalar;
			if (SDValue(gn0, 0).HasOneUse && IsConstantSplatVectorMaskForType(n1.mNode, scalarVT) && mTLI.IsVectorLoadExtDesirable(SDValue(n, 0)))
			{
				SDValue[?] ops = .(gn0.Chain, gn0.PassThru, gn0.Mask, gn0.BasePtr, gn0.Index, gn0.Scale);
				let zExtLoad = mDAG.GetMaskedGather(mDAG.GetVTList(type, MVT.Other), memVT, loc, ops, gn0.mMMO, gn0.IndexType, LoadExtType.ZExtLoad);
				CombineTo(n, zExtLoad);
				AddToWorklist(zExtLoad.mNode);
				// Avoid recheck of N.
				return SDValue(n, 0);
			}
		}
		// fold (and (load x), 255) -> (zextload x, i8)
		// fold (and (extload x, i16), 255) -> (zextload x, i8)
		if ((n1c != null) && (n0.Opcode == ISD.LOAD) && !type.IsVector)
		{
			let res = ReduceLoadWidth(n);
			if (res.IsValid)
				return res;
		}
		if (mLegalTypes)
		{
			// Attempt to propagate the AND back up to the leaves which, if they're
			// loads, can be combined to narrow loads and the AND node can be removed.
			// Perform after legalization so that extend nodes will already be
			// combined into the loads.
			if (BackwardsPropagateMask(n))
				return SDValue(n, 0);
		}
		let combined = VisitANDLike(n0, n1, n);
		if (combined.IsValid)
			return combined;
		// Simplify: (and (op x...), (op y...))  -> (op (and x, y))
		if (n0.Opcode == n1.Opcode)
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
		// Fold (and X, (bswap (not Y))) -> (and X, (not (bswap Y)))
		// Fold (and X, (bitreverse (not Y))) -> (and X, (not (bitreverse Y)))
		SDValue x = default;
		SDValue y = default;
		SDValue z = default;
		SDValue notY = default;
		for (let opc in int32[?](ISD.BSWAP, ISD.BITREVERSE))
		{
			if (SDMatch(n, m_And(m_Value(ref x), m_OneUse(m_UnaryOp(opc, m_Value(ref notY))))) && SDMatch(notY, m_Not(m_Value(ref y))) &&
				(mTLI.HasAndNot(SDValue(n, 0)) || notY.mNode.HasOneUse))
				return mDAG.GetNode(ISD.AND, loc, type, x, mDAG.GetNot(loc, mDAG.GetNode(opc, loc, type, y), type));
		}
		// Fold (and X, (rot (not Y), Z)) -> (and X, (not (rot Y, Z)))
		for (let opc in int32[?](ISD.ROTL, ISD.ROTR))
		{
			if (SDMatch(n, m_And(m_Value(ref x), m_OneUse(m_BinOp(opc, m_Value(ref notY), m_Value(ref z))))) && SDMatch(notY, m_Not(m_Value(ref y))) &&
				(mTLI.HasAndNot(SDValue(n, 0)) || notY.mNode.HasOneUse))
				return mDAG.GetNode(ISD.AND, loc, type, x, mDAG.GetNot(loc, mDAG.GetNode(opc, loc, type, y, z), type));
		}
		// Fold (and X, (add (not Y), Z)) -> (and X, (not (sub Y, Z)))
		// Fold (and X, (sub (not Y), Z)) -> (and X, (not (add Y, Z)))
		if (mTLI.HasAndNot(SDValue(n, 0)))
		{
			let folded = FoldBitwiseOpWithNeg(n, loc, type);
			if (folded.IsValid)
				return folded;
		}
		// Fold (and (srl X, C), 1) -> (srl X, BW-1) for signbit extraction
		// If we are shifting down an extended sign bit, see if we can simplify
		// this to shifting the MSB directly to expose further simplifications.
		// This pattern often appears after sext_inreg legalization.
		APInt amt = default;
		if (SDMatch(n, m_And(m_Srl(m_Value(ref x), m_ConstInt(ref amt)), m_One())) && amt.ULt((uint64)(bitWidth - 1)) &&
			amt.UGe((uint64)(bitWidth - mDAG.ComputeNumSignBits(x))))
			return mDAG.GetNode(ISD.SRL, loc, type, x, mDAG.GetShiftAmountConstant((uint64)(bitWidth - 1), type, loc));
		// Masking the negated extension of a boolean is just the zero-extended
		// boolean:
		// and (sub 0, zext(bool X)), 1 --> zext(bool X)
		// and (sub 0, sext(bool X)), 1 --> zext(bool X)
		// Note: the SimplifyDemandedBits fold below can make an information-losing
		// transform, and then we have no way to find this better fold.
		if (SDMatch(n, m_And(m_Sub(m_Zero(), m_Value(ref x)), m_One())))
		{
			if ((x.Opcode == ISD.ZERO_EXTEND) && (x[0].ScalarBits == 1))
				return x;
			if ((x.Opcode == ISD.SIGN_EXTEND) && (x[0].ScalarBits == 1))
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, x[0]);
		}
		// fold (and (sign_extend_inreg x, i16 to i32), 1) -> (and x, 1)
		// fold (and (sra)) -> (and (srl)) when possible.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// fold (zext_inreg (extload x)) -> (zextload x)
		// fold (zext_inreg (sextload x)) -> (zextload x) iff load has one use
		if (SDPattern.IsUnindexedLoad(n0.mNode) && (SDPattern.IsExtLoad(n0.mNode) || (SDPattern.IsSExtLoad(n0.mNode) && n0.HasOneUse)))
		{
			let ln0 = (LoadSDNode)n0.mNode;
			let memVT = ln0.mMemoryVT;
			// If we zero all the possible extended bits, then we can turn this into
			// a zextload if we are running before legalize or the operation is legal.
			int extBitSize = n1.ScalarBits;
			int memBitSize = memVT.ScalarBits;
			let extBits = APInt.HighBitsSet(extBitSize, extBitSize - memBitSize);
			if (mDAG.MaskedValueIsZero(n1, extBits) && ((!mLegalOperations && ln0.IsSimple) || mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, type, memVT)))
			{
				let extLoad = mDAG.GetExtLoad(LoadExtType.ZExtLoad, n0, type, ln0.Chain, ln0.BasePtr, memVT, ln0.mMMO);
				AddToWorklist(n);
				CombineTo(n0.mNode, extLoad, extLoad.GetValue(1));
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// fold (and (or (srl N, 8), (shl N, 8)), 0xffff) -> (srl (bswap N), const)
		if ((n1c != null) && (n1c.APIntValue == 0xffff) && (n0.Opcode == ISD.OR))
		{
			let bSwap = MatchBSwapHWordLow(n0.mNode, n0[0], n0[1], false);
			if (bSwap.IsValid)
				return bSwap;
		}
		let shifts = UnfoldExtremeBitClearingToShifts(n);
		if (shifts.IsValid)
			return shifts;
		let v = CombineShiftAnd1ToBitTest(n, mDAG);
		if (v.IsValid)
			return v;
		// Recognize the following pattern:
		// AndVT = (and (sign_extend NarrowVT to AndVT) #bitmask)
		// where bitmask is a mask that clears the upper bits of AndVT. The
		// number of bits in bitmask must be a power of two.
		bool IsAndZeroExtMask(SDValue lhs, SDValue rhs)
		{
			var rhs;
			if (lhs.mNode.mOpcode != ISD.SIGN_EXTEND)
				return false;
			let c = rhs.mNode as ConstantSDNode;
			if (c == null)
				return false;
			if (!c.APIntValue.IsMaskOf(lhs[0].Type.Bits))
				return false;
			return true;
		}
		// Replace (and (sign_extend ...) #bitmask) with (zero_extend ...).
		if (IsAndZeroExtMask(n0, n1))
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0[0]);
		if (HasOperation(ISD.USUBSAT, type))
		{
			let v = FoldAndToUsubsat(n, mDAG, loc);
			if (v.IsValid)
				return v;
		}
		// Postpone until legalization completed to avoid interference with bswap
		// folding
		if (mLegalOperations || type.IsVector)
		{
			let r = FoldLogicTreeOfShifts(n, n0, n1, mDAG);
			if (r.IsValid)
				return r;
		}
		if (type.IsScalarInteger && (type != MVT.i1))
		{
			let r = FoldMaskedMerge(n, mDAG, mTLI, loc);
			if (r.IsValid)
				return r;
		}
		return default;
	}

	/// Match (a >> 8) | (a << 8) as (bswap a) >> 16.
	SDValue MatchBSwapHWordLow(SDNode n, SDValue n0, SDValue n1, bool demandHighBits = true)
	{
		var n0;
		var n1;
		if (!mLegalOperations)
			return default;
		let type = n.GetType(0);
		if ((type != MVT.i64) && (type != MVT.i32) && (type != MVT.i16))
			return default;
		if (!mTLI.IsOperationLegalOrCustom(ISD.BSWAP, type))
			return default;
		// Recognize (and (shl a, 8), 0xff00), (and (srl a, 8), 0xff)
		var lookPassAnd0 = false;
		var lookPassAnd1 = false;
		if ((n0.Opcode == ISD.AND) && (n0[0].Opcode == ISD.SRL))
			Swap!(n0, n1);
		if ((n1.Opcode == ISD.AND) && (n1[0].Opcode == ISD.SHL))
			Swap!(n0, n1);
		if (n0.Opcode == ISD.AND)
		{
			if (!n0.mNode.HasOneUse)
				return default;
			let n01c = n0[1].mNode as ConstantSDNode;
			// Also handle 0xffff since the LHS is guaranteed to have zeros there.
			// This is needed for X86.
			if ((n01c == null) || ((n01c.ZExtValue != 0xFF00) && (n01c.ZExtValue != 0xFFFF)))
				return default;
			n0 = n0[0];
			lookPassAnd0 = true;
		}
		if (n1.Opcode == ISD.AND)
		{
			if (!n1.mNode.HasOneUse)
				return default;
			let n11c = n1[1].mNode as ConstantSDNode;
			if ((n11c == null) || (n11c.ZExtValue != 0xFF))
				return default;
			n1 = n1[0];
			lookPassAnd1 = true;
		}
		if ((n0.Opcode == ISD.SRL) && (n1.Opcode == ISD.SHL))
			Swap!(n0, n1);
		if ((n0.Opcode != ISD.SHL) || (n1.Opcode != ISD.SRL))
			return default;
		if (!n0.mNode.HasOneUse || !n1.mNode.HasOneUse)
			return default;
		let n01c = n0[1].mNode as ConstantSDNode;
		let n11c = n1[1].mNode as ConstantSDNode;
		if ((n01c == null) || (n11c == null))
			return default;
		if ((n01c.ZExtValue != 8) || (n11c.ZExtValue != 8))
			return default;
		// Look for (shl (and a, 0xff), 8), (srl (and a, 0xff00), 8)
		var n00 = n0.mNode[0];
		if (!lookPassAnd0 && (n00.Opcode == ISD.AND))
		{
			if (!n00.mNode.HasOneUse)
				return default;
			let n001c = n00[1].mNode as ConstantSDNode;
			if ((n001c == null) || (n001c.ZExtValue != 0xFF))
				return default;
			n00 = n00[0];
			lookPassAnd0 = true;
		}
		var n10 = n1.mNode[0];
		if (!lookPassAnd1 && (n10.Opcode == ISD.AND))
		{
			if (!n10.mNode.HasOneUse)
				return default;
			let n101c = n10[1].mNode as ConstantSDNode;
			// Also allow 0xFFFF since the bits will be shifted out. This is needed
			// for X86.
			if ((n101c == null) || ((n101c.ZExtValue != 0xFF00) && (n101c.ZExtValue != 0xFFFF)))
				return default;
			n10 = n10[0];
			lookPassAnd1 = true;
		}
		if (n00 != n10)
			return default;
		// Make sure everything beyond the low halfword gets set to zero since the SRL
		// 16 will clear the top bits.
		int opSizeInBits = type.Bits;
		if (opSizeInBits > 16)
		{
			// If the left-shift isn't masked out then the only way this is a bswap is
			// if all bits beyond the low 8 are 0. In that case the entire pattern
			// reduces to a left shift anyway: leave it for other parts of the combiner.
			if (demandHighBits && !lookPassAnd0)
				return default;
			// However, if the right shift isn't masked out then it might be because
			// it's not needed. See if we can spot that too. If the high bits aren't
			// demanded, we only need bits 23:16 to be zero. Otherwise, we need all
			// upper bits to be zero.
			if (!lookPassAnd1)
			{
				int highBit = demandHighBits ? opSizeInBits : 24;
				if (!mDAG.MaskedValueIsZero(n10, APInt.BitsSet(opSizeInBits, 16, highBit)))
					return default;
			}
		}
		var res = mDAG.GetNode(ISD.BSWAP, n, type, n00);
		if (opSizeInBits > 16)
		{
			SDLoc loc = n;
			res = mDAG.GetNode(ISD.SRL, loc, type, res, mDAG.GetShiftAmountConstant((uint64)(opSizeInBits - 16), type, loc));
		}
		return res;
	}

	/// Return true if the specified node is an element that makes up a 32-bit
	/// packed halfword byteswap.
	/// ((x & 0x000000ff) << 8) |
	/// ((x & 0x0000ff00) >> 8) |
	/// ((x & 0x00ff0000) << 8) |
	/// ((x & 0xff000000) >> 8)
	bool IsBSwapHWordElement(SDValue n, Span<SDNode> parts)
	{
		if (!n.mNode.HasOneUse)
			return false;
		int32 opc = n.Opcode;
		if ((opc != ISD.AND) && (opc != ISD.SHL) && (opc != ISD.SRL))
			return false;
		let n0 = n[0];
		int32 opc0 = n0.Opcode;
		if ((opc0 != ISD.AND) && (opc0 != ISD.SHL) && (opc0 != ISD.SRL))
			return false;
		ConstantSDNode n1c = null;
		// SHL or SRL: look upstream for AND mask operand
		if (opc == ISD.AND)
			n1c = n[1].mNode as ConstantSDNode;
		else if (opc0 == ISD.AND)
			n1c = n0[1].mNode as ConstantSDNode;
		if (n1c == null)
			return false;
		int maskByteOffset = 0;
		switch (n1c.ZExtValue)
		{
		case 0xFF:
			maskByteOffset = 0;
		case 0xFF00:
			maskByteOffset = 1;
		case 0xFFFF:
			if ((opc == ISD.SRL) || ((opc == ISD.AND) && (opc0 == ISD.SHL)))
			{
				maskByteOffset = 1;
				break;
			}
			return false;
		case 0xFF0000:
			maskByteOffset = 2;
		case 0xFF000000:
			maskByteOffset = 3;
		default:
			return false;
		}
		// Look for (x & 0xff) << 8 as well as ((x << 8) & 0xff00).
		if (opc == ISD.AND)
		{
			if ((maskByteOffset == 0) || (maskByteOffset == 2))
			{
				// (x >> 8) & 0xff
				// (x >> 8) & 0xff0000
				if (opc0 != ISD.SRL)
					return false;
				let c = n0[1].mNode as ConstantSDNode;
				if ((c == null) || (c.ZExtValue != 8))
					return false;
			}
			else
			{
				// (x << 8) & 0xff00
				// (x << 8) & 0xff000000
				if (opc0 != ISD.SHL)
					return false;
				let c = n0[1].mNode as ConstantSDNode;
				if ((c == null) || (c.ZExtValue != 8))
					return false;
			}
		}
		else if (opc == ISD.SHL)
		{
			// (x & 0xff) << 8
			// (x & 0xff0000) << 8
			if ((maskByteOffset != 0) && (maskByteOffset != 2))
				return false;
			let c = n[1].mNode as ConstantSDNode;
			if ((c == null) || (c.ZExtValue != 8))
				return false;
		}
		else
		{
			// Opc == ISD::SRL
			// (x & 0xff00) >> 8
			// (x & 0xff000000) >> 8
			if ((maskByteOffset != 1) && (maskByteOffset != 3))
				return false;
			let c = n[1].mNode as ConstantSDNode;
			if ((c == null) || (c.ZExtValue != 8))
				return false;
		}
		if (parts[maskByteOffset] != null)
			return false;
		parts[maskByteOffset] = n0[0].mNode;
		return true;
	}

	/// Match 2 elements of a packed halfword bswap.
	bool IsBSwapHWordPair(SDValue n, Span<SDNode> parts)
	{
		if (n.Opcode == ISD.OR)
			return IsBSwapHWordElement(n[0], parts) && IsBSwapHWordElement(n[1], parts);
		if ((n.Opcode == ISD.SRL) && (n[0].Opcode == ISD.BSWAP))
		{
			let c = SDPattern.IsConstOrConstSplat(n[1]);
			if ((c == null) || (c.APIntValue != 16))
				return false;
			parts[0] = parts[1] = n[0][0].mNode;
			return true;
		}
		return false;
	}

	/// Match this pattern:
	///   (or (and (shl (A, 8)), 0xff00ff00), (and (srl (A, 8)), 0x00ff00ff))
	/// And rewrite this to:
	///   (rotr (bswap A), 16)
	SDValue MatchBSwapHWordOrAndAnd(TargetLowering tli, SelectionDAG dag, SDNode n, SDValue n0, SDValue n1, EVT type)
	{
		if (!tli.IsOperationLegalOrCustom(ISD.ROTR, type))
			return default;
		if ((n0.Opcode != ISD.AND) || (n1.Opcode != ISD.AND))
			return default;
		// TODO: this is too restrictive; lifting this restriction requires more tests
		if (!n0.mNode.HasOneUse || !n1.mNode.HasOneUse)
			return default;
		let mask0 = SDPattern.IsConstOrConstSplat(n0[1]);
		let mask1 = SDPattern.IsConstOrConstSplat(n1[1]);
		if ((mask0 == null) || (mask1 == null))
			return default;
		if ((mask0.APIntValue != 0xff00ff00) || (mask1.APIntValue != 0x00ff00ff))
			return default;
		let shift0 = n0[0];
		let shift1 = n1[0];
		if ((shift0.Opcode != ISD.SHL) || (shift1.Opcode != ISD.SRL))
			return default;
		let shiftAmt0 = SDPattern.IsConstOrConstSplat(shift0[1]);
		let shiftAmt1 = SDPattern.IsConstOrConstSplat(shift1[1]);
		if ((shiftAmt0 == null) || (shiftAmt1 == null))
			return default;
		if ((shiftAmt0.APIntValue != 8) || (shiftAmt1.APIntValue != 8))
			return default;
		if (shift0[0] != shift1[0])
			return default;
		SDLoc loc = n;
		let bSwap = dag.GetNode(ISD.BSWAP, loc, type, shift0[0]);
		let shAmt = dag.GetShiftAmountConstant(16, type, loc);
		return dag.GetNode(ISD.ROTR, loc, type, bSwap, shAmt);
	}

	/// Match a 32-bit packed halfword bswap. That is
	/// ((x & 0x000000ff) << 8) |
	/// ((x & 0x0000ff00) >> 8) |
	/// ((x & 0x00ff0000) << 8) |
	/// ((x & 0xff000000) >> 8)
	/// => (rotl (bswap x), 16)
	SDValue MatchBSwapHWord(SDNode n, SDValue n0, SDValue n1)
	{
		if (!mLegalOperations)
			return default;
		let type = n.GetType(0);
		if (type != MVT.i32)
			return default;
		if (!mTLI.IsOperationLegalOrCustom(ISD.BSWAP, type))
			return default;
		let bSwap = MatchBSwapHWordOrAndAnd(mTLI, mDAG, n, n0, n1, type);
		if (bSwap.IsValid)
			return bSwap;
		// Try again with commuted operands.
		let bSwap = MatchBSwapHWordOrAndAnd(mTLI, mDAG, n, n1, n0, type);
		if (bSwap.IsValid)
			return bSwap;
		// Look for either
		// (or (bswaphpair), (bswaphpair))
		// (or (or (bswaphpair), (and)), (and))
		// (or (or (and), (bswaphpair)), (and))
		SDNode[4] parts = default;
		if (IsBSwapHWordPair(n0, parts))
		{
			// (or (or (and), (and)), (or (and), (and)))
			if (!IsBSwapHWordPair(n1, parts))
				return default;
		}
		else if (n0.Opcode == ISD.OR)
		{
			// (or (or (or (and), (and)), (and)), (and))
			if (!IsBSwapHWordElement(n1, parts))
				return default;
			let n00 = n0[0];
			let n01 = n0[1];
			if (!(IsBSwapHWordElement(n01, parts) && IsBSwapHWordPair(n00, parts)) && !(IsBSwapHWordElement(n00, parts) && IsBSwapHWordPair(n01, parts)))
				return default;
		}
		else
			return default;
		// Make sure the parts are all coming from the same node.
		if ((parts[0] != parts[1]) || (parts[0] != parts[2]) || (parts[0] != parts[3]))
			return default;
		SDLoc loc = n;
		let bSwap = mDAG.GetNode(ISD.BSWAP, loc, type, SDValue(parts[0], 0));
		// Result of the bswap should be rotated by 16. If it's not legal, then
		// do  (x << 16) | (x >> 16).
		let shAmt = mDAG.GetShiftAmountConstant(16, type, loc);
		if (mTLI.IsOperationLegalOrCustom(ISD.ROTL, type))
			return mDAG.GetNode(ISD.ROTL, loc, type, bSwap, shAmt);
		if (mTLI.IsOperationLegalOrCustom(ISD.ROTR, type))
			return mDAG.GetNode(ISD.ROTR, loc, type, bSwap, shAmt);
		return mDAG.GetNode(ISD.OR, loc, type, mDAG.GetNode(ISD.SHL, loc, type, bSwap, shAmt), mDAG.GetNode(ISD.SRL, loc, type, bSwap, shAmt));
	}

	/// This contains all DAGCombine rules which reduce two values combined by
	/// an Or operation to a single value \see visitANDLike().
	SDValue VisitORLike(SDValue n0, SDValue n1, SDLoc loc)
	{
		let type = n1.Type;
		// fold (or x, undef) -> -1
		if (!mLegalOperations && (n0.IsUndef || n1.IsUndef))
			return mDAG.GetAllOnesConstant(loc, type);
		let v = FoldLogicOfSetCCs(false, n0, n1, loc);
		if (v.IsValid)
			return v;
		// (or (and X, C1), (and Y, C2))  -> (and (or X, Y), C3) if possible.
		if ((n0.Opcode == ISD.AND) && (n1.Opcode == ISD.AND) && (n0.mNode.HasOneUse || n1.mNode.HasOneUse))
		{
			// We can only do this xform if we know that bits from X that are set in C2
			// but not in C1 are already zero.  Likewise for Y.
			let n0o1c = GetAsNonOpaqueConstant(n0[1]);
			if (n0o1c != null)
			{
				let n1o1c = GetAsNonOpaqueConstant(n1[1]);
				if (n1o1c != null)
				{
					// We can only do this xform if we know that bits from X that are set in
					// C2 but not in C1 are already zero.  Likewise for Y.
					let lhsMask = n0o1c.APIntValue;
					let rhsMask = n1o1c.APIntValue;
					if (mDAG.MaskedValueIsZero(n0[0], rhsMask & ~lhsMask) && mDAG.MaskedValueIsZero(n1[0], lhsMask & ~rhsMask))
					{
						let x = mDAG.GetNode(ISD.OR, n0, type, n0[0], n1[0]);
						return mDAG.GetNode(ISD.AND, loc, type, x, mDAG.GetConstant(lhsMask | rhsMask, loc, type));
					}
				}
			}
		}
		// (or (and X, M), (and X, N)) -> (and X, (or M, N))
		if ((n0.Opcode == ISD.AND) && (n1.Opcode == ISD.AND) && (n0[0] == n1[0]) && (n0.mNode.HasOneUse || n1.mNode.HasOneUse))
		{
			let x = mDAG.GetNode(ISD.OR, n0, type, n0[1], n1[1]);
			return mDAG.GetNode(ISD.AND, loc, type, n0[0], x);
		}
		return default;
	}

	/// OR combines for which the commuted variant will be tried as well.
	SDValue VisitORCommutative(SelectionDAG dag, SDValue n0, SDValue n1, SDNode n)
	{
		let type = n0.Type;
		int bw = type.ScalarBits;
		SDLoc loc = n;
		SDValue PeekThroughResize(SDValue v)
		{
			if ((v.mNode.mOpcode == ISD.ZERO_EXTEND) || (v.mNode.mOpcode == ISD.TRUNCATE))
				return v.mNode[0];
			return v;
		}
		let n0Resized = PeekThroughResize(n0);
		if (n0Resized.Opcode == ISD.AND)
		{
			let n1Resized = PeekThroughResize(n1);
			let n00 = n0Resized[0];
			let n01 = n0Resized[1];
			// fold or (and x, y), x --> x
			if ((n00 == n1Resized) || (n01 == n1Resized))
				return n1;
			// fold (or (and X, (xor Y, -1)), Y) -> (or X, Y)
			// TODO: Set AllowUndefs = true.
			let notOperand = SelectionDAG.GetBitwiseNotOperand(n01, n00, false);
			if (notOperand.IsValid)
			{
				if (PeekThroughResize(notOperand) == n1Resized)
					return dag.GetNode(ISD.OR, loc, type, dag.GetZExtOrTrunc(n00, loc, type), n1);
			}
			// fold (or (and (xor Y, -1), X), Y) -> (or X, Y)
			let notOperand = SelectionDAG.GetBitwiseNotOperand(n00, n01, false);
			if (notOperand.IsValid)
			{
				if (PeekThroughResize(notOperand) == n1Resized)
					return dag.GetNode(ISD.OR, loc, type, dag.GetZExtOrTrunc(n01, loc, type), n1);
			}
		}
		SDValue x = default;
		SDValue y = default;
		// fold or (xor X, N1), N1 --> or X, N1
		if (SDMatch(n0, m_Xor(m_Value(ref x), m_Specific(n1))))
			return dag.GetNode(ISD.OR, loc, type, x, n1);
		// fold or (xor x, y), (x and/or y) --> or x, y
		if (SDMatch(n0, m_Xor(m_Value(ref x), m_Value(ref y))) && (SDMatch(n1, m_And(m_Specific(x), m_Specific(y))) ||
			SDMatch(n1, m_Or(m_Specific(x), m_Specific(y)))))
			return dag.GetNode(ISD.OR, loc, type, x, y);
		let r = FoldLogicOfShifts(n, n0, n1, dag);
		if (r.IsValid)
			return r;
		SDValue PeekThroughZext(SDValue v)
		{
			if (v.mNode.mOpcode == ISD.ZERO_EXTEND)
				return v.mNode[0];
			return v;
		}
		// (fshl X, ?, Y) | (shl X, Y) --> fshl X, ?, Y
		if ((n0.Opcode == ISD.FSHL) && (n1.Opcode == ISD.SHL) && (n0[0] == n1[0]) && (PeekThroughZext(n0[2]) == PeekThroughZext(n1[1])))
			return n0;
		// (fshr ?, X, Y) | (srl X, Y) --> fshr ?, X, Y
		if ((n0.Opcode == ISD.FSHR) && (n1.Opcode == ISD.SRL) && (n0[1] == n1[0]) && (PeekThroughZext(n0[2]) == PeekThroughZext(n1[1])))
			return n0;
		// Attempt to match a legalized build_pair-esque pattern:
		// or(shl(aext(Hi),BW/2),zext(Lo))
		SDValue lo = default;
		SDValue hi = default;
		if (SDMatch(n0, m_OneUse(m_Shl(m_AnyExt(m_Value(ref hi)), m_SpecificInt((uint64)(bw / 2))))) && SDMatch(n1, m_ZExt(m_Value(ref lo))) &&
			(lo.ScalarBits == (bw / 2)) && (lo.Type == hi.Type))
		{
			// Fold build_pair(not(Lo),not(Hi)) -> not(build_pair(Lo,Hi)).
			SDValue notLo = default;
			SDValue notHi = default;
			if (SDMatch(lo, m_OneUse(m_Not(m_Value(ref notLo)))) && SDMatch(hi, m_OneUse(m_Not(m_Value(ref notHi)))))
			{
				lo = dag.GetNode(ISD.ZERO_EXTEND, loc, type, notLo);
				hi = dag.GetNode(ISD.ANY_EXTEND, loc, type, notHi);
				hi = dag.GetNode(ISD.SHL, loc, type, hi, dag.GetShiftAmountConstant((uint64)(bw / 2), type, loc));
				return dag.GetNot(loc, dag.GetNode(ISD.OR, loc, type, lo, hi), type);
			}
		}
		return default;
	}

	SDValue VisitOR(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n1.Type;
		SDLoc loc = n;
		// x | x --> x
		if (n0 == n1)
			return n0;
		// fold (or c1, c2) -> c1|c2
		let c = mDAG.FoldConstantArithmetic(ISD.OR, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.OR, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (or x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
			// fold (or x, -1) -> -1, vector edition
			if (SDPattern.IsConstantSplatVectorAllOnes(n1.mNode))
				return mDAG.GetAllOnesConstant(loc, n1.Type);
			// fold (or (shuf A, V_0, MA), (shuf B, V_0, MB)) -> (shuf A, B, Mask)
			// Do this only if the resulting type / shuffle is legal.
			let sv0 = n0.mNode as ShuffleVectorSDNode;
			let sv1 = n1.mNode as ShuffleVectorSDNode;
			if ((sv0 != null) && (sv1 != null) && mTLI.IsTypeLegal(type))
			{
				let zeroN00 = SDPattern.IsBuildVectorAllZeros(n0[0].mNode);
				let zeroN01 = SDPattern.IsBuildVectorAllZeros(n0[1].mNode);
				let zeroN10 = SDPattern.IsBuildVectorAllZeros(n1[0].mNode);
				let zeroN11 = SDPattern.IsBuildVectorAllZeros(n1[1].mNode);
				// Ensure both shuffles have a zero input.
				if ((zeroN00 != zeroN01) && (zeroN10 != zeroN11))
				{
					var canFold = true;
					let numElts = type.Count;
					let mask = scope List<int32>()..Resize(numElts, -1);
					for (int i = 0; i != numElts; i++)
					{
						let m0 = sv0.Mask[i];
						let m1 = sv1.Mask[i];
						// Determine if either index is pointing to a zero vector.
						let m0Zero = (m0 < 0) || (zeroN00 == (m0 < numElts));
						let m1Zero = (m1 < 0) || (zeroN10 == (m1 < numElts));
						// If one element is zero and the otherside is undef, keep undef.
						// This also handles the case that both are undef.
						if ((m0Zero && (m1 < 0)) || (m1Zero && (m0 < 0)))
							continue;
						// Make sure only one of the elements is zero.
						if (m0Zero == m1Zero)
						{
							canFold = false;
							break;
						}
						// We have a zero and non-zero element. If the non-zero came from
						// SV0 make the index a LHS index. If it came from SV1, make it
						// a RHS index. We need to mod by NumElts because we don't care
						// which operand it came from in the original shuffles.
						mask[i] = (int32)(m1Zero ? (m0 % numElts) : ((m1 % numElts) + numElts));
					}
					if (canFold)
					{
						let newLHS = zeroN00 ? n0[1] : n0[0];
						let newRHS = zeroN10 ? n1[1] : n1[0];
						let legalShuffle = mTLI.BuildLegalVectorShuffle(type, loc, newLHS, newRHS, mask, mDAG);
						if (legalShuffle.IsValid)
							return legalShuffle;
					}
				}
			}
		}
		// fold (or x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		// fold (or x, -1) -> -1
		if (SDPattern.IsAllOnesConstant(n1))
			return n1;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// fold (or x, c) -> c iff (x & ~c) == 0
		let n1c = n1.mNode as ConstantSDNode;
		if ((n1c != null) && mDAG.MaskedValueIsZero(n0, ~n1c.APIntValue))
			return n1;
		let r = FoldAndOrOfSETCC(n, mDAG);
		if (r.IsValid)
			return r;
		let combined = VisitORLike(n0, n1, loc);
		if (combined.IsValid)
			return combined;
		let combined = CombineCarryDiamond(mDAG, mTLI, n0, n1, n);
		if (combined.IsValid)
			return combined;
		// Recognize halfword bswaps as (bswap + rotl 16) or (bswap + shl 16)
		let bSwap = MatchBSwapHWord(n, n0, n1);
		if (bSwap.IsValid)
			return bSwap;
		let bSwap = MatchBSwapHWordLow(n, n0, n1);
		if (bSwap.IsValid)
			return bSwap;
		// reassociate or
		let ror = ReassociateOps(ISD.OR, loc, n0, n1, n.mFlags);
		if (ror.IsValid)
			return ror;
		// Fold or(vecreduce(x), vecreduce(y)) -> vecreduce(or(x, y))
		let sd = ReassociateReduction(ISD.VECREDUCE_OR, ISD.OR, loc, type, n0, n1);
		if (sd.IsValid)
			return sd;
		// Canonicalize (or (and X, c1), c2) -> (and (or X, c2), c1|c2)
		// iff (c1 & c2) != 0 or c1/c2 are undef.
		bool MatchIntersect(ConstantSDNode c1, ConstantSDNode c2) => (c1 == null) || (c2 == null) || c1.APIntValue.Intersects(c2.APIntValue);
		if ((n0.Opcode == ISD.AND) && n0.mNode.HasOneUse && SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchIntersect, true))
		{
			let cor = mDAG.FoldConstantArithmetic(ISD.OR, n1, type, SDValue[?](n1, n0[1]));
			if (cor.IsValid)
			{
				let ior = mDAG.GetNode(ISD.OR, n0, type, n0[0], n1);
				AddToWorklist(ior.mNode);
				return mDAG.GetNode(ISD.AND, loc, type, cor, ior);
			}
		}
		let combined = VisitORCommutative(mDAG, n0, n1, n);
		if (combined.IsValid)
			return combined;
		let combined = VisitORCommutative(mDAG, n1, n0, n);
		if (combined.IsValid)
			return combined;
		// Simplify: (or (op x...), (op y...))  -> (op (or x, y))
		if (n0.Opcode == n1.Opcode)
		{
			let v = HoistLogicOpWithSameOpcodeHands(n);
			if (v.IsValid)
				return v;
		}
		// See if this is some rotate idiom.
		let rot = MatchRotate(n0, n1, loc, false);
		if (rot.IsValid)
			return rot;
		let load = MatchLoadCombine(n);
		if (load.IsValid)
			return load;
		// Simplify the operands using demanded-bits information.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// If OR can be rewritten into ADD, try combines based on ADD.
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.ADD, type)) && mDAG.IsADDLike(SDValue(n, 0)))
		{
			let combined = VisitADDLike(n);
			if (combined.IsValid)
				return combined;
		}
		// Postpone until legalization completed to avoid interference with bswap
		// folding
		if (mLegalOperations || type.IsVector)
		{
			let r = FoldLogicTreeOfShifts(n, n0, n1, mDAG);
			if (r.IsValid)
				return r;
		}
		if (type.IsScalarInteger && (type != MVT.i1))
		{
			let r = FoldMaskedMerge(n, mDAG, mTLI, loc);
			if (r.IsValid)
				return r;
		}
		return default;
	}

	SDValue StripConstantMask(SelectionDAG dag, SDValue op, ref SDValue mask)
	{
		if ((op.Opcode == ISD.AND) && dag.IsConstantIntBuildVectorOrConstantInt(op[1]))
		{
			mask = op[1];
			return op[0];
		}
		return op;
	}

	/// Match "(X shl/srl V1) & V2" where V2 may not be present.
	bool MatchRotateHalf(SelectionDAG dag, SDValue op, ref SDValue shift, ref SDValue mask)
	{
		var op;
		op = StripConstantMask(dag, op, ref mask);
		if ((op.Opcode == ISD.SRL) || (op.Opcode == ISD.SHL))
		{
			shift = op;
			return true;
		}
		return false;
	}

	/// Helper function for visitOR to extract the needed side of a rotate idiom
	/// from a shl/srl/mul/udiv.  This is meant to handle cases where
	/// InstCombine merged some outside op with one of the shifts from
	/// the rotate pattern.
	/// \returns An empty \c SDValue if the needed shift couldn't be extracted.
	/// Otherwise, returns an expansion of \p ExtractFrom based on the following
	/// patterns:
	///   (or (add v v) (shrl v bitwidth-1)):
	///     expands (add v v) -> (shl v 1)
	///   (or (mul v c0) (shrl (mul v c1) c2)):
	///     expands (mul v c0) -> (shl (mul v c1) c3)
	///   (or (udiv v c0) (shl (udiv v c1) c2)):
	///     expands (udiv v c0) -> (shrl (udiv v c1) c3)
	///   (or (shl v c0) (shrl (shl v c1) c2)):
	///     expands (shl v c0) -> (shl (shl v c1) c3)
	///   (or (shrl v c0) (shl (shrl v c1) c2)):
	///     expands (shrl v c0) -> (shrl (shrl v c1) c3)
	/// Such that in all cases, c3+c2==bitwidth(op v c1).
	SDValue ExtractShiftForRotate(SelectionDAG dag, SDValue oppShift, SDValue extractFrom, ref SDValue mask, SDLoc loc)
	{
		var extractFrom;
		if ((oppShift.Opcode != ISD.SHL) && (oppShift.Opcode != ISD.SRL))
			return default;
		extractFrom = StripConstantMask(dag, extractFrom, ref mask);
		// Value and Type of the shift.
		let oppShiftLHS = oppShift[0];
		let shiftedVT = oppShiftLHS.Type;
		// Amount of the existing shift.
		let oppShiftCst = SDPattern.IsConstOrConstSplat(oppShift[1]);
		// (add v v) -> (shl v 1)
		// TODO: Should this be a general DAG canonicalization?
		if ((oppShift.Opcode == ISD.SRL) && (oppShiftCst != null) && (extractFrom.Opcode == ISD.ADD) && (extractFrom[0] == extractFrom[1]) &&
			(extractFrom[0] == oppShiftLHS) && (oppShiftCst.APIntValue == (uint64)(shiftedVT.ScalarBits - 1)))
			return dag.GetNode(ISD.SHL, loc, shiftedVT, oppShiftLHS, dag.GetShiftAmountConstant(1, shiftedVT, loc));
		// Preconditions:
		//    (or (op0 v c0) (shiftl/r (op0 v c1) c2))
		// Find opcode of the needed shift to be extracted from (op0 v c0).
		int32 opcode = ISD.DELETED_NODE;
		var isMulOrDiv = false;
		// Set Opcode and IsMulOrDiv if the extract opcode matches the needed shift
		// opcode or its arithmetic (mul or udiv) variant.
		bool SelectOpcode(int neededShift, int mulOrDivVariant)
		{
			isMulOrDiv = extractFrom.Opcode == mulOrDivVariant;
			if (!isMulOrDiv && (extractFrom.Opcode != neededShift))
				return false;
			opcode = (int32)neededShift;
			return true;
		}
		// op0 must be either the needed shift opcode or the mul/udiv equivalent
		// that the needed shift can be extracted from.
		if (((oppShift.Opcode != ISD.SRL) || !SelectOpcode(ISD.SHL, ISD.MUL)) && ((oppShift.Opcode != ISD.SHL) || !SelectOpcode(ISD.SRL, ISD.UDIV)))
			return default;
		// op0 must be the same opcode on both sides, have the same LHS argument,
		// and produce the same value type.
		if ((oppShiftLHS.Opcode != extractFrom.Opcode) || (oppShiftLHS[0] != extractFrom[0]) || (shiftedVT != extractFrom.Type))
			return default;
		// Constant mul/udiv/shift amount from the RHS of the shift's LHS op.
		let oppLHSCst = SDPattern.IsConstOrConstSplat(oppShiftLHS[1]);
		// Constant mul/udiv/shift amount from the RHS of the ExtractFrom op.
		let extractFromCst = SDPattern.IsConstOrConstSplat(extractFrom[1]);
		// TODO: We should be able to handle non-uniform constant vectors for these values
		// Check that we have constant values.
		if ((oppShiftCst == null) || oppShiftCst.APIntValue.IsZero || (oppLHSCst == null) || oppLHSCst.APIntValue.IsZero || (extractFromCst == null) ||
			extractFromCst.APIntValue.IsZero)
			return default;
		// Compute the shift amount we need to extract to complete the rotate.
		int vtWidth = shiftedVT.ScalarBits;
		if (oppShiftCst.APIntValue.UGt((uint64)vtWidth))
			return default;
		let neededShiftAmt = ((uint64)vtWidth) - oppShiftCst.APIntValue;
		// Normalize the bitwidth of the two mul/udiv/shift constant operands.
		var extractFromAmt = extractFromCst.APIntValue;
		var oppLHSAmt = oppLHSCst.APIntValue;
		ZeroExtendToMatch(ref extractFromAmt, ref oppLHSAmt);
		// Now try extract the needed shift from the ExtractFrom op and see if the
		// result matches up with the existing shift's LHS op.
		if (isMulOrDiv)
		{
			// Op to extract from is a mul or udiv by a constant.
			// Check:
			//     c2 / (1 << (bitwidth(op0 v c0) - c1)) == c0
			//     c2 % (1 << (bitwidth(op0 v c0) - c1)) == 0
			let extractDiv = APInt.OneBit(extractFromAmt.Width, (int)neededShiftAmt.ZExtValue);
			APInt.UDivRem(extractFromAmt, extractDiv, let resultAmt, let rem);
			if ((rem != 0) || (resultAmt != oppLHSAmt))
				return default;
		}
		else
		{
			// Op to extract from is a shift by a constant.
			// Check:
			//      c2 - (bitwidth(op0 v c0) - c1) == c0
			if (oppLHSAmt != (extractFromAmt - neededShiftAmt.ZExtOrTrunc(extractFromAmt.Width)))
				return default;
		}
		// Return the expanded shift op that should allow a rotate to be formed.
		let shiftVT = oppShift[1].Type;
		let resVT = extractFrom.Type;
		let newShiftNode = dag.GetConstant(neededShiftAmt, loc, shiftVT);
		return dag.GetNode(opcode, loc, resVT, oppShiftLHS, newShiftNode);
	}

	/// Return true if we can prove that, whenever Neg and Pos are both in the
	/// range [0, EltSize), Neg == (Pos == 0 ? 0 : EltSize - Pos).  This means that
	/// for two opposing shifts shift1 and shift2 and a value X with OpBits bits:
	///     (or (shift1 X, Neg), (shift2 X, Pos))
	/// reduces to a rotate in direction shift2 by Pos or (equivalently) a rotate
	/// in direction shift1 by Neg.  The range [0, EltSize) means that we only need
	/// to consider shift amounts with defined behavior.
	/// The IsRotate flag should be set when the LHS of both shifts is the same.
	/// Otherwise if matching a general funnel shift, it should be clear.
	bool MatchRotateSub(SDValue pos, SDValue neg, int eltSize, SelectionDAG dag, bool isRotate, bool fromAdd)
	{
		var pos;
		var neg;
		let tli = dag.mTLI;
		// If EltSize is a power of 2 then:
		//  (a) (Pos == 0 ? 0 : EltSize - Pos) == (EltSize - Pos) & (EltSize - 1)
		//  (b) Neg == Neg & (EltSize - 1) whenever Neg is in [0, EltSize).
		// So if EltSize is a power of 2 and Neg is (and Neg', EltSize-1), we check
		// for the stronger condition:
		//     Neg & (EltSize - 1) == (EltSize - Pos) & (EltSize - 1)    [A]
		// for all Neg and Pos.  Since Neg & (EltSize - 1) == Neg' & (EltSize - 1)
		// we can just replace Neg with Neg' for the rest of the function.
		// In other cases we check for the even stronger condition:
		//     Neg == EltSize - Pos                                    [B]
		// for all Neg and Pos.  Note that the (or ...) then invokes undefined
		// behavior if Pos == 0 (and consequently Neg == EltSize).
		// We could actually use [A] whenever EltSize is a power of 2, but the
		// only extra cases that it would match are those uninteresting ones
		// where Neg and Pos are never in range at the same time.  E.g. for
		// EltSize == 32, using [A] would allow a Neg of the form (sub 64, Pos)
		// as well as (sub 32, Pos), but:
		//     (or (shift1 X, (sub 64, Pos)), (shift2 X, Pos))
		// always invokes undefined behavior for 32-bit X.
		// Below, Mask == EltSize - 1 when using [A] and is all-ones otherwise.
		// This allows us to peek through any operations that only affect Mask's
		// un-demanded bits.
		// NOTE: We can only do this when matching operations which won't modify the
		// least Log2(EltSize) significant bits and not a general funnel shift.
		int maskLoBits = 0;
		if (isRotate && !fromAdd && MathExtras.IsPowerOf2((uint64)eltSize))
		{
			let bits = MathExtras.Log2((uint64)eltSize);
			int negBits = neg.ScalarBits;
			if (negBits >= bits)
			{
				let demandedBits = APInt.LowBitsSet(negBits, bits);
				let inner = tli.SimplifyMultipleUseDemandedBits(neg, demandedBits, dag);
				if (inner.IsValid)
				{
					neg = inner;
					maskLoBits = bits;
				}
			}
		}
		// Check whether Neg has the form (sub NegC, NegOp1) for some NegC and NegOp1.
		if (neg.Opcode != ISD.SUB)
			return false;
		let negC = SDPattern.IsConstOrConstSplat(neg[0]);
		if (negC == null)
			return false;
		let negOp1 = neg[1];
		// On the RHS of [A], if Pos is the result of operation on Pos' that won't
		// affect Mask's demanded bits, just replace Pos with Pos'. These operations
		// are redundant for the purpose of the equality.
		if (maskLoBits != 0)
		{
			int posBits = pos.ScalarBits;
			if (posBits >= maskLoBits)
			{
				let demandedBits = APInt.LowBitsSet(posBits, maskLoBits);
				let inner = tli.SimplifyMultipleUseDemandedBits(pos, demandedBits, dag);
				if (inner.IsValid)
					pos = inner;
			}
		}
		// The condition we need is now:
		//     (NegC - NegOp1) & Mask == (EltSize - Pos) & Mask
		// If NegOp1 == Pos then we need:
		//              EltSize & Mask == NegC & Mask
		// (because "x & Mask" is a truncation and distributes through subtraction).
		// We also need to account for a potential truncation of NegOp1 if the amount
		// has already been legalized to a shift amount type.
		APInt width = default;
		if ((pos == negOp1) || ((negOp1.Opcode == ISD.TRUNCATE) && (pos == negOp1[0])))
			width = negC.APIntValue;
		else if ((pos.Opcode == ISD.ADD) && (pos[0] == negOp1))
		{
			let posC = SDPattern.IsConstOrConstSplat(pos[1]);
			if (posC != null)
				width = posC.APIntValue + negC.APIntValue;
			else
				return false;
		}
		else
			return false;
		// Now we just need to check that EltSize & Mask == Width & Mask.
		if (maskLoBits != 0)
			return width.GetLoBits(maskLoBits) == 0;
		return width == ((uint64)eltSize);
	}

	/// A subroutine of MatchRotate used once we have found an OR of two opposite
	/// shifts of Shifted.  If Neg == <operand size> - Pos then the OR reduces
	/// to both (PosOpcode Shifted, Pos) and (NegOpcode Shifted, Neg), with the
	/// former being preferred if supported.  InnerPos and InnerNeg are Pos and
	/// Neg with outer conversions stripped away.
	SDValue MatchRotatePosNeg(SDValue shifted, SDValue pos, SDValue neg, SDValue innerPos, SDValue innerNeg, bool fromAdd, bool hasPos, int32 posOpcode,
		int32 negOpcode, SDLoc loc)
	{
		// fold (or/add (shl x, (*ext y)),
		//              (srl x, (*ext (sub 32, y)))) ->
		//   (rotl x, y) or (rotr x, (sub 32, y))
		// fold (or/add (shl x, (*ext (sub 32, y))),
		//              (srl x, (*ext y))) ->
		//   (rotr x, y) or (rotl x, (sub 32, y))
		let type = shifted.Type;
		if (MatchRotateSub(innerPos, innerNeg, type.ScalarBits, mDAG, true, fromAdd))
			return mDAG.GetNode(hasPos ? posOpcode : negOpcode, loc, type, shifted, hasPos ? pos : neg);
		return default;
	}

	/// A subroutine of MatchRotate used once we have found an OR of two opposite
	/// shifts of N0 + N1.  If Neg == <operand size> - Pos then the OR reduces
	/// to both (PosOpcode N0, N1, Pos) and (NegOpcode N0, N1, Neg), with the
	/// former being preferred if supported.  InnerPos and InnerNeg are Pos and
	/// Neg with outer conversions stripped away.
	/// TODO: Merge with MatchRotatePosNeg.
	SDValue MatchFunnelPosNeg(SDValue n0, SDValue n1, SDValue pos, SDValue neg, SDValue innerPos, SDValue innerNeg, bool fromAdd, bool hasPos, int32 posOpcode,
		int32 negOpcode, SDLoc loc)
	{
		let type = n0.Type;
		int eltBits = type.ScalarBits;
		// fold (or/add (shl x0, (*ext y)),
		//              (srl x1, (*ext (sub 32, y)))) ->
		//   (fshl x0, x1, y) or (fshr x0, x1, (sub 32, y))
		// fold (or/add (shl x0, (*ext (sub 32, y))),
		//              (srl x1, (*ext y))) ->
		//   (fshr x0, x1, y) or (fshl x0, x1, (sub 32, y))
		if (MatchRotateSub(innerPos, innerNeg, eltBits, mDAG, n0 == n1, fromAdd))
			return mDAG.GetNode(hasPos ? posOpcode : negOpcode, loc, type, n0, n1, hasPos ? pos : neg);
		// Matching the shift+xor cases, we can't easily use the xor'd shift amount
		// so for now just use the PosOpcode case if its legal.
		// TODO: When can we use the NegOpcode case?
		if ((posOpcode == ISD.FSHL) && MathExtras.IsPowerOf2((uint32)eltBits))
		{
			SDValue x = default;
			// fold (or/add (shl x0, y), (srl (srl x1, 1), (xor y, 31)))
			//   -> (fshl x0, x1, y)
			if (SDMatch(n1, m_Srl(m_Value(ref x), m_One())) && SDMatch(innerNeg, m_Xor(m_Specific(innerPos), m_SpecificInt((uint64)(eltBits - 1)))) &&
				mTLI.IsOperationLegalOrCustom(ISD.FSHL, type))
				return mDAG.GetNode(ISD.FSHL, loc, type, n0, x, pos);
			// fold (or/add (shl (shl x0, 1), (xor y, 31)), (srl x1, y))
			//   -> (fshr x0, x1, y)
			if (SDMatch(n0, m_Shl(m_Value(ref x), m_One())) && SDMatch(innerPos, m_Xor(m_Specific(innerNeg), m_SpecificInt((uint64)(eltBits - 1)))) &&
				mTLI.IsOperationLegalOrCustom(ISD.FSHR, type))
				return mDAG.GetNode(ISD.FSHR, loc, type, x, n1, neg);
			// fold (or/add (shl (add x0, x0), (xor y, 31)), (srl x1, y))
			//   -> (fshr x0, x1, y)
			// TODO: Should add(x,x) -> shl(x,1) be a general DAG canonicalization?
			if (SDMatch(n0, m_Add(m_Value(ref x), m_Deferred(ref x))) && SDMatch(innerPos, m_Xor(m_Specific(innerNeg), m_SpecificInt((uint64)(eltBits - 1)))) &&
				mTLI.IsOperationLegalOrCustom(ISD.FSHR, type))
				return mDAG.GetNode(ISD.FSHR, loc, type, x, n1, neg);
		}
		return default;
	}

	/// MatchRotate - Handle an 'or' or 'add' of two operands.  If this is one of the
	/// many idioms for rotate, and if the target supports rotation instructions,
	/// generate a rot[lr]. This also matches funnel shift patterns, similar to
	/// rotation but with different shifted sources.
	SDValue MatchRotate(SDValue lhs, SDValue rhs, SDLoc loc, bool fromAdd)
	{
		var lhs;
		var rhs;
		let type = lhs.Type;
		// The target must have at least one rotate/funnel flavor.
		// We still try to match rotate by constant pre-legalization.
		// TODO: Support pre-legalization funnel-shift by constant.
		var hasROTL = HasOperation(ISD.ROTL, type);
		var hasROTR = HasOperation(ISD.ROTR, type);
		let hasFSHL = HasOperation(ISD.FSHL, type);
		let hasFSHR = HasOperation(ISD.FSHR, type);
		// If the type is going to be promoted and the target has enabled custom
		// lowering for rotate, allow matching rotate by non-constants. Only allow
		// this for scalar types.
		if (type.IsScalarInteger && (mTLI.GetTypeAction(type) == .PromoteInteger))
		{
			hasROTL |= mTLI.GetOperationAction(ISD.ROTL, type) == .Custom;
			hasROTR |= mTLI.GetOperationAction(ISD.ROTR, type) == .Custom;
		}
		if (mLegalOperations && !hasROTL && !hasROTR && !hasFSHL && !hasFSHR)
			return default;
		// Check for truncated rotate.
		if ((lhs.Opcode == ISD.TRUNCATE) && (rhs.Opcode == ISD.TRUNCATE) && (lhs[0].Type == rhs[0].Type))
		{
			let rot = MatchRotate(lhs[0], rhs[0], loc, fromAdd);
			if (rot.IsValid)
				return mDAG.GetNode(ISD.TRUNCATE, lhs, lhs.Type, rot);
		}
		// Match "(X shl/srl V1) & V2" where V2 may not be present.
		SDValue lhsShift = default;
		// The shift.
		SDValue lhsMask = default;
		// AND value if any.
		MatchRotateHalf(mDAG, lhs, ref lhsShift, ref lhsMask);
		SDValue rhsShift = default;
		// The shift.
		SDValue rhsMask = default;
		// AND value if any.
		MatchRotateHalf(mDAG, rhs, ref rhsShift, ref rhsMask);
		// If neither side matched a rotate half, bail
		if (!lhsShift.IsValid && !rhsShift.IsValid)
			return default;
		// InstCombine may have combined a constant shl, srl, mul, or udiv with one
		// side of the rotate, so try to handle that here. In all cases we need to
		// pass the matched shift from the opposite side to compute the opcode and
		// needed shift amount to extract.  We still want to do this if both sides
		// matched a rotate half because one half may be a potential overshift that
		// can be broken down (ie if InstCombine merged two shl or srl ops into a
		// single one).
		// Have LHS side of the rotate, try to extract the needed shift from the RHS.
		if (lhsShift.IsValid)
		{
			let newRHSShift = ExtractShiftForRotate(mDAG, lhsShift, rhs, ref rhsMask, loc);
			if (newRHSShift.IsValid)
				rhsShift = newRHSShift;
		}
		// Have RHS side of the rotate, try to extract the needed shift from the LHS.
		if (rhsShift.IsValid)
		{
			let newLHSShift = ExtractShiftForRotate(mDAG, rhsShift, lhs, ref lhsMask, loc);
			if (newLHSShift.IsValid)
				lhsShift = newLHSShift;
		}
		// If a side is still missing, nothing else we can do.
		if (!rhsShift.IsValid || !lhsShift.IsValid)
			return default;
		// At this point we've matched or extracted a shift op on each side.
		if (lhsShift.Opcode == rhsShift.Opcode)
			return default;
		// Shifts must disagree.
		// Canonicalize shl to left side in a shl/srl pair.
		if (rhsShift.Opcode == ISD.SHL)
		{
			Swap!(lhs, rhs);
			Swap!(lhsShift, rhsShift);
			Swap!(lhsMask, rhsMask);
		}
		// Something has gone wrong - we've lost the shl/srl pair - bail.
		if ((lhsShift.Opcode != ISD.SHL) || (rhsShift.Opcode != ISD.SRL))
			return default;
		int eltSizeInBits = type.ScalarBits;
		let lhsShiftArg = lhsShift[0];
		let lhsShiftAmt = lhsShift[1];
		let rhsShiftArg = rhsShift[0];
		let rhsShiftAmt = rhsShift[1];
		bool MatchRotateSum(ConstantSDNode lhs, ConstantSDNode rhs) => (lhs.APIntValue + rhs.APIntValue) == ((uint64)eltSizeInBits);
		SDValue ApplyMasks(SDValue res)
		{
			var res;
			// If there is an AND of either shifted operand, apply it to the result.
			if ((lhsMask.mNode != null) || (rhsMask.mNode != null))
			{
				let allOnes = mDAG.GetAllOnesConstant(loc, type);
				var mask = allOnes;
				if (lhsMask.mNode != null)
				{
					let rhsBits = mDAG.GetNode(ISD.SRL, loc, type, allOnes, rhsShiftAmt);
					mask = mDAG.GetNode(ISD.AND, loc, type, mask, mDAG.GetNode(ISD.OR, loc, type, lhsMask, rhsBits));
				}
				if (rhsMask.mNode != null)
				{
					let lhsBits = mDAG.GetNode(ISD.SHL, loc, type, allOnes, lhsShiftAmt);
					mask = mDAG.GetNode(ISD.AND, loc, type, mask, mDAG.GetNode(ISD.OR, loc, type, rhsMask, lhsBits));
				}
				res = mDAG.GetNode(ISD.AND, loc, type, res, mask);
			}
			return res;
		}
		// TODO: Support pre-legalization funnel-shift by constant.
		let isRotate = lhsShiftArg == rhsShiftArg;
		if (!isRotate && !(hasFSHL || hasFSHR))
		{
			if (mTLI.IsTypeLegal(type) && lhs.HasOneUse && rhs.HasOneUse && SDPattern.MatchBinaryPredicate(lhsShiftAmt, rhsShiftAmt, scope => MatchRotateSum))
			{
				// Look for a disguised rotate by constant.
				// The common shifted operand X may be hidden inside another 'or'.
				SDValue x = default;
				SDValue y = default;
				bool MatchOr(SDValue or, SDValue commonOp)
				{
					if (!or.HasOneUse || (or.Opcode != ISD.OR))
						return false;
					if (commonOp == or[0])
					{
						x = commonOp;
						y = or[1];
						return true;
					}
					if (commonOp == or[1])
					{
						x = commonOp;
						y = or[0];
						return true;
					}
					return false;
				}
				SDValue res = default;
				if (MatchOr(lhsShiftArg, rhsShiftArg))
				{
					// (shl (X | Y), C1) | (srl X, C2) --> (rotl X, C1) | (shl Y, C1)
					let rotX = mDAG.GetNode(ISD.ROTL, loc, type, x, lhsShiftAmt);
					let shlY = mDAG.GetNode(ISD.SHL, loc, type, y, lhsShiftAmt);
					res = mDAG.GetNode(ISD.OR, loc, type, rotX, shlY);
				}
				else if (MatchOr(rhsShiftArg, lhsShiftArg))
				{
					// (shl X, C1) | (srl (X | Y), C2) --> (rotl X, C1) | (srl Y, C2)
					let rotX = mDAG.GetNode(ISD.ROTL, loc, type, x, lhsShiftAmt);
					let srlY = mDAG.GetNode(ISD.SRL, loc, type, y, rhsShiftAmt);
					res = mDAG.GetNode(ISD.OR, loc, type, rotX, srlY);
				}
				else
					return default;
				return ApplyMasks(res);
			}
			return default;
			// Requires funnel shift support.
		}
		// fold (or/add (shl x, C1), (srl x, C2)) -> (rotl x, C1)
		// fold (or/add (shl x, C1), (srl x, C2)) -> (rotr x, C2)
		// fold (or/add (shl x, C1), (srl y, C2)) -> (fshl x, y, C1)
		// fold (or/add (shl x, C1), (srl y, C2)) -> (fshr x, y, C2)
		// iff C1+C2 == EltSizeInBits
		if (SDPattern.MatchBinaryPredicate(lhsShiftAmt, rhsShiftAmt, scope => MatchRotateSum))
		{
			SDValue res = default;
			if (isRotate && (hasROTL || hasROTR || !(hasFSHL || hasFSHR)))
			{
				let useROTL = !mLegalOperations || hasROTL;
				res = mDAG.GetNode(useROTL ? ISD.ROTL : ISD.ROTR, loc, type, lhsShiftArg, useROTL ? lhsShiftAmt : rhsShiftAmt);
			}
			else
			{
				let useFSHL = !mLegalOperations || hasFSHL;
				res = mDAG.GetNode(useFSHL ? ISD.FSHL : ISD.FSHR, loc, type, lhsShiftArg, rhsShiftArg, useFSHL ? lhsShiftAmt : rhsShiftAmt);
			}
			return ApplyMasks(res);
		}
		// Even pre-legalization, we can't easily rotate/funnel-shift by a variable
		// shift.
		if (!hasROTL && !hasROTR && !hasFSHL && !hasFSHR)
			return default;
		// If there is a mask here, and we have a variable shift, we can't be sure
		// that we're masking out the right stuff.
		if ((lhsMask.mNode != null) || (rhsMask.mNode != null))
			return default;
		// If the shift amount is sign/zext/any-extended just peel it off.
		var lExtOp0 = lhsShiftAmt;
		var rExtOp0 = rhsShiftAmt;
		if (((lhsShiftAmt.Opcode == ISD.SIGN_EXTEND) || (lhsShiftAmt.Opcode == ISD.ZERO_EXTEND) || (lhsShiftAmt.Opcode == ISD.ANY_EXTEND) ||
			(lhsShiftAmt.Opcode == ISD.TRUNCATE)) && ((rhsShiftAmt.Opcode == ISD.SIGN_EXTEND) || (rhsShiftAmt.Opcode == ISD.ZERO_EXTEND) ||
			(rhsShiftAmt.Opcode == ISD.ANY_EXTEND) || (rhsShiftAmt.Opcode == ISD.TRUNCATE)))
		{
			lExtOp0 = lhsShiftAmt[0];
			rExtOp0 = rhsShiftAmt[0];
		}
		if (isRotate && (hasROTL || hasROTR))
		{
			let tryL = MatchRotatePosNeg(lhsShiftArg, lhsShiftAmt, rhsShiftAmt, lExtOp0, rExtOp0, fromAdd, hasROTL, ISD.ROTL, ISD.ROTR, loc);
			if (tryL.IsValid)
				return tryL;
			let tryR = MatchRotatePosNeg(rhsShiftArg, rhsShiftAmt, lhsShiftAmt, rExtOp0, lExtOp0, fromAdd, hasROTR, ISD.ROTR, ISD.ROTL, loc);
			if (tryR.IsValid)
				return tryR;
		}
		let tryL = MatchFunnelPosNeg(lhsShiftArg, rhsShiftArg, lhsShiftAmt, rhsShiftAmt, lExtOp0, rExtOp0, fromAdd, hasFSHL, ISD.FSHL, ISD.FSHR, loc);
		if (tryL.IsValid)
			return tryL;
		let tryR = MatchFunnelPosNeg(lhsShiftArg, rhsShiftArg, rhsShiftAmt, lhsShiftAmt, rExtOp0, lExtOp0, fromAdd, hasFSHR, ISD.FSHR, ISD.FSHL, loc);
		if (tryR.IsValid)
			return tryR;
		return default;
	}
}
