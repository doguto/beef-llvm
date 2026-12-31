// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (negated expressions)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	public virtual SDValue GetNegatedExpression(SDValue op, SelectionDAG dag, bool legalOps, bool optForSize, ref NegatibleCost cost, int depth = 0)
	{
		var op;
		var depth;
		// fneg is removable even if it has multiple uses.
		if ((op.Opcode == ISD.FNEG) || (op.Opcode == ISD.VP_FNEG))
		{
			cost = NegatibleCost.Cheaper;
			return op[0];
		}
		// Don't recurse exponentially.
		if (depth > SelectionDAG.cMaxRecursionDepth)
			return default;
		// Pre-increment recursion depth for use in recursive calls.
		depth++;
		let flags = op.mNode.mFlags;
		let type = op.Type;
		int32 opcode = op.Opcode;
		// Don't allow anything with multiple uses unless we know it is free.
		if (!op.HasOneUse && (opcode != ISD.ConstantFP))
		{
			let isFreeExtend = (opcode == ISD.FP_EXTEND) && IsFPExtFree(type, op[0].Type);
			if (!isFreeExtend)
				return default;
		}
		void RemoveDeadNode(SDValue n)
		{
			if (n.IsValid && n.mNode.UseEmpty)
				dag.RemoveDeadNode(n.mNode);
		}
		SDLoc loc = op;
		// Because getNegatedExpression can delete nodes we need a handle to keep
		// temporary nodes alive in case the recursion manages to create an identical
		// node.
		let handles = scope List<HandleSDNode>();
		defer { ClearAndDeleteItems!(handles); }
		switch (opcode)
		{
		case ISD.ConstantFP:
			// Don't invert constant FP values after legalization unless the target says
			// the negated constant is legal.
			let isOpLegal = IsOperationLegal(ISD.ConstantFP, type) || IsFPImmLegal(-((ConstantFPSDNode)op.mNode).APFValue);
			if (legalOps && !isOpLegal)
				break;
			var v = ((ConstantFPSDNode)op.mNode).APFValue;
			v = -v;
			let cfp = dag.GetConstantFP(v, loc, type);
			// If we already have the use of the negated floating constant, it is free
			// to negate it even it has multiple uses.
			if (!op.HasOneUse && cfp.UseEmpty)
				break;
			cost = NegatibleCost.Neutral;
			return cfp;
		case ISD.SPLAT_VECTOR:
			// fold splat_vector(fneg(X)) -> splat_vector(-X)
			let x = op[0];
			if (!IsOperationLegal(ISD.SPLAT_VECTOR, type))
				break;
			let negX = GetCheaperNegatedExpression(x, dag, legalOps, optForSize);
			if (!negX.IsValid)
				break;
			cost = NegatibleCost.Cheaper;
			return dag.GetNode(ISD.SPLAT_VECTOR, loc, type, negX);
		case ISD.BUILD_VECTOR:
			// Only permit BUILD_VECTOR of constants.
			if (op.mNode.AnyOperand(scope (n) => !n.IsUndef && !(n.mNode is ConstantFPSDNode)))
				break;
			let isOpLegal = (IsOperationLegal(ISD.ConstantFP, type) && IsOperationLegal(ISD.BUILD_VECTOR, type)) ||
				op.mNode.AllOperands(scope (n) => n.IsUndef || IsFPImmLegal(-((ConstantFPSDNode)n.mNode).APFValue));
			if (legalOps && !isOpLegal)
				break;
			let ops = scope List<SDValue>();
			for (let c in op.mNode.Operands)
			{
				if (c.IsUndef)
				{
					ops.Add(c);
					continue;
				}
				var v = ((ConstantFPSDNode)c.mNode).APFValue;
				v = -v;
				ops.Add(dag.GetConstantFP(v, loc, c.Type));
			}
			cost = NegatibleCost.Neutral;
			return dag.GetBuildVector(type, loc, ops);
		case ISD.FADD:
			if (!flags.Has(.NoSignedZeros))
				break;
			// After operation legalization, it might not be legal to create new FSUBs.
			if (legalOps && !IsOperationLegalOrCustom(ISD.FSUB, type))
				break;
			let x = op[0];
			let y = op[1];
			// fold (fneg (fadd X, Y)) -> (fsub (fneg X), Y)
			var costX = NegatibleCost.Expensive;
			var negX = GetNegatedExpression(x, dag, legalOps, optForSize, ref costX, depth);
			// Prevent this node from being deleted by the next call.
			if (negX.IsValid)
				handles.Add(new HandleSDNode(negX));
			// fold (fneg (fadd X, Y)) -> (fsub (fneg Y), X)
			var costY = NegatibleCost.Expensive;
			let negY = GetNegatedExpression(y, dag, legalOps, optForSize, ref costY, depth);
			// We're done with the handles.
			ClearAndDeleteItems!(handles);
			// Negate the X if its cost is less or equal than Y.
			if (negX.IsValid && (costX <= costY))
			{
				cost = costX;
				let n = dag.GetNode(ISD.FSUB, loc, type, negX, y, flags);
				if (negY != n)
					RemoveDeadNode(negY);
				return n;
			}
			// Negate the Y if it is not expensive.
			if (negY.IsValid)
			{
				cost = costY;
				let n = dag.GetNode(ISD.FSUB, loc, type, negY, x, flags);
				if (negX != n)
					RemoveDeadNode(negX);
				return n;
			}
		case ISD.FSUB:
			// We can't turn -(A-B) into B-A when we honor signed zeros.
			if (!flags.Has(.NoSignedZeros))
				break;
			let x = op[0];
			let y = op[1];
			// fold (fneg (fsub 0, Y)) -> Y
			let c = SDPattern.IsConstOrConstSplatFP(x, true);
			if (c != null)
			{
				if (c.IsZero)
				{
					cost = NegatibleCost.Cheaper;
					return y;
				}
			}
			// fold (fneg (fsub X, Y)) -> (fsub Y, X)
			cost = NegatibleCost.Neutral;
			return dag.GetNode(ISD.FSUB, loc, type, y, x, flags);
		case ISD.FMUL, ISD.FDIV:
			let x = op[0];
			let y = op[1];
			// fold (fneg (fmul X, Y)) -> (fmul (fneg X), Y)
			var costX = NegatibleCost.Expensive;
			var negX = GetNegatedExpression(x, dag, legalOps, optForSize, ref costX, depth);
			// Prevent this node from being deleted by the next call.
			if (negX.IsValid)
				handles.Add(new HandleSDNode(negX));
			// fold (fneg (fmul X, Y)) -> (fmul X, (fneg Y))
			var costY = NegatibleCost.Expensive;
			let negY = GetNegatedExpression(y, dag, legalOps, optForSize, ref costY, depth);
			// We're done with the handles.
			ClearAndDeleteItems!(handles);
			// Negate the X if its cost is less or equal than Y.
			if (negX.IsValid && (costX <= costY))
			{
				cost = costX;
				let n = dag.GetNode(opcode, loc, type, negX, y, flags);
				if (negY != n)
					RemoveDeadNode(negY);
				return n;
			}
			// Ignore X * 2.0 because that is expected to be canonicalized to X + X.
			let c = SDPattern.IsConstOrConstSplatFP(op[1]);
			if (c != null)
			{
				if (c.IsExactlyValue(2.0) && (op.Opcode == ISD.FMUL))
					break;
			}
			// Negate the Y if it is not expensive.
			if (negY.IsValid)
			{
				cost = costY;
				let n = dag.GetNode(opcode, loc, type, x, negY, flags);
				if (negX != n)
					RemoveDeadNode(negX);
				return n;
			}
		case ISD.FMA, ISD.FMULADD, ISD.FMAD:
			if (!flags.Has(.NoSignedZeros))
				break;
			let x = op[0];
			let y = op[1];
			let z = op[2];
			var costZ = NegatibleCost.Expensive;
			var negZ = GetNegatedExpression(z, dag, legalOps, optForSize, ref costZ, depth);
			// Give up if fail to negate the Z.
			if (!negZ.IsValid)
				break;
			// Prevent this node from being deleted by the next two calls.
			handles.Add(new HandleSDNode(negZ));
			// fold (fneg (fma X, Y, Z)) -> (fma (fneg X), Y, (fneg Z))
			var costX = NegatibleCost.Expensive;
			var negX = GetNegatedExpression(x, dag, legalOps, optForSize, ref costX, depth);
			// Prevent this node from being deleted by the next call.
			if (negX.IsValid)
				handles.Add(new HandleSDNode(negX));
			// fold (fneg (fma X, Y, Z)) -> (fma X, (fneg Y), (fneg Z))
			var costY = NegatibleCost.Expensive;
			let negY = GetNegatedExpression(y, dag, legalOps, optForSize, ref costY, depth);
			// We're done with the handles.
			ClearAndDeleteItems!(handles);
			// Negate the X if its cost is less or equal than Y.
			if (negX.IsValid && (costX <= costY))
			{
				cost = Math.Min(costX, costZ);
				let n = dag.GetNode(opcode, loc, type, negX, y, negZ, flags);
				if (negY != n)
					RemoveDeadNode(negY);
				return n;
			}
			// Negate the Y if it is not expensive.
			if (negY.IsValid)
			{
				cost = Math.Min(costY, costZ);
				let n = dag.GetNode(opcode, loc, type, x, negY, negZ, flags);
				if (negX != n)
					RemoveDeadNode(negX);
				return n;
			}
		case ISD.FP_EXTEND, ISD.FSIN:
			let negV = GetNegatedExpression(op[0], dag, legalOps, optForSize, ref cost, depth);
			if (negV.IsValid)
				return dag.GetNode(opcode, loc, type, negV);
		case ISD.FP_ROUND:
			let negV = GetNegatedExpression(op[0], dag, legalOps, optForSize, ref cost, depth);
			if (negV.IsValid)
				return dag.GetNode(ISD.FP_ROUND, loc, type, negV, op[1]);
		case ISD.SELECT, ISD.VSELECT:
			// fold (fneg (select C, LHS, RHS)) -> (select C, (fneg LHS), (fneg RHS))
			// iff at least one cost is cheaper and the other is neutral/cheaper
			let lhs = op[1];
			var costLHS = NegatibleCost.Expensive;
			var negLHS = GetNegatedExpression(lhs, dag, legalOps, optForSize, ref costLHS, depth);
			if (!negLHS.IsValid || (costLHS > NegatibleCost.Neutral))
			{
				RemoveDeadNode(negLHS);
				break;
			}
			// Prevent this node from being deleted by the next call.
			handles.Add(new HandleSDNode(negLHS));
			let rhs = op[2];
			var costRHS = NegatibleCost.Expensive;
			let negRHS = GetNegatedExpression(rhs, dag, legalOps, optForSize, ref costRHS, depth);
			// We're done with the handles.
			ClearAndDeleteItems!(handles);
			if (!negRHS.IsValid || (costRHS > NegatibleCost.Neutral) || ((costLHS != NegatibleCost.Cheaper) &&
				(costRHS != NegatibleCost.Cheaper)))
			{
				RemoveDeadNode(negLHS);
				RemoveDeadNode(negRHS);
				break;
			}
			cost = Math.Min(costLHS, costRHS);
			return dag.GetSelect(loc, type, op[0], negLHS, negRHS);
		}
		return default;
	}

	/// Legalization Utilities
	public bool ExpandMULLOHI(int32 opcode, EVT type, SDLoc loc, SDValue lhs, SDValue rhs, List<SDValue> result, EVT hiLoVT, SelectionDAG dag, MulExpansionKind kind,
		SDValue ll = default, SDValue lh = default, SDValue rl = default, SDValue rh = default)
	{
		var ll;
		var lh;
		var rl;
		var rh;
		let hasMULHS = (kind == MulExpansionKind.Always) || IsOperationLegalOrCustom(ISD.MULHS, hiLoVT);
		let hasMULHU = (kind == MulExpansionKind.Always) || IsOperationLegalOrCustom(ISD.MULHU, hiLoVT);
		let hasSMULLOHI = (kind == MulExpansionKind.Always) || IsOperationLegalOrCustom(ISD.SMUL_LOHI, hiLoVT);
		let hasUMULLOHI = (kind == MulExpansionKind.Always) || IsOperationLegalOrCustom(ISD.UMUL_LOHI, hiLoVT);
		if (!hasMULHU && !hasMULHS && !hasUMULLOHI && !hasSMULLOHI)
			return false;
		int outerBitSize = type.ScalarBits;
		int innerBitSize = hiLoVT.ScalarBits;
		// LL, LH, RL, and RH must be either all NULL or all set to a value.
		let vts = dag.GetVTList(hiLoVT, hiLoVT);
		bool MakeMULLOHI(SDValue l, SDValue r, ref SDValue lo, ref SDValue hi, bool signed)
		{
			if ((signed && hasSMULLOHI) || (!signed && hasUMULLOHI))
			{
				lo = dag.GetNode(signed ? ISD.SMUL_LOHI : ISD.UMUL_LOHI, loc, vts, l, r);
				hi = SDValue(lo.mNode, 1);
				return true;
			}
			if ((signed && hasMULHS) || (!signed && hasMULHU))
			{
				lo = dag.GetNode(ISD.MUL, loc, hiLoVT, l, r);
				hi = dag.GetNode(signed ? ISD.MULHS : ISD.MULHU, loc, hiLoVT, l, r);
				return true;
			}
			return false;
		}
		SDValue lo = default;
		SDValue hi = default;
		if ((ll.mNode == null) && (rl.mNode == null) && IsOperationLegalOrCustom(ISD.TRUNCATE, hiLoVT))
		{
			ll = dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, lhs);
			rl = dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, rhs);
		}
		if (ll.mNode == null)
			return false;
		let highMask = APInt.HighBitsSet(outerBitSize, innerBitSize);
		if (dag.MaskedValueIsZero(lhs, highMask) && dag.MaskedValueIsZero(rhs, highMask))
		{
			// The inputs are both zero-extended.
			if (MakeMULLOHI(ll, rl, ref lo, ref hi, false))
			{
				result.Add(lo);
				result.Add(hi);
				if (opcode != ISD.MUL)
				{
					let zero = dag.GetConstant(0, loc, hiLoVT);
					result.Add(zero);
					result.Add(zero);
				}
				return true;
			}
		}
		if (!type.IsVector && (opcode == ISD.MUL) && (dag.ComputeMaxSignificantBits(lhs) <= innerBitSize) &&
			(dag.ComputeMaxSignificantBits(rhs) <= innerBitSize))
		{
			// The input values are both sign-extended.
			// TODO non-MUL case?
			if (MakeMULLOHI(ll, rl, ref lo, ref hi, true))
			{
				result.Add(lo);
				result.Add(hi);
				return true;
			}
		}
		int shiftAmount = outerBitSize - innerBitSize;
		let shift = dag.GetShiftAmountConstant((uint64)shiftAmount, type, loc);
		if ((lh.mNode == null) && (rh.mNode == null) && IsOperationLegalOrCustom(ISD.SRL, type) && IsOperationLegalOrCustom(ISD.TRUNCATE, hiLoVT))
		{
			lh = dag.GetNode(ISD.SRL, loc, type, lhs, shift);
			lh = dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, lh);
			rh = dag.GetNode(ISD.SRL, loc, type, rhs, shift);
			rh = dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, rh);
		}
		if (lh.mNode == null)
			return false;
		if (!MakeMULLOHI(ll, rl, ref lo, ref hi, false))
			return false;
		result.Add(lo);
		if (opcode == ISD.MUL)
		{
			rh = dag.GetNode(ISD.MUL, loc, hiLoVT, ll, rh);
			lh = dag.GetNode(ISD.MUL, loc, hiLoVT, lh, rl);
			hi = dag.GetNode(ISD.ADD, loc, hiLoVT, hi, rh);
			hi = dag.GetNode(ISD.ADD, loc, hiLoVT, hi, lh);
			result.Add(hi);
			return true;
		}
		// Compute the full width result.
		SDValue Merge(SDValue lo, SDValue hi)
		{
			var hi;
			var lo;
			lo = dag.GetNode(ISD.ZERO_EXTEND, loc, type, lo);
			hi = dag.GetNode(ISD.ZERO_EXTEND, loc, type, hi);
			hi = dag.GetNode(ISD.SHL, loc, type, hi, shift);
			return dag.GetNode(ISD.OR, loc, type, lo, hi);
		}
		var next = dag.GetNode(ISD.ZERO_EXTEND, loc, type, hi);
		if (!MakeMULLOHI(ll, rh, ref lo, ref hi, false))
			return false;
		// This is effectively the add part of a multiply-add of half-sized operands,
		// so it cannot overflow.
		next = dag.GetNode(ISD.ADD, loc, type, next, Merge(lo, hi));
		if (!MakeMULLOHI(lh, rl, ref lo, ref hi, false))
			return false;
		let zero = dag.GetConstant(0, loc, hiLoVT);
		let boolType = GetSetCCResultType(dag.mDataLayout, type);
		let useGlue = IsOperationLegalOrCustom(ISD.ADDC, type) && IsOperationLegalOrCustom(ISD.ADDE, type);
		if (useGlue)
			next = dag.GetNode(ISD.ADDC, loc, dag.GetVTList(type, MVT.Glue), next, Merge(lo, hi));
		else
			next = dag.GetNode(ISD.UADDO_CARRY, loc, dag.GetVTList(type, boolType), next, Merge(lo, hi), dag.GetConstant(0, loc, boolType));
		let carry = next.GetValue(1);
		result.Add(dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, next));
		next = dag.GetNode(ISD.SRL, loc, type, next, shift);
		if (!MakeMULLOHI(lh, rh, ref lo, ref hi, opcode == ISD.SMUL_LOHI))
			return false;
		if (useGlue)
			hi = dag.GetNode(ISD.ADDE, loc, dag.GetVTList(hiLoVT, MVT.Glue), hi, zero, carry);
		else
			hi = dag.GetNode(ISD.UADDO_CARRY, loc, dag.GetVTList(hiLoVT, boolType), hi, zero, carry);
		next = dag.GetNode(ISD.ADD, loc, type, next, Merge(lo, hi));
		if (opcode == ISD.SMUL_LOHI)
		{
			var nextSub = dag.GetNode(ISD.SUB, loc, type, next, dag.GetNode(ISD.ZERO_EXTEND, loc, type, rl));
			next = dag.GetSelectCC(loc, lh, zero, nextSub, next, CondCode.SETLT);
			nextSub = dag.GetNode(ISD.SUB, loc, type, next, dag.GetNode(ISD.ZERO_EXTEND, loc, type, ll));
			next = dag.GetSelectCC(loc, rh, zero, nextSub, next, CondCode.SETLT);
		}
		result.Add(dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, next));
		next = dag.GetNode(ISD.SRL, loc, type, next, shift);
		result.Add(dag.GetNode(ISD.TRUNCATE, loc, hiLoVT, next));
		return true;
	}
}
