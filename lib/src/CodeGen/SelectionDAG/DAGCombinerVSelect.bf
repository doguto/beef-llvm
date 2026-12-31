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
	/// A vector select of 2 constant vectors can be simplified to math/logic to
	/// avoid a variable select instruction and possibly avoid constant loads.
	SDValue FoldVSelectOfConstants(SDNode n)
	{
		let cond = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let type = n.GetType(0);
		if (!cond.HasOneUse || (cond.ScalarBits != 1) || !ShouldConvertSelectOfConstantsToMath(cond, type, mTLI) ||
			!SDPattern.IsBuildVectorOfConstants(n1.mNode) || !SDPattern.IsBuildVectorOfConstants(n2.mNode))
			return default;
		// Check if we can use the condition value to increment/decrement a single
		// constant value. This simplifies a select to an add and removes a constant
		// load/materialization from the general case.
		var allAddOne = true;
		var allSubOne = true;
		let elts = type.Count;
		for (int i = 0; i != elts; i++)
		{
			let n1Elt = n1[i];
			let n2Elt = n2[i];
			if (n1Elt.IsUndef)
				continue;
			// N2 should not contain undef values since it will be reused in the fold.
			if (n2Elt.IsUndef || (n1Elt.Type != n2Elt.Type))
			{
				allAddOne = false;
				allSubOne = false;
				break;
			}
			let c1 = n1Elt.mNode.AsAPIntValue;
			let c2 = n2Elt.mNode.AsAPIntValue;
			if (c1 != (c2 + 1))
				allAddOne = false;
			if (c1 != (c2 - 1))
				allSubOne = false;
		}
		// Further simplifications for the extra-special cases where the constants are
		// all 0 or all -1 should be implemented as folds of these patterns.
		SDLoc loc = n;
		if (allAddOne || allSubOne)
		{
			// vselect <N x i1> Cond, C+1, C --> add (zext Cond), C
			// vselect <N x i1> Cond, C-1, C --> add (sext Cond), C
			int32 extendOpcode = allAddOne ? ISD.ZERO_EXTEND : ISD.SIGN_EXTEND;
			let extendedCond = mDAG.GetNode(extendOpcode, loc, type, cond);
			return mDAG.GetNode(ISD.ADD, loc, type, extendedCond, n2);
		}
		// select Cond, Pow2C, 0 --> (zext Cond) << log2(Pow2C)
		APInt pow2C = default;
		if (SDPattern.IsConstantSplatVector(n1.mNode, out pow2C) && pow2C.IsPowerOf2 && SDPattern.IsNullOrNullSplat(n2))
		{
			let zextCond = mDAG.GetZExtOrTrunc(cond, loc, type);
			let shAmtC = mDAG.GetConstant((uint64)pow2C.ExactLogBase2, loc, type);
			return mDAG.GetNode(ISD.SHL, loc, type, zextCond, shAmtC);
		}
		let v = FoldSelectOfConstantsUsingSra(n, loc, mDAG);
		if (v.IsValid)
			return v;
		// The general case for select-of-constants:
		// vselect <N x i1> Cond, C1, C2 --> xor (and (sext Cond), (C1^C2)), C2
		// ...but that only makes sense if a vselect is slower than 2 logic ops, so
		// leave that to a machine-specific pass.
		return default;
	}

	SDValue VisitVPSELECT(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		SDLoc loc = n;
		let v = mDAG.SimplifySelect(n0, n1, n2);
		if (v.IsValid)
			return v;
		let v = FoldBoolSelectToLogic(n, loc, mDAG);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue CombineVSelectWithAllOnesOrZeros(SDValue cond, SDValue tVal, SDValue fVal, TargetLowering tli, SelectionDAG dag, SDLoc loc)
	{
		var cond;
		var tVal;
		var fVal;
		let type = tVal.Type;
		if (!tli.IsTypeLegal(type))
			return default;
		let condVT = cond.Type;
		var isTAllZero = SDPattern.IsConstantSplatVectorAllZeros(tVal.mNode);
		var isTAllOne = SDPattern.IsConstantSplatVectorAllOnes(tVal.mNode);
		var isFAllZero = SDPattern.IsConstantSplatVectorAllZeros(fVal.mNode);
		var isFAllOne = SDPattern.IsConstantSplatVectorAllOnes(fVal.mNode);
		// no vselect(cond, 0/-1, X) or vselect(cond, X, 0/-1), return
		if (!isTAllZero && !isTAllOne && !isFAllZero && !isFAllOne)
			return default;
		// select Cond, 0, 0 → 0
		if (isTAllZero && isFAllZero)
			return type.IsFloatingPoint ? dag.GetConstantFP(0.0, loc, type) : dag.GetConstant(0, loc, type);
		// check select(setgt lhs, -1), 1, -1 --> or (sra lhs, bitwidth - 1), 1
		APInt tValAPInt = default;
		if ((cond.Opcode == ISD.SETCC) && (cond[2] == dag.GetCondCode(CondCode.SETGT)) && (cond[0].Type == type) && type.IsSimple &&
			SDPattern.IsConstantSplatVector(tVal.mNode, out tValAPInt) && tValAPInt.IsOne && SDPattern.IsConstantSplatVectorAllOnes(cond[1].mNode) &&
			SDPattern.IsConstantSplatVectorAllOnes(fVal.mNode))
			return default;
		// To use the condition operand as a bitwise mask, it must have elements that
		// are the same size as the select elements. i.e, the condition operand must
		// have already been promoted from the IR select condition type <N x i1>.
		// Don't check if the types themselves are equal because that excludes
		// vector floating-point selects.
		if (condVT.ScalarBits != type.ScalarBits)
			return default;
		// Cond value must be 'sign splat' to be converted to a logical op.
		if (dag.ComputeNumSignBits(cond) != condVT.ScalarBits)
			return default;
		// Try inverting Cond and swapping T/F if it gives all-ones/all-zeros form
		if (!isTAllOne && !isFAllZero && cond.HasOneUse && (cond.Opcode == ISD.SETCC) &&
			(tli.GetSetCCResultType(dag.mDataLayout, type) == condVT))
		{
			if (isTAllZero || isFAllOne)
			{
				var cc = cond[2];
				let inverseCC = ((CondCodeSDNode)cc.mNode).mCondition.GetInverse(cond[0].Type);
				cond = dag.GetSetCC(loc, condVT, cond[0], cond[1], inverseCC);
				Swap!(tVal, fVal);
				Swap!(isTAllOne, isFAllOne);
				Swap!(isTAllZero, isFAllZero);
			}
		}
		// select Cond, -1, 0 → bitcast Cond
		if (isTAllOne && isFAllZero)
			return dag.GetBitcast(type, cond);
		// select Cond, -1, x → or Cond, x
		if (isTAllOne)
		{
			let x = dag.GetBitcast(condVT, dag.GetFreeze(fVal));
			let or = dag.GetNode(ISD.OR, loc, condVT, cond, x);
			return dag.GetBitcast(type, or);
		}
		// select Cond, x, 0 → and Cond, x
		if (isFAllZero)
		{
			let x = dag.GetBitcast(condVT, dag.GetFreeze(tVal));
			let and = dag.GetNode(ISD.AND, loc, condVT, cond, x);
			return dag.GetBitcast(type, and);
		}
		// select Cond, 0, x -> and not(Cond), x
		if (isTAllZero && (SDPattern.IsBitwiseNot(SDPattern.PeekThroughBitcasts(cond)) || tli.HasAndNot(cond)))
		{
			let x = dag.GetBitcast(condVT, dag.GetFreeze(fVal));
			let and = dag.GetNode(ISD.AND, loc, condVT, dag.GetNot(loc, cond, condVT), x);
			return dag.GetBitcast(type, and);
		}
		return default;
	}

	SDValue VisitVSELECT(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let type = n.GetType(0);
		SDLoc loc = n;
		let v = mDAG.SimplifySelect(n0, n1, n2);
		if (v.IsValid)
			return v;
		let v = FoldBoolSelectToLogic(n, loc, mDAG);
		if (v.IsValid)
			return v;
		// vselect (not Cond), N1, N2 -> vselect Cond, N2, N1
		if (!mTLI.IsTargetCanonicalSelect(n))
		{
			let f = ExtractBooleanFlip(n0, mDAG, mTLI, false);
			if (f.IsValid)
				return mDAG.GetSelect(loc, type, f, n2, n1);
		}
		// select (sext m), (add X, C), X --> (add X, (and C, (sext m))))
		if ((n1.Opcode == ISD.ADD) && (n1[0] == n2) && n1.mNode.HasOneUse && mDAG.IsConstantIntBuildVectorOrConstantInt(n1[1]) &&
			(n0.ScalarBits == n1.ScalarBits) && (mTLI.GetBooleanContents(n0.Type) == BooleanContent.ZeroOrNegativeOne))
			return mDAG.GetNode(ISD.ADD, loc, n1.Type, n2, mDAG.GetNode(ISD.AND, loc, n0.Type, n1[1], n0));
		// Canonicalize integer abs.
		// vselect (setg[te] X,  0),  X, -X ->
		// vselect (setgt    X, -1),  X, -X ->
		// vselect (setl[te] X,  0), -X,  X ->
		// Y = sra (X, size(X)-1); xor (add (X, Y), Y)
		if (n0.Opcode == ISD.SETCC)
		{
			let lhs = n0[0];
			let rhs = n0[1];
			let cc = ((CondCodeSDNode)n0[2].mNode).mCondition;
			var isAbs = false;
			let rhsIsAllZeros = SDPattern.IsBuildVectorAllZeros(rhs.mNode);
			if (((rhsIsAllZeros && ((cc == CondCode.SETGT) || (cc == CondCode.SETGE))) || (SDPattern.IsBuildVectorAllOnes(rhs.mNode) && (cc == CondCode.SETGT))) &&
				(n1 == lhs) && (n2.Opcode == ISD.SUB) && (n1 == n2[1]))
				isAbs = SDPattern.IsBuildVectorAllZeros(n2[0].mNode);
			else if (rhsIsAllZeros && ((cc == CondCode.SETLT) || (cc == CondCode.SETLE)) && (n2 == lhs) && (n1.Opcode == ISD.SUB) && (n2 == n1[1]))
				isAbs = SDPattern.IsBuildVectorAllZeros(n1[0].mNode);
			if (isAbs)
			{
				if (mTLI.IsOperationLegalOrCustom(ISD.ABS, type))
					return mDAG.GetNode(ISD.ABS, loc, type, lhs);
				let shift = mDAG.GetNode(ISD.SRA, loc, type, lhs, mDAG.GetShiftAmountConstant((uint64)(type.ScalarBits - 1), type, loc));
				let add = mDAG.GetNode(ISD.ADD, loc, type, lhs, shift);
				AddToWorklist(shift.mNode);
				AddToWorklist(add.mNode);
				return mDAG.GetNode(ISD.XOR, loc, type, add, shift);
			}
			// vselect x, y (fcmp lt x, y) -> fminnum x, y
			// vselect x, y (fcmp gt x, y) -> fmaxnum x, y
			// This is OK if we don't care about what happens if either operand is a
			// NaN.
			if (n0.HasOneUse && IsLegalToCombineMinNumMaxNum(mDAG, lhs, rhs, n.mFlags, mTLI))
			{
				let fMinMax = CombineMinNumMaxNum(loc, type, lhs, rhs, n1, n2, cc);
				if (fMinMax.IsValid)
					return fMinMax;
			}
			let s = PerformMinMaxFpToSatCombine(lhs, rhs, n1, n2, cc, mDAG);
			if (s.IsValid)
				return s;
			let s = PerformUMinFpToSatCombine(lhs, rhs, n1, n2, cc, mDAG);
			if (s.IsValid)
				return s;
			// If this select has a condition (setcc) with narrower operands than the
			// select, try to widen the compare to match the select width.
			// TODO: This should be extended to handle any constant.
			// TODO: This could be extended to handle non-loading patterns, but that
			//       requires thorough testing to avoid regressions.
			if (SDPattern.IsNullOrNullSplat(rhs))
			{
				let narrowVT = lhs.Type;
				let wideVT = n1.Type.ChangeVectorElementTypeToInteger();
				let setCCVT = GetSetCCResultType(lhs.Type);
				int setCCWidth = setCCVT.ScalarBits;
				int wideWidth = wideVT.ScalarBits;
				let isSigned = cc.IsSignedInt;
				let loadExtOpcode = isSigned ? LoadExtType.SExtLoad : LoadExtType.ZExtLoad;
				if ((lhs.Opcode == ISD.LOAD) && lhs.HasOneUse && (setCCWidth != 1) && (setCCWidth < wideWidth) &&
					mTLI.IsLoadExtLegalOrCustom(loadExtOpcode, wideVT, narrowVT) && mTLI.IsOperationLegalOrCustom(ISD.SETCC, wideVT))
				{
					// Both compare operands can be widened for free. The LHS can use an
					// extended load, and the RHS is a constant:
					//   vselect (ext (setcc load(X), C)), N1, N2 -->
					//   vselect (setcc extload(X), C'), N1, N2
					int32 extOpcode = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
					let wideLHS = mDAG.GetNode(extOpcode, loc, wideVT, lhs);
					let wideRHS = mDAG.GetNode(extOpcode, loc, wideVT, rhs);
					let wideSetCCVT = GetSetCCResultType(wideVT);
					let wideSetCC = mDAG.GetSetCC(loc, wideSetCCVT, wideLHS, wideRHS, cc);
					return mDAG.GetSelect(loc, n1.Type, wideSetCC, n1, n2);
				}
			}
			let abd = FoldSelectToABD(lhs, rhs, n1, n2, cc, loc);
			if (abd.IsValid)
				return abd;
			// Match VSELECTs into add with unsigned saturation.
			if (HasOperation(ISD.UADDSAT, type))
			{
				// Check if one of the arms of the VSELECT is vector with all bits set.
				// If it's on the left side invert the predicate to simplify logic below.
				SDValue other = default;
				var satCC = cc;
				if (SDPattern.IsConstantSplatVectorAllOnes(n1.mNode))
				{
					other = n2;
					satCC = satCC.GetInverse(type.Scalar);
				}
				else if (SDPattern.IsConstantSplatVectorAllOnes(n2.mNode))
					other = n1;
				if (other.IsValid && (other.Opcode == ISD.ADD))
				{
					var condLHS = lhs;
					var condRHS = rhs;
					let opLHS = other[0];
					let opRHS = other[1];
					// Canonicalize condition operands.
					if (satCC == CondCode.SETUGE)
					{
						Swap!(condLHS, condRHS);
						satCC = CondCode.SETULE;
					}
					// We can test against either of the addition operands.
					// x <= x+y ? x+y : ~0 --> uaddsat x, y
					// x+y >= x ? x+y : ~0 --> uaddsat x, y
					if ((satCC == CondCode.SETULE) && (other == condRHS) && ((opLHS == condLHS) || (opRHS == condLHS)))
						return mDAG.GetNode(ISD.UADDSAT, loc, type, opLHS, opRHS);
					if ((opRHS.Opcode == condRHS.Opcode) && ((opRHS.Opcode == ISD.BUILD_VECTOR) || (opRHS.Opcode == ISD.SPLAT_VECTOR)) && (condLHS == opLHS))
					{
						// If the RHS is a constant we have to reverse the const
						// canonicalization.
						// x >= ~C ? x+C : ~0 --> uaddsat x, C
						bool MatchUADDSAT(ConstantSDNode op, ConstantSDNode cond) => cond.APIntValue == ~op.APIntValue;
						if ((satCC == CondCode.SETULE) && SDPattern.MatchBinaryPredicate(opRHS, condRHS, scope => MatchUADDSAT))
							return mDAG.GetNode(ISD.UADDSAT, loc, type, opLHS, opRHS);
					}
				}
			}
			// Match VSELECTs into sub with unsigned saturation.
			if (HasOperation(ISD.USUBSAT, type))
			{
				// Check if one of the arms of the VSELECT is a zero vector. If it's on
				// the left side invert the predicate to simplify logic below.
				SDValue other = default;
				var satCC = cc;
				if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				{
					other = n2;
					satCC = satCC.GetInverse(type.Scalar);
				}
				else if (SDPattern.IsConstantSplatVectorAllZeros(n2.mNode))
					other = n1;
				// zext(x) >= y ? trunc(zext(x) - y) : 0
				// --> usubsat(trunc(zext(x)),trunc(umin(y,SatLimit)))
				// zext(x) >  y ? trunc(zext(x) - y) : 0
				// --> usubsat(trunc(zext(x)),trunc(umin(y,SatLimit)))
				if (other.IsValid && (other.Opcode == ISD.TRUNCATE) && (other[0].Opcode == ISD.SUB) && ((satCC == CondCode.SETUGE) || (satCC == CondCode.SETUGT)))
				{
					let opLHS = other[0][0];
					let opRHS = other[0][1];
					if ((lhs == opLHS) && (rhs == opRHS) && (lhs.Opcode == ISD.ZERO_EXTEND))
					{
						let r = GetTruncatedUSUBSAT(type, lhs.Type, lhs, rhs, mDAG, loc);
						if (r.IsValid)
							return r;
					}
				}
				if (other.IsValid && (other.NumOperands == 2))
				{
					let condRHS = rhs;
					let opLHS = other[0];
					var opRHS = other[1];
					if (opLHS == lhs)
					{
						// Look for a general sub with unsigned saturation first.
						// x >= y ? x-y : 0 --> usubsat x, y
						// x >  y ? x-y : 0 --> usubsat x, y
						if (((satCC == CondCode.SETUGE) || (satCC == CondCode.SETUGT)) && (other.Opcode == ISD.SUB) && (opRHS == condRHS))
							return mDAG.GetNode(ISD.USUBSAT, loc, type, opLHS, opRHS);
						if ((opRHS.Opcode == ISD.BUILD_VECTOR) || (opRHS.Opcode == ISD.SPLAT_VECTOR))
						{
							if ((condRHS.Opcode == ISD.BUILD_VECTOR) || (condRHS.Opcode == ISD.SPLAT_VECTOR))
							{
								// If the RHS is a constant we have to reverse the const
								// canonicalization.
								// x > C-1 ? x+-C : 0 --> usubsat x, C
								bool MatchUSUBSAT(ConstantSDNode op, ConstantSDNode cond) => ((op == null) && (cond == null)) || ((op != null) && (cond != null) &&
									(cond.APIntValue == (-op.APIntValue - 1)));
								if ((satCC == CondCode.SETUGT) && (other.Opcode == ISD.ADD) && SDPattern.MatchBinaryPredicate(opRHS, condRHS, scope => MatchUSUBSAT, true))
								{
									opRHS = mDAG.GetNegative(opRHS, loc, type);
									return mDAG.GetNode(ISD.USUBSAT, loc, type, opLHS, opRHS);
								}
								// Another special case: If C was a sign bit, the sub has been
								// canonicalized into a xor.
								// FIXME: Would it be better to use computeKnownBits to
								// determine whether it's safe to decanonicalize the xor?
								// x s< 0 ? x^C : 0 --> usubsat x, C
								APInt splatValue = default;
								if ((satCC == CondCode.SETLT) && (other.Opcode == ISD.XOR) && SDPattern.IsConstantSplatVector(opRHS.mNode, out splatValue) &&
									SDPattern.IsConstantSplatVectorAllZeros(condRHS.mNode) && (splatValue == APInt.SignedMin(splatValue.Width)))
								{
									// Note that we have to rebuild the RHS constant here to
									// ensure we don't rely on particular values of undef lanes.
									opRHS = mDAG.GetConstant(splatValue, loc, type);
									return mDAG.GetNode(ISD.USUBSAT, loc, type, opLHS, opRHS);
								}
							}
						}
					}
				}
			}
			// (vselect (ugt x, C), (add x, ~C), x) -> (umin (add x, ~C), x)
			// (vselect (ult x, C), x, (add x, -C)) -> (umin x, (add x, -C))
			let uMin = FoldSelectToUMin(lhs, rhs, n1, n2, cc, loc);
			if (uMin.IsValid)
				return uMin;
		}
		if (SimplifySelectOps(n, n1, n2))
			return SDValue(n, 0);
		// Don't revisit N.
		// Fold (vselect all_ones, N1, N2) -> N1
		if (SDPattern.IsConstantSplatVectorAllOnes(n0.mNode))
			return n1;
		// Fold (vselect all_zeros, N1, N2) -> N2
		if (SDPattern.IsConstantSplatVectorAllZeros(n0.mNode))
			return n2;
		// The ConvertSelectToConcatVector function is assuming both the above
		// checks for (vselect (build_vector all{ones,zeros) ...) have been made
		// and addressed.
		if ((n1.Opcode == ISD.CONCAT_VECTORS) && (n2.Opcode == ISD.CONCAT_VECTORS) && SDPattern.IsBuildVectorOfConstants(n0.mNode))
		{
			let cv = ConvertSelectToConcatVector(n, mDAG);
			if (cv.IsValid)
				return cv;
		}
		let v = FoldVSelectOfConstants(n);
		if (v.IsValid)
			return v;
		if (HasOperation(ISD.SRA, type))
		{
			let v = FoldVSelectToSignBitSplatMask(n, mDAG);
			if (v.IsValid)
				return v;
		}
		if (SimplifyDemandedVectorElts(SDValue(n, 0)))
			return SDValue(n, 0);
		let v = CombineVSelectWithAllOnesOrZeros(n0, n1, n2, mTLI, mDAG, loc);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue VisitSELECTCC(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let n3 = n[3];
		var n4 = n[4];
		let cc = ((CondCodeSDNode)n4.mNode).mCondition;
		SDLoc loc = n;
		// fold select_cc lhs, rhs, x, x, cc -> x
		if (n2 == n3)
			return n2;
		// select_cc bool, 0, x, y, seteq -> select bool, y, x
		if ((cc == CondCode.SETEQ) && !mLegalTypes && (n0.Type == MVT.i1) && SDPattern.IsNullConstant(n1))
			return mDAG.GetSelect(loc, n2.Type, n0, n3, n2);
		// Determine if the condition we're dealing with is constant
		let scc = SimplifySetCC(GetSetCCResultType(n0.Type), n0, n1, cc, loc, false);
		if (scc.IsValid)
		{
			AddToWorklist(scc.mNode);
			// cond always true -> true val
			// cond always false -> false val
			if (let sccc = scc.mNode as ConstantSDNode)
				return sccc.IsZero ? n3 : n2;
			// When the condition is UNDEF, just return the first operand. This is
			// coherent the DAG creation, no setcc node is created in this case
			if (scc.mNode.IsUndef)
				return n2;
			// Fold to a simpler select_cc
			if (scc.Opcode == ISD.SETCC)
				return mDAG.GetNode(ISD.SELECT_CC, loc, n2.Type, scc[0], scc[1], n2, n3, scc[2], scc.mNode.mFlags);
		}
		// If we can fold this based on the true/false value, do so.
		if (SimplifySelectOps(n, n2, n3))
			return SDValue(n, 0);
		// Don't revisit N.
		// fold select_cc into other things, such as min/max/abs
		return SimplifySelectCC(loc, n0, n1, n2, n3, cc);
	}

	SDValue VisitSETCC(SDNode n)
	{
		// setcc is very commonly used as an argument to brcond. This pattern
		// also lend itself to numerous combines and, as a result, it is desired
		// we keep the argument to a brcond as a setcc as much as possible.
		let preferSetCC = n.HasOneUse && (n.FirstUser.mOpcode == ISD.BRCOND);
		let cond = ((CondCodeSDNode)n[2].mNode).mCondition;
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		SDLoc loc = n;
		let combined = SimplifySetCC(type, n0, n1, cond, loc, !preferSetCC);
		if (combined.IsValid)
		{
			// If we prefer to have a setcc, and we don't, we'll try our best to
			// recreate one using rebuildSetCC.
			if (preferSetCC && (combined.Opcode != ISD.SETCC))
			{
				let newSetCC = RebuildSetCC(combined);
				// We don't have anything interesting to combine to.
				if (newSetCC.mNode == n)
					return default;
				if (newSetCC.IsValid)
					return newSetCC;
			}
			return combined;
		}
		// Optimize
		//    1) (icmp eq/ne (and X, C0), (shift X, C1))
		// or
		//    2) (icmp eq/ne X, (rotate X, C1))
		// If C0 is a mask or shifted mask and the shift amt (C1) isolates the
		// remaining bits (i.e something like `(x64 & UINT32_MAX) == (x64 >> 32)`)
		// Then:
		// If C1 is a power of 2, then the rotate and shift+and versions are
		// equivilent, so we can interchange them depending on target preference.
		// Otherwise, if we have the shift+and version we can interchange srl/shl
		// which inturn affects the constant C0. We can use this to get better
		// constants again determined by target preference.
		if ((cond == CondCode.SETNE) || (cond == CondCode.SETEQ))
		{
			bool IsAndWithShift(SDValue a, SDValue b) => (a.Opcode == ISD.AND) && ((b.Opcode == ISD.SRL) || (b.Opcode == ISD.SHL)) && (a[0] == b[0]);
			bool IsRotateWithOp(SDValue a, SDValue b) => ((b.Opcode == ISD.ROTL) || (b.Opcode == ISD.ROTR)) && (b[0] == a);
			SDValue andOrOp = default;
			SDValue shiftOrRotate = default;
			var isRotate = false;
			// Find either shift+and or rotate pattern.
			if (IsAndWithShift(n0, n1))
			{
				andOrOp = n0;
				shiftOrRotate = n1;
			}
			else if (IsAndWithShift(n1, n0))
			{
				andOrOp = n1;
				shiftOrRotate = n0;
			}
			else if (IsRotateWithOp(n0, n1))
			{
				isRotate = true;
				andOrOp = n0;
				shiftOrRotate = n1;
			}
			else if (IsRotateWithOp(n1, n0))
			{
				isRotate = true;
				andOrOp = n1;
				shiftOrRotate = n0;
			}
			if (andOrOp.IsValid && shiftOrRotate.IsValid && shiftOrRotate.HasOneUse && (isRotate || andOrOp.HasOneUse))
			{
				let opVT = n0.Type;
				// Get constant shift/rotate amount and possibly mask (if its shift+and
				// variant).
				APInt? GetAPIntValue(SDValue op)
				{
					let cNode = SDPattern.IsConstOrConstSplat(op, false, false);
					if (cNode == null)
						return null;
					return cNode.APIntValue;
				}
				let andCMask = isRotate ? null : GetAPIntValue(andOrOp[1]);
				let shiftCAmt = GetAPIntValue(shiftOrRotate[1]);
				int numBits = opVT.ScalarBits;
				// We found constants.
				if (shiftCAmt.HasValue && (isRotate || andCMask.HasValue) && shiftCAmt.Value.ULt((uint64)numBits))
				{
					int32 shiftOpc = shiftOrRotate.Opcode;
					// Check that the constants meet the constraints.
					var canTransform = isRotate;
					if (!canTransform)
					{
						// Check that mask and shift compliment eachother
						canTransform = shiftCAmt.Value == ((uint64)(~andCMask.Value).PopCount());
						// Check that we are comparing all bits
						canTransform &= (shiftCAmt.Value + ((uint64)andCMask.Value.PopCount())) == ((uint64)numBits);
						// Check that the and mask is correct for the shift
						canTransform &= (shiftOpc == ISD.SHL) ? (~andCMask.Value).IsMask : andCMask.Value.IsMask;
					}
					// See if target prefers another shift/rotate opcode.
					int32 newShiftOpc = (int32)mTLI.PreferedOpcodeForCmpEqPiecesOfOperand(opVT, shiftOpc, shiftCAmt.Value.IsPowerOf2, shiftCAmt.Value, andCMask);
					// Transform is valid and we have a new preference.
					if (canTransform && (newShiftOpc != shiftOpc))
					{
						let newShiftOrRotate = mDAG.GetNode(newShiftOpc, loc, opVT, shiftOrRotate[0], shiftOrRotate[1]);
						SDValue newAndOrOp = default;
						if ((newShiftOpc == ISD.SHL) || (newShiftOpc == ISD.SRL))
						{
							let newMask = (newShiftOpc == ISD.SHL) ? APInt.HighBitsSet(numBits, (int)((uint64)numBits - shiftCAmt.Value.ZExtValue)) : APInt.LowBitsSet(numBits,
								(int)((uint64)numBits - shiftCAmt.Value.ZExtValue));
							newAndOrOp = mDAG.GetNode(ISD.AND, loc, opVT, shiftOrRotate[0], mDAG.GetConstant(newMask, loc, opVT));
						}
						else
							newAndOrOp = shiftOrRotate[0];
						return mDAG.GetSetCC(loc, type, newAndOrOp, newShiftOrRotate, cond);
					}
				}
			}
		}
		return default;
	}

	SDValue VisitSETCCCARRY(SDNode n)
	{
		let lhs = n[0];
		let rhs = n[1];
		let carry = n[2];
		let cond = n[3];
		// If Carry is false, fold to a regular SETCC.
		if (SDPattern.IsNullConstant(carry))
			return mDAG.GetNode(ISD.SETCC, n, n.mTypes, lhs, rhs, cond);
		return default;
	}
}
