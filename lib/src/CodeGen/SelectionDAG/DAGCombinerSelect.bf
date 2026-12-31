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
	bool IsLegalToCombineMinNumMaxNum(SelectionDAG dag, SDValue lhs, SDValue rhs, SDNodeFlags flags, TargetLowering tli)
	{
		let type = lhs.Type;
		if (!type.IsFloatingPoint)
			return false;
		return flags.Has(.NoSignedZeros) && tli.IsProfitableToCombineMinNumMaxNum(type) && (flags.Has(.NoNaNs) || (dag.IsKnownNeverNaN(rhs) &&
			dag.IsKnownNeverNaN(lhs)));
	}

	static SDValue CombineMinNumMaxNumImpl(SDLoc loc, EVT type, SDValue lhs, SDValue rhs, SDValue trueValue, SDValue falseValue, CondCode cc,
		TargetLowering tli, SelectionDAG dag)
	{
		let transformVT = tli.GetTypeToTransformTo(type);
		switch (cc)
		{
		case CondCode.SETOLT, CondCode.SETOLE, CondCode.SETLT, CondCode.SETLE, CondCode.SETULT, CondCode.SETULE:
			// Since it's known never nan to get here already, either fminnum or
			// fminnum_ieee are OK. Try the ieee version first, since it's fminnum is
			// expanded in terms of it.
			int32 ieeeOpcode = (lhs == trueValue) ? ISD.FMINNUM_IEEE : ISD.FMAXNUM_IEEE;
			if (tli.IsOperationLegalOrCustom(ieeeOpcode, type))
				return dag.GetNode(ieeeOpcode, loc, type, lhs, rhs);
			int32 opcode = (lhs == trueValue) ? ISD.FMINNUM : ISD.FMAXNUM;
			if (tli.IsOperationLegalOrCustom(opcode, transformVT))
				return dag.GetNode(opcode, loc, type, lhs, rhs);
			return default;
		case CondCode.SETOGT, CondCode.SETOGE, CondCode.SETGT, CondCode.SETGE, CondCode.SETUGT, CondCode.SETUGE:
			int32 ieeeOpcode = (lhs == trueValue) ? ISD.FMAXNUM_IEEE : ISD.FMINNUM_IEEE;
			if (tli.IsOperationLegalOrCustom(ieeeOpcode, type))
				return dag.GetNode(ieeeOpcode, loc, type, lhs, rhs);
			int32 opcode = (lhs == trueValue) ? ISD.FMAXNUM : ISD.FMINNUM;
			if (tli.IsOperationLegalOrCustom(opcode, transformVT))
				return dag.GetNode(opcode, loc, type, lhs, rhs);
			return default;
		default:
			return default;
		}
	}

	/// Convert (sr[al] (add n[su]w x, y)) -> (avgfloor[su] x, y)
	SDValue FoldShiftToAvg(SDNode n, SDLoc loc)
	{
		int32 opcode = n.mOpcode;
		if ((opcode != ISD.SRA) && (opcode != ISD.SRL))
			return default;
		let type = n.GetType(0);
		let isUnsigned = opcode == ISD.SRL;
		// Captured values.
		SDValue a = default;
		SDValue b = default;
		SDValue add = default;
		// Match floor average as it is common to both floor/ceil avgs.
		if (SDMatch(n, m_BinOp(opcode, m_AllOf(m_Value(ref add), m_Add(m_Value(ref a), m_Value(ref b))), m_One())))
		{
			// Decide whether signed or unsigned.
			int32 floorISD = isUnsigned ? ISD.AVGFLOORU : ISD.AVGFLOORS;
			if (!HasOperation(floorISD, type))
				return default;
			// Can't optimize adds that may wrap.
			if ((isUnsigned && !add.mNode.mFlags.Has(.NoUnsignedWrap)) || (!isUnsigned && !add.mNode.mFlags.Has(.NoSignedWrap)))
				return default;
			return mDAG.GetNode(floorISD, loc, n.GetType(0), SDValue[?](a, b));
		}
		return default;
	}

	SDValue FoldBitwiseOpWithNeg(SDNode n, SDLoc loc, EVT type)
	{
		int32 opc = n.mOpcode;
		SDValue x = default;
		SDValue y = default;
		SDValue z = default;
		if (SDMatch(n, m_BitwiseLogic(m_Value(ref x), m_Add(m_Not(m_Value(ref y)), m_Value(ref z)))))
			return mDAG.GetNode(opc, loc, type, x, mDAG.GetNot(loc, mDAG.GetNode(ISD.SUB, loc, type, y, z), type));
		if (SDMatch(n, m_BitwiseLogic(m_Value(ref x), m_Sub(m_OneUse(m_Not(m_Value(ref y))), m_Value(ref z)))))
			return mDAG.GetNode(opc, loc, type, x, mDAG.GetNot(loc, mDAG.GetNode(ISD.ADD, loc, type, y, z), type));
		return default;
	}

	/// Generate Min/Max node
	SDValue CombineMinNumMaxNum(SDLoc loc, EVT type, SDValue lhs, SDValue rhs, SDValue trueValue, SDValue falseValue, CondCode cc)
	{
		if (((lhs == trueValue) && (rhs == falseValue)) || ((lhs == falseValue) && (rhs == trueValue)))
			return CombineMinNumMaxNumImpl(loc, type, lhs, rhs, trueValue, falseValue, cc, mTLI, mDAG);
		// If we can't directly match this, try to see if we can pull an fneg out of
		// the select.
		let negTrue = mTLI.GetCheaperOrNeutralNegatedExpression(trueValue, mDAG, mLegalOperations, mForCodeSize);
		if (!negTrue.IsValid)
			return default;
		let negTrueHandle = scope HandleSDNode(negTrue);
		// Try to unfold an fneg from the select if we are comparing the negated
		// constant.
		// select (setcc x, K) (fneg x), -K -> fneg(minnum(x, K))
		// TODO: Handle fabs
		if (lhs == negTrue)
		{
			// If we can't directly match this, try to see if we can pull an fneg out of
			// the select.
			let negRHS = mTLI.GetCheaperOrNeutralNegatedExpression(rhs, mDAG, mLegalOperations, mForCodeSize);
			if (negRHS.IsValid)
			{
				let negRHSHandle = scope HandleSDNode(negRHS);
				if (negRHS == falseValue)
				{
					let combined = CombineMinNumMaxNumImpl(loc, type, lhs, rhs, negTrue, falseValue, cc, mTLI, mDAG);
					if (combined.IsValid)
						return mDAG.GetNode(ISD.FNEG, loc, type, combined);
				}
			}
		}
		return default;
	}

	/// If a (v)select has a condition value that is a sign-bit test, try to smear
	/// the condition operand sign-bit across the value width and use it as a mask.
	SDValue FoldSelectOfConstantsUsingSra(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		let cond = n[0];
		let c1 = n[1];
		let c2 = n[2];
		if (!IsConstantOrConstantVector(c1) || !IsConstantOrConstantVector(c2))
			return default;
		let type = n.GetType(0);
		if ((cond.Opcode != ISD.SETCC) || !cond.HasOneUse || (type != cond[0].Type))
			return default;
		// The inverted-condition + commuted-select variants of these patterns are
		// canonicalized to these forms in IR.
		let x = cond[0];
		let condC = cond[1];
		let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
		if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesOrAllOnesSplat(condC) && SDPattern.IsAllOnesOrAllOnesSplat(c2))
		{
			// i32 X > -1 ? C1 : -1 --> (X >>s 31) | C1
			let shAmtC = dag.GetConstant((uint64)(x.ScalarBits - 1), loc, type);
			let sra = dag.GetNode(ISD.SRA, loc, type, x, shAmtC);
			return dag.GetNode(ISD.OR, loc, type, sra, c1);
		}
		if ((cc == CondCode.SETLT) && SDPattern.IsNullOrNullSplat(condC) && SDPattern.IsNullOrNullSplat(c2))
		{
			// i8 X < 0 ? C1 : 0 --> (X >>s 7) & C1
			let shAmtC = dag.GetConstant((uint64)(x.ScalarBits - 1), loc, type);
			let sra = dag.GetNode(ISD.SRA, loc, type, x, shAmtC);
			return dag.GetNode(ISD.AND, loc, type, sra, c1);
		}
		return default;
	}

	bool ShouldConvertSelectOfConstantsToMath(SDValue cond, EVT type, TargetLowering tli)
	{
		if (!tli.ConvertSelectOfConstantsToMath(type))
			return false;
		if ((cond.Opcode != ISD.SETCC) || !cond.mNode.HasOneUse)
			return true;
		if (!tli.IsOperationLegalOrCustom(ISD.SELECT_CC, type))
			return true;
		let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
		if ((cc == CondCode.SETLT) && SDPattern.IsNullOrNullSplat(cond[1]))
			return true;
		if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesOrAllOnesSplat(cond[1]))
			return true;
		return false;
	}

	SDValue FoldSelectOfConstants(SDNode n)
	{
		var cond = n[0];
		var n1 = n[1];
		var n2 = n[2];
		let type = n.GetType(0);
		let condVT = cond.Type;
		SDLoc loc = n;
		if (!type.IsInteger)
			return default;
		let c1 = n1.mNode as ConstantSDNode;
		let c2 = n2.mNode as ConstantSDNode;
		if ((c1 == null) || (c2 == null))
			return default;
		if ((condVT != MVT.i1) || mLegalOperations)
		{
			// fold (select Cond, 0, 1) -> (xor Cond, 1)
			// We can't do this reliably if integer based booleans have different contents
			// to floating point based booleans. This is because we can't tell whether we
			// have an integer-based boolean or a floating-point-based boolean unless we
			// can find the SETCC that produced it and inspect its operands. This is
			// fairly easy if C is the SETCC node, but it can potentially be
			// undiscoverable (or not reasonably discoverable). For example, it could be
			// in another basic block or it could require searching a complicated
			// expression.
			if (condVT.IsInteger && (mTLI.GetBooleanContents(false, true) == BooleanContent.ZeroOrOne) &&
				(mTLI.GetBooleanContents(false, false) == BooleanContent.ZeroOrOne) && c1.IsZero && c2.IsOne)
			{
				let notCond = mDAG.GetNode(ISD.XOR, loc, condVT, cond, mDAG.GetConstant(1, loc, condVT));
				if (type.BitsEQ(condVT))
					return notCond;
				return mDAG.GetZExtOrTrunc(notCond, loc, type);
			}
			return default;
		}
		// Only do this before legalization to avoid conflicting with target-specific
		// transforms in the other direction (create a select from a zext/sext). There
		// is also a target-independent combine here in DAGCombiner in the other
		// direction for (select Cond, -1, 0) when the condition is not i1.
		// select Cond, 1, 0 --> zext (Cond)
		if (c1.IsOne && c2.IsZero)
			return mDAG.GetZExtOrTrunc(cond, loc, type);
		// select Cond, -1, 0 --> sext (Cond)
		if (c1.IsAllOnes && c2.IsZero)
			return mDAG.GetSExtOrTrunc(cond, loc, type);
		// select Cond, 0, 1 --> zext (!Cond)
		if (c1.IsZero && c2.IsOne)
		{
			var notCond = mDAG.GetNot(loc, cond, MVT.i1);
			notCond = mDAG.GetZExtOrTrunc(notCond, loc, type);
			return notCond;
		}
		// select Cond, 0, -1 --> sext (!Cond)
		if (c1.IsZero && c2.IsAllOnes)
		{
			var notCond = mDAG.GetNot(loc, cond, MVT.i1);
			notCond = mDAG.GetSExtOrTrunc(notCond, loc, type);
			return notCond;
		}
		// Use a target hook because some targets may prefer to transform in the
		// other direction.
		if (!ShouldConvertSelectOfConstantsToMath(cond, type, mTLI))
			return default;
		// For any constants that differ by 1, we can transform the select into
		// an extend and add.
		let c1Val = c1.APIntValue;
		let c2Val = c2.APIntValue;
		// select Cond, C1, C1-1 --> add (zext Cond), C1-1
		if ((c1Val - 1) == c2Val)
		{
			cond = mDAG.GetZExtOrTrunc(cond, loc, type);
			return mDAG.GetNode(ISD.ADD, loc, type, cond, n2);
		}
		// select Cond, C1, C1+1 --> add (sext Cond), C1+1
		if ((c1Val + 1) == c2Val)
		{
			cond = mDAG.GetSExtOrTrunc(cond, loc, type);
			return mDAG.GetNode(ISD.ADD, loc, type, cond, n2);
		}
		// select Cond, Pow2, 0 --> (zext Cond) << log2(Pow2)
		if (c1Val.IsPowerOf2 && c2Val.IsZero)
		{
			cond = mDAG.GetZExtOrTrunc(cond, loc, type);
			let shAmtC = mDAG.GetShiftAmountConstant((uint64)c1Val.ExactLogBase2, type, loc);
			return mDAG.GetNode(ISD.SHL, loc, type, cond, shAmtC);
		}
		// select Cond, -1, C --> or (sext Cond), C
		if (c1.IsAllOnes)
		{
			cond = mDAG.GetSExtOrTrunc(cond, loc, type);
			return mDAG.GetNode(ISD.OR, loc, type, cond, n2);
		}
		// select Cond, C, -1 --> or (sext (not Cond)), C
		if (c2.IsAllOnes)
		{
			var notCond = mDAG.GetNot(loc, cond, MVT.i1);
			notCond = mDAG.GetSExtOrTrunc(notCond, loc, type);
			return mDAG.GetNode(ISD.OR, loc, type, notCond, n1);
		}
		let v = FoldSelectOfConstantsUsingSra(n, loc, mDAG);
		if (v.IsValid)
			return v;
		return default;
	}

	SDValue FoldBoolSelectToLogic(SDNode n, SDLoc loc, SelectionDAG dag, bool isVP = false)
	{
		let cond = n[0];
		let t = n[1];
		let f = n[2];
		let type = n.GetType(0);
		let tli = dag.mTLI;
		let matcher = MatchContext(mDAG, n, isVP);
		if ((type != cond.Type) || (type.ScalarBits != 1))
			return default;
		// select Cond, Cond, F --> or Cond, freeze(F)
		// select Cond, 1, F    --> or Cond, freeze(F)
		if ((cond == t) || SDPattern.IsOneOrOneSplat(t, true))
			return matcher.GetNode(ISD.OR, loc, type, cond, dag.GetFreeze(f));
		// select Cond, T, Cond --> and Cond, freeze(T)
		// select Cond, T, 0    --> and Cond, freeze(T)
		if ((cond == f) || SDPattern.IsNullOrNullSplat(f, true))
			return matcher.GetNode(ISD.AND, loc, type, cond, dag.GetFreeze(t));
		// select Cond, T, 1 --> or (not Cond), freeze(T)
		if (SDPattern.IsOneOrOneSplat(f, true))
		{
			let notCond = matcher.GetNode(ISD.XOR, loc, type, cond, dag.GetAllOnesConstant(loc, type));
			return matcher.GetNode(ISD.OR, loc, type, notCond, dag.GetFreeze(t));
		}
		// select Cond, 0, F --> and (not Cond), freeze(F)
		if (SDPattern.IsNullOrNullSplat(t, true))
		{
			let notCond = matcher.GetNode(ISD.XOR, loc, type, cond, dag.GetAllOnesConstant(loc, type));
			return matcher.GetNode(ISD.AND, loc, type, notCond, dag.GetFreeze(f));
		}
		return default;
	}

	SDValue FoldVSelectToSignBitSplatMask(SDNode n, SelectionDAG dag)
	{
		let n0 = n[0];
		var n1 = n[1];
		var n2 = n[2];
		let type = n.GetType(0);
		int eltSizeInBits = type.ScalarBits;
		SDValue cond0 = default;
		SDValue cond1 = default;
		CondCode cc = default;
		if (!SDMatch(n0, m_OneUse(m_SetCC(m_Value(ref cond0), m_Value(ref cond1), m_CondCode(ref cc)))) || (type != cond0.Type))
			return default;
		// Match a signbit check of Cond0 as "Cond0 s<0". Swap select operands if the
		// compare is inverted from that pattern ("Cond0 s> -1").
		if ((cc == CondCode.SETLT) && SDPattern.IsNullOrNullSplat(cond1))
		{
		}
		else if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesOrAllOnesSplat(cond1))
			Swap!(n1, n2);
		else
			return default;
		// (Cond0 s< 0) ? N1 : 0 --> (Cond0 s>> BW-1) & freeze(N1)
		if (SDPattern.IsNullOrNullSplat(n2))
		{
			SDLoc loc = n;
			let shiftAmt = dag.GetShiftAmountConstant((uint64)(eltSizeInBits - 1), type, loc);
			let sra = dag.GetNode(ISD.SRA, loc, type, cond0, shiftAmt);
			return dag.GetNode(ISD.AND, loc, type, sra, dag.GetFreeze(n1));
		}
		// (Cond0 s< 0) ? -1 : N2 --> (Cond0 s>> BW-1) | freeze(N2)
		if (SDPattern.IsAllOnesOrAllOnesSplat(n1))
		{
			SDLoc loc = n;
			let shiftAmt = dag.GetShiftAmountConstant((uint64)(eltSizeInBits - 1), type, loc);
			let sra = dag.GetNode(ISD.SRA, loc, type, cond0, shiftAmt);
			return dag.GetNode(ISD.OR, loc, type, sra, dag.GetFreeze(n2));
		}
		// If we have to invert the sign bit mask, only do that transform if the
		// target has a bitwise 'and not' instruction (the invert is free).
		// (Cond0 s< -0) ? 0 : N2 --> ~(Cond0 s>> BW-1) & freeze(N2)
		let tli = dag.mTLI;
		if (SDPattern.IsNullOrNullSplat(n1) && tli.HasAndNot(n1))
		{
			SDLoc loc = n;
			let shiftAmt = dag.GetShiftAmountConstant((uint64)(eltSizeInBits - 1), type, loc);
			let sra = dag.GetNode(ISD.SRA, loc, type, cond0, shiftAmt);
			let not = dag.GetNot(loc, sra, type);
			return dag.GetNode(ISD.AND, loc, type, not, dag.GetFreeze(n2));
		}
		// TODO: There's another pattern in this family, but it may require
		//       implementing hasOrNot() to check for profitability:
		//       (Cond0 s> -1) ? -1 : N2 --> ~(Cond0 s>> BW-1) | freeze(N2)
		return default;
	}

	/// Match SELECTs with absolute difference patterns.
	/// (select (setcc a, b, set?gt), (sub a, b), (sub b, a)) --> (abd? a, b)
	/// (select (setcc a, b, set?ge), (sub a, b), (sub b, a)) --> (abd? a, b)
	/// (select (setcc a, b, set?lt), (sub b, a), (sub a, b)) --> (abd? a, b)
	/// (select (setcc a, b, set?le), (sub b, a), (sub a, b)) --> (abd? a, b)
	SDValue FoldSelectToABD(SDValue lhs, SDValue rhs, SDValue trueValue, SDValue falseValue, CondCode cc, SDLoc loc)
	{
		let isSigned = cc.IsSignedInt;
		int32 abdOpc = isSigned ? ISD.ABDS : ISD.ABDU;
		let type = lhs.Type;
		if (mLegalOperations && !HasOperation(abdOpc, type))
			return default;
		switch (cc)
		{
		case CondCode.SETGT, CondCode.SETGE, CondCode.SETUGT, CondCode.SETUGE:
			if (SDMatch(trueValue, m_AnyOf(m_Sub(m_Specific(lhs), m_Specific(rhs)), m_Add(m_Specific(lhs), m_SpecificNeg(rhs)))) &&
				SDMatch(falseValue, m_AnyOf(m_Sub(m_Specific(rhs), m_Specific(lhs)), m_Add(m_Specific(rhs), m_SpecificNeg(lhs)))))
				return mDAG.GetNode(abdOpc, loc, type, lhs, rhs);
			if (SDMatch(trueValue, m_AnyOf(m_Sub(m_Specific(rhs), m_Specific(lhs)), m_Add(m_Specific(rhs), m_SpecificNeg(lhs)))) &&
				SDMatch(falseValue, m_AnyOf(m_Sub(m_Specific(lhs), m_Specific(rhs)), m_Add(m_Specific(lhs), m_SpecificNeg(rhs)))) && HasOperation(abdOpc, type))
				return mDAG.GetNegative(mDAG.GetNode(abdOpc, loc, type, lhs, rhs), loc, type);
		case CondCode.SETLT, CondCode.SETLE, CondCode.SETULT, CondCode.SETULE:
			if (SDMatch(trueValue, m_AnyOf(m_Sub(m_Specific(rhs), m_Specific(lhs)), m_Add(m_Specific(rhs), m_SpecificNeg(lhs)))) &&
				SDMatch(falseValue, m_AnyOf(m_Sub(m_Specific(lhs), m_Specific(rhs)), m_Add(m_Specific(lhs), m_SpecificNeg(rhs)))))
				return mDAG.GetNode(abdOpc, loc, type, lhs, rhs);
			if (SDMatch(trueValue, m_AnyOf(m_Sub(m_Specific(lhs), m_Specific(rhs)), m_Add(m_Specific(lhs), m_SpecificNeg(rhs)))) &&
				SDMatch(falseValue, m_AnyOf(m_Sub(m_Specific(rhs), m_Specific(lhs)), m_Add(m_Specific(rhs), m_SpecificNeg(lhs)))) && HasOperation(abdOpc, type))
				return mDAG.GetNegative(mDAG.GetNode(abdOpc, loc, type, lhs, rhs), loc, type);
		default:
			break;
		}
		return default;
	}

	/// ([v]select (ugt x, C), (add x, ~C), x) -> (umin (add x, ~C), x)
	/// ([v]select (ult x, C), x, (add x, -C)) -> (umin x, (add x, -C))
	SDValue FoldSelectToUMin(SDValue lhs, SDValue rhs, SDValue trueValue, SDValue falseValue, CondCode cc, SDLoc loc)
	{
		APInt c = default;
		let type = trueValue.Type;
		if (SDMatch(rhs, m_ConstInt(ref c)) && HasUMin(type))
		{
			if ((cc == CondCode.SETUGT) && (lhs == falseValue) && SDMatch(trueValue, m_Add(m_Specific(falseValue), m_SpecificInt(~c))))
			{
				let addC = mDAG.GetConstant(~c, loc, type);
				let add = mDAG.GetNode(ISD.ADD, loc, type, falseValue, addC);
				return mDAG.GetNode(ISD.UMIN, loc, type, add, falseValue);
			}
			if ((cc == CondCode.SETULT) && (lhs == trueValue) && SDMatch(falseValue, m_Add(m_Specific(trueValue), m_SpecificInt(-c))))
			{
				let addC = mDAG.GetConstant(-c, loc, type);
				let add = mDAG.GetNode(ISD.ADD, loc, type, trueValue, addC);
				return mDAG.GetNode(ISD.UMIN, loc, type, trueValue, add);
			}
		}
		return default;
	}

	SDValue VisitSELECT(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let type = n.GetType(0);
		let vt0 = n0.Type;
		SDLoc loc = n;
		let flags = n.mFlags;
		let v = mDAG.SimplifySelect(n0, n1, n2);
		if (v.IsValid)
			return v;
		let v = FoldBoolSelectToLogic(n, loc, mDAG);
		if (v.IsValid)
			return v;
		// select (not Cond), N1, N2 -> select Cond, N2, N1
		let f = ExtractBooleanFlip(n0, mDAG, mTLI, false);
		if (f.IsValid)
			return mDAG.GetSelect(loc, type, f, n2, n1, flags);
		let v = FoldSelectOfConstants(n);
		if (v.IsValid)
			return v;
		// If we can fold this based on the true/false value, do so.
		if (SimplifySelectOps(n, n1, n2))
			return SDValue(n, 0);
		// Don't revisit N.
		if (vt0 == MVT.i1)
		{
			// The code in this block deals with the following 2 equivalences:
			//    select(C0|C1, x, y) <=> select(C0, x, select(C1, x, y))
			//    select(C0&C1, x, y) <=> select(C0, select(C1, x, y), y)
			// The target can specify its preferred form with the
			// shouldNormalizeToSelectSequence() callback. However we always transform
			// to the right anyway if we find the inner select exists in the DAG anyway
			// and we always transform to the left side if we know that we can further
			// optimize the combination of the conditions.
			let normalizeToSequence = mTLI.ShouldNormalizeToSelectSequence(mDAG.mContext, type);
			// select (and Cond0, Cond1), X, Y
			//   -> select Cond0, (select Cond1, X, Y), Y
			if ((n0.mNode.mOpcode == ISD.AND) && n0.mNode.HasOneUse)
			{
				let cond0 = n0.mNode[0];
				let cond1 = n0.mNode[1];
				let innerSelect = mDAG.GetNode(ISD.SELECT, loc, n1.Type, cond1, n1, n2, flags);
				if (normalizeToSequence || !innerSelect.UseEmpty)
					return mDAG.GetNode(ISD.SELECT, loc, n1.Type, cond0, innerSelect, n2, flags);
				// Cleanup on failure.
				if (innerSelect.UseEmpty)
					RecursivelyDeleteUnusedNodes(innerSelect.mNode);
			}
			// select (or Cond0, Cond1), X, Y -> select Cond0, X, (select Cond1, X, Y)
			if ((n0.mNode.mOpcode == ISD.OR) && n0.mNode.HasOneUse)
			{
				let cond0 = n0.mNode[0];
				let cond1 = n0.mNode[1];
				let innerSelect = mDAG.GetNode(ISD.SELECT, loc, n1.Type, cond1, n1, n2, flags);
				if (normalizeToSequence || !innerSelect.UseEmpty)
					return mDAG.GetNode(ISD.SELECT, loc, n1.Type, cond0, n1, innerSelect, flags);
				// Cleanup on failure.
				if (innerSelect.UseEmpty)
					RecursivelyDeleteUnusedNodes(innerSelect.mNode);
			}
			// select Cond0, (select Cond1, X, Y), Y -> select (and Cond0, Cond1), X, Y
			if ((n1.mNode.mOpcode == ISD.SELECT) && n1.mNode.HasOneUse)
			{
				let n10 = n1.mNode[0];
				let n11 = n1.mNode[1];
				let n12 = n1.mNode[2];
				if ((n12 == n2) && (n0.Type == n10.Type))
				{
					// Create the actual and node if we can generate good code for it.
					if (!normalizeToSequence)
					{
						let and = mDAG.GetNode(ISD.AND, loc, n0.Type, n0, n10);
						return mDAG.GetNode(ISD.SELECT, loc, n1.Type, and, n11, n2, flags);
					}
					// Otherwise see if we can optimize the "and" to a better pattern.
					let combined = VisitANDLike(n0, n10, n);
					if (combined.IsValid)
						return mDAG.GetNode(ISD.SELECT, loc, n1.Type, combined, n11, n2, flags);
				}
			}
			// select Cond0, X, (select Cond1, X, Y) -> select (or Cond0, Cond1), X, Y
			if ((n2.mNode.mOpcode == ISD.SELECT) && n2.mNode.HasOneUse)
			{
				let n20 = n2.mNode[0];
				let n21 = n2.mNode[1];
				let n22 = n2.mNode[2];
				if ((n21 == n1) && (n0.Type == n20.Type))
				{
					// Create the actual or node if we can generate good code for it.
					if (!normalizeToSequence)
					{
						let or = mDAG.GetNode(ISD.OR, loc, n0.Type, n0, n20);
						return mDAG.GetNode(ISD.SELECT, loc, n1.Type, or, n1, n22, flags);
					}
					// Otherwise see if we can optimize to a better pattern.
					let combined = VisitORLike(n0, n20, loc);
					if (combined.IsValid)
						return mDAG.GetNode(ISD.SELECT, loc, n1.Type, combined, n1, n22, flags);
				}
			}
			// select usubo(x, y).overflow, (sub y, x), (usubo x, y) -> abdu(x, y)
			if ((n0.Opcode == ISD.USUBO) && (n0.mResNo == 1) && (n2.mNode == n0.mNode) && (n2.mResNo == 0) && (n1.Opcode == ISD.SUB) && (n2[0] == n1[1]) &&
				(n2[1] == n1[0]) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.ABDU, type)))
				return mDAG.GetNode(ISD.ABDU, loc, type, n0[0], n0[1]);
			// select usubo(x, y).overflow, (usubo x, y), (sub y, x) -> neg (abdu x, y)
			if ((n0.Opcode == ISD.USUBO) && (n0.mResNo == 1) && (n1.mNode == n0.mNode) && (n1.mResNo == 0) && (n2.Opcode == ISD.SUB) && (n2[0] == n1[1]) &&
				(n2[1] == n1[0]) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.ABDU, type)))
				return mDAG.GetNegative(mDAG.GetNode(ISD.ABDU, loc, type, n0[0], n0[1]), loc, type);
		}
		// Fold selects based on a setcc into other things, such as min/max/abs.
		if (n0.Opcode == ISD.SETCC)
		{
			let cond0 = n0[0];
			var cond1 = n0[1];
			let cc = ((CondCodeSDNode)n0[2].mNode).mCondition;
			// select (fcmp lt x, y), x, y -> fminnum x, y
			// select (fcmp gt x, y), x, y -> fmaxnum x, y
			// This is OK if we don't care what happens if either operand is a NaN.
			if (n0.HasOneUse && IsLegalToCombineMinNumMaxNum(mDAG, n1, n2, flags, mTLI))
			{
				let fMinMax = CombineMinNumMaxNum(loc, type, cond0, cond1, n1, n2, cc);
				if (fMinMax.IsValid)
					return fMinMax;
			}
			// Use 'unsigned add with overflow' to optimize an unsigned saturating add.
			// This is conservatively limited to pre-legal-operations to give targets
			// a chance to reverse the transform if they want to do that. Also, it is
			// unlikely that the pattern would be formed late, so it's probably not
			// worth going through the other checks.
			if (!mLegalOperations && mTLI.IsOperationLegalOrCustom(ISD.UADDO, type) && (cc == CondCode.SETUGT) && n0.HasOneUse &&
				SDPattern.IsAllOnesConstant(n1) && (n2.Opcode == ISD.ADD) && (cond0 == n2[0]))
			{
				let c = n2[1].mNode as ConstantSDNode;
				let notC = cond1.mNode as ConstantSDNode;
				if ((c != null) && (notC != null) && (c.APIntValue == ~notC.APIntValue))
				{
					// select (setcc Cond0, ~C, ugt), -1, (add Cond0, C) -->
					// uaddo Cond0, C; select uaddo.1, -1, uaddo.0
					// The IR equivalent of this transform would have this form:
					//   %a = add %x, C
					//   %c = icmp ugt %x, ~C
					//   %r = select %c, -1, %a
					//   =>
					//   %u = call {iN,i1} llvm.uadd.with.overflow(%x, C)
					//   %u0 = extractvalue %u, 0
					//   %u1 = extractvalue %u, 1
					//   %r = select %u1, -1, %u0
					let vts = mDAG.GetVTList(type, vt0);
					let uao = mDAG.GetNode(ISD.UADDO, loc, vts, cond0, n2[1]);
					return mDAG.GetSelect(loc, type, uao.GetValue(1), n1, uao.GetValue(0));
				}
			}
			if (mTLI.IsOperationLegal(ISD.SELECT_CC, type) || (!mLegalOperations && mTLI.IsOperationLegalOrCustom(ISD.SELECT_CC, type)))
			{
				// Any flags available in a select/setcc fold will be on the setcc as they
				// migrated from fcmp
				return mDAG.GetNode(ISD.SELECT_CC, loc, type, cond0, cond1, n1, n2, n0[2], n0.mNode.mFlags);
			}
			let abd = FoldSelectToABD(cond0, cond1, n1, n2, cc, loc);
			if (abd.IsValid)
				return abd;
			let newSel = SimplifySelect(loc, n0, n1, n2);
			if (newSel.IsValid)
				return newSel;
			// (select (ugt x, C), (add x, ~C), x) -> (umin (add x, ~C), x)
			// (select (ult x, C), x, (add x, -C)) -> (umin x, (add x, -C))
			let uMin = FoldSelectToUMin(cond0, cond1, n1, n2, cc, loc);
			if (uMin.IsValid)
				return uMin;
		}
		if (!type.IsVector)
		{
			let binOp = FoldSelectOfBinops(n);
			if (binOp.IsValid)
				return binOp;
		}
		let r = CombineSelectAsExtAnd(n0, n1, n2, loc, mDAG);
		if (r.IsValid)
			return r;
		return default;
	}

	/// This function assumes all the vselect's arguments are CONCAT_VECTOR
	/// nodes and that the condition is a BV of ConstantSDNodes (or undefs).
	SDValue ConvertSelectToConcatVector(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		let cond = n[0];
		let lhs = n[1];
		let rhs = n[2];
		let type = n.GetType(0);
		let numElems = type.Count;
		// CONCAT_VECTOR can take an arbitrary number of arguments. We only care about
		// binary ones here.
		if ((lhs.mNode.NumOperands != 2) || (rhs.mNode.NumOperands != 2))
			return default;
		// We're sure we have an even number of elements due to the
		// concat_vectors we have as arguments to vselect.
		// Skip BV elements until we find one that's not an UNDEF
		// After we find an UNDEF element, keep looping until we get to half the
		// length of the BV and see if all the non-undef nodes are the same.
		ConstantSDNode bottomHalf = null;
		for (int i = 0; i < (numElems / 2); i++)
		{
			if (cond.mNode[i].mNode.IsUndef)
				continue;
			if (bottomHalf == null)
				bottomHalf = (ConstantSDNode)cond[i].mNode;
			else if (cond.mNode[i].mNode != bottomHalf)
				return default;
		}
		// Do the same for the second half of the BuildVector
		ConstantSDNode topHalf = null;
		for (int i = numElems / 2; i < numElems; i++)
		{
			if (cond.mNode[i].mNode.IsUndef)
				continue;
			if (topHalf == null)
				topHalf = (ConstantSDNode)cond[i].mNode;
			else if (cond.mNode[i].mNode != topHalf)
				return default;
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, bottomHalf.IsZero ? rhs.mNode[0] : lhs.mNode[0], topHalf.IsZero ? rhs.mNode[1] : lhs.mNode[1]);
	}
}
