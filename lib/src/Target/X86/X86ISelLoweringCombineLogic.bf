// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of bit operations)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue CombineScalarAndWithMaskSetcc(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		// Make sure this is an AND with constant. We will check the value of the
		// constant later.
		let c1 = n[1].mNode as ConstantSDNode;
		if (c1 == null)
			return default;
		// This is implied by the ConstantSDNode.
		var src = n[0];
		if (!src.HasOneUse)
			return default;
		// (Optionally) peek through any_extend().
		if (src.Opcode == ISD.ANY_EXTEND)
		{
			if (!src[0].HasOneUse)
				return default;
			src = src[0];
		}
		if ((src.Opcode != ISD.BITCAST) || !src[0].HasOneUse)
			return default;
		src = src[0];
		let srcVT = src.Type;
		let tli = dag.mTLI;
		if (!srcVT.IsVector || (srcVT.Scalar != MVT.i1) || !tli.IsTypeLegal(srcVT))
			return default;
		if (src.Opcode != ISD.CONCAT_VECTORS)
			return default;
		// We only care about the first subvector of the concat, we expect the
		// other subvectors to be ignored due to the AND if we make the change.
		let subVec = src[0];
		let subVecVT = subVec.Type;
		// The RHS of the AND should be a mask with as many bits as SubVec.
		if (!tli.IsTypeLegal(subVecVT) || !c1.APIntValue.IsMaskOf(subVecVT.Count))
			return default;
		// First subvector should be a setcc with a legal result type or a
		// AND containing at least one setcc with a legal result type.
		bool IsLegalSetCC(SDValue v)
		{
			if (v.Opcode != ISD.SETCC)
				return false;
			let setccVT = v[0].Type;
			if (!tli.IsTypeLegal(setccVT) || !(subtarget.HasVLX || setccVT.Is512BitVector))
				return false;
			if (!(subtarget.HasBWI || (setccVT.ScalarBits >= 32)))
				return false;
			return true;
		}
		if (!(IsLegalSetCC(subVec) || ((subVec.Opcode == ISD.AND) && (IsLegalSetCC(subVec[0]) || IsLegalSetCC(subVec[1])))))
			return default;
		// We passed all the checks. Rebuild the concat_vectors with zeroes
		// and cast it back to VT.
		SDLoc loc = n;
		let ops = scope List<SDValue>()..Resize(src.NumOperands, dag.GetConstant(0, loc, subVecVT));
		ops[0] = subVec;
		let concat = dag.GetNode(ISD.CONCAT_VECTORS, loc, srcVT, ops);
		let intVT = EVT.Integer(srcVT.Bits);
		return dag.GetZExtOrTrunc(dag.GetBitcast(intVT, concat), loc, type);
	}

	static SDValue GetBMIMatchingOp(int32 opc, SelectionDAG dag, SDValue opMustEq, SDValue op, int depth)
	{
		var depth;
		// We don't want to go crazy with the recursion here. This isn't a super
		// important optimization.
		const int kMaxDepth = 2;
		// Only do this re-ordering if op has one use.
		if (!op.HasOneUse)
			return default;
		SDLoc loc = op;
		// If we hit another assosiative op, recurse further.
		if (op.Opcode == opc)
		{
			// Done recursing.
			if (depth++ >= kMaxDepth)
				return default;
			for (int opIdx = 0; opIdx < 2; ++opIdx)
			{
				let r = GetBMIMatchingOp(opc, dag, opMustEq, op[opIdx], depth);
				if (r.IsValid)
					return dag.GetNode(op.Opcode, loc, op.Type, r, op[1 - opIdx]);
			}
		}
		else if (op.Opcode == ISD.SUB)
		{
			if (opc == ISD.AND)
			{
				// BLSI: (and x, (sub 0, x))
				if (SDPattern.IsNullConstant(op[0]) && (op[1] == opMustEq))
					return dag.GetNode(opc, loc, op.Type, opMustEq, op);
			}
			// Opc must be ISD::AND or ISD::XOR
			// BLSR: (and x, (sub x, 1))
			// BLSMSK: (xor x, (sub x, 1))
			if (SDPattern.IsOneConstant(op[1]) && (op[0] == opMustEq))
				return dag.GetNode(opc, loc, op.Type, opMustEq, op);
		}
		else if (op.Opcode == ISD.ADD)
		{
			// Opc must be ISD::AND or ISD::XOR
			// BLSR: (and x, (add x, -1))
			// BLSMSK: (xor x, (add x, -1))
			if (SDPattern.IsAllOnesConstant(op[1]) && (op[0] == opMustEq))
				return dag.GetNode(opc, loc, op.Type, opMustEq, op);
		}
		return default;
	}

	static SDValue CombineBMILogicOp(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		// Make sure this node is a candidate for BMI instructions.
		if (!subtarget.HasBMI || !type.IsScalarInteger || ((type != MVT.i32) && (type != MVT.i64)))
			return default;
		// Try and match LHS and RHS.
		for (int opIdx = 0; opIdx < 2; ++opIdx)
		{
			let opMatch = GetBMIMatchingOp(n.mOpcode, dag, n[opIdx], n[1 - opIdx], 0);
			if (opMatch.IsValid)
				return opMatch;
		}
		return default;
	}

	/// Fold AND(Y, XOR(X, NEG(X))) -> ANDN(Y, BLSMSK(X)) if BMI is available.
	static SDValue CombineAndXorSubWithBMI(SDNode and, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = and.GetType(0);
		// Make sure this node is a candidate for BMI instructions.
		if (!subtarget.HasBMI || ((type != MVT.i32) && (type != MVT.i64)))
			return default;
		SDValue x = default;
		SDValue y = default;
		if (!SDMatch(and, m_And(m_OneUse(m_Xor(m_Value(ref x), m_OneUse(m_Neg(m_Deferred(ref x))))), m_Value(ref y))))
			return default;
		let blsmsk = dag.GetNode(ISD.XOR, loc, type, x, dag.GetNode(ISD.SUB, loc, type, x, dag.GetConstant(1, loc, type)));
		let andN = dag.GetNode(ISD.AND, loc, type, y, dag.GetNot(loc, blsmsk, type));
		return andN;
	}

	static SDValue CombineX86SubCmpForFlags(SDNode n, SDValue flag, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget st)
	{
		// cmp(setcc(cc, X), 0)
		// brcond ne
		//  ->
		//    X
		//    brcond cc
		// sub(setcc(cc, X), 1)
		// brcond ne
		//  ->
		//    X
		//    brcond ~cc
		// if only flag has users
		let setCC = n[0];
		if ((setCC.Opcode != X86ISD.SETCC) || !flag.HasOneUse)
			return default;
		// Check the only user of flag is `brcond ne`.
		let brCond = flag.mNode.FirstUser;
		if (brCond.mOpcode != X86ISD.BRCOND)
			return default;
		int condNo = 2;
		if (((int)brCond.GetConstantOperand(condNo)) != X86.COND_NE)
			return default;
		var x = setCC[1];
		// sub has two results while X only have one. DAG combine assumes the value
		// type matches.
		if (n.mOpcode == X86ISD.SUB)
			x = dag.GetMergeValues(SDValue[?](n[0], x), n);
		let ccn = setCC[0];
		let cc = (int)ccn.mNode.AsAPIntValue.SExtValue;
		let oppositeCC = X86InstrInfo.GetOppositeCondition(cc);
		// Update CC for the consumer of the flag.
		// The old CC is `ne`. Hence, when comparing the result with 0, we are
		// checking if the second condition evaluates to true. When comparing the
		// result with 1, we are checking uf the second condition evaluates to false.
		let ops = scope List<SDValue>(brCond.Operands);
		if (SDPattern.IsNullConstant(n[1]))
			ops[condNo] = ccn;
		else if (SDPattern.IsOneConstant(n[1]))
			ops[condNo] = dag.GetTargetConstant((uint64)oppositeCC, brCond, MVT.i8);
		else
			Runtime.FatalError("expect constant 0 or 1");
		let newBrCond = dag.GetNode(X86ISD.BRCOND, brCond, brCond.GetType(0), ops);
		// Avoid self-assign error b/c CC1 can be `e/ne`.
		if (brCond != newBrCond.mNode)
			dci.CombineTo(brCond, newBrCond);
		return x;
	}

	static SDValue CombineAndOrForCcmpCtest(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget st)
	{
		// and/or(setcc(cc0, flag0), setcc(cc1, sub (X, Y)))
		//  ->
		//    setcc(cc1, ccmp(X, Y, ~cflags/cflags, cc0/~cc0, flag0))
		// and/or(setcc(cc0, flag0), setcc(cc1, cmp (X, 0)))
		//  ->
		//    setcc(cc1, ctest(X, X, ~cflags/cflags, cc0/~cc0, flag0))
		// where cflags is determined by cc1.
		if (!st.HasCCMP)
			return default;
		var setCC0 = n[0];
		var setCC1 = n[1];
		if ((setCC0.Opcode != X86ISD.SETCC) || (setCC1.Opcode != X86ISD.SETCC))
			return default;
		int32 GetCombineToOpc(SDValue v)
		{
			let op = v[1];
			int32 opc = op.Opcode;
			if (opc == X86ISD.SUB)
				return X86ISD.CCMP;
			if ((opc == X86ISD.CMP) && SDPattern.IsNullConstant(op[1]))
				return X86ISD.CTEST;
			return 0;
		}
		int32 newOpc = 0;
		// AND/OR is commutable. Canonicalize the operands to make SETCC with SUB/CMP
		// appear on the right.
		newOpc = GetCombineToOpc(setCC1);
		if (newOpc == 0)
		{
			Swap!(ref setCC0, ref setCC1);
			newOpc = GetCombineToOpc(setCC1);
		if (newOpc == 0)
				return default;
		}
		let cc0 = (int)setCC0.GetConstantOperand(0);
		// CCMP/CTEST is not conditional when the source condition is COND_P/COND_NP.
		if ((cc0 == X86.COND_P) || (cc0 == X86.COND_NP))
			return default;
		let isOR = n.mOpcode == ISD.OR;
		// CMP/TEST is executed and updates the EFLAGS normally only when SrcCC
		// evaluates to true. So we need to inverse CC0 as SrcCC when the logic
		// operator is OR. Similar for CC1.
		let srcCC = isOR ? dag.GetTargetConstant((uint64)X86InstrInfo.GetOppositeCondition(cc0), setCC0[0], MVT.i8) : setCC0[0];
		let cc1n = setCC1[0];
		let cc1 = (int)cc1n.mNode.AsAPIntValue.SExtValue;
		let oppositeCC1 = X86InstrInfo.GetOppositeCondition(cc1);
		int cFlagsCC = isOR ? cc1 : oppositeCC1;
		SDLoc loc = n;
		let cFlags = dag.GetTargetConstant((uint64)X86InstrInfo.GetCCMPCondFlagsFromCondCode(cFlagsCC), loc, MVT.i8);
		let sub = setCC1[1];
		// Replace any uses of the old flag produced by SUB/CMP with the new one
		// produced by CCMP/CTEST.
		let ccmp = (newOpc == X86ISD.CCMP) ? dag.GetNode(X86ISD.CCMP, loc, MVT.i32, SDValue[?](sub[0], sub[1], cFlags, srcCC, setCC0[1])) :
			dag.GetNode(X86ISD.CTEST, loc, MVT.i32, SDValue[?](sub[0], sub[0], cFlags, srcCC, setCC0[1]));
		return dag.GetNode(X86ISD.SETCC, loc, MVT.i8, SDValue[?](cc1n, ccmp));
	}

	static SDValue CombineAnd(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		let tli = dag.mTLI;
		// If this is SSE1 only convert to FAND to avoid scalarization.
		if (subtarget.HasSSE1 && !subtarget.HasSSE2 && (type == MVT.v4i32))
			return dag.GetBitcast(MVT.v4i32, dag.GetNode(X86ISD.FAND, loc, MVT.v4f32, dag.GetBitcast(MVT.v4f32, n0), dag.GetBitcast(MVT.v4f32, n1)));
		// Use a 32-bit and+zext if upper bits known zero.
		if ((type == MVT.i64) && subtarget.Is64Bit && !(n1.mNode is ConstantSDNode))
		{
			let hiMask = APInt.HighBitsSet(64, 32);
			if (dag.MaskedValueIsZero(n1, hiMask) || dag.MaskedValueIsZero(n0, hiMask))
			{
				let lhs = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, n0);
				let rhs = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, n1);
				return dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, dag.GetNode(ISD.AND, loc, MVT.i32, lhs, rhs));
			}
		}
		// Match all-of bool scalar reductions into a bitcast/movmsk + cmp.
		// TODO: Support multiple SrcOps.
		if (type == MVT.i1)
		{
			let srcOps = scope List<SDValue>();
			let srcPartials = scope List<APInt>();
			if (MatchScalarReduction(SDValue(n, 0), ISD.AND, srcOps, srcPartials) && (srcOps.Count == 1))
			{
				let numElts = srcOps[0].Type.Count;
				let maskVT = EVT.Integer(numElts);
				var mask = CombineBitcastvxi1(dag, maskVT, srcOps[0], loc, subtarget);
				if (!mask.IsValid && tli.IsTypeLegal(srcOps[0].Type))
					mask = dag.GetBitcast(maskVT, srcOps[0]);
				if (mask.IsValid)
				{
					let partialBits = dag.GetConstant(srcPartials[0], loc, maskVT);
					mask = dag.GetNode(ISD.AND, loc, maskVT, mask, partialBits);
					return dag.GetSetCC(loc, MVT.i1, mask, partialBits, CondCode.SETEQ);
				}
			}
		}
		// InstCombine converts:
		//    `(-x << C0) & C1`
		// to
		//    `(x * (Pow2_Ceil(C1) - (1 << C0))) & C1`
		// This saves an IR instruction but on x86 the neg/shift version is preferable
		// so undo the transform.
		if ((n0.Opcode == ISD.MUL) && n0.HasOneUse)
		{
			// TODO: We don't actually need a splat for this, we just need the checks to
			// hold for each element.
			let n1c = SDPattern.IsConstOrConstSplat(n1, true, false);
			let n01c = SDPattern.IsConstOrConstSplat(n0[1], true, false);
			if ((n1c != null) && (n01c != null))
			{
				let mulC = n01c.APIntValue;
				let andC = n1c.APIntValue;
				let mulCLowBit = mulC & -mulC;
				if (mulC.UGe(andC) && !mulC.IsPowerOf2 && (mulCLowBit + mulC).IsPowerOf2)
				{
					let neg = dag.GetNegative(n0[0], loc, type);
					let mulCLowBitLog = mulCLowBit.ExactLogBase2;
					let shift = dag.GetNode(ISD.SHL, loc, type, neg, dag.GetConstant((uint64)mulCLowBitLog, loc, type));
					return dag.GetNode(ISD.AND, loc, type, shift, n1);
				}
			}
		}
		let setCC = CombineAndOrForCcmpCtest(n, dag, dci, subtarget);
		if (setCC.IsValid)
			return setCC;
		let v = CombineScalarAndWithMaskSetcc(n, dag, subtarget);
		if (v.IsValid)
			return v;
		let r = CombineBitOpWithMOVMSK(n.mOpcode, loc, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithShift(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithPACK(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let fpLogic = ConvertIntLogicToFPLogic(n.mOpcode, loc, type, n0, n1, dag, dci, subtarget);
		if (fpLogic.IsValid)
			return fpLogic;
		let r = CombineAndShuffleNot(n, dag, subtarget);
		if (r.IsValid)
			return r;
		if (dci.IsBeforeLegalizeOps)
			return default;
		let r = CombineCompareEqual(n, dag, dci, subtarget);
		if (r.IsValid)
			return r;
		let r = CombineAndNotIntoANDNP(n, loc, dag);
		if (r.IsValid)
			return r;
		let shiftRight = CombineAndMaskToShift(n, loc, dag, subtarget);
		if (shiftRight.IsValid)
			return shiftRight;
		let r = CombineAndLoadToBZHI(n, dag, subtarget);
		if (r.IsValid)
			return r;
		let r = CombineAndNotOrIntoAndNotAnd(n, loc, dag);
		if (r.IsValid)
			return r;
		// fold (and (mul x, c1), c2) -> (mul x, (and c1, c2))
		// iff c2 is all/no bits mask - i.e. a select-with-zero mask.
		// TODO: Handle PMULDQ/PMULUDQ/VPMADDWD/VPMADDUBSW?
		if (type.IsVector && (GetTargetConstantFromNode(n1) != null))
		{
			int32 opc0 = n0.Opcode;
			if (((opc0 == ISD.MUL) || (opc0 == ISD.MULHU) || (opc0 == ISD.MULHS)) && (GetTargetConstantFromNode(n0[1]) != null) &&
				(dag.ComputeNumSignBits(n1) == type.ScalarBits) && n0.mNode.HasOneUse && n0[1].mNode.HasOneUse)
			{
				let maskMul = dag.GetNode(ISD.AND, loc, type, n0[1], n1);
				return dag.GetNode(opc0, loc, type, n0[0], maskMul);
			}
		}
		// On AVX512 targets, attempt to reverse foldVSelectToSignBitSplatMask.
		// to make use of predicated selects.
		// AND(X,SEXT(SETCC())) -> SELECT(SETCC(),X,0)
		if (dci.IsAfterLegalizeDAG && type.IsVector)
		{
			SDValue x = default;
			SDValue y = default;
			let condVT = type.ChangeVectorElementType(MVT.i1);
			if (tli.IsTypeLegal(type) && tli.IsTypeLegal(condVT) && (type.Is512BitVector || subtarget.HasVLX) && ((type.ScalarBits >= 32) || subtarget.HasBWI) &&
				SDMatch(n, m_And(m_Value(ref x), m_OneUse(m_SExt(m_AllOf(m_Value(ref y), m_SpecificVT(condVT), m_SetCC(m_Value(), m_Value(), m_Value())))))))
				return dag.GetSelect(loc, type, y, x, GetZeroVector(type.Simple, subtarget, dag, loc));
		}
		// Fold AND(SRL(X,Y),1) -> SETCC(BT(X,Y), COND_B) iff Y is not a constant
		// avoids slow variable shift (moving shift amount to ECX etc.)
		if (SDPattern.IsOneConstant(n1) && n0.mNode.HasOneUse)
		{
			var src = n0;
			while (((src.Opcode == ISD.ZERO_EXTEND) || (src.Opcode == ISD.TRUNCATE)) && src[0].mNode.HasOneUse)
				src = src[0];
			var containsNOT = false;
			var x86cc = X86.COND_B;
			// Peek through AND(NOT(SRL(X,Y)),1).
			if (SDPattern.IsBitwiseNot(src))
			{
				src = src[0];
				x86cc = X86.COND_AE;
				containsNOT = true;
			}
			if ((src.Opcode == ISD.SRL) && !(src[1].mNode is ConstantSDNode))
			{
				let bitNo = src[1];
				src = src[0];
				// Peek through AND(SRL(NOT(X),Y),1).
				if (SDPattern.IsBitwiseNot(src))
				{
					src = src[0];
					x86cc = (x86cc == X86.COND_AE) ? X86.COND_B : X86.COND_AE;
					containsNOT = true;
				}
				// If we have BMI2 then SHRX should be faster for i32/i64 cases.
				if (!(subtarget.HasBMI2 && !containsNOT && (type.Bits >= 32)))
				{
					let bt = GetBT(src, bitNo, loc, dag);
					if (bt.IsValid)
						return dag.GetZExtOrTrunc(GetSetCC(x86cc, bt, loc, dag), loc, type);
				}
			}
		}
		if (type.IsVector && ((type.ScalarBits % 8) == 0))
		{
			// Attempt to recursively combine a bitmask AND with shuffles.
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
			// If either operand is a constant mask, then only the elements that aren't
			// zero are actually demanded by the other operand.
			(APInt, APInt) GetDemandedMasks(SDValue op)
			{
				APInt undefElts = default;
				let eltBits = scope List<APInt>();
				let numElts = type.Count;
				int eltSizeInBits = type.ScalarBits;
				var demandedBits = APInt.AllOnes(eltSizeInBits);
				var demandedElts = APInt.AllOnes(numElts);
				if (GetTargetConstantBitsFromNode(op, eltSizeInBits, ref undefElts, eltBits))
				{
					demandedBits.ClearAllBits();
					demandedElts.ClearAllBits();
					for (int i = 0; i != numElts; ++i)
					{
						if (undefElts[i])
						{
							// We can't assume an undef src element gives an undef dst - the
							// other src might be zero.
							demandedBits.SetAllBits();
							demandedElts.SetBit(i);
						}
						else if (!(eltBits[i].IsZero))
						{
							demandedBits |= eltBits[i];
							demandedElts.SetBit(i);
						}
					}
				}
				return (demandedBits, demandedElts);
			}
			APInt bits0 = default;
			APInt elts0 = default;
			APInt bits1 = default;
			APInt elts1 = default;
			(bits0, elts0) = GetDemandedMasks(n1);
			(bits1, elts1) = GetDemandedMasks(n0);
			if (tli.SimplifyDemandedVectorElts(n0, elts0, dci) || tli.SimplifyDemandedVectorElts(n1, elts1, dci) ||
				tli.SimplifyDemandedBits(n0, bits0, elts0, dci) || tli.SimplifyDemandedBits(n1, bits1, elts1, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
			let newN0 = tli.SimplifyMultipleUseDemandedBits(n0, bits0, elts0, dag);
			let newN1 = tli.SimplifyMultipleUseDemandedBits(n1, bits1, elts1, dag);
			if (newN0.IsValid || newN1.IsValid)
				return dag.GetNode(ISD.AND, loc, type, newN0.IsValid ? newN0 : n0, newN1.IsValid ? newN1 : n1);
		}
		// Attempt to combine a scalar bitmask AND with an extracted shuffle.
		if (((type.ScalarBits % 8) == 0) && (n0.Opcode == ISD.EXTRACT_VECTOR_ELT) && (n0[1].mNode is ConstantSDNode) && n0.mNode.HasOneUse)
		{
			let bitMask = n1;
			let srcVec = n0[0];
			let srcVecVT = srcVec.Type;
			// Check that the constant bitmask masks whole bytes.
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if ((type == srcVecVT.Scalar) && n0.mNode.IsOnlyUserOf(srcVec.mNode) && GetTargetConstantBitsFromNode(bitMask, 8, ref undefElts, eltBits) &&
				AllOf(eltBits, scope (m) => m.IsZero || m.IsAllOnes))
			{
				let numElts = srcVecVT.Count;
				int scale = srcVecVT.ScalarBits / 8;
				int idx = (int)n0.GetConstantOperand(1);
				// Create a root shuffle mask from the byte mask and the extracted index.
				let shuffleMask = scope List<int32>()..Resize(numElts * scale, cSentinelUndef);
				for (int i = 0; i != scale; ++i)
				{
					if (undefElts[i])
						continue;
					int vecIdx = (scale * idx) + i;
					shuffleMask[vecIdx] = (int32)(eltBits[i].IsZero ? cSentinelZero : vecIdx);
				}
				let shuffle = CombineX86ShufflesRecursively(SDValue[?](srcVec), 0, srcVec.Opcode, srcVec.SimpleType, shuffleMask, Span<SDNode>(), 1,
					cMaxShuffleCombineDepth, true, true, false, dag, srcVec, subtarget);
				if (shuffle.IsValid)
					return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, shuffle, n0[1]);
			}
		}
		let r = CombineBMILogicOp(n, dag, subtarget);
		if (r.IsValid)
			return r;
		let r = CombineAndXorSubWithBMI(n, loc, dag, subtarget);
		if (r.IsValid)
			return r;
		return default;
	}

	/// Canonicalize OR(AND(X,C),AND(Y,~C)) -> OR(AND(X,C),ANDNP(C,Y))
	static SDValue CanonicalizeBitSelect(SDNode n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetSimpleType(0);
		int eltSizeInBits = type.ScalarBits;
		if (!type.IsVector || ((eltSizeInBits % 8) != 0))
			return default;
		let n0 = SDPattern.PeekThroughBitcasts(n[0]);
		let n1 = SDPattern.PeekThroughBitcasts(n[1]);
		if ((n0.Opcode != ISD.AND) || (n1.Opcode != ISD.AND))
			return default;
		// On XOP we'll lower to PCMOV so accept one use. With AVX512, we can use
		// VPTERNLOG. Otherwise only do this if either mask has multiple uses already.
		if (!(subtarget.HasXOP || UseVPTERNLOG(subtarget, type) || !n0[1].HasOneUse || !n1[1].HasOneUse))
			return default;
		// Attempt to extract constant byte masks.
		APInt undefElts0 = default;
		APInt undefElts1 = default;
		let eltBits0 = scope List<APInt>();
		let eltBits1 = scope List<APInt>();
		if (!GetTargetConstantBitsFromNode(n0[1], 8, ref undefElts0, eltBits0, false, false))
			return default;
		if (!GetTargetConstantBitsFromNode(n1[1], 8, ref undefElts1, eltBits1, false, false))
			return default;
		let e = eltBits0.Count;
		for (int i = 0; i != e; ++i)
		{
			// TODO - add UNDEF elts support.
			if (undefElts0[i] || undefElts1[i])
				return default;
			if (eltBits0[i] != ~eltBits1[i])
				return default;
		}
		if (UseVPTERNLOG(subtarget, type))
		{
			// Emit a VPTERNLOG node directly - 0xCA is the imm code for A?B:C.
			// VPTERNLOG is only available as vXi32/64-bit types.
			let opSVT = (eltSizeInBits <= 32) ? MVT.i32 : MVT.i64;
			let opVT = MVT.Vector(opSVT, type.Bits / opSVT.Bits);
			let a = dag.GetBitcast(opVT, n0[1]);
			let b = dag.GetBitcast(opVT, n0[0]);
			let c = dag.GetBitcast(opVT, n1[0]);
			let imm = dag.GetTargetConstant(0xCA, loc, MVT.i8);
			let res = GetAVX512Node(X86ISD.VPTERNLOG, loc, opVT, SDValue[?](a, b, c, imm), dag, subtarget);
			return dag.GetBitcast(type, res);
		}
		let x = n[0];
		let y = dag.GetNode(X86ISD.ANDNP, loc, type, dag.GetBitcast(type, n0[1]), dag.GetBitcast(type, n1[0]));
		return dag.GetNode(ISD.OR, loc, type, x, y);
	}

	/// Try to match OR(ANDNP(MASK,X),AND(MASK,Y)) logic pattern.
	/// TODO: Try to match OR(AND(~MASK,X),AND(MASK,Y)) logic pattern.
	/// Waiting for ANDNP combine allows other combines to happen that prevent
	/// matching.
	static bool MatchLogicBlend(SDNode n, ref SDValue x, ref SDValue y, ref SDValue mask)
	{
		return SDMatch(n, m_Or(m_BinOp(X86ISD.ANDNP, m_Value(ref mask), m_Value(ref x)), m_And(m_Deferred(ref mask), m_Value(ref y))));
	}

	/// Try to fold:
	///   (or (and (m, y), (pandn m, x)))
	/// into:
	///   (vselect m, x, y)
	/// As a special case, try to fold:
	///   (or (and (m, (sub 0, x)), (pandn m, x)))
	/// into:
	///   (sub (xor X, M), M)
	static SDValue CombineLogicBlendIntoPBLENDV(SDNode n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		if (!((type.Is128BitVector && subtarget.HasSSE2) || (type.Is256BitVector && subtarget.HasInt256)))
			return default;
		SDValue x = default;
		SDValue y = default;
		SDValue mask = default;
		if (!MatchLogicBlend(n, ref x, ref y, ref mask))
			return default;
		// Validate that X, Y, and Mask are bitcasts, and see through them.
		mask = SDPattern.PeekThroughBitcasts(mask);
		x = SDPattern.PeekThroughBitcasts(x);
		y = SDPattern.PeekThroughBitcasts(y);
		let maskVT = mask.Type;
		int eltBits = maskVT.ScalarBits;
		// TODO: Attempt to handle floating point cases as well?
		if (!maskVT.IsInteger || (dag.ComputeNumSignBits(mask) != eltBits))
			return default;
		// Attempt to combine to conditional negate: (sub (xor X, M), M)
		let res = CombineLogicBlendIntoConditionalNegate(type, mask, x, y, loc, dag, subtarget);
		if (res.IsValid)
			return res;
		// PBLENDVB is only available on SSE 4.1.
		if (!subtarget.HasSSE41)
			return default;
		// If we have VPTERNLOG we should prefer that since PBLENDVB is multiple uops.
		if (subtarget.HasVLX)
			return default;
		let blendVT = type.Is256BitVector ? MVT.v32i8 : MVT.v16i8;
		x = dag.GetBitcast(blendVT, x);
		y = dag.GetBitcast(blendVT, y);
		mask = dag.GetBitcast(blendVT, mask);
		mask = dag.GetSelect(loc, blendVT, mask, y, x);
		return dag.GetBitcast(type, mask);
	}

	/// Helper function for combineOrCmpEqZeroToCtlzSrl
	/// Transforms:
	///   seteq(cmp x, 0)
	///   into:
	///   srl(ctlz x), log2(bitsize(x))
	/// Input pattern is checked by caller.
	static SDValue LowerX86CmpEqZeroToCtlzSrl(SDValue op, SelectionDAG dag)
	{
		let cmp = op[1];
		let type = cmp[0].Type;
		let log2b = MathExtras.Log2((uint32)type.Bits);
		SDLoc loc = op;
		let clz = dag.GetNode(ISD.CTLZ, loc, type, cmp.mNode[0]);
		// The result of the shift is true or false, and on X86, the 32-bit
		// encoding of shr and lzcnt is more desirable.
		let trunc = dag.GetZExtOrTrunc(clz, loc, MVT.i32);
		let scc = dag.GetNode(ISD.SRL, loc, MVT.i32, trunc, dag.GetConstant((uint64)log2b, loc, MVT.i8));
		return scc;
	}

	/// Try to transform:
	///   zext(or(setcc(eq, (cmp x, 0)), setcc(eq, (cmp y, 0))))
	///   into:
	///   srl(or(ctlz(x), ctlz(y)), log2(bitsize(x))
	/// Will also attempt to match more generic cases, eg:
	///   zext(or(or(setcc(eq, cmp 0), setcc(eq, cmp 0)), setcc(eq, cmp 0)))
	/// Only applies if the target supports the FastLZCNT feature.
	static SDValue CombineOrCmpEqZeroToCtlzSrl(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (dci.IsBeforeLegalize || !((X86TargetLowering)dag.mTLI).IsCtlzFast())
			return default;
		bool IsORCandidate(SDValue n) => (n.mNode.mOpcode == ISD.OR) && n.mNode.HasOneUse;
		// Check the zero extend is extending to 32-bit or more. The code generated by
		// srl(ctlz) for 16-bit or less variants of the pattern would require extra
		// instructions to clear the upper bits.
		if (!n.HasOneUse || (n.GetSimpleType(0).Bits < 32) || !IsORCandidate(n[0]))
			return default;
		// Check the node matches: setcc(eq, cmp 0)
		bool IsSetCCCandidate(SDValue n) => (n.mNode.mOpcode == X86ISD.SETCC) && n.mNode.HasOneUse && (((int)n.mNode.GetConstantOperand(0)) == X86.COND_E) &&
			(n.mNode[1].Opcode == X86ISD.CMP) && SDPattern.IsNullConstant(n.mNode[1][1]) && n.mNode[1].Type.BitsGE(MVT.i32);
		var or = n[0].mNode;
		var lhs = or[0];
		var rhs = or[1];
		// Save nodes matching or(or, setcc(eq, cmp 0)).
		let orNodes = scope List<SDNode>();
		while ((IsORCandidate(lhs) && IsSetCCCandidate(rhs)) || (IsORCandidate(rhs) && IsSetCCCandidate(lhs)))
		{
			orNodes.Add(or);
			or = (lhs.mNode.mOpcode == ISD.OR) ? lhs.mNode : rhs.mNode;
			lhs = or[0];
			rhs = or[1];
		}
		// The last OR node should match or(setcc(eq, cmp 0), setcc(eq, cmp 0)).
		if (!(IsSetCCCandidate(lhs) && IsSetCCCandidate(rhs)) || !IsORCandidate(SDValue(or, 0)))
			return default;
		// We have a or(setcc(eq, cmp 0), setcc(eq, cmp 0)) pattern, try to lower it
		// to
		// or(srl(ctlz),srl(ctlz)).
		// The dag combiner can then fold it into:
		// srl(or(ctlz, ctlz)).
		let newLHS = LowerX86CmpEqZeroToCtlzSrl(lhs, dag);
		SDValue ret = default;
		SDValue newRHS = default;
		if (newLHS.IsValid && (newRHS = LowerX86CmpEqZeroToCtlzSrl(rhs, dag)).IsValid)
			ret = dag.GetNode(ISD.OR, or, MVT.i32, newLHS, newRHS);
		if (!ret.IsValid)
			return default;
		// Try to lower nodes matching the or(or, setcc(eq, cmp 0)) pattern.
		while (!orNodes.IsEmpty)
		{
			or = orNodes.PopBack();
			lhs = or[0];
			rhs = or[1];
			// Swap rhs with lhs to match or(setcc(eq, cmp, 0), or).
			if (rhs.mNode.mOpcode == ISD.OR)
				Swap!(ref lhs, ref rhs);
			newRHS = LowerX86CmpEqZeroToCtlzSrl(rhs, dag);
			if (!newRHS.IsValid)
				return default;
			ret = dag.GetNode(ISD.OR, or, MVT.i32, ret, newRHS);
		}
		return dag.GetNode(ISD.ZERO_EXTEND, n, n.GetType(0), ret);
	}

	/// If this is an add or subtract where one operand is produced by a cmp+setcc,
	/// then try to convert it to an ADC or SBB. This replaces TEST+SET+{ADD/SUB}
	/// with CMP+{ADC, SBB}.
	/// Also try (ADD/SUB)+(AND(SRL,1)) bit extraction pattern with BT+{ADC, SBB}.
	static SDValue CombineAddOrSubToADCOrSBB(bool isSub, SDLoc loc, EVT type, SDValue x, SDValue y, SelectionDAG dag, bool zeroSecondOpOnly = false)
	{
		var x;
		var y;
		if (!dag.mTLI.IsTypeLegal(type))
			return default;
		// Look through a one-use zext.
		if ((y.Opcode == ISD.ZERO_EXTEND) && y.HasOneUse)
			y = y[0];
		int cc = 0;
		SDValue eflags = default;
		if ((y.Opcode == X86ISD.SETCC) && y.HasOneUse)
		{
			cc = (int)y.GetConstantOperand(0);
			eflags = y[1];
		}
		else if ((y.Opcode == ISD.AND) && SDPattern.IsOneConstant(y[1]) && y.HasOneUse)
			eflags = LowerAndToBT(y, CondCode.SETNE, loc, dag, ref cc);
		if (!eflags.IsValid)
			return default;
		// If X is -1 or 0, then we have an opportunity to avoid constants required in
		// the general case below.
		let constantX = x.mNode as ConstantSDNode;
		if ((constantX != null) && !zeroSecondOpOnly)
		{
			if ((!isSub && (cc == X86.COND_AE) && constantX.IsAllOnes) || (isSub && (cc == X86.COND_B) && constantX.IsZero))
			{
				// This is a complicated way to get -1 or 0 from the carry flag:
				// -1 + SETAE --> -1 + (!CF) --> CF ? -1 : 0 --> SBB %eax, %eax
				//  0 - SETB  -->  0 -  (CF) --> CF ? -1 : 0 --> SBB %eax, %eax
				return dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), eflags);
			}
			if ((!isSub && (cc == X86.COND_BE) && constantX.IsAllOnes) || (isSub && (cc == X86.COND_A) && constantX.IsZero))
			{
				if ((eflags.Opcode == X86ISD.SUB) && eflags.HasOneUse && eflags.Type.IsInteger && !(eflags[1].mNode is ConstantSDNode))
				{
					// Swap the operands of a SUB, and we have the same pattern as above.
					// -1 + SETBE (SUB A, B) --> -1 + SETAE (SUB B, A) --> SUB + SBB
					//  0 - SETA  (SUB A, B) -->  0 - SETB  (SUB B, A) --> SUB + SBB
					let newSub = dag.GetNode(X86ISD.SUB, eflags, eflags.mNode.mTypes, eflags[1], eflags[0]);
					let newEFLAGS = SDValue(newSub.mNode, eflags.mResNo);
					return dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), newEFLAGS);
				}
			}
		}
		if (cc == X86.COND_B)
		{
			// X + SETB Z --> adc X, 0
			// X - SETB Z --> sbb X, 0
			return dag.GetNode(isSub ? X86ISD.SBB : X86ISD.ADC, loc, dag.GetVTList(type, MVT.i32), x, dag.GetConstant(0, loc, type), eflags);
		}
		if (zeroSecondOpOnly)
			return default;
		if (cc == X86.COND_A)
		{
			// Try to convert COND_A into COND_B in an attempt to facilitate
			// materializing "setb reg".
			// Do not flip "e > c", where "c" is a constant, because Cmp instruction
			// cannot take an immediate as its first operand.
			// If EFLAGS is from a CMP that compares the same operands as the earlier
			// SUB producing X (i.e. CMP X, Y), we can directly use the carry flag with
			// SBB/ADC without creating a flipped SUB.
			if ((eflags.Opcode == X86ISD.CMP) && eflags.Type.IsInteger && (x == eflags[0]))
				return dag.GetNode(isSub ? X86ISD.SBB : X86ISD.ADC, loc, dag.GetVTList(type, MVT.i32), x, dag.GetConstant(0, loc, type), eflags);
			if ((eflags.Opcode == X86ISD.SUB) && eflags.Type.IsInteger && !(eflags[1].mNode is ConstantSDNode))
			{
				// Only create NewSub if we know one of the folds will succeed to avoid
				// introducing a temporary node that may persist and affect one-use checks
				// below.
				if (eflags.mNode.HasOneUse)
				{
					let newSub = dag.GetNode(X86ISD.SUB, eflags, eflags.mNode.mTypes, eflags[1], eflags[0]);
					let newEFLAGS = newSub.GetValue(eflags.mResNo);
					return dag.GetNode(isSub ? X86ISD.SBB : X86ISD.ADC, loc, dag.GetVTList(type, MVT.i32), x, dag.GetConstant(0, loc, type), newEFLAGS);
				}
				if (isSub && (x == eflags.GetValue(0)))
				{
					let newSub = dag.GetNode(X86ISD.SUB, eflags, eflags.mNode.mTypes, eflags[1], eflags[0]);
					let newEFLAGS = newSub.GetValue(eflags.mResNo);
					return dag.GetNode(X86ISD.SBB, loc, dag.GetVTList(type, MVT.i32), eflags[0], eflags[1], newEFLAGS);
				}
			}
		}
		if (cc == X86.COND_AE)
		{
			// X + SETAE --> sbb X, -1
			// X - SETAE --> adc X, -1
			return dag.GetNode(isSub ? X86ISD.ADC : X86ISD.SBB, loc, dag.GetVTList(type, MVT.i32), x, dag.GetAllOnesConstant(loc, type), eflags);
		}
		if (cc == X86.COND_BE)
		{
			// X + SETBE --> sbb X, -1
			// X - SETBE --> adc X, -1
			// Try to convert COND_BE into COND_AE in an attempt to facilitate
			// materializing "setae reg".
			// Do not flip "e <= c", where "c" is a constant, because Cmp instruction
			// cannot take an immediate as its first operand.
			if ((eflags.Opcode == X86ISD.SUB) && eflags.mNode.HasOneUse && eflags.Type.IsInteger && !(eflags[1].mNode is ConstantSDNode))
			{
				let newSub = dag.GetNode(X86ISD.SUB, eflags, eflags.mNode.mTypes, eflags[1], eflags[0]);
				let newEFLAGS = newSub.GetValue(eflags.mResNo);
				return dag.GetNode(isSub ? X86ISD.ADC : X86ISD.SBB, loc, dag.GetVTList(type, MVT.i32), x, dag.GetAllOnesConstant(loc, type), newEFLAGS);
			}
		}
		if ((cc != X86.COND_E) && (cc != X86.COND_NE))
			return default;
		if ((eflags.Opcode != X86ISD.CMP) || !eflags.HasOneUse || !IsZeroNode(eflags[1]) || !eflags[0].Type.IsInteger)
			return default;
		let z = eflags[0];
		let zvt = z.Type;
		// If X is -1 or 0, then we have an opportunity to avoid constants required in
		// the general case below.
		if (constantX != null)
		{
			// 'neg' sets the carry flag when Z != 0, so create 0 or -1 using 'sbb' with
			// fake operands:
			//  0 - (Z != 0) --> sbb %eax, %eax, (neg Z)
			// -1 + (Z == 0) --> sbb %eax, %eax, (neg Z)
			if ((isSub && (cc == X86.COND_NE) && constantX.IsZero) || (!isSub && (cc == X86.COND_E) && constantX.IsAllOnes))
			{
				let zero = dag.GetConstant(0, loc, zvt);
				let x86SubVTs = dag.GetVTList(zvt, MVT.i32);
				let neg = dag.GetNode(X86ISD.SUB, loc, x86SubVTs, zero, z);
				return dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), SDValue(neg.mNode, 1));
			}
			// cmp with 1 sets the carry flag when Z == 0, so create 0 or -1 using 'sbb'
			// with fake operands:
			//  0 - (Z == 0) --> sbb %eax, %eax, (cmp Z, 1)
			// -1 + (Z != 0) --> sbb %eax, %eax, (cmp Z, 1)
			if ((isSub && (cc == X86.COND_E) && constantX.IsZero) || (!isSub && (cc == X86.COND_NE) && constantX.IsAllOnes))
			{
				let one = dag.GetConstant(1, loc, zvt);
				let x86SubVTs = dag.GetVTList(zvt, MVT.i32);
				let cmp1 = dag.GetNode(X86ISD.SUB, loc, x86SubVTs, z, one);
				return dag.GetNode(X86ISD.SETCC_CARRY, loc, type, dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), cmp1.GetValue(1));
			}
		}
		// (cmp Z, 1) sets the carry flag if Z is 0.
		let one = dag.GetConstant(1, loc, zvt);
		let x86SubVTs = dag.GetVTList(zvt, MVT.i32);
		let cmp1 = dag.GetNode(X86ISD.SUB, loc, x86SubVTs, z, one);
		// Add the flags type for ADC/SBB nodes.
		let vts = dag.GetVTList(type, MVT.i32);
		// X - (Z != 0) --> sub X, (zext(setne Z, 0)) --> adc X, -1, (cmp Z, 1)
		// X + (Z != 0) --> add X, (zext(setne Z, 0)) --> sbb X, -1, (cmp Z, 1)
		if (cc == X86.COND_NE)
			return dag.GetNode(isSub ? X86ISD.ADC : X86ISD.SBB, loc, vts, x, dag.GetAllOnesConstant(loc, type), cmp1.GetValue(1));
		// X - (Z == 0) --> sub X, (zext(sete  Z, 0)) --> sbb X, 0, (cmp Z, 1)
		// X + (Z == 0) --> add X, (zext(sete  Z, 0)) --> adc X, 0, (cmp Z, 1)
		return dag.GetNode(isSub ? X86ISD.SBB : X86ISD.ADC, loc, vts, x, dag.GetConstant(0, loc, type), cmp1.GetValue(1));
	}

	/// If this is an add or subtract where one operand is produced by a cmp+setcc,
	/// then try to convert it to an ADC or SBB. This replaces TEST+SET+{ADD/SUB}
	/// with CMP+{ADC, SBB}.
	static SDValue CombineAddOrSubToADCOrSBB(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		let isSub = n.mOpcode == ISD.SUB;
		let x = n[0];
		let y = n[1];
		let type = n.GetType(0);
		let adcOrSBB = CombineAddOrSubToADCOrSBB(isSub, loc, type, x, y, dag);
		if (adcOrSBB.IsValid)
			return adcOrSBB;
		// Commute and try again (negate the result for subtracts).
		var adcOrSBB = CombineAddOrSubToADCOrSBB(isSub, loc, type, y, x, dag);
		if (adcOrSBB.IsValid)
		{
			if (isSub)
				adcOrSBB = dag.GetNegative(adcOrSBB, loc, type);
			return adcOrSBB;
		}
		return default;
	}

	static SDValue CombineOrXorWithSETCC(int32 opc, SDLoc loc, EVT type, SDValue n0, SDValue n1, SelectionDAG dag)
	{
		var n1;
		// Delegate to combineAddOrSubToADCOrSBB if we have:
		//   (xor/or (zero_extend (setcc)) imm)
		// where imm is odd if and only if we have xor, in which case the XOR/OR are
		// equivalent to a SUB/ADD, respectively.
		if ((n0.Opcode == ISD.ZERO_EXTEND) && (n0[0].Opcode == X86ISD.SETCC) && n0.HasOneUse)
		{
			if (let n1c = n1.mNode as ConstantSDNode)
			{
				let isSub = opc == ISD.XOR;
				let n1COdd = (n1c.ZExtValue & 1) != 0;
				if (isSub ? n1COdd : !n1COdd)
				{
					let r = CombineAddOrSubToADCOrSBB(isSub, loc, type, n1, n0, dag);
					if (r.IsValid)
						return r;
				}
			}
		}
		// not(pcmpeq(and(X,CstPow2),0)) -> pcmpeq(and(X,CstPow2),CstPow2)
		if ((opc == ISD.XOR) && (n0.Opcode == X86ISD.PCMPEQ) && (n0[0].Opcode == ISD.AND) && SDPattern.IsBuildVectorAllZeros(n0[1].mNode) &&
			SDPattern.IsBuildVectorAllOnes(n1.mNode) && IsConstantPowerOf2(n0[0][1], type.ScalarBits, true))
			return dag.GetNode(X86ISD.PCMPEQ, loc, type, n0[0], n0[0][1]);
		return default;
	}

	static SDValue CombineOr(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		let tli = dag.mTLI;
		// If this is SSE1 only convert to FOR to avoid scalarization.
		if (subtarget.HasSSE1 && !subtarget.HasSSE2 && (type == MVT.v4i32))
			return dag.GetBitcast(MVT.v4i32, dag.GetNode(X86ISD.FOR, loc, MVT.v4f32, dag.GetBitcast(MVT.v4f32, n0), dag.GetBitcast(MVT.v4f32, n1)));
		// Match any-of bool scalar reductions into a bitcast/movmsk + cmp.
		// TODO: Support multiple SrcOps.
		if (type == MVT.i1)
		{
			let srcOps = scope List<SDValue>();
			let srcPartials = scope List<APInt>();
			if (MatchScalarReduction(SDValue(n, 0), ISD.OR, srcOps, srcPartials) && (srcOps.Count == 1))
			{
				let numElts = srcOps[0].Type.Count;
				let maskVT = EVT.Integer(numElts);
				var mask = CombineBitcastvxi1(dag, maskVT, srcOps[0], loc, subtarget);
				if (!mask.IsValid && tli.IsTypeLegal(srcOps[0].Type))
					mask = dag.GetBitcast(maskVT, srcOps[0]);
				if (mask.IsValid)
				{
					let zeroBits = dag.GetConstant(0, loc, maskVT);
					let partialBits = dag.GetConstant(srcPartials[0], loc, maskVT);
					mask = dag.GetNode(ISD.AND, loc, maskVT, mask, partialBits);
					return dag.GetSetCC(loc, MVT.i1, mask, zeroBits, CondCode.SETNE);
				}
			}
		}
		let setCC = CombineAndOrForCcmpCtest(n, dag, dci, subtarget);
		if (setCC.IsValid)
			return setCC;
		let r = CombineBitOpWithMOVMSK(n.mOpcode, loc, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithShift(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithPACK(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let fpLogic = ConvertIntLogicToFPLogic(n.mOpcode, loc, type, n0, n1, dag, dci, subtarget);
		if (fpLogic.IsValid)
			return fpLogic;
		if (dci.IsBeforeLegalizeOps)
			return default;
		let r = CombineCompareEqual(n, dag, dci, subtarget);
		if (r.IsValid)
			return r;
		let r = CanonicalizeBitSelect(n, loc, dag, subtarget);
		if (r.IsValid)
			return r;
		let r = CombineLogicBlendIntoPBLENDV(n, loc, dag, subtarget);
		if (r.IsValid)
			return r;
		// Combine `(x86isd::setcc_carry) | C` and `(0 - SetCC) | C`
		// into `(zext (not SetCC)) * (C + 1) - 1` if we can get a LEA out of it.
		if (((type == MVT.i32) || (type == MVT.i64)) && n0.HasOneUse)
		{
			if (let cn = n1.mNode as ConstantSDNode)
			{
				let val = cn.ZExtValue;
				if ((val == 1) || (val == 2) || (val == 3) || (val == 4) || (val == 7) || (val == 8))
				{
					SDValue notCond = default;
					if ((n0.Opcode == X86ISD.SETCC_CARRY) && n0[1].HasOneUse)
					{
						let oldCC = (int)n0.GetConstantOperand(0);
						let newCC = X86InstrInfo.GetOppositeCondition(oldCC);
						notCond = GetSetCC(newCC, n0[1], n0, dag);
					}
					else if ((n0.Opcode == ISD.SUB) && SDPattern.IsNullConstant(n0[0]))
					{
						var cond = n0[1];
						if ((cond.Opcode == ISD.ZERO_EXTEND) && cond.HasOneUse)
							cond = cond[0];
						if ((cond.Opcode == X86ISD.SETCC) && cond.HasOneUse)
						{
							let oldCC = (int)cond.GetConstantOperand(0);
							let newCC = X86InstrInfo.GetOppositeCondition(oldCC);
							notCond = GetSetCC(newCC, cond[1], cond, dag);
						}
					}
					if (notCond.IsValid)
					{
						var r = dag.GetZExtOrTrunc(notCond, loc, type);
						r = dag.GetNode(ISD.MUL, loc, type, r, dag.GetConstant(val + 1, loc, type));
						r = dag.GetNode(ISD.SUB, loc, type, r, dag.GetConstant(1, loc, type));
						return r;
					}
				}
			}
		}
		// Combine OR(X,KSHIFTL(Y,Elts/2)) -> CONCAT_VECTORS(X,Y) == KUNPCK(X,Y).
		// Combine OR(KSHIFTL(X,Elts/2),Y) -> CONCAT_VECTORS(Y,X) == KUNPCK(Y,X).
		// iff the upper elements of the non-shifted arg are zero.
		if ((n0.Opcode == X86ISD.KSHIFTL) || (n1.Opcode == X86ISD.KSHIFTL))
		{
			let numElts = type.Count;
			int halfElts = numElts / 2;
			SDValue x = default;
			SDValue y = default;
			if (SDMatch(n, m_Or(m_Value(ref x), m_BinOp(X86ISD.KSHIFTL, m_Value(ref y), m_SpecificInt((uint64)halfElts)))))
			{
				// If we can locate the original half subvectors, then see if we can
				// concat the operands directly.
				let halfVT = type.Simple.HalfCount;
				if (SDMatch(x, m_InsertSubvector(m_Zero(), m_SpecificVT(halfVT), m_Zero())) && SDMatch(y, m_InsertSubvector(m_Undef(), m_SpecificVT(halfVT), m_Zero())))
				{
					let concat = CombineConcatVectorOps(loc, type.Simple, SDValue[?](x[1], y[1]), dag, subtarget);
					if (concat.IsValid)
						return concat;
				}
				// KUNPCK require 16+ bool vector elements.
				let upperElts = APInt.HighBitsSet(numElts, halfElts);
				if ((numElts >= 16) && dag.MaskedVectorIsZero(x, upperElts))
					return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, ExtractSubVector(x, 0, dag, loc, halfElts), ExtractSubVector(y, 0, dag, loc, halfElts));
			}
		}
		if (type.IsVector && ((type.ScalarBits % 8) == 0))
		{
			// Attempt to recursively combine an OR of shuffles.
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
			// If either operand is a constant mask, then only the elements that aren't
			// allones are actually demanded by the other operand.
			bool SimplifyUndemandedElts(SDValue op, SDValue otherOp)
			{
				APInt undefElts = default;
				let eltBits = scope List<APInt>();
				let numElts = type.Count;
				int eltSizeInBits = type.ScalarBits;
				if (!GetTargetConstantBitsFromNode(op, eltSizeInBits, ref undefElts, eltBits))
					return false;
				var demandedElts = APInt.Zero(numElts);
				for (int i = 0; i != numElts; ++i)
				{
					if (!(eltBits[i].IsAllOnes))
						demandedElts.SetBit(i);
				}
				return tli.SimplifyDemandedVectorElts(otherOp, demandedElts, dci);
			}
			if (SimplifyUndemandedElts(n0, n1) || SimplifyUndemandedElts(n1, n0))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		let r = CombineOrXorWithSETCC(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		return default;
	}

	/// Try to turn tests against the signbit in the form of:
	///   XOR(TRUNCATE(SRL(X, size(X)-1)), 1)
	/// into:
	///   SETGT(X, -1)
	static SDValue FoldXorTruncShiftIntoCmp(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		// This is only worth doing if the output type is i8 or i1.
		let resultType = n.GetType(0);
		if ((resultType != MVT.i8) && (resultType != MVT.i1))
			return default;
		let n0 = n[0];
		let n1 = n[1];
		// We should be performing an xor against a truncated shift.
		if ((n0.Opcode != ISD.TRUNCATE) || !n0.HasOneUse)
			return default;
		// Make sure we are performing an xor against one.
		if (!SDPattern.IsOneConstant(n1))
			return default;
		// SetCC on x86 zero extends so only act on this if it's a logical shift.
		let shift = n0[0];
		if ((shift.Opcode != ISD.SRL) || !shift.HasOneUse)
			return default;
		// Make sure we are truncating from one of i16, i32 or i64.
		let shiftTy = shift.Type;
		if ((shiftTy != MVT.i16) && (shiftTy != MVT.i32) && (shiftTy != MVT.i64))
			return default;
		// Make sure the shift amount extracts the sign bit.
		if (!(shift[1].mNode is ConstantSDNode) || (shift.GetConstantOperandAPInt(1) != (uint64)(shiftTy.Bits - 1)))
			return default;
		// Create a greater-than comparison against -1.
		// N.B. Using SETGE against 0 works but we want a canonical looking
		// comparison, using SETGT matches up with what TranslateX86CC.
		let shiftOp = shift[0];
		let shiftOpTy = shiftOp.Type;
		let tli = dag.mTLI;
		let setCCResultType = tli.GetSetCCResultType(dag.mDataLayout, resultType);
		var cond = dag.GetSetCC(loc, setCCResultType, shiftOp, dag.GetAllOnesConstant(loc, shiftOpTy), CondCode.SETGT);
		if (setCCResultType != resultType)
			cond = dag.GetNode(ISD.ZERO_EXTEND, loc, resultType, cond);
		return cond;
	}

	/// Turn vector tests of the signbit in the form of:
	///   xor (sra X, elt_size(X)-1), -1
	/// into:
	///   pcmpgt X, -1
	/// This should be called before type legalization because the pattern may not
	/// persist after that.
	static SDValue FoldVectorXorShiftIntoCmp(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		if (!type.IsSimple)
			return default;
		switch (type.Simple)
		{
		case MVT.v16i8, MVT.v8i16, MVT.v4i32, MVT.v2i64:
			if (!subtarget.HasSSE2)
				return default;
		case MVT.v32i8, MVT.v16i16, MVT.v8i32, MVT.v4i64:
			if (!subtarget.HasAVX2)
				return default;
		// clang-format off
		default:
			return default;
		// clang-format on
		}
		// There must be a shift right algebraic before the xor, and the xor must be a
		// 'not' operation.
		let shift = n[0];
		let ones = n[1];
		if ((shift.Opcode != ISD.SRA) || !shift.HasOneUse || !SDPattern.IsBuildVectorAllOnes(ones.mNode))
			return default;
		// The shift should be smearing the sign bit across each vector element.
		let shiftAmt = SDPattern.IsConstOrConstSplat(shift[1], true);
		if ((shiftAmt == null) || (shiftAmt.APIntValue != (uint64)(shift.ScalarBits - 1)))
			return default;
		// Create a greater-than comparison against -1. We don't use the more obvious
		// greater-than-or-equal-to-zero because SSE/AVX don't have that instruction.
		return dag.GetSetCC(n, type, shift[0], ones, CondCode.SETGT);
	}

	/// Detect patterns of truncation with unsigned saturation:
	/// 1. (truncate (umin (x, unsigned_max_of_dest_type)) to dest_type).
	///   Return the source value x to be truncated or SDValue() if the pattern was
	///   not matched.
	/// 2. (truncate (smin (smax (x, C1), C2)) to dest_type),
	///   where C1 >= 0 and C2 is unsigned max of destination type.
	///    (truncate (smax (smin (x, C2), C1)) to dest_type)
	///   where C1 >= 0, C2 is unsigned max of destination type and C1 <= C2.
	///   These two patterns are equivalent to:
	///   (truncate (umin (smax(x, C1), unsigned_max_of_dest_type)) to dest_type)
	///   So return the smax(x, C1) value to be truncated or SDValue() if the
	///   pattern was not matched.
	static SDValue DetectUSatPattern(SDValue inValue, EVT type, SelectionDAG dag, SDLoc loc)
	{
		let inVT = inValue.Type;
		// Saturation with truncation. We truncate from InVT to VT.
		APInt c1 = default;
		APInt c2 = default;
		SDValue uMin = default;
		SDValue sMin = default;
		SDValue sMax = default;
		// C2 should be equal to UINT32_MAX / UINT16_MAX / UINT8_MAX according
		// the element size of the destination type.
		if (SDMatch(inValue, m_UMin(m_Value(ref uMin), m_ConstInt(ref c2))) && c2.IsMaskOf(type.ScalarBits))
			return uMin;
		if (SDMatch(inValue, m_SMin(m_Value(ref sMin), m_ConstInt(ref c2))) && SDMatch(sMin, m_SMax(m_Value(ref sMax), m_ConstInt(ref c1))) &&
			!c1.IsNegative && c2.IsMaskOf(type.ScalarBits))
			return sMin;
		if (SDMatch(inValue, m_SMax(m_Value(ref sMax), m_ConstInt(ref c1))) && SDMatch(sMax, m_SMin(m_Value(ref sMin), m_ConstInt(ref c2))) &&
			!c1.IsNegative && c2.IsMaskOf(type.ScalarBits) && c2.UGe(c1))
			return dag.GetNode(ISD.SMAX, loc, inVT, sMin, inValue[1]);
		return default;
	}

	/// Detect patterns of truncation with signed saturation:
	/// (truncate (smin ((smax (x, signed_min_of_dest_type)),
	///                  signed_max_of_dest_type)) to dest_type)
	/// or:
	/// (truncate (smax ((smin (x, signed_max_of_dest_type)),
	///                  signed_min_of_dest_type)) to dest_type).
	/// With MatchPackUS, the smax/smin range is [0, unsigned_max_of_dest_type].
	/// Return the source value to be truncated or SDValue() if the pattern was not
	/// matched.
	static SDValue DetectSSatPattern(SDValue inValue, EVT type, bool matchPackUS = false)
	{
		int numDstBits = type.ScalarBits;
		int numSrcBits = inValue.ScalarBits;
		APInt signedMax = default;
		APInt signedMin = default;
		if (matchPackUS)
		{
			signedMax = APInt.AllOnes(numDstBits).ZExt(numSrcBits);
			signedMin = APInt.Zero(numSrcBits);
		}
		else
		{
			signedMax = APInt.SignedMax(numDstBits).SExt(numSrcBits);
			signedMin = APInt.SignedMin(numDstBits).SExt(numSrcBits);
		}
		SDValue sMin = default;
		SDValue sMax = default;
		if (SDMatch(inValue, m_SMin(m_Value(ref sMin), m_SpecificInt(signedMax))) && SDMatch(sMin, m_SMax(m_Value(ref sMax), m_SpecificInt(signedMin))))
			return sMax;
		if (SDMatch(inValue, m_SMax(m_Value(ref sMax), m_SpecificInt(signedMin))) && SDMatch(sMax, m_SMin(m_Value(ref sMin), m_SpecificInt(signedMax))))
			return sMin;
		return default;
	}
}
