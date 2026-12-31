// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (conditions)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Break a VSETCC 256/512-bit vector into two new 128/256 ones and then
	/// concatenate the result back.
	static SDValue SplitVSETCC(EVT type, SDValue lhs, SDValue rhs, CondCode cond, SelectionDAG dag, SDLoc loc)
	{
		let cc = dag.GetCondCode(cond);
		// Extract the LHS Lo/Hi vectors
		SDValue lhs1 = default;
		SDValue lhs2 = default;
		(lhs1, lhs2) = SplitVector(lhs, dag, loc);
		// Extract the RHS Lo/Hi vectors
		SDValue rhs1 = default;
		SDValue rhs2 = default;
		(rhs1, rhs2) = SplitVector(rhs, dag, loc);
		// Issue the operation on the smaller types and concatenate the result back
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = dag.GetSplitDestVTs(type);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, dag.GetNode(ISD.SETCC, loc, loVT, lhs1, rhs1, cc), dag.GetNode(ISD.SETCC, loc, hiVT, lhs2, rhs2, cc));
	}

	static SDValue LowerIntVSETCCAVX512(SDValue op, SDLoc loc, SelectionDAG dag)
	{
		var op0 = op[0];
		var op1 = op[1];
		var cc = op[2];
		let type = op.SimpleType;
		var setCCOpcode = ((CondCodeSDNode)cc.mNode).mCondition;
		// Prefer SETGT over SETLT.
		if (setCCOpcode == CondCode.SETLT)
		{
			setCCOpcode = setCCOpcode.Swapped;
			Swap!(ref op0, ref op1);
		}
		return dag.GetSetCC(loc, type, op0, op1, setCCOpcode);
	}

	/// Given a buildvector constant, return a new vector constant with each element
	/// incremented or decremented. If incrementing or decrementing would result in
	/// unsigned overflow or underflow or this is not a simple vector constant,
	/// return an empty value.
	static SDValue IncDecVectorConstant(SDValue v, SelectionDAG dag, bool isInc, bool nsw)
	{
		let bv = v.mNode as BuildVectorSDNode;
		if ((bv == null) || !v.Type.IsSimple)
			return default;
		let type = v.SimpleType;
		let eltVT = type.Scalar;
		let numElts = type.Count;
		let newVecC = scope List<SDValue>();
		SDLoc loc = v;
		for (int i = 0; i < numElts; ++i)
		{
			let elt = bv[i].mNode as ConstantSDNode;
			if ((elt == null) || elt.IsOpaque || (elt.GetSimpleType(0) != eltVT))
				return default;
			// Avoid overflow/underflow.
			let eltC = elt.APIntValue;
			if ((isInc && eltC.IsAllOnes) || (!isInc && eltC.IsZero))
				return default;
			if (nsw && ((isInc && eltC.IsSignedMax) || (!isInc && eltC.IsSignedMin)))
				return default;
			newVecC.Add(dag.GetConstant(eltC + (isInc ? 1 : (uint64)-1), loc, eltVT));
		}
		return dag.GetBuildVector(type, loc, newVecC);
	}

	/// As another special case, use PSUBUS[BW] when it's profitable. E.g. for
	/// Op0 u<= Op1:
	///   t = psubus Op0, Op1
	///   pcmpeq t, <0..0>
	static SDValue LowerVSETCCWithSUBUS(SDValue op0, SDValue op1, MVT type, CondCode cond, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op0;
		var op1;
		if (!subtarget.HasSSE2)
			return default;
		let vet = type.Scalar;
		if ((vet != MVT.i8) && (vet != MVT.i16))
			return default;
		switch (cond)
		{
		case CondCode.SETULT:
			// If the comparison is against a constant we can turn this into a
			// setule.  With psubus, setule does not require a swap.  This is
			// beneficial because the constant in the register is no longer
			// destructed as the destination so it can be hoisted out of a loop.
			// Only do this pre-AVX since vpcmp* is no longer destructive.
			if (subtarget.HasAVX)
				return default;
			let uleOp1 = IncDecVectorConstant(op1, dag, false, false);
			if (!uleOp1.IsValid)
				return default;
			op1 = uleOp1;
		case CondCode.SETUGT:
			// If the comparison is against a constant, we can turn this into a setuge.
			// This is beneficial because materializing a constant 0 for the PCMPEQ is
			// probably cheaper than XOR+PCMPGT using 2 different vector constants:
			// cmpgt (xor X, SignMaskC) CmpC --> cmpeq (usubsat (CmpC+1), X), 0
			let ugeOp1 = IncDecVectorConstant(op1, dag, true, false);
			if (!ugeOp1.IsValid)
				return default;
			op1 = op0;
			op0 = ugeOp1;
		// Psubus is better than flip-sign because it requires no inversion.
		case CondCode.SETUGE:
			Swap!(ref op0, ref op1);
		case CondCode.SETULE:
			break;
		default:
			return default;
		}
		let result = dag.GetNode(ISD.USUBSAT, loc, type, op0, op1);
		return dag.GetNode(X86ISD.PCMPEQ, loc, type, result, dag.GetConstant(0, loc, type));
	}

	static SDValue LowerVSETCC(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let isStrict = (op.Opcode == ISD.STRICT_FSETCC) || (op.Opcode == ISD.STRICT_FSETCCS);
		var op0 = op[isStrict ? 1 : 0];
		var op1 = op[isStrict ? 2 : 1];
		var cc = op[isStrict ? 3 : 2];
		var type = op.mNode.GetSimpleType(0);
		var cond = ((CondCodeSDNode)cc.mNode).mCondition;
		let opVT = op0.SimpleType;
		SDLoc loc = op;
		if (opVT.IsFloatingPoint)
		{
			let eltVT = opVT.Scalar;
			var chain = isStrict ? op[0] : SDValue();
			if (IsSoftF16(eltVT, subtarget))
			{
				if (subtarget.HasAVX512 && !subtarget.HasVLX)
					return default;
				// Break 256-bit FP vector compare into smaller ones.
				if (opVT.Is256BitVector && !subtarget.UseAVX512Regs)
					return SplitVSETCC(type, op0, op1, cond, dag, loc);
				// Break 512-bit FP vector compare into smaller ones.
				if (opVT.Is512BitVector)
					return SplitVSETCC(type, op0, op1, cond, dag, loc);
				let nvt = MVT.Vector(MVT.f32, opVT.Count);
				if (isStrict)
				{
					op0 = dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](nvt, MVT.Other), SDValue[?](chain, op0));
					op1 = dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](nvt, MVT.Other), SDValue[?](chain, op1));
					return dag.GetNode(op.Opcode, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, cc));
				}
				let dvt = (type.Scalar == MVT.i16) ? MVT.Vector(MVT.i32, type.Count) : type;
				let cmp = dag.GetNode(op.Opcode, loc, dvt, dag.GetNode(ISD.FP_EXTEND, loc, nvt, op0), dag.GetNode(ISD.FP_EXTEND, loc, nvt, op1), cc);
				return (dvt == type) ? cmp : dag.GetNode(ISD.TRUNCATE, loc, type, cmp);
			}
			let isSignaling = op.Opcode == ISD.STRICT_FSETCCS;
			// If we have a strict compare with a vXi1 result and the input is 128/256
			// bits we can't use a masked compare unless we have VLX. If we use a wider
			// compare like we do for non-strict, we might trigger spurious exceptions
			// from the upper elements. Instead emit a AVX compare and convert to mask.
			int32 opc = 0;
			if (subtarget.HasAVX512 && (type.Scalar == MVT.i1) && (!isStrict || subtarget.HasVLX || op0.SimpleType.Is512BitVector))
				opc = isStrict ? X86ISD.STRICT_CMPM : X86ISD.CMPM;
			else
			{
				opc = isStrict ? X86ISD.STRICT_CMPP : X86ISD.CMPP;
				// The SSE/AVX packed FP comparison nodes are defined with a
				// floating-point vector result that matches the operand type. This allows
				// them to work with an SSE1 target (integer vector types are not legal).
				type = op0.SimpleType;
			}
			SDValue cmp = default;
			bool isAlwaysSignaling = false;
			var ssecc = TranslateX86FSETCC(cond, ref op0, ref op1, ref isAlwaysSignaling);
			if (!subtarget.HasAVX)
			{
				// TODO: We could use following steps to handle a quiet compare with
				// signaling encodings.
				// 1. Get ordered masks from a quiet ISD::SETO
				// 2. Use the masks to mask potential unordered elements in operand A, B
				// 3. Get the compare results of masked A, B
				// 4. Calculating final result using the mask and result from 3
				// But currently, we just fall back to scalar operations.
				if (isStrict && isAlwaysSignaling && !isSignaling)
					return default;
				// Insert an extra signaling instruction to raise exception.
				if (isStrict && !isAlwaysSignaling && isSignaling)
				{
					let signalCmp = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, dag.GetTargetConstant(1, loc, MVT.i8)));
					// LT_OS
					// FIXME: It seems we need to update the flags of all new strict nodes.
					// Otherwise, mayRaiseFPException in MI will return false due to
					// NoFPExcept = false by default. However, I didn't find it in other
					// patches.
					signalCmp.mNode.mFlags = op.mNode.mFlags;
					chain = signalCmp.GetValue(1);
				}
				// In the two cases not handled by SSE compare predicates (SETUEQ/SETONE),
				// emit two comparisons and a logic op to tie them together.
				if (!CheapX86FSETCCSSE(cond))
				{
					// LLVM predicate is SETUEQ or SETONE.
					int cc0 = 0;
					int cc1 = 0;
					int32 combineOpc = 0;
					if (cond == CondCode.SETUEQ)
					{
						cc0 = 3;
						// UNORD
						cc1 = 0;
						// EQ
						combineOpc = X86ISD.FOR;
					}
					else
					{
						cc0 = 7;
						// ORD
						cc1 = 4;
						// NEQ
						combineOpc = X86ISD.FAND;
					}
					SDValue cmp0 = default;
					SDValue cmp1 = default;
					if (isStrict)
					{
						cmp0 = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, dag.GetTargetConstant((uint64)cc0, loc, MVT.i8)));
						cmp1 = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, dag.GetTargetConstant((uint64)cc1, loc, MVT.i8)));
						chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, cmp0.GetValue(1), cmp1.GetValue(1));
					}
					else
					{
						cmp0 = dag.GetNode(opc, loc, type, op0, op1, dag.GetTargetConstant((uint64)cc0, loc, MVT.i8));
						cmp1 = dag.GetNode(opc, loc, type, op0, op1, dag.GetTargetConstant((uint64)cc1, loc, MVT.i8));
					}
					cmp = dag.GetNode(combineOpc, loc, type, cmp0, cmp1);
				}
				else
				{
					if (isStrict)
					{
						cmp = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8)));
						chain = cmp.GetValue(1);
					}
					else
						cmp = dag.GetNode(opc, loc, type, op0, op1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8));
				}
			}
			else
			{
				// Handle all other FP comparisons here.
				if (isStrict)
				{
					// Make a flip on already signaling CCs before setting bit 4 of AVX CC.
					ssecc |= (isAlwaysSignaling != isSignaling) ? 16 : 0;
					cmp = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, op0, op1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8)));
					chain = cmp.GetValue(1);
				}
				else
					cmp = dag.GetNode(opc, loc, type, op0, op1, dag.GetTargetConstant((uint64)ssecc, loc, MVT.i8));
			}
			if (type.Bits > op.SimpleType.Bits)
			{
				// We emitted a compare with an XMM/YMM result. Finish converting to a
				// mask register using a vptestm.
				let castVT = type.ChangeElementTypeToInteger();
				cmp = dag.GetBitcast(castVT, cmp);
				cmp = dag.GetSetCC(loc, op.SimpleType, cmp, dag.GetConstant(0, loc, castVT), CondCode.SETNE);
			}
			else
			{
				// If this is SSE/AVX CMPP, bitcast the result back to integer to match
				// the result type of SETCC. The bitcast is expected to be optimized
				// away during combining/isel.
				cmp = dag.GetBitcast(op.SimpleType, cmp);
			}
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](cmp, chain), loc);
			return cmp;
		}
		let vtOp0 = op0.SimpleType;
		// The non-AVX512 code below works under the assumption that source and
		// destination types are the same.
		// The result is boolean, but operands are int/float
		if (type.Scalar == MVT.i1)
		{
			// In AVX-512 architecture setcc returns mask with i1 elements,
			// But there is no compare instruction for i8 and i16 elements in KNL.
			return LowerIntVSETCCAVX512(op, loc, dag);
		}
		// Lower using XOP integer comparisons.
		if (type.Is128BitVector && subtarget.HasXOP)
		{
			// Translate compare code to XOP PCOM compare mode.
			int cmpMode = 0;
			switch (cond)
			{
			case CondCode.SETULT, CondCode.SETLT:
				cmpMode = 0x00;
			case CondCode.SETULE, CondCode.SETLE:
				cmpMode = 0x01;
			case CondCode.SETUGT, CondCode.SETGT:
				cmpMode = 0x02;
			case CondCode.SETUGE, CondCode.SETGE:
				cmpMode = 0x03;
			case CondCode.SETEQ:
				cmpMode = 0x04;
			case CondCode.SETNE:
				cmpMode = 0x05;
			// clang-format off
			default:
				Runtime.FatalError("Unexpected SETCC condition");
			// clang-format on
			}
			// Are we comparing unsigned or signed integers?
			int32 opc = cond.IsUnsignedInt ? X86ISD.VPCOMU : X86ISD.VPCOM;
			return dag.GetNode(opc, loc, type, op0, op1, dag.GetTargetConstant((uint64)cmpMode, loc, MVT.i8));
		}
		// (X & Y) != 0 --> (X & Y) == Y iff Y is power-of-2.
		// Revert part of the simplifySetCCWithAnd combine, to avoid an invert.
		if ((cond == CondCode.SETNE) && SDPattern.IsBuildVectorAllZeros(op1.mNode))
		{
			let bc0 = SDPattern.PeekThroughBitcasts(op0);
			if ((bc0.Opcode == ISD.AND) && IsConstantPowerOf2(bc0[1], type.ScalarBits, false))
			{
				cond = CondCode.SETEQ;
				op1 = dag.GetBitcast(type, bc0[1]);
			}
		}
		// ICMP_EQ(AND(X,C),C) -> SRA(SHL(X,CTLZ(C)),BW-1) iff C is power-of-2.
		if ((cond == CondCode.SETEQ) && (op0.Opcode == ISD.AND) && (op0[1] == op1) && op0.HasOneUse)
		{
			let c1 = SDPattern.IsConstOrConstSplat(op1);
			if ((c1 != null) && c1.APIntValue.IsPowerOf2)
			{
				int bitWidth = type.ScalarBits;
				let shiftAmt = c1.APIntValue.CountLeadingZeros();
				var result = op0[0];
				result = dag.GetNode(ISD.SHL, loc, type, result, dag.GetConstant((uint64)shiftAmt, loc, type));
				result = dag.GetNode(ISD.SRA, loc, type, result, dag.GetConstant((uint64)(bitWidth - 1), loc, type));
				return result;
			}
		}
		// Break 256-bit integer vector compare into smaller ones.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVSETCC(type, op0, op1, cond, dag, loc);
		// Break 512-bit integer vector compare into smaller ones.
		// TODO: Try harder to use VPCMPx + VPMOV2x?
		if (type.Is512BitVector)
			return SplitVSETCC(type, op0, op1, cond, dag, loc);
		// If we have a limit constant, try to form PCMPGT (signed cmp) to avoid
		// not-of-PCMPEQ:
		// X != INT_MIN --> X >s INT_MIN
		// X != INT_MAX --> X <s INT_MAX --> INT_MAX >s X
		// +X != 0 --> +X >s 0
		APInt constValue = default;
		if ((cond == CondCode.SETNE) && SDPattern.IsConstantSplatVector(op1.mNode, out constValue))
		{
			if (constValue.IsSignedMin)
				cond = CondCode.SETGT;
			else if (constValue.IsSignedMax)
				cond = CondCode.SETLT;
			else if (constValue.IsZero && dag.SignBitIsZero(op0))
				cond = CondCode.SETGT;
		}
		// If both operands are known non-negative, then an unsigned compare is the
		// same as a signed compare and there's no need to flip signbits.
		// TODO: We could check for more general simplifications here since we're
		// computing known bits.
		let flipSigns = cond.IsUnsignedInt && !(dag.SignBitIsZero(op0) && dag.SignBitIsZero(op1));
		// Special case: Use min/max operations for unsigned compares.
		let tli = dag.mTLI;
		if (cond.IsUnsignedInt && (flipSigns || cond.IsTrueWhenEqual) && tli.IsOperationLegal(ISD.UMIN, type))
		{
			// If we have a constant operand, increment/decrement it and change the
			// condition to avoid an invert.
			if (cond == CondCode.SETUGT)
			{
				// X > C --> X >= (C+1) --> X == umax(X, C+1)
				let ugtOp1 = IncDecVectorConstant(op1, dag, true, false);
				if (ugtOp1.IsValid)
				{
					op1 = ugtOp1;
					cond = CondCode.SETUGE;
				}
			}
			if (cond == CondCode.SETULT)
			{
				// X < C --> X <= (C-1) --> X == umin(X, C-1)
				let ultOp1 = IncDecVectorConstant(op1, dag, false, false);
				if (ultOp1.IsValid)
				{
					op1 = ultOp1;
					cond = CondCode.SETULE;
				}
			}
			var invert = false;
			int32 opc = 0;
			switch (cond)
			{
			case CondCode.SETUGT:
				invert = true;
				fallthrough;
			case CondCode.SETULE:
				opc = ISD.UMIN;
			case CondCode.SETULT:
				invert = true;
				fallthrough;
			case CondCode.SETUGE:
				opc = ISD.UMAX;
			// clang-format off
			default:
				Runtime.FatalError("Unexpected condition code");
			// clang-format on
			}
			var result = dag.GetNode(opc, loc, type, op0, op1);
			result = dag.GetNode(X86ISD.PCMPEQ, loc, type, op0, result);
			// If the logical-not of the result is required, perform that now.
			if (invert)
				result = dag.GetNot(loc, result, type);
			return result;
		}
		// Try to use SUBUS and PCMPEQ.
		if (flipSigns)
		{
			let v = LowerVSETCCWithSUBUS(op0, op1, type, cond, loc, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// We are handling one of the integer comparisons here. Since SSE only has
		// GT and EQ comparisons for integer, swapping operands and multiple
		// operations may be required for some comparisons.
		int32 opc = ((cond == CondCode.SETEQ) || (cond == CondCode.SETNE)) ? X86ISD.PCMPEQ : X86ISD.PCMPGT;
		let swap = (cond == CondCode.SETLT) || (cond == CondCode.SETULT) || (cond == CondCode.SETGE) || (cond == CondCode.SETUGE);
		let invert = (cond == CondCode.SETNE) || ((cond != CondCode.SETEQ) && cond.IsTrueWhenEqual);
		if (swap)
			Swap!(ref op0, ref op1);
		// Check that the operation in question is available (most are plain SSE2,
		// but PCMPGTQ and PCMPEQQ have different requirements).
		if (type == MVT.v2i64)
		{
			if ((opc == X86ISD.PCMPGT) && !subtarget.HasSSE42)
			{
				// Special case for sign bit test. We can use a v4i32 PCMPGT and shuffle
				// the odd elements over the even elements.
				if (!flipSigns && !invert && SDPattern.IsBuildVectorAllZeros(op0.mNode))
				{
					op0 = dag.GetConstant(0, loc, MVT.v4i32);
					op1 = dag.GetBitcast(MVT.v4i32, op1);
					let gt = dag.GetNode(X86ISD.PCMPGT, loc, MVT.v4i32, op0, op1);
					const int32[?] maskHi = .(1, 1, 3, 3);
					let result = dag.GetVectorShuffle(MVT.v4i32, loc, gt, gt, maskHi);
					return dag.GetBitcast(type, result);
				}
				if (!flipSigns && !invert && SDPattern.IsBuildVectorAllOnes(op1.mNode))
				{
					op0 = dag.GetBitcast(MVT.v4i32, op0);
					op1 = dag.GetAllOnesConstant(loc, MVT.v4i32);
					let gt = dag.GetNode(X86ISD.PCMPGT, loc, MVT.v4i32, op0, op1);
					const int32[?] maskHi = .(1, 1, 3, 3);
					let result = dag.GetVectorShuffle(MVT.v4i32, loc, gt, gt, maskHi);
					return dag.GetBitcast(type, result);
				}
				// If the i64 elements are sign-extended enough to be representable as i32
				// then we can compare the lower i32 bits and splat.
				if (!flipSigns && !invert && (dag.ComputeNumSignBits(op0) > 32) && (dag.ComputeNumSignBits(op1) > 32))
				{
					op0 = dag.GetBitcast(MVT.v4i32, op0);
					op1 = dag.GetBitcast(MVT.v4i32, op1);
					let gt = dag.GetNode(X86ISD.PCMPGT, loc, MVT.v4i32, op0, op1);
					const int32[?] maskLo = .(0, 0, 2, 2);
					let result = dag.GetVectorShuffle(MVT.v4i32, loc, gt, gt, maskLo);
					return dag.GetBitcast(type, result);
				}
				// Since SSE has no unsigned integer comparisons, we need to flip the sign
				// bits of the inputs before performing those operations. The lower
				// compare is always unsigned.
				let sb = dag.GetConstant(flipSigns ? 0x8000000080000000 : 0x0000000080000000, loc, MVT.v2i64);
				op0 = dag.GetNode(ISD.XOR, loc, MVT.v2i64, op0, sb);
				op1 = dag.GetNode(ISD.XOR, loc, MVT.v2i64, op1, sb);
				// Cast everything to the right type.
				op0 = dag.GetBitcast(MVT.v4i32, op0);
				op1 = dag.GetBitcast(MVT.v4i32, op1);
				// Emulate PCMPGTQ with (hi1 > hi2) | ((hi1 == hi2) & (lo1 > lo2))
				let gt = dag.GetNode(X86ISD.PCMPGT, loc, MVT.v4i32, op0, op1);
				let eq = dag.GetNode(X86ISD.PCMPEQ, loc, MVT.v4i32, op0, op1);
				// Create masks for only the low parts/high parts of the 64 bit integers.
				const int32[?] maskHi = .(1, 1, 3, 3);
				const int32[?] maskLo = .(0, 0, 2, 2);
				let eqHi = dag.GetVectorShuffle(MVT.v4i32, loc, eq, eq, maskHi);
				let gtLo = dag.GetVectorShuffle(MVT.v4i32, loc, gt, gt, maskLo);
				let gtHi = dag.GetVectorShuffle(MVT.v4i32, loc, gt, gt, maskHi);
				var result = dag.GetNode(ISD.AND, loc, MVT.v4i32, eqHi, gtLo);
				result = dag.GetNode(ISD.OR, loc, MVT.v4i32, result, gtHi);
				if (invert)
					result = dag.GetNot(loc, result, MVT.v4i32);
				return dag.GetBitcast(type, result);
			}
			if ((opc == X86ISD.PCMPEQ) && !subtarget.HasSSE41)
			{
				// If pcmpeqq is missing but pcmpeqd is available synthesize pcmpeqq with
				// pcmpeqd + pshufd + pand.
				// First cast everything to the right type.
				op0 = dag.GetBitcast(MVT.v4i32, op0);
				op1 = dag.GetBitcast(MVT.v4i32, op1);
				// Do the compare.
				var result = dag.GetNode(opc, loc, MVT.v4i32, op0, op1);
				// Make sure the lower and upper halves are both all-ones.
				const int32[?] mask = .(1, 0, 3, 2);
				let shuf = dag.GetVectorShuffle(MVT.v4i32, loc, result, result, mask);
				result = dag.GetNode(ISD.AND, loc, MVT.v4i32, result, shuf);
				if (invert)
					result = dag.GetNot(loc, result, MVT.v4i32);
				return dag.GetBitcast(type, result);
			}
		}
		// Since SSE has no unsigned integer comparisons, we need to flip the sign
		// bits of the inputs before performing those operations.
		if (flipSigns)
		{
			let eltVT = type.Scalar;
			let sm = dag.GetConstant(APInt.SignedMin(eltVT.Bits), loc, type);
			op0 = dag.GetNode(ISD.XOR, loc, type, op0, sm);
			op1 = dag.GetNode(ISD.XOR, loc, type, op1, sm);
		}
		var result = dag.GetNode(opc, loc, type, op0, op1);
		// If the logical-not of the result is required, perform that now.
		if (invert)
			result = dag.GetNot(loc, result, type);
		return result;
	}

	/// Try to select this as a KORTEST+SETCC or KTEST+SETCC if possible.
	static SDValue EmitAVX512Test(SDValue op0, SDValue op1, CondCode cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget, ref SDValue x86cc)
	{
		var op0;
		// Must be a bitcast from vXi1.
		if (op0.Opcode != ISD.BITCAST)
			return default;
		op0 = op0[0];
		let type = op0.SimpleType;
		if (!(subtarget.HasAVX512 && (type == MVT.v16i1)) && !(subtarget.HasDQI && (type == MVT.v8i1)) && !(subtarget.HasBWI &&
			((type == MVT.v32i1) || (type == MVT.v64i1))))
			return default;
		int x86Cond = 0;
		if (SDPattern.IsNullConstant(op1))
			x86Cond = (cc == CondCode.SETEQ) ? X86.COND_E : X86.COND_NE;
		else if (SDPattern.IsAllOnesConstant(op1))
		{
			// C flag is set for all ones.
			x86Cond = (cc == CondCode.SETEQ) ? X86.COND_B : X86.COND_AE;
		}
		else
			return default;
		// If the input is an AND, we can combine it's operands into the KTEST.
		var kTestable = false;
		if (subtarget.HasDQI && ((type == MVT.v8i1) || (type == MVT.v16i1)))
			kTestable = true;
		if (subtarget.HasBWI && ((type == MVT.v32i1) || (type == MVT.v64i1)))
			kTestable = true;
		if (!SDPattern.IsNullConstant(op1))
			kTestable = false;
		if (kTestable && (op0.Opcode == ISD.AND) && op0.HasOneUse)
		{
			let lhs = op0[0];
			let rhs = op0[1];
			x86cc = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
			return dag.GetNode(X86ISD.KTEST, loc, MVT.i32, lhs, rhs);
		}
		// If the input is an OR, we can combine it's operands into the KORTEST.
		var lhs = op0;
		var rhs = op0;
		if ((op0.Opcode == ISD.OR) && op0.HasOneUse)
		{
			lhs = op0[0];
			rhs = op0[1];
		}
		x86cc = dag.GetTargetConstant((uint64)x86Cond, loc, MVT.i8);
		return dag.GetNode(X86ISD.KORTEST, loc, MVT.i32, lhs, rhs);
	}

	/// Emit flags for the given setcc condition and operands. Also returns the
	/// corresponding X86 condition code constant in X86CC.
	SDValue EmitFlagsForSetcc(SDValue op0, SDValue op1, CondCode cc, SDLoc loc, SelectionDAG dag, ref SDValue x86cc)
	{
		var op0;
		var op1;
		// Equality Combines.
		if ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE))
		{
			int x86CondCode = 0;
			// Optimize to BT if possible.
			// Lower (X & (1 << N)) == 0 to BT(X, N).
			// Lower ((X >>u N) & 1) != 0 to BT(X, N).
			// Lower ((X >>s N) & 1) != 0 to BT(X, N).
			if ((op0.Opcode == ISD.AND) && op0.HasOneUse && SDPattern.IsNullConstant(op1))
			{
				let bt = LowerAndToBT(op0, cc, loc, dag, ref x86CondCode);
				if (bt.IsValid)
				{
					x86cc = dag.GetTargetConstant((uint64)x86CondCode, loc, MVT.i8);
					return bt;
				}
			}
			// Try to use PTEST/PMOVMSKB for a tree AND/ORs equality compared with -1/0.
			let cmpZ = MatchVectorAllEqualTest(op0, op1, cc, loc, mSubtarget, dag, ref x86CondCode);
			if (cmpZ.IsValid)
			{
				x86cc = dag.GetTargetConstant((uint64)x86CondCode, loc, MVT.i8);
				return cmpZ;
			}
			// Try to lower using KORTEST or KTEST.
			let test = EmitAVX512Test(op0, op1, cc, loc, dag, mSubtarget, ref x86cc);
			if (test.IsValid)
				return test;
			// Look for X == 0, X == 1, X != 0, or X != 1.  We can simplify some forms
			// of these.
			if (SDPattern.IsOneConstant(op1) || SDPattern.IsNullConstant(op1))
			{
				// If the input is a setcc, then reuse the input setcc or use a new one
				// with the inverted condition.
				if (op0.Opcode == X86ISD.SETCC)
				{
					let invert = (cc == CondCode.SETNE) != SDPattern.IsNullConstant(op1);
					x86cc = op0[0];
					if (invert)
					{
						x86CondCode = (int)op0.GetConstantOperand(0);
						x86CondCode = X86InstrInfo.GetOppositeCondition(x86CondCode);
						x86cc = dag.GetTargetConstant((uint64)x86CondCode, loc, MVT.i8);
					}
					return op0[1];
				}
			}
			// Look for X == INT_MIN or X != INT_MIN. We can use NEG and test for
			// overflow.
			if (SDPattern.IsMinSignedConstant(op1))
			{
				let type = op0.Type;
				if ((type == MVT.i32) || (type == MVT.i64) || op0.mNode.HasOneUse)
				{
					let cmpVTs = dag.GetVTList(type, MVT.i32);
					int condCode = (cc == CondCode.SETEQ) ? X86.COND_O : X86.COND_NO;
					x86cc = dag.GetTargetConstant((uint64)condCode, loc, MVT.i8);
					let neg = dag.GetNode(X86ISD.SUB, loc, cmpVTs, dag.GetConstant(0, loc, type), op0);
					return SDValue(neg.mNode, 1);
				}
			}
			// Try to use the carry flag from the add in place of an separate CMP for:
			// (seteq (add X, -1), -1). Similar for setne.
			if (SDPattern.IsAllOnesConstant(op1) && (op0.Opcode == ISD.ADD) && (op0[1] == op1))
			{
				if (IsProfitableToUseFlagOp(op0))
				{
					let vts = dag.GetVTList(op0.Type, MVT.i32);
					let newValue = dag.GetNode(X86ISD.ADD, loc, vts, op0[0], op0[1]);
					dag.ReplaceAllUsesOfValueWith(SDValue(op0.mNode, 0), newValue);
					x86CondCode = (cc == CondCode.SETEQ) ? X86.COND_AE : X86.COND_B;
					x86cc = dag.GetTargetConstant((uint64)x86CondCode, loc, MVT.i8);
					return SDValue(newValue.mNode, 1);
				}
			}
		}
		let condCode = TranslateX86CC(cc, loc, false, ref op0, ref op1, dag);
		let eflags = EmitCmp(op0, op1, condCode, loc, dag, mSubtarget);
		x86cc = dag.GetTargetConstant((uint64)condCode, loc, MVT.i8);
		return eflags;
	}

	SDValue LowerSETCC(SDValue op, SelectionDAG dag)
	{
		let isStrict = (op.Opcode == ISD.STRICT_FSETCC) || (op.Opcode == ISD.STRICT_FSETCCS);
		let type = op.mNode.GetSimpleType(0);
		if (type.IsVector)
			return LowerVSETCC(op, mSubtarget, dag);
		var chain = isStrict ? op[0] : SDValue();
		var op0 = op[isStrict ? 1 : 0];
		var op1 = op[isStrict ? 2 : 1];
		SDLoc loc = op;
		var cc = ((CondCodeSDNode)(op[isStrict ? 3 : 2]).mNode).mCondition;
		if (IsSoftF16(op0.Type, mSubtarget))
			return default;
		// Handle f128 first, since one possible outcome is a normal integer
		// comparison which gets handled by emitFlagsForSetcc.
		if (op0.Type == MVT.f128)
		{
			SoftenSetCCOperands(dag, MVT.f128, ref op0, ref op1, ref cc, loc, op0, op1, ref chain, op.Opcode == ISD.STRICT_FSETCCS);
			// If softenSetCCOperands returned a scalar, use it.
			if (op1.mNode == null)
			{
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](op0, chain), loc);
				return op0;
			}
		}
		if (op0.SimpleType.IsInteger)
		{
			// Attempt to canonicalize SGT/UGT -> SGE/UGE compares with constant which
			// reduces the number of EFLAGs bit reads (the GE conditions don't read ZF),
			// this may translate to less uops depending on uarch implementation. The
			// equivalent for SLE/ULE -> SLT/ULT isn't likely to happen as we already
			// canonicalize to that CondCode.
			// NOTE: Only do this if incrementing the constant doesn't increase the bit
			// encoding size - so it must either already be a i8 or i32 immediate, or it
			// shrinks down to that. We don't do this for any i64's to avoid additional
			// constant materializations.
			// TODO: Can we move this to TranslateX86CC to handle jumps/branches too?
			if (let op1C = op1.mNode as ConstantSDNode)
			{
				let op1Val = op1C.APIntValue;
				if (!op1Val.IsZero)
				{
					// Ensure the constant+1 doesn't overflow.
					if (((cc == CondCode.SETGT) && !op1Val.IsSignedMax) || ((cc == CondCode.SETUGT) && !op1Val.IsAllOnes))
					{
						let op1ValPlusOne = op1Val + 1;
						if (op1ValPlusOne.IsSignedIntN(32) && (!op1Val.IsSignedIntN(8) || op1ValPlusOne.IsSignedIntN(8)))
						{
							op1 = dag.GetConstant(op1ValPlusOne, loc, op0.Type);
							cc = (cc == CondCode.SETGT) ? CondCode.SETGE : CondCode.SETUGE;
						}
					}
				}
			}
			SDValue x86cc = default;
			let eflags = EmitFlagsForSetcc(op0, op1, cc, loc, dag, ref x86cc);
			let res = dag.GetNode(X86ISD.SETCC, loc, MVT.i8, x86cc, eflags);
			return isStrict ? dag.GetMergeValues(SDValue[?](res, chain), loc) : res;
		}
		if (mSubtarget.HasAVX10_2)
		{
			if ((cc == CondCode.SETOEQ) || (cc == CondCode.SETUNE))
			{
				int newCC = (cc == CondCode.SETOEQ) ? X86.COND_E : X86.COND_NE;
				if (op0.SimpleType != MVT.f80)
				{
					let res = GetSetCC(newCC, dag.GetNode(X86ISD.UCOMX, loc, MVT.i32, op0, op1), loc, dag);
					return isStrict ? dag.GetMergeValues(SDValue[?](res, chain), loc) : res;
				}
			}
		}
		// Handle floating point.
		let condCode = TranslateX86CC(cc, loc, true, ref op0, ref op1, dag);
		if (condCode == X86.COND_INVALID)
			return default;
		SDValue eflags = default;
		if (isStrict)
		{
			let isSignaling = op.Opcode == ISD.STRICT_FSETCCS;
			eflags = dag.GetNode(isSignaling ? X86ISD.STRICT_FCMPS : X86ISD.STRICT_FCMP, loc, EVT[?](MVT.i32, MVT.Other), SDValue[?](chain, op0, op1));
			chain = eflags.GetValue(1);
		}
		else
			eflags = dag.GetNode(X86ISD.FCMP, loc, MVT.i32, op0, op1);
		let x86cc = dag.GetTargetConstant((uint64)condCode, loc, MVT.i8);
		let res = dag.GetNode(X86ISD.SETCC, loc, MVT.i8, x86cc, eflags);
		return isStrict ? dag.GetMergeValues(SDValue[?](res, chain), loc) : res;
	}

	SDValue LowerSETCCCARRY(SDValue op, SelectionDAG dag)
	{
		let lhs = op[0];
		let rhs = op[1];
		var carry = op[2];
		var cond = op[3];
		SDLoc loc = op;
		let cc = TranslateIntegerX86CC(((CondCodeSDNode)cond.mNode).mCondition);
		// Recreate the carry if needed.
		let carryVT = carry.Type;
		carry = dag.GetNode(X86ISD.ADD, loc, dag.GetVTList(carryVT, MVT.i32), carry, dag.GetAllOnesConstant(loc, carryVT));
		let vts = dag.GetVTList(lhs.Type, MVT.i32);
		let cmp = dag.GetNode(X86ISD.SBB, loc, vts, lhs, rhs, carry.GetValue(1));
		return GetSetCC(cc, cmp.GetValue(1), loc, dag);
	}

	/// This function returns three things: the arithmetic computation itself
	/// (Value), an EFLAGS result (Overflow), and a condition code (Cond).  The
	/// flag and the condition code define the case in which the arithmetic
	/// computation overflows.
	static (SDValue, SDValue) GetX86XALUOOp(ref int cond, SDValue op, SelectionDAG dag)
	{
		SDValue value = default;
		SDValue overflow = default;
		let lhs = op[0];
		let rhs = op[1];
		int32 baseOp = 0;
		SDLoc loc = op;
		switch (op.Opcode)
		{
		case ISD.SADDO:
			baseOp = X86ISD.ADD;
			cond = X86.COND_O;
		case ISD.UADDO:
			baseOp = X86ISD.ADD;
			cond = SDPattern.IsOneConstant(rhs) ? X86.COND_E : X86.COND_B;
		case ISD.SSUBO:
			baseOp = X86ISD.SUB;
			cond = X86.COND_O;
		case ISD.USUBO:
			baseOp = X86ISD.SUB;
			cond = X86.COND_B;
		case ISD.SMULO:
			baseOp = X86ISD.SMUL;
			cond = X86.COND_O;
		case ISD.UMULO:
			baseOp = X86ISD.UMUL;
			cond = X86.COND_O;
		default:
			Runtime.FatalError("Unknown ovf instruction!");
		}
		if (baseOp != 0)
		{
			// Also sets EFLAGS.
			let vts = dag.GetVTList(op.Type, MVT.i32);
			value = dag.GetNode(baseOp, loc, vts, lhs, rhs);
			overflow = value.GetValue(1);
		}
		return (value, overflow);
	}

	static SDValue LowerXALUO(SDValue op, SelectionDAG dag)
	{
		// Lower the "add/sub/mul with overflow" instruction into a regular ins plus
		// a "setcc" instruction that checks the overflow flag. The "brcond" lowering
		// looks for this combo and may remove the "setcc" instruction if the "setcc"
		// has only one use.
		SDLoc loc = op;
		int cond = 0;
		SDValue value = default;
		SDValue overflow = default;
		(value, overflow) = GetX86XALUOOp(ref cond, op, dag);
		let setCC = GetSetCC(cond, overflow, loc, dag);
		return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, value, setCC);
	}
}
