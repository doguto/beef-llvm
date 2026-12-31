// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of bitcasts and reductions)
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
	static int32 GetAltBitOpcode(int32 opcode)
	{
		switch (opcode)
		{
		// clang-format off
		case ISD.AND:
			return X86ISD.FAND;
		case ISD.OR:
			return X86ISD.FOR;
		case ISD.XOR:
			return X86ISD.FXOR;
		case X86ISD.ANDNP:
			return X86ISD.FANDN;
		// clang-format on
		}
		Runtime.FatalError("Unknown bitwise opcode");
	}

	/// Helper to adjust v4i32 MOVMSK expansion to work with SSE1-only targets.
	static SDValue AdjustBitcastSrcVectorSSE1(SelectionDAG dag, SDValue src, SDLoc loc)
	{
		let srcVT = src.Type;
		if (srcVT != MVT.v4i1)
			return default;
		switch (src.Opcode)
		{
		case ISD.SETCC:
			if ((src[0].Type == MVT.v4i32) && SDPattern.IsBuildVectorAllZeros(src[1].mNode) && (((CondCodeSDNode)src[2].mNode).mCondition == CondCode.SETLT))
			{
				let op0 = src[0];
				if (SDPattern.IsNormalLoad(op0.mNode))
					return dag.GetBitcast(MVT.v4f32, op0);
				if ((op0.Opcode == ISD.BITCAST) && (op0[0].Type == MVT.v4f32))
					return op0[0];
			}
		case ISD.AND, ISD.XOR, ISD.OR:
			let op0 = AdjustBitcastSrcVectorSSE1(dag, src[0], loc);
			let op1 = AdjustBitcastSrcVectorSSE1(dag, src[1], loc);
			if (op0.IsValid && op1.IsValid)
				return dag.GetNode(GetAltBitOpcode(src.Opcode), loc, MVT.v4f32, op0, op1);
		}
		return default;
	}

	/// Helper to push sign extension of vXi1 SETCC result through bitops.
	static SDValue SignExtendBitcastSrcVector(SelectionDAG dag, EVT sExtVT, SDValue src, SDLoc loc)
	{
		switch (src.Opcode)
		{
		case ISD.SETCC, ISD.FREEZE, ISD.TRUNCATE, ISD.BUILD_VECTOR:
			return dag.GetNode(ISD.SIGN_EXTEND, loc, sExtVT, src);
		case ISD.AND, ISD.XOR, ISD.OR:
			return dag.GetNode(src.Opcode, loc, sExtVT, SignExtendBitcastSrcVector(dag, sExtVT, src[0], loc), SignExtendBitcastSrcVector(dag, sExtVT, src[1], loc));
		case ISD.SELECT, ISD.VSELECT:
			return dag.GetSelect(loc, sExtVT, src[0], SignExtendBitcastSrcVector(dag, sExtVT, src[1], loc), SignExtendBitcastSrcVector(dag, sExtVT, src[2], loc));
		}
		Runtime.FatalError("Unexpected node type for vXi1 sign extension");
	}

	/// Try to match patterns such as
	/// (i16 bitcast (v16i1 x))
	/// ->
	/// (i16 movmsk (16i8 sext (v16i1 x)))
	/// before the illegal vector is scalarized on subtargets that don't have legal
	/// vxi1 types.
	static SDValue CombineBitcastvxi1(SelectionDAG dag, EVT type, SDValue src, SDLoc loc, X86Subtarget subtarget)
	{
		let srcVT = src.Type;
		if (subtarget.UseSoftFloat || !srcVT.IsSimple || (srcVT.Scalar != MVT.i1))
			return default;
		// Recognize the IR pattern for the movmsk intrinsic under SSE1 before type
		// legalization destroys the v4i32 type.
		if (subtarget.HasSSE1 && !subtarget.HasSSE2)
		{
			var v = AdjustBitcastSrcVectorSSE1(dag, src, loc);
			if (v.IsValid)
			{
				v = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, dag.GetBitcast(MVT.v4f32, v));
				return dag.GetZExtOrTrunc(v, loc, type);
			}
		}
		// If the input is a truncate from v16i8 or v32i8 go ahead and use a
		// movmskb even with avx512. This will be better than truncating to vXi1 and
		// using a kmov. This can especially help KNL if the input is a v16i8/v32i8
		// vpcmpeqb/vpcmpgtb.
		var preferMovMsk = (src.Opcode == ISD.TRUNCATE) && src.HasOneUse &&
			((src[0].Type == MVT.v16i8) || (src[0].Type == MVT.v32i8) || (src[0].Type == MVT.v64i8));
		// Prefer movmsk for AVX512 for (bitcast (setlt X, 0)) which can be handled
		// directly with vpmovmskb/vmovmskps/vmovmskpd.
		if ((src.Opcode == ISD.SETCC) && src.HasOneUse && (((CondCodeSDNode)src[2].mNode).mCondition == CondCode.SETLT) &&
			SDPattern.IsBuildVectorAllZeros(src[1].mNode))
		{
			let cmpVT = src[0].Type;
			let eltVT = cmpVT.Scalar;
			if ((cmpVT.Bits <= 256) && ((eltVT == MVT.i8) || (eltVT == MVT.i32) || (eltVT == MVT.i64)))
				preferMovMsk = true;
		}
		// With AVX512 vxi1 types are legal and we prefer using k-regs.
		// MOVMSK is supported in SSE2 or later.
		if (!subtarget.HasSSE2 || (subtarget.HasAVX512 && !preferMovMsk))
			return default;
		// If the upper ops of a concatenation are undef, then try to bitcast the
		// lower op and extend.
		let subSrcOps = scope List<SDValue>();
		if (CollectConcatOps(src.mNode, subSrcOps, dag) && (subSrcOps.Count >= 2))
		{
			let lowerOp = subSrcOps[0];
			let upperOps = ((Span<SDValue>)subSrcOps).Slice(1);
			if ((lowerOp.Opcode == ISD.SETCC) && AllOf(upperOps, scope (op) => op.IsUndef))
			{
				let subVT = EVT.Integer(lowerOp.Type.Count);
				let v = CombineBitcastvxi1(dag, subVT, lowerOp, loc, subtarget);
				if (v.IsValid)
				{
					let intVT = EVT.Integer(type.Bits);
					return dag.GetBitcast(type, dag.GetNode(ISD.ANY_EXTEND, loc, intVT, v));
				}
			}
		}
		// There are MOVMSK flavors for types v16i8, v32i8, v4f32, v8f32, v4f64 and
		// v8f64. So all legal 128-bit and 256-bit vectors are covered except for
		// v8i16 and v16i16.
		// For these two cases, we can shuffle the upper element bytes to a
		// consecutive sequence at the start of the vector and treat the results as
		// v16i8 or v32i8, and for v16i8 this is the preferable solution. However,
		// for v16i16 this is not the case, because the shuffle is expensive, so we
		// avoid sign-extending to this type entirely.
		// For example, t0 := (v8i16 sext(v8i1 x)) needs to be shuffled as:
		// (v16i8 shuffle <0,2,4,6,8,10,12,14,u,u,...,u> (v16i8 bitcast t0), undef)
		MVT sExtVT = default;
		var propagateSExt = false;
		switch (srcVT.Simple)
		{
		case MVT.v2i1:
			sExtVT = MVT.v2i64;
		case MVT.v4i1:
			sExtVT = MVT.v4i32;
			// For cases such as (i4 bitcast (v4i1 setcc v4i64 v1, v2))
			// sign-extend to a 256-bit operation to avoid truncation.
			if (subtarget.HasAVX && CheckBitcastSrcVectorSize(src, 256, subtarget.HasAVX2, 0))
			{
				sExtVT = MVT.v4i64;
				propagateSExt = true;
			}
		case MVT.v8i1:
			sExtVT = MVT.v8i16;
			// For cases such as (i8 bitcast (v8i1 setcc v8i32 v1, v2)),
			// sign-extend to a 256-bit operation to match the compare.
			// If the setcc operand is 128-bit, prefer sign-extending to 128-bit over
			// 256-bit because the shuffle is cheaper than sign extending the result of
			// the compare.
			if (subtarget.HasAVX && (CheckBitcastSrcVectorSize(src, 256, true, 0) || CheckBitcastSrcVectorSize(src, 512, true, 0)))
			{
				sExtVT = MVT.v8i32;
				propagateSExt = true;
			}
		case MVT.v16i1:
			sExtVT = MVT.v16i8;
			// For the case (i16 bitcast (v16i1 setcc v16i16 v1, v2)),
			// it is not profitable to sign-extend to 256-bit because this will
			// require an extra cross-lane shuffle which is more expensive than
			// truncating the result of the compare to 128-bits.
		case MVT.v32i1:
			sExtVT = MVT.v32i8;
		case MVT.v64i1:
			if (subtarget.HasAVX512)
			{
				if (subtarget.HasBWI)
					return default;
				sExtVT = MVT.v64i8;
				break;
			}
			// Split if this is a <64 x i8> comparison result.
			if (CheckBitcastSrcVectorSize(src, 512, false, 0))
			{
				sExtVT = MVT.v64i8;
				break;
			}
			return default;
		default:
			return default;
		}
		var v = propagateSExt ? SignExtendBitcastSrcVector(dag, sExtVT, src, loc) : dag.GetNode(ISD.SIGN_EXTEND, loc, sExtVT, src);
		if ((sExtVT == MVT.v16i8) || (sExtVT == MVT.v32i8) || (sExtVT == MVT.v64i8))
			v = GetPMOVMSKB(loc, v, dag, subtarget);
		else
		{
			if (sExtVT == MVT.v8i16)
			{
				v = WidenSubVector(v, false, subtarget, dag, loc, 256);
				v = dag.GetNode(ISD.TRUNCATE, loc, MVT.v16i8, v);
			}
			v = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, v);
		}
		let intVT = EVT.Integer(srcVT.Count);
		v = dag.GetZExtOrTrunc(v, loc, intVT);
		return dag.GetBitcast(type, v);
	}

	/// Convert a vXi1 constant build vector to the same width scalar integer.
	static SDValue CombinevXi1ConstantToInteger(SDValue op, SelectionDAG dag)
	{
		let srcVT = op.Type;
		var imm = APInt(srcVT.Count, 0);
		let e = op.NumOperands;
		for (int idx = 0; idx < e; ++idx)
		{
			let inValue = op[idx];
			if (!inValue.IsUndef && ((inValue.mNode.AsZExtValue & 0x1) != 0))
				imm.SetBit(idx);
		}
		let intVT = EVT.Integer(imm.Width);
		return dag.GetConstant(imm, op, intVT);
	}

	static SDValue CombineCastedMaskArithmetic(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (!dci.IsBeforeLegalizeOps)
			return default;
		// Only do this if we have k-registers.
		if (!subtarget.HasAVX512)
			return default;
		let dstVT = n.GetType(0);
		let op = n[0];
		let srcVT = op.Type;
		// Make sure we have a bitcast between mask registers and a scalar type.
		if (!(srcVT.IsVector && (srcVT.Scalar == MVT.i1) && dstVT.IsScalarInteger) && !(dstVT.IsVector && (dstVT.Scalar == MVT.i1) && srcVT.IsScalarInteger))
			return default;
		SDValue lhs = default;
		SDValue rhs = default;
		// Look for logic ops.
		if (!SDMatch(op, m_OneUse(m_BitwiseLogic(m_Value(ref lhs), m_Value(ref rhs)))))
			return default;
		// If either operand was bitcast from DstVT, then perform logic with DstVT (at
		// least one of the getBitcast() will fold away).
		if (SDMatch(lhs, m_OneUse(m_BitCast(m_SpecificVT(dstVT)))) || SDMatch(rhs, m_OneUse(m_BitCast(m_SpecificVT(dstVT)))))
			return dag.GetNode(op.Opcode, n, dstVT, dag.GetBitcast(dstVT, lhs), dag.GetBitcast(dstVT, rhs));
		// If the RHS is a vXi1 build vector, this is a good reason to flip too.
		// Most of these have to move a constant from the scalar domain anyway.
		if (SDPattern.IsBuildVectorOfConstants(rhs.mNode))
		{
			rhs = CombinevXi1ConstantToInteger(rhs, dag);
			return dag.GetNode(op.Opcode, n, dstVT, dag.GetBitcast(dstVT, lhs), rhs);
		}
		return default;
	}

	static SDValue CreateMMXBuildVector(BuildVectorSDNode bv, SelectionDAG dag, X86Subtarget subtarget)
	{
		SDLoc loc = bv;
		let numElts = bv.NumOperands;
		var splat = bv.GetSplatValue();
		// Build MMX element from integer GPR or SSE float values.
		SDValue CreateMMXElement(SDValue v)
		{
			var v;
			if (v.IsUndef)
				return dag.GetUndef(MVT.x86mmx);
			if (v.Type.IsFloatingPoint)
			{
				if (subtarget.HasSSE1 && !(v.mNode is ConstantFPSDNode))
				{
					v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, v);
					v = dag.GetBitcast(MVT.v2i64, v);
					return dag.GetNode(X86ISD.MOVDQ2Q, loc, MVT.x86mmx, v);
				}
				v = dag.GetBitcast(MVT.i32, v);
			}
			else
				v = dag.GetAnyExtOrTrunc(v, loc, MVT.i32);
			return dag.GetNode(X86ISD.MMX_MOVW2D, loc, MVT.x86mmx, v);
		}
		// Convert build vector ops to MMX data in the bottom elements.
		let ops = scope List<SDValue>();
		let tli = dag.mTLI;
		// Broadcast - use (PUNPCKL+)PSHUFW to broadcast single element.
		if (splat.IsValid)
		{
			if (splat.IsUndef)
				return dag.GetUndef(MVT.x86mmx);
			splat = CreateMMXElement(splat);
			if (subtarget.HasSSE1)
			{
				// Unpack v8i8 to splat i8 elements to lowest 16-bits.
				if (numElts == 8)
				{
					splat = dag.GetNode(ISD.INTRINSIC_WO_CHAIN, loc, MVT.x86mmx, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.mmx.punpcklbw"), loc, tli.GetPointerTy(dag.mDataLayout)),
						splat, splat);
				}
				// Use PSHUFW to repeat 16-bit elements.
				int shufMask = (numElts > 2) ? 0 : 0x44;
				return dag.GetNode(ISD.INTRINSIC_WO_CHAIN, loc, MVT.x86mmx, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.sse.pshuf.w"), loc, tli.GetPointerTy(dag.mDataLayout)),
					splat, dag.GetTargetConstant((uint64)shufMask, loc, MVT.i8));
			}
			ops.Resize(ops.Count + (numElts), (.)(splat));
		}
		else
		{
			for (int i = 0; i != numElts; ++i)
				ops.Add(CreateMMXElement(bv[i]));
		}
		// Use tree of PUNPCKLs to build up general MMX vector.
		while (ops.Count > 1)
		{
			let numOps = ops.Count;
			let intrinOp = (numOps == 2) ? "llvm.x86.mmx.punpckldq" : ((numOps == 4) ? "llvm.x86.mmx.punpcklwd" : "llvm.x86.mmx.punpcklbw");
			let intrin = dag.GetTargetConstant(IntrinsicNumber(intrinOp), loc, tli.GetPointerTy(dag.mDataLayout));
			for (int i = 0; i != numOps; i += 2)
				ops[i / 2] = dag.GetNode(ISD.INTRINSIC_WO_CHAIN, loc, MVT.x86mmx, intrin, ops[i], ops[i + 1]);
			ops.Resize((numOps / 2));
		}
		return ops[0];
	}

	/// Recursive function that attempts to find if a bool vector node was originally
	/// a vector/float/double that got truncated/extended/bitcast to/from a scalar
	/// integer. If so, replace the scalar ops with bool vector equivalents back down
	/// the chain.
	static SDValue CombineBitcastToBoolVector(EVT type, SDValue v, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget, int depth = 0)
	{
		var v;
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		// Limit search depth.
		let tli = dag.mTLI;
		int32 opc = v.Opcode;
		switch (opc)
		{
		case ISD.BITCAST:
			// Bitcast from a vector/float/double, we can cheaply bitcast to VT.
			let src = v[0];
			let srcVT = src.Type;
			if (srcVT.IsVector || srcVT.IsFloatingPoint)
				return dag.GetBitcast(type, src);
		case ISD.Constant:
			let c = (ConstantSDNode)v.mNode;
			if (c.IsZero)
				return dag.GetConstant(0, loc, type);
			if (c.IsAllOnes)
				return dag.GetAllOnesConstant(loc, type);
		case ISD.TRUNCATE:
			// If we find a suitable source, a truncated scalar becomes a subvector.
			let src = v[0];
			let newSrcVT = EVT.Vector(MVT.i1, src.Bits);
			if (tli.IsTypeLegal(newSrcVT))
			{
				let n0 = CombineBitcastToBoolVector(newSrcVT, src, loc, dag, subtarget, depth + 1);
				if (n0.IsValid)
					return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, n0, dag.GetVectorIdxConstant(0, loc));
			}
		case ISD.ANY_EXTEND, ISD.ZERO_EXTEND:
			// If we find a suitable source, an extended scalar becomes a subvector.
			let src = v[0];
			let newSrcVT = EVT.Vector(MVT.i1, src.ScalarBits);
			if (tli.IsTypeLegal(newSrcVT))
			{
				let n0 = CombineBitcastToBoolVector(newSrcVT, src, loc, dag, subtarget, depth + 1);
				if (n0.IsValid)
				{
					return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, (opc == ISD.ANY_EXTEND) ?
						dag.GetUndef(type) : dag.GetConstant(0, loc, type), n0, dag.GetVectorIdxConstant(0, loc));
				}
			}
		case ISD.OR, ISD.XOR:
			// If we find suitable sources, we can just move the op to the vector
			// domain.
			let n0 = CombineBitcastToBoolVector(type, v[0], loc, dag, subtarget, depth + 1);
			if (n0.IsValid)
			{
				let n1 = CombineBitcastToBoolVector(type, v[1], loc, dag, subtarget, depth + 1);
				if (n1.IsValid)
					return dag.GetNode(opc, loc, type, n0, n1);
			}
		case ISD.SHL:
			// If we find a suitable source, a SHL becomes a KSHIFTL.
			let src0 = v[0];
			if (((type == MVT.v8i1) && !subtarget.HasDQI) || (((type == MVT.v32i1) || (type == MVT.v64i1)) && !subtarget.HasBWI))
				break;
			if (let amt = v[1].mNode as ConstantSDNode)
			{
				let n0 = CombineBitcastToBoolVector(type, src0, loc, dag, subtarget, depth + 1);
				if (n0.IsValid)
					return dag.GetNode(X86ISD.KSHIFTL, loc, type, n0, dag.GetTargetConstant(amt.ZExtValue, loc, MVT.i8));
			}
		}
		// Does the inner bitcast already exist?
		if (depth > 0)
		{
			let alt = dag.GetNodeIfExists(ISD.BITCAST, dag.GetVTList(type), SDValue[?](v));
			if (alt != null)
				return SDValue(alt, 0);
		}
		return default;
	}

	static SDValue CombineBitcast(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		var n0 = n[0];
		let type = n.GetType(0);
		var srcVT = n0.Type;
		let tli = dag.mTLI;
		// Try to match patterns such as
		// (i16 bitcast (v16i1 x))
		// ->
		// (i16 movmsk (16i8 sext (v16i1 x)))
		// before the setcc result is scalarized on subtargets that don't have legal
		// vxi1 types.
		if (dci.IsBeforeLegalize)
		{
			SDLoc loc = n;
			let v = CombineBitcastvxi1(dag, type, n0, loc, subtarget);
			if (v.IsValid)
				return v;
			// If this is a bitcast between a MVT::v4i1/v2i1 and an illegal integer
			// type, widen both sides to avoid a trip through memory.
			if (((type == MVT.v4i1) || (type == MVT.v2i1)) && srcVT.IsScalarInteger && subtarget.HasAVX512)
			{
				n0 = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i8, n0);
				n0 = dag.GetBitcast(MVT.v8i1, n0);
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, n0, dag.GetVectorIdxConstant(0, loc));
			}
			// If this is a bitcast between a MVT::v4i1/v2i1 and an illegal integer
			// type, widen both sides to avoid a trip through memory.
			if (((srcVT == MVT.v4i1) || (srcVT == MVT.v2i1)) && type.IsScalarInteger && subtarget.HasAVX512)
			{
				// Use zeros for the widening if we already have some zeroes. This can
				// allow SimplifyDemandedBits to remove scalar ANDs that may be down
				// stream of this.
				// FIXME: It might make sense to detect a concat_vectors with a mix of
				// zeroes and undef and turn it into insert_subvector for i1 vectors as
				// a separate combine. What we can't do is canonicalize the operands of
				// such a concat or we'll get into a loop with SimplifyDemandedBits.
				if (n0.Opcode == ISD.CONCAT_VECTORS)
				{
					let lastOp = n0[n0.NumOperands - 1];
					if (SDPattern.IsBuildVectorAllZeros(lastOp.mNode))
					{
						srcVT = lastOp.Type;
						int numConcats = 8 / srcVT.Count;
						let ops = scope List<SDValue>(n0.mNode.Operands);
						ops.Resize(numConcats, dag.GetConstant(0, loc, srcVT));
						n0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i1, ops);
						n0 = dag.GetBitcast(MVT.i8, n0);
						return dag.GetNode(ISD.TRUNCATE, loc, type, n0);
					}
				}
				int numConcats = 8 / srcVT.Count;
				let ops = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(srcVT));
				ops[0] = n0;
				n0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i1, ops);
				n0 = dag.GetBitcast(MVT.i8, n0);
				return dag.GetNode(ISD.TRUNCATE, loc, type, n0);
			}
		}
		else if (dci.IsAfterLegalizeDAG)
		{
			// If we're bitcasting from iX to vXi1, see if the integer originally
			// began as a vXi1 and whether we can remove the bitcast entirely.
			if (type.IsVector && (type.Scalar == MVT.i1) && srcVT.IsScalarInteger && tli.IsTypeLegal(type))
			{
				let v = CombineBitcastToBoolVector(type, n0, n, dag, subtarget);
				if (v.IsValid)
					return v;
			}
		}
		// Look for (i8 (bitcast (v8i1 (extract_subvector (v16i1 X), 0)))) and
		// replace with (i8 (trunc (i16 (bitcast (v16i1 X))))). This can occur
		// due to insert_subvector legalization on KNL. By promoting the copy to i16
		// we can help with known bits propagation from the vXi1 domain to the
		// scalar domain.
		if ((type == MVT.i8) && (srcVT == MVT.v8i1) && subtarget.HasAVX512 && !subtarget.HasDQI && (n0.Opcode == ISD.EXTRACT_SUBVECTOR) &&
			(n0[0].Type == MVT.v16i1) && SDPattern.IsNullConstant(n0[1]))
			return dag.GetNode(ISD.TRUNCATE, n, type, dag.GetBitcast(MVT.i16, n0[0]));
		// Canonicalize (bitcast (vbroadcast_load)) so that the output of the bitcast
		// and the vbroadcast_load are both integer or both fp. In some cases this
		// will remove the bitcast entirely.
		if ((n0.Opcode == X86ISD.VBROADCAST_LOAD) && n0.HasOneUse && (type.IsFloatingPoint != srcVT.IsFloatingPoint) && type.IsVector)
		{
			let bCast = (MemIntrinsicSDNode)n0.mNode;
			int srcVTSize = srcVT.ScalarBits;
			int memSize = bCast.mMemoryVT.ScalarBits;
			// Don't swap i8/i16 since don't have fp types that size.
			if (memSize >= 32)
			{
				let memVT = type.IsFloatingPoint ? MVT.FloatingPoint(memSize) : MVT.Integer(memSize);
				var loadVT = type.IsFloatingPoint ? MVT.FloatingPoint(srcVTSize) : MVT.Integer(srcVTSize);
				loadVT = MVT.Vector(loadVT, srcVT.Count);
				let tys = dag.GetVTList(loadVT, MVT.Other);
				SDValue[?] ops = .(bCast.Chain, bCast.BasePtr);
				let resNode = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, n, tys, ops, memVT, bCast.mMMO);
				dag.ReplaceAllUsesOfValueWith(SDValue(bCast, 1), resNode.GetValue(1));
				return dag.GetBitcast(type, resNode);
			}
		}
		// Attempt to peek through f16 bitcasted extractions hidden by truncation.
		if ((type == MVT.f16) && (srcVT == MVT.i16))
		{
			let src = SDPattern.PeekThroughTruncates(n0);
			if ((src.Opcode == ISD.EXTRACT_VECTOR_ELT) && (src[0].Bits == 128) && SDPattern.IsNullConstant(src[1]))
			{
				SDLoc loc = n;
				return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, dag.GetBitcast(MVT.v8f16, src[0]), dag.GetVectorIdxConstant(0, loc));
			}
		}
		// Since MMX types are special and don't usually play with other vector types,
		// it's better to handle them early to be sure we emit efficient code by
		// avoiding store-load conversions.
		if (type == MVT.x86mmx)
		{
			// Detect MMX constant vectors.
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (GetTargetConstantBitsFromNode(n0, 64, ref undefElts, eltBits, true, true))
			{
				SDLoc loc = n0;
				// Handle zero-extension of i32 with MOVD.
				if (eltBits[0].CountLeadingZeros() >= 32)
					return dag.GetNode(X86ISD.MMX_MOVW2D, loc, type, dag.GetConstant(eltBits[0].Trunc(32), loc, MVT.i32));
				// Else, bitcast to a double.
				// TODO - investigate supporting sext 32-bit immediates on x86_64.
				let f64 = APFloat(FloatKind.Double, eltBits[0]);
				return dag.GetBitcast(type, dag.GetConstantFP(f64, loc, MVT.f64));
			}
			// Detect bitcasts to x86mmx low word.
			if ((n0.Opcode == ISD.BUILD_VECTOR) && ((srcVT == MVT.v2i32) || (srcVT == MVT.v4i16) || (srcVT == MVT.v8i8)) && (n0[0].Type == srcVT.Scalar))
			{
				var lowUndef = true;
				var allUndefOrZero = true;
				let e = srcVT.Count;
				for (int i = 1; i != e; ++i)
				{
					let op = n0[i];
					lowUndef &= op.IsUndef || (i >= (e / 2));
					allUndefOrZero &= SDPattern.IsNullConstantOrUndef(op);
				}
				if (allUndefOrZero)
				{
					var n00 = n0[0];
					SDLoc loc = n00;
					n00 = lowUndef ? dag.GetAnyExtOrTrunc(n00, loc, MVT.i32) : dag.GetZExtOrTrunc(n00, loc, MVT.i32);
					return dag.GetNode(X86ISD.MMX_MOVW2D, loc, type, n00);
				}
			}
			// Detect bitcasts of 64-bit build vectors and convert to a
			// MMX UNPCK/PSHUFW which takes MMX type inputs with the value in the
			// lowest element.
			if ((n0.Opcode == ISD.BUILD_VECTOR) && ((srcVT == MVT.v2f32) || (srcVT == MVT.v2i32) || (srcVT == MVT.v4i16) || (srcVT == MVT.v8i8)))
				return CreateMMXBuildVector((BuildVectorSDNode)n0.mNode, dag, subtarget);
			// Detect bitcasts between element or subvector extraction to x86mmx.
			if (((n0.Opcode == ISD.EXTRACT_VECTOR_ELT) || (n0.Opcode == ISD.EXTRACT_SUBVECTOR)) && SDPattern.IsNullConstant(n0[1]))
			{
				let n00 = n0[0];
				if (n00.Type.Is128BitVector)
					return dag.GetNode(X86ISD.MOVDQ2Q, n00, type, dag.GetBitcast(MVT.v2i64, n00));
			}
			// Detect bitcasts from FP_TO_SINT to x86mmx.
			if ((srcVT == MVT.v2i32) && (n0.Opcode == ISD.FP_TO_SINT))
			{
				SDLoc loc = n0;
				let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, n0, dag.GetUndef(MVT.v2i32));
				return dag.GetNode(X86ISD.MOVDQ2Q, loc, type, dag.GetBitcast(MVT.v2i64, res));
			}
		}
		// Try to remove a bitcast of constant vXi1 vector. We have to legalize
		// most of these to scalar anyway.
		if (subtarget.HasAVX512 && type.IsScalarInteger && srcVT.IsVector && (srcVT.Scalar == MVT.i1) && SDPattern.IsBuildVectorOfConstants(n0.mNode))
			return CombinevXi1ConstantToInteger(n0, dag);
		if (subtarget.HasAVX512 && srcVT.IsScalarInteger && type.IsVector && (type.Scalar == MVT.i1))
		{
			if (let c = n0.mNode as ConstantSDNode)
			{
				if (c.IsAllOnes)
					return dag.GetConstant(1, n0, type);
				if (c.IsZero)
					return dag.GetConstant(0, n0, type);
			}
		}
		// Look for MOVMSK that is maybe truncated and then bitcasted to vXi1.
		// Turn it into a sign bit compare that produces a k-register. This avoids
		// a trip through a GPR.
		if (subtarget.HasAVX512 && srcVT.IsScalarInteger && type.IsVector && (type.Scalar == MVT.i1) && MathExtras.IsPowerOf2((uint32)type.Count))
		{
			let numElts = type.Count;
			var src = n0;
			// Peek through truncate.
			if ((n0.Opcode == ISD.TRUNCATE) && n0.HasOneUse)
				src = n0[0];
			if ((src.Opcode == X86ISD.MOVMSK) && src.HasOneUse)
			{
				var movmskIn = src[0];
				let movmskVT = movmskIn.SimpleType;
				let movMskElts = movmskVT.Count;
				// We allow extra bits of the movmsk to be used since they are known zero.
				// We can't convert a VPMOVMSKB without avx512bw.
				if ((movMskElts <= numElts) && (subtarget.HasBWI || (movmskVT.Scalar != MVT.i8)))
				{
					let intVT = EVT(movmskVT).ChangeVectorElementTypeToInteger().Simple;
					movmskIn = dag.GetBitcast(intVT, movmskIn);
					SDLoc loc = n;
					let cmpVT = MVT.Vector(MVT.i1, movMskElts);
					let cmp = dag.GetSetCC(loc, cmpVT, movmskIn, dag.GetConstant(0, loc, intVT), CondCode.SETLT);
					if (cmpVT == type)
						return cmp;
					// Pad with zeroes up to original VT to replace the zeroes that were
					// being used from the MOVMSK.
					int numConcats = numElts / movMskElts;
					let ops = scope List<SDValue>()..Resize(numConcats, dag.GetConstant(0, loc, cmpVT));
					ops[0] = cmp;
					return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, ops);
				}
			}
		}
		// Try to remove bitcasts from input and output of mask arithmetic to
		// remove GPR<->K-register crossings.
		let v = CombineCastedMaskArithmetic(n, dag, dci, subtarget);
		if (v.IsValid)
			return v;
		// bitcast(v1Ty insert_vector_elt(X, Y, 0)) --> Y
		if ((n0.Opcode == ISD.INSERT_VECTOR_ELT) && (srcVT.Scalar == type) && (srcVT.Count == 1))
			return n0[1];
		// Convert a bitcasted integer logic operation that has one bitcasted
		// floating-point operand into a floating-point logic operation. This may
		// create a load of a constant, but that is cheaper than materializing the
		// constant in an integer register and transferring it to an SSE register or
		// transferring the SSE operand to integer register and back.
		int32 fpOpcode = 0;
		switch (n0.Opcode)
		{
		// clang-format off
		case ISD.AND:
			fpOpcode = X86ISD.FAND;
		case ISD.OR:
			fpOpcode = X86ISD.FOR;
		case ISD.XOR:
			fpOpcode = X86ISD.FXOR;
		default:
			return default;
		// clang-format on
		}
		// Check if we have a bitcast from another integer type as well.
		if (!((subtarget.HasSSE1 && (type == MVT.f32)) || (subtarget.HasSSE2 && (type == MVT.f64)) || (subtarget.HasFP16 &&
			(type == MVT.f16)) || (subtarget.HasSSE2 && type.IsInteger && type.IsVector && tli.IsTypeLegal(type))))
			return default;
		let logicOp0 = n0[0];
		let logicOp1 = n0[1];
		SDLoc dl0 = n0;
		// bitcast(logic(bitcast(X), Y)) --> logic'(X, bitcast(Y))
		if (n0.HasOneUse && (logicOp0.Opcode == ISD.BITCAST) && logicOp0.HasOneUse && logicOp0[0].HasOneUse && (logicOp0[0].Type == type) &&
			!(logicOp0[0].mNode is ConstantSDNode))
		{
			let castedOp1 = dag.GetBitcast(type, logicOp1);
			int32 opcode = type.IsFloatingPoint ? fpOpcode : n0.Opcode;
			return dag.GetNode(opcode, dl0, type, logicOp0[0], castedOp1);
		}
		// bitcast(logic(X, bitcast(Y))) --> logic'(bitcast(X), Y)
		if (n0.HasOneUse && (logicOp1.Opcode == ISD.BITCAST) && logicOp1.HasOneUse && logicOp1[0].HasOneUse && (logicOp1[0].Type == type) &&
			!(logicOp1[0].mNode is ConstantSDNode))
		{
			let castedOp0 = dag.GetBitcast(type, logicOp0);
			int32 opcode = type.IsFloatingPoint ? fpOpcode : n0.Opcode;
			return dag.GetNode(opcode, dl0, type, logicOp1[0], castedOp0);
		}
		return default;
	}

	/// (mul (zext a), (sext, b))
	static bool DetectExtMul(SelectionDAG dag, SDValue mul, ref SDValue op0, ref SDValue op1)
	{
		op0 = mul[0];
		op1 = mul[1];
		// The operand1 should be signed extend
		if (op0.Opcode == ISD.SIGN_EXTEND)
			Swap!(ref op0, ref op1);
		bool IsFreeTruncation(ref SDValue op)
		{
			if (((op.Opcode == ISD.ZERO_EXTEND) || (op.Opcode == ISD.SIGN_EXTEND)) && (op[0].ScalarBits <= 8))
				return true;
			let bv = op.mNode as BuildVectorSDNode;
			return (bv != null) && bv.IsConstant;
		}
		// (dpbusd (zext a), (sext, b)). Since the first operand should be unsigned
		// value, we need to check Op0 is zero extended value. Op1 should be signed
		// value, so we just check the signed bits.
		if (IsFreeTruncation(ref op0) && (dag.ComputeKnownBits(op0).CountMaxActiveBits <= 8) && (IsFreeTruncation(ref op1) &&
			(dag.ComputeMaxSignificantBits(op1) <= 8)))
			return true;
		return false;
	}

	static SDValue CreateVPDPBUSD(SelectionDAG dag, SDValue lhs, SDValue rhs, ref int logBias, SDLoc loc, X86Subtarget subtarget)
	{
		var lhs;
		var rhs;
		// Extend or truncate to MVT::i8 first.
		let vi8VT = MVT.Vector(MVT.i8, lhs.Type.Count);
		lhs = dag.GetZExtOrTrunc(lhs, loc, vi8VT);
		rhs = dag.GetSExtOrTrunc(rhs, loc, vi8VT);
		// VPDPBUSD(<16 x i32>C, <16 x i8>A, <16 x i8>B). For each dst element
		// C[0] = C[0] + A[0]B[0] + A[1]B[1] + A[2]B[2] + A[3]B[3].
		// The src A, B element type is i8, but the dst C element type is i32.
		// When we calculate the reduce stage, we use src vector type vXi8 for it
		// so we need logbias 2 to avoid extra 2 stages.
		logBias = 2;
		var regSize = Math.Max(128, vi8VT.Bits);
		if (subtarget.HasVNNI && !subtarget.HasVLX)
			regSize = Math.Max(512, regSize);
		// "Zero-extend" the i8 vectors. This is not a per-element zext, rather we
		// fill in the missing vector elements with 0.
		int numConcat = regSize / vi8VT.Bits;
		let ops = scope List<SDValue>()..Resize(numConcat, dag.GetConstant(0, loc, vi8VT));
		ops[0] = lhs;
		let extendedVT = MVT.Vector(MVT.i8, regSize / 8);
		let dpOp0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, extendedVT, ops);
		ops[0] = rhs;
		let dpOp1 = dag.GetNode(ISD.CONCAT_VECTORS, loc, extendedVT, ops);
		// Actually build the DotProduct, split as 256/512 bits for
		// AVXVNNI/AVX512VNNI.
		SDValue DpBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
		{
			let type = MVT.Vector(MVT.i32, ops[0].Bits / 32);
			return dag.GetNode(X86ISD.VPDPBUSD, loc, type, ops);
		}
		let dpVT = MVT.Vector(MVT.i32, regSize / 32);
		let zero = dag.GetConstant(0, loc, dpVT);
		return SplitOpsAndApply(dag, subtarget, loc, dpVT, SDValue[?](zero, dpOp0, dpOp1), scope => DpBuilder, false, subtarget.HasVNNI);
	}

	/// Create a PSADBW given two sources representable as zexts of vXi8.
	static SDValue CreatePSADBW(SelectionDAG dag, SDValue n0, SDValue n1, SDLoc loc, X86Subtarget subtarget)
	{
		// Find the appropriate width for the PSADBW.
		let dstVT = n0.Type;
		let srcVT = EVT.Vector(MVT.i8, dstVT.Count);
		let regSize = Math.Max(128, srcVT.Bits);
		// Widen the vXi8 vectors, padding with zero vector elements.
		int numConcat = regSize / srcVT.Bits;
		let ops = scope List<SDValue>()..Resize(numConcat, dag.GetConstant(0, loc, srcVT));
		ops[0] = dag.GetZExtOrTrunc(n0, loc, srcVT);
		let extendedVT = MVT.Vector(MVT.i8, regSize / 8);
		let sadOp0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, extendedVT, ops);
		ops[0] = dag.GetZExtOrTrunc(n1, loc, srcVT);
		let sadOp1 = dag.GetNode(ISD.CONCAT_VECTORS, loc, extendedVT, ops);
		// Actually build the SAD, split as 128/256/512 bits for SSE/AVX2/AVX512BW.
		SDValue PSADBWBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
		{
			let type = MVT.Vector(MVT.i64, ops[0].Bits / 64);
			return dag.GetNode(X86ISD.PSADBW, loc, type, ops);
		}
		let sadVT = MVT.Vector(MVT.i64, regSize / 64);
		return SplitOpsAndApply(dag, subtarget, loc, sadVT, SDValue[?](sadOp0, sadOp1), scope => PSADBWBuilder);
	}

	/// Attempt to replace an min/max v8i16/v16i8 horizontal reduction with
	/// PHMINPOSUW.
	static SDValue CombineMinMaxReduction(SDNode extract, SelectionDAG dag, X86Subtarget subtarget)
	{
		// Bail without SSE41.
		if (!subtarget.HasSSE41)
			return default;
		let extractVT = extract.GetType(0);
		if ((extractVT != MVT.i16) && (extractVT != MVT.i8))
			return default;
		// Check for SMAX/SMIN/UMAX/UMIN horizontal reduction patterns.
		int32 binOp = 0;
		let src = dag.MatchBinOpReduction(extract, out binOp, int32[?](ISD.SMAX, ISD.SMIN, ISD.UMAX, ISD.UMIN), true);
		if (!src.IsValid)
			return default;
		var srcVT = src.Type;
		let srcSVT = srcVT.Scalar;
		if ((srcSVT != extractVT) || ((srcVT.Bits % 128) != 0))
			return default;
		SDLoc loc = extract;
		var minPos = src;
		// First, reduce the source down to 128-bit, applying BinOp to lo/hi.
		while (srcVT.Bits > 128)
		{
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = SplitVector(minPos, dag, loc);
			srcVT = lo.Type;
			minPos = dag.GetNode(binOp, loc, srcVT, lo, hi);
		}
		// PHMINPOSUW applies to UMIN(v8i16), for SMIN/SMAX/UMAX we must apply a mask
		// to flip the value accordingly.
		SDValue mask = default;
		int maskEltsBits = extractVT.Bits;
		if (binOp == ISD.SMAX)
			mask = dag.GetConstant(APInt.SignedMax(maskEltsBits), loc, srcVT);
		else if (binOp == ISD.SMIN)
			mask = dag.GetConstant(APInt.SignedMin(maskEltsBits), loc, srcVT);
		else if (binOp == ISD.UMAX)
			mask = dag.GetAllOnesConstant(loc, srcVT);
		if (mask.IsValid)
			minPos = dag.GetNode(ISD.XOR, loc, srcVT, mask, minPos);
		// For v16i8 cases we need to perform UMIN on pairs of byte elements,
		// shuffling each upper element down and insert zeros. This means that the
		// v16i8 UMIN will leave the upper element as zero, performing zero-extension
		// ready for the PHMINPOS.
		if (extractVT == MVT.i8)
		{
			let upper = dag.GetVectorShuffle(srcVT, loc, minPos, dag.GetConstant(0, loc, MVT.v16i8), int32[?](1, 16, 3, 16, 5, 16, 7, 16, 9, 16, 11, 16, 13, 16, 15,
				16));
			minPos = dag.GetNode(ISD.UMIN, loc, srcVT, minPos, upper);
		}
		// Perform the PHMINPOS on a v8i16 vector,
		minPos = dag.GetBitcast(MVT.v8i16, minPos);
		minPos = dag.GetNode(X86ISD.PHMINPOS, loc, MVT.v8i16, minPos);
		minPos = dag.GetBitcast(srcVT, minPos);
		if (mask.IsValid)
			minPos = dag.GetNode(ISD.XOR, loc, srcVT, mask, minPos);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, extractVT, minPos, dag.GetVectorIdxConstant(0, loc));
	}

	/// Attempt to replace an all_of/any_of/parity style horizontal reduction with a MOVMSK.
	static SDValue CombinePredicateReduction(SDNode extract, SelectionDAG dag, X86Subtarget subtarget)
	{
		// Bail without SSE2.
		if (!subtarget.HasSSE2)
			return default;
		let extractVT = extract.GetType(0);
		int bitWidth = extractVT.Bits;
		if ((extractVT != MVT.i64) && (extractVT != MVT.i32) && (extractVT != MVT.i16) && (extractVT != MVT.i8) && (extractVT != MVT.i1))
			return default;
		// Check for OR(any_of)/AND(all_of)/XOR(parity) horizontal reduction patterns.
		int32 binOp = 0;
		var match = dag.MatchBinOpReduction(extract, out binOp, int32[?](ISD.OR, ISD.AND));
		if (!match.IsValid && (extractVT == MVT.i1))
			match = dag.MatchBinOpReduction(extract, out binOp, int32[?](ISD.XOR));
		if (!match.IsValid)
			return default;
		// EXTRACT_VECTOR_ELT can require implicit extension of the vector element
		// which we can't support here for now.
		if (match.ScalarBits != bitWidth)
			return default;
		SDValue movmsk = default;
		SDLoc loc = extract;
		let matchVT = match.Type;
		var numElts = matchVT.Count;
		int maxElts = subtarget.HasInt256 ? 32 : 16;
		let tli = dag.mTLI;
		let ctx = dag.mContext;
		if (extractVT == MVT.i1)
		{
			// Special case for (pre-legalization) vXi1 reductions.
			if ((numElts > 64) || !MathExtras.IsPowerOf2((uint32)numElts))
				return default;
			if (match.Opcode == ISD.SETCC)
			{
				let cc = ((CondCodeSDNode)match[2].mNode).mCondition;
				if (((binOp == ISD.AND) && (cc == CondCode.SETEQ)) || ((binOp == ISD.OR) && (cc == CondCode.SETNE)))
				{
					// For all_of(setcc(x,y,eq)) - use (iX)x == (iX)y.
					// For any_of(setcc(x,y,ne)) - use (iX)x != (iX)y.
					int x86cc = 0;
					let lhs = dag.GetFreeze(match[0]);
					let rhs = dag.GetFreeze(match[1]);
					let mask = APInt.AllOnes(lhs.ScalarBits);
					let v = LowerVectorAllEqual(loc, lhs, rhs, cc, mask, subtarget, dag, ref x86cc);
					if (v.IsValid)
						return dag.GetNode(ISD.TRUNCATE, loc, extractVT, GetSetCC(x86cc, v, loc, dag));
				}
			}
			if (tli.IsTypeLegal(matchVT))
			{
				// If this is a legal AVX512 predicate type then we can just bitcast.
				let movmskVT = EVT.Integer(numElts);
				movmsk = dag.GetBitcast(movmskVT, match);
			}
			else
			{
				// Use combineBitcastvxi1 to create the MOVMSK.
				while (numElts > maxElts)
				{
					SDValue lo = default;
					SDValue hi = default;
					(lo, hi) = dag.SplitVector(match, loc);
					match = dag.GetNode(binOp, loc, lo.Type, lo, hi);
					numElts /= 2;
				}
				let movmskVT = EVT.Integer(numElts);
				movmsk = CombineBitcastvxi1(dag, movmskVT, match, loc, subtarget);
			}
			if (!movmsk.IsValid)
				return default;
			movmsk = dag.GetZExtOrTrunc(movmsk, loc, (numElts > 32) ? MVT.i64 : MVT.i32);
		}
		else
		{
			// FIXME: Better handling of k-registers or 512-bit vectors?
			int matchSizeInBits = match.Bits;
			if (!((matchSizeInBits == 128) || ((matchSizeInBits == 256) && subtarget.HasAVX)))
				return default;
			// Make sure this isn't a vector of 1 element. The perf win from using
			// MOVMSK diminishes with less elements in the reduction, but it is
			// generally better to get the comparison over to the GPRs as soon as
			// possible to reduce the number of vector ops.
			if (match.Type.Count < 2)
				return default;
			// Check that we are extracting a reduction of all sign bits.
			if (dag.ComputeNumSignBits(match) != bitWidth)
				return default;
			if ((matchSizeInBits == 256) && (bitWidth < 32) && !subtarget.HasInt256)
			{
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = dag.SplitVector(match, loc);
				match = dag.GetNode(binOp, loc, lo.Type, lo, hi);
				matchSizeInBits = match.Bits;
			}
			// For 32/64 bit comparisons use MOVMSKPS/MOVMSKPD, else PMOVMSKB.
			MVT maskSrcVT = default;
			if ((64 == bitWidth) || (32 == bitWidth))
				maskSrcVT = MVT.Vector(MVT.FloatingPoint(bitWidth), matchSizeInBits / bitWidth);
			else
				maskSrcVT = MVT.Vector(MVT.i8, matchSizeInBits / 8);
			let bitcastLogicOp = dag.GetBitcast(maskSrcVT, match);
			movmsk = GetPMOVMSKB(loc, bitcastLogicOp, dag, subtarget);
			numElts = maskSrcVT.Count;
		}
		let cmpVT = (numElts == 64) ? MVT.i64 : MVT.i32;
		if (binOp == ISD.XOR)
		{
			// parity -> (PARITY(MOVMSK X))
			let result = dag.GetNode(ISD.PARITY, loc, cmpVT, movmsk);
			return dag.GetZExtOrTrunc(result, loc, extractVT);
		}
		SDValue cmpC = default;
		CondCode condCode = default;
		if (binOp == ISD.OR)
		{
			// any_of -> MOVMSK != 0
			cmpC = dag.GetConstant(0, loc, cmpVT);
			condCode = CondCode.SETNE;
		}
		else
		{
			// all_of -> MOVMSK == ((1 << NumElts) - 1)
			cmpC = dag.GetConstant(APInt.LowBitsSet(cmpVT.Bits, numElts), loc, cmpVT);
			condCode = CondCode.SETEQ;
		}
		// The setcc produces an i8 of 0/1, so extend that to the result width and
		// negate to get the final 0/-1 mask value.
		let setccVT = tli.GetSetCCResultType(dag.mDataLayout, cmpVT);
		let setcc = dag.GetSetCC(loc, setccVT, movmsk, cmpC, condCode);
		let zext = dag.GetZExtOrTrunc(setcc, loc, extractVT);
		return dag.GetNegative(zext, loc, extractVT);
	}

	static SDValue CombineVPDPBUSDPattern(SDNode extract, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!subtarget.HasVNNI && !subtarget.HasAVXVNNI)
			return default;
		let extractVT = extract.GetType(0);
		// Verify the type we're extracting is i32, as the output element type of
		// vpdpbusd is i32.
		if (extractVT != MVT.i32)
			return default;
		let type = extract[0].Type;
		if (!MathExtras.IsPowerOf2((uint32)type.Count))
			return default;
		// Match shuffle + add pyramid.
		int32 binOp = 0;
		let root = dag.MatchBinOpReduction(extract, out binOp, int32[?](ISD.ADD));
		// We can't combine to vpdpbusd for zext, because each of the 4 multiplies
		// done by vpdpbusd compute a signed 16-bit product that will be sign extended
		// before adding into the accumulator.
		// TODO:
		// We also need to verify that the multiply has at least 2x the number of bits
		// of the input. We shouldn't match
		// (sign_extend (mul (vXi9 (zext (vXi8 X))), (vXi9 (zext (vXi8 Y)))).
		// if (Root && (Root.getOpcode() == ISD::SIGN_EXTEND))
		//   Root = Root.getOperand(0);
		// If there was a match, we want Root to be a mul.
		if (!root.IsValid || (root.Opcode != ISD.MUL))
			return default;
		// Check whether we have an extend and mul pattern
		SDValue lhs = default;
		SDValue rhs = default;
		if (!DetectExtMul(dag, root, ref lhs, ref rhs))
			return default;
		// Create the dot product instruction.
		SDLoc loc = extract;
		int stageBias = 0;
		var dp = CreateVPDPBUSD(dag, lhs, rhs, ref stageBias, loc, subtarget);
		// If the original vector was wider than 4 elements, sum over the results
		// in the DP vector.
		let stages = MathExtras.Log2((uint32)type.Count);
		let dpVT = dp.Type;
		if (stages > stageBias)
		{
			let dpElems = dpVT.Count;
			for (int i = stages - stageBias; i > 0; --i)
			{
				let mask = scope List<int32>()..Resize(dpElems, -1);
				int maskEnd = 1 << (i - 1);
				for (int j = 0; j < maskEnd; ++j)
					mask[j] = (int32)(maskEnd + j);
				let shuffle = dag.GetVectorShuffle(dpVT, loc, dp, dag.GetUndef(dpVT), mask);
				dp = dag.GetNode(ISD.ADD, loc, dpVT, dp, shuffle);
			}
		}
		// Return the lowest ExtractSizeInBits bits.
		let resVT = EVT.Vector(extractVT, dpVT.Bits / extractVT.Bits);
		dp = dag.GetBitcast(resVT, dp);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, extractVT, dp, extract[1]);
	}

	static SDValue CombineBasicSADPattern(SDNode extract, SelectionDAG dag, X86Subtarget subtarget)
	{
		// PSADBW is only supported on SSE2 and up.
		if (!subtarget.HasSSE2)
			return default;
		let extractVT = extract.GetType(0);
		if ((extractVT != MVT.i8) && (extractVT != MVT.i16) && (extractVT != MVT.i32) && (extractVT != MVT.i64))
			return default;
		let type = extract[0].Type;
		if (!MathExtras.IsPowerOf2((uint32)type.Count))
			return default;
		// Match shuffle + add pyramid.
		int32 binOp = 0;
		var root = dag.MatchBinOpReduction(extract, out binOp, int32[?](ISD.ADD));
		if (!root.IsValid)
			return default;
		// The operand is expected to be zero extended from i8.
		// In order to convert to i64 and above, additional any/zero/sign
		// extend is expected.
		// The zero extend from 32 bit has no mathematical effect on the result.
		// Also the sign extend is basically zero extend
		// (extends the sign bit which is zero).
		// So it is correct to skip the sign/zero extend instruction.
		if ((root.Opcode == ISD.SIGN_EXTEND) || (root.Opcode == ISD.ZERO_EXTEND) || (root.Opcode == ISD.ANY_EXTEND))
			root = root[0];
		// Check whether we have an vXi8 abdu pattern.
		// TODO: Just match ISD::ABDU once the DAG is topological sorted.
		SDValue src0 = default;
		SDValue src1 = default;
		if (!SDMatch(root, m_AnyOf(m_SpecificVectorElementVT(MVT.i8, m_c_BinOp(ISD.ABDU, m_Value(ref src0), m_Value(ref src1))),
			m_SpecificVectorElementVT(MVT.i8, m_Sub(m_UMax(m_Value(ref src0), m_Value(ref src1)), m_UMin(m_Deferred(ref src0), m_Deferred(ref src1)))),
			m_Abs(m_Sub(m_AllOf(m_Value(ref src0), m_ZExt(m_SpecificVectorElementVT(MVT.i8))), m_AllOf(m_Value(ref src1),
			m_ZExt(m_SpecificVectorElementVT(MVT.i8))))))))
			return default;
		// Create the SAD instruction.
		SDLoc loc = extract;
		var sad = CreatePSADBW(dag, src0, src1, loc, subtarget);
		// If the original vector was wider than 8 elements, sum over the results
		// in the SAD vector.
		let stages = MathExtras.Log2((uint32)type.Count);
		let sadVT = sad.Type;
		if (stages > 3)
		{
			let sadElems = sadVT.Count;
			for (int i = stages - 3; i > 0; --i)
			{
				let mask = scope List<int32>()..Resize(sadElems, -1);
				int maskEnd = 1 << (i - 1);
				for (int j = 0; j < maskEnd; ++j)
					mask[j] = (int32)(maskEnd + j);
				let shuffle = dag.GetVectorShuffle(sadVT, loc, sad, dag.GetUndef(sadVT), mask);
				sad = dag.GetNode(ISD.ADD, loc, sadVT, sad, shuffle);
			}
		}
		int extractSizeInBits = extractVT.Bits;
		// Return the lowest ExtractSizeInBits bits.
		let resVT = EVT.Vector(extractVT, sadVT.Bits / extractSizeInBits);
		sad = dag.GetBitcast(resVT, sad);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, extractVT, sad, extract[1]);
	}

	/// If this extract is from a loaded vector value and will be used as an
	/// integer, that requires a potentially expensive XMM -> GPR transfer.
	/// Additionally, if we can convert to a scalar integer load, that will likely
	/// be folded into a subsequent integer op.
	/// Note: SrcVec might not have a VecVT type, but it must be the same size.
	/// Note: Unlike the related fold for this in DAGCombiner, this is not limited
	///       to a single-use of the loaded vector. For the reasons above, we
	///       expect this to be profitable even if it creates an extra load.
	static SDValue CombineExtractFromVectorLoad(SDNode n, EVT vecVT, SDValue srcVec, uint64 idx, SDLoc loc, SelectionDAG dag, DAGCombinerInfo dci)
	{
		var srcVec;
		let tli = dag.mTLI;
		let type = n.GetType(0);
		let likelyUsedAsVector = AnyOf(n.Users, scope (use) => (use.mOpcode == ISD.STORE) || (use.mOpcode == ISD.INSERT_VECTOR_ELT) ||
			(use.mOpcode == ISD.SCALAR_TO_VECTOR));
		let loadVec = srcVec.mNode as LoadSDNode;
		if ((loadVec != null) && SDPattern.IsNormalLoad(loadVec) && type.IsInteger && (vecVT.Scalar == type) && (vecVT.Bits == srcVec.Bits) &&
			dci.IsAfterLegalizeDAG && !likelyUsedAsVector && loadVec.IsSimple)
		{
			let newPtr = tli.GetVectorElementPointer(dag, loadVec.BasePtr, vecVT, dag.GetVectorIdxConstant(idx, loc));
			int ptrOff = type.Bits * (int)idx / 8;
			let mpi = loadVec.PointerInfo.WithOffset(ptrOff);
			let alignment = MathExtras.CommonAlignment(loadVec.Align, (uint64)ptrOff);
			let load = dag.GetLoad(type, loc, loadVec.Chain, newPtr, mpi, alignment, loadVec.mMMO.mFlags, loadVec.AAInfo);
			dag.MakeEquivalentMemoryOrdering(loadVec, load);
			return load;
		}
		return default;
	}

	/// Attempt to peek through a target shuffle and extract the scalar from the
	/// source.
	static SDValue CombineExtractWithShuffle(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (dci.IsBeforeLegalizeOps)
			return default;
		SDLoc loc = n;
		var src = n[0];
		let idx = n[1];
		let type = n.GetType(0);
		let srcVT = src.Type;
		let srcSVT = srcVT.Scalar;
		int srcEltBits = srcSVT.Bits;
		let numSrcElts = srcVT.Count;
		// Don't attempt this for boolean mask vectors or unknown extraction indices.
		if ((srcSVT == MVT.i1) || !(idx.mNode is ConstantSDNode))
			return default;
		let idxC = n.GetConstantOperandAPInt(1);
		if (idxC.UGe((uint64)numSrcElts))
			return default;
		var srcBC = SDPattern.PeekThroughBitcasts(src);
		// Handle extract(bitcast(broadcast(scalar_value))).
		if (X86ISD.VBROADCAST == srcBC.Opcode)
		{
			var srcOp = srcBC[0];
			let srcOpVT = srcOp.Type;
			if (srcOpVT.IsScalarInteger && type.IsInteger && ((srcOpVT.Bits % srcEltBits) == 0))
			{
				int scale = srcOpVT.Bits / srcEltBits;
				int offset = (int)(idxC.URem((uint64)scale) * (uint64)srcEltBits);
				// TODO support non-zero offsets.
				if (offset == 0)
				{
					srcOp = dag.GetZExtOrTrunc(srcOp, loc, srcVT.Scalar);
					srcOp = dag.GetZExtOrTrunc(srcOp, loc, type);
					return srcOp;
				}
			}
		}
		// If we're extracting a single element from a broadcast load and there are
		// no other users, just create a single load.
		if ((SDPattern.PeekThroughOneUseBitcasts(src).Opcode == X86ISD.VBROADCAST_LOAD) && srcBC.HasOneUse)
		{
			let memIntr = (MemIntrinsicSDNode)srcBC.mNode;
			int srcBCWidth = srcBC.ScalarBits;
			if ((memIntr.mMemoryVT.Bits == srcBCWidth) && (type.Bits == srcBCWidth) && (srcEltBits == srcBCWidth))
			{
				let load = dag.GetLoad(type, loc, memIntr.Chain, memIntr.BasePtr, memIntr.PointerInfo, memIntr.BaseAlign, memIntr.mMMO.mFlags);
				dag.ReplaceAllUsesOfValueWith(SDValue(memIntr, 1), load.GetValue(1));
				return load;
			}
		}
		// Handle extract(bitcast(scalar_to_vector(scalar_value))) for integers.
		// TODO: Move to DAGCombine?
		if ((srcBC.Opcode == ISD.SCALAR_TO_VECTOR) && type.IsInteger && srcBC.Type.IsInteger && ((srcBC.ScalarBits % srcEltBits) == 0) &&
			(srcBC.ScalarBits == srcBC[0].Bits))
		{
			int scale = srcBC.ScalarBits / srcEltBits;
			if (idxC.ULt((uint64)scale))
			{
				int offset = (int)(idxC.ZExtValue * (uint64)srcVT.ScalarBits);
				var scl = srcBC[0];
				let sclVT = scl.Type;
				if (offset != 0)
					scl = dag.GetNode(ISD.SRL, loc, sclVT, scl, dag.GetShiftAmountConstant((uint64)offset, sclVT, loc));
				scl = dag.GetZExtOrTrunc(scl, loc, srcVT.Scalar);
				scl = dag.GetZExtOrTrunc(scl, loc, type);
				return scl;
			}
		}
		// Handle extract(truncate(x)) for 0'th index.
		// TODO: Treat this as a faux shuffle?
		// TODO: When can we use this for general indices?
		if ((ISD.TRUNCATE == src.Opcode) && (idxC == 0) && ((srcVT.Bits % 128) == 0))
		{
			src = Extract128BitVector(src[0], 0, dag, loc);
			let extractVT = MVT.Vector(srcSVT.Simple, 128 / srcEltBits);
			return dag.GetNode(n.mOpcode, loc, type, dag.GetBitcast(extractVT, src), idx);
		}
		// We can only legally extract other elements from 128-bit vectors and in
		// certain circumstances, depending on SSE-level.
		// TODO: Investigate float/double extraction if it will be just stored.
		SDValue GetLegalExtract(SDValue vec, EVT vecVT, int idx)
		{
			var idx;
			var vecVT;
			var vec;
			let vecSVT = vecVT.Scalar;
			if ((vecVT.Is256BitVector || vecVT.Is512BitVector) && ((vecSVT == MVT.i8) || (vecSVT == MVT.i16) || (vecSVT == MVT.i32) || (vecSVT == MVT.i64)))
			{
				int eltSizeInBits = vecSVT.Bits;
				int numEltsPerLane = 128 / eltSizeInBits;
				int laneOffset = (idx & ~(numEltsPerLane - 1)) * eltSizeInBits;
				int laneIdx = laneOffset / vec.ScalarBits;
				vecVT = EVT.Vector(vecSVT, numEltsPerLane);
				vec = Extract128BitVector(vec, laneIdx, dag, loc);
				idx &= numEltsPerLane - 1;
			}
			if (((vecVT == MVT.v4i32) || (vecVT == MVT.v2i64)) && (((idx == 0) && subtarget.HasSSE2) || subtarget.HasSSE41))
				return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, vecVT.Scalar, dag.GetBitcast(vecVT, vec), dag.GetVectorIdxConstant((uint64)idx, loc));
			if (((vecVT == MVT.v8i16) && subtarget.HasSSE2) || ((vecVT == MVT.v16i8) && subtarget.HasSSE41))
			{
				int32 opCode = (vecVT == MVT.v8i16) ? X86ISD.PEXTRW : X86ISD.PEXTRB;
				return dag.GetNode(opCode, loc, MVT.i32, dag.GetBitcast(vecVT, vec), dag.GetTargetConstant((uint64)idx, loc, MVT.i8));
			}
			return default;
		}
		// Resolve the target shuffle inputs and mask.
		let mask = scope List<int32>();
		let ops = scope List<SDValue>();
		if (!GetTargetShuffleInputs(srcBC, ops, mask, dag))
			return default;
		// Shuffle inputs must be the same size as the result.
		if (AnyOf(ops, scope (op) => srcVT.Bits != op.Bits))
			return default;
		// Attempt to narrow/widen the shuffle mask to the correct size.
		if (mask.Count != numSrcElts)
		{
			if ((numSrcElts % mask.Count) == 0)
			{
				let scaledMask = scope List<int32>();
				int scale = numSrcElts / mask.Count;
				VectorUtils.NarrowShuffleMaskElts(scale, mask, scaledMask);
				mask..Clear().AddRange(scaledMask);
			}
			else if ((mask.Count % numSrcElts) == 0)
			{
				// Simplify Mask based on demanded element.
				int extractIdx = (int)idxC.ZExtValue;
				int scale = mask.Count / numSrcElts;
				int lo = scale * extractIdx;
				int hi = scale * (extractIdx + 1);
				let e = mask.Count;
				for (int i = 0; i != e; ++i)
				{
					if ((i < lo) || (hi <= i))
						mask[i] = cSentinelUndef;
				}
				let widenedMask = scope List<int32>();
				while ((mask.Count > numSrcElts) && CanWidenShuffleElements(mask, widenedMask))
					mask..Clear().AddRange(widenedMask);
			}
		}
		// If narrowing/widening failed, see if we can extract+zero-extend.
		int extractIdx = 0;
		EVT extractVT = default;
		if (mask.Count == numSrcElts)
		{
			extractIdx = mask[(int)idxC.ZExtValue];
			extractVT = srcVT;
		}
		else
		{
			int scale = mask.Count / numSrcElts;
			if (((mask.Count % numSrcElts) != 0) || srcVT.IsFloatingPoint)
				return default;
			int scaledIdx = (int)((uint64)scale * idxC.ZExtValue);
			if (!IsUndefOrZeroInRange(mask, scaledIdx + 1, scale - 1))
				return default;
			extractIdx = mask[scaledIdx];
			let extractSVT = EVT.Integer(srcEltBits / scale);
			extractVT = EVT.Vector(extractSVT, mask.Count);
		}
		// If the shuffle source element is undef/zero then we can just accept it.
		if (extractIdx == cSentinelUndef)
			return dag.GetUndef(type);
		if (extractIdx == cSentinelZero)
			return type.IsFloatingPoint ? dag.GetConstantFP(0.0, loc, type) : dag.GetConstant(0, loc, type);
		let srcOp = ops[extractIdx / mask.Count];
		extractIdx = extractIdx % mask.Count;
		let v = GetLegalExtract(srcOp, extractVT, extractIdx);
		if (v.IsValid)
			return dag.GetZExtOrTrunc(v, loc, type);
		if ((n.mOpcode == ISD.EXTRACT_VECTOR_ELT) && (extractVT == srcVT))
		{
			let v = CombineExtractFromVectorLoad(n, srcVT, SDPattern.PeekThroughBitcasts(srcOp), (uint64)extractIdx, loc, dag, dci);
			if (v.IsValid)
				return v;
		}
		return default;
	}
}
