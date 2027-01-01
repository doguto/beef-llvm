// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (intrinsics without a chain)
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
	/// Creates an SDNode for a predicated scalar operation.
	/// \returns (X86vselect \p Mask, \p Op, \p PreservedSrc).
	/// The mask is coming as MVT::i8 and it should be transformed
	/// to MVT::v1i1 while lowering masking intrinsics.
	/// The main difference between ScalarMaskingNode and VectorMaskingNode is using
	/// "X86select" instead of "vselect". We just can't create the "vselect" node
	/// for a scalar instruction.
	static SDValue GetScalarMaskingNode(SDValue op, SDValue mask, SDValue preservedSrc, X86Subtarget subtarget, SelectionDAG dag, int upperEltOpSrc = 0)
	{
		var mask;
		var preservedSrc;
		let maskConst = mask.mNode as ConstantSDNode;
		if ((maskConst != null) && ((maskConst.ZExtValue & 0x1) != 0))
			return op;
		let type = op.SimpleType;
		SDLoc loc = op;
		let iMask = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v1i1, dag.GetBitcast(MVT.v8i1, mask), dag.GetVectorIdxConstant(0, loc));
		if ((op.Opcode == X86ISD.FSETCCM) || (op.Opcode == X86ISD.FSETCCM_SAE) || (op.Opcode == X86ISD.VFPCLASSS))
			return dag.GetNode(ISD.AND, loc, type, op, iMask);
		if (preservedSrc.IsUndef)
			preservedSrc = GetZeroVector(type, subtarget, dag, loc);
		if (maskConst != null)
		{
			// Discard op and blend passthrough with scalar op src/dst.
			let shuffleMask = scope List<int32>()..Resize(type.Count);
			for (int i < shuffleMask.Count)
				shuffleMask[i] = (.)i;
			shuffleMask[0] = (.)type.Count;
			return dag.GetVectorShuffle(type, loc, op[upperEltOpSrc], preservedSrc, shuffleMask);
		}
		return dag.GetNode(X86ISD.SELECTS, loc, type, iMask, op, preservedSrc);
	}

	/// When the MSVC runtime transfers control to us, either to an outlined
	/// function or when returning to a parent frame after catching an exception, we
	/// recover the parent frame pointer by doing arithmetic on the incoming EBP.
	/// Here's the math:
	///   RegNodeBase = EntryEBP - RegNodeSize
	///   ParentFP = RegNodeBase - ParentFrameOffset
	/// Subtracting RegNodeSize takes us to the offset of the registration node, and
	/// subtracting the offset (negative on x86) takes us back to the parent FP.
	SDValue RecoverFramePointer(SelectionDAG dag, IRFunction source, SDValue entryEBP)
	{
		// It's possible that the parent function no longer has a personality function if the exceptional code was optimized away, in which case we just return
		// the incoming EBP.
		if (source.Personality == null)
			return entryEBP;
		// Get an MCSymbol that will ultimately resolve to the frame offset of the EH registration, or the .set_setframe offset.
		let symbol = dag.mMF.mContext.GetOrCreateParentFrameOffsetSymbol(DwarfDebug.DropManglingEscape(source.Name));
		let type = entryEBP.SimpleType;
		let loc = SDLoc();
		let offset = dag.GetNode(ISD.LOCAL_RECOVER, loc, type, dag.GetMCSymbol(symbol, type));
		// Return EntryEBP + ParentFrameOffset for x64. This adjusts from RSP after prologue to RBP in the parent function.
		if (mSubtarget.Is64Bit)
			return dag.GetNode(ISD.ADD, loc, type, entryEBP, offset);
		// The size is 6 32-bit words for SEH and 4 for C++ EH. See X86WinEHStatePass for the full struct definition.
		let personality = EHPersonality.Classify(source.Personality);
		if ((personality != .MSVC_X86SEH) && (personality != .MSVC_CXX))
			CodeGenError.Fatal("can only recover FP for 32-bit MSVC EH personality functions");
		let size = dag.GetConstant((personality == .MSVC_X86SEH) ? 24 : 16, loc, type);
		// RegNodeBase = EntryEBP - RegNodeSize
		// ParentFP = RegNodeBase - ParentFrameOffset
		return dag.GetNode(ISD.SUB, loc, type, dag.GetNode(ISD.SUB, loc, type, entryEBP, size), offset);
	}

	SDValue LowerINTRINSICWOCHAIN(SDValue op, SelectionDAG dag)
	{
		// Helper to detect if the operand is CUR_DIRECTION rounding mode.
		bool IsRoundModeCurDirection(SDValue rnd)
		{
			var rnd;
			if (let c = rnd.mNode as ConstantSDNode)
				return c.APIntValue == X86.CUR_DIRECTION;
			return false;
		}
		bool IsRoundModeSAE(SDValue rnd)
		{
			var rnd;
			if (let c = rnd.mNode as ConstantSDNode)
			{
				int rc = (int)c.ZExtValue;
				if ((rc & X86.NO_EXC) != 0)
				{
					// Clear the NO_EXC bit and check remaining bits.
					rc ^= X86.NO_EXC;
					// As a convenience we allow no other bits or explicitly
					// current direction.
					return (rc == 0) || (rc == X86.CUR_DIRECTION);
				}
			}
			return false;
		}
		bool IsRoundModeSAEToX(SDValue rnd, ref int rc)
		{
			var rnd;
			if (let c = rnd.mNode as ConstantSDNode)
			{
				rc = (int)c.ZExtValue;
				if ((rc & X86.NO_EXC) != 0)
				{
					// Clear the NO_EXC bit and check remaining bits.
					rc ^= X86.NO_EXC;
					return (rc == X86.TO_NEAREST_INT) || (rc == X86.TO_NEG_INF) || (rc == X86.TO_POS_INF) || (rc == X86.TO_ZERO);
				}
			}
			return false;
		}
		SDLoc loc = op;
		let intNo = IntrinsicName(op.mNode, 0);
		let type = op.SimpleType;
		let intrData = X86IntrinsicData.GetWithoutChain(intNo);
		// Propagate flags from original node to transformed node(s).
		let flagsInserter = scope SDFlagInserter(dag, op.mNode.mFlags);
		if (intrData != null)
		{
			switch (intrData.mType)
			{
			case X86IntrinsicType.INTR_TYPE_1OP:
				// We specify 2 possible opcodes for intrinsics with rounding modes.
				// First, we check if the intrinsic may have non-default rounding mode,
				// (IntrData->Opc1 != 0), then we check the rounding mode operand.
				int32 intrWithRoundingModeOpcode = intrData.mOpc1;
				if (intrWithRoundingModeOpcode != 0)
				{
					let rnd = op[2];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
						return dag.GetNode(intrWithRoundingModeOpcode, loc, op.Type, op[1], dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
					if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1]);
			case X86IntrinsicType.INTR_TYPE_1OP_SAE:
				let sae = op[2];
				int32 opc = 0;
				if (IsRoundModeCurDirection(sae))
					opc = intrData.mOpc0;
				else if (IsRoundModeSAE(sae))
					opc = intrData.mOpc1;
				else
					return default;
				return dag.GetNode(opc, loc, op.Type, op[1]);
			case X86IntrinsicType.INTR_TYPE_2OP:
				let src2 = op[2];
				// We specify 2 possible opcodes for intrinsics with rounding modes.
				// First, we check if the intrinsic may have non-default rounding mode,
				// (IntrData->Opc1 != 0), then we check the rounding mode operand.
				int32 intrWithRoundingModeOpcode = intrData.mOpc1;
				if (intrWithRoundingModeOpcode != 0)
				{
					let rnd = op[3];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
						return dag.GetNode(intrWithRoundingModeOpcode, loc, op.Type, op[1], src2, dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
					if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1], src2);
			case X86IntrinsicType.INTR_TYPE_2OP_SAE:
				let sae = op[3];
				int32 opc = 0;
				if (IsRoundModeCurDirection(sae))
					opc = intrData.mOpc0;
				else if (IsRoundModeSAE(sae))
					opc = intrData.mOpc1;
				else
					return default;
				return dag.GetNode(opc, loc, op.Type, op[1], op[2]);
			case X86IntrinsicType.INTR_TYPE_3OP, X86IntrinsicType.INTR_TYPE_3OP_IMM8:
				let src1 = op[1];
				let src2 = op[2];
				var src3 = op[3];
				if ((intrData.mType == X86IntrinsicType.INTR_TYPE_3OP_IMM8) && (src3.Type != MVT.i8))
					src3 = dag.GetTargetConstant(src3.mNode.AsZExtValue & 0xff, loc, MVT.i8);
				// We specify 2 possible opcodes for intrinsics with rounding modes.
				// First, we check if the intrinsic may have non-default rounding mode,
				// (IntrData->Opc1 != 0), then we check the rounding mode operand.
				int32 intrWithRoundingModeOpcode = intrData.mOpc1;
				if (intrWithRoundingModeOpcode != 0)
				{
					let rnd = op[4];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
						return dag.GetNode(intrWithRoundingModeOpcode, loc, op.Type, src1, src2, src3, dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
					if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				return dag.GetNode(intrData.mOpc0, loc, op.Type, SDValue[?](src1, src2, src3));
			case X86IntrinsicType.INTR_TYPE_4OP_IMM8:
				var src4 = op[4];
				if (src4.Type != MVT.i8)
					src4 = dag.GetTargetConstant(src4.mNode.AsZExtValue & 0xff, loc, MVT.i8);
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1], op[2], op[3], src4);
			case X86IntrinsicType.INTR_TYPE_1OP_MASK:
				let src = op[1];
				let passThru = op[2];
				let mask = op[3];
				// We add rounding mode to the Node when
				//   - RC Opcode is specified and
				//   - RC is not "current direction".
				int32 intrWithRoundingModeOpcode = intrData.mOpc1;
				if (intrWithRoundingModeOpcode != 0)
				{
					let rnd = op[4];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
					{
						return GetVectorMaskingNode(dag.GetNode(intrWithRoundingModeOpcode, loc, op.Type, src, dag.GetTargetConstant((uint64)rc, loc, MVT.i32)), mask,
							passThru, mSubtarget, dag);
					}
					if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				return GetVectorMaskingNode(dag.GetNode(intrData.mOpc0, loc, type, src), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_1OP_MASK_SAE:
				let src = op[1];
				let passThru = op[2];
				let mask = op[3];
				let rnd = op[4];
				int32 opc = 0;
				if (IsRoundModeCurDirection(rnd))
					opc = intrData.mOpc0;
				else if (IsRoundModeSAE(rnd))
					opc = intrData.mOpc1;
				else
					return default;
				return GetVectorMaskingNode(dag.GetNode(opc, loc, type, src), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_SCALAR_MASK:
				let src1 = op[1];
				let src2 = op[2];
				let passThru = op[3];
				let mask = op[4];
				int32 intrWithRoundingModeOpcode = intrData.mOpc1;
				// There are 2 kinds of intrinsics in this group:
				// (1) With suppress-all-exceptions (sae) or rounding mode- 6 operands
				// (2) With rounding mode and sae - 7 operands.
				let hasRounding = intrWithRoundingModeOpcode != 0;
				if (op.NumOperands == (hasRounding ? 6 : 5))
				{
					if (hasRounding)
					{
						let rnd = op[5];
						int rc = 0;
						if (IsRoundModeSAEToX(rnd, ref rc))
						{
							return GetScalarMaskingNode(dag.GetNode(intrWithRoundingModeOpcode, loc, type, src1, src2, dag.GetTargetConstant((uint64)rc, loc, MVT.i32)), mask,
								passThru, mSubtarget, dag);
						}
						if (!IsRoundModeCurDirection(rnd))
							return default;
					}
					return GetScalarMaskingNode(dag.GetNode(intrData.mOpc0, loc, type, src1, src2), mask, passThru, mSubtarget, dag);
				}
				let roundingMode = op[5];
				int32 opc = intrData.mOpc0;
				if (hasRounding)
				{
					let sae = op[6];
					if (IsRoundModeSAE(sae))
						opc = intrWithRoundingModeOpcode;
					else if (!IsRoundModeCurDirection(sae))
						return default;
				}
				return GetScalarMaskingNode(dag.GetNode(opc, loc, type, src1, src2, roundingMode), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_SCALAR_MASK_RND:
				let src1 = op[1];
				let src2 = op[2];
				let passThru = op[3];
				let mask = op[4];
				let rnd = op[5];
				SDValue newOp = default;
				int rc = 0;
				if (IsRoundModeCurDirection(rnd))
					newOp = dag.GetNode(intrData.mOpc0, loc, type, src1, src2);
				else if (IsRoundModeSAEToX(rnd, ref rc))
					newOp = dag.GetNode(intrData.mOpc1, loc, type, src1, src2, dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
				else
					return default;
				return GetScalarMaskingNode(newOp, mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_SCALAR_MASK_SAE:
				let src1 = op[1];
				let src2 = op[2];
				let passThru = op[3];
				let mask = op[4];
				let sae = op[5];
				int32 opc = 0;
				if (IsRoundModeCurDirection(sae))
					opc = intrData.mOpc0;
				else if (IsRoundModeSAE(sae))
					opc = intrData.mOpc1;
				else
					return default;
				return GetScalarMaskingNode(dag.GetNode(opc, loc, type, src1, src2), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_2OP_MASK:
				let src1 = op[1];
				let src2 = op[2];
				let passThru = op[3];
				let mask = op[4];
				SDValue newOp = default;
				if (intrData.mOpc1 != 0)
				{
					let rnd = op[5];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
						newOp = dag.GetNode(intrData.mOpc1, loc, type, src1, src2, dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
					else if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				if (!newOp.IsValid)
					newOp = dag.GetNode(intrData.mOpc0, loc, type, src1, src2);
				return GetVectorMaskingNode(newOp, mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_2OP_MASK_SAE:
				let src1 = op[1];
				let src2 = op[2];
				let passThru = op[3];
				let mask = op[4];
				int32 opc = intrData.mOpc0;
				if (intrData.mOpc1 != 0)
				{
					let sae = op[5];
					if (IsRoundModeSAE(sae))
						opc = intrData.mOpc1;
					else if (!IsRoundModeCurDirection(sae))
						return default;
				}
				return GetVectorMaskingNode(dag.GetNode(opc, loc, type, src1, src2), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_3OP_SCALAR_MASK_SAE:
				let src1 = op[1];
				let src2 = op[2];
				let src3 = op[3];
				let passThru = op[4];
				let mask = op[5];
				let sae = op[6];
				int32 opc = 0;
				if (IsRoundModeCurDirection(sae))
					opc = intrData.mOpc0;
				else if (IsRoundModeSAE(sae))
					opc = intrData.mOpc1;
				else
					return default;
				return GetScalarMaskingNode(dag.GetNode(opc, loc, type, src1, src2, src3), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.INTR_TYPE_3OP_MASK_SAE:
				let src1 = op[1];
				let src2 = op[2];
				let src3 = op[3];
				let passThru = op[4];
				let mask = op[5];
				int32 opc = intrData.mOpc0;
				if (intrData.mOpc1 != 0)
				{
					let sae = op[6];
					if (IsRoundModeSAE(sae))
						opc = intrData.mOpc1;
					else if (!IsRoundModeCurDirection(sae))
						return default;
				}
				return GetVectorMaskingNode(dag.GetNode(opc, loc, type, src1, src2, src3), mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.BLENDV:
				let src1 = op[1];
				let src2 = op[2];
				var src3 = op[3];
				let maskVT = src3.Type.ChangeVectorElementTypeToInteger();
				src3 = dag.GetBitcast(maskVT, src3);
				// Reverse the operands to match VSELECT order.
				return dag.GetNode(intrData.mOpc0, loc, type, src3, src2, src1);
			case X86IntrinsicType.VPERM_2OP:
				let src1 = op[1];
				let src2 = op[2];
				// Swap Src1 and Src2 in the node creation
				return dag.GetNode(intrData.mOpc0, loc, type, src2, src1);
			case X86IntrinsicType.CFMA_OP_MASKZ, X86IntrinsicType.CFMA_OP_MASK:
				let src1 = op[1];
				let src2 = op[2];
				let src3 = op[3];
				let mask = op[4];
				let type = op.SimpleType;
				var passThru = src3;
				if (intrData.mType == X86IntrinsicType.CFMA_OP_MASKZ)
					passThru = GetZeroVector(type, mSubtarget, dag, loc);
				// We add rounding mode to the Node when
				//   - RC Opcode is specified and
				//   - RC is not "current direction".
				SDValue newOp = default;
				if (intrData.mOpc1 != 0)
				{
					let rnd = op[5];
					int rc = 0;
					if (IsRoundModeSAEToX(rnd, ref rc))
						newOp = dag.GetNode(intrData.mOpc1, loc, type, src1, src2, src3, dag.GetTargetConstant((uint64)rc, loc, MVT.i32));
					else if (!IsRoundModeCurDirection(rnd))
						return default;
				}
				if (!newOp.IsValid)
					newOp = dag.GetNode(intrData.mOpc0, loc, type, src1, src2, src3);
				if ((intrData.mOpc0 == X86ISD.VFMADDCSH) || (intrData.mOpc0 == X86ISD.VFCMADDCSH))
					return GetScalarMaskingNode(newOp, mask, passThru, mSubtarget, dag);
				return GetVectorMaskingNode(newOp, mask, passThru, mSubtarget, dag);
			case X86IntrinsicType.IFMA_OP:
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[2], op[3], op[1]);
			case X86IntrinsicType.FPCLASSS:
				let src1 = op[1];
				let imm = op[2];
				let mask = op[3];
				let fPclass = dag.GetNode(intrData.mOpc0, loc, MVT.v1i1, src1, imm);
				let fPclassMask = GetScalarMaskingNode(fPclass, mask, SDValue(), mSubtarget, dag);
				// Need to fill with zeros to ensure the bitcast will produce zeroes
				// for the upper bits. An EXTRACT_ELEMENT here wouldn't guarantee that.
				let ins = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v8i1, dag.GetConstant(0, loc, MVT.v8i1), fPclassMask, dag.GetVectorIdxConstant(0, loc));
				return dag.GetBitcast(MVT.i8, ins);
			case X86IntrinsicType.CMP_MASK_CC:
				let maskVT = op.SimpleType;
				let cc = op[3];
				let mask = op[4];
				// We specify 2 possible opcodes for intrinsics with rounding modes.
				// First, we check if the intrinsic may have non-default rounding mode,
				// (IntrData->Opc1 != 0), then we check the rounding mode operand.
				if (intrData.mOpc1 != 0)
				{
					let sae = op[5];
					if (IsRoundModeSAE(sae))
						return dag.GetNode(intrData.mOpc1, loc, maskVT, op[1], op[2], cc, mask, sae);
					if (!IsRoundModeCurDirection(sae))
						return default;
				}
				//default rounding mode
				return dag.GetNode(intrData.mOpc0, loc, maskVT, SDValue[?](op[1], op[2], cc, mask));
			case X86IntrinsicType.CMP_MASK_SCALAR_CC:
				let src1 = op[1];
				let src2 = op[2];
				let cc = op[3];
				let mask = op[4];
				SDValue cmp = default;
				if (intrData.mOpc1 != 0)
				{
					let sae = op[5];
					if (IsRoundModeSAE(sae))
						cmp = dag.GetNode(intrData.mOpc1, loc, MVT.v1i1, src1, src2, cc, sae);
					else if (!IsRoundModeCurDirection(sae))
						return default;
				}
				//default rounding mode
				if (cmp.mNode == null)
					cmp = dag.GetNode(intrData.mOpc0, loc, MVT.v1i1, src1, src2, cc);
				let cmpMask = GetScalarMaskingNode(cmp, mask, SDValue(), mSubtarget, dag);
				// Need to fill with zeros to ensure the bitcast will produce zeroes
				// for the upper bits. An EXTRACT_ELEMENT here wouldn't guarantee that.
				let ins = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v8i1, dag.GetConstant(0, loc, MVT.v8i1), cmpMask, dag.GetVectorIdxConstant(0, loc));
				return dag.GetBitcast(MVT.i8, ins);
			case X86IntrinsicType.COMI:
				// Comparison intrinsics
				let cc = (CondCode)intrData.mOpc1;
				var lhs = op[1];
				var rhs = op[2];
				// Some conditions require the operands to be swapped.
				if ((cc == CondCode.SETLT) || (cc == CondCode.SETLE))
					Swap!(ref lhs, ref rhs);
				// For AVX10.2, Support EQ and NE.
				let hasAVX102COMX = mSubtarget.HasAVX10_2 && ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE));
				// AVX10.2 COMPARE supports only v2f64, v4f32 or v8f16.
				// For BF type we need to fall back.
				let hasAVX102COMXTy = lhs.SimpleType != MVT.v8bf16;
				var comiOpCode = intrData.mOpc0;
				let isUnordered = comiOpCode == X86ISD.UCOMI;
				if (hasAVX102COMX && hasAVX102COMXTy)
					comiOpCode = isUnordered ? (uint16)X86ISD.UCOMX : (uint16)X86ISD.COMX;
				let comi = dag.GetNode(comiOpCode, loc, MVT.i32, lhs, rhs);
				SDValue setCC = default;
				switch (cc)
				{
				case CondCode.SETEQ:
					setCC = GetSetCC(X86.COND_E, comi, loc, dag);
					if (hasAVX102COMX && hasAVX102COMXTy)
						break;
					// (ZF = 1 and PF = 0)
					let setNP = GetSetCC(X86.COND_NP, comi, loc, dag);
					setCC = dag.GetNode(ISD.AND, loc, MVT.i8, setCC, setNP);
				case CondCode.SETNE:
					setCC = GetSetCC(X86.COND_NE, comi, loc, dag);
					if (hasAVX102COMX && hasAVX102COMXTy)
						break;
					// (ZF = 0 or PF = 1)
					let setP = GetSetCC(X86.COND_P, comi, loc, dag);
					setCC = dag.GetNode(ISD.OR, loc, MVT.i8, setCC, setP);
				case CondCode.SETGT, CondCode.SETLT:
					// Condition opposite to GT. Operands swapped above.
					setCC = GetSetCC(X86.COND_A, comi, loc, dag);
				case CondCode.SETGE, CondCode.SETLE:
					setCC = GetSetCC(X86.COND_AE, comi, loc, dag);
				default:
					Runtime.FatalError("Unexpected illegal condition!");
				}
				return dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, setCC);
			case X86IntrinsicType.COMI_RM:
				// Comparison intrinsics with Sae
				let lhs = op[1];
				let rhs = op[2];
				int condVal = (int)op.GetConstantOperand(3);
				let sae = op[4];
				SDValue fCmp = default;
				if (IsRoundModeCurDirection(sae))
					fCmp = dag.GetNode(X86ISD.FSETCCM, loc, MVT.v1i1, lhs, rhs, dag.GetTargetConstant((uint64)condVal, loc, MVT.i8));
				else if (IsRoundModeSAE(sae))
					fCmp = dag.GetNode(X86ISD.FSETCCM_SAE, loc, MVT.v1i1, lhs, rhs, dag.GetTargetConstant((uint64)condVal, loc, MVT.i8), sae);
				else
					return default;
				// Need to fill with zeros to ensure the bitcast will produce zeroes
				// for the upper bits. An EXTRACT_ELEMENT here wouldn't guarantee that.
				let ins = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v16i1, dag.GetConstant(0, loc, MVT.v16i1), fCmp, dag.GetVectorIdxConstant(0, loc));
				return dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, dag.GetBitcast(MVT.i16, ins));
			case X86IntrinsicType.VSHIFT:
				let srcOp = op[1];
				var shAmt = op[2];
				// Catch shift-by-constant.
				if (let cShAmt = shAmt.mNode as ConstantSDNode)
					return GetTargetVShiftByConstNode(intrData.mOpc0, loc, op.SimpleType, srcOp, cShAmt.ZExtValue, dag);
				shAmt = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, shAmt);
				return GetTargetVShiftNode(intrData.mOpc0, loc, op.SimpleType, srcOp, shAmt, 0, mSubtarget, dag);
			case X86IntrinsicType.COMPRESS_EXPAND_IN_REG:
				let mask = op[3];
				let dataToCompress = op[1];
				var passThru = op[2];
				if (SDPattern.IsBuildVectorAllOnes(mask.mNode))
					return op[1];
				// Avoid false dependency.
				if (passThru.IsUndef)
					passThru = GetZeroVector(type, mSubtarget, dag, loc);
				return dag.GetNode(intrData.mOpc0, loc, type, dataToCompress, passThru, mask);
			case X86IntrinsicType.FIXUPIMM, X86IntrinsicType.FIXUPIMM_MASKZ:
				let src1 = op[1];
				let src2 = op[2];
				let src3 = op[3];
				let imm = op[4];
				let mask = op[5];
				let passthru = (intrData.mType == X86IntrinsicType.FIXUPIMM) ? src1 : GetZeroVector(type, mSubtarget, dag, loc);
				int32 opc = intrData.mOpc0;
				if (intrData.mOpc1 != 0)
				{
					let sae = op[6];
					if (IsRoundModeSAE(sae))
						opc = intrData.mOpc1;
					else if (!IsRoundModeCurDirection(sae))
						return default;
				}
				let fixupImm = dag.GetNode(opc, loc, type, src1, src2, src3, imm);
				if ((opc == X86ISD.VFIXUPIMM) || (opc == X86ISD.VFIXUPIMM_SAE))
					return GetVectorMaskingNode(fixupImm, mask, passthru, mSubtarget, dag);
				return GetScalarMaskingNode(fixupImm, mask, passthru, mSubtarget, dag, 1);
			case X86IntrinsicType.ROUNDP:
				// Clear the upper bits of the rounding immediate so that the legacy
				// intrinsic can't trigger the scaling behavior of VRNDSCALE.
				let round = op.GetConstantOperand(2);
				let roundingMode = dag.GetTargetConstant(round & 0xf, loc, MVT.i32);
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1], roundingMode);
			case X86IntrinsicType.ROUNDS:
				// Clear the upper bits of the rounding immediate so that the legacy
				// intrinsic can't trigger the scaling behavior of VRNDSCALE.
				let round = op.GetConstantOperand(3);
				let roundingMode = dag.GetTargetConstant(round & 0xf, loc, MVT.i32);
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1], op[2], roundingMode);
			case X86IntrinsicType.BEXTRI:
				let imm = op.GetConstantOperand(2);
				let control = dag.GetTargetConstant(imm & 0xffff, loc, op.Type);
				return dag.GetNode(intrData.mOpc0, loc, op.Type, op[1], control);
			// ADC/SBB
			case X86IntrinsicType.ADX:
				let cfvts = dag.GetVTList(op.mNode.GetType(0), MVT.i32);
				let vts = dag.GetVTList(op[2].Type, MVT.i32);
				SDValue res = default;
				// If the carry in is zero, then we should just use ADD/SUB instead of
				// ADC/SBB.
				if (SDPattern.IsNullConstant(op[1]))
					res = dag.GetNode(intrData.mOpc1, loc, vts, op[2], op[3]);
				else
				{
					let genCF = dag.GetNode(X86ISD.ADD, loc, cfvts, op[1], dag.GetAllOnesConstant(loc, MVT.i8));
					res = dag.GetNode(intrData.mOpc0, loc, vts, op[2], op[3], genCF.GetValue(1));
				}
				let setCC = GetSetCC(X86.COND_B, res.GetValue(1), loc, dag);
				SDValue[?] results = .(setCC, res);
				return dag.GetMergeValues(results, loc);
			case X86IntrinsicType.CVTPD2PS_MASK, X86IntrinsicType.CVTPD2DQ_MASK, X86IntrinsicType.CVTQQ2PS_MASK, X86IntrinsicType.TRUNCATE_TO_REG:
				let src = op[1];
				let passThru = op[2];
				var mask = op[3];
				if (SDPattern.IsAllOnesConstant(mask))
					return dag.GetNode(intrData.mOpc0, loc, op.Type, src);
				let srcVT = src.SimpleType;
				let maskVT = MVT.Vector(MVT.i1, srcVT.Count);
				mask = GetMaskNode(mask, maskVT, mSubtarget, dag, loc);
				return dag.GetNode(intrData.mOpc1, loc, op.Type, SDValue[?](src, passThru, mask));
			case X86IntrinsicType.TRUNCATE2_TO_REG:
				let src = op[1];
				let src2 = op[2];
				let passThru = op[3];
				var mask = op[4];
				if (SDPattern.IsAllOnesConstant(mask))
					return dag.GetNode(intrData.mOpc0, loc, op.Type, SDValue[?](src, src2));
				let src2VT = src2.SimpleType;
				let maskVT = MVT.Vector(MVT.i1, src2VT.Count);
				mask = GetMaskNode(mask, maskVT, mSubtarget, dag, loc);
				return dag.GetNode(intrData.mOpc1, loc, op.Type, SDValue[?](src, src2, passThru, mask));
			case X86IntrinsicType.CVTPS2PH_MASK:
				let src = op[1];
				var rnd = op[2];
				let passThru = op[3];
				var mask = op[4];
				int rc = 0;
				int32 opc = intrData.mOpc0;
				let sae = src.Type.Is512BitVector && (IsRoundModeSAEToX(rnd, ref rc) || IsRoundModeSAE(rnd));
				if (sae)
				{
					opc = X86ISD.CVTPS2PH_SAE;
					rnd = dag.GetTargetConstant((uint64)rc, loc, MVT.i32);
				}
				if (SDPattern.IsAllOnesConstant(mask))
					return dag.GetNode(opc, loc, op.Type, src, rnd);
				if (sae)
					opc = X86ISD.MCVTPS2PH_SAE;
				else
					opc = intrData.mOpc1;
				let srcVT = src.SimpleType;
				let maskVT = MVT.Vector(MVT.i1, srcVT.Count);
				mask = GetMaskNode(mask, maskVT, mSubtarget, dag, loc);
				return dag.GetNode(opc, loc, op.Type, src, rnd, passThru, mask);
			case X86IntrinsicType.CVTNEPS2BF16_MASK:
				let src = op[1];
				var passThru = op[2];
				let mask = op[3];
				if (SDPattern.IsBuildVectorAllOnes(mask.mNode))
					return dag.GetNode(intrData.mOpc0, loc, op.Type, src);
				// Break false dependency.
				if (passThru.IsUndef)
					passThru = dag.GetConstant(0, loc, passThru.Type);
				return dag.GetNode(intrData.mOpc1, loc, op.Type, src, passThru, mask);
			default:
				break;
			}
		}
		switch (intNo)
		{
		// Don't custom lower most intrinsics.
		// ptest and testp intrinsics. The intrinsic these come from are designed to
		// return an integer value, not just an instruction so lower it to the ptest
		// or testp pattern and a setcc for the result.
		case "llvm.x86.avx512.ktestc.b", "llvm.x86.avx512.ktestc.w", "llvm.x86.avx512.ktestc.d", "llvm.x86.avx512.ktestc.q", "llvm.x86.avx512.ktestz.b",
			"llvm.x86.avx512.ktestz.w", "llvm.x86.avx512.ktestz.d", "llvm.x86.avx512.ktestz.q", "llvm.x86.sse41.ptestz", "llvm.x86.sse41.ptestc",
			"llvm.x86.sse41.ptestnzc", "llvm.x86.avx.ptestz.256", "llvm.x86.avx.ptestc.256", "llvm.x86.avx.ptestnzc.256", "llvm.x86.avx.vtestz.ps",
			"llvm.x86.avx.vtestc.ps", "llvm.x86.avx.vtestnzc.ps", "llvm.x86.avx.vtestz.pd", "llvm.x86.avx.vtestc.pd", "llvm.x86.avx.vtestnzc.pd",
			"llvm.x86.avx.vtestz.ps.256", "llvm.x86.avx.vtestc.ps.256", "llvm.x86.avx.vtestnzc.ps.256", "llvm.x86.avx.vtestz.pd.256",
			"llvm.x86.avx.vtestc.pd.256", "llvm.x86.avx.vtestnzc.pd.256":
			int32 testOpc = X86ISD.PTEST;
			int x86cc = 0;
			switch (intNo)
			{
			case "llvm.x86.avx512.ktestc.b", "llvm.x86.avx512.ktestc.w", "llvm.x86.avx512.ktestc.d", "llvm.x86.avx512.ktestc.q":
				testOpc = X86ISD.KTEST;
				x86cc = X86.COND_B;
			case "llvm.x86.avx512.ktestz.b", "llvm.x86.avx512.ktestz.w", "llvm.x86.avx512.ktestz.d", "llvm.x86.avx512.ktestz.q":
				testOpc = X86ISD.KTEST;
				x86cc = X86.COND_E;
			case "llvm.x86.avx.vtestz.ps", "llvm.x86.avx.vtestz.pd", "llvm.x86.avx.vtestz.ps.256", "llvm.x86.avx.vtestz.pd.256":
				testOpc = X86ISD.TESTP;
				fallthrough;
			case "llvm.x86.sse41.ptestz", "llvm.x86.avx.ptestz.256":
				x86cc = X86.COND_E;
			case "llvm.x86.avx.vtestc.ps", "llvm.x86.avx.vtestc.pd", "llvm.x86.avx.vtestc.ps.256", "llvm.x86.avx.vtestc.pd.256":
				testOpc = X86ISD.TESTP;
				fallthrough;
			case "llvm.x86.sse41.ptestc", "llvm.x86.avx.ptestc.256":
				x86cc = X86.COND_B;
			case "llvm.x86.avx.vtestnzc.ps", "llvm.x86.avx.vtestnzc.pd", "llvm.x86.avx.vtestnzc.ps.256", "llvm.x86.avx.vtestnzc.pd.256":
				testOpc = X86ISD.TESTP;
				fallthrough;
			case "llvm.x86.sse41.ptestnzc", "llvm.x86.avx.ptestnzc.256":
				x86cc = X86.COND_A;
			default:
				Runtime.FatalError("Bad fallthrough in Intrinsic lowering.");
			}
			let lhs = op[1];
			let rhs = op[2];
			let test = dag.GetNode(testOpc, loc, MVT.i32, lhs, rhs);
			let setCC = GetSetCC(x86cc, test, loc, dag);
			return dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, setCC);
		case "llvm.x86.sse42.pcmpistria128", "llvm.x86.sse42.pcmpestria128", "llvm.x86.sse42.pcmpistric128", "llvm.x86.sse42.pcmpestric128",
			"llvm.x86.sse42.pcmpistrio128", "llvm.x86.sse42.pcmpestrio128", "llvm.x86.sse42.pcmpistris128", "llvm.x86.sse42.pcmpestris128",
			"llvm.x86.sse42.pcmpistriz128", "llvm.x86.sse42.pcmpestriz128":
			int32 opcode = 0;
			int x86cc = 0;
			switch (intNo)
			{
			// Can't reach here.
			case "llvm.x86.sse42.pcmpistria128":
				opcode = X86ISD.PCMPISTR;
				x86cc = X86.COND_A;
			case "llvm.x86.sse42.pcmpestria128":
				opcode = X86ISD.PCMPESTR;
				x86cc = X86.COND_A;
			case "llvm.x86.sse42.pcmpistric128":
				opcode = X86ISD.PCMPISTR;
				x86cc = X86.COND_B;
			case "llvm.x86.sse42.pcmpestric128":
				opcode = X86ISD.PCMPESTR;
				x86cc = X86.COND_B;
			case "llvm.x86.sse42.pcmpistrio128":
				opcode = X86ISD.PCMPISTR;
				x86cc = X86.COND_O;
			case "llvm.x86.sse42.pcmpestrio128":
				opcode = X86ISD.PCMPESTR;
				x86cc = X86.COND_O;
			case "llvm.x86.sse42.pcmpistris128":
				opcode = X86ISD.PCMPISTR;
				x86cc = X86.COND_S;
			case "llvm.x86.sse42.pcmpestris128":
				opcode = X86ISD.PCMPESTR;
				x86cc = X86.COND_S;
			case "llvm.x86.sse42.pcmpistriz128":
				opcode = X86ISD.PCMPISTR;
				x86cc = X86.COND_E;
			case "llvm.x86.sse42.pcmpestriz128":
				opcode = X86ISD.PCMPESTR;
				x86cc = X86.COND_E;
			default:
				Runtime.FatalError("Impossible intrinsic");
			}
			let newOps = scope List<SDValue>(op.mNode.Operands.Skip(1));
			let vts = dag.GetVTList(MVT.i32, MVT.v16i8, MVT.i32);
			let pcmp = dag.GetNode(opcode, loc, vts, newOps).GetValue(2);
			let setCC = GetSetCC(x86cc, pcmp, loc, dag);
			return dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, setCC);
		case "llvm.x86.sse42.pcmpistri128", "llvm.x86.sse42.pcmpestri128":
			int32 opcode = 0;
			if (intNo == "llvm.x86.sse42.pcmpistri128")
				opcode = X86ISD.PCMPISTR;
			else
				opcode = X86ISD.PCMPESTR;
			let newOps = scope List<SDValue>(op.mNode.Operands.Skip(1));
			let vts = dag.GetVTList(MVT.i32, MVT.v16i8, MVT.i32);
			return dag.GetNode(opcode, loc, vts, newOps);
		case "llvm.x86.sse42.pcmpistrm128", "llvm.x86.sse42.pcmpestrm128":
			int32 opcode = 0;
			if (intNo == "llvm.x86.sse42.pcmpistrm128")
				opcode = X86ISD.PCMPISTR;
			else
				opcode = X86ISD.PCMPESTR;
			let newOps = scope List<SDValue>(op.mNode.Operands.Skip(1));
			let vts = dag.GetVTList(MVT.i32, MVT.v16i8, MVT.i32);
			return dag.GetNode(opcode, loc, vts, newOps).GetValue(1);
		case "llvm.eh.sjlj.lsda":
			let func = dag.mMF;
			let table = func.mContext.GetOrCreateSymbol(scope $"GCC_except_table{func.mNumber}");
			return dag.GetNode(GetGlobalWrapperKind(null, 0), op, op.Type, dag.GetMCSymbol(table, GetPointerTy(dag.mDataLayout)));
		case "llvm.x86.seh.lsda":
			// Compute the symbol for the LSDA. We know it'll get emitted later.
			let source = (IRFunction)((GlobalAddressSDNode)op.mNode[1].mNode).mGlobal;
			let table = dag.mMF.mContext.GetOrCreateLSDASymbol(DwarfDebug.DropManglingEscape(source.Name));
			// Generate a simple absolute symbol reference. This intrinsic is only supported on 32-bit Windows, which isn't PIC.
			return dag.GetNode(X86ISD.Wrapper, op, op.Type, dag.GetMCSymbol(table, op.Type));
		case "llvm.eh.recoverfp":
			let source = (op.mNode[1].mNode as GlobalAddressSDNode)?.mGlobal as IRFunction;
			if (source == null)
				CodeGenError.Fatal("llvm.eh.recoverfp must take a function as the first argument");
			return RecoverFramePointer(dag, source, op.mNode[2]);
		case "llvm.localaddress":
			// Returns one of the stack, base, or frame pointer registers, depending on which is used to reference local variables.
			let func = dag.mMF;
			let registers = X86RegisterInfo.Of(func);
			MCRegister register;
			if (registers.HasBasePointer(func))
				register = registers.mBasePointer;
			else if (registers.HasStackRealignment(func) || !func.mFrameLowering.HasFP(func))
				register = mSubtarget.IsTarget64BitLP64 ? X86.RSP : X86.ESP;
			else
				register = mSubtarget.IsTarget64BitLP64 ? X86.RBP : X86.EBP;
			return dag.GetCopyFromReg(dag.EntryNode, op, Register(register), op.Type);
		case "llvm.x86.avx512.vp2intersect.q.512", "llvm.x86.avx512.vp2intersect.q.256", "llvm.x86.avx512.vp2intersect.q.128",
			"llvm.x86.avx512.vp2intersect.d.512", "llvm.x86.avx512.vp2intersect.d.256", "llvm.x86.avx512.vp2intersect.d.128":
			SDLoc loc = op;
			let maskVT = op.SimpleType;
			let vts = dag.GetVTList(MVT.Untyped, MVT.Other);
			let operation = dag.GetNode(X86ISD.VP2INTERSECT, loc, vts, op[1], op[2]);
			let result0 = dag.GetTargetExtractSubreg(X86.sub_mask_0, loc, maskVT, operation);
			let result1 = dag.GetTargetExtractSubreg(X86.sub_mask_1, loc, maskVT, operation);
			return dag.GetMergeValues(SDValue[?](result0, result1), loc);
		case "llvm.x86.mmx.pslli.w", "llvm.x86.mmx.pslli.d", "llvm.x86.mmx.pslli.q", "llvm.x86.mmx.psrli.w", "llvm.x86.mmx.psrli.d", "llvm.x86.mmx.psrli.q",
			"llvm.x86.mmx.psrai.w", "llvm.x86.mmx.psrai.d":
			SDLoc loc = op;
			var shAmt = op[2];
			// If the argument is a constant, convert it to a target constant.
			if (let c = shAmt.mNode as ConstantSDNode)
			{
				// Clamp out of bounds shift amounts since they will otherwise be masked
				// to 8-bits which may make it no longer out of bounds.
				int shiftAmount = (int)c.APIntValue.LimitedValue(255);
				if (shiftAmount == 0)
					return op[1];
				return dag.GetNode(ISD.INTRINSIC_WO_CHAIN, loc, op.Type, op[0], op[1], dag.GetTargetConstant((uint64)shiftAmount, loc, MVT.i32));
			}
			StringView newIntrinsic = "";
			switch (intNo)
			{
			// Can't reach here.
			case "llvm.x86.mmx.pslli.w":
				newIntrinsic = "llvm.x86.mmx.psll.w";
			case "llvm.x86.mmx.pslli.d":
				newIntrinsic = "llvm.x86.mmx.psll.d";
			case "llvm.x86.mmx.pslli.q":
				newIntrinsic = "llvm.x86.mmx.psll.q";
			case "llvm.x86.mmx.psrli.w":
				newIntrinsic = "llvm.x86.mmx.psrl.w";
			case "llvm.x86.mmx.psrli.d":
				newIntrinsic = "llvm.x86.mmx.psrl.d";
			case "llvm.x86.mmx.psrli.q":
				newIntrinsic = "llvm.x86.mmx.psrl.q";
			case "llvm.x86.mmx.psrai.w":
				newIntrinsic = "llvm.x86.mmx.psra.w";
			case "llvm.x86.mmx.psrai.d":
				newIntrinsic = "llvm.x86.mmx.psra.d";
			default:
				Runtime.FatalError("Impossible intrinsic");
			}
			// The vector shift intrinsics with scalars uses 32b shift amounts but
			// the sse2/mmx shift instructions reads 64 bits. Copy the 32 bits to an
			// MMX register.
			shAmt = dag.GetNode(X86ISD.MMX_MOVW2D, loc, MVT.x86mmx, shAmt);
			return dag.GetNode(ISD.INTRINSIC_WO_CHAIN, loc, op.Type, dag.GetTargetConstant(IntrinsicNumber(newIntrinsic), loc, GetPointerTy(dag.mDataLayout)), op[1], shAmt);
		case "llvm.thread.pointer":
			if (mSubtarget.IsTargetELF)
			{
				SDLoc loc = op;
				let ptrVT = op.Type;
				// Get the Thread Pointer, which is %gs:0 (32-bit) or %fs:0 (64-bit).
				let ptr = NullPointer(dag, mSubtarget.Is64Bit ? X86AS.FS : X86AS.GS);
				return dag.GetLoad(ptrVT, loc, dag.EntryNode, dag.GetIntPtrConstant(0, loc), MachinePointerInfo(ptr));
			}
			CodeGenError.Fatal("Target OS doesn't support __builtin_thread_pointer() yet.");
		default:
			return default;
		}
	}
}
