// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Helper to determine if we can convert an integer comparison to a float
	/// comparison byt casting the operands.
	static int32? CastIntSETCCtoFP(MVT type, CondCode cc, int numSignificantBitsLHS, int numSignificantBitsRHS)
	{
		let svt = type.Scalar;
		// TODO: Handle bitcastable integers.
		// For cvt + signed compare we need lhs and rhs to be exactly representable as
		// a fp value.
		let fpPrec = EVT(svt).FloatKind.Precision;
		if ((fpPrec >= numSignificantBitsLHS) && (fpPrec >= numSignificantBitsRHS))
			return ISD.SINT_TO_FP;
		return null;
	}

	/// Helper that combines an array of subvector ops as if they were the operands
	/// of a ISD::CONCAT_VECTORS node, but may have come from another source (e.g.
	/// ISD::INSERT_SUBVECTOR). The ops are assumed to be of the same type.
	static SDValue CombineConcatVectorOps(SDLoc loc, MVT type, Span<SDValue> ops, SelectionDAG dag, X86Subtarget subtarget, int depth = 0)
	{
		var ops;
		int eltSizeInBits = type.ScalarBits;
		if (AllOf(ops, scope (op) => op.IsUndef))
			return dag.GetUndef(type);
		if (AllOf(ops, scope (op) => op.IsUndef || SDPattern.IsBuildVectorAllZeros(op.mNode)))
			return GetZeroVector(type, subtarget, dag, loc);
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		// Limit search depth.
		var op0 = ops[0];
		let isSplat = AllOf(ops, scope (op) => op == op0);
		let numOps = ops.Count;
		let tli = dag.mTLI;
		let ctx = dag.mContext;
		// Repeated subvectors.
		if (isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.HasAVX512)))
		{
			// If this broadcast is inserted into both halves, use a larger broadcast.
			if (op0.Opcode == X86ISD.VBROADCAST)
				return dag.GetNode(op0.Opcode, loc, type, op0[0]);
			// concat_vectors(movddup(x),movddup(x)) -> broadcast(x)
			if ((op0.Opcode == X86ISD.MOVDDUP) && (type == MVT.v4f64) && (subtarget.HasAVX2 || MayFoldLoadIntoBroadcastFromMem(op0[0], type.Scalar, subtarget)))
				return dag.GetNode(X86ISD.VBROADCAST, loc, type, dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f64, op0[0], dag.GetVectorIdxConstant(0, loc)));
			// concat_vectors(scalar_to_vector(x),scalar_to_vector(x)) -> broadcast(x)
			if ((op0.Opcode == ISD.SCALAR_TO_VECTOR) && (subtarget.HasAVX2 || ((eltSizeInBits >= 32) && X86ISelHelpers.MayFoldLoad(op0[0], subtarget))) &&
				(op0[0].Type == type.Scalar))
				return dag.GetNode(X86ISD.VBROADCAST, loc, type, op0[0]);
			// concat_vectors(extract_subvector(splat(x)),
			//                extract_subvector(splat(x))) -> splat(x)
			// concat_vectors(extract_subvector(subv_broadcast(x)),
			//                extract_subvector(subv_broadcast(x))) -> subv_broadcast(x)
			if ((op0.Opcode == ISD.EXTRACT_SUBVECTOR) && (op0[0].Type == type))
			{
				var srcVec = op0[0];
				if (dag.IsSplatValue(srcVec, false))
					return srcVec;
				if ((srcVec.Opcode == X86ISD.SUBV_BROADCAST_LOAD) && (op0.Type == ((MemSDNode)srcVec.mNode).mMemoryVT))
					return srcVec;
			}
			// concat_vectors(permq(x),permq(x)) -> permq(concat_vectors(x,x))
			if ((op0.Opcode == X86ISD.VPERMI) && subtarget.UseAVX512Regs && !X86ISelHelpers.MayFoldLoad(op0[0], subtarget))
				return dag.GetNode(op0.Opcode, loc, type, dag.GetNode(ISD.CONCAT_VECTORS, loc, type, op0[0], op0[0]), op0[1]);
		}
		// TODO: This should go in combineX86ShufflesRecursively eventually.
		if (numOps == 2)
		{
			let src0 = SDPattern.PeekThroughBitcasts(ops[0]);
			let src1 = SDPattern.PeekThroughBitcasts(ops[1]);
			if ((src0.Opcode == ISD.EXTRACT_SUBVECTOR) && (src1.Opcode == ISD.EXTRACT_SUBVECTOR))
			{
				let srcVT0 = src0[0].Type;
				let srcVT1 = src1[0].Type;
				let numSrcElts0 = srcVT0.Count;
				let numSrcElts1 = srcVT1.Count;
				let srcIdx0 = src0.GetConstantOperandAPInt(1);
				let srcIdx1 = src1.GetConstantOperandAPInt(1);
				// concat(extract_subvector(v0), extract_subvector(v1)) -> vperm2x128.
				// Only concat of subvector high halves which vperm2x128 is best at or if
				// it should fold into a subvector broadcast.
				if (type.Is256BitVector && srcVT0.Is256BitVector && srcVT1.Is256BitVector)
				{
					if (((srcIdx0 == ((uint64)(numSrcElts0 / 2))) && (srcIdx1 == ((uint64)(numSrcElts1 / 2)))) || (isSplat && SDPattern.IsNormalLoad(src0[0].mNode)))
					{
						int index = 0;
						index |= (srcIdx0 == 0) ? 0x00 : 0x01;
						index |= (srcIdx1 == 0) ? 0x20 : 0x30;
						return dag.GetNode(X86ISD.VPERM2X128, loc, type, dag.GetBitcast(type, src0[0]), dag.GetBitcast(type, src1[0]), dag.GetTargetConstant((uint64)index,
							loc, MVT.i8));
					}
				}
				// Widen extract_subvector
				// concat(extract_subvector(x,lo), extract_subvector(x,hi))
				// --> extract_subvector(x,lo)
				let numSubElts0 = src0.Type.Count;
				if ((src0[0] == src1[0]) && ((srcIdx0 == 0) || (srcIdx0 == ((uint64)(numSrcElts0 / 2)))) && (srcIdx1 == (srcIdx0 + ((uint64)numSubElts0))))
					return dag.GetBitcast(type, ExtractSubVector(src0[0], (int)src0.GetConstantOperand(1), dag, loc, type.Bits));
			}
		}
		// Repeated opcode.
		// TODO - combineX86ShufflesRecursively should handle shuffle concatenation
		// but it currently struggles with different vector widths.
		if (AllOf(ops, scope (op) => (op.Opcode == op0.Opcode) && op.HasOneUse))
		{
			SDValue ConcatSubOperand(EVT type, Span<SDValue> subOps, int i)
			{
				let subs = scope List<SDValue>();
				for (let subOp in subOps)
					subs.Add(subOp[i]);
				// Attempt to peek through bitcasts and concat the original subvectors.
				let subVT = SDPattern.PeekThroughBitcasts(subs[0]).Type;
				if (subVT.IsSimple && subVT.IsVector)
				{
					let concatVT = MVT.Vector(subVT.Simple.Scalar, subVT.Count * subs.Count);
					for (var sub in ref subs)
						sub = dag.GetBitcast(subVT, sub);
					let concatSrc = CombineConcatVectorOps(loc, concatVT, subs, dag, subtarget, depth + 1);
					if (concatSrc.IsValid)
						return dag.GetBitcast(type, concatSrc);
					return dag.GetBitcast(type, dag.GetNode(ISD.CONCAT_VECTORS, loc, concatVT, subs));
				}
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, subs);
			}
			bool IsOpConstant(SDValue op) => SDPattern.IsBuildVectorOfConstants(op.mNode) || SDPattern.IsBuildVectorOfConstantFPs(op.mNode);
			bool IsConcatFree(MVT type, Span<SDValue> subOps, int op)
			{
				var subOps;
				var allConstants = true;
				var allSubs = true;
				int vecSize = type.Bits;
				let subOp0 = subOps[0][op];
				if (AllOf(subOps, scope (subOp) => subOp0 == subOp[op]))
				{
					var src = subOp0;
					while ((src.Opcode == ISD.BITCAST) || (src.Opcode == ISD.EXTRACT_SUBVECTOR))
						src = src[0];
					if (SDPattern.IsNormalLoad(src.mNode) || (src.Opcode == X86ISD.VBROADCAST_LOAD) || (src.Opcode == X86ISD.SUBV_BROADCAST_LOAD))
						return true;
				}
				let subs = scope List<SDValue>();
				let e = subOps.Count;
				for (int i = 0; i != e; i++)
				{
					subs.Add(subOps[i][op]);
					let bc = SDPattern.PeekThroughBitcasts(subOps[i][op]);
					int subSize = bc.Bits;
					int eltSize = bc.ScalarBits;
					allConstants &= IsOpConstant(bc);
					allSubs &= (bc.Opcode == ISD.EXTRACT_SUBVECTOR) && (bc[0].Bits == vecSize) && ((bc.GetConstantOperand(1) * (uint64)eltSize) == (uint64)(i * subSize));
				}
				return allConstants || allSubs || dag.DoesNodeExist(ISD.CONCAT_VECTORS, dag.GetVTList(type), subs);
			}
			SDValue CombineSubOperand(MVT type, Span<SDValue> subOps, int i)
			{
				var allConstants = true;
				let subs = scope List<SDValue>();
				for (let subOp in subOps)
				{
					allConstants &= IsOpConstant(SDPattern.PeekThroughBitcasts(subOp[i]));
					subs.Add(subOp[i]);
				}
				if (allConstants || dag.DoesNodeExist(ISD.CONCAT_VECTORS, dag.GetVTList(type), subs))
					return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, subs);
				return CombineConcatVectorOps(loc, type, subs, dag, subtarget, depth + 1);
			}
			int32 opcode = op0.Opcode;
			switch (opcode)
			{
			case ISD.BITCAST:
				// TODO: Support AVX1/AVX2 bitcasts.
				let subOps = scope List<SDValue>();
				for (let subOp in ops)
					subOps.Add(SDPattern.PeekThroughBitcasts(subOp[0]));
				let innerVT = subOps[0].Type;
				int innerSizeInBits = innerVT.ScalarBits;
				if (!isSplat && innerVT.IsSimple && innerVT.IsVector && (subtarget.HasBWI || ((eltSizeInBits >= 32) && (innerSizeInBits >= 32))) &&
					((type.Is256BitVector && subtarget.HasVLX) || (type.Is512BitVector && subtarget.UseAVX512Regs)) &&
					AllOf(subOps, scope (op) => op.Type == innerVT))
				{
					let concatSVT = innerVT.Scalar.Simple;
					let concatVT = MVT.Vector(concatSVT, type.Bits / concatSVT.Bits);
					let concatSrc = CombineConcatVectorOps(loc, concatVT, subOps, dag, subtarget, depth + 1);
					if (concatSrc.IsValid)
						return dag.GetBitcast(type, concatSrc);
				}
			case ISD.VECTOR_SHUFFLE:
				// TODO: Generalize NumOps support.
				if (!isSplat && (numOps == 2) && ((type.Is256BitVector && ((eltSizeInBits >= 32) || subtarget.HasInt256)) || (type.Is512BitVector &&
					subtarget.UseAVX512Regs && ((eltSizeInBits >= 32) || subtarget.UseBWIRegs))))
				{
					var concat0 = CombineSubOperand(type, ops, 0);
					var concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || ((ops[0][0] == ops[1][0]) && (ops[0][1] == ops[1][1]) && subtarget.HasVBMI))
					{
						let numSubElts = op0.Type.Count;
						let newMask = scope List<int32>();
						for (var m in ((ShuffleVectorSDNode)ops[0].mNode).Mask)
							newMask.Add((.)((m >= numSubElts) ? (m + numSubElts) : m));
						for (var m in ((ShuffleVectorSDNode)ops[1].mNode).Mask)
						{
							if (0 <= m)
								m = (.)(((m >= numSubElts) ? (m + numSubElts) : m) + numSubElts);
							newMask.Add(m);
						}
						concat0 = concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0);
						concat1 = concat1.IsValid ? concat1 : ConcatSubOperand(type, ops, 1);
						return dag.GetVectorShuffle(type, loc, concat0, concat1, newMask);
					}
				}
			case X86ISD.VBROADCAST:
				// TODO: 512-bit VBROADCAST concatenation.
				if (!isSplat && AllOf(ops, scope (op) => op[0].Type.Is128BitVector))
				{
					if ((type == MVT.v4f64) || (type == MVT.v4i64))
						return dag.GetNode(X86ISD.UNPCKL, loc, type, ConcatSubOperand(type, ops, 0), ConcatSubOperand(type, ops, 0));
					// TODO: Add pseudo v8i32 PSHUFD handling to AVX1Only targets.
					if ((type == MVT.v8f32) || ((type == MVT.v8i32) && subtarget.HasInt256))
					{
						return dag.GetNode((type == MVT.v8f32) ? X86ISD.VPERMILPI : X86ISD.PSHUFD, loc, type, ConcatSubOperand(type, ops, 0),
							GetV4X86ShuffleImm8ForMask(int32[?](0, 0, 0, 0), loc, dag));
					}
				}
			case X86ISD.MOVDDUP, X86ISD.MOVSHDUP, X86ISD.MOVSLDUP:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0));
			case X86ISD.SHUFP:
				if (!isSplat && ((type == MVT.v8f32) || ((type == MVT.v16f32) && subtarget.UseAVX512Regs)) && AllOf(ops, scope (op) => op[2] == op0[2]))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1), op0[2]);
					}
				}
			case X86ISD.UNPCKH, X86ISD.UNPCKL:
				// TODO: UNPCK should use CombineSubOperand
				// Don't concatenate build_vector patterns.
				if (!isSplat && ((type.Is256BitVector && ((eltSizeInBits >= 32) || subtarget.HasInt256)) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))) && NoneOf(ops,
					scope (op) => (SDPattern.PeekThroughBitcasts(op[0]).Opcode == ISD.SCALAR_TO_VECTOR) ||
					(SDPattern.PeekThroughBitcasts(op[1]).Opcode == ISD.SCALAR_TO_VECTOR)))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || (subtarget.HasInt256 && (eltSizeInBits == 64)))
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			case X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.PSHUFD:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))) && AllOf(ops, scope (op) => op[1] == op0[1]))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), op0[1]);
				fallthrough;
			case X86ISD.VPERMILPI:
				if (!isSplat && (eltSizeInBits == 32) && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)) &&
					AllOf(ops, scope (op) => op0[1] == op[1]))
				{
					let floatVT = MVT.Vector(MVT.f32, type.Count);
					var res = dag.GetBitcast(floatVT, ConcatSubOperand(type, ops, 0));
					res = dag.GetNode(X86ISD.VPERMILPI, loc, floatVT, res, op0[1]);
					return dag.GetBitcast(type, res);
				}
			case X86ISD.VPERMILPV:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			case X86ISD.PSHUFB, X86ISD.PSADBW, X86ISD.VPMADDUBSW, X86ISD.VPMADDWD:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseBWIRegs)))
				{
					var srcVT = op0[0].SimpleType;
					srcVT = MVT.Vector(srcVT.Scalar, numOps * srcVT.Count);
					let concat0 = CombineSubOperand(srcVT, ops, 0);
					let concat1 = CombineSubOperand(srcVT, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(srcVT, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(srcVT, ops, 1));
					}
				}
			case X86ISD.VPERMV:
				if (!isSplat && (numOps == 2) && (type.Is512BitVector && subtarget.UseAVX512Regs))
				{
					let opVT = op0.SimpleType;
					let numSrcElts = opVT.Count;
					let concatMask = scope List<int32>();
					for (int i = 0; i != numOps; i++)
					{
						let subMask = scope List<int32>();
						let subOps = scope List<SDValue>();
						if (!GetTargetShuffleMask(ops[i], false, subOps, subMask))
							break;
						for (var m in subMask)
						{
							if (0 <= m)
								m += (.)(i * numSrcElts);
							concatMask.Add(m);
						}
					}
					if (concatMask.Count == (numOps * numSrcElts))
						return LowerShuffleWithPERMV(loc, type, concatMask, ConcatSubOperand(type, ops, 1), dag.GetUndef(type), subtarget, dag);
				}
			case X86ISD.VPERMV3:
				if (!isSplat && (numOps == 2) && (type.Is512BitVector && subtarget.UseAVX512Regs))
				{
					let opVT = op0.SimpleType;
					let numSrcElts = opVT.Count;
					let concatMask = scope List<int32>();
					for (int i = 0; i != numOps; i++)
					{
						let subMask = scope List<int32>();
						let subOps = scope List<SDValue>();
						if (!GetTargetShuffleMask(ops[i], false, subOps, subMask))
							break;
						for (var m in subMask)
						{
							if (0 <= m)
							{
								int src = (m < numSrcElts) ? 0 : 2;
								m += (.)((m < numSrcElts) ? 0 : numSrcElts);
								// Reference the lowest sub if the upper sub is the same.
								if (ops[0][src] != ops[i][src])
									m += (.)(i * numSrcElts);
							}
							concatMask.Add(m);
						}
					}
					if (concatMask.Count == (numOps * numSrcElts))
					{
						let concat0 = CombineSubOperand(type, ops, 0);
						let concat1 = CombineSubOperand(type, ops, 2);
						if (concat0.IsValid || concat1.IsValid)
						{
							return LowerShuffleWithPERMV(loc, type, concatMask, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
								concat1 : ConcatSubOperand(type, ops, 2), subtarget, dag);
						}
					}
				}
			case X86ISD.VPERM2X128:
				if (!isSplat && type.Is512BitVector && subtarget.UseAVX512Regs)
				{
					int imm0 = (int)ops[0].GetConstantOperand(2);
					int imm1 = (int)ops[1].GetConstantOperand(2);
					// TODO: Handle zero'd subvectors.
					if (((imm0 & 0x88) == 0) && ((imm1 & 0x88) == 0))
					{
						int32[?] mask = .((.)(imm0 & 0x03), (.)((imm0 >> 4) & 0x3), (.)(imm1 & 0x03), (.)((imm1 >> 4) & 0x3));
						let shuffleVT = type.IsFloatingPoint ? MVT.v8f64 : MVT.v8i64;
						let lhs = ConcatSubVectors(ops[0][0], ops[0][1], dag, loc);
						let rhs = ConcatSubVectors(ops[1][0], ops[1][1], dag, loc);
						let res = dag.GetNode(X86ISD.SHUF128, loc, shuffleVT, dag.GetBitcast(shuffleVT, lhs), dag.GetBitcast(shuffleVT, rhs), GetV4X86ShuffleImm8ForMask(mask,
							loc, dag));
						return dag.GetBitcast(type, res);
					}
				}
			case X86ISD.SHUF128:
				if (!isSplat && (numOps == 2) && type.Is512BitVector)
				{
					int imm0 = (int)ops[0].GetConstantOperand(2);
					int imm1 = (int)ops[1].GetConstantOperand(2);
					int imm = ((((((imm0 & 1) << 0) | ((imm0 & 2) << 1)) | 0x08) | ((imm1 & 1) << 4)) | ((imm1 & 2) << 5)) | 0x80;
					let lhs = ConcatSubVectors(ops[0][0], ops[0][1], dag, loc);
					let rhs = ConcatSubVectors(ops[1][0], ops[1][1], dag, loc);
					return dag.GetNode(X86ISD.SHUF128, loc, type, lhs, rhs, dag.GetTargetConstant((uint64)imm, loc, MVT.i8));
				}
			case ISD.TRUNCATE:
				if (!isSplat && (numOps == 2) && type.Is256BitVector)
				{
					let srcVT = ops[0][0].Type;
					if (srcVT.Is256BitVector && srcVT.IsSimple && (srcVT == ops[1][0].Type) && subtarget.UseAVX512Regs && (subtarget.PreferVectorWidth >= 512) &&
						((srcVT.ScalarBits > 16) || subtarget.UseBWIRegs))
					{
						let newSrcVT = srcVT.DoubleCount;
						return dag.GetNode(ISD.TRUNCATE, loc, type, ConcatSubOperand(newSrcVT, ops, 0));
					}
				}
			case ISD.ANY_EXTEND, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
				if (!isSplat && (numOps == 2) && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))))
				{
					let srcVT = ops[0][0].Type;
					if (srcVT.IsSimple && srcVT.Is128BitVector && (srcVT == ops[1][0].Type))
					{
						let newSrcVT = srcVT.DoubleCount;
						return dag.GetNode(opcode, loc, type, ConcatSubOperand(newSrcVT, ops, 0));
					}
				}
			case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
				// TODO: Handle ANY_EXTEND_INREG combos with SIGN/ZERO_EXTEND_INREG.
				if (!isSplat && (numOps == 2) && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))) && ops[0][0].Type.Is128BitVector && (ops[0][0].Type == ops[1][0].Type))
				{
					let srcVT = ops[0][0].Type;
					let numElts = type.Count;
					let unpackSVT = MVT.Integer(srcVT.ScalarBits * (numElts / 2));
					let unpackVT = MVT.Vector(unpackSVT, 128 / unpackSVT.ScalarBits);
					let unpack = dag.GetNode(X86ISD.UNPCKL, loc, unpackVT, dag.GetBitcast(unpackVT, ops[0][0]), dag.GetBitcast(unpackVT, ops[1][0]));
					return GetEXTENDVECTORINREG(opcode, loc, type, dag.GetBitcast(srcVT, unpack), dag);
				}
			case X86ISD.VSHLI, X86ISD.VSRLI:
				if ((type == MVT.v4i64) && !subtarget.HasInt256 && AllOf(ops, scope (op) => op.GetConstantOperandAPInt(1) == 32))
				{
					var res = CombineSubOperand(type, ops, 0);
					if (res.IsValid)
					{
						let zero = GetZeroVector(MVT.v8i32, subtarget, dag, loc);
						res = dag.GetBitcast(MVT.v8i32, res);
						if (opcode == X86ISD.VSHLI)
							res = dag.GetVectorShuffle(MVT.v8i32, loc, res, zero, int32[?](8, 0, 8, 2, 8, 4, 8, 6));
						else
							res = dag.GetVectorShuffle(MVT.v8i32, loc, res, zero, int32[?](1, 8, 3, 8, 5, 8, 7, 8));
						return dag.GetBitcast(type, res);
					}
				}
				fallthrough;
			case X86ISD.VSRAI, X86ISD.VSHL, X86ISD.VSRL, X86ISD.VSRA:
				if (((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))) && AllOf(ops, scope (op) => op0[1] == op[1]))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), op0[1]);
			case X86ISD.VPERMI, X86ISD.VROTLI, X86ISD.VROTRI:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasVLX) || (type.Is512BitVector && subtarget.UseAVX512Regs)) &&
					AllOf(ops, scope (op) => op0[1] == op[1]))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), op0[1]);
			case ISD.AND, ISD.OR, ISD.XOR, X86ISD.ANDNP:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs) || ((eltSizeInBits == 1) && tli.IsTypeLegal(type))))
				{
					// Don't concatenate root AVX1 NOT patterns.
					// TODO: Allow NOT folding if Concat0 succeeds.
					if ((opcode == ISD.XOR) && (depth == 0) && !subtarget.HasInt256 && AllOf(ops, scope (x) => SDPattern.IsBuildVectorAllOnes(x[1].mNode)))
						break;
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || ((eltSizeInBits != 1) && subtarget.UseAVX512Regs))
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			case X86ISD.PCMPEQ, X86ISD.PCMPGT:
				if (!isSplat && type.Is256BitVector && subtarget.HasInt256)
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
					break;
				}
				if (!isSplat && (type == MVT.v8i32))
				{
					// Without AVX2, see if we can cast the values to v8f32 and use fcmp.
					// TODO: Handle v4f64 as well?
					int maxSigBitsLHS = 0;
					int maxSigBitsRHS = 0;
					for (int i = 0; i != numOps; i++)
					{
						maxSigBitsLHS = Math.Max(maxSigBitsLHS, dag.ComputeMaxSignificantBits(ops[i][0]));
						maxSigBitsRHS = Math.Max(maxSigBitsRHS, dag.ComputeMaxSignificantBits(ops[i][1]));
						if ((maxSigBitsLHS == eltSizeInBits) && (maxSigBitsRHS == eltSizeInBits))
							break;
					}
					let icc = (opcode == X86ISD.PCMPEQ) ? CondCode.SETEQ : CondCode.SETGT;
					let fcc = (opcode == X86ISD.PCMPEQ) ? CondCode.SETOEQ : CondCode.SETOGT;
					let fpSVT = MVT.FloatingPoint(eltSizeInBits);
					let fpVT = MVT.Vector(fpSVT, type.Count);
					let castOpc = CastIntSETCCtoFP(fpVT, icc, maxSigBitsLHS, maxSigBitsRHS);
					if (castOpc.HasValue)
					{
						var lhs = CombineSubOperand(type, ops, 0);
						var rhs = CombineSubOperand(type, ops, 1);
						lhs = lhs.IsValid ? lhs : ConcatSubOperand(type, ops, 0);
						rhs = rhs.IsValid ? rhs : ConcatSubOperand(type, ops, 1);
						lhs = dag.GetNode((.)castOpc.Value, loc, fpVT, lhs);
						rhs = dag.GetNode((.)castOpc.Value, loc, fpVT, rhs);
						bool isAlwaysSignaling = false;
						let fsetcc = TranslateX86FSETCC(fcc, ref lhs, ref rhs, ref isAlwaysSignaling);
						return dag.GetBitcast(type, dag.GetNode(X86ISD.CMPP, loc, fpVT, lhs, rhs, dag.GetTargetConstant((uint64)fsetcc, loc, MVT.i8)));
					}
				}
			case ISD.SETCC, X86ISD.CMPM:
				if (!isSplat && (eltSizeInBits == 1) && AllOf(ops, scope (op) => (op0[0].Type == op[0].Type) && (op0[2] == op[2])))
				{
					let srcVT = op0[0].Type;
					let newSrcVT = EVT.Vector(srcVT.Scalar, numOps * srcVT.Count, srcVT.IsScalableVector);
					int srcSizeInBits = srcVT.ScalarBits;
					if (tli.IsTypeLegal(type) && tli.IsTypeLegal(newSrcVT) && (newSrcVT.Is256BitVector || (newSrcVT.Is512BitVector && subtarget.UseAVX512Regs &&
						((srcSizeInBits >= 32) || subtarget.UseBWIRegs))))
					{
						let lhs = CombineSubOperand(newSrcVT.Simple, ops, 0);
						let rhs = CombineSubOperand(newSrcVT.Simple, ops, 1);
						if (lhs.IsValid || rhs.IsValid)
						{
							return dag.GetNode(opcode, loc, type, lhs.IsValid ? lhs : ConcatSubOperand(newSrcVT, ops, 0), rhs.IsValid ?
								rhs : ConcatSubOperand(newSrcVT, ops, 1), op0[2]);
						}
					}
				}
			case ISD.CTPOP, ISD.CTTZ, ISD.CTLZ, ISD.CTTZ_ZERO_UNDEF, ISD.CTLZ_ZERO_UNDEF:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseBWIRegs)))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0));
			case X86ISD.GF2P8AFFINEQB:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)) && AllOf(ops, scope (op) => op0[2] == op[2]))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), ConcatSubOperand(type, ops, 1), op0[2]);
			case ISD.ADD, ISD.SUB, ISD.MUL, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseAVX512Regs &&
					((eltSizeInBits >= 32) || subtarget.UseBWIRegs))))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || AllOf(ops, scope (op) => op[0] == op[1]))
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			// Due to VADD, VSUB, VMUL can executed on more ports than VINSERT and
			// their latency are short, so here we don't replace them unless we won't
			// introduce extra VINSERT.
			case ISD.FADD, ISD.FSUB, ISD.FMUL, X86ISD.FMAX, X86ISD.FMIN:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || AllOf(ops, scope (op) => op[0] == op[1]))
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			// Always prefer to concatenate high latency FDIV instructions.
			case ISD.FDIV:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), ConcatSubOperand(type, ops, 1));
			case ISD.FMA, X86ISD.FMSUB, X86ISD.FNMSUB, X86ISD.FNMADD:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
				{
					// Only concat FMA triops if only a single op will require actual
					// concatenation - the others must be free (const etc.)
					let isFree0 = IsConcatFree(type, ops, 0);
					let isFree1 = IsConcatFree(type, ops, 1);
					let isFree2 = IsConcatFree(type, ops, 2);
					int numFree = BitIf(isFree0, 0) + BitIf(isFree1, 0) + BitIf(isFree2, 0);
					if (numFree != 0)
					{
						let concat0 = isFree0 ? SDValue() : CombineSubOperand(type, ops, 0);
						let concat1 = isFree1 ? SDValue() : CombineSubOperand(type, ops, 1);
						let concat2 = isFree2 ? SDValue() : CombineSubOperand(type, ops, 2);
						let selfMul = AllOf(ops, scope (op) => op[0] == op[1]);
						// Check for accumulative FMA patterns where we share a concat.
						// e.g. FMA(FMA(X,Y,Z),Y,W)
						// TODO: We should be doing this generally as part of the recursion.
						var inner0 = !isFree0 && !concat0.IsValid;
						var inner1 = !isFree1 && !concat1.IsValid;
						for (let op in ops)
						{
							bool IsAnyFMA(int32 opc) => (opc == ISD.FMA) || (opc == X86ISD.FMSUB) || (opc == X86ISD.FNMSUB) || (opc == X86ISD.FNMADD);
							inner0 &= IsAnyFMA(op[1].Opcode) && ((op[1][0] == op[0]) || (op[1][1] == op[0]));
							inner1 &= IsAnyFMA(op[0].Opcode) && ((op[0][0] == op[1]) || (op[0][1] == op[1]));
						}
						if (concat0.IsValid || inner0 || concat1.IsValid || inner1 || concat2.IsValid || (numFree >= 2) || selfMul)
						{
							return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
								concat1 : ConcatSubOperand(type, ops, 1), concat2.IsValid ? concat2 : ConcatSubOperand(type, ops, 2));
						}
					}
				}
			case ISD.FNEG, ISD.FSQRT, ISD.FCEIL, ISD.FTRUNC, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FFLOOR:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0));
			case X86ISD.FRCP, X86ISD.FRSQRT:
				if (!isSplat && type.Is256BitVector)
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0));
			case X86ISD.VRNDSCALE:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)) && AllOf(ops, scope (op) => op0[1] == op[1]))
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(type, ops, 0), op0[1]);
			case ISD.SINT_TO_FP, X86ISD.CVTP2SI, X86ISD.CVTTP2SI:
				if (!isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)) &&
					AllOf(ops, scope (op) => op[0].ScalarBits == type.ScalarBits))
				{
					// TODO: Add handling for different sized src/dst elements.
					let srcVT = op0[0].Type;
					let newSrcVT = EVT.Vector(srcVT.Scalar, numOps * srcVT.Count, srcVT.IsScalableVector);
					return dag.GetNode(opcode, loc, type, ConcatSubOperand(newSrcVT, ops, 0));
				}
			case X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB:
				if (!isSplat && type.Is256BitVector && (type.IsFloatingPoint || subtarget.HasInt256))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1));
					}
				}
			case X86ISD.PACKSS, X86ISD.PACKUS:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseBWIRegs)))
				{
					var srcVT = op0[0].SimpleType;
					srcVT = MVT.Vector(srcVT.Scalar, numOps * srcVT.Count);
					let concat0 = CombineSubOperand(srcVT, ops, 0);
					let concat1 = CombineSubOperand(srcVT, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(srcVT, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(srcVT, ops, 1));
					}
				}
			case X86ISD.VSHLD, X86ISD.VSHRD, X86ISD.PALIGNR:
				if (!isSplat && ((type.Is256BitVector && subtarget.HasInt256) || (type.Is512BitVector && subtarget.UseBWIRegs)) &&
					AllOf(ops, scope (op) => op0[2] == op[2]))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1), op0[2]);
					}
				}
			case X86ISD.BLENDI:
				if (type.Is256BitVector && (numOps == 2) && ((eltSizeInBits >= 32) || (subtarget.HasInt256 && (ops[0][2] == ops[1][2]))))
				{
					let concat0 = CombineSubOperand(type, ops, 0);
					let concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid)
					{
						let numElts = type.Count;
						var mask = GetBLENDIBlendMask(ops[0]).ZExt(numElts);
						mask.InsertBits(GetBLENDIBlendMask(ops[1]), numElts / 2);
						mask = mask.ZExtOrTrunc(8);
						return dag.GetNode(opcode, loc, type, concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0), concat1.IsValid ?
							concat1 : ConcatSubOperand(type, ops, 1), dag.GetTargetConstant(mask, loc, MVT.i8));
					}
				}
				// TODO: BWI targets should only use CombineSubOperand.
				if (((type.Is256BitVector && subtarget.HasVLX) || (type.Is512BitVector && subtarget.UseAVX512Regs)) && ((eltSizeInBits >= 32) || subtarget.UseBWIRegs))
				{
					var concat0 = CombineSubOperand(type, ops, 0);
					var concat1 = CombineSubOperand(type, ops, 1);
					if (concat0.IsValid || concat1.IsValid || subtarget.UseBWIRegs)
					{
						let numElts = type.Count;
						var mask = GetBLENDIBlendMask(ops[0]).ZExt(numElts);
						for (int i = 1; i != numOps; i++)
							mask.InsertBits(GetBLENDIBlendMask(ops[i]), i * (numElts / numOps));
						int numMaskBits = (numElts >= 8) ? numElts : 8;
						mask = mask.ZExtOrTrunc(numMaskBits);
						let maskSVT = MVT.Integer(numMaskBits);
						let maskVT = MVT.Vector(MVT.i1, numMaskBits);
						var sel = dag.GetBitcast(maskVT, dag.GetConstant(mask, loc, maskSVT));
						sel = ExtractSubVector(sel, 0, dag, loc, numElts);
						concat0 = concat0.IsValid ? concat0 : ConcatSubOperand(type, ops, 0);
						concat1 = concat1.IsValid ? concat1 : ConcatSubOperand(type, ops, 1);
						return dag.GetSelect(loc, type, sel, concat1, concat0);
					}
				}
			case ISD.VSELECT:
				if (!isSplat && subtarget.HasAVX512 && (type.Is256BitVector || (type.Is512BitVector && subtarget.UseAVX512Regs)) &&
					((eltSizeInBits >= 32) || subtarget.HasBWI))
				{
					var selVT = ops[0][0].Type;
					if (selVT.Scalar == MVT.i1)
					{
						selVT = EVT.Vector(MVT.i1, numOps * selVT.Count, selVT.IsScalableVector);
						if (tli.IsTypeLegal(selVT))
							return dag.GetNode(opcode, loc, type, ConcatSubOperand(selVT.Simple, ops, 0), ConcatSubOperand(type, ops, 1), ConcatSubOperand(type, ops, 2));
					}
				}
				fallthrough;
			case X86ISD.BLENDV:
				if (!isSplat && type.Is256BitVector && (numOps == 2) && ((eltSizeInBits >= 32) || subtarget.HasInt256) && IsConcatFree(type, ops, 1) &&
					IsConcatFree(type, ops, 2))
				{
					var selVT = ops[0][0].Type;
					selVT = selVT.DoubleCount;
					if (tli.IsTypeLegal(selVT))
						return dag.GetNode(opcode, loc, type, ConcatSubOperand(selVT.Simple, ops, 0), ConcatSubOperand(type, ops, 1), ConcatSubOperand(type, ops, 2));
				}
			}
		}
		// Fold subvector loads into one.
		// If needed, look through bitcasts to get to the load.
		if (let firstLd = SDPattern.PeekThroughBitcasts(op0).mNode as LoadSDNode)
		{
			int fast = 0;
			if (tli.AllowsMemoryAccess(ctx, dag.mDataLayout, type, firstLd.mMMO, out fast) && (fast != 0))
			{
				let ld = EltsFromConsecutiveLoads(type, ops, loc, dag, subtarget, false, depth + 1);
				if (ld.IsValid)
					return ld;
			}
		}
		// Attempt to fold target constant loads.
		if (AllOf(ops, scope (op) => GetTargetConstantFromNode(op) != null))
		{
			let eltBits = scope List<APInt>();
			var undefElts = APInt.Zero(type.Count);
			for (int i = 0; i != numOps; i++)
			{
				APInt opUndefElts = default;
				let opEltBits = scope List<APInt>();
				if (!GetTargetConstantBitsFromNode(ops[i], eltSizeInBits, ref opUndefElts, opEltBits, true, false))
					break;
				eltBits.AddRange(opEltBits);
				undefElts.InsertBits(opUndefElts, i * opUndefElts.Width);
			}
			if (eltBits.Count == type.Count)
			{
				let c = GetConstantVector(type, eltBits, undefElts, ctx);
				let pvt = tli.GetPointerTy(dag.mDataLayout);
				let cv = dag.GetConstantPool(c, pvt);
				let mf = dag.mMF;
				let mpi = MachinePointerInfo.ConstantPool(mf);
				let ld = dag.GetLoad(type, loc, dag.EntryNode, cv, mpi);
				let sub = ExtractSubVector(ld, 0, dag, loc, op0.Bits);
				dag.ReplaceAllUsesOfValueWith(op0, sub);
				return ld;
			}
		}
		// If this simple subvector or scalar/subvector broadcast_load is inserted
		// into both halves, use a larger broadcast_load. Update other uses to use
		// an extracted subvector.
		if (isSplat && (type.Is256BitVector || (type.Is512BitVector && subtarget.HasAVX512)))
		{
			if (SDPattern.IsNormalLoad(op0.mNode) || (op0.Opcode == X86ISD.VBROADCAST_LOAD) || (op0.Opcode == X86ISD.SUBV_BROADCAST_LOAD))
			{
				let mem = (MemSDNode)op0.mNode;
				int32 opc = (op0.Opcode == X86ISD.VBROADCAST_LOAD) ? X86ISD.VBROADCAST_LOAD : X86ISD.SUBV_BROADCAST_LOAD;
				let bcastLd = GetBROADCASTLOAD(opc, loc, type, mem.mMemoryVT, mem, 0, dag);
				if (bcastLd.IsValid)
				{
					let bcastSrc = ExtractSubVector(bcastLd, 0, dag, loc, op0.Bits);
					dag.ReplaceAllUsesOfValueWith(op0, bcastSrc);
					return bcastLd;
				}
			}
		}
		// If we're splatting a 128-bit subvector to 512-bits, use SHUF128 directly.
		if (isSplat && (numOps == 4) && type.Is512BitVector && subtarget.UseAVX512Regs)
		{
			let shuffleVT = type.IsFloatingPoint ? MVT.v8f64 : MVT.v8i64;
			var res = WidenSubVector(op0, false, subtarget, dag, loc, 512);
			res = dag.GetBitcast(shuffleVT, res);
			res = dag.GetNode(X86ISD.SHUF128, loc, shuffleVT, res, res, GetV4X86ShuffleImm8ForMask(int32[?](0, 0, 0, 0), loc, dag));
			return dag.GetBitcast(type, res);
		}
		// We can always convert per-lane vXf64 shuffles into VSHUFPD.
		if (!isSplat && (((numOps == 2) && (type == MVT.v4f64)) || ((numOps == 4) && (type == MVT.v8f64) && subtarget.UseAVX512Regs)) &&
			AllOf(ops, scope (op) => op.HasOneUse))
		{
			// Collect the individual per-lane v2f64/v4f64 shuffles.
			let opVT = ops[0].SimpleType;
			let numOpElts = opVT.Count;
			let srcOps = scope List<List<SDValue>>();
			let srcMasks = scope List<List<int32>>();
			bool AreInLaneShuffles()
			{
				for (int i < numOps)
				{
					if (!GetTargetShuffleInputs(ops[i], srcOps[i], srcMasks[i], dag, depth + 1) || Is128BitLaneCrossingShuffleMask(opVT, srcMasks[i]) ||
						AnyOf(srcMasks[i], scope (m) => m < 0) || (srcMasks[i].Count != numOpElts) || !AllOf(srcOps[i], scope (v) => v.Type == opVT))
						return false;
				}
				return true;
			}
			for (int i < numOps)
			{
				srcOps.Add(scope:: List<SDValue>());
				srcMasks.Add(scope:: List<int32>());
			}
			if (AreInLaneShuffles())
			{
				// Concatenate the shuffle masks into SHUFPD mask and collect subops.
				var unary = true;
				int shufpdMask = 0;
				let lhs = scope List<SDValue>()..Resize(numOps);
				let rhs = scope List<SDValue>()..Resize(numOps);
				for (int i = 0; i != numOps; i++)
				{
					lhs[i] = srcOps[i][srcMasks[i][0] / numOpElts];
					rhs[i] = srcOps[i][srcMasks[i][1] / numOpElts];
					unary &= lhs[i] == rhs[i];
					for (int j = 0; j != numOpElts; j++)
						shufpdMask |= (srcMasks[i][j] & 1) << ((i * numOpElts) + j);
				}
				// Concat SHUFPD LHS/RHS operands - if they match then it will become a
				// PERMILPD mask and we can always profitably concatenate them.
				var concat0 = CombineConcatVectorOps(loc, type, lhs, dag, subtarget, depth + 1);
				var concat1 = CombineConcatVectorOps(loc, type, rhs, dag, subtarget, depth + 1);
				if (unary || concat0.IsValid || concat1.IsValid)
				{
					concat0 = concat0.IsValid ? concat0 : dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lhs);
					concat1 = concat1.IsValid ? concat1 : dag.GetNode(ISD.CONCAT_VECTORS, loc, type, rhs);
					return dag.GetNode(X86ISD.SHUFP, loc, type, concat0, concat1, dag.GetTargetConstant((uint64)shufpdMask, loc, MVT.i8));
				}
			}
		}
		return default;
	}
}
