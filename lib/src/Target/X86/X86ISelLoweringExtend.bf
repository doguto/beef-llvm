// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (extensions of integers)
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
	/// If the given FP_TO_SINT (IsSigned) or FP_TO_UINT (!IsSigned) operation
	/// is legal, or has an fp128 or f16 source (which needs to be promoted to f32),
	/// just return an SDValue().
	/// Otherwise it is assumed to be a conversion from one of f32, f64 or f80
	/// to i16, i32 or i64, and we lower it to a legal sequence and return the
	/// result.
	/// f16 must be promoted before using the lowering in this routine.
	/// fp128 does not use this lowering.
	/// If using FIST to compute an unsigned i64, we'll need some fixup
	/// to handle values above the maximum signed i64.  A FIST is always
	/// used for the 32-bit subtarget, but also for f80 on a 64-bit target.
	/// FIXME: This does not generate an invalid exception if the input does not
	/// fit in i32. PR44019
	/// Replace the fp-to-uint32 operation with an fp-to-sint64 FIST.
	/// The low 32 bits of the fist result will have the correct uint32 result.
	/// We lower FP->int64 into FISTP64 followed by a load from a temporary
	/// stack slot.
	/// 0x0 or 0x80000000, for result sign bit adjustment.
	/// Conversion to unsigned i64 is implemented with a select,
	/// depending on whether the source value fits in the range
	/// of a signed i64.  Let Thresh be the FP equivalent of
	/// 0x8000000000000000ULL.
	///  Adjust = (Value >= Thresh) ? 0x80000000 : 0;
	///  FltOfs = (Value >= Thresh) ? 0x80000000 : 0;
	///  FistSrc = (Value - FltOfs);
	///  Fist-to-mem64 FistSrc
	///  Add 0 or 0x800...0ULL to the 64-bit result, which is equivalent
	///  to XOR'ing the high 32 bits with Adjust.
	/// Being a power of 2, Thresh is exactly representable in all FP formats.
	/// For X87 we'd like to use the smallest FP type for this constant, but
	/// for DAG type consistency we have to match the FP operand type.
	/// The rounding mode is irrelevant as the conversion should be exact.
	/// IsSignaling
	/// Our preferred lowering of
	/// (Value >= Thresh) ? 0x8000000000000000ULL : 0
	/// is
	/// (Value >= Thresh) << 63
	/// but since we can get here after LegalOperations, DAGCombine might do the
	/// wrong thing if we create a select. So, directly create the preferred
	/// version.
	/// FIXME This causes a redundant load/store if the SSE-class value is already
	/// in memory, such as if it is on the callstack.
	/// Build the FP_TO_INT*_IN_MEM
	/// If we need an unsigned fixup, XOR the result with adjust.
	static SDValue LowerAVXExtend(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		var inValue = op[0];
		let inVT = inValue.SimpleType;
		int32 opc = op.Opcode;
		int32 extendInVecOpc = SelectionDAG.GetOpcodeExtendVectorInReg(opc);
		if ((type == MVT.v32i16) && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		if (subtarget.HasInt256)
			return op;
		// Optimize vectors in AVX mode:
		//   v8i16 -> v8i32
		//   Use vpmovzwd for 4 lower elements  v8i16 -> v4i32.
		//   Use vpunpckhwd for 4 upper elements  v8i16 -> v4i32.
		//   Concat upper and lower parts.
		//   v4i32 -> v4i64
		//   Use vpmovzdq for 4 lower elements  v4i32 -> v2i64.
		//   Use vpunpckhdq for 4 upper elements  v4i32 -> v2i64.
		//   Concat upper and lower parts.
		let halfVT = type.HalfCount;
		let opLo = dag.GetNode(extendInVecOpc, loc, halfVT, inValue);
		// Short-circuit if we can determine that each 128-bit half is the same value.
		// Otherwise, this is difficult to match and optimize.
		if (let shuf = inValue.mNode as ShuffleVectorSDNode)
		{
			if (HasIdenticalHalvesShuffleMask(shuf.Mask))
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, opLo, opLo);
		}
		let zeroVec = dag.GetConstant(0, loc, inVT);
		let undef = dag.GetUndef(inVT);
		let needZero = opc == ISD.ZERO_EXTEND;
		var opHi = GetUnpackh(dag, loc, inVT, inValue, needZero ? zeroVec : undef);
		opHi = dag.GetBitcast(halfVT, opHi);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, opLo, opHi);
	}

	/// Helper to split and extend a v16i1 mask to v16i8 or v16i16.
	static SDValue SplitAndExtendv16i1(int32 extOpc, MVT type, SDValue inValue, SDLoc loc, SelectionDAG dag)
	{
		var lo = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v8i1, inValue, dag.GetVectorIdxConstant(0, loc));
		var hi = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v8i1, inValue, dag.GetVectorIdxConstant(8, loc));
		lo = dag.GetNode(extOpc, loc, MVT.v8i16, lo);
		hi = dag.GetNode(extOpc, loc, MVT.v8i16, hi);
		let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v16i16, lo, hi);
		return dag.GetNode(ISD.TRUNCATE, loc, type, res);
	}

	static SDValue LowerZEROEXTENDMask(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.mNode.GetSimpleType(0);
		var inValue = op.mNode[0];
		var inVT = inValue.SimpleType;
		var numElts = type.Count;
		// For all vectors, but vXi8 we can just emit a sign_extend and a shift. This
		// avoids a constant pool load.
		if (type.Scalar != MVT.i8)
		{
			let extend = dag.GetNode(ISD.SIGN_EXTEND, loc, type, inValue);
			return dag.GetNode(ISD.SRL, loc, type, extend, dag.GetConstant((uint64)(type.ScalarBits - 1), loc, type));
		}
		// Extend VT if BWI is not supported.
		var extVT = type;
		if (!subtarget.HasBWI)
		{
			// If v16i32 is to be avoided, we'll need to split and concatenate.
			if ((numElts == 16) && !subtarget.CanExtendTo512DQ)
				return SplitAndExtendv16i1(ISD.ZERO_EXTEND, type, inValue, loc, dag);
			extVT = MVT.Vector(MVT.i32, numElts);
		}
		// Widen to 512-bits if VLX is not supported.
		var wideVT = extVT;
		if (!extVT.Is512BitVector && !subtarget.HasVLX)
		{
			numElts *= 512 / extVT.Bits;
			inVT = MVT.Vector(MVT.i1, numElts);
			inValue = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, inVT, dag.GetUndef(inVT), inValue, dag.GetVectorIdxConstant(0, loc));
			wideVT = MVT.Vector(extVT.Scalar, numElts);
		}
		let one = dag.GetConstant(1, loc, wideVT);
		let zero = dag.GetConstant(0, loc, wideVT);
		var selectedVal = dag.GetSelect(loc, wideVT, inValue, one, zero);
		// Truncate if we had to extend above.
		if (type != extVT)
		{
			wideVT = MVT.Vector(MVT.i8, numElts);
			selectedVal = dag.GetNode(ISD.TRUNCATE, loc, wideVT, selectedVal);
		}
		// Extract back to 128/256-bit if we widened.
		if (wideVT != type)
			selectedVal = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, selectedVal, dag.GetVectorIdxConstant(0, loc));
		return selectedVal;
	}

	static SDValue LowerZEROEXTEND(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let inValue = op[0];
		let svt = inValue.SimpleType;
		SDLoc loc = op;
		if (svt.Scalar == MVT.i1)
			return LowerZEROEXTENDMask(op, loc, subtarget, dag);
		return LowerAVXExtend(op, loc, dag, subtarget);
	}

	/// Lower FP selects into a CMP/AND/ANDN/OR sequence when the necessary SSE ops
	/// are available or VBLENDV if AVX is available.
	/// Otherwise FP cmovs get lowered into a less efficient branch sequence later.
	/// If we have SSE41/AVX, we can use a variable vector select (VBLENDV)
	/// instead of 3 logic instructions for size savings and potentially speed.
	/// Unfortunately, there is no scalar form of VBLENDV.
	/// If either operand is a +0.0 constant, don't try this. We can expect to
	/// optimize away at least one of the logic instructions later in that
	/// case, so that sequence would be faster than a variable blend.
	/// Convert to vectors, do a VSELECT, and convert back to scalar.
	/// All of the conversions should be optimized away.
	/// AVX512 fallback is to lower selects of scalar floats to masked moves.
	/// If the condition was updated, it's possible that the operands of the
	/// select were also updated (for example, EmitTest has a RAUW). Refresh
	/// the local references to the select operands in case they got stale.
	/// (select (x == 0), -1, y) -> (sign_bit (x - 1)) | y
	/// (select (x == 0), y, -1) -> ~(sign_bit (x - 1)) | y
	/// (select (x != 0), y, -1) -> (sign_bit (x - 1)) | y
	/// (select (x != 0), -1, y) -> ~(sign_bit (x - 1)) | y
	/// (select (and (x , 0x1) == 0), y, (z ^ y) ) -> (-(and (x , 0x1)) & z ) ^ y
	/// (select (and (x , 0x1) == 0), y, (z | y) ) -> (-(and (x , 0x1)) & z ) | y
	/// (select (x > 0), x, 0) -> (~(x >> (size_in_bits(x)-1))) & x
	/// (select (x < 0), x, 0) -> ((x >> (size_in_bits(x)-1))) & x
	/// Special handling for __builtin_ffs(X) - 1 pattern which looks like
	/// (select (seteq X, 0), -1, (cttz_zero_undef X)). Disable the special
	/// handle to keep the CMP with 0. This should be removed by
	/// optimizeCompareInst by using the flags from the BSR/TZCNT used for the
	/// cttz_zero_undef.
	/// Keep Cmp.
	/// smin(x, 0)
	/// smax(x, 0)
	/// (select (x < 0), x, 0) -> ((x >> (size_in_bits(x)-1))) & x
	/// If the comparison is testing for a positive value, we have to invert
	/// the sign bit mask, so only do that transform if the target has a
	/// bitwise 'and not' instruction (the invert is free).
	/// (select (x > 0), x, 0) -> (~(x >> (size_in_bits(x)-1))) & x
	/// Look past (and (setcc_carry (cmp ...)), 1).
	/// Attempt to fold "raw cond" cases by treating them as:
	/// (select (and X, 1), Op1, Op2  --> (select (icmpeq (and X, 1), 0), Op2, Op1)
	/// If condition flag is set by a X86ISD::CMP, then use it as the condition
	/// setting operand in place of the X86ISD::SETCC.
	/// FPStack?
	/// FIXME
	/// Look past the truncate if the high bits are known zero.
	/// We know the result of AND is compared against zero. Try to match
	/// it to BT.
	/// a <  b ? -1 :  0 -> RES = ~setcc_carry
	/// a <  b ?  0 : -1 -> RES = setcc_carry
	/// a >= b ? -1 :  0 -> RES = setcc_carry
	/// a >= b ?  0 : -1 -> RES = ~setcc_carry
	/// X86 doesn't have an i8 cmov. If both operands are the result of a truncate
	/// widen the cmov and push the truncate through. This avoids introducing a new
	/// branch during isel and doesn't add any extensions.
	/// Exclude CopyFromReg to avoid partial register stalls.
	/// Or finally, promote i8 cmovs if we have CMOV,
	///                 or i16 cmovs if it won't prevent folding a load.
	/// FIXME: we should not limit promotion of i8 case to only when the CMOV is
	///        legal, but EmitLoweredSelect() can not deal with these extensions
	///        being inserted between two CMOV's. (in i16 case too TBN)
	///        https://bugs.llvm.org/show_bug.cgi?id=40974
	/// X86ISD::CMOV means set the result (which is operand 1) to the RHS if
	/// condition is true.
	static SDValue LowerSIGNEXTENDMask(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.mNode.GetSimpleType(0);
		var inValue = op.mNode[0];
		var inVT = inValue.SimpleType;
		let vtElt = type.Scalar;
		var numElts = type.Count;
		// Extend VT if the scalar type is i8/i16 and BWI is not supported.
		var extVT = type;
		if (!subtarget.HasBWI && (vtElt.Bits <= 16))
		{
			// If v16i32 is to be avoided, we'll need to split and concatenate.
			if ((numElts == 16) && !subtarget.CanExtendTo512DQ)
				return SplitAndExtendv16i1(op.Opcode, type, inValue, loc, dag);
			extVT = MVT.Vector(MVT.i32, numElts);
		}
		// Widen to 512-bits if VLX is not supported.
		var wideVT = extVT;
		if (!extVT.Is512BitVector && !subtarget.HasVLX)
		{
			numElts *= 512 / extVT.Bits;
			inVT = MVT.Vector(MVT.i1, numElts);
			inValue = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, inVT, dag.GetUndef(inVT), inValue, dag.GetVectorIdxConstant(0, loc));
			wideVT = MVT.Vector(extVT.Scalar, numElts);
		}
		SDValue v = default;
		let wideEltVT = wideVT.Scalar;
		if ((subtarget.HasDQI && (wideEltVT.Bits >= 32)) || (subtarget.HasBWI && (wideEltVT.Bits <= 16)))
			v = dag.GetNode(op.Opcode, loc, wideVT, inValue);
		else
		{
			let negOne = dag.GetAllOnesConstant(loc, wideVT);
			let zero = dag.GetConstant(0, loc, wideVT);
			v = dag.GetSelect(loc, wideVT, inValue, negOne, zero);
		}
		// Truncate if we had to extend i16/i8 above.
		if (type != extVT)
		{
			wideVT = MVT.Vector(vtElt, numElts);
			v = dag.GetNode(ISD.TRUNCATE, loc, wideVT, v);
		}
		// Extract back to 128/256-bit if we widened.
		if (wideVT != type)
			v = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, v, dag.GetVectorIdxConstant(0, loc));
		return v;
	}

	static SDValue LowerANYEXTEND(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let inValue = op.mNode[0];
		let inVT = inValue.SimpleType;
		SDLoc loc = op;
		if (inVT.Scalar == MVT.i1)
			return LowerSIGNEXTENDMask(op, loc, subtarget, dag);
		return LowerAVXExtend(op, loc, dag, subtarget);
	}

	/// Lowering for SIGN_EXTEND_VECTOR_INREG and ZERO_EXTEND_VECTOR_INREG.
	/// For sign extend this needs to handle all vector sizes and SSE4.1 and
	/// non-SSE4.1 targets. For zero extend this should only handle inputs of
	/// MVT::v64i8 when BWI is not supported, but AVX512 is.
	static SDValue LowerEXTENDVECTORINREG(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var inValue = op.mNode[0];
		let type = op.mNode.GetSimpleType(0);
		var inVT = inValue.SimpleType;
		let svt = type.Scalar;
		let inSVT = inVT.Scalar;
		if ((svt != MVT.i64) && (svt != MVT.i32) && (svt != MVT.i16))
			return default;
		if ((inSVT != MVT.i32) && (inSVT != MVT.i16) && (inSVT != MVT.i8))
			return default;
		if (!(type.Is128BitVector && subtarget.HasSSE2) && !(type.Is256BitVector && subtarget.HasAVX) && !(type.Is512BitVector && subtarget.HasAVX512))
			return default;
		SDLoc loc = op;
		int32 opc = op.Opcode;
		let numElts = type.Count;
		// For 256-bit vectors, we only need the lower (128-bit) half of the input.
		// For 512-bit vectors, we need 128-bits or 256-bits.
		if (inVT.Bits > 128)
		{
			// Input needs to be at least the same number of elements as output, and
			// at least 128-bits.
			int inSize = inSVT.Bits * numElts;
			inValue = ExtractSubVector(inValue, 0, dag, loc, Math.Max(inSize, 128));
			inVT = inValue.SimpleType;
		}
		// SSE41 targets can use the pmov[sz]x* instructions directly for 128-bit results,
		// so are legal and shouldn't occur here. AVX2/AVX512 pmovsx* instructions still
		// need to be handled here for 256/512-bit results.
		if (subtarget.HasInt256)
		{
			if (inVT.Count != numElts)
				return dag.GetNode(op.Opcode, loc, type, inValue);
			// FIXME: Apparently we create inreg operations that could be regular
			// extends.
			int32 extOpc = (opc == ISD.SIGN_EXTEND_VECTOR_INREG) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			return dag.GetNode(extOpc, loc, type, inValue);
		}
		// pre-AVX2 256-bit extensions need to be split into 128-bit instructions.
		if (subtarget.HasAVX)
		{
			let halfVT = type.HalfCount;
			let halfNumElts = halfVT.Count;
			let numSrcElts = inVT.Count;
			let hiMask = scope List<int32>()..Resize(numSrcElts, cSentinelUndef);
			for (int i = 0; i != halfNumElts; ++i)
				hiMask[i] = (.)(halfNumElts + i);
			let lo = dag.GetNode(opc, loc, halfVT, inValue);
			var hi = dag.GetVectorShuffle(inVT, loc, inValue, dag.GetUndef(inVT), hiMask);
			hi = dag.GetNode(opc, loc, halfVT, hi);
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
		}
		// We should only get here for sign extend.
		let inNumElts = inVT.Count;
		// If the source elements are already all-signbits, we don't need to extend,
		// just splat the elements.
		let demandedElts = APInt.LowBitsSet(inNumElts, numElts);
		if (dag.ComputeNumSignBits(inValue, demandedElts) == inVT.ScalarBits)
		{
			int scale = inNumElts / numElts;
			let shuffleMask = scope List<int32>();
			for (int i = 0; i != numElts; ++i)
				shuffleMask.Resize(shuffleMask.Count + scale, (.)i);
			return dag.GetBitcast(type, dag.GetVectorShuffle(inVT, loc, inValue, inValue, shuffleMask));
		}
		// pre-SSE41 targets unpack lower lanes and then sign-extend using SRAI.
		var curr = inValue;
		var signExt = curr;
		// As SRAI is only available on i16/i32 types, we expand only up to i32
		// and handle i64 separately.
		if (inVT != MVT.v4i32)
		{
			let destVT = (type == MVT.v2i64) ? MVT.v4i32 : type;
			int destWidth = destVT.ScalarBits;
			int scale = destWidth / inSVT.Bits;
			let destElts = destVT.Count;
			// Build a shuffle mask that takes each input element and places it in the
			// MSBs of the new element size.
			let mask = scope List<int32>()..Resize(inNumElts, cSentinelUndef);
			for (int i = 0; i != destElts; ++i)
				mask[(i * scale) + (scale - 1)] = (.)i;
			curr = dag.GetVectorShuffle(inVT, loc, inValue, inValue, mask);
			curr = dag.GetBitcast(destVT, curr);
			int signExtShift = destWidth - inSVT.Bits;
			signExt = dag.GetNode(X86ISD.VSRAI, loc, destVT, curr, dag.GetTargetConstant((uint64)signExtShift, loc, MVT.i8));
		}
		if (type == MVT.v2i64)
		{
			let zero = dag.GetConstant(0, loc, MVT.v4i32);
			let sign = dag.GetSetCC(loc, MVT.v4i32, zero, curr, CondCode.SETGT);
			signExt = dag.GetVectorShuffle(MVT.v4i32, loc, signExt, sign, int32[?](0, 4, 1, 5));
			signExt = dag.GetBitcast(type, signExt);
		}
		return signExt;
	}

	static SDValue LowerSIGNEXTEND(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.mNode.GetSimpleType(0);
		let inValue = op.mNode[0];
		let inVT = inValue.SimpleType;
		SDLoc loc = op;
		if (inVT.Scalar == MVT.i1)
			return LowerSIGNEXTENDMask(op, loc, subtarget, dag);
		if ((type == MVT.v32i16) && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		if (subtarget.HasInt256)
			return op;
		// Optimize vectors in AVX mode
		// Sign extend  v8i16 to v8i32 and
		//              v4i32 to v4i64
		// Divide input vector into two parts
		// for v4i32 the high shuffle mask will be {2, 3, -1, -1}
		// use vpmovsx instruction to extend v4i32 -> v2i64; v8i16 -> v4i32
		// concat the vectors to original VT
		let halfVT = type.HalfCount;
		let opLo = dag.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, halfVT, inValue);
		let numElems = inVT.Count;
		let shufMask = scope List<int32>()..Resize(numElems, -1);
		for (int i = 0; i != (numElems / 2); ++i)
			shufMask[i] = (.)(i + (numElems / 2));
		var opHi = dag.GetVectorShuffle(inVT, loc, inValue, inValue, shufMask);
		opHi = dag.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, halfVT, opHi);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, opLo, opHi);
	}
}
