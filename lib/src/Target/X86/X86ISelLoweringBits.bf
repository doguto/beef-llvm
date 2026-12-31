// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (counts and reversals of bits, bitcasts)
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
	/// Lower a vector CTLZ using native supported vector CTLZ instruction.
	/// i8/i16 vector implemented using dword LZCNT vector instruction
	/// ( sub(trunc(lzcnt(zext32(x)))) ). In case zext32(x) is illegal,
	/// split the vector, perform operation on it's Lo a Hi part and
	/// concatenate the results.
	static SDValue LowerVectorCTLZAVX512CDI(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		var op;
		SDLoc loc = op;
		let type = op.SimpleType;
		let eltVT = type.Scalar;
		let numElems = type.Count;
		// Split vector, it's Lo and Hi parts will be handled in next iteration.
		if ((numElems > 16) || ((numElems == 16) && !subtarget.CanExtendTo512DQ))
			return SplitVectorIntUnary(op, dag, loc);
		let newVT = MVT.Vector(MVT.i32, numElems);
		// Use native supported vector instruction vplzcntd.
		op = dag.GetNode(ISD.ZERO_EXTEND, loc, newVT, op[0]);
		let ctlzNode = dag.GetNode(ISD.CTLZ, loc, newVT, op);
		let truncNode = dag.GetNode(ISD.TRUNCATE, loc, type, ctlzNode);
		let delta = dag.GetConstant((uint64)((int)32 - eltVT.Bits), loc, type);
		return dag.GetNode(ISD.SUB, loc, type, truncNode, delta);
	}

	/// Lower CTLZ using a PSHUFB lookup table implementation.
	static SDValue LowerVectorCTLZInRegLUT(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		let numElts = type.Count;
		int numBytes = numElts * (type.ScalarBits / 8);
		var currVT = MVT.Vector(MVT.i8, numBytes);
		// Per-nibble leading zero PSHUFB lookup table.
		int32[?] lut = .(4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0);
		let lutVec = scope List<SDValue>();
		for (int i = 0; i < numBytes; ++i)
			lutVec.Add(dag.GetConstant((uint64)lut[i % 16], loc, MVT.i8));
		let inRegLUT = dag.GetBuildVector(currVT, loc, lutVec);
		// Begin by bitcasting the input to byte vector, then split those bytes
		// into lo/hi nibbles and use the PSHUFB LUT to perform CTLZ on each of them.
		// If the hi input nibble is zero then we add both results together, otherwise
		// we just take the hi result (by masking the lo result to zero before the
		// add).
		let op0 = dag.GetBitcast(currVT, op[0]);
		let zero = dag.GetConstant(0, loc, currVT);
		let nibbleShift = dag.GetConstant(0x4, loc, currVT);
		var lo = op0;
		var hi = dag.GetNode(ISD.SRL, loc, currVT, op0, nibbleShift);
		SDValue hiZ = default;
		if (currVT.Is512BitVector)
		{
			let maskVT = MVT.Vector(MVT.i1, currVT.Count);
			hiZ = dag.GetSetCC(loc, maskVT, hi, zero, CondCode.SETEQ);
			hiZ = dag.GetNode(ISD.SIGN_EXTEND, loc, currVT, hiZ);
		}
		else
			hiZ = dag.GetSetCC(loc, currVT, hi, zero, CondCode.SETEQ);
		lo = dag.GetNode(X86ISD.PSHUFB, loc, currVT, inRegLUT, lo);
		hi = dag.GetNode(X86ISD.PSHUFB, loc, currVT, inRegLUT, hi);
		lo = dag.GetNode(ISD.AND, loc, currVT, lo, hiZ);
		var res = dag.GetNode(ISD.ADD, loc, currVT, lo, hi);
		// Merge result back from vXi8 back to VT, working on the lo/hi halves
		// of the current vector width in the same way we did for the nibbles.
		// If the upper half of the input element is zero then add the halves'
		// leading zero counts together, otherwise just use the upper half's.
		// Double the width of the result until we are at target width.
		while (currVT != type)
		{
			int currScalarSizeInBits = currVT.ScalarBits;
			let currNumElts = currVT.Count;
			let nextSVT = MVT.Integer(currScalarSizeInBits * 2);
			let nextVT = MVT.Vector(nextSVT, currNumElts / 2);
			let shift = dag.GetConstant((uint64)currScalarSizeInBits, loc, nextVT);
			// Check if the upper half of the input element is zero.
			if (currVT.Is512BitVector)
			{
				let maskVT = MVT.Vector(MVT.i1, currVT.Count);
				hiZ = dag.GetSetCC(loc, maskVT, dag.GetBitcast(currVT, op0), dag.GetBitcast(currVT, zero), CondCode.SETEQ);
				hiZ = dag.GetNode(ISD.SIGN_EXTEND, loc, currVT, hiZ);
			}
			else
				hiZ = dag.GetSetCC(loc, currVT, dag.GetBitcast(currVT, op0), dag.GetBitcast(currVT, zero), CondCode.SETEQ);
			hiZ = dag.GetBitcast(nextVT, hiZ);
			// Move the upper/lower halves to the lower bits as we'll be extending to
			// NextVT. Mask the lower result to zero if HiZ is true and add the results
			// together.
			let resNext = res = dag.GetBitcast(nextVT, res);
			let r0 = dag.GetNode(ISD.SRL, loc, nextVT, resNext, shift);
			var r1 = dag.GetNode(ISD.SRL, loc, nextVT, hiZ, shift);
			r1 = dag.GetNode(ISD.AND, loc, nextVT, resNext, r1);
			res = dag.GetNode(ISD.ADD, loc, nextVT, r0, r1);
			currVT = nextVT;
		}
		return res;
	}

	static SDValue LowerVectorCTLZ(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		if (subtarget.HasCDI && (subtarget.CanExtendTo512DQ || (type.Scalar != MVT.i8)))
			return LowerVectorCTLZAVX512CDI(op, dag, subtarget);
		// Decompose 256-bit ops into smaller 128-bit ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntUnary(op, dag, loc);
		// Decompose 512-bit ops into smaller 256-bit ops.
		if (type.Is512BitVector && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		return LowerVectorCTLZInRegLUT(op, loc, subtarget, dag);
	}

	static SDValue LowerVectorCTLZGFNI(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		let input = op[0];
		let reversed = dag.GetNode(ISD.BITREVERSE, loc, type, input);
		let neg = dag.GetNegative(reversed, loc, type);
		let filtered = dag.GetNode(ISD.AND, loc, type, reversed, neg);
		let vt64 = MVT.Vector(MVT.i64, type.Bits / 64);
		let cttzConst = dag.GetConstant(0xAACCF0FF00000000, loc, vt64);
		let cttzMatrix = dag.GetBitcast(type, cttzConst);
		let lzcnt = dag.GetNode(X86ISD.GF2P8AFFINEQB, loc, type, filtered, cttzMatrix, dag.GetTargetConstant(8, loc, MVT.i8));
		return lzcnt;
	}

	static SDValue LowerCTLZ(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let type = op.SimpleType;
		var opVT = type;
		int numBits = type.Bits;
		SDLoc loc = op;
		int32 opc = op.Opcode;
		if (type.IsVector && (type.Scalar == MVT.i8) && subtarget.HasGFNI)
			return LowerVectorCTLZGFNI(op, loc, dag, subtarget);
		if (type.IsVector)
			return LowerVectorCTLZ(op, loc, subtarget, dag);
		op = op[0];
		if (type == MVT.i8)
		{
			// Zero extend to i32 since there is not an i8 bsr.
			opVT = MVT.i32;
			op = dag.GetNode(ISD.ZERO_EXTEND, loc, opVT, op);
		}
		// Check if we can safely pass a result though BSR for zero sources.
		var passThru = dag.GetUndef(opVT);
		if ((opc == ISD.CTLZ) && subtarget.HasBitScanPassThrough && !dag.IsKnownNeverZero(op))
			passThru = dag.GetConstant((uint64)((numBits + numBits) - 1), loc, opVT);
		// Issue a bsr (scan bits in reverse) which also sets EFLAGS.
		let vts = dag.GetVTList(opVT, MVT.i32);
		op = dag.GetNode(X86ISD.BSR, loc, vts, passThru, op);
		// Skip CMOV if we're using a pass through value.
		if ((opc == ISD.CTLZ) && passThru.IsUndef)
		{
			// If src is zero (i.e. bsr sets ZF), returns NumBits.
			SDValue[?] ops = .(op, dag.GetConstant((uint64)((numBits + numBits) - 1), loc, opVT), dag.GetTargetConstant((uint64)X86.COND_E, loc, MVT.i8),
				op.GetValue(1));
			op = dag.GetNode(X86ISD.CMOV, loc, opVT, ops);
		}
		// Finally xor with NumBits-1.
		op = dag.GetNode(ISD.XOR, loc, opVT, op, dag.GetConstant((uint64)(numBits - 1), loc, opVT));
		if (type == MVT.i8)
			op = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, op);
		return op;
	}

	static SDValue LowerCTTZ(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let type = op.SimpleType;
		int numBits = type.ScalarBits;
		let n0 = op[0];
		SDLoc loc = op;
		let nonZeroSrc = dag.IsKnownNeverZero(n0);
		// Check if we can safely pass a result though BSF for zero sources.
		var passThru = dag.GetUndef(type);
		if (!nonZeroSrc && subtarget.HasBitScanPassThrough)
			passThru = dag.GetConstant((uint64)numBits, loc, type);
		// Issue a bsf (scan bits forward) which also sets EFLAGS.
		let vts = dag.GetVTList(type, MVT.i32);
		op = dag.GetNode(X86ISD.BSF, loc, vts, passThru, n0);
		// Skip CMOV if src is never zero or we're using a pass through value.
		if (nonZeroSrc || !passThru.IsUndef)
			return op;
		// If src is zero (i.e. bsf sets ZF), returns NumBits.
		SDValue[?] ops = .(op, dag.GetConstant((uint64)numBits, loc, type), dag.GetTargetConstant((uint64)X86.COND_E, loc, MVT.i8), op.GetValue(1));
		return dag.GetNode(X86ISD.CMOV, loc, type, ops);
	}

	/// Create MOVMSKB, taking into account whether we need to split for AVX1.
	static SDValue GetPMOVMSKB(SDLoc loc, SDValue v, SelectionDAG dag, X86Subtarget subtarget)
	{
		let inVT = v.SimpleType;
		if (inVT == MVT.v64i8)
		{
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitVector(v, loc);
			lo = GetPMOVMSKB(loc, lo, dag, subtarget);
			hi = GetPMOVMSKB(loc, hi, dag, subtarget);
			lo = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, lo);
			hi = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i64, hi);
			hi = dag.GetNode(ISD.SHL, loc, MVT.i64, hi, dag.GetConstant(32, loc, MVT.i8));
			return dag.GetNode(ISD.OR, loc, MVT.i64, lo, hi);
		}
		if ((inVT == MVT.v32i8) && !subtarget.HasInt256)
		{
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitVector(v, loc);
			lo = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, lo);
			hi = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, hi);
			hi = dag.GetNode(ISD.SHL, loc, MVT.i32, hi, dag.GetConstant(16, loc, MVT.i8));
			return dag.GetNode(ISD.OR, loc, MVT.i32, lo, hi);
		}
		return dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, v);
	}

	static SDValue LowerBITCAST(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var src = op[0];
		let srcVT = src.SimpleType;
		let dstVT = op.SimpleType;
		// Legalize (v64i1 (bitcast i64 (X))) by splitting the i64, bitcasting each
		// half to v32i1 and concatenating the result.
		if ((srcVT == MVT.i64) && (dstVT == MVT.v64i1))
		{
			SDLoc loc = op;
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitScalar(src, loc, MVT.i32, MVT.i32);
			lo = dag.GetBitcast(MVT.v32i1, lo);
			hi = dag.GetBitcast(MVT.v32i1, hi);
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v64i1, lo, hi);
		}
		// Use MOVMSK for vector to scalar conversion to prevent scalarization.
		if (((srcVT == MVT.v16i1) || (srcVT == MVT.v32i1)) && dstVT.IsScalarInteger)
		{
			let sExtVT = (srcVT == MVT.v16i1) ? MVT.v16i8 : MVT.v32i8;
			SDLoc loc = op;
			var v = dag.GetSExtOrTrunc(src, loc, sExtVT);
			v = GetPMOVMSKB(loc, v, dag, subtarget);
			return dag.GetZExtOrTrunc(v, loc, dstVT);
		}
		if (!((dstVT == MVT.f64) && (srcVT == MVT.i64)) && !((dstVT == MVT.x86mmx) && srcVT.IsVector))
			return default;
		SDLoc loc = op;
		if (srcVT.IsVector)
		{
			// Widen the vector in input in the case of MVT::v2i32.
			// Example: from MVT::v2i32 to MVT::v4i32.
			let newVT = MVT.Vector(srcVT.Scalar, srcVT.Count * 2);
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, newVT, src, dag.GetUndef(srcVT));
		}
		else
			src = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, src);
		let v2x64vt = (dstVT == MVT.f64) ? MVT.v2f64 : MVT.v2i64;
		src = dag.GetNode(ISD.BITCAST, loc, v2x64vt, src);
		if (dstVT == MVT.x86mmx)
			return dag.GetNode(X86ISD.MOVDQ2Q, loc, dstVT, src);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, dstVT, src, dag.GetVectorIdxConstant(0, loc));
	}

	/// Compute the horizontal sum of bytes in V for the elements of VT.
	/// Requires V to be a byte vector and VT to be an integer vector type with
	/// wider elements than V's type. The width of the elements of VT determines
	/// how many bytes of V are summed horizontally to produce each element of the
	/// result.
	static SDValue LowerHorizontalByteSum(SDValue v, MVT type, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v;
		SDLoc loc = v;
		let byteVecVT = v.SimpleType;
		let eltVT = type.Scalar;
		int vecSize = type.Bits;
		// PSADBW instruction horizontally add all bytes and leave the result in i64
		// chunks, thus directly computes the pop count for v2i64 and v4i64.
		if (eltVT == MVT.i64)
		{
			let zeros = dag.GetConstant(0, loc, byteVecVT);
			let sadVecVT = MVT.Vector(MVT.i64, vecSize / 64);
			v = dag.GetNode(X86ISD.PSADBW, loc, sadVecVT, v, zeros);
			return dag.GetBitcast(type, v);
		}
		if (eltVT == MVT.i32)
		{
			// We unpack the low half and high half into i32s interleaved with zeros so
			// that we can use PSADBW to horizontally sum them. The most useful part of
			// this is that it lines up the results of two PSADBW instructions to be
			// two v2i64 vectors which concatenated are the 4 population counts. We can
			// then use PACKUSWB to shrink and concatenate them into a v4i32 again.
			var zeros = dag.GetConstant(0, loc, type);
			let v32 = dag.GetBitcast(type, v);
			var low = GetUnpackl(dag, loc, type, v32, zeros);
			var high = GetUnpackh(dag, loc, type, v32, zeros);
			// Do the horizontal sums into two v2i64s.
			zeros = dag.GetConstant(0, loc, byteVecVT);
			let sadVecVT = MVT.Vector(MVT.i64, vecSize / 64);
			low = dag.GetNode(X86ISD.PSADBW, loc, sadVecVT, dag.GetBitcast(byteVecVT, low), zeros);
			high = dag.GetNode(X86ISD.PSADBW, loc, sadVecVT, dag.GetBitcast(byteVecVT, high), zeros);
			// Merge them together.
			let shortVecVT = MVT.Vector(MVT.i16, vecSize / 16);
			v = dag.GetNode(X86ISD.PACKUS, loc, byteVecVT, dag.GetBitcast(shortVecVT, low), dag.GetBitcast(shortVecVT, high));
			return dag.GetBitcast(type, v);
		}
		// The only element type left is i16.
		// To obtain pop count for each i16 element starting from the pop count for
		// i8 elements, shift the i16s left by 8, sum as i8s, and then shift as i16s
		// right by 8. It is important to shift as i16s as i8 vector shift isn't
		// directly supported.
		let shifterV = dag.GetConstant(8, loc, type);
		let shl = dag.GetNode(ISD.SHL, loc, type, dag.GetBitcast(type, v), shifterV);
		v = dag.GetNode(ISD.ADD, loc, byteVecVT, dag.GetBitcast(byteVecVT, shl), dag.GetBitcast(byteVecVT, v));
		return dag.GetNode(ISD.SRL, loc, type, dag.GetBitcast(type, v), shifterV);
	}

	static SDValue LowerVectorCTPOPInRegLUT(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		let eltVT = type.Scalar;
		let numElts = type.Count;
		// Implement a lookup table in register by using an algorithm based on:
		// http://wm.ite.pl/articles/sse-popcount.html
		// The general idea is that every lower byte nibble in the input vector is an
		// index into a in-register pre-computed pop count table. We then split up the
		// input vector in two new ones: (1) a vector with only the shifted-right
		// higher nibbles for each byte and (2) a vector with the lower nibbles (and
		// masked out higher ones) for each byte. PSHUFB is used separately with both
		// to index the in-register table. Next, both are added and the result is a
		// i8 vector where each element contains the pop count for input byte.
		int32[?] lut = .(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
		let lutVec = scope List<SDValue>();
		for (int i = 0; i < numElts; ++i)
			lutVec.Add(dag.GetConstant((uint64)lut[i % 16], loc, MVT.i8));
		let inRegLUT = dag.GetBuildVector(type, loc, lutVec);
		let m0f = dag.GetConstant(0x0F, loc, type);
		// High nibbles
		let fourV = dag.GetConstant(4, loc, type);
		let hiNibbles = dag.GetNode(ISD.SRL, loc, type, op, fourV);
		// Low nibbles
		let loNibbles = dag.GetNode(ISD.AND, loc, type, op, m0f);
		// The input vector is used as the shuffle mask that index elements into the
		// LUT. After counting low and high nibbles, add the vector to obtain the
		// final pop count per i8 element.
		let hiPopCnt = dag.GetNode(X86ISD.PSHUFB, loc, type, inRegLUT, hiNibbles);
		let loPopCnt = dag.GetNode(X86ISD.PSHUFB, loc, type, inRegLUT, loNibbles);
		return dag.GetNode(ISD.ADD, loc, type, hiPopCnt, loPopCnt);
	}

	/// Please ensure that any codegen change from LowerVectorCTPOP is reflected in
	/// updated cost models in X86TTIImpl::getIntrinsicInstrCost.
	static SDValue LowerVectorCTPOP(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let type = op.SimpleType;
		let op0 = op[0];
		// TRUNC(CTPOP(ZEXT(X))) to make use of vXi32/vXi64 VPOPCNT instructions.
		if (subtarget.HasVPOPCNTDQ)
		{
			let numElems = type.Count;
			if ((numElems < 16) || ((numElems == 16) && subtarget.CanExtendTo512DQ))
			{
				let newVT = MVT.Vector(MVT.i32, numElems);
				op = dag.GetNode(ISD.ZERO_EXTEND, loc, newVT, op0);
				op = dag.GetNode(ISD.CTPOP, loc, newVT, op);
				return dag.GetNode(ISD.TRUNCATE, loc, type, op);
			}
		}
		// Decompose 256-bit ops into smaller 128-bit ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntUnary(op, dag, loc);
		// Decompose 512-bit ops into smaller 256-bit ops.
		if (type.Is512BitVector && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		// For element types greater than i8, do vXi8 pop counts and a bytesum.
		if (type.Scalar != MVT.i8)
		{
			let byteVT = MVT.Vector(MVT.i8, type.Bits / 8);
			let byteOp = dag.GetBitcast(byteVT, op0);
			let popCnt8 = dag.GetNode(ISD.CTPOP, loc, byteVT, byteOp);
			return LowerHorizontalByteSum(popCnt8, type, subtarget, dag);
		}
		// We can't use the fast LUT approach, so fall back on LegalizeDAG.
		if (!subtarget.HasSSSE3)
			return default;
		return LowerVectorCTPOPInRegLUT(op0, loc, subtarget, dag);
	}

	static SDValue LowerCTPOP(SDValue n, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = n.SimpleType;
		var op = n[0];
		SDLoc loc = n;
		if (type.IsScalarInteger)
		{
			// Compute the lower/upper bounds of the active bits of the value,
			// allowing us to shift the active bits down if necessary to fit into the
			// special cases below.
			let known = dag.ComputeKnownBits(op);
			if (known.IsConstant)
				return dag.GetConstant((uint64)known.Constant.PopCount(), loc, type);
			let lz = known.CountMinLeadingZeros;
			let tz = known.CountMinTrailingZeros;
			int activeBits = known.BitWidth - lz;
			int shiftedActiveBits = known.BitWidth - (lz + tz);
			// i2 CTPOP - "ctpop(x) --> sub(x, (x >> 1))".
			if (shiftedActiveBits <= 2)
			{
				if (activeBits > 2)
					op = dag.GetNode(ISD.SRL, loc, type, op, dag.GetShiftAmountConstant((uint64)tz, type, loc));
				op = dag.GetZExtOrTrunc(op, loc, MVT.i32);
				op = dag.GetNode(ISD.SUB, loc, MVT.i32, op, dag.GetNode(ISD.SRL, loc, MVT.i32, op, dag.GetShiftAmountConstant(1, type, loc)));
				return dag.GetZExtOrTrunc(op, loc, type);
			}
			// i3 CTPOP - perform LUT into i32 integer.
			if (shiftedActiveBits <= 3)
			{
				if (activeBits > 3)
					op = dag.GetNode(ISD.SRL, loc, type, op, dag.GetShiftAmountConstant((uint64)tz, type, loc));
				op = dag.GetZExtOrTrunc(op, loc, MVT.i32);
				op = dag.GetNode(ISD.SHL, loc, MVT.i32, op, dag.GetShiftAmountConstant(1, type, loc));
				op = dag.GetNode(ISD.SRL, loc, MVT.i32, dag.GetConstant(0b1110100110010100, loc, MVT.i32), op);
				op = dag.GetNode(ISD.AND, loc, MVT.i32, op, dag.GetConstant(0x3, loc, MVT.i32));
				return dag.GetZExtOrTrunc(op, loc, type);
			}
			// i4 CTPOP - perform LUT into i64 integer.
			if ((shiftedActiveBits <= 4) && dag.mTLI.IsTypeLegal(MVT.i64))
			{
				let lut = dag.GetConstant(0x4332322132212110, loc, MVT.i64);
				if (activeBits > 4)
					op = dag.GetNode(ISD.SRL, loc, type, op, dag.GetShiftAmountConstant((uint64)tz, type, loc));
				op = dag.GetZExtOrTrunc(op, loc, MVT.i32);
				op = dag.GetNode(ISD.MUL, loc, MVT.i32, op, dag.GetConstant(4, loc, MVT.i32));
				op = dag.GetNode(ISD.SRL, loc, MVT.i64, lut, dag.GetShiftAmountOperand(MVT.i64, op));
				op = dag.GetNode(ISD.AND, loc, MVT.i64, op, dag.GetConstant(0x7, loc, MVT.i64));
				return dag.GetZExtOrTrunc(op, loc, type);
			}
			// i8 CTPOP - with efficient i32 MUL, then attempt multiply-mask-multiply.
			if (shiftedActiveBits <= 8)
			{
				let mask11 = dag.GetConstant(0x11111111, loc, MVT.i32);
				if (activeBits > 8)
					op = dag.GetNode(ISD.SRL, loc, type, op, dag.GetShiftAmountConstant((uint64)tz, type, loc));
				op = dag.GetZExtOrTrunc(op, loc, MVT.i32);
				op = dag.GetNode(ISD.MUL, loc, MVT.i32, op, dag.GetConstant(0x08040201, loc, MVT.i32));
				op = dag.GetNode(ISD.SRL, loc, MVT.i32, op, dag.GetShiftAmountConstant(3, MVT.i32, loc));
				op = dag.GetNode(ISD.AND, loc, MVT.i32, op, mask11);
				op = dag.GetNode(ISD.MUL, loc, MVT.i32, op, mask11);
				op = dag.GetNode(ISD.SRL, loc, MVT.i32, op, dag.GetShiftAmountConstant(28, MVT.i32, loc));
				return dag.GetZExtOrTrunc(op, loc, type);
			}
			return default;
			// fallback to generic expansion.
		}
		return LowerVectorCTPOP(n, loc, subtarget, dag);
	}

	static SDValue LowerBITREVERSEXOP(SDValue op, SelectionDAG dag)
	{
		let type = op.SimpleType;
		let inValue = op[0];
		SDLoc loc = op;
		// For scalars, its still beneficial to transfer to/from the SIMD unit to
		// perform the BITREVERSE.
		if (!type.IsVector)
		{
			let vecVT = MVT.Vector(type, 128 / type.Bits);
			var res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, inValue);
			res = dag.GetNode(ISD.BITREVERSE, loc, vecVT, res);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, res, dag.GetVectorIdxConstant(0, loc));
		}
		let numElts = type.Count;
		int scalarSizeInBytes = type.ScalarBits / 8;
		// Decompose 256-bit ops into smaller 128-bit ops.
		if (type.Is256BitVector)
			return SplitVectorIntUnary(op, dag, loc);
		// VPPERM reverses the bits of a byte with the permute Op (2 << 5), and we
		// perform the BSWAP in the shuffle.
		// Its best to shuffle using the second operand as this will implicitly allow
		// memory folding for multiple vectors.
		let maskElts = scope List<SDValue>();
		for (int i = 0; i != numElts; ++i)
		{
			for (int j = scalarSizeInBytes - 1; j >= 0; --j)
			{
				int sourceByte = (16 + (i * scalarSizeInBytes)) + j;
				int permuteByte = sourceByte | (2 << 5);
				maskElts.Add(dag.GetConstant((uint64)permuteByte, loc, MVT.i8));
			}
		}
		let mask = dag.GetBuildVector(MVT.v16i8, loc, maskElts);
		var res = dag.GetBitcast(MVT.v16i8, inValue);
		res = dag.GetNode(X86ISD.VPPERM, loc, MVT.v16i8, dag.GetUndef(MVT.v16i8), res, mask);
		return dag.GetBitcast(type, res);
	}

	static SDValue LowerBITREVERSE(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		if (subtarget.HasXOP && !type.Is512BitVector)
			return LowerBITREVERSEXOP(op, dag);
		let inValue = op[0];
		SDLoc loc = op;
		// Split 512-bit ops without BWI so that we can still use the PSHUFB lowering.
		if (type.Is512BitVector && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		// Decompose 256-bit ops into smaller 128-bit ops on pre-AVX2.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntUnary(op, dag, loc);
		// Lower i8/i16/i32/i64 as vXi8 BITREVERSE + BSWAP
		if (!type.IsVector)
		{
			let vecVT = MVT.Vector(type, 128 / type.Bits);
			var res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, inValue);
			res = dag.GetNode(ISD.BITREVERSE, loc, MVT.v16i8, dag.GetBitcast(MVT.v16i8, res));
			res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, dag.GetBitcast(vecVT, res), dag.GetVectorIdxConstant(0, loc));
			return (type == MVT.i8) ? res : dag.GetNode(ISD.BSWAP, loc, type, res);
		}
		// Lower vXi16/vXi32/vXi64 as BSWAP + vXi8 BITREVERSE.
		if (type.Scalar != MVT.i8)
		{
			let byteVT = MVT.Vector(MVT.i8, type.Bits / 8);
			var res = dag.GetNode(ISD.BSWAP, loc, type, inValue);
			res = dag.GetBitcast(byteVT, res);
			res = dag.GetNode(ISD.BITREVERSE, loc, byteVT, res);
			return dag.GetBitcast(type, res);
		}
		let numElts = type.Count;
		// If we have GFNI, we can use GF2P8AFFINEQB to reverse the bits.
		if (subtarget.HasGFNI)
		{
			let matrix = GetGFNICtrlMask(ISD.BITREVERSE, dag, loc, type);
			return dag.GetNode(X86ISD.GF2P8AFFINEQB, loc, type, inValue, matrix, dag.GetTargetConstant(0, loc, MVT.i8));
		}
		// Perform BITREVERSE using PSHUFB lookups. Each byte is split into
		// two nibbles and a PSHUFB lookup to find the bitreverse of each
		// 0-15 value (moved to the other nibble).
		let nibbleMask = dag.GetConstant(0xF, loc, type);
		var lo = dag.GetNode(ISD.AND, loc, type, inValue, nibbleMask);
		var hi = dag.GetNode(ISD.SRL, loc, type, inValue, dag.GetConstant(4, loc, type));
		int32[?] loLUT = .(0x00, 0x80, 0x40, 0xC0, 0x20, 0xA0, 0x60, 0xE0, 0x10, 0x90, 0x50, 0xD0, 0x30, 0xB0, 0x70, 0xF0);
		int32[?] hiLUT = .(0x00, 0x08, 0x04, 0x0C, 0x02, 0x0A, 0x06, 0x0E, 0x01, 0x09, 0x05, 0x0D, 0x03, 0x0B, 0x07, 0x0F);
		let loMaskElts = scope List<SDValue>();
		let hiMaskElts = scope List<SDValue>();
		for (int i = 0; i < numElts; ++i)
		{
			loMaskElts.Add(dag.GetConstant((uint64)loLUT[i % 16], loc, MVT.i8));
			hiMaskElts.Add(dag.GetConstant((uint64)hiLUT[i % 16], loc, MVT.i8));
		}
		let loMask = dag.GetBuildVector(type, loc, loMaskElts);
		let hiMask = dag.GetBuildVector(type, loc, hiMaskElts);
		lo = dag.GetNode(X86ISD.PSHUFB, loc, type, loMask, lo);
		hi = dag.GetNode(X86ISD.PSHUFB, loc, type, hiMask, hi);
		return dag.GetNode(ISD.OR, loc, type, lo, hi);
	}

	static SDValue LowerPARITY(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		var x = op[0];
		let type = op.SimpleType;
		// Special case. If the input fits in 8-bits we can use a single 8-bit TEST.
		if ((type == MVT.i8) || dag.MaskedValueIsZero(x, APInt.BitsSetFrom(type.Bits, 8)))
		{
			x = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, x);
			let flags = dag.GetNode(X86ISD.CMP, loc, MVT.i32, x, dag.GetConstant(0, loc, MVT.i8));
			// Copy the inverse of the parity flag into a register with setcc.
			let setnp = GetSetCC(X86.COND_NP, flags, loc, dag);
			// Extend to the original type.
			return dag.GetNode(ISD.ZERO_EXTEND, loc, type, setnp);
		}
		// If we have POPCNT, use the default expansion.
		if (subtarget.HasPOPCNT)
			return default;
		if (type == MVT.i64)
		{
			// Xor the high and low 16-bits together using a 32-bit operation.
			let hi = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, dag.GetNode(ISD.SRL, loc, MVT.i64, x, dag.GetConstant(32, loc, MVT.i8)));
			let lo = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, x);
			x = dag.GetNode(ISD.XOR, loc, MVT.i32, lo, hi);
		}
		if (type != MVT.i16)
		{
			// Xor the high and low 16-bits together using a 32-bit operation.
			let hi16 = dag.GetNode(ISD.SRL, loc, MVT.i32, x, dag.GetConstant(16, loc, MVT.i8));
			x = dag.GetNode(ISD.XOR, loc, MVT.i32, x, hi16);
		}
		else
		{
			// If the input is 16-bits, we need to extend to use an i32 shift below.
			x = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, x);
		}
		// Finally xor the low 2 bytes together and use a 8-bit flag setting xor.
		// This should allow an h-reg to be used to save a shift.
		let hi = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, dag.GetNode(ISD.SRL, loc, MVT.i32, x, dag.GetConstant(8, loc, MVT.i8)));
		let lo = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, x);
		let vts = dag.GetVTList(MVT.i8, MVT.i32);
		let flags = dag.GetNode(X86ISD.XOR, loc, vts, lo, hi).GetValue(1);
		// Copy the inverse of the parity flag into a register with setcc.
		let setnp = GetSetCC(X86.COND_NP, flags, loc, dag);
		// Extend to the original type.
		return dag.GetNode(ISD.ZERO_EXTEND, loc, type, setnp);
	}
}
