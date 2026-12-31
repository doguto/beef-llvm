// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (loads and stores)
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
	/// Change a vector store into a pair of half-size vector stores.
	static SDValue SplitVectorStore(StoreSDNode store, SelectionDAG dag)
	{
		let storedVal = store.Val;
		// Splitting volatile memory ops is not allowed unless the operation was not
		// legal to begin with. Assume the input store is legal (this transform is
		// only used for targets with AVX). Note: It is possible that we have an
		// illegal type like v2i128, and so we could allow splitting a volatile store
		// in that case if that is important.
		if (!store.IsSimple)
			return default;
		SDLoc loc = store;
		SDValue value0 = default;
		SDValue value1 = default;
		(value0, value1) = SplitVector(storedVal, dag, loc);
		int halfOffset = value0.Type.StoreSize;
		let ptr0 = store.BasePtr;
		let ptr1 = dag.GetMemBasePlusOffset(ptr0, (uint64)halfOffset, loc);
		let ch0 = dag.GetStore(store.Chain, loc, value0, ptr0, store.PointerInfo, store.BaseAlign, store.mMMO.mFlags);
		let ch1 = dag.GetStore(store.Chain, loc, value1, ptr1, store.PointerInfo.WithOffset(halfOffset), store.BaseAlign, store.mMMO.mFlags);
		return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, ch0, ch1);
	}

	/// Scalarize a vector store, bitcasting to TargetVT to determine the scalar
	/// type.
	static SDValue ScalarizeVectorStore(StoreSDNode store, MVT storeVT, SelectionDAG dag)
	{
		var storedVal = store.Val;
		storedVal = dag.GetBitcast(storeVT, storedVal);
		// Splitting volatile memory ops is not allowed unless the operation was not
		// legal to begin with. We are assuming the input op is legal (this transform
		// is only used for targets with AVX).
		if (!store.IsSimple)
			return default;
		let storeSVT = storeVT.Scalar;
		let numElems = storeVT.Count;
		int scalarSize = EVT(storeSVT).StoreSize;
		SDLoc loc = store;
		let stores = scope List<SDValue>();
		for (int i = 0; i != numElems; ++i)
		{
			int offset = i * scalarSize;
			let ptr = dag.GetMemBasePlusOffset(store.BasePtr, (uint64)offset, loc);
			let scl = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, storeSVT, storedVal, dag.GetVectorIdxConstant((uint64)i, loc));
			let ch = dag.GetStore(store.Chain, loc, scl, ptr, store.PointerInfo.WithOffset(offset), store.BaseAlign, store.mMMO.mFlags);
			stores.Add(ch);
		}
		return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, stores);
	}

	static SDValue LowerStore(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let st = (StoreSDNode)op.mNode;
		SDLoc loc = st;
		var storedVal = st.Val;
		// Without AVX512DQ, we need to use a scalar type for v2i1/v4i1/v8i1 stores.
		if (storedVal.Type.IsVector && (storedVal.Type.Scalar == MVT.i1))
		{
			let numElts = storedVal.Type.Count;
			// We must pad with zeros to ensure we store zeroes to any unused bits.
			storedVal = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v16i1, dag.GetUndef(MVT.v16i1), storedVal, dag.GetVectorIdxConstant(0, loc));
			storedVal = dag.GetBitcast(MVT.i16, storedVal);
			storedVal = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, storedVal);
			// Make sure we store zeros in the extra bits.
			if (numElts < 8)
				storedVal = dag.GetZeroExtendInReg(storedVal, loc, EVT.Integer(numElts));
			return dag.GetStore(st.Chain, loc, storedVal, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		if (st.IsTruncatingStore)
			return default;
		// If this is a 256/512-bit store of concatenated ops, we are better off
		// splitting that store into two half-size stores. This avoids spurious use of
		// concatenated ops and each half can execute independently. Some cores would
		// split the op into halves anyway, so the concat is purely an extra op.
		let storeVT = storedVal.SimpleType;
		if (storeVT.Is256BitVector || storeVT.Is512BitVector)
		{
			if (storedVal.HasOneUse && IsFreeToSplitVector(storedVal, dag))
				return SplitVectorStore(st, dag);
			return default;
		}
		if (storeVT.Is32BitVector)
			return default;
		let tli = dag.mTLI;
		let wideVT = tli.GetTypeToTransformTo(storeVT);
		storedVal = dag.GetNode(ISD.CONCAT_VECTORS, loc, wideVT, storedVal, dag.GetUndef(storeVT));
		if (subtarget.HasSSE2)
		{
			// Widen the vector, cast to a v2x64 type, extract the single 64-bit element
			// and store it.
			let stVT = (subtarget.Is64Bit && storeVT.IsInteger) ? MVT.i64 : MVT.f64;
			let castVT = MVT.Vector(stVT, 2);
			storedVal = dag.GetBitcast(castVT, storedVal);
			storedVal = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, stVT, storedVal, dag.GetVectorIdxConstant(0, loc));
			return dag.GetStore(st.Chain, loc, storedVal, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		let tys = dag.GetVTList(MVT.Other);
		SDValue[?] ops = .(st.Chain, storedVal, st.BasePtr);
		return dag.GetMemIntrinsicNode(X86ISD.VEXTRACT_STORE, loc, tys, ops, MVT.i64, st.mMMO);
	}

	/// Lower vector extended loads using a shuffle. If SSSE3 is not available we
	/// may emit an illegal shuffle but the expansion is still better than scalar
	/// code. We generate sext/sext_invec for SEXTLOADs if it's available, otherwise
	/// we'll emit a shuffle and a arithmetic shift.
	/// FIXME: Is the expansion actually better than scalar code? It doesn't seem so.
	/// TODO: It is possible to support ZExt by zeroing the undef values during
	/// the shuffle phase or after the shuffle.
	static SDValue LowerLoad(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let regVT = op.SimpleType;
		let ld = (LoadSDNode)op.mNode;
		SDLoc loc = ld;
		// Without AVX512DQ, we need to use a scalar type for v2i1/v4i1/v8i1 loads.
		if (regVT.Scalar == MVT.i1)
		{
			let newLd = dag.GetLoad(MVT.i8, loc, ld.Chain, ld.BasePtr, ld.PointerInfo, ld.BaseAlign, ld.mMMO.mFlags);
			// Replace chain users with the new chain.
			var val = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i16, newLd);
			val = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, regVT, dag.GetBitcast(MVT.v16i1, val), dag.GetVectorIdxConstant(0, loc));
			return dag.GetMergeValues(SDValue[?](val, newLd.GetValue(1)), loc);
		}
		return default;
	}

	/// Return true if node is an ISD::AND or ISD::OR of two X86ISD::SETCC nodes
	/// each of which has no other use apart from the AND / OR.
	static bool IsAndOrOfSetCCs(SDValue op, ref int32 opc)
	{
		opc = op.Opcode;
		if ((opc != ISD.OR) && (opc != ISD.AND))
			return false;
		return (op[0].Opcode == X86ISD.SETCC) && op[0].HasOneUse && (op[1].Opcode == X86ISD.SETCC) && op[1].HasOneUse;
	}
}
