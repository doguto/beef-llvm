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
	/// Use PINSRB/PINSRW/PINSRD to create a build vector.
	static SDValue LowerBuildVectorAsInsert(SDValue op, SDLoc loc, APInt nonZeroMask, int numNonZero, int numZero, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		let numElts = type.Count;
		SDValue v = default;
		var first = true;
		for (int i = 0; i < numElts; i++)
		{
			let isNonZero = nonZeroMask[i];
			if (!isNonZero)
				continue;
			// If the build vector contains zeros or our first insertion is not the
			// first index then insert into zero vector to break any register
			// dependency else use SCALAR_TO_VECTOR.
			if (first)
			{
				first = false;
				if ((numZero != 0) || (0 != i))
					v = GetZeroVector(type, subtarget, dag, loc);
				else
				{
					v = dag.GetAnyExtOrTrunc(op[i], loc, MVT.i32);
					v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, v);
					v = dag.GetBitcast(type, v);
					continue;
				}
			}
			v = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, v, op[i], dag.GetVectorIdxConstant((uint64)i, loc));
		}
		return v;
	}

	/// Custom lower build_vector of v16i8.
	static SDValue LowerBuildVectorv16i8(SDValue op, SDLoc loc, APInt nonZeroMask, int numNonZero, int numZero, SelectionDAG dag, X86Subtarget subtarget)
	{
		if ((numNonZero > 8) && !subtarget.HasSSE41)
			return default;
		// SSE4.1 - use PINSRB to insert each byte directly.
		if (subtarget.HasSSE41)
			return LowerBuildVectorAsInsert(op, loc, nonZeroMask, numNonZero, numZero, dag, subtarget);
		SDValue v = default;
		// Pre-SSE4.1 - merge byte pairs and insert with PINSRW.
		// If both the lowest 16-bits are non-zero, then convert to MOVD.
		if (!(nonZeroMask.Extract(2, 0).IsZero) && !(nonZeroMask.Extract(2, 2).IsZero))
		{
			for (int i = 0; i != 4; i++)
			{
				if (!nonZeroMask[i])
					continue;
				var elt = dag.GetZExtOrTrunc(op[i], loc, MVT.i32);
				if (i != 0)
					elt = dag.GetNode(ISD.SHL, loc, MVT.i32, elt, dag.GetConstant((uint64)(i * 8), loc, MVT.i8));
				v = v.IsValid ? dag.GetNode(ISD.OR, loc, MVT.i32, v, elt) : elt;
			}
			v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, v);
			v = dag.GetNode(X86ISD.VZEXT_MOVL, loc, MVT.v4i32, v);
			v = dag.GetBitcast(MVT.v8i16, v);
		}
		for (int i = v.IsValid ? 4 : 0; i < 16; i += 2)
		{
			let thisIsNonZero = nonZeroMask[i];
			let nextIsNonZero = nonZeroMask[i + 1];
			if (!thisIsNonZero && !nextIsNonZero)
				continue;
			SDValue elt = default;
			if (thisIsNonZero)
			{
				if ((numZero != 0) || nextIsNonZero)
					elt = dag.GetZExtOrTrunc(op[i], loc, MVT.i32);
				else
					elt = dag.GetAnyExtOrTrunc(op[i], loc, MVT.i32);
			}
			if (nextIsNonZero)
			{
				var nextElt = op[i + 1];
				if ((i == 0) && (numZero != 0))
					nextElt = dag.GetZExtOrTrunc(nextElt, loc, MVT.i32);
				else
					nextElt = dag.GetAnyExtOrTrunc(nextElt, loc, MVT.i32);
				nextElt = dag.GetNode(ISD.SHL, loc, MVT.i32, nextElt, dag.GetConstant(8, loc, MVT.i8));
				if (thisIsNonZero)
					elt = dag.GetNode(ISD.OR, loc, MVT.i32, nextElt, elt);
				else
					elt = nextElt;
			}
			// If our first insertion is not the first index or zeros are needed, then
			// insert into zero vector. Otherwise, use SCALAR_TO_VECTOR (leaves high
			// elements undefined).
			if (!v.IsValid)
			{
				if ((i != 0) || (numZero != 0))
					v = GetZeroVector(MVT.v8i16, subtarget, dag, loc);
				else
				{
					v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, elt);
					v = dag.GetBitcast(MVT.v8i16, v);
					continue;
				}
			}
			elt = dag.GetNode(ISD.TRUNCATE, loc, MVT.i16, elt);
			v = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v8i16, v, elt, dag.GetVectorIdxConstant((uint64)(i / 2), loc));
		}
		return dag.GetBitcast(MVT.v16i8, v);
	}

	/// Custom lower build_vector of v8i16.
	static SDValue LowerBuildVectorv8i16(SDValue op, SDLoc loc, APInt nonZeroMask, int numNonZero, int numZero, SelectionDAG dag, X86Subtarget subtarget)
	{
		if ((numNonZero > 4) && !subtarget.HasSSE41)
			return default;
		// Use PINSRW to insert each byte directly.
		return LowerBuildVectorAsInsert(op, loc, nonZeroMask, numNonZero, numZero, dag, subtarget);
	}

	/// Custom lower build_vector of v4i32 or v4f32.
	static SDValue LowerBuildVectorv4x32(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// If this is a splat of a pair of elements, use MOVDDUP (unless the target
		// has XOP; in that case defer lowering to potentially use VPERMIL2PS).
		// Because we're creating a less complicated build vector here, we may enable
		// further folding of the MOVDDUP via shuffle transforms.
		if (subtarget.HasSSE3 && !subtarget.HasXOP && (op[0] == op[2]) && (op[1] == op[3]) && (op[0] != op[1]))
		{
			let type = op.SimpleType;
			let eltVT = type.Scalar;
			// Create a new build vector with the first 2 elements followed by undef
			// padding, bitcast to v2f64, duplicate, and bitcast back.
			SDValue[?] ops = .(op[0], op[1], dag.GetUndef(eltVT), dag.GetUndef(eltVT));
			let newBV = dag.GetBitcast(MVT.v2f64, dag.GetBuildVector(type, loc, ops));
			let dup = dag.GetNode(X86ISD.MOVDDUP, loc, MVT.v2f64, newBV);
			return dag.GetBitcast(type, dup);
		}
		// Find all zeroable elements.
		var zeroable = APInt.Zero(4);
		var undefs = APInt.Zero(4);
		for (int i = 0; i < 4; i++)
		{
			let elt = op[i];
			if (elt.IsUndef)
				undefs.SetBit(i);
			if (elt.IsUndef || IsZeroNode(elt))
				zeroable.SetBit(i);
		}
		// We only know how to deal with build_vector nodes where elements are either
		// zeroable or extract_vector_elt with constant index.
		SDValue firstNonZero = default;
		int firstNonZeroIdx = 0;
		for (int i = 0; i < 4; i++)
		{
			if (zeroable[i])
				continue;
			let elt = op[i];
			if ((elt.Opcode != ISD.EXTRACT_VECTOR_ELT) || !(elt[1].mNode is ConstantSDNode))
				return default;
			// Make sure that this node is extracting from a 128-bit vector.
			let type = elt[0].SimpleType;
			if (!type.Is128BitVector)
				return default;
			if (firstNonZero.mNode == null)
			{
				firstNonZero = elt;
				firstNonZeroIdx = i;
			}
		}
		var v1 = firstNonZero[0];
		let type = v1.SimpleType;
		// See if this build_vector can be lowered as a blend with zero.
		SDValue elt = default;
		int eltMaskIdx = 0;
		int eltIdx = 0;
		int32[4] mask = ?;
		for (eltIdx = 0; eltIdx < 4; eltIdx++)
		{
			if (zeroable[eltIdx])
			{
				// The zero vector will be on the right hand side.
				mask[eltIdx] = (.)(eltIdx + 4);
				continue;
			}
			elt = op.mNode[eltIdx];
			// By construction, Elt is a EXTRACT_VECTOR_ELT with constant index.
			eltMaskIdx = (int)elt.GetConstantOperand(1);
			if ((elt[0] != v1) || (eltMaskIdx != eltIdx))
				break;
			mask[eltIdx] = (.)eltIdx;
		}
		if (eltIdx == 4)
		{
			// Let the shuffle legalizer deal with blend operations.
			let vZeroOrUndef = (zeroable == undefs) ? dag.GetUndef(type) : GetZeroVector(type, subtarget, dag, loc);
			if (v1.SimpleType != type)
				v1 = dag.GetBitcast(type, v1);
			return dag.GetVectorShuffle(type, v1, v1, vZeroOrUndef, mask);
		}
		// See if we can lower this build_vector to a INSERTPS.
		if (!subtarget.HasSSE41)
			return default;
		var v2 = elt[0];
		if ((elt == firstNonZero) && (eltIdx == firstNonZeroIdx))
			v1 = default;
		var canFold = true;
		for (int i = eltIdx + 1; (i < 4) && canFold; i++)
		{
			if (zeroable[i])
				continue;
			let current = op.mNode[i];
			let srcVector = current.mNode[0];
			if (v1.mNode == null)
				v1 = srcVector;
			canFold = (srcVector == v1) && (current.GetConstantOperandAPInt(1) == ((uint64)i));
		}
		if (!canFold)
			return default;
		if (v1.SimpleType != MVT.v4f32)
			v1 = dag.GetBitcast(MVT.v4f32, v1);
		if (v2.SimpleType != MVT.v4f32)
			v2 = dag.GetBitcast(MVT.v4f32, v2);
		// Ok, we can emit an INSERTPS instruction.
		int zMask = (int)zeroable.ZExtValue;
		int insertPSMask = ((eltMaskIdx << 6) | (eltIdx << 4)) | zMask;
		let result = dag.GetNode(X86ISD.INSERTPS, loc, MVT.v4f32, v1, v2, dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
		return dag.GetBitcast(type, result);
	}

	/// Return a vector logical shift node.
	static SDValue GetVShift(bool isLeft, EVT type, SDValue srcOp, int numBits, SelectionDAG dag, TargetLowering tli, SDLoc loc)
	{
		var srcOp;
		let shVT = MVT.v16i8;
		int32 opc = isLeft ? X86ISD.VSHLDQ : X86ISD.VSRLDQ;
		srcOp = dag.GetBitcast(shVT, srcOp);
		let shiftVal = dag.GetTargetConstant((uint64)(numBits / 8), loc, MVT.i8);
		return dag.GetBitcast(type, dag.GetNode(opc, loc, shVT, srcOp, shiftVal));
	}

	static SDValue LowerAsSplatVectorLoad(SDValue srcOp, MVT type, SDLoc loc, SelectionDAG dag)
	{
		var srcOp;
		// Check if the scalar load can be widened into a vector load. And if
		// the address is "base + cst" see if the cst can be "absorbed" into
		// the shuffle mask.
		if (let ld = srcOp.mNode as LoadSDNode)
		{
			var ptr = ld.BasePtr;
			if (!SDPattern.IsNormalLoad(ld) || !ld.IsSimple)
				return default;
			let pvt = ld.GetType(0);
			if ((pvt != MVT.i32) && (pvt != MVT.f32))
				return default;
			int fi = -1;
			int64 offset = 0;
			if (let fiNode = ptr.mNode as FrameIndexSDNode)
			{
				fi = fiNode.mIndex;
				offset = 0;
			}
			else if (dag.IsBaseWithConstantOffset(ptr) && (ptr[0].mNode is FrameIndexSDNode))
			{
				fi = ((FrameIndexSDNode)ptr[0].mNode).mIndex;
				offset = (int64)ptr.GetConstantOperand(1);
				ptr = ptr[0];
			}
			else
				return default;
			// FIXME: 256-bit vector instructions don't require a strict alignment,
			// improve this code to support it better.
			let requiredAlign = (uint64)(type.Bits / 8);
			let chain = ld.Chain;
			// Make sure the stack object alignment is at least 16 or 32.
			let mfi = dag.mMF.mFrame;
			let inferredAlign = dag.InferPtrAlign(ptr);
			if ((inferredAlign == 0) || (inferredAlign < requiredAlign))
			{
				if (MachineFrameInfo.IsFixedIndex(fi))
				{
					// Can't change the alignment. FIXME: It's possible to compute
					// the exact stack offset and reference FI + adjust offset instead.
					// If someone *really* cares about this. That's the way to implement it.
					return default;
				}
				else
					mfi.SetObjectAlign(fi, requiredAlign);
			}
			// (Offset % 16 or 32) must be multiple of 4. Then address is then
			// Ptr + (Offset & ~15).
			if (offset < 0)
				return default;
			if ((((uint64)offset % requiredAlign) & 3) != 0)
				return default;
			int64 startOffset = offset & ~((int64)(requiredAlign - 1));
			if (startOffset != 0)
			{
				SDLoc loc = ptr;
				ptr = dag.GetNode(ISD.ADD, loc, ptr.Type, ptr, dag.GetConstant((uint64)startOffset, loc, ptr.Type));
			}
			int eltNo = (offset - startOffset) >> 2;
			let numElems = type.Count;
			let nvt = EVT.Vector(pvt, numElems, type.IsScalableVector);
			let v1 = dag.GetLoad(nvt, loc, chain, ptr, ld.PointerInfo.WithOffset(startOffset));
			let mask = scope List<int32>()..Resize(numElems, (.)eltNo);
			return dag.GetVectorShuffle(nvt, loc, v1, dag.GetUndef(nvt), mask);
		}
		return default;
	}

	/// Recurse to find a LoadSDNode source and the accumulated ByteOffest.
	static bool FindEltLoadSrc(SDValue elt, ref LoadSDNode ld, ref int64 byteOffset)
	{
		if (SDPattern.IsNonExtLoad(elt.mNode))
		{
			let baseLd = (LoadSDNode)elt.mNode;
			if (!baseLd.IsSimple)
				return false;
			ld = baseLd;
			byteOffset = 0;
			return true;
		}
		switch (elt.Opcode)
		{
		case ISD.BITCAST, ISD.TRUNCATE, ISD.SCALAR_TO_VECTOR:
			return FindEltLoadSrc(elt[0], ref ld, ref byteOffset);
		case ISD.SRL:
			if (let amtC = elt[1].mNode as ConstantSDNode)
			{
				let amt = amtC.ZExtValue;
				if (((amt % 8) == 0) && FindEltLoadSrc(elt[0], ref ld, ref byteOffset))
				{
					byteOffset += (int64)(amt / 8);
					return true;
				}
			}
		case ISD.EXTRACT_VECTOR_ELT:
			if (let idxC = elt[1].mNode as ConstantSDNode)
			{
				let src = elt[0];
				int srcSizeInBits = src.ScalarBits;
				int dstSizeInBits = elt.ScalarBits;
				if ((dstSizeInBits == srcSizeInBits) && ((srcSizeInBits % 8) == 0) && FindEltLoadSrc(src, ref ld, ref byteOffset))
				{
					let idx = idxC.ZExtValue;
					byteOffset += (int64)(idx * (uint64)(srcSizeInBits / 8));
					return true;
				}
			}
		}
		return false;
	}

	/// Given the initializing elements 'Elts' of a vector of type 'VT', see if the
	/// elements can be replaced by a single large load which has the same value as
	/// a build_vector or insert_subvector whose loaded operands are 'Elts'.
	/// Example: <load i32 *a, load i32 *a+4, zero, undef> -> zextload a
	static SDValue EltsFromConsecutiveLoads(EVT type, Span<SDValue> elts, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget, bool isAfterLegalize,
		int depth = 0)
	{
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		// Limit search depth.
		if ((type.ScalarBits % 8) != 0)
			return default;
		let numElems = elts.Count;
		int lastLoadedElt = -1;
		var loadMask = APInt.Zero(numElems);
		var zeroMask = APInt.Zero(numElems);
		var undefMask = APInt.Zero(numElems);
		let loads = scope List<LoadSDNode>()..Resize(numElems, null);
		let byteOffsets = scope List<int64>()..Resize(numElems, 0);
		// For each element in the initializer, see if we've found a load, zero or an
		// undef.
		for (int i = 0; i < numElems; i++)
		{
			let elt = SDPattern.PeekThroughBitcasts(elts[i]);
			if (elt.mNode == null)
				return default;
			if (elt.IsUndef)
			{
				undefMask.SetBit(i);
				continue;
			}
			if (IsZeroNode(elt) || SDPattern.IsBuildVectorAllZeros(elt.mNode))
			{
				zeroMask.SetBit(i);
				continue;
			}
			// Each loaded element must be the correct fractional portion of the
			// requested vector load.
			int eltSizeInBits = elt.Bits;
			if ((numElems * eltSizeInBits) != type.Bits)
				return default;
			if (!FindEltLoadSrc(elt, ref loads[i], ref byteOffsets[i]) || (byteOffsets[i] < 0))
				return default;
			int loadSizeInBits = loads[i].GetType(0).Bits;
			if (((byteOffsets[i] * 8) + eltSizeInBits) > loadSizeInBits)
				return default;
			loadMask.SetBit(i);
			lastLoadedElt = i;
		}
		// Handle Special Cases - all undef or undef/zero.
		if (undefMask.PopCount() == numElems)
			return dag.GetUndef(type);
		if ((zeroMask.PopCount() + undefMask.PopCount()) == numElems)
			return type.IsInteger ? dag.GetConstant(0, loc, type) : dag.GetConstantFP(0.0, loc, type);
		let tli = dag.mTLI;
		let firstLoadedElt = loadMask.CountTrailingZeros();
		let eltBase = SDPattern.PeekThroughBitcasts(elts[firstLoadedElt]);
		let eltBaseVT = eltBase.Type;
		let ldBase = loads[firstLoadedElt];
		int baseSizeInBits = eltBaseVT.StoreSizeInBits;
		int baseSizeInBytes = baseSizeInBits / 8;
		int numLoadedElts = (1 + lastLoadedElt) - firstLoadedElt;
		int loadSizeInBits = numLoadedElts * baseSizeInBits;
		// TODO: Support offsetting the base load.
		if (byteOffsets[firstLoadedElt] != 0)
			return default;
		// Check to see if the element's load is consecutive to the base load
		// or offset from a previous (already checked) load.
		bool CheckConsecutiveLoad(LoadSDNode baseValue, int eltIdx)
		{
			let ld = loads[eltIdx];
			let byteOffset = byteOffsets[eltIdx];
			if ((byteOffset != 0) && ((byteOffset % baseSizeInBytes) == 0))
			{
				int64 baseIdx = eltIdx - (byteOffset / baseSizeInBytes);
				return (0 <= baseIdx) && (baseIdx < numElems) && loadMask[baseIdx] && (loads[baseIdx] == ld) && (byteOffsets[baseIdx] == 0);
			}
			int stride = eltIdx - firstLoadedElt;
			if (dag.AreNonVolatileConsecutiveLoads(ld, baseValue, baseSizeInBytes, stride))
				return true;
			// Try again using the memory load size (we might have broken a large load
			// into smaller elements), ensure the stride is the full memory load size
			// apart and a whole number of elements fit in each memory load.
			int baseMemSizeInBits = baseValue.mMemoryVT.Bits;
			if ((((stride * baseSizeInBits) % baseMemSizeInBits) == 0) && ((baseMemSizeInBits % baseSizeInBits) == 0))
			{
				int scale = baseMemSizeInBits / baseSizeInBits;
				return dag.AreNonVolatileConsecutiveLoads(ld, baseValue, baseMemSizeInBits / 8, stride / scale);
			}
			return false;
		}
		// Consecutive loads can contain UNDEFS but not ZERO elements.
		// Consecutive loads with UNDEFs and ZEROs elements require a
		// an additional shuffle stage to clear the ZERO elements.
		var isConsecutiveLoad = true;
		var isConsecutiveLoadWithZeros = true;
		for (int i = firstLoadedElt + 1; i <= lastLoadedElt; i++)
		{
			if (loadMask[i])
			{
				if (!CheckConsecutiveLoad(ldBase, i))
				{
					isConsecutiveLoad = false;
					isConsecutiveLoadWithZeros = false;
					break;
				}
			}
			else if (zeroMask[i])
				isConsecutiveLoad = false;
		}
		SDValue CreateLoad(EVT type, LoadSDNode ldBase)
		{
			let mmoFlags = ldBase.mMMO.mFlags;
			let newLd = dag.GetLoad(type, loc, ldBase.Chain, ldBase.BasePtr, ldBase.PointerInfo, ldBase.BaseAlign, mmoFlags);
			for (let ld in loads)
			{
				if (ld != null)
					dag.MakeEquivalentMemoryOrdering(ld, newLd);
			}
			return newLd;
		}
		// Check if the base load is entirely dereferenceable.
		let isDereferenceable = ldBase.PointerInfo.IsDereferenceable((uint64)(type.Bits / 8), dag.mDataLayout);
		// LOAD - all consecutive load/undefs (must start/end with a load or be
		// entirely dereferenceable). If we have found an entire vector of loads and
		// undefs, then return a large load of the entire vector width starting at the
		// base pointer. If the vector contains zeros, then attempt to shuffle those
		// elements.
		if ((firstLoadedElt == 0) && ((numLoadedElts == numElems) || isDereferenceable) && (isConsecutiveLoad || isConsecutiveLoadWithZeros))
		{
			if (isAfterLegalize && !tli.IsOperationLegal(ISD.LOAD, type))
				return default;
			// Don't create 256-bit non-temporal aligned loads without AVX2 as these
			// will lower to regular temporal loads and use the cache.
			if (ldBase.IsNonTemporal && (ldBase.Align >= 32) && type.Is256BitVector && !subtarget.HasInt256)
				return default;
			if (numElems == 1)
				return dag.GetBitcast(type, elts[firstLoadedElt]);
			if (zeroMask.IsZero)
				return CreateLoad(type, ldBase);
			// IsConsecutiveLoadWithZeros - we need to create a shuffle of the loaded
			// vector and a zero vector to clear out the zero elements.
			if (!isAfterLegalize && type.IsVector)
			{
				let numMaskElts = type.Count;
				if ((numMaskElts % numElems) == 0)
				{
					int scale = numMaskElts / numElems;
					let clearMask = scope List<int32>()..Resize(numMaskElts, -1);
					for (int i = 0; i < numElems; i++)
					{
						if (undefMask[i])
							continue;
						int offset = zeroMask[i] ? numMaskElts : 0;
						for (int j = 0; j != scale; j++)
							clearMask[(i * scale) + j] = (.)(((i * scale) + j) + offset);
					}
					let v = CreateLoad(type, ldBase);
					let z = type.IsInteger ? dag.GetConstant(0, loc, type) : dag.GetConstantFP(0.0, loc, type);
					return dag.GetVectorShuffle(type, loc, v, z, clearMask);
				}
			}
		}
		// If the upper half of a ymm/zmm load is undef then just load the lower half.
		if (type.Is256BitVector || type.Is512BitVector)
		{
			int halfNumElems = numElems / 2;
			if (undefMask.Extract(halfNumElems, halfNumElems).IsAllOnes)
			{
				let halfVT = EVT.Vector(type.Scalar, halfNumElems);
				let halfLD = EltsFromConsecutiveLoads(halfVT, elts.Slice(0, elts.Length - halfNumElems), loc, dag, subtarget, isAfterLegalize, depth + 1);
				if (halfLD.IsValid)
					return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, dag.GetUndef(type), halfLD, dag.GetVectorIdxConstant(0, loc));
			}
		}
		// VZEXT_LOAD - consecutive 32/64-bit load/undefs followed by zeros/undefs.
		if (isConsecutiveLoad && (firstLoadedElt == 0) && (((loadSizeInBits == 16) &&
			subtarget.HasFP16) || (loadSizeInBits == 32) || (loadSizeInBits == 64)) && (type.Is128BitVector || type.Is256BitVector || type.Is512BitVector))
		{
			let vecSVT = type.IsFloatingPoint ? MVT.FloatingPoint(loadSizeInBits) : MVT.Integer(loadSizeInBits);
			var vecVT = MVT.Vector(vecSVT, type.Bits / loadSizeInBits);
			// Allow v4f32 on SSE1 only targets.
			// FIXME: Add more isel patterns so we can just use VT directly.
			if (!subtarget.HasSSE2 && (type == MVT.v4f32))
				vecVT = MVT.v4f32;
			if (tli.IsTypeLegal(vecVT))
			{
				let tys = dag.GetVTList(vecVT, MVT.Other);
				SDValue[?] ops = .(ldBase.Chain, ldBase.BasePtr);
				let resNode = dag.GetMemIntrinsicNode(X86ISD.VZEXT_LOAD, loc, tys, ops, vecSVT, ldBase.PointerInfo, ldBase.BaseAlign, MachineMemOperand.Flags.Load);
				for (let ld in loads)
				{
					if (ld != null)
						dag.MakeEquivalentMemoryOrdering(ld, resNode);
				}
				return dag.GetBitcast(type, resNode);
			}
		}
		// BROADCAST - match the smallest possible repetition pattern, load that
		// scalar/subvector element and then broadcast to the entire vector.
		if (zeroMask.IsZero && MathExtras.IsPowerOf2((uint32)numElems) && subtarget.HasAVX &&
			(type.Is128BitVector || type.Is256BitVector || type.Is512BitVector))
		{
			for (int subElems = 1; subElems < numElems; subElems *= 2)
			{
				int repeatSize = subElems * baseSizeInBits;
				let scalarSize = Math.Min(repeatSize, 64);
				if (!subtarget.HasAVX2 && (scalarSize < 32))
					continue;
				// Don't attempt a 1:N subvector broadcast - it should be caught by
				// combineConcatVectorOps, else will cause infinite loops.
				if ((repeatSize > scalarSize) && (subElems == 1))
					continue;
				var match = true;
				let repeatedLoads = scope List<SDValue>()..Resize(subElems, dag.GetUndef(eltBaseVT));
				for (int i = 0; (i != numElems) && match; i++)
				{
					if (!loadMask[i])
						continue;
					let elt = SDPattern.PeekThroughBitcasts(elts[i]);
					if (repeatedLoads[i % subElems].IsUndef)
						repeatedLoads[i % subElems] = elt;
					else
						match &= repeatedLoads[i % subElems] == elt;
				}
				// We must have loads at both ends of the repetition.
				match &= !repeatedLoads.Front.IsUndef;
				match &= !repeatedLoads.Back.IsUndef;
				if (!match)
					continue;
				var repeatVT = (type.IsInteger && ((repeatSize != 64) || tli.IsTypeLegal(MVT.i64))) ? EVT.Integer(scalarSize) : EVT.FloatingPoint(scalarSize);
				if (repeatSize > scalarSize)
					repeatVT = EVT.Vector(repeatVT, repeatSize / scalarSize);
				let broadcastVT = EVT.Vector(repeatVT.Scalar, type.Bits / scalarSize);
				if (tli.IsTypeLegal(broadcastVT))
				{
					let repeatLoad = EltsFromConsecutiveLoads(repeatVT, repeatedLoads, loc, dag, subtarget, isAfterLegalize, depth + 1);
					if (repeatLoad.IsValid)
					{
						var broadcast = repeatLoad;
						if (repeatSize > scalarSize)
						{
							while (broadcast.Bits < type.Bits)
								broadcast = ConcatSubVectors(broadcast, broadcast, dag, loc);
						}
						else
						{
							if (!subtarget.HasAVX2 && !MayFoldLoadIntoBroadcastFromMem(repeatLoad, repeatVT.Scalar.Simple, subtarget, true))
								return default;
							broadcast = dag.GetNode(X86ISD.VBROADCAST, loc, broadcastVT, repeatLoad);
						}
						return dag.GetBitcast(type, broadcast);
					}
				}
			}
		}
		// REVERSE - attempt to match the loads in reverse and then shuffle back.
		// TODO: Do this for any permute or mismatching element counts.
		if ((depth == 0) && zeroMask.IsZero && undefMask.IsZero && tli.IsTypeLegal(type) && type.IsVector && (numElems == type.Count))
		{
			let reverseElts = scope List<SDValue>();
			for (let elt in elts.Reversed)
				reverseElts.Add(elt);
			let revLd = EltsFromConsecutiveLoads(type, reverseElts, loc, dag, subtarget, isAfterLegalize, depth + 1);
			if (revLd.IsValid)
			{
				let reverseMask = scope List<int32>()..Resize(numElems);
				for (int i < numElems)
					reverseMask[i] = (.)(numElems - 1 - i);
				return dag.GetVectorShuffle(type, loc, revLd, dag.GetUndef(type), reverseMask);
			}
		}
		return default;
	}

	/// Combine a vector ops (shuffles etc.) that is equal to build_vector load1,
	/// load2, load3, load4, <0, 1, 2, 3> into a vector load if the load addresses
	/// are consecutive, non-overlapping, and in the right order.
	static SDValue CombineToConsecutiveLoads(EVT type, SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget, bool isAfterLegalize)
	{
		let elts = scope List<SDValue>();
		let e = type.Count;
		for (int i = 0; i != e; i++)
		{
			let elt = GetShuffleScalarElt(op, i, dag, 0);
			if (elt.IsValid)
			{
				elts.Add(elt);
				continue;
			}
			return default;
		}
		return EltsFromConsecutiveLoads(type, elts, loc, dag, subtarget, isAfterLegalize);
	}

	/// The constant with the given bits for an element of a vector of the type.
	static Constant GetConstantScalar(MVT type, APInt value, Context context)
	{
		if (!type.IsFloatingPoint)
			return context.GetInt(context.GetInt(type.ScalarBits), value);
		// Elements of type bfloat are taken as half, like upstream.
		let kind = (type.ScalarBits == 16) ? FloatKind.Half : (type.ScalarBits == 32) ? FloatKind.Single : FloatKind.Double;
		return context.GetFP(FloatingPointType(kind, context), APFloat(kind, value));
	}

	static IRType FloatingPointType(FloatKind kind, Context context) => (kind == .Half) ? context.GetSimple(.Half) : (kind == .Single) ? context.FloatType : context.DoubleType;

	static Constant GetConstantVector(MVT type, Span<APInt> bits, APInt undefs, Context context)
	{
		let elements = scope List<Constant>();
		for (int i < bits.Length)
			elements.Add(undefs[i] ? null : GetConstantScalar(type, bits[i], context));
		return GetConstantVector(EVT(type.Scalar).GetType(context), elements, context);
	}

	/// A fixed vector. Elements that are null are undefined.
	static Constant GetConstantVector(IRType elementType, Span<Constant> elements, Context context)
	{
		for (var element in ref elements)
		{
			if (element == null)
				element = context.GetUndef(elementType);
		}
		return context.GetAggregate(context.GetVector(elementType, (uint64)elements.Length, false), elements);
	}

	static Constant GetConstantVector(MVT type, APInt splatValue, int splatBitSize, Context context)
	{
		int scalarSize = type.ScalarBits;
		if (scalarSize == splatBitSize)
			return GetConstantScalar(type, splatValue, context);
		let elements = scope List<Constant>();
		for (int i < splatBitSize / scalarSize)
			elements.Add(GetConstantScalar(type, splatValue.Extract(scalarSize, scalarSize * i), context));
		return GetConstantVector(elements[0].mType, elements, context);
	}

	static bool IsFoldableUseOfShuffle(SDNode n)
	{
		for (let u in n.Users)
		{
			int32 opc = u.mOpcode;
			// VPERMV/VPERMV3 shuffles can never fold their index operands.
			if ((opc == X86ISD.VPERMV) && (u[0].mNode == n))
				return false;
			if ((opc == X86ISD.VPERMV3) && (u[1].mNode == n))
				return false;
			if (IsTargetShuffle(opc))
				return true;
			if (opc == ISD.BITCAST)
				return IsFoldableUseOfShuffle(u);
			if (n.HasOneUse)
			{
				// TODO, there may be some general way to know if a SDNode can
				// be folded. We now only know whether an MI is foldable.
				if ((opc == X86ISD.VPDPBUSD) && (u[2].mNode != n))
					return false;
				return true;
			}
		}
		return false;
	}

	/// If the node has a single use by a VSELECT then AVX512 targets may be able to
	/// fold as a predicated instruction.
	static bool IsMaskableNode(SDValue v, X86Subtarget subtarget)
	{
		int sizeInBits = v.Bits;
		if (((sizeInBits == 512) && subtarget.HasAVX512) || ((sizeInBits >= 128) && subtarget.HasVLX))
		{
			if (v.HasOneUse && (v.mNode.FirstUser.mOpcode == ISD.VSELECT) && (v.mNode.FirstUser[0].ScalarBits == 1))
				return true;
		}
		return false;
	}

	/// Attempt to use the vbroadcast instruction to generate a splat value
	/// from a splat BUILD_VECTOR which uses:
	///  a. A single scalar load, or a constant.
	///  b. Repeated pattern of constants (e.g. <0,1,0,1> or <0,1,2,3,0,1,2,3>).
	/// The VBROADCAST node is returned when a pattern is found,
	/// or SDValue() otherwise.
	static SDValue LowerBuildVectorAsBroadcast(BuildVectorSDNode bvOp, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		// VBROADCAST requires AVX.
		// TODO: Splats could be generated for non-AVX CPUs using SSE
		// instructions, but there's less potential gain for only 128-bit vectors.
		if (!subtarget.HasAVX)
			return default;
		let type = bvOp.GetSimpleType(0);
		let numElts = type.Count;
		let tli = dag.mTLI;
		// See if the build vector is a repeating sequence of scalars (inc. splat).
		SDValue ld = default;
		let undefElements = scope List<bool>();
		let sequence = scope List<SDValue>();
		if (bvOp.GetRepeatedSequence(sequence, undefElements))
		{
			if (sequence.Count == 1)
				ld = sequence[0];
		}
		// Attempt to use VBROADCASTM
		// From this pattern:
		// a. t0 = (zext_i64 (bitcast_i8 v2i1 X))
		// b. t1 = (build_vector t0 t0)
		// Create (VBROADCASTM v2i1 X)
		if (!sequence.IsEmpty && subtarget.HasCDI)
		{
			// If not a splat, are the upper sequence values zeroable?
			let seqLen = sequence.Count;
			let upperZeroOrUndef = (seqLen == 1) || AllOf(((Span<SDValue>)sequence).Slice(1), scope (v) => !v.IsValid || SDPattern.IsNullConstantOrUndef(v));
			let op0 = sequence[0];
			if (upperZeroOrUndef && ((op0.Opcode == ISD.BITCAST) || ((op0.Opcode == ISD.ZERO_EXTEND) && (op0[0].Opcode == ISD.BITCAST))))
			{
				let bOperand = (op0.Opcode == ISD.BITCAST) ? op0[0] : op0[0][0];
				let maskVT = bOperand.SimpleType;
				let eltType = MVT.Integer(type.ScalarBits * seqLen);
				if (((eltType == MVT.i64) && (maskVT == MVT.v8i1)) || ((eltType == MVT.i32) && (maskVT == MVT.v16i1)))
				{
					// for broadcastmw2d
					var bcstVT = MVT.Vector(eltType, numElts / seqLen);
					if (!type.Is512BitVector && !subtarget.HasVLX)
					{
						int scale = 512 / type.Bits;
						bcstVT = MVT.Vector(eltType, scale * (numElts / seqLen));
					}
					var bcst = dag.GetNode(X86ISD.VBROADCASTM, loc, bcstVT, bOperand);
					if (bcstVT.Bits != type.Bits)
						bcst = ExtractSubVector(bcst, 0, dag, loc, type.Bits);
					return dag.GetBitcast(type, bcst);
				}
			}
		}
		int numUndefElts = 0;
		for (let isUndef in undefElements)
			numUndefElts += isUndef ? 1 : 0;
		if (!ld.IsValid || ((numElts - numUndefElts) <= 1))
		{
			APInt splatValue = default;
			APInt undef = default;
			int splatBitSize = 0;
			bool hasUndef = false;
			// Check if this is a repeated constant pattern suitable for broadcasting.
			if (bvOp.IsConstantSplat(out splatValue, out undef, out splatBitSize, out hasUndef) && (splatBitSize > type.ScalarBits) && (splatBitSize < type.Bits))
			{
				// Avoid replacing with broadcast when it's a use of a shuffle
				// instruction to preserve the present custom lowering of shuffles.
				if (IsFoldableUseOfShuffle(bvOp))
					return default;
				// replace BUILD_VECTOR with broadcast of the repeated constants.
				let ctx = dag.mContext;
				let pvt = tli.GetPointerTy(dag.mDataLayout);
				if ((splatBitSize == 32) || (splatBitSize == 64) || ((splatBitSize < 32) && subtarget.HasAVX2))
				{
					// Load the constant scalar/subvector and broadcast it.
					let cvt = MVT.Integer(splatBitSize);
					let c = GetConstantVector(type, splatValue, splatBitSize, ctx);
					var cp = dag.GetConstantPool(c, pvt);
					int repeatValue = type.Bits / splatBitSize;
					let alignment = ((ConstantPoolSDNode)cp.mNode).mAlign;
					let tys = dag.GetVTList(MVT.Vector(cvt, repeatValue), MVT.Other);
					SDValue[?] ops = .(dag.EntryNode, cp);
					let mpi = MachinePointerInfo.ConstantPool(dag.mMF);
					let brdcst = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, cvt, mpi, alignment, MachineMemOperand.Flags.Load);
					return dag.GetBitcast(type, brdcst);
				}
				if (splatBitSize > 64)
				{
					// Load the vector of constants and broadcast it.
					let vecC = GetConstantVector(type, splatValue, splatBitSize, ctx);
					var vcp = dag.GetConstantPool(vecC, pvt);
					int numElm = splatBitSize / type.ScalarBits;
					let vvt = MVT.Vector(type.Scalar, numElm);
					let alignment = ((ConstantPoolSDNode)vcp.mNode).mAlign;
					let tys = dag.GetVTList(type, MVT.Other);
					SDValue[?] ops = .(dag.EntryNode, vcp);
					let mpi = MachinePointerInfo.ConstantPool(dag.mMF);
					return dag.GetMemIntrinsicNode(X86ISD.SUBV_BROADCAST_LOAD, loc, tys, ops, vvt, mpi, alignment, MachineMemOperand.Flags.Load);
				}
			}
			// If we are moving a scalar into a vector (Ld must be set and all elements
			// but 1 are undef) and that operation is not obviously supported by
			// vmovd/vmovq/vmovss/vmovsd, then keep trying to form a broadcast.
			// That's better than general shuffling and may eliminate a load to GPR and
			// move from scalar to vector register.
			if (!ld.IsValid || ((numElts - numUndefElts) != 1))
				return default;
			int scalarSize = ld.Bits;
			if (!(undefElements[0] || ((scalarSize != 32) && (scalarSize != 64))))
				return default;
		}
		let constSplatVal = (ld.Opcode == ISD.Constant) || (ld.Opcode == ISD.ConstantFP);
		let isLoad = SDPattern.IsNormalLoad(ld.mNode);
		// TODO: Handle broadcasts of non-constant sequences.
		// Make sure that all of the users of a non-constant load are from the
		// BUILD_VECTOR node.
		// FIXME: Is the use count needed for non-constant, non-load case?
		if (!constSplatVal && !isLoad && !bvOp.IsOnlyUserOf(ld.mNode))
			return default;
		int scalarSize = ld.Bits;
		let isGE256 = type.Bits >= 256;
		// When optimizing for size, generate up to 5 extra bytes for a broadcast
		// instruction to save 8 or more bytes of constant pool data.
		// TODO: If multiple splats are generated to load the same constant,
		// it may be detrimental to overall size. There needs to be a way to detect
		// that condition to know if this is truly a size win.
		let optForSize = dag.ShouldOptForSize;
		// Handle broadcasting a single constant scalar from the constant pool
		// into a vector.
		// On Sandybridge (no AVX2), it is still better to load a constant vector
		// from the constant pool and not to broadcast it from a scalar.
		// But override that restriction when optimizing for size.
		// TODO: Check if splatting is recommended for other AVX-capable CPUs.
		if (constSplatVal && (subtarget.HasAVX2 || optForSize))
		{
			let cvt = ld.Type;
			// Splat f16, f32, i32, v4f64, v4i64 in all cases with AVX2.
			// For size optimization, also splat v2f64 and v2i64, and for size opt
			// with AVX2, also splat i8 and i16.
			// With pattern matching, the VBROADCAST node may become a VMOVDDUP.
			if ((scalarSize == 32) || ((scalarSize == 64) && (isGE256 || subtarget.HasVLX)) || ((cvt == MVT.f16) && subtarget.HasAVX2) || (optForSize &&
				((scalarSize == 64) || subtarget.HasAVX2)))
			{
				Constant c = null;
				if (let ci = ld.mNode as ConstantSDNode)
					c = ci.mValue;
				else if (let cf = ld.mNode as ConstantFPSDNode)
					c = cf.mValue;
				var cp = dag.GetConstantPool(c, tli.GetPointerTy(dag.mDataLayout));
				let alignment = ((ConstantPoolSDNode)cp.mNode).mAlign;
				let tys = dag.GetVTList(type, MVT.Other);
				SDValue[?] ops = .(dag.EntryNode, cp);
				let mpi = MachinePointerInfo.ConstantPool(dag.mMF);
				return dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, cvt, mpi, alignment, MachineMemOperand.Flags.Load);
			}
		}
		// Handle AVX2 in-register broadcasts.
		if (!isLoad && subtarget.HasInt256 && ((scalarSize == 32) || (isGE256 && (scalarSize == 64))))
			return dag.GetNode(X86ISD.VBROADCAST, loc, type, ld);
		// The scalar source must be a normal load.
		if (!isLoad)
			return default;
		// Make sure the non-chain result is only used by this build vector.
		if (!ld.mNode.HasNUsesOfValue(numElts - numUndefElts, 0))
			return default;
		if ((scalarSize == 32) || (isGE256 && (scalarSize == 64)) || (subtarget.HasVLX && (scalarSize == 64)))
		{
			let ln = (LoadSDNode)ld.mNode;
			let tys = dag.GetVTList(type, MVT.Other);
			SDValue[?] ops = .(ln.Chain, ln.BasePtr);
			let bCast = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
			dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bCast.GetValue(1));
			return bCast;
		}
		// The integer check is needed for the 64-bit into 128-bit so it doesn't match
		// double since there is no vbroadcastsd xmm
		if (subtarget.HasInt256 && ld.Type.IsInteger && ((scalarSize == 8) || (scalarSize == 16) || (scalarSize == 64)))
		{
			let ln = (LoadSDNode)ld.mNode;
			let tys = dag.GetVTList(type, MVT.Other);
			SDValue[?] ops = .(ln.Chain, ln.BasePtr);
			let bCast = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
			dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bCast.GetValue(1));
			return bCast;
		}
		if ((scalarSize == 16) && subtarget.HasFP16 && isGE256)
			return dag.GetNode(X86ISD.VBROADCAST, loc, type, ld);
		// Unsupported broadcast.
		return default;
	}

	/// For an EXTRACT_VECTOR_ELT with a constant index return the real
	/// underlying vector and index.
	/// Modifies \p ExtractedFromVec to the real vector and returns the real
	/// index.
	static int GetUnderlyingExtractedFromVec(ref SDValue extractedFromVec, SDValue extIdx)
	{
		int idx = (int)extIdx.mNode.AsZExtValue;
		if (!(extractedFromVec.mNode is ShuffleVectorSDNode))
			return idx;
		// For 256-bit vectors, LowerEXTRACT_VECTOR_ELT_SSE4 may have already
		// lowered this:
		//   (extract_vector_elt (v8f32 %1), Constant<6>)
		// to:
		//   (extract_vector_elt (vector_shuffle<2,u,u,u>
		//                           (extract_subvector (v8f32 %0), Constant<4>),
		//                           undef)
		//                       Constant<0>)
		// In this case the vector is the extract_subvector expression and the index
		// is 2, as specified by the shuffle.
		let svOp = (ShuffleVectorSDNode)extractedFromVec.mNode;
		let shuffleVec = svOp[0];
		let shuffleVecVT = shuffleVec.SimpleType;
		let shuffleIdx = svOp.Mask[idx];
		if (IsUndefOrInRange(shuffleIdx, 0, shuffleVecVT.Count))
		{
			extractedFromVec = shuffleVec;
			return shuffleIdx;
		}
		return idx;
	}

	static SDValue BuildFromShuffleMostly(SDValue op, SDLoc loc, SelectionDAG dag)
	{
		let type = op.SimpleType;
		// Skip if insert_vec_elt is not supported.
		let tli = dag.mTLI;
		if (!tli.IsOperationLegalOrCustom(ISD.INSERT_VECTOR_ELT, type))
			return default;
		let numElems = op.NumOperands;
		SDValue vecIn1 = default;
		SDValue vecIn2 = default;
		let insertIndices = scope List<int32>();
		let mask = scope List<int32>()..Resize(numElems, -1);
		for (int i = 0; i != numElems; i++)
		{
			int32 opc = op[i].Opcode;
			if ((opc == ISD.POISON) || (opc == ISD.UNDEF))
				continue;
			if (opc != ISD.EXTRACT_VECTOR_ELT)
			{
				// Quit if more than 1 elements need inserting.
				if (insertIndices.Count > 1)
					return default;
				insertIndices.Add((.)i);
				continue;
			}
			var extractedFromVec = op[i][0];
			let extIdx = op[i][1];
			// Quit if non-constant index.
			if (!(extIdx.mNode is ConstantSDNode))
				return default;
			let idx = GetUnderlyingExtractedFromVec(ref extractedFromVec, extIdx);
			// Quit if extracted from vector of different type.
			if (extractedFromVec.Type != type)
				return default;
			if (vecIn1.mNode == null)
				vecIn1 = extractedFromVec;
			else if (vecIn1 != extractedFromVec)
			{
				if (vecIn2.mNode == null)
					vecIn2 = extractedFromVec;
				else if (vecIn2 != extractedFromVec)
					return default;
			}
			if (extractedFromVec == vecIn1)
				mask[i] = (.)idx;
			else if (extractedFromVec == vecIn2)
				mask[i] = (.)(idx + numElems);
		}
		if (vecIn1.mNode == null)
			return default;
		vecIn2 = (vecIn2.mNode != null) ? vecIn2 : dag.GetPoison(type);
		var nv = dag.GetVectorShuffle(type, loc, vecIn1, vecIn2, mask);
		for (let idx in insertIndices)
			nv = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, nv, op[idx], dag.GetVectorIdxConstant((uint64)idx, loc));
		return nv;
	}

	/// Lower BUILD_VECTOR operation for v8bf16, v16bf16 and v32bf16 types.
	static SDValue LowerBUILDVECTORvXbf16(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		let ivt = MVT.Vector(subtarget.HasFP16 ? MVT.f16 : MVT.i16, type.Count);
		let newOps = scope List<SDValue>();
		let e = op.NumOperands;
		for (int i = 0; i != e; i++)
			newOps.Add(dag.GetBitcast(subtarget.HasFP16 ? MVT.f16 : MVT.i16, op[i]));
		let res = dag.GetNode(ISD.BUILD_VECTOR, SDLoc(), ivt, newOps);
		return dag.GetBitcast(type, res);
	}

	/// Lower BUILD_VECTOR operation for v8i1 and v16i1 types.
	static SDValue LowerBUILDVECTORvXi1(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		if (SDPattern.IsBuildVectorAllZeros(op.mNode) || SDPattern.IsBuildVectorAllOnes(op.mNode))
			return op;
		uint64 immediate = 0;
		let nonConstIdx = scope List<int32>();
		var isSplat = true;
		var hasConstElts = false;
		int splatIdx = -1;
		let e = op.NumOperands;
		for (int idx = 0; idx < e; idx++)
		{
			var inValue = op[idx];
			if (inValue.IsUndef)
				continue;
			if (let inC = inValue.mNode as ConstantSDNode)
			{
				immediate |= (inC.ZExtValue & 0x1) << idx;
				hasConstElts = true;
			}
			else
				nonConstIdx.Add((.)idx);
			if (splatIdx < 0)
				splatIdx = idx;
			else if (inValue != op[splatIdx])
				isSplat = false;
		}
		// for splat use " (select i1 splat_elt, all-ones, all-zeroes)"
		if (isSplat)
		{
			// The build_vector allows the scalar element to be larger than the vector
			// element type. We need to mask it to use as a condition unless we know
			// the upper bits are zero.
			// FIXME: Use computeKnownBits instead of checking specific opcode?
			var cond = op[splatIdx];
			if (cond.Opcode != ISD.SETCC)
				cond = dag.GetNode(ISD.AND, loc, MVT.i8, cond, dag.GetConstant(1, loc, MVT.i8));
			// Perform the select in the scalar domain so we can use cmov.
			if ((type == MVT.v64i1) && !subtarget.Is64Bit)
			{
				var select = dag.GetSelect(loc, MVT.i32, cond, dag.GetAllOnesConstant(loc, MVT.i32), dag.GetConstant(0, loc, MVT.i32));
				select = dag.GetBitcast(MVT.v32i1, select);
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v64i1, select, select);
			}
			else
			{
				let immVT = MVT.Integer(Math.Max(type.Bits, 8));
				var select = dag.GetSelect(loc, immVT, cond, dag.GetAllOnesConstant(loc, immVT), dag.GetConstant(0, loc, immVT));
				let vecVT = (type.Bits >= 8) ? type : MVT.v8i1;
				select = dag.GetBitcast(vecVT, select);
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, select, dag.GetVectorIdxConstant(0, loc));
			}
		}
		// insert elements one by one
		SDValue dstVec = default;
		if (hasConstElts)
		{
			if ((type == MVT.v64i1) && !subtarget.Is64Bit)
			{
				var immL = dag.GetConstant((uint64)(uint32)immediate, loc, MVT.i32);
				var immH = dag.GetConstant(immediate >> 32, loc, MVT.i32);
				immL = dag.GetBitcast(MVT.v32i1, immL);
				immH = dag.GetBitcast(MVT.v32i1, immH);
				dstVec = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v64i1, immL, immH);
			}
			else
			{
				let immVT = MVT.Integer(Math.Max(type.Bits, 8));
				let imm = dag.GetConstant(immediate, loc, immVT);
				let vecVT = (type.Bits >= 8) ? type : MVT.v8i1;
				dstVec = dag.GetBitcast(vecVT, imm);
				dstVec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, dstVec, dag.GetVectorIdxConstant(0, loc));
			}
		}
		else
			dstVec = dag.GetUndef(type);
		for (let insertIdx in nonConstIdx)
			dstVec = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, dstVec, op[insertIdx], dag.GetVectorIdxConstant((uint64)insertIdx, loc));
		return dstVec;
	}

	static bool IsHorizOp(int32 opcode)
	{
		switch (opcode)
		{
		case X86ISD.PACKSS, X86ISD.PACKUS, X86ISD.FHADD, X86ISD.FHSUB, X86ISD.HADD, X86ISD.HSUB, X86ISD.HADDS, X86ISD.HSUBS:
			return true;
		}
		return false;
	}

	/// This is a helper function of LowerToHorizontalOp().
	/// This function checks that the build_vector \p N in input implements a
	/// 128-bit partial horizontal operation on a 256-bit vector, but that operation
	/// may not match the layout of an x86 256-bit horizontal instruction.
	/// In other words, if this returns true, then some extraction/insertion will
	/// be required to produce a valid horizontal instruction.
	/// Parameter \p Opcode defines the kind of horizontal operation to match.
	/// For example, if \p Opcode is equal to ISD::ADD, then this function
	/// checks if \p N implements a horizontal arithmetic add; if instead \p Opcode
	/// is equal to ISD::SUB, then this function checks if this is a horizontal
	/// arithmetic sub.
	/// This function only analyzes elements of \p N whose indices are
	/// in range [BaseIdx, LastIdx).
	/// TODO: This function was originally used to match both real and fake partial
	/// horizontal operations, but the index-matching logic is incorrect for that.
	/// See the corrected implementation in isHopBuildVector(). Can we reduce this
	/// code because it is only used for partial h-op matching now?
	static bool IsHorizontalBinOpPart(BuildVectorSDNode n, int32 opcode, SDLoc loc, SelectionDAG dag, int baseIdx, int lastIdx, ref SDValue v0, ref SDValue v1)
	{
		let type = n.GetType(0);
		let isCommutable = (opcode == ISD.ADD) || (opcode == ISD.FADD);
		var canFold = true;
		var expectedVExtractIdx = baseIdx;
		int numElts = lastIdx - baseIdx;
		v0 = dag.GetUndef(type);
		v1 = dag.GetUndef(type);
		// Check if N implements a horizontal binop.
		let e = numElts;
		for (int i = 0; (i != e) && canFold; i++)
		{
			let op = n[i + baseIdx];
			// Skip UNDEFs.
			if (op.mNode.IsUndef)
			{
				// Update the expected vector extract index.
				if ((i * 2) == numElts)
					expectedVExtractIdx = baseIdx;
				expectedVExtractIdx += 2;
				continue;
			}
			canFold = (op.mNode.mOpcode == opcode) && op.mNode.HasOneUse;
			if (!canFold)
				break;
			let op0 = op[0];
			let op1 = op[1];
			// Try to match the following pattern:
			// (BINOP (extract_vector_elt A, I), (extract_vector_elt A, I+1))
			canFold = (op0.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op1.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op0[0] == op1[0]) && (op0[1].mNode is ConstantSDNode) &&
				(op1[1].mNode is ConstantSDNode);
			if (!canFold)
				break;
			int i0 = (int)op0.GetConstantOperand(1);
			int i1 = (int)op1.GetConstantOperand(1);
			if ((i * 2) < numElts)
			{
				if (v0.IsUndef)
				{
					v0 = op0[0];
					if (v0.Type != type)
						return false;
				}
			}
			else
			{
				if (v1.IsUndef)
				{
					v1 = op0[0];
					if (v1.Type != type)
						return false;
				}
				if ((i * 2) == numElts)
					expectedVExtractIdx = baseIdx;
			}
			let expected = ((i * 2) < numElts) ? v0 : v1;
			if (i0 == expectedVExtractIdx)
				canFold = (i1 == (i0 + 1)) && (op0[0] == expected);
			else if (isCommutable && (i1 == expectedVExtractIdx))
			{
				// Try to match the following dag sequence:
				// (BINOP (extract_vector_elt A, I+1), (extract_vector_elt A, I))
				canFold = (i0 == (i1 + 1)) && (op1[0] == expected);
			}
			else
				canFold = false;
			expectedVExtractIdx += 2;
		}
		return canFold;
	}

	/// Emit a sequence of two 128-bit horizontal add/sub followed by
	/// a concat_vector.
	/// This is a helper function of LowerToHorizontalOp().
	/// This function expects two 256-bit vectors called V0 and V1.
	/// At first, each vector is split into two separate 128-bit vectors.
	/// Then, the resulting 128-bit vectors are used to implement two
	/// horizontal binary operations.
	/// The kind of horizontal binary operation is defined by \p X86Opcode.
	/// \p Mode specifies how the 128-bit parts of V0 and V1 are passed in input to
	/// the two new horizontal binop.
	/// When Mode is set, the first horizontal binop dag node would take as input
	/// the lower 128-bit of V0 and the upper 128-bit of V0. The second
	/// horizontal binop dag node would take as input the lower 128-bit of V1
	/// and the upper 128-bit of V1.
	///   Example:
	///     HADD V0_LO, V0_HI
	///     HADD V1_LO, V1_HI
	/// Otherwise, the first horizontal binop dag node takes as input the lower
	/// 128-bit of V0 and the lower 128-bit of V1, and the second horizontal binop
	/// dag node takes the upper 128-bit of V0 and the upper 128-bit of V1.
	///   Example:
	///     HADD V0_LO, V1_LO
	///     HADD V0_HI, V1_HI
	/// If \p isUndefLO is set, then the algorithm propagates UNDEF to the lower
	/// 128-bits of the result. If \p isUndefHI is set, then UNDEF is propagated to
	/// the upper 128-bits of the result.
	static SDValue ExpandHorizontalBinOp(SDValue v0, SDValue v1, SDLoc loc, SelectionDAG dag, int32 x86Opcode, bool mode, bool isUndefLO, bool isUndefHI)
	{
		let type = v0.SimpleType;
		let numElts = type.Count;
		let v0Lo = Extract128BitVector(v0, 0, dag, loc);
		let v0Hi = Extract128BitVector(v0, numElts / 2, dag, loc);
		let v1Lo = Extract128BitVector(v1, 0, dag, loc);
		let v1Hi = Extract128BitVector(v1, numElts / 2, dag, loc);
		let newVT = v0Lo.SimpleType;
		var lo = dag.GetUndef(newVT);
		var hi = dag.GetUndef(newVT);
		if (mode)
		{
			// Don't emit a horizontal binop if the result is expected to be UNDEF.
			if (!isUndefLO && !v0.mNode.IsUndef)
				lo = dag.GetNode(x86Opcode, loc, newVT, v0Lo, v0Hi);
			if (!isUndefHI && !v1.mNode.IsUndef)
				hi = dag.GetNode(x86Opcode, loc, newVT, v1Lo, v1Hi);
		}
		else
		{
			// Don't emit a horizontal binop if the result is expected to be UNDEF.
			if (!isUndefLO && (!v0Lo.mNode.IsUndef || !v1Lo.mNode.IsUndef))
				lo = dag.GetNode(x86Opcode, loc, newVT, v0Lo, v1Lo);
			if (!isUndefHI && (!v0Hi.mNode.IsUndef || !v1Hi.mNode.IsUndef))
				hi = dag.GetNode(x86Opcode, loc, newVT, v0Hi, v1Hi);
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
	}

	/// Returns true iff \p BV builds a vector with the result equivalent to
	/// the result of ADDSUB/SUBADD operation.
	/// If true is returned then the operands of ADDSUB = Opnd0 +- Opnd1
	/// (SUBADD = Opnd0 -+ Opnd1) operation are written to the parameters
	/// \p Opnd0 and \p Opnd1.
	static bool IsAddSubOrSubAdd(BuildVectorSDNode bv, X86Subtarget subtarget, SelectionDAG dag, ref SDValue opnd0, ref SDValue opnd1, ref int numExtracts,
		ref bool isSubAdd, ref bool hasAllowContract)
	{
		let type = bv.GetSimpleType(0);
		if (!subtarget.HasSSE3 || !type.IsFloatingPoint)
			return false;
		let numElts = type.Count;
		var inVec0 = dag.GetUndef(type);
		var inVec1 = dag.GetUndef(type);
		numExtracts = 0;
		hasAllowContract = numElts != 0;
		// Odd-numbered elements in the input build vector are obtained from
		// adding/subtracting two integer/float elements.
		// Even-numbered elements in the input build vector are obtained from
		// subtracting/adding two integer/float elements.
		int32[?] opc = .(0, 0);
		let e = numElts;
		for (int i = 0; i != e; i++)
		{
			let op = bv[i];
			// Skip 'undef' values.
			int32 opcode = op.Opcode;
			if (opcode == ISD.UNDEF)
				continue;
			// Early exit if we found an unexpected opcode.
			if ((opcode != ISD.FADD) && (opcode != ISD.FSUB))
				return false;
			var op0 = op[0];
			var op1 = op[1];
			// Try to match the following pattern:
			// (BINOP (extract_vector_elt A, i), (extract_vector_elt B, i))
			// Early exit if we cannot match that sequence.
			if (!SDMatch(op0, m_ExtractElt(m_SpecificVT(type), m_SpecificInt((uint64)i))) ||
				!SDMatch(op1, m_ExtractElt(m_SpecificVT(type), m_SpecificInt((uint64)i))))
				return false;
			// We found a valid add/sub node, make sure its the same opcode as previous
			// elements for this parity.
			if ((opc[i % 2] != 0) && (opc[i % 2] != opcode))
				return false;
			opc[i % 2] = opcode;
			// Update InVec0 and InVec1.
			if (inVec0.IsUndef)
				inVec0 = op0[0];
			if (inVec1.IsUndef)
				inVec1 = op1[0];
			// Make sure that operands in input to each add/sub node always
			// come from a same pair of vectors.
			if (inVec0 != op0[0])
			{
				if (opcode == ISD.FSUB)
					return false;
				// FADD is commutable. Try to commute the operands
				// and then test again.
				Swap!(op0, op1);
				if (inVec0 != op0[0])
					return false;
			}
			if (inVec1 != op1[0])
				return false;
			// Increment the number of extractions done.
			numExtracts++;
			hasAllowContract &= op.mNode.mFlags.Has(.AllowContract);
		}
		// Ensure we have found an opcode for both parities and that they are
		// different. Don't try to fold this build_vector into an ADDSUB/SUBADD if the
		// inputs are undef.
		if ((opc[0] == 0) || (opc[1] == 0) || (opc[0] == opc[1]) || inVec0.IsUndef || inVec1.IsUndef)
			return false;
		isSubAdd = opc[0] == ISD.FADD;
		opnd0 = inVec0;
		opnd1 = inVec1;
		return true;
	}

	/// Returns true if is possible to fold MUL and an idiom that has already been
	/// recognized as ADDSUB/SUBADD(\p Opnd0, \p Opnd1) into
	/// FMADDSUB/FMSUBADD(x, y, \p Opnd1). If (and only if) true is returned, the
	/// operands of FMADDSUB/FMSUBADD are written to parameters \p Opnd0, \p Opnd1, \p Opnd2.
	/// Prior to calling this function it should be known that there is some
	/// SDNode that potentially can be replaced with an X86ISD::ADDSUB operation
	/// using \p Opnd0 and \p Opnd1 as operands. Also, this method is called
	/// before replacement of such SDNode with ADDSUB operation. Thus the number
	/// of \p Opnd0 uses is expected to be equal to 2.
	/// For example, this function may be called for the following IR:
	///    %AB = fmul fast <2 x double> %A, %B
	///    %Sub = fsub fast <2 x double> %AB, %C
	///    %Add = fadd fast <2 x double> %AB, %C
	///    %Addsub = shufflevector <2 x double> %Sub, <2 x double> %Add,
	///                            <2 x i32> <i32 0, i32 3>
	/// There is a def for %Addsub here, which potentially can be replaced by
	/// X86ISD::ADDSUB operation:
	///    %Addsub = X86ISD::ADDSUB %AB, %C
	/// and such ADDSUB can further be replaced with FMADDSUB:
	///    %Addsub = FMADDSUB %A, %B, %C.
	/// The main reason why this method is called before the replacement of the
	/// recognized ADDSUB idiom with ADDSUB operation is that such replacement
	/// is illegal sometimes. E.g. 512-bit ADDSUB is not available, while 512-bit
	/// FMADDSUB is.
	static bool IsFMAddSubOrFMSubAdd(X86Subtarget subtarget, SelectionDAG dag, ref SDValue opnd0, ref SDValue opnd1, ref SDValue opnd2, int expectedUses,
		bool allowSubAddOrAddSubContract)
	{
		if ((opnd0.Opcode != ISD.FMUL) || !opnd0.mNode.HasNUsesOfValue(expectedUses, 0) || !subtarget.HasAnyFMA)
			return false;
		// FIXME: These checks must match the similar ones in
		// DAGCombiner::visitFADDForFMACombine. It would be good to have one
		// function that would answer if it is Ok to fuse MUL + ADD to FMADD
		// or MUL + ADDSUB to FMADDSUB.
		let allowFusion = allowSubAddOrAddSubContract && opnd0.mNode.mFlags.Has(.AllowContract);
		if (!allowFusion)
			return false;
		opnd2 = opnd1;
		opnd1 = opnd0[1];
		opnd0 = opnd0[0];
		return true;
	}

	/// Try to fold a build_vector that performs an 'addsub' or 'fmaddsub' or
	/// 'fsubadd' operation accordingly to X86ISD::ADDSUB or X86ISD::FMADDSUB or
	/// X86ISD::FMSUBADD node.
	static SDValue LowerToAddSubOrFMAddSub(BuildVectorSDNode bv, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDValue opnd0 = default;
		SDValue opnd1 = default;
		int numExtracts = 0;
		bool isSubAdd = false;
		bool hasAllowContract = false;
		if (!IsAddSubOrSubAdd(bv, subtarget, dag, ref opnd0, ref opnd1, ref numExtracts, ref isSubAdd, ref hasAllowContract))
			return default;
		let type = bv.GetSimpleType(0);
		// Try to generate X86ISD::FMADDSUB node here.
		SDValue opnd2 = default;
		if (IsFMAddSubOrFMSubAdd(subtarget, dag, ref opnd0, ref opnd1, ref opnd2, numExtracts, hasAllowContract))
		{
			int32 opc = isSubAdd ? X86ISD.FMSUBADD : X86ISD.FMADDSUB;
			return dag.GetNode(opc, loc, type, opnd0, opnd1, opnd2);
		}
		// We only support ADDSUB.
		if (isSubAdd)
			return default;
		// There are no known X86 targets with 512-bit ADDSUB instructions!
		// Convert to blend(fsub,fadd).
		if (type.Is512BitVector)
		{
			let mask = scope List<int32>();
			let e = type.Count;
			for (int i = 0; i != e; i += 2)
			{
				mask.Add((.)i);
				mask.Add((.)((i + e) + 1));
			}
			let sub = dag.GetNode(ISD.FSUB, loc, type, opnd0, opnd1);
			let add = dag.GetNode(ISD.FADD, loc, type, opnd0, opnd1);
			return dag.GetVectorShuffle(type, loc, sub, add, mask);
		}
		return dag.GetNode(X86ISD.ADDSUB, loc, type, opnd0, opnd1);
	}

	static bool IsHopBuildVector(BuildVectorSDNode bv, SelectionDAG dag, ref int32 hOpcode, ref SDValue v0, ref SDValue v1)
	{
		// Initialize outputs to known values.
		let type = bv.GetSimpleType(0);
		hOpcode = ISD.DELETED_NODE;
		v0 = dag.GetUndef(type);
		v1 = dag.GetUndef(type);
		// x86 256-bit horizontal ops are defined in a non-obvious way. Each 128-bit
		// half of the result is calculated independently from the 128-bit halves of
		// the inputs, so that makes the index-checking logic below more complicated.
		let numElts = type.Count;
		int32 genericOpcode = ISD.DELETED_NODE;
		int num128BitChunks = type.Is256BitVector ? 2 : 1;
		int numEltsIn128Bits = numElts / num128BitChunks;
		int numEltsIn64Bits = numEltsIn128Bits / 2;
		for (int i = 0; i != num128BitChunks; i++)
		{
			for (int j = 0; j != numEltsIn128Bits; j++)
			{
				// Ignore undef elements.
				let op = bv[(i * numEltsIn128Bits) + j];
				if (op.IsUndef)
					continue;
				// If there's an opcode mismatch, we're done.
				if ((hOpcode != ISD.DELETED_NODE) && (op.Opcode != genericOpcode))
					return false;
				// Initialize horizontal opcode.
				if (hOpcode == ISD.DELETED_NODE)
				{
					genericOpcode = op.Opcode;
					switch (genericOpcode)
					{
					// clang-format off
					case ISD.ADD:
						hOpcode = X86ISD.HADD;
					case ISD.SUB:
						hOpcode = X86ISD.HSUB;
					case ISD.FADD:
						hOpcode = X86ISD.FHADD;
					case ISD.FSUB:
						hOpcode = X86ISD.FHSUB;
					default:
						return false;
					// clang-format on
					}
				}
				let op0 = op[0];
				let op1 = op[1];
				if ((op0.Opcode != ISD.EXTRACT_VECTOR_ELT) || (op1.Opcode != ISD.EXTRACT_VECTOR_ELT) || (op0[0] != op1[0]) || !(op0[1].mNode is ConstantSDNode) ||
					!(op1[1].mNode is ConstantSDNode) || !op.HasOneUse)
					return false;
				// The source vector is chosen based on which 64-bit half of the
				// destination vector is being calculated.
				if (j < numEltsIn64Bits)
				{
					if (v0.IsUndef)
						v0 = op0[0];
				}
				else
				{
					if (v1.IsUndef)
						v1 = op0[0];
				}
				let sourceVec = (j < numEltsIn64Bits) ? v0 : v1;
				if (sourceVec != op0[0])
					return false;
				// op (extract_vector_elt A, I), (extract_vector_elt A, I+1)
				int extIndex0 = (int)op0.GetConstantOperand(1);
				int extIndex1 = (int)op1.GetConstantOperand(1);
				int expectedIndex = (i * numEltsIn128Bits) + ((j % numEltsIn64Bits) * 2);
				if ((expectedIndex == extIndex0) && (extIndex1 == (extIndex0 + 1)))
					continue;
				// If this is not a commutative op, this does not match.
				if ((genericOpcode != ISD.ADD) && (genericOpcode != ISD.FADD))
					return false;
				// Addition is commutative, so try swapping the extract indexes.
				// op (extract_vector_elt A, I+1), (extract_vector_elt A, I)
				if ((expectedIndex == extIndex1) && (extIndex0 == (extIndex1 + 1)))
					continue;
				// Extract indexes do not match horizontal requirement.
				return false;
			}
		}
		// We matched. Opcode and operands are returned by reference as arguments.
		return true;
	}

	static SDValue GetHopForBuildVector(BuildVectorSDNode bv, SDLoc loc, SelectionDAG dag, int32 hOpcode, SDValue v0, SDValue v1)
	{
		var v0;
		var v1;
		// If either input vector is not the same size as the build vector,
		// extract/insert the low bits to the correct size.
		// This is free (examples: zmm --> xmm, xmm --> ymm).
		let type = bv.GetSimpleType(0);
		int width = type.Bits;
		if (v0.Bits > width)
			v0 = ExtractSubVector(v0, 0, dag, loc, width);
		else if (v0.Bits < width)
			v0 = InsertSubVector(dag.GetUndef(type), v0, 0, dag, loc, width);
		if (v1.Bits > width)
			v1 = ExtractSubVector(v1, 0, dag, loc, width);
		else if (v1.Bits < width)
			v1 = InsertSubVector(dag.GetUndef(type), v1, 0, dag, loc, width);
		let numElts = type.Count;
		var demandedElts = APInt.AllOnes(numElts);
		for (int i = 0; i != numElts; i++)
		{
			if (bv[i].IsUndef)
				demandedElts.ClearBit(i);
		}
		// If we don't need the upper xmm, then perform as a xmm hop.
		int halfNumElts = numElts / 2;
		if (type.Is256BitVector && (demandedElts.LShr(halfNumElts) == 0))
		{
			let halfVT = type.HalfCount;
			v0 = ExtractSubVector(v0, 0, dag, loc, 128);
			v1 = ExtractSubVector(v1, 0, dag, loc, 128);
			let half = dag.GetNode(hOpcode, loc, halfVT, v0, v1);
			return InsertSubVector(dag.GetUndef(type), half, 0, dag, loc, 256);
		}
		return dag.GetNode(hOpcode, loc, type, v0, v1);
	}

	/// Lower BUILD_VECTOR to a horizontal add/sub operation if possible.
	static SDValue LowerToHorizontalOp(BuildVectorSDNode bv, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		// We need at least 2 non-undef elements to make this worthwhile by default.
		int numNonUndefs = CountDefinedOperands(bv);
		if (numNonUndefs < 2)
			return default;
		// There are 4 sets of horizontal math operations distinguished by type:
		// int/FP at 128-bit/256-bit. Each type was introduced with a different
		// subtarget feature. Try to match those "native" patterns first.
		let type = bv.GetSimpleType(0);
		if ((((type == MVT.v4f32) || (type == MVT.v2f64)) && subtarget.HasSSE3) || (((type == MVT.v8i16) || (type == MVT.v4i32)) &&
			subtarget.HasSSSE3) || (((type == MVT.v8f32) || (type == MVT.v4f64)) && subtarget.HasAVX) || (((type == MVT.v16i16) || (type == MVT.v8i32)) &&
			subtarget.HasAVX2))
		{
			int32 hOpcode = 0;
			SDValue v0 = default;
			SDValue v1 = default;
			if (IsHopBuildVector(bv, dag, ref hOpcode, ref v0, ref v1))
				return GetHopForBuildVector(bv, loc, dag, hOpcode, v0, v1);
		}
		// Try harder to match 256-bit ops by using extract/concat.
		if (!subtarget.HasAVX || !type.Is256BitVector)
			return default;
		// Count the number of UNDEF operands in the build_vector in input.
		let numElts = type.Count;
		int half = numElts / 2;
		int numUndefsLO = 0;
		int numUndefsHI = 0;
		let e = half;
		for (int i = 0; i != e; i++)
		{
			if (bv[i].mNode.IsUndef)
				numUndefsLO++;
		}
		let e = numElts;
		for (var i = half; i != e; i++)
		{
			if (bv[i].mNode.IsUndef)
				numUndefsHI++;
		}
		SDValue inVec0 = default;
		SDValue inVec1 = default;
		if ((type == MVT.v8i32) || (type == MVT.v16i16))
		{
			SDValue inVec2 = default;
			SDValue inVec3 = default;
			int32 x86Opcode = 0;
			var canFold = true;
			if (IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, 0, half, ref inVec0, ref inVec1) &&
				IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, half, numElts, ref inVec2, ref inVec3) && (inVec0.IsUndef || inVec2.IsUndef || (inVec0 == inVec2)) &&
				(inVec1.IsUndef || inVec3.IsUndef || (inVec1 == inVec3)))
				x86Opcode = X86ISD.HADD;
			else if (IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, 0, half, ref inVec0, ref inVec1) &&
				IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, half, numElts, ref inVec2, ref inVec3) && (inVec0.IsUndef || inVec2.IsUndef || (inVec0 == inVec2)) &&
				(inVec1.IsUndef || inVec3.IsUndef || (inVec1 == inVec3)))
				x86Opcode = X86ISD.HSUB;
			else
				canFold = false;
			if (canFold)
			{
				// Do not try to expand this build_vector into a pair of horizontal
				// add/sub if we can emit a pair of scalar add/sub.
				if (((numUndefsLO + 1) == half) || ((numUndefsHI + 1) == half))
					return default;
				// Convert this build_vector into a pair of horizontal binops followed by
				// a concat vector. We must adjust the outputs from the partial horizontal
				// matching calls above to account for undefined vector halves.
				let v0 = inVec0.IsUndef ? inVec2 : inVec0;
				let v1 = inVec1.IsUndef ? inVec3 : inVec1;
				let isUndefLO = numUndefsLO == half;
				let isUndefHI = numUndefsHI == half;
				return ExpandHorizontalBinOp(v0, v1, loc, dag, x86Opcode, false, isUndefLO, isUndefHI);
			}
		}
		if ((type == MVT.v8f32) || (type == MVT.v4f64) || (type == MVT.v8i32) || (type == MVT.v16i16))
		{
			int32 x86Opcode = 0;
			if (IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.HADD;
			else if (IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.HSUB;
			else if (IsHorizontalBinOpPart(bv, ISD.FADD, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.FHADD;
			else if (IsHorizontalBinOpPart(bv, ISD.FSUB, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.FHSUB;
			else
				return default;
			// Don't try to expand this build_vector into a pair of horizontal add/sub
			// if we can simply emit a pair of scalar add/sub.
			if (((numUndefsLO + 1) == half) || ((numUndefsHI + 1) == half))
				return default;
			// Convert this build_vector into two horizontal add/sub followed by
			// a concat vector.
			let isUndefLO = numUndefsLO == half;
			let isUndefHI = numUndefsHI == half;
			return ExpandHorizontalBinOp(inVec0, inVec1, loc, dag, x86Opcode, true, isUndefLO, isUndefHI);
		}
		return default;
	}

	/// If a BUILD_VECTOR's source elements all apply the same bit operation and
	/// one of their operands is constant, lower to a pair of BUILD_VECTOR and
	/// just apply the bit to the vectors.
	/// NOTE: Its not in our interest to start make a general purpose vectorizer
	/// from this, but enough scalar bit operations are created from the later
	/// legalization + scalarization stages to need basic support.
	static SDValue LowerBuildVectorToBitOp(BuildVectorSDNode op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.GetSimpleType(0);
		let numElems = type.Count;
		int elemSize = type.ScalarBits;
		let tli = dag.mTLI;
		// Check that all elements have the same opcode.
		// TODO: Should we allow UNDEFS and if so how many?
		int32 opcode = op[0].Opcode;
		for (int i = 1; i < numElems; i++)
		{
			if (opcode != op[i].Opcode)
				return default;
		}
		// TODO: We may be able to add support for other Ops (e.g. ADD/SUB).
		var isShift = false;
		switch (opcode)
		{
		case ISD.SHL, ISD.SRL, ISD.SRA:
			isShift = true;
		case ISD.AND, ISD.XOR, ISD.OR:
			if (op.GetSplatValue().IsValid)
				return default;
			if (!tli.IsOperationLegalOrPromote(opcode, type))
				return default;
		default:
			return default;
		}
		// Collect elements.
		var rhsAllConst = true;
		let lhsElts = scope List<SDValue>();
		let rhsElts = scope List<SDValue>();
		for (let elt in op.Operands)
		{
			let lhs = elt[0];
			let rhs = elt[1];
			rhsAllConst &= rhs.mNode is ConstantSDNode;
			lhsElts.Add(lhs);
			rhsElts.Add(rhs);
		}
		// Canonicalize shift amounts.
		if (isShift)
		{
			// We expect the canonicalized RHS operand to be the constant.
			// TODO: Permit non-constant XOP/AVX2 cases?
			if (!rhsAllConst)
				return default;
			// Extend shift amounts.
			for (var op1 in ref rhsElts)
			{
				if (op1.Bits != elemSize)
					op1 = dag.GetZExtOrTrunc(op1, loc, type.Scalar);
			}
			// Limit to shifts by uniform immediates.
			// TODO: Only accept vXi8/vXi64 special cases?
			// TODO: Permit non-uniform XOP/AVX2/MULLO cases?
			if (AnyOf(rhsElts, scope (v) => rhsElts[0] != v))
				return default;
		}
		// To avoid an increase in GPR->FPU instructions, LHS/RHS must be foldable as
		// a load or RHS must be constant.
		var lhs = EltsFromConsecutiveLoads(type, lhsElts, loc, dag, subtarget, true);
		var rhs = EltsFromConsecutiveLoads(type, rhsElts, loc, dag, subtarget, true);
		if (!lhs.IsValid && !rhs.IsValid && !rhsAllConst)
			return default;
		if (!lhs.IsValid)
			lhs = dag.GetBuildVector(type, loc, lhsElts);
		if (!rhs.IsValid)
			rhs = dag.GetBuildVector(type, loc, rhsElts);
		let res = dag.GetNode(opcode, loc, type, lhs, rhs);
		if (!isShift)
			return res;
		// Immediately lower the shift to ensure the constant build vector doesn't
		// get converted to a constant pool before the shift is lowered.
		return LowerShift(res, subtarget, dag);
	}

	/// Attempt to lower a BUILD_VECTOR of scalar values to a shuffle of splats
	/// representing a blend.
	static SDValue LowerBuildVectorAsBlend(BuildVectorSDNode bvOp, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = bvOp.GetSimpleType(0);
		if (type != MVT.v4f64)
			return default;
		// Collect unique operands.
		let uniqueOps = scope List<SDValue>();
		for (let op in bvOp.Operands)
		{
			if (IsIntOrFPConstant(op) || op.IsUndef)
				return default;
			if (!uniqueOps.Contains(op))
				uniqueOps.Add(op);
		}
		// Candidate BUILD_VECTOR must have 2 unique operands.
		if (uniqueOps.Count != 2)
			return default;
		let op0 = bvOp[0];
		uniqueOps.Remove(op0);
		let op1 = uniqueOps[0];
		if (subtarget.HasAVX2 || IsShuffleFoldableLoad(op0) || IsShuffleFoldableLoad(op1))
		{
			// Create shuffle mask.
			let numElems = type.Count;
			let mask = scope List<int32>()..Resize(numElems);
			for (int i = 0; i < numElems; i++)
			{
				let op = bvOp[i];
				mask[i] = (.)((op == op0) ? i : (i + numElems));
			}
			// Create shuffle of splats.
			let newOp0 = dag.GetSplatBuildVector(type, loc, op0);
			let newOp1 = dag.GetSplatBuildVector(type, loc, op1);
			return dag.GetVectorShuffle(type, loc, newOp0, newOp1, mask);
		}
		return default;
	}

	/// Widen a BUILD_VECTOR if the scalar operands are freely mergeable.
	static SDValue WidenBuildVector(BuildVectorSDNode bvOp, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = bvOp.GetSimpleType(0);
		let svt = type.Scalar;
		let numElts = type.Count;
		int eltBits = svt.Bits;
		if ((svt != MVT.i8) && (svt != MVT.i16) && (svt != MVT.i32))
			return default;
		int wideBits = 2 * eltBits;
		let wideSVT = MVT.Integer(wideBits);
		let wideVT = MVT.Vector(wideSVT, numElts / 2);
		if (!dag.mTLI.IsTypeLegal(wideSVT))
			return default;
		let wideOps = scope List<SDValue>();
		for (int i = 0; i != numElts; i += 2)
		{
			let op0 = bvOp[i + 0];
			let op1 = bvOp[i + 1];
			if (op0.IsUndef && op1.IsUndef)
			{
				wideOps.Add(dag.GetUndef(wideSVT));
				continue;
			}
			// TODO: Constant repacking?
			// Merge scalars that have been split from the same source.
			SDValue x = default;
			SDValue y = default;
			if (SDMatch(op0, m_Trunc(m_Value(ref x))) && SDMatch(op1, m_Trunc(m_Srl(m_Value(ref y), m_SpecificInt((uint64)eltBits)))) &&
				(SDPattern.PeekThroughTruncates(x) == SDPattern.PeekThroughTruncates(y)) && x.Type.BitsGE(wideSVT))
			{
				if (x.Type.BitsGT(wideSVT))
					x = dag.GetNode(ISD.TRUNCATE, loc, wideSVT, x);
				wideOps.Add(x);
				continue;
			}
			return default;
		}
		return dag.GetBitcast(type, dag.GetBuildVector(wideVT, loc, wideOps));
	}

	/// Create a vector constant without a load. SSE/AVX provide the bare minimum
	/// functionality to do this, so it's all zeros, all ones, or some derivation
	/// that is cheap to calculate.
	static SDValue MaterializeVectorConstant(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		// Vectors containing all zeros can be matched by pxor and xorps.
		if (SDPattern.IsBuildVectorAllZeros(op.mNode))
			return op;
		// Vectors containing all ones can be matched by pcmpeqd on 128-bit width
		// vectors or broken into v4i32 operations on 256-bit vectors. AVX2 can use
		// vpcmpeqd on 256-bit vectors.
		if (subtarget.HasSSE2 && SDPattern.IsBuildVectorAllOnes(op.mNode))
		{
			if ((type == MVT.v4i32) || (type == MVT.v8i32) || (type == MVT.v16i32))
				return op;
			return GetOnesVector(type, dag, loc);
		}
		return default;
	}

	/// Look for opportunities to create a VPERMV/VPERMILPV/PSHUFB variable permute
	/// from a vector of source values and a vector of extraction indices.
	/// The vectors might be manipulated to match the type of the permute op.
	static SDValue CreateVariablePermute(MVT type, SDValue srcVec, SDValue indicesVec, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		var type;
		var srcVec;
		var indicesVec;
		var shuffleVT = type;
		var indicesVT = type.ChangeTypeToInteger();
		let numElts = type.Count;
		int sizeInBits = type.Bits;
		// Adjust IndicesVec to match VT size.
		if (indicesVec.Type.Count > numElts)
		{
			// Narrow/widen the indices vector to the correct size.
			if (indicesVec.Bits > sizeInBits)
				indicesVec = ExtractSubVector(indicesVec, 0, dag, indicesVec, numElts * type.ScalarBits);
			else if (indicesVec.Bits < sizeInBits)
				indicesVec = WidenSubVector(indicesVec, false, subtarget, dag, indicesVec, sizeInBits);
			// Zero-extend the index elements within the vector.
			if (indicesVec.Type.Count > numElts)
				indicesVec = dag.GetNode(ISD.ZERO_EXTEND_VECTOR_INREG, indicesVec, indicesVT, indicesVec);
		}
		indicesVec = dag.GetZExtOrTrunc(indicesVec, indicesVec, indicesVT);
		// Handle SrcVec that don't match VT type.
		if (srcVec.Bits != sizeInBits)
		{
			if ((srcVec.Bits % sizeInBits) == 0)
			{
				// Handle larger SrcVec by treating it as a larger permute.
				int scale = srcVec.Bits / sizeInBits;
				type = MVT.Vector(type.Scalar, scale * numElts);
				indicesVT = type.ChangeTypeToInteger();
				indicesVec = WidenSubVector(indicesVT, indicesVec, false, subtarget, dag, indicesVec);
				let newSrcVec = CreateVariablePermute(type, srcVec, indicesVec, loc, dag, subtarget);
				if (newSrcVec.IsValid)
					return ExtractSubVector(newSrcVec, 0, dag, loc, sizeInBits);
				return default;
			}
			else if (srcVec.Bits < sizeInBits)
			{
				// Widen smaller SrcVec to match VT.
				srcVec = WidenSubVector(type, srcVec, false, subtarget, dag, srcVec);
			}
			else
				return default;
		}
		SDValue ScaleIndices(SDValue idx, uint64 scale)
		{
			var idx;
			let srcVT = idx.Type;
			int numDstBits = (int)((uint64)srcVT.ScalarBits / scale);
			uint64 indexScale = 0;
			uint64 indexOffset = 0;
			// If we're scaling a smaller permute op, then we need to repeat the
			// indices, scaling and offsetting them as well.
			// e.g. v4i32 -> v16i8 (Scale = 4)
			// IndexScale = v4i32 Splat(4 << 24 | 4 << 16 | 4 << 8 | 4)
			// IndexOffset = v4i32 Splat(3 << 24 | 2 << 16 | 1 << 8 | 0)
			for (uint64 i = 0; i != scale; i++)
			{
				indexScale |= scale << (i * (uint64)numDstBits);
				indexOffset |= i << (i * (uint64)numDstBits);
			}
			idx = dag.GetNode(ISD.MUL, idx, srcVT, idx, dag.GetConstant(indexScale, idx, srcVT));
			idx = dag.GetNode(ISD.ADD, idx, srcVT, idx, dag.GetConstant(indexOffset, idx, srcVT));
			return idx;
		}
		int32 opcode = 0;
		switch (type)
		{
		case MVT.v16i8:
			if (subtarget.HasSSSE3)
				opcode = X86ISD.PSHUFB;
		case MVT.v8i16:
			if (subtarget.HasVLX && subtarget.HasBWI)
				opcode = X86ISD.VPERMV;
			else if (subtarget.HasSSSE3)
			{
				opcode = X86ISD.PSHUFB;
				shuffleVT = MVT.v16i8;
			}
		case MVT.v4f32, MVT.v4i32:
			if (subtarget.HasAVX)
			{
				opcode = X86ISD.VPERMILPV;
				shuffleVT = MVT.v4f32;
			}
			else if (subtarget.HasSSSE3)
			{
				opcode = X86ISD.PSHUFB;
				shuffleVT = MVT.v16i8;
			}
		case MVT.v2f64, MVT.v2i64:
			if (subtarget.HasAVX)
			{
				// VPERMILPD selects using bit#1 of the index vector, so scale IndicesVec.
				indicesVec = dag.GetNode(ISD.ADD, loc, indicesVT, indicesVec, indicesVec);
				opcode = X86ISD.VPERMILPV;
				shuffleVT = MVT.v2f64;
			}
			else if (subtarget.HasSSE41)
			{
				// SSE41 can compare v2i64 - select between indices 0 and 1.
				return dag.GetSelectCC(loc, indicesVec, GetZeroVector(indicesVT, subtarget, dag, loc), dag.GetVectorShuffle(type, loc, srcVec, srcVec, int32[?](0,
					0)), dag.GetVectorShuffle(type, loc, srcVec, srcVec, int32[?](1, 1)), CondCode.SETEQ);
			}
		case MVT.v32i8:
			if (subtarget.HasVLX && subtarget.HasVBMI)
				opcode = X86ISD.VPERMV;
			else if (subtarget.HasXOP)
			{
				let loSrc = Extract128BitVector(srcVec, 0, dag, loc);
				let hiSrc = Extract128BitVector(srcVec, 16, dag, loc);
				let loIdx = Extract128BitVector(indicesVec, 0, dag, loc);
				let hiIdx = Extract128BitVector(indicesVec, 16, dag, loc);
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, dag.GetNode(X86ISD.VPPERM, loc, MVT.v16i8, loSrc, hiSrc, loIdx), dag.GetNode(X86ISD.VPPERM, loc,
					MVT.v16i8, loSrc, hiSrc, hiIdx));
			}
			else if (subtarget.HasAVX)
			{
				let lo = Extract128BitVector(srcVec, 0, dag, loc);
				let hi = Extract128BitVector(srcVec, 16, dag, loc);
				let loLo = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, lo);
				let hiHi = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, hi, hi);
				SDValue PSHUFBBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
				{
					// Permute Lo and Hi and then select based on index range.
					// This works as SHUFB uses bits[3:0] to permute elements and we don't
					// care about the bit[7] as its just an index vector.
					let idx = ops[2];
					let type = idx.Type;
					return dag.GetSelectCC(loc, idx, dag.GetConstant(15, loc, type), dag.GetNode(X86ISD.PSHUFB, loc, type, ops[1], idx), dag.GetNode(X86ISD.PSHUFB, loc,
						type, ops[0], idx), CondCode.SETGT);
				}
				SDValue[?] ops = .(loLo, hiHi, indicesVec);
				return SplitOpsAndApply(dag, subtarget, loc, MVT.v32i8, ops, scope => PSHUFBBuilder);
			}
		case MVT.v16i16:
			if (subtarget.HasVLX && subtarget.HasBWI)
				opcode = X86ISD.VPERMV;
			else if (subtarget.HasAVX)
			{
				// Scale to v32i8 and perform as v32i8.
				indicesVec = ScaleIndices(indicesVec, 2);
				return dag.GetBitcast(type, CreateVariablePermute(MVT.v32i8, dag.GetBitcast(MVT.v32i8, srcVec), dag.GetBitcast(MVT.v32i8, indicesVec), loc, dag,
					subtarget));
			}
		case MVT.v8f32, MVT.v8i32:
			if (subtarget.HasAVX2)
				opcode = X86ISD.VPERMV;
			else if (subtarget.HasAVX)
			{
				srcVec = dag.GetBitcast(MVT.v8f32, srcVec);
				let loLo = dag.GetVectorShuffle(MVT.v8f32, loc, srcVec, srcVec, int32[?](0, 1, 2, 3, 0, 1, 2, 3));
				let hiHi = dag.GetVectorShuffle(MVT.v8f32, loc, srcVec, srcVec, int32[?](4, 5, 6, 7, 4, 5, 6, 7));
				if (subtarget.HasXOP)
					return dag.GetBitcast(type, dag.GetNode(X86ISD.VPERMIL2, loc, MVT.v8f32, loLo, hiHi, indicesVec, dag.GetTargetConstant(0, loc, MVT.i8)));
				// Permute Lo and Hi and then select based on index range.
				// This works as VPERMILPS only uses index bits[0:1] to permute elements.
				let res = dag.GetSelectCC(loc, indicesVec, dag.GetConstant(3, loc, MVT.v8i32), dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v8f32, hiHi, indicesVec),
					dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v8f32, loLo, indicesVec), CondCode.SETGT);
				return dag.GetBitcast(type, res);
			}
		case MVT.v4i64, MVT.v4f64:
			if (subtarget.HasAVX512)
			{
				if (!subtarget.HasVLX)
				{
					let widenSrcVT = MVT.Vector(type.Scalar, 8);
					srcVec = WidenSubVector(widenSrcVT, srcVec, false, subtarget, dag, srcVec);
					indicesVec = WidenSubVector(MVT.v8i64, indicesVec, false, subtarget, dag, indicesVec);
					let res = CreateVariablePermute(widenSrcVT, srcVec, indicesVec, loc, dag, subtarget);
					return Extract256BitVector(res, 0, dag, loc);
				}
				opcode = X86ISD.VPERMV;
			}
			else if (subtarget.HasAVX)
			{
				srcVec = dag.GetBitcast(MVT.v4f64, srcVec);
				let loLo = dag.GetVectorShuffle(MVT.v4f64, loc, srcVec, srcVec, int32[?](0, 1, 0, 1));
				let hiHi = dag.GetVectorShuffle(MVT.v4f64, loc, srcVec, srcVec, int32[?](2, 3, 2, 3));
				// VPERMIL2PD selects with bit#1 of the index vector, so scale IndicesVec.
				indicesVec = dag.GetNode(ISD.ADD, loc, indicesVT, indicesVec, indicesVec);
				if (subtarget.HasXOP)
					return dag.GetBitcast(type, dag.GetNode(X86ISD.VPERMIL2, loc, MVT.v4f64, loLo, hiHi, indicesVec, dag.GetTargetConstant(0, loc, MVT.i8)));
				// Permute Lo and Hi and then select based on index range.
				// This works as VPERMILPD only uses index bit[1] to permute elements.
				let res = dag.GetSelectCC(loc, indicesVec, dag.GetConstant(2, loc, MVT.v4i64), dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v4f64, hiHi, indicesVec),
					dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v4f64, loLo, indicesVec), CondCode.SETGT);
				return dag.GetBitcast(type, res);
			}
		case MVT.v64i8:
			if (subtarget.HasVBMI)
				opcode = X86ISD.VPERMV;
		case MVT.v32i16:
			if (subtarget.HasBWI)
				opcode = X86ISD.VPERMV;
		case MVT.v16f32, MVT.v16i32, MVT.v8f64, MVT.v8i64:
			if (subtarget.HasAVX512)
				opcode = X86ISD.VPERMV;
		default:
			break;
		}
		if (opcode == 0)
			return default;
		uint64 scale = (uint64)(type.ScalarBits / shuffleVT.ScalarBits);
		if (scale > 1)
			indicesVec = ScaleIndices(indicesVec, scale);
		let shuffleIdxVT = shuffleVT.ChangeTypeToInteger();
		indicesVec = dag.GetBitcast(shuffleIdxVT, indicesVec);
		srcVec = dag.GetBitcast(shuffleVT, srcVec);
		let res = (opcode == X86ISD.VPERMV) ? dag.GetNode(opcode, loc, shuffleVT, indicesVec, srcVec) : dag.GetNode(opcode, loc, shuffleVT, srcVec, indicesVec);
		return dag.GetBitcast(type, res);
	}

	/// Tries to lower a BUILD_VECTOR composed of extract-extract chains that can be
	/// reasoned to be a permutation of a vector by indices in a non-constant vector.
	/// (build_vector (extract_elt V, (extract_elt I, 0)),
	///               (extract_elt V, (extract_elt I, 1)),
	///                    ...
	/// ->
	/// (vpermv I, V)
	/// TODO: Handle undefs
	/// TODO: Utilize pshufb and zero mask blending to support more efficient
	/// construction of vectors with constant-0 elements.
	static SDValue LowerBUILDVECTORAsVariablePermute(SDValue v, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		SDValue srcVec = default;
		SDValue indicesVec = default;
		SDValue PeekThroughFreeze(SDValue n)
		{
			if ((n.mNode.mOpcode == ISD.FREEZE) && n.HasOneUse)
				return n.mNode[0];
			return n;
		}
		// Check for a match of the permute source vector and permute index elements.
		// This is done by checking that the i-th build_vector operand is of the form:
		// (extract_elt SrcVec, (extract_elt IndicesVec, i)).
		let e = v.NumOperands;
		for (int idx = 0; idx != e; idx++)
		{
			let op = PeekThroughFreeze(v[idx]);
			if (op.Opcode != ISD.EXTRACT_VECTOR_ELT)
				return default;
			// If this is the first extract encountered in V, set the source vector,
			// otherwise verify the extract is from the previously defined source
			// vector.
			if (!srcVec.IsValid)
				srcVec = op[0];
			else if (srcVec != op[0])
				return default;
			var extractedIndex = op.mNode[1];
			// Peek through extends.
			if ((extractedIndex.Opcode == ISD.ZERO_EXTEND) || (extractedIndex.Opcode == ISD.SIGN_EXTEND))
				extractedIndex = extractedIndex[0];
			if (extractedIndex.Opcode != ISD.EXTRACT_VECTOR_ELT)
				return default;
			// If this is the first extract from the index vector candidate, set the
			// indices vector, otherwise verify the extract is from the previously
			// defined indices vector.
			if (!indicesVec.IsValid)
				indicesVec = extractedIndex[0];
			else if (indicesVec != extractedIndex[0])
				return default;
			let permIdx = extractedIndex[1].mNode as ConstantSDNode;
			if ((permIdx == null) || (permIdx.APIntValue != ((uint64)idx)))
				return default;
		}
		let type = v.SimpleType;
		return CreateVariablePermute(type, srcVec, indicesVec, loc, dag, subtarget);
	}

	public SDValue LowerBUILDVECTOR(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.SimpleType;
		let eltVT = type.Scalar;
		let opEltVT = op[0].SimpleType;
		let numElems = op.NumOperands;
		// Generate vectors for predicate vectors.
		if ((type.Scalar == MVT.i1) && mSubtarget.HasAVX512)
			return LowerBUILDVECTORvXi1(op, loc, dag, mSubtarget);
		if ((type.Scalar == MVT.bf16) && (mSubtarget.HasAVXNECONVERT || mSubtarget.HasBF16))
			return LowerBUILDVECTORvXbf16(op, dag, mSubtarget);
		let vectorCst = MaterializeVectorConstant(op, loc, dag, mSubtarget);
		if (vectorCst.IsValid)
			return vectorCst;
		int evtBits = eltVT.Bits;
		var undefMask = APInt.Zero(numElems);
		var frozenUndefMask = APInt.Zero(numElems);
		var zeroMask = APInt.Zero(numElems);
		var nonZeroMask = APInt.Zero(numElems);
		var isAllConstants = true;
		var oneUseFrozenUndefs = true;
		let values = scope List<SDValue>();
		var numConstants = numElems;
		for (int i = 0; i < numElems; i++)
		{
			let elt = op[i];
			if (elt.IsUndef)
			{
				undefMask.SetBit(i);
				continue;
			}
			if (SDPattern.IsFreezeUndef(elt.mNode))
			{
				oneUseFrozenUndefs = oneUseFrozenUndefs && elt.mNode.HasOneUse;
				frozenUndefMask.SetBit(i);
				continue;
			}
			if (!values.Contains(elt))
				values.Add(elt);
			if (!IsIntOrFPConstant(elt))
			{
				isAllConstants = false;
				numConstants--;
			}
			if (IsZeroNode(elt))
				zeroMask.SetBit(i);
			else
				nonZeroMask.SetBit(i);
		}
		// All undef vector. Return an UNDEF.
		if (undefMask.IsAllOnes)
			return dag.GetUndef(type);
		// All undef/freeze(undef) vector. Return a FREEZE UNDEF.
		if (oneUseFrozenUndefs && (undefMask | frozenUndefMask).IsAllOnes)
			return dag.GetFreeze(dag.GetUndef(type));
		// All undef/freeze(undef)/zero vector. Return a zero vector.
		if (((undefMask | frozenUndefMask) | zeroMask).IsAllOnes)
			return GetZeroVector(type, mSubtarget, dag, loc);
		// If we have multiple FREEZE-UNDEF operands, we are likely going to end up
		// lowering into a suboptimal insertion sequence. Instead, thaw the UNDEF in
		// our source BUILD_VECTOR, create another FREEZE-UNDEF splat BUILD_VECTOR,
		// and blend the FREEZE-UNDEF operands back in.
		// FIXME: is this worthwhile even for a single FREEZE-UNDEF operand?
		let numFrozenUndefElts = frozenUndefMask.PopCount();
		if ((numFrozenUndefElts >= 2) && (numFrozenUndefElts < numElems))
		{
			let blendMask = scope List<int32>()..Resize(numElems, -1);
			let elts = scope List<SDValue>()..Resize(numElems, dag.GetUndef(opEltVT));
			for (int i = 0; i < numElems; i++)
			{
				if (undefMask[i])
				{
					blendMask[i] = -1;
					continue;
				}
				blendMask[i] = (.)i;
				if (!frozenUndefMask[i])
					elts[i] = op[i];
				else
					blendMask[i] += (.)numElems;
			}
			let eltsBV = dag.GetBuildVector(type, loc, elts);
			let frozenUndefElt = dag.GetFreeze(dag.GetUndef(opEltVT));
			let frozenUndefBV = dag.GetSplatBuildVector(type, loc, frozenUndefElt);
			return dag.GetVectorShuffle(type, loc, eltsBV, frozenUndefBV, blendMask);
		}
		let bv = (BuildVectorSDNode)op.mNode;
		// If the upper elts of a ymm/zmm are undef/freeze(undef)/zero then we might
		// be better off lowering to a smaller build vector and padding with
		// undef/zero.
		if ((type.Is256BitVector || type.Is512BitVector) && !IsFoldableUseOfShuffle(bv))
		{
			int upperElems = numElems / 2;
			let undefOrZeroMask = (frozenUndefMask | undefMask) | zeroMask;
			let numUpperUndefsOrZeros = undefOrZeroMask.CountLeadingOnes();
			if (numUpperUndefsOrZeros >= upperElems)
			{
				if (type.Is512BitVector && (numUpperUndefsOrZeros >= (numElems - (numElems / 4))))
					upperElems = numElems - (numElems / 4);
				// If freeze(undef) is in any upper elements, force to zero.
				let undefUpper = undefMask.CountLeadingOnes() >= upperElems;
				let lowerVT = MVT.Vector(eltVT, numElems - upperElems);
				let newBV = dag.GetBuildVector(lowerVT, loc, OperandSlice(dag, op.mNode, 0, op.NumOperands - upperElems));
				return WidenSubVector(type, newBV, !undefUpper, mSubtarget, dag, loc);
			}
		}
		let addSub = LowerToAddSubOrFMAddSub(bv, loc, mSubtarget, dag);
		if (addSub.IsValid)
			return addSub;
		let horizontalOp = LowerToHorizontalOp(bv, loc, mSubtarget, dag);
		if (horizontalOp.IsValid)
			return horizontalOp;
		let broadcast = LowerBuildVectorAsBroadcast(bv, loc, mSubtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		let bitOp = LowerBuildVectorToBitOp(bv, loc, mSubtarget, dag);
		if (bitOp.IsValid)
			return bitOp;
		let blend = LowerBuildVectorAsBlend(bv, loc, mSubtarget, dag);
		if (blend.IsValid)
			return blend;
		let wideBV = WidenBuildVector(bv, loc, mSubtarget, dag);
		if (wideBV.IsValid)
			return wideBV;
		let numZero = zeroMask.PopCount();
		let numNonZero = nonZeroMask.PopCount();
		// If we are inserting one variable into a vector of non-zero constants, try
		// to avoid loading each constant element as a scalar. Load the constants as a
		// vector and then insert the variable scalar element. If insertion is not
		// supported, fall back to a shuffle to get the scalar blended with the
		// constants. Insertion into a zero vector is handled as a special-case
		// somewhere below here.
		if ((numConstants == (numElems - 1)) && (numNonZero != 1) && frozenUndefMask.IsZero &&
			(IsOperationLegalOrCustom(ISD.INSERT_VECTOR_ELT, type) || IsOperationLegalOrCustom(ISD.VECTOR_SHUFFLE, type)))
		{
			// Create an all-constant vector. The variable element in the old
			// build vector is replaced by undef in the constant vector. Save the
			// variable scalar element and its index for use in the insertelement.
			let context = dag.mContext;
			let eltType = op.Type.Scalar.GetType(context);
			let constVecOps = scope List<Constant>()..Resize(numElems, null);
			SDValue varElt = default;
			SDValue insIndex = default;
			for (int i = 0; i != numElems; i++)
			{
				var elt = op[i];
				if (let c = elt.mNode as ConstantSDNode)
					constVecOps[i] = context.GetInt(context.GetInt(c.APIntValue.Width), c.APIntValue);
				else if (let c = elt.mNode as ConstantFPSDNode)
					constVecOps[i] = c.mValue;
				else if (!elt.IsUndef)
				{
					varElt = elt;
					insIndex = dag.GetVectorIdxConstant((uint64)i, loc);
				}
			}
			let cv = GetConstantVector(eltType, constVecOps, context);
			let dagConstVec = dag.GetConstantPool(cv, type);
			// The constants we just created may not be legal (eg, floating point). We
			// must lower the vector right here because we can not guarantee that we'll
			// legalize it before loading it. This is also why we could not just create
			// a new build vector here. If the build vector contains illegal constants,
			// it could get split back up into a series of insert elements.
			// TODO: Improve this by using shorter loads with broadcast/VZEXT_LOAD.
			let legalDAGConstVec = LowerConstantPool(dagConstVec, dag);
			let mf = dag.mMF;
			let mpi = MachinePointerInfo.ConstantPool(mf);
			let ld = dag.GetLoad(type, loc, dag.EntryNode, legalDAGConstVec, mpi);
			int insertC = (int)insIndex.mNode.AsZExtValue;
			int numEltsInLow128Bits = 128 / type.ScalarBits;
			if (insertC < numEltsInLow128Bits)
				return dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, ld, varElt, insIndex);
			// There's no good way to insert into the high elements of a >128-bit
			// vector, so use shuffles to avoid an extract/insert sequence.
			let shuffleMask = scope List<int32>();
			let numElts = type.Count;
			for (int i = 0; i != numElts; i++)
				shuffleMask.Add((.)((i == insertC) ? numElts : i));
			let s2v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, varElt);
			return dag.GetVectorShuffle(type, loc, ld, s2v, shuffleMask);
		}
		// Special case for single non-zero, non-undef, element.
		if (numNonZero == 1)
		{
			let idx = nonZeroMask.CountTrailingZeros();
			var item = op[idx];
			// If we have a constant or non-constant insertion into the low element of
			// a vector, we can do this with SCALAR_TO_VECTOR + shuffle of zero into
			// the rest of the elements.  This will be matched as movd/movq/movss/movsd
			// depending on what the source datatype is.
			if (idx == 0)
			{
				if (numZero == 0)
					return dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, item);
				if ((eltVT == MVT.i32) || (eltVT == MVT.f16) || (eltVT == MVT.f32) || (eltVT == MVT.f64) || ((eltVT == MVT.i64) &&
					mSubtarget.Is64Bit) || ((eltVT == MVT.i16) && mSubtarget.HasFP16))
				{
					item = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, item);
					// Turn it into a MOVL (i.e. movsh, movss, movsd, movw or movd) to a
					// zero vector.
					return GetShuffleVectorZeroOrUndef(item, 0, true, mSubtarget, dag);
				}
				// We can't directly insert an i8 or i16 into a vector, so zero extend
				// it to i32 first.
				if ((eltVT == MVT.i16) || (eltVT == MVT.i8))
				{
					item = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, item);
					let shufVT = MVT.Vector(MVT.i32, type.Bits / 32);
					item = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, shufVT, item);
					item = GetShuffleVectorZeroOrUndef(item, 0, true, mSubtarget, dag);
					return dag.GetBitcast(type, item);
				}
			}
			// Is it a vector logical left shift?
			if ((numElems == 2) && (idx == 1) && IsZeroNode(op[0]) && !IsZeroNode(op[1]))
			{
				int numBits = type.Bits;
				return GetVShift(true, type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, op[1]), numBits / 2, dag, this, loc);
			}
			if (isAllConstants)
				return default;
			// Otherwise, if this is a vector with i32 or f32 elements, and the element
			// is a non-constant being inserted into an element other than the low one,
			// we can't use a constant pool load.  Instead, use SCALAR_TO_VECTOR (aka
			// movd/movss) to move this into the low element, then shuffle it into
			// place.
			if (evtBits == 32)
			{
				item = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, item);
				return GetShuffleVectorZeroOrUndef(item, idx, numZero > 0, mSubtarget, dag);
			}
		}
		// Splat is obviously ok. Let legalizer expand it to a shuffle.
		if (values.Count == 1)
		{
			if (evtBits == 32)
			{
				// Instead of a shuffle like this:
				// shuffle (scalar_to_vector (load (ptr + 4))), undef, <0, 0, 0, 0>
				// Check if it's possible to issue this instead.
				// shuffle (vload ptr)), undef, <1, 1, 1, 1>
				let idx = nonZeroMask.CountTrailingZeros();
				let item = op[idx];
				if (op.mNode.IsOnlyUserOf(item.mNode))
					return LowerAsSplatVectorLoad(item, type, loc, dag);
			}
			return default;
		}
		// A vector full of immediates; various special cases are already
		// handled, so this is best done with a single constant-pool load.
		if (isAllConstants)
			return default;
		let v = LowerBUILDVECTORAsVariablePermute(op, loc, dag, mSubtarget);
		if (v.IsValid)
			return v;
		// See if we can use a vector load to get all of the elements.
		{
			let ops = scope List<SDValue>(OperandSlice(dag, op.mNode, 0, numElems));
			let ld = EltsFromConsecutiveLoads(type, ops, loc, dag, mSubtarget, false);
			if (ld.IsValid)
				return ld;
		}
		// If this is a splat of pairs of 32-bit elements, we can use a narrower
		// build_vector and broadcast it.
		// TODO: We could probably generalize this more.
		if (mSubtarget.HasAVX2 && (evtBits == 32) && (values.Count == 2))
		{
			SDValue[?] ops = .(op[0], op[1], dag.GetUndef(eltVT), dag.GetUndef(eltVT));
			bool CanSplat(SDValue op, int numElems, Span<SDValue> ops)
			{
				// Make sure all the even/odd operands match.
				for (int i = 2; i != numElems; i++)
				{
					if (ops[i % 2] != op[i])
						return false;
				}
				return true;
			}
			if (CanSplat(op, numElems, ops))
			{
				let wideEltVT = type.IsFloatingPoint ? MVT.f64 : MVT.i64;
				let narrowVT = MVT.Vector(eltVT, 4);
				// Create a new build vector and cast to v2i64/v2f64.
				let newBV = dag.GetBitcast(MVT.Vector(wideEltVT, 2), dag.GetBuildVector(narrowVT, loc, ops));
				// Broadcast from v2i64/v2f64 and cast to final VT.
				let bcastVT = MVT.Vector(wideEltVT, numElems / 2);
				return dag.GetBitcast(type, dag.GetNode(X86ISD.VBROADCAST, loc, bcastVT, newBV));
			}
		}
		// For AVX-length vectors, build the individual 128-bit pieces and use
		// shuffles to put them in place.
		if (type.Bits > 128)
		{
			let hvt = MVT.Vector(eltVT, numElems / 2);
			// Build both the lower and upper subvector.
			let lower = dag.GetBuildVector(hvt, loc, OperandSlice(dag, op.mNode, 0, numElems / 2));
			let upper = dag.GetBuildVector(hvt, loc, OperandSlice(dag, op.mNode, numElems / 2, numElems / 2));
			// Recreate the wider vector with the lower and upper part.
			return ConcatSubVectors(lower, upper, dag, loc);
		}
		// Let legalizer expand 2-wide build_vectors.
		if (evtBits == 64)
		{
			if (numNonZero == 1)
			{
				// One half is zero or undef.
				let idx = nonZeroMask.CountTrailingZeros();
				let v2 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, op[idx]);
				return GetShuffleVectorZeroOrUndef(v2, idx, true, mSubtarget, dag);
			}
			return default;
		}
		// If element VT is < 32 bits, convert it to inserts into a zero vector.
		if ((evtBits == 8) && (numElems == 16))
		{
			let v = LowerBuildVectorv16i8(op, loc, nonZeroMask, numNonZero, numZero, dag, mSubtarget);
			if (v.IsValid)
				return v;
		}
		if ((eltVT == MVT.i16) && (numElems == 8))
		{
			let v = LowerBuildVectorv8i16(op, loc, nonZeroMask, numNonZero, numZero, dag, mSubtarget);
			if (v.IsValid)
				return v;
		}
		// If element VT is == 32 bits and has 4 elems, try to generate an INSERTPS
		if ((evtBits == 32) && (numElems == 4))
		{
			let v = LowerBuildVectorv4x32(op, loc, dag, mSubtarget);
			if (v.IsValid)
				return v;
		}
		// If element VT is == 32 bits, turn it into a number of shuffles.
		if ((numElems == 4) && (numZero > 0))
		{
			let ops = scope List<SDValue>()..Resize(numElems);
			for (int i = 0; i < 4; i++)
			{
				let isZero = !nonZeroMask[i];
				if (isZero)
					ops[i] = GetZeroVector(type, mSubtarget, dag, loc);
				else
					ops[i] = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, op[i]);
			}
			for (int i = 0; i < 2; i++)
			{
				switch (nonZeroMask.Extract(2, i * 2).ZExtValue)
				{
				case 0:
					ops[i] = ops[i * 2];
					// Must be a zero vector.
				case 1:
					ops[i] = GetMOVL(dag, loc, type, ops[(i * 2) + 1], ops[i * 2]);
				case 2:
					ops[i] = GetMOVL(dag, loc, type, ops[i * 2], ops[(i * 2) + 1]);
				case 3:
					ops[i] = GetUnpackl(dag, loc, type, ops[i * 2], ops[(i * 2) + 1]);
				default:
					Runtime.FatalError("Unexpected NonZero count");
				}
			}
			let reverse1 = nonZeroMask.Extract(2, 0).ZExtValue == 2;
			let reverse2 = nonZeroMask.Extract(2, 2).ZExtValue == 2;
			int32[?] maskVec = .(reverse1 ? 1 : 0, reverse1 ? 0 : 1, (.)(reverse2 ? (numElems + 1) : numElems), (.)(reverse2 ? numElems : (numElems + 1)));
			return dag.GetVectorShuffle(type, loc, ops[0], ops[1], maskVec);
		}
		// Check for a build vector from mostly shuffle plus few inserting.
		let sh = BuildFromShuffleMostly(op, loc, dag);
		if (sh.IsValid)
			return sh;
		// For SSE 4.1, use insertps to put the high elements into the low element.
		if (mSubtarget.HasSSE41 && (eltVT != MVT.f16))
		{
			SDValue result = default;
			if (!op[0].IsUndef)
				result = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, op[0]);
			else
				result = dag.GetUndef(type);
			for (int i = 1; i < numElems; i++)
			{
				if (op[i].IsUndef)
					continue;
				result = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, result, op[i], dag.GetVectorIdxConstant((uint64)i, loc));
			}
			return result;
		}
		// Otherwise, expand into a number of unpckl*, start by extending each of
		// our (non-undef) elements to the full vector width with the element in the
		// bottom slot of the vector (which generates no code for SSE).
		let ops = scope List<SDValue>()..Resize(numElems);
		for (int i = 0; i < numElems; i++)
		{
			if (!op[i].IsUndef)
				ops[i] = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, op[i]);
			else
				ops[i] = dag.GetUndef(type);
		}
		// Next, we iteratively mix elements, e.g. for v4f32:
		//   Step 1: unpcklps 0, 1 ==> X: <?, ?, 1, 0>
		//         : unpcklps 2, 3 ==> Y: <?, ?, 3, 2>
		//   Step 2: unpcklpd X, Y ==>    <3, 2, 1, 0>
		for (int scale = 1; scale < numElems; scale *= 2)
		{
			// Generate scaled UNPCKL shuffle mask.
			let mask = scope List<int32>();
			for (int i = 0; i != scale; i++)
				mask.Add((.)i);
			for (int i = 0; i != scale; i++)
				mask.Add((.)(numElems + i));
			AddRepeated(mask, numElems - mask.Count, cSentinelUndef);
			int e = numElems / (2 * scale);
			for (int i = 0; i != e; i++)
				ops[i] = dag.GetVectorShuffle(type, loc, ops[2 * i], ops[(2 * i) + 1], mask);
		}
		return ops[0];
	}

	/// 256-bit AVX can use the vinsertf128 instruction
	/// to create 256-bit vectors from two other 128-bit ones.
	/// TODO: Detect subvector broadcast here instead of DAG combine?
	static SDValue LowerAVXCONCATVECTORS(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let resVT = op.SimpleType;
		let numOperands = op.NumOperands;
		int numFreezeUndef = 0;
		int numZero = 0;
		int numNonZero = 0;
		int nonZeros = 0;
		let undefs = scope List<SDValue>();
		for (int i = 0; i != numOperands; i++)
		{
			let subVec = op[i];
			if (subVec.IsUndef)
				continue;
			if (SDPattern.IsFreezeUndef(subVec.mNode))
			{
				// If the freeze(undef) has multiple uses then we must fold to zero.
				if (subVec.HasOneUse)
					numFreezeUndef++;
				else
				{
					numZero++;
					if (!undefs.Contains(subVec))
						undefs.Add(subVec);
				}
			}
			else if (SDPattern.IsBuildVectorAllZeros(subVec.mNode))
				numZero++;
			else
			{
				// Ensure the shift is in range.
				nonZeros |= 1 << i;
				numNonZero++;
			}
		}
		// If we have more than 2 non-zeros, build each half separately.
		if (numNonZero > 2)
		{
			let halfVT = resVT.HalfCount;
			let lo = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, OperandSlice(dag, op.mNode, 0, numOperands / 2));
			let hi = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, OperandSlice(dag, op.mNode, numOperands / 2));
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
		}
		// Otherwise, build it up through insert_subvectors.
		var vec = (numZero != 0) ? GetZeroVector(resVT, subtarget, dag, loc) : ((numFreezeUndef != 0) ?
			dag.GetFreeze(dag.GetUndef(resVT)) : dag.GetUndef(resVT));
		// Replace Undef operands with ZeroVector.
		for (let u in undefs)
			dag.ReplaceAllUsesWith(u, GetZeroVector(u.SimpleType, subtarget, dag, loc));
		let subVT = op[0].SimpleType;
		let numSubElems = subVT.Count;
		for (int i = 0; i != numOperands; i++)
		{
			if ((nonZeros & (1 << i)) == 0)
				continue;
			vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, vec, op[i], dag.GetVectorIdxConstant((uint64)(i * numSubElems), loc));
		}
		return vec;
	}

	/// Returns true if the given node is a type promotion (by concatenating i1
	/// zeros) of the result of a node that already zeros all upper bits of
	/// k-register.
	/// TODO: Merge this with LowerAVXCONCAT_VECTORS?
	static SDValue LowerCONCATVECTORSvXi1(SDValue op, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let resVT = op.SimpleType;
		let numOperands = op.NumOperands;
		uint64 zeros = 0;
		uint64 nonZeros = 0;
		for (int i = 0; i != numOperands; i++)
		{
			let subVec = op[i];
			if (subVec.IsUndef)
				continue;
			// Ensure the shift is in range.
			if (SDPattern.IsBuildVectorAllZeros(subVec.mNode))
				zeros |= ((uint64)1) << i;
			else
				nonZeros |= ((uint64)1) << i;
		}
		let numElems = resVT.Count;
		// If we are inserting non-zero vector and there are zeros in LSBs and undef
		// in the MSBs we need to emit a KSHIFTL. The generic lowering to
		// insert_subvector will give us two kshifts.
		if (MathExtras.IsPowerOf2(nonZeros) && (zeros != 0) && (nonZeros > zeros) && (MathExtras.Log2(nonZeros) != (numOperands - 1)))
		{
			let idx = MathExtras.Log2(nonZeros);
			let subVec = op[idx];
			let subVecNumElts = subVec.SimpleType.Count;
			let shiftVT = WidenMaskVectorType(resVT, subtarget);
			op = WidenSubVector(shiftVT, subVec, false, subtarget, dag, loc);
			op = dag.GetNode(X86ISD.KSHIFTL, loc, shiftVT, op, dag.GetTargetConstant((uint64)(idx * subVecNumElts), loc, MVT.i8));
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, resVT, op, dag.GetVectorIdxConstant(0, loc));
		}
		// If there are zero or one non-zeros we can handle this very simply.
		if ((nonZeros == 0) || MathExtras.IsPowerOf2(nonZeros))
		{
			let vec = (zeros != 0) ? dag.GetConstant(0, loc, resVT) : dag.GetUndef(resVT);
			if (nonZeros == 0)
				return vec;
			let idx = MathExtras.Log2(nonZeros);
			let subVec = op[idx];
			let subVecNumElts = subVec.SimpleType.Count;
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, vec, subVec, dag.GetVectorIdxConstant((uint64)(idx * subVecNumElts), loc));
		}
		if (numOperands > 2)
		{
			let halfVT = resVT.HalfCount;
			let lo = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, OperandSlice(dag, op.mNode, 0, numOperands / 2));
			let hi = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, OperandSlice(dag, op.mNode, numOperands / 2));
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
		}
		if (resVT.Count >= 16)
			return op;
		// The operation is legal with KUNPCK
		let vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, dag.GetUndef(resVT), op[0], dag.GetVectorIdxConstant(0, loc));
		return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, vec, op[1], dag.GetVectorIdxConstant((uint64)(numElems / 2), loc));
	}

	static SDValue LowerCONCATVECTORS(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.SimpleType;
		if (type.Scalar == MVT.i1)
			return LowerCONCATVECTORSvXi1(op, loc, subtarget, dag);
		// AVX can use the vinsertf128 instruction to create 256-bit vectors
		// from two other 128-bit ones.
		// 512-bit vector may contain 2 256-bit vectors or 4 128-bit vectors
		return LowerAVXCONCATVECTORS(op, loc, dag, subtarget);
	}
}
