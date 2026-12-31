// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of truncations, loads and stores)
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
	static SDValue CombineTruncateWithSat(SDValue inValue, EVT type, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!subtarget.HasSSE2 || !type.IsVector)
			return default;
		let svt = type.Scalar;
		var inVT = inValue.Type;
		let inSVT = inVT.Scalar;
		// If we're clamping a signed 32-bit vector to 0-255 and the 32-bit vector is
		// split across two registers. We can use a packusdw+perm to clamp to 0-65535
		// and concatenate at the same time. Then we can use a final vpmovuswb to
		// clip to 0-255.
		if (subtarget.HasBWI && !subtarget.UseAVX512Regs && (inVT == MVT.v16i32) && (type == MVT.v16i8))
		{
			let uSatVal = DetectSSatPattern(inValue, type, true);
			if (uSatVal.IsValid)
			{
				// Emit a VPACKUSDW+VPERMQ followed by a VPMOVUSWB.
				let mid = TruncateVectorWithPACK(X86ISD.PACKUS, MVT.v16i16, uSatVal, loc, dag, subtarget);
				return dag.GetNode(X86ISD.VTRUNCUS, loc, type, mid);
			}
		}
		// vXi32 truncate instructions are available with AVX512F.
		// vXi16 truncate instructions are only available with AVX512BW.
		// For 256-bit or smaller vectors, we require VLX.
		// FIXME: We could widen truncates to 512 to remove the VLX restriction.
		// If the result type is 256-bits or larger and we have disable 512-bit
		// registers, we should go ahead and use the pack instructions if possible.
		let preferAVX512 = ((subtarget.HasAVX512 && (inSVT == MVT.i32)) || (subtarget.HasBWI && (inSVT == MVT.i16))) && (inVT.Bits > 128) &&
			(subtarget.HasVLX || (inVT.Bits > 256)) && !(!subtarget.UseAVX512Regs && (type.Bits >= 256));
		if (!preferAVX512 && (type.Count > 1) && MathExtras.IsPowerOf2((uint32)type.Count) && ((svt == MVT.i8) || (svt == MVT.i16)) &&
			((inSVT == MVT.i16) || (inSVT == MVT.i32)))
		{
			let uSatVal = DetectSSatPattern(inValue, type, true);
			if (uSatVal.IsValid)
			{
				// vXi32 -> vXi8 must be performed as PACKUSWB(PACKSSDW,PACKSSDW).
				if ((svt == MVT.i8) && (inSVT == MVT.i32))
				{
					let midVT = type.ChangeVectorElementType(MVT.i16);
					let mid = TruncateVectorWithPACK(X86ISD.PACKSS, midVT, uSatVal, loc, dag, subtarget);
					let v = TruncateVectorWithPACK(X86ISD.PACKUS, type, mid, loc, dag, subtarget);
					return v;
				}
				else if ((svt == MVT.i8) || subtarget.HasSSE41)
					return TruncateVectorWithPACK(X86ISD.PACKUS, type, uSatVal, loc, dag, subtarget);
			}
			let sSatVal = DetectSSatPattern(inValue, type);
			if (sSatVal.IsValid)
				return TruncateVectorWithPACK(X86ISD.PACKSS, type, sSatVal, loc, dag, subtarget);
		}
		let tli = dag.mTLI;
		if (tli.IsTypeLegal(inVT) && inVT.IsVector && (svt != MVT.i1) && subtarget.HasAVX512 && ((inSVT != MVT.i16) || subtarget.HasBWI) &&
			((svt == MVT.i32) || (svt == MVT.i16) || (svt == MVT.i8)))
		{
			int32 truncOpc = 0;
			SDValue satVal = default;
			let sSatVal = DetectSSatPattern(inValue, type);
			if (sSatVal.IsValid)
			{
				satVal = sSatVal;
				truncOpc = X86ISD.VTRUNCS;
			}
			else
			{
				let uSatVal = DetectUSatPattern(inValue, type, dag, loc);
				if (uSatVal.IsValid)
				{
					satVal = uSatVal;
					truncOpc = X86ISD.VTRUNCUS;
				}
			}
			if (satVal.IsValid)
			{
				var resElts = type.Count;
				// If the input type is less than 512 bits and we don't have VLX, we need
				// to widen to 512 bits.
				if (!subtarget.HasVLX && !inVT.Is512BitVector)
				{
					int numConcats = 512 / inVT.Bits;
					resElts *= numConcats;
					let concatOps = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(inVT));
					concatOps[0] = satVal;
					inVT = EVT.Vector(inSVT, numConcats * inVT.Count);
					satVal = dag.GetNode(ISD.CONCAT_VECTORS, loc, inVT, concatOps);
				}
				// Widen the result if its narrower than 128 bits.
				if (resElts * svt.Bits < 128)
					resElts = 128 / svt.Bits;
				let truncVT = EVT.Vector(svt, resElts);
				let res = dag.GetNode(truncOpc, loc, truncVT, satVal);
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
			}
		}
		return default;
	}

	static SDValue CombineConstantPoolLoads(SDNode n, SDLoc loc, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let ld = (LoadSDNode)n;
		let regVT = ld.GetType(0);
		let ptr = ld.BasePtr;
		let chain = ld.Chain;
		let ext = ld.ExtensionType;
		if ((ext != LoadExtType.NonExtLoad) || !subtarget.HasAVX || !ld.IsSimple)
			return default;
		if (!(regVT.Is128BitVector || regVT.Is256BitVector))
			return default;
		let ldC = GetTargetConstantFromBasePtr(ptr);
		if (ldC == null)
			return default;
		bool MatchingBits(APInt undefs, APInt userUndefs, Span<APInt> bits, Span<APInt> userBits)
		{
			let e = undefs.Width;
			for (int i = 0; i != e; ++i)
			{
				if (undefs[i])
					continue;
				if (userUndefs[i] || (bits[i] != userBits[i]))
					return false;
			}
			return true;
		}
		// Look through all other loads/broadcasts in the chain for another constant
		// pool entry.
		for (let user in chain.mNode.Users)
		{
			let userLd = user as MemSDNode;
			if ((user != n) && (userLd != null) && ((user.mOpcode == X86ISD.SUBV_BROADCAST_LOAD) || (user.mOpcode == X86ISD.VBROADCAST_LOAD) ||
				SDPattern.IsNormalLoad(user)) && (userLd.Chain == chain) && user.HasAnyUseOfValue(0) && (user.GetType(0).Bits > regVT.Bits))
			{
				let userVT = user.GetType(0);
				let userPtr = userLd.BasePtr;
				let userC = GetTargetConstantFromBasePtr(userPtr);
				// See if we are loading a constant that matches in the lower
				// bits of a longer constant (but from a different constant pool ptr).
				if ((userC != null) && (userPtr != ptr))
				{
					int ldSize = ldC.mType.PrimitiveSizeInBits;
					int userSize = userC.mType.PrimitiveSizeInBits;
					if ((ldSize < userSize) || !SDPattern.IsNormalLoad(user))
					{
						APInt undefs = default;
						APInt userUndefs = default;
						let bits = scope List<APInt>();
						let userBits = scope List<APInt>();
						int numBits = (int)Math.Min((uint64)regVT.ScalarBits, (uint64)userVT.ScalarBits);
						if (GetTargetConstantBitsFromNode(SDValue(n, 0), numBits, ref undefs, bits) &&
							GetTargetConstantBitsFromNode(SDValue(user, 0), numBits, ref userUndefs, userBits))
						{
							if (MatchingBits(undefs, userUndefs, bits, userBits))
							{
								dag.MakeEquivalentMemoryOrdering(SDValue(n, 1), SDValue(user, 1));
								var extract = ExtractSubVector(SDValue(user, 0), 0, dag, loc, regVT.Bits);
								extract = dag.GetBitcast(regVT, extract);
								return dci.CombineTo(n, extract, SDValue(user, 1));
							}
						}
					}
				}
			}
		}
		return default;
	}

	static SDValue CombineLoad(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let ld = (LoadSDNode)n;
		let regVT = ld.GetType(0);
		let memVT = ld.mMemoryVT;
		SDLoc loc = ld;
		let tli = dag.mTLI;
		// For chips with slow 32-byte unaligned loads, break the 32-byte operation
		// into two 16-byte operations. Also split non-temporal aligned loads on
		// pre-AVX2 targets as 32-byte loads will lower to regular temporal loads.
		let ext = ld.ExtensionType;
		int fast = 0;
		if (regVT.Is256BitVector && !dci.IsBeforeLegalizeOps && (ext == LoadExtType.NonExtLoad) && ((ld.IsNonTemporal && !subtarget.HasInt256 &&
			(ld.Align >= 16)) || (tli.AllowsMemoryAccess(dag.mContext, dag.mDataLayout, regVT, ld.mMMO, out fast) && (fast == 0))))
		{
			let numElems = regVT.Count;
			if (numElems < 2)
				return default;
			int halfOffset = 16;
			let ptr1 = ld.BasePtr;
			let ptr2 = dag.GetMemBasePlusOffset(ptr1, (uint64)halfOffset, loc);
			let halfVT = EVT.Vector(memVT.Scalar, numElems / 2);
			let load1 = dag.GetLoad(halfVT, loc, ld.Chain, ptr1, ld.PointerInfo, ld.BaseAlign, ld.mMMO.mFlags);
			let load2 = dag.GetLoad(halfVT, loc, ld.Chain, ptr2, ld.PointerInfo.WithOffset(halfOffset), ld.BaseAlign, ld.mMMO.mFlags);
			let tf = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, load1.GetValue(1), load2.GetValue(1));
			let newVec = dag.GetNode(ISD.CONCAT_VECTORS, loc, regVT, load1, load2);
			return dci.CombineTo(n, newVec, tf, true);
		}
		// Bool vector load - attempt to cast to an integer, as we have good
		// (vXiY *ext(vXi1 bitcast(iX))) handling.
		if ((ext == LoadExtType.NonExtLoad) && !subtarget.HasAVX512 && regVT.IsVector && (regVT.Scalar == MVT.i1) && dci.IsBeforeLegalize)
		{
			let numElts = regVT.Count;
			let intVT = EVT.Integer(numElts);
			if (tli.IsTypeLegal(intVT))
			{
				let intLoad = dag.GetLoad(intVT, loc, ld.Chain, ld.BasePtr, ld.PointerInfo, ld.BaseAlign, ld.mMMO.mFlags);
				let boolVec = dag.GetBitcast(regVT, intLoad);
				return dci.CombineTo(n, boolVec, intLoad.GetValue(1), true);
			}
		}
		// If we also broadcast this vector to a wider type, then just extract the
		// lowest subvector.
		if ((ext == LoadExtType.NonExtLoad) && subtarget.HasAVX && ld.IsSimple && (regVT.Is128BitVector || regVT.Is256BitVector))
		{
			let ptr = ld.BasePtr;
			let chain = ld.Chain;
			for (let user in chain.mNode.Users)
			{
				let userLd = user as MemSDNode;
				if ((user != n) && (userLd != null) && (user.mOpcode == X86ISD.SUBV_BROADCAST_LOAD) && (userLd.Chain == chain) && (userLd.BasePtr == ptr) &&
					(userLd.mMemoryVT.Bits == memVT.Bits) && user.HasAnyUseOfValue(0) && (user.GetType(0).Bits > regVT.Bits))
				{
					dag.MakeEquivalentMemoryOrdering(SDValue(n, 1), SDValue(user, 1));
					var extract = ExtractSubVector(SDValue(user, 0), 0, dag, loc, regVT.Bits);
					extract = dag.GetBitcast(regVT, extract);
					return dci.CombineTo(n, extract, SDValue(user, 1));
				}
			}
		}
		let v = CombineConstantPoolLoads(ld, loc, dag, dci, subtarget);
		if (v.IsValid)
			return v;
		// Cast ptr32 and ptr64 pointers to the default address space before a load.
		let addrSpace = ld.AddressSpace;
		if ((addrSpace == X86AS.PTR64) || (addrSpace == X86AS.PTR32_SPTR) || (addrSpace == X86AS.PTR32_UPTR))
		{
			let ptrVT = tli.GetPointerTy(dag.mDataLayout);
			if (ptrVT != ld.BasePtr.SimpleType)
			{
				let cast = dag.GetAddrSpaceCast(loc, ptrVT, ld.BasePtr, addrSpace, 0);
				return dag.GetExtLoad(ext, loc, regVT, ld.Chain, cast, ld.PointerInfo, memVT, ld.BaseAlign, ld.mMMO.mFlags);
			}
		}
		return default;
	}

	/// If V is a build vector of boolean constants and exactly one of those
	/// constants is true, return the operand index of that true element.
	/// Otherwise, return -1.
	static int GetOneTrueElt(SDValue v)
	{
		var v;
		// This needs to be a build vector of booleans.
		// TODO: Checking for the i1 type matches the IR definition for the mask,
		// but the mask check could be loosened to i8 or other types. That might
		// also require checking more than 'allOnesValue'; eg, the x86 HW
		// instructions only require that the MSB is set for each mask element.
		// The ISD::MSTORE comments/definition do not specify how the mask operand
		// is formatted.
		let bv = v.mNode as BuildVectorSDNode;
		if ((bv == null) || (bv.GetType(0).Scalar != MVT.i1))
			return -1;
		int trueIndex = -1;
		let numElts = bv.GetType(0).Count;
		for (int i = 0; i < numElts; ++i)
		{
			let op = bv[i];
			if (op.IsUndef)
				continue;
			let constNode = op.mNode as ConstantSDNode;
			if (constNode == null)
				return -1;
			if (constNode.APIntValue.CountTrailingOnes() >= 1)
			{
				// If we already found a one, this is too many.
				if (trueIndex >= 0)
					return -1;
				trueIndex = i;
			}
		}
		return trueIndex;
	}

	/// Given a masked memory load/store operation, return true if it has one mask
	/// bit set. If it has one mask bit set, then also return the memory address of
	/// the scalar element to load/store, the vector index to insert/extract that
	/// scalar element, and the alignment for the scalar memory access.
	static bool GetParamsForOneTrueMaskedElt(MaskedLoadStoreSDNode maskedOp, SelectionDAG dag, ref SDValue addr, ref SDValue index, ref uint64 alignment,
		ref int offset)
	{
		let trueMaskElt = GetOneTrueElt(maskedOp.Mask);
		if (trueMaskElt < 0)
			return false;
		// Get the address of the one scalar element that is specified by the mask
		// using the appropriate offset from the base pointer.
		let eltVT = maskedOp.mMemoryVT.Scalar;
		offset = 0;
		addr = maskedOp.BasePtr;
		if (trueMaskElt != 0)
		{
			offset = trueMaskElt * eltVT.StoreSize;
			addr = dag.GetMemBasePlusOffset(addr, (uint64)offset, maskedOp);
		}
		index = dag.GetIntPtrConstant((uint64)trueMaskElt, maskedOp);
		alignment = MathExtras.CommonAlignment(maskedOp.BaseAlign, (uint64)eltVT.StoreSize);
		return true;
	}

	/// If exactly one element of the mask is set for a non-extending masked load,
	/// it is a scalar load and vector insert.
	/// Note: It is expected that the degenerate cases of an all-zeros or all-ones
	/// mask have already been optimized in IR, so we don't bother with those here.
	static SDValue ReduceMaskedLoadToScalarLoad(MaskedLoadSDNode ml, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		// TODO: This is not x86-specific, so it could be lifted to DAGCombiner.
		// However, some target hooks may need to be added to know when the transform
		// is profitable. Endianness would also have to be considered.
		SDValue addr = default;
		SDValue vecIndex = default;
		uint64 alignment = 0;
		int offset = 0;
		if (!GetParamsForOneTrueMaskedElt(ml, dag, ref addr, ref vecIndex, ref alignment, ref offset))
			return default;
		// Load the one scalar element that is specified by the mask using the
		// appropriate offset from the base pointer.
		SDLoc loc = ml;
		let type = ml.GetType(0);
		var eltVT = type.Scalar;
		var castVT = type;
		if ((eltVT == MVT.i64) && !subtarget.Is64Bit)
		{
			eltVT = MVT.f64;
			castVT = type.ChangeVectorElementType(eltVT);
		}
		let load = dag.GetLoad(eltVT, loc, ml.Chain, addr, ml.PointerInfo.WithOffset(offset), alignment, ml.mMMO.mFlags);
		let passThru = dag.GetBitcast(castVT, ml.PassThru);
		// Insert the loaded element into the appropriate place in the vector.
		var insert = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, castVT, passThru, load, vecIndex);
		insert = dag.GetBitcast(type, insert);
		return dci.CombineTo(ml, insert, load.GetValue(1), true);
	}

	static SDValue CombineMaskedLoadConstantMask(MaskedLoadSDNode ml, SelectionDAG dag, DAGCombinerInfo dci)
	{
		if (!SDPattern.IsBuildVectorOfConstants(ml.Mask.mNode))
			return default;
		SDLoc loc = ml;
		let type = ml.GetType(0);
		// If we are loading the first and last elements of a vector, it is safe and
		// always faster to load the whole vector. Replace the masked load with a
		// vector load and select.
		let numElts = type.Count;
		let maskBV = (BuildVectorSDNode)ml.Mask.mNode;
		let loadFirstElt = !SDPattern.IsNullConstant(maskBV[0]);
		let loadLastElt = !SDPattern.IsNullConstant(maskBV[numElts - 1]);
		if (loadFirstElt && loadLastElt)
		{
			let vecLd = dag.GetLoad(type, loc, ml.Chain, ml.BasePtr, ml.mMMO);
			let blend = dag.GetSelect(loc, type, ml.Mask, vecLd, ml.PassThru);
			return dci.CombineTo(ml, blend, vecLd.GetValue(1), true);
		}
		// Convert a masked load with a constant mask into a masked load and a select.
		// This allows the select operation to use a faster kind of select instruction
		// (for example, vblendvps -> vblendps).
		// Don't try this if the pass-through operand is already undefined. That would
		// cause an infinite loop because that's what we're about to create.
		if (ml.PassThru.IsUndef)
			return default;
		if (SDPattern.IsBuildVectorAllZeros(ml.PassThru.mNode))
			return default;
		// The new masked load has an undef pass-through operand. The select uses the
		// original pass-through operand.
		let newML = dag.GetMaskedLoad(type, loc, ml.Chain, ml.BasePtr, ml.Offset, ml.Mask, dag.GetUndef(type), ml.mMemoryVT, ml.mMMO, ml.AddressingMode,
			ml.ExtensionType);
		let blend = dag.GetSelect(loc, type, ml.Mask, newML, ml.PassThru);
		return dci.CombineTo(ml, blend, newML.GetValue(1), true);
	}

	static SDValue CombineMaskedLoad(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let mld = (MaskedLoadSDNode)n;
		// TODO: Expanding load with constant mask may be optimized as well.
		if (mld.IsExpandingLoad)
			return default;
		if (mld.ExtensionType == LoadExtType.NonExtLoad)
		{
			let scalarLoad = ReduceMaskedLoadToScalarLoad(mld, dag, dci, subtarget);
			if (scalarLoad.IsValid)
				return scalarLoad;
			// TODO: Do some AVX512 subsets benefit from this transform?
			if (!subtarget.HasAVX512)
			{
				let blend = CombineMaskedLoadConstantMask(mld, dag, dci);
				if (blend.IsValid)
					return blend;
			}
		}
		// If the mask value has been legalized to a non-boolean vector, try to
		// simplify ops leading up to it. We only demand the MSB of each lane.
		let mask = mld.Mask;
		if (mask.ScalarBits != 1)
		{
			let type = mld.GetType(0);
			let tli = dag.mTLI;
			let demandedBits = APInt.SignedMin(type.ScalarBits);
			if (tli.SimplifyDemandedBits(mask, demandedBits, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
			let newMask = tli.SimplifyMultipleUseDemandedBits(mask, demandedBits, dag);
			if (newMask.IsValid)
			{
				return dag.GetMaskedLoad(type, n, mld.Chain, mld.BasePtr, mld.Offset, newMask, mld.PassThru, mld.mMemoryVT, mld.mMMO, mld.AddressingMode,
					mld.ExtensionType);
			}
		}
		return default;
	}

	/// If exactly one element of the mask is set for a non-truncating masked store,
	/// it is a vector extract and scalar store.
	/// Note: It is expected that the degenerate cases of an all-zeros or all-ones
	/// mask have already been optimized in IR, so we don't bother with those here.
	static SDValue ReduceMaskedStoreToScalarStore(MaskedStoreSDNode ms, SelectionDAG dag, X86Subtarget subtarget)
	{
		// TODO: This is not x86-specific, so it could be lifted to DAGCombiner.
		// However, some target hooks may need to be added to know when the transform
		// is profitable. Endianness would also have to be considered.
		SDValue addr = default;
		SDValue vecIndex = default;
		uint64 alignment = 0;
		int offset = 0;
		if (!GetParamsForOneTrueMaskedElt(ms, dag, ref addr, ref vecIndex, ref alignment, ref offset))
			return default;
		// Extract the one scalar element that is actually being stored.
		SDLoc loc = ms;
		var value = ms.Val;
		let type = value.Type;
		var eltVT = type.Scalar;
		if ((eltVT == MVT.i64) && !subtarget.Is64Bit)
		{
			eltVT = MVT.f64;
			let castVT = type.ChangeVectorElementType(eltVT);
			value = dag.GetBitcast(castVT, value);
		}
		let extract = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, value, vecIndex);
		// Store that element at the appropriate offset from the base pointer.
		return dag.GetStore(ms.Chain, loc, extract, addr, ms.PointerInfo.WithOffset(offset), alignment, ms.mMMO.mFlags);
	}

	static SDValue CombineMaskedStore(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let mst = (MaskedStoreSDNode)n;
		if (mst.IsCompressingStore)
			return default;
		let scalarStore = ReduceMaskedStoreToScalarStore(mst, dag, subtarget);
		if (scalarStore.IsValid)
			return scalarStore;
		let tli = dag.mTLI;
		SDLoc loc = n;
		let mask = mst.Mask;
		let value = mst.Val;
		let memVT = mst.mMemoryVT;
		let type = value.Type;
		// See if the truncating store can be a saturating truncated store.
		if (mst.IsTruncatingStore)
		{
			if (type.IsVector && memVT.IsVector && type.Scalar.IsInteger && memVT.Scalar.IsInteger && (type.Count == memVT.Count) && subtarget.HasBWI &&
				subtarget.HasVLX)
			{
				SDValue satSrc = default;
				int32 opc = 0;
				let sVal = DetectSSatPattern(value, memVT);
				if (sVal.IsValid)
				{
					satSrc = sVal;
					opc = X86ISD.VMTRUNCSTORES;
				}
				else
				{
					let uVal = DetectUSatPattern(value, memVT, dag, loc);
					if (uVal.IsValid)
					{
						satSrc = uVal;
						opc = X86ISD.VMTRUNCSTOREUS;
					}
					else
						return default;
				}
				let vts = dag.GetVTList(MVT.Other);
				SDValue[?] ops = .(mst.Chain, satSrc, mst.BasePtr, mask);
				let mmo = mst.mMMO;
				return dag.GetMemIntrinsicNode(opc, loc, vts, ops, memVT, mmo);
			}
			// Otherwise don't combine if this store already truncates.
			return default;
		}
		// If the mask value has been legalized to a non-boolean vector, try to
		// simplify ops leading up to it. We only demand the MSB of each lane.
		if (mask.ScalarBits != 1)
		{
			let demandedBits = APInt.SignedMin(type.ScalarBits);
			if (tli.SimplifyDemandedBits(mask, demandedBits, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
			let newMask = tli.SimplifyMultipleUseDemandedBits(mask, demandedBits, dag);
			if (newMask.IsValid)
				return dag.GetMaskedStore(mst.Chain, n, mst.Val, mst.BasePtr, mst.Offset, newMask, mst.mMemoryVT, mst.mMMO, mst.AddressingMode);
		}
		if ((value.Opcode == ISD.TRUNCATE) && value.mNode.HasOneUse && tli.IsTruncStoreLegal(value[0].Type, memVT))
			return dag.GetMaskedStore(mst.Chain, loc, value[0], mst.BasePtr, mst.Offset, mask, memVT, mst.mMMO, mst.AddressingMode, true);
		return default;
	}

	/// Look for a RMW operation that only touches one bit of a larger than legal
	/// type and fold it to a BTC/BTR/BTS or bit insertion pattern acting on a single
	/// i32 sub value.
	static SDValue NarrowBitOpRMW(StoreSDNode st, SDLoc loc, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let storedVal = st.Val;
		let type = storedVal.Type;
		// Only narrow normal stores of larger than legal scalar integers.
		if (!SDPattern.IsNormalStore(st) || !st.IsSimple || !type.IsScalarInteger || (type.Bits <= (subtarget.Is64Bit ? 64 : 32)))
			return default;
		// BTR: X & ~(1 << ShAmt)
		// BTS: X | (1 << ShAmt)
		// BTC: X ^ (1 << ShAmt)
		// BitInsert: (X & ~(1 << ShAmt)) | (InsertBit << ShAmt)
		SDValue srcVal = default;
		SDValue insertBit = default;
		SDValue shAmt = default;
		if (!(SDMatch(storedVal, m_And(m_Value(ref srcVal), m_Not(m_Shl(m_One(), m_Value(ref shAmt))))) ||
			SDMatch(storedVal, m_Or(m_Value(ref srcVal), m_Shl(m_One(), m_Value(ref shAmt)))) ||
			SDMatch(storedVal, m_Xor(m_Value(ref srcVal), m_Shl(m_One(), m_Value(ref shAmt)))) ||
			SDMatch(storedVal, m_Or(m_And(m_Value(ref srcVal), m_Not(m_Shl(m_One(), m_Value(ref shAmt)))), m_Shl(m_Value(ref insertBit), m_Deferred(ref shAmt))))))
			return default;
		// SrcVal must be a matching normal load further up the chain.
		let ld = SDPattern.PeekThroughBitcasts(srcVal).mNode as LoadSDNode;
		if ((ld == null) || !SDPattern.IsNormalLoad(ld) || !ld.IsSimple || (ld.BasePtr != st.BasePtr) || (ld.Offset != st.Offset) ||
			!st.Chain.ReachesChainWithoutSideEffects(SDValue(ld, 1)))
			return default;
		// Ensure the shift amount is in bounds.
		let knownAmt = dag.ComputeKnownBits(shAmt);
		if (knownAmt.MaxValue.UGe((uint64)type.Bits))
			return default;
		// If we're inserting a bit then it must be the LSB.
		if (insertBit.IsValid)
		{
			let knownInsert = dag.ComputeKnownBits(insertBit);
			if (knownInsert.CountMinLeadingZeros < (type.Bits - 1))
				return default;
		}
		// Split the shift into an alignment shift that moves the active i32 block to
		// the bottom bits for truncation and a modulo shift that can act on the i32.
		let amtVT = shAmt.Type;
		let alignAmt = dag.GetNode(ISD.AND, loc, amtVT, shAmt, dag.GetSignedConstant(-32, loc, amtVT));
		var moduloAmt = dag.GetNode(ISD.AND, loc, amtVT, shAmt, dag.GetConstant(31, loc, amtVT));
		moduloAmt = dag.GetZExtOrTrunc(moduloAmt, loc, MVT.i8);
		// Compute the byte offset for the i32 block that is changed by the RMW.
		// combineTruncate will adjust the load for us in a similar way.
		let ptrVT = st.BasePtr.Type;
		let ptrBitOfs = dag.GetZExtOrTrunc(alignAmt, loc, ptrVT);
		let ptrByteOfs = dag.GetNode(ISD.SRL, loc, ptrVT, ptrBitOfs, dag.GetShiftAmountConstant(3, ptrVT, loc));
		let newPtr = dag.GetMemBasePlusOffset(st.BasePtr, ptrByteOfs, loc, .NoUnsignedWrap);
		// Reconstruct the BTC/BTR/BTS pattern for the i32 block and store.
		var x = dag.GetNode(ISD.SRL, loc, type, srcVal, alignAmt);
		x = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, x);
		var mask = dag.GetNode(ISD.SHL, loc, MVT.i32, dag.GetConstant(1, loc, MVT.i32), moduloAmt);
		SDValue res = default;
		if (insertBit.IsValid)
		{
			let bitMask = dag.GetNode(ISD.SHL, loc, MVT.i32, dag.GetZExtOrTrunc(insertBit, loc, MVT.i32), moduloAmt);
			res = dag.GetNode(ISD.AND, loc, MVT.i32, x, dag.GetNot(loc, mask, MVT.i32));
			res = dag.GetNode(ISD.OR, loc, MVT.i32, res, bitMask);
		}
		else
		{
			if (storedVal.Opcode == ISD.AND)
				mask = dag.GetNot(loc, mask, MVT.i32);
			res = dag.GetNode(storedVal.Opcode, loc, MVT.i32, x, mask);
		}
		let newStore = dag.GetStore(st.Chain, loc, res, newPtr, MachinePointerInfo.Unknown(st.PointerInfo.mAddressSpace), 0, st.mMMO.mFlags);
		// If there are other uses of StoredVal, replace with a new load of the
		// whole (updated) value.
		if (!storedVal.HasOneUse)
		{
			let newLoad = dag.GetLoad(type, loc, newStore, ld.BasePtr, ld.mMMO);
			for (let user in storedVal.mNode.Users)
				dci.AddToWorklist(user);
			dag.ReplaceAllUsesWith(storedVal, newLoad);
		}
		return newStore;
	}

	static SDValue CombineStore(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let st = (StoreSDNode)n;
		let stVT = st.mMemoryVT;
		SDLoc loc = st;
		var storedVal = st.Val;
		let type = storedVal.Type;
		let tli = dag.mTLI;
		// Convert a store of vXi1 into a store of iX and a bitcast.
		if (!subtarget.HasAVX512 && (type == stVT) && type.IsVector && (type.Scalar == MVT.i1))
		{
			let newVT = EVT.Integer(type.Count);
			storedVal = dag.GetBitcast(newVT, storedVal);
			return dag.GetStore(st.Chain, loc, storedVal, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		// If this is a store of a scalar_to_vector to v1i1, just use a scalar store.
		// This will avoid a copy to k-register.
		if ((type == MVT.v1i1) && (type == stVT) && subtarget.HasAVX512 && (storedVal.Opcode == ISD.SCALAR_TO_VECTOR) && (storedVal[0].Type == MVT.i8))
		{
			var val = storedVal[0];
			// We must store zeros to the unused bits.
			val = dag.GetZeroExtendInReg(val, loc, MVT.i1);
			return dag.GetStore(st.Chain, loc, val, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		// Widen v2i1/v4i1 stores to v8i1.
		if (((type == MVT.v1i1) || (type == MVT.v2i1) || (type == MVT.v4i1)) && (type == stVT) && subtarget.HasAVX512)
		{
			int numConcats = 8 / type.Count;
			// We must store zeros to the unused bits.
			let ops = scope List<SDValue>()..Resize(numConcats, dag.GetConstant(0, loc, type));
			ops[0] = storedVal;
			storedVal = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i1, ops);
			return dag.GetStore(st.Chain, loc, storedVal, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		// Turn vXi1 stores of constants into a scalar store.
		if (((type == MVT.v8i1) || (type == MVT.v16i1) || (type == MVT.v32i1) || (type == MVT.v64i1)) && (type == stVT) && tli.IsTypeLegal(type) &&
			SDPattern.IsBuildVectorOfConstants(storedVal.mNode))
		{
			// If its a v64i1 store without 64-bit support, we need two stores.
			if (!dci.IsBeforeLegalize && (type == MVT.v64i1) && !subtarget.Is64Bit)
			{
				var lo = dag.GetBuildVector(MVT.v32i1, loc, ((Span<SDValue>)scope List<SDValue>(storedVal.mNode.Operands)).Slice((int)0, 32));
				lo = CombinevXi1ConstantToInteger(lo, dag);
				var hi = dag.GetBuildVector(MVT.v32i1, loc, ((Span<SDValue>)scope List<SDValue>(storedVal.mNode.Operands)).Slice((int)32, 32));
				hi = CombinevXi1ConstantToInteger(hi, dag);
				let ptr0 = st.BasePtr;
				let ptr1 = dag.GetMemBasePlusOffset(ptr0, 4, loc);
				let ch0 = dag.GetStore(st.Chain, loc, lo, ptr0, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
				let ch1 = dag.GetStore(st.Chain, loc, hi, ptr1, st.PointerInfo.WithOffset(4), st.BaseAlign, st.mMMO.mFlags);
				return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, ch0, ch1);
			}
			storedVal = CombinevXi1ConstantToInteger(storedVal, dag);
			return dag.GetStore(st.Chain, loc, storedVal, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		// Convert scalar fabs/fneg load-store to integer equivalents.
		if (((type == MVT.f16) || (type == MVT.bf16) || (type == MVT.f32) || (type == MVT.f64)) &&
			((storedVal.Opcode == ISD.FABS) || (storedVal.Opcode == ISD.FNEG)) && SDPattern.IsNormalLoad(storedVal[0].mNode) && storedVal.HasOneUse &&
			storedVal[0].HasOneUse)
		{
			let intVT = type.Simple.ChangeTypeToInteger();
			if (tli.IsTypeLegal(intVT))
			{
				var signMask = APInt.SignedMin(type.ScalarBits);
				int32 signOp = ISD.XOR;
				if (storedVal.Opcode == ISD.FABS)
				{
					signMask = ~signMask;
					signOp = ISD.AND;
				}
				let logicOp = dag.GetNode(signOp, loc, intVT, dag.GetBitcast(intVT, storedVal[0]), dag.GetConstant(signMask, loc, intVT));
				return dag.GetStore(st.Chain, loc, logicOp, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
			}
		}
		// If we are saving a 32-byte vector and 32-byte stores are slow, such as on
		// Sandy Bridge, perform two 16-byte stores.
		int fast = 0;
		if (type.Is256BitVector && (stVT == type) && tli.AllowsMemoryAccess(dag.mContext, dag.mDataLayout, type, st.mMMO, out fast) && (fast == 0))
		{
			let numElems = type.Count;
			if (numElems < 2)
				return default;
			return SplitVectorStore(st, dag);
		}
		// Split under-aligned vector non-temporal stores.
		if (st.IsNonTemporal && (stVT == type) && (st.Align < (uint64)type.StoreSize))
		{
			// ZMM/YMM nt-stores - either it can be stored as a series of shorter
			// vectors or the legalizer can scalarize it to use MOVNTI.
			if (type.Is256BitVector || type.Is512BitVector)
			{
				let numElems = type.Count;
				if (numElems < 2)
					return default;
				return SplitVectorStore(st, dag);
			}
			// XMM nt-stores - scalarize this to f64 nt-stores on SSE4A, else i32/i64
			// to use MOVNTI.
			if (type.Is128BitVector && subtarget.HasSSE2)
			{
				let ntvt = subtarget.HasSSE4A ? MVT.v2f64 : (tli.IsTypeLegal(MVT.i64) ? MVT.v2i64 : MVT.v4i32);
				return ScalarizeVectorStore(st, ntvt, dag);
			}
		}
		// Try to optimize v16i16->v16i8 truncating stores when BWI is not
		// supported, but avx512f is by extending to v16i32 and truncating.
		if (!st.IsTruncatingStore && (type == MVT.v16i8) && !subtarget.HasBWI && (st.Val.Opcode == ISD.TRUNCATE) && (st.Val[0].Type == MVT.v16i16) &&
			tli.IsTruncStoreLegal(MVT.v16i32, MVT.v16i8) && st.Val.HasOneUse && !dci.IsBeforeLegalizeOps)
		{
			let ext = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.v16i32, st.Val[0]);
			return dag.GetTruncStore(st.Chain, loc, ext, st.BasePtr, MVT.v16i8, st.mMMO);
		}
		// Try to fold a VTRUNCUS or VTRUNCS into a truncating store.
		if (!st.IsTruncatingStore && ((storedVal.Opcode == X86ISD.VTRUNCUS) || (storedVal.Opcode == X86ISD.VTRUNCS)) && storedVal.HasOneUse &&
			tli.IsTruncStoreLegal(storedVal[0].Type, type))
		{
			let isSigned = storedVal.Opcode == X86ISD.VTRUNCS;
			return EmitTruncSStore(isSigned, st.Chain, loc, storedVal[0], st.BasePtr, type, st.mMMO, dag);
		}
		// Try to fold a extract_element(VTRUNC) pattern into a truncating store.
		if (!st.IsTruncatingStore)
		{
			SDValue IsExtractedElement(SDValue v)
			{
				var v;
				if ((v.Opcode == ISD.TRUNCATE) && v.HasOneUse)
					v = v[0];
				int32 opc = v.Opcode;
				if (((opc == ISD.EXTRACT_VECTOR_ELT) || (opc == X86ISD.PEXTRW)) && SDPattern.IsNullConstant(v[1]) && v.HasOneUse && v[0].HasOneUse)
					return v[0];
				return default;
			}
			let extract = IsExtractedElement(storedVal);
			if (extract.IsValid)
			{
				let trunc = SDPattern.PeekThroughOneUseBitcasts(extract);
				if (trunc.Opcode == X86ISD.VTRUNC)
				{
					let src = trunc[0];
					let dstVT = trunc.SimpleType;
					let srcVT = src.SimpleType;
					let numSrcElts = srcVT.Count;
					int numTruncBits = dstVT.ScalarBits * numSrcElts;
					let truncVT = MVT.Vector(dstVT.Scalar, numSrcElts);
					if ((numTruncBits == type.Bits) && tli.IsTruncStoreLegal(srcVT, truncVT))
						return dag.GetTruncStore(st.Chain, loc, src, st.BasePtr, truncVT, st.mMMO);
				}
			}
		}
		// Optimize trunc store (of multiple scalars) to shuffle and store.
		// First, pack all of the elements in one place. Next, store to memory
		// in fewer chunks.
		if (st.IsTruncatingStore && type.IsVector)
		{
			if (tli.IsTruncStoreLegal(type, stVT))
			{
				let val = DetectSSatPattern(st.Val, st.mMemoryVT);
				if (val.IsValid)
					return EmitTruncSStore(true, st.Chain, loc, val, st.BasePtr, st.mMemoryVT, st.mMMO, dag);
				let val = DetectUSatPattern(st.Val, st.mMemoryVT, dag, loc);
				if (val.IsValid)
					return EmitTruncSStore(false, st.Chain, loc, val, st.BasePtr, st.mMemoryVT, st.mMMO, dag);
			}
			return default;
		}
		// Cast ptr32 and ptr64 pointers to the default address space before a store.
		let addrSpace = st.AddressSpace;
		if ((addrSpace == X86AS.PTR64) || (addrSpace == X86AS.PTR32_SPTR) || (addrSpace == X86AS.PTR32_UPTR))
		{
			let ptrVT = tli.GetPointerTy(dag.mDataLayout);
			if (ptrVT != st.BasePtr.SimpleType)
			{
				let cast = dag.GetAddrSpaceCast(loc, ptrVT, st.BasePtr, addrSpace, 0);
				return dag.GetTruncStore(st.Chain, loc, storedVal, cast, st.PointerInfo, stVT, st.BaseAlign, st.mMMO.mFlags, st.AAInfo);
			}
		}
		let r = NarrowBitOpRMW(st, loc, dag, dci, subtarget);
		if (r.IsValid)
			return r;
		// Convert store(cmov(load(p), x, CC), p) to cstore(x, p, CC)
		//         store(cmov(x, load(p), CC), p) to cstore(x, p, InvertCC)
		if (((type == MVT.i16) || (type == MVT.i32) || (type == MVT.i64)) && subtarget.HasCF && st.IsSimple)
		{
			SDValue cmov = default;
			if (storedVal.Opcode == X86ISD.CMOV)
				cmov = storedVal;
			else if ((storedVal.Opcode == ISD.TRUNCATE) && (storedVal[0].Opcode == X86ISD.CMOV))
				cmov = storedVal[0];
			else
				return default;
			let ld = st.Chain.mNode as LoadSDNode;
			if ((ld == null) || !ld.IsSimple || (ld.BasePtr != st.BasePtr))
				return default;
			var invertCC = false;
			let v = SDValue(ld, 0);
			if (v == cmov[1])
				invertCC = true;
			else if (v != cmov[0])
				return default;
			let tys = dag.GetVTList(MVT.Other);
			var cc = cmov[2];
			let src = dag.GetAnyExtOrTrunc(cmov[!invertCC ? 1 : 0], loc, type);
			if (invertCC)
				cc = dag.GetTargetConstant((uint64)X86InstrInfo.GetOppositeCondition((int)cmov.GetConstantOperand(2)), loc, MVT.i8);
			SDValue[?] ops = .(st.Chain, src, st.BasePtr, cc, cmov[3]);
			return dag.GetMemIntrinsicNode(X86ISD.CSTORE, loc, tys, ops, type, st.mMMO);
		}
		// All code below attempts to move stores to FPU, early out if we can't.
		let f = dag.mMF.mSource;
		let noImplicitFloatOps = f.HasFnAttribute(.NoImplicitFloat);
		if (subtarget.UseSoftFloat || noImplicitFloatOps)
			return default;
		// If we are storing a larger than legal scalar integer, see if we can cheaply
		// handle this as a vector store, either because it already bitcasts to a
		// vector type or the operation is likely to expand to a vector type
		// (legalization can scalarize back if it the op failed).
		if ((type == MVT.i256) || (type == MVT.i512))
		{
			let vecVT = MVT.Vector(MVT.i64, type.Bits / 64);
			if (tli.IsTypeLegal(vecVT) && SDPattern.IsNormalStore(st) && (MayFoldIntoVector(storedVal, subtarget) || (dci.IsBeforeLegalize &&
				(tli.GetOperationAction(storedVal.Opcode, type) == LegalizeAction.Custom))))
				return dag.GetStore(st.Chain, loc, dag.GetBitcast(vecVT, storedVal), st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		// Turn load->store of MMX types into GPR load/stores.  This avoids clobbering
		// the FP state in cases where an emms may be missing.
		// A preferable solution to the general problem is to figure out the right
		// places to insert EMMS.  This qualifies as a quick hack.
		// Similarly, turn load->store of i64 into double load/stores in 32-bit mode.
		if (type.Bits != 64)
			return default;
		if (!subtarget.HasSSE2 || subtarget.Is64Bit)
			return default;
		if ((type == MVT.i64) && (st.Val.mNode is LoadSDNode) && ((LoadSDNode)st.Val.mNode).IsSimple && st.Chain.HasOneUse && st.IsSimple)
		{
			let ld = (LoadSDNode)st.Val.mNode;
			if (!SDPattern.IsNormalLoad(ld))
				return default;
			// Avoid the transformation if there are multiple uses of the loaded value.
			if (!ld.HasNUsesOfValue(1, 0))
				return default;
			SDLoc ldDL = ld;
			SDLoc stDL = n;
			// Remove any range metadata as we're converting to f64 load/store.
			ld.mMMO.mRanges = null;
			// Lower to a single movq load/store pair.
			let newLd = dag.GetLoad(MVT.f64, ldDL, ld.Chain, ld.BasePtr, ld.mMMO);
			// Make sure new load is placed in same chain order.
			dag.MakeEquivalentMemoryOrdering(ld, newLd);
			return dag.GetStore(st.Chain, stDL, newLd, st.BasePtr, st.mMMO);
		}
		// This is similar to the above case, but here we handle a scalar 64-bit
		// integer store that is extracted from a vector on a 32-bit target.
		// If we have SSE2, then we can treat it like a floating-point double
		// to get past legalization. The execution dependencies fixup pass will
		// choose the optimal machine instruction for the store if this really is
		// an integer or v2f32 rather than an f64.
		if ((type == MVT.i64) && (st[1].Opcode == ISD.EXTRACT_VECTOR_ELT))
		{
			let oldExtract = st[1];
			let extOp0 = oldExtract[0];
			int vecSize = extOp0.Bits;
			let vecVT = EVT.Vector(MVT.f64, vecSize / 64);
			let bitCast = dag.GetBitcast(vecVT, extOp0);
			let newExtract = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f64, bitCast, oldExtract[1]);
			return dag.GetStore(st.Chain, loc, newExtract, st.BasePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags);
		}
		return default;
	}

	static SDValue CombineVEXTRACTSTORE(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let st = (MemIntrinsicSDNode)n;
		let storedVal = n[1];
		let type = storedVal.SimpleType;
		let memVT = st.mMemoryVT;
		// Figure out which elements we demand.
		int stElts = memVT.Bits / type.ScalarBits;
		let demandedElts = APInt.LowBitsSet(type.Count, stElts);
		let tli = dag.mTLI;
		if (tli.SimplifyDemandedVectorElts(storedVal, demandedElts, dci))
		{
			if (n.mOpcode != ISD.DELETED_NODE)
				dci.AddToWorklist(n);
			return SDValue(n, 0);
		}
		return default;
	}

	/// Return 'true' if this vector operation is "horizontal"
	/// and return the operands for the horizontal operation in LHS and RHS.  A
	/// horizontal operation performs the binary operation on successive elements
	/// of its first operand, then on successive elements of its second operand,
	/// returning the resulting values in a vector.  For example, if
	///   A = < float a0, float a1, float a2, float a3 >
	/// and
	///   B = < float b0, float b1, float b2, float b3 >
	/// then the result of doing a horizontal operation on A and B is
	///   A horizontal-op B = < a0 op a1, a2 op a3, b0 op b1, b2 op b3 >.
	/// In short, LHS and RHS are inspected to see if LHS op RHS is of the form
	/// A horizontal-op B, for some already available A and B, and if so then LHS is
	/// set to A, RHS to B, and the routine returns 'true'.
	static bool IsHorizontalBinOp(int32 hOpcode, ref SDValue lhs, ref SDValue rhs, SelectionDAG dag, X86Subtarget subtarget, bool isCommutative,
		List<int32> postShuffleMask, bool forceHorizOp)
	{
		var forceHorizOp;
		// If either operand is undef, bail out. The binop should be simplified.
		if (lhs.IsUndef || rhs.IsUndef)
			return false;
		// Look for the following pattern:
		//   A = < float a0, float a1, float a2, float a3 >
		//   B = < float b0, float b1, float b2, float b3 >
		// and
		//   LHS = VECTOR_SHUFFLE A, B, <0, 2, 4, 6>
		//   RHS = VECTOR_SHUFFLE A, B, <1, 3, 5, 7>
		// then LHS op RHS = < a0 op a1, a2 op a3, b0 op b1, b2 op b3 >
		// which is A horizontal-op B.
		let type = lhs.SimpleType;
		let numElts = type.Count;
		void GetShuffle(SDValue op, ref SDValue n0, ref SDValue n1, List<int32> shuffleMask)
		{
			var op;
			var useSubVector = false;
			if ((op.Opcode == ISD.EXTRACT_SUBVECTOR) && op[0].Type.Is256BitVector && SDPattern.IsNullConstant(op[1]))
			{
				op = op[0];
				useSubVector = true;
			}
			let srcOps = scope List<SDValue>();
			let srcMask = scope List<int32>();
			let scaledMask = scope List<int32>();
			let bc = SDPattern.PeekThroughBitcasts(op);
			if (GetTargetShuffleInputs(bc, srcOps, srcMask, dag) && !IsAnyZero(srcMask) && AllOf(srcOps, scope (op) => op.Bits == bc.Bits))
			{
				ResolveTargetShuffleInputsAndMask(srcOps, srcMask);
				if (!useSubVector && (srcOps.Count <= 2) && ScaleShuffleElements(srcMask, numElts, scaledMask))
				{
					n0 = !srcOps.IsEmpty ? srcOps[0] : SDValue();
					n1 = (srcOps.Count > 1) ? srcOps[1] : SDValue();
					shuffleMask..Clear().AddRange(scaledMask);
				}
				if (useSubVector && (srcOps.Count == 1) && ScaleShuffleElements(srcMask, 2 * numElts, scaledMask))
				{
					(n0, n1) = dag.SplitVector(srcOps[0], op);
					let mask = ((Span<int32>)scaledMask).Slice(0, numElts);
					shuffleMask..Clear().AddRange(mask);
				}
			}
		}
		// View LHS in the form
		//   LHS = VECTOR_SHUFFLE A, B, LMask
		// If LHS is not a shuffle, then pretend it is the identity shuffle:
		//   LHS = VECTOR_SHUFFLE LHS, undef, <0, 1, ..., N-1>
		// NOTE: A default initialized SDValue represents an UNDEF of type VT.
		SDValue a = default;
		SDValue b = default;
		let lMask = scope List<int32>();
		GetShuffle(lhs, ref a, ref b, lMask);
		// Likewise, view RHS in the form
		//   RHS = VECTOR_SHUFFLE C, D, RMask
		SDValue c = default;
		SDValue d = default;
		let rMask = scope List<int32>();
		GetShuffle(rhs, ref c, ref d, rMask);
		// At least one of the operands should be a vector shuffle.
		int numShuffles = (lMask.IsEmpty ? 0 : 1) + (rMask.IsEmpty ? 0 : 1);
		if (numShuffles == 0)
			return false;
		if (lMask.IsEmpty)
		{
			a = lhs;
			for (int i = 0; i != numElts; ++i)
				lMask.Add((int32)(i));
		}
		if (rMask.IsEmpty)
		{
			c = rhs;
			for (int i = 0; i != numElts; ++i)
				rMask.Add((int32)(i));
		}
		// If we have an unary mask, ensure the other op is set to null.
		if (IsUndefOrInRange(lMask, 0, numElts))
			b = SDValue();
		else if (IsUndefOrInRange(lMask, numElts, numElts * 2))
			a = SDValue();
		if (IsUndefOrInRange(rMask, 0, numElts))
			d = SDValue();
		else if (IsUndefOrInRange(rMask, numElts, numElts * 2))
			c = SDValue();
		// If A and B occur in reverse order in RHS, then canonicalize by commuting
		// RHS operands and shuffle mask.
		if (a != c)
		{
			Swap!(ref c, ref d);
			ShuffleVectorSDNode.CommuteMask(rMask);
		}
		// Check that the shuffles are both shuffling the same vectors.
		if (!((a == c) && (b == d)))
			return false;
		postShuffleMask.Clear();
		postShuffleMask.Resize(postShuffleMask.Count + (numElts), (.)(cSentinelUndef));
		// LHS and RHS are now:
		//   LHS = shuffle A, B, LMask
		//   RHS = shuffle A, B, RMask
		// Check that the masks correspond to performing a horizontal operation.
		// AVX defines horizontal add/sub to operate independently on 128-bit lanes,
		// so we just repeat the inner loop if this is a 256-bit op.
		int num128BitChunks = type.Bits / 128;
		int numEltsPer128BitChunk = numElts / num128BitChunks;
		int numEltsPer64BitChunk = numEltsPer128BitChunk / 2;
		for (int j = 0; j != numElts; j += numEltsPer128BitChunk)
		{
			for (int i = 0; i != numEltsPer128BitChunk; ++i)
			{
				// Ignore undefined components.
				let lIdx = lMask[i + j];
				let rIdx = rMask[i + j];
				if ((lIdx < 0) || (rIdx < 0) || ((a.mNode == null) && ((lIdx < numElts) || (rIdx < numElts))) || ((b.mNode == null) &&
					((lIdx >= numElts) || (rIdx >= numElts))))
					continue;
				// Check that successive odd/even elements are being operated on. If not,
				// this is not a horizontal operation.
				if (!(((rIdx & 1) == 1) && ((lIdx + 1) == rIdx)) && !(((lIdx & 1) == 1) && ((rIdx + 1) == lIdx) && isCommutative))
					return false;
				// Compute the post-shuffle mask index based on where the element
				// is stored in the HOP result, and where it needs to be moved to.
				int baseValue = lIdx & ~1;
				int index = ((baseValue % numEltsPer128BitChunk) / 2) + ((baseValue % numElts) & ~(numEltsPer128BitChunk - 1));
				// The  low half of the 128-bit result must choose from A.
				// The high half of the 128-bit result must choose from B,
				// unless B is undef. In that case, we are always choosing from A.
				if ((b.IsValid && (baseValue >= numElts)) || (!b.IsValid && (i >= numEltsPer64BitChunk)))
					index += numEltsPer64BitChunk;
				postShuffleMask[i + j] = (int32)(index);
			}
		}
		let newLHS = (a.mNode != null) ? a : b;
		// If A is 'UNDEF', use B for it.
		let newRHS = (b.mNode != null) ? b : a;
		// If B is 'UNDEF', use A for it.
		let isIdentityPostShuffle = IsSequentialOrUndefInRange(postShuffleMask, 0, numElts, 0);
		if (isIdentityPostShuffle)
			postShuffleMask.Clear();
		// Avoid 128-bit multi lane shuffles if pre-AVX2 and FP (integer will split).
		if (!isIdentityPostShuffle && !subtarget.HasAVX2 && type.IsFloatingPoint && IsMultiLaneShuffleMask(128, type.ScalarBits, postShuffleMask))
			return false;
		// If the source nodes are already used in HorizOps then always accept this.
		// Shuffle folding should merge these back together.
		bool FoundHorizUser(SDNode user) => (user.mOpcode == hOpcode) && (user.GetType(0) == type);
		forceHorizOp = forceHorizOp || (AnyOf(newLHS.mNode.Users, scope => FoundHorizUser) && AnyOf(newRHS.mNode.Users, scope => FoundHorizUser));
		// Assume a SingleSource HOP if we only shuffle one input and don't need to
		// shuffle the result.
		if (!forceHorizOp && !ShouldUseHorizontalOp((newLHS == newRHS) && ((numShuffles < 2) || !isIdentityPostShuffle), dag, subtarget))
			return false;
		lhs = dag.GetBitcast(type, newLHS);
		rhs = dag.GetBitcast(type, newRHS);
		return true;
	}

	/// Try to synthesize horizontal (f)hadd/hsub from (f)adds/subs of shuffles.
	static SDValue CombineToHorizontalAddSub(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		int32 opcode = n.mOpcode;
		let isAdd = (opcode == ISD.FADD) || (opcode == ISD.ADD) || (opcode == ISD.SADDSAT);
		let isSat = (opcode == ISD.SADDSAT) || (opcode == ISD.SSUBSAT);
		let postShuffleMask = scope List<int32>();
		bool MergableHorizOp(int32 horizOpcode) => n.HasOneUse && (n.FirstUser.mOpcode == ISD.VECTOR_SHUFFLE) &&
			((n.FirstUser[0].Opcode == horizOpcode) || (n.FirstUser[1].Opcode == horizOpcode));
		switch (opcode)
		{
		case ISD.FADD, ISD.FSUB:
			if ((subtarget.HasSSE3 && ((type == MVT.v4f32) || (type == MVT.v2f64))) || (subtarget.HasAVX && ((type == MVT.v8f32) || (type == MVT.v4f64))))
			{
				var lhs = n[0];
				var rhs = n[1];
				int32 horizOpcode = isAdd ? X86ISD.FHADD : X86ISD.FHSUB;
				if (IsHorizontalBinOp(horizOpcode, ref lhs, ref rhs, dag, subtarget, isAdd, postShuffleMask, MergableHorizOp(horizOpcode)))
				{
					var horizBinOp = dag.GetNode(horizOpcode, n, type, lhs, rhs);
					if (!postShuffleMask.IsEmpty)
						horizBinOp = dag.GetVectorShuffle(type, horizBinOp, horizBinOp, dag.GetUndef(type), postShuffleMask);
					return horizBinOp;
				}
			}
		case ISD.ADD, ISD.SUB, ISD.SADDSAT, ISD.SSUBSAT:
			if (!subtarget.HasSSSE3)
				break;
			if ((type == MVT.v8i16) || (type == MVT.v16i16) || (!isSat && ((type == MVT.v4i32) || (type == MVT.v8i32))))
			{
				var lhs = n[0];
				var rhs = n[1];
				int32 horizOpcode = isSat ? (isAdd ? X86ISD.HADDS : X86ISD.HSUBS) : (isAdd ? X86ISD.HADD : X86ISD.HSUB);
				if (IsHorizontalBinOp(horizOpcode, ref lhs, ref rhs, dag, subtarget, isAdd, postShuffleMask, MergableHorizOp(horizOpcode)))
				{
					SDValue HOpBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops) => dag.GetNode(horizOpcode, loc, ops[0].Type, ops);
					var horizBinOp = SplitOpsAndApply(dag, subtarget, SDLoc(n), type, SDValue[?](lhs, rhs), scope => HOpBuilder);
					if (!postShuffleMask.IsEmpty)
						horizBinOp = dag.GetVectorShuffle(type, horizBinOp, horizBinOp, dag.GetUndef(type), postShuffleMask);
					return horizBinOp;
				}
			}
		}
		return default;
	}

	///  Try to combine the following nodes
	///  t29: i64 = X86ISD::Wrapper TargetConstantPool:i64
	///    <i32 -2147483648[float -0.000000e+00]> 0
	///  t27: v16i32[v16f32],ch = X86ISD::VBROADCAST_LOAD
	///    <(load 4 from constant-pool)> t0, t29
	///  [t30: v16i32 = bitcast t27]
	///  t6: v16i32 = xor t7, t27[t30]
	///  t11: v16f32 = bitcast t6
	///  t21: v16f32 = X86ISD::VFMULC[X86ISD::VCFMULC] t11, t8
	///  into X86ISD::VFCMULC[X86ISD::VFMULC] if possible:
	///  t22: v16f32 = bitcast t7
	///  t23: v16f32 = X86ISD::VFCMULC[X86ISD::VFMULC] t8, t22
	///  t24: v32f16 = bitcast t23
	static SDValue CombineFMulcFCMulc(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		var lhs = n[0];
		var rhs = n[1];
		int combineOpcode = (n.mOpcode == X86ISD.VFCMULC) ? X86ISD.VFMULC : X86ISD.VFCMULC;
		bool CombineConjugation(ref SDValue r)
		{
			if (lhs.mNode.mOpcode == ISD.BITCAST)
			{
				let xor = lhs[0];
				if (xor.mNode.mOpcode == ISD.XOR)
				{
					let xorrhs = dag.ComputeKnownBits(xor[1]);
					if (xorrhs.IsConstant)
					{
						let conjugationInt32 = APInt(32, 0x80000000);
						let conjugationInt64 = APInt(64, 0x8000000080000000);
						if (((xorrhs.BitWidth == 32) && (xorrhs.Constant == conjugationInt32)) || ((xorrhs.BitWidth == 64) && (xorrhs.Constant == conjugationInt64)))
						{
							let flagsInserter = scope SDFlagInserter(dag, n);
							let i2f = dag.GetBitcast(type, lhs[0][0]);
							let fcMulC = dag.GetNode((int32)combineOpcode, n, type, rhs, i2f);
							r = dag.GetBitcast(type, fcMulC);
							return true;
						}
					}
				}
			}
			return false;
		}
		SDValue res = default;
		if (CombineConjugation(ref res))
			return res;
		Swap!(ref lhs, ref rhs);
		if (CombineConjugation(ref res))
			return res;
		return res;
	}

	///  Try to combine the following nodes:
	///  FADD(A, FMA(B, C, 0)) and FADD(A, FMUL(B, C)) to FMA(B, C, A)
	static SDValue CombineFaddCFmul(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		bool HasNoSignedZero(SDNodeFlags flags) => (dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) || flags.Has(.NoSignedZeros);
		bool IsVectorAllNegativeZero(SDValue op)
		{
			let ai = APInt(32, 0x80008000);
			let bits = dag.ComputeKnownBits(op);
			return (bits.BitWidth == 32) && bits.IsConstant && (bits.Constant == ai);
		}
		if ((n.mOpcode != ISD.FADD) || !subtarget.HasFP16 || !n.mFlags.Has(.AllowContract))
			return default;
		let type = n.GetType(0);
		if ((type != MVT.v8f16) && (type != MVT.v16f16) && (type != MVT.v32f16))
			return default;
		let lhs = n[0];
		let rhs = n[1];
		bool isConj = false;
		SDValue fAddOp1 = default;
		SDValue mulOp0 = default;
		SDValue mulOp1 = default;
		bool GetCFmulFrom(SDValue n)
		{
			if (!n.HasOneUse || (n.Opcode != ISD.BITCAST))
				return false;
			let op0 = n[0];
			int32 opcode = op0.Opcode;
			if (op0.HasOneUse && op0.mNode.mFlags.Has(.AllowContract))
			{
				if ((opcode == X86ISD.VFMULC) || (opcode == X86ISD.VFCMULC))
				{
					mulOp0 = op0[0];
					mulOp1 = op0[1];
					isConj = opcode == X86ISD.VFCMULC;
					return true;
				}
				if (((opcode == X86ISD.VFMADDC) || (opcode == X86ISD.VFCMADDC)) && ((SDPattern.IsBuildVectorAllZeros(op0.mNode[2].mNode) &&
					HasNoSignedZero(op0.mNode.mFlags)) || IsVectorAllNegativeZero(op0.mNode[2])))
				{
					mulOp0 = op0[0];
					mulOp1 = op0[1];
					isConj = opcode == X86ISD.VFCMADDC;
					return true;
				}
			}
			return false;
		}
		if (GetCFmulFrom(lhs))
			fAddOp1 = rhs;
		else if (GetCFmulFrom(rhs))
			fAddOp1 = lhs;
		else
			return default;
		let cvt = MVT.Vector(MVT.f32, type.Count / 2);
		fAddOp1 = dag.GetBitcast(cvt, fAddOp1);
		int32 newOp = isConj ? X86ISD.VFCMADDC : X86ISD.VFMADDC;
		// FIXME: How do we handle when fast math flags of FADD are different from
		// CFMUL's?
		let cFmul = dag.GetNode(newOp, n, cvt, mulOp0, mulOp1, fAddOp1, n.mFlags);
		return dag.GetBitcast(type, cFmul);
	}

	/// Do target-specific dag combines on floating-point adds/subs.
	static SDValue CombineFaddFsub(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let hOp = CombineToHorizontalAddSub(n, dag, subtarget);
		if (hOp.IsValid)
			return hOp;
		let cOp = CombineFaddCFmul(n, dag, subtarget);
		if (cOp.IsValid)
			return cOp;
		return default;
	}

	static SDValue CombineLRINTLLRINT(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		var src = n[0];
		var srcVT = src.Type;
		SDLoc loc = n;
		let tli = dag.mTLI;
		// Let legalize expand this if it isn't a legal type yet.
		if (!tli.IsTypeLegal(type))
			return default;
		if (((srcVT.Scalar == MVT.f16) && !subtarget.HasFP16) || ((srcVT.Scalar == MVT.f32) && !subtarget.HasDQI))
			return default;
		if (srcVT == MVT.v2f16)
		{
			srcVT = MVT.v4f16;
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, srcVT, src, dag.GetUndef(MVT.v2f16));
		}
		if (srcVT == MVT.v4f16)
		{
			srcVT = MVT.v8f16;
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, srcVT, src, dag.GetUndef(MVT.v4f16));
		}
		else if (srcVT == MVT.v2f32)
		{
			srcVT = MVT.v4f32;
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, srcVT, src, dag.GetUndef(MVT.v2f32));
		}
		else
			return default;
		return dag.GetNode(X86ISD.CVTP2SI, loc, type, src);
	}

	/// Attempt to fold some (truncate (srl (add/or/xor X, C1), C2)) patterns to
	/// (add/or/xor (truncate (srl X, C2)), C1'). C1' will be smaller than C1 so we
	/// are able to avoid generating code with MOVABS and large constants in certain
	/// cases.
	static SDValue Combinei64TruncSrlConstant(SDValue n, EVT type, SelectionDAG dag, SDLoc loc)
	{
		let validSrlConst = dag.GetValidShiftAmount(n);
		if (!validSrlConst.HasValue)
			return default;
		let srlConstVal = validSrlConst.Value;
		let op = n[0];
		int32 opcode = op.Opcode;
		if (((opcode != ISD.ADD) && (opcode != ISD.OR) && (opcode != ISD.XOR)) || !(op[1].mNode is ConstantSDNode))
			return default;
		let opConst = op.GetConstantOperandAPInt(1);
		if ((srlConstVal <= 32) || ((opcode == ISD.ADD) && (opConst.CountTrailingZeros() < srlConstVal)))
			return default;
		let opLhsSrl = dag.GetNode(ISD.SRL, loc, MVT.i64, op[0], n[1]);
		let trunc = dag.GetNode(ISD.TRUNCATE, loc, type, opLhsSrl);
		let newOpConstVal = opConst.LShr(srlConstVal).Trunc(type.Bits);
		let newOpConst = dag.GetConstant(newOpConstVal, loc, type);
		let newOpNode = dag.GetNode(opcode, loc, type, trunc, newOpConst);
		if (opcode == ISD.ADD)
		{
			let cleanUpVT = EVT.Integer(64 - srlConstVal);
			return dag.GetZeroExtendInReg(newOpNode, loc, cleanUpVT);
		}
		return newOpNode;
	}

	/// Attempt to pre-truncate inputs to arithmetic ops if it will simplify
	/// the codegen.
	/// e.g. TRUNC( BINOP( X, Y ) ) --> BINOP( TRUNC( X ), TRUNC( Y ) )
	/// TODO: This overlaps with the generic combiner's visitTRUNCATE. Remove
	///       anything that is guaranteed to be transformed by DAGCombiner.
	static SDValue CombineTruncatedArithmetic(SDNode n, SelectionDAG dag, X86Subtarget subtarget, SDLoc loc)
	{
		let src = n[0];
		int32 srcOpcode = src.Opcode;
		let tli = dag.mTLI;
		let type = n.GetType(0);
		let srcVT = src.Type;
		bool IsFreeTruncation(SDValue op)
		{
			int truncSizeInBits = type.ScalarBits;
			// See if this has been extended from a smaller/equal size to
			// the truncation size, allowing a truncation to combine with the extend.
			int32 opcode = op.Opcode;
			if (((opcode == ISD.ANY_EXTEND) || (opcode == ISD.SIGN_EXTEND) || (opcode == ISD.ZERO_EXTEND)) && (op[0].ScalarBits <= truncSizeInBits))
				return true;
			// See if this is a single use constant which can be constant folded.
			// NOTE: We don't peek throught bitcasts here because there is currently
			// no support for constant folding truncate+bitcast+vector_of_constants. So
			// we'll just send up with a truncate on both operands which will
			// get turned back into (truncate (binop)) causing an infinite loop.
			return SDPattern.IsBuildVectorOfConstants(op.mNode);
		}
		SDValue TruncateArithmetic(SDValue n0, SDValue n1)
		{
			let trunc0 = dag.GetNode(ISD.TRUNCATE, loc, type, n0);
			let trunc1 = dag.GetNode(ISD.TRUNCATE, loc, type, n1);
			return dag.GetNode(srcOpcode, loc, type, trunc0, trunc1);
		}
		// Don't combine if the operation has other uses.
		if (!src.HasOneUse)
			return default;
		if ((type == MVT.i32) && (srcVT == MVT.i64) && (srcOpcode == ISD.SRL))
			return Combinei64TruncSrlConstant(src, type, dag, loc);
		if (!type.IsVector)
			return default;
		// In most cases its only worth pre-truncating if we're only facing the cost
		// of one truncation.
		// i.e. if one of the inputs will constant fold or the input is repeated.
		switch (srcOpcode)
		{
		case ISD.MUL:
			if ((srcVT.Scalar == MVT.i64) && tli.IsOperationLegal(srcOpcode, type) && !tli.IsOperationLegal(srcOpcode, srcVT))
				return TruncateArithmetic(src[0], src[1]);
			fallthrough;
		case ISD.AND, ISD.XOR, ISD.OR, ISD.ADD, ISD.SUB:
			let op0 = src[0];
			let op1 = src[1];
			if (tli.IsOperationLegal(srcOpcode, type) && ((op0 == op1) || IsFreeTruncation(op0) || IsFreeTruncation(op1)))
				return TruncateArithmetic(op0, op1);
		}
		return default;
	}

	/// Try to form a MULHU or MULHS node by looking for
	/// (trunc (srl (mul ext, ext), >= 16))
	/// TODO: This is X86 specific because we want to be able to handle wide types
	/// before type legalization. But we can only do it if the vector will be
	/// legalized via widening/splitting. Type legalization can't handle promotion
	/// of a MULHU/MULHS. There isn't a way to convey this to the generic DAG
	/// combiner.
	static SDValue CombinePMULH(SDValue src, EVT type, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!subtarget.HasSSE2)
			return default;
		// Only handle vXi16 types that are at least 128-bits unless they will be
		// widened.
		if (!type.IsVector || (type.Scalar != MVT.i16))
			return default;
		// Input type should be at least vXi32.
		let inVT = src.Type;
		if (inVT.Scalar.Bits < 32)
			return default;
		// First instruction should be a right shift by 16 of a multiply.
		SDValue lhs = default;
		SDValue rhs = default;
		APInt shiftAmt = default;
		if (!SDMatch(src, m_Srl(m_Mul(m_Value(ref lhs), m_Value(ref rhs)), m_ConstInt(ref shiftAmt))))
			return default;
		if (shiftAmt.ULt(16) || shiftAmt.UGe((uint64)inVT.ScalarBits))
			return default;
		uint64 additionalShift = shiftAmt.ZExtValue - 16;
		// Count leading sign/zero bits on both inputs - if there are enough then
		// truncation back to vXi16 will be cheap - either as a pack/shuffle
		// sequence or using AVX512 truncations. If the inputs are sext/zext then the
		// truncations may actually be free by peeking through to the ext source.
		bool IsSext(SDValue v) => dag.ComputeMaxSignificantBits(v) <= 16;
		bool IsZext(SDValue v) => dag.ComputeKnownBits(v).CountMaxActiveBits <= 16;
		let isSigned = IsSext(lhs) && IsSext(rhs);
		let isUnsigned = IsZext(lhs) && IsZext(rhs);
		if (!isSigned && !isUnsigned)
			return default;
		// Check if both inputs are extensions, which will be removed by truncation.
		bool IsOpTruncateFree(SDValue op)
		{
			if ((op.Opcode == ISD.SIGN_EXTEND) || (op.Opcode == ISD.ZERO_EXTEND))
				return op[0].ScalarBits <= 16;
			return SDPattern.IsBuildVectorOfConstants(op.mNode);
		}
		let isTruncateFree = IsOpTruncateFree(lhs) && IsOpTruncateFree(rhs);
		// For AVX2+ targets, with the upper bits known zero, we can perform MULHU on
		// the (bitcasted) inputs directly, and then cheaply pack/truncate the result
		// (upper elts will be zero). Don't attempt this with just AVX512F as MULHU
		// will have to split anyway.
		int inSizeInBits = inVT.Bits;
		if (isUnsigned && !isTruncateFree && subtarget.HasInt256 && !(subtarget.HasAVX512 && !subtarget.HasBWI && type.Is256BitVector) &&
			((inSizeInBits % 16) == 0))
		{
			let bcvt = EVT.Vector(MVT.i16, inVT.Bits / 16);
			var res = dag.GetNode(ISD.MULHU, loc, bcvt, dag.GetBitcast(bcvt, lhs), dag.GetBitcast(bcvt, rhs));
			res = dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetBitcast(inVT, res));
			return dag.GetNode(ISD.SRL, loc, type, res, dag.GetShiftAmountConstant(additionalShift, type, loc));
		}
		// Truncate back to source type.
		lhs = dag.GetNode(ISD.TRUNCATE, loc, type, lhs);
		rhs = dag.GetNode(ISD.TRUNCATE, loc, type, rhs);
		int32 opc = isSigned ? ISD.MULHS : ISD.MULHU;
		let res = dag.GetNode(opc, loc, type, lhs, rhs);
		return dag.GetNode(ISD.SRL, loc, type, res, dag.GetShiftAmountConstant(additionalShift, type, loc));
	}

	/// Attempt to match PMADDUBSW, which multiplies corresponding unsigned bytes
	/// from one vector with signed bytes from another vector, adds together
	/// adjacent pairs of 16-bit products, and saturates the result before
	/// truncating to 16-bits.
	/// Which looks something like this:
	/// (i16 (ssat (add (mul (zext (even elts (i8 A))), (sext (even elts (i8 B)))),
	///                 (mul (zext (odd elts (i8 A)), (sext (odd elts (i8 B))))))))
	static SDValue DetectPMADDUBSW(SDValue inValue, EVT type, SelectionDAG dag, X86Subtarget subtarget, SDLoc loc)
	{
		if (!type.IsVector || !subtarget.HasSSSE3)
			return default;
		let numElems = type.Count;
		let scalarVT = type.Scalar;
		if ((scalarVT != MVT.i16) || (numElems < 8) || !MathExtras.IsPowerOf2((uint32)numElems))
			return default;
		let sSatVal = DetectSSatPattern(inValue, type);
		if (!sSatVal.IsValid)
			return default;
		// See if this is a signed saturation of an ADD, adding pairs of multiplies
		// from even/odd elements, from zero_extend/sign_extend operands.
		// TODO: Handle constant vectors and use knownbits/computenumsignbits?
		SDValue n00 = default;
		SDValue n01 = default;
		SDValue n10 = default;
		SDValue n11 = default;
		if (!SDMatch(sSatVal, m_Add(m_Mul(m_ZExt(m_Value(ref n00)), m_SExt(m_Value(ref n01))), m_Mul(m_ZExt(m_Value(ref n10)), m_SExt(m_Value(ref n11))))))
			return default;
		// Ensure the extend is from vXi8.
		if ((n00.Type.Scalar != MVT.i8) || (n01.Type.Scalar != MVT.i8) || (n10.Type.Scalar != MVT.i8) || (n11.Type.Scalar != MVT.i8))
			return default;
		// All inputs should be build_vectors.
		if ((n00.Opcode != ISD.BUILD_VECTOR) || (n01.Opcode != ISD.BUILD_VECTOR) || (n10.Opcode != ISD.BUILD_VECTOR) || (n11.Opcode != ISD.BUILD_VECTOR))
			return default;
		// N00/N10 are zero extended. N01/N11 are sign extended.
		// For each element, we need to ensure we have an odd element from one vector
		// multiplied by the odd element of another vector and the even element from
		// one of the same vectors being multiplied by the even element from the
		// other vector. So we need to make sure for each element i, this operator
		// is being performed:
		//  A[2 * i] * B[2 * i] + A[2 * i + 1] * B[2 * i + 1]
		SDValue zExtIn = default;
		SDValue sExtIn = default;
		for (int i = 0; i != numElems; ++i)
		{
			let n00Elt = n00[i];
			let n01Elt = n01[i];
			let n10Elt = n10[i];
			let n11Elt = n11[i];
			// TODO: Be more tolerant to undefs.
			if ((n00Elt.Opcode != ISD.EXTRACT_VECTOR_ELT) || (n01Elt.Opcode != ISD.EXTRACT_VECTOR_ELT) || (n10Elt.Opcode != ISD.EXTRACT_VECTOR_ELT) ||
				(n11Elt.Opcode != ISD.EXTRACT_VECTOR_ELT))
				return default;
			let constN00Elt = n00Elt[1].mNode as ConstantSDNode;
			let constN01Elt = n01Elt[1].mNode as ConstantSDNode;
			let constN10Elt = n10Elt[1].mNode as ConstantSDNode;
			let constN11Elt = n11Elt[1].mNode as ConstantSDNode;
			if ((constN00Elt == null) || (constN01Elt == null) || (constN10Elt == null) || (constN11Elt == null))
				return default;
			int idxN00 = (int)constN00Elt.ZExtValue;
			int idxN01 = (int)constN01Elt.ZExtValue;
			int idxN10 = (int)constN10Elt.ZExtValue;
			int idxN11 = (int)constN11Elt.ZExtValue;
			// Add is commutative so indices can be reordered.
			if (idxN00 > idxN10)
			{
				Swap!(ref idxN00, ref idxN10);
				Swap!(ref idxN01, ref idxN11);
			}
			// N0 indices be the even element. N1 indices must be the next odd element.
			if ((idxN00 != (2 * i)) || (idxN10 != ((2 * i) + 1)) || (idxN01 != (2 * i)) || (idxN11 != ((2 * i) + 1)))
				return default;
			let n00In = n00Elt[0];
			let n01In = n01Elt[0];
			let n10In = n10Elt[0];
			let n11In = n11Elt[0];
			// First time we find an input capture it.
			if (!zExtIn.IsValid)
			{
				zExtIn = n00In;
				sExtIn = n01In;
			}
			if ((zExtIn != n00In) || (sExtIn != n01In) || (zExtIn != n10In) || (sExtIn != n11In))
				return default;
		}
		void ExtractVec(ref SDValue ext)
		{
			let extVT = ext.Type;
			if (extVT.Count != (numElems * 2))
			{
				let nvt = MVT.Vector(MVT.i8, numElems * 2);
				ext = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, ext, dag.GetVectorIdxConstant(0, loc));
			}
		}
		ExtractVec(ref zExtIn);
		ExtractVec(ref sExtIn);
		SDValue PMADDBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
		{
			// Shrink by adding truncate nodes and let DAGCombine fold with the
			// sources.
			let inVT = ops[0].Type;
			let resVT = EVT.Vector(MVT.i16, inVT.Count / 2);
			return dag.GetNode(X86ISD.VPMADDUBSW, loc, resVT, ops[0], ops[1]);
		}
		return SplitOpsAndApply(dag, subtarget, loc, type, SDValue[?](zExtIn, sExtIn), scope => PMADDBuilder);
	}
}
