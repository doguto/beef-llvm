// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (masked loads and stores, gathers and scatters)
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
	static SDValue LowerADDSUBOCARRY(SDValue op, SelectionDAG dag)
	{
		let n = op.mNode;
		let type = n.GetSimpleType(0);
		int32 opc = op.Opcode;
		// Let legalize expand this if it isn't a legal type yet.
		if (!dag.mTLI.IsTypeLegal(type))
			return default;
		let vts = dag.GetVTList(type, MVT.i32);
		SDLoc loc = n;
		// Set the carry flag.
		var carry = op[2];
		let carryVT = carry.Type;
		carry = dag.GetNode(X86ISD.ADD, loc, dag.GetVTList(carryVT, MVT.i32), carry, dag.GetAllOnesConstant(loc, carryVT));
		let isAdd = (opc == ISD.UADDO_CARRY) || (opc == ISD.SADDO_CARRY);
		let sum = dag.GetNode(isAdd ? X86ISD.ADC : X86ISD.SBB, loc, vts, op[0], op[1], carry.GetValue(1));
		let isSigned = (opc == ISD.SADDO_CARRY) || (opc == ISD.SSUBO_CARRY);
		var setCC = GetSetCC(isSigned ? X86.COND_O : X86.COND_B, sum.GetValue(1), loc, dag);
		if (n.GetType(1) == MVT.i1)
			setCC = dag.GetNode(ISD.TRUNCATE, loc, MVT.i1, setCC);
		return dag.GetNode(ISD.MERGE_VALUES, loc, n.mTypes, sum, setCC);
	}

	/// Widen a vector input to a vector of NVT.  The
	/// input vector must have the same element type as NVT.
	static SDValue ExtendToType(SDValue inOp, MVT nvt, SelectionDAG dag, bool fillWithZeroes = false)
	{
		var inOp;
		// Check if InOp already has the right width.
		var inVT = inOp.SimpleType;
		if (inVT == nvt)
			return inOp;
		if (inOp.IsUndef)
			return dag.GetUndef(nvt);
		var inNumElts = inVT.Count;
		let widenNumElts = nvt.Count;
		SDLoc loc = inOp;
		if ((inOp.Opcode == ISD.CONCAT_VECTORS) && (inOp.NumOperands == 2))
		{
			let n1 = inOp[1];
			if ((SDPattern.IsBuildVectorAllZeros(n1.mNode) && fillWithZeroes) || n1.IsUndef)
			{
				inOp = inOp[0];
				inVT = inOp.SimpleType;
				inNumElts = inVT.Count;
			}
		}
		if (SDPattern.IsBuildVectorOfConstants(inOp.mNode) || SDPattern.IsBuildVectorOfConstantFPs(inOp.mNode))
		{
			let eltVT = inOp[0].Type;
			let fillVal = fillWithZeroes ? dag.GetConstant(0, loc, eltVT) : dag.GetUndef(eltVT);
			let ops = scope List<SDValue>(inOp.mNode.Operands);
			ops.Resize(widenNumElts, fillVal);
			return dag.GetBuildVector(nvt, loc, ops);
		}
		let fillVal = fillWithZeroes ? dag.GetConstant(0, loc, nvt) : dag.GetUndef(nvt);
		return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, nvt, fillVal, inOp, dag.GetVectorIdxConstant(0, loc));
	}

	static SDValue LowerMSCATTER(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let n = (MaskedScatterSDNode)op.mNode;
		var src = n.Val;
		var type = src.SimpleType;
		SDLoc loc = op;
		let scale = n.Scale;
		var index = n.Index;
		var mask = n.Mask;
		let chain = n.Chain;
		let basePtr = n.BasePtr;
		if ((type == MVT.v2f32) || (type == MVT.v2i32))
		{
			// If the index is v2i64 and we have VLX we can use xmm for data and index.
			if ((index.Type == MVT.v2i64) && subtarget.HasVLX)
			{
				let tli = dag.mTLI;
				let wideVT = tli.GetTypeToTransformTo(type);
				src = dag.GetNode(ISD.CONCAT_VECTORS, loc, wideVT, src, dag.GetUndef(type));
				let vts = dag.GetVTList(MVT.Other);
				SDValue[?] ops = .(chain, src, mask, basePtr, index, scale);
				return dag.GetMemIntrinsicNode(X86ISD.MSCATTER, loc, vts, ops, n.mMemoryVT, n.mMMO);
			}
			return default;
		}
		var indexVT = index.SimpleType;
		// If the index is v2i32, we're being called by type legalization and we
		// should just let the default handling take care of it.
		if (indexVT == MVT.v2i32)
			return default;
		// If we don't have VLX and neither the passthru or index is 512-bits, we
		// need to widen until one is.
		if (!subtarget.HasVLX && !type.Is512BitVector && !index.SimpleType.Is512BitVector)
		{
			// Determine how much we need to widen by to get a 512-bit type.
			int factor = (int)Math.Min(512 / (int)type.Bits, 512 / (int)indexVT.Bits);
			int numElts = type.Count * factor;
			type = MVT.Vector(type.Scalar, numElts);
			indexVT = MVT.Vector(indexVT.Scalar, numElts);
			let maskVT = MVT.Vector(MVT.i1, numElts);
			src = ExtendToType(src, type, dag);
			index = ExtendToType(index, indexVT, dag);
			mask = ExtendToType(mask, maskVT, dag, true);
		}
		let vts = dag.GetVTList(MVT.Other);
		SDValue[?] ops = .(chain, src, mask, basePtr, index, scale);
		return dag.GetMemIntrinsicNode(X86ISD.MSCATTER, loc, vts, ops, n.mMemoryVT, n.mMMO);
	}

	static SDValue LowerMLOAD(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let n = (MaskedLoadSDNode)op.mNode;
		let type = op.SimpleType;
		let scalarVT = type.Scalar;
		var mask = n.Mask;
		let maskVT = mask.SimpleType;
		var passThru = n.PassThru;
		SDLoc loc = op;
		// Handle AVX masked loads which don't support passthru other than 0.
		if (maskVT.Scalar != MVT.i1)
		{
			// We also allow undef in the isel pattern.
			if (passThru.IsUndef || SDPattern.IsBuildVectorAllZeros(passThru.mNode))
				return op;
			let newLoad = dag.GetMaskedLoad(type, loc, n.Chain, n.BasePtr, n.Offset, mask, GetZeroVector(type, subtarget, dag, loc), n.mMemoryVT, n.mMMO,
				n.AddressingMode, n.ExtensionType, n.IsExpandingLoad);
			// Emit a blend.
			let select = dag.GetNode(ISD.VSELECT, loc, type, mask, newLoad, passThru);
			return dag.GetMergeValues(SDValue[?](select, newLoad.GetValue(1)), loc);
		}
		// This operation is legal for targets with VLX, but without
		// VLX the vector should be widened to 512 bit
		int numEltsInWideVec = 512 / type.ScalarBits;
		let wideDataVT = MVT.Vector(scalarVT, numEltsInWideVec);
		passThru = ExtendToType(passThru, wideDataVT, dag);
		// Mask element has to be i1.
		let wideMaskVT = MVT.Vector(MVT.i1, numEltsInWideVec);
		mask = ExtendToType(mask, wideMaskVT, dag, true);
		let newLoad = dag.GetMaskedLoad(wideDataVT, loc, n.Chain, n.BasePtr, n.Offset, mask, passThru, n.mMemoryVT, n.mMMO, n.AddressingMode, n.ExtensionType,
			n.IsExpandingLoad);
		let extract = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, newLoad.GetValue(0), dag.GetVectorIdxConstant(0, loc));
		SDValue[?] retOps = .(extract, newLoad.GetValue(1));
		return dag.GetMergeValues(retOps, loc);
	}

	static SDValue LowerMSTORE(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let n = (MaskedStoreSDNode)op.mNode;
		var dataToStore = n.Val;
		let type = dataToStore.SimpleType;
		let scalarVT = type.Scalar;
		var mask = n.Mask;
		SDLoc loc = op;
		// This operation is legal for targets with VLX, but without
		// VLX the vector should be widened to 512 bit
		int numEltsInWideVec = 512 / type.ScalarBits;
		let wideDataVT = MVT.Vector(scalarVT, numEltsInWideVec);
		// Mask element has to be i1.
		let wideMaskVT = MVT.Vector(MVT.i1, numEltsInWideVec);
		dataToStore = ExtendToType(dataToStore, wideDataVT, dag);
		mask = ExtendToType(mask, wideMaskVT, dag, true);
		return dag.GetMaskedStore(n.Chain, loc, dataToStore, n.BasePtr, n.Offset, mask, n.mMemoryVT, n.mMMO, n.AddressingMode, n.IsTruncatingStore,
			n.IsCompressingStore);
	}

	static SDValue LowerMGATHER(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let n = (MaskedGatherSDNode)op.mNode;
		SDLoc loc = op;
		var type = op.SimpleType;
		var index = n.Index;
		var mask = n.Mask;
		var passThru = n.PassThru;
		var indexVT = index.SimpleType;
		// If the index is v2i32, we're being called by type legalization.
		if (indexVT == MVT.v2i32)
			return default;
		// If we don't have VLX and neither the passthru or index is 512-bits, we
		// need to widen until one is.
		let origVT = type;
		if (subtarget.HasAVX512 && !subtarget.HasVLX && !type.Is512BitVector && !indexVT.Is512BitVector)
		{
			// Determine how much we need to widen by to get a 512-bit type.
			int factor = (int)Math.Min(512 / (int)type.Bits, 512 / (int)indexVT.Bits);
			int numElts = type.Count * factor;
			type = MVT.Vector(type.Scalar, numElts);
			indexVT = MVT.Vector(indexVT.Scalar, numElts);
			let maskVT = MVT.Vector(MVT.i1, numElts);
			passThru = ExtendToType(passThru, type, dag);
			index = ExtendToType(index, indexVT, dag);
			mask = ExtendToType(mask, maskVT, dag, true);
		}
		// Break dependency on the data register.
		if (passThru.IsUndef)
			passThru = GetZeroVector(type, subtarget, dag, loc);
		SDValue[?] ops = .(n.Chain, passThru, mask, n.BasePtr, index, n.Scale);
		let newGather = dag.GetMemIntrinsicNode(X86ISD.MGATHER, loc, dag.GetVTList(type, MVT.Other), ops, n.mMemoryVT, n.mMMO);
		let extract = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, origVT, newGather, dag.GetVectorIdxConstant(0, loc));
		return dag.GetMergeValues(SDValue[?](extract, newGather.GetValue(1)), loc);
	}

	static SDValue LowerADDRSPACECAST(SDValue op, SelectionDAG dag)
	{
		var op;
		SDLoc loc = op;
		let src = op[0];
		let dstVT = op.SimpleType;
		let n = (AddrSpaceCastSDNode)op.mNode;
		let srcAS = n.mSrcAddressSpace;
		if ((srcAS == X86AS.PTR32_UPTR) && (dstVT == MVT.i64))
			op = dag.GetNode(ISD.ZERO_EXTEND, loc, dstVT, src);
		else if (dstVT == MVT.i64)
			op = dag.GetNode(ISD.SIGN_EXTEND, loc, dstVT, src);
		else if (dstVT == MVT.i32)
			op = dag.GetNode(ISD.TRUNCATE, loc, dstVT, src);
		else
			Runtime.FatalError("Bad address space in addrspacecast");
		return op;
	}

	SDValue LowerGCTRANSITION(SDValue op, SelectionDAG dag)
	{
		// TODO: Eventually, the lowering of these nodes should be informed by or
		// deferred to the GC strategy for the function in which they appear. For
		// now, however, they must be lowered to something. Since they are logically
		// no-ops in the case of a null GC strategy (or a GC strategy which does not
		// require special handling for these nodes), lower them as literal NOOPs for
		// the time being.
		let ops = scope List<SDValue>();
		ops.Add(op[0]);
		if (op.mNode.GluedNode != null)
			ops.Add(op.mNode[op.mNode.NumOperands - 1]);
		let vts = dag.GetVTList(MVT.Other, MVT.Glue);
		return SDValue(dag.GetMachineNode(X86.NOOP, op, vts, ops), 0);
	}

	/// Custom split CVTPS2PH with wide types.
	static SDValue LowerCVTPS2PH(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.Type;
		SDValue lo = default;
		SDValue hi = default;
		(lo, hi) = dag.SplitVectorOperand(op.mNode, 0);
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = dag.GetSplitDestVTs(type);
		let rc = op[1];
		lo = dag.GetNode(X86ISD.CVTPS2PH, loc, loVT, lo, rc);
		hi = dag.GetNode(X86ISD.CVTPS2PH, loc, hiVT, hi, rc);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
	}

	static SDValue LowerPREFETCH(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		int isData = (int)op.GetConstantOperand(4);
		// We don't support non-data prefetch without PREFETCHI.
		// Just preserve the chain.
		if ((isData == 0) && !subtarget.HasPREFETCHI)
			return op[0];
		return op;
	}

	static SDValue LowerFCanonicalize(SDValue op, SelectionDAG dag)
	{
		let n = op.mNode;
		let operand = n[0];
		let type = operand.Type;
		SDLoc loc = n;
		let one = dag.GetConstantFP(1.0, loc, type);
		// TODO: Fix Crash for bf16 when generating strict_fmul as it
		// leads to a error : SoftPromoteHalfResult #0: t11: bf16,ch = strict_fmul t0,
		// ConstantFP:bf16<APFloat(16256)>, t5 LLVM ERROR: Do not know how to soft
		// promote this operator's result!
		let chain = dag.EntryNode;
		let strictFmul = dag.GetNode(ISD.STRICT_FMUL, loc, EVT[?](type, MVT.Other), SDValue[?](chain, operand, one));
		return strictFmul;
	}
}
