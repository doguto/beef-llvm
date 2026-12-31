// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	bool RefineUniformBase(ref SDValue basePtr, ref SDValue index, bool indexIsScaled, SelectionDAG dag, SDLoc loc)
	{
		// Only perform the transformation when existing operands can be reused.
		if (indexIsScaled)
			return false;
		if (!SDPattern.IsNullConstant(basePtr) && !index.HasOneUse)
			return false;
		let type = basePtr.Type;
		let splatVal = dag.GetSplatValue(index);
		if (splatVal.IsValid && !SDPattern.IsNullConstant(splatVal) && (splatVal.Type == type))
		{
			basePtr = dag.GetNode(ISD.ADD, loc, type, basePtr, splatVal);
			index = dag.GetSplat(index.Type, loc, dag.GetConstant(0, loc, type));
			return true;
		}
		if (index.Opcode != ISD.ADD)
			return false;
		let splatVal = dag.GetSplatValue(index[0]);
		if (splatVal.IsValid && (splatVal.Type == type))
		{
			basePtr = dag.GetNode(ISD.ADD, loc, type, basePtr, splatVal);
			index = index[1];
			return true;
		}
		let splatVal = dag.GetSplatValue(index[1]);
		if (splatVal.IsValid && (splatVal.Type == type))
		{
			basePtr = dag.GetNode(ISD.ADD, loc, type, basePtr, splatVal);
			index = index[0];
			return true;
		}
		return false;
	}

	/// Fold sext/zext of index into index type.
	bool RefineIndexType(ref SDValue index, ref MemIndexType indexType, EVT dataVT, SelectionDAG dag)
	{
		let tli = dag.mTLI;
		// It's always safe to look through zero extends.
		if (index.Opcode == ISD.ZERO_EXTEND)
		{
			if (tli.ShouldRemoveExtendFromGSIndex(index, dataVT))
			{
				indexType = MemIndexType.UnsignedScaled;
				index = index[0];
				return true;
			}
			if ((indexType == .SignedScaled))
			{
				indexType = MemIndexType.UnsignedScaled;
				return true;
			}
		}
		// It's only safe to look through sign extends when Index is signed.
		if ((index.Opcode == ISD.SIGN_EXTEND) && (indexType == .SignedScaled) && tli.ShouldRemoveExtendFromGSIndex(index, dataVT))
		{
			index = index[0];
			return true;
		}
		return false;
	}

	SDValue VisitVPSCATTER(SDNode n)
	{
		let msc = (VPGatherScatterSDNode)n;
		let mask = msc.Mask;
		let chain = msc.Chain;
		var index = msc.Index;
		let scale = msc.Scale;
		let storeVal = msc.Val;
		var basePtr = msc.BasePtr;
		let vl = msc.VectorLength;
		var indexType = msc.IndexType;
		SDLoc loc = n;
		// Zap scatters with a zero mask.
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return chain;
		if (RefineUniformBase(ref basePtr, ref index, msc.IsIndexScaled, mDAG, loc))
		{
			SDValue[?] ops = .(chain, storeVal, basePtr, index, scale, mask, vl);
			return mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), msc.mMemoryVT, loc, ops, msc.mMMO, indexType);
		}
		if (RefineIndexType(ref index, ref indexType, storeVal.Type, mDAG))
		{
			SDValue[?] ops = .(chain, storeVal, basePtr, index, scale, mask, vl);
			return mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), msc.mMemoryVT, loc, ops, msc.mMMO, indexType);
		}
		return default;
	}

	SDValue VisitMSCATTER(SDNode n)
	{
		let msc = (MaskedScatterSDNode)n;
		let mask = msc.Mask;
		let chain = msc.Chain;
		var index = msc.Index;
		let scale = msc.Scale;
		let storeVal = msc.Val;
		var basePtr = msc.BasePtr;
		var indexType = msc.IndexType;
		SDLoc loc = n;
		// Zap scatters with a zero mask.
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return chain;
		if (RefineUniformBase(ref basePtr, ref index, msc.IsIndexScaled, mDAG, loc))
		{
			SDValue[?] ops = .(chain, storeVal, mask, basePtr, index, scale);
			return mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), msc.mMemoryVT, loc, ops, msc.mMMO, indexType, msc.IsTruncatingStore);
		}
		if (RefineIndexType(ref index, ref indexType, storeVal.Type, mDAG))
		{
			SDValue[?] ops = .(chain, storeVal, mask, basePtr, index, scale);
			return mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), msc.mMemoryVT, loc, ops, msc.mMMO, indexType, msc.IsTruncatingStore);
		}
		return default;
	}

	SDValue VisitMSTORE(SDNode n)
	{
		let mst = (MaskedStoreSDNode)n;
		let mask = mst.Mask;
		var chain = mst.Chain;
		var value = mst.Val;
		let ptr = mst.BasePtr;
		// Zap masked stores with a zero mask.
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return chain;
		// Remove a masked store if base pointers and masks are equal.
		if (let mst1 = chain.mNode as MaskedStoreSDNode)
		{
			if (mst.IsUnindexed && mst.IsSimple && mst1.IsUnindexed && mst1.IsSimple && (mst1.BasePtr == ptr) && !mst.BasePtr.IsUndef && (((mask == mst1.Mask) &&
				(mst.mMemoryVT.StoreSize == mst1.mMemoryVT.StoreSize)) || SDPattern.IsConstantSplatVectorAllOnes(mask.mNode)) &&
				(mst1.mMemoryVT.StoreSize <= mst.mMemoryVT.StoreSize))
			{
				CombineTo(mst1, mst1.Chain);
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		// If this is a masked load with an all ones mask, we can use a unmasked load.
		// FIXME: Can we do this for indexed, compressing, or truncating stores?
		if (SDPattern.IsConstantSplatVectorAllOnes(mask.mNode) && mst.IsUnindexed && !mst.IsCompressingStore && !mst.IsTruncatingStore)
			return mDAG.GetStore(mst.Chain, n, mst.Val, mst.BasePtr, mst.PointerInfo, mst.BaseAlign, mst.mMMO.mFlags, mst.AAInfo);
		// Try transforming N to an indexed store.
		if (CombineToPreIndexedLoadStore(n) || CombineToPostIndexedLoadStore(n))
			return SDValue(n, 0);
		if (mst.IsTruncatingStore && mst.IsUnindexed && value.Type.IsInteger && (!(value.mNode is ConstantSDNode) || !(((ConstantSDNode)value.mNode).IsOpaque)))
		{
			let truncDemandedBits = APInt.LowBitsSet(value.ScalarBits, mst.mMemoryVT.ScalarBits);
			// See if we can simplify the operation with
			// SimplifyDemandedBits, which only works if the value has a single use.
			if (SimplifyDemandedBits(value, truncDemandedBits))
			{
				// Re-visit the store if anything changed and the store hasn't been merged
				// with another node (N is deleted) SimplifyDemandedBits will add Value's
				// node back to the worklist if necessary, but we also need to re-visit
				// the Store node itself.
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		// If this is a TRUNC followed by a masked store, fold this into a masked
		// truncating store.  We can do this even if this is already a masked
		// truncstore.
		// TODO: Try combine to masked compress store if possiable.
		if ((value.Opcode == ISD.TRUNCATE) && value.mNode.HasOneUse && mst.IsUnindexed && !mst.IsCompressingStore &&
			mTLI.CanCombineTruncStore(value[0].Type, mst.mMemoryVT, mLegalOperations))
		{
			let mask = mTLI.PromoteTargetBoolean(mDAG, mst.Mask, value[0].Type);
			return mDAG.GetMaskedStore(chain, n, value[0], ptr, mst.Offset, mask, mst.mMemoryVT, mst.mMMO, mst.AddressingMode, true);
		}
		return default;
	}

	SDValue VisitVPSTRIDEDSTORE(SDNode n)
	{
		let sst = (VPLoadStoreSDNode)n;
		let eltVT = sst.Val.Type.Scalar;
		// Combine strided stores with unit-stride to a regular VP store.
		let cStride = sst.Stride.mNode as ConstantSDNode;
		if ((cStride != null) && (cStride.ZExtValue == (uint64)eltVT.StoreSize))
		{
			return mDAG.GetStoreVP(sst.Chain, n, sst.Val, sst.BasePtr, sst.Offset, sst.Mask, sst.VectorLength, sst.mMemoryVT, sst.mMMO,
				sst.AddressingMode, sst.IsTruncatingStore, sst.IsCompressingStore);
		}
		return default;
	}

	SDValue VisitVECTORCOMPRESS(SDNode n)
	{
		SDLoc loc = n;
		let vec = n[0];
		let mask = n[1];
		let passthru = n[2];
		let vecVT = vec.Type;
		let hasPassthru = !passthru.IsUndef;
		APInt splatVal = default;
		if (SDPattern.IsConstantSplatVector(mask.mNode, out splatVal))
			return mTLI.IsConstTrueVal(mask) ? vec : passthru;
		if (vec.IsUndef || mask.IsUndef)
			return passthru;
		// No need for potentially expensive compress if the mask is constant.
		if (SDPattern.IsBuildVectorOfConstants(mask.mNode))
		{
			let ops = scope List<SDValue>();
			let scalarVT = vecVT.Scalar;
			int numSelected = 0;
			let numElmts = vecVT.Count;
			for (int i = 0; i < numElmts; i++)
			{
				let maskI = mask[i];
				// We treat undef mask entries as "false".
				if (maskI.IsUndef)
					continue;
				if (mTLI.IsConstTrueVal(maskI))
				{
					let vecI = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, scalarVT, vec, mDAG.GetVectorIdxConstant((uint64)i, loc));
					ops.Add(vecI);
					numSelected++;
				}
			}
			for (var rest = numSelected; rest < numElmts; rest++)
			{
				let val = hasPassthru ? mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, scalarVT, passthru, mDAG.GetVectorIdxConstant((uint64)rest, loc)) :
					mDAG.GetUndef(scalarVT);
				ops.Add(val);
			}
			return mDAG.GetBuildVector(vecVT, loc, ops);
		}
		return default;
	}

	SDValue VisitVPGATHER(SDNode n)
	{
		let mgt = (VPGatherScatterSDNode)n;
		let mask = mgt.Mask;
		let chain = mgt.Chain;
		var index = mgt.Index;
		let scale = mgt.Scale;
		var basePtr = mgt.BasePtr;
		let vl = mgt.VectorLength;
		var indexType = mgt.IndexType;
		SDLoc loc = n;
		if (RefineUniformBase(ref basePtr, ref index, mgt.IsIndexScaled, mDAG, loc))
		{
			SDValue[?] ops = .(chain, basePtr, index, scale, mask, vl);
			return mDAG.GetGatherVP(mDAG.GetVTList(n.GetType(0), MVT.Other), mgt.mMemoryVT, loc, ops, mgt.mMMO, indexType);
		}
		if (RefineIndexType(ref index, ref indexType, n.GetType(0), mDAG))
		{
			SDValue[?] ops = .(chain, basePtr, index, scale, mask, vl);
			return mDAG.GetGatherVP(mDAG.GetVTList(n.GetType(0), MVT.Other), mgt.mMemoryVT, loc, ops, mgt.mMMO, indexType);
		}
		return default;
	}

	SDValue VisitMGATHER(SDNode n)
	{
		let mgt = (MaskedGatherSDNode)n;
		let mask = mgt.Mask;
		let chain = mgt.Chain;
		var index = mgt.Index;
		let scale = mgt.Scale;
		let passThru = mgt.PassThru;
		var basePtr = mgt.BasePtr;
		var indexType = mgt.IndexType;
		SDLoc loc = n;
		// Zap gathers with a zero mask.
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return CombineTo(n, passThru, mgt.Chain);
		if (RefineUniformBase(ref basePtr, ref index, mgt.IsIndexScaled, mDAG, loc))
		{
			SDValue[?] ops = .(chain, passThru, mask, basePtr, index, scale);
			return mDAG.GetMaskedGather(mDAG.GetVTList(n.GetType(0), MVT.Other), mgt.mMemoryVT, loc, ops, mgt.mMMO, indexType, mgt.ExtensionType);
		}
		if (RefineIndexType(ref index, ref indexType, n.GetType(0), mDAG))
		{
			SDValue[?] ops = .(chain, passThru, mask, basePtr, index, scale);
			return mDAG.GetMaskedGather(mDAG.GetVTList(n.GetType(0), MVT.Other), mgt.mMemoryVT, loc, ops, mgt.mMMO, indexType, mgt.ExtensionType);
		}
		return default;
	}

	SDValue VisitMLOAD(SDNode n)
	{
		let mld = (MaskedLoadSDNode)n;
		let mask = mld.Mask;
		// Zap masked loads with a zero mask.
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return CombineTo(n, mld.PassThru, mld.Chain);
		// If this is a masked load with an all ones mask, we can use a unmasked load.
		// FIXME: Can we do this for indexed, expanding, or extending loads?
		if (SDPattern.IsConstantSplatVectorAllOnes(mask.mNode) && mld.IsUnindexed && !mld.IsExpandingLoad && (mld.ExtensionType == LoadExtType.NonExtLoad))
		{
			let newLd = mDAG.GetLoad(n.GetType(0), n, mld.Chain, mld.BasePtr, mld.PointerInfo, mld.BaseAlign, mld.mMMO.mFlags, mld.AAInfo, mld.Ranges);
			return CombineTo(n, newLd, newLd.GetValue(1));
		}
		// Try transforming N to an indexed load.
		if (CombineToPreIndexedLoadStore(n) || CombineToPostIndexedLoadStore(n))
			return SDValue(n, 0);
		return default;
	}

	SDValue VisitMHISTOGRAM(SDNode n)
	{
		let hg = (MaskedHistogramSDNode)n;
		let chain = hg.Chain;
		let inc = hg.Inc;
		let mask = hg.Mask;
		var basePtr = hg.BasePtr;
		var index = hg.Index;
		SDLoc loc = hg;
		let memVT = hg.mMemoryVT;
		let dataVT = index.Type;
		let mmo = hg.mMMO;
		var indexType = hg.IndexType;
		if (SDPattern.IsConstantSplatVectorAllZeros(mask.mNode))
			return chain;
		if (RefineUniformBase(ref basePtr, ref index, hg.IsIndexScaled, mDAG, loc) || RefineIndexType(ref index, ref indexType, dataVT, mDAG))
		{
			SDValue[?] ops = .(chain, inc, mask, basePtr, index, hg.Scale, hg.IntID);
			return mDAG.GetMaskedHistogram(mDAG.GetVTList(MVT.Other), memVT, loc, ops, mmo, indexType);
		}
		return default;
	}

	SDValue VisitPARTIALREDUCEMLA(SDNode n)
	{
		let res = FoldPartialReduceMLAMulOp(n);
		if (res.IsValid)
			return res;
		let res = FoldPartialReduceAdd(n);
		if (res.IsValid)
			return res;
		return default;
	}

	/// partial_reduce_*mla(acc, mul(*ext(a), *ext(b)), splat(1))
	/// -> partial_reduce_*mla(acc, a, b)
	/// partial_reduce_*mla(acc, mul(*ext(x), splat(C)), splat(1))
	/// -> partial_reduce_*mla(acc, x, splat(C))
	/// partial_reduce_*mla(acc, sel(p, mul(*ext(a), *ext(b)), splat(0)), splat(1))
	/// -> partial_reduce_*mla(acc, sel(p, a, splat(0)), b)
	/// partial_reduce_*mla(acc, sel(p, mul(*ext(a), splat(C)), splat(0)), splat(1))
	/// -> partial_reduce_*mla(acc, sel(p, a, splat(0)), splat(C))
	SDValue FoldPartialReduceMLAMulOp(SDNode n)
	{
		SDLoc loc = n;
		let context = mDAG.mContext;
		let acc = n[0];
		var op1 = n[1];
		let op2 = n[2];
		int32 opc = op1.mNode.mOpcode;
		// Handle predication by moving the SELECT into the operand of the MUL.
		SDValue pred = default;
		if ((opc == ISD.VSELECT) && (SDPattern.IsZeroOrZeroSplat(op1.mNode[2]) || SDPattern.IsZeroOrZeroSplatFP(op1.mNode[2])))
		{
			pred = op1.mNode[0];
			op1 = op1.mNode[1];
			opc = op1.mNode.mOpcode;
		}
		if ((opc != ISD.MUL) && (opc != ISD.FMUL) && (opc != ISD.SHL))
			return default;
		let lhs = op1.mNode[0];
		var rhs = op1.mNode[1];
		// Try to treat (shl %a, %c) as (mul %a, (1 << %c)) for constant %c.
		if (opc == ISD.SHL)
		{
			APInt c = default;
			if (!SDPattern.IsConstantSplatVector(rhs.mNode, out c))
				return default;
			rhs = mDAG.GetSplatVector(rhs.Type, loc, mDAG.GetConstant(APInt(c.Width, 1).Shl(c), loc, rhs.Type.Scalar));
			opc = ISD.MUL;
		}
		if (!((opc == ISD.MUL) && SDPattern.IsOneOrOneSplat(op2)) && !((opc == ISD.FMUL) && SDPattern.IsOneOrOneSplatFP(op2)))
			return default;
		bool IsIntOrFPExtOpcode(int32 opcode) => SDPattern.IsExtOpcode(opcode) || (opcode == ISD.FP_EXTEND);
		int32 lhsOpcode = lhs.mNode.mOpcode;
		if (!IsIntOrFPExtOpcode(lhsOpcode))
			return default;
		var lhsExtOp = lhs.mNode[0];
		let lhsExtOpVT = lhsExtOp.Type;
		// When Pred is non-zero, set Op = select(Pred, Op, splat(0)) and freeze
		// OtherOp to keep the same semantics when moving the selects into the MUL
		// operands.
		void ApplyPredicate(ref SDValue op, ref SDValue otherOp)
		{
			if (pred.IsValid)
			{
				let opVT = op.Type;
				let zero = opVT.IsFloatingPoint ? mDAG.GetConstantFP(0.0, loc, opVT) : mDAG.GetConstant(0, loc, opVT);
				op = mDAG.GetSelect(loc, opVT, pred, op, zero);
				otherOp = mDAG.GetFreeze(otherOp);
			}
		}
		// partial_reduce_*mla(acc, mul(ext(x), splat(C)), splat(1))
		// -> partial_reduce_*mla(acc, x, C)
		APInt c = default;
		if (SDPattern.IsConstantSplatVector(rhs.mNode, out c))
		{
			// TODO: Make use of partial_reduce_sumla here
			let cTrunc = c.Trunc(lhsExtOpVT.ScalarBits);
			int lhsBits = lhs.Type.ScalarBits;
			if (((lhsOpcode != ISD.ZERO_EXTEND) || (cTrunc.ZExt(lhsBits) != c)) && ((lhsOpcode != ISD.SIGN_EXTEND) || (cTrunc.SExt(lhsBits) != c)))
				return default;
			int32 newOpcode = (lhsOpcode == ISD.SIGN_EXTEND) ? ISD.PARTIAL_REDUCE_SMLA : ISD.PARTIAL_REDUCE_UMLA;
			// Only perform these combines if the target supports folding
			// the extends into the operation.
			if (!mTLI.IsPartialReduceMLALegalOrCustom(newOpcode, mTLI.GetTypeToTransformTo(n.GetType(0)), mTLI.GetTypeToTransformTo(lhsExtOpVT)))
				return default;
			var c = mDAG.GetConstant(cTrunc, loc, lhsExtOpVT);
			ApplyPredicate(ref c, ref lhsExtOp);
			return mDAG.GetNode(newOpcode, loc, n.GetType(0), acc, lhsExtOp, c);
		}
		int32 rhsOpcode = rhs.mNode.mOpcode;
		if (!IsIntOrFPExtOpcode(rhsOpcode))
			return default;
		var rhsExtOp = rhs.mNode[0];
		if (lhsExtOpVT != rhsExtOp.Type)
			return default;
		int32 newOpc = 0;
		if ((lhsOpcode == ISD.SIGN_EXTEND) && (rhsOpcode == ISD.SIGN_EXTEND))
			newOpc = ISD.PARTIAL_REDUCE_SMLA;
		else if ((lhsOpcode == ISD.ZERO_EXTEND) && (rhsOpcode == ISD.ZERO_EXTEND))
			newOpc = ISD.PARTIAL_REDUCE_UMLA;
		else if ((lhsOpcode == ISD.SIGN_EXTEND) && (rhsOpcode == ISD.ZERO_EXTEND))
			newOpc = ISD.PARTIAL_REDUCE_SUMLA;
		else if ((lhsOpcode == ISD.ZERO_EXTEND) && (rhsOpcode == ISD.SIGN_EXTEND))
		{
			newOpc = ISD.PARTIAL_REDUCE_SUMLA;
			Swap!(lhsExtOp, rhsExtOp);
		}
		else if ((lhsOpcode == ISD.FP_EXTEND) && (rhsOpcode == ISD.FP_EXTEND))
			newOpc = ISD.PARTIAL_REDUCE_FMLA;
		else
			return default;
		// For a 2-stage extend the signedness of both of the extends must match
		// If the mul has the same type, there is no outer extend, and thus we
		// can simply use the inner extends to pick the result node.
		// TODO: extend to handle nonneg zext as sext
		let accElemVT = acc.Type.Scalar;
		if ((op1.Type.Scalar != accElemVT) && (newOpc != n.mOpcode))
			return default;
		// Only perform these combines if the target supports folding
		// the extends into the operation.
		if (!mTLI.IsPartialReduceMLALegalOrCustom(newOpc, mTLI.GetTypeToTransformTo(n.GetType(0)), mTLI.GetTypeToTransformTo(lhsExtOpVT)))
			return default;
		ApplyPredicate(ref rhsExtOp, ref lhsExtOp);
		return mDAG.GetNode(newOpc, loc, n.GetType(0), acc, lhsExtOp, rhsExtOp);
	}

	/// partial.reduce.*mla(acc, *ext(op), splat(1))
	/// -> partial.reduce.*mla(acc, op, splat(trunc(1)))
	/// partial.reduce.sumla(acc, sext(op), splat(1))
	/// -> partial.reduce.smla(acc, op, splat(trunc(1)))
	/// partial.reduce.*mla(acc, sel(p, *ext(op), splat(0)), splat(1))
	/// -> partial.reduce.*mla(acc, sel(p, op, splat(0)), splat(trunc(1)))
	SDValue FoldPartialReduceAdd(SDNode n)
	{
		SDLoc loc = n;
		let acc = n[0];
		var op1 = n[1];
		let op2 = n[2];
		if (!SDPattern.IsOneOrOneSplat(op2) && !SDPattern.IsOneOrOneSplatFP(op2))
			return default;
		SDValue pred = default;
		int32 op1Opcode = op1.Opcode;
		if ((op1Opcode == ISD.VSELECT) && (SDPattern.IsZeroOrZeroSplat(op1.mNode[2]) || SDPattern.IsZeroOrZeroSplatFP(op1.mNode[2])))
		{
			pred = op1.mNode[0];
			op1 = op1.mNode[1];
			op1Opcode = op1.mNode.mOpcode;
		}
		if (!SDPattern.IsExtOpcode(op1Opcode) && (op1Opcode != ISD.FP_EXTEND))
			return default;
		let op1IsSigned = (op1Opcode == ISD.SIGN_EXTEND) || (op1Opcode == ISD.FP_EXTEND);
		let nodeIsSigned = n.mOpcode != ISD.PARTIAL_REDUCE_UMLA;
		let accElemVT = acc.Type.Scalar;
		if ((op1IsSigned != nodeIsSigned) && (op1.Type.Scalar != accElemVT))
			return default;
		int32 newOpcode = (n.mOpcode == ISD.PARTIAL_REDUCE_FMLA) ? ISD.PARTIAL_REDUCE_FMLA : (op1IsSigned ? ISD.PARTIAL_REDUCE_SMLA : ISD.PARTIAL_REDUCE_UMLA);
		let unextOp1 = op1[0];
		let unextOp1VT = unextOp1.Type;
		let context = mDAG.mContext;
		if (!mTLI.IsPartialReduceMLALegalOrCustom(newOpcode, mTLI.GetTypeToTransformTo(n.GetType(0)), mTLI.GetTypeToTransformTo(unextOp1VT)))
			return default;
		var constant = (n.mOpcode == ISD.PARTIAL_REDUCE_FMLA) ? mDAG.GetConstantFP(1, loc, unextOp1VT) : mDAG.GetConstant(1, loc, unextOp1VT);
		if (pred.IsValid)
		{
			let zero = (n.mOpcode == ISD.PARTIAL_REDUCE_FMLA) ? mDAG.GetConstantFP(0, loc, unextOp1VT) : mDAG.GetConstant(0, loc, unextOp1VT);
			constant = mDAG.GetSelect(loc, unextOp1VT, pred, constant, zero);
		}
		return mDAG.GetNode(newOpcode, loc, n.GetType(0), acc, unextOp1, constant);
	}

	SDValue VisitVPSTRIDEDLOAD(SDNode n)
	{
		let sld = (VPLoadStoreSDNode)n;
		let eltVT = sld.GetType(0).Scalar;
		// Combine strided loads with unit-stride to a regular VP load.
		let cStride = sld.Stride.mNode as ConstantSDNode;
		if ((cStride != null) && (cStride.ZExtValue == (uint64)eltVT.StoreSize))
		{
			let newLd = mDAG.GetLoadVP(sld.AddressingMode, sld.ExtensionType, sld.GetType(0), n, sld.Chain, sld.BasePtr, sld.Offset, sld.Mask,
				sld.VectorLength, sld.mMemoryVT, sld.mMMO, sld.IsExpandingLoad);
			return CombineTo(n, newLd, newLd.GetValue(1));
		}
		return default;
	}
}
