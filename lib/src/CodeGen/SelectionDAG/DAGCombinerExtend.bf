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
	/// Check if N satisfies:
	///   N is used once.
	///   N is a Load.
	///   The load is compatible with ExtOpcode. It means
	///     If load has explicit zero/sign extension, ExpOpcode must have the same
	///     extension.
	///     Otherwise returns true.
	bool IsCompatibleLoad(SDValue n, int32 extOpcode)
	{
		var n;
		if (!n.HasOneUse)
			return false;
		if (!(n.mNode is LoadSDNode))
			return false;
		let load = (LoadSDNode)n.mNode;
		let loadExt = load.ExtensionType;
		if ((loadExt == LoadExtType.NonExtLoad) || (loadExt == LoadExtType.ExtLoad))
			return true;
		// Now LoadExt is either SEXTLOAD or ZEXTLOAD, ExtOpcode must have the same
		// extension.
		if (((loadExt == LoadExtType.SExtLoad) && (extOpcode != ISD.SIGN_EXTEND)) || ((loadExt == LoadExtType.ZExtLoad) && (extOpcode != ISD.ZERO_EXTEND)))
			return false;
		return true;
	}

	/// Fold
	///   (sext (select c, load x, load y)) -> (select c, sextload x, sextload y)
	///   (zext (select c, load x, load y)) -> (select c, zextload x, zextload y)
	///   (aext (select c, load x, load y)) -> (select c, extload x, extload y)
	/// This function is called by the DAGCombiner when visiting sext/zext/aext
	/// dag nodes (see for example method DAGCombiner::visitSIGN_EXTEND).
	SDValue TryToFoldExtendSelectLoad(SDNode n, TargetLowering tli, SelectionDAG dag, SDLoc loc, CombineLevel level)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let type = n.GetType(0);
		SDValue cond = default;
		SDValue op1 = default;
		SDValue op2 = default;
		if (!SDMatch(n0, m_OneUse(m_SelectLike(m_Value(ref cond), m_Value(ref op1), m_Value(ref op2)))))
			return default;
		if (!IsCompatibleLoad(op1, opcode) || !IsCompatibleLoad(op2, opcode))
			return default;
		var extLoadOpcode = LoadExtType.ExtLoad;
		if (opcode == ISD.SIGN_EXTEND)
			extLoadOpcode = LoadExtType.SExtLoad;
		else if (opcode == ISD.ZERO_EXTEND)
			extLoadOpcode = LoadExtType.ZExtLoad;
		// Illegal VSELECT may ISel fail if happen after legalization (DAG
		// Combine2), so we should conservatively check the OperationAction.
		let load1 = (LoadSDNode)op1.mNode;
		let load2 = (LoadSDNode)op2.mNode;
		if (!tli.IsLoadExtLegal(extLoadOpcode, type, load1.mMemoryVT) || !tli.IsLoadExtLegal(extLoadOpcode, type, load2.mMemoryVT) ||
			((n0.mNode.mOpcode == ISD.VSELECT) && (level >= CombineLevel.AfterLegalizeTypes) &&
			(tli.GetOperationAction(ISD.VSELECT, type) != .Legal)))
			return default;
		let ext1 = dag.GetNode(opcode, loc, type, op1);
		let ext2 = dag.GetNode(opcode, loc, type, op2);
		return dag.GetSelect(loc, type, cond, ext1, ext2);
	}

	/// Try to fold a sext/zext/aext dag node into a ConstantSDNode or
	/// a build_vector of constants.
	/// This function is called by the DAGCombiner when visiting sext/zext/aext
	/// dag nodes (see for example method DAGCombiner::visitSIGN_EXTEND).
	/// Vector extends are not folded if operations are legal; this is to
	/// avoid introducing illegal build_vector dag nodes.
	SDValue TryToFoldExtendOfConstant(SDNode n, SDLoc loc, TargetLowering tli, SelectionDAG dag, bool legalTypes)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let type = n.GetType(0);
		// fold (sext c1) -> c1
		// fold (zext c1) -> c1
		// fold (aext c1) -> c1
		if (n0.mNode is ConstantSDNode)
			return dag.GetNode(opcode, loc, type, n0);
		// fold (sext (select cond, c1, c2)) -> (select cond, sext c1, sext c2)
		// fold (zext (select cond, c1, c2)) -> (select cond, zext c1, zext c2)
		// fold (aext (select cond, c1, c2)) -> (select cond, sext c1, sext c2)
		if (n0.mNode.mOpcode == ISD.SELECT)
		{
			let op1 = n0.mNode[1];
			let op2 = n0.mNode[2];
			if ((op1.mNode is ConstantSDNode) && (op2.mNode is ConstantSDNode) && ((opcode != ISD.ZERO_EXTEND) || !tli.IsZExtFree(n0.Type, type)))
			{
				// For any_extend, choose sign extension of the constants to allow a
				// possible further transform to sign_extend_inreg.i.e.
				// t1: i8 = select t0, Constant:i8<-1>, Constant:i8<0>
				// t2: i64 = any_extend t1
				// -->
				// t3: i64 = select t0, Constant:i64<-1>, Constant:i64<0>
				// -->
				// t4: i64 = sign_extend_inreg t3
				int32 foldOpc = opcode;
				if (foldOpc == ISD.ANY_EXTEND)
					foldOpc = ISD.SIGN_EXTEND;
				return dag.GetSelect(loc, type, n0.mNode[0], dag.GetNode(foldOpc, loc, type, op1), dag.GetNode(foldOpc, loc, type, op2));
			}
		}
		// fold (sext (build_vector AllConstants) -> (build_vector AllConstants)
		// fold (zext (build_vector AllConstants) -> (build_vector AllConstants)
		// fold (aext (build_vector AllConstants) -> (build_vector AllConstants)
		let svt = type.Scalar;
		if (!(type.IsVector && (!legalTypes || tli.IsTypeLegal(svt)) && SDPattern.IsBuildVectorOfConstants(n0.mNode)))
			return default;
		// We can fold this node into a build_vector.
		int vtBits = svt.Bits;
		int evtBits = n0.mNode.GetType(0).ScalarBits;
		let elts = scope List<SDValue>();
		let numElts = type.Count;
		for (int i = 0; i != numElts; i++)
		{
			let op = n0[i];
			if (op.IsUndef)
			{
				if ((opcode == ISD.ANY_EXTEND) || (opcode == ISD.ANY_EXTEND_VECTOR_INREG))
					elts.Add(dag.GetUndef(svt));
				else
					elts.Add(dag.GetConstant(0, loc, svt));
				continue;
			}
			SDLoc loc = op;
			// Get the constant value and if needed trunc it to the size of the type.
			// Nodes like build_vector might have constants wider than the scalar type.
			let c = op.mNode.AsAPIntValue.ZExtOrTrunc(evtBits);
			if ((opcode == ISD.SIGN_EXTEND) || (opcode == ISD.SIGN_EXTEND_VECTOR_INREG))
				elts.Add(dag.GetConstant(c.SExt(vtBits), loc, svt));
			else
				elts.Add(dag.GetConstant(c.ZExt(vtBits), loc, svt));
		}
		return dag.GetBuildVector(type, loc, elts);
	}

	/// ExtendUsesToFormExtLoad - Trying to extend uses of a load to enable this:
	/// "fold ({s|z|a}ext (load x)) -> ({s|z|a}ext (truncate ({s|z|a}extload x)))"
	/// transformation. Returns true if extension are possible and the above
	/// mentioned transformation is profitable.
	bool ExtendUsesToFormExtLoad(EVT type, SDNode n, SDValue n0, int32 extOpc, List<SDNode> extendNodes, TargetLowering tli)
	{
		var hasCopyToRegUses = false;
		let isTruncFree = tli.IsTruncateFree(type, n0.Type);
		for (let use in n0.mNode.Uses)
		{
			let user = use.mUser;
			if (user == n)
				continue;
			if (use.ResNo != n0.mResNo)
				continue;
			// FIXME: Only extend SETCC N, N and SETCC N, c for now.
			if ((extOpc != ISD.ANY_EXTEND) && (user.mOpcode == ISD.SETCC))
			{
				let cc = ((CondCodeSDNode)user[2].mNode).mCondition;
				if ((extOpc == ISD.ZERO_EXTEND) && cc.IsSignedInt)
					return false;
				var add = false;
				for (int i = 0; i != 2; i++)
				{
					let useOp = user[i];
					if (useOp == n0)
						continue;
					if (!(useOp.mNode is ConstantSDNode))
						return false;
					add = true;
				}
				if (add)
					extendNodes.Add(user);
				continue;
			}
			// If truncates aren't free and there are users we can't
			// extend, it isn't worthwhile.
			if (!isTruncFree)
				return false;
			// Remember if this value is live-out.
			if (user.mOpcode == ISD.CopyToReg)
				hasCopyToRegUses = true;
		}
		if (hasCopyToRegUses)
		{
			var bothLiveOut = false;
			for (let use in n.Uses)
			{
				if ((use.ResNo == 0) && (use.mUser.mOpcode == ISD.CopyToReg))
				{
					bothLiveOut = true;
					break;
				}
			}
			if (bothLiveOut)
				return !extendNodes.IsEmpty;
		}
		return true;
	}

	void ExtendSetCCUses(List<SDNode> setCCs, SDValue origLoad, SDValue extLoad, int32 extType)
	{
		// Extend SetCC uses if necessary.
		SDLoc loc = extLoad;
		for (let setCC in setCCs)
		{
			let ops = scope List<SDValue>();
			for (int j = 0; j != 2; j++)
			{
				let sOp = setCC[j];
				if (sOp == origLoad)
					ops.Add(extLoad);
				else
					ops.Add(mDAG.GetNode(extType, loc, extLoad.mNode.GetType(0), sOp));
			}
			ops.Add(setCC[2]);
			CombineTo(setCC, mDAG.GetNode(ISD.SETCC, loc, setCC.GetType(0), ops));
		}
	}

	/// FIXME: Bring more similar combines here, common to sext/zext (maybe aext?).
	SDValue CombineExtLoad(SDNode n)
	{
		var n0 = n[0];
		let dstVT = n.GetType(0);
		let srcVT = n0.Type;
		// fold (sext (load x)) to multiple smaller sextloads; same for zext.
		// For example, on a target with legal v4i32, but illegal v8i32, turn:
		//   (v8i32 (sext (v8i16 (load x))))
		// into:
		//   (v8i32 (concat_vectors (v4i32 (sextload x)),
		//                          (v4i32 (sextload (x + 16)))))
		// Where uses of the original load, i.e.:
		//   (v8i16 (load x))
		// are replaced with:
		//   (v8i16 (truncate
		//     (v8i32 (concat_vectors (v4i32 (sextload x)),
		//                            (v4i32 (sextload (x + 16)))))))
		// This combine is only applicable to illegal, but splittable, vectors.
		// All legal types, and illegal non-vector types, are handled elsewhere.
		// This combine is controlled by TargetLowering::isVectorLoadExtDesirable.
		if (n0.mNode.mOpcode != ISD.LOAD)
			return default;
		let ln0 = (LoadSDNode)n0.mNode;
		if (!SDPattern.IsNonExtLoad(ln0) || !SDPattern.IsUnindexedLoad(ln0) || !n0.HasOneUse || !ln0.IsSimple || !dstVT.IsVector || !dstVT.IsPow2Vector ||
			!mTLI.IsVectorLoadExtDesirable(SDValue(n, 0)))
			return default;
		let setCCs = scope List<SDNode>();
		if (!ExtendUsesToFormExtLoad(dstVT, n, n0, n.mOpcode, setCCs, mTLI))
			return default;
		let extType = (n.mOpcode == ISD.SIGN_EXTEND) ? LoadExtType.SExtLoad : LoadExtType.ZExtLoad;
		// Try to split the vector types to get down to legal types.
		var splitSrcVT = srcVT;
		var splitDstVT = dstVT;
		while (!mTLI.IsLoadExtLegalOrCustom(extType, splitDstVT, splitSrcVT) && (splitSrcVT.Count > 1))
		{
			splitDstVT = mDAG.GetSplitDestVTs(splitDstVT).low;
			splitSrcVT = mDAG.GetSplitDestVTs(splitSrcVT).low;
		}
		if (!mTLI.IsLoadExtLegalOrCustom(extType, splitDstVT, splitSrcVT))
			return default;
		SDLoc loc = n;
		int numSplits = dstVT.Count / splitDstVT.Count;
		int stride = splitSrcVT.StoreSize;
		let loads = scope List<SDValue>();
		let chains = scope List<SDValue>();
		var basePtr = ln0.BasePtr;
		for (int idx < numSplits)
		{
			int offset = idx * stride;
			let splitLoad = mDAG.GetExtLoad(extType, ln0, splitDstVT, ln0.Chain, basePtr, ln0.PointerInfo.WithOffset(offset), splitSrcVT, ln0.BaseAlign,
				ln0.mMMO.mFlags, ln0.AAInfo);
			basePtr = mDAG.GetMemBasePlusOffset(basePtr, (uint64)stride, loc);
			loads.Add(splitLoad.GetValue(0));
			chains.Add(splitLoad.GetValue(1));
		}
		let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		let newValue = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, dstVT, loads);
		// Simplify TF.
		AddToWorklist(newChain.mNode);
		CombineTo(n, newValue);
		// Replace uses of the original load (before extension)
		// with a truncate of the concatenated sextloaded vectors.
		let trunc = mDAG.GetNode(ISD.TRUNCATE, n0, n0.Type, newValue);
		ExtendSetCCUses(setCCs, n0, newValue, (int32)n.mOpcode);
		CombineTo(n0.mNode, trunc, newChain);
		return SDValue(n, 0);
		// Return N so it doesn't get rechecked!
	}

	/// fold (zext (and/or/xor (shl/shr (load x), cst), cst)) ->
	///      (and/or/xor (shl/shr (zextload x), (zext cst)), (zext cst))
	SDValue CombineZExtLogicopShiftLoad(SDNode n)
	{
		let type = n.GetType(0);
		let origVT = n[0].Type;
		if (mTLI.IsZExtFree(origVT, type))
			return default;
		// and/or/xor
		let n0 = n[0];
		if (!ISD.IsBitwiseLogicOp(n0.Opcode) || (n0[1].Opcode != ISD.Constant) || (mLegalOperations && !mTLI.IsOperationLegal(n0.Opcode, type)))
			return default;
		// shl/shr
		let n1 = n0.mNode[0];
		if (!((n1.Opcode == ISD.SHL) || (n1.Opcode == ISD.SRL)) || (n1[1].Opcode != ISD.Constant) || (mLegalOperations &&
			!mTLI.IsOperationLegal(n1.Opcode, type)))
			return default;
		// load
		if (!(n1[0].mNode is LoadSDNode))
			return default;
		let load = (LoadSDNode)n1[0].mNode;
		let memVT = load.mMemoryVT;
		if (!mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, type, memVT) || (load.ExtensionType == LoadExtType.SExtLoad) || load.IsIndexed)
			return default;
		// If the shift op is SHL, the logic op must be AND, otherwise the result
		// will be wrong.
		if ((n1.Opcode == ISD.SHL) && (n0.Opcode != ISD.AND))
			return default;
		if (!n0.HasOneUse || !n1.HasOneUse)
			return default;
		let setCCs = scope List<SDNode>();
		if (!ExtendUsesToFormExtLoad(type, n1.mNode, n1[0], ISD.ZERO_EXTEND, setCCs, mTLI))
			return default;
		// Actually do the transformation.
		let extLoad = mDAG.GetExtLoad(LoadExtType.ZExtLoad, load, type, load.Chain, load.BasePtr, load.mMemoryVT, load.mMMO);
		SDLoc dl1 = n1;
		let shift = mDAG.GetNode(n1.Opcode, dl1, type, extLoad, n1[1]);
		let mask = n0.GetConstantOperandAPInt(1).ZExt(type.Bits);
		SDLoc dl0 = n0;
		let and = mDAG.GetNode(n0.Opcode, dl0, type, shift, mDAG.GetConstant(mask, dl0, type));
		ExtendSetCCUses(setCCs, n1[0], extLoad, ISD.ZERO_EXTEND);
		CombineTo(n, and);
		if (SDValue(load, 0).HasOneUse)
			mDAG.ReplaceAllUsesOfValueWith(SDValue(load, 1), extLoad.GetValue(1));
		else
		{
			let trunc = mDAG.GetNode(ISD.TRUNCATE, load, load.GetType(0), extLoad);
			CombineTo(load, trunc, extLoad.GetValue(1));
		}
		// N0 is dead at this point.
		RecursivelyDeleteUnusedNodes(n0.mNode);
		return SDValue(n, 0);
		// Return N so it doesn't get rechecked!
	}

	/// If we're narrowing or widening the result of a vector select and the final
	/// size is the same size as a setcc (compare) feeding the select, then try to
	/// apply the cast operation to the select's operands because matching vector
	/// sizes for a select condition and other operands should be more efficient.
	SDValue MatchVSelectOpSizesWithSetCC(SDNode cast)
	{
		int32 castOpcode = cast.mOpcode;
		// We only do this transform before legal ops because the pattern may be
		// obfuscated by target-specific operations after legalization. Do not create
		// an illegal select op, however, because that may be difficult to lower.
		let type = cast.GetType(0);
		if (mLegalOperations || !mTLI.IsOperationLegalOrCustom(ISD.VSELECT, type))
			return default;
		let vSel = cast[0];
		if ((vSel.Opcode != ISD.VSELECT) || !vSel.HasOneUse || (vSel[0].Opcode != ISD.SETCC))
			return default;
		// Does the setcc have the same vector size as the casted select?
		let setCC = vSel[0];
		let setCCVT = GetSetCCResultType(setCC[0].Type);
		if (setCCVT.Bits != type.Bits)
			return default;
		// cast (vsel (setcc X), A, B) --> vsel (setcc X), (cast A), (cast B)
		let a = vSel[1];
		let b = vSel[2];
		SDValue castA = default;
		SDValue castB = default;
		SDLoc loc = cast;
		if (castOpcode == ISD.FP_ROUND)
		{
			// FP_ROUND (fptrunc) has an extra flag operand to pass along.
			castA = mDAG.GetNode(castOpcode, loc, type, a, cast[1]);
			castB = mDAG.GetNode(castOpcode, loc, type, b, cast[1]);
		}
		else
		{
			castA = mDAG.GetNode(castOpcode, loc, type, a);
			castB = mDAG.GetNode(castOpcode, loc, type, b);
		}
		return mDAG.GetNode(ISD.VSELECT, loc, type, setCC, castA, castB);
	}

	/// fold ([s|z]ext ([s|z]extload x)) -> ([s|z]ext (truncate ([s|z]extload x)))
	/// fold ([s|z]ext (     extload x)) -> ([s|z]ext (truncate ([s|z]extload x)))
	static SDValue TryToFoldExtOfExtload(SelectionDAG dag, DAGCombiner combiner, TargetLowering tli, EVT type, bool legalOperations, SDNode n, SDValue n0,
		LoadExtType extLoadType)
	{
		var n0;
		let n0Node = n0.mNode;
		let isAExtLoad = (extLoadType == LoadExtType.SExtLoad) ? SDPattern.IsSExtLoad(n0Node) : SDPattern.IsZExtLoad(n0Node);
		if ((!isAExtLoad && !SDPattern.IsExtLoad(n0Node)) || !SDPattern.IsUnindexedLoad(n0Node) || !n0.HasOneUse)
			return default;
		let ln0 = (LoadSDNode)n0.mNode;
		let memVT = ln0.mMemoryVT;
		if ((legalOperations || !ln0.IsSimple || type.IsVector) && !tli.IsLoadExtLegal(extLoadType, type, memVT))
			return default;
		let extLoad = dag.GetExtLoad(extLoadType, ln0, type, ln0.Chain, ln0.BasePtr, memVT, ln0.mMMO);
		combiner.CombineTo(n, extLoad);
		dag.ReplaceAllUsesOfValueWith(SDValue(ln0, 1), extLoad.GetValue(1));
		if (ln0.UseEmpty)
			combiner.RecursivelyDeleteUnusedNodes(ln0);
		return SDValue(n, 0);
		// Return N so it doesn't get rechecked!
	}

	/// fold ([s|z]ext (load x)) -> ([s|z]ext (truncate ([s|z]extload x)))
	/// Only generate vector extloads when 1) they're legal, and 2) they are
	/// deemed desirable by the target. NonNegZExt can be set to true if a zero
	/// extend has the nonneg flag to allow use of sextload if profitable.
	SDValue TryToFoldExtOfLoad(SelectionDAG dag, DAGCombiner combiner, TargetLowering tli, EVT type, bool legalOperations, SDNode n, SDValue n0,
		LoadExtType extLoadType, int32 extOpc, bool nonNegZExt = false)
	{
		var n0;
		var extLoadType;
		var extOpc;
		if (!SDPattern.IsNonExtLoad(n0.mNode) || !SDPattern.IsUnindexedLoad(n0.mNode))
			return default;
		// If this is zext nneg, see if it would make sense to treat it as a sext.
		if (nonNegZExt)
		{
			for (let user in n0.mNode.Users)
			{
				if (user.mOpcode == ISD.SETCC)
				{
					let cc = ((CondCodeSDNode)user[2].mNode).mCondition;
					if (cc.IsSignedInt)
					{
						extLoadType = LoadExtType.SExtLoad;
						extOpc = ISD.SIGN_EXTEND;
						break;
					}
				}
			}
		}
		// TODO: isFixedLengthVector() should be removed and any negative effects on
		// code generation being the result of that target's implementation of
		// isVectorLoadExtDesirable().
		if ((legalOperations || type.IsFixedLengthVector || !(((LoadSDNode)n0.mNode).IsSimple)) && !tli.IsLoadExtLegal(extLoadType, type, n0.Type))
			return default;
		var doXform = true;
		let setCCs = scope List<SDNode>();
		if (!n0.HasOneUse)
			doXform = ExtendUsesToFormExtLoad(type, n, n0, extOpc, setCCs, tli);
		if (type.IsVector)
			doXform &= tli.IsVectorLoadExtDesirable(SDValue(n, 0));
		if (!doXform)
			return default;
		let ln0 = (LoadSDNode)n0.mNode;
		let extLoad = dag.GetExtLoad(extLoadType, ln0, type, ln0.Chain, ln0.BasePtr, n0.Type, ln0.mMMO);
		combiner.ExtendSetCCUses(setCCs, n0, extLoad, extOpc);
		// If the load value is used only by N, replace it via CombineTo N.
		let noReplaceTrunc = SDValue(ln0, 0).HasOneUse;
		combiner.CombineTo(n, extLoad);
		if (noReplaceTrunc)
		{
			dag.ReplaceAllUsesOfValueWith(SDValue(ln0, 1), extLoad.GetValue(1));
			combiner.RecursivelyDeleteUnusedNodes(ln0);
		}
		else
		{
			let trunc = dag.GetNode(ISD.TRUNCATE, n0, n0.Type, extLoad);
			combiner.CombineTo(ln0, trunc, extLoad.GetValue(1));
		}
		return SDValue(n, 0);
		// Return N so it doesn't get rechecked!
	}

	static SDValue TryToFoldExtOfMaskedLoad(SelectionDAG dag, TargetLowering tli, EVT type, bool legalOperations, SDNode n, SDValue n0,
		LoadExtType extLoadType, int32 extOpc)
	{
		var n0;
		if (!n0.HasOneUse)
			return default;
		let ld = n0.mNode as MaskedLoadSDNode;
		if ((ld == null) || (ld.ExtensionType != LoadExtType.NonExtLoad))
			return default;
		if ((legalOperations || !(((MaskedLoadSDNode)n0.mNode).IsSimple)) && !tli.IsLoadExtLegalOrCustom(extLoadType, type, ld.GetType(0)))
			return default;
		if (!tli.IsVectorLoadExtDesirable(SDValue(n, 0)))
			return default;
		SDLoc loc = ld;
		let passThru = dag.GetNode(extOpc, loc, type, ld.PassThru);
		let newLoad = dag.GetMaskedLoad(type, loc, ld.Chain, ld.BasePtr, ld.Offset, ld.Mask, passThru, ld.mMemoryVT, ld.mMMO, ld.AddressingMode, extLoadType,
			ld.IsExpandingLoad);
		dag.ReplaceAllUsesOfValueWith(SDValue(ld, 1), SDValue(newLoad.mNode, 1));
		return newLoad;
	}

	/// fold ([s|z]ext (atomic_load)) -> ([s|z]ext (truncate ([s|z]ext atomic_load)))
	SDValue TryToFoldExtOfAtomicLoad(SelectionDAG dag, TargetLowering tli, EVT type, SDValue n0, LoadExtType extLoadType)
	{
		var n0;
		let aLoad = n0.mNode as AtomicSDNode;
		if ((aLoad == null) || (aLoad.mOpcode != ISD.ATOMIC_LOAD))
			return default;
		let memoryVT = aLoad.mMemoryVT;
		if (!tli.IsAtomicLoadExtLegal(extLoadType, type, memoryVT))
			return default;
		// Can't fold into ALoad if it is already extending differently.
		let aLoadExtTy = aLoad.ExtensionType;
		if (((aLoadExtTy == LoadExtType.ZExtLoad) && (extLoadType == LoadExtType.SExtLoad)) || ((aLoadExtTy == LoadExtType.SExtLoad) &&
			(extLoadType == LoadExtType.ZExtLoad)))
			return default;
		let origVT = aLoad.GetType(0);
		let newALoad = (AtomicSDNode)dag.GetAtomicLoad(extLoadType, aLoad, memoryVT, type, aLoad.Chain, aLoad.BasePtr, aLoad.mMMO).mNode;
		dag.ReplaceAllUsesOfValueWith(SDValue(aLoad, 0), dag.GetNode(ISD.TRUNCATE, aLoad, origVT, SDValue(newALoad, 0)));
		// Update the chain uses.
		dag.ReplaceAllUsesOfValueWith(SDValue(aLoad, 1), SDValue(newALoad, 1));
		return SDValue(newALoad, 0);
	}

	SDValue FoldExtendedSignBitTest(SDNode n, SelectionDAG dag, bool legalOperations)
	{
		let setCC = n[0];
		if (legalOperations || (setCC.Opcode != ISD.SETCC) || !setCC.HasOneUse || (setCC.Type != MVT.i1))
			return default;
		let x = setCC[0];
		let ones = setCC[1];
		let cc = ((CondCodeSDNode)setCC[2].mNode).mCondition;
		let type = n.GetType(0);
		let xvt = x.Type;
		// setge X, C is canonicalized to setgt, so we do not need to match that
		// pattern. The setlt sibling is folded in SimplifySelectCC() because it does
		// not require the 'not' op.
		if ((cc == CondCode.SETGT) && SDPattern.IsAllOnesConstant(ones) && (type == xvt))
		{
			// Invert and smear/shift the sign bit:
			// sext i1 (setgt iN X, -1) --> sra (not X), (N - 1)
			// zext i1 (setgt iN X, -1) --> srl (not X), (N - 1)
			SDLoc loc = n;
			int shCt = type.Bits - 1;
			let tli = dag.mTLI;
			if (!tli.ShouldAvoidTransformToShift(type, shCt))
			{
				let notX = dag.GetNot(loc, x, type);
				let shiftAmount = dag.GetConstant((uint64)shCt, loc, type);
				int32 shiftOpcode = (n.mOpcode == ISD.SIGN_EXTEND) ? ISD.SRA : ISD.SRL;
				return dag.GetNode(shiftOpcode, loc, type, notX, shiftAmount);
			}
		}
		return default;
	}

	SDValue FoldSextSetcc(SDNode n)
	{
		let n0 = n[0];
		if (n0.Opcode != ISD.SETCC)
			return default;
		let n00 = n0[0];
		let n01 = n0[1];
		let cc = ((CondCodeSDNode)n0[2].mNode).mCondition;
		let type = n.GetType(0);
		let n00vt = n00.Type;
		SDLoc loc = n;
		// Propagate fast-math-flags.
		let flagsInserter = scope SDFlagInserter(mDAG, n0.mNode.mFlags);
		// On some architectures (such as SSE/NEON/etc) the SETCC result type is
		// the same size as the compared operands. Try to optimize sext(setcc())
		// if this is the case.
		if (type.IsVector && !mLegalOperations && (mTLI.GetBooleanContents(n00vt) == BooleanContent.ZeroOrNegativeOne))
		{
			let svt = GetSetCCResultType(n00vt);
			// If we already have the desired type, don't change it.
			if (svt != n0.Type)
			{
				// We know that the # elements of the results is the same as the
				// # elements of the compare (and the # elements of the compare result
				// for that matter).  Check to see that they are the same size.  If so,
				// we know that the element size of the sext'd result matches the
				// element size of the compare operands.
				if (type.Bits == svt.Bits)
					return mDAG.GetSetCC(loc, type, n00, n01, cc);
				// If the desired elements are smaller or larger than the source
				// elements, we can use a matching integer vector type and then
				// truncate/sign extend.
				let matchingVecType = n00vt.ChangeVectorElementTypeToInteger();
				if (svt == matchingVecType)
				{
					let vsetCC = mDAG.GetSetCC(loc, matchingVecType, n00, n01, cc);
					return mDAG.GetSExtOrTrunc(vsetCC, loc, type);
				}
			}
			// Try to eliminate the sext of a setcc by zexting the compare operands.
			if (n0.HasOneUse && mTLI.IsOperationLegalOrCustom(ISD.SETCC, type) && !mTLI.IsOperationLegalOrCustom(ISD.SETCC, svt))
			{
				let isSignedCmp = cc.IsSignedInt;
				let loadOpcode = isSignedCmp ? LoadExtType.SExtLoad : LoadExtType.ZExtLoad;
				int32 extOpcode = isSignedCmp ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
				// We have an unsupported narrow vector compare op that would be legal
				// if extended to the destination type. See if the compare operands
				// can be freely extended to the destination type.
				bool IsFreeToExtend(SDValue v)
				{
					var v;
					if (IsConstantOrConstantVector(v, true))
						return true;
					// Match a simple, non-extended load that can be converted to a
					// legal {z/s}ext-load.
					// TODO: Allow widening of an existing {z/s}ext-load?
					if (!(SDPattern.IsNonExtLoad(v.mNode) && SDPattern.IsUnindexedLoad(v.mNode) && ((LoadSDNode)v.mNode).IsSimple && mTLI.IsLoadExtLegal(loadOpcode, type, v.Type)))
						return false;
					// Non-chain users of this value must either be the setcc in this
					// sequence or extends that can be folded into the new {z/s}ext-load.
					for (let use in v.mNode.Uses)
					{
						// Skip uses of the chain and the setcc.
						let user = use.mUser;
						if ((use.ResNo != 0) || (user == n0.mNode))
							continue;
						// Extra users must have exactly the same cast we are about to create.
						// TODO: This restriction could be eased if ExtendUsesToFormExtLoad()
						//       is enhanced similarly.
						if ((user.mOpcode != extOpcode) || (user.GetType(0) != type))
							return false;
					}
					return true;
				}
				if (IsFreeToExtend(n00) && IsFreeToExtend(n01))
				{
					let ext0 = mDAG.GetNode(extOpcode, loc, type, n00);
					let ext1 = mDAG.GetNode(extOpcode, loc, type, n01);
					return mDAG.GetSetCC(loc, type, ext0, ext1, cc);
				}
			}
		}
		// sext(setcc x, y, cc) -> (select (setcc x, y, cc), T, 0)
		// Here, T can be 1 or -1, depending on the type of the setcc and
		// getBooleanContents().
		int setCCWidth = n0.ScalarBits;
		// To determine the "true" side of the select, we need to know the high bit
		// of the value returned by the setcc if it evaluates to true.
		// If the type of the setcc is i1, then the true case of the select is just
		// sext(i1 1), that is, -1.
		// If the type of the setcc is larger (say, i8) then the value of the high
		// bit depends on getBooleanContents(), so ask TLI for a real "true" value
		// of the appropriate width.
		let extTrueVal = (setCCWidth == 1) ? mDAG.GetAllOnesConstant(loc, type) : mDAG.GetBoolConstant(true, loc, type, n00vt);
		let zero = mDAG.GetConstant(0, loc, type);
		let scc = SimplifySelectCC(loc, n00, n01, extTrueVal, zero, cc, true);
		if (scc.IsValid)
			return scc;
		if (!type.IsVector && !ShouldConvertSelectOfConstantsToMath(n0, type, mTLI))
		{
			let setCCVT = GetSetCCResultType(n00vt);
			// Don't do this transform for i1 because there's a select transform
			// that would reverse it.
			// TODO: We should not do this transform at all without a target hook
			// because a sext is likely cheaper than a select?
			if ((setCCVT.ScalarBits != 1) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.SETCC, n00vt)))
			{
				let setCC = mDAG.GetSetCC(loc, setCCVT, n00, n01, cc);
				return mDAG.GetSelect(loc, type, setCC, extTrueVal, zero);
			}
		}
		return default;
	}

	SDValue VisitSIGNEXTEND(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVCastOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// sext(undef) = 0 because the top bit will all be the same.
		if (n0.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		let res = TryToFoldExtendOfConstant(n, loc, mTLI, mDAG, mLegalTypes);
		if (res.IsValid)
			return res;
		// fold (sext (sext x)) -> (sext x)
		// fold (sext (aext x)) -> (sext x)
		if ((n0.Opcode == ISD.SIGN_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND))
			return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, n0[0]);
		// fold (sext (aext_extend_vector_inreg x)) -> (sext_extend_vector_inreg x)
		// fold (sext (sext_extend_vector_inreg x)) -> (sext_extend_vector_inreg x)
		if ((n0.Opcode == ISD.ANY_EXTEND_VECTOR_INREG) || (n0.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG))
			return mDAG.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, n, type, n0[0]);
		if (n0.Opcode == ISD.SIGN_EXTEND_INREG)
		{
			let n00 = n0[0];
			let extVT = ((VTSDNode)n0.mNode[1].mNode).mVT;
			if ((n00.Opcode == ISD.TRUNCATE) || mTLI.IsTruncateFree(n00, extVT))
			{
				// fold (sext (sext_inreg x)) -> (sext (trunc x))
				if (!mLegalTypes || mTLI.IsTypeLegal(extVT))
				{
					let t = mDAG.GetNode(ISD.TRUNCATE, loc, extVT, n00);
					return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, t);
				}
				// If the trunc wasn't legal, try to fold to (sext_inreg (anyext x))
				if (!mLegalTypes || mTLI.IsTypeLegal(type))
				{
					let extSrc = mDAG.GetAnyExtOrTrunc(n00, loc, type);
					return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, extSrc, n0.mNode[1]);
				}
			}
		}
		if (n0.Opcode == ISD.TRUNCATE)
		{
			// fold (sext (truncate (load x))) -> (sext (smaller load x))
			// fold (sext (truncate (srl (load x), c))) -> (sext (smaller load (x+c/n)))
			let narrowLoad = ReduceLoadWidth(n0.mNode);
			if (narrowLoad.IsValid)
			{
				let oye = n0[0].mNode;
				if (narrowLoad.mNode != n0.mNode)
				{
					CombineTo(n0.mNode, narrowLoad);
					// CombineTo deleted the truncate, if needed, but not what's under it.
					AddToWorklist(oye);
				}
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
			// See if the value being truncated is already sign extended.  If so, just
			// eliminate the trunc/sext pair.
			var op = n0[0];
			int opBits = op.ScalarBits;
			int midBits = n0.ScalarBits;
			int destBits = type.ScalarBits;
			if (n0.mNode.mFlags.Has(.NoSignedWrap) || (mDAG.ComputeNumSignBits(op) > (opBits - midBits)))
			{
				if (opBits == destBits)
				{
					// Op is i32, Mid is i8, and Dest is i32.  If Op has more than 24 sign
					// bits, it is already ready.
					return op;
				}
				if (opBits < destBits)
				{
					// Op is i32, Mid is i8, and Dest is i64.  If Op has more than 24 sign
					// bits, just sext from i32.
					return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, op);
				}
				// Op is i64, Mid is i8, and Dest is i32.  If Op has more than 56 sign
				// bits, just truncate to i32.
				SDNodeFlags flags = default;
				flags = flags.With(.NoSignedWrap, true);
				flags = flags.With(.NoUnsignedWrap, n0.mNode.mFlags.Has(.NoUnsignedWrap));
				return mDAG.GetNode(ISD.TRUNCATE, loc, type, op, flags);
			}
			// fold (sext (truncate x)) -> (sextinreg x).
			if (!mLegalOperations || mTLI.IsOperationLegal(ISD.SIGN_EXTEND_INREG, n0.Type))
			{
				if (opBits < destBits)
					op = mDAG.GetNode(ISD.ANY_EXTEND, n0, type, op);
				else if (opBits > destBits)
					op = mDAG.GetNode(ISD.TRUNCATE, n0, type, op);
				return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, op, mDAG.GetValueType(n0.Type));
			}
		}
		// Try to simplify (sext (load x)).
		let foldedExt = TryToFoldExtOfLoad(mDAG, this, mTLI, type, mLegalOperations, n, n0, LoadExtType.SExtLoad, ISD.SIGN_EXTEND);
		if (foldedExt.IsValid)
			return foldedExt;
		let foldedExt = TryToFoldExtOfMaskedLoad(mDAG, mTLI, type, mLegalOperations, n, n0, LoadExtType.SExtLoad, ISD.SIGN_EXTEND);
		if (foldedExt.IsValid)
			return foldedExt;
		// fold (sext (load x)) to multiple smaller sextloads.
		// Only on illegal but splittable vectors.
		let extLoad = CombineExtLoad(n);
		if (extLoad.IsValid)
			return extLoad;
		// Try to simplify (sext (sextload x)).
		let foldedExt = TryToFoldExtOfExtload(mDAG, this, mTLI, type, mLegalOperations, n, n0, LoadExtType.SExtLoad);
		if (foldedExt.IsValid)
			return foldedExt;
		// Try to simplify (sext (atomic_load x)).
		let foldedExt = TryToFoldExtOfAtomicLoad(mDAG, mTLI, type, n0, LoadExtType.SExtLoad);
		if (foldedExt.IsValid)
			return foldedExt;
		// fold (sext (and/or/xor (load x), cst)) ->
		//      (and/or/xor (sextload x), (sext cst))
		if (ISD.IsBitwiseLogicOp(n0.Opcode) && (n0[0].mNode is LoadSDNode) && (n0[1].Opcode == ISD.Constant) && (!mLegalOperations &&
			mTLI.IsOperationLegal(n0.Opcode, type)))
		{
			let ln00 = (LoadSDNode)n0[0].mNode;
			let memVT = ln00.mMemoryVT;
			if (mTLI.IsLoadExtLegal(LoadExtType.SExtLoad, type, memVT) && (ln00.ExtensionType != LoadExtType.ZExtLoad) && ln00.IsUnindexed)
			{
				let setCCs = scope List<SDNode>();
				let doXform = ExtendUsesToFormExtLoad(type, n0.mNode, n0[0], ISD.SIGN_EXTEND, setCCs, mTLI);
				if (doXform)
				{
					let extLoad = mDAG.GetExtLoad(LoadExtType.SExtLoad, ln00, type, ln00.Chain, ln00.BasePtr, ln00.mMemoryVT, ln00.mMMO);
					let mask = n0.GetConstantOperandAPInt(1).SExt(type.Bits);
					let and = mDAG.GetNode(n0.Opcode, loc, type, extLoad, mDAG.GetConstant(mask, loc, type));
					ExtendSetCCUses(setCCs, n0[0], extLoad, ISD.SIGN_EXTEND);
					let noReplaceTruncAnd = !n0.HasOneUse;
					let noReplaceTrunc = SDValue(ln00, 0).HasOneUse;
					CombineTo(n, and);
					// If N0 has multiple uses, change other uses as well.
					if (noReplaceTruncAnd)
					{
						let truncAnd = mDAG.GetNode(ISD.TRUNCATE, loc, n0.Type, and);
						CombineTo(n0.mNode, truncAnd);
					}
					if (noReplaceTrunc)
						mDAG.ReplaceAllUsesOfValueWith(SDValue(ln00, 1), extLoad.GetValue(1));
					else
					{
						let trunc = mDAG.GetNode(ISD.TRUNCATE, ln00, ln00.GetType(0), extLoad);
						CombineTo(ln00, trunc, extLoad.GetValue(1));
					}
					return SDValue(n, 0);
					// Return N so it doesn't get rechecked!
				}
			}
		}
		let v = FoldExtendedSignBitTest(n, mDAG, mLegalOperations);
		if (v.IsValid)
			return v;
		let v = FoldSextSetcc(n);
		if (v.IsValid)
			return v;
		// fold (sext x) -> (zext x) if the sign bit is known zero.
		if (!mTLI.IsSExtCheaperThanZExt(n0.Type, type) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.ZERO_EXTEND, type)) && mDAG.SignBitIsZero(n0))
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0, SDNodeFlags.NonNeg);
		let newVSel = MatchVSelectOpSizesWithSetCC(n);
		if (newVSel.IsValid)
			return newVSel;
		// Eliminate this sign extend by doing a negation in the destination type:
		// sext i32 (0 - (zext i8 X to i32)) to i64 --> 0 - (zext i8 X to i64)
		if ((n0.Opcode == ISD.SUB) && n0.HasOneUse && SDPattern.IsNullOrNullSplat(n0[0]) && (n0[1].Opcode == ISD.ZERO_EXTEND) &&
			mTLI.IsOperationLegalOrCustom(ISD.SUB, type))
		{
			let zext = mDAG.GetZExtOrTrunc(n0[1][0], loc, type);
			return mDAG.GetNegative(zext, loc, type);
		}
		// Eliminate this sign extend by doing a decrement in the destination type:
		// sext i32 ((zext i8 X to i32) + (-1)) to i64 --> (zext i8 X to i64) + (-1)
		if ((n0.Opcode == ISD.ADD) && n0.HasOneUse && SDPattern.IsAllOnesOrAllOnesSplat(n0[1]) && (n0[0].Opcode == ISD.ZERO_EXTEND) &&
			mTLI.IsOperationLegalOrCustom(ISD.ADD, type))
		{
			let zext = mDAG.GetZExtOrTrunc(n0[0][0], loc, type);
			return mDAG.GetNode(ISD.ADD, loc, type, zext, mDAG.GetAllOnesConstant(loc, type));
		}
		// fold sext (not i1 X) -> add (zext i1 X), -1
		// TODO: This could be extended to handle bool vectors.
		if ((n0.Type == MVT.i1) && SDPattern.IsBitwiseNot(n0) && n0.HasOneUse && (!mLegalOperations || (mTLI.IsOperationLegal(ISD.ZERO_EXTEND, type) &&
			mTLI.IsOperationLegal(ISD.ADD, type))))
		{
			// If we can eliminate the 'not', the sext form should be better
			let newXor = VisitXOR(n0.mNode);
			if (newXor.IsValid)
			{
				// Returning N0 is a form of in-visit replacement that may have
				// invalidated N0.
				if (newXor.mNode == n0.mNode)
				{
					// Return SDValue here as the xor should have already been replaced in
					// this sext.
					return default;
				}
				// Return a new sext with the new xor.
				return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, newXor);
			}
			let zext = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0[0]);
			return mDAG.GetNode(ISD.ADD, loc, type, zext, mDAG.GetAllOnesConstant(loc, type));
		}
		let res = TryToFoldExtendSelectLoad(n, mTLI, mDAG, loc, mLevel);
		if (res.IsValid)
			return res;
		return default;
	}

	/// Given an extending node with a pop-count operand, if the target does not
	/// support a pop-count in the narrow source type but does support it in the
	/// destination type, widen the pop-count to the destination type.
	SDValue WidenCtPop(SDNode extend, SelectionDAG dag, SDLoc loc)
	{
		let ctPop = extend[0];
		if ((ctPop.Opcode != ISD.CTPOP) || !ctPop.HasOneUse)
			return default;
		let type = extend.GetType(0);
		let tli = dag.mTLI;
		if (tli.IsOperationLegalOrCustom(ISD.CTPOP, ctPop.Type) || !tli.IsOperationLegalOrCustom(ISD.CTPOP, type))
			return default;
		// zext (ctpop X) --> ctpop (zext X)
		let newZext = dag.GetZExtOrTrunc(ctPop[0], loc, type);
		return dag.GetNode(ISD.CTPOP, loc, type, newZext);
	}

	/// If we have (zext (abs X)) where X is a type that will be promoted by type
	/// legalization, convert to (abs (sext X)). But don't extend past a legal type.
	SDValue WidenAbs(SDNode extend, SelectionDAG dag)
	{
		let type = extend.GetType(0);
		if (type.IsVector)
			return default;
		let abs = extend[0];
		if ((abs.Opcode != ISD.ABS) || !abs.HasOneUse)
			return default;
		let absVT = abs.Type;
		let tli = dag.mTLI;
		if (tli.GetTypeAction(absVT) != .PromoteInteger)
			return default;
		let legalVT = tli.GetTypeToTransformTo(absVT);
		let sExt = dag.GetNode(ISD.SIGN_EXTEND, abs, legalVT, abs[0]);
		let newAbs = dag.GetNode(ISD.ABS, abs, legalVT, sExt);
		return dag.GetZExtOrTrunc(newAbs, extend, type);
	}

	SDValue VisitZEROEXTEND(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVCastOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// zext(undef) = 0
		if (n0.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		let res = TryToFoldExtendOfConstant(n, loc, mTLI, mDAG, mLegalTypes);
		if (res.IsValid)
			return res;
		// fold (zext (zext x)) -> (zext x)
		// fold (zext (aext x)) -> (zext x)
		if ((n0.Opcode == ISD.ZERO_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND))
		{
			SDNodeFlags flags = default;
			if (n0.Opcode == ISD.ZERO_EXTEND)
				flags = flags.With(.NonNeg, n0.mNode.mFlags.Has(.NonNeg));
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0[0], flags);
		}
		// fold (zext (aext_extend_vector_inreg x)) -> (zext_extend_vector_inreg x)
		// fold (zext (zext_extend_vector_inreg x)) -> (zext_extend_vector_inreg x)
		if ((n0.Opcode == ISD.ANY_EXTEND_VECTOR_INREG) || (n0.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG))
			return mDAG.GetNode(ISD.ZERO_EXTEND_VECTOR_INREG, loc, type, n0[0]);
		// fold (zext (truncate x)) -> (zext x) or
		//      (zext (truncate x)) -> (truncate x)
		// This is valid when the truncated bits of x are already zero.
		SDValue op = default;
		KnownBits known = default;
		if (IsTruncateOf(mDAG, n0, ref op, ref known))
		{
			let truncatedBits = (op.ScalarBits == n0.ScalarBits) ? APInt(op.ScalarBits, 0) : APInt.BitsSet(op.ScalarBits, n0.ScalarBits,
				(int)Math.Min((uint64)op.ScalarBits, (uint64)type.ScalarBits));
			if (truncatedBits.IsSubsetOf(known.mZero))
			{
				let zExtOrTrunc = mDAG.GetZExtOrTrunc(op, loc, type);
				mDAG.SalvageDebugInfo(n0.mNode);
				return zExtOrTrunc;
			}
		}
		// fold (zext (truncate x)) -> (and x, mask)
		if (n0.Opcode == ISD.TRUNCATE)
		{
			// fold (zext (truncate (load x))) -> (zext (smaller load x))
			// fold (zext (truncate (srl (load x), c))) -> (zext (smaller load (x+c/n)))
			let narrowLoad = ReduceLoadWidth(n0.mNode);
			if (narrowLoad.IsValid)
			{
				let oye = n0[0].mNode;
				if (narrowLoad.mNode != n0.mNode)
				{
					CombineTo(n0.mNode, narrowLoad);
					// CombineTo deleted the truncate, if needed, but not what's under it.
					AddToWorklist(oye);
				}
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
			let srcVT = n0[0].Type;
			let minVT = n0.Type;
			if (n.mFlags.Has(.NonNeg))
			{
				let op = n0[0];
				int opBits = srcVT.ScalarBits;
				int midBits = minVT.ScalarBits;
				int destBits = type.ScalarBits;
				if (n0.mNode.mFlags.Has(.NoSignedWrap) || (mDAG.ComputeNumSignBits(op) > (opBits - midBits)))
				{
					if (opBits == destBits)
					{
						// Op is i32, Mid is i8, and Dest is i32.  If Op has more than 24 sign
						// bits, it is already ready.
						return op;
					}
					if (opBits < destBits)
					{
						// Op is i32, Mid is i8, and Dest is i64.  If Op has more than 24 sign
						// bits, just sext from i32.
						// FIXME: This can probably be ZERO_EXTEND nneg?
						return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, op);
					}
					// Op is i64, Mid is i8, and Dest is i32.  If Op has more than 56 sign
					// bits, just truncate to i32.
					SDNodeFlags flags = default;
					flags = flags.With(.NoSignedWrap, true);
					flags = flags.With(.NoUnsignedWrap, true);
					return mDAG.GetNode(ISD.TRUNCATE, loc, type, op, flags);
				}
			}
			// Try to mask before the extension to avoid having to generate a larger mask,
			// possibly over several sub-vectors.
			if (srcVT.BitsLT(type) && type.IsVector)
			{
				if (!mLegalOperations || (mTLI.IsOperationLegal(ISD.AND, srcVT) && mTLI.IsOperationLegal(ISD.ZERO_EXTEND, type)))
				{
					var op = n0[0];
					op = mDAG.GetZeroExtendInReg(op, loc, minVT);
					AddToWorklist(op.mNode);
					let zExtOrTrunc = mDAG.GetZExtOrTrunc(op, loc, type);
					// Transfer the debug info; the new node is equivalent to N0.
					mDAG.TransferDbgValues(n0, zExtOrTrunc);
					return zExtOrTrunc;
				}
			}
			if (!mLegalOperations || mTLI.IsOperationLegal(ISD.AND, type))
			{
				let op = mDAG.GetAnyExtOrTrunc(n0[0], loc, type);
				AddToWorklist(op.mNode);
				let and = mDAG.GetZeroExtendInReg(op, loc, minVT);
				// We may safely transfer the debug info describing the truncate node over
				// to the equivalent and operation.
				mDAG.TransferDbgValues(n0, and);
				return and;
			}
		}
		// Fold (zext (and (trunc x), cst)) -> (and x, cst),
		// if either of the casts is not free.
		if ((n0.Opcode == ISD.AND) && (n0[0].Opcode == ISD.TRUNCATE) && (n0[1].Opcode == ISD.Constant) &&
			(!mTLI.IsTruncateFree(n0[0][0], n0.Type) || !mTLI.IsZExtFree(n0.Type, type)))
		{
			var x = n0[0][0];
			x = mDAG.GetAnyExtOrTrunc(x, x, type);
			let mask = n0.GetConstantOperandAPInt(1).ZExt(type.Bits);
			return mDAG.GetNode(ISD.AND, loc, type, x, mDAG.GetConstant(mask, loc, type));
		}
		// Try to simplify (zext (load x)).
		let foldedExt = TryToFoldExtOfLoad(mDAG, this, mTLI, type, mLegalOperations, n, n0, LoadExtType.ZExtLoad, ISD.ZERO_EXTEND, n.mFlags.Has(.NonNeg));
		if (foldedExt.IsValid)
			return foldedExt;
		let foldedExt = TryToFoldExtOfMaskedLoad(mDAG, mTLI, type, mLegalOperations, n, n0, LoadExtType.ZExtLoad, ISD.ZERO_EXTEND);
		if (foldedExt.IsValid)
			return foldedExt;
		// fold (zext (load x)) to multiple smaller zextloads.
		// Only on illegal but splittable vectors.
		let extLoad = CombineExtLoad(n);
		if (extLoad.IsValid)
			return extLoad;
		// Try to simplify (zext (atomic_load x)).
		let foldedExt = TryToFoldExtOfAtomicLoad(mDAG, mTLI, type, n0, LoadExtType.ZExtLoad);
		if (foldedExt.IsValid)
			return foldedExt;
		// fold (zext (and/or/xor (load x), cst)) ->
		//      (and/or/xor (zextload x), (zext cst))
		// Unless (and (load x) cst) will match as a zextload already and has
		// additional users, or the zext is already free.
		if (ISD.IsBitwiseLogicOp(n0.Opcode) && !mTLI.IsZExtFree(n0, type) && (n0[0].mNode is LoadSDNode) && (n0[1].Opcode == ISD.Constant) && (!mLegalOperations &&
			mTLI.IsOperationLegal(n0.Opcode, type)))
		{
			let ln00 = (LoadSDNode)n0[0].mNode;
			let memVT = ln00.mMemoryVT;
			if (mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, type, memVT) && (ln00.ExtensionType != LoadExtType.SExtLoad) && ln00.IsUnindexed)
			{
				var doXform = true;
				let setCCs = scope List<SDNode>();
				if (!n0.HasOneUse)
				{
					if (n0.Opcode == ISD.AND)
					{
						let andC = (ConstantSDNode)n0[1].mNode;
						let loadResultTy = andC.GetType(0);
						EVT extVT = default;
						if (IsAndLoadExtLoad(andC, ln00, loadResultTy, ref extVT))
							doXform = false;
					}
				}
				if (doXform)
					doXform = ExtendUsesToFormExtLoad(type, n0.mNode, n0[0], ISD.ZERO_EXTEND, setCCs, mTLI);
				if (doXform)
				{
					let extLoad = mDAG.GetExtLoad(LoadExtType.ZExtLoad, ln00, type, ln00.Chain, ln00.BasePtr, ln00.mMemoryVT, ln00.mMMO);
					let mask = n0.GetConstantOperandAPInt(1).ZExt(type.Bits);
					let and = mDAG.GetNode(n0.Opcode, loc, type, extLoad, mDAG.GetConstant(mask, loc, type));
					ExtendSetCCUses(setCCs, n0[0], extLoad, ISD.ZERO_EXTEND);
					let noReplaceTruncAnd = !n0.HasOneUse;
					let noReplaceTrunc = SDValue(ln00, 0).HasOneUse;
					CombineTo(n, and);
					// If N0 has multiple uses, change other uses as well.
					if (noReplaceTruncAnd)
					{
						let truncAnd = mDAG.GetNode(ISD.TRUNCATE, loc, n0.Type, and);
						CombineTo(n0.mNode, truncAnd);
					}
					if (noReplaceTrunc)
						mDAG.ReplaceAllUsesOfValueWith(SDValue(ln00, 1), extLoad.GetValue(1));
					else
					{
						let trunc = mDAG.GetNode(ISD.TRUNCATE, ln00, ln00.GetType(0), extLoad);
						CombineTo(ln00, trunc, extLoad.GetValue(1));
					}
					return SDValue(n, 0);
					// Return N so it doesn't get rechecked!
				}
			}
		}
		// fold (zext (and/or/xor (shl/shr (load x), cst), cst)) ->
		//      (and/or/xor (shl/shr (zextload x), (zext cst)), (zext cst))
		let zExtLoad = CombineZExtLogicopShiftLoad(n);
		if (zExtLoad.IsValid)
			return zExtLoad;
		// Try to simplify (zext (zextload x)).
		let foldedExt = TryToFoldExtOfExtload(mDAG, this, mTLI, type, mLegalOperations, n, n0, LoadExtType.ZExtLoad);
		if (foldedExt.IsValid)
			return foldedExt;
		let v = FoldExtendedSignBitTest(n, mDAG, mLegalOperations);
		if (v.IsValid)
			return v;
		if (n0.Opcode == ISD.SETCC)
		{
			// Propagate fast-math-flags.
			let flagsInserter = scope SDFlagInserter(mDAG, n0.mNode.mFlags);
			// Only do this before legalize for now.
			if (!mLegalOperations && type.IsVector && (n0.Type.Scalar == MVT.i1))
			{
				let n00vt = n0[0].Type;
				if (GetSetCCResultType(n00vt) == n0.Type)
					return default;
				// We know that the # elements of the results is the same as the #
				// elements of the compare (and the # elements of the compare result for
				// that matter). Check to see that they are the same size. If so, we know
				// that the element size of the sext'd result matches the element size of
				// the compare operands.
				if (type.Bits == n00vt.Bits)
				{
					// zext(setcc) -> zext_in_reg(vsetcc) for vectors.
					let vSetCC = mDAG.GetNode(ISD.SETCC, loc, type, n0[0], n0[1], n0[2]);
					return mDAG.GetZeroExtendInReg(vSetCC, loc, n0.Type);
				}
				// If the desired elements are smaller or larger than the source
				// elements we can use a matching integer vector type and then
				// truncate/any extend followed by zext_in_reg.
				let matchingVectorType = n00vt.ChangeVectorElementTypeToInteger();
				let vsetCC = mDAG.GetNode(ISD.SETCC, loc, matchingVectorType, n0[0], n0[1], n0[2]);
				return mDAG.GetZeroExtendInReg(mDAG.GetAnyExtOrTrunc(vsetCC, loc, type), loc, n0.Type);
			}
			// zext(setcc x,y,cc) -> zext(select x, y, true, false, cc)
			let n0vt = n0.Type;
			let n00vt = n0[0].Type;
			let scc = SimplifySelectCC(loc, n0[0], n0[1], mDAG.GetBoolConstant(true, loc, n0vt, n00vt), mDAG.GetBoolConstant(false, loc, n0vt, n00vt),
				((CondCodeSDNode)n0[2].mNode).mCondition, true);
			if (scc.IsValid)
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, scc);
		}
		// (zext (shl (zext x), cst)) -> (shl (zext x), cst)
		if (((n0.Opcode == ISD.SHL) || (n0.Opcode == ISD.SRL)) && !mTLI.IsZExtFree(n0, type))
		{
			let shVal = n0[0];
			var shAmt = n0[1];
			if (let shAmtC = shAmt.mNode as ConstantSDNode)
			{
				if ((shVal.Opcode == ISD.ZERO_EXTEND) && n0.HasOneUse)
				{
					if (n0.Opcode == ISD.SHL)
					{
						// If the original shl may be shifting out bits, do not perform this
						// transformation.
						int knownZeroBits = shVal.Bits - shVal[0].Bits;
						if (shAmtC.APIntValue.UGt((uint64)knownZeroBits))
						{
							// If the shift is too large, then see if we can deduce that the
							// shift is safe anyway.
							// Check if the bits being shifted out are known to be zero.
							let knownShVal = mDAG.ComputeKnownBits(shVal);
							if (shAmtC.APIntValue.UGt((uint64)knownShVal.CountMinLeadingZeros))
								return default;
						}
					}
					// Ensure that the shift amount is wide enough for the shifted value.
					if (MathExtras.Log2Ceil((uint32)type.Bits) > shAmt.Bits)
						shAmt = mDAG.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, shAmt);
					return mDAG.GetNode(n0.Opcode, loc, type, mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, shVal), shAmt);
				}
			}
		}
		let newVSel = MatchVSelectOpSizesWithSetCC(n);
		if (newVSel.IsValid)
			return newVSel;
		let newCtPop = WidenCtPop(n, mDAG, loc);
		if (newCtPop.IsValid)
			return newCtPop;
		let v = WidenAbs(n, mDAG);
		if (v.IsValid)
			return v;
		let res = TryToFoldExtendSelectLoad(n, mTLI, mDAG, loc, mLevel);
		if (res.IsValid)
			return res;
		// CSE zext nneg with sext if the zext is not free.
		if (n.mFlags.Has(.NonNeg) && !mTLI.IsZExtFree(n0.Type, type))
		{
			let cseNode = mDAG.GetNodeIfExists(ISD.SIGN_EXTEND, n.mTypes, scope SDValue[](n0));
			if (cseNode != null)
				return SDValue(cseNode, 0);
		}
		return default;
	}

	SDValue VisitANYEXTEND(SDNode n)
	{
		var n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// aext(undef) = undef
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		let res = TryToFoldExtendOfConstant(n, loc, mTLI, mDAG, mLegalTypes);
		if (res.IsValid)
			return res;
		// fold (aext (aext x)) -> (aext x)
		// fold (aext (zext x)) -> (zext x)
		// fold (aext (sext x)) -> (sext x)
		if ((n0.Opcode == ISD.ANY_EXTEND) || (n0.Opcode == ISD.ZERO_EXTEND) || (n0.Opcode == ISD.SIGN_EXTEND))
		{
			SDNodeFlags flags = default;
			if (n0.Opcode == ISD.ZERO_EXTEND)
				flags = flags.With(.NonNeg, n0.mNode.mFlags.Has(.NonNeg));
			return mDAG.GetNode(n0.Opcode, loc, type, n0[0], flags);
		}
		// fold (aext (aext_extend_vector_inreg x)) -> (aext_extend_vector_inreg x)
		// fold (aext (zext_extend_vector_inreg x)) -> (zext_extend_vector_inreg x)
		// fold (aext (sext_extend_vector_inreg x)) -> (sext_extend_vector_inreg x)
		if ((n0.Opcode == ISD.ANY_EXTEND_VECTOR_INREG) || (n0.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG) || (n0.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG))
			return mDAG.GetNode(n0.Opcode, loc, type, n0[0]);
		// fold (aext (truncate (load x))) -> (aext (smaller load x))
		// fold (aext (truncate (srl (load x), c))) -> (aext (small load (x+c/n)))
		if (n0.Opcode == ISD.TRUNCATE)
		{
			let narrowLoad = ReduceLoadWidth(n0.mNode);
			if (narrowLoad.IsValid)
			{
				let oye = n0[0].mNode;
				if (narrowLoad.mNode != n0.mNode)
				{
					CombineTo(n0.mNode, narrowLoad);
					// CombineTo deleted the truncate, if needed, but not what's under it.
					AddToWorklist(oye);
				}
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// fold (aext (truncate x))
		if (n0.Opcode == ISD.TRUNCATE)
			return mDAG.GetAnyExtOrTrunc(n0[0], loc, type);
		// Fold (aext (and (trunc x), cst)) -> (and x, cst)
		// if the trunc is not free.
		if ((n0.Opcode == ISD.AND) && (n0[0].Opcode == ISD.TRUNCATE) && (n0[1].Opcode == ISD.Constant) && !mTLI.IsTruncateFree(n0[0][0], n0.Type))
		{
			let x = mDAG.GetAnyExtOrTrunc(n0[0][0], loc, type);
			let y = mDAG.GetNode(ISD.ANY_EXTEND, loc, type, n0[1]);
			return mDAG.GetNode(ISD.AND, loc, type, x, y);
		}
		// fold (aext (load x)) -> (aext (truncate (extload x)))
		// None of the supported targets knows how to perform load and any_ext
		// on vectors in one instruction, so attempt to fold to zext instead.
		if (type.IsVector)
		{
			// Try to simplify (zext (load x)).
			let foldedExt = TryToFoldExtOfLoad(mDAG, this, mTLI, type, mLegalOperations, n, n0, LoadExtType.ZExtLoad, ISD.ZERO_EXTEND);
			if (foldedExt.IsValid)
				return foldedExt;
		}
		else if (SDPattern.IsNonExtLoad(n0.mNode) && SDPattern.IsUnindexedLoad(n0.mNode) && mTLI.IsLoadExtLegalOrCustom(LoadExtType.ExtLoad, type, n0.Type))
		{
			var doXform = true;
			let setCCs = scope List<SDNode>();
			if (!n0.HasOneUse)
				doXform = ExtendUsesToFormExtLoad(type, n, n0, ISD.ANY_EXTEND, setCCs, mTLI);
			if (doXform)
			{
				let ln0 = (LoadSDNode)n0.mNode;
				let extLoad = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, type, ln0.Chain, ln0.BasePtr, n0.Type, ln0.mMMO);
				ExtendSetCCUses(setCCs, n0, extLoad, ISD.ANY_EXTEND);
				// If the load value is used only by N, replace it via CombineTo N.
				let noReplaceTrunc = n0.HasOneUse;
				CombineTo(n, extLoad);
				if (noReplaceTrunc)
				{
					mDAG.ReplaceAllUsesOfValueWith(SDValue(ln0, 1), extLoad.GetValue(1));
					RecursivelyDeleteUnusedNodes(ln0);
				}
				else
				{
					let trunc = mDAG.GetNode(ISD.TRUNCATE, n0, n0.Type, extLoad);
					CombineTo(ln0, trunc, extLoad.GetValue(1));
				}
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// fold (aext (zextload x)) -> (aext (truncate (zextload x)))
		// fold (aext (sextload x)) -> (aext (truncate (sextload x)))
		// fold (aext ( extload x)) -> (aext (truncate (extload  x)))
		if ((n0.Opcode == ISD.LOAD) && !SDPattern.IsNonExtLoad(n0.mNode) && SDPattern.IsUnindexedLoad(n0.mNode) && n0.HasOneUse)
		{
			let ln0 = (LoadSDNode)n0.mNode;
			let extType = ln0.ExtensionType;
			let memVT = ln0.mMemoryVT;
			if (!mLegalOperations || mTLI.IsLoadExtLegal(extType, type, memVT))
			{
				let extLoad = mDAG.GetExtLoad(extType, loc, type, ln0.Chain, ln0.BasePtr, memVT, ln0.mMMO);
				CombineTo(n, extLoad);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(ln0, 1), extLoad.GetValue(1));
				RecursivelyDeleteUnusedNodes(ln0);
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		if (n0.Opcode == ISD.SETCC)
		{
			// Propagate fast-math-flags.
			let flagsInserter = scope SDFlagInserter(mDAG, n0.mNode.mFlags);
			// For vectors:
			// aext(setcc) -> vsetcc
			// aext(setcc) -> truncate(vsetcc)
			// aext(setcc) -> aext(vsetcc)
			// Only do this before legalize for now.
			if (type.IsVector && !mLegalOperations)
			{
				let n00vt = n0[0].Type;
				if (GetSetCCResultType(n00vt) == n0.Type)
					return default;
				// We know that the # elements of the results is the same as the
				// # elements of the compare (and the # elements of the compare result
				// for that matter).  Check to see that they are the same size.  If so,
				// we know that the element size of the sext'd result matches the
				// element size of the compare operands.
				if (type.Bits == n00vt.Bits)
					return mDAG.GetSetCC(loc, type, n0[0], n0[1], ((CondCodeSDNode)n0[2].mNode).mCondition);
				// If the desired elements are smaller or larger than the source
				// elements we can use a matching integer vector type and then
				// truncate/any extend
				let matchingVectorType = n00vt.ChangeVectorElementTypeToInteger();
				let vsetCC = mDAG.GetSetCC(loc, matchingVectorType, n0[0], n0[1], ((CondCodeSDNode)n0[2].mNode).mCondition);
				return mDAG.GetAnyExtOrTrunc(vsetCC, loc, type);
			}
			// aext(setcc x,y,cc) -> select_cc x, y, 1, 0, cc
			let scc = SimplifySelectCC(loc, n0[0], n0[1], mDAG.GetConstant(1, loc, type), mDAG.GetConstant(0, loc, type), ((CondCodeSDNode)n0[2].mNode).mCondition,
				true);
			if (scc.IsValid)
				return scc;
		}
		let newCtPop = WidenCtPop(n, mDAG, loc);
		if (newCtPop.IsValid)
			return newCtPop;
		let res = TryToFoldExtendSelectLoad(n, mTLI, mDAG, loc, mLevel);
		if (res.IsValid)
			return res;
		return default;
	}

	SDValue VisitAssertExt(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		var n1 = n[1];
		let assertVT = ((VTSDNode)n1.mNode).mVT;
		// fold (assert?ext (assert?ext x, vt), vt) -> (assert?ext x, vt)
		if ((n0.Opcode == opcode) && (assertVT == ((VTSDNode)n0[1].mNode).mVT))
			return n0;
		if ((n0.Opcode == ISD.TRUNCATE) && n0.HasOneUse && (n0[0].Opcode == opcode))
		{
			// We have an assert, truncate, assert sandwich. Make one stronger assert
			// by asserting on the smallest asserted type to the larger source type.
			// This eliminates the later assert:
			// assert (trunc (assert X, i8) to iN), i1 --> trunc (assert X, i1) to iN
			// assert (trunc (assert X, i1) to iN), i8 --> trunc (assert X, i1) to iN
			SDLoc loc = n;
			let bigA = n0[0];
			let bigAAssertVT = ((VTSDNode)bigA[1].mNode).mVT;
			let minAssertVT = assertVT.BitsLT(bigAAssertVT) ? assertVT : bigAAssertVT;
			let minAssertVTVal = mDAG.GetValueType(minAssertVT);
			let newAssert = mDAG.GetNode(opcode, loc, bigA.Type, bigA[0], minAssertVTVal);
			return mDAG.GetNode(ISD.TRUNCATE, loc, n.GetType(0), newAssert);
		}
		// If we have (AssertZext (truncate (AssertSext X, iX)), iY) and Y is smaller
		// than X. Just move the AssertZext in front of the truncate and drop the
		// AssertSExt.
		if ((n0.Opcode == ISD.TRUNCATE) && n0.HasOneUse && (n0[0].Opcode == ISD.AssertSext) && (opcode == ISD.AssertZext))
		{
			let bigA = n0[0];
			let bigAAssertVT = ((VTSDNode)bigA[1].mNode).mVT;
			if (assertVT.BitsLT(bigAAssertVT))
			{
				SDLoc loc = n;
				let newAssert = mDAG.GetNode(opcode, loc, bigA.Type, bigA[0], n1);
				return mDAG.GetNode(ISD.TRUNCATE, loc, n.GetType(0), newAssert);
			}
		}
		if ((opcode == ISD.AssertZext) && (n0.Opcode == ISD.AND) && (n0[1].mNode is ConstantSDNode))
		{
			let mask = n0.GetConstantOperandAPInt(1);
			// If we have (AssertZext (and (AssertSext X, iX), M), iY) and Y is smaller
			// than X, and the And doesn't change the lower iX bits, we can move the
			// AssertZext in front of the And and drop the AssertSext.
			if ((n0[0].Opcode == ISD.AssertSext) && n0.HasOneUse)
			{
				let bigA = n0[0];
				let bigAAssertVT = ((VTSDNode)bigA[1].mNode).mVT;
				if (assertVT.BitsLT(bigAAssertVT) && (mask.CountTrailingOnes() >= bigAAssertVT.ScalarBits))
				{
					SDLoc loc = n;
					let newAssert = mDAG.GetNode(opcode, loc, n.GetType(0), bigA[0], n1);
					return mDAG.GetNode(ISD.AND, loc, n.GetType(0), newAssert, n0[1]);
				}
			}
			// Remove AssertZext entirely if the mask guarantees the assertion cannot
			// fail.
			// TODO: Use KB countMinLeadingZeros to handle non-constant masks?
			if (mask.IsIntN(assertVT.ScalarBits))
				return n0;
		}
		return default;
	}

	SDValue VisitAssertAlign(SDNode n)
	{
		SDLoc loc = n;
		let al = ((AssertAlignSDNode)n).mAlign;
		var n0 = n[0];
		// Fold (assertalign (assertalign x, AL0), AL1) ->
		// (assertalign x, max(AL0, AL1))
		if (let aan = n0.mNode as AssertAlignSDNode)
			return mDAG.GetAssertAlign(loc, n0[0], Math.Max(al, aan.mAlign));
		// In rare cases, there are trivial arithmetic ops in source operands. Sink
		// this assert down to source operands so that those arithmetic ops could be
		// exposed to the DAG combining.
		switch (n0.Opcode)
		{
		case ISD.ADD, ISD.PTRADD, ISD.SUB:
			let alignShift = MathExtras.Log2(al);
			var lhs = n0[0];
			var rhs = n0[1];
			let lhsAlignShift = mDAG.ComputeKnownBits(lhs).CountMinTrailingZeros;
			let rhsAlignShift = mDAG.ComputeKnownBits(rhs).CountMinTrailingZeros;
			if ((lhsAlignShift >= alignShift) || (rhsAlignShift >= alignShift))
			{
				if (lhsAlignShift < alignShift)
					lhs = mDAG.GetAssertAlign(loc, lhs, al);
				if (rhsAlignShift < alignShift)
					rhs = mDAG.GetAssertAlign(loc, rhs, al);
				return mDAG.GetNode(n0.Opcode, loc, n0.Type, lhs, rhs);
			}
		default:
			break;
		}
		return default;
	}

	/// If the result of a load is shifted/masked/truncated to an effectively
	/// narrower type, try to transform the load to a narrower type and/or
	/// use an extending load.
	SDValue ReduceLoadWidth(SDNode n)
	{
		int32 opc = n.mOpcode;
		var extType = LoadExtType.NonExtLoad;
		var n0 = n[0];
		let type = n.GetType(0);
		var extVT = type;
		// This transformation isn't valid for vector loads.
		if (type.IsVector)
			return default;
		// The ShAmt variable is used to indicate that we've consumed a right
		// shift. I.e. we want to narrow the width of the load by skipping to load the
		// ShAmt least significant bits.
		int shAmt = 0;
		// A special case is when the least significant bits from the load are masked
		// away, but using an AND rather than a right shift. HasShiftedOffset is used
		// to indicate that the narrowed load should be left-shifted ShAmt bits to get
		// the result.
		int shiftedOffset = 0;
		// Special case: SIGN_EXTEND_INREG is basically truncating to ExtVT then
		// extended to VT.
		if (opc == ISD.SIGN_EXTEND_INREG)
		{
			extType = LoadExtType.SExtLoad;
			extVT = ((VTSDNode)n[1].mNode).mVT;
		}
		else if ((opc == ISD.SRL) || (opc == ISD.SRA))
		{
			// Another special-case: SRL/SRA is basically zero/sign-extending a narrower
			// value, or it may be shifting a higher subword, half or byte into the
			// lowest bits.
			// Only handle shift with constant shift amount, and the shiftee must be a
			// load.
			let ln = n0.mNode as LoadSDNode;
			let n1c = n[1].mNode as ConstantSDNode;
			if ((n1c == null) || (ln == null))
				return default;
			// If the shift amount is larger than the memory type then we're not
			// accessing any of the loaded bytes.
			shAmt = (int)n1c.ZExtValue;
			let memoryWidth = (uint64)ln.mMemoryVT.ScalarBits;
			if (memoryWidth <= (uint64)shAmt)
				return default;
			// Attempt to fold away the SRL by using ZEXTLOAD and SRA by using SEXTLOAD.
			extType = (opc == ISD.SRL) ? LoadExtType.ZExtLoad : LoadExtType.SExtLoad;
			extVT = EVT.Integer((int)(memoryWidth - (uint64)shAmt));
			// If original load is a SEXTLOAD then we can't simply replace it by a
			// ZEXTLOAD (we could potentially replace it by a more narrow SEXTLOAD
			// followed by a ZEXT, but that is not handled at the moment). Similarly if
			// the original load is a ZEXTLOAD and we want to use a SEXTLOAD.
			if (((ln.ExtensionType == LoadExtType.SExtLoad) || (ln.ExtensionType == LoadExtType.ZExtLoad)) && (ln.ExtensionType != extType))
				return default;
		}
		else if (opc == ISD.AND)
		{
			// An AND with a constant mask is the same as a truncate + zero-extend.
			let andC = n[1].mNode as ConstantSDNode;
			if (andC == null)
				return default;
			let mask = andC.APIntValue;
			int activeBits = 0;
			if (mask.IsMask)
				activeBits = mask.CountTrailingOnes();
			else if (mask.GetShiftedMask(out shAmt, out activeBits))
				shiftedOffset = shAmt;
			else
				return default;
			extType = LoadExtType.ZExtLoad;
			extVT = EVT.Integer(activeBits);
		}
		// In case Opc==SRL we've already prepared ExtVT/ExtType/ShAmt based on doing
		// a right shift. Here we redo some of those checks, to possibly adjust the
		// ExtVT even further based on "a masking AND". We could also end up here for
		// other reasons (e.g. based on Opc==TRUNCATE) and that is why some checks
		// need to be done here as well.
		if ((opc == ISD.SRL) || (n0.Opcode == ISD.SRL))
		{
			let srl = (opc == ISD.SRL) ? SDValue(n, 0) : n0;
			// Bail out when the SRL has more than one use. This is done for historical
			// (undocumented) reasons. Maybe intent was to guard the AND-masking below
			// check below? And maybe it could be non-profitable to do the transform in
			// case the SRL has multiple uses and we get here with Opc!=ISD::SRL?
			// FIXME: Can't we just skip this check for the Opc==ISD::SRL case.
			if (!srl.HasOneUse)
				return default;
			// Only handle shift with constant shift amount, and the shiftee must be a
			// load.
			let ln = srl[0].mNode as LoadSDNode;
			let srl1c = srl[1].mNode as ConstantSDNode;
			if ((srl1c == null) || (ln == null))
				return default;
			// If the shift amount is larger than the input type then we're not
			// accessing any of the loaded bytes.  If the load was a zextload/extload
			// then the result of the shift+trunc is zero/undef (handled elsewhere).
			shAmt = (int)srl1c.ZExtValue;
			let memoryWidth = (uint64)ln.mMemoryVT.Bits;
			if ((uint64)shAmt >= memoryWidth)
				return default;
			// Because a SRL must be assumed to *need* to zero-extend the high bits
			// (as opposed to anyext the high bits), we can't combine the zextload
			// lowering of SRL and an sextload.
			if (ln.ExtensionType == LoadExtType.SExtLoad)
				return default;
			// Avoid reading outside the memory accessed by the original load (could
			// happened if we only adjust the load base pointer by ShAmt). Instead we
			// try to narrow the load even further. The typical scenario here is:
			//   (i64 (truncate (i96 (srl (load x), 64)))) ->
			//     (i64 (truncate (i96 (zextload (load i32 + offset) from i32))))
			if ((uint64)extVT.ScalarBits > (memoryWidth - (uint64)shAmt))
			{
				// Don't replace sextload by zextload.
				if (extType == LoadExtType.SExtLoad)
					return default;
				// Narrow the load.
				extType = LoadExtType.ZExtLoad;
				extVT = EVT.Integer((int)(memoryWidth - (uint64)shAmt));
			}
			// If the SRL is only used by a masking AND, we may be able to adjust
			// the ExtVT to make the AND redundant.
			let mask = srl.mNode.FirstUser;
			if (srl.HasOneUse && (mask.mOpcode == ISD.AND) && (mask[1].mNode is ConstantSDNode))
			{
				int offset = 0;
				int activeBits = 0;
				let shiftMask = mask.GetConstantOperandAPInt(1);
				if (shiftMask.IsMask)
				{
					let maskedVT = EVT.Integer(shiftMask.CountTrailingOnes());
					// If the mask is smaller, recompute the type.
					if ((extVT.ScalarBits > maskedVT.ScalarBits) && mTLI.IsLoadExtLegal(extType, srl.Type, maskedVT))
						extVT = maskedVT;
				}
				else if ((extType == LoadExtType.ZExtLoad) && shiftMask.GetShiftedMask(out offset, out activeBits) && ((offset + shAmt) < type.ScalarBits))
				{
					let maskedVT = EVT.Integer(activeBits);
					// If the mask is shifted we can use a narrower load and a shl to insert
					// the trailing zeros.
					if (((offset + activeBits) <= extVT.ScalarBits) && mTLI.IsLoadExtLegal(extType, srl.Type, maskedVT))
					{
						extVT = maskedVT;
						shAmt = offset + shAmt;
						shiftedOffset = offset;
					}
				}
			}
			n0 = srl[0];
		}
		// If the load is shifted left (and the result isn't shifted back right), we
		// can fold a truncate through the shift. The typical scenario is that N
		// points at a TRUNCATE here so the attempted fold is:
		//   (truncate (shl (load x), c))) -> (shl (narrow load x), c)
		// ShLeftAmt will indicate how much a narrowed load should be shifted left.
		int shLeftAmt = 0;
		if ((shAmt == 0) && (n0.Opcode == ISD.SHL) && n0.HasOneUse && (extVT == type) && mTLI.IsNarrowingProfitable(n, n0.Type, type))
		{
			if (let n01 = n0[1].mNode as ConstantSDNode)
			{
				shLeftAmt = (int)n01.ZExtValue;
				n0 = n0[0];
			}
		}
		// If we haven't found a load, we can't narrow it.
		if (!(n0.mNode is LoadSDNode))
			return default;
		let ln0 = (LoadSDNode)n0.mNode;
		// Reducing the width of a volatile load is illegal.  For atomics, we may be
		// able to reduce the width provided we never widen again. (see D66309)
		if (!ln0.IsSimple || !IsLegalNarrowLdSt(ln0, extType, ref extVT, shAmt))
			return default;
		int AdjustBigEndianShift(int shAmt)
		{
			int lvtStoreBits = ln0.mMemoryVT.StoreSizeInBits;
			int evtStoreBits = extVT.StoreSizeInBits;
			return (lvtStoreBits - evtStoreBits) - shAmt;
		}
		// We need to adjust the pointer to the load by ShAmt bits in order to load
		// the correct bytes.
		int ptrAdjustmentInBits = mDAG.mDataLayout.mBigEndian ? AdjustBigEndianShift(shAmt) : shAmt;
		uint64 ptrOff = (uint64)(ptrAdjustmentInBits / 8);
		SDLoc loc = ln0;
		// The original load itself didn't wrap, so an offset within it doesn't.
		let newPtr = mDAG.GetMemBasePlusOffset(ln0.BasePtr, ptrOff, loc, SDNodeFlags.NoUnsignedWrap);
		AddToWorklist(newPtr.mNode);
		SDValue load = default;
		if (extType == LoadExtType.NonExtLoad)
		{
			let oldRanges = ln0.Ranges;
			MDNode newRanges = null;
			// If LSBs are loaded and the truncated ConstantRange for the OldRanges
			// metadata is not the full-set for the new width then create a NewRanges
			// metadata for the truncated load
			if ((shAmt == 0) && (oldRanges != null))
			{
				let cr = ConstantRange.GetConstantRangeFromMetadata(oldRanges);
				int bitSize = type.ScalarBits;
				// It is possible for an 8-bit extending load with 8-bit range
				// metadata to be narrowed to an 8-bit load.  This guard is necessary to
				// ensure that truncation is strictly smaller.
				if (cr.BitWidth > bitSize)
				{
					let truncatedCR = cr.Truncate((uint32)bitSize);
					if (!truncatedCR.IsFullSet)
					{
						let context = mDAG.mContext;
						let boundType = context.GetInt(bitSize);
						newRanges = context.GetTuple(context.GetValueMetadata(context.GetInt(boundType, truncatedCR.Lower)),
							context.GetValueMetadata(context.GetInt(boundType, truncatedCR.Upper)));
					}
				}
				else if (cr.BitWidth == bitSize)
					newRanges = oldRanges;
			}
			load = mDAG.GetLoad(type, loc, ln0.Chain, newPtr, ln0.PointerInfo.WithOffset((int64)ptrOff), ln0.BaseAlign, ln0.mMMO.mFlags, ln0.AAInfo, newRanges);
		}
		else
		{
			load = mDAG.GetExtLoad(extType, loc, type, ln0.Chain, newPtr, ln0.PointerInfo.WithOffset((int64)ptrOff), extVT, ln0.BaseAlign, ln0.mMMO.mFlags,
				ln0.AAInfo);
		}
		// Replace the old load's chain with the new load's chain.
		let deadNodes = scope WorklistRemover(this);
		mDAG.ReplaceAllUsesOfValueWith(n0.GetValue(1), load.GetValue(1));
		// Shift the result left, if we've swallowed a left shift.
		var result = load;
		if (shLeftAmt != 0)
		{
			// If the shift amount is as large as the result size (but, presumably,
			// no larger than the source) then the useful bits of the result are
			// zero; we can't simply return the shortened shift, because the result
			// of that operation is undefined.
			if (shLeftAmt >= type.ScalarBits)
				result = mDAG.GetConstant(0, loc, type);
			else
				result = mDAG.GetNode(ISD.SHL, loc, type, result, mDAG.GetShiftAmountConstant((uint64)shLeftAmt, type, loc));
		}
		if (shiftedOffset != 0)
		{
			// We're using a shifted mask, so the load now has an offset. This means
			// that data has been loaded into the lower bytes than it would have been
			// before, so we need to shl the loaded data into the correct position in the
			// register.
			let shiftC = mDAG.GetConstant((uint64)shiftedOffset, loc, type);
			result = mDAG.GetNode(ISD.SHL, loc, type, result, shiftC);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result);
		}
		// Return the new loaded value.
		return result;
	}

	SDValue VisitSIGNEXTENDINREG(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		let extVT = ((VTSDNode)n1.mNode).mVT;
		int vtBits = type.ScalarBits;
		int extVTBits = extVT.ScalarBits;
		SDLoc loc = n;
		// sext_vector_inreg(undef) = 0 because the top bit will all be the same.
		if (n0.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (sext_in_reg c1) -> c1
		let c = mDAG.FoldConstantArithmetic(ISD.SIGN_EXTEND_INREG, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// If the input is already sign extended, just drop the extension.
		if (extVTBits >= mDAG.ComputeMaxSignificantBits(n0))
			return n0;
		// fold (sext_in_reg (sext_in_reg x, VT2), VT1) -> (sext_in_reg x, minVT) pt2
		if ((n0.Opcode == ISD.SIGN_EXTEND_INREG) && extVT.BitsLT(((VTSDNode)n0[1].mNode).mVT))
			return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, n0[0], n1);
		// fold (sext_in_reg (sext x)) -> (sext x)
		// fold (sext_in_reg (aext x)) -> (sext x)
		// if x is small enough or if we know that x has more than 1 sign bit and the
		// sign_extend_inreg is extending from one of them.
		if ((n0.Opcode == ISD.SIGN_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND))
		{
			let n00 = n0[0];
			int n00Bits = n00.ScalarBits;
			if (((n00Bits <= extVTBits) || (mDAG.ComputeMaxSignificantBits(n00) <= extVTBits)) &&
				(!mLegalOperations || mTLI.IsOperationLegal(ISD.SIGN_EXTEND, type)))
				return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, n00);
		}
		// fold (sext_in_reg (*_extend_vector_inreg x)) -> (sext_vector_inreg x)
		// if x is small enough or if we know that x has more than 1 sign bit and the
		// sign_extend_inreg is extending from one of them.
		if (SDPattern.IsExtVecInRegOpcode(n0.Opcode))
		{
			let n00 = n0[0];
			int n00Bits = n00.ScalarBits;
			let isZext = n0.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG;
			if (((n00Bits == extVTBits) || (!isZext && ((n00Bits < extVTBits) || (mDAG.ComputeMaxSignificantBits(n00) <= extVTBits)))) &&
				(!mLegalOperations || mTLI.IsOperationLegal(ISD.SIGN_EXTEND_VECTOR_INREG, type)))
				return mDAG.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, type, n00);
		}
		// fold (sext_in_reg (zext x)) -> (sext x)
		// iff we are extending the source sign bit.
		if (n0.Opcode == ISD.ZERO_EXTEND)
		{
			let n00 = n0[0];
			if ((n00.ScalarBits == extVTBits) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.SIGN_EXTEND, type)))
				return mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, n00);
		}
		// fold (sext_in_reg x) -> (zext_in_reg x) if the sign bit is known zero.
		if (mDAG.MaskedValueIsZero(n0, APInt.OneBit(vtBits, extVTBits - 1)))
			return mDAG.GetZeroExtendInReg(n0, loc, extVT);
		// fold operands of sext_in_reg based on knowledge that the top bits are not
		// demanded.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// fold (sext_in_reg (load x)) -> (smaller sextload x)
		// fold (sext_in_reg (srl (load x), c)) -> (smaller sextload (x+c/evtbits))
		let narrowLoad = ReduceLoadWidth(n);
		if (narrowLoad.IsValid)
			return narrowLoad;
		// fold (sext_in_reg (srl X, 24), i8) -> (sra X, 24)
		// fold (sext_in_reg (srl X, 23), i8) -> (sra X, 23) iff possible.
		// We already fold "(sext_in_reg (srl X, 25), i8) -> srl X, 25" above.
		if (n0.Opcode == ISD.SRL)
		{
			if (let shAmt = n0[1].mNode as ConstantSDNode)
			{
				if (shAmt.APIntValue.ULe((uint64)(vtBits - extVTBits)))
				{
					// We can turn this into an SRA iff the input to the SRL is already sign
					// extended enough.
					let inSignBits = mDAG.ComputeNumSignBits(n0[0]);
					if (((uint64)(vtBits - extVTBits) - shAmt.ZExtValue) < (uint64)inSignBits)
						return mDAG.GetNode(ISD.SRA, loc, type, n0[0], n0[1]);
				}
			}
		}
		// fold (sext_inreg (extload x)) -> (sextload x)
		// If sextload is not supported by target, we can only do the combine when
		// load has one use. Doing otherwise can block folding the extload with other
		// extends that the target does support.
		if (SDPattern.IsExtLoad(n0.mNode) && SDPattern.IsUnindexedLoad(n0.mNode) && (extVT == ((LoadSDNode)n0.mNode).mMemoryVT) && ((!mLegalOperations &&
			((LoadSDNode)n0.mNode).IsSimple && n0.HasOneUse) || mTLI.IsLoadExtLegal(LoadExtType.SExtLoad, type, extVT)))
		{
			let ln0 = (LoadSDNode)n0.mNode;
			let extLoad = mDAG.GetExtLoad(LoadExtType.SExtLoad, loc, type, ln0.Chain, ln0.BasePtr, extVT, ln0.mMMO);
			CombineTo(n, extLoad);
			CombineTo(n0.mNode, extLoad, extLoad.GetValue(1));
			AddToWorklist(extLoad.mNode);
			return SDValue(n, 0);
			// Return N so it doesn't get rechecked!
		}
		// fold (sext_inreg (zextload x)) -> (sextload x) iff load has one use
		if (SDPattern.IsZExtLoad(n0.mNode) && SDPattern.IsUnindexedLoad(n0.mNode) && n0.HasOneUse && (extVT == ((LoadSDNode)n0.mNode).mMemoryVT) && (!mLegalOperations &&
			((LoadSDNode)n0.mNode).IsSimple && mTLI.IsLoadExtLegal(LoadExtType.SExtLoad, type, extVT)))
		{
			let ln0 = (LoadSDNode)n0.mNode;
			let extLoad = mDAG.GetExtLoad(LoadExtType.SExtLoad, loc, type, ln0.Chain, ln0.BasePtr, extVT, ln0.mMMO);
			CombineTo(n, extLoad);
			CombineTo(n0.mNode, extLoad, extLoad.GetValue(1));
			return SDValue(n, 0);
			// Return N so it doesn't get rechecked!
		}
		// fold (sext_inreg (masked_load x)) -> (sext_masked_load x)
		// ignore it if the masked load is already sign extended
		let frozen = (n0.Opcode == ISD.FREEZE) && n0.HasOneUse;
		if (let ld = (frozen ? n0[0] : n0).mNode as MaskedLoadSDNode)
		{
			if ((extVT == ld.mMemoryVT) && ld.HasNUsesOfValue(1, 0) && (ld.ExtensionType != LoadExtType.NonExtLoad) &&
				mTLI.IsLoadExtLegal(LoadExtType.SExtLoad, type, extVT))
			{
				let extMaskedLoad = mDAG.GetMaskedLoad(type, loc, ld.Chain, ld.BasePtr, ld.Offset, ld.Mask, ld.PassThru, extVT, ld.mMMO, ld.AddressingMode,
					LoadExtType.SExtLoad, ld.IsExpandingLoad);
				CombineTo(n, frozen ? n0 : extMaskedLoad);
				CombineTo(ld, extMaskedLoad, extMaskedLoad.GetValue(1));
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// fold (sext_inreg (masked_gather x)) -> (sext_masked_gather x)
		if (let gn0 = n0.mNode as MaskedGatherSDNode)
		{
			if (SDValue(gn0, 0).HasOneUse && (extVT == gn0.mMemoryVT) && mTLI.IsVectorLoadExtDesirable(SDValue(n, 0)))
			{
				SDValue[?] ops = .(gn0.Chain, gn0.PassThru, gn0.Mask, gn0.BasePtr, gn0.Index, gn0.Scale);
				let extLoad = mDAG.GetMaskedGather(mDAG.GetVTList(type, MVT.Other), extVT, loc, ops, gn0.mMMO, gn0.IndexType, LoadExtType.SExtLoad);
				CombineTo(n, extLoad);
				CombineTo(n0.mNode, extLoad, extLoad.GetValue(1));
				AddToWorklist(extLoad.mNode);
				return SDValue(n, 0);
				// Return N so it doesn't get rechecked!
			}
		}
		// Form (sext_inreg (bswap >> 16)) or (sext_inreg (rotl (bswap) 16))
		if ((extVTBits <= 16) && (n0.Opcode == ISD.OR))
		{
			let bSwap = MatchBSwapHWordLow(n0.mNode, n0[0], n0[1], false);
			if (bSwap.IsValid)
				return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, bSwap, n1);
		}
		// Fold (iM_signext_inreg
		//        (extract_subvector (zext|anyext|sext iN_v to _) _)
		//        from iN)
		//      -> (extract_subvector (signext iN_v to iM))
		if ((n0.Opcode == ISD.EXTRACT_SUBVECTOR) && n0.HasOneUse && SDPattern.IsExtOpcode(n0[0].Opcode))
		{
			let innerExt = n0[0];
			let innerExtVT = innerExt.mNode.GetType(0);
			let extendee = innerExt.mNode[0];
			if ((extVTBits == extendee.Type.ScalarBits) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.SIGN_EXTEND, innerExtVT)))
			{
				let signExtExtendee = mDAG.GetNode(ISD.SIGN_EXTEND, loc, innerExtVT, extendee);
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, signExtExtendee, n0[1]);
			}
		}
		return default;
	}
}
