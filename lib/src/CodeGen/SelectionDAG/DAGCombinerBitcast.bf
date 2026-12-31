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
	SDNode GetBuildPairElt(SDNode n, int i)
	{
		let elt = n[i];
		if (elt.Opcode != ISD.MERGE_VALUES)
			return elt.mNode;
		return elt[elt.mResNo].mNode;
	}

	/// build_pair (load, load) -> load
	/// if load locations are consecutive.
	SDValue CombineConsecutiveLoads(SDNode n, EVT type)
	{
		var ld1 = GetBuildPairElt(n, 0) as LoadSDNode;
		var ld2 = GetBuildPairElt(n, 1) as LoadSDNode;
		// A BUILD_PAIR is always having the least significant part in elt 0 and the
		// most significant part in elt 1. So when combining into one large load, we
		// need to consider the endianness.
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(ld1, ld2);
		if ((ld1 == null) || (ld2 == null) || !SDPattern.IsNonExtLoad(ld1) || !SDPattern.IsNonExtLoad(ld2) || !ld1.HasOneUse || !ld2.HasOneUse ||
			(ld1.AddressSpace != ld2.AddressSpace))
			return default;
		int ld1Fast = 0;
		let ld1vt = ld1.GetType(0);
		int ld1Bytes = ld1vt.StoreSize;
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.LOAD, type)) && mDAG.AreNonVolatileConsecutiveLoads(ld2, ld1, ld1Bytes, 1) &&
			mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, type, ld1.mMMO, out ld1Fast) && (ld1Fast != 0))
			return mDAG.GetLoad(type, n, ld1.Chain, ld1.BasePtr, ld1.PointerInfo, ld1.Align);
		return default;
	}

	int GetPPCf128HiElementSelector(SelectionDAG dag) => dag.mDataLayout.mBigEndian ? 1 : 0;

	SDValue FoldBitcastedFPLogic(SDNode n, SelectionDAG dag, TargetLowering tli)
	{
		// If this is not a bitcast to an FP type or if the target doesn't have
		// IEEE754-compliant FP logic, we're done.
		let type = n.GetType(0);
		let n0 = n[0];
		let sourceVT = n0.Type;
		if (!type.IsFloatingPoint)
			return default;
		// TODO: Handle cases where the integer constant is a different scalar
		// bitwidth to the FP.
		if (type.ScalarBits != sourceVT.ScalarBits)
			return default;
		int32 fpOpcode = 0;
		APInt signMask = default;
		switch (n0.Opcode)
		{
		case ISD.AND:
			fpOpcode = ISD.FABS;
			signMask = ~APInt.SignedMin(sourceVT.ScalarBits);
		case ISD.XOR:
			fpOpcode = ISD.FNEG;
			signMask = APInt.SignedMin(sourceVT.ScalarBits);
		case ISD.OR:
			fpOpcode = ISD.FABS;
			signMask = APInt.SignedMin(sourceVT.ScalarBits);
		default:
			return default;
		}
		if (mLegalOperations && !tli.IsOperationLegal(fpOpcode, type))
			return default;
		// This needs to be the inverse of logic in foldSignChangeInBitcast.
		// FIXME: I don't think looking for bitcast intrinsically makes sense, but
		// removing this would require more changes.
		bool IsBitCastOrFree(SDValue op, EVT type)
		{
			if (SDMatch(op, m_BitCast(m_SpecificVT(type))))
				return true;
			return (fpOpcode == ISD.FABS) ? tli.IsFAbsFree(type) : tli.IsFNegFree(type);
		}
		// Fold (bitcast int (and (bitcast fp X to int), 0x7fff...) to fp) -> fabs X
		// Fold (bitcast int (xor (bitcast fp X to int), 0x8000...) to fp) -> fneg X
		// Fold (bitcast int (or (bitcast fp X to int), 0x8000...) to fp) ->
		//   fneg (fabs X)
		let logicOp0 = n0[0];
		let logicOp1 = SDPattern.IsConstOrConstSplat(n0[1], true);
		if ((logicOp1 != null) && (logicOp1.APIntValue == signMask) && IsBitCastOrFree(logicOp0, type))
		{
			let castOp0 = dag.GetNode(ISD.BITCAST, n, type, logicOp0);
			let fpOp = dag.GetNode(fpOpcode, n, type, castOp0);
			if (n0.Opcode == ISD.OR)
				return dag.GetNode(ISD.FNEG, n, type, fpOp);
			return fpOp;
		}
		return default;
	}

	SDValue VisitBITCAST(SDNode n)
	{
		var n0 = n[0];
		let type = n.GetType(0);
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		// If the input is a BUILD_VECTOR with all constant elements, fold this now.
		// Only do this before legalize types, unless both types are integer and the
		// scalar type is legal. Only do this before legalize ops, since the target
		// maybe depending on the bitcast.
		// First check to see if this is all constant.
		// TODO: Support FP bitcasts after legalize types.
		if (type.IsVector && (!mLegalTypes || (!mLegalOperations && type.IsInteger && n0.Type.IsInteger && mTLI.IsTypeLegal(type.Scalar))) &&
			(n0.Opcode == ISD.BUILD_VECTOR) && n0.mNode.HasOneUse && ((BuildVectorSDNode)n0.mNode).IsConstant)
			return mDAG.FoldConstantBuildVector((BuildVectorSDNode)n0.mNode, n, type.Scalar);
		// If the input is a constant, let getNode fold it.
		if (SDPattern.IsIntOrFPConstant(n0))
		{
			// If we can't allow illegal operations, we need to check that this is just
			// a fp -> int or int -> conversion and that the resulting operation will
			// be legal.
			if (!mLegalOperations || ((n0.mNode is ConstantSDNode) && type.IsFloatingPoint && !type.IsVector &&
				mTLI.IsOperationLegal(ISD.ConstantFP, type)) || ((n0.mNode is ConstantFPSDNode) && type.IsInteger && !type.IsVector &&
				mTLI.IsOperationLegal(ISD.Constant, type)))
			{
				let c = mDAG.GetBitcast(type, n0);
				if (c.mNode != n)
					return c;
			}
		}
		// (conv (conv x, t1), t2) -> (conv x, t2)
		if (n0.Opcode == ISD.BITCAST)
			return mDAG.GetBitcast(type, n0[0]);
		// fold (conv (logicop (conv x), (c))) -> (logicop x, (conv c))
		// iff the current bitwise logicop type isn't legal
		if (ISD.IsBitwiseLogicOp(n0.Opcode) && type.IsInteger && !mTLI.IsTypeLegal(n0[0].Type))
		{
			bool IsFreeBitcast(SDValue v) => ((v.Opcode == ISD.BITCAST) && (v[0].Type == type)) || (SDPattern.IsBuildVectorOfConstants(v.mNode) && v.mNode.HasOneUse);
			if (IsFreeBitcast(n0[0]) && IsFreeBitcast(n0[1]))
				return mDAG.GetNode(n0.Opcode, n, type, mDAG.GetBitcast(type, n0[0]), mDAG.GetBitcast(type, n0[1]));
		}
		// fold (conv (load x)) -> (load (conv*)x)
		// fold (conv (freeze (load x))) -> (freeze (load (conv*)x))
		// If the resultant load doesn't need a higher alignment than the original!
		SDValue CastLoad(SDValue n0, SDLoc loc)
		{
			var n0;
			if (!SDPattern.IsNormalLoad(n0.mNode) || !n0.HasOneUse)
				return default;
			// Do not remove the cast if the types differ in endian layout.
			if (mTLI.HasBigEndianPartOrdering(n0.Type, mDAG.mDataLayout) != mTLI.HasBigEndianPartOrdering(type, mDAG.mDataLayout))
				return default;
			// If the load is volatile, we only want to change the load type if the
			// resulting load is legal. Otherwise we might increase the number of
			// memory accesses. We don't care if the original type was legal or not
			// as we assume software couldn't rely on the number of accesses of an
			// illegal type.
			let ln0 = (LoadSDNode)n0.mNode;
			if ((mLegalOperations || !ln0.IsSimple) && !mTLI.IsOperationLegal(ISD.LOAD, type))
				return default;
			if (!mTLI.IsLoadBitCastBeneficial(n0.Type, type, mDAG, ln0.mMMO))
				return default;
			// If the range metadata type does not match the new memory
			// operation type, remove the range metadata.
			let md = ln0.Ranges;
			if (md != null)
			{
				if ((ConstantRange.GetConstantRangeFromMetadata(md).BitWidth != type.ScalarBits) || !type.IsInteger)
					ln0.mMMO.mRanges = null;
			}
			let load = mDAG.GetLoad(type, loc, ln0.Chain, ln0.BasePtr, ln0.mMMO);
			mDAG.ReplaceAllUsesOfValueWith(n0.GetValue(1), load.GetValue(1));
			return load;
		}
		let newLd = CastLoad(n0, n);
		if (newLd.IsValid)
			return newLd;
		if ((n0.Opcode == ISD.FREEZE) && n0.HasOneUse)
		{
			let newLd = CastLoad(n0[0], n);
			if (newLd.IsValid)
				return mDAG.GetFreeze(newLd);
		}
		let v = FoldBitcastedFPLogic(n, mDAG, mTLI);
		if (v.IsValid)
			return v;
		// fold (bitconvert (fneg x)) -> (xor (bitconvert x), signbit)
		// fold (bitconvert (fabs x)) -> (and (bitconvert x), (not signbit))
		// For ppc_fp128:
		// fold (bitcast (fneg x)) ->
		//     flipbit = signbit
		//     (xor (bitcast x) (build_pair flipbit, flipbit))
		// fold (bitcast (fabs x)) ->
		//     flipbit = (and (extract_element (bitcast x), 0), signbit)
		//     (xor (bitcast x) (build_pair flipbit, flipbit))
		// This often reduces constant pool loads.
		if ((((n0.Opcode == ISD.FNEG) && !mTLI.IsFNegFree(n0.Type)) || ((n0.Opcode == ISD.FABS) && !mTLI.IsFAbsFree(n0.Type))) && n0.mNode.HasOneUse &&
			type.IsInteger && !type.IsVector && !n0.Type.IsVector)
		{
			let newConv = mDAG.GetBitcast(type, n0[0]);
			AddToWorklist(newConv.mNode);
			SDLoc loc = n;
			if ((n0.Type == MVT.ppcf128) && !mLegalTypes)
			{
				let signBit = mDAG.GetConstant(APInt.SignedMin(type.Bits / 2), n0, MVT.i64);
				SDValue flipBit = default;
				if (n0.Opcode == ISD.FNEG)
				{
					flipBit = signBit;
					AddToWorklist(flipBit.mNode);
				}
				else
				{
					let hi = mDAG.GetNode(ISD.EXTRACT_ELEMENT, newConv, MVT.i64, newConv, mDAG.GetIntPtrConstant((uint64)GetPPCf128HiElementSelector(mDAG), newConv));
					AddToWorklist(hi.mNode);
					flipBit = mDAG.GetNode(ISD.AND, n0, MVT.i64, hi, signBit);
					AddToWorklist(flipBit.mNode);
				}
				let flipBits = mDAG.GetNode(ISD.BUILD_PAIR, n0, type, flipBit, flipBit);
				AddToWorklist(flipBits.mNode);
				return mDAG.GetNode(ISD.XOR, loc, type, newConv, flipBits);
			}
			let signBit = APInt.SignedMin(type.Bits);
			if (n0.Opcode == ISD.FNEG)
				return mDAG.GetNode(ISD.XOR, loc, type, newConv, mDAG.GetConstant(signBit, loc, type));
			return mDAG.GetNode(ISD.AND, loc, type, newConv, mDAG.GetConstant(~signBit, loc, type));
		}
		// fold (bitconvert (fcopysign cst, x)) ->
		//         (or (and (bitconvert x), sign), (and cst, (not sign)))
		// Note that we don't handle (copysign x, cst) because this can always be
		// folded to an fneg or fabs.
		// For ppc_fp128:
		// fold (bitcast (fcopysign cst, x)) ->
		//     flipbit = (and (extract_element
		//                     (xor (bitcast cst), (bitcast x)), 0),
		//                    signbit)
		//     (xor (bitcast cst) (build_pair flipbit, flipbit))
		if ((n0.Opcode == ISD.FCOPYSIGN) && n0.mNode.HasOneUse && (n0[0].mNode is ConstantFPSDNode) && type.IsInteger && !type.IsVector)
		{
			int origXWidth = n0[1].Bits;
			let intXVT = EVT.Integer(origXWidth);
			if (IsTypeLegal(intXVT))
			{
				var x = mDAG.GetBitcast(intXVT, n0[1]);
				AddToWorklist(x.mNode);
				// If X has a different width than the result/lhs, sext it or truncate it.
				int vtWidth = type.Bits;
				if (origXWidth < vtWidth)
				{
					x = mDAG.GetNode(ISD.SIGN_EXTEND, n, type, x);
					AddToWorklist(x.mNode);
				}
				else if (origXWidth > vtWidth)
				{
					// To get the sign bit in the right place, we have to shift it right
					// before truncating.
					SDLoc loc = x;
					x = mDAG.GetNode(ISD.SRL, loc, x.Type, x, mDAG.GetConstant((uint64)(origXWidth - vtWidth), loc, x.Type));
					AddToWorklist(x.mNode);
					x = mDAG.GetNode(ISD.TRUNCATE, x, type, x);
					AddToWorklist(x.mNode);
				}
				if ((n0.Type == MVT.ppcf128) && !mLegalTypes)
				{
					let signBit = APInt.SignedMin(type.Bits / 2);
					let cst = mDAG.GetBitcast(type, n0[0]);
					AddToWorklist(cst.mNode);
					let x = mDAG.GetBitcast(type, n0[1]);
					AddToWorklist(x.mNode);
					let xorResult = mDAG.GetNode(ISD.XOR, n0, type, cst, x);
					AddToWorklist(xorResult.mNode);
					let xorResult64 = mDAG.GetNode(ISD.EXTRACT_ELEMENT, xorResult, MVT.i64, xorResult, mDAG.GetIntPtrConstant((uint64)GetPPCf128HiElementSelector(mDAG),
						xorResult));
					AddToWorklist(xorResult64.mNode);
					let flipBit = mDAG.GetNode(ISD.AND, xorResult64, MVT.i64, xorResult64, mDAG.GetConstant(signBit, xorResult64, MVT.i64));
					AddToWorklist(flipBit.mNode);
					let flipBits = mDAG.GetNode(ISD.BUILD_PAIR, n0, type, flipBit, flipBit);
					AddToWorklist(flipBits.mNode);
					return mDAG.GetNode(ISD.XOR, n, type, cst, flipBits);
				}
				let signBit = APInt.SignedMin(type.Bits);
				x = mDAG.GetNode(ISD.AND, x, type, x, mDAG.GetConstant(signBit, x, type));
				AddToWorklist(x.mNode);
				var cst = mDAG.GetBitcast(type, n0[0]);
				cst = mDAG.GetNode(ISD.AND, cst, type, cst, mDAG.GetConstant(~signBit, cst, type));
				AddToWorklist(cst.mNode);
				return mDAG.GetNode(ISD.OR, n, type, x, cst);
			}
		}
		// bitconvert(build_pair(ld, ld)) -> ld iff load locations are consecutive.
		if (n0.Opcode == ISD.BUILD_PAIR)
		{
			let combineLD = CombineConsecutiveLoads(n0.mNode, type);
			if (combineLD.IsValid)
				return combineLD;
		}
		// int_vt (bitcast (vec_vt (scalar_to_vector elt_vt:x)))
		//   => int_vt (any_extend elt_vt:x)
		if ((n0.Opcode == ISD.SCALAR_TO_VECTOR) && type.IsScalarInteger)
		{
			let srcScalar = n0[0];
			if (srcScalar.Type.IsScalarInteger)
				return mDAG.GetNode(ISD.ANY_EXTEND, n, type, srcScalar);
		}
		// Remove double bitcasts from shuffles - this is often a legacy of
		// XformToShuffleWithZero being used to combine bitmaskings (of
		// float vectors bitcast to integer vectors) into shuffles.
		// bitcast(shuffle(bitcast(s0),bitcast(s1))) -> shuffle(s0,s1)
		if ((mLevel < CombineLevel.AfterLegalizeDAG) && mTLI.IsTypeLegal(type) && type.IsVector && (n0.mNode.mOpcode == ISD.VECTOR_SHUFFLE) && n0.HasOneUse &&
			(type.Count >= n0.Type.Count) && ((type.Count % n0.Type.Count) == 0))
		{
			let svn = (ShuffleVectorSDNode)n0.mNode;
			// If operands are a bitcast, peek through if it casts the original VT.
			// If operands are a constant, just bitcast back to original VT.
			SDValue PeekThroughBitcast(SDValue op)
			{
				if ((op.Opcode == ISD.BITCAST) && (op[0].Type == type))
					return op[0];
				if (op.IsUndef || IsAnyConstantBuildVector(op))
					return mDAG.GetBitcast(type, op);
				return default;
			}
			// FIXME: If either input vector is bitcast, try to convert the shuffle to
			// the result type of this bitcast. This would eliminate at least one
			// bitcast. See the transform in InstCombine.
			let sv0 = PeekThroughBitcast(n0.mNode[0]);
			let sv1 = PeekThroughBitcast(n0.mNode[1]);
			if (!(sv0.IsValid && sv1.IsValid))
				return default;
			int maskScale = type.Count / n0.Type.Count;
			let newMask = scope List<int32>();
			for (let m in svn.Mask)
			{
				for (int i = 0; i != maskScale; i++)
					newMask.Add((int32)((m < 0) ? -1 : ((m * maskScale) + i)));
			}
			let legalShuffle = mTLI.BuildLegalVectorShuffle(type, n, sv0, sv1, newMask, mDAG);
			if (legalShuffle.IsValid)
				return legalShuffle;
		}
		return default;
	}

	SDValue VisitBUILDPAIR(SDNode n)
	{
		let type = n.GetType(0);
		return CombineConsecutiveLoads(n, type);
	}

	SDValue VisitFREEZE(SDNode n)
	{
		var n0 = n[0];
		if (mDAG.IsGuaranteedNotToBeUndefOrPoison(n0, false))
			return n0;
		// If we have frozen and unfrozen users of N0, update so everything uses N.
		if (!n0.IsUndef && !n0.HasOneUse)
		{
			let frozenN0 = SDValue(n, 0);
			// Unfreeze all uses of N to avoid double deleting N from the CSE map.
			mDAG.ReplaceAllUsesOfValueWith(frozenN0, n0);
			mDAG.ReplaceAllUsesOfValueWith(n0, frozenN0);
			// ReplaceAllUsesOfValueWith will have also updated the use in N, thus
			// creating a cycle in a DAG. Let's undo that by mutating the freeze.
			mDAG.UpdateNodeOperands(n, n0);
			return frozenN0;
		}
		// We currently avoid folding freeze over SRA/SRL, due to the problems seen
		// with (freeze (assert ext)) blocking simplifications of SRA/SRL. See for
		// example https://reviews.llvm.org/D136529#4120959.
		if ((n0.Opcode == ISD.SRA) || (n0.Opcode == ISD.SRL))
			return default;
		// Fold freeze(op(x, ...)) -> op(freeze(x), ...).
		// Try to push freeze through instructions that propagate but don't produce
		// poison as far as possible. If an operand of freeze follows three
		// conditions 1) one-use, 2) does not produce poison, and 3) has all but one
		// guaranteed-non-poison operands (or is a BUILD_VECTOR or similar) then push
		// the freeze through to the operands that are not guaranteed non-poison.
		// NOTE: we will strip poison-generating flags, so ignore them here.
		if (mDAG.CanCreateUndefOrPoison(n0, false, false) || (n0.mNode.NumValues != 1) || !n0.mNode.HasOneUse)
			return default;
		// TOOD: we should always allow multiple operands, however this increases the
		// likelihood of infinite loops due to the ReplaceAllUsesOfValueWith call
		// below causing later nodes that share frozen operands to fold again and no
		// longer being able to confirm other operands are not poison due to recursion
		// depth limits on isGuaranteedNotToBeUndefOrPoison.
		let allowMultipleMaybePoisonOperands = (n0.Opcode == ISD.SELECT_CC) || (n0.Opcode == ISD.SETCC) || (n0.Opcode == ISD.BUILD_VECTOR) ||
			(n0.Opcode == ISD.INSERT_SUBVECTOR) || (n0.Opcode == ISD.BUILD_PAIR) || (n0.Opcode == ISD.VECTOR_SHUFFLE) || (n0.Opcode == ISD.CONCAT_VECTORS) ||
			(n0.Opcode == ISD.FMUL);
		// Avoid turning a BUILD_VECTOR that can be recognized as "all zeros", "all
		// ones" or "constant" into something that depends on FrozenUndef. We can
		// instead pick undef values to keep those properties, while at the same time
		// folding away the freeze.
		// If we implement a more general solution for folding away freeze(undef) in
		// the future, then this special handling can be removed.
		if (n0.Opcode == ISD.BUILD_VECTOR)
		{
			SDLoc loc = n0;
			let type = n0.Type;
			if (SDPattern.IsBuildVectorAllOnes(n0.mNode) && type.IsInteger)
				return mDAG.GetAllOnesConstant(loc, type);
			if (SDPattern.IsBuildVectorOfConstants(n0.mNode))
			{
				let newVecC = scope List<SDValue>();
				for (let op in n0.mNode.Operands)
					newVecC.Add(op.IsUndef ? mDAG.GetConstant(0, loc, op.Type) : op);
				return mDAG.GetBuildVector(type, loc, newVecC);
			}
		}
		let maybePoisonOperands = scope HashSet<SDValue>();
		let maybePoisonOperandNumbers = scope List<int32>();
		for (int opNo < n0.mNode.NumOperands)
		{
			let op = n0[opNo];
			if (mDAG.IsGuaranteedNotToBeUndefOrPoison(op, false))
				continue;
			let hadMaybePoisonOperands = !maybePoisonOperands.IsEmpty;
			let isNewMaybePoisonOperand = maybePoisonOperands.Add(op);
			if (isNewMaybePoisonOperand)
				maybePoisonOperandNumbers.Add((int32)opNo);
			if (!hadMaybePoisonOperands)
				continue;
			if (isNewMaybePoisonOperand && !allowMultipleMaybePoisonOperands)
			{
				// Multiple maybe-poison ops when not allowed - bail out.
				return default;
			}
		}
		// NOTE: the whole op may be not guaranteed to not be undef or poison because
		// it could create undef or poison due to it's poison-generating flags.
		// So not finding any maybe-poison operands is fine.
		for (let opNo in maybePoisonOperandNumbers)
		{
			// N0 can mutate during iteration, so make sure to refetch the maybe poison
			// operands via the operand numbers. The typical scenario is that we have
			// something like this
			//   t262: i32 = freeze t181
			//   t150: i32 = ctlz_zero_undef t262
			//   t184: i32 = ctlz_zero_undef t181
			//   t268: i32 = select_cc t181, Constant:i32<0>, t184, t186, setne:ch
			// When freezing the t181 operand we get t262 back, and then the
			// ReplaceAllUsesOfValueWith call will not only replace t181 by t262, but
			// also recursively replace t184 by t150.
			let maybePoisonOperand = n[0][opNo];
			// Don't replace every single UNDEF everywhere with frozen UNDEF, though.
			if (maybePoisonOperand.IsUndef)
				continue;
			// First, freeze each offending operand.
			let frozenMaybePoisonOperand = mDAG.GetFreeze(maybePoisonOperand);
			// Then, change all other uses of unfrozen operand to use frozen operand.
			mDAG.ReplaceAllUsesOfValueWith(maybePoisonOperand, frozenMaybePoisonOperand);
			if ((frozenMaybePoisonOperand.Opcode == ISD.FREEZE) && (frozenMaybePoisonOperand[0] == frozenMaybePoisonOperand))
			{
				// But, that also updated the use in the freeze we just created, thus
				// creating a cycle in a DAG. Let's undo that by mutating the freeze.
				mDAG.UpdateNodeOperands(frozenMaybePoisonOperand.mNode, maybePoisonOperand);
			}
			// This node has been merged with another.
			if (n.mOpcode == ISD.DELETED_NODE)
				return SDValue(n, 0);
		}
		// The whole node may have been updated, so the value we were holding
		// may no longer be valid. Re-fetch the operand we're `freeze`ing.
		n0 = n[0];
		// Finally, recreate the node, it's operands were updated to use
		// frozen operands, so we just need to use it's "original" operands.
		let ops = scope List<SDValue>(n0.mNode.Operands);
		// TODO: ISD::UNDEF and ISD::POISON should get separate handling, but best
		// leave for a future patch.
		for (var op in ref ops)
		{
			if (op.IsUndef)
				op = mDAG.GetFreeze(op);
		}
		SDLoc loc = n0;
		// Special case handling for ShuffleVectorSDNode nodes.
		if (let svn = n0.mNode as ShuffleVectorSDNode)
			return mDAG.GetVectorShuffle(n0.Type, loc, ops[0], ops[1], svn.Mask);
		// NOTE: this strips poison generating flags.
		// Folding freeze(op(x, ...)) -> op(freeze(x), ...) does not require nnan,
		// ninf, nsz, or fast.
		// However, contract, reassoc, afn, and arcp should be preserved,
		// as these fast-math flags do not introduce poison values.
		let srcFlags = n0.mNode.mFlags;
		SDNodeFlags safeFlags = default;
		safeFlags = safeFlags.With(.AllowContract, srcFlags.Has(.AllowContract));
		safeFlags = safeFlags.With(.AllowReassociation, srcFlags.Has(.AllowReassociation));
		safeFlags = safeFlags.With(.ApproximateFuncs, srcFlags.Has(.ApproximateFuncs));
		safeFlags = safeFlags.With(.AllowReciprocal, srcFlags.Has(.AllowReciprocal));
		return mDAG.GetNode(n0.Opcode, loc, n0.mNode.mTypes, ops, safeFlags);
	}
}
