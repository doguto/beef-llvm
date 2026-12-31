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
	public override Constant GetTargetConstantFromLoad(LoadSDNode ld)
	{
		return GetTargetConstantFromNode(ld);
	}

	public override bool IsTargetCanonicalSelect(SDNode n)
	{
		// Do not fold (vselect not(C), X, 0s) to (vselect C, Os, X)
		let cond = n[0];
		let rhs = n[2];
		let condVT = cond.Type;
		return (n.mOpcode == ISD.VSELECT) && mSubtarget.HasAVX512 && (condVT.Scalar == MVT.i1) && SDPattern.IsBuildVectorAllZeros(rhs.mNode);
	}

	static bool GetTargetShuffleMaskIndices(SDValue maskNode, int maskEltSizeInBits, List<uint64> rawMask, ref APInt undefElts)
	{
		// Extract the raw target constant bits.
		let eltBits = scope List<APInt>();
		if (!GetTargetConstantBitsFromNode(maskNode, maskEltSizeInBits, ref undefElts, eltBits, true, false))
			return false;
		// Insert the extracted elements into the mask.
		for (let elt in eltBits)
			rawMask.Add(elt.ZExtValue);
		return true;
	}

	static bool IsConstantPowerOf2(SDValue v, int eltSizeInBIts, bool allowUndefs)
	{
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (!GetTargetConstantBitsFromNode(v, eltSizeInBIts, ref undefElts, eltBits, allowUndefs, false))
			return false;
		var isPow2OrUndef = true;
		let e = eltBits.Count;
		for (int i = 0; i != e; i++)
			isPow2OrUndef &= undefElts[i] || eltBits[i].IsPowerOf2;
		return isPow2OrUndef;
	}

	/// Helper to attempt to return a cheaper, bit-inverted version of \p V.
	static SDValue IsNOT(SDValue v, SelectionDAG dag)
	{
		var v;
		// TODO: don't always ignore oneuse constraints.
		v = SDPattern.PeekThroughBitcasts(v);
		let type = v.Type;
		// Match not(xor X, -1) -> X.
		if ((v.Opcode == ISD.XOR) && (SDPattern.IsBuildVectorAllOnes(v[1].mNode) || SDPattern.IsAllOnesConstant(v[1])))
			return v[0];
		// Match not(extract_subvector(not(X)) -> extract_subvector(X).
		if ((v.Opcode == ISD.EXTRACT_SUBVECTOR) && (SDPattern.IsNullConstant(v[1]) || v[0].HasOneUse))
		{
			var not = IsNOT(v[0], dag);
			if (not.IsValid)
			{
				not = dag.GetBitcast(v[0].Type, not);
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, not, type, not, v[1]);
			}
		}
		// Match not(pcmpgt(C, X)) -> pcmpgt(X, C - 1).
		if ((v.Opcode == X86ISD.PCMPGT) && !SDPattern.IsBuildVectorAllZeros(v[0].mNode) && !SDPattern.IsBuildVectorAllOnes(v[0].mNode) && v[0].HasOneUse)
		{
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (GetTargetConstantBitsFromNode(v[0], v.ScalarBits, ref undefElts, eltBits) && !SDPattern.IsBuildVectorOfConstants(v[1].mNode))
			{
				// Don't fold min_signed_value -> (min_signed_value - 1)
				var minSigned = false;
				for (var elt in ref eltBits)
				{
					minSigned |= elt.IsSignedMin;
					elt -= 1;
				}
				if (!minSigned)
				{
					SDLoc loc = v;
					let type = v.SimpleType;
					return dag.GetNode(X86ISD.PCMPGT, loc, type, v[1], GetConstVector(eltBits, undefElts, type, dag, loc));
				}
			}
		}
		// Match not(concat_vectors(not(X), not(Y))) -> concat_vectors(X, Y).
		let catOps = scope List<SDValue>();
		if (CollectConcatOps(v.mNode, catOps, dag))
		{
			for (var catOp in ref catOps)
			{
				let notCat = IsNOT(catOp, dag);
				if (!notCat.IsValid)
					return default;
				catOp = dag.GetBitcast(catOp.Type, notCat);
			}
			return dag.GetNode(ISD.CONCAT_VECTORS, v, type, catOps);
		}
		// Match not(or(not(X),not(Y))) -> and(X, Y).
		if ((v.Opcode == ISD.OR) && dag.mTLI.IsTypeLegal(type) && v[0].HasOneUse && v[1].HasOneUse)
		{
			// TODO: Handle cases with single NOT operand -> ANDNP
			let op1 = IsNOT(v[1], dag);
			if (op1.IsValid)
			{
				let op0 = IsNOT(v[0], dag);
				if (op0.IsValid)
					return dag.GetNode(ISD.AND, v, type, dag.GetBitcast(type, op0), dag.GetBitcast(type, op1));
			}
		}
		return default;
	}

	/// Create a shuffle mask that matches the PACKSS/PACKUS truncation.
	/// A multi-stage pack shuffle mask is created by specifying NumStages > 1.
	/// Note: This ignores saturation, so inputs must be checked first.
	static void CreatePackShuffleMask(MVT type, List<int32> mask, bool unary, int numStages = 1)
	{
		let numElts = type.Count;
		int numLanes = type.Bits / 128;
		int numEltsPerLane = 128 / type.ScalarBits;
		int offset = unary ? 0 : numElts;
		int repetitions = 1 << (numStages - 1);
		int increment = 1 << numStages;
		for (int lane = 0; lane != numLanes; lane++)
		{
			for (int stage = 0; stage != repetitions; stage++)
			{
				for (int elt = 0; elt != numEltsPerLane; elt += increment)
					mask.Add((.)(elt + (lane * numEltsPerLane)));
				for (int elt = 0; elt != numEltsPerLane; elt += increment)
					mask.Add((.)((elt + (lane * numEltsPerLane)) + offset));
			}
		}
	}

	/// Split the demanded elts of a PACKSS/PACKUS node between its operands.
	static void GetPackDemandedElts(EVT type, APInt demandedElts, ref APInt demandedLHS, ref APInt demandedRHS)
	{
		int numLanes = type.Bits / 128;
		let numElts = demandedElts.Width;
		int numInnerElts = numElts / 2;
		int numEltsPerLane = numElts / numLanes;
		int numInnerEltsPerLane = numInnerElts / numLanes;
		demandedLHS = APInt.Zero(numInnerElts);
		demandedRHS = APInt.Zero(numInnerElts);
		// Map DemandedElts to the packed operands.
		for (int lane = 0; lane != numLanes; lane++)
		{
			for (int elt = 0; elt != numInnerEltsPerLane; elt++)
			{
				int outerIdx = (lane * numEltsPerLane) + elt;
				int innerIdx = (lane * numInnerEltsPerLane) + elt;
				if (demandedElts[outerIdx])
					demandedLHS.SetBit(innerIdx);
				if (demandedElts[outerIdx + numInnerEltsPerLane])
					demandedRHS.SetBit(innerIdx);
			}
		}
	}

	/// Split the demanded elts of a HADD/HSUB node between its operands.
	static void GetHorizDemandedElts(EVT type, APInt demandedElts, ref APInt demandedLHS, ref APInt demandedRHS)
	{
		VectorUtils.GetHorizDemandedEltsForFirstOperand(type.Bits, demandedElts, ref demandedLHS, ref demandedRHS);
		demandedLHS |= (demandedLHS << 1);
		demandedRHS |= (demandedRHS << 1);
	}

	/// Calculates the shuffle mask corresponding to the target-specific opcode.
	/// If the mask could be calculated, returns it in \p Mask, returns the shuffle
	/// operands in \p Ops, and returns true.
	/// Sets \p IsUnary to true if only one source is used. Note that this will set
	/// IsUnary for shuffles which use a single input multiple times, and in those
	/// cases it will adjust the mask to only have indices within that single input.
	/// It is an error to call this with non-empty Mask/Ops vectors.
	static bool GetTargetShuffleMask(SDValue n, bool allowSentinelZero, List<SDValue> ops, List<int32> mask, ref bool isUnary)
	{
		if (!IsTargetShuffle(n.Opcode))
			return false;
		let type = n.SimpleType;
		let numElems = type.Count;
		int maskEltSize = type.ScalarBits;
		let rawMask = scope List<uint64>();
		APInt rawUndefs = default;
		uint64 immN = 0;
		isUnary = false;
		var isFakeUnary = false;
		switch (n.Opcode)
		{
		case X86ISD.BLENDI:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeBLENDMask(numElems, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.SHUFP:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeSHUFPMask(numElems, maskEltSize, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.INSERTPS:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeINSERTPSMask((int)immN, mask, false);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.EXTRQI:
			if ((n[1].mNode is ConstantSDNode) && (n[2].mNode is ConstantSDNode))
			{
				int bitLen = (int)n.GetConstantOperand(1);
				int bitIdx = (int)n.GetConstantOperand(2);
				X86ShuffleDecode.DecodeEXTRQIMask(numElems, maskEltSize, bitLen, bitIdx, mask);
				isUnary = true;
			}
		case X86ISD.INSERTQI:
			if ((n[2].mNode is ConstantSDNode) && (n[3].mNode is ConstantSDNode))
			{
				int bitLen = (int)n.GetConstantOperand(2);
				int bitIdx = (int)n.GetConstantOperand(3);
				X86ShuffleDecode.DecodeINSERTQIMask(numElems, maskEltSize, bitLen, bitIdx, mask);
				isUnary = isFakeUnary = n[0] == n[1];
			}
		case X86ISD.UNPCKH:
			X86ShuffleDecode.DecodeUNPCKHMask(numElems, maskEltSize, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.UNPCKL:
			X86ShuffleDecode.DecodeUNPCKLMask(numElems, maskEltSize, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.MOVHLPS:
			X86ShuffleDecode.DecodeMOVHLPSMask(numElems, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.MOVLHPS:
			X86ShuffleDecode.DecodeMOVLHPSMask(numElems, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.VALIGN:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeVALIGNMask(numElems, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
			ops.Add(n[1]);
			ops.Add(n[0]);
		case X86ISD.PALIGNR:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePALIGNRMask(numElems, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
			ops.Add(n[1]);
			ops.Add(n[0]);
		case X86ISD.VSHLDQ:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePSLLDQMask(numElems, (int)immN, mask);
			isUnary = true;
		case X86ISD.VSRLDQ:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePSRLDQMask(numElems, (int)immN, mask);
			isUnary = true;
		case X86ISD.PSHUFD, X86ISD.VPERMILPI:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePSHUFMask(numElems, maskEltSize, (int)immN, mask);
			isUnary = true;
		case X86ISD.PSHUFHW:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePSHUFHWMask(numElems, (int)immN, mask);
			isUnary = true;
		case X86ISD.PSHUFLW:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodePSHUFLWMask(numElems, (int)immN, mask);
			isUnary = true;
		case X86ISD.VZEXT_MOVL:
			X86ShuffleDecode.DecodeZeroMoveLowMask(numElems, mask);
			isUnary = true;
		case X86ISD.VBROADCAST:
			if (n[0].Type == type)
			{
				X86ShuffleDecode.DecodeVectorBroadcast(numElems, mask);
				isUnary = true;
				break;
			}
			return false;
		case X86ISD.VPERMILPV:
			isUnary = true;
			let maskNode = n[1];
			if (GetTargetShuffleMaskIndices(maskNode, maskEltSize, rawMask, ref rawUndefs))
			{
				X86ShuffleDecode.DecodeVPERMILPMask(numElems, maskEltSize, rawMask, rawUndefs, mask);
				break;
			}
			return false;
		case X86ISD.PSHUFB:
			isUnary = true;
			let maskNode = n[1];
			if (GetTargetShuffleMaskIndices(maskNode, 8, rawMask, ref rawUndefs))
			{
				X86ShuffleDecode.DecodePSHUFBMask(rawMask, rawUndefs, mask);
				break;
			}
			return false;
		case X86ISD.VPERMI:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeVPERMMask(numElems, (int)immN, mask);
			isUnary = true;
		case X86ISD.MOVSS, X86ISD.MOVSD, X86ISD.MOVSH:
			X86ShuffleDecode.DecodeScalarMoveMask(numElems, false, mask);
		case X86ISD.VPERM2X128:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeVPERM2X128Mask(numElems, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.SHUF128:
			immN = n.GetConstantOperand(n.NumOperands - 1);
			X86ShuffleDecode.DecodeVSHUF64x2FamilyMask(numElems, maskEltSize, (int)immN, mask);
			isUnary = isFakeUnary = n[0] == n[1];
		case X86ISD.MOVSLDUP:
			X86ShuffleDecode.DecodeMOVSLDUPMask(numElems, mask);
			isUnary = true;
		case X86ISD.MOVSHDUP:
			X86ShuffleDecode.DecodeMOVSHDUPMask(numElems, mask);
			isUnary = true;
		case X86ISD.MOVDDUP:
			X86ShuffleDecode.DecodeMOVDDUPMask(numElems, mask);
			isUnary = true;
		case X86ISD.VPERMIL2:
			isUnary = isFakeUnary = n[0] == n[1];
			let maskNode = n[2];
			var ctrlNode = n[3];
			if (let ctrlOp = ctrlNode.mNode as ConstantSDNode)
			{
				int ctrlImm = (int)ctrlOp.ZExtValue;
				if (GetTargetShuffleMaskIndices(maskNode, maskEltSize, rawMask, ref rawUndefs))
				{
					X86ShuffleDecode.DecodeVPERMIL2PMask(numElems, maskEltSize, ctrlImm, rawMask, rawUndefs, mask);
					break;
				}
			}
			return false;
		case X86ISD.VPPERM:
			isUnary = isFakeUnary = n[0] == n[1];
			let maskNode = n[2];
			if (GetTargetShuffleMaskIndices(maskNode, 8, rawMask, ref rawUndefs))
			{
				X86ShuffleDecode.DecodeVPPERMMask(rawMask, rawUndefs, mask);
				break;
			}
			return false;
		case X86ISD.VPERMV:
			isUnary = true;
			// Unlike most shuffle nodes, VPERMV's mask operand is operand 0.
			ops.Add(n[1]);
			let maskNode = n[0];
			if (GetTargetShuffleMaskIndices(maskNode, maskEltSize, rawMask, ref rawUndefs))
			{
				X86ShuffleDecode.DecodeVPERMVMask(rawMask, rawUndefs, mask);
				break;
			}
			return false;
		case X86ISD.VPERMV3:
			isUnary = isFakeUnary = n[0] == n[2];
			// Unlike most shuffle nodes, VPERMV3's mask operand is the middle one.
			ops.Add(n[0]);
			ops.Add(n[2]);
			let maskNode = n[1];
			if (GetTargetShuffleMaskIndices(maskNode, maskEltSize, rawMask, ref rawUndefs))
			{
				X86ShuffleDecode.DecodeVPERMV3Mask(rawMask, rawUndefs, mask);
				break;
			}
			return false;
		case X86ISD.COMPRESS:
			let cmpVec = n[0];
			let passThru = n[1];
			let cmpMask = n[2];
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (!GetTargetConstantBitsFromNode(cmpMask, 1, ref undefElts, eltBits))
				return false;
			for (int i = 0; i != numElems; i++)
			{
				if (!(eltBits[i].IsZero))
					mask.Add((.)i);
			}
			while (mask.Count != numElems)
				mask.Add((.)(numElems + mask.Count));
			ops.Add(cmpVec);
			ops.Add(passThru);
			return true;
		case X86ISD.EXPAND:
			let expVec = n[0];
			let passThru = n[1];
			let expMask = n[2];
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (!GetTargetConstantBitsFromNode(expMask, 1, ref undefElts, eltBits))
				return false;
			int expIndex = 0;
			for (int i = 0; i != numElems; i++)
			{
				if (eltBits[i].IsZero)
					mask.Add((.)(i + numElems));
				else
					mask.Add((.)(expIndex++));
			}
			ops.Add(expVec);
			ops.Add(passThru);
			return true;
		default:
			Runtime.FatalError("unknown target shuffle node");
		}
		// Empty mask indicates the decode failed.
		if (mask.IsEmpty)
			return false;
		// Check if we're getting a shuffle mask with zero'd elements.
		if (!allowSentinelZero && IsAnyZero(mask))
			return false;
		// If we have a fake unary shuffle, the shuffle mask is spread across two
		// inputs that are actually the same node. Re-map the mask to always point
		// into the first input.
		if (isFakeUnary)
		{
			for (var m in ref mask)
			{
				if (m >= mask.Count)
					m -= (.)mask.Count;
			}
		}
		// If we didn't already add operands in the opcode-specific code, default to
		// adding 1 or 2 operands starting at 0.
		if (ops.IsEmpty)
		{
			ops.Add(n[0]);
			if (!isUnary || isFakeUnary)
				ops.Add(n[1]);
		}
		return true;
	}

	/// Wrapper for getTargetShuffleMask with InUnary;
	static bool GetTargetShuffleMask(SDValue n, bool allowSentinelZero, List<SDValue> ops, List<int32> mask)
	{
		bool isUnary = false;
		return GetTargetShuffleMask(n, allowSentinelZero, ops, mask, ref isUnary);
	}

	/// Compute whether each element of a shuffle is zeroable.
	/// A "zeroable" vector shuffle element is one which can be lowered to zero.
	/// Either it is an undef element in the shuffle mask, the element of the input
	/// referenced is undef, or the element of the input referenced is known to be
	/// zero. Many x86 shuffles can zero lanes cheaply and we often want to handle
	/// as many lanes with this technique as possible to simplify the remaining
	/// shuffle.
	static void ComputeZeroableShuffleElements(Span<int32> mask, SDValue v1, SDValue v2, ref APInt knownUndef, ref APInt knownZero)
	{
		var v1;
		var v2;
		let size = mask.Count;
		knownUndef = knownZero = APInt.Zero(size);
		v1 = SDPattern.PeekThroughBitcasts(v1);
		v2 = SDPattern.PeekThroughBitcasts(v2);
		let v1IsZero = SDPattern.IsBuildVectorAllZeros(v1.mNode);
		let v2IsZero = SDPattern.IsBuildVectorAllZeros(v2.mNode);
		int vectorSizeInBits = v1.Bits;
		int scalarSizeInBits = vectorSizeInBits / size;
		for (int i = 0; i < size; i++)
		{
			var m = mask[i];
			// Handle the easy cases.
			if (m < 0)
			{
				knownUndef.SetBit(i);
				continue;
			}
			if (((m >= 0) && (m < size) && v1IsZero) || ((m >= size) && v2IsZero))
			{
				knownZero.SetBit(i);
				continue;
			}
			// Determine shuffle input and normalize the mask.
			let v = (m < size) ? v1 : v2;
			m %= (.)size;
			// Currently we can only search BUILD_VECTOR for UNDEF/ZERO elements.
			if (v.Opcode != ISD.BUILD_VECTOR)
				continue;
			// If the BUILD_VECTOR has fewer elements then the bitcasted portion of
			// the (larger) source element must be UNDEF/ZERO.
			if ((size % v.NumOperands) == 0)
			{
				int scale = size / v.mNode.NumOperands;
				var op = v[m / scale];
				if (op.IsUndef)
					knownUndef.SetBit(i);
				if (IsZeroNode(op))
					knownZero.SetBit(i);
				else if (let cst = op.mNode as ConstantSDNode)
				{
					var val = cst.APIntValue;
					val = val.Extract(scalarSizeInBits, (m % scale) * scalarSizeInBits);
					if (val == 0)
						knownZero.SetBit(i);
				}
				else if (let cst = op.mNode as ConstantFPSDNode)
				{
					var val = cst.APFValue.mBits;
					val = val.Extract(scalarSizeInBits, (m % scale) * scalarSizeInBits);
					if (val == 0)
						knownZero.SetBit(i);
				}
				continue;
			}
			// If the BUILD_VECTOR has more elements then all the (smaller) source
			// elements must be UNDEF or ZERO.
			if ((v.NumOperands % size) == 0)
			{
				int scale = v.mNode.NumOperands / size;
				var allUndef = true;
				var allZero = true;
				for (int j = 0; j < scale; j++)
				{
					let op = v[(m * scale) + j];
					allUndef &= op.IsUndef;
					allZero &= IsZeroNode(op);
				}
				if (allUndef)
					knownUndef.SetBit(i);
				if (allZero)
					knownZero.SetBit(i);
				continue;
			}
		}
	}

	/// Decode a target shuffle mask and inputs and see if any values are
	/// known to be undef or zero from their inputs.
	/// Returns true if the target shuffle mask was decoded.
	/// FIXME: Merge this with computeZeroableShuffleElements?
	static bool GetTargetShuffleAndZeroables(SDValue n, List<int32> mask, List<SDValue> ops, ref APInt knownUndef, ref APInt knownZero)
	{
		bool isUnary = false;
		if (!IsTargetShuffle(n.Opcode))
			return false;
		let type = n.SimpleType;
		if (!GetTargetShuffleMask(n, true, ops, mask, ref isUnary))
			return false;
		let size = mask.Count;
		var v1 = ops[0];
		var v2 = isUnary ? v1 : ops[1];
		knownUndef = knownZero = APInt.Zero(size);
		v1 = SDPattern.PeekThroughBitcasts(v1);
		v2 = SDPattern.PeekThroughBitcasts(v2);
		int eltSizeInBits = type.Bits / size;
		// Extract known constant input data.
		APInt[2] undefSrcElts = ?;
		List<APInt>[2] srcEltBits = .(scope List<APInt>(), scope List<APInt>());
		bool[?] isSrcConstant = .(GetTargetConstantBitsFromNode(v1, eltSizeInBits, ref undefSrcElts[0], srcEltBits[0], true, false),
			GetTargetConstantBitsFromNode(v2, eltSizeInBits, ref undefSrcElts[1], srcEltBits[1], true, false));
		for (int i = 0; i < size; i++)
		{
			var m = mask[i];
			// Already decoded as cSentinelZero / cSentinelUndef.
			if (m < 0)
			{
				if (cSentinelUndef == m)
					knownUndef.SetBit(i);
				if (cSentinelZero == m)
					knownZero.SetBit(i);
				continue;
			}
			// Determine shuffle input and normalize the mask.
			int srcIdx = m / size;
			let v = (m < size) ? v1 : v2;
			m %= (.)size;
			// We are referencing an UNDEF input.
			if (v.IsUndef)
			{
				knownUndef.SetBit(i);
				continue;
			}
			// SCALAR_TO_VECTOR - only the first element is defined, and the rest UNDEF.
			// TODO: We currently only set UNDEF for integer types - floats use the same
			// registers as vectors and many of the scalar folded loads rely on the
			// SCALAR_TO_VECTOR pattern.
			if ((v.Opcode == ISD.SCALAR_TO_VECTOR) && ((size % v.Type.Count) == 0))
			{
				int scale = size / v.Type.Count;
				int idx = m / scale;
				if ((idx != 0) && !type.IsFloatingPoint)
					knownUndef.SetBit(i);
				else if ((idx == 0) && IsZeroNode(v[0]))
					knownZero.SetBit(i);
				continue;
			}
			// INSERT_SUBVECTOR - to widen vectors we often insert them into UNDEF
			// base vectors.
			if (v.Opcode == ISD.INSERT_SUBVECTOR)
			{
				let vec = v[0];
				let numVecElts = vec.Type.Count;
				if (vec.IsUndef && (size == numVecElts))
				{
					int idx = (int)v.GetConstantOperand(2);
					let numSubElts = v[1].Type.Count;
					if ((m < idx) || ((idx + numSubElts) <= m))
						knownUndef.SetBit(i);
				}
				continue;
			}
			// Attempt to extract from the source's constant bits.
			if (isSrcConstant[srcIdx])
			{
				if (undefSrcElts[srcIdx][m])
					knownUndef.SetBit(i);
				else if (srcEltBits[srcIdx][m] == 0)
					knownZero.SetBit(i);
			}
		}
		return true;
	}

	/// Replace target shuffle mask elements with known undef/zero sentinels.
	static void ResolveTargetShuffleFromZeroables(List<int32> mask, APInt knownUndef, APInt knownZero, bool resolveKnownZeros = true)
	{
		let numElts = mask.Count;
		for (int i = 0; i != numElts; i++)
		{
			if (knownUndef[i])
				mask[i] = cSentinelUndef;
			else if (resolveKnownZeros && knownZero[i])
				mask[i] = cSentinelZero;
		}
	}

	/// Extract target shuffle mask sentinel elements to known undef/zero bitmasks.
	static void ResolveZeroablesFromTargetShuffle(List<int32> mask, ref APInt knownUndef, ref APInt knownZero)
	{
		let numElts = mask.Count;
		knownUndef = knownZero = APInt.Zero(numElts);
		for (int i = 0; i != numElts; i++)
		{
			let m = mask[i];
			if (cSentinelUndef == m)
				knownUndef.SetBit(i);
			if (cSentinelZero == m)
				knownZero.SetBit(i);
		}
	}

	/// Attempt to create a shuffle mask from a VSELECT/BLENDV condition mask.
	static bool CreateShuffleMaskFromVSELECT(List<int32> mask, SDValue cond, bool isBLENDV = false)
	{
		let condVT = cond.Type;
		int eltSizeInBits = condVT.ScalarBits;
		let numElts = condVT.Count;
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (!GetTargetConstantBitsFromNode(cond, eltSizeInBits, ref undefElts, eltBits, true, false))
			return false;
		mask.Resize(numElts, cSentinelUndef);
		for (int i = 0; i != numElts; i++)
		{
			mask[i] = (.)i;
			// Arbitrarily choose from the 2nd operand if the select condition element
			// is undef.
			// TODO: Can we do better by matching patterns such as even/odd?
			if (undefElts[i] || (!isBLENDV && eltBits[i].IsZero) || (isBLENDV && eltBits[i].IsNegative == false))
				mask[i] += (.)numElts;
		}
		return true;
	}

	/// Attempt to decode ops that could be represented as a shuffle mask.
	/// The decoded shuffle mask may contain a different number of elements to the
	/// destination value type.
	/// TODO: Merge into getTargetShuffleInputs()
	static bool GetFauxShuffleMask(SDValue n, APInt demandedElts, List<int32> mask, List<SDValue> ops, SelectionDAG dag, int depth, bool resolveKnownElts)
	{
		var n;
		mask.Clear();
		ops.Clear();
		let type = n.SimpleType;
		var numElts = type.Count;
		int numSizeInBits = type.Bits;
		int numBitsPerElt = type.ScalarBits;
		if (((numBitsPerElt % 8) != 0) || ((numSizeInBits % 8) != 0))
			return false;
		int numSizeInBytes = numSizeInBits / 8;
		int numBytesPerElt = numBitsPerElt / 8;
		int32 opcode = n.Opcode;
		switch (opcode)
		{
		case ISD.VECTOR_SHUFFLE:
			// Don't treat ISD::VECTOR_SHUFFLE as a target shuffle so decode it here.
			let shuffleMask = ((ShuffleVectorSDNode)n.mNode).Mask;
			if (IsUndefOrInRange(shuffleMask, 0, 2 * numElts))
			{
				mask.AddRange(shuffleMask);
				ops.Add(n[0]);
				ops.Add(n[1]);
				return true;
			}
			return false;
		case ISD.AND, X86ISD.ANDNP:
			// Attempt to decode as a per-byte mask.
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			let n0 = n[0];
			let n1 = n[1];
			let isAndN = X86ISD.ANDNP == opcode;
			uint64 zeroMask = isAndN ? 255 : 0;
			if (!GetTargetConstantBitsFromNode(isAndN ? n0 : n1, 8, ref undefElts, eltBits, false, false))
				return false;
			// We can't assume an undef src element gives an undef dst - the other src
			// might be zero.
			let e = eltBits.Count;
			for (int i = 0; i != e; i++)
			{
				let byteBits = eltBits[i];
				if ((byteBits != 0) && (byteBits != 255))
					return false;
				mask.Add((.)((byteBits == zeroMask) ? cSentinelZero : i));
			}
			ops.Add(isAndN ? n1 : n0);
			return true;
		case ISD.OR:
			// Handle OR(SHUFFLE,SHUFFLE) case where one source is zero and the other
			// is a valid shuffle index.
			let n0 = SDPattern.PeekThroughBitcasts(n[0]);
			let n1 = SDPattern.PeekThroughBitcasts(n[1]);
			if (!n0.Type.IsVector || !n1.Type.IsVector)
				return false;
			let srcMask0 = scope List<int32>();
			let srcMask1 = scope List<int32>();
			let srcInputs0 = scope List<SDValue>();
			let srcInputs1 = scope List<SDValue>();
			let demand0 = APInt.AllOnes(n0.Type.Count);
			let demand1 = APInt.AllOnes(n1.Type.Count);
			if (!GetTargetShuffleInputs(n0, demand0, srcInputs0, srcMask0, dag, depth + 1, true) ||
				!GetTargetShuffleInputs(n1, demand1, srcInputs1, srcMask1, dag, depth + 1, true))
				return false;
			int maskSize = (int)Math.Max((uint64)srcMask0.Count, (uint64)srcMask1.Count);
			let mask0 = scope List<int32>();
			let mask1 = scope List<int32>();
			VectorUtils.NarrowShuffleMaskElts(maskSize / srcMask0.Count, srcMask0, mask0);
			VectorUtils.NarrowShuffleMaskElts(maskSize / srcMask1.Count, srcMask1, mask1);
			for (int i = 0; i != maskSize; i++)
			{
				// NOTE: Don't handle cSentinelUndef, as we can end up in infinite
				// loops converting between OR and BLEND shuffles due to
				// canWidenShuffleElements merging away undef elements, meaning we
				// fail to recognise the OR as the undef element isn't known zero.
				if ((mask0[i] == cSentinelZero) && (mask1[i] == cSentinelZero))
					mask.Add(cSentinelZero);
				else if (mask1[i] == cSentinelZero)
					mask.Add((.)i);
				else if (mask0[i] == cSentinelZero)
					mask.Add((.)(i + maskSize));
				else
					return false;
			}
			ops.Add(n[0]);
			ops.Add(n[1]);
			return true;
		case ISD.CONCAT_VECTORS:
			// Limit this to vXi64 vector cases to make the most of cross lane shuffles.
			let numSubElts = n[0].Type.Count;
			if (numBitsPerElt == 64)
			{
				let e = n.NumOperands;
				for (int i = 0; i != e; i++)
				{
					for (int m = 0; m != numSubElts; m++)
						mask.Add((.)((i * numElts) + m));
					ops.Add(n[i]);
				}
				return true;
			}
			return false;
		case ISD.INSERT_SUBVECTOR:
			let src = n[0];
			let sub = n[1];
			let subVT = sub.Type;
			var numSubElts = subVT.Count;
			var insertIdx = n.GetConstantOperand(2);
			// Subvector isn't demanded - just return the base vector.
			if (demandedElts.Extract(numSubElts, (int)insertIdx) == 0)
			{
				mask.Resize(numElts);
				Iota(mask, 0);
				ops.Add(src);
				return true;
			}
			// Handle CONCAT(SUB0, SUB1).
			// Limit to vXi64/splat cases to make the most of cross lane shuffles.
			if ((depth > 0) && (insertIdx == (uint64)numSubElts) && (numElts == (2 * numSubElts)) && (src.Opcode == ISD.INSERT_SUBVECTOR) && src[0].IsUndef &&
				(src[1].Type == subVT) && (src.GetConstantOperand(2) == 0) && ((numBitsPerElt == 64) || (src[1] == sub)) &&
				SDNode.AreOnlyUsersOf(SDNode[?](n.mNode, src.mNode), sub.mNode))
			{
				mask.Resize(numElts);
				Iota(((Span<int32>)mask).Slice(0, numSubElts), 0);
				Iota(((Span<int32>)mask).Slice(numSubElts), numElts);
				ops.Add(src[1]);
				ops.Add(sub);
				return true;
			}
			if (!n.mNode.IsOnlyUserOf(sub.mNode))
				return false;
			let subMask = scope List<int32>();
			let subInputs = scope List<SDValue>();
			let subSrc = SDPattern.PeekThroughOneUseBitcasts(sub);
			let subSrcVT = subSrc.Type;
			if (!subSrcVT.IsVector)
				return false;
			// Handle INSERT_SUBVECTOR(SRC0, EXTRACT_SUBVECTOR(SRC1)).
			if ((subSrc.Opcode == ISD.EXTRACT_SUBVECTOR) && (subSrc[0].Bits == numSizeInBits))
			{
				var extractIdx = subSrc.GetConstantOperand(1);
				let subSrcSrc = subSrc[0];
				let numSubSrcSrcElts = subSrcSrc.Type.Count;
				let maxElts = Math.Max(numElts, numSubSrcSrcElts);
				insertIdx *= (uint64)(maxElts / numElts);
				extractIdx *= (uint64)(maxElts / numSubSrcSrcElts);
				numSubElts *= maxElts / numElts;
				let srcIsUndef = src.IsUndef;
				for (int i = 0; i != maxElts; i++)
					mask.Add((.)(srcIsUndef ? cSentinelUndef : i));
				for (int i = 0; i != numSubElts; i++)
					mask[(int)insertIdx + i] = (.)(((uint64)(srcIsUndef ? 0 : maxElts) + extractIdx) + (uint64)i);
				if (!srcIsUndef)
					ops.Add(src);
				ops.Add(subSrcSrc);
				return true;
			}
			// Handle INSERT_SUBVECTOR(SRC0, SHUFFLE(SRC1)).
			let subDemand = APInt.AllOnes(subSrcVT.Count);
			if (!GetTargetShuffleInputs(subSrc, subDemand, subInputs, subMask, dag, depth + 1, resolveKnownElts))
				return false;
			// Subvector shuffle inputs must not be larger than the subvector.
			if (AnyOf(subInputs, scope (subInput) => subVT.Bits < subInput.Bits))
				return false;
			if (subMask.Count != numSubElts)
			{
				if ((numSubElts % subMask.Count) == 0)
				{
					int scale = numSubElts / subMask.Count;
					let scaledSubMask = scope List<int32>();
					VectorUtils.NarrowShuffleMaskElts(scale, subMask, scaledSubMask);
					subMask.Set(scaledSubMask);
				}
				else
				{
					int scale = subMask.Count / numSubElts;
					numSubElts = subMask.Count;
					numElts *= scale;
					insertIdx *= (uint64)scale;
				}
			}
			ops.Add(src);
			ops.AddRange(subInputs);
			if (SDPattern.IsBuildVectorAllZeros(src.mNode))
				AddRepeated(mask, numElts, cSentinelZero);
			else
			{
				for (int i = 0; i != numElts; i++)
					mask.Add((.)i);
			}
			for (int i = 0; i != numSubElts; i++)
			{
				var m = subMask[i];
				if (0 <= m)
				{
					int inputIdx = m / numSubElts;
					m = (.)((numElts * (1 + inputIdx)) + (m % numSubElts));
				}
				mask[i + (int)insertIdx] = m;
			}
			return true;
		case X86ISD.PINSRB, X86ISD.PINSRW, ISD.SCALAR_TO_VECTOR, ISD.INSERT_VECTOR_ELT:
			// Match against a insert_vector_elt/scalar_to_vector of an extract from a
			// vector, for matching src/dst vector types.
			var scl = n[(opcode == ISD.SCALAR_TO_VECTOR) ? 0 : 1];
			int dstIdx = 0;
			if (opcode != ISD.SCALAR_TO_VECTOR)
			{
				// Check we have an in-range constant insertion index.
				if (!(n[2].mNode is ConstantSDNode) || n.GetConstantOperandAPInt(2).UGe((uint64)numElts))
					return false;
				dstIdx = (int)n.GetConstantOperand(2);
				// Attempt to recognise an INSERT*(VEC, 0, DstIdx) shuffle pattern.
				if (IsZeroNode(scl))
				{
					ops.Add(n[0]);
					for (int i = 0; i != numElts; i++)
						mask.Add((.)((i == dstIdx) ? cSentinelZero : i));
					return true;
				}
			}
			// Peek through trunc/aext/zext/bitcast.
			// TODO: aext shouldn't require cSentinelZero padding.
			// TODO: handle shift of scalars.
			int minBitsPerElt = scl.ScalarBits;
			while ((scl.Opcode == ISD.TRUNCATE) || (scl.Opcode == ISD.ANY_EXTEND) || (scl.Opcode == ISD.ZERO_EXTEND) || ((scl.Opcode == ISD.BITCAST) &&
				(scl.ScalarBits == scl[0].ScalarBits)))
			{
				scl = scl[0];
				minBitsPerElt = Math.Min(minBitsPerElt, scl.ScalarBits);
			}
			if ((minBitsPerElt % 8) != 0)
				return false;
			// Attempt to find the source vector the scalar was extracted from.
			SDValue srcExtract = default;
			if (((scl.Opcode == ISD.EXTRACT_VECTOR_ELT) || (scl.Opcode == X86ISD.PEXTRW) || (scl.Opcode == X86ISD.PEXTRB)) && (scl[0].Bits == numSizeInBits))
				srcExtract = scl;
			if (!srcExtract.IsValid || !(srcExtract[1].mNode is ConstantSDNode))
				return false;
			let srcVec = srcExtract[0];
			let srcVT = srcVec.Type;
			if (!srcVT.Scalar.IsByteSized)
				return false;
			int srcIdx = (int)srcExtract.GetConstantOperand(1);
			int srcByte = srcIdx * (srcVT.ScalarBits / 8);
			int dstByte = dstIdx * numBytesPerElt;
			minBitsPerElt = Math.Min(minBitsPerElt, srcVT.ScalarBits);
			// Create 'identity' byte level shuffle mask and then add inserted bytes.
			if (opcode == ISD.SCALAR_TO_VECTOR)
			{
				ops.Add(srcVec);
				AddRepeated(mask, numSizeInBytes, cSentinelUndef);
			}
			else
			{
				ops.Add(srcVec);
				ops.Add(n[0]);
				for (int i = 0; i != numSizeInBytes; i++)
					mask.Add((.)(numSizeInBytes + i));
			}
			int minBytesPerElts = minBitsPerElt / 8;
			minBytesPerElts = Math.Min(minBytesPerElts, numBytesPerElt);
			for (int i = 0; i != minBytesPerElts; i++)
				mask[dstByte + i] = (.)(srcByte + i);
			for (var i = minBytesPerElts; i < numBytesPerElt; i++)
				mask[dstByte + i] = cSentinelZero;
			return true;
		case X86ISD.PACKSS, X86ISD.PACKUS:
			var n0 = n[0];
			var n1 = n[1];
			APInt eltsLHS = default;
			APInt eltsRHS = default;
			GetPackDemandedElts(type, demandedElts, ref eltsLHS, ref eltsRHS);
			// If we know input saturation won't happen (or we don't care for particular
			// lanes), we can treat this as a truncation shuffle.
			var offset0 = false;
			var offset1 = false;
			if (opcode == X86ISD.PACKSS)
			{
				if ((!(n0.IsUndef || eltsLHS.IsZero) && (dag.ComputeNumSignBits(n0, eltsLHS, depth + 1) <= numBitsPerElt)) || (!(n1.IsUndef || eltsRHS.IsZero) &&
					(dag.ComputeNumSignBits(n1, eltsRHS, depth + 1) <= numBitsPerElt)))
					return false;
				// We can't easily fold ASHR into a shuffle, but if it was feeding a
				// PACKSS then it was likely being used for sign-extension for a
				// truncation, so just peek through and adjust the mask accordingly.
				if ((n0.Opcode == X86ISD.VSRAI) && n.mNode.IsOnlyUserOf(n0.mNode) && (n0.GetConstantOperandAPInt(1) == ((uint64)numBitsPerElt)))
				{
					offset0 = true;
					n0 = n0[0];
				}
				if ((n1.Opcode == X86ISD.VSRAI) && n.mNode.IsOnlyUserOf(n1.mNode) && (n1.GetConstantOperandAPInt(1) == ((uint64)numBitsPerElt)))
				{
					offset1 = true;
					n1 = n1[0];
				}
			}
			else
			{
				let zeroMask = APInt.HighBitsSet(2 * numBitsPerElt, numBitsPerElt);
				if ((!(n0.IsUndef || eltsLHS.IsZero) && !dag.MaskedValueIsZero(n0, zeroMask, eltsLHS, depth + 1)) || (!(n1.IsUndef || eltsRHS.IsZero) &&
					!dag.MaskedValueIsZero(n1, zeroMask, eltsRHS, depth + 1)))
					return false;
			}
			let isUnary = n0 == n1;
			ops.Add(n0);
			if (!isUnary)
				ops.Add(n1);
			CreatePackShuffleMask(type, mask, isUnary);
			if (offset0 || offset1)
			{
				for (var m in ref mask)
				{
					if ((offset0 && IsInRange(m, 0, numElts)) || (offset1 && IsInRange(m, numElts, 2 * numElts)))
						m++;
				}
			}
			return true;
		case ISD.VSELECT, X86ISD.BLENDV:
			let cond = n[0];
			if (CreateShuffleMaskFromVSELECT(mask, cond, opcode == X86ISD.BLENDV))
			{
				ops.Add(n[1]);
				ops.Add(n[2]);
				return true;
			}
			return false;
		case X86ISD.VTRUNC:
			let src = n[0];
			let srcVT = src.Type;
			if (srcVT.Bits != numSizeInBits)
				return false;
			let numSrcElts = srcVT.Count;
			int numBitsPerSrcElt = srcVT.ScalarBits;
			int scale = numBitsPerSrcElt / numBitsPerElt;
			for (int i = 0; i != numSrcElts; i++)
				mask.Add((.)(i * scale));
			AddRepeated(mask, numElts - numSrcElts, cSentinelZero);
			ops.Add(src);
			return true;
		case ISD.SHL, ISD.SRL:
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			if (!GetTargetConstantBitsFromNode(n[1], numBitsPerElt, ref undefElts, eltBits, true, false))
				return false;
			// We can only decode 'whole byte' bit shifts as shuffles.
			for (int i = 0; i != numElts; i++)
			{
				if (demandedElts[i] && !undefElts[i] && ((eltBits[i].URem(8) != 0) || eltBits[i].UGe((uint64)numBitsPerElt)))
					return false;
			}
			AddRepeated(mask, numSizeInBytes, cSentinelUndef);
			ops.Add(n[0]);
			for (int i = 0; i != numElts; i++)
			{
				if (!demandedElts[i] || undefElts[i])
					continue;
				int byteShift = (int)(eltBits[i].ZExtValue / 8);
				int lo = i * numBytesPerElt;
				int hi = lo + numBytesPerElt;
				// Clear mask to all zeros and insert the shifted byte indices.
				for (int j = lo; j < hi; j++)
					mask[j] = cSentinelZero;
				if (ISD.SHL == opcode)
					Iota(((Span<int32>)mask).Slice(lo + byteShift, numBytesPerElt - byteShift), lo);
				else
					Iota(((Span<int32>)mask).Slice(lo, numBytesPerElt - byteShift), lo + byteShift);
			}
			return true;
		case X86ISD.VSHLI, X86ISD.VSRLI:
			let shiftVal = n.GetConstantOperand(1);
			// Out of range bit shifts are guaranteed to be zero.
			if ((uint64)numBitsPerElt <= shiftVal)
			{
				AddRepeated(mask, numElts, cSentinelZero);
				return true;
			}
			// We can only decode 'whole byte' bit shifts as shuffles.
			if ((shiftVal % 8) != 0)
				break;
			uint64 byteShift = shiftVal / 8;
			ops.Add(n[0]);
			// Clear mask to all zeros and insert the shifted byte indices.
			AddRepeated(mask, numSizeInBytes, cSentinelZero);
			if (X86ISD.VSHLI == opcode)
			{
				for (int i = 0; i != numSizeInBytes; i += numBytesPerElt)
				{
					for (int j = (int)byteShift; j != numBytesPerElt; j++)
						mask[i + j] = (.)((uint64)(i + j) - byteShift);
				}
			}
			else
			{
				for (int i = 0; i != numSizeInBytes; i += numBytesPerElt)
				{
					for (int j = (int)byteShift; j != numBytesPerElt; j++)
						mask[(i + j) - (int)byteShift] = (.)(i + j);
				}
			}
			return true;
		case X86ISD.VROTLI, X86ISD.VROTRI:
			// We can only decode 'whole byte' bit rotates as shuffles.
			let rotateVal = n.GetConstantOperandAPInt(1).URem((uint64)numBitsPerElt);
			if ((rotateVal % 8) != 0)
				return false;
			ops.Add(n[0]);
			int offset = (int)(rotateVal / 8);
			offset = (X86ISD.VROTLI == opcode) ? (numBytesPerElt - offset) : offset;
			for (int i = 0; i != numElts; i++)
			{
				int baseIdx = i * numBytesPerElt;
				for (int j = 0; j != numBytesPerElt; j++)
					mask.Add((.)(baseIdx + ((offset + j) % numBytesPerElt)));
			}
			return true;
		case X86ISD.VBROADCAST:
			var src = n[0];
			if (!src.SimpleType.IsVector)
			{
				if ((src.Opcode != ISD.EXTRACT_VECTOR_ELT) || !SDPattern.IsNullConstant(src[1]) || (src[0].Type.Scalar != type.Scalar))
					return false;
				src = src[0];
			}
			ops.Add(src);
			AddRepeated(mask, numElts, 0);
			return true;
		case ISD.SIGN_EXTEND_VECTOR_INREG:
			let src = n[0];
			let srcVT = src.Type;
			int numBitsPerSrcElt = srcVT.ScalarBits;
			// Extended source must be a simple vector.
			if (!srcVT.IsSimple || ((srcVT.Bits % 128) != 0) || ((numBitsPerSrcElt % 8) != 0))
				return false;
			// We can only handle all-signbits extensions.
			let demandedSrcElts = demandedElts.ZExtOrTrunc(srcVT.Count);
			if (dag.ComputeNumSignBits(src, demandedSrcElts) != numBitsPerSrcElt)
				return false;
			int scale = numBitsPerElt / numBitsPerSrcElt;
			for (int i = 0; i != numElts; i++)
				AddRepeated(mask, scale, (int32)i);
			ops.Add(src);
			return true;
		case ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG, ISD.ANY_EXTEND_VECTOR_INREG:
			let src = n[0];
			let srcVT = src.Type;
			// Extended source must be a simple vector.
			if (!srcVT.IsSimple || ((srcVT.Bits % 128) != 0) || ((srcVT.ScalarBits % 8) != 0))
				return false;
			let isAnyExtend = (ISD.ANY_EXTEND == opcode) || (ISD.ANY_EXTEND_VECTOR_INREG == opcode);
			X86ShuffleDecode.DecodeZeroExtendMask(srcVT.ScalarBits, numBitsPerElt, numElts, isAnyExtend, mask);
			ops.Add(src);
			return true;
		}
		return false;
	}

	/// Removes unused/repeated shuffle source inputs and adjusts the shuffle mask.
	static void ResolveTargetShuffleInputsAndMask(List<SDValue> inputs, List<int32> mask)
	{
		var inputs;
		let maskWidth = mask.Count;
		let usedInputs = scope List<SDValue>();
		let e = inputs.Count;
		for (int i = 0; i < e; i++)
		{
			int lo = usedInputs.Count * maskWidth;
			int hi = lo + maskWidth;
			// Strip UNDEF input usage.
			if (inputs[i].IsUndef)
			{
				for (var m in ref mask)
				{
					if ((lo <= m) && (m < hi))
						m = cSentinelUndef;
				}
			}
			// Check for unused inputs.
			if (NoneOf(mask, scope (i) => (lo <= i) && (i < hi)))
			{
				for (var m in ref mask)
				{
					if (lo <= m)
						m -= (.)maskWidth;
				}
				continue;
			}
			// Check for repeated inputs.
			var isRepeat = false;
			let ue = usedInputs.Count;
			for (int j = 0; j != ue; j++)
			{
				if (usedInputs[j] != inputs[i])
					continue;
				for (var m in ref mask)
				{
					if (lo <= m)
						m = (.)((m < hi) ? ((m - lo) + (j * maskWidth)) : (m - maskWidth));
				}
				isRepeat = true;
				break;
			}
			if (isRepeat)
				continue;
			usedInputs.Add(inputs[i]);
		}
		inputs.Set(usedInputs);
	}

	/// Calls getTargetShuffleAndZeroables to resolve a target shuffle mask's inputs
	/// and then sets the cSentinelUndef and cSentinelZero values.
	/// Returns true if the target shuffle mask was decoded.
	static bool GetTargetShuffleInputs(SDValue op, APInt demandedElts, List<SDValue> inputs, List<int32> mask, ref APInt knownUndef, ref APInt knownZero,
		SelectionDAG dag, int depth, bool resolveKnownElts)
	{
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return false;
		// Limit search depth.
		let type = op.Type;
		if (!type.IsSimple || !type.IsVector)
			return false;
		if (GetTargetShuffleAndZeroables(op, mask, inputs, ref knownUndef, ref knownZero))
		{
			if (resolveKnownElts)
				ResolveTargetShuffleFromZeroables(mask, knownUndef, knownZero);
			return true;
		}
		if (GetFauxShuffleMask(op, demandedElts, mask, inputs, dag, depth, resolveKnownElts))
		{
			ResolveZeroablesFromTargetShuffle(mask, ref knownUndef, ref knownZero);
			return true;
		}
		return false;
	}

	static bool GetTargetShuffleInputs(SDValue op, APInt demandedElts, List<SDValue> inputs, List<int32> mask, SelectionDAG dag, int depth, bool resolveKnownElts)
	{
		APInt knownUndef = default;
		APInt knownZero = default;
		return GetTargetShuffleInputs(op, demandedElts, inputs, mask, ref knownUndef, ref knownZero, dag, depth, resolveKnownElts);
	}

	static bool GetTargetShuffleInputs(SDValue op, List<SDValue> inputs, List<int32> mask, SelectionDAG dag, int depth = 0, bool resolveKnownElts = true)
	{
		let type = op.Type;
		if (!type.IsSimple || !type.IsVector)
			return false;
		let numElts = op.Type.Count;
		let demandedElts = APInt.AllOnes(numElts);
		return GetTargetShuffleInputs(op, demandedElts, inputs, mask, dag, depth, resolveKnownElts);
	}

	/// Attempt to create a scalar/subvector broadcast from the base MemSDNode.
	static SDValue GetBROADCASTLOAD(int32 opcode, SDLoc loc, EVT type, EVT memVT, MemSDNode mem, int offset, SelectionDAG dag)
	{
		// Ensure this is a simple (non-atomic, non-voltile), temporal read memop.
		if ((mem == null) || !mem.ReadsMemory || !mem.IsSimple || mem.IsNonTemporal)
			return default;
		let ptr = dag.GetMemBasePlusOffset(mem.BasePtr, (uint64)offset, loc);
		let tys = dag.GetVTList(type, MVT.Other);
		SDValue[?] ops = .(mem.Chain, ptr);
		let bcstLd = dag.GetMemIntrinsicNode(opcode, loc, tys, ops, memVT, GetPartOfAccess(dag, mem.mMMO, offset, memVT.StoreSize));
		dag.MakeEquivalentMemoryOrdering(SDValue(mem, 1), bcstLd.GetValue(1));
		return bcstLd;
	}

	/// Returns the scalar element that will make up the i'th
	/// element of the result of the vector shuffle.
	static SDValue GetShuffleScalarElt(SDValue op, int index, SelectionDAG dag, int depth)
	{
		var op;
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		// Limit search depth.
		let type = op.Type;
		int32 opcode = op.Opcode;
		let numElems = type.Count;
		// Recurse into ISD::VECTOR_SHUFFLE node to find scalars.
		if (let sv = op.mNode as ShuffleVectorSDNode)
		{
			let elt = sv.Mask[index];
			if (elt < 0)
				return dag.GetUndef(type.Scalar);
			let src = (elt < numElems) ? sv[0] : sv[1];
			return GetShuffleScalarElt(src, elt % numElems, dag, depth + 1);
		}
		// Recurse into target specific vector shuffles to find scalars.
		if (IsTargetShuffle(opcode))
		{
			let shufVT = type.Simple;
			let shufSVT = shufVT.Scalar;
			let numElems = shufVT.Count;
			let shuffleMask = scope List<int32>();
			let shuffleOps = scope List<SDValue>();
			if (!GetTargetShuffleMask(op, true, shuffleOps, shuffleMask))
				return default;
			let elt = shuffleMask[index];
			if (elt == cSentinelZero)
				return shufSVT.IsInteger ? dag.GetConstant(0, op, shufSVT) : dag.GetConstantFP(+0.0, op, shufSVT);
			if (elt == cSentinelUndef)
				return dag.GetUndef(shufSVT);
			let src = (elt < numElems) ? shuffleOps[0] : shuffleOps[1];
			return GetShuffleScalarElt(src, elt % numElems, dag, depth + 1);
		}
		// Recurse into insert_subvector base/sub vector to find scalars.
		if (opcode == ISD.INSERT_SUBVECTOR)
		{
			let vec = op[0];
			let sub = op[1];
			let subIdx = op.GetConstantOperand(2);
			let numSubElts = sub.Type.Count;
			if ((subIdx <= (uint64)index) && ((uint64)index < (subIdx + (uint64)numSubElts)))
				return GetShuffleScalarElt(sub, (int)((uint64)index - subIdx), dag, depth + 1);
			return GetShuffleScalarElt(vec, index, dag, depth + 1);
		}
		// Recurse into concat_vectors sub vector to find scalars.
		if (opcode == ISD.CONCAT_VECTORS)
		{
			let subVT = op[0].Type;
			let numSubElts = subVT.Count;
			uint64 subIdx = (uint64)(index / numSubElts);
			uint64 subElt = (uint64)(index % numSubElts);
			return GetShuffleScalarElt(op[(int)subIdx], (int)subElt, dag, depth + 1);
		}
		// Recurse into extract_subvector src vector to find scalars.
		if (opcode == ISD.EXTRACT_SUBVECTOR)
		{
			let src = op[0];
			let srcIdx = op.GetConstantOperand(1);
			return GetShuffleScalarElt(src, (int)((uint64)index + srcIdx), dag, depth + 1);
		}
		// We only peek through bitcasts of the same vector width.
		if (opcode == ISD.BITCAST)
		{
			let src = op[0];
			let srcVT = src.Type;
			if (srcVT.IsVector && (srcVT.Count == numElems))
				return GetShuffleScalarElt(src, index, dag, depth + 1);
			return default;
		}
		// Actual nodes that may contain scalar elements
		// For insert_vector_elt - either return the index matching scalar or recurse
		// into the base vector.
		if ((opcode == ISD.INSERT_VECTOR_ELT) && (op[2].mNode is ConstantSDNode))
		{
			if (op.GetConstantOperandAPInt(2) == ((uint64)index))
				return op[1];
			return GetShuffleScalarElt(op[0], index, dag, depth + 1);
		}
		if (opcode == ISD.SCALAR_TO_VECTOR)
			return (index == 0) ? op[0] : dag.GetUndef(type.Scalar);
		if (opcode == ISD.BUILD_VECTOR)
			return op[index];
		return default;
	}
}
