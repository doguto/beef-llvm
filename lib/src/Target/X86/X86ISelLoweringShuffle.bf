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
	static SDValue Lower1BitShuffleAsKSHIFTR(SDLoc loc, Span<int32> mask, MVT type, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Shuffle should be unary.
		if (!v2.IsUndef)
			return default;
		int shiftAmt = -1;
		let numElts = mask.Count;
		for (int i = 0; i != numElts; i++)
		{
			let m = mask[i];
			if (m < 0)
				continue;
			// The first non-undef element determines our shift amount.
			if (shiftAmt < 0)
			{
				shiftAmt = m - i;
				// Need to be shifting right.
				if (shiftAmt <= 0)
					return default;
			}
			// All non-undef elements must shift by the same amount.
			if (shiftAmt != (m - i))
				return default;
		}
		// Great we found a shift right.
		var res = WidenMaskVector(v1, false, subtarget, dag, loc);
		res = dag.GetNode(X86ISD.KSHIFTR, loc, res.Type, res, dag.GetTargetConstant((uint64)shiftAmt, loc, MVT.i8));
		return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
	}

	/// Determine if this shuffle can be implemented with a KSHIFT instruction.
	/// Returns the shift amount if possible or -1 if not. This is a simplified
	/// version of matchShuffleAsShift.
	static int Match1BitShuffleAsKSHIFT(ref int32 opcode, Span<int32> mask, int maskOffset, APInt zeroable)
	{
		let size = mask.Count;
		bool CheckZeros(int shift, bool left)
		{
			for (int j = 0; j < shift; j++)
			{
				if (!(zeroable[j + (left ? 0 : (size - shift))]))
					return false;
			}
			return true;
		}
		bool MatchShift(int shift, bool left)
		{
			int pos = left ? shift : 0;
			int low = left ? 0 : shift;
			int len = size - shift;
			return IsSequentialOrUndefInRange(mask, pos, len, low + maskOffset);
		}
		for (int shift = 1; shift != size; shift++)
		{
			for (let left in bool[?](true, false))
			{
				if (CheckZeros(shift, left) && MatchShift(shift, left))
				{
					opcode = left ? X86ISD.KSHIFTL : X86ISD.KSHIFTR;
					return shift;
				}
			}
		}
		return -1;
	}

	/// Lower vXi1 vector shuffles.
	/// There is no a dedicated instruction on AVX-512 that shuffles the masks.
	/// The only way to shuffle bits is to sign-extend the mask vector to SIMD
	/// vector, shuffle and then truncate it back.
	static SDValue Lower1BitShuffle(SDLoc loc, Span<int32> mask, MVT type, SDValue v1, SDValue v2, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		let numElts = mask.Count;
		int numV2Elements = CountIf(mask, scope (m) => m >= numElts);
		// Try to recognize shuffles that are just padding a subvector with zeros.
		int subvecElts = 0;
		int src = -1;
		for (int i = 0; i != numElts; i++)
		{
			if (mask[i] >= 0)
			{
				// Grab the source from the first valid mask. All subsequent elements need
				// to use this same source.
				if (src < 0)
					src = mask[i] / numElts;
				if ((src != (mask[i] / numElts)) || ((mask[i] % numElts) != i))
					break;
			}
			subvecElts++;
		}
		// Clip to a power 2.
		subvecElts = BitFloor(subvecElts);
		// Make sure the number of zeroable bits in the top at least covers the bits
		// not covered by the subvector.
		if (zeroable.CountLeadingOnes() >= (numElts - subvecElts))
		{
			let extractVT = MVT.Vector(MVT.i1, subvecElts);
			let extract = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, extractVT, (src == 0) ? v1 : v2, dag.GetVectorIdxConstant(0, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, dag.GetConstant(0, loc, type), extract, dag.GetVectorIdxConstant(0, loc));
		}
		// Try a simple shift right with undef elements. Later we'll try with zeros.
		let shift = Lower1BitShuffleAsKSHIFTR(loc, mask, type, v1, v2, subtarget, dag);
		if (shift.IsValid)
			return shift;
		// Try to match KSHIFTs.
		int offset = 0;
		for (let v in SDValue[?](v1, v2))
		{
			int32 opcode = 0;
			var shiftAmt = Match1BitShuffleAsKSHIFT(ref opcode, mask, offset, zeroable);
			if (shiftAmt >= 0)
			{
				var res = WidenMaskVector(v, false, subtarget, dag, loc);
				let wideVT = res.SimpleType;
				// Widened right shifts need two shifts to ensure we shift in zeroes.
				if ((opcode == X86ISD.KSHIFTR) && (wideVT != type))
				{
					let wideElts = wideVT.Count;
					// Shift left to put the original vector in the MSBs of the new size.
					res = dag.GetNode(X86ISD.KSHIFTL, loc, wideVT, res, dag.GetTargetConstant((uint64)(wideElts - numElts), loc, MVT.i8));
					// Increase the shift amount to account for the left shift.
					shiftAmt += wideElts - numElts;
				}
				res = dag.GetNode(opcode, loc, wideVT, res, dag.GetTargetConstant((uint64)shiftAmt, loc, MVT.i8));
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
			}
			offset += numElts;
			// Increment for next iteration.
		}
		// If we're performing an unary shuffle on a SETCC result, try to shuffle the
		// ops instead.
		// TODO: What other unary shuffles would benefit from this?
		if ((numV2Elements == 0) && (v1.Opcode == ISD.SETCC) && v1.mNode.HasOneUse)
		{
			let op0 = v1[0];
			let op1 = v1[1];
			let cc = ((CondCodeSDNode)v1[2].mNode).mCondition;
			let opVT = op0.Type;
			if ((opVT.ScalarBits >= 32) || IsBroadcastShuffleMask(mask))
			{
				return dag.GetSetCC(loc, type, dag.GetVectorShuffle(opVT, loc, op0, dag.GetUndef(opVT), mask), dag.GetVectorShuffle(opVT, loc, op1, dag.GetUndef(opVT),
					mask), cc);
			}
		}
		MVT extVT = default;
		switch (type)
		{
		case MVT.v2i1:
			extVT = MVT.v2i64;
		case MVT.v4i1:
			extVT = MVT.v4i32;
		case MVT.v8i1:
			extVT = subtarget.HasVLX ? MVT.v8i32 : MVT.v8i64;
		case MVT.v16i1:
			extVT = subtarget.CanExtendTo512DQ ? MVT.v16i32 : MVT.v16i16;
		case MVT.v32i1:
			extVT = subtarget.CanExtendTo512BW ? MVT.v32i16 : MVT.v32i8;
		case MVT.v64i1:
			if (!subtarget.UseBWIRegs)
				return default;
			extVT = MVT.v64i8;
		default:
			Runtime.FatalError("Expected a vector of i1 elements");
		}
		v1 = dag.GetNode(ISD.SIGN_EXTEND, loc, extVT, v1);
		v2 = dag.GetNode(ISD.SIGN_EXTEND, loc, extVT, v2);
		let shuffle = dag.GetVectorShuffle(extVT, loc, v1, v2, mask);
		// i1 was sign extended we can use X86ISD::CVT2MASK.
		let numElems = type.Count;
		if ((subtarget.HasBWI && (numElems >= 32)) || (subtarget.HasDQI && (numElems < 32)))
			return dag.GetSetCC(loc, type, dag.GetConstant(0, loc, extVT), shuffle, CondCode.SETGT);
		return dag.GetNode(ISD.TRUNCATE, loc, type, shuffle);
	}

	/// Helper function that returns true if the shuffle mask should be
	/// commuted to improve canonicalization.
	static bool CanonicalizeShuffleMaskWithCommute(Span<int32> mask)
	{
		let numElements = mask.Count;
		int numV1Elements = 0;
		int numV2Elements = 0;
		for (let m in mask)
		{
			if (m < 0)
				continue;
			else if (m < numElements)
				numV1Elements++;
			else
				numV2Elements++;
		}
		// Commute the shuffle as needed such that more elements come from V1 than
		// V2. This allows us to match the shuffle pattern strictly on how many
		// elements come from V1 without handling the symmetric cases.
		if (numV2Elements > numV1Elements)
			return true;
		if (numV2Elements == 0)
			return false;
		// When the number of V1 and V2 elements are the same, try to minimize the
		// number of uses of V2 in the low half of the vector. When that is tied,
		// ensure that the sum of indices for V1 is equal to or lower than the sum
		// indices for V2. When those are equal, try to ensure that the number of odd
		// indices for V1 is lower than the number of odd indices for V2.
		if (numV1Elements == numV2Elements)
		{
			int lowV1Elements = 0;
			int lowV2Elements = 0;
			for (let m in mask.Slice(0, numElements / 2))
			{
				if (m >= numElements)
					lowV2Elements++;
				else if (m >= 0)
					lowV1Elements++;
			}
			if (lowV2Elements > lowV1Elements)
				return true;
			if (lowV2Elements == lowV1Elements)
			{
				int sumV1Indices = 0;
				int sumV2Indices = 0;
				let size = mask.Count;
				for (int i = 0; i < size; i++)
				{
					if (mask[i] >= numElements)
						sumV2Indices += i;
					else if (mask[i] >= 0)
						sumV1Indices += i;
				}
				if (sumV2Indices < sumV1Indices)
					return true;
				if (sumV2Indices == sumV1Indices)
				{
					int numV1OddIndices = 0;
					int numV2OddIndices = 0;
					let size = mask.Count;
					for (int i = 0; i < size; i++)
					{
						if (mask[i] >= numElements)
							numV2OddIndices += i % 2;
						else if (mask[i] >= 0)
							numV1OddIndices += i % 2;
					}
					if (numV2OddIndices < numV1OddIndices)
						return true;
				}
			}
		}
		return false;
	}

	static bool CanCombineAsMaskOperation(SDValue v, X86Subtarget subtarget)
	{
		if (!subtarget.HasAVX512)
			return false;
		if (!v.Type.IsSimple)
			return false;
		let type = v.SimpleType.Scalar;
		if (((type == MVT.i16) || (type == MVT.i8)) && !subtarget.HasBWI)
			return false;
		// If vec width < 512, widen i8/i16 even with BWI as blendd/blendps/blendpd
		// are preferable to blendw/blendvb/masked-mov.
		if (((type == MVT.i16) || (type == MVT.i8)) && (v.SimpleType.Bits < 512))
			return false;
		bool HasMaskOperation(SDValue v)
		{
			// TODO: Currently we only check limited opcode. We probably extend
			// it to all binary operation by checking TLI.isBinOp().
			switch (v.mNode.mOpcode)
			{
			case ISD.ADD, ISD.SUB, ISD.AND, ISD.XOR, ISD.OR, ISD.SMAX, ISD.SMIN, ISD.UMAX, ISD.UMIN, ISD.ABS, ISD.SHL, ISD.SRL, ISD.SRA, ISD.MUL:
				break;
			default:
				return false;
			}
			if (!v.mNode.HasOneUse)
				return false;
			return true;
		}
		if (HasMaskOperation(v))
			return true;
		return false;
	}

	/// Top-level lowering for x86 vector shuffles.
	/// This handles decomposition, canonicalization, and lowering of all x86
	/// vector shuffles. Most of the specific lowering strategies are encapsulated
	/// above in helper routines. The canonicalization attempts to widen shuffles
	/// to involve fewer lanes of wider elements, consolidate symmetric patterns
	/// s.t. only one of the two inputs needs to be tested, etc.
	static SDValue LowerVECTORSHUFFLE(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let svOp = (ShuffleVectorSDNode)op.mNode;
		var origMask = svOp.Mask;
		var v1 = op[0];
		var v2 = op[1];
		let type = op.SimpleType;
		let numElements = type.Count;
		SDLoc loc = op;
		let is1BitVector = type.Scalar == MVT.i1;
		let v1IsUndef = v1.IsUndef;
		let v2IsUndef = v2.IsUndef;
		if (v1IsUndef && v2IsUndef)
			return dag.GetUndef(type);
		// When we create a shuffle node we put the UNDEF node to second operand,
		// but in some cases the first operand may be transformed to UNDEF.
		// In this case we should just commute the node.
		if (v1IsUndef)
			return dag.GetCommutedVectorShuffle(svOp);
		// Check for non-undef masks pointing at an undef vector and make the masks
		// undef as well. This makes it easier to match the shuffle based solely on
		// the mask.
		if (v2IsUndef && AnyOf(origMask, scope (m) => m >= numElements))
		{
			let newMask = scope List<int32>(origMask);
			for (var m in ref newMask)
			{
				if (m >= numElements)
					m = -1;
			}
			return dag.GetVectorShuffle(type, loc, v1, v2, newMask);
		}
		// Check for illegal shuffle mask element index values.
		int maskUpperLimit = origMask.Count * (v2IsUndef ? 1 : 2);
		// We actually see shuffles that are entirely re-arrangements of a set of
		// zero inputs. This mostly happens while decomposing complex shuffles into
		// simple ones. Directly lower these as a buildvector of zeros.
		APInt knownUndef = default;
		APInt knownZero = default;
		ComputeZeroableShuffleElements(origMask, v1, v2, ref knownUndef, ref knownZero);
		let zeroable = knownUndef | knownZero;
		if (zeroable.IsAllOnes)
			return GetZeroVector(type, subtarget, dag, loc);
		let v2IsZero = !v2IsUndef && SDPattern.IsBuildVectorAllZeros(v2.mNode);
		// Try to collapse shuffles into using a vector type with fewer elements but
		// wider element types. We cap this to not form integers or floating point
		// elements wider than 64 bits. It does not seem beneficial to form i128
		// integers to handle flipping the low and high halves of AVX 256-bit vectors.
		let widenedMask = scope List<int32>();
		if ((type.ScalarBits < 64) && !is1BitVector && !CanCombineAsMaskOperation(v1, subtarget) && !CanCombineAsMaskOperation(v2, subtarget) &&
			CanWidenShuffleElements(origMask, zeroable, v2IsZero, widenedMask))
		{
			// Shuffle mask widening should not interfere with a broadcast opportunity
			// by obfuscating the operands with bitcasts.
			// TODO: Avoid lowering directly from this top-level function: make this
			// a query (canLowerAsBroadcast) and defer lowering to the type-based calls.
			let broadcast = LowerShuffleAsBroadcast(loc, type, v1, v2, origMask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			let newEltVT = type.IsFloatingPoint ? MVT.FloatingPoint(type.ScalarBits * 2) : MVT.Integer(type.ScalarBits * 2);
			int newNumElts = numElements / 2;
			let newVT = MVT.Vector(newEltVT, newNumElts);
			// Make sure that the new vector type is legal. For example, v2f64 isn't
			// legal on SSE1.
			if (dag.mTLI.IsTypeLegal(newVT))
			{
				if (v2IsZero)
				{
					// Modify the new Mask to take all zeros from the all-zero vector.
					// Choose indices that are blend-friendly.
					var usedZeroVector = false;
					for (int i = 0; i != newNumElts; i++)
					{
						if (widenedMask[i] == cSentinelZero)
						{
							widenedMask[i] = (.)(i + newNumElts);
							usedZeroVector = true;
						}
					}
					// Ensure all elements of V2 are zero - isBuildVectorAllZeros permits
					// some elements to be undef.
					if (usedZeroVector)
						v2 = GetZeroVector(newVT, subtarget, dag, loc);
				}
				v1 = dag.GetBitcast(newVT, v1);
				v2 = dag.GetBitcast(newVT, v2);
				return dag.GetBitcast(type, dag.GetVectorShuffle(newVT, loc, v1, v2, widenedMask));
			}
		}
		let ops = scope List<SDValue>()..Add(v1)..Add(v2);
		let mask = scope List<int32>(origMask);
		// Canonicalize the shuffle with any horizontal ops inputs.
		// Don't attempt this if the shuffle can still be widened as we may lose
		// whole lane shuffle patterns.
		// NOTE: This may update Ops and Mask.
		if (!CanWidenShuffleElements(mask))
		{
			let hOp = CanonicalizeShuffleMaskWithHorizOp(ops, mask, type.Bits, loc, dag, subtarget);
			if (hOp.IsValid)
				return dag.GetBitcast(type, hOp);
			v1 = dag.GetBitcast(type, ops[0]);
			v2 = dag.GetBitcast(type, ops[1]);
		}
		// Canonicalize zeros/ones/fp splat constants to ensure no undefs.
		// These will be materialized uniformly anyway, so make splat matching easier.
		// TODO: Allow all int constants?
		SDValue CanonicalizeConstant(SDValue v)
		{
			var v;
			if (let bv = v.mNode as BuildVectorSDNode)
			{
				let undefs = scope List<bool>();
				let splat = bv.GetSplatValue(undefs);
				if (splat.IsValid)
				{
					if (undefs.Contains(true) && (SDPattern.IsNullConstant(splat) || SDPattern.IsAllOnesConstant(splat) || (splat.mNode is ConstantFPSDNode)))
						v = dag.GetBitcast(type, dag.GetSplat(bv.GetType(0), loc, splat));
				}
			}
			return v;
		}
		v1 = CanonicalizeConstant(v1);
		v2 = CanonicalizeConstant(v2);
		// Commute the shuffle if it will improve canonicalization.
		if (CanonicalizeShuffleMaskWithCommute(mask))
		{
			ShuffleVectorSDNode.CommuteMask(mask);
			Swap!(v1, v2);
		}
		// For each vector width, delegate to a specialized lowering routine.
		if (type.Is128BitVector)
			return Lower128BitShuffle(loc, mask, type, v1, v2, zeroable, subtarget, dag);
		if (type.Is256BitVector)
			return Lower256BitShuffle(loc, mask, type, v1, v2, zeroable, subtarget, dag);
		if (type.Is512BitVector)
			return Lower512BitShuffle(loc, mask, type, v1, v2, zeroable, subtarget, dag);
		if (is1BitVector)
			return Lower1BitShuffle(loc, mask, type, v1, v2, zeroable, subtarget, dag);
		Runtime.FatalError("Unimplemented!");
	}

	/// As legal vpcompress instructions depend on various AVX512 extensions, try to
	/// convert illegal vector sizes to legal ones to avoid expansion.
	static SDValue LowerVECTORCOMPRESS(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		var vec = op[0];
		var mask = op[1];
		var passthru = op[2];
		let vecVT = vec.Type;
		let elementVT = vecVT.Scalar;
		let numElements = vecVT.Count;
		int numVecBits = vecVT.Bits;
		int numElementBits = elementVT.Bits;
		// 128- and 256-bit vectors with <= 16 elements can be converted to and
		// compressed as 512-bit vectors in AVX512F.
		if ((numVecBits != 128) && (numVecBits != 256))
			return default;
		if ((numElementBits == 32) || (numElementBits == 64))
		{
			int numLargeElements = 512 / numElementBits;
			let largeVecVT = MVT.Vector(elementVT.Simple, numLargeElements);
			let largeMaskVT = MVT.Vector(MVT.i1, numLargeElements);
			vec = WidenSubVector(largeVecVT, vec, false, subtarget, dag, loc);
			mask = WidenSubVector(largeMaskVT, mask, true, subtarget, dag, loc);
			passthru = passthru.IsUndef ? dag.GetUndef(largeVecVT) : WidenSubVector(largeVecVT, passthru, false, subtarget, dag, loc);
			let compressed = dag.GetNode(ISD.VECTOR_COMPRESS, loc, largeVecVT, vec, mask, passthru);
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, vecVT, compressed, dag.GetConstant(0, loc, MVT.i64));
		}
		if ((vecVT == MVT.v8i16) || (vecVT == MVT.v8i8) || (vecVT == MVT.v16i8) || (vecVT == MVT.v16i16))
		{
			let lageElementVT = MVT.Integer(512 / numElements);
			let largeVecVT = MVT.Vector(lageElementVT, numElements);
			vec = dag.GetNode(ISD.ANY_EXTEND, loc, largeVecVT, vec);
			passthru = passthru.IsUndef ? dag.GetUndef(largeVecVT) : dag.GetNode(ISD.ANY_EXTEND, loc, largeVecVT, passthru);
			let compressed = dag.GetNode(ISD.VECTOR_COMPRESS, loc, largeVecVT, vec, mask, passthru);
			return dag.GetNode(ISD.TRUNCATE, loc, vecVT, compressed);
		}
		return default;
	}

	/// Try to lower a VSELECT instruction to a vector shuffle.
	static SDValue LowerVSELECTtoVectorShuffle(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let cond = op[0];
		let lhs = op[1];
		let rhs = op[2];
		let type = op.SimpleType;
		// Only non-legal VSELECTs reach this lowering, convert those into generic
		// shuffles and re-use the shuffle lowering path for blends.
		if (SDPattern.IsBuildVectorOfConstants(cond.mNode))
		{
			let mask = scope List<int32>();
			if (CreateShuffleMaskFromVSELECT(mask, cond))
				return dag.GetVectorShuffle(type, op, lhs, rhs, mask);
		}
		return default;
	}

	public SDValue LowerVSELECT(SDValue op, SelectionDAG dag)
	{
		var cond = op[0];
		var lhs = op[1];
		var rhs = op[2];
		SDLoc loc = op;
		let type = op.SimpleType;
		if (IsSoftF16(type, mSubtarget))
		{
			let nvt = type.ChangeTypeToInteger();
			return dag.GetBitcast(type, dag.GetNode(ISD.VSELECT, loc, nvt, cond, dag.GetBitcast(nvt, lhs), dag.GetBitcast(nvt, rhs)));
		}
		// A vselect where all conditions and data are constants can be optimized into
		// a single vector load by SelectionDAGLegalize::ExpandBUILD_VECTOR().
		if (SDPattern.IsBuildVectorOfConstants(cond.mNode) && SDPattern.IsBuildVectorOfConstants(lhs.mNode) && SDPattern.IsBuildVectorOfConstants(rhs.mNode))
			return default;
		// Try to lower this to a blend-style vector shuffle. This can handle all
		// constant condition cases.
		let blendOp = LowerVSELECTtoVectorShuffle(op, mSubtarget, dag);
		if (blendOp.IsValid)
			return blendOp;
		// If this VSELECT has a vector if i1 as a mask, it will be directly matched
		// with patterns on the mask registers on AVX-512.
		let condVT = cond.SimpleType;
		int condEltSize = cond.ScalarBits;
		if (condEltSize == 1)
			return op;
		// Variable blends are only legal from SSE4.1 onward.
		if (!mSubtarget.HasSSE41)
			return default;
		int eltSize = type.ScalarBits;
		let numElts = type.Count;
		// Expand v32i16/v64i8 without BWI.
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !mSubtarget.HasBWI)
			return default;
		// If the VSELECT is on a 512-bit type, we have to convert a non-i1 condition
		// into an i1 condition so that we can use the mask-based 512-bit blend
		// instructions.
		if (type.Bits == 512)
		{
			// Build a mask by testing the condition against zero.
			let maskVT = MVT.Vector(MVT.i1, numElts);
			let mask = dag.GetSetCC(loc, maskVT, cond, dag.GetConstant(0, loc, condVT), CondCode.SETNE);
			// Now return a new VSELECT using the mask.
			return dag.GetSelect(loc, type, mask, lhs, rhs);
		}
		// SEXT/TRUNC cases where the mask doesn't match the destination size.
		if (condEltSize != eltSize)
		{
			// If we don't have a sign splat, rely on the expansion.
			if (condEltSize != dag.ComputeNumSignBits(cond))
				return default;
			let newCondSVT = MVT.Integer(eltSize);
			let newCondVT = MVT.Vector(newCondSVT, numElts);
			cond = dag.GetSExtOrTrunc(cond, loc, newCondVT);
			return dag.GetNode(ISD.VSELECT, loc, type, cond, lhs, rhs);
		}
		// v16i16/v32i8 selects without AVX2, if the condition and another operand
		// are free to split, then better to split before expanding the
		// select. Don't bother with XOP as it has the fast VPCMOV instruction.
		// TODO: This is very similar to narrowVectorSelect.
		// TODO: Add Load splitting to isFreeToSplitVector ?
		if ((eltSize < 32) && type.Is256BitVector && !mSubtarget.HasAVX2 && !mSubtarget.HasXOP)
		{
			let freeCond = IsFreeToSplitVector(cond, dag);
			let freeLHS = IsFreeToSplitVector(lhs, dag) || (SDPattern.IsNormalLoad(lhs.mNode) && lhs.HasOneUse);
			let freeRHS = IsFreeToSplitVector(rhs, dag) || (SDPattern.IsNormalLoad(rhs.mNode) && rhs.HasOneUse);
			if (freeCond && (freeLHS || freeRHS))
				return SplitVectorOp(op, dag, loc);
		}
		// Only some types will be legal on some subtargets. If we can emit a legal
		// VSELECT-matching blend, return Op, and but if we need to expand, return
		// a null value.
		switch (type)
		{
		case MVT.v32i8:
			if (mSubtarget.HasAVX2)
				return op;
			return default;
		case MVT.v8i16, MVT.v16i16, MVT.v8f16, MVT.v16f16:
			// Bitcast everything to the vXi8 type and use a vXi8 vselect.
			let castVT = MVT.Vector(MVT.i8, numElts * 2);
			cond = dag.GetBitcast(castVT, cond);
			lhs = dag.GetBitcast(castVT, lhs);
			rhs = dag.GetBitcast(castVT, rhs);
			let select = dag.GetNode(ISD.VSELECT, loc, castVT, cond, lhs, rhs);
			return dag.GetBitcast(type, select);
		default:
			return op;
		}
	}
}
