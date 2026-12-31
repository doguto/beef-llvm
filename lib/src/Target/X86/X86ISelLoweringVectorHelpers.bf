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
	/// Val is the undef sentinel value or equal to the specified value.
	static bool IsUndefOrEqual(int val, int cmpVal) => (val == cSentinelUndef) || (val == cmpVal);

	/// Return true if every element in Mask is the undef sentinel value or equal to
	/// the specified value.
	static bool IsUndefOrEqual(Span<int32> mask, int cmpVal)
	{
		return AllOf(mask, scope (m) => (m == cSentinelUndef) || (m == cmpVal));
	}

	/// Return true if every element in Mask, beginning from position Pos and ending
	/// in Pos+Size is the undef sentinel value or equal to the specified value.
	static bool IsUndefOrEqualInRange(Span<int32> mask, int cmpVal, int pos, int size) => AllOf(mask.Slice(pos, size), scope (m) => IsUndefOrEqual(m,
		cmpVal));

	/// Val is either the undef or zero sentinel value.
	static bool IsUndefOrZero(int val) => (val == cSentinelUndef) || (val == cSentinelZero);

	/// Return true if every element in Mask, beginning from position Pos and ending
	/// in Pos+Size is the undef sentinel value.
	static bool IsUndefInRange(Span<int32> mask, int pos, int size) => AllOf(mask.Slice(pos, size), scope (m) => m == cSentinelUndef);

	/// Return true if the mask creates a vector whose lower half is undefined.
	static bool IsUndefLowerHalf(Span<int32> mask)
	{
		let numElts = mask.Count;
		return IsUndefInRange(mask, 0, numElts / 2);
	}

	/// Return true if the mask creates a vector whose upper half is undefined.
	static bool IsUndefUpperHalf(Span<int32> mask)
	{
		let numElts = mask.Count;
		return IsUndefInRange(mask, numElts / 2, numElts / 2);
	}

	/// Return true if Val falls within the specified range (L, H].
	static bool IsInRange(int val, int low, int hi) => (val >= low) && (val < hi);

	/// Return true if the value of any element in Mask falls within the specified
	/// range (L, H].
	static bool IsAnyInRange(Span<int32> mask, int low, int hi)
	{
		return AnyOf(mask, scope (m) => IsInRange(m, low, hi));
	}

	/// Return true if the value of any element in Mask is the zero sentinel value.
	static bool IsAnyZero(Span<int32> mask)
	{
		return AnyOf(mask, scope (m) => m == cSentinelZero);
	}

	/// Return true if Val is undef or if its value falls within the
	/// specified range (L, H].
	static bool IsUndefOrInRange(int val, int low, int hi) => (val == cSentinelUndef) || IsInRange(val, low, hi);

	/// Return true if every element in Mask is undef or if its value
	/// falls within the specified range (L, H].
	static bool IsUndefOrInRange(Span<int32> mask, int low, int hi)
	{
		return AllOf(mask, scope (m) => IsUndefOrInRange(m, low, hi));
	}

	/// Return true if Val is undef, zero or if its value falls within the
	/// specified range (L, H].
	static bool IsUndefOrZeroOrInRange(int val, int low, int hi) => IsUndefOrZero(val) || IsInRange(val, low, hi);

	/// Return true if every element in Mask is undef, zero or if its value
	/// falls within the specified range (L, H].
	static bool IsUndefOrZeroOrInRange(Span<int32> mask, int low, int hi)
	{
		return AllOf(mask, scope (m) => IsUndefOrZeroOrInRange(m, low, hi));
	}

	/// Return true if every element in Mask, is an in-place blend/select mask or is
	/// undef.
	static bool IsBlendOrUndef(Span<int32> mask)
	{
		let numElts = mask.Count;
		for (int i < numElts)
		{
			if (!IsUndefOrEqual(mask[i], i) && !IsUndefOrEqual(mask[i], i + numElts))
				return false;
		}
		return true;
	}

	/// Return true if every element in Mask, beginning
	/// from position Pos and ending in Pos + Size, falls within the specified
	/// sequence (Low, Low + Step, ..., Low + (Size - 1) * Step) or is undef.
	static bool IsSequentialOrUndefInRange(Span<int32> mask, int pos, int size, int low, int step = 1)
	{
		var low;
		int e = pos + size;
		for (var i = pos; i != e; i++, low += step)
		{
			if (!IsUndefOrEqual(mask[i], low))
				return false;
		}
		return true;
	}

	/// Return true if every element in Mask, beginning
	/// from position Pos and ending in Pos+Size, falls within the specified
	/// sequential range (Low, Low+Size], or is undef or is zero.
	static bool IsSequentialOrUndefOrZeroInRange(Span<int32> mask, int pos, int size, int low, int step = 1)
	{
		var low;
		int e = pos + size;
		for (var i = pos; i != e; i++, low += step)
		{
			if (!IsUndefOrZero(mask[i]) && (mask[i] != low))
				return false;
		}
		return true;
	}

	/// Return true if every element in Mask, beginning
	/// from position Pos and ending in Pos+Size is undef or is zero.
	static bool IsUndefOrZeroInRange(Span<int32> mask, int pos, int size) => AllOf(mask.Slice(pos, size), scope (m) => IsUndefOrZero(m));

	/// Return true if every element of a single input is referenced by the shuffle
	/// mask. i.e. it just permutes them all.
	static bool IsCompletePermute(Span<int32> mask)
	{
		let numElts = mask.Count;
		var demandedElts = APInt.Zero(numElts);
		for (let m in mask)
		{
			if (IsInRange(m, 0, numElts))
				demandedElts.SetBit(m);
		}
		return demandedElts.IsAllOnes;
	}

	/// Helper function to test whether a shuffle mask could be
	/// simplified by widening the elements being shuffled.
	/// Appends the mask for wider elements in WidenedMask if valid. Otherwise
	/// leaves it in an unspecified state.
	/// NOTE: This must handle normal vector shuffle masks and *target* vector
	/// shuffle masks. The latter have the special property of a '-2' representing
	/// a zero-ed lane of a vector.
	static bool CanWidenShuffleElements(Span<int32> mask, List<int32> widenedMask)
	{
		AssignRepeated(widenedMask, mask.Count / 2, 0);
		let size = mask.Count;
		for (int i = 0; i < size; i += 2)
		{
			let m0 = mask[i];
			let m1 = mask[i + 1];
			// If both elements are undef, its trivial.
			if ((m0 == cSentinelUndef) && (m1 == cSentinelUndef))
			{
				widenedMask[i / 2] = cSentinelUndef;
				continue;
			}
			// Check for an undef mask and a mask value properly aligned to fit with
			// a pair of values. If we find such a case, use the non-undef mask's value.
			if ((m0 == cSentinelUndef) && (m1 >= 0) && ((m1 % 2) == 1))
			{
				widenedMask[i / 2] = m1 / 2;
				continue;
			}
			if ((m1 == cSentinelUndef) && (m0 >= 0) && ((m0 % 2) == 0))
			{
				widenedMask[i / 2] = m0 / 2;
				continue;
			}
			// When zeroing, we need to spread the zeroing across both lanes to widen.
			if ((m0 == cSentinelZero) || (m1 == cSentinelZero))
			{
				if (((m0 == cSentinelZero) || (m0 == cSentinelUndef)) && ((m1 == cSentinelZero) || (m1 == cSentinelUndef)))
				{
					widenedMask[i / 2] = cSentinelZero;
					continue;
				}
				return false;
			}
			// Finally check if the two mask values are adjacent and aligned with
			// a pair.
			if ((m0 != cSentinelUndef) && ((m0 % 2) == 0) && ((m0 + 1) == m1))
			{
				widenedMask[i / 2] = m0 / 2;
				continue;
			}
			// Otherwise we can't safely widen the elements used in this shuffle.
			return false;
		}
		return true;
	}

	static bool CanWidenShuffleElements(Span<int32> mask, APInt zeroable, bool v2IsZero, List<int32> widenedMask)
	{
		// Create an alternative mask with info about zeroable elements.
		// Here we do not set undef elements as zeroable.
		let zeroableMask = scope List<int32>(mask);
		if (v2IsZero)
		{
			let size = mask.Count;
			for (int i = 0; i != size; i++)
			{
				if ((mask[i] != cSentinelUndef) && zeroable[i])
					zeroableMask[i] = cSentinelZero;
			}
		}
		return CanWidenShuffleElements(zeroableMask, widenedMask);
	}

	static bool CanWidenShuffleElements(Span<int32> mask)
	{
		let widenedMask = scope List<int32>();
		return CanWidenShuffleElements(mask, widenedMask);
	}

	/// Attempt to narrow/widen shuffle mask until it matches the target number of
	/// elements.
	static bool ScaleShuffleElements(Span<int32> mask, int numDstElts, List<int32> scaledMask)
	{
				let numSrcElts = mask.Count;
		// Narrowing is guaranteed to work.
		if (numDstElts >= numSrcElts)
		{
			int scale = numDstElts / numSrcElts;
			VectorUtils.NarrowShuffleMaskElts(scale, mask, scaledMask);
			return true;
		}
		// We have to repeat the widening until we reach the target size, but we can
		// split out the first widening as it sets up ScaledMask for us.
		if (CanWidenShuffleElements(mask, scaledMask))
		{
			while (scaledMask.Count > numDstElts)
			{
				let widenedMask = scope List<int32>();
				if (!CanWidenShuffleElements(scaledMask, widenedMask))
					return false;
				scaledMask.Set(widenedMask);
			}
			return true;
		}
		return false;
	}

	static bool CanScaleShuffleElements(Span<int32> mask, int numDstElts)
	{
		let scaledMask = scope List<int32>();
		return ScaleShuffleElements(mask, numDstElts, scaledMask);
	}

	/// Helper to grow the shuffle mask for a larger value type.
	/// NOTE: This is different to scaleShuffleElements which is a same size type.
	static void GrowShuffleMask(Span<int32> srcMask, List<int32> dstMask, int srcSizeInBits, int dstSizeInBits)
	{
		int scale = dstSizeInBits / srcSizeInBits;
		let numSrcElts = srcMask.Count;
		dstMask.Set(srcMask);
		for (var m in ref dstMask)
		{
			if (m < 0)
				continue;
			m = (.)((m % numSrcElts) + (((m / numSrcElts) * scale) * numSrcElts));
		}
		AddRepeated(dstMask, (scale - 1) * numSrcElts, cSentinelUndef);
	}

	/// Returns true if Elt is a constant zero or a floating point constant +0.0.
	static bool IsZeroNode(SDValue elt) => SDPattern.IsNullConstant(elt) || SDPattern.IsNullFPConstant(elt);

	/// Build a vector of constants.
	/// Use an UNDEF node if MaskElt == -1.
	/// Split 64-bit constants in the 32-bit mode.
	static SDValue GetConstVector(Span<int32> values, MVT type, SelectionDAG dag, SDLoc loc, bool isMask = false)
	{
		let ops = scope List<SDValue>();
		var split = false;
		var constVecVT = type;
		let numElts = type.Count;
		let in64BitMode = dag.mTLI.IsTypeLegal(MVT.i64);
		if (!in64BitMode && (type.Scalar == MVT.i64))
		{
			constVecVT = MVT.Vector(MVT.i32, numElts * 2);
			split = true;
		}
		let eltVT = constVecVT.Scalar;
		for (int i = 0; i < numElts; i++)
		{
			let isUndef = (values[i] < 0) && isMask;
			let opNode = isUndef ? dag.GetUndef(eltVT) : dag.GetConstant((uint64)values[i], loc, eltVT);
			ops.Add(opNode);
			if (split)
				ops.Add(isUndef ? dag.GetUndef(eltVT) : dag.GetConstant(0, loc, eltVT));
		}
		var constsNode = dag.GetBuildVector(constVecVT, loc, ops);
		if (split)
			constsNode = dag.GetBitcast(type, constsNode);
		return constsNode;
	}

	static SDValue GetConstVector(Span<APInt> bits, APInt undefs, MVT type, SelectionDAG dag, SDLoc loc)
	{
		let ops = scope List<SDValue>();
		var split = false;
		var constVecVT = type;
		let numElts = type.Count;
		let in64BitMode = dag.mTLI.IsTypeLegal(MVT.i64);
		if (!in64BitMode && (type.Scalar == MVT.i64))
		{
			constVecVT = MVT.Vector(MVT.i32, numElts * 2);
			split = true;
		}
		let eltVT = constVecVT.Scalar;
		let eltIntVT = eltVT.ChangeTypeToInteger();
		let e = bits.Count;
		for (int i = 0; i != e; i++)
		{
			if (undefs[i])
			{
				AddRepeated(ops, split ? 2 : 1, dag.GetUndef(eltVT));
				continue;
			}
			let v = bits[i];
			if (split)
			{
				ops.Add(dag.GetConstant(v.Extract(32, 0), loc, eltVT));
				ops.Add(dag.GetConstant(v.Extract(32, 32), loc, eltVT));
			}
			else
				ops.Add(dag.GetBitcast(eltVT, dag.GetConstant(v, loc, eltIntVT)));
		}
		let constsNode = dag.GetBuildVector(constVecVT, loc, ops);
		return dag.GetBitcast(type, constsNode);
	}

	static SDValue GetConstVector(Span<APInt> bits, MVT type, SelectionDAG dag, SDLoc loc)
	{
		let undefs = APInt.Zero(bits.Count);
		return GetConstVector(bits, undefs, type, dag, loc);
	}

	/// Returns a vector of specified type with all zero elements.
	static SDValue GetZeroVector(MVT type, X86Subtarget subtarget, SelectionDAG dag, SDLoc loc)
	{
		// Try to build SSE/AVX zero vectors as <N x i32> bitcasted to their dest
		// type. This ensures they get CSE'd. But if the integer type is not
		// available, use a floating-point +0.0 instead.
		SDValue vec = default;
		let tli = dag.mTLI;
		if (!subtarget.HasSSE2 && type.Is128BitVector)
			vec = dag.GetConstantFP(+0.0, loc, MVT.v4f32);
		else if (type.IsFloatingPoint && tli.IsTypeLegal(type.Scalar))
			vec = dag.GetConstantFP(+0.0, loc, type);
		else if (type.Scalar == MVT.i1)
			vec = dag.GetConstant(0, loc, type);
		else
		{
			int num32BitElts = type.Bits / 32;
			vec = dag.GetConstant(0, loc, MVT.Vector(MVT.i32, num32BitElts));
		}
		return dag.GetBitcast(type, vec);
	}

	/// Helper to determine if the ops are all the extracted subvectors come from a
	/// single source. If we allow commute they don't have to be in order (Lo/Hi).
	static SDValue GetSplitVectorSrc(SDValue lhs, SDValue rhs, bool allowCommute)
	{
		if ((lhs.Opcode != ISD.EXTRACT_SUBVECTOR) || (rhs.Opcode != ISD.EXTRACT_SUBVECTOR) || (lhs.Type != rhs.Type) || (lhs[0] != rhs[0]))
			return default;
		let src = lhs[0];
		if (src.Bits != lhs.Bits * 2)
			return default;
		let numElts = lhs.Type.Count;
		if (((lhs.GetConstantOperandAPInt(1) == 0) && (rhs.GetConstantOperandAPInt(1) == ((uint64)numElts))) || (allowCommute &&
			(rhs.GetConstantOperandAPInt(1) == 0) && (lhs.GetConstantOperandAPInt(1) == ((uint64)numElts))))
			return src;
		return default;
	}

	static SDValue ExtractSubVector(SDValue vec, int idxVal, SelectionDAG dag, SDLoc loc, int vectorWidth)
	{
		var idxVal;
		let type = vec.Type;
		let elVT = type.Scalar;
		int resultNumElts = (type.Count * vectorWidth) / type.Bits;
		let resultVT = EVT.Vector(elVT, resultNumElts, type.IsScalableVector);
		// Extract the relevant vectorWidth bits.  Generate an EXTRACT_SUBVECTOR
		int elemsPerChunk = vectorWidth / elVT.Bits;
		// This is the index of the first element of the vectorWidth-bit chunk
		// we want. Since ElemsPerChunk is a power of 2 just need to clear bits.
		idxVal &= ~(elemsPerChunk - 1);
		// If the input is a buildvector just emit a smaller one.
		if (vec.Opcode == ISD.BUILD_VECTOR)
			return dag.GetBuildVector(resultVT, loc, OperandSlice(dag, vec.mNode, idxVal, elemsPerChunk));
		// Check if we're extracting the upper undef of a widening pattern.
		if ((vec.Opcode == ISD.INSERT_SUBVECTOR) && vec[0].IsUndef && (vec[1].Type.Count <= idxVal) && SDPattern.IsNullConstant(vec[2]))
			return dag.GetUndef(resultVT);
		return dag.GetExtractSubvector(loc, resultVT, vec, idxVal);
	}

	/// Generate a DAG to grab 128-bits from a vector > 128 bits.  This
	/// sets things up to match to an AVX VEXTRACTF128 / VEXTRACTI128
	/// or AVX-512 VEXTRACTF32x4 / VEXTRACTI32x4
	/// instructions or a simple subregister reference. Idx is an index in the
	/// 128 bits we want.  It need not be aligned to a 128-bit boundary.  That makes
	/// lowering EXTRACT_VECTOR_ELT operations easier.
	static SDValue Extract128BitVector(SDValue vec, int idxVal, SelectionDAG dag, SDLoc loc)
	{
		return ExtractSubVector(vec, idxVal, dag, loc, 128);
	}

	/// Generate a DAG to grab 256-bits from a 512-bit vector.
	static SDValue Extract256BitVector(SDValue vec, int idxVal, SelectionDAG dag, SDLoc loc)
	{
		return ExtractSubVector(vec, idxVal, dag, loc, 256);
	}

	static SDValue InsertSubVector(SDValue result, SDValue vec, int idxVal, SelectionDAG dag, SDLoc loc, int vectorWidth)
	{
		var idxVal;
		// Inserting UNDEF is Result
		if (vec.IsUndef)
			return result;
		// Insert the relevant vectorWidth bits.
		let type = vec.Type;
		int elemsPerChunk = vectorWidth / type.ScalarBits;
		// This is the index of the first element of the vectorWidth-bit chunk
		// we want. Since ElemsPerChunk is a power of 2 just need to clear bits.
		idxVal &= ~(elemsPerChunk - 1);
		return dag.GetInsertSubvector(loc, result, vec, idxVal);
	}

	/// Generate a DAG to put 128-bits into a vector > 128 bits.  This
	/// sets things up to match to an AVX VINSERTF128/VINSERTI128 or
	/// AVX-512 VINSERTF32x4/VINSERTI32x4 instructions or a
	/// simple superregister reference.  Idx is an index in the 128 bits
	/// we want.  It need not be aligned to a 128-bit boundary.  That makes
	/// lowering INSERT_VECTOR_ELT operations easier.
	static SDValue Insert128BitVector(SDValue result, SDValue vec, int idxVal, SelectionDAG dag, SDLoc loc)
	{
		return InsertSubVector(result, vec, idxVal, dag, loc, 128);
	}

	/// Widen a vector to a larger size with the same scalar type, with the new
	/// elements either zero or undef.
	static SDValue WidenSubVector(MVT type, SDValue vec, bool zeroNewElements, X86Subtarget subtarget, SelectionDAG dag, SDLoc loc)
	{
		var vec;
		let vecVT = vec.Type;
		// If the upper 128-bits of a build vector are already undef/zero, then try to
		// widen from the lower 128-bits.
		if ((vec.Opcode == ISD.BUILD_VECTOR) && vecVT.Is256BitVector)
		{
			let numSrcElts = vecVT.Count;
			var hi = OperandSlice(dag, vec.mNode, numSrcElts / 2);
			if (AllOf(hi, scope (v) => v.IsUndef || (zeroNewElements && IsZeroNode(v))))
				vec = Extract128BitVector(vec, 0, dag, loc);
		}
		let res = zeroNewElements ? GetZeroVector(type, subtarget, dag, loc) : dag.GetUndef(type);
		return dag.GetInsertSubvector(loc, res, vec, 0);
	}

	/// Widen a vector to a larger size with the same scalar type, with the new
	/// elements either zero or undef.
	static SDValue WidenSubVector(SDValue vec, bool zeroNewElements, X86Subtarget subtarget, SelectionDAG dag, SDLoc loc, int wideSizeInBits)
	{
		int wideNumElts = wideSizeInBits / vec.ScalarBits;
		let svt = vec.SimpleType.Scalar;
		let type = MVT.Vector(svt, wideNumElts);
		return WidenSubVector(type, vec, zeroNewElements, subtarget, dag, loc);
	}

	/// Widen a mask vector type to a minimum of v8i1/v16i1 to allow use of KSHIFT
	/// and bitcast with integer types.
	static MVT WidenMaskVectorType(MVT type, X86Subtarget subtarget)
	{
		let numElts = type.Count;
		if ((!subtarget.HasDQI && (numElts == 8)) || (numElts < 8))
			return subtarget.HasDQI ? MVT.v8i1 : MVT.v16i1;
		return type;
	}

	/// Widen a mask vector to a minimum of v8i1/v16i1 to allow use of KSHIFT and
	/// bitcast with integer types.
	static SDValue WidenMaskVector(SDValue vec, bool zeroNewElements, X86Subtarget subtarget, SelectionDAG dag, SDLoc loc)
	{
		let type = WidenMaskVectorType(vec.SimpleType, subtarget);
		return WidenSubVector(type, vec, zeroNewElements, subtarget, dag, loc);
	}

	/// Helper function to collect subvector ops that are concatenated together,
	/// either by ISD::CONCAT_VECTORS or a ISD::INSERT_SUBVECTOR series.
	/// The subvectors in Ops are guaranteed to be the same type.
	static bool CollectConcatOps(SDNode n, List<SDValue> ops, SelectionDAG dag)
	{
		if (n.mOpcode == ISD.CONCAT_VECTORS)
		{
			ops.AddRange(n.Operands);
			return true;
		}
		if (n.mOpcode == ISD.INSERT_SUBVECTOR)
		{
			let src = n[0];
			let sub = n[1];
			let idx = n.GetConstantOperandAPInt(2);
			let type = src.Type;
			let subVT = sub.Type;
			if (type.Bits == subVT.Bits * 2)
			{
				// insert_subvector(undef, x, lo)
				if ((idx == 0) && src.IsUndef)
				{
					ops.Add(sub);
					ops.Add(dag.GetUndef(subVT));
					return true;
				}
				if (idx == ((uint64)(type.Count / 2)))
				{
					// insert_subvector(insert_subvector(undef, x, lo), y, hi)
					if ((src.Opcode == ISD.INSERT_SUBVECTOR) && (src[1].Type == subVT) && SDPattern.IsNullConstant(src[2]))
					{
						// Attempt to recurse into inner (matching) concats.
						let lo = src[1];
						let hi = sub;
						let loOps = scope List<SDValue>();
						let hiOps = scope List<SDValue>();
						if (CollectConcatOps(lo.mNode, loOps, dag) && CollectConcatOps(hi.mNode, hiOps, dag) && (loOps.Count == hiOps.Count))
						{
							ops.AddRange(loOps);
							ops.AddRange(hiOps);
							return true;
						}
						ops.Add(lo);
						ops.Add(hi);
						return true;
					}
					// insert_subvector(x, extract_subvector(x, lo), hi)
					if ((sub.Opcode == ISD.EXTRACT_SUBVECTOR) && (sub[0] == src) && SDPattern.IsNullConstant(sub[1]))
					{
						AddRepeated(ops, 2, sub);
						return true;
					}
					// insert_subvector(undef, x, hi)
					if (src.IsUndef)
					{
						ops.Add(dag.GetUndef(subVT));
						ops.Add(sub);
						return true;
					}
				}
			}
		}
		if (n.mOpcode == ISD.EXTRACT_SUBVECTOR)
		{
			let type = n.GetType(0);
			let src = n[0];
			let idx = n.GetConstantOperand(1);
			// Collect all the subvectors from the source vector and slice off the
			// extraction.
			let srcOps = scope List<SDValue>();
			if (CollectConcatOps(src.mNode, srcOps, dag) && (type.Bits > srcOps[0].Bits) && ((type.Bits % srcOps[0].Bits) == 0) &&
				((idx % (uint64)srcOps[0].Type.Count) == 0))
			{
				int subIdx = (int)(idx / (uint64)srcOps[0].Type.Count);
				int numSubs = type.Bits / srcOps[0].Bits;
				ops.AddRange(((Span<SDValue>)srcOps).Slice(subIdx, numSubs));
				return true;
			}
		}
		return false;
	}

	/// Helper to check if \p V can be split into subvectors and the upper subvectors
	/// are all undef. In which case return the lower subvector.
	static SDValue IsUpperSubvectorUndef(SDValue v, SDLoc loc, SelectionDAG dag)
	{
		let subOps = scope List<SDValue>();
		if (!CollectConcatOps(v.mNode, subOps, dag))
			return default;
		let numSubOps = subOps.Count;
		int halfNumSubOps = numSubOps / 2;
		var upperOps = ((Span<SDValue>)subOps).Slice(halfNumSubOps);
		if (AnyOf(upperOps, scope (op) => !op.IsUndef))
			return default;
		let halfVT = v.Type.HalfCount;
		let lowerOps = ((Span<SDValue>)subOps).Slice(0, halfNumSubOps);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, lowerOps);
	}

	/// Helper to check if we can access all the constituent subvectors without any
	/// extract ops.
	static bool IsFreeToSplitVector(SDValue v, SelectionDAG dag)
	{
		let ops = scope List<SDValue>();
		return CollectConcatOps(v.mNode, ops, dag);
	}

	static (SDValue, SDValue) SplitVector(SDValue op, SelectionDAG dag, SDLoc loc)
	{
		let type = op.Type;
		let numElems = type.Count;
		int sizeInBits = type.Bits;
		let subOps = scope List<SDValue>();
		if (CollectConcatOps(op.mNode, subOps, dag))
		{
			int halfOps = subOps.Count / 2;
			let halfVT = type.HalfCount;
			let loOps = ((Span<SDValue>)subOps).Slice(0, halfOps);
			let hiOps = ((Span<SDValue>)subOps).Slice(halfOps);
			var lo = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, loOps);
			var hi = dag.GetNode(ISD.CONCAT_VECTORS, loc, halfVT, hiOps);
			return (lo, hi);
		}
		// If this is a splat value (with no-undefs) then use the lower subvector,
		// which should be a free extraction.
		var lo = ExtractSubVector(op, 0, dag, loc, sizeInBits / 2);
		if (dag.IsSplatValue(op, false))
			return (lo, lo);
		var hi = ExtractSubVector(op, numElems / 2, dag, loc, sizeInBits / 2);
		return (lo, hi);
	}

	/// Break an operation into 2 half sized ops and then concatenate the results.
	static SDValue SplitVectorOp(SDValue op, SelectionDAG dag, SDLoc loc)
	{
		let numOps = op.NumOperands;
		let type = op.Type;
		// Extract the LHS Lo/Hi vectors
		let loOps = scope List<SDValue>()..Resize(numOps, SDValue());
		let hiOps = scope List<SDValue>()..Resize(numOps, SDValue());
		for (int i = 0; i != numOps; i++)
		{
			let srcOp = op[i];
			if (!srcOp.Type.IsVector)
			{
				loOps[i] = hiOps[i] = srcOp;
				continue;
			}
			(loOps[i], hiOps[i]) = SplitVector(srcOp, dag, loc);
		}
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = dag.GetSplitDestVTs(type);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, dag.GetNode(op.Opcode, loc, loVT, loOps), dag.GetNode(op.Opcode, loc, hiVT, hiOps));
	}

	/// Break an unary integer operation into 2 half sized ops and then
	/// concatenate the result back.
	static SDValue SplitVectorIntUnary(SDValue op, SelectionDAG dag, SDLoc loc)
	{
		// Make sure we only try to split 256/512-bit types to avoid creating
		// narrow vectors.
		let type = op.Type;
		return SplitVectorOp(op, dag, loc);
	}

	/// Break a binary integer operation into 2 half sized ops and then
	/// concatenate the result back.
	static SDValue SplitVectorIntBinary(SDValue op, SelectionDAG dag, SDLoc loc)
	{
		// Assert that all the types match.
		let type = op.Type;
		return SplitVectorOp(op, dag, loc);
	}

	/// Helper for splitting operands of an operation to legal target size and
	/// apply a function on each part.
	/// Useful for operations that are available on SSE2 in 128-bit, on AVX2 in
	/// 256-bit and on AVX512BW in 512-bit. The argument VT is the type used for
	/// deciding if/how to split Ops. Ops elements do *not* have to be of type VT.
	/// The argument Builder is a function that will be applied on each split part:
	/// SDValue Builder(SelectionDAG&G, SDLoc, ArrayRef<SDValue>)
	static SDValue SplitOpsAndApply(SelectionDAG dag, X86Subtarget subtarget, SDLoc loc, EVT type, Span<SDValue> ops, delegate SDValue(SelectionDAG dag, SDLoc loc, Span<SDValue> ops) builder,
		bool checkBWI = true, bool allowAVX512 = true)
	{
		int numSubs = 1;
		if (allowAVX512 && ((checkBWI && subtarget.UseBWIRegs) || (!checkBWI && subtarget.UseAVX512Regs)))
		{
			if (type.Bits > 512)
				numSubs = type.Bits / 512;
		}
		else if (subtarget.HasAVX2)
		{
			if (type.Bits > 256)
				numSubs = type.Bits / 256;
		}
		else
		{
			if (type.Bits > 128)
				numSubs = type.Bits / 128;
		}
		if (numSubs == 1)
			return builder(dag, loc, ops);
		let subs = scope List<SDValue>();
		for (int i = 0; i != numSubs; i++)
		{
			let subOps = scope List<SDValue>();
			for (let op in ops)
			{
				let opVT = op.Type;
				int numSubElts = opVT.Count / numSubs;
				int sizeSub = opVT.Bits / numSubs;
				subOps.Add(ExtractSubVector(op, i * numSubElts, dag, loc, sizeSub));
			}
			subs.Add(builder(dag, loc, subOps));
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, subs);
	}

	/// Helper function that extends a non-512-bit vector op to 512-bits on non-VLX
	/// targets.
	static SDValue GetAVX512Node(int32 opcode, SDLoc loc, MVT type, Span<SDValue> ops, SelectionDAG dag, X86Subtarget subtarget)
	{
		let svt = type.Scalar;
		// If we have a 32/64 splatted constant, splat it to DstTy to
		// encourage a foldable broadcast'd operand.
		SDValue MakeBroadcastOp(SDValue op, MVT opVT, MVT dstVT)
		{
			int opEltSizeInBits = opVT.ScalarBits;
			// AVX512 broadcasts 32/64-bit operands.
			// TODO: Support float once getAVX512Node is used by fp-ops.
			if (!opVT.IsInteger || (opEltSizeInBits < 32) || !dag.mTLI.IsTypeLegal(svt))
				return default;
			// If we're not widening, don't bother if we're not bitcasting.
			if ((opVT == dstVT) && (op.Opcode != ISD.BITCAST))
				return default;
			if (let bv = SDPattern.PeekThroughBitcasts(op).mNode as BuildVectorSDNode)
			{
				APInt splatValue = default;
				APInt splatUndef = default;
				int splatBitSize = 0;
				bool hasAnyUndefs = false;
				if (bv.IsConstantSplat(out splatValue, out splatUndef, out splatBitSize, out hasAnyUndefs, opEltSizeInBits) && !hasAnyUndefs &&
					(splatValue.Width == opEltSizeInBits))
					return dag.GetConstant(splatValue, loc, dstVT);
			}
			return default;
		}
		let widen = !(subtarget.HasVLX || type.Is512BitVector);
		var dstVT = type;
		if (widen)
			dstVT = MVT.Vector(svt, 512 / svt.Bits);
		// Canonicalize src operands.
		let srcOps = scope List<SDValue>(ops);
		for (var op in ref srcOps)
		{
			let opVT = op.SimpleType;
			// Just pass through scalar operands.
			if (!opVT.IsVector)
				continue;
			let broadcastOp = MakeBroadcastOp(op, opVT, dstVT);
			if (broadcastOp.IsValid)
			{
				op = broadcastOp;
				continue;
			}
			// Just widen the subvector by inserting into an undef wide vector.
			if (widen)
				op = WidenSubVector(op, false, subtarget, dag, loc, 512);
		}
		var res = dag.GetNode(opcode, loc, dstVT, srcOps);
		// Perform the 512-bit op then extract the bottom subvector.
		if (widen)
			res = ExtractSubVector(res, 0, dag, loc, type.Bits);
		return res;
	}

	/// Insert i1-subvector to i1-vector.
	static SDValue Insert1BitVector(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		var op;
		SDLoc loc = op;
		var vec = op[0];
		var subVec = op[1];
		let idx = op[2];
		int idxVal = (int)op.GetConstantOperand(2);
		// Inserting undef is a nop. We can just return the original vector.
		if (subVec.IsUndef)
			return vec;
		if ((idxVal == 0) && vec.IsUndef)
			return op;
		let opVT = op.SimpleType;
		var numElems = opVT.Count;
		let zeroIdx = dag.GetVectorIdxConstant(0, loc);
		// Extend to natively supported kshift.
		let wideOpVT = WidenMaskVectorType(opVT, subtarget);
		// Inserting into the lsbs of a zero vector is legal. ISel will insert shifts
		// if necessary.
		if ((idxVal == 0) && SDPattern.IsBuildVectorAllZeros(vec.mNode))
		{
			// May need to promote to a legal type.
			op = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, dag.GetConstant(0, loc, wideOpVT), subVec, idx);
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, op, zeroIdx);
		}
		let subVecVT = subVec.SimpleType;
		let subVecNumElems = subVecVT.Count;
		let undef = dag.GetUndef(wideOpVT);
		if (idxVal == 0)
		{
			// Zero lower bits of the Vec
			let shiftBits = dag.GetTargetConstant((uint64)subVecNumElems, loc, MVT.i8);
			vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, undef, vec, zeroIdx);
			vec = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, vec, shiftBits);
			vec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, vec, shiftBits);
			// Merge them together, SubVec should be zero extended.
			subVec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, dag.GetConstant(0, loc, wideOpVT), subVec, zeroIdx);
			op = dag.GetNode(ISD.OR, loc, wideOpVT, vec, subVec);
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, op, zeroIdx);
		}
		subVec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, undef, subVec, zeroIdx);
		if (vec.IsUndef)
		{
			subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, subVec, zeroIdx);
		}
		if (SDPattern.IsBuildVectorAllZeros(vec.mNode))
		{
			// If upper elements of Vec are known undef, then just shift into place.
			if (AllOf(OperandSlice(dag, vec.mNode, idxVal + subVecNumElems), scope (v) => v.IsUndef))
				subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
			else
			{
				numElems = wideOpVT.Count;
				int shiftLeft = numElems - subVecNumElems;
				int shiftRight = (numElems - subVecNumElems) - idxVal;
				subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftLeft, loc, MVT.i8));
				if (shiftRight != 0)
					subVec = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftRight, loc, MVT.i8));
			}
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, subVec, zeroIdx);
		}
		// Simple case when we put subvector in the upper part
		if ((idxVal + subVecNumElems) == numElems)
		{
			subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
			if ((subVecNumElems * 2) == numElems)
			{
				// Special case, use legal zero extending insert_subvector. This allows
				// isel to optimize when bits are known zero.
				vec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVecVT, vec, zeroIdx);
				vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, dag.GetConstant(0, loc, wideOpVT), vec, zeroIdx);
			}
			else
			{
				// Otherwise use explicit shifts to zero the bits.
				vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, undef, vec, zeroIdx);
				numElems = wideOpVT.Count;
				let shiftBits = dag.GetTargetConstant((uint64)(numElems - idxVal), loc, MVT.i8);
				vec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, vec, shiftBits);
				vec = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, vec, shiftBits);
			}
			op = dag.GetNode(ISD.OR, loc, wideOpVT, vec, subVec);
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, op, zeroIdx);
		}
		// Inserting into the middle is more complicated.
		numElems = wideOpVT.Count;
		// Widen the vector if needed.
		vec = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, undef, vec, zeroIdx);
		int shiftLeft = numElems - subVecNumElems;
		int shiftRight = (numElems - subVecNumElems) - idxVal;
		// Do an optimization for the most frequently used types.
		if ((wideOpVT != MVT.v64i1) || subtarget.Is64Bit)
		{
			var mask0 = APInt.BitsSet(numElems, idxVal, idxVal + subVecNumElems);
			mask0.FlipAllBits();
			let cMask0 = dag.GetConstant(mask0, loc, MVT.Integer(numElems));
			let vMask0 = dag.GetNode(ISD.BITCAST, loc, wideOpVT, cMask0);
			vec = dag.GetNode(ISD.AND, loc, wideOpVT, vec, vMask0);
			subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftLeft, loc, MVT.i8));
			subVec = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftRight, loc, MVT.i8));
			op = dag.GetNode(ISD.OR, loc, wideOpVT, vec, subVec);
			// Reduce to original width if needed.
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, op, zeroIdx);
		}
		// Clear the upper bits of the subvector and move it to its insert position.
		subVec = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftLeft, loc, MVT.i8));
		subVec = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, subVec, dag.GetTargetConstant((uint64)shiftRight, loc, MVT.i8));
		// Isolate the bits below the insertion point.
		int lowShift = numElems - idxVal;
		var low = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, vec, dag.GetTargetConstant((uint64)lowShift, loc, MVT.i8));
		low = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, low, dag.GetTargetConstant((uint64)lowShift, loc, MVT.i8));
		// Isolate the bits after the last inserted bit.
		int highShift = idxVal + subVecNumElems;
		var high = dag.GetNode(X86ISD.KSHIFTR, loc, wideOpVT, vec, dag.GetTargetConstant((uint64)highShift, loc, MVT.i8));
		high = dag.GetNode(X86ISD.KSHIFTL, loc, wideOpVT, high, dag.GetTargetConstant((uint64)highShift, loc, MVT.i8));
		// Now OR all 3 pieces together.
		vec = dag.GetNode(ISD.OR, loc, wideOpVT, low, high);
		subVec = dag.GetNode(ISD.OR, loc, wideOpVT, subVec, vec);
		// Reduce to original width if needed.
		return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, opVT, subVec, zeroIdx);
	}

	static SDValue ConcatSubVectors(SDValue v1, SDValue v2, SelectionDAG dag, SDLoc loc)
	{
		let subVT = v1.Type;
		let subSVT = subVT.Scalar;
		let subNumElts = subVT.Count;
		int subVectorWidth = subVT.Bits;
		let type = EVT.Vector(subSVT, 2 * subNumElts, subVT.IsScalableVector);
		let v = InsertSubVector(dag.GetUndef(type), v1, 0, dag, loc, subVectorWidth);
		return InsertSubVector(v, v2, subNumElts, dag, loc, subVectorWidth);
	}

	/// Returns a vector of specified type with all bits set.
	/// Always build ones vectors as <4 x i32>, <8 x i32> or <16 x i32>.
	/// Then bitcast to their original type, ensuring they get CSE'd.
	static SDValue GetOnesVector(EVT type, SelectionDAG dag, SDLoc loc)
	{
		int numElts = type.Bits / 32;
		let vec = dag.GetAllOnesConstant(loc, MVT.Vector(MVT.i32, numElts));
		return dag.GetBitcast(type, vec);
	}

	static SDValue GetEXTENDVECTORINREG(int32 opcode, SDLoc loc, EVT type, SDValue inValue, SelectionDAG dag)
	{
		var opcode;
		var inValue;
		var inVT = inValue.Type;
		// Canonicalize Opcode to general extension version.
		switch (opcode)
		{
		case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG:
			opcode = ISD.ANY_EXTEND;
		case ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_VECTOR_INREG:
			opcode = ISD.SIGN_EXTEND;
		case ISD.ZERO_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG:
			opcode = ISD.ZERO_EXTEND;
		default:
			Runtime.FatalError("Unknown extension opcode");
		}
		// For 256-bit vectors, we only need the lower (128-bit) input half.
		// For 512-bit vectors, we only need the lower input half or quarter.
		if (inVT.Bits > 128)
		{
			int scale = type.ScalarBits / inVT.ScalarBits;
			inValue = ExtractSubVector(inValue, 0, dag, loc, Math.Max(128, type.Bits / scale));
			inVT = inValue.Type;
		}
		if (type.Count != inVT.Count)
			opcode = SelectionDAG.GetOpcodeExtendVectorInReg(opcode);
		return dag.GetNode(opcode, loc, type, inValue);
	}

	/// Create OR(AND(LHS,MASK),AND(RHS,~MASK)) bit select pattern
	static SDValue GetBitSelect(SDLoc loc, MVT type, SDValue lhs, SDValue rhs, SDValue mask, SelectionDAG dag)
	{
		var lhs;
		var rhs;
		lhs = dag.GetNode(ISD.AND, loc, type, lhs, mask);
		rhs = dag.GetNode(X86ISD.ANDNP, loc, type, mask, rhs);
		return dag.GetNode(ISD.OR, loc, type, lhs, rhs);
	}

	public static void CreateUnpackShuffleMask(EVT type, List<int32> mask, bool lo, bool unary)
	{
		let numElts = type.Count;
		int numEltsInLane = 128 / type.ScalarBits;
		for (int i = 0; i < numElts; i++)
		{
			int laneStart = (i / numEltsInLane) * numEltsInLane;
			int pos = ((i % numEltsInLane) / 2) + laneStart;
			pos += unary ? 0 : (numElts * (i % 2));
			pos += lo ? 0 : (numEltsInLane / 2);
			mask.Add((.)pos);
		}
	}

	/// Similar to unpacklo/unpackhi, but without the 128-bit lane limitation
	/// imposed by AVX and specific to the unary pattern. Example:
	/// v8iX Lo --> <0, 0, 1, 1, 2, 2, 3, 3>
	/// v8iX Hi --> <4, 4, 5, 5, 6, 6, 7, 7>
	static void CreateSplat2ShuffleMask(MVT type, List<int32> mask, bool lo)
	{
		let numElts = type.Count;
		for (int i = 0; i < numElts; i++)
		{
			int pos = i / 2;
			pos += lo ? 0 : (numElts / 2);
			mask.Add((.)pos);
		}
	}

	/// Attempt to constant fold, else just create a VECTOR_SHUFFLE.
	static SDValue GetVectorShuffle(SelectionDAG dag, EVT type, SDLoc loc, SDValue v1, SDValue v2, Span<int32> mask)
	{
		if ((SDPattern.IsBuildVectorOfConstants(v1.mNode) || v1.IsUndef) && (SDPattern.IsBuildVectorOfConstants(v2.mNode) || v2.IsUndef))
		{
			let ops = scope List<SDValue>()..Resize(mask.Count, dag.GetUndef(type.Scalar));
			let numElts = mask.Count;
			for (int i = 0; i != numElts; i++)
			{
				let m = mask[i];
				if (m < 0)
					continue;
				let v = (m < numElts) ? v1 : v2;
				if (v.IsUndef)
					continue;
				ops[i] = v[m % numElts];
			}
			return dag.GetBuildVector(type, loc, ops);
		}
		return dag.GetVectorShuffle(type, loc, v1, v2, mask);
	}

	/// Returns a vector_shuffle node for an unpackl operation.
	static SDValue GetUnpackl(SelectionDAG dag, SDLoc loc, EVT type, SDValue v1, SDValue v2)
	{
		let mask = scope List<int32>();
		CreateUnpackShuffleMask(type, mask, true, false);
		return GetVectorShuffle(dag, type, loc, v1, v2, mask);
	}

	/// Returns a vector_shuffle node for an unpackh operation.
	static SDValue GetUnpackh(SelectionDAG dag, SDLoc loc, EVT type, SDValue v1, SDValue v2)
	{
		let mask = scope List<int32>();
		CreateUnpackShuffleMask(type, mask, false, false);
		return GetVectorShuffle(dag, type, loc, v1, v2, mask);
	}

	/// Returns a node that packs the LHS + RHS nodes together at half width.
	/// May return X86ISD::PACKSS/PACKUS, packing the top/bottom half.
	/// TODO: Add subvector splitting if/when we have a need for it.
	static SDValue GetPack(SelectionDAG dag, X86Subtarget subtarget, SDLoc loc, MVT type, SDValue lhs, SDValue rhs, bool packHiHalf = false)
	{
		var lhs;
		var rhs;
		let opVT = lhs.SimpleType;
		int eltSizeInBits = type.ScalarBits;
		let usePackUS = subtarget.HasSSE41 || (eltSizeInBits == 8);
		// Rely on vector shuffles for vXi64 -> vXi32 packing.
		if (eltSizeInBits == 32)
		{
			let packMask = scope List<int32>();
			int offset = packHiHalf ? 1 : 0;
			let numElts = type.Count;
			for (int i = 0; i != numElts; i += 4)
			{
				packMask.Add((.)(i + offset));
				packMask.Add((.)((i + offset) + 2));
				packMask.Add((.)((i + offset) + numElts));
				packMask.Add((.)(((i + offset) + numElts) + 2));
			}
			return dag.GetVectorShuffle(type, loc, dag.GetBitcast(type, lhs), dag.GetBitcast(type, rhs), packMask);
		}
		// See if we already have sufficient leading bits for PACKSS/PACKUS.
		if (!packHiHalf)
		{
			if (usePackUS && (dag.ComputeKnownBits(lhs).CountMaxActiveBits <= eltSizeInBits) && (dag.ComputeKnownBits(rhs).CountMaxActiveBits <= eltSizeInBits))
				return dag.GetNode(X86ISD.PACKUS, loc, type, lhs, rhs);
			if ((dag.ComputeMaxSignificantBits(lhs) <= eltSizeInBits) && (dag.ComputeMaxSignificantBits(rhs) <= eltSizeInBits))
				return dag.GetNode(X86ISD.PACKSS, loc, type, lhs, rhs);
		}
		// Fallback to sign/zero extending the requested half and pack.
		let amt = dag.GetTargetConstant((uint64)eltSizeInBits, loc, MVT.i8);
		if (usePackUS)
		{
			if (packHiHalf)
			{
				lhs = dag.GetNode(X86ISD.VSRLI, loc, opVT, lhs, amt);
				rhs = dag.GetNode(X86ISD.VSRLI, loc, opVT, rhs, amt);
			}
			else
			{
				let mask = dag.GetConstant((((uint64)1) << eltSizeInBits) - 1, loc, opVT);
				lhs = dag.GetNode(ISD.AND, loc, opVT, lhs, mask);
				rhs = dag.GetNode(ISD.AND, loc, opVT, rhs, mask);
			}
			return dag.GetNode(X86ISD.PACKUS, loc, type, lhs, rhs);
		}
		if (!packHiHalf)
		{
			lhs = dag.GetNode(X86ISD.VSHLI, loc, opVT, lhs, amt);
			rhs = dag.GetNode(X86ISD.VSHLI, loc, opVT, rhs, amt);
		}
		lhs = dag.GetNode(X86ISD.VSRAI, loc, opVT, lhs, amt);
		rhs = dag.GetNode(X86ISD.VSRAI, loc, opVT, rhs, amt);
		return dag.GetNode(X86ISD.PACKSS, loc, type, lhs, rhs);
	}

	/// Return a vector_shuffle of the specified vector of zero or undef vector.
	/// This produces a shuffle where the low element of V2 is swizzled into the
	/// zero/undef vector, landing at element Idx.
	/// This produces a shuffle mask like 4,1,2,3 (idx=0) or  0,1,2,4 (idx=3).
	static SDValue GetShuffleVectorZeroOrUndef(SDValue v2, int idx, bool isZero, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = v2.SimpleType;
		let v1 = isZero ? GetZeroVector(type, subtarget, dag, v2) : dag.GetUndef(type);
		let numElems = type.Count;
		let maskVec = scope List<int32>()..Resize(numElems);
		for (int i = 0; i != numElems; i++)
			maskVec[i] = (.)((i == idx) ? numElems : i);
		return dag.GetVectorShuffle(type, v2, v1, v2, maskVec);
	}
}
