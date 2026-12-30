// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/VectorUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.IR.Algorithms;
namespace BeefLLVM.Analysis;

static class VectorUtils
{
	/// Return true if all of the intrinsic's arguments and return type are scalars
	/// for the scalar form of the intrinsic, and vectors for the vector form of the
	/// intrinsic (except operands that are marked as always being scalar by
	/// isVectorIntrinsicWithScalarOpAtArg).
	public static bool IsTriviallyVectorizable(IntrinsicID id)
	{
		switch (id)
		{
		case .Abs, .Bswap, .Bitreverse, .Ctpop, .Ctlz, .Cttz, .Fshl, .Fshr, .Smax, .Smin, .Umax, .Umin, .SaddSat, .SsubSat, .UaddSat, .UsubSat,
			.SmulFix, .SmulFixSat, .UmulFix, .UmulFixSat, .Sqrt, .Asin, .Acos, .Atan, .Atan2, .Sin, .Cos, .Sincos, .Sincospi, .Tan, .Sinh, .Cosh,
			.Tanh, .Exp, .Exp10, .Exp2, .Frexp, .Ldexp, .Log, .Log10, .Log2, .Fabs, .Minnum, .Maxnum, .Minimum, .Maximum, .Minimumnum, .Maximumnum,
			.Modf, .Copysign, .Floor, .Ceil, .Trunc, .Rint, .Nearbyint, .Round, .Roundeven, .Pow, .Fma, .Fmuladd, .IsFpclass, .Powi, .Canonicalize,
			.FptosiSat, .FptouiSat, .Lround, .Llround, .Lrint, .Llrint, .Ucmp, .Scmp:
			// Begin integer bit-manipulation.
			// Begin floating-point.
			return true;
		default:
			return false;
		}
	}

	/// Identifies if the vector form of the intrinsic has a scalar operand.
	public static bool IsVectorIntrinsicWithScalarOpAtArg(IntrinsicID id, int scalarOpdIdx)
	{
		// Vector predication intrinsics are never split into lanes here, so their vector length is not looked at.

		switch (id)
		{
		case .Abs, .VpAbs, .Ctlz, .VpCtlz, .Cttz, .VpCttz, .IsFpclass, .VpIsFpclass, .Powi, .VectorExtract:
			return scalarOpdIdx == 1;
		case .SmulFix, .SmulFixSat, .UmulFix, .UmulFixSat:
			return scalarOpdIdx == 2;
		case .ExperimentalVpSplice:
			return (scalarOpdIdx == 2) || (scalarOpdIdx == 4);
		default:
			return false;
		}
	}

	/// Given a vector and an element number, see if the scalar value is
	/// already around as a register, for example if it were inserted then extracted
	/// from the vector.
	public static Value FindScalarElement(Value v, int eltNo)
	{
		let vTy = v.mType;
		// For fixed-length vector, return poison for out of range access.
		if (let fvTy = vTy.AsFixedVector)
		{
			int width = (int)fvTy.NumElements;
			if (eltNo >= width)
				return PoisonValue.Get(fvTy.ElementType);
		}

		if (let c = v as Constant)
			return c.GetAggregateElement(eltNo);

		if (let iii = AsInsertElementInst(v))
		{
			// If this is an insert to a variable element, we don't know what it is.
			uint64 iiElt = 0;
			if (!Match(iii.GetOperand(2), m_ConstantInt(ref iiElt)))
				return null;

			// If this is an insert to the element we are looking for, return the
			// inserted value.
			if (((uint64)eltNo) == iiElt)
				return iii.GetOperand(1);

			// Guard against infinite loop on malformed, unreachable IR.
			if (iii == iii.GetOperand(0))
				return null;

			// Otherwise, the insertelement doesn't modify the value, recurse on its
			// vector input.
			return FindScalarElement(iii.GetOperand(0), eltNo);
		}

		let svi = v as ShuffleVectorInst;
		// Restrict the following transformation to fixed-length vector.
		if ((svi != null) && svi.mType.IsFixedVector)
		{
			int lhsWidth = (int)svi.GetOperand(0).mType.NumElements;
			int inEl = svi.mMask[eltNo];
			if (inEl < 0)
				return PoisonValue.Get(vTy.ElementType);
			if (inEl < ((int)lhsWidth))
				return FindScalarElement(svi.GetOperand(0), inEl);
			return FindScalarElement(svi.GetOperand(1), inEl - lhsWidth);
		}

		// Extract a value from a vector add operation with a constant zero.
		// TODO: Use getBinOpIdentity() to generalize this.
		Value val = null;

		Constant c = null;
		if (Match(v, m_Add(m_Value(ref val), m_Constant(ref c))))
		{
			if (let elt = c.GetAggregateElement(eltNo))
			{
				if (elt.IsNullValue)
					return FindScalarElement(val, eltNo);
			}
		}

		// If the vector is a splat then we can trivially find the scalar element.
		if (vTy.IsScalableVector)
		{
			if (let splat = GetSplatValue(v))
			{
				if (eltNo < (int)vTy.NumElements)
					return splat;
			}
		}

		// Otherwise, we don't know.
		return null;
	}

	/// If all non-negative \p Mask elements are the same value, return that value.
	/// If all elements are negative (undefined) or \p Mask contains different
	/// non-negative values, return -1.
	public static int GetSplatIndex(Span<int32> mask)
	{
		int splatIndex = -1;
		for (let m in mask)
		{
			// Ignore invalid (undefined) mask elements.
			if (m < 0)
				continue;

			// There can be only 1 non-negative mask element value if this is a splat.
			if ((splatIndex != (-1)) && (splatIndex != m))
				return -1;

			// Initialize the splat index to the 1st non-negative mask element.
			splatIndex = m;
		}
		return splatIndex;
	}

	/// Get splat value if the input is a splat vector or return nullptr.
	/// This function is not fully general. It checks only 2 cases:
	/// the input value is (1) a splat constant vector or (2) a sequence
	/// of instructions that broadcasts a scalar at element 0.
	public static Value GetSplatValue(Value v)
	{
		if (v.mType.IsVector)
		{
			if (let c = v as Constant)
				return c.GetSplatValue();
		}

		// shuf (inselt ?, Splat, 0), ?, <0, undef, 0, ...>
		Value splat = null;
		if (Match(v, m_Shuffle(m_InsertElt(m_Value(), m_Value(ref splat), m_ZeroInt()), m_Value(), m_ZeroMask())))
			return splat;

		return null;
	}

	/// Return true if each element of the vector value \p V is poisoned or equal to
	/// every other non-poisoned element. If an index element is specified, either
	/// every element of the vector is poisoned or the element at that index is not
	/// poisoned and equal to every other non-poisoned element.
	/// This may be more powerful than the related getSplatValue() because it is
	/// not limited by finding a scalar source value to a splatted vector.
	public static bool IsSplatValue(Value v, int index = -1, int depth = 0)
	{
		var depth;

		if (v.mType.IsVector)
		{
			if (v is UndefValue)
				return true;
			// FIXME: We can allow undefs, but if Index was specified, we may want to
			//        check that the constant is defined at that index.
			if (let c = v as Constant)
				return c.GetSplatValue() != null;
		}

		if (let shuf = v as ShuffleVectorInst)
		{
			// FIXME: We can safely allow undefs here. If Index was specified, we will
			//        check that the mask elt is defined at the required index.
			if (!AllEqual(shuf.mMask))
				return false;

			// Match any index.
			if (index == (-1))
				return true;

			// Match a specific element. The mask should be defined at and match the
			// specified index.
			return shuf.mMask[index] == index;
		}

		// The remaining tests are all recursive, so bail out if we hit the limit.
		if (depth++ == ValueTracking.cMaxAnalysisRecursionDepth)
			return false;

		// If both operands of a binop are splats, the result is a splat.
		Value x = null;
		Value y = null;
		Value z = null;
		if (Match(v, m_BinOp(m_Value(ref x), m_Value(ref y))))
			return IsSplatValue(x, index, depth) && IsSplatValue(y, index, depth);

		// If all operands of a select are splats, the result is a splat.
		if (Match(v, m_Select(m_Value(ref x), m_Value(ref y), m_Value(ref z))))
			return IsSplatValue(x, index, depth) && IsSplatValue(y, index, depth) && IsSplatValue(z, index, depth);

		// TODO: Add support for unary ops (fneg), casts, intrinsics (overflow ops).
		return false;
	}

	/// Transform a shuffle mask's output demanded element mask into demanded
	/// element masks for the 2 operands, returns false if the mask isn't valid.
	/// Both \p DemandedLHS and \p DemandedRHS are initialised to [SrcWidth].
	/// \p AllowUndefElts permits "-1" indices to be treated as undef.
	public static bool GetShuffleDemandedElts(int srcWidth, Span<int32> mask, APInt demandedElts, ref APInt demandedLHS, ref APInt demandedRHS,
		bool allowUndefElts = false)
	{
		var mask;
		demandedLHS = demandedRHS = APInt.Zero(srcWidth);

		// Early out if we don't demand any elements.
		if (demandedElts.IsZero)
			return true;

		// Simple case of a shuffle with zeroinitializer.
		if (AllOf(mask, scope (elt) => elt == 0))
		{
			demandedLHS.SetBit(0);
			return true;
		}

		for (int i = 0, int end = mask.Length; i != end; i++)
		{
			int m = mask[i];

			if ((!demandedElts[i]) || (allowUndefElts && (m < 0)))
				continue;

			// For undef elements, we don't know anything about the common state of
			// the shuffle result.
			if (m < 0)
				return false;

			if (m < srcWidth)
				demandedLHS.SetBit(m);
			else
				demandedRHS.SetBit(m - srcWidth);
		}

		return true;
	}

	/// Replace each shuffle mask index with the scaled sequential indices for an
	/// equivalent mask of narrowed elements. Mask elements that are less than 0
	/// (sentinel values) are repeated in the output mask.
	///
	/// Example with Scale = 4:
	///   <4 x i32> <3, 2, 0, -1> -->
	///   <16 x i8> <12, 13, 14, 15, 8, 9, 10, 11, 0, 1, 2, 3, -1, -1, -1, -1>
	///
	/// This is the reverse process of widening shuffle mask elements, but it always
	/// succeeds because the indexes can always be multiplied (scaled up) to map to
	/// narrower vector elements.
	public static void NarrowShuffleMaskElts(int scale, Span<int32> mask, List<int32> scaledMask)
	{
		// Fast-path: if no scaling, then it is just a copy.
		if (scale == 1)
		{
			scaledMask.Set(mask);
			return;
		}

		scaledMask.Clear();
		for (let maskElt in mask)
		{
			if (maskElt >= 0)
			{
			}
			for (int sliceElt = 0; sliceElt != scale; sliceElt++)
				scaledMask.Add((maskElt < 0) ? maskElt : (int32)((scale * maskElt) + sliceElt));
		}
	}

	/// Try to transform a shuffle mask by replacing elements with the scaled index
	/// for an equivalent mask of widened elements. If all mask elements that would
	/// map to a wider element of the new mask are the same negative number
	/// (sentinel value), that element of the new mask is the same value. If any
	/// element in a given slice is negative and some other element in that slice is
	/// not the same value, return false (partial matches with sentinel values are
	/// not allowed).
	///
	/// Example with Scale = 4:
	///   <16 x i8> <12, 13, 14, 15, 8, 9, 10, 11, 0, 1, 2, 3, -1, -1, -1, -1> -->
	///   <4 x i32> <3, 2, 0, -1>
	///
	/// This is the reverse process of narrowing shuffle mask elements if it
	/// succeeds. This transform is not always possible because indexes may not
	/// divide evenly (scale down) to map to wider vector elements.
	public static bool WidenShuffleMaskElts(int scale, Span<int32> mask, List<int32> scaledMask)
	{
		var mask;

		// Fast-path: if no scaling, then it is just a copy.
		if (scale == 1)
		{
			scaledMask.Set(mask);
			return true;
		}

		// We must map the original elements down evenly to a type with less elements.
		int numElts = mask.Length;
		if ((numElts % scale) != 0)
			return false;

		scaledMask.Clear();
		scaledMask.Reserve(numElts / scale);

		// Step through the input mask by splitting into Scale-sized slices.
		repeat
		{
			var maskSlice = mask.Slice(0, scale);

			// The first element of the slice determines how we evaluate this slice.
			int sliceFront = maskSlice.Front;
			if (sliceFront < 0)
			{
				// Negative values (undef or other "sentinel" values) must be equal across
				// the entire slice.
				if (!AllEqual(maskSlice))
					return false;
				scaledMask.Add((int32)sliceFront);
			}
			else
			{
				// A positive mask element must be cleanly divisible.
				if ((sliceFront % scale) != 0)
					return false;
				// Elements of the slice must be consecutive.
				for (int i = 1; i < scale; i++)
				{
					if (maskSlice[i] != (sliceFront + i))
						return false;
				}
				scaledMask.Add((int32)(sliceFront / scale));
			}
			mask = mask.Slice(scale);
		}
		while (!mask.IsEmpty);

		// All elements of the original mask can be scaled down to map to the elements
		// of a mask with wider elements.
		return true;
	}

	/// A variant of the previous method which is specialized for Scale=2, and
	/// treats -1 as undef and allows widening when a wider element is partially
	/// undef in the narrow form of the mask.  This transformation discards
	/// information about which bytes in the original shuffle were undef.
	public static bool WidenShuffleMaskElts(Span<int32> m, List<int32> newMask)
	{
		int numElts = m.Length;
		if ((numElts % 2) != 0)
			return false;

		newMask.Clear();
		for (int i = 0; i < numElts; i += 2)
		{
			int m0 = m[i];
			int m1 = m[i + 1];

			// If both elements are undef, new mask is undef too.
			if ((m0 == (-1)) && (m1 == (-1)))
			{
				newMask.Add(-1);
				continue;
			}

			if ((m0 == (-1)) && (m1 != (-1)) && ((m1 % 2) == 1))
			{
				newMask.Add((int32)(m1 / 2));
				continue;
			}

			if ((m0 != (-1)) && ((m0 % 2) == 0) && (((m0 + 1) == m1) || (m1 == (-1))))
			{
				newMask.Add((int32)(m0 / 2));
				continue;
			}

			newMask.Clear();
			return false;
		}

		return true;
	}

	/// Attempt to narrow/widen the \p Mask shuffle mask to the \p NumDstElts target
	/// width. Internally this will call narrowShuffleMaskElts/widenShuffleMaskElts.
	/// This will assert unless NumDstElts is a multiple of Mask.size (or
	/// vice-versa). Returns false on failure, and ScaledMask will be in an
	/// undefined state.
	public static bool ScaleShuffleMaskElts(int numDstElts, Span<int32> mask, List<int32> scaledMask)
	{
		int numSrcElts = mask.Length;

		// Fast-path: if no scaling, then it is just a copy.
		if (numSrcElts == numDstElts)
		{
			scaledMask.Set(mask);
			return true;
		}

		// Ensure we can find a whole scale factor.

		if (numSrcElts > numDstElts)
		{
			int scale = numSrcElts / numDstElts;
			return WidenShuffleMaskElts(scale, mask, scaledMask);
		}

		int scale = numDstElts / numSrcElts;
		NarrowShuffleMaskElts(scale, mask, scaledMask);
		return true;
	}

	/// Repetitively apply `widenShuffleMaskElts()` for as long as it succeeds,
	/// to get the shuffle mask with widest possible elements.
	public static void GetShuffleMaskWithWidestElts(Span<int32> mask, List<int32> scaledMask)
	{
		var output = scope List<int32>();
		var tmp = scope:: List<int32>();
		var inputMask = mask;
		for (int scale = 2; scale <= inputMask.Length; scale++)
		{
			while (WidenShuffleMaskElts(scale, inputMask, output))
			{
				inputMask = output;
				Swap!(output, tmp);
			}
		}
		scaledMask.Set(inputMask);
	}

	/// Compute the demanded elements mask of horizontal binary operations. A
	/// horizontal operation combines two adjacent elements in a vector operand.
	/// This function returns a mask for the elements that correspond to the first
	/// operand of this horizontal combination. For example, for two vectors
	/// [X1, X2, X3, X4] and [Y1, Y2, Y3, Y4], the resulting mask can include the
	/// elements X1, X3, Y1, and Y3. To get the other operands, simply shift the
	/// result of this function to the left by 1.
	///
	/// \param VectorBitWidth the total bit width of the vector
	/// \param DemandedElts   the demanded elements mask for the operation
	/// \param DemandedLHS    the demanded elements mask for the left operand
	/// \param DemandedRHS    the demanded elements mask for the right operand
	public static void GetHorizDemandedEltsForFirstOperand(int vectorBitWidth, APInt demandedElts, ref APInt demandedLHS, ref APInt demandedRHS)
	{
		int numLanes = vectorBitWidth / 128;
		int numElts = demandedElts.Width;
		int numEltsPerLane = numElts / numLanes;
		int halfEltsPerLane = numEltsPerLane / 2;

		demandedLHS = APInt.Zero(numElts);
		demandedRHS = APInt.Zero(numElts);

		// Map DemandedElts to the horizontal operands.
		for (int idx = 0; idx != numElts; idx++)
		{
			if (!demandedElts[idx])
				continue;
			int laneIdx = (idx / numEltsPerLane) * numEltsPerLane;
			int localIdx = idx % numEltsPerLane;
			if (localIdx < halfEltsPerLane)
				demandedLHS.SetBit(laneIdx + (2 * localIdx));
			else
			{
				localIdx -= halfEltsPerLane;
				demandedRHS.SetBit(laneIdx + (2 * localIdx));
			}
		}
	}

	/// Given a mask vector of i1, Return true if all of the elements of this
	/// predicate mask are known to be false or undef.  That is, return true if all
	/// lanes can be assumed inactive.
	public static bool MaskIsAllZeroOrUndef(Value mask)
	{
		let constMask = mask as Constant;
		if (constMask == null)
			return false;
		if (constMask.IsNullValue || (constMask is UndefValue))
			return true;
		if (constMask.mType.IsScalableVector)
			return false;
		for (int i = 0, int end = (int)constMask.mType.NumElements; i != end; i++)
		{
			if (let maskElt = constMask.GetAggregateElement(i))
			{
				if (maskElt.IsNullValue || (maskElt is UndefValue))
					continue;
			}
			return false;
		}
		return true;
	}

	/// Given a mask vector of i1, Return true if all of the elements of this
	/// predicate mask are known to be true or undef.  That is, return true if all
	/// lanes can be assumed active.
	public static bool MaskIsAllOneOrUndef(Value mask)
	{
		let constMask = mask as Constant;
		if (constMask == null)
			return false;
		if (constMask.IsAllOnesValue || (constMask is UndefValue))
			return true;
		if (constMask.mType.IsScalableVector)
			return false;
		for (int i = 0, int end = (int)constMask.mType.NumElements; i != end; i++)
		{
			if (let maskElt = constMask.GetAggregateElement(i))
			{
				if (maskElt.IsAllOnesValue || (maskElt is UndefValue))
					continue;
			}
			return false;
		}
		return true;
	}

	/// Given a mask vector of i1, Return true if any of the elements of this
	/// predicate mask are known to be true or undef.  That is, return true if at
	/// least one lane can be assumed active.
	public static bool MaskContainsAllOneOrUndef(Value mask)
	{
		let constMask = mask as Constant;
		if (constMask == null)
			return false;
		if (constMask.IsAllOnesValue || (constMask is UndefValue))
			return true;
		if (constMask.mType.IsScalableVector)
			return false;
		for (int i = 0, int end = (int)constMask.mType.NumElements; i != end; i++)
		{
			if (let maskElt = constMask.GetAggregateElement(i))
			{
				if (maskElt.IsAllOnesValue || (maskElt is UndefValue))
					return true;
			}
		}
		return false;
	}

	/// TODO: This is a lot like known bits, but for
	/// vectors.  Is there something we can common this with?
	public static APInt PossiblyDemandedEltsInMask(Value mask)
	{
		int vWidth = (int)mask.mType.NumElements;
		var demandedElts = APInt.AllOnes(vWidth);
		if (let cv = AsConstantVector(mask))
		{
			for (int i = 0; i < vWidth; i++)
			{
				if (cv.GetAggregateElement(i).IsNullValue)
					demandedElts.ClearBit(i);
			}
		}
		return demandedElts;
	}

	/// Splits a mask over registers into shuffles of one or two registers, in the order in which they are to be made. The mask may name elements of two values.
	/// The actions get the mask, the number of the input registers and that of the output; that for two registers also whether this is the first one for the
	/// output. Its first input takes the result, for the next shuffles.
	public static void ProcessShuffleMasks(Span<int32> mask, int numSourceRegs, int numDestRegs, int numUsedRegs, delegate void() noInputAction,
		delegate void(Span<int32> mask, int source, int dest) singleInputAction,
		delegate void(Span<int32> mask, int first, int second, bool isNewReg) manyInputsAction)
	{
		// Try to perform better estimation of the permutation.
		// 1. Split the source/destination vectors into real registers.
		// 2. Do the mask analysis to identify which real registers are permuted.
		let size = mask.Length;
		let destSize = size / numDestRegs;
		let sourceSize = size / numSourceRegs;
		for (int dest < numUsedRegs)
		{
			// By source register; empty if it is not used.
			let regMasks = scope List<int32>[2 * numSourceRegs];
			for (int i < regMasks.Count)
				regMasks[i] = new .();
			defer
			{
				for (let regMask in regMasks)
					delete regMask;
			}
			int numSources = 0;
			// Check that the values in dest registers are in the one src register.
			for (int k < destSize)
			{
				int index = dest * destSize + k;
				if (index == size)
					break;
				if ((mask[index] >= 2 * size) || (mask[index] == -1))
					continue;
				int maskIndex = mask[index] % size;
				int sourceReg = maskIndex / sourceSize + ((mask[index] >= size) ? numSourceRegs : 0);
				// Add a cost of PermuteTwoSrc for each new source register permute, if we have more than one source registers.
				let regMask = regMasks[sourceReg];
				if (regMask.IsEmpty)
				{
					for (int i < destSize)
						regMask.Add(-1);
					numSources++;
				}
				regMask[k] = (int32)(maskIndex % sourceSize);
			}

			if (numSources == 0)
			{
				// No input vectors were used!
				noInputAction();
				continue;
			}
			if (numSources == 1)
			{
				for (int i < regMasks.Count)
				{
					if (!regMasks[i].IsEmpty)
						singleInputAction(regMasks[i], i, dest);
				}
				continue;
			}
			// The first mask is a permutation of a single register. Since we have >2 input registers to shuffle, we merge the masks for 2 first registers and
			// generate a shuffle of 2 registers rather than the reordering of the first register and then shuffle with the second register. Next, generate the
			// shuffles of the resulting register + the remaining registers from the list.
			void CombineMasks(List<int32> first, List<int32> second)
			{
				for (int i < first.Count)
				{
					if (second[i] != -1)
						first[i] = second[i] + (int32)first.Count;
				}
			}
			void NormalizeMask(List<int32> list)
			{
				for (int i < list.Count)
				{
					if (list[i] != -1)
						list[i] = (int32)i;
				}
			}
			int secondIndex;
			bool isNewReg = true;
			repeat
			{
				int firstIndex = -1;
				secondIndex = -1;
				List<int32> firstMask = null, secondMask = null;
				for (int i < regMasks.Count)
				{
					let regMask = regMasks[i];
					if (regMask.IsEmpty)
						continue;
					if (firstIndex == secondIndex)
					{
						firstIndex = i;
						firstMask = regMask;
						continue;
					}
					CombineMasks(firstMask, regMask);
					manyInputsAction(firstMask, firstIndex, i, isNewReg);
					isNewReg = false;
					NormalizeMask(firstMask);
					regMask.Clear();
					secondMask = firstMask;
					secondIndex = firstIndex;
				}
				if ((firstIndex != secondIndex) && (secondIndex >= 0))
				{
					CombineMasks(secondMask, firstMask);
					manyInputsAction(secondMask, secondIndex, firstIndex, isNewReg);
					isNewReg = false;
					regMasks[firstIndex].Clear();
					NormalizeMask(secondMask);
				}
			}
			while (secondIndex >= 0);
		}
	}
}
