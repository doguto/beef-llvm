// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the shuffle mask queries of llvm/lib/IR/Instructions.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

extension ShuffleVectorInst
{
	int NumSourceElements => (int)GetOperand(0).mType.NumElements;

	/// The result has a different number of lanes than the operands.
	public bool ChangesLength => GetOperand(0).mType.ElementCount != mType.ElementCount;
	public bool IncreasesLength => GetOperand(0).mType.NumElements < mType.NumElements;
	public bool IsSingleSource => !ChangesLength && IsSingleSourceMask(mMask, NumSourceElements);
	public bool IsIdentity => !mType.IsScalableVector && !ChangesLength && IsIdentityMask(mMask, NumSourceElements);
	public bool IsReverse => !ChangesLength && IsReverseMask(mMask, NumSourceElements);
	public bool IsZeroEltSplat => !ChangesLength && IsZeroEltSplatMask(mMask, NumSourceElements);
	public bool IsSelect => !ChangesLength && IsSelectMask(mMask, NumSourceElements);
	public bool IsTranspose => !ChangesLength && IsTransposeMask(mMask, NumSourceElements);

	/// Swaps the operands and adjusts the mask, which keeps the result the same.
	public void Commute()
	{
		CommuteMask(mMask, NumSourceElements);
		let first = GetOperand(0);
		SetOperand(0, GetOperand(1));
		SetOperand(1, first);
	}

	/// Changes a mask for swapped inputs.
	public static void CommuteMask(List<int32> mask, int inputElements)
	{
		for (var lane in ref mask)
		{
			if (lane != cPoison)
				lane += (int32)((lane < inputElements) ? inputElements : -inputElements);
		}
	}

	/// Return true if this shuffle mask chooses elements from exactly one source
	/// vector.
	/// Example: <7,5,undef,7>
	/// This assumes that vector operands (of length \p NumSrcElts) are the same
	/// length as the mask.
	public static bool IsSingleSourceMask(Span<int32> mask, int numSrcElts)
	{
		// We don't have vector operand size information, so assume operands are the
		// same size as the mask.
		return IsSingleSourceMaskImpl(mask, numSrcElts);
	}

	/// Return true if this shuffle mask chooses elements from exactly one source
	/// vector without lane crossings. A shuffle using this mask is not
	/// necessarily a no-op because it may change the number of elements from its
	/// input vectors or it may provide demanded bits knowledge via undef lanes.
	/// Example: <undef,undef,2,3>
	public static bool IsIdentityMask(Span<int32> mask, int numSrcElts)
	{
		if (mask.Length != (numSrcElts))
			return false;
		// We don't have vector operand size information, so assume operands are the
		// same size as the mask.
		return IsIdentityMaskImpl(mask, numSrcElts);
	}

	/// Return true if this shuffle mask swaps the order of elements from exactly
	/// one source vector.
	/// Example: <7,6,undef,4>
	/// This assumes that vector operands (of length \p NumSrcElts) are the same
	/// length as the mask.
	public static bool IsReverseMask(Span<int32> mask, int numSrcElts)
	{
		if (mask.Length != (numSrcElts))
			return false;
		if (!ShuffleVectorInst.IsSingleSourceMask(mask, numSrcElts))
			return false;

		// The number of elements in the mask must be at least 2.
		if (numSrcElts < 2)
			return false;

		for (int i = 0, int end = mask.Length; i < end; i++)
		{
			if (mask[i] == (-1))
				continue;
			if ((mask[i] != ((numSrcElts - 1) - i)) && (mask[i] != (((numSrcElts + numSrcElts) - 1) - i)))
				return false;
		}
		return true;
	}

	/// Return true if this shuffle mask chooses all elements with the same value
	/// as the first element of exactly one source vector.
	/// Example: <4,undef,undef,4>
	/// This assumes that vector operands (of length \p NumSrcElts) are the same
	/// length as the mask.
	public static bool IsZeroEltSplatMask(Span<int32> mask, int numSrcElts)
	{
		if (mask.Length != (numSrcElts))
			return false;
		if (!ShuffleVectorInst.IsSingleSourceMask(mask, numSrcElts))
			return false;
		for (int i = 0, int end = mask.Length; i < end; i++)
		{
			if (mask[i] == (-1))
				continue;
			if ((mask[i] != 0) && (mask[i] != numSrcElts))
				return false;
		}
		return true;
	}

	/// Return true if this shuffle mask chooses elements from its source vectors
	/// without lane crossings. A shuffle using this mask would be
	/// equivalent to a vector select with a constant condition operand.
	/// Example: <4,1,6,undef>
	/// This returns false if the mask does not choose from both input vectors.
	/// In that case, the shuffle is better classified as an identity shuffle.
	/// This assumes that vector operands are the same length as the mask
	/// (a length-changing shuffle can never be equivalent to a vector select).
	public static bool IsSelectMask(Span<int32> mask, int numSrcElts)
	{
		if (mask.Length != (numSrcElts))
			return false;
		// Select is differentiated from identity. It requires using both sources.
		if (ShuffleVectorInst.IsSingleSourceMask(mask, numSrcElts))
			return false;
		for (int i = 0, int end = mask.Length; i < end; i++)
		{
			if (mask[i] == (-1))
				continue;
			if ((mask[i] != i) && (mask[i] != (numSrcElts + i)))
				return false;
		}
		return true;
	}

	/// Return true if this shuffle mask is a transpose mask.
	/// Transpose vector masks transpose a 2xn matrix. They read corresponding
	/// even- or odd-numbered vector elements from two n-dimensional source
	/// vectors and write each result into consecutive elements of an
	/// n-dimensional destination vector. Two shuffles are necessary to complete
	/// the transpose, one for the even elements and another for the odd elements.
	/// This description closely follows how the TRN1 and TRN2 AArch64
	/// instructions operate.
	///
	/// For example, a simple 2x2 matrix can be transposed with:
	///
	///   ; Original matrix
	///   m0 = < a, b >
	///   m1 = < c, d >
	///
	///   ; Transposed matrix
	///   t0 = < a, c > = shufflevector m0, m1, < 0, 2 >
	///   t1 = < b, d > = shufflevector m0, m1, < 1, 3 >
	///
	/// For matrices having greater than n columns, the resulting nx2 transposed
	/// matrix is stored in two result vectors such that one vector contains
	/// interleaved elements from all the even-numbered rows and the other vector
	/// contains interleaved elements from all the odd-numbered rows. For example,
	/// a 2x4 matrix can be transposed with:
	///
	///   ; Original matrix
	///   m0 = < a, b, c, d >
	///   m1 = < e, f, g, h >
	///
	///   ; Transposed matrix
	///   t0 = < a, e, c, g > = shufflevector m0, m1 < 0, 4, 2, 6 >
	///   t1 = < b, f, d, h > = shufflevector m0, m1 < 1, 5, 3, 7 >
	public static bool IsTransposeMask(Span<int32> mask, int numSrcElts)
	{
		// Example masks that will return true:
		// v1 = <a, b, c, d>
		// v2 = <e, f, g, h>
		// trn1 = shufflevector v1, v2 <0, 4, 2, 6> = <a, e, c, g>
		// trn2 = shufflevector v1, v2 <1, 5, 3, 7> = <b, f, d, h>
		if (mask.Length != (numSrcElts))
			return false;
		// 1. The number of elements in the mask must be a power-of-2 and at least 2.
		int sz = mask.Length;
		if ((sz < 2) || (!MathExtras.IsPowerOf2((uint64)sz)))
			return false;

		// 2. The first element of the mask must be either a 0 or a 1.
		if ((mask[0] != 0) && (mask[0] != 1))
			return false;

		// 3. The difference between the first 2 elements must be equal to the
		// number of elements in the mask.
		if ((mask[1] - mask[0]) != numSrcElts)
			return false;

		// 4. The difference between consecutive even-numbered and odd-numbered
		// elements must be equal to 2.
		for (int i = 2; i < sz; i++)
		{
			int maskEltVal = mask[i];
			if (maskEltVal == (-1))
				return false;
			int maskEltPrevVal = mask[i - 2];
			if ((maskEltVal - maskEltPrevVal) != 2)
				return false;
		}
		return true;
	}

	/// Return true if this shuffle mask is a splice mask, concatenating the two
	/// inputs together and then extracts an original width vector starting from
	/// the splice index.
	/// Example: shufflevector <4 x n> A, <4 x n> B, <1,2,3,4>
	/// This assumes that vector operands (of length \p NumSrcElts) are the same
	/// length as the mask.
	public static bool IsSpliceMask(Span<int32> mask, int numSrcElts, ref int index)
	{
		if (mask.Length != (numSrcElts))
			return false;
		// Example: shufflevector <4 x n> A, <4 x n> B, <1,2,3,4>
		int startIndex = -1;
		for (int i = 0, int end = mask.Length; i != end; i++)
		{
			int maskEltVal = mask[i];
			if (maskEltVal == (-1))
				continue;

			if (startIndex == (-1))
			{
				// Don't support a StartIndex that begins in the second input, or if the
				// first non-undef index would access below the StartIndex.
				if ((maskEltVal < i) || (numSrcElts <= (maskEltVal - i)))
					return false;

				startIndex = maskEltVal - i;
				continue;
			}

			// Splice is sequential starting from StartIndex.
			if (maskEltVal != (startIndex + i))
				return false;
		}

		if (startIndex == (-1))
			return false;

		// NOTE: This accepts StartIndex == 0 (COPY).
		index = startIndex;
		return true;
	}

	/// Return true if this shuffle mask is an extract subvector mask.
	/// A valid extract subvector mask returns a smaller vector from a single
	/// source operand. The base extraction index is returned as well.
	public static bool IsExtractSubvectorMask(Span<int32> mask, int numSrcElts, ref int index)
	{
		// Must extract from a single source.
		if (!IsSingleSourceMaskImpl(mask, numSrcElts))
			return false;

		// Must be smaller (else this is an Identity shuffle).
		if (numSrcElts <= (mask.Length))
			return false;

		// Find start of extraction, accounting that we may start with an UNDEF.
		int subIndex = -1;
		for (int i = 0, int e = mask.Length; i != e; i++)
		{
			int m = mask[i];
			if (m < 0)
				continue;
			int offset = (m % numSrcElts) - i;
			if ((0 <= subIndex) && (subIndex != offset))
				return false;
			subIndex = offset;
		}

		if ((0 <= subIndex) && ((subIndex + (mask.Length)) <= numSrcElts))
		{
			index = subIndex;
			return true;
		}
		return false;
	}

	/// Return true if this shuffle mask is an insert subvector mask.
	/// A valid insert subvector mask inserts the lowest elements of a second
	/// source operand into an in-place first source operand.
	/// Both the sub vector width and the insertion index is returned.
	public static bool IsInsertSubvectorMask(Span<int32> mask, int numSrcElts, ref int numSubElts, ref int index)
	{
		int numMaskElts = mask.Length;

		// Don't try to match if we're shuffling to a smaller size.
		if (numMaskElts < numSrcElts)
			return false;

		// TODO: We don't recognize self-insertion/widening.
		if (IsSingleSourceMaskImpl(mask, numSrcElts))
			return false;

		// Determine which mask elements are attributed to which source.
		var undefElts = APInt.Zero(numMaskElts);
		var src0Elts = APInt.Zero(numMaskElts);
		var src1Elts = APInt.Zero(numMaskElts);
		bool src0Identity = true;
		bool src1Identity = true;

		for (int i = 0; i != numMaskElts; i++)
		{
			int m = mask[i];
			if (m < 0)
			{
				undefElts.SetBit(i);
				continue;
			}
			if (m < numSrcElts)
			{
				src0Elts.SetBit(i);
				src0Identity &= m == i;
				continue;
			}
			src1Elts.SetBit(i);
			src1Identity &= m == (i + numSrcElts);
		}

		// Determine lo/hi span ranges.
		// TODO: How should we handle undefs at the start of subvector insertions?
		int src0Lo = src0Elts.CountTrailingZeros();
		int src1Lo = src1Elts.CountTrailingZeros();
		int src0Hi = numMaskElts - src0Elts.CountLeadingZeros();
		int src1Hi = numMaskElts - src1Elts.CountLeadingZeros();

		// If src0 is in place, see if the src1 elements is inplace within its own
		// span.
		if (src0Identity)
		{
			int numSub1Elts = src1Hi - src1Lo;
			let sub1Mask = mask.Slice(src1Lo, numSub1Elts);
			if (IsIdentityMaskImpl(sub1Mask, numSrcElts))
			{
				numSubElts = numSub1Elts;
				index = src1Lo;
				return true;
			}
		}

		// If src1 is in place, see if the src0 elements is inplace within its own
		// span.
		if (src1Identity)
		{
			int numSub0Elts = src0Hi - src0Lo;
			let sub0Mask = mask.Slice(src0Lo, numSub0Elts);
			if (IsIdentityMaskImpl(sub0Mask, numSrcElts))
			{
				numSubElts = numSub0Elts;
				index = src0Lo;
				return true;
			}
		}

		return false;
	}

	/// Return true if this shuffle lengthens exactly one source vector with
	/// undefs in the high elements.
	public bool IsIdentityWithPadding
	{
		get
		{
			// FIXME: Not currently possible to express a shuffle mask for a scalable
			// vector for this case.
			if (mType.IsScalableVector)
				return false;

			int numOpElts = (int)GetOperand(0).mType.NumElements;
			int numMaskElts = (int)mType.NumElements;
			if (numMaskElts <= numOpElts)
				return false;

			// The first part of the mask must choose elements from exactly 1 source op.
			let mask = mMask;
			if (!IsIdentityMaskImpl(mask, numOpElts))
				return false;

			// All extending must be with undef elements.
			for (int i = numOpElts; i < numMaskElts; i++)
			{
				if (mask[i] != (-1))
					return false;
			}

			return true;
		}
	}

	/// Return true if this shuffle extracts the first N elements of exactly one
	/// source vector.
	public bool IsIdentityWithExtract
	{
		get
		{
			// FIXME: Not currently possible to express a shuffle mask for a scalable
			// vector for this case.
			if (mType.IsScalableVector)
				return false;

			int numOpElts = (int)GetOperand(0).mType.NumElements;
			int numMaskElts = (int)mType.NumElements;
			if (numMaskElts >= numOpElts)
				return false;

			return IsIdentityMaskImpl(mMask, numOpElts);
		}
	}

	/// Return true if this shuffle concatenates its 2 source vectors. This
	/// returns false if either input is undefined. In that case, the shuffle is
	/// is better classified as an identity with padding operation.
	public bool IsConcat
	{
		get
		{
			// Vector concatenation is differentiated from identity with padding.
			if ((GetOperand(0) is UndefValue) || (GetOperand(1) is UndefValue))
				return false;

			// FIXME: Not currently possible to express a shuffle mask for a scalable
			// vector for this case.
			if (mType.IsScalableVector)
				return false;

			int numOpElts = (int)GetOperand(0).mType.NumElements;
			int numMaskElts = (int)mType.NumElements;
			if (numMaskElts != (numOpElts * 2))
				return false;

			// Use the mask length rather than the operands' vector lengths here. We
			// already know that the shuffle returns a vector twice as long as the inputs,
			// and neither of the inputs are undef vectors. If the mask picks consecutive
			// elements from both inputs, then this is a concatenation of the inputs.
			return IsIdentityMaskImpl(mMask, numMaskElts);
		}
	}

	static bool IsSingleSourceMaskImpl(Span<int32> mask, int numOpElts)
	{
		bool usesLHS = false;
		bool usesRHS = false;
		for (let i in mask)
		{
			if (i == (-1))
				continue;
			usesLHS |= i < numOpElts;
			usesRHS |= i >= numOpElts;
			if (usesLHS && usesRHS)
				return false;
		}
		// Allow for degenerate case: completely undef mask means neither source is used.
		return usesLHS || usesRHS;
	}

	static bool IsIdentityMaskImpl(Span<int32> mask, int numOpElts)
	{
		if (!IsSingleSourceMaskImpl(mask, numOpElts))
			return false;
		for (int i = 0, int numMaskElts = mask.Length; i < numMaskElts; i++)
		{
			if (mask[i] == (-1))
				continue;
			if ((mask[i] != i) && (mask[i] != (numOpElts + i)))
				return false;
		}
		return true;
	}
}
