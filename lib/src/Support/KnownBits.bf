// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/KnownBits.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;

namespace BeefLLVM.Support;

// Struct for tracking the known zeros and ones of a value.
struct KnownBits
{
	public APInt mZero;
	public APInt mOne;

	public this() { this = default; }

	public static bool operator==(KnownBits a, KnownBits b) => (a.mZero == b.mZero) && (a.mOne == b.mOne);
	public static bool operator!=(KnownBits a, KnownBits b) => !(a == b);

	public static KnownBits operator&(KnownBits lhs, KnownBits rhs)
	{
		var result = lhs;
		result &= rhs;
		return result;
	}

	public static KnownBits operator|(KnownBits lhs, KnownBits rhs)
	{
		var result = lhs;
		result |= rhs;
		return result;
	}

	public static KnownBits operator^(KnownBits lhs, KnownBits rhs)
	{
		var result = lhs;
		result ^= rhs;
		return result;
	}

	/// Bits as text, highest first. ! stands for a conflict and ? for an unknown bit.
	public override void ToString(String text)
	{
		for (int i = BitWidth - 1; i >= 0; i--)
			text.Append(mZero[i] ? (mOne[i] ? '!' : '0') : (mOne[i] ? '1' : '?'));
	}

	// Internal constructor for creating a KnownBits from two APInts.
	public this(APInt zero, APInt one)
	{
		mZero = zero;
		mOne = one;
	}

	/// Create a known bits object of BitWidth bits initialized to unknown.
	public this(int bitWidth)
	{
		mZero = APInt(bitWidth, 0);
		mOne = APInt(bitWidth, 0);
	}

	/// Get the bit width of this value.
	public int BitWidth => mZero.Width;

	/// Returns true if there is conflicting information.
	public bool HasConflict => mZero.Intersects(mOne);

	/// Returns true if we know the value of all bits.
	public bool IsConstant => (mZero.PopCount() + mOne.PopCount()) == BitWidth;

	/// Returns the value when all bits have a known value. This just returns One
	/// with a protective assertion.
	public APInt Constant => mOne;

	/// Returns true if we don't know any bits.
	public bool IsUnknown => mZero.IsZero && mOne.IsZero;

	/// Returns true if we don't know the sign bit.
	public bool IsSignUnknown => (!mZero.IsNegative) && (!mOne.IsNegative);

	/// Resets the known state of all bits.
	public void ResetAll() mut
	{
		mZero.ClearAllBits();
		mOne.ClearAllBits();
	}

	/// Returns true if value is all zero.
	public bool IsZero => mZero.IsAllOnes;

	/// Returns true if value is all one bits.
	public bool IsAllOnes => mOne.IsAllOnes;

	/// Make all bits known to be zero and discard any previous information.
	public void SetAllZero() mut
	{
		mZero.SetAllBits();
		mOne.ClearAllBits();
	}

	/// Make all bits known to be one and discard any previous information.
	public void SetAllOnes() mut
	{
		mZero.ClearAllBits();
		mOne.SetAllBits();
	}

	/// Make all bits known to be both zero and one. Useful before a loop that
	/// calls intersectWith.
	public void SetAllConflict() mut
	{
		mZero.SetAllBits();
		mOne.SetAllBits();
	}

	/// Returns true if this value is known to be negative.
	public bool IsNegative => mOne.IsNegative;

	/// Returns true if this value is known to be non-negative.
	public bool IsNonNegative => mZero.IsNegative;

	/// Returns true if this value is known to be non-zero.
	public bool IsNonZero => !mOne.IsZero;

	/// Returns true if this value is known to be positive.
	public bool IsStrictlyPositive => mZero.IsNegative && (!mOne.IsZero);

	/// Returns true if this value is known to be non-positive.
	public bool IsNonPositive => !SignedMaxValue.IsStrictlyPositive;

	/// Make this value negative.
	public void MakeNegative() mut
	{
		mOne.SetSignBit();
	}

	/// Make this value non-negative.
	public void MakeNonNegative() mut
	{
		mZero.SetSignBit();
	}

	/// Return the minimal unsigned value possible given these KnownBits.
	public APInt MinValue
	{
		get
		{
			// Assume that all bits that aren't known-ones are zeros.
			return mOne;
		}
	}

	/// Return the minimal signed value possible given these KnownBits.
	public APInt SignedMinValue
	{
		get
		{
			// Assume that all bits that aren't known-ones are zeros.
			var min = mOne;
			// Sign bit is unknown.
			if (!mZero.IsNegative)
				min.SetSignBit();
			return min;
		}
	}

	/// Return the maximal unsigned value possible given these KnownBits.
	public APInt MaxValue
	{
		get
		{
			// Assume that all bits that aren't known-zeros are ones.
			return ~mZero;
		}
	}

	/// Return the maximal signed value possible given these KnownBits.
	public APInt SignedMaxValue
	{
		get
		{
			// Assume that all bits that aren't known-zeros are ones.
			var max = ~mZero;
			// Sign bit is unknown.
			if (!mOne.IsNegative)
				max.ClearSignBit();
			return max;
		}
	}

	/// Return known bits for a truncation of the value we're tracking.
	public KnownBits Trunc(int bitWidth)
	{
		return KnownBits(mZero.Trunc(bitWidth), mOne.Trunc(bitWidth));
	}

	/// Return known bits for an "any" extension of the value we're tracking,
	/// where we don't know anything about the extended bits.
	public KnownBits AnyExt(int bitWidth)
	{
		return KnownBits(mZero.ZExt(bitWidth), mOne.ZExt(bitWidth));
	}

	/// Return known bits for a zero extension of the value we're tracking.
	public KnownBits ZExt(int bitWidth)
	{
		int oldBitWidth = BitWidth;
		var newZero = mZero.ZExt(bitWidth);
		newZero.SetBitsFrom(oldBitWidth);
		return KnownBits(newZero, mOne.ZExt(bitWidth));
	}

	/// Return known bits for a sign extension of the value we're tracking.
	public KnownBits SExt(int bitWidth)
	{
		return KnownBits(mZero.SExt(bitWidth), mOne.SExt(bitWidth));
	}

	/// Return known bits for an "any" extension or truncation of the value we're
	/// tracking.
	public KnownBits AnyExtOrTrunc(int bitWidth)
	{
		if (bitWidth > BitWidth)
			return this.AnyExt(bitWidth);
		if (bitWidth < BitWidth)
			return this.Trunc(bitWidth);
		return this;
	}

	/// Return known bits for a zero extension or truncation of the value we're
	/// tracking.
	public KnownBits ZExtOrTrunc(int bitWidth)
	{
		if (bitWidth > BitWidth)
			return this.ZExt(bitWidth);
		if (bitWidth < BitWidth)
			return this.Trunc(bitWidth);
		return this;
	}

	/// Return known bits for a sign extension or truncation of the value we're
	/// tracking.
	public KnownBits SExtOrTrunc(int bitWidth)
	{
		if (bitWidth > BitWidth)
			return this.SExt(bitWidth);
		if (bitWidth < BitWidth)
			return this.Trunc(bitWidth);
		return this;
	}

	/// Insert the bits from a smaller known bits starting at bitPosition.
	public void InsertBits(KnownBits subBits, int bitPosition) mut
	{
		mZero.InsertBits(subBits.mZero, bitPosition);
		mOne.InsertBits(subBits.mOne, bitPosition);
	}

	/// Return a subset of the known bits from [bitPosition,bitPosition+numBits).
	public KnownBits ExtractBits(int numBits, int bitPosition)
	{
		return KnownBits(mZero.Extract(numBits, bitPosition), mOne.Extract(numBits, bitPosition));
	}

	/// Concatenate the bits from Lo onto the bottom of *this.  This is
	/// equivalent to:
	///   (this->zext(NewWidth) << Lo.getBitWidth()) | Lo.zext(NewWidth)
	public KnownBits Concat(KnownBits lo)
	{
		return KnownBits(mZero.Concat(lo.mZero), mOne.Concat(lo.mOne));
	}

	/// Returns the minimum number of trailing zero bits.
	public int CountMinTrailingZeros => mZero.CountTrailingOnes();

	/// Returns the minimum number of trailing one bits.
	public int CountMinTrailingOnes => mOne.CountTrailingOnes();

	/// Returns the minimum number of leading zero bits.
	public int CountMinLeadingZeros => mZero.CountLeadingOnes();

	/// Returns the minimum number of leading one bits.
	public int CountMinLeadingOnes => mOne.CountLeadingOnes();

	/// Returns the number of times the sign bit is replicated into the other
	/// bits.
	public int CountMinSignBits
	{
		get
		{
			if (IsNonNegative)
				return CountMinLeadingZeros;
			if (IsNegative)
				return CountMinLeadingOnes;
			// Every value has at least 1 sign bit.
			return 1;
		}
	}

	/// Returns the maximum number of bits needed to represent all possible
	/// signed values with these known bits. This is the inverse of the minimum
	/// number of known sign bits. Examples for bitwidth 5:
	/// 110?? --> 4
	/// 0000? --> 2
	public int CountMaxSignificantBits => (BitWidth - CountMinSignBits) + 1;

	/// Returns the maximum number of trailing zero bits possible.
	public int CountMaxTrailingZeros => mOne.CountTrailingZeros();

	/// Returns the maximum number of trailing one bits possible.
	public int CountMaxTrailingOnes => mZero.CountTrailingZeros();

	/// Returns the maximum number of leading zero bits possible.
	public int CountMaxLeadingZeros => mOne.CountLeadingZeros();

	/// Returns the maximum number of leading one bits possible.
	public int CountMaxLeadingOnes => mZero.CountLeadingZeros();

	/// Returns the number of bits known to be one.
	public int CountMinPopulation => mOne.PopCount();

	/// Returns the maximum number of bits that could be one.
	public int CountMaxPopulation => BitWidth - mZero.PopCount();

	/// Returns the maximum number of bits needed to represent all possible
	/// unsigned values with these known bits. This is the inverse of the
	/// minimum number of leading zeros.
	public int CountMaxActiveBits => BitWidth - CountMinLeadingZeros;

	/// Create known bits from a known constant.
	public static KnownBits MakeConstant(APInt c)
	{
		return KnownBits(~c, c);
	}

	/// Returns KnownBits information that is known to be true for both this and
	/// RHS.
	///
	/// When an operation is known to return one of its operands, this can be used
	/// to combine information about the known bits of the operands to get the
	/// information that must be true about the result.
	public KnownBits IntersectWith(KnownBits rhs)
	{
		return KnownBits(mZero & rhs.mZero, mOne & rhs.mOne);
	}

	/// Returns KnownBits information that is known to be true for either this or
	/// RHS or both.
	///
	/// This can be used to combine different sources of information about the
	/// known bits of a single value, e.g. information about the low bits and the
	/// high bits of the result of a multiplication.
	public KnownBits UnionWith(KnownBits rhs)
	{
		return KnownBits(mZero | rhs.mZero, mOne | rhs.mOne);
	}

	/// Return true if LHS and RHS have no common bits set.
	public static bool HaveNoCommonBitsSet(KnownBits lhs, KnownBits rhs)
	{
		return (lhs.mZero | rhs.mZero).IsAllOnes;
	}

	/// Compute knownbits resulting from addition of LHS and RHS.
	public static KnownBits Add(KnownBits lhs, KnownBits rhs, bool nsw = false, bool nuw = false)
	{
		return KnownBits.ComputeForAddSub(true, nsw, nuw, lhs, rhs);
	}

	/// Compute knownbits resulting from subtraction of LHS and RHS.
	public static KnownBits Sub(KnownBits lhs, KnownBits rhs, bool nsw = false, bool nuw = false)
	{
		return KnownBits.ComputeForAddSub(false, nsw, nuw, lhs, rhs);
	}

	/// Shift known bits left by ShAmt. Shift in bits are unknown.
	public void operator<<=(int shAmt) mut
	{
		mZero = mZero.Shl(shAmt);
		mOne = mOne.Shl(shAmt);
	}

	/// Shift known bits right by ShAmt. Shifted in bits are unknown.
	public void operator>>=(int shAmt) mut
	{
		mZero.LshrInPlace(shAmt);
		mOne.LshrInPlace(shAmt);
	}

	public KnownBits ByteSwap()
	{
		return KnownBits(mZero.ByteSwap(), mOne.ByteSwap());
	}

	public KnownBits ReverseBits()
	{
		return KnownBits(mZero.ReverseBits(), mOne.ReverseBits());
	}

	public static KnownBits FlipSignBit(KnownBits val)
	{
		int signBitPosition = val.BitWidth - 1;
		var zero = val.mZero;
		var one = val.mOne;
		zero.SetBitVal(signBitPosition, val.mOne[signBitPosition]);
		one.SetBitVal(signBitPosition, val.mZero[signBitPosition]);
		return KnownBits(zero, one);
	}

	/// Compute known bits resulting from adding LHS, RHS and a 1-bit Carry.
	public static KnownBits ComputeForAddCarry(KnownBits lhs, KnownBits rhs, KnownBits carry)
	{
		return ComputeForAddCarry(lhs, rhs, !carry.mZero.IsZero, !carry.mOne.IsZero);
	}

	/// Compute known bits resulting from adding LHS and RHS.
	public static KnownBits ComputeForAddSub(bool add, bool nsw, bool nuw, KnownBits lhs, KnownBits rhs)
	{
		int bitWidth = lhs.BitWidth;
		var knownOut = KnownBits(bitWidth);
		// This can be a relatively expensive helper, so optimistically save some
		// work.
		if (lhs.IsUnknown && rhs.IsUnknown)
			return knownOut;

		if ((!lhs.IsUnknown) && (!rhs.IsUnknown))
		{
			if (add)
			{
				// Sum = LHS + RHS + 0
				knownOut = ComputeForAddCarry(lhs, rhs, true, false);
			}
			else
			{
				// Sum = LHS + ~RHS + 1
				var notRHS = rhs;
				Swap!(notRHS.mZero, notRHS.mOne);
				knownOut = ComputeForAddCarry(lhs, notRHS, false, true);
			}
		}

		// Handle add/sub given nsw and/or nuw.
		if (nuw)
		{
			if (add)
			{
				// (add nuw X, Y)
				let minVal = lhs.MinValue.UAddSat(rhs.MinValue);
				// None of the adds can end up overflowing, so min consecutive highbits
				// in minimum possible of X + Y must all remain set.
				if (nsw)
				{
					int numBits = minVal.Trunc(bitWidth - 1).CountLeadingOnes();
					// If we have NSW as well, we also know we can't overflow the signbit so
					// can start counting from 1 bit back.
					knownOut.mOne.SetBits((bitWidth - 1) - numBits, bitWidth - 1);
				}
				knownOut.mOne.SetHighBits(minVal.CountLeadingOnes());
			}
			else
			{
				// (sub nuw X, Y)
				let maxVal = lhs.MaxValue.USubSat(rhs.MinValue);
				// None of the subs can overflow at any point, so any common high bits
				// will subtract away and result in zeros.
				if (nsw)
				{
					// If we have NSW as well, we also know we can't overflow the signbit so
					// can start counting from 1 bit back.
					int numBits = maxVal.Trunc(bitWidth - 1).CountLeadingZeros();
					knownOut.mZero.SetBits((bitWidth - 1) - numBits, bitWidth - 1);
				}
				knownOut.mZero.SetHighBits(maxVal.CountLeadingZeros());
			}
		}

		if (nsw)
		{
			APInt minVal = default;
			APInt maxVal = default;
			if (add)
			{
				// (add nsw X, Y)
				minVal = lhs.SignedMinValue.SAddSat(rhs.SignedMinValue);
				maxVal = lhs.SignedMaxValue.SAddSat(rhs.SignedMaxValue);
			}
			else
			{
				// (sub nsw X, Y)
				minVal = lhs.SignedMinValue.SSubSat(rhs.SignedMaxValue);
				maxVal = lhs.SignedMaxValue.SSubSat(rhs.SignedMinValue);
			}
			if (!minVal.IsNegative)
			{
				// If min is non-negative, result will always be non-neg (can't overflow
				// around).
				int numBits = minVal.Trunc(bitWidth - 1).CountLeadingOnes();
				knownOut.mOne.SetBits((bitWidth - 1) - numBits, bitWidth - 1);
				knownOut.mZero.SetSignBit();
			}
			if (maxVal.IsNegative)
			{
				// If max is negative, result will always be neg (can't overflow around).
				int numBits = maxVal.Trunc(bitWidth - 1).CountLeadingZeros();
				knownOut.mZero.SetBits((bitWidth - 1) - numBits, bitWidth - 1);
				knownOut.mOne.SetSignBit();
			}
		}

		// Just return 0 if the nsw/nuw is violated and we have poison.
		if (knownOut.HasConflict)
			knownOut.SetAllZero();
		return knownOut;
	}

	/// Compute known bits results from subtracting RHS from LHS with 1-bit
	/// Borrow.
	public static KnownBits ComputeForSubBorrow(KnownBits lhs, KnownBits rhs, KnownBits borrow)
	{
		var rhs;

		// LHS - RHS = LHS + ~RHS + 1
		// Carry 1 - Borrow in ::computeForAddCarry
		Swap!(rhs.mZero, rhs.mOne);
		return ComputeForAddCarry(lhs, rhs, !borrow.mOne.IsZero, !borrow.mZero.IsZero);
	}

	/// Return known bits for a in-register sign extension of the value we're
	/// tracking.
	public KnownBits SextInReg(int srcBitWidth)
	{
		int bitWidth = BitWidth;

		if (srcBitWidth == bitWidth)
			return this;

		int extBits = bitWidth - srcBitWidth;
		KnownBits result = .();
		result.mOne = mOne.Shl(extBits);
		result.mZero = mZero.Shl(extBits);
		result.mOne.AshrInPlace(extBits);
		result.mZero.AshrInPlace(extBits);
		return result;
	}

	/// Return KnownBits based on this, but updated given that the underlying
	/// value is known to be greater than or equal to Val.
	public KnownBits MakeGE(APInt val)
	{
		// Count the number of leading bit positions where our underlying value is
		// known to be less than or equal to Val.
		int n = (mZero | val).CountLeadingOnes();

		// For each of those bit positions, if Val has a 1 in that bit then our
		// underlying value must also have a 1.
		var maskedVal = val;
		maskedVal.ClearLowBits(BitWidth - n);
		return KnownBits(mZero, mOne | maskedVal);
	}

	/// Compute known bits for umax(LHS, RHS).
	public static KnownBits UMax(KnownBits lhs, KnownBits rhs)
	{
		// If we can prove that LHS >= RHS then use LHS as the result. Likewise for
		// RHS. Ideally our caller would already have spotted these cases and
		// optimized away the umax operation, but we handle them here for
		// completeness.
		if (lhs.MinValue.UGe(rhs.MaxValue))
			return lhs;
		if (rhs.MinValue.UGe(lhs.MaxValue))
			return rhs;

		// If the result of the umax is LHS then it must be greater than or equal to
		// the minimum possible value of RHS. Likewise for RHS. Any known bits that
		// are common to these two values are also known in the result.
		let l = lhs.MakeGE(rhs.MinValue);
		let r = rhs.MakeGE(lhs.MinValue);
		return l.IntersectWith(r);
	}

	/// Compute known bits for umin(LHS, RHS).
	public static KnownBits UMin(KnownBits lhs, KnownBits rhs)
	{
		// Flip the range of values: [0, 0xFFFFFFFF] <-> [0xFFFFFFFF, 0]
		KnownBits Flip(KnownBits val)
		{
			return KnownBits(val.mOne, val.mZero);
		}
		return Flip(KnownBits.UMax(Flip(lhs), Flip(rhs)));
	}

	/// Compute known bits for smax(LHS, RHS).
	public static KnownBits SMax(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.FlipSignBit(KnownBits.UMax(KnownBits.FlipSignBit(lhs), KnownBits.FlipSignBit(rhs)));
	}

	/// Compute known bits for smin(LHS, RHS).
	public static KnownBits SMin(KnownBits lhs, KnownBits rhs)
	{
		// Flip the range of values: [-0x80000000, 0x7FFFFFFF] <-> [0xFFFFFFFF, 0]
		KnownBits Flip(KnownBits val)
		{
			int signBitPosition = val.BitWidth - 1;
			var zero = val.mOne;
			var one = val.mZero;
			zero.SetBitVal(signBitPosition, val.mZero[signBitPosition]);
			one.SetBitVal(signBitPosition, val.mOne[signBitPosition]);
			return KnownBits(zero, one);
		}
		return Flip(KnownBits.UMax(Flip(lhs), Flip(rhs)));
	}

	/// Compute known bits for abdu(LHS, RHS).
	public static KnownBits Abdu(KnownBits lhs, KnownBits rhs)
	{
		// If we know which argument is larger, return (sub LHS, RHS) or
		// (sub RHS, LHS) directly.
		if (lhs.MinValue.UGe(rhs.MaxValue))
			return KnownBits.ComputeForAddSub(false, false, false, lhs, rhs);
		if (rhs.MinValue.UGe(lhs.MaxValue))
			return KnownBits.ComputeForAddSub(false, false, false, rhs, lhs);

		// By construction, the subtraction in abdu never has unsigned overflow.
		// Find the common bits between (sub nuw LHS, RHS) and (sub nuw RHS, LHS).
		let diff0 = KnownBits.ComputeForAddSub(false, false, true, lhs, rhs);
		let diff1 = KnownBits.ComputeForAddSub(false, false, true, rhs, lhs);
		return diff0.IntersectWith(diff1);
	}

	/// Compute known bits for abds(LHS, RHS).
	public static KnownBits Abds(KnownBits lhs, KnownBits rhs)
	{
		var lhs;
		var rhs;
		// If we know which argument is larger, return (sub LHS, RHS) or
		// (sub RHS, LHS) directly.
		if (lhs.SignedMinValue.SGe(rhs.SignedMaxValue))
			return KnownBits.ComputeForAddSub(false, false, false, lhs, rhs);
		if (rhs.SignedMinValue.SGe(lhs.SignedMaxValue))
			return KnownBits.ComputeForAddSub(false, false, false, rhs, lhs);

		// Shift both arguments from the signed range to the unsigned range, e.g. from
		// [-0x80, 0x7F] to [0, 0xFF]. This allows us to use "sub nuw" below just like
		// abdu does.
		// Note that we can't just use "sub nsw" instead because abds has signed
		// inputs but an unsigned result, which makes the overflow conditions
		// different.
		int signBitPosition = lhs.BitWidth - 1;
		for (let arg in KnownBits*[?](&lhs, &rhs))
		{
			bool tmp = arg.mZero[signBitPosition];
			arg.mZero.SetBitVal(signBitPosition, arg.mOne[signBitPosition]);
			arg.mOne.SetBitVal(signBitPosition, tmp);
		}

		// Find the common bits between (sub nuw LHS, RHS) and (sub nuw RHS, LHS).
		let diff0 = KnownBits.ComputeForAddSub(false, false, true, lhs, rhs);
		let diff1 = KnownBits.ComputeForAddSub(false, false, true, rhs, lhs);
		return diff0.IntersectWith(diff1);
	}

	/// Compute known bits for shl(LHS, RHS).
	/// NOTE: RHS (shift amount) bitwidth doesn't need to be the same as LHS.
	public static KnownBits Shl(KnownBits lhs, KnownBits rhs, bool nuw = false, bool nsw = false, bool shAmtNonZero = false)
	{
		int bitWidth = lhs.BitWidth;
		KnownBits ShiftByConst(KnownBits lhs, int shiftAmt)
		{
			KnownBits known = .();
			bool shiftedOutZero = false;
			bool shiftedOutOne = false;
			known.mZero = lhs.mZero.UShlOv(shiftAmt, out shiftedOutZero);
			known.mZero.SetLowBits(shiftAmt);
			known.mOne = lhs.mOne.UShlOv(shiftAmt, out shiftedOutOne);

			// All cases returning poison have been handled by MaxShiftAmount already.
			if (nsw)
			{
				if (nuw && (shiftAmt != 0))
				{
					// NUW means we can assume anything shifted out was a zero.
					shiftedOutZero = true;
				}

				if (shiftedOutZero)
					known.MakeNonNegative();
				else if (shiftedOutOne)
					known.MakeNegative();
			}
			return known;
		}

		// Fast path for a common case when LHS is completely unknown.
		var known = KnownBits(bitWidth);
		int minShiftAmount = (int)rhs.MinValue.LimitedValue((uint64)bitWidth);
		if ((minShiftAmount == 0) && shAmtNonZero)
			minShiftAmount = 1;
		if (lhs.IsUnknown)
		{
			known.mZero.SetLowBits(minShiftAmount);
			if (nuw && nsw && (minShiftAmount != 0))
				known.MakeNonNegative();
			return known;
		}

		// Determine maximum shift amount, taking NUW/NSW flags into account.
		let maxValue = rhs.MaxValue;
		int maxShiftAmount = GetMaxShiftAmount(maxValue, bitWidth);
		if (nuw && nsw)
			maxShiftAmount = Math.Min(maxShiftAmount, lhs.CountMaxLeadingZeros - 1);
		if (nuw)
			maxShiftAmount = Math.Min(maxShiftAmount, lhs.CountMaxLeadingZeros);
		if (nsw)
			maxShiftAmount = Math.Min(maxShiftAmount, Math.Max(lhs.CountMaxLeadingZeros, lhs.CountMaxLeadingOnes) - 1);

		// Fast path for common case where the shift amount is unknown.
		if ((minShiftAmount == 0) && (maxShiftAmount == (bitWidth - 1)) && MathExtras.IsPowerOf2((uint64)bitWidth))
		{
			known.mZero.SetLowBits(lhs.CountMinTrailingZeros);
			if (lhs.IsAllOnes)
				known.mOne.SetSignBit();
			if (nsw)
			{
				if (lhs.IsNonNegative)
					known.MakeNonNegative();
				if (lhs.IsNegative)
					known.MakeNegative();
			}
			return known;
		}

		// Find the common bits from all possible shifts.
		int shiftAmtZeroMask = (int)rhs.mZero.ZExtOrTrunc(32).ZExtValue;
		int shiftAmtOneMask = (int)rhs.mOne.ZExtOrTrunc(32).ZExtValue;
		known.SetAllConflict();
		for (int shiftAmt = minShiftAmount; shiftAmt <= maxShiftAmount; shiftAmt++)
		{
			// Skip if the shift amount is impossible.
			if (((shiftAmtZeroMask & shiftAmt) != 0) || ((shiftAmtOneMask | shiftAmt) != shiftAmt))
				continue;
			known = known.IntersectWith(ShiftByConst(lhs, shiftAmt));
			if (known.IsUnknown)
				break;
		}

		// All shift amounts may result in poison.
		if (known.HasConflict)
			known.SetAllZero();
		return known;
	}

	/// Compute known bits for lshr(LHS, RHS).
	/// NOTE: RHS (shift amount) bitwidth doesn't need to be the same as LHS.
	public static KnownBits LShr(KnownBits lhs, KnownBits rhs, bool shAmtNonZero = false, bool exact = false)
	{
		int bitWidth = lhs.BitWidth;
		KnownBits ShiftByConst(KnownBits lhs, int shiftAmt)
		{
			var known = lhs;
			known >>= shiftAmt;
			// High bits are known zero.
			known.mZero.SetHighBits(shiftAmt);
			return known;
		}

		// Fast path for a common case when LHS is completely unknown.
		var known = KnownBits(bitWidth);
		int minShiftAmount = (int)rhs.MinValue.LimitedValue((uint64)bitWidth);
		if ((minShiftAmount == 0) && shAmtNonZero)
			minShiftAmount = 1;
		if (lhs.IsUnknown)
		{
			known.mZero.SetHighBits(minShiftAmount);
			return known;
		}

		// Find the common bits from all possible shifts.
		let maxValue = rhs.MaxValue;
		int maxShiftAmount = GetMaxShiftAmount(maxValue, bitWidth);

		// If exact, bound MaxShiftAmount to first known 1 in LHS.
		if (exact)
		{
			int firstOne = lhs.CountMaxTrailingZeros;
			if (firstOne < minShiftAmount)
			{
				// Always poison. Return zero because we don't like returning conflict.
				known.SetAllZero();
				return known;
			}
			maxShiftAmount = Math.Min(maxShiftAmount, firstOne);
		}

		int shiftAmtZeroMask = (int)rhs.mZero.ZExtOrTrunc(32).ZExtValue;
		int shiftAmtOneMask = (int)rhs.mOne.ZExtOrTrunc(32).ZExtValue;
		known.SetAllConflict();
		for (int shiftAmt = minShiftAmount; shiftAmt <= maxShiftAmount; shiftAmt++)
		{
			// Skip if the shift amount is impossible.
			if (((shiftAmtZeroMask & shiftAmt) != 0) || ((shiftAmtOneMask | shiftAmt) != shiftAmt))
				continue;
			known = known.IntersectWith(ShiftByConst(lhs, shiftAmt));
			if (known.IsUnknown)
				break;
		}

		// All shift amounts may result in poison.
		if (known.HasConflict)
			known.SetAllZero();
		return known;
	}

	/// Compute known bits for ashr(LHS, RHS).
	/// NOTE: RHS (shift amount) bitwidth doesn't need to be the same as LHS.
	public static KnownBits AShr(KnownBits lhs, KnownBits rhs, bool shAmtNonZero = false, bool exact = false)
	{
		int bitWidth = lhs.BitWidth;
		KnownBits ShiftByConst(KnownBits lhs, int shiftAmt)
		{
			var known = lhs;
			known.mZero.AshrInPlace(shiftAmt);
			known.mOne.AshrInPlace(shiftAmt);
			return known;
		}

		// Fast path for a common case when LHS is completely unknown.
		var known = KnownBits(bitWidth);
		int minShiftAmount = (int)rhs.MinValue.LimitedValue((uint64)bitWidth);
		if ((minShiftAmount == 0) && shAmtNonZero)
			minShiftAmount = 1;
		if (lhs.IsUnknown)
		{
			if (minShiftAmount == bitWidth)
			{
				// Always poison. Return zero because we don't like returning conflict.
				known.SetAllZero();
				return known;
			}
			return known;
		}

		// Find the common bits from all possible shifts.
		let maxValue = rhs.MaxValue;
		int maxShiftAmount = GetMaxShiftAmount(maxValue, bitWidth);

		// If exact, bound MaxShiftAmount to first known 1 in LHS.
		if (exact)
		{
			int firstOne = lhs.CountMaxTrailingZeros;
			if (firstOne < minShiftAmount)
			{
				// Always poison. Return zero because we don't like returning conflict.
				known.SetAllZero();
				return known;
			}
			maxShiftAmount = Math.Min(maxShiftAmount, firstOne);
		}

		int shiftAmtZeroMask = (int)rhs.mZero.ZExtOrTrunc(32).ZExtValue;
		int shiftAmtOneMask = (int)rhs.mOne.ZExtOrTrunc(32).ZExtValue;
		known.SetAllConflict();
		for (int shiftAmt = minShiftAmount; shiftAmt <= maxShiftAmount; shiftAmt++)
		{
			// Skip if the shift amount is impossible.
			if (((shiftAmtZeroMask & shiftAmt) != 0) || ((shiftAmtOneMask | shiftAmt) != shiftAmt))
				continue;
			known = known.IntersectWith(ShiftByConst(lhs, shiftAmt));
			if (known.IsUnknown)
				break;
		}

		// All shift amounts may result in poison.
		if (known.HasConflict)
			known.SetAllZero();
		return known;
	}

	/// Determine if these known bits always give the same ICMP_EQ result.
	public static bool? Eq(KnownBits lhs, KnownBits rhs)
	{
		if (lhs.IsConstant && rhs.IsConstant)
			return lhs.Constant == rhs.Constant;
		if (lhs.mOne.Intersects(rhs.mZero) || rhs.mOne.Intersects(lhs.mZero))
			return false;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_NE result.
	public static bool? Ne(KnownBits lhs, KnownBits rhs)
	{
		if (let knownEQ = KnownBits.Eq(lhs, rhs))
			return !knownEQ;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_UGT result.
	public static bool? Ugt(KnownBits lhs, KnownBits rhs)
	{
		// LHS >u RHS -> false if umax(LHS) <= umax(RHS)
		if (lhs.MaxValue.ULe(rhs.MinValue))
			return false;
		// LHS >u RHS -> true if umin(LHS) > umax(RHS)
		if (lhs.MinValue.UGt(rhs.MaxValue))
			return true;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_UGE result.
	public static bool? Uge(KnownBits lhs, KnownBits rhs)
	{
		if (let isUGT = KnownBits.Ugt(rhs, lhs))
			return !isUGT;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_ULT result.
	public static bool? Ult(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.Ugt(rhs, lhs);
	}

	/// Determine if these known bits always give the same ICMP_ULE result.
	public static bool? Ule(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.Uge(rhs, lhs);
	}

	/// Determine if these known bits always give the same ICMP_SGT result.
	public static bool? Sgt(KnownBits lhs, KnownBits rhs)
	{
		// LHS >s RHS -> false if smax(LHS) <= smax(RHS)
		if (lhs.SignedMaxValue.SLe(rhs.SignedMinValue))
			return false;
		// LHS >s RHS -> true if smin(LHS) > smax(RHS)
		if (lhs.SignedMinValue.SGt(rhs.SignedMaxValue))
			return true;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_SGE result.
	public static bool? Sge(KnownBits lhs, KnownBits rhs)
	{
		if (let knownSGT = KnownBits.Sgt(rhs, lhs))
			return !knownSGT;
		return null;
	}

	/// Determine if these known bits always give the same ICMP_SLT result.
	public static bool? Slt(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.Sgt(rhs, lhs);
	}

	/// Determine if these known bits always give the same ICMP_SLE result.
	public static bool? Sle(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.Sge(rhs, lhs);
	}

	/// Compute known bits for the absolute value.
	public KnownBits Abs(bool intMinIsPoison = false)
	{
		// If the source's MSB is zero then we know the rest of the bits already.
		if (IsNonNegative)
			return this;

		// Absolute value preserves trailing zero count.
		var knownAbs = KnownBits(BitWidth);

		// If the input is negative, then abs(x) == -x.
		if (IsNegative)
		{
			var tmp = this;
			// Special case for IntMinIsPoison. We know the sign bit is set and we know
			// all the rest of the bits except one to be zero. Since we have
			// IntMinIsPoison, that final bit MUST be a one, as otherwise the input is
			// INT_MIN.
			if (intMinIsPoison && ((mZero.PopCount() + 2) == BitWidth))
				tmp.mOne.SetBit(CountMinTrailingZeros);

			knownAbs = KnownBits.ComputeForAddSub(false, intMinIsPoison, false, KnownBits.MakeConstant(APInt(BitWidth, 0)), tmp);

			// One more special case for IntMinIsPoison. If we don't know any ones other
			// than the signbit, we know for certain that all the unknowns can't be
			// zero. So if we know high zero bits, but have unknown low bits, we know
			// for certain those high-zero bits will end up as one. This is because,
			// the low bits can't be all zeros, so the +1 in (~x + 1) cannot carry up
			// to the high bits. If we know a known INT_MIN input skip this. The result
			// is poison anyways.
			if (intMinIsPoison && (tmp.CountMinPopulation == 1) && (tmp.CountMaxPopulation != 1))
			{
				tmp.mOne.ClearSignBit();
				tmp.mZero.SetSignBit();
				knownAbs.mOne.SetBits(BitWidth - tmp.CountMinLeadingZeros, BitWidth - 1);
			}
		}
		else
		{
			int maxTZ = CountMaxTrailingZeros;
			int minTZ = CountMinTrailingZeros;

			knownAbs.mZero.SetLowBits(minTZ);
			// If we know the lowest set 1, then preserve it.
			if ((maxTZ == minTZ) && (maxTZ < BitWidth))
				knownAbs.mOne.SetBit(maxTZ);

			// We only know that the absolute values's MSB will be zero if INT_MIN is
			// poison, or there is a set bit that isn't the sign bit (otherwise it could
			// be INT_MIN).
			if (intMinIsPoison || ((!mOne.IsZero) && (!mOne.IsSignedMin)))
			{
				knownAbs.mOne.ClearSignBit();
				knownAbs.mZero.SetSignBit();
			}
		}

		return knownAbs;
	}

	/// Compute known bits for horizontal add for a vector with NumElts
	/// elements, where each element has the known bits represented by this
	/// object.
	public KnownBits ReduceAdd(int numElts)
	{
		if (numElts == 0)
			return KnownBits(BitWidth);

		int bitWidth = BitWidth;
		var result = KnownBits(bitWidth);

		if (IsConstant)
		{
			// If all elements are the same constant, we can simply compute it
			return KnownBits.MakeConstant(APInt(bitWidth, (uint64)numElts) * Constant);
		}

		// The main idea is as follows.
		//
		// If KnownBits for each element has L leading zeros then
		// X_i < 2^(W - L) for every i from [1, N].
		//
		//   ADD X_i <= ADD max(X_i) = N * max(X_i)
		//           <  N * 2^(W - L)
		//           <  2^(W - L + ceil(log2(N)))
		//
		// As the result, we can conclude that
		//
		//   L' = L - ceil(log2(N))
		//
		// Similar logic can be applied to leading ones.
		int lostBits = MathExtras.Log2Ceil((uint64)(numElts));

		if (IsNonNegative)
		{
			int leadingZeros = CountMinLeadingZeros;
			leadingZeros = (leadingZeros > lostBits) ? leadingZeros - lostBits : 0;
			result.mZero.SetHighBits(leadingZeros);
		}
		else if (IsNegative)
		{
			int leadingOnes = CountMinLeadingOnes;
			leadingOnes = (leadingOnes > lostBits) ? leadingOnes - lostBits : 0;
			result.mOne.SetHighBits(leadingOnes);
		}

		return result;
	}

	/// Compute knownbits resulting from llvm.sadd.sat(LHS, RHS)
	public static KnownBits SaddSat(KnownBits lhs, KnownBits rhs)
	{
		return ComputeForSatAddSub(true, true, lhs, rhs);
	}

	/// Compute knownbits resulting from llvm.ssub.sat(LHS, RHS)
	public static KnownBits SsubSat(KnownBits lhs, KnownBits rhs)
	{
		return ComputeForSatAddSub(false, true, lhs, rhs);
	}

	/// Compute knownbits resulting from llvm.uadd.sat(LHS, RHS)
	public static KnownBits UaddSat(KnownBits lhs, KnownBits rhs)
	{
		return ComputeForSatAddSub(true, false, lhs, rhs);
	}

	/// Compute knownbits resulting from llvm.usub.sat(LHS, RHS)
	public static KnownBits UsubSat(KnownBits lhs, KnownBits rhs)
	{
		return ComputeForSatAddSub(false, false, lhs, rhs);
	}

	/// Compute knownbits resulting from APIntOps::avgFloorS
	public static KnownBits AvgFloorS(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.FlipSignBit(KnownBits.AvgFloorU(KnownBits.FlipSignBit(lhs), KnownBits.FlipSignBit(rhs)));
	}

	/// Compute knownbits resulting from APIntOps::avgFloorU
	public static KnownBits AvgFloorU(KnownBits lhs, KnownBits rhs)
	{
		return AvgComputeU(lhs, rhs, false);
	}

	/// Compute knownbits resulting from APIntOps::avgCeilS
	public static KnownBits AvgCeilS(KnownBits lhs, KnownBits rhs)
	{
		return KnownBits.FlipSignBit(KnownBits.AvgCeilU(KnownBits.FlipSignBit(lhs), KnownBits.FlipSignBit(rhs)));
	}

	/// Compute knownbits resulting from APIntOps::avgCeilU
	public static KnownBits AvgCeilU(KnownBits lhs, KnownBits rhs)
	{
		return AvgComputeU(lhs, rhs, true);
	}

	/// Compute known bits resulting from multiplying LHS and RHS.
	public static KnownBits Mul(KnownBits lhs, KnownBits rhs, bool noUndefSelfMultiply = false)
	{
		int bitWidth = lhs.BitWidth;

		// Compute the high known-0 bits by multiplying the unsigned max of each side.
		// Conservatively, M active bits * N active bits results in M + N bits in the
		// result. But if we know a value is a power-of-2 for example, then this
		// computes one more leading zero.
		// TODO: This could be generalized to number of sign bits (negative numbers).
		let uMaxLHS = lhs.MaxValue;
		let uMaxRHS = rhs.MaxValue;

		// For leading zeros in the result to be valid, the unsigned max product must
		// fit in the bitwidth (it must not overflow).
		bool hasOverflow = false;
		let uMaxResult = uMaxLHS.UMulOv(uMaxRHS, out hasOverflow);
		int leadZ = hasOverflow ? 0 : uMaxResult.CountLeadingZeros();

		// The result of the bottom bits of an integer multiply can be
		// inferred by looking at the bottom bits of both operands and
		// multiplying them together.
		// We can infer at least the minimum number of known trailing bits
		// of both operands. Depending on number of trailing zeros, we can
		// infer more bits, because (a*b) <=> ((a/m) * (b/n)) * (m*n) assuming
		// a and b are divisible by m and n respectively.
		// We then calculate how many of those bits are inferrable and set
		// the output. For example, the i8 mul:
		//  a = XXXX1100 (12)
		//  b = XXXX1110 (14)
		// We know the bottom 3 bits are zero since the first can be divided by
		// 4 and the second by 2, thus having ((12/4) * (14/2)) * (2*4).
		// Applying the multiplication to the trimmed arguments gets:
		//    XX11 (3)
		//    X111 (7)
		// -------
		//    XX11
		//   XX11
		//  XX11
		// XX11
		// -------
		// XXXXX01
		// Which allows us to infer the 2 LSBs. Since we're multiplying the result
		// by 8, the bottom 3 bits will be 0, so we can infer a total of 5 bits.
		// The proof for this can be described as:
		// Pre: (C1 >= 0) && (C1 < (1 << C5)) && (C2 >= 0) && (C2 < (1 << C6)) &&
		//      (C7 == (1 << (umin(countTrailingZeros(C1), C5) +
		//                    umin(countTrailingZeros(C2), C6) +
		//                    umin(C5 - umin(countTrailingZeros(C1), C5),
		//                         C6 - umin(countTrailingZeros(C2), C6)))) - 1)
		// %aa = shl i8 %a, C5
		// %bb = shl i8 %b, C6
		// %aaa = or i8 %aa, C1
		// %bbb = or i8 %bb, C2
		// %mul = mul i8 %aaa, %bbb
		// %mask = and i8 %mul, C7
		//   =>
		// %mask = i8 ((C1*C2)&C7)
		// Where C5, C6 describe the known bits of %a, %b
		// C1, C2 describe the known bottom bits of %a, %b.
		// C7 describes the mask of the known bits of the result.
		let bottom0 = lhs.mOne;
		let bottom1 = rhs.mOne;

		// How many times we'd be able to divide each argument by 2 (shr by 1).
		// This gives us the number of trailing zeros on the multiplication result.
		int trailBitsKnown0 = (lhs.mZero | lhs.mOne).CountTrailingOnes();
		int trailBitsKnown1 = (rhs.mZero | rhs.mOne).CountTrailingOnes();
		int trailZero0 = lhs.CountMinTrailingZeros;
		int trailZero1 = rhs.CountMinTrailingZeros;
		int trailZ = trailZero0 + trailZero1;

		// Figure out the fewest known-bits operand.
		int smallestOperand = Math.Min(trailBitsKnown0 - trailZero0, trailBitsKnown1 - trailZero1);
		int resultBitsKnown = Math.Min(smallestOperand + trailZ, bitWidth);

		let bottomKnown = bottom0.GetLoBits(trailBitsKnown0) * bottom1.GetLoBits(trailBitsKnown1);

		var res = KnownBits(bitWidth);
		res.mZero.SetHighBits(leadZ);
		res.mZero |= (~bottomKnown).GetLoBits(resultBitsKnown);
		res.mOne = bottomKnown.GetLoBits(resultBitsKnown);

		if (noUndefSelfMultiply)
		{
			// If X has at least TZ trailing zeroes, then bit (2 * TZ + 1) must be zero.
			int twoTZP1 = (2 * trailZero0) + 1;
			if (twoTZP1 < bitWidth)
				res.mZero.SetBit(twoTZP1);

			// If X has exactly TZ trailing zeros, then bit (2 * TZ + 2) must also be
			// zero.
			if ((trailZero0 < bitWidth) && lhs.mOne[trailZero0])
			{
				int twoTZP2 = twoTZP1 + 1;
				if (twoTZP2 < bitWidth)
					res.mZero.SetBit(twoTZP2);
			}
		}

		return res;
	}

	/// Compute known bits from sign-extended multiply-hi.
	public static KnownBits Mulhs(KnownBits lhs, KnownBits rhs)
	{
		int bitWidth = lhs.BitWidth;
		let wideLHS = lhs.SExt(2 * bitWidth);
		let wideRHS = rhs.SExt(2 * bitWidth);
		return KnownBits.Mul(wideLHS, wideRHS).ExtractBits(bitWidth, bitWidth);
	}

	/// Compute known bits from zero-extended multiply-hi.
	public static KnownBits Mulhu(KnownBits lhs, KnownBits rhs)
	{
		int bitWidth = lhs.BitWidth;
		let wideLHS = lhs.ZExt(2 * bitWidth);
		let wideRHS = rhs.ZExt(2 * bitWidth);
		return KnownBits.Mul(wideLHS, wideRHS).ExtractBits(bitWidth, bitWidth);
	}

	/// Compute known bits for sdiv(LHS, RHS).
	public static KnownBits SDiv(KnownBits lhs, KnownBits rhs, bool exact = false)
	{
		// Equivalent of `udiv`. We must have caught this before it was folded.
		if (lhs.IsNonNegative && rhs.IsNonNegative)
			return KnownBits.UDiv(lhs, rhs, exact);

		int bitWidth = lhs.BitWidth;
		var known = KnownBits(bitWidth);

		if (lhs.IsZero || rhs.IsZero)
		{
			// Result is either known Zero or UB. Return Zero either way.
			// Checking this earlier saves us a lot of special cases later on.
			known.SetAllZero();
			return known;
		}

		APInt? res = null;
		if (lhs.IsNegative && rhs.IsNegative)
		{
			// Result non-negative.
			let denom = rhs.SignedMaxValue;
			let num = lhs.SignedMinValue;
			// INT_MIN/-1 would be a poison result (impossible). Estimate the division
			// as signed max (we will only set sign bit in the result).
			res = (num.IsSignedMin && denom.IsAllOnes) ? APInt.SignedMax(bitWidth) : num.SDiv(denom);
		}
		else if (lhs.IsNegative && rhs.IsNonNegative)
		{
			// Result is negative if Exact OR -LHS u>= RHS.
			if (exact || (-lhs.SignedMaxValue).UGe(rhs.SignedMaxValue))
			{
				let denom = rhs.SignedMinValue;
				let num = lhs.SignedMinValue;
				res = denom.IsZero ? num : num.SDiv(denom);
			}
		}
		else if (lhs.IsStrictlyPositive && rhs.IsNegative)
		{
			// Result is negative if Exact OR LHS u>= -RHS.
			if (exact || lhs.SignedMinValue.UGe(-rhs.SignedMinValue))
			{
				let denom = rhs.SignedMaxValue;
				let num = lhs.SignedMaxValue;
				res = num.SDiv(denom);
			}
		}

		if (res.HasValue)
		{
			if (!res.Value.IsNegative)
			{
				int leadZ = res.Value.CountLeadingZeros();
				known.mZero.SetHighBits(leadZ);
			}
			else
			{
				int leadO = res.Value.CountLeadingOnes();
				known.mOne.SetHighBits(leadO);
			}
		}

		known = DivComputeLowBit(known, lhs, rhs, exact);
		return known;
	}

	/// Compute known bits for udiv(LHS, RHS).
	public static KnownBits UDiv(KnownBits lhs, KnownBits rhs, bool exact = false)
	{
		int bitWidth = lhs.BitWidth;
		var known = KnownBits(bitWidth);

		if (lhs.IsZero || rhs.IsZero)
		{
			// Result is either known Zero or UB. Return Zero either way.
			// Checking this earlier saves us a lot of special cases later on.
			known.SetAllZero();
			return known;
		}

		// We can figure out the minimum number of upper zero bits by doing
		// MaxNumerator / MinDenominator. If the Numerator gets smaller or Denominator
		// gets larger, the number of upper zero bits increases.
		let minDenom = rhs.MinValue;
		let maxNum = lhs.MaxValue;
		let maxRes = minDenom.IsZero ? maxNum : maxNum.UDiv(minDenom);

		int leadZ = maxRes.CountLeadingZeros();

		known.mZero.SetHighBits(leadZ);
		known = DivComputeLowBit(known, lhs, rhs, exact);

		return known;
	}

	public static KnownBits RemGetLowBits(KnownBits lhs, KnownBits rhs)
	{
		int bitWidth = lhs.BitWidth;
		if ((!rhs.IsZero) && rhs.mZero[0])
		{
			// rem X, Y where Y[0:N] is zero will preserve X[0:N] in the result.
			int rhsZeros = rhs.CountMinTrailingZeros;
			let mask = APInt.LowBitsSet(bitWidth, rhsZeros);
			let onesMask = lhs.mOne & mask;
			let zerosMask = lhs.mZero & mask;
			return KnownBits(zerosMask, onesMask);
		}
		return KnownBits(bitWidth);
	}

	/// Compute known bits for urem(LHS, RHS).
	public static KnownBits URem(KnownBits lhs, KnownBits rhs)
	{
		var known = KnownBits.RemGetLowBits(lhs, rhs);
		if (rhs.IsConstant && rhs.Constant.IsPowerOf2)
		{
			// NB: Low bits set in `remGetLowBits`.
			let highBits = ~(rhs.Constant - APInt(rhs.Constant.Width, 1));
			known.mZero |= highBits;
			return known;
		}

		// Since the result is less than or equal to either operand, any leading
		// zero bits in either operand must also exist in the result.
		int leaders = Math.Max(lhs.CountMinLeadingZeros, rhs.CountMinLeadingZeros);
		known.mZero.SetHighBits(leaders);
		return known;
	}

	/// Compute known bits for srem(LHS, RHS).
	public static KnownBits SRem(KnownBits lhs, KnownBits rhs)
	{
		var known = KnownBits.RemGetLowBits(lhs, rhs);
		if (rhs.IsConstant && rhs.Constant.IsPowerOf2)
		{
			// NB: Low bits are set in `remGetLowBits`.
			let lowBits = rhs.Constant - APInt(rhs.Constant.Width, 1);
			// If the first operand is non-negative or has all low bits zero, then
			// the upper bits are all zero.
			if (lhs.IsNonNegative || lowBits.IsSubsetOf(lhs.mZero))
				known.mZero |= ~lowBits;

			// If the first operand is negative and not all low bits are zero, then
			// the upper bits are all one.
			if (lhs.IsNegative && lowBits.Intersects(lhs.mOne))
				known.mOne |= ~lowBits;
			return known;
		}

		// The sign bit is the LHS's sign bit, except when the result of the
		// remainder is zero. The magnitude of the result should be less than or
		// equal to the magnitude of either operand.
		if (lhs.IsNegative && known.IsNonZero)
			known.mOne.SetHighBits(Math.Max(lhs.CountMinLeadingOnes, rhs.CountMinSignBits));
		else if (lhs.IsNonNegative)
			known.mZero.SetHighBits(Math.Max(lhs.CountMinLeadingZeros, rhs.CountMinSignBits));
		return known;
	}

	/// Update known bits based on ANDing with RHS.
	public void operator&=(KnownBits rhs) mut
	{
		// Result bit is 0 if either operand bit is 0.
		mZero |= rhs.mZero;
		// Result bit is 1 if both operand bits are 1.
		mOne &= rhs.mOne;
	}

	/// Update known bits based on ORing with RHS.
	public void operator|=(KnownBits rhs) mut
	{
		// Result bit is 0 if both operand bits are 0.
		mZero &= rhs.mZero;
		// Result bit is 1 if either operand bit is 1.
		mOne |= rhs.mOne;
	}

	/// Update known bits based on XORing with RHS.
	public void operator^=(KnownBits rhs) mut
	{
		// Result bit is 0 if both operand bits are 0 or both are 1.
		var z = (mZero & rhs.mZero) | (mOne & rhs.mOne);
		// Result bit is 1 if one operand bit is 0 and the other is 1.
		mOne = (mZero & rhs.mOne) | (mOne & rhs.mZero);
		mZero = z;
	}

	/// Compute known bits for X & -X, which has only the lowest bit set of X set.
	/// The name comes from the X86 BMI instruction
	public KnownBits Blsi()
	{
		int bitWidth = BitWidth;
		var known = KnownBits(mZero, APInt(bitWidth, 0));
		int max = CountMaxTrailingZeros;
		known.mZero.SetBitsFrom(Math.Min(max + 1, bitWidth));
		int min = CountMinTrailingZeros;
		if ((max == min) && (max < bitWidth))
			known.mOne.SetBit(max);
		return known;
	}

	/// Compute known bits for X ^ (X - 1), which has all bits up to and including
	/// the lowest set bit of X set. The name comes from the X86 BMI instruction.
	public KnownBits Blsmsk()
	{
		int bitWidth = BitWidth;
		var known = KnownBits(bitWidth);
		int max = CountMaxTrailingZeros;
		known.mZero.SetBitsFrom(Math.Min(max + 1, bitWidth));
		int min = CountMinTrailingZeros;
		known.mOne.SetLowBits(Math.Min(min + 1, bitWidth));
		return known;
	}

	static KnownBits ComputeForAddCarry(KnownBits lhs, KnownBits rhs, bool carryZero, bool carryOne)
	{
		var possibleSumZero = (lhs.MaxValue + rhs.MaxValue) + APInt((lhs.MaxValue + rhs.MaxValue).Width, (!carryZero) ? 1 : 0);
		var possibleSumOne = (lhs.MinValue + rhs.MinValue) + APInt((lhs.MinValue + rhs.MinValue).Width, carryOne ? 1 : 0);

		// Compute known bits of the carry.
		var carryKnownZero = ~((possibleSumZero ^ lhs.mZero) ^ rhs.mZero);
		let carryKnownOne = (possibleSumOne ^ lhs.mOne) ^ rhs.mOne;

		// Compute set of known bits (where all three relevant bits are known).
		var lhsKnownUnion = lhs.mZero | lhs.mOne;
		let rhsKnownUnion = rhs.mZero | rhs.mOne;
		let carryKnownUnion = carryKnownZero | carryKnownOne;
		let known = (lhsKnownUnion & rhsKnownUnion) & carryKnownUnion;

		// Compute known bits of the result.
		KnownBits knownOut = .();
		knownOut.mZero = (~possibleSumZero) & known;
		knownOut.mOne = possibleSumOne & known;
		return knownOut;
	}

	static int GetMaxShiftAmount(APInt maxValue, int bitWidth)
	{
		if (MathExtras.IsPowerOf2((uint64)bitWidth))
			return (int)maxValue.Extract(MathExtras.Log2((uint64)(bitWidth)), 0).ZExtValue;
		// This is only an approximate upper bound.
		return (int)maxValue.LimitedValue((uint64)(bitWidth - 1));
	}

	static KnownBits ComputeForSatAddSub(bool add, bool signed, KnownBits lhs, KnownBits rhs)
	{
		// We don't see NSW even for sadd/ssub as we want to check if the result has
		// signed overflow.
		int bitWidth = lhs.BitWidth;

		bool? overflow = null;
		// Even if we can't entirely rule out overflow, we may be able to rule out
		// overflow in one direction. This allows us to potentially keep some of the
		// add/sub bits. I.e if we can't overflow in the positive direction we won't
		// clamp to INT_MAX so we can keep low 0s from the add/sub result.
		bool mayNegClamp = true;
		bool mayPosClamp = true;
		if (signed)
		{
			// Easy cases we can rule out any overflow.
			if (add && ((lhs.IsNegative && rhs.IsNonNegative) || (lhs.IsNonNegative && rhs.IsNegative)))
				overflow = false;
			else if ((!add) && ((lhs.IsNegative && rhs.IsNegative) || (lhs.IsNonNegative && rhs.IsNonNegative)))
				overflow = false;
			else
			{
				// Check if we may overflow. If we can't rule out overflow then check if
				// we can rule out a direction at least.
				var unsignedLHS = lhs;
				var unsignedRHS = rhs;
				// Get version of LHS/RHS with clearer signbit. This allows us to detect
				// how the addition/subtraction might overflow into the signbit. Then
				// using the actual known signbits of LHS/RHS, we can figure out which
				// overflows are/aren't possible.
				unsignedLHS.mOne.ClearSignBit();
				unsignedLHS.mZero.SetSignBit();
				unsignedRHS.mOne.ClearSignBit();
				unsignedRHS.mZero.SetSignBit();
				let res = KnownBits.ComputeForAddSub(add, false, false, unsignedLHS, unsignedRHS);
				if (add)
				{
					if (res.IsNegative)
					{
						// Only overflow scenario is Pos + Pos.
						mayNegClamp = false;
						// Pos + Pos will overflow with extra signbit.
						if (lhs.IsNonNegative && rhs.IsNonNegative)
							overflow = true;
					}
					else if (res.IsNonNegative)
					{
						// Only overflow scenario is Neg + Neg
						mayPosClamp = false;
						// Neg + Neg will overflow without extra signbit.
						if (lhs.IsNegative && rhs.IsNegative)
							overflow = true;
					}
					// We will never clamp to the opposite sign of N-bit result.
					if (lhs.IsNegative || rhs.IsNegative)
						mayPosClamp = false;
					if (lhs.IsNonNegative || rhs.IsNonNegative)
						mayNegClamp = false;
				}
				else
				{
					if (res.IsNegative)
					{
						// Only overflow scenario is Neg - Pos.
						mayPosClamp = false;
						// Neg - Pos will overflow with extra signbit.
						if (lhs.IsNegative && rhs.IsNonNegative)
							overflow = true;
					}
					else if (res.IsNonNegative)
					{
						// Only overflow scenario is Pos - Neg.
						mayNegClamp = false;
						// Pos - Neg will overflow without extra signbit.
						if (lhs.IsNonNegative && rhs.IsNegative)
							overflow = true;
					}
					// We will never clamp to the opposite sign of N-bit result.
					if (lhs.IsNegative || rhs.IsNonNegative)
						mayPosClamp = false;
					if (lhs.IsNonNegative || rhs.IsNegative)
						mayNegClamp = false;
				}
			}
			// If we have ruled out all clamping, we will never overflow.
			if ((!mayNegClamp) && (!mayPosClamp))
				overflow = false;
		}
		else if (add)
		{
			// uadd.sat
			bool of = false;
			lhs.MaxValue.UAddOv(rhs.MaxValue, out of);
			if (!of)
				overflow = false;
			else
			{
				lhs.MinValue.UAddOv(rhs.MinValue, out of);
				if (of)
					overflow = true;
			}
		}
		else
		{
			// usub.sat
			bool of = false;
			lhs.MinValue.USubOv(rhs.MaxValue, out of);
			if (!of)
				overflow = false;
			else
			{
				lhs.MaxValue.USubOv(rhs.MinValue, out of);
				if (of)
					overflow = true;
			}
		}

		var res = KnownBits.ComputeForAddSub(add, signed, !signed, lhs, rhs);

		if (overflow.HasValue)
		{
			// We know whether or not we overflowed.
			if (!overflow.Value)
			{
				// No overflow.
				return res;
			}

			// We overflowed
			APInt c = default;
			if (signed)
			{
				// sadd.sat / ssub.sat
				c = lhs.IsNegative ? APInt.SignedMin(bitWidth) : APInt.SignedMax(bitWidth);
			}
			else if (add)
			{
				// uadd.sat
				c = APInt.AllOnes(bitWidth);
			}
			else
			{
				// uadd.sat
				c = APInt.Zero(bitWidth);
			}

			res.mOne = c;
			res.mZero = ~c;
			return res;
		}

		// We don't know if we overflowed.
		if (signed)
		{
			// sadd.sat/ssub.sat
			// We can keep our information about the sign bits.
			if (mayPosClamp)
				res.mZero.ClearLowBits(bitWidth - 1);
			if (mayNegClamp)
				res.mOne.ClearLowBits(bitWidth - 1);
		}
		else if (add)
		{
			// uadd.sat
			// We need to clear all the known zeros as we can only use the leading ones.
			res.mZero.ClearAllBits();
		}
		else
		{
			// usub.sat
			// We need to clear all the known ones as we can only use the leading zero.
			res.mOne.ClearAllBits();
		}

		return res;
	}

	static KnownBits AvgComputeU(KnownBits lhs, KnownBits rhs, bool isCeil)
	{
		var lhs;
		var rhs;
		int bitWidth = lhs.BitWidth;
		lhs = lhs.ZExt(bitWidth + 1);
		rhs = rhs.ZExt(bitWidth + 1);
		lhs = ComputeForAddCarry(lhs, rhs, !isCeil, isCeil);
		lhs = lhs.ExtractBits(bitWidth, 1);
		return lhs;
	}

	static KnownBits DivComputeLowBit(KnownBits known, KnownBits lhs, KnownBits rhs, bool exact)
	{
		var known;

		if (!exact)
			return known;

		// If LHS is Odd, the result is Odd no matter what.
		// Odd / Odd -> Odd
		// Odd / Even -> Impossible (because its exact division)
		if (lhs.mOne[0])
			known.mOne.SetBit(0);

		int minTZ = ((int)lhs.CountMinTrailingZeros) - ((int)rhs.CountMaxTrailingZeros);
		int maxTZ = ((int)lhs.CountMaxTrailingZeros) - ((int)rhs.CountMinTrailingZeros);
		if (minTZ >= 0)
		{
			// Result has at least MinTZ trailing zeros.
			known.mZero.SetLowBits(minTZ);
			if (minTZ == maxTZ)
			{
				// Result has exactly MinTZ trailing zeros.
				known.mOne.SetBit(minTZ);
			}
		}
		else if (maxTZ < 0)
		{
			// Poison Result
			known.SetAllZero();
		}

		// In the KnownBits exhaustive tests, we have poison inputs for exact values
		// a LOT. If we have a conflict, just return all zeros.
		if (known.HasConflict)
			known.SetAllZero();

		return known;
	}
}

