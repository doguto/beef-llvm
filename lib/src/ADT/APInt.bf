// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ADT/APInt.h and llvm/lib/Support/APInt.cpp
using System;
using System.Diagnostics;
using BeefLLVM.Support;

namespace BeefLLVM.ADT;

/// Arbitrary-width integer with two's complement semantics.
///
/// Unlike upstream this is an immutable value: Beef structs have no copy constructor or destructor, so
/// values wider than 64 bits share their words, which live in a per-thread arena until ReleaseArena().
struct APInt : IHashable
{
	const int cWordBits = 64;

	uint32 mWidth;
	/// The value itself when the width is at most 64, otherwise a uint64* to WordCount little-endian words.
	uint64 mData;

	[ThreadStatic]
	static BumpAllocator sArena;

	static uint64* AllocWords(int count)
	{
		if (sArena == null)
			sArena = new BumpAllocator();
		let words = (uint64*)sArena.Alloc(count * 8, 8);
		Internal.MemSet(words, 0, count * 8);
		return words;
	}

	/// Frees every wide value made on this thread. No APInt wider than 64 bits may be used afterwards.
	public static void ReleaseArena()
	{
		DeleteAndNullify!(sArena);
	}

	// ---- Construction ----

	public this()
	{
		mWidth = 0;
		mData = 0;
	}

	/// Truncates val to the width; when isSigned, sign-extends it into wider widths.
	public this(int width, uint64 val, bool isSigned = false)
	{
		Debug.Assert(width >= 0);
		mWidth = (uint32)width;
		if (width <= cWordBits)
		{
			mData = val & LowMask(width);
			return;
		}
		int count = WordsFor(width);
		let words = AllocWords(count);
		words[0] = val;
		if (isSigned && ((int64)val < 0))
		{
			for (int i = 1; i < count; i++)
				words[i] = uint64.MaxValue;
			words[count - 1] &= TopMask(width);
		}
		mData = (uint64)(int)(void*)words;
	}

	/// Missing high words are zero; excess words and bits are dropped.
	public this(int width, Span<uint64> src)
	{
		mWidth = (uint32)width;
		if (width <= cWordBits)
		{
			mData = (src.Length > 0) ? (src[0] & LowMask(width)) : 0;
			return;
		}
		int count = WordsFor(width);
		let words = AllocWords(count);
		for (int i = 0; i < Math.Min(count, src.Length); i++)
			words[i] = src[i];
		words[count - 1] &= TopMask(width);
		mData = (uint64)(int)(void*)words;
	}

	static int WordsFor(int width) => (width + cWordBits - 1) / cWordBits;
	static uint64 LowMask(int bits) => (bits >= 64) ? uint64.MaxValue : (((uint64)1 << bits) - 1);
	static uint64 TopMask(int width) => LowMask(((width - 1) % cWordBits) + 1);

	/// Wraps freshly allocated words, clearing the unused top bits.
	static APInt Adopt(int width, uint64* words)
	{
		APInt result = .();
		result.mWidth = (uint32)width;
		words[WordsFor(width) - 1] &= TopMask(width);
		result.mData = (uint64)(int)(void*)words;
		return result;
	}

	public static APInt Zero(int width) => .(width, 0);
	public static APInt One(int width) => .(width, 1);
	public static APInt AllOnes(int width) => .(width, uint64.MaxValue, true);
	public static APInt SignedMin(int width) => OneBit(width, width - 1);
	public static APInt SignedMax(int width) => ~SignedMin(width);

	public static APInt OneBit(int width, int bit)
	{
		Debug.Assert((bit >= 0) && (bit < width));
		if (width <= cWordBits)
			return .(width, (uint64)1 << bit);
		let words = AllocWords(WordsFor(width));
		words[bit / 64] = (uint64)1 << (bit % 64);
		return Adopt(width, words);
	}

	/// Bits [lo, hi) set.
	public static APInt BitsSet(int width, int lo, int hi)
	{
		Debug.Assert((lo >= 0) && (lo <= hi) && (hi <= width));
		if (lo == hi)
			return Zero(width);
		return AllOnes(width).LShr(width - (hi - lo)).Shl(lo);
	}

	public static APInt LowBitsSet(int width, int count) => BitsSet(width, 0, count);
	public static APInt BitsSetFrom(int width, int lo) => BitsSet(width, lo, width);
	public static APInt HighBitsSet(int width, int count) => BitsSet(width, width - count, width);

	/// Repeats val across the width, which must be a multiple of val's width.
	public static APInt Splat(int width, APInt val)
	{
		APInt result = val.ZExt(width);
		for (int have = val.Width; have < width; have *= 2)
			result |= result.Shl(have);
		return result;
	}

	/// Parses digits with an optional sign. Fails on bad digits, or if the magnitude needs more than width bits.
	public static Result<APInt> Parse(int width, StringView str, int radix = 10)
	{
		StringView digits = str;
		bool negative = false;
		if (digits.StartsWith('-') || digits.StartsWith('+'))
		{
			negative = digits[0] == '-';
			digits.RemoveFromStart(1);
		}
		if (digits.IsEmpty)
			return .Err;
		// One spare word keeps the overflow check exact.
		let count = WordsFor(width) + 1;
		uint64* words = scope uint64[count]*;
		Internal.MemSet(words, 0, count * 8);
		for (let c in digits.RawChars)
		{
			let digit = StringExtras.DigitValue(c);
			if ((digit < 0) || (digit >= radix))
				return .Err;
			uint64 carry = (uint64)digit;
			for (int i = 0; i < count; i++)
				words[i] = MulAdd(words[i], (uint64)radix, carry, out carry);
			for (int bit = width; bit < count * 64; bit = (bit / 64 + 1) * 64)
			{
				if ((words[bit / 64] >> (bit % 64)) != 0)
					return .Err;
			}
		}
		APInt result = .(width, Span<uint64>(words, count));
		return negative ? -result : result;
	}

	// ---- Inspection ----

	public int Width => mWidth;
	public int WordCount => WordsFor(mWidth);
	bool IsSmall => mWidth <= cWordBits;

	[Inline]
	public uint64 GetWord(int index)
	{
		if (IsSmall)
			return (index == 0) ? mData : 0;
		return (index < WordCount) ? ((uint64*)(void*)(int)mData)[index] : 0;
	}

	public bool this[int bit]
	{
		get
		{
			Debug.Assert((bit >= 0) && (bit < Width));
			return ((GetWord(bit / 64) >> (bit % 64)) & 1) != 0;
		}
	}

	public bool IsNegative => (mWidth > 0) && this[Width - 1];
	public bool IsZero => ActiveBits == 0;
	public bool IsOne => (GetWord(0) == 1) && (ActiveBits == 1);
	public bool IsAllOnes => CountTrailingOnes() == Width;
	public bool IsSignedMin => IsNegative && (CountTrailingZeros() == Width - 1);
	public bool IsSignedMax => (mWidth > 0) && !IsNegative && (CountTrailingOnes() == Width - 1);
	public bool IsPowerOf2 => PopCount() == 1;
	public bool IsStrictlyPositive => !IsNegative && !IsZero;
	/// A non-empty run of ones starting at bit 0.
	public bool IsMask => !IsZero && (CountTrailingOnes() == ActiveBits);
	public bool IsShiftedMask => !IsZero && (PopCount() + CountTrailingZeros() == ActiveBits);

	/// Bits needed to hold the unsigned value.
	public int ActiveBits => Width - CountLeadingZeros();
	/// Bits needed to hold the signed value.
	public int SignificantBits => Width - NumSignBits + 1;
	public int NumSignBits => IsNegative ? CountLeadingOnes() : CountLeadingZeros();
	/// Floor of log2, or -1 for zero.
	public int LogBase2 => ActiveBits - 1;
	/// -1 if this is no power of two.
	public int ExactLogBase2 => IsPowerOf2 ? LogBase2 : -1;

	public bool IsIntN(int bits) => ActiveBits <= bits;
	public bool IsSignedIntN(int bits) => SignificantBits <= bits;

	public uint64 ZExtValue
	{
		get
		{
			Runtime.Assert(ActiveBits <= 64, "APInt does not fit in uint64");
			return GetWord(0);
		}
	}

	public int64 SExtValue
	{
		get
		{
			if (mWidth == 0)
				return 0;
			if (IsSmall)
				return (int64)(mData << (64 - Width)) >> (64 - Width);
			Runtime.Assert(SignificantBits <= 64, "APInt does not fit in int64");
			return (int64)GetWord(0);
		}
	}

	public uint64 LimitedValue(uint64 limit = uint64.MaxValue)
	{
		if (ActiveBits > 64)
			return limit;
		return Math.Min(GetWord(0), limit);
	}

	public int CountLeadingZeros()
	{
		for (int i = WordCount - 1; i >= 0; i--)
		{
			let word = GetWord(i);
			if (word != 0)
				return Width - (i * 64 + 64 - Clz(word));
		}
		return Width;
	}

	public int CountLeadingOnes() => (~this).CountLeadingZeros();

	public int CountTrailingZeros()
	{
		for (int i = 0; i < WordCount; i++)
		{
			let word = GetWord(i);
			if (word != 0)
				return i * 64 + Ctz(word);
		}
		return Width;
	}

	public int CountTrailingOnes()
	{
		for (int i = 0; i < WordCount; i++)
		{
			let word = ~GetWord(i);
			if (word != 0)
				return Math.Min(i * 64 + Ctz(word), Width);
		}
		return Width;
	}

	public int PopCount()
	{
		int total = 0;
		for (int i = 0; i < WordCount; i++)
			total += PopCount64(GetWord(i));
		return total;
	}

	static int Clz(uint64 value)
	{
		uint64 v = value;
		int n = 0;
		for (int shift = 32; shift > 0; shift /= 2)
		{
			if ((v >> (64 - shift)) == 0)
			{
				n += shift;
				v <<= shift;
			}
		}
		return (v == 0) ? 64 : n;
	}

	static int Ctz(uint64 value) => (value == 0) ? 64 : 63 - Clz(value & (~value &+ 1));

	static int PopCount64(uint64 value)
	{
		uint64 v = value - ((value >> 1) & 0x5555555555555555UL);
		v = (v & 0x3333333333333333UL) + ((v >> 2) & 0x3333333333333333UL);
		v = (v + (v >> 4)) & 0x0F0F0F0F0F0F0F0FUL;
		return (int)((v &* 0x0101010101010101UL) >> 56);
	}

	// ---- Comparison ----

	/// Unsigned three-way comparison of equal-width values.
	public int UCompare(APInt rhs)
	{
		Debug.Assert(mWidth == rhs.mWidth);
		for (int i = WordCount - 1; i >= 0; i--)
		{
			let a = GetWord(i);
			let b = rhs.GetWord(i);
			if (a != b)
				return (a < b) ? -1 : 1;
		}
		return 0;
	}

	public int SCompare(APInt rhs)
	{
		if (IsNegative != rhs.IsNegative)
			return IsNegative ? -1 : 1;
		return UCompare(rhs);
	}

	public bool ULt(APInt rhs) => UCompare(rhs) < 0;
	public bool ULe(APInt rhs) => UCompare(rhs) <= 0;
	public bool UGt(APInt rhs) => UCompare(rhs) > 0;
	public bool UGe(APInt rhs) => UCompare(rhs) >= 0;
	public bool SLt(APInt rhs) => SCompare(rhs) < 0;
	public bool SLe(APInt rhs) => SCompare(rhs) <= 0;
	public bool SGt(APInt rhs) => SCompare(rhs) > 0;
	public bool SGe(APInt rhs) => SCompare(rhs) >= 0;

	/// Values of different widths are unequal, so APInt can key a dictionary.
	public static bool operator==(APInt a, APInt b) => (a.mWidth == b.mWidth) && (a.UCompare(b) == 0);
	public static bool operator!=(APInt a, APInt b) => !(a == b);
	/// Like upstream's, these compare with the number that is not cut to the width.
	public static bool operator==(APInt a, uint64 b) => (a.ActiveBits <= 64) && (a.ZExtValue == b);
	public static bool operator!=(APInt a, uint64 b) => !(a == b);

	public int GetHashCode()
	{
		uint64 hash = mWidth;
		for (int i = 0; i < WordCount; i++)
			hash = (hash ^ GetWord(i)) &* 0x9E3779B97F4A7C15UL ^ (hash >> 29);
		return (int)hash;
	}

	// ---- Bitwise ----

	public static APInt operator&(APInt a, APInt b)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		if (a.IsSmall)
			return .(a.Width, a.mData & b.mData);
		let words = AllocWords(a.WordCount);
		for (int i = 0; i < a.WordCount; i++)
			words[i] = a.GetWord(i) & b.GetWord(i);
		return Adopt(a.Width, words);
	}

	public static APInt operator|(APInt a, APInt b)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		if (a.IsSmall)
			return .(a.Width, a.mData | b.mData);
		let words = AllocWords(a.WordCount);
		for (int i = 0; i < a.WordCount; i++)
			words[i] = a.GetWord(i) | b.GetWord(i);
		return Adopt(a.Width, words);
	}

	public static APInt operator^(APInt a, APInt b)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		if (a.IsSmall)
			return .(a.Width, a.mData ^ b.mData);
		let words = AllocWords(a.WordCount);
		for (int i = 0; i < a.WordCount; i++)
			words[i] = a.GetWord(i) ^ b.GetWord(i);
		return Adopt(a.Width, words);
	}

	public static APInt operator~(APInt a)
	{
		if (a.IsSmall)
			return .(a.Width, ~a.mData);
		let words = AllocWords(a.WordCount);
		for (int i = 0; i < a.WordCount; i++)
			words[i] = ~a.GetWord(i);
		return Adopt(a.Width, words);
	}

	public APInt WithBit(int bit, bool value)
	{
		let mask = OneBit(Width, bit);
		return value ? (this | mask) : (this & ~mask);
	}

	/// Shifts by the width or more give zero (sign fill for AShr).
	public APInt Shl(int amount)
	{
		if (amount >= Width)
			return Zero(Width);
		if (IsSmall)
			return .(Width, mData << amount);
		let words = AllocWords(WordCount);
		int wordShift = amount / 64;
		int bitShift = amount % 64;
		for (int i = wordShift; i < WordCount; i++)
		{
			words[i] = GetWord(i - wordShift) << bitShift;
			if ((bitShift != 0) && (i > wordShift))
				words[i] |= GetWord(i - wordShift - 1) >> (64 - bitShift);
		}
		return Adopt(Width, words);
	}

	public APInt LShr(int amount)
	{
		if (amount >= Width)
			return Zero(Width);
		if (IsSmall)
			return .(Width, mData >> amount);
		let words = AllocWords(WordCount);
		int wordShift = amount / 64;
		int bitShift = amount % 64;
		for (int i = 0; i < WordCount - wordShift; i++)
		{
			words[i] = GetWord(i + wordShift) >> bitShift;
			if (bitShift != 0)
				words[i] |= GetWord(i + wordShift + 1) << (64 - bitShift);
		}
		return Adopt(Width, words);
	}

	public APInt AShr(int amount)
	{
		if (!IsNegative)
			return LShr(amount);
		let clamped = Math.Min(amount, Width);
		return LShr(clamped) | HighBitsSet(Width, clamped);
	}

	int ShiftAmount(APInt amount) => (int)amount.LimitedValue((uint64)Width);
	public APInt Shl(APInt amount) => Shl(ShiftAmount(amount));
	public APInt LShr(APInt amount) => LShr(ShiftAmount(amount));
	public APInt AShr(APInt amount) => AShr(ShiftAmount(amount));

	public APInt RotL(int amount)
	{
		if (mWidth == 0)
			return this;
		let by = amount % Width;
		return (by == 0) ? this : (Shl(by) | LShr(Width - by));
	}

	public APInt RotR(int amount) => (mWidth == 0) ? this : RotL(Width - amount % Width);

	public APInt ByteSwap()
	{
		Debug.Assert((Width >= 16) && (Width % 16 == 0));
		APInt result = Zero(Width);
		for (int lo = 0; lo < Width; lo += 8)
			result |= Extract(8, lo).ZExt(Width).Shl(Width - 8 - lo);
		return result;
	}

	public APInt ReverseBits()
	{
		APInt result = Zero(Width);
		for (int i = 0; i < Width; i++)
		{
			if (this[i])
				result |= OneBit(Width, Width - 1 - i);
		}
		return result;
	}

	// ---- Width changes ----

	public APInt Trunc(int width)
	{
		Debug.Assert(width <= Width);
		return Resize(width);
	}

	public APInt ZExt(int width)
	{
		Debug.Assert(width >= Width);
		return Resize(width);
	}

	APInt Resize(int width)
	{
		if (width == Width)
			return this;
		if (width <= cWordBits)
			return .(width, GetWord(0));
		let words = AllocWords(WordsFor(width));
		for (int i = 0; i < Math.Min(WordsFor(width), WordCount); i++)
			words[i] = GetWord(i);
		return Adopt(width, words);
	}

	public APInt SExt(int width)
	{
		Debug.Assert(width >= Width);
		let result = Resize(width);
		return IsNegative ? (result | HighBitsSet(width, width - Width)) : result;
	}

	public APInt ZExtOrTrunc(int width) => Resize(width);
	public APInt SExtOrTrunc(int width) => (width > Width) ? SExt(width) : Resize(width);

	/// The count bits starting at bit lo.
	public APInt Extract(int count, int lo)
	{
		Debug.Assert(lo + count <= Width);
		return LShr(lo).Resize(count);
	}

	/// Replaces the bits starting at lo with part.
	public APInt Insert(APInt part, int lo)
	{
		let mask = BitsSet(Width, lo, lo + part.Width);
		return (this & ~mask) | part.ZExt(Width).Shl(lo);
	}

	/// Like Insert, but changes this number.
	public void InsertBits(APInt part, int lo) mut => this = Insert(part, lo);
	public void SetBit(int bit) mut => this = this | OneBit(mWidth, bit);
	public void ClearBit(int bit) mut => this = this & ~OneBit(mWidth, bit);
	/// Sets the bits from lo up to hi, without hi.
	public void SetBits(int lo, int hi) mut => this = this | BitsSet(mWidth, lo, hi);

	public APInt Concat(APInt low) => ZExt(Width + low.Width).Shl(low.Width) | low.ZExt(Width + low.Width);

	// ---- Arithmetic ----

	/// a * b + add, returning the low word.
	static uint64 MulAdd(uint64 a, uint64 b, uint64 add, out uint64 high)
	{
		let aLo = (uint32)a, aHi = a >> 32;
		let bLo = (uint32)b, bHi = b >> 32;
		uint64 low = (uint64)aLo * bLo;
		uint64 mid1 = aHi * bLo + (low >> 32);
		uint64 mid2 = (uint64)aLo * bHi + (uint32)mid1;
		high = aHi * bHi + (mid1 >> 32) + (mid2 >> 32);
		uint64 result = (mid2 << 32) | (uint32)low;
		result = result &+ add;
		if (result < add)
			high++;
		return result;
	}

	public static APInt operator+(APInt a, APInt b)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		if (a.IsSmall)
			return .(a.Width, a.mData &+ b.mData);
		let words = AllocWords(a.WordCount);
		uint64 carry = 0;
		for (int i = 0; i < a.WordCount; i++)
		{
			let partial = a.GetWord(i) &+ carry;
			carry = (partial < carry) ? 1 : 0;
			words[i] = partial &+ b.GetWord(i);
			if (words[i] < partial)
				carry = 1;
		}
		return Adopt(a.Width, words);
	}

	public static APInt operator-(APInt a, APInt b)
	{
		if (a.IsSmall)
		{
			Debug.Assert(a.mWidth == b.mWidth);
			return .(a.Width, a.mData &- b.mData);
		}
		return a + -b;
	}

	public static APInt operator-(APInt a) => ~a + APInt(a.Width, 1);
	public static APInt operator+(APInt a, uint64 b) => a + APInt(a.Width, b);
	public static APInt operator-(APInt a, uint64 b) => a - APInt(a.Width, b);
	public static APInt operator<<(APInt a, int amount) => a.Shl(amount);

	public static APInt operator*(APInt a, APInt b)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		if (a.IsSmall)
			return .(a.Width, a.mData &* b.mData);
		int count = a.WordCount;
		let words = AllocWords(count);
		for (int i = 0; i < count; i++)
		{
			uint64 carry = 0;
			for (int j = 0; i + j < count; j++)
			{
				uint64 high;
				let low = MulAdd(a.GetWord(i), b.GetWord(j), carry, out high);
				words[i + j] = words[i + j] &+ low;
				if (words[i + j] < low)
					high++;
				carry = high;
			}
		}
		return Adopt(a.Width, words);
	}

	/// Unsigned quotient and remainder. The divisor must not be zero.
	public static void UDivRem(APInt a, APInt b, out APInt quotient, out APInt remainder)
	{
		Debug.Assert(a.mWidth == b.mWidth);
		Runtime.Assert(!b.IsZero, "APInt division by zero");
		if (a.ActiveBits <= 64)
		{
			let divisor = b.LimitedValue();
			if (b.ActiveBits > 64)
			{
				quotient = Zero(a.Width);
				remainder = a;
				return;
			}
			quotient = .(a.Width, a.GetWord(0) / divisor);
			remainder = .(a.Width, a.GetWord(0) % divisor);
			return;
		}

		// Knuth, TAOCP vol. 2, algorithm D, on 32-bit digits.
		int n = (b.ActiveBits + 31) / 32;
		int total = (a.ActiveBits + 31) / 32;
		if (total < n)
		{
			quotient = Zero(a.Width);
			remainder = a;
			return;
		}
		uint32 Digit(APInt value, int i) => (uint32)(value.GetWord(i / 2) >> ((i % 2) * 32));
		let q = AllocWords(a.WordCount);
		let r = AllocWords(a.WordCount);
		void SetDigit(uint64* words, int i, uint32 digit)
		{
			words[i / 2] |= (uint64)digit << ((i % 2) * 32);
		}

		if (n == 1)
		{
			uint64 divisor = b.GetWord(0);
			uint64 rem = 0;
			for (int i = total - 1; i >= 0; i--)
			{
				rem = (rem << 32) | Digit(a, i);
				SetDigit(q, i, (uint32)(rem / divisor));
				rem %= divisor;
			}
			r[0] = rem;
			quotient = Adopt(a.Width, q);
			remainder = Adopt(a.Width, r);
			return;
		}

		int shift = 32 * n - b.ActiveBits;
		let u = scope uint32[total + 1]*;
		let v = scope uint32[n]*;
		uint32 Shifted(APInt value, int i)
		{
			uint64 pair = ((uint64)Digit(value, i) << 32) | ((i > 0) ? Digit(value, i - 1) : 0);
			return (uint32)((pair << shift) >> 32);
		}
		for (int i = 0; i < n; i++)
			v[i] = Shifted(b, i);
		for (int i = 0; i < total; i++)
			u[i] = Shifted(a, i);
		u[total] = (uint32)(((uint64)Digit(a, total - 1) << shift) >> 32);

		for (int j = total - n; j >= 0; j--)
		{
			uint64 numerator = ((uint64)u[j + n] << 32) | u[j + n - 1];
			uint64 qhat = numerator / v[n - 1];
			uint64 rhat = numerator % v[n - 1];
			while ((qhat > uint32.MaxValue) || (qhat * v[n - 2] > ((rhat << 32) | u[j + n - 2])))
			{
				qhat--;
				rhat += v[n - 1];
				if (rhat > uint32.MaxValue)
					break;
			}
			uint64 mulCarry = 0;
			int64 borrow = 0;
			for (int i = 0; i < n; i++)
			{
				uint64 product = qhat * v[i] + mulCarry;
				mulCarry = product >> 32;
				int64 diff = (int64)u[i + j] - (int64)(uint32)product + borrow;
				u[i + j] = (uint32)diff;
				borrow = diff >> 32;
			}
			int64 top = (int64)u[j + n] - (int64)mulCarry + borrow;
			u[j + n] = (uint32)top;
			if (top < 0)
			{
				qhat--;
				uint64 carry = 0;
				for (int i = 0; i < n; i++)
				{
					uint64 sum = (uint64)u[i + j] + v[i] + carry;
					u[i + j] = (uint32)sum;
					carry = sum >> 32;
				}
				u[j + n] = (uint32)(u[j + n] + carry);
			}
			SetDigit(q, j, (uint32)qhat);
		}
		for (int i = 0; i < n; i++)
			SetDigit(r, i, (uint32)((((uint64)u[i + 1] << 32) | u[i]) >> shift));
		quotient = Adopt(a.Width, q);
		remainder = Adopt(a.Width, r);
	}

	public APInt UDiv(APInt rhs)
	{
		UDivRem(this, rhs, let quotient, ?);
		return quotient;
	}

	public APInt URem(APInt rhs)
	{
		UDivRem(this, rhs, ?, let remainder);
		return remainder;
	}

	public APInt Abs() => IsNegative ? -this : this;

	/// Rounds toward zero. SignedMin / -1 wraps to SignedMin.
	public APInt SDiv(APInt rhs)
	{
		let quotient = Abs().UDiv(rhs.Abs());
		return (IsNegative != rhs.IsNegative) ? -quotient : quotient;
	}

	/// Takes the sign of the dividend.
	public APInt SRem(APInt rhs)
	{
		let remainder = Abs().URem(rhs.Abs());
		return IsNegative ? -remainder : remainder;
	}

	// ---- Overflow-reporting and saturating arithmetic ----

	public APInt UAddOv(APInt rhs, out bool overflow)
	{
		let result = this + rhs;
		overflow = result.ULt(rhs);
		return result;
	}

	public APInt SAddOv(APInt rhs, out bool overflow)
	{
		let result = this + rhs;
		overflow = (IsNegative == rhs.IsNegative) && (result.IsNegative != IsNegative);
		return result;
	}

	public APInt USubOv(APInt rhs, out bool overflow)
	{
		overflow = ULt(rhs);
		return this - rhs;
	}

	public APInt SSubOv(APInt rhs, out bool overflow)
	{
		let result = this - rhs;
		overflow = (IsNegative != rhs.IsNegative) && (result.IsNegative != IsNegative);
		return result;
	}

	public APInt UMulOv(APInt rhs, out bool overflow)
	{
		overflow = !(ZExt(Width * 2) * rhs.ZExt(Width * 2)).IsIntN(Width);
		return this * rhs;
	}

	public APInt SMulOv(APInt rhs, out bool overflow)
	{
		overflow = !(SExt(Width * 2) * rhs.SExt(Width * 2)).IsSignedIntN(Width);
		return this * rhs;
	}

	public APInt UShlOv(APInt amount, out bool overflow)
	{
		let by = ShiftAmount(amount);
		overflow = (by >= Width) || (by > CountLeadingZeros());
		return Shl(by);
	}

	public APInt SShlOv(APInt amount, out bool overflow)
	{
		let by = ShiftAmount(amount);
		overflow = (by >= Width) || (by >= NumSignBits);
		return Shl(by);
	}

	APInt SignedLimit(bool negative) => negative ? SignedMin(Width) : SignedMax(Width);

	public APInt UAddSat(APInt rhs)
	{
		let result = UAddOv(rhs, let overflow);
		return overflow ? AllOnes(Width) : result;
	}

	public APInt SAddSat(APInt rhs)
	{
		let result = SAddOv(rhs, let overflow);
		return overflow ? SignedLimit(IsNegative) : result;
	}

	public APInt USubSat(APInt rhs)
	{
		let result = USubOv(rhs, let overflow);
		return overflow ? Zero(Width) : result;
	}

	public APInt SSubSat(APInt rhs)
	{
		let result = SSubOv(rhs, let overflow);
		return overflow ? SignedLimit(IsNegative) : result;
	}

	public APInt UShlSat(APInt rhs)
	{
		let result = UShlOv(rhs, let overflow);
		return overflow ? AllOnes(Width) : result;
	}

	public APInt SShlSat(APInt rhs)
	{
		let result = SShlOv(rhs, let overflow);
		return overflow ? SignedLimit(IsNegative) : result;
	}

	public static APInt UMin(APInt a, APInt b) => a.ULt(b) ? a : b;
	public static APInt UMax(APInt a, APInt b) => a.UGt(b) ? a : b;
	public static APInt SMin(APInt a, APInt b) => a.SLt(b) ? a : b;
	public static APInt SMax(APInt a, APInt b) => a.SGt(b) ? a : b;

	/// Of unsigned values of the same width. Zero is divisible by everything.
	public APInt GreatestCommonDivisor(APInt other)
	{
		var a = this;
		var b = other;
		while (!b.IsZero)
		{
			let rest = a.URem(b);
			a = b;
			b = rest;
		}
		return a;
	}

	/// The least non-negative x for which Ax^2 + Bx + C is a multiple of 2^rangeWidth, or steps over one between x - 1 and x.
	/// Null if none was found; that does not mean that there is none. The coefficients are signed.
	public static APInt? SolveQuadraticEquationWrap(APInt a, APInt b, APInt c, int rangeWidth)
	{
		if (c.SExtOrTrunc(rangeWidth).IsZero)
			return APInt(a.Width, 0);

		// The evaluation of the equation needs three times the width of the coefficients, so that nothing below wraps.
		let width = a.Width * 3;
		var a, b, c;
		a = a.SExt(width);
		b = b.SExt(width);
		c = c.SExt(width);
		if (a.IsNegative)
		{
			a = -a;
			b = -b;
			c = -c;
		}

		// Solving q(x) = 0 in modular arithmetic is solving q(x) = kR for k = 0, 1, 2, ... with R = 2^rangeWidth. The k is wanted
		// whose solution is the least: the parabola, whose arms point up, is shifted down by kR.
		let one = APInt(width, 1);
		let r = one.Shl(rangeWidth);
		let twoA = a + a;
		let sqrB = b * b;
		bool pickLow;

		APInt RoundUp(APInt v)
		{
			let t = v.Abs().URem(r);
			if (t.IsZero)
				return v;
			return v.IsNegative ? v + t : v + (r - t);
		}

		if (!b.IsNegative)
		{
			// The vertex is not at a positive location. For a non-negative solution c - kR must be negative, and closest to 0.
			c = c.SRem(r);
			if (!c.IsNegative && !c.IsZero)
				c = c - r;
			pickLow = false;
		}
		else
		{
			// The vertex is at a positive location. The discriminant must not be negative: kR >= c - b^2/4a.
			let low = RoundUp(c - sqrB.UDiv(twoA + twoA));
			if (c.SGt(low))
			{
				// Both solutions are positive for some k. Take the greatest such k, and the smaller solution.
				c = c + RoundUp(-c);
				pickLow = true;
			}
			else
			{
				// One solution is negative. The other is closest to 0 for the parabola that is farthest up.
				c = c - low;
				pickLow = false;
			}
		}

		let d = sqrB - (twoA + twoA) * c;
		let sq = d.SqrtFloor();
		let isInexact = sq * sq != d;

		// The root of the discriminant is rounded down. The calculated root must not be greater than the exact one.
		let numerator = pickLow ? -b - (isInexact ? sq + one : sq) : -b + sq;
		let x = numerator.SDiv(twoA);
		if (!isInexact && numerator.SRem(twoA).IsZero)
			return x;

		// The exact solution is between x and x + 1. Without a change of the sign there is no integer between the exact roots.
		let vx = (a * x + b) * x + c;
		let vy = vx + twoA * x + a + b;
		if (vx.IsNegative == vy.IsNegative && vx.IsZero == vy.IsZero)
			return null;
		return x + one;
	}

	/// Floor of the square root.
	public APInt SqrtFloor()
	{
		APInt result = Zero(Width);
		for (int bit = (ActiveBits + 1) / 2 - 1; bit >= 0; bit--)
		{
			let trial = result | OneBit(Width, bit);
			let square = trial.UMulOv(trial, let overflow);
			if (!overflow && square.ULe(this))
				result = trial;
		}
		return result;
	}

	// ---- Text ----

	/// Appends without a prefix; hexadecimal digits are upper case.
	public void ToString(String strBuffer, int radix, bool isSigned)
	{
		if (IsZero)
		{
			strBuffer.Append('0');
			return;
		}
		APInt value = this;
		if (isSigned && IsNegative)
		{
			strBuffer.Append('-');
			value = -value;
		}
		int start = strBuffer.Length;
		let words = scope uint64[WordCount]*;
		int count = WordCount;
		for (int i = 0; i < count; i++)
			words[i] = value.GetWord(i);
		while ((count > 0) && (words[count - 1] == 0))
			count--;
		while (count > 0)
		{
			uint64 rem = 0;
			for (int i = count - 1; i >= 0; i--)
			{
				uint64 high = (rem << 32) | (words[i] >> 32);
				uint64 low = ((high % (uint64)radix) << 32) | (uint32)words[i];
				words[i] = ((high / (uint64)radix) << 32) | (low / (uint64)radix);
				rem = low % (uint64)radix;
			}
			strBuffer.Append("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[(int)rem]);
			while ((count > 0) && (words[count - 1] == 0))
				count--;
		}
		for (int i = start, int j = strBuffer.Length - 1; i < j; i++, j--)
			Swap!(strBuffer[i], strBuffer[j]);
	}

	public override void ToString(String strBuffer) => ToString(strBuffer, 10, true);
}
