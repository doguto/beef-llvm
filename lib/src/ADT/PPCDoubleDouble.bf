// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of DoubleAPFloat in llvm/lib/Support/APFloat.cpp
using System;

namespace BeefLLVM.ADT;

/// ppc_fp128: the sum of two doubles, the first being the sum rounded to double.
extension APFloat
{
	APFloat High => .(.Double, mBits.Trunc(64));
	APFloat Low => .(.Double, mBits.Extract(64, 64));

	static APFloat Pair(APFloat high, APFloat low) => .(.PPCDoubleDouble, high.mBits.ZExt(128) | low.mBits.ZExt(128).Shl(64));
	static APFloat Pair(APFloat high) => Pair(high, Zero(.Double));

	static APFloat LargestPair(bool sign)
	{
		let value = Pair(.(.Double, .(64, 0x7fefffffffffffff)), .(.Double, .(64, 0x7c8ffffffffffffe)));
		return sign ? -value : value;
	}

	bool IsDenormalPair => IsFinite && !IsZero && (High.IsDenormal || Low.IsDenormal || (High.Compare(High.Add(Low)) != .Equal));

	Unpacked UnpackPair()
	{
		let high = High.Unpack(), low = Low.Unpack();
		if (low.mSig.IsZero || !Low.IsFinite)
			return high;
		int exp = Math.Min(high.mExp, low.mExp);
		int width = 55 + Math.Max(high.mExp, low.mExp) - exp;
		let a = high.mSig.ZExt(width).Shl(high.mExp - exp), b = low.mSig.ZExt(width).Shl(low.mExp - exp);
		var sum = Unpacked() { mSign = high.mSign, mSig = (high.mSign == low.mSign) ? a + b : a - b, mExp = exp };
		if (sum.mSig.IsNegative)
		{
			sum.mSign = !sum.mSign;
			sum.mSig = -sum.mSig;
		}
		if (sum.mSig.IsZero)
			return sum;
		sum.mSig = Round(.PPCDoubleDouble, sum.mSign, sum.mSig, exp, false, .NearestTiesToEven, let unbiased);
		sum.mExp = unbiased - 105;
		return sum;
	}

	static APFloat Split(bool sign, APInt sig, int exp)
	{
		let high = Pack(.Double, sign, sig, exp);
		if (!high.IsFinite)
			return Pair(high);
		let value = Unpacked() { mSign = sign, mSig = sig, mExp = exp };
		var rest = AddUnpacked(.Double, value, (-high).Unpack(), .NearestTiesToEven);
		return Pair(high, rest.IsZero ? Zero(.Double) : rest);
	}

	/// Both are finite.
	static APFloat AddPairs(APFloat x, APFloat y, RoundingMode mode)
	{
		if (x.IsZero)
			return y;
		if (y.IsZero)
			return x;
		let a = x.High, aa = x.Low, c = y.High, cc = y.Low;
		var z = a.Add(c, mode);
		if (z.IsNaN)
			return Pair(z);
		if (z.IsInfinity)
		{
			// The small parts may bring the sum back into range.
			let isGreater = a.Abs().Compare(c.Abs()) == .Greater;
			let big = isGreater ? a : c, small = isGreater ? c : a;
			z = cc.Add(aa, mode).Add(small, mode).Add(big, mode);
			if (!z.IsFinite)
				return Pair(z);
			return Pair(z, big.Sub(z, mode).Add(small, mode).Add(aa.Add(cc, mode), mode));
		}
		let q = a.Sub(z, mode);
		let zz = q.Add(c, mode).Add(-q.Add(z, mode).Sub(a, mode), mode).Add(aa, mode).Add(cc, mode);
		if (zz.IsZero && !zz.IsNegative)
			return Pair(z);
		let high = z.Add(zz, mode);
		return high.IsFinite ? Pair(high, z.Sub(high, mode).Add(zz, mode)) : Pair(high);
	}

	/// Both are finite.
	static APFloat MulPairs(APFloat x, APFloat y, RoundingMode mode)
	{
		// Upstream does not combine the signs with zero.
		if (x.IsZero)
			return x;
		if (y.IsZero)
			return y;
		let a = x.High, b = x.Low, c = y.High, d = y.Low;
		let t = a.Mul(c, mode);
		if (!t.IsFinite || t.IsZero)
			return Pair(t);
		let tau = a.FusedMulAdd(c, -t, mode).Add(a.Mul(d, mode).Add(b.Mul(c, mode), mode), mode);
		let u = t.Add(tau, mode);
		return u.IsFinite ? Pair(u, t.Sub(u, mode).Add(tau, mode)) : Pair(u);
	}
}
