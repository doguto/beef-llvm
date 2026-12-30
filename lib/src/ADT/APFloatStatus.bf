// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the exception flags of llvm/lib/Support/APFloat.cpp
using System;

namespace BeefLLVM.ADT;

/// What an operation raised, as far as folding depends on it.
enum FloatStatus
{
	OK,
	InvalidOp,
	DivByZero,
	/// Also stands for overflow and underflow.
	Inexact
}

extension APFloat
{
	public this(double value) { this = FromDouble(value); }
	public this(float value) { this = FromFloat(value); }

	public float ToFloat() => BitConverter.Convert<uint32, float>((uint32)Convert(.Single).mBits.ZExtValue);

	static FloatStatus Classify(APFloat down, APFloat up, bool quietNaNInput)
	{
		if (down.IsNaN)
			return quietNaNInput ? .OK : .InvalidOp;
		// Rounding both ways gives the same number exactly when nothing is lost.
		return (down.Compare(up) == .Equal) ? .OK : .Inexact;
	}

	static bool AnyNaN(APFloat a, APFloat b) => (a.IsNaN || b.IsNaN) && !a.IsSignaling && !b.IsSignaling;

	public FloatStatus AddStatus(APFloat b, RoundingMode mode) mut
	{
		let a = this;
		this = a.Add(b, mode);
		return Classify(a.Add(b, .TowardNegative), a.Add(b, .TowardPositive), AnyNaN(a, b));
	}

	public FloatStatus SubStatus(APFloat b, RoundingMode mode) mut
	{
		let a = this;
		this = a.Sub(b, mode);
		return Classify(a.Sub(b, .TowardNegative), a.Sub(b, .TowardPositive), AnyNaN(a, b));
	}

	public FloatStatus MulStatus(APFloat b, RoundingMode mode) mut
	{
		let a = this;
		this = a.Mul(b, mode);
		return Classify(a.Mul(b, .TowardNegative), a.Mul(b, .TowardPositive), AnyNaN(a, b));
	}

	public FloatStatus DivStatus(APFloat b, RoundingMode mode) mut
	{
		let a = this;
		this = a.Div(b, mode);
		if (b.IsZero && a.IsFinite && !a.IsZero)
			return .DivByZero;
		return Classify(a.Div(b, .TowardNegative), a.Div(b, .TowardPositive), AnyNaN(a, b));
	}

	/// The remainder with the sign of the dividend, which is always exact.
	public FloatStatus ModStatus(APFloat b) mut
	{
		let a = this;
		this = a.Rem(b);
		return (IsNaN && !AnyNaN(a, b)) ? .InvalidOp : .OK;
	}

	/// The remainder for the quotient rounded to the nearest integer.
	public FloatStatus RemainderStatus(APFloat b) mut
	{
		let a = this;
		if (a.IsNaN || b.IsNaN || a.IsInfinity || b.IsZero)
			return ModStatus(b);
		if (b.IsInfinity)
			return .OK;
		// With r = |a| mod 2|b|, the nearest multiple of |b| is 0, |b| or 2|b|.
		let divisor = b.Abs();
		let twice = divisor.Add(divisor);
		var rest = twice.IsInfinity ? a.Abs() : a.Abs().Rem(twice);
		// Comparing rest with halves of the divisor by doubling would overflow for the largest values, subtraction does not.
		if (rest.Compare(divisor) == .Less)
		{
			// Ties go to the even quotient 0.
			let other = divisor.Sub(rest);
			if (other.Compare(rest) == .Less)
				rest = rest.Sub(divisor);
		}
		else
		{
			let above = rest.Sub(divisor);
			let other = divisor.Sub(above);
			// Ties go to the even quotient 2.
			rest = (above.Compare(other) == .Less) ? above : above.Sub(divisor);
		}
		this = rest.IsZero ? Zero(mKind, a.IsNegative) : a.IsNegative ? -rest : rest;
		// Like after a conversion from one long number, a second number that is zero is positive.
		if (mKind.IsPair && Low.IsZero)
			this = Pair(High);
		return .OK;
	}

	public FloatStatus FusedMulAddStatus(APFloat factor, APFloat addend, RoundingMode mode) mut
	{
		let a = this;
		this = a.FusedMulAdd(factor, addend, mode);
		return Classify(a.FusedMulAdd(factor, addend, .TowardNegative), a.FusedMulAdd(factor, addend, .TowardPositive),
			(a.IsNaN || factor.IsNaN || addend.IsNaN) && !a.IsSignaling && !factor.IsSignaling && !addend.IsSignaling);
	}

	public FloatStatus RoundToIntegralStatus(RoundingMode mode) mut
	{
		let a = this;
		this = a.RoundToIntegral(mode);
		if (a.IsNaN)
			return a.IsSignaling ? .InvalidOp : .OK;
		return (a.Compare(this) == .Equal) ? .OK : .Inexact;
	}

	/// Of either sign.
	public bool IsLargest => IsFinite && (Abs().Compare(Largest(mKind)) == .Equal);

	/// Truncates; values out of range give the nearest number in range, and NaN gives 0.
	public APInt ToIntSaturating(int width, bool isSigned)
	{
		if (IsNaN)
			return APInt.Zero(width);
		if (ToInt(width, isSigned) case .Ok(let result))
			return result;
		if (IsNegative)
			return isSigned ? APInt.SignedMin(width) : APInt.Zero(width);
		return isSigned ? APInt.SignedMax(width) : APInt.AllOnes(width);
	}
}
