// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Exhaustive checks of small widths, after llvm/unittests/Support/KnownBitsTest.cpp and llvm/unittests/IR/ConstantRangeTest.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

static class RangeTests
{
	typealias Fold = function APInt?(APInt a, APInt b);
	typealias Bits = function KnownBits(KnownBits a, KnownBits b);
	typealias Range = function ConstantRange(ConstantRange a, ConstantRange b);

	/// The result covers the operation on all members of the operands. Operations give null where they are undefined.
	static void CheckBits(StringView name, Bits bits, Fold fold, int width = 3)
	{
		let all = scope List<KnownBits>();
		for (uint64 zero < 1 << width)
		{
			for (uint64 one < 1 << width)
			{
				if ((zero & one) == 0)
					all.Add(.(APInt(width, zero), APInt(width, one)));
			}
		}
		for (let a in all)
		{
			for (let b in all)
			{
				let result = bits(a, b);
				for (uint64 x < 1 << width)
				{
					for (uint64 y < 1 << width)
					{
						if (((x & a.mZero.ZExtValue) != 0) || ((~x & a.mOne.ZExtValue) != 0) || ((y & b.mZero.ZExtValue) != 0) || ((~y & b.mOne.ZExtValue) != 0))
							continue;
						let value = fold(APInt(width, x), APInt(width, y));
						if (value.HasValue && (value.Value.Intersects(result.mZero) || !result.mOne.IsSubsetOf(value.Value)))
							Runtime.FatalError(scope $"KnownBits {name} of {a} and {b} is {result}, which excludes {x} and {y}");
					}
				}
			}
		}
	}

	static void CheckRange(StringView name, Range range, Fold fold, int width = 3)
	{
		let all = scope List<ConstantRange>();
		all.Add(ConstantRange.GetEmpty(width));
		all.Add(ConstantRange.GetFull(width));
		for (uint64 low < 1 << width)
		{
			for (uint64 high < 1 << width)
			{
				if (low != high)
					all.Add(.(APInt(width, low), APInt(width, high)));
			}
		}
		for (let a in all)
		{
			for (let b in all)
			{
				let result = range(a, b);
				for (uint64 x < 1 << width)
				{
					for (uint64 y < 1 << width)
					{
						if (!a.Contains(APInt(width, x)) || !b.Contains(APInt(width, y)))
							continue;
						let value = fold(APInt(width, x), APInt(width, y));
						if (value.HasValue && !result.Contains(value.Value))
							Runtime.FatalError(scope $"range {name} of [{a.Lower},{a.Upper}) and [{b.Lower},{b.Upper}) excludes {x} and {y}");
					}
				}
			}
		}
	}

	static void Check(StringView name, Bits bits, Range range, Fold fold)
	{
		if (bits != null)
			CheckBits(name, bits, fold);
		if (range != null)
			CheckRange(name, range, fold);
	}

	static APInt? Shifted(APInt a, APInt b, function APInt(APInt a, int by) shift)
	{
		if (b.UGe((uint64)a.Width))
			return null;
		return shift(a, (int)b.ZExtValue);
	}

	[Test]
	static void TestOperations()
	{
		Check("add", (a, b) => KnownBits.Add(a, b), (a, b) => a.Add(b), (a, b) => a + b);
		Check("sub", (a, b) => KnownBits.Sub(a, b), (a, b) => a.Sub(b), (a, b) => a - b);
		Check("mul", (a, b) => KnownBits.Mul(a, b), (a, b) => a.Multiply(b), (a, b) => a * b);
		Check("and", (a, b) => a & b, (a, b) => a.BinaryAnd(b), (a, b) => a & b);
		Check("or", (a, b) => a | b, (a, b) => a.BinaryOr(b), (a, b) => a | b);
		Check("xor", (a, b) => a ^ b, (a, b) => a.BinaryXor(b), (a, b) => a ^ b);
		Check("udiv", (a, b) => KnownBits.UDiv(a, b), (a, b) => a.UDiv(b), (a, b) => b.IsZero ? null : (APInt?)a.UDiv(b));
		Check("urem", (a, b) => KnownBits.URem(a, b), (a, b) => a.URem(b), (a, b) => b.IsZero ? null : (APInt?)a.URem(b));
		Check("sdiv", (a, b) => KnownBits.SDiv(a, b), (a, b) => a.SDiv(b), (a, b) => (b.IsZero || (a.IsSignedMin && b.IsAllOnes)) ? null : (APInt?)a.SDiv(b));
		Check("srem", (a, b) => KnownBits.SRem(a, b), (a, b) => a.SRem(b), (a, b) => (b.IsZero || (a.IsSignedMin && b.IsAllOnes)) ? null : (APInt?)a.SRem(b));
		Check("shl", (a, b) => KnownBits.Shl(a, b), (a, b) => a.Shl(b), (a, b) => Shifted(a, b, (x, by) => x.Shl(by)));
		Check("lshr", (a, b) => KnownBits.LShr(a, b), (a, b) => a.LShr(b), (a, b) => Shifted(a, b, (x, by) => x.LShr(by)));
		Check("ashr", (a, b) => KnownBits.AShr(a, b), (a, b) => a.AShr(b), (a, b) => Shifted(a, b, (x, by) => x.AShr(by)));
		Check("umin", (a, b) => KnownBits.UMin(a, b), (a, b) => a.UMin(b), (a, b) => APInt.UMin(a, b));
		Check("umax", (a, b) => KnownBits.UMax(a, b), (a, b) => a.UMax(b), (a, b) => APInt.UMax(a, b));
		Check("smin", (a, b) => KnownBits.SMin(a, b), (a, b) => a.SMin(b), (a, b) => APInt.SMin(a, b));
		Check("smax", (a, b) => KnownBits.SMax(a, b), (a, b) => a.SMax(b), (a, b) => APInt.SMax(a, b));
		Check("uadd.sat", (a, b) => KnownBits.UaddSat(a, b), (a, b) => a.UaddSat(b), (a, b) => a.UAddSat(b));
		Check("usub.sat", (a, b) => KnownBits.UsubSat(a, b), (a, b) => a.UsubSat(b), (a, b) => a.USubSat(b));
		Check("sadd.sat", (a, b) => KnownBits.SaddSat(a, b), (a, b) => a.SaddSat(b), (a, b) => a.SAddSat(b));
		Check("ssub.sat", (a, b) => KnownBits.SsubSat(a, b), (a, b) => a.SsubSat(b), (a, b) => a.SSubSat(b));
		Check("umul.sat", null, (a, b) => a.UmulSat(b), (a, b) => a.UMulSat(b));
		Check("smul.sat", null, (a, b) => a.SmulSat(b), (a, b) => a.SMulSat(b));
		Check("mulhs", (a, b) => KnownBits.Mulhs(a, b), null, (a, b) => (a.SExt(6) * b.SExt(6)).Extract(3, 3));
		Check("mulhu", (a, b) => KnownBits.Mulhu(a, b), null, (a, b) => (a.ZExt(6) * b.ZExt(6)).Extract(3, 3));
		Check("abs", (a, b) => a.Abs(), (a, b) => a.Abs(), (a, b) => a.IsNegative ? -a : a);
		Check("ctlz", null, (a, b) => a.Ctlz(), (a, b) => APInt(a.Width, (uint64)a.CountLeadingZeros()));
		Check("cttz", null, (a, b) => a.Cttz(), (a, b) => APInt(a.Width, (uint64)a.CountTrailingZeros()));
		Check("ctpop", null, (a, b) => a.Ctpop(), (a, b) => APInt(a.Width, (uint64)a.PopCount()));
		Check("intersection", null, (a, b) => a.IntersectWith(b), (a, b) => (a == b) ? (APInt?)a : null);
		Check("union", null, (a, b) => a.UnionWith(b), (a, b) => a);
		Check("known bits", null, (a, b) => ConstantRange.FromKnownBits(a.ToKnownBits(), true), (a, b) => a);
	}
}
