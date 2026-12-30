// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/APInt.cpp (APIntOps)
using System;

namespace BeefLLVM.ADT;

/// Operations on integers that instructions of processors do.
static class APIntOps
{
	public static APInt Abds(APInt a, APInt b) => a.SGe(b) ? a - b : b - a;
	public static APInt Abdu(APInt a, APInt b) => a.UGe(b) ? a - b : b - a;
	// Averages without overflow.
	public static APInt AvgFloorS(APInt a, APInt b) => (a & b) + (a ^ b).AShr(1);
	public static APInt AvgFloorU(APInt a, APInt b) => (a & b) + (a ^ b).LShr(1);
	public static APInt AvgCeilS(APInt a, APInt b) => (a | b) - (a ^ b).AShr(1);
	public static APInt AvgCeilU(APInt a, APInt b) => (a | b) - (a ^ b).LShr(1);

	/// The high half of the product.
	public static APInt MulHS(APInt a, APInt b) => (a.SExt(a.Width * 2) * b.SExt(a.Width * 2)).Extract(a.Width, a.Width);
	public static APInt MulHU(APInt a, APInt b) => (a.ZExt(a.Width * 2) * b.ZExt(a.Width * 2)).Extract(a.Width, a.Width);

	/// An amount to rotate a number of this width.
	public static int Modulo(APInt amount, int width) => (int)amount.URem((uint64)width);

	public static APInt FShl(APInt high, APInt low, APInt amount)
	{
		let shift = Modulo(amount, high.Width);
		return (shift == 0) ? high : (high.Shl(shift) | low.LShr(high.Width - shift));
	}
	public static APInt FShr(APInt high, APInt low, APInt amount)
	{
		let shift = Modulo(amount, high.Width);
		return (shift == 0) ? low : (high.Shl(high.Width - shift) | low.LShr(shift));
	}

	/// Multiplies without carries.
	public static APInt ClMul(APInt a, APInt b)
	{
		var result = APInt.Zero(a.Width);
		for (int i < b.ActiveBits)
		{
			if (b[i])
				result = result ^ a.Shl(i);
		}
		return result;
	}
	public static APInt ClMulR(APInt a, APInt b) => ClMul(a.ReverseBits(), b.ReverseBits()).ReverseBits();
	public static APInt ClMulH(APInt a, APInt b) => ClMulR(a, b).LShr(1);
}
