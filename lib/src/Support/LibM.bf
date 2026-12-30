// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;

namespace BeefLLVM.Support;

/// The host's math library. Upstream folds calls with it too, so results are the same where the library is.
static class LibM
{
	[LinkName("sin")] public static extern double Sin(double x);
	[LinkName("cos")] public static extern double Cos(double x);
	[LinkName("tan")] public static extern double Tan(double x);
	[LinkName("asin")] public static extern double Asin(double x);
	[LinkName("acos")] public static extern double Acos(double x);
	[LinkName("atan")] public static extern double Atan(double x);
	[LinkName("atan2")] public static extern double Atan2(double y, double x);
	[LinkName("sinh")] public static extern double Sinh(double x);
	[LinkName("cosh")] public static extern double Cosh(double x);
	[LinkName("tanh")] public static extern double Tanh(double x);
	[LinkName("exp")] public static extern double Exp(double x);
	[LinkName("log")] public static extern double Log(double x);
	[LinkName("log2")] public static extern double Log2(double x);
	[LinkName("log10")] public static extern double Log10(double x);
	[LinkName("log1p")] public static extern double Log1p(double x);
	[LinkName("logb")] public static extern double Logb(double x);
	[LinkName("erf")] public static extern double Erf(double x);
	[LinkName("pow")] public static extern double Pow(double x, double y);
	[LinkName("sqrt")] public static extern double Sqrt(double x);

	[LinkName("feclearexcept")] static extern int32 FeClearExcept(int32 flags);
	[LinkName("fetestexcept")] static extern int32 FeTestExcept(int32 flags);
	[LinkName("__errno_location")] static extern int32* ErrnoLocation();

	/// Division by zero, invalid, overflow and underflow on x86; inexact results are fine.
	const int32 cExceptions = 0x1D;
	const int32 cAllExceptions = 0x3D;
	const int32 cEDOM = 33;
	const int32 cERANGE = 34;

	public static void ClearExceptions()
	{
		*ErrnoLocation() = 0;
		FeClearExcept(cAllExceptions);
	}

	public static bool HasException => (*ErrnoLocation() == cEDOM) || (*ErrnoLocation() == cERANGE) || (FeTestExcept(cExceptions) != 0);
}
