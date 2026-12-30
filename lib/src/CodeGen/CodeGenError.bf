// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Part of the way llvm/lib/Support/ErrorHandling.cpp ends a compilation
using System;

namespace BeefLLVM.CodeGen;

static class CodeGenError
{
	/// Ends the program for input that the code generator cannot handle. It says what was wrong with it.
	[NoReturn]
	public static void Fatal(StringView message)
	{
		Console.Error.WriteLine(scope $"LLVM ERROR: {message}");
		Environment.Exit(1);
	}
}
