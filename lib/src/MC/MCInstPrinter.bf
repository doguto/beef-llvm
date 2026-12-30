// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCInstPrinter.h
using System;

namespace BeefLLVM.MC;

/// Writes instructions as assembly text.
abstract class MCInstPrinter
{
	/// Appends instruction with a leading tab and without a newline.
	public abstract void PrintInst(MCInst instruction, String strBuffer);
	public abstract void PrintRegName(String strBuffer, MCRegister register);
}
