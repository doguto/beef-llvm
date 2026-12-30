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
