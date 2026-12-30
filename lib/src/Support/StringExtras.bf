// Port of parts of llvm/include/llvm/ADT/StringExtras.h
using System;

namespace BeefLLVM.Support;

static class StringExtras
{
	/// The value of c as a digit in bases up to 36, or -1.
	public static int DigitValue(char8 c)
	{
		if ((c >= '0') && (c <= '9'))
			return c - '0';
		if ((c >= 'a') && (c <= 'z'))
			return c - 'a' + 10;
		if ((c >= 'A') && (c <= 'Z'))
			return c - 'A' + 10;
		return -1;
	}
}
