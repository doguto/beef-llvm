// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

	/// Doubles backslashes and writes quotes and unprintable bytes as \\XX, as IR strings do.
	public static void AppendEscaped(String strBuffer, StringView str)
	{
		for (let c in str.RawChars)
		{
			if ((c >= ' ') && (c <= '~') && (c != '"') && (c != '\\'))
				strBuffer.Append(c);
			else if (c == '\\')
				strBuffer.Append(@"\\");
			else
			{
				strBuffer.Append('\\');
				strBuffer.Append("0123456789ABCDEF"[(int)((uint8)c >> 4)]);
				strBuffer.Append("0123456789ABCDEF"[(int)((uint8)c & 15)]);
			}
		}
	}

	public static bool IsHexDigit(char8 c)
	{
		let digit = DigitValue(c);
		return (digit >= 0) && (digit < 16);
	}

	/// Turns \\ and \XX into the bytes they stand for.
	public static void Unescape(StringView text, String result)
	{
		for (int i = 0; i < text.Length; i++)
		{
			if (text[i] == '\\')
			{
				if ((i + 1 < text.Length) && (text[i + 1] == '\\'))
				{
					result.Append('\\');
					i++;
					continue;
				}
				if ((i + 2 < text.Length) && IsHexDigit(text[i + 1]) && IsHexDigit(text[i + 2]))
				{
					result.Append((char8)(DigitValue(text[i + 1]) * 16 + DigitValue(text[i + 2])));
					i += 2;
					continue;
				}
			}
			result.Append(text[i]);
		}
	}
}
