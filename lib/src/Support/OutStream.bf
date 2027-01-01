// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/FormattedStream.cpp and parts of llvm/lib/Support/raw_ostream.cpp
using System;
using System.IO;

namespace BeefLLVM.Support;

/// Buffered output, to standard output unless mTarget is set, that knows the column it is at.
class OutStream
{
	const int cBufferSize = 1 << 16;
	const String cLowerDigits = "0123456789abcdef";
	const String cUpperDigits = "0123456789ABCDEF";

	String mBuffer = new String(cBufferSize) ~ delete _;
	/// Where the text goes instead of standard output.
	String mTarget;
	uint32 mColumn;
	/// The part of mBuffer that mColumn accounts for.
	int mScanned;
	/// The part of mBuffer that is written already.
	int mWritten;

	public this(String target = null)
	{
		mTarget = target;
	}

	public ~this()
	{
		Flush();
	}

	public void Flush()
	{
		if (mBuffer.Length == mWritten)
			return;
		UpdateColumn();
		let text = StringView(mBuffer, mWritten);
		if (mTarget != null)
			mTarget.Append(text);
		else
			WriteFile(1, text);
		// An incomplete sequence at the end is kept until its width is known.
		mBuffer.Remove(0, mScanned);
		mWritten = mBuffer.Length;
		mScanned = 0;
	}

	[CLink]
	static extern int write(int32 file, void* buffer, int size);

	/// Writes to an open file, such as 1 for standard output or 2 for standard error.
	public static void WriteFile(int32 file, StringView text)
	{
		var rest = text;
		while (!rest.IsEmpty)
		{
			let count = write(file, rest.Ptr, rest.Length);
			if (count <= 0)
				break;
			rest.RemoveFromStart(count);
		}
	}

	[Inline]
	void MakeRoom()
	{
		if (mBuffer.Length >= cBufferSize - 64)
			Flush();
	}

	public Self Write(StringView text)
	{
		MakeRoom();
		mBuffer.Append(text);
		return this;
	}

	public Self Write(char8 c)
	{
		MakeRoom();
		mBuffer.Append(c);
		return this;
	}

	/// Bytes that are not printable ASCII appear as dots.
	public Self Printable(Span<uint8> bytes)
	{
		for (let byte in bytes)
			Write(IsPrint(byte) ? (char8)byte : '.');
		return this;
	}

	public static bool IsPrint(uint8 byte) => (byte >= 0x20) && (byte <= 0x7E);

	public Self F(StringView format, params Span<Object> args)
	{
		MakeRoom();
		mBuffer.AppendF(format, params args);
		return this;
	}

	public Self Dec(uint64 value)
	{
		MakeRoom();
		AppendDec(mBuffer, value);
		return this;
	}

	public Self SDec(int64 value)
	{
		if (value < 0)
			Write('-');
		return Dec((value < 0) ? (0 &- (uint64)value) : (uint64)value);
	}

	/// The number, preceded by spaces up to width.
	public Self SDecRight(int64 value, int width)
	{
		let text = scope String();
		value.ToString(text);
		return Right(text, width);
	}

	public Self DecRight(uint64 value, int width)
	{
		let text = scope String(24);
		AppendDec(text, value);
		return Right(text, width);
	}

	/// As format_hex: 0x and lower case digits, with zeros up to width characters in total.
	public Self Hex(uint64 value, int width = 0)
	{
		MakeRoom();
		mBuffer.Append("0x");
		AppendHex(mBuffer, value, width - 2);
		return this;
	}

	/// As format_hex_no_prefix.
	public Self HexDigits(uint64 value, int width = 0, bool upper = false)
	{
		MakeRoom();
		AppendHex(mBuffer, value, width, upper);
		return this;
	}

	/// As HexNumber: 0x and upper case digits.
	public Self HexNumber(uint64 value)
	{
		MakeRoom();
		mBuffer.Append("0x");
		AppendHex(mBuffer, value, 0, true);
		return this;
	}

	/// As %.1f of C: numbers halfway between two results go to the even one, by their exact value.
	public Self Fixed1(double value, int width) => Fixed(value, 1, width);

	/// As %.*f of C, for up to three decimals and numbers below 2^50.
	public Self Fixed(double value, int decimals, int width = 0)
	{
		uint64 scale = 1;
		for (int i < decimals)
			scale *= 10;
		let bits = BitConverter.Convert<double, uint64>(value);
		let exponent = (int)((bits >> 52) & 0x7FF) - 1075;
		var number = ((bits & 0xFFFFFFFFFFFFFUL) | (1UL << 52)) * scale;
		if (exponent < -63)
			number = 0;
		else if (exponent < 0)
		{
			let half = 1UL << (-exponent - 1);
			let rest = number & (half * 2 - 1);
			number >>= -exponent;
			if ((rest > half) || ((rest == half) && ((number & 1) != 0)))
				number++;
		}
		let text = scope String(24);
		AppendDec(text, number / scale);
		if (decimals > 0)
			text.Append('.');
		for (var rest = scale / 10; rest != 0; rest /= 10)
			text.Append((char8)('0' + (int)(number / rest % 10)));
		return Right(text, width);
	}

	public Self Repeat(char8 c, int count)
	{
		for (int i < count)
			Write(c);
		return this;
	}

	public static void AppendDec(String strBuffer, uint64 value)
	{
		char8[20] digits = ?;
		int start = 20;
		var rest = value;
		repeat
		{
			digits[--start] = (.)((uint8)'0' + (uint8)(rest % 10));
			rest /= 10;
		}
		while (rest != 0);
		strBuffer.Append(StringView(&digits[start], 20 - start));
	}

	public static void AppendHex(String strBuffer, uint64 value, int width = 0, bool upper = false)
	{
		let digits = upper ? cUpperDigits : cLowerDigits;
		int count = 1;
		while ((count < 16) && ((value >> (count * 4)) != 0))
			count++;
		if (width > count)
			strBuffer.Append('0', width - count);
		for (int i = count - 1; i >= 0; i--)
			strBuffer.Append(digits[(int)((value >> (i * 4)) & 15)]);
	}

	public Self Left(StringView text, int width)
	{
		Write(text);
		return Indent(width - text.Length);
	}

	public Self Right(StringView text, int width)
	{
		Indent(width - text.Length);
		return Write(text);
	}

	public Self Indent(int count)
	{
		MakeRoom();
		if (count > 0)
			mBuffer.Append(' ', count);
		return this;
	}

	public static void AppendEscaped(String strBuffer, StringView text)
	{
		for (let c in text.RawChars)
		{
			switch (c)
			{
			case '\\': strBuffer.Append("\\\\");
			case '\t': strBuffer.Append("\\t");
			case '\n': strBuffer.Append("\\n");
			case '"': strBuffer.Append("\\\"");
			default:
				if (IsPrint((uint8)c))
					strBuffer.Append(c);
				else
				{
					strBuffer.Append('\\');
					for (int shift = 6; shift >= 0; shift -= 3)
						strBuffer.Append(cLowerDigits[((int)c >> shift) & 7]);
				}
			}
		}
	}

	public Self Escaped(StringView text)
	{
		MakeRoom();
		AppendEscaped(mBuffer, text);
		return this;
	}

	/// As format_bytes and format_bytes_with_ascii: lines of up to perLine bytes in groups of groupSize.
	public Self HexBytes(Span<uint8> bytes, bool hasOffset, uint64 firstOffset, int perLine, int groupSize, int indent, bool upper, bool ascii)
	{
		if (bytes.IsEmpty)
			return this;
		int offsetWidth = 0;
		if (hasOffset)
		{
			let maxOffset = firstOffset &+ (uint64)(bytes.Length / perLine * perLine);
			int power = 0;
			while ((power < 64) && ((1UL << power) < maxOffset))
				power++;
			offsetWidth = Math.Max(4, (power + 3) / 4);
		}
		let blockWidth = perLine * 2 + (perLine + groupSize - 1) / groupSize - 1;
		for (int start = 0; start < bytes.Length; start += perLine)
		{
			if (start != 0)
				Write('\n');
			Indent(indent);
			if (hasOffset)
				HexDigits(firstOffset &+ (uint64)start, offsetWidth, upper).Write(": ");
			let line = bytes.Slice(start, Math.Min(perLine, bytes.Length - start));
			int printed = 0;
			for (int i < line.Length)
			{
				if ((i != 0) && (i % groupSize == 0))
				{
					printed++;
					Write(' ');
				}
				HexDigits(line[i], 2, upper);
				printed += 2;
			}
			if (ascii)
				Indent(blockWidth - printed + 2).Write('|').Printable(line).Write('|');
		}
		return this;
	}

	/// At least one space, up to the column.
	public Self PadToColumn(int column)
	{
		UpdateColumn();
		return Indent(Math.Max((int32)((uint32)column &- mColumn), 1));
	}

	void UpdateColumn()
	{
		int i = mScanned;
		while (i < mBuffer.Length)
		{
			let c = (uint8)mBuffer[i];
			if (IsPrint(c))
			{
				mColumn++;
				i++;
				continue;
			}
			let length = Unicode.SequenceLength(c);
			// The rest of a sequence that is not complete yet can still follow.
			if (i + length > mBuffer.Length)
				break;
			let width = Unicode.ColumnWidth(StringView(mBuffer, i, length));
			// The code for an invalid sequence, -2, does move the column in the upstream code.
			if (width != Unicode.cNotPrintable)
				mColumn = mColumn &+ (uint32)width;
			i += length;
			if ((c == (uint8)'\n') || (c == (uint8)'\r'))
				mColumn = 0;
			else if (c == (uint8)'\t')
				mColumn += (8 - (mColumn & 7)) & 7;
		}
		mScanned = i;
	}
}
