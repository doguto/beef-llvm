// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/AsmParser/LLLexer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.AsmParser;

enum TokenKind
{
	Eof,
	Error,
	/// Punctuation; the character is in mChar.
	Punct,
	/// ... on its own.
	Ellipsis,
	/// Any bare word that is not an integer type. Its text is in mText.
	Keyword,
	/// iN; the width is in mUInt.
	IntType,
	/// name: and 12:
	LabelStr,
	LabelId,
	/// @name, @12, %name, %12, $name, !name, #12 and ^12.
	GlobalVar,
	GlobalId,
	LocalVar,
	LocalId,
	ComdatVar,
	MetadataVar,
	AttrGroupId,
	SummaryId,
	String,
	Integer,
	Float
}

struct Token
{
	public TokenKind mKind;
	public char8 mChar;
	/// Offset into the source.
	public int mPos;
	public StringView mText;
	public uint64 mUInt;
	/// Integers are as wide as their value needs.
	public APInt mInt;
	public bool mSigned;
	public APFloat mFloat;
}

/// Splits IR text into tokens.
class LLLexer
{
	StringView mSource;
	int mPos;
	/// Set inside constructs such as memory(argmem: read), where a word before a colon is not a label.
	public bool mIgnoreColon;
	public Token mToken;
	/// Describes the first malformed token.
	public String mError = new .() ~ delete _;
	/// Holds names that needed unescaping.
	List<String> mTexts = new .() ~ DeleteContainerAndItems!(_);

	public this(StringView source)
	{
		mSource = source;
	}

	char8 Peek(int offset = 0) => (mPos + offset < mSource.Length) ? mSource[mPos + offset] : '\0';

	static bool IsLabelChar(char8 c) => c.IsLetterOrDigit || (c == '-') || (c == '$') || (c == '.') || (c == '_');
	static bool IsHexDigit(char8 c)
	{
		let digit = StringExtras.DigitValue(c);
		return (digit >= 0) && (digit < 16);
	}

	void Fail(StringView message)
	{
		mToken.mKind = .Error;
		if (mError.IsEmpty)
			mError.Set(message);
	}

	/// Continues from an earlier token of this source.
	public void Rewind(Token token)
	{
		mPos = token.mPos;
		Next();
	}

	/// Moves to the end, so that every following token is Eof.
	public void Stop()
	{
		mPos = mSource.Length;
		mToken = default;
	}

	public void Next()
	{
		let isTerminated = SkipSpace();
		mToken = default;
		mToken.mPos = mPos;
		if (!isTerminated)
			Fail("unterminated comment");
		if (mPos >= mSource.Length)
			return;
		let c = mSource[mPos];
		switch (c)
		{
		case '@': LexVariable(.GlobalVar, .GlobalId);
		case '%': LexVariable(.LocalVar, .LocalId);
		case '$':
			if (LexLabelTail(mPos))
				return;
			LexVariable(.ComdatVar, .Error);
		case '"':
			mPos++;
			if (!LexQuoted())
				return;
			mToken.mKind = .String;
			if (Peek() == ':')
			{
				mPos++;
				mToken.mKind = .LabelStr;
				CheckName();
			}
		case '!':
			mPos++;
			let first = Peek();
			if (!first.IsLetter && (first != '-') && (first != '$') && (first != '.') && (first != '_') && (first != '\\'))
			{
				mToken.mKind = .Punct;
				mToken.mChar = '!';
				return;
			}
			let start = mPos;
			while (IsLabelChar(Peek()) || (Peek() == '\\'))
				mPos++;
			mToken.mKind = .MetadataVar;
			mToken.mText = Unescape(mSource.Substring(start, mPos - start));
		case '#', '^':
			mPos++;
			if (Peek().IsDigit)
			{
				LexId((c == '#') ? .AttrGroupId : .SummaryId);
				return;
			}
			if (c == '^')
			{
				Fail("expected a summary number after '^'");
				return;
			}
			mToken.mKind = .Punct;
			mToken.mChar = '#';
		case '=', '[', ']', '{', '}', '<', '>', '(', ')', ',', '*', '|', ':', '/':
			mPos++;
			mToken.mKind = .Punct;
			mToken.mChar = c;
		case '.':
			if (LexLabelTail(mPos))
				return;
			if ((Peek(1) == '.') && (Peek(2) == '.'))
			{
				mPos += 3;
				mToken.mKind = .Ellipsis;
				return;
			}
			mPos++;
			Fail("unexpected '.'");
		case '+', '-':
			LexNumber();
		default:
			if (c.IsDigit)
				LexNumber();
			else if (c.IsLetter || (c == '_'))
				LexWord();
			else
			{
				mPos++;
				Fail("unexpected character");
			}
		}
	}

	/// False for an unterminated comment.
	bool SkipSpace()
	{
		while (mPos < mSource.Length)
		{
			let c = mSource[mPos];
			if (c.IsWhiteSpace || (c == '\0'))
				mPos++;
			else if (c == ';')
			{
				while ((mPos < mSource.Length) && (mSource[mPos] != '\n'))
					mPos++;
			}
			else if ((c == '/') && (Peek(1) == '*'))
			{
				let end = mSource.IndexOf("*/", mPos + 2);
				if (end < 0)
				{
					mPos = mSource.Length;
					return false;
				}
				mPos = end + 2;
			}
			else
				break;
		}
		return true;
	}

	/// Lexes a label starting at mPos if label characters from 'from' on run up to a colon.
	bool LexLabelTail(int from)
	{
		int end = from;
		while ((end < mSource.Length) && IsLabelChar(mSource[end]))
			end++;
		if ((end >= mSource.Length) || (mSource[end] != ':'))
			return false;
		mToken.mKind = .LabelStr;
		mToken.mText = mSource.Substring(mPos, end - mPos);
		mPos = end + 1;
		return true;
	}

	/// Turns \\ and \XX into the bytes they stand for.
	StringView Unescape(StringView text)
	{
		if (!text.Contains('\\'))
			return text;
		let result = new String();
		mTexts.Add(result);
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
					result.Append((char8)(StringExtras.DigitValue(text[i + 1]) * 16 + StringExtras.DigitValue(text[i + 2])));
					i += 2;
					continue;
				}
			}
			result.Append(text[i]);
		}
		return result;
	}

	/// Reads up to the closing quote; the opening one is behind mPos.
	bool LexQuoted()
	{
		let start = mPos;
		let end = mSource.IndexOf('"', mPos);
		if (end < 0)
		{
			mPos = mSource.Length;
			Fail("end of file in string constant");
			return false;
		}
		mPos = end + 1;
		mToken.mText = Unescape(mSource.Substring(start, end - start));
		return true;
	}

	void CheckName()
	{
		if (mToken.mText.Contains('\0'))
			Fail("NUL character is not allowed in names");
	}

	void LexVariable(TokenKind named, TokenKind numbered)
	{
		mPos++;
		let c = Peek();
		if (c == '"')
		{
			mPos++;
			if (!LexQuoted())
				return;
			mToken.mKind = named;
			CheckName();
		}
		else if (IsLabelChar(c) && !c.IsDigit)
		{
			let start = mPos;
			while (IsLabelChar(Peek()))
				mPos++;
			mToken.mKind = named;
			mToken.mText = mSource.Substring(start, mPos - start);
		}
		else if (c.IsDigit && (numbered != .Error))
			LexId(numbered);
		else
			Fail("expected a name or number");
	}

	void LexId(TokenKind kind)
	{
		uint64 value = 0;
		mToken.mKind = kind;
		while (Peek().IsDigit)
		{
			value = value * 10 + (uint64)(Peek() - '0');
			mPos++;
			if (value > uint32.MaxValue)
			{
				Fail("invalid value number (too large)");
				return;
			}
		}
		mToken.mUInt = value;
	}

	void LexWord()
	{
		let start = mPos;
		if (!mIgnoreColon && LexLabelTail(mPos))
			return;
		if (Peek() == 'i')
		{
			int end = mPos + 1;
			uint64 width = 0;
			while ((end < mSource.Length) && mSource[end].IsDigit)
				width = Math.Min(width * 10 + (uint64)(mSource[end++] - '0'), uint32.MaxValue);
			if (end > mPos + 1)
			{
				mPos = end;
				mToken.mKind = .IntType;
				mToken.mUInt = width;
				if ((width == 0) || (width > IR.Context.cMaxIntWidth))
					Fail("bitwidth for integer type out of range");
				return;
			}
		}
		if (((Peek() == 'u') || (Peek() == 's')) && (Peek(1) == '0') && (Peek(2) == 'x') && IsHexDigit(Peek(3)))
		{
			mToken.mSigned = Peek() == 's';
			mPos += 3;
			let digits = mPos;
			while (IsHexDigit(Peek()))
				mPos++;
			let text = mSource.Substring(digits, mPos - digits);
			let width = text.Length * 4;
			let value = APInt.Parse(width, text, 16).Value;
			mToken.mKind = .Integer;
			mToken.mInt = value.Trunc(Math.Max(mToken.mSigned ? value.SignificantBits : value.ActiveBits, 1));
			return;
		}
		if ((Peek() == 'c') && (Peek(1) == 'c') && Peek(2).IsDigit)
			mPos += 2;
		else
		{
			while (Peek().IsLetterOrDigit || (Peek() == '_'))
				mPos++;
		}
		mToken.mKind = .Keyword;
		mToken.mText = mSource.Substring(start, mPos - start);
	}

	void LexNumber()
	{
		let start = mPos;
		let sign = Peek();
		if (!sign.IsDigit)
		{
			if (!Peek(1).IsDigit)
			{
				if ((sign == '-') && LexLabelTail(mPos))
					return;
				mPos++;
				Fail("expected a number after the sign");
				return;
			}
			mPos++;
		}
		while (Peek().IsDigit)
			mPos++;
		if (sign.IsDigit && !mIgnoreColon && (Peek() == ':'))
		{
			let end = mPos + 1;
			mPos = start;
			LexId(.LabelId);
			mPos = end;
			return;
		}
		if ((sign != '+') && (IsLabelChar(Peek()) || (Peek() == ':')) && !mIgnoreColon)
		{
			let digitsEnd = mPos;
			mPos = start;
			if (LexLabelTail(digitsEnd))
				return;
			mPos = digitsEnd;
		}
		if (Peek() != '.')
		{
			if ((sign == '0') && (mPos == start + 1) && (Peek() == 'x'))
			{
				LexHexFloat();
				return;
			}
			let digits = mSource.Substring(sign.IsDigit ? start : start + 1, mPos - start - (sign.IsDigit ? 0 : 1));
			if (sign == '+')
			{
				Fail("expected a floating-point number after '+'");
				return;
			}
			// Four bits per digit always suffice, plus one for the sign.
			let value = APInt.Parse(digits.Length * 4 + 1, digits).Value;
			mToken.mKind = .Integer;
			mToken.mSigned = sign == '-';
			let signedValue = mToken.mSigned ? -value : value;
			mToken.mInt = signedValue.Trunc(Math.Max(mToken.mSigned ? signedValue.SignificantBits : value.ActiveBits, 1));
			return;
		}
		mPos++;
		while (Peek().IsDigit)
			mPos++;
		if ((Peek() == 'e') || (Peek() == 'E'))
		{
			let hasSign = (Peek(1) == '-') || (Peek(1) == '+');
			if (Peek(hasSign ? 2 : 1).IsDigit)
			{
				mPos += hasSign ? 2 : 1;
				while (Peek().IsDigit)
					mPos++;
			}
		}
		var text = mSource.Substring(start, mPos - start);
		if (sign == '+')
			text.RemoveFromStart(1);
		if (APFloat.Parse(.Double, text) case .Ok(let value))
		{
			mToken.mKind = .Float;
			mToken.mFloat = value;
		}
		else
			Fail("malformed floating-point constant");
	}

	/// 0x... with an optional format letter: K x86_fp80, L fp128, M ppc_fp128, H half, R bfloat.
	void LexHexFloat()
	{
		mPos++;
		FloatKind kind = .Double;
		switch (Peek())
		{
		case 'K': kind = .X87Extended;
		case 'L': kind = .Quad;
		case 'M': kind = .PPCDoubleDouble;
		case 'H': kind = .Half;
		case 'R': kind = .BFloat;
		default: mPos--;
		}
		mPos++;
		let start = mPos;
		while (IsHexDigit(Peek()))
			mPos++;
		let digits = mSource.Substring(start, mPos - start);
		if (digits.IsEmpty)
		{
			Fail("expected hexadecimal digits");
			return;
		}
		let width = kind.SizeInBits;
		APInt bits;
		if (width == 128)
		{
			// Written with the low half first; short constants only have the high half.
			let split = (digits.Length >= 16) ? 16 : 0;
			let low = (split > 0) ? APInt.Parse(64, digits.Substring(0, split), 16) : Result<APInt>.Ok(.Zero(64));
			let high = (digits.Length > split) ? APInt.Parse(64, digits.Substring(split), 16) : Result<APInt>.Ok(.Zero(64));
			if ((low case .Err) || (high case .Err))
			{
				Fail("constant bigger than 128 bits detected");
				return;
			}
			bits = high.Value.Concat(low.Value);
		}
		else
		{
			if (APInt.Parse(width, digits, 16) case .Ok(let parsed))
				bits = parsed;
			else
			{
				Fail("hexadecimal constant is too large for its type");
				return;
			}
		}
		mToken.mKind = .Float;
		mToken.mFloat = .(kind, bits);
	}
}
