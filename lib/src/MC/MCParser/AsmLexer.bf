// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCParser/AsmLexer.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

struct AsmToken
{
	public enum Kind : uint8
	{
		case Eof, Error, Identifier, String, Integer, BigNum, Real, Comment, HashDirective, EndOfStatement, Colon, Space, Plus, Minus, Tilde, Slash,
			BackSlash, LParen, RParen, LBrac, RBrac, LCurly, RCurly, Question, Star, Dot, Comma, Dollar, Equal, EqualEqual, Pipe, PipePipe, Caret,
			Amp, AmpAmp, Exclaim, ExclaimEqual, Percent, Hash, Less, LessEqual, LessLess, LessGreater, Greater, GreaterEqual, GreaterGreater, At,
			MinusGreater;
	}

	public Kind mKind;
	/// The token as it is in the source, whose memory it refers to.
	public StringView mText;
	/// Of Integer and BigNum.
	public uint64 mValue;
	/// The upper half of BigNum.
	public uint64 mHighValue;

	public this(Kind kind, StringView text, uint64 value = 0, uint64 highValue = 0)
	{
		mKind = kind;
		mText = text;
		mValue = value;
		mHighValue = highValue;
	}

	public int64 IntValue => (.)mValue;
	/// Text of a string without the quotes.
	public StringView StringContents => mText.Substring(1, mText.Length - 2);
	/// Name of an identifier or a string that stands for one.
	public StringView Identifier => (mKind == .String) ? StringContents : mText;
	/// Location in the source.
	public char8* Loc => mText.Ptr;
	public char8* EndLoc => mText.Ptr + mText.Length;
}

/// Splits assembly source in GNU syntax with '#' comments into tokens. Tokens refer to the source, which has to end with a zero byte.
class AsmLexer
{
	char8* mPos;
	char8* mEnd;
	char8* mTokenStart;
	bool mIsAtStartOfLine = true;
	bool mIsAtStartOfStatement = true;
	bool mIsPeeking;
	bool mEndStatementAtEof = true;
	/// The first is the current one.
	List<AsmToken> mTokens = new .() ~ delete _;

	public bool mSkipSpace = true;
	public bool mAllowAtInIdentifier = true;
	/// Whether numbers can end with their base: 10h, 17o, 101b
	public bool mLexMasmIntegers;
	public bool mJustConsumedEOL;
	/// Describes the last malformed token.
	public String mError = new .() ~ delete _;
	public char8* mErrorLoc;

	public this()
	{
		mTokens.Add(.(.Space, default));
	}

	/// Continues at position, which is inside of source.
	public void SetBuffer(StringView source, char8* position, bool endStatementAtEof = true)
	{
		mPos = position;
		mEnd = source.Ptr + source.Length;
		mTokenStart = null;
		mEndStatementAtEof = endStatementAtEof;
	}

	public AsmToken Token => mTokens[0];
	public AsmToken.Kind Kind => mTokens[0].mKind;
	public bool Is(AsmToken.Kind kind) => mTokens[0].mKind == kind;
	public char8* Loc => mTokens[0].Loc;

	/// Moves on to the next token.
	public AsmToken Lex()
	{
		mJustConsumedEOL = Is(.EndOfStatement);
		mTokens.RemoveAt(0);
		if (mTokens.IsEmpty)
		{
			// LexToken may put back the tokens that follow the one it returns.
			let token = LexToken();
			mTokens.Insert(0, token);
		}
		return mTokens[0];
	}

	/// Makes token the current one, before those that are already there.
	public void UnLex(AsmToken token) => mTokens.Insert(0, token);

	/// Reads the tokens after the current one without consuming them. Returns how many there are.
	public int PeekTokens(Span<AsmToken> tokens, bool skipSpace = true)
	{
		let tokenStart = mTokenStart;
		let pos = mPos;
		let isAtStartOfLine = mIsAtStartOfLine;
		let isAtStartOfStatement = mIsAtStartOfStatement;
		let oldSkipSpace = mSkipSpace;
		let isPeeking = mIsPeeking;
		let error = scope String(mError);
		let errorLoc = mErrorLoc;
		mSkipSpace = skipSpace;
		mIsPeeking = true;

		int count = 0;
		while (count < tokens.Length)
		{
			tokens[count] = LexToken();
			if (tokens[count++].mKind == .Eof)
				break;
		}

		mTokenStart = tokenStart;
		mPos = pos;
		mIsAtStartOfLine = isAtStartOfLine;
		mIsAtStartOfStatement = isAtStartOfStatement;
		mSkipSpace = oldSkipSpace;
		mIsPeeking = isPeeking;
		mError.Set(error);
		mErrorLoc = errorLoc;
		return count;
	}

	StringView TokenText => .(mTokenStart, mPos - mTokenStart);

	AsmToken ReturnError(char8* location, StringView message)
	{
		mErrorLoc = location;
		mError.Set(message);
		return .(.Error, .(location, mPos - location));
	}

	static bool IsDigit(char8 c) => (c >= '0') && (c <= '9');
	static bool IsHexDigit(char8 c)
	{
		let digit = StringExtras.DigitValue(c);
		return (digit >= 0) && (digit < 16);
	}

	bool IsIdentifierChar(char8 c) => IsDigit(c) || ((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (c == '_') || (c == '$') || (c == '.') ||
		(c == '?') || (mAllowAtInIdentifier && (c == '@'));

	AsmToken LexFloatLiteral()
	{
		while (IsDigit(*mPos))
			mPos++;
		if ((*mPos == '-') || (*mPos == '+'))
			return ReturnError(mPos, "invalid sign in float literal");
		if ((*mPos == 'e') || (*mPos == 'E'))
		{
			mPos++;
			if ((*mPos == '-') || (*mPos == '+'))
				mPos++;
			while (IsDigit(*mPos))
				mPos++;
		}
		return .(.Real, TokenText);
	}

	AsmToken LexHexFloatLiteral(bool noIntDigits)
	{
		const String cInvalid = "invalid hexadecimal floating-point constant: ";
		var noFracDigits = true;
		if (*mPos == '.')
		{
			let start = ++mPos;
			while (IsHexDigit(*mPos))
				mPos++;
			noFracDigits = mPos == start;
		}
		if (noIntDigits && noFracDigits)
			return ReturnError(mTokenStart, scope $"{cInvalid}expected at least one significand digit");
		if ((*mPos != 'p') && (*mPos != 'P'))
			return ReturnError(mTokenStart, scope $"{cInvalid}expected exponent part 'p'");
		mPos++;
		if ((*mPos == '+') || (*mPos == '-'))
			mPos++;
		let start = mPos;
		while (IsDigit(*mPos))
			mPos++;
		if (mPos == start)
			return ReturnError(mTokenStart, scope $"{cInvalid}expected at least one exponent digit");
		return .(.Real, TokenText);
	}

	AsmToken LexIdentifier()
	{
		// Floats such as .5
		if ((mPos[-1] == '.') && IsDigit(*mPos))
		{
			while (IsDigit(*mPos))
				mPos++;
			if (!IsIdentifierChar(*mPos) || (*mPos == 'e') || (*mPos == 'E'))
				return LexFloatLiteral();
		}
		while (IsIdentifierChar(*mPos))
			mPos++;
		if ((mPos == mTokenStart + 1) && (*mTokenStart == '.'))
			return .(.Dot, TokenText);
		return .(.Identifier, TokenText);
	}

	AsmToken LexSlash()
	{
		switch (*mPos)
		{
		case '*':
			mIsAtStartOfStatement = false;
		case '/':
			mPos++;
			return LexLineComment();
		default:
			mIsAtStartOfStatement = false;
			return .(.Slash, TokenText);
		}
		mPos++;
		while (mPos != mEnd)
		{
			if ((*(mPos++) == '*') && (*mPos == '/'))
			{
				mPos++;
				return .(.Comment, TokenText);
			}
		}
		return ReturnError(mTokenStart, "unterminated comment");
	}

	AsmToken LexLineComment()
	{
		while ((mPos != mEnd) && (*mPos != '\n') && (*mPos != '\r'))
			mPos++;
		let isTerminated = mPos != mEnd;
		if (isTerminated)
		{
			if ((*(mPos++) == '\r') && (*mPos == '\n'))
				mPos++;
		}
		mIsAtStartOfLine = true;
		// Only a comment that has the line for itself keeps the line end.
		let hasLineEnd = mIsAtStartOfStatement;
		mIsAtStartOfStatement = true;
		let text = TokenText;
		return .(.EndOfStatement, (hasLineEnd || !isTerminated) ? text : text.Substring(0, text.Length - 1));
	}

	void SkipIgnoredIntegerSuffix()
	{
		if ((*mPos == 'U') || (*mPos == 'u'))
			mPos++;
		for (int i < 2)
		{
			if ((*mPos == 'L') || (*mPos == 'l'))
				mPos++;
		}
	}

	/// The number digits is in, which was found to start with a digit.
	AsmToken LexInteger(StringView digits, int radix, StringView radixName)
	{
		uint64 low = 0;
		uint64 high = 0;
		for (let c in digits.RawChars)
		{
			let digit = StringExtras.DigitValue(c);
			if ((digit < 0) || (digit >= radix))
				return ReturnError(mTokenStart, scope $"invalid {radixName} number");
			// 128 bit multiplication by the radix.
			let part0 = (low & 0xFFFFFFFF) * (.)radix + (.)digit;
			let part1 = (low >> 32) * (.)radix + (part0 >> 32);
			let part2 = (high & 0xFFFFFFFF) * (.)radix + (part1 >> 32);
			let part3 = (high >> 32) * (.)radix + (part2 >> 32);
			if ((part3 >> 32) != 0)
				return ReturnError(mTokenStart, scope $"{radixName} number needs more than 128 bits");
			low = (part1 << 32) | (part0 & 0xFFFFFFFF);
			high = (part3 << 32) | (part2 & 0xFFFFFFFF);
		}
		let text = TokenText;
		SkipIgnoredIntegerSuffix();
		return .((high == 0) ? .Integer : .BigNum, text, low, high);
	}

	/// Reads a number that ends with its base. Returns false if there is none.
	bool LexMasmInteger(out AsmToken token)
	{
		token = default;
		let start = mPos - 1;
		var position = start;
		char8* firstNonBinary = null;
		char8* firstNonDecimal = null;
		while (IsHexDigit(*position))
		{
			if ((firstNonDecimal == null) && !IsDigit(*position))
				firstNonDecimal = position;
			if ((firstNonBinary == null) && (*position != '0') && (*position != '1'))
				firstNonBinary = position;
			position++;
		}
		if (*position == '.')
		{
			mPos = position + 1;
			token = LexFloatLiteral();
			return true;
		}
		var length = position - start;
		int radix;
		StringView name;
		mPos = position + 1;
		switch (*position)
		{
		case 'h', 'H': (radix, name) = (16, "hexadecimal");
		case 't', 'T': (radix, name) = (10, "decimal");
		case 'o', 'O', 'q', 'Q': (radix, name) = (8, "octal");
		case 'y', 'Y': (radix, name) = (2, "binary");
		default:
			mPos = position;
			length--;
			if ((firstNonDecimal == position - 1) && (*firstNonDecimal == 'd' || *firstNonDecimal == 'D'))
				(radix, name) = (10, "decimal");
			else if ((firstNonBinary == position - 1) && (*firstNonBinary == 'b' || *firstNonBinary == 'B'))
				(radix, name) = (2, "binary");
			else
			{
				mPos = start + 1;
				return false;
			}
		}
		token = LexInteger(.(start, length), radix, name);
		return true;
	}

	/// Decimal: [1-9][0-9]*, binary: 0b[01]+, hexadecimal: 0x[0-9a-fA-F]+, octal: 0[0-7]*
	AsmToken LexDigit()
	{
		if (mLexMasmIntegers && LexMasmInteger(let token))
			return token;
		if ((mPos[-1] != '0') || (*mPos == '.'))
		{
			while (IsDigit(*mPos))
				mPos++;
			if ((*mPos == '.') || (*mPos == 'e') || (*mPos == 'E'))
			{
				if (*mPos == '.')
					mPos++;
				return LexFloatLiteral();
			}
			return LexInteger(TokenText, 10, "decimal");
		}
		if (((*mPos == 'b') || (*mPos == 'B')) && !mLexMasmIntegers)
		{
			// "0b" without digits is a reference to a label "0:".
			if (!IsDigit(mPos[1]))
				return .(.Integer, TokenText);
			let start = ++mPos;
			while ((*mPos == '0') || (*mPos == '1'))
				mPos++;
			if (mPos == start)
				return ReturnError(mTokenStart, "invalid binary number");
			return LexInteger(.(start, mPos - start), 2, "binary");
		}
		if ((*mPos == 'x') || (*mPos == 'X'))
		{
			let start = ++mPos;
			while (IsHexDigit(*mPos))
				mPos++;
			if ((*mPos == '.') || (*mPos == 'p') || (*mPos == 'P'))
				return LexHexFloatLiteral(mPos == start);
			if (mPos == start)
				return ReturnError(mPos - 2, "invalid hexadecimal number");
			let digits = StringView(start, mPos - start);
			if (mLexMasmIntegers && ((*mPos == 'h') || (*mPos == 'H')))
				mPos++;
			return LexInteger(digits, 16, "hexadecimal");
		}
		while (IsDigit(*mPos))
			mPos++;
		return LexInteger(TokenText, 8, "octal");
	}

	/// Integers written as characters.
	AsmToken LexSingleQuote()
	{
		if ((mPos != mEnd) && (*mPos == '\\'))
			mPos++;
		if (mPos == mEnd)
			return ReturnError(mTokenStart, "unterminated single quote");
		mPos++;
		if ((mPos == mEnd) || (*mPos != '\''))
			return ReturnError(mTokenStart, "single quote way too long");
		mPos++;
		var c = mPos[-2];
		if ((mTokenStart[1] == '\\') && (mPos - mTokenStart == 4))
		{
			switch (c)
			{
			case 't': c = '\t';
			case 'n': c = '\n';
			case 'b': c = '\b';
			case 'f': c = '\f';
			case 'r': c = '\r';
			}
		}
		return .(.Integer, TokenText, (uint64)(int64)(int8)c);
	}

	AsmToken LexQuote()
	{
		while ((mPos != mEnd) && (*mPos != '"'))
		{
			if (*mPos == '\\')
				mPos++;
			if (mPos == mEnd)
				break;
			mPos++;
		}
		if (mPos == mEnd)
			return ReturnError(mTokenStart, "unterminated string constant");
		mPos++;
		return .(.String, TokenText);
	}

	AsmToken LexToken()
	{
		mTokenStart = mPos;
		if (mPos == mEnd)
		{
			if (!mIsAtStartOfStatement && mEndStatementAtEof)
			{
				mIsAtStartOfLine = true;
				mIsAtStartOfStatement = true;
				return .(.EndOfStatement, TokenText);
			}
			mIsAtStartOfLine = mEndStatementAtEof;
			mIsAtStartOfStatement = mEndStatementAtEof;
			return .(.Eof, TokenText);
		}
		let c = *(mPos++);

		if (c == '#')
		{
			// Line markers of the preprocessor: # 1 "file"
			if (!mIsPeeking && mIsAtStartOfStatement)
			{
				AsmToken[2] tokens = ?;
				let count = PeekTokens(.(&tokens, 2));
				if (mIsAtStartOfLine && (count == 2) && (tokens[0].mKind == .Integer) && (tokens[1].mKind == .String))
				{
					while ((mPos != mEnd) && (*mPos != '\n') && (*mPos != '\r'))
						mPos++;
					let text = TokenText;
					UnLex(tokens[1]);
					UnLex(tokens[0]);
					return .(.HashDirective, text);
				}
			}
			return LexLineComment();
		}
		if (c == ';')
		{
			mIsAtStartOfLine = true;
			mIsAtStartOfStatement = true;
			return .(.EndOfStatement, TokenText);
		}

		mIsAtStartOfLine = false;
		let isAtStartOfStatement = mIsAtStartOfStatement;
		mIsAtStartOfStatement = false;

		mixin Two(char8 next, AsmToken.Kind kind)
		{
			if (*mPos == next)
			{
				mPos++;
				return .(kind, TokenText);
			}
		}

		switch (c)
		{
		case '\0', ' ', '\t':
			mIsAtStartOfStatement = isAtStartOfStatement;
			while ((*mPos == ' ') || (*mPos == '\t'))
				mPos++;
			return mSkipSpace ? LexToken() : .(.Space, TokenText);
		case '\r', '\n':
			mIsAtStartOfLine = true;
			mIsAtStartOfStatement = true;
			if ((c == '\r') && (*mPos == '\n'))
				mPos++;
			return .(.EndOfStatement, TokenText);
		case ':': return .(.Colon, TokenText);
		case '+': return .(.Plus, TokenText);
		case '~': return .(.Tilde, TokenText);
		case '(': return .(.LParen, TokenText);
		case ')': return .(.RParen, TokenText);
		case '[': return .(.LBrac, TokenText);
		case ']': return .(.RBrac, TokenText);
		case '{': return .(.LCurly, TokenText);
		case '}': return .(.RCurly, TokenText);
		case '*': return .(.Star, TokenText);
		case ',': return .(.Comma, TokenText);
		case '$': return .(.Dollar, TokenText);
		case '@': return .(.At, TokenText);
		case '?': return .(.Question, TokenText);
		case '\\': return .(.BackSlash, TokenText);
		case '^': return .(.Caret, TokenText);
		case '%': return .(.Percent, TokenText);
		case '=':
			Two!('=', AsmToken.Kind.EqualEqual);
			return .(.Equal, TokenText);
		case '-':
			Two!('>', AsmToken.Kind.MinusGreater);
			return .(.Minus, TokenText);
		case '|':
			Two!('|', AsmToken.Kind.PipePipe);
			return .(.Pipe, TokenText);
		case '&':
			Two!('&', AsmToken.Kind.AmpAmp);
			return .(.Amp, TokenText);
		case '!':
			Two!('=', AsmToken.Kind.ExclaimEqual);
			return .(.Exclaim, TokenText);
		case '<':
			Two!('<', AsmToken.Kind.LessLess);
			Two!('=', AsmToken.Kind.LessEqual);
			Two!('>', AsmToken.Kind.LessGreater);
			return .(.Less, TokenText);
		case '>':
			Two!('>', AsmToken.Kind.GreaterGreater);
			Two!('=', AsmToken.Kind.GreaterEqual);
			return .(.Greater, TokenText);
		case '/':
			mIsAtStartOfStatement = isAtStartOfStatement;
			return LexSlash();
		case '\'': return LexSingleQuote();
		case '"': return LexQuote();
		default:
			if (IsDigit(c))
				return LexDigit();
			if (((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (c == '_') || (c == '.'))
				return LexIdentifier();
			return ReturnError(mTokenStart, "invalid character in input");
		}
	}
}
