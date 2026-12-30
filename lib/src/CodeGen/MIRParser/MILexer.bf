// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRParser/MILexer.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

struct MIToken
{
	public enum Kind : uint8
	{
		case Eof, Error, Newline;
		/// A single character, or "::".
		case Comma, Dot, Equal, Underscore, Colon, ColonColon, Exclaim, LParen, RParen, LBrace, RBrace, Plus, Minus, Less, Greater;
		/// A word with a meaning, in mText.
		case Keyword;
		case Identifier;
		/// "!tbaa" and the like, in mText without the exclamation mark.
		case MetadataKeyword;
		case NamedRegister, NamedVirtualRegister;
		case BlockLabel, Block;
		case StackObject, FixedStackObject;
		case NamedGlobal, Global, ExternalSymbol, MCSymbol;
		case Integer, FloatingPoint, HexLiteral, VirtualRegister, ConstantPoolItem, JumpTableIndex, NamedIRBlock, IRBlock, NamedIRValue, IRValue;
		/// Between backquotes.
		case QuotedIRValue;
		case SubRegIndex;
		case StringConstant;
	}

	public Kind mKind;
	/// The range in the source.
	public int mPos;
	public int mEnd;
	/// The part that has a meaning, for example a name without its prefix.
	public StringView mText;
	/// The digits of a number that belongs to the token.
	public StringView mNumber;

	/// At the end of an instruction.
	public bool IsNewlineOrEof => (mKind == .Newline) || (mKind == .Eof);
	public bool IsErrorOrEof => (mKind == .Error) || (mKind == .Eof);
	public bool IsRegister => (mKind == .NamedRegister) || (mKind == .Underscore) || (mKind == .NamedVirtualRegister) || (mKind == .VirtualRegister);
	public bool IsMemoryOperandFlag => (mKind == .Keyword) && ((mText == "volatile") || (mText == "non-temporal") || (mText == "dereferenceable") ||
		(mText == "invariant") || (mText == "call-entry")) || (mKind == .StringConstant);
}

/// Splits the body of a machine function into tokens.
class MILexer
{
	static HashSet<StringView> sKeywords = MakeKeywords() ~ delete _;

	static HashSet<StringView> MakeKeywords()
	{
		let result = new HashSet<StringView>();
		for (let word in "implicit implicit-def def dead killed undef internal early-clobber debug-use renamable tied-def frame-setup frame-destroy nnan ninf nsz arcp contract afn reassoc nuw nsw nusw exact nneg disjoint samesign inbounds nofpexcept unpredictable debug-location debug-instr-number dbg-instr-ref same_value offset rel_offset def_cfa_register def_cfa_offset adjust_cfa_offset escape def_cfa llvm_def_aspace_cfa remember_state restore restore_state undefined register window_save negate_ra_sign_state negate_ra_sign_state_with_pc blockaddress intrinsic target-index half bfloat float double x86_fp80 fp128 ppc_fp128 target-flags volatile non-temporal dereferenceable invariant align basealign addrspace stack got jump-table constant-pool call-entry custom lanemask liveout landing-pad inlineasm-br-indirect-target ehscope-entry ehfunclet-entry liveins successors floatpred intpred shufflemask pre-instr-symbol post-instr-symbol heap-alloc-marker pcsections cfi-type deactivation-symbol bbsections bb_id unknown-size unknown-address distinct ir-block-address-taken machine-block-address-taken call-frame-size noconvergent".Split(' '))
			result.Add(word);
		return result;
	}

	readonly StringView mSource;
	/// Behind the current token.
	public int mPos;
	public MIToken mToken;
	public String mError = new .() ~ delete _;
	public int mErrorPos;
	/// Holds names that needed unescaping.
	List<String> mTexts = new .() ~ DeleteContainerAndItems!(_);

	public this(StringView source)
	{
		mSource = source;
	}

	public StringView Source => mSource;

	char8 Peek(int offset = 0) => (mPos + offset < mSource.Length) ? mSource[mPos + offset] : '\0';
	static bool IsNewline(char8 c) => (c == '\n') || (c == '\r');
	static bool IsNameChar(char8 c) => c.IsLetterOrDigit || (c == '_') || (c == '-') || (c == '.') || (c == '$');
	static bool IsRegisterChar(char8 c) => IsNameChar(c) && (c != '.');
	static bool IsHexDigit(char8 c) => c.IsNumber || ((c.ToLower >= 'a') && (c.ToLower <= 'f'));
	bool StartsWith(StringView text) => mSource.Substring(mPos).StartsWith(text);

	/// Only the first error counts.
	public void Fail(int pos, StringView message)
	{
		if (!mError.IsEmpty)
			return;
		mError.Set(message);
		mErrorPos = pos;
	}

	void SkipSpace()
	{
		while ((Peek() == ' ') || (Peek() == '\t'))
			mPos++;
	}

	void SkipDigits()
	{
		while (Peek().IsNumber)
			mPos++;
	}

	void SkipName()
	{
		while (IsNameChar(Peek()))
			mPos++;
	}

	void End(MIToken.Kind kind, StringView text = "")
	{
		mToken.mKind = kind;
		mToken.mEnd = mPos;
		mToken.mText = text;
	}

	void EndWithError()
	{
		mPos = mSource.Length;
		End(.Error);
	}

	/// The text between quotes at the current position.
	bool LexString(out StringView text)
	{
		text = "";
		let start = ++mPos;
		bool hasEscapes = false;
		while (Peek() != '"')
		{
			if ((mPos >= mSource.Length) || IsNewline(Peek()))
			{
				Fail(mPos, "end of machine instruction reached before the closing '\"'");
				return false;
			}
			hasEscapes |= Peek() == '\\';
			mPos++;
		}
		text = mSource.Substring(start, mPos - start);
		mPos++;
		if (!hasEscapes)
			return true;
		let buffer = new String();
		mTexts.Add(buffer);
		for (int i = 0; i < text.Length; i++)
		{
			if ((text[i] == '\\') && (i + 1 < text.Length) && (text[i + 1] == '\\'))
			{
				buffer.Append('\\');
				i++;
			}
			else if ((text[i] == '\\') && (i + 2 < text.Length) && IsHexDigit(text[i + 1]) && IsHexDigit(text[i + 2]))
			{
				buffer.Append((char8)(StringExtras.DigitValue(text[i + 1]) * 16 + StringExtras.DigitValue(text[i + 2])));
				i += 2;
			}
			else
				buffer.Append(text[i]);
		}
		text = buffer;
		return true;
	}

	/// A name behind a prefix, maybe in quotes.
	void LexName(MIToken.Kind kind, int prefix)
	{
		mPos += prefix;
		if (Peek() == '"')
		{
			if (LexString(let text))
				End(kind, text);
			else
				EndWithError();
			return;
		}
		let start = mPos;
		SkipName();
		End(kind, mSource.Substring(start, mPos - start));
	}

	/// A prefix with a number, and maybe a dot with a name.
	bool LexIndex(StringView prefix, MIToken.Kind kind, bool withName = false)
	{
		if (!StartsWith(prefix) || !Peek(prefix.Length).IsNumber)
			return false;
		mPos += prefix.Length;
		let start = mPos;
		SkipDigits();
		mToken.mNumber = mSource.Substring(start, mPos - start);
		StringView name = "";
		if (withName && (Peek() == '.'))
		{
			let nameStart = ++mPos;
			SkipName();
			name = mSource.Substring(nameStart, mPos - nameStart);
		}
		End(kind, name);
		return true;
	}

	/// Puts the token at pos into mToken.
	public void Next()
	{
		SkipSpace();
		if (Peek() == ';')
		{
			while ((mPos < mSource.Length) && !IsNewline(Peek()))
				mPos++;
		}
		mToken = default;
		mToken.mPos = mPos;
		if (mPos >= mSource.Length)
		{
			End(.Eof);
			return;
		}
		if (StartsWith("/*"))
		{
			let end = mSource.IndexOf("*/", mPos);
			mPos = (end < 0) ? mSource.Length : end + 2;
			SkipSpace();
			mToken.mPos = mPos;
		}
		LexToken();
	}

	void LexToken()
	{
		let start = mPos;
		let c = Peek();
		if (StartsWith("%bb.") || StartsWith("bb."))
		{
			let isReference = c == '%';
			let prefix = isReference ? "%bb." : "bb.";
			if (!LexIndex(prefix, isReference ? .Block : .BlockLabel, true))
			{
				Fail(mPos + prefix.Length, "expected a number after '%bb.'");
				EndWithError();
			}
			return;
		}
		if (c.IsLetter || (c == '_'))
		{
			SkipName();
			let word = mSource.Substring(start, mPos - start);
			End((word == "_") ? .Underscore : sKeywords.Contains(word) ? .Keyword : .Identifier, word);
			return;
		}
		switch (c)
		{
		case '%':
			if (LexIndex("%jump-table.", .JumpTableIndex) || LexIndex("%stack.", .StackObject, true) || LexIndex("%fixed-stack.", .FixedStackObject) ||
				LexIndex("%const.", .ConstantPoolItem))
				return;
			if (StartsWith("%subreg."))
				LexName(.SubRegIndex, 8);
			else if (StartsWith("%ir-block."))
			{
				if (!LexIndex("%ir-block.", .IRBlock))
					LexName(.NamedIRBlock, 10);
			}
			else if (StartsWith("%ir."))
			{
				if (!LexIndex("%ir.", .IRValue))
					LexName(.NamedIRValue, 4);
			}
			else if (!LexIndex("%", .VirtualRegister))
			{
				mPos++;
				while (IsRegisterChar(Peek()))
					mPos++;
				if (mPos == start + 1)
				{
					mPos = start;
					break;
				}
				End(.NamedVirtualRegister, mSource.Substring(start + 1, mPos - start - 1));
			}
			return;
		case '$':
			mPos++;
			while (IsRegisterChar(Peek()))
				mPos++;
			End(.NamedRegister, mSource.Substring(start + 1, mPos - start - 1));
			return;
		case '@':
			if (!LexIndex("@", .Global))
				LexName(.NamedGlobal, 1);
			return;
		case '&':
			LexName(.ExternalSymbol, 1);
			return;
		case '<':
			if (StartsWith("<mcsymbol "))
			{
				LexSymbol();
				return;
			}
		case '"':
			LexName(.StringConstant, 0);
			return;
		case '`':
			mPos++;
			while (Peek() != '`')
			{
				if ((mPos >= mSource.Length) || IsNewline(Peek()))
				{
					Fail(mPos, "end of machine instruction reached before the closing '`'");
					EndWithError();
					return;
				}
				mPos++;
			}
			mPos++;
			End(.QuotedIRValue, mSource.Substring(start + 1, mPos - start - 2));
			return;
		case '!':
			mPos++;
			if (Peek().IsNumber || !IsNameChar(Peek()))
			{
				End(.Exclaim);
				return;
			}
			SkipName();
			let word = mSource.Substring(start + 1, mPos - start - 1);
			switch (word)
			{
			case "tbaa", "alias.scope", "noalias", "range", "DIExpression", "DILocation", "noalias.addrspace": End(.MetadataKeyword, word);
			default:
				Fail(start, scope $"use of unknown metadata keyword '!{word}'");
				EndWithError();
			}
			return;
		case '\n', '\r':
			mPos++;
			End(.Newline);
			return;
		default:
		}
		if (c.IsNumber || ((c == '-') && Peek(1).IsNumber))
		{
			LexNumber();
			return;
		}
		mPos++;
		switch (c)
		{
		case ',': End(.Comma);
		case '.': End(.Dot);
		case '=': End(.Equal);
		case ':':
			let isDouble = Peek() == ':';
			mPos += isDouble ? 1 : 0;
			End(isDouble ? .ColonColon : .Colon);
		case '(': End(.LParen);
		case ')': End(.RParen);
		case '{': End(.LBrace);
		case '}': End(.RBrace);
		case '+': End(.Plus);
		case '-': End(.Minus);
		case '<': End(.Less);
		case '>': End(.Greater);
		default:
			Fail(start, scope $"unexpected character '{c}'");
			EndWithError();
		}
	}

	void LexSymbol()
	{
		mPos += 10;
		StringView name;
		if (Peek() == '"')
		{
			if (!LexString(out name))
			{
				EndWithError();
				return;
			}
		}
		else
		{
			let start = mPos;
			SkipName();
			name = mSource.Substring(start, mPos - start);
		}
		if (Peek() != '>')
		{
			Fail(mPos, "expected the '<mcsymbol ...' to be closed by a '>'");
			EndWithError();
			return;
		}
		mPos++;
		End(.MCSymbol, name);
	}

	void LexNumber()
	{
		let start = mPos;
		if ((Peek() == '0') && ((Peek(1) == 'x') || (Peek(1) == 'X')))
		{
			let kind = Peek(2);
			let isFloat = (kind == 'H') || (kind == 'K') || (kind == 'L') || (kind == 'M') || (kind == 'R');
			let prefix = isFloat ? 3 : 2;
			if (IsHexDigit(Peek(prefix)))
			{
				mPos += prefix;
				while (IsHexDigit(Peek()))
					mPos++;
				End(isFloat ? .FloatingPoint : .HexLiteral, mSource.Substring(start, mPos - start));
				return;
			}
		}
		mPos++;
		SkipDigits();
		if (Peek() != '.')
		{
			mToken.mNumber = mSource.Substring(start, mPos - start);
			End(.Integer, mToken.mNumber);
			return;
		}
		mPos++;
		SkipDigits();
		if ((Peek().ToLower == 'e') && (Peek(1).IsNumber || (((Peek(1) == '-') || (Peek(1) == '+')) && Peek(2).IsNumber)))
		{
			mPos += 2;
			SkipDigits();
		}
		End(.FloatingPoint, mSource.Substring(start, mPos - start));
	}
}
