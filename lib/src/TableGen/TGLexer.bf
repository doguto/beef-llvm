// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TGLexer.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

enum TokKind
{
	case Eof, Error;

	case Minus, Plus, LSquare, RSquare, LBrace, RBrace, LParen, RParen, Less, Greater, Colon, Semi, Comma, Dot, Equal, Question,
		Paste, DotDotDot;

	case TrueVal, FalseVal, IntVal,
		/// A binary constant, whose size is its number of digits.
		BinaryIntVal;

	/// Preprocessing directives, which the lexer does not return.
	case Ifdef, Ifndef, Else, Endif, Define;

	case Bit, Bits, Code, Dag, ElseKW, Field, In, Include, Int, List, String, Then;

	/// The first tokens of statements.
	case Assert, Class, Def, Defm, Defset, Deftype, Defvar, Dump, Foreach, If, Let, MultiClass;

	case XConcat, XAdd, XSub, XMul, XDiv, XNot, XLog2, XAnd, XOr, XXor, XSra, XSrl, XShl, XListConcat, XListFlatten, XListSplat,
		XStrConcat, XInterleave, XSubstr, XFind, XMatch, XCast, XSubst, XForEach, XFilter, XFoldl, XHead, XTail, XSize, XEmpty,
		XInitialized, XInstances, XIf, XCond, XEq, XIsA, XDag, XNe, XLe, XLt, XGe, XGt, XSetDagOp, XGetDagOp, XSetDagOpName,
		XGetDagOpName, XExists, XListRemove, XToLower, XToUpper, XRange, XGetDagArg, XGetDagName, XSetDagArg, XSetDagName, XRepr;

	case Id, StrVal, VarName, CodeFragment;

	public bool IsBangOperator => (this >= .XConcat) && (this <= .XRepr);
	public bool IsObjectStart => (this >= .Assert) && (this <= .MultiClass);
}

class TGLexer
{
	struct Conditional
	{
		/// .Ifdef or .Else.
		public TokKind mKind;
		public bool mIsDefined;
		public char8* mPos;
	}

	/// Stands for the end of the last file. NextChar returns a space for a NUL in the text.
	const char8 cEof = '\0';
	const (TokKind kind, StringView word)[5] cDirectives = .((.Ifdef, "ifdef"), (.Ifndef, "ifndef"), (.Else, "else"),
		(.Endif, "endif"), (.Define, "define"));

	Diagnostics mDiag;
	SourceMgr.Buffer mBuffer;
	char8* mPtr;
	char8* mTokStart;
	/// The kind of the current token.
	public TokKind mCode;
	/// The text of an identifier, string, variable name or code fragment.
	public String mStrVal = new .() ~ delete _;
	public int64 mIntVal;

	HashSet<String> mMacros = new .() ~ DeleteContainerAndItems!(_);
	/// The open conditionals of every open file. They have to end in the file where they start.
	List<List<Conditional>> mConditionals = new .() ~ DeleteContainerAndItems!(_);

	public this(Diagnostics diag, Span<String> macros)
	{
		mDiag = diag;
		mBuffer = diag.mSourceMgr.MainBuffer;
		mPtr = mBuffer.Start;
		mConditionals.Add(new .());
		for (let name in macros)
		{
			if ((name.IsEmpty) || (MacroNameEnd(name) != name.Length))
				diag.Fatal(scope $"invalid macro name `{name}` specified on command line");
			AddMacro(name);
		}
	}

	bool AddMacro(StringView name)
	{
		if (mMacros.ContainsAlt(name))
			return false;
		mMacros.Add(new .(name));
		return true;
	}

	static bool IsIDChar(char8 c, bool first)
		=> (c == '_') || ((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (!first && c.IsDigit);

	static int MacroNameEnd(StringView text)
	{
		int end = 0;
		while ((end < text.Length) && IsIDChar(text[end], end == 0))
			end++;
		return end;
	}

	public SMLoc Loc => .(mTokStart);
	public SMRange LocRange => .(.(mTokStart), .(mPtr));
	/// The number of digits of a binary constant.
	public int BinaryDigits => (mPtr - mTokStart) - 2;

	bool AtEnd => mPtr == mBuffer.End;

	public TokKind Lex() => mCode = LexToken(mPtr == mBuffer.Start);

	/// Reports an error that upstream does not count.
	void Report(char8* loc, StringView message)
	{
		mDiag.Error(SMLoc(loc), message);
		mDiag.mErrorCount--;
	}

	TokKind Fail(char8* loc, StringView message)
	{
		mDiag.Error(SMLoc(loc), message);
		return .Error;
	}

	/// Goes back to the including file. False at the end of the main file, or after an error.
	bool ProcessEOF()
	{
		let includeLoc = mBuffer.mIncludeLoc;
		if (!mConditionals.Back.IsEmpty)
		{
			ReportOpenConditional();
			return false;
		}
		delete mConditionals.PopBack();
		if (!includeLoc.IsValid)
			return false;
		mBuffer = mDiag.mSourceMgr.FindBuffer(includeLoc);
		mPtr = includeLoc.mPtr;
		mTokStart = mPtr;
		return true;
	}

	char8 NextChar()
	{
		let c = *(mPtr++);
		switch (c)
		{
		case '\0':
			if (mPtr - 1 == mBuffer.End)
			{
				mPtr--;
				return cEof;
			}
			mDiag.Error(Loc, "NUL character is invalid in source; treated as space");
			return ' ';
		case '\n', '\r':
			if (((*mPtr == '\n') || (*mPtr == '\r')) && (*mPtr != c))
				mPtr++;
			return '\n';
		default:
			return c;
		}
	}

	TokKind LexToken(bool atLineStart = false)
	{
		var atLineStart;
		while (true)
		{
			mTokStart = mPtr;
			let c = NextChar();
			switch (c)
			{
			case cEof:
				if (!ProcessEOF())
					return .Eof;
				atLineStart = false;
			case ':': return .Colon;
			case ';': return .Semi;
			case ',': return .Comma;
			case '<': return .Less;
			case '>': return .Greater;
			case ']': return .RSquare;
			case '{': return .LBrace;
			case '}': return .RBrace;
			case '(': return .LParen;
			case ')': return .RParen;
			case '=': return .Equal;
			case '?': return .Question;
			case '#':
				if (atLineStart)
				{
					let directive = FindDirective();
					if (directive != .Error)
						return LexDirective(directive);
				}
				return .Paste;
			case '.':
				if (*mPtr != '.')
					return .Dot;
				mPtr++;
				if (*mPtr != '.')
					return Fail(mTokStart, "invalid '..' punctuation");
				mPtr++;
				return .DotDotDot;
			case ' ', '\t':
				break;
			case '\n':
				atLineStart = true;
			case '/':
				if (*mPtr == '/')
					SkipLineComment();
				else if (*mPtr != '*')
					return Fail(mTokStart, "unexpected character");
				else if (SkipBlockComment())
					return .Error;
			case '-', '+':
				return LexNumber();
			case '"': return LexString();
			case '$': return LexVarName();
			case '[': return LexBracket();
			case '!': return LexExclaim();
			default:
				if (c.IsDigit)
					return IsNumber() ? LexNumber() : LexIdentifier();
				if (IsIDChar(c, true))
					return LexIdentifier();
				return Fail(mTokStart, "unexpected character");
			}
		}
	}

	/// Whether the token that starts with a digit is a number. Identifiers may start with digits as well, for pasting: foo#8i.
	bool IsNumber()
	{
		char8* next = mPtr;
		while ((*next).IsDigit)
			next++;
		if ((*next == 'b') && ((next[1] == '0') || (next[1] == '1')))
			return true;
		if ((*next == 'x') && IsHexDigit(next[1]))
			return true;
		return !IsIDChar(*next, true);
	}

	static bool IsHexDigit(char8 c) => (uint32)StringExtras.DigitValue(c) < 16;

	TokKind LexString()
	{
		let start = mPtr;
		mStrVal.Clear();
		while (*mPtr != '"')
		{
			switch (*mPtr)
			{
			case '\0':
				if (AtEnd)
					return Fail(start, "end of file in string literal");
			case '\n', '\r':
				return Fail(start, "end of line in string literal");
			case '\\':
				mPtr++;
				switch (*mPtr)
				{
				case '\\', '\'', '"':
					mStrVal.Append(*mPtr);
				case 't':
					mStrVal.Append('\t');
				case 'n':
					mStrVal.Append('\n');
				case '\n', '\r':
					return Fail(mPtr, "escaped newlines not supported in tblgen");
				default:
					return AtEnd ? Fail(start, "end of file in string literal") : Fail(mPtr, "invalid escape in string literal");
				}
				mPtr++;
				continue;
			default:
			}
			mStrVal.Append(*(mPtr++));
		}
		mPtr++;
		return .StrVal;
	}

	TokKind LexVarName()
	{
		if (!IsIDChar(*mPtr, true))
			return Fail(mTokStart, "invalid variable name");
		let start = mPtr++;
		while (IsIDChar(*mPtr, false))
			mPtr++;
		mStrVal.Set(.(start, mPtr - start));
		return .VarName;
	}

	TokKind LexIdentifier()
	{
		while (IsIDChar(*mPtr, false))
			mPtr++;
		let text = StringView(mTokStart, mPtr - mTokStart);
		switch (text)
		{
		case "int": return .Int;
		case "bit": return .Bit;
		case "bits": return .Bits;
		case "string": return .String;
		case "list": return .List;
		case "code": return .Code;
		case "dag": return .Dag;
		case "class": return .Class;
		case "def": return .Def;
		case "true": return .TrueVal;
		case "false": return .FalseVal;
		case "foreach": return .Foreach;
		case "defm": return .Defm;
		case "defset": return .Defset;
		case "deftype": return .Deftype;
		case "multiclass": return .MultiClass;
		case "field": return .Field;
		case "let": return .Let;
		case "in": return .In;
		case "defvar": return .Defvar;
		case "include": return LexInclude() ? .Error : Lex();
		case "if": return .If;
		case "then": return .Then;
		case "else": return .ElseKW;
		case "assert": return .Assert;
		case "dump": return .Dump;
		default:
			mStrVal.Set(text);
			return .Id;
		}
	}

	/// Enters the file named after "include". True on error.
	bool LexInclude()
	{
		let token = LexToken();
		if (token == .Error)
			return true;
		if (token != .StrVal)
		{
			mDiag.Error(Loc, "expected filename after include");
			return true;
		}
		let buffer = mDiag.mSourceMgr.AddIncludeFile(mStrVal, .(mPtr));
		if (buffer == null)
		{
			mDiag.Error(Loc, scope $"could not find include file '{mStrVal}'");
			return true;
		}
		mBuffer = buffer;
		mPtr = buffer.Start;
		mConditionals.Add(new .());
		return false;
	}

	void SkipLineComment()
	{
		while (!AtEnd && (*mPtr != '\n') && (*mPtr != '\r'))
			mPtr++;
	}

	/// Skips a comment, with those inside it, from its '*' on. True on error.
	bool SkipBlockComment()
	{
		mPtr++;
		int depth = 1;
		while (true)
		{
			switch (NextChar())
			{
			case cEof:
				Report(mTokStart, "unterminated comment");
				return true;
			case '*':
				if (*mPtr != '/')
					break;
				mPtr++;
				if (--depth == 0)
					return false;
			case '/':
				if (*mPtr != '*')
					break;
				mPtr++;
				depth++;
			default:
			}
		}
	}

	TokKind LexNumber()
	{
		uint64 radix = 10;
		char8* start = mTokStart;
		let first = mPtr[-1];
		if ((first == '0') && ((*mPtr == 'x') || (*mPtr == 'b')))
		{
			radix = (*mPtr == 'x') ? 16 : 2;
			start = ++mPtr;
			while ((radix == 16) ? IsHexDigit(*mPtr) : ((*mPtr == '0') || (*mPtr == '1')))
				mPtr++;
			if (mPtr == start)
				return Fail(mTokStart, "invalid number");
		}
		else
		{
			if (!first.IsDigit)
			{
				if (!(*mPtr).IsDigit)
					return (first == '-') ? .Minus : .Plus;
				start++;
			}
			while ((*mPtr).IsDigit)
				mPtr++;
		}
		uint64 value = 0;
		for (char8* digit = start; digit != mPtr; digit++)
		{
			let digitValue = (uint64)StringExtras.DigitValue(*digit);
			if (value > (uint64.MaxValue - digitValue) / radix)
				return Fail(mTokStart, "number out of range");
			value = value * radix + digitValue;
		}
		if (first == '-')
		{
			if (value > (1UL << 63))
				return Fail(mTokStart, "number out of range");
			value = 0 &- value;
		}
		mIntVal = (.)value;
		return (radix == 2) ? .BinaryIntVal : .IntVal;
	}

	/// Reads '[' or '[{ code }]'.
	TokKind LexBracket()
	{
		if (*mPtr != '{')
			return .LSquare;
		let start = ++mPtr;
		while (true)
		{
			var c = NextChar();
			if (c == '}')
			{
				c = NextChar();
				if (c == ']')
				{
					mStrVal.Set(.(start, mPtr - 2 - start));
					return .CodeFragment;
				}
			}
			if (c == cEof)
				return Fail(start - 2, "unterminated code block");
		}
	}

	TokKind LexExclaim()
	{
		if (!(*mPtr).IsLetter)
			return Fail(mPtr - 1, "invalid \"!operator\"");
		let start = mPtr;
		while ((*mPtr).IsLetter)
			mPtr++;
		switch (StringView(start, mPtr - start))
		{
		case "eq": return .XEq;
		case "ne": return .XNe;
		case "le": return .XLe;
		case "lt": return .XLt;
		case "ge": return .XGe;
		case "gt": return .XGt;
		case "if": return .XIf;
		case "cond": return .XCond;
		case "isa": return .XIsA;
		case "head": return .XHead;
		case "tail": return .XTail;
		case "size": return .XSize;
		case "con": return .XConcat;
		case "dag": return .XDag;
		case "add": return .XAdd;
		case "sub": return .XSub;
		case "mul": return .XMul;
		case "div": return .XDiv;
		case "not": return .XNot;
		case "logtwo": return .XLog2;
		case "and": return .XAnd;
		case "or": return .XOr;
		case "xor": return .XXor;
		case "shl": return .XShl;
		case "sra": return .XSra;
		case "srl": return .XSrl;
		case "cast": return .XCast;
		case "empty": return .XEmpty;
		case "subst": return .XSubst;
		case "foldl": return .XFoldl;
		case "foreach": return .XForEach;
		case "filter": return .XFilter;
		case "listconcat": return .XListConcat;
		case "listflatten": return .XListFlatten;
		case "listsplat": return .XListSplat;
		case "listremove": return .XListRemove;
		case "range": return .XRange;
		case "strconcat": return .XStrConcat;
		case "initialized": return .XInitialized;
		case "interleave": return .XInterleave;
		case "instances": return .XInstances;
		case "substr": return .XSubstr;
		case "find": return .XFind;
		case "setdagop": return .XSetDagOp;
		case "getdagop": return .XGetDagOp;
		case "setdagopname": return .XSetDagOpName;
		case "getdagopname": return .XGetDagOpName;
		case "getdagarg": return .XGetDagArg;
		case "getdagname": return .XGetDagName;
		case "setdagarg": return .XSetDagArg;
		case "setdagname": return .XSetDagName;
		case "exists": return .XExists;
		case "tolower": return .XToLower;
		case "toupper": return .XToUpper;
		case "repr": return .XRepr;
		case "match": return .XMatch;
		default: return Fail(start - 1, "unknown operator");
		}
	}

	/// The preprocessing directive whose word is next, or .Error.
	TokKind FindDirective()
	{
		let rest = StringView(mPtr, mBuffer.End - mPtr);
		for (let directive in cDirectives)
		{
			if (!rest.StartsWith(directive.word))
				continue;
			let next = mPtr + directive.word.Length;
			switch (*next)
			{
			case ' ', '\t', '\n', '\r':
				return directive.kind;
			case '/':
				if ((next[1] == '*') || (next[1] == '/'))
					return directive.kind;
			default:
			}
		}
		return .Error;
	}

	/// Processes a directive. In live code the result is the next token, in skipped code it is the directive or .Error.
	TokKind LexDirective(TokKind kind, bool isLive = true)
	{
		mTokStart = mPtr;
		for (let directive in cDirectives)
		{
			if (directive.kind == kind)
				mPtr += directive.word.Length;
		}
		let conditionals = mConditionals.Back;
		switch (kind)
		{
		case .Ifdef, .Ifndef:
			let name = LexMacroName();
			let word = (kind == .Ifdef) ? "#ifdef" : "#ifndef";
			if (name.IsEmpty)
				return Fail(mTokStart, scope $"expected macro name after {word}");
			let isDefined = mMacros.ContainsAlt(name) == (kind == .Ifdef);
			conditionals.Add(.() { mKind = .Ifdef, mIsDefined = isDefined, mPos = mTokStart });
			if (!SkipDirectiveEnd())
				return Fail(mPtr, scope $"only comments are supported after {word} NAME");
			if (!isLive)
				return kind;
			return (isDefined || SkipRegion()) ? LexToken() : .Error;
		case .Else:
			if (conditionals.IsEmpty)
				return Fail(mTokStart, "#else without #ifdef or #ifndef");
			let open = conditionals.Back;
			if (open.mKind != .Ifdef)
			{
				Report(mTokStart, "double #else");
				return Fail(open.mPos, "previous #else is here");
			}
			conditionals.Back = .() { mKind = .Else, mIsDefined = !open.mIsDefined, mPos = mTokStart };
			if (!SkipDirectiveEnd())
				return Fail(mPtr, "only comments are supported after #else");
			if (!isLive)
				return kind;
			return SkipRegion() ? LexToken() : .Error;
		case .Endif:
			if (conditionals.IsEmpty)
				return Fail(mTokStart, "#endif without #ifdef");
			if (!SkipDirectiveEnd())
				return Fail(mPtr, "only comments are supported after #endif");
			conditionals.PopBack();
			return isLive ? LexToken() : kind;
		default:
			let name = LexMacroName();
			if (name.IsEmpty)
				return Fail(mTokStart, "expected macro name after #define");
			if (!AddMacro(name))
				mDiag.Warning(Loc, scope $"duplicate definition of macro: {name}");
			if (!SkipDirectiveEnd())
				return Fail(mPtr, "only comments are supported after #define NAME");
			return LexToken();
		}
	}

	/// Skips code up to the directive that ends the skipping. False on error.
	bool SkipRegion()
	{
		repeat
		{
			while (!AtEnd && (*mPtr != '\n'))
				mPtr++;
			if (!SkipToLineContent())
				return false;
			if (*mPtr != '#')
				continue;
			mPtr++;
			let kind = FindDirective();
			if ((kind == .Error) || (kind == .Define))
				continue;
			if (LexDirective(kind, false) == .Error)
				return false;
			bool isLive = true;
			for (let conditional in mConditionals.Back)
				isLive &= conditional.mIsDefined;
			if (isLive)
				return true;
		}
		while (!AtEnd);
		ReportOpenConditional();
		return false;
	}

	StringView LexMacroName()
	{
		while ((*mPtr == ' ') || (*mPtr == '\t'))
			mPtr++;
		mTokStart = mPtr;
		mPtr += MacroNameEnd(.(mPtr, mBuffer.End - mPtr));
		return .(mTokStart, mPtr - mTokStart);
	}

	/// Skips white space, line ends and block comments. False on error.
	bool SkipToLineContent()
	{
		while (!AtEnd)
		{
			switch (*mPtr)
			{
			case ' ', '\t', '\n', '\r':
				mPtr++;
			case '/':
				if (mPtr[1] != '*')
					return true;
				mTokStart = mPtr++;
				if (SkipBlockComment())
					return false;
			default:
				return true;
			}
		}
		return true;
	}

	/// Skips comments up to the end of the line. False if there is something else.
	bool SkipDirectiveEnd()
	{
		while (!AtEnd)
		{
			switch (*mPtr)
			{
			case ' ', '\t':
				mPtr++;
			case '\n', '\r':
				return true;
			case '/':
				if (mPtr[1] == '/')
				{
					SkipLineComment();
					break;
				}
				mTokStart = mPtr;
				if (mPtr[1] != '*')
				{
					Report(mPtr, "unexpected character");
					return false;
				}
				mPtr++;
				if (SkipBlockComment())
					return false;
			default:
				mTokStart = mPtr;
				return false;
			}
		}
		return true;
	}

	void ReportOpenConditional()
	{
		Report(mBuffer.End, "reached EOF without matching #endif");
		Fail(mConditionals.Back.Back.mPos, "the latest preprocessor control is here");
		mTokStart = mPtr;
	}
}
