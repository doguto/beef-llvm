// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCParser/AsmParser.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

class MCAsmMacro
{
	/// Tokens refer to a source of the MCContext.
	public class Argument : List<AsmToken>
	{
	}

	public class Parameter
	{
		public StringView mName;
		public Argument mDefault = new .() ~ delete _;
		public bool mRequired;
		public bool mVararg;
	}

	public readonly StringView mName;
	public readonly StringView mBody;
	public List<Parameter> mParameters = new .() ~ DeleteContainerAndItems!(_);
	/// Number of expansions.
	public int mCount;

	public this(StringView name, StringView body)
	{
		mName = name;
		mBody = body;
	}
}

/// Reads assembly source and sends it to a streamer. The methods that parse something return true after an error, so that they can be chained with ||.
class AsmParser
{
	enum AssignmentKind
	{
		case Set, Equiv, Equal, LTOSetConditional;
	}

	enum Condition : uint8
	{
		case None, If, ElseIf, Else;
	}

	struct ConditionState
	{
		public Condition mCondition;
		public bool mIsMet;
		public bool mIgnore;
	}

	struct MacroInstantiation
	{
		/// Where to go on after the expansion.
		public StringView mExitSource;
		public char8* mExitLocation;
		/// Where the expansion starts.
		public char8* mLocation;
		public int mConditionDepth;
	}

	struct PendingError
	{
		public char8* mLocation;
		public String mMessage;
	}

	public MCContext mContext;
	public MCStreamer mStreamer;
	MCTargetAsmParser mTarget;
	public AsmLexer mLexer = new .() ~ delete _;
	StringView mSource;
	char8* mStatementLocation;
	bool mHadError;
	List<PendingError> mPendingErrors = new .() ~ {
		for (let error in _)
			delete error.mMessage;
		delete _;
	};
	ConditionState mCondition;
	List<ConditionState> mConditions = new .() ~ delete _;
	List<MacroInstantiation> mActiveMacros = new .() ~ delete _;
	List<MCAsmMacro> mMacroLikeBodies = new .() ~ DeleteContainerAndItems!(_);
	List<(char8* location, MCSymbol symbol)> mDirectionalLabels = new .() ~ delete _;
	bool mMacrosEnabled = true;
	bool mAltMacroMode;
	int mNumInstantiations;
	/// Symbols whose definitions are left out because another part of the program has them.
	HashSet<String> mDiscardedSymbols = new .() ~ DeleteContainerAndItems!(_);
	/// The text of each included file, and where to go on after it.
	List<(StringView text, StringView parent, char8* location)> mIncludes = new .() ~ delete _;

	/// target is not owned.
	public this(StringView sourceName, StringView source, MCStreamer streamer, MCTargetAsmParser target)
	{
		mContext = streamer.mContext;
		mStreamer = streamer;
		mTarget = target;
		target.mParser = this;
		mSource = mContext.AddSource(sourceName, source);
		mLexer.SetBuffer(mSource, mSource.Ptr);
	}


	/// Parses everything. Errors go to the MCContext; returns true if there were any.
	/// isInline is for source that is a part of a larger output, which the caller starts and finishes.
	public bool Run(bool isInline = false)
	{
		if (!isInline)
		{
			for (let (name, value) in mContext.mDefinedSymbols)
				mStreamer.EmitAssignment(mContext.ParseSymbol(name), MCConstantExpr.Create(value, mContext));
			mStreamer.InitSections();
			mContext.mGenDwarf?.AddSection(mStreamer.mCurrentSection);
		}
		Lex();
		while (!mLexer.Is(.Eof))
		{
			mContext.mErrorLocation = mLexer.Loc;
			let hasError = ParseStatement();
			if (hasError && mPendingErrors.IsEmpty && mLexer.Is(.Error))
				Lex();
			PrintPendingErrors();
			if (hasError && !mLexer.mJustConsumedEOL)
				EatToEndOfStatement();
		}
		PrintPendingErrors();
		mContext.mErrorLocation = null;
		if (mCondition.mCondition != .None)
			PrintError(mLexer.Loc, "unmatched .ifs or .elses");
		if (!isInline)
		{
			for (let (location, symbol) in mDirectionalLabels)
			{
				if (symbol.IsUndefined)
					PrintError(location, "directional label undefined");
			}
			if (!mHadError)
			{
				mStreamer.mEndLocation = mLexer.Loc;
				mStreamer.Finish();
			}
		}
		return mHadError || mContext.HadError;
	}

	void PrintError(char8* location, StringView message)
	{
		mHadError = true;
		let previousLocation = mContext.mErrorLocation;
		mContext.mErrorLocation = location;
		mContext.ReportError(message);
		mContext.mErrorLocation = previousLocation;
	}

	void PrintPendingErrors()
	{
		for (let error in mPendingErrors)
		{
			PrintError(error.mLocation, error.mMessage);
			delete error.mMessage;
		}
		mPendingErrors.Clear();
	}

	public AsmToken Token => mLexer.Token;
	public bool HasPendingError => !mPendingErrors.IsEmpty;

	void AddExplicitComment(StringView text)
	{
		if (mContext.mPreservesAsmComments)
			mStreamer.AddExplicitComment(text);
	}

	/// Moves on to the next token that is not a comment.
	public AsmToken Lex()
	{
		if (mLexer.Is(.Error))
			Error(mLexer.mErrorLoc, mLexer.mError);
		// if it's a end of statement with a comment in it, output it.
		if (mLexer.Is(.EndOfStatement) && !Token.mText.IsEmpty && (Token.mText[0] != '\n') && (Token.mText[0] != '\r'))
			AddExplicitComment(Token.mText);
		var token = mLexer.Lex();
		// Parse comments here to be deferred until end of next statement.
		while (token.mKind == .Comment)
		{
			AddExplicitComment(token.mText);
			token = mLexer.Lex();
		}
		if (token.mKind == .Eof)
		{
			for (let (text, parent, location) in mIncludes)
			{
				if (text.Ptr != mSource.Ptr)
					continue;
				JumpTo(parent, location);
				return Lex();
			}
		}
		return token;
	}

	public bool Error(char8* location, StringView message)
	{
		mPendingErrors.Add(.() { mLocation = location, mMessage = new .(message) });
		// This error replaces the one of the lexer.
		if (mLexer.Is(.Error))
			mLexer.Lex();
		return true;
	}

	public bool TokError(StringView message) => Error(mLexer.Loc, message);
	public bool Check(bool isError, StringView message) => isError && TokError(message);

	/// Always returns false.
	public bool Warning(char8* location, StringView message)
	{
		let text = scope String();
		mContext.AppendLocation(text, location);
		mContext.ReportWarning(text..Append(message));
		return false;
	}

	public bool ParseToken(AsmToken.Kind kind, StringView message)
	{
		if (!mLexer.Is(kind))
			return TokError(message);
		Lex();
		return false;
	}

	public bool ParseEOL() => ParseToken(.EndOfStatement, "expected newline");
	public bool ParseComma() => ParseToken(.Comma, "expected comma");

	/// Consumes the current token if it is of that kind, and returns whether it is.
	public bool ParseOptionalToken(AsmToken.Kind kind)
	{
		if (!mLexer.Is(kind))
			return false;
		Lex();
		return true;
	}

	bool ParseMany(delegate bool() parseOne)
	{
		if (ParseOptionalToken(.EndOfStatement))
			return false;
		while (true)
		{
			if (parseOne())
				return true;
			if (ParseOptionalToken(.EndOfStatement))
				return false;
			if (ParseComma())
				return true;
		}
	}

	public void EatToEndOfStatement()
	{
		while (!mLexer.Is(.EndOfStatement) && !mLexer.Is(.Eof))
			mLexer.Lex();
		if (mLexer.Is(.EndOfStatement))
			mLexer.Lex();
	}

	public StringView ParseStringToEndOfStatement()
	{
		let start = mLexer.Loc;
		while (!mLexer.Is(.EndOfStatement) && !mLexer.Is(.Eof))
			mLexer.Lex();
		return .(start, mLexer.Loc - start);
	}

	StringView ParseStringToComma()
	{
		let start = mLexer.Loc;
		while (!mLexer.Is(.EndOfStatement) && !mLexer.Is(.Comma) && !mLexer.Is(.Eof))
			mLexer.Lex();
		return .(start, mLexer.Loc - start);
	}

	public bool CheckForValidSection()
	{
		if (mStreamer.mCurrentSection != null)
			return false;
		mStreamer.InitSections();
		return TokError("expected section directive before assembly directive");
	}

	/// Parses an identifier or a string that stands for one. Does not report errors.
	public bool ParseIdentifier(ref StringView name)
	{
		// The lexer splits names such as $foo and @feat.00.
		if (mLexer.Is(.Dollar) || mLexer.Is(.At))
		{
			let start = mLexer.Loc;
			AsmToken[1] next = ?;
			mLexer.PeekTokens(.(&next, 1), false);
			if (((next[0].mKind != .Identifier) && (next[0].mKind != .Integer)) || (next[0].Loc != start + 1))
				return true;
			mLexer.Lex();
			name = .(start, Token.mText.Length + 1);
			Lex();
			return false;
		}
		if (!mLexer.Is(.Identifier) && !mLexer.Is(.String))
			return true;
		name = Token.Identifier;
		Lex();
		return false;
	}

	public bool ParseSymbol(ref MCSymbol symbol)
	{
		StringView name = default;
		if (ParseIdentifier(ref name))
			return true;
		if (name.IsEmpty)
			return TokError("expected a symbol reference");
		symbol = mContext.ParseSymbol(name);
		return false;
	}

	bool ParseParenExpr(ref MCExpr expr) => ParseExpression(ref expr) || ParseToken(.RParen, "expected ')'");

	/// The specifier with that name, 0 if there is none.
	uint16 GetSpecifierForName(StringView name)
	{
		for (let (specifier, specifierName) in mContext.mAsmInfo.mSpecifierNames)
		{
			if (specifierName.Equals(name, true))
				return specifier;
		}
		return 0;
	}

	public bool ParsePrimaryExpr(ref MCExpr expr)
	{
		let firstToken = Token;
		mixin Unary(MCUnaryExpr.Opcode opcode)
		{
			Lex();
			if (mTarget.ParsePrimaryExpr(ref expr))
				return true;
			expr = MCUnaryExpr.Create(opcode, expr, mContext);
			expr.mLocation = firstToken.Loc;
			return false;
		}

		switch (firstToken.mKind)
		{
		case .Error: return true;
		case .Exclaim: Unary!(MCUnaryExpr.Opcode.LNot);
		case .Minus: Unary!(MCUnaryExpr.Opcode.Minus);
		case .Plus: Unary!(MCUnaryExpr.Opcode.Plus);
		case .Tilde: Unary!(MCUnaryExpr.Opcode.Not);
		case .Dollar, .Star, .At, .String, .Identifier:
			StringView name = default;
			if (ParseIdentifier(ref name))
				return Error(firstToken.Loc, "invalid token in expression");
			StringView specifierName = default;
			StringView symbolName = name;
			if (firstToken.mKind == .String)
			{
				if (ParseOptionalToken(.At))
				{
					let location = mLexer.Loc;
					if (ParseIdentifier(ref specifierName))
						return Error(location, "expected symbol variant after '@'");
				}
			}
			else
			{
				let at = name.IndexOf('@');
				if (at >= 0)
				{
					symbolName = name.Substring(0, at);
					specifierName = name.Substring(at + 1);
				}
			}
			if (symbolName.IsEmpty)
				return TokError("expected a symbol reference");
			uint16 specifier = 0;
			if (!specifierName.IsEmpty)
			{
				specifier = GetSpecifierForName(specifierName);
				// The '@' may be a part of the name.
				if ((specifier == 0) && mContext.mAsmInfo.mAllowsAtInName)
					symbolName = name;
				else if (specifier == 0)
					return Error(specifierName.Ptr, scope $"invalid variant '{specifierName}'");
			}
			let symbol = mContext.ParseSymbol(symbolName);
			// Names of constants and registers stand for their value.
			if (symbol.IsVariable && (((symbol.mValue.mKind == .Constant) && (specifier == 0)) || (symbol.mValue.mKind == .Register)))
			{
				if (specifier != 0)
					return Error(firstToken.Loc, "unexpected modifier on variable reference");
				expr = symbol.mValue;
				return false;
			}
			expr = MCSymbolRefExpr.Create(symbol, mContext, specifier);
			expr.mLocation = firstToken.Loc;
			return false;
		case .BigNum:
			return TokError("literal value out of range for directive");
		case .Integer:
			expr = MCConstantExpr.Create(firstToken.IntValue, mContext);
			Lex();
			if (!mLexer.Is(.Identifier))
				return false;
			// References to numeric labels: 1f, 1b@PLT
			var direction = Token.mText;
			uint16 specifier = 0;
			let at = direction.IndexOf('@');
			if (at >= 0)
			{
				specifier = GetSpecifierForName(direction.Substring(at + 1));
				if (specifier == 0)
					return TokError(scope $"invalid variant '{direction.Substring(at + 1)}'");
				direction = direction.Substring(0, at);
			}
			if ((direction == "f") || (direction == "b"))
			{
				let symbol = mContext.GetDirectionalLocalSymbol(firstToken.IntValue, direction == "b");
				expr = MCSymbolRefExpr.Create(symbol, mContext, specifier);
				if ((direction == "b") && symbol.IsUndefined)
					return Error(firstToken.Loc, "directional label undefined");
				mDirectionalLabels.Add((firstToken.Loc, symbol));
				Lex();
			}
			return false;
		case .Real:
			if (!(APFloat.Parse(.Double, firstToken.mText) case .Ok(let value)))
				return TokError("invalid floating point literal");
			expr = MCConstantExpr.Create((.)value.mBits.ZExtValue, mContext);
			Lex();
			return false;
		case .Dot:
			let symbol = mContext.CreateTempSymbol();
			if (CheckForValidSection())
				return true;
			mStreamer.EmitLabel(symbol);
			expr = MCSymbolRefExpr.Create(symbol, mContext);
			Lex();
			return false;
		case .LParen:
			Lex();
			return ParseParenExpr(ref expr);
		case .LBrac:
			return TokError("brackets expression not supported on this target");
		default:
			return TokError("unknown token in expression");
		}
	}

	/// expr with the specifier on its symbols, null if it has none.
	MCExpr ApplySpecifier(MCExpr expr, uint16 specifier)
	{
		switch (expr.mKind)
		{
		case .Constant, .Register, .Target:
			return null;
		case .SymbolRef:
			let symbolRef = (MCSymbolRefExpr)expr;
			if (symbolRef.mSpecifier != 0)
			{
				TokError(scope $"invalid variant on expression '{Token.Identifier}' (already modified)");
				return expr;
			}
			return MCSymbolRefExpr.Create(symbolRef.mSymbol, mContext, specifier);
		case .Unary:
			let unary = (MCUnaryExpr)expr;
			let operand = ApplySpecifier(unary.mExpr, specifier);
			return (operand != null) ? MCUnaryExpr.Create(unary.mOpcode, operand, mContext) : null;
		case .Binary:
			let binary = (MCBinaryExpr)expr;
			let lhs = ApplySpecifier(binary.mLHS, specifier);
			let rhs = ApplySpecifier(binary.mRHS, specifier);
			if ((lhs == null) && (rhs == null))
				return null;
			return MCBinaryExpr.Create(binary.mOpcode, lhs ?? binary.mLHS, rhs ?? binary.mRHS, mContext);
		}
	}

	public bool ParseExpression(ref MCExpr expr)
	{
		if (mTarget.ParsePrimaryExpr(ref expr) || ParseBinOpRHS(1, ref expr))
			return true;
		// a op b@modifier applies the modifier to all symbols.
		if (ParseOptionalToken(.At))
		{
			if (!mLexer.Is(.Identifier))
				return TokError("unexpected symbol modifier following '@'");
			let name = Token.mText;
			let specifier = GetSpecifierForName(name);
			if (specifier == 0)
				return TokError(scope $"invalid variant '{name}'");
			let modified = ApplySpecifier(expr, specifier);
			if (modified == null)
				return TokError(scope $"invalid modifier '{name}' (no symbols present)");
			expr = modified;
			Lex();
		}
		if (expr.EvaluateAsAbsolute(let value))
			expr = MCConstantExpr.Create(value, mContext);
		return false;
	}

	public bool ParseAbsoluteExpression(ref int64 value)
	{
		let start = mLexer.Loc;
		MCExpr expr = null;
		if (ParseExpression(ref expr))
			return true;
		if (!expr.EvaluateAsAbsolute(out value, mStreamer.Assembler))
			return Error(start, "expected absolute expression");
		return false;
	}

	/// The precedence of a binary operator as in the GNU assembler, 0 for other tokens.
	int GetBinOpPrecedence(AsmToken.Kind kind, ref MCBinaryExpr.Opcode opcode)
	{
		mixin Operator(MCBinaryExpr.Opcode op, int precedence)
		{
			opcode = op;
			return precedence;
		}

		switch (kind)
		{
		case .PipePipe: Operator!(MCBinaryExpr.Opcode.LOr, 1);
		case .AmpAmp: Operator!(MCBinaryExpr.Opcode.LAnd, 2);
		case .EqualEqual: Operator!(MCBinaryExpr.Opcode.EQ, 3);
		case .ExclaimEqual, .LessGreater: Operator!(MCBinaryExpr.Opcode.NE, 3);
		case .Less: Operator!(MCBinaryExpr.Opcode.LT, 3);
		case .LessEqual: Operator!(MCBinaryExpr.Opcode.LTE, 3);
		case .Greater: Operator!(MCBinaryExpr.Opcode.GT, 3);
		case .GreaterEqual: Operator!(MCBinaryExpr.Opcode.GTE, 3);
		case .Plus: Operator!(MCBinaryExpr.Opcode.Add, 4);
		case .Minus: Operator!(MCBinaryExpr.Opcode.Sub, 4);
		case .Pipe: Operator!(MCBinaryExpr.Opcode.Or, 5);
		case .Exclaim: Operator!(MCBinaryExpr.Opcode.OrNot, 5);
		case .Caret: Operator!(MCBinaryExpr.Opcode.Xor, 5);
		case .Amp: Operator!(MCBinaryExpr.Opcode.And, 5);
		case .Star: Operator!(MCBinaryExpr.Opcode.Mul, 6);
		case .Slash: Operator!(MCBinaryExpr.Opcode.Div, 6);
		case .Percent: Operator!(MCBinaryExpr.Opcode.Mod, 6);
		case .LessLess: Operator!(MCBinaryExpr.Opcode.Shl, 6);
		case .GreaterGreater: Operator!(mContext.IsCOFF ? MCBinaryExpr.Opcode.AShr : MCBinaryExpr.Opcode.LShr, 6);
		default: return 0;
		}
	}

	/// Parses the operators that bind at least as tightly as precedence and their right operands. expr is the first left operand.
	bool ParseBinOpRHS(int precedence, ref MCExpr expr)
	{
		let location = mLexer.Loc;
		while (true)
		{
			MCBinaryExpr.Opcode opcode = .Add;
			let tokenPrecedence = GetBinOpPrecedence(mLexer.Kind, ref opcode);
			if ((tokenPrecedence == 0) || (tokenPrecedence < precedence))
				return false;
			Lex();
			MCExpr rhs = null;
			if (mTarget.ParsePrimaryExpr(ref rhs))
				return true;
			MCBinaryExpr.Opcode next = .Add;
			if ((tokenPrecedence < GetBinOpPrecedence(mLexer.Kind, ref next)) && ParseBinOpRHS(tokenPrecedence + 1, ref rhs))
				return true;
			expr = MCBinaryExpr.Create(opcode, expr, rhs, mContext);
			expr.mLocation = location;
		}
	}

	/// Parses a label, an assignment, a directive, a macro or an instruction.
	bool ParseStatement()
	{
		while (mLexer.Is(.Space))
			Lex();
		if (mLexer.Is(.EndOfStatement))
		{
			// if this is a line comment we can drop it safely
			if (Token.mText.IsEmpty || (Token.mText[0] == '\r') || (Token.mText[0] == '\n'))
				mStreamer.AddBlankLine();
			Lex();
			return false;
		}
		let id = Token;
		mStatementLocation = id.Loc;
		if (id.mKind == .HashDirective)
		{
			Lex();
			let line = (int)Token.mValue;
			Lex();
			if (mActiveMacros.IsEmpty)
			{
				let isFirst = mContext.mMarkerFile.IsEmpty;
				mContext.SetLineMarker(Token.StringContents, line, id.Loc);
				// The first one describes the file and directory of the compilation unit.
				if (isFirst && (mContext.mGenDwarf != null) && (mContext.mGenDwarf.mFile == 0))
					mContext.GetDwarfLineTable(0).mHeader.SetRootFile(mContext.mCompilationDir, mContext.mMarkerFile, null, null);
			}
			Lex();
			return false;
		}

		StringView name = default;
		int64 localLabel = -1;
		if (id.mKind == .Integer)
		{
			localLabel = id.IntValue;
			Lex();
			if (((localLabel < 0) || !mLexer.Is(.Colon)) && !mCondition.mIgnore)
				return Error(id.Loc, "unexpected token at start of statement");
			name = id.mText;
		}
		else if ((id.mKind == .Dot) || mTarget.TokenIsStartOfStatement(id.mKind))
		{
			Lex();
			name = id.mText;
		}
		else if (ParseIdentifier(ref name))
		{
			if (!mCondition.mIgnore)
			{
				Lex();
				return Error(id.Loc, "unexpected token at start of statement");
			}
			name = "";
		}

		let lowerName = scope String(name)..ToLower();
		switch (lowerName)
		{
		case ".if", ".ifeq", ".ifge", ".ifgt", ".ifle", ".iflt", ".ifne": return ParseDirectiveIf(lowerName);
		case ".ifb": return ParseDirectiveIfb(true);
		case ".ifnb": return ParseDirectiveIfb(false);
		case ".ifc": return ParseDirectiveIfc(true);
		case ".ifnc": return ParseDirectiveIfc(false);
		case ".ifeqs", ".ifnes": return ParseDirectiveIfeqs(lowerName);
		case ".ifdef": return ParseDirectiveIfdef(true);
		case ".ifndef", ".ifnotdef": return ParseDirectiveIfdef(false);
		case ".elseif": return ParseDirectiveElseIf(id.Loc);
		case ".else": return ParseDirectiveElse(id.Loc);
		case ".endif": return ParseDirectiveEndIf(id.Loc);
		}
		if (mCondition.mIgnore)
		{
			EatToEndOfStatement();
			return false;
		}

		if (mLexer.Is(.Colon))
		{
			if (CheckForValidSection())
				return true;
			Lex();
			if (name == ".")
				return Error(id.Loc, "invalid use of pseudo-symbol '.' as a label");
			if (name.IsEmpty)
				return Error(id.Loc, "expected a symbol reference");
			let symbol = (localLabel == -1) ? mContext.ParseSymbol(name) : mContext.CreateDirectionalLocalSymbol(localLabel);
			// Consume any end of statement token, if present, to avoid spurious blank lines.
			ParseOptionalToken(.EndOfStatement);
			symbol.RedefineIfPossible();
			if (symbol.IsDefined || symbol.IsVariable)
				return Error(id.Loc, scope $"symbol '{symbol.mName}' is already defined");
			if (IsDiscarded(name))
				return false;
			mStreamer.EmitLabel(symbol);
			if (let debugInfo = mContext.mGenDwarf)
			{
				debugInfo.EnsureFile(mStreamer);
				debugInfo.AddLabel(symbol, mStreamer, mContext.GetLine(id.Loc));
			}
			return false;
		}
		if (ParseOptionalToken(.Equal))
			return ParseAssignment(name, .Equal);

		if (mMacrosEnabled)
		{
			if (let macro = mContext.LookupMacro(name))
				return HandleMacroEntry(macro);
		}

		if (name.StartsWith('.') && (name != "."))
		{
			switch (mTarget.ParseDirective(id))
			{
			case .Failure: return true;
			case .Success: return false;
			case .NoMatch:
			}
			switch (mContext.IsCOFF ? ParseCOFFDirective(name, id.Loc) : ParseELFDirective(name, id.Loc))
			{
			case .Failure: return true;
			case .Success: return false;
			case .NoMatch:
			}
			return ParseDirective(lowerName, id.Loc);
		}

		if (CheckForValidSection())
			return true;
		if (mContext.mGenDwarf != null)
			DescribeInstruction(id.Loc);
		return mTarget.ParseInstruction(lowerName, id.Loc);
	}

	/// Generates a .loc directive for an instruction.
	void DescribeInstruction(char8* location)
	{
		let debugInfo = mContext.mGenDwarf;
		debugInfo.EnsureFile(mStreamer);
		if (!debugInfo.mSections.Contains(mStreamer.mCurrentSection))
			return;
		var line = mContext.GetLine(mActiveMacros.IsEmpty ? location : mActiveMacros.Front.mLocation);
		// The instruction belongs to the file of the last line marker.
		if (!mContext.mMarkerFile.IsEmpty)
		{
			debugInfo.mFile = mStreamer.EmitDwarfFileDirective(0, "", mContext.mMarkerFile);
			line = mContext.GetMarkedLine(line);
		}
		mStreamer.EmitDwarfLocDirective(.() { mFileNum = debugInfo.mFile, mLine = (.)line, mFlags = MCDwarfLoc.cIsStmt });
	}

	bool ParseDirective(StringView name, char8* location)
	{
		mixin SetFlag(var flag, bool value)
		{
			if (ParseEOL())
				return true;
			flag = value;
			return false;
		}

		switch (name)
		{
		case ".set", ".equ": return ParseDirectiveSet(.Set);
		case ".equiv": return ParseDirectiveSet(.Equiv);
		case ".lto_set_conditional": return ParseDirectiveSet(.LTOSetConditional);
		case ".lto_discard": return ParseDirectiveLTODiscard();
		case ".reloc": return ParseDirectiveReloc();
		case ".include": return ParseDirectiveInclude();
		case ".incbin": return ParseDirectiveIncbin();
		case ".print": return ParseDirectivePrint(location);
		case ".base64": return ParseDirectiveBase64();
		case ".abort":
			let text = ParseStringToEndOfStatement();
			if (ParseEOL())
				return true;
			return Error(location, text.IsEmpty ? ".abort detected. Assembly stopping" : scope:: $".abort '{text}' detected. Assembly stopping");
		case ".dcb.s": return ParseDirectiveRealDCB(name, .Single);
		case ".dcb.d": return ParseDirectiveRealDCB(name, .Double);
		case ".dc.x", ".dcb.x": return TokError(scope $"{name} not currently supported for this target");
		case ".ascii": return ParseDirectiveAscii(false);
		case ".asciz", ".string": return ParseDirectiveAscii(true);
		case ".byte", ".dc.b": return ParseDirectiveValue(1);
		case ".dc", ".dc.w", ".short", ".value", ".2byte", ".word": return ParseDirectiveValue(2);
		case ".long", ".int", ".4byte", ".dc.l": return ParseDirectiveValue(4);
		case ".quad", ".8byte": return ParseDirectiveValue(8);
		case ".dc.a": return ParseDirectiveValue(mContext.mAsmInfo.mCodePointerSize);
		case ".octa": return ParseDirectiveOctaValue();
		case ".single", ".float", ".dc.s": return ParseDirectiveRealValue(.Single);
		case ".double", ".dc.d": return ParseDirectiveRealValue(.Double);
		case ".addrsig":
			if (ParseEOL())
				return true;
			mStreamer.EmitAddrsig();
			return false;
		case ".addrsig_sym":
			MCSymbol symbol = null;
			if (ParseSymbol(ref symbol))
				return TokError("expected identifier");
			if (ParseEOL())
				return true;
			mStreamer.EmitAddrsigSymbol(symbol);
			return false;
		case ".align", ".balign": return ParseDirectiveAlign(false, 1);
		case ".align32", ".balignl": return ParseDirectiveAlign(false, 4);
		case ".balignw": return ParseDirectiveAlign(false, 2);
		case ".p2align": return ParseDirectiveAlign(true, 1);
		case ".p2alignw": return ParseDirectiveAlign(true, 2);
		case ".p2alignl": return ParseDirectiveAlign(true, 4);
		case ".line":
			if (mLexer.Is(.Integer))
				Lex();
			return ParseEOL();
		case ".org": return ParseDirectiveOrg();
		case ".fill": return ParseDirectiveFill();
		case ".zero", ".skip", ".space": return ParseDirectiveSpace();
		case ".extern":
			// All undefined symbols are external.
			EatToEndOfStatement();
			return false;
		case ".globl", ".global": return ParseDirectiveGlobal();
		case ".comm", ".common": return ParseDirectiveComm(false);
		case ".lcomm": return ParseDirectiveComm(true);
		case ".rept", ".rep": return ParseDirectiveRept(name, location);
		case ".irp": return ParseDirectiveIrp(location);
		case ".irpc": return ParseDirectiveIrpc(location);
		case ".endr":
			if (mActiveMacros.IsEmpty)
				return TokError("unmatched '.endr' directive");
			HandleMacroExit();
			return false;
		case ".sleb128": return ParseDirectiveLEB128(true);
		case ".uleb128": return ParseDirectiveLEB128(false);
		case ".macros_on": SetFlag!(ref mMacrosEnabled, true);
		case ".macros_off": SetFlag!(ref mMacrosEnabled, false);
		case ".altmacro": SetFlag!(ref mAltMacroMode, true);
		case ".noaltmacro": SetFlag!(ref mAltMacroMode, false);
		case ".macro": return ParseDirectiveMacro(location);
		case ".exitm": return ParseDirectiveExitMacro();
		case ".endm", ".endmacro":
			if (!mLexer.Is(.EndOfStatement))
				return TokError(scope $"unexpected token in '{name}' directive");
			if (mActiveMacros.IsEmpty)
				return TokError(scope $"unexpected '{name}' in file, no current macro definition");
			HandleMacroExit();
			return false;
		case ".purgem": return ParseDirectivePurgeMacro(location);
		case ".end":
			if (ParseEOL())
				return true;
			while (!mLexer.Is(.Eof))
				mLexer.Lex();
			return false;
		case ".err": return Error(location, ".err encountered");
		case ".error", ".warning":
			StringView message = (name == ".error") ? ".error directive invoked in source file" : ".warning directive invoked in source file";
			if (!mLexer.Is(.EndOfStatement))
			{
				if (!mLexer.Is(.String))
					return TokError(scope $"{name} argument must be a string");
				message = Token.StringContents;
				Lex();
			}
			if (name == ".error")
				return Error(location, message);
			return ParseEOL() || Warning(location, message);
		case ".dcb", ".dcb.w": return ParseDirectiveDCB(name, 2);
		case ".dcb.b": return ParseDirectiveDCB(name, 1);
		case ".dcb.l": return ParseDirectiveDCB(name, 4);
		case ".ds", ".ds.w": return ParseDirectiveDS(name, 2);
		case ".ds.b": return ParseDirectiveDS(name, 1);
		case ".ds.l", ".ds.s": return ParseDirectiveDS(name, 4);
		case ".ds.d": return ParseDirectiveDS(name, 8);
		case ".ds.p", ".ds.x": return ParseDirectiveDS(name, 12);
		case ".file":
			return ParseDirectiveFile(location);
		case ".loc": return ParseDirectiveLoc();
		case ".cv_file", ".cv_func_id", ".cv_inline_site_id", ".cv_loc", ".cv_linetable", ".cv_inline_linetable", ".cv_def_range", ".cv_string",
			".cv_stringtable", ".cv_filechecksums", ".cv_filechecksumoffset":
			return ParseCodeViewDirective(name);
		case ".pseudoprobe": return ParseDirectivePseudoProbe();
		case ".loc_label":
			StringView label = default;
			if (ParseIdentifier(ref label))
				return TokError("expected identifier");
			if (ParseEOL())
				return true;
			mStreamer.EmitDwarfLocLabelDirective(label);
			return false;
		default:
			if (name.StartsWith(".cfi_"))
				return ParseCFIDirective(name, location);
			return Error(location, scope $"unknown or unsupported directive '{name}'");
		}
	}

	bool mReportedInconsistentMD5;

	/// Names the source file, or adds a file to the line table.
	bool ParseDirectiveFile(char8* location)
	{
		int64 number = -1;
		if (mLexer.Is(.Integer))
		{
			number = (.)Token.mValue;
			Lex();
			if (number < 0)
				return TokError("negative file number");
		}
		// Usually the directory and filename together, otherwise just the directory.
		let path = scope String(), name = scope String();
		if (ParseEscapedString(path))
			return true;
		StringView directory = "", fileName = path;
		if (mLexer.Is(.String))
		{
			if (Check(number == -1, "explicit path specified, but no file number") || ParseEscapedString(name))
				return true;
			fileName = name;
			directory = path;
		}
		uint8[16]? checksum = null;
		bool hasSource = false;
		let source = scope String();
		while (!ParseOptionalToken(.EndOfStatement))
		{
			StringView keyword = default;
			if (Check(!mLexer.Is(.Identifier), "unexpected token in '.file' directive") || ParseIdentifier(ref keyword))
				return true;
			if (keyword == "md5")
			{
				if (Check(number == -1, "MD5 checksum specified, but no file number"))
					return true;
				if (!mLexer.Is(.Integer) && !mLexer.Is(.BigNum))
					return TokError("unknown token in expression");
				uint8[16] sum = default;
				let high = mLexer.Is(.BigNum) ? Token.mHighValue : 0;
				let low = (uint64)Token.mValue;
				for (int i < 8)
				{
					sum[i] = (uint8)(high >> ((7 - i) * 8));
					sum[i + 8] = (uint8)(low >> ((7 - i) * 8));
				}
				checksum = sum;
				Lex();
			}
			else if (keyword == "source")
			{
				hasSource = true;
				if (Check(number == -1, "source specified, but no file number") ||
					Check(!mLexer.Is(.String), "unexpected token in '.file' directive") || ParseEscapedString(source))
					return true;
			}
			else
				return TokError("unexpected token in '.file' directive");
		}
		if (number == -1)
		{
			mStreamer.EmitFileDirective(fileName);
			return false;
		}
		// The source has debug info of its own.
		if (mContext.mGenDwarf != null)
		{
			mContext.GetDwarfLineTable(0).mHeader.ResetFiles();
			DeleteAndNullify!(mContext.mGenDwarf);
		}
		StringView? sourceText = hasSource ? (StringView?)(StringView)source : null;
		if (number == 0)
		{
			// Upgrade to Version 5 for assembly actions like clang -c a.s.
			if (mContext.mDwarfVersion < 5)
				mContext.mDwarfVersion = 5;
			mStreamer.EmitDwarfFile0Directive(directory, fileName, checksum, sourceText);
		}
		else
		{
			StringView directoryName = directory, name = fileName;
			if (mStreamer.TryEmitDwarfFileDirective((.)number, ref directoryName, ref name, checksum, sourceText) case .Err)
				return Error(location, "file number already allocated");
		}
		// Alert the user if there are some .file directives with MD5 and some not. But only do that once.
		if (!mReportedInconsistentMD5 && !mContext.GetDwarfLineTable(0).mHeader.IsMD5UsageConsistent)
		{
			mReportedInconsistentMD5 = true;
			return Warning(location, "inconsistent use of MD5 checksums");
		}
		return false;
	}

	/// Tells where the next instructions come from.
	bool ParseDirectivePseudoProbe()
	{
		uint64[5] numbers = .();
		for (int i < 5)
		{
			if ((i == 4) && ((numbers[3] & MCPseudoProbe.cHasDiscriminator) == 0))
				break;
			if (!mLexer.Is(.Integer))
				return TokError("expected integer");
			numbers[i] = (.)Token.mValue;
			Lex();
		}
		let inlineStack = scope List<MCInlineSite>();
		uint64 OptionalNumber()
		{
			if (!mLexer.Is(.Integer))
				return 0;
			let result = (uint64)Token.mValue;
			Lex();
			return result;
		}
		while (mLexer.Is(.At))
		{
			Lex();
			let guid = OptionalNumber();
			if (mLexer.Is(.Colon))
				Lex();
			inlineStack.Add(.(guid, OptionalNumber()));
		}
		let location = mLexer.Loc;
		StringView name = default;
		if (ParseIdentifier(ref name))
			return TokError("expected identifier");
		let func = mContext.LookupSymbol(name);
		if (func == null)
			return Error(location, scope $"unknown function '{name}' in '.pseudoprobe' directive");
		if (ParseEOL())
			return true;
		mStreamer.EmitPseudoProbe(numbers[0], numbers[1], numbers[2], numbers[3], numbers[4], inlineStack, func);
		return false;
	}

	bool ParseDirectiveLoc()
	{
		var location = mLexer.Loc;
		if (!mLexer.Is(.Integer))
			return TokError("unexpected token, expected integer");
		let number = (int64)Token.mValue;
		Lex();
		if ((number < 1) && (mContext.mDwarfVersion < 5))
			return Error(location, "file number less than one in '.loc' directive");
		if (!mContext.IsValidDwarfFileNumber(number))
			return Error(location, "unassigned file number in '.loc' directive");
		int64 line = 0, column = 0;
		if (mLexer.Is(.Integer))
		{
			line = (.)Token.mValue;
			if (line < 0)
				return TokError("line number less than zero in '.loc' directive");
			Lex();
		}
		if (mLexer.Is(.Integer))
		{
			column = (.)Token.mValue;
			if (column < 0)
				return TokError("column position less than zero in '.loc' directive");
			Lex();
		}
		var flags = mContext.mCurrentDwarfLoc.mFlags & MCDwarfLoc.cIsStmt;
		int64 isa = 0, discriminator = 0;
		while (!ParseOptionalToken(.EndOfStatement))
		{
			StringView name = default;
			location = mLexer.Loc;
			if (ParseIdentifier(ref name))
				return TokError("unexpected token in '.loc' directive");
			switch (name)
			{
			case "basic_block": flags |= MCDwarfLoc.cBasicBlock;
			case "prologue_end": flags |= MCDwarfLoc.cPrologueEnd;
			case "epilogue_begin": flags |= MCDwarfLoc.cEpilogueBegin;
			case "is_stmt":
				location = mLexer.Loc;
				MCExpr value = null;
				if (ParseExpression(ref value))
					return true;
				let constant = value as MCConstantExpr;
				if (constant == null)
					return Error(location, "is_stmt value not the constant value of 0 or 1");
				if (constant.mValue == 0)
					flags &= ~MCDwarfLoc.cIsStmt;
				else if (constant.mValue == 1)
					flags |= MCDwarfLoc.cIsStmt;
				else
					return Error(location, "is_stmt value not 0 or 1");
			case "isa":
				location = mLexer.Loc;
				MCExpr value = null;
				if (ParseExpression(ref value))
					return true;
				let constant = value as MCConstantExpr;
				if (constant == null)
					return Error(location, "isa number not a constant value");
				isa = constant.mValue;
				if (isa < 0)
					return Error(location, "isa number less than zero");
			case "discriminator":
				if (ParseAbsoluteExpression(ref discriminator))
					return true;
			default: return Error(location, "unknown sub-directive in '.loc' directive");
			}
		}
		mStreamer.EmitDwarfLocDirective(.()
			{
				mFileNum = (.)number, mLine = (.)line, mColumn = (.)column, mFlags = flags, mIsa = (.)isa, mDiscriminator = (.)discriminator
			});
		return false;
	}

	/// Whether definitions and attributes of the symbol have no effect.
	public bool IsDiscarded(StringView name) => mDiscardedSymbols.ContainsAlt(name);

	bool ParseDirectiveReloc()
	{
		MCExpr offset = null;
		MCExpr expr = null;
		if (ParseExpression(ref offset) || ParseComma() || Check(!mLexer.Is(.Identifier), "expected relocation name"))
			return true;
		let location = mLexer.Loc;
		let name = Token.Identifier;
		Lex();
		if (ParseOptionalToken(.Comma))
		{
			let exprLocation = mLexer.Loc;
			if (ParseExpression(ref expr))
				return true;
			if (!expr.EvaluateAsRelocatable(?, null))
				return Error(exprLocation, "expression must be relocatable");
		}
		if (ParseEOL())
			return true;
		mStreamer.EmitRelocDirective(offset, name, expr, location);
		return false;
	}

	bool ParseDirectiveInclude()
	{
		let location = mLexer.Loc;
		let name = scope String();
		if (Check(!mLexer.Is(.String), "expected string in '.include' directive") || ParseEscapedString(name) ||
			Check(!mLexer.Is(.EndOfStatement), "unexpected token in '.include' directive"))
			return true;
		let path = scope String();
		let text = scope String();
		if (!mContext.FindInclude(name, path) || (File.ReadAllText(path, text, true) case .Err))
			return Error(location, scope $"Could not find include file '{name}'");
		// The end of this statement comes after the file.
		let source = mContext.AddSource(path, text);
		mIncludes.Add((source, mSource, mLexer.Loc));
		JumpTo(source, source.Ptr);
		Lex();
		return false;
	}

	bool ParseDirectiveIncbin()
	{
		let location = mLexer.Loc;
		let name = scope String();
		if (Check(!mLexer.Is(.String), "expected string in '.incbin' directive") || ParseEscapedString(name))
			return true;
		int64 skip = 0;
		MCExpr count = null;
		var skipLocation = location;
		var countLocation = location;
		if (ParseOptionalToken(.Comma))
		{
			// The offset can be missing before a size.
			if (!mLexer.Is(.Comma))
			{
				skipLocation = mLexer.Loc;
				if (ParseAbsoluteExpression(ref skip))
					return true;
			}
			if (ParseOptionalToken(.Comma))
			{
				countLocation = mLexer.Loc;
				if (ParseExpression(ref count))
					return true;
			}
		}
		if (ParseEOL())
			return true;
		if (skip < 0)
			return Error(skipLocation, "skip is negative");
		let path = scope String();
		let data = scope List<uint8>();
		if (!mContext.FindInclude(name, path) || (File.ReadAll(path, data) case .Err))
			return Error(location, scope $"Could not find incbin file '{name}'");
		var bytes = Span<uint8>(data.Ptr, data.Count);
		bytes.RemoveFromStart((.)Math.Min(skip, bytes.Length));
		if (count != null)
		{
			if (!count.EvaluateAsAbsolute(let size, mStreamer.Assembler))
				return Error(countLocation, "expected absolute expression");
			if (size < 0)
				return Warning(countLocation, "negative count has no effect");
			bytes.Length = (.)Math.Min(size, bytes.Length);
		}
		mStreamer.EmitBytes(bytes);
		return false;
	}

	bool ParseDirectivePrint(char8* location)
	{
		let token = Token;
		Lex();
		if ((token.mKind != .String) || (token.mText[0] != '"'))
			return Error(location, "expected double quoted string after .print");
		if (ParseEOL())
			return true;
		Console.WriteLine(token.StringContents);
		return false;
	}

	bool ParseDirectiveBase64() => ParseMany(scope () =>
		{
			if (CheckForValidSection())
				return true;
			if (!mLexer.Is(.String))
				return TokError("expected string");
			let text = Token.StringContents;
			if (text.IsEmpty)
				return TokError("expected nonempty string");
			let bytes = scope List<uint8>();
			if (!DecodeBase64(text, bytes))
				return TokError("failed to base64 decode string data");
			mStreamer.EmitBytes((Span<uint8>)bytes);
			Lex();
			return false;
		});

	/// Returns false if text is not valid.
	static bool DecodeBase64(StringView text, List<uint8> bytes)
	{
		if (text.Length % 4 != 0)
			return false;
		for (int i = 0; i < text.Length; i += 4)
		{
			uint32 value = 0;
			var padding = 0;
			for (int j < 4)
			{
				let c = text[i + j];
				uint32 digit;
				if ((c >= 'A') && (c <= 'Z'))
					digit = (.)(c - 'A');
				else if ((c >= 'a') && (c <= 'z'))
					digit = (.)(c - 'a') + 26;
				else if ((c >= '0') && (c <= '9'))
					digit = (.)(c - '0') + 52;
				else if (c == '+')
					digit = 62;
				else if (c == '/')
					digit = 63;
				else if ((c == '=') && (i + 4 == text.Length) && (j >= 2))
				{
					digit = 0;
					padding++;
				}
				else
					return false;
				if ((padding > 0) && (c != '='))
					return false;
				value = (value << 6) | digit;
			}
			for (int j < 3 - padding)
				bytes.Add((uint8)(value >> (16 - 8 * j)));
		}
		return true;
	}

	bool ParseDirectiveLTODiscard()
	{
		ClearAndDeleteItems!(mDiscardedSymbols);
		return ParseMany(scope () =>
			{
				let location = mLexer.Loc;
				StringView name = default;
				if (ParseIdentifier(ref name))
					return Error(location, "expected identifier");
				if (!mDiscardedSymbols.ContainsAlt(name))
					mDiscardedSymbols.Add(new String(name));
				return false;
			});
	}

	bool ParseDirectiveSet(AssignmentKind kind)
	{
		StringView name = default;
		return Check(ParseIdentifier(ref name), "expected identifier") || ParseComma() || ParseAssignment(name, kind);
	}

	bool ParseAssignment(StringView name, AssignmentKind kind)
	{
		let location = mLexer.Loc;
		let allowRedefinition = kind != .Equiv;
		MCExpr value = null;
		if (ParseExpression(ref value))
			return TokError("missing expression");
		if (ParseEOL())
			return true;
		if ((value.mKind == .SymbolRef) && (((MCSymbolRefExpr)value).mSpecifier != 0))
			return Error(location, "relocation specifier not permitted in symbol equating");
		if (name.IsEmpty)
			return Error(location, "expected a symbol reference");

		var symbol = mContext.LookupSymbol(name);
		if (symbol != null)
		{
			if ((symbol.IsVariable || symbol.IsDefined) && (!allowRedefinition || !symbol.mIsRedefinable))
				return Error(location, scope $"redefinition of '{name}'");
			if (symbol.mIsRedefinable)
				symbol = mContext.CloneSymbol(symbol);
		}
		else if (name == ".")
		{
			if (CheckForValidSection())
				return true;
			mStreamer.EmitValueToOffset(value, 0);
			return false;
		}
		else
			symbol = mContext.ParseSymbol(name);
		symbol.mIsRedefinable = allowRedefinition;
		if (symbol.IsCommon)
			return Error(location, scope $"redefinition of '{name}'");
		if (IsDiscarded(name))
			return false;
		if (kind != .LTOSetConditional)
		{
			mStreamer.EmitAssignment(symbol, value);
			return false;
		}
		if (value.mKind != .SymbolRef)
			return Error(location, "expected identifier");
		mStreamer.EmitConditionalAssignment(symbol, (MCSymbolRefExpr)value);
		return false;
	}

	/// Parses a string with the escapes of the GNU assembler.
	public bool ParseEscapedString(String text)
	{
		if (!mLexer.Is(.String))
			return TokError("expected string");
		text.Clear();
		let source = Token.StringContents;
		for (int i = 0; i < source.Length; i++)
		{
			var c = source[i];
			if (c != '\\')
			{
				if ((c == '\n') || (c == '\r'))
				{
					// Two characters are one line break.
					if ((c == '\n') && (i > 0) && (source[i - 1] == '\r'))
						continue;
					Warning(source.Ptr + i, "unterminated string; newline inserted");
				}
				text.Append(c);
				continue;
			}
			if (++i == source.Length)
				return TokError("unexpected backslash at end of string");
			c = source[i];
			if ((c == 'x') || (c == 'X'))
			{
				int value = -1;
				while (i + 1 < source.Length)
				{
					let digit = StringExtras.DigitValue(source[i + 1]);
					if ((digit < 0) || (digit >= 16))
						break;
					value = ((value < 0) ? 0 : ((value * 16) & 0xFF)) + digit;
					i++;
				}
				if (value < 0)
					return TokError("invalid hexadecimal escape sequence");
				text.Append((char8)value);
				continue;
			}
			if ((c >= '0') && (c <= '7'))
			{
				int value = c - '0';
				for (int j < 2)
				{
					if ((i + 1 == source.Length) || (source[i + 1] < '0') || (source[i + 1] > '7'))
						break;
					value = value * 8 + (source[++i] - '0');
				}
				if (value > 255)
					return TokError("invalid octal escape sequence (out of range)");
				text.Append((char8)value);
				continue;
			}
			switch (c)
			{
			case 'b': text.Append('\b');
			case 'f': text.Append('\f');
			case 'n': text.Append('\n');
			case 'r': text.Append('\r');
			case 't': text.Append('\t');
			case '"', '\\': text.Append(c);
			default: return TokError("invalid escape sequence (unrecognized character)");
			}
		}
		Lex();
		return false;
	}

	bool ParseDirectiveAscii(bool zeroTerminated) => ParseMany(scope () =>
		{
			let text = scope String();
			if (CheckForValidSection())
				return true;
			repeat
			{
				if (ParseEscapedString(text))
					return true;
				mStreamer.EmitBytes(text);
			}
			while (!zeroTerminated && mLexer.Is(.String));
			if (zeroTerminated)
				mStreamer.EmitInt8(0);
			return false;
		});

	/// Emits a value of a data directive, unless it does not fit.
	bool EmitDataValue(MCExpr value, int size, char8* location)
	{
		if (let constant = value as MCConstantExpr)
		{
			if (!MathExtras.IsUIntN(8 * size, (.)constant.mValue) && !MathExtras.IsIntN(8 * size, constant.mValue))
				return Error(location, "out of range literal value");
			mStreamer.EmitIntValue((.)constant.mValue, size);
		}
		else
			// This can be a register, which no object can have but the text can.
			mStreamer.EmitValue(value, size);
		return false;
	}

	bool ParseDirectiveValue(int size) => ParseMany(scope () =>
		{
			let location = mLexer.Loc;
			MCExpr value = null;
			return CheckForValidSection() || ParseExpression(ref value) || EmitDataValue(value, size, location);
		});

	bool ParseDirectiveOctaValue() => ParseMany(scope () =>
		{
			if (CheckForValidSection())
				return true;
			let token = Token;
			if ((token.mKind != .Integer) && (token.mKind != .BigNum))
				return TokError("unknown token in expression");
			Lex();
			mStreamer.EmitInt64(token.mValue);
			mStreamer.EmitInt64(token.mHighValue);
			return false;
		});

	bool ParseDirectiveRealValue(FloatKind kind) => ParseMany(scope () =>
		{
			APInt bits = default;
			if (CheckForValidSection() || ParseRealValue(kind, ref bits))
				return true;
			mStreamer.EmitIntValue(bits.ZExtValue, bits.Width / 8);
			return false;
		});

	bool ParseRealValue(FloatKind kind, ref APInt bits)
	{
		let isNegative = mLexer.Is(.Minus);
		if (isNegative || mLexer.Is(.Plus))
			mLexer.Lex();
		if (mLexer.Is(.Error))
			return TokError(scope String(mLexer.mError));
		let text = Token.mText;
		APFloat value;
		if (mLexer.Is(.Identifier))
		{
			if (text.Equals("infinity", true) || text.Equals("inf", true))
				value = APFloat.Infinity(kind);
			else if (text.Equals("nan", true))
				value = APFloat(kind, APInt.SignedMax(kind.SizeInBits));
			else
				return TokError("invalid floating point literal");
		}
		else if (mLexer.Is(.Integer) || mLexer.Is(.Real))
		{
			if (!(APFloat.Parse(kind, text) case .Ok(out value)))
				return TokError("invalid or unsupported floating point literal");
		}
		else
			return TokError("unexpected token in directive");
		if (isNegative)
			value = -value;
		Lex();
		bits = value.mBits;
		return false;
	}

	bool ParseDirectiveSpace()
	{
		MCExpr numBytes = null;
		int64 fill = 0;
		let start = mLexer.Loc;
		if (CheckForValidSection() || ParseExpression(ref numBytes))
			return true;
		if (ParseOptionalToken(.Comma) && ParseAbsoluteExpression(ref fill))
			return true;
		if (ParseEOL())
			return true;
		mContext.mErrorLocation = start;
		mStreamer.EmitFill(numBytes, (.)fill);
		return false;
	}

	bool ParseDirectiveFill()
	{
		let location = mLexer.Loc;
		MCExpr numValues = null;
		int64 size = 1;
		int64 fill = 0;
		let start = mLexer.Loc;
		if (CheckForValidSection() || ParseExpression(ref numValues))
			return true;
		if (ParseOptionalToken(.Comma))
		{
			if (ParseAbsoluteExpression(ref size))
				return true;
			if (ParseOptionalToken(.Comma) && ParseAbsoluteExpression(ref fill))
				return true;
		}
		if (ParseEOL())
			return true;
		if (size < 0)
			return Warning(location, "'.fill' directive with negative size has no effect");
		if (size > 8)
		{
			Warning(location, "'.fill' directive with size greater than 8 has been truncated to 8");
			size = 8;
		}
		if (!MathExtras.IsUIntN(32, (.)fill) && (size > 4))
			Warning(location, "'.fill' directive pattern has been truncated to 32-bits");
		if (let count = numValues as MCConstantExpr)
		{
			if (count.mValue < 0)
				return Warning(location, "'.fill' directive with negative repeat count has no effect");
		}
		mContext.mErrorLocation = start;
		if (size != 0)
			mStreamer.EmitFill(numValues, (int)size, fill);
		return false;
	}

	bool ParseDirectiveOrg()
	{
		MCExpr offset = null;
		int64 fill = 0;
		if (CheckForValidSection() || ParseExpression(ref offset))
			return true;
		if (ParseOptionalToken(.Comma) && ParseAbsoluteExpression(ref fill))
			return true;
		if (ParseEOL())
			return true;
		mStreamer.EmitValueToOffset(offset, (.)fill);
		return false;
	}

	bool ParseDirectiveAlign(bool isPowerOf2, int valueSize)
	{
		let location = mLexer.Loc;
		if (CheckForValidSection())
			return true;
		if (isPowerOf2 && (valueSize == 1) && mLexer.Is(.EndOfStatement))
		{
			Warning(location, "p2align directive with no operand(s) is ignored");
			return ParseEOL();
		}
		int64 alignment = 0;
		int64 fill = 0;
		int64 maxBytes = 0;
		var hasFill = false;
		var hasMaxBytes = false;
		char8* fillLocation = null;
		if (ParseAbsoluteExpression(ref alignment))
			return true;
		if (ParseOptionalToken(.Comma))
		{
			if (!mLexer.Is(.Comma))
			{
				hasFill = true;
				fillLocation = mLexer.Loc;
				if (ParseAbsoluteExpression(ref fill))
					return true;
			}
			if (ParseOptionalToken(.Comma))
			{
				hasMaxBytes = true;
				if (ParseAbsoluteExpression(ref maxBytes))
					return true;
			}
		}
		if (ParseEOL())
			return true;

		if (isPowerOf2)
		{
			if ((alignment < 0) || (alignment >= 32))
				return Error(location, "invalid alignment value");
			alignment = 1L << alignment;
		}
		else
		{
			if (alignment == 0)
				alignment = 1;
			if (!MathExtras.IsPowerOf2((.)alignment))
				return Error(location, "alignment must be a power of 2");
			if (!MathExtras.IsUIntN(32, (.)alignment))
				return Error(location, "alignment must be smaller than 2**32");
		}
		if (hasMaxBytes)
		{
			if (maxBytes < 1)
				return Error(location, "alignment directive can never be satisfied in this many bytes, ignoring maximum bytes expression");
			if (maxBytes >= alignment)
			{
				Warning(location, "maximum bytes expression exceeds alignment and has no effect");
				maxBytes = 0;
			}
		}
		let section = mStreamer.mCurrentSection;
		if (hasFill && (fill != 0) && section.IsBss)
		{
			Warning(fillLocation, scope $"ignoring non-zero fill value in BSS section '{section.mName}'");
			fill = 0;
		}
		if (section.IsText && !hasFill)
			mStreamer.EmitCodeAlignment((.)alignment, (.)maxBytes);
		else
			mStreamer.EmitValueToAlignment((.)alignment, fill, valueSize, (.)maxBytes);
		return false;
	}

	bool ParseDirectiveDCB(StringView name, int size)
	{
		let location = mLexer.Loc;
		int64 count = 0;
		if (CheckForValidSection() || ParseAbsoluteExpression(ref count))
			return true;
		if (count < 0)
		{
			EatToEndOfStatement();
			return Warning(location, scope $"'{name}' directive with negative repeat count has no effect");
		}
		if (ParseComma())
			return true;
		let valueLocation = mLexer.Loc;
		MCExpr value = null;
		if (ParseExpression(ref value))
			return true;
		for (int64 i < count)
		{
			if (EmitDataValue(value, size, valueLocation))
				return true;
		}
		return ParseEOL();
	}

	bool ParseDirectiveRealDCB(StringView name, FloatKind kind)
	{
		let location = mLexer.Loc;
		int64 count = 0;
		if (CheckForValidSection() || ParseAbsoluteExpression(ref count))
			return true;
		if (count < 0)
		{
			EatToEndOfStatement();
			return Warning(location, scope $"'{name}' directive with negative repeat count has no effect");
		}
		APInt bits = default;
		if (ParseComma() || ParseRealValue(kind, ref bits) || ParseEOL())
			return true;
		for (int64 i < count)
			mStreamer.EmitIntValue(bits.ZExtValue, bits.Width / 8);
		return false;
	}

	bool ParseDirectiveDS(StringView name, int size)
	{
		let location = mLexer.Loc;
		int64 count = 0;
		if (CheckForValidSection() || ParseAbsoluteExpression(ref count) || ParseEOL())
			return true;
		if (count < 0)
			return Warning(location, scope $"'{name}' directive with negative repeat count has no effect");
		mStreamer.EmitZeros((.)(count * size));
		return false;
	}

	bool ParseDirectiveLEB128(bool isSigned)
	{
		if (CheckForValidSection())
			return true;
		return ParseMany(scope () =>
			{
				MCExpr value = null;
				if (ParseExpression(ref value))
					return true;
				if (isSigned)
					mStreamer.EmitSLEB128Value(value);
				else
					mStreamer.EmitULEB128Value(value);
				return false;
			});
	}

	bool ParseDirectiveGlobal() => ParseMany(scope () =>
		{
			let location = mLexer.Loc;
			StringView name = default;
			if (ParseIdentifier(ref name))
				return Error(location, "expected identifier");
			if (IsDiscarded(name))
				return false;
			let symbol = mContext.ParseSymbol(name);
			if (symbol.mIsTemporary)
				return Error(location, "non-local symbol required");
			mStreamer.EmitSymbolAttribute(symbol, .Global);
			return false;
		});

	bool ParseDirectiveComm(bool isLocal)
	{
		let location = mLexer.Loc;
		if (CheckForValidSection())
			return true;
		MCSymbol symbol = null;
		int64 size = 0;
		int64 alignment = 1;
		if (ParseSymbol(ref symbol))
			return TokError("expected identifier in directive");
		if (ParseComma() || ParseAbsoluteExpression(ref size))
			return true;
		if (ParseOptionalToken(.Comma))
		{
			let alignmentLocation = mLexer.Loc;
			if (isLocal && !mContext.IsCOFF)
				return TokError("alignment not supported on this target");
			if (ParseAbsoluteExpression(ref alignment))
				return true;
			if (!isLocal && mContext.IsCOFF)
				alignment = 1L << (alignment & 63);
			else if (!MathExtras.IsPowerOf2((.)alignment))
				return Error(alignmentLocation, "alignment must be a power of 2");
		}
		if (ParseEOL())
			return true;
		if (size < 0)
			return Error(location, "size must be non-negative");
		symbol.RedefineIfPossible();
		if (symbol.IsDefined || symbol.IsVariable)
			return Error(location, "invalid symbol redefinition");
		if (isLocal)
			mStreamer.EmitLocalCommonSymbol(symbol, (.)size, (.)alignment);
		else
			mStreamer.EmitCommonSymbol(symbol, (.)size, (.)alignment);
		return false;
	}

	/// Parses a register name or a DWARF register number.
	bool ParseDwarfRegister(ref int64 register)
	{
		if (mLexer.Is(.Integer))
			return ParseAbsoluteExpression(ref register);
		let location = mLexer.Loc;
		MCRegister parsed = 0;
		if (mTarget.ParseRegister(ref parsed))
			return true;
		register = mContext.mRegisterInfo.GetDwarfRegNum(parsed);
		return (register < 0) && Error(location, "the register has no DWARF number");
	}

	bool ParseCFIDirective(StringView name, char8* location)
	{
		int64 register = 0;
		int64 register2 = 0;
		int64 offset = 0;
		mixin Register()
		{
			if (ParseDwarfRegister(ref register) || ParseEOL())
				return true;
		}
		mixin Offset()
		{
			if (ParseAbsoluteExpression(ref offset) || ParseEOL())
				return true;
		}
		mixin RegisterAndOffset()
		{
			if (ParseDwarfRegister(ref register) || ParseComma() || ParseAbsoluteExpression(ref offset) || ParseEOL())
				return true;
		}

		switch (name)
		{
		case ".cfi_sections":
			bool hasEHFrame = false, hasDebugFrame = false;
			while (!ParseOptionalToken(.EndOfStatement))
			{
				StringView section = default;
				if (ParseIdentifier(ref section))
					return TokError("expected .eh_frame, .debug_frame, or .sframe");
				if (section == ".eh_frame")
					hasEHFrame = true;
				else if (section == ".debug_frame")
					hasDebugFrame = true;
				else
					return Error(location, scope $"unwind information in {section} is not supported");
				if (!mLexer.Is(.EndOfStatement) && ParseComma())
					return true;
			}
			mStreamer.EmitCFISections(hasEHFrame, hasDebugFrame);
		case ".cfi_startproc":
			StringView simple = default;
			if (!mLexer.Is(.EndOfStatement) && Check(ParseIdentifier(ref simple) || (simple != "simple"), "unexpected token"))
				return true;
			if (ParseEOL() || CheckForValidSection())
				return true;
			// Upstream reports problems with it at the next token.
			mContext.mErrorLocation = mLexer.Loc;
			mStreamer.EmitCFIStartProc(!simple.IsEmpty);
		case ".cfi_endproc":
			if (ParseEOL())
				return true;
			mStreamer.EmitCFIEndProc();
		case ".cfi_def_cfa":
			RegisterAndOffset!();
			mStreamer.EmitCFIDefCfa((.)register, offset);
		case ".cfi_def_cfa_offset":
			Offset!();
			mStreamer.EmitCFIDefCfaOffset(offset);
		case ".cfi_adjust_cfa_offset":
			Offset!();
			mStreamer.EmitCFIAdjustCfaOffset(offset);
		case ".cfi_def_cfa_register":
			Register!();
			mStreamer.EmitCFIDefCfaRegister((.)register);
		case ".cfi_offset":
			RegisterAndOffset!();
			mStreamer.EmitCFIOffset((.)register, offset);
		case ".cfi_rel_offset":
			RegisterAndOffset!();
			mStreamer.EmitCFIRelOffset((.)register, offset);
		case ".cfi_val_offset":
			RegisterAndOffset!();
			mStreamer.EmitCFIValOffset((.)register, offset);
		case ".cfi_window_save":
			if (ParseEOL())
				return true;
			mStreamer.EmitCFIWindowSave();
		case ".cfi_llvm_def_aspace_cfa":
			int64 addressSpace = 0;
			if (ParseDwarfRegister(ref register) || ParseComma() || ParseAbsoluteExpression(ref offset) || ParseComma() ||
				ParseAbsoluteExpression(ref addressSpace) || ParseEOL())
				return true;
			mStreamer.EmitCFIDefAspaceCfa((.)register, offset, addressSpace);
		case ".cfi_label":
			StringView label = default;
			if (ParseIdentifier(ref label))
				return TokError("expected identifier");
			if (ParseEOL())
				return true;
			mStreamer.EmitCFILabelDirective(mContext.ParseSymbol(label));
		case ".cfi_personality", ".cfi_lsda":
			if (ParseAbsoluteExpression(ref offset))
				return true;
			if (offset == MCDwarf.DW_EH_PE_omit)
				return ParseEOL();
			let format = offset & 15;
			if (((offset & ~0xFF) != 0) || ((format != MCDwarf.DW_EH_PE_absptr) && (format != MCDwarf.DW_EH_PE_udata2) && (format != MCDwarf.DW_EH_PE_udata4) &&
				(format != MCDwarf.DW_EH_PE_udata8) && (format != MCDwarf.DW_EH_PE_sdata2) && (format != MCDwarf.DW_EH_PE_sdata4) &&
				(format != MCDwarf.DW_EH_PE_sdata8) && (format != MCDwarf.DW_EH_PE_signed)) || (((offset & 0x70) != MCDwarf.DW_EH_PE_absptr) && ((offset & 0x70) != MCDwarf.DW_EH_PE_pcrel)))
				return Error(location, "unsupported encoding.");
			MCSymbol symbol = null;
			if (ParseComma() || Check(ParseSymbol(ref symbol), "expected identifier in directive") || ParseEOL())
				return true;
			if (name == ".cfi_personality")
				mStreamer.EmitCFIPersonality(symbol, (.)offset);
			else
				mStreamer.EmitCFILsda(symbol, (.)offset);
		case ".cfi_remember_state":
			if (ParseEOL())
				return true;
			mStreamer.EmitCFIRememberState();
		case ".cfi_restore_state":
			if (ParseEOL())
				return true;
			mStreamer.EmitCFIRestoreState();
		case ".cfi_same_value":
			Register!();
			mStreamer.EmitCFISameValue((.)register);
		case ".cfi_restore":
			Register!();
			mStreamer.EmitCFIRestore((.)register);
		case ".cfi_undefined":
			Register!();
			mStreamer.EmitCFIUndefined((.)register);
		case ".cfi_return_column":
			Register!();
			mStreamer.EmitCFIReturnColumn((.)register);
		case ".cfi_register":
			if (ParseDwarfRegister(ref register) || ParseComma() || ParseDwarfRegister(ref register2) || ParseEOL())
				return true;
			mStreamer.EmitCFIRegister((.)register, (.)register2);
		case ".cfi_signal_frame":
			if (ParseEOL())
				return true;
			mStreamer.EmitCFISignalFrame();
		case ".cfi_escape":
			let bytes = scope List<uint8>();
			repeat
			{
				if (ParseAbsoluteExpression(ref offset))
					return true;
				bytes.Add((.)offset);
			}
			while (ParseOptionalToken(.Comma));
			mStreamer.EmitCFIEscape(.(bytes.Ptr, bytes.Count));
		default:
			return Error(location, scope $"unknown or unsupported directive '{name}'");
		}
		return false;
	}

	/// Starts a conditional block. Returns whether its condition has to be evaluated.
	bool PushCondition()
	{
		mConditions.Add(mCondition);
		mCondition.mCondition = .If;
		if (!mCondition.mIgnore)
			return true;
		EatToEndOfStatement();
		return false;
	}

	void SetCondition(bool isMet)
	{
		mCondition.mIsMet = isMet;
		mCondition.mIgnore = !isMet;
	}

	bool ParseDirectiveIf(StringView name)
	{
		if (!PushCondition())
			return false;
		int64 value = 0;
		if (ParseAbsoluteExpression(ref value) || ParseEOL())
			return true;
		switch (name)
		{
		case ".ifeq": SetCondition(value == 0);
		case ".ifge": SetCondition(value >= 0);
		case ".ifgt": SetCondition(value > 0);
		case ".ifle": SetCondition(value <= 0);
		case ".iflt": SetCondition(value < 0);
		default: SetCondition(value != 0);
		}
		return false;
	}

	bool ParseDirectiveIfb(bool expectBlank)
	{
		if (!PushCondition())
			return false;
		let text = ParseStringToEndOfStatement();
		if (ParseEOL())
			return true;
		SetCondition(expectBlank == text.IsEmpty);
		return false;
	}

	bool ParseDirectiveIfc(bool expectEqual)
	{
		if (!PushCondition())
			return false;
		var a = ParseStringToComma();
		if (ParseComma())
			return true;
		var b = ParseStringToEndOfStatement();
		if (ParseEOL())
			return true;
		a.Trim();
		b.Trim();
		SetCondition(expectEqual == (a == b));
		return false;
	}

	bool ParseDirectiveIfeqs(StringView name)
	{
		if (!PushCondition())
			return false;
		StringView[2] texts = .();
		for (int i < 2)
		{
			if ((i == 1) && !ParseOptionalToken(.Comma))
				return TokError(scope $"expected comma after first string for '{name}' directive");
			if (!mLexer.Is(.String))
				return TokError(scope $"expected string parameter for '{name}' directive");
			texts[i] = Token.StringContents;
			Lex();
		}
		SetCondition((name == ".ifeqs") == (texts[0] == texts[1]));
		return false;
	}

	bool ParseDirectiveIfdef(bool expectDefined)
	{
		if (!PushCondition())
			return false;
		StringView name = default;
		if (Check(ParseIdentifier(ref name), "expected identifier after '.ifdef'") || ParseEOL())
			return true;
		let symbol = mContext.LookupSymbol(name);
		SetCondition(expectDefined == ((symbol != null) && symbol.IsDefined));
		return false;
	}

	/// Whether the block that contains the current one is skipped.
	bool IsOuterIgnored => !mConditions.IsEmpty && mConditions.Back.mIgnore;

	bool ParseDirectiveElseIf(char8* location)
	{
		if ((mCondition.mCondition != .If) && (mCondition.mCondition != .ElseIf))
			return Error(location, "Encountered a .elseif that doesn't follow an .if or  an .elseif");
		mCondition.mCondition = .ElseIf;
		if (IsOuterIgnored || mCondition.mIsMet)
		{
			mCondition.mIgnore = true;
			EatToEndOfStatement();
			return false;
		}
		int64 value = 0;
		if (ParseAbsoluteExpression(ref value) || ParseEOL())
			return true;
		SetCondition(value != 0);
		return false;
	}

	bool ParseDirectiveElse(char8* location)
	{
		if (ParseEOL())
			return true;
		if ((mCondition.mCondition != .If) && (mCondition.mCondition != .ElseIf))
			return Error(location, "Encountered a .else that doesn't follow  an .if or an .elseif");
		mCondition.mCondition = .Else;
		mCondition.mIgnore = IsOuterIgnored || mCondition.mIsMet;
		return false;
	}

	bool ParseDirectiveEndIf(char8* location)
	{
		if (ParseEOL())
			return true;
		if ((mCondition.mCondition == .None) || mConditions.IsEmpty)
			return Error(location, "Encountered a .endif that doesn't follow an .if or .else");
		mCondition = mConditions.PopBack();
		return false;
	}

	void JumpTo(StringView source, char8* location)
	{
		mSource = source;
		mLexer.SetBuffer(source, location);
	}

	static bool IsIdentifierChar(char8 c) => ((c >= '0') && (c <= '9')) || ((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (c == '_') ||
		(c == '$') || (c == '.');

	/// The end of a string in angle brackets that starts at location, or null.
	static char8* FindAngleBracketEnd(char8* location)
	{
		var c = location;
		while ((*c != '>') && (*c != '\n') && (*c != '\r') && (*c != '\0'))
		{
			if (*c == '!')
				c++;
			c++;
		}
		return (*c == '>') ? (c + 1) : null;
	}

	/// Appends the body of macro with the names of parameters replaced by arguments.
	void ExpandMacro(String strBuffer, MCAsmMacro macro, Span<MCAsmMacro.Parameter> parameters, Span<MCAsmMacro.Argument> arguments,
		bool enableAtPseudoVariable)
	{
		void AppendArgument(int index)
		{
			for (let token in arguments[index])
			{
				if (mAltMacroMode && (token.mKind == .Integer) && token.mText.StartsWith('%'))
					token.IntValue.ToString(strBuffer);
				else if (mAltMacroMode && (token.mKind == .String) && token.mText.StartsWith('<'))
				{
					let text = token.StringContents;
					for (int i = 0; i < text.Length; i++)
					{
						if ((text[i] == '!') && (i + 1 < text.Length))
							i++;
						strBuffer.Append(text[i]);
					}
				}
				else if ((token.mKind != .String) || parameters[index].mVararg)
					strBuffer.Append(token.mText);
				else
					strBuffer.Append(token.StringContents);
			}
		}

		int FindParameter(StringView name)
		{
			for (let parameter in parameters)
			{
				if (parameter.mName == name)
					return @parameter.Index;
			}
			return -1;
		}

		let body = macro.mBody;
		let end = body.Length;
		int i = 0;
		while (i != end)
		{
			if ((body[i] == '\\') && (i + 1 != end))
			{
				if (enableAtPseudoVariable && (body[i + 1] == '@'))
				{
					mNumInstantiations.ToString(strBuffer);
					i += 2;
					continue;
				}
				if (body[i + 1] == '+')
				{
					macro.mCount.ToString(strBuffer);
					i += 2;
					continue;
				}
				if ((body[i + 1] == '(') && (i + 2 < end) && (body[i + 2] == ')'))
				{
					i += 3;
					continue;
				}
				let start = ++i;
				while ((i != end) && IsIdentifierChar(body[i]))
					i++;
				let name = body.Substring(start, i - start);
				if (mAltMacroMode && (i != end) && (body[i] == '&'))
					i++;
				let index = FindParameter(name);
				if (index < 0)
					strBuffer..Append('\\').Append(name);
				else
					AppendArgument(index);
				continue;
			}
			if (!IsIdentifierChar(body[i]))
			{
				strBuffer.Append(body[i++]);
				continue;
			}
			let start = i;
			while ((++i != end) && IsIdentifierChar(body[i]))
			{
			}
			let word = body.Substring(start, i - start);
			let index = mAltMacroMode ? FindParameter(word) : -1;
			if (index < 0)
			{
				strBuffer.Append(word);
				continue;
			}
			AppendArgument(index);
			if ((i != end) && (body[i] == '&'))
				i++;
		}
		macro.mCount++;
	}

	static bool IsOperator(AsmToken.Kind kind)
	{
		switch (kind)
		{
		case .Plus, .Minus, .Tilde, .Slash, .Star, .Dot, .Equal, .EqualEqual, .Pipe, .PipePipe, .Caret, .Amp, .AmpAmp, .Exclaim, .ExclaimEqual, .Less,
			.LessEqual, .LessLess, .LessGreater, .Greater, .GreaterEqual, .GreaterGreater:
			return true;
		default:
			return false;
		}
	}

	bool ParseMacroArgument(MCAsmMacro.Argument argument, bool isVararg)
	{
		if (isVararg)
		{
			if (!mLexer.Is(.EndOfStatement))
				argument.Add(.(.String, ParseStringToEndOfStatement()));
			return false;
		}
		// Spaces separate arguments, except around operators and in parentheses.
		let skipSpace = mLexer.mSkipSpace;
		mLexer.mSkipSpace = false;
		defer { mLexer.mSkipSpace = skipSpace; }
		int depth = 0;
		while (true)
		{
			if (mLexer.Is(.Eof) || mLexer.Is(.Equal))
				return TokError("unexpected token in macro instantiation");
			if (depth == 0)
			{
				if (mLexer.Is(.Comma))
					break;
				let hadSpace = ParseOptionalToken(.Space);
				if (IsOperator(mLexer.Kind))
				{
					argument.Add(Token);
					mLexer.Lex();
					ParseOptionalToken(.Space);
					continue;
				}
				if (hadSpace)
					break;
			}
			if (mLexer.Is(.EndOfStatement))
				break;
			if (mLexer.Is(.LParen))
				depth++;
			else if (mLexer.Is(.RParen) && (depth != 0))
				depth--;
			argument.Add(Token);
			mLexer.Lex();
		}
		return (depth != 0) && TokError("unbalanced parentheses in macro argument");
	}

	/// Parses the arguments of macro, or any number of them if it is null.
	bool ParseMacroArguments(MCAsmMacro macro, List<MCAsmMacro.Argument> arguments)
	{
		let numParameters = (macro != null) ? macro.mParameters.Count : 0;
		for (int i < numParameters)
			arguments.Add(new .());
		var hasNames = false;
		for (int position = 0; (numParameters == 0) || (position < numParameters); position++)
		{
			let location = mLexer.Loc;
			StringView name = default;
			if (mLexer.Is(.Identifier))
			{
				AsmToken[1] next = ?;
				mLexer.PeekTokens(.(&next, 1));
				if (next[0].mKind == .Equal)
				{
					ParseIdentifier(ref name);
					Lex();
					hasNames = true;
				}
			}
			if (hasNames && name.IsEmpty)
				return Error(location, "cannot mix positional and keyword arguments");

			let value = new MCAsmMacro.Argument();
			var isValueOwned = true;
			defer
			{
				if (isValueOwned)
					delete value;
			}
			let start = mLexer.Loc;
			char8* bracketEnd = (mAltMacroMode && mLexer.Is(.Less)) ? FindAngleBracketEnd(start) : null;
			if (mAltMacroMode && mLexer.Is(.Percent))
			{
				Lex();
				int64 number = 0;
				if (ParseAbsoluteExpression(ref number))
					return true;
				value.Add(.(.Integer, .(start, mLexer.Loc - start), (.)number));
			}
			else if (bracketEnd != null)
			{
				JumpTo(mSource, bracketEnd);
				Lex();
				value.Add(.(.String, .(start, bracketEnd - start)));
			}
			else if (ParseMacroArgument(value, (position < numParameters) && macro.mParameters[position].mVararg))
				return true;

			int index = position;
			if (!name.IsEmpty)
			{
				index = -1;
				for (int i < numParameters)
				{
					if (macro.mParameters[i].mName == name)
						index = i;
				}
				if (index < 0)
					return Error(location, (macro != null) ? scope:: $"parameter named '{name}' does not exist for macro '{macro.mName}'" : "unexpected '='");
			}
			if (!value.IsEmpty)
			{
				while (arguments.Count <= index)
					arguments.Add(new .());
				delete arguments[index];
				arguments[index] = value;
				isValueOwned = false;
			}
			if (mLexer.Is(.EndOfStatement))
			{
				var failed = false;
				for (int i < numParameters)
				{
					if (!arguments[i].IsEmpty)
						continue;
					let parameter = macro.mParameters[i];
					if (parameter.mRequired)
						failed |= Error(mLexer.Loc, scope $"missing value for required parameter '{parameter.mName}' in macro '{macro.mName}'");
					arguments[i].AddRange(parameter.mDefault);
				}
				return failed;
			}
			ParseOptionalToken(.Comma);
		}
		return TokError("too many positional arguments");
	}

	/// Continues with text, and after it with the current token.
	void EnterInstantiation(StringView text)
	{
		mActiveMacros.Add(.() { mExitSource = mSource, mExitLocation = mLexer.Loc, mLocation = mStatementLocation, mConditionDepth = mConditions.Count });
		let source = mContext.AddSource("<instantiation>", text);
		JumpTo(source, source.Ptr);
		Lex();
	}

	bool HandleMacroEntry(MCAsmMacro macro)
	{
		if (mActiveMacros.Count == mContext.mMaxMacroNesting)
			return TokError(scope $"macros cannot be nested more than {mContext.mMaxMacroNesting} levels deep.");
		let arguments = scope List<MCAsmMacro.Argument>();
		defer { ClearAndDeleteItems!(arguments); }
		if (ParseMacroArguments(macro, arguments))
			return true;
		if (arguments.Count != macro.mParameters.Count)
			return TokError("Wrong number of arguments");
		let text = scope String();
		ExpandMacro(text, macro, macro.mParameters, arguments, true);
		text.Append(".endmacro\n");
		mNumInstantiations++;
		EnterInstantiation(text);
		return false;
	}

	void HandleMacroExit()
	{
		let instantiation = mActiveMacros.PopBack();
		JumpTo(instantiation.mExitSource, instantiation.mExitLocation);
		Lex();
		ParseOptionalToken(.EndOfStatement);
	}

	bool ParseDirectiveMacro(char8* location)
	{
		StringView name = default;
		if (ParseIdentifier(ref name))
			return TokError("expected identifier in '.macro' directive");
		ParseOptionalToken(.Comma);
		let parameters = scope List<MCAsmMacro.Parameter>();
		defer { ClearAndDeleteItems!(parameters); }
		while (!mLexer.Is(.EndOfStatement))
		{
			if (!parameters.IsEmpty && parameters.Back.mVararg)
				return TokError(scope $"vararg parameter '{parameters.Back.mName}' should be the last parameter");
			let parameter = new MCAsmMacro.Parameter();
			parameters.Add(parameter);
			if (ParseIdentifier(ref parameter.mName))
				return TokError("expected identifier in '.macro' directive");
			for (let other in parameters)
			{
				if ((other != parameter) && (other.mName == parameter.mName))
					return TokError(scope $"macro '{name}' has multiple parameters named '{parameter.mName}'");
			}
			if (ParseOptionalToken(.Colon))
			{
				let qualifierLocation = mLexer.Loc;
				StringView qualifier = default;
				if (ParseIdentifier(ref qualifier))
					return Error(qualifierLocation, scope $"missing parameter qualifier for '{parameter.mName}' in macro '{name}'");
				if (qualifier == "req")
					parameter.mRequired = true;
				else if (qualifier == "vararg")
					parameter.mVararg = true;
				else
					return Error(qualifierLocation, scope $"{qualifier} is not a valid parameter qualifier for '{parameter.mName}' in macro '{name}'");
			}
			if (mLexer.Is(.Equal))
			{
				Lex();
				if (ParseMacroArgument(parameter.mDefault, false))
					return true;
			}
			ParseOptionalToken(.Comma);
		}

		// The body goes up to the matching .endm.
		mLexer.Lex();
		let start = mLexer.Loc;
		char8* end = null;
		int depth = 0;
		while (true)
		{
			while (mLexer.Is(.Error))
				mLexer.Lex();
			if (mLexer.Is(.Eof))
				return Error(location, "no matching '.endmacro' in definition");
			if (mLexer.Is(.Identifier))
			{
				let word = Token.mText;
				if ((word == ".endm") || (word == ".endmacro"))
				{
					if (depth == 0)
					{
						end = mLexer.Loc;
						mLexer.Lex();
						if (!mLexer.Is(.EndOfStatement))
							return TokError(scope $"unexpected token in '{word}' directive");
						break;
					}
					depth--;
				}
				else if (word == ".macro")
					depth++;
			}
			EatToEndOfStatement();
		}
		if (mContext.LookupMacro(name) != null)
			return Error(location, scope $"macro '{name}' is already defined");
		let macro = new MCAsmMacro(name, .(start, end - start));
		macro.mParameters.AddRange(parameters);
		parameters.Clear();
		mContext.DefineMacro(macro);
		return false;
	}

	bool ParseDirectiveExitMacro()
	{
		if (ParseEOL())
			return true;
		if (mActiveMacros.IsEmpty)
			return TokError("unexpected '.exitm' in file, no current macro definition");
		// Leaves the conditional blocks of the macro, too.
		while (mConditions.Count != mActiveMacros.Back.mConditionDepth)
			mCondition = mConditions.PopBack();
		HandleMacroExit();
		return false;
	}

	bool ParseDirectivePurgeMacro(char8* location)
	{
		StringView name = default;
		if (Check(ParseIdentifier(ref name), "expected identifier in '.purgem' directive") || ParseEOL())
			return true;
		if (mContext.LookupMacro(name) == null)
			return Error(location, scope $"macro '{name}' is not defined");
		mContext.UndefineMacro(name);
		return false;
	}

	/// The lines up to the matching .endr, or null after an error.
	MCAsmMacro ParseMacroLikeBody(char8* location)
	{
		let start = mLexer.Loc;
		int depth = 0;
		while (true)
		{
			if (mLexer.Is(.Eof))
			{
				Error(location, "no matching '.endr' in definition");
				return null;
			}
			if (mLexer.Is(.Identifier))
			{
				switch (Token.mText)
				{
				case ".rep", ".rept", ".irp", ".irpc":
					depth++;
				case ".endr":
					if (depth == 0)
					{
						let body = new MCAsmMacro("", .(start, mLexer.Loc - start));
						mMacroLikeBodies.Add(body);
						Lex();
						if (mLexer.Is(.EndOfStatement))
							return body;
						TokError("expected newline");
						return null;
					}
					depth--;
				}
			}
			EatToEndOfStatement();
		}
	}

	bool ParseDirectiveRept(StringView name, char8* location)
	{
		int64 count = 0;
		if (ParseAbsoluteExpression(ref count) || Check(count < 0, "Count is negative") || ParseEOL())
			return true;
		let body = ParseMacroLikeBody(location);
		if (body == null)
			return true;
		let text = scope String();
		for (int64 i < count)
			ExpandMacro(text, body, default, default, false);
		EnterInstantiation(text..Append(".endr\n"));
		return false;
	}

	bool ParseDirectiveIrp(char8* location)
	{
		let parameter = scope MCAsmMacro.Parameter();
		let arguments = scope List<MCAsmMacro.Argument>();
		defer { ClearAndDeleteItems!(arguments); }
		if (Check(ParseIdentifier(ref parameter.mName), "expected identifier in '.irp' directive") || ParseComma() ||
			ParseMacroArguments(null, arguments) || ParseEOL())
			return true;
		let body = ParseMacroLikeBody(location);
		if (body == null)
			return true;
		let text = scope String();
		var parameters = MCAsmMacro.Parameter[1](parameter);
		for (var argument in arguments)
			ExpandMacro(text, body, .(&parameters, 1), .(&argument, 1), true);
		EnterInstantiation(text..Append(".endr\n"));
		return false;
	}

	bool ParseDirectiveIrpc(char8* location)
	{
		let parameter = scope MCAsmMacro.Parameter();
		let arguments = scope List<MCAsmMacro.Argument>();
		defer { ClearAndDeleteItems!(arguments); }
		if (Check(ParseIdentifier(ref parameter.mName), "expected identifier in '.irpc' directive") || ParseComma() ||
			ParseMacroArguments(null, arguments))
			return true;
		if ((arguments.Count != 1) || (arguments[0].Count != 1))
			return TokError("unexpected token in '.irpc' directive");
		if (ParseEOL())
			return true;
		let body = ParseMacroLikeBody(location);
		if (body == null)
			return true;
		let values = (arguments[0][0].mKind == .String) ? arguments[0][0].StringContents : arguments[0][0].mText;
		let text = scope String();
		var parameters = MCAsmMacro.Parameter[1](parameter);
		for (int i < values.Length)
		{
			var argument = scope MCAsmMacro.Argument();
			argument.Add(.(.Identifier, values.Substring(i, 1)));
			ExpandMacro(text, body, .(&parameters, 1), .(&argument, 1), true);
		}
		EnterInstantiation(text..Append(".endr\n"));
		return false;
	}
}
