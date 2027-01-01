// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/AsmParser/X86AsmParser.cpp for Intel syntax, without those for MASM and inline assembly of Microsoft
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86AsmParser
{
	static bool IsVector(MCRegister register) => X86.IsXMMReg(register) || X86.IsYMMReg(register) || X86.IsZMMReg(register);

	/// Reads the register at the current token, if there is one. Returns false otherwise, or after an error in the number of an FPU register.
	bool TryParseRegister(out MCRegister register)
	{
		register = 0;
		if (!Lexer.Is(.Identifier))
			return false;
		register = FindRegister(Token.mText);
		if ((register == 0) || CheckRegisterMode(register, Token.mText, Lexer.Loc))
			return false;
		mParser.Lex();
		return !ParseStackIndex(ref register);
	}

	/// Operators with a name. isError is set if there is one that cannot be here.
	bool ParseNamedOperator(X86IntelExpression expression, out bool isError)
	{
		isError = false;
		let location = Lexer.Loc;
		let text = Token.mText;
		// A named operator should be either lower or upper case, but not a mix...
		let name = scope String(text)..ToLower();
		if ((name != text) && (scope String(text)..ToUpper() != text))
			return false;
		StringView message;
		switch (name)
		{
		case "not": message = expression.OnNot();
		case "or": message = expression.OnBinary(.Or);
		case "shl": message = expression.OnBinary(.LShift);
		case "shr": message = expression.OnBinary(.RShift);
		case "xor": message = expression.OnBinary(.Xor);
		case "and": message = expression.OnBinary(.And);
		case "mod": message = expression.OnBinary(.Mod);
		case "offset":
			mParser.Lex();
			let start = Lexer.Loc;
			MCExpr value = null;
			if ((!Lexer.Is(.Identifier) && !Lexer.Is(.String)) || mParser.ParsePrimaryExpr(ref value))
			{
				isError = true;
				mParser.Error(start, "unexpected token!");
				return true;
			}
			message = expression.OnOffset(value);
			if (!message.IsEmpty)
				isError = mParser.Error(location, message);
			return true;
		default:
			return false;
		}
		mParser.Lex();
		if (!message.IsEmpty)
			isError = ExpressionError(location, message);
		return true;
	}

	/// location is that of the token with the error, which may be behind the lexer already.
	bool ExpressionError(char8* location, StringView message) =>
		mParser.Error((message == X86IntelExpression.cUnknownToken) ? Lexer.Loc : location, message);

	bool ParseIntelExpression(X86IntelExpression expression)
	{
		while (true)
		{
			let token = Token;
			let location = token.Loc;
			StringView message = default;
			switch (token.mKind)
			{
			case .Error:
				return mParser.Error(Lexer.mErrorLoc, Lexer.mError);
			case .Real:
				// DotOperator: [ebx].0
				var digits = token.mText;
				if (digits.StartsWith('.'))
					digits.RemoveFromStart(1);
				if (!(int64.Parse(digits) case .Ok(let offset)))
					return mParser.Error(location, "Unexpected offset");
				if (!expression.IsComplete)
					return mParser.Error(location, "unknown token in expression");
				expression.AddOffset(offset);
				mParser.Lex();
				continue;
			case .String, .At, .Identifier:
				if (TryParseRegister(let register))
				{
					message = expression.OnRegister(register);
					if (!message.IsEmpty)
						return ExpressionError(location, message);
					continue;
				}
				if (mParser.HasPendingError)
					return true;
				// Operator synonymous ("not", "or" etc.)
				if ((token.mKind == .Identifier) && ParseNamedOperator(expression, let isError))
				{
					if (isError)
						return true;
					continue;
				}
				// Symbol reference, when parsing assembly content
				MCExpr value = null;
				if (mParser.ParsePrimaryExpr(ref value))
					return mParser.Error(Lexer.Loc, "Unexpected identifier!");
				message = expression.OnIdentifier(value);
				if (!message.IsEmpty)
					return ExpressionError(location, message);
				continue;
			case .Integer:
				mParser.Lex();
				// Look for 'b' or 'f' following an Integer as a directional label
				let direction = Lexer.Is(.Identifier) ? Token.mText : "";
				if ((direction == "f") || (direction == "b"))
				{
					let symbol = mParser.mContext.GetDirectionalLocalSymbol(token.IntValue, direction == "b");
					if ((direction == "b") && symbol.IsUndefined)
						return mParser.Error(location, "invalid reference to undefined symbol");
					message = expression.OnIdentifier(MCSymbolRefExpr.Create(symbol, mParser.mContext));
					if (message.IsEmpty)
						mParser.Lex();
				}
				else
					message = expression.OnInteger(token.IntValue);
				if (!message.IsEmpty)
					return ExpressionError(location, message);
				continue;
			case .Plus: message = expression.OnPlus();
			case .Minus: message = expression.OnMinus();
			case .Tilde: message = expression.OnNot();
			case .Star: message = expression.OnBinary(.Multiply);
			case .Slash: message = expression.OnBinary(.Divide);
			case .Percent: message = expression.OnBinary(.Mod);
			case .Pipe: message = expression.OnBinary(.Or);
			case .Caret: message = expression.OnBinary(.Xor);
			case .Amp: message = expression.OnBinary(.And);
			case .LessLess: message = expression.OnBinary(.LShift);
			case .GreaterGreater: message = expression.OnBinary(.RShift);
			case .LBrac: message = expression.OnLBrac();
			case .RBrac: message = expression.OnRBrac();
			case .LParen: message = expression.OnLParen();
			case .RParen: message = expression.OnRParen();
			default:
				if (expression.IsComplete)
					return false;
				message = "unknown token in expression";
			}
			if (!message.IsEmpty)
				return ExpressionError(location, message);
			mParser.Lex();
		}
	}

	/// Parses the size in front of memory, such as dword ptr. size is 0 if there is none.
	bool ParseMemoryOperandSize(out int32 size)
	{
		size = 0;
		switch (Token.mText)
		{
		case "BYTE", "byte": size = 8;
		case "WORD", "word": size = 16;
		case "DWORD", "dword", "FLOAT", "float", "LONG", "long": size = 32;
		case "FWORD", "fword": size = 48;
		case "DOUBLE", "double", "QWORD", "qword", "MMWORD", "mmword": size = 64;
		case "XWORD", "xword", "TBYTE", "tbyte": size = 80;
		case "XMMWORD", "xmmword": size = 128;
		case "YMMWORD", "ymmword": size = 256;
		case "ZMMWORD", "zmmword": size = 512;
		default: return false;
		}
		mParser.Lex();
		if ((Token.mText != "PTR") && (Token.mText != "ptr"))
			return mParser.TokError("Expected 'PTR' or 'ptr' token!");
		mParser.Lex();
		return false;
	}

	/// name is the mnemonic.
	bool ParseIntelOperand(List<X86Operand> operands, StringView name)
	{
		if (ParseMemoryOperandSize(var size))
			return true;
		let hasSize = size != 0;
		var start = Lexer.Loc;
		if (Lexer.Is(.LCurly))
			return ParseRoundingMode(start, operands);

		if (TryParseRegister(let register))
		{
			if (register == X86.RIP)
				return mParser.Error(start, "rip can only be used as a base register");
			// A Register followed by ':' is considered a segment override
			if (!Lexer.Is(.Colon))
			{
				if (hasSize)
					return mParser.Error(start, "expected memory operand after 'ptr', found register operand instead");
				operands.Add(.CreateReg(register, start));
				return false;
			}
			if (!IsIn(register, X86RegClass.SEGMENT_REG))
				return mParser.Error(start, "invalid segment register");
			mParser.Lex();
			start = Lexer.Loc;
		}
		else if (mParser.HasPendingError)
			return true;
		let segReg = register;

		// Immediates and Memory
		let expression = scope X86IntelExpression();
		if (ParseIntelExpression(expression))
			return true;
		var message = expression.Evaluate(let number);
		if (!message.IsEmpty)
			return mParser.Error(start, message);
		MCExpr displacement = MCConstantExpr.Create(number, mParser.mContext);
		if (expression.mSymbol != null)
			displacement = (number != 0) ? MCBinaryExpr.Create(.Add, expression.mSymbol, displacement, mParser.mContext) : expression.mSymbol;
		// A segment register always stands for memory.
		if (!expression.mIsMemory && (segReg == 0))
		{
			operands.Add(.CreateImm(displacement, start));
			return false;
		}

		var baseReg = expression.mBaseReg;
		var indexReg = expression.mIndexReg;
		var scale = expression.mScale;
		// Inline assembly adds an index to global variables.
		if ((indexReg != 0) && (baseReg == X86.RIP))
			baseReg = 0;
		if (scale == 0)
		{
			if ((baseReg != X86.ESP) && (baseReg != X86.RSP) && ((indexReg == X86.ESP) || (indexReg == X86.RSP)))
				Swap!(baseReg, indexReg);
			// If BaseReg is a vector register and IndexReg is not, swap them unless Scale was specified in which case it would be an error.
			if (!IsVector(indexReg) && IsVector(baseReg))
				Swap!(baseReg, indexReg);
			scale = 1;
		}
		else if (IsIn(indexReg, X86RegClass.GR16))
			return mParser.Error(start, "16-bit addresses cannot have a scale");
		// If this is a 16-bit addressing mode with the base and index in the wrong order, swap them so that the check doesn't fail.
		if (((baseReg == X86.SI) || (baseReg == X86.DI)) && ((indexReg == X86.BX) || (indexReg == X86.BP)))
			Swap!(baseReg, indexReg);
		message = CheckAddress(baseReg, indexReg);
		if (!message.IsEmpty)
			return mParser.Error(start, message);

		var mayBeBranchTarget = true;
		if ((name == "jmp") || (name == "call"))
		{
			// Treat `call [offset fn_ref]` (or `jmp`) syntax as an error.
			if (!hasSize && expression.mHasOffsetOperator)
				return mParser.Error(start, "`OFFSET` operator cannot be used in an unconditional branch");
			mayBeBranchTarget = !hasSize && !expression.mHasBrackets;
		}
		if (CheckDispOverflow(baseReg, indexReg, displacement, start))
			return true;
		var operand = CreateMem(segReg, displacement, baseReg, indexReg, (.)scale, start);
		operand.mSize = size;
		operand.mMayBeBranchTarget = mayBeBranchTarget;
		operands.Add(operand);
		return false;
	}

	static bool IsConditionCode(StringView name)
	{
		switch (name)
		{
		case "o", "no", "b", "nae", "ae", "nb", "e", "z", "ne", "nz", "be", "na", "a", "nbe", "s", "ns", "p", "pe", "np", "po", "l", "nge", "ge", "nl",
			"le", "ng", "g", "nle":
			return true;
		default:
			return false;
		}
	}

	/// Skips "short" after a jump. Its size depends on the distance anyway.
	void SkipShort(StringView name)
	{
		if (!mIsIntel || !name.StartsWith('j') || (Token.mText != "short"))
			return;
		switch (name)
		{
		case "jmp", "jc", "jnc", "jcxz", "jecxz": mParser.Lex();
		default:
			if (IsConditionCode(name.Substring(1)))
				mParser.Lex();
		}
	}

	/// Whether an address can have the value of expr.
	bool IsPointerSized(MCExpr expr)
	{
		let constant = expr as MCConstantExpr;
		return (constant != null) && (MathExtras.IsIntN(PointerWidth, constant.mValue) || MathExtras.IsUIntN(PointerWidth, (.)constant.mValue));
	}

	/// The size of memory is not a part of the mnemonic, so if it was not written, only one may be possible.
	bool MatchAndEmitIntel(char8* location, List<X86Operand> operands, MCInst inst)
	{
		let matcher = X86AsmMatcher.Instance;
		delegate bool(MCInst) isSupported = scope => IsSupported;
		let mnemonic = operands[0].mToken;
		// Find one unsized memory operand, if present.
		int unsized = -1;
		for (var operand in ref operands)
		{
			if (!operand.IsMem || (operand.mSize != 0))
				continue;
			// Allow some instructions to have implicitly pointer-sized operands. This is compatible with gas.
			if ((mnemonic == "call") || (mnemonic == "jmp") || (mnemonic == "push") || (mnemonic == "pop"))
				operand.mSize = PointerWidth;
			else
				unsized = @operand.Index;
			break;
		}

		let results = scope List<X86AsmMatcher.Result>();
		int errorInfo = -1;
		StringView missingFeature = default;
		mixin Match(bool isIntel)
		{
			let result = matcher.Match(operands, inst, isSupported, out errorInfo, let feature, isIntel);
			if (result == .MissingFeature)
				missingFeature = feature;
			result
		}

		// If unsized push has immediate operand we should default the default pointer size for the size.
		if ((mnemonic == "push") && (operands.Count == 2) && (operands[1].mKind == .Immediate) && IsPointerSized(operands[1].mExpr))
		{
			// Do match in ATT mode to allow explicit suffix usage.
			operands[0].mToken = Is64Bit ? "pushq" : (Is16Bit ? "pushw" : "pushl");
			results.Add(Match!(false));
			operands[0].mToken = mnemonic;
		}
		if (unsized >= 0)
		{
			for (let size in int32[?](8, 16, 32, 64, 80, 128, 256, 512))
			{
				operands[unsized].mSize = size;
				let lastOpcode = inst.mOpcode;
				let result = Match!(true);
				if (results.IsEmpty || (lastOpcode != inst.mOpcode))
					results.Add(result);
			}
			operands[unsized].mSize = 0;
		}
		// If we haven't matched anything yet, this is not a basic integer or FPU operation. There shouldn't be any ambiguity in our mnemonic table, so try
		// matching with the unsized operand.
		if (results.IsEmpty)
			results.Add(Match!(true));

		// If it's a bad mnemonic, all results will be the same.
		if (results.Back == .MnemonicFail)
			return mParser.Error(location, scope $"invalid instruction mnemonic '{mnemonic}'");
		int[X86AsmMatcher.Result.Unsupported.Underlying + 1] counts = .();
		for (let result in results)
			counts[(int)result]++;
		// The failing matches won't have modified the instruction.
		if (counts[(int)X86AsmMatcher.Result.Success] == 1)
			return Emit(inst, location);
		if (counts[(int)X86AsmMatcher.Result.Success] > 1)
			return mParser.Error((unsized >= 0) ? operands[unsized].mLocation : location, scope $"ambiguous operand size for instruction '{mnemonic}'");

		let errorLocation = ((errorInfo > 0) && (errorInfo < operands.Count)) ? operands[errorInfo].mLocation : location;
		if (counts[(int)X86AsmMatcher.Result.Unsupported] == 1)
			return mParser.Error(location, "unsupported instruction");
		if (counts[(int)X86AsmMatcher.Result.MissingFeature] == 1)
			return mParser.Error(location, scope $"instruction requires: {missingFeature}");
		if (counts[(int)X86AsmMatcher.Result.InvalidOperand] == 1)
			return mParser.Error(location, "invalid operand for instruction");
		if (counts[(int)X86AsmMatcher.Result.InvalidImmUnsignedi4] == 1)
			return mParser.Error(errorLocation, "immediate must be an integer in range [0, 15]");
		if (counts[(int)X86AsmMatcher.Result.InvalidImmUnsignedi6] == 1)
			return mParser.Error(errorLocation, "immediate must be an integer in range [0, 63]");
		return mParser.Error(location, "unknown instruction mnemonic");
	}
}
