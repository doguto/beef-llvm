// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/AsmParser/X86AsmParser.cpp
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Instructions and directives in AT&T syntax, of x86-64 unless a directive chooses 32-bit or 16-bit code. Warnings about unusual register choices are not given.
class X86AsmParser : MCTargetAsmParser
{
	enum OpcodePrefix
	{
		case Default, REX, REX2, VEX, VEX2, VEX3, EVEX;
	}

	enum DispEncoding
	{
		case Default, Disp8, Disp32;
	}

	OpcodePrefix mForcedOpcodePrefix;
	DispEncoding mForcedDispEncoding;
	bool mUseApxExtendedReg;
	bool mForcedNoFlag;
	/// Whether addresses are parsed as for 32-bit code, but instructions are 16-bit code.
	bool mIsCode16GCC;
	/// Whether the next instruction is 32-bit code with a prefix for 16-bit code.
	bool mHasForcedData32;
	/// Whether the source is in Intel syntax.
	bool mIsIntel;

	public this(bool isIntel = false)
	{
		mIsIntel = isIntel;
	}

	uint8 Mode => mParser.mStreamer.mMode;
	bool Is64Bit => Mode == X86Mode.Is64Bit;
	bool Is16Bit => Mode == X86Mode.Is16Bit;
	/// The size of addresses in the current mode.
	int32 PointerWidth => Is64Bit ? 64 : (Is16Bit ? 16 : 32);
	/// The suffix of instructions for operands with the size of addresses.
	char8 PointerSuffix => Is64Bit ? 'q' : (Is16Bit ? 'w' : 'l');

	AsmLexer Lexer => mParser.mLexer;
	AsmToken Token => mParser.mLexer.Token;

	static bool IsIn(MCRegister register, int regClass) => (register != 0) && X86MCTargetDesc.RegisterInfo.GetRegClass(regClass).Contains(register);

	/// Consumes the current token and returns where it is.
	char8* ConsumeToken()
	{
		let location = Lexer.Loc;
		mParser.Lex();
		return location;
	}

	/// '{' starts a pseudo prefix.
	public override bool TokenIsStartOfStatement(AsmToken.Kind kind) => kind == .LCurly;

	/// Returns 0 if there is no register with this name.
	MCRegister FindRegister(StringView name)
	{
		let lowerName = scope String(name.StartsWith('%') ? name.Substring(1) : name)..ToLower();
		var register = X86AsmMatcher.Instance.FindRegister(lowerName);
		if (X86.IsApxExtendedReg(register))
			mUseApxExtendedReg = true;
		// db0 to db15 are other names of the debug registers.
		if ((register == 0) && lowerName.StartsWith("db"))
			register = X86AsmMatcher.Instance.FindRegister(scope $"dr{lowerName.Substring(2)}");
		return register;
	}

	static bool IsX86_64ExtendedReg(MCRegister register) => X86EncodingOptimization.IsExtendedReg(register) &&
		(X86.IsXMMReg(register) || X86.IsYMMReg(register) || X86.IsZMMReg(register) || IsIn(register, X86RegClass.GR8) ||
		IsIn(register, X86RegClass.GR16) || IsIn(register, X86RegClass.GR32) || IsIn(register, X86RegClass.GR64));

	/// Reports registers that only 64-bit mode has.
	bool CheckRegisterMode(MCRegister register, StringView name, char8* location)
	{
		if (Is64Bit || ((register != X86.RIZ) && (register != X86.RIP) && !IsIn(register, X86RegClass.GR64) &&
			!X86.IsX86_64NonExtLowByteReg(register) && !IsX86_64ExtendedReg(register)))
			return false;
		return mParser.Error(location, scope $"register %{name} is only available in 64-bit mode");
	}

	public override bool ParseRegister(ref MCRegister register)
	{
		let start = Lexer.Loc;
		if (!mIsIntel)
			mParser.ParseOptionalToken(.Percent);
		register = Lexer.Is(.Identifier) ? FindRegister(Token.mText) : 0;
		if (register == 0)
			return mParser.Error(start, "invalid register name");
		if (CheckRegisterMode(register, Token.mText, start))
			return true;
		mParser.Lex();
		return ParseStackIndex(ref register);
	}

	bool ParseStackIndex(ref MCRegister register)
	{
		// %st(1) consists of several tokens.
		if ((register != X86.ST0) || !mParser.ParseOptionalToken(.LParen))
			return false;
		if (!Lexer.Is(.Integer))
			return mParser.TokError("expected stack index");
		let index = Token.IntValue;
		if ((index < 0) || (index > 7))
			return mParser.TokError("invalid stack index");
		register = (.)(X86.ST0 + index);
		mParser.Lex();
		return mParser.ParseToken(.RParen, "expected ')'");
	}

	public override bool ParsePrimaryExpr(ref MCExpr expr)
	{
		if (!Lexer.Is(.Percent) && (!mIsIntel || !Lexer.Is(.Identifier) || (X86AsmMatcher.Instance.FindRegister(Token.mText) == 0)))
			return mParser.ParsePrimaryExpr(ref expr);
		MCRegister register = 0;
		if (ParseRegister(ref register))
			return true;
		expr = MCRegisterExpr.Create(register, mParser.mContext);
		return false;
	}

	public override DirectiveResult ParseDirective(AsmToken directive)
	{
		let name = directive.Identifier;
		if (name.StartsWith(".arch"))
		{
			mParser.ParseStringToEndOfStatement();
			return .Success;
		}
		switch (name)
		{
		case ".code16", ".code16gcc", ".code32", ".code64":
			mParser.Lex();
			mIsCode16GCC = name == ".code16gcc";
			let mode = (name == ".code64") ? X86Mode.Is64Bit : ((name == ".code32") ? X86Mode.Is32Bit : X86Mode.Is16Bit);
			if (mode != Mode)
				mParser.mStreamer.EmitMode(mode, mIsCode16GCC ? ".code16" : name);
			return .Success;
		case ".att_syntax":
			if (!Lexer.Is(.EndOfStatement))
			{
				if (Token.mText == "noprefix")
				{
					mParser.Error(directive.Loc, "'.att_syntax noprefix' is not supported: registers must have a '%' prefix in .att_syntax");
					return .Failure;
				}
				if (Token.mText == "prefix")
					mParser.Lex();
			}
			mIsIntel = false;
			return .Success;
		case ".intel_syntax":
			mIsIntel = true;
			if (!Lexer.Is(.EndOfStatement))
			{
				if (Token.mText == "prefix")
				{
					mParser.Error(directive.Loc, "'.intel_syntax prefix' is not supported: registers must not have a '%' prefix in .intel_syntax");
					return .Failure;
				}
				if (Token.mText == "noprefix")
					mParser.Lex();
			}
			return .Success;
		case ".nops":
			let countLocation = Token.Loc;
			int64 count = 0, size = 0;
			if (mParser.CheckForValidSection() || mParser.ParseAbsoluteExpression(ref count))
				return .Failure;
			var sizeLocation = countLocation;
			if (Lexer.Is(.Comma))
			{
				mParser.Lex();
				sizeLocation = Token.Loc;
				if (mParser.ParseAbsoluteExpression(ref size))
					return .Failure;
			}
			if (mParser.ParseEOL())
				return .Failure;
			if (count <= 0)
				mParser.Error(countLocation, "'.nops' directive with non-positive size");
			else if (size < 0)
				mParser.Error(sizeLocation, "'.nops' directive with negative NOP size");
			else
				mParser.mStreamer.EmitNops(count, size, directive.Loc);
			return .Success;
		case ".even":
			if (mParser.ParseEOL())
				return .Failure;
			let streamer = mParser.mStreamer;
			if (streamer.mCurrentSection == null)
				streamer.InitSections();
			if (streamer.mCurrentSection.IsText)
				streamer.EmitCodeAlignment(2, 0);
			else
				streamer.EmitValueToAlignment(2);
			return .Success;
		default:
			return ParseSEHDirective(name, directive.Loc);
		}
	}

	static bool IsValidScale(int64 scale) => (scale == 1) || (scale == 2) || (scale == 4) || (scale == 8);

	/// Returns a message if these registers cannot be an address.
	StringView CheckAddress(MCRegister baseReg, MCRegister indexReg)
	{
		let isBase32 = IsIn(baseReg, X86RegClass.GR32);
		let isBase64 = IsIn(baseReg, X86RegClass.GR64);
		let isIndex16 = IsIn(indexReg, X86RegClass.GR16);
		let isIndex32 = IsIn(indexReg, X86RegClass.GR32) || (indexReg == X86.EIZ);
		let isIndex64 = IsIn(indexReg, X86RegClass.GR64) || (indexReg == X86.RIZ);
		let isBaseIP = (baseReg == X86.RIP) || (baseReg == X86.EIP);
		if ((baseReg != 0) && !isBaseIP && !isBase32 && !isBase64 && !IsIn(baseReg, X86RegClass.GR16))
			return "invalid base+index expression";
		if ((indexReg != 0) && !isIndex16 && !isIndex32 && !isIndex64 && !X86.IsXMMReg(indexReg) && !X86.IsYMMReg(indexReg) && !X86.IsZMMReg(indexReg))
			return "invalid base+index expression";
		if ((isBaseIP && (indexReg != 0)) || (indexReg == X86.EIP) || (indexReg == X86.RIP) || (indexReg == X86.ESP) || (indexReg == X86.RSP))
			return "invalid base+index expression";
		let isBase16 = IsIn(baseReg, X86RegClass.GR16);
		if (isBase16 && (Is64Bit || ((baseReg != X86.BX) && (baseReg != X86.BP) && (baseReg != X86.SI) && (baseReg != X86.DI))))
			return "invalid 16-bit base register";
		if ((baseReg == 0) && isIndex16)
			return "16-bit memory operand may not include only index register";
		if (isBase64 && (isIndex16 || isIndex32))
			return "base register is 64-bit, but index register is not";
		if (isBase32 && (isIndex16 || isIndex64))
			return "base register is 32-bit, but index register is not";
		if (isBase16 && (isIndex32 || isIndex64))
			return "base register is 16-bit, but index register is not";
		if (isBase16 && (indexReg != 0) && (((baseReg != X86.BX) && (baseReg != X86.BP)) || ((indexReg != X86.SI) && (indexReg != X86.DI))))
			return "invalid 16-bit base/index register combination";
		if (!Is64Bit && isBaseIP)
			return "IP-relative addressing requires 64-bit mode";
		return default;
	}

	X86Operand CreateMem(MCRegister segReg, MCExpr displacement, MCRegister baseReg, MCRegister indexReg, int scale, char8* location) =>
		X86Operand.CreateMem(segReg, displacement, baseReg, indexReg, scale, location) { mModeSize = PointerWidth };

	bool CheckDispOverflow(MCRegister baseReg, MCRegister indexReg, MCExpr displacement, char8* location)
	{
		let constant = displacement as MCConstantExpr;
		if (((baseReg == 0) && (indexReg == 0)) || (constant == null))
			return false;
		let value = constant.mValue;
		if (IsIn(baseReg, X86RegClass.GR64) || IsIn(indexReg, X86RegClass.GR64))
			return !MathExtras.IsIntN(32, value) && mParser.Error(location, scope $"displacement {value} is not within [-2147483648, 2147483647]");
		if (!MathExtras.IsUIntN(32, (value < 0) ? (0 &- (uint64)value) : (uint64)value))
			mParser.Warning(location, scope $"displacement {value} shortened to 32-bit signed {(int32)value}");
		return false;
	}

	/// Whether the parenthesis at the current token starts the registers of an address and not an expression.
	bool IsAtMemOperand()
	{
		if (!Lexer.Is(.LParen))
			return false;
		AsmToken[2] next = ?;
		let count = Lexer.PeekTokens(.(&next, 2));
		if (count == 0)
			return false;
		StringView name = default;
		switch (next[0].mKind)
		{
		case .Percent, .Comma:
			return true;
		case .At, .Dollar:
			if ((count > 1) && ((next[1].mKind == .Identifier) || (next[1].mKind == .String)) && (next[0].Loc + 1 == next[1].Loc))
				name = .(next[0].Loc, next[1].Identifier.Length + 1);
		case .Identifier, .String:
			name = next[0].Identifier;
		default:
			return false;
		}
		let symbol = name.IsEmpty ? null : mParser.mContext.LookupSymbol(name);
		return (symbol != null) && symbol.IsVariable && (symbol.mValue.mKind == .Register);
	}

	/// Parses disp(base, index, scale) after an optional segment register. displacement is null if it was not parsed yet.
	bool ParseMemOperand(MCRegister segReg, MCExpr parsedDisplacement, char8* start, List<X86Operand> operands)
	{
		var displacement = parsedDisplacement;
		if (displacement == null)
		{
			if (IsAtMemOperand())
				displacement = MCConstantExpr.Create(0, mParser.mContext);
			else
			{
				let location = Lexer.Loc;
				if (mParser.ParseExpression(ref displacement))
					return true;
				if (displacement.mKind == .Register)
					return mParser.Error(location, "unexpected register in memory operand");
			}
		}
		if (!mParser.ParseOptionalToken(.LParen))
		{
			operands.Add(CreateMem(segReg, displacement, 0, 0, 1, start));
			return false;
		}

		MCRegister baseReg = 0;
		MCRegister indexReg = 0;
		int64 scale = 1;
		let baseLocation = Lexer.Loc;
		if (!Lexer.Is(.Comma) && !Lexer.Is(.RParen))
		{
			MCExpr expr = null;
			if (mParser.ParseExpression(ref expr))
				return true;
			if (expr.mKind != .Register)
				return mParser.Error(baseLocation, "expected register here");
			baseReg = ((MCRegisterExpr)expr).mRegister;
			if ((baseReg == X86.EIZ) || (baseReg == X86.RIZ))
				return mParser.Error(baseLocation, "eiz and riz can only be used as index registers");
		}
		if (mParser.ParseOptionalToken(.Comma) && !Lexer.Is(.RParen))
		{
			var location = Lexer.Loc;
			MCExpr expr = null;
			if (mParser.ParseExpression(ref expr))
				return true;
			if (expr.mKind != .Register)
			{
				// A scale without an index register means nothing.
				if (!expr.EvaluateAsAbsolute(let value, mParser.mStreamer.Assembler))
					return mParser.Error(location, "expected absolute expression");
				if (value != 1)
					mParser.Warning(location, "scale factor without index register is ignored");
			}
			else
			{
				indexReg = ((MCRegisterExpr)expr).mRegister;
				if (baseReg == X86.RIP)
					return mParser.Error(location, "%rip as base register can not have an index register");
				if (indexReg == X86.RIP)
					return mParser.Error(location, "%rip is not allowed as an index register");
				if (mParser.ParseOptionalToken(.Comma) && !Lexer.Is(.RParen))
				{
					location = Lexer.Loc;
					if (mParser.ParseAbsoluteExpression(ref scale))
						return mParser.Error(location, "expected scale expression");
					if (!IsValidScale(scale))
						return mParser.Error(location, "scale factor in address must be 1, 2, 4 or 8");
				}
			}
		}
		if (mParser.ParseToken(.RParen, "unexpected token in memory operand"))
			return true;

		// Some manuals write the port of in and out as (%dx).
		let constant = displacement as MCConstantExpr;
		if ((baseReg == X86.DX) && (indexReg == 0) && (segReg == 0) && (constant != null) && (constant.mValue == 0))
		{
			operands.Add(.CreateDXReg(baseLocation));
			return false;
		}
		let message = CheckAddress(baseReg, indexReg);
		if (!message.IsEmpty)
			return mParser.Error(baseLocation, message);
		if (CheckDispOverflow(baseReg, indexReg, displacement, baseLocation))
			return true;
		operands.Add(CreateMem(segReg, displacement, baseReg, indexReg, (.)scale, start));
		return false;
	}

	/// {rn-sae}, {rd-sae}, {ru-sae}, {rz-sae} or {sae}
	bool ParseRoundingMode(char8* start, List<X86Operand> operands)
	{
		mParser.Lex();
		if (!Lexer.Is(.Identifier))
			return mParser.TokError("Expected an identifier after {");
		let name = Token.mText;
		if (name.StartsWith('r'))
		{
			int mode;
			switch (name)
			{
			case "rn": mode = X86.TO_NEAREST_INT;
			case "rd": mode = 1;
			case "ru": mode = 2;
			case "rz": mode = 3;
			default: return mParser.TokError("Invalid rounding mode.");
			}
			mParser.Lex();
			if (mParser.ParseToken(.Minus, "Expected - at this point"))
				return true;
			mParser.Lex();
			if (mParser.ParseToken(.RCurly, "Expected } at this point"))
				return true;
			operands.Add(.CreateImm(MCConstantExpr.Create(mode, mParser.mContext), start));
			return false;
		}
		if (name != "sae")
			return mParser.TokError("unknown token in expression");
		mParser.Lex();
		if (mParser.ParseToken(.RCurly, "Expected } at this point"))
			return true;
		operands.Add(.CreateToken("{sae}", start));
		return false;
	}

	/// The flags of ccmp and ctest: {dfv=of,sf,zf,cf}
	bool ParseCFlags(List<X86Operand> operands)
	{
		let start = Lexer.Loc;
		if (mParser.ParseToken(.LCurly, "Expected { at this point"))
			return true;
		if (!Token.mText.Equals("dfv", true))
			return mParser.TokError("Expected dfv at this point");
		mParser.Lex();
		if (mParser.ParseToken(.Equal, "Expected = at this point"))
			return true;
		int flags = 0;
		if (!mParser.ParseOptionalToken(.RCurly))
		{
			for (int number = 1; true; number++)
			{
				int flag;
				switch (scope String(Token.mText)..ToLower())
				{
				case "of": flag = 8;
				case "sf": flag = 4;
				case "zf": flag = 2;
				case "cf": flag = 1;
				default: return mParser.TokError("Invalid conditional flags");
				}
				if ((flags & flag) != 0)
					return mParser.TokError("Duplicated conditional flag");
				flags |= flag;
				mParser.Lex();
				if (mParser.ParseOptionalToken(.RCurly))
					break;
				if (number == 4)
					return mParser.TokError("Expected } at this point");
				if (mParser.ParseToken(.Comma, "Expected } or , at this point"))
					return true;
			}
		}
		operands.Add(.CreateImm(MCConstantExpr.Create(flags, mParser.mContext), start));
		return false;
	}

	bool ParseOperand(List<X86Operand> operands)
	{
		let start = Lexer.Loc;
		if (mParser.ParseOptionalToken(.Dollar))
		{
			let location = Lexer.Loc;
			MCExpr value = null;
			if (mParser.Check(Lexer.Is(.Percent), "expected immediate expression") || mParser.ParseExpression(ref value))
				return true;
			if (value.mKind == .Register)
				return mParser.Error(location, "expected immediate expression");
			operands.Add(.CreateImm(value, start));
			return false;
		}
		if (Lexer.Is(.LCurly))
			return ParseRoundingMode(start, operands);
		if (Lexer.Is(.LParen))
			return ParseMemOperand(0, null, start, operands);

		// A name can stand for a register or a displacement.
		MCExpr expr = null;
		if (mParser.ParseExpression(ref expr))
			return true;
		if (expr.mKind != .Register)
			return ParseMemOperand(0, expr, start, operands);
		let register = ((MCRegisterExpr)expr).mRegister;
		if ((register == X86.EIZ) || (register == X86.RIZ))
			return mParser.Error(start, "%eiz and %riz can only be used as index registers");
		if (register == X86.RIP)
			return mParser.Error(start, "%rip can only be used as a base register");
		if (!mParser.ParseOptionalToken(.Colon))
		{
			operands.Add(.CreateReg(register, start));
			return false;
		}
		if (!IsIn(register, X86RegClass.SEGMENT_REG))
			return mParser.Error(start, "invalid segment register");
		if (Lexer.Is(.Star))
			operands.Add(.CreateToken("*", ConsumeToken()));
		return ParseMemOperand(register, null, start, operands);
	}

	/// Parses z} if it is there.
	bool ParseZ(ref bool hasZ)
	{
		if (!Lexer.Is(.Identifier) || (Token.mText != "z"))
			return false;
		mParser.Lex();
		hasZ = true;
		return mParser.ParseToken(.RCurly, "Expected } at this point");
	}

	/// Parses what may follow an operand of an AVX-512 instruction: {1to8}, {%k1}, {%k1}{z}
	bool ParseAVX512Decorations(List<X86Operand> operands)
	{
		if (!Lexer.Is(.LCurly))
			return false;
		var location = ConsumeToken();
		if (Lexer.Is(.Integer))
		{
			// In Intel syntax, the first token may be "1t", a decimal integer.
			let number = Token.mText;
			if (Token.IntValue != 1)
				return mParser.TokError("Expected 1to<NUM> at this point");
			mParser.Lex();
			let count = scope String(number)..Append(Token.mText);
			if (!Lexer.Is(.Identifier) || !count.StartsWith("1to"))
				return mParser.TokError("Expected 1to<NUM> at this point");
			StringView token;
			switch (count)
			{
			case "1to2": token = "{1to2}";
			case "1to4": token = "{1to4}";
			case "1to8": token = "{1to8}";
			case "1to16": token = "{1to16}";
			case "1to32": token = "{1to32}";
			default: return mParser.TokError("Invalid memory broadcast primitive.");
			}
			mParser.Lex();
			operands.Add(.CreateToken(token, location));
			return mParser.ParseToken(.RCurly, "Expected } at this point");
		}
		var hasZ = false;
		if (ParseZ(ref hasZ))
			return true;
		if (hasZ)
		{
			// {z} alone means nothing.
			if (!Lexer.Is(.LCurly))
				return false;
			location = ConsumeToken();
		}
		let registerLocation = Lexer.Loc;
		MCRegister register = 0;
		if (ParseRegister(ref register) || !IsIn(register, X86RegClass.VK1))
			return mParser.TokError("Expected an op-mask register at this point");
		if (register == X86.K0)
			return mParser.Error(registerLocation, "Register k0 can't be used as write mask");
		operands.Add(.CreateToken("{", location));
		operands.Add(.CreateReg(register, registerLocation));
		operands.Add(.CreateToken("}", Lexer.Loc));
		if (mParser.ParseToken(.RCurly, "Expected } at this point"))
			return true;
		if (Lexer.Is(.LCurly) && !hasZ)
		{
			location = ConsumeToken();
			if (ParseZ(ref hasZ) || !hasZ)
				return mParser.TokError("Expected a {z} mark at this point");
		}
		if (hasZ)
			operands.Add(.CreateToken("{z}", location));
		return false;
	}

	/// The number of a comparison code in a mnemonic such as vcmpnlt_uqpd, or -1.
	static int GetComparisonCode(StringView name)
	{
		const String[?] cNames = .("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false", "neq_oq", "ge", "gt", "true",
			"eq_os", "lt_oq", "le_oq", "unord_s", "neq_us", "nlt_uq", "nle_uq", "ord_s", "eq_us", "nge_uq", "ngt_uq", "false_os", "neq_os", "ge_oq",
			"gt_oq", "true_us");
		// The same with the ordering and signaling behavior spelled out.
		const String[16] cLongNames = .("eq_oq", "lt_os", "le_os", "unord_q", "neq_uq", "nlt_us", "nle_us", "ord_q", "", "nge_us", "ngt_us", "false_oq",
			"", "ge_os", "gt_os", "true_uq");
		if (name.IsEmpty)
			return -1;
		for (int i < cNames.Count)
		{
			if ((name == cNames[i]) || ((i < cLongNames.Count) && (name == cLongNames[i])))
				return i;
		}
		return -1;
	}

	/// Replaces a mnemonic that contains a comparison code by the general one. Returns the code, or -1.
	static int SplitComparison(String mnemonic)
	{
		if (mnemonic.StartsWith("cmp") || mnemonic.StartsWith("vcmp"))
		{
			let isVCMP = mnemonic[0] == 'v';
			let prefixLength = isVCMP ? 4 : 3;
			// The other suffixes are two characters long.
			var suffixLength = 0;
			for (let suffix in StringView[?]("ss", "sd", "sh", "ph", "bf16", "ps", "pd"))
			{
				if (mnemonic.EndsWith(suffix))
					suffixLength = suffix.Length;
			}
			if ((suffixLength != 0) && (mnemonic.Length > prefixLength + suffixLength))
			{
				var name = mnemonic.Substring(prefixLength, mnemonic.Length - prefixLength - suffixLength);
				// Upstream only accepts vcmpeq_bf16, but prints vcmpeqbf16.
				if ((suffixLength == 4) && name.EndsWith('_'))
					name.RemoveFromEnd(1);
				let code = GetComparisonCode(name);
				if ((code >= 0) && (isVCMP || ((code < 8) && !mnemonic.EndsWith('h'))))
				{
					mnemonic.Remove(prefixLength, mnemonic.Length - prefixLength - suffixLength);
					return code;
				}
			}
		}
		let isVPCMP = mnemonic.StartsWith("vpcmp");
		if (isVPCMP || mnemonic.StartsWith("vpcom"))
		{
			let last = mnemonic[mnemonic.Length - 1];
			if ((last != 'b') && (last != 'w') && (last != 'd') && (last != 'q'))
				return -1;
			let suffixLength = (mnemonic[mnemonic.Length - 2] == 'u') ? 2 : 1;
			if (mnemonic.Length <= 5 + suffixLength)
				return -1;
			int code = -1;
			let name = mnemonic.Substring(5, mnemonic.Length - 5 - suffixLength);
			if (isVPCMP)
			{
				switch (name)
				{
				case "eq": code = (suffixLength == 2) ? 0 : -1;
				case "lt": code = 1;
				case "le": code = 2;
				case "neq": code = 4;
				case "nlt": code = 5;
				case "nle": code = 6;
				}
			}
			else
			{
				switch (name)
				{
				case "lt": code = 0;
				case "le": code = 1;
				case "gt": code = 2;
				case "ge": code = 3;
				case "eq": code = 4;
				case "neq": code = 5;
				case "false": code = 6;
				case "true": code = 7;
				}
			}
			if (code >= 0)
				mnemonic.Remove(5, mnemonic.Length - 5 - suffixLength);
			return code;
		}
		return -1;
	}

	/// Parses {vex} and the like before an instruction. name is the first brace, and the mnemonic afterwards.
	bool ParsePseudoPrefixes(String name, ref char8* location)
	{
		while (name == "{")
		{
			if (!Lexer.Is(.Identifier))
				return mParser.TokError("Unexpected token after '{'");
			let prefix = scope String(Token.mText)..ToLower();
			mParser.Lex();
			if (mParser.ParseToken(.RCurly, "Expected '}'"))
				return true;
			switch (prefix)
			{
			case "rex": mForcedOpcodePrefix = .REX;
			case "rex2": mForcedOpcodePrefix = .REX2;
			case "vex": mForcedOpcodePrefix = .VEX;
			case "vex2": mForcedOpcodePrefix = .VEX2;
			case "vex3": mForcedOpcodePrefix = .VEX3;
			case "evex": mForcedOpcodePrefix = .EVEX;
			case "disp8": mForcedDispEncoding = .Disp8;
			case "disp32": mForcedDispEncoding = .Disp32;
			case "nf": mForcedNoFlag = true;
			default: return mParser.Error(location, "unknown prefix");
			}
			location = Lexer.Loc;
			if (!Lexer.Is(.LCurly) && !Lexer.Is(.Identifier))
				return mParser.TokError("Expected identifier");
			name.Set(Token.mText);
			mParser.Lex();
		}
		return false;
	}

	static uint32 GetLockRepeatPrefix(StringView name)
	{
		switch (name)
		{
		case "lock": return X86.IP_HAS_LOCK;
		case "rep", "repe", "repz": return X86.IP_HAS_REPEAT;
		case "repne", "repnz": return X86.IP_HAS_REPEAT_NE;
		case "notrack": return X86.IP_HAS_NOTRACK;
		default: return 0;
		}
	}

	bool IsPrefixInstruction(StringView name)
	{
		switch (name)
		{
		case "cs", "ds", "es", "fs", "gs", "ss", "rex64", "data32", "data16", "addr32", "addr16", "xacquire", "xrelease": return true;
		case "acquire", "release": return mIsIntel;
		default: return false;
		}
	}

	public override bool ParseInstruction(StringView mnemonicText, char8* location)
	{
		mForcedOpcodePrefix = .Default;
		mForcedDispEncoding = .Default;
		mUseApxExtendedReg = false;
		mForcedNoFlag = false;
		mHasForcedData32 = false;

		var nameLocation = location;
		let name = scope String(mnemonicText);
		if (ParsePseudoPrefixes(name, ref nameLocation))
			return true;
		if (name.EndsWith(".d32"))
		{
			mForcedDispEncoding = .Disp32;
			name.RemoveFromEnd(4);
		}
		else if (name.EndsWith(".d8"))
		{
			mForcedDispEncoding = .Disp8;
			name.RemoveFromEnd(3);
		}

		let patchedName = scope String(name);
		SkipShort(name);
		// setneb is another way to write setne.
		if (name.StartsWith("set") && name.EndsWith('b') && (name != "setzub") && (name != "setzunb") && (name != "setb") && (name != "setnb"))
			patchedName.RemoveFromEnd(1);
		let comparisonCode = SplitComparison(patchedName);

		uint32 flags = 0;
		while (true)
		{
			let prefix = GetLockRepeatPrefix(name);
			if (prefix == 0)
				break;
			// Without another instruction the prefix is one itself.
			if (Lexer.Is(.EndOfStatement))
			{
				flags = 0;
				break;
			}
			flags |= prefix;
			// lock/incl separates the prefix from the instruction.
			mParser.ParseOptionalToken(.Slash);
			name.Set(Token.mText);
			mParser.Lex();
		}
		if (flags != 0)
			patchedName.Set(name);
		var isPrefix = IsPrefixInstruction(name);
		if ((patchedName == "data16") && Is16Bit)
			return mParser.Error(nameLocation, "redundant data16 prefix");
		if (patchedName == "data32")
		{
			if (!Is16Bit)
				return mParser.Error(nameLocation, Is64Bit ? "'data32' is not supported in 64-bit mode" : "redundant data32 prefix");
			// The table only has the other name.
			patchedName.Set("data16");
			if (!Lexer.Is(.EndOfStatement))
			{
				// data32 effectively changes the instruction suffix.
				name.Set(Token.mText);
				if ((name == "callw") || (name == "ljmpw"))
					name[name.Length - 1] = 'l';
				mParser.Lex();
				patchedName.Set(name);
				mHasForcedData32 = true;
				isPrefix = false;
			}
		}

		let operands = scope List<X86Operand>();
		operands.Add(.CreateToken(patchedName, nameLocation));
		if ((comparisonCode >= 0) && !mIsIntel)
			operands.Add(.CreateImm(MCConstantExpr.Create(comparisonCode, mParser.mContext), nameLocation));
		if ((name.StartsWith("ccmp") || name.StartsWith("ctest")) && ParseCFlags(operands))
			return true;
		// The instruction after a prefix is parsed as another statement.
		if (!Lexer.Is(.EndOfStatement) && !isPrefix)
		{
			if (Lexer.Is(.Star))
				operands.Add(.CreateToken("*", ConsumeToken()));
			repeat
			{
				if ((mIsIntel ? ParseIntelOperand(operands, name) : ParseOperand(operands)) || ParseAVX512Decorations(operands))
					return true;
			}
			while (mParser.ParseOptionalToken(.Comma));
			if (!Lexer.Is(.EndOfStatement))
				return mParser.TokError("unexpected token in argument list");
		}
		if ((comparisonCode >= 0) && mIsIntel)
			operands.Add(.CreateImm(MCConstantExpr.Create(comparisonCode, mParser.mContext), nameLocation));
		if (Lexer.Is(.EndOfStatement) || (isPrefix && Lexer.Is(.Slash)))
			mParser.Lex();
		return AdjustOperands(name, nameLocation, operands) || MatchAndEmit(nameLocation, operands, flags);
	}

	X86Operand DefaultMemSI(char8* location) =>
		CreateMem(0, MCConstantExpr.Create(0, mParser.mContext), GetStringRegister(mIsCode16GCC ? 32 : PointerWidth, true), 0, 1, location);
	X86Operand DefaultMemDI(char8* location) =>
		CreateMem(0, MCConstantExpr.Create(0, mParser.mContext), GetStringRegister(mIsCode16GCC ? 32 : PointerWidth, false), 0, 1, location);

	/// The register with the address of the source or destination of a string instruction.
	static MCRegister GetStringRegister(int size, bool isSource)
	{
		switch (size)
		{
		case 16: return isSource ? X86.SI : X86.DI;
		case 32: return isSource ? X86.ESI : X86.EDI;
		default: return isSource ? X86.RSI : X86.RDI;
		}
	}

	/// Whether name is one of the names of a string instruction.
	static bool IsStringInstruction(StringView name, StringView baseName, StringView suffixes)
	{
		if (!name.StartsWith(baseName))
			return false;
		let suffix = name.Substring(baseName.Length);
		return suffix.IsEmpty || ((suffix.Length == 1) && suffixes.Contains(suffix[0]));
	}

	/// Handles special cases of the syntax that the instruction table does not contain.
	bool AdjustOperands(StringView name, char8* location, List<X86Operand> operands)
	{
		let count = operands.Count;
		if (count == 1)
		{
			switch (name)
			{
			case "fsub": operands[0].mToken = "fsubp";
			case "fdiv": operands[0].mToken = "fdivp";
			case "fsubr": operands[0].mToken = "fsubrp";
			case "fdivr": operands[0].mToken = "fdivrp";
			}
		}
		if (((name == "mov") || (name == "movw") || (name == "movl")) && (count == 3))
		{
			// The forms for 16 and 32 bits of moves to segment registers do the same, and one of them is shorter.
			let source = operands[1];
			let dest = operands[2];
			if (source.IsReg && dest.IsReg && IsIn(dest.mRegister, X86RegClass.SEGMENT_REG) &&
				(IsIn(source.mRegister, X86RegClass.GR16) || IsIn(source.mRegister, X86RegClass.GR32)))
			{
				if (name == (Is16Bit ? "movl" : "movw"))
					operands[0].mToken = Is16Bit ? "movw" : "movl";
				operands[1] = .CreateReg(X86Operand.GetSubSuperRegister(source.mRegister, Is16Bit ? 16 : 32), source.mLocation);
			}
		}

		let isIns = IsStringInstruction(name, "ins", "bwld");
		let isOuts = IsStringInstruction(name, "outs", "bwld");
		if ((isOuts || IsStringInstruction(name, "out", "bwl")) && (count == 3) && (operands[2].mKind == .DXRegister))
			operands[2] = .CreateReg(X86.DX, operands[2].mLocation);
		if (((isIns && (name != "insd")) || IsStringInstruction(name, "in", "bwl")) && (count == 3) && (operands[1].mKind == .DXRegister))
			operands[1] = .CreateReg(X86.DX, operands[1].mLocation);

		if ((count == 1) || (count == 3))
		{
			let dx = X86Operand.CreateReg(X86.DX, location);
			if (isIns)
				return AddDefaultOperandPair(operands, dx, DefaultMemDI(location));
			if (isOuts)
				return AddDefaultOperandPair(operands, DefaultMemSI(location), dx);
			if (IsStringInstruction(name, "cmps", "bwldq"))
				return AddDefaultOperandPair(operands, DefaultMemDI(location), DefaultMemSI(location));
			if (IsStringInstruction(name, "movs", "bwldq") || IsStringInstruction(name, "smov", "bwldq"))
			{
				if ((name == "movsd") && (count == 1) && !mIsIntel)
					operands[0].mToken = "movsl";
				return AddDefaultOperandPair(operands, DefaultMemSI(location), DefaultMemDI(location));
			}
		}
		if ((count == 1) || (count == 2))
		{
			if (IsStringInstruction(name, "lods", "bwldq"))
				return AddDefaultOperands(operands, DefaultMemSI(location));
			if (IsStringInstruction(name, "stos", "bwldq") || IsStringInstruction(name, "scas", "bwldq"))
				return AddDefaultOperands(operands, DefaultMemDI(location));
		}
		if (((name == "xlat") || (name == "xlatb")) && (count == 2) && operands[1].IsMemOfSize(8))
		{
			mParser.Warning(operands[1].mLocation, "memory operand is only for determining the size, (R|E)BX will be used for the location");
			operands.PopBack();
			operands[0].mToken = "xlatb";
		}
		return false;
	}

	/// The destination comes first in Intel syntax.
	bool AddDefaultOperandPair(List<X86Operand> operands, X86Operand source, X86Operand dest) =>
		mIsIntel ? AddDefaultOperands(operands, dest, source) : AddDefaultOperands(operands, source, dest);

	/// Adds the operands of a string instruction, or replaces the written ones if they are compatible.
	bool AddDefaultOperands(List<X86Operand> operands, params X86Operand[] defaults)
	{
		if (operands.Count > 1)
		{
			int regClass = -1;
			let warnings = scope List<(char8* location, bool isSource)>();
			for (int i < defaults.Count)
			{
				let written = operands[i + 1];
				var final = ref defaults[i];
				// What does not fit gets the usual message later.
				if (final.IsReg && (!written.IsReg || (written.mRegister != final.mRegister)))
					return false;
				if (!final.IsMem)
					continue;
				if (!written.IsMem)
					return false;
				if ((regClass >= 0) && !IsIn(written.mRegister, regClass))
					return mParser.Error(written.mLocation, "mismatching source and destination index registers");
				if (IsIn(written.mRegister, X86RegClass.GR64))
					regClass = X86RegClass.GR64;
				else if (IsIn(written.mRegister, X86RegClass.GR32))
					regClass = X86RegClass.GR32;
				else if (IsIn(written.mRegister, X86RegClass.GR16))
					regClass = X86RegClass.GR16;
				else
					return false;
				let isSource = (final.mRegister == X86.RSI) || (final.mRegister == X86.ESI) || (final.mRegister == X86.SI);
				let register = GetStringRegister((regClass == X86RegClass.GR64) ? 64 : ((regClass == X86RegClass.GR32) ? 32 : 16), isSource);
				if (register != written.mRegister)
					warnings.Add((written.mLocation, isSource));
				final.mSize = written.mSize;
				final.mSegReg = written.mSegReg;
				final.mRegister = register;
			}
			for (let (location, isSource) in warnings)
				mParser.Warning(location, scope $"memory operand is only for determining the size, {(isSource ? "ES:(R|E)SI" : "ES:(R|E)DI")} will be used for the location");
			operands.RemoveRange(1, operands.Count - 1);
		}
		operands.AddRange(defaults);
		return false;
	}

	static bool IsNumbered(StringView name, StringView prefix) => name.StartsWith(prefix) && (name.Length > prefix.Length) && name[prefix.Length].IsDigit;

	static bool CanUseApxExtendedReg(MCInstrDesc desc)
	{
		let tsFlags = desc.mTSFlags;
		let encoding = tsFlags & X86II.EncodingMask;
		if ((encoding == X86II.EVEX) || (desc.mOpcode == X86.MOV32r0))
			return true;
		if (X86II.IsPseudo(tsFlags))
			return false;
		switch (desc.mOpcode)
		{
		case X86.XSAVE, X86.XSAVE64, X86.XSAVEOPT, X86.XSAVEOPT64, X86.XSAVEC, X86.XSAVEC64, X86.XSAVES, X86.XSAVES64, X86.XRSTOR, X86.XRSTOR64,
			X86.XRSTORS, X86.XRSTORS64:
			return false;
		}
		let opMap = tsFlags & X86II.OpMapMask;
		return (encoding == 0) && ((opMap == X86II.OB) || (opMap == X86II.TB));
	}

	/// Whether an instruction can have the prefixes and registers that were written.
	bool IsSupported(MCInst inst)
	{
		let desc = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode);
		let tsFlags = desc.mTSFlags;
		let encoding = tsFlags & X86II.EncodingMask;
		let name = X86MCTargetDesc.InstrInfo.GetName(inst.mOpcode);
		if (mUseApxExtendedReg && !CanUseApxExtendedReg(desc))
			return false;
		if ((mForcedNoFlag != ((tsFlags & X86II.EVEX_NF) != 0)) && !name.StartsWith("CFCMOV"))
			return false;
		var isVEXForced = false;
		switch (mForcedOpcodePrefix)
		{
		case .Default:
		case .REX, .REX2:
			if (encoding != 0)
				return false;
		case .VEX, .VEX2, .VEX3:
			if (encoding != X86II.VEX)
				return false;
			isVEXForced = true;
		case .EVEX:
			if ((encoding != X86II.EVEX) && (!Is64Bit || (!IsNumbered(name, "CMP") && !IsNumbered(name, "TEST"))))
				return false;
		}
		return isVEXForced || ((tsFlags & X86II.ExplicitOpPrefixMask) != X86II.ExplicitVEXPrefix);
	}

	/// Changes a found instruction to a better or requested encoding. Returns whether it did.
	bool ProcessInstruction(MCInst inst)
	{
		if ((mForcedOpcodePrefix != .VEX3) && X86EncodingOptimization.OptimizeVEX3ToVEX2(inst))
			return true;
		if (X86EncodingOptimization.OptimizeShiftRotateWithImmediateOne(inst))
			return true;
		switch (inst.mOpcode)
		{
		case X86.JMP_1, X86.JCC_1:
			if (mForcedDispEncoding != .Disp32)
				return false;
			// 16-bit mode uses 16-bit displacement even though it says {disp32}. This matches GNU assembler.
			if (inst.mOpcode == X86.JMP_1)
				inst.mOpcode = Is16Bit ? X86.JMP_2 : X86.JMP_4;
			else
				inst.mOpcode = Is16Bit ? X86.JCC_2 : X86.JCC_4;
			return true;
		case X86.INT:
			if (!inst[0].IsImm || (inst[0].Imm != 3))
				return false;
			inst.Clear();
			inst.mOpcode = X86.INT3;
			return true;
		}
		if (mForcedOpcodePrefix == .EVEX)
		{
			// {evex} cmp is ccmpt {dfv=}, and {evex} test is ctestt {dfv=}.
			let name = X86MCTargetDesc.InstrInfo.GetName(inst.mOpcode);
			if ((!IsNumbered(name, "CMP") && !IsNumbered(name, "TEST")) || name.Contains('_'))
				return false;
			let newOpcode = X86MCTargetDesc.InstrInfo.FindOpcode(scope $"C{name}");
			if (newOpcode <= 0)
				return false;
			inst.mFlags &= ~X86.IP_USE_EVEX;
			inst.mOpcode = (.)newOpcode;
			inst.AddImm(0).AddImm(10);
			return true;
		}
		return false;
	}

	bool ValidateInstruction(MCInst inst, char8* location)
	{
		let name = X86MCTargetDesc.InstrInfo.GetName(inst.mOpcode);
		switch (name)
		{
		case "TCMMIMFP16PS", "TCMMRLFP16PS", "TDPBF16PS", "TDPFP16PS", "TDPBSSD", "TDPBSUD", "TDPBUSD", "TDPBUUD":
			let dest = inst[0].Reg;
			let source1 = inst[2].Reg;
			let source2 = inst[3].Reg;
			if ((dest == source1) || (dest == source2) || (source1 == source2))
				return mParser.Error(location, "all tmm registers must be distinct");
		}

		let tsFlags = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode).mTSFlags;
		let encoding = tsFlags & X86II.EncodingMask;
		if ((encoding == X86II.VEX) || (encoding == X86II.XOP))
			return false;
		MCRegister highReg = 0;
		var usesRex = ((tsFlags & X86II.REX_W) != 0) || (encoding == X86II.EVEX) || (mForcedOpcodePrefix == .REX) || (mForcedOpcodePrefix == .REX2);
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsReg)
				continue;
			let register = inst[i].Reg;
			if (X86.IsHighByteReg(register))
				highReg = register;
			if (X86.IsX86_64NonExtLowByteReg(register) || X86EncodingOptimization.IsExtendedReg(register))
				usesRex = true;
		}
		if ((highReg == 0) || !usesRex)
			return false;
		return mParser.Error(location,
			scope $"can't encode '{X86MCTargetDesc.RegisterInfo.GetAsmName(highReg)}' in an instruction requiring EVEX/REX2/REX prefix");
	}

	bool Emit(MCInst inst, char8* location)
	{
		if (ValidateInstruction(inst, location))
			return true;
		while (ProcessInstruction(inst))
		{
		}
		inst.mMode = Mode;
		// The table does not mark some of the instructions for 64-bit integers. Upstream drops the prefix they need.
		let tsFlags = X86MCTargetDesc.InstrInfo.Get(inst.mOpcode).mTSFlags;
		if (!Is64Bit && ((tsFlags & X86II.REX_W) != 0) && ((tsFlags & X86II.EncodingMask) == 0))
			return mParser.Error(location, "instruction requires: 64-bit mode");
		mParser.mStreamer.EmitInstruction(inst);
		return false;
	}

	bool MatchAndEmit(char8* location, List<X86Operand> operands, uint32 prefixes)
	{
		// The forms that wait for exceptions of the FPU are two instructions.
		StringView replacement = default;
		switch (operands[0].mToken)
		{
		case "finit": replacement = "fninit";
		case "fsave": replacement = "fnsave";
		case "fstcw", "fstcww": replacement = "fnstcw";
		case "fstenv": replacement = "fnstenv";
		case "fstsw", "fstsww": replacement = "fnstsw";
		case "fclex": replacement = "fnclex";
		}
		if (!replacement.IsEmpty)
		{
			mParser.mStreamer.EmitInstruction(scope .(X86.WAIT) { mMode = Mode });
			operands[0].mToken = replacement;
		}

		let inst = scope MCInst(0, prefixes) { mMode = mIsCode16GCC ? X86Mode.Is32Bit : Mode };
		switch (mForcedOpcodePrefix)
		{
		case .Default:
		case .REX: inst.mFlags |= X86.IP_USE_REX;
		case .REX2: inst.mFlags |= X86.IP_USE_REX2;
		case .VEX: inst.mFlags |= X86.IP_USE_VEX;
		case .VEX2: inst.mFlags |= X86.IP_USE_VEX2;
		case .VEX3: inst.mFlags |= X86.IP_USE_VEX3;
		case .EVEX: inst.mFlags |= X86.IP_USE_EVEX;
		}
		switch (mForcedDispEncoding)
		{
		case .Default:
		case .Disp8: inst.mFlags |= X86.IP_USE_DISP8;
		case .Disp32: inst.mFlags |= X86.IP_USE_DISP32;
		}

		if (mIsIntel)
			return MatchAndEmitIntel(location, operands, inst);

		let matcher = X86AsmMatcher.Instance;
		delegate bool(MCInst) isSupported = scope => IsSupported;
		let mode = inst.mMode;
		if (mHasForcedData32)
			inst.mMode = X86Mode.Is32Bit;
		let original = matcher.Match(operands, inst, isSupported, let errorInfo, var missingFeature);
		inst.mMode = mode;
		let errorLocation = ((errorInfo > 0) && (errorInfo < operands.Count)) ? operands[errorInfo].mLocation : location;
		switch (original)
		{
		case .Success: return Emit(inst, location);
		case .InvalidImmUnsignedi4: return mParser.Error(errorLocation, "immediate must be an integer in range [0, 15]");
		case .InvalidImmUnsignedi6: return mParser.Error(errorLocation, "immediate must be an integer in range [0, 63]");
		case .InvalidTiedOperand: return mParser.Error(errorLocation, "operand must match destination register");
		case .MissingFeature: return mParser.Error(location, scope $"instruction requires: {missingFeature}");
		case .InvalidOperand, .MnemonicFail, .Unsupported:
		}

		// Tries the sizes of integers, or of floating point values for instructions of the x87 FPU.
		let baseName = operands[0].mToken;
		if (baseName.IsEmpty)
			return mParser.Error(location, "instruction must have size higher than 0");
		let isFP = baseName[0] == 'f';
		let suffixes = isFP ? "slt" : "bwlq";
		int32[4] integerSizes = .(8, 16, 32, 64);
		int32[4] fpSizes = .(32, 64, 80, 0);
		// Vector instructions only take a suffix that is the size of their memory operand.
		var hasVectorReg = false;
		int memOperand = -1;
		for (var operand in ref operands)
		{
			if (operand.IsVectorReg)
				hasVectorReg = true;
			else if (operand.IsMem)
			{
				memOperand = @operand.Index;
				break;
			}
		}
		X86AsmMatcher.Result[4] results = .(.MnemonicFail, .MnemonicFail, .MnemonicFail, .MnemonicFail);
		int[X86AsmMatcher.Result.Unsupported.Underlying + 1] counts = .();
		let successful = scope MCInst();
		let name = scope String();
		if ((memOperand >= 0) || !hasVectorReg)
		{
			for (int i < suffixes.Length)
			{
				name.Set(baseName);
				name.Append(suffixes[i]);
				operands[0].mToken = name;
				if ((memOperand >= 0) && hasVectorReg)
					operands[memOperand].mSize = isFP ? fpSizes[i] : integerSizes[i];
				results[i] = matcher.Match(operands, inst, isSupported, ?, let feature);
				if (results[i] == .Success)
					successful.CopyFrom(inst);
				else if (results[i] == .MissingFeature)
					missingFeature = feature;
			}
		}
		operands[0].mToken = baseName;
		for (let result in results)
			counts[(int)result]++;

		let numSuccessful = counts[(int)X86AsmMatcher.Result.Success];
		if (numSuccessful == 1)
			return Emit(successful, location);
		if (numSuccessful > 1)
		{
			let message = scope String("ambiguous instructions require an explicit suffix (could be ");
			int count = 0;
			for (int i < suffixes.Length)
			{
				if (results[i] != .Success)
					continue;
				if (count != 0)
					message.Append(", ");
				if (++count == numSuccessful)
					message.Append("or ");
				message.AppendF("'{}{}'", baseName, suffixes[i]);
			}
			return mParser.Error(location, message..Append(')'));
		}
		if (counts[(int)X86AsmMatcher.Result.MnemonicFail] == 4)
		{
			if (original == .MnemonicFail)
				return mParser.Error(location, scope $"invalid instruction mnemonic '{baseName}'");
			if (original == .Unsupported)
				return mParser.Error(location, "unsupported instruction");
			if (errorInfo >= operands.Count)
				return mParser.Error(location, "too few operands for instruction");
			return mParser.Error(errorLocation, "invalid operand for instruction");
		}
		if (counts[(int)X86AsmMatcher.Result.Unsupported] == 1)
			return mParser.Error(location, "unsupported instruction");
		if (counts[(int)X86AsmMatcher.Result.MissingFeature] == 1)
			return mParser.Error(location, scope $"instruction requires: {missingFeature}");
		if (counts[(int)X86AsmMatcher.Result.InvalidOperand] == 1)
			return mParser.Error(location, "invalid operand for instruction");
		return mParser.Error(location, "unknown use of instruction mnemonic without a size suffix");
	}
}
