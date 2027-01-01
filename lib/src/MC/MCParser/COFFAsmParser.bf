// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCParser/COFFAsmParser.cpp
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// Directives for COFF sections, symbols and unwind information.
extension AsmParser
{
	const uint32 cReadWriteCOFF = COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_MEM_WRITE;

	MCTargetAsmParser.DirectiveResult ParseCOFFDirective(StringView name, char8* location)
	{
		bool failed;
		switch (name)
		{
		case ".text": failed = ParseCOFFSectionSwitch(name, COFF.IMAGE_SCN_CNT_CODE | COFF.IMAGE_SCN_MEM_EXECUTE | COFF.IMAGE_SCN_MEM_READ);
		case ".data": failed = ParseCOFFSectionSwitch(name, COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | cReadWriteCOFF);
		case ".bss": failed = ParseCOFFSectionSwitch(name, COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA | cReadWriteCOFF);
		case ".section": failed = ParseCOFFSectionArguments();
		case ".pushsection":
			mStreamer.PushSection();
			failed = ParseCOFFSectionArguments();
			if (failed)
				mStreamer.PopSection();
		case ".popsection": failed = Check(!mStreamer.PopSection(), ".popsection without corresponding .pushsection");
		case ".def":
			MCSymbol symbol = null;
			failed = ParseSymbolOfDirective(ref symbol);
			if (!failed)
			{
				mStreamer.BeginCOFFSymbolDef(symbol);
				Lex();
			}
		case ".scl", ".type":
			int64 value = 0;
			failed = ParseAbsoluteExpression(ref value) || ParseEndOfDirective();
			if (!failed)
			{
				if (name == ".scl")
					mStreamer.EmitCOFFSymbolStorageClass((.)value);
				else
					mStreamer.EmitCOFFSymbolType((.)value);
			}
		case ".endef":
			Lex();
			mStreamer.EndCOFFSymbolDef();
			failed = false;
		case ".secrel32": failed = ParseDirectiveSecRel32();
		case ".safeseh", ".secidx", ".symidx", ".secnum", ".secoffset":
			MCSymbol symbol = null;
			failed = ParseSymbolOfDirective(ref symbol) || ParseEndOfDirective();
			if (!failed)
			{
				switch (name)
				{
				case ".safeseh": mStreamer.EmitCOFFSafeSEH(symbol);
				case ".secidx": mStreamer.EmitCOFFSectionIndex(symbol);
				case ".symidx": mStreamer.EmitCOFFSymbolIndex(symbol);
				case ".secnum": mStreamer.EmitCOFFSecNumber(symbol);
				default: mStreamer.EmitCOFFSecOffset(symbol);
				}
			}
		case ".linkonce": failed = ParseDirectiveLinkOnce(location);
		case ".rva": failed = ParseMany(scope => ParseImageRelativeSymbol);
		case ".weak": failed = ParseCOFFWeakSymbols(.Weak);
		case ".weak_anti_dep": failed = ParseCOFFWeakSymbols(.WeakAntiDep);
		case ".cg_profile": failed = ParseDirectiveCGProfile();
		default: return ParseSEHDirective(name, location);
		}
		return failed ? .Failure : .Success;
	}

	/// The directives for unwind information that are the same for all targets.
	MCTargetAsmParser.DirectiveResult ParseSEHDirective(StringView name, char8* location)
	{
		switch (name)
		{
		case ".seh_proc":
			MCSymbol symbol = null;
			if (ParseSymbol(ref symbol) || ParseEndOfDirective())
				return .Failure;
			mStreamer.EmitWinCFIStartProc(symbol, location);
			return .Success;
		case ".seh_handler": return ParseSEHHandler(location) ? .Failure : .Success;
		case ".seh_stackalloc":
			int64 size = 0;
			if (ParseAbsoluteExpression(ref size) || ParseEndOfDirective())
				return .Failure;
			mStreamer.EmitWinCFIAllocStack((.)size, location);
			return .Success;
		case ".seh_unwindversion":
			if (!mLexer.Is(.Integer))
			{
				TokError("expected unwind version number");
				return .Failure;
			}
			let version = Token.IntValue;
			Lex();
			if ((version < 1) || (version > uint8.MaxValue))
			{
				Error(location, "invalid unwind version");
				return .Failure;
			}
			if (ParseEndOfDirective())
				return .Failure;
			mStreamer.EmitWinCFIUnwindVersion((.)version, location);
			return .Success;
		case ".seh_endproc":
			Lex();
			mStreamer.EmitWinCFIEndProc(location);
		case ".seh_endfunclet":
			Lex();
			mStreamer.EmitWinCFIFuncletOrFuncEnd(location);
		case ".seh_startchained":
			Lex();
			mStreamer.EmitWinCFIStartChained(location);
		case ".seh_endchained":
			Lex();
			mStreamer.EmitWinCFIEndChained(location);
		case ".seh_handlerdata":
			Lex();
			mStreamer.EmitWinEHHandlerData();
		case ".seh_endprologue":
			Lex();
			mStreamer.EmitWinCFIEndProlog(location);
		case ".seh_startepilogue":
			Lex();
			mStreamer.EmitWinCFIBeginEpilogue(location);
		case ".seh_endepilogue":
			Lex();
			mStreamer.EmitWinCFIEndEpilogue(location);
		case ".seh_unwindv2start":
			Lex();
			mStreamer.EmitWinCFIUnwindV2Start(location);
		default: return .NoMatch;
		}
		return .Success;
	}

	bool ParseSymbolOfDirective(ref MCSymbol symbol) => ParseSymbol(ref symbol) && TokError("expected identifier in directive");

	bool ParseEndOfDirective() => ParseToken(.EndOfStatement, "unexpected token in directive");

	bool ParseCOFFSectionSwitch(StringView name, uint32 characteristics, StringView comdat = "", uint32 selection = 0,
		uint32 uniqueID = MCSection.cNonUniqueID)
	{
		if (ParseToken(.EndOfStatement, "unexpected token in section switching directive"))
			return true;
		mStreamer.SwitchSection(mContext.GetCOFFSection(name, characteristics, comdat, selection, uniqueID));
		return false;
	}

	bool ParseCOFFSectionFlags(StringView name, StringView text, out uint32 flags)
	{
		flags = 0;
		bool isAllocated = false, isCode = false, isLoaded = false, isData = false, isShared = false, isNotLoaded = false;
		bool isNotReadable = false, isNotWritable = false, isDiscardable = false, isInfo = false;
		bool isReadOnlyRemoved = false;
		for (let c in text.RawChars)
		{
			switch (c)
			{
			case 'a': // Ignored.
			case 'b': // bss section
				isAllocated = true;
				if (isData)
					return TokError("conflicting section flags 'b' and 'd'.");
				isLoaded = false;
			case 'd': // data section
				isData = true;
				if (isAllocated)
					return TokError("conflicting section flags 'b' and 'd'.");
				isNotWritable = false;
				isLoaded |= !isNotLoaded;
			case 'n': // section is not loaded
				isNotLoaded = true;
				isLoaded = false;
			case 'D': isDiscardable = true;
			case 'r': // read-only
				isReadOnlyRemoved = false;
				isNotWritable = true;
				isData |= !isCode;
				isLoaded |= !isNotLoaded;
			case 's': // shared section
				isShared = true;
				isData = true;
				isNotWritable = false;
				isLoaded |= !isNotLoaded;
			case 'w': // writable
				isNotWritable = false;
				isReadOnlyRemoved = true;
			case 'x': // executable section
				isCode = true;
				isLoaded |= !isNotLoaded;
				isNotWritable |= !isReadOnlyRemoved;
			case 'y': // not readable
				isNotReadable = true;
				isNotWritable = true;
			case 'i': isInfo = true;
			default: return TokError("unknown flag");
			}
		}
		// Without any flags it is a data section.
		if (!isAllocated && !isCode && !isLoaded && !isShared && !isNotLoaded && !isNotReadable && !isNotWritable && !isDiscardable && !isInfo)
			isData = true;
		if (isCode)
			flags |= COFF.IMAGE_SCN_CNT_CODE | COFF.IMAGE_SCN_MEM_EXECUTE;
		if (isData)
			flags |= COFF.IMAGE_SCN_CNT_INITIALIZED_DATA;
		if (isAllocated && !isLoaded)
			flags |= COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA;
		if (isNotLoaded)
			flags |= COFF.IMAGE_SCN_LNK_REMOVE;
		if (isDiscardable || name.StartsWith(".debug"))
			flags |= COFF.IMAGE_SCN_MEM_DISCARDABLE;
		if (!isNotReadable)
			flags |= COFF.IMAGE_SCN_MEM_READ;
		if (!isNotWritable)
			flags |= COFF.IMAGE_SCN_MEM_WRITE;
		if (isShared)
			flags |= COFF.IMAGE_SCN_MEM_SHARED;
		if (isInfo)
			flags |= COFF.IMAGE_SCN_LNK_INFO;
		return false;
	}

	/// .section name [, "flags"] [, type, symbol] [, unique, number]
	bool ParseCOFFSectionArguments()
	{
		if (!mLexer.Is(.Identifier) && !mLexer.Is(.String))
			return TokError("expected identifier in directive");
		let name = scope String(Token.Identifier);
		Lex();
		uint32 flags = COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | cReadWriteCOFF;
		if (ParseOptionalToken(.Comma))
		{
			if (!mLexer.Is(.String))
				return TokError("expected string in directive");
			let text = Token.Identifier;
			Lex();
			if (ParseCOFFSectionFlags(name, text, out flags))
				return true;
		}
		uint32 selection = 0;
		StringView comdat = default;
		if (mLexer.Is(.Comma))
		{
			AsmToken[1] next = ?;
			mLexer.PeekTokens(.(&next, 1), true);
			if (next[0].mText != "unique")
			{
				Lex();
				flags |= COFF.IMAGE_SCN_LNK_COMDAT;
				if (!mLexer.Is(.Identifier))
					return TokError("expected comdat type such as 'discard' or 'largest' after protection bits");
				if (ParseCOMDATType(ref selection) || ParseToken(.Comma, "expected comma in directive"))
					return true;
				if (ParseIdentifier(ref comdat))
					return TokError("expected identifier in directive");
			}
		}
		uint32 uniqueID = MCSection.cNonUniqueID;
		if (MaybeParseUniqueID(ref uniqueID))
			return true;
		if (!mLexer.Is(.EndOfStatement))
			return TokError("unexpected token in directive");
		return ParseCOFFSectionSwitch(name, flags, comdat, selection, uniqueID);
	}

	bool ParseCOMDATType(ref uint32 selection)
	{
		let name = Token.Identifier;
		switch (name)
		{
		case "one_only": selection = COFF.IMAGE_COMDAT_SELECT_NODUPLICATES;
		case "discard": selection = COFF.IMAGE_COMDAT_SELECT_ANY;
		case "same_size": selection = COFF.IMAGE_COMDAT_SELECT_SAME_SIZE;
		case "same_contents": selection = COFF.IMAGE_COMDAT_SELECT_EXACT_MATCH;
		case "associative": selection = COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE;
		case "largest": selection = COFF.IMAGE_COMDAT_SELECT_LARGEST;
		case "newest": selection = COFF.IMAGE_COMDAT_SELECT_NEWEST;
		default: return TokError(scope $"unrecognized COMDAT type '{name}'");
		}
		Lex();
		return false;
	}

	/// .linkonce [ type ]
	bool ParseDirectiveLinkOnce(char8* location)
	{
		uint32 selection = COFF.IMAGE_COMDAT_SELECT_ANY;
		if (mLexer.Is(.Identifier) && ParseCOMDATType(ref selection))
			return true;
		let section = mStreamer.mCurrentSection;
		if (selection == COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE)
			return Error(location, "cannot make section associative with .linkonce");
		if ((section.mFlags & COFF.IMAGE_SCN_LNK_COMDAT) != 0)
			return Error(location, scope $"section '{section.mName}' is already linkonce");
		section.mSelection = selection;
		section.mFlags |= COFF.IMAGE_SCN_LNK_COMDAT;
		return Check(!mLexer.Is(.EndOfStatement), "unexpected token in directive");
	}

	bool ParseDirectiveSecRel32()
	{
		MCSymbol symbol = null;
		if (ParseSymbolOfDirective(ref symbol))
			return true;
		int64 offset = 0;
		let offsetLocation = mLexer.Loc;
		if (mLexer.Is(.Plus) && ParseAbsoluteExpression(ref offset))
			return true;
		if (!mLexer.Is(.EndOfStatement))
			return TokError("unexpected token in directive");
		if ((offset < 0) || (offset > uint32.MaxValue))
			return Error(offsetLocation,
				"invalid '.secrel32' directive offset, can't be less than zero or greater than std::numeric_limits<uint32_t>::max()");
		Lex();
		mStreamer.EmitCOFFSecRel32(symbol, (.)offset);
		return false;
	}

	/// One of the operands of .rva.
	bool ParseImageRelativeSymbol()
	{
		MCSymbol symbol = null;
		if (ParseSymbolOfDirective(ref symbol))
			return true;
		int64 offset = 0;
		let offsetLocation = mLexer.Loc;
		if ((mLexer.Is(.Plus) || mLexer.Is(.Minus)) && ParseAbsoluteExpression(ref offset))
			return true;
		if ((offset < int32.MinValue) || (offset > int32.MaxValue))
			return Error(offsetLocation, "invalid '.rva' directive offset, can't be less than -2147483648 or greater than 2147483647");
		mStreamer.EmitCOFFImgRel32(symbol, offset);
		return false;
	}

	bool ParseCOFFWeakSymbols(MCSymbolAttr attribute)
	{
		while (!mLexer.Is(.EndOfStatement))
		{
			MCSymbol symbol = null;
			if (ParseSymbolOfDirective(ref symbol))
				return true;
			mStreamer.EmitSymbolAttribute(symbol, attribute);
			if (mLexer.Is(.EndOfStatement))
				break;
			if (ParseToken(.Comma, "unexpected token in directive"))
				return true;
		}
		Lex();
		return false;
	}

	/// .seh_handler symbol, @unwind [, @except]
	bool ParseSEHHandler(char8* location)
	{
		MCSymbol handler = null;
		if (ParseSymbol(ref handler) || ParseToken(.Comma, "you must specify one or both of @unwind or @except"))
			return true;
		bool isForUnwind = false, isForExcept = false;
		if (ParseAtUnwindOrAtExcept(ref isForUnwind, ref isForExcept))
			return true;
		if (ParseOptionalToken(.Comma) && ParseAtUnwindOrAtExcept(ref isForUnwind, ref isForExcept))
			return true;
		if (ParseEndOfDirective())
			return true;
		mStreamer.EmitWinEHHandler(handler, isForUnwind, isForExcept, location);
		return false;
	}

	bool ParseAtUnwindOrAtExcept(ref bool isForUnwind, ref bool isForExcept)
	{
		if (!mLexer.Is(.At) && !mLexer.Is(.Percent))
			return TokError("a handler attribute must begin with '@' or '%'");
		let start = mLexer.Loc;
		Lex();
		StringView name = default;
		if (ParseIdentifier(ref name) || ((name != "unwind") && (name != "except")))
			return Error(start, "expected @unwind or @except");
		if (name == "unwind")
			isForUnwind = true;
		else
			isForExcept = true;
		return false;
	}
}
