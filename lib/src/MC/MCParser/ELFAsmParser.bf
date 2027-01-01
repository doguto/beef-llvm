// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCParser/ELFAsmParser.cpp
using System;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Directives for ELF sections and symbols.
extension AsmParser
{
	const uint32 cText = ELF.SHF_ALLOC | ELF.SHF_EXECINSTR;
	const uint32 cData = ELF.SHF_ALLOC | ELF.SHF_WRITE;

	MCTargetAsmParser.DirectiveResult ParseELFDirective(StringView name, char8* location)
	{
		bool failed;
		switch (name)
		{
		case ".data": failed = ParseSectionSwitch(name, ELF.SHT_PROGBITS, cData);
		case ".text": failed = ParseSectionSwitch(name, ELF.SHT_PROGBITS, cText);
		case ".bss": failed = ParseSectionSwitch(name, ELF.SHT_NOBITS, cData);
		case ".rodata": failed = ParseSectionSwitch(name, ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
		case ".tdata": failed = ParseSectionSwitch(name, ELF.SHT_PROGBITS, cData | ELF.SHF_TLS);
		case ".tbss": failed = ParseSectionSwitch(name, ELF.SHT_NOBITS, cData | ELF.SHF_TLS);
		case ".section": failed = ParseSectionArguments(false, location);
		case ".pushsection":
			mStreamer.PushSection();
			failed = ParseSectionArguments(true, location);
			if (failed)
				mStreamer.PopSection();
		case ".popsection": failed = Check(!mStreamer.PopSection(), ".popsection without corresponding .pushsection");
		case ".previous":
			failed = Check(mStreamer.mPreviousSection == null, ".previous without corresponding .section");
			if (!failed)
				mStreamer.SwitchSection(mStreamer.mPreviousSection, mStreamer.mPreviousSubsection);
		case ".subsection": failed = ParseDirectiveSubsection();
		case ".size": failed = ParseDirectiveSize();
		case ".type": failed = ParseDirectiveType();
		case ".ident": failed = ParseDirectiveIdent();
		case ".cg_profile": failed = ParseDirectiveCGProfile();
		case ".version": failed = ParseDirectiveVersion();
		case ".symver": failed = ParseDirectiveSymver();
		case ".weakref": failed = ParseDirectiveWeakref();
		case ".weak": failed = ParseDirectiveSymbolAttribute(.Weak);
		case ".local": failed = ParseDirectiveSymbolAttribute(.Local);
		case ".hidden": failed = ParseDirectiveSymbolAttribute(.Hidden);
		case ".internal": failed = ParseDirectiveSymbolAttribute(.Internal);
		case ".protected": failed = ParseDirectiveSymbolAttribute(.Protected);
		default: return .NoMatch;
		}
		return failed ? .Failure : .Success;
	}

	bool ParseDirectiveSymbolAttribute(MCSymbolAttr attribute) => ParseMany(scope () =>
		{
			StringView name = default;
			if (ParseIdentifier(ref name))
				return TokError("expected identifier");
			if (!IsDiscarded(name))
				mStreamer.EmitSymbolAttribute(mContext.ParseSymbol(name), attribute);
			return false;
		});

	/// Parses the number of a subsection. value stays null if there is none.
	bool ParseSubsection(ref MCExpr value) => !mLexer.Is(.EndOfStatement) && !mLexer.Is(.Comma) && ParseExpression(ref value);

	/// subsection is null for the first one.
	bool SwitchSection(MCSection section, MCExpr subsection)
	{
		int64 number = 0;
		if (subsection != null)
		{
			if (!subsection.EvaluateAsAbsolute(out number, mStreamer.Assembler))
				return Error(subsection.mLocation, "cannot evaluate subsection number");
			if ((number < 0) || (number > int32.MaxValue))
				return Error(subsection.mLocation, scope $"subsection number {number} is not within [0,2147483647]");
		}
		mStreamer.SwitchSection(section, (.)number);
		return false;
	}

	bool ParseDirectiveSubsection()
	{
		MCExpr subsection = null;
		return CheckForValidSection() || ParseSubsection(ref subsection) || ParseEOL() || SwitchSection(mStreamer.mCurrentSection, subsection);
	}

	bool ParseSectionSwitch(StringView name, uint32 type, uint32 flags)
	{
		MCExpr subsection = null;
		return ParseSubsection(ref subsection) || ParseEOL() || SwitchSection(mContext.GetELFSection(name, type, flags), subsection);
	}

	/// Parses a name that may consist of several tokens without space between them.
	bool ParseSectionName(ref StringView name)
	{
		if (mLexer.Is(.String))
		{
			name = Token.Identifier;
			Lex();
			return false;
		}
		let start = mLexer.Loc;
		int size = 0;
		while (!HasPendingError && !mLexer.Is(.Comma) && !mLexer.Is(.EndOfStatement))
		{
			size += Token.mText.Length;
			Lex();
			if (start + size != mLexer.Loc)
				break;
		}
		name = .(start, size);
		return size == 0;
	}

	bool ParseSectionFlags(StringView text, ref uint32 flags, ref bool useLastGroup)
	{
		if ((text.Length > 0) && text[0].IsDigit)
		{
			let isHex = text.StartsWith("0x", .OrdinalIgnoreCase);
			if (!(uint32.Parse(isHex ? text.Substring(2) : text, isHex ? .HexNumber : .Number) case .Ok(let value)))
				return TokError("unknown flag");
			flags |= value;
			return false;
		}
		for (let c in text.RawChars)
		{
			switch (c)
			{
			case 'a': flags |= ELF.SHF_ALLOC;
			case 'e': flags |= ELF.SHF_EXCLUDE;
			case 'x': flags |= ELF.SHF_EXECINSTR;
			case 'w': flags |= ELF.SHF_WRITE;
			case 'o': flags |= ELF.SHF_LINK_ORDER;
			case 'M': flags |= ELF.SHF_MERGE;
			case 'S': flags |= ELF.SHF_STRINGS;
			case 'T': flags |= ELF.SHF_TLS;
			case 'G': flags |= ELF.SHF_GROUP;
			case 'l': flags |= ELF.SHF_X86_64_LARGE;
			case 'R': flags |= mContext.IsSolaris ? ELF.SHF_SUNW_NODISCARD : ELF.SHF_GNU_RETAIN;
			case '?': useLastGroup = true;
			default: return TokError("unknown flag");
			}
		}
		return false;
	}

	/// Parses ,@type if there is something.
	bool MaybeParseSectionType(ref StringView type)
	{
		if (!ParseOptionalToken(.Comma))
			return false;
		if (!mLexer.Is(.At) && !mLexer.Is(.Percent) && !mLexer.Is(.String))
			return TokError("expected '@<type>', '%<type>' or \"<type>\"");
		if (!mLexer.Is(.String))
			Lex();
		if (mLexer.Is(.Integer))
		{
			type = Token.mText;
			Lex();
			return false;
		}
		return Check(ParseIdentifier(ref type), "expected identifier");
	}

	bool ParseGroup(ref StringView group, ref bool isComdat)
	{
		if (!ParseOptionalToken(.Comma))
			return TokError("expected group name");
		if (mLexer.Is(.Integer))
		{
			group = Token.mText;
			Lex();
		}
		else if (ParseIdentifier(ref group))
			return TokError("invalid group name");
		if (!mLexer.Is(.Comma))
			return false;
		// What follows may also be the unique ID.
		AsmToken[1] next = ?;
		mLexer.PeekTokens(.(&next, 1));
		if (next[0].mText == "unique")
			return false;
		Lex();
		StringView linkage = default;
		if (ParseIdentifier(ref linkage))
			return TokError("invalid linkage");
		isComdat = true;
		return Check(linkage != "comdat", "Linkage must be 'comdat'");
	}

	bool ParseLinkedToSym(ref MCSymbol symbol)
	{
		if (!ParseOptionalToken(.Comma))
			return TokError("expected linked-to symbol");
		let location = mLexer.Loc;
		StringView name = default;
		if (ParseIdentifier(ref name))
		{
			if (Token.mText != "0")
				return TokError("invalid linked-to symbol");
			Lex();
			return false;
		}
		symbol = mContext.LookupSymbol(name);
		if ((symbol == null) || !symbol.IsInSection)
			return Error(location, scope $"linked-to symbol is not in a section: {name}");
		return false;
	}

	/// Parses ,unique,N if there is something.
	bool MaybeParseUniqueID(ref uint32 uniqueID)
	{
		if (!ParseOptionalToken(.Comma))
			return false;
		StringView keyword = default;
		if (ParseIdentifier(ref keyword) || (keyword != "unique"))
			return TokError("expected 'unique'");
		int64 value = 0;
		if (ParseComma() || ParseAbsoluteExpression(ref value))
			return true;
		if ((value < 0) || (value >= MCSection.cNonUniqueID))
			return TokError("unique id must be positive");
		uniqueID = (.)value;
		return false;
	}

	/// Whether name is prefix or starts with it and a dot.
	static bool HasPrefix(StringView name, StringView prefix) => name.StartsWith(prefix) && ((name.Length == prefix.Length) || (name[prefix.Length] == '.'));

	static uint32 GetDefaultSectionFlags(StringView name)
	{
		if (HasPrefix(name, ".rodata") || (name == ".rodata1"))
			return ELF.SHF_ALLOC;
		if ((name == ".fini") || (name == ".init") || HasPrefix(name, ".text"))
			return cText;
		if (HasPrefix(name, ".data") || (name == ".data1") || HasPrefix(name, ".bss") || HasPrefix(name, ".init_array") ||
			HasPrefix(name, ".fini_array") || HasPrefix(name, ".preinit_array"))
			return cData;
		if (HasPrefix(name, ".tdata") || HasPrefix(name, ".tbss"))
			return cData | ELF.SHF_TLS;
		return 0;
	}

	static uint32 GetDefaultSectionType(StringView name)
	{
		if (name.StartsWith(".note"))
			return ELF.SHT_NOTE;
		if (HasPrefix(name, ".init_array"))
			return ELF.SHT_INIT_ARRAY;
		if (HasPrefix(name, ".bss") || HasPrefix(name, ".tbss"))
			return ELF.SHT_NOBITS;
		if (HasPrefix(name, ".fini_array"))
			return ELF.SHT_FINI_ARRAY;
		if (HasPrefix(name, ".preinit_array"))
			return ELF.SHT_PREINIT_ARRAY;
		return ELF.SHT_PROGBITS;
	}

	bool ParseSectionArguments(bool isPush, char8* location)
	{
		StringView name = default;
		if (ParseSectionName(ref name))
			return TokError("expected identifier");

		uint32 flags = GetDefaultSectionFlags(name);
		uint32 extraFlags = 0;
		var useLastGroup = false;
		StringView typeName = default;
		int64 entrySize = 0;
		StringView group = default;
		var isComdat = false;
		MCSymbol linkedTo = null;
		uint32 uniqueID = MCSection.cNonUniqueID;
		MCExpr subsection = null;
		var hasFlags = ParseOptionalToken(.Comma);
		if (hasFlags && isPush && !mLexer.Is(.String))
		{
			if (ParseSubsection(ref subsection))
				return true;
			hasFlags = ParseOptionalToken(.Comma);
		}
		if (hasFlags)
		{
			// Flags such as #alloc are comments on x86.
			if (!mLexer.Is(.String))
				return TokError("expected string");
			let text = Token.StringContents;
			Lex();
			if (ParseSectionFlags(text, ref extraFlags, ref useLastGroup))
				return true;
			flags |= extraFlags;

			let isMergeable = (flags & ELF.SHF_MERGE) != 0;
			let isGrouped = (flags & ELF.SHF_GROUP) != 0;
			if (isGrouped && useLastGroup)
				return TokError("Section cannot specifiy a group name while also acting as a member of the last group");
			if (MaybeParseSectionType(ref typeName))
				return true;
			if (typeName.IsEmpty)
			{
				if (isMergeable)
					return TokError("Mergeable section must specify the type");
				if (isGrouped)
					return TokError("Group section must specify the type");
			}
			if (isMergeable || (typeName == "llvm_cfi_jump_table"))
			{
				if (!ParseOptionalToken(.Comma))
					return TokError("expected the entry size");
				if (ParseAbsoluteExpression(ref entrySize) || Check(entrySize <= 0, "entry size must be positive"))
					return true;
			}
			if (((flags & ELF.SHF_LINK_ORDER) != 0) && ParseLinkedToSym(ref linkedTo))
				return true;
			if (isGrouped && ParseGroup(ref group, ref isComdat))
				return true;
			if (MaybeParseUniqueID(ref uniqueID))
				return true;
		}
		if (ParseToken(.EndOfStatement, "expected end of directive"))
			return true;

		uint32 type = 0;
		switch (typeName)
		{
		case "": type = GetDefaultSectionType(name);
		case "init_array": type = ELF.SHT_INIT_ARRAY;
		case "fini_array": type = ELF.SHT_FINI_ARRAY;
		case "preinit_array": type = ELF.SHT_PREINIT_ARRAY;
		case "nobits": type = ELF.SHT_NOBITS;
		case "progbits": type = ELF.SHT_PROGBITS;
		case "note": type = ELF.SHT_NOTE;
		case "unwind": type = ELF.SHT_X86_64_UNWIND;
		case "llvm_odrtab": type = ELF.SHT_LLVM_ODRTAB;
		case "llvm_linker_options": type = ELF.SHT_LLVM_LINKER_OPTIONS;
		case "llvm_call_graph_profile": type = ELF.SHT_LLVM_CALL_GRAPH_PROFILE;
		case "llvm_dependent_libraries": type = ELF.SHT_LLVM_DEPENDENT_LIBRARIES;
		case "llvm_sympart": type = ELF.SHT_LLVM_SYMPART;
		case "llvm_bb_addr_map": type = ELF.SHT_LLVM_BB_ADDR_MAP;
		case "llvm_offloading": type = ELF.SHT_LLVM_OFFLOADING;
		case "llvm_lto": type = ELF.SHT_LLVM_LTO;
		case "llvm_jt_sizes": type = ELF.SHT_LLVM_JT_SIZES;
		case "llvm_cfi_jump_table": type = ELF.SHT_LLVM_CFI_JUMP_TABLE;
		case "llvm_call_graph": type = ELF.SHT_LLVM_CALL_GRAPH;
		default:
			let isHex = typeName.StartsWith("0x", .OrdinalIgnoreCase);
			if (!(uint32.Parse(isHex ? typeName.Substring(2) : typeName, isHex ? .HexNumber : .Number) case .Ok(out type)))
				return TokError(scope $"unknown section type '{typeName}'");
		}

		if (useLastGroup && (mStreamer.mCurrentSection != null) && (mStreamer.mCurrentSection.mGroup != null))
		{
			group = mStreamer.mCurrentSection.mGroup.mName;
			isComdat = mStreamer.mCurrentSection.mIsComdat;
			flags |= ELF.SHF_GROUP;
		}
		let section = mContext.GetELFSection(name, type, flags, (.)entrySize, group, isComdat, uniqueID, linkedTo);
		if (SwitchSection(section, subsection))
			return true;
		if (!typeName.IsEmpty && (section.mType != type) && !((name == ".eh_frame") && (type == ELF.SHT_PROGBITS)))
			Error(location, scope $"changed section type for {name}, expected: 0x{section.mType:x}");
		if ((extraFlags != 0) || (entrySize != 0) || !typeName.IsEmpty)
		{
			if (section.mFlags != flags)
				Error(location, scope $"changed section flags for {name}, expected: 0x{section.mFlags:x}");
			if (section.mEntrySize != entrySize)
				Error(location, scope $"changed section entsize for {name}, expected: {section.mEntrySize}");
		}
		if ((mContext.mGenDwarf != null) && ((section.mFlags & ELF.SHF_ALLOC) != 0) && ((section.mFlags & ELF.SHF_EXECINSTR) != 0) &&
			mContext.mGenDwarf.AddSection(section) && (mContext.mDwarfVersion <= 2))
			Warning(location, "DWARF2 only supports one section per compilation unit");
		return false;
	}

	bool ParseDirectiveSize()
	{
		MCSymbol symbol = null;
		MCExpr size = null;
		if (ParseSymbol(ref symbol))
			return TokError("expected identifier");
		if (ParseComma() || ParseExpression(ref size) || ParseEOL())
			return true;
		mStreamer.EmitELFSize(symbol, size);
		return false;
	}

	bool ParseDirectiveType()
	{
		MCSymbol symbol = null;
		if (ParseSymbol(ref symbol))
			return TokError("expected identifier");
		// .type name STT_<TYPE>, #type, @type, %type or "type"; the comma is optional.
		ParseOptionalToken(.Comma);
		if (mLexer.Is(.Percent) || mLexer.Is(.At))
			Lex();
		let location = mLexer.Loc;
		StringView type = default;
		if (ParseIdentifier(ref type))
			return TokError("expected symbol type");
		MCSymbolAttr attribute;
		switch (type)
		{
		case "STT_FUNC", "function": attribute = .TypeFunction;
		case "STT_OBJECT", "object": attribute = .TypeObject;
		case "STT_TLS", "tls_object": attribute = .TypeTLS;
		case "STT_COMMON", "common": attribute = .TypeCommon;
		case "STT_NOTYPE", "notype": attribute = .TypeNoType;
		case "STT_GNU_IFUNC", "gnu_indirect_function": attribute = .TypeIndFunction;
		case "gnu_unique_object": attribute = .TypeGnuUniqueObject;
		default: return Error(location, "unsupported attribute");
		}
		if (ParseToken(.EndOfStatement, "expected end of directive"))
			return true;
		mStreamer.EmitSymbolAttribute(symbol, attribute);
		return false;
	}

	/// A string that is used without processing escapes.
	bool ParseRawString(ref StringView text)
	{
		if (!mLexer.Is(.String))
			return TokError("expected string");
		text = Token.StringContents;
		Lex();
		return ParseToken(.EndOfStatement, "expected end of directive");
	}

	bool ParseDirectiveIdent()
	{
		StringView text = default;
		if (ParseRawString(ref text))
			return true;
		mStreamer.EmitIdent(text);
		return false;
	}

	/// .cg_profile identifier, identifier, number
	bool ParseDirectiveCGProfile()
	{
		MCSymbol from = null, to = null;
		if (ParseSymbol(ref from))
			return TokError("expected identifier in directive");
		if (!mLexer.Is(.Comma))
			return TokError("expected a comma");
		Lex();
		if (ParseSymbol(ref to))
			return TokError("expected identifier in directive");
		if (!mLexer.Is(.Comma))
			return TokError("expected a comma");
		Lex();
		int64 count = 0;
		if (!mLexer.Is(.Integer) || ParseAbsoluteExpression(ref count))
			return TokError("unexpected token");
		if (!mLexer.Is(.EndOfStatement))
			return TokError("unexpected token in directive");
		mStreamer.EmitCGProfileEntry(from, to, (.)count);
		return false;
	}

	/// Adds a note with a version of the source.
	bool ParseDirectiveVersion()
	{
		StringView text = default;
		if (ParseRawString(ref text))
			return true;
		mStreamer.PushSection();
		mStreamer.SwitchSection(mContext.GetELFSection(".note", ELF.SHT_NOTE, 0));
		mStreamer.EmitInt32((.)text.Length + 1);
		mStreamer.EmitInt32(0);
		mStreamer.EmitInt32(1);
		mStreamer.EmitBytes(text);
		mStreamer.EmitInt8(0);
		mStreamer.EmitValueToAlignment(4);
		mStreamer.PopSection();
		return false;
	}

	bool ParseDirectiveSymver()
	{
		MCSymbol symbol = null;
		if (ParseSymbol(ref symbol))
			return TokError("expected identifier");
		if (!mLexer.Is(.Comma))
			return TokError("expected a comma");
		Lex();
		StringView name = "";
		if (ParseIdentifier(ref name))
			return TokError("expected identifier");
		if (!name.Contains('@'))
			return TokError("expected a '@' in the name");
		var keepsOriginal = !name.Contains("@@@");
		if (mLexer.Is(.Comma))
		{
			Lex();
			StringView action = "";
			if (ParseIdentifier(ref action) || (action != "remove"))
				return TokError("expected 'remove'");
			keepsOriginal = false;
		}
		if (mLexer.Is(.EndOfStatement))
			Lex();
		mStreamer.EmitSymver(symbol, name, keepsOriginal);
		return false;
	}

	bool ParseDirectiveWeakref()
	{
		MCSymbol alias = null;
		MCSymbol target = null;
		if (Check(ParseSymbol(ref alias), "expected identifier") || ParseComma() || Check(ParseSymbol(ref target), "expected identifier") || ParseEOL())
			return true;
		mStreamer.EmitWeakReference(alias, target);
		return false;
	}
}
