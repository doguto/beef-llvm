// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCParser/AsmParser.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// The directives for CodeView.
extension AsmParser
{
	/// An integer that is a single token.
	public bool ParseIntToken(ref int64 value, StringView message)
	{
		if (!mLexer.Is(.Integer))
			return TokError(message);
		value = (.)Token.mValue;
		Lex();
		return false;
	}

	bool ParseCVFunctionID(ref int64 number)
	{
		let location = mLexer.Loc;
		if (ParseIntToken(ref number, "expected function id"))
			return true;
		if ((number < 0) || (number >= uint32.MaxValue))
			return Error(location, "expected function id within range [0, UINT_MAX)");
		return false;
	}

	bool ParseCVFileID(ref int64 number, StringView directive)
	{
		let location = mLexer.Loc;
		if (ParseIntToken(ref number, "expected file number"))
			return true;
		if (number < 1)
			return Error(location, scope $"file number less than one in '{directive}' directive");
		if (!mContext.CodeView.IsValidFile(number))
			return Error(location, scope $"unassigned file number in '{directive}' directive");
		return false;
	}

	bool ParseCodeViewDirective(StringView directive)
	{
		switch (directive)
		{
		case ".cv_file": return ParseDirectiveCVFile();
		case ".cv_func_id":
			let start = mLexer.Loc;
			int64 number = 0;
			if (ParseCVFunctionID(ref number) || ParseEOL())
				return true;
			if (!mStreamer.EmitCVFuncIdDirective((.)number))
				return Error(start, "function id already allocated");
			return false;
		case ".cv_inline_site_id": return ParseDirectiveCVInlineSiteID();
		case ".cv_loc": return ParseDirectiveCVLoc();
		case ".cv_linetable":
			int64 number = 0;
			MCSymbol begin = null, end = null;
			if (ParseCVFunctionID(ref number) || ParseComma() || ParseCVSymbol(ref begin, "expected identifier in directive") || ParseComma() ||
				ParseCVSymbol(ref end, "expected identifier in directive"))
				return true;
			mStreamer.EmitCVLinetableDirective((.)number, begin, end);
			return false;
		case ".cv_inline_linetable": return ParseDirectiveCVInlineLinetable();
		case ".cv_def_range": return ParseDirectiveCVDefRange();
		case ".cv_string":
			let text = scope String();
			if (CheckForValidSection() || ParseEscapedString(text))
				return true;
			mStreamer.EmitInt32(mContext.CodeView.AddString(text));
			return false;
		case ".cv_stringtable":
			mStreamer.EmitCVStringTableDirective();
			return false;
		case ".cv_filechecksums":
			mStreamer.EmitCVFileChecksumsDirective();
			return false;
		case ".cv_filechecksumoffset":
			int64 number = 0;
			if (ParseIntToken(ref number, "expected integer") || ParseEOL())
				return true;
			mStreamer.EmitCVFileChecksumOffsetDirective((.)number);
			return false;
		default: Runtime.FatalError(scope $"unknown directive {directive}");
		}
	}

	bool ParseCVSymbol(ref MCSymbol symbol, StringView message)
	{
		let location = mLexer.Loc;
		return ParseSymbol(ref symbol) && Error(location, message);
	}

	bool ParseDirectiveCVFile()
	{
		let location = mLexer.Loc;
		int64 number = 0, kind = 0;
		let name = scope String();
		let digits = scope String();
		if (ParseIntToken(ref number, "expected file number"))
			return true;
		if (number < 1)
			return Error(location, "file number less than one");
		if (Check(!mLexer.Is(.String), "unexpected token in '.cv_file' directive") || ParseEscapedString(name))
			return true;
		if (!ParseOptionalToken(.EndOfStatement))
		{
			if (Check(!mLexer.Is(.String), "unexpected token in '.cv_file' directive") || ParseEscapedString(digits) ||
				ParseIntToken(ref kind, "expected checksum kind in '.cv_file' directive") || ParseEOL())
				return true;
		}
		// With an odd number of digits the first one stands for a byte of its own.
		let checksum = scope List<uint8>();
		if (digits.Length % 2 != 0)
			digits.Insert(0, '0');
		for (int i = 0; i < digits.Length; i += 2)
		{
			let high = (uint32)StringExtras.DigitValue(digits[i]);
			let low = (uint32)StringExtras.DigitValue(digits[i + 1]);
			if ((high >= 16) || (low >= 16))
				return Error(location, "invalid checksum in '.cv_file' directive");
			checksum.Add((.)(high * 16 + low));
		}
		if (!mStreamer.EmitCVFileDirective((.)number, name, checksum, (.)kind))
			return Error(location, "file number already allocated");
		return false;
	}

	bool ParseDirectiveCVInlineSiteID()
	{
		let location = mLexer.Loc;
		int64 number = 0, parent = 0, file = 0, line = 0, column = 0;
		if (ParseCVFunctionID(ref number))
			return true;
		if (Check(!mLexer.Is(.Identifier) || (Token.Identifier != "within"), "expected 'within' identifier in '.cv_inline_site_id' directive"))
			return true;
		Lex();
		if (ParseCVFunctionID(ref parent))
			return true;
		if (Check(!mLexer.Is(.Identifier) || (Token.Identifier != "inlined_at"), "expected 'inlined_at' identifier in '.cv_inline_site_id' directive"))
			return true;
		Lex();
		if (ParseCVFileID(ref file, ".cv_inline_site_id") || ParseIntToken(ref line, "expected line number after 'inlined_at'"))
			return true;
		if (mLexer.Is(.Integer))
		{
			column = (.)Token.mValue;
			Lex();
		}
		if (ParseEOL())
			return true;
		let place = MCCVFunctionInfo.Place() { mFile = (.)file, mLine = (.)line, mColumn = (.)column };
		if (!mStreamer.EmitCVInlineSiteIdDirective((.)number, (.)parent, place, location))
			return Error(location, "function id already allocated");
		return false;
	}

	bool ParseDirectiveCVLoc()
	{
		let start = mLexer.Loc;
		int64 number = 0, file = 0, line = 0, column = 0;
		if (ParseCVFunctionID(ref number) || ParseCVFileID(ref file, ".cv_loc"))
			return true;
		if (mLexer.Is(.Integer))
		{
			line = (.)Token.mValue;
			if (line < 0)
				return TokError("line number less than zero in '.cv_loc' directive");
			Lex();
		}
		if (mLexer.Is(.Integer))
		{
			column = (.)Token.mValue;
			if (column < 0)
				return TokError("column position less than zero in '.cv_loc' directive");
			Lex();
		}
		var loc = MCCVLoc();
		loc.mFunctionID = (.)number;
		loc.mFile = (.)file;
		loc.mLine = (.)line;
		loc.mColumn = (.)column;
		while (!ParseOptionalToken(.EndOfStatement))
		{
			StringView name = default;
			var location = mLexer.Loc;
			if (ParseIdentifier(ref name))
				return TokError("unexpected token in '.cv_loc' directive");
			switch (name)
			{
			case "prologue_end": loc.mPrologueEnd = true;
			case "is_stmt":
				location = mLexer.Loc;
				MCExpr value = null;
				if (ParseExpression(ref value))
					return true;
				let constant = value as MCConstantExpr;
				if ((constant == null) || ((constant.mValue != 0) && (constant.mValue != 1)))
					return Error(location, "is_stmt value not 0 or 1");
				loc.mIsStmt = constant.mValue == 1;
			default: return Error(location, "unknown sub-directive in '.cv_loc' directive");
			}
		}
		mStreamer.EmitCVLocDirective(loc, "", start);
		return false;
	}

	bool ParseDirectiveCVInlineLinetable()
	{
		int64 number = 0, file = 0, line = 0;
		MCSymbol begin = null, end = null;
		if (ParseCVFunctionID(ref number))
			return true;
		var location = mLexer.Loc;
		if (ParseIntToken(ref file, "expected SourceField"))
			return true;
		if (file <= 0)
			return Error(location, "File id less than zero");
		location = mLexer.Loc;
		if (ParseIntToken(ref line, "expected SourceLineNum"))
			return true;
		if (line < 0)
			return Error(location, "Line number less than zero");
		if (ParseCVSymbol(ref begin, "expected identifier") || ParseCVSymbol(ref end, "expected identifier") || ParseEOL())
			return true;
		mStreamer.EmitCVInlineLinetableDirective((.)number, (.)file, (.)line, begin, end);
		return false;
	}

	bool ParseDirectiveCVDefRange()
	{
		var location = mLexer.Loc;
		let ranges = scope List<MCCVRange>();
		while (mLexer.Is(.Identifier))
		{
			var range = MCCVRange();
			location = mLexer.Loc;
			if (ParseSymbol(ref range.mBegin))
				return Error(location, "expected identifier in directive");
			location = mLexer.Loc;
			if (ParseSymbol(ref range.mEnd))
				return Error(location, "expected identifier in directive");
			ranges.Add(range);
		}
		StringView kind = default;
		if (ParseToken(.Comma, "expected comma before def_range type in .cv_def_range directive") || ParseIdentifier(ref kind))
			return Error(location, "expected def_range type in directive");

		bool ParseNumber(ref int64 value, StringView what, StringView message)
		{
			if (ParseToken(.Comma, scope $"expected comma before {what} in .cv_def_range directive") || ParseAbsoluteExpression(ref value))
				return Error(location, message);
			return false;
		}
		int64 register = 0, offset = 0, flags = 0;
		switch (kind)
		{
		case "reg":
			if (ParseNumber(ref register, "register number", "expected register number"))
				return true;
			mStreamer.EmitCVDefRangeDirective(ranges, .Register((.)register));
		case "frame_ptr_rel":
			if (ParseNumber(ref offset, "offset", "expected offset value"))
				return true;
			mStreamer.EmitCVDefRangeDirective(ranges, .FramePointerRel((.)offset));
		case "subfield_reg":
			if (ParseNumber(ref register, "register number", "expected register number") || ParseNumber(ref offset, "offset", "expected offset value"))
				return true;
			mStreamer.EmitCVDefRangeDirective(ranges, .SubfieldRegister((.)register, (.)offset));
		case "reg_rel":
			if (ParseNumber(ref register, "register number", "expected register value") || ParseNumber(ref flags, "flag value", "expected flag value") ||
				ParseNumber(ref offset, "base pointer offset", "expected base pointer offset value"))
				return true;
			mStreamer.EmitCVDefRangeDirective(ranges, .RegisterRel((.)register, (.)flags, (.)offset));
		default: return Error(location, "unexpected def_range type in .cv_def_range directive");
		}
		// What else the line has does not matter.
		return true;
	}
}
