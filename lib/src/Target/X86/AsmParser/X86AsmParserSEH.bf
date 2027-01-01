// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/AsmParser/X86AsmParser.cpp
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The directives for the unwind information of Windows that name registers, and those for debuggers of 32-bit Windows.
extension X86AsmParser
{
	DirectiveResult ParseSEHDirective(StringView name, char8* location)
	{
		MCRegister register = 0;
		int64 offset = 0;
		let streamer = mParser.mStreamer;
		switch (name)
		{
		case ".seh_pushreg":
			if (ParseSEHRegister(X86RegClass.GR64, ref register) || ParseSEHEnd())
				return .Failure;
			streamer.EmitWinCFIPushReg(register, location);
		case ".seh_setframe":
			if (ParseSEHRegister(X86RegClass.GR64, ref register) ||
				ParseSEHOffset("you must specify a stack pointer offset", ref offset))
				return .Failure;
			streamer.EmitWinCFISetFrame(register, (.)offset, location);
		case ".seh_savereg":
			if (ParseSEHRegister(X86RegClass.GR64, ref register) ||
				ParseSEHOffset("you must specify an offset on the stack", ref offset))
				return .Failure;
			streamer.EmitWinCFISaveReg(register, (.)offset, location);
		case ".seh_savexmm":
			if (ParseSEHRegister(X86RegClass.VR128X, ref register) ||
				ParseSEHOffset("you must specify an offset on the stack", ref offset))
				return .Failure;
			streamer.EmitWinCFISaveXMM(register, (.)offset, location);
		case ".seh_pushframe":
			bool hasCode = false;
			if (Lexer.Is(.At))
			{
				let start = Lexer.Loc;
				mParser.Lex();
				StringView what = default;
				if (!mParser.ParseIdentifier(ref what))
				{
					if (what != "code")
					{
						mParser.Error(start, "expected @code");
						return .Failure;
					}
					hasCode = true;
				}
			}
			if (ParseSEHEnd())
				return .Failure;
			streamer.EmitWinCFIPushFrame(hasCode, location);
		default: return ParseFPODirective(name, location);
		}
		return .Success;
	}

	DirectiveResult ParseFPODirective(StringView name, char8* location)
	{
		MCRegister register = 0;
		MCSymbol symbol = null;
		int64 number = 0;
		let streamer = X86TargetStreamer.Of(mParser.mStreamer);
		switch (name)
		{
		case ".cv_fpo_proc":
			StringView symbolName = default;
			if (mParser.ParseIdentifier(ref symbolName))
			{
				mParser.TokError("expected symbol name");
				return .Failure;
			}
			if (mParser.ParseIntToken(ref number, "expected parameter byte count"))
				return .Failure;
			if ((number < 0) || (number > uint32.MaxValue))
			{
				mParser.TokError("parameters size out of range");
				return .Failure;
			}
			if (mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOProc(mParser.mContext.GetOrCreateSymbol(symbolName), (.)number, location);
		case ".cv_fpo_setframe":
			if (ParseRegister(ref register) || mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOSetFrame(register, location);
		case ".cv_fpo_pushreg":
			if (ParseRegister(ref register) || mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOPushReg(register, location);
		case ".cv_fpo_stackalloc":
			if (mParser.ParseIntToken(ref number, "expected offset") || mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOStackAlloc((.)number, location);
		case ".cv_fpo_stackalign":
			if (mParser.ParseIntToken(ref number, "expected offset") || mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOStackAlign((.)number, location);
		case ".cv_fpo_endprologue":
			if (mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOEndPrologue(location);
		case ".cv_fpo_endproc":
			if (mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOEndProc(location);
		case ".cv_fpo_data":
			let start = Lexer.Loc;
			if (mParser.ParseSymbol(ref symbol))
			{
				mParser.TokError("expected symbol name");
				return .Failure;
			}
			if (mParser.ParseEOL())
				return .Failure;
			streamer.EmitFPOData(symbol, start);
		default: return .NoMatch;
		}
		return .Success;
	}

	bool ParseSEHEnd() => mParser.ParseToken(.EndOfStatement, "expected end of directive");

	bool ParseSEHOffset(StringView messageIfMissing, ref int64 offset) =>
		mParser.ParseToken(.Comma, messageIfMissing) || mParser.ParseAbsoluteExpression(ref offset) || ParseSEHEnd();

	bool ParseSEHRegister(int classID, ref MCRegister register)
	{
		let start = Lexer.Loc;
		let registerClass = mParser.mContext.mRegisterInfo.GetRegClass(classID);
		// Try parsing the argument as a register first.
		if (!Lexer.Is(.Integer))
		{
			if (ParseRegister(ref register))
				return true;
			if (!registerClass.Contains(register))
				return mParser.Error(start, "register is not supported for use with this directive");
			return false;
		}
		// Otherwise, an integer number matching the encoding of the desired register may appear.
		int64 encoding = 0;
		if (mParser.ParseAbsoluteExpression(ref encoding))
			return true;
		for (let candidate in registerClass.mRegisters)
		{
			if (mParser.mContext.mRegisterInfo.GetEncodingValue(candidate) == encoding)
			{
				register = candidate;
				return false;
			}
		}
		return mParser.Error(start, "incorrect register number for use with this directive");
	}
}
