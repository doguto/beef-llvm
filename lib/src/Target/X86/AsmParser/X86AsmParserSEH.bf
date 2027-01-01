// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/AsmParser/X86AsmParser.cpp
using System;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The directives for the unwind information of Windows that name registers.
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
