// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCParser/MCTargetAsmParser.h
using System;

namespace BeefLLVM.MC;

/// The part of the assembly parser that knows the registers and instructions of a target. Methods return true after an error, like those of AsmParser.
abstract class MCTargetAsmParser
{
	public enum DirectiveResult
	{
		case NoMatch, Success, Failure;
	}

	public AsmParser mParser;

	/// Whether statements can start with a token of this kind that is not an identifier.
	public abstract bool TokenIsStartOfStatement(AsmToken.Kind kind);
	public abstract bool ParseRegister(ref MCRegister register);
	/// Parses the operand of an operator, which may be a register.
	public abstract bool ParsePrimaryExpr(ref MCExpr expr);
	/// Parses a directive only the target has. The current token is the one after it.
	public abstract DirectiveResult ParseDirective(AsmToken directive);
	/// Parses the operands of an instruction and emits it. The current token is the one after name, which is in lower case.
	public abstract bool ParseInstruction(StringView name, char8* location);
}
