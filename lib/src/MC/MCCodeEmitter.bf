// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCCodeEmitter.h
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// Turns instructions into bytes.
abstract class MCCodeEmitter
{
	/// Appends the bytes of instruction, and a fixup with an offset from its start for every part that depends on a symbol.
	public abstract void EncodeInstruction(MCInst instruction, List<uint8> bytes, List<MCFixup> fixups);
}
