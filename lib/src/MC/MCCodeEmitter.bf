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
