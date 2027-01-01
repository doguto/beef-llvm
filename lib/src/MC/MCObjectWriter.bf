// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCObjectWriter.cpp
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// Collects relocations and writes a relocatable object of some format.
abstract class MCObjectWriter
{
	protected MCContext mContext;
	public MCAssembler mAsm;
	protected List<uint8> mOut;
	/// Whether the linker gets to know the symbols whose addresses matter.
	public bool mEmitsAddrsig;
	public List<MCSymbol> mAddrsigSymbols = new .() ~ delete _;

	/// Appends the object to output, which must be empty.
	protected this(MCContext context, List<uint8> output)
	{
		mContext = context;
		mOut = output;
		if (!output.IsEmpty)
			Runtime.FatalError("an object must start at the beginning of its output");
	}

	/// The name of a source file, for the symbol table.
	public abstract void AddFileName(StringView name);
	/// Whether the distance to a symbol in the section of from is known.
	public abstract bool IsPCRelFullyResolved(MCSymbol symbol, MCFragment from);
	/// Whether the linker cannot change symbol - from.
	public abstract bool IsSymbolRefDifferenceFullyResolved(MCSymbol symbol, MCSymbol from, bool inSet);
	/// Prepares for relocations when all offsets are known.
	public abstract void ExecutePostLayoutBinding();
	/// fixedValue becomes what to store in the section.
	public abstract void RecordRelocation(MCFragment fragment, MCFixup fixup, MCValue target, ref uint64 fixedValue);
	public abstract void WriteObject();

	protected void Write<T>(T value) where T : struct
	{
		var value;
		mOut.AddRange(Span<uint8>((.)&value, sizeof(T)));
	}
}
