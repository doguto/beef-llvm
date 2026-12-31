// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/FaultMaps.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Tells a runtime which instructions may fault for null, and where to go on then.
class FaultMaps
{
	public enum Kind : uint8
	{
		case Load = 1, LoadStore, Store;
	}

	const int cVersion = 1;

	AsmPrinter mPrinter;
	List<(MCSymbol symbol, List<(Kind kind, MCExpr faultingOffset, MCExpr handlerOffset)> faults)> mFunctions = new .() ~
		{ for (let entry in _) delete entry.faults; delete _; };

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
	}

	public void Record(Kind kind, MCSymbol faulting, MCSymbol handler)
	{
		let context = mPrinter.mStreamer.mContext;
		let start = mPrinter.CurrentFunctionSymbolForSize;
		let symbol = mPrinter.CurrentFunctionSymbol;
		if (mFunctions.IsEmpty || (mFunctions.Back.symbol != symbol))
			mFunctions.Add((symbol, new .()));
		mFunctions.Back.faults.Add((kind, MCBinaryExpr.CreateSub(faulting, start, context), MCBinaryExpr.CreateSub(handler, start, context)));
	}

	public void Serialize()
	{
		if (mFunctions.IsEmpty)
			return;
		let streamer = mPrinter.mStreamer;
		streamer.SwitchSection(streamer.mContext.GetELFSection(".llvm_faultmaps", ELF.SHT_PROGBITS, ELF.SHF_ALLOC));
		// Emit a dummy symbol to force section inclusion.
		streamer.EmitLabel(streamer.mContext.GetOrCreateSymbol("__LLVM_FaultMaps"));
		streamer.EmitInt8(cVersion);
		// Reserved.
		streamer.EmitInt8(0);
		streamer.EmitInt16(0);
		streamer.EmitInt32((.)mFunctions.Count);
		// Upstream has a map that is sorted by the names.
		mFunctions.Sort(scope (a, b) => StringView.Compare(a.symbol.mName, b.symbol.mName));
		for (let entry in mFunctions)
		{
			streamer.EmitSymbolValue(entry.symbol, 8);
			streamer.EmitInt32((.)entry.faults.Count);
			// Reserved.
			streamer.EmitInt32(0);
			for (let fault in entry.faults)
			{
				streamer.EmitInt32(fault.kind.Underlying);
				streamer.EmitValue(fault.faultingOffset, 4);
				streamer.EmitValue(fault.handlerOffset, 4);
			}
		}
	}
}
