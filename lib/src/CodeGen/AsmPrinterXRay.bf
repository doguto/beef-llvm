// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of emitXRayTable and recordSled in llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension AsmPrinter
{
	/// What XRay can patch in.
	protected enum SledKind : uint8
	{
		case FunctionEnter, FunctionExit, TailCall, LogArgsEnter, CustomEvent, TypedEvent;
	}

	const uint8 cSledVersion = 2;

	List<(MCSymbol symbol, SledKind kind)> mSleds = new .() ~ delete _;

	protected void RecordSled(MCSymbol symbol, SledKind kind)
	{
		let logsArgs = (kind == .FunctionEnter) && mFunc.mSource.HasFnAttribute("xray-log-args");
		mSleds.Add((symbol, logsArgs ? .LogArgsEnter : kind));
	}

	/// Emits a table with all places of the function that can be patched. The index into this table is what a handler gets.
	void EmitXRayTable()
	{
		if (mSleds.IsEmpty)
			return;
		if (IsCOFF)
			CodeGenError.Fatal("XRay needs ELF");
		let source = mFunc.mSource;
		let previous = mStreamer.mCurrentSection;
		let comdat = source.mComdat;
		uint32 flags = (.)(ELF.SHF_ALLOC | ELF.SHF_LINK_ORDER);
		if (comdat != null)
			flags |= (.)ELF.SHF_GROUP;
		let group = (comdat != null) ? StringView(comdat.mName) : "";
		let map = mContext.GetELFSection("xray_instr_map", ELF.SHT_PROGBITS, flags, 0, group, comdat != null, MCSection.cNonUniqueID, mFunctionSymbol);
		let index = mContext.GetELFSection("xray_fn_idx", ELF.SHT_PROGBITS, flags, 0, group, comdat != null, MCSection.cNonUniqueID, mFunctionSymbol);
		let wordSize = mContext.mAsmInfo.mCodePointerSize;
		// An entry has the size of four words.
		let padding = 2 * (uint64)wordSize - 3;
		let isAlways = source.GetFnAttribute("function-instrument")?.mString == "xray-always";
		// Because this is done per function, we are able to create an index entry that will represent the range of sleds associated with it.
		let start = mContext.CreateLinkerPrivateTempSymbol("xray_sleds_start");
		mStreamer.SwitchSection(map);
		mStreamer.EmitLabel(start);
		for (let sled in mSleds)
		{
			let dot = mContext.CreateTempSymbol();
			mStreamer.EmitLabel(dot);
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(sled.symbol, dot, mContext), wordSize);
			let next = MCBinaryExpr.CreateAdd(MCSymbolRefExpr.Create(dot, mContext), MCConstantExpr.Create(wordSize, mContext), mContext);
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(MCSymbolRefExpr.Create(mFunctionBegin, mContext), next, mContext), wordSize);
			for (var value in uint8[?]((.)sled.kind, isAlways ? 1 : 0, cSledVersion))
				mStreamer.EmitBinaryData(.(&value, 1));
			mStreamer.EmitZeros(padding);
		}
		mStreamer.EmitLabel(mContext.CreateTempSymbol("xray_sleds_end"));
		// We then emit a single entry in the index per function, which contains 2 words and needs to be word-aligned.
		mStreamer.SwitchSection(index);
		mStreamer.EmitValueToAlignment((.)wordSize);
		let dot = mContext.CreateLinkerPrivateTempSymbol("xray_fn_idx");
		mStreamer.EmitLabel(dot);
		mStreamer.EmitValue(MCBinaryExpr.CreateSub(start, dot, mContext), wordSize);
		mStreamer.EmitIntValue((.)mSleds.Count, wordSize);
		mStreamer.SwitchSection(previous);
		mSleds.Clear();
	}
}
