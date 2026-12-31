// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp and llvm/lib/MC/MCObjectFileInfo.cpp, for !pcsections
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Writes the addresses of functions and instructions to the sections that !pcsections names.
extension AsmPrinter
{
	/// The places of a function, for each of its nodes in the order of their first use.
	List<(MDNode node, List<MCSymbol> symbols)> mPCSectionsSymbols = new .() ~ delete _;

	void EmitPCSectionsLabel(MDNode node)
	{
		let symbol = mContext.CreateTempSymbol("pcsection");
		mStreamer.EmitLabel(symbol);
		for (let entry in mPCSectionsSymbols)
		{
			if (entry.node == node)
			{
				entry.symbols.Add(symbol);
				return;
			}
		}
		mPCSectionsSymbols.Add((node, new List<MCSymbol>()..Add(symbol)));
	}

	MCSection GetPCSection(StringView name)
	{
		// SHF_WRITE for relocations, and let user post-process data in-place.
		let text = mFunctionSection;
		return mContext.GetELFSection(name, ELF.SHT_PROGBITS, ELF.SHF_WRITE | ELF.SHF_ALLOC | ELF.SHF_LINK_ORDER, 0,
			(text.mGroup != null) ? text.mGroup.mName : "", true, text.mUniqueID, text.mBegin);
	}

	/// Emit symbols into sections and data as specified in the pcsections MDNode.
	void EmitPCSectionsNode(MDNode node, Span<MCSymbol> symbols, bool useDeltas, String currentSection)
	{
		let relativeSize = ((mMachine.mCodeModel == .Medium) || (mMachine.mCodeModel == .Large)) ? mLayout.PointerBits() / 8 : 4;
		// Expect the first operand to be a section name. After that, a tuple of constants may appear, which will simply be emitted into the current section (the user
		// of MD_pcsections decides the format of encoded data).
		bool isCompressed = false;
		for (let operand in node.mOperands)
		{
			if (let text = operand as MDString)
			{
				// Found string, start of new section! Find options for this section "<section>!<opts>" - supported options:
				//   C = Compress constant integers of size 2-8 bytes as ULEB128.
				let whole = (StringView)text.mString;
				let optionStart = whole.IndexOf('!');
				let section = (optionStart < 0) ? whole : whole.Substring(0, optionStart);
				isCompressed = (optionStart >= 0) && whole.Substring(optionStart).Contains('C');
				// Short-circuit the common case where the current section is still valid.
				if (section != currentSection)
				{
					mStreamer.SwitchSection(GetPCSection(section));
					currentSection.Set(section);
				}
				var previous = symbols[0];
				for (let symbol in symbols)
				{
					if ((symbol == previous) || !useDeltas)
					{
						// Use the entry itself as the base of the relative offset, which avoids a dynamic relocation in the final binary.
						let start = mContext.CreateTempSymbol("pcsection_base");
						mStreamer.EmitLabel(start);
						mStreamer.EmitAbsoluteSymbolDiff(symbol, start, relativeSize);
					}
					// Emit delta between symbol and previous symbol.
					else if (isCompressed)
						mStreamer.EmitULEB128Value(MCBinaryExpr.CreateSub(symbol, previous, mContext));
					else
						mStreamer.EmitAbsoluteSymbolDiff(symbol, previous, 4);
					previous = symbol;
				}
				continue;
			}
			// Emit auxiliary data after PC.
			for (let extra in ((MDNode)operand).mOperands)
			{
				let constant = (Constant)((ValueAsMetadata)extra).mValue;
				let size = mLayout.StoreSize(constant.mType);
				let number = constant as ConstantInt;
				if ((number != null) && isCompressed && (size > 1) && (size <= 8))
					mStreamer.EmitULEB128IntValue(number.mValue.ZExtValue);
				else
					EmitConstant(constant);
			}
		}
	}

	void EmitPCSections()
	{
		let sections = mFunc.mSource.GetMetadata((.)MDKind.PCSections);
		if ((sections == null) && mPCSectionsSymbols.IsEmpty)
			return;
		mStreamer.PushSection();
		let currentSection = scope String();
		// Emit PCs for function start and function size.
		if (sections != null)
			EmitPCSectionsNode(sections, scope MCSymbol[](mFunctionBegin, mFunctionEnd), true, currentSection);
		// Emit PCs for instructions collected.
		for (let entry in mPCSectionsSymbols)
		{
			EmitPCSectionsNode(entry.node, entry.symbols, false, currentSection);
			delete entry.symbols;
		}
		mPCSectionsSymbols.Clear();
		mStreamer.PopSection();
	}
}
