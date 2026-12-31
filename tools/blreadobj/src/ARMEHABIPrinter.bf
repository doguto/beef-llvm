// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/ARMEHABIPrinter.h
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

/// Names of functions by address, for each section or, with cAllSections, for all together.
class ARMFunctions
{
	public const uint32 cAllSections = uint32.MaxValue;

	public Dictionary<uint32, Dictionary<uint64, StringView>> mBySection = new .() ~ DeleteDictionaryAndValues!(_);
}

/// Prints the opcodes of an unwind table. They are in the bytes of words, starting with the highest.
class ARMOpcodeDecoder
{
	readonly ScopedPrinter W;
	readonly OutStream OS;
	readonly Span<uint8> mContent;
	readonly uint64 mStart;
	uint32 mPlace;
	bool mHasFailed;

	public this(ScopedPrinter writer, Span<uint8> content, uint64 start)
	{
		W = writer;
		OS = writer.mOut;
		mContent = content;
		mStart = start;
	}

	uint8 Next()
	{
		let at = mStart + (mPlace++ ^ 3);
		if (at < (.)mContent.Length)
			return mContent[(int)at];
		mHasFailed = true;
		return 0;
	}

	OutStream Line(uint8 opcode) => W.StartLine().Write("0x").HexDigits(opcode, 2, true).Write("      ; ");
	OutStream Line(uint8 opcode0, uint8 opcode1) => W.StartLine().Write("0x").HexDigits(opcode0, 2, true).Write(" 0x").HexDigits(opcode1, 2, true).Write(" ; ");

	void Registers(StringView prefix, uint32 mask)
	{
		OS.Write('{');
		var isFirst = true;
		for (int i < 32)
		{
			if (((mask >> i) & 1) == 0)
				continue;
			if (!isFirst)
				OS.Write(", ");
			isFirst = false;
			if ((prefix == "r") && (i >= 11))
				OS.Write((i == 11) ? "fp" : (i == 12) ? "ip" : (i == 13) ? "sp" : (i == 14) ? "lr" : "pc");
			else
				OS.Write(prefix).Dec((.)i);
		}
		OS.Write("}\n");
	}

	void Pop(uint8 opcode, StringView prefix, uint32 mask)
	{
		Line(opcode).Write("pop ");
		Registers(prefix, mask);
	}

	static uint32 Low(int count) => (uint32)((1UL << count) - 1);

	/// False if the opcodes go past the end of the data.
	public bool Decode(uint32 offset, uint32 length)
	{
		mPlace = offset;
		W.ArrayBegin("Opcodes");
		while (mPlace < length + offset)
		{
			DecodeOne();
			if (mHasFailed)
				return false;
		}
		W.ArrayEnd();
		return true;
	}

	void DecodeOne()
	{
		let opcode = Next();
		switch (opcode)
		{
		case 0x9D: Line(opcode).Write("reserved (ARM MOVrr)\n");
		case 0x9F: Line(opcode).Write("reserved (WiMMX MOVrr)\n");
		case 0xB0: Line(opcode).Write("finish\n");
		case 0xB1, 0xC7:
			let mask = Next();
			let stream = Line(opcode, mask);
			if ((mask & 0xF0) != 0)
				stream.Write("spare\n");
			else if (mask == 0)
				stream.Write((opcode == 0xC7) ? "spare\n" : "pop \n");
			else
			{
				stream.Write("pop ");
				Registers((opcode == 0xB1) ? "r" : "wCGR", mask);
			}
		case 0xB2:
			let stream = W.StartLine().Write("0xB2 ");
			uint64 value = 0;
			for (int shift = 0;; shift += 7)
			{
				let part = Next();
				stream.Write("0x").HexDigits(part, 2, true).Write(' ');
				// Upstream shifts an int, which has no defined result past the fifth byte.
				if (shift < 32)
					value |= (uint64)(int64)(int32)((uint32)(part & 0x7F) << shift);
				if ((part & 0x80) == 0)
					break;
			}
			stream.Write("; vsp = vsp + ").Dec(0x204 &+ (value << 2)).Write('\n');
		case 0xB3, 0xC6, 0xC8, 0xC9:
			let range = Next();
			Line(opcode, range).Write("pop ");
			let first = (range >> 4) + ((opcode == 0xC8) ? 16 : 0);
			Registers((opcode == 0xC6) ? "wR" : "d", Low((range & 15) + 1) << first);
		case 0xB4: Line(opcode).Write("pop ra_auth_code\n");
		default:
			let count = (opcode & 7) + 1;
			switch (opcode >> 3)
			{
			case 0x10, 0x11:
				let rest = Next();
				let mask = ((uint32)rest << 4) | ((uint32)(opcode & 15) << 12);
				Line(opcode, rest).Write((mask != 0) ? "pop " : "refuse to unwind\n");
				if (mask != 0)
					Registers("r", mask);
			case 0x12, 0x13: Line(opcode).Write("vsp = r").Dec(opcode & 15).Write('\n');
			case 0x14: Pop(opcode, "r", Low(count) << 4);
			case 0x15: Pop(opcode, "r", (Low(count) << 4) | (1 << 14));
			case 0x17, 0x1A: Pop(opcode, "d", Low(count) << 8);
			case 0x18: Pop(opcode, "wR", Low(count) << 10);
			default:
				if (opcode < 0x80)
					Line(opcode).Write((opcode < 0x40) ? "vsp = vsp + " : "vsp = vsp - ").Dec(((uint32)(opcode & 0x3F) << 2) + 4).Write('\n');
				else
					Line(opcode).Write("spare\n");
			}
		}
	}
}

extension ELFDumper
{
	const uint32 cCantUnwind = 1;
	const uint32 cIndexEntrySize = 8;

	/// An offset of 31 bits from a place.
	static uint64 PREL31(uint32 word, uint64 place)
	{
		var offset = (uint64)word & 0x7FFFFFFF;
		if ((offset & 0x40000000) != 0)
			offset |= ~0x7FFFFFFFUL;
		return offset &+ (uint32)place;
	}

	void PrintARMUnwindInfo()
	{
		let functions = scope ARMFunctions();
		W.ObjectBegin("UnwindInformation");
		for (let section in Sections)
		{
			if (section.mType != ELF.SHT_ARM_EXIDX)
				continue;
			W.ObjectBegin("UnwindIndexTable");
			W.Number("SectionIndex", section.mIndex);
			if (mELF.SectionName(section) case .Ok(let name))
				W.Text("SectionName", name);
			W.Hex("SectionOffset", section.mOffset);
			PrintIndexTable(section, functions);
			W.ObjectEnd();
		}
		W.ObjectEnd();
	}

	/// Without a pointer if there is no such function.
	StringView FunctionAt(ARMFunctions functions, uint64 address, uint32 section)
	{
		if (mSymtabSection == null)
			return default;
		if (!functions.mBySection.TryGetValue(section, var names))
		{
			names = new .();
			functions.mBySection[section] = names;
			let strings = Unwrap(mELF.StringTableForSymtab(mSymtabSection.Value));
			let symbols = Unwrap(mELF.Symbols(mSymtabSection));
			for (uint32 i < (.)symbols.mCount)
			{
				let symbol = symbols[i];
				if ((symbol.Type != ELF.STT_FUNC) || ((section != ARMFunctions.cAllSections) && (symbol.mShndx != section)))
					continue;
				StringView name = default;
				if (mELF.SymbolName(symbol, strings) case .Ok(let text))
					name = text;
				names.TryAdd(symbol.mValue, name);
			}
		}
		return names.TryGetValue(address, let found) ? found : default;
	}

	void PrintIndexTable(ELFSection table, ARMFunctions functions)
	{
		if (!(mELF.Contents(table) case .Ok(let content)))
			return;
		let data = DataExtractor(content, true, 4);
		let isRelocatable = mELF.mHeader.mType == ELF.ET_REL;
		let relocs = scope Dictionary<uint64, (ELFSection symtab, uint32 symbol)>();
		if (isRelocatable)
			CollectRelocations(table.mIndex, relocs);
		W.ArrayBegin("Entries");
		for (uint64 place = 0; place + cIndexEntrySize <= data.Size; place += cIndexEntrySize)
		{
			W.ObjectBegin("Entry");
			PrintIndexEntry(table, content, place, relocs, functions);
			W.ObjectEnd();
		}
		W.ArrayEnd();
	}

	void PrintIndexEntry(ELFSection table, Span<uint8> content, uint64 place, Dictionary<uint64, (ELFSection symtab, uint32 symbol)> relocs, ARMFunctions functions)
	{
		let data = DataExtractor(content, true, 4);
		let isRelocatable = mELF.mHeader.mType == ELF.ET_REL;
		uint64 offset = place;
		let word0 = data.U32(ref offset);
		let word1 = data.U32(ref offset);
		if ((word0 & 0x80000000) != 0)
		{
			mCommand.WriteError(scope $"corrupt unwind data in section {table.mIndex}\n");
			return;
		}
		let address = PREL31(word0, isRelocatable ? table.mAddr : (table.mAddr &+ place));
		W.Hex("FunctionAddress", address);
		let name = FunctionAt(functions, address, isRelocatable ? table.mLink : ARMFunctions.cAllSections);
		if (name.Ptr != null)
			W.Text("FunctionName", name);
		if (word1 == cCantUnwind)
		{
			W.Text("Model", "CantUnwind");
			return;
		}
		if ((word1 & 0x80000000) != 0)
		{
			W.Text("Model", "Compact (Inline)");
			W.Number("PersonalityIndex", (word1 & 0x0F000000) >> 24);
			PrintOpcodes(table, content, place + 4, 1, 3);
			return;
		}
		let entry = PREL31(word1, isRelocatable ? table.mAddr : (table.mAddr &+ place &+ 4));
		ELFSection? target = null;
		if (!isRelocatable)
		{
			for (let section in Sections)
			{
				if ((entry >= section.mAddr) && (entry < mELF.Wrap(section.mAddr &+ section.mSize)))
				{
					target = section;
					break;
				}
			}
		}
		else if (relocs.TryGetValue(place + 4, let reloc))
		{
			if (reloc.symbol == 0)
				Fail(Text("the relocation at offset 0x{0:x} for {1} has no symbol", place + 4, Describe(table)));
			target = Unwrap(mELF.SectionOf(Unwrap(mELF.GetSymbol(reloc.symtab, reloc.symbol)), default));
		}
		if (target != null)
		{
			if (mELF.SectionName(target.Value) case .Ok(let targetName))
				W.Text("ExceptionHandlingTable", targetName);
		}
		W.Hex(isRelocatable ? "TableEntryOffset" : "TableEntryAddress", entry);
		if (target != null)
			PrintExceptionTable(target.Value, isRelocatable ? entry : (entry - target.Value.mAddr), functions);
	}

	/// The first relocation of each place in a section.
	void CollectRelocations(uint32 section, Dictionary<uint64, (ELFSection symtab, uint32 symbol)> found)
	{
		for (let relocSection in Sections)
		{
			if ((relocSection.mType != ELF.SHT_REL) || (relocSection.mInfo != section))
				continue;
			let symtab = Unwrap(mELF.GetSection(relocSection.mLink));
			let relocs = scope List<ELFReloc>();
			if (mELF.Relocations(relocSection, relocs) case .Err(let error))
				Fail(error);
			for (let reloc in relocs)
				found.TryAdd(reloc.mOffset, (symtab, reloc.mSymbol));
		}
	}

	void PrintExceptionTable(ELFSection table, uint64 start, ARMFunctions functions)
	{
		if (!(mELF.Contents(table) case .Ok(let content)))
			return;
		let data = DataExtractor(content, true, 4);
		if (!data.IsValidRange(start, 4))
			Fail(Text("there is no entry at offset 0x{0:x} in {1}", start, Describe(table)));
		var offset = start;
		let word = data.U32(ref offset);
		if ((word & 0x80000000) != 0)
		{
			W.Text("Model", "Compact");
			let personality = (word & 0x0F000000) >> 24;
			W.Number("PersonalityIndex", personality);
			if (personality == 0)
				PrintOpcodes(table, content, start, 1, 3);
			else if (personality <= 2)
				PrintOpcodes(table, content, start, 2, 2 + 4 * ((word & 0x00FF0000) >> 16));
			return;
		}
		W.Text("Model", "Generic");
		let isRelocatable = mELF.mHeader.mType == ELF.ET_REL;
		let address = PREL31(word, isRelocatable ? table.mAddr : (table.mAddr &+ start));
		W.Hex("PersonalityRoutineAddress", address);
		let name = FunctionAt(functions, address, isRelocatable ? table.mLink : ARMFunctions.cAllSections);
		if (name.Ptr != null)
			W.Text("PersonalityRoutineName", name);
	}

	void PrintOpcodes(ELFSection table, Span<uint8> content, uint64 start, uint32 offset, uint32 length)
	{
		if (!scope ARMOpcodeDecoder(W, content, start).Decode(offset, length))
			Fail(Text("the unwind opcodes at offset 0x{0:x} go past the end of {1}", start, Describe(table)));
	}
}
