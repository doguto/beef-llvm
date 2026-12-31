// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/ELFDumper.cpp: what depends on the architecture, and stack maps
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

struct MipsABIFlags
{
	public uint16 mVersion;
	public uint8 mISALevel, mISARevision, mGPRSize, mCPR1Size, mCPR2Size, mFPABI;
	public uint32 mISAExtension, mASEs, mFlags1, mFlags2;

	public static int32 RegisterSize(uint8 flag)
	{
		switch (flag)
		{
		case 0: return 0;
		case 1: return 32;
		case 2: return 64;
		case 3: return 128;
		default: return -1;
		}
	}
}

/// The parts of the global offset table of Mips files. Indices count the entries from the start of a section.
struct MipsGOT
{
	const int cGPOffset = 0x7FF0;

	public bool mIsStatic;
	public ELFFile mFile;
	public ELFSection mGotSection, mPltSection, mPltRelocs, mPltSymbols;
	public StringView mPltStrings;
	/// The entries of .got. The dynamic section may name more than there are.
	public ELFWords mGot;
	public ELFWords mPlt;
	public uint64 mLocalCount, mGlobalCount;
	public ELFSymbols mSymbols;
	public uint64 mFirstGlobalSymbol;

	public uint64 GP => mGotSection.mAddr + cGPOffset;
	public uint64 GotAddress(uint64 i) => mGotSection.mAddr &+ i * (uint64)mGot.mSize;
	public int64 GotOffset(uint64 i) => (int64)i * mGot.mSize - cGPOffset;
	public uint64 PltAddress(uint64 i) => mPltSection.mAddr &+ i * (uint64)mPlt.mSize;
	public bool HasModulePointer => (mLocalCount >= 2) && ((mGot[1] >> (mGot.mSize * 8 - 1)) != 0);
	public uint64 FirstLocal => HasModulePointer ? 2 : 1;
	/// No entry behind the end of the file counts.
	uint64 MaxCount => (mFile.Size - Math.Min(mFile.Size, mGot.mStart)) / (uint64)mGot.mSize;
	public uint64 EndLocal => Math.Min(mLocalCount, MaxCount);
	public uint64 EndGlobal => Math.Min(EndLocal + mGlobalCount, MaxCount);
	public uint64 OtherCount => mGot.mCount &- mLocalCount &- mGlobalCount;
	public ELFSymbol GotSymbol(uint64 i) => mSymbols[mFirstGlobalSymbol + i - mLocalCount];

	public Result<ELFSymbol, StringView> PltSymbol(uint64 i)
	{
		let hasAddend = mPltRelocs.mType != ELF.SHT_REL;
		let size = hasAddend ? mFile.RelaSize : mFile.RelSize;
		let range = Try!(mFile.ContentsRange(mPltRelocs, size));
		let index = i - 2;
		if (index >= range.count)
			return .Err(mFile.Text("no relocation belongs to the PLT entry with index {}", index));
		let reloc = mFile.DecodeReloc(range.start + index * (uint64)size, hasAddend);
		return mFile.GetSymbolEntry(mPltSymbols, reloc.mSymbol);
	}
}

extension ELFDumper
{
	public void PrintArchSpecificInfo()
	{
		let isLE = mELF.mIsLE;
		switch (Machine)
		{
		case ELF.EM_HEXAGON: PrintAttributes(ELF.SHT_HEXAGON_ATTRIBUTES, "hexagon", ELFAttributeTables.cHexagon, true);
		case ELF.EM_ARM: PrintAttributes(ELF.SHT_ARM_ATTRIBUTES, "aeabi", ELFAttributeTables.cARM, isLE);
		case ELF.EM_AARCH64: PrintAttributes(ELF.SHT_AARCH64_ATTRIBUTES, "", default, isLE);
		case ELF.EM_RISCV:
			if (isLE)
				PrintAttributes(ELF.SHT_RISCV_ATTRIBUTES, "riscv", ELFAttributeTables.cRISCV, true);
			else
				Warn("attribute printing not implemented for big-endian RISC-V objects");
		case ELF.EM_MSP430: PrintAttributes(ELF.SHT_MSP430_ATTRIBUTES, "mspabi", ELFAttributeTables.cMSP430, true);
		case ELF.EM_MIPS:
			PrintMipsABIFlags();
			PrintMipsOptions();
			PrintMipsReginfo();
			var got = MipsGOT();
			got.mFile = mELF;
			got.mIsStatic = mDynamic.IsEmpty;
			if (FindGOT(ref got) case .Err(let error))
				Warn(error);
			else if (got.mGot.mCount != 0)
				PrintMipsGOT(got);
			if (FindPLT(ref got) case .Err(let pltError))
				Warn(pltError);
			else if (got.mPlt.mCount != 0)
				PrintMipsPLT(got);
		}
	}

	void PrintAttributes(uint32 type, StringView vendor, Span<ELFAttribute> attributes, bool isLE)
	{
		W.ObjectBegin("BuildAttributes");
		defer W.ObjectEnd();
		let parser = scope ELFAttributeParser(vendor, attributes, W);
		for (let section in Sections)
		{
			if (section.mType != type)
				continue;
			Span<uint8> content;
			switch (mELF.Contents(section))
			{
			case .Err(let error):
				Warn("unable to read the content of the {}: {}", Describe(section), error);
				continue;
			case .Ok(out content):
			}
			if (content.IsEmpty)
			{
				Warn("the {} is empty", Describe(section));
				continue;
			}
			W.Hex("FormatVersion", content[0]);
			let result = vendor.IsEmpty ? parser.ParseExtended(content, isLE) : parser.Parse(content, isLE);
			if (result case .Err(let error))
				Warn("unable to dump attributes from the {}: {}", Describe(section), error);
		}
	}

	// Mips.

	ELFWords EntriesOf(ELFSection section, Span<uint8> content) => .(mELF, section.mOffset, (.)(content.Length / mELF.WordSize), mELF.WordSize);

	Result<void, StringView> FindGOT(ref MipsGOT got)
	{
		if (got.mIsStatic)
		{
			let section = FindSection(".got");
			if (section == null)
				return .Ok;
			got.mGotSection = section.Value;
			got.mGot = EntriesOf(section.Value, Unwrap(mELF.Contents(section.Value)));
			got.mLocalCount = got.mGot.mCount;
			return .Ok;
		}
		uint64? address = null, localCount = null, firstSymbol = null;
		for (let entry in mDynamic)
		{
			switch (entry.mTag)
			{
			case ELF.DT_PLTGOT: address = entry.mValue;
			case ELF.DT_MIPS_LOCAL_GOTNO: localCount = entry.mValue;
			case ELF.DT_MIPS_GOTSYM: firstSymbol = entry.mValue;
			}
		}
		if ((address == null) && (localCount == null) && (firstSymbol == null))
			return .Ok;
		if (address == null)
			return .Err("cannot find PLTGOT dynamic tag");
		if (localCount == null)
			return .Err("cannot find MIPS_LOCAL_GOTNO dynamic tag");
		if (firstSymbol == null)
			return .Err("cannot find MIPS_GOTSYM dynamic tag");
		got.mSymbols = DynamicSymbols;
		let total = got.mSymbols.mCount;
		if (firstSymbol.Value > total)
			return .Err(Text("DT_MIPS_GOTSYM value ({}) exceeds the number of dynamic symbols ({})", firstSymbol.Value, total));
		let section = FindNotEmptySection(address.Value);
		if (section == null)
			return .Err(Text("there is no non-empty GOT section at 0x{0:x}", address.Value));
		got.mGotSection = section.Value;
		got.mLocalCount = localCount.Value;
		got.mGlobalCount = total - firstSymbol.Value;
		got.mFirstGlobalSymbol = firstSymbol.Value;
		got.mGot = EntriesOf(section.Value, Unwrap(mELF.Contents(section.Value)));
		return .Ok;
	}

	Result<void, StringView> FindPLT(ref MipsGOT got)
	{
		uint64? pltAddress = null, relocAddress = null;
		for (let entry in mDynamic)
		{
			if (entry.mTag == ELF.DT_MIPS_PLTGOT)
				pltAddress = entry.mValue;
			else if (entry.mTag == ELF.DT_JMPREL)
				relocAddress = entry.mValue;
		}
		if ((pltAddress == null) && (relocAddress == null))
			return .Ok;
		if (pltAddress == null)
			return .Err("cannot find MIPS_PLTGOT dynamic tag");
		if (relocAddress == null)
			return .Err("cannot find JMPREL dynamic tag");
		let plt = FindNotEmptySection(pltAddress.Value);
		if (plt == null)
			return .Err(Text("there is no non-empty PLTGOT section at 0x{0:x}", pltAddress.Value));
		got.mPltSection = plt.Value;
		let relocs = FindNotEmptySection(relocAddress.Value);
		if (relocs == null)
			return .Err(Text("there is no non-empty RELPLT section at 0x{0:x}", relocAddress.Value));
		got.mPltRelocs = relocs.Value;
		switch (mELF.Contents(plt.Value))
		{
		case .Err(let error): return .Err(Text("unable to read PLTGOT section content: {}", error));
		case .Ok(let content): got.mPlt = EntriesOf(plt.Value, content);
		}
		switch (mELF.GetSection(relocs.Value.mLink))
		{
		case .Err(let error): return .Err(Text("unable to get a symbol table linked to the {}: {}", Describe(relocs.Value), error));
		case .Ok(let symbols): got.mPltSymbols = symbols;
		}
		switch (mELF.StringTableForSymtab(got.mPltSymbols))
		{
		case .Err(let error): return .Err(Text("unable to get a string table for the {}: {}", Describe(got.mPltSymbols), error));
		case .Ok(let strings): got.mPltStrings = strings;
		}
		return .Ok;
	}

	protected Result<MipsABIFlags?, StringView> ReadMipsABIFlags()
	{
		let section = FindSection(".MIPS.abiflags");
		if (section == null)
			return (MipsABIFlags?)null;
		Span<uint8> content;
		switch (mELF.Contents(section.Value))
		{
		case .Err(let error): return .Err(Text("unable to read the .MIPS.abiflags section: {}", error));
		case .Ok(out content):
		}
		if (content.Length != 24)
			return .Err(Text("unable to read the .MIPS.abiflags section: it has a wrong size ({})", content.Length));
		let data = DataExtractor(content, mELF.mIsLE);
		uint64 offset = 0;
		MipsABIFlags flags;
		flags.mVersion = data.U16(ref offset);
		flags.mISALevel = data.U8(ref offset);
		flags.mISARevision = data.U8(ref offset);
		flags.mGPRSize = data.U8(ref offset);
		flags.mCPR1Size = data.U8(ref offset);
		flags.mCPR2Size = data.U8(ref offset);
		flags.mFPABI = data.U8(ref offset);
		flags.mISAExtension = data.U32(ref offset);
		flags.mASEs = data.U32(ref offset);
		flags.mFlags1 = data.U32(ref offset);
		flags.mFlags2 = data.U32(ref offset);
		return (MipsABIFlags?)flags;
	}

	int RegInfoSize => mELF.mIs64 ? 32 : 24;

	void PrintRegInfo(DataExtractor data, uint64 start)
	{
		var offset = start;
		let generalMask = data.U32(ref offset);
		if (mELF.mIs64)
			offset += 4;
		uint32[4] masks = ?;
		for (var mask in ref masks)
			mask = data.U32(ref offset);
		W.Hex("GP", data.Unsigned(ref offset, mELF.WordSize));
		W.Hex("General Mask", generalMask);
		W.Hex("Co-Proc Mask0", masks[0]);
		W.Hex("Co-Proc Mask1", masks[1]);
		W.Hex("Co-Proc Mask2", masks[2]);
		W.Hex("Co-Proc Mask3", masks[3]);
	}

	void PrintMipsReginfo()
	{
		let section = FindSection(".reginfo");
		if (section == null)
		{
			W.Text("There is no .reginfo section in the file.");
			return;
		}
		switch (mELF.Contents(section.Value))
		{
		case .Err(let error): Warn("unable to read the content of the .reginfo section ({}): {}", Describe(section.Value), error);
		case .Ok(let content):
			if (content.Length < RegInfoSize)
			{
				Warn("the .reginfo section has an invalid size (0x{0:x})", content.Length);
				return;
			}
			W.ObjectBegin("MIPS RegInfo");
			PrintRegInfo(.(content, mELF.mIsLE), 0);
			W.ObjectEnd();
		}
	}

	static readonly StringView[?] cOptionKinds = .("ODK_NULL", "ODK_REGINFO", "ODK_EXCEPTIONS", "ODK_PAD", "ODK_HWPATCH", "ODK_FILL", "ODK_TAGS", "ODK_HWAND", "ODK_HWOR",
		"ODK_GP_GROUP", "ODK_IDENT", "ODK_PAGESIZE");

	void PrintMipsOptions()
	{
		let section = FindSection(".MIPS.options");
		if (section == null)
		{
			W.Text("There is no .MIPS.options section in the file.");
			return;
		}
		W.ObjectBegin("MIPS Options");
		defer W.ObjectEnd();
		let content = Unwrap(mELF.Contents(section.Value));
		let data = DataExtractor(content, mELF.mIsLE);
		uint64 offset = 0;
		while (offset < data.Size)
		{
			let rest = data.Size - offset;
			if (rest < 8)
			{
				Warn("the .MIPS.options section has an invalid size (0x{0:x})", rest);
				return;
			}
			let kind = content[(int)offset], size = content[(int)offset + 1];
			if (size > rest)
			{
				Warn("a descriptor of size 0x{0:x} at offset 0x{1:x} goes past the end of the .MIPS.options section of size 0x{2:x}", size, offset, data.Size);
				return;
			}
			let name = (kind < cOptionKinds.Count) ? cOptionKinds[kind] : "Unknown";
			if (kind == ELF.ODK_REGINFO)
			{
				if (size < 8 + RegInfoSize)
				{
					Warn("a .MIPS.options entry of kind {0} has an invalid size (0x{1:x}), the expected size is 0x{2:x}", name, size, 8 + RegInfoSize);
					return;
				}
				W.ObjectBegin(name);
				PrintRegInfo(data, offset + 8);
				W.ObjectEnd();
			}
			else
				W.StartLine().Write("Unsupported MIPS options tag: ").Write(name).Write(" (").Dec(kind).Write(")\n");
			if (size == 0)
			{
				// Upstream does not end here.
				Warn("a descriptor at offset 0x{0:x} of the .MIPS.options section has no size", offset);
				return;
			}
			offset += size;
		}
	}

	// Stack maps.

	/// From llvm/tools/llvm-readobj/StackMapPrinter.h and llvm/include/llvm/Object/StackMapParser.h.
	public void PrintStackMap()
	{
		let found = FindSection(".llvm_stackmaps");
		if (found == null)
			return;
		let section = found.Value;
		void Broken(StringView error) => Warn("unable to read the stack map from {}: {}", Describe(section), error);
		Span<uint8> content;
		switch (mELF.Contents(section))
		{
		case .Err(let error):
			Broken(error);
			return;
		case .Ok(out content):
		}
		if (content.Length < 16)
		{
			Broken(Text("the stack map section size ({}) is less than the minimum possible size of its header (16)", content.Length));
			return;
		}
		if (content[0] != 3)
		{
			Broken(Text("the version ({}) of the stack map section is unsupported, the supported version is 3", content[0]));
			return;
		}
		let data = DataExtractor(content, mELF.mIsLE);
		uint64 U(uint64 offset, int size)
		{
			var at = offset;
			return data.Unsigned(ref at, size);
		}
		let functions = U(4, 4), constants = U(8, 4), records = U(12, 4);
		let firstConstant = 16 + functions * 24;
		uint64 record = firstConstant + constants * 8;
		// Upstream reads past the end instead.
		bool Fits(uint64 end)
		{
			if (end <= data.Size)
				return true;
			Broken(Text("the content is truncated at 0x{0:x}", data.Size));
			return false;
		}
		W.Number("LLVM StackMap Version", content[0]);
		W.Number("Num Functions", functions);
		if (!Fits(firstConstant))
			return;
		for (uint64 i < functions)
		{
			let at = 16 + i * 24;
			W.StartLine().Write("  Function address: ").Dec(U(at, 8)).Write(", stack size: ").Dec(U(at + 8, 8)).Write(", callsite record count: ").Dec(U(at + 16, 8)).Write('\n');
		}
		W.Number("Num Constants", constants);
		if (!Fits(record))
			return;
		for (uint64 i < constants)
			W.StartLine().Write("  #").Dec(i + 1).Write(": ").Dec(U(firstConstant + i * 8, 8)).Write('\n');
		W.Number("Num Records", records);
		for (uint64 i < records)
		{
			if (!Fits(record + 16))
				return;
			let locations = U(record + 14, 2);
			let liveOutHeader = (record + 16 + locations * 12 + 7) & ~7UL;
			if (!Fits(liveOutHeader + 4))
				return;
			let liveOuts = U(liveOutHeader + 2, 2);
			if (!Fits(liveOutHeader + 4 + liveOuts * 4))
				return;
			W.StartLine().Write("  Record ID: ").Dec(U(record, 8)).Write(", instruction offset: ").Dec(U(record + 8, 4)).Write('\n');
			W.StartLine().Write("    ").Dec(locations).Write(" locations:\n");
			for (uint64 j < locations)
			{
				let at = record + 16 + j * 12;
				let register = U(at + 4, 2), value = U(at + 8, 4);
				W.StartLine().Write("      #").Dec(j + 1).Write(": ");
				switch (content[(int)at])
				{
				case 1: OS.Write("Register R#").Dec(register);
				case 2: OS.Write("Direct R#").Dec(register).Write(" + ").SDec((int32)value);
				case 3: OS.Write("Indirect [R#").Dec(register).Write(" + ").SDec((int32)value).Write(']');
				case 4: OS.Write("Constant ").Dec(value);
				case 5: OS.Write("ConstantIndex #").Dec(value).Write(" (").Dec(U(firstConstant + value * 8, 8)).Write(')');
				}
				OS.Write(", size: ").Dec(U(at + 2, 2)).Write('\n');
			}
			W.StartLine().Write("    ").Dec(liveOuts).Write(" live-outs: [ ");
			for (uint64 j < liveOuts)
			{
				let at = liveOutHeader + 4 + j * 4;
				OS.Write("R#").Dec(U(at, 2)).Write(" (").Dec(U(at + 3, 1)).Write("-bytes) ");
			}
			OS.Write("]\n");
			record = (liveOutHeader + 4 + liveOuts * 4 + 7) & ~7UL;
		}
	}
}
