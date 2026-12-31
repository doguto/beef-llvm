// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/ELFDumper.cpp: the output style of GNU readelf
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

class GNUDumper : ELFDumper
{
	public this(CommandLine command, ScopedPrinter writer, ELFObjectFile object) : base(command, writer, object, true)
	{
	}

	/// How many columns 64-bit files need more.
	int Bias => mELF.mIs64 ? 8 : 0;

	OutStream At(int column) => (column == 0) ? OS : OS.PadToColumn(column);

	static void AppendFlags(String strBuffer, uint64 value, Span<EnumEntry> entries, params Span<uint32> masks)
	{
		for (let flag in entries)
		{
			if (flag.mValue == 0)
				continue;
			uint32 mask = 0;
			for (let candidate in masks)
			{
				if ((flag.mValue & candidate) != 0)
				{
					mask = candidate;
					break;
				}
			}
			if ((mask != 0) ? ((value & mask) != flag.mValue) : ((value & flag.mValue) != flag.mValue))
				continue;
			if (!strBuffer.IsEmpty)
				strBuffer.Append(", ");
			strBuffer.Append(flag.mAltName);
		}
	}

	public override void PrintFileSummary(StringView name, bool isAlone)
	{
		if (isAlone)
			return;
		W.StartLine().Write('\n');
		W.Text("File", name);
	}

	// File header.

	void Field(StringView label, StringView value)
	{
		At(2).Write(label);
		At(37).Write(value).Write('\n');
	}

	public override void PrintFileHeaders()
	{
		let e = mELF.mHeader;
		let text = scope String();
		StringView Name(Span<EnumEntry> entries, uint64 value)
		{
			text.Clear();
			EnumEntry.AltName(entries, value, text);
			return text;
		}
		StringView Number(uint64 value, StringView suffix)
		{
			text.Clear();
			OutStream.AppendDec(text, value);
			return text..Append(suffix);
		}
		StringView Hex(uint64 value)
		{
			text..Clear().Append("0x");
			OutStream.AppendHex(text, value);
			return text;
		}
		OS.Write("ELF Header:\n  Magic:  ");
		for (let byte in e.mIdent)
			OS.Write(' ').HexDigits(byte, 2);
		OS.Write('\n');
		Field("Class:", Name(ELFEnums.cElfClass, e.mIdent[ELF.EI_CLASS]));
		Field("Data:", Name(ELFEnums.cElfDataEncoding, e.mIdent[ELF.EI_DATA]));
		text.Clear();
		OutStream.AppendHex(text, e.mIdent[ELF.EI_VERSION]);
		if (e.mVersion == ELF.EV_CURRENT)
			text.Append(" (current)");
		Field("Version:", text);
		let abi = e.mIdent[ELF.EI_OSABI];
		Span<EnumEntry> abis = ELFEnums.cElfOSABI;
		if (abi >= ELF.ELFOSABI_FIRST_ARCH)
		{
			if (Machine == ELF.EM_ARM)
				abis = ELFEnums.cARMElfOSABI;
			else if (Machine == ELF.EM_AMDGPU)
				abis = ELFEnums.cAMDGPUElfOSABI;
		}
		Field("OS/ABI:", Name(abis, abi));
		Field("ABI Version:", Number(e.mIdent[ELF.EI_ABIVERSION], ""));
		if (EnumEntry.Find(ELFEnums.cElfObjectFileType, e.mType, let type))
			Field("Type:", type.mAltName);
		else
		{
			text.Set((e.mType >= ELF.ET_LOPROC) ? "Processor Specific: (" : (e.mType >= ELF.ET_LOOS) ? "OS Specific: (" : "<unknown>: ");
			OutStream.AppendHex(text, e.mType);
			if (e.mType >= ELF.ET_LOOS)
				text.Append(')');
			Field("Type:", text);
		}
		Field("Machine:", Name(ELFEnums.cElfMachineType, e.mMachine));
		Field("Version:", Hex(e.mVersion));
		Field("Entry point address:", Hex(e.mEntry));
		Field("Start of program headers:", Number(e.mPhOff, " (bytes into file)"));
		Field("Start of section headers:", Number(e.mShOff, " (bytes into file)"));
		let flags = scope String();
		AppendHeaderFlags(flags);
		Hex(e.mFlags);
		if (!flags.IsEmpty)
			text.Append(", ", flags);
		Field("Flags:", text);
		Field("Size of this header:", Number(e.mEhSize, " (bytes)"));
		Field("Size of program headers:", Number(e.mPhEntSize, " (bytes)"));
		Field("Number of program headers:", Number(e.mPhNum, ""));
		Field("Size of section headers:", Number(e.mShEntSize, " (bytes)"));
		Field("Number of section headers:", SectionCountText());
		Field("Section header string table index:", StringTableIndexText());
	}

	void AppendHeaderFlags(String flags)
	{
		let e = mELF.mHeader;
		let version = e.mIdent[ELF.EI_ABIVERSION];
		switch (Machine)
		{
		case ELF.EM_MIPS: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderMipsFlags, ELF.EF_MIPS_ARCH, ELF.EF_MIPS_ABI, ELF.EF_MIPS_MACH);
		case ELF.EM_RISCV: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderRISCVFlags);
		case ELF.EM_SPARC32PLUS, ELF.EM_SPARCV9: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderSPARCFlags, ELF.EF_SPARCV9_MM);
		case ELF.EM_AVR: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderAVRFlags, ELF.EF_AVR_ARCH_MASK);
		case ELF.EM_LOONGARCH: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderLoongArchFlags, ELF.EF_LOONGARCH_ABI_MODIFIER_MASK, ELF.EF_LOONGARCH_OBJABI_MASK);
		case ELF.EM_XTENSA: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderXtensaFlags, ELF.EF_XTENSA_MACH);
		case ELF.EM_CUDA:
			let isV1 = version == ELF.ELFABIVERSION_CUDA_V1;
			AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderNVPTXFlags, isV1 ? ELF.EF_CUDA_SM : ELF.EF_CUDA_SM_MASK);
			if ((isV1 && ((e.mFlags & ELF.EF_CUDA_ACCELERATORS_V1) != 0)) || ((version == ELF.ELFABIVERSION_CUDA_V2) && ((e.mFlags & ELF.EF_CUDA_ACCELERATORS) != 0)))
				flags.Append('a');
		case ELF.EM_AMDGPU:
			switch (version)
			{
			case 0, ELF.ELFABIVERSION_AMDGPU_HSA_V3: AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderAMDGPUFlagsABIVersion3, ELF.EF_AMDGPU_MACH);
			case ELF.ELFABIVERSION_AMDGPU_HSA_V4, ELF.ELFABIVERSION_AMDGPU_HSA_V5, ELF.ELFABIVERSION_AMDGPU_HSA_V6:
				AppendFlags(flags, e.mFlags, ELFEnums.cElfHeaderAMDGPUFlagsABIVersion4, ELF.EF_AMDGPU_MACH, ELF.EF_AMDGPU_FEATURE_XNACK_V4, ELF.EF_AMDGPU_FEATURE_SRAMECC_V4);
				let generic = e.mFlags & ELF.EF_AMDGPU_GENERIC_VERSION;
				if ((version == ELF.ELFABIVERSION_AMDGPU_HSA_V6) && (generic != 0))
					flags.AppendF(", generic_v{}", generic >> (int)ELF.EF_AMDGPU_GENERIC_VERSION_OFFSET);
			}
		}
	}

	// Groups.

	public override void PrintGroups()
	{
		let groups = scope List<GroupSection>();
		defer { ClearAndDeleteItems!(groups); }
		Groups(groups);
		let map = scope Dictionary<uint32, GroupSection>();
		MapSectionsToGroups(groups, map);
		for (let group in groups)
		{
			OS.Write('\n').Write(group.TypeName).Write(" group section [").DecRight(group.mIndex, 5).Write("] `").Write(group.mName).Write("' [").Write(group.mSignature)
				.Write("] contains ").Dec((.)group.mMembers.Count).Write(" sections:\n   [Index]    Name\n");
			for (let member in group.mMembers)
			{
				CheckGroupMember(group, member.index, map);
				OS.Write("   [").DecRight(member.index, 5).Write("]   ").Write(member.name).Write('\n');
			}
		}
		if (groups.IsEmpty)
			OS.Write("There are no section groups in this file.\n");
	}

	// Relocations.

	protected override void PrintReloc(ELFReloc reloc, RelSymbol target)
	{
		let bias = Bias;
		let digits = AddressDigits;
		OS.HexDigits(reloc.mOffset, digits);
		At(10 + bias).HexDigits(reloc.mInfo, digits);
		At(19 + 2 * bias).Write(RelocTypeName(reloc.mType));
		At(42 + 2 * bias);
		if (target.symbol != null)
			OS.HexDigits(target.symbol.Value.mValue, digits);
		let name = ((target.symbol != null) && target.name.IsEmpty) ? "<null>" : target.name;
		At(53 + 2 * bias).Write(name);
		if (reloc.mHasAddend)
		{
			var addend = (uint64)reloc.mAddend;
			if (!name.IsEmpty)
			{
				OS.Write((reloc.mAddend < 0) ? " - " : " + ");
				if (reloc.mAddend < 0)
					addend = 0 &- addend;
			}
			OS.HexDigits(addend);
		}
		OS.Write('\n');
	}

	void PrintRelocHeader(uint32 type, uint64 crelHeader = 0)
	{
		if (mELF.mIs64)
			OS.Write("    Offset             Info             Type               Symbol's Value  Symbol's Name");
		else
			OS.Write(" Offset     Info    Type                Sym. Value  Symbol's Name");
		if ((type == ELF.SHT_RELA) || (type == ELF.SHT_ANDROID_RELA) || ((type == ELF.SHT_CREL) && ((crelHeader & ELF.CREL_HDR_ADDEND) != 0)))
			OS.Write(" + Addend");
		OS.Write('\n');
	}

	protected override void PrintDynamicRelocHeader(uint32 type, StringView name, DynRegion region)
	{
		OS.Write("\n'").Write(name).Write("' relocation section at offset 0x").HexDigits(region.mOffset);
		if (type != ELF.SHT_CREL)
			OS.Write(" contains ").Dec(region.mSize).Write(" bytes");
		OS.Write(":\n");
		PrintRelocHeader(type);
	}

	Result<uint64, StringView> RelocationCount(ELFSection section, out uint64 crelHeader)
	{
		crelHeader = 0;
		let relocs = scope List<ELFReloc>();
		switch (section.mType)
		{
		case ELF.SHT_ANDROID_REL, ELF.SHT_ANDROID_RELA: Try!(mELF.AndroidRelocations(section, relocs));
		case ELF.SHT_CREL:
			crelHeader = Try!(mELF.CrelHeader(Try!(mELF.Contents(section))));
			return crelHeader / 8;
		default:
			if (!IsRelrType(Machine, section.mType))
				return (section.mEntSize == 0) ? 0 : (section.mSize / section.mEntSize);
			let range = Try!(mELF.ContentsRange(section, mELF.WordSize));
			mELF.DecodeRelrs(.(mELF, range.start, range.count, mELF.WordSize), relocs);
		}
		return (uint64)relocs.Count;
	}

	public override void PrintRelocations()
	{
		bool hasRelocations = false;
		for (let section in Sections)
		{
			if (!IsRelocationSection(section))
				continue;
			hasRelocations = true;
			uint64? count = null;
			uint64 crelHeader = 0;
			switch (RelocationCount(section, out crelHeader))
			{
			case .Ok(let number): count = number;
			case .Err(let error): Warn("unable to get the number of relocations in {}: {}", Describe(section), error);
			}
			OS.Write("\nRelocation section '").Write(PrintableName(section)).Write("' at offset 0x").HexDigits(section.mOffset).Write(" contains ");
			if (count == null)
				OS.Write("<?>");
			else
				OS.Dec((uint32)count.Value);
			OS.Write(" entries:\n");
			if (IsRelrType(Machine, section.mType))
			{
				PrintRelr(section);
				continue;
			}
			PrintRelocHeader(section.mType, crelHeader);
			if ((section.mType != ELF.SHT_CREL) || (count != null))
				PrintRelocationsOf(section);
		}
		if (!hasRelocations)
			OS.Write("\nThere are no relocations in this file.\n");
	}

	void PrintRelr(ELFSection section)
	{
		ELFWords words;
		switch (mELF.ContentsRange(section, mELF.WordSize))
		{
		case .Err(let error):
			Warn("unable to read relocations from {}: {}", Describe(section), error);
			return;
		case .Ok(let range): words = .(mELF, range.start, range.count, mELF.WordSize);
		}
		OS.Write(mELF.mIs64 ? "Index: Entry            Address           Symbolic Address\n" : "Index: Entry    Address   Symbolic Address\n");
		let symbols = scope List<(uint64 value, StringView name, uint32 index)>();
		if (mSymtabSection != null)
		{
			let table = SymtabAndStrings();
			if (table.strings != null)
			{
				for (uint64 i < table.symbols.mCount)
				{
					let symbol = table.symbols[i];
					if (symbol.mShndx != 0)
						symbols.Add((symbol.mValue, FullSymbolName(symbol, default, table.strings, false), (.)i));
				}
			}
		}
		symbols.Sort(scope (a, b) =>
			{
				if (a.value != b.value)
					return a.value <=> b.value;
				let order = StringView.Compare(a.name, b.name, false);
				return (order != 0) ? order : (a.index <=> b.index);
			});
		int next = 0;
		void Print(uint64 place)
		{
			OS.HexDigits(place, AddressDigits);
			while ((next < symbols.Count) && (symbols[next].value <= place))
				next++;
			if (next != 0)
			{
				let symbol = symbols[next - 1];
				OS.Write("  ").Write(symbol.name);
				if (symbol.value < place)
					OS.Write(" + 0x").HexDigits(place - symbol.value);
			}
			OS.Write('\n');
		}
		let size = (uint64)mELF.WordSize;
		uint64 base_ = 0;
		for (uint64 i < words.mCount)
		{
			var entry = words[i];
			let index = scope String();
			OutStream.AppendDec(index, i);
			OS.Write((i < 10) ? "000" : (i < 100) ? "00" : (i < 1000) ? "0" : "").Write(index).Write(":  ").HexDigits(entry, AddressDigits).Write(' ');
			if ((entry & 1) == 0)
			{
				Print(entry);
				base_ = mELF.Wrap(entry &+ size);
				continue;
			}
			bool isFirst = true;
			uint64 place = base_;
			while (true)
			{
				entry >>= 1;
				if (entry == 0)
					break;
				if ((entry & 1) != 0)
				{
					if (!isFirst)
						OS.Indent(mELF.mIs64 ? 24 : 16);
					isFirst = false;
					Print(place);
				}
				place = mELF.Wrap(place &+ size);
			}
			base_ = mELF.Wrap(base_ &+ (8 * size - 1) * size);
		}
	}

	// Sections.

	void AppendSectionType(uint32 type, String strBuffer)
	{
		void Offset(StringView name, uint32 first)
		{
			strBuffer.Append(name, "+0x");
			OutStream.AppendHex(strBuffer, (uint32)(type - first));
		}
		var name = mELF.SectionTypeName(type);
		if (name.StartsWith("SHT_GNU_"))
		{
			name.RemoveFromStart(8);
			if (name == "HASH")
				strBuffer.Append("GNU_");
			strBuffer.Append(scope String(name)..ToUpper());
		}
		else if (name == "SHT_SYMTAB_SHNDX")
			strBuffer.Append("SYMTAB SECTION INDICES");
		else if (name.StartsWith("SHT_"))
			strBuffer.Append(name.Substring(4));
		else if ((type >= ELF.SHT_LOOS) && (type <= ELF.SHT_HIOS))
			Offset("LOOS", ELF.SHT_LOOS);
		else if ((type >= ELF.SHT_LOPROC) && (type <= ELF.SHT_HIPROC))
			Offset("LOPROC", ELF.SHT_LOPROC);
		else if (type >= ELF.SHT_LOUSER)
			Offset("LOUSER", ELF.SHT_LOUSER);
		else
		{
			strBuffer.Append("0x");
			OutStream.AppendHex(strBuffer, type);
			strBuffer.Append(": <unknown>");
		}
	}

	void AppendSectionFlags(uint64 value, List<EnumEntry> known, String strBuffer)
	{
		bool hasUnknown = false, hasOS = false, hasProcessor = false;
		var flags = value;
		while (flags != 0)
		{
			let flag = flags & (0 &- flags);
			flags -= flag;
			bool isKnown = false;
			for (let entry in known)
			{
				if ((entry.mValue == flag) && !entry.mAltName.IsEmpty)
				{
					strBuffer.Append(entry.mAltName);
					isKnown = true;
					break;
				}
			}
			if (isKnown)
				continue;
			if ((flag & ELF.SHF_MASKOS) != 0)
			{
				hasOS = true;
				flags &= (uint32)~ELF.SHF_MASKOS;
			}
			else if ((flag & ELF.SHF_MASKPROC) != 0)
			{
				hasProcessor = true;
				flags &= (uint32)~ELF.SHF_MASKPROC;
			}
			else
				hasUnknown = true;
		}
		if (hasOS)
			strBuffer.Append('o');
		if (hasProcessor)
			strBuffer.Append('p');
		if (hasUnknown)
			strBuffer.Append('x');
	}

	/// False if there are no sections, which the output then says.
	bool StartSections(out StringView names)
	{
		names = "";
		let count = Sections.Length;
		if (count != 0)
			OS.Write("There are ").Dec((.)count).Write(" section headers, starting at offset 0x").HexDigits(mELF.mHeader.mShOff).Write(":\n\nSection Headers:\n");
		else
			OS.Write("\nThere are no sections in this file.\n");
		switch (mELF.SectionStringTable(mWarn))
		{
		case .Ok(out names):
		case .Err(let error): Warn(error);
		}
		return count != 0;
	}

	public override void PrintSectionHeaders()
	{
		if (!StartSections(let names))
			return;
		let bias = Bias - 8;
		At(2).Write("[Nr]");
		At(7).Write("Name");
		At(25).Write("Type");
		At(41).Write("Address");
		At(58 + bias).Write("Off");
		At(65 + bias).Write("Size");
		At(72 + bias).Write("ES");
		At(75 + bias).Write("Flg");
		At(79 + bias).Write("Lk");
		At(82 + bias).Write("Inf");
		At(86 + bias).Write("Al\n");
		let known = scope List<EnumEntry>();
		SectionFlags(known);
		let text = scope String();
		for (let section in Sections)
		{
			let name = names.IsEmpty ? "<no-strings>" : Unwrap(mELF.SectionName(section, names));
			At(2).Write('[').DecRight(section.mIndex, 2).Write(']');
			At(7).Write(name);
			text.Clear();
			AppendSectionType(section.mType, text);
			At(25).Write(text);
			At(41).HexDigits(section.mAddr, AddressDigits);
			At(58 + bias).HexDigits(section.mOffset, 6);
			At(65 + bias).HexDigits(section.mSize, 6);
			At(72 + bias).HexDigits(section.mEntSize, 2);
			text.Clear();
			AppendSectionFlags(section.mFlags, known, text);
			At(75 + bias).Right(text, 3);
			At(79 + bias).DecRight(section.mLink, 2);
			At(82 + bias).DecRight(section.mInfo, 3);
			At(86 + bias).DecRight(section.mAddrAlign, 2).Write('\n');
		}
		OS.Write("Key to Flags:\n  W (write), A (alloc), X (execute), M (merge), S (strings), I (info),\n");
		OS.Write("  L (link order), O (extra OS processing required), G (group), T (TLS),\n");
		OS.Write("  C (compressed), x (unknown), o (OS specific), E (exclude),\n  R (retain)");
		if (Machine == ELF.EM_X86_64)
			OS.Write(", l (large)");
		else if ((Machine == ELF.EM_ARM) || (Machine == ELF.EM_AARCH64))
			OS.Write(", y (purecode)");
		OS.Write(", p (processor specific)\n");
	}

	static readonly (uint32 flag, StringView name)[?] cFlagNames = .(
		(ELF.SHF_WRITE, "WRITE"), (ELF.SHF_ALLOC, "ALLOC"), (ELF.SHF_EXECINSTR, "EXEC"), (ELF.SHF_MERGE, "MERGE"), (ELF.SHF_STRINGS, "STRINGS"),
		(ELF.SHF_INFO_LINK, "INFO LINK"), (ELF.SHF_LINK_ORDER, "LINK ORDER"), (ELF.SHF_OS_NONCONFORMING, "OS NONCONF"), (ELF.SHF_GROUP, "GROUP"),
		(ELF.SHF_TLS, "TLS"), (ELF.SHF_COMPRESSED, "COMPRESSED"), (ELF.SHF_EXCLUDE, "EXCLUDE"));

	public override void PrintSectionDetails()
	{
		if (!StartSections(let names))
			return;
		let is64 = mELF.mIs64;
		At(2).Write("[Nr]");
		At(7).Write("Name\n");
		At(7).Write("Type");
		At(23).Write(is64 ? "Address" : "Addr");
		At(is64 ? 40 : 32).Write("Off");
		At(is64 ? 47 : 39).Write("Size");
		At(is64 ? 54 : 46).Write("ES");
		At(is64 ? 59 : 51).Write("Lk");
		At(is64 ? 62 : 54).Write("Inf");
		At(is64 ? 66 : 57).Write("Al\n");
		At(7).Write("Flags\n");
		let text = scope String();
		for (let section in Sections)
		{
			StringView name = "<?>";
			switch (mELF.SectionName(section, names))
			{
			case .Ok(out name):
			case .Err(let error): Warn(error);
			}
			At(2).Write('[').DecRight(section.mIndex, 2).Write(']');
			At(7).Write(name).Write('\n');
			text.Clear();
			AppendSectionType(section.mType, text);
			At(7).Write(text);
			At(23).HexDigits(section.mAddr, AddressDigits);
			At(is64 ? 39 : 32).HexDigits(section.mOffset, 6);
			At(is64 ? 47 : 39).HexDigits(section.mSize, 6);
			At(is64 ? 54 : 46).HexDigits(section.mEntSize, 2);
			At(is64 ? 59 : 51).Dec(section.mLink);
			At(is64 ? 63 : 55).Dec(section.mInfo);
			At(is64 ? 66 : 58).Dec(section.mAddrAlign).Write('\n');
			At(7).Write('[').HexDigits(section.mFlags, AddressDigits).Write("]: ");
			PrintFlagNames(section.mFlags);
			OS.Write('\n');
			if ((section.mFlags & ELF.SHF_COMPRESSED) == 0)
				continue;
			CompressedSection? header = null;
			if (mELF.Contents(section) case .Ok(let content))
				header = CompressedSection.Read(content, mELF);
			OS.Indent(7);
			if (header == null)
			{
				ReportWarning(Text("SHF_COMPRESSED section '{}' does not have an Elf_Chdr header", name));
				OS.Write("[<corrupt>]\n");
				continue;
			}
			switch (header.Value.mType)
			{
			case ELF.ELFCOMPRESS_ZLIB: OS.Write("ZLIB");
			case ELF.ELFCOMPRESS_ZSTD: OS.Write("ZSTD");
			default: OS.Write("[<unknown>: 0x").HexDigits(header.Value.mType).Write(']');
			}
			OS.Write(", ").HexDigits(header.Value.mSize, AddressDigits).Write(", ").Dec(header.Value.mAlign).Write('\n');
		}
	}

	void PrintFlagNames(uint64 flags)
	{
		bool isFirst = true;
		void Separate()
		{
			if (!isFirst)
				OS.Write(", ");
			isFirst = false;
		}
		uint64 unknown = 0;
		for (int bit < 64)
		{
			let flag = 1UL << bit;
			if ((flags & flag) == 0)
				continue;
			bool isKnown = false;
			for (let entry in cFlagNames)
			{
				// The table is one of numbers with 32 bits.
				if (entry.flag == (uint32)flag)
				{
					Separate();
					OS.Write(entry.name);
					isKnown = true;
					break;
				}
			}
			if (!isKnown)
				unknown |= flag;
		}
		void Print(uint64 mask, StringView name)
		{
			let rest = unknown & mask;
			if (rest == 0)
				return;
			Separate();
			OS.Write(name).Write(" (").HexDigits(rest, AddressDigits).Write(')');
			unknown &= ~mask;
		}
		Print(ELF.SHF_MASKOS, "OS");
		Print(ELF.SHF_MASKPROC, "PROC");
		Print(uint64.MaxValue, "UNKNOWN");
	}

	// Symbols.

	protected override void PrintSymtabMessage(ELFSection? symtab, uint64 entries, bool usesOther, bool extraInfo)
	{
		StringView name = "";
		if (symtab != null)
			name = PrintableName(symtab.Value);
		OS.Write("\nSymbol table ");
		if (name.IsEmpty)
			OS.Write("for image");
		else
			OS.Write('\'').Write(name).Write('\'');
		OS.Write(" contains ").Dec(entries).Write(" entries:\n");
		OS.Write(mELF.mIs64 ? "   Num:    Value          Size Type    Bind   Vis" : "   Num:    Value  Size Type    Bind   Vis");
		if (extraInfo)
			OS.Write("+Other");
		At(48 + Bias + (usesOther ? 13 : 0)).Write(extraInfo ? "Ndx(SecName) Name [+ Version Info]\n" : "Ndx Name\n");
	}

	/// Prints the section index of a symbol.
	void PrintSymbolSection(ELFSymbol symbol, ELFWords shndx, bool extraInfo)
	{
		uint32 index = symbol.mShndx;
		switch (index)
		{
		case ELF.SHN_UNDEF:
			OS.Write("UND");
			return;
		case ELF.SHN_ABS:
			OS.Write("ABS");
			return;
		case ELF.SHN_COMMON:
			OS.Write("COM");
			return;
		case ELF.SHN_XINDEX:
			switch (mELF.ExtendedSectionIndex(symbol, shndx))
			{
			case .Ok(out index):
			case .Err(let error):
				Warn(error);
				OS.Write("RSV[0xffff]");
				return;
			}
		default:
			if (!symbol.IsReserved)
				break;
			OS.Write(symbol.IsProcessorSpecific ? "PRC[0x" : symbol.IsOSSpecific ? "OS[0x" : "RSV[0x").HexDigits(index, 4).Write(']');
			return;
		}
		OS.DecRight(index, 3);
		if (!extraInfo)
			return;
		switch (SymbolSectionName(index))
		{
		case .Ok(let name): OS.Write(" (").Write(name).Write(')');
		case .Err(let error): Warn(error);
		}
	}

	OutStream PrintName(Span<EnumEntry> entries, uint64 value)
	{
		let text = scope String();
		EnumEntry.AltName(entries, value, text);
		return OS.Write(text);
	}

	protected override void PrintSymbol(ELFSymbol symbol, ELFWords shndx, StringView? strings, bool isDynamic, bool usesOther, bool extraInfo)
	{
		let bias = Bias;
		// Messages come in the order in which the parts are computed.
		let name = FullSymbolNameAfterSection(symbol, shndx, strings, isDynamic, extraInfo);
		OS.DecRight(symbol.mIndex, 6).Write(':');
		At(8).HexDigits(symbol.mValue, AddressDigits);
		At(17 + bias).SDecRight((int64)symbol.mSize, 5);
		At(23 + bias);
		PrintName(SymbolTypes(symbol), symbol.Type);
		At(31 + bias);
		PrintName(ELFEnums.cElfSymbolBindings, symbol.Binding);
		At(38 + bias);
		PrintName(ELFEnums.cElfSymbolVisibilities, symbol.Visibility);
		let other = (uint8)(symbol.mOther & ~3);
		if (other != 0)
		{
			void Print(StringView label, uint8 flag)
			{
				if ((other & flag) == 0)
					return;
				OS.Write(" [").Write(label);
				if ((other & ~flag) != 0)
					OS.Write(" | ").HexDigits(other & ~flag);
				OS.Write(']');
			}
			switch (Machine)
			{
			case ELF.EM_AARCH64: Print("VARIANT_PCS", (.)ELF.STO_AARCH64_VARIANT_PCS);
			case ELF.EM_RISCV: Print("VARIANT_CC", (.)ELF.STO_RISCV_VARIANT_CC);
			default: OS.Write(" [<other: ").Hex(symbol.mOther, 2).Write(">]");
			}
		}
		At(48 + bias + (usesOther ? 13 : 0));
		PrintSymbolSection(symbol, shndx, extraInfo);
		At(51 + bias + (extraInfo ? 10 : 0)).Write(name).Write('\n');
	}

	StringView FullSymbolNameAfterSection(ELFSymbol symbol, ELFWords shndx, StringView? strings, bool isDynamic, bool extraInfo)
	{
		if ((symbol.mShndx == ELF.SHN_XINDEX) || extraInfo)
		{
			switch (mELF.SectionIndex(symbol, shndx))
			{
			case .Err(let error): Warn(error);
			case .Ok(let index):
				if (extraInfo && (!symbol.IsReserved || (symbol.mShndx == ELF.SHN_XINDEX)) && !symbol.IsUndefined && (SymbolSectionName(index) case .Err(let error)))
					Warn(error);
			}
		}
		return FullSymbolName(symbol, shndx, strings, isDynamic);
	}

	void PrintHashedSymbol(ELFSymbol symbol, ELFWords shndx, uint32 bucket)
	{
		let bias = Bias;
		let name = FullSymbolNameAfterSection(symbol, shndx, mDynamicStrings, true, false);
		OS.DecRight(symbol.mIndex, 5);
		At(6).DecRight(bucket, 3).Write(':');
		At(11).HexDigits(symbol.mValue, AddressDigits);
		At(20 + bias).SDecRight((int64)symbol.mSize, 5);
		At(25 + bias);
		PrintName(SymbolTypes(symbol), symbol.Type);
		At(34 + bias);
		PrintName(ELFEnums.cElfSymbolBindings, symbol.Binding);
		At(41 + bias);
		PrintName(ELFEnums.cElfSymbolVisibilities, symbol.Visibility);
		At(49 + bias);
		PrintSymbolSection(symbol, shndx, false);
		At(53 + bias).Write(name).Write('\n');
	}

	public override void PrintSymbols(bool printSymbols, bool printDynamic, bool extraInfo)
	{
		PrintSymbolTable(true, extraInfo);
		if (printSymbols)
			PrintSymbolTable(false, extraInfo);
	}

	void PrintHashedSymbolsHeader() => OS.Write(mELF.mIs64 ? "  Num Buc:    Value          Size   Type   Bind Vis      Ndx Name\n" : "  Num Buc:    Value  Size   Type   Bind Vis      Ndx Name\n");

	public override void PrintHashSymbols()
	{
		bool HasSymbols(ELFSymbols symbols, StringView table)
		{
			if (symbols.mCount == 0)
				Warn("unable to print symbols for the {} table: the dynamic symbol table {}", table, (mDynSym != null) ? "is empty" : "was not found");
			return symbols.mCount != 0;
		}
		if (mHashTable != null)
		{
			OS.Write("\n Symbol table of .hash for image:\n");
			let table = CheckedHashTable();
			if ((table != null) && !mDynamicStrings.IsEmpty)
			{
				PrintHashedSymbolsHeader();
				let symbols = DynamicSymbols;
				let shndx = DynamicShndx;
				if (HasSymbols(symbols, ".hash"))
					ForEachHashed(table.Value, scope (bucket, index) => PrintHashedSymbol(symbols[index], shndx, bucket));
			}
		}
		if (mGnuHashTable != null)
		{
			OS.Write("\n Symbol table of .gnu.hash for image:\n");
			PrintHashedSymbolsHeader();
			let table = CheckedGnuHashTable();
			if ((table != null) && !mDynamicStrings.IsEmpty && HasSymbols(DynamicSymbols, ".gnu.hash"))
				PrintGnuHashedSymbols(table.Value);
		}
	}

	void PrintGnuHashedSymbols(GnuHashTable table)
	{
		let symbols = DynamicSymbols;
		ELFWords values = .(mELF, 0, 0);
		switch (GnuHashChains(table))
		{
		case .Ok(out values):
		case .Err(let error): Warn("unable to get hash values for the SHT_GNU_HASH section: {}", error);
		}
		let shndx = DynamicShndx;
		for (uint64 bucket < table.mBuckets.mCount)
		{
			var index = table.mBuckets[bucket];
			if (index == ELF.STN_UNDEF)
				continue;
			while (true)
			{
				if (index >= symbols.mCount)
				{
					Warn("unable to print hashed symbol with index {0}, which is greater than or equal to the number of dynamic symbols ({1:x})", index, symbols.mCount);
					break;
				}
				PrintHashedSymbol(symbols[index], shndx, (.)bucket);
				if (index < table.mFirstSymbol)
				{
					Warn("unable to read the hash value for symbol with index {}, which is less than the index of the first hashed symbol ({})", index, table.mFirstSymbol);
					break;
				}
				if ((values[index - table.mFirstSymbol] & 1) == 1)
					break;
				index++;
			}
		}
	}

	// Program headers.

	public override void PrintProgramHeaders(bool printHeaders, Mapping mapping)
	{
		if (printHeaders)
		{
			if (mELF.mHeader.mPhNum == 0)
				OS.Write("\nThere are no program headers in this file.\n");
			else
				PrintSegments();
		}
		if (mapping != .No)
			PrintSectionMapping();
	}

	void PrintSegments()
	{
		let bias = Bias;
		let e = mELF.mHeader;
		OS.Write("\nElf file type is ");
		PrintName(ELFEnums.cElfObjectFileType, e.mType);
		OS.Write("\nEntry point ").Hex(e.mEntry, 3).Write("\nThere are ").Dec(e.mPhNum).Write(" program headers, starting at offset ").Dec(e.mPhOff).Write("\n\nProgram Headers:\n");
		if (mELF.mIs64)
			OS.Write("  Type           Offset   VirtAddr           PhysAddr           FileSiz  MemSiz   Flg Align\n");
		else
			OS.Write("  Type           Offset   VirtAddr   PhysAddr   FileSiz MemSiz  Flg Align\n");
		Span<ELFSegment> segments;
		switch (mELF.Segments())
		{
		case .Err(let error):
			Warn("unable to dump program headers: {}", error);
			return;
		case .Ok(out segments):
		}
		let width = AddressDigits + 2;
		let sizeWidth = mELF.mIs64 ? 8 : 7;
		for (let segment in segments)
		{
			At(2);
			var type = SegmentTypeName(Machine, segment.mType);
			if (type.IsEmpty)
				OS.Write("<unknown>: ").Hex(segment.mType);
			else
			{
				for (let prefix in StringView[?]("PT_ARM_", "PT_MIPS_", "PT_RISCV_", "PT_"))
				{
					if (type.StartsWith(prefix))
					{
						OS.Write(type.Substring(prefix.Length));
						break;
					}
				}
			}
			At(17).Hex(segment.mOffset, 8);
			At(26).Hex(segment.mVAddr, width);
			At(37 + bias).Hex(segment.mPAddr, width);
			At(48 + bias).Hex(segment.mFileSize, sizeWidth);
			At(56 + bias).Hex(segment.mMemSize, sizeWidth);
			At(64 + bias).Write(((segment.mFlags & ELF.PF_R) != 0) ? 'R' : ' ').Write(((segment.mFlags & ELF.PF_W) != 0) ? 'W' : ' ').Write(((segment.mFlags & ELF.PF_X) != 0) ? 'E' : ' ');
			At(68 + bias).Hex(segment.mAlign);
			if (segment.mType == ELF.PT_INTERP)
			{
				OS.Write('\n');
				if (segment.mOffset >= mELF.Size)
				{
					Warn("unable to read program interpreter name at offset 0x{0:x}: it goes past the end of the file (0x{1:x})", segment.mOffset, mELF.Size);
					continue;
				}
				let rest = mELF.mData.Slice((int)segment.mOffset);
				let length = StringView((char8*)rest.Ptr, rest.Length).IndexOf('\0');
				if (length < 0)
				{
					Warn("unable to read program interpreter name at offset 0x{0:x}: it is not null-terminated", segment.mOffset);
					continue;
				}
				OS.Write("      [Requesting program interpreter: ").Write(StringView((char8*)rest.Ptr, length)).Write(']');
			}
			OS.Write('\n');
		}
	}

	static bool CheckTLS(ELFSegment segment, ELFSection section)
	{
		// Parts of the TLS template are in the TLS segment, and those with content also in the ones that load it.
		let type = segment.mType;
		if ((section.mFlags & ELF.SHF_TLS) == 0)
			return type != ELF.PT_TLS;
		return (type == ELF.PT_TLS) || ((section.mType != ELF.SHT_NOBITS) && ((type == ELF.PT_LOAD) || (type == ELF.PT_GNU_RELRO)));
	}

	bool CheckDynamic(ELFSegment segment, ELFSection section)
	{
		// An empty section is not part of the dynamic segment unless it is in the middle.
		if ((segment.mType != ELF.PT_DYNAMIC) || (segment.mMemSize == 0) || (section.mSize != 0))
			return true;
		let hasOffset = (section.mType == ELF.SHT_NOBITS) || ((section.mOffset > segment.mOffset) && (section.mOffset < mELF.Wrap(segment.mOffset &+ segment.mFileSize)));
		let hasAddress = ((section.mFlags & ELF.SHF_ALLOC) == 0) || ((section.mAddr > segment.mVAddr) && (section.mAddr < segment.mMemSize));
		return hasOffset && hasAddress;
	}

	void PrintSectionMapping()
	{
		OS.Write("\n Section to Segment mapping:\n  Segment Sections...\n");
		Span<ELFSegment> segments;
		switch (mELF.Segments())
		{
		case .Err(let error):
			Warn("can't read program headers to build section to segment mapping: {}", error);
			return;
		case .Ok(out segments):
		}
		let sections = Sections;
		let isMapped = scope List<bool>()..Resize(sections.Length);
		let names = scope String();
		for (let segment in segments)
		{
			names.Clear();
			OS.Write("   ").Write((@segment.Index < 10) ? "0" : "").Dec((.)@segment.Index).Write("     ");
			for (let section in sections)
			{
				if ((section.mType == ELF.SHT_NULL) || !mELF.IsSectionInSegment(segment, section) || !CheckTLS(segment, section) || !CheckDynamic(segment, section))
					continue;
				names.Append(Unwrap(mELF.SectionName(section)), " ");
				isMapped[section.mIndex] = true;
			}
			OS.Write(names).Write('\n');
		}
		names.Clear();
		for (let section in sections)
		{
			if (!isMapped[section.mIndex])
				names.Append(Unwrap(mELF.SectionName(section)), " ");
		}
		if (!names.IsEmpty)
			OS.Write("   None  ").Write(names).Write('\n');
	}

	// The dynamic section.

	public override void PrintDynamicTable()
	{
		if (mDynamic.IsEmpty)
			return;
		OS.Write("Dynamic section at offset ").Hex(mDynamicTable.mOffset).Write(" contains ").Dec((.)mDynamic.Count).Write(" entries:\n");
		let width = MaxDynamicTagSize() + 2;
		OS.Write("  Tag").Indent(AddressDigits).Write("Type").Indent(width - 3).Write("Name/Value\n");
		for (let entry in mDynamic)
		{
			let value = DynamicEntryText(entry);
			OS.Write("  ").Hex(mELF.Wrap((uint64)entry.mTag), AddressDigits + 2).Write(' ').Left(scope String()..Append("(", TagName(entry.mTag), ")"), width).Write(' ').Write(value).Write('\n');
		}
	}

	public override void PrintDynamicRelocations() => PrintDynamicRelocationTables();

	// Versions.

	void PrintVersionProlog(ELFSection section, StringView label, uint64 count)
	{
		OS.Write(label).Write(" section '").Write(PrintableName(section)).Write("' contains ").Dec((uint32)count).Write(" entries:\n");
		StringView linked = "<corrupt>";
		switch (mELF.GetSection(section.mLink))
		{
		case .Ok(let found): linked = PrintableName(found);
		case .Err(let error): Warn("invalid section linked to {}: {}", Describe(section), error);
		}
		OS.Write(" Addr: ").HexDigits(section.mAddr, 16).Write("  Offset: ").Hex(section.mOffset, 8).Write("  Link: ").Dec(section.mLink).Write(" (").Write(linked).Write(")\n");
	}

	protected override void PrintVersionSymbols(ELFSection section)
	{
		PrintVersionProlog(section, "Version symbols", section.mSize / 2);
		ELFWords table;
		switch (VersionTable(section, ?, ?, ?))
		{
		case .Err(let error):
			Warn(error);
			return;
		case .Ok(out table):
		}
		List<ELFVersionEntry> map = null;
		switch (VersionMap())
		{
		case .Ok(out map):
		case .Err(let error): Warn(error);
		}
		let names = scope List<StringView>();
		for (uint64 i < table.mCount)
		{
			let index = (uint32)table[i];
			StringView name = "<corrupt>";
			if (index == ELF.VER_NDX_LOCAL)
				name = "*local*";
			else if (index == ELF.VER_NDX_GLOBAL)
				name = "*global*";
			else if (map != null)
			{
				switch (mELF.SymbolVersionByIndex(index, map, false, ?))
				{
				case .Ok(out name):
				case .Err(let error): Warn("unable to get a version for entry {} of {}: {}", i, Describe(section), error);
				}
			}
			names.Add(name);
		}
		for (uint64 row = 0; row < table.mCount; row += 4)
		{
			OS.Write("  ").HexDigits(row, 3).Write(':');
			for (uint64 i = row; (i < row + 4) && (i < table.mCount); i++)
			{
				let index = (uint32)table[i];
				let digits = scope String();
				OutStream.AppendHex(digits, index & ELF.VERSYM_VERSION);
				OS.Right(digits, 4).Write(((index & ELF.VERSYM_HIDDEN) != 0) ? 'h' : ' ').Left(scope String()..Append("(", names[(int)i], ")"), 13);
			}
			OS.Write('\n');
		}
		OS.Write('\n');
	}

	OutStream PrintVersionFlags(uint32 flags)
	{
		if (flags == 0)
			return OS.Write("none");
		var rest = flags;
		void Print(uint32 mask, StringView name)
		{
			if ((rest & mask) == 0)
				return;
			OS.Write((rest == flags) ? "" : " | ").Write(name);
			rest &= ~mask;
		}
		Print(ELF.VER_FLG_BASE, "BASE");
		Print(ELF.VER_FLG_WEAK, "WEAK");
		Print(ELF.VER_FLG_INFO, "INFO");
		Print(uint32.MaxValue, "<unknown>");
		return OS;
	}

	protected override void PrintVersionDefinitions(ELFSection section)
	{
		PrintVersionProlog(section, "Version definition", section.mInfo);
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		if (mELF.VersionDefinitions(section, versions, auxes) case .Err(let error))
		{
			Warn(error);
			return;
		}
		for (let version in versions)
		{
			OS.Write("  ").Write("0x").HexDigits(version.mOffset, 4).Write(": Rev: ").Dec(version.mVersion).Write("  Flags: ");
			PrintVersionFlags(version.mFlags).Write("  Index: ").Dec(version.mIndex).Write("  Cnt: ").Dec(version.mCount).Write("  Name: ").Write(version.mName).Write('\n');
			for (int i < version.mAuxCount)
			{
				let aux = auxes[version.mFirstAux + i];
				OS.Write("  0x").HexDigits(aux.mOffset, 4).Write(": Parent ").Dec((.)i + 1).Write(": ").Write(aux.mName).Write('\n');
			}
		}
		OS.Write('\n');
	}

	protected override void PrintVersionDependencies(ELFSection section)
	{
		PrintVersionProlog(section, "Version needs", section.mInfo);
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		if (mELF.VersionDependencies(section, versions, auxes, mWarn) case .Err(let error))
		{
			Warn(error);
			return;
		}
		for (let version in versions)
		{
			OS.Write("  0x").HexDigits(version.mOffset, 4).Write(": Version: ").Dec(version.mVersion).Write("  File: ").Write(version.mName).Write("  Cnt: ").Dec(version.mCount).Write('\n');
			for (int i < version.mAuxCount)
			{
				let aux = auxes[version.mFirstAux + i];
				OS.Write("  0x").HexDigits(aux.mOffset, 4).Write(":   Name: ").Write(aux.mName).Write("  Flags: ");
				PrintVersionFlags(aux.mFlags).Write("  Version: ").Dec(aux.mOther).Write('\n');
			}
		}
		OS.Write('\n');
	}

	// The rest.

	protected override void PrintHistogramStats(uint64 buckets, uint64 total, List<uint64> count, bool isGnu)
	{
		OS.Write("Histogram for").Write(isGnu ? " `.gnu.hash'" : "").Write(" bucket list length (total of ").Dec(buckets).Write(" buckets)\n Length  Number     % of total  Coverage\n");
		uint64 covered = 0;
		for (let number in count)
		{
			covered += number * (uint64)@number.Index;
			let text = scope String();
			OutStream.AppendDec(text, number);
			OS.DecRight((.)@number.Index, 7).Write("  ").Left(text, 10).Write(" (").Fixed1((number * 100.0) / buckets, 5).Write("%)     ").Fixed1((covered * 100.0) / total, 5).Write("%\n");
		}
	}

	public override void PrintCGProfile() => OS.Write("GNUStyle::printCGProfile not implemented\n");
	public override void PrintLinkerOptions() => OS.Write("printELFLinkerOptions not implemented!\n");

	public override void PrintAddrsig()
	{
		if (mAddrsigSection == null)
			return;
		let symbols = scope List<uint64>();
		if (AddrsigSymbols(symbols) case .Err(let error))
		{
			Warn(error);
			return;
		}
		OS.Write("\nAddress-significant symbols section '").Write(PrintableName(mAddrsigSection.Value)).Write("' contains ").Dec((.)symbols.Count).Write(" entries:\n   Num: Name\n");
		for (let symbol in symbols)
		{
			OS.DecRight((.)@symbol.Index + 1, 6).Write(':');
			At(8).Write(StaticSymbolName((.)symbol)).Write('\n');
		}
	}

	public override void PrintDependentLibraries()
	{
		let entries = scope List<(StringView name, uint64 offset)>();
		ELFSection? current = null;
		StringView currentName = "";
		void PrintSection()
		{
			if (current == null)
				return;
			OS.Write("Dependent libraries section ").Write(currentName).Write(" at offset ").Hex(current.Value.mOffset).Write(" contains ").Dec((.)entries.Count).Write(" entries:\n");
			for (let entry in entries)
			{
				let offset = scope String();
				OutStream.AppendHex(offset, entry.offset);
				OS.Write("  [").Right(offset, 6).Write("]  ").Write(entry.name).Write('\n');
			}
			OS.Write('\n');
			entries.Clear();
		}
		ForEachDependentLibrary(scope [&] (section) =>
			{
				PrintSection();
				current = section;
				currentName = PrintableName(section);
			}, scope (name, offset) => entries.Add((name, offset)));
		PrintSection();
	}

	public override void PrintStackSizes()
	{
		bool hasHeader = false;
		PrintAllStackSizes(scope [&] () =>
			{
				if (hasHeader)
					return;
				hasHeader = true;
				OS.Write("\nStack Sizes:\n");
				At(9).Write("Size");
				At(18).Write("Functions\n");
			});
	}

	protected override void PrintStackSizeEntry(uint64 size, List<StringView> names)
	{
		At(2).DecRight(size, 11);
		At(18);
		for (let name in names)
			OS.Write((@name.Index == 0) ? "" : ", ").Write(name);
		OS.Write('\n');
	}

	// Mips.

	protected override void PrintMipsGOT(MipsGOT got)
	{
		let bias = Bias;
		let digits = AddressDigits;
		void PrintStart(uint64 i)
		{
			At(2).HexDigits(got.GotAddress(i), digits);
			let access = scope String();
			access.AppendF("{}", got.GotOffset(i));
			At(11 + bias).Right(access, 6).Write("(gp)");
			At(22 + bias).HexDigits(got.mGot[i], digits);
			At(31 + 2 * bias);
		}
		void PrintHeading() => OS.Write(mELF.mIs64 ? "           Address     Access          Initial" : "   Address     Access  Initial");
		OS.Write(got.mIsStatic ? "Static GOT:\n" : "Primary GOT:\n").Write(" Canonical gp value: ").HexDigits(got.GP, digits).Write("\n\n Reserved entries:\n");
		PrintHeading();
		OS.Write(" Purpose\n");
		PrintStart(0);
		OS.Write("Lazy resolver\n");
		if (got.HasModulePointer)
		{
			PrintStart(1);
			OS.Write("Module pointer (GNU extension)\n");
		}
		if (got.FirstLocal < got.EndLocal)
		{
			OS.Write("\n Local entries:\n");
			PrintHeading();
			OS.Write('\n');
			for (uint64 i = got.FirstLocal; i < got.EndLocal; i++)
			{
				PrintStart(i);
				OS.Write('\n');
			}
		}
		if (got.mIsStatic)
			return;
		if (got.mGlobalCount != 0)
		{
			OS.Write("\n Global entries:\n");
			PrintHeading();
			OS.Write(mELF.mIs64 ? "         Sym.Val. Type    Ndx Name\n" : " Sym.Val. Type    Ndx Name\n");
			for (uint64 i = got.mLocalCount; i < got.EndGlobal; i++)
			{
				let symbol = got.GotSymbol(i);
				let name = FullSymbolName(symbol, DynamicShndx, mDynamicStrings, false);
				PrintStart(i);
				PrintGotSymbol(symbol, name, 40 + 3 * bias);
			}
		}
		if (got.OtherCount != 0)
			OS.Write("\n Number of TLS and multi-GOT entries ").Dec(got.OtherCount).Write('\n');
	}

	void PrintGotSymbol(ELFSymbol symbol, StringView name, int column)
	{
		OS.HexDigits(symbol.mValue, AddressDigits);
		At(column);
		PrintName(cElfSymbolTypes, symbol.Type);
		At(column + 8);
		PrintSymbolSection(symbol, DynamicShndx, false);
		At(column + 12).Write(name).Write('\n');
	}

	protected override void PrintMipsPLT(MipsGOT got)
	{
		let bias = Bias;
		void PrintStart(uint64 i)
		{
			At(2).HexDigits(got.PltAddress(i), AddressDigits);
			At(11 + bias).HexDigits(got.mPlt[i], AddressDigits);
			At(20 + 2 * bias);
		}
		OS.Write("PLT GOT:\n\n Reserved entries:\n   Address  Initial Purpose\n");
		PrintStart(0);
		OS.Write("PLT lazy resolver\n");
		if (got.mPlt.mCount < 2)
			return;
		PrintStart(1);
		OS.Write("Module pointer\n");
		if (got.mPlt.mCount == 2)
			return;
		OS.Write("\n Entries:\n   Address  Initial Sym.Val. Type    Ndx Name\n");
		for (uint64 i = 2; i < got.mPlt.mCount; i++)
		{
			let symbol = Unwrap(got.PltSymbol(i));
			let name = FullSymbolName(symbol, DynamicShndx, mDynamicStrings, false);
			PrintStart(i);
			PrintGotSymbol(symbol, name, 29 + 3 * bias);
		}
	}

	protected override void PrintMipsABIFlags()
	{
		MipsABIFlags? found = null;
		switch (ReadMipsABIFlags())
		{
		case .Err(let error): Warn(error);
		case .Ok(out found):
		}
		if (found == null)
			return;
		let flags = found.Value;
		OS.Write("MIPS ABI Flags Version: ").Dec(flags.mVersion).Write("\n\nISA: MIPS").Dec(flags.mISALevel);
		if (flags.mISARevision > 1)
			OS.Write('r').Dec(flags.mISARevision);
		OS.Write("\nGPR size: ").SDec(MipsABIFlags.RegisterSize(flags.mGPRSize)).Write("\nCPR1 size: ").SDec(MipsABIFlags.RegisterSize(flags.mCPR1Size))
			.Write("\nCPR2 size: ").SDec(MipsABIFlags.RegisterSize(flags.mCPR2Size)).Write("\nFP ABI: ");
		PrintName(ELFEnums.cElfMipsFpABIType, flags.mFPABI).Write("\nISA Extension: ");
		PrintName(ELFEnums.cElfMipsISAExtType, flags.mISAExtension).Write("\nASEs: ");
		let ases = scope String();
		AppendFlags(ases, flags.mASEs, ELFEnums.cElfMipsASEFlags);
		OS.Write((flags.mASEs == 0) ? "None" : ases).Write("\nFLAGS 1: ").HexDigits(flags.mFlags1, 8).Write("\nFLAGS 2: ").HexDigits(flags.mFlags2, 8).Write("\n\n");
	}
}
