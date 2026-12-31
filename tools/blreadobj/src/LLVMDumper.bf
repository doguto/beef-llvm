// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/ELFDumper.cpp: the output style of LLVM
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

class LLVMDumper : ELFDumper
{
	bool mExpandRelocs;

	public this(CommandLine command, ScopedPrinter writer, ELFObjectFile object) : base(command, writer, object, false)
	{
		mExpandRelocs = command.Has("expand-relocs");
	}

	mixin Object(StringView label)
	{
		W.ObjectBegin(label);
		defer:mixin W.ObjectEnd();
	}

	mixin Array(StringView label)
	{
		W.ArrayBegin(label);
		defer:mixin W.ArrayEnd();
	}

	public override void PrintFileHeaders()
	{
		var e = mELF.mHeader;
		Object!("ElfHeader");
		{
			Object!("Ident");
			W.Binary("Magic", "", .(&e.mIdent, 4));
			W.Enum("Class", e.mIdent[ELF.EI_CLASS], ELFEnums.cElfClass);
			W.Enum("DataEncoding", e.mIdent[ELF.EI_DATA], ELFEnums.cElfDataEncoding);
			W.Number("FileVersion", e.mIdent[ELF.EI_VERSION]);
			let abi = e.mIdent[ELF.EI_OSABI];
			Span<EnumEntry> abis = ELFEnums.cElfOSABI;
			if (abi >= ELF.ELFOSABI_FIRST_ARCH)
			{
				switch (Machine)
				{
				case ELF.EM_AMDGPU: abis = ELFEnums.cAMDGPUElfOSABI;
				case ELF.EM_ARM: abis = ELFEnums.cARMElfOSABI;
				case ELF.EM_TI_C6000: abis = ELFEnums.cC6000ElfOSABI;
				}
			}
			W.Enum("OS/ABI", abi, abis);
			W.Number("ABIVersion", e.mIdent[ELF.EI_ABIVERSION]);
			W.Binary("Unused", "", .(&e.mIdent[(int)ELF.EI_PAD], 16 - (int)ELF.EI_PAD));
		}
		StringView type;
		if (EnumEntry.Find(ELFEnums.cElfObjectFileType, e.mType, let entry))
			type = entry.mName;
		else
			type = (e.mType >= ELF.ET_LOPROC) ? "Processor Specific" : (e.mType >= ELF.ET_LOOS) ? "OS Specific" : "Unknown";
		W.StartLine().Write("Type: ").Write(type).Write(" (0x").HexDigits(e.mType).Write(")\n");
		W.Enum("Machine", e.mMachine, ELFEnums.cElfMachineType);
		W.Number("Version", e.mVersion);
		W.Hex("Entry", e.mEntry);
		W.Hex("ProgramHeaderOffset", e.mPhOff);
		W.Hex("SectionHeaderOffset", e.mShOff);
		PrintHeaderFlags();
		W.Number("HeaderSize", e.mEhSize);
		W.Number("ProgramHeaderEntrySize", e.mPhEntSize);
		W.Number("ProgramHeaderCount", e.mPhNum);
		W.Number("SectionHeaderEntrySize", e.mShEntSize);
		W.Text("SectionHeaderCount", SectionCountText());
		W.Text("StringTableSectionIndex", StringTableIndexText());
	}

	void PrintHeaderFlags()
	{
		let flags = mELF.mHeader.mFlags;
		switch (Machine)
		{
		case ELF.EM_MIPS: W.Flags("Flags", flags, ELFEnums.cElfHeaderMipsFlags, ELF.EF_MIPS_ARCH, ELF.EF_MIPS_ABI, ELF.EF_MIPS_MACH);
		case ELF.EM_RISCV: W.Flags("Flags", flags, ELFEnums.cElfHeaderRISCVFlags);
		case ELF.EM_SPARC32PLUS, ELF.EM_SPARCV9: W.Flags("Flags", flags, ELFEnums.cElfHeaderSPARCFlags, ELF.EF_SPARCV9_MM);
		case ELF.EM_AVR: W.Flags("Flags", flags, ELFEnums.cElfHeaderAVRFlags, ELF.EF_AVR_ARCH_MASK);
		case ELF.EM_LOONGARCH: W.Flags("Flags", flags, ELFEnums.cElfHeaderLoongArchFlags, ELF.EF_LOONGARCH_ABI_MODIFIER_MASK, ELF.EF_LOONGARCH_OBJABI_MASK);
		case ELF.EM_XTENSA: W.Flags("Flags", flags, ELFEnums.cElfHeaderXtensaFlags, ELF.EF_XTENSA_MACH);
		case ELF.EM_CUDA: W.Flags("Flags", flags, ELFEnums.cElfHeaderNVPTXFlags, ELF.EF_CUDA_SM);
		case ELF.EM_AMDGPU:
			switch (mELF.mHeader.mIdent[ELF.EI_ABIVERSION])
			{
			case 0, ELF.ELFABIVERSION_AMDGPU_HSA_V3: W.Flags("Flags", flags, ELFEnums.cElfHeaderAMDGPUFlagsABIVersion3, ELF.EF_AMDGPU_MACH);
			case ELF.ELFABIVERSION_AMDGPU_HSA_V4, ELF.ELFABIVERSION_AMDGPU_HSA_V5:
				W.Flags("Flags", flags, ELFEnums.cElfHeaderAMDGPUFlagsABIVersion4, ELF.EF_AMDGPU_MACH, ELF.EF_AMDGPU_FEATURE_XNACK_V4, ELF.EF_AMDGPU_FEATURE_SRAMECC_V4);
			case ELF.ELFABIVERSION_AMDGPU_HSA_V6:
				let entries = scope List<EnumEntry>();
				for (let entry in ELFEnums.cElfHeaderAMDGPUFlagsABIVersion4)
					entries.Add(entry);
				let version = flags & ELF.EF_AMDGPU_GENERIC_VERSION;
				if (version != 0)
				{
					let name = Text("EF_AMDGPU_GENERIC_VERSION_V{}", version >> (int)ELF.EF_AMDGPU_GENERIC_VERSION_OFFSET);
					entries.Add(.(name, name, version));
				}
				W.Flags("Flags", flags, entries, ELF.EF_AMDGPU_MACH, ELF.EF_AMDGPU_FEATURE_XNACK_V4, ELF.EF_AMDGPU_FEATURE_SRAMECC_V4);
			default: W.Hex("Flags", flags);
			}
		default: W.Bits("Flags", flags);
		}
	}

	public override void PrintGroups()
	{
		Object!("Groups");
		let groups = scope List<GroupSection>();
		defer { ClearAndDeleteItems!(groups); }
		Groups(groups);
		let map = scope Dictionary<uint32, GroupSection>();
		MapSectionsToGroups(groups, map);
		for (let group in groups)
		{
			Object!("Group");
			W.Number("Name", group.mName, group.mShName);
			W.Number("Index", group.mIndex);
			W.Number("Link", group.mLink);
			W.Number("Info", group.mInfo);
			W.Hex("Type", group.TypeName, group.mType);
			W.Text("Signature", group.mSignature);
			Array!("Section(s) in group");
			for (let member in group.mMembers)
			{
				CheckGroupMember(group, member.index, map);
				W.StartLine().Write(member.name).Write(" (").Dec(member.index).Write(")\n");
			}
		}
		if (groups.IsEmpty)
			W.Text("There are no group sections in the file.");
	}

	// Relocations.

	public override void PrintRelocations()
	{
		Array!("Relocations");
		for (let section in Sections)
		{
			if (!IsRelocationSection(section))
				continue;
			let name = PrintableName(section);
			Object!(Text("Section ({}) {}", section.mIndex, name));
			PrintRelocationsOf(section);
		}
	}

	protected override void PrintReloc(ELFReloc reloc, RelSymbol target)
	{
		var name = target.name;
		if (name.IsEmpty)
			name = (target.symbol != null) ? "<null>" : "-";
		let type = RelocTypeName(reloc.mType);
		let addend = mELF.Wrap((uint64)reloc.mAddend);
		if (!mExpandRelocs)
		{
			W.StartLine().HexNumber(reloc.mOffset).Write(' ').Write(type).Write(' ').Write(name);
			if (reloc.mHasAddend)
				OS.Write(' ').HexNumber(addend);
			OS.Write('\n');
			return;
		}
		Object!("Relocation");
		W.Hex("Offset", reloc.mOffset);
		W.Number("Type", type, reloc.mType);
		W.Number("Symbol", name, reloc.mSymbol);
		if (reloc.mHasAddend)
			W.Hex("Addend", addend);
	}

	public override void PrintDynamicRelocations()
	{
		Object!("Dynamic Relocations");
		PrintDynamicRelocationTables();
	}

	public override void PrintSectionHeaders()
	{
		Array!("Sections");
		let withRelocations = mCommand.Has("section-relocations"), withSymbols = mCommand.Has("section-symbols"), withData = mCommand.Has("section-data");
		let known = scope List<EnumEntry>();
		SectionFlags(known);
		// The symbols of each section, so that not every section goes through all of them.
		Dictionary<uint32, List<uint32>> symbolsOf = null;
		defer { if (symbolsOf != null) DeleteDictionaryAndValues!(symbolsOf); }
		for (let section in Sections)
		{
			Object!("Section");
			W.Number("Index", section.mIndex);
			W.Number("Name", PrintableName(section), section.mName);
			W.Hex("Type", mELF.SectionTypeName(section.mType), section.mType);
			PrintSectionFlags(section.mFlags, known);
			W.Hex("Address", section.mAddr);
			W.Hex("Offset", section.mOffset);
			W.Number("Size", section.mSize);
			W.Number("Link", section.mLink);
			W.Number("Info", section.mInfo);
			W.Number("AddressAlignment", section.mAddrAlign);
			W.Number("EntrySize", section.mEntSize);
			if (withRelocations)
			{
				Array!("Relocations");
				PrintRelocationsOf(section);
			}
			if (withSymbols)
			{
				Array!("Symbols");
				if (mSymtabSection != null)
				{
					let symtab = mSymtabSection.Value;
					let strings = Unwrap(mELF.StringTableForSymtab(symtab));
					let shndx = ShndxOf(symtab);
					let symbols = Unwrap(mELF.Symbols(symtab));
					if (symbolsOf == null)
					{
						symbolsOf = new .();
						for (uint64 i < symbols.mCount)
						{
							let owner = Unwrap(mELF.SectionOf(symbols[i], shndx));
							if (owner == null)
								continue;
							if (symbolsOf.TryAdd(owner.Value.mIndex, ?, let list))
								*list = new .();
							(*list).Add((.)i);
						}
					}
					if (symbolsOf.TryGetValue(section.mIndex, let indices))
					{
						for (let index in indices)
							PrintSymbol(symbols[index], shndx, strings, false, false, false);
					}
				}
			}
			if (withData && (section.mType != ELF.SHT_NOBITS))
				W.Binary("SectionData", "", Unwrap(mELF.Contents(section)), true);
		}
	}

	/// Flags of 64 bits, unlike all others.
	void PrintSectionFlags(uint64 flags, List<EnumEntry> known)
	{
		let set = scope List<EnumEntry>();
		for (let entry in known)
		{
			if ((entry.mValue != 0) && ((flags & entry.mValue) == entry.mValue))
				set.Add(entry);
		}
		W.FlagList("Flags", flags, set);
	}

	// Symbols.

	protected override void PrintSymbolSection(ELFSymbol symbol, ELFWords shndx)
	{
		StringView special;
		if (symbol.IsUndefined)
			special = "Undefined";
		else if (symbol.IsProcessorSpecific)
			special = "Processor Specific";
		else if (symbol.IsOSSpecific)
			special = "Operating System Specific";
		else if (symbol.mShndx == ELF.SHN_ABS)
			special = "Absolute";
		else if (symbol.IsCommon)
			special = "Common";
		else if (symbol.IsReserved && (symbol.mShndx != ELF.SHN_XINDEX))
			special = "Reserved";
		else
		{
			switch (SymbolSectionIndex(symbol, shndx))
			{
			case .Err(let error):
				Warn(error);
				W.Hex("Section", "Reserved", ELF.SHN_XINDEX);
			case .Ok(let index):
				StringView name = "<?>";
				switch (SymbolSectionName(index))
				{
				case .Ok(out name):
				case .Err(let error):
					if (!Sections.IsEmpty)
						Warn(error);
				}
				W.Hex("Section", name, index);
			}
			return;
		}
		W.Hex("Section", special, symbol.mShndx);
	}

	protected override void PrintSymbol(ELFSymbol symbol, ELFWords shndx, StringView? strings, bool isDynamic, bool usesOther, bool extraInfo)
	{
		let name = FullSymbolName(symbol, shndx, strings, isDynamic);
		Object!("Symbol");
		W.Number("Name", name, symbol.mName);
		W.Hex("Value", symbol.mValue);
		W.Number("Size", symbol.mSize);
		W.Enum("Binding", symbol.Binding, ELFEnums.cElfSymbolBindings);
		W.Enum("Type", symbol.Type, SymbolTypes(symbol));
		if (symbol.mOther == 0)
			W.Number("Other", 0);
		else
		{
			let flags = scope List<EnumEntry>();
			OtherFlags(symbol, flags);
			W.Flags("Other", symbol.mOther, flags, 3);
		}
		PrintSymbolSection(symbol, shndx);
	}

	public override void PrintSymbols(bool printSymbols, bool printDynamic, bool extraInfo)
	{
		if (printSymbols)
		{
			Array!("Symbols");
			PrintSymbolTable(false, extraInfo);
		}
		if (printDynamic)
		{
			Array!("DynamicSymbols");
			PrintSymbolTable(true, extraInfo);
		}
	}

	public override void PrintDynamicTable()
	{
		if (mDynamic.IsEmpty)
			return;
		W.StartLine().Write("DynamicSection [ (").Dec((.)mDynamic.Count).Write(" entries)\n");
		let width = MaxDynamicTagSize();
		W.StartLine().Write("  Tag").Indent(AddressDigits).Write("Type").Indent(width - 3).Write("Name/Value\n");
		for (let entry in mDynamic)
		{
			let value = DynamicEntryText(entry);
			W.StartLine().Write("  0x").HexDigits(mELF.Wrap((uint64)entry.mTag), AddressDigits, true).Write(' ').Left(TagName(entry.mTag), width).Write(' ').Write(value).Write('\n');
		}
		W.StartLine().Write("]\n");
	}

	public override void PrintProgramHeaders(bool printHeaders, Mapping mapping)
	{
		// This style has no output for the mapping.
		if (printHeaders)
			PrintSegments();
	}

	void PrintSegments()
	{
		Array!("ProgramHeaders");
		switch (mELF.Segments())
		{
		case .Err(let error): Warn("unable to dump program headers: {}", error);
		case .Ok(let segments):
			for (let segment in segments)
			{
				Object!("ProgramHeader");
				let type = SegmentTypeName(Machine, segment.mType);
				W.Hex("Type", type.IsEmpty ? "Unknown" : type, segment.mType);
				W.Hex("Offset", segment.mOffset);
				W.Hex("VirtualAddress", segment.mVAddr);
				W.Hex("PhysicalAddress", segment.mPAddr);
				W.Number("FileSize", segment.mFileSize);
				W.Number("MemSize", segment.mMemSize);
				W.Flags("Flags", segment.mFlags, ELFEnums.cElfSegmentFlags);
				W.Number("Alignment", segment.mAlign);
			}
		}
	}

	// Versions.

	protected override void PrintNoVersionSection(StringView label)
	{
		Array!(label);
	}

	protected override void PrintVersionSymbols(ELFSection section)
	{
		Array!("VersionSymbols");
		switch (VersionTable(section, let symbols, let strings, let symtab))
		{
		case .Err(let error): Warn(error);
		case .Ok(let versions):
			if (strings.IsEmpty || (symbols.mCount == 0) || (symbols.mCount != versions.mCount))
				return;
			let shndx = ShndxOf(symtab);
			for (uint64 i < symbols.mCount)
			{
				Object!("Symbol");
				W.Number("Version", versions[i] & ELF.VERSYM_VERSION);
				W.Text("Name", FullSymbolName(symbols[i], shndx, strings, true));
			}
		}
	}

	protected override void PrintVersionDefinitions(ELFSection section)
	{
		Array!("VersionDefinitions");
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		if (mELF.VersionDefinitions(section, versions, auxes) case .Err(let error))
		{
			Warn(error);
			return;
		}
		for (let version in versions)
		{
			Object!("Definition");
			W.Number("Version", version.mVersion);
			W.Flags("Flags", version.mFlags, ELFEnums.cSymVersionFlags);
			W.Number("Index", version.mIndex);
			W.Number("Hash", version.mHash);
			W.Text("Name", version.mName);
			let names = scope List<StringView>();
			for (int i < version.mAuxCount)
				names.Add(auxes[version.mFirstAux + i].mName);
			W.Strings("Predecessors", names);
		}
	}

	protected override void PrintVersionDependencies(ELFSection section)
	{
		Array!("VersionRequirements");
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		if (mELF.VersionDependencies(section, versions, auxes, mWarn) case .Err(let error))
		{
			Warn(error);
			return;
		}
		for (let version in versions)
		{
			Object!("Dependency");
			W.Number("Version", version.mVersion);
			W.Number("Count", version.mCount);
			W.Text("FileName", version.mName);
			Array!("Entries");
			for (int i < version.mAuxCount)
			{
				let aux = auxes[version.mFirstAux + i];
				Object!("Entry");
				W.Number("Hash", aux.mHash);
				W.Flags("Flags", aux.mFlags, ELFEnums.cSymVersionFlags);
				W.Number("Index", aux.mOther);
				W.Text("Name", aux.mName);
			}
		}
	}

	// The rest.

	protected override void PrintHistogramStats(uint64 buckets, uint64 total, List<uint64> count, bool isGnu)
	{
		Object!(isGnu ? "GnuHashHistogram" : "HashHistogram");
		W.Number("TotalBuckets", buckets);
		Array!(isGnu ? "Buckets" : "Chains");
		uint64 covered = 0;
		for (let number in count)
		{
			let length = (uint64)@number.Index;
			covered += number * length;
			Object!(isGnu ? "Bucket" : "Chain");
			W.Number("Length", length);
			W.Number("Count", number);
			// Upstream computes with 32 bits.
			W.StartLine().Write("Percentage: ").Fixed1((float)(number * 100.0) / (float)buckets, 5).Write('\n');
			W.StartLine().Write("Coverage: ").Fixed1((float)(covered * 100.0) / (float)total, 5).Write('\n');
		}
	}

	public override void PrintCGProfile()
	{
		let pairs = scope List<(ELFSection section, ELFSection? relocs)>();
		if (mELF.SectionAndRelocations(scope (section) => section.mType == ELF.SHT_LLVM_CALL_GRAPH_PROFILE, pairs) case .Err(let error))
		{
			Warn("unable to get CG Profile section(s): {}", error);
			return;
		}
		for (let pair in pairs)
		{
			ELFWords weights;
			switch (mELF.ContentsRange(pair.section, 8))
			{
			case .Err(let reason):
				Warn("unable to load the SHT_LLVM_CALL_GRAPH_PROFILE section: {}", reason);
				return;
			case .Ok(let range): weights = .(mELF, range.start, range.count, 8);
			}
			let relocs = scope List<ELFReloc>();
			bool hasSymbols = false;
			if (pair.relocs == null)
				Warn("relocation section for a call graph section doesn't exist");
			else if (mELF.Relocations(pair.relocs.Value, relocs) case .Err(let reason))
				Warn("unable to load relocations for SHT_LLVM_CALL_GRAPH_PROFILE section: {}", reason);
			else if ((uint64)relocs.Count != weights.mCount * 2)
				Warn("number of from/to pairs does not match number of frequencies");
			else
				hasSymbols = true;
			Array!("CGProfile");
			for (uint64 i < weights.mCount)
			{
				Object!("CGProfileEntry");
				if (hasSymbols)
				{
					let from = relocs[(int)i * 2].mSymbol, to = relocs[(int)i * 2 + 1].mSymbol;
					W.Number("From", StaticSymbolName(from), from);
					W.Number("To", StaticSymbolName(to), to);
				}
				W.Number("Weight", weights[i]);
			}
		}
	}

	public override void PrintAddrsig()
	{
		Array!("Addrsig");
		if (mAddrsigSection == null)
			return;
		let symbols = scope List<uint64>();
		if (AddrsigSymbols(symbols) case .Err(let error))
		{
			Warn(error);
			return;
		}
		for (let symbol in symbols)
			W.Number("Sym", StaticSymbolName((.)symbol), symbol);
	}

	public override void PrintLinkerOptions()
	{
		Array!("LinkerOptions");
		for (let section in Sections)
		{
			if (section.mType != ELF.SHT_LLVM_LINKER_OPTIONS)
				continue;
			Span<uint8> content;
			switch (mELF.Contents(section))
			{
			case .Err(let error):
				Warn("unable to read the content of the SHT_LLVM_LINKER_OPTIONS section: {}", error);
				continue;
			case .Ok(out content):
			}
			if (content.IsEmpty)
				continue;
			if (content[content.Length - 1] != 0)
			{
				Warn("SHT_LLVM_LINKER_OPTIONS section at index {} is broken: the content is not null-terminated", section.mIndex);
				continue;
			}
			let strings = scope List<StringView>();
			for (let part in StringView((char8*)content.Ptr, content.Length - 1).Split('\0'))
				strings.Add(part);
			if (strings.Count % 2 != 0)
			{
				Warn("SHT_LLVM_LINKER_OPTIONS section at index {} is broken: an incomplete key-value pair was found. The last possible key was: \"{}\"", section.mIndex, strings.Back);
				continue;
			}
			for (int i = 0; i < strings.Count; i += 2)
				W.Text(strings[i], strings[i + 1]);
		}
	}

	public override void PrintDependentLibraries()
	{
		Array!("DependentLibs");
		ForEachDependentLibrary(scope (section) => {}, scope (name, offset) => W.Text(name));
	}

	public override void PrintStackSizes()
	{
		Array!("StackSizes");
		PrintAllStackSizes(scope () => {});
	}

	protected override void PrintStackSizeEntry(uint64 size, List<StringView> names)
	{
		Object!("Entry");
		W.Strings("Functions", names);
		W.Hex("Size", size);
	}

	// Mips.

	protected override void PrintMipsGOT(MipsGOT got)
	{
		void PrintEntry(uint64 i)
		{
			W.Hex("Address", got.GotAddress(i));
			W.SNumber("Access", got.GotOffset(i));
			W.Hex("Initial", got.mGot[i]);
		}
		Object!(got.mIsStatic ? "Static GOT" : "Primary GOT");
		W.Hex("Canonical gp value", got.GP);
		{
			Array!("Reserved entries");
			{
				Object!("Entry");
				PrintEntry(0);
				W.Text("Purpose", "Lazy resolver");
			}
			if (got.HasModulePointer)
			{
				Object!("Entry");
				PrintEntry(1);
				W.Text("Purpose", "Module pointer (GNU extension)");
			}
		}
		{
			Array!("Local entries");
			for (uint64 i = got.FirstLocal; i < got.EndLocal; i++)
			{
				Object!("Entry");
				PrintEntry(i);
			}
		}
		if (got.mIsStatic)
			return;
		{
			Array!("Global entries");
			for (uint64 i = got.mLocalCount; i < got.EndGlobal; i++)
			{
				Object!("Entry");
				PrintEntry(i);
				let symbol = got.GotSymbol(i);
				PrintGotSymbol(symbol, DynamicShndx, mDynamicStrings);
			}
		}
		W.Number("Number of TLS and multi-GOT entries", got.OtherCount);
	}

	void PrintGotSymbol(ELFSymbol symbol, ELFWords shndx, StringView strings)
	{
		W.Hex("Value", symbol.mValue);
		W.Enum("Type", symbol.Type, cElfSymbolTypes);
		PrintSymbolSection(symbol, shndx);
		W.Number("Name", FullSymbolName(symbol, shndx, strings, true), symbol.mName);
	}

	protected override void PrintMipsPLT(MipsGOT got)
	{
		void PrintEntry(uint64 i)
		{
			W.Hex("Address", got.PltAddress(i));
			W.Hex("Initial", got.mPlt[i]);
		}
		Object!("PLT GOT");
		{
			Array!("Reserved entries");
			{
				Object!("Entry");
				PrintEntry(0);
				W.Text("Purpose", "PLT lazy resolver");
			}
			if (got.mPlt.mCount >= 2)
			{
				Object!("Entry");
				PrintEntry(1);
				W.Text("Purpose", "Module pointer");
			}
		}
		Array!("Entries");
		for (uint64 i = 2; i < got.mPlt.mCount; i++)
		{
			Object!("Entry");
			PrintEntry(i);
			PrintGotSymbol(Unwrap(got.PltSymbol(i)), DynamicShndx, got.mPltStrings);
		}
	}

	protected override void PrintMipsABIFlags()
	{
		switch (ReadMipsABIFlags())
		{
		case .Err(let error): Warn(error);
		case .Ok(let found):
			if (found == null)
			{
				W.Text("There is no .MIPS.abiflags section in the file.");
				return;
			}
			let flags = found.Value;
			Object!("MIPS ABI Flags");
			W.Number("Version", flags.mVersion);
			W.StartLine().Write("ISA: MIPS").Dec(flags.mISALevel);
			if (flags.mISARevision > 1)
				OS.Write('r').Dec(flags.mISARevision);
			OS.Write('\n');
			W.Enum("ISA Extension", flags.mISAExtension, ELFEnums.cElfMipsISAExtType);
			W.Flags("ASEs", flags.mASEs, ELFEnums.cElfMipsASEFlags);
			W.Enum("FP ABI", flags.mFPABI, ELFEnums.cElfMipsFpABIType);
			W.SNumber("GPR size", MipsABIFlags.RegisterSize(flags.mGPRSize));
			W.SNumber("CPR1 size", MipsABIFlags.RegisterSize(flags.mCPR1Size));
			W.SNumber("CPR2 size", MipsABIFlags.RegisterSize(flags.mCPR2Size));
			W.Flags("Flags 1", flags.mFlags1, ELFEnums.cElfMipsFlags1);
			W.Hex("Flags 2", flags.mFlags2);
		}
	}
}
