// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-objdump/llvm-objdump.cpp and ELFDump.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blobjdump;

/// Prints the parts of one ELF file.
class ObjectDumper
{
	ELFObjectFile mObject;
	ELFFile mELF;
	StringView mArchiveName;
	CommandLine mCommand;
	OutStream mStream;
	/// The digits of an address.
	public int mDigits;
	/// Warnings of a kind that is only shown once.
	HashSet<String> mWarnings = new .() ~ DeleteContainerAndItems!(_);

	public this(ELFObjectFile object, StringView archiveName, CommandLine command)
	{
		mObject = object;
		mELF = object.mELF;
		mArchiveName = archiveName;
		mCommand = command;
		mStream = command.mOut;
		mDigits = object.BytesInAddress * 2;
	}

	void Warn(StringView message) => mCommand.Warning(scope String()..Append("'", mObject.mName, "': ", message));

	/// Returns false if the warning was there already.
	bool WarnOnce(StringView message)
	{
		if (!mWarnings.TryAddAlt(message, let entry))
			return false;
		*entry = new String(message);
		Warn(message);
		return true;
	}

	[NoReturn]
	void Fail(StringView message, bool inArchive = false)
	{
		let text = scope String();
		if (inArchive && !mArchiveName.IsEmpty)
			text.Append(mArchiveName, "(", mObject.mName, "): ", message);
		else
			text.Append("'", mObject.mName, "': ", message);
		mCommand.Fail(text);
	}

	mixin Check(var result, bool inArchive = false)
	{
		if (result case .Err(let error))
			Fail(error, inArchive);
		result.Value
	}

	/// The sections that the --section options allow, with their indices in the output.
	void SelectSections(List<(ELFSection section, uint64 index)> selected)
	{
		uint64 index = uint64.MaxValue;
		if (!(mELF.Sections() case .Ok(let sections)))
			return;
		for (let section in sections)
		{
			let isSelected = Program.IsSelected(mObject, section, let isCounted);
			if (isCounted)
				index &+= 1;
			if (isSelected)
				selected.Add((section, index));
		}
	}

	public void CheckAddresses(uint64 start, uint64 stop, bool hasStart, bool hasStop)
	{
		if (mObject.IsRelocatable)
			return;
		if (mELF.Sections() case .Ok(let sections))
		{
			for (let section in sections)
			{
				if (((section.mFlags & ELF.SHF_ALLOC) != 0) && (start < section.mAddr &+ section.mSize) && (stop > section.mAddr))
					return;
			}
		}
		let text = scope String();
		if (!hasStart)
			text.AppendF("no section has address less than 0x{:X} specified by --stop-address", stop);
		else if (!hasStop)
			text.AppendF("no section has address greater than or equal to 0x{:X} specified by --start-address", start);
		else
			text.AppendF("no section overlaps the range [0x{:X},0x{:X}) specified by --start-address/--stop-address", start, stop);
		Warn(text);
	}

	// Sections.

	uint64 LoadAddress(ELFSection section, Span<ELFSegment> segments)
	{
		for (let segment in segments)
		{
			if ((segment.mType == ELF.PT_LOAD) && mELF.IsSectionInSegment(segment, section))
				return section.mAddr &- segment.mVAddr &+ segment.mPAddr;
		}
		return section.mAddr;
	}

	public void PrintSectionHeaders(uint64 adjustVMA, bool showsLMA)
	{
		if ((mELF.Sections() case .Ok(let sections)) && sections.IsEmpty)
			mELF.CreateFakeSections();
		let selected = scope List<(ELFSection section, uint64 index)>();
		SelectSections(selected);
		int nameWidth = 13;
		for (let item in selected)
			nameWidth = Math.Max(nameWidth, Check!(mELF.SectionName(item.section)).Length);
		var hasLMA = showsLMA;
		Span<ELFSegment> segments = default;
		if (!selected.IsEmpty)
			segments = Check!(mELF.Segments());
		for (let item in selected)
			hasLMA |= item.section.mAddr != LoadAddress(item.section, segments);

		mStream.Write("\nSections:\nIdx ").Left("Name", nameWidth).Write(" Size     ").Left("VMA", mDigits);
		if (hasLMA)
			mStream.Write(' ').Left("LMA", mDigits);
		mStream.Write(" Type\n");
		for (let item in selected)
		{
			let section = item.section;
			var address = section.mAddr;
			if ((section.mFlags & ELF.SHF_ALLOC) != 0)
				address &+= adjustVMA;
			mStream.DecRight(item.index, 3).Write(' ').Left(Check!(mELF.SectionName(section)), nameWidth).Write(' ').HexDigits(section.mSize, 8).Write(' ')
				.HexDigits(address, mDigits).Write(' ');
			if (hasLMA)
				mStream.HexDigits(LoadAddress(section, segments), mDigits).Write(' ');
			var separator = "";
			void Type(bool isType, StringView name)
			{
				if (!isType)
					return;
				mStream.Write(separator).Write(name);
				separator = ", ";
			}
			Type(ELFObjectFile.IsText(section), "TEXT");
			Type(ELFObjectFile.IsData(section), "DATA");
			Type(ELFObjectFile.IsBSS(section), "BSS");
			Type(mObject.IsDebugSection(section), "DEBUG");
			mStream.Write('\n');
		}
	}

	public void PrintContents()
	{
		let selected = scope List<(ELFSection section, uint64 index)>();
		SelectSections(selected);
		for (let item in selected)
		{
			let section = item.section;
			let name = Check!(mELF.SectionName(section));
			if (section.mSize == 0)
				continue;
			mStream.Write("Contents of section ").Write(name).Write(":\n");
			if (ELFObjectFile.IsBSS(section))
			{
				mStream.Write("<skipping contents of bss section at [").HexDigits(section.mAddr, 4).Write(", ").HexDigits(section.mAddr &+ section.mSize, 4).Write(")>\n");
				continue;
			}
			let contents = Check!(mObject.SectionContents(section));
			for (int start = 0; start < contents.Length; start += 16)
			{
				let line = contents.Slice(start, Math.Min(16, contents.Length - start));
				mStream.Write(' ').HexDigits(section.mAddr &+ (uint64)start, 4).Write(' ');
				for (int i < 16)
				{
					if ((i != 0) && (i % 4 == 0))
						mStream.Write(' ');
					if (i < line.Length)
						mStream.HexDigits(line[i], 2);
					else
						mStream.Write("  ");
				}
				mStream.Write("  ").Printable(line).Write('\n');
			}
		}
	}

	// Symbols.

	public void PrintSymbols(bool isDynamic, uint64 adjustVMA, uint64 start, uint64 stop)
	{
		mStream.Write(isDynamic ? "\nDYNAMIC SYMBOL TABLE:\n" : "\nSYMBOL TABLE:\n");
		let versions = scope List<(StringView name, bool isVerDef)>();
		if (isDynamic && (mObject.ReadDynsymVersions(versions) case .Err(let error)))
		{
			Warn(error);
			versions.Clear();
		}
		let table = isDynamic ? mObject.mDynSym : mObject.mSymtab;
		for (uint32 i = 1; i < mObject.SymbolCount(table); i++)
		{
			switch (mObject.GetSymbol(table.Value, i))
			{
			case .Ok(let symbol): PrintSymbol(table.Value, symbol, versions, isDynamic, adjustVMA, start, stop);
			case .Err(let error):
				// What is wrong with the whole table is wrong for all of the symbols, and there can be billions of them.
				if (!WarnOnce(error))
					return;
			}
		}
	}

	void PrintSymbol(ELFSection table, ELFSymbol symbol, List<(StringView name, bool isVerDef)> versions, bool isDynamic, uint64 adjustVMA, uint64 start, uint64 stop)
	{
		uint64 address;
		switch (mObject.SymbolAddress(table, symbol))
		{
		case .Ok(out address):
		case .Err(let error):
			WarnOnce(error);
			return;
		}
		let section = Check!(mObject.SymbolSection(table, symbol), true);
		if ((section != null) && ((section.Value.mFlags & ELF.SHF_ALLOC) != 0))
			address &+= adjustVMA;
		if ((address < start) || (address > stop))
			return;
		let flags = Check!(mObject.Flags(table, symbol), true);
		StringView name = "";
		if ((symbol.Type == ELF.STT_SECTION) && (section != null))
		{
			if (mELF.SectionName(section.Value) case .Ok(let found))
				name = found;
		}
		else
			name = Check!(mObject.SymbolName(table, symbol), true);

		let isWeak = flags.HasFlag(.Weak), isAbsolute = flags.HasFlag(.Absolute), isCommon = flags.HasFlag(.Common);
		char8 place = ' ';
		if (((section != null) || isAbsolute) && !isWeak)
			place = flags.HasFlag(.Global) ? 'g' : 'l';
		if (symbol.Binding == ELF.STB_GNU_UNIQUE)
			place = 'u';
		char8 kind = ' ';
		switch (symbol.Type)
		{
		case ELF.STT_FILE: kind = 'f';
		case ELF.STT_FUNC: kind = 'F';
		case ELF.STT_OBJECT, ELF.STT_COMMON: kind = 'O';
		default:
		}
		mStream.HexDigits(address, mDigits).Write(' ').Write(place).Write(isWeak ? 'w' : ' ').Write("  ").Write((symbol.Type == ELF.STT_GNU_IFUNC) ? 'i' : ' ')
			.Write(isDynamic ? 'D' : ((symbol.Type == ELF.STT_SECTION) || (symbol.Type == ELF.STT_FILE)) ? 'd' : ' ').Write(kind).Write(' ');
		if (isAbsolute)
			mStream.Write("*ABS*");
		else if (isCommon)
			mStream.Write("*COM*");
		else if (section == null)
			mStream.Write("*UND*");
		else
			mStream.Write(Check!(mELF.SectionName(section.Value)));
		mStream.Write('\t').HexDigits(isCommon ? symbol.mValue : symbol.mSize, mDigits);
		if (!versions.IsEmpty)
		{
			let text = scope String();
			if (symbol.mIndex <= versions.Count)
			{
				let version = versions[symbol.mIndex - 1];
				if (!version.name.IsEmpty)
					text.Append(version.isVerDef ? " " : "(", version.name, version.isVerDef ? "" : ")");
			}
			mStream.Write(' ').Left(text, 12);
		}
		switch (symbol.mOther)
		{
		case ELF.STV_DEFAULT:
		case ELF.STV_INTERNAL: mStream.Write(" .internal");
		case ELF.STV_HIDDEN: mStream.Write(" .hidden");
		case ELF.STV_PROTECTED: mStream.Write(" .protected");
		default: mStream.Write(" 0x").HexDigits(symbol.mOther, 2);
		}
		mStream.Write(' ').Write(name).Write('\n');
	}

	// Relocations.

	void WriteRelocationHeader()
	{
		mStream.Left("OFFSET", mDigits).Write(' ').Left("TYPE", 24).Write(" VALUE\n");
	}

	void WriteRelocation(uint64 address, StringView type, StringView value)
	{
		mStream.HexDigits(address, mDigits).Write(' ').Left(type, 24).Write(' ').Write(value).Write('\n');
	}

	public void PrintRelocations(uint64 start, uint64 stop)
	{
		let selected = scope List<(ELFSection section, uint64 index)>();
		SelectSections(selected);
		let targets = scope List<(ELFSection target, List<ELFSection> sources)>();
		let places = scope Dictionary<uint32, int>();
		defer
		{
			for (let item in targets)
				delete item.sources;
		}
		for (let item in selected)
		{
			let section = item.section;
			if (((section.mFlags & ELF.SHF_ALLOC) != 0) || !mObject.HasRelocations(section))
				continue;
			// Tables that exist but have no entries have no heading.
			if (section.mType == ELF.SHT_CREL)
			{
				let relocs = scope List<ELFReloc>();
				if ((mObject.SectionRelocations(section, relocs) case .Ok) && relocs.IsEmpty)
					continue;
			}
			ELFSection target = default;
			switch (mObject.RelocatedSection(section))
			{
			case .Ok(let found): target = found.Value;
			case .Err(let error): Fail(scope String()..AppendF("section ({}): unable to get a relocation target: {}", item.index, error));
			}
			if (places.TryAdd(target.mIndex, targets.Count))
				targets.Add((target, new .()));
			targets[places[target.mIndex]].sources.Add(section);
		}
		let relocs = scope List<ELFReloc>();
		let type = scope String();
		let value = scope String();
		for (let item in targets)
		{
			mStream.Write("\nRELOCATION RECORDS FOR [").Write(Check!(mELF.SectionName(item.target))).Write("]:\n");
			WriteRelocationHeader();
			for (let section in item.sources)
			{
				relocs.Clear();
				if (mObject.SectionRelocations(section, relocs) case .Err(let error))
				{
					if (section.mType != ELF.SHT_CREL)
						Fail(error);
					WarnOnce(error);
					continue;
				}
				StringView vendor = "";
				uint64 vendorOffset = 0;
				for (let reloc in relocs)
				{
					if ((reloc.mOffset < start) || (reloc.mOffset > stop))
						continue;
					type.Clear();
					mELF.AppendRelocationTypeName(reloc.mType, type);
					if (mObject.Machine == ELF.EM_RISCV)
						NameVendorRelocation(section, reloc, type, ref vendor, ref vendorOffset);
					value.Clear();
					if (mObject.RelocationValue(section, reloc, value) case .Err(let reason))
					{
						value.Clear();
						WarnOnce(reason);
					}
					WriteRelocation(reloc.mOffset, type, value);
				}
			}
		}
	}

	/// A vendor relocation of RISC-V gives a meaning to the custom type of the next one at the same place.
	void NameVendorRelocation(ELFSection section, ELFReloc reloc, String type, ref StringView vendor, ref uint64 vendorOffset)
	{
		if (reloc.mType == ELF.R_RISCV_VENDOR)
		{
			if ((reloc.mSymbol != 0) && (mELF.GetSection(section.mLink) case .Ok(let table)) && (mELF.GetSymbolEntry(table, reloc.mSymbol) case .Ok(let symbol))
				&& (mObject.SymbolName(table, symbol) case .Ok(let name)))
				vendor = name;
			vendorOffset = reloc.mOffset;
			return;
		}
		if (vendor.IsEmpty)
			return;
		if ((reloc.mOffset == vendorOffset) && (reloc.mType >= ELF.R_RISCV_CUSTOM192) && (reloc.mType <= ELF.R_RISCV_CUSTOM255))
		{
			let name = ELFFile.RISCVVendorRelocationTypeName(reloc.mType, vendor);
			if (name != "Unknown")
				type.Set(name);
		}
		vendor = "";
	}

	public void PrintDynamicRelocations()
	{
		var hasDynamic = false;
		if (mELF.Sections() case .Ok(let sections))
		{
			for (let section in sections)
				hasDynamic |= section.mType == ELF.SHT_DYNAMIC;
		}
		if (!hasDynamic)
			Fail("not a dynamic object");
		let found = scope List<ELFSection>();
		Check!(mObject.DynamicRelocationSections(found));
		if (found.IsEmpty)
			return;
		mStream.Write("\nDYNAMIC RELOCATION RECORDS\n");
		WriteRelocationHeader();
		let relocs = scope List<ELFReloc>();
		let type = scope String();
		let value = scope String();
		for (let section in found)
		{
			relocs.Clear();
			Check!(mObject.SectionRelocations(section, relocs));
			for (let reloc in relocs)
			{
				type.Clear();
				mELF.AppendRelocationTypeName(reloc.mType, type);
				value.Clear();
				Check!(mObject.RelocationValue(section, reloc, value));
				WriteRelocation(reloc.mOffset, type, value);
			}
		}
	}

	// The private headers.

	public void PrintPrivateHeaders()
	{
		PrintProgramHeaders();
		PrintDynamicSection();
		PrintVersions();
	}

	static StringView SegmentTypeName(uint32 type)
	{
		switch (type)
		{
		case ELF.PT_DYNAMIC: return " DYNAMIC ";
		case ELF.PT_GNU_EH_FRAME: return "EH_FRAME ";
		case ELF.PT_GNU_RELRO: return "   RELRO ";
		case ELF.PT_GNU_PROPERTY: return "PROPERTY ";
		case ELF.PT_GNU_STACK: return "   STACK ";
		case ELF.PT_GNU_SFRAME: return "  SFRAME ";
		case ELF.PT_INTERP: return "  INTERP ";
		case ELF.PT_LOAD: return "    LOAD ";
		case ELF.PT_NOTE: return "    NOTE ";
		case ELF.PT_OPENBSD_BOOTDATA: return "OPENBSD_BOOTDATA ";
		case ELF.PT_OPENBSD_MUTABLE: return "OPENBSD_MUTABLE ";
		case ELF.PT_OPENBSD_NOBTCFI: return "OPENBSD_NOBTCFI ";
		case ELF.PT_OPENBSD_RANDOMIZE: return "OPENBSD_RANDOMIZE ";
		case ELF.PT_OPENBSD_SYSCALLS: return "OPENBSD_SYSCALLS ";
		case ELF.PT_OPENBSD_WXNEEDED: return "OPENBSD_WXNEEDED ";
		case ELF.PT_PHDR: return "    PHDR ";
		case ELF.PT_TLS: return "    TLS ";
		default: return " UNKNOWN ";
		}
	}

	void PrintProgramHeaders()
	{
		mStream.Write("\nProgram Header:\n");
		Span<ELFSegment> segments;
		switch (mELF.Segments())
		{
		case .Err(let error):
			Warn(scope String()..Append("unable to read program headers: ", error));
			return;
		case .Ok(out segments):
		}
		void Address(StringView name, uint64 value)
		{
			mStream.Write(name).Write("0x").HexDigits(value, mDigits).Write(' ');
		}
		for (let segment in segments)
		{
			mStream.Write(SegmentTypeName(segment.mType));
			Address("off    ", segment.mOffset);
			Address("vaddr ", segment.mVAddr);
			Address("paddr ", segment.mPAddr);
			var power = 0;
			while ((power < 64) && (((segment.mAlign >> power) & 1) == 0))
				power++;
			mStream.Write("align 2**").Dec((.)power).Write('\n');
			Address("         filesz ", segment.mFileSize);
			Address("memsz ", segment.mMemSize);
			mStream.Write("flags ").Write(((segment.mFlags & ELF.PF_R) != 0) ? 'r' : '-').Write(((segment.mFlags & ELF.PF_W) != 0) ? 'w' : '-')
				.Write(((segment.mFlags & ELF.PF_X) != 0) ? 'x' : '-').Write('\n');
		}
	}

	/// The string table of the dynamic section.
	Result<StringView, StringView> DynamicStrings()
	{
		let entries = Try!(mELF.DynamicEntries());
		uint64? place = null;
		uint64 size = 0;
		for (uint64 i < entries.count)
		{
			let entry = mELF.DecodeDyn(entries.start + i * (uint64)mELF.DynSize);
			if (entry.mTag == ELF.DT_STRTAB)
				place = Try!(mELF.ToMappedOffset(entry.mValue));
			if (entry.mTag == ELF.DT_STRSZ)
				size = entry.mValue;
		}
		if ((place != null) && (size != 0))
		{
			// The upstream code trusts the size.
			let start = Math.Min(place.Value, mELF.Size);
			return StringView((char8*)mELF.mData.Ptr + (int)start, (int)Math.Min(size, mELF.Size - start));
		}
		for (let section in Try!(mELF.Sections()))
		{
			if (section.mType == ELF.SHT_DYNAMIC)
				return mELF.LinkAsStrtab(section);
		}
		return .Err("dynamic string table not found");
	}

	void PrintDynamicSection()
	{
		(uint64 start, uint64 count) entries;
		switch (mELF.DynamicEntries())
		{
		case .Err(let error):
			Warn(error);
			return;
		case .Ok(out entries):
		}
		let tag = scope String();
		int width = 0;
		for (uint64 i < entries.count)
		{
			tag.Clear();
			ELFFile.AppendDynamicTag(mObject.Machine, (.)mELF.DecodeDyn(entries.start + i * (uint64)mELF.DynSize).mTag, tag);
			width = Math.Max(width, tag.Length);
		}
		mStream.Write("\nDynamic Section:\n");
		for (uint64 i < entries.count)
		{
			let entry = mELF.DecodeDyn(entries.start + i * (uint64)mELF.DynSize);
			if (entry.mTag == ELF.DT_NULL)
				continue;
			tag.Clear();
			ELFFile.AppendDynamicTag(mObject.Machine, (.)entry.mTag, tag);
			StringView text = "";
			bool hasText = false;
			switch (entry.mTag)
			{
			case ELF.DT_NEEDED, ELF.DT_RPATH, ELF.DT_RUNPATH, ELF.DT_SONAME, ELF.DT_AUXILIARY, ELF.DT_FILTER:
				switch (DynamicStrings())
				{
				case .Err(let error): Warn(error);
				case .Ok(let strings):
					if (entry.mValue >= (.)strings.Length)
						Warn(scope String()..AppendF("invalid string table offset, string table size: 0x{:X}", strings.Length));
					else
					{
						text = ELFFile.CStr(strings, entry.mValue);
						hasText = true;
					}
				}
			default:
			}
			mStream.Write("  ").Left(tag, width).Write(' ');
			if (hasText)
				mStream.Write(text);
			else
				mStream.Write("0x").HexDigits(entry.mValue, mDigits);
			mStream.Write('\n');
		}
	}

	void PrintVersions()
	{
		let versions = scope List<ELFVersion>();
		let auxes = scope List<ELFVersionAux>();
		for (let section in Check!(mELF.Sections()))
		{
			versions.Clear();
			auxes.Clear();
			if (section.mType == ELF.SHT_GNU_verneed)
			{
				mStream.Write("\nVersion References:\n");
				if (mELF.VersionDependencies(section, versions, auxes, scope (message) => WarnOnce(message)) case .Err(let error))
				{
					Warn(error);
					continue;
				}
				for (let version in versions)
				{
					mStream.Write("  required from ").Write(version.mName).Write(":\n");
					for (int i < version.mAuxCount)
					{
						let aux = auxes[version.mFirstAux + i];
						mStream.Write("    0x").HexDigits(aux.mHash, 8).Write(" 0x").HexDigits(aux.mFlags, 2).Write(' ');
						if (aux.mOther < 10)
							mStream.Write('0');
						mStream.Dec(aux.mOther).Write(' ').Write(aux.mName).Write('\n');
					}
				}
			}
			else if (section.mType == ELF.SHT_GNU_verdef)
			{
				mStream.Write("\nVersion definitions:\n");
				if (mELF.VersionDefinitions(section, versions, auxes) case .Err(let error))
				{
					WarnOnce(error);
					continue;
				}
				for (let version in versions)
				{
					mStream.Dec(version.mIndex).Write(" 0x").HexDigits(version.mFlags, 2).Write(" 0x").HexDigits(version.mHash, 8).Write(' ').Write(version.mName).Write('\n');
					for (int i < version.mAuxCount)
						mStream.Write((i == 0) ? '\t' : ' ').Write(auxes[version.mFirstAux + i].mName);
					if (version.mAuxCount != 0)
						mStream.Write('\n');
				}
			}
		}
	}
}
