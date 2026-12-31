// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/ELFDumper.cpp: notes and memory tagging
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

extension ELFDumper
{
	delegate void StartNotes(StringView? section, uint64 offset, uint64 size, uint64 alignment);

	/// The notes of the note sections, or of the segments for core files and files without sections.
	void ForEachNote(StartNotes start, delegate Result<void, StringView>(ELFNote note) process, delegate void() finish)
	{
		void Process(uint64 offset, uint64 size, uint64 alignment, StringView place)
		{
			int index = 0;
			let result = mELF.ForEachNote(offset, size, alignment, scope [&] (note) =>
				{
					if (process(note) case .Err(let error))
						Warn("unable to read note with index {} from the {}: {}", index, place, error);
					index++;
					return .Ok;
				});
			if (result case .Err(let error))
				Warn("unable to read notes from the {}: {}", place, error);
			finish();
		}
		if ((mELF.mHeader.mType != ELF.ET_CORE) && !Sections.IsEmpty)
		{
			for (let section in Sections)
			{
				if (section.mType != ELF.SHT_NOTE)
					continue;
				StringView? name = null;
				if (mELF.SectionName(section) case .Ok(let found))
					name = found;
				start(name, section.mOffset, section.mSize, section.mAddrAlign);
				Process(section.mOffset, section.mSize, section.mAddrAlign, Describe(section));
			}
			return;
		}
		switch (mELF.Segments())
		{
		case .Err(let error): Warn("unable to read program headers to locate the PT_NOTE segment: {}", error);
		case .Ok(let segments):
			for (let segment in segments)
			{
				if (segment.mType != ELF.PT_NOTE)
					continue;
				start(null, segment.mOffset, segment.mFileSize, segment.mAlign);
				Process(segment.mOffset, segment.mFileSize, segment.mAlign, Text("PT_NOTE segment with index {}", @segment.Index));
			}
		}
	}

	StringView NoteTypeName(ELFNote note)
	{
		StringView Find(Span<(StringView, uint32)> types)
		{
			for (let type in types)
			{
				if (type.1 == note.mType)
					return type.0;
			}
			return "";
		}
		StringView FindOrCore(Span<(StringView, uint32)> types)
		{
			let name = Find(types);
			return name.IsEmpty ? Find(ELFEnums.cCoreNoteTypes) : name;
		}
		let isCore = mELF.mHeader.mType == ELF.ET_CORE;
		let owner = note.mName;
		switch (owner)
		{
		case "GNU": return Find(ELFEnums.cGNUNoteTypes);
		case "FreeBSD": return isCore ? FindOrCore(ELFEnums.cFreeBSDCoreNoteTypes) : Find(ELFEnums.cFreeBSDNoteTypes);
		case "AMD": return Find(ELFEnums.cAMDNoteTypes);
		case "AMDGPU": return Find(ELFEnums.cAMDGPUNoteTypes);
		case "LLVMOMPOFFLOAD": return Find(ELFEnums.cLLVMOMPOFFLOADNoteTypes);
		case "Android": return Find(ELFEnums.cAndroidNoteTypes);
		}
		if (!isCore)
			return Find(ELFEnums.cGenericNoteTypes);
		if (owner.StartsWith("NetBSD-CORE"))
			return FindOrCore(ELFEnums.cNetBSDCoreNoteTypes);
		if (owner.StartsWith("OpenBSD"))
			return FindOrCore(ELFEnums.cOpenBSDCoreNoteTypes);
		return Find(ELFEnums.cCoreNoteTypes);
	}

	public void PrintNotes()
	{
		bool isFirst = true;
		if (!mIsGNU)
			W.ArrayBegin("NoteSections");
		ForEachNote(scope [&] (section, offset, size, alignment) =>
			{
				if (mIsGNU)
				{
					if (!isFirst)
						OS.Write('\n');
					isFirst = false;
					OS.Write("Displaying notes found ");
					if (section != null)
						OS.Write("in: ").Write(section.Value).Write('\n');
					else
						OS.Write("at file offset ").Hex(offset, 10).Write(" with length ").Hex(size, 10).Write(":\n");
					OS.Write("  Owner                Data size \tDescription\n");
					return;
				}
				W.ObjectBegin("NoteSection");
				W.Text("Name", section ?? "<?>");
				W.Hex("Offset", offset);
				W.Hex("Size", size);
				W.ArrayBegin("Notes");
			}, scope => PrintNote, scope () =>
			{
				if (mIsGNU)
					return;
				W.ArrayEnd();
				W.ObjectEnd();
			});
		if (!mIsGNU)
			W.ArrayEnd();
	}

	/// A line with one fact about a note.
	void NoteFact(StringView label, StringView value)
	{
		if (mIsGNU)
			OS.Write("    ").Write(label).Write(": ").Write(value).Write('\n');
		else
			W.Text(label, value);
	}

	Result<void, StringView> PrintNote(ELFNote note)
	{
		let type = NoteTypeName(note);
		if (mIsGNU)
		{
			OS.Write("  ").Left(note.mName, 20).Write(' ').Hex((.)note.mDesc.Length, 10).Write('\t');
			if (type.IsEmpty)
				OS.Write("Unknown note type: (").Hex(note.mType, 10).Write(")\n");
			else
				OS.Write(type).Write('\n');
		}
		else
		{
			W.ObjectBegin();
			W.Text("Owner", note.mName);
			W.Hex("Data size", (.)note.mDesc.Length);
			W.StartLine().Write("Type: ");
			if (type.IsEmpty)
				OS.Write("Unknown (").Hex(note.mType, 10).Write(")\n");
			else
				OS.Write(type).Write('\n');
		}
		let result = PrintNoteContent(note);
		if ((result case .Ok(let isDone)) && !isDone && !note.mDesc.IsEmpty)
		{
			if (mIsGNU)
			{
				OS.Write("   description data:");
				for (let byte in note.mDesc)
					OS.Write(' ').HexDigits(byte, 2);
				OS.Write('\n');
			}
			else
				W.Binary("Description data", "", note.mDesc, true);
		}
		if (!mIsGNU)
			W.ObjectEnd();
		Try!(result);
		return .Ok;
	}

	/// Whether there is no need to show the bytes.
	Result<bool, StringView> PrintNoteContent(ELFNote note)
	{
		let desc = note.mDesc;
		let text = StringView((char8*)desc.Ptr, desc.Length);
		switch (note.mName)
		{
		case "GNU": return PrintGNUNote(note);
		case "FreeBSD": return (mELF.mHeader.mType != ELF.ET_CORE) && PrintFreeBSDNote(note);
		case "AMD": return PrintAMDNote(note);
		case "AMDGPU":
			if (note.mType == ELF.NT_AMDGPU_METADATA)
				Fail("AMDGPU metadata notes are not supported");
			return false;
		case "LLVMOMPOFFLOAD":
			switch (note.mType)
			{
			case ELF.NT_LLVM_OPENMP_OFFLOAD_VERSION: NoteFact("Version", text);
			case ELF.NT_LLVM_OPENMP_OFFLOAD_PRODUCER: NoteFact("Producer", text);
			case ELF.NT_LLVM_OPENMP_OFFLOAD_PRODUCER_VERSION: NoteFact("Producer version", text);
			default: return false;
			}
			return true;
		case "CORE":
			if (note.mType != ELF.NT_FILE)
				return false;
			Try!(PrintCoreNote(desc));
			return true;
		case "Android": return PrintAndroidNote(note.mType, desc);
		default: return false;
		}
	}

	bool PrintGNUNote(ELFNote note)
	{
		let desc = note.mDesc;
		switch (note.mType)
		{
		case ELF.NT_GNU_ABI_TAG:
			let words = DataExtractor(desc, mELF.mIsLE);
			if (desc.Length < 16)
			{
				if (mIsGNU)
					OS.Write("    <corrupt GNU_ABI_TAG>\n");
				else
					W.Text("ABI", "<corrupt GNU_ABI_TAG>");
				return mIsGNU;
			}
			uint64 offset = 0;
			let os = words.U32(ref offset), major = words.U32(ref offset), minor = words.U32(ref offset), patch = words.U32(ref offset);
			let names = StringView[?]("Linux", "Hurd", "Solaris", "FreeBSD", "NetBSD", "Syllable");
			let name = (os < names.Count) ? names[os] : "Unknown";
			let version = Text("{}.{}.{}", major, minor, patch);
			if (mIsGNU)
				OS.Write("    OS: ").Write(name).Write(", ABI: ").Write(version).Write('\n');
			else
			{
				W.Text("OS", name);
				W.Text("ABI", version);
			}
		case ELF.NT_GNU_BUILD_ID:
			let id = scope String();
			for (let byte in desc)
				OutStream.AppendHex(id, byte, 2);
			NoteFact("Build ID", id);
		case ELF.NT_GNU_GOLD_VERSION: NoteFact("Version", .((char8*)desc.Ptr, desc.Length));
		case ELF.NT_GNU_PROPERTY_TYPE_0:
			if (mIsGNU)
				OS.Write("    Properties:");
			else
				W.ArrayBegin("Property");
			PrintGNUProperties(desc);
			if (mIsGNU)
				OS.Write('\n');
			else
				W.ArrayEnd();
		default: return false;
		}
		return true;
	}

	void PrintGNUProperties(Span<uint8> desc)
	{
		void Print(StringView property)
		{
			if (mIsGNU)
				OS.Write("    ").Write(property).Write('\n');
			else
				W.Text(property);
		}
		let data = DataExtractor(desc, mELF.mIsLE);
		uint64 offset = 0;
		while (data.Size - offset >= 8)
		{
			let type = data.U32(ref offset), size = data.U32(ref offset);
			let padded = ((uint64)size + (uint64)mELF.WordSize - 1) & ~((uint64)mELF.WordSize - 1);
			let text = scope String();
			if (data.Size - offset < padded)
			{
				Print(text..AppendF("<corrupt type (0x{0:x}) datasz: 0x{1:x}>", type, size));
				break;
			}
			AppendGNUProperty(type, size, data, offset, text);
			Print(text);
			offset += padded;
		}
		if (offset != data.Size)
			Print("<corrupted GNU_PROPERTY_TYPE_0>");
	}

	static readonly (StringView, uint32)[?] cAArch64Features = .(("BTI", ELF.GNU_PROPERTY_AARCH64_FEATURE_1_BTI), ("PAC", ELF.GNU_PROPERTY_AARCH64_FEATURE_1_PAC), ("GCS", ELF.GNU_PROPERTY_AARCH64_FEATURE_1_GCS));
	static readonly (StringView, uint32)[?] cRISCVFeatures = .(("ZICFILP-unlabeled", ELF.GNU_PROPERTY_RISCV_FEATURE_1_CFI_LP_UNLABELED), ("ZICFISS", ELF.GNU_PROPERTY_RISCV_FEATURE_1_CFI_SS),
		("ZICFILP-func-sig", ELF.GNU_PROPERTY_RISCV_FEATURE_1_CFI_LP_FUNC_SIG));
	static readonly (StringView, uint32)[?] cX86Features = .(("IBT", ELF.GNU_PROPERTY_X86_FEATURE_1_IBT), ("SHSTK", ELF.GNU_PROPERTY_X86_FEATURE_1_SHSTK));
	static readonly (StringView, uint32)[?] cX86Features2 = .(("x86", ELF.GNU_PROPERTY_X86_FEATURE_2_X86), ("x87", ELF.GNU_PROPERTY_X86_FEATURE_2_X87), ("MMX", ELF.GNU_PROPERTY_X86_FEATURE_2_MMX),
		("XMM", ELF.GNU_PROPERTY_X86_FEATURE_2_XMM), ("YMM", ELF.GNU_PROPERTY_X86_FEATURE_2_YMM), ("ZMM", ELF.GNU_PROPERTY_X86_FEATURE_2_ZMM), ("FXSR", ELF.GNU_PROPERTY_X86_FEATURE_2_FXSR),
		("XSAVE", ELF.GNU_PROPERTY_X86_FEATURE_2_XSAVE), ("XSAVEOPT", ELF.GNU_PROPERTY_X86_FEATURE_2_XSAVEOPT), ("XSAVEC", ELF.GNU_PROPERTY_X86_FEATURE_2_XSAVEC));
	static readonly (StringView, uint32)[?] cX86ISAs = .(("x86-64-baseline", ELF.GNU_PROPERTY_X86_ISA_1_BASELINE), ("x86-64-v2", ELF.GNU_PROPERTY_X86_ISA_1_V2),
		("x86-64-v3", ELF.GNU_PROPERTY_X86_ISA_1_V3), ("x86-64-v4", ELF.GNU_PROPERTY_X86_ISA_1_V4));
	static readonly StringView[?] cPAuthFlags = .("Intrinsics", "Calls", "Returns", "AuthTraps", "VTPtrAddressDiscrimination", "VTPtrTypeDiscrimination", "InitFini", "InitFiniAddressDiscrimination",
		"ELFGOT", "IndirectGotos", "TypeInfoVTPtrDiscrimination", "FPtrTypeDiscrimination");

	void AppendGNUProperty(uint32 type, uint32 size, DataExtractor data, uint64 start, String text)
	{
		var offset = start;
		void AppendBits(StringView label, Span<(StringView, uint32)> flags)
		{
			text.Append(label);
			if (size != 4)
			{
				text.AppendF("<corrupt length: 0x{0:x}>", size);
				return;
			}
			var bits = data.U32(ref offset);
			if (bits == 0)
			{
				text.Append("<None>");
				return;
			}
			for (let entry in flags)
			{
				if ((bits & entry.1) == 0)
					continue;
				bits &= ~entry.1;
				text.Append(entry.0);
				if (bits != 0)
					text.Append(", ");
			}
			if (bits != 0)
				text.AppendF("<unknown flags: 0x{0:x}>", bits);
		}
		switch (type)
		{
		case ELF.GNU_PROPERTY_STACK_SIZE:
			text.Append("stack size: ");
			if (size == (uint32)mELF.WordSize)
			{
				text.Append("0x");
				OutStream.AppendHex(text, data.Unsigned(ref offset, mELF.WordSize));
			}
			else
				text.AppendF("<corrupt length: 0x{0:x}>", size);
		case ELF.GNU_PROPERTY_NO_COPY_ON_PROTECTED:
			text.Append("no copy on protected");
			if (size != 0)
				text.AppendF(" <corrupt length: 0x{0:x}>", size);
		case ELF.GNU_PROPERTY_AARCH64_FEATURE_1_AND, ELF.GNU_PROPERTY_X86_FEATURE_1_AND:
			// The value for AArch64 is also the one for RISC-V.
			let isX86 = type == ELF.GNU_PROPERTY_X86_FEATURE_1_AND;
			if (!isX86 && (Machine == ELF.EM_AARCH64))
				AppendBits("aarch64 feature: ", cAArch64Features);
			else if (!isX86 && (Machine == ELF.EM_RISCV))
				AppendBits("RISC-V feature: ", cRISCVFeatures);
			else if (isX86 && ((Machine == ELF.EM_386) || (Machine == ELF.EM_X86_64)))
				AppendBits("x86 feature: ", cX86Features);
			else
				text.AppendF("<application-specific type 0x{0:x}>", type);
		case ELF.GNU_PROPERTY_AARCH64_FEATURE_PAUTH:
			text.Append("    AArch64 PAuth ABI core info: ");
			if (size != 16)
			{
				text.AppendF("<corrupted size: expected 16, got {}>", (int32)size);
				break;
			}
			let platform = data.U64(ref offset), version = data.U64(ref offset);
			let isLinux = platform == ELF.AARCH64_PAUTH_PLATFORM_LLVM_LINUX;
			text.AppendF("platform 0x{0:x} ({1}), version 0x{2:x}", platform, (platform == ELF.AARCH64_PAUTH_PLATFORM_INVALID) ? "invalid" :
				(platform == ELF.AARCH64_PAUTH_PLATFORM_BAREMETAL) ? "baremetal" : isLinux ? "llvm_linux" : "unknown", version);
			if (!isLinux)
				break;
			if (version >= (1UL << cPAuthFlags.Count))
			{
				text.Append(" (unknown)");
				break;
			}
			text.Append(" (");
			for (int i < cPAuthFlags.Count)
				text.Append((i == 0) ? "" : ", ", ((version & (1UL << i)) == 0) ? "!" : "", "PointerAuth", cPAuthFlags[i]);
			text.Append(")");
		case ELF.GNU_PROPERTY_X86_FEATURE_2_NEEDED: AppendBits("x86 feature needed: ", cX86Features2);
		case ELF.GNU_PROPERTY_X86_FEATURE_2_USED: AppendBits("x86 feature used: ", cX86Features2);
		case ELF.GNU_PROPERTY_X86_ISA_1_NEEDED: AppendBits("x86 ISA needed: ", cX86ISAs);
		case ELF.GNU_PROPERTY_X86_ISA_1_USED: AppendBits("x86 ISA used: ", cX86ISAs);
		default: text.AppendF("<application-specific type 0x{0:x}>", type);
		}
	}

	bool PrintFreeBSDNote(ELFNote note)
	{
		let data = DataExtractor(note.mDesc, mELF.mIsLE);
		uint64 offset = 0;
		let text = scope String();
		switch (note.mType)
		{
		case ELF.NT_FREEBSD_ABI_TAG:
			if (data.Size != 4)
				return false;
			OutStream.AppendDec(text, data.U32(ref offset));
			NoteFact("ABI tag", text);
		case ELF.NT_FREEBSD_ARCH_TAG: NoteFact("Arch tag", .((char8*)note.mDesc.Ptr, note.mDesc.Length));
		case ELF.NT_FREEBSD_FEATURE_CTL:
			if (data.Size != 4)
				return false;
			let value = data.U32(ref offset);
			for (let flag in ELFEnums.cFreeBSDFeatureCtlFlags)
			{
				if ((flag.mValue != 0) && ((value & flag.mValue) == flag.mValue))
					text.Append(flag.mName, " ");
			}
			text.AppendF(text.IsEmpty ? "0x{0:x}" : "(0x{0:x})", value);
			NoteFact("Feature flags", text);
		default: return false;
		}
		return true;
	}

	bool PrintAMDNote(ELFNote note)
	{
		let desc = note.mDesc;
		let data = DataExtractor(desc, true);
		uint64 offset = 0;
		StringView label;
		let text = scope String();
		switch (note.mType)
		{
		case ELF.NT_AMD_HSA_CODE_OBJECT_VERSION:
			label = "AMD HSA Code Object Version";
			if (data.Size != 8)
				text.Append("Invalid AMD HSA Code Object Version");
			else
				text.AppendF("[Major: {}, Minor: {}]", data.U32(ref offset), data.U32(ref offset));
		case ELF.NT_AMD_HSA_HSAIL:
			label = "AMD HSA HSAIL Properties";
			if (data.Size != 12)
				text.Append("Invalid AMD HSA HSAIL Properties");
			else
				text.AppendF("[HSAIL Major: {}, HSAIL Minor: {}, Profile: {}, Machine Model: {}, Default Float Round: {}]", data.U32(ref offset), data.U32(ref offset), desc[8], desc[9], desc[10]);
		case ELF.NT_AMD_HSA_ISA_VERSION:
			label = "AMD HSA ISA Version";
			let vendorSize = data.U16(ref offset), archSize = data.U16(ref offset);
			if ((data.Size < 16 + (uint64)vendorSize + archSize) || (vendorSize == 0) || (archSize == 0))
			{
				text.Append("Invalid AMD HSA ISA Version");
				break;
			}
			let names = (char8*)desc.Ptr + 16;
			text.Append("[Vendor: ", StringView(names, vendorSize - 1), ", Architecture: ", StringView(names + vendorSize, archSize - 1));
			text.AppendF(", Major: {}, Minor: {}, Stepping: {}]", data.U32(ref offset), data.U32(ref offset), data.U32(ref offset));
		case ELF.NT_AMD_HSA_METADATA:
			label = "AMD HSA Metadata";
			text.Append(StringView((char8*)desc.Ptr, Math.Max(desc.Length - 1, 0)));
		case ELF.NT_AMD_HSA_ISA_NAME:
			label = "AMD HSA ISA Name";
			text.Append(StringView((char8*)desc.Ptr, desc.Length));
		case ELF.NT_AMD_PAL_METADATA:
			label = "AMD PAL Metadata";
			if (data.Size % 8 != 0)
				text.Append("Invalid AMD PAL Metadata");
			else
			{
				while (offset < data.Size)
					text.AppendF("[{}: {}]", data.U32(ref offset), data.U32(ref offset));
			}
		default: return false;
		}
		if (mIsGNU)
			OS.Write("    ").Write(label).Write(":\n        ").Write(text).Write('\n');
		else
			W.Text(label, text);
		return true;
	}

	Result<void, StringView> PrintCoreNote(Span<uint8> desc)
	{
		let word = (uint64)mELF.WordSize;
		let data = DataExtractor(desc, mELF.mIsLE, (.)word);
		if (!data.IsValidRange(2, word))
			return .Err(Text("the note of size 0x{0:x} is too short, expected at least 0x{1:x}", desc.Length, word * 2));
		if (desc[desc.Length - 1] != 0)
			return .Err("the note is not NUL terminated");
		uint64 offset = 0;
		let count = data.Unsigned(ref offset, (.)word), pageSize = data.Unsigned(ref offset, (.)word);
		if (!data.IsValidRange(3 &* count &* word, word))
			return .Err(Text("unable to read file mappings (found {0}): the note of size 0x{1:x} is too short", count, desc.Length));
		let mappings = scope List<(uint64 start, uint64 end, uint64 offset, StringView name)>();
		uint64 nameOffset = Math.Min(offset + 3 &* count &* word, data.Size);
		for (uint64 i < count)
		{
			if (!data.IsValidRange(nameOffset, 1))
				return .Err(Text("unable to read the file name for the mapping with index {0}: the note of size 0x{1:x} is truncated", i + 1, desc.Length));
			let start = data.Unsigned(ref offset, (.)word), end = data.Unsigned(ref offset, (.)word), place = data.Unsigned(ref offset, (.)word);
			mappings.Add((start, end, place, data.CStr(ref nameOffset)));
		}
		if (!mIsGNU)
		{
			W.Number("Page Size", pageSize);
			W.ArrayBegin("Mappings");
			for (let mapping in mappings)
			{
				W.ObjectBegin();
				W.Hex("Start", mapping.start);
				W.Hex("End", mapping.end);
				W.Hex("Offset", mapping.offset);
				W.Text("Filename", mapping.name);
				W.ObjectEnd();
			}
			W.ArrayEnd();
			return .Ok;
		}
		let width = AddressDigits + 2;
		OS.Write("    Page size: ").Dec(pageSize).Write("\n    ").Right("Start", width).Write("  ").Right("End", width).Write("  ").Right("Page Offset", width).Write('\n');
		for (let mapping in mappings)
			OS.Write("    ").Hex(mapping.start, width).Write("  ").Hex(mapping.end, width).Write("  ").Hex(mapping.offset, width).Write("\n        ").Write(mapping.name).Write('\n');
		return .Ok;
	}

	bool PrintAndroidNote(uint32 type, Span<uint8> desc)
	{
		if (type != ELF.NT_ANDROID_TYPE_MEMTAG)
			return false;
		if (desc.IsEmpty)
		{
			NoteFact("Invalid .note.android.memtag", "");
			return true;
		}
		let flags = desc[0];
		StringView mode;
		switch (flags & ELF.NT_MEMTAG_LEVEL_MASK)
		{
		case ELF.NT_MEMTAG_LEVEL_NONE: mode = "NONE";
		case ELF.NT_MEMTAG_LEVEL_ASYNC: mode = "ASYNC";
		case ELF.NT_MEMTAG_LEVEL_SYNC: mode = "SYNC";
		default: mode = "Unknown (3)";
		}
		NoteFact("Tagging Mode", mode);
		NoteFact("Heap", ((flags & ELF.NT_MEMTAG_HEAP) != 0) ? "Enabled" : "Disabled");
		NoteFact("Stack", ((flags & ELF.NT_MEMTAG_STACK) != 0) ? "Enabled" : "Disabled");
		return true;
	}

	// Memory tagging.

	Span<uint8> MemtagGlobals(uint64 address)
	{
		for (let section in Sections)
		{
			if (section.mType != ELF.SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC)
				continue;
			if (section.mAddr != address)
			{
				Warn("SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC section was unexpectedly at 0x{0:x}, when DT_AARCH64_MEMTAG_GLOBALS says it should be at 0x{1:x}", section.mAddr, address);
				return default;
			}
			switch (mELF.Contents(section))
			{
			case .Ok(let content): return content;
			case .Err(let error):
				Warn("couldn't get SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC section contents: {}", error);
				return default;
			}
		}
		return default;
	}

	/// The tagged ranges, empty if the content is broken.
	void DecodeMemtagGlobals(Span<uint8> content, List<(uint64 address, uint64 size)> descriptors)
	{
		let data = DataExtractor(content, true);
		var c = DataExtractor.Cursor(0);
		uint64 address = 0;
		bool HasFailed(StringView what, uint64 start)
		{
			if (!c.HasFailed)
				return false;
			// What was read counts, too, including the bytes that are not part of the value.
			uint64 length = 0;
			let isTooBig = c.mError.mDetail.StartsWith("uleb128 too big");
			while ((start + length < data.Size) && !(isTooBig && (length == 9)))
				length++;
			Warn("error decoding {} uleb, {} byte(s) into SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC: {}", what, length, c.mError.mDetail);
			descriptors.Clear();
			return true;
		}
		while (!data.IsEnd(c))
		{
			var start = c.mOffset;
			let value = data.ULEB128(ref c);
			if (HasFailed("distance", start))
				return;
			uint64 granules = value & 7;
			if (granules == 0)
			{
				start = c.mOffset;
				granules = data.ULEB128(ref c) + 1;
				if (HasFailed("size-only", start))
					return;
			}
			address &+= (value >> 3) &* 16;
			descriptors.Add((address, granules &* 16));
			address &+= granules &* 16;
		}
	}

	public void PrintMemtag()
	{
		if (Machine != ELF.EM_AARCH64)
			return;
		let entries = scope List<(StringView tag, StringView value)>();
		uint64 size = 0, address = 0;
		for (let entry in mDynamic)
		{
			switch (entry.mTag)
			{
			case ELF.DT_AARCH64_MEMTAG_GLOBALSSZ: size = entry.mValue;
			case ELF.DT_AARCH64_MEMTAG_GLOBALS: address = entry.mValue;
			case ELF.DT_AARCH64_MEMTAG_MODE, ELF.DT_AARCH64_MEMTAG_HEAP, ELF.DT_AARCH64_MEMTAG_STACK:
			default: continue;
			}
			entries.Add((TagName(entry.mTag), DynamicEntryText(entry)));
		}
		Span<uint8> note = default;
		ForEachNote(scope (section, offset, size, alignment) => {}, scope [&] (found) =>
			{
				if ((found.mName == "Android") && (found.mType == ELF.NT_ANDROID_TYPE_MEMTAG))
					note = found.mDesc;
				return .Ok;
			}, scope () => {});
		var content = MemtagGlobals(address);
		if ((uint64)content.Length != size)
		{
			Warn("mismatch between DT_AARCH64_MEMTAG_GLOBALSSZ (0x{0:x}) and SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC section size (0x{1:x})", size, content.Length);
			content = default;
		}
		let descriptors = scope List<(uint64 address, uint64 size)>();
		DecodeMemtagGlobals(content, descriptors);

		void Start(StringView label)
		{
			if (mIsGNU)
				OS.Write(label).Write('\n');
			else
				W.ArrayBegin(label);
		}
		void End()
		{
			if (!mIsGNU)
				W.ArrayEnd();
		}
		Start("Memtag Dynamic Entries:");
		if (entries.IsEmpty)
		{
			if (mIsGNU)
				OS.Write("    < none found >\n");
			else
				W.Text("< none found >");
		}
		for (let entry in entries)
			NoteFact(entry.tag, entry.value);
		End();
		if (!note.IsEmpty)
		{
			Start("Memtag Android Note:");
			PrintAndroidNote(ELF.NT_ANDROID_TYPE_MEMTAG, note);
			End();
		}
		if (descriptors.IsEmpty)
			return;
		Start("Memtag Global Descriptors:");
		for (let descriptor in descriptors)
		{
			if (mIsGNU)
				OS.Write("    0x").HexDigits(descriptor.address).Write(": 0x").HexDigits(descriptor.size).Write('\n');
			else
				W.StartLine().Write("0x").HexDigits(descriptor.address).Write(": ").HexNumber(descriptor.size).Write('\n');
		}
		End();
	}
}
