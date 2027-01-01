// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCContext.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.TargetParser;

namespace BeefLLVM.MC;

/// Owns the symbols, sections and expressions of one output file, and collects its errors.
class MCContext
{
	class NameEntry
	{
		public StringView mName;
		public MCSymbol mSymbol;
		/// Whether a symbol has this name, which need not be mSymbol.
		public bool mUsed;
		/// The next suffix that makes the name unique.
		public int32 mNextUniqueID;
	}

	public readonly MCAsmInfo mAsmInfo;
	/// Whether relocations may let the linker relax an instruction. (X86RelaxRelocations)
	public bool mRelaxesRelocations = true;
	public readonly MCRegisterInfo mRegisterInfo;
	/// The standard sections.
	public readonly MCObjectFileInfo ObjectFileInfo = new .(this) ~ delete _;
	public int mDwarfVersion = 4;
	/// Whether offsets between DWARF sections have 8 bytes.
	public bool mIsDwarf64;
	/// Where the compiler ran, for line tables whose compile unit does not say it.
	public String mCompilationDir = new .() ~ delete _;
	/// Sorted by the numbers of the compile units.
	public MCPseudoProbeTable mPseudoProbes = new .() ~ delete _;
	public List<MCDwarfLineTable> mDwarfLineTables = new .() ~ DeleteContainerAndItems!(_);
	/// Of the compile unit whose line table gets new entries.
	public int mDwarfCompileUnitID;
	/// Set if the source is described by debug information of its own.
	public MCGenDwarf mGenDwarf ~ delete _;
	/// From the last .loc.
	public MCDwarfLoc mCurrentDwarfLoc = .() { mFlags = MCDwarfLoc.cIsStmt };
	/// Whether the line table still needs an entry for it.
	public bool mDwarfLocSeen;
	/// How unwind tables refer to code, which the large code model changes.
	public int mFDEEncoding = MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;
	/// Whether 32-bit code can have the no-ops with an operand.
	public bool mHasLongNops32;
	/// The mode of the processor at the start of a file, see MCInst.mMode.
	public uint8 mDefaultMode;
	/// The type of sections with unwind tables.
	public uint32 mUnwindType = ELF.SHT_X86_64_UNWIND;
	/// What ELF objects say about the operating system.
	public uint8 mOSABI = ELF.ELFOSABI_NONE;
	/// Whether the output is for Windows or UEFI.
	public bool IsCOFF => mAsmInfo.mIsCOFF;
	public bool IsSolaris => mOSABI == ELF.ELFOSABI_SOLARIS;
	/// Everything here lives as long as the context.
	public BumpAllocator mAlloc = new .() ~ delete _;
	CodeViewContext mCodeView ~ delete _;
	public CodeViewContext CodeView => mCodeView ?? (mCodeView = new .(this));
	/// Owns what the fragments refer to.
	public List<MCCVFragment> mCVFragments = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, NameEntry> mSymbols = new .() ~ delete _;
	Dictionary<StringView, MCSection> mSections = new .() ~ delete _;
	/// Names whose sections have several entry sizes, which their unique IDs tell apart.
	HashSet<StringView> mGenericMergeableNames = new .() ~ delete _;
	/// Keys have the name, the flags and the entry size.
	Dictionary<StringView, uint32> mEntrySizeIDs = new .() ~ delete _;
	List<MCSection> mOwnedSections = new .() ~ DeleteContainerAndItems!(_);
	List<String> mErrors = new .() ~ DeleteContainerAndItems!(_);
	List<String> mWarnings = new .() ~ DeleteContainerAndItems!(_);
	/// How often each numeric label was defined.
	Dictionary<int64, int> mLabelInstances = new .() ~ delete _;
	Dictionary<int64, List<MCSymbol>> mDirectionalSymbols = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<StringView, MCAsmMacro> mMacros = new .() ~ DeleteDictionaryAndValues!(_);
	List<(String name, String text)> mSources = new .() ~ {
		for (let source in _)
		{
			delete source.name;
			delete source.text;
		}
		delete _;
	};

	public this(MCAsmInfo asmInfo, MCRegisterInfo registerInfo)
	{
		mAsmInfo = asmInfo;
		mRegisterInfo = registerInfo;
	}

	/// The line table of a compile unit, which is created on first use.
	public MCDwarfLineTable GetDwarfLineTable(int unitID)
	{
		int index = 0;
		while ((index < mDwarfLineTables.Count) && (mDwarfLineTables[index].mID < unitID))
			index++;
		if ((index == mDwarfLineTables.Count) || (mDwarfLineTables[index].mID != unitID))
			mDwarfLineTables.Insert(index, new .(unitID));
		return mDwarfLineTables[index];
	}

	public bool IsValidDwarfFileNumber(int64 number)
	{
		if (number == 0)
			return mDwarfVersion >= 5;
		let files = GetDwarfLineTable(0).mHeader.mFiles;
		return (number > 0) && (number < files.Count) && !files[(int)number].mName.IsEmpty;
	}

	/// Sets what objects depend on besides the processor.
	public void SetTarget(Triple triple, bool isLargeCodeModel)
	{
		mOSABI = triple.ELFOSABI;
		mFDEEncoding = IsCOFF ? MCDwarf.DW_EH_PE_absptr : MCDwarf.DW_EH_PE_pcrel | ((isLargeCodeModel && triple.IsX86_64) ? MCDwarf.DW_EH_PE_sdata8 : MCDwarf.DW_EH_PE_sdata4);
	}

	/// Messages about input that cannot be assembled. The output is only valid if there are none.
	public Span<String> Errors => mErrors;
	public bool HadError => !mErrors.IsEmpty;
	/// Whether comments in assembly source are for the output, too.
	public bool mPreservesAsmComments = true;
	/// Where in assembly source errors happen, null if there is none.
	public char8* mErrorLocation;
	public void ReportError(StringView message)
	{
		let error = new String();
		if (mErrorLocation != null)
			AppendLocation(error, mErrorLocation);
		mErrors.Add(error..Append(message));
	}
	/// Reports a problem with expr.
	public void ReportError(StringView message, MCExpr expr)
	{
		let error = scope String(message)..Append(": ");
		expr.Print(error, mAsmInfo);
		ReportError(error, expr.mLocation);
	}

	/// Reports a problem at location, or without a place if that is null.
	public void ReportError(StringView message, char8* location)
	{
		let previous = mErrorLocation;
		mErrorLocation = location;
		ReportError(message);
		mErrorLocation = previous;
	}

	/// Messages about input that is assembled in a way that may not be intended.
	public Span<String> Warnings => mWarnings;
	public void ReportWarning(StringView message) => mWarnings.Add(new .(message));

	/// How deep expansions of macros may nest.
	public int mMaxMacroNesting = 20;
	/// Whether numbers in assembly source may end in h, o, t or y for their base.
	public bool mHasMasmIntegers;
	/// Whether relocations are written in the compact format CREL.
	public bool mUsesCrel;
	/// Whether every object says that its stack needs no code.
	public bool mHasNoExecStack;
	/// Constants that exist before the source.
	public List<(String name, int64 value)> mDefinedSymbols = new .() ~ {
		for (let entry in _)
			delete entry.name;
		delete _;
	};
	/// Where to look for files that assembly source includes, besides the current directory.
	public List<String> mIncludeDirectories = new .() ~ DeleteContainerAndItems!(_);

	/// Finds a file that source refers to and appends the path. Returns false if there is none.
	public bool FindInclude(StringView name, String path)
	{
		if (System.IO.File.Exists(name))
		{
			path.Append(name);
			return true;
		}
		for (let directory in mIncludeDirectories)
		{
			path.Set(scope $"{directory}/{name}");
			if (System.IO.File.Exists(path))
				return true;
		}
		return false;
	}

	/// Keeps a copy of assembly source, which macros and messages refer to.
	public StringView AddSource(StringView name, StringView text)
	{
		let copy = new String(text);
		copy.EnsureNullTerminator();
		mSources.Add((new .(name), copy));
		return copy;
	}

	/// The last line marker of a preprocessor ("# 1 "file""): the following line has this number in this file.
	public StringView mMarkerFile;
	int mMarkerLine;
	char8* mMarkerLocation;
	public void SetLineMarker(StringView file, int line, char8* location)
	{
		mMarkerFile = file;
		mMarkerLine = line;
		mMarkerLocation = location;
	}

	/// The line of a location in one of the sources.
	static int LineIn(StringView text, char8* location)
	{
		int line = 1;
		for (var c = text.Ptr; c < location; c++)
		{
			if (*c == '\n')
				line++;
		}
		return line;
	}

	public int GetLine(char8* location)
	{
		for (let (name, text) in mSources)
		{
			if ((location >= text.Ptr) && (location <= text.Ptr + text.Length))
				return LineIn(text, location);
		}
		return 0;
	}

	/// The line in the file of the last marker that belongs to a line of the source with it.
	public int GetMarkedLine(int line) => mMarkerLine - 1 + line - GetLine(mMarkerLocation);

	/// Appends "name:line:column: " for a location in one of the sources.
	public void AppendLocation(String strBuffer, char8* location)
	{
		for (let (name, text) in mSources)
		{
			if ((location < text.Ptr) || (location > text.Ptr + text.Length))
				continue;
			int line = 1;
			int column = 1;
			for (var c = text.Ptr; c != location; c++)
			{
				column++;
				if (*c == '\n')
				{
					line++;
					column = 1;
				}
			}
			if ((mMarkerLine != 0) && (mMarkerLocation >= text.Ptr) && (mMarkerLocation < text.Ptr + text.Length))
			{
				for (var c = text.Ptr; c != mMarkerLocation; c++)
				{
					if (*c == '\n')
						line--;
				}
				strBuffer.AppendF("{}:{}:{}: ", mMarkerFile, mMarkerLine + line - 2, column);
				return;
			}
			strBuffer.AppendF("{}:{}:{}: ", name, line, column);
			return;
		}
	}

	public MCAsmMacro LookupMacro(StringView name) => mMacros.TryGetValue(name, let macro) ? macro : null;
	/// Takes ownership of macro.
	public void DefineMacro(MCAsmMacro macro) => mMacros.Add(macro.mName, macro);
	public void UndefineMacro(StringView name)
	{
		if (mMacros.GetAndRemove(name) case .Ok(let entry))
			delete entry.value;
	}

	MCSymbol GetDirectionalSymbol(int64 label, int instance)
	{
		if (!mDirectionalSymbols.TryGetValue(label, var symbols))
			mDirectionalSymbols.Add(label, symbols = new .());
		while (symbols.Count <= instance)
			symbols.Add(null);
		if (symbols[instance] == null)
			symbols[instance] = CreateNamedTempSymbol();
		return symbols[instance];
	}

	/// The symbol for another definition of a numeric label.
	public MCSymbol CreateDirectionalLocalSymbol(int64 label)
	{
		mLabelInstances.TryGetValue(label, var instance);
		mLabelInstances[label] = ++instance;
		return GetDirectionalSymbol(label, instance);
	}

	/// The last definition of a numeric label, or the next one.
	public MCSymbol GetDirectionalLocalSymbol(int64 label, bool before)
	{
		mLabelInstances.TryGetValue(label, let instance);
		return GetDirectionalSymbol(label, before ? instance : (instance + 1));
	}

	/// Replaces symbol by a copy that can get another value. What referred to symbol until now keeps its value.
	public MCSymbol CloneSymbol(MCSymbol symbol)
	{
		let copy = new:mAlloc MCSymbol(symbol.mName, false);
		copy.CopyFrom(symbol);
		mSymbols[symbol.mName].mSymbol = copy;
		// Keeps the original out of the symbol table.
		symbol.mIsTemporary = true;
		return copy;
	}

	/// Like GetOrCreateSymbol for a name in assembly source, where backslashes escape quotes and backslashes.
	public MCSymbol ParseSymbol(StringView name)
	{
		if (!name.Contains('\\'))
			return GetOrCreateSymbol(name);
		let unescaped = scope String();
		for (int i < name.Length)
		{
			var c = name[i];
			if ((c == '\\') && (i + 1 != name.Length) && ((name[i + 1] == '"') || (name[i + 1] == '\\')))
				c = name[++i];
			unescaped.Append(c);
		}
		return GetOrCreateSymbol(unescaped);
	}

	NameEntry GetEntry(StringView name)
	{
		if (mSymbols.TryGetValue(name, let found))
			return found;
		let entry = new:mAlloc NameEntry();
		entry.mName = new:mAlloc String(name);
		mSymbols.Add(entry.mName, entry);
		return entry;
	}

	/// The symbol of that name. Names starting with ".L" are temporary: they stay out of the symbol table.
	public MCSymbol GetOrCreateSymbol(StringView name)
	{
		if (name.IsEmpty)
			Runtime.FatalError("symbols need a name");
		let entry = GetEntry(name);
		if (entry.mSymbol == null)
		{
			let isTemporary = name.StartsWith(mAsmInfo.mPrivateGlobalPrefix) && !sSavesTempLabels;
			if (entry.mUsed)
				entry.mSymbol = CreateRenamableSymbol(name, false, isTemporary);
			else
			{
				entry.mUsed = true;
				entry.mSymbol = new:mAlloc MCSymbol(entry.mName, isTemporary);
			}
		}
		return entry.mSymbol;
	}

	/// Stands for the labels that machine code in text form shows without a name. Cannot be emitted.
	public MCSymbol UnnamedSymbol
	{
		get
		{
			let entry = GetEntry("");
			if (entry.mSymbol == null)
				entry.mSymbol = new:mAlloc MCSymbol(entry.mName, true);
			return entry.mSymbol;
		}
	}

	/// Lets inline assembly refer to a temporary symbol by its name.
	public void RegisterInlineAsmLabel(MCSymbol symbol) => GetEntry(symbol.mName).mSymbol = symbol;

	/// The symbol of that name, or null.
	public MCSymbol LookupSymbol(StringView name) => mSymbols.TryGetValue(name, let entry) ? entry.mSymbol : null;

	MCSymbol CreateRenamableSymbol(StringView name, bool alwaysAddSuffix, bool isTemporary)
	{
		let baseEntry = GetEntry(name);
		var entry = baseEntry;
		var addSuffix = alwaysAddSuffix;
		while (addSuffix || entry.mUsed)
		{
			addSuffix = false;
			entry = GetEntry(scope $"{name}{baseEntry.mNextUniqueID++}");
		}
		entry.mUsed = true;
		return new:mAlloc MCSymbol(entry.mName, isTemporary);
	}

	/// Whether temporary symbols get names, which only text and symbol tables with them need.
	public bool mUsesNamesOnTempLabels = sSavesTempLabels;
	/// Whether the symbols that are only for the assembler go into the symbol table. Holds for all contexts, for looking for errors.
	public static bool sSavesTempLabels;

	/// A new symbol .L<name><number>, which has no name when nobody can see it.
	public MCSymbol CreateTempSymbol(StringView name = "tmp", bool alwaysAddSuffix = true) => mUsesNamesOnTempLabels ?
		CreateRenamableSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{name}", alwaysAddSuffix, true) : new:mAlloc MCSymbol("", true);

	/// The same, always with a name.
	public MCSymbol CreateNamedTempSymbol(StringView name = "tmp") =>
		CreateRenamableSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{name}", true, !sSavesTempLabels);

	/// The same, but it stays in the symbol table. (createLinkerPrivateTempSymbol)
	public MCSymbol CreateLinkerPrivateTempSymbol(StringView name = "tmp") => CreateRenamableSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{name}", true, false);

	/// A symbol that only this object refers to and that cannot be looked up by name.
	public MCSymbol CreateLocalSymbol(StringView name) => new:mAlloc MCSymbol(GetEntry(name).mName, false);

	/// The section with these properties. Sections are the same if name, group, linkedTo and uniqueID are.
	public MCSection GetELFSection(StringView name, uint32 type, uint32 flags, uint32 entrySize = 0, StringView group = "", bool isComdat = false,
		uint32 uniqueID = MCSection.cNonUniqueID, MCSymbol linkedTo = null)
	{
		let key = scope String()..Append(name);
		if (!group.IsEmpty || (linkedTo != null) || (uniqueID != MCSection.cNonUniqueID))
		{
			key.Append('\0');
			key.Append(group);
			key.Append('\0');
			if (linkedTo != null)
				key.Append(linkedTo.mName);
			key.AppendF("\0{}", uniqueID);
		}
		if (mSections.TryGetValue(key, let found))
			return found;

		var type;
		if (key == ".eh_frame")
			type = mUnwindType;
		else if ((key == ".bss") || (key == ".tbss"))
			type = ELF.SHT_NOBITS;
		let section = CreateSection(name, type, group.IsEmpty ? flags : (flags | ELF.SHF_GROUP), entrySize,
			group.IsEmpty ? null : GetOrCreateSymbol(group), isComdat, uniqueID, linkedTo);
		mSections.Add(new:mAlloc String(key), section);
		RecordMergeable(section);
		return section;
	}

	/// A section of a COFF file. comdat is the symbol that decides which of several sections the linker takes, or empty.
	public MCSection GetCOFFSection(StringView name, uint32 characteristics, StringView comdat = "", uint32 selection = 0,
		uint32 uniqueID = MCSection.cNonUniqueID)
	{
		if (!mHasStandardSections)
		{
			mHasStandardSections = true;
			ObjectFileInfo.CreateCOFFSections();
		}
		MCSymbol symbol = null;
		if (!comdat.IsEmpty)
		{
			symbol = GetOrCreateSymbol(comdat);
			// A non-associative COMDAT is considered to define the COMDAT symbol. Check the redefinition error.
			if ((selection != COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE) && symbol.IsDefined && (!symbol.IsInSection || (symbol.Section.mGroup != symbol)))
				ReportError("invalid symbol redefinition");
		}
		let key = scope $"{name}\0{comdat}\0{selection}\0{uniqueID}";
		if (mSections.TryGetValue(key, let found))
			return found;
		let section = CreateSection(name, 0, characteristics, 0, null, false, uniqueID);
		section.mIsCOFF = true;
		section.mGroup = symbol;
		section.mSelection = selection;
		mSections.Add(new:mAlloc String(key), section);
		return section;
	}

	/// Stands for the offset of a variable in the frame of a function, for other functions that get the frame.
	public MCSymbol GetOrCreateFrameAllocSymbol(StringView func, int index) =>
		GetOrCreateSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{func}$frame_escape_{index}");

	public MCSymbol GetOrCreateLSDASymbol(StringView func) => GetOrCreateSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}__ehtable${func}");

	public MCSymbol GetOrCreateParentFrameOffsetSymbol(StringView func) =>
		GetOrCreateSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{func}$parent_frame_offset");

	/// The section like main that the linker keeps if it keeps the one of key.
	public MCSection GetAssociativeCOFFSection(MCSection main, MCSymbol key, uint32 uniqueID)
	{
		// Return the normal section if we don't have to be associative or unique.
		if ((key == null) && (uniqueID == MCSection.cNonUniqueID))
			return main;
		if (key != null)
			return GetCOFFSection(main.mName, main.mFlags | COFF.IMAGE_SCN_LNK_COMDAT, key.mName, COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE, uniqueID);
		return GetCOFFSection(main.mName, main.mFlags, "", 0, uniqueID);
	}

	/// Upstream makes the sections of MCObjectFileInfo at the start, so their names are taken.
	void RecordStandardSections()
	{
		if (mHasStandardSections)
			return;
		mHasStandardSections = true;
		void Add(StringView names, uint32 flags, uint32 entrySize = 0)
		{
			for (let name in names.Split(' '))
			{
				let owned = new:mAlloc String(name);
				mGenericMergeableNames.Add(owned);
				mStandardNames.Add(owned);
				let key = scope $"{name}\0{flags}\0{entrySize}";
				if (mEntrySizeIDs.ContainsKey(key))
					mEntrySizeIDs[key] = MCSection.cNonUniqueID;
				else
					mEntrySizeIDs[new:mAlloc String(key)] = MCSection.cNonUniqueID;
			}
		}
		Add(".bss .data .data.rel.ro", ELF.SHF_WRITE | ELF.SHF_ALLOC);
		Add(".text", ELF.SHF_EXECINSTR | ELF.SHF_ALLOC);
		Add(".rodata .gcc_except_table .llvm_stackmaps .llvm_faultmaps .eh_frame .sframe", ELF.SHF_ALLOC);
		Add(".tdata .tbss", ELF.SHF_ALLOC | ELF.SHF_TLS | ELF.SHF_WRITE);
		for (let size in uint32[?](4, 8, 16, 32))
			Add(scope $".rodata.cst{size}", ELF.SHF_ALLOC | ELF.SHF_MERGE, size);
		Add(".debug_line_str .debug_str", ELF.SHF_MERGE | ELF.SHF_STRINGS, 1);
		Add(".debug_abbrev .debug_info .debug_line .debug_frame .debug_pubnames .debug_pubtypes .debug_gnu_pubnames .debug_gnu_pubtypes .debug_loc .debug_aranges" +
			" .debug_ranges .debug_macinfo .debug_macro .debug_names .apple_names .apple_objc .apple_namespaces .apple_types .debug_str_offsets .debug_addr" +
			" .debug_rnglists .debug_loclists .debug_cu_index .debug_tu_index .llvm.callgraph .stack_sizes .pseudo_probe .pseudo_probe_desc .llvm_stats", 0);
		Add(".debug_info.dwo .debug_types.dwo .debug_abbrev.dwo .debug_line.dwo .debug_loc.dwo .debug_str_offsets.dwo .debug_rnglists.dwo .debug_macinfo.dwo" +
			" .debug_macro.dwo .debug_loclists.dwo", ELF.SHF_EXCLUDE);
		Add(".debug_str.dwo", ELF.SHF_MERGE | ELF.SHF_STRINGS | ELF.SHF_EXCLUDE, 1);
	}

	bool mHasStandardSections;
	HashSet<String> mStandardNames = new .() ~ delete _;
	bool IsStandardName(StringView name)
	{
		RecordStandardSections();
		return mStandardNames.ContainsAlt(name);
	}

	void RecordMergeable(MCSection section)
	{
		var isMergeable = (section.mFlags & ELF.SHF_MERGE) != 0;
		if (!section.IsUnique)
		{
			mGenericMergeableNames.Add(section.mName);
			isMergeable = true;
		}
		// Compatible globals can be assigned to the same section.
		if (isMergeable || IsGenericMergeableName(section.mName))
			{
			let key = scope $"{section.mName}\0{section.mFlags}\0{section.mEntrySize}";
			if (!mEntrySizeIDs.ContainsKey(key))
				mEntrySizeIDs[new:mAlloc String(key)] = section.mUniqueID;
		}
	}

	/// Whether the name is one that the compiler chooses for mergeable constants.
	public static bool IsImplicitMergeableName(StringView name) => name.StartsWith(".rodata.str") || name.StartsWith(".rodata.cst");
	public bool IsGenericMergeableName(StringView name)
	{
		RecordStandardSections();
		return IsImplicitMergeableName(name) || mGenericMergeableNames.Contains(name);
	}
	/// The ID of the section with that name for entries like these, if there is one.
	public uint32? GetUniqueIDForEntrySize(StringView name, uint32 flags, uint32 entrySize) =>
		mEntrySizeIDs.TryGetValue(scope $"{name}\0{flags}\0{entrySize}", let uniqueID) ? uniqueID : null;

	/// A section outside of the table, for the object writer.
	public MCSection CreateSection(StringView name, uint32 type, uint32 flags, uint32 entrySize, MCSymbol group, bool isComdat,
		uint32 uniqueID = MCSection.cNonUniqueID, MCSymbol linkedTo = null)
	{
		// The symbol of the first section with a name can be looked up.
		let entry = GetEntry(name);
		var symbol = entry.mSymbol;
		if ((symbol != null) && symbol.IsDefined && !(symbol.IsInSection && (symbol.Section.mBegin == symbol)))
			ReportError(scope $"invalid symbol redefinition: {name}");
		// Upstream has the plain sections with these names already. References by name mean them.
		let isAdditional = ((group != null) || (linkedTo != null) || (uniqueID != MCSection.cNonUniqueID)) && IsStandardName(name);
		if ((symbol == null) || symbol.IsDefined || isAdditional)
		{
			symbol = new:mAlloc MCSymbol(entry.mName, false);
			if ((entry.mSymbol == null) && !isAdditional)
			{
				entry.mSymbol = symbol;
				entry.mUsed = true;
			}
		}
		symbol.Binding = .Local;
		symbol.mType = .Section;

		let section = new MCSection();
		mOwnedSections.Add(section);
		section.mName = entry.mName;
		section.mType = type;
		section.mFlags = flags;
		if (group != null)
			group.mIsSignature = true;
		section.mEntrySize = entrySize;
		section.mGroup = group;
		section.mIsComdat = isComdat;
		section.mUniqueID = uniqueID;
		section.mLinkedToSym = linkedTo;
		section.mBegin = symbol;
		let fragment = new:mAlloc MCFragment();
		fragment.mParent = section;
		section.mFirst = fragment;
		section.mLast = fragment;
		symbol.mFragment = fragment;
		return section;
	}
}
