// Port of llvm/lib/MC/MCContext.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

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
	public readonly MCRegisterInfo mRegisterInfo;
	/// The standard sections.
	public readonly MCObjectFileInfo ObjectFileInfo = new .(this) ~ delete _;
	/// Everything here lives as long as the context.
	public BumpAllocator mAlloc = new .() ~ delete _;
	Dictionary<StringView, NameEntry> mSymbols = new .() ~ delete _;
	Dictionary<StringView, MCSection> mSections = new .() ~ delete _;
	List<MCSection> mOwnedSections = new .() ~ DeleteContainerAndItems!(_);
	List<String> mErrors = new .() ~ DeleteContainerAndItems!(_);

	public this(MCAsmInfo asmInfo, MCRegisterInfo registerInfo)
	{
		mAsmInfo = asmInfo;
		mRegisterInfo = registerInfo;
	}

	/// Messages about input that cannot be assembled. The output is only valid if there are none.
	public Span<String> Errors => mErrors;
	public bool HadError => !mErrors.IsEmpty;
	public void ReportError(StringView message) => mErrors.Add(new .(message));
	/// Reports a problem with expr.
	public void ReportError(StringView message, MCExpr expr)
	{
		let error = new String(message)..Append(": ");
		expr.Print(error, mAsmInfo);
		mErrors.Add(error);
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
			let isTemporary = name.StartsWith(mAsmInfo.mPrivateGlobalPrefix);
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

	/// A new symbol .L<name><number>.
	public MCSymbol CreateTempSymbol(StringView name = "tmp", bool alwaysAddSuffix = true) =>
		CreateRenamableSymbol(scope $"{mAsmInfo.mPrivateGlobalPrefix}{name}", alwaysAddSuffix, true);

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

		let section = CreateSection(name, type, group.IsEmpty ? flags : (flags | ELF.SHF_GROUP), entrySize,
			group.IsEmpty ? null : GetOrCreateSymbol(group), isComdat, uniqueID, linkedTo);
		mSections.Add(new:mAlloc String(key), section);
		return section;
	}

	/// A section outside of the table, for the object writer.
	public MCSection CreateSection(StringView name, uint32 type, uint32 flags, uint32 entrySize, MCSymbol group, bool isComdat,
		uint32 uniqueID = MCSection.cNonUniqueID, MCSymbol linkedTo = null)
	{
		// The symbol of the first section with a name can be looked up.
		let entry = GetEntry(name);
		var symbol = entry.mSymbol;
		if ((symbol != null) && symbol.IsDefined && !(symbol.IsInSection && (symbol.Section.mBegin == symbol)))
			ReportError(scope $"invalid symbol redefinition: {name}");
		if ((symbol == null) || symbol.IsDefined)
		{
			symbol = new:mAlloc MCSymbol(entry.mName, false);
			if (entry.mSymbol == null)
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
