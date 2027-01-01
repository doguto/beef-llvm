// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfDebug.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// What llc has options for.
class DwarfDebugOptions
{
	public enum Debugger
	{
		Default, GDB, LLDB, SCE, DBX
	}

	/// Accelerator tables
	public enum TableKind
	{
		Default, None, Apple, Dwarf
	}

	/// How units avoid entries in the address pool.
	public enum MinimizeAddr
	{
		Default, Disabled, Ranges, Expressions, Form
	}

	/// 0 for what the module says.
	public int mVersion;
	public bool mIsDwarf64;
	public Debugger mTuning;
	/// Empty if everything stays in the object.
	public String mSplitDwarfFile = new .() ~ delete _;
	public TableKind mAccelTables;
	public MinimizeAddr mMinimizeAddr;
	public bool mGenerateTypeUnits;
	public bool mGenerateARanges;
	public bool mUseGNUDebugMacro;
	public bool mNoRangesSection;
	public bool mSplitCrossUnitReferences;
	/// By default for SCE only.
	public bool? mAddLinkageNamesToCallOrigins;
	public bool mEmitFuncLineTableOffsets;
	public bool mKeyInstructionsAreStmts = true;
	public bool mUseSectionsAsReferences;
	public bool mUseInlineStrings;
	/// Null for the default, which depends on the debugger.
	public bool? mUseOpConvert;
	/// Whether subprograms have their linkage names, not only the abstract ones. Null for the default, which depends on the debugger.
	public bool? mUseAllLinkageNames;
	/// Whether instructions without a location get line 0. Null to do that where it matters.
	public bool? mUnknownLocations;
	/// Even if the target does not support them.
	public bool mForceEntryValues;
	public bool mSupportsEntryValues;
	/// Upstream only looks at the option for the debugger here, not at the target's default.
	public bool EmitsEntryValues => (mSupportsEntryValues && (mTuning != .SCE)) || mForceEntryValues;
	/// Whether variables are followed by the numbers of the instructions that make their values. Null to do that where the target is made for it.
	public bool? mUseDebugInstrRef;
	/// Follows them like that even without such numbers.
	public bool mForceInstrRefValues;
	/// Without extensions of the standard.
	public bool mIsStrict;

	public void Set(DwarfDebugOptions other)
	{
		mVersion = other.mVersion;
		mIsDwarf64 = other.mIsDwarf64;
		mTuning = other.mTuning;
		mSplitDwarfFile.Set(other.mSplitDwarfFile);
		mAccelTables = other.mAccelTables;
		mMinimizeAddr = other.mMinimizeAddr;
		mGenerateTypeUnits = other.mGenerateTypeUnits;
		mGenerateARanges = other.mGenerateARanges;
		mUseGNUDebugMacro = other.mUseGNUDebugMacro;
		mNoRangesSection = other.mNoRangesSection;
		mSplitCrossUnitReferences = other.mSplitCrossUnitReferences;
		mAddLinkageNamesToCallOrigins = other.mAddLinkageNamesToCallOrigins;
		mEmitFuncLineTableOffsets = other.mEmitFuncLineTableOffsets;
		mKeyInstructionsAreStmts = other.mKeyInstructionsAreStmts;
		mUseSectionsAsReferences = other.mUseSectionsAsReferences;
		mUseInlineStrings = other.mUseInlineStrings;
		mUseOpConvert = other.mUseOpConvert;
		mUseAllLinkageNames = other.mUseAllLinkageNames;
		mUnknownLocations = other.mUnknownLocations;
		mForceEntryValues = other.mForceEntryValues;
		mSupportsEntryValues = other.mSupportsEntryValues;
		mUseDebugInstrRef = other.mUseDebugInstrRef;
		mForceInstrRefValues = other.mForceInstrRefValues;
		mIsStrict = other.mIsStrict;
	}
}

/// What a register has at a call.
class DbgCallSiteParam
{
	public Register mRegister;
	public DbgValueLoc mValue ~ delete _;

	public this(Register register, DbgValueLoc value)
	{
		mRegister = register;
		mValue = value;
	}
}

/// Collects the debug information of a module and emits it as DWARF.
class DwarfDebug : DebugHandlerBase
{
	public DwarfDebugOptions mOptions;
	public DIEArena mArena = new .() ~ delete _;
	/// The units, in the order of their creation.
	List<(MDNode mNode, DwarfCompileUnit mUnit)> mUnits = new .() ~ delete _;
	Dictionary<MDNode, DwarfCompileUnit> mUnitsByNode = new .() ~ delete _;
	Dictionary<DIE, DwarfCompileUnit> mUnitsByDie = new .() ~ delete _;
	/// Variables and labels that are not abstract.
	List<DbgEntity> mConcreteEntities = new .() ~ DeleteContainerAndItems!(_);
	/// The first label in each section with code or data.
	Dictionary<MCSection, MCSymbol> mSectionLabels = new .() ~ delete _;
	List<MDNode> mProcessedSubprograms = new .() ~ delete _;
	/// The declarations other than variables and labels in each scope of the current function.
	Dictionary<MDNode, List<MDNode>> mLocalDecls = new .() ~ DeleteDictionaryAndValues!(_);
	public List<(MCSymbol mSymbol, DwarfCompileUnit mUnit)> mArangeLabels = new .() ~ delete _;
	/// The sizes of variables, for .debug_aranges.
	Dictionary<MCSymbol, uint64> mSymbolSizes = new .() ~ delete _;
	/// The unit of the last function with code, whose line table is still open. Null after a function without debug information.
	public DwarfCompileUnit mPreviousUnit;
	String mCompilationDir = new .() ~ delete _;
	bool mIsSingleUnit;
	public DebugLocStream mDebugLocs ~ delete _;
	/// The base of the table of location lists.
	MCSymbol mLoclistsBase;
	public AddressPool mAddressPool = new .() ~ delete _;

	// The current function
	/// Where the body starts; null once it was marked.
	MachineInstr mPrologueEnd;
	/// Instructions that are statements though the line did not change.
	HashSet<MachineInstr> mForcedStatements = new .() ~ delete _;
	HashSet<MachineInstr> mKeyInstructions = new .() ~ delete _;
	/// Where the function starts in the line table, if something refers to it.
	MCSymbol mLineTableLabel;

	// Units for types
	Dictionary<MDNode, uint64> mTypeSignatures = new .() ~ delete _;
	List<(DwarfTypeUnit mUnit, MDNode mType)> mTypeUnitsUnderConstruction = new .() ~ { for (let entry in _) delete entry.mUnit; delete _; };
	int mNumTypeUnits;
	MCDwarfDwoLineTable mSplitLineTable = new .() ~ delete _;

	// Everything goes into the first file, but with split DWARF only skeletons and what they need are in the object, that is in the second one.
	DwarfFile mInfoHolder ~ delete _;
	DwarfFile mSkeletonHolder ~ delete _;

	// Accelerator tables
	AccelTable mAccelDebugNames = new .(false) ~ delete _;
	/// The names in type units that may still be dropped.
	AccelTable mAccelTypeUnitNames = new .(false) ~ delete _;
	bool mIsInTypeUnit;
	AccelTable mAccelNames = new .(true) ~ delete _;
	AccelTable mAccelObjC = new .(true) ~ delete _;
	AccelTable mAccelNamespaces = new .(true) ~ delete _;
	AccelTable mAccelTypes = new .(true) ~ delete _;

	// Settings that follow from the options and the module
	DwarfDebugOptions.Debugger mTuning;
	public readonly bool mUseInlineStrings;
	public readonly bool mHasAppleExtensionAttributes;
	public readonly bool mHasSplitDwarf;
	public readonly bool mUseAllLinkageNames;
	public readonly bool mUseRangesSection;
	public readonly bool mUseSectionsAsReferences;
	public readonly bool mGenerateTypeUnits;
	public readonly DwarfDebugOptions.TableKind mAccelTableKind;
	public readonly bool mUseGNUTLSOpcode;
	public readonly bool mUseDWARF2Bitfields;
	/// Whether strings have a table of offsets per unit, as in DWARF 5.
	public readonly bool mUseStringOffsetsTable;
	readonly bool mEmitEntryValues;
	readonly bool mUseMacroSection;
	public readonly bool mUseOpConvert;
	public readonly DwarfDebugOptions.MinimizeAddr mMinimizeAddr;
	public readonly bool mShareAcrossDWOCUs;
	public readonly bool mAddLinkageNamesToCallOrigins;

	public this(AsmPrinter printer) : base(printer)
	{
		let options = printer.mMachine.mOptions.mDwarf;
		mOptions = options;
		mDebugLocs = new .(printer.mStreamer.IsVerboseAsm);
		mInfoHolder = new .(printer, "info_string");
		mSkeletonHolder = new .(printer, "skel_string");
		mTuning = (options.mTuning != .Default) ? options.mTuning : Triple(printer.mMachine.mTriple).IsPS ? .SCE : .GDB;
		mUseInlineStrings = options.mUseInlineStrings || (mTuning == .DBX);
		mHasAppleExtensionAttributes = mTuning == .LLDB;
		mHasSplitDwarf = !options.mSplitDwarfFile.IsEmpty;
		mUseAllLinkageNames = options.mUseAllLinkageNames ?? (mTuning != .SCE);
		int version = options.mVersion;
		if (version == 0)
			version = (.)GetFlag("Dwarf Version");
		if (version == 0)
			version = 4;
		// DWARF64 was introduced in DWARFv3 and requires 64-bit relocations.
		let isDwarf64 = (version >= 3) && printer.mModule.mTargetTriple.StartsWith("x86_64") && (options.mIsDwarf64 || (GetFlag("DWARF64") != 0));
		mUseRangesSection = !options.mNoRangesSection;
		mUseSectionsAsReferences = options.mUseSectionsAsReferences;
		mGenerateTypeUnits = options.mGenerateTypeUnits && !mPrinter.mContext.IsCOFF;
		if (options.mAccelTables != .Default)
			mAccelTableKind = options.mAccelTables;
		else if (version >= 5)
			mAccelTableKind = .Dwarf;
		else
			mAccelTableKind = ((mTuning == .LLDB) && !mGenerateTypeUnits) ? .Dwarf : .None;
		// Work around a GDB bug. GDB doesn't support the standard opcode; SCE doesn't support GNU's; LLDB prefers the standard opcode, which is
		// defined as of DWARF 3.
		mUseGNUTLSOpcode = (mTuning == .GDB) || (version < 3);
		mUseDWARF2Bitfields = version < 4;
		mUseStringOffsetsTable = version >= 5;
		mEmitEntryValues = (options.mSupportsEntryValues && (mTuning != .SCE)) || options.mForceEntryValues;
		// It is unclear if the GCC .debug_macro extension is well-specified for split DWARF.
		mUseMacroSection = (version >= 5) || (options.mUseGNUDebugMacro && !mHasSplitDwarf);
		mUseOpConvert = options.mUseOpConvert ?? !(((mTuning == .GDB) && mHasSplitDwarf) || (mTuning == .LLDB));
		// Split DWARF would benefit object size significantly by trading reductions in address pool usage for slightly increased range list encodings.
		mMinimizeAddr = (version >= 5) ? options.mMinimizeAddr : .Disabled;
		mShareAcrossDWOCUs = options.mSplitCrossUnitReferences;
		mAddLinkageNamesToCallOrigins = options.mAddLinkageNamesToCallOrigins ?? (mTuning == .SCE);
		printer.mContext.mDwarfVersion = version;
		printer.mContext.mIsDwarf64 = isDwarf64;
	}

	uint64 GetFlag(StringView name) => (mPrinter.mModule.GetModuleFlag(name) as ConstantInt)?.ZExtValue ?? 0;
	int Version => mPrinter.DwarfVersion;
	MCStreamer Streamer => mPrinter.mStreamer;
	MCObjectFileInfo Sections => mPrinter.mContext.ObjectFileInfo;
	/// What goes into the object itself.
	DwarfFile ObjectHolder => mHasSplitDwarf ? mSkeletonHolder : mInfoHolder;

	public bool TuneForGDB => mTuning == .GDB;
	public bool TuneForLLDB => mTuning == .LLDB;

	/// The form of offsets into other sections.
	public uint32 SectionOffsetForm
	{
		get
		{
			if (Version >= 4)
				return Dwarf.DW_FORM_sec_offset;
			return mPrinter.mContext.mIsDwarf64 ? Dwarf.DW_FORM_data8 : Dwarf.DW_FORM_data4;
		}
	}

	public bool AlwaysUseRanges(DwarfCompileUnit unit) => (mMinimizeAddr == .Ranges) || ((mMinimizeAddr == .Default) && mHasSplitDwarf);

	/// Null if nothing in the section is known.
	public MCSymbol GetSectionLabel(MCSection section) => mSectionLabels.TryGetValue(section, let label) ? label : null;

	public void InsertSectionLabel(MCSymbol symbol)
	{
		if (mSectionLabels.TryAdd(symbol.Section, symbol) && (mHasSplitDwarf || (Version >= 5)))
			mAddressPool.GetIndex(symbol);
	}

	/// Has .debug_aranges lead from the symbol to the unit.
	public void AddArangeLabel(MCSymbol symbol, DwarfCompileUnit unit) => mArangeLabels.Add((symbol, unit));
	public void SetSymbolSize(MCSymbol symbol, uint64 size) => mSymbolSizes[symbol] = size;

	/// The mark that keeps a name from being mangled is not part of it.
	public static StringView DropManglingEscape(StringView name) => name.StartsWith('\x01') ? name.Substring(1) : name;

	/// The checksum of a file, for DWARF 5 only.
	public uint8[16]? GetMD5(MDNode file)
	{
		if ((Version < 5) || !file.HasField("checksum") || (file.GetField("checksumkind")?.mText != "CSK_MD5"))
			return null;
		let text = file.GetString("checksum");
		uint8[16] result = default;
		for (int i < 16)
			result[i] = (uint8)uint32.Parse(text.Substring(i * 2, 2), .HexNumber).GetValueOrDefault();
		return result;
	}

	public static StringView? GetSource(MDNode file) => file.HasField("source") ? (StringView?)file.GetString("source") : null;

	public DwarfCompileUnit LookupUnit(DIE unitDie) => mUnitsByDie.TryGetValue(unitDie, let unit) ? unit : null;
	public List<MDNode> GetLocalDecls(MDNode node) => mLocalDecls.TryGetValue(node, let decls) ? decls : null;

	void AddLocalDecl(MDNode scopeNode, MDNode decl)
	{
		if (mLocalDecls.TryAdd(scopeNode, ?, var decls))
			*decls = new .();
		if (!(*decls).Contains(decl))
			(*decls).Add(decl);
	}

	/// Whether a scope gets no entry of its own.
	public bool IsLexicalScopeDIENull(LexicalScope lexicalScope)
	{
		if (lexicalScope.mIsAbstract)
			return false;
		// We don't create a DIE if there is no Range.
		let ranges = lexicalScope.mRanges;
		if (ranges.IsEmpty)
			return true;
		if (ranges.Count > 1)
			return false;
		// We don't create a DIE if we have a single Range and the end label is null.
		return GetLabelAfterInsn(ranges[0].mLast) == null;
	}

	// Names

	void AddAccel(DwarfUnit unit, AccelTable appleTable, StringView name, DIE die)
	{
		let unitTag = unit.mUnitDie.mTag;
		if ((mAccelTableKind == .None) || (unitTag == Dwarf.DW_TAG_skeleton_unit) || name.IsEmpty)
			return;
		if ((mAccelTableKind != .Apple) && (unit.mNameTableKind != .Apple) && (unit.mNameTableKind != .Default))
			return;
		let entry = ObjectHolder.mStringPool.GetEntry(mPrinter, name);
		if (mAccelTableKind == .Apple)
			appleTable.AddName(entry, die, 0, false);
		else
			// The type unit can be discarded, so need to add references to final acceleration table once we know it's complete and we emit it.
			(mIsInTypeUnit ? mAccelTypeUnitNames : mAccelDebugNames).AddName(entry, die, unit.mUniqueID, unitTag == Dwarf.DW_TAG_type_unit);
	}

	public void AddAccelName(DwarfUnit unit, StringView name, DIE die) => AddAccel(unit, mAccelNames, name, die);
	public void AddAccelNamespace(DwarfUnit unit, StringView name, DIE die) => AddAccel(unit, mAccelNamespaces, name, die);
	public void AddAccelType(DwarfUnit unit, StringView name, DIE die, uint32 flags) => AddAccel(unit, mAccelTypes, name, die);

	void AddAccelObjC(DwarfUnit unit, StringView name, DIE die)
	{
		// ObjC names go only into the Apple accelerator tables.
		if (mAccelTableKind == .Apple)
			AddAccel(unit, mAccelObjC, name, die);
	}

	public void AddSubprogramNames(DwarfUnit unit, MDNode subprogram, DIE die)
	{
		if ((mAccelTableKind != .Apple) && (unit.mNameTableKind == .None))
			return;
		if (!subprogram.IsDefinition)
			return;
		let name = subprogram.Name;
		if (!name.IsEmpty)
			AddAccelName(unit, name, die);
		// If the linkage name is different than the name, go ahead and output that as well into the name table. Only do that if we are going to
		// actually emit that name.
		let linkageName = DropManglingEscape(subprogram.LinkageName);
		if (!linkageName.IsEmpty && (name != linkageName) && (mUseAllLinkageNames || mInfoHolder.mAbstractScopeDIEs.ContainsKey(subprogram)))
			AddAccelName(unit, linkageName, die);
		// If this is an Objective-C selector name add it to the ObjC accelerator too.
		if (!name.StartsWith('+') && !name.StartsWith('-'))
			return;
		/// The text between two positions, both of which may be missing.
		StringView Slice(int start, int end)
		{
			let first = Math.Min(start, name.Length);
			let last = (end < 0) ? name.Length : Math.Max(end, first);
			return name.Substring(first, last - first);
		}
		let open = name.IndexOf('[') + 1, space = name.IndexOf(' ');
		if (name.Contains(") "))
		{
			AddAccelObjC(unit, Slice(open, name.IndexOf('(')), die);
			let category = Slice(open, space);
			if (!category.IsEmpty)
				AddAccelObjC(unit, category, die);
		}
		else
			AddAccelObjC(unit, Slice(open, space), die);
		// Also add the base method name to the name table.
		AddAccelName(unit, Slice(space + 1, name.IndexOf(']')), die);
	}

	// Units

	void AddGnuPubAttributes(DwarfCompileUnit unit)
	{
		if (unit.HasDwarfPubSections)
			unit.AddFlag(unit.mUnitDie, Dwarf.DW_AT_GNU_pubnames);
	}

	uint32 DwoNameAttribute => (Version >= 5) ? Dwarf.DW_AT_dwo_name : Dwarf.DW_AT_GNU_dwo_name;

	void FinishUnitAttributes(MDNode node, DwarfCompileUnit unit)
	{
		let die = unit.mUnitDie;
		let flags = node.GetString("flags");
		let producer = scope String(node.GetString("producer"));
		if (!flags.IsEmpty && !mHasAppleExtensionAttributes)
			producer.Append(" ", flags);
		unit.AddString(die, Dwarf.DW_AT_producer, producer);
		if (node.HasField("sourceLanguageName"))
		{
			unit.AddUInt(die, Dwarf.DW_AT_language_name, Dwarf.DW_FORM_data2, node.GetUInt("sourceLanguageName"));
			let version = node.GetUInt("sourceLanguageVersion");
			if (version != 0)
				unit.AddUInt(die, Dwarf.DW_AT_language_version, version);
		}
		else
			unit.AddUInt(die, Dwarf.DW_AT_language, Dwarf.DW_FORM_data2, node.GetUInt("language"));
		let file = node.File;
		unit.AddString(die, Dwarf.DW_AT_name, (file != null) ? file.GetString("filename") : "");
		let sysRoot = node.GetString("sysroot");
		if (!sysRoot.IsEmpty)
			unit.AddString(die, Dwarf.DW_AT_LLVM_sysroot, sysRoot);
		let sdk = node.GetString("sdk");
		if (!sdk.IsEmpty)
			unit.AddString(die, Dwarf.DW_AT_APPLE_sdk, sdk);
		if (!mHasSplitDwarf)
		{
			// Add DW_str_offsets_base to the unit DIE, except for split units.
			if (mUseStringOffsetsTable)
				unit.AddStringOffsetsStart();
			unit.InitStmtList();
			// If we're using split dwarf the compilation dir is going to be in the skeleton CU and so we don't need to duplicate it here.
			if (!mCompilationDir.IsEmpty)
				unit.AddString(die, Dwarf.DW_AT_comp_dir, mCompilationDir);
			AddGnuPubAttributes(unit);
		}
		if (mHasAppleExtensionAttributes)
		{
			if (node.GetBool("isOptimized"))
				unit.AddFlag(die, Dwarf.DW_AT_APPLE_optimized);
			if (!flags.IsEmpty)
				unit.AddString(die, Dwarf.DW_AT_APPLE_flags, flags);
			let runtimeVersion = node.GetUInt("runtimeVersion");
			if (runtimeVersion != 0)
				unit.AddUInt(die, Dwarf.DW_AT_APPLE_major_runtime_vers, Dwarf.DW_FORM_data1, runtimeVersion);
		}
		let dwoID = node.GetUInt("dwoId");
		if (dwoID != 0)
		{
			// This CU is either a clang module DWO or a skeleton CU.
			unit.AddUInt(die, Dwarf.DW_AT_GNU_dwo_id, Dwarf.DW_FORM_data8, dwoID);
			let splitName = node.GetString("splitDebugFilename");
			if (!splitName.IsEmpty)
				unit.AddString(die, DwoNameAttribute, splitName);
		}
	}

	/// Whether a DICompileUnit lets inlined functions also be in the skeleton.
	static bool HasSplitDebugInlining(MDNode node) => !node.HasField("splitDebugInlining") || node.GetBool("splitDebugInlining");

	DwarfCompileUnit GetOrCreateUnit(MDNode node)
	{
		if (mUnitsByNode.TryGetValue(node, let known))
			return known;
		// A .dwo file has one unit, which takes all functions.
		if (mHasSplitDwarf && !mShareAcrossDWOCUs && (!HasSplitDebugInlining(node) || (node.GetUInt("emissionKind") == 1)) && !mUnits.IsEmpty)
			return mUnits[0].mUnit;
		let file = node.File;
		mCompilationDir.Set(file.GetString("directory"));
		let unit = new DwarfCompileUnit(mInfoHolder.mUnits.Count, node, mPrinter, this, mInfoHolder);
		mInfoHolder.mUnits.Add(unit);
		// LTO with assembly output shares a single line table amongst multiple CUs. To avoid the compilation directory being ambiguous, let the
		// line table explicitly describe the directory of all files, never relying on the compilation directory.
		if (!Streamer.HasRawTextSupport || mIsSingleUnit)
			Streamer.EmitDwarfFile0Directive(mCompilationDir, file.GetString("filename"), GetMD5(file), GetSource(file), unit.mUniqueID);
		if (mHasSplitDwarf)
		{
			unit.mSkeleton = CreateSkeleton(unit);
			unit.mSection = Sections.DwarfInfoDWOSection;
		}
		else
		{
			FinishUnitAttributes(node, unit);
			unit.mSection = Sections.DwarfInfoSection;
		}
		mUnits.Add((node, unit));
		mUnitsByNode.Add(node, unit);
		mUnitsByDie.Add(unit.mUnitDie, unit);
		return unit;
	}

	DwarfCompileUnit CreateSkeleton(DwarfCompileUnit unit)
	{
		let skeleton = new DwarfCompileUnit(unit.mUniqueID, unit.mNode, mPrinter, this, mSkeletonHolder, true);
		skeleton.mSection = Sections.DwarfInfoSection;
		skeleton.InitStmtList();
		if (mUseStringOffsetsTable)
			skeleton.AddStringOffsetsStart();
		if (!mCompilationDir.IsEmpty)
			skeleton.AddString(skeleton.mUnitDie, Dwarf.DW_AT_comp_dir, mCompilationDir);
		AddGnuPubAttributes(skeleton);
		mSkeletonHolder.mUnits.Add(skeleton);
		return skeleton;
	}

	/// The unit that describes a subprogram whose code was inlined into one of sourceUnit.
	public DwarfCompileUnit GetOrCreateAbstractSubprogramUnit(MDNode subprogram, DwarfCompileUnit sourceUnit)
	{
		let unit = GetOrCreateUnit(subprogram.GetNode("unit"));
		return ((unit.mSkeleton != null) && !mShareAcrossDWOCUs) ? sourceUnit : unit;
	}

	void ConstructAbstractSubprogramScopeDIE(DwarfCompileUnit sourceUnit, LexicalScope lexicalScope)
	{
		// The subprogram may have been inlined from another compile unit.
		let unit = GetOrCreateUnit(lexicalScope.mNode.GetNode("unit"));
		GetOrCreateAbstractSubprogramUnit(lexicalScope.mNode, sourceUnit).ConstructAbstractSubprogramScopeDIE(lexicalScope);
		if ((unit.mSkeleton != null) && HasSplitDebugInlining(unit.mNode))
			unit.mSkeleton.ConstructAbstractSubprogramScopeDIE(lexicalScope);
	}

	// Module

	/// Sorts by the offsets of the fragments and removes duplicates.
	static void SortGlobalExprs(List<DwarfCompileUnit.GlobalExpr> expressions)
	{
		/// Null expressions come first, then those without a fragment.
		static int64 Order(DwarfCompileUnit.GlobalExpr entry)
		{
			if (entry.mExpression == null)
				return -2;
			let fragment = DIExpr.GetFragment(entry.mExpression);
			return fragment.HasValue ? (.)fragment.Value.mOffset : -1;
		}
		StableSort.Sort(expressions, scope (a, b) => Order(a) <=> Order(b));
		for (int i = expressions.Count - 1; i > 0; i--)
		{
			if (expressions[i].mExpression == expressions[i - 1].mExpression)
				expressions.RemoveAt(i);
		}
	}

	public override void BeginModule(Module module)
	{
		base.BeginModule(module);
		if (!mIsActive)
			return;
		let units = mPrinter.GetNamedMetadata("llvm.dbg.cu").mOperands;
		int debugUnitCount = 0;
		for (let unit in units)
			debugUnitCount += (unit.GetUInt("emissionKind") != 0) ? 1 : 0;
		mIsSingleUnit = debugUnitCount == 1;
		let globals = scope Dictionary<MDNode, List<DwarfCompileUnit.GlobalExpr>>();
		defer { for (let entry in globals) delete entry.value; }
		void AddGlobal(MDNode node, GlobalVariable variable)
		{
			if (globals.TryAdd(node.GetNode("var"), ?, var list))
				*list = new .();
			(*list).Add(.() { mVar = variable, mExpression = node.GetNode("expr") });
		}
		for (let global in module.mGlobals)
		{
			if (global.mMetadata == null)
				continue;
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					AddGlobal(attachment.mNode, global);
			}
		}
		// Create the symbol that designates the start of the unit's contribution to the string offsets table. In a split DWARF scenario, only the
		// skeleton unit has the DW_AT_str_offsets_base attribute (and hence needs the symbol).
		let context = mPrinter.mContext;
		if (mUseStringOffsetsTable)
			ObjectHolder.mStringOffsetsStart = context.CreateTempSymbol("str_offsets_base");
		// Create the symbols that designates the start of the DWARF v5 range list and locations list tables. They are located past the table headers.
		if (Version >= 5)
		{
			ObjectHolder.mRnglistsTableBase = context.CreateTempSymbol("rnglists_table_base");
			if (mHasSplitDwarf)
				mInfoHolder.mRnglistsTableBase = context.CreateTempSymbol("rnglists_dwo_table_base");
		}
		mAddressPool.mBaseSymbol = context.CreateTempSymbol("addr_table_base");
		mLoclistsBase = context.CreateTempSymbol("loclists_table_base");

		for (let node in units)
		{
			let variables = node.GetNodes("globals");
			if (node.GetNodes("imports").IsEmpty && node.GetNodes("enums").IsEmpty && node.GetNodes("retainedTypes").IsEmpty && variables.IsEmpty &&
				node.GetNodes("macros").IsEmpty)
				continue;
			let unit = GetOrCreateUnit(node);
			for (let entry in variables)
			{
				// Don't bother adding DIGlobalVariableExpressions listed in the CU if we already know about the variable and it isn't adding a
				// constant expression.
				let global = (MDNode)entry;
				let expression = global.GetNode("expr");
				if (!globals.ContainsKey(global.GetNode("var")) || ((expression != null) && DIExpr.IsConstant(DIExpr.GetElements(expression, .. scope .())).HasValue))
					AddGlobal(global, null);
			}
			let processed = scope HashSet<MDNode>();
			for (let entry in variables)
			{
				let variable = ((MDNode)entry).GetNode("var");
				if (!processed.Add(variable))
					continue;
				SortGlobalExprs(globals[variable]);
				unit.GetOrCreateGlobalVariableDIE(variable, globals[variable]);
			}
			for (let type in node.GetNodes("enums"))
				unit.GetOrCreateTypeDIE((MDNode)type);
			for (let type in node.GetNodes("retainedTypes"))
			{
				if (((MDNode)type).IsType)
					unit.GetOrCreateTypeDIE((MDNode)type);
			}
		}
	}

	void FinalizeModuleInfo()
	{
		for (let subprogram in mProcessedSubprograms)
		{
			let unit = GetOrCreateUnit(subprogram.GetNode("unit"));
			unit.FinishSubprogramDefinition(subprogram);
			if ((unit.mSkeleton != null) && HasSplitDebugInlining(unit.mNode))
				unit.mSkeleton.FinishSubprogramDefinition(subprogram);
		}
		for (let entity in mConcreteEntities)
			mUnitsByDie[entity.mDie.UnitDie].FinishEntityDefinition(entity);

		// Handle anything that needs to be done on a per-unit basis after all other generation.
		for (let entry in mUnits)
		{
			let unit = entry.mUnit;
			if (!unit.IsDebugDirectivesOnly)
				FinalizeUnit(entry.mNode, unit);
		}
		// Emit all frontend-produced Skeleton CUs, i.e., Clang modules.
		for (let node in mPrinter.GetNamedMetadata("llvm.dbg.cu").mOperands)
		{
			if (node.GetUInt("dwoId") != 0)
				GetOrCreateUnit(node);
		}
		mInfoHolder.ComputeSizeAndOffsets();
		if (mHasSplitDwarf)
			mSkeletonHolder.ComputeSizeAndOffsets();
		// Now that offsets are computed, can replace DIEs in debug_names Entry with an actual offset.
		mAccelDebugNames.ConvertDIEsToOffsets();
	}

	void FinalizeUnit(MDNode node, DwarfCompileUnit unit)
	{
		unit.AttachLexicalScopesAbstractOrigins();
		// Emit DW_AT_containing_type attribute to connect types with their vtable holding type.
		unit.ConstructContainingTypes();
		// Add CU specific attributes if we need to add any. If we're splitting the dwarf out now that we've got the entire CU then add the dwo id
		// to it.
		let skeleton = unit.mSkeleton;
		let hasSplitUnit = (skeleton != null) && unit.mUnitDie.HasChildren;
		if (hasSplitUnit)
		{
			FinishUnitAttributes(unit.mNode, unit);
			let dwoName = mOptions.mSplitDwarfFile;
			unit.AddString(unit.mUnitDie, DwoNameAttribute, dwoName);
			skeleton.AddString(skeleton.mUnitDie, DwoNameAttribute, dwoName);
			// Emit a unique identifier for this CU. Include the DWO file name in the hash to avoid the case where two (almost) empty compile units
			// have the same contents. This can happen if link-time optimization removes nearly all (unused) code from a CU.
			let id = scope DIEHash(mPrinter, unit).ComputeUnitSignature(dwoName, unit.mUnitDie);
			if (Version >= 5)
			{
				unit.mDWOId = id;
				skeleton.mDWOId = id;
			}
			else
			{
				unit.AddUInt(unit.mUnitDie, Dwarf.DW_AT_GNU_dwo_id, Dwarf.DW_FORM_data8, id);
				skeleton.AddUInt(skeleton.mUnitDie, Dwarf.DW_AT_GNU_dwo_id, Dwarf.DW_FORM_data8, id);
				if (!mSkeletonHolder.mRangeLists.IsEmpty)
					skeleton.AddSectionLabel(skeleton.mUnitDie, Dwarf.DW_AT_GNU_ranges_base, Sections.DwarfRangesSection.mBegin);
			}
		}
		else if (skeleton != null)
			FinishUnitAttributes(skeleton.mNode, skeleton);

		// If we have code split among multiple sections or non-contiguous ranges of code then emit a DW_AT_ranges attribute on the unit that will
		// remain in the .o file, otherwise add a DW_AT_low_pc.
		let objectUnit = (skeleton != null) ? skeleton : unit;
		let objectDie = objectUnit.mUnitDie;
		if (!unit.mRanges.IsEmpty)
		{
			if ((unit.mRanges.Count > 1) && mUseRangesSection)
				// A DW_AT_low_pc attribute may also be specified in combination with DW_AT_ranges to specify the default base address for use in
				// location lists (see Section 2.6.2) and range lists (see Section 2.17.3).
				objectUnit.AddUInt(objectDie, Dwarf.DW_AT_low_pc, Dwarf.DW_FORM_addr, 0);
			else
				objectUnit.mBaseAddress = unit.mRanges[0].mBegin;
			let ranges = scope List<RangeSpan>();
			ranges.AddRange(unit.mRanges);
			unit.mRanges.Clear();
			objectUnit.AttachRangesOrLowHighPC(objectDie, ranges);
		}
		// We don't keep track of which addresses are used in which CU so this is a bit pessimistic under LTO.
		if ((hasSplitUnit || (Version >= 5)) && !mAddressPool.IsEmpty)
			objectUnit.AddAddrTableBase();
		if (Version >= 5)
		{
			if (objectUnit.mHasRangeLists)
				objectUnit.AddRnglistsBase();
			if (!mDebugLocs.mLists.IsEmpty && !mHasSplitDwarf)
				objectUnit.AddSectionLabel(objectDie, Dwarf.DW_AT_loclists_base, mLoclistsBase);
		}
		// If compile Unit has macros, emit "DW_AT_macro_info/DW_AT_macros" attribute.
		if (!node.HasField("macros"))
			return;
		let label = objectUnit.mMacroBeginLabel;
		if (mHasSplitDwarf)
			unit.AddSectionDelta(unit.mUnitDie, mUseMacroSection ? Dwarf.DW_AT_macros : Dwarf.DW_AT_macro_info, label,
				(mUseMacroSection ? Sections.DwarfMacroDWOSection : Sections.DwarfMacinfoDWOSection).mBegin);
		else
			objectUnit.AddSectionLabel(objectDie, !mUseMacroSection ? Dwarf.DW_AT_macro_info : (Version >= 5) ? Dwarf.DW_AT_macros :
				Dwarf.DW_AT_GNU_macros, label);
	}

	/// Emits everything that comes after the code and data.
	public void EndModule()
	{
		// Terminate the pending line table.
		if (mPreviousUnit != null)
			TerminateLineTable(mPreviousUnit);
		mPreviousUnit = null;
		for (let entry in mUnits)
		{
			for (let entity in entry.mNode.GetNodes("imports"))
				entry.mUnit.GetOrCreateImportedEntityDIE((MDNode)entity);
			for (let entity in entry.mUnit.mDeferredLocalDecls)
				entry.mUnit.GetOrCreateImportedEntityDIE(entity);
			entry.mUnit.CreateBaseTypeDIEs();
		}
		// If we aren't actually generating debug info (check beginModule - conditionalized on the presence of the llvm.dbg.cu metadata node)
		if (!mIsActive)
			return;
		FinalizeModuleInfo();
		EmitSections();
	}

	// Functions

	int LineTableID(DwarfCompileUnit unit) => Streamer.HasRawTextSupport ? 0 : unit.mUniqueID;

	protected override void BeginFunctionImpl(MachineFunction func)
	{
		let unit = GetOrCreateUnit(func.mSource.Subprogram.GetNode("unit"));
		mLineTableLabel = mOptions.mEmitFuncLineTableOffsets ? Streamer.EmitLineTableLabel() : null;
		let context = mPrinter.mContext;
		context.mDwarfCompileUnitID = LineTableID(unit);
		// Record beginning of function.
		mPrologueEnd = EmitInitialLoc(func);
		// Run both because functions without key instructions may be inlined into functions with them and vice versa.
		if (mOptions.mKeyInstructionsAreStmts)
			FindKeyInstructions(func);
		FindForcedStatements(func);
	}

	public void TerminateLineTable(DwarfCompileUnit unit) =>
		mPrinter.mContext.GetDwarfLineTable(LineTableID(unit)).AddEndEntry(unit.mRanges.Back.mEnd);

	protected override void SkippedNonDebugFunction()
	{
		// If we don't have a subprogram for this function then there will be a hole in the range information. Keep note of this by setting the
		// previously used section to nullptr.
		if (mPreviousUnit != null)
			TerminateLineTable(mPreviousUnit);
		mPreviousUnit = null;
	}

	/// Whether a retained node is a variable or label.
	static bool IsEntity(MDNode node) => node.Is("DILocalVariable") || node.Is("DILabel");
	static MDNode RetainedNodeScope(MDNode node) => node.ScopeNode.NonLexicalBlockFileScope;

	protected override void EndFunctionImpl(MachineFunction func)
	{
		let subprogram = func.mSource.Subprogram;
		mPrinter.mContext.mDwarfCompileUnitID = 0;
		let unit = GetOrCreateUnit(subprogram.GetNode("unit"));
		mPrevLabel = null;
		if (unit.IsDebugDirectivesOnly)
			return;
		let processed = scope HashSet<InlinedEntity>();
		CollectEntities(unit, func, processed);
		// Add the range of this function to the list of ranges for the CU.
		for (let range in mPrinter.mSectionRanges)
			unit.AddRange(.(range.mBegin, range.mEnd));
		// Under -gmlt, skip building the subprogram if there are no inlined subroutines inside it. But with -fdebug-info-for-profiling, the subprogram
		// is still needed as we need its source location.
		if (!unit.mNode.GetBool("debugInfoForProfiling") && (unit.mEmissionKind == DwarfUnit.cEmissionLineTablesOnly) &&
			mLexicalScopes.mAbstractScopes.IsEmpty)
		{
			for (let range in mPrinter.mSectionRanges)
				mArangeLabels.Add((range.mBegin, unit));
			return;
		}
		let abstractScopes = scope List<LexicalScope>();
		abstractScopes.AddRange(mLexicalScopes.mAbstractScopes);
		for (let abstractScope in abstractScopes)
		{
			for (let operand in abstractScope.mNode.GetNodes("retainedNodes"))
			{
				let node = (MDNode)operand;
				let scopeNode = RetainedNodeScope(node);
				// Ensure LexicalScope is created for the scope of this node.
				let lexicalScope = mLexicalScopes.GetOrCreateAbstractScope(scopeNode);
				if (IsEntity(node))
				{
					// Collect info for variables/labels that were optimized out.
					if (processed.Add(.(node, null)) && (unit.GetExistingAbstractEntity(node) == null))
						unit.CreateAbstractEntity(node, lexicalScope);
				}
				else
					AddLocalDecl(scopeNode, node);
			}
			ConstructAbstractSubprogramScopeDIE(unit, abstractScope);
		}
		if (!mProcessedSubprograms.Contains(subprogram))
			mProcessedSubprograms.Add(subprogram);
		let die = unit.ConstructSubprogramScopeDIE(subprogram, func.mSource, mLexicalScopes.mFunctionScope, mLineTableLabel);
		if ((unit.mSkeleton != null) && !mLexicalScopes.mAbstractScopes.IsEmpty && HasSplitDebugInlining(unit.mNode))
			unit.mSkeleton.ConstructSubprogramScopeDIE(subprogram, func.mSource, mLexicalScopes.mFunctionScope, mLineTableLabel);
		mLineTableLabel = null;
		ConstructCallSiteEntries(subprogram, unit, die, func);

		ClearDictionaryAndDeleteValues!(mInfoHolder.mScopeVariables);
		ClearDictionaryAndDeleteValues!(mInfoHolder.mScopeLabels);
		ClearDictionaryAndDeleteValues!(mLocalDecls);
	}

	static mixin ClearDictionaryAndDeleteValues(var dictionary)
	{
		for (let entry in dictionary)
			delete entry.value;
		dictionary.Clear();
	}

	// Variables

	void EnsureAbstractEntity(DwarfCompileUnit unit, MDNode node, MDNode scopeNode)
	{
		if (unit.GetExistingAbstractEntity(node) != null)
			return;
		if (let lexicalScope = mLexicalScopes.FindAbstractScope(scopeNode))
			unit.CreateAbstractEntity(node, lexicalScope);
	}

	DbgEntity CreateConcreteEntity(DwarfCompileUnit unit, LexicalScope lexicalScope, MDNode node, MDNode inlinedAt, MCSymbol symbol = null)
	{
		EnsureAbstractEntity(unit, node, lexicalScope.mNode);
		DbgEntity entity;
		if (node.Is("DILabel"))
		{
			let label = new DbgLabel(node, inlinedAt, symbol);
			mInfoHolder.AddScopeLabel(lexicalScope, label);
			entity = label;
		}
		else
		{
			let variable = new DbgVariable(node, inlinedAt);
			mInfoHolder.AddScopeVariable(lexicalScope, variable);
			entity = variable;
		}
		mConcreteEntities.Add(entity);
		return entity;
	}

	/// Variables that are in a stack slot or a register of the caller during the whole function
	void CollectVariablesInFrame(DwarfCompileUnit unit, MachineFunction func, HashSet<InlinedEntity> processed)
	{
		let variables = scope Dictionary<InlinedEntity, DbgVariable>();
		for (let info in func.mVariables)
		{
			let entity = InlinedEntity(info.mVariable, info.mLocation.GetNode("inlinedAt"));
			processed.Add(entity);
			let lexicalScope = mLexicalScopes.FindScope(info.mLocation);
			// If variable scope is not found then skip this variable.
			if (lexicalScope == null)
				continue;
			EnsureAbstractEntity(unit, info.mVariable, lexicalScope.mNode);
			if (!variables.TryGetValue(entity, var variable))
			{
				variable = new .(info.mVariable, entity.mInlinedAt);
				mInfoHolder.AddScopeVariable(lexicalScope, variable);
				variables.Add(entity, variable);
				mConcreteEntities.Add(variable);
			}
			else if ((variable.mKind == .EntryValue) && info.mIsInStackSlot)
				// Prefer whichever location has an EntryValue.
				continue;
			if (info.mIsInStackSlot)
				variable.AddFrameIndex((MDNode)info.mExpression, info.mSlot);
			else
				variable.AddEntryValue(info.mRegister, (MDNode)info.mExpression);
		}
	}

	/// Whether the only debug value of a variable is right in the whole scope of the variable. end is where it ends, or null.
	static bool IsValidThroughout(LexicalScopes scopes, MachineInstr value, MachineInstr end, InstructionOrdering ordering)
	{
		let block = value.mParent;
		let location = value.mDebugLoc;
		let lexicalScope = scopes.FindScope(location);
		// Scope doesn't exist; this is a dead DBG_VALUE.
		if ((lexicalScope == null) || lexicalScope.mRanges.IsEmpty)
			return false;
		// If the scope starts before the DBG_VALUE then we may have a negative result. Otherwise the location is live coming into the scope and we
		// can skip the following checks.
		let scopeBegin = lexicalScope.mRanges[0].mFirst;
		if (!ordering.IsBefore(value, scopeBegin))
		{
			// Exit if the lexical scope begins outside of the current block.
			if (scopeBegin.mParent != block)
				return false;
			for (var previous = value.mPrev; previous != null; previous = previous.mPrev)
			{
				if (previous.mFlags.HasFlag(.FrameSetup))
					break;
				let previousLocation = previous.mDebugLoc;
				if ((previousLocation == null) || previous.IsMetaInstruction)
					continue;
				// Check whether the instruction preceding the DBG_VALUE is in the same (sub)scope as the DBG_VALUE.
				if (location.ScopeNode == previousLocation.ScopeNode)
					return false;
				let previousScope = scopes.FindScope(previousLocation);
				if ((previousScope == null) || lexicalScope.Dominates(previousScope))
					return false;
			}
		}
		// If the range of the DBG_VALUE is open-ended, report success.
		if (end == null)
			return true;
		// Single, constant DBG_VALUEs in the prologue are promoted to be live throughout the function. This is a hack, presumably for DWARF v2 and
		// not necessarily correct. It would be much better to use a dbg.declare instead if we know the constant is live throughout the scope.
		if (block.mPredecessors.IsEmpty)
		{
			bool isConstant = true;
			let (first, last) = value.DebugOperandRange;
			for (int i = first; i < last; i++)
				isConstant &= value[i].IsImm;
			if (isConstant)
				return true;
		}
		// Test if the location terminates before the end of the scope.
		return !ordering.IsBefore(end, lexicalScope.mRanges.Back.mLast);
	}

	/// Appends the location list of a variable, with entries that follow each other and never overlap. Returns whether there is a single entry that
	/// is right in the whole scope of the variable.
	bool BuildLocationList(List<DebugLocEntry> list, List<DbgValueHistoryMap.Entry> entries)
	{
		let open = scope List<(int mEnd, DbgValueLoc mValue)>();
		defer { for (let range in open) delete range.mValue; }
		bool isSafeForSingleLocation = true;
		MachineInstr startValue = null, end = null;
		for (int index < entries.Count)
		{
			let entry = entries[index];
			let inst = entry.mInst;
			// Remove all values that are no longer live.
			for (int i = open.Count - 1; i >= 0; i--)
			{
				if (open[i].mEnd <= index)
				{
					delete open[i].mValue;
					open.RemoveAt(i);
				}
			}
			// If we are dealing with a clobbering entry, this iteration will result in a location list entry starting after the clobbering
			// instruction.
			let startLabel = entry.mIsClobber ? GetLabelAfterInsn(inst) : GetLabelBeforeInsn(inst);
			MCSymbol endLabel;
			if (index + 1 == entries.Count)
			{
				endLabel = mPrinter.GetSectionRange(mPrinter.mFunc.LastBlock).mEnd;
				if (entry.mIsClobber)
					end = inst;
			}
			else
			{
				let next = entries[index + 1];
				endLabel = next.mIsClobber ? GetLabelAfterInsn(next.mInst) : GetLabelBeforeInsn(next.mInst);
			}
			// If this history map entry has a debug value, add that to the list of open ranges and check if its location is valid for a single value
			// location.
			if (entry.IsDbgValue)
			{
				// Do not add undef debug values, as they are redundant information in the location list entries. An undef debug results in an empty
				// location description. If there are any non-undef fragments then padding pieces with empty location descriptions will automatically
				// be inserted, and if all fragments are undef then the whole location list entry is redundant.
				if (!inst.IsUndefDebugValue)
				{
					open.Add((entry.IsClosed ? entry.mEndIndex : int.MaxValue, GetDebugLocValue(inst)));
					if (DIExpr.IsFragment((MDNode)inst.DebugExpression.Metadata))
						isSafeForSingleLocation = false;
					if (startValue == null)
						startValue = inst;
				}
				else
					isSafeForSingleLocation = false;
			}
			// Location list entries with empty location descriptions or empty ranges have no effect in DWARF.
			if (open.IsEmpty || (startLabel == endLabel))
				continue;
			let values = scope List<DbgValueLoc>();
			for (let range in open)
				values.Add(range.mValue);
			void Add(MCSymbol begin, MCSymbol end) => list.Add(new DebugLocEntry(begin, end, values));
			// With Basic block sections, it is posssible that the start and the instruction are not in the same section. This happens when the start is
			// the function begin label and the dbg value appears in a basic block that is not the entry. In this case, the range needs to be split to
			// span each individual section.
			let func = mPrinter.mFunc;
			if (func.mHasSections && (startLabel == mPrinter.mFunctionBegin) && (inst.mParent.mSection != func.FirstBlock.mSection))
			{
				for (let range in mPrinter.mSectionRanges)
				{
					let isLast = range.mSection == inst.mParent.mSection;
					Add(range.mBegin, isLast ? endLabel : range.mEnd);
					if (isLast)
						break;
				}
			}
			else
				Add(startLabel, endLabel);
			// Attempt to coalesce the ranges of two otherwise identical DebugLocEntries.
			if ((list.Count > 1) && list[list.Count - 2].MergeRanges(list.Back))
				delete list.PopBack();
		}
		if (!isSafeForSingleLocation || !IsValidThroughout(mLexicalScopes, startValue, end, mOrdering))
			return false;
		if (list.Count == 1)
			return true;
		return mPrinter.mFunc.mHasSections && CoversSections(list, entries[0].mInst.mParent);
	}

	/// Whether a list with an entry for each section has the same values from the start to the end, so that it can be replaced by a single value.
	bool CoversSections(List<DebugLocEntry> list, MachineBasicBlock firstBlock)
	{
		let ranges = mPrinter.mSectionRanges;
		let start = (list[0].mBegin == mPrinter.mFunctionBegin) ? mPrinter.mFunc.FirstBlock : firstBlock;
		int place = 0;
		while (ranges[place].mSection != start.mSection)
			place++;
		for (int i = 1; i < list.Count; i++)
		{
			if (++place == ranges.Count)
				return false;
			let previous = ranges[place - 1];
			// Do not match the section label end if it is the entry block section. This is because the end label for the entry and the function end label
			// could be different.
			if (((previous.mEnd != mPrinter.mFunctionEnd) && (list[i - 1].mEnd != previous.mEnd)) || (list[i].mBegin != ranges[place].mBegin) ||
				!list[i - 1].HasSameValues(list[i]))
				return false;
		}
		return true;
	}

	static DbgValueLoc GetDebugLocValue(MachineInstr inst)
	{
		let value = new DbgValueLoc(inst);
		// If we have a variadic debug value instruction that is equivalent to a non-variadic instruction, then convert it to non-variadic form here.
		let elements = scope List<uint64>();
		if (DIExpr.GetSingleLocationElements(value.mExpression, elements))
		{
			if (value.mIsVariadic)
				value.mExpression = DIExpr.Get(value.mExpression.mContext, elements);
			value.mIsVariadic = false;
		}
		else
			value.mIsVariadic = true;
		return value;
	}

	/// Finds the variables and labels of each lexical scope.
	void CollectEntities(DwarfCompileUnit unit, MachineFunction func, HashSet<InlinedEntity> processed)
	{
		CollectVariablesInFrame(unit, func, processed);
		for (let history in mHistory.mVariables)
		{
			let entity = history.mEntity;
			// Do not create a concrete entity if there are no locations.
			if (processed.Contains(entity) || !history.HasNonEmptyLocation)
				continue;
			let lexicalScope = FindScope(entity.mNode.ScopeNode, entity.mInlinedAt);
			// If variable scope is not found then skip this variable.
			if (lexicalScope == null)
				continue;
			processed.Add(entity);
			let variable = (DbgVariable)CreateConcreteEntity(unit, lexicalScope, entity.mNode, entity.mInlinedAt);
			let entries = history.mEntries;
			// Check if there is a single DBG_VALUE, valid throughout the var's scope. If the history map contains a single debug value, there may be an
			// additional entry which clobbers the debug value.
			let hasClobber = (entries.Count == 2) && entries[1].mIsClobber;
			if (((entries.Count == 1) || hasClobber) &&
				IsValidThroughout(mLexicalScopes, entries[0].mInst, hasClobber ? entries[1].mInst : null, mOrdering))
			{
				variable.SetSingle(GetDebugLocValue(entries[0].mInst));
				continue;
			}
			// Handle multiple DBG_VALUE instructions describing one variable.
			let list = scope List<DebugLocEntry>();
			defer { ClearAndDeleteItems!(list); }
			if (BuildLocationList(list, entries))
			{
				variable.SetSingle(list[0].mValues[0].Copy());
				continue;
			}
			let type = entity.mNode.DeclaredType;
			let basicType = ((type != null) && type.Is("DIBasicType")) ? type : null;
			mDebugLocs.StartList(unit);
			for (let entry in list)
			{
				entry.Finalize(mPrinter, mDebugLocs, basicType, unit);
				mDebugLocs.FinalizeEntry();
			}
			if (mDebugLocs.FinalizeList(mPrinter))
				variable.SetMulti(mDebugLocs.mLists.Count - 1, mDebugLocs.mLists.Back.mTagOffset);
		}
		// For each InlinedEntity collected from DBG_LABEL instructions, convert to DWARF-related DbgLabel.
		for (let entry in mHistory.mLabels)
		{
			let entity = entry.mEntity;
			// The scope could have an extra lexical block file.
			let lexicalScope = FindScope(RetainedNodeScope(entity.mNode), entity.mInlinedAt);
			// If label scope is not found then skip this label.
			if (lexicalScope == null)
				continue;
			processed.Add(entity);
			CreateConcreteEntity(unit, lexicalScope, entity.mNode, entity.mInlinedAt, GetLabelBeforeInsn(entry.mInst));
		}
		for (let operand in func.mSource.Subprogram.GetNodes("retainedNodes"))
		{
			let node = (MDNode)operand;
			let scopeNode = RetainedNodeScope(node);
			if (!IsEntity(node))
			{
				AddLocalDecl(scopeNode, node);
				continue;
			}
			if (!processed.Add(.(node, null)))
				continue;
			if (let lexicalScope = FindScope(scopeNode, null))
				CreateConcreteEntity(unit, lexicalScope, node, null);
		}
	}

	LexicalScope FindScope(MDNode scopeNode, MDNode inlinedAt)
	{
		let node = scopeNode.NonLexicalBlockFileScope;
		return (inlinedAt != null) ? mLexicalScopes.FindInlinedScope(node, inlinedAt) : mLexicalScopes.FindRegularScope(node);
	}

	/// Appends the values of a location list entry to expression. basicType is that of the variable or null.
	public static void EmitDebugLocValue(AsmPrinter printer, MDNode basicType, DbgValueLoc value, DwarfExpression expression)
	{
		let node = value.mExpression;
		let cursor = scope DIExpressionCursor(node);
		expression.AddFragmentOffset(node);
		let registerInfo = printer.mFunc.mRegisterInfo;
		// If the DIExpr is an Entry Value, we want to follow the same code path regardless of whether the DBG_VALUE is variadic or not.
		if (value.IsEntryValue)
		{
			// Entry values can only be a single register with no additional DIExpr, so just add it directly.
			let location = value.mEntries[0].mLocation;
			expression.SetLocation(location, node);
			expression.BeginEntryValueExpression(cursor);
			if (expression.AddMachineRegExpression(registerInfo, cursor, location.mRegister))
				expression.AddExpression(cursor);
			return;
		}
		bool EmitEntry(DbgValueLocEntry entry, DIExpressionCursor cursor)
		{
			switch (entry.mKind)
			{
			case .Integer:
				let encoding = (basicType != null) ? basicType.GetUInt("encoding") : 0;
				if (encoding == Dwarf.DW_ATE_boolean)
					expression.AddBooleanConstant(entry.mInteger);
				else if ((encoding == Dwarf.DW_ATE_signed) || (encoding == Dwarf.DW_ATE_signed_char))
					expression.AddSignedConstant(entry.mInteger);
				else
					expression.AddUnsignedConstant((uint64)entry.mInteger);
			case .Location:
				if (entry.mLocation.mIsIndirect)
					expression.SetMemoryLocationKind();
				return expression.AddMachineRegExpression(registerInfo, cursor, entry.mLocation.mRegister);
			case .ConstantFP:
				let bits = ((ConstantFP)entry.mConstant).mValue.mBits;
				if ((printer.DwarfVersion >= 4) && (printer.mDwarfDebug.mTuning != .SCE) && !cursor.HasMore)
					expression.AddConstantFP(bits);
				else if (bits.Width <= 64)
					expression.AddUnsignedConstant(bits);
				else
					return false;
			case .ConstantInt:
			case .TargetIndex:
				Runtime.FatalError("target indices are not locations of variables on this target");
			}
			return true;
		}
		if (!value.mIsVariadic)
		{
			if (!value.mEntries.IsEmpty && EmitEntry(value.mEntries[0], cursor))
				expression.AddExpression(cursor);
			return;
		}
		// If any of the location entries are registers with the value 0, then the location is undefined.
		if (value.IsDefined)
			expression.AddExpression(cursor, scope [&](index, cursor) => EmitEntry(value.mEntries[index], cursor));
	}

	/// Appends one operand of a variable with a single value.
	public static bool AddLocEntry(DbgValueLocEntry entry, DwarfExpression expression, TargetRegisterInfo registerInfo, DIExpressionCursor cursor)
	{
		switch (entry.mKind)
		{
		case .Location: return expression.AddMachineRegExpression(registerInfo, cursor, entry.mLocation.mRegister);
		// If there is an expression, emit raw unsigned bytes.
		case .Integer: expression.AddUnsignedConstant((uint64)entry.mInteger);
		case .ConstantFP, .ConstantInt:
			let bits = (entry.mKind == .ConstantFP) ? ((ConstantFP)entry.mConstant).mValue.mBits : ((ConstantInt)entry.mConstant).mValue;
			// DwarfExpression does not support arguments wider than 64 bits (see PR52584).
			if (bits.Width > 64)
				return false;
			expression.AddUnsignedConstant(bits);
		case .TargetIndex: Runtime.FatalError("target indices are not locations of variables on this target");
		}
		return true;
	}

	// Units for types

	MCDwarfDwoLineTable GetDwoLineTable(DwarfCompileUnit unit)
	{
		if (!mHasSplitDwarf)
			return null;
		let file = unit.mNode.File;
		mSplitLineTable.MaybeSetRootFile(file.GetString("directory"), file.GetString("filename"), GetMD5(file), GetSource(file));
		return mSplitLineTable;
	}

	/// Puts a type into a unit of its own. die refers to that.
	public void AddDwarfTypeUnitType(DwarfCompileUnit unit, StringView identifier, DIE die, MDNode type)
	{
		// Fast path if we're building some type units and one has already used the address pool we know we're going to throw away all this work anyway,
		// so don't bother building dependent types.
		let underConstruction = mTypeUnitsUnderConstruction;
		if (!underConstruction.IsEmpty && mAddressPool.mHasBeenUsed)
			return;
		if (mTypeSignatures.TryGetValue(type, let known))
		{
			unit.AddDIETypeSignature(die, known);
			return;
		}
		mIsInTypeUnit = true;
		let isTopLevel = underConstruction.IsEmpty;
		mAddressPool.mHasBeenUsed = false;
		let typeUnit = new DwarfTypeUnit(unit, mPrinter, this, mInfoHolder, mNumTypeUnits++, GetDwoLineTable(unit));
		let unitDie = typeUnit.mUnitDie;
		underConstruction.Add((typeUnit, type));
		typeUnit.AddUInt(unitDie, Dwarf.DW_AT_language, Dwarf.DW_FORM_data2, unit.mSourceLanguage);
		let signature = DIEHash.HashOf(identifier);
		typeUnit.mSignature = signature;
		mTypeSignatures.Add(type, signature);
		if (mHasSplitDwarf)
		{
			// Although multiple type units can have the same signature, they are not guranteed to be bit identical. When LLDB uses .debug_names it
			// needs to know from which CU a type unit came from. These two attrbutes help it to figure that out.
			if (Version >= 5)
			{
				if (!mCompilationDir.IsEmpty)
					typeUnit.AddString(unitDie, Dwarf.DW_AT_comp_dir, mCompilationDir);
				typeUnit.AddString(unitDie, Dwarf.DW_AT_dwo_name, mOptions.mSplitDwarfFile);
			}
			typeUnit.mSection = (Version <= 4) ? Sections.DwarfTypesDWOSection : Sections.DwarfInfoDWOSection;
		}
		else
		{
			typeUnit.mSection = Sections.GetDwarfComdatSection((Version <= 4) ? ".debug_types" : ".debug_info", signature);
			// Non-split type units reuse the compile unit's line table.
			unit.ApplyStmtList(unitDie);
			// Add DW_AT_str_offsets_base to the type unit DIE, but not for split type units.
			if (mUseStringOffsetsTable)
				typeUnit.AddStringOffsetsStart();
		}
		typeUnit.mType = typeUnit.CreateTypeUnitType(type);
		if (isTopLevel)
		{
			let finished = scope List<(DwarfTypeUnit mUnit, MDNode mType)>();
			finished.AddRange(underConstruction);
			underConstruction.Clear();
			defer { for (let entry in finished) delete entry.mUnit; }
			// Types referencing entries in the address table cannot be placed in type units.
			if (mAddressPool.mHasBeenUsed)
			{
				mAccelTypeUnitNames.Clear();
				// Remove all the types built while building this type. This is pessimistic as some of these types might not be dependent on the type
				// that used an address.
				for (let entry in finished)
					mTypeSignatures.Remove(entry.mType);
				// Construct this type in the CU directly. This is inefficient because all the dependent types will be rebuilt from scratch, including
				// building them in type units, discovering that they depend on addresses, throwing them out and rebuilding them.
				mIsInTypeUnit = false;
				unit.ConstructCompositeType(die, type);
				unit.UpdateAcceleratorTables(type.ScopeNode, type, die);
				return;
			}
			// If the type wasn't dependent on fission addresses, finish adding the type and all its dependent types.
			for (let entry in finished)
			{
				mInfoHolder.ComputeSizeAndOffsets(entry.mUnit);
				mInfoHolder.EmitUnit(entry.mUnit, mHasSplitDwarf);
				if ((Version >= 5) && (mAccelTableKind == .Dwarf))
					mAccelDebugNames.AddTypeUnit(entry.mUnit);
			}
			mAccelTypeUnitNames.ConvertDIEsToOffsets();
			mAccelDebugNames.AddEntries(mAccelTypeUnitNames);
			mAccelTypeUnitNames.Clear();
			mIsInTypeUnit = false;
		}
		unit.AddDIETypeSignature(die, signature);
	}
}
