// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/CodeViewDebug.cpp, see CodeViewTypes.bf for the types
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// The debug information for the tools of Microsoft. Windows objects also name the compiler in it if there is no other debug information.
class CodeViewDebug : DebugHandlerBase
{
	const uint32 cSymbolsSubsection = 0xf1, cInlineeLinesSubsection = 0xf6;
	/// The kinds of symbol records
	const uint16 cEnd = 6, cFrameProc = 0x1012, cAnnotation = 0x1019, cObjName = 0x1101, cThunk32 = 0x1102, cBlock32 = 0x1103, cLabel32 = 0x1105,
		cConstant = 0x1107, cUDT = 0x1108, cLData32 = 0x110c, cGData32 = 0x110d, cLThread32 = 0x1112, cGThread32 = 0x1113, cCompile3 = 0x113c,
		cLocal = 0x113e, cLProc32ID = 0x1146, cGProc32ID = 0x1147, cBuildInfo = 0x114c, cInlineSite = 0x114d, cInlineSiteEnd = 0x114e,
		cProcIDEnd = 0x114f, cArmSwitchTable = 0x1159, cHeapAllocSite = 0x115e, cInlinees = 0x1168, cHotPatchFunc = 0x1169;
	/// Flags of S_COMPILE3.
	const uint32 cPGO = 1 << 18;
	/// What the frame is addressed with, in the options of S_FRAMEPROC
	const uint32 cNoFrameRegister = 0, cStackPointer = 1, cFramePointer = 2, cBasePointer = 3;
	/// Numbers of registers
	const uint16 cEBX = 20, cESP = 21, cEBP = 22, cRBP = 334, cRSP = 335, cR13 = 341, cVFrame = 30006;
	const int cMaxRecordLength = 0xff00;
	const uint32 cFlagThunk = 1 << 25;

	/// Where a variable is during some ranges. The fields that upstream has are narrower.
	struct VariableLocation
	{
		public bool mInMemory;
		public int32 mDataOffset;
		public bool mIsSubfield;
		public uint32 mStructOffset;
		public uint16 mRegister;
	}

	class LocalVariable
	{
		public MDNode mNode;
		public List<(VariableLocation location, List<MCCVRange> ranges)> mRanges = new .() ~ { ClearRanges(); delete _; };
		public bool mUsesReferenceType;
		public int64? mConstant;

		public void ClearRanges()
		{
			for (let entry in mRanges)
				delete entry.ranges;
			mRanges.Clear();
		}

		public List<MCCVRange> GetRanges(VariableLocation location)
		{
			for (let entry in mRanges)
			{
				if (entry.location == location)
					return entry.ranges;
			}
			let ranges = new List<MCCVRange>();
			mRanges.Add((location, ranges));
			return ranges;
		}
	}

	struct GlobalInfo
	{
		public MDNode mNode;
		/// Null for one that is optimized to a constant.
		public GlobalVariable mVariable;
		public MDNode mExpression;
	}

	class InlineSite
	{
		public List<LocalVariable> mLocals = new .() ~ delete _;
		public List<MDNode> mChildSites = new .() ~ delete _;
		public MDNode mInlinee;
		/// The number in the .cv directives
		public uint32 mID;
	}

	class LexicalBlock
	{
		public List<LocalVariable> mLocals = new .() ~ delete _;
		public List<GlobalInfo> mGlobals = new .() ~ delete _;
		public List<LexicalBlock> mChildren = new .() ~ delete _;
		public MCSymbol mBegin;
		public MCSymbol mEnd;
		public StringView mName;
	}

	class JumpTableInfo
	{
		public uint16 mEntrySize;
		public MCSymbol mBase;
		public MCSymbol mBranch;
		public MCSymbol mTable;
		public List<MCSymbol> mCases = new .() ~ delete _;
	}

	class FunctionInfo
	{
		public IRFunction mFunction;
		/// By the location of the call
		public Dictionary<MDNode, InlineSite> mInlineSites = new .() ~ DeleteDictionaryAndValues!(_);
		/// The calls in the function itself
		public List<MDNode> mChildSites = new .() ~ delete _;
		public List<TypeIndex> mInlinees = new .() ~ delete _;
		public List<LocalVariable> mLocals = new .() ~ delete _;
		public List<GlobalInfo> mGlobals = new .() ~ delete _;
		public Dictionary<MDNode, LexicalBlock> mLexicalBlocks = new .() ~ DeleteDictionaryAndValues!(_);
		public List<LexicalBlock> mChildBlocks = new .() ~ delete _;
		public List<(MCSymbol label, MDNode strings)> mAnnotations = new .() ~ delete _;
		public List<(MCSymbol begin, MCSymbol end, MDNode type)> mHeapAllocSites = new .() ~ delete _;
		public List<JumpTableInfo> mJumpTables = new .() ~ DeleteContainerAndItems!(_);
		public MCSymbol mBegin;
		public MCSymbol mEnd;
		public uint32 mID;
		public uint32 mLastFileID;
		public int64 mFrameSize;
		/// The bytes of the callee-saved registers
		public int64 mSavedSize;
		/// What the prologue adds to the stack pointer after the frame was set up
		public int32 mOffsetAdjustment;
		public uint32 mLocalFrameRegister;
		public uint32 mParamFrameRegister;
		public uint32 mFrameOptions;
		public bool mHasFramePointer;
		public bool mHasLineInfo;
	}

	MCStreamer mStreamer;
	MCContext mContext;
	/// The sections that start with the magic number already.
	HashSet<MCSection> mSections = new .() ~ delete _;

	/// The first compile unit, preferably one that wants debug information.
	MDNode mUnit;
	uint32 mLanguage;
	/// Whether the linker gets hashes of the types.
	bool mHasGlobalHashes;

	uint32 mNextFunctionID;
	List<FunctionInfo> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	/// Null outside of functions, and in those without debug information.
	FunctionInfo mCurrentFunction;
	/// The place that the last .cv_loc named
	InlinedEntity? mPreviousPlace;
	uint32 mPreviousLine, mPreviousColumn;
	List<LocalVariable> mVariables = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<LexicalScope, List<LocalVariable>> mScopeVariables = new .() ~ DeleteDictionaryAndValues!(_);

	Dictionary<MDNode, String> mFilePaths = new .() ~ DeleteDictionaryAndValues!(_);
	/// The numbers in the .cv_file directives by path
	Dictionary<StringView, uint32> mFileIDs = new .() ~ delete _;
	List<MDNode> mInlinedSubprograms = new .() ~ delete _;

	/// Those in functions by their scope
	Dictionary<MDNode, List<GlobalInfo>> mScopeGlobals = new .() ~ DeleteDictionaryAndValues!(_);
	List<GlobalInfo> mComdatGlobals = new .() ~ delete _;
	List<GlobalInfo> mGlobals = new .() ~ delete _;
	Dictionary<MDNode, uint64> mGlobalOffsets = new .() ~ delete _;

	public this(AsmPrinter printer, MDNode unit) : base(printer)
	{
		mStreamer = printer.mStreamer;
		mContext = printer.mContext;
		mUnit = unit;
		mLanguage = GetLanguage(unit.HasField("sourceLanguageName") ? (.)unit.GetUInt("sourceLanguageName") : GetLanguageName((.)unit.GetUInt("language")));
	}

	bool IsFortran => mLanguage == 2;

	public override void BeginModule(Module module)
	{
		if (!module.HasCodeViewFlag || (mUnit.GetUInt("emissionKind") == 0))
			return;
		base.BeginModule(module);
		if (let flag = module.GetModuleFlag("CodeViewGHash") as ConstantInt)
			mHasGlobalHashes = !flag.mValue.IsZero;
		CollectGlobals(module);
	}

	/// The name without the version, or 0.
	static uint32 GetLanguageName(uint32 language)
	{
		for (let (name, version, code) in DwarfNames.cLanguageOfName)
		{
			if (code == language)
				return name;
		}
		return 0;
	}

	static uint32 GetLanguage(uint32 name)
	{
		switch (name)
		{
		case Dwarf.DW_LNAME_C: return 0;
		case Dwarf.DW_LNAME_C_plus_plus: return 1;
		case Dwarf.DW_LNAME_Fortran: return 2;
		case Dwarf.DW_LNAME_Pascal: return 4;
		case Dwarf.DW_LNAME_Cobol: return 6;
		case Dwarf.DW_LNAME_Java: return 0xd;
		case Dwarf.DW_LNAME_D: return (uint32)'D';
		case Dwarf.DW_LNAME_Swift: return 0x13;
		case Dwarf.DW_LNAME_Rust: return 0x15;
		case Dwarf.DW_LNAME_ObjC: return 0x11;
		case Dwarf.DW_LNAME_ObjC_plus_plus: return 0x12;
		// There's no CodeView representation for this language, and CV doesn't have an "unknown" option for the language field, so we'll use MASM, as it's
		// very low level.
		default: return 3;
		}
	}

	public void EndModule()
	{
		// The COFF .debug$S section consists of several subsections, each starting with a 4-byte control code (e.g. 0xF1, 0xF2, etc) and then a 4-byte length
		// of the payload followed by the payload itself. The subsections are 4-byte aligned.
		SwitchToDebugSection(null);
		let end = BeginSubsection(cSymbolsSubsection);
		EmitObjName();
		EmitCompilerInformation();
		EndSubsection(end);
		if (!mIsActive)
			return;
		EmitHotPatchInformation();
		EmitInlineeLines();
		// Emit per-function debug information.
		for (let info in mFunctions)
		{
			if (!info.mFunction.IsDeclarationForLinker)
				EmitFunctionInfo(info);
		}
		// Get types used by globals without emitting anything. This is meant to collect all static const data members so they can be emitted as globals.
		CollectGlobalTypes();
		// Emit retained types.
		for (let unit in Units)
		{
			for (let type in unit.GetNodes("retainedTypes"))
			{
				if (((MDNode)type).IsType)
					GetTypeIndex((MDNode)type);
			}
		}
		// Emit global variable debug information.
		SetCurrentSubprogram(null);
		EmitGlobals();
		// Switch back to the generic .debug$S section after potentially processing comdat symbol sections.
		SwitchToDebugSection(null);
		// Emit UDT records for any types used by global variables.
		if (!mGlobalUDTs.IsEmpty)
		{
			let symbols = BeginSubsection(cSymbolsSubsection);
			EmitUDTs(mGlobalUDTs);
			EndSubsection(symbols);
		}
		// This subsection holds a file index to offset in string table table.
		mStreamer.AddComment("File index to string table offset subsection");
		mStreamer.EmitCVFileChecksumsDirective();
		// This subsection holds the string table.
		mStreamer.AddComment("String table");
		mStreamer.EmitCVStringTableDirective();
		// Emit S_BUILDINFO, which points to LF_BUILDINFO. Put this in its own symbol subsection in the generic .debug$S section at the end. There is no
		// particular reason for this ordering other than to match MSVC.
		EmitBuildInfo();
		// Emit type information and hashes last, so that any types we translate while emitting function info are included.
		EmitTypeInformation();
		if (mHasGlobalHashes)
			EmitTypeHashes();
	}

	Span<MDNode> Units => mPrinter.GetNamedMetadata("llvm.dbg.cu").mOperands;

	/// The section for a symbol, which belongs to that of the symbol if the linker can drop it.
	void SwitchToDebugSection(MCSymbol symbol)
	{
		let section = mContext.GetAssociativeCOFFSection(mContext.ObjectFileInfo.COFFDebugSymbolsSection, symbol?.Section.mGroup, MCSection.cNonUniqueID);
		mStreamer.SwitchSection(section);
		// Emit the magic version number if this is the first time we've switched to this section.
		if (!mSections.Add(section))
			return;
		EmitMagicVersion();
	}

	void EmitMagicVersion()
	{
		mStreamer.EmitValueToAlignment(4);
		mStreamer.AddComment("Debug section magic");
		mStreamer.EmitInt32(4);
	}

	MCSymbol BeginSubsection(uint32 kind)
	{
		let begin = mContext.CreateTempSymbol(), end = mContext.CreateTempSymbol();
		mStreamer.EmitInt32(kind);
		mStreamer.AddComment("Subsection size");
		mStreamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		mStreamer.EmitLabel(begin);
		return end;
	}

	void EndSubsection(MCSymbol end)
	{
		mStreamer.EmitLabel(end);
		// Every subsection must be aligned to a 4-byte boundary.
		mStreamer.EmitValueToAlignment(4);
	}

	MCSymbol BeginRecord(uint16 kind, StringView name)
	{
		let begin = mContext.CreateTempSymbol(), end = mContext.CreateTempSymbol();
		mStreamer.AddComment("Record length");
		mStreamer.EmitAbsoluteSymbolDiff(end, begin, 2);
		mStreamer.EmitLabel(begin);
		mStreamer.AddComment(scope $"Record kind: {name}");
		mStreamer.EmitInt16(kind);
		return end;
	}

	void EndRecord(MCSymbol end)
	{
		// MSVC does not pad out symbol records to four bytes, but LLVM does to avoid an extra copy of every symbol record in LLD. This increases object file
		// size by less than 1% in the clang build, and is compatible with the Visual C++ linker.
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(end);
	}

	void EmitEndRecord(uint16 kind, StringView name)
	{
		mStreamer.AddComment("Record length");
		mStreamer.EmitInt16(2);
		mStreamer.AddComment(scope $"Record kind: {name}");
		mStreamer.EmitInt16(kind);
	}

	/// Names are cut so that the record stays below the limit of 64 KB.
	void EmitName(StringView name, int maxFixedRecordLength = 0xf00)
	{
		let text = scope String(name.Substring(0, Math.Min(name.Length, 0xff00 - maxFixedRecordLength - 1)));
		text.Append('\0');
		mStreamer.EmitBytes(text);
	}

	void EmitObjName()
	{
		let end = BeginRecord(cObjName, "S_OBJNAME");
		mStreamer.AddComment("Signature");
		mStreamer.EmitIntValue(0, 4);
		mStreamer.AddComment("Object name");
		EmitName(mPrinter.mMachine.mOptions.mObjectFilenameForDebug);
		EndRecord(end);
	}

	/// Takes up to four numbers between dots from the start of a name.
	static void ParseVersion(StringView name, ref uint16[4] parts)
	{
		int index = 0;
		for (let c in name.RawChars)
		{
			if (c.IsDigit)
				parts[index] = (.)Math.Min((int)parts[index] * 10 + (c - '0'), uint16.MaxValue);
			else if (c == '.')
			{
				if (++index >= 4)
					return;
			}
			else if (index > 0)
				return;
		}
	}

	void EmitCompilerInformation()
	{
		let end = BeginRecord(cCompile3, "S_COMPILE3");
		// The low byte of the flags indicates the source language.
		var flags = mLanguage;
		if (mPrinter.mModule.GetModuleFlagMetadata("ProfileSummary") != null)
			flags |= cPGO;
		mStreamer.AddComment("Flags and language");
		mStreamer.EmitInt32(flags);
		mStreamer.AddComment("CPUType");
		mStreamer.EmitInt16(Triple(mPrinter.mModule.mTargetTriple).IsX86_64 ? 0xd0 : 7);

		let producer = mUnit.GetString("producer");
		uint16[4] version = default;
		ParseVersion(producer, ref version);
		mStreamer.AddComment("Frontend version");
		for (let part in version)
			mStreamer.EmitInt16(part);
		// Some Microsoft tools, like Binscope, expect a backend version number of at least 8.something, so we'll coerce the LLVM version into a form that
		// guarantees it'll be big enough without really lying about the version.
		mStreamer.AddComment("Backend version");
		mStreamer.EmitInt16(1000 * 22 + 10 * 1 + 8);
		for (int i < 3)
			mStreamer.EmitInt16(0);
		mStreamer.AddComment("Null-terminated compiler version string");
		EmitName(producer);
		EndRecord(end);
	}
}
