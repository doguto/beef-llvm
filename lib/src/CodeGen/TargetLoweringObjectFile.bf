// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/TargetLoweringObjectFile.cpp and llvm/lib/CodeGen/TargetLoweringObjectFileImpl.cpp, for ELF
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// What a global has in common with others in the same section.
enum SectionKind
{
	case Metadata,
	Exclude,
	Text,
	ReadOnly,
	CString1,
	CString2,
	CString4,
	Const4,
	Const8,
	Const16,
	Const32,
	ThreadBSS,
	ThreadBSSLocal,
	ThreadData,
	BSS,
	BSSLocal,
	BSSExtern,
	Common,
	Data,
	ReadOnlyWithRel;

	public bool IsString => (this >= .CString1) && (this <= .CString4);
	public bool IsMergeableConst => (this >= .Const4) && (this <= .Const32);
	public bool IsReadOnly => (this >= .ReadOnly) && (this <= .Const32);
	public bool IsBSS => (this >= .BSS) && (this <= .BSSExtern);
	public bool IsThreadBSS => (this == .ThreadBSS) || (this == .ThreadBSSLocal);
	public bool IsThreadLocal => IsThreadBSS || (this == .ThreadData);
	public bool IsWriteable => this >= .ThreadBSS;

	/// The size of the entries that the linker merges, or 0.
	public uint32 EntrySize
	{
		get
		{
			switch (this)
			{
			case .CString1: return 1;
			case .CString2: return 2;
			case .CString4, .Const4: return 4;
			case .Const8: return 8;
			case .Const16: return 16;
			case .Const32: return 32;
			default: return 0;
			}
		}
	}

	public uint32 Flags
	{
		get
		{
			uint32 flags = 0;
			if ((this != .Metadata) && (this != .Exclude))
				flags |= ELF.SHF_ALLOC;
			if (this == .Exclude)
				flags |= ELF.SHF_EXCLUDE;
			if (this == .Text)
				flags |= ELF.SHF_EXECINSTR;
			if (IsWriteable)
				flags |= ELF.SHF_WRITE;
			if (IsThreadLocal)
				flags |= ELF.SHF_TLS;
			if (IsString || IsMergeableConst)
				flags |= ELF.SHF_MERGE;
			if (IsString)
				flags |= ELF.SHF_STRINGS;
			return flags;
		}
	}
}

/// What has to happen before a constant with addresses has its value.
enum RelocationInfo
{
	/// Nothing.
	case None,
	/// The static linker computes it.
	Local,
	/// The dynamic linker may have to.
	Global;
}

/// Decides which names and sections globals have in an ELF file, and how data refers to them.
class TargetLoweringObjectFile
{
	public readonly MCContext mContext;
	/// What stands for the offset of a thread-local variable in its block.
	public uint16 mDebugThreadLocalSpecifier;
	public MCExpr GetDebugThreadLocalSymbol(MCSymbol symbol) => MCSymbolRefExpr.Create(symbol, mContext, mDebugThreadLocalSpecifier);
	/// What stands for the distance from the start of the program.
	public uint16 mImageRelativeSpecifier;
	readonly TargetMachine mMachine;
	readonly DataLayout mLayout;
	/// Tells sections that have the same name apart.
	uint32 mNextUniqueID = 1;
	/// The numbers of COFF start at 0.
	uint32 mNextCOFFUniqueID;
	/// The members of llvm.used, which the linker must keep.
	HashSet<GlobalObject> mUsed = new .() ~ delete _;
	Dictionary<GlobalValue, int> mUnnamed = new .() ~ delete _;
	/// Pointers in the module that tables of read-only data refer to instead of symbols in other modules.
	public List<(MCSymbol mStub, MCSymbol mTarget)> mStubs = new .() ~ delete _;

	/// How exception tables refer to their data: combinations of the DW_EH_PE_ constants of MCDwarf.
	public readonly int mPersonalityEncoding, mLSDAEncoding, mTypeEncoding;

	public this(MCContext context, Module module, TargetMachine machine)
	{
		mContext = context;
		mMachine = machine;
		mLayout = module.mDataLayout;
		if (let used = module.GetNamed("llvm.used") as GlobalVariable)
		{
			if (let list = used.Initializer)
			{
				for (int i < list.NumOperands)
				{
					if (let object = list.GetOperand(i).StripPointerCasts() as GlobalObject)
						mUsed.Add(object);
				}
			}
		}

		if (context.IsCOFF)
		{
			mPersonalityEncoding = MCDwarf.DW_EH_PE_absptr;
			mLSDAEncoding = MCDwarf.DW_EH_PE_absptr;
			mTypeEncoding = MCDwarf.DW_EH_PE_absptr;
			return;
		}
		let model = machine.mCodeModel;
		let isSmallOrMedium = (model == .Small) || (model == .Medium);
		if (!Triple(machine.mTriple).IsX86_64)
		{
			mPersonalityEncoding = machine.IsPositionIndependent ? (MCDwarf.DW_EH_PE_indirect | MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4) : MCDwarf.DW_EH_PE_absptr;
			mLSDAEncoding = machine.IsPositionIndependent ? (MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4) : MCDwarf.DW_EH_PE_absptr;
			mTypeEncoding = mPersonalityEncoding;
		}
		else if (machine.IsPositionIndependent)
		{
			mPersonalityEncoding = MCDwarf.DW_EH_PE_indirect | MCDwarf.DW_EH_PE_pcrel | (isSmallOrMedium ? MCDwarf.DW_EH_PE_sdata4 : MCDwarf.DW_EH_PE_sdata8);
			mLSDAEncoding = MCDwarf.DW_EH_PE_pcrel | ((model == .Small) ? MCDwarf.DW_EH_PE_sdata4 : MCDwarf.DW_EH_PE_sdata8);
			mTypeEncoding = mPersonalityEncoding;
		}
		else
		{
			mPersonalityEncoding = isSmallOrMedium ? MCDwarf.DW_EH_PE_udata4 : MCDwarf.DW_EH_PE_absptr;
			mLSDAEncoding = (model == .Small) ? MCDwarf.DW_EH_PE_udata4 : MCDwarf.DW_EH_PE_absptr;
			mTypeEncoding = mLSDAEncoding;
		}
	}

	// Names

	/// Appends the name that a global has in the symbol table.
	public void AppendName(String strBuffer, GlobalValue global)
	{
		// Sections of their own need symbols that the linker sees.
		let isPrivateAllowed = !mContext.IsCOFF || !((global is IRFunction) ? mMachine.mOptions.mFunctionSections :
			((global is GlobalVariable) && mMachine.mOptions.mDataSections));
		Mangler.AppendName(strBuffer, global, mLayout, GetUnnamedNumber(global), isPrivateAllowed);
	}

	/// Counts the globals without names.
	int GetUnnamedNumber(GlobalValue global)
	{
		if (!global.Name.IsEmpty)
			return 0;
		if (!mUnnamed.TryGetValue(global, var number))
		{
			number = mUnnamed.Count + 1;
			mUnnamed[global] = number;
		}
		return number;
	}

	public MCSymbol GetSymbol(GlobalValue global) => mContext.GetOrCreateSymbol(AppendName(.. scope .(), global));
	/// A temporary symbol that belongs to a global.
	public MCSymbol GetSymbolWithSuffix(GlobalValue global, StringView suffix) =>
		mContext.GetOrCreateSymbol(scope String(mContext.mAsmInfo.mPrivateGlobalPrefix)..AppendName(global, this)..Append(suffix));

	// Kinds

	/// How much of a constant only the linkers know.
	public static RelocationInfo GetRelocationInfo(Constant constant)
	{
		if (constant is GlobalValue)
			return .Global;
		if (let address = constant as BlockAddress)
			return GetRelocationInfo(address.Func);
		let expr = constant as ConstantExpr;
		if ((expr != null) && (expr.mOpcode == .Sub))
		{
			Value PointerOf(Value operand)
			{
				let cast = operand as ConstantExpr;
				return ((cast != null) && ((cast.mOpcode == .PtrToInt) || (cast.mOpcode == .PtrToAddr))) ? cast.GetOperand(0) : null;
			}
			let left = PointerOf(expr.GetOperand(0)), right = PointerOf(expr.GetOperand(1));
			if ((left != null) && (right != null))
			{
				// The distance between two labels of a function is known.
				let leftBlock = left as BlockAddress, rightBlock = right as BlockAddress;
				if ((leftBlock != null) && (rightBlock != null) && (leftBlock.Func == rightBlock.Func))
					return .None;
				// Relative pointers do not need to be dynamically relocated.
				bool IsLocal(Value value)
				{
					let global = value as GlobalValue;
					return (global != null) && (global.mDSOLocal || global.ImpliesDSOLocal);
				}
				let leftBase = left.StripInBoundsConstantOffsets();
				let wrapper = leftBase as GlobalWrapper;
				if (IsLocal(right.StripInBoundsConstantOffsets()) && (IsLocal(leftBase) || ((wrapper != null) && (wrapper.mKind == .DSOLocalEquivalent))))
					return .Local;
			}
		}
		var result = RelocationInfo.None;
		for (int i < constant.NumOperands)
		{
			let info = GetRelocationInfo((Constant)constant.GetOperand(i));
			if (info > result)
				result = info;
		}
		return result;
	}

	static bool IsNullOrUndef(Constant constant)
	{
		if (constant.IsNullValue || (constant is UndefValue))
			return true;
		if (!(constant is ConstantAggregate))
			return false;
		for (int i < constant.NumOperands)
		{
			if (!IsNullOrUndef((Constant)constant.GetOperand(i)))
				return false;
		}
		return true;
	}

	static bool HasSection(GlobalObject object) => (object.mSection != null) && !object.mSection.IsEmpty;
	static bool IsSuitableForBSS(GlobalVariable global) => !global.mIsConstant && !HasSection(global) && IsNullOrUndef(global.Initializer);

	/// Whether an array ends with its only zero.
	static bool IsNullTerminatedString(Constant constant)
	{
		if (let text = constant as ConstantString)
			return !text.mBytes.IsEmpty && (text.mBytes.IndexOf('\0') == text.mBytes.Length - 1);
		if (constant is ConstantAggregateZero)
			return constant.mType.NumElements == 1;
		if (let aggregate = constant as ConstantAggregate)
		{
			for (int i < aggregate.NumOperands)
			{
				let element = aggregate.GetOperand(i) as ConstantInt;
				if ((element == null) || (element.IsNullValue != (i == aggregate.NumOperands - 1)))
					return false;
			}
			return true;
		}
		return false;
	}

	/// The kind of a constant that may be merged with others of the same size.
	static SectionKind GetKindForSize(uint64 size)
	{
		switch (size)
		{
		case 4: return .Const4;
		case 8: return .Const8;
		case 16: return .Const16;
		case 32: return .Const32;
		default: return .ReadOnly;
		}
	}

	/// The kind of a definition.
	public SectionKind GetKind(GlobalObject object)
	{
		let global = object as GlobalVariable;
		if (global == null)
			return .Text;
		let isBSS = IsSuitableForBSS(global) && !mMachine.mOptions.mNoZerosInBSS;
		if (global.mThreadLocal != .None)
			return isBSS ? (global.mLinkage.IsLocal ? SectionKind.ThreadBSSLocal : SectionKind.ThreadBSS) : SectionKind.ThreadData;
		if (global.mLinkage == .Common)
			return .Common;
		if (isBSS)
			return global.mLinkage.IsLocal ? .BSSLocal : ((global.mLinkage == .External) ? SectionKind.BSSExtern : SectionKind.BSS);
		if (HasSection(global))
		{
			let exclude = GetMetadata(global, .Exclude);
			if ((exclude != null) && exclude.mOperands.IsEmpty)
				return .Exclude;
		}
		if (!global.mIsConstant)
			return .Data;
		let initializer = global.Initializer;
		let relocation = GetRelocationInfo(initializer);
		if (relocation != .None)
		{
			// In static, ROPI and RWPI relocation models, the linker will resolve all addresses, so the relocation entries will actually be
			// constants by the time the app starts up.
			let model = mMachine.mRelocModel;
			return ((model == .PIC) || (model == .DynamicNoPIC)) && (relocation == .Global) ? .ReadOnlyWithRel : .ReadOnly;
		}
		// If the global is required to have a unique address, it can't be put into a mergable section: just drop it into the general read-only section
		// instead.
		if (global.mUnnamedAddr != .Global)
			return .ReadOnly;
		let type = initializer.mType;
		if (type.IsArray && type.ElementType.IsInteger && IsNullTerminatedString(initializer))
		{
			switch (type.ElementType.BitWidth)
			{
			case 8: return .CString1;
			case 16: return .CString2;
			case 32: return .CString4;
			}
		}
		return GetKindForSize(mLayout.AllocSize(type));
	}

	static MDNode GetMetadata(GlobalObject object, MDKind kind)
	{
		if (object.mMetadata != null)
		{
			for (let attachment in object.mMetadata)
			{
				if (attachment.mKind == (.)kind)
					return attachment.mNode;
			}
		}
		return null;
	}

	static bool HasPrefix(StringView name, StringView prefix) => name.StartsWith(prefix) && ((name.Length == prefix.Length) || (name[prefix.Length] == '.'));

	/// The kind that follows from the name of a section, or else kind.
	static SectionKind GetKindForName(StringView name, SectionKind kind)
	{
		switch (name)
		{
		case "__llvm_covmap", "__llvm_covfun", "__llvm_covdata", "__llvm_covnames", ".llvmbc", ".llvmcmd": return .Metadata;
		}
		if (HasPrefix(name, ".bss") || HasPrefix(name, ".sbss") || name.StartsWith(".gnu.linkonce.b.") || name.StartsWith(".llvm.linkonce.b.") ||
			name.StartsWith(".gnu.linkonce.sb.") || name.StartsWith(".llvm.linkonce.sb."))
			return .BSS;
		if (HasPrefix(name, ".tdata") || name.StartsWith(".gnu.linkonce.td.") || name.StartsWith(".llvm.linkonce.td."))
			return .ThreadData;
		if (HasPrefix(name, ".tbss") || name.StartsWith(".gnu.linkonce.tb.") || name.StartsWith(".llvm.linkonce.tb."))
			return .ThreadBSS;
		return kind;
	}

	static uint32 GetType(StringView name, SectionKind kind)
	{
		// Allows C variables with a section attribute to be notes.
		if (name.StartsWith(".note"))
			return ELF.SHT_NOTE;
		if (HasPrefix(name, ".init_array"))
			return ELF.SHT_INIT_ARRAY;
		if (HasPrefix(name, ".fini_array"))
			return ELF.SHT_FINI_ARRAY;
		if (HasPrefix(name, ".preinit_array"))
			return ELF.SHT_PREINIT_ARRAY;
		if (HasPrefix(name, ".llvm.offloading"))
			return ELF.SHT_LLVM_OFFLOADING;
		if (name == ".llvm.lto")
			return ELF.SHT_LLVM_LTO;
		return (kind.IsBSS || kind.IsThreadBSS) ? ELF.SHT_NOBITS : ELF.SHT_PROGBITS;
	}

	// Sections of globals

	/// The group of an object, and flags that do not depend on its kind.
	void GetObjectInfo(GlobalObject object, out StringView group, out bool isComdat, out uint32 flags)
	{
		group = "";
		isComdat = false;
		flags = 0;
		let comdat = object.mComdat;
		if (comdat != null)
		{
			if ((comdat.mSelection != "any") && (comdat.mSelection != "nodeduplicate"))
				CodeGenError.Fatal(scope $"ELF COMDATs only support SelectionKind::Any and SelectionKind::NoDeduplicate, '{comdat.mName}' cannot be lowered.");
			flags |= ELF.SHF_GROUP;
			group = comdat.mName;
			isComdat = comdat.mSelection == "any";
		}
		if (mMachine.IsLargeGlobalValue(object))
			flags |= ELF.SHF_X86_64_LARGE;
	}

	/// The symbol of the global that has to be linked for object to be linked.
	MCSymbol GetLinkedToSymbol(GlobalObject object)
	{
		let node = GetMetadata(object, .Associated);
		if (node == null)
			return null;
		let other = (node.mOperands[0] as ValueAsMetadata)?.Value as GlobalValue;
		return (other != null) ? GetSymbol(other) : null;
	}

	static StringView GetNameForKind(SectionKind kind, bool isLarge)
	{
		if (kind == .Text)
			return isLarge ? ".ltext" : ".text";
		if (kind.IsReadOnly)
			return isLarge ? ".lrodata" : ".rodata";
		if (kind.IsBSS)
			return isLarge ? ".lbss" : ".bss";
		if (kind == .ThreadData)
			return ".tdata";
		if (kind.IsThreadBSS)
			return ".tbss";
		if (kind == .Data)
			return isLarge ? ".ldata" : ".data";
		if (kind == .ReadOnlyWithRel)
			return isLarge ? ".ldata.rel.ro" : ".data.rel.ro";
		Runtime.FatalError("this kind of global has no section");
	}

	void AppendSectionName(String strBuffer, GlobalObject object, SectionKind kind, bool hasUniqueName, DataHotness hotness)
	{
		strBuffer.Append(GetNameForKind(kind, mMachine.IsLargeGlobalValue(object)));
		if (kind.IsString)
			strBuffer.AppendF($".str{kind.EntrySize}.{GetPreferredAlign((GlobalVariable)object)}");
		else if (kind.IsMergeableConst)
			strBuffer.AppendF($".cst{kind.EntrySize}");
		bool hasPrefix = false;
		// The hotness of a jump table counts more than that of its function.
		if (hotness != .Unknown)
		{
			strBuffer.Append((hotness == .Hot) ? ".hot" : ".unlikely");
			hasPrefix = true;
		}
		else if (let node = GetMetadata(object, .SectionPrefix))
		{
			let tag = node.mOperands[0] as MDString;
			if ((tag != null) && ((tag.mString == "section_prefix") || (tag.mString == "function_section_prefix")))
			{
				strBuffer.AppendF($".{((MDString)node.mOperands[1]).mString}");
				hasPrefix = true;
			}
		}
		if (hasUniqueName)
			AppendName(strBuffer..Append('.'), object);
		else if (hasPrefix)
			// Tells .text.<prefix>. from .text.<name of a function>.
			strBuffer.Append('.');
	}

	/// The section attribute, or the one of a clang pragma for this kind.
	static StringView GetExplicitSection(GlobalObject object, SectionKind kind)
	{
		let global = object as GlobalVariable;
		if ((global != null) && (global.mAttributes != null))
		{
			StringView name = "";
			if (kind.IsBSS)
				name = "bss-section";
			else if (kind.IsReadOnly)
				name = "rodata-section";
			else if (kind == .ReadOnlyWithRel)
				name = "relro-section";
			else if (kind == .Data)
				name = "data-section";
			if (!name.IsEmpty && (global.mAttributes.Get(name) != null))
				return global.mAttributes.Get(name).mString ?? "";
		}
		return HasSection(object) ? object.mSection : "";
	}

	/// Chooses the number of a section with a given name, so that everything in a section fits together.
	uint32 GetUniqueID(GlobalObject object, StringView name, SectionKind kind, ref uint32 flags, bool isRetained, bool isUnique)
	{
		if (isUnique)
			return mNextUniqueID++;
		// A section can have at most one associated section.
		if (GetMetadata(object, .Associated) != null)
		{
			flags |= ELF.SHF_LINK_ORDER;
			return mNextUniqueID++;
		}
		if (isRetained)
		{
			if (mMachine.mOptions.HasAssembler(236))
				flags |= ELF.SHF_GNU_RETAIN;
			return mNextUniqueID++;
		}
		// Numbers for sections are not available until binutils version 2.35.
		if (!mMachine.mOptions.HasAssembler(235))
		{
			flags &= ~ELF.SHF_MERGE;
			return MCSection.cNonUniqueID;
		}
		let isMergeable = (flags & ELF.SHF_MERGE) != 0;
		let isSeparate = mMachine.mOptions.mSeparateNamedSections;
		// The first section with a name is the generic one.
		if (!isMergeable && !mContext.IsGenericMergeableName(name))
			return isSeparate ? mNextUniqueID++ : MCSection.cNonUniqueID;
		// Symbols must be placed into sections with compatible entry sizes.
		let previous = mContext.GetUniqueIDForEntrySize(name, flags, kind.EntrySize);
		if ((previous != null) && (!isSeparate || (previous.Value == MCSection.cNonUniqueID)))
			return previous.Value;
		// The name that this symbol would have got anyway needs no number.
		if (isMergeable && MCContext.IsImplicitMergeableName(name) && name.StartsWith(AppendSectionName(.. scope .(), object, kind, false, .Unknown)))
			return MCSection.cNonUniqueID;
		return mNextUniqueID++;
	}

	/// The section for a definition, which nothing else gets into if isAlwaysUnique is set.
	public MCSection GetSection(GlobalObject object, SectionKind objectKind, bool isAlwaysUnique = false)
	{
		if (mContext.IsCOFF)
			return GetCOFFSection(object, objectKind);
		GetObjectInfo(object, let group, let isComdat, let extraFlags);
		let isRetained = mUsed.Contains(object);
		let explicitName = GetExplicitSection(object, objectKind);
		if (!explicitName.IsEmpty)
		{
			let kind = GetKindForName(explicitName, objectKind);
			var flags = kind.Flags | extraFlags;
			let uniqueID = GetUniqueID(object, explicitName, kind, ref flags, isRetained, isAlwaysUnique);
			let entrySize = mMachine.mOptions.HasAssembler(235) ? kind.EntrySize : 0;
			let section = mContext.GetELFSection(explicitName, GetType(explicitName, kind), flags, entrySize, group, isComdat, uniqueID,
				GetLinkedToSymbol(object));
			if (!mMachine.mOptions.HasAssembler(235) && ((section.mFlags & ELF.SHF_MERGE) != 0) && (section.mEntrySize != kind.EntrySize))
				CodeGenError.Fatal(scope $"Symbol '{object.Name}' from module '{object.mModule.mIdentifier}' required a section with entry-size={kind.EntrySize} but was placed in section '{explicitName}' with entry-size={section.mEntrySize}: Explicit assignment by pragma or attribute of an incompatible symbol to this section?");
			return section;
		}

		var flags = objectKind.Flags | extraFlags;
		// -ffunction-sections and -fdata-sections put each global into a section of its own.
		var isUnique = isAlwaysUnique || (object.mComdat != null);
		if (((flags & ELF.SHF_MERGE) == 0) && (objectKind != .Common))
			isUnique |= (objectKind == .Text) ? mMachine.mOptions.mFunctionSections : mMachine.mOptions.mDataSections;
		let linkedTo = GetLinkedToSymbol(object);
		if (linkedTo != null)
		{
			isUnique = true;
			flags |= ELF.SHF_LINK_ORDER;
		}
		if (isRetained && mMachine.mOptions.HasAssembler(236))
		{
			isUnique = true;
			flags |= ELF.SHF_GNU_RETAIN;
		}
		return GetImplicitSection(object, objectKind, isUnique, flags, group, isComdat, linkedTo);
	}

	MCSection GetImplicitSection(GlobalObject object, SectionKind kind, bool isUnique, uint32 flags, StringView group, bool isComdat, MCSymbol linkedTo,
		DataHotness hotness = .Unknown)
	{
		let hasUniqueName = isUnique && mMachine.mOptions.mUniqueSectionNames;
		let uniqueID = (isUnique && !hasUniqueName) ? mNextUniqueID++ : MCSection.cNonUniqueID;
		let name = AppendSectionName(.. scope .(), object, kind, hasUniqueName, hotness);
		return mContext.GetELFSection(name, GetType(name, kind), flags, kind.EntrySize, group, isComdat, uniqueID, linkedTo);
	}

	/// The given alignment, or else a good one for the type.
	public uint64 GetPreferredAlign(GlobalVariable global)
	{
		// Honors an explicit alignment precisely in a section that somebody else controls.
		if ((global.mAlign != 0) && HasSection(global))
			return global.mAlign;
		var alignment = mLayout.PreferredAlign(global.mValueType);
		if (global.mAlign != 0)
			alignment = (global.mAlign >= alignment) ? global.mAlign : Math.Max(global.mAlign, mLayout.ABIAlign(global.mValueType));
		else if ((global.Initializer != null) && (alignment < 16) && (mLayout.SizeInBits(global.mValueType) > 128))
			alignment = 16;
		return alignment;
	}

	/// The alignment that a definition gets, at least minimum unless it asks for less in a section of its own choice.
	public uint64 GetAlign(GlobalObject object, uint64 minimum = 1)
	{
		let global = object as GlobalVariable;
		let alignment = Math.Max((global != null) ? GetPreferredAlign(global) : 1, minimum);
		return ((object.mAlign != 0) && ((object.mAlign > alignment) || HasSection(object))) ? object.mAlign : alignment;
	}

	// Other sections

	/// The section for a constant that a function loads, which may need more alignment there.
	public MCSection GetConstantSection(Constant constant, ref uint64 alignment)
	{
		if (mContext.IsCOFF)
			return GetCOFFConstantSection(constant, ref alignment);
		let prefix = mMachine.mOptions.mPartitionsStaticData ? (mMachine.mStaticData?.GetSectionPrefix(constant) ?? "") : "";
		if (GetRelocationInfo(constant) != .None)
			return prefix.IsEmpty ? mContext.ObjectFileInfo.DataRelROSection :
				mContext.GetELFSection(scope $".data.rel.ro.{prefix}.", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_WRITE);
		let kind = GetKindForSize(mLayout.AllocSize(constant.mType));
		if (!prefix.IsEmpty)
			return kind.IsMergeableConst ?
				mContext.GetELFSection(scope $".rodata.cst{kind.EntrySize}.{prefix}.", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_MERGE, (.)kind.EntrySize) :
				mContext.GetELFSection(scope $".rodata.{prefix}.", ELF.SHT_PROGBITS, ELF.SHF_ALLOC);
		return kind.IsMergeableConst ? mContext.ObjectFileInfo.GetMergeableConstSection((.)kind.EntrySize) : mContext.ObjectFileInfo.ReadOnlySection;
	}

	public MCSection GetJumpTableSection(IRFunction func, DataHotness hotness = .Unknown)
	{
		if (mContext.IsCOFF)
			return GetCOFFJumpTableSection(func);
		// If the function can be removed, produce a unique section so that the table doesn't prevent the removal.
		let isUnique = mMachine.mOptions.mFunctionSections || (func.mComdat != null);
		if (!isUnique && !mMachine.mOptions.mPartitionsStaticData)
			return mContext.ObjectFileInfo.ReadOnlySection;
		GetObjectInfo(func, let group, let isComdat, let extraFlags);
		return GetImplicitSection(func, .ReadOnly, isUnique, ELF.SHF_ALLOC | extraFlags, group, isComdat, null, hotness);
	}

	/// The section for the addresses of functions that run at the start or the end of the program.
	public MCSection GetStructorSection(bool isConstructor, int priority, MCSymbol key)
	{
		if (mContext.IsCOFF)
			return GetCOFFStructorSection(isConstructor, priority, key);
		let name = scope String();
		var type = ELF.SHT_PROGBITS;
		if (mMachine.mOptions.mUseInitArray)
		{
			type = isConstructor ? ELF.SHT_INIT_ARRAY : ELF.SHT_FINI_ARRAY;
			name.Append(isConstructor ? ".init_array" : ".fini_array");
			if (priority != 65535)
				name.AppendF($".{priority}");
		}
		else
		{
			// These run from the end, so the priorities are the other way round.
			name.Append(isConstructor ? ".ctors" : ".dtors");
			if (priority != 65535)
				name.AppendF($".{65535 - priority:D5}");
		}
		return mContext.GetELFSection(name, type, ELF.SHF_ALLOC | ELF.SHF_WRITE | ((key != null) ? ELF.SHF_GROUP : 0), 0, (key != null) ? key.mName : "", true);
	}

	/// The section for a block that starts one.
	public MCSection GetBlockSection(MachineBasicBlock block, MCSection funcSection)
	{
		if (mContext.IsCOFF)
			CodeGenError.Fatal(scope $"'{block.mFunc.mSource.Name}': sections for blocks are not supported in COFF files");
		let func = block.mFunc.mSource;
		let name = scope String(funcSection.mName);
		uint32 uniqueID = MCSection.cNonUniqueID;
		if ((name == ".text") || name.StartsWith(".text."))
		{
			// All cold blocks for the same function go to the same section, and all exception blocks too.
			if (block.mSection.mType == .Cold)
				name..Set(CodeGenTuning.sColdTextPrefix)..Append(func.Name);
			else if (block.mSection.mType == .Exception)
				name..Set(".text.eh.")..Append(func.Name);
			else if (mMachine.mOptions.mUniqueBlockSectionNames)
				name..Append(name.EndsWith('.') ? "" : ".")..Append(block.Symbol.mName);
			else
				uniqueID = mNextUniqueID++;
		}
		else
			// If the original function has a custom non-dot-text section, then emit all basic block sections into that section too, each with a unique id.
			uniqueID = mNextUniqueID++;
		let hasComdat = func.mComdat != null;
		return mContext.GetELFSection(name, ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_EXECINSTR | (hasComdat ? ELF.SHF_GROUP : 0), 0, hasComdat ? func.mComdat.mName : "", hasComdat, uniqueID);
	}

	/// The section for the exception table of a function, or null for the one with its unwind information.
	public MCSection GetLSDASection(IRFunction func)
	{
		if (mContext.IsCOFF)
			return mContext.mAsmInfo.UsesWindowsCFI ? null : mContext.ObjectFileInfo.LSDASection;
		let section = mContext.ObjectFileInfo.LSDASection;
		let options = mMachine.mOptions;
		if ((func.mComdat == null) && !options.mFunctionSections)
			return section;
		var flags = section.mFlags;
		if (func.mComdat != null)
			flags |= ELF.SHF_GROUP;
		// The linker can remove the table with the function, if it accepts sections of both kinds in the same output section.
		let isLinked = options.mFunctionSections && options.mUsesIntegratedAssembler && (options.mBinutilsVersion >= 236);
		if (isLinked)
			flags |= ELF.SHF_LINK_ORDER;
		// Append the function name as the suffix like GCC.
		return mContext.GetELFSection(options.mUniqueSectionNames ? scope:: $"{section.mName}.{func.Name}" : section.mName, section.mType, flags, 0,
			(func.mComdat != null) ? func.mComdat.mName : "", (func.mComdat != null) && (func.mComdat.mSelection == "any"),
			MCSection.cNonUniqueID, isLinked ? GetSymbol(func) : null);
	}

	public MCSection CommandLineSection => mContext.GetELFSection(".GCC.command.line", ELF.SHT_PROGBITS, ELF.SHF_MERGE | ELF.SHF_STRINGS, 1);

	// Exception handling

	/// What the unwind information of a function refers to.
	public MCSymbol GetPersonalityReference(GlobalValue personality)
	{
		if ((mPersonalityEncoding & 0x80) == MCDwarf.DW_EH_PE_indirect)
			return mContext.GetOrCreateSymbol(scope $"DW.ref.{GetSymbol(personality).mName}");
		return GetSymbol(personality);
	}

	/// Emits a pointer to the personality function that all modules share.
	public void EmitPersonalityValue(MCStreamer streamer, MCSymbol symbol)
	{
		let size = mContext.mAsmInfo.mCodePointerSize;
		let label = mContext.GetOrCreateSymbol(scope $"DW.ref.{symbol.mName}");
		streamer.EmitSymbolAttribute(label, .Hidden);
		streamer.EmitSymbolAttribute(label, .Weak);
		streamer.SwitchSection(mContext.GetELFSection(scope $".data.{label.mName}", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_WRITE | ELF.SHF_GROUP, 0,
			label.mName, true));
		streamer.EmitValueToAlignment((.)size);
		streamer.EmitSymbolAttribute(label, .TypeObject);
		streamer.EmitELFSize(label, MCConstantExpr.Create(size, mContext));
		streamer.EmitLabel(label);
		streamer.EmitSymbolValue(symbol, size);
	}

	/// The value of the entry for a type in the table of a function.
	public MCExpr GetTypeReference(GlobalValue global, MCStreamer streamer)
	{
		var target = GetSymbol(global);
		if ((mTypeEncoding & MCDwarf.DW_EH_PE_indirect) != 0)
		{
			let stub = GetSymbolWithSuffix(global, ".DW.stub");
			bool isKnown = false;
			for (let entry in mStubs)
				isKnown |= entry.mStub == stub;
			if (!isKnown)
				mStubs.Add((stub, target));
			target = stub;
		}
		let reference = MCSymbolRefExpr.Create(target, mContext);
		switch (mTypeEncoding & 0x70)
		{
		case MCDwarf.DW_EH_PE_absptr: return reference;
		case MCDwarf.DW_EH_PE_pcrel:
			// Relative to a label here.
			let here = mContext.CreateTempSymbol();
			streamer.EmitLabel(here);
			return MCBinaryExpr.CreateSub(reference, MCSymbolRefExpr.Create(here, mContext), mContext);
		default: Runtime.FatalError("We do not support this DWARF encoding yet!");
		}
	}
}

static
{
	static void AppendName(this String self, GlobalValue global, TargetLoweringObjectFile file) => file.AppendName(self, global);
}
