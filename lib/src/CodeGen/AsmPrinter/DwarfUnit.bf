// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfUnit.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A unit and the entries that describe the types, namespaces and subprograms in it.
abstract class DwarfUnit : DIEUnit
{
	public const uint64 cEmissionLineTablesOnly = 2;
	public const uint64 cEmissionDirectivesOnly = 3;

	/// Unique among the units of the module.
	public readonly int mUniqueID;
	/// The DICompileUnit.
	public readonly MDNode mNode;
	/// Its language as a DW_LANG_ constant.
	public readonly uint32 mSourceLanguage;
	public readonly uint64 mEmissionKind;
	public readonly NameTableKind mNameTableKind;
	protected AsmPrinter mPrinter;
	public DwarfDebug mDebug;
	public DwarfFile mFile;
	/// The start of the unit within its section.
	public MCSymbol mBeginLabel;
	/// Emitted at the end to compute the length.
	public MCSymbol mEndLabel;
	/// The type of indices.
	DIE mIndexType;
	Dictionary<MDNode, DIE> mDIEs = new .() ~ delete _;
	/// Entries of virtual functions with the type that contains them.
	List<(DIE mDie, MDNode mType)> mContainingTypes = new .() ~ delete _;

	public enum NameTableKind
	{
		Default, GNU, None, Apple
	}

	protected this(uint32 tag, MDNode node, AsmPrinter printer, DwarfDebug debug, DwarfFile file, int uniqueID) : base(tag)
	{
		mNode = node;
		mPrinter = printer;
		mDebug = debug;
		mFile = file;
		mUniqueID = uniqueID;
		mEmissionKind = node.GetUInt("emissionKind");
		mNameTableKind = (.)node.GetUInt("nameTableKind");
		if (node.HasField("sourceLanguageName"))
			mSourceLanguage = Dwarf.LanguageOfName((.)node.GetUInt("sourceLanguageName"), (.)node.GetUInt("sourceLanguageVersion"));
		else
			mSourceLanguage = (.)node.GetUInt("language");
	}

	public bool IsDebugDirectivesOnly => mEmissionKind == cEmissionDirectivesOnly;
	protected int Version => mPrinter.DwarfVersion;
	protected bool IsStrict => mPrinter.mMachine.mOptions.mDwarf.mIsStrict;
	bool IsCompatibleWithVersion(int version) => !IsStrict || (Version >= version);
	public bool HasContent => mUnitDie.HasChildren;

	public abstract DwarfCompileUnit CompileUnit { get; }
	public abstract bool IsDwoUnit { get; }
	public abstract uint32 GetOrCreateSourceID(MDNode file);
	public abstract void EmitHeader(bool useOffsets);
	/// Without the length field.
	public virtual int HeaderSize => 2 + mPrinter.DwarfOffsetSize + 1 + ((Version >= 5) ? 1 : 0);
	/// With the field that holds the length.
	public int Length => (mPrinter.mContext.mIsDwarf64 ? 12 : 4) + HeaderSize + mUnitDie.mSize;
	/// For the tables of public names.
	public abstract void AddGlobalName(StringView name, DIE die, MDNode context);
	protected abstract void AddGlobalTypeName(MDNode type, DIE die, MDNode context);
	protected abstract void FinishNonUnitTypeDIE(DIE die, MDNode type);

	/// The lower bound of arrays that need none, or -1.
	int DefaultLowerBound
	{
		get
		{
			let version = Version;
			switch (mSourceLanguage)
			{
			case Dwarf.DW_LANG_C, Dwarf.DW_LANG_C89, Dwarf.DW_LANG_C_plus_plus:
				return 0;
			case Dwarf.DW_LANG_Fortran77, Dwarf.DW_LANG_Fortran90:
				return 1;
			case Dwarf.DW_LANG_C99, Dwarf.DW_LANG_ObjC, Dwarf.DW_LANG_ObjC_plus_plus:
				return (version >= 3) ? 0 : -1;
			case Dwarf.DW_LANG_Fortran95:
				return (version >= 3) ? 1 : -1;
			case Dwarf.DW_LANG_D, Dwarf.DW_LANG_Java, Dwarf.DW_LANG_Python, Dwarf.DW_LANG_UPC:
				return (version >= 4) ? 0 : -1;
			case Dwarf.DW_LANG_Ada83, Dwarf.DW_LANG_Ada95, Dwarf.DW_LANG_Cobol74, Dwarf.DW_LANG_Cobol85, Dwarf.DW_LANG_Modula2,
				Dwarf.DW_LANG_Pascal83, Dwarf.DW_LANG_PLI:
				return (version >= 4) ? 1 : -1;
			case Dwarf.DW_LANG_BLISS, Dwarf.DW_LANG_C11, Dwarf.DW_LANG_C_plus_plus_03, Dwarf.DW_LANG_C_plus_plus_11,
				Dwarf.DW_LANG_C_plus_plus_14, Dwarf.DW_LANG_Dylan, Dwarf.DW_LANG_Go, Dwarf.DW_LANG_Haskell, Dwarf.DW_LANG_OCaml,
				Dwarf.DW_LANG_OpenCL, Dwarf.DW_LANG_RenderScript, Dwarf.DW_LANG_Rust, Dwarf.DW_LANG_Swift:
				return (version >= 5) ? 0 : -1;
			case Dwarf.DW_LANG_Fortran03, Dwarf.DW_LANG_Fortran08, Dwarf.DW_LANG_Julia, Dwarf.DW_LANG_Modula3:
				return (version >= 5) ? 1 : -1;
			default:
				return -1;
			}
		}
	}

	/// Whether units can refer to one entry for a node of the type system.
	bool IsShareable(MDNode node)
	{
		if (IsDwoUnit && !mDebug.mShareAcrossDWOCUs)
			return false;
		return (node.IsType || (node.Is("DISubprogram") && !node.IsDefinition)) && !mDebug.mGenerateTypeUnits;
	}

	public DIE GetDIE(MDNode node)
	{
		if (node == null)
			return null;
		let map = IsShareable(node) ? mFile.mTypeDIEs : mDIEs;
		return map.TryGetValue(node, let die) ? die : null;
	}

	public void InsertDIE(MDNode node, DIE die)
	{
		let map = IsShareable(node) ? mFile.mTypeDIEs : mDIEs;
		map.TryAdd(node, die);
	}

	// Values

	protected void AddAttribute(DIEValueList list, uint32 attribute, uint32 form, DIEValue.Kind kind, uint64 integer, Object object = null,
		Object object2 = null)
	{
		// Values in blocks have no attribute to check.
		if ((attribute != 0) && IsStrict && (Version < Dwarf.AttributeVersion(attribute)))
			return;
		list.mValues.Add(.(attribute, form, kind, integer, object, object2));
	}

	public void AddFlag(DIE die, uint32 attribute) =>
		AddAttribute(die, attribute, (Version >= 4) ? Dwarf.DW_FORM_flag_present : Dwarf.DW_FORM_flag, .Integer, 1);

	public void AddUInt(DIEValueList list, uint32 attribute, uint32 form, uint64 value) => AddAttribute(list, attribute, form, .Integer, value);
	/// A number in the shortest form.
	public void AddUInt(DIE die, uint32 attribute, uint64 value) => AddUInt(die, attribute, DIEValue.BestForm(false, value), value);
	public void AddUInt(DIEBlock block, uint32 form, uint64 value) => AddUInt(block, 0, form, value);
	public void AddSInt(DIEValueList list, uint32 attribute, uint32 form, int64 value) => AddAttribute(list, attribute, form, .Integer, (.)value);
	public void AddSInt(DIE die, uint32 attribute, int64 value) => AddSInt(die, attribute, DIEValue.BestForm(true, (.)value), value);
	public void AddOp(DIEBlock block, uint64 op) => AddUInt(block, 0, Dwarf.DW_FORM_data1, op);

	void AddIntAsBlock(DIE die, uint32 attribute, APInt value)
	{
		let block = mDebug.mArena.CreateBlock();
		for (int i < value.Width / 8)
			AddUInt(block, Dwarf.DW_FORM_data1, (uint8)(value.GetWord(i / 8) >> (8 * (i & 7))));
		AddBlock(die, attribute, block);
	}

	void AddInt(DIE die, uint32 attribute, APInt value, bool isUnsigned)
	{
		if (value.Width > 64)
			AddIntAsBlock(die, attribute, value);
		else if (isUnsigned)
			AddUInt(die, attribute, value.ZExtValue);
		else
			AddSInt(die, attribute, value.SExtValue);
	}

	public void AddString(DIE die, uint32 attribute, StringView text)
	{
		if (IsDebugDirectivesOnly)
			return;
		if (mDebug.mUseInlineStrings)
		{
			AddAttribute(die, attribute, Dwarf.DW_FORM_string, .InlineString, 0, mDebug.mArena.Own(new String(text)));
			return;
		}
		uint32 form = IsDwoUnit ? Dwarf.DW_FORM_GNU_str_index : Dwarf.DW_FORM_strp;
		let pool = mFile.mStringPool;
		let isIndexed = mDebug.mUseStringOffsetsTable || IsDwoUnit;
		let entry = isIndexed ? pool.GetIndexedEntry(mPrinter, text) : pool.GetEntry(mPrinter, text);
		if (mDebug.mUseStringOffsetsTable)
		{
			form = (entry.mIndex > 0xFFFFFF) ? Dwarf.DW_FORM_strx4 : (entry.mIndex > 0xFFFF) ? Dwarf.DW_FORM_strx3 :
				(entry.mIndex > 0xFF) ? Dwarf.DW_FORM_strx2 : Dwarf.DW_FORM_strx1;
		}
		AddAttribute(die, attribute, form, .String, 0, entry);
	}

	public void AddLabel(DIEValueList list, uint32 attribute, uint32 form, MCSymbol label) => AddAttribute(list, attribute, form, .Label, 0, label);
	public void AddSectionOffset(DIE die, uint32 attribute, uint64 offset) => AddUInt(die, attribute, mDebug.SectionOffsetForm, offset);

	/// The start of the section if labels are described relative to it, or null.
	protected MCSymbol GetAddressBase(MCSymbol label)
	{
		if ((mDebug.mMinimizeAddr == .Form) || (mDebug.mMinimizeAddr == .Expressions))
		{
			if (label.IsInSection)
				return mDebug.GetSectionLabel(label.Section);
		}
		return null;
	}

	public void AddPoolOpAddress(DIEBlock block, MCSymbol label)
	{
		let baseLabel = GetAddressBase(label);
		let index = mDebug.mAddressPool.GetIndex((baseLabel != null) ? baseLabel : label);
		if (Version >= 5)
		{
			AddOp(block, Dwarf.DW_OP_addrx);
			AddUInt(block, Dwarf.DW_FORM_addrx, index);
		}
		else
		{
			AddOp(block, Dwarf.DW_OP_GNU_addr_index);
			AddUInt(block, Dwarf.DW_FORM_GNU_addr_index, index);
		}
		if ((baseLabel != null) && (baseLabel != label))
		{
			AddOp(block, Dwarf.DW_OP_const4u);
			AddLabelDelta(block, 0, label, baseLabel);
			AddOp(block, Dwarf.DW_OP_plus);
		}
	}

	public void AddOpAddress(DIEBlock block, MCSymbol symbol)
	{
		if ((Version >= 5) || mDebug.mHasSplitDwarf)
		{
			AddPoolOpAddress(block, symbol);
			return;
		}
		AddOp(block, Dwarf.DW_OP_addr);
		AddLabel(block, 0, Dwarf.DW_FORM_addr, symbol);
	}

	public void AddLabelDelta(DIEValueList list, uint32 attribute, MCSymbol high, MCSymbol low) =>
		AddAttribute(list, attribute, Dwarf.DW_FORM_data4, .Delta, 0, high, low);

	public void AddDIEEntry(DIE die, uint32 attribute, DIE entry)
	{
		// Entries that are in no unit yet will be in this one.
		let unit = die.Unit ?? this;
		let entryUnit = entry.Unit ?? this;
		AddAttribute(die, attribute, (unit == entryUnit) ? Dwarf.DW_FORM_ref4 : Dwarf.DW_FORM_ref_addr, .Entry, 0, entry);
	}

	/// Refers to a type unit.
	public void AddDIETypeSignature(DIE die, uint64 signature)
	{
		AddFlag(die, Dwarf.DW_AT_declaration);
		AddAttribute(die, Dwarf.DW_AT_signature, Dwarf.DW_FORM_ref_sig8, .Integer, signature);
	}

	public DIE CreateAndAddDIE(uint32 tag, DIE parent, MDNode node = null)
	{
		let die = parent.AddChild(mDebug.mArena.CreateDIE(tag));
		if (node != null)
			InsertDIE(node, die);
		return die;
	}

	public void AddBlock(DIE die, uint32 attribute, DIEBlock block)
	{
		block.ComputeSize(mPrinter.DwarfFormParams);
		AddBlock(die, attribute, block.BestForm(Version), block);
	}

	public void AddBlock(DIE die, uint32 attribute, uint32 form, DIEBlock block)
	{
		block.ComputeSize(mPrinter.DwarfFormParams);
		AddAttribute(die, attribute, form, .Block, 0, block);
	}

	public void AddExpressionBlock(DIE die, uint32 attribute, MDNode expression)
	{
		let dwarfExpression = scope DIEDwarfExpression(mPrinter, CompileUnit, mDebug.mArena.CreateLoc());
		dwarfExpression.SetMemoryLocationKind();
		dwarfExpression.AddExpression(scope .(expression));
		AddBlock(die, attribute, dwarfExpression.Finish());
	}

	/// A size or bound: a reference to a variable that has an entry, or an expression. Returns false for anything else.
	bool AddVariableOrExpression(DIE die, uint32 attribute, MDNode node)
	{
		if (node == null)
			return false;
		if (node.IsVariable)
		{
			if (let variable = GetDIE(node))
				AddDIEEntry(die, attribute, variable);
			return true;
		}
		if (node.Is("DIExpression"))
		{
			AddExpressionBlock(die, attribute, node);
			return true;
		}
		return false;
	}

	public void AddSourceLine(DIE die, uint32 line, uint32 column, MDNode file)
	{
		if (line == 0)
			return;
		AddUInt(die, Dwarf.DW_AT_decl_file, GetOrCreateSourceID(file));
		AddUInt(die, Dwarf.DW_AT_decl_line, line);
		if (column != 0)
			AddUInt(die, Dwarf.DW_AT_decl_column, column);
	}

	public void AddSourceLine(DIE die, MDNode node) => AddSourceLine(die, node.Line, node.Is("DILabel") ? node.Column : 0, node.File);

	/// Constants are extended to 64 bits even if they are shorter.
	public void AddConstantValue(DIE die, bool isUnsigned, uint64 value) =>
		AddUInt(die, Dwarf.DW_AT_const_value, isUnsigned ? Dwarf.DW_FORM_udata : Dwarf.DW_FORM_sdata, value);

	public void AddConstantValue(DIE die, APInt value, bool isUnsigned)
	{
		if (value.Width > 64)
			AddIntAsBlock(die, Dwarf.DW_AT_const_value, value);
		else
			AddConstantValue(die, isUnsigned, isUnsigned ? value.ZExtValue : (uint64)value.SExtValue);
	}

	/// The value of an integer or a floating-point number.
	public void AddConstantValue(DIE die, Constant constant, MDNode type)
	{
		if (let integer = constant as ConstantInt)
			AddConstantValue(die, integer.mValue, DwarfDebug.IsUnsignedDIType(type));
		else if (let number = constant as ConstantFP)
			AddConstantValue(die, number.mValue.mBits, true);
	}

	public void AddLinkageName(DIE die, StringView name)
	{
		if (name.IsEmpty)
			return;
		AddString(die, (Version >= 4) ? Dwarf.DW_AT_linkage_name : Dwarf.DW_AT_MIPS_linkage_name, DwarfDebug.DropManglingEscape(name));
	}

	public void AddTemplateParams(DIE die, Span<Metadata> templateParams)
	{
		for (let element in templateParams)
		{
			let node = element as MDNode;
			if (node == null)
				continue;
			if (node.Is("DITemplateTypeParameter"))
			{
				let child = CreateAndAddDIE(Dwarf.DW_TAG_template_type_parameter, die);
				// Void has no type.
				if (node.DeclaredType != null)
					AddType(child, node.DeclaredType);
				AddTemplateParamName(child, node);
			}
			else if (node.Is("DITemplateValueParameter"))
				ConstructTemplateValueParameter(die, node);
		}
	}

	void AddTemplateParamName(DIE die, MDNode node)
	{
		if (!node.Name.IsEmpty)
			AddString(die, Dwarf.DW_AT_name, node.Name);
		if (node.GetBool("defaulted") && IsCompatibleWithVersion(5))
			AddFlag(die, Dwarf.DW_AT_default_value);
	}

	void ConstructTemplateValueParameter(DIE parent, MDNode node)
	{
		let tag = node.Tag;
		let die = CreateAndAddDIE(tag, parent);
		if (tag == Dwarf.DW_TAG_template_value_parameter)
			AddType(die, node.DeclaredType);
		AddTemplateParamName(die, node);
		let value = node.GetField("value")?.mNode;
		if (let constant = (value as ValueAsMetadata)?.Value as Constant)
		{
			if (let global = constant as GlobalValue)
			{
				// The address of what is imported needs a load.
				if (global.mDLLStorage == .Import)
					return;
				let block = mDebug.mArena.CreateLoc();
				AddOpAddress(block, mPrinter.GetSymbol(global));
				// The value is the address itself.
				AddOp(block, Dwarf.DW_OP_stack_value);
				AddBlock(die, Dwarf.DW_AT_location, block);
			}
			else
				AddConstantValue(die, constant, node.DeclaredType);
		}
		else if (tag == Dwarf.DW_TAG_GNU_template_template_param)
		{
			if (let text = value as MDString)
				AddString(die, Dwarf.DW_AT_GNU_template_name, text.mString);
		}
		else if (tag == Dwarf.DW_TAG_GNU_template_parameter_pack)
		{
			if (let pack = value as MDNode)
				AddTemplateParams(die, pack.mOperands);
		}
	}

	void AddAccess(DIE die, MDNode node)
	{
		uint64 access;
		switch (node.Flags & DIFlags.cAccessibility)
		{
		case DIFlags.cProtected: access = Dwarf.DW_ACCESS_protected;
		case DIFlags.cPrivate: access = Dwarf.DW_ACCESS_private;
		case DIFlags.cPublic: access = Dwarf.DW_ACCESS_public;
		default: return;
		}
		AddUInt(die, Dwarf.DW_AT_accessibility, Dwarf.DW_FORM_data1, access);
	}

	public void AddAnnotations(DIE die, MDNode node)
	{
		for (let element in node.GetNodes("annotations"))
		{
			let annotation = (MDNode)element;
			let child = CreateAndAddDIE(Dwarf.DW_TAG_LLVM_annotation, die);
			AddString(child, Dwarf.DW_AT_name, ((MDString)annotation.mOperands[0]).mString);
			if (let text = annotation.mOperands[1] as MDString)
				AddString(child, Dwarf.DW_AT_const_value, text.mString);
			else if (let constant = (annotation.mOperands[1] as ValueAsMetadata)?.Value as ConstantInt)
				AddConstantValue(child, constant.mValue, true);
			else
				Runtime.FatalError("the value of an annotation is neither a string nor an integer");
		}
	}

	// Contexts and types

	public virtual DIE GetOrCreateContextDIE(MDNode context)
	{
		if ((context == null) || context.Is("DIFile") || context.Is("DICompileUnit"))
			return mUnitDie;
		if (context.IsType)
			return GetOrCreateTypeDIE(context);
		if (context.Is("DINamespace"))
			return GetOrCreateNamespace(context);
		if (context.Is("DISubprogram"))
			return GetOrCreateSubprogramDIE(context, null);
		if (context.Is("DIModule"))
			return GetOrCreateModule(context);
		return GetDIE(context);
	}

	/// The type of a type unit.
	public DIE CreateTypeUnitType(MDNode type)
	{
		let context = type.ScopeNode;
		let contextDie = GetOrCreateContextDIE(context);
		if (let die = GetDIE(type))
			return die;
		let die = CreateAndAddDIE(type.Tag, contextDie, type);
		ConstructCompositeType(die, type);
		UpdateAcceleratorTables(context, type, die);
		return die;
	}

	DIE CreateTypeDIE(MDNode context, DIE contextDie, MDNode type)
	{
		let die = CreateAndAddDIE(type.Tag, contextDie, type);
		if (type.Is("DISubrangeType"))
		{
			ConstructSubrangeType(die, type, false);
			return die;
		}
		if (type.Is("DICompositeType") && mDebug.mGenerateTypeUnits && !type.IsForwardDecl && (type.HasField("name") || type.HasField("identifier")))
		{
			if (type.HasField("identifier"))
			{
				// This is not the full type.
				AddGlobalType(type, die, context);
				mDebug.AddDwarfTypeUnitType(CompileUnit, type.GetString("identifier"), die, type);
			}
			else
			{
				UpdateAcceleratorTables(context, type, die);
				FinishNonUnitTypeDIE(die, type);
			}
			return die;
		}
		UpdateAcceleratorTables(context, type, die);
		switch (type.mKind.mName)
		{
		case "DICompositeType": ConstructCompositeType(die, type);
		case "DIFixedPointType": ConstructFixedPointType(die, type);
		case "DIBasicType": ConstructBasicType(die, type);
		case "DIStringType": ConstructStringType(die, type);
		case "DISubroutineType": ConstructSubroutineType(die, type);
		case "DIDerivedType": ConstructDerivedType(die, type);
		default: Runtime.FatalError(scope $"no debug information for a type of the kind {type.mKind.mName}");
		}
		return die;
	}

	public DIE GetOrCreateTypeDIE(MDNode type)
	{
		if (type == null)
			return null;
		let tag = type.Tag;
		if (((tag == Dwarf.DW_TAG_restrict_type) && (Version <= 2)) || ((tag == Dwarf.DW_TAG_atomic_type) && (Version < 5)))
			return GetOrCreateTypeDIE(type.BaseType);
		// Creating the context may create the type.
		let context = type.ScopeNode;
		let contextDie = GetOrCreateContextDIE(context);
		if (let die = GetDIE(type))
			return die;
		return ((DwarfUnit)contextDie.Unit).CreateTypeDIE(context, contextDie, type);
	}

	public void UpdateAcceleratorTables(MDNode context, MDNode type, DIE die)
	{
		let name = type.Name;
		if (name.IsEmpty || type.IsForwardDecl)
			return;
		uint8 flags = 0;
		let isComposite = type.Is("DICompositeType");
		let runtimeLanguage = isComposite ? type.GetUInt("runtimeLang") : 0;
		if (isComposite && ((runtimeLanguage == 0) || type.HasFlag(DIFlags.cObjcClassComplete)))
			flags = (.)Dwarf.DW_FLAG_type_implementation;
		mDebug.AddAccelType(this, name, die, flags);
		let identifier = type.GetString("identifier");
		if (isComposite && (name != identifier) && (runtimeLanguage == Dwarf.DW_LANG_Swift))
			mDebug.AddAccelType(this, identifier, die, flags);
		AddGlobalType(type, die, context);
	}

	static bool IsGlobalContext(MDNode context) => (context == null) || context.Is("DICompileUnit") || context.Is("DIFile") ||
		context.Is("DINamespace") || context.Is("DICommonBlock");

	void AddGlobalType(MDNode type, DIE die, MDNode context)
	{
		if (IsGlobalContext(context))
			AddGlobalTypeName(type, die, context);
	}

	public void AddType(DIE die, MDNode type, uint32 attribute = Dwarf.DW_AT_type)
	{
		if (type == null)
			Runtime.FatalError(scope $"an entry with {Dwarf.TagName(die.mTag)} needs a type");
		AddDIEEntry(die, attribute, GetOrCreateTypeDIE(type));
	}

	/// The names of the scopes around a global name, each with "::". Only for C++.
	public void AppendParentContext(MDNode context, String strBuffer)
	{
		if ((context == null) || !Dwarf.IsCPlusPlus(mSourceLanguage))
			return;
		let parents = scope List<MDNode>();
		for (var current = context; (current != null) && !current.Is("DICompileUnit"); current = current.ScopeNode)
			parents.Add(current);
		for (int i = parents.Count - 1; i >= 0; i--)
		{
			var name = parents[i].Name;
			if (name.IsEmpty && parents[i].Is("DINamespace"))
				name = "(anonymous namespace)";
			if (!name.IsEmpty)
				strBuffer..Append(name).Append("::");
		}
	}

	void AddEndianity(DIE die, MDNode type)
	{
		if (type.HasFlag(DIFlags.cBigEndian))
			AddUInt(die, Dwarf.DW_AT_endianity, Dwarf.DW_END_big);
		else if (type.HasFlag(DIFlags.cLittleEndian))
			AddUInt(die, Dwarf.DW_AT_endianity, Dwarf.DW_END_little);
	}

	void AddName(DIE die, MDNode node)
	{
		if (!node.Name.IsEmpty)
			AddString(die, Dwarf.DW_AT_name, node.Name);
	}

	void ConstructBasicType(DIE die, MDNode type)
	{
		AddName(die, type);
		let tag = type.Tag;
		if (tag == Dwarf.DW_TAG_unspecified_type)
			return;
		if (tag != Dwarf.DW_TAG_string_type)
			AddUInt(die, Dwarf.DW_AT_encoding, Dwarf.DW_FORM_data1, type.GetUInt("encoding"));
		let size = (type.SizeInBits + 7) / 8;
		AddUInt(die, Dwarf.DW_AT_byte_size, size);
		if (tag == Dwarf.DW_TAG_base_type)
		{
			let dataSize = type.GetUInt("dataSize");
			if ((dataSize != 0) && (dataSize != size * 8))
				AddUInt(die, Dwarf.DW_AT_bit_size, dataSize);
		}
		AddEndianity(die, type);
		let extra = type.GetUInt("num_extra_inhabitants");
		if (extra != 0)
			AddUInt(die, Dwarf.DW_AT_LLVM_num_extra_inhabitants, extra);
	}

	void ConstructFixedPointType(DIE die, MDNode type)
	{
		ConstructBasicType(die, type);
		switch (type.GetUInt("kind"))
		{
		case 0: AddSInt(die, Dwarf.DW_AT_binary_scale, Dwarf.DW_FORM_sdata, type.GetInt("factor"));
		case 1: AddSInt(die, Dwarf.DW_AT_decimal_scale, Dwarf.DW_FORM_sdata, type.GetInt("factor"));
		default:
			let constant = CreateAndAddDIE(Dwarf.DW_TAG_constant, GetOrCreateContextDIE(type.ScopeNode));
			let isUnsigned = type.GetUInt("encoding") != Dwarf.DW_ATE_signed_fixed;
			AddInt(constant, Dwarf.DW_AT_GNU_numerator, ParseWide(type.GetString("numerator")), isUnsigned);
			AddInt(constant, Dwarf.DW_AT_GNU_denominator, ParseWide(type.GetString("denominator")), isUnsigned);
			AddDIEEntry(die, Dwarf.DW_AT_small, constant);
		}
	}

	/// A number in the width that upstream's parser gives it: 64 bits, or more if it needs them.
	static APInt ParseWide(StringView text)
	{
		for (int width = 64; width <= 4096; width *= 2)
		{
			if (APInt.Parse(width, text) case .Ok(let value))
				return value;
		}
		Runtime.FatalError(scope $"{text} is not a number that debug information can hold");
	}

	void ConstructStringType(DIE die, MDNode type)
	{
		AddName(die, type);
		if (!AddVariableOrExpression(die, Dwarf.DW_AT_string_length, type.GetNode("stringLength") ?? type.GetNode("stringLengthExpression")))
			AddUInt(die, Dwarf.DW_AT_byte_size, type.SizeInBits >> 3);
		AddVariableOrExpression(die, Dwarf.DW_AT_data_location, type.GetNode("stringLocationExpression"));
		let encoding = type.GetUInt("encoding");
		if (encoding != 0)
			AddUInt(die, Dwarf.DW_AT_encoding, Dwarf.DW_FORM_data1, encoding);
	}

	void ConstructDerivedType(DIE die, MDNode type)
	{
		let tag = die.mTag;
		if (type.BaseType != null)
			AddType(die, type.BaseType);
		AddName(die, type);
		AddAnnotations(die, type);
		if ((tag == Dwarf.DW_TAG_typedef) && (Version >= 5) && (type.AlignInBytes > 0))
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, type.AlignInBytes);
		let size = type.SizeInBits >> 3;
		if ((size != 0) && (tag != Dwarf.DW_TAG_pointer_type) && (tag != Dwarf.DW_TAG_ptr_to_member_type) &&
			(tag != Dwarf.DW_TAG_reference_type) && (tag != Dwarf.DW_TAG_rvalue_reference_type))
			AddUInt(die, Dwarf.DW_AT_byte_size, size);
		if (tag == Dwarf.DW_TAG_ptr_to_member_type)
			AddDIEEntry(die, Dwarf.DW_AT_containing_type, GetOrCreateTypeDIE(type.GetNode("extraData")));
		AddAccess(die, type);
		if (!type.IsForwardDecl)
			AddSourceLine(die, type);
		let addressSpace = type.GetUInt("dwarfAddressSpace");
		if (addressSpace != uint32.MaxValue)
			AddUInt(die, Dwarf.DW_AT_address_class, Dwarf.DW_FORM_data4, addressSpace);
		if (tag == Dwarf.DW_TAG_template_alias)
			AddTemplateParams(die, type.GetNodes("extraData"));
		let key = type.GetUInt("ptrAuthKey");
		if (key != 0)
		{
			AddUInt(die, Dwarf.DW_AT_LLVM_ptrauth_key, Dwarf.DW_FORM_data1, key);
			if (type.GetBool("ptrAuthIsAddressDiscriminated"))
				AddFlag(die, Dwarf.DW_AT_LLVM_ptrauth_address_discriminated);
			AddUInt(die, Dwarf.DW_AT_LLVM_ptrauth_extra_discriminator, Dwarf.DW_FORM_data2, type.GetUInt("ptrAuthExtraDiscriminator"));
			if (type.GetBool("ptrAuthIsaPointer"))
				AddFlag(die, Dwarf.DW_AT_LLVM_ptrauth_isa_pointer);
			if (type.GetBool("ptrAuthAuthenticatesNullValues"))
				AddFlag(die, Dwarf.DW_AT_LLVM_ptrauth_authenticates_null_values);
		}
	}

	/// Returns the index of the object pointer in types, whose first is the type of the result, or -1.
	int ConstructSubprogramArguments(DIE die, Span<Metadata> types)
	{
		int objectPointer = -1;
		for (int i = 1; i < types.Length; i++)
		{
			let type = types[i] as MDNode;
			if (type == null)
			{
				CreateAndAddDIE(Dwarf.DW_TAG_unspecified_parameters, die);
				continue;
			}
			let argument = CreateAndAddDIE(Dwarf.DW_TAG_formal_parameter, die);
			AddType(argument, type);
			if (type.IsArtificial)
				AddFlag(argument, Dwarf.DW_AT_artificial);
			if (type.HasFlag(DIFlags.cObjectPointer))
				objectPointer = i;
		}
		return objectPointer;
	}

	void AddReferenceFlags(DIE die, MDNode node)
	{
		if (node.HasFlag(DIFlags.cLValueReference))
			AddFlag(die, Dwarf.DW_AT_reference);
		if (node.HasFlag(DIFlags.cRValueReference))
			AddFlag(die, Dwarf.DW_AT_rvalue_reference);
	}

	void AddCallingConvention(DIE die, MDNode subroutineType)
	{
		let convention = subroutineType.GetUInt("cc");
		if ((convention != 0) && (convention != Dwarf.DW_CC_normal))
			AddUInt(die, Dwarf.DW_AT_calling_convention, Dwarf.DW_FORM_data1, convention);
	}

	void ConstructSubroutineType(DIE die, MDNode type)
	{
		let types = type.GetNodes("types");
		if ((types.Length > 0) && (types[0] != null))
			AddType(die, (MDNode)types[0]);
		let isPrototyped = (types.Length != 2) || (types[1] != null);
		ConstructSubprogramArguments(die, types);
		if (isPrototyped && Dwarf.IsC(mSourceLanguage))
			AddFlag(die, Dwarf.DW_AT_prototyped);
		AddCallingConvention(die, type);
		AddReferenceFlags(die, type);
	}

	void AddDiscriminant(DIE variant, Constant discriminant, bool isUnsigned)
	{
		if (let integer = discriminant as ConstantInt)
		{
			AddInt(variant, Dwarf.DW_AT_discr_value, integer.mValue, isUnsigned);
			return;
		}
		if ((discriminant == null) || !discriminant.mType.IsArray || (discriminant.mType.NumElements % 2 != 0))
			return;
		let block = mDebug.mArena.CreateBlock();
		void AddNumber(APInt value)
		{
			if (isUnsigned)
				AddUInt(block, Dwarf.DW_FORM_udata, value.ZExtValue);
			else
				AddSInt(block, 0, Dwarf.DW_FORM_sdata, value.SExtValue);
		}
		for (int i = 0; i < (int)discriminant.mType.NumElements; i += 2)
		{
			let low = ((ConstantInt)discriminant.GetElement(i)).mValue;
			let high = ((ConstantInt)discriminant.GetElement(i + 1)).mValue;
			let isLabel = low == high;
			AddUInt(block, Dwarf.DW_FORM_data1, isLabel ? Dwarf.DW_DSC_label : Dwarf.DW_DSC_range);
			AddNumber(low);
			if (!isLabel)
				AddNumber(high);
		}
		AddBlock(variant, Dwarf.DW_AT_discr_list, block);
	}

	public void ConstructCompositeType(DIE die, MDNode type)
	{
		let tag = die.mTag;
		switch (tag)
		{
		case Dwarf.DW_TAG_array_type:
			ConstructArrayType(die, type);
		case Dwarf.DW_TAG_enumeration_type:
			ConstructEnumType(die, type);
		case Dwarf.DW_TAG_variant_part, Dwarf.DW_TAG_variant, Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_union_type, Dwarf.DW_TAG_class_type,
			Dwarf.DW_TAG_namelist:
			ConstructElements(die, type);
		default:
		}
		AddName(die, type);
		let runtimeLanguage = type.GetUInt("runtimeLang");
		if ((runtimeLanguage == Dwarf.DW_LANG_Swift) && type.HasField("identifier"))
			AddString(die, Dwarf.DW_AT_linkage_name, type.GetString("identifier"));
		AddAnnotations(die, type);
		if ((tag != Dwarf.DW_TAG_enumeration_type) && (tag != Dwarf.DW_TAG_class_type) && (tag != Dwarf.DW_TAG_structure_type) &&
			(tag != Dwarf.DW_TAG_union_type))
			return;
		let isForward = type.IsForwardDecl;
		if (!AddVariableOrExpression(die, Dwarf.DW_AT_bit_size, type.GetNode("size")))
		{
			let size = type.SizeInBits >> 3;
			if ((size != 0) && (!isForward || (tag == Dwarf.DW_TAG_enumeration_type)))
				AddUInt(die, Dwarf.DW_AT_byte_size, size);
			else if (!isForward)
				AddUInt(die, Dwarf.DW_AT_byte_size, 0);
		}
		if (isForward)
			AddFlag(die, Dwarf.DW_AT_declaration);
		AddAccess(die, type);
		if (!isForward)
			AddSourceLine(die, type);
		if (runtimeLanguage != 0)
			AddUInt(die, Dwarf.DW_AT_APPLE_runtime_class, Dwarf.DW_FORM_data1, runtimeLanguage);
		if (type.AlignInBytes != 0)
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, type.AlignInBytes);
		let extra = type.GetUInt("num_extra_inhabitants");
		if (extra != 0)
			AddUInt(die, Dwarf.DW_AT_LLVM_num_extra_inhabitants, extra);
	}

	/// The members of a class, or of what is like one.
	void ConstructElements(DIE die, MDNode type)
	{
		let tag = die.mTag;
		MDNode discriminator = null;
		if (tag == Dwarf.DW_TAG_variant_part)
		{
			discriminator = type.GetNode("discriminator");
			if (discriminator != null)
				AddDIEEntry(die, Dwarf.DW_AT_discr, GetDIE(discriminator) ?? ConstructMember(die, discriminator));
		}
		if ((tag == Dwarf.DW_TAG_class_type) || (tag == Dwarf.DW_TAG_structure_type) || (tag == Dwarf.DW_TAG_union_type))
			AddTemplateParams(die, type.GetNodes("templateParams"));
		for (let element in type.GetNodes("elements"))
		{
			let node = element as MDNode;
			if (node == null)
				continue;
			if (node.Is("DISubprogram"))
				GetOrCreateSubprogramDIE(node, null);
			else if (node.Is("DIDerivedType"))
			{
				if (node.Tag == Dwarf.DW_TAG_friend)
					AddType(CreateAndAddDIE(Dwarf.DW_TAG_friend, die), node.BaseType, Dwarf.DW_AT_friend);
				else if (node.HasFlag(DIFlags.cStaticMember))
					GetOrCreateStaticMemberDIE(node);
				else if (tag == Dwarf.DW_TAG_variant_part)
				{
					let variant = CreateAndAddDIE(Dwarf.DW_TAG_variant, die);
					if (let discriminant = GetExtraConstant(node))
						AddDiscriminant(variant, discriminant, DwarfDebug.IsUnsignedDIType(discriminator.BaseType));
					// The members of a DW_TAG_variant go right into the entry.
					let member = node.BaseType;
					if ((member != null) && member.Is("DICompositeType") && (member.Tag == Dwarf.DW_TAG_variant))
						ConstructCompositeType(variant, member);
					else
						ConstructMember(variant, node);
				}
				else
					ConstructMember(die, node);
			}
			else if (node.Is("DIObjCProperty"))
			{
				let property = CreateAndAddDIE(node.Tag, die, node);
				AddString(property, Dwarf.DW_AT_APPLE_property_name, node.Name);
				if (node.DeclaredType != null)
					AddType(property, node.DeclaredType);
				AddSourceLine(property, node);
				if (!node.GetString("getter").IsEmpty)
					AddString(property, Dwarf.DW_AT_APPLE_property_getter, node.GetString("getter"));
				if (!node.GetString("setter").IsEmpty)
					AddString(property, Dwarf.DW_AT_APPLE_property_setter, node.GetString("setter"));
				let attributes = node.GetUInt("attributes");
				if (attributes != 0)
					AddUInt(property, Dwarf.DW_AT_APPLE_property_attribute, attributes);
			}
			else if (node.Is("DICompositeType"))
			{
				if (node.Tag == Dwarf.DW_TAG_variant_part)
					ConstructCompositeType(CreateAndAddDIE(Dwarf.DW_TAG_variant_part, die), node);
			}
			else if (tag == Dwarf.DW_TAG_namelist)
			{
				if (let variable = GetDIE(node))
					AddDIEEntry(CreateAndAddDIE(Dwarf.DW_TAG_namelist_item, die), Dwarf.DW_AT_namelist_item, variable);
			}
		}
		if (type.HasFlag(DIFlags.cAppleBlock))
			AddFlag(die, Dwarf.DW_AT_APPLE_block);
		if (type.HasFlag(DIFlags.cExportSymbols))
			AddFlag(die, Dwarf.DW_AT_export_symbols);
		// GDB expects this to refer to the base class with the vtable.
		if (let holder = type.GetNode("vtableHolder"))
			AddDIEEntry(die, Dwarf.DW_AT_containing_type, GetOrCreateTypeDIE(holder));
		if (type.HasFlag(DIFlags.cObjcClassComplete))
			AddFlag(die, Dwarf.DW_AT_APPLE_objc_complete_type);
		if (IsCompatibleWithVersion(5))
		{
			if (type.HasFlag(DIFlags.cTypePassByValue))
				AddUInt(die, Dwarf.DW_AT_calling_convention, Dwarf.DW_FORM_data1, Dwarf.DW_CC_pass_by_value);
			else if (type.HasFlag(DIFlags.cTypePassByReference))
				AddUInt(die, Dwarf.DW_AT_calling_convention, Dwarf.DW_FORM_data1, Dwarf.DW_CC_pass_by_reference);
		}
		if (let specification = type.GetNode("specification"))
			AddDIEEntry(die, Dwarf.DW_AT_specification, GetOrCreateContextDIE(specification));
	}

	DIE GetOrCreateNamespace(MDNode node)
	{
		let context = GetOrCreateContextDIE(node.ScopeNode);
		if (let die = GetDIE(node))
			return die;
		let die = CreateAndAddDIE(Dwarf.DW_TAG_namespace, context, node);
		var name = node.Name;
		if (name.IsEmpty)
			name = "(anonymous namespace)";
		else
			AddString(die, Dwarf.DW_AT_name, name);
		mDebug.AddAccelNamespace(this, name, die);
		AddGlobalName(name, die, node.ScopeNode);
		if (node.GetBool("exportSymbols"))
			AddFlag(die, Dwarf.DW_AT_export_symbols);
		return die;
	}

	DIE GetOrCreateModule(MDNode node)
	{
		let context = GetOrCreateContextDIE(node.ScopeNode);
		if (let die = GetDIE(node))
			return die;
		let die = CreateAndAddDIE(Dwarf.DW_TAG_module, context, node);
		if (!node.Name.IsEmpty)
		{
			AddString(die, Dwarf.DW_AT_name, node.Name);
			AddGlobalName(node.Name, die, node.ScopeNode);
		}
		if (!node.GetString("configMacros").IsEmpty)
			AddString(die, Dwarf.DW_AT_LLVM_config_macros, node.GetString("configMacros"));
		if (!node.GetString("includePath").IsEmpty)
			AddString(die, Dwarf.DW_AT_LLVM_include_path, node.GetString("includePath"));
		if (!node.GetString("apinotes").IsEmpty)
			AddString(die, Dwarf.DW_AT_LLVM_apinotes, node.GetString("apinotes"));
		if (node.File != null)
			AddUInt(die, Dwarf.DW_AT_decl_file, GetOrCreateSourceID(node.File));
		if (node.Line != 0)
			AddUInt(die, Dwarf.DW_AT_decl_line, node.Line);
		if (node.GetBool("isDecl"))
			AddFlag(die, Dwarf.DW_AT_declaration);
		return die;
	}

	// Subprograms

	protected static bool ShouldPlaceInUnitDIE(MDNode subprogram, bool isMinimal) => isMinimal || (subprogram.GetNode("declaration") != null);

	protected DIE GetOrCreateSubprogramContextDIE(MDNode subprogram, bool ignoreScope) =>
		ignoreScope ? mUnitDie : GetOrCreateContextDIE(subprogram.ScopeNode);

	/// func is the function that a definition describes, if it is known.
	public virtual DIE GetOrCreateSubprogramDIE(MDNode subprogram, IRFunction func, bool isMinimal = false)
	{
		let context = GetOrCreateSubprogramContextDIE(subprogram, ShouldPlaceInUnitDIE(subprogram, isMinimal));
		if (let die = GetDIE(subprogram))
			return die;
		let declaration = subprogram.GetNode("declaration");
		if ((declaration != null) && !isMinimal)
		{
			// The declaration comes first, and may have created the definition.
			GetOrCreateSubprogramDIE(declaration, null);
			if (let die = GetDIE(subprogram))
				return die;
		}
		let die = CreateAndAddDIE(Dwarf.DW_TAG_subprogram, context, subprogram);
		// The rest of a definition depends on whether it gets inlined.
		if (!subprogram.IsDefinition)
			((DwarfUnit)die.Unit).ApplySubprogramAttributes(subprogram, die, false);
		return die;
	}

	bool ApplySubprogramDefinitionAttributes(MDNode subprogram, DIE die, bool isMinimal)
	{
		DIE declarationDie = null;
		StringView declarationLinkageName = "";
		let declaration = subprogram.GetNode("declaration");
		if ((declaration != null) && !isMinimal)
		{
			let declared = declaration.DeclaredType.GetNodes("types");
			let defined = subprogram.DeclaredType.GetNodes("types");
			if ((declared.Length > 0) && (defined.Length > 0) && (defined[0] != null) && (defined[0] != declared[0]))
				AddType(die, (MDNode)defined[0]);
			declarationDie = GetDIE(declaration);
			if (mDebug.mUseAllLinkageNames)
				declarationLinkageName = declaration.LinkageName;
			let declarationFile = GetOrCreateSourceID(declaration.File);
			let file = GetOrCreateSourceID(subprogram.File);
			if (declarationFile != file)
				AddUInt(die, Dwarf.DW_AT_decl_file, file);
			if (subprogram.Line != declaration.Line)
				AddUInt(die, Dwarf.DW_AT_decl_line, subprogram.Line);
		}
		AddTemplateParams(die, subprogram.GetNodes("templateParams"));
		let linkageName = subprogram.LinkageName;
		if ((declarationLinkageName != linkageName) && (mDebug.mUseAllLinkageNames || mFile.mAbstractScopeDIEs.ContainsKey(subprogram)))
			AddLinkageName(die, linkageName);
		if (declarationDie == null)
			return false;
		// The declaration has the other attributes.
		AddDIEEntry(die, Dwarf.DW_AT_specification, declarationDie);
		return true;
	}

	/// With skipAttributes only what line tables need.
	protected void ApplySubprogramAttributes(MDNode subprogram, DIE die, bool skipAttributes)
	{
		let skipLocation = skipAttributes && !mNode.GetBool("debugInfoForProfiling");
		if (!skipLocation && ApplySubprogramDefinitionAttributes(subprogram, die, skipAttributes))
			return;
		AddName(die, subprogram);
		AddAnnotations(die, subprogram);
		if (!skipLocation)
			AddSourceLine(die, subprogram);
		if (skipAttributes)
			return;
		if (subprogram.HasFlag(DIFlags.cPrototyped) && Dwarf.IsC(mSourceLanguage))
			AddFlag(die, Dwarf.DW_AT_prototyped);
		if (subprogram.HasSPFlag(DIFlags.cSPObjCDirect))
			AddFlag(die, Dwarf.DW_AT_APPLE_objc_direct);
		Span<Metadata> types = default;
		if (let type = subprogram.DeclaredType)
		{
			types = type.GetNodes("types");
			AddCallingConvention(die, type);
		}
		if ((types.Length > 0) && (types[0] != null))
			AddType(die, (MDNode)types[0]);
		let virtuality = subprogram.SPFlags & DIFlags.cSPVirtuality;
		if (virtuality != 0)
		{
			AddUInt(die, Dwarf.DW_AT_virtuality, Dwarf.DW_FORM_data1, virtuality);
			let index = subprogram.GetUInt("virtualIndex");
			if (index != uint32.MaxValue)
			{
				let block = mDebug.mArena.CreateLoc();
				AddOp(block, Dwarf.DW_OP_constu);
				AddUInt(block, Dwarf.DW_FORM_udata, index);
				AddBlock(die, Dwarf.DW_AT_vtable_elem_location, block);
			}
			mContainingTypes.Add((die, subprogram.GetNode("containingType")));
		}
		if (!subprogram.IsDefinition)
		{
			AddFlag(die, Dwarf.DW_AT_declaration);
			// The arguments of definitions are variables.
			let objectPointer = ConstructSubprogramArguments(die, types);
			if ((objectPointer > 0) && mDebug.TuneForLLDB && (Version >= 5))
				AddSInt(die, Dwarf.DW_AT_object_pointer, Dwarf.DW_FORM_implicit_const, objectPointer - 1);
		}
		for (let type in subprogram.GetNodes("thrownTypes"))
			AddType(CreateAndAddDIE(Dwarf.DW_TAG_thrown_type, die), (MDNode)type);
		if (subprogram.IsArtificial)
			AddFlag(die, Dwarf.DW_AT_artificial);
		if (!subprogram.HasSPFlag(DIFlags.cSPLocalToUnit))
			AddFlag(die, Dwarf.DW_AT_external);
		if (mDebug.mHasAppleExtensionAttributes && subprogram.HasSPFlag(DIFlags.cSPOptimized))
			AddFlag(die, Dwarf.DW_AT_APPLE_optimized);
		AddReferenceFlags(die, subprogram);
		if (subprogram.HasFlag(DIFlags.cNoReturn))
			AddFlag(die, Dwarf.DW_AT_noreturn);
		AddAccess(die, subprogram);
		if (subprogram.HasFlag(DIFlags.cExplicit))
			AddFlag(die, Dwarf.DW_AT_explicit);
		if (subprogram.HasSPFlag(DIFlags.cSPMainSubprogram))
			AddFlag(die, Dwarf.DW_AT_main_subprogram);
		if (subprogram.HasSPFlag(DIFlags.cSPPure))
			AddFlag(die, Dwarf.DW_AT_pure);
		if (subprogram.HasSPFlag(DIFlags.cSPElemental))
			AddFlag(die, Dwarf.DW_AT_elemental);
		if (subprogram.HasSPFlag(DIFlags.cSPRecursive))
			AddFlag(die, Dwarf.DW_AT_recursive);
		if (!subprogram.GetString("targetFuncName").IsEmpty)
			AddString(die, Dwarf.DW_AT_trampoline, subprogram.GetString("targetFuncName"));
		if ((Version >= 5) && subprogram.HasSPFlag(DIFlags.cSPDeleted))
			AddFlag(die, Dwarf.DW_AT_deleted);
	}

	// Arrays and enumerations

	void ConstructSubrangeType(DIE die, MDNode type, bool isForArray)
	{
		AddName(die, type);
		if (type.BaseType != null)
			AddType(die, type.BaseType);
		AddSourceLine(die, type);
		if (type.SizeInBits != 0)
			AddUInt(die, Dwarf.DW_AT_byte_size, type.SizeInBits >> 3);
		if (type.AlignInBytes != 0)
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, type.AlignInBytes);
		AddEndianity(die, type);
		let defaultLowerBound = DefaultLowerBound;
		void AddBound(uint32 attribute, StringView field)
		{
			let node = type.GetNode(field);
			if ((node != null) && node.Is("DIDerivedType"))
			{
				if (let bound = GetDIE(node))
					AddDIEEntry(die, attribute, bound);
				return;
			}
			if (AddVariableOrExpression(die, attribute, node))
				return;
			let value = type.GetConstantInt(field);
			if (!value.HasValue)
				return;
			if (attribute == Dwarf.DW_AT_GNU_bias)
			{
				if (value.Value != 0)
					AddUInt(die, attribute, Dwarf.DW_FORM_sdata, (.)value.Value);
			}
			else if ((attribute != Dwarf.DW_AT_lower_bound) || (defaultLowerBound == -1) || (value.Value != defaultLowerBound) || !isForArray)
				AddSInt(die, attribute, Dwarf.DW_FORM_sdata, value.Value);
		}
		AddBound(Dwarf.DW_AT_lower_bound, "lowerBound");
		AddBound(Dwarf.DW_AT_upper_bound, "upperBound");
		AddBound(Dwarf.DW_AT_bit_stride, "stride");
		AddBound(Dwarf.DW_AT_GNU_bias, "bias");
	}

	/// A dimension of an array.
	void ConstructSubrange(DIE parent, MDNode subrange)
	{
		let isGeneric = subrange.Is("DIGenericSubrange");
		let die = CreateAndAddDIE(isGeneric ? Dwarf.DW_TAG_generic_subrange : Dwarf.DW_TAG_subrange_type, parent);
		AddDIEEntry(die, Dwarf.DW_AT_type, IndexType);
		let defaultLowerBound = DefaultLowerBound;
		void AddBound(uint32 attribute, StringView field)
		{
			let node = subrange.GetNode(field);
			int64? value = null;
			if (isGeneric && (node != null) && node.Is("DIExpression"))
			{
				let elements = scope List<uint64>();
				DIExpr.GetElements(node, elements);
				let isSigned = DIExpr.IsConstant(elements);
				if (isSigned.HasValue && isSigned.Value)
					value = (int64)elements[1];
			}
			if (!value.HasValue)
			{
				if (AddVariableOrExpression(die, attribute, node))
					return;
				value = subrange.GetConstantInt(field);
				if (!value.HasValue)
					return;
			}
			if (!isGeneric && (attribute == Dwarf.DW_AT_count))
			{
				if (value.Value != -1)
					AddUInt(die, attribute, (uint64)value.Value);
			}
			else if ((attribute != Dwarf.DW_AT_lower_bound) || (defaultLowerBound == -1) || (value.Value != defaultLowerBound))
				AddSInt(die, attribute, Dwarf.DW_FORM_sdata, value.Value);
		}
		AddBound(Dwarf.DW_AT_lower_bound, "lowerBound");
		AddBound(Dwarf.DW_AT_count, "count");
		AddBound(Dwarf.DW_AT_upper_bound, "upperBound");
		AddBound(Dwarf.DW_AT_byte_stride, "stride");
	}

	DIE IndexType
	{
		get
		{
			if (mIndexType == null)
			{
				mIndexType = CreateAndAddDIE(Dwarf.DW_TAG_base_type, mUnitDie);
				AddString(mIndexType, Dwarf.DW_AT_name, "__ARRAY_SIZE_TYPE__");
				AddUInt(mIndexType, Dwarf.DW_AT_byte_size, 8);
				AddUInt(mIndexType, Dwarf.DW_AT_encoding, Dwarf.DW_FORM_data1,
					Dwarf.IsFortran(mSourceLanguage) ? Dwarf.DW_ATE_signed : Dwarf.DW_ATE_unsigned);
				mDebug.AddAccelType(this, "__ARRAY_SIZE_TYPE__", mIndexType, 0);
			}
			return mIndexType;
		}
	}

	/// Whether a vector is larger than its elements together.
	static bool IsPaddedVector(MDNode type)
	{
		let elements = type.GetNodes("elements");
		let count = (elements.Length > 0) ? ((MDNode)elements[0]).GetConstantInt("count").GetValueOrDefault() : 0;
		return type.SizeInBits != (uint64)count * type.BaseType.SizeInBits;
	}

	void ConstructArrayType(DIE die, MDNode type)
	{
		if (type.HasFlag(DIFlags.cVector))
		{
			AddFlag(die, Dwarf.DW_AT_GNU_vector);
			if (IsPaddedVector(type))
				AddUInt(die, Dwarf.DW_AT_byte_size, type.SizeInBits / 8);
		}
		AddVariableOrExpression(die, Dwarf.DW_AT_data_location, type.GetNode("dataLocation"));
		AddVariableOrExpression(die, Dwarf.DW_AT_associated, type.GetNode("associated"));
		AddVariableOrExpression(die, Dwarf.DW_AT_allocated, type.GetNode("allocated"));
		if (let rank = type.GetConstantInt("rank"))
			AddSInt(die, Dwarf.DW_AT_rank, Dwarf.DW_FORM_sdata, rank);
		else if ((type.GetNode("rank") != null) && type.GetNode("rank").Is("DIExpression"))
			AddExpressionBlock(die, Dwarf.DW_AT_rank, type.GetNode("rank"));
		if (let stride = type.GetConstantInt("bitStride"))
			AddUInt(die, Dwarf.DW_AT_bit_stride, (uint64)stride);
		AddType(die, type.BaseType);
		for (let element in type.GetNodes("elements"))
		{
			let node = element as MDNode;
			if (node == null)
				continue;
			if (node.Is("DISubrangeType"))
				ConstructSubrangeType(CreateAndAddDIE(node.Tag, die, type), node, true);
			else if (node.Is("DISubrange") || node.Is("DIGenericSubrange"))
				ConstructSubrange(die, node);
		}
	}

	void ConstructEnumType(DIE die, MDNode type)
	{
		let underlying = type.BaseType;
		let isUnsigned = (underlying != null) && DwarfDebug.IsUnsignedDIType(underlying);
		if (underlying != null)
		{
			if (IsCompatibleWithVersion(3))
				AddType(die, underlying);
			if ((Version >= 4) && type.HasFlag(DIFlags.cEnumClass))
				AddFlag(die, Dwarf.DW_AT_enum_class);
		}
		if (type.HasField("enumKind"))
			AddUInt(die, Dwarf.DW_AT_APPLE_enum_kind, Dwarf.DW_FORM_data1, type.GetUInt("enumKind"));
		let context = type.ScopeNode;
		let areIndexed = IsGlobalContext(context);
		for (let element in type.GetNodes("elements"))
		{
			let node = element as MDNode;
			if ((node == null) || !node.Is("DIEnumerator"))
				continue;
			let enumerator = CreateAndAddDIE(Dwarf.DW_TAG_enumerator, die);
			AddString(enumerator, Dwarf.DW_AT_name, node.Name);
			AddConstantValue(enumerator, ParseWide(node.GetString("value")), isUnsigned);
			if (areIndexed)
				AddGlobalName(node.Name, enumerator, context);
		}
	}

	public void ConstructContainingTypes()
	{
		for (let (die, type) in mContainingTypes)
		{
			if (let typeDie = GetDIE(type))
				AddDIEEntry(die, Dwarf.DW_AT_containing_type, typeDie);
		}
	}

	// Members

	DIE ConstructMember(DIE parent, MDNode member)
	{
		let tag = member.Tag;
		let die = CreateAndAddDIE(tag, parent, member);
		AddName(die, member);
		AddAnnotations(die, member);
		if (member.BaseType != null)
			AddType(die, member.BaseType);
		AddSourceLine(die, member);
		let isVirtual = (member.Flags & DIFlags.cVirtual) != 0;
		if ((tag == Dwarf.DW_TAG_inheritance) && isVirtual)
		{
			// The offset of a virtual base is in the vtable: address + *((*address) - offset)
			let block = mDebug.mArena.CreateLoc();
			AddOp(block, Dwarf.DW_OP_dup);
			AddOp(block, Dwarf.DW_OP_deref);
			AddOp(block, Dwarf.DW_OP_constu);
			AddUInt(block, Dwarf.DW_FORM_udata, member.OffsetInBits);
			AddOp(block, Dwarf.DW_OP_minus);
			AddOp(block, Dwarf.DW_OP_deref);
			AddOp(block, Dwarf.DW_OP_plus);
			AddBlock(die, Dwarf.DW_AT_data_member_location, block);
		}
		else
			AddMemberLocation(die, member);
		AddAccess(die, member);
		if (isVirtual)
			AddUInt(die, Dwarf.DW_AT_virtuality, Dwarf.DW_FORM_data1, Dwarf.DW_VIRTUALITY_virtual);
		let property = member.GetNode("extraData");
		if ((property != null) && property.Is("DIObjCProperty"))
		{
			if (let propertyDie = GetDIE(property))
				AddAttribute(die, Dwarf.DW_AT_APPLE_property, Dwarf.DW_FORM_ref4, .Entry, 0, propertyDie);
		}
		if (member.IsArtificial)
			AddFlag(die, Dwarf.DW_AT_artificial);
		return die;
	}

	/// The value of a static member or a discriminant, which may be in a tuple.
	static Constant GetExtraConstant(MDNode member)
	{
		if (let constant = member.GetValue("extraData") as Constant)
			return constant;
		let tuple = member.GetNode("extraData");
		return ((tuple != null) && (tuple.mKind == null) && (tuple.mOperands.Count == 1)) ? (tuple.mOperands[0] as ValueAsMetadata)?.Value as Constant : null;
	}

	void AddMemberLocation(DIE die, MDNode member)
	{
		uint64 size = 0;
		uint64 fieldSize = 0;
		let isBitField = member.HasFlag(DIFlags.cBitField);
		if ((member.GetField("size") != null) && !AddVariableOrExpression(die, Dwarf.DW_AT_bit_size, member.GetNode("size")))
		{
			size = member.SizeInBits;
			fieldSize = DwarfDebug.GetBaseTypeSize(member);
			if (isBitField)
			{
				if (mDebug.mUseDWARF2Bitfields)
					AddUInt(die, Dwarf.DW_AT_byte_size, fieldSize / 8);
				AddUInt(die, Dwarf.DW_AT_bit_size, size);
			}
		}
		let offsetNode = member.GetNode("offset");
		if ((offsetNode != null) && (offsetNode.IsVariable || offsetNode.Is("DIExpression")))
		{
			// An extension: DWARF 6 will have it.
			if (IsCompatibleWithVersion(6))
				AddVariableOrExpression(die, Dwarf.DW_AT_data_bit_offset, offsetNode);
			return;
		}
		uint64 offsetInBytes;
		if (isBitField)
		{
			var offset = (int64)member.OffsetInBits;
			// The width of these is that of upstream's unsigned.
			let alignInBits = (uint32)fieldSize;
			let alignMask = ~(alignInBits &- 1);
			let startBitOffset = (uint64)(offset - (int64)((uint64)offset & alignMask));
			offsetInBytes = ((uint64)offset - startBitOffset) / 8;
			if (mDebug.mUseDWARF2Bitfields)
			{
				let highMark = ((uint64)offset + fieldSize) & alignMask;
				let fieldOffset = highMark &- fieldSize;
				offset = offset &- (int64)fieldOffset;
				offset = (int64)(fieldSize &- ((uint64)offset &+ size));
				if (offset < 0)
					AddSInt(die, Dwarf.DW_AT_bit_offset, Dwarf.DW_FORM_sdata, offset);
				else
					AddUInt(die, Dwarf.DW_AT_bit_offset, (uint64)offset);
				offsetInBytes = fieldOffset >> 3;
			}
			else
				AddUInt(die, Dwarf.DW_AT_data_bit_offset, (uint64)offset);
		}
		else
		{
			offsetInBytes = member.OffsetInBits / 8;
			if (member.AlignInBytes != 0)
				AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, member.AlignInBytes);
		}
		if (Version <= 2)
		{
			let block = mDebug.mArena.CreateLoc();
			AddOp(block, Dwarf.DW_OP_plus_uconst);
			AddUInt(block, Dwarf.DW_FORM_udata, offsetInBytes);
			AddBlock(die, Dwarf.DW_AT_data_member_location, block);
		}
		else if (!isBitField || mDebug.mUseDWARF2Bitfields)
		{
			// In version 3 the forms of fixed size would refer to location lists.
			if (Version == 3)
				AddUInt(die, Dwarf.DW_AT_data_member_location, Dwarf.DW_FORM_udata, offsetInBytes);
			else
				AddUInt(die, Dwarf.DW_AT_data_member_location, offsetInBytes);
		}
	}

	protected DIE GetOrCreateStaticMemberDIE(MDNode member)
	{
		let context = GetOrCreateContextDIE(member.ScopeNode);
		if (let die = GetDIE(member))
			return die;
		let die = CreateAndAddDIE(member.Tag, context, member);
		AddString(die, Dwarf.DW_AT_name, member.Name);
		AddType(die, member.BaseType);
		((DwarfUnit)context.Unit).AddSourceLine(die, member);
		AddFlag(die, Dwarf.DW_AT_external);
		AddFlag(die, Dwarf.DW_AT_declaration);
		if (member.IsArtificial)
			AddFlag(die, Dwarf.DW_AT_artificial);
		AddAccess(die, member);
		if (let constant = GetExtraConstant(member))
			AddConstantValue(die, constant, member.BaseType);
		if (member.AlignInBytes != 0)
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, member.AlignInBytes);
		return die;
	}

	// Headers and sections

	protected void EmitCommonHeader(bool useOffsets, uint8 unitType)
	{
		let streamer = mPrinter.mStreamer;
		if (!mDebug.mUseSectionsAsReferences)
			mEndLabel = streamer.EmitDwarfUnitLength(IsDwoUnit ? "debug_info_dwo" : "debug_info", "Length of Unit");
		else
			streamer.EmitDwarfUnitLength((.)(HeaderSize + mUnitDie.mSize), "Length of Unit");
		streamer.AddComment("DWARF version number");
		streamer.EmitInt16((.)Version);
		let addressSize = (uint8)mPrinter.mContext.mAsmInfo.mCodePointerSize;
		if (Version >= 5)
		{
			streamer.AddComment("DWARF Unit Type");
			streamer.EmitInt8(unitType);
			streamer.AddComment("Address Size (in bytes)");
			streamer.EmitInt8(addressSize);
		}
		// All units share a table of abbreviations.
		streamer.AddComment("Offset Into Abbrev. Section");
		if (useOffsets)
			mPrinter.EmitDwarfLengthOrOffset(0);
		else
			mPrinter.EmitDwarfSymbolReference(mPrinter.mContext.ObjectFileInfo.DwarfAbbrevSection.mBegin);
		if (Version <= 4)
		{
			streamer.AddComment("Address Size (in bytes)");
			streamer.EmitInt8(addressSize);
		}
	}

	public void AddSectionDelta(DIE die, uint32 attribute, MCSymbol high, MCSymbol low) =>
		AddAttribute(die, attribute, mDebug.SectionOffsetForm, .Delta, 0, high, low);

	/// A label in another section.
	public void AddSectionLabel(DIE die, uint32 attribute, MCSymbol label) => AddLabel(die, attribute, mDebug.SectionOffsetForm, label);

	/// What offsets in the section are relative to when other sections refer to it, or null.
	public MCSymbol CrossSectionRelativeBaseAddress => IsDwoUnit ? null : mSection.mBegin;
	public void AddStringOffsetsStart() => AddSectionLabel(mUnitDie, Dwarf.DW_AT_str_offsets_base, mFile.mStringOffsetsStart);
	public void AddRnglistsBase() => AddSectionLabel(mUnitDie, Dwarf.DW_AT_rnglists_base, mFile.mRnglistsTableBase);
}

/// A unit that holds one type, found by its signature.
class DwarfTypeUnit : DwarfUnit
{
	public uint64 mSignature;
	public DIE mType;
	DwarfCompileUnit mCompileUnit;
	/// The line table of a .dwo file, or null.
	MCDwarfDwoLineTable mSplitLineTable;
	bool mUsedLineTable;

	public this(DwarfCompileUnit compileUnit, AsmPrinter printer, DwarfDebug debug, DwarfFile file, int uniqueID, MCDwarfDwoLineTable splitLineTable)
		: base(Dwarf.DW_TAG_type_unit, compileUnit.mNode, printer, debug, file, uniqueID)
	{
		mCompileUnit = compileUnit;
		mSplitLineTable = splitLineTable;
	}

	public override DwarfCompileUnit CompileUnit => mCompileUnit;
	public override bool IsDwoUnit => mDebug.mHasSplitDwarf;
	public override int HeaderSize => base.HeaderSize + 8 + mPrinter.DwarfOffsetSize;

	public override uint32 GetOrCreateSourceID(MDNode file)
	{
		if (mSplitLineTable == null)
			return mCompileUnit.GetOrCreateSourceID(file);
		if (!mUsedLineTable)
		{
			mUsedLineTable = true;
			AddSectionOffset(mUnitDie, Dwarf.DW_AT_stmt_list, 0);
		}
		return mSplitLineTable.GetFile(file.GetString("directory"), file.GetString("filename"), mDebug.GetMD5(file), Version,
			DwarfDebug.GetSource(file));
	}

	public override void EmitHeader(bool useOffsets)
	{
		if (!mDebug.mHasSplitDwarf)
		{
			mBeginLabel = mPrinter.mContext.CreateTempSymbol("tu_begin");
			mPrinter.mStreamer.EmitLabel(mBeginLabel);
		}
		EmitCommonHeader(useOffsets, (.)(mDebug.mHasSplitDwarf ? Dwarf.DW_UT_split_type : Dwarf.DW_UT_type));
		mPrinter.mStreamer.AddComment("Type Signature");
		mPrinter.mStreamer.EmitIntValue(mSignature, 8);
		mPrinter.mStreamer.AddComment("Type DIE Offset");
		mPrinter.EmitDwarfLengthOrOffset((mType != null) ? (.)mType.mOffset : 0);
	}

	public override void AddGlobalName(StringView name, DIE die, MDNode context) => mCompileUnit.AddGlobalNameForTypeUnit(name, context);
	protected override void AddGlobalTypeName(MDNode type, DIE die, MDNode context) => mCompileUnit.AddGlobalTypeForTypeUnit(type, context);
	/// The type needs an address, so the unit is given up.
	protected override void FinishNonUnitTypeDIE(DIE die, MDNode type) => mDebug.mAddressPool.mHasBeenUsed = true;
}
