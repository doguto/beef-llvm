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

namespace BeefLLVM.CodeGen;

enum SectionKind
{
	case Text,
	ReadOnly,
	CString1,
	CString2,
	CString4,
	Const4,
	Const8,
	Const16,
	Const32,
	ThreadBSS,
	ThreadData,
	Common,
	BSSLocal,
	BSS,
	Data,
	ReadOnlyWithRel,
	Metadata,
	Exclude;

	public bool IsString => (this >= .CString1) && (this <= .CString4);
	public bool IsMergeableConst => (this >= .Const4) && (this <= .Const32);
	public bool IsBSS => (this == .BSS) || (this == .BSSLocal);
	public bool IsThreadLocal => (this == .ThreadBSS) || (this == .ThreadData);

	public int EntrySize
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
			switch (this)
			{
			case .Metadata: return 0;
			case .Exclude: return ELF.SHF_EXCLUDE;
			case .Text: return ELF.SHF_ALLOC | ELF.SHF_EXECINSTR;
			case .ReadOnly: return ELF.SHF_ALLOC;
			default:
				if (IsString)
					return ELF.SHF_ALLOC | ELF.SHF_MERGE | ELF.SHF_STRINGS;
				if (IsMergeableConst)
					return ELF.SHF_ALLOC | ELF.SHF_MERGE;
				return ELF.SHF_ALLOC | ELF.SHF_WRITE | (IsThreadLocal ? ELF.SHF_TLS : 0);
			}
		}
	}

	public StringView SectionPrefix
	{
		get
		{
			switch (this)
			{
			case .Text: return ".text";
			case .ThreadData: return ".tdata";
			case .ThreadBSS: return ".tbss";
			case .BSS, .BSSLocal, .Common: return ".bss";
			case .Data: return ".data";
			case .ReadOnlyWithRel: return ".data.rel.ro";
			default: return ".rodata";
			}
		}
	}
}

/// Decides which section a global belongs to.
class TargetLoweringObjectFile
{
	readonly MCContext mContext;
	readonly DataLayout mLayout;
	/// Counts sections that have the same name but other properties.
	uint32 mNextUniqueID = 1;
	Dictionary<String, (SectionKind mKind, int mEntrySize)> mNamedSections = new .() ~ DeleteDictionaryAndKeys!(_);

	public this(MCContext context, DataLayout layout)
	{
		mContext = context;
		mLayout = layout;
	}

	/// Whether a constant contains an address that only the linker knows.
	public static bool NeedsRelocation(Constant constant)
	{
		if ((constant is GlobalValue) || (constant is BlockAddress) || (constant is GlobalWrapper))
			return true;
		if (let expr = constant as ConstantExpr)
		{
			// The distance between two labels of a function is known.
			if (expr.mOpcode == .Sub)
			{
				BlockAddress LabelOf(Value operand)
				{
					let cast = operand as ConstantExpr;
					return ((cast != null) && (cast.mOpcode == .PtrToInt)) ? cast.GetOperand(0) as BlockAddress : null;
				}
				let left = LabelOf(expr.GetOperand(0)), right = LabelOf(expr.GetOperand(1));
				if ((left != null) && (right != null) && (left.Func == right.Func))
					return false;
			}
		}
		for (int i < constant.NumOperands)
		{
			if (NeedsRelocation((Constant)constant.GetOperand(i)))
				return true;
		}
		return false;
	}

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

	public SectionKind GetKind(GlobalObject object)
	{
		let global = object as GlobalVariable;
		if (global == null)
			return .Text;
		let initializer = global.Initializer;
		let isZero = (initializer.IsNullValue || ((initializer is UndefValue) && !global.mIsConstant)) && !global.mIsConstant && (global.mSection == null);
		if (global.mThreadLocal != .None)
			return isZero ? .ThreadBSS : .ThreadData;
		if (global.mLinkage == .Common)
			return .Common;
		if (isZero)
			return global.mLinkage.IsLocal ? .BSSLocal : .BSS;
		if (!global.mIsConstant)
			return .Data;
		if (NeedsRelocation(initializer))
			return .ReadOnlyWithRel;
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
		switch (mLayout.AllocSize(type))
		{
		case 4: return .Const4;
		case 8: return .Const8;
		case 16: return .Const16;
		case 32: return .Const32;
		default: return .ReadOnly;
		}
	}

	static uint32 GetType(StringView name, SectionKind kind)
	{
		bool HasPrefix(StringView prefix) => name.StartsWith(prefix) && ((name.Length == prefix.Length) || (name[prefix.Length] == '.'));
		if (name.StartsWith(".note"))
			return ELF.SHT_NOTE;
		if (HasPrefix(".init_array"))
			return ELF.SHT_INIT_ARRAY;
		if (HasPrefix(".fini_array"))
			return ELF.SHT_FINI_ARRAY;
		if (HasPrefix(".preinit_array"))
			return ELF.SHT_PREINIT_ARRAY;
		return (kind.IsBSS || (kind == .ThreadBSS)) ? ELF.SHT_NOBITS : ELF.SHT_PROGBITS;
	}

	static SectionKind GetKindForName(StringView name, SectionKind kind)
	{
		bool Is(StringView prefix) => name.StartsWith(prefix) && ((name.Length == prefix.Length) || (name[prefix.Length] == '.'));
		if ((name == ".llvmbc") || (name == ".llvmcmd"))
			return .Metadata;
		if (Is(".bss") || Is(".sbss"))
			return .BSS;
		if (Is(".tdata"))
			return .ThreadData;
		if (Is(".tbss"))
			return .ThreadBSS;
		return kind;
	}

	/// The section for a definition.
	public MCSection GetSection(GlobalObject object, SectionKind objectKind)
	{
		StringView group = "";
		bool isComdat = false;
		if (object.mComdat != null)
		{
			if ((object.mComdat.mSelection != "any") && (object.mComdat.mSelection != "nodeduplicate"))
				mContext.ReportError(scope $"ELF COMDATs only support SelectionKind::Any and SelectionKind::NoDeduplicate, '{object.mComdat.mName}' cannot be lowered.");
			group = object.mComdat.mName;
			isComdat = object.mComdat.mSelection == "any";
		}
		MCSymbol linkedTo = null;
		let associated = GetMetadata(object, .Associated);
		uint32 extraFlags = 0;
		if (associated != null)
		{
			extraFlags = ELF.SHF_LINK_ORDER;
			let value = associated.mOperands[0] as ValueAsMetadata;
			if (let target = value?.Value as GlobalObject)
				linkedTo = mContext.GetOrCreateSymbol(target.Name);
		}

		if ((object.mSection != null) && !object.mSection.IsEmpty)
		{
			let name = object.mSection;
			var kind = GetKindForName(name, objectKind);
			if (kind.IsMergeableConst || kind.IsString || (kind == .Common))
				kind = (kind == .Common) ? .BSS : .ReadOnly;
			// Globals of different kinds may share a name; each kind gets its own section, except that the first one decides.
			uint32 uniqueID = MCSection.cNonUniqueID;
			if (mNamedSections.TryGetValueAlt(name, let known))
			{
				if ((known.mKind.Flags != kind.Flags) && group.IsEmpty)
				{
					if ((known.mKind == .Data) && (kind == .ReadOnly))
						kind = .Data;
					else
						uniqueID = mNextUniqueID++;
				}
			}
			else
				mNamedSections[new String(name)] = (kind, 0);
			if ((linkedTo != null) || (extraFlags != 0))
				uniqueID = mNextUniqueID++;
			return mContext.GetELFSection(name, GetType(name, kind), kind.Flags | extraFlags, 0, group, isComdat, uniqueID, linkedTo);
		}

		let name = scope String(objectKind.SectionPrefix);
		if (objectKind.IsString)
			name.AppendF($".str{objectKind.EntrySize}.{mLayout.PreferredAlign(((GlobalVariable)object).mValueType)}");
		else if (objectKind.IsMergeableConst)
			name.AppendF($".cst{objectKind.EntrySize}");
		uint32 uniqueID = MCSection.cNonUniqueID;
		if (extraFlags != 0)
			uniqueID = mNextUniqueID++;
		if (!group.IsEmpty)
			name.AppendF($".{object.Name}");
		return mContext.GetELFSection(name, GetType(name, objectKind), objectKind.Flags | extraFlags, (.)objectKind.EntrySize, group, isComdat, uniqueID, linkedTo);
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

	/// The section for the addresses of functions that run at the start or the end of the program.
	public MCSection GetStructorSection(bool isConstructor, int priority, MCSymbol key)
	{
		let name = scope String(isConstructor ? ".init_array" : ".fini_array");
		if (priority != 65535)
			name.AppendF($".{priority}");
		return mContext.GetELFSection(name, isConstructor ? ELF.SHT_INIT_ARRAY : ELF.SHT_FINI_ARRAY, ELF.SHF_ALLOC | ELF.SHF_WRITE, 0,
			(key != null) ? key.mName : "", key != null);
	}

	/// The section for the exception table of a function.
	public MCSection GetLSDASection(IRFunction func)
	{
		let section = mContext.ObjectFileInfo.LSDASection;
		if (func.mComdat == null)
			return section;
		return mContext.GetELFSection(scope $"{section.mName}.{func.Name}", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_GROUP, 0, func.mComdat.mName,
			func.mComdat.mSelection == "any");
	}
}
