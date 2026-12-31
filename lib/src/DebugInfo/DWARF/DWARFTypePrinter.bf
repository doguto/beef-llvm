// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/DebugInfo/DWARF/DWARFTypePrinter.h
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// Writes types as they are written in C++.
class DWARFTypePrinter
{
	const uint32 cMaxDepth = 400;
	const uint32 cMaxSteps = 200000;

	readonly String mText;
	readonly DWARFContext mContext;
	/// Whether a space is needed before the next word.
	bool mWord = true;
	bool mEndedWithTemplate;
	/// Types of damaged files can contain themselves, for which the upstream code has no end.
	uint32 mDepth, mSteps;
	bool mHasGivenUp;

	public this(String text, DWARFContext context)
	{
		mText = text;
		mContext = context;
	}

	bool Enter()
	{
		if (!mHasGivenUp && ((mDepth >= cMaxDepth) || (mSteps >= cMaxSteps)))
		{
			mHasGivenUp = true;
			mContext.Error("the name of a type is nested too deeply");
		}
		if (mHasGivenUp)
			return false;
		mDepth++;
		mSteps++;
		return true;
	}

	static StringView NameOf(DWARFDie die) => DWARFFormValue.ToString(die.Find(Dwarf.DW_AT_name));

	static bool IsScoped(uint32 tag)
	{
		switch (tag)
		{
		case Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_union_type, Dwarf.DW_TAG_namespace, Dwarf.DW_TAG_enumeration_type,
			Dwarf.DW_TAG_typedef:
			return true;
		default: return false;
		}
	}

	/// What a chain of types ends with after leaving out some tags.
	static DWARFDie Skip(DWARFDie type, params Span<uint32> tags)
	{
		var type;
		// A chain that is longer than all of these has no end.
		for (int i < cMaxSteps)
		{
			bool isSkipped = false;
			for (let tag in tags)
				isSkipped |= type.IsValid && (type.Tag == tag);
			if (!isSkipped)
				return type;
			type = type.ReferencedType();
		}
		return .();
	}

	static bool NeedsParens(DWARFDie type)
	{
		let inner = Skip(type, Dwarf.DW_TAG_const_type, Dwarf.DW_TAG_volatile_type);
		return (inner.Tag == Dwarf.DW_TAG_subroutine_type) || (inner.Tag == Dwarf.DW_TAG_array_type);
	}

	void AddArray(DWARFDie type)
	{
		for (let child in type)
		{
			if (child.Tag != Dwarf.DW_TAG_subrange_type)
				continue;
			var lower = DWARFFormValue.ToUnsigned(child.Find(Dwarf.DW_AT_lower_bound));
			let count = DWARFFormValue.ToUnsigned(child.Find(Dwarf.DW_AT_count));
			let upper = DWARFFormValue.ToUnsigned(child.Find(Dwarf.DW_AT_upper_bound));
			let language = type.Language;
			let usual = (language == null) ? -1 : Dwarf.LanguageLowerBound(language.Value);
			if ((usual >= 0) && (lower == (uint64)usual))
				lower = null;
			if ((lower == null) && (count == null) && (upper == null))
				mText.Append("[]");
			else if ((lower == null) && ((count != null) || (upper != null)) && (usual >= 0))
				mText.AppendF("[{}]", (count != null) ? count.Value : (upper.Value &- (uint64)usual &+ 1));
			else
			{
				mText.Append("[[");
				if (lower != null)
					mText.AppendF("{}", lower.Value);
				else
					mText.Append('?');
				mText.Append(", ");
				if (count != null)
				{
					if (lower != null)
						mText.AppendF("{}", lower.Value &+ count.Value);
					else
						mText.AppendF("? + {}", count.Value);
				}
				else if (upper != null)
					mText.AppendF("{}", upper.Value &+ 1);
				else
					mText.Append('?');
				mText.Append(")]");
			}
		}
		mEndedWithTemplate = false;
	}

	void AddPointerBefore(DWARFDie inner, StringView symbol)
	{
		AddQualifiedNameBefore(inner);
		if (mWord)
			mText.Append(' ');
		if (NeedsParens(inner))
			mText.Append('(');
		mText.Append(symbol);
		mWord = false;
		mEndedWithTemplate = false;
	}

	/// The part before the name of a variable with the type. Returns the type that this one is made of.
	DWARFDie AddUnqualifiedNameBefore(DWARFDie type, String original = null)
	{
		if (!Enter())
			return .();
		defer { mDepth--; }
		mWord = true;
		if (!type.IsValid)
		{
			mText.Append("void");
			return .();
		}
		DWARFDie inner = .();
		switch (type.Tag)
		{
		case Dwarf.DW_TAG_pointer_type:
			inner = type.ReferencedType();
			AddPointerBefore(inner, "*");
		case Dwarf.DW_TAG_subroutine_type:
			inner = type.ReferencedType();
			AddQualifiedNameBefore(inner);
			if (mWord)
				mText.Append(' ');
			mWord = false;
		case Dwarf.DW_TAG_array_type, Dwarf.DW_TAG_LLVM_ptrauth_type:
			inner = type.ReferencedType();
			AddQualifiedNameBefore(inner);
		case Dwarf.DW_TAG_reference_type:
			inner = type.ReferencedType();
			AddPointerBefore(inner, "&");
		case Dwarf.DW_TAG_rvalue_reference_type:
			inner = type.ReferencedType();
			AddPointerBefore(inner, "&&");
		case Dwarf.DW_TAG_ptr_to_member_type:
			inner = type.ReferencedType();
			AddQualifiedNameBefore(inner);
			if (NeedsParens(inner))
				mText.Append('(');
			else if (mWord)
				mText.Append(' ');
			let container = type.ReferencedType(Dwarf.DW_AT_containing_type);
			if (container.IsValid)
			{
				AddQualifiedName(container);
				mEndedWithTemplate = false;
				mText.Append("::");
			}
			mText.Append('*');
			mWord = false;
		case Dwarf.DW_TAG_const_type, Dwarf.DW_TAG_volatile_type: AddQualifiersBefore(type);
		case Dwarf.DW_TAG_namespace:
			let name = NameOf(type);
			mText.Append((name.Ptr != null) ? name : "(anonymous namespace)");
		case Dwarf.DW_TAG_unspecified_type:
			let name = type.ShortName;
			mText.Append((name == "decltype(nullptr)") ? "std::nullptr_t" : name);
			mEndedWithTemplate = false;
		default:
			var name = NameOf(type);
			if (name.Ptr == null)
			{
				let tag = Dwarf.TagName(type.Tag);
				if (tag.EndsWith("_type"))
					mText.Append(tag.Substring(7, tag.Length - 12), " ");
				return .();
			}
			if (name.StartsWith("_STN|"))
			{
				name.RemoveFromStart(5);
				let separator = name.IndexOf('|');
				let start = (separator < 0) ? name : name.Substring(0, separator);
				if (original != null)
				{
					original.Set(start);
					original.Append(name.Substring(separator + 1));
				}
				name = start;
			}
			else
				mEndedWithTemplate = name.EndsWith('>');
			mText.Append(name);
			if (name.EndsWith('>'))
				break;
			bool isFirst = true;
			if (!AddTemplateParameters(type, ref isFirst, true))
				break;
			if (mEndedWithTemplate)
				mText.Append(' ');
			mText.Append('>');
			mEndedWithTemplate = true;
			mWord = true;
		}
		return inner;
	}

	void AddUnqualifiedNameAfter(DWARFDie type, DWARFDie inner, bool skipFirstArtificial = false)
	{
		if (!type.IsValid || !Enter())
			return;
		defer { mDepth--; }
		switch (type.Tag)
		{
		case Dwarf.DW_TAG_subroutine_type: AddSubroutineAfter(type, inner, skipFirstArtificial, false, false);
		case Dwarf.DW_TAG_array_type: AddArray(type);
		case Dwarf.DW_TAG_const_type, Dwarf.DW_TAG_volatile_type:
			Decompose(type, let base_, var isConst, var isVolatile);
			if (base_.Tag == Dwarf.DW_TAG_subroutine_type)
				AddSubroutineAfter(base_, base_.ReferencedType(), false, isConst, isVolatile);
			else
				AddUnqualifiedNameAfter(base_, base_.ReferencedType());
		case Dwarf.DW_TAG_ptr_to_member_type, Dwarf.DW_TAG_reference_type, Dwarf.DW_TAG_rvalue_reference_type, Dwarf.DW_TAG_pointer_type:
			if (NeedsParens(inner))
				mText.Append(')');
			AddUnqualifiedNameAfter(inner, inner.ReferencedType(), type.Tag == Dwarf.DW_TAG_ptr_to_member_type);
		case Dwarf.DW_TAG_LLVM_ptrauth_type: AddPointerAuth(type);
		}
	}

	void AddPointerAuth(DWARFDie type)
	{
		uint64 Value(uint32 attribute) => DWARFFormValue.ToUnsigned(type.Find(attribute)) ?? 0;
		let options = scope String();
		void Option(StringView name)
		{
			options.Append(options.IsEmpty ? ", \"" : ",", name);
		}
		if (Value(Dwarf.DW_AT_LLVM_ptrauth_isa_pointer) != 0)
			Option("isa-pointer");
		if (Value(Dwarf.DW_AT_LLVM_ptrauth_authenticates_null_values) != 0)
			Option("authenticates-null-values");
		if (type.Find(Dwarf.DW_AT_LLVM_ptrauth_authentication_mode) != null)
		{
			let mode = Value(Dwarf.DW_AT_LLVM_ptrauth_authentication_mode);
			if (mode <= 1)
				Option("strip");
			else if (mode == 2)
				Option("sign-and-strip");
		}
		if (!options.IsEmpty)
			options.Append('"');
		mText.AppendF("__ptrauth({}, {}, 0x0", Value(Dwarf.DW_AT_LLVM_ptrauth_key), Value(Dwarf.DW_AT_LLVM_ptrauth_address_discriminated));
		OutStream.AppendHex(mText, Value(Dwarf.DW_AT_LLVM_ptrauth_extra_discriminator));
		mText.Append(options, ")");
	}

	public void AddQualifiedName(DWARFDie type)
	{
		if (IsScoped(type.Tag))
			AddScopes(type.Parent);
		AddUnqualifiedName(type);
	}

	DWARFDie AddQualifiedNameBefore(DWARFDie type)
	{
		if (IsScoped(type.Tag))
			AddScopes(type.Parent);
		return AddUnqualifiedNameBefore(type);
	}

	public void AddUnqualifiedName(DWARFDie type, String original = null)
	{
		let inner = AddUnqualifiedNameBefore(type, original);
		AddUnqualifiedNameAfter(type, inner);
	}

	void AddCasted(DWARFFormValue? value, DWARFDie type, bool isUnsigned)
	{
		if (value == null)
			return;
		let number = scope String();
		if (isUnsigned)
		{
			let unsigned = value.Value.AsUnsigned;
			if (unsigned == null)
				return;
			unsigned.Value.ToString(number);
		}
		else
		{
			let signed = value.Value.AsSigned;
			if (signed == null)
				return;
			signed.Value.ToString(number);
		}
		mText.Append('(');
		AddQualifiedName(type);
		mText.Append(")", number);
	}

	bool AddTemplateParameters(DWARFDie type, ref bool isFirst, bool isOutermost)
	{
		if (!Enter())
			return false;
		defer { mDepth--; }
		bool isTemplate = false;
		mixin Separator()
		{
			mText.Append(isFirst ? "<" : ", ");
			isTemplate = true;
			mEndedWithTemplate = false;
			isFirst = false;
		}
		for (let child in type)
		{
			switch (child.Tag)
			{
			case Dwarf.DW_TAG_GNU_template_parameter_pack:
				isTemplate = true;
				AddTemplateParameters(child, ref isFirst, false);
			case Dwarf.DW_TAG_template_value_parameter:
				let valueType = child.ReferencedType();
				Separator!();
				let value = child.Find(Dwarf.DW_AT_const_value);
				if (valueType.Tag == Dwarf.DW_TAG_enumeration_type)
					AddCasted(value, valueType, false);
				else if ((valueType.Tag != Dwarf.DW_TAG_pointer_type) && (valueType.Tag != Dwarf.DW_TAG_reference_type) && (value != null))
					AddValue(value.Value, valueType);
			case Dwarf.DW_TAG_GNU_template_template_param:
				Separator!();
				mText.Append(DWARFFormValue.ToString(child.Find(Dwarf.DW_AT_GNU_template_name)));
			case Dwarf.DW_TAG_template_type_parameter:
				Separator!();
				AddQualifiedName(Unwrap(child));
			}
		}
		if (isTemplate && isFirst && isOutermost)
		{
			mText.Append('<');
			mEndedWithTemplate = false;
		}
		return isTemplate;
	}

	/// The type of a parameter behind its typedefs.
	static DWARFDie Unwrap(DWARFDie parameter)
	{
		return Skip(parameter.ReferencedType(), Dwarf.DW_TAG_typedef);
	}

	void AddValue(DWARFFormValue value, DWARFDie type)
	{
		let name = NameOf(type);
		// Forms that do not fit give a value of no meaning in the upstream code.
		let unsigned = value.AsUnsigned ?? 0;
		let signed = value.AsSigned ?? 0;
		switch (name)
		{
		case "bool": mText.Append((unsigned != 0) ? "true" : "false");
		case "short": mText.AppendF("(short){}", signed);
		case "unsigned short": mText.AppendF("(unsigned short){}", signed);
		case "int": mText.AppendF("{}", signed);
		case "long": mText.AppendF("{}L", signed);
		case "long long": mText.AppendF("{}LL", signed);
		case "unsigned int": mText.AppendF("{}U", unsigned);
		case "unsigned long": mText.AppendF("{}UL", unsigned);
		case "unsigned long long": mText.AppendF("{}ULL", unsigned);
		case "char", "unsigned char", "signed char":
			if (name != "char")
				mText.Append("(", name, ")");
			AddCharacter(signed);
		default:
			if (name.StartsWith("_BitInt"))
				AddCasted(value, type, false);
			else if (name.StartsWith("unsigned _BitInt"))
				AddCasted(value, type, true);
		}
	}

	void AddCharacter(int64 value)
	{
		var value;
		switch (value)
		{
		case (int64)'\\': mText.Append("'\\\\'");
		case (int64)'\'': mText.Append("'\\''");
		case 7: mText.Append("'\\a'");
		case 8: mText.Append("'\\b'");
		case 12: mText.Append("'\\f'");
		case 10: mText.Append("'\\n'");
		case 13: mText.Append("'\\r'");
		case 9: mText.Append("'\\t'");
		case 11: mText.Append("'\\v'");
		default:
			if ((value & 0xFFFFFF00) == 0xFFFFFF00)
				value &= 0xFF;
			if ((value < 127) && (value >= 32))
				mText.Append("'", scope String()..Append((char8)value), "'");
			else
			{
				mText.Append((value < 256) ? "'\\x" : ((value <= 0xFFFF) ? "'\\u" : "'\\U"));
				OutStream.AppendHex(mText, (.)value, (value < 256) ? 2 : ((value <= 0xFFFF) ? 4 : 8));
				mText.Append('\'');
			}
		}
	}

	/// Splits const and volatile, in either order, from a type.
	static void Decompose(DWARFDie type, out DWARFDie base_, out bool isConst, out bool isVolatile)
	{
		isConst = type.Tag == Dwarf.DW_TAG_const_type;
		isVolatile = !isConst;
		base_ = type.ReferencedType();
		if (base_.Tag == Dwarf.DW_TAG_const_type)
			isConst = true;
		else if (base_.Tag == Dwarf.DW_TAG_volatile_type)
			isVolatile = true;
		else
			return;
		base_ = base_.ReferencedType();
	}

	void AddQualifiersBefore(DWARFDie type)
	{
		Decompose(type, let base_, let isConst, let isVolatile);
		let isSubroutine = base_.Tag == Dwarf.DW_TAG_subroutine_type;
		let element = Skip(base_, Dwarf.DW_TAG_array_type);
		let isLeading = (element.Tag != Dwarf.DW_TAG_pointer_type) && (element.Tag != Dwarf.DW_TAG_ptr_to_member_type) && !isSubroutine;
		if (isLeading)
		{
			if (isConst)
				mText.Append("const ");
			if (isVolatile)
				mText.Append("volatile ");
		}
		AddQualifiedNameBefore(base_);
		if (isLeading || isSubroutine)
			return;
		mWord = true;
		if (isConst)
			mText.Append("const");
		if (isVolatile)
			mText.Append(isConst ? " volatile" : "volatile");
	}

	static class Conventions
	{
		public static readonly (uint32, StringView)[?] cRows = .(
			(Dwarf.DW_CC_BORLAND_stdcall, "stdcall"), (Dwarf.DW_CC_BORLAND_msfastcall, "fastcall"), (Dwarf.DW_CC_BORLAND_thiscall, "thiscall"),
			(Dwarf.DW_CC_LLVM_vectorcall, "vectorcall"), (Dwarf.DW_CC_BORLAND_pascal, "pascal"), (Dwarf.DW_CC_LLVM_Win64, "ms_abi"),
			(Dwarf.DW_CC_LLVM_X86_64SysV, "sysv_abi"), (Dwarf.DW_CC_LLVM_AAPCS, "pcs(\"aapcs\")"), (Dwarf.DW_CC_LLVM_AAPCS_VFP, "pcs(\"aapcs-vfp\")"),
			(Dwarf.DW_CC_LLVM_IntelOclBicc, "intel_ocl_bicc"), (Dwarf.DW_CC_LLVM_DeviceKernel, "device_kernel"), (Dwarf.DW_CC_LLVM_Swift, "swiftcall"),
			(Dwarf.DW_CC_LLVM_PreserveMost, "preserve_most"), (Dwarf.DW_CC_LLVM_PreserveAll, "preserve_all"), (Dwarf.DW_CC_LLVM_PreserveNone, "preserve_none"),
			(Dwarf.DW_CC_LLVM_X86RegCall, "regcall"), (Dwarf.DW_CC_LLVM_M68kRTD, "m68k_rtd"));
	}

	void AddSubroutineAfter(DWARFDie type, DWARFDie inner, bool skipFirstArtificial, bool isConst, bool isVolatile)
	{
		if (!Enter())
			return;
		defer { mDepth--; }
		var isConst, isVolatile;
		DWARFDie artificial = .();
		mText.Append('(');
		mEndedWithTemplate = false;
		bool isFirst = true;
		bool hasArtificial = false;
		for (let parameter in type)
		{
			if ((parameter.Tag != Dwarf.DW_TAG_formal_parameter) && (parameter.Tag != Dwarf.DW_TAG_unspecified_parameters))
				return;
			let parameterType = parameter.ReferencedType();
			if (skipFirstArtificial && !hasArtificial && (parameter.Find(Dwarf.DW_AT_artificial) != null))
			{
				artificial = parameterType;
				hasArtificial = true;
				continue;
			}
			if (!isFirst)
				mText.Append(", ");
			isFirst = false;
			if (parameter.Tag == Dwarf.DW_TAG_unspecified_parameters)
				mText.Append("...");
			else
				AddQualifiedName(parameterType);
		}
		mEndedWithTemplate = false;
		mText.Append(')');
		if (artificial.Tag == Dwarf.DW_TAG_pointer_type)
		{
			// The qualifiers of the function are those of what this points to.
			var target = artificial;
			for (int i < 2)
			{
				target = target.ReferencedType();
				isConst |= target.Tag == Dwarf.DW_TAG_const_type;
				isVolatile |= target.Tag == Dwarf.DW_TAG_volatile_type;
			}
		}
		let convention = DWARFFormValue.ToUnsigned(type.Find(Dwarf.DW_AT_calling_convention));
		if (convention != null)
		{
			for (let row in Conventions.cRows)
			{
				if (row.0 == convention.Value)
					mText.Append(" __attribute__((", row.1, "))");
			}
		}
		if (isConst)
			mText.Append(" const");
		if (isVolatile)
			mText.Append(" volatile");
		if (type.Find(Dwarf.DW_AT_reference) != null)
			mText.Append(" &");
		if (type.Find(Dwarf.DW_AT_rvalue_reference) != null)
			mText.Append(" &&");
		AddUnqualifiedNameAfter(inner, inner.ReferencedType());
	}

	void AddScopes(DWARFDie scope_)
	{
		switch (scope_.Tag)
		{
		case Dwarf.DW_TAG_compile_unit, Dwarf.DW_TAG_type_unit, Dwarf.DW_TAG_skeleton_unit, Dwarf.DW_TAG_subprogram, Dwarf.DW_TAG_lexical_block: return;
		}
		if (!Enter())
			return;
		defer { mDepth--; }
		let resolved = scope_.ResolveTypeUnitReference();
		let parent = resolved.Parent;
		if (parent.IsValid)
			AddScopes(parent);
		AddUnqualifiedName(resolved);
		mText.Append("::");
	}
}
