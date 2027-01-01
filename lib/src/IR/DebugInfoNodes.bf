// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/DebugInfoMetadata.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.IR;

/// The bits of the flags of debug information nodes.
static class DIFlags
{
	public const uint32 cPrivate = 1, cProtected = 2, cPublic = 3, cAccessibility = 3, cFwdDecl = 1 << 2, cAppleBlock = 1 << 3,
		cVirtual = 1 << 5, cArtificial = 1 << 6, cExplicit = 1 << 7, cPrototyped = 1 << 8, cObjcClassComplete = 1 << 9,
		cObjectPointer = 1 << 10, cVector = 1 << 11, cStaticMember = 1 << 12, cLValueReference = 1 << 13, cRValueReference = 1 << 14,
		cExportSymbols = 1 << 15, cBitField = 1 << 19, cNoReturn = 1 << 20, cTypePassByValue = 1 << 22, cTypePassByReference = 1 << 23,
		cEnumClass = 1 << 24, cBigEndian = 1 << 27, cLittleEndian = 1 << 28, cAllCallsDescribed = 1 << 29;

	// Those of subprograms
	public const uint32 cSPVirtuality = 3, cSPLocalToUnit = 1 << 2, cSPDefinition = 1 << 3, cSPOptimized = 1 << 4, cSPPure = 1 << 5,
		cSPElemental = 1 << 6, cSPRecursive = 1 << 7, cSPMainSubprogram = 1 << 8, cSPDeleted = 1 << 9, cSPObjCDirect = 1 << 11;
}

/// Reads the fields of specialized nodes. A field that is absent has the default value of its kind.
extension MDNode
{
	public bool Is(StringView kind) => (mKind != null) && (mKind.mName == kind);

	public bool IsType => (mKind != null) && mKind.mName.EndsWith("Type");
	public bool IsLocalScope => Is("DISubprogram") || Is("DILexicalBlock") || Is("DILexicalBlockFile");
	public bool IsScope => IsType || IsLocalScope || Is("DIFile") || Is("DICompileUnit") || Is("DINamespace") || Is("DICommonBlock") || Is("DIModule");
	public bool IsVariable => Is("DILocalVariable") || Is("DIGlobalVariable");

	DIFieldSpec GetSpec(StringView name)
	{
		let index = mKind.IndexOf(name);
		return (index >= 0) ? mKind.mFields[index] : null;
	}

	/// The text of a field or of its default, empty if there is neither.
	StringView GetFieldText(StringView name, out DIFieldType type)
	{
		type = default;
		let spec = GetSpec(name);
		if (spec == null)
			return "";
		type = spec.mType;
		let field = GetField(name);
		if (field == null)
			return spec.mDefault;
		return (field.mText != null) ? field.mText : "";
	}

	/// The value of a number, an enumerator or a combination of flags.
	public uint64 GetUInt(StringView name)
	{
		let text = GetFieldText(name, var type);
		if (text.IsEmpty)
			return 0;
		if (text[0].IsDigit)
			return (uint64.Parse(text) case .Ok(let value)) ? value : 0;
		if (text[0] == '-')
			return (uint64)((int64.Parse(text) case .Ok(let value)) ? value : 0);
		if (text == "true")
			return 1;
		if (text == "false")
			return 0;
		uint64 result = 0;
		let names = type.GetNames(?);
		for (var part in text.Split('|'))
		{
			part.Trim();
			if (part[0].IsDigit)
				result |= uint64.Parse(part).GetValueOrDefault();
			else
				result |= Dwarf.Find(names, part);
		}
		return result;
	}

	public int64 GetInt(StringView name) => (int64)GetUInt(name);
	public bool GetBool(StringView name) => GetUInt(name) != 0;
	/// Of a local variable.
	public bool IsParameter => GetUInt("arg") != 0;
	public bool HasField(StringView name) => GetField(name) != null;

	/// Empty if there is no such string.
	public StringView GetString(StringView name) 
	{
		let field = GetField(name);
		return (field != null) ? field.StringValue : "";
	}

	public MDNode GetNode(StringView name) => GetField(name)?.mNode as MDNode;

	/// The operands of the tuple in a field; empty if there is none.
	public Span<Metadata> GetNodes(StringView name)
	{
		let node = GetNode(name);
		return (node != null) ? node.mOperands : default;
	}

	/// A constant in a field, given as a number or as metadata.
	public int64? GetConstantInt(StringView name)
	{
		let field = GetField(name);
		if (field == null)
			return null;
		if (field.mText != null)
		{
			if (int64.Parse(field.mText) case .Ok(let value))
				return value;
			return null;
		}
		if (let constant = (field.mNode as ValueAsMetadata)?.Value as ConstantInt)
			return constant.SExtValue;
		return null;
	}

	public Value GetValue(StringView name) => (GetField(name)?.mNode as ValueAsMetadata)?.Value;

	public StringView Name => GetString("name");
	public StringView LinkageName => GetString("linkageName");
	public MDNode BaseType => GetNode("baseType");
	/// The declared type of a variable or parameter.
	public MDNode DeclaredType => GetNode("type");
	public MDNode ScopeNode => GetNode("scope");
	public uint32 Flags => (uint32)GetUInt("flags");
	public uint32 SPFlags => (uint32)GetUInt("spFlags");
	public uint32 Line => (uint32)GetUInt("line");
	public uint32 Column => (uint32)GetUInt("column");
	public bool HasFlag(uint32 flag) => (Flags & flag) != 0;
	public bool HasSPFlag(uint32 flag) => (SPFlags & flag) != 0;
	public bool IsForwardDecl => HasFlag(DIFlags.cFwdDecl);
	public bool IsArtificial => HasFlag(DIFlags.cArtificial);
	public uint32 AlignInBytes => (uint32)(GetUInt("align") / 8);
	/// Whether this is a subprogram that is not only declared.
	public bool IsDefinition => HasSPFlag(DIFlags.cSPDefinition);

	/// The size of a type in bits, zero if it is not a constant.
	public uint64 SizeInBits
	{
		get
		{
			if (let constant = GetValue("size") as ConstantInt)
				return constant.ZExtValue;
			return GetUInt("size");
		}
	}

	public uint64 OffsetInBits
	{
		get
		{
			if (let constant = GetValue("offset") as ConstantInt)
				return constant.ZExtValue;
			return GetUInt("offset");
		}
	}

	/// The tag of the entry that describes the node.
	public uint32 Tag
	{
		get
		{
			if (mKind == null)
				return 0;
			if (mKind.IndexOf("tag") >= 0)
				return (uint32)GetUInt("tag");
			switch (mKind.mName)
			{
			case "DISubrange", "DISubrangeType": return Dwarf.DW_TAG_subrange_type;
			case "DIGenericSubrange": return Dwarf.DW_TAG_generic_subrange;
			case "DIEnumerator": return Dwarf.DW_TAG_enumerator;
			case "DISubroutineType": return Dwarf.DW_TAG_subroutine_type;
			case "DIFile": return Dwarf.DW_TAG_file_type;
			case "DICompileUnit": return Dwarf.DW_TAG_compile_unit;
			case "DISubprogram": return Dwarf.DW_TAG_subprogram;
			case "DILexicalBlock", "DILexicalBlockFile": return Dwarf.DW_TAG_lexical_block;
			case "DINamespace": return Dwarf.DW_TAG_namespace;
			case "DICommonBlock": return Dwarf.DW_TAG_common_block;
			case "DIModule": return Dwarf.DW_TAG_module;
			case "DITemplateTypeParameter": return Dwarf.DW_TAG_template_type_parameter;
			case "DIGlobalVariable", "DILocalVariable": return Dwarf.DW_TAG_variable;
			case "DILabel": return Dwarf.DW_TAG_label;
			case "DIObjCProperty": return Dwarf.DW_TAG_APPLE_property;
			default: return 0;
			}
		}
	}

	/// The subprogram around a local scope.
	public MDNode Subprogram
	{
		get
		{
			var current = this;
			while ((current != null) && !current.Is("DISubprogram"))
				current = current.ScopeNode;
			return current;
		}
	}

	/// The closest scope that is not only a change of the file.
	public MDNode NonLexicalBlockFileScope
	{
		get
		{
			var current = this;
			while ((current != null) && current.Is("DILexicalBlockFile"))
				current = current.ScopeNode;
			return current;
		}
	}

	/// The file of a node: its own, or for a location that of its scope.
	public MDNode File
	{
		get
		{
			if (Is("DIFile"))
				return this;
			if (Is("DILocation"))
				return ScopeNode?.File;
			return GetNode("file");
		}
	}

	/// The discriminator of a location, which its scope holds.
	public uint32 Discriminator => ((ScopeNode != null) && ScopeNode.Is("DILexicalBlockFile")) ? (uint32)ScopeNode.GetUInt("discriminator") : 0;

	/// The scope of the outermost function a location was inlined into.
	public MDNode InlinedAtScope
	{
		get
		{
			var current = this;
			while (current.GetNode("inlinedAt") != null)
				current = current.GetNode("inlinedAt");
			return current.ScopeNode;
		}
	}
}

extension DIExpr
{
	/// Whether two expressions describe common bits. One without a fragment describes the whole variable.
	public static bool FragmentsOverlap(MDNode a, MDNode b)
	{
		let first = GetFragment(a);
		let second = GetFragment(b);
		if (!first.HasValue || !second.HasValue)
			return true;
		return (first.Value.mOffset < second.Value.mOffset + second.Value.mSize) &&
			(second.Value.mOffset < first.Value.mOffset + first.Value.mSize);
	}

	/// Whether the expression gives a value, not a location.
	public static bool IsImplicit(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (elements[i] == cStackValue)
				return true;
		}
		return false;
	}

	/// Adds operations to the end, but in front of DW_OP_stack_value and the fragment.
	public static MDNode Append(MDNode expression, List<uint64> ops)
	{
		let elements = GetElements(expression, .. scope .());
		int position = 0;
		while ((position < elements.Count) && (elements[position] != cStackValue) && (elements[position] != cFragment))
			position += SizeAt(elements, position);
		elements.Insert(position, ops);
		return FoldConstantMath(Get(expression.mContext, elements));
	}

	/// Whether the location is the value something had at the entry of the function.
	public static bool IsEntryValue(MDNode expression)
	{
		let elements = scope List<uint64>();
		return GetSingleLocationElements(expression, elements) && !elements.IsEmpty && (elements[0] == cEntryValue);
	}

	public static MDNode ConvertToVariadic(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (elements[i] == cArg)
				return expression;
		}
		elements.Insert(0, scope uint64[](cArg, 0));
		return Get(expression.mContext, elements);
	}

	/// The expression without a number for its only location, or null if it has more than one.
	public static MDNode ConvertToNonVariadic(MDNode expression)
	{
		let elements = scope List<uint64>();
		return GetSingleLocationElements(expression, elements) ? Get(expression.mContext, elements) : null;
	}

	/// The same expression for the value that a register had on entry to the function.
	public static MDNode PrependEntryValue(MDNode expression) => Prepend(expression, scope List<uint64>()..AddRange(scope uint64[](cEntryValue, 1)), false);

	public static bool IsEmpty(MDNode expression) => GetElements(expression, .. scope .()).IsEmpty;
	public static bool IsDeref(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		return (elements.Count == 1) && (elements[0] == cDeref);
	}

	/// Whether there is one location, with or without a number.
	public static bool IsSingleLocation(MDNode expression) => GetSingleLocationElements(expression, scope .());

	/// Whether it does more than to name a location.
	public static bool IsComplex(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if ((elements[i] != cFragment) && (elements[i] != cTagOffset) && (elements[i] != cArg))
				return true;
		}
		return false;
	}

	/// The expression with one location less, for which another one takes its place.
	public static MDNode ReplaceArg(MDNode expression, uint64 old, uint64 replacement)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if ((elements[i] != cArg) || (elements[i + 1] < old))
				continue;
			let argument = (elements[i + 1] == old) ? replacement : elements[i + 1];
			// The old location is gone, so that those after it have lower numbers.
			elements[i + 1] = (argument > old) ? argument - 1 : argument;
		}
		return Get(expression.mContext, elements);
	}

	/// Keeps only which part of the variable it is about.
	public static MDNode ConvertToUndef(MDNode expression)
	{
		let fragment = GetFragment(expression);
		if (!fragment.HasValue)
			return Get(expression.mContext, .());
		return Get(expression.mContext, scope uint64[](cFragment, fragment.Value.mOffset, fragment.Value.mSize));
	}

	/// The expression applied to the result of ops. That is a value and not an address if stackValue is set.
	public static MDNode Prepend(MDNode expression, List<uint64> ops, bool stackValue)
	{
		var stackValue;
		let elements = GetElements(expression, .. scope .());
		let result = scope List<uint64>(ops);
		stackValue &= !ops.IsEmpty;
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (stackValue && ((elements[i] == cStackValue) || (elements[i] == cFragment)))
			{
				if (elements[i] == cFragment)
					result.Add(cStackValue);
				stackValue = false;
			}
			result.AddRange(elements.GetRange(i, SizeAt(elements, i)));
		}
		if (stackValue)
			result.Add(cStackValue);
		return Get(expression.mContext, result);
	}

	/// Applies the conversions at the start of an expression to a constant. Returns the rest of the expression.
	public static MDNode ConstantFold(MDNode expression, ref ConstantInt constant)
	{
		let elements = GetElements(expression, .. scope .());
		var value = constant.mValue;
		int i = 0;
		while ((i < elements.Count) && (elements[i] == cConvert))
		{
			value = (elements[i + 2] == cEncodingSigned) ? value.SExtOrTrunc((.)elements[i + 1]) : value.ZExtOrTrunc((.)elements[i + 1]);
			i += 3;
		}
		if (i == 0)
			return expression;
		let context = expression.mContext;
		constant = (ConstantInt)context.GetInt(context.GetInt(value.Width), value);
		return Get(context, elements.GetRange(i));
	}

	/// Brings expressions with and without location numbers, and those of memory, to the same form.
	static void Canonicalize(MDNode expression, bool isIndirect, List<uint64> result)
	{
		var isIndirect;
		let elements = GetElements(expression, .. scope .());
		if (GetNumLocationOperands(expression) == 0)
			result.AddRange(scope uint64[](cArg, 0));
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (isIndirect && ((elements[i] == cStackValue) || (elements[i] == cFragment)))
			{
				result.Add(cDeref);
				isIndirect = false;
			}
			result.AddRange(elements.GetRange(i, SizeAt(elements, i)));
		}
		if (isIndirect)
			result.Add(cDeref);
	}

	/// Whether two expressions, which may apply to memory that a register points to, mean the same.
	public static bool IsEqual(MDNode a, bool isIndirectA, MDNode b, bool isIndirectB)
	{
		let first = Canonicalize(a, isIndirectA, .. scope .());
		let second = Canonicalize(b, isIndirectB, .. scope .());
		if (first.Count != second.Count)
			return false;
		for (int i < first.Count)
		{
			if (first[i] != second[i])
				return false;
		}
		return true;
	}

	public static bool IsFragment(MDNode expression) => GetFragment(expression).HasValue;

	/// Whether an expression is a constant that is a value, and if so whether that is signed.
	public static bool? IsConstant(List<uint64> elements)
	{
		if ((elements.Count != 2) && (elements.Count != 3) && (elements.Count != 6))
			return null;
		if ((elements[0] != cConstu) && (elements[0] != cConsts))
			return null;
		bool isSigned = elements[0] == cConsts;
		if ((elements.Count == 2) || ((elements.Count == 3) && (elements[2] == cStackValue)) ||
			((elements.Count == 6) && (elements[2] == cStackValue) && (elements[3] == cFragment)))
			return isSigned;
		return null;
	}
}
