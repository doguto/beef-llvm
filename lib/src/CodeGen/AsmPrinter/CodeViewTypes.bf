// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/CodeViewDebug.cpp: the types
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The options of class, union and enum records
static class CVClassOptions
{
	public const uint16 cNone = 0, cHasConstructorOrDestructor = 2, cNested = 8, cContainsNestedClass = 0x10, cForwardReference = 0x80, cScoped = 0x100,
		cHasUniqueName = 0x200, cSealed = 0x400;
}

extension CodeViewDebug
{
	const uint32 cSingleInheritance = 1 << 16, cMultipleInheritance = 2 << 16, cVirtualInheritance = 3 << 16, cIntroducedVirtual = 1 << 18,
		cNonTrivial = 1 << 26, cIndirectVirtualBase = (1 << 2) | (1 << 5);
	// Members are public unless their class says otherwise.
	const uint16 cAccessPrivate = 1, cAccessProtected = 2, cAccessPublic = 3;

	TypeTable mTypes = new .() ~ delete _;
	/// By the node and, for member functions and the types of `this`, the class or function type they belong to.
	Dictionary<InlinedEntity, TypeIndex> mTypeIndices = new .() ~ delete _;
	/// Those of classes and unions with their definition. Zero while they are being lowered.
	Dictionary<MDNode, TypeIndex> mCompleteTypeIndices = new .() ~ delete _;
	/// Complete record types to emit after all active type lowerings are finished.
	List<MDNode> mDeferredCompleteTypes = new .() ~ delete _;
	int mTypeEmissionLevel;
	TypeIndex mVBPType;
	/// Members that are constants
	List<MDNode> mStaticConstMembers = new .() ~ delete _;

	MDNode mCurrentSubprogram;
	/// The names of types and what they are, of the current function and outside of functions.
	List<(String name, MDNode type)> mLocalUDTs = new .() ~ { ClearUDTs(_); delete _; };
	List<(String name, MDNode type)> mGlobalUDTs = new .() ~ { ClearUDTs(_); delete _; };

	static void ClearUDTs(List<(String name, MDNode type)> types)
	{
		for (let entry in types)
			delete entry.name;
		types.Clear();
	}

	void SetCurrentSubprogram(MDNode subprogram)
	{
		mCurrentSubprogram = subprogram;
		ClearUDTs(mLocalUDTs);
	}

	bool Is64BitPointer => PointerSize == 8;
	int PointerSize => mPrinter.mModule.mDataLayout.PointerBits(0) / 8;
	uint32 PointerKind => Is64BitPointer ? CVPointer.cNear64 : CVPointer.cNear32;

	TypeIndex Record(MDNode node, TypeIndex index, MDNode classType = null)
	{
		mTypeIndices.TryAdd(.(node, classType), index);
		return index;
	}

	/// Ends the lowering of a type that began with an increase of mTypeEmissionLevel.
	void LeaveTypeLowering()
	{
		// Don't decrement the level until after emitting deferred types, so inner ones don't attempt to emit deferred types.
		if (mTypeEmissionLevel == 1)
			EmitDeferredCompleteTypes();
		mTypeEmissionLevel--;
	}

	static StringView GetPrettyScopeName(MDNode node)
	{
		if (!node.Name.IsEmpty)
			return node.Name;
		switch (node.Tag)
		{
		case Dwarf.DW_TAG_enumeration_type, Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_union_type: return "<unnamed-tag>";
		case Dwarf.DW_TAG_namespace: return "`anonymous namespace'";
		default: return default;
		}
	}

	/// Puts the names of the scopes around name in front of it. Returns the closest subprogram.
	MDNode AppendQualifiedName(MDNode scopeNode, StringView name, String result)
	{
		MDNode subprogram = null;
		let components = scope List<StringView>();
		for (var current = scopeNode; current != null; current = current.ScopeNode)
		{
			if ((subprogram == null) && current.Is("DISubprogram"))
				subprogram = current;
			// If a type appears in a scope chain, make sure it gets emitted. The frontend will be responsible for deciding if this should be a forward
			// declaration or a complete type.
			if (current.Is("DICompositeType"))
				mDeferredCompleteTypes.Add(current);
			let component = GetPrettyScopeName(current);
			if (!component.IsEmpty)
				components.Add(component);
		}
		for (int i = components.Count - 1; i >= 0; i--)
			result.Append(components[i], "::");
		result.Append(name);
		return subprogram;
	}

	void GetFullyQualifiedName(MDNode scopeNode, StringView name, String result)
	{
		// Ensure types in the scope chain are emitted as soon as possible. This can create otherwise a situation where S_UDTs are emitted while looping in
		// EmitUDTs.
		mTypeEmissionLevel++;
		AppendQualifiedName(scopeNode, name, result);
		LeaveTypeLowering();
	}

	void GetFullyQualifiedName(MDNode type, String result) => GetFullyQualifiedName(type.ScopeNode, GetPrettyScopeName(type), result);

	TypeIndex GetStringId(StringView text)
	{
		let writer = scope TypeRecordWriter(LF.STRING_ID);
		writer.Index(.None);
		writer.Text(text);
		return mTypes.Insert(writer);
	}

	TypeIndex GetScopeIndex(MDNode node)
	{
		// No scope means global scope and that uses the zero index.
		//
		// We also use zero index when the scope is a DISubprogram to suppress the emission of LF_STRING_ID for the function, which can trigger a link-time
		// error with the linker in VS2019 version 16.11.2 or newer. Note, however, skipping the debug info emission for the DISubprogram is a temporary
		// fix. The root issue here is that we need to figure out the proper way to encode a function nested in another function (as introduced by the
		// Fortran 'contains' keyword) in CodeView.
		if ((node == null) || node.Is("DIFile") || node.Is("DISubprogram"))
			return .None;
		if (mTypeIndices.TryGetValue(.(node, null), let known))
			return known;
		return Record(node, GetStringId(GetFullyQualifiedName(node, .. scope .())));
	}

	static StringView RemoveTemplateArgs(StringView name)
	{
		// Remove template args from the display name. Assume that the template args are the last thing in the name.
		if (!name.EndsWith('>'))
			return name;
		int open = 0;
		for (int i = name.Length - 1; i >= 0; i--)
		{
			if (name[i] == '>')
				open++;
			else if ((name[i] == '<') && (--open == 0))
				return name.Substring(0, i);
		}
		return name;
	}

	TypeIndex GetFuncId(MDNode subprogram)
	{
		if (mTypeIndices.TryGetValue(.(subprogram, null), let known))
			return known;
		// The display name includes function template arguments. Drop them to match MSVC. We need to have the template arguments in the DISubprogram name
		// because they are used in other symbol records, such as S_GPROC32_IDs.
		let displayName = RemoveTemplateArgs(subprogram.Name);
		let parent = subprogram.ScopeNode;
		// If the scope is a class, then this must be a method. Member function types take some special handling, and require access to the subprogram.
		let isMethod = (parent != null) && parent.Is("DICompositeType");
		let writer = scope TypeRecordWriter(isMethod ? LF.MFUNC_ID : LF.FUNC_ID);
		if (isMethod)
		{
			writer.Index(GetTypeIndex(parent));
			writer.Index(GetMemberFunctionType(subprogram, parent));
		}
		else
		{
			writer.Index(GetScopeIndex(parent));
			writer.Index(GetTypeIndex(subprogram.GetNode("type")));
		}
		writer.Text(displayName);
		return Record(subprogram, mTypes.Insert(writer));
	}

	static bool IsNonTrivial(MDNode type) => type.HasFlag(cNonTrivial);

	static uint8 GetFunctionOptions(MDNode type, MDNode classType = null, StringView name = default)
	{
		uint8 options = 0;
		let types = type.GetNodes("types");
		// Add CxxReturnUdt option to functions that return nontrivial record types or methods that return record types.
		if (!types.IsEmpty)
		{
			let returned = (MDNode)types[0];
			if ((returned != null) && returned.Is("DICompositeType") && (IsNonTrivial(returned) || (classType != null)))
				options |= 1;
		}
		// DISubroutineType is unnamed. Use the name of the subprogram in the comparison.
		if ((classType != null) && IsNonTrivial(classType) && (name == classType.Name))
			options |= 2; // Constructor
		return options;
	}

	TypeIndex GetMemberFunctionType(MDNode subprogram, MDNode classType)
	{
		// Always use the method declaration as the key for the function type. The method declaration contains the this adjustment.
		let declaration = subprogram.GetNode("declaration") ?? subprogram;
		if (mTypeIndices.TryGetValue(.(declaration, classType), let known))
			return known;
		// Make sure complete type info for the class is emitted *after* the member function type, as the complete class type is likely to reference this
		// member function type.
		mTypeEmissionLevel++;
		let type = declaration.GetNode("type");
		let options = GetFunctionOptions(type, classType, declaration.Name);
		let result = Record(declaration, LowerMemberFunction(type, classType, (int32)declaration.GetInt("thisAdjustment"), declaration.HasFlag(DIFlags.cStaticMember),
			options), classType);
		LeaveTypeLowering();
		return result;
	}

	static bool ShouldEmitUDT(MDNode declaredType)
	{
		var type = declaredType;
		// MSVC does not emit UDTs for typedefs that are scoped to classes.
		if ((type.Tag == Dwarf.DW_TAG_typedef) && (type.ScopeNode != null))
		{
			switch (type.ScopeNode.Tag)
			{
			case Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_union_type: return false;
			default:
			}
		}
		while (true)
		{
			if ((type == null) || type.IsForwardDecl)
				return false;
			if (!type.Is("DIDerivedType"))
				return true;
			type = type.BaseType;
		}
	}

	void AddToUDTs(MDNode type)
	{
		// Don't record empty UDTs.
		if (type.Name.IsEmpty || !ShouldEmitUDT(type))
			return;
		let name = new String();
		let subprogram = AppendQualifiedName(type.ScopeNode, GetPrettyScopeName(type), name);
		if (subprogram == null)
			mGlobalUDTs.Add((name, type));
		else if (subprogram == mCurrentSubprogram)
			mLocalUDTs.Add((name, type));
		else
			// Upstream drops these types, too.
			delete name;
	}

	TypeIndex LowerType(MDNode type, MDNode classType)
	{
		switch (type.Tag)
		{
		case Dwarf.DW_TAG_array_type: return LowerArray(type);
		case Dwarf.DW_TAG_typedef: return LowerAlias(type);
		case Dwarf.DW_TAG_base_type: return LowerBasic(type);
		case Dwarf.DW_TAG_pointer_type:
			if (type.Name == "__vtbl_ptr_type")
				return LowerVFTableShape(type);
			return LowerPointer(type, 0);
		case Dwarf.DW_TAG_reference_type, Dwarf.DW_TAG_rvalue_reference_type: return LowerPointer(type, 0);
		case Dwarf.DW_TAG_ptr_to_member_type: return LowerMemberPointer(type, 0);
		case Dwarf.DW_TAG_restrict_type, Dwarf.DW_TAG_const_type, Dwarf.DW_TAG_volatile_type: return LowerModifier(type);
		case Dwarf.DW_TAG_subroutine_type:
			// The member function type of a member function pointer has no adjustment.
			return (classType != null) ? LowerMemberFunction(type, classType, 0, false, 0) : LowerFunction(type);
		case Dwarf.DW_TAG_enumeration_type: return LowerEnum(type);
		case Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_structure_type: return LowerClass(type);
		case Dwarf.DW_TAG_union_type: return LowerUnion(type);
		case Dwarf.DW_TAG_string_type: return WriteArray(.(SimpleTypeKind.NarrowCharacter), type.SizeInBits >> 3, type.Name);
		case Dwarf.DW_TAG_unspecified_type: return (type.Name == "decltype(nullptr)") ? TypeIndex.NullptrT : TypeIndex.None;
		default: return .None;
		}
	}

	TypeIndex LowerAlias(MDNode type)
	{
		let underlying = GetTypeIndex(type.BaseType);
		AddToUDTs(type);
		if ((underlying == TypeIndex(SimpleTypeKind.Int32Long)) && (type.Name == "HRESULT"))
			return .(SimpleTypeKind.HResult);
		if ((underlying == TypeIndex(SimpleTypeKind.UInt16Short)) && (type.Name == "wchar_t"))
			return .(SimpleTypeKind.WideCharacter);
		return underlying;
	}

	TypeIndex WriteArray(TypeIndex element, uint64 size, StringView name)
	{
		let writer = scope TypeRecordWriter(LF.ARRAY);
		writer.Index(element);
		// The type of the index is size_t, which depends on the bitness of the target.
		writer.Index(.(Is64BitPointer ? SimpleTypeKind.UInt64Quad : SimpleTypeKind.UInt32Long));
		writer.Unsigned(size);
		writer.Text(name);
		return mTypes.Insert(writer);
	}

	TypeIndex LowerArray(MDNode type)
	{
		let elementType = type.BaseType;
		var element = GetTypeIndex(elementType);
		var elementSize = GetBaseTypeSize(elementType) / 8;
		// Add subranges to array type.
		let ranges = type.GetNodes("elements");
		for (int i = ranges.Length - 1; i >= 0; i--)
		{
			let range = (MDNode)ranges[i];
			int64 count = -1;
			// If Subrange has a Count field, use it. Otherwise, if it has an upper bound, use (upper bound - lower bound + 1), where the lower bound is from
			// the field of the Subrange, or the language default lower bound if that field is unspecified.
			if (let given = range.GetConstantInt("count"))
				count = given;
			else if (let upper = range.GetConstantInt("upperBound"))
				// Fortran uses 1 as the default lower bound; other languages use 0.
				count = upper - (range.GetConstantInt("lowerBound") ?? (IsFortran ? 1 : 0)) + 1;
			// Forward declarations of arrays without a size and VLAs use a count of -1. Emit a count of zero in these cases to match what MSVC does for
			// arrays without a size. MSVC doesn't support VLAs, so it's not clear what we should do for them even if we could distinguish them.
			if (count == -1)
				count = 0;
			// Update the element size and element type index for subsequent subranges.
			elementSize = elementSize &* (uint64)count;
			// If this is the outermost array, use the size from the array. It will be more accurate if we had a VLA or an incomplete element type size.
			let size = ((i == 0) && (elementSize == 0)) ? type.SizeInBits / 8 : elementSize;
			element = WriteArray(element, size, (i == 0) ? type.Name : "");
		}
		return element;
	}

	TypeIndex LowerBasic(MDNode type)
	{
		let size = type.SizeInBits / 8;
		SimpleTypeKind kind = .None;
		switch (type.GetUInt("encoding"))
		{
		case Dwarf.DW_ATE_boolean:
			switch (size)
			{
			case 1: kind = .Boolean8;
			case 2: kind = .Boolean16;
			case 4: kind = .Boolean32;
			case 8: kind = .Boolean64;
			case 16: kind = .Boolean128;
			default:
			}
		case Dwarf.DW_ATE_complex_float:
			// The CodeView size for a complex represents the size of an individual component.
			switch (size)
			{
			case 4: kind = .Complex16;
			case 8: kind = .Complex32;
			case 16: kind = .Complex64;
			case 20: kind = .Complex80;
			case 32: kind = .Complex128;
			default:
			}
		case Dwarf.DW_ATE_float:
			switch (size)
			{
			case 2: kind = .Float16;
			case 4: kind = .Float32;
			case 6: kind = .Float48;
			case 8: kind = .Float64;
			case 10: kind = .Float80;
			case 16: kind = .Float128;
			default:
			}
		case Dwarf.DW_ATE_signed:
			switch (size)
			{
			case 1: kind = .SignedCharacter;
			case 2: kind = .Int16Short;
			case 4: kind = .Int32;
			case 8: kind = .Int64Quad;
			case 16: kind = .Int128Oct;
			default:
			}
		case Dwarf.DW_ATE_unsigned:
			switch (size)
			{
			case 1: kind = .UnsignedCharacter;
			case 2: kind = .UInt16Short;
			case 4: kind = .UInt32;
			case 8: kind = .UInt64Quad;
			case 16: kind = .UInt128Oct;
			default:
			}
		case Dwarf.DW_ATE_UTF:
			switch (size)
			{
			case 1: kind = .Character8;
			case 2: kind = .Character16;
			case 4: kind = .Character32;
			default:
			}
		case Dwarf.DW_ATE_signed_char:
			if (size == 1)
				kind = .SignedCharacter;
		case Dwarf.DW_ATE_unsigned_char:
			if (size == 1)
				kind = .UnsignedCharacter;
		default:
		}
		// Apply some fixups based on the source-level type name. Include some amount of canonicalization from an old naming scheme Clang used to use for
		// integer types (in an outdated effort to be compatible with GCC's debug info/GDB's behavior, which has since been addressed).
		let name = type.Name;
		if ((kind == .Int32) && ((name == "long int") || (name == "long")))
			kind = .Int32Long;
		if ((kind == .UInt32) && ((name == "long unsigned int") || (name == "unsigned long")))
			kind = .UInt32Long;
		if ((kind == .UInt16Short) && ((name == "wchar_t") || (name == "__wchar_t")))
			kind = .WideCharacter;
		if (((kind == .SignedCharacter) || (kind == .UnsignedCharacter)) && (name == "char"))
			kind = .NarrowCharacter;
		return .(kind);
	}

	TypeIndex WritePointer(TypeIndex pointee, uint32 kind, uint32 mode, uint32 options, uint8 size)
	{
		let writer = scope TypeRecordWriter(LF.POINTER);
		writer.Index(pointee);
		writer.U32(CVPointer.GetAttributes(kind, mode, options, size));
		return mTypes.Insert(writer);
	}

	TypeIndex LowerPointer(MDNode type, uint32 givenOptions)
	{
		var options = givenOptions;
		let pointee = GetTypeIndex(type.BaseType);
		let tag = type.Tag;
		let is64Bit = type.SizeInBits == 64;
		// Pointers to simple types without any options can use the mode of simple types, rather than having a dedicated pointer type record.
		if (pointee.IsSimple && (options == 0) && (pointee.SimpleMode == TypeIndex.cDirect) && (tag == Dwarf.DW_TAG_pointer_type))
			return .(pointee.SimpleKind, is64Bit ? TypeIndex.cNearPointer64 : TypeIndex.cNearPointer32);
		if (type.HasFlag(DIFlags.cObjectPointer))
			options |= CVPointer.cConst;
		return WritePointer(pointee, is64Bit ? CVPointer.cNear64 : CVPointer.cNear32, (tag == Dwarf.DW_TAG_reference_type) ? CVPointer.cLValueReference :
			(tag == Dwarf.DW_TAG_rvalue_reference_type) ? CVPointer.cRValueReference : CVPointer.cPointer, options, (uint8)(type.SizeInBits / 8));
	}

	TypeIndex LowerMemberPointer(MDNode type, uint32 options)
	{
		let isFunction = type.BaseType.Is("DISubroutineType");
		let classNode = type.GetNode("extraData");
		let classIndex = GetTypeIndex(classNode);
		let pointee = GetTypeIndex(type.BaseType, isFunction ? classNode : null);
		let size = (uint8)(type.SizeInBits / 8);
		// The size being zero generally implies that the member pointer type was incomplete, which can happen if it is part of a function prototype. In this
		// case, use the unknown model instead of the general model.
		uint16 representation;
		switch (type.Flags & cVirtualInheritance)
		{
		case cSingleInheritance: representation = 1;
		case cMultipleInheritance: representation = 2;
		case cVirtualInheritance: representation = 3;
		default: representation = (size == 0) ? 0 : 4;
		}
		if (isFunction && (representation != 0))
			representation += 4;
		let writer = scope TypeRecordWriter(LF.POINTER);
		writer.Index(pointee);
		writer.U32(CVPointer.GetAttributes(PointerKind, isFunction ? CVPointer.cToMemberFunction : CVPointer.cToDataMember, options, size));
		writer.Index(classIndex);
		writer.U16(representation);
		return mTypes.Insert(writer);
	}

	/// Given a DWARF calling convention, get the CodeView equivalent. If we don't have a translation, use the NearC convention.
	static uint8 GetCallingConvention(MDNode type)
	{
		switch (type.GetUInt("cc"))
		{
		case Dwarf.DW_CC_BORLAND_msfastcall: return 4;
		case Dwarf.DW_CC_BORLAND_thiscall: return 0xb;
		case Dwarf.DW_CC_BORLAND_stdcall: return 7;
		case Dwarf.DW_CC_BORLAND_pascal: return 2;
		case Dwarf.DW_CC_LLVM_vectorcall: return 0x18;
		default: return 0;
		}
	}

	TypeIndex LowerModifier(MDNode type)
	{
		uint16 modifiers = 0;
		uint32 options = 0;
		var underlying = type;
		ModifierLoop: while (underlying != null)
		{
			switch (underlying.Tag)
			{
			case Dwarf.DW_TAG_const_type:
				modifiers |= 1;
				options |= CVPointer.cConst;
			case Dwarf.DW_TAG_volatile_type:
				modifiers |= 2;
				options |= CVPointer.cVolatile;
			case Dwarf.DW_TAG_restrict_type:
				// Only pointer types be marked with __restrict. There is no known flag for __restrict in LF_MODIFIER records.
				options |= CVPointer.cRestrict;
			default: break ModifierLoop;
			}
			underlying = underlying.BaseType;
		}
		// Check if the inner type will use an LF_POINTER record. If so, the qualifiers will go in the LF_POINTER record. This comes up for types like
		// 'int *const' and 'int *__restrict', not the more common cases like 'const char *'.
		if (underlying != null)
		{
			switch (underlying.Tag)
			{
			case Dwarf.DW_TAG_pointer_type, Dwarf.DW_TAG_reference_type, Dwarf.DW_TAG_rvalue_reference_type: return LowerPointer(underlying, options);
			case Dwarf.DW_TAG_ptr_to_member_type: return LowerMemberPointer(underlying, options);
			default:
			}
		}
		let modified = GetTypeIndex(underlying);
		// Return the base type index if there aren't any modifiers. For example, the metadata could contain restrict wrappers around non-pointer types.
		return (modifiers == 0) ? modified : WriteModifier(modified, modifiers);
	}

	TypeIndex WriteModifier(TypeIndex type, uint16 modifiers)
	{
		let writer = scope TypeRecordWriter(LF.MODIFIER);
		writer.Index(type);
		writer.U16(modifiers);
		return mTypes.Insert(writer);
	}

	TypeIndex WriteArgList(Span<TypeIndex> arguments)
	{
		let writer = scope TypeRecordWriter(LF.ARGLIST);
		writer.U32((uint32)arguments.Length);
		for (let argument in arguments)
			writer.Index(argument);
		return mTypes.Insert(writer);
	}

	TypeIndex LowerFunction(MDNode type)
	{
		let indices = scope List<TypeIndex>();
		for (let argument in type.GetNodes("types"))
			indices.Add(GetTypeIndex((MDNode)argument));
		// MSVC uses type none for variadic argument.
		if ((indices.Count > 1) && (indices.Back == TypeIndex.Void))
			indices.Back = .None;
		let returned = indices.IsEmpty ? TypeIndex.Void : indices[0];
		if (!indices.IsEmpty)
			indices.RemoveAt(0);
		let arguments = WriteArgList(indices);
		let writer = scope TypeRecordWriter(LF.PROCEDURE);
		writer.Index(returned);
		writer.U8(GetCallingConvention(type));
		writer.U8(GetFunctionOptions(type));
		writer.U16((uint16)indices.Count);
		writer.Index(arguments);
		return mTypes.Insert(writer);
	}

	TypeIndex LowerMemberFunction(MDNode type, MDNode classType, int32 thisAdjustment, bool isStatic, uint8 options)
	{
		let classIndex = GetTypeIndex(classType);
		let types = type.GetNodes("types");
		int index = 0;
		var returned = TypeIndex.Void;
		if (!types.IsEmpty)
			returned = GetTypeIndex((MDNode)types[index++]);
		// If the first argument is a pointer type and this isn't a static method, treat it as the special 'this' parameter, which is encoded separately from
		// the arguments.
		TypeIndex thisIndex = .None;
		if (!isStatic && (types.Length > index))
		{
			let first = (MDNode)types[index];
			if ((first != null) && first.Is("DIDerivedType") && (first.Tag == Dwarf.DW_TAG_pointer_type))
			{
				thisIndex = GetTypeIndexForThis(first, type);
				index++;
			}
		}
		let arguments = scope List<TypeIndex>();
		for (; index < types.Length; index++)
			arguments.Add(GetTypeIndex((MDNode)types[index]));
		// MSVC uses type none for variadic argument.
		if (!arguments.IsEmpty && (arguments.Back == TypeIndex.Void))
			arguments.Back = .None;
		let list = WriteArgList(arguments);
		let writer = scope TypeRecordWriter(LF.MFUNCTION);
		writer.Index(returned);
		writer.Index(classIndex);
		writer.Index(thisIndex);
		writer.U8(GetCallingConvention(type));
		writer.U8(options);
		writer.U16((uint16)arguments.Count);
		writer.Index(list);
		writer.U32((uint32)thisAdjustment);
		return mTypes.Insert(writer);
	}

	TypeIndex LowerVFTableShape(MDNode type)
	{
		let count = (int)type.SizeInBits / (8 * mContext.mAsmInfo.mCodePointerSize);
		let writer = scope TypeRecordWriter(LF.VTSHAPE);
		writer.U16((uint16)count);
		// All slots are for near pointers.
		for (int i = 0; i < count; i += 2)
			writer.U8((i + 1 < count) ? 0x55 : 0x50);
		return mTypes.Insert(writer);
	}

	static uint16 GetAccess(MDNode record, MDNode member)
	{
		switch (member.Flags & DIFlags.cAccessibility)
		{
		case DIFlags.cPrivate: return cAccessPrivate;
		case DIFlags.cProtected: return cAccessProtected;
		case DIFlags.cPublic: return cAccessPublic;
		// If there was no explicit access control, provide the default for the tag.
		default: return (record.Tag == Dwarf.DW_TAG_class_type) ? cAccessPrivate : cAccessPublic;
		}
	}

	/// The access, what kind of method it is, and its options
	static uint16 GetMethodAttributes(MDNode record, MDNode method, bool isIntroduced)
	{
		uint16 kind = 0;
		if (method.HasFlag(DIFlags.cStaticMember))
			kind = 2;
		else
		{
			switch (method.SPFlags & DIFlags.cSPVirtuality)
			{
			case 1: kind = isIntroduced ? 4 : 1;
			case 2: kind = isIntroduced ? 6 : 5;
			default:
			}
		}
		return GetAccess(record, method) | (kind << 2) | (method.IsArtificial ? 0x100 : 0);
	}

	/// The options that should be present on both the forward declaration and the definition of a tag type.
	static uint16 GetCommonClassOptions(MDNode type)
	{
		uint16 options = 0;
		// MSVC always sets this flag, even for local types. Clang doesn't always appear to give every type a linkage name, which may be problematic for us.
		if (!type.GetString("identifier").IsEmpty)
			options |= CVClassOptions.cHasUniqueName;
		// Put the Nested flag on a type if it appears immediately inside a tag type. Do not walk the scope chain. Do not attempt to compute
		// ContainsNestedClass here. That flag is only set on definitions, and not forward declarations.
		let parent = type.ScopeNode;
		if ((parent != null) && parent.Is("DICompositeType"))
			options |= CVClassOptions.cNested;
		// Put the Scoped flag on function-local types. MSVC puts this flag for enum type only when it has an immediate function scope. Clang never puts enums
		// inside DILexicalBlock scopes. Enum types, as generated by clang, are always in function, class, or file scopes.
		if (type.Tag == Dwarf.DW_TAG_enumeration_type)
		{
			if ((parent != null) && parent.Is("DISubprogram"))
				options |= CVClassOptions.cScoped;
			return options;
		}
		for (var current = parent; current != null; current = current.ScopeNode)
		{
			if (current.Is("DISubprogram"))
				return options | CVClassOptions.cScoped;
		}
		return options;
	}

	void AddUDTSrcLine(MDNode type, TypeIndex index)
	{
		let file = type.File;
		if (file == null)
			return;
		let source = GetStringId(GetFullFilepath(file));
		let writer = scope TypeRecordWriter(LF.UDT_SRC_LINE);
		writer.Index(index);
		writer.Index(source);
		writer.U32(type.Line);
		mTypes.Insert(writer);
	}

	/// In as few bits as it needs, and without regard to a sign, like upstream.
	static uint64 GetEnumeratorValue(MDNode enumerator)
	{
		let text = enumerator.GetField("value")?.mText ?? "0";
		// Those that need more than 64 bits become the largest number, which the functions of the library do not notice.
		let isNegative = text.StartsWith('-');
		let digits = text.Substring(isNegative ? 1 : 0);
		StringView largest = isNegative ? "9223372036854775808" : "18446744073709551615";
		if ((digits.Length > largest.Length) || ((digits.Length == largest.Length) && (StringView.Compare(digits, largest, false) > 0)))
			return uint64.MaxValue;
		let magnitude = uint64.Parse(digits).GetValueOrDefault();
		if (!isNegative)
			return magnitude;
		let value = (int64)(0UL &- magnitude);
		int width = 1;
		while (value < (int64.MinValue >> (64 - width)))
			width++;
		return (uint64)value & (uint64.MaxValue >> (64 - width));
	}

	TypeIndex LowerEnum(MDNode type)
	{
		var options = GetCommonClassOptions(type);
		TypeIndex fields = .None;
		int count = 0;
		if (type.IsForwardDecl)
			options |= CVClassOptions.cForwardReference;
		else
		{
			let list = scope FieldListWriter();
			// We assume that the frontend provides all members in source declaration order, which is what MSVC does.
			for (let element in type.GetNodes("elements"))
			{
				let enumerator = (MDNode)element;
				if ((enumerator == null) || !enumerator.Is("DIEnumerator"))
					continue;
				list.BeginMember(LF.ENUMERATE);
				list.U16(cAccessPublic);
				// Upstream always emits these as unsigned.
				list.Unsigned(GetEnumeratorValue(enumerator));
				list.Text(enumerator.Name);
				list.EndMember();
				count++;
			}
			fields = list.AddTo(mTypes);
		}
		let name = GetFullyQualifiedName(type, .. scope .());
		let underlying = GetTypeIndex(type.BaseType);
		let writer = scope TypeRecordWriter(LF.ENUM);
		writer.U16((uint16)count);
		writer.U16(options);
		writer.Index(underlying);
		writer.Index(fields);
		writer.Names(name, type.GetString("identifier"), (options & CVClassOptions.cHasUniqueName) != 0);
		let result = mTypes.Insert(writer);
		AddUDTSrcLine(type, result);
		return result;
	}

	struct MemberInfo
	{
		public MDNode mNode;
		public uint64 mBaseOffset;
	}

	class ClassInfo
	{
		public List<MDNode> mInheritance = new .() ~ delete _;
		public List<MemberInfo> mMembers = new .() ~ delete _;
		/// Those of each name
		public List<List<MDNode>> mMethods = new .() ~ DeleteContainerAndItems!(_);
		public TypeIndex mVShape;
		public List<MDNode> mNestedTypes = new .() ~ delete _;
	}

	void CollectMember(ClassInfo info, MDNode member)
	{
		if (!member.Name.IsEmpty)
		{
			info.mMembers.Add(.() { mNode = member });
			// Collect static const data members with values.
			if (member.HasFlag(DIFlags.cStaticMember))
			{
				let value = member.GetValue("extraData");
				if ((value is ConstantInt) || (value is ConstantFP))
					mStaticConstMembers.Add(member);
			}
			return;
		}
		// An unnamed member may represent a nested struct or union. Attempt to interpret the unnamed member as a DICompositeType possibly wrapped in
		// qualifier types. Add all the indirect fields to the current record if that succeeds, and drop the member if that fails.
		var type = member.BaseType;
		while ((type != null) && ((type.Tag == Dwarf.DW_TAG_const_type) || (type.Tag == Dwarf.DW_TAG_volatile_type)))
			type = type.BaseType;
		if ((type == null) || !type.Is("DICompositeType"))
			return;
		let nested = scope ClassInfo();
		CollectClassInfo(type, nested);
		for (let field in nested.mMembers)
			info.mMembers.Add(.() { mNode = field.mNode, mBaseOffset = field.mBaseOffset + member.OffsetInBits });
	}

	void CollectClassInfo(MDNode type, ClassInfo info)
	{
		// We assume that the frontend provides all members in source declaration order, which is what MSVC does.
		ElementLoop: for (let item in type.GetNodes("elements"))
		{
			let element = (MDNode)item;
			if (element == null)
				continue;
			if (element.Is("DISubprogram"))
			{
				for (let methods in info.mMethods)
				{
					if (methods[0].Name == element.Name)
					{
						methods.Add(element);
						continue ElementLoop;
					}
				}
				info.mMethods.Add(new .() { element });
			}
			else if (element.Is("DIDerivedType"))
			{
				switch (element.Tag)
				{
				case Dwarf.DW_TAG_member: CollectMember(info, element);
				case Dwarf.DW_TAG_inheritance: info.mInheritance.Add(element);
				case Dwarf.DW_TAG_pointer_type:
					if (element.Name == "__vtbl_ptr_type")
						info.mVShape = GetTypeIndex(element);
				case Dwarf.DW_TAG_typedef: info.mNestedTypes.Add(element);
				default: // MSVC no longer describes friends.
				}
			}
			else if (element.Is("DICompositeType"))
				info.mNestedTypes.Add(element);
		}
	}

	/// Whether the definition should be emitted instead of a forward reference.
	static bool ShouldAlwaysEmitCompleteClassType(MDNode type) => type.Name.IsEmpty && type.GetString("identifier").IsEmpty && !type.IsForwardDecl;

	TypeIndex WriteClass(MDNode type, int count, uint16 options, TypeIndex fields, TypeIndex shape, uint64 size)
	{
		let name = GetFullyQualifiedName(type, .. scope .());
		let isUnion = type.Tag == Dwarf.DW_TAG_union_type;
		let writer = scope TypeRecordWriter(isUnion ? LF.UNION : (type.Tag == Dwarf.DW_TAG_class_type) ? LF.CLASS : LF.STRUCTURE);
		writer.U16((uint16)count);
		writer.U16(options);
		writer.Index(fields);
		if (!isUnion)
		{
			writer.Index(.None);
			writer.Index(shape);
		}
		writer.Unsigned(size);
		writer.Names(name, type.GetString("identifier"), (options & CVClassOptions.cHasUniqueName) != 0);
		return mTypes.Insert(writer);
	}

	/// First, construct the forward declaration. Don't look into the type to compute its options, since it might not be available in all TUs.
	TypeIndex WriteForwardDecl(MDNode type)
	{
		let result = WriteClass(type, 0, CVClassOptions.cForwardReference | GetCommonClassOptions(type), .None, .None, 0);
		if (!type.IsForwardDecl)
			mDeferredCompleteTypes.Add(type);
		return result;
	}

	TypeIndex LowerClass(MDNode type)
	{
		// Emit the complete type for unnamed structs. C++ classes with methods which have a circular reference back to the class type are expected to be named
		// by the front-end and should not be "unnamed". C unnamed structs should not have circular references.
		if (!ShouldAlwaysEmitCompleteClassType(type))
			return WriteForwardDecl(type);
		// If this unnamed complete type is already in the process of being defined then the description of the type is malformed and cannot be emitted into
		// CodeView correctly so report a fatal error.
		if (mCompleteTypeIndices.TryGetValue(type, let known) && known.IsNone)
			CodeGenError.Fatal("cannot debug circular reference to unnamed type");
		return GetCompleteTypeIndex(type);
	}

	TypeIndex LowerUnion(MDNode type) => ShouldAlwaysEmitCompleteClassType(type) ? GetCompleteTypeIndex(type) : WriteForwardDecl(type);

	TypeIndex LowerCompleteType(MDNode type)
	{
		let isUnion = type.Tag == Dwarf.DW_TAG_union_type;
		var options = GetCommonClassOptions(type);
		if (isUnion)
			options |= CVClassOptions.cSealed;
		let fields = LowerRecordFieldList(type, let shape, let count, let hasNested);
		if (hasNested)
			options |= CVClassOptions.cContainsNestedClass;
		// MSVC appears to set this flag by searching any destructor or method with FunctionOptions::Constructor among the emitted members. Clang AST has all
		// the members, however special member functions are not yet emitted into debug information. For now checking a class's non-triviality seems enough.
		if (!isUnion && IsNonTrivial(type))
			options |= CVClassOptions.cHasConstructorOrDestructor;
		let result = WriteClass(type, count, options, fields, shape, type.SizeInBits / 8);
		AddUDTSrcLine(type, result);
		AddToUDTs(type);
		return result;
	}

	TypeIndex LowerRecordFieldList(MDNode type, out TypeIndex shape, out int memberCount, out bool hasNested)
	{
		// Manually count members. MSVC appears to count everything that generates a field list record. Each individual overload in a method overload group
		// contributes to this count, even though the overload group is a single field list record.
		memberCount = 0;
		let info = scope ClassInfo();
		CollectClassInfo(type, info);
		shape = info.mVShape;
		hasNested = !info.mNestedTypes.IsEmpty;
		let list = scope FieldListWriter();

		for (let parent in info.mInheritance)
		{
			memberCount++;
			let isVirtual = parent.HasFlag(DIFlags.cVirtual);
			// The order of these two has an effect on the numbers.
			let pointerIndex = isVirtual ? GetVBPTypeIndex() : TypeIndex.None;
			let parentIndex = GetTypeIndex(parent.BaseType);
			list.BeginMember(!isVirtual ? LF.BCLASS : ((parent.Flags & cIndirectVirtualBase) == cIndirectVirtualBase) ? LF.IVBCLASS : LF.VBCLASS);
			list.U16(GetAccess(type, parent));
			list.Index(parentIndex);
			if (isVirtual)
			{
				list.Index(pointerIndex);
				list.Unsigned((uint32)((parent.GetValue("extraData") as ConstantInt)?.SExtValue ?? 0));
				// Despite the accessor name, the offset is really in bytes.
				list.Unsigned((uint32)(parent.OffsetInBits / 4));
			}
			else
				list.Unsigned(parent.OffsetInBits / 8);
			list.EndMember();
		}

		for (let member in info.mMembers)
		{
			memberCount++;
			let node = member.mNode;
			var memberType = GetTypeIndex(node.BaseType);
			let access = GetAccess(type, node);
			if (node.HasFlag(DIFlags.cStaticMember))
			{
				list.BeginMember(LF.STMEMBER);
				list.U16(access);
				list.Index(memberType);
				list.Text(node.Name);
				list.EndMember();
				continue;
			}
			// Virtual function pointer member.
			if (node.IsArtificial && node.Name.StartsWith("_vptr$"))
			{
				list.BeginMember(LF.VFUNCTAB);
				list.U16(0);
				list.Index(memberType);
				list.EndMember();
				continue;
			}
			var offset = node.OffsetInBits + member.mBaseOffset;
			if (node.HasFlag(DIFlags.cBitField))
			{
				var start = offset;
				if (let storage = node.GetValue("extraData") as ConstantInt)
					offset = storage.ZExtValue + member.mBaseOffset;
				start = start &- offset;
				let writer = scope TypeRecordWriter(LF.BITFIELD);
				writer.Index(memberType);
				writer.U8((uint8)node.SizeInBits);
				writer.U8((uint8)start);
				memberType = mTypes.Insert(writer);
			}
			list.BeginMember(LF.MEMBER);
			list.U16(access);
			list.Index(memberType);
			list.Unsigned(offset / 8);
			list.Text(node.Name);
			list.EndMember();
		}

		for (let methods in info.mMethods)
		{
			let isOverloaded = methods.Count > 1;
			let overloads = scope TypeRecordWriter(LF.METHODLIST);
			for (let method in methods)
			{
				memberCount++;
				let methodType = GetMemberFunctionType(method, type);
				let isIntroduced = method.HasFlag(cIntroducedVirtual);
				let attributes = GetMethodAttributes(type, method, isIntroduced);
				if (!isOverloaded)
					list.BeginMember(LF.ONEMETHOD);
				let writer = isOverloaded ? overloads : list;
				writer.U16(attributes);
				if (isOverloaded)
					writer.U16(0);
				writer.Index(methodType);
				// The offset in the virtual table, for those that are virtual
				if (isIntroduced && ((attributes & 0x10) != 0))
					writer.U32((uint32)((int)method.GetUInt("virtualIndex") * PointerSize));
			}
			if (isOverloaded)
			{
				// Upstream does not split long lists of overloads either.
				let overloadsIndex = mTypes.Insert(overloads);
				list.BeginMember(LF.METHOD);
				list.U16((uint16)methods.Count);
				list.Index(overloadsIndex);
			}
			list.Text(methods[0].Name);
			list.EndMember();
		}

		for (let nested in info.mNestedTypes)
		{
			memberCount++;
			let nestedIndex = GetTypeIndex(nested);
			list.BeginMember(LF.NESTTYPE);
			list.U16(0);
			list.Index(nestedIndex);
			list.Text(nested.Name);
			list.EndMember();
		}
		return list.AddTo(mTypes);
	}

	/// 'const int *', the type of pointers to tables of virtual bases
	TypeIndex GetVBPTypeIndex()
	{
		if (mVBPType.IsNone)
			mVBPType = WritePointer(WriteModifier(.(SimpleTypeKind.Int32), 1), PointerKind, CVPointer.cPointer, 0, (uint8)PointerSize);
		return mVBPType;
	}

	/// Of a class or union this is the forward declaration if it has a name.
	TypeIndex GetTypeIndex(MDNode type, MDNode classType = null)
	{
		// The null type is the void type.
		if (type == null)
			return .Void;
		if (mTypeIndices.TryGetValue(.(type, classType), let known))
			return known;
		mTypeEmissionLevel++;
		let result = Record(type, LowerType(type, classType), classType);
		LeaveTypeLowering();
		return result;
	}

	TypeIndex GetTypeIndexForThis(MDNode pointer, MDNode functionType)
	{
		let options = functionType.HasFlag(DIFlags.cLValueReference) ? CVPointer.cLValueRefThis :
			functionType.HasFlag(DIFlags.cRValueReference) ? CVPointer.cRValueRefThis : (uint32)0;
		if (mTypeIndices.TryGetValue(.(pointer, functionType), let known))
			return known;
		mTypeEmissionLevel++;
		let result = Record(pointer, LowerPointer(pointer, options), functionType);
		LeaveTypeLowering();
		return result;
	}

	TypeIndex GetTypeIndexForReferenceTo(MDNode type) =>
		WritePointer(GetTypeIndex(type), PointerKind, CVPointer.cLValueReference, 0, (uint8)(type.SizeInBits / 8));

	TypeIndex GetCompleteTypeIndex(MDNode declaredType)
	{
		var type = declaredType;
		if (type == null)
			return .Void;
		// Look through typedefs when getting the complete type index. Call GetTypeIndex on the typedef to ensure that any UDTs are accumulated and are
		// emitted only once.
		if (type.Tag == Dwarf.DW_TAG_typedef)
			GetTypeIndex(type);
		while ((type != null) && (type.Tag == Dwarf.DW_TAG_typedef))
			type = type.BaseType;
		if (type == null)
			return .Void;
		// If this is a non-record type, the complete type index is the same as the normal type index.
		switch (type.Tag)
		{
		case Dwarf.DW_TAG_class_type, Dwarf.DW_TAG_structure_type, Dwarf.DW_TAG_union_type:
		default: return GetTypeIndex(type);
		}
		mTypeEmissionLevel++;
		defer LeaveTypeLowering();
		// Make sure the forward declaration is emitted first. It's unclear if this is necessary, but MSVC does it, and we should follow suit until we can
		// show otherwise. We only emit a forward declaration for named types.
		if (!type.Name.IsEmpty || !type.GetString("identifier").IsEmpty)
		{
			let forward = GetTypeIndex(type);
			// Just use the forward decl if we don't have complete type info. This might happen if the frontend is using modules and expects the complete
			// definition to be emitted elsewhere.
			if (type.IsForwardDecl)
				return forward;
		}
		// Insert the type with a null index to signify that the type is currently being lowered.
		if (mCompleteTypeIndices.TryGetValue(type, let known))
			return known;
		mCompleteTypeIndices[type] = .None;
		let result = LowerCompleteType(type);
		mCompleteTypeIndices[type] = result;
		return result;
	}

	/// Emit all the deferred complete record types. Try to do this in FIFO order, and do this until fixpoint, as each complete record type typically references
	/// many other record types.
	void EmitDeferredCompleteTypes()
	{
		let types = scope List<MDNode>();
		while (!mDeferredCompleteTypes.IsEmpty)
		{
			types.Clear();
			types.AddRange(mDeferredCompleteTypes);
			mDeferredCompleteTypes.Clear();
			for (let type in types)
				GetCompleteTypeIndex(type);
		}
	}

	void EmitTypeInformation()
	{
		if (mTypes.IsEmpty)
			return;
		// Start the .debug$T or .debug$P section with 0x4.
		mStreamer.SwitchSection(mContext.ObjectFileInfo.COFFDebugTypesSection);
		EmitMagicVersion();
		scope TypeRecordPrinter(mStreamer, mTypes).PrintAll();
	}

	void EmitTypeHashes()
	{
		if (mTypes.IsEmpty)
			return;
		// Start the .debug$H section with the version and hash algorithm, currently hardcoded to version 0, BLAKE3.
		mStreamer.SwitchSection(mContext.ObjectFileInfo.COFFGlobalTypeHashesSection);
		mStreamer.EmitValueToAlignment(4);
		EmitComment("Magic", 0x133c9c5);
		EmitComment("Section Version", 0, 2);
		EmitComment("Hash Algorithm", 2, 2);
		let hashes = scope List<uint8[8]>();
		mTypes.ComputeHashes(hashes);
		for (int i < hashes.Count)
		{
			var hash = hashes[i];
			if (mStreamer.IsVerboseAsm)
			{
				// Emit an EOL-comment describing which TypeIndex this hash corresponds to, as well as the stringified SHA1 hash.
				let comment = scope $"0x{TypeIndex.cFirstNonSimple + (uint32)i:X} [";
				for (let part in hash)
					comment.AppendF("{:X2}", part);
				mStreamer.AddComment(comment..Append(']'));
			}
			mStreamer.EmitBinaryData(Span<uint8>(&hash, 8));
		}
	}
}
