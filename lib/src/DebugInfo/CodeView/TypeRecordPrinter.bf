// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/DebugInfo/CodeView/TypeRecordMapping.cpp and CodeViewRecordIO.cpp that stream, and of EnumTables.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.DebugInfo;

/// Emits the records of a table field by field, with comments about what they mean.
class TypeRecordPrinter
{
	typealias Flag = (StringView name, uint32 value);

	static Flag[12] sClassOptions = .(("Packed", 1), ("HasConstructorOrDestructor", 2), ("HasOverloadedOperator", 4), ("Nested", 8),
		("ContainsNestedClass", 0x10), ("HasOverloadedAssignmentOperator", 0x20), ("HasConversionOperator", 0x40), ("ForwardReference", 0x80),
		("Scoped", 0x100), ("HasUniqueName", 0x200), ("Sealed", 0x400), ("Intrinsic", 0x2000));
	static Flag[5] sMethodOptions = .(("Pseudo", 0x20), ("NoInherit", 0x40), ("NoConstruct", 0x80), ("CompilerGenerated", 0x100), ("Sealed", 0x200));
	static Flag[3] sModifiers = .(("Const", 1), ("Volatile", 2), ("Unaligned", 4));
	static Flag[3] sFunctionOptions = .(("CxxReturnUdt", 1), ("Constructor", 2), ("ConstructorWithVirtualBases", 4));
	static StringView[4] sAccess = .("None", "Private", "Protected", "Public");
	static StringView[7] sMethodKinds = .("Vanilla", "Virtual", "Static", "Friend", "IntroducingVirtual", "PureVirtual", "PureIntroducingVirtual");
	static StringView[13] sPointerKinds = .("Near16", "Far16", "Huge16", "BasedOnSegment", "BasedOnValue", "BasedOnSegmentValue", "BasedOnAddress",
		"BasedOnSegmentAddress", "BasedOnType", "BasedOnSelf", "Near32", "Far32", "Near64");
	static StringView[5] sPointerModes = .("Pointer", "LValueReference", "PointerToDataMember", "PointerToMemberFunction", "RValueReference");
	static StringView[9] sRepresentations = .("Unknown", "SingleInheritanceData", "MultipleInheritanceData", "VirtualInheritanceData", "GeneralData",
		"SingleInheritanceFunction", "MultipleInheritanceFunction", "VirtualInheritanceFunction", "GeneralFunction");
	static StringView[26] sCallingConventions = .("NearC", "FarC", "NearPascal", "FarPascal", "NearFast", "FarFast", "", "NearStdCall", "FarStdCall",
		"NearSysCall", "FarSysCall", "ThisCall", "MipsCall", "Generic", "AlphaCall", "PpcCall", "SHCall", "ArmCall", "AM33Call", "TriCall", "SH5Call",
		"M32RCall", "ClrCall", "Inline", "NearVector", "Swift");

	static (uint16 kind, StringView name, StringView leaf)[30] sLeaves = .(
		(LF.VTSHAPE, "VFTableShape", "LF_VTSHAPE"), (LF.MODIFIER, "Modifier", "LF_MODIFIER"), (LF.POINTER, "Pointer", "LF_POINTER"),
		(LF.PROCEDURE, "Procedure", "LF_PROCEDURE"), (LF.MFUNCTION, "MemberFunction", "LF_MFUNCTION"), (LF.ARGLIST, "ArgList", "LF_ARGLIST"),
		(LF.FIELDLIST, "FieldList", "LF_FIELDLIST"), (LF.BITFIELD, "BitField", "LF_BITFIELD"), (LF.METHODLIST, "MethodOverloadList", "LF_METHODLIST"),
		(LF.ARRAY, "Array", "LF_ARRAY"), (LF.CLASS, "Class", "LF_CLASS"), (LF.STRUCTURE, "Struct", "LF_STRUCTURE"), (LF.UNION, "Union", "LF_UNION"),
		(LF.ENUM, "Enum", "LF_ENUM"), (LF.FUNC_ID, "FuncId", "LF_FUNC_ID"), (LF.MFUNC_ID, "MemberFuncId", "LF_MFUNC_ID"),
		(LF.BUILDINFO, "BuildInfo", "LF_BUILDINFO"), (LF.STRING_ID, "StringId", "LF_STRING_ID"), (LF.UDT_SRC_LINE, "UdtSourceLine", "LF_UDT_SRC_LINE"),
		(LF.BCLASS, "BaseClass", "LF_BCLASS"), (LF.VBCLASS, "VirtualBaseClass", "LF_VBCLASS"),
		(LF.IVBCLASS, "IndirectVirtualBaseClass", "LF_IVBCLASS"), (LF.INDEX, "ListContinuation", "LF_INDEX"), (LF.VFUNCTAB, "VFPtr", "LF_VFUNCTAB"),
		(LF.ENUMERATE, "Enumerator", "LF_ENUMERATE"), (LF.MEMBER, "DataMember", "LF_MEMBER"), (LF.STMEMBER, "StaticDataMember", "LF_STMEMBER"),
		(LF.METHOD, "OverloadedMethod", "LF_METHOD"), (LF.NESTTYPE, "NestedType", "LF_NESTTYPE"), (LF.ONEMETHOD, "OneMethod", "LF_ONEMETHOD"));

	MCStreamer mStreamer;
	TypeTable mTable;
	TypeRecordReader mReader;
	/// What the current record or member has so far, for its padding.
	int mLength;

	public this(MCStreamer streamer, TypeTable table)
	{
		mStreamer = streamer;
		mTable = table;
	}

	public void PrintAll()
	{
		for (int i < mTable.Count)
			Print(mTable[i], TypeIndex.cFirstNonSimple + (uint32)i);
	}

	static (StringView name, StringView leaf) GetLeaf(uint16 kind)
	{
		for (let entry in ref sLeaves)
		{
			if (entry.kind == kind)
				return (entry.name, entry.leaf);
		}
		Runtime.FatalError(scope $"unknown kind of a type record for CodeView: 0x{kind:X}");
	}

	/// The flags that are set, by name.
	static void AppendFlags(String comment, uint32 value, Span<Flag> flags)
	{
		let set = scope List<Flag>();
		for (let flag in flags)
		{
			if ((value & flag.value) == flag.value)
				set.Add(flag);
		}
		if (set.IsEmpty)
			return;
		set.Sort(scope (a, b) => a.name <=> b.name);
		comment.Append(" ( ");
		for (let flag in set)
		{
			if (@flag.Index != 0)
				comment.Append(" | ");
			comment.AppendF($"{flag.name} (0x{flag.value:X})");
		}
		comment.Append(" )");
	}

	void Emit(uint64 value, int size, StringView comment = default)
	{
		if (!comment.IsEmpty)
			mStreamer.AddComment(comment);
		mStreamer.EmitIntValueInHex(value, size);
		mLength += size;
	}

	void U8(StringView comment = default) => Emit(mReader.U8(), 1, comment);
	void U16(StringView comment = default) => Emit(mReader.U16(), 2, comment);
	/// Upstream treats these as if they had a sign.
	void U32(StringView comment) => Emit((uint64)(int64)(int32)mReader.U32(), 4, comment);

	void Index(StringView comment)
	{
		let index = mReader.Index();
		if (mStreamer.IsVerboseAsm)
		{
			// Not all records have a name.
			let name = index.IsNone ? "" : mTable.GetName(index);
			mStreamer.AddComment(name.IsEmpty ? comment : scope $"{comment}: {name}");
		}
		Emit(index.mIndex, 4);
	}

	void Unsigned(StringView comment)
	{
		let value = mReader.Unsigned();
		if (value < LF.NUMERIC)
		{
			Emit(value, 2, comment);
			return;
		}
		let isShort = value <= uint16.MaxValue, isLong = value <= uint32.MaxValue;
		Emit(isShort ? LF.USHORT : isLong ? LF.ULONG : LF.UQUADWORD, 2);
		Emit(value, isShort ? 2 : isLong ? 4 : 8, comment);
		// Upstream counts four bytes here.
		if (!isLong)
			mLength -= 4;
	}

	void Text(StringView comment)
	{
		let text = mReader.Text();
		mStreamer.AddComment(comment);
		mStreamer.EmitBytes(StringView(text.Ptr, text.Length + 1));
		mLength += text.Length + 1;
	}

	void Names(bool hasUniqueName)
	{
		Text("Name");
		if (hasUniqueName)
			Text("LinkageName");
	}

	void Pad()
	{
		for (int left = (4 - mLength % 4) % 4; left > 0; left--)
		{
			char8 pad = (char8)(LF.PAD0 + left);
			mStreamer.EmitBytes(StringView(&pad, 1));
		}
		mLength = 0;
	}

	/// The access and what kind of method it is.
	void Attributes(out uint16 attributes)
	{
		attributes = mReader.U16();
		let comment = scope $"Attrs: {sAccess[attributes & 3]}";
		let kind = (attributes >> 2) & 7;
		if (kind != 0)
			comment.AppendF($", {(kind < 7) ? sMethodKinds[kind] : ""}");
		if ((attributes & ~(uint16)0x1f) != 0)
		{
			comment.Append(", ");
			AppendFlags(comment, attributes, sMethodOptions);
		}
		Emit(attributes, 2, comment);
	}

	static bool IsIntroducingVirtual(uint16 attributes)
	{
		let kind = (attributes >> 2) & 7;
		return (kind == 4) || (kind == 6);
	}

	void ClassOptions(out uint16 options)
	{
		options = mReader.U16();
		let comment = scope String("Properties");
		AppendFlags(comment, options, sClassOptions);
		Emit(options, 2, comment);
	}

	void CallingConvention()
	{
		let convention = mReader.U8();
		Emit(convention, 1, scope $"CallingConvention: {sCallingConventions[convention]}");
		let options = mReader.U8();
		let comment = scope String("FunctionOptions");
		AppendFlags(comment, options, sFunctionOptions);
		Emit(options, 1, comment);
	}

	void Pointer()
	{
		Index("PointeeType");
		let attributes = mReader.U32();
		let mode = CVPointer.GetMode(attributes);
		let comment = scope $"Attrs: [ Type: {sPointerKinds[CVPointer.GetKind(attributes)]}, Mode: {sPointerModes[mode]}, SizeOf: {CVPointer.GetSize(attributes)}";
		void Option(uint32 option, StringView name)
		{
			if ((attributes & option) != 0)
				comment.AppendF($", {name}");
		}
		Option(CVPointer.cFlat32, "isFlat");
		Option(CVPointer.cConst, "isConst");
		Option(CVPointer.cVolatile, "isVolatile");
		Option(CVPointer.cUnaligned, "isUnaligned");
		Option(CVPointer.cRestrict, "isRestricted");
		Option(CVPointer.cLValueRefThis, "isThisPtr&");
		Option(CVPointer.cRValueRefThis, "isThisPtr&&");
		comment.Append(" ]");
		Emit(attributes, 4, comment);
		if ((mode != CVPointer.cToDataMember) && (mode != CVPointer.cToMemberFunction))
			return;
		Index("ClassType");
		let representation = mReader.U16();
		Emit(representation, 2, scope $"Representation: {sRepresentations[representation]}");
	}

	void Print(Span<uint8> record, uint32 index)
	{
		mReader = .(record);
		mLength = 0;
		let (name, leaf) = GetLeaf(mReader.mKind);
		mStreamer.EmitRawComment(scope $" {name} (0x{index:X})");
		Emit((uint64)(record.Length - 2), 2, "Record length");
		Emit(mReader.mKind, 2, scope $"Record kind: {leaf}");
		switch (mReader.mKind)
		{
		case LF.MODIFIER:
			Index("ModifiedType");
			let modifiers = mReader.U16();
			let comment = scope String("Modifiers");
			AppendFlags(comment, modifiers, sModifiers);
			Emit(modifiers, 2, comment);
		case LF.PROCEDURE:
			Index("ReturnType");
			CallingConvention();
			U16("NumParameters");
			Index("ArgListType");
		case LF.MFUNCTION:
			Index("ReturnType");
			Index("ClassType");
			Index("ThisType");
			CallingConvention();
			U16("NumParameters");
			Index("ArgListType");
			U32("ThisAdjustment");
		case LF.ARGLIST:
			let count = mReader.U32();
			Emit(count, 4, "NumArgs");
			for (uint32 i < count)
				Index("Argument");
		case LF.BUILDINFO:
			let count = mReader.U16();
			Emit(count, 2, "NumArgs");
			for (uint16 i < count)
				Index("Argument");
		case LF.POINTER: Pointer();
		case LF.ARRAY:
			Index("ElementType");
			Index("IndexType");
			Unsigned("SizeOf");
			Text("Name");
		case LF.CLASS, LF.STRUCTURE:
			U16("MemberCount");
			ClassOptions(let options);
			Index("FieldList");
			Index("DerivedFrom");
			Index("VShape");
			Unsigned("SizeOf");
			Names((options & 0x200) != 0);
		case LF.UNION:
			U16("MemberCount");
			ClassOptions(let options);
			Index("FieldList");
			Unsigned("SizeOf");
			Names((options & 0x200) != 0);
		case LF.ENUM:
			U16("NumEnumerators");
			ClassOptions(let options);
			Index("UnderlyingType");
			Index("FieldListType");
			Names((options & 0x200) != 0);
		case LF.BITFIELD:
			Index("Type");
			U8("BitSize");
			U8("BitOffset");
		case LF.VTSHAPE:
			let count = mReader.U16();
			Emit(count, 2, "VFEntryCount");
			// Upstream swaps the two slots of a byte when it reads the record, and so loses the last one of an odd number.
			for (int i = 0; i < count; i += 2)
			{
				let slots = mReader.U8();
				Emit((uint64)((i + 1 < count) ? ((slots & 0xf) << 4) | (slots >> 4) : (slots & 0xf) << 4), 1);
			}
		case LF.STRING_ID:
			Index("Id");
			Text("StringData");
		case LF.UDT_SRC_LINE:
			Index("UDT");
			Index("SourceFile");
			U32("LineNumber");
		case LF.FUNC_ID:
			Index("ParentScope");
			Index("FunctionType");
			Text("Name");
		case LF.MFUNC_ID:
			Index("ClassType");
			Index("FunctionType");
			Text("Name");
		case LF.METHODLIST:
			mStreamer.AddComment("Method");
			while (!mReader.IsAtEnd)
			{
				Attributes(let attributes);
				U16();
				Index("Type");
				if (IsIntroducingVirtual(attributes))
					U32("VFTableOffset");
			}
		case LF.FIELDLIST:
			while (!mReader.IsAtEnd)
				Member();
		default: Runtime.FatalError("unexpected kind of a type record for CodeView");
		}
		Pad();
	}

	void Member()
	{
		mLength = 0;
		let kind = mReader.U16();
		let (name, leaf) = GetLeaf(kind);
		Emit(kind, 2, scope $"Member kind: {name} ( {leaf} )");
		switch (kind)
		{
		case LF.BCLASS:
			Attributes(?);
			Index("BaseType");
			Unsigned("BaseOffset");
		case LF.VBCLASS, LF.IVBCLASS:
			Attributes(?);
			Index("BaseType");
			Index("VBPtrType");
			Unsigned("VBPtrOffset");
			Unsigned("VBTableIndex");
		case LF.ENUMERATE:
			Attributes(?);
			Unsigned("EnumValue");
			Text("Name");
		case LF.MEMBER:
			Attributes(?);
			Index("Type");
			Unsigned("FieldOffset");
			Text("Name");
		case LF.STMEMBER:
			Attributes(?);
			Index("Type");
			Text("Name");
		case LF.METHOD:
			U16("MethodCount");
			Index("MethodListIndex");
			Text("Name");
		case LF.ONEMETHOD:
			Attributes(let attributes);
			Index("Type");
			if (IsIntroducingVirtual(attributes))
				U32("VFTableOffset");
			Text("Name");
		case LF.NESTTYPE:
			U16("Padding");
			Index("Type");
			Text("Name");
		case LF.VFUNCTAB:
			U16("Padding");
			Index("Type");
		case LF.INDEX:
			U16("Padding");
			Index("ContinuationIndex");
		default: Runtime.FatalError("unexpected kind of a member for CodeView");
		}
		mReader.SkipPadding();
		Pad();
	}
}
