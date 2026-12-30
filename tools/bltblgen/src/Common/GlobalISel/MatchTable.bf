// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/GlobalISelMatchTable.h and GlobalISelMatchTable.cpp
using System;
using System.Collections;

namespace bltblgen;

/// A low-level type as the selector sees it.
struct LLTCodeGen
{
	/// In the order in which types are sorted.
	public enum Kind : uint8
	{
		Invalid,
		Pointer,
		Scalar,
		Vector
	}

	public Kind mKind;
	public bool mIsScalable;
	/// The number of elements of a vector.
	public int32 mCount;
	public int32 mAddressSpace;
	/// The bits of a pointer, a scalar or an element.
	public int32 mSize;

	public this()
	{
		this = default;
	}

	public static Self Scalar(int size)
	{
		Self type = .();
		type.mKind = .Scalar;
		type.mSize = (.)size;
		return type;
	}

	public static Self Pointer(int addressSpace, int size)
	{
		Self type = .();
		type.mKind = .Pointer;
		type.mAddressSpace = (.)addressSpace;
		type.mSize = (.)size;
		return type;
	}

	public static Self Vector(int count, bool isScalable, int size)
	{
		Self type = .();
		type.mKind = .Vector;
		type.mCount = (.)count;
		type.mIsScalable = isScalable;
		type.mSize = (.)size;
		return type;
	}

	/// The type for a value type, or an invalid one for those like iPTR that have none.
	public static Self FromValueType(ValueTypes types, int number)
	{
		let count = types.GetElementCount(number);
		let isScalable = types.mScalableVectors[number];
		if (types.mVectors[number] && (isScalable || (count != 1)))
			return Vector(count, isScalable, types.GetScalarSize(number));
		return (types.mIntegers[number] || types.mFloats[number]) ? Scalar(types.GetSize(number)) : .();
	}

	public bool IsValid => mKind != .Invalid;

	/// The bits of the whole type without the factor of a scalable one.
	public int TotalSize => (mKind == .Vector) ? (int)mCount * mSize : mSize;

	public static int operator<=>(Self a, Self b)
	{
		if (a.mKind != b.mKind)
			return a.mKind.Underlying <=> b.mKind.Underlying;
		if (a.mAddressSpace != b.mAddressSpace)
			return a.mAddressSpace <=> b.mAddressSpace;
		if (a.mIsScalable != b.mIsScalable)
			return a.mIsScalable ? 1 : -1;
		return (a.mCount != b.mCount) ? (a.mCount <=> b.mCount) : (a.mSize <=> b.mSize);
	}

	/// Appends the name of the enumerator for the type.
	public void AppendEnumerator(String strBuffer)
	{
		switch (mKind)
		{
		case .Invalid: Runtime.FatalError("Unhandled LLT");
		case .Scalar: strBuffer.AppendF($"GILLT_s{mSize}");
		case .Vector: strBuffer.AppendF($"GILLT_{mIsScalable ? "nxv" : "v"}{mCount}s{mSize}");
		case .Pointer:
			strBuffer.AppendF($"GILLT_p{mAddressSpace}");
			if (mSize > 0)
				strBuffer.AppendF($"s{mSize}");
		}
	}

	/// Appends a C++ expression for the type.
	public void AppendConstructor(String strBuffer)
	{
		switch (mKind)
		{
		case .Invalid: Runtime.FatalError("Unhandled LLT");
		case .Scalar: strBuffer.AppendF($"LLT::scalar({mSize})");
		case .Vector: strBuffer.AppendF($"LLT::vector(ElementCount::get{mIsScalable ? "Scalable" : "Fixed"}({mCount}), {mSize})");
		case .Pointer: strBuffer.AppendF($"LLT::pointer({mAddressSpace}, {mSize})");
		}
	}
}

/// A type, or a negative number for the type of an operand that is only known when the instruction is matched.
struct LLTCodeGenOrTempType : this(LLTCodeGen mType, int mTemporary)
{
	public this(LLTCodeGen type) : this(type, 0)
	{
	}

	public this(int temporary) : this(.(), temporary)
	{
	}

	public bool IsTemporary => mTemporary < 0;
}

/// The types that a table uses, in order. Their positions are the numbers in the table.
class KnownTypes
{
	public List<LLTCodeGen> mTypes = new .() ~ delete _;

	/// The position of a type, or the complement of where it should be.
	int Find(LLTCodeGen type)
	{
		int low = 0, high = mTypes.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			let order = mTypes[middle] <=> type;
			if (order == 0)
				return middle;
			if (order < 0)
				low = middle + 1;
			else
				high = middle;
		}
		return ~low;
	}

	public void Add(LLTCodeGen type)
	{
		let position = Find(type);
		if (position < 0)
			mTypes.Insert(~position, type);
	}

	public int GetNumber(LLTCodeGen type) => Find(type);
}

/// The byte code that the selector interprets, with comments.
class MatchTable
{
	public enum Flags : uint8
	{
		None = 0,
		Comment = 1,
		Comma = 2,
		LineBreak = 4,
		/// The position of the label is told, too.
		Label = 8,
		/// The value is the position of the label.
		JumpTarget = 0x10,
		/// The lines from this on stand further to the right.
		Indent = 0x20,
		/// The lines after this stand further to the left.
		Outdent = 0x40,
		/// The text stands for all bytes already.
		PreEncoded = 0x80
	}

	/// A value, comment, or line break.
	struct Item : this(Flags mFlags, uint8 mSize, int32 mLabel, int32 mStart, int32 mLength);

	const String cEncode = "GIMT_Encode";

	List<Item> mItems = new .() ~ delete _;
	/// The texts of all items.
	String mText = new .() ~ delete _;
	/// The position of each label, or -1.
	List<int32> mLabels = new .() ~ delete _;
	int mSize;
	/// Whether the table tells which rules are used.
	public readonly bool mHasCoverage;
	public readonly bool mIsCombiner;

	public this(bool hasCoverage, bool isCombiner)
	{
		mHasCoverage = hasCoverage;
		mIsCombiner = isCombiner;
	}

	Self Add(Flags flags, int size, StringView text, int label = -1)
	{
		mItems.Add(.(flags, (.)size, (.)label, (.)mText.Length, (.)text.Length));
		mText.Append(text);
		mSize += size;
		return this;
	}

	/// Ends a line.
	public void End() => Add(.LineBreak, 0, "");

	public Self Comment(StringView text) => Add(.Comment, 0, text);

	/// Adds an instruction of the byte code and changes the indentation.
	public Self Opcode(StringView name, int indent = 0) => Add(.Comma | ((indent > 0) ? .Indent : (indent < 0) ? .Outdent : .None), 1, name);

	/// Adds a value that C++ knows by a name.
	public Self Named(int size, StringView name) => Add(.Comma, size, name);
	public Self Named(int size, StringView nameSpace, StringView name) => Named(size, scope $"{nameSpace}::{name}");

	/// Adds an integer of a fixed size.
	public Self Integer(int size, int64 value)
	{
		var number = (uint64)value;
		if (size < 8)
			number &= ((uint64)1 << (size * 8)) - 1;
		return Add(.Comma, size, scope $"{number}{(number > (uint64)int64.MaxValue) ? "u" : ""}");
	}

	/// Adds an integer whose size depends on its value.
	public Self Number(int value)
	{
		var rest = (uint64)value;
		if (rest < 0x80)
			return Add(.Comma, 1, scope $"{rest}");
		let text = scope $"/* {rest}(*/";
		int size = 0;
		while (true)
		{
			let part = (uint8)(rest & 0x7F);
			rest >>= 7;
			text.AppendF($"{(size > 0) ? ", " : ""}0x{(uint8)((rest != 0) ? part | 0x80 : part):X2}");
			size++;
			if (rest == 0)
				break;
		}
		text.Append("/*)*/");
		return Add(.Comma | .PreEncoded, size, text);
	}

	/// Adds a number with the name of what it means.
	public Self Field(StringView name, int value)
	{
		Comment(name);
		return Number(value);
	}

	public Self Type(LLTCodeGenOrTempType type) => type.IsTemporary ? Integer(1, type.mTemporary) : Named(1, type.mType.AppendEnumerator(.. scope .()));

	public int AllocateLabel()
	{
		mLabels.Add(-1);
		return mLabels.Count - 1;
	}

	/// Puts a label here.
	public void Label(int label)
	{
		mLabels[label] = (.)mSize;
		Add(.Label | .Comment | .LineBreak, 0, scope $"Label {label}", label);
	}

	/// Adds the position of a label.
	public Self JumpTarget(int label) => Add(.JumpTarget | .Comment | .Comma, 4, scope $"Label {label}", label);

	void EmitItem(String os, Item item, bool isLineBreakNext)
	{
		let flags = item.mFlags;
		let isComment = flags.HasFlag(.Comment);
		let isJump = flags.HasFlag(.JumpTarget);
		let endsLine = isLineBreakNext || flags.HasFlag(.LineBreak);
		let isLineComment = endsLine && !isJump && !flags.HasFlag(.Comma);
		let text = StringView(mText, item.mStart, item.mLength);
		if (isComment)
			os.Append(isLineComment ? "// " : "/*");
		if ((item.mSize > 1) && !isComment && !flags.HasFlag(.PreEncoded))
			os.AppendF($"{cEncode}{item.mSize}({text})");
		else
			os.Append(text);
		if (flags.HasFlag(.Label))
			os.AppendF($": @{mLabels[item.mLabel]}");
		if (isComment && !isLineComment)
			os.Append("*/");
		if (isJump)
			os.AppendF($" {cEncode}{item.mSize}({mLabels[item.mLabel]})");
		if (flags.HasFlag(.Comma))
			os.Append(endsLine ? "," : ", ");
		if (flags.HasFlag(.LineBreak))
			os.Append('\n');
	}

	/// Appends the declaration of the table.
	public void EmitDeclaration(String os)
	{
		os.Append("  constexpr static uint8_t MatchTable0[] = {\n");
		let width = (scope $"{mSize}").Length;
		int position = 0, indentation = 0;
		void BeginLine()
		{
			let number = scope $"{position}";
			os.Append("     /* ");
			os.Append(' ', width - number.Length);
			os.AppendF($"{number} */ ");
			os.Append(' ', indentation);
		}
		BeginLine();
		for (int i < mItems.Count)
		{
			let item = mItems[i];
			if (item.mFlags.HasFlag(.Indent))
				indentation += 2;
			EmitItem(os, item, (i + 1 < mItems.Count) && (mItems[i + 1].mFlags == .LineBreak));
			// The position is that of the item even if it is the last one of its line.
			if (item.mFlags.HasFlag(.LineBreak))
				BeginLine();
			if (item.mFlags.HasFlag(.Outdent))
				indentation -= 2;
			position += item.mSize;
		}
		os.AppendF($"}}; // Size: {mSize} bytes\n");
	}

	/// Appends macros that write values of several bytes.
	public static void EmitMacros(String os)
	{
		os.Append("""
			#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
			#define GIMT_Encode2(Val) uint8_t(Val), uint8_t((Val) >> 8)
			#define GIMT_Encode4(Val) uint8_t(Val), uint8_t((Val) >> 8), uint8_t((Val) >> 16), uint8_t((Val) >> 24)
			#define GIMT_Encode8(Val) uint8_t(Val), uint8_t((Val) >> 8), uint8_t((Val) >> 16), uint8_t((Val) >> 24),  uint8_t(uint64_t(Val) >> 32), uint8_t(uint64_t(Val) >> 40), uint8_t(uint64_t(Val) >> 48), uint8_t(uint64_t(Val) >> 56)
			#else
			#define GIMT_Encode2(Val) uint8_t((Val) >> 8), uint8_t(Val)
			#define GIMT_Encode4(Val) uint8_t((Val) >> 24), uint8_t((Val) >> 16), uint8_t((Val) >> 8), uint8_t(Val)
			#define GIMT_Encode8(Val) uint8_t(uint64_t(Val) >> 56), uint8_t(uint64_t(Val) >> 48), uint8_t(uint64_t(Val) >> 40), uint8_t(uint64_t(Val) >> 32),  uint8_t((Val) >> 24), uint8_t((Val) >> 16), uint8_t((Val) >> 8), uint8_t(Val)
			#endif

			""");
	}

	public static void EmitMacrosEnd(String os) => os.Append("#undef GIMT_Encode2\n#undef GIMT_Encode4\n#undef GIMT_Encode8\n");
}
