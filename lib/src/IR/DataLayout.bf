// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/DataLayout.h and llvm/lib/IR/DataLayout.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// Appends the layout that a target needs, which replaces that in a file.
delegate void TargetLayout(StringView triple, String layout);

/// Offsets of a struct's fields, in bytes.
class StructLayout
{
	public uint64 mSize;
	public uint64 mAlign;
	public bool mHasPadding;
	public List<uint64> mOffsets = new .() ~ delete _;

	/// The last field that starts at or before the offset.
	public int FieldContaining(uint64 offset)
	{
		int index = mOffsets.Count - 1;
		while ((index > 0) && (mOffsets[index] > offset))
			index--;
		return index;
	}
}

/// Sizes and alignments of types on the target. Alignments are in bytes; sizes of scalable vectors are per vscale.
class DataLayout
{
	struct Spec
	{
		public uint32 mBits;
		public uint64 mABI;
		public uint64 mPreferred;
	}

	public struct PointerSpec
	{
		public int mAddressSpace;
		public int mBits;
		public uint64 mABI;
		public uint64 mPreferred;
		public int mIndexBits;
		public bool mUnstable;
		public bool mExternalState;
	}

	public String mText = new .() ~ delete _;
	public bool mBigEndian;
	public int mAllocaAddressSpace;
	public int mProgramAddressSpace;
	public int mGlobalsAddressSpace;
	/// 0 when unspecified.
	public uint64 mStackAlign;
	public uint64 mFunctionPointerAlign;
	public bool mFunctionPointerAlignIsMultiple;
	/// The letter after m: in the layout string, or 0.
	public char8 mMangling;
	public List<int> mLegalIntWidths = new .() ~ delete _;
	List<Spec> mIntSpecs = new .() ~ delete _;
	List<Spec> mFloatSpecs = new .() ~ delete _;
	List<Spec> mVectorSpecs = new .() ~ delete _;
	/// Sorted by address space; the first is address space 0.
	List<PointerSpec> mPointerSpecs = new .() ~ delete _;
	uint64 mStructABI;
	uint64 mStructPreferred;
	Dictionary<IRType, StructLayout> mStructs = new .() ~ DeleteDictionaryAndValues!(_);

	public this()
	{
		Reset();
	}

	void Reset()
	{
		mText.Clear();
		mBigEndian = false;
		mAllocaAddressSpace = 0;
		mProgramAddressSpace = 0;
		mGlobalsAddressSpace = 0;
		mStackAlign = 0;
		mFunctionPointerAlign = 0;
		mFunctionPointerAlignIsMultiple = false;
		mMangling = 0;
		mLegalIntWidths.Clear();
		mIntSpecs.Clear();
		mFloatSpecs.Clear();
		mVectorSpecs.Clear();
		mPointerSpecs.Clear();
		for (let value in mStructs.Values)
			delete value;
		mStructs.Clear();
		mStructABI = 1;
		mStructPreferred = 8;
		SetSpec(mIntSpecs, 8, 1, 1);
		SetSpec(mIntSpecs, 16, 2, 2);
		SetSpec(mIntSpecs, 32, 4, 4);
		SetSpec(mIntSpecs, 64, 4, 8);
		SetSpec(mFloatSpecs, 16, 2, 2);
		SetSpec(mFloatSpecs, 32, 4, 4);
		SetSpec(mFloatSpecs, 64, 8, 8);
		SetSpec(mFloatSpecs, 128, 16, 16);
		SetSpec(mVectorSpecs, 64, 8, 8);
		SetSpec(mVectorSpecs, 128, 16, 16);
		mPointerSpecs.Add(.() { mBits = 64, mABI = 8, mPreferred = 8, mIndexBits = 64 });
	}

	static void SetSpec(List<Spec> specs, uint32 bits, uint64 abi, uint64 preferred)
	{
		int index = 0;
		while ((index < specs.Count) && (specs[index].mBits < bits))
			index++;
		Spec spec = .() { mBits = bits, mABI = abi, mPreferred = preferred };
		if ((index < specs.Count) && (specs[index].mBits == bits))
			specs[index] = spec;
		else
			specs.Insert(index, spec);
	}

	// Parsing. Each helper returns false after writing a message to error.

	static bool ParseNumber(StringView str, uint64 limit, String error, StringView what, out uint64 value)
	{
		value = 0;
		if (str.IsEmpty)
		{
			error.AppendF($"{what} component cannot be empty");
			return false;
		}
		for (let c in str.RawChars)
		{
			if ((c < '0') || (c > '9') || (value > limit))
			{
				value = limit;
				break;
			}
			value = value * 10 + (uint64)(c - '0');
		}
		return true;
	}

	static bool ParseSize(StringView str, String error, out uint32 bits, StringView what = "size")
	{
		bits = 0;
		if (!ParseNumber(str, 1 << 24, error, what, let value))
			return false;
		if ((value == 0) || (value >= 1 << 24))
		{
			error.AppendF($"{what} must be a non-zero 24-bit integer");
			return false;
		}
		bits = (uint32)value;
		return true;
	}

	static bool ParseAlign(StringView str, String error, StringView what, out uint64 bytes, bool allowZero = false)
	{
		bytes = 1;
		let name = scope $"{what} alignment";
		if (!ParseNumber(str, 1 << 16, error, name, let bits))
			return false;
		if (bits >= 1 << 16)
		{
			error.AppendF($"{name} must be a 16-bit integer");
			return false;
		}
		if (bits == 0)
		{
			if (allowZero)
				return true;
			error.AppendF($"{name} must be non-zero");
			return false;
		}
		if ((bits % 8 != 0) || !MathExtras.IsPowerOf2(bits / 8))
		{
			error.AppendF($"{name} must be a power of two times the byte width");
			return false;
		}
		bytes = bits / 8;
		return true;
	}

	static bool ParseAddressSpace(StringView str, String error, out int space)
	{
		space = 0;
		if (!ParseNumber(str, 1 << 24, error, "address space", let value))
			return false;
		if (value >= 1 << 24)
		{
			error.Append("address space must be a 24-bit integer");
			return false;
		}
		space = (int)value;
		return true;
	}

	static bool ParseAlignPair(Span<StringView> parts, String error, out uint64 abi, out uint64 preferred, bool allowZero = false)
	{
		preferred = 1;
		if (!ParseAlign(parts[0], error, "ABI", out abi, allowZero))
			return false;
		preferred = abi;
		if ((parts.Length > 1) && !ParseAlign(parts[1], error, "preferred", out preferred))
			return false;
		if (preferred < abi)
		{
			error.Append("preferred alignment cannot be less than the ABI alignment");
			return false;
		}
		return true;
	}

	static bool FormatError(String error, StringView format)
	{
		error.AppendF($"malformed specification, must be of the form \"{format}\"");
		return false;
	}

	/// Replaces the layout. On failure error describes the problem and the layout is left unspecified.
	public Result<void> Parse(StringView text, String error)
	{
		Reset();
		mText.Set(text);
		if (text.IsEmpty)
			return .Ok;
		for (let spec in text.Split('-'))
		{
			if (spec.IsEmpty)
			{
				error.Append("empty specification is not allowed");
				return .Err;
			}
			if (!ParseSpec(spec, error))
				return .Err;
		}
		return .Ok;
	}

	bool ParseSpec(StringView spec, String error)
	{
		let rest = spec.Substring(1);
		let parts = scope List<StringView>();
		for (let part in rest.Split(':'))
			parts.Add(part);
		if (parts.IsEmpty)
			parts.Add("");
		let c = spec[0];

		if (spec.StartsWith("ni"))
		{
			if (!spec.StartsWith("ni:"))
				return FormatError(error, "ni:<address space>[:<address space>]...");
			for (int i = 1; i < parts.Count; i++)
			{
				if (!ParseAddressSpace(parts[i], error, let space))
					return false;
				if (space == 0)
				{
					error.Append("address space 0 cannot be non-integral");
					return false;
				}
				var pointer = GetPointerSpec(space);
				pointer.mAddressSpace = space;
				pointer.mUnstable = true;
				SetPointerSpec(pointer);
			}
			return true;
		}

		switch (c)
		{
		case 'i', 'f', 'v':
			if ((parts.Count < 2) || (parts.Count > 3))
				return FormatError(error, scope $"{c}<size>:<abi>[:<pref>]");
			if (!ParseSize(parts[0], error, let bits))
				return false;
			if (!ParseAlign(parts[1], error, "ABI", let first))
				return false;
			if ((c == 'i') && (bits == 8) && (first != 1))
			{
				error.Append("i8 must be 8-bit aligned");
				return false;
			}
			if (!ParseAlignPair(((Span<StringView>)parts).Slice(1), error, let abi, let preferred))
				return false;
			SetSpec((c == 'i') ? mIntSpecs : (c == 'f') ? mFloatSpecs : mVectorSpecs, bits, abi, preferred);
			return true;
		case 'a':
			if ((parts.Count < 2) || (parts.Count > 3))
				return FormatError(error, "a:<abi>[:<pref>]");
			for (let digit in parts[0].RawChars)
			{
				if (digit != '0')
				{
					error.Append("size must be zero");
					return false;
				}
			}
			return ParseAlignPair(((Span<StringView>)parts).Slice(1), error, out mStructABI, out mStructPreferred, true);
		case 'p':
			if ((parts.Count < 3) || (parts.Count > 5))
				return FormatError(error, "p[<n>]:<size>:<abi>[:<pref>[:<idx>]]");
			PointerSpec pointer = default;
			var name = parts[0];
			while (!name.IsEmpty && ((name[0] == 'e') || (name[0] == 'u')))
			{
				if (name[0] == 'e')
					pointer.mExternalState = true;
				else
					pointer.mUnstable = true;
				name.RemoveFromStart(1);
			}
			if (!name.IsEmpty)
			{
				if (name[0].IsLetter)
				{
					error.AppendF($"'{name[0]}' is not a valid pointer specification flag");
					return false;
				}
				if (name.Contains('('))
				{
					error.Append("named address spaces are not supported yet");
					return false;
				}
				if (!ParseAddressSpace(name, error, out pointer.mAddressSpace))
					return false;
			}
			if ((pointer.mAddressSpace == 0) && (pointer.mExternalState || pointer.mUnstable))
			{
				error.Append("address space 0 cannot be unstable or have external state");
				return false;
			}
			if (!ParseSize(parts[1], error, let bits, "pointer size"))
				return false;
			let aligns = ((Span<StringView>)parts).Slice(2, Math.Min(parts.Count - 2, 2));
			if (!ParseAlignPair(aligns, error, out pointer.mABI, out pointer.mPreferred))
				return false;
			var indexBits = bits;
			if ((parts.Count > 4) && !ParseSize(parts[4], error, out indexBits, "index size"))
				return false;
			if (indexBits > bits)
			{
				error.Append("index size cannot be larger than the pointer size");
				return false;
			}
			pointer.mBits = bits;
			pointer.mIndexBits = indexBits;
			SetPointerSpec(pointer);
			return true;
		case 's':
			return true;
		case 'e', 'E':
			if (!rest.IsEmpty)
			{
				error.Append("malformed specification, must be just 'e' or 'E'");
				return false;
			}
			mBigEndian = c == 'E';
			return true;
		case 'n':
			for (let part in parts)
			{
				if (!ParseSize(part, error, let bits))
					return false;
				mLegalIntWidths.Add(bits);
			}
			return true;
		case 'S':
			if (rest.IsEmpty)
				return FormatError(error, "S<size>");
			return ParseAlign(rest, error, "stack natural", out mStackAlign);
		case 'F':
			if (rest.IsEmpty)
				return FormatError(error, "F<type><abi>");
			if ((rest[0] != 'i') && (rest[0] != 'n'))
			{
				error.AppendF($"unknown function pointer alignment type '{rest[0]}'");
				return false;
			}
			mFunctionPointerAlignIsMultiple = rest[0] == 'n';
			return ParseAlign(rest.Substring(1), error, "ABI", out mFunctionPointerAlign);
		case 'P', 'A', 'G':
			if (rest.IsEmpty)
				return FormatError(error, scope $"{c}<address space>");
			if (!ParseAddressSpace(rest, error, let space))
				return false;
			if (c == 'P')
				mProgramAddressSpace = space;
			else if (c == 'A')
				mAllocaAddressSpace = space;
			else
				mGlobalsAddressSpace = space;
			return true;
		case 'm':
			if (!rest.StartsWith(':') || (rest.Length < 2))
				return FormatError(error, "m:<mangling>");
			if ((rest.Length > 2) || !StringView("elomwxa").Contains(rest[1]))
			{
				error.Append("unknown mangling mode");
				return false;
			}
			mMangling = rest[1];
			return true;
		default:
			error.AppendF($"unknown specifier '{c}'");
			return false;
		}
	}

	void SetPointerSpec(PointerSpec spec)
	{
		int index = 0;
		while ((index < mPointerSpecs.Count) && (mPointerSpecs[index].mAddressSpace < spec.mAddressSpace))
			index++;
		if ((index < mPointerSpecs.Count) && (mPointerSpecs[index].mAddressSpace == spec.mAddressSpace))
			mPointerSpecs[index] = spec;
		else
			mPointerSpecs.Insert(index, spec);
	}

	public PointerSpec GetPointerSpec(int addressSpace)
	{
		for (let spec in mPointerSpecs)
		{
			if (spec.mAddressSpace == addressSpace)
				return spec;
		}
		return mPointerSpecs[0];
	}

	// Queries

	public int PointerBits(int addressSpace = 0) => GetPointerSpec(addressSpace).mBits;
	/// Width of the integers used for address arithmetic.
	public int IndexBits(int addressSpace = 0) => GetPointerSpec(addressSpace).mIndexBits;
	/// The first legal integer type that holds a width, or null.
	public IRType GetSmallestLegalIntType(Context context, int width)
	{
		for (let legal in mLegalIntWidths)
		{
			if (width <= legal)
				return context.GetInt(legal);
		}
		return null;
	}

	public bool IsLegalInteger(int width) => mLegalIntWidths.Contains(width);
	public bool HasUnstablePointers(int addressSpace) => GetPointerSpec(addressSpace).mUnstable;

	/// The integer (or vector of integers) as wide as the pointer type.
	public IRType GetIntPtrType(IRType pointer) => pointer.WithScalarType(pointer.mContext.GetInt(PointerBits(pointer.AddressSpace)));
	public IRType GetIndexType(IRType pointer) => pointer.WithScalarType(pointer.mContext.GetInt(IndexBits(pointer.AddressSpace)));

	public uint64 SizeInBits(IRType type)
	{
		switch (type.mKind)
		{
		case .Label: return (uint64)PointerBits();
		case .Pointer: return (uint64)PointerBits(type.AddressSpace);
		case .Array: return type.NumElements * AllocSize(type.ElementType) * 8;
		case .Struct: return GetStructLayout(type).mSize * 8;
		case .FixedVector, .ScalableVector: return type.NumElements * SizeInBits(type.ElementType);
		case .X86AMX: return 8192;
		case .TargetExt: return SizeInBits(type.LayoutType);
		default: return (uint64)type.PrimitiveSizeInBits;
		}
	}

	/// Bytes written when the type is stored.
	public uint64 StoreSize(IRType type) => (SizeInBits(type) + 7) / 8;
	/// Distance between consecutive objects of the type.
	public uint64 AllocSize(IRType type) => MathExtras.AlignTo(StoreSize(type), ABIAlign(type));
	public uint64 ABIAlign(IRType type) => GetAlign(type, true);
	public uint64 PreferredAlign(IRType type) => GetAlign(type, false);

	static uint64 PowerOf2Ceil(uint64 value)
	{
		uint64 result = 1;
		while (result < value)
			result <<= 1;
		return result;
	}

	uint64 GetAlign(IRType type, bool abi)
	{
		switch (type.mKind)
		{
		case .Label:
			return abi ? mPointerSpecs[0].mABI : mPointerSpecs[0].mPreferred;
		case .Pointer:
			let spec = GetPointerSpec(type.AddressSpace);
			return abi ? spec.mABI : spec.mPreferred;
		case .Array:
			return GetAlign(type.ElementType, abi);
		case .Struct:
			if (type.mPacked && abi)
				return 1;
			return Math.Max(abi ? mStructABI : mStructPreferred, GetStructLayout(type).mAlign);
		case .Integer:
			for (let spec in mIntSpecs)
			{
				if (spec.mBits >= (uint32)type.BitWidth)
					return abi ? spec.mABI : spec.mPreferred;
			}
			return abi ? mIntSpecs.Back.mABI : mIntSpecs.Back.mPreferred;
		case .Half, .BFloat, .Float, .Double, .X86FP80, .FP128, .PPCFP128:
			let bits = (uint64)type.PrimitiveSizeInBits;
			for (let spec in mFloatSpecs)
			{
				if (spec.mBits == bits)
					return abi ? spec.mABI : spec.mPreferred;
			}
			return PowerOf2Ceil(bits / 8);
		case .FixedVector, .ScalableVector:
			let bits = SizeInBits(type);
			for (let spec in mVectorSpecs)
			{
				if (spec.mBits == bits)
					return abi ? spec.mABI : spec.mPreferred;
			}
			return PowerOf2Ceil(StoreSize(type));
		case .X86AMX:
			return 64;
		case .TargetExt:
			return GetAlign(type.LayoutType, abi);
		default:
			Runtime.FatalError("alignment of an unsized type");
		}
	}

	public StructLayout GetStructLayout(IRType type)
	{
		Debug.Assert(type.IsStruct && !type.mOpaque);
		if (mStructs.TryGetValue(type, let found))
			return found;
		let layout = new StructLayout();
		uint64 offset = 0;
		uint64 align = 1;
		for (let field in type.mContained)
		{
			let fieldAlign = type.mPacked ? 1 : ABIAlign(field);
			if (offset % fieldAlign != 0)
			{
				layout.mHasPadding = true;
				offset = MathExtras.AlignTo(offset, fieldAlign);
			}
			align = Math.Max(align, fieldAlign);
			layout.mOffsets.Add(offset);
			offset += AllocSize(field);
		}
		if (offset % align != 0)
		{
			layout.mHasPadding = true;
			offset = MathExtras.AlignTo(offset, align);
		}
		layout.mSize = offset;
		layout.mAlign = align;
		mStructs[type] = layout;
		return layout;
	}
}
