// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/Attributes.h and llvm/lib/IR/Attributes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// One attribute. Which payload fields matter depends on the kind.
class IRAttribute
{
	public AttrKind mKind;
	/// Key and value of a string attribute.
	public String mKey ~ delete _;
	public String mString ~ delete _;
	/// Integer payload. Alignments are in bytes; compound kinds use the encodings documented on their helpers.
	public uint64 mInt;
	public IRType mType;
	/// Lower and upper bounds in turn, for range and initializes.
	public List<APInt> mBounds ~ delete _;

	public int VScaleRangeMin => (int)(mInt >> 32);
	/// Null when unbounded.
	public int? VScaleRangeMax => ((uint32)mInt == cAbsent) ? null : (int)(uint32)mInt;

	public this(AttrKind kind, uint64 value = 0, IRType type = null)
	{
		mKind = kind;
		mInt = value;
		mType = type;
	}

	public static IRAttribute MakeRange(IRType type, ConstantRange range) =>
		new .(.Range, 0, type) { mBounds = new .()..Add(range.Lower)..Add(range.Upper) };

	public this(StringView key, StringView value)
	{
		mKind = .String;
		mKey = new .(key);
		mString = new .(value);
	}

	/// allocsize and vscale_range hold two numbers. A missing second number is cAbsent.
	public const uint32 cAbsent = 0xFFFFFFFF;
	public static uint64 PackPair(uint32 first, uint32 second) => ((uint64)first << 32) | second;

	/// Two bits (read = 1, write = 2) per location, starting with argmem.
	public const StringView[6] cMemoryLocations = .("argmem", "inaccessiblemem", "errnomem", "", "target_mem0", "target_mem1");
	public const int cOtherMemory = 3;
	static StringView AccessName(uint64 access) => (access == 0) ? "none" : (access == 1) ? "read" : (access == 2) ? "write" : "readwrite";
	public static uint64 MemoryAccess(uint64 effects, int location) => (effects >> (location * 2)) & 3;
	public static uint64 UniformMemory(uint64 access)
	{
		uint64 effects = 0;
		for (int i < cMemoryLocations.Count)
			effects |= access << (i * 2);
		return effects;
	}

	/// captures: "other" components in bits 0-3, "ret" components in bits 4-7.
	public const uint64 cCaptureAddressIsNull = 1, cCaptureAddress = 3, cCaptureReadProvenance = 4, cCaptureProvenance = 12;

	/// nofpclass names, each with the class bits it covers, largest groups first as in printing.
	public const (StringView, uint32)[?] cFPClasses = .(
		("all", 0x3FF), ("nan", 0x3), ("snan", 0x1), ("qnan", 0x2), ("inf", 0x204), ("ninf", 0x4), ("pinf", 0x200),
		("zero", 0x60), ("nzero", 0x20), ("pzero", 0x40), ("sub", 0x90), ("nsub", 0x10), ("psub", 0x80),
		("norm", 0x108), ("nnorm", 0x8), ("pnorm", 0x100));

	public const StringView[6] cAllocKinds = .("alloc", "realloc", "free", "uninitialized", "zeroed", "aligned");

	static void AppendCaptures(String strBuffer, uint64 components)
	{
		if (components == 0)
		{
			strBuffer.Append("none");
			return;
		}
		int start = strBuffer.Length;
		void Item(StringView name)
		{
			if (strBuffer.Length > start)
				strBuffer.Append(", ");
			strBuffer.Append(name);
		}
		if ((components & cCaptureAddressIsNull) != 0)
			Item(((components & cCaptureAddress) == cCaptureAddress) ? "address" : "address_is_null");
		if ((components & cCaptureReadProvenance) != 0)
			Item(((components & cCaptureProvenance) == cCaptureProvenance) ? "provenance" : "read_provenance");
	}

	public void Print(String strBuffer, bool inGroup, TypePrinter types)
	{
		if (mKind == .String)
		{
			strBuffer.AppendF($"\"{mKey}\"");
			if (!mString.IsEmpty)
			{
				strBuffer.Append("=\"");
				StringExtras.AppendEscaped(strBuffer, mString);
				strBuffer.Append('"');
			}
			return;
		}
		strBuffer.Append(mKind.Name);
		if (mKind.IsFlag)
			return;
		if (mKind.IsTypeAttr)
		{
			if (mType != null)
			{
				strBuffer.Append('(');
				types.Print(mType, strBuffer);
				strBuffer.Append(')');
			}
			return;
		}
		switch (mKind)
		{
		case .Alignment:
			strBuffer.AppendF(inGroup ? "={}" : " {}", mInt);
		case .StackAlignment, .Dereferenceable, .DereferenceableOrNull:
			strBuffer.AppendF(inGroup ? "={}" : "({})", mInt);
		case .AllocSize:
			strBuffer.AppendF($"({mInt >> 32}");
			if ((uint32)mInt != cAbsent)
				strBuffer.AppendF($",{(uint32)mInt}");
			strBuffer.Append(')');
		case .VScaleRange:
			strBuffer.AppendF($"({mInt >> 32},{((uint32)mInt == cAbsent) ? 0 : (uint32)mInt})");
		case .UWTable:
			if (mInt == 1)
				strBuffer.Append("(sync)");
		case .AllocKind:
			strBuffer.Append("(\"");
			bool first = true;
			for (int i < cAllocKinds.Count)
			{
				if ((mInt & ((uint64)1 << i)) == 0)
					continue;
				if (!first)
					strBuffer.Append(',');
				first = false;
				strBuffer.Append(cAllocKinds[i]);
			}
			strBuffer.Append("\")");
		case .Memory:
			strBuffer.Append('(');
			let other = MemoryAccess(mInt, cOtherMemory);
			bool first = true;
			if ((other != 0) || (mInt == 0))
			{
				strBuffer.Append(AccessName(other));
				first = false;
			}
			for (int i < cMemoryLocations.Count)
			{
				let access = MemoryAccess(mInt, i);
				if (access == other)
					continue;
				if (!first)
					strBuffer.Append(", ");
				first = false;
				strBuffer.AppendF($"{cMemoryLocations[i]}: {AccessName(access)}");
			}
			strBuffer.Append(')');
		case .Captures:
			let other = mInt & 15;
			let ret = mInt >> 4;
			strBuffer.Append('(');
			if ((other != 0) || (ret == other))
				AppendCaptures(strBuffer, other);
			if (ret != other)
			{
				if (other != 0)
					strBuffer.Append(", ");
				strBuffer.Append("ret: ");
				AppendCaptures(strBuffer, ret);
			}
			strBuffer.Append(')');
		case .NoFPClass:
			strBuffer.Append('(');
			uint32 left = (uint32)mInt;
			bool first = true;
			for (let (name, bits) in cFPClasses)
			{
				if ((left & bits) != bits)
					continue;
				left &= ~bits;
				if (!first)
					strBuffer.Append(' ');
				first = false;
				strBuffer.Append(name);
			}
			strBuffer.Append(')');
		case .Range:
			strBuffer.AppendF($"(i{mBounds[0].Width} {mBounds[0]}, {mBounds[1]})");
		case .Initializes:
			strBuffer.Append('(');
			for (int i = 0; i < mBounds.Count; i += 2)
				strBuffer.AppendF($"{(i > 0) ? ", " : ""}({mBounds[i]}, {mBounds[i + 1]})");
			strBuffer.Append(')');
		default:
			strBuffer.AppendF($"({mInt})");
		}
	}

	public static int Compare(IRAttribute a, IRAttribute b)
	{
		if ((a.mKind != .String) || (b.mKind != .String))
			return (int)a.mKind <=> (int)b.mKind;
		return String.Compare(a.mKey, b.mKey, false);
	}
}

/// An immutable set of attributes, uniqued by its Context. An empty set is always represented by null.
class AttributeSet
{
	public List<IRAttribute> mAttrs ~ DeleteContainerAndItems!(_);

	public this(List<IRAttribute> attrs)
	{
		mAttrs = attrs;
	}

	public IRAttribute Get(AttrKind kind)
	{
		for (let attr in mAttrs)
		{
			if (attr.mKind == kind)
				return attr;
		}
		return null;
	}

	public IRAttribute Get(StringView key)
	{
		for (let attr in mAttrs)
		{
			if ((attr.mKind == .String) && (attr.mKey == key))
				return attr;
		}
		return null;
	}

	public void Print(String strBuffer, bool inGroup, TypePrinter types)
	{
		for (let attr in mAttrs)
		{
			if (@attr.Index > 0)
				strBuffer.Append(' ');
			attr.Print(strBuffer, inGroup, types);
		}
	}
}

/// Collects attributes before they are uniqued. A later attribute of the same kind or key wins.
class AttrBuilder
{
	public List<IRAttribute> mAttrs = new .() ~ DeleteContainerAndItems!(_);

	public bool IsEmpty => mAttrs.IsEmpty;

	/// Takes ownership of attr.
	public void Add(IRAttribute attr)
	{
		for (let existing in mAttrs)
		{
			if (IRAttribute.Compare(existing, attr) == 0)
			{
				delete existing;
				mAttrs[@existing.Index] = attr;
				return;
			}
		}
		mAttrs.Add(attr);
	}

	public void AddCopy(IRAttribute attr)
	{
		let copy = new IRAttribute(attr.mKind, attr.mInt, attr.mType);
		if (attr.mKey != null)
		{
			copy.mKey = new .(attr.mKey);
			copy.mString = new .(attr.mString);
		}
		if (attr.mBounds != null)
			copy.mBounds = new .()..AddRange(attr.mBounds);
		Add(copy);
	}

	public void AddAll(AttributeSet set)
	{
		if (set == null)
			return;
		for (let attr in set.mAttrs)
			AddCopy(attr);
	}

	public void AddAll(AttrBuilder other)
	{
		for (let attr in other.mAttrs)
			AddCopy(attr);
	}

	public IRAttribute Get(AttrKind kind)
	{
		for (let attr in mAttrs)
		{
			if (attr.mKind == kind)
				return attr;
		}
		return null;
	}

	public IRAttribute Get(StringView key)
	{
		for (let attr in mAttrs)
		{
			if ((attr.mKind == .String) && (attr.mKey == key))
				return attr;
		}
		return null;
	}

	public void Remove(StringView key)
	{
		let attr = Get(key);
		if (attr == null)
			return;
		mAttrs.Remove(attr);
		delete attr;
	}

	public void Remove(AttrKind kind)
	{
		for (let attr in mAttrs)
		{
			if (attr.mKind == kind)
			{
				delete attr;
				@attr.Remove();
				return;
			}
		}
	}

	/// Empties the builder.
	public AttributeSet Build(Context context)
	{
		if (mAttrs.IsEmpty)
			return null;
		mAttrs.Sort(scope => IRAttribute.Compare);
		let result = context.UniqueAttributes(mAttrs);
		mAttrs.Clear();
		return result;
	}
}

/// The attributes of a function or call. Null sets are empty.
class AttributeList
{
	public AttributeSet mFn;
	public AttributeSet mRet;
	public List<AttributeSet> mParams = new .() ~ delete _;

	public AttributeSet GetParam(int index) => (index < mParams.Count) ? mParams[index] : null;

	public void SetParam(int index, AttributeSet set)
	{
		while (mParams.Count <= index)
			mParams.Add(null);
		mParams[index] = set;
	}

	public bool HasFn(AttrKind kind) => (mFn != null) && (mFn.Get(kind) != null);
	public bool HasRet(AttrKind kind) => (mRet != null) && (mRet.Get(kind) != null);
	public bool HasParam(int index, AttrKind kind) => (GetParam(index) != null) && (GetParam(index).Get(kind) != null);

	public void CopyFrom(AttributeList other)
	{
		mFn = other.mFn;
		mRet = other.mRet;
		mParams.Clear();
		mParams.AddRange(other.mParams);
	}
}
