// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the types in llvm/lib/TableGen/Record.cpp
using System;
using System.Collections;

namespace BeefLLVM.TableGen;

enum RecTyKind
{
	Bit,
	Bits,
	Int,
	String,
	List,
	Dag,
	Record
}

/// The type of a TableGen value. Types are unique in a RecordKeeper, so they compare by reference.
class RecTy
{
	public RecTyKind mKind;
	public RecordKeeper mRecords;
	ListRecTy mListTy;

	public this(RecTyKind kind, RecordKeeper records)
	{
		mKind = kind;
		mRecords = records;
	}

	/// The type of a list of values of this type.
	public ListRecTy ListTy => mListTy ?? (mListTy = new:(mRecords.mAlloc) ListRecTy(this));

	/// Whether a value of this type can be converted to the type to.
	public virtual bool IsConvertibleTo(RecTy to)
	{
		switch (mKind)
		{
		case .Bit:
			return (to.mKind == .Bit) || (to.mKind == .Int) || ((to.mKind == .Bits) && (((BitsRecTy)to).mSize == 1));
		case .Int:
			return (to.mKind == .Bit) || (to.mKind == .Bits) || (to.mKind == .Int);
		default:
			return mKind == to.mKind;
		}
	}

	/// Whether a value of this type is one of the type other without conversion.
	public virtual bool IsA(RecTy other) => this == other;

	public override void ToString(String strBuffer)
	{
		switch (mKind)
		{
		case .Bit: strBuffer.Append("bit");
		case .Int: strBuffer.Append("int");
		case .String: strBuffer.Append("string");
		case .Dag: strBuffer.Append("dag");
		default: Runtime.FatalError();
		}
	}

	/// The most specific type that both types convert to, or null.
	public static RecTy Resolve(RecTy a, RecTy b)
	{
		if (a == b)
			return a;
		if ((a.mKind == .Record) && (b.mKind == .Record))
			return RecordRecTy.ResolveRecords((.)a, (.)b);
		if (a.IsConvertibleTo(b))
			return b;
		if (b.IsConvertibleTo(a))
			return a;
		if ((a.mKind == .List) && (b.mKind == .List))
			return Resolve(((ListRecTy)a).mElement, ((ListRecTy)b).mElement)?.ListTy;
		return null;
	}
}

class BitsRecTy : RecTy
{
	public int mSize;

	public this(RecordKeeper records, int size) : base(.Bits, records)
	{
		mSize = size;
	}

	public override bool IsConvertibleTo(RecTy to)
	{
		if (to.mKind == .Bits)
			return ((BitsRecTy)to).mSize == mSize;
		return ((to.mKind == .Bit) && (mSize == 1)) || (to.mKind == .Int);
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF("bits<{}>", mSize);
	}
}

class ListRecTy : RecTy
{
	public RecTy mElement;

	public this(RecTy element) : base(.List, element.mRecords)
	{
		mElement = element;
	}

	public override bool IsConvertibleTo(RecTy to) => (to.mKind == .List) && mElement.IsConvertibleTo(((ListRecTy)to).mElement);

	public override bool IsA(RecTy other) => (other.mKind == .List) && mElement.IsA(((ListRecTy)other).mElement);

	public override void ToString(String strBuffer)
	{
		strBuffer.Append("list<");
		mElement.ToString(strBuffer);
		strBuffer.Append('>');
	}
}

/// The type of the records that derive from all of a set of classes.
class RecordRecTy : RecTy
{
	/// Sorted by name.
	public Span<Record> mClasses;

	public this(RecordKeeper records, Span<Record> classes) : base(.Record, records)
	{
		mClasses = classes;
	}

	public bool IsSubClassOf(Record cls)
	{
		for (let own in mClasses)
		{
			if ((own == cls) || own.IsSubClassOf(cls))
				return true;
		}
		return false;
	}

	public override bool IsConvertibleTo(RecTy to)
	{
		if (this == to)
			return true;
		if (to.mKind != .Record)
			return false;
		for (let cls in ((RecordRecTy)to).mClasses)
		{
			if (!IsSubClassOf(cls))
				return false;
		}
		return true;
	}

	public override bool IsA(RecTy other) => IsConvertibleTo(other);

	public override void ToString(String strBuffer)
	{
		if (mClasses.Length == 1)
		{
			mClasses[0].mName.AppendUnquoted(strBuffer);
			return;
		}
		strBuffer.Append('{');
		for (let cls in mClasses)
		{
			if (@cls.Index > 0)
				strBuffer.Append(", ");
			cls.mName.AppendUnquoted(strBuffer);
		}
		strBuffer.Append('}');
	}

	public static RecordRecTy ResolveRecords(RecordRecTy a, RecordRecTy b)
	{
		let common = scope List<Record>();
		let stack = scope List<Record>();
		for (let cls in a.mClasses)
			stack.Add(cls);
		while (stack.Count > 0)
		{
			let rec = stack.PopBack();
			if (b.IsSubClassOf(rec))
				common.Add(rec);
			else
			{
				for (let sup in rec.mSuperClasses)
					stack.Add(sup.mClass);
			}
		}
		return a.mRecords.GetRecordTy(common);
	}
}
