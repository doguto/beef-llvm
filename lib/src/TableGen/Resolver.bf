// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the resolvers in llvm/lib/TableGen/Record.cpp
using System;
using System.Collections;

namespace BeefLLVM.TableGen;

/// Gives the values that replace references to variables.
abstract class Resolver
{
	/// The record that is being resolved, or null.
	public Record mRecord;
	/// Whether this is the last step before the record is added to the RecordKeeper. Only then are unknown names errors.
	public bool mIsFinal;

	public this(Record rec)
	{
		mRecord = rec;
	}

	/// The value of a variable, or null if it is not known.
	public abstract Init Resolve(Init name);

	/// Whether bits whose value is '?' stay references. Instruction encodings use that to name their operands.
	public virtual bool KeepUnsetBits => false;
}

/// Resolves the variables that were set.
class MapResolver : Resolver
{
	struct Entry : this(Init mName, Init mValue, bool mResolved);

	/// Searched from the end. There are only ever a few.
	append List<Entry> mEntries;

	public this(Record rec = null) : base(rec)
	{
	}

	public void Set(Init name, Init value)
	{
		for (var entry in ref mEntries)
		{
			if (entry.mName == name)
			{
				entry.mValue = value;
				entry.mResolved = false;
				return;
			}
		}
		mEntries.Add(.(name, value, false));
	}

	public override Init Resolve(Init name)
	{
		for (int i < mEntries.Count)
		{
			if (mEntries[i].mName != name)
				continue;
			let value = mEntries[i].mValue;
			if (mEntries[i].mResolved || (mEntries.Count < 2))
				return value;
			// Resolve the references between the values, with this one hidden so as not to loop.
			mEntries[i].mName = null;
			let resolved = value.Resolve(this);
			mEntries[i] = .(name, resolved, true);
			return resolved;
		}
		return null;
	}
}

/// Resolves the fields of a record, except for unset ones.
class RecordResolver : Resolver
{
	append Dictionary<Init, Init> mCache;
	append List<Init> mStack;
	/// The value of the name of the record, or null.
	public Init mName;

	public this(Record rec) : base(rec)
	{
	}

	public override bool KeepUnsetBits => true;

	public override Init Resolve(Init name)
	{
		if (mCache.TryGetValue(name, let cached) && (cached != null))
			return cached;
		if (mStack.Contains(name))
			return null;
		Init value = null;
		let field = mRecord.GetValue(name);
		if (field != null)
		{
			if (!(field.mValue is UnsetInit))
			{
				mStack.Add(name);
				value = field.mValue.Resolve(this);
				mStack.PopBack();
			}
		}
		else if ((mName != null) && (name == mRecord.mName))
		{
			mStack.Add(name);
			value = mName.Resolve(this);
			mStack.PopBack();
		}
		mCache[name] = value;
		return value;
	}
}

/// Passes on to another resolver, but hides some variables.
class ShadowResolver : Resolver
{
	Resolver mInner;
	Init mShadowed;
	Init mShadowed2;

	public this(Resolver inner, Init shadowed, Init shadowed2 = null) : base(inner.mRecord)
	{
		mInner = inner;
		mIsFinal = inner.mIsFinal;
		mShadowed = shadowed;
		mShadowed2 = shadowed2;
	}

	public override Init Resolve(Init name) => ((name == mShadowed) || (name == mShadowed2)) ? null : mInner.Resolve(name);
}

/// Records whether there are references that another resolver, if any, does not know.
class TrackUnresolvedResolver : Resolver
{
	Resolver mInner;
	public bool mFoundUnresolved;

	public this(Resolver inner = null) : base(inner?.mRecord)
	{
		mInner = inner;
	}

	public override Init Resolve(Init name)
	{
		let value = (mInner != null) ? mInner.Resolve(name) : null;
		if (value == null)
			mFoundUnresolved = true;
		else if (!mFoundUnresolved)
		{
			let sub = scope TrackUnresolvedResolver();
			value.Resolve(sub);
			mFoundUnresolved |= sub.mFoundUnresolved;
		}
		return value;
	}
}

/// Resolves nothing, but records whether a variable was referenced.
class HasReferenceResolver : Resolver
{
	Init mName;
	public bool mFound;

	public this(Init name) : base(null)
	{
		mName = name;
	}

	public override Init Resolve(Init name)
	{
		mFound |= name == mName;
		return null;
	}
}
