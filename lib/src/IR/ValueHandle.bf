// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the callback handles of llvm/include/llvm/IR/ValueHandle.h
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Wants to know what happens to values.
interface IValueHandle
{
	/// All uses of the value now refer to replacement, or the value is about to be erased when it is null.
	void OnValueChange(Value value, Value replacement);
}

extension Context
{
	Dictionary<Value, List<IValueHandle>> mHandles = new .() ~ DeleteDictionaryAndValues!(_);

	/// The same handle may be added once per value.
	public void AddHandle(Value value, IValueHandle handle)
	{
		if (!mHandles.TryAdd(value, ?, let list))
		{
			(*list).Add(handle);
			return;
		}
		*list = new .()..Add(handle);
		// The flag makes changes of the value come to ReplaceValueMetadata.
		value.mHasMetadata = true;
	}

	public void RemoveHandle(Value value, IValueHandle handle)
	{
		if (!mHandles.TryGetValue(value, let list))
			return;
		list.Remove(handle);
		if (!list.IsEmpty)
			return;
		mHandles.Remove(value);
		delete list;
		value.mHasMetadata = FindValueMetadata(value) != null;
	}

	bool HasHandles(Value value) => mHandles.ContainsKey(value);

	void NotifyHandles(Value value, Value replacement)
	{
		if (!mHandles.TryGetValue(value, let list))
			return;
		// Handles may remove themselves.
		for (let handle in scope List<IValueHandle>(list.GetEnumerator()))
			handle.OnValueChange(value, replacement);
	}
}

/// Values, usually instructions to delete later, that may be erased or replaced in the meantime. (WeakTrackingVH)
class WeakValueList : IValueHandle
{
	List<Value> mItems = new .() ~ delete _;
	/// The number of places of each value.
	Dictionary<Value, int> mCounts = new .() ~ delete _;

	public ~this()
	{
		for (let value in mCounts.Keys)
			value.Context.RemoveHandle(value, this);
	}

	public bool IsEmpty => mItems.IsEmpty;

	public void Add(Value value)
	{
		mItems.Add(value);
		if (value is Constant)
			return;
		if (mCounts.TryAdd(value, ?, var count))
		{
			*count = 0;
			value.Context.AddHandle(value, this);
		}
		(*count)++;
	}

	/// The last value, or null if it no longer exists.
	public Value PopBack()
	{
		let value = mItems.PopBack();
		if ((value != null) && !(value is Constant) && (--mCounts[value] == 0))
		{
			mCounts.Remove(value);
			value.Context.RemoveHandle(value, this);
		}
		return value;
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (mCounts.GetAndRemove(value) case .Ok(let found))
		{
			value.Context.RemoveHandle(value, this);
			int moved = 0;
			for (var item in ref mItems)
			{
				if (item == value)
				{
					item = replacement;
					moved++;
				}
			}
			if ((replacement == null) || (replacement is Constant))
				return;
			if (mCounts.TryAdd(replacement, ?, var count))
			{
				*count = 0;
				replacement.Context.AddHandle(replacement, this);
			}
			*count += moved;
		}
	}
}
