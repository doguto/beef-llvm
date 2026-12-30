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
