// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;

namespace BeefLLVM.Support;

/// Text that lives as long as the arena: messages and names that views refer to without owning them.
class TextArena
{
	BumpAllocator mAllocator = new .() ~ delete _;

	public this()
	{
		mAllocator.DestructorHandling = .Ignore;
	}

	public Span<uint8> Bytes(int count)
	{
		return .((uint8*)mAllocator.Alloc(Math.Max(count, 1), 8), count);
	}

	public StringView Own(StringView text)
	{
		if (text.IsEmpty)
			return "";
		let bytes = Bytes(text.Length);
		Internal.MemCpy(bytes.Ptr, text.Ptr, text.Length);
		return .((char8*)bytes.Ptr, text.Length);
	}

	public StringView Format(StringView format, params Span<Object> args)
	{
		let text = scope String();
		text.AppendF(format, params args);
		return Own(text);
	}
}
