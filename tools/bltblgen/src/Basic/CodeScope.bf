// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/TableGen/CodeGenHelpers.h
using System;

namespace bltblgen;

/// Writes the start of a scope of C++ at once and its end when the object goes out of scope.
class CodeScope
{
	String mText;
	String mEnd = new .() ~ delete _;

	this(String text)
	{
		mText = text;
	}

	public ~this()
	{
		mText.Append(mEnd);
	}

	/// #ifdef, with an #undef at the start or at the end. The caller deletes the object.
	public static CodeScope IfDef(String text, StringView name, bool undefAtEnd = false)
	{
		let result = new CodeScope(text);
		text.AppendF($"#ifdef {name}\n");
		if (!undefAtEnd)
			text.AppendF($"#undef {name}\n");
		text.Append('\n');
		result.mEnd.Append('\n');
		if (undefAtEnd)
			result.mEnd.AppendF($"#undef {name}\n");
		result.mEnd.AppendF($"#endif // {name}\n\n");
		return result;
	}

	/// #if with a condition. The caller deletes the object.
	public static CodeScope If(String text, StringView condition)
	{
		let result = new CodeScope(text);
		text.AppendF($"#if {condition}\n\n");
		result.mEnd.AppendF($"\n#endif // {condition}\n\n");
		return result;
	}

	/// A namespace, or nothing if the name is empty. The caller deletes the object.
	public static CodeScope Namespace(String text, StringView name)
	{
		let result = new CodeScope(text);
		let trimmed = name.StartsWith("::") ? name.Substring(2) : name;
		if (!trimmed.IsEmpty)
		{
			text.AppendF($"namespace {trimmed} {{\n\n");
			result.mEnd.AppendF($"\n}} // namespace {trimmed}\n");
		}
		return result;
	}
}
