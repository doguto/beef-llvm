// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/CodeExpander.cpp and CXXPredicates.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// What the variables in C++ code stand for.
class CodeExpansions
{
	Dictionary<StringView, String> mExpansions = new .() ~ DeleteDictionaryAndValues!(_);

	/// Declares a variable. If there is one with this name, it stays, as both stand for the same register.
	public void Declare(StringView name, StringView expansion)
	{
		if (mExpansions.TryAdd(name, ?, let value))
			*value = new String(expansion);
	}

	public void Redeclare(StringView name, StringView expansion)
	{
		if (mExpansions.TryAdd(name, ?, let value))
			*value = new String(expansion);
		else
			(*value).Set(expansion);
	}

	public bool TryGet(StringView name, out StringView expansion)
	{
		expansion = "";
		if (!mExpansions.TryGetValue(name, let value))
			return false;
		expansion = value;
		return true;
	}

	/// Appends code with its variables replaced. The lines after the first are indented.
	public void Expand(StringView code, Diagnostics diag, Span<SMLoc> locs, String os)
	{
		void NoteCode() => diag.Note(scope $"Code: [{{{code}}}]");
		int position = 0;
		while (position < code.Length)
		{
			let c = code[position];
			let next = (position + 1 < code.Length) ? code[position + 1] : '\0';
			if (c == '\n')
			{
				os.Append("\n    ");
				position++;
			}
			else if (c == '\\')
			{
				// Only \$ and \\ are escapes. Other backslashes are left out.
				position++;
				if ((next == '$') || (next == '\\'))
				{
					os.Append(next);
					position++;
				}
			}
			else if (c != '$')
			{
				os.Append(c);
				position++;
			}
			else if (next == '{')
			{
				let end = code.IndexOf('}', position + 2);
				let name = (end < 0) ? code.Substring(position + 2) : code.Substring(position + 2, end - position - 2);
				if (end < 0)
				{
					diag.Warning(locs, scope $"Unterminated expansion '${{{name}}}'");
					NoteCode();
				}
				if (!TryGet(name, let expansion))
				{
					diag.Error(locs, scope $"Attempt to expand an undeclared variable '{name}'");
					NoteCode();
				}
				os.Append(expansion);
				position = (end < 0) ? code.Length : end + 1;
			}
			else
			{
				diag.Warning(locs, "Assuming missing escape character: \\$");
				NoteCode();
				os.Append('$');
				position++;
			}
		}
	}
}

/// Pieces of C++ code, each of which becomes a case of a function. The same code is only kept once.
class CodePool
{
	List<String> mCodes = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, int> mNumbers = new .() ~ delete _;

	public List<String> Codes => mCodes;

	/// Returns the number of the code.
	public int Add(StringView code)
	{
		if (mNumbers.TryGetValue(code, let known))
			return known;
		let copy = new String(code);
		mCodes.Add(copy);
		mNumbers.Add(copy, mCodes.Count - 1);
		return mCodes.Count - 1;
	}

	public static void AppendName(int number, String strBuffer) => strBuffer.AppendF($"GICombiner{number}");
}
