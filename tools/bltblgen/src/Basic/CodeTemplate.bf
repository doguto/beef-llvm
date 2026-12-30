// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;

namespace bltblgen;

/// Fills in templates of generated code. "@Name@" stands for a value. Lines that begin with "@if Name", "@ifnot Name",
/// "@else" and "@end" select parts, and a line that is only a value is replaced by the lines of the value.
class CodeTemplate
{
	Dictionary<String, String> mValues = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	HashSet<String> mConditions = new .() ~ DeleteContainerAndItems!(_);

	public void Set(StringView name, StringView value)
	{
		if (mValues.TryGetValueAlt(name, let old))
			old.Set(value);
		else
			mValues.Add(new .(name), new .(value));
	}

	public void Set(StringView name, int value) => Set(name, scope $"{value}");

	/// Sets a condition. Those that are not set do not hold.
	public void SetCondition(StringView name, bool value)
	{
		if (value && !mConditions.ContainsAlt(name))
			mConditions.Add(new .(name));
	}

	public void Append(String os, StringView text)
	{
		/// Whether each enclosing part is left out.
		let skips = scope List<bool>();
		var rest = text;
		while (!rest.IsEmpty)
		{
			let end = rest.IndexOf('\n');
			var line = (end < 0) ? rest : rest.Substring(0, end);
			let hasNewline = end >= 0;
			rest = hasNewline ? rest.Substring(end + 1) : "";
			if (line.StartsWith("@if"))
			{
				let isNegated = line.StartsWith("@ifnot ");
				let name = line.Substring(isNegated ? 7 : 4);
				skips.Add(mConditions.ContainsAlt(name) == isNegated);
				continue;
			}
			if (line == "@else")
			{
				skips.Back = !skips.Back;
				continue;
			}
			if (line == "@end")
			{
				skips.PopBack();
				continue;
			}
			if (skips.Contains(true))
				continue;
			let isOnlyValue = (line.Length > 2) && line.StartsWith('@') && (line.IndexOf('@', 1) == line.Length - 1);
			while (true)
			{
				let start = line.IndexOf('@');
				if (start < 0)
					break;
				let close = line.IndexOf('@', start + 1);
				os.Append(line.Substring(0, start));
				os.Append(mValues.GetValueAlt(line.Substring(start + 1, close - start - 1)).Value);
				line = line.Substring(close + 1);
			}
			os.Append(line);
			if (hasNewline && !isOnlyValue)
				os.Append('\n');
		}
	}
}
