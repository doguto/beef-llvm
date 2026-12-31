// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TargetParser/Triple.cpp (Triple::normalize)
using System;
using System.Collections;

namespace BeefLLVM.TargetParser;

/// Puts the parts of a target triple in their places. Knows the names that go with ELF, not those of Windows.
static class TripleNormalizer
{
	enum Part : int
	{
		case Vendor = 1, OS = 2, Environment = 3;
	}

	static bool StartsWithOneOf(StringView text, StringView names)
	{
		for (let name in names.Split(' '))
		{
			if (text.StartsWith(name))
				return true;
		}
		return false;
	}

	static bool IsName(StringView text, Part part)
	{
		switch (part)
		{
		case .Vendor: return (text == "pc") || (text == "apple") || (text == "scei") || (text == "sie") || (text == "suse") || (text == "oe") || (text == "intel");
		case .OS: return StartsWithOneOf(text, "linux freebsd netbsd openbsd dragonfly fuchsia solaris haiku hurd darwin macos ps4 ps5 nacl");
		case .Environment: return StartsWithOneOf(text, "gnu musl android eabi code16 llvm coff elf macho");
		}
	}

	public static void Normalize(StringView triple, String result)
	{
		let parts = scope List<StringView>();
		for (let part in triple.Split('-'))
			parts.Add(part);
		bool[4] isFound = .(true, false, false, false);
		for (int i = 1; i < Math.Min(parts.Count, 4); i++)
			isFound[i] = IsName(parts[i], (.)i);
		for (int position = 1; position < 4; position++)
		{
			if (isFound[position])
				continue;
			int from = 0;
			while ((from < parts.Count) && (((from < 4) && isFound[from]) || !IsName(parts[from], (.)position)))
				from++;
			if (from == parts.Count)
				continue;
			if (position < from)
			{
				// Backwards. What was in the place goes to the next free one, up to where the part was.
				var moved = parts[from];
				parts[from] = "";
				for (int i = position; !moved.IsEmpty; i++)
				{
					while ((i < 4) && isFound[i])
						i++;
					Swap!(moved, parts[i]);
				}
			}
			else if (position > from)
			{
				// Forwards, by adding empty parts in front.
				repeat
				{
					StringView moved = "";
					for (int i = from; i < parts.Count;)
					{
						Swap!(moved, parts[i]);
						if (moved.IsEmpty)
							break;
						repeat
							i++;
						while ((i < 4) && isFound[i]);
					}
					if (!moved.IsEmpty)
						parts.Add(moved);
					repeat
						from++;
					while ((from < 4) && isFound[from]);
				}
				while (from < position);
			}
			isFound[position] = true;
		}
		// "arch-none-abi" has no operating system.
		if (!isFound[1] && !isFound[2] && isFound[3] && (parts[1] == "none") && parts[2].IsEmpty)
			Swap!(parts[1], parts[2]);
		for (let part in parts)
		{
			if (@part.Index > 0)
				result.Append('-');
			result.Append(part.IsEmpty ? "unknown" : part);
		}
	}
}
