// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TargetParser/Triple.cpp (Triple::normalize)
using System;
using System.Collections;

namespace BeefLLVM.TargetParser;

/// Puts the parts of a target triple in their places. The first one has to be the architecture.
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

	const String cVendors = "apple pc scei sie fsl ibm img mti nvidia csr amd mesa suse oe intel meta";
	const String cSystems = "darwin dragonfly freebsd fuchsia ios kfreebsd linux lv2 macos managarm netbsd openbsd solaris uefi win32 windows zos haiku rtems aix cuda nvcl amdhsa ps4 ps5 elfiamcu tvos watchos bridgeos driverkit xros visionos mesa3d amdpal hermit hurd wasip1 wasip2 wasip3 wasi emscripten shadermodel liteos serenity vulkan cheriotrtos cygwin msys mingw";
	const String cEnvironments = "eabihf eabi gnuabin32 gnuabi64 gnueabihft64 gnueabihf gnueabit64 gnueabi gnuf32 gnuf64 gnusf gnux32 gnu_ilp32 code16 gnut64 gnu android muslabin32 muslabi64 musleabihf musleabi muslf32 muslsf muslx32 muslwali musl msvc itanium cygnus coreclr simulator macabi pixel vertex geometry hull domain compute library raygeneration intersection anyhit closesthit miss callable mesh amplification rootsignature opencl ohos pauthtest llvm mlibc mtia";
	/// Names of object file formats, which can end an environment.
	const String cFormats = "xcoff coff elf goff macho wasm spirv";

	static bool IsEnvironment(StringView text) => StartsWithOneOf(text, cEnvironments);
	static StringView GetFormat(StringView text)
	{
		for (let name in cFormats.Split(' '))
		{
			if (text.EndsWith(name))
				return name;
		}
		return "";
	}

	static bool IsName(StringView text, Part part)
	{
		switch (part)
		{
		case .Vendor:
			for (let name in cVendors.Split(' '))
			{
				if (text == name)
					return true;
			}
			return false;
		case .OS: return StartsWithOneOf(text, cSystems);
		case .Environment: return IsEnvironment(text) || !GetFormat(text).IsEmpty;
		}
	}

	public static void Normalize(StringView triple, String result)
	{
		let parts = scope List<StringView>();
		for (let part in triple.Split('-'))
			parts.Add(part);
		bool[4] isFound = .(true, false, false, false);
		for (int i = 1; i < Math.Min(parts.Count, 4); i++)
			isFound[i] = (i == 3) ? IsEnvironment(parts[i]) : IsName(parts[i], (.)i);
		var format = (parts.Count > 4) ? GetFormat(parts[4]) : "";
		for (int position = 1; position < 4; position++)
		{
			if (isFound[position])
				continue;
			int from = 0;
			while ((from < parts.Count) && (((from < 4) && isFound[from]) || !IsName(parts[from], (.)position)))
			{
				// Each part that is looked at as an environment replaces the format.
				if ((position == 3) && !((from < 4) && isFound[from]))
					format = "";
				from++;
			}
			if (from == parts.Count)
				continue;
			if ((position == 3) && !IsEnvironment(parts[from]))
				format = GetFormat(parts[from]);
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
		let system = (parts.Count > 2) ? parts[2] : "";
		let environment = (parts.Count > 3) ? parts[3] : "";
		let isCygwin = system.StartsWith("cygwin") || system.StartsWith("msys"), isMinGW = system.StartsWith("mingw");
		let isWindows = system.StartsWith("win32") || system.StartsWith("windows");
		if (isWindows || isCygwin || isMinGW)
		{
			parts.Resize(4);
			parts[2] = "windows";
			if (isCygwin)
				parts[3] = "cygnus";
			else if (isMinGW)
				parts[3] = "gnu";
			else if (!IsEnvironment(environment))
				parts[3] = (format.IsEmpty || (format == "coff")) ? "msvc" : format;
			if ((!isWindows || IsEnvironment(environment)) && !format.IsEmpty && (format != "coff"))
				parts.Add(format);
		}
		for (let part in parts)
		{
			if (@part.Index > 0)
				result.Append('-');
			result.Append(part.IsEmpty ? "unknown" : part);
		}
	}
}
