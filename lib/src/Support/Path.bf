// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/Path.cpp
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// Paths as text, in the style of POSIX where nothing else is said.
static class SysPath
{
	/// Appends a component, with one separator in between.
	public static void Append(String path, StringView component)
	{
		if (path.EndsWith('/'))
		{
			var rest = component;
			while (rest.StartsWith('/'))
				rest.RemoveFromStart(1);
			path.Append(rest);
			return;
		}
		if (!component.StartsWith('/') && !path.IsEmpty)
			path.Append('/');
		path.Append(component);
	}

	/// Whether a path is absolute on POSIX or on Windows.
	public static bool IsAbsoluteAnywhere(StringView path)
	{
		if (path.StartsWith('/'))
			return true;
		mixin IsSeparator(int index)
		{
			(index < path.Length) && ((path[index] == '/') || (path[index] == '\\'))
		}
		if ((path.Length >= 2) && path[0].IsLetter && (path[1] == ':'))
			return IsSeparator!(2);
		// A name of the network: \\server\...
		if (!path.StartsWith("\\\\") || (path.Length < 3) || IsSeparator!(2))
			return false;
		for (int i = 3; i < path.Length; i++)
		{
			if (IsSeparator!(i))
				return true;
		}
		return false;
	}

	/// Removes components that say nothing, and those that a ".." takes back.
	public static void RemoveDots(String path)
	{
		let isAbsolute = path.StartsWith('/');
		let kept = scope List<StringView>();
		for (let component in path.Split('/', .RemoveEmptyEntries))
		{
			if (component == ".")
				continue;
			if ((component == "..") && !kept.IsEmpty && (kept.Back != ".."))
				kept.PopBack();
			else if ((component != "..") || !isAbsolute)
				kept.Add(component);
		}
		let result = scope String();
		if (isAbsolute)
			result.Append('/');
		result.Join("/", kept.GetEnumerator());
		path.Set(result);
	}

	public static StringView FileName(StringView path)
	{
		let slash = path.LastIndexOf('/');
		return (slash < 0) ? path : path.Substring(slash + 1);
	}

	/// Without the separators at its end, unless it is the root. Empty if there is none.
	public static StringView ParentPath(StringView path)
	{
		var end = path.LastIndexOf('/');
		if (end < 0)
			return "";
		while ((end > 0) && (path[end - 1] == '/'))
			end--;
		return path.Substring(0, Math.Max(end, 1));
	}

	/// With the dot; empty if there is none.
	public static StringView Extension(StringView path)
	{
		let name = FileName(path);
		let dot = name.LastIndexOf('.');
		return ((dot < 0) || (name == ".") || (name == "..")) ? "" : name.Substring(dot);
	}
}
