// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/BasicBlockSectionsProfileReader.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// How often the blocks and edges of a function ran.
class CFGProfile
{
	public struct Edge : this(UniqueBBID mFrom, UniqueBBID mTo), IHashable
	{
		public int GetHashCode() => mFrom.GetHashCode() * 31 + mTo.GetHashCode();
	}

	public Dictionary<UniqueBBID, uint64> mNodeCounts = new .() ~ delete _;
	public Dictionary<Edge, uint64> mEdgeCounts = new .() ~ delete _;

	/// 0 if nothing is known.
	public uint64 GetBlockCount(UniqueBBID block) => mNodeCounts.GetValueOrDefault(block);
	public uint64 GetEdgeCount(UniqueBBID from, UniqueBBID to) => mEdgeCounts.GetValueOrDefault(Edge(from, to));
}

/// What a profile says about the layout of a function.
class FunctionOptimizationProfile
{
	/// The blocks of each section in their order.
	public List<(UniqueBBID mBlock, int32 mCluster, int32 mPosition)> mClusters = new .() ~ delete _;
	/// Paths to clone. A path a -> b -> c -> d implies cloning b, c, and d along the edge a -> b (a is not cloned). The index of the path in this list
	/// determines the number of the cloned blocks in that path.
	public List<List<int32>> mClonePaths = new .() ~ DeleteContainerAndItems!(_);
	/// Places that something prefetches: the code behind the call with this number in the block, or the start of the block for 0.
	public List<(UniqueBBID mBlock, int32 mCall)> mPrefetchTargets = new .() ~ delete _;
	public CFGProfile mCFG = new .() ~ delete _;
}

/// Reads the profile that the option -basic-block-sections names. Functions that the profile lacks stay in one section.
class BasicBlockSectionsProfileReader
{
	/// By the first name of the function.
	Dictionary<StringView, FunctionOptimizationProfile> mProfiles = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<StringView, StringView> mAliases = new .() ~ delete _;
	/// The file of the source of each function in the module, which tells local functions of the same name apart. Empty if it is not known.
	Dictionary<StringView, StringView> mFiles = new .() ~ delete _;

	readonly String mName = new .() ~ delete _;
	String mText = new .() ~ delete _;
	int mLine;

	/// Ends the program if the profile has errors.
	public this(StringView text, StringView name, Module module)
	{
		mText.Set(text);
		mName.Set(name);
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			let unit = DebugInfo.GetNode(func.GetMetadata((.)MDKind.Dbg), "unit");
			let file = DebugInfo.GetNode(unit, "file");
			StringView name = file?.GetField("filename")?.mText ?? "";
			if (name.StartsWith('"'))
				name = name.Substring(1, name.Length - 2);
			mFiles[func.Name] = RemoveLeadingDotSlash(name);
		}
		Read();
	}

	public FunctionOptimizationProfile Get(StringView func)
	{
		StringView name = func;
		if (mAliases.TryGetValue(name, let first))
			name = first;
		return mProfiles.TryGetValue(name, let profile) ? profile : null;
	}

	public bool IsFunctionHot(StringView func)
	{
		let profile = Get(func);
		return (profile != null) && !profile.mClusters.IsEmpty;
	}

	static StringView RemoveLeadingDotSlash(StringView path)
	{
		var rest = path;
		while ((rest.Length > 2) && rest.StartsWith("./"))
		{
			rest.RemoveFromStart(2);
			while (rest.StartsWith('/'))
				rest.RemoveFromStart(1);
		}
		return rest;
	}

	[NoReturn]
	void Fail(StringView message) => CodeGenError.Fatal(scope $"invalid profile {mName} at line {mLine}: {message}");

	/// The whole text has to be a number.
	static bool GetNumber(StringView text, int radix, out uint64 value)
	{
		value = 0;
		if (text.IsEmpty)
			return false;
		for (let c in text.RawChars)
		{
			int digit;
			if (c.IsDigit)
				digit = c - '0';
			else if ((c.ToLower >= 'a') && (c.ToLower <= 'f'))
				digit = c.ToLower - 'a' + 10;
			else
				return false;
			if ((digit >= radix) || (value > (uint64.MaxValue - (.)digit) / (.)radix))
				return false;
			value = value * (.)radix + (.)digit;
		}
		return true;
	}

	int32 ParseNumber(StringView text)
	{
		if (!GetNumber(text, 10, let value))
			Fail(scope $"unsigned integer expected: '{text}'");
		return (.)value;
	}

	UniqueBBID ParseBlock(StringView text)
	{
		let parts = scope List<StringView>(text.Split('.'));
		if (parts.Count > 2)
			Fail(scope $"unable to parse basic block id: '{text}'");
		if (!GetNumber(parts[0], 10, let number))
			Fail(scope $"unable to parse BB id: '{parts[0]}': unsigned integer expected");
		uint64 clone = 0;
		if ((parts.Count > 1) && !GetNumber(parts[1], 10, out clone))
			Fail(scope $"unable to parse clone id: '{parts[1]}': unsigned integer expected");
		return .() { mBase = (.)number, mClone = (.)clone };
	}

	/// Starts the profile of a function, or returns null if the module does not have it.
	FunctionOptimizationProfile Start(List<StringView> names, StringView file)
	{
		bool isFound = false;
		for (let name in names)
			isFound |= mFiles.TryGetValue(name, let known) && (file.IsEmpty || (known == file));
		if (!isFound)
			return null;
		for (int i = 1; i < names.Count; i++)
			mAliases.TryAdd(names[i], names[0]);
		if (mProfiles.ContainsKey(names[0]))
			Fail(scope $"duplicate profile for function '{names[0]}'");
		let profile = new FunctionOptimizationProfile();
		mProfiles[names[0]] = profile;
		return profile;
	}

	void Read()
	{
		bool isFirst = true, isDone = false;
		uint64 version = 0;
		FunctionOptimizationProfile profile = null;
		int32 cluster = 0;
		let blocks = scope HashSet<UniqueBBID>();
		StringView file = "";
		for (let rawLine in mText.Split('\n'))
		{
			mLine++;
			var line = rawLine;
			if (line.EndsWith('\r'))
				line.RemoveFromEnd(1);
			if (line.IsEmpty || line.StartsWith('#'))
				continue;
			if (isFirst)
			{
				isFirst = false;
				if (line.StartsWith('v'))
				{
					if (!GetNumber(line.Substring(1), 10, out version))
						Fail(scope $"version number expected: '{line.Substring(1)}'");
					if (version > 1)
						Fail(scope $"invalid profile version: {version}");
					continue;
				}
			}
			if (isDone || line.StartsWith('@'))
				continue;
			if (version == 0)
				isDone = !ReadOldLine(line, ref profile, ref cluster, blocks);
			else
				ReadLine(line, ref profile, ref cluster, blocks, ref file);
		}
	}

	void AddCluster(FunctionOptimizationProfile profile, List<StringView> names, bool allowsClones, ref int32 cluster, HashSet<UniqueBBID> blocks)
	{
		for (let name in names)
		{
			let block = allowsClones ? ParseBlock(name) : UniqueBBID() { mBase = ParseNumber(name) };
			if (!blocks.Add(block))
				Fail(scope $"duplicate basic block id found '{name}'");
			profile.mClusters.Add((mBlock: block, mCluster: cluster, mPosition: (int32)@name.Index));
		}
		cluster++;
	}

	/// The first version: "!name/alias M=file" starts a function, and "!!1 2" is a section. Returns false when nothing else counts.
	bool ReadOldLine(StringView text, ref FunctionOptimizationProfile profile, ref int32 cluster, HashSet<UniqueBBID> blocks)
	{
		var line = text;
		if (!line.StartsWith('!') || (line.Length == 1))
			return false;
		line.RemoveFromStart(1);
		if (line.StartsWith('!'))
		{
			line.RemoveFromStart(1);
			if (profile != null)
				AddCluster(profile, scope .(line.Split(' ')), false, ref cluster, blocks);
			return true;
		}
		// This is a function name specifier. It may include a debug info filename specifier starting with `M=`.
		let space = line.IndexOf(' ');
		let names = (space < 0) ? line : line.Substring(0, space);
		StringView file = (space < 0) ? "" : line.Substring(space + 1);
		if (file.StartsWith("M="))
		{
			file = RemoveLeadingDotSlash(file.Substring(2));
			if (file.IsEmpty)
				Fail("empty module name specifier");
		}
		else if (!file.IsEmpty)
			Fail(scope $"unknown string found: '{file}'");
		profile = Start(scope .(names.Split('/')), file);
		if (profile != null)
		{
			cluster = 0;
			blocks.Clear();
		}
		return true;
	}

	/// The second version:
	///   m <module_name>
	///   f <function_name_1> <function_name_2> ...
	///   c <bb_id_1> <bb_id_2> <bb_id_3>
	///   p <bb_id_1> <bb_id_2>
	/// Module name specifier (starting with 'm') is optional and allows distinguishing profile for internal-linkage functions with the same name. If not
	/// specified, it will apply to any function with the same name. Function name specifier (starting with 'f') can specify multiple function name aliases.
	/// Basic block clusters are specified by 'c' and specify the cluster of basic blocks, and the internal order in which they must be placed in the same
	/// section. This profile can also specify cloning paths (starting with 'p') which instruct the compiler to clone basic blocks along a path. The cloned
	/// blocks are then specified in the cluster information as "<original block id>.<clone id>". 'g' has the counts of blocks and edges, 'h' the hashes of
	/// blocks, and 't' a prefetch target.
	void ReadLine(StringView line, ref FunctionOptimizationProfile profile, ref int32 cluster, HashSet<UniqueBBID> blocks, ref StringView file)
	{
		let text = StringView(line.Substring(1))..Trim();
		let values = scope List<StringView>(text.Split(' '));
		let kind = line[0];
		if (kind == 'm')
		{
			if (values.Count != 1)
				Fail(scope $"invalid module name value: '{text}'");
			file = RemoveLeadingDotSlash(values[0]);
			return;
		}
		if (kind == 'f')
		{
			profile = Start(values, file);
			file = "";
			if (profile != null)
			{
				cluster = 0;
				blocks.Clear();
			}
			return;
		}
		if (!"cpght".Contains(kind))
			Fail(scope $"invalid specifier: '{kind}'");
		if (profile == null)
			return;
		switch (kind)
		{
		case 'c': AddCluster(profile, values, true, ref cluster, blocks);
		case 'p':
			let path = new List<int32>();
			profile.mClonePaths.Add(path);
			for (let value in values)
			{
				let block = ParseNumber(value);
				if (path.LastIndexOf(block) > 0)
					Fail(scope $"duplicate cloned block in path: '{value}'");
				path.Add(block);
			}
		case 'g':
			// For each node, its CFG profile is encoded as <src>:<count>,<sink_1>:<count_1>,<sink_2>:<count_2>,...
			for (let value in values)
			{
				if (value.IsEmpty)
					continue;
				UniqueBBID source = default;
				bool isFirst = true;
				for (let entry in value.Split(','))
				{
					let colon = entry.IndexOf(':');
					let block = ParseBlock((colon < 0) ? entry : entry.Substring(0, colon));
					let number = (colon < 0) ? "" : entry.Substring(colon + 1);
					if (!GetNumber(number, 10, let count))
						Fail(scope $"unsigned integer expected: '{number}'");
					if (isFirst)
					{
						isFirst = false;
						// The first element represents the source and its total count.
						source = block;
						profile.mCFG.mNodeCounts[block] = count;
					}
					else
						profile.mCFG.mEdgeCounts[CFGProfile.Edge(source, block)] = count;
				}
			}
		case 'h':
			// Only something that finds blocks again in changed code uses the hashes.
			for (let value in values)
			{
				let colon = value.IndexOf(':');
				ParseNumber((colon < 0) ? value : value.Substring(0, colon));
				let hash = (colon < 0) ? "" : value.Substring(colon + 1);
				if (!GetNumber(hash, 16, ?))
					Fail(scope $"unsigned integer expected in hex format: '{hash}'");
			}
		default:
			let parts = scope List<StringView>(values[0].Split(','));
			if (parts.Count != 2)
				Fail(scope $"Callsite target expected: {values[0]}");
			let block = ParseBlock(parts[0]);
			if (!GetNumber(parts[1], 10, let call))
				Fail(scope $"signed integer expected: '{parts[1]}");
			profile.mPrefetchTargets.Add((mBlock: block, mCall: (int32)call));
		}
	}
}
