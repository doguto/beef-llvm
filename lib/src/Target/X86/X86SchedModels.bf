// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86Schedule.td and of the models that it includes, as far as scripts/gen/x86_schedule.py leaves something to do
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The scheduling models of the processors.
static class X86SchedModels
{
	const String cData = Compiler.ReadText("data/x86-schedule.txt");

	static Dictionary<StringView, MCSchedModel> sModels = new .() ~ DeleteDictionaryAndValues!(_);
	static uint16[] sOpcodeClasses ~ delete _;

	/// Reads the model if nobody has asked for it before.
	public static MCSchedModel Get(StringView name)
	{
		if (sModels.TryGetValue(name, let known))
			return known;
		MCSchedModel model = null;
		for (let line in cData.Split('\n', .RemoveEmptyEntries))
		{
			switch (line[0])
			{
			case 'I':
				if (sOpcodeClasses == null)
					sOpcodeClasses = ParseMap(line);
			case 'M':
				if (model != null)
					return model;
				if (!line[2...].StartsWith(name) || (line[2 + name.Length] != ' '))
					continue;
				model = new .();
				model.mOpcodeClasses = sOpcodeClasses;
				sModels[name] = model;
				ParseModel(line, model);
			case 'R':
				if (model != null)
					model.mResources.Add(ParseResource(line));
			case 'C':
				if (model != null)
					model.mClasses = ParseMap(line);
			default:
				if (model != null)
					model.mDescriptions.Add(ParseClass(line));
			}
		}
		if (name.IsEmpty)
			CodeGenError.Fatal("the processor is not a recognized processor for this target");
		if (model == null)
			Runtime.FatalError(scope $"unknown scheduling model '{name}'");
		return model;
	}

	static uint16[] ParseMap(StringView line)
	{
		let result = new uint16[(line.Length - 2) / 3];
		for (int i < result.Count)
		{
			int value = 0;
			for (int digit < 3)
			{
				let char = line[2 + i * 3 + digit];
				value = value * 16 + (char.IsDigit ? char - '0' : char - 'a' + 10);
			}
			result[i] = (.)value;
		}
		return result;
	}

	static int32 ParseNumber(ref StringSplitEnumerator parts) => (.)int.Parse(parts.GetNext().Value).Value;

	static void ParseModel(StringView line, MCSchedModel model)
	{
		var parts = line[2...].Split(' ');
		model.mName = parts.GetNext();
		ParseNumber(ref parts);
		model.mIssueWidth = ParseNumber(ref parts);
		model.mMicroOpBufferSize = ParseNumber(ref parts);
		model.mLoopMicroOpBufferSize = ParseNumber(ref parts);
		model.mLoadLatency = ParseNumber(ref parts);
		model.mHighLatency = ParseNumber(ref parts);
		model.mMispredictPenalty = ParseNumber(ref parts);
		model.mPostRAScheduler = ParseNumber(ref parts) != 0;
		// Nothing has the number 0.
		model.mResources.Add(null);
		model.mDescriptions.Add(null);
	}

	/// The numbers of a list of items that all have the same count of them.
	static List<int32> ParseItems(ref StringSplitEnumerator parts, List<int32> result)
	{
		result.Clear();
		let list = parts.GetNext().Value;
		if (list != "-")
		{
			for (let item in list.Split(',', ':'))
				result.Add((.)int.Parse(item).Value);
		}
		return result;
	}

	static MCProcResource ParseResource(StringView line)
	{
		var parts = line[2...].Split(' ');
		let result = new MCProcResource();
		result.mName = parts.GetNext();
		result.mNumUnits = ParseNumber(ref parts);
		result.mSuper = ParseNumber(ref parts);
		result.mBufferSize = ParseNumber(ref parts);
		let units = ParseItems(ref parts, scope .());
		result.mSubUnits = new .[units.Count];
		units.CopyTo(result.mSubUnits);
		return result;
	}

	static MCSchedClass ParseClass(StringView line)
	{
		var parts = line[2...].Split(' ');
		let result = new MCSchedClass();
		let items = scope List<int32>();
		if (line[0] == 'V')
		{
			ParseItems(ref parts, items);
			result.mVariants = new .[items.Count / 2];
			for (int i < result.mVariants.Count)
				result.mVariants[i] = (items[i * 2], items[i * 2 + 1]);
			return result;
		}
		result.mNumMicroOps = ParseNumber(ref parts);
		let flags = ParseNumber(ref parts);
		result.mBeginsGroup = (flags & 1) != 0;
		result.mEndsGroup = (flags & 2) != 0;
		ParseItems(ref parts, items);
		result.mWrites = new .[items.Count / 3];
		for (int i < result.mWrites.Count)
			result.mWrites[i] = .() { mResource = items[i * 3], mRelease = items[i * 3 + 1], mAcquire = items[i * 3 + 2] };
		ParseItems(ref parts, items);
		result.mLatencies = new .[items.Count / 2];
		for (int i < result.mLatencies.Count)
			result.mLatencies[i] = (items[i * 2], items[i * 2 + 1]);
		ParseItems(ref parts, items);
		result.mReadAdvances = new .[items.Count / 3];
		for (int i < result.mReadAdvances.Count)
			result.mReadAdvances[i] = (items[i * 3], items[i * 3 + 1], items[i * 3 + 2]);
		return result;
	}
}
