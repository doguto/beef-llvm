// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/MisExpect.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Warns about llvm.expect if a profile says otherwise. Only with -pgo-warn-misexpect.
static class MisExpect
{
	public static readonly String[?] cOptions = .("pgo-warn-misexpect", "misexpect-tolerance");

	static bool IsEnabled(AnalysisManager analyses) =>
		analyses.HasFlag("pgo-warn-misexpect") || (analyses.HasFlag("pgo-warn-misexpect=true")) || (analyses.GetOption("pgo-warn-misexpect", 0) != 0);

	/// The weights of a profile are about to replace those that stand for llvm.expect.
	public static void CheckProfile(AnalysisManager analyses, Instruction inst, Span<uint64> profiled)
	{
		if (!IsEnabled(analyses) || !ProfData.HasOrigin(inst.GetMetadata((.)MDKind.Prof)))
			return;
		let expected = scope List<uint64>();
		if (ProfData.Extract(inst, expected))
			Verify(analyses, inst, profiled, expected);
	}

	/// The weights for llvm.expect are about to replace those of a profile.
	public static void CheckExpectation(AnalysisManager analyses, Instruction inst, Span<uint64> expected)
	{
		let profiled = scope List<uint64>();
		if (IsEnabled(analyses) && ProfData.Extract(inst, profiled))
			Verify(analyses, inst, profiled, expected);
	}

	static void Verify(AnalysisManager analyses, Instruction inst, Span<uint64> profiled, Span<uint64> expected)
	{
		uint64 likely = 0, unlikely = uint32.MaxValue, total = 0;
		int likeliest = 0;
		for (let weight in expected)
		{
			if (likely < weight)
			{
				likely = weight;
				likeliest = @weight.Index;
			}
			unlikely = Math.Min(unlikely, weight);
		}
		for (let weight in profiled)
			total += weight;
		let count = profiled[likeliest];
		var threshold = BranchProbability.Get(likely, likely + unlikely * (uint64)(profiled.Length - 1)).Scale(total);
		let tolerance = Math.Clamp(analyses.GetOption("misexpect-tolerance", 0), 0, 99);
		if (tolerance > 0)
			threshold = (uint64)((double)threshold * (1.0 - (double)tolerance / 100.0));
		if (count >= threshold)
			return;

		// The place of the condition says more than that of the branch.
		let location = ((inst.mOpcode != .Select) ? ((inst.GetOperand(0) as Instruction) ?? inst) : inst).DebugLoc;
		let text = scope String();
		if (location != null)
		{
			StringView file = location.ScopeNode?.File?.GetString("filename") ?? "";
			let line = DebugInfo.GetNumber(location, "line"), column = DebugInfo.GetNumber(location, "column");
			text.AppendF($"{file}:{line}:{column}");
		}
		else
			text.Append("<unknown>:0:0");
		let percentage = scope String();
		((double)count / (double)total * 100).ToString(percentage, "F2", null);
		Console.Error.WriteLine($"warning: {text}: {percentage}% ({count} / {total})");
	}
}
