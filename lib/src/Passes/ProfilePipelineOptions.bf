// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/PGOOptions.h and its options in llvm/tools/opt/NewPMDriver.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Transforms.Instrumentation;

namespace BeefLLVM.Passes;

/// How the default pipelines make or use profiles
class ProfilePipelineOptions
{
	public enum Action { None, Instrument, UseCounters, UseSamples }

	public static readonly String[?] cOptions = .("pgo-kind", "cspgo-kind", "profile-file", "cs-profilegen-file", "profile-remapping-file",
		"memory-profile-file", "pgo-cold-func-opt", "debug-info-for-profiling", "pseudo-probe-for-profiling", "disable-preinline", "preinline-threshold",
		"enable-post-pgo-loop-rotation", "enable-sampled-instrumentation", "enable-npm-pgo-inline-deferral");

	public Action mAction;
	/// A second set of counters after inlining
	public Action mContextAction;
	public String mFile = new .() ~ delete _;
	public String mMemoryFile = new .() ~ delete _;
	public String mContextFile = new .() ~ delete _;
	public String mColdAttribute = new .("default") ~ delete _;
	public bool mNeedsDiscriminators, mHasProbes, mSamples, mInlinesFirst, mRotates, mDefers;
	public int mInlineThreshold;

	/// Null if the options do not ask for profiles. An error describes the problem.
	public static ProfilePipelineOptions Create(AnalysisManager analyses, String error)
	{
		StringView Get(StringView name) => PGOOptions.TryGet(analyses, name, let value) ? value : "";
		bool Is(StringView name, bool fallback = false) => PGOOptions.Is(analyses, name, fallback);

		Action action = .None;
		switch (Get("pgo-kind"))
		{
		case "", "nopgo":
		case "pgo-instr-gen-pipeline": action = .Instrument;
		case "pgo-instr-use-pipeline": action = .UseCounters;
		case "pgo-sample-use-pipeline": action = .UseSamples;
		default:
			error.AppendF($"for the -pgo-kind option: Cannot find option named '{Get("pgo-kind")}'!");
			return null;
		}
		let hasMemory = !Get("memory-profile-file").IsEmpty;
		bool exists = (action != .None) || hasMemory || Is("debug-info-for-profiling") || Is("pseudo-probe-for-profiling");
		Action contextAction = .None;
		switch (Get("cspgo-kind"))
		{
		case "", "nocspgo":
		case "cspgo-instr-gen-pipeline":
			contextAction = .Instrument;
			if (Get("cs-profilegen-file").IsEmpty)
				error.Append("CSInstrGen needs to specify CSProfileGenFile");
			exists = true;
		case "cspgo-instr-use-pipeline":
			contextAction = .UseCounters;
			if (!exists)
				error.Append("CSInstrUse needs to be together with InstrUse");
		default: error.AppendF($"for the -cspgo-kind option: Cannot find option named '{Get("cspgo-kind")}'!");
		}
		if ((contextAction != .None) && ((action == .Instrument) || (action == .UseSamples)))
			error.Set("CSPGOKind cannot be used with IRInstr or SampleUse");
		if (!error.IsEmpty || !exists)
			return null;
		if (!Get("profile-remapping-file").IsEmpty && (action == .UseCounters))
		{
			error.Append("remapping of names in instrumentation profiles is not supported yet");
			return null;
		}

		let result = new ProfilePipelineOptions();
		result.mAction = action;
		result.mContextAction = contextAction;
		if (action != .None)
			result.mFile.Set(Get("profile-file"));
		if (hasMemory)
			result.mMemoryFile.Set(Get("memory-profile-file"));
		result.mContextFile.Set(Get("cs-profilegen-file"));
		if (!Get("pgo-cold-func-opt").IsEmpty)
			result.mColdAttribute.Set(Get("pgo-cold-func-opt"));
		// Upstream looks at these two only without a profile.
		result.mHasProbes = (action == .None) && Is("pseudo-probe-for-profiling");
		result.mNeedsDiscriminators = (action == .UseSamples) || ((action == .None) && Is("debug-info-for-profiling"));
		result.mSamples = Is("enable-sampled-instrumentation");
		result.mInlinesFirst = !Is("disable-preinline");
		result.mInlineThreshold = (int32)PGOOptions.Number(analyses, "preinline-threshold", 75);
		result.mRotates = Is("enable-post-pgo-loop-rotation", true);
		result.mDefers = Is("enable-npm-pgo-inline-deferral", true);
		return result;
	}
}
