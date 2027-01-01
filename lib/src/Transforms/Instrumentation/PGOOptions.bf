// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the options in llvm/lib/Transforms/Instrumentation/{PGOInstrumentation,IndirectCallPromotion,PGOMemOPSizeOpt,InstrProfiling}.cpp and
// llvm/lib/Analysis/IndirectCallPromotionAnalysis.cpp, and of the functions in llvm/lib/ProfileData/InstrProf.cpp that work on modules
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// What the command line says about profiles made by counters
static class PGOOptions
{
	public static readonly String[?] cOptions = .("pgo-test-profile-file", "pgo-test-profile-remapping-file", "disable-vp", "icp-max-annotations",
		"memop-max-annotations", "do-comdat-renaming", "pgo-warn-missing-function", "no-pgo-warn-mismatch", "no-pgo-warn-mismatch-comdat-weak",
		"pgo-instr-select", "pgo-instr-memop", "pgo-instrument-entry", "pgo-instrument-loop-entries", "pgo-function-entry-coverage", "pgo-block-coverage",
		"pgo-temporal-instrumentation", "pgo-fix-entry-count", "pgo-function-size-threshold", "pgo-critical-edge-threshold",
		"pgo-cold-instrument-entry-threshold", "pgo-treat-unknown-as-cold", "pgo-instrument-cold-function-only", "profile-correlate",
		"static-func-full-module-prefix", "static-func-strip-dirname-prefix", "enable-vtable-value-profiling", "enable-vtable-profile-use",
		"icp-max-num-vtables", "icp-vtable-percentage-threshold", "icp-max-num-vtable-last-candidate", "icp-ignored-base-types",
		"disable-icp", "icp-cutoff", "icp-csskip", "icp-allow-decls", "icp-allow-hot-only", "icp-allow-candidate-skip", "icp-lto", "icp-samplepgo",
		"icp-call-only", "icp-invoke-only", "icp-remaining-percent-threshold", "icp-total-percent-threshold", "icp-minimum-count-threshold", "icp-max-prom",
		"pgo-memop-count-threshold", "disable-memop-opt", "pgo-memop-percent-threshold", "pgo-memop-max-version", "pgo-memop-scale-count",
		"pgo-memop-optimize-memcmp-bcmp", "memop-value-prof-max-opt-size",
		"hash-based-counter-split", "runtime-counter-relocation", "vp-static-alloc", "vp-counters-per-site", "instrprof-atomic-counter-update-all",
		"atomic-counter-update-promoted", "atomic-first-counter", "conditional-counter-update", "do-counter-promotion", "max-counter-promotions-per-loop",
		"max-counter-promotions", "speculative-counter-promotion-max-exiting", "speculative-counter-promotion-to-loop", "iterative-counter-promotion",
		"skip-ret-exit-block", "sampled-instrumentation", "sampled-instr-period", "sampled-instr-burst-duration", "enable-name-compression");

	/// The option as it was given last, or false if it was not.
	public static bool TryGet(AnalysisManager analyses, StringView name, out StringView value)
	{
		value = default;
		if (analyses.HasFlag(name))
		{
			value = "true";
			return true;
		}
		let values = scope List<StringView>();
		analyses.GetOptionValues(name, values);
		if (values.IsEmpty)
			return false;
		value = values.Back;
		return true;
	}

	public static bool Is(AnalysisManager analyses, StringView name, bool fallback = false) =>
		TryGet(analyses, name, let value) ? ((value != "false") && (value != "0")) : fallback;

	public static uint64 Number(AnalysisManager analyses, StringView name, uint64 fallback)
	{
		if (!TryGet(analyses, name, let value))
			return fallback;
		if (value.StartsWith('-'))
			return (uint64)int64.Parse(value).GetValueOrDefault();
		return uint64.Parse(value).GetValueOrDefault();
	}

	// Names of functions in profiles

	public const String cVersionVariable = "__llvm_profile_raw_version";
	public const String cFileNameVariable = "__llvm_profile_filename";

	static StringView GetFileName(AnalysisManager analyses, GlobalObject global)
	{
		StringView file = global.mModule.mSourceFileName;
		var level = Is(analyses, "static-func-full-module-prefix", true) ? 0 : uint32.MaxValue;
		level = Math.Max(level, (.)Number(analyses, "static-func-strip-dirname-prefix", 0));
		if (level == 0)
			return file;
		int start = 0;
		for (let char in file.RawChars)
		{
			if (char != '/')
				continue;
			start = @char.Index + 1;
			if (--level == 0)
				break;
		}
		return file.Substring(start);
	}

	/// The name in profiles: that of a local symbol goes with the name of the file. The separator was a colon at first.
	public static void GetName(AnalysisManager analyses, GlobalObject global, bool isInLTO, String result, bool isOld = false)
	{
		StringView name = global.Name;
		if (name.StartsWith('\x01'))
			name.RemoveFromStart(1);
		if (isInLTO)
		{
			// Names may have been changed since they were put down.
			let kind = global.mModule.mContext.GetMDKind((global is IRFunction) ? "PGOFuncName" : "PGOName");
			if (let node = global.GetMetadata(kind))
				result.Append(((MDString)node.mOperands[0]).mString);
			else
				result.Append(name);
			return;
		}
		if (global.mLinkage.IsLocal)
		{
			let file = GetFileName(analyses, global);
			result.Append(file.IsEmpty ? "<unknown>" : file, isOld ? ":" : ";");
		}
		result.Append(name);
	}

	/// Puts down the name in the profile if it is another one.
	public static void AttachName(GlobalObject global, StringView name)
	{
		let context = global.mModule.mContext;
		let kind = context.GetMDKind((global is IRFunction) ? "PGOFuncName" : "PGOName");
		if ((global.Name != name) && (global.GetMetadata(kind) == null))
			global.SetMetadata(kind, context.GetTuple(context.GetMDString(name)));
	}

	/// The variable that stands for the function in calls of llvm.instrprof.*
	public static GlobalVariable CreateNameVariable(IRFunction func, StringView name)
	{
		var linkage = func.mLinkage;
		switch (linkage)
		{
		case .ExternalWeak: linkage = .LinkOnceAny;
		case .AvailableExternally: linkage = .LinkOnceODR;
		case .Internal, .External: linkage = .Private;
		default:
		}
		let variableName = scope String("__profn_", name);
		if (linkage.IsLocal)
		{
			for (var char in ref variableName.RawChars)
			{
				if ("-:;<>/\"'".Contains(char))
					char = '_';
			}
		}
		let text = func.mModule.mContext.GetString(name);
		let variable = func.mModule.AddGlobal(variableName, text.mType, true, linkage, text);
		if (!linkage.IsLocal)
			variable.mVisibility = .Hidden;
		return variable;
	}

	public static bool SupportsComdat(Module module) => !scope Triple(module.mTargetTriple).IsMachO;

	public static bool NeedsCounterComdat(GlobalObject global) =>
		(global.mComdat != null) || (SupportsComdat(global.mModule) && ((global.mLinkage == .ExternalWeak) || (global.mLinkage == .AvailableExternally)));

	/// The name of the function may get the hash of its body, so that different versions of it have different counters.
	public static bool CanRename(IRFunction func, bool checksAddress = false) =>
		!func.Name.IsEmpty && NeedsCounterComdat(func) && !(checksAddress && func.HasAddressTaken) && func.mLinkage.IsDiscardableIfUnused;

	/// The module counts for passes on IR, not for the frontend.
	public static bool HasIRFlag(Module module)
	{
		let variable = module.GetGlobalVariable(cVersionVariable);
		if ((variable == null) || variable.mLinkage.IsLocal)
			return false;
		if (variable.IsDeclaration)
			return true;
		let value = variable.Initializer as ConstantInt;
		return (value != null) && ((value.ZExtValue >> 56 & 1) != 0);
	}

	/// The runtime library writes the profile to this file.
	public static void CreateFileName(Module module, StringView file)
	{
		if (file.IsEmpty)
			return;
		let text = module.mContext.GetString(scope String(file)..Append('\0'));
		AddShared(module, cFileNameVariable, module.AddGlobal(cFileNameVariable, text.mType, true, .WeakAny, text));
	}

	/// Variables of which the program has only one
	public static void AddShared(Module module, StringView name, GlobalVariable variable)
	{
		variable.mVisibility = .Hidden;
		if (!SupportsComdat(module))
			return;
		variable.mLinkage = .External;
		variable.mComdat = module.GetOrAddComdat(name);
	}

	/// Counts as branch weights, made smaller if they are too large for 32 bits
	public static void SetWeights(AnalysisManager analyses, Instruction inst, Span<uint64> counts, uint64 max)
	{
		let scale = (max < uint32.MaxValue) ? 1 : max / uint32.MaxValue + 1;
		let weights = scope List<uint64>();
		for (let count in counts)
			weights.Add(count / scale);
		MisExpect.CheckProfile(analyses, inst, weights);
		ProfData.Set(inst, weights);
	}

	public static void Warn(StringView file, StringView message) => Console.Error.WriteLine($"warning: {file}: {message}");
}
