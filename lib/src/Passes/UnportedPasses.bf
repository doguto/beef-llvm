// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the checks in front of passes that have nothing to do for most modules:
// llvm/lib/Transforms/Coroutines/{CoroEarly,CoroSplit,CoroElide,CoroCleanup,CoroAnnotationElide}.cpp, llvm/lib/Transforms/IPO/OpenMPOpt.cpp,
// llvm/lib/Transforms/Instrumentation/AllocToken.cpp, llvm/lib/Transforms/Utils/RelLookupTableConverter.cpp,
// llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Passes;

/// Passes that are not ported apart from the check whether they have anything to do. If they do, the run fails.
static class UnportedPasses
{
	static bool HasFunctionWithPrefix(Module module, StringView prefix)
	{
		for (let func in module.mFunctions)
		{
			if (func.Name.StartsWith(prefix))
				return true;
		}
		return false;
	}

	/// Whether a constant table of pointers to constants is only read by index
	static bool HasLookupTable(Module module)
	{
		for (let global in module.mGlobals)
		{
			if (global.IsDeclaration || !global.mIsConstant || !global.HasOneUse || !global.mLinkage.IsLocal)
				continue;
			let gep = global.mUseList.mUser as GetElementPtrInst;
			if ((gep == null) || !gep.HasOneUse)
				continue;
			let load = gep.mUseList.mUser as Instruction;
			if ((load?.mOpcode == .Load) && load.HasOneUse && load.mType.IsPointer)
				return true;
		}
		return false;
	}

	/// Relative tables are only used in position independent code, which is what opt generates for these systems.
	static bool BuildsRelativeTables(Module module)
	{
		let triple = Triple(module.mTargetTriple);
		return (triple.IsX86_64) && (triple.IsDarwin || triple.IsWindows);
	}

	public static bool HasWork(StringView pass, Module module)
	{
		switch (pass)
		{
		case "coro-early", "coro-cleanup", "coro-split", "coro-elide", "coro-annotation-elide":
			if (HasFunctionWithPrefix(module, "llvm.coro."))
				return true;
			for (let func in module.mFunctions)
			{
				if (func.IsPresplitCoroutine || func.Name.EndsWith(".noalloc"))
					return true;
			}
			return false;
		case "openmp-opt", "openmp-opt-cgscc": return module.GetModuleFlagMetadata("openmp") != null;
		case "alloc-token":
			if (HasFunctionWithPrefix(module, "llvm.alloc.token."))
				return true;
			for (let func in module.mFunctions)
			{
				if (func.HasFnAttribute(.SanitizeAllocToken))
					return true;
			}
			return false;
		case "rel-lookup-table-converter": return BuildsRelativeTables(module) && HasLookupTable(module);
		// It needs to know that a function is hot.
		case "chr": return module.GetModuleFlagMetadata("ProfileSummary") != null;
		default: return true;
		}
	}
}

class UnportedModulePass : ModulePass
{
	String mName ~ delete _;

	public this(StringView name) { mName = new .(name); }

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (UnportedPasses.HasWork(mName, module))
			analyses.ReportUnsupported(scope $"{mName} for this module");
		return .All();
	}
}

class UnportedCGSCCPass : CGSCCPass
{
	String mName ~ delete _;

	public this(StringView name) { mName = new .(name); }

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		if (UnportedPasses.HasWork(mName, scc.mNodes[0].mFunc.mModule))
			analyses.ReportUnsupported(scope $"{mName} for this module");
		return .All();
	}
}

class UnportedFunctionPass : FunctionPass
{
	String mName ~ delete _;

	public this(StringView name) { mName = new .(name); }

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (UnportedPasses.HasWork(mName, func.mModule))
			analyses.ReportUnsupported(scope $"{mName} for this module");
		return .All();
	}
}

/// invalidate<should-not-run-function-passes>
class AllowFunctionPassesPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		analyses.Abandon<ShouldNotRunFunctionPasses>(func);
		return .All();
	}
}

/// invalidate<aa>: the next pass that asks for alias analyses gets those that are available by then.
class InvalidateAAPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		analyses.Abandon<AAResults>(func);
		return .All();
	}
}

/// slp-vectorizer: the run fails unless it is switched off.
class UnportedSLPVectorizerPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (analyses.GetOption("vectorize-slp", 1) != 0)
			analyses.ReportUnsupported("slp-vectorizer");
		return .All();
	}
}
