// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the checks in front of passes that have nothing to do for most modules:
// llvm/lib/Transforms/Coroutines/{CoroEarly,CoroSplit,CoroElide,CoroCleanup,CoroAnnotationElide}.cpp, llvm/lib/Transforms/IPO/OpenMPOpt.cpp,
// llvm/lib/Transforms/Instrumentation/AllocToken.cpp, llvm/lib/Transforms/Utils/RelLookupTableConverter.cpp,
// llvm/lib/Transforms/Vectorize/{LoopVectorize,SLPVectorizer,VectorCombine}.cpp, llvm/lib/Transforms/Scalar/{LoopDistribute,LoopLoadElimination}.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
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

/// The part of loop-vectorize, loop-distribute and loop-load-elim that brings loops into canonical form. The run fails if there may be a loop
/// that they would change beyond that.
class UnportedLoopTransformPass : FunctionPass
{
	public enum Kind { Vectorize, Distribute, LoadElim }

	Kind mKind;
	/// Upstream vectorizes other loops, too.
	bool mOnlyForced, mInDefaultPipeline;
	LoopInfo mLoops;
	DominatorTree mTree;
	AnalysisManager mAnalyses;

	public this(Kind kind, bool onlyForced = true, bool inDefaultPipeline = false)
	{
		mKind = kind;
		mOnlyForced = onlyForced;
		mInDefaultPipeline = inDefaultPipeline;
	}

	static void CollectLoops(Loop loop, List<Loop> loops)
	{
		loops.Add(loop);
		for (let inner in loop.mSubLoops)
			CollectLoops((Loop)inner, loops);
	}

	/// A value may get from a store to a load in a later iteration.
	static bool MayForwardStore(Loop loop)
	{
		if ((loop.Latch == null) || !loop.IsExiting(loop.Latch) || (loop.ExitingBlock == null))
			return false;
		let stored = scope HashSet<IRType>();
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Store)
					stored.Add(inst.GetOperand(0).mType);
			}
		}
		for (let block in loop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mOpcode == .Load) && stored.Contains(inst.mType))
					return true;
			}
		}
		return false;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLoops = analyses.Get<LoopInfo>(func);
		if (mLoops.mTopLevel.IsEmpty)
			return .All();
		mTree = analyses.Get<DominatorTree>(func);
		let evolution = analyses.Get<ScalarEvolution>(func);
		bool changed = false;
		if (mKind != .Distribute)
		{
			for (int i < mLoops.mTopLevel.Count)
				changed |= scope LoopSimplify(mTree, mLoops, analyses.Get<AssumptionCache>(func), false) { mEvolution = evolution }.Run(mLoops.mTopLevel[i]);
		}
		let loops = scope List<Loop>();
		for (let loop in mLoops.mTopLevel)
			CollectLoops(loop, loops);
		for (int i = loops.Count - 1; i >= 0; i--)
		{
			let loop = loops[i];
			if (!loop.mSubLoops.IsEmpty)
				continue;
			switch (mKind)
			{
			case .Distribute:
				if (loop.HasTrueOption("llvm.loop.distribute.enable"))
					analyses.ReportUnsupported("loop-distribute of loops that ask for it");
			case .LoadElim:
				if (MayForwardStore(loop))
					analyses.ReportUnsupported("loop-load-elim of loops with stores and loads");
			case .Vectorize:
				if (loop.HasTrueOption("llvm.loop.vectorize.enable"))
					analyses.ReportUnsupported("loop-vectorize of loops that ask for it");
				if (!mOnlyForced && !(mInDefaultPipeline && (analyses.GetOption("vectorize-loops", 1) == 0)))
					analyses.ReportUnsupported("loop-vectorize");
				if (!scope LoopBlocksDFS(loop, mLoops).HasIrreducibleCFG(mLoops))
					changed |= scope LCSSA(mTree, mLoops) { mEvolution = evolution }.Form(loop);
			}
		}
		return changed ? PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>().Preserve<ScalarEvolution>() : .All();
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
		// Others may use it.
		analyses.Clear(func);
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

/// vector-combine: it leaves functions without vectors alone. The run fails for others.
class UnportedVectorCombinePass : FunctionPass
{
	static bool HasVectors(Instruction inst)
	{
		if (inst.mType.IsVector)
			return true;
		for (int i < inst.NumOperands)
		{
			if (inst.GetOperand(i).mType.IsVector)
				return true;
		}
		return false;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let tree = analyses.Get<DominatorTree>(func);
		for (let block in func.Blocks)
		{
			if (!tree.IsReachable(block))
				continue;
			for (let inst in block.Instructions)
			{
				if (HasVectors(inst))
				{
					analyses.ReportUnsupported("vector-combine of functions with vectors");
					return .All();
				}
			}
		}
		return .All();
	}
}
