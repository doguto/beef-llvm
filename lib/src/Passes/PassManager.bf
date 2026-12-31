// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/PassManager.h and the pipeline syntax of llvm/lib/Passes/PassBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Passes;

abstract class FunctionPass
{
	/// Returns what is still valid; the caller frees it.
	public abstract PreservedAnalyses Run(IRFunction func, AnalysisManager analyses);

	/// Runs even on functions marked optnone.
	public virtual bool IsRequired => false;

	/// Runs the pass, unless the function opts out, and drops the analyses it invalidates.
	/// Returns whether it may have changed something.
	public bool RunAndInvalidate(IRFunction func, AnalysisManager analyses)
	{
		if (!IsRequired && func.mAttributes.HasFn(.OptimizeNone))
			return false;
		let preserved = Run(func, analyses);
		analyses.Invalidate(func, preserved);
		let changed = preserved.mIsModuleChanged;
		delete preserved;
		return changed;
	}
}

abstract class ModulePass
{
	/// Returns what is still valid for every function; the caller frees it.
	public abstract PreservedAnalyses Run(Module module, AnalysisManager analyses);
}

/// Runs passes one after another on a function.
class FunctionPassManager : FunctionPass
{
	public List<FunctionPass> mPasses = new .() ~ DeleteContainerAndItems!(_);
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		bool changed = false;
		for (let pass in mPasses)
			changed |= pass.RunAndInvalidate(func, analyses);
		// Whatever is still cached is valid.
		return .AllFunctions(changed);
	}
}

class ModulePassManager : ModulePass
{
	public List<ModulePass> mPasses = new .() ~ DeleteContainerAndItems!(_);

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		for (let pass in mPasses)
		{
			let preserved = pass.Run(module, analyses);
			for (let func in module.mFunctions)
				analyses.Invalidate(func, preserved);
			analyses.InvalidateModule(preserved);
			delete preserved;
		}
		return .All();
	}
}

/// Runs a function pass on every function with a body.
class FunctionToModuleAdaptor : ModulePass
{
	FunctionPass mPass ~ delete _;

	bool mEagerlyInvalidate;

	public this(FunctionPass pass, bool eagerlyInvalidate = false)
	{
		mPass = pass;
		mEagerlyInvalidate = eagerlyInvalidate;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			changed |= mPass.RunAndInvalidate(func, analyses);
			if (mEagerlyInvalidate)
				analyses.Invalidate(func, .None());
		}
		return .AllFunctions(changed);
	}
}

/// require<profile-summary>
class RequireProfileSummaryPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		analyses.GetProfileSummary(module, true);
		return .All();
	}
}

class NoOpModulePass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses) => .All();
}

/// Stops the program if the module is invalid.
class VerifierPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let problems = scope String();
		if (!Verifier.Verify(module, problems, let brokenDebugInfo) || brokenDebugInfo)
		{
			Console.Error.Write(problems);
			Runtime.FatalError("Broken module found, compilation aborted!");
		}
		return .All();
	}
}

/// Stops the program if the function is invalid.
class FunctionVerifierPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let problems = scope String();
		if (!Verifier.Verify(func, problems))
		{
			Console.Error.Write(problems);
			Runtime.FatalError("Broken function found, compilation aborted!");
		}
		return .All();
	}
}

/// Prints an analysis: print<domtree> and so on. Output goes to stderr as upstream's.
class PrintAnalysisPass<T> : FunctionPass where T : class, IAnalysis<T>
{
	String mTitle ~ delete _;
	String mSuffix ~ delete _;
	public override bool IsRequired => true;

	public this(StringView title, StringView suffix)
	{
		mTitle = new .(title);
		mSuffix = new .(suffix);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let text = scope String();
		text.AppendF($"{mTitle}{func.Name}{mSuffix}\n");
		analyses.Get<T>(func).ToString(text);
		Console.Error.Write(text);
		return .All();
	}
}

/// require<...>: computes an analysis if it is not cached.
class RequireAnalysisPass<T> : FunctionPass where T : class, IAnalysis<T>
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		analyses.Get<T>(func);
		return .All();
	}
}

class NoOpFunctionPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses) => .All();
}
