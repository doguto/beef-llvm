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

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		for (let pass in mPasses)
		{
			let preserved = pass.Run(func, analyses);
			analyses.Invalidate(func, preserved);
			delete preserved;
		}
		// Whatever is still cached is valid.
		return .All();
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
			delete preserved;
		}
		return .All();
	}
}

/// Runs a function pass on every function with a body.
class FunctionToModuleAdaptor : ModulePass
{
	FunctionPass mPass ~ delete _;

	public this(FunctionPass pass)
	{
		mPass = pass;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			let preserved = mPass.Run(func, analyses);
			analyses.Invalidate(func, preserved);
			delete preserved;
		}
		return .All();
	}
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

/// Prints an analysis: print<domtree> and so on. Output goes to stderr as upstream's.
class PrintAnalysisPass<T> : FunctionPass where T : class, IAnalysis<T>
{
	String mTitle ~ delete _;
	String mSuffix ~ delete _;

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
