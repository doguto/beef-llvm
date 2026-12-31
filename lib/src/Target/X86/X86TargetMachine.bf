// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetMachine.cpp and llvm/lib/CodeGen/CodeGenTargetMachineImpl.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

static class X86TargetMachine
{
	public const String cDataLayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

	/// Whether there is code generation for a triple.
	public static bool IsSupported(StringView triple) => triple.IsEmpty || (triple.StartsWith("x86_64") && !triple.Contains("windows") && !triple.Contains("win32") &&
		!triple.Contains("darwin") && !triple.Contains("macos") && !triple.EndsWith("x32"));

	/// Compiles a module and sends the result to a streamer.
	public static Result<void> EmitModule(Module module, TargetMachine machine, AnalysisManager analyses, MCStreamer streamer, String error)
	{
		let triple = module.mTargetTriple;
		if (!IsSupported(triple))
		{
			error.AppendF($"target '{triple}' is not supported yet");
			return .Err;
		}
		if (module.mDataLayout.mText != cDataLayout)
		{
			error.AppendF($"data layout '{module.mDataLayout.mText}' does not fit the target");
			return .Err;
		}
		X86MachinePasses.Register();
		let context = streamer.mContext;
		X86SelectDAG.PrepareModule(module, analyses, machine);
		let printer = scope X86AsmPrinter(module, machine, streamer);
		printer.Begin();
		int number = 0;
		// Selection may declare functions of the library.
		let functions = scope List<IRFunction>(module.mFunctions.GetEnumerator());
		// The numbers of functions that passes add, which follow in functions.
		let added = scope List<IRFunction>();
		let addedNumbers = scope List<int>();
		for (int index = 0; index < functions.Count + added.Count; index++)
		{
			let isAdded = index >= functions.Count;
			let source = isAdded ? added[index - functions.Count] : functions[index];
			let sourceNumber = isAdded ? addedNumbers[index - functions.Count] : number;
			if ((source.mFirst == null) || (source.mLinkage == .AvailableExternally))
				continue;
			X86SelectDAG.PrepareIR(source, analyses, machine.mOptLevel);
			X86SelectDAG.Run(source, context, machine, analyses, scope [&] (func) =>
				{
					let passes = scope MachinePassManager() { mSourceAnalyses = analyses };
					if (!passes.Add((machine.mOptLevel == .None) ? X86MachinePasses.cFastPipelineName : X86MachinePasses.cPipelineName) || !passes.Run(func))
						CodeGenError.Fatal(passes.mError);
					X86IndirectThunks.AddFunctions(func, added);
					if (!context.HadError)
						printer.EmitFunction(func);
				}, null, sourceNumber);
			if (!isAdded)
				number++;
			while (addedNumbers.Count < added.Count)
				addedNumbers.Add(number++);
			analyses.Clear();
			if (context.HadError)
				break;
		}
		if (!context.HadError)
			printer.Finish();
		for (let message in context.Errors)
		{
			if (!error.IsEmpty)
				error.Append('\n');
			error.Append(message);
		}
		return error.IsEmpty ? .Ok : .Err;
	}
}
