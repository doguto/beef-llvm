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

	/// Compiles a module and sends the result to a streamer. machineInfo has functions that are machine code already, or it is null.
	public static Result<void> EmitModule(Module module, TargetMachine machine, AnalysisManager analyses, MCStreamer streamer, String error,
		MachineModuleInfo machineInfo = null, bool verify = false)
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
		let context = streamer.mContext;
		context.mRelaxesRelocations = machine.mOptions.mX86RelaxRelocations;
		X86SelectDAG.PrepareModule(module, analyses, machine);
		let printer = scope X86AsmPrinter(module, machine, streamer);
		printer.Begin();
		GenerateFunctions(module, machine, analyses, context, machineInfo, verify, scope [&] (func) => printer.EmitFunction(func));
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
	/// Runs the passes that machine.mPassRange chooses, which does not contain all, and prints the module and its functions as machine IR.
	public static Result<void> PrintMIR(Module module, TargetMachine machine, AnalysisManager analyses, MCContext context, String output, String error,
		MachineModuleInfo machineInfo, bool simplify, bool isDefaultTriple, bool verify)
	{
		if (!IsSupported(module.mTargetTriple))
		{
			error.AppendF($"target '{module.mTargetTriple}' is not supported yet");
			return .Err;
		}
		X86SelectDAG.PrepareModule(module, analyses, machine);
		let functions = scope String();
		GenerateFunctions(module, machine, analyses, context, machineInfo, verify, scope [&] (func) =>
			{
				let writer = AsmWriter.ForModule(module);
				defer delete writer;
				MIRPrinter.PrintFunction(func, writer, functions, simplify);
			});
		for (let message in context.Errors)
			error.Append(error.IsEmpty ? "" : "\n", message);
		if (!error.IsEmpty)
			return .Err;
		// Passes can change the module until the last function is finished.
		if (isDefaultTriple)
			module.mTargetTriple.Clear();
		MIRPrinter.PrintModule(module, output);
		output.Append(functions);
		return .Ok;
	}

	/// Turns IR into machine code, function by function. machineInfo has functions that are machine code already, or it is null.
	static void GenerateFunctions(Module module, TargetMachine machine, AnalysisManager analyses, MCContext context, MachineModuleInfo machineInfo, bool verify,
		delegate void(MachineFunction func) consume)
	{
		X86MachinePasses.Register();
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
			machine.mPassRange?.Begin();
			X86SelectDAG.PrepareIR(source, analyses, machine);
			void Finish(MachineFunction func)
			{
				let passes = scope MachinePassManager() { mSourceAnalyses = analyses, mVerify = verify };
				if (!X86MachinePasses.AddPipeline(passes, machine))
					CodeGenError.Fatal(passes.mError);
				passes.Limit(machine);
				if (!passes.Run(func))
					CodeGenError.Fatal(passes.mError);
				// The output does not ask, but others may be up to this.
				machine.RunsPass("x86-asm-printer");
				if (passes.Contains("x86-indirect-thunks"))
					X86IndirectThunks.AddFunctions(func, added);
				if (!context.HadError)
					consume(func);
			}
			if (let known = machineInfo?.Get(source))
			{
				machine.ResetTargetOptions(source);
				known.mNumber = sourceNumber;
				machine.RunsPass("stack-protector");
				let isGlobal = machine.EnablesGlobalISel;
				if (isGlobal)
				{
					machine.RunsPass("irtranslator");
					X86SelectDAG.FinishGlobalISel(known, machine, analyses, verify);
				}
				if (!isGlobal || !machine.mOptions.mGlobalISelAbort)
				{
					let selects = machine.RunsPass("x86-isel");
					if (selects && known.Has(.FailedISel))
						CodeGenError.Fatal("the fallback from GlobalISel needs IR as input");
				}
				Finish(known);
			}
			else
				X86SelectDAG.Run(source, context, machine, analyses, scope => Finish, null, sourceNumber, verify);
			if (!isAdded)
				number++;
			while (addedNumbers.Count < added.Count)
				addedNumbers.Add(number++);
			analyses.Clear();
			if (context.HadError)
				break;
		}
		if (let missing = machine.mPassRange?.Missing)
			CodeGenError.Fatal(scope $"the pass '{missing}' is not part of code generation");
	}

}
