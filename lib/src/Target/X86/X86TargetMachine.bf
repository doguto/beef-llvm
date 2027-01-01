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
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

static class X86TargetMachine
{
	/// The layout for x86-64.
	public const String cDataLayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

	/// Whether there is code generation for a triple.
	public static bool IsSupported(StringView triple)
	{
		if (triple.IsEmpty)
			return true;
		let arch = triple.Substring(0, (triple.IndexOf('-') < 0) ? triple.Length : triple.IndexOf('-'));
		let isI386 = (arch.Length == 4) && (arch[0] == 'i') && (arch[1] >= '3') && (arch[1] <= '9') && arch.EndsWith("86");
		if (!isI386 && (arch != "x86") && !arch.StartsWith("x86_64"))
			return false;
		for (let other in StringView[?]("apple", "darwin", "macos", "macho", "iamcu"))
		{
			if (triple.Contains(other))
				return false;
		}
		// Other systems do not have COFF files.
		let parsed = Triple(triple);
		return parsed.IsOSBinFormatCOFF || parsed.IsOSBinFormatELF || (!triple.Contains("windows") && !triple.Contains("uefi") && !triple.EndsWith("coff"));
	}

	/// Appends the data layout for a triple.
	public static void GetDataLayout(StringView triple, String layout)
	{
		let parsed = Triple(triple);
		if (parsed.IsOSBinFormatCOFF)
		{
			switch (X86MCTargetDesc.GetWidth(triple))
			{
			case .LP64: layout.Append("e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128");
			case .ILP32: layout.Append("e-m:w-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128");
			case .I386:
				// The stack is aligned to 32 bits, and long double to 128 bits only for the tools of Microsoft.
				layout.AppendF($"e-m:x-p:32:32-p270:32:32-p271:32:32-p272:64:64-{parsed.IsUEFI ? "i128:128-f64:32:64" : "i64:64-i128:128"}-f80:{parsed.IsWindowsMSVC ? 128 : 32}-n8:16:32-{parsed.IsUEFI ? "S128" : "a:0:32-S32"}");
			}
			return;
		}
		switch (X86MCTargetDesc.GetWidth(triple))
		{
		case .LP64: layout.Append(cDataLayout);
		case .ILP32: layout.Append("e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128");
		case .I386:
			if (parsed.IsWindows)
				layout.AppendF($"e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:{parsed.IsWindowsMSVC ? 128 : 32}-n8:16:32-a:0:32-S32");
			else
				layout.Append("e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128");
		}
	}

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
		if (module.mDataLayout.mText != GetDataLayout(triple, .. scope .()))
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
		let functions = scope List<IRFunction>();
		DeleteAndNullify!(machine.mRegisterUsage);
		if (machine.mOptions.mEnableIPRA)
		{
			// What a function calls must be finished before. Functions that nothing can call are not compiled at all.
			machine.mRegisterUsage = new .();
			scope CallGraph(module).ForEachSCC(scope [&] (nodes, hasCycle) =>
				{
					for (let node in nodes)
					{
						if (node.mFunc != null)
							functions.Add(node.mFunc);
					}
				});
		}
		else
			functions.AddRange(module.mFunctions.GetEnumerator());
		// The functions that passes add, with their numbers.
		let added = scope List<IRFunction>();
		let addedNumbers = scope List<int>();
		// If the outliner runs, all functions stay until it is finished, together with the passes behind it.
		let outlines = (machine.mOptLevel != .None) && (CodeGenTuning.sOutlinerMode != .Default) && (CodeGenTuning.sOutlinerMode != .Never);
		let owner = scope MachineModuleInfo(module, context, new (func) => new X86CodeGenSubtarget(func, machine));
		let waiting = scope List<(MachineFunction mFunc, MachinePassManager mPasses)>();
		defer
		{
			for (let entry in waiting)
				delete entry.mPasses;
		}
		bool runsOutliner = false;
		// The sections of static data depend on all functions, so that no function can come out before the passes are done with all of them.
		let partitions = machine.mOptions.mPartitionsStaticData;
		let finished = scope List<MachineFunction>();
		DeleteAndNullify!(machine.mStaticData);

		void Complete(MachineFunction func, MachinePassManager passes)
		{
			if (!passes.Run(func))
				CodeGenError.Fatal(passes.mError);
			if (passes.Contains("x86-indirect-thunks"))
				X86IndirectThunks.AddFunctions(func, added);
			while (addedNumbers.Count < added.Count)
				addedNumbers.Add(number++);
			if (context.HadError)
				return;
			if (partitions)
				finished.Add(func);
			else
				consume(func);
		}

		void Generate(IRFunction source, int sourceNumber, bool isAdded)
		{
			machine.mPassRange?.Begin();
			X86SelectDAG.PrepareIR(source, analyses, machine);
			void Finish(MachineFunction func)
			{
				let passes = scope MachinePassManager() { mSourceAnalyses = analyses, mVerify = verify };
				if (!X86MachinePasses.AddPipeline(passes, machine))
					CodeGenError.Fatal(passes.mError);
				passes.Limit(machine);
				// The output does not ask, but others may be up to this.
				machine.RunsPass("x86-asm-printer");
				if (outlines)
				{
					let rest = new MachinePassManager();
					let runs = passes.SplitAtOutliner(rest);
					if (!isAdded)
					{
						runsOutliner = runs ?? false;
						waiting.Add((func, rest));
						if (!passes.Run(func))
							CodeGenError.Fatal(passes.mError);
						return;
					}
					passes.CopyPasses(rest);
					delete rest;
				}
				Complete(func, passes);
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
				if ((!isGlobal || !machine.mOptions.mGlobalISelAbort) && machine.RunsPass("x86-isel"))
				{
					if (known.Has(.FailedISel))
						CodeGenError.Fatal("the fallback from GlobalISel needs IR as input");
					MachinePassPrinting.PrintSelected(known);
				}
				Finish(known);
			}
			else
			{
				X86SelectDAG.Run(source, context, machine, analyses, scope [&] (func) =>
					{
						if (!machine.EnablesGlobalISel || !machine.mOptions.mGlobalISelAbort)
							MachinePassPrinting.PrintSelected(func);
						Finish(func);
					}, null, sourceNumber, (outlines || partitions) ? owner : null, verify);
			}
			analyses.Clear();
		}

		let lastKnown = module.mFunctions.IsEmpty ? null : module.mFunctions.Back;
		for (let source in functions)
		{
			if ((source.mFirst == null) || (source.mLinkage == .AvailableExternally))
				continue;
			Generate(source, number++, false);
			if (context.HadError)
				break;
		}
		// The exception handlers that passes over the IR have added.
		for (var i = module.mFunctions.IndexOf(lastKnown) + 1; (i < module.mFunctions.Count) && !context.HadError; i++)
		{
			let source = module.mFunctions[i];
			if ((source.mFirst != null) && !added.Contains(source))
				Generate(source, number++, false);
		}
		if (outlines && !context.HadError)
		{
			let all = scope List<MachineFunction>();
			for (let entry in waiting)
				all.Add(entry.mFunc);
			if (runsOutliner)
				MachineOutliner.Run(module, all, scope [&] (source) =>
					{
						let func = owner.GetOrCreate(source);
						func.mNumber = number++;
						return func;
					}, CodeGenTuning.sOutlinerMode, analyses);
			for (int i = waiting.Count; i < all.Count; i++)
				waiting.Add((all[i], new MachinePassManager()..CopyPasses(waiting[0].mPasses)));
			for (let entry in waiting)
			{
				machine.ResetTargetOptions(entry.mFunc.mSource);
				Complete(entry.mFunc, entry.mPasses);
				analyses.Clear();
				if (context.HadError)
					break;
			}
		}
		for (int i = 0; (i < added.Count) && !context.HadError; i++)
			Generate(added[i], addedNumbers[i], true);
		machine.mStaticData?.Annotate(module);
		for (let func in finished)
		{
			if (context.HadError)
				break;
			machine.ResetTargetOptions(func.mSource);
			consume(func);
		}
		if (CodeGenTuning.sPrintsRegisterUsage)
			machine.mRegisterUsage?.Print();
		if (let missing = machine.mPassRange?.Missing)
			CodeGenError.Fatal(scope $"the pass '{missing}' is not part of code generation");
	}

}
