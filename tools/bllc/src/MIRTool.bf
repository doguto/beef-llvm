// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/tools/llc/llc.cpp for machine IR
using System;
using System.Collections;
using System.IO;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Target;
using BeefLLVM.TargetParser;

namespace bllc;

/// Reads machine IR, runs machine passes and writes machine IR.
class MIRTool
{
	/// Reads machine IR whatever the name of the input is.
	public bool mIsMIR;
	/// Whether there are options that only make sense if the input is machine IR.
	public bool mNeedsMIR;
	bool mSimplify;
	bool mWithCallSites;
	bool mHasPasses;
	CodeGenFlags mFlags;
	String mPassNames = new .() ~ delete _;
	MachinePassManager mPasses = new .() ~ delete _;

	public this(CodeGenFlags flags)
	{
		mFlags = flags;
	}

	/// Returns false if the option is for something else.
	public bool ParseOption(StringView arg)
	{
		switch (arg)
		{
		case "-x=mir":
			mIsMIR = true;
			return true;
		case "-x=ir": return true;
		case "-verify-machineinstrs=0", "-verify-machineinstrs=false":
			mPasses.mVerify = false;
			return true;
		case "-simplify-mir":
			mSimplify = true;
			return true;
		case "-verify-machineinstrs":
			mPasses.mVerify = true;
			return true;
		case "-emit-call-site-info", "-call-graph-section":
			mWithCallSites = true;
			return mFlags.ParseOption(arg);
		default:
			if (arg.StartsWith("--"))
				return ParseOption(arg.Substring(1));
			if (arg.StartsWith("-run-pass="))
			{
				mHasPasses = true;
				mPassNames.Append(mPassNames.IsEmpty ? "" : ",", arg.Substring(10));
			}
			else
				return false;
		}
		mNeedsMIR = true;
		return true;
	}

	/// Turns a module into assembly or an object, or into machine IR if the passes stop earlier. The parser has the functions that are machine code already, or it is null.
	public int Compile(Module module, StringView output, bool emitObject, AnalysisManager analyses, MIRParser parser = null)
	{
		let machine = mFlags.CreateMachine(module);
		defer delete machine;
		mFlags.SetPassOptions(analyses);
		let width = X86MCTargetDesc.GetWidth(module.mTargetTriple);
		Result<void> Generate(MCContext context, String error, delegate Result<void>(MachineModuleInfo) generate)
		{
			context.mHasLongNops32 = X86Subtarget.HasLongNops(mFlags.mCPU, mFlags.mFeatures);
			if (parser == null)
				return generate(null);
			if (!X86TargetMachine.IsSupported(module.mTargetTriple))
			{
				error.AppendF($"target '{module.mTargetTriple}' is not supported yet");
				return .Err;
			}
			let functions = scope MachineModuleInfo(module, context, new (func) => new X86CodeGenSubtarget(func, machine));
			return parser.ParseFunctions(functions) ? generate(functions) : .Err;
		}
		if (!mFlags.WritesMachineIR)
			return Program.EmitCode(emitObject, output, scope [&] (streamer, error) => Generate(streamer.mContext, error, scope [&] (functions) =>
				X86TargetMachine.EmitModule(module, machine, analyses, streamer, error, functions, mPasses.mVerify)), mFlags, width);
		let context = X86MCTargetDesc.CreateContext(false, width);
		defer delete context;
		let text = scope String(), error = scope String();
		let result = Generate(context, error, scope [&] (functions) =>
			X86TargetMachine.PrintMIR(module, machine, analyses, context, text, error, functions, mSimplify, mFlags.mIsDefaultTriple, mPasses.mVerify));
		return (result case .Ok) ? Write(text, output) : Program.Fail(error);
	}

	static int Write(StringView text, StringView output)
	{
		if (output == "-")
			Console.Write(text);
		else if (File.WriteAllText(output, text) case .Err)
			return Program.Fail(scope $"cannot write '{output}'");
		return 0;
	}

	public int Run(StringView source, StringView name, StringView output, bool emitObject, AnalysisManager sourceAnalyses, StringView pipeline)
	{
		if (!pipeline.IsEmpty)
		{
			// The new pass manager has the same names. Pipelines with levels are not for single passes.
			if (pipeline.Contains('('))
				return Program.Fail(scope $"the pipeline '{pipeline}' for machine IR is not supported yet");
			mHasPasses = true;
			mPassNames.Append(mPassNames.IsEmpty ? "" : ",", pipeline);
		}
		if (!mHasPasses)
		{
			let context = scope Context() { mMergesDebugTypes = false };
			let error = scope String();
			let parser = scope MIRParser(context, source, (name == "-") ? "<stdin>" : name, error) { mWithCallSites = mWithCallSites, mOnCreateFunction = new => mFlags.SetAttributes };
			if (!(parser.ParseModule(scope => mFlags.GetDataLayout) case .Ok(let module)))
				return Program.Fail(error);
			let result = Compile(module, output, emitObject, sourceAnalyses, parser);
			if (!error.IsEmpty)
				Console.Error.WriteLine(error);
			return result;
		}
		X86MachinePasses.Register();
		for (let pass in mPassNames.Split(','))
		{
			if (!mPasses.Add(pass))
				return Program.Fail(mPasses.mError);
		}
		let context = scope Context() { mMergesDebugTypes = false };
		let error = scope String();
		let parser = scope MIRParser(context, source, (name == "-") ? "<stdin>" : name, error) { mWithCallSites = mWithCallSites, mOnCreateFunction = new => mFlags.SetAttributes };
		if (!(parser.ParseModule(scope => mFlags.GetDataLayout) case .Ok(let module)))
			return Program.Fail(error);
		let machine = mFlags.CreateMachine(module);
		defer delete machine;
		if (!X86TargetMachine.IsSupported(module.mTargetTriple))
			return Program.Fail(scope $"target '{module.mTargetTriple}' is not supported yet");
		let machineContext = X86MCTargetDesc.CreateContext(false, X86MCTargetDesc.GetWidth(module.mTargetTriple));
		defer delete machineContext;
		let functions = scope MachineModuleInfo(module, machineContext, new (func) => new X86CodeGenSubtarget(func, machine));
		if (!parser.ParseFunctions(functions))
			return Program.Fail(error);

		let analyses = scope AnalysisManager();
		// Passes that run on their own get no more in upstream.
		analyses.mAliasAnalyses = new List<String>()..Add(new String("basic-aa"));
		mPasses.mSourceAnalyses = analyses;
		let text = scope String();
		let finished = scope System.Collections.List<MachineFunction>();
		// Everything behind the outliner has to wait for it.
		let rest = scope MachinePassManager();
		var runsOutliner = mPasses.SplitAtOutliner(rest);
		for (let source in module.mFunctions)
		{
			if (source.IsDeclaration || (source.mLinkage == .AvailableExternally))
				continue;
			let func = functions.GetOrCreate(source);
			if (!mPasses.Run(func))
				return Program.Fail(mPasses.mError);
			finished.Add(func);
		}
		while (runsOutliner != null)
		{
			MachineOutliner.Run(module, finished, scope (source) => functions.GetOrCreate(source), .Always, analyses);
			let next = scope:: MachinePassManager()..CopyPasses(rest);
			rest.ClearPasses();
			runsOutliner = next.SplitAtOutliner(rest);
			for (let func in finished)
			{
				if (!next.Run(func))
					return Program.Fail(next.mError);
			}
			mPasses.mOutput.Append(next.mOutput);
			mPasses.mPrints |= next.mPrints;
		}
		if (mPasses.mPrints)
			// Passes like print<live-intervals> are for what they print.
			text.Append(mPasses.mOutput);
		else
		{
			if (mFlags.mIsDefaultTriple)
				module.mTargetTriple.Clear();
			MIRPrinter.PrintModule(module, text);
			let writer = AsmWriter.ForModule(module);
			defer delete writer;
			for (let func in finished)
				MIRPrinter.PrintFunction(func, writer, text, mSimplify);
		}
		return Write(text, output);
	}
}
