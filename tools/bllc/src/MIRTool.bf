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
using BeefLLVM.Target;

namespace bllc;

/// Reads machine IR, runs machine passes and writes machine IR.
class MIRTool
{
	/// The settings of llc without options.
	class Machine : TargetMachine
	{
	}

	/// Reads machine IR whatever the name of the input is.
	public bool mIsMIR;
	public bool mHasOptions;
	bool mSimplify;
	bool mWithCallSites;
	bool mHasPasses;
	StringView mCPU;
	/// Replaces the triple of the module.
	StringView mTriple;
	String mFeatures = new .() ~ delete _;
	String mPassNames = new .() ~ delete _;
	MachinePassManager mPasses = new .() ~ delete _;

	/// Returns false if the option is for something else.
	public bool ParseOption(StringView arg)
	{
		switch (arg)
		{
		case "-x=mir":
			mIsMIR = true;
			return true;
		case "-simplify-mir": mSimplify = true;
		case "-verify-machineinstrs": mPasses.mVerify = true;
		case "-emit-call-site-info", "-emit-callgraph-section": mWithCallSites = true;
		default:
			if (arg.StartsWith("-run-pass="))
			{
				mHasPasses = true;
				mPassNames.Append(mPassNames.IsEmpty ? "" : ",", arg.Substring(10));
			}
			else if (arg.StartsWith("-mtriple="))
				mTriple = arg.Substring(9);
			else if (arg.StartsWith("-mcpu="))
				mCPU = arg.Substring(6);
			else if (arg.StartsWith("-mattr="))
				mFeatures.Append(mFeatures.IsEmpty ? "" : ",", arg.Substring(7));
			else
				return false;
		}
		mHasOptions = true;
		return true;
	}

	/// What the options say holds for functions that do not say anything themselves.
	void SetAttributes(IRFunction func)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(func.mAttributes.mFn);
		if (!mCPU.IsEmpty && (builder.Get("target-cpu") == null))
			Set(builder, "target-cpu", mCPU);
		if (!mFeatures.IsEmpty)
		{
			let old = builder.Get("target-features");
			let features = scope String();
			if ((old != null) && !old.mString.IsEmpty)
				features.Append(old.mString, ",");
			features.Append(mFeatures);
			Set(builder, "target-features", features);
		}
		func.mAttributes.mFn = builder.Build(func.mModule.mContext);
	}

	static void Set(AttrBuilder builder, StringView key, StringView value)
	{
		builder.Remove(key);
		builder.Add(new IRAttribute(key, value));
	}

	public int Run(StringView source, StringView name, StringView output)
	{
		if (!mHasPasses)
			return Program.Fail("machine IR as input needs -run-pass");
		for (let pass in mPassNames.Split(','))
		{
			if (!mPasses.Add(pass))
				return Program.Fail(mPasses.mError);
		}
		let context = scope Context() { mMergesDebugTypes = false };
		let error = scope String();
		let parser = scope MIRParser(context, source, (name == "-") ? "<stdin>" : name, error) { mWithCallSites = mWithCallSites, mOnCreateFunction = new => SetAttributes };
		if (!(parser.ParseModule(X86TargetMachine.cDataLayout) case .Ok(let module)))
			return Program.Fail(error);
		if (!mTriple.IsEmpty)
		{
			module.mTargetTriple.Clear();
			for (let part in mTriple.Split('-'))
			{
				if (@part.MatchIndex > 0)
					module.mTargetTriple.Append('-');
				module.mTargetTriple.Append(part.IsEmpty ? "unknown" : part);
			}
		}
		if (!X86TargetMachine.IsSupported(module.mTargetTriple))
			return Program.Fail(scope $"target '{module.mTargetTriple}' is not supported yet");
		for (let func in module.mFunctions)
			SetAttributes(func);
		let machineContext = X86MCTargetDesc.CreateContext();
		defer delete machineContext;
		let machine = scope Machine();
		machine.mTriple.Set(module.mTargetTriple);
		let functions = scope MachineModuleInfo(module, machineContext, new (func) => new X86CodeGenSubtarget(func, machine));
		if (!parser.ParseFunctions(functions))
			return Program.Fail(error);

		let analyses = scope AnalysisManager();
		// Passes that run on their own get no more in upstream.
		analyses.mAliasAnalyses = new List<String>()..Add(new String("basic-aa"));
		mPasses.mSourceAnalyses = analyses;
		let text = scope String();
		let finished = scope System.Collections.List<MachineFunction>();
		for (let source in module.mFunctions)
		{
			if (source.IsDeclaration || (source.mLinkage == .AvailableExternally))
				continue;
			let func = functions.GetOrCreate(source);
			if (!mPasses.Run(func))
				return Program.Fail(mPasses.mError);
			finished.Add(func);
		}
		if (mPasses.mPrints)
			// Passes like print<live-intervals> are for what they print.
			text.Append(mPasses.mOutput);
		else
		{
			MIRPrinter.PrintModule(module, text);
			let writer = AsmWriter.ForModule(module);
			defer delete writer;
			for (let func in finished)
				MIRPrinter.PrintFunction(func, writer, text, mSimplify);
		}
		if (output == "-")
			Console.Write(text);
		else if (File.WriteAllText(output, text) case .Err)
			return Program.Fail(scope $"cannot write '{output}'");
		return 0;
	}
}
