// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Target;

namespace bllc;

/// Hidden options that look into instruction selection, for tests:
///   -isel-check   checks the graphs that SelectionDAGBuilder makes of each function
///   -isel-dump    also prints them
///   -isel-combine checks them after the first run of the combiner; behind another option, that one looks at those graphs
///   -isel-names   selects instructions and prints their names, with a bar between blocks
///   -isel-ir      runs the passes before selection and prints the LLVM IR
///   -isel-mir     selects instructions and prints the machine IR, without the LLVM IR
///   -isel-run     runs main on the graphs and returns its result
/// One of them comes first. After it, llc's options -mtriple, -mcpu, -mattr, -relocation-model, -code-model, -O, -disable-lsr and -disable-select-optimize are known.
class SelectionTool
{
	enum Mode
	{
		case None, Check, Dump, IR, MIR, Names, Run;
	}

	Mode mMode;
	bool mCombine;
	/// The IR comes from upstream's last pass before selection.
	bool mIsPrepared;
	static bool sDump = Environment.GetEnvironmentVariable("ISEL_DUMP", scope .()) case .Ok;
	String mTriple = new .() ~ delete _;
	String mCPU = new .() ~ delete _;
	String mFeatures = new .() ~ delete _;
	RelocModel mRelocModel = .Static;
	CodeModel mCodeModel = .Small;
	CodeGenOptLevel mOptLevel = .Default;
	/// Which function with a body is the first to compile. What bllc does not support ends it, so another run goes on behind it.
	int mFirstFunction;
	/// Options of llc that say which passes run before selection.
	List<String> mPassOptions = new .() ~ DeleteContainerAndItems!(_);

	public bool mIsActive => mMode != .None;

	public bool ParseOption(StringView arg)
	{
		if (mMode != .None)
		{
			let equals = arg.IndexOf('=');
			let value = (equals < 0) ? StringView() : arg.Substring(equals + 1);
			switch ((equals < 0) ? arg : arg.Substring(0, equals))
			{
			case "-isel-combine": mCombine = true;
			case "-isel-prepared": mIsPrepared = true;
			case "-isel-first": mFirstFunction = int.Parse(value).GetValueOrDefault();
			case "-mtriple":
				mTriple.Set(value);
				// llc fills in a vendor that is left out.
				if (value.StartsWith("x86_64-linux"))
					mTriple.Insert("x86_64-".Length, "unknown-");
			case "-mcpu": mCPU.Set(value);
			case "-mattr": mFeatures.Set(value);
			case "-relocation-model": mRelocModel = (value == "pic") ? .PIC : .Static;
			case "-code-model": mCodeModel = (value == "large") ? .Large : ((value == "medium") ? .Medium : ((value == "kernel") ? .Kernel : .Small));
			case "-disable-lsr", "-disable-select-optimize": mPassOptions.Add(new .(arg.Substring(1)));
			case "-O0": mOptLevel = .None;
			case "-O1": mOptLevel = .Less;
			case "-O2": mOptLevel = .Default;
			case "-O3": mOptLevel = .Aggressive;
			default: return false;
			}
			return true;
		}
		switch (arg)
		{
		case "-isel-check": mMode = .Check;
		case "-isel-combine":
			mMode = .Check;
			mCombine = true;
		case "-isel-dump": mMode = .Dump;
		case "-isel-ir": mMode = .IR;
		case "-isel-mir": mMode = .MIR;
		case "-isel-names": mMode = .Names;
		case "-isel-run": mMode = .Run;
		default: return false;
		}
		return true;
	}

	public int Run(Module module, AnalysisManager analyses)
	{
		// What a function is compiled for comes from its module.
		if (!mTriple.IsEmpty)
			module.mTargetTriple.Set(mTriple);
		if (module.mTargetTriple.IsEmpty)
			module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		let context = X86MCTargetDesc.CreateContext();
		defer delete context;
		let machine = scope X86ELFMachine(module);
		machine.mRelocModel = mRelocModel;
		machine.mCodeModel = mCodeModel;
		machine.mOptLevel = mOptLevel;
		let output = scope String();
		let errors = scope String();
		let functions = scope Dictionary<IRFunction, GraphFunction>();
		defer { for (let func in functions.Values) delete func; }
		GraphFunction current = null;
		var writer = (mMode == .MIR) ? AsmWriter.ForModule(module) : null;
		defer { delete writer; }
		bool Inspect(SelectionDAG dag, MachineBasicBlock block)
		{
			if ((mMode == .Names) || (mMode == .MIR))
				return false;
			if (mCombine)
			{
				let func = block.mFunc.mSource;
				dag.Combine(.BeforeLegalizeTypes, func.HasFnAttribute(.OptimizeNone) ? null : analyses.Get<AAResults>(func), dag.mOptLevel);
			}
			if ((mMode == .Dump) || sDump)
			{
				output.AppendF($"\n{dag.Source.mName}, bb.{block.mNumber}: ");
				scope SelectionDAGDumper(dag, output).Run();
			}
			current?.Add(dag, block);
			let found = scope String();
			scope SelectionDAGChecker(dag, found).Run();
			if (!found.IsEmpty)
				errors.AppendF($"{dag.Source.mName}, bb.{block.mNumber}: {found}");
			return true;
		}
		void Print(MachineFunction func)
		{
			current?.Finish(func);
			if (mMode == .MIR)
				MIRPrinter.PrintFunction(func, writer, output, true);
			if (mMode != .Names)
				return;
			output.Append(func.mSource.mName ?? "");
			for (var block = func.FirstBlock; block != null; block = block.mNext)
			{
				output.Append(" |");
				for (let inst in block.Instructions)
					output.Append(" ", func.mInstrInfo.GetName(inst.Opcode));
			}
			output.Append('\n');
		}
		analyses.mMachine = machine;
		for (let name in mPassOptions)
			analyses.SetFlag(name);
		if (!mIsPrepared)
			X86SelectDAG.PrepareModule(module, analyses);
		// Library functions may be added on the way.
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
		{
			if ((func.mFirst == null) || (func.mLinkage == .AvailableExternally) || (mFirstFunction-- > 0))
				continue;
			SetAttributes(func);
			if (!mIsPrepared)
				X86SelectDAG.PrepareIR(func, analyses, mOptLevel);
			if (!mIsPrepared && (writer != null))
			{
				// The passes change what gets which number.
				delete writer;
				writer = AsmWriter.ForModule(module);
			}
			if (mMode == .IR)
			{
				analyses.Clear();
				continue;
			}
			if (mMode == .Run)
			{
				current = new .(func);
				functions[func] = current;
			}
			X86SelectDAG.Run(func, context, machine, analyses, scope => Print, scope => Inspect);
			analyses.Clear();
			Console.Write(output);
			output.Clear();
		}
		if (mMode == .IR)
		{
			// What the selection gets.
			module.ToString(output);
			Console.Write(output);
		}
		if (errors.IsEmpty)
			return (mMode == .Run) ? scope GraphInterpreter(module, functions).Run() : 0;
		Console.Error.Write(errors);
		return Program.Fail("wrong graphs");
	}

	/// The attributes of the function win over the processor, and the given features over the function's.
	void SetAttributes(IRFunction func)
	{
		if (!mCPU.IsEmpty && !func.HasFnAttribute("target-cpu"))
			func.AddFnAttr("target-cpu", mCPU);
		if (mFeatures.IsEmpty)
			return;
		let features = scope String();
		if (let old = func.GetFnAttribute("target-features"))
			features.Append(old.mString);
		if (!features.IsEmpty)
			features.Append(',');
		for (let feature in mFeatures.Split(',', .RemoveEmptyEntries))
		{
			if (!features.IsEmpty && !features.EndsWith(','))
				features.Append(',');
			if (!feature.StartsWith('+') && !feature.StartsWith('-'))
				features.Append('+');
			features.Append(feature);
		}
		func.AddFnAttr("target-features", features);
	}
}
