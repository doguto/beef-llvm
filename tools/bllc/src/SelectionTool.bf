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
/// One of them comes first. The options for the target apply as usual.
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
	/// Machine passes that run after selection.
	String mPasses = new .() ~ delete _;
	static bool sDump = Environment.GetEnvironmentVariable("ISEL_DUMP", scope .()) case .Ok;
	CodeGenFlags mFlags;
	/// Which function with a body is the first to compile. What bllc does not support ends it, so another run goes on behind it.
	int mFirstFunction;

	public this(CodeGenFlags flags)
	{
		mFlags = flags;
	}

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
			case "-isel-passes": mPasses.Set(value);
			case "-isel-first": mFirstFunction = int.Parse(value).GetValueOrDefault();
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
		let machine = mFlags.CreateMachine(module);
		defer delete machine;
		let context = X86MCTargetDesc.CreateContext(false, X86MCTargetDesc.GetWidth(module.mTargetTriple));
		defer delete context;
		let output = scope String();
		let errors = scope String();
		if (!mPasses.IsEmpty)
			X86MachinePasses.Register();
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
			if (!mPasses.IsEmpty)
			{
				let passes = scope MachinePassManager() { mSourceAnalyses = analyses };
				for (let name in mPasses.Split(','))
					passes.Add(name);
				if (!passes.mError.IsEmpty || !passes.Run(func))
					CodeGenError.Fatal(passes.mError);
			}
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
		mFlags.SetPassOptions(analyses);
		if (!mIsPrepared)
			X86SelectDAG.PrepareModule(module, analyses, machine);
		// Library functions may be added on the way.
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
		{
			if ((func.mFirst == null) || (func.mLinkage == .AvailableExternally) || (mFirstFunction-- > 0))
				continue;
			if (!mIsPrepared)
				X86SelectDAG.PrepareIR(func, analyses, machine);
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
}
