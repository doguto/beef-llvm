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
///   -isel-names   selects instructions and prints their names, with a bar between blocks
class SelectionTool
{
	enum Mode
	{
		case None, Check, Dump, Names;
	}

	Mode mMode;

	public bool mIsActive => mMode != .None;

	public bool ParseOption(StringView arg)
	{
		switch (arg)
		{
		case "-isel-check": mMode = .Check;
		case "-isel-dump": mMode = .Dump;
		case "-isel-names": mMode = .Names;
		default: return false;
		}
		return true;
	}

	public int Run(Module module, AnalysisManager analyses)
	{
		// What a function is compiled for comes from its module.
		if (module.mTargetTriple.IsEmpty)
			module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		let context = X86MCTargetDesc.CreateContext();
		defer delete context;
		let machine = scope X86ELFMachine(module);
		let output = scope String();
		let errors = scope String();
		bool Inspect(SelectionDAG dag, MachineBasicBlock block)
		{
			if (mMode == .Names)
				return false;
			if (mMode == .Dump)
			{
				output.AppendF($"\n{dag.Source.mName}, bb.{block.mNumber}: ");
				scope SelectionDAGDumper(dag, output).Run();
			}
			let found = scope String();
			scope SelectionDAGChecker(dag, found).Run();
			if (!found.IsEmpty)
				errors.AppendF($"{dag.Source.mName}, bb.{block.mNumber}: {found}");
			return true;
		}
		void Print(MachineFunction func)
		{
			if (mMode != .Names)
				return;
			output.Append(func.mSource.mName);
			for (var block = func.FirstBlock; block != null; block = block.mNext)
			{
				output.Append(" |");
				for (let inst in block.Instructions)
					output.Append(" ", func.mInstrInfo.GetName(inst.Opcode));
			}
			output.Append('\n');
		}
		for (let func in module.mFunctions)
		{
			if (func.mFirst != null)
				X86SelectDAG.Run(func, context, machine, analyses, scope => Print, scope => Inspect);
			analyses.Clear();
			Console.Write(output);
			output.Clear();
		}
		if (errors.IsEmpty)
			return 0;
		Console.Error.Write(errors);
		return Program.Fail("wrong graphs");
	}
}
