// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CostModel.cpp
using System;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

/// print<cost-model>: the cost of each instruction, on stderr.
class CostModelPrinterPass : FunctionPass
{
	public const String[?] cFlags = .("cost-kind=throughput", "cost-kind=latency", "cost-kind=code-size", "cost-kind=size-latency", "cost-kind=all");

	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let target = analyses.Get<TargetTransformInfo>(func);
		TargetCostKind kind = .RecipThroughput;
		if (analyses.HasFlag("cost-kind=latency"))
			kind = .Latency;
		else if (analyses.HasFlag("cost-kind=code-size"))
			kind = .CodeSize;
		else if (analyses.HasFlag("cost-kind=size-latency"))
			kind = .SizeAndLatency;

		let showsAll = analyses.HasFlag("cost-kind=all");
		let writer = AsmWriter.ForFunction(func, null);
		defer delete writer;
		let text = scope String();
		text.AppendF($"Printing analysis 'Cost Model Analysis' for function '{func.Name}':\n");
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let cost = target.GetInstructionCost(inst, kind);
				text.Append("Cost Model: ");
				if (showsAll)
				{
					let size = target.GetInstructionCost(inst, .CodeSize);
					let latency = target.GetInstructionCost(inst, .Latency);
					let both = target.GetInstructionCost(inst, .SizeAndLatency);
					if ((cost == size) && (cost == latency) && (cost == both))
						text.AppendF($"Found costs of {cost}");
					else
						text.AppendF($"Found costs of RThru:{cost} CodeSize:{size} Lat:{latency} SizeLat:{both}");
					text.Append(" for: ");
					writer.WriteNumbered(inst, text);
					text.Append("\n");
					continue;
				}
				if (cost.IsValid)
					text.AppendF($"Found an estimated cost of {cost}");
				else
					text.Append("Invalid cost");
				text.Append(" for instruction: ");
				writer.WriteNumbered(inst, text);
				text.Append("\n");
			}
		}
		Console.Error.Write(text);
		return .All();
	}
}
