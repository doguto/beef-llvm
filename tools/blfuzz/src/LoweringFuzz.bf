// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using BeefLLVM.Target;

namespace blfuzz;

/// Checks the lowering of random vector operations for X86.
static class LoweringFuzz
{
	/// Arguments: x86lowering count seed [kind [features [all [select]]]]. With all, it writes the graphs of every case, with select also its
	/// instructions.
	public static int Run(String[] args)
	{
		let count = int.Parse(args[1]).GetValueOrDefault();
		let first = int.Parse(args[2]).GetValueOrDefault();
		let report = scope String();
		int failures = 0;
		if (args.Count == 3)
			failures = X86LoweringFuzz.RunAll(first, count, report);
		else
		{
			let kind = Enum.Parse<X86LoweringFuzz.Kind>(args[3]).Value;
			for (int seed = first; seed < first + count; seed++)
			{
				for (let features in X86LoweringFuzz.sFeatures)
				{
					if ((args.Count > 4) && (features != args[4]))
						continue;
					// The lowering ends the program for what it does not support, so say what comes.
					Console.WriteLine(scope $"case {seed} {features}");
					let instructions = scope String();
					if (!X86LoweringFuzz.Run(kind, features, seed, report, args.Count > 5, ((args.Count > 6) && (args[6] == "select")) ? instructions : null))
						failures++;
					if (args.Count > 5)
						Console.WriteLine(scope $"{seed}: {instructions}");
				}
			}
		}
		if (failures == 0)
			return 0;
		Console.Error.WriteLine(scope $"{report}{failures} failures");
		return 1;
	}
}
