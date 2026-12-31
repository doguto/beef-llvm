// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.IO;

namespace blfuzz;

/// Writes IR whose functions only fold constants, plus the results this library computes for them.
/// Folding the IR with upstream opt must give the same results.
class Program
{
	public static int Main(String[] args)
	{
		if ((args.Count == 1) && (args[0] == "irsample"))
		{
			let ir = scope String();
			IRSample.Print(ir);
			Console.Out.Write(ir);
			return 0;
		}
		if ((args.Count == 5) && (args[0] == "object"))
			return ObjectSample.Run(args[1], int32.Parse(args[2]).GetValueOrDefault(), args[3], args[4]) ? 0 : 1;
		if ((args.Count == 4) && (args[0] == "x86inst"))
		{
			let output = scope String();
			MCInstFuzz.Run(scope Random(int32.Parse(args[2]).GetValueOrDefault()), int32.Parse(args[1]).GetValueOrDefault(), output);
			if (File.WriteAllText(args[3], output) case .Ok)
				return 0;
			Console.Error.WriteLine("cannot write the output file");
			return 1;
		}
		if ((args.Count >= 3) && (args[0] == "x86lowering"))
			return LoweringFuzz.Run(args);
		if (args.Count == 5)
		{
			let count = int32.Parse(args[1]).GetValueOrDefault();
			let seed = int32.Parse(args[2]).GetValueOrDefault();
			let ir = scope String();
			let expected = scope String();
			let rand = scope Random(seed);
			switch (args[0])
			{
			case "apint": IntFuzz.Run(rand, count, ir, expected);
			case "apfloat": FloatFuzz.Run(rand, count, ir, expected);
			default:
				Console.Error.WriteLine($"unknown generator: {args[0]}");
				return 1;
			}
			if ((File.WriteAllText(args[3], ir) case .Ok) && (File.WriteAllText(args[4], expected) case .Ok))
				return 0;
			Console.Error.WriteLine("cannot write the output files");
			return 1;
		}
		Console.Error.WriteLine("usage: blfuzz <generator> <count> <seed> <out.ll> <out.expected>\n       blfuzz irsample\n       blfuzz x86inst <count> <seed> <out>\n       blfuzz x86lowering <count> <seed> [<kind> [<features> [all [select]]]]\n       blfuzz object program|various|random|mistake <seed> <out.s> <out.o>");
		return 1;
	}
}
