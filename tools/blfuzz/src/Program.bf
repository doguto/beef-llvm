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
		Console.Error.WriteLine("usage: blfuzz <generator> <count> <seed> <out.ll> <out.expected>\n       blfuzz irsample");
		return 1;
	}
}
