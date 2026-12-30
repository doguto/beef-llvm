using System;

namespace bllc;

class Program
{
	public static int Main(String[] args)
	{
		if ((args.Count == 1) && (args[0] == "--version"))
		{
			Console.WriteLine("bllc (LLVM 22.1.8 port)");
			return 0;
		}
		Console.Error.WriteLine("usage: bllc --version");
		return 1;
	}
}
