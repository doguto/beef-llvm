using System;
using System.IO;
using BeefLLVM.Analysis;
using BeefLLVM.AsmParser;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace bllc;

class Program
{
	static int Fail(StringView message)
	{
		Console.Error.WriteLine(scope $"bllc: error: {message}");
		return 1;
	}

	public static int Main(String[] args)
	{
		StringView input = "-", output = "-", passes = default;
		bool emitIR = false, verify = true;
		let analyses = scope AnalysisManager();
		for (int i < args.Count)
		{
			let arg = args[i];
			switch (arg)
			{
			case "--version":
				Console.WriteLine("bllc (LLVM 22.1.8 port)");
				return 0;
			case "-emit-llvm": emitIR = true;
			case "-disable-verify": verify = false;
			case "-o":
				if (++i == args.Count)
					return Fail("-o needs a file name");
				output = args[i];
			default:
				if (arg.StartsWith("-passes="))
				{
					passes = arg.Substring(8);
					break;
				}
				if (arg.StartsWith("-aa-pipeline="))
				{
					analyses.mAliasAnalyses = new .();
					for (let name in arg.Substring(13).Split(','))
					{
						if (name == "default")
						{
							DeleteContainerAndItems!(analyses.mAliasAnalyses);
							analyses.mAliasAnalyses = null;
							break;
						}
						if (!AAResults.IsKnownName(name))
							return Fail(scope $"alias analysis '{name}' is not supported yet");
						analyses.mAliasAnalyses.Add(new .(name));
					}
					break;
				}
				if ((arg.Length > 1) && PassBuilder.IsFlag(arg.Substring(1)))
				{
					analyses.SetFlag(arg.Substring(1));
					break;
				}
				if (arg.StartsWith('-') && (arg.Length > 1))
					return Fail(scope $"unknown option '{arg}'");
				input = arg;
			}
		}
		if (!emitIR)
			return Fail("only -emit-llvm is supported so far; usage: bllc -emit-llvm [-passes=pipeline] [-disable-verify] [-o output] [input.ll]");

		let source = scope String();
		if (input == "-")
		{
			let data = scope System.Collections.List<uint8>();
			let buffer = new uint8[65536];
			defer delete buffer;
			let stream = scope FileStream();
			stream.OpenStd(.In);
			while ((stream.TryRead(buffer) case .Ok(let count)) && (count > 0))
				data.AddRange(buffer[0 ..< count]);
			source.Append(StringView((char8*)data.Ptr, data.Count));
		}
		else if (File.ReadAllText(input, source, true) case .Err)
			return Fail(scope $"cannot read '{input}'");

		let context = scope Context();
		let error = scope String();
		if (!(LLParser.Parse(context, source, (input == "-") ? "<stdin>" : input, error) case .Ok(let module)))
		{
			Console.Error.WriteLine(scope $"bllc: {error}");
			return 1;
		}
		if (!error.IsEmpty)
			Console.Error.WriteLine(error);
		error.Clear();
		if (verify && !(Verifier.Verify(module, error, let brokenDebugInfo) && !brokenDebugInfo))
		{
			Console.Error.Write(error);
			return Fail("input module is broken!");
		}
		if (!passes.IsEmpty)
		{
			if (!(PassBuilder.Parse(passes, error) case .Ok(let manager)))
				return Fail(error);
			delete manager.Run(module, analyses);
			delete manager;
			analyses.Clear();
			error.Clear();
			if (verify && !(Verifier.Verify(module, error, let brokenDebugInfo) && !brokenDebugInfo))
			{
				Console.Error.Write(error);
				return Fail("the passes broke the module!");
			}
		}
		let text = scope String();
		module.ToString(text);
		if (output == "-")
			Console.Write(text);
		else if (File.WriteAllText(output, text) case .Err)
			return Fail(scope $"cannot write '{output}'");
		return 0;
	}
}
