// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.IO;
using BeefLLVM.Analysis;
using BeefLLVM.AsmParser;
using BeefLLVM.Bitcode;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Passes;
using BeefLLVM.Target;
using BeefLLVM.TargetParser;

namespace bllc;

class Program
{
	public static int Fail(StringView message)
	{
		Console.Error.WriteLine(scope $"bllc: error: {message}");
		return 1;
	}

	/// Whether it is an option without the value that it needs.
	static bool TakesValue(StringView option)
	{
		if (!option.StartsWith('-'))
			return false;
		switch (option.StartsWith("--") ? option.Substring(1) : option)
		{
		case "-defsym", "-I", "-asm-macro-max-nesting-depth", "-run-pass", "-passes", "-x", "-exception-model", "-mtriple", "-mcpu", "-mattr", "-relocation-model", "-code-model", "-filetype", "-regalloc", "-frame-pointer",
			"-start-before", "-start-after", "-stop-before", "-stop-after", "-tail-merge-threshold", "-align-loops", "-large-data-threshold", "-stack-alignment", "-fp-contract", "-print-after", "-print-before", "-filter-print-funcs":
			return true;
		default: return false;
		}
	}

	public static int Main(String[] args)
	{
		StringView input = "-", output = "-", passes = default;
		bool emitIR = false, emitBitcode = false, emitObject = false, keepUseLists = false, verify = true;
		let analyses = scope AnalysisManager();
		let flags = scope CodeGenFlags();
		let selection = scope SelectionTool(flags);
		let machine = scope MIRTool(flags);
		for (int i < args.Count)
		{
			var arg = args[i];
			// The value of an option can be an argument of its own.
			let joined = scope:: String();
			if (TakesValue(arg) && (i + 1 < args.Count))
			{
				joined.AppendF("{}={}", arg, args[++i]);
				arg = joined;
			}
			switch (arg)
			{
			case "--version":
				Console.WriteLine("bllc (LLVM 22.1.8 port)");
				return 0;
			case "-emit-llvm": emitIR = true;
			case "-emit-bc": emitBitcode = true;
			case "-preserve-bc-uselistorder": keepUseLists = true;
			case "-filetype=asm": emitObject = false;
			case "-filetype=obj": emitObject = true;
			case "-filetype=null": flags.mDropsOutput = true;
			case "-h", "--help":
				Console.WriteLine("usage: bllc [-emit-llvm | -emit-bc | -filetype=asm|obj|null] [-passes=pipeline] [-disable-verify] [-preserve-bc-uselistorder] [-o output] [input.ll | input.bc | input.s]\n       bllc [-run-pass=pass,...] [-simplify-mir] [-verify-machineinstrs] [-o output] input.mir\n       options for the target: [-mtriple=triple] [-mcpu=cpu] [-mattr=+feature,...] [-relocation-model=static|pic] [-code-model=small|kernel|medium|large] [-O0..3] [-function-sections] [-data-sections] [-frame-pointer=all|non-leaf|none] [-asm-verbose] [-show-mc-encoding] [-x86-asm-syntax=att|intel] [-output-asm-variant=0|1]");
				return 0;
			case "-disable-verify": verify = false;
			case "-g": flags.mDescribesAssembly = true;
			case "-o":
				if (++i == args.Count)
					return Fail("-o needs a file name");
				output = args[i];
			default:
				if (flags.ParseOption(arg) || selection.ParseOption(arg) || machine.ParseOption(arg))
					break;
				if (arg.StartsWith("-fdebug-compilation-dir="))
				{
					flags.mCompilationDir.Set(arg.Substring(24));
					break;
				}
				if (arg.StartsWith("-passes="))
				{
					passes = arg.Substring(8);
					break;
				}
				// The level at which code generation passes run here anyway.
				if (arg == "-codegen-opt-level=2")
					break;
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

		if (input.EndsWith(".s"))
		{
			if (emitIR || emitBitcode || !passes.IsEmpty)
				return Fail("assembly input can only be assembled");
			// The option for the syntax is only that of the source here, as in llvm-mc.
			if (flags.mOutputVariant < 0)
				flags.mOutputVariant = 0;
			let triple = scope String();
			TripleNormalizer.Normalize(flags.mTriple.IsEmpty ? "x86_64-unknown-linux-gnu" : flags.mTriple, triple);
			if (!X86TargetMachine.IsSupported(triple))
				return Fail(scope $"the target '{triple}' is not supported");
			if (flags.mDwarf.mIsDwarf64 && !(Triple(triple).IsX86_64 && !Triple(triple).IsOSBinFormatCOFF))
				return Fail(scope $"the 64-bit DWARF format is not supported for {triple}");
			return EmitCode(emitObject, output, scope (streamer, error) =>
				{
					// Line tables without a directory of their own are for this one.
					Directory.GetCurrentDirectory(streamer.mContext.mCompilationDir);
					streamer.mContext.SetTarget(.(triple), flags.mIsLargeCodeModel);
					flags.SetAssemblerOptions(streamer.mContext);
					if (flags.mDwarf.mVersion != 0)
						streamer.mContext.mDwarfVersion = (.)flags.mDwarf.mVersion;
					streamer.mContext.mIsDwarf64 = flags.mDwarf.mIsDwarf64;
					if (!flags.mCompilationDir.IsEmpty)
						streamer.mContext.mCompilationDir.Set(flags.mCompilationDir);
					if (flags.mDescribesAssembly)
					{
						streamer.mContext.mGenDwarf = new .(streamer.mContext);
						streamer.mContext.mGenDwarf.SetRootFile(input, source);
					}
					streamer.mContext.mHasLongNops32 = X86Subtarget.HasLongNops(flags.mCPU, flags.mFeatures);
					return X86MCTargetDesc.ParseAssembly(input, source, streamer) ? Result<void>.Err : Result<void>.Ok;
				}, flags, triple, X86Subtarget.GetMaxNopSize(flags.mCPU, flags.mFeatures));
		}

		if (output != "-")
			flags.mOutputName.Set(output);
		if (input.EndsWith(".mir") || machine.mIsMIR)
			return machine.Run(source, input, output, emitObject, analyses, passes);
		if (machine.mNeedsMIR)
			return Fail("-run-pass and options for call sites need machine IR as input");

		let error = scope String();
		let name = (input == "-") ? "<stdin>" : input;
		TargetLayout layout = (emitIR || emitBitcode) ? null : scope:: => flags.GetDataLayout;
		let bytes = Span<uint8>((uint8*)source.Ptr, source.Length);
		// opt merges types with the same identifier. llc does not, nor does llvm-dis.
		let context = scope Context() { mMergesDebugTypes = !passes.IsEmpty || ((emitIR || emitBitcode) && !BitcodeReader.IsBitcode(bytes)) };
		let parsed = BitcodeReader.IsBitcode(bytes) ? BitcodeReader.Parse(context, bytes, name, error, layout) : LLParser.Parse(context, source, name, error, layout);
		if (!(parsed case .Ok(let module)))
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
			if (!analyses.mUnsupported.IsEmpty)
				return Fail(analyses.mUnsupported);
			error.Clear();
			if (verify && !(Verifier.Verify(module, error, let brokenDebugInfo) && !brokenDebugInfo))
			{
				Console.Error.Write(error);
				return Fail("the passes broke the module!");
			}
		}
		if (selection.mIsActive)
			return selection.Run(module, analyses);
		if (emitBitcode)
		{
			let bitcode = scope System.Collections.List<uint8>();
			BitcodeWriter.Write(module, bitcode, keepUseLists);
			if (output == "-")
			{
				let stream = scope FileStream();
				stream.OpenStd(.Out);
				stream.TryWrite(bitcode).IgnoreError();
			}
			else if (File.WriteAll(output, bitcode) case .Err)
				return Fail(scope $"cannot write '{output}'");
			return 0;
		}
		if (!emitIR)
			return machine.Compile(module, output, emitObject, analyses);
		let text = scope String();
		module.ToString(text);
		if (output == "-")
			Console.Write(text);
		else if (File.WriteAllText(output, text) case .Err)
			return Fail(scope $"cannot write '{output}'");
		return 0;
	}

	/// Writes what emit sends to the streamer.
	public static int EmitCode(bool emitObject, StringView output, delegate Result<void>(MCStreamer streamer, String error) emit, CodeGenFlags flags, StringView triple,
		int maxNopSize = X86AsmBackend.cDefaultMaxNopSize)
	{
		let context = X86MCTargetDesc.CreateContext(flags.mIsIntel, triple);
		defer delete context;
		let text = scope String();
		let object = scope System.Collections.List<uint8>();
		let streamer = emitObject ? X86MCTargetDesc.CreateObjectStreamer(context, object, maxNopSize, triple) :
			X86MCTargetDesc.CreateAsmStreamer(context, text, flags.mIsVerbose, flags.mShowsEncoding, flags.mOutputVariant);
		defer delete streamer;
		if (emitObject)
			streamer.Assembler.mRelaxesAll = flags.mRelaxesAll;
		if (let writer = streamer.Assembler?.mWriter as WinCOFFObjectWriter)
			writer.mIsIncrementalLinkerCompatible = flags.mIsIncrementalLinkerCompatible;
		let error = scope String();
		let result = emit(streamer, error);
		for (let warning in context.Warnings)
			Console.Error.WriteLine(scope $"bllc: warning: {warning}");
		if (result case .Err)
		{
			if (!error.IsEmpty)
				return Fail(error);
			for (let message in context.Errors)
				Fail(message);
			return 1;
		}
		// Everything has been done to find errors.
		if (flags.mDropsOutput)
			return 0;
		let bytes = emitObject ? Span<uint8>(object.Ptr, object.Count) : Span<uint8>((uint8*)text.Ptr, text.Length);
		if (output == "-")
		{
			let stream = scope FileStream();
			if ((stream.OpenStd(.Out) case .Err) || (stream.TryWrite(bytes) case .Err))
				return Fail("cannot write the output");
		}
		else if (File.WriteAll(output, bytes) case .Err)
			return Fail(scope $"cannot write '{output}'");
		return 0;
	}
}
