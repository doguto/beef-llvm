// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/TableGen.cpp and llvm/lib/TableGen/Main.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

class Program
{
	const String cUsage = """
		usage: bltblgen [action] [-I dir] [-D macro] [-o output] [--no-warn-on-unused-template-args] [-class name] [input.td]
		actions:
		  -print-records           print all records (default)
		  -print-detailed-records  print all records with their locations
		  -dump-json               print all records as JSON
		  -print-enums             print the names of the records of a class
		  -print-sets              print the elements of sets
		  -null-backend            only parse
		  -gen-register-info       generate the registers and register classes of a target
		  -gen-asm-writer          generate the functions that print instructions
		  -gen-subtarget           generate the features, processors and scheduling models
		  -gen-target-features     generate the features and processors only
		  -gen-instr-info          generate the instructions and their descriptors
		  -gen-dag-isel            generate the instruction selector
		  -gen-callingconv         generate the calling conventions
		  -gen-emitter             generate the functions that encode instructions
		  -gen-sd-node-info        generate the descriptors of the target's nodes
		  -gen-disassembler        generate the functions that decode instructions
		  -gen-asm-matcher         generate the functions that match parsed assembly
		  -gen-fast-isel           generate the fast instruction selector
		  -gen-global-isel         generate the selector for generic machine instructions
		  -gen-global-isel-combiner
		                           generate combiners for generic machine instructions
		  -gen-pseudo-lowering     generate the function that expands pseudo instructions
		  -gen-compress-inst-emitter  generate the functions that compress instructions
		  -gen-macro-fusion-pred   generate functions that tell which instructions are executed as one
		  -gen-register-bank       generate the register banks
		  -gen-dfa-packetizer      generate the automata for packets of instructions
		  -gen-automata            generate other automata
		  -gen-searchable-tables   generate tables of records and functions to search them
		  -gen-x86-mnemonic-tables generate functions that tell the mnemonic of x86 instructions
		  -gen-x86-instr-mapping   generate tables from x86 instructions to equivalent ones
		  -gen-x86-fold-tables     generate tables from x86 instructions to those with a memory operand
		  -gen-opt-parser-defs     generate the tables of command line options
		  -gen-opt-rst             generate the documentation of command line options
		  -gen-ctags               generate an index of all records for editors
		  -gen-instr-docs          generate the documentation of a target's instructions
		  -gen-exegesis            generate the performance counters of processors
		  -gen-vt                  generate the machine value types
		  -gen-target-library-info generate the library functions that optimizations know
		  -gen-attrs               generate the attributes of functions
		  -gen-arm-target-def      generate the extensions and processors of ARM and AArch64
		  -gen-riscv-target-def    generate the extensions and processors of RISC-V
		  -gen-intrinsic-enums     generate the enumeration of intrinsics
		  -gen-intrinsic-impl      generate the tables of intrinsics
		  -gen-runtime-libcalls    generate the functions that generated code calls
		  -gen-directive-decl      generate the declarations for directives like those of OpenMP
		  -gen-directive-impl      generate the functions for directives
		  -gen-dxil-operation      generate the operations of DXIL
		options for -gen-intrinsic-enums:
		  -intrinsic-prefix=target       only the intrinsics of a target
		options for -gen-asm-matcher:
		  -asmparsernum=number     which AsmParser of the target to use
		  -match-prefix=prefix     only match instructions whose names begin like this
		options for -gen-disassembler:
		  -suppress-per-hwmode-duplicates=O0|O1|O2  how far tables of hardware modes leave out common instructions
		  -use-fn-table-in-decode-to-mcinst  decode operands with a table of functions
		  -specialize-decoders-per-bitwidth  write a function for each width
		  -ignore-non-decodable-operands     leave out operands without a field in the encoding
		  -ignore-fully-defined-operands     leave out constant operands
		options for -gen-sd-node-info:
		  -sdnode-namespace=name   the namespace of the nodes (default: <target>ISD)
		  -warn-on-skipped-nodes=0 don't tell why nodes are left out
		options for -gen-global-isel:
		  -warn-on-skipped-patterns      tell why patterns are left out
		  -instrument-gisel-coverage     make the selector tell which rules it uses
		  -gisel-coverage-file=file      warn about patterns that this file doesn't tell as used
		  -optimize-match-table=false    write the rules one by one
		options for -gen-global-isel-combiner:
		  -combiners=name,name           the combiners to write
		  -gicombiner-stop-after-parse   print the rules instead of the combiners
		  -gicombiner-debug-cxxpreds     tell in the C++ code which alternatives it belongs to
		  -gicombiner-debug-typeinfer    print how types are inferred
		options for -gen-dag-isel:
		  -omit-comments           don't write comments into the table
		  -instrument-coverage     write tables that tell which patterns are used
		options for -gen-instr-info:
		  -instr-info-expand-mi-operand-info=0  don't split operands for getOperandType
		options for -gen-asm-writer:
		  -asmwriternum=number     which AsmWriter of the target to use
		options for -gen-register-info:
		  -register-info-debug     also print what is known about the registers
		  -long-string-literals=0  write tables of strings as characters
		""";

	static int Fail(StringView message)
	{
		Console.Error.Write(scope $"bltblgen: {message}\n");
		return 1;
	}

	public static int Main(String[] args)
	{
		StringView action = "print-records", input = "-", output = "-", className = "";
		bool hasAction = false, warnUnusedArgs = true, printsRegisters = false;
		let macros = scope List<String>();
		let records = scope RecordKeeper();
		let sources = records.mDiag.mSourceMgr;
		for (int i < args.Count)
		{
			StringView arg = args[i];
			if (!arg.StartsWith('-') || (arg.Length == 1))
			{
				if (input != "-")
					return Fail("only one input file is allowed");
				input = arg;
				continue;
			}
			arg.RemoveFromStart(arg.StartsWith("--") ? 2 : 1);

			/// The value of an option, in the same or the next argument.
			bool TakeValue(StringView name, bool isPrefix, ref StringView value)
			{
				if (!arg.StartsWith(name))
					return false;
				let rest = arg.Substring(name.Length);
				if (rest.IsEmpty)
				{
					if (++i == args.Count)
					{
						Fail(scope $"-{name} needs a value");
						Environment.Exit(1);
					}
					value = args[i];
					return true;
				}
				if (!isPrefix && !rest.StartsWith('='))
					return false;
				value = isPrefix ? rest : rest.Substring(1);
				return true;
			}
			StringView value = "";
			switch (arg)
			{
			case "help", "h":
				Console.WriteLine(cUsage);
				return 0;
			case "warn-on-skipped-patterns":
				GlobalISelEmitter.sWarnsOnSkippedPatterns = true;
				continue;
			case "instrument-gisel-coverage":
				GlobalISelEmitter.sInstrumentsCoverage = true;
				continue;
			case "gicombiner-stop-after-parse":
				GlobalISelCombinerEmitter.sStopsAfterParse = true;
				continue;
			case "gicombiner-debug-cxxpreds":
				CombineRule.sCommentsPredicates = true;
				continue;
			case "gicombiner-debug-typeinfer":
				CombineRuleTypeChecker.sPrintsInference = true;
				continue;
			case "optimize-match-table", "optimize-match-table=true", "optimize-match-table=1":
				continue;
			case "optimize-match-table=false", "optimize-match-table=0":
				GlobalISelEmitter.sOptimizesTable = false;
				continue;
			case "no-warn-on-unused-template-args":
				warnUnusedArgs = false;
				continue;
			case "print-records", "print-detailed-records", "dump-json", "print-enums", "print-sets", "null-backend",
				"gen-register-info", "gen-asm-writer", "gen-subtarget", "gen-target-features", "gen-instr-info",
				"gen-dag-isel", "gen-callingconv", "gen-emitter", "gen-sd-node-info",
				"gen-disassembler", "gen-asm-matcher", "gen-x86-mnemonic-tables", "gen-x86-instr-mapping", "gen-x86-fold-tables",
				"gen-pseudo-lowering", "gen-compress-inst-emitter", "gen-macro-fusion-pred", "gen-register-bank", "gen-dfa-packetizer",
				"gen-automata", "gen-searchable-tables", "gen-fast-isel", "gen-global-isel", "gen-global-isel-combiner",
				"gen-opt-parser-defs", "gen-opt-rst", "gen-ctags", "gen-instr-docs", "gen-exegesis", "gen-vt", "gen-target-library-info",
				"gen-attrs", "gen-arm-target-def", "gen-riscv-target-def", "gen-intrinsic-enums", "gen-intrinsic-impl",
				"gen-runtime-libcalls", "gen-directive-decl", "gen-directive-impl", "gen-dxil-operation":
				if (hasAction)
					return Fail("only one action is allowed");
				hasAction = true;
				action = arg;
				continue;
			case "register-info-debug":
				printsRegisters = true;
				continue;
			case "instr-info-expand-mi-operand-info", "instr-info-expand-mi-operand-info=1", "instr-info-expand-mi-operand-info=true":
				InstrInfoEmitter.sExpandOperands = true;
				continue;
			case "instr-info-expand-mi-operand-info=0", "instr-info-expand-mi-operand-info=false":
				InstrInfoEmitter.sExpandOperands = false;
				continue;
			case "use-fn-table-in-decode-to-mcinst", "use-fn-table-in-decode-to-mcinst=1", "use-fn-table-in-decode-to-mcinst=true":
				DecoderEmitter.sUsesFunctionTable = true;
				continue;
			case "use-fn-table-in-decode-to-mcinst=0", "use-fn-table-in-decode-to-mcinst=false":
				DecoderEmitter.sUsesFunctionTable = false;
				continue;
			case "specialize-decoders-per-bitwidth", "specialize-decoders-per-bitwidth=1", "specialize-decoders-per-bitwidth=true":
				DecoderEmitter.sSpecializesWidths = true;
				continue;
			case "specialize-decoders-per-bitwidth=0", "specialize-decoders-per-bitwidth=false":
				DecoderEmitter.sSpecializesWidths = false;
				continue;
			case "ignore-non-decodable-operands", "ignore-non-decodable-operands=1", "ignore-non-decodable-operands=true":
				DecoderEmitter.sIgnoresNonDecodable = true;
				continue;
			case "ignore-non-decodable-operands=0", "ignore-non-decodable-operands=false":
				DecoderEmitter.sIgnoresNonDecodable = false;
				continue;
			case "ignore-fully-defined-operands", "ignore-fully-defined-operands=1", "ignore-fully-defined-operands=true":
				DecoderEmitter.sIgnoresFullyDefined = true;
				continue;
			case "ignore-fully-defined-operands=0", "ignore-fully-defined-operands=false":
				DecoderEmitter.sIgnoresFullyDefined = false;
				continue;
			case "suppress-per-hwmode-duplicates=O0", "suppress-per-hwmode-duplicates=O1", "suppress-per-hwmode-duplicates=O2":
				DecoderEmitter.sSuppressLevel = arg[arg.Length - 1] - '0';
				continue;
			case "warn-on-skipped-nodes", "warn-on-skipped-nodes=1", "warn-on-skipped-nodes=true":
				SDNodeInfoEmitter.sWarnsOnSkipped = true;
				continue;
			case "warn-on-skipped-nodes=0", "warn-on-skipped-nodes=false":
				SDNodeInfoEmitter.sWarnsOnSkipped = false;
				continue;
			case "omit-comments", "omit-comments=1", "omit-comments=true":
				MatcherTableEmitter.sOmitsComments = true;
				continue;
			case "omit-comments=0", "omit-comments=false":
				MatcherTableEmitter.sOmitsComments = false;
				continue;
			case "instrument-coverage", "instrument-coverage=1", "instrument-coverage=true":
				MatcherTableEmitter.sInstrumentsCoverage = true;
				continue;
			case "instrument-coverage=0", "instrument-coverage=false":
				MatcherTableEmitter.sInstrumentsCoverage = false;
				continue;
			case "long-string-literals", "long-string-literals=1", "long-string-literals=true":
				StringOffsetTable.sAsCharacters = false;
				continue;
			case "long-string-literals=0", "long-string-literals=false":
				StringOffsetTable.sAsCharacters = true;
				continue;
			}
			if (TakeValue("I", true, ref value))
				sources.AddIncludeDir(value);
			else if (TakeValue("D", true, ref value))
				macros.Add(scope:: String(value));
			else if (TakeValue("o", false, ref value))
				output = value;
			else if (TakeValue("class", false, ref value))
				className = value;
			else if (TakeValue("sdnode-namespace", false, ref value))
				SDNodeInfoEmitter.sNamespace = value;
			else if (TakeValue("gisel-coverage-file", false, ref value))
				GlobalISelEmitter.sCoverageFile = value;
			else if (TakeValue("combiners", false, ref value))
				GlobalISelCombinerEmitter.sCombiners = value;
			else if (TakeValue("intrinsic-prefix", false, ref value))
				IntrinsicEmitter.sPrefix = value;
			else if (TakeValue("match-prefix", false, ref value))
				AsmMatcherInfo.sPrefix.Set(value);
			else if (TakeValue("asmparsernum", false, ref value))
			{
				if (!(int.Parse(value) case .Ok(out CodeGenTarget.sAsmParserNumber)) || (CodeGenTarget.sAsmParserNumber < 0))
					return Fail(scope $"-asmparsernum: '{value}' is not a number");
			}
			else if (TakeValue("asmwriternum", false, ref value))
			{
				if (!(int.Parse(value) case .Ok(out CodeGenTarget.sAsmWriterNumber)) || (CodeGenTarget.sAsmWriterNumber < 0))
					return Fail(scope $"-asmwriternum: '{value}' is not a number");
			}
			else
				return Fail(scope $"unsupported option '-{arg}'; use --help for the options");
		}

		let source = scope String();
		if (input == "-")
		{
			let buffer = scope uint8[4096];
			let stream = scope FileStream();
			stream.OpenStd(.In);
			while ((stream.TryRead(buffer) case .Ok(let count)) && (count > 0))
				source.Append(StringView((char8*)buffer.Ptr, count));
		}
		else if (File.ReadAllText(input, source, true) case .Err)
			return Fail(scope $"Could not open input file '{input}'");
		records.mInputName.Set(input);
		sources.AddBuffer((input == "-") ? "<stdin>" : input, source, default);
		if (scope TGParser(records, macros, warnUnusedArgs).ParseFile())
			return 1;
		if (records.mDiag.mErrorCount > 0)
			return Fail(scope $"{records.mDiag.mErrorCount} errors.");

		let files = scope OutputFiles();
		files.mPrefix.Set((output == "-") ? "-" : Path.GetFileNameWithoutExtension(output, .. scope .()));
		let text = files.mMain;
		switch (action)
		{
		case "print-records": records.ToString(text);
		case "print-detailed-records": DetailedRecordsBackend.Emit(records, text);
		case "dump-json": JSONBackend.Emit(records, text);
		case "print-enums":
			for (let def in records.GetAllDerivedDefinitions(className))
				text.AppendF("{}, ", def.Name);
			text.Append('\n');
		case "print-sets":
			let sets = scope SetTheory(records);
			sets.AddFieldExpander("Set", "Elements");
			for (let def in records.GetAllDerivedDefinitions("Set"))
			{
				text.AppendF("{} = [", def.Name);
				for (let element in sets.Expand(def))
					text.AppendF(" {}", element.Name);
				text.Append(" ]\n");
			}
		case "gen-asm-writer": scope AsmWriterEmitter(records).Run(text);
		case "gen-subtarget": scope SubtargetEmitter(records).Run(text);
		case "gen-target-features": scope TargetFeaturesEmitter(records).Run(text);
		case "gen-instr-info": scope InstrInfoEmitter(records).Run(text);
		case "gen-callingconv": scope CallingConvEmitter(records).Run(text);
		case "gen-emitter": scope CodeEmitterGen(records).Run(text);
		case "gen-sd-node-info": scope SDNodeInfoEmitter(records).Run(text);
		case "gen-disassembler": DecoderEmitter.EmitDisassembler(records, text);
		case "gen-asm-matcher": scope AsmMatcherEmitter(records).Run(text);
		case "gen-x86-mnemonic-tables": X86MnemonicTables.Emit(records, text);
		case "gen-x86-instr-mapping": scope X86InstrMappingEmitter(records).Run(text);
		case "gen-x86-fold-tables": scope X86FoldTablesEmitter(records).Run(text);
		case "gen-pseudo-lowering": scope PseudoLoweringEmitter(records).Run(text);
		case "gen-compress-inst-emitter": scope CompressInstEmitter(records).Run(text);
		case "gen-macro-fusion-pred": scope MacroFusionEmitter(records).Run(text);
		case "gen-register-bank": scope RegisterBankEmitter(records).Run(text);
		case "gen-dfa-packetizer": scope DFAPacketizerEmitter(records).Run(text);
		case "gen-automata": AutomatonEmitter.Emit(records, text);
		case "gen-searchable-tables": scope SearchableTableEmitter(records).Run(text);
		case "gen-fast-isel": scope FastISelEmitter(records).Run(text);
		case "gen-global-isel": scope GlobalISelEmitter(records).Run(text);
		case "gen-global-isel-combiner": scope GlobalISelCombinerEmitter(records).Run(text);
		case "gen-opt-parser-defs": scope OptionParserEmitter(records).Run(text);
		case "gen-opt-rst": OptionRSTEmitter.Emit(records, text);
		case "gen-ctags": CTagsEmitter.Emit(records, text);
		case "gen-instr-docs": scope InstrDocsEmitter(records).Run(text);
		case "gen-exegesis": scope ExegesisEmitter(records).Run(text);
		case "gen-vt": VTEmitter.Emit(records, text);
		case "gen-target-library-info": scope TargetLibraryInfoEmitter(records).Run(text);
		case "gen-attrs": AttributesEmitter.Emit(records, text);
		case "gen-arm-target-def": scope ARMTargetDefEmitter(records).Run(text);
		case "gen-riscv-target-def": scope RISCVTargetDefEmitter(records).Run(text);
		case "gen-intrinsic-enums": scope IntrinsicEmitter(records).EmitEnums(text);
		case "gen-intrinsic-impl": scope IntrinsicEmitter(records).EmitImplementation(text);
		case "gen-runtime-libcalls": scope RuntimeLibcallsEmitter(records).Run(text);
		case "gen-directive-decl": scope DirectiveDeclEmitter(records).Run(text);
		case "gen-directive-impl": scope DirectiveImplEmitter(records).Run(text);
		case "gen-dxil-operation": scope DXILEmitter(records).Run(text);
		case "gen-dag-isel": scope DAGISelEmitter(records).Run(text);
		case "gen-register-info":
			let emitter = scope RegisterInfoEmitter(records);
			emitter.Run(files);
			if (printsRegisters)
				Console.Error.Write(emitter.DebugDump(.. scope .()));
		}
		for (let file in files.mOthers)
		{
			if (output == "-")
				continue;
			// The others stand next to the main file.
			let path = scope String(output);
			path.RemoveFromEnd(Path.GetExtension(output, .. scope .()).Length);
			path.Append(file.suffix);
			if (File.WriteAllText(path, file.text) case .Err)
				return Fail(scope $"error opening {path}");
		}
		if (output == "-")
		{
			Console.Write(text);
			for (let file in files.mOthers)
				Console.Write(file.text);
		}
		else if (File.WriteAllText(output, text) case .Err)
			return Fail(scope $"error opening {output}");
		if (records.mDiag.mErrorCount > 0)
			return Fail(scope $"{records.mDiag.mErrorCount} errors.");
		return 0;
	}
}
