// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Passes/{PassBuilder.cpp,PassRegistry.def}
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Target;
using BeefLLVM.Transforms.InstCombine;
using BeefLLVM.Transforms.Scalar;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Passes;

/// Builds pipelines from text such as "function(mem2reg,print<domtree>)".
class PassBuilder
{
	StringView mText;
	String mError;

	/// A command line option for AnalysisManager.SetFlag.
	static readonly String[?] cOptions = .("disable-loop-idiom-all", "disable-loop-idiom-memset", "disable-loop-idiom-memcpy", "disable-loop-idiom-strlen",
		"disable-loop-idiom-wcslen", "disable-loop-idiom-hashrecognize", "use-lir-code-size-heurs", "loop-idiom-force-memset-pattern-intrinsic",
		"loop-deletion-enable-symbolic-execution", "rotation-max-header-size", "rotation-prepare-for-lto",
		"scev-cheap-expansion-budget", "disable-lftr", "indvars-predicate-loops", "indvars-predicate-loop-traps", "indvars-widen-indvars",
		"indvars-post-increment-ranges", "unroll-count", "unroll-threshold", "unroll-threshold-default", "unroll-threshold-aggressive",
		"unroll-optsize-threshold", "unroll-partial-threshold", "unroll-max-percent-threshold-boost", "unroll-max-iteration-count-to-analyze",
		"unroll-max-count", "unroll-full-max-count", "unroll-allow-partial", "unroll-allow-remainder", "unroll-runtime", "unroll-max-upperbound",
		"unroll-remainder", "unroll-revisit-child-loops", "unroll-runtime-epilog", "unroll-runtime-multi-exit",
		"unroll-runtime-other-exit-predictable", "unroll-add-parallel-reductions", "unroll-verify-domtree", "unroll-peel-count",
		"unroll-peel-max-count", "unroll-force-peel-count", "unroll-allow-peeling", "unroll-allow-loop-nests-peeling", "disable-advanced-peeling",
		"enable-peeling-for-iv", "pragma-unroll-threshold", "pragma-unroll-full-max-iterations", "flat-loop-tripcount-threshold");

	public static bool IsFlag(StringView name)
	{
		for (let flag in AAEvaluator.cFlags)
		{
			if (flag == name)
				return true;
		}
		for (let option in cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in LoopStrengthReducePass.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in SelectOptimize.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in ScalarEvolution.cOptions)
		{
			if (name.StartsWith(option) && (name.Length > option.Length) && (name[option.Length] == '='))
				return true;
		}
		if (name.StartsWith("memssa-check-limit="))
			return true;
		for (let flag in CostModelPrinterPass.cFlags)
		{
			if (flag == name)
				return true;
		}
		var options = SimplifyCFGOptions();
		return options.ApplyFlag(name);
	}

	/// Function passes by name. The text between angle brackets is passed as options.
	static FunctionPass CreateFunctionPass(StringView name, StringView options)
	{
		switch (name)
		{
		case "print":
			switch (options)
			{
			case "domtree": return new PrintAnalysisPass<DominatorTree>("DominatorTree for function: ", "");
			case "postdomtree": return new PrintAnalysisPass<PostDominatorTree>("PostDominatorTree for function: ", "");
			case "loops": return new PrintAnalysisPass<LoopInfo>("Loop info for function '", "':");
			case "branch-prob": return new PrintAnalysisPass<BranchProbabilityInfo>("Printing analysis 'Branch Probability Analysis' for function '", "':");
			case "block-freq": return new PrintAnalysisPass<BlockFrequencyInfo>("Printing analysis results of BFI for function '", "':");
			case "cost-model": return new CostModelPrinterPass();
			case "scalar-evolution": return new PrintAnalysisPass<ScalarEvolution>("Printing analysis 'Scalar Evolution Analysis' for function '", "':");
			case "memoryssa": return new MemorySSAPrinterPass(false, true);
			case "memoryssa><no-ensure-optimized-uses": return new MemorySSAPrinterPass(false, false);
			case "memoryssa-walker": return new MemorySSAPrinterPass(true, false);
			default: return null;
			}
		case "verify":
			switch (options)
			{
			case "": return new FunctionVerifierPass();
			case "memoryssa": return new MemorySSAVerifierPass();
			case "scalar-evolution": return new ScalarEvolutionVerifierPass();
			default: return null;
			}
		case "require":
			switch (options)
			{
			case "aa": return new RequireAnalysisPass<AAResults>();
			case "assumptions": return new RequireAnalysisPass<AssumptionCache>();
			case "domtree": return new RequireAnalysisPass<DominatorTree>();
			case "postdomtree": return new RequireAnalysisPass<PostDominatorTree>();
			case "branch-prob": return new RequireAnalysisPass<BranchProbabilityInfo>();
			case "block-freq": return new RequireAnalysisPass<BlockFrequencyInfo>();
			case "loops": return new RequireAnalysisPass<LoopInfo>();
			case "memoryssa": return new RequireAnalysisPass<MemorySSA>();
			case "scalar-evolution": return new RequireAnalysisPass<ScalarEvolution>();
			// Not ported, but having them computed changes no output.
			case "target-ir", "opt-remark-emit", "iv-users": return new NoOpFunctionPass();
			default: return null;
			}
		case "no-op-function": return new NoOpFunctionPass();
		case "aa-eval": return new AAEvaluator();
		case "break-crit-edges": return new BreakCriticalEdgesPass();
		case "early-cse":
			switch (options)
			{
			case "": return new EarlyCSEPass(false);
			case "memssa": return new EarlyCSEPass(true);
			default: return null;
			}
		case "gvn": return GVNOptions.Parse(options, let gvnOptions) ? new GVNPass(gvnOptions) : null;
		case "adce": return new ADCEPass();
		case "atomic-expand": return new X86AtomicExpandPass();
		case "consthoist": return new ConstantHoistingPass();
		case "mergeicmps": return new MergeICmpsPass();
		case "expand-memcmp": return new ExpandMemCmpPass();
		case "lower-constant-intrinsics": return new LowerConstantIntrinsicsPass();
		case "expand-reductions": return new ExpandReductionsPass();
		case "select-optimize": return new X86SelectOptimizePass();
		case "partially-inline-libcalls": return new PartiallyInlineLibCallsPass();
		case "interleaved-access": return new X86LoweringPass(=> X86LoweringPass.RunInterleavedAccess);
		case "x86-lower-amx-intrinsics": return new X86LoweringPass(=> X86LoweringPass.RunLowerAMXIntrinsicsFast, true);
		// opt works without optimization in code generation if there is no option for that.
		case "x86-lower-amx-type": 
			return (options == "O2") ? new X86LoweringPass(=> X86LoweringPass.RunLowerAMXType, true) :
				(options == "") ? new X86LoweringPass(=> X86LoweringPass.RunLowerAMXTypeFast, true) : null;
		case "x86-partial-reduction": return new X86LoweringPass(=> X86LoweringPass.RunPartialReduction);
		case "indirectbr-expand": return new X86LoweringPass(=> X86LoweringPass.RunIndirectBrExpand);
		case "dwarf-eh-prepare": return new DwarfEHPreparePass();
		case "expand-ir-insts": return ((options == "") || options.StartsWith("O")) ? new X86LoweringPass(=> X86LoweringPass.RunExpandIRInsts, true) : null;
		case "callbr-prepare": return new CallBrPreparePass();
		case "ee-instrument": return ((options == "") || (options == "post-inline")) ? new EntryExitInstrumenterPass(options != "") : null;
		case "gc-lowering": return new GCLoweringPass();
		case "codegenprepare": return new X86CodeGenPreparePass();
		case "safe-stack": return new X86LoweringPass(=> X86LoweringPass.RunSafeStack, true);
		case "scalarize-masked-mem-intrin": return new ScalarizeMaskedMemIntrinPass();
		case "bdce": return new BDCEPass();
		case "sccp": return new SCCPPass();
		case "dce": return new DCEPass();
		case "dse": return new DSEPass();
		case "instcombine": return InstCombinePass.Create(options);
		case "instsimplify": return new InstSimplifyPass();
		case "lcssa": return new LCSSAPass();
		case "loop-unroll": return LoopUnrollOptions.Parse(options, let unrollOptions) ? new LoopUnrollPass(unrollOptions) : null;
		case "loop-simplify": return new LoopSimplifyPass();
		case "mem2reg": return new PromotePass();
		case "memcpyopt": return new MemCpyOptPass();
		case "mergereturn": return new UnifyFunctionExitNodesPass();
		case "reassociate": return new ReassociatePass();
		case "simplifycfg":
			SimplifyCFGOptions simplifyOptions = .();
			for (let option in options.Split(';', .RemoveEmptyEntries))
			{
				if (!SimplifyCFGPass.ParseOption(option, ref simplifyOptions))
					return null;
			}
			return new SimplifyCFGPass(simplifyOptions);
		case "sroa":
			switch (options)
			{
			case "", "modify-cfg": return new SROAPass(false);
			case "preserve-cfg": return new SROAPass(true);
			default: return null;
			}
		default: return null;
		}
	}

	static LoopPass CreateLoopPass(StringView name, StringView options)
	{
		switch (name)
		{
		case "licm":
			switch (options)
			{
			case "", "allowspeculation": return new LICMPass(true);
			case "no-allowspeculation": return new LICMPass(false);
			default: return null;
			}
		case "canon-freeze": return options.IsEmpty ? new CanonicalizeFreezeInLoopsPass() : null;
		case "loop-term-fold": return options.IsEmpty ? new LoopTermFoldPass() : null;
		case "loop-reduce": return options.IsEmpty ? new LoopStrengthReducePass() : null;
		case "indvars":
			switch (options)
			{
			case "", "widen-indvars": return new IndVarSimplifyPass();
			case "no-widen-indvars": return new IndVarSimplifyPass(false);
			default: return null;
			}
		case "loop-deletion": return options.IsEmpty ? new LoopDeletionPass() : null;
		case "loop-idiom": return options.IsEmpty ? new LoopIdiomRecognizePass() : null;
		case "print": return (options == "hash-recognize") ? new HashRecognizePrinterPass() : null;
		case "loop-unroll-full": return options.IsEmpty ? new LoopFullUnrollPass() : null;
		case "loop-rotate":
			bool duplicateHeader = true, prepareForLTO = false;
			for (let option in options.Split(';', .RemoveEmptyEntries))
			{
				switch (option)
				{
				case "header-duplication": duplicateHeader = true;
				case "no-header-duplication": duplicateHeader = false;
				case "prepare-for-lto": prepareForLTO = true;
				case "no-prepare-for-lto": prepareForLTO = false;
				default: return null;
				}
			}
			return new LoopRotatePass(duplicateHeader, prepareForLTO);
		case "no-op-loop": return new NoOpLoopPass();
		default: return null;
		}
	}

	static ModulePass CreateModulePass(StringView name, StringView options)
	{
		if ((name == "verify") && options.IsEmpty)
			return new VerifierPass();
		if ((name == "pre-isel-intrinsic-lowering") && options.IsEmpty)
			return new PreISelIntrinsicLoweringPass();
		if ((name == "shadow-stack-gc-lowering") && options.IsEmpty)
			return new ShadowStackGCLoweringPass();
		// Passes that need the summary compute it.
		if ((name == "require") && ((options == "profile-summary") || (options == "libcall-lowering-info")))
			return new NoOpModulePass();
		return null;
	}

	/// On failure, error describes the problem.
	public static Result<ModulePassManager> Parse(StringView text, String error)
	{
		let builder = scope PassBuilder();
		builder.mText = text;
		builder.mError = error;
		let manager = new ModulePassManager();
		if (!builder.ParseModulePasses(manager) || !builder.mText.IsEmpty)
		{
			if (error.IsEmpty)
				error.AppendF($"invalid pipeline '{text}'");
			delete manager;
			return .Err;
		}
		return manager;
	}

	bool Eat(char8 c)
	{
		if (!mText.StartsWith(c))
			return false;
		mText.RemoveFromStart(1);
		return true;
	}

	/// Reads name<options>. Two lists of options, as in print<analysis><options>, are returned as one text.
	void ParseName(out StringView name, out StringView options)
	{
		int length = 0;
		while ((length < mText.Length) && (mText[length] != ',') && (mText[length] != '(') && (mText[length] != ')') && (mText[length] != '<'))
			length++;
		name = mText.Substring(0, length);
		mText.RemoveFromStart(length);
		options = default;
		if (!Eat('<'))
			return;
		int depth = 1;
		length = 0;
		while (length < mText.Length)
		{
			if (mText[length] == '<')
				depth++;
			else if ((mText[length] == '>') && (--depth == 0) && !mText.Substring(length + 1).StartsWith('<'))
				break;
			length++;
		}
		options = mText.Substring(0, length);
		mText.RemoveFromStart(Math.Min(length + 1, mText.Length));
	}

	bool ParseModulePasses(ModulePassManager manager)
	{
		// A pipeline that starts with a function pass is wrapped as a whole, so each function sees all of it.
		let start = mText;
		ParseName(let first, let firstOptions);
		mText = start;
		if ((first == "loop") || (first == "loop-mssa"))
			return ParseNestedFunction(manager);
		if (let pass = CreateLoopPass(first, firstOptions))
		{
			let useMemorySSA = pass.NeedsMemorySSA;
			delete pass;
			let passes = new LoopPassManager();
			manager.mPasses.Add(new FunctionToModuleAdaptor(new FunctionToLoopAdaptor(passes, useMemorySSA)));
			return ParseLoopPasses(passes);
		}
		if ((first != "module") && (first != "function"))
		{
			let pass = CreateFunctionPass(first, firstOptions);
			if (pass != null)
			{
				delete pass;
				return ParseNestedFunction(manager);
			}
		}
		repeat
		{
			ParseName(let name, let options);
			if (name == "module")
			{
				if (!Eat('(') || !ParseModulePasses(manager) || !Eat(')'))
					return false;
			}
			else if (name == "function")
			{
				if (!Eat('(') || !ParseNestedFunction(manager) || !Eat(')'))
					return false;
			}
			else
			{
				let pass = CreateModulePass(name, options);
				if (pass != null)
					manager.mPasses.Add(pass);
				else if (let nested = CreateFunctionPass(name, options))
					manager.mPasses.Add(new FunctionToModuleAdaptor(nested));
				else
					return Unknown(name);
			}
		}
		while (Eat(','));
		return true;
	}

	bool ParseNestedFunction(ModulePassManager manager)
	{
		let passes = new FunctionPassManager();
		manager.mPasses.Add(new FunctionToModuleAdaptor(passes));
		return ParseFunctionPasses(passes);
	}

	bool ParseFunctionPasses(FunctionPassManager manager)
	{
		repeat
		{
			ParseName(let name, let options);
			if (name == "function")
			{
				if (!Eat('(') || !ParseFunctionPasses(manager) || !Eat(')'))
					return false;
				continue;
			}
			if ((name == "loop") || (name == "loop-mssa"))
			{
				let passes = new LoopPassManager();
				manager.mPasses.Add(new FunctionToLoopAdaptor(passes, name == "loop-mssa"));
				if (!Eat('(') || !ParseLoopPasses(passes) || !Eat(')'))
					return false;
				if ((name == "loop") && passes.NeedsMemorySSA)
				{
					mError.Set("LICM requires MemorySSA (loop-mssa)");
					return false;
				}
				continue;
			}
			if (let loopPass = CreateLoopPass(name, options))
			{
				manager.mPasses.Add(new FunctionToLoopAdaptor(loopPass, loopPass.NeedsMemorySSA));
				continue;
			}
			let pass = CreateFunctionPass(name, options);
			if (pass == null)
				return Unknown(name);
			manager.mPasses.Add(pass);
		}
		while (Eat(','));
		return true;
	}

	bool ParseLoopPasses(LoopPassManager manager)
	{
		repeat
		{
			ParseName(let name, let options);
			if (name == "loop")
			{
				if (!Eat('(') || !ParseLoopPasses(manager) || !Eat(')'))
					return false;
				continue;
			}
			let pass = CreateLoopPass(name, options);
			if (pass == null)
				return Unknown(name);
			manager.mPasses.Add(pass);
		}
		while (Eat(','));
		return true;
	}

	bool Unknown(StringView name)
	{
		if (mError.IsEmpty)
			mError.AppendF($"pass '{name}' is not supported yet");
		return false;
	}
}
