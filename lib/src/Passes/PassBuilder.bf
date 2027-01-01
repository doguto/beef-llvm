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
using BeefLLVM.Transforms.IPO;
using BeefLLVM.Transforms.Instrumentation;
using BeefLLVM.Transforms.InstCombine;
using BeefLLVM.Transforms.AggressiveInstCombine;
using BeefLLVM.Transforms.Scalar;
using BeefLLVM.Transforms.Utils;
using BeefLLVM.Transforms.Vectorize;

namespace BeefLLVM.Passes;

/// Builds pipelines from text such as "function(mem2reg,print<domtree>)".
class PassBuilder
{
	StringView mText;
	String mError;
	/// Null without options for profiles
	ProfilePipelineOptions mProfile;

	/// A command line option for AnalysisManager.SetFlag.
	static readonly String[?] cOptions = .("disable-loop-idiom-all", "disable-loop-idiom-memset", "disable-loop-idiom-memcpy", "disable-loop-idiom-strlen",
		"disable-loop-idiom-wcslen", "disable-loop-idiom-hashrecognize", "use-lir-code-size-heurs", "loop-idiom-force-memset-pattern-intrinsic",
		"loop-deletion-enable-symbolic-execution", "rotation-max-header-size", "rotation-prepare-for-lto",
		"scev-cheap-expansion-budget", "disable-lftr", "indvars-predicate-loops", "indvars-predicate-loop-traps", "indvars-widen-indvars",
		"indvars-post-increment-ranges", "unroll-count", "unroll-threshold", "unroll-threshold-default", "unroll-threshold-aggressive",
		"lvi-per-pred-ranges", "vectorize-loops", "aggressive-instcombine-max-scan-instrs", "enable-loop-distribute", "enable-mem-access-versioning", "max-dependences", "max-forked-scev-depth",
		"runtime-check-per-loop-load-elim",
		"inline-priority-mode", "strip-global-constants", "module-inliner-top-priority-threshold", "force-specialization", "funcspec-for-literal-constant", "funcspec-on-address", "funcspec-max-clones", "funcspec-min-function-size", "funcspec-max-codesize-growth",
		"funcspec-min-codesize-savings", "funcspec-min-latency-savings", "funcspec-min-inlining-bonus", "funcspec-max-iters", "funcspec-max-block-predecessors",
		"funcspec-max-incoming-phi-values", "funcspec-max-discovery-iterations",
		 "loop-load-elimination-scev-check-threshold", "strncmp-inline-threshold", "memchr-inline-threshold", "vectorize-slp", "vector-combine-max-scan-instrs", "disable-vector-combine", "disable-binop-extract-shuffle", "constraint-elimination-max-rows", "callsite-splitting-duplication-threshold", "enable-nontrivial-unswitch", "unswitch-threshold", "enable-unswitch-cost-multiplier",
		"unswitch-siblings-toplevel-div", "unswitch-parent-blocks-div", "unswitch-num-initial-unscaled-candidates", "simple-loop-unswitch-guards",
		"simple-loop-unswitch-memoryssa-threshold", "simple-loop-unswitch-inject-invariant-conditions", "simple-loop-unswitch-estimate-profile",
		"freeze-loop-unswitch-cond", "jump-threading-threshold", "jump-threading-implication-search-threshold", "jump-threading-phi-threshold", "disable-last-run-tracking", "jump-threading-across-loop-headers", "force-attribute", "force-remove-attribute", "internalize-public-api-list", "unroll-optsize-threshold", "unroll-partial-threshold", "unroll-max-percent-threshold-boost", "unroll-max-iteration-count-to-analyze",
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
		for (let option in ProfilePipelineOptions.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in MisExpect.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in GCOVProfilerPass.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in MemProfInstrumentation.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in MemProfOptions.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in PGOOptions.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in LoopStrengthReducePass.cOptions)
		{
			if ((name == option) || (name.StartsWith(option) && (name[option.Length] == '=')))
				return true;
		}
		for (let option in SampleLoaderOptions.cOptions)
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
			case "access-info": return new LoopAccessInfoPrinterPass(false);
			case "access-info><allow-partial": return new LoopAccessInfoPrinterPass(true);
			case "cost-model": return new CostModelPrinterPass();
			case "scalar-evolution": return new PrintAnalysisPass<ScalarEvolution>("Printing analysis 'Scalar Evolution Analysis' for function '", "':");
			case "inline-cost": return new InlineCostPrinterPass();
			case "lazy-value-info": return new LazyValueInfoPrinterPass();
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
			case "loops": return new LoopVerifierPass();
			case "domtree": return new DominatorTreeVerifierPass();
			case "scalar-evolution": return new ScalarEvolutionVerifierPass();
			default: return null;
			}
		case "require":
			switch (options)
			{
			case "aa": return new RequireAnalysisPass<AAResults>();
			case "should-not-run-function-passes": return new RequireAnalysisPass<ShouldNotRunFunctionPasses>();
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
		case "aggressive-instcombine": return options.IsEmpty ? new AggressiveInstCombinePass() : null;
		case "adce": return new ADCEPass();
		case "atomic-expand": return new X86AtomicExpandPass();
		case "consthoist": return new ConstantHoistingPass();
		case "correlated-propagation": return options.IsEmpty ? new CorrelatedValuePropagationPass() : null;
		case "drop-unnecessary-assumes":
			switch (options)
			{
			case "", "drop-deref": return new DropUnnecessaryAssumesPass(!options.IsEmpty);
			default: return null;
			}
		case "infer-alignment": return options.IsEmpty ? new InferAlignmentPass() : null;
		case "alignment-from-assumptions": return options.IsEmpty ? new AlignmentFromAssumptionsPass() : null;
		case "coro-elide", "chr": return options.IsEmpty ? new UnportedFunctionPass(name) : null;
		case "loop-distribute": return options.IsEmpty ? new LoopDistributePass() : null;
		case "loop-load-elim": return options.IsEmpty ? new LoopLoadEliminationPass() : null;
		case "loop-versioning": return options.IsEmpty ? new LoopVersioningPass() : null;
		case "slp-vectorizer": return options.IsEmpty ? new UnportedSLPVectorizerPass() : null;
		case "vector-combine": return (options.IsEmpty || (options == "early")) ? new VectorCombinePass(options == "early") : null;
		case "loop-vectorize":
			bool onlyForced = false, isInDefault = false;
			for (let option in options.Split(';', .RemoveEmptyEntries))
			{
				switch (option)
				{
				// Of our own: -vectorize-loops=false counts for the default pipelines only.
				case "in-default-pipeline": isInDefault = true;
				case "vectorize-forced-only": onlyForced = true;
				case "no-vectorize-forced-only", "no-interleave-forced-only": break;
				default: return null;
				}
			}
			return new UnportedLoopVectorizePass(onlyForced, isInDefault);
		case "invalidate":
			switch (options)
			{
			case "aa", "access-info", "domtree", "lazy-value-info", "loops", "scalar-evolution": return new InvalidateAAPass();
			case "should-not-run-function-passes": return new AllowFunctionPassesPass();
			default: return null;
			}
		// These only print. There is no option for a library with vector functions, which is what inject-tli-mappings looks for.
		case "transform-warning", "annotation-remarks", "inject-tli-mappings": return options.IsEmpty ? new NoOpFunctionPass() : null;
		case "constraint-elimination": return options.IsEmpty ? new ConstraintEliminationPass() : null;
		case "callsite-splitting": return options.IsEmpty ? new CallSiteSplittingPass() : null;
		case "jump-threading":
			if (options.IsEmpty)
				return new JumpThreadingPass();
			if (options.StartsWith("threshold="))
			{
				if (int.Parse(options.Substring(10)) case .Ok(let threshold))
					return new JumpThreadingPass(threshold);
			}
			return null;
		case "div-rem-pairs": return options.IsEmpty ? new DivRemPairsPass() : null;
		case "float2int": return options.IsEmpty ? new Float2IntPass() : null;
		case "libcalls-shrinkwrap": return options.IsEmpty ? new LibCallsShrinkWrapPass() : null;
		case "loop-sink": return options.IsEmpty ? new LoopSinkPass() : null;
		case "lower-expect": return options.IsEmpty ? new LowerExpectPass() : null;
		case "mldst-motion":
			switch (options)
			{
			case "", "no-split-footer-bb": return new MergedLoadStoreMotionPass(false);
			case "split-footer-bb": return new MergedLoadStoreMotionPass(true);
			default: return null;
			}
		case "move-auto-init": return options.IsEmpty ? new MoveAutoInitPass() : null;
		case "speculative-execution":
			return (options.IsEmpty || (options == "only-if-divergent-target")) ? new SpeculativeExecutionPass(!options.IsEmpty) : null;
		case "tailcallelim": return (options.IsEmpty || (options == "keep-counts")) ? new TailCallElimPass(options.IsEmpty) : null;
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
		case "add-discriminators": return new AddDiscriminatorsPass();
		case "dce": return new DCEPass();
		case "dse": return new DSEPass();
		case "instcombine": return InstCombinePass.Create(options);
		case "instsimplify": return new InstSimplifyPass();
		case "lcssa": return new LCSSAPass();
		case "loop-unroll": return LoopUnrollOptions.Parse(options, let unrollOptions) ? new LoopUnrollPass(unrollOptions) : null;
		case "loop-simplify": return new LoopSimplifyPass();
		case "mem2reg": return new PromotePass();
		case "memprof": return new MemProfilerPass();
		case "pgo-memop-opt": return new PGOMemOPSizeOptPass();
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
		case "simple-loop-unswitch":
			bool nonTrivial = false, trivial = true;
			for (let option in options.Split(';', .RemoveEmptyEntries))
			{
				switch (option)
				{
				case "nontrivial": nonTrivial = true;
				case "no-nontrivial": nonTrivial = false;
				case "trivial": trivial = true;
				case "no-trivial": trivial = false;
				default: return null;
				}
			}
			return new SimpleLoopUnswitchPass(nonTrivial, trivial);
		case "loop-deletion": return options.IsEmpty ? new LoopDeletionPass() : null;
		case "loop-instsimplify": return options.IsEmpty ? new LoopInstSimplifyPass() : null;
		case "loop-simplifycfg": return options.IsEmpty ? new LoopSimplifyCFGPass() : null;
		case "loop-idiom": return options.IsEmpty ? new LoopIdiomRecognizePass() : null;
		case "print": return (options == "hash-recognize") ? new HashRecognizePrinterPass() : null;
		case "loop-unroll-full":
			switch (options)
			{
			case "", "O2": return new LoopFullUnrollPass();
			case "O1": return new LoopFullUnrollPass(1);
			case "O3": return new LoopFullUnrollPass(3);
			default: return null;
			}
		case "extra-simple-loop-unswitch-passes":
			if (!options.IsEmpty && (options != "nontrivial"))
				return null;
			let extra = new LoopPassManager();
			extra.mPasses.Add(new SimpleLoopUnswitchPass(!options.IsEmpty, true));
			return new ExtraUnswitchPass(extra);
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

	/// The options are those that the default pipelines write, with the rest in mProfile. Fails for other names.
	Result<ModulePass> CreateProfilePass(StringView name, StringView options)
	{
		if (name == "memprof-use")
		{
			if (options.StartsWith("profile-filename="))
				return new MemProfUsePass(options.Substring("profile-filename=".Length));
			if ((mProfile == null) || (options != "pipeline"))
				return .Err;
			return new MemProfUsePass(mProfile.mMemoryFile);
		}
		let isUsual = options.IsEmpty;
		if (!isUsual && (mProfile == null))
			return .Err;
		switch (name)
		{
		case "pgo-instr-gen":
			if (options == "variables")
				return new PGOInstrumentationGenCreateVarPass(mProfile.mContextFile, mProfile.mSamples);
			return new PGOInstrumentationGenPass(options == "cs");
		case "memprof-module": return new ModuleMemProfilerPass();
		case "insert-gcov-profiling":
			if (isUsual)
				return new GCOVProfilerPass();
			return .Err;
		case "instrprof":
			if (isUsual)
				return new InstrProfilingPass();
			let isContextual = options == "cs";
			return new InstrProfilingPass(isContextual, (options != "O0") && !mProfile.mSamples, isContextual,
				isContextual ? mProfile.mContextFile : mProfile.mFile, (options != "O0") && mProfile.mSamples);
		case "pgo-instr-use": return isUsual ? new PGOInstrumentationUsePass() : new PGOInstrumentationUsePass(mProfile.mFile, options == "cs");
		case "pgo-icall-prom": return new PGOIndirectCallPromotionPass(!isUsual, !isUsual);
		case "pgo-force-function-attrs": return new PGOForceFunctionAttrsPass(mProfile?.mColdAttribute ?? "default");
		case "sample-profile":
			return isUsual ? new SampleProfileLoaderPass() : new SampleProfileLoaderPass(.None, mProfile.mFile, options == "O0");
		default: return .Err;
		}
	}

	ModulePass CreateModulePass(StringView name, StringView options)
	{
		if ((name == "verify") && options.IsEmpty)
			return new VerifierPass();
		if ((name == "pre-isel-intrinsic-lowering") && options.IsEmpty)
			return new PreISelIntrinsicLoweringPass();
		if ((name == "shadow-stack-gc-lowering") && options.IsEmpty)
			return new ShadowStackGCLoweringPass();
		// Passes that need the summary compute it.
		if ((name == "require") && (options == "profile-summary"))
			return new RequireProfileSummaryPass();
		if ((name == "require") && (options == "globals-aa"))
			return new GlobalsAAPass(false);
		if ((name == "scc-oz-module-inliner") && options.IsEmpty)
		{
			let text = scope String();
			DefaultPipeline.WriteInliner("Oz", text, mProfile);
			return (Parse(text, mError, mProfile) case .Ok(let passes)) ? passes : null;
		}
		if (name == "default")
		{
			// Upstream turns a level into passes at once.
			let text = scope String();
			if (!DefaultPipeline.Write(options, text, mProfile))
				return null;
			if (Parse(text, mError, mProfile) case .Ok(let passes))
				return passes;
			return null;
		}
		if ((name == "require") && (options == "libcall-lowering-info"))
			return new NoOpModulePass();
		if ((name == "cg-profile") && (options.IsEmpty || (options == "in-lto-post-link")))
			return new CGProfilePass(!options.IsEmpty);
		if (name == "print-lcg")
			return new LazyCallGraphPrinterPass();
		if (name == "internalize")
			return InternalizePass.Create(options);
		if (name == "globaldce")
		{
			switch (options)
			{
			case "", "vfe-linkage-unit-visibility": return new GlobalDCEPass(!options.IsEmpty);
			default: return null;
			}
		}
		if (name == "ipsccp")
		{
			switch (options)
			{
			case "", "func-spec": return new IPSCCPPass(true);
			case "no-func-spec": return new IPSCCPPass(false);
			default: return null;
			}
		}
		if (CreateProfilePass(name, options) case .Ok(let pass))
			return pass;
		if (!options.IsEmpty)
			return null;
		switch (name)
		{
		case "no-op-module": return new NoOpModulePass();
		case "rpo-function-attrs": return new ReversePostOrderFunctionAttrsPass();
		case "norecurse-lto-inference": return new NoRecurseLTOInferencePass();
		case "recompute-globalsaa": return new GlobalsAAPass(true);
		case "print-callgraph-sccs": return new CallGraphSCCsPrinterPass();
		case "memprof-remove-attributes": return new MemProfRemoveInfoPass();
		case "pseudo-probe": return new SampleProfileProbePass();
		case "pseudo-probe-update": return new PseudoProbeUpdatePass();
		case "coro-early", "coro-cleanup", "openmp-opt", "alloc-token", "rel-lookup-table-converter": return new UnportedModulePass(name);
		case "called-value-propagation": return new CalledValuePropagationPass();
		case "constmerge": return new ConstantMergePass();
		case "deadargelim": return new DeadArgumentEliminationPass();
		case "elim-avail-extern": return new EliminateAvailableExternallyPass();
		case "forceattrs": return new ForceFunctionAttrsPass();
		case "globalopt": return new GlobalOptPass();
		case "module-inline": return new ModuleInlinerPass();
		case "always-inline": return new AlwaysInlinerPass();
		case "inliner-wrapper": return CreateInliner(true);
		case "inliner-wrapper-no-mandatory-first": return CreateInliner(false);
		case "inferattrs": return new InferFunctionAttrsPass();
		case "strip": return new StripSymbolsPass(false);
		case "strip-nondebug": return new StripSymbolsPass(true);
		case "strip-dead-prototypes": return new StripDeadPrototypesPass();
		case "strip-dead-debug-info": return new StripDeadDebugInfoPass();
		case "strip-nonlinetable-debuginfo": return new StripNonLineTableDebugInfoPass();
		case "strip-dead-cg-profile": return new StripDeadCGProfilePass();
		// Only removes calls of llvm.dbg.declare, which are records here. annotation2metadata serves remarks only.
		case "strip-debug-declare", "annotation2metadata": return new NoOpModulePass();
		default: return null;
		}
	}

	/// The inliner as part of a module pipeline. Repeats after devirtualization do nothing without other passes.
	static ModulePass CreateInliner(bool mandatoryFirst)
	{
		let passes = new CGSCCPassManager();
		if (mandatoryFirst)
			passes.mPasses.Add(new InlinerPass(true));
		passes.mPasses.Add(new InlinerPass());
		return new PostOrderCGSCCAdaptor(passes);
	}

	/// On failure, error describes the problem.
	public static Result<ModulePassManager> Parse(StringView text, String error, ProfilePipelineOptions profile = null)
	{
		let builder = scope PassBuilder();
		builder.mText = text;
		builder.mError = error;
		builder.mProfile = profile;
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
		if (first == "cgscc")
			mText = start;
		else if (let pass = CreateCGSCCPass(first, firstOptions))
		{
			// The same for a pass on SCCs.
			delete pass;
			let passes = new CGSCCPassManager();
			manager.mPasses.Add(new PostOrderCGSCCAdaptor(passes));
			return ParseCGSCCPasses(passes);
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
				let passes = new FunctionPassManager();
				manager.mPasses.Add(new FunctionToModuleAdaptor(passes, options == "eager-inv"));
				if ((options != "eager-inv") && !options.IsEmpty)
					return Unknown(name);
				if (!Eat('(') || !ParseFunctionPasses(passes) || !Eat(')'))
					return false;
			}
			else if (name == "cgscc")
			{
				let passes = new CGSCCPassManager();
				manager.mPasses.Add(new PostOrderCGSCCAdaptor(passes));
				if (!Eat('(') || !ParseCGSCCPasses(passes) || !Eat(')'))
					return false;
			}
			else if (let nested = CreateCGSCCPass(name, options))
				manager.mPasses.Add(new PostOrderCGSCCAdaptor(nested));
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

	static CGSCCPass CreateCGSCCPass(StringView name, StringView options)
	{
		if ((name == "function-attrs") && (options.IsEmpty || (options == "skip-non-recursive-function-attrs")))
			return new PostOrderFunctionAttrsPass(!options.IsEmpty);
		if ((name == "inline") && (options.IsEmpty || (options == "only-mandatory")))
			return new InlinerPass(!options.IsEmpty);
		if (name == "inline")
		{
			let parts = scope List<StringView>(options.Split(';'));
			if (parts[0] == "early")
			{
				let limits = new InlineParams();
				limits.mThreshold = int.Parse(parts[1]).GetValueOrDefault();
				limits.mHint = int.Parse(parts[2]).GetValueOrDefault();
				return new InlinerPass(false, limits);
			}
			bool? defers = null;
			if (parts.Count > 1)
				defers = true;
			switch (parts[0])
			{
			case "O1": return new InlinerPass(1, 0, defers);
			case "O2": return new InlinerPass(2, 0, defers);
			case "O3": return new InlinerPass(3, 0, defers);
			case "Os": return new InlinerPass(2, 1, defers);
			case "Oz": return new InlinerPass(2, 2, defers);
			default: return null;
			}
		}
		if (!options.IsEmpty)
			return null;
		switch (name)
		{
		case "openmp-opt-cgscc", "coro-split", "coro-annotation-elide": return new UnportedCGSCCPass(name);
		case "argpromotion": return new ArgumentPromotionPass();
		case "no-op-cgscc": return new NoOpCGSCCPass();
		default: return null;
		}
	}

	bool ParseCGSCCPasses(CGSCCPassManager manager)
	{
		repeat
		{
			ParseName(let name, let options);
			switch (name)
			{
			case "cgscc":
				if (!Eat('(') || !ParseCGSCCPasses(manager) || !Eat(')'))
					return false;
				continue;
			case "devirt":
				let passes = new CGSCCPassManager();
				let count = int.Parse(options);
				manager.mPasses.Add(new DevirtSCCRepeatedPass(passes, count.GetValueOrDefault()));
				if (count case .Err)
					return Unknown(name);
				if (!Eat('(') || !ParseCGSCCPasses(passes) || !Eat(')'))
					return false;
				continue;
			case "function":
				bool isEager = false, noRerun = false;
				for (let option in options.Split(';', .RemoveEmptyEntries))
				{
					switch (option)
					{
					case "eager-inv": isEager = true;
					case "no-rerun": noRerun = true;
					default: return Unknown(name);
					}
				}
				let passes = new FunctionPassManager();
				manager.mPasses.Add(new CGSCCToFunctionAdaptor(passes, isEager, noRerun));
				if (!Eat('(') || !ParseFunctionPasses(passes) || !Eat(')'))
					return false;
				continue;
			}
			if (let pass = CreateCGSCCPass(name, options))
			{
				manager.mPasses.Add(pass);
				continue;
			}
			var pass = CreateFunctionPass(name, options);
			if (pass == null)
			{
				if (let loopPass = CreateLoopPass(name, options))
					pass = new FunctionToLoopAdaptor(loopPass, loopPass.NeedsMemorySSA);
				else
					return Unknown(name);
			}
			manager.mPasses.Add(new CGSCCToFunctionAdaptor(pass));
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
