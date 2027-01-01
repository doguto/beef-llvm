// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Passes/PassBuilderPipelines.cpp
using System;

namespace BeefLLVM.Passes;

/// Writes the pipelines of the optimization levels as text for PassBuilder, in the way upstream prints them. Options of its own there:
/// inline<O1> and so on use the limits of that level.
class DefaultPipeline
{
	/// 1 to 3
	int mLevel = 2;
	/// 1 for Os, 2 for Oz
	int mSizeLevel;
	bool mVectorizeLoops, mVectorizeSLP;
	StringView mName;
	String mText;
	/// Null without profiles
	ProfilePipelineOptions mProfile;

	const String cInstCombine = "instcombine<max-iterations=1;no-verify-fixpoint>";

	/// scc-oz-module-inliner: only the pipeline around the inliner
	public static void WriteInliner(StringView level, String text, ProfilePipelineOptions profile = null)
	{
		let pipeline = scope DefaultPipeline() { mName = level, mText = text, mProfile = profile };
		if (level == "Oz")
			pipeline.mSizeLevel = 2;
		pipeline.WriteInliner();
	}

	/// Fails for names that are not a level. O0 has a pipeline as well.
	public static bool Write(StringView level, String text, ProfilePipelineOptions profile = null)
	{
		let pipeline = scope DefaultPipeline() { mName = level, mText = text, mProfile = profile };
		switch (level)
		{
		case "O0":
			pipeline.WriteProfileO0();
			pipeline.Add("always-inline,coro-early,cgscc(coro-split),coro-cleanup,alloc-token,function(annotation-remarks)");
			return true;
		case "O1": pipeline.mLevel = 1;
		case "O2":
		case "O3": pipeline.mLevel = 3;
		case "Os": pipeline.mSizeLevel = 1;
		case "Oz": pipeline.mSizeLevel = 2;
		default: return false;
		}
		let isVectorizing = (pipeline.mLevel > 1) && (pipeline.mSizeLevel < 2);
		pipeline.mVectorizeLoops = isVectorizing;
		pipeline.mVectorizeSLP = isVectorizing;
		pipeline.WriteModule();
		return true;
	}

	void Add(StringView passes)
	{
		if (!mText.IsEmpty && !mText.EndsWith('('))
			mText.Append(',');
		mText.Append(passes);
	}

	void SimplifyCFG(StringView options = "") { Add(scope $"simplifycfg<{options}>"); }

	void WriteModule()
	{
		Add("memprof-remove-attributes,annotation2metadata,forceattrs");
		if (mProfile?.mNeedsDiscriminators ?? false)
			Add("function(add-discriminators)");
		WriteSimplification();
		WriteOptimization();
		Add("function(annotation-remarks)");
	}

	bool Is(ProfilePipelineOptions.Action action) => (mProfile != null) && (mProfile.mAction == action);

	void WriteProfileO0()
	{
		if (mProfile?.mHasProbes ?? false)
			Add("pseudo-probe");
		if (Is(.Instrument))
			Add("pgo-instr-gen,instrprof<O0>");
		else if (Is(.UseCounters))
			Add("pgo-instr-use<pipeline>,require<profile-summary>");
		Add("function(ee-instrument<>)");
		if (mProfile?.mNeedsDiscriminators ?? false)
			Add("function(add-discriminators)");
		if (Is(.UseSamples))
			Add("sample-profile<O0>,require<profile-summary>");
	}

	/// Inlines small functions first, as that makes counters cheaper and more exact.
	void WritePreInliner()
	{
		if (!mProfile.mInlinesFirst)
			return;
		let hint = (mSizeLevel > 0) ? mProfile.mInlineThreshold : 325;
		Add(scope $"cgscc(inline<only-mandatory>,inline<early;{mProfile.mInlineThreshold};{hint}>");
		Add("function<eager-inv>(sroa<modify-cfg>,early-cse<>");
		SimplifyCFG("switch-range-to-icmp");
		Add(cInstCombine);
		mText.Append("))");
		Add("globaldce");
	}

	/// Adds counters or uses their profile. After inlining, the counters are about functions in their contexts.
	void WriteCounters(ProfilePipelineOptions.Action action, bool isContextual)
	{
		if (action == .UseCounters)
		{
			Add(isContextual ? "pgo-instr-use<cs>,require<profile-summary>" : "pgo-instr-use<pipeline>,require<profile-summary>");
			return;
		}
		Add(isContextual ? "pgo-instr-gen<cs>" : "pgo-instr-gen");
		if (mProfile.mRotates)
		{
			Add((mSizeLevel == 2) ? "function<eager-inv>(loop(loop-rotate<no-header-duplication;no-prepare-for-lto>))" :
				"function<eager-inv>(loop(loop-rotate<header-duplication;no-prepare-for-lto>))");
		}
		Add(isContextual ? "instrprof<cs>" : "instrprof<pipeline>");
	}

	void WriteSimplification()
	{
		if (mProfile?.mHasProbes ?? false)
			Add("pseudo-probe");
		Add("inferattrs,coro-early");
		Add("function<eager-inv>(ee-instrument<>,lower-expect");
		SimplifyCFG();
		Add("sroa<modify-cfg>,early-cse<>");
		if (mLevel == 3)
			Add("callsite-splitting");
		mText.Append(')');
		if (Is(.UseSamples))
			Add("sample-profile<pipeline>,require<profile-summary>,pgo-icall-prom<lto;sample>");
		Add("openmp-opt");
		Add((mSizeLevel == 0) ? "ipsccp" : "ipsccp<no-func-spec>");
		Add("called-value-propagation,globalopt");
		Add("function<eager-inv>(mem2reg");
		Add(cInstCombine);
		SimplifyCFG("switch-range-to-icmp");
		mText.Append(')');
		let usesMemory = (mProfile != null) && !mProfile.mMemoryFile.IsEmpty;
		if (Is(.Instrument) || Is(.UseCounters) || usesMemory)
			WritePreInliner();
		if (Is(.Instrument) || Is(.UseCounters))
		{
			WriteCounters(mProfile.mAction, false);
			Add("pgo-icall-prom");
		}
		if ((mProfile != null) && (mProfile.mContextAction == .Instrument))
			Add("pgo-instr-gen<variables>");
		if (usesMemory)
			Add("memprof-use<pipeline>");
		if (Is(.UseSamples) || Is(.UseCounters))
			Add("pgo-force-function-attrs");
		Add("always-inline");
		WriteInliner();
		Add("deadargelim,coro-cleanup,globalopt,globaldce");
	}

	void WriteInliner()
	{
		Add("require<globals-aa>,function(invalidate<aa>),require<profile-summary>");
		let deferral = (mProfile?.mDefers ?? false) ? ";defer" : "";
		Add(scope $"cgscc(devirt<4>(inline<{mName}{deferral}>,function-attrs<skip-non-recursive-function-attrs>");
		if (mLevel == 3)
			Add("argpromotion");
		if ((mLevel > 1) && (mSizeLevel == 0))
			Add("openmp-opt-cgscc");
		Add("function<eager-inv;no-rerun>(sroa<modify-cfg>,early-cse<memssa>");
		if (mLevel == 1)
			WriteFunctionO1();
		else
			WriteFunction();
		mText.Append(')');
		Add("function-attrs,function(require<should-not-run-function-passes>),coro-split,coro-annotation-elide))");
		Add("function(invalidate<should-not-run-function-passes>)");
	}

	/// Counts of functions only change if the profile comes from counters.
	StringView TailCalls => Is(.UseCounters) ? "tailcallelim" : "tailcallelim<keep-counts>";

	void WriteLoops()
	{
		Add("loop-mssa(loop-instsimplify,loop-simplifycfg,licm<no-allowspeculation>");
		Add((mSizeLevel == 2) ? "loop-rotate<no-header-duplication;no-prepare-for-lto>" : "loop-rotate<header-duplication;no-prepare-for-lto>");
		Add("licm<allowspeculation>");
		Add((mLevel == 3) ? "simple-loop-unswitch<nontrivial;trivial>)" : "simple-loop-unswitch<no-nontrivial;trivial>)");
		SimplifyCFG("switch-range-to-icmp");
		Add(cInstCombine);
		Add("loop(loop-idiom,indvars");
		if (mLevel > 1)
			Add((mLevel == 3) ? "extra-simple-loop-unswitch-passes<nontrivial>" : "extra-simple-loop-unswitch-passes");
		Add(scope $"loop-deletion,loop-unroll-full<O{mLevel}>),sroa<modify-cfg>");
	}

	/// Leaves out what takes much time.
	void WriteFunctionO1()
	{
		SimplifyCFG("switch-range-to-icmp");
		Add(cInstCombine);
		Add("libcalls-shrinkwrap");
		SimplifyCFG("switch-range-to-icmp");
		Add("reassociate");
		WriteLoops();
		Add("memcpyopt,sccp,bdce");
		Add(cInstCombine);
		Add("coro-elide,adce");
		SimplifyCFG("switch-range-to-icmp");
		Add(cInstCombine);
	}

	void WriteFunction()
	{
		Add("speculative-execution<only-if-divergent-target>,jump-threading,correlated-propagation");
		SimplifyCFG("switch-range-to-icmp");
		Add(cInstCombine);
		Add("aggressive-instcombine");
		if (mSizeLevel == 0)
			Add("libcalls-shrinkwrap");
		if (Is(.UseCounters) && (mSizeLevel == 0))
			Add("pgo-memop-opt");
		Add(TailCalls);
		SimplifyCFG("switch-range-to-icmp");
		Add("reassociate,constraint-elimination");
		WriteLoops();
		Add("vector-combine<early>,mldst-motion<no-split-footer-bb>,gvn<>,sccp,bdce");
		Add(cInstCombine);
		Add("jump-threading,correlated-propagation,adce,memcpyopt,dse,move-auto-init,loop-mssa(licm<allowspeculation>),coro-elide");
		SimplifyCFG("switch-range-to-icmp;switch-to-arithmetic;hoist-common-insts;sink-common-insts");
		Add(cInstCombine);
	}

	void WriteVectorization()
	{
		Add(mVectorizeLoops ? "loop-vectorize<no-interleave-forced-only;no-vectorize-forced-only;in-default-pipeline>" :
			"loop-vectorize<no-interleave-forced-only;vectorize-forced-only;>");
		Add("drop-unnecessary-assumes<drop-deref>,infer-alignment,loop-load-elim");
		Add(cInstCombine);
		SimplifyCFG("forward-switch-cond;switch-range-to-icmp;switch-to-arithmetic;switch-to-lookup;no-keep-loops;hoist-common-insts;sink-common-insts");
		if (mVectorizeSLP)
			Add("slp-vectorizer");
		Add("vector-combine");
		Add(cInstCombine);
		Add(scope $"loop-unroll<O{mLevel}>,transform-warning,sroa<preserve-cfg>,infer-alignment");
		Add(cInstCombine);
		Add("loop-mssa(licm<allowspeculation>),alignment-from-assumptions");
	}

	void WriteOptimization()
	{
		Add("elim-avail-extern,rpo-function-attrs");
		if ((mProfile != null) && (mProfile.mContextAction != .None))
			WriteCounters(mProfile.mContextAction, true);
		Add("recompute-globalsaa");
		Add("function<eager-inv>(drop-unnecessary-assumes,float2int,lower-constant-intrinsics");
		if (mLevel == 3)
			Add("chr");
		Add((mSizeLevel == 2) ? "loop(loop-rotate<no-header-duplication;no-prepare-for-lto>" : "loop(loop-rotate<header-duplication;no-prepare-for-lto>");
		Add("loop-deletion),loop-distribute,inject-tli-mappings");
		WriteVectorization();
		Add("loop-sink,instsimplify,div-rem-pairs");
		Add(TailCalls);
		SimplifyCFG("switch-range-to-icmp;switch-to-arithmetic;hoist-loads-stores-with-cond-faulting;speculate-unpredictables");
		mText.Append(')');
		Add("alloc-token,globaldce,constmerge,cg-profile,rel-lookup-table-converter");
	}
}
