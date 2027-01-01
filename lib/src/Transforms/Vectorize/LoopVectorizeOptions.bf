// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the command line options in llvm/lib/Transforms/Vectorize/{LoopVectorize,LoopVectorizationLegality}.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;

namespace BeefLLVM.Transforms.Vectorize;

enum TailFoldingStyle
{
	/// Don't use tail folding.
	None,
	/// Use predicate only to mask operations on data in the loop, computed by a comparison.
	DataWithoutLaneMask,
	/// The same, with llvm.get.active.lane.mask
	Data,
	/// Use predicate to control both data and control flow.
	DataAndControlFlow,
	/// The same without a runtime check of the trip count, which the increment must then not exceed
	DataAndControlFlowWithoutRuntimeCheck,
	DataWithEVL
}

enum PreferPredicateKind
{
	ScalarEpilogue,
	PredicateElseScalarEpilogue,
	PredicateOrDontVectorize
}

/// The values of the command line options, which have the same names.
class LoopVectorizeOptions
{
	public static readonly String[?] cOptions = .("enable-epilogue-vectorization", "epilogue-vectorization-force-VF",
		"epilogue-vectorization-minimum-VF", "vectorizer-min-trip-count", "vectorize-memory-check-threshold", "enable-wide-lane-mask",
		"vectorizer-maximize-bandwidth", "enable-interleaved-mem-accesses", "enable-masked-interleaved-mem-accesses", "force-target-num-scalar-regs",
		"force-target-num-vector-regs", "force-target-max-scalar-interleave", "force-target-max-vector-interleave", "force-target-instruction-cost",
		"force-target-supports-scalable-vectors", "small-loop-cost", "loop-vectorize-with-block-frequency", "enable-loadstore-runtime-interleave",
		"vectorize-num-stores-pred", "enable-ind-var-reg-heur", "enable-cond-stores-vec", "max-nested-scalar-reduction-interleave",
		"prefer-inloop-reductions", "force-ordered-reductions", "prefer-predicated-reduction-select", "enable-vplan-native-path",
		"vplan-build-stress-test", "interleave-loops", "vectorize-loops", "force-widen-divrem-via-safe-divisor",
		"vectorizer-maximize-bandwidth-for-vector-calls", "enable-early-exit-vectorization", "vectorizer-consider-reg-pressure", "enable-if-conversion",
		"lv-strided-pointer-ivs", "hints-allow-reordering", "vectorize-scev-check-threshold", "pragma-vectorize-scev-check-threshold",
		"enable-histogram-loop-vectorization", "force-vector-width", "force-vector-interleave", "hoist-runtime-checks", "runtime-memory-check-threshold",
		"prefer-predicate-over-epilogue", "force-tail-folding-style", "scalable-vectorization", "vector-library", "max-interleave-group-factor",
		"laa-speculate-unit-stride");

	public bool mEnableEpilogueVectorization = true;
	public int mEpilogueVectorizationForceVF = 1;
	public int mEpilogueVectorizationMinimumVF = 0;
	public int mVectorizerMinTripCount = 16;
	public int mVectorizeMemoryCheckThreshold = 128;
	public bool mEnableWideLaneMask = false;
	public bool mVectorizerMaximizeBandwidth = false;
	public bool mEnableInterleavedMemAccesses = false;
	public bool mEnableMaskedInterleavedMemAccesses = false;
	public int mForceTargetNumScalarRegs = 0;
	public int mForceTargetNumVectorRegs = 0;
	public int mForceTargetMaxScalarInterleave = 0;
	public int mForceTargetMaxVectorInterleave = 0;
	public int mForceTargetInstructionCost = 0;
	public bool mForceTargetSupportsScalableVectors = false;
	public int mSmallLoopCost = 20;
	public bool mLoopVectorizeWithBlockFrequency = true;
	public bool mEnableLoadstoreRuntimeInterleave = true;
	public int mVectorizeNumStoresPred = 1;
	public bool mEnableIndVarRegHeur = true;
	public bool mEnableCondStoresVec = true;
	public int mMaxNestedScalarReductionInterleave = 2;
	public bool mPreferInloopReductions = false;
	public bool mForceOrderedReductions = false;
	public bool mPreferPredicatedReductionSelect = false;
	public bool mEnableVplanNativePath = false;
	public bool mVplanBuildStressTest = false;
	public bool mInterleaveLoops = true;
	public bool mVectorizeLoops = true;
	public bool mForceWidenDivremViaSafeDivisor = false;
	public bool mVectorizerMaximizeBandwidthForVectorCalls = true;
	public bool mEnableEarlyExitVectorization = true;
	public bool mVectorizerConsiderRegPressure = false;
	public bool mEnableIfConversion = true;
	public bool mLvStridedPointerIvs = false;
	public bool mHintsAllowReordering = true;
	public int mVectorizeScevCheckThreshold = 16;
	public int mPragmaVectorizeScevCheckThreshold = 128;
	public bool mEnableHistogramLoopVectorization = false;
	public int mForceVectorWidth = 0;
	public int mForceVectorInterleave = 0;
	public bool mHoistRuntimeChecks = true;
	public int mRuntimeMemoryCheckThreshold = 8;
	/// Not set unless the option was given
	public PreferPredicateKind? mPreferPredicateOverEpilogue;
	public TailFoldingStyle? mForceTailFoldingStyle;
	HashSet<String> mGiven = new .() ~ DeleteContainerAndItems!(_);

	public bool IsGiven(StringView name) => mGiven.ContainsAlt(name);

	public this(AnalysisManager analyses)
	{
		int Number(StringView name, int defaultValue)
		{
			let values = scope List<StringView>();
			analyses.GetOptionValues(name, values);
			if (values.IsEmpty)
				return defaultValue;
			mGiven.Add(new .(name));
			return analyses.GetOption(name, defaultValue);
		}
		bool Flag(StringView name, bool defaultValue)
		{
			if (analyses.HasFlag(name))
			{
				mGiven.Add(new .(name));
				return true;
			}
			return Number(name, defaultValue ? 1 : 0) != 0;
		}
		mEnableEpilogueVectorization = Flag("enable-epilogue-vectorization", mEnableEpilogueVectorization);
		mEpilogueVectorizationForceVF = Number("epilogue-vectorization-force-VF", mEpilogueVectorizationForceVF);
		mEpilogueVectorizationMinimumVF = Number("epilogue-vectorization-minimum-VF", mEpilogueVectorizationMinimumVF);
		mVectorizerMinTripCount = Number("vectorizer-min-trip-count", mVectorizerMinTripCount);
		mVectorizeMemoryCheckThreshold = Number("vectorize-memory-check-threshold", mVectorizeMemoryCheckThreshold);
		mEnableWideLaneMask = Flag("enable-wide-lane-mask", mEnableWideLaneMask);
		mVectorizerMaximizeBandwidth = Flag("vectorizer-maximize-bandwidth", mVectorizerMaximizeBandwidth);
		mEnableInterleavedMemAccesses = Flag("enable-interleaved-mem-accesses", mEnableInterleavedMemAccesses);
		mEnableMaskedInterleavedMemAccesses = Flag("enable-masked-interleaved-mem-accesses", mEnableMaskedInterleavedMemAccesses);
		mForceTargetNumScalarRegs = Number("force-target-num-scalar-regs", mForceTargetNumScalarRegs);
		mForceTargetNumVectorRegs = Number("force-target-num-vector-regs", mForceTargetNumVectorRegs);
		mForceTargetMaxScalarInterleave = Number("force-target-max-scalar-interleave", mForceTargetMaxScalarInterleave);
		mForceTargetMaxVectorInterleave = Number("force-target-max-vector-interleave", mForceTargetMaxVectorInterleave);
		mForceTargetInstructionCost = Number("force-target-instruction-cost", mForceTargetInstructionCost);
		mForceTargetSupportsScalableVectors = Flag("force-target-supports-scalable-vectors", mForceTargetSupportsScalableVectors);
		mSmallLoopCost = Number("small-loop-cost", mSmallLoopCost);
		mLoopVectorizeWithBlockFrequency = Flag("loop-vectorize-with-block-frequency", mLoopVectorizeWithBlockFrequency);
		mEnableLoadstoreRuntimeInterleave = Flag("enable-loadstore-runtime-interleave", mEnableLoadstoreRuntimeInterleave);
		mVectorizeNumStoresPred = Number("vectorize-num-stores-pred", mVectorizeNumStoresPred);
		mEnableIndVarRegHeur = Flag("enable-ind-var-reg-heur", mEnableIndVarRegHeur);
		mEnableCondStoresVec = Flag("enable-cond-stores-vec", mEnableCondStoresVec);
		mMaxNestedScalarReductionInterleave = Number("max-nested-scalar-reduction-interleave", mMaxNestedScalarReductionInterleave);
		mPreferInloopReductions = Flag("prefer-inloop-reductions", mPreferInloopReductions);
		mForceOrderedReductions = Flag("force-ordered-reductions", mForceOrderedReductions);
		mPreferPredicatedReductionSelect = Flag("prefer-predicated-reduction-select", mPreferPredicatedReductionSelect);
		mEnableVplanNativePath = Flag("enable-vplan-native-path", mEnableVplanNativePath);
		mVplanBuildStressTest = Flag("vplan-build-stress-test", mVplanBuildStressTest);
		mInterleaveLoops = Flag("interleave-loops", mInterleaveLoops);
		mVectorizeLoops = Flag("vectorize-loops", mVectorizeLoops);
		mForceWidenDivremViaSafeDivisor = Flag("force-widen-divrem-via-safe-divisor", mForceWidenDivremViaSafeDivisor);
		mVectorizerMaximizeBandwidthForVectorCalls = Flag("vectorizer-maximize-bandwidth-for-vector-calls", mVectorizerMaximizeBandwidthForVectorCalls);
		mEnableEarlyExitVectorization = Flag("enable-early-exit-vectorization", mEnableEarlyExitVectorization);
		mVectorizerConsiderRegPressure = Flag("vectorizer-consider-reg-pressure", mVectorizerConsiderRegPressure);
		mEnableIfConversion = Flag("enable-if-conversion", mEnableIfConversion);
		mLvStridedPointerIvs = Flag("lv-strided-pointer-ivs", mLvStridedPointerIvs);
		mHintsAllowReordering = Flag("hints-allow-reordering", mHintsAllowReordering);
		mVectorizeScevCheckThreshold = Number("vectorize-scev-check-threshold", mVectorizeScevCheckThreshold);
		mPragmaVectorizeScevCheckThreshold = Number("pragma-vectorize-scev-check-threshold", mPragmaVectorizeScevCheckThreshold);
		mEnableHistogramLoopVectorization = Flag("enable-histogram-loop-vectorization", mEnableHistogramLoopVectorization);
		mForceVectorWidth = Number("force-vector-width", mForceVectorWidth);
		mForceVectorInterleave = Number("force-vector-interleave", mForceVectorInterleave);
		mHoistRuntimeChecks = Flag("hoist-runtime-checks", mHoistRuntimeChecks);
		mRuntimeMemoryCheckThreshold = Number("runtime-memory-check-threshold", mRuntimeMemoryCheckThreshold);

		let values = scope List<StringView>();
		analyses.GetOptionValues("prefer-predicate-over-epilogue", values);
		if (!values.IsEmpty)
		{
			switch (values[0])
			{
			case "scalar-epilogue": mPreferPredicateOverEpilogue = .ScalarEpilogue;
			case "predicate-else-scalar-epilogue": mPreferPredicateOverEpilogue = .PredicateElseScalarEpilogue;
			case "predicate-dont-vectorize": mPreferPredicateOverEpilogue = .PredicateOrDontVectorize;
			default: analyses.ReportUnsupported(scope $"-prefer-predicate-over-epilogue={values[0]}");
			}
		}
		values.Clear();
		analyses.GetOptionValues("force-tail-folding-style", values);
		if (!values.IsEmpty)
		{
			switch (values[0])
			{
			case "none": mForceTailFoldingStyle = .None;
			case "data": mForceTailFoldingStyle = .Data;
			case "data-without-lane-mask": mForceTailFoldingStyle = .DataWithoutLaneMask;
			case "data-and-control": mForceTailFoldingStyle = .DataAndControlFlow;
			case "data-and-control-without-rt-check": mForceTailFoldingStyle = .DataAndControlFlowWithoutRuntimeCheck;
			default: analyses.ReportUnsupported(scope $"-force-tail-folding-style={values[0]}");
			}
		}
		values.Clear();
		// Only of interest for targets with scalable vectors
		analyses.GetOptionValues("scalable-vectorization", values);
		if (mForceTargetSupportsScalableVectors || mEnableHistogramLoopVectorization)
			analyses.ReportUnsupported("vectorization with scalable vectors or histograms");
	}
}
