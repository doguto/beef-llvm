// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/InlineCost.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Analysis;

/// Limits of the inliner. Null where there is none.
class InlineParams
{
	const int cDefaultThreshold = 225;
	const int cOptSizeThreshold = 50;
	const int cOptMinSizeThreshold = 5;
	const int cAggressiveThreshold = 250;
	public const int cIndirectCallThreshold = 100;

	public int mThreshold = -1;
	public int? mHint, mCold, mOptSize, mOptMinSize, mHotCallSite, mLocallyHotCallSite, mColdCallSite;
	public bool mComputeFull, mAllowRecursive;

	/// Null for an option that is not given.
	public static int? GetOption(AnalysisManager analyses, StringView name)
	{
		let value = analyses.GetOption(name, int.MinValue);
		return (value == int.MinValue) ? (int?)null : value;
	}

	public this() { }

	public this(AnalysisManager analyses, int? threshold = null)
	{
		let forced = GetOption(analyses, "inline-threshold");
		mThreshold = forced ?? threshold ?? analyses.GetOption("inlinedefault-threshold", cDefaultThreshold);
		mHint = analyses.GetOption("inlinehint-threshold", 325);
		mHotCallSite = analyses.GetOption("hot-callsite-threshold", 3000);
		mLocallyHotCallSite = GetOption(analyses, "locally-hot-callsite-threshold");
		mColdCallSite = analyses.GetOption("inline-cold-callsite-threshold", 45);
		let cold = GetOption(analyses, "inlinecold-threshold");
		if (!forced.HasValue)
		{
			mOptMinSize = cOptMinSizeThreshold;
			mOptSize = cOptSizeThreshold;
			mCold = cold ?? 45;
		}
		else
			mCold = cold;
	}

	/// For the levels of the default pipelines. The size level is 1 for Os and 2 for Oz.
	public static InlineParams ForLevel(AnalysisManager analyses, int level, int sizeLevel)
	{
		let result = new InlineParams(analyses, (level > 2) ? cAggressiveThreshold : (sizeLevel == 1) ? cOptSizeThreshold :
			(sizeLevel == 2) ? cOptMinSizeThreshold : (int?)null);
		if (level > 2)
			result.mLocallyHotCallSite = analyses.GetOption("locally-hot-callsite-threshold", 525);
		return result;
	}

	/// For an indirect call that inlining would make direct.
	public InlineParams ForIndirectCall()
	{
		let result = new InlineParams();
		result.mThreshold = cIndirectCallThreshold;
		result.mHint = mHint;
		result.mCold = mCold;
		result.mOptSize = mOptSize;
		result.mOptMinSize = mOptMinSize;
		result.mHotCallSite = mHotCallSite;
		result.mLocallyHotCallSite = mLocallyHotCallSite;
		result.mColdCallSite = mColdCallSite;
		result.mComputeFull = mComputeFull;
		result.mAllowRecursive = mAllowRecursive;
		return result;
	}
}

/// What inlining a call costs, or why it has to be or cannot be inlined.
struct InlineCost
{
	const int cAlways = int32.MinValue, cNever = int32.MaxValue;

	public int mCost;
	public int mThreshold;
	public int mStaticBonus;
	/// What the analysis of the profile found, if there was one (CostBenefitPair)
	public struct Benefit : this(APInt mSize, APInt mSavings);
	public Benefit? mBenefit;
	/// Of the callers of the inliner's remarks. Null for a cost compared with a threshold.
	public StringView mReason;

	public static Self Always(StringView reason) => .() { mCost = cAlways, mReason = reason };
	public static Self Never(StringView reason) => .() { mCost = cNever, mReason = reason };

	public Self With(Benefit? benefit)
	{
		var result = this;
		result.mBenefit = benefit;
		return result;
	}

	public bool IsAlways => mCost == cAlways;
	public bool IsNever => mCost == cNever;
	public bool IsVariable => !IsAlways && !IsNever;
	/// Whether to inline.
	public bool IsFavorable => mCost < mThreshold;
	/// How much is left up to the threshold.
	public int Delta => mThreshold - mCost;

	public override void ToString(String strBuffer)
	{
		if (IsAlways)
			strBuffer.Append("(cost=always)");
		else if (IsNever)
			strBuffer.Append("(cost=never)");
		else
			strBuffer.AppendF($"(cost={mCost}, threshold={mThreshold})");
		if (!mReason.IsEmpty)
			strBuffer.AppendF($": {mReason}");
	}
}

/// Goes through the called function as it would be with the arguments of one call and adds up what remains.
class InlineCostAnalyzer
{
	const int cLoopPenalty = 25;
	const int cColdConventionPenalty = 2000;
	/// The most bytes that a recursive caller may get on its stack.
	const uint64 cMaxRecursiveStack = 1024;
	/// The most bytes in an alloca of variable size that inlining makes constant.
	const uint64 cMaxSimplifiedAlloca = 65536;

	struct Detail
	{
		public int mCostBefore, mCostAfter, mThresholdBefore, mThresholdAfter;
	}

	AnalysisManager mAnalyses;
	InlineParams mParams;
	/// Null if nobody computed one.
	ProfileSummaryInfo mSummary;
	/// Whether to ask for frequencies and for the library functions that exist. The printer does without.
	bool mUseAnalyses;
	TargetTransformInfo mTarget;
	DataLayout mLayout;
	IRFunction mFunc;
	CallBase mCall;

	bool mIsCallerRecursive, mIsRecursiveCall, mExposesReturnsTwice, mHasDynamicAlloca, mHasNoDuplicateCall, mHasReturn, mHasIndirectBranch,
		mHasForbiddenIntrinsic, mInitializesVarArgs;
	uint64 mAllocatedSize;
	int mNumInstructions, mNumAsmInstructions, mNumVectorInstructions;

	/// Constants, or arguments of the call.
	Dictionary<Value, Value> mSimplified = new .() ~ delete _;
	/// Pointers to allocas of the caller that may be split into scalars after inlining.
	Dictionary<Value, AllocaInst> mAllocas = new .() ~ delete _;
	/// Splittable ones, with what the instructions cost that would go away.
	Dictionary<AllocaInst, int> mSplittable = new .() ~ delete _;
	Dictionary<Value, (Value mBase, APInt mOffset)> mOffsets = new .() ~ delete _;
	HashSet<BasicBlock> mDead = new .() ~ delete _;
	Dictionary<BasicBlock, BasicBlock> mKnownSuccessors = new .() ~ delete _;
	bool mEliminatesLoads = true;
	HashSet<Value> mLoaded = new .() ~ delete _;

	int mNumConstantArgs, mNumOffsetArgs, mNumAllocaArgs, mNumPointerCompares, mNumPointerDifferences, mNumSimplified;

	bool mComputeFull, mBoostIndirectCalls, mUseCostBenefit;
	int mInstrCost, mCallPenalty;
	int mThreshold, mCost, mStaticBonus, mLoadEliminationCost, mVectorBonus, mSingleBlockBonus, mCostAtBlockStart, mColdSize;
	int mSavings, mLostSavings;
	bool mIsSingleBlock = true;
	bool mIsDecidedByCost;
	/// Whether the profile decided for inlining.
	bool? mBenefitDecision;
	InlineCost.Benefit? mBenefit;
	Dictionary<Instruction, Detail> mDetails ~ delete _;

	public this(CallBase call, IRFunction callee, InlineParams params_, AnalysisManager analyses, ProfileSummaryInfo summary, bool useAnalyses = true,
		bool boostIndirectCalls = true, bool withDetails = false)
	{
		mAnalyses = analyses;
		mParams = params_;
		mSummary = summary;
		mUseAnalyses = useAnalyses;
		mFunc = callee;
		mCall = call;
		// As upstream, the target features of the function that the first call analyzed calls count.
		mTarget = analyses.Get<TargetTransformInfo>(callee);
		mLayout = callee.mModule.mDataLayout;
		mBoostIndirectCalls = boostIndirectCalls;
		mInstrCost = analyses.GetOption("inline-instr-cost", 5);
		mCallPenalty = analyses.GetOption("inline-call-penalty", 25);
		mThreshold = params_.mThreshold;
		mUseCostBenefit = CanUseCostBenefit();
		mComputeFull = params_.mComputeFull || withDetails || (analyses.GetOption("inline-cost-full", analyses.HasFlag("inline-cost-full") ? 1 : 0) != 0) ||
			mUseCostBenefit;
		if (withDetails)
			mDetails = new .();
	}

	BlockFrequencyInfo FrequenciesOf(IRFunction func) => mUseAnalyses ? mAnalyses.Get<BlockFrequencyInfo>(func) : null;

	// Decisions that attributes make

	static bool IsNullDefined(IRFunction func) => IRFunction.IsNullPointerDefined(func);

	/// Returns null if the cost has to decide.
	public static InlineCost? GetTrivialDecision(CallBase call, IRFunction callee, AnalysisManager analyses)
	{
		if (callee == null)
			return InlineCost.Never("indirect call");
		if (callee.IsPresplitCoroutine)
			return InlineCost.Never("unsplited coroutine call");
		let allocaSpace = callee.mModule.mDataLayout.mAllocaAddressSpace;
		for (int i < call.mNumArgs)
		{
			if (call.ParamHasAttr(i, .ByVal) && ((int)call.GetOperand(i).mType.AddressSpace != (int)allocaSpace))
				return InlineCost.Never("byval arguments without alloca address space");
		}
		if (call.HasFnAttr(.AlwaysInline))
		{
			if (call.mAttributes.HasFn(.NoInline))
				return InlineCost.Never("noinline call site attribute");
			let obstacle = GetObstacle(callee);
			return obstacle.HasValue ? InlineCost.Never(obstacle.Value) : InlineCost.Always("always inline attribute");
		}
		let caller = call.Func;
		if ((!analyses.HasFlag("ignore-tti-inline-compatible") && !analyses.Get<TargetTransformInfo>(callee).AreInlineCompatible(caller, callee)) ||
			!analyses.Get<TargetLibraryInfo>(caller).AreInlineCompatible(analyses.Get<TargetLibraryInfo>(callee)) ||
			!InlineAttributes.AreCompatible(caller, callee))
			return InlineCost.Never("conflicting attributes");
		if (caller.HasOptNone)
			return InlineCost.Never("optnone attribute");
		if (!IsNullDefined(caller) && IsNullDefined(callee))
			return InlineCost.Never("nullptr definitions incompatible");
		if (callee.IsInterposable)
			return InlineCost.Never("interposable");
		if (callee.HasFnAttribute(.NoInline))
			return InlineCost.Never("noinline function attribute");
		if (call.HasFnAttr(.NoInline))
			return InlineCost.Never("noinline call site attribute");
		if (callee.HasFnAttribute("loader-replaceable"))
			return InlineCost.Never("loader replaceable function attribute");
		return null;
	}

	/// Why code of the function can be nowhere else, or null. (isInlineViable)
	public static StringView? GetObstacle(IRFunction func)
	{
		let returnsTwice = func.HasFnAttribute(.ReturnsTwice);
		for (let block in func.Blocks)
		{
			if (block.Terminator.mOpcode == .IndirectBr)
				return "contains indirect branches";
			if (IsAddressUsed(block))
				return "blockaddress used outside of callbr";
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				if (call.CalledFunction == func)
					return "recursive call";
				if (!returnsTwice && (call.mOpcode == .Call) && call.HasFnAttr(.ReturnsTwice))
					return "exposes returns-twice attribute";
				switch (call.IntrinsicID)
				{
				case .IcallBranchFunnel: return "disallowed inlining of @llvm.icall.branch.funnel";
				case .Localescape: return "disallowed inlining of @llvm.localescape";
				case .VaStart: return "contains VarArgs initialized with va_start";
				default:
				}
			}
		}
		return null;
	}

	static bool IsAddressUsed(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			let address = use.mUser as BlockAddress;
			if (address == null)
				continue;
			for (let user in address.Uses)
			{
				if ((user.mUser as Instruction)?.mOpcode != .CallBr)
					return true;
			}
		}
		return false;
	}

	public static InlineCost GetCost(CallBase call, InlineParams params_, AnalysisManager analyses, ProfileSummaryInfo summary)
	{
		return GetCostOf(call, call.CalledFunction, params_, analyses, summary, true);
	}

	/// If the call went to a certain function.
	public static InlineCost GetCostOf(CallBase call, IRFunction callee, InlineParams params_, AnalysisManager analyses, ProfileSummaryInfo summary = null,
		bool useAnalyses = false)
	{
		let decision = GetTrivialDecision(call, callee, analyses);
		if (decision.HasValue)
			return decision.Value;
		if (analyses.HasFlag("inline-all-viable-calls") && !GetObstacle(callee).HasValue)
			return .Always("Inlining forced by -inline-all-viable-calls");
		let analyzer = scope Self(call, callee, params_, analyses, summary, useAnalyses);
		let reason = analyzer.Analyze();
		if (analyzer.mBenefitDecision.HasValue)
			return (analyzer.mBenefitDecision.Value ? InlineCost.Always("benefit over cost") : InlineCost.Never("cost over benefit")).With(analyzer.mBenefit);
		if (analyzer.mIsDecidedByCost)
			return .() { mCost = analyzer.mCost, mThreshold = analyzer.mThreshold, mStaticBonus = analyzer.mStaticBonus, mBenefit = analyzer.mBenefit };
		return reason.HasValue ? .Never(reason.Value) : .Always("empty function");
	}

	static bool IsSoleCallToLocal(CallBase call, IRFunction callee) => callee.mLinkage.IsLocal && callee.HasOneLiveUse && (call.CalledFunction == callee);

	/// A number in a string attribute, or null.
	static int? GetNumber(IRAttribute attr)
	{
		if ((attr != null) && (attr.mString != null) && (int.Parse(attr.mString) case .Ok(let value)))
			return value;
		return null;
	}

	public static int? GetNumber(CallBase call, StringView key) => GetNumber(call.mAttributes.mFn?.Get(key) ?? call.CalledFunction?.mAttributes.mFn?.Get(key));

	// Costs

	void Add(int64 cost)
	{
		mCost = Math.Clamp(Math.Clamp(cost, int32.MinValue, int32.MaxValue) + mCost, int32.MinValue, int32.MaxValue);
	}

	/// What the call itself takes, which inlining saves.
	int CallSiteCost
	{
		get
		{
			int cost = 0;
			for (int i < mCall.mNumArgs)
			{
				if (!mCall.ParamHasAttr(i, .ByVal))
				{
					cost += mInstrCost;
					continue;
				}
				// A load and a store for each word, up to what a call of memcpy takes.
				let type = (mCall.mAttributes.GetParam(i)?.Get(.ByVal) ?? mFunc.mAttributes.GetParam(i).Get(.ByVal)).mType;
				let word = (uint64)mLayout.PointerBits(mCall.GetOperand(i).mType.AddressSpace);
				cost += 2 * (int)Math.Min(((uint64)mLayout.SizeInBits(type) + word - 1) / word, 8) * mInstrCost;
			}
			return Math.Min(cost + mInstrCost + mCallPenalty, int32.MaxValue);
		}
	}

	bool ShouldStop()
	{
		if (mComputeFull || (mCost < mThreshold))
			return false;
		mIsDecidedByCost = true;
		return true;
	}

	// Thresholds

	bool AllowsGrowth()
	{
		// Such code runs at most once.
		let block = (mCall.mOpcode == .Invoke) ? mCall.NormalDest : mCall.mParent;
		return block.Terminator.mOpcode != .Unreachable;
	}

	bool IsHotCallSite(BlockFrequencyInfo frequencies) => mSummary.IsHotCount(InlineProfile.GetCallCount(mSummary, mCall, frequencies));

	bool IsColdCallSite(BlockFrequencyInfo frequencies)
	{
		if ((mSummary != null) && mSummary.HasProfileSummary)
		{
			let count = InlineProfile.GetCallCount(mSummary, mCall, frequencies);
			if (count.HasValue)
				return mSummary.IsColdCount(count);
			// A call without samples in a function that has some is cold.
			return mSummary.HasSampleProfile && mCall.Func.HasProfileData;
		}
		if (frequencies == null)
			return false;
		let probability = BranchProbability.Get((uint64)mAnalyses.GetOption("cold-callsite-rel-freq", 2), 100);
		return frequencies[mCall.mParent].mValue < (frequencies[mCall.Func.mFirst] * probability).mValue;
	}

	int? GetHotThreshold(BlockFrequencyInfo frequencies)
	{
		if ((mSummary != null) && mSummary.HasProfileSummary && IsHotCallSite(frequencies))
			return mParams.mHotCallSite;
		if ((frequencies == null) || !mParams.mLocallyHotCallSite.HasValue)
			return null;
		let limit = APInt(128, frequencies.Entry.mValue) * APInt(128, (uint64)mAnalyses.GetOption("hot-callsite-rel-freq", 60));
		if ((limit.ActiveBits <= 64) && (frequencies[mCall.mParent].mValue >= limit.ZExtValue))
			return mParams.mLocallyHotCallSite;
		return null;
	}

	void ComputeThreshold()
	{
		if (!AllowsGrowth())
		{
			mThreshold = 0;
			return;
		}
		let caller = mCall.Func;
		void Lower(int? limit)
		{
			if (limit.HasValue)
				mThreshold = Math.Min(mThreshold, limit.Value);
		}
		void Raise(int? limit)
		{
			if (limit.HasValue)
				mThreshold = Math.Max(mThreshold, limit.Value);
		}
		int singleBlockPercent = 50, vectorPercent = mTarget.InlinerVectorBonusPercent, lastCallBonus = mTarget.LastCallToStaticBonus;
		void DropBonuses()
		{
			singleBlockPercent = 0;
			vectorPercent = 0;
			lastCallBonus = 0;
		}
		if (caller.HasMinSize)
		{
			Lower(mParams.mOptMinSize);
			singleBlockPercent = 0;
			vectorPercent = 0;
		}
		else
		{
			if (caller.HasOptSize)
				Lower(mParams.mOptSize);
			if (mFunc.HasFnAttribute(.InlineHint))
				Raise(mParams.mHint);
			let frequencies = FrequenciesOf(caller);
			let hot = GetHotThreshold(frequencies);
			if (!caller.HasOptSize && hot.HasValue)
				mThreshold = hot.Value;
			else if (IsColdCallSite(frequencies))
			{
				DropBonuses();
				Lower(mParams.mColdCallSite);
			}
			else if (mSummary != null)
			{
				let count = mFunc.EntryCount?.mValue.ZExtValue;
				if (mSummary.IsHotCount(count))
					Raise(mParams.mHint);
				else if (mFunc.HasFnAttribute(.Cold) || mSummary.IsColdCount(count))
				{
					DropBonuses();
					Lower(mParams.mCold);
				}
			}
		}
		mSingleBlockBonus = mThreshold * singleBlockPercent / 100;
		mVectorBonus = mThreshold * vectorPercent / 100;
		if (IsSoleCallToLocal(mCall, mFunc))
		{
			Add(-lastCallBonus);
			mStaticBonus = lastCallBonus;
		}
	}

	// Cost and benefit according to a profile

	bool CanUseCostBenefit()
	{
		if ((mSummary == null) || !mSummary.HasProfileSummary || !mUseAnalyses)
			return false;
		let option = InlineParams.GetOption(mAnalyses, "inline-enable-cost-benefit-analysis");
		if (option.HasValue || mAnalyses.HasFlag("inline-enable-cost-benefit-analysis"))
		{
			if (option.HasValue && (option.Value == 0))
				return false;
		}
		else if (!mSummary.HasInstrumentationProfile)
			return false;
		let count = mFunc.EntryCount;
		return (mCall.Func.EntryCount != null) && IsHotCallSite(FrequenciesOf(mCall.Func)) && (count != null) && !count.mValue.IsZero;
	}

	bool? AnalyzeBenefit()
	{
		if (!mUseCostBenefit || (mThreshold == 0))
			return null;
		let frequencies = FrequenciesOf(mFunc);
		var savings = APInt(128, 0);
		for (let block in mFunc.Blocks)
		{
			uint64 current = 0;
			for (let inst in block.Instructions)
			{
				bool isSaved;
				if (inst.mOpcode == .Br)
					isSaved = (inst.NumOperands == 3) && (GetSimplified(inst.GetOperand(0)) is ConstantInt);
				else if (inst.mOpcode == .Switch)
					isSaved = GetSimplified(inst.GetOperand(0)) is ConstantInt;
				else
					isSaved = mSimplified.ContainsKey(inst);
				if (isSaved)
					current += (uint64)mInstrCost;
			}
			savings += APInt(128, current) * APInt(128, frequencies.GetProfileCount(block).Value);
		}
		let entryCount = mFunc.EntryCount.mValue.ZExtValue;
		savings = (savings + APInt(128, entryCount / 2)).UDiv(APInt(128, entryCount));
		savings += APInt(128, (uint64)CallSiteCost);
		savings *= APInt(128, FrequenciesOf(mCall.Func).GetProfileCount(mCall.mParent).Value);

		// Cold code does not count, nor does what is small anyway.
		let allowance = mAnalyses.GetOption("inline-size-allowance", 100);
		var size = mCost - mColdSize;
		size = (size > allowance) ? size - allowance : 1;
		if (let forced = GetNumber(mCall, "inline-cycle-savings-for-test"))
			savings = APInt(128, (uint64)forced);
		if (let forced = GetNumber(mCall, "inline-runtime-cost-for-test"))
			size = forced;
		mBenefit = .(APInt(128, (uint64)size), savings);

		let threshold = APInt(128, mSummary.HotCountThreshold ?? uint64.MaxValue) * APInt(128, (uint64)size);
		let upper = mAnalyses.GetOption("inline-savings-multiplier", mTarget.InlineSavingsMultiplier);
		if (threshold.ULe(savings * APInt(128, (uint64)upper)))
			return true;
		let lower = mAnalyses.GetOption("inline-savings-profitable-multiplier", mTarget.InlineSavingsProfitableMultiplier);
		if ((savings * APInt(128, (uint64)lower)).ULt(threshold))
			return false;
		return null;
	}

	/// Returns why not to inline, or null.
	StringView? Decide()
	{
		// Loops are code that size cares about.
		if (mCall.Func.HasMinSize)
		{
			let tree = scope DominatorTree(mFunc);
			let loops = scope LoopInfo(tree);
			for (let loop in loops.mTopLevel)
			{
				if (!mDead.Contains(loop.Header))
					Add(cLoopPenalty);
			}
		}
		// The bonus for vectors was given in advance.
		if (mNumVectorInstructions <= mNumInstructions / 10)
			mThreshold -= mVectorBonus;
		else if (mNumVectorInstructions <= mNumInstructions / 2)
			mThreshold -= mVectorBonus / 2;
		if (let cost = GetNumber(mCall, "function-inline-cost"))
			mCost = cost;
		if (let factor = GetNumber(mCall, "function-inline-cost-multiplier"))
			mCost *= factor;
		if (let threshold = GetNumber(mCall, "function-inline-threshold"))
			mThreshold = threshold;
		mBenefitDecision = AnalyzeBenefit();
		if (mBenefitDecision.HasValue)
			return mBenefitDecision.Value ? null : "Cost over threshold.";
		mIsDecidedByCost = true;
		return (mCost < Math.Max(1, mThreshold)) ? null : "Cost over threshold.";
	}

	// What is known of values

	Value GetSimplified(Value value) => mSimplified.TryGetValue(value, let result) ? result : null;

	/// The value itself or what it becomes, if that is a constant.
	Constant GetConstant(Value value) => (value as Constant) ?? (GetSimplified(value) as Constant);

	AllocaInst GetAlloca(Value value) => (mAllocas.TryGetValue(value, let alloca) && mSplittable.ContainsKey(alloca)) ? alloca : null;

	void DisableSplitting(Value value)
	{
		let alloca = GetAlloca(value);
		if (alloca == null)
			return;
		let cost = mSplittable[alloca];
		mSplittable.Remove(alloca);
		Add(cost);
		mSavings -= cost;
		mLostSavings += cost;
	}

	/// An instruction that goes away if the alloca is split. Returns whether it does.
	bool UseAlloca(Value value, bool isSplittable)
	{
		let alloca = GetAlloca(value);
		if (alloca == null)
			return false;
		if (!isSplittable)
		{
			DisableSplitting(value);
			return false;
		}
		mSplittable[alloca] += mInstrCost;
		mSavings += mInstrCost;
		return true;
	}

	void DisableLoadElimination()
	{
		if (!mEliminatesLoads)
			return;
		Add(mLoadEliminationCost);
		mLoadEliminationCost = 0;
		mEliminatesLoads = false;
	}

	/// The value stands for the same address and alloca as another one.
	void CopyPointer(Value value, Value from, bool withOffset = true)
	{
		if (withOffset && mOffsets.TryGetValue(from, let offset))
			mOffsets[value] = offset;
		if (let alloca = GetAlloca(from))
			mAllocas[value] = alloca;
	}

	bool AddOffset(GEPOperator gep, ref APInt offset)
	{
		let indices = scope List<Value>();
		for (int i < gep.NumIndices)
		{
			let index = GetConstant(gep.GetIndex(i)) as ConstantInt;
			if (index == null)
				return false;
			indices.Add(index);
		}
		return GEPOperator.AccumulateConstantOffset(gep.mSourceType, indices, mLayout, ref offset);
	}

	/// The object that an argument points into. Returns whether the offset is known.
	bool StripOffsets(ref Value value, ref APInt offset)
	{
		if (!value.mType.IsPointer)
			return false;
		offset = APInt(mLayout.IndexBits(value.mType.AddressSpace), 0);
		let visited = scope HashSet<Value>();
		visited.Add(value);
		repeat
		{
			if (GEPOperator.Match(value, let gep))
			{
				if (!gep.IsInBounds || !AddOffset(gep, ref offset))
					return false;
				value = gep.Pointer;
			}
			else if (let alias = value as GlobalIndirect)
			{
				if (alias.mIsIFunc || alias.IsInterposable)
					break;
				value = alias.GetOperand(0);
			}
			else
				break;
		}
		while (visited.Add(value));
		return true;
	}

	bool Simplify(Instruction inst)
	{
		let operands = scope List<Constant>();
		for (int i < inst.NumOperands)
		{
			let operand = GetConstant(inst.GetOperand(i));
			if (operand == null)
				return false;
			operands.Add(operand);
		}
		let result = ConstantFolding.ConstantFoldInstOperands(inst, operands, mLayout);
		if (result == null)
			return false;
		mSimplified[inst] = result;
		return true;
	}

	bool IsFree(Instruction inst) => mTarget.GetInstructionCost(inst, .SizeAndLatency) == 0;

	// Instructions. The result says whether the instruction costs nothing.

	bool VisitDefault(Instruction inst)
	{
		if (IsFree(inst))
			return true;
		// Whatever uses a pointer in an unknown way needs the alloca in memory.
		for (int i < inst.NumOperands)
			DisableSplitting(inst.GetOperand(i));
		return false;
	}

	bool Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Alloca: return VisitAlloca((AllocaInst)inst);
		case .PHI:
			VisitPhi((PHINode)inst);
			return true;
		case .GetElementPtr: return VisitGEP((GetElementPtrInst)inst);
		case .BitCast:
			if (!Simplify(inst))
				CopyPointer(inst, inst.GetOperand(0));
			return true;
		case .PtrToInt:
			if (Simplify(inst))
				return true;
			let pointer = inst.GetOperand(0);
			CopyPointer(inst, pointer, inst.mType.ScalarSizeInBits == mLayout.PointerBits(pointer.mType.ScalarType.AddressSpace));
			return IsFree(inst);
		case .IntToPtr:
			if (Simplify(inst))
				return true;
			let integer = inst.GetOperand(0);
			CopyPointer(inst, integer, integer.mType.ScalarSizeInBits <= mLayout.PointerBits(inst.mType.ScalarType.AddressSpace));
			return IsFree(inst);
		case .ICmp, .FCmp: return VisitCompare((CmpInst)inst);
		case .FNeg:
			let operand = inst.GetOperand(0);
			let negated = InstructionSimplify.SimplifyFNegInst(GetConstant(operand) ?? operand, inst.FastMathFlags, SimplifyQuery(mLayout));
			if (negated is Constant)
				mSimplified[inst] = negated;
			if (negated != null)
				return true;
			DisableSplitting(operand);
			return false;
		case .Load:
			let load = (MemoryInst)inst;
			if (UseAlloca(load.Pointer, load.IsSimple))
				return true;
			// A second load of the same address probably goes away.
			if (mEliminatesLoads && !mLoaded.Add(load.Pointer) && load.IsUnordered)
			{
				mLoadEliminationCost += mInstrCost;
				return true;
			}
			Add(mAnalyses.GetOption("inline-memaccess-cost", 0));
			return false;
		case .Store:
			let store = (MemoryInst)inst;
			if (UseAlloca(store.Pointer, store.IsSimple))
				return true;
			DisableLoadElimination();
			Add(mAnalyses.GetOption("inline-memaccess-cost", 0));
			return false;
		case .ExtractValue:
			if (let aggregate = GetSimplified(inst.GetOperand(0)))
			{
				if (let value = InstructionSimplify.SimplifyExtractValueInst(aggregate, ((ValueIndexInst)inst).mIndices, SimplifyQuery(mLayout)))
				{
					mSimplified[inst] = value;
					return true;
				}
			}
			return VisitDefault(inst);
		case .InsertValue: return Simplify(inst) || VisitDefault(inst);
		case .Call, .Invoke, .CallBr: return VisitCall((CallBase)inst);
		case .Ret:
			// The first one just goes on after the call.
			let isFree = !mHasReturn;
			mHasReturn = true;
			return isFree;
		case .Br:
			return (inst.NumOperands == 1) || (GetConstant(inst.GetOperand(0)) is ConstantInt) || (inst.GetMetadata((.)MDKind.MakeImplicit) != null);
		case .Select: return VisitSelect(inst);
		case .Switch:
			if (GetConstant(inst.GetOperand(0)) is ConstantInt)
				return true;
			AddSwitch(inst);
			return false;
		case .IndirectBr:
			mHasIndirectBranch = true;
			return false;
		case .Resume, .CleanupRet, .CatchRet: return false;
		case .Unreachable: return true;
		default:
		}
		if (inst.IsCast)
		{
			if (Simplify(inst))
				return true;
			DisableSplitting(inst.GetOperand(0));
			switch (inst.mOpcode)
			{
			case .FPTrunc, .FPExt, .UIToFP, .SIToFP, .FPToUI, .FPToSI:
				if (mTarget.IsFPOpExpensive(inst.mType))
					Add(mCallPenalty);
			default:
			}
			return IsFree(inst);
		}
		return inst.IsBinaryOp ? VisitBinary(inst) : VisitDefault(inst);
	}

	bool VisitAlloca(AllocaInst alloca)
	{
		let count = alloca.GetOperand(0);
		DisableSplitting(count);
		let size = mLayout.AllocSize(alloca.mAllocatedType);
		static uint64 AddSaturating(uint64 a, uint64 b) => (a > uint64.MaxValue - b) ? uint64.MaxValue : a + b;
		let one = count as ConstantInt;
		if ((one == null) || !one.mValue.IsOne)
		{
			// The call may make a variable size constant.
			if (let known = GetSimplified(count) as ConstantInt)
			{
				let product = APInt(128, known.mValue.LimitedValue()) * APInt(128, size);
				mAllocatedSize = AddSaturating(product.LimitedValue(), mAllocatedSize);
				if (mAllocatedSize > cMaxSimplifiedAlloca)
					mHasDynamicAlloca = true;
				return false;
			}
		}
		if (alloca.IsStatic)
			mAllocatedSize = AddSaturating(size, mAllocatedSize);
		else
			mHasDynamicAlloca = true;
		return false;
	}

	void VisitPhi(PHINode phi)
	{
		Constant constant = null;
		(Value mBase, APInt mOffset) address = default;
		Value source = null;
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			if (mDead.Contains(pred))
				continue;
			if (mKnownSuccessors.TryGetValue(pred, let known) && (known != phi.mParent))
				continue;
			let value = phi.GetIncomingValue(i);
			if (value == phi)
				continue;
			let current = GetConstant(value);
			(Value mBase, APInt mOffset) currentAddress = default;
			if ((current == null) && (!phi.mType.IsPointer || !mOffsets.TryGetValue(value, out currentAddress)))
				return;
			if (constant != null)
			{
				if (constant != current)
					return;
			}
			else if (source != null)
			{
				if ((current != null) || !IsSame(address, currentAddress))
					return;
			}
			else if (current != null)
				constant = current;
			else
			{
				source = value;
				address = currentAddress;
			}
		}
		if (constant != null)
			mSimplified[phi] = constant;
		else if (source != null)
			CopyPointer(phi, source);
	}

	static bool IsSame((Value mBase, APInt mOffset) a, (Value mBase, APInt mOffset) b) =>
		(a.mBase == b.mBase) && (a.mOffset.Width == b.mOffset.Width) && (a.mOffset == b.mOffset);

	bool VisitGEP(GetElementPtrInst inst)
	{
		GEPOperator.Match(inst, let gep);
		let pointer = gep.Pointer;
		if ((mAnalyses.GetOption("disable-gep-const-evaluation", mAnalyses.HasFlag("disable-gep-const-evaluation") ? 1 : 0) == 0) && Simplify(inst))
			return true;
		bool isConstant = false;
		if (gep.IsInBounds && mOffsets.TryGetValue(pointer, var address) && AddOffset(gep, ref address.mOffset))
		{
			mOffsets[inst] = address;
			isConstant = true;
		}
		if (!isConstant)
		{
			isConstant = true;
			for (int i < gep.NumIndices)
				isConstant &= GetConstant(gep.GetIndex(i)) != null;
		}
		if (isConstant)
		{
			if (let alloca = GetAlloca(pointer))
				mAllocas[inst] = alloca;
			return true;
		}
		// Variable offsets keep the alloca in memory.
		DisableSplitting(pointer);
		let operands = scope List<Value>();
		operands.Add(pointer);
		for (int i < gep.NumIndices)
			operands.Add((GetSimplified(gep.GetIndex(i)) as Constant) ?? gep.GetIndex(i));
		return mTarget.GetInstructionCost(inst, operands, .SizeAndLatency) == 0;
	}

	bool IsKnownNonNull(Value value)
	{
		let argument = value as Argument;
		return ((argument != null) && mCall.ParamHasAttr(argument.mIndex, .NonNull)) || mAllocas.ContainsKey(value);
	}

	/// A recursive call behind a comparison of an argument: the comparison in the copy may have a known result.
	bool SimplifyRecursiveCompare(CmpInst inst)
	{
		let argument = inst.GetOperand(0) as Argument;
		if ((argument == null) || !(inst.GetOperand(1) is Constant) || (mCall.Func != mFunc))
			return false;
		let block = mCall.mParent;
		let branch = block.SinglePredecessor?.Terminator;
		if ((branch == null) || (branch.mOpcode != .Br) || (branch.NumOperands != 3) || (branch.GetOperand(0) != inst))
			return false;
		if (argument.mIndex >= mCall.mNumArgs)
			return false;
		let passed = mCall.GetOperand(argument.mIndex);
		if (passed == argument)
			return false;
		// The comparison had the outcome that leads to the call.
		var query = SimplifyQuery(mLayout, passed as Instruction);
		let condition = scope CondContext(inst);
		condition.mInvert = block != branch.GetSuccessor(0);
		condition.mAffectedValues.Add(argument);
		query.mConditions = condition;
		let result = InstructionSimplify.SimplifyInstructionWithOperands(inst, scope Value[](passed, inst.GetOperand(1)), query) as ConstantInt;
		if ((result == null) || !(condition.mInvert ? result.mValue.IsOne : result.mValue.IsZero))
			return false;
		mSimplified[inst] = result;
		return true;
	}

	bool VisitCompare(CmpInst inst)
	{
		if (Simplify(inst) || SimplifyRecursiveCompare(inst))
			return true;
		if (inst.mOpcode == .FCmp)
			return false;
		let left = inst.GetOperand(0), right = inst.GetOperand(1);
		if (mOffsets.TryGetValue(left, let a) && mOffsets.TryGetValue(right, let b) && (a.mBase == b.mBase))
		{
			mSimplified[inst] = ConstantInt.Get(inst.mType, CmpInst.Compare(a.mOffset, b.mOffset, inst.mPredicate) ? 1 : 0);
			mNumPointerCompares++;
			return true;
		}
		let isNull = right is ConstantPointerNull;
		if (isNull && ((inst.mPredicate == .IEQ) || (inst.mPredicate == .INE)))
		{
			if (IsKnownNonNull(left))
			{
				mSimplified[inst] = ConstantInt.Get(inst.mType, (inst.mPredicate == .INE) ? 1 : 0);
				return true;
			}
			// Null checks that become implicit cost nothing.
			bool isImplicit = true;
			for (let use in inst.Uses)
				isImplicit &= ((use.mUser as Instruction) == null) || (((Instruction)use.mUser).GetMetadata((.)MDKind.MakeImplicit) != null);
			if (isImplicit)
				return true;
		}
		return UseAlloca(left, isNull);
	}

	bool VisitBinary(Instruction inst)
	{
		let left = inst.GetOperand(0), right = inst.GetOperand(1);
		if (inst.mOpcode == .Sub)
		{
			if (mOffsets.TryGetValue(left, let a) && mOffsets.TryGetValue(right, let b) && (a.mBase == b.mBase))
			{
				mSimplified[inst] = ConstantInt.Get(inst.mType, a.mOffset - b.mOffset);
				mNumPointerDifferences++;
				return true;
			}
		}
		let a = GetConstant(left) ?? left, b = GetConstant(right) ?? right;
		let query = SimplifyQuery(mLayout);
		let result = inst.IsFPMathOperator ? InstructionSimplify.SimplifyBinOp(inst.mOpcode, a, b, inst.FastMathFlags, query) :
			InstructionSimplify.SimplifyBinOp(inst.mOpcode, a, b, query);
		if (result is Constant)
			mSimplified[inst] = result;
		if (result != null)
			return true;
		DisableSplitting(left);
		DisableSplitting(right);
		// Operations that are calls of the library, unless the code generator can do them with integers.
		if (inst.mType.IsFloatingPoint && mTarget.IsFPOpExpensive(inst.mType) && !PatternMatch.Match(inst, PatternMatch.m_FNeg(PatternMatch.m_Value())))
			Add(mCallPenalty);
		return false;
	}

	bool VisitSelect(Instruction inst)
	{
		let ifTrue = inst.GetOperand(1), ifFalse = inst.GetOperand(2);
		let trueConstant = GetConstant(ifTrue), falseConstant = GetConstant(ifFalse);
		let condition = GetSimplified(inst.GetOperand(0)) as Constant;
		let isPointer = inst.mType.IsPointer;
		if (condition == null)
		{
			if ((trueConstant != null) && (trueConstant == falseConstant))
			{
				mSimplified[inst] = trueConstant;
				return true;
			}
			if (isPointer && mOffsets.TryGetValue(ifTrue, let a) && mOffsets.TryGetValue(ifFalse, let b) && IsSame(a, b))
			{
				CopyPointer(inst, ifTrue);
				return true;
			}
			return VisitDefault(inst);
		}
		let selected = condition.IsAllOnesValue ? ifTrue : condition.IsNullValue ? ifFalse : null;
		if (selected == null)
		{
			// Condition is a vector constant that is not all 1s or all 0s.
			if ((trueConstant != null) && (falseConstant != null))
			{
				if (let result = ConstantFold.FoldSelect(condition, trueConstant, falseConstant))
				{
					mSimplified[inst] = result;
					return true;
				}
			}
			return VisitDefault(inst);
		}
		if (selected is Constant)
			mSimplified[inst] = selected;
		else if (isPointer && mOffsets.ContainsKey(selected))
			CopyPointer(inst, selected);
		return true;
	}

	void AddSwitch(Instruction inst)
	{
		let clusters = mTarget.EstimateCaseClusters(inst, let tableSize, mSummary, FrequenciesOf(mFunc));
		let isDefaultDead = inst.SwitchDefault.FirstNonPhi.mOpcode == .Unreachable;
		if (tableSize > 0)
		{
			// A comparison and a branch check the range, a load and an indirect branch follow.
			if (!isDefaultDead)
				Add(2 * mInstrCost);
			Add((int64)(uint32)tableSize * mInstrCost + 2 * mInstrCost);
		}
		else if (clusters <= 3)
			Add((clusters - (isDefaultDead ? 1 : 0)) * 2 * mInstrCost);
		else
			Add((3 * clusters / 2 - 1) * 2 * mInstrCost);
	}

	void AddInlineAsm(InlineAsm code)
	{
		let cost = mAnalyses.GetOption("inline-asm-instr-cost", 0);
		if (cost == 0)
			return;
		int level = 0, count = 0;
		for (var line in code.mAsm.Split('\n', ';'))
		{
			let comment = line.IndexOf('#');
			if (comment >= 0)
				line = line.Substring(0, comment);
			line.Trim();
			if (line.IsEmpty)
				continue;
			// What goes to another section does not count.
			if (line.StartsWith(".pushsection"))
				level++;
			else if (line.StartsWith(".popsection"))
				level--;
			else if (!line.StartsWith(".") && !line.Contains(':') && (level == 0))
				count++;
		}
		mNumAsmInstructions += count;
		Add(count * cost);
	}

	bool SimplifyCall(IRFunction func, CallBase call)
	{
		if (!ConstantFolding.CanConstantFoldCallTo(call, func))
			return false;
		let args = scope List<Constant>();
		for (int i < call.mNumArgs)
		{
			let arg = GetConstant(call.GetOperand(i));
			if (arg == null)
				return false;
			args.Add(arg);
		}
		let result = ConstantFolding.ConstantFoldCall(call, func, args);
		if (result == null)
			return false;
		mSimplified[call] = result;
		return true;
	}

	bool IsLoweredToCall(IRFunction func, CallBase call)
	{
		if (mUseAnalyses)
		{
			let library = mAnalyses.Get<TargetLibraryInfo>(func);
			if (library.GetLibFunc(func, let known) && library.Has(known))
			{
				switch (library.GetName(known))
				{
				case "__memcpy_chk", "__memmove_chk", "__mempcpy_chk", "__memset_chk":
					// The check goes away if the sizes are known.
					let length = GetConstant(call.GetOperand(2)) as ConstantInt, size = GetConstant(call.GetOperand(3)) as ConstantInt;
					if ((length != null) && (size != null) && (length.mValue.LimitedValue() <= size.mValue.LimitedValue()))
						return false;
				default:
				}
			}
		}
		return mTarget.IsLoweredToCall(func);
	}

	bool VisitCall(CallBase call)
	{
		if (let bonus = GetNumber(call, "call-threshold-bonus"))
			mThreshold += bonus;
		if (let cost = GetNumber(call, "call-inline-cost"))
		{
			Add(cost);
			return true;
		}
		if (call.HasFnAttr(.ReturnsTwice) && !mFunc.HasFnAttribute(.ReturnsTwice))
		{
			mExposesReturnsTwice = true;
			return false;
		}
		if ((call.mOpcode == .Call) && call.CannotDuplicate)
			mHasNoDuplicateCall = true;
		if (let code = call.Callee as InlineAsm)
			AddInlineAsm(code);

		var func = call.CalledFunction;
		let isIndirect = func == null;
		if (isIndirect)
		{
			func = GetSimplified(call.Callee) as IRFunction;
			if ((func == null) || (func.FunctionType != call.mFunctionType))
			{
				Add(call.mNumArgs * mInstrCost);
				if (!call.OnlyReadsMemory())
					DisableLoadElimination();
				return VisitDefault(call);
			}
		}
		if (SimplifyCall(func, call))
			return true;

		if (call.CalledFunction?.IsIntrinsic ?? false)
		{
			switch (call.IntrinsicID)
			{
			case .LoadRelative:
				Add(3 * mInstrCost);
				return false;
			case .Memset, .Memcpy, .Memmove:
				DisableLoadElimination();
				return false;
			case .IcallBranchFunnel, .Localescape:
				mHasForbiddenIntrinsic = true;
				return false;
			case .VaStart:
				mInitializesVarArgs = true;
				return false;
			case .LaunderInvariantGroup, .StripInvariantGroup:
				if (let alloca = GetAlloca(call.GetOperand(0)))
					mAllocas[call] = alloca;
				return true;
			case .IsConstant:
				mSimplified[call] = ConstantInt.Get(call.mType, (GetConstant(call.GetOperand(0)) != null) ? 1 : 0);
				return true;
			case .Objectsize:
				// The dynamic kind stays for later.
				if (((ConstantInt)call.GetOperand(3)).mValue.IsOne)
					return false;
				let size = MemoryBuiltins.LowerObjectSizeCall(call, mLayout, null, null, true, null) as Constant;
				if (size != null)
					mSimplified[call] = size;
				return size != null;
			default:
				if (!call.OnlyReadsMemory() && !call.IsAssumeLikeIntrinsic)
					DisableLoadElimination();
				return VisitDefault(call);
			}
		}

		if (func == call.Func)
		{
			mIsRecursiveCall = true;
			if (!mParams.mAllowRecursive)
				return false;
		}
		if (IsLoweredToCall(func, call))
		{
			Add(call.mNumArgs * mInstrCost);
			if (isIndirect && mBoostIndirectCalls)
			{
				// Inlining makes the call direct, and then it may be inlined too.
				let limits = mParams.ForIndirectCall();
				defer:: delete limits;
				let nested = scope:: Self(call, func, limits, mAnalyses, mSummary, mUseAnalyses, false, false);
				nested.mTarget = mTarget;
				nested.mComputeFull |= mDetails != null;
				if (!nested.Analyze().HasValue)
					Add(-Math.Max(0, nested.mThreshold - nested.mCost));
			}
			else
				Add(mCallPenalty);
		}
		if (!call.OnlyReadsMemory() && !(isIndirect && func.OnlyReadsMemory))
			DisableLoadElimination();
		return VisitDefault(call);
	}

	// Blocks

	/// Marks blocks that cannot be reached because a branch has a known direction.
	void FindDeadBlocks(BasicBlock block, BasicBlock next)
	{
		bool IsNewlyDead(BasicBlock candidate)
		{
			if (mDead.Contains(candidate))
				return false;
			for (let pred in candidate.GetPredecessors(.. scope .()))
			{
				if (!mDead.Contains(pred) && !(mKnownSuccessors.TryGetValue(pred, let known) && (known != candidate)))
					return false;
			}
			return true;
		}
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			if ((successor == next) || !IsNewlyDead(successor))
				continue;
			let work = scope:: List<BasicBlock>();
			work.Add(successor);
			while (!work.IsEmpty)
			{
				let dead = work.PopBack();
				if (!mDead.Add(dead))
					continue;
				let successors = scope List<BasicBlock>();
				dead.GetSuccessors(successors);
				for (let other in successors)
				{
					if (IsNewlyDead(other))
						work.Add(other);
				}
			}
		}
	}

	StringView? AnalyzeBlock(BasicBlock block, HashSet<Value> ephemerals)
	{
		for (let inst in block.Instructions)
		{
			// These become no code.
			if (((inst as CallBase)?.IsDebugOrPseudoInst ?? false) || ephemerals.Contains(inst))
				continue;
			mNumInstructions++;
			if ((inst.mOpcode == .ExtractElement) || inst.mType.IsVector)
				mNumVectorInstructions++;
			Detail detail = .() { mCostBefore = mCost, mThresholdBefore = mThreshold };
			if (Visit(inst))
				mNumSimplified++;
			else
				Add(mInstrCost);
			if (mDetails != null)
			{
				detail.mCostAfter = mCost;
				detail.mThresholdAfter = mThreshold;
				mDetails[inst] = detail;
			}
			if (mIsRecursiveCall && !mParams.mAllowRecursive)
				return "recursive";
			if (mExposesReturnsTwice)
				return "exposes returns twice";
			if (mHasDynamicAlloca)
				return "dynamic alloca";
			if (mHasIndirectBranch)
				return "indirect branch";
			if (mHasForbiddenIntrinsic)
				return "uninlinable intrinsic";
			if (mInitializesVarArgs)
				return "varargs";
			if (mIsCallerRecursive && (mAllocatedSize > (uint64)mAnalyses.GetOption("recursive-inline-max-stacksize", (int)cMaxRecursiveStack)))
				return "recursive and allocates too much stack space";
			if (ShouldStop())
				return "Call site analysis is not favorable to inlining.";
		}
		return null;
	}

	/// Returns why not to inline, or null.
	StringView? Analyze()
	{
		ComputeThreshold();
		// Speculatively apply all possible bonuses to Threshold.
		mThreshold += mSingleBlockBonus + mVectorBonus;
		Add(-CallSiteCost);
		if (mFunc.mCallingConv == CallingConv.cCold)
			Add(cColdConventionPenalty);
		if ((mCost >= mThreshold) && !mComputeFull)
			return "high cost";
		if (mFunc.mFirst == null)
			return null;

		let caller = mCall.Func;
		for (let use in caller.Uses)
		{
			if ((use.mUser as CallBase)?.Func == caller)
			{
				mIsCallerRecursive = true;
				break;
			}
		}
		for (let parameter in mFunc.mArgs)
		{
			let passed = mCall.GetOperand(parameter.mIndex);
			mSimplified[parameter] = passed;
			if (passed is Constant)
				mNumConstantArgs++;
			var object = passed;
			APInt offset = default;
			if (!StripOffsets(ref object, ref offset))
				continue;
			mOffsets[parameter] = (object, offset);
			if (let alloca = object as AllocaInst)
			{
				mAllocas[parameter] = alloca;
				mSplittable[alloca] = 0;
			}
		}
		mNumOffsetArgs = mOffsets.Count;
		mNumAllocaArgs = mAllocas.Count;

		let ephemerals = scope HashSet<Value>();
		CodeMetrics.GetEphemeralValues(null, mAnalyses.Get<AssumptionCache>(mFunc), ephemerals);

		let work = scope SetVector<BasicBlock>();
		work.Add(mFunc.mFirst);
		for (int i = 0; i != work.Count; i++)
		{
			// Bail out the moment we cross the threshold.
			if (ShouldStop())
				break;
			let block = work[i];
			mCostAtBlockStart = mCost;
			if (IsAddressUsed(block))
				return "blockaddress used outside of callbr";
			let reason = AnalyzeBlock(block, ephemerals);
			if (reason.HasValue)
				return reason;

			let end = block.Terminator;
			BasicBlock next = null;
			if ((end.mOpcode == .Br) && (end.NumOperands == 3))
			{
				if (let condition = GetSimplified(end.GetOperand(0)) as ConstantInt)
					next = end.GetSuccessor(condition.mValue.IsZero ? 1 : 0);
			}
			else if (end.mOpcode == .Switch)
			{
				if (let condition = GetSimplified(end.GetOperand(0)) as ConstantInt)
				{
					let index = end.FindCaseValue(condition);
					next = (index < 0) ? end.SwitchDefault : end.GetCaseBlock(index);
				}
			}
			if (next != null)
			{
				work.Add(next);
				mKnownSuccessors[block] = next;
				FindDeadBlocks(block, next);
				continue;
			}
			for (let successor in block.GetSuccessors(.. scope:: .()))
				work.Add(successor);
			if (mUseCostBenefit && ((FrequenciesOf(mFunc).GetProfileCount(block) ?? 0) == 0))
				mColdSize += mCost - mCostAtBlockStart;
			// The bonus for a single block was given in advance.
			if (mIsSingleBlock && (end.NumSuccessors > 1))
			{
				mThreshold -= mSingleBlockBonus;
				mIsSingleBlock = false;
			}
		}

		if (mHasNoDuplicateCall && !IsSoleCallToLocal(mCall, mFunc))
			return "noduplicate";
		let maxStack = InlineParams.GetOption(mAnalyses, "inline-max-stacksize") ?? GetNumber(caller.GetFnAttribute("inline-max-stacksize"));
		if (maxStack.HasValue && (mAllocatedSize > (uint64)maxStack.Value))
			return "stacksize";
		return Decide();
	}

	// Printing

	class Notes : IAsmNotes
	{
		public InlineCostAnalyzer mAnalyzer;

		public void OnBlock(BasicBlock block, String text) { }

		public void OnInstruction(Instruction inst, String text)
		{
			mAnalyzer.PrintDetail(inst, text);
			if (let value = mAnalyzer.GetSimplified(inst))
			{
				text.Append(", simplified to ");
				if (let other = value as Instruction)
				{
					AsmWriter.PrintInstruction(other, text);
					if (other.Func != inst.Func)
						text.Append(" (caller instruction)");
				}
				else
				{
					AsmWriter.PrintOperand(value, text, true);
					if ((value is Argument) && !inst.Func.mArgs.Contains((Argument)value))
						text.Append(" (caller argument)");
				}
			}
			text.Append('\n');
		}
	}

	void PrintDetail(Instruction inst, String output)
	{
		if (!mDetails.TryGetValue(inst, let detail))
			output.Append("; No analysis for the instruction");
		else
		{
			output.AppendF($"; cost before = {detail.mCostBefore}, cost after = {detail.mCostAfter}, threshold before = {detail.mThresholdBefore}, threshold after = {detail.mThresholdAfter}, ");
			output.AppendF($"cost delta = {detail.mCostAfter - detail.mCostBefore}");
			if (detail.mThresholdAfter != detail.mThresholdBefore)
				output.AppendF($", threshold delta = {detail.mThresholdAfter - detail.mThresholdBefore}");
		}
	}

	void PrintStatistics(String output)
	{
		void Print(StringView name, int value) => output.AppendF($"      {name}: {value}\n");
		Print("NumConstantArgs", mNumConstantArgs);
		Print("NumConstantOffsetPtrArgs", mNumOffsetArgs);
		Print("NumAllocaArgs", mNumAllocaArgs);
		Print("NumConstantPtrCmps", mNumPointerCompares);
		Print("NumConstantPtrDiffs", mNumPointerDifferences);
		Print("NumInstructionsSimplified", mNumSimplified);
		Print("NumInstructions", mNumInstructions);
		Print("NumInlineAsmInstructions", mNumAsmInstructions);
		Print("SROACostSavings", mSavings);
		Print("SROACostSavingsLost", mLostSavings);
		Print("LoadEliminationCost", mLoadEliminationCost);
		Print("ContainsNoDuplicateCall", mHasNoDuplicateCall ? 1 : 0);
		Print("Cost", mCost);
		Print("Threshold", mThreshold);
	}

	public static void PrintAnalysis(CallBase call, AnalysisManager analyses, InlineParams params_, String output)
	{
		let callee = call.CalledFunction;
		let analyzer = scope Self(call, callee, params_, analyses, null, false, true, true);
		// As upstream, the features of the caller count here.
		analyzer.mTarget = analyses.Get<TargetTransformInfo>(call.Func);
		analyzer.Analyze();
		output.AppendF($"      Analyzing call of {callee.Name}... (caller:{call.Func.Name})\n");
		AsmWriter.PrintFunction(callee, output, scope Notes() { mAnalyzer = analyzer });
		analyzer.PrintStatistics(output);
		output.Append('\n');
	}
}

/// print<inline-cost>
class InlineCostPrinterPass : BeefLLVM.Passes.FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let params_ = scope InlineParams(analyses);
		let text = scope String();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				let callee = call?.CalledFunction;
				if ((callee != null) && !callee.IsDeclaration)
					InlineCostAnalyzer.PrintAnalysis(call, analyses, params_, text);
			}
		}
		Console.Error.Write(text);
		return .All();
	}
}
