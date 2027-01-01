// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SampleProfile.cpp and, for the part that looks up samples, of
// llvm/include/llvm/Transforms/Utils/SampleProfileLoaderBaseImpl.h and llvm/lib/Transforms/Utils/SampleProfileLoaderBaseUtil.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// Which parts of the profile of a function were of use
class SampleCoverage
{
	Dictionary<FunctionSamples, HashSet<LineLocation>> mUsed = new .() ~ delete _;
	public uint64 mUsedSamples;

	public ~this() { Clear(); }

	public void Clear()
	{
		for (let entry in mUsed)
			delete entry.value;
		mUsed.Clear();
		mUsedSamples = 0;
	}

	public void Mark(FunctionSamples samples, LineLocation place, uint64 count)
	{
		if (mUsed.TryAdd(samples, ?, let places))
			*places = new .();
		if ((*places).Add(place))
			mUsedSamples += count;
	}

	public int GetNumUsed(FunctionSamples samples) => mUsed.TryGetValue(samples, let places) ? places.Count : 0;
}

/// Gives a module the counts of a profile made from samples, after inlining what the profiled program had inlined.
class SampleProfileLoader
{
	struct Candidate : this(CallBase mCall, FunctionSamples mSamples, uint64 mCount, float mDistribution);

	public enum Phase { None, ThinPreLink, ThinPostLink }

	Module mModule;
	AnalysisManager mAnalyses;
	Phase mPhase;
	SampleLoaderOptions mOptions ~ delete _;
	bool mOnlyWeights;
	ProfileDiagnostics mDiagnostics = new .() ~ delete _;
	SampleProfileReader mReader ~ delete _;
	ProfileSymbolList mSymbolList ~ delete _;
	SampleContextTracker mTracker ~ delete _;
	PseudoProbeManager mProbes ~ delete _;
	SampleProfileMatcher mMatcher ~ delete _;
	ProfileSummaryInfo mSummary;
	InlineParams mParams ~ delete _;

	/// By the hash of the name. Null if several functions have the name once their suffixes are gone.
	Dictionary<uint64, IRFunction> mSymbols = new .() ~ delete _;
	/// From the names of the module to those of an outdated profile
	Dictionary<uint64, FunctionId> mNames = new .() ~ delete _;
	Dictionary<uint64, StringView> mGUIDToName = new .() ~ delete _;
	HashSet<uint64> mInProfile = new .() ~ delete _;
	/// Profiles of inlined functions that were not inlined this time
	Dictionary<uint64, FunctionSamples> mOutlined = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<IRFunction, uint64> mNotInlinedCounts = new .() ~ delete _;
	bool mIsListAccurate;

	// Of the current function
	FunctionSamples mSamples;
	Dictionary<MDNode, FunctionSamples> mByLocation = new .() ~ delete _;
	SampleCoverage mCoverage = new .() ~ delete _;
	SampleWeights<BasicBlock, Loop> mWeights ~ delete _;

	public this(Module module, AnalysisManager analyses, Phase phase, StringView file, bool onlyWeights)
	{
		mModule = module;
		mAnalyses = analyses;
		mPhase = phase;
		mOptions = new .(analyses);
		if (!file.IsEmpty)
			mOptions.mFile.Set(file);
		mOnlyWeights = onlyWeights;
		if (!mOptions.IsGiven("disable-sample-loader-inlining"))
			mOptions.mSkipsInlining = onlyWeights;
		mParams = new .(analyses);
	}

	public static bool IsSkipped(IRFunction func) => func.IsDeclaration || !func.HasFnAttribute("use-sample-profile");

	/// Errors end the run, warnings are printed at once.
	void Report(StringView file, int line, StringView message, bool isWarning = false)
	{
		mDiagnostics.Report(file, line, message, isWarning);
		Flush();
	}

	void Flush()
	{
		let text = mDiagnostics.mText;
		if (text.IsEmpty)
			return;
		if (mDiagnostics.mHasErrors)
		{
			if (mAnalyses.mUnsupported.IsEmpty)
			{
				text.Trim();
				mAnalyses.mUnsupported.Set(text.StartsWith("error: ") ? text.Substring(7) : text);
			}
		}
		else
			Console.Error.Write(text);
		text.Clear();
	}

	// Looking up samples

	FunctionSamples FindSamples(Instruction inst)
	{
		if (FunctionSamples.sIsProbeBased && (PseudoProbe.Get(inst) == null))
			return null;
		let location = inst.DebugLoc;
		if (location == null)
			return mSamples;
		if (mByLocation.TryAdd(location, ?, let samples))
			*samples = FunctionSamples.sIsCS ? mTracker.GetSamples(location) : mSamples.FindFunctionSamples(location, mReader.mRemapper, mNames);
		return *samples;
	}

	FunctionSamples FindCalleeSamples(CallBase call)
	{
		let location = call.DebugLoc;
		if (location == null)
			return null;
		let name = call.CalledFunction?.Name ?? "";
		if (FunctionSamples.sIsCS)
			return mTracker.GetCalleeSamples(call, name);
		return FindSamples(call)?.FindCallee(FunctionSamples.GetCallsite(location), name, mReader.mRemapper, mNames);
	}

	/// The inlined functions, the most frequent ones first, and how often the call ran
	void FindIndirectCallees(CallBase call, List<FunctionSamples> callees, ref uint64 sum)
	{
		let location = call.DebugLoc;
		if (location == null)
			return;
		if (FunctionSamples.sIsCS)
		{
			mTracker.GetIndirectCalleeSamples(location, callees);
			if (callees.IsEmpty)
				return;
			sum = 0;
		}
		else
		{
			let samples = FindSamples(call);
			if (samples == null)
				return;
			let site = FunctionSamples.GetCallsite(location);
			sum = samples.FindBody(site)?.TargetSum ?? 0;
			if (let map = samples.FindCallees(site))
			{
				for (let callee in map)
					callees.Add(callee.value);
			}
		}
		for (let callee in callees)
			sum += callee.HeadSamplesEstimate;
		callees.Sort(scope (a, b) =>
			{
				let countA = a.HeadSamplesEstimate, countB = b.HeadSamplesEstimate;
				return (countA != countB) ? countB <=> countA : a.GUID <=> b.GUID;
			});
	}

	uint64? GetWeight(Instruction inst)
	{
		if (FunctionSamples.sIsProbeBased)
		{
			let probe = PseudoProbe.Get(inst);
			if (probe == null)
				return null;
			let samples = FindSamples(inst);
			let record = samples?.FindBody(.(probe.Value.mIndex, probe.Value.mDiscriminator));
			if (record == null)
				return null;
			let count = (uint64)((float)record.mSamples * probe.Value.mFactor);
			mCoverage.Mark(samples, .(probe.Value.mIndex, 0), count);
			return count;
		}
		let location = inst.DebugLoc;
		// The locations of branches and phi nodes are often those of other blocks.
		if ((location == null) || (inst.mOpcode == .Br) || (inst is PHINode))
			return null;
		if (let call = inst as CallBase)
		{
			if (!call.IntrinsicName.IsEmpty)
				return null;
			// It was inlined while profiling, so the samples went to the callee.
			if (!FunctionSamples.sIsCS && !call.IsIndirectCall && (FindCalleeSamples(call) != null))
				return 0;
		}
		let samples = FindSamples(inst);
		let discriminator = Discriminators.sIsFlowSensitive ? location.Discriminator : Discriminators.GetBase(location.Discriminator);
		let place = LineLocation(FunctionSamples.GetOffset(location), discriminator);
		let record = samples?.FindBody(place);
		if (record == null)
			return null;
		mCoverage.Mark(samples, place, record.mSamples);
		return record.mSamples;
	}

	uint64? GetWeight(BasicBlock block)
	{
		// A nullable number that is changed in a loop gets lost in the compiler.
		uint64 max = 0;
		bool hasSamples = false;
		for (let inst in block.Instructions)
		{
			let weight = GetWeight(inst);
			hasSamples |= weight != null;
			max = Math.Max(max, weight.GetValueOrDefault());
		}
		return hasSamples ? (uint64?)max : null;
	}

	bool IsHot(FunctionSamples samples)
	{
		if (samples == null)
			return false;
		return mIsListAccurate ? !mSummary.IsColdCount(samples.mTotalSamples) : mSummary.IsHotCount(samples.mTotalSamples);
	}

	// Inlining

	/// Whether the function was not promoted here before
	bool HistoryAllows(CallBase call, IRFunction callee)
	{
		let entries = scope List<ValueProfile.Entry>();
		uint64 total = 0;
		ValueProfile.Get(call, .IndirectCallTarget, mOptions.mMaxPromotions, ref total, entries, true);
		int numPromoted = 0;
		for (let entry in entries)
		{
			if (entry.mCount != ValueProfile.cPromoted)
				continue;
			if ((entry.mValue == MCPseudoProbe.GetGUID(callee.Name)) || (++numPromoted == mOptions.mMaxPromotions))
				return false;
		}
		return true;
	}

	/// Adds targets with their counts to those of a call. With a sum of 0, there is one target, which was promoted.
	void UpdateTargets(CallBase call, Span<ValueProfile.Entry> targets, uint64 sum_)
	{
		if (mOptions.mMaxPromotions == 0)
			return;
		var sum = sum_;
		let old = scope List<ValueProfile.Entry>();
		uint64 oldSum = 0;
		ValueProfile.Get(call, .IndirectCallTarget, mOptions.mMaxPromotions, ref oldSum, old, true);
		let counts = scope Dictionary<uint64, uint64>();
		if (sum == 0)
		{
			for (let entry in old)
				counts[entry.mValue] = entry.mCount;
			if (!counts.TryAdd(targets[0].mValue, ?, let count))
				oldSum = oldSum &- *count;
			*count = ValueProfile.cPromoted;
			sum = oldSum;
		}
		else
		{
			for (let entry in old)
			{
				if (entry.mCount == ValueProfile.cPromoted)
					counts[entry.mValue] = entry.mCount;
			}
			for (let target in targets)
			{
				if (!counts.TryAdd(target.mValue, target.mCount))
					sum = sum &- target.mCount;
			}
		}
		let sorted = scope List<ValueProfile.Entry>();
		for (let entry in counts)
			sorted.Add(.(entry.key, entry.value));
		sorted.Sort(scope (a, b) => (a.mCount != b.mCount) ? b.mCount <=> a.mCount : b.mValue <=> a.mValue);
		ValueProfile.Set(call, sorted, sum, .IndirectCallTarget, mOptions.mMaxPromotions);
	}

	bool TryPromoteAndInline(IRFunction func, ref Candidate candidate, uint64 originalSum, ref uint64 sum, List<CallBase> inlined)
	{
		if (mOptions.mSkipsInlining || (mOptions.mMaxPromotions == 0))
			return false;
		if (!mSymbols.TryGetValue(candidate.mSamples.GUID, let callee) || (callee == null) || !HistoryAllows(candidate.mCall, callee))
			return false;
		if (IsSkipped(callee) || (callee.Subprogram == null) || (callee == func) || (CallPromotion.GetObstacle(candidate.mCall, callee) != null))
			return false;
		UpdateTargets(candidate.mCall, ValueProfile.Entry[?](.(MCPseudoProbe.GetGUID(callee.Name), ValueProfile.cPromoted)), 0);
		let direct = ValueProfile.PromoteIndirectCall(candidate.mCall, callee, candidate.mCount, sum, false);
		sum = sum &- candidate.mCount;
		candidate.mCall = direct;
		if (TryInline(candidate, inlined))
			return true;
		if (PseudoProbe.Get(direct) != null)
			PseudoProbe.SetFactor(direct, (float)candidate.mCount / (float)originalSum);
		return false;
	}

	InlineCost GetCost(CallBase call, InlineParams params_) => InlineCostAnalyzer.GetCostOf(call, call.CalledFunction, params_, mAnalyses);

	bool ShouldInlineCold(CallBase call)
	{
		if (!mOptions.mInlinesForSize || (call.CalledFunction == null))
			return false;
		let cost = GetCost(call, mParams);
		return !cost.IsNever && (cost.IsAlways || (cost.mCost <= mOptions.mColdThreshold));
	}

	InlineCost ShouldInline(Candidate candidate)
	{
		var threshold = mOptions.mColdThreshold;
		if (mOptions.mInlinesByPriority)
		{
			if (candidate.mCount > mSummary.HotCountThreshold.GetValueOrDefault())
				threshold = mOptions.mHotThreshold;
			else if (!mOptions.mInlinesForSize)
				return .Never("cold callsite");
		}
		let params_ = scope InlineParams(mAnalyses);
		// Also functions whose cost is above the threshold have to be looked at until the end, as they could turn out not to be viable.
		params_.mComputeFull = true;
		params_.mAllowRecursive = mOptions.mInlinesRecursion;
		let cost = GetCost(candidate.mCall, params_);
		if (!cost.IsVariable)
			return cost;
		if (mOptions.mUsesPreInliner && (candidate.mSamples != null) && !candidate.mSamples.mContext.HasState(.Synthetic) &&
			candidate.mSamples.mContext.HasAttribute(.ShouldBeInlined))
			return .Always("preinliner");
		// Without priorities, the callers have found out already that the call is hot, or that the function is small.
		return .() { mCost = cost.mCost, mThreshold = mOptions.mInlinesByPriority ? threshold : mOptions.mHotThreshold };
	}

	/// The calls that came with the function are appended to inlined, which may be null.
	bool TryInline(Candidate candidate, List<CallBase> inlined)
	{
		if (mOptions.mSkipsInlining)
			return false;
		let cost = ShouldInline(candidate);
		if (cost.IsNever || !cost.IsFavorable)
			return false;
		let info = scope InlineFunctionInfo() { mAssumptions = mAnalyses.Get<AssumptionCache>(candidate.mCall.Func), mUpdateProfile = false };
		if (InlineFunction.Run(candidate.mCall, info, true) != null)
			return false;
		if (inlined != null)
		{
			inlined.Clear();
			inlined.AddRange(info.mInlinedCalls);
		}
		if (FunctionSamples.sIsCS)
			mTracker.MarkInlined(candidate.mSamples);
		if (candidate.mDistribution < 1)
		{
			for (let call in info.mInlinedCalls)
			{
				if (let probe = PseudoProbe.Get(call))
					PseudoProbe.SetFactor(call, probe.mFactor * candidate.mDistribution);
			}
		}
		return true;
	}

	IRFunction FindFunction(FunctionId func) => mSymbols.TryGetValue(func.Hash, let result) ? result : null;

	/// Finds functions that should be imported from other modules so that they can be inlined after that.
	void FindImports(FunctionSamples samples, HashSet<uint64> imports)
	{
		if (samples == null)
			return;
		var threshold = mSummary.HotCountThreshold.GetValueOrDefault();
		if (!FunctionSamples.sIsCS)
		{
			if (mOptions.mUsesPreInliner)
				threshold = 0;
			samples.FindInlinedFunctions(imports, scope => FindFunction, threshold);
			return;
		}
		let queue = scope List<ContextTrieNode>() { mTracker.GetNode(samples) };
		for (int i = 0; i < queue.Count; i++)
		{
			let callee = queue[i].mSamples;
			if (callee == null)
				continue;
			let isPreInlined = mOptions.mUsesPreInliner && callee.mContext.HasAttribute(.ShouldBeInlined);
			if (!isPreInlined && (callee.HeadSamplesEstimate < threshold))
				continue;
			if (FindFunction(callee.Function)?.IsDeclaration ?? true)
				imports.Add(callee.GUID);
			for (let entry in callee.mBody)
			{
				if (entry.value.mTargets == null)
					continue;
				for (let target in entry.value.mTargets)
				{
					if ((target.value > threshold) && (FindFunction(target.key)?.IsDeclaration ?? true))
						imports.Add(target.key.Hash);
				}
			}
			for (let child in queue[i].mChildren)
				queue.Add(child.value);
		}
	}

	/// Calls with the samples they had when they were inlined, in the order found
	class NotInlined
	{
		public List<(CallBase call, FunctionSamples samples)> mItems = new .() ~ delete _;
		HashSet<CallBase> mCalls = new .() ~ delete _;

		public void Add(CallBase call, FunctionSamples samples)
		{
			if (mCalls.Add(call))
				mItems.Add((call, samples));
		}

		public FunctionSamples Get(CallBase call)
		{
			if (mCalls.Contains(call))
			{
				for (let item in mItems)
				{
					if (item.call == call)
						return item.samples;
				}
			}
			return null;
		}

		public void Remove(CallBase call)
		{
			if (mCalls.Remove(call))
				mItems.RemoveAt(mItems.FindIndex(scope (item) => item.call == call));
		}
	}

	bool InlineHotFunctions(IRFunction func, HashSet<uint64> imports)
	{
		let notInlined = scope NotInlined();
		bool changed = false;
		bool again = true;
		let calls = scope List<CallBase>();
		let all = scope List<CallBase>(), cold = scope List<CallBase>();
		let callees = scope List<FunctionSamples>();
		while (again)
		{
			again = false;
			calls.Clear();
			// The last block comes first.
			for (var block = func.mLast; block != null; block = block.mPrev)
			{
				bool isHot = false;
				all.Clear();
				cold.Clear();
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if ((call == null) || !call.IntrinsicName.IsEmpty)
						continue;
					let samples = FindCalleeSamples(call);
					if (samples == null)
						continue;
					all.Add(call);
					if (IsHot(samples))
						isHot = true;
					else if (ShouldInlineCold(call))
						cold.Add(call);
				}
				calls.AddRange(isHot ? all : cold);
			}
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if ((call == null) || !call.IntrinsicName.IsEmpty)
						continue;
					let samples = FindCalleeSamples(call);
					if ((samples != null) && ((samples.HeadSamplesEstimate > 0) || FunctionSamples.sIsCS))
						notInlined.Add(call, samples);
				}
			}
			for (let call in calls)
			{
				let callee = call.CalledFunction;
				if (callee == func)
					continue;
				if (call.IsIndirectCall)
				{
					callees.Clear();
					uint64 sum = 0;
					FindIndirectCallees(call, callees, ref sum);
					for (let samples in callees)
					{
						if (mPhase == .ThinPreLink)
						{
							FindImports(samples, imports);
							continue;
						}
						if (!IsHot(samples))
							continue;
						var candidate = Candidate(call, samples, samples.HeadSamplesEstimate, 1);
						if (TryPromoteAndInline(func, ref candidate, sum, ref sum, null))
						{
							notInlined.Remove(call);
							again = true;
						}
					}
				}
				else if ((callee != null) && (callee.Subprogram != null) && !callee.IsDeclaration)
				{
					if (TryInline(.(call, notInlined.Get(call), 0, 1), null))
					{
						notInlined.Remove(call);
						again = true;
					}
				}
				else if (mPhase == .ThinPreLink)
					FindImports(FindCalleeSamples(call), imports);
			}
			changed |= again;
		}
		if (!FunctionSamples.sIsCS)
			MergeNotInlined(notInlined);
		return changed;
	}

	static bool IsLess(in Candidate a, in Candidate b)
	{
		if (a.mCount != b.mCount)
			return a.mCount < b.mCount;
		if ((a.mSamples == null) || (b.mSamples == null))
			return a.mSamples != null;
		// Small functions first
		if (a.mSamples.mBody.Count != b.mSamples.mBody.Count)
			return a.mSamples.mBody.Count > b.mSamples.mBody.Count;
		return a.mSamples.GUID < b.mSamples.GUID;
	}

	void AddCandidate(PriorityHeap<Candidate> queue, CallBase call)
	{
		if (!call.IntrinsicName.IsEmpty)
			return;
		let samples = FindCalleeSamples(call);
		if (samples == null)
			return;
		let factor = PseudoProbe.Get(call)?.mFactor ?? 1;
		queue.Push(.(call, samples, (.)((float)samples.HeadSamplesEstimate * factor), factor));
	}

	static int CountInstructions(IRFunction func)
	{
		int count = 0;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				count++;
		}
		return count;
	}

	bool InlineByPriority(IRFunction func, HashSet<uint64> imports)
	{
		let queue = scope PriorityHeap<Candidate>(new => IsLess);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (let call = inst as CallBase)
					AddCandidate(queue, call);
			}
		}
		var limit = (uint32)(CountInstructions(func) * mOptions.mGrowthLimit);
		limit = Math.Max(Math.Min(limit, (uint32)mOptions.mLimitMax), (uint32)mOptions.mLimitMin);
		let notInlined = scope NotInlined();
		let inlined = scope List<CallBase>();
		let callees = scope List<FunctionSamples>();
		bool changed = false;
		while (!queue.IsEmpty && ((limit == uint32.MaxValue) || (CountInstructions(func) < limit)))
		{
			var candidate = queue.Pop();
			let call = candidate.mCall;
			let callee = call.CalledFunction;
			if (callee == func)
				continue;
			if (call.IsIndirectCall)
			{
				callees.Clear();
				uint64 sum = 0;
				FindIndirectCallees(call, callees, ref sum);
				let originalSum = sum;
				sum = (.)((float)sum * candidate.mDistribution);
				int numPromoted = 0;
				for (let samples in callees)
				{
					if (mPhase == .ThinPreLink)
					{
						FindImports(samples, imports);
						continue;
					}
					let count = (uint64)((float)samples.HeadSamplesEstimate * candidate.mDistribution);
					if ((numPromoted >= mOptions.mRelativeHotnessSkip) && (count * 100 < originalSum * (uint64)mOptions.mRelativeHotness))
						break;
					if (!mSummary.IsHotCount(count))
						break;
					candidate = .(call, samples, count, candidate.mDistribution);
					inlined.Clear();
					if (TryPromoteAndInline(func, ref candidate, originalSum, ref sum, inlined))
					{
						for (let added in inlined)
							AddCandidate(queue, added);
						numPromoted++;
						changed = true;
					}
					else if (mTracker == null)
						notInlined.Add(call, samples);
				}
			}
			else if ((callee != null) && (callee.Subprogram != null) && !callee.IsDeclaration)
			{
				inlined.Clear();
				if (TryInline(candidate, inlined))
				{
					for (let added in inlined)
						AddCandidate(queue, added);
					changed = true;
				}
				else if (mTracker == null)
					notInlined.Add(call, candidate.mSamples);
			}
			else if (mPhase == .ThinPreLink)
				FindImports(FindCalleeSamples(call), imports);
		}
		if (!FunctionSamples.sIsCS)
			MergeNotInlined(notInlined);
		return changed;
	}

	/// The samples of inlined functions go to the functions themselves if they are not inlined now.
	void MergeNotInlined(NotInlined calls)
	{
		for (let (call, samples) in calls.mItems)
		{
			let callee = call.CalledFunction;
			if ((callee == null) || callee.IsDeclaration)
				continue;
			if (((samples.mTotalSamples == 0) && (samples.HeadSamplesEstimate == 0)) || samples.mContext.HasAttribute(.DuplicatedIntoBase))
				continue;
			if (!mOptions.mMergesInlined)
			{
				mNotInlinedCounts.TryAdd(callee, ?, let count);
				*count += samples.HeadSamplesEstimate;
				continue;
			}
			// Samples that were merged already have a head count.
			if (samples.mHeadSamples != 0)
				continue;
			samples.AddHead(samples.HeadSamplesEstimate);
			var target = mReader.GetSamplesFor(callee);
			if (target == null)
			{
				if (mOutlined.TryAdd(FunctionId(FunctionSamples.GetCanonicalName(callee.Name)).Hash, ?, let entry))
					*entry = new .();
				target = *entry;
			}
			target.Merge(samples, 1);
			target.SetSynthetic();
		}
	}

	// Annotating

	/// The line of the function, or 0 if it has no debug info.
	int GetLine(IRFunction func)
	{
		if (let subprogram = func.Subprogram)
			return (.)subprogram.GetUInt("line");
		if (!mOptions.mIsQuiet)
			Report("", 0, scope $"No debug information found in function {func.Name}: Function profile not used", true);
		return 0;
	}

	static bool IsUnlikely(BasicBlock source, BasicBlock target, int numSuccessors, int successor) =>
		((numSuccessors == 2) && (successor == 1) && (source.Terminator.mOpcode == .Invoke)) || (target.Terminator.mOpcode == .Unreachable);

	bool FindWeights(IRFunction func, HashSet<uint64> imports)
	{
		delete mWeights;
		mWeights = new .();
		bool hasSamples = false;
		for (let block in func.Blocks)
		{
			let weight = GetWeight(block);
			hasSamples |= weight != null;
			mWeights.AddBlock(block, weight);
		}
		if (!hasSamples && imports.IsEmpty)
			return false;
		InlineProfile.SetEntryCount(func, mSamples.mHeadSamples + 1, imports);
		if (!mOptions.mUsesProfi)
		{
			let dominators = scope DominatorTree(func);
			let postDominators = scope PostDominatorTree(func);
			let loops = scope LoopInfo(dominators);
			mWeights.Propagate(dominators, postDominators, loops, mSamples.mHeadSamples, mOptions.mMaxIterations);
			return true;
		}
		mWeights.Infer(scope => IsUnlikely);
		if (mWeights[func.mFirst] > 0)
			InlineProfile.SetEntryCount(func, mWeights[func.mFirst], imports);
		return true;
	}

	/// For a call of an unknown function
	void AnnotateTargets(CallBase call)
	{
		if (call.DebugLoc == null)
			return;
		let samples = FindSamples(call);
		if (samples == null)
			return;
		let site = FunctionSamples.GetCallsite(call.DebugLoc);
		var targets = samples.FindBody(site)?.mTargets;
		if ((targets == null) || targets.IsEmpty)
			return;
		let adjusted = scope SortedMap<FunctionId, uint64>();
		if (let probe = PseudoProbe.Get(call))
		{
			if (FunctionSamples.sIsProbeBased && (probe.mFactor < 1))
			{
				for (let target in targets)
				{
					adjusted.TryAdd(target.key, let count);
					*count = (.)((float)target.value * probe.mFactor);
				}
				targets = adjusted;
			}
		}
		uint64 sum = 0;
		for (let target in targets)
			sum += target.value;
		if (!FunctionSamples.sIsCS)
		{
			if (let callees = samples.FindCallees(site))
			{
				for (let callee in callees)
					sum += callee.value.HeadSamplesEstimate;
			}
		}
		if (sum != 0)
		{
			let sorted = SampleRecord.Sort(targets, .. scope .());
			let entries = scope List<ValueProfile.Entry>();
			for (let (target, count) in sorted)
				entries.Add(.(target.Hash, count));
			UpdateTargets(call, entries, sum);
		}
		else if (mOptions.mOverwrites)
			call.SetMetadata((.)MDKind.Prof, null);
	}

	void AnnotateBranch(Instruction terminator)
	{
		let numSuccessors = terminator.NumSuccessors;
		if ((numSuccessors == 1) || ((terminator.mOpcode != .Br) && (terminator.mOpcode != .Switch) && (terminator.mOpcode != .IndirectBr)))
			return;
		let block = terminator.mParent;
		let counts = scope Dictionary<BasicBlock, (uint64 total, uint64 seen)>();
		for (int i < numSuccessors)
		{
			counts.TryAdd(terminator.GetSuccessor(i), ?, let count);
			count.total++;
		}
		let weights = scope List<uint64>();
		uint64 max = 0;
		for (int i < numSuccessors)
		{
			let successor = terminator.GetSuccessor(i);
			let weight = Math.Min(mWeights.GetEdge(block, successor), uint32.MaxValue);
			max = Math.Max(max, weight);
			if (!mOptions.mUsesProfi)
			{
				// 0 would say that the edge is never taken, which samples cannot tell.
				weights.Add((weight == uint32.MaxValue) ? weight : weight + 1);
				continue;
			}
			counts.TryAdd(successor, ?, let count);
			weights.Add(weight / count.total + ((count.seen < weight % count.total) ? 1 : 0));
			count.seen++;
		}
		// Weights that are there already come from the programmer or from instrumentation, and are better.
		MisExpect.CheckProfile(mAnalyses, terminator, weights);
		if ((max > 0) && (!ProfData.ExtractTotal(terminator, ?) || mOptions.mOverwrites))
			ProfData.Set(terminator, weights);
		else if (mOptions.mOverwrites)
			terminator.SetMetadata((.)MDKind.Prof, null);
	}

	void Annotate(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			let weight = mWeights[block];
			if ((weight != 0) || mOptions.mOverwrites || mOptions.mIsBlockAccurate)
			{
				for (let inst in block.Instructions)
				{
					if ((inst.mOpcode != .Call) && (inst.mOpcode != .Invoke))
						continue;
					let call = (CallBase)inst;
					if (weight == 0)
					{
						if (call.IsIndirectCall)
							call.SetMetadata((.)MDKind.Prof, null);
						else
							ProfData.Set(call, uint64[?](0));
					}
					else if (call.CalledFunction == null)
						AnnotateTargets(call);
					else if (call.IntrinsicName.IsEmpty)
						ProfData.Set(call, uint64[?]((uint32)weight));
				}
			}
			AnnotateBranch(block.Terminator);
		}
	}

	void Count(FunctionSamples samples, ref int numUsed, ref int numTotal, ref uint64 total)
	{
		numUsed += mCoverage.GetNumUsed(samples);
		numTotal += samples.mBody.Count;
		for (let entry in samples.mBody)
			total += entry.value.mSamples;
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				if (IsHot(callee.value))
					Count(callee.value, ref numUsed, ref numTotal, ref total);
			}
		}
	}

	void CheckCoverage(IRFunction func)
	{
		if ((mOptions.mRecordCoverage == 0) && (mOptions.mSampleCoverage == 0))
			return;
		int numUsed = 0, numTotal = 0;
		uint64 total = 0;
		Count(mSamples, ref numUsed, ref numTotal, ref total);
		void Check(uint64 used, uint64 all, int wanted, StringView what)
		{
			// Upstream computes with 32 bits.
			let percent = ((uint32)all > 0) ? (uint32)used * 100 / (uint32)all : 100;
			if (percent < (uint32)wanted)
				Report(func.Subprogram?.GetNode("file")?.GetString("filename") ?? "", GetLine(func),
					scope $"{used} of {all} available profile {what} ({percent}%) were applied", true);
		}
		if (mOptions.mRecordCoverage != 0)
			Check((.)numUsed, (.)numTotal, mOptions.mRecordCoverage, "records");
		if (mOptions.mSampleCoverage != 0)
			Check(mCoverage.mUsedSamples, total, mOptions.mSampleCoverage, "samples");
	}

	/// Returns whether anything changed.
	bool Process(IRFunction func)
	{
		mByLocation.Clear();
		mCoverage.Clear();
		// Whether a function without samples never ran, or may have been missed
		uint64 initial = uint64.MaxValue;
		mIsListAccurate = mOptions.mIsAccurateForList && (mSymbolList != null);
		if (mOptions.mIsAccurate || func.HasFnAttribute("profile-sample-accurate"))
		{
			initial = 0;
			mIsListAccurate = false;
		}
		let name = FunctionSamples.GetCanonicalName(func);
		if (mIsListAccurate)
		{
			if (mSymbolList.Contains(func.Name))
				initial = 0;
			// It has samples somewhere, maybe only inlined ones.
			if (mInProfile.Contains(MCPseudoProbe.GetGUID(name)))
				initial = uint64.MaxValue;
		}
		if (!func.HasProfileData)
			InlineProfile.SetEntryCount(func, initial);
		if (FunctionSamples.sIsCS)
			mSamples = mTracker.GetBaseSamples(func);
		else
		{
			mSamples = mReader.GetSamplesFor(func);
			if ((mSamples == null) && !mOutlined.TryGetValue(FunctionId(name).Hash, out mSamples))
			{
				if (let other = mReader.mRemapper?.LookUpNameInProfile(name))
					mOutlined.TryGetValue(FunctionId(other).Hash, out mSamples);
			}
		}
		if ((mSamples == null) || mSamples.IsEmpty)
			return false;
		if (FunctionSamples.sIsProbeBased)
		{
			if (!mProbes.IsValid(func, mSamples) && !mOptions.mSalvagesStale)
				return false;
		}
		else if (GetLine(func) == 0)
			return false;
		let imports = scope HashSet<uint64>();
		var changed = mOptions.mInlinesByPriority ? InlineByPriority(func, imports) : InlineHotFunctions(func, imports);
		if (!FindWeights(func, imports) && !changed)
		{
			CheckCoverage(func);
			return false;
		}
		Annotate(func);
		CheckCoverage(func);
		return true;
	}

	// The module

	bool Initialize()
	{
		switch (SampleProfileReader.Create(mOptions.mFile, mDiagnostics, 0, mOptions.mRemapFile))
		{
		case .Ok(let reader): mReader = reader;
		case .Err(let error):
			Report(mOptions.mFile, 0, scope $"Could not open profile: {error.Message}");
			return false;
		}
		mReader.mSkipsFlat = mPhase == .ThinPostLink;
		mReader.mModule = mModule;
		let result = mReader.Read();
		if (result != .Success)
		{
			Report(mOptions.mFile, 0, scope $"profile reading failed: {result.Message}");
			return false;
		}
		Flush();
		mSymbolList = mReader.TakeSymbolList();
		if (mOnlyWeights)
			ProfileConverter.Flatten(ref mReader.mProfiles, mReader.mIsCS);
		if (mOptions.mIsAccurateForList && (mSymbolList != null) && !mOptions.mIsAccurate)
		{
			mIsListAccurate = true;
			if (let table = mReader.NameTable)
			{
				for (let name in table)
					mInProfile.Add(name.Hash);
			}
		}
		mOptions.AdaptTo(mReader);
		if (mReader.mIsCS)
			mTracker = new .(mReader.mProfiles);
		if (mReader.mIsProbeBased)
		{
			mProbes = new .(mModule);
			if (!mProbes.mIsProbed)
			{
				Report(mModule.mIdentifier, 0, "Pseudo-probe-based profile requires SampleProfileProbePass", true);
				return false;
			}
		}
		if (mOptions.mReportsStaleness || mOptions.mPersistsStaleness || mOptions.mSalvagesStale)
			mMatcher = new .(mModule, mReader, mAnalyses, mProbes, mOptions, mPhase == .ThinPreLink, mSymbolList, mSymbols, mNames);
		return true;
	}

	void NameHashes()
	{
		if (!mReader.mIsMD5)
			return;
		for (let func in mModule.mFunctions)
		{
			mGUIDToName.TryAdd(MCPseudoProbe.GetGUID(func.Name), func.Name);
			let name = FunctionSamples.GetCanonicalName(func);
			mGUIDToName.TryAdd(MCPseudoProbe.GetGUID(name), name);
		}
		void Set(FunctionSamples samples)
		{
			samples.mGUIDToName = mGUIDToName;
			for (let site in samples.mCallsites)
			{
				for (let callee in site.value)
					Set(callee.value);
			}
		}
		for (let entry in mReader.mProfiles)
			Set(entry.value);
	}

	/// The profile is so old that it would do harm.
	bool IsTooStale()
	{
		int numHot = 0, numMismatched = 0;
		for (let entry in mReader.mProfiles)
		{
			let hash = mProbes.GetHash(entry.value.GUID);
			if ((hash == null) || !mSummary.IsHotCount((uint64)mOptions.mStaleCutoff, entry.value.mTotalSamples))
				continue;
			numHot++;
			if (hash.Value != entry.value.mFunctionHash)
				numMismatched++;
		}
		if ((numHot < mOptions.mStaleMinFuncs) || (numMismatched * 100 < numHot * mOptions.mStalePercent))
			return false;
		Report(mModule.mIdentifier, 0, "The input profile significantly mismatches current source code. Please recollect profile to avoid performance regression.");
		return true;
	}

	void FindSymbols()
	{
		// When suffixes make names the same, the order of upstream's symbol table decides which function counts.
		let globals = mModule.GetGlobalValues(.. scope .());
		let order = scope StringMapOrder();
		let named = scope List<GlobalValue>();
		for (let global in globals)
		{
			if (global.Name.IsEmpty)
				continue;
			order.Add(global.Name);
			named.Add(global);
		}
		for (let index in order.GetOrder(.. scope .()))
		{
			let func = named[index] as IRFunction;
			if (func == null)
				continue;
			mSymbols[FunctionId(func.Name).Hash] = func;
			var name = func.Name;
			let shortName = FunctionSamples.GetCanonicalName(func);
			if ((name != shortName) && !shortName.IsEmpty)
			{
				let isNew = mSymbols.TryAdd(FunctionId(shortName).Hash, ?, let entry);
				*entry = isNew ? func : null;
				name = shortName;
			}
			if (let other = mReader.mRemapper?.LookUpNameInProfile(name))
			{
				if ((other != name) && !other.IsEmpty)
					mSymbols.TryAdd(FunctionId(other).Hash, func);
			}
		}
	}

	/// Callers come first.
	void GetFunctionOrder(List<IRFunction> order)
	{
		if (!mOptions.mGoesTopDown)
		{
			if (mOptions.mUsesProfiledGraph)
				Console.Error.WriteLine("WARNING: -use-profiled-call-graph ignored, should be used together with -sample-profile-top-down-load.");
			mOptions.mMergesInlined = false;
			for (let func in mModule.mFunctions)
			{
				if (!IsSkipped(func))
					order.Add(func);
			}
			return;
		}
		if (!mOptions.mUsesProfiledGraph)
		{
			SampleProfileMatcher.GetTopDownOrder(mAnalyses.GetCallGraph(mModule), order);
			return;
		}
		let graph = FunctionSamples.sIsCS ? scope:: ProfiledCallGraph(mTracker) : scope:: ProfiledCallGraph(mReader.mProfiles);
		for (let func in mModule.mFunctions)
		{
			if (!IsSkipped(func))
				graph.AddFunction(FunctionSamples.GetRepresentation(FunctionSamples.GetCanonicalName(func)));
		}
		for (let name in graph.GetPostOrder(mOptions.mSortsCycles, .. scope .()))
		{
			let func = FindFunction(name);
			if ((func != null) && !IsSkipped(func))
				order.Add(func);
		}
		GraphUtils.Reverse(order);
	}

	void RemoveProbes()
	{
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (var inst = block.mFirst; inst != null;)
				{
					let current = inst;
					inst = inst.mNext;
					if (PseudoProbe.IsMarker(current))
						current.EraseFromParent();
					else if ((current is CallBase) && Discriminators.IsPseudoProbe(current.DebugLoc?.Discriminator ?? 0))
					{
						current.DebugLoc = Discriminators.CloneWithDiscriminator(current.DebugLoc,
							PseudoProbe.GetBase(current.DebugLoc.Discriminator).GetValueOrDefault());
					}
				}
			}
		}
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName != PseudoProbe.cDescriptors)
				continue;
			@named.Remove();
			delete named;
		}
	}

	/// Returns whether anything changed.
	public bool Run()
	{
		if (!Initialize())
			return false;
		NameHashes();
		let context = mModule.mContext;
		if (mModule.GetModuleFlagMetadata("ProfileSummary") == null)
		{
			// 1: modules with different ones cannot be linked.
			mModule.GetOrAddNamedMetadata("llvm.module.flags").mOperands.Add(context.GetTuple(context.GetValueMetadata(context.GetInt(context.Int32Type, 1)),
				context.GetMDString("ProfileSummary"), mReader.mSummary.ToMetadata(context)));
			mSummary = mAnalyses.RefreshProfileSummary(mModule);
		}
		else
			mSummary = mAnalyses.GetProfileSummary(mModule, true);
		if (FunctionSamples.sIsProbeBased && IsTooStale())
			return false;
		FindSymbols();
		mMatcher?.Run();
		bool changed = false;
		for (let func in GetFunctionOrder(.. scope .()))
		{
			if (Process(func))
			{
				mAnalyses.Invalidate(func, scope PreservedAnalyses());
				changed = true;
			}
		}
		for (let entry in mNotInlinedCounts)
			InlineProfile.UpdateCallee(entry.key, (.)entry.value);
		if (mOptions.mRemovesProbes && FunctionSamples.sIsProbeBased)
			RemoveProbes();
		return changed;
	}
}

/// sample-profile: annotates the module with a profile made from samples.
class SampleProfileLoaderPass : ModulePass
{
	SampleProfileLoader.Phase mPhase;
	String mFile ~ delete _;
	bool mOnlyWeights;

	/// At O0, profiles are merged over all contexts and only the weights are used.
	public this(SampleProfileLoader.Phase phase = .None, StringView file = "", bool onlyWeights = false)
	{
		mPhase = phase;
		mFile = new .(file);
		mOnlyWeights = onlyWeights;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		scope SampleProfileLoader(module, analyses, mPhase, mFile, mOnlyWeights).Run();
		return .None();
	}
}
