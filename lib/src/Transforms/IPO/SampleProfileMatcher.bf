// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SampleProfileMatcher.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// Finds out which places in an outdated profile belong to those in the code now, going by the order of the calls.
class SampleProfileMatcher
{
	typealias Anchors = SortedMap<LineLocation, FunctionId>;
	typealias LocationMap = Dictionary<LineLocation, LineLocation>;

	enum MatchState { Unknown, InitialMatch, InitialMismatch, UnchangedMatch, UnchangedMismatch, RecoveredMismatch, RemovedMatch }

	const String cUnknownCallee = "unknown.indirect.callee";

	struct Pair : this(IRFunction mFunc, uint64 mProfile), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mFunc) &* 31 &+ (int)mProfile;
	}

	Module mModule;
	SampleProfileReader mReader;
	AnalysisManager mAnalyses;
	PseudoProbeManager mProbes;
	SampleLoaderOptions mOptions;
	bool mIsPreLink;
	ProfileSymbolList mSymbolList;
	/// Functions by the hash of the name, and names in the profile by that of the name in the module. Both belong to the loader.
	Dictionary<uint64, IRFunction> mSymbols;
	Dictionary<uint64, FunctionId> mNames;

	SampleProfileMap mFlattened = new .() ~ delete _;
	/// By the name without suffixes
	Dictionary<StringView, LocationMap> mMappings = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<StringView, SortedMap<LineLocation, MatchState>> mStates = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Pair, bool> mMatches = new .() ~ delete _;
	/// Functions that were given the profile of another one
	List<(IRFunction func, FunctionId profile)> mRenamed = new .() ~ delete _;
	Dictionary<uint64, IRFunction> mWithoutProfile = new .() ~ delete _;

	uint64 mTotalFuncs, mStaleFuncs, mTotalCallsites, mMismatchedCallsites, mRecoveredCallsites, mTotalSamples, mMismatchedSamples,
		mMismatchedCallsiteSamples, mRecoveredCallsiteSamples, mRenamedFuncs, mRenamedSamples;

	public this(Module module, SampleProfileReader reader, AnalysisManager analyses, PseudoProbeManager probes, SampleLoaderOptions options, bool isPreLink,
		ProfileSymbolList symbolList, Dictionary<uint64, IRFunction> symbols, Dictionary<uint64, FunctionId> names)
	{
		mModule = module;
		mReader = reader;
		mAnalyses = analyses;
		mProbes = probes;
		mOptions = options;
		mIsPreLink = isPreLink;
		mSymbolList = symbolList;
		mSymbols = symbols;
		mNames = names;
	}

	bool IsReporting => mOptions.mReportsStaleness || mOptions.mPersistsStaleness;

	FunctionSamples GetFlattened(FunctionId func) => mFlattened.Get(func.Hash);
	FunctionSamples GetFlattened(IRFunction func) => GetFlattened(FunctionId(FunctionSamples.GetCanonicalName(func)));

	public void Run()
	{
		ProfileConverter.Flatten(mReader.mProfiles, mFlattened, FunctionSamples.sIsCS);
		if (mOptions.mSalvagesUnused)
			FindFunctionsWithoutProfile();
		let order = scope List<IRFunction>();
		GetTopDownOrder(mAnalyses.GetCallGraph(mModule), order);
		for (let func in order)
			Match(func);
		if (mOptions.mSalvagesUnused)
			UseRenamedProfiles();
		if (mOptions.mSalvagesStale)
		{
			for (let entry in mReader.mProfiles)
				Distribute(entry.value);
		}
		if (IsReporting)
			Report();
		mFlattened.DeleteAll();
	}

	/// Callers come first.
	public static void GetTopDownOrder(LazyCallGraph graph, List<IRFunction> order)
	{
		graph.BuildRefSCCs();
		for (let refSCC in graph.mPostOrder)
		{
			for (let scc in refSCC.mSCCs)
			{
				for (let node in scc.mNodes)
				{
					if (!SampleProfileLoader.IsSkipped(node.mFunc))
						order.Add(node.mFunc);
				}
			}
		}
		GraphUtils.Reverse(order);
	}

	/// The places of calls, and of blocks with an empty name if there are probes.
	static void FindAnchors(IRFunction func, Anchors anchors)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let location = inst.DebugLoc;
				if (location == null)
					continue;
				let call = inst as CallBase;
				let isRealCall = (call != null) && call.IntrinsicName.IsEmpty;
				let probe = FunctionSamples.sIsProbeBased ? PseudoProbe.Get(inst) : null;
				if (FunctionSamples.sIsProbeBased ? (probe == null) : !isRealCall)
					continue;
				LineLocation place;
				StringView callee = "";
				var site = location.GetNode("inlinedAt");
				if (site != null)
				{
					var inner = location;
					for (var next = site.GetNode("inlinedAt"); next != null; next = site.GetNode("inlinedAt"))
					{
						inner = site;
						site = next;
					}
					place = FunctionSamples.GetCallsite(site, FunctionSamples.sIsFS);
					callee = inner.ScopeNode?.Subprogram?.GetString("linkageName") ?? "";
				}
				else
				{
					place = (probe != null) ? .(probe.Value.mIndex, 0) : FunctionSamples.GetCallsite(location, FunctionSamples.sIsFS);
					if (isRealCall)
						callee = (call.CalledFunction != null) ? FunctionSamples.GetCanonicalName(call.CalledFunction.Name) : cUnknownCallee;
				}
				if (anchors.TryAdd(place, let entry))
					*entry = FunctionId(callee);
			}
		}
	}

	static void FindAnchors(FunctionSamples samples, Anchors anchors)
	{
		void Add(LineLocation location, FunctionId callee)
		{
			// Several callees are like an indirect call.
			let isNew = anchors.TryAdd(location, let entry);
			*entry = isNew ? callee : FunctionId(cUnknownCallee);
		}

		// Lines in front of that of the function are not to be trusted.
		for (let entry in samples.mBody)
		{
			if (((entry.key.mLine & 0x8000) != 0) || (entry.value.mTargets == null))
				continue;
			for (let target in entry.value.mTargets)
				Add(entry.key, target.key);
		}
		for (let site in samples.mCallsites)
		{
			if ((site.key.mLine & 0x8000) != 0)
				continue;
			for (let callee in site.value)
				Add(site.key, callee.key);
		}
	}

	bool Matches(FunctionId func, FunctionId profile, bool onlyKnown)
	{
		if (func == profile)
			return true;
		IRFunction irFunc = null;
		if (!mOptions.mSalvagesUnused || !mWithoutProfile.TryGetValue(func.Hash, out irFunc) || mSymbols.ContainsKey(profile.Hash))
			return false;
		return Matches(irFunc, profile, onlyKnown);
	}

	bool Matches(IRFunction func, FunctionId profile, bool onlyKnown)
	{
		if (mMatches.TryGetValue(.(func, profile.Hash), let known))
			return known;
		if (onlyKnown)
			return false;
		let result = IsSimilar(func, profile);
		mMatches[.(func, profile.Hash)] = result;
		if (result)
		{
			mRenamed.RemoveAll(scope (entry) => entry.func == func);
			mRenamed.Add((func, profile));
		}
		return result;
	}

	/// The name of a function without namespace and parameters. Empty if the name is not a mangled one. (ItaniumPartialDemangler)
	void GetBaseName(StringView name, String result)
	{
		if (!name.StartsWith("_Z"))
			return;
		var rest = name.Substring(2);
		let isNested = rest.StartsWith('N');
		if (isNested)
			rest.RemoveFromStart(1);
		while (isNested && !rest.IsEmpty && ((rest[0] == 'K') || (rest[0] == 'V') || (rest[0] == 'R') || (rest[0] == 'O')))
			rest.RemoveFromStart(1);
		if (!isNested && rest.StartsWith('L'))
			rest.RemoveFromStart(1);
		bool isComplete = false;
		while (!rest.IsEmpty && rest[0].IsDigit)
		{
			int length = 0;
			while (!rest.IsEmpty && rest[0].IsDigit)
			{
				length = length * 10 + (rest[0] - '0');
				rest.RemoveFromStart(1);
			}
			if (length > rest.Length)
				break;
			result.Set(rest.Substring(0, length));
			rest.RemoveFromStart(length);
			isComplete = !isNested || rest.StartsWith('E');
			if (isComplete)
				break;
		}
		// Parameters or nothing of a variable come next. Everything else needs all of the demangler.
		if (!isComplete || rest.StartsWith('B') || result.StartsWith("_GLOBAL__N"))
			mAnalyses.ReportUnsupported(scope $"matching the profile of a function by the name {name}");
	}

	/// Whether the profile may be one of func under its former name
	bool IsSimilar(IRFunction func, FunctionId profile)
	{
		let baseName = GetBaseName(func.Name, .. scope .()), profileBaseName = GetBaseName(profile.Name, .. scope .());
		if (!baseName.IsEmpty && (baseName == profileBaseName))
			return true;
		var samples = GetFlattened(profile);
		if ((samples == null) && mOptions.mLoadsForMatching)
		{
			if (mReader.ReadMore(scope HashSet<StringView>() { profile.Name }) != .Success)
				return false;
			samples = mReader.GetSamplesFor(profile.Name);
		}
		if ((samples == null) || (func.NumBlocks < mOptions.mMinBlocksForMatching) || (samples.mBody.Count < mOptions.mMinBlocksForMatching))
			return false;
		if (FunctionSamples.sIsProbeBased && (mProbes.GetHash(func) == samples.mFunctionHash))
			return true;
		let anchors = FindAnchors(func, .. scope Anchors()), profileAnchors = FindAnchors(samples, .. scope Anchors());
		let calls = GetCalls(anchors, .. scope .()), profileCalls = GetAll(profileAnchors, .. scope .());
		if ((calls.Count < mOptions.mMinCallsForMatching) || (profileCalls.Count < mOptions.mMinCallsForMatching))
			return false;
		let matched = FindCommonSequence(calls, profileCalls, false, .. scope .());
		return (float)matched.Count / profileCalls.Count * 100 > mOptions.mSimilarityThreshold;
	}

	static void GetCalls(Anchors anchors, List<(LineLocation place, FunctionId callee)> calls)
	{
		for (let anchor in anchors)
		{
			if (!anchor.value.Name.IsEmpty)
				calls.Add((anchor.key, anchor.value));
		}
	}

	static void GetAll(Anchors anchors, List<(LineLocation place, FunctionId callee)> calls)
	{
		for (let anchor in anchors)
			calls.Add((anchor.key, anchor.value));
	}

	void FindCommonSequence(List<(LineLocation place, FunctionId callee)> a, List<(LineLocation place, FunctionId callee)> b, bool matchesUnused,
		LocationMap result)
	{
		LongestCommonSequence.Find(a.Count, b.Count, scope (x, y) => Matches(a[x].callee, b[y].callee, !matchesUnused),
			scope (x, y) => { result.TryAdd(a[x].place, b[y].place); });
	}

	/// Places between matched calls move along with the nearer one.
	static void MatchOtherPlaces(LocationMap matched, Anchors anchors, LocationMap result)
	{
		int32 delta = 0;
		let pending = scope List<LineLocation>();
		void Add(LineLocation from, LineLocation to)
		{
			if (from != to)
				result.TryAdd(from, to);
		}
		for (let anchor in anchors)
		{
			let place = anchor.key;
			if (matched.TryGetValue(place, let target))
			{
				Add(place, target);
				delta = (int32)(target.mLine &- place.mLine);
				// The second half is nearer to this call than to the last one. That replaces nothing that is there, as upstream.
				for (int i = (pending.Count + 1) / 2; i < pending.Count; i++)
					Add(pending[i], .(pending[i].mLine &+ (uint32)delta, pending[i].mDiscriminator));
				pending.Clear();
				continue;
			}
			Add(place, .(place.mLine &+ (uint32)delta, place.mDiscriminator));
			pending.Add(place);
		}
	}

	void Match(IRFunction func)
	{
		var samples = GetFlattened(func);
		if ((samples == null) && mOptions.mSalvagesUnused)
		{
			for (let entry in mRenamed)
			{
				if (entry.func != func)
					continue;
				samples = GetFlattened(entry.profile);
				if ((samples == null) && mOptions.mLoadsForMatching)
					samples = mReader.GetSamplesFor(entry.profile.Name);
			}
		}
		if (samples == null)
			return;
		let anchors = FindAnchors(func, .. scope Anchors()), profileAnchors = FindAnchors(samples, .. scope Anchors());
		if (IsReporting)
			RecordStates(func, anchors, profileAnchors, null);
		if (!mOptions.mSalvagesStale)
			return;
		let isMismatch = FunctionSamples.sIsProbeBased && !mProbes.IsValid(func, samples);
		let matchesPlaces = !FunctionSamples.sIsProbeBased || isMismatch;
		if (isMismatch && mIsPreLink)
			func.AddFnAttr("profile-checksum-mismatch", "");
		if (mMappings.TryAdd(FunctionSamples.GetCanonicalName(func), ?, let mapping))
			*mapping = new .();
		if (matchesPlaces || mOptions.mSalvagesUnused)
		{
			let calls = GetCalls(anchors, .. scope .()), profileCalls = GetAll(profileAnchors, .. scope .());
			if (!calls.IsEmpty && !profileCalls.IsEmpty && (calls.Count <= mOptions.mMaxCallsites) && (profileCalls.Count <= mOptions.mMaxCallsites))
			{
				let matched = FindCommonSequence(calls, profileCalls, mOptions.mSalvagesUnused, .. scope .());
				if (matchesPlaces)
					MatchOtherPlaces(matched, anchors, *mapping);
			}
		}
		if (matchesPlaces && IsReporting)
			RecordStates(func, anchors, profileAnchors, *mapping);
	}

	void FindFunctionsWithoutProfile()
	{
		if (FunctionSamples.sUseMD5)
			return;
		let names = scope HashSet<StringView>();
		if (let table = mReader.NameTable)
		{
			for (let name in table)
				names.Add(name.Name);
		}
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			let name = FunctionSamples.GetCanonicalName(func.Name);
			if ((GetFlattened(func) == null) && !names.Contains(name) && !(mSymbolList?.Contains(name) ?? false))
				mWithoutProfile[FunctionId(name).Hash] = func;
		}
	}

	void UseRenamedProfiles()
	{
		let profiles = scope HashSet<StringView>();
		for (let entry in mRenamed)
		{
			let name = FunctionId(entry.func.Name);
			profiles.Add(entry.profile.Name);
			mNames.TryAdd(name.Hash, entry.profile);
			mSymbols.Remove(name.Hash);
			mSymbols.TryAdd(entry.profile.Hash, entry.func);
		}
		mReader.ReadMore(profiles);
		mReader.mNameMap = mNames;
	}

	void Distribute(FunctionSamples samples)
	{
		if (mMappings.TryGetValue(samples.Name, let mapping))
			samples.mLocationMap = mapping;
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
				Distribute(callee.value);
		}
	}

	// Statistics

	static bool IsMismatch(MatchState state) => (state == .InitialMismatch) || (state == .UnchangedMismatch) || (state == .RemovedMatch);

	/// The mapping is null before the matching.
	void RecordStates(IRFunction func, Anchors anchors, Anchors profileAnchors, LocationMap mapping)
	{
		if (mStates.TryAdd(FunctionSamples.GetCanonicalName(func.Name), ?, let entry))
			*entry = new .();
		let states = *entry;
		for (let anchor in anchors)
		{
			var place = anchor.key;
			if ((mapping != null) && mapping.TryGetValue(place, let moved))
				place = moved;
			if (!profileAnchors.TryGet(place, let callee) || (callee != anchor.value))
				continue;
			if (states.TryAdd(place, let state))
				*state = .InitialMatch;
			else if (mapping != null)
			{
				if (*state == .InitialMatch)
					*state = .UnchangedMatch;
				else if (*state == .InitialMismatch)
					*state = .RecoveredMismatch;
			}
		}
		for (let anchor in profileAnchors)
		{
			if (states.TryAdd(anchor.key, let state))
				*state = .InitialMismatch;
			else if (mapping != null)
			{
				if (*state == .InitialMismatch)
					*state = .UnchangedMismatch;
				else if (*state == .InitialMatch)
					*state = .RemovedMatch;
			}
		}
	}

	void CountMismatched(FunctionSamples samples, bool isTop)
	{
		let hash = mProbes.GetHash(samples.GUID);
		if (hash == null)
			return;
		if (hash.Value != samples.mFunctionHash)
		{
			if (isTop)
				mStaleFuncs++;
			mMismatchedSamples += samples.mTotalSamples;
			return;
		}
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
				CountMismatched(callee.value, false);
		}
	}

	void CountCallsiteSamples(FunctionSamples samples)
	{
		if (!mStates.TryGetValue(samples.Name, let states) || states.IsEmpty)
			return;
		void Add(MatchState state, uint64 count)
		{
			if (IsMismatch(state))
				mMismatchedCallsiteSamples += count;
			else if (state == .RecoveredMismatch)
				mRecoveredCallsiteSamples += count;
		}
		for (let entry in samples.mBody)
			Add(states.Get(entry.key), entry.value.mSamples);
		for (let site in samples.mCallsites)
		{
			let state = states.Get(site.key);
			uint64 count = 0;
			for (let callee in site.value)
				count += callee.value.mTotalSamples;
			Add(state, count);
			if (IsMismatch(state))
				continue;
			for (let callee in site.value)
				CountCallsiteSamples(callee.value);
		}
	}

	void CountRenamed(FunctionSamples samples, HashSet<uint64> renamed)
	{
		if (renamed.Contains(samples.GUID))
		{
			mRenamedSamples += samples.mTotalSamples;
			return;
		}
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
				CountRenamed(callee.value, renamed);
		}
	}

	void Report()
	{
		let renamed = scope HashSet<uint64>();
		for (let entry in mRenamed)
		{
			renamed.Add(entry.profile.Hash);
			if (entry.func.mLinkage != .AvailableExternally)
				mRenamedFuncs++;
		}
		for (let func in mModule.mFunctions)
		{
			if (SampleProfileLoader.IsSkipped(func) || (func.mLinkage == .AvailableExternally))
				continue;
			let samples = mReader.GetSamplesFor(func);
			if (samples == null)
				continue;
			mTotalFuncs++;
			mTotalSamples += samples.mTotalSamples;
			if (!renamed.IsEmpty)
				CountRenamed(samples, renamed);
			if (FunctionSamples.sIsProbeBased)
				CountMismatched(samples, true);
			if (mStates.TryGetValue(samples.Name, let states))
			{
				for (let state in states)
				{
					mTotalCallsites++;
					if (IsMismatch(state.value))
						mMismatchedCallsites++;
					else if (state.value == .RecoveredMismatch)
						mRecoveredCallsites++;
				}
			}
			CountCallsiteSamples(samples);
		}
		if (mOptions.mReportsStaleness)
		{
			let text = scope String();
			if (FunctionSamples.sIsProbeBased)
				text.AppendF($"({mStaleFuncs}/{mTotalFuncs}) of functions' profile are invalid and ({mMismatchedSamples}/{mTotalSamples}) of samples are discarded due to function hash mismatch.\n");
			if (mOptions.mSalvagesUnused)
				text.AppendF($"({mRenamedFuncs}/{mTotalFuncs}) of functions' profile are matched and ({mRenamedSamples}/{mTotalSamples}) of samples are reused by call graph matching.\n");
			let callsites = mMismatchedCallsites + mRecoveredCallsites, samples = mMismatchedCallsiteSamples + mRecoveredCallsiteSamples;
			text.AppendF($"({callsites}/{mTotalCallsites}) of callsites' profile are invalid and ({samples}/{mTotalSamples}) of samples are discarded due to callsite location mismatch.\n");
			text.AppendF($"({mRecoveredCallsites}/{callsites}) of callsites and ({mRecoveredCallsiteSamples}/{samples}) of samples are recovered by stale profile matching.\n");
			Console.Error.Write(text);
		}
		if (mOptions.mPersistsStaleness)
			Persist();
	}

	void Persist()
	{
		let context = mModule.mContext;
		let operands = scope List<Metadata>();
		void Add(StringView name, uint64 value)
		{
			operands.Add(context.GetMDString(name));
			operands.Add(context.GetValueMetadata(context.GetInt(context.Int64Type, value)));
		}
		if (FunctionSamples.sIsProbeBased)
		{
			Add("NumStaleProfileFunc", mStaleFuncs);
			Add("TotalProfiledFunc", mTotalFuncs);
			Add("MismatchedFunctionSamples", mMismatchedSamples);
			Add("TotalFunctionSamples", mTotalSamples);
		}
		if (mOptions.mSalvagesUnused)
		{
			Add("NumCallGraphRecoveredProfiledFunc", mRenamedFuncs);
			Add("NumCallGraphRecoveredFuncSamples", mRenamedSamples);
		}
		Add("NumMismatchedCallsites", mMismatchedCallsites);
		Add("NumRecoveredCallsites", mRecoveredCallsites);
		Add("TotalProfiledCallsites", mTotalCallsites);
		Add("MismatchedCallsiteSamples", mMismatchedCallsiteSamples);
		Add("RecoveredCallsiteSamples", mRecoveredCallsiteSamples);
		mModule.GetOrAddNamedMetadata("llvm.stats").mOperands.Add(context.GetTuple(params operands));
	}
}
