// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the use of profiles in llvm/lib/Transforms/Instrumentation/PGOInstrumentation.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// Gives a function the counts of a profile.
class PGOFunctionUse
{
	PGOModule mPlan;
	IRFunction mFunc;
	AnalysisManager mAnalyses;
	PGOFunctionPlan mInfo ~ delete _;
	NamedInstrProfRecord mRecord;
	/// Where the counts of selects start
	int mSelects;
	public uint64 mMaxCount;

	public this(PGOModule plan, IRFunction func, bool countsEntry, bool countsLoopEntries, bool hasSingleBytes)
	{
		mPlan = plan;
		mFunc = func;
		mAnalyses = plan.mAnalyses;
		mInfo = new .(plan, func, countsEntry, countsLoopEntries, hasSingleBytes);
	}

	void Warn(StringView message) => PGOOptions.Warn(mFunc.mModule.mIdentifier, message);

	public bool FindRecord(IndexedInstrProfReader reader)
	{
		let error = reader.GetRecord(mInfo.mName, mInfo.mHash, mInfo.mOldName, out mRecord, let mismatchSum);
		if (error == .Success)
			return true;
		bool isSilent = false;
		if (error == .UnknownFunction)
			isSilent = !PGOOptions.Is(mAnalyses, "pgo-warn-missing-function");
		else if ((error == .HashMismatch) || (error == .Malformed))
		{
			isSilent = PGOOptions.Is(mAnalyses, "no-pgo-warn-mismatch") || (PGOOptions.Is(mAnalyses, "no-pgo-warn-mismatch-comdat-weak", true) &&
				((mFunc.mComdat != null) || (mFunc.mLinkage == .WeakAny) || (mFunc.mLinkage == .AvailableExternally)));
			MarkMismatch();
		}
		if (!isSilent)
		{
			let text = scope String();
			error.GetText(reader.mDetail, text);
			Warn(scope $"{text} {mFunc.Name} Hash = {mInfo.mHash} up to {mismatchSum} count discarded");
		}
		return false;
	}

	void MarkMismatch()
	{
		const String cName = "instr_prof_hash_mismatch";
		let names = scope List<Metadata>();
		if (let old = mFunc.GetMetadata((.)MDKind.Annotation))
		{
			for (let name in old.mOperands)
			{
				if ((name as MDString)?.mString == cName)
					return;
				names.Add(name);
			}
		}
		let context = mFunc.mModule.mContext;
		names.Add(context.GetMDString(cName));
		mFunc.SetMetadata((.)MDKind.Annotation, context.GetTuple(params names));
	}

	/// The reader has one record at a time, so nothing may be read before this is done with.
	public void Apply(List<IRFunction> hot, List<IRFunction> cold)
	{
		if (mInfo.mCoverage != null)
		{
			ApplyCoverage();
			return;
		}
		if (mRecord.IsPseudo)
		{
			mFunc.RemoveFnAttr(.Cold);
			if (mRecord.mCounts[0] == InstrProfFormat.cPseudoHot)
				mFunc.AddFnAttr(.Hot);
			return;
		}
		if (!SetCounts())
		{
			Warn(scope $"Inconsistent number of counts in {mFunc.Name}: the profile may be stale or there is a function name collision.");
			return;
		}
		bool areZero = true;
		for (let count in mRecord.mCounts)
			areZero &= count == 0;
		if (areZero)
		{
			InlineProfile.SetEntryCount(mFunc, 0);
			if (mMaxCount != 0)
				cold.Add(mFunc);
			return;
		}
		Propagate();
		AnnotateSelects();
		SetEntryCount(hot, cold);
		SetBranchWeights();
		AnnotateValues();
		AnnotateIrreducibleHeaders();
		if (PGOOptions.Is(mAnalyses, "pgo-fix-entry-count", true))
			FixEntryCount();
	}

	void SetEdge(CFGEdge edge, uint64 count)
	{
		edge.mCount = count;
		mInfo.mTree.Find(edge.mSource).mUnknownOut--;
		mInfo.mTree.Find(edge.mDest).mUnknownIn--;
	}

	/// The counts of blocks that had counters, and of the edges these were for
	bool SetCounts()
	{
		let tree = mInfo.mTree;
		let outside = tree.Find(null);
		// The edges into and out of the function are not complete.
		if (outside != null)
			outside.mUnknownIn = outside.mUnknownOut = 2;
		let blocks = scope List<BasicBlock>();
		mInfo.GetCountedBlocks(blocks);
		for (let edge in tree.mEdges)
		{
			if (edge.mRemoved)
				continue;
			let source = tree.Find(edge.mSource), dest = tree.Find(edge.mDest);
			source.mOut.Add(edge);
			source.mUnknownOut++;
			dest.mIn.Add(edge);
			dest.mUnknownIn++;
		}
		if (blocks.Count + mInfo.mSelectCount != mRecord.mCounts.Count)
			return false;
		mSelects = blocks.Count;
		for (let block in blocks)
		{
			var count = mRecord.mCounts[@block.Index];
			// Other counters may have run while the one of the entry was lost.
			if ((block == mFunc.mFirst) && (count == 0))
				count = 1;
			tree.Find(block).mCount = count;
		}
		for (let edge in tree.mEdges)
		{
			if (edge.mRemoved || edge.mInTree)
				continue;
			let source = tree.Find(edge.mSource), dest = tree.Find(edge.mDest);
			if (source.mCount.HasValue && (source.mOut.Count == 1))
				SetEdge(edge, source.mCount.Value);
			else if (dest.mCount.HasValue && (dest.mIn.Count == 1))
				SetEdge(edge, dest.mCount.Value);
			else
				SetEdge(edge, 0);
		}
		return true;
	}

	static uint64 Sum(List<CFGEdge> edges)
	{
		uint64 total = 0;
		for (let edge in edges)
		{
			if (!edge.mRemoved && edge.mCount.HasValue)
				total &+= edge.mCount.Value;
		}
		return total;
	}

	void SetLast(List<CFGEdge> edges, uint64 total)
	{
		let sum = Sum(edges);
		for (let edge in edges)
		{
			if (edge.mCount.HasValue)
				continue;
			SetEdge(edge, (total > sum) ? total - sum : 0);
			return;
		}
	}

	/// What goes into a block comes out again.
	void Propagate()
	{
		bool changes = true;
		while (changes)
		{
			changes = false;
			for (var block = mFunc.mLast; block != null; block = block.mPrev)
			{
				let info = mInfo.mTree.Find(block);
				if (info == null)
					continue;
				if (!info.mCount.HasValue)
				{
					if ((info.mUnknownOut != 0) && (info.mUnknownIn != 0))
						continue;
					info.mCount = Sum((info.mUnknownOut == 0) ? info.mOut : info.mIn);
					changes = true;
				}
				if (info.mUnknownOut == 1)
				{
					SetLast(info.mOut, info.mCount.Value);
					changes = true;
				}
				if (info.mUnknownIn == 1)
				{
					SetLast(info.mIn, info.mCount.Value);
					changes = true;
				}
			}
		}
	}

	void AnnotateSelects()
	{
		if (mInfo.mSelectCount == 0)
			return;
		var index = mSelects;
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!mInfo.IsCounted(inst))
					continue;
				let count = mRecord.mCounts[index++];
				uint64 total = 0;
				if (let info = mInfo.mTree.Find(block))
				{
					total = info.mCount.GetValueOrDefault();
					if (total < count)
						info.mCount = count;
				}
				let rest = (total > count) ? total - count : 0;
				let max = Math.Max(count, rest);
				if (max != 0)
					PGOOptions.SetWeights(mAnalyses, inst, uint64[?](count, rest), max);
			}
		}
	}

	void SetEntryCount(List<IRFunction> hot, List<IRFunction> cold)
	{
		var entry = mInfo.mTree.Find(mFunc.mFirst).mCount.GetValueOrDefault();
		var max = entry;
		for (let block in mFunc.Blocks)
		{
			if (let info = mInfo.mTree.Find(block))
				max = Math.Max(max, info.mCount.GetValueOrDefault());
		}
		if ((max > 0) && (entry == 0))
			entry = 1;
		InlineProfile.SetEntryCount(mFunc, entry);
		let summary = mAnalyses.GetProfileSummary(mFunc.mModule);
		if (summary.IsHotCount(entry))
			hot.Add(mFunc);
		else if (summary.IsColdCount(max))
			cold.Add(mFunc);
	}

	void SetBranchWeights()
	{
		for (let block in mFunc.Blocks)
		{
			let terminator = block.Terminator;
			if (terminator.NumSuccessors < 2)
				continue;
			switch (terminator.mOpcode)
			{
			case .Br, .Switch, .IndirectBr, .Invoke, .CallBr:
			default: continue;
			}
			let info = mInfo.mTree.Find(block);
			if ((info == null) || (info.mCount.GetValueOrDefault() == 0))
				continue;
			let counts = scope uint64[terminator.NumSuccessors];
			uint64 max = 0;
			for (let edge in info.mOut)
			{
				if (edge.mDest == null)
					continue;
				let count = edge.mCount.GetValueOrDefault();
				max = Math.Max(max, count);
				counts[PGOFunctionPlan.GetSuccessorNumber(terminator, edge.mDest)] = count;
			}
			if (max != 0)
				PGOOptions.SetWeights(mAnalyses, terminator, counts, max);
			else
				Warn(scope $"Profile in {mFunc.Name} partially ignored, possibly due to the lack of a return path.");
		}
	}

	void AnnotateValues()
	{
		if (PGOOptions.Is(mAnalyses, "disable-vp"))
			return;
		PGOOptions.AttachName(mFunc, mInfo.mName);
		for (int kind < mInfo.mSites.Count)
		{
			let sites = mInfo.mSites[kind];
			let values = mRecord.GetSites(kind);
			let vtableLimit = PGOOptions.Number(mAnalyses, "icp-max-num-vtables", 6);
			if ((kind == InstrProfFormat.cVTableTarget) && (values.Length > 0) && (values.Length != sites.Count) && (vtableLimit != 0))
			{
				sites.Clear();
				sites.AddRange(mInfo.mVTableSites);
			}
			if (values.Length != sites.Count)
			{
				let names = StringView[?]("indirect call target", "memory intrinsic functions size", "The profiled address point of the vtable");
				Warn(scope $"Inconsistent number of value sites for {names[kind]} profiling in \"{mFunc.Name}\", possibly due to the use of a stale profile.");
				continue;
			}
			let limit = (kind == InstrProfFormat.cMemOpSize) ? PGOOptions.Number(mAnalyses, "memop-max-annotations", 4)
				: (kind == InstrProfFormat.cVTableTarget) ? vtableLimit : PGOOptions.Number(mAnalyses, "icp-max-annotations", 3);
			let entries = scope List<ValueProfile.Entry>();
			for (let site in sites)
			{
				entries.Clear();
				uint64 total = 0;
				for (let value in values[@site.Index])
				{
					entries.Add(.(value.mValue, value.mCount));
					total = (uint64.MaxValue - value.mCount < total) ? uint64.MaxValue : total + value.mCount;
				}
				// A limit of 0 comes after the decrement upstream, so it is none.
				ValueProfile.Set(site.mInst, entries, total, (.)kind, (limit == 0) ? entries.Count : (.)limit);
			}
		}
	}

	void AnnotateIrreducibleHeaders()
	{
		let frequencies = mAnalyses.Get<BlockFrequencyInfo>(mFunc);
		let context = mFunc.mModule.mContext;
		for (let block in mFunc.Blocks)
		{
			bool isTarget = frequencies.IsIrreducibleHeader(block);
			for (let pred in block.GetPredecessors(.. scope .()))
				isTarget |= pred.Terminator.mOpcode == .IndirectBr;
			if (!isTarget)
				continue;
			let count = mInfo.mTree.Find(block)?.mCount ?? 0;
			block.Terminator.SetMetadata((.)MDKind.IrrLoop, context.GetTuple(context.GetMDString("loop_header_weight"),
				context.GetValueMetadata(context.GetInt(context.Int64Type, count))));
		}
	}

	/// The frequencies that follow from the branch weights may say something else than the counts. Then the count of the entry makes up for it.
	void FixEntryCount()
	{
		let tree = scope DominatorTree(mFunc);
		let loops = scope LoopInfo(tree);
		let probabilities = scope BranchProbabilityInfo(mFunc, loops, null, tree, scope PostDominatorTree(mFunc));
		let frequencies = scope BlockFrequencyInfo(mFunc, probabilities, loops);
		double sum = 0, frequencySum = 0;
		for (let block in mFunc.Blocks)
		{
			let info = mInfo.mTree.Find(block);
			if (info == null)
				continue;
			sum += (double)info.mCount.GetValueOrDefault();
			frequencySum += (double)frequencies.GetProfileCount(block).GetValueOrDefault();
		}
		if ((sum == 0) || (sum == frequencySum))
			return;
		let scale = sum / frequencySum;
		if ((scale < 1.001) && (scale > 0.999))
			return;
		let entry = mInfo.mTree.Find(mFunc.mFirst).mCount.GetValueOrDefault();
		let fixedEntry = Math.Max((uint64)(0.5 + (double)entry * scale), 1);
		if (fixedEntry != entry)
			InlineProfile.SetEntryCount(mFunc, fixedEntry);
	}

	/// The profile only says which blocks ran.
	void ApplyCoverage()
	{
		let covered = scope HashSet<BasicBlock>();
		let work = scope List<BasicBlock>();
		let users = scope Dictionary<BasicBlock, List<BasicBlock>>();
		defer { for (let list in users.Values) delete list; }
		int index = 0;
		for (let block in mFunc.Blocks)
		{
			if (mInfo.mCoverage.ShouldInstrument(block))
			{
				if ((index < mRecord.mCounts.Count) && (mRecord.mCounts[index] != 0))
				{
					covered.Add(block);
					work.Add(block);
				}
				index++;
			}
			let dependencies = scope SetVector<BasicBlock>();
			mInfo.mCoverage.GetDependencies(block, dependencies);
			for (let other in dependencies)
			{
				if (users.TryAdd(other, ?, let list))
					*list = new .();
				(*list).Add(block);
			}
		}
		while (!work.IsEmpty)
		{
			if (!users.TryGetValue(work.PopBack(), let list))
				continue;
			for (let block in list)
			{
				if (covered.Add(block))
					work.Add(block);
			}
		}
		InlineProfile.SetEntryCount(mFunc, covered.Contains(mFunc.mFirst) ? 10000 : 0);
		for (let block in mFunc.Blocks)
		{
			let weights = scope List<uint64>();
			for (int i < block.Terminator.NumSuccessors)
				weights.Add((covered.Contains(block.Terminator.GetSuccessor(i)) || !covered.Contains(block)) ? 1 : 0);
			if (weights.Count >= 2)
				ProfData.Set(block.Terminator, weights);
		}
	}
}

/// pgo-instr-use: reads the profile of an instrumented program.
class PGOInstrumentationUsePass : ModulePass
{
	String mFile ~ delete _;
	bool mIsCS;

	public this(StringView file = "", bool isCS = false)
	{
		mFile = new .(file);
		mIsCS = isCS;
	}

	static void Fail(AnalysisManager analyses, StringView file, StringView message)
	{
		if (analyses.mUnsupported.IsEmpty)
			analyses.mUnsupported.AppendF($"{file}: {message}");
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		StringView file = mFile;
		if (PGOOptions.TryGet(analyses, "pgo-test-profile-file", let testFile))
			file = testFile;
		if (PGOOptions.TryGet(analyses, "pgo-test-profile-remapping-file", ?))
		{
			analyses.ReportUnsupported("remapping of names in instrumentation profiles");
			return .All();
		}
		let detail = scope String();
		IndexedInstrProfReader reader;
		switch (InstrProfReader.Create(file, detail))
		{
		case .Ok(let any):
			reader = any as IndexedInstrProfReader;
			if (reader == null)
			{
				delete any;
				Fail(analyses, file, InstrProfError.BadMagic.Message);
				return .All();
			}
		case .Err(let error):
			Fail(analyses, file, error.GetText(detail, .. scope .()));
			return .All();
		}
		defer delete reader;

		let kind = reader.mKind;
		if (mIsCS && !kind.HasFlag(.ContextSensitive))
			return .All();
		if (!kind.HasFlag(.IRInstrumentation))
		{
			Fail(analyses, file, "Not an IR level instrumentation profile");
			return .All();
		}
		if (kind.HasFlag(.FunctionEntryOnly))
		{
			Fail(analyses, file, "Function entry profiles are not yet supported for optimization");
			return .All();
		}

		if (PGOOptions.Is(analyses, "enable-vtable-profile-use"))
		{
			for (let global in module.mGlobals)
			{
				if (!global.Name.IsEmpty && (global.GetMetadata((.)MDKind.Type) != null))
					PGOOptions.AttachName(global, PGOOptions.GetName(analyses, global, false, .. scope .()));
			}
		}
		SetSummary(module, mIsCS ? reader.mCSSummary : reader.mSummary, mIsCS);
		analyses.RefreshProfileSummary(module);
		let plan = scope PGOModule(module, analyses, mIsCS);
		plan.CollectComdatMembers();
		let countsEntry = PGOOptions.Is(analyses, "pgo-instrument-entry", kind.HasFlag(.FunctionEntryInstrumentation));
		let countsLoopEntries = PGOOptions.Is(analyses, "pgo-instrument-loop-entries", kind.HasFlag(.LoopEntriesInstrumentation));
		let hasSingleBytes = kind.HasFlag(.SingleByteCoverage);
		let maxCount = (mIsCS ? reader.mCSSummary : reader.mSummary).mMaxFunctionCount;
		let hot = scope List<IRFunction>(), cold = scope List<IRFunction>();
		for (let func in module.mFunctions)
		{
			if (PGOInstrumentationGenPass.IsSkipped(func, analyses))
				continue;
			if (!hasSingleBytes)
				CriticalEdges.SplitIndirectBr(func, false, analyses.Get<BranchProbabilityInfo>(func), analyses.Get<BlockFrequencyInfo>(func));
			let use = scope PGOFunctionUse(plan, func, countsEntry, countsLoopEntries, hasSingleBytes);
			if (!use.FindRecord(reader))
				continue;
			use.mMaxCount = maxCount;
			use.Apply(hot, cold);
		}
		for (let func in hot)
			func.AddFnAttr(.InlineHint);
		for (let func in cold)
		{
			if (func.HasFnAttribute(.Hot))
				PGOOptions.Warn(module.mIdentifier, scope $"Function {func.Name} is annotated as a hot function but the profile is cold");
			else
				func.AddFnAttr(.Cold);
		}
		return .None();
	}

	static void SetSummary(Module module, ProfileSummary summary, bool isCS)
	{
		let context = module.mContext;
		StringView key = isCS ? "CSProfileSummary" : "ProfileSummary";
		let entry = context.GetTuple(context.GetValueMetadata(context.GetInt(context.Int32Type, 1)), context.GetMDString(key), summary.ToMetadata(context));
		let flags = module.GetOrAddNamedMetadata("llvm.module.flags");
		for (var flag in ref flags.mOperands)
		{
			if (((flag as MDNode)?.mOperands[1] as MDString)?.mString == key)
			{
				flag = entry;
				return;
			}
		}
		flags.mOperands.Add(entry);
	}
}

/// pgo-force-function-attrs: compiles cold functions for size or not at all.
class PGOForceFunctionAttrsPass : ModulePass
{
	String mKind ~ delete _;

	public this(StringView kind = "")
	{
		mKind = new .(kind);
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let kind = mKind;
		if (kind.IsEmpty || (kind == "default"))
			return .All();
		let summary = analyses.GetProfileSummary(module, true);
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration || func.HasOptNone || func.HasOptSize)
				continue;
			if (!func.HasFnAttribute(.Cold) && (!summary.HasProfileSummary || !summary.IsFunctionColdInCallGraph(func, analyses.Get<BlockFrequencyInfo>(func))))
				continue;
			switch (kind)
			{
			case "optsize": func.AddFnAttr(.OptimizeForSize);
			case "minsize": func.AddFnAttr(.MinSize);
			case "optnone":
				if (func.HasFnAttribute(.AlwaysInline))
					continue;
				func.AddFnAttr(.OptimizeNone);
				func.AddFnAttr(.NoInline);
			default:
				analyses.ReportUnsupported("this value of pgo-cold-func-opt");
				return .All();
			}
		}
		return .None();
	}
}
