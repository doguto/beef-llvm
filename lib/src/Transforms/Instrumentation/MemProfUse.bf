// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/MemProfUse.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// memprof-use: puts down on calls of operator new which stacks lead to memory that is rarely used, and on other calls where in such stacks they are.
class MemProfUsePass : ModulePass
{
	typealias CallEdge = IndexedMemProfReader.CallEdge;
	typealias LocationMap = Dictionary<LineLocation, LineLocation>;

	/// What the profile says about the calls in a stack from a position on
	struct CallSiteEntry : this(MemProfRecord.CallSite mSite, int mStart);

	class AllocationMatch
	{
		public uint64 mSize;
		public AllocationKind mKind;
		public List<int> mFrameCounts = new .() ~ delete _;
		public List<uint64> mStack = new .() ~ delete _;
	}

	String mFile ~ delete _;
	Module mModule;
	AnalysisManager mAnalyses;
	MemProfOptions mOptions;
	IndexedMemProfReader mReader;
	bool mPrintsMatches;
	uint64 mMaxColdSize;
	/// By the hashes of the full stacks
	Dictionary<uint64, AllocationMatch> mMatches;
	List<List<uint64>> mMatchedSites;
	/// Where the places in the profile are now, by the function
	Dictionary<uint64, LocationMap> mMoves;

	public this(StringView file)
	{
		mFile = new .(file);
	}

	bool Is(StringView name, bool fallback = false) => PGOOptions.Is(mAnalyses, name, fallback);

	void Fail(StringView message)
	{
		if (mAnalyses.mUnsupported.IsEmpty)
			mAnalyses.mUnsupported.AppendF($"{mFile}: {message}");
	}

	static uint64 GetStackId(uint64 func, uint32 line, uint32 column) => MemFrame(func, line, column, false).StackId;
	static uint32 GetLine(MDNode location) => FunctionSamples.GetOffset(location);

	static StringView GetName(MDNode location)
	{
		let subprogram = location.ScopeNode?.Subprogram;
		if (subprogram == null)
			return "";
		let name = subprogram.LinkageName;
		return name.IsEmpty ? subprogram.GetString("name") : name;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (module.mFunctions.IsEmpty && module.mGlobals.IsEmpty)
			return .All();
		mModule = module;
		mAnalyses = analyses;
		mOptions = scope .(analyses);
		let detail = scope String();
		InstrProfReader file;
		switch (InstrProfReader.Create(mFile, detail))
		{
		case .Ok(out file):
		case .Err(let error):
			Fail(error.GetText(detail, .. scope .()));
			return .All();
		}
		defer delete file;
		mReader = (file as IndexedInstrProfReader)?.mMemory;
		if (mReader == null)
		{
			Fail((file is IndexedInstrProfReader) ? "Not a memory profile" : InstrProfError.BadMagic.Message);
			return .All();
		}
		let isChanged = AnnotateGlobals();
		if (module.mFunctions.IsEmpty)
			return isChanged ? .None() : .All();
		mMoves = scope .();
		defer { for (let moves in mMoves.Values) delete moves; }
		if (Is("memprof-salvage-stale-profile") && !FindMoves())
			return .All();
		mMatches = scope .();
		defer { for (let match in mMatches.Values) delete match; }
		mMatchedSites = scope .();
		defer { ClearAndDeleteItems!(mMatchedSites); }
		mPrintsMatches = Is("memprof-print-match-info");
		mMaxColdSize = (mReader.mSummary != null) ? mReader.mSummary.mValues[MemProfSummary.cMaxCold] : 0;
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration)
				Annotate(func);
		}
		if (mPrintsMatches)
			PrintMatches();
		return .None();
	}

	void PrintMatches()
	{
		let stacks = scope List<uint64>();
		for (let stack in mMatches.Keys)
			stacks.Add(stack);
		stacks.Sort();
		let text = scope String();
		for (let stack in stacks)
		{
			let match = mMatches[stack];
			match.mFrameCounts.Sort();
			for (let count in match.mFrameCounts)
			{
				if ((@count.Index > 0) && (match.mFrameCounts[@count.Index - 1] == count))
					continue;
				text.AppendF($"MemProf {match.mKind.Name} context with id {stack} has total profiled size {match.mSize} is matched with {count} frames");
				if (Is("memprof-print-matched-alloc-stack"))
				{
					text.Append(" and call stack");
					for (let id in match.mStack)
						text.AppendF($" {id}");
				}
				text.Append('\n');
			}
		}
		static int Compare(List<uint64> a, List<uint64> b)
		{
			for (int i < Math.Min(a.Count, b.Count))
			{
				if (a[i] != b[i])
					return a[i] <=> b[i];
			}
			return a.Count <=> b.Count;
		}
		mMatchedSites.Sort(scope (a, b) => Compare(a, b));
		for (let site in mMatchedSites)
		{
			if ((@site.Index > 0) && (Compare(mMatchedSites[@site.Index - 1], site) == 0))
				continue;
			text.Append("MemProf callsite match for inline call stack");
			for (let id in site)
				text.AppendF($" {id}");
			text.Append('\n');
		}
		Console.Error.Write(text);
	}

	/// Variables go into different sections by how often the program uses them.
	bool AnnotateGlobals()
	{
		if (!Is("memprof-annotate-static-data-prefix") || mModule.mGlobals.IsEmpty)
			return false;
		let accesses = mReader.mAccesses;
		let context = mModule.mContext;
		// 2 stands for a warning if modules differ.
		mModule.GetOrAddNamedMetadata("llvm.module.flags").mOperands.Add(context.GetTuple(context.GetValueMetadata(context.GetInt(context.Int32Type, 2)),
			context.GetMDString("EnableDataAccessProf"), context.GetValueMetadata(context.GetInt(context.Int32Type, (accesses != null) ? 1 : 0))));
		if (accesses == null)
		{
			PGOOptions.Warn(mFile, "Data access profiles not found in memprof. Ignore -memprof-annotate-static-data-prefix.");
			return false;
		}
		bool isChanged = false;
		for (let global in mModule.mGlobals)
		{
			if (!StaticDataProfile.CanAnnotate(global) || global.Name.StartsWith(".str"))
				continue;
			StringView prefix = "";
			if ((let record = accesses.Find(global.Name)) && (record.mCount > 0))
				prefix = "hot";
			else if (accesses.mColdSymbols.Contains(global.Name))
				prefix = "unlikely";
			if (prefix.IsEmpty)
				continue;
			global.SetMetadata((.)MDKind.SectionPrefix, context.GetTuple(context.GetMDString("section_prefix"), context.GetMDString(prefix)));
			isChanged = true;
		}
		return isChanged;
	}

	/// Whether the function has a variant with a hint about the memory
	bool IsAllocation(IRFunction callee, IRFunction caller)
	{
		if (callee == null)
			return false;
		if (!mAnalyses.Get<TargetLibraryInfo>(caller).GetLibFunc(callee, let func))
			return false;
		switch (func)
		{
		case .Znwm, .ZnwmRKSt9nothrowT, .ZnwmSt11alignValT, .ZnwmSt11alignValTRKSt9nothrowT, .Znam, .ZnamRKSt9nothrowT, .ZnamSt11alignValT,
			.ZnamSt11alignValTRKSt9nothrowT, .SizeReturningNew, .SizeReturningNewAligned:
			return true;
		case .Znwm12HotColdT, .ZnwmRKSt9nothrowT12HotColdT, .ZnwmSt11alignValT12HotColdT, .ZnwmSt11alignValTRKSt9nothrowT12HotColdT, .Znam12HotColdT,
			.ZnamRKSt9nothrowT12HotColdT, .ZnamSt11alignValT12HotColdT, .ZnamSt11alignValTRKSt9nothrowT12HotColdT, .SizeReturningNewHotCold,
			.SizeReturningNewAlignedHotCold:
			return Is("memprof-match-hot-cold-new");
		default: return false;
		}
	}

	// Places that moved since the profile was made

	/// The calls in the module that the profile could have, by the function. The lists belong to the caller.
	void GetCalls(Dictionary<uint64, List<CallEdge>> profile, Dictionary<uint64, List<CallEdge>> result)
	{
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let called = (inst as CallBase)?.CalledFunction;
					if ((called == null) || called.IsIntrinsic)
						continue;
					var callee = called.Name;
					var isAllocation = IsAllocation(called, func);
					bool isInnermost = true;
					for (MDNode location = inst.DebugLoc; location != null; location = location.GetNode("inlinedAt"))
					{
						let caller = GetName(location);
						uint64 calleeId = MemProfRecord.GetGUID(callee);
						if (isAllocation)
						{
							// Frames between the allocation and the first function in the profile are missing there.
							if (isInnermost || !profile.ContainsKey(calleeId))
								calleeId = 0;
							else
								isAllocation = false;
						}
						if (result.TryAdd(MemProfRecord.GetGUID(caller), ?, let calls))
							*calls = new .();
						(*calls).Add((.(GetLine(location), (.)location.GetUInt("column")), calleeId));
						callee = caller;
						isInnermost = false;
					}
				}
			}
		}
		for (let calls in result.Values)
			IndexedMemProfReader.SortUnique(calls);
	}

	/// Compares the order of the calls in the profile with that in the module.
	bool FindMoves()
	{
		let profile = scope Dictionary<uint64, List<CallEdge>>(), code = scope Dictionary<uint64, List<CallEdge>>();
		defer
		{
			for (let calls in profile.Values)
				delete calls;
			for (let calls in code.Values)
				delete calls;
		}
		let error = mReader.GetCalls(profile);
		if (error != .Success)
		{
			Fail(error.Message);
			return false;
		}
		GetCalls(profile, code);
		for (let item in code)
		{
			if (!profile.TryGetValue(item.key, let old))
				continue;
			let calls = item.value;
			let moves = new LocationMap();
			LongestCommonSequence.Find(old.Count, calls.Count, scope (a, b) => old[a].callee == calls[b].callee,
				scope (a, b) => { moves.TryAdd(old[a].place, calls[b].place); });
			mMoves[item.key] = moves;
		}
		return true;
	}

	void Move(List<MemFrame> stack)
	{
		for (var frame in ref stack)
		{
			if (mMoves.TryGetValue(frame.mFunction, let moves) && moves.TryGetValue(.(frame.mLine, frame.mColumn), let place))
			{
				frame.mLine = place.mLine;
				frame.mColumn = place.mDiscriminator;
			}
		}
	}

	// Functions

	MemProfRecord GetRecord(IRFunction func, uint64 id)
	{
		let detail = scope String();
		switch (mReader.GetRecord(id, detail))
		{
		case .Ok(let record): return record;
		case .Err(let error):
			bool isSilent = false;
			if (error == .UnknownFunction)
				isSilent = !Is("pgo-warn-missing-function");
			else if (error == .HashMismatch)
			{
				isSilent = Is("no-pgo-warn-mismatch") || (Is("no-pgo-warn-mismatch-comdat-weak", true) &&
					((func.mComdat != null) || (func.mLinkage == .AvailableExternally)));
			}
			if (!isSilent)
				PGOOptions.Warn(mModule.mIdentifier, scope $"{error.GetText(detail, .. scope .())} {func.Name} Hash = {id}");
			return null;
		}
	}

	void Annotate(IRFunction func)
	{
		let id = InstrProfFormat.Hash(func.Name);
		if (Is("memprof-print-function-guids"))
			Console.Error.WriteLine($"MemProf: Function GUID {id} is {func.Name}");
		let record = GetRecord(func, id);
		if (record == null)
			return;
		defer delete record;
		for (let allocation in record.mAllocations)
			Move(allocation.mStack);
		for (let site in record.mCallSites)
			Move(site.mStack);

		// Inlined calls are in the stacks of the profile as well, so every place that belongs to the function can be that of a call.
		bool hasColumns = false;
		let allocations = scope Dictionary<uint64, List<MemProfRecord.Allocation>>();
		let sites = scope Dictionary<uint64, List<CallSiteEntry>>();
		defer
		{
			for (let list in allocations.Values)
				delete list;
			for (let list in sites.Values)
				delete list;
		}
		for (let allocation in record.mAllocations)
		{
			if (allocation.mStack.IsEmpty)
				continue;
			let frame = allocation.mStack[0];
			if (allocations.TryAdd(frame.StackId, ?, let list))
				*list = new .();
			(*list).Add(allocation);
			hasColumns |= frame.mColumn != 0;
		}
		for (let site in record.mCallSites)
		{
			for (let frame in site.mStack)
			{
				if (sites.TryAdd(frame.StackId, ?, let list))
					*list = new .();
				(*list).Add(.(site, @frame.Index));
				hasColumns |= frame.mColumn != 0;
				if (frame.mFunction == id)
					break;
			}
		}

		let stack = scope List<uint64>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				let callee = call.CalledFunction;
				if ((callee != null) && callee.IsIntrinsic)
					continue;
				stack.Clear();
				List<MemProfRecord.Allocation> matchingAllocations = null;
				List<CallSiteEntry> matchingSites = null;
				for (MDNode location = inst.DebugLoc; location != null; location = location.GetNode("inlinedAt"))
				{
					let stackId = GetStackId(InstrProfFormat.Hash(GetName(location)), GetLine(location), hasColumns ? (.)location.GetUInt("column") : 0);
					if (stack.IsEmpty)
					{
						allocations.TryGetValue(stackId, out matchingAllocations);
						sites.TryGetValue(stackId, out matchingSites);
						if ((matchingAllocations == null) && (matchingSites == null))
							continue;
					}
					stack.Add(stackId);
				}
				if ((matchingAllocations != null) && IsAllocation(callee, func))
					AnnotateAllocation(call, stack, matchingAllocations);
				else if (matchingSites != null)
					AnnotateCallSite(call, callee, stack, matchingSites);
			}
		}
	}

	static bool StartsWith(Span<MemFrame> frames, List<uint64> stack)
	{
		if (frames.Length < stack.Count)
			return false;
		for (let id in stack)
		{
			if (frames[@id.Index].StackId != id)
				return false;
		}
		return true;
	}

	void SetCallSite(CallBase call, List<uint64> stack) =>
		call.SetMetadata((.)MDKind.CallSite, CallStackTree.CreateStack(mModule.mContext, stack));

	void AnnotateAllocation(CallBase call, List<uint64> stack, List<MemProfRecord.Allocation> allocations)
	{
		// Inlining can lead to several records for a stack. The one with the larger size counts.
		let unique = scope Dictionary<uint64, MemProfRecord.Allocation>();
		for (let allocation in allocations)
		{
			if (unique.TryAdd(allocation.FullStackId, ?, let known))
			{
				*known = allocation;
				continue;
			}
			let oldSize = (*known).mInfo[MemInfo.cTotalSize], size = allocation.mInfo[MemInfo.cTotalSize];
			if ((oldSize < size) || ((oldSize == size) && (mOptions.mLimits.GetKind(allocation.mInfo) == .NotCold)))
				*known = allocation;
		}
		let tree = scope CallStackTree(mModule.mContext, mOptions, mMaxColdSize);
		uint64 total = 0, cold = 0;
		let ids = scope List<uint64>();
		for (let item in unique)
		{
			let allocation = item.value;
			if (!StartsWith(allocation.mStack, stack))
				continue;
			ids.Clear();
			for (let frame in allocation.mStack)
				ids.Add(frame.StackId);
			let kind = mOptions.mLimits.GetKind(allocation.mInfo);
			let size = allocation.mInfo[MemInfo.cTotalSize];
			tree.Add(kind, ids, item.key, size);
			total += size;
			if (kind == .Cold)
				cold += size;
			if (!mPrintsMatches)
				continue;
			if (mMatches.TryAdd(item.key, ?, let match))
			{
				*match = new .() { mSize = size, mKind = kind };
				(*match).mStack.AddRange(ids);
			}
			(*match).mFrameCounts.Add(stack.Count);
		}
		if ((cold < total) && (mOptions.mMatchingThreshold < 100) && (cold * 100 >= mOptions.mMatchingThreshold * total))
			tree.SetKind(call, .Cold, "dominant");
		else if (!tree.IsEmpty && tree.Attach(call))
			SetCallSite(call, stack);
	}

	void AnnotateCallSite(CallBase call, IRFunction callee, List<uint64> stack, List<CallSiteEntry> entries)
	{
		let callees = scope List<uint64>();
		let known = scope HashSet<uint64>();
		void AddCallee(uint64 id)
		{
			if (known.Add(id))
				callees.Add(id);
		}
		bool isFirst = true;
		for (let entry in entries)
		{
			let frames = entry.mSite.mStack;
			if (!StartsWith(Span<MemFrame>(frames.Ptr + entry.mStart, frames.Count - entry.mStart), stack))
				continue;
			if (isFirst)
			{
				SetCallSite(call, stack);
				if (mPrintsMatches)
					mMatchedSites.Add(new List<uint64>()..AddRange(stack));
				if (callee != null)
					return;
				isFirst = false;
			}
			if (entry.mStart > 0)
				AddCallee(frames[entry.mStart - 1].mFunction);
			else
			{
				for (let id in entry.mSite.mCallees)
					AddCallee(id);
			}
		}
		if (!callees.IsEmpty && Is("memprof-attach-calleeguids", true))
			AddCallees(call, callees);
	}

	/// Adds functions to the profile of the values of an indirect call.
	static void AddCallees(CallBase call, List<uint64> callees)
	{
		uint64 total = 0;
		let entries = scope List<ValueProfile.Entry>();
		if (call.GetMetadata((.)MDKind.Prof) != null)
			ValueProfile.Get(call, .IndirectCallTarget, int32.MaxValue, ref total, entries);
		let known = scope HashSet<uint64>();
		for (let entry in entries)
			known.Add(entry.mValue);
		let count = entries.Count;
		for (let callee in callees)
		{
			if (!known.Add(callee))
				continue;
			entries.Add(.(callee, 1));
			total++;
		}
		if (entries.Count == count)
			return;
		call.SetMetadata((.)MDKind.Prof, null);
		ValueProfile.Set(call, entries, total, .IndirectCallTarget, entries.Count);
	}
}
