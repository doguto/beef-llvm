// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemoryProfileInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Instrumentation;

namespace BeefLLVM.Transforms.Utils;

/// What the command line says about profiles of allocations
class MemProfOptions
{
	public static readonly String[?] cOptions = .("memprof-lifetime-access-density-cold-threshold", "memprof-ave-lifetime-cold-threshold",
		"memprof-min-ave-lifetime-access-density-hot-threshold", "memprof-use-hot-hints", "memprof-report-hinted-sizes",
		"memprof-keep-all-not-cold-contexts", "memprof-cloning-cold-threshold", "memprof-callsite-cold-threshold", "memprof-min-percent-max-cold-size",
		"memprof-ambiguous-attributes", "memprof-match-hot-cold-new", "memprof-print-match-info", "memprof-print-matched-alloc-stack",
		"memprof-print-function-guids", "memprof-salvage-stale-profile", "memprof-attach-calleeguids", "memprof-matching-cold-threshold",
		"memprof-annotate-static-data-prefix");

	public HotColdLimits mLimits = .();
	/// Percentages of cold bytes that are enough to count as cold. 100 turns the rules off.
	public uint64 mCloningThreshold = 100, mCallSiteThreshold = 100, mLargeThreshold = 100, mMatchingThreshold = 100;
	public bool mReportsSizes, mKeepsAll, mMarksAmbiguous = true;

	public this()
	{
	}

	public this(AnalysisManager analyses)
	{
		if (PGOOptions.TryGet(analyses, "memprof-lifetime-access-density-cold-threshold", let density))
			mLimits.mMaxColdDensity = float.Parse(density).GetValueOrDefault();
		mLimits.mMinColdLifetime = (.)PGOOptions.Number(analyses, "memprof-ave-lifetime-cold-threshold", 200);
		mLimits.mMinHotDensity = (.)PGOOptions.Number(analyses, "memprof-min-ave-lifetime-access-density-hot-threshold", 1000);
		mLimits.mUsesHot = PGOOptions.Is(analyses, "memprof-use-hot-hints");
		mCloningThreshold = PGOOptions.Number(analyses, "memprof-cloning-cold-threshold", 100);
		mCallSiteThreshold = PGOOptions.Number(analyses, "memprof-callsite-cold-threshold", 100);
		mLargeThreshold = PGOOptions.Number(analyses, "memprof-min-percent-max-cold-size", 100);
		mMatchingThreshold = PGOOptions.Number(analyses, "memprof-matching-cold-threshold", 100);
		mReportsSizes = PGOOptions.Is(analyses, "memprof-report-hinted-sizes");
		mKeepsAll = PGOOptions.Is(analyses, "memprof-keep-all-not-cold-contexts");
		mMarksAmbiguous = PGOOptions.Is(analyses, "memprof-ambiguous-attributes", true);
	}

	/// Whether metadata have the sizes of all contexts
	public bool WritesSizes => mReportsSizes || (mCloningThreshold < 100);
	public bool NeedsSizes => WritesSizes || (mLargeThreshold < 100) || (mCallSiteThreshold < 100);
}

/// The stacks that lead to an allocation as a tree, with the kind of the memory that comes from each
class CallStackTree
{
	struct ContextSize : this(uint64 mStack, uint64 mSize, AllocationKind mKind);

	class Node
	{
		public uint8 mKinds;
		public List<ContextSize> mSizes = new .() ~ delete _;
		public SortedMap<uint64, Node> mCallers = new .() ~ delete _;

		public this(AllocationKind kind) { mKinds = (.)kind; }

		public ~this()
		{
			for (let caller in mCallers)
				delete caller.value;
		}

		public bool IsSingle => (mKinds & (mKinds - 1)) == 0;

		public void CollectSizes(List<ContextSize> result)
		{
			result.AddRange(mSizes);
			for (let caller in mCallers)
				caller.value.CollectSizes(result);
		}

		/// Hot memory does not matter where its stacks are not the only ones.
		public void RemoveHot()
		{
			if ((mKinds & (uint8)AllocationKind.Hot) != 0)
				mKinds = (mKinds & ~(uint8)AllocationKind.Hot) | (uint8)AllocationKind.NotCold;
			for (let caller in mCallers)
				caller.value.RemoveHot();
		}
	}

	struct ByteCount
	{
		public uint64 mTotal, mCold;
	}

	MemProfOptions mOptions;
	Context mContext;
	Node mRoot ~ delete _;
	uint64 mRootId;
	uint64 mMaxColdSize;
	bool mIsFromMetadata;

	public this(Context context, MemProfOptions options, uint64 maxColdSize = 0)
	{
		mContext = context;
		mOptions = options;
		mMaxColdSize = maxColdSize;
	}

	public bool IsEmpty => mRoot == null;

	Node AddNodes(AllocationKind kind, Span<uint64> ids)
	{
		Node node = null;
		for (let id in ids)
		{
			if (node == null)
			{
				if (mRoot == null)
				{
					mRoot = new .(kind);
					mRootId = id;
				}
				node = mRoot;
			}
			else
			{
				if (node.mCallers.TryAdd(id, let caller))
					*caller = new .(kind);
				node = *caller;
			}
			node.mKinds |= (uint8)kind;
		}
		return node;
	}

	/// The size only counts if the options need it.
	public void Add(AllocationKind kind, Span<uint64> ids, uint64 fullStack, uint64 size)
	{
		let node = AddNodes(kind, ids);
		if (mOptions.NeedsSizes)
			node.mSizes.Add(.(fullStack, size, kind));
	}

	static uint64 GetNumber(Metadata node) => MDConst.Extract(node).ZExtValue;

	/// Adds a stack from metadata.
	public void Add(MDNode entry)
	{
		mIsFromMetadata = true;
		let ids = scope List<uint64>();
		for (let id in ((MDNode)entry.mOperands[0]).mOperands)
			ids.Add(GetNumber(id));
		let kind = GetKind(entry);
		let node = AddNodes(kind, ids);
		for (int i = 2; i < entry.mOperands.Count; i++)
		{
			let size = (MDNode)entry.mOperands[i];
			node.mSizes.Add(.(GetNumber(size.mOperands[0]), GetNumber(size.mOperands[1]), kind));
		}
	}

	public static AllocationKind GetKind(MDNode entry)
	{
		let text = ((MDString)entry.mOperands[1]).mString;
		return (text == "cold") ? .Cold : (text == "hot") ? .Hot : .NotCold;
	}

	public static MDNode CreateStack(Context context, Span<uint64> ids)
	{
		let operands = scope List<Metadata>();
		for (let id in ids)
			operands.Add(context.GetValueMetadata(context.GetInt(context.Int64Type, id)));
		return context.GetTuple(params operands);
	}

	MDNode CreateEntry(List<uint64> stack, AllocationKind kind, Node node, ref ByteCount bytes)
	{
		let operands = scope List<Metadata>() { CreateStack(mContext, stack), mContext.GetMDString(kind.Name) };
		let sizes = scope List<ContextSize>();
		node.CollectSizes(sizes);
		for (let size in sizes)
		{
			bytes.mTotal += size.mSize;
			bool isLarge = false;
			if (kind == .Cold)
			{
				bytes.mCold += size.mSize;
				isLarge = mIsFromMetadata || ((mMaxColdSize > 0) && (mOptions.mLargeThreshold < 100) &&
					(size.mSize * 100 >= mMaxColdSize * mOptions.mLargeThreshold));
			}
			if (mOptions.WritesSizes || isLarge)
				operands.Add(CreateStack(mContext, uint64[?](size.mStack, size.mSize)));
		}
		return mContext.GetTuple(params operands);
	}

	static void Report(StringView tag, uint64 stack, StringView extra, uint64 size) =>
		Console.Error.WriteLine($"MemProf hinting: Total size for {tag} non-cold full allocation context hash {stack}{extra}: {size}");

	static void ReportRemoved(MDNode entry, StringView tag, StringView extra)
	{
		for (int i = 2; i < entry.mOperands.Count; i++)
		{
			let size = (MDNode)entry.mOperands[i];
			Report(tag, GetNumber(size.mOperands[0]), extra, GetNumber(size.mOperands[1]));
		}
	}

	/// Keeps what is needed to separate the cold stacks from the others.
	void Filter(List<MDNode> found, List<MDNode> kept, int callerLength, ByteCount bytes)
	{
		let isMostlyCold = !mIsFromMetadata && (mOptions.mCallSiteThreshold < 100) && (bytes.mCold > 0) &&
			(bytes.mCold * 100 >= mOptions.mCallSiteThreshold * bytes.mTotal);
		if (mOptions.mKeepsAll && !isMostlyCold)
		{
			kept.AddRange(found);
			return;
		}
		if (isMostlyCold)
		{
			for (let entry in found)
			{
				if (GetKind(entry) == .Cold)
					kept.Add(entry);
				else if (mOptions.mReportsSizes)
				{
					let percent = scope String();
					let stream = scope BeefLLVM.Support.OutStream(percent);
					stream.Fixed((float)(bytes.mCold * 100.0 / bytes.mTotal), 2);
					stream.Flush();
					ReportRemoved(entry, "discarded", scope $" for {percent}% cold bytes");
				}
			}
			return;
		}
		// Of those that are not cold, longer ones stay because a split further out needs them, and otherwise the first one.
		bool isOneNeeded = true;
		for (let entry in found)
			isOneNeeded &= (GetKind(entry) == .Cold) || (((MDNode)entry.mOperands[0]).mOperands.Count <= callerLength);
		for (let entry in found)
		{
			if ((GetKind(entry) == .Cold) || (((MDNode)entry.mOperands[0]).mOperands.Count > callerLength))
				kept.Add(entry);
			else if (isOneNeeded)
			{
				isOneNeeded = false;
				kept.Add(entry);
			}
			else if (mOptions.mReportsSizes)
				ReportRemoved(entry, "pruned", "");
		}
	}

	/// Returns false if the stacks cannot be told apart here, so that a caller's caller has to make the entry.
	bool CreateEntries(Node node, List<uint64> stack, List<MDNode> result, bool calleeIsAmbiguous, ref ByteCount bytes)
	{
		if (node.IsSingle)
		{
			result.Add(CreateEntry(stack, (.)node.mKinds, node, ref bytes));
			return true;
		}
		if (!node.mCallers.IsEmpty)
		{
			let isAmbiguous = node.mCallers.Count > 1;
			bool areAllDone = true;
			let found = scope List<MDNode>();
			ByteCount callerBytes = .();
			for (let caller in node.mCallers)
			{
				stack.Add(caller.key);
				areAllDone &= CreateEntries(caller.value, stack, found, isAmbiguous, ref callerBytes);
				stack.PopBack();
			}
			Filter(found, result, stack.Count + 1, callerBytes);
			bytes.mTotal += callerBytes.mTotal;
			bytes.mCold += callerBytes.mCold;
			if (areAllDone)
				return true;
		}
		if (!calleeIsAmbiguous)
			return false;
		result.Add(CreateEntry(stack, .NotCold, node, ref bytes));
		return true;
	}

	/// Says with an attribute that all memory from a call is of one kind.
	public void SetKind(CallBase call, AllocationKind kind, StringView description)
	{
		call.RemoveFnAttr((StringView)"memprof");
		call.AddFnAttr("memprof", kind.Name);
		if (!mOptions.mReportsSizes)
			return;
		let sizes = scope List<ContextSize>();
		mRoot.CollectSizes(sizes);
		for (let size in sizes)
		{
			if (size.mKind != kind)
				Report("ignored", size.mStack, "", size.mSize);
			else
			{
				Console.Error.WriteLine($"MemProf hinting: Total size for full allocation context hash {size.mStack} and {description} alloc type {kind.Name}: {size.mSize}");
			}
		}
	}

	/// Adds what the stacks say to an allocation. Returns false if an attribute was enough.
	public bool Attach(CallBase call)
	{
		if (!mRoot.IsSingle && ((mRoot.mKinds & (uint8)AllocationKind.Hot) != 0))
			mRoot.RemoveHot();
		if (mRoot.IsSingle)
		{
			SetKind(call, (.)mRoot.mKinds, "single");
			return false;
		}
		let stack = scope List<uint64>() { mRootId };
		let entries = scope List<MDNode>();
		ByteCount bytes = .();
		if (!CreateEntries(mRoot, stack, entries, false, ref bytes))
		{
			SetKind(call, .NotCold, "indistinguishable");
			return false;
		}
		let operands = scope List<Metadata>();
		for (let entry in entries)
			operands.Add(entry);
		call.SetMetadata((.)MDKind.MemProf, mContext.GetTuple(params operands));
		if (mOptions.mMarksAmbiguous && !call.HasFnAttr("memprof"))
			call.AddFnAttr("memprof", "ambiguous");
		return true;
	}
}
