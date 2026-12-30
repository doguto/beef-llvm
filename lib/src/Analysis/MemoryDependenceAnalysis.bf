// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemoryDependenceAnalysis.cpp and llvm/include/llvm/Analysis/MemoryDependenceAnalysis.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// What a memory access depends on within a block, or that this is found elsewhere.
struct MemDepResult
{
	public enum Kind : uint8
	{
		/// Not known yet. If there is an instruction, the search can start in front of it.
		case Dirty;
		/// The instruction may change the memory, in an unknown way.
		case Clobber;
		/// The instruction defines the memory: it stores or loads the same address, or allocates it.
		case Def;
		/// Nothing in the block, so the predecessors have to be looked at.
		case NonLocal;
		/// Nothing up to the start of the function.
		case NonFuncLocal;
		/// The search was given up.
		case Unknown;
	}

	public Kind mKind;
	public Instruction mInst;

	public this(Kind kind, Instruction inst = null)
	{
		mKind = kind;
		mInst = inst;
	}

	public bool IsClobber => mKind == .Clobber;
	public bool IsDef => mKind == .Def;
	/// There is an instruction in the block.
	public bool IsLocal => IsClobber || IsDef;
	public bool IsNonLocal => mKind == .NonLocal;
	public bool IsNonFuncLocal => mKind == .NonFuncLocal;
	public bool IsDirty => mKind == .Dirty;
}

/// Finds the instructions that a load, store or call depends on, and caches them.
class MemoryDependence : IAnalysis<MemoryDependence>
{
	/// The dependence in some block.
	public struct BlockResult
	{
		public BasicBlock mBlock;
		public MemDepResult mResult;
		/// What the pointer is in this block, or null if it cannot be computed there.
		public Value mAddress;

		public this(BasicBlock block, MemDepResult result, Value address = null)
		{
			mBlock = block;
			mResult = result;
			mAddress = address;
		}
	}

	/// Results by block.
	class BlockCache
	{
		public List<BlockResult> mEntries = new .() ~ delete _;
		Dictionary<BasicBlock, int> mIndices = new .() ~ delete _;

		public BlockResult* Find(BasicBlock block) => mIndices.TryGetValue(block, let index) ? &mEntries[index] : null;

		public void Set(BasicBlock block, MemDepResult result)
		{
			if (let entry = Find(block))
			{
				entry.mResult = result;
				return;
			}
			mIndices[block] = mEntries.Count;
			mEntries.Add(.(block, result));
		}

		public void Clear()
		{
			mEntries.Clear();
			mIndices.Clear();
		}
	}

	struct PointerQuery : IHashable
	{
		public Value mPointer;
		public bool mIsLoad;

		public this(Value pointer, bool isLoad)
		{
			mPointer = pointer;
			mIsLoad = isLoad;
		}

		public static bool operator==(Self a, Self b) => (a.mPointer == b.mPointer) && (a.mIsLoad == b.mIsLoad);
		public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mPointer) >> 3) + (mIsLoad ? 1 : 0);
	}

	/// All that is known about the memory at a pointer.
	class PointerInfo
	{
		/// Where the last query started, if the cache holds the complete answer to it.
		public BasicBlock mStart;
		public bool mSkipFirst;
		public LocationSize mSize;
		public AAMDNodes mTags;
		public BlockCache mBlocks = new .() ~ delete _;
	}

	class CallInfo
	{
		public BlockCache mBlocks = new .() ~ delete _;
		public bool mHasDirty;
	}

	/// Finds the cache entries that refer to an instruction.
	class ReverseMap<T> where T : IHashable
	{
		Dictionary<Instruction, HashSet<T>> mMap = new .() ~ DeleteDictionaryAndValues!(_);

		public void Add(Instruction inst, T key)
		{
			if (!mMap.TryGetValue(inst, var keys))
			{
				keys = new .();
				mMap[inst] = keys;
			}
			keys.Add(key);
		}

		public void Remove(Instruction inst, T key)
		{
			if (!mMap.TryGetValue(inst, let keys))
				return;
			keys.Remove(key);
			if (keys.IsEmpty)
			{
				mMap.Remove(inst);
				delete keys;
			}
		}

		/// The caller takes over the result, which may be null.
		public HashSet<T> Take(Instruction inst) => (mMap.GetAndRemove(inst) case .Ok(let pair)) ? pair.value : null;
	}

	const int cBlockLimit = 200;
	const int cCacheLimit = 10000;
	const int cResultLimit = 100;

	readonly AAResults mAA;
	readonly AssumptionCache mAssumptions;
	readonly TargetLibraryInfo mLibrary;
	readonly DominatorTree mTree;
	readonly EarliestEscapeAnalysis mEscapes ~ delete _;
	/// How many instructions of a block to look at.
	readonly int mScanLimit;

	Dictionary<Instruction, MemDepResult> mLocal = new .() ~ delete _;
	ReverseMap<Instruction> mReverseLocal = new .() ~ delete _;
	Dictionary<PointerQuery, PointerInfo> mPointers = new .() ~ DeleteDictionaryAndValues!(_);
	ReverseMap<PointerQuery> mReversePointers = new .() ~ delete _;
	Dictionary<Instruction, CallInfo> mCalls = new .() ~ DeleteDictionaryAndValues!(_);
	ReverseMap<Instruction> mReverseCalls = new .() ~ delete _;
	/// Definitions found in other blocks through !invariant.group.
	Dictionary<Value, BlockResult> mGroupDefs = new .() ~ delete _;
	ReverseMap<Value> mReverseGroupDefs = new .() ~ delete _;
	/// How far a load is behind a load that partially covers it. Of the last local query.
	Dictionary<Instruction, int32> mClobberOffsets = new .() ~ delete _;
	Dictionary<BasicBlock, List<BasicBlock>> mPreds = new .() ~ DeleteDictionaryAndValues!(_);

	public static MemoryDependence Run(IRFunction func, AnalysisManager analyses) => new .(analyses.Get<AAResults>(func),
		analyses.Get<AssumptionCache>(func), analyses.Get<TargetLibraryInfo>(func), analyses.Get<DominatorTree>(func),
		analyses.GetOption("memdep-block-scan-limit", 100));
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public this(AAResults aa, AssumptionCache assumptions, TargetLibraryInfo library, DominatorTree tree, int scanLimit = 100)
	{
		mAA = aa;
		mAssumptions = assumptions;
		mLibrary = library;
		mTree = tree;
		mEscapes = new .(tree);
		mScanLimit = scanLimit;
	}

	List<BasicBlock> GetPreds(BasicBlock block)
	{
		if (!mPreds.TryGetValue(block, var preds))
		{
			preds = block.GetPredecessors(.. new .());
			mPreds[block] = preds;
		}
		return preds;
	}

	/// What an instruction does to memory, and where if that is a single location.
	ModRefInfo GetLocation(Instruction inst, out MemoryLocation location)
	{
		location = .Unknown;
		switch (inst.mOpcode)
		{
		case .Load, .Store:
			let access = (MemoryInst)inst;
			if (!access.IsUnordered && (access.IsVolatile || (access.mOrdering != .Monotonic)))
				return .ModRef;
			location = .Get(inst);
			if (!access.IsUnordered)
				return .ModRef;
			return (inst.mOpcode == .Load) ? .Ref : .Mod;
		case .VAArg:
			location = .Get(inst);
			return .ModRef;
		default:
		}
		if (let call = inst as CallBase)
		{
			if (let freed = MemoryBuiltins.GetFreedOperand(call, mLibrary))
			{
				location = .GetAfter(freed);
				return .Mod;
			}
			switch (call.IntrinsicID)
			{
			case .LifetimeStart, .LifetimeEnd:
				location = .GetForArgument(call, 0, mLibrary);
				return .Mod;
			case .InvariantStart:
				location = .GetForArgument(call, 1, mLibrary);
				return .Mod;
			case .InvariantEnd:
				location = .GetForArgument(call, 2, mLibrary);
				return .Mod;
			case .MaskedLoad:
				location = .GetForArgument(call, 0, mLibrary);
				return .Ref;
			case .MaskedStore:
				location = .GetForArgument(call, 1, mLibrary);
				return .Mod;
			default:
			}
		}
		if (inst.MayWriteMemory)
			return .ModRef;
		return inst.MayReadMemory ? .Ref : .NoModRef;
	}

	/// Nothing in the block matters.
	static MemDepResult GetTransparent(BasicBlock block) => .(block.IsEntry ? .NonFuncLocal : .NonLocal);

	/// Searches a block backwards from an instruction, which is not looked at itself, or from the end if it is null.
	MemDepResult ScanForCall(CallBase call, bool isReadOnly, Instruction scanStart, BasicBlock block)
	{
		int limit = mScanLimit;
		for (var inst = (scanStart != null) ? scanStart.mPrev : block.mLast; inst != null; inst = inst.mPrev)
		{
			if (--limit == 0)
				return .(.Unknown);
			let effect = GetLocation(inst, let location);
			if (location.mPtr != null)
			{
				if (!mAA.GetModRefInfo(call, location).IsNone)
					return .(.Clobber, inst);
				continue;
			}
			if (let other = inst as CallBase)
			{
				if (!mAA.GetModRefInfo(call, other).IsNone)
					return .(.Clobber, inst);
				// The same call without anything in between gives the same result.
				if (isReadOnly && !effect.IsMod && call.IsIdenticalToWhenDefined(other))
					return .(.Def, inst);
				continue;
			}
			if (!effect.IsNone)
				return .(.Clobber, inst);
		}
		return GetTransparent(block);
	}

	/// The closest access to the same pointer with !invariant.group that dominates the load.
	MemDepResult FindInvariantGroup(MemoryInst load, BasicBlock block)
	{
		if (load.GetMetadata((.)MDKind.InvariantGroup) == null)
			return .(.Unknown);
		let pointer = load.Pointer.StripPointerCasts();
		// The use lists of globals span functions.
		if (pointer is GlobalValue)
			return .(.Unknown);
		Instruction closest = null;
		for (let use in pointer.Uses)
		{
			let user = use.mUser as MemoryInst;
			if ((user == null) || (user == load) || !mTree.Dominates(user, load) || (user.GetMetadata((.)MDKind.InvariantGroup) == null))
				continue;
			if ((user.mOpcode != .Load) && ((user.mOpcode != .Store) || (user.Pointer != pointer)))
				continue;
			if ((closest == null) || mTree.Dominates(closest, user))
				closest = user;
		}
		if (closest == null)
			return .(.Unknown);
		if (closest.mParent == block)
			return .(.Def, closest);
		if (mGroupDefs.TryAdd(load, .(closest.mParent, .(.Def, closest))))
			mReverseGroupDefs.Add(closest, load);
		return .(.NonLocal);
	}

	/// A store that writes back what the block loaded from the location does not change it.
	static bool CanSkipStore(MemoryInst store, MemoryLocation location, uint64 align, AAQuery query, int limit)
	{
		if (!location.mSize.HasValue || !(MemoryLocation.Get(store).mSize == location.mSize) || location.mSize.IsScalable)
			return false;
		// If the two are not the same but overlap, they do so in bytes with other values. Alignment excludes that.
		if (Math.Min(align, store.mAlign) < location.mSize.Value)
			return false;
		let load = store.GetOperand(0) as Instruction;
		if ((load == null) || (load.mOpcode != .Load) || (load.mParent != store.mParent))
			return false;
		if (query.Alias(.Get(load), location) != .MustAlias)
			return false;
		int count = 0;
		for (Instruction inst = load; inst != store; inst = inst.mNext)
		{
			if ((++count > limit) || query.GetModRefInfo(inst, location).IsMod)
				return false;
		}
		return true;
	}

	/// Volatile, stronger ordered than given, or an access of another kind.
	static bool IsComplexForReordering(Instruction inst, AtomicOrdering ordering)
	{
		if (inst.IsVolatile)
			return true;
		if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
			return ((MemoryInst)inst).mOrdering > ordering;
		return inst.MayReadOrWriteMemory;
	}

	MemDepResult ScanForPointer(MemoryLocation location, bool isLoad, Instruction scanStart, BasicBlock block, Instruction queried, AAQuery query)
	{
		let load = ((queried != null) && (queried.mOpcode == .Load)) ? (MemoryInst)queried : null;
		var groupResult = MemDepResult(.Unknown);
		if (load != null)
		{
			groupResult = FindInvariantGroup(load, block);
			if (groupResult.IsDef)
				return groupResult;
		}
		let result = ScanForPointer(location, isLoad, scanStart, block, queried, load, query);
		// The definition in another block is better than a clobber here, as invariant.group makes clobbers irrelevant.
		return (!result.IsDef && groupResult.IsNonLocal) ? groupResult : result;
	}

	MemDepResult ScanForPointer(MemoryLocation location, bool isLoad, Instruction scanStart, BasicBlock block, Instruction queried,
		MemoryInst queriedLoad, AAQuery query)
	{
		bool isInvariantLoad = false;
		uint64 align;
		if (isLoad && (queriedLoad != null))
		{
			isInvariantLoad = queriedLoad.GetMetadata((.)MDKind.InvariantLoad) != null;
			align = queriedLoad.mAlign;
		}
		else
			align = location.mPtr.GetPointerAlignment(block.mFunc.mModule.mDataLayout);

		int limit = mScanLimit;
		for (var inst = (scanStart != null) ? scanStart.mPrev : block.mLast; inst != null; inst = inst.mPrev)
		{
			if (--limit == 0)
				return .(.Unknown);

			if (let call = inst as CallBase)
			{
				let id = call.IntrinsicID;
				if (id == .LifetimeStart)
				{
					// The memory is undefined behind it.
					if (query.IsMustAlias(.GetAfter(call.GetOperand(0)), location))
						return .(.Def, inst);
					continue;
				}
				if ((id == .MaskedLoad) || (id == .MaskedStore))
				{
					GetLocation(inst, let masked);
					let alias = query.Alias(masked, location);
					if (alias == .NoAlias)
						continue;
					if (alias == .MustAlias)
						return .(.Def, inst);
					if (id == .MaskedLoad)
						continue;
					return .(.Clobber, inst);
				}
			}

			if (inst.mOpcode == .Load)
			{
				let other = (MemoryInst)inst;
				// Volatile accesses keep their order.
				if (other.IsVolatile && ((queried == null) || queried.IsVolatile))
					return .(.Clobber, inst);
				if (other.IsAtomic && (other.mOrdering > .Unordered))
				{
					// Only plain accesses may move over a monotonic one.
					if ((queried == null) || IsComplexForReordering(queried, .NotAtomic) || (other.mOrdering != .Monotonic))
						return .(.Clobber, inst);
				}
				let otherLocation = MemoryLocation.Get(inst);
				let alias = query.Alias(otherLocation, location);
				if (alias == .NoAlias)
					continue;
				if (isLoad)
				{
					if (alias == .MustAlias)
						return .(.Def, inst);
					// Part of the loaded value may do.
					if ((alias == .PartialAlias) && alias.mHasOffset)
					{
						mClobberOffsets[inst] = alias.mOffset;
						return .(.Clobber, inst);
					}
					continue;
				}
				// Stores do not depend on loads of constant memory.
				if (!query.GetModRefInfoMask(otherLocation).IsMod)
					continue;
				return .(.Def, inst);
			}

			if (inst.mOpcode == .Store)
			{
				let store = (MemoryInst)inst;
				if (!store.IsUnordered && store.IsAtomic && ((queried == null) || IsComplexForReordering(queried, .Unordered)))
					return .(.Clobber, inst);
				if (store.IsVolatile && ((queried == null) || queried.IsVolatile))
					return .(.Clobber, inst);
				if (query.GetModRefInfo(inst, location).IsNone)
					continue;
				let alias = query.Alias(.Get(inst), location);
				if (alias == .NoAlias)
					continue;
				if (alias == .MustAlias)
					return .(.Def, inst);
				if (isInvariantLoad || CanSkipStore(store, location, align, query, limit))
					continue;
				return .(.Clobber, inst);
			}

			// Fresh memory has no other content.
			if ((inst is AllocaInst) || AAResults.IsNoAliasCall(inst))
			{
				let object = ValueTracking.GetUnderlyingObject(location.mPtr);
				if ((object == inst) || query.IsMustAlias(inst, object))
					return .(.Def, inst);
			}
			if ((inst.mOpcode == .Select) && (location.mPtr == inst))
				return .(.Def, inst);
			if (isInvariantLoad)
				continue;
			// Loads may move up over a release fence.
			if (isLoad && (inst.mOpcode == .Fence) && (((MemoryInst)inst).mOrdering == .Release))
				continue;
			let effect = query.GetModRefInfo(inst, location);
			if (effect.IsNone || (isLoad && !effect.IsMod))
				continue;
			return .(.Clobber, inst);
		}
		return GetTransparent(block);
	}

	/// What inst depends on in its own block.
	public MemDepResult GetDependency(Instruction inst)
	{
		mClobberOffsets.Clear();
		var start = inst;
		if (mLocal.TryGetValue(inst, let cached))
		{
			if (!cached.IsDirty)
				return cached;
			if (cached.mInst != null)
			{
				start = cached.mInst;
				mReverseLocal.Remove(start, inst);
			}
		}

		let block = inst.mParent;
		MemDepResult result;
		if (inst == block.mFirst)
			result = GetTransparent(block);
		else
		{
			let effect = GetLocation(inst, let location);
			if (location.mPtr != null)
			{
				let isLoad = !effect.IsMod || ((inst as CallBase)?.IntrinsicID == .LifetimeStart);
				result = ScanForPointer(location, isLoad, start, block, inst, scope AAQuery(mAA, mEscapes));
			}
			else if (let call = inst as CallBase)
				result = ScanForCall(call, mAA.GetEffects(call).OnlyReadsMemory, start, block);
			else
				result = .(.Unknown);
		}
		mLocal[inst] = result;
		if (result.mInst != null)
			mReverseLocal.Add(result.mInst, inst);
		return result;
	}

	/// How many bytes the queried load starts behind the given one, if the last GetDependency found that.
	public int32? GetClobberOffset(Instruction load) => mClobberOffsets.TryGetValue(load, let offset) ? offset : null;

	/// The dependences of a call in other blocks, valid until the next query. GetDependency must have returned NonLocal.
	/// Blocks without any have a NonLocal entry.
	public List<BlockResult> GetNonLocalCallDependency(CallBase call)
	{
		if (!mCalls.TryGetValue(call, var info))
		{
			info = new .();
			mCalls[call] = info;
		}
		let cache = info.mBlocks;
		let blocks = scope List<BasicBlock>();
		if (cache.mEntries.IsEmpty)
			blocks.AddRange(GetPreds(call.mParent));
		else if (!info.mHasDirty)
			return cache.mEntries;
		else
		{
			for (let entry in cache.mEntries)
			{
				if (entry.mResult.IsDirty)
					blocks.Add(entry.mBlock);
			}
		}

		let isReadOnly = mAA.GetEffects(call).OnlyReadsMemory;
		let visited = scope HashSet<BasicBlock>();
		while (!blocks.IsEmpty)
		{
			let block = blocks.PopBack();
			if (!visited.Add(block))
				continue;
			Instruction start = null;
			if (let known = cache.Find(block))
			{
				if (!known.mResult.IsDirty)
					continue;
				start = known.mResult.mInst;
				if (start != null)
					mReverseCalls.Remove(start, call);
			}
			let result = ScanForCall(call, isReadOnly, start, block);
			cache.Set(block, result);
			if (result.IsNonLocal)
				blocks.AddRange(GetPreds(block));
			else if (result.mInst != null)
				mReverseCalls.Add(result.mInst, call);
		}
		info.mHasDirty = false;
		return cache.mEntries;
	}

	/// The dependences of a load or store in other blocks, given that it has none in its own.
	public void GetNonLocalPointerDependency(Instruction inst, List<BlockResult> results)
	{
		let access = (MemoryInst)inst;
		let location = MemoryLocation.Get(inst);
		let block = inst.mParent;
		results.Clear();
		if (mGroupDefs.GetAndRemove(inst) case .Ok(let pair))
		{
			results.Add(pair.value);
			mReverseGroupDefs.Remove(pair.value.mResult.mInst, inst);
			return;
		}
		if (access.IsVolatile || !access.IsUnordered)
		{
			results.Add(.(block, .(.Unknown), location.mPtr));
			return;
		}
		let address = scope PHITransAddr(location.mPtr, block.mFunc.mModule.mDataLayout, mAssumptions);
		let visited = scope Dictionary<BasicBlock, Value>();
		if (Collect(inst, address, location, inst.mOpcode == .Load, block, results, visited, true))
			return;
		results.Clear();
		results.Add(.(block, .(.Unknown), location.mPtr));
	}

	static bool IsInvariantLoad(Instruction inst) => (inst != null) && (inst.mOpcode == .Load) && (inst.GetMetadata((.)MDKind.InvariantLoad) != null);

	MemDepResult GetInfoForBlock(Instruction inst, MemoryLocation location, bool isLoad, BasicBlock block, BlockCache cache, AAQuery query)
	{
		// The cache is for normal loads, for which more is a dependence. Only that there is none holds for both.
		let isInvariantLoad = IsInvariantLoad(inst);
		var known = cache.Find(block);
		if (isInvariantLoad && (known != null) && !known.mResult.IsNonFuncLocal)
			known = null;
		if ((known != null) && !known.mResult.IsDirty)
			return known.mResult;
		let key = PointerQuery(location.mPtr, isLoad);
		let start = (known != null) ? known.mResult.mInst : null;
		if (start != null)
			mReversePointers.Remove(start, key);
		let result = ScanForPointer(location, isLoad, start, block, inst, query);
		if (isInvariantLoad)
			return result;
		cache.Set(block, result);
		if (result.IsLocal)
			mReversePointers.Add(result.mInst, key);
		return result;
	}

	void ClearCache(PointerInfo info, PointerQuery key)
	{
		info.mStart = null;
		for (let entry in info.mBlocks.mEntries)
		{
			if (entry.mResult.mInst != null)
				mReversePointers.Remove(entry.mResult.mInst, key);
		}
		info.mBlocks.Clear();
	}

	/// Adds what the location depends on in block, or behind it if skipFirst is set, and in the blocks from where it is
	/// reached. visited holds what the pointer is in each block. Returns false if a block would need two pointers at the
	/// same time, or if it takes too long.
	bool Collect(Instruction inst, PHITransAddr pointer, MemoryLocation location, bool isLoad, BasicBlock start, List<BlockResult> results,
		Dictionary<BasicBlock, Value> visited, bool skipFirst, bool isIncompleteCache = false)
	{
		var skipFirst;
		var isIncomplete = isIncompleteCache;
		let key = PointerQuery(pointer.mAddr, isLoad);
		let isInvariantLoad = IsInvariantLoad(inst);
		if (!mPointers.TryGetValue(key, var info))
		{
			info = new .() { mSize = location.mSize, mTags = location.mTags };
			mPointers[key] = info;
		}
		else if (!isInvariantLoad)
		{
			if (!(info.mSize == location.mSize))
			{
				ClearCache(info, key);
				info.mSize = location.mSize;
				isIncomplete = true;
			}
			// With different metadata, use what holds without any.
			if (!info.mTags.IsSame(location.mTags))
			{
				if (!info.mTags.IsSame(default))
				{
					ClearCache(info, key);
					info.mTags = default;
					isIncomplete = true;
				}
				if (!location.mTags.IsSame(default))
					return Collect(inst, pointer, location.WithoutTags, isLoad, start, results, visited, skipFirst, isIncomplete);
			}
		}

		let cache = info.mBlocks;
		if (!isIncomplete && !isInvariantLoad && (info.mStart == start) && (info.mSkipFirst == skipFirst))
		{
			// The cache has the answer, unless some block was already reached with another pointer.
			for (let entry in cache.mEntries)
			{
				if (visited.TryGetValue(entry.mBlock, let address) && (address != pointer.mAddr))
					return false;
			}
			for (let entry in cache.mEntries)
			{
				visited.TryAdd(entry.mBlock, pointer.mAddr);
				if (!entry.mResult.IsNonLocal && mTree.IsReachable(entry.mBlock))
					results.Add(.(entry.mBlock, entry.mResult, pointer.mAddr));
			}
			return true;
		}
		if (cache.mEntries.Count > cCacheLimit)
			return false;

		if (!isInvariantLoad)
		{
			let isFresh = !isIncomplete && cache.mEntries.IsEmpty;
			info.mStart = isFresh ? start : null;
			info.mSkipFirst = skipFirst;
		}

		let worklist = scope List<BasicBlock>();
		worklist.Add(start);
		int blocksLeft = cBlockLimit;
		let query = scope AAQuery(mAA, mEscapes);
		let newBlocks = scope List<BasicBlock>();
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (results.Count > cResultLimit)
			{
				info.mStart = null;
				return false;
			}
			if (!skipFirst)
			{
				let result = GetInfoForBlock(inst, location, isLoad, block, cache, query);
				if (!result.IsNonLocal && mTree.IsReachable(block))
				{
					results.Add(.(block, result, pointer.mAddr));
					continue;
				}
			}

			bool canTranslate = true;
			if (!pointer.NeedsTranslationFrom(block))
			{
				skipFirst = false;
				newBlocks.Clear();
				for (let pred in GetPreds(block))
				{
					if (visited.TryAdd(pred, pointer.mAddr))
						newBlocks.Add(pred);
					else if (visited[pred] != pointer.mAddr)
					{
						canTranslate = false;
						break;
					}
				}
				if (canTranslate && (newBlocks.Count <= blocksLeft))
				{
					blocksLeft -= newBlocks.Count;
					worklist.AddRange(newBlocks);
					continue;
				}
				canTranslate = false;
				for (let added in newBlocks)
					visited.Remove(added);
			}
			else if (!pointer.IsPotentiallyTranslatable)
				canTranslate = false;
			else if (CollectTranslated(inst, pointer, location, isLoad, block, results, visited, info, ref canTranslate))
			{
				// The results of the predecessors are in the caches of their pointers, so this one is incomplete.
				info.mStart = null;
				skipFirst = false;
				continue;
			}

			info.mStart = null;
			// If nothing was looked at, the caller handles it.
			if (skipFirst)
				return false;
			if (!isInvariantLoad && (cache.Find(block) != null))
				cache.Set(block, .(.Unknown));
			results.Add(.(block, .(.Unknown), pointer.mAddr));
		}
		return true;
	}

	/// Goes on at the predecessors of a block that defines a part of the pointer.
	bool CollectTranslated(Instruction inst, PHITransAddr pointer, MemoryLocation location, bool isLoad, BasicBlock block, List<BlockResult> results,
		Dictionary<BasicBlock, Value> visited, PointerInfo info, ref bool canTranslate)
	{
		let preds = scope List<(BasicBlock block, PHITransAddr pointer)>();
		defer { for (let pred in preds) delete pred.pointer; }
		for (let pred in GetPreds(block))
		{
			let translated = new PHITransAddr(null, block.mFunc.mModule.mDataLayout, mAssumptions);
			pointer.CopyTo(translated);
			let address = translated.Translate(block, pred, mTree, false);
			if (visited.TryAdd(pred, address))
			{
				preds.Add((pred, translated));
				continue;
			}
			delete translated;
			if (visited[pred] == address)
				continue;
			for (let added in preds)
				visited.Remove(added.block);
			return false;
		}
		for (let pred in preds)
		{
			let address = pred.pointer.mAddr;
			if ((address != null) && Collect(inst, pred.pointer, location.WithPtr(address), isLoad, pred.block, results, visited, false))
				continue;
			// The caller may be able to insert the address there.
			results.Add(.(pred.block, .(.Unknown), address));
			info.mStart = null;
		}
		return true;
	}

	void RemovePointer(PointerQuery key)
	{
		if (mGroupDefs.GetAndRemove(key.mPointer) case .Ok(let pair))
			mReverseGroupDefs.Remove(pair.value.mResult.mInst, key.mPointer);
		if (let inst = key.mPointer as Instruction)
			RemoveGroupDefsOf(inst);
		if (mPointers.GetAndRemove(key) case .Ok(let entry))
		{
			for (let blockResult in entry.value.mBlocks.mEntries)
			{
				if (blockResult.mResult.mInst != null)
					mReversePointers.Remove(blockResult.mResult.mInst, key);
			}
			delete entry.value;
		}
	}

	void RemoveGroupDefsOf(Instruction def)
	{
		if (let loads = mReverseGroupDefs.Take(def))
		{
			for (let load in loads)
				mGroupDefs.Remove(load);
			delete loads;
		}
	}

	/// To be called when more is known about a pointer, for example because it got new uses.
	public void InvalidatePointer(Value pointer)
	{
		if (!pointer.mType.IsPointer)
			return;
		RemovePointer(.(pointer, false));
		RemovePointer(.(pointer, true));
	}

	/// To be called when edges changed.
	public void InvalidatePredecessors()
	{
		for (let preds in mPreds.Values)
			delete preds;
		mPreds.Clear();
	}

	/// Has to be called before an instruction is erased.
	public void RemoveInstruction(Instruction inst)
	{
		mEscapes.RemoveInstruction(inst);
		if (mCalls.GetAndRemove(inst) case .Ok(let call))
		{
			for (let entry in call.value.mBlocks.mEntries)
			{
				if (entry.mResult.mInst != null)
					mReverseCalls.Remove(entry.mResult.mInst, inst);
			}
			delete call.value;
		}
		if (mLocal.GetAndRemove(inst) case .Ok(let local))
		{
			if (local.value.mInst != null)
				mReverseLocal.Remove(local.value.mInst, inst);
		}
		if (inst.mType.IsPointer)
		{
			RemovePointer(.(inst, false));
			RemovePointer(.(inst, true));
		}
		else if (mGroupDefs.GetAndRemove(inst) case .Ok(let pair))
			mReverseGroupDefs.Remove(pair.value.mResult.mInst, inst);
		RemoveGroupDefsOf(inst);

		// What depends on it has to be searched again from here on.
		let dirty = MemDepResult(.Dirty, inst.mNext);
		if (let dependents = mReverseLocal.Take(inst))
		{
			for (let dependent in dependents)
			{
				mLocal[dependent] = dirty;
				mReverseLocal.Add(dirty.mInst, dependent);
			}
			delete dependents;
		}
		if (let dependents = mReverseCalls.Take(inst))
		{
			for (let dependent in dependents)
			{
				let info = mCalls[dependent];
				info.mHasDirty = true;
				if (MakeDirty(info.mBlocks, inst, dirty))
					mReverseCalls.Add(dirty.mInst, dependent);
			}
			delete dependents;
		}
		if (let dependents = mReversePointers.Take(inst))
		{
			for (let dependent in dependents)
			{
				let info = mPointers[dependent];
				info.mStart = null;
				if (MakeDirty(info.mBlocks, inst, dirty))
					mReversePointers.Add(dirty.mInst, dependent);
			}
			delete dependents;
		}
	}

	/// Returns whether the entry now refers to another instruction.
	static bool MakeDirty(BlockCache cache, Instruction inst, MemDepResult dirty)
	{
		let entry = cache.Find(inst.mParent);
		if ((entry == null) || (entry.mResult.mInst != inst))
			return false;
		entry.mResult = dirty;
		return dirty.mInst != null;
	}
}
