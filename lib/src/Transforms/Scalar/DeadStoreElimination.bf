// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/DeadStoreElimination.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Removes stores that are overwritten before anything reads them, that write what is there already, or that write to
/// memory which nobody looks at after the function returns.
class DSEPass : FunctionPass
{
	/// Memory instructions to look at for one store.
	const int cScanLimit = 150;
	const int cWalkLimit = 90;
	/// Stores that one store overwrites only in part.
	const int cPartialLimit = 5;
	const int cMaxDefs = 5000;
	const int cSameBlockCost = 1;
	const int cOtherBlockCost = 5;
	const int cPathCheckLimit = 50;

	enum Overwrite
	{
		Complete,
		/// The later store lies inside of the earlier one.
		PartialEarlierWithFullLater,
		MaybePartial,
		None,
		Unknown
	}

	/// The bytes of a store that later ones overwrite: disjoint intervals in ascending order.
	class Overlaps
	{
		/// Null once the store is gone.
		public Instruction mInst;
		public List<(int64 start, int64 end)> mIntervals = new .() ~ delete _;
	}

	/// What a definition writes.
	struct Written
	{
		public MemoryLocation mLocation;
		/// The caller's attribute says that the callee initializes it, but maybe after reading other memory.
		public bool mByInitializes;
		public Value mObject;

		public this(MemoryLocation location, bool byInitializes)
		{
			mLocation = location;
			mByInitializes = byInitializes;
			mObject = ValueTracking.GetUnderlyingObject(location.mPtr);
		}
	}

	IRFunction mFunc;
	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	DominatorTree mTree;
	PostDominatorTree mPostTree;
	LoopInfo mLoops;
	MemorySSA mMemory;
	MemorySSAUpdater mUpdater;
	EarliestEscapeAnalysis mEscapes;
	AAQuery mQuery;
	bool mHasIrreducibleLoops;
	bool mHasUnreachableExit;
	/// The definitions to look at. Null for removed ones.
	List<MemoryDef> mDefs;
	Dictionary<MemoryDef, int> mDefIndices;
	/// The objects of which a pointer to them is visible elsewhere at some time before the function returns.
	Dictionary<Value, bool> mCaptured;
	/// The objects that the caller cannot look at after the return.
	Dictionary<Value, bool> mInvisibleAfterReturn;
	/// Blocks with instructions that may throw but do not access memory.
	HashSet<BasicBlock> mThrowingBlocks;
	Dictionary<BasicBlock, int> mPostOrder;
	List<Overlaps> mOverlaps;
	Dictionary<Instruction, Overlaps> mOverlapsOf;
	/// Have no uses any more, but caches still refer to them.
	List<Instruction> mDead;
	/// An object is no longer captured, so there may be more to remove at the end of the function.
	bool mRepeatEnd;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mFunc = func;
		mLayout = func.mModule.mDataLayout;
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mPostTree = analyses.Get<PostDominatorTree>(func);
		mLoops = analyses.Get<LoopInfo>(func);
		mMemory = analyses.Get<MemorySSA>(func);
		mUpdater = scope .(mMemory);
		mEscapes = scope .(mTree, mLoops);
		mQuery = scope .(analyses.Get<AAResults>(func), mEscapes);
		mDefs = scope .();
		mDefIndices = scope .();
		mCaptured = scope .();
		mInvisibleAfterReturn = scope .();
		mThrowingBlocks = scope .();
		mPostOrder = scope .();
		mOverlaps = scope .();
		defer
		{
			for (let overlaps in mOverlaps)
				delete overlaps;
		}
		mOverlapsOf = scope .();
		mDead = scope .();
		CollectDefs();

		bool changed = false;
		for (int i < mDefs.Count)
		{
			if (mDefs[i] != null)
				changed |= RemoveKilledBy(mDefs[i]);
		}
		for (let overlaps in mOverlaps)
		{
			if (overlaps.mInst != null)
				changed |= Shorten(overlaps);
		}
		changed |= RemoveRepeatedStores();
		changed |= RemoveStoresAtEnd();
		for (let inst in mDead)
			inst.EraseFromParent();
		return changed ? PreservedAnalyses.CFG().Preserve<MemorySSA>() : PreservedAnalyses.All();
	}

	void CollectDefs()
	{
		let order = GraphUtils.GetPostOrder(mFunc.mFirst, .. scope List<BasicBlock>());
		for (let block in order)
		{
			mPostOrder[block] = @block.Index;
			for (let inst in block.Instructions)
			{
				let access = mMemory.GetAccess(inst);
				if (inst.MayThrow && (access == null))
					mThrowingBlocks.Add(block);
				let def = access as MemoryDef;
				if ((def != null) && (mDefs.Count < cMaxDefs) && (GetWritten(inst).HasValue || IsMemoryTerminator(inst) || HasInitializes(inst)))
				{
					mDefIndices[def] = mDefs.Count;
					mDefs.Add(def);
				}
			}
		}
		for (let arg in mFunc.mArgs)
		{
			for (let kind in AttrKind[?](.ByVal, .InAlloca, .Preallocated, .DeadOnReturn))
			{
				if (mFunc.mAttributes.HasParam(arg.mIndex, kind))
					mInvisibleAfterReturn[arg] = true;
			}
		}
		mHasIrreducibleLoops = HasIrreducibleLoops(order);
		mHasUnreachableExit = false;
		for (let root in mPostTree.mRoots)
			mHasUnreachableExit |= root.Terminator.mOpcode == .Unreachable;
	}

	/// An edge to a block that comes first in reverse post order, without the block being the header of a loop around it.
	/// (containsIrreducibleCFG in CFG.h)
	bool HasIrreducibleLoops(List<BasicBlock> postOrder)
	{
		for (let block in postOrder)
		{
			for (let succ in block.GetSuccessors(.. scope .()))
			{
				if (mPostOrder[succ] < @block.Index)
					continue;
				var loop = mLoops.GetLoop(block);
				while ((loop != null) && (loop.Header != succ))
					loop = loop.Parent;
				if (loop == null)
					return true;
			}
		}
		return false;
	}

	// What instructions access

	static bool HasInitializes(Instruction inst)
	{
		if (let call = inst as CallBase)
		{
			for (int i < call.mNumArgs)
			{
				if (call.ParamHasAttr(i, .Initializes))
					return true;
			}
		}
		return false;
	}

	MemoryLocation? GetWritten(Instruction inst)
	{
		if (!inst.MayWriteMemory)
			return null;
		if (let call = inst as CallBase)
			return MemoryLocation.GetForWrites(call, mLibrary);
		return MemoryLocation.GetOrNone(inst);
	}

	/// The memory that the instruction ends the life of. A freed object is freed as a whole.
	MemoryLocation? GetTerminated(Instruction inst, out bool isFree)
	{
		isFree = false;
		let call = inst as CallBase;
		if (call == null)
			return null;
		if (call.IntrinsicID == .LifetimeEnd)
			return MemoryLocation.GetForArgument(call, 0, mLibrary);
		let freed = MemoryBuiltins.GetFreedOperand(call, mLibrary);
		if (freed == null)
			return null;
		isFree = true;
		return MemoryLocation.GetAfter(freed);
	}

	bool IsMemoryTerminator(Instruction inst) => GetTerminated(inst, ?).HasValue;

	/// Ends the life of a location that access writes.
	bool IsTerminatorOf(MemoryLocation location, Instruction access, Instruction terminator)
	{
		let terminated = GetTerminated(terminator, let isFree);
		if (!terminated.HasValue)
			return false;
		let object = ValueTracking.GetUnderlyingObject(location.mPtr);
		if (object != ValueTracking.GetUnderlyingObject(terminated.Value.mPtr))
			return false;
		if (isFree)
			return mQuery.IsMustAlias(terminated.Value.mPtr, object);
		return GetOverwrite(terminator, access, terminated.Value, location, ?, ?) == .Complete;
	}

	static bool IsNoOp(Instruction inst)
	{
		if (let call = inst as CallBase)
		{
			switch (call.IntrinsicID)
			{
			case .LifetimeStart, .LifetimeEnd, .InvariantEnd, .LaunderInvariantGroup, .Assume: return true;
			default:
			}
		}
		return false;
	}

	bool OnlyAccessesInaccessible(Instruction inst) => (inst is CallBase) && mMemory.mAA.GetEffects((CallBase)inst).OnlyAccessesInaccessibleMem;

	bool IsRemovable(Instruction inst)
	{
		if (inst.mOpcode == .Store)
			return ((MemoryInst)inst).IsUnordered;
		let call = inst as CallBase;
		if (call == null)
			return false;
		if (InstCast.IsMemIntrinsic(call))
			return !call.IsVolatile;
		return !call.IsLifetimeMarker && !call.HasUses && call.WillReturn && call.DoesNotThrow && !call.IsTerminator;
	}

	bool MayRead(MemoryLocation location, Instruction inst)
	{
		if (IsNoOp(inst))
			return false;
		// Other threads can only see monotonic stores in the order that they like.
		if (inst.mOpcode == .Store)
			return ((MemoryInst)inst).mOrdering > .Monotonic;
		if (!inst.MayReadMemory || OnlyAccessesInaccessible(inst))
			return false;
		return mQuery.GetModRefInfo(inst, location).IsRef;
	}

	/// The pointer is the same in all iterations of loops around it.
	bool IsLoopInvariant(Value pointer)
	{
		var pointer;
		pointer = pointer.StripPointerCasts();
		if (GEPOperator.Match(pointer, let gep) && gep.HasAllConstantIndices)
			pointer = gep.Pointer.StripPointerCasts();
		let inst = pointer as Instruction;
		return (inst == null) || inst.mParent.IsEntry || (!mHasIrreducibleLoops && (mLoops.GetLoop(inst.mParent) == null));
	}

	/// Both instructions see the location of the same iteration.
	bool IsLoopIndependent(Instruction current, Instruction killing, MemoryLocation location)
	{
		if (current.mParent == killing.mParent)
			return true;
		let loop = mLoops.GetLoop(current.mParent);
		return (!mHasIrreducibleLoops && (loop != null) && (loop == mLoops.GetLoop(killing.mParent))) || IsLoopInvariant(location.mPtr);
	}

	bool IsInvisibleOnUnwind(Value object)
	{
		if (!AAResults.IsNotVisibleOnUnwind(object, let requiresNoCapture))
			return false;
		if (!requiresNoCapture)
			return true;
		if (!mCaptured.TryGetValue(object, var isCaptured))
		{
			isCaptured = CaptureTracking.MayBeCaptured(object, false, .Provenance).Anything;
			mCaptured[object] = isCaptured;
		}
		return !isCaptured;
	}

	bool IsInvisibleAfterReturn(Value object)
	{
		if (object is AllocaInst)
			return true;
		if (!mInvisibleAfterReturn.TryGetValue(object, var isInvisible))
		{
			isInvisible = IsInvisibleOnUnwind(object) && AAResults.IsNoAliasCall(object)
				&& !CaptureTracking.MayBeCaptured(object, true, .Provenance).Anything;
			mInvisibleAfterReturn[object] = isInvisible;
		}
		return isInvisible;
	}

	// Comparing locations

	Overwrite GetMaskedOverwrite(Instruction killing, Instruction dead)
	{
		let killingCall = killing as CallBase, deadCall = dead as CallBase;
		if ((killingCall == null) || (deadCall == null) || (killingCall.IntrinsicID != deadCall.IntrinsicID))
			return .Unknown;
		let isMasked = killingCall.IntrinsicID == .MaskedStore;
		if (!isMasked && (killingCall.IntrinsicID != .VpStore))
			return .Unknown;
		let killingType = killingCall.GetOperand(0).mType, deadType = deadCall.GetOperand(0).mType;
		if ((mLayout.SizeInBits(killingType) != mLayout.SizeInBits(deadType)) || (killingType.IsScalable != deadType.IsScalable)
			|| (killingType.mNumber != deadType.mNumber))
			return .Unknown;
		let killingPointer = killingCall.GetOperand(1), deadPointer = deadCall.GetOperand(1);
		if ((killingPointer != deadPointer) && !mQuery.IsMustAlias(killingPointer, deadPointer))
			return .Unknown;
		// The mask, and for vp.store the length.
		if ((killingCall.GetOperand(2) != deadCall.GetOperand(2)) || (!isMasked && (killingCall.GetOperand(3) != deadCall.GetOperand(3))))
			return .Unknown;
		return .Complete;
	}

	/// How much of what dead writes killing overwrites. The offsets are from a common base, for MaybePartial.
	Overwrite GetOverwrite(Instruction killing, Instruction dead, MemoryLocation killingLocation, MemoryLocation deadLocation,
		out int64 killingOffset, out int64 deadOffset)
	{
		killingOffset = 0;
		deadOffset = 0;
		if (!IsLoopIndependent(dead, killing, deadLocation))
			return .Unknown;
		var killingSize = killingLocation.mSize;
		// Without returning, the checked functions write everything.
		if (let call = killing as CallBase)
		{
			if (mLibrary.GetLibFunc(call, let func) && mLibrary.Has(func) && ((func == .MemsetChk) || (func == .MemcpyChk)))
			{
				if (let length = call.GetOperand(2) as ConstantInt)
					killingSize = .Precise(length.ZExtValue);
			}
		}
		let deadSize = deadLocation.mSize;
		let deadPointer = deadLocation.mPtr.StripPointerCasts(), killingPointer = killingLocation.mPtr.StripPointerCasts();
		let deadObject = ValueTracking.GetUnderlyingObject(deadPointer), killingObject = ValueTracking.GetUnderlyingObject(killingPointer);
		if ((deadObject == killingObject) && killingSize.HasValue && killingSize.IsPrecise && AAResults.IsIdentifiedObject(killingObject))
		{
			if (MemoryBuiltins.GetObjectSize(killingObject, mLayout, mLibrary, mFunc.mAttributes.HasFn(.NullPointerIsValid), false, let objectSize)
				&& !killingSize.IsScalable && (objectSize == killingSize.Value))
				return .Complete;
		}
		if (!killingSize.HasValue || !killingSize.IsPrecise || !deadSize.HasValue || !deadSize.IsPrecise)
		{
			if (InstCast.IsMemIntrinsic(killing) && InstCast.IsMemIntrinsic(dead) && (killing.GetOperand(2) == dead.GetOperand(2))
				&& mQuery.IsMustAlias(deadLocation, killingLocation))
				return .Complete;
			return GetMaskedOverwrite(killing, dead);
		}
		if (killingSize.IsScalable || deadSize.IsScalable)
			return .Unknown;

		let killingBytes = killingSize.Value, deadBytes = deadSize.Value;
		let alias = mQuery.Alias(killingLocation, deadLocation);
		if ((alias == .MustAlias) && (killingBytes >= deadBytes))
			return .Complete;
		if ((alias == .PartialAlias) && alias.mHasOffset && (alias.mOffset >= 0) && ((uint64)alias.mOffset + deadBytes <= killingBytes))
			return .Complete;
		if (deadObject != killingObject)
			return (alias == .NoAlias) ? .None : .Unknown;
		let deadBase = ValueTracking.GetPointerBaseWithConstantOffset(deadPointer, out deadOffset, mLayout);
		let killingBase = ValueTracking.GetPointerBaseWithConstantOffset(killingPointer, out killingOffset, mLayout);
		if (deadBase != killingBase)
			return .Unknown;
		if (deadOffset >= killingOffset)
		{
			let distance = (uint64)(deadOffset - killingOffset);
			if (distance + deadBytes <= killingBytes)
				return .Complete;
			return (distance < killingBytes) ? .MaybePartial : .None;
		}
		return ((uint64)(killingOffset - deadOffset) < deadBytes) ? .MaybePartial : .None;
	}

	/// Notes the overwritten bytes, and finds out whether these are all together.
	Overwrite GetPartialOverwrite(uint64 killingSize, uint64 deadSize, int64 killingOffset, int64 deadOffset, Instruction dead)
	{
		let deadEnd = deadOffset + (int64)deadSize;
		var start = killingOffset, end = killingOffset + (int64)killingSize;
		if ((start < deadEnd) && (end >= deadOffset))
		{
			if (!mOverlapsOf.TryGetValue(dead, var overlaps))
			{
				overlaps = new .() { mInst = dead };
				mOverlaps.Add(overlaps);
				mOverlapsOf[dead] = overlaps;
			}
			let intervals = overlaps.mIntervals;
			int index = 0;
			while ((index < intervals.Count) && (intervals[index].end < start))
				index++;
			// Joins the intervals that overlap or touch.
			while ((index < intervals.Count) && (intervals[index].start <= end))
			{
				start = Math.Min(start, intervals[index].start);
				end = Math.Max(end, intervals[index].end);
				intervals.RemoveAt(index);
			}
			intervals.Insert(index, (start, end));
			if ((intervals[0].start <= deadOffset) && (intervals[0].end >= deadEnd))
				return .Complete;
		}
		if ((killingOffset >= deadOffset) && (deadEnd > killingOffset) && ((uint64)(killingOffset - deadOffset) + killingSize <= deadSize))
			return .PartialEarlierWithFullLater;
		return .Unknown;
	}

	/// No write to what second writes can happen on the way from first to it.
	bool IsUnmodifiedBetween(Instruction first, Instruction second)
	{
		let location = InstCast.IsMemSetInst(second) ? MemoryLocation.GetForDest((.)second) : MemoryLocation.Get(second);
		let worklist = scope List<(BasicBlock block, PHITransAddr address)>();
		defer
		{
			for (let item in worklist)
				delete item.address;
		}
		let visited = scope Dictionary<BasicBlock, Value>();
		worklist.Add((second.mParent, new .(location.mPtr, mLayout, null)));
		bool isFirst = true;
		while (!worklist.IsEmpty)
		{
			let (block, address) = worklist.PopBack();
			defer delete address;
			let pointer = address.mAddr;
			let end = isFirst ? second : null;
			isFirst = false;
			for (var inst = (block == first.mParent) ? first.mNext : block.mFirst; inst != end; inst = inst.mNext)
			{
				if (inst.MayWriteMemory && (inst != second) && mQuery.GetModRefInfo(inst, location.WithPtr(pointer)).IsMod)
					return false;
			}
			if (block == first.mParent)
				continue;
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				let predAddress = new PHITransAddr(address.mAddr, mLayout, null);
				address.CopyTo(predAddress);
				bool isKept = false;
				defer
				{
					if (!isKept)
						delete predAddress;
				}
				if (predAddress.NeedsTranslationFrom(block)
					&& (!predAddress.IsPotentiallyTranslatable || (predAddress.Translate(block, pred, mTree, false) == null)))
					return false;
				if (visited.TryGetValue(pred, let known))
				{
					if (known != predAddress.mAddr)
						return false;
					continue;
				}
				visited[pred] = predAddress.mAddr;
				worklist.Add((pred, predAddress));
				isKept = true;
			}
		}
		return true;
	}

	// Searching

	static void PushUses(MemoryAccess access, List<MemoryAccess> worklist, HashSet<MemoryAccess> visited)
	{
		for (let use in access.Uses)
		{
			let user = (MemoryAccess)use.mUser;
			if (visited.Add(user))
				worklist.Add(user);
		}
	}

	bool CanSkip(MemoryDef def, bool isVisibleToCaller) => OnlyAccessesInaccessible(def.mInst) || (def.mInst.MayThrow && !isVisibleToCaller)
		|| (def.mInst.mOpcode == .Fence) || IsNoOp(def.mInst);

	bool MayThrowBetween(Instruction killing, Instruction dead, Value object)
	{
		if (IsInvisibleOnUnwind(object))
			return false;
		return (killing.mParent == dead.mParent) ? mThrowingBlocks.Contains(killing.mParent) : !mThrowingBlocks.IsEmpty;
	}

	/// No store in front of dead may be removed.
	bool IsBarrier(Value object, Instruction dead)
	{
		if (dead.MayThrow && !IsInvisibleOnUnwind(object))
			return true;
		let access = dead as MemoryInst;
		return (access != null) && ((access.mOrdering > .Monotonic) || (access.mFailureOrdering > .Monotonic));
	}

	/// Goes up from start to a definition that writes to a part of the location, and that nothing reads which the killing
	/// one does not overwrite before. Also stops at phi nodes. Null if there is none.
	MemoryAccess FindDead(MemoryDef killingDef, MemoryAccess start, Written written, ref int scanLimit, ref int stepLimit, bool isTerminator,
		ref int partialLimit)
	{
		if ((scanLimit == 0) || (stepLimit == 0))
			return null;
		let killing = killingDef.mInst;
		let location = written.mLocation;
		let object = written.mObject;
		// The walk tells what the killing definition really overwrites.
		bool canOptimize = (killingDef.Defining == start) && !killing.MayReadMemory;
		MemoryLocation deadLocation = default;
		var current = start;
		while (true)
		{
			if (current == mMemory.mLiveOnEntry)
			{
				if (canOptimize && (current != killingDef.Defining))
					killingDef.SetOptimized(current);
				return null;
			}
			let cost = (killingDef.mBlock == current.mBlock) ? cSameBlockCost : cOtherBlockCost;
			if (stepLimit <= cost)
				return null;
			stepLimit -= cost;
			if (current is MemoryPhi)
				return current;

			let def = (MemoryDef)current;
			let inst = def.mInst;
			current = def.Defining;
			if (CanSkip(def, !IsInvisibleOnUnwind(object)))
			{
				canOptimize = false;
				continue;
			}
			if (MayThrowBetween(killing, inst, object) || IsBarrier(object, inst))
				return null;
			let isIntrinsic = (inst is CallBase) && !((CallBase)inst).IntrinsicName.IsEmpty;
			if (!isIntrinsic && MayRead(location, inst))
				return null;
			for (let use in def.Uses)
			{
				let user = use.mUser as MemoryUseOrDef;
				if ((user != null) && !mMemory.Dominates(start, user) && MayRead(location, user.mInst))
					return null;
			}
			let defLocation = GetWritten(inst);
			if (!defLocation.HasValue || !IsRemovable(inst) || !IsLoopIndependent(inst, killing, defLocation.Value))
			{
				canOptimize = false;
				continue;
			}
			deadLocation = defLocation.Value;
			if (isTerminator)
			{
				if (!IsTerminatorOf(deadLocation, inst, killing))
				{
					canOptimize = false;
					continue;
				}
			}
			else
			{
				let overwrite = GetOverwrite(killing, inst, location, deadLocation, ?, ?);
				if (canOptimize)
				{
					if ((def != killingDef.Defining) && ((overwrite == .Complete) || (overwrite == .MaybePartial)))
						killingDef.SetOptimized(def);
					if (overwrite != .None)
						canOptimize = false;
				}
				if ((overwrite == .Unknown) || (overwrite == .None))
					continue;
				if (overwrite == .MaybePartial)
				{
					if (partialLimit <= 1)
					{
						stepLimit--;
						continue;
					}
					partialLimit--;
				}
			}
			return IsUnread(killingDef, def, deadLocation, written, ref scanLimit) ? def : null;
		}
	}

	/// Whether every way on from dead overwrites the memory before it can be read.
	bool IsUnread(MemoryDef killingDef, MemoryDef deadDef, MemoryLocation deadLocation, Written written, ref int scanLimit)
	{
		let object = written.mObject;
		let dead = deadDef.mInst;
		let killingInsts = scope HashSet<Instruction>()..Add(killingDef.mInst);
		let worklist = scope List<MemoryAccess>();
		let visited = scope HashSet<MemoryAccess>();
		PushUses(deadDef, worklist, visited);
		for (int i = 0; i < worklist.Count; i++)
		{
			let access = worklist[i];
			if (scanLimit < worklist.Count - i)
				return false;
			scanLimit--;
			bool isKilled = false;
			if (access is MemoryPhi)
			{
				for (let killing in killingInsts)
					isKilled |= mTree.ProperlyDominates(killing.mParent, access.mBlock);
				if (!isKilled)
					PushUses(access, worklist, visited);
				continue;
			}
			let inst = ((MemoryUseOrDef)access).mInst;
			for (let killing in killingInsts)
				isKilled |= mTree.Dominates(killing, inst);
			if (isKilled || IsTerminatorOf(deadLocation, dead, inst))
				continue;
			if (IsNoOp(inst))
			{
				PushUses(access, worklist, visited);
				continue;
			}
			if (inst.MayThrow && !IsInvisibleOnUnwind(object))
				return false;
			// A call that initializes memory through an argument may read it otherwise, but only afterwards.
			let isInitializer = written.mByInitializes && (inst == killingDef.mInst) && (object == ValueTracking.GetUnderlyingObject(deadLocation.mPtr));
			if (!isInitializer && MayRead(deadLocation, inst))
				return false;
			// In a loop, the store may have written somewhere else.
			if ((access == deadDef) && !IsLoopInvariant(deadLocation.mPtr))
				return false;
			if ((access == killingDef) || (access == deadDef))
				continue;
			if (let def = access as MemoryDef)
			{
				if (IsCompleteOverwrite(deadLocation, dead, inst))
				{
					// Not on a way back to the store.
					if (mPostOrder[inst.mParent] >= mPostOrder[deadDef.mBlock])
						return false;
					if (!IsInvisibleAfterReturn(object))
						killingInsts.Add(inst);
				}
				else
					PushUses(def, worklist, visited);
			}
		}
		return IsInvisibleAfterReturn(object) || IsKilledOnAllPaths(killingInsts, deadDef.mBlock);
	}

	bool IsCompleteOverwrite(MemoryLocation location, Instruction def, Instruction inst)
	{
		if (!inst.MayWriteMemory || OnlyAccessesInaccessible(inst))
			return false;
		let written = GetWritten(inst);
		return written.HasValue && (GetOverwrite(inst, def, written.Value, location, ?, ?) == .Complete);
	}

	/// Every way from the block to an exit goes through one of the instructions.
	bool IsKilledOnAllPaths(HashSet<Instruction> killingInsts, BasicBlock block)
	{
		let killingBlocks = scope HashSet<BasicBlock>();
		BasicBlock common = null;
		for (let killing in killingInsts)
		{
			if (killingBlocks.IsEmpty)
				common = killing.mParent;
			else if (common != null)
				common = mPostTree.FindNearestCommonDominator(common, killing.mParent);
			killingBlocks.Add(killing.mParent);
		}
		if (!mPostTree.Dominates(common, block))
		{
			if (!mHasUnreachableExit)
				return false;
			// Ways that end in unreachable do not count.
			common = null;
		}
		if ((common != null) && killingBlocks.Contains(common))
			return true;
		let worklist = scope SetVector<BasicBlock>();
		if (common != null)
			worklist.Add(common);
		else
		{
			for (let root in mPostTree.mRoots)
			{
				if (root.Terminator.mOpcode != .Unreachable)
					worklist.Add(root);
			}
		}
		for (int i = 0; i < worklist.Count; i++)
		{
			let current = worklist[i];
			if (killingBlocks.Contains(current))
				continue;
			if (current == block)
				return false;
			if (!mTree.IsReachable(current))
				continue;
			for (let pred in current.GetPredecessors(.. scope .()))
				worklist.Add(pred);
			if (worklist.Count >= cPathCheckLimit)
				return false;
		}
		return true;
	}

	// Removing

	/// Calls onRemoved for each access that goes away, while it still exists.
	void Delete(Instruction dead, delegate void(MemoryAccess access) onRemoved = null)
	{
		let worklist = scope List<Instruction>()..Add(dead);
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			Local.SalvageDebugInfo(inst);
			let access = mMemory.GetAccess(inst);
			let def = access as MemoryDef;
			if (def != null)
			{
				if (mDefIndices.TryGetValue(def, let index))
				{
					mDefs[index] = null;
					mDefIndices.Remove(def);
				}
				onRemoved?.Invoke(def);
				if ((inst.mOpcode == .Store) && inst.GetOperand(0).mType.IsPointer)
				{
					let object = ValueTracking.GetUnderlyingObject(inst.GetOperand(0));
					if (mCaptured.Remove(object))
						mRepeatEnd = true;
					mInvisibleAfterReturn.Remove(object);
				}
			}
			if (access != null)
				mUpdater.Remove(access);
			if (mOverlapsOf.TryGetValue(inst, let overlaps))
			{
				overlaps.mInst = null;
				mOverlapsOf.Remove(inst);
			}
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i) as Instruction;
				if (operand == null)
					continue;
				inst.SetOperand(i, inst.Context.GetPoison(operand.mType));
				if (Local.IsTriviallyDead(operand, mLibrary))
					worklist.Add(operand);
			}
			mEscapes.RemoveInstruction(inst);
			if ((def != null) && inst.mType.IsVoid)
				inst.EraseFromParent();
			else
				mDead.Add(inst);
		}
	}

	/// Removes what the definition overwrites, and the definition itself if it is not needed.
	bool RemoveKilledBy(MemoryDef def)
	{
		let inst = def.mInst;
		let locations = scope List<Written>();
		if (IsMemoryTerminator(inst))
			locations.Add(.(GetTerminated(inst, ?).Value, false));
		else
		{
			if (let location = GetWritten(inst))
				locations.Add(.(location, false));
			GetInitialized(inst, locations);
		}
		bool changed = false;
		for (let written in locations)
		{
			changed |= RemoveKilledBy(def, written, let isDeleted);
			if (isDeleted)
				continue;
			if (IsStoreNoOp(def, written.mObject) || FoldIntoCalloc(def, written.mObject))
			{
				Delete(inst);
				changed = true;
			}
		}
		return changed;
	}

	bool RemoveKilledBy(MemoryDef killingDef, Written written, out bool isKillingDeleted)
	{
		isKillingDeleted = false;
		bool changed = false;
		int scanLimit = cScanLimit, stepLimit = cWalkLimit, partialLimit = cPartialLimit;
		let killing = killingDef.mInst;
		let isTerminator = IsMemoryTerminator(killing);
		// Null for accesses that were removed.
		let worklist = scope List<MemoryAccess>();
		let known = scope HashSet<MemoryAccess>();
		void Push(MemoryAccess access)
		{
			if (known.Add(access))
				worklist.Add(access);
		}
		void OnRemoved(MemoryAccess access)
		{
			if (known.Remove(access))
				worklist[worklist.IndexOf(access)] = null;
		}
		Push(killingDef.Defining);
		for (int i = 0; i < worklist.Count; i++)
		{
			if (worklist[i] == null)
				continue;
			let access = FindDead(killingDef, worklist[i], written, ref scanLimit, ref stepLimit, isTerminator, ref partialLimit);
			if (access == null)
				continue;
			if (let phi = access as MemoryPhi)
			{
				for (int j < phi.NumIncoming)
				{
					let incoming = phi.GetIncomingValue(j);
					// Not around a loop.
					if ((mPostOrder.TryGetValue(incoming.mBlock ?? mFunc.mFirst, let order) ? order : 0) > mPostOrder[phi.mBlock])
						Push(incoming);
				}
				continue;
			}
			let deadDef = (MemoryDef)access;
			let dead = deadDef.mInst;
			let deadLocation = GetWritten(dead).Value;
			Push(deadDef.Defining);
			if (isTerminator)
			{
				if (written.mObject != ValueTracking.GetUnderlyingObject(deadLocation.mPtr))
					continue;
				Delete(dead, scope => OnRemoved);
				changed = true;
				continue;
			}
			var overwrite = GetOverwrite(killing, dead, written.mLocation, deadLocation, let killingOffset, let deadOffset);
			if (overwrite == .MaybePartial)
				overwrite = GetPartialOverwrite(written.mLocation.mSize.Value, deadLocation.mSize.Value, killingOffset, deadOffset, dead);
			if (overwrite == .PartialEarlierWithFullLater)
			{
				let merged = MergeStores(killing, dead, killingOffset, deadOffset);
				if (merged != null)
				{
					dead.SetOperand(0, merged);
					Delete(killing, scope => OnRemoved);
					if (mOverlapsOf.TryGetValue(dead, let overlaps))
					{
						overlaps.mInst = null;
						mOverlapsOf.Remove(dead);
					}
					isKillingDeleted = true;
					return true;
				}
			}
			else if (overwrite == .Complete)
			{
				Delete(dead, scope => OnRemoved);
				changed = true;
			}
		}
		return changed;
	}

	/// The value of the earlier store of a constant with the bits of the later one put in, or null.
	Constant MergeStores(Instruction killing, Instruction dead, int64 killingOffset, int64 deadOffset)
	{
		if ((killing.mOpcode != .Store) || (dead.mOpcode != .Store) || !mTree.Dominates(dead, killing))
			return null;
		let deadConstant = dead.GetOperand(0) as ConstantInt, killingConstant = killing.GetOperand(0) as ConstantInt;
		bool IsWholeBytes(IRType type) => mLayout.SizeInBits(type) == mLayout.StoreSize(type) * 8;
		if ((deadConstant == null) || (killingConstant == null) || !IsWholeBytes(deadConstant.mType) || !IsWholeBytes(killingConstant.mType)
			|| !IsUnmodifiedBetween(dead, killing))
			return null;
		let width = deadConstant.mValue.Width, killingWidth = killingConstant.mValue.Width;
		let distance = (int)(killingOffset - deadOffset) * 8;
		let shift = mLayout.mBigEndian ? width - distance - killingWidth : distance;
		let mask = APInt.BitsSet(width, shift, shift + killingWidth);
		return ConstantInt.Get(deadConstant.mType, (deadConstant.mValue & ~mask) | killingConstant.mValue.ZExt(width).Shl(shift));
	}

	// Calls with initializes(...) arguments

	/// The memory that a call writes completely before it reads it.
	void GetInitialized(Instruction inst, List<Written> locations)
	{
		if (!HasInitializes(inst))
			return;
		let call = (CallBase)inst;
		// Arguments that point to the same place, with the ranges of all of them.
		let groups = scope List<(Value first, List<int> args, List<(int64 start, int64 end)> ranges)>();
		defer
		{
			for (let group in groups)
			{
				delete group.args;
				delete group.ranges;
			}
		}
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			if (!arg.mType.IsPointer)
				continue;
			let ranges = scope List<(int64 start, int64 end)>();
			let attr = GetParamAttr(call, i, .Initializes);
			if ((attr != null) && !call.ParamHasAttr(i, .ByVal)
				&& (mMemory.mAA.GetEffects(call).OnlyAccessesInaccessibleOrArgMem || IsLocalAndNotCaptured(arg, call)))
			{
				for (int j = 0; j < attr.mBounds.Count; j += 2)
					ranges.Add((attr.mBounds[j].SExtValue, attr.mBounds[j + 1].SExtValue));
			}
			// When the call unwinds, it may not have come to the store.
			if (!call.DoesNotThrow && !call.ParamHasAttr(i, .DeadOnUnwind) && !((call.mOpcode == .Call) && IsInvisibleOnUnwind(arg)))
				ranges.Clear();
			bool isAliased = false;
			for (let (first, args, common) in groups)
			{
				let alias = mQuery.Alias(.GetBeforeOrAfter(first), .GetBeforeOrAfter(arg));
				if (alias == .NoAlias)
					continue;
				isAliased = true;
				args.Add(i);
				if (alias == .MustAlias)
					Intersect(common, ranges);
				else
					common.Clear();
			}
			if (!isAliased)
				groups.Add((arg, new List<int>()..Add(i), new List<(int64 start, int64 end)>()..AddRange(ranges)));
		}
		for (let (first, args, ranges) in groups)
		{
			for (let arg in args)
			{
				for (let (start, end) in ranges)
				{
					if (start == 0)
						locations.Add(.(MemoryLocation(call.GetOperand(arg), .Precise((.)end), AAMDNodes(call)), true));
				}
			}
		}
	}

	static IRAttribute GetParamAttr(CallBase call, int index, AttrKind kind) =>
		call.mAttributes.GetParam(index)?.Get(kind) ?? call.CalledFunction?.mAttributes.GetParam(index)?.Get(kind);

	bool IsLocalAndNotCaptured(Value arg, CallBase call)
	{
		let object = ValueTracking.GetUnderlyingObject(arg);
		return AAResults.IsIdentifiedFunctionLocal(object) && !mEscapes.GetCapturesBefore(object, call, true).Anything;
	}

	/// Of two lists of sorted ranges.
	static void Intersect(List<(int64 start, int64 end)> ranges, List<(int64 start, int64 end)> others)
	{
		let result = scope List<(int64 start, int64 end)>();
		for (int i = 0, int j = 0; (i < ranges.Count) && (j < others.Count);)
		{
			let start = Math.Max(ranges[i].start, others[j].start), end = Math.Min(ranges[i].end, others[j].end);
			if (start < end)
				result.Add((start, end));
			if (ranges[i].end < others[j].end)
				i++;
			else
				j++;
		}
		ranges.Clear();
		ranges.AddRange(result);
	}

	// Stores without effect

	/// The store writes what the memory contains already.
	bool IsStoreNoOp(MemoryDef def, Value object)
	{
		let inst = def.mInst;
		let isStore = inst.mOpcode == .Store;
		if ((!isStore && !InstCast.IsMemSetInst(inst)) || !IsRemovable(inst))
			return false;
		let value = inst.GetOperand(isStore ? 0 : 1);
		if (let constant = value as Constant)
		{
			if (MemoryBuiltins.GetInitialValue(object, mLibrary, constant.mType) == constant)
				return mMemory.Walker.GetClobber(def, mQuery, true) == mMemory.mLiveOnEntry;
		}
		if (!isStore)
			return false;
		if (IsImpliedByBranch(def))
			return true;
		let load = value as MemoryInst;
		if ((load == null) || (load.mOpcode != .Load) || (load.Pointer != inst.GetOperand(1)))
			return false;
		// It was loaded from there, and nothing changed it since then.
		let loadAccess = mMemory.GetAccess(load).Defining;
		if (loadAccess == def.Defining)
			return true;
		let worklist = scope SetVector<MemoryAccess>();
		worklist.Add(def);
		worklist.Add(mMemory.Walker.GetClobber(def, mQuery));
		for (int i = 1; i < worklist.Count; i++)
		{
			if (let phi = worklist[i] as MemoryPhi)
			{
				for (int j < phi.NumIncoming)
					worklist.Add(phi.GetIncomingValue(j));
			}
			else if (worklist[i] != loadAccess)
				return false;
		}
		return true;
	}

	/// The store is only reached when a load from the same address was equal to the value.
	bool IsImpliedByBranch(MemoryDef def)
	{
		let store = def.mInst;
		let block = store.mParent;
		let idom = mTree.GetNode(block).mIDom;
		if (idom == null)
			return false;
		let branch = idom.mBlock.Terminator;
		if ((branch.mOpcode != .Br) || (branch.NumOperands != 3) || (branch.GetSuccessor(0) == branch.GetSuccessor(1)))
			return false;
		let compare = branch.GetOperand(0) as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp) || !compare.mPredicate.IsEquality)
			return false;
		bool IsLoadFromThere(Value value) =>
			(value is MemoryInst) && (((MemoryInst)value).mOpcode == .Load) && (((MemoryInst)value).Pointer == store.GetOperand(1));
		Instruction load;
		if (IsLoadFromThere(compare.GetOperand(0)) && (compare.GetOperand(1) == store.GetOperand(0)))
			load = (.)compare.GetOperand(0);
		else if (IsLoadFromThere(compare.GetOperand(1)) && (compare.GetOperand(0) == store.GetOperand(0)))
			load = (.)compare.GetOperand(1);
		else
			return false;
		if (!mTree.EdgeDominates(branch.mParent, branch.GetSuccessor((compare.mPredicate == .IEQ) ? 0 : 1), block))
			return false;
		return mMemory.Dominates(mMemory.Walker.GetClobber(def, mQuery, true), mMemory.GetAccess(load));
	}

	/// Replaces malloc with calloc when the definition is a memset to zero of all of it.
	bool FoldIntoCalloc(MemoryDef def, Value object)
	{
		let memset = def.mInst as CallBase;
		if (!InstCast.IsMemSetInst(memset) || !IsRemovable(memset))
			return false;
		let value = memset.GetOperand(1) as Constant;
		if ((value == null) || !value.IsNullValue)
			return false;
		if (mFunc.HasFnAttribute(.SanitizeMemory) || mFunc.HasFnAttribute(.SanitizeAddress) || mFunc.HasFnAttribute(.SanitizeHWAddress)
			|| (mFunc.Name == "calloc"))
			return false;
		let malloc = object as CallBase;
		let callee = malloc?.CalledFunction;
		if ((callee == null) || (malloc.mOpcode != .Call))
			return false;
		StringView zeroedVariant = default;
		if (!mLibrary.GetLibFunc(callee, let func) || !mLibrary.Has(func) || (func != .Malloc))
		{
			zeroedVariant = malloc.GetFnAttr("alloc-variant-zeroed")?.mString ?? "";
			if (zeroedVariant.IsEmpty)
				return false;
		}
		let mallocDef = mMemory.GetAccess(malloc) as MemoryDef;
		if ((mallocDef == null) || (malloc.GetOperand(0) != memset.GetOperand(2)))
			return false;
		if (malloc.mParent != memset.mParent)
		{
			// Only behind a check for failure.
			let branch = malloc.mParent.Terminator;
			if ((branch.mOpcode != .Br) || (branch.NumOperands != 3) || (branch.GetSuccessor(1) != memset.mParent))
				return false;
			let compare = branch.GetOperand(0) as CmpInst;
			if ((compare == null) || (compare.mPredicate != .IEQ) || (compare.GetOperand(0) != memset.GetOperand(0))
				|| !((compare.GetOperand(1) is Constant) && ((Constant)compare.GetOperand(1)).IsNullValue))
				return false;
		}
		if (!mTree.Dominates(malloc, memset) || !IsUnmodifiedBetween(malloc, memset))
			return false;

		let calloc = zeroedVariant.IsEmpty ? EmitCalloc(malloc) : CallZeroedVariant(malloc, zeroedVariant);
		if (calloc == null)
			return false;
		mUpdater.InsertDef((MemoryDef)mUpdater.CreateAfter(calloc, null, mallocDef), true);
		malloc.ReplaceAllUsesWith(calloc);
		Delete(malloc);
		return true;
	}

	CallBase EmitCalloc(CallBase malloc)
	{
		let size = malloc.GetOperand(0);
		return (CallBase)BuildLibCalls.EmitCalloc(ConstantInt.Get(size.mType, 1), size, scope FoldingBuilder(malloc), mLibrary, malloc.mType.AddressSpace);
	}

	static CallBase CallZeroedVariant(CallBase malloc, StringView name)
	{
		let callee = malloc.CalledFunction;
		let module = callee.mModule;
		// A global of another kind has the name: do nothing.
		let existing = module.GetNamed(name);
		var variant = existing as IRFunction;
		if ((existing != null) && ((variant == null) || (variant.mValueType != callee.mValueType)))
			return null;
		if (variant == null)
		{
			variant = module.AddFunction(name, callee.mValueType);
			variant.mAttributes.CopyFrom(callee.mAttributes);
			let attrs = scope AttrBuilder();
			for (let attr in callee.mAttributes.mFn?.mAttrs ?? scope:: List<IRAttribute>())
			{
				if ((attr.mKey == null) || (attr.mKey != "alloc-variant-zeroed"))
					attrs.AddCopy(attr);
			}
			let kind = callee.GetFnAttribute(.AllocKind)?.mInt ?? 0;
			attrs.Remove(.AllocKind);
			attrs.Add(new .(.AllocKind, (kind | (.)MemoryBuiltins.AllocFnKind.Zeroed) & ~(uint64)MemoryBuiltins.AllocFnKind.Uninitialized));
			variant.mAttributes.mFn = attrs.Build(module.mContext);
		}
		let args = scope List<Value>();
		for (int i < malloc.mNumArgs)
			args.Add(malloc.GetOperand(i));
		return scope FoldingBuilder(malloc).CreateCall(variant, args, name);
	}

	/// Stores of the value that the previous definition wrote.
	bool RemoveRepeatedStores()
	{
		bool changed = false;
		for (int i < mDefs.Count)
		{
			let def = mDefs[i];
			if (def == null)
				continue;
			let inst = def.mInst;
			let location = GetWritten(inst);
			if (!location.HasValue || !IsRemovable(inst))
				continue;
			let upper = (def.IsOptimized ? def.Optimized : def.Defining) as MemoryDef;
			if ((upper == null) || (upper == mMemory.mLiveOnEntry))
				continue;
			if (!IsRepeated(inst, location.Value, upper.mInst) || MayRead(location.Value, inst))
				continue;
			Delete(inst);
			changed = true;
		}
		return changed;
	}

	bool IsRepeated(Instruction inst, MemoryLocation location, Instruction upper)
	{
		if (inst.IsIdenticalToWhenDefined(upper, true))
			return true;
		if (!InstCast.IsMemSetInst(upper) || (inst.mOpcode != .Store))
			return false;
		let upperLocation = GetWritten(upper);
		if (!upperLocation.HasValue)
			return false;
		let isCovered = GetOverwrite(upper, inst, upperLocation.Value, location, ?, ?) == .Complete;
		let byte = ValueTracking.IsBytewiseValue(inst.GetOperand(0), mLayout);
		return isCovered && (byte != null) && (byte == upper.GetOperand(1));
	}

	/// Stores to memory that nobody sees any more, neither in the function nor behind it.
	bool RemoveStoresAtEnd()
	{
		bool changed = false;
		repeat
		{
			mRepeatEnd = false;
			for (int i = mDefs.Count - 1; i >= 0; i--)
			{
				let def = mDefs[i];
				if (def == null)
					continue;
				let location = GetWritten(def.mInst);
				if (!location.HasValue || !IsRemovable(def.mInst) || !IsInvisibleAfterReturn(ValueTracking.GetUnderlyingObject(location.Value.mPtr))
					|| !IsUnreadUntilEnd(def, location.Value))
					continue;
				Delete(def.mInst);
				changed = true;
			}
		}
		while (mRepeatEnd);
		return changed;
	}

	bool IsUnreadUntilEnd(MemoryDef def, MemoryLocation location)
	{
		let worklist = scope List<MemoryAccess>();
		let visited = scope HashSet<MemoryAccess>();
		PushUses(def, worklist, visited);
		for (int i = 0; i < worklist.Count; i++)
		{
			if (worklist.Count >= cScanLimit)
				return false;
			let access = worklist[i];
			if (access is MemoryPhi)
			{
				if (!IsLoopInvariant(location.mPtr))
					return false;
				PushUses(access, worklist, visited);
				continue;
			}
			if (MayRead(location, ((MemoryUseOrDef)access).mInst))
				return false;
			if (access is MemoryDef)
				PushUses(access, worklist, visited);
		}
		return true;
	}

	// Making memset and memcpy smaller

	bool Shorten(Overlaps overlaps)
	{
		let call = overlaps.mInst as CallBase;
		if (call == null)
			return false;
		let id = call.IntrinsicID;
		let isMemSet = (id == .Memset) || (id == .MemsetElementUnorderedAtomic);
		let intervals = overlaps.mIntervals;
		let location = GetWritten(call).Value;
		ValueTracking.GetPointerBaseWithConstantOffset(location.mPtr.StripPointerCasts(), var start, mLayout);
		var size = location.mSize.Value;
		bool changed = false;
		if (isMemSet || (id == .Memcpy) || (id == .MemcpyElementUnorderedAtomic))
		{
			let last = intervals.Back;
			if ((last.start > start) && ((uint64)(last.start - start) < size) && ((uint64)(last.end - last.start) >= size - (uint64)(last.start - start))
				&& Shorten(call, ref start, ref size, last.start, (.)(last.end - last.start), true))
			{
				intervals.PopBack();
				changed = true;
			}
		}
		if (!intervals.IsEmpty && (isMemSet || (id == .MemsetInline)))
		{
			let first = intervals[0];
			if ((first.start <= start) && ((uint64)(first.end - first.start) > (uint64)(start - first.start)))
				changed |= Shorten(call, ref start, ref size, first.start, (.)(first.end - first.start), false);
		}
		return changed;
	}

	bool Shorten(CallBase call, ref int64 start, ref uint64 size, int64 killingStart, uint64 killingSize, bool isEnd)
	{
		let align = Math.Max(call.mAttributes.GetParam(0)?.Get(.Alignment)?.mInt ?? 1, 1);
		uint64 PaddingFor(uint64 value) => (align - value % align) % align;
		uint64 removed;
		if (isEnd)
		{
			// What remains should have a size that suits the alignment.
			let distance = (uint64)(killingStart - start);
			let kept = distance + PaddingFor(distance);
			if (size <= kept)
				return false;
			removed = size - kept;
		}
		else
		{
			removed = killingSize - (uint64)(start - killingStart);
			let padding = PaddingFor(removed);
			if (padding != 0)
			{
				if (removed <= align - padding)
					return false;
				removed -= align - padding;
			}
		}
		let newSize = size - removed;
		let isAtomic = (call.IntrinsicID == .MemsetElementUnorderedAtomic) || (call.IntrinsicID == .MemcpyElementUnorderedAtomic);
		if (isAtomic && (newSize % ((ConstantInt)call.GetOperand(3)).ZExtValue != 0))
			return false;

		let lengthType = call.GetOperand(2).mType;
		call.SetOperand(2, ConstantInt.Get(lengthType, newSize));
		call.AddParamAttr(0, .Alignment, align);
		let dest = call.GetOperand(0);
		if (!isEnd)
		{
			let address = scope FoldingBuilder(call).GEP(call.Context.GetInt(8), dest, scope Value[](ConstantInt.Get(lengthType, removed)), "",
				InstFlags.InBounds | .NUSW);
			call.SetOperand(0, address);
			// Dereferenceable bytes and the like were said about the old address.
			let attrs = scope AttrBuilder();
			for (let attr in call.mAttributes.GetParam(0).mAttrs)
			{
				if ((attr.mKey == null) && (((attr.mKind == .Alignment) && (removed % attr.mInt == 0)) || (attr.mKind == .NonNull) || (attr.mKind == .NoUndef)))
					attrs.AddCopy(attr);
			}
			call.mAttributes.SetParam(0, attrs.IsEmpty ? null : attrs.Build(call.Context));
		}
		ShortenAssignment(call, dest, (uint64)start * 8, size * 8, newSize * 8, isEnd);
		if (!isEnd)
			start += (int64)removed;
		size = newSize;
		return true;
	}

	/// The part of a variable that is no longer written here has no address any more, but keeps its value.
	void ShortenAssignment(Instruction inst, Value dest, uint64 oldOffset, uint64 oldSize, uint64 newSize, bool isEnd)
	{
		let deadSize = oldSize - newSize;
		let deadOffset = oldOffset + (isEnd ? newSize : 0);
		let context = inst.Context;
		// Belongs to no store.
		MDNode deadLink = null;
		void Unlink(DbgRecord record)
		{
			if (deadLink == null)
				deadLink = DebugInfo.CreateAssignID(context);
			if (let address = record.Address as ValueAsMetadata)
				record.SetArg(4, context.GetValueMetadata(context.GetPoison(address.Value.mType)));
			record.SetAssignID(deadLink);
		}
		for (let record in DebugInfo.GetAssignMarkers(inst, .. scope .()))
		{
			let whole = DIExpr.GetFragment(record.Expression);
			let address = (record.Address as ValueAsMetadata)?.Value;
			DIFragment? dead = null;
			let hasOffset = DIExpr.ExtractLeadingOffset(record.AddressExpression, let addressOffset, scope .());
			let isKnown = hasOffset && (address != null) && !(address is UndefValue)
				&& DIExpr.IntersectFragment(mLayout, dest, deadOffset, deadSize, address, addressOffset * 8, 0,
					whole ?? DIFragment(DebugInfo.GetVariableSize(record.Variable) ?? 0, 0), out dead, ?);
			if (!isKnown || !dead.HasValue)
			{
				Unlink(record);
				continue;
			}
			if (dead.Value.mSize == 0)
				continue;
			let copy = record.Clone();
			let carrier = record.mInst;
			carrier.mDbgRecords.Insert(carrier.mDbgRecords.IndexOf(record) + 1, copy);
			copy.Track(carrier);
			var expression = DIExpr.CreateFragment(copy.Expression, dead.Value.mOffset - (whole.HasValue ? whole.Value.mOffset : 0), dead.Value.mSize);
			let isLost = expression == null;
			if (isLost)
				expression = DIExpr.CreateFragment(DIExpr.Get(context, default), dead.Value.mOffset, dead.Value.mSize);
			copy.SetArg(2, expression);
			if (isLost)
				copy.KillLocation();
			Unlink(copy);
		}
	}
}
