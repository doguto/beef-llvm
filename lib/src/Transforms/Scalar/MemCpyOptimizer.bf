// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/MemCpyOptimizer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Removes and combines memory transfers: copies of copies, results that are built in a temporary first, stores that
/// add up to a memset, and allocas that only hold a copy of another one.
class MemCpyOptPass : FunctionPass
{
	/// Bytes that stores of the same byte value cover, relative to the first store.
	class Range
	{
		public int64 mStart, mEnd;
		public Value mStartPointer;
		public uint64 mAlign;
		public List<Instruction> mStores = new .() ~ delete _;

		public bool IsProfitable(DataLayout layout)
		{
			if ((mStores.Count >= 4) || (mEnd - mStart >= 16))
				return true;
			if (mStores.Count < 2)
				return false;
			// Extending a memset is free.
			for (let store in mStores)
			{
				if (store.mOpcode != .Store)
					return true;
			}
			// Two stores can become one later on.
			if (mStores.Count == 2)
				return false;
			// Otherwise the code generator has to need fewer stores than there are now.
			int64 widest = 1;
			for (let width in layout.mLegalIntWidths)
				widest = Math.Max(widest, width / 8);
			let bytes = (int64)(uint32)(mEnd - mStart);
			return mStores.Count > bytes / widest + bytes % widest;
		}
	}

	class Ranges
	{
		/// Sorted, and neither overlapping nor touching.
		public List<Range> mRanges = new .() ~ DeleteContainerAndItems!(_);
		readonly DataLayout mLayout;

		public this(DataLayout layout) { mLayout = layout; }

		public void Add(int64 offset, Instruction inst)
		{
			if (let store = inst as MemoryInst)
				Add(offset, (.)mLayout.StoreSize(store.GetOperand(0).mType), store.Pointer, store.mAlign, store);
			else
				Add(offset, (.)((ConstantInt)Length((.)inst)).ZExtValue, Dest((.)inst), Align((.)inst, 0), inst);
		}

		void Add(int64 start, int64 size, Value pointer, uint64 align, Instruction inst)
		{
			let end = start + size;
			int index = 0, limit = mRanges.Count;
			while (index < limit)
			{
				let middle = (index + limit) / 2;
				if (mRanges[middle].mEnd < start)
					index = middle + 1;
				else
					limit = middle;
			}
			if ((index == mRanges.Count) || (end < mRanges[index].mStart))
			{
				let range = new Range() { mStart = start, mEnd = end, mStartPointer = pointer, mAlign = align };
				range.mStores.Add(inst);
				mRanges.Insert(index, range);
				return;
			}
			let range = mRanges[index];
			range.mStores.Add(inst);
			if ((range.mStart <= start) && (range.mEnd >= end))
				return;
			if (start < range.mStart)
			{
				range.mStart = start;
				range.mStartPointer = pointer;
				range.mAlign = align;
			}
			if (end <= range.mEnd)
				return;
			range.mEnd = end;
			int next = index + 1;
			while ((next < mRanges.Count) && (end >= mRanges[next].mStart))
			{
				range.mStores.AddRange(mRanges[next].mStores);
				range.mEnd = Math.Max(range.mEnd, mRanges[next].mEnd);
				delete mRanges[next];
				next++;
			}
			mRanges.RemoveRange(index + 1, next - index - 1);
		}
	}

	TargetLibraryInfo mLibrary;
	AAResults mAA;
	AssumptionCache mAssumptions;
	DominatorTree mTree;
	PostDominatorTree mPostTree;
	MemorySSA mMemory;
	MemorySSAUpdater mUpdater;
	EarliestEscapeAnalysis mEscapes;
	DataLayout mLayout;
	/// What to look at next in the current block; null at its end.
	Instruction mNextInst;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mAA = analyses.Get<AAResults>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mPostTree = analyses.Get<PostDominatorTree>(func);
		mMemory = analyses.Get<MemorySSA>(func);
		mUpdater = scope .(mMemory);
		mEscapes = scope .(mTree);
		mLayout = func.mModule.mDataLayout;
		bool changed = false;
		while (RunOnce(func))
			changed = true;
		return changed ? PreservedAnalyses.CFG().Preserve<MemorySSA>() : PreservedAnalyses.All();
	}

	bool RunOnce(IRFunction func)
	{
		bool changed = false;
		for (let block in func.Blocks)
		{
			// The rest of the pass relies on dominance, which means nothing here.
			if (!mTree.IsReachable(block))
				continue;
			mNextInst = block.mFirst;
			while (mNextInst != null)
			{
				let inst = mNextInst;
				mNextInst = inst.mNext;
				bool repeatInst = false;
				if (inst.mOpcode == .Store)
					changed |= ProcessStore((.)inst);
				else if (let call = inst as CallBase)
				{
					if (InstCast.IsMemSetInst(call))
						repeatInst = ProcessMemSet(call);
					else if (InstCast.IsMemCpyInst(call))
						repeatInst = ProcessMemCpy(call);
					else if (InstCast.IsMemMoveInst(call))
						repeatInst = ProcessMemMove(call);
					else
					{
						for (int i < call.mNumArgs)
						{
							if (call.ParamHasAttr(i, .ByVal))
								changed |= ProcessByValArgument(call, i);
							else if (call.OnlyReadsMemory(i))
								changed |= ProcessImmutableArgument(call, i);
						}
					}
				}
				if (repeatInst)
				{
					let previous = (mNextInst == null) ? block.mLast : mNextInst.mPrev;
					if (previous != null)
						mNextInst = previous;
					changed = true;
				}
			}
		}
		return changed;
	}

	// Parts of memory intrinsics. An alignment that is not given is 0.

	static Value RawDest(CallBase call) => call.GetOperand(0);
	static Value RawSource(CallBase call) => call.GetOperand(1);
	static Value Dest(CallBase call) => RawDest(call).StripPointerCasts();
	static Value Source(CallBase call) => RawSource(call).StripPointerCasts();
	static Value Length(CallBase call) => call.GetOperand(2);
	static uint64 Align(CallBase call, int index) => call.mAttributes.GetParam(index)?.Get(.Alignment)?.mInt ?? 0;
	static bool IsForceInlined(CallBase call) => call.IntrinsicBase.EndsWith(".inline");
	static MemoryLocation StoredLocation(Instruction inst) =>
		(inst.mOpcode == .Store) ? MemoryLocation.Get(inst) : MemoryLocation.GetForDest((.)inst);
	static bool IsLifetimeStart(Instruction inst) => (inst as CallBase)?.IntrinsicBase == "llvm.lifetime.start";

	void Erase(Instruction inst)
	{
		mUpdater.Remove(inst);
		mEscapes.RemoveInstruction(inst);
		inst.EraseFromParent();
	}

	/// Connects a new memory intrinsic right behind or in front of the access of the instruction that it replaces.
	void AddDef(Instruction inst, MemoryUseOrDef neighbor, bool isBehind, bool renameUses = true)
	{
		let access = isBehind ? mUpdater.CreateAfter(inst, null, neighbor) : mUpdater.CreateBefore(inst, null, neighbor);
		mUpdater.InsertDef((.)access, renameUses);
	}

	// Queries

	/// Writes to the object may be seen by whoever catches an exception from the range, which ends in front of end.
	static bool MayBeVisibleThroughUnwinding(Value pointer, Instruction start, Instruction end)
	{
		if (start.mParent.mFunc.HasFnAttribute(.NoUnwind))
			return false;
		if (AAResults.IsNotVisibleOnUnwind(ValueTracking.GetUnderlyingObject(pointer), let requiresNoCapture) && !requiresNoCapture)
			return false;
		for (var inst = start; inst != end; inst = inst.mNext)
		{
			if (inst.MayThrow)
				return true;
		}
		return false;
	}

	/// Whether anything between the two accesses of a block touches the location. One lifetime.start may be passed over.
	static bool IsAccessedBetween(AAQuery query, MemoryLocation location, MemoryUseOrDef start, MemoryUseOrDef end, Instruction* skippedStart = null)
	{
		for (var access = start.mNext; access != end; access = access.mNext)
		{
			let inst = ((MemoryUseOrDef)access).mInst;
			if (query.GetModRefInfo(inst, location).IsNone)
				continue;
			if (IsLifetimeStart(inst) && (skippedStart != null) && (*skippedStart == null))
			{
				*skippedStart = inst;
				continue;
			}
			return true;
		}
		return false;
	}

	/// The same for writes. The start dominates the end.
	bool IsWrittenBetween(AAQuery query, MemoryLocation location, MemoryUseOrDef start, MemoryUseOrDef end)
	{
		if (end is MemoryUse)
		{
			// The walker only starts from defs, so look at a use's own block only.
			if (start.mBlock != end.mBlock)
				return true;
			for (var access = start.mNext; access != end; access = access.mNext)
			{
				if (!(access is MemoryUse) && query.GetModRefInfo(((MemoryUseOrDef)access).mInst, location).IsMod)
					return true;
			}
			return false;
		}
		return !mMemory.Dominates(mMemory.Walker.GetClobber(end.Defining, location, query), start);
	}

	bool HasUndefContents(Value pointer, MemoryDef def)
	{
		let object = ValueTracking.GetUnderlyingObject(pointer);
		if (def == mMemory.mLiveOnEntry)
			return object is AllocaInst;
		return IsLifetimeStart(def.mInst) && (object is AllocaInst) && (def.mInst.GetOperand(0) == object);
	}

	/// Whether what copy reads was undefined before source, a memset or memcpy, wrote to a part of it.
	bool OverreadsUndefContents(CallBase copy, CallBase source, AAQuery query)
	{
		let clobber = mMemory.Walker.GetClobber(mMemory.GetAccess(source).Defining, MemoryLocation.GetForSource(copy), query);
		let def = clobber as MemoryDef;
		return (def != null) && HasUndefContents(Source(copy), def);
	}

	// Stores

	/// Collects stores of the same byte from start on and replaces them by memsets. Returns the last one, or null.
	Instruction TryMergeIntoMemSet(Instruction start, Value startPointer, Value startByte)
	{
		if ((start.mOpcode == .Store) && start.GetOperand(0).mType.IsScalable)
			return null;
		let ranges = scope Ranges(mLayout);
		var byte = startByte;
		var inst = start.mNext;
		MemoryUseOrDef insertPoint = null;
		for (; !inst.IsTerminator; inst = inst.mNext)
		{
			if (let access = mMemory.GetAccess(inst))
				insertPoint = access;
			let call = inst as CallBase;
			if ((call != null) && ModRefEffects(call.MemoryEffects).OnlyAccessesInaccessibleMem)
				continue;
			if (inst.mOpcode == .Store)
			{
				let store = (MemoryInst)inst;
				if (!store.IsSimpleAccess)
					break;
				let stored = store.GetOperand(0);
				if (mLayout.IsNonIntegralPointerType(stored.mType.ScalarType) || stored.mType.IsScalable)
					break;
				let storedByte = ValueTracking.IsBytewiseValue(stored, mLayout);
				if ((byte is UndefValue) && (storedByte != null))
					byte = storedByte;
				if (byte != storedByte)
					break;
				let offset = store.Pointer.GetPointerOffsetFrom(startPointer, mLayout);
				if (offset == null)
					break;
				ranges.Add(offset.Value, store);
			}
			else if (InstCast.IsMemSetInst(inst))
			{
				if (call.IsVolatileMemIntrinsic || (byte != call.GetOperand(1)) || !(Length(call) is ConstantInt))
					break;
				let offset = Dest(call).GetPointerOffsetFrom(startPointer, mLayout);
				if (offset == null)
					break;
				ranges.Add(offset.Value, call);
			}
			else if (inst.MayReadOrWriteMemory)
				break;
		}
		if (ranges.mRanges.IsEmpty)
			return null;
		ranges.Add(0, start);

		let builder = scope FoldingBuilder(inst);
		Instruction result = null;
		for (let range in ranges.mRanges)
		{
			if ((range.mStores.Count == 1) || !range.IsProfitable(mLayout))
				continue;
			let memset = builder.MemSet(range.mStartPointer, byte, builder.GetInt64((.)(range.mEnd - range.mStart)), range.mAlign);
			DebugInfo.MergeAssignIDs(memset, params range.mStores);
			memset.DebugLoc = range.mStores[0].DebugLoc;
			AddDef(memset, insertPoint, insertPoint.mInst != inst);
			insertPoint = mMemory.GetAccess(memset);
			for (let store in range.mStores)
				Erase(store);
			result = memset;
		}
		return result;
	}

	/// Moves the store with everything it needs in front of target, which writes to what the load read.
	bool MoveUp(MemoryInst store, Instruction target, MemoryInst load)
	{
		let storeLocation = MemoryLocation.Get(store);
		if (!mAA.GetModRefInfo(target, storeLocation).IsNone)
			return false;
		// Operands in this block that move, too.
		let args = scope HashSet<Instruction>();
		bool AddArg(Value value)
		{
			let inst = value as Instruction;
			if ((inst != null) && (inst.mParent == store.mParent))
			{
				if (inst == target)
					return false;
				args.Add(inst);
			}
			return true;
		}
		if (!AddArg(store.Pointer))
			return false;

		let lifted = scope List<Instruction>();
		lifted.Add(store);
		let locations = scope List<MemoryLocation>();
		locations.Add(storeLocation);
		let calls = scope List<CallBase>();
		let loadLocation = MemoryLocation.Get(load);
		for (var inst = store.mPrev; inst != target; inst = inst.mPrev)
		{
			// The store must run whenever it runs now, but not where it does not.
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
				return false;
			let mayAlias = !mAA.GetModRefInfo(inst, (MemoryLocation?)null).IsNone;
			bool mustLift = args.Remove(inst);
			if (!mustLift && mayAlias)
			{
				for (let location in locations)
					mustLift = mustLift || !mAA.GetModRefInfo(inst, location).IsNone;
				for (let call in calls)
					mustLift = mustLift || !mAA.GetModRefInfo(inst, (Instruction)call).IsNone;
			}
			if (!mustLift)
				continue;
			if (mayAlias)
			{
				if (mAA.GetModRefInfo(inst, loadLocation).IsMod)
					return false;
				if (let call = inst as CallBase)
				{
					if (!mAA.GetModRefInfo(target, (Instruction)call).IsNone)
						return false;
					calls.Add(call);
				}
				else if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store) || (inst.mOpcode == .VAArg))
				{
					let location = MemoryLocation.Get(inst);
					if (!mAA.GetModRefInfo(target, location).IsNone)
						return false;
					locations.Add(location);
				}
				else
					return false;
			}
			lifted.Add(inst);
			for (int i < inst.NumOperands)
			{
				if (!AddArg(inst.GetOperand(i)))
					return false;
			}
		}

		MemoryUseOrDef insertPoint = null;
		if (let access = mMemory.GetAccess(target))
			insertPoint = (.)access.mPrev;
		else
		{
			for (var inst = target.mPrev; insertPoint == null; inst = inst.mPrev)
				insertPoint = mMemory.GetAccess(inst);
		}
		for (int i = lifted.Count - 1; i >= 0; i--)
		{
			lifted[i].MoveBefore(target);
			if (let access = mMemory.GetAccess(lifted[i]))
			{
				mUpdater.MoveAfter(access, insertPoint);
				insertPoint = access;
			}
		}
		return true;
	}

	/// A store of what was just loaded is a copy.
	bool ProcessStoreOfLoad(MemoryInst store, MemoryInst load)
	{
		if (!load.IsSimpleAccess || !load.HasOneUse || (load.mParent != store.mParent))
			return false;
		let query = scope AAQuery(mAA, mEscapes);
		let type = load.mType;
		if (type.IsAggregate && mLibrary.Has(.Memcpy) && mLibrary.Has(.Memmove))
		{
			let loadLocation = MemoryLocation.Get(load);
			// The copy has to be made before the memory changes.
			Instruction place = store;
			for (Instruction inst = load.mNext; inst != store; inst = inst.mNext)
			{
				if (query.GetModRefInfo(inst, loadLocation).IsMod)
				{
					place = inst;
					break;
				}
			}
			if ((place == store) || MoveUp(store, place, load))
			{
				let mayOverlap = mAA.GetModRefInfo(store, loadLocation).IsMod;
				let builder = scope FoldingBuilder(place);
				let size = builder.TypeSize(mLayout.TypeStoreSize(type));
				let copy = builder.MemTransfer(mayOverlap ? "llvm.memmove" : "llvm.memcpy", store.Pointer, store.mAlign, load.Pointer, load.mAlign, size);
				copy.CopyMetadata(store, .DIAssignID);
				AddDef(copy, mMemory.GetAccess(store), true);
				Erase(store);
				Erase(load);
				mNextInst = copy;
				return true;
			}
		}

		// The store may take over the memory that a call fills for the load.
		let size = mLayout.TypeStoreSize(type);
		if (TryCallSlot(load, store, store.Pointer.StripPointerCasts(), load.Pointer.StripPointerCasts(), size, Math.Min(store.mAlign, load.mAlign), query,
			null))
		{
			Erase(store);
			Erase(load);
			return true;
		}

		let destAlloca = store.Pointer as AllocaInst, sourceAlloca = load.Pointer as AllocaInst;
		if ((destAlloca != null) && (sourceAlloca != null) && TryStackMove(load, store, destAlloca, sourceAlloca, size, query))
		{
			mNextInst = store.mNext;
			Erase(store);
			Erase(load);
			return true;
		}
		return false;
	}

	bool ProcessStore(MemoryInst store)
	{
		if (!store.IsSimpleAccess || (store.GetMetadata((.)MDKind.NonTemporal) != null))
			return false;
		let stored = store.GetOperand(0);
		if (mLayout.IsNonIntegralPointerType(stored.mType.ScalarType))
			return false;
		if (stored.OperatorOpcode == .Load)
			return ProcessStoreOfLoad(store, (.)stored);
		if (!mLibrary.Has(.Memset))
			return false;
		let byte = ValueTracking.IsBytewiseValue(stored, mLayout);
		if (byte == null)
			return false;
		if (let memset = TryMergeIntoMemSet(store, store.Pointer, byte))
		{
			mNextInst = memset;
			return true;
		}
		// An aggregate becomes a memset in any case, as other passes handle that better.
		if (!stored.mType.IsAggregate || stored.mType.IsScalable)
			return false;
		let builder = scope FoldingBuilder(store);
		let memset = builder.MemSet(store.Pointer, byte, builder.GetInt64(mLayout.StoreSize(stored.mType)), store.mAlign);
		memset.CopyMetadata(store, .DIAssignID);
		AddDef(memset, mMemory.GetAccess(store), false, false);
		Erase(store);
		mNextInst = memset;
		return true;
	}

	bool ProcessMemSet(CallBase memset)
	{
		if (!(Length(memset) is ConstantInt) || memset.IsVolatileMemIntrinsic)
			return false;
		let merged = TryMergeIntoMemSet(memset, Dest(memset), memset.GetOperand(1));
		if (merged == null)
			return false;
		mNextInst = merged;
		return true;
	}

	// Copies

	/// Lets a call write its result to where it is copied afterwards:
	///   call @func(..., src, ...); memcpy(dest, src, ...)  =>  call @func(..., dest, ...)
	/// The copy is one memcpy or a load and a store. Without a writer it is looked for in front of the load.
	bool TryCallSlot(Instruction load, Instruction store, Value dest, Value source, TypeSize size, uint64 destAlign, AAQuery query, CallBase writer)
	{
		if (size.IsScalable)
			return false;
		let sourceAlloca = source as AllocaInst;
		if (sourceAlloca == null)
			return false;
		let count = sourceAlloca.GetOperand(0) as ConstantInt;
		if ((count == null) || sourceAlloca.mAllocatedType.IsScalable)
			return false;
		let sourceSize = mLayout.AllocSize(sourceAlloca.mAllocatedType) &* count.ZExtValue;
		if (size.mSize < sourceSize)
			return false;

		var call = writer;
		if (call == null)
		{
			let clobber = mMemory.Walker.GetClobber(load, query) as MemoryUseOrDef;
			call = clobber?.mInst as CallBase;
		}
		if ((call == null) || (call.mOpcode != .Call) || IsLifetimeStart(call) || (call.mParent != store.mParent))
			return false;

		// The destination must not be touched from the call on.
		Instruction skippedStart = null;
		if (IsAccessedBetween(query, StoredLocation(store), mMemory.GetAccess(call), mMemory.GetAccess(store), &skippedStart))
			return false;
		// A lifetime that starts in between has to start before the call.
		if (skippedStart != null)
		{
			let object = skippedStart.GetOperand(0) as Instruction;
			if ((object != null) && (object.mParent == call.mParent) && call.ComesBefore(object))
				return false;
		}

		// The call may write more of it than the copy did, or write without the copy being reached.
		if (!AAResults.IsWritableObject(ValueTracking.GetUnderlyingObject(dest), ?)
			|| !Loads.IsDereferenceableAndAligned(dest, 1, APInt(64, size.mSize), mLayout, call, mAssumptions, mTree))
			return false;
		if (MayBeVisibleThroughUnwinding(dest, call, store))
			return false;
		let isAligned = sourceAlloca.mAlign <= destAlign;
		if (!isAligned && !(dest is AllocaInst))
			return false;

		// Nothing else may use the source.
		let users = scope List<Value>();
		for (let use in sourceAlloca.Uses)
			users.Add(use.mUser);
		while (!users.IsEmpty)
		{
			let user = users.PopBack();
			if (((user as Instruction)?.mOpcode ?? .Ret) == .AddrSpaceCast)
			{
				for (let use in user.Uses)
					users.Add(use.mUser);
				continue;
			}
			if (((user as CallBase)?.IsLifetimeMarker ?? false) || (user == call) || (user == load))
				continue;
			return false;
		}

		// If the call keeps the pointer, neither of the two may be used through it later.
		bool isCaptured = false;
		for (int i < call.mNumArgs)
			isCaptured |= (call.GetOperand(i).StripPointerCasts() == source) && (call.GetCaptureInfo(i) != 0);
		if (isCaptured)
		{
			let object = ValueTracking.GetUnderlyingObject(dest);
			if (!AAResults.IsIdentifiedFunctionLocal(object) || CaptureTracking.MayBeCapturedBefore(object, true, call, mTree, true).Anything)
				return false;
			let sourceLocation = MemoryLocation(sourceAlloca, .Precise(sourceSize));
			for (Instruction inst = call.mNext; inst != null; inst = inst.mNext)
			{
				let marker = inst as CallBase;
				if ((marker != null) && (marker.IntrinsicBase == "llvm.lifetime.end") && (marker.GetOperand(0) == sourceAlloca))
					break;
				if (inst.mOpcode == .Ret)
					break;
				if (inst == load)
					continue;
				if (!query.GetModRefInfo(inst, sourceLocation).IsNone || inst.IsTerminator)
					return false;
			}
		}

		bool moveGEP = false;
		if (!mTree.Dominates(dest, call))
		{
			let gep = dest as GetElementPtrInst;
			if ((gep == null) || !gep.HasAllConstantIndices || !mTree.Dominates(gep.GetOperand(0), call))
				return false;
			moveGEP = true;
		}

		// The call must not use the destination in another way.
		let destLocation = MemoryLocation(dest, .Precise(sourceSize));
		var effect = query.GetModRefInfo(call, destLocation);
		if (!effect.IsNone)
			effect = query.CallCapturesBefore(call, destLocation, mTree);
		if (!effect.IsNone)
			return false;

		// No casts between address spaces.
		if (source.mType != dest.mType)
			return false;
		for (int i < call.mNumArgs)
		{
			if ((call.GetOperand(i).StripPointerCasts() == source) && (source.mType != call.GetOperand(i).mType))
				return false;
		}
		bool changed = false;
		for (int i < call.mNumArgs)
		{
			if (call.GetOperand(i).StripPointerCasts() == source)
			{
				changed = true;
				call.SetOperand(i, dest);
			}
		}
		if (!changed)
			return false;

		if (!isAligned)
			((AllocaInst)dest).mAlign = sourceAlloca.mAlign;
		if (moveGEP)
			((Instruction)dest).MoveBefore(call);
		if (skippedStart != null)
		{
			skippedStart.MoveBefore(call);
			mUpdater.MoveBefore(mMemory.GetAccess(skippedStart), mMemory.GetAccess(call));
		}
		Local.CombineAAMetadata(call, load);
		if (load != store)
			Local.CombineAAMetadata(call, store);
		return true;
	}

	/// Copies from the source of the first copy instead of from its destination.
	bool ProcessCopyOfCopy(CallBase copy, CallBase first, AAQuery query)
	{
		if (first.IsVolatileMemIntrinsic)
			return false;
		// A self copy would come back as itself forever.
		if (query.IsMustAlias(Dest(first), Source(first)))
			return false;
		int64 forwardOffset = 0;
		if (Source(copy) != Dest(first))
		{
			let offset = Source(copy).GetPointerOffsetFrom(Dest(first), mLayout);
			if ((offset == null) || (offset.Value < 0))
				return false;
			forwardOffset = offset.Value;
		}

		var length = Length(copy);
		if ((forwardOffset != 0) || (Length(first) != length))
		{
			let firstLength = Length(first) as ConstantInt, copyLength = length as ConstantInt;
			if ((firstLength == null) || (copyLength == null))
				return false;
			if (firstLength.ZExtValue < copyLength.ZExtValue &+ (uint64)forwardOffset)
			{
				// What is behind the first copy may be left out if it is undefined.
				if (!OverreadsUndefContents(copy, first, query) || (firstLength.ZExtValue <= (uint64)forwardOffset))
					return false;
				length = length.Context.GetInt(length.mType, firstLength.ZExtValue - (uint64)forwardOffset);
			}
		}

		let builder = scope FoldingBuilder(copy);
		var source = Source(first);
		Instruction newSource = null;
		defer
		{
			if ((newSource != null) && !newSource.HasUses)
				Erase(newSource);
		}
		var sourceAlign = Align(first, 1);
		var location = MemoryLocation.GetForSource(first);
		if (Length(first) != length)
			location = location.WithSize(.Precise(((ConstantInt)length).ZExtValue));
		if (forwardOffset > 0)
		{
			let destOffset = RawDest(copy).GetPointerOffsetFrom(RawSource(first), mLayout);
			if ((destOffset != null) && (destOffset.Value == forwardOffset))
				source = Dest(copy);
			else
			{
				source = builder.PtrAdd(source, builder.GetInt64((.)forwardOffset), default, .InBounds | .NUSW);
				newSource = source as Instruction;
			}
			location = location.WithPtr(source);
			if (sourceAlign != 0)
				sourceAlign = SROAValues.CommonAlignment(sourceAlign, (.)forwardOffset);
		}

		if (IsWrittenBetween(query, location, mMemory.GetAccess(first), mMemory.GetAccess(copy)))
			return false;
		// A copy back to where the data came from.
		if (query.IsMustAlias(Dest(copy), source))
		{
			Erase(copy);
			return true;
		}
		bool mayOverlap = false;
		if (query.GetModRefInfo(copy, MemoryLocation.GetForSource(first)).IsMod)
		{
			// There is no memmove that is always expanded inline.
			if (IsForceInlined(copy))
				return false;
			mayOverlap = true;
		}
		let name = mayOverlap ? "llvm.memmove" : (IsForceInlined(copy) ? "llvm.memcpy.inline" : "llvm.memcpy");
		let newCopy = builder.MemTransfer(name, Dest(copy), Align(copy, 0), source, sourceAlign, length, copy.IsVolatileMemIntrinsic);
		newCopy.CopyMetadata(copy, .DIAssignID);
		AddDef(newCopy, mMemory.GetAccess(copy), true);
		Erase(copy);
		return true;
	}

	/// A memset whose start is overwritten by the copy only has to clear the rest.
	bool ProcessCopyOverMemSet(CallBase copy, CallBase memset, AAQuery query)
	{
		if (!query.IsMustAlias(Dest(memset), Dest(copy)))
			return false;
		var sourceSize = Length(copy);
		// Without this the same memset would come back again and again.
		if (!ValueTracking.IsKnownNonZero(sourceSize, SimplifyQuery(mLayout, mTree, mAssumptions, copy)))
			return false;
		if (query.GetModRefInfo(copy, MemoryLocation.GetForSource(copy)).IsMod)
			return false;
		if (IsAccessedBetween(query, MemoryLocation.GetForDest(memset), mMemory.GetAccess(memset), mMemory.GetAccess(copy)))
			return false;
		let dest = RawDest(copy);
		var destSize = Length(memset);
		if (MayBeVisibleThroughUnwinding(dest, memset, copy))
			return false;
		if (destSize == sourceSize)
		{
			Erase(memset);
			return true;
		}

		uint64 align = 1;
		let destAlign = Math.Max(Align(memset, 0), Align(copy, 0));
		if (destAlign > 1)
		{
			if (let size = sourceSize as ConstantInt)
				align = SROAValues.CommonAlignment(destAlign, size.ZExtValue);
		}
		let builder = scope FoldingBuilder(copy);
		builder.mLocation = memset.DebugLoc;
		if (destSize.mType != sourceSize.mType)
		{
			if (destSize.mType.BitWidth > sourceSize.mType.BitWidth)
				sourceSize = builder.Cast(.ZExt, sourceSize, destSize.mType);
			else
				destSize = builder.Cast(.ZExt, destSize, sourceSize.mType);
		}
		let isCovered = builder.Compare(.IULE, destSize, sourceSize);
		let difference = builder.Binary(.Sub, destSize, sourceSize);
		let length = builder.SelectWithUnknownProfile(isCovered, destSize.Context.GetNull(destSize.mType), difference, "memcpyopt");
		let newMemSet = builder.MemSet(builder.PtrAdd(dest, sourceSize), memset.GetOperand(1), length, align);
		AddDef(newMemSet, mMemory.GetAccess(copy), false);
		Erase(memset);
		return true;
	}

	/// Replaces a copy of what a memset wrote by another memset. The caller removes the copy.
	bool TryCopyToMemSet(CallBase copy, CallBase memset, AAQuery query)
	{
		let memsetSize = Length(memset);
		var copySize = Length(copy);
		int64 offset = 0;
		if (Source(copy) != Dest(memset))
		{
			let distance = Source(copy).GetPointerOffsetFrom(Dest(memset), mLayout);
			if ((distance == null) || (distance.Value < 0))
				return false;
			offset = distance.Value;
		}
		if ((offset != 0) || (memsetSize != copySize))
		{
			let memsetConst = memsetSize as ConstantInt, copyConst = copySize as ConstantInt;
			if ((memsetConst == null) || (copyConst == null) || (copyConst.ZExtValue &+ (uint64)offset > memsetConst.ZExtValue))
			{
				if (!OverreadsUndefContents(copy, memset, query))
					return false;
				if ((memsetConst != null) && (copyConst != null))
				{
					let set = memsetConst.ZExtValue;
					copySize = (offset == 0) ? memsetSize
						: copySize.Context.GetInt(copySize.mType, (set <= (uint64)offset) ? 0 : set - (uint64)offset);
				}
			}
		}
		let builder = scope FoldingBuilder(copy);
		let result = builder.MemSet(RawDest(copy), memset.GetOperand(1), copySize, Align(copy, 0));
		AddDef(result, mMemory.GetAccess(copy), true);
		return true;
	}

	/// What happens to an alloca, for TryStackMove. Fails if its provenance escapes or there are too many uses.
	bool TrackUses(AllocaInst alloca, AllocaInst sourceAlloca, delegate bool(Instruction user) onAccess, List<Instruction> markers,
		SetVector<Instruction> accesses, ref bool sourceNotFirst, ref bool addressCaptured)
	{
		const int cMaxUses = 100;
		let worklist = scope List<Instruction>();
		worklist.Add(alloca);
		let visited = scope HashSet<Use*>();
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (!mTree.Dominates(sourceAlloca, user))
					sourceNotFirst = true;
				if (visited.Count >= cMaxUses)
					return false;
				if (!visited.Add(use))
					continue;
				let info = CaptureTracking.GetUseKind(use, alloca);
				if (info.mUse.AnyProvenance)
					return false;
				addressCaptured |= (info.mUse & .Address) != .None;
				if (user.MayReadOrWriteMemory)
				{
					let call = user as CallBase;
					if ((call != null) && call.IsLifetimeMarker)
					{
						// The merged alloca lives everywhere.
						markers.Add(user);
						continue;
					}
					accesses.Add(user);
					if (!onAccess(user))
						return false;
				}
				if (info.mResult.Anything)
					worklist.Add(user);
			}
		}
		return true;
	}

	bool PostDominates(Instruction a, Instruction b)
	{
		if (a.mParent != b.mParent)
			return mPostTree.Dominates(a.mParent, b.mParent);
		return (a == b) || b.ComesBefore(a);
	}

	/// Merges two allocas when one is a copy of the other and they do not hold different values at any time. The copy is a
	/// load and a store, or one instruction for both. The caller removes it.
	bool TryStackMove(Instruction load, Instruction store, AllocaInst dest, AllocaInst source, TypeSize size, AAQuery query)
	{
		if (source.mType.AddressSpace != dest.mType.AddressSpace)
			return false;
		for (let alloca in AllocaInst[?](source, dest))
		{
			if (!alloca.GetAllocationSize(mLayout, let allocated) || (TypeSize(allocated, alloca.mAllocatedType.IsScalable) != size))
				return false;
		}
		if (!source.IsStatic || !dest.IsStatic)
			return false;

		let markers = scope List<Instruction>();
		let accesses = scope SetVector<Instruction>();
		bool sourceNotFirst = false, destCaptured = false, sourceCaptured = false;

		// The destination must not be used on a way to the copy.
		ModRefInfo destEffect = .NoModRef;
		let destLocation = MemoryLocation(dest, .Precise(size.mSize, size.IsScalable));
		let reached = scope List<BasicBlock>();
		bool OnDestAccess(Instruction user)
		{
			if (user == store)
				return true;
			let effect = query.GetModRefInfo(user, destLocation);
			destEffect |= effect;
			if (effect.IsNone)
				return true;
			if (user.mParent != store.mParent)
			{
				reached.Add(user.mParent);
				return true;
			}
			if (user.ComesBefore(store))
				return false;
			// Nothing leads back to the entry.
			if (!user.mParent.IsEntry)
				user.mParent.GetSuccessors(reached);
			return true;
		}
		if (!TrackUses(dest, source, scope => OnDestAccess, markers, accesses, ref sourceNotFirst, ref destCaptured))
			return false;
		if (!reached.IsEmpty && Reachability.FromMany(reached, store.mParent, null, mTree))
			return false;

		// Uses of the source must not conflict with those of the destination, unless they are over when the copy is made.
		let sourceLocation = MemoryLocation(source, .Precise(size.mSize, size.IsScalable));
		bool OnSourceAccess(Instruction user)
		{
			if ((user == load) || (user == store) || PostDominates(load, user))
				return true;
			let effect = query.GetModRefInfo(user, sourceLocation);
			return !((destEffect.IsMod && effect.IsRef) || (destEffect.IsRef && effect.IsMod));
		}
		if (!TrackUses(source, source, scope => OnSourceAccess, markers, accesses, ref sourceNotFirst, ref sourceCaptured))
			return false;
		// Their addresses could be compared.
		if (destCaptured && sourceCaptured)
			return false;

		if (sourceNotFirst)
			source.MoveBefore(source.mParent.FirstInsertionPoint, false, true);
		source.mAlign = Math.Max(source.mAlign, dest.mAlign);
		dest.ReplaceAllUsesWith(source);
		Erase(dest);
		source.DropMetadataExcept();
		for (let marker in markers)
			Erase(marker);
		// Two accesses that did not alias may do so now.
		for (let inst in accesses)
		{
			for (let kind in MDKind[?](.AliasScope, .NoAlias, .TBAA, .TBAAStruct))
				inst.SetMetadata((.)kind, null);
		}
		return true;
	}

	bool IsZeroSize(Value size)
	{
		var value = size;
		if (let inst = size as Instruction)
			value = InstructionSimplify.Simplify(inst, SimplifyQuery(mLayout, inst)) ?? size;
		let constant = value as Constant;
		return (constant != null) && ((constant is UndefValue) || constant.IsNullValue);
	}

	bool ProcessMemCpy(CallBase copy)
	{
		if (copy.IsVolatileMemIntrinsic)
			return false;
		if ((Source(copy) == Dest(copy)) || IsZeroSize(Length(copy)))
		{
			mNextInst = mNextInst?.mNext;
			Erase(copy);
			return true;
		}
		let access = mMemory.GetAccess(copy);
		// The copy may be in dead code that has no accesses.
		if (access == null)
			return false;

		// Constant memory that repeats one byte.
		if (let global = Source(copy) as GlobalVariable)
		{
			if (global.mIsConstant && global.HasDefinitiveInitializer)
			{
				if (let byte = ValueTracking.IsBytewiseValue(global.Initializer, mLayout))
				{
					let memset = scope FoldingBuilder(copy).MemSet(RawDest(copy), byte, Length(copy), Align(copy, 0));
					AddDef(memset, access, true);
					Erase(copy);
					return true;
				}
			}
		}

		let query = scope AAQuery(mAA, mEscapes);
		let clobber = access.Defining;
		let destClobber = mMemory.Walker.GetClobber(clobber, MemoryLocation.GetForDest(copy), query) as MemoryDef;
		if ((destClobber != null) && (destClobber.mBlock == copy.mParent) && (destClobber.mInst != null))
		{
			if (let memset = InstCast.AsMemSetInst(destClobber.mInst))
			{
				if (ProcessCopyOverMemSet(copy, memset, query))
					return true;
			}
		}

		let sourceClobber = mMemory.Walker.GetClobber(clobber, MemoryLocation.GetForSource(copy), query) as MemoryDef;
		if (sourceClobber != null)
		{
			if (let writer = sourceClobber.mInst as CallBase)
			{
				let size = Length(copy) as ConstantInt;
				if ((size != null) && (writer.mOpcode == .Call)
					&& TryCallSlot(copy, copy, Dest(copy), Source(copy), .(size.ZExtValue), Math.Max(Align(copy, 0), 1), query, writer))
				{
					Erase(copy);
					return true;
				}
				if (InstCast.IsMemCpyInst(writer) && ProcessCopyOfCopy(copy, writer, query))
					return true;
				if (InstCast.IsMemSetInst(writer) && TryCopyToMemSet(copy, writer, query))
				{
					Erase(copy);
					return true;
				}
			}
			if (HasUndefContents(Source(copy), sourceClobber))
			{
				Erase(copy);
				return true;
			}
		}

		let destAlloca = Dest(copy) as AllocaInst, sourceAlloca = Source(copy) as AllocaInst;
		let length = Length(copy) as ConstantInt;
		if ((destAlloca == null) || (sourceAlloca == null) || (length == null))
			return false;
		if (!TryStackMove(copy, copy, destAlloca, sourceAlloca, .(length.ZExtValue), query))
			return false;
		mNextInst = copy.mNext;
		Erase(copy);
		return true;
	}

	/// Whether a memmove within an object only copies bytes that a memset made equal.
	bool MovesWithinMemSet(CallBase move)
	{
		let access = mMemory.GetAccess(move);
		if (access == null)
			return false;
		let location = MemoryLocation.GetForSource(move);
		if (!GEPOperator.Match(Source(move), let gep))
			return false;
		var offset = APInt(mLayout.IndexBits(gep.mUser.mType.AddressSpace), 0);
		if ((gep.Pointer != Dest(move)) || !location.mSize.HasValue || !gep.AccumulateConstantOffset(mLayout, ref offset) || offset.IsNegative)
			return false;
		let moved = location.mSize.Value;
		let whole = MemoryLocation(Dest(move), .Precise(offset.ZExtValue + moved));
		let query = scope AAQuery(mAA);
		let clobber = mMemory.Walker.GetClobber(access.Defining, whole, query) as MemoryDef;
		let memset = (clobber?.mInst != null) ? InstCast.AsMemSetInst(clobber.mInst) : null;
		if (memset == null)
			return false;
		let length = Length(memset) as ConstantInt;
		return (length != null) && (length.ZExtValue >= moved) && query.IsMustAlias(Dest(memset), Dest(move));
	}

	bool ProcessMemMove(CallBase move)
	{
		if (mAA.GetModRefInfo(move, MemoryLocation.GetForSource(move)).IsMod)
		{
			if (move.IsVolatileMemIntrinsic || !MovesWithinMemSet(move))
				return false;
			mNextInst = mNextInst?.mNext;
			Erase(move);
			return true;
		}
		// Without overlap it is a memcpy.
		let callee = Intrinsic.Get("llvm.memcpy").Declare(move.Module, RawDest(move).mType, RawSource(move).mType, Length(move).mType);
		move.SetOperand(move.NumOperands - 1, callee);
		move.mFunctionType = callee.mValueType;
		return true;
	}

	// Arguments

	/// The copy that filled the memory at location before the call, if it can be read from its source instead.
	CallBase FindCopyForArgument(CallBase call, MemoryUseOrDef access, MemoryLocation location, AAQuery query)
	{
		let clobber = mMemory.Walker.GetClobber(access.Defining, location, query) as MemoryDef;
		let copy = (clobber?.mInst != null) ? InstCast.AsMemCpyInst(clobber.mInst) : null;
		return ((copy != null) && !copy.IsVolatileMemIntrinsic) ? copy : null;
	}

	/// Passes the source of a copy by value instead of the copy.
	bool ProcessByValArgument(CallBase call, int index)
	{
		let argument = call.GetOperand(index);
		let type = (call.mAttributes.GetParam(index)?.Get(.ByVal) ?? call.CalledFunction.mAttributes.GetParam(index).Get(.ByVal)).mType;
		let size = mLayout.AllocSize(type);
		let access = mMemory.GetAccess(call);
		if (access == null)
			return false;
		let query = scope AAQuery(mAA, mEscapes);
		let copy = FindCopyForArgument(call, access, .(argument, .Precise(size)), query);
		if ((copy == null) || (argument.StripPointerCasts() != Dest(copy)))
			return false;
		let length = Length(copy) as ConstantInt;
		if ((length == null) || (length.ZExtValue < size) || type.IsScalable)
			return false;
		// Without an alignment the target decides, and nobody knows here.
		let align = Align(call, index);
		if (align == 0)
			return false;
		if ((Align(copy, 1) < align) && (Local.GetOrEnforceKnownAlignment(Source(copy), align, mLayout, call, mAssumptions, mTree) < align))
			return false;
		if ((Source(copy).mType != argument.mType)
			|| IsWrittenBetween(query, MemoryLocation.GetForSource(copy), mMemory.GetAccess(copy), access))
			return false;
		Local.CombineAAMetadata(call, copy);
		call.SetOperand(index, Source(copy));
		return true;
	}

	/// The same for arguments that the call only reads and does not keep.
	bool ProcessImmutableArgument(CallBase call, int index)
	{
		let query = scope AAQuery(mAA, mEscapes);
		let argument = call.GetOperand(index);
		if (call.GetCaptureInfo(index) != 0)
			return false;
		// The memory must not change in another way during the call.
		if (!call.ParamHasAttr(index, .NoAlias) && query.GetModRefInfo(call, MemoryLocation.GetBeforeOrAfter(argument)).IsMod)
			return false;
		let alloca = argument.StripPointerCasts() as AllocaInst;
		if ((alloca == null) || alloca.mAllocatedType.IsScalable)
			return false;
		if (!alloca.GetAllocationSize(mLayout, let size))
			return false;
		let access = mMemory.GetAccess(call);
		if (access == null)
			return false;
		let copy = FindCopyForArgument(call, access, .(argument, .Precise(size)), query);
		if ((copy == null) || (alloca != Dest(copy)) || (Source(copy).mType != argument.mType))
			return false;
		let length = Length(copy) as ConstantInt;
		if ((length == null) || (length.ZExtValue != size))
			return false;
		let align = alloca.mAlign;
		if ((Math.Max(Align(copy, 1), 1) < align) && (Local.GetOrEnforceKnownAlignment(Source(copy), align, mLayout, call, mAssumptions, mTree) < align))
			return false;
		if (IsWrittenBetween(query, MemoryLocation.GetForSource(copy), mMemory.GetAccess(copy), access))
			return false;
		if (query.GetModRefInfo(call, MemoryLocation.GetForSource(copy)).IsMod)
			return false;
		Local.CombineAAMetadata(call, copy);
		call.SetOperand(index, Source(copy));
		return true;
	}
}
