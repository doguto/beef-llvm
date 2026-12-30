// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SROA.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Replaces parts of stack memory by smaller allocas, and those by values. The files SROA*.bf hold the steps: finding
/// the slices, choosing types, rewriting accesses, and moving accesses across phi nodes and selects.
class SROA
{
	public readonly DataLayout mLayout;
	IRFunction mFunc;
	Context mContext;
	DominatorTree mTree;
	AssumptionCache mAssumptions;
	bool mPreserveCFG;
	bool mTreeOutdated;

	/// Allocas to look at.
	public SetVector<AllocaInst> mWorklist = new .() ~ delete _;
	/// Allocas to look at once others are promoted.
	public SetVector<AllocaInst> mPostPromotionWorklist = new .() ~ delete _;
	SetVector<AllocaInst> mPromotable = new .() ~ delete _;

	/// The list may hold instructions that are gone, the set does not.
	List<Instruction> mDeadList = new .() ~ delete _;
	HashSet<Instruction> mDead = new .() ~ delete _;

	SetVector<PHINode> mPhis = new .() ~ delete _;
	List<Instruction> mSelects = new .() ~ delete _;
	Dictionary<Instruction, List<SelectAccess>> mSelectAccesses = new .() ~ DeleteDictionaryAndValues!(_);

	public this(IRFunction func, DominatorTree tree, AssumptionCache assumptions, bool preserveCFG)
	{
		mFunc = func;
		mLayout = func.mModule.mDataLayout;
		mContext = func.Context;
		mTree = tree;
		mAssumptions = assumptions;
		mPreserveCFG = preserveCFG;
	}

	public void AddDead(Instruction inst)
	{
		if (mDead.Add(inst))
			mDeadList.Add(inst);
	}

	public bool Run(out bool changedCFG)
	{
		changedCFG = false;
		let entry = mFunc.mFirst;
		for (let inst in entry.Instructions)
		{
			let alloca = inst as AllocaInst;
			if (alloca == null)
				continue;
			if (alloca.mAllocatedType.IsScalable && PromoteMem2Reg.IsPromotable(alloca))
				mPromotable.Add(alloca);
			else
				mWorklist.Add(alloca);
		}

		bool changed = false;
		let deleted = scope List<AllocaInst>();
		repeat
		{
			while (!mWorklist.IsEmpty)
			{
				changed |= RunOnAlloca(mWorklist.PopBack(), ref changedCFG);
				changed |= DeleteDead(deleted);
				for (let alloca in deleted)
				{
					mWorklist.Remove(alloca);
					mPostPromotionWorklist.Remove(alloca);
					mPromotable.Remove(alloca);
				}
				deleted.Clear();
			}
			changed |= Promote();
			Swap!(mWorklist, mPostPromotionWorklist);
		}
		while (!mWorklist.IsEmpty);
		UpdateTree();

		if (changed && DebugInfo.IsAssignmentTrackingEnabled(mFunc.mModule))
		{
			let ids = DebugInfo.GetLinkedIDs(mFunc, .. scope .());
			for (let block in mFunc.Blocks)
				BasicBlockUtils.RemoveRedundantDbgRecords(block, ids);
		}
		return changed;
	}

	void UpdateTree()
	{
		if (mTreeOutdated)
			mTree.Recalculate(mFunc);
		mTreeOutdated = false;
	}

	bool Promote()
	{
		if (mPromotable.IsEmpty)
			return false;
		UpdateTree();
		PromoteMem2Reg.Promote(mPromotable.mItems, mTree, mAssumptions);
		mPromotable.Clear();
		return true;
	}

	bool DeleteDead(List<AllocaInst> deleted)
	{
		bool changed = false;
		let operands = scope List<Instruction>();
		while (!mDeadList.IsEmpty)
		{
			let inst = mDeadList.PopBack();
			if (!mDead.Remove(inst))
				continue;
			if (let alloca = inst as AllocaInst)
			{
				deleted.Add(alloca);
				for (let record in DebugInfo.FindUsers(alloca, .. scope .()))
				{
					if (record.IsDeclare)
						record.EraseFromParent();
				}
			}
			DebugInfo.DeleteAssignMarkers(inst);
			if (!inst.mType.IsVoid)
				inst.ReplaceAllUsesWith(mContext.GetUndef(inst.mType));
			operands.Clear();
			for (int i < inst.NumOperands)
			{
				if (let operand = inst.GetOperand(i) as Instruction)
					operands.Add(operand);
			}
			inst.DropAllReferences();
			for (let operand in operands)
			{
				if (Local.IsTriviallyDead(operand))
					AddDead(operand);
			}
			inst.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	void ClobberUse(Use* use)
	{
		let old = use.mValue as Instruction;
		if (old == null)
			return;
		use.Set(mContext.GetPoison(old.mType));
		if (Local.IsTriviallyDead(old))
			AddDead(old);
	}

	/// Accesses to protected fields with different discriminators must not become one variable.
	static bool HasMixedDiscriminators(AllocaSlices slices)
	{
		let partition = scope Partition(slices);
		while (partition.Next())
		{
			bool found = false, mixed = false;
			Value discriminator = null;
			void Check(Slice slice)
			{
				let call = slice.User as CallBase;
				if ((call != null) && call.IsLifetimeMarker)
					return;
				if (!found)
					discriminator = slice.mDiscriminator;
				found = true;
				mixed |= discriminator != slice.mDiscriminator;
			}
			for (let slice in partition.Slices)
				Check(slice);
			for (let slice in partition.mTails)
				Check(slice);
			if (mixed)
				return true;
		}
		return false;
	}

	bool RunOnAlloca(AllocaInst alloca, ref bool changedCFG)
	{
		if (!alloca.HasUses)
		{
			alloca.EraseFromParent();
			return true;
		}
		let type = alloca.mAllocatedType;
		if (alloca.IsArrayAllocation || !type.IsSized || type.IsScalable || (mLayout.AllocSize(type) == 0))
			return false;
		bool changed = scope SROAAggregates(mLayout, mContext).Rewrite(alloca);

		let slices = scope AllocaSlices(mLayout, alloca);
		if (slices.mEscaped)
			return changed;
		if (slices.mEscapedReadOnly)
		{
			PropagateStoredValues(alloca, slices);
			return true;
		}
		if (!slices.mProtectedFieldUsers.IsEmpty && HasMixedDiscriminators(slices))
			return changed;

		for (let user in slices.mDeadUsers)
		{
			for (int i < user.NumOperands)
				ClobberUse(&user.mOperands[i]);
			if (!user.mType.IsVoid)
				user.ReplaceAllUsesWith(mContext.GetPoison(user.mType));
			AddDead(user);
			changed = true;
		}
		for (let use in slices.mDeadOperands)
		{
			ClobberUse(use);
			changed = true;
		}
		for (let user in slices.mProtectedFieldUsers)
		{
			user.ReplaceAllUsesWith(user.GetOperand(0));
			AddDead(user);
			changed = true;
		}
		if (slices.mSlices.IsEmpty)
			return changed;

		changed |= SplitAlloca(alloca, slices);
		while (!mPhis.IsEmpty)
			SROASpeculation.SpeculatePhi(mPhis.PopBack());
		while (!mSelects.IsEmpty)
		{
			let select = mSelects.PopBack();
			let accesses = mSelectAccesses.GetAndRemove(select).Value.value;
			defer delete accesses;
			mDead.Remove(select);
			if (SROASpeculation.RewriteSelect(select, accesses))
				changedCFG = mTreeOutdated = true;
		}
		return changed;
	}

	// Escaped, but only to readers

	class Propagator : LoadAndStorePromoter
	{
		IRType mType;

		public this(Span<Instruction> accesses, SSAUpdater updater, IRType type) : base(accesses, updater)
		{
			mType = type;
		}

		protected override bool ShouldDelete(Instruction inst) => inst.mOpcode == .Load;
		protected override Value GetValueForAlloca(AllocaInst alloca) => alloca.Context.GetUndef(mType);
	}

	/// The memory must stay, but loads of parts that are always accessed as a whole can use the values stored.
	void PropagateStoredValues(AllocaInst alloca, AllocaSlices slices)
	{
		bool valid = true;
		IRType type = null;
		uint64 begin = 0, end = 0;
		let accesses = scope List<Instruction>();
		void Flush()
		{
			if (valid && !accesses.IsEmpty)
			{
				accesses.Add(alloca);
				let updater = scope SSAUpdater();
				scope Propagator(accesses, updater, type).Run(accesses);
			}
		}
		for (let slice in slices.mSlices)
		{
			let user = slice.User;
			let call = user as CallBase;
			if ((call != null) && call.IsAssumeLike)
				continue;
			if (slice.mBegin >= end)
			{
				Flush();
				valid = true;
				type = null;
				accesses.Clear();
				begin = slice.mBegin;
				end = slice.mEnd;
			}
			else if ((slice.mBegin != begin) || (slice.mEnd != end))
			{
				valid = false;
				end = Math.Max(end, slice.mEnd);
				continue;
			}
			let access = user as MemoryInst;
			if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)))
			{
				valid = false;
				continue;
			}
			if (!access.IsSimpleAccess || ((type != null) && (access.AccessType != type)))
				valid = false;
			type = access.AccessType;
			accesses.Add(access);
		}
		Flush();
	}

	// Splitting loads and stores ahead of their partitions

	class SplitOffsets
	{
		public Slice mSlice;
		/// Where parts end, relative to the slice, except for the last one.
		public List<uint64> mSplits = new .() ~ delete _;

		public int NumParts => mSplits.Count + 1;
		public uint64 GetStart(int part) => (part == 0) ? 0 : mSplits[part - 1];
		public uint64 GetEnd(int part) => (part < mSplits.Count) ? mSplits[part] : mSlice.mEnd - mSlice.mBegin;
		public uint64 GetSize(int part) => GetEnd(part) - GetStart(part);

		public bool HasSameSplits(SplitOffsets other)
		{
			if (mSplits.Count != other.mSplits.Count)
				return false;
			for (int i < mSplits.Count)
			{
				if (mSplits[i] != other.mSplits[i])
					return false;
			}
			return true;
		}
	}

	static bool IsOnlyStored(MemoryInst load)
	{
		for (let use in load.Uses)
		{
			let store = use.mUser as MemoryInst;
			if ((store == null) || (store.mOpcode != .Store) || !store.IsSimpleAccess)
				return false;
		}
		return true;
	}

	static MemoryInst GetStoredLoad(MemoryInst store)
	{
		let load = store.GetOperand(0) as MemoryInst;
		return ((load != null) && (load.mOpcode == .Load)) ? load : null;
	}

	Value GetPartPointer(FoldingBuilder builder, Value pointer, uint64 offset) =>
		SROARewriter.GetAdjustedPointer(builder, pointer, APInt(mLayout.IndexBits(pointer.mType.AddressSpace), offset), pointer.mType,
			scope $"{pointer.Name}.");

	MemoryInst LoadPart(FoldingBuilder builder, MemoryInst load, uint64 offset, uint64 size)
	{
		let result = builder.Load(mContext.GetInt((int)size * 8), GetPartPointer(builder, load.Pointer, offset),
			SROAValues.CommonAlignment(load.mAlign, offset), load.Name);
		result.CopyMetadata(load, .MemParallelLoopAccess, .AccessGroup);
		return result;
	}

	/// The alloca at the other end of a copy may be split further now.
	void RevisitOther(Value pointer, HashSet<AllocaInst> resplit)
	{
		if (let alloca = pointer as AllocaInst)
		{
			resplit.Add(alloca);
			mWorklist.Add(alloca);
		}
		else if (let alloca = pointer.StripInBoundsOffsets() as AllocaInst)
			mWorklist.Add(alloca);
	}

	/// Copies made of an integer load and stores of its value are split into one load and store for each partition, which
	/// avoids shifts and masks.
	bool PresplitLoadsAndStores(AllocaInst alloca, AllocaSlices slices)
	{
		var loads = scope List<MemoryInst>();
		var stores = scope List<MemoryInst>();
		let splits = scope Dictionary<Instruction, SplitOffsets>();
		defer { for (let item in splits.Values) delete item; }
		let unsplittable = scope HashSet<MemoryInst>();
		let partition = scope Partition(slices);
		while (partition.Next())
		{
			for (let slice in partition.Slices)
			{
				let access = slice.User as MemoryInst;
				if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)))
					continue;
				if (!slice.mSplittable || (slice.mEnd <= partition.mEnd))
				{
					let load = (access.mOpcode == .Load) ? access : GetStoredLoad(access);
					if (load != null)
						unsplittable.Add(load);
					continue;
				}
				if (access.mOpcode == .Load)
				{
					if (!IsOnlyStored(access))
					{
						unsplittable.Add(access);
						continue;
					}
					loads.Add(access);
				}
				else
				{
					let load = GetStoredLoad(access);
					if ((slice.mUse.OperandIndex != 1) || (load == null) || !load.IsSimpleAccess)
						continue;
					stores.Add(access);
				}
				let item = new SplitOffsets() { mSlice = slice };
				item.mSplits.Add(partition.mEnd - slice.mBegin);
				splits[access] = item;
			}
			for (let slice in partition.mTails)
			{
				if (splits.TryGetValue(slice.User, let item) && (slice.mEnd > partition.mEnd))
					item.mSplits.Add(partition.mEnd - slice.mBegin);
			}
		}

		// Both ends of a copy inside the alloca must be split at the same places.
		stores.RemoveAll(scope (store) =>
			{
				let load = GetStoredLoad(store);
				if (unsplittable.Contains(load))
					return true;
				if (!splits.TryGetValue(load, let item) || item.HasSameSplits(splits[store]))
					return false;
				unsplittable.Add(load);
				return true;
			});
		stores.RemoveAll(scope (store) => unsplittable.Contains(GetStoredLoad(store)));
		loads.RemoveAll(scope (load) => unsplittable.Contains(load));
		if (loads.IsEmpty && stores.IsEmpty)
			return false;

		let builder = scope FoldingBuilder(mContext);
		let resplit = scope HashSet<AllocaInst>();
		let splitLoads = scope Dictionary<MemoryInst, List<MemoryInst>>();
		defer { for (let list in splitLoads.Values) delete list; }
		let newSlices = scope List<(uint64 mBegin, uint64 mEnd, Use* mUse)>();
		for (let load in loads)
		{
			let item = splits[load];
			let parts = new List<MemoryInst>();
			splitLoads[load] = parts;
			builder.SetInsertPoint(load);
			for (int i < item.NumParts)
			{
				let part = LoadPart(builder, load, item.GetStart(i), item.GetSize(i));
				parts.Add(part);
				newSlices.Add((item.mSlice.mBegin + item.GetStart(i), item.mSlice.mBegin + item.GetEnd(i), &part.mOperands[0]));
			}
			for (let use in load.Uses)
			{
				let store = (MemoryInst)use.mUser;
				// Stores to this alloca come later.
				if (!stores.IsEmpty && splits.ContainsKey(store))
					continue;
				let pointer = store.Pointer;
				builder.SetInsertPoint(store);
				let tags = AAMDNodes(store);
				for (int i < parts.Count)
				{
					let offset = item.GetStart(i);
					let part = builder.Store(parts[i], GetPartPointer(builder, pointer, offset), SROAValues.CommonAlignment(store.mAlign, offset));
					part.CopyMetadata(store, .MemParallelLoopAccess, .AccessGroup, .DIAssignID);
					if (!tags.IsEmpty)
						tags.AdjustForAccess(offset, parts[i].mType, mLayout).ApplyTo(part);
				}
				RevisitOther(pointer, resplit);
				AddDead(store);
			}
			AddDead(load);
			item.mSlice.mUse = null;
		}

		for (let store in stores)
		{
			let load = GetStoredLoad(store);
			let item = splits[store];
			let known = splitLoads.TryGetValue(load, let parts);
			for (int i < item.NumParts)
			{
				let offset = item.GetStart(i);
				MemoryInst part;
				if (known)
					part = parts[i];
				else
				{
					builder.SetInsertPoint(load);
					part = LoadPart(builder, load, offset, item.GetSize(i));
				}
				builder.SetInsertPoint(store);
				let partStore = builder.Store(part, GetPartPointer(builder, store.Pointer, offset), SROAValues.CommonAlignment(store.mAlign, offset));
				partStore.CopyMetadata(store, .MemParallelLoopAccess, .AccessGroup);
				newSlices.Add((item.mSlice.mBegin + offset, item.mSlice.mBegin + item.GetEnd(i), &partStore.mOperands[1]));
			}
			if (!known)
				RevisitOther(load.Pointer, resplit);
			// Other users keep the load.
			if (load.HasOneUse)
				AddDead(load);
			AddDead(store);
			item.mSlice.mUse = null;
		}

		for (let (begin, end, use) in newSlices)
			slices.Add(begin, end, use, false);
		slices.RemoveDeadAndSort();
		for (let other in resplit)
			mPromotable.Remove(other);
		return true;
	}

	// Partitions

	/// The type that all loads and stores of the whole partition use, or null, and the widest integer among them.
	static void FindCommonType(Partition partition, out IRType common, out IRType widest)
	{
		common = null;
		widest = null;
		bool isCommon = true;
		if (partition.IsEmpty)
			return;
		let begin = partition.Slices[0].mBegin;
		for (let slice in partition.Slices)
		{
			let user = slice.User;
			if ((user is CallBase) || (slice.mBegin != begin) || (slice.mEnd != partition.mEnd))
				continue;
			IRType type = null;
			if ((user.mOpcode == .Load) || (user.mOpcode == .Store))
				type = ((MemoryInst)user).AccessType;
			if ((type != null) && type.IsInteger)
			{
				// Wider or uneven integers say nothing about the memory.
				if ((type.BitWidth % 8 != 0) || ((uint64)type.BitWidth / 8 > partition.mEnd - begin))
					continue;
				if ((widest == null) || (widest.BitWidth < type.BitWidth))
					widest = type;
			}
			if ((type == null) || ((common != null) && (common != type)))
				isCommon = false;
			else
				common = type;
		}
		if (!isCommon)
			common = null;
	}

	/// Chooses the type of a partition's alloca, and whether to treat it as an integer or as the vector returned.
	IRType SelectType(Partition partition, AllocaInst alloca, out bool asInteger, out IRType vectorType)
	{
		asInteger = false;
		let vector = SROAValues.GetViableVector(partition, mLayout, mFunc.VScaleValue);
		vectorType = vector;
		if ((vector != null) && vector.ElementType.IsFloatingPoint && (vector.NumElements > 1))
			return vector;
		let size = partition.Size;
		FindCommonType(partition, let common, let widest);
		if ((common != null) && !common.IsScalable && (mLayout.AllocSize(common) >= size))
		{
			if (vector != null)
				return vector;
			asInteger = SROAValues.IsIntegerWideningViable(partition, common, mLayout);
			return common;
		}
		let widestFits = (widest != null) && (mLayout.AllocSize(widest) >= size);
		let isLegal = (size < 0x10000000) && mLayout.IsLegalInteger((int)size * 8);
		var part = SROAAggregates.GetTypePartition(mLayout, alloca.mAllocatedType, partition.mBegin, size);
		if (part != null)
		{
			if (part.IsArray && part.ElementType.IsInteger && isLegal)
				part = mContext.GetInt((int)size * 8);
			if (SROAValues.IsIntegerWideningViable(partition, part, mLayout))
			{
				asInteger = true;
				vectorType = null;
				return part;
			}
			if (vector != null)
				return vector;
			if (widestFits && SROAValues.IsIntegerWideningViable(partition, widest, mLayout))
			{
				asInteger = true;
				return widest;
			}
			return part;
		}
		vectorType = null;
		if (widestFits)
			return widest;
		return isLegal ? mContext.GetInt((int)size * 8) : mContext.GetArray(mContext.Int8Type, size);
	}

	/// Makes an alloca for the partition and rewrites its uses. Returns null when it stays part of the old one.
	AllocaInst RewritePartition(AllocaInst alloca, AllocaSlices slices, Partition partition)
	{
		let type = SelectType(partition, alloca, let asInteger, let vectorType);
		var newAlloca = alloca;
		if ((type != alloca.mAllocatedType) || (partition.mBegin != 0))
		{
			let align = SROAValues.CommonAlignment(alloca.mAlign, partition.mBegin);
			newAlloca = new AllocaInst(alloca.mType, type, mContext.GetInt(mContext.Int32Type, 1),
				(align <= mLayout.ABIAlign(type)) ? mLayout.PreferredAlign(type) : align);
			newAlloca.InsertBefore(alloca);
			mFunc.mSymbols.SetName(newAlloca, scope $"{alloca.Name}.sroa.{partition.mFirst}");
			newAlloca.DebugLoc = alloca.DebugLoc;
		}

		let oldPostPromotion = mPostPromotionWorklist.Count;
		let rewriter = scope SROARewriter(this, alloca, newAlloca, partition.mBegin, partition.mEnd, asInteger, vectorType);
		bool promotable = true;
		let merged = scope List<Instruction>();
		if (rewriter.RewriteMerge(partition, merged))
		{
			for (let inst in merged)
				AddDead(inst);
		}
		else
		{
			for (let slice in partition.mTails)
				promotable &= rewriter.Rewrite(slice);
			for (let slice in partition.Slices)
				promotable &= rewriter.Rewrite(slice);
		}

		bool speculatable = true;
		for (let phi in rewriter.mPhis)
			speculatable = speculatable && SROASpeculation.IsSafePhi(phi);
		let accesses = scope List<List<SelectAccess>>();
		for (let select in rewriter.mSelects)
		{
			if (!speculatable)
				break;
			accesses.Add(new .());
			speculatable = SROASpeculation.FindSelectAccesses(select, mPreserveCFG, accesses.Back);
		}
		if (!promotable || !speculatable)
		{
			ClearAndDeleteItems!(accesses);
			while (mPostPromotionWorklist.Count > oldPostPromotion)
				mPostPromotionWorklist.PopBack();
			if (newAlloca == alloca)
				return null;
			// Another round may find more to split.
			mWorklist.Add(newAlloca);
			return newAlloca;
		}

		for (let use in slices.mDeadIfPromotable)
		{
			let old = use.mValue as Instruction;
			((CallBase)use.mUser).DropUse(use);
			if ((old != null) && Local.IsTriviallyDead(old))
				AddDead(old);
		}
		if (rewriter.mPhis.IsEmpty && rewriter.mSelects.IsEmpty)
		{
			mPromotable.Add(newAlloca);
			return newAlloca;
		}
		for (let phi in rewriter.mPhis)
			mPhis.Add(phi);
		for (int i < rewriter.mSelects.Count)
		{
			let select = rewriter.mSelects[i];
			if (mSelectAccesses.TryAdd(select, accesses[i]))
				mSelects.Add(select);
			else
				delete accesses[i];
		}
		// Without the phi nodes and selects it can be promoted.
		mWorklist.Add(newAlloca);
		return newAlloca;
	}

	/// Splitting an access where no other one ends gains nothing.
	void MakeCrossingAccessesUnsplittable(AllocaSlices slices, uint64 allocaSize)
	{
		const uint64 cMaxTracked = 1024;
		let track = allocaSize <= cMaxTracked;
		// Whether slices cross an offset.
		let crossed = scope bool[track ? (int)allocaSize + 1 : 0];
		if (track)
		{
			for (let slice in slices.mSlices)
			{
				for (uint64 i = slice.mBegin + 1; (i < slice.mEnd) && (i < allocaSize); i++)
					crossed[(int)i] = true;
			}
		}
		bool sorted = true;
		for (let slice in slices.mSlices)
		{
			if (!slice.mSplittable)
				continue;
			let keep = track ? ((slice.mBegin > allocaSize) || !crossed[(int)slice.mBegin]) && ((slice.mEnd > allocaSize) || !crossed[(int)slice.mEnd]) :
				(slice.mBegin == 0) && (slice.mEnd >= allocaSize);
			if (keep || ((slice.User.mOpcode != .Load) && (slice.User.mOpcode != .Store)))
				continue;
			slice.mSplittable = false;
			sorted = false;
		}
		if (!sorted)
			slices.RemoveDeadAndSort();
	}

	bool SplitAlloca(AllocaInst alloca, AllocaSlices slices)
	{
		bool changed = PresplitLoadsAndStores(alloca, slices);
		MakeCrossingAccessesUnsplittable(slices, mLayout.AllocSize(alloca.mAllocatedType));

		let parts = scope List<(AllocaInst mAlloca, DIFragment mBits)>();
		let partition = scope Partition(slices);
		while (partition.Next())
		{
			let newAlloca = RewritePartition(alloca, slices, partition);
			if (newAlloca == null)
				continue;
			changed = true;
			// Allocas may be larger than the partition, but the rest means nothing.
			if (newAlloca != alloca)
				parts.Add((newAlloca, .(Math.Min(mLayout.SizeInBits(newAlloca.mAllocatedType), partition.Size * 8), partition.mBegin * 8)));
		}

		let records = DebugInfo.FindUsers(alloca, .. scope .());
		for (let record in records)
		{
			if (record.IsDeclare)
				MigrateRecord(record, alloca, parts);
		}
		for (let record in records)
		{
			if (record.IsValue)
				MigrateRecord(record, alloca, parts);
		}
		for (let record in DebugInfo.GetAssignMarkers(alloca, .. scope .()))
			MigrateRecord(record, alloca, parts);
		return changed;
	}

	// Debug records

	/// Describes each new alloca that holds a part of the record's variable.
	void MigrateRecord(DbgRecord record, AllocaInst alloca, List<(AllocaInst mAlloca, DIFragment mBits)> parts)
	{
		let address = record.IsAssign ? (record.Address as ValueAsMetadata)?.Value : record.LocationValue;
		if (record.IsAssign ? ((address == null) || (address is UndefValue)) : (record.IsKillLocation || (address == null)))
			return;
		let addressExpression = record.IsAssign ? record.AddressExpression : record.Expression;
		let rest = scope List<uint64>();
		if (!DIExpr.ExtractLeadingOffset(addressExpression, let offset, rest))
			return;
		let current = DIExpr.GetFragment(record.Expression);
		let varFragment = current ?? DIFragment(DebugInfo.GetVariableSize(record.Variable) ?? 0, 0);
		let extractOffset = (int64)(DIExpr.GetExtractedBits(addressExpression)?.mOffset ?? 0);
		let variable = DebugVariable(record, false);
		for (let (newAlloca, bits) in parts)
		{
			if (!DIExpr.IntersectFragment(mLayout, alloca, bits.mOffset, bits.mSize, address, offset * 8, extractOffset, varFragment,
				var fragment, let location))
				continue;
			if (fragment.HasValue && (fragment.Value.mSize == 0))
				continue;
			if (!fragment.HasValue)
				fragment = current;
			let distance = location - extractOffset;
			var expression = DIExpr.Get(mContext, rest);
			if (distance > 0)
				expression = DIExpr.PrependOffset(expression, (distance + 7) / 8);

			// An earlier round may have described the variable already.
			let olds = DebugInfo.FindUsers(newAlloca, .. scope:: .());
			for (let old in olds)
			{
				if ((old.IsDeclare || old.IsValue) && (DebugVariable(old, false) == variable))
					old.EraseFromParent();
			}
			InsertRecord(record, newAlloca, expression, alloca, fragment, Math.Min(0, distance));
		}
	}

	/// The expression for a part of the variable, or null when it cannot be expressed. Extracted bits move by adjustment.
	MDNode ReplaceFragment(MDNode expression, DIFragment fragment, int64 adjustment)
	{
		let elements = DIExpr.GetElements(expression, .. scope .());
		let result = scope List<uint64>();
		bool hasFragment = false, hasExtract = false;
		int count = 0;
		for (int i = 0; i < elements.Count; i += count)
		{
			count = 1 + DIExpressionText.NumArgs(elements[i]);
			switch (elements[i])
			{
			case DIExpr.cFragment: hasFragment = true;
			case DIExpr.cExtractBitsZext, DIExpr.cExtractBitsSext:
				hasExtract = true;
				let offset = (int64)elements[i + 1] + adjustment;
				if ((fragment.mSize < elements[i + 2]) || (offset < 0))
					return null;
				result.AddRange(scope uint64[](elements[i], (uint64)offset, elements[i + 2]));
			default: result.AddRange(elements.GetRange(i, count));
			}
		}
		if (hasFragment && hasExtract)
			return null;
		if (!hasExtract)
			result.AddRange(scope uint64[](DIExpr.cFragment, fragment.mOffset, fragment.mSize));
		return DIExpr.Get(mContext, result);
	}

	void InsertRecord(DbgRecord record, AllocaInst newAlloca, MDNode addressExpression, Instruction before, DIFragment? fragment, int64 adjustment)
	{
		var expression = record.IsAssign ? record.Expression : addressExpression;
		if (fragment.HasValue)
			expression = ReplaceFragment(expression, fragment.Value, adjustment);
		if (expression == null)
			return;
		let address = mContext.GetValueMetadata(newAlloca);
		if (record.IsDeclare || (record.mKind == "value"))
		{
			before.AddDbgRecord(new .(record.mKind, address, record.Variable, expression, record.DebugLoc));
			return;
		}
		var id = newAlloca.GetMetadata((.)MDKind.DIAssignID);
		if (id == null)
		{
			id = DebugInfo.CreateAssignID(mContext);
			newAlloca.SetMetadata((.)MDKind.DIAssignID, id);
		}
		newAlloca.mNext.AddDbgRecord(new .("assign", record.Location, record.Variable, expression, id, address, addressExpression, record.DebugLoc), true);
	}
}

class SROAPass : FunctionPass
{
	bool mPreserveCFG;

	public this(bool preserveCFG)
	{
		mPreserveCFG = preserveCFG;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let sroa = scope SROA(func, analyses.Get<DominatorTree>(func), analyses.Get<AssumptionCache>(func), mPreserveCFG);
		if (!sroa.Run(let changedCFG))
			return .All();
		return changedCFG ? PreservedAnalyses.None().Preserve<DominatorTree>() : .CFG();
	}
}
