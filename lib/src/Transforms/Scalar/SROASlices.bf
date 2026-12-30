// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AllocaSlices, SliceBuilder and partition_iterator in llvm/lib/Transforms/Scalar/SROA.cpp, with
// llvm/include/llvm/Analysis/PtrUseVisitor.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

/// A use of an alloca and the bytes it touches.
class Slice
{
	public uint64 mBegin, mEnd;
	/// Null once the slice is dead.
	public Use* mUse;
	/// Several smaller accesses can take the place of this one.
	public bool mSplittable;
	/// The discriminator of the protected pointer field accessed, or null.
	public Value mDiscriminator;
	/// Position before sorting, to keep the sort stable.
	public int mOrder;

	public this(uint64 begin, uint64 end, Use* use, bool splittable, Value discriminator = null)
	{
		mBegin = begin;
		mEnd = end;
		mUse = use;
		mSplittable = splittable;
		mDiscriminator = discriminator;
	}

	public Instruction User => (Instruction)mUse.mUser;

	/// By start; at the same start unsplittable slices come first, then longer ones.
	public static int Compare(Slice a, Slice b)
	{
		if (a.mBegin != b.mBegin)
			return a.mBegin <=> b.mBegin;
		if (a.mSplittable != b.mSplittable)
			return a.mSplittable ? 1 : -1;
		if (a.mEnd != b.mEnd)
			return b.mEnd <=> a.mEnd;
		return a.mOrder <=> b.mOrder;
	}
}

/// All uses of an alloca, sorted by the bytes they touch.
class AllocaSlices
{
	public List<Slice> mSlices = new .() ~ delete _;
	/// Every slice ever added, including dead ones.
	List<Slice> mOwned = new .() ~ DeleteContainerAndItems!(_);
	/// The address leaves the function's view, or an instruction is not understood.
	public bool mEscaped;
	/// Like mEscaped, but whoever got the address only reads.
	public bool mEscapedReadOnly;
	/// Users that do nothing with the alloca's memory.
	public List<Instruction> mDeadUsers = new .() ~ delete _;
	/// Calls to llvm.protected.field.ptr.
	public List<CallBase> mProtectedFieldUsers = new .() ~ delete _;
	/// Hints that can go when the alloca is promoted.
	public List<Use*> mDeadIfPromotable = new .() ~ delete _;
	/// Operands of phi nodes and selects that may become poison.
	public List<Use*> mDeadOperands = new .() ~ delete _;

	public this(DataLayout layout, AllocaInst alloca)
	{
		let builder = scope SliceBuilder(layout, alloca, this);
		builder.Run(alloca);
		if (!mEscaped)
			RemoveDeadAndSort();
	}

	/// The caller must sort afterwards.
	public Slice Add(uint64 begin, uint64 end, Use* use, bool splittable, Value discriminator = null)
	{
		let slice = new Slice(begin, end, use, splittable, discriminator);
		mOwned.Add(slice);
		mSlices.Add(slice);
		return slice;
	}

	public void RemoveDeadAndSort()
	{
		mSlices.RemoveAll(scope (slice) => slice.mUse == null);
		for (let slice in mSlices)
			slice.mOrder = @slice.Index;
		mSlices.Sort(scope (a, b) => Slice.Compare(a, b));
	}
}

/// Walks the partitions of an alloca: ranges of bytes that no unsplittable use crosses.
class Partition
{
	List<Slice> mSlices;
	bool mStarted;
	uint64 mMaxTailEnd;

	public uint64 mBegin, mEnd;
	/// The slices that start in this partition: from mFirst up to but not including mLimit.
	public int mFirst, mLimit;
	/// Splittable slices from earlier partitions that reach into this one.
	public List<Slice> mTails = new .() ~ delete _;

	public this(AllocaSlices slices)
	{
		mSlices = slices.mSlices;
	}

	public uint64 Size => mEnd - mBegin;
	public Span<Slice> Slices => ((Span<Slice>)mSlices).Slice(mFirst, mLimit - mFirst);
	public bool IsEmpty => mFirst == mLimit;

	/// Moves on to the next partition. The first call finds the first one.
	public bool Next()
	{
		if (!mStarted)
		{
			mStarted = true;
			if (mSlices.IsEmpty)
				return false;
		}
		Advance();
		return (mFirst != mSlices.Count) || !mTails.IsEmpty;
	}

	void Advance()
	{
		if (!mTails.IsEmpty)
		{
			if (mEnd >= mMaxTailEnd)
			{
				mTails.Clear();
				mMaxTailEnd = 0;
			}
			else
				mTails.RemoveAll(scope (slice) => slice.mEnd <= mEnd);
		}
		if (mFirst == mSlices.Count)
			return;

		if (mFirst != mLimit)
		{
			for (int i = mFirst; i < mLimit; i++)
			{
				let slice = mSlices[i];
				if (slice.mSplittable && (slice.mEnd > mEnd))
				{
					mTails.Add(slice);
					mMaxTailEnd = Math.Max(slice.mEnd, mMaxTailEnd);
				}
			}
			mFirst = mLimit;
			// Only tails are left.
			if (mFirst == mSlices.Count)
			{
				mBegin = mEnd;
				mEnd = mMaxTailEnd;
				return;
			}
			// Tails alone fill the gap in front of the next unsplittable slice.
			let next = mSlices[mFirst];
			if (!mTails.IsEmpty && (next.mBegin != mEnd) && !next.mSplittable)
			{
				mBegin = mEnd;
				mEnd = next.mBegin;
				return;
			}
		}

		let first = mSlices[mFirst];
		mBegin = mTails.IsEmpty ? first.mBegin : mEnd;
		mEnd = first.mEnd;
		mLimit++;
		if (!first.mSplittable)
		{
			// Everything that overlaps an unsplittable slice belongs to its partition.
			for (; (mLimit != mSlices.Count) && (mSlices[mLimit].mBegin < mEnd); mLimit++)
			{
				if (!mSlices[mLimit].mSplittable)
					mEnd = Math.Max(mEnd, mSlices[mLimit].mEnd);
			}
			return;
		}
		for (; (mLimit != mSlices.Count) && (mSlices[mLimit].mBegin < mEnd) && mSlices[mLimit].mSplittable; mLimit++)
			mEnd = Math.Max(mEnd, mSlices[mLimit].mEnd);
		// An unsplittable slice starts the next partition.
		if ((mLimit != mSlices.Count) && (mSlices[mLimit].mBegin < mEnd))
			mEnd = mSlices[mLimit].mBegin;
	}
}

/// Follows an alloca's address through its users and records a slice for each access.
class SliceBuilder
{
	DataLayout mLayout;
	AllocaSlices mResult;
	uint64 mAllocSize;

	List<(Use* mUse, bool mKnown, APInt mOffset)> mWork = new .() ~ delete _;
	HashSet<Use*> mVisitedUses = new .() ~ delete _;
	bool mAborted;

	/// The use at hand and its distance from the alloca, if that is constant.
	Use* mUse;
	bool mOffsetKnown;
	APInt mOffset;

	/// The slice made for the first operand of a memcpy that uses the alloca twice.
	Dictionary<Instruction, Slice> mTransfers = new .() ~ delete _;
	/// The largest access behind a phi node or select.
	Dictionary<Instruction, uint64> mAccessSizes = new .() ~ delete _;
	HashSet<Instruction> mVisitedDead = new .() ~ delete _;
	Value mDiscriminator;

	public this(DataLayout layout, AllocaInst alloca, AllocaSlices result)
	{
		mLayout = layout;
		mResult = result;
		mAllocSize = layout.AllocSize(alloca.mAllocatedType);
	}

	public void Run(AllocaInst alloca)
	{
		mOffsetKnown = true;
		mOffset = APInt(mLayout.IndexBits(alloca.mType.AddressSpace), 0);
		EnqueueUsers(alloca);
		while (!mWork.IsEmpty && !mAborted)
		{
			(mUse, mOffsetKnown, mOffset) = mWork.PopBack();
			Visit((Instruction)mUse.mUser);
		}
		mResult.mEscaped |= mAborted;
	}

	void EnqueueUsers(Value value)
	{
		for (let use in value.Uses)
		{
			if (mVisitedUses.Add(use))
				mWork.Add((use, mOffsetKnown, mOffset));
		}
	}

	void Abort() => mAborted = true;

	void MarkDead(Instruction inst)
	{
		if (mVisitedDead.Add(inst))
			mResult.mDeadUsers.Add(inst);
	}

	bool IsBehindEnd => mOffset.LimitedValue() >= mAllocSize;

	/// Returns the slice, or null for an access that touches nothing.
	Slice InsertUse(Instruction inst, uint64 size, bool splittable = false)
	{
		if ((size == 0) || IsBehindEnd)
		{
			MarkDead(inst);
			return null;
		}
		let begin = mOffset.ZExtValue;
		let end = (size > mAllocSize - begin) ? mAllocSize : begin + size;
		return mResult.Add(begin, end, mUse, splittable, mDiscriminator);
	}

	void Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Load: VisitLoad((.)inst);
		case .Store: VisitStore((.)inst);
		case .BitCast, .AddrSpaceCast:
			if (inst.HasUses)
				EnqueueUsers(inst);
			else
				MarkDead(inst);
		case .GetElementPtr:
			if (!inst.HasUses)
			{
				MarkDead(inst);
				return;
			}
			if (mOffsetKnown)
			{
				var offset = APInt(mLayout.IndexBits(inst.mType.AddressSpace), 0);
				GEPOperator.Match(inst, let gep);
				if (gep.AccumulateConstantOffset(mLayout, ref offset))
					mOffset += offset.SExtOrTrunc(mOffset.Width);
				else
					mOffsetKnown = false;
			}
			EnqueueUsers(inst);
		case .PtrToInt: mResult.mEscaped = true;
		case .PHI, .Select: VisitPhiOrSelect(inst);
		case .Call:
			let call = (CallBase)inst;
			if (call.IsMemSet)
				VisitMemSet(call);
			else if (call.IsMemTransfer)
				VisitMemTransfer(call);
			else if (!call.IntrinsicBase.IsEmpty)
				VisitIntrinsic(call);
			else
				VisitCall(call);
		case .Invoke, .CallBr: VisitCall((.)inst);
		default: Abort();
		}
	}

	/// The size of an accessed type. Scalable types need a function with a fixed vscale.
	bool GetAccessSize(Instruction inst, IRType type, out uint64 size)
	{
		size = mLayout.StoreSize(type);
		if (type.IsScalable)
		{
			let vscale = inst.Func.VScaleValue;
			if (vscale == 0)
				return false;
			size *= vscale;
		}
		return true;
	}

	void InsertAccess(MemoryInst access, uint64 size)
	{
		// Integers can be put together from parts.
		let type = access.AccessType;
		let splittable = type.IsInteger && !access.IsVolatile && (mLayout.SizeInBits(type) == mLayout.StoreSize(type) * 8);
		InsertUse(access, size, splittable);
	}

	void VisitLoad(MemoryInst load)
	{
		if (!mOffsetKnown)
			mResult.mEscapedReadOnly = true;
		else if (GetAccessSize(load, load.mType, let size))
			InsertAccess(load, size);
		else
			Abort();
	}

	void VisitStore(MemoryInst store)
	{
		if (!GetAccessSize(store, store.AccessType, let size) || (store.GetOperand(0) == mUse.mValue) || !mOffsetKnown)
		{
			Abort();
			return;
		}
		// Behind the end of the alloca a store is undefined, but a load may still be hoisted.
		if ((size > mAllocSize) || (mOffset.LimitedValue() > mAllocSize - size))
			MarkDead(store);
		else
			InsertAccess(store, size);
	}

	void VisitMemSet(CallBase call)
	{
		let length = call.GetOperand(2) as ConstantInt;
		if (((length != null) && length.IsNullValue) || (mOffsetKnown && IsBehindEnd))
			MarkDead(call);
		else if (!mOffsetKnown)
			Abort();
		else
			InsertUse(call, (length != null) ? length.mValue.LimitedValue() : mAllocSize - mOffset.LimitedValue(), length != null);
	}

	void VisitMemTransfer(CallBase call)
	{
		let length = call.GetOperand(2) as ConstantInt;
		if ((length != null) && length.IsNullValue)
		{
			MarkDead(call);
			return;
		}
		// The other operand was dead already.
		if (mVisitedDead.Contains(call))
			return;
		if (!mOffsetKnown)
		{
			Abort();
			return;
		}
		if (IsBehindEnd)
		{
			if (mTransfers.TryGetValue(call, let slice))
				slice.mUse = null;
			MarkDead(call);
			return;
		}
		let offset = mOffset.LimitedValue();
		let size = (length != null) ? length.mValue.LimitedValue() : mAllocSize - offset;
		if ((mUse.mValue == call.GetOperand(0)) && (mUse.mValue == call.GetOperand(1)))
		{
			if (call.IsVolatileMemIntrinsic)
				InsertUse(call, size);
			else
				MarkDead(call);
			return;
		}
		if (!mTransfers.TryGetValue(call, let previous))
		{
			mTransfers[call] = InsertUse(call, size, length != null);
			return;
		}
		// The alloca is copied into itself.
		if (!call.IsVolatileMemIntrinsic && (previous.mBegin == offset))
		{
			previous.mUse = null;
			MarkDead(call);
			return;
		}
		previous.mSplittable = false;
		InsertUse(call, size);
	}

	void VisitIntrinsic(CallBase call)
	{
		if (call.IsDroppable)
		{
			mResult.mDeadIfPromotable.Add(mUse);
			return;
		}
		if (!mOffsetKnown)
		{
			Abort();
			return;
		}
		if (call.IsLifetimeMarker)
		{
			InsertUse(call, mAllocSize, true);
			return;
		}
		switch (call.IntrinsicBase)
		{
		case "llvm.protected.field.ptr":
			mResult.mProtectedFieldUsers.Add(call);
			mDiscriminator = call.GetOperand(1);
			for (let use in call.Uses)
			{
				mUse = use;
				let access = (Instruction)use.mUser;
				switch (access.mOpcode)
				{
				case .Load: VisitLoad((.)access);
				case .Store: VisitStore((.)access);
				default: Abort();
				}
				if (mAborted)
					break;
			}
			mDiscriminator = null;
		case "llvm.fake.use": mResult.mEscaped = true;
		default: VisitCall(call);
		}
	}

	void VisitCall(CallBase call)
	{
		let index = mUse.OperandIndex;
		if (call.IsDataOperand(index))
		{
			let captures = call.GetCaptureInfo(index);
			let provenance = IRAttribute.cCaptureProvenance;
			if ((((captures | (captures >> 4)) & provenance) != provenance) && call.OnlyReadsMemory(index))
			{
				mResult.mEscapedReadOnly = true;
				return;
			}
		}
		Abort();
	}

	/// Whether something other than accesses hangs off a phi node or select. Finds the size of the largest access.
	bool HasUnsafeUse(Instruction root, out uint64 size)
	{
		size = 0;
		let visited = scope HashSet<Instruction>();
		let work = scope List<(Value mUsed, Instruction mUser)>();
		visited.Add(root);
		work.Add((mUse.mValue, root));
		while (!work.IsEmpty)
		{
			let (used, inst) = work.PopBack();
			switch (inst.mOpcode)
			{
			case .Load, .Store:
				if ((inst.mOpcode == .Store) && (inst.GetOperand(0) == used))
					return true;
				let type = ((MemoryInst)inst).AccessType;
				if (type.IsScalable)
					return true;
				size = Math.Max(size, mLayout.StoreSize(type));
				continue;
			case .GetElementPtr:
				if (!((GetElementPtrInst)inst).HasAllZeroIndices)
					return true;
			case .BitCast, .PHI, .Select, .AddrSpaceCast:
			default: return true;
			}
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (visited.Add(user))
					work.Add((inst, user));
			}
		}
		return false;
	}

	void VisitPhiOrSelect(Instruction inst)
	{
		if (!inst.HasUses)
		{
			MarkDead(inst);
			return;
		}
		if ((inst.mOpcode == .PHI) && (inst.mParent.FirstInsertionPoint == null))
		{
			Abort();
			return;
		}
		Value folded = null;
		if (let phi = inst as PHINode)
			folded = phi.ConstantValue;
		else if (let condition = inst.GetOperand(0) as ConstantInt)
			folded = inst.GetOperand(condition.IsNullValue ? 2 : 1);
		else if (inst.GetOperand(1) == inst.GetOperand(2))
			folded = inst.GetOperand(1);
		if (folded != null)
		{
			if (folded == mUse.mValue)
				EnqueueUsers(inst);
			else
				mResult.mDeadOperands.Add(mUse);
			return;
		}
		if (!mOffsetKnown)
		{
			Abort();
			return;
		}
		if (!mAccessSizes.TryGetValue(inst, var size) || (size == 0))
		{
			if (HasUnsafeUse(inst, out size))
			{
				Abort();
				return;
			}
			mAccessSizes[inst] = size;
		}
		if (IsBehindEnd)
			mResult.mDeadOperands.Add(mUse);
		else
			InsertUse(inst, size);
	}
}
