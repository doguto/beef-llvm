// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SafeStackLayout.cpp and llvm/lib/CodeGen/SafeStackLayout.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Compute the layout of an unsafe stack frame.
class SafeStackLayout
{
	class Region
	{
		public uint32 mStart;
		public uint32 mEnd;
		public BitVector mRange = new .() ~ delete _;

		public this(uint32 start, uint32 end, BitVector range)
		{
			mStart = start;
			mEnd = end;
			mRange.Set(range);
		}
	}

	struct StackObject
	{
		public Value mHandle;
		public uint32 mSize;
		public uint64 mAlign;
		public BitVector mRange;
	}

	uint64 mMaxAlign;
	readonly StackLifetime mLifetime;
	/// Sorted by start.
	List<Region> mRegions = new .() ~ DeleteContainerAndItems!(_);
	List<StackObject> mObjects = new .() ~ delete _;
	Dictionary<Value, uint32> mOffsets = new .() ~ delete _;
	Dictionary<Value, uint64> mAligns = new .() ~ delete _;

	public this(uint64 stackAlign, StackLifetime lifetime)
	{
		mMaxAlign = stackAlign;
		mLifetime = lifetime;
	}

	/// The range has to stay alive until the layout is known.
	public void Add(Value handle, uint32 size, uint64 align, BitVector range)
	{
		mObjects.Add(.() { mHandle = handle, mSize = size, mAlign = align, mRange = range });
		mAligns[handle] = align;
		mMaxAlign = Math.Max(mMaxAlign, align);
	}

	/// The offset to the object start in the stack frame.
	public uint32 GetOffset(Value handle) => mOffsets[handle];
	public uint64 GetAlign(Value handle) => mAligns[handle];
	public uint32 FrameSize => mRegions.IsEmpty ? 0 : mRegions.Back.mEnd;
	public uint64 FrameAlign => mMaxAlign;

	static uint32 AdjustOffset(uint32 offset, uint32 size, uint64 align) => (uint32)MathExtras.AlignTo((uint64)offset + size, align) - size;

	void Layout(StackObject object)
	{
		var start = AdjustOffset(0, object.mSize, object.mAlign);
		var end = start + object.mSize;
		for (let region in mRegions)
		{
			if (start >= region.mEnd)
				continue;
			if (object.mRange.Intersects(region.mRange))
			{
				// Find the next appropriate location.
				start = AdjustOffset(region.mEnd, object.mSize, object.mAlign);
				end = start + object.mSize;
				continue;
			}
			if (end <= region.mEnd)
				break;
		}

		let last = FrameSize;
		if (end > last)
		{
			// Insert a new region at the end. Maybe two.
			if (start > last)
			{
				let empty = mLifetime.CreateEmptyLiveRange();
				mRegions.Add(new .(last, start, empty));
				delete empty;
			}
			mRegions.Add(new .(Math.Max(last, start), end, object.mRange));
		}

		// Split starting and ending regions if necessary.
		for (int i = 0; i < mRegions.Count; i++)
		{
			let region = mRegions[i];
			if ((start > region.mStart) && (start < region.mEnd))
			{
				mRegions.Insert(i, new .(region.mStart, start, region.mRange));
				region.mStart = start;
				continue;
			}
			if ((end > region.mStart) && (end < region.mEnd))
			{
				mRegions.Insert(i, new .(region.mStart, end, region.mRange));
				region.mStart = end;
				break;
			}
		}

		// Update live ranges for all affected regions.
		for (let region in mRegions)
		{
			if ((start < region.mEnd) && (end > region.mStart))
				region.mRange.Add(object.mRange);
			if (end <= region.mEnd)
				break;
		}
		mOffsets[object.mHandle] = end;
	}

	/// The first object is always at the offset 0, as the slot of the stack protector has to be.
	public void Compute()
	{
		// Sort objects by size (largest first) to reduce fragmentation. The order of equal ones stays.
		for (int i = 2; i < mObjects.Count; i++)
		{
			let object = mObjects[i];
			int place = i;
			for (; (place > 1) && (mObjects[place - 1].mSize < object.mSize); place--)
				mObjects[place] = mObjects[place - 1];
			mObjects[place] = object;
		}
		for (let object in mObjects)
			Layout(object);
	}
}
