// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveInterval.cpp, llvm/include/llvm/CodeGen/LiveInterval.h and llvm/lib/CodeGen/LiveRangeUtils.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// One value that a register has. LiveIntervals owns the memory.
class VNInfo
{
	/// The place in the list of the live range.
	public int mID;
	/// Where the value is defined. Invalid if the value is not used any more.
	public SlotIndex mDef;

	public this(int id, SlotIndex def)
	{
		mID = id;
		mDef = def;
	}

	/// Different values come from the predecessors of a block, and this is the one in the block.
	public bool IsPHIDef => mDef.IsBlock;
	public bool IsUnused => !mDef.IsValid;
	public void MarkUnused() => mDef = .();

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF($"{mID}@");
		if (IsUnused)
			strBuffer.Append('x');
		else
			strBuffer.AppendF($"{mDef}{IsPHIDef ? "-phi" : ""}");
	}
}

/// What a live range is like at an instruction.
struct LiveQueryResult
{
	VNInfo mEarly;
	VNInfo mLate;
	SlotIndex mEnd;
	bool mIsKill;

	public this(VNInfo early, VNInfo late, SlotIndex end, bool isKill)
	{
		mEarly = early;
		mLate = late;
		mEnd = end;
		mIsKill = isKill;
	}

	/// The value that comes to the instruction, which may read it. Null if there is none.
	public VNInfo ValueIn => mEarly;
	/// The value that comes in ends here.
	public bool IsKill => mIsKill;
	/// A value is defined and not used.
	public bool IsDeadDef => mEnd.IsDead;
	/// The value after the instruction, which may be the one that came in.
	public VNInfo ValueOut => IsDeadDef ? null : mLate;
	public VNInfo ValueOutOrDead => mLate;
	/// The value that the instruction defines.
	public VNInfo ValueDefined => (mEarly == mLate) ? null : mLate;
	/// The end of the segment with the last value.
	public SlotIndex End => mEnd;
}

/// Where a register has a value, and which one.
class LiveRange
{
	/// A value from one point up to another, without the end itself.
	public struct Segment
	{
		public SlotIndex mStart;
		public SlotIndex mEnd;
		public VNInfo mValue;

		public this(SlotIndex start, SlotIndex end, VNInfo value)
		{
			mStart = start;
			mEnd = end;
			mValue = value;
		}

		public bool Contains(SlotIndex index) => (mStart <= index) && (index < mEnd);
		public override void ToString(String strBuffer) => strBuffer.AppendF($"[{mStart},{mEnd}:{mValue.mID})");
	}

	/// In order and without overlaps. Places in the list are given by numbers, where the count stands for the end.
	public List<Segment> mSegments = new .() ~ delete _;
	/// Values by their ID.
	public List<VNInfo> mValues = new .() ~ delete _;

	public bool IsEmpty => mSegments.IsEmpty;
	public bool HasValue => !mValues.IsEmpty;
	public bool HasOneValue => mValues.Count == 1;
	public SlotIndex Start => mSegments[0].mStart;
	public SlotIndex End => mSegments.Back.mEnd;

	public void Clear()
	{
		mValues.Clear();
		mSegments.Clear();
	}

	/// Makes this empty range the same as the other, with own values.
	public void Assign(LiveRange other, BumpAllocator alloc)
	{
		if (this == other)
			return;
		for (let value in other.mValues)
			CreateValueCopy(value, alloc);
		for (let segment in other.mSegments)
			mSegments.Add(.(segment.mStart, segment.mEnd, mValues[segment.mValue.mID]));
	}

	/// The place of the first segment that ends after the index.
	public int Find(SlotIndex index)
	{
		int low = 0, high = mSegments.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mSegments[middle].mEnd <= index)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	/// The place of the first segment that starts at the index or after it.
	public int LowerBound(SlotIndex index)
	{
		int low = 0, high = mSegments.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mSegments[middle].mStart < index)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	/// The place of the first segment that starts after the index.
	public int UpperBound(SlotIndex index, int from = 0)
	{
		int low = from, high = mSegments.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (index < mSegments[middle].mStart)
				high = middle;
			else
				low = middle + 1;
		}
		return low;
	}

	/// Like Find, for when the place is not far after the given one.
	public int AdvanceTo(int place, SlotIndex index)
	{
		if (index >= End)
			return mSegments.Count;
		var place;
		while (mSegments[place].mEnd <= index)
			place++;
		return place;
	}

	/// The place of the segment that contains the index, or the end if there is none.
	public int FindContaining(SlotIndex index)
	{
		let place = Find(index);
		return ((place < mSegments.Count) && (mSegments[place].mStart <= index)) ? place : mSegments.Count;
	}

	/// The segment that contains the index, or null. It is only valid until the list changes.
	public Segment* GetSegment(SlotIndex index)
	{
		let place = FindContaining(index);
		return (place < mSegments.Count) ? &mSegments[place] : null;
	}

	public bool IsLiveAt(SlotIndex index) => FindContaining(index) < mSegments.Count;
	/// All segments end before the index.
	public bool IsExpiredAt(SlotIndex index) => index >= End;

	/// The value at a point, or null.
	public VNInfo GetValue(SlotIndex index)
	{
		let place = FindContaining(index);
		return (place < mSegments.Count) ? mSegments[place].mValue : null;
	}

	/// The value right before a point.
	public VNInfo GetValueBefore(SlotIndex index) => GetValue(index.PrevSlot);

	public bool ContainsValue(VNInfo value) => (value != null) && (value.mID < mValues.Count) && (mValues[value.mID] == value);

	public LiveQueryResult Query(SlotIndex index)
	{
		let baseIndex = index.BaseIndex;
		var place = Find(baseIndex);
		if (place == mSegments.Count)
			return .(null, null, .(), false);
		VNInfo early = null, late = null;
		SlotIndex end = .();
		bool isKill = false;
		if (mSegments[place].mStart <= baseIndex)
		{
			early = mSegments[place].mValue;
			end = mSegments[place].mEnd;
			if (SlotIndex.IsSameInstr(index, end))
			{
				isKill = true;
				if (++place == mSegments.Count)
					return .(early, late, end, isKill);
			}
			// A value that is defined at the start of the block does not come in.
			if (early.mDef == baseIndex)
				early = null;
		}
		// The segment can come after the instruction.
		if (!SlotIndex.IsEarlierInstr(index, mSegments[place].mStart))
		{
			late = mSegments[place].mValue;
			end = mSegments[place].mEnd;
		}
		return .(early, late, end, isKill);
	}

	// Values

	public VNInfo CreateValue(SlotIndex def, BumpAllocator alloc)
	{
		let value = new:alloc VNInfo(mValues.Count, def);
		mValues.Add(value);
		return value;
	}

	public VNInfo CreateValueCopy(VNInfo original, BumpAllocator alloc) => CreateValue(original.mDef, alloc);

	/// Defines a value that is not used, or returns the one that the same instruction defines already.
	public VNInfo CreateDeadDef(SlotIndex def, BumpAllocator alloc) => CreateDeadDef(def, alloc, null);
	/// Adds the segment for a value of this range.
	public VNInfo CreateDeadDef(VNInfo value) => CreateDeadDef(value.mDef, null, value);

	VNInfo CreateDeadDef(SlotIndex def, BumpAllocator alloc, VNInfo forValue)
	{
		let place = Find(def);
		if ((place < mSegments.Count) && SlotIndex.IsSameInstr(def, mSegments[place].mStart))
		{
			// An instruction may define a register twice, and one of the operands may be an early clobber.
			let value = mSegments[place].mValue;
			if (def < mSegments[place].mStart)
				mSegments[place].mStart = value.mDef = def;
			return value;
		}
		let value = forValue ?? CreateValue(def, alloc);
		mSegments.Insert(place, Segment(def, def.DeadSlot, value));
		return value;
	}

	/// Numbers the values in the order of their segments. This drops unused ones.
	public void RenumberValues()
	{
		let seen = scope HashSet<VNInfo>();
		mValues.Clear();
		for (let segment in mSegments)
		{
			if (!seen.Add(segment.mValue))
				continue;
			segment.mValue.mID = mValues.Count;
			mValues.Add(segment.mValue);
		}
	}

	void DropValue(VNInfo value)
	{
		if (value.mID != mValues.Count - 1)
		{
			value.MarkUnused();
			return;
		}
		repeat
			mValues.PopBack();
		while (!mValues.IsEmpty && mValues.Back.IsUnused);
	}

	/// Drops a value if it has no segment.
	public void RemoveValueIfDead(VNInfo value)
	{
		for (let segment in mSegments)
		{
			if (segment.mValue == value)
				return;
		}
		DropValue(value);
	}

	/// Drops a value and its segments.
	public void RemoveValue(VNInfo value)
	{
		if (IsEmpty)
			return;
		mSegments.RemoveAll(scope (segment) => segment.mValue == value);
		DropValue(value);
	}

	/// Makes two values one, which is the one with the smaller number and the definition of the second.
	public VNInfo MergeValues(VNInfo first, VNInfo second)
	{
		var first, second;
		if (first.mID < second.mID)
		{
			first.mDef = second.mDef;
			Swap!(first, second);
		}
		int count = 0;
		for (int i < mSegments.Count)
		{
			var segment = mSegments[i];
			let isChanged = segment.mValue == first;
			if (isChanged)
				segment.mValue = second;
			// Only what touches a changed segment can become longer.
			if ((count > 0) && (segment.mValue == second) && (mSegments[count - 1].mValue == second) && (mSegments[count - 1].mEnd == segment.mStart))
			{
				mSegments[count - 1].mEnd = segment.mEnd;
				continue;
			}
			mSegments[count++] = segment;
		}
		mSegments.RemoveRange(count, mSegments.Count - count);
		DropValue(first);
		return second;
	}

	// Segments

	/// Whether one of the points is in the interval.
	public static bool IsUndefIn(Span<SlotIndex> undefs, SlotIndex start, SlotIndex end)
	{
		for (let index in undefs)
		{
			if ((start <= index) && (index < end))
				return true;
		}
		return false;
	}

	/// If the register has a value in the block up to the index, makes it live to there. Returns null if it has none after start.
	public VNInfo ExtendInBlock(SlotIndex start, SlotIndex use) => ExtendInBlock(.(), start, use, ?);

	/// As above. isUndef gets whether the value there comes from one of the points where it becomes undefined.
	public VNInfo ExtendInBlock(Span<SlotIndex> undefs, SlotIndex start, SlotIndex use, out bool isUndef)
	{
		isUndef = false;
		if (IsEmpty)
			return null;
		let beforeUse = use.PrevSlot;
		let place = UpperBound(beforeUse) - 1;
		if ((place < 0) || (mSegments[place].mEnd <= start))
		{
			isUndef = IsUndefIn(undefs, start, beforeUse);
			return null;
		}
		if (mSegments[place].mEnd < use)
		{
			if (IsUndefIn(undefs, mSegments[place].mEnd, beforeUse))
			{
				isUndef = true;
				return null;
			}
			ExtendEnd(place, use);
		}
		return mSegments[place].mValue;
	}

	/// Makes a segment end at the index, and merges it with those that it reaches.
	void ExtendEnd(int place, SlotIndex end)
	{
		var next = place + 1;
		while ((next < mSegments.Count) && (end >= mSegments[next].mEnd))
			next++;
		var newEnd = SlotIndex.Max(end, mSegments[next - 1].mEnd);
		if ((next < mSegments.Count) && (mSegments[next].mStart <= newEnd) && (mSegments[next].mValue == mSegments[place].mValue))
		{
			newEnd = mSegments[next].mEnd;
			next++;
		}
		mSegments[place].mEnd = newEnd;
		mSegments.RemoveRange(place + 1, next - place - 1);
	}

	/// Makes a segment start at the index, and merges it with those that it reaches. Returns the place of the result.
	int ExtendStart(int place, SlotIndex start)
	{
		var merged = place;
		repeat
		{
			if (merged == 0)
			{
				mSegments[place].mStart = start;
				mSegments.RemoveRange(0, place);
				return 0;
			}
			merged--;
		}
		while (start <= mSegments[merged].mStart);
		// It either reaches the segment before, or replaces the one after that.
		if ((mSegments[merged].mEnd >= start) && (mSegments[merged].mValue == mSegments[place].mValue))
			mSegments[merged].mEnd = mSegments[place].mEnd;
		else
		{
			merged++;
			mSegments[merged].mStart = start;
			mSegments[merged].mEnd = mSegments[place].mEnd;
		}
		mSegments.RemoveRange(merged + 1, place - merged);
		return merged;
	}

	/// Adds a segment, and merges it with others that it touches. They must have the same value if they overlap. Returns the place.
	public int AddSegment(Segment segment)
	{
		var place = UpperBound(segment.mStart);
		if (place > 0)
		{
			let prev = mSegments[place - 1];
			if ((segment.mValue == prev.mValue) && (prev.mStart <= segment.mStart) && (prev.mEnd >= segment.mStart))
			{
				ExtendEnd(place - 1, segment.mEnd);
				return place - 1;
			}
		}
		if ((place < mSegments.Count) && (segment.mValue == mSegments[place].mValue) && (mSegments[place].mStart <= segment.mEnd))
		{
			place = ExtendStart(place, segment.mStart);
			if (segment.mEnd > mSegments[place].mEnd)
				ExtendEnd(place, segment.mEnd);
			return place;
		}
		mSegments.Insert(place, segment);
		return place;
	}

	/// Removes a part of one segment.
	public void RemoveSegment(SlotIndex start, SlotIndex end, bool removesDeadValue = false)
	{
		let place = Find(start);
		if (place == mSegments.Count)
			return;
		let old = mSegments[place];
		Runtime.Assert((old.mStart <= start) && (end <= old.mEnd), "segment is not entirely in range");
		if (old.mStart == start)
		{
			if (old.mEnd == end)
				RemoveSegment(place, removesDeadValue);
			else
				mSegments[place].mStart = end;
			return;
		}
		mSegments[place].mEnd = start;
		if (old.mEnd != end)
			mSegments.Insert(place + 1, Segment(end, old.mEnd, old.mValue));
	}

	/// Removes the segment at a place, where the next one is after that.
	public void RemoveSegment(int place, bool removesDeadValue = false)
	{
		let value = mSegments[place].mValue;
		mSegments.RemoveAt(place);
		if (removesDeadValue)
			RemoveValueIfDead(value);
	}

	/// Adds the segments of another range, and gives the values of both new numbers. The maps say which of the new values takes the place of a value.
	public void Join(LiveRange other, Span<int> assignments, Span<int> otherAssignments, List<VNInfo> newValues)
	{
		let oldCount = mValues.Count;
		bool mustMap = false;
		for (int i < oldCount)
		{
			let id = assignments[i];
			if ((id != i) || ((newValues[id] != null) && (newValues[id] != mValues[i])))
			{
				mustMap = true;
				break;
			}
		}
		if (mustMap && !IsEmpty)
		{
			int count = 0;
			for (int i < mSegments.Count)
			{
				var segment = mSegments[i];
				segment.mValue = newValues[assignments[segment.mValue.mID]];
				if ((count > 0) && (mSegments[count - 1].mValue == segment.mValue) && (mSegments[count - 1].mEnd == segment.mStart))
					mSegments[count - 1].mEnd = segment.mEnd;
				else
					mSegments[count++] = segment;
			}
			mSegments.RemoveRange(count, mSegments.Count - count);
		}
		for (var segment in ref other.mSegments)
			segment.mValue = newValues[otherAssignments[segment.mValue.mID]];
		int id = 0;
		for (let value in newValues)
		{
			if (value == null)
				continue;
			if (id >= oldCount)
				mValues.Add(value);
			else
				mValues[id] = value;
			value.mID = id++;
		}
		if (newValues.Count < oldCount)
			mValues.RemoveRange(newValues.Count, oldCount - newValues.Count);
		let updater = scope LiveRangeUpdater(this);
		for (let segment in other.mSegments)
			updater.Add(segment);
	}

	/// Adds the segments of another range with the given value.
	public void MergeSegments(LiveRange other, VNInfo value)
	{
		let updater = scope LiveRangeUpdater(this);
		for (let segment in other.mSegments)
			updater.Add(.(segment.mStart, segment.mEnd, value));
	}

	/// Adds the segments of one value of another range with the given value.
	public void MergeValue(LiveRange other, VNInfo otherValue, VNInfo value)
	{
		let updater = scope LiveRangeUpdater(this);
		for (let segment in other.mSegments)
		{
			if (segment.mValue == otherValue)
				updater.Add(.(segment.mStart, segment.mEnd, value));
		}
	}

	// Comparisons

	public bool Overlaps(LiveRange other) => !other.IsEmpty && OverlapsFrom(other, 0);

	/// Whether this overlaps the segments of another range from a place on, which must not start after this one unless it is the first.
	public bool OverlapsFrom(LiveRange other, int start)
	{
		var first = this, second = other;
		int i = 0, j = start;
		if (mSegments[0].mStart < other.mSegments[j].mStart)
			i = Math.Max(UpperBound(other.mSegments[j].mStart) - 1, 0);
		else if (other.mSegments[j].mStart < mSegments[0].mStart)
		{
			if ((j + 1 < other.mSegments.Count) && (other.mSegments[j + 1].mStart <= mSegments[0].mStart))
				j = Math.Max(other.UpperBound(mSegments[0].mStart, j) - 1, 0);
		}
		else
			return true;
		while (i < first.mSegments.Count)
		{
			if (first.mSegments[i].mStart > second.mSegments[j].mStart)
			{
				Swap!(first, second);
				Swap!(i, j);
			}
			if (first.mSegments[i].mEnd > second.mSegments[j].mStart)
				return true;
			i++;
		}
		return false;
	}

	/// Whether this overlaps another range otherwise than from copies on that a pair of registers can do without.
	public bool Overlaps(LiveRange other, CoalescerPair pair, SlotIndexes indexes)
	{
		if (other.IsEmpty)
			return false;
		var first = this, second = other;
		int i = Find(other.Start);
		if (i == mSegments.Count)
			return false;
		int j = other.Find(mSegments[i].mStart);
		if (j == other.mSegments.Count)
			return false;
		while (true)
		{
			// The second segment ends after the start of the first one.
			if (second.mSegments[j].mStart < first.mSegments[i].mEnd)
			{
				let def = SlotIndex.Max(first.mSegments[i].mStart, second.mSegments[j].mStart);
				if (def.IsBlock || !pair.IsCoalescable(indexes.GetInstr(def)))
					return true;
			}
			if (second.mSegments[j].mEnd > first.mSegments[i].mEnd)
			{
				Swap!(first, second);
				Swap!(i, j);
			}
			repeat
			{
				if (++j == second.mSegments.Count)
					return false;
			}
			while (second.mSegments[j].mEnd <= first.mSegments[i].mStart);
		}
	}

	/// Whether the register is live anywhere in the interval.
	public bool Overlaps(SlotIndex start, SlotIndex end)
	{
		let place = LowerBound(end);
		return (place > 0) && (mSegments[place - 1].mEnd > start);
	}

	/// Whether this is live wherever the other is.
	public bool Covers(LiveRange other)
	{
		if (IsEmpty)
			return other.IsEmpty;
		int place = 0;
		for (let segment in other.mSegments)
		{
			place = AdvanceTo(place, segment.mStart);
			if ((place == mSegments.Count) || (mSegments[place].mStart > segment.mStart))
				return false;
			// Adjacent segments with different values cover it together.
			while (mSegments[place].mEnd < segment.mEnd)
			{
				let last = place++;
				if ((place == mSegments.Count) || (mSegments[last].mEnd != mSegments[place].mStart))
					return false;
			}
		}
		return true;
	}

	/// Whether the range is within the block of both points, which are its boundaries.
	public bool IsLocal(SlotIndex start, SlotIndex end) => (Start > start.BaseIndex) && (End < end.BoundaryIndex);

	/// Whether no segment goes from one instruction to another.
	public bool IsZeroLength(SlotIndexes indexes)
	{
		for (let segment in mSegments)
		{
			if (indexes.GetNextNonNullIndex(segment.mStart).BaseIndex < segment.mEnd.BaseIndex)
				return false;
		}
		return true;
	}

	/// Whether the register is live at one of the points, which must be in order.
	public bool IsLiveAtIndexes(Span<SlotIndex> slots)
	{
		if (slots.IsEmpty)
			return false;
		var place = Find(slots[0]);
		if (place == mSegments.Count)
			return false;
		for (let slot in slots)
		{
			place = AdvanceTo(place, slot);
			if (place == mSegments.Count)
				return false;
			if (mSegments[place].Contains(slot))
				return true;
		}
		return false;
	}

	/// Adds those of the points to a list at which the register is live. They must be in order.
	public bool FindIndexesLiveAt(Span<SlotIndex> slots, List<SlotIndex> live)
	{
		bool found = false;
		int place = 0;
		for (let slot in slots)
		{
			while ((place < mSegments.Count) && (mSegments[place].mEnd <= slot))
				place++;
			if (place == mSegments.Count)
				break;
			if (mSegments[place].mStart <= slot)
			{
				live.Add(slot);
				found = true;
			}
		}
		return found;
	}

	/// Whether the lists are in order and fit each other.
	public virtual bool Verify()
	{
		for (int i < mSegments.Count)
		{
			let segment = mSegments[i];
			if (!segment.mStart.IsValid || !segment.mEnd.IsValid || (segment.mStart >= segment.mEnd) || !ContainsValue(segment.mValue))
				return false;
			if (i + 1 == mSegments.Count)
				break;
			let next = mSegments[i + 1];
			if ((segment.mEnd > next.mStart) || ((segment.mEnd == next.mStart) && (segment.mValue == next.mValue)))
				return false;
		}
		return true;
	}

	public override void ToString(String strBuffer)
	{
		if (IsEmpty)
			strBuffer.Append("EMPTY");
		for (let segment in mSegments)
			segment.ToString(strBuffer);
		for (let value in mValues)
		{
			strBuffer.Append(' ');
			value.ToString(strBuffer);
		}
	}
}

/// The live range of a virtual register.
class LiveInterval : LiveRange
{
	/// The live range of some lanes of the register.
	public class SubRange : LiveRange
	{
		public SubRange mNext;
		public LaneBitmask mLanes;

		public this(LaneBitmask lanes)
		{
			mLanes = lanes;
		}

		public override void ToString(String strBuffer)
		{
			strBuffer.AppendF($"  L{mLanes:X16} ");
			base.ToString(strBuffer);
		}
	}

	public readonly Register mRegister;
	/// How much it costs to spill the register, relative to the length of the interval.
	public float mWeight;
	/// The last one that was made comes first.
	SubRange mSubRanges;

	public this(Register register, float weight = 0)
	{
		mRegister = register;
		mWeight = weight;
	}

	public ~this()
	{
		ClearSubRanges();
	}

	/// The weight of an interval that must be in a register.
	public const float cNotSpillable = float.PositiveInfinity;
	public bool IsSpillable => mWeight != cNotSpillable;
	public void MarkNotSpillable() => mWeight = cNotSpillable;

	public bool HasSubRanges => mSubRanges != null;
	public SubRangeEnumerator SubRanges => .(mSubRanges);

	public struct SubRangeEnumerator : IEnumerator<SubRange>
	{
		SubRange mNext;

		public this(SubRange first)
		{
			mNext = first;
		}

		public Result<SubRange> GetNext() mut
		{
			let result = mNext;
			if (result == null)
				return .Err;
			mNext = result.mNext;
			return result;
		}
	}

	public SubRange CreateSubRange(LaneBitmask lanes)
	{
		let range = new SubRange(lanes) { mNext = mSubRanges };
		mSubRanges = range;
		return range;
	}

	public SubRange CreateSubRange(LaneBitmask lanes, LiveRange from, BumpAllocator alloc)
	{
		let range = CreateSubRange(lanes);
		range.Assign(from, alloc);
		return range;
	}

	public void RemoveEmptySubRanges()
	{
		SubRange last = null;
		SubRange next;
		for (var range = mSubRanges; range != null; range = next)
		{
			next = range.mNext;
			if (!range.IsEmpty)
			{
				last = range;
				continue;
			}
			if (last != null)
				last.mNext = next;
			else
				mSubRanges = next;
			delete range;
		}
	}

	public void ClearSubRanges()
	{
		while (mSubRanges != null)
		{
			let next = mSubRanges.mNext;
			delete mSubRanges;
			mSubRanges = next;
		}
	}

	/// The length of all segments together.
	public int GetSize()
	{
		int sum = 0;
		for (let segment in mSegments)
			sum += segment.mStart.Distance(segment.mEnd);
		return sum;
	}

	/// Calls a function for sub ranges that together have the given lanes, and splits or makes some for that.
	public void RefineSubRanges(BumpAllocator alloc, LaneBitmask lanes, delegate void(SubRange range) func, SlotIndexes indexes, TargetRegisterInfo registerInfo,
		int composedIndex = 0)
	{
		var missing = lanes;
		for (let range in SubRanges)
		{
			let old = range.mLanes;
			let matching = old & lanes;
			if (matching == 0)
				continue;
			var match = range;
			if (old != matching)
			{
				// Only a part of the range matches.
				range.mLanes = old & ~matching;
				match = CreateSubRange(matching, range, alloc);
				// Each part only keeps the values that define one of its lanes.
				StripValuesNotDefining(match, indexes, registerInfo, composedIndex);
				StripValuesNotDefining(range, indexes, registerInfo, composedIndex);
			}
			func(match);
			missing &= ~matching;
		}
		if (missing != 0)
			func(CreateSubRange(missing));
	}

	void StripValuesNotDefining(SubRange range, SlotIndexes indexes, TargetRegisterInfo registerInfo, int composedIndex)
	{
		if (!mRegister.IsVirtual)
			return;
		let removed = scope List<VNInfo>();
		for (let value in range.mValues)
		{
			if (value.IsUnused || value.IsPHIDef)
				continue;
			bool hasDef = false;
			let first = indexes.GetInstr(value.mDef);
			for (var inst = first; !hasDef && (inst != null) && ((inst == first) || inst.IsBundledWithPred); inst = inst.mNext)
			{
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsDef || (operand.Reg != mRegister))
						continue;
					let lanes = registerInfo.GetLaneMask(operand.SubReg);
					if ((((composedIndex != 0) ? registerInfo.ComposeLaneMask(composedIndex, lanes) : lanes) & range.mLanes) != 0)
					{
						hasDef = true;
						break;
					}
				}
			}
			if (!hasDef)
				removed.Add(value);
		}
		for (let value in removed)
			range.RemoveValue(value);
	}

	/// Finds where some of the lanes become undefined because another lane is defined.
	public void ComputeSubRangeUndefs(List<SlotIndex> undefs, LaneBitmask lanes, MachineRegisterInfo regInfo, TargetRegisterInfo registerInfo, SlotIndexes indexes)
	{
		let all = regInfo.GetMaxLaneMask(mRegister);
		for (let operand in regInfo.Defs(mRegister))
		{
			if (!operand.IsUndef)
				continue;
			if ((all & ~registerInfo.GetLaneMask(operand.SubReg) & lanes) != 0)
				undefs.Add(indexes.GetIndex(operand.mParent).GetRegSlot(operand.IsEarlyClobber));
		}
	}

	public override bool Verify()
	{
		if (!base.Verify())
			return false;
		LaneBitmask lanes = 0;
		for (let range in SubRanges)
		{
			if (((lanes & range.mLanes) != 0) || range.IsEmpty || !range.Verify() || !Covers(range))
				return false;
			lanes |= range.mLanes;
		}
		return true;
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF($"%{mRegister.VirtualIndex} ");
		base.ToString(strBuffer);
		for (let range in SubRanges)
			range.ToString(strBuffer);
		strBuffer.Append("  weight:");
		FormatScientific(mWeight, strBuffer);
	}

	/// The way C++ prints a float to a stream of LLVM.
	static void FormatScientific(float value, String strBuffer)
	{
		if (value == float.PositiveInfinity)
		{
			strBuffer.Append("INF");
			return;
		}
		int exponent = 0;
		double digits = value;
		if (digits != 0)
		{
			exponent = (.)Math.Floor(Math.Log10(Math.Abs(digits)));
			digits /= Math.Pow(10, exponent);
			if (Math.Round(Math.Abs(digits) * 1000000) >= 10000000)
			{
				digits /= 10;
				exponent++;
			}
		}
		strBuffer.AppendF($"{digits:F6}e{(exponent < 0) ? "-" : "+"}{Math.Abs(exponent):D2}");
	}
}

/// Adds segments to a live range that come in order, in linear time. What has been added is only there after Flush.
/// Segments before mWrite are done. The ones from there to mRead are free, and the ones after that are to come.
class LiveRangeUpdater
{
	LiveRange mRange;
	/// Valid while something has to be flushed.
	SlotIndex mLastStart;
	int mWrite;
	int mRead;
	/// Segments for which there was no space. They belong in front of mRead.
	List<LiveRange.Segment> mSpills = new .() ~ delete _;

	public this(LiveRange range = null)
	{
		mRange = range;
	}

	public ~this()
	{
		Flush();
	}

	public bool IsDirty => mLastStart.IsValid;

	public LiveRange Range
	{
		get => mRange;
		set
		{
			if (mRange != value)
				Flush();
			mRange = value;
		}
	}

	/// Whether the second segment, which does not start before the first, can be joined with it.
	static bool IsCoalescable(LiveRange.Segment a, LiveRange.Segment b) => (a.mEnd == b.mStart) ? (a.mValue == b.mValue) : (a.mEnd > b.mStart);

	public void Add(SlotIndex start, SlotIndex end, VNInfo value) => Add(.(start, end, value));

	public void Add(LiveRange.Segment added)
	{
		var segment = added;
		let segments = mRange.mSegments;
		if (!mLastStart.IsValid || (mLastStart > segment.mStart))
		{
			Flush();
			mWrite = mRead = 0;
		}
		mLastStart = segment.mStart;
		// Go on to the first segment that ends after the start.
		if ((mRead < segments.Count) && (segments[mRead].mEnd <= segment.mStart))
		{
			// First fill the free space.
			if (mRead != mWrite)
				MergeSpills();
			if (mRead == mWrite)
				mRead = mWrite = mRange.Find(segment.mStart);
			else
			{
				while ((mRead < segments.Count) && (segments[mRead].mEnd <= segment.mStart))
					segments[mWrite++] = segments[mRead++];
			}
		}
		if ((mRead < segments.Count) && (segments[mRead].mStart <= segment.mStart))
		{
			// Already there.
			if (segments[mRead].mEnd >= segment.mEnd)
				return;
			segment.mStart = segments[mRead].mStart;
			mRead++;
		}
		while ((mRead < segments.Count) && IsCoalescable(segment, segments[mRead]))
		{
			segment.mEnd = SlotIndex.Max(segment.mEnd, segments[mRead].mEnd);
			mRead++;
		}
		if (!mSpills.IsEmpty && IsCoalescable(mSpills.Back, segment))
		{
			segment.mStart = mSpills.Back.mStart;
			segment.mEnd = SlotIndex.Max(mSpills.Back.mEnd, segment.mEnd);
			mSpills.PopBack();
		}
		if ((mWrite > 0) && IsCoalescable(segments[mWrite - 1], segment))
		{
			segments[mWrite - 1].mEnd = SlotIndex.Max(segments[mWrite - 1].mEnd, segment.mEnd);
			return;
		}
		if (mWrite != mRead)
			segments[mWrite++] = segment;
		else if (mWrite == segments.Count)
		{
			segments.Add(segment);
			mWrite = mRead = segments.Count;
		}
		else
			mSpills.Add(segment);
	}

	/// Puts as many spills as possible in front of mWrite.
	void MergeSpills()
	{
		let segments = mRange.mSegments;
		let count = Math.Min(mSpills.Count, mRead - mWrite);
		var source = mWrite;
		var dest = source + count;
		var spill = mSpills.Count;
		mWrite = dest;
		// The last ones first.
		while (source != dest)
		{
			if ((source != 0) && (segments[source - 1].mStart > mSpills[spill - 1].mStart))
				segments[--dest] = segments[--source];
			else
				segments[--dest] = mSpills[--spill];
		}
		mSpills.RemoveRange(spill, mSpills.Count - spill);
	}

	public void Flush()
	{
		if (!IsDirty)
			return;
		mLastStart = .();
		let segments = mRange.mSegments;
		let gap = mRead - mWrite;
		if (gap < mSpills.Count)
		{
			for (int i < mSpills.Count - gap)
				segments.Insert(mRead, default(LiveRange.Segment));
		}
		else
			segments.RemoveRange(mWrite + mSpills.Count, gap - mSpills.Count);
		mRead = mWrite + mSpills.Count;
		MergeSpills();
	}
}

/// Finds out which values of a live range are connected, and splits the range if not all are.
class ConnectedVNInfoEqClasses
{
	LiveIntervals mIntervals;
	IntEqClasses mClasses ~ delete _;

	public this(LiveIntervals intervals)
	{
		mIntervals = intervals;
	}

	public int GetClass(VNInfo value) => mClasses[value.mID];

	/// Returns the number of classes.
	public int Classify(LiveRange range)
	{
		delete mClasses;
		mClasses = new .(range.mValues.Count);
		VNInfo used = null, unused = null;
		for (let value in range.mValues)
		{
			if (value.IsUnused)
			{
				if (unused != null)
					mClasses.Join(unused.mID, value.mID);
				unused = value;
				continue;
			}
			used = value;
			if (value.IsPHIDef)
			{
				for (let pred in mIntervals.mIndexes.GetBlock(value.mDef).mPredecessors)
				{
					let incoming = range.GetValueBefore(mIntervals.mIndexes.GetEnd(pred));
					if (incoming != null)
						mClasses.Join(value.mID, incoming.mID);
				}
			}
			else
			{
				// The instruction may read the register as well, or define only a part of it.
				let before = range.GetValueBefore(value.mDef);
				if (before != null)
					mClasses.Join(value.mID, before.mID);
			}
		}
		// Unused values are in the same class as the last one.
		if ((used != null) && (unused != null))
			mClasses.Join(used.mID, unused.mID);
		mClasses.Compress();
		return mClasses.mCount;
	}

	/// Moves the values of all classes but the first to new intervals, and changes the operands.
	public void Distribute(LiveInterval interval, List<LiveInterval> others, MachineRegisterInfo regInfo)
	{
		let operands = scope List<MachineOperand*>();
		for (let operand in regInfo.Operands(interval.mRegister))
			operands.Add(operand);
		for (let operand in operands)
		{
			let inst = operand.mParent;
			VNInfo value;
			if (inst.IsDebugValue)
				// The value before the debug value, which has no index.
				value = interval.Query(mIntervals.mIndexes.GetIndexBefore(inst)).ValueOut;
			else
			{
				let query = interval.Query(mIntervals.mIndexes.GetIndex(inst));
				value = operand.ReadsReg ? query.ValueIn : query.ValueDefined;
			}
			// An undef use may be where there is no value.
			if (value == null)
				continue;
			let number = GetClass(value);
			if (number != 0)
				operand.Reg = others[number - 1].mRegister;
		}
		let classes = scope List<int>();
		if (interval.HasSubRanges)
		{
			let parts = scope List<LiveRange>();
			for (let range in interval.SubRanges)
			{
				classes.Clear();
				parts.Clear();
				parts.Resize(mClasses.mCount - 1);
				for (let value in range.mValues)
				{
					int number = 0;
					if (!value.IsUnused)
					{
						number = GetClass(interval.GetValue(value.mDef));
						if ((number > 0) && (parts[number - 1] == null))
							parts[number - 1] = others[number - 1].CreateSubRange(range.mLanes);
					}
					classes.Add(number);
				}
				DistributeRange(range, parts, classes);
			}
			interval.RemoveEmptySubRanges();
		}
		classes.Clear();
		for (int i < interval.mValues.Count)
			classes.Add(mClasses[i]);
		let ranges = scope List<LiveRange>();
		for (let other in others)
			ranges.Add(other);
		DistributeRange(interval, ranges, classes);
	}

	/// Moves segments and values to other ranges. The number of the class of each value is given, where 0 stays.
	static void DistributeRange(LiveRange range, List<LiveRange> others, List<int> classes)
	{
		int count = 0;
		for (int i < range.mSegments.Count)
		{
			let segment = range.mSegments[i];
			let number = classes[segment.mValue.mID];
			if (number != 0)
				others[number - 1].mSegments.Add(segment);
			else
				range.mSegments[count++] = segment;
		}
		range.mSegments.RemoveRange(count, range.mSegments.Count - count);
		count = 0;
		for (int i < range.mValues.Count)
		{
			let value = range.mValues[i];
			if (classes[i] != 0)
			{
				let other = others[classes[i] - 1];
				value.mID = other.mValues.Count;
				other.mValues.Add(value);
			}
			else
			{
				value.mID = count;
				range.mValues[count++] = value;
			}
		}
		range.mValues.RemoveRange(count, range.mValues.Count - count);
	}
}
