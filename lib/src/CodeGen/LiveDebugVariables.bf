// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugVariables.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Where the places of a value are in a list, and what the debug value says besides them.
class DbgVariableValue
{
	public const int32 cUndef = -1;
	/// Upstream has 6 bits for the number of locations.
	const int cMaxLocations = 64;

	/// Without duplicates.
	public readonly List<int32> mLocations = new .() ~ delete _;
	public readonly bool mIsIndirect;
	public readonly bool mIsList;
	public readonly MDNode mExpression;

	public this(List<int32> locations, bool isIndirect, bool isList, MDNode expression)
	{
		mIsIndirect = isIndirect;
		mIsList = isList;
		var expression;
		for (let location in locations)
		{
			let known = mLocations.IndexOf(location);
			if (known < 0)
				mLocations.Add(location);
			else
				expression = DIExpr.ReplaceArg(expression, (.)mLocations.Count, (.)known);
		}
		if (mLocations.Count >= cMaxLocations)
		{
			let fragment = DIExpr.GetFragment(expression);
			expression = DIExpr.Get(expression.mContext, scope uint64[](DIExpr.cArg, 0));
			if (fragment.HasValue)
				expression = DIExpr.CreateFragment(expression, fragment.Value.mOffset, fragment.Value.mSize);
			mLocations.Clear();
			mLocations.Add(cUndef);
		}
		mExpression = expression;
	}

	public bool IsUndef => mLocations.IsEmpty || mLocations.Contains(cUndef);

	public bool Equals(DbgVariableValue other)
	{
		if (other == this)
			return true;
		if ((mLocations.Count != other.mLocations.Count) || (mIsIndirect != other.mIsIndirect) || (mIsList != other.mIsList) || (mExpression != other.mExpression))
			return false;
		for (int i < mLocations.Count)
		{
			if (mLocations[i] != other.mLocations[i])
				return false;
		}
		return true;
	}
}

/// All debug values of a variable, or of a part of one, while registers are allocated.
class DebugUserValue
{
	struct Segment
	{
		public SlotIndex mStart;
		public SlotIndex mStop;
		public DbgVariableValue mValue;
	}

	public readonly MDNode mVariable;
	public readonly MDNode mDebugLoc;
	/// Values that share a register, with others between, are in the same class. Its leader is the first one.
	DebugUserValue mLeader;
	public DebugUserValue mNext;
	/// Places that the values refer to by their index.
	List<MachineOperand> mLocations = new .() ~ delete _;
	/// Sorted, and without overlaps.
	List<Segment> mSegments = new .() ~ delete _;
	/// Starts that were moved to the start of the scope.
	HashSet<SlotIndex> mTrimmedDefs = new .() ~ delete _;
	/// All that were ever made.
	List<DbgVariableValue> mValues = new .() ~ DeleteContainerAndItems!(_);

	public this(MDNode variable, MDNode debugLoc)
	{
		mVariable = variable;
		mDebugLoc = debugLoc;
		mLeader = this;
	}

	// Classes

	public DebugUserValue Leader
	{
		get
		{
			var leader = mLeader;
			while (leader != leader.mLeader)
				leader = leader.mLeader;
			return mLeader = leader;
		}
	}

	/// Joins the classes of two values, of which the first can be null. Returns the leader.
	public static DebugUserValue Merge(DebugUserValue a, DebugUserValue b)
	{
		let second = b.Leader;
		if (a == null)
			return second;
		let first = a.Leader;
		if (first == second)
			return first;
		var end = second;
		while (end.mNext != null)
		{
			end.mLeader = first;
			end = end.mNext;
		}
		end.mLeader = first;
		end.mNext = first.mNext;
		first.mNext = second;
		return first;
	}

	// Segments

	DbgVariableValue Create(List<int32> locations, bool isIndirect, bool isList, MDNode expression)
	{
		let result = new DbgVariableValue(locations, isIndirect, isList, expression);
		mValues.Add(result);
		return result;
	}

	DbgVariableValue ChangeLocation(DbgVariableValue value, int32 old, int32 replacement)
	{
		let locations = scope List<int32>(value.mLocations);
		locations[locations.IndexOf(old)] = replacement;
		return Create(locations, value.mIsIndirect, value.mIsList, value.mExpression);
	}

	/// The first segment, from a place in the list, that ends after an index.
	int Find(SlotIndex index, int from = 0)
	{
		int place = from;
		while ((place < mSegments.Count) && (mSegments[place].mStop <= index))
			place++;
		return place;
	}

	/// Adds a segment before a place, and joins it with those beside it that have the same value. Returns where it is then.
	int Insert(int place, SlotIndex start, SlotIndex stop, DbgVariableValue value)
	{
		let joinsLeft = (place > 0) && (mSegments[place - 1].mStop == start) && mSegments[place - 1].mValue.Equals(value);
		let joinsRight = (place < mSegments.Count) && (mSegments[place].mStart == stop) && mSegments[place].mValue.Equals(value);
		if (joinsLeft)
		{
			mSegments[place - 1].mStop = joinsRight ? mSegments[place].mStop : stop;
			if (joinsRight)
				mSegments.RemoveAt(place);
			return place - 1;
		}
		if (joinsRight)
			mSegments[place].mStart = start;
		else
			mSegments.Insert(place, Segment() { mStart = start, mStop = stop, mValue = value });
		return place;
	}

	/// Changes the value of a segment, which can join it with those beside it. Returns where it is then.
	int SetValue(int place, DbgVariableValue value)
	{
		var place;
		mSegments[place].mValue = value;
		if ((place + 1 < mSegments.Count) && (mSegments[place + 1].mStart == mSegments[place].mStop) && mSegments[place + 1].mValue.Equals(value))
		{
			let start = mSegments[place].mStart;
			mSegments.RemoveAt(place);
			mSegments[place].mStart = start;
		}
		if ((place > 0) && (mSegments[place - 1].mStop == mSegments[place].mStart) && mSegments[place - 1].mValue.Equals(value))
		{
			let start = mSegments[place - 1].mStart;
			mSegments.RemoveAt(--place);
			mSegments[place].mStart = start;
		}
		return place;
	}

	// Locations

	/// The index of a location, which is added if it is new.
	int32 GetLocation(MachineOperand operand)
	{
		if (operand.IsReg)
		{
			if (!operand.Reg.IsValid)
				return DbgVariableValue.cUndef;
			for (int i < mLocations.Count)
			{
				if (mLocations[i].IsReg && (mLocations[i].Reg == operand.Reg) && (mLocations[i].SubReg == operand.SubReg))
					return (.)i;
			}
		}
		else
		{
			for (int i < mLocations.Count)
			{
				if (operand.IsIdenticalTo(mLocations[i]))
					return (.)i;
			}
		}
		var copy = operand;
		copy.mParent = null;
		copy.Detach();
		if (copy.IsReg)
			copy = .Use(copy.Reg, copy.State & ~(.Define | .Kill), copy.SubReg);
		mLocations.Add(copy);
		return (.)(mLocations.Count - 1);
	}

	void RemoveLocationIfUnused(int32 location)
	{
		for (let segment in ref mSegments)
		{
			if (segment.mValue.mLocations.Contains(location))
				return;
		}
		mLocations.RemoveAt(location);
		let locations = scope List<int32>();
		for (var segment in ref mSegments)
		{
			let value = segment.mValue;
			bool changes = false;
			locations.Clear();
			for (let old in value.mLocations)
			{
				let isAfter = (old != DbgVariableValue.cUndef) && (old > location);
				// Upstream compares undefined locations too, which only makes an equal value.
				changes |= isAfter;
				locations.Add(isAfter ? old - 1 : old);
			}
			if (changes)
				segment.mValue = Create(locations, value.mIsIndirect, value.mIsList, value.mExpression);
		}
	}

	public void AddDef(SlotIndex index, Span<MachineOperand> operands, bool isIndirect, bool isList, MDNode expression)
	{
		let locations = scope List<int32>();
		for (let operand in operands)
			locations.Add(GetLocation(operand));
		let value = Create(locations, isIndirect, isList, expression);
		let place = Find(index);
		if ((place == mSegments.Count) || (mSegments[place].mStart != index))
			Insert(place, index, index.NextSlot, value);
		else
			// A later DBG_VALUE at the same place overrides the older one.
			SetValue(place, value);
	}

	public void MapRegisters(LiveDebugVariables owner)
	{
		for (let location in ref mLocations)
		{
			if (location.IsReg && location.Reg.IsVirtual)
				owner.MapRegister(location.Reg, this);
		}
	}

	// Where the values are

	struct LocationRange
	{
		public int32 mLocation;
		public LiveInterval mInterval;
		public VNInfo mValue;
	}

	/// Extends a definition to the end of its block, or to where a register of it ends. In that case it gives the end and the registers.
	void ExtendDef(SlotIndex index, DbgVariableValue value, List<LocationRange> ranges, ref SlotIndex kill, List<int32> killed, LiveIntervals intervals)
	{
		var start = index;
		let indexes = intervals.mIndexes;
		var stop = indexes.GetEnd(indexes.GetBlock(start));
		var place = Find(start);
		for (let range in ranges)
		{
			let segment = range.mInterval.GetSegment(start);
			Runtime.Assert((segment != null) && (segment.mValue == range.mValue), "a debug value has a wrong live range");
			if (segment.mEnd < stop)
			{
				stop = segment.mEnd;
				kill = stop;
				killed.Clear();
				killed.Add(range.mLocation);
			}
			else if ((segment.mEnd == stop) && kill.IsValid)
				killed.Add(range.mLocation);
		}
		// There could already be a short definition at the start.
		if ((place < mSegments.Count) && (mSegments[place].mStart <= start))
		{
			// Stop when meeting a different location or an already extended interval.
			start = start.NextSlot;
			if (!mSegments[place].mValue.Equals(value) || (mSegments[place].mStop != start))
			{
				kill = .();
				return;
			}
			// This is a one-slot placeholder. Just skip it.
			place++;
		}
		// Limited by the next definition.
		if ((place < mSegments.Count) && (mSegments[place].mStart < stop))
		{
			stop = mSegments[place].mStart;
			kill = .();
		}
		if (start < stop)
			Insert(place, start, stop, value);
	}

	/// The value may live on in registers that the killed ones were copied to.
	void AddDefsFromCopies(DbgVariableValue value, List<int32> killed, SlotIndex killedAt, List<(SlotIndex mIndex, DbgVariableValue mValue)> definitions,
		MachineRegisterInfo regInfo, LiveIntervals intervals)
	{
		// Don't track copies from physregs, there are too many uses.
		for (let location in killed)
		{
			if (!mLocations[location].Reg.IsVirtual)
				return;
		}
		// Collect all the (vreg, valno) pairs that are copies of the intervals.
		let copies = scope List<(int32 mLocation, LiveInterval mInterval, VNInfo mValue)>();
		for (let location in killed)
		{
			for (let operand in regInfo.UsesNoDebug(mLocations[location].Reg))
			{
				let inst = operand.mParent;
				// Copies of the full value.
				if ((operand.SubReg != 0) || !inst.IsCopy)
					continue;
				let dest = inst[0].Reg;
				// Don't follow copies to physregs. These are usually setting up call arguments, and the argument registers are always call clobbered.
				if (!dest.IsVirtual)
					continue;
				// Is the value extended to reach this copy? If not, another def may be blocking it, or we are looking at a wrong value of the interval.
				let index = intervals.mIndexes[inst];
				let place = Find(index.GetRegSlot(true));
				if ((place == mSegments.Count) || !mSegments[place].mValue.Equals(value))
					continue;
				if (!intervals.Has(dest))
					continue;
				let destInterval = intervals[dest];
				copies.Add((location, destInterval, destInterval.GetValue(index.GetRegSlot())));
			}
		}
		if (copies.IsEmpty)
			return;
		// Try to add defs of the copied values for the kill point. Check that there isn't already a def there.
		let place = Find(killedAt);
		if ((place < mSegments.Count) && (mSegments[place].mStart <= killedAt))
			return;
		var newValue = value;
		for (let location in killed)
		{
			bool isFound = false;
			for (let copy in copies)
			{
				if ((copy.mLocation != location) || (copy.mInterval.GetValue(killedAt) != copy.mValue))
					continue;
				let inst = intervals.mIndexes.GetInstr(copy.mValue.mDef);
				newValue = ChangeLocation(newValue, location, GetLocation(inst[0]));
				isFound = true;
				break;
			}
			// If there are any killed locations that we can't find a copy for, we can't extend the variable value.
			if (!isFound)
				return;
		}
		Insert(place, killedAt, killedAt.NextSlot, newValue);
		definitions.Add((killedAt, newValue));
	}

	public void ComputeIntervals(MachineRegisterInfo regInfo, LiveIntervals intervals, LexicalScopes scopes)
	{
		// Collect all defs to be extended, without undefs.
		let definitions = scope List<(SlotIndex mIndex, DbgVariableValue mValue)>();
		for (let segment in ref mSegments)
		{
			if (!segment.mValue.IsUndef)
				definitions.Add((segment.mStart, segment.mValue));
		}
		let ranges = scope List<LocationRange>();
		let killed = scope List<int32>();
		// This may grow.
		for (int i = 0; i < definitions.Count; i++)
		{
			let (index, value) = definitions[i];
			ranges.Clear();
			bool extends = false;
			for (let location in value.mLocations)
			{
				let operand = mLocations[location];
				if (!operand.IsReg || !operand.Reg.IsVirtual)
				{
					extends |= !operand.IsReg;
					continue;
				}
				extends = true;
				if (!intervals.Has(operand.Reg))
					continue;
				let interval = intervals[operand.Reg];
				let live = interval.GetValue(index);
				if (live != null)
					ranges.Add(.() { mLocation = location, mInterval = interval, mValue = live });
			}
			if (!extends)
				continue;
			SlotIndex kill = .();
			killed.Clear();
			ExtendDef(index, value, ranges, ref kill, killed, intervals);
			if (!kill.IsValid)
				continue;
			bool hasSubReg = false;
			for (let location in killed)
				hasSubReg |= mLocations[location].SubReg != 0;
			if (!hasSubReg)
				AddDefsFromCopies(value, killed, kill, definitions, regInfo, intervals);
		}
		TrimToScope(intervals.mIndexes, scopes);
	}

	/// Erases all the undefs outside the scope of an inlined variable, and starts values at the start of the scope.
	void TrimToScope(SlotIndexes indexes, LexicalScopes scopes)
	{
		// The computed intervals may extend beyond the range of the debug location's lexical scope. In this case, splitting of an interval can result in an
		// interval outside of the scope being created, causing extra unnecessary DBG_VALUEs to be emitted. To prevent this, trim the intervals to the lexical
		// scope in the case of inlined variables, since heavy inlining may cause production of dramatically big number of DBG_VALUEs to be generated.
		if (mDebugLoc.GetNode("inlinedAt") == null)
			return;
		let lexicalScope = scopes.FindScope(mDebugLoc);
		if (lexicalScope == null)
			return;
		SlotIndex previousEnd = .();
		int place = 0;
		if (mSegments.IsEmpty)
			return;
		for (let range in lexicalScope.mRanges)
		{
			var start = indexes[range.mFirst];
			var end = indexes[range.mLast];
			// Variable locations at the first instruction of a block should be based on the block's SlotIndex, not the first instruction's index.
			if (range.mFirst == range.mFirst.mParent.mFirst)
				start = indexes.GetIndexBefore(range.mFirst);
			// At the start of each iteration the place has been advanced so that its stop is after the previous end. Check for overlap.
			if (previousEnd.IsValid && (mSegments[place].mStart < previousEnd))
			{
				// Clamp the end and insert a new location if the interval overlaps the next range.
				let old = mSegments[place];
				mSegments[place].mStop = previousEnd;
				place++;
				if (start < old.mStop)
					place = Insert(place, start, old.mStop, old.mValue);
			}
			// Advance until its stop is after the start.
			place = Find(start, place);
			if (place == mSegments.Count)
				return;
			// The end of the lexical scope range is inclusive.
			if (mSegments[place].mStart < start)
			{
				mSegments[place].mStart = start;
				mTrimmedDefs.Add(start);
			}
			end = end.NextIndex;
			place = Find(end, place);
			if (place == mSegments.Count)
				return;
			previousEnd = end;
		}
		// Check for overlap with the end of the final range.
		if (previousEnd.IsValid && (mSegments[place].mStart < previousEnd))
			mSegments[place].mStop = previousEnd;
	}

	// Changes by the register allocator

	bool SplitLocation(int32 old, Span<Register> registers, LiveIntervals intervals)
	{
		bool changed = false;
		for (let register in registers)
		{
			let interval = intervals[register];
			if (interval.IsEmpty)
				continue;
			// Don't allocate the new location number until it is needed.
			var location = DbgVariableValue.cUndef;
			// Iterate over the overlaps between the map and the interval.
			var place = Find(interval.Start);
			if (place == mSegments.Count)
				continue;
			var live = interval.AdvanceTo(0, mSegments[place].mStart);
			while ((place < mSegments.Count) && (live < interval.mSegments.Count))
			{
				// At this point, we know that the place's stop is after the start of the live segment.
				live = interval.AdvanceTo(live, mSegments[place].mStart);
				if (live == interval.mSegments.Count)
					break;
				let segment = interval.mSegments[live];
				// Now the end of the live segment is after the start at the place. Do we have an overlap?
				if (mSegments[place].mValue.mLocations.Contains(old) && (segment.mStart < mSegments[place].mStop))
				{
					// Overlapping correct location. Allocate the new number now.
					if (location == DbgVariableValue.cUndef)
					{
						location = GetLocation(.Use(register, mLocations[old].SubReg));
						changed = true;
					}
					let start = mSegments[place].mStart;
					let stop = mSegments[place].mStop;
					let oldValue = mSegments[place].mValue;
					// Trim the segment down to the overlap.
					if (start < segment.mStart)
						mSegments[place].mStart = segment.mStart;
					if (stop > segment.mEnd)
						mSegments[place].mStop = segment.mEnd;
					// Change the value in the overlap. This may trigger coalescing.
					place = SetValue(place, ChangeLocation(oldValue, old, location));
					// Re-insert any removed old ranges.
					if (start < mSegments[place].mStart)
						place = Insert(place, start, mSegments[place].mStart, oldValue) + 1;
					if (stop > mSegments[place].mStop)
						place = Insert(place + 1, segment.mEnd, stop, oldValue) - 1;
				}
				// Advance to the next overlap.
				if (segment.mEnd < mSegments[place].mStop)
				{
					if (++live == interval.mSegments.Count)
						break;
					place = Find(interval.mSegments[live].mStart, place);
				}
				else
				{
					if (++place == mSegments.Count)
						break;
					live = interval.AdvanceTo(live, mSegments[place].mStart);
				}
			}
		}
		// Finally, remove the old location if it is unused now. Other values may keep it while the interval is spilled.
		RemoveLocationIfUnused(old);
		return changed;
	}

	public bool SplitRegister(Register old, Span<Register> registers, LiveIntervals intervals)
	{
		bool changed = false;
		// Split locations referring to the old register. Iterate backwards so splitLocation can safely erase unused locations.
		for (int i = mLocations.Count - 1; i >= 0; i--)
		{
			if (mLocations[i].IsReg && (mLocations[i].Reg == old))
				changed |= SplitLocation((.)i, registers, intervals);
		}
		return changed;
	}

	/// Replaces virtual registers by physical ones and stack slots. The result has the offsets into the slots, by the index of the location.
	public void RewriteLocations(VirtRegMap map, MachineFunction func, Dictionary<int32, int> spillOffsets)
	{
		// Build a set of new locations with new numbers so we can coalesce our IntervalMap if two vreg intervals collapse to the same physical location.
		let locations = scope List<MachineOperand>();
		let numbers = scope List<int32>();
		spillOffsets.Clear();
		for (var operand in mLocations)
		{
			bool isSpilled = false;
			int offset = 0;
			if (operand.IsReg && operand.Reg.IsVirtual)
			{
				let register = operand.Reg;
				if (map.IsAssigned(register) && map.HasPhysical(register))
					operand.SubstPhysical(map.GetPhysical(register), func.mRegisterInfo);
				else if (map.GetStackSlot(register) != VirtRegMap.cNoStackSlot)
				{
					// Retrieve the stack slot offset.
					func.mInstrInfo.GetStackSlotRange(func.mRegInfo.GetClass(register), operand.SubReg, ?, out offset);
					operand = .Frame(map.GetStackSlot(register));
					isSpilled = true;
				}
				else
					operand = .Use(.None);
			}
			// Insert this location if it doesn't already exist and record a mapping from the old number to the new number.
			int index = 0;
			while ((index < locations.Count) && !locations[index].IsIdenticalTo(operand))
				index++;
			if (index == locations.Count)
			{
				locations.Add(operand);
				if (isSpilled)
					spillOffsets[(.)index] = offset;
			}
			numbers.Add((.)index);
		}
		mLocations.Clear();
		mLocations.AddRange(locations);
		// Upstream does not join segments here either.
		let changed = scope List<int32>();
		for (var segment in ref mSegments)
		{
			let value = segment.mValue;
			changed.Clear();
			for (let location in value.mLocations)
				changed.Add((location == DbgVariableValue.cUndef) ? location : numbers[location]);
			segment.mValue = Create(changed, value.mIsIndirect, value.mIsList, value.mExpression);
		}
	}

	// Writing the instructions

	/// The next place to insert the value again, after a definition of a register of it. Null if the end or the last instruction of the range comes first.
	static bool FindNextInsertLocation(MachineInstr start, SlotIndex stop, List<MachineOperand> operands, SlotIndexes indexes, TargetRegisterInfo registerInfo,
		out MachineInstr result)
	{
		result = null;
		for (var inst = start; (inst != null) && !inst.IsTerminator; inst = inst.NextBundle)
		{
			if (indexes.HasIndex(inst) && SlotIndex.IsEarlierEqualInstr(stop, indexes[inst]))
				break;
			for (let operand in operands)
			{
				if (operand.IsReg && operand.Reg.IsPhysical && inst.DefinesRegister(operand.Reg.Physical, registerInfo))
				{
					result = inst.NextBundle;
					// At the end of the block upstream stops.
					return result != null;
				}
			}
		}
		return false;
	}

	void InsertDebugValue(MachineBasicBlock block, SlotIndex start, SlotIndex stop, DbgVariableValue value, Dictionary<int32, int> spillOffsets,
		LiveDebugVariables owner)
	{
		let func = block.mFunc;
		let indexes = owner.mIntervals.mIndexes;
		// Only search within the current block.
		let end = SlotIndex.Min(indexes.GetEnd(block), stop);
		var before = owner.FindInsertLocation(block, start);
		let operands = scope List<MachineOperand>();
		let isUndef = value.IsUndef;
		for (let location in value.mLocations)
			operands.Add(isUndef ? .Use(.None) : mLocations[location]);
		var expression = value.mExpression;
		var isIndirect = value.mIsIndirect;
		for (int i < value.mLocations.Count)
		{
			if (isUndef)
				continue;
			if (!spillOffsets.TryGetValue(value.mLocations[i], let offset))
				continue;
			// If the location was spilled, the new DBG_VALUE will be indirect. If the original DBG_VALUE was indirect, we need to add DW_OP_deref to indicate
			// that the original virtual register was a pointer. Also, add the stack slot offset for the spilled register to the expression.
			let ops = scope List<uint64>();
			DIExpr.AppendOffset(ops, offset);
			if (!value.mIsList)
			{
				if (isIndirect)
					ops.Add(DIExpr.cDeref);
				expression = DIExpr.Prepend(expression, ops, false);
				isIndirect = true;
			}
			else
			{
				ops.Add(DIExpr.cDeref);
				expression = DIExpr.AppendOpsToArg(expression, ops, (.)i, false);
			}
		}
		while (true)
		{
			MachineInstr inst;
			if (value.mIsList)
			{
				inst = func.CreateInstr(TargetOpcode.DBG_VALUE_LIST, mDebugLoc);
				inst.Add(.Metadata(mVariable));
				inst.Add(.Metadata(expression));
				for (let operand in operands)
					inst.Add(operand);
			}
			else
				inst = func.CreateDebugValue(mDebugLoc, isIndirect, operands[0], mVariable, expression);
			block.Insert(inst, before);
			// Continue and insert DBG_VALUES after every redefinition of a register associated with the debug value within the range.
			if (!FindNextInsertLocation(before, end, operands, indexes, func.mRegisterInfo, out before))
				break;
		}
	}

	public void EmitDebugValues(Dictionary<int32, int> spillOffsets, LiveDebugVariables owner)
	{
		let indexes = owner.mIntervals.mIndexes;
		for (let segment in mSegments)
		{
			var start = segment.mStart;
			// If the interval start was trimmed to the lexical scope insert the DBG_VALUE at the previous index (otherwise it appears after the first
			// instruction in the range).
			if (mTrimmedDefs.Contains(start))
				start = start.PrevIndex;
			var block = indexes.GetBlock(start);
			InsertDebugValue(block, start, segment.mStop, segment.mValue, spillOffsets, owner);
			// This interval may span multiple basic blocks. Insert a DBG_VALUE into each one.
			while (segment.mStop > indexes.GetEnd(block))
			{
				start = indexes.GetEnd(block);
				block = block.mNext;
				if (block == null)
					return;
				InsertDebugValue(block, start, segment.mStop, segment.mValue, spillOffsets, owner);
			}
		}
	}
}

/// Keeps debug instructions apart from the function while registers are allocated, and puts them back with the registers and stack slots they have then.
class LiveDebugVariables
{
	struct PHIPosition
	{
		public SlotIndex mIndex;
		public Register mRegister;
		public int mSubReg;
	}

	struct UserLabel
	{
		public MDNode mLabel;
		public MDNode mDebugLoc;
		public SlotIndex mIndex;
	}

	struct StashedInstr
	{
		public MachineInstr mInst;
		public SlotIndex mIndex;
		public MachineBasicBlock mBlock;
	}

	MachineFunction mFunc;
	public LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	/// Where the values of PHI instructions are, by the number they have in instruction references.
	Dictionary<int32, PHIPosition> mPHIPositions = new .() ~ delete _;
	Dictionary<Register, List<int32>> mRegisterPHIs = new .() ~ DeleteDictionaryAndValues!(_);
	/// Instructions that do not need an update.
	List<StashedInstr> mStashed = new .() ~ delete _;
	List<DebugUserValue> mUserValues = new .() ~ DeleteContainerAndItems!(_);
	List<UserLabel> mUserLabels = new .() ~ delete _;
	Dictionary<Register, DebugUserValue> mRegisterClasses = new .() ~ delete _;
	Dictionary<DebugVariable, DebugUserValue> mVariables = new .() ~ delete _;
	/// The last instruction at the start of a block that values are not put in front of.
	Dictionary<MachineBasicBlock, MachineInstr> mSkipped = new .() ~ delete _;

	/// Takes the debug instructions out of the function.
	public this(MachineFunction func, LiveIntervals intervals)
	{
		mFunc = func;
		mIntervals = intervals;
		mIndexes = intervals.mIndexes;
		if (func.mSource.Subprogram == null)
		{
			RemoveDebugInstrs();
			return;
		}
		CollectDebugValues();
		if (!mUserValues.IsEmpty)
		{
			let scopes = scope LexicalScopes();
			scopes.Initialize(func.mSource.mModule);
			scopes.ScanFunction(func);
			for (let value in mUserValues)
			{
				value.ComputeIntervals(func.mRegInfo, intervals, scopes);
				value.MapRegisters(this);
			}
		}
		for (let (number, position) in func.mDebugPHIPositions)
		{
			mPHIPositions[number] = .() { mIndex = mIndexes.GetStart(position.mBlock), mRegister = position.mRegister, mSubReg = position.mSubReg };
			AddRegisterPHI(position.mRegister, number);
		}
	}

	public ~this()
	{
		// They are here if the function was not finished.
		for (let stashed in ref mStashed)
			delete stashed.mInst;
	}

	void RemoveDebugInstrs()
	{
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.mFirst; inst != null;)
			{
				let next = inst.mNext;
				if (inst.IsDebugInstr)
					inst.Erase();
				inst = next;
			}
		}
	}

	void AddRegisterPHI(Register register, int32 number)
	{
		if (mRegisterPHIs.TryAdd(register, ?, let list))
			*list = new .();
		(*list).Add(number);
	}

	// Collecting

	void CollectDebugValues()
	{
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.mFirst; inst != null;)
			{
				// Use the first debug instruction in the sequence to get a SlotIndex for following consecutive debug instructions.
				if (!inst.IsDebugOrPseudoInstr)
				{
					inst = inst.NextBundle;
					continue;
				}
				// Debug instructions have no slot index. Use the previous non-debug instruction's SlotIndex as its SlotIndex.
				let index = (inst == block.mFirst) ? mIndexes.GetStart(block) : mIndexes[inst.PrevBundle].GetRegSlot();
				// Handle consecutive debug instructions with the same slot index.
				repeat
				{
					let next = inst.NextBundle;
					// In instruction referencing mode, pass each instr to handleDebugInstr to be unlinked.
					if (mFunc.mUseDebugInstrRef && (inst.IsNonListDebugValue || inst.IsDebugPHI || inst.IsDebugRef))
					{
						block.Remove(inst);
						mStashed.Add(.() { mInst = inst, mIndex = index, mBlock = block });
					}
					else if (inst.IsDebugValue)
					{
						AddDebugValue(inst, index);
						inst.Erase();
					}
					else if (inst.IsDebugLabel)
					{
						AddDebugLabel(inst, index);
						inst.Erase();
					}
					inst = next;
				}
				while ((inst != null) && inst.IsDebugOrPseudoInstr);
			}
		}
	}

	void AddDebugValue(MachineInstr inst, SlotIndex index)
	{
		// Detect invalid DBG_VALUE instructions, with a debug-use of a virtual register that hasn't been defined yet. If we do not remove those here, then we
		// may re-insert a DBG_VALUE instruction after register allocation with an incorrect location.
		bool isDiscarded = false;
		let (first, end) = inst.DebugOperandRange;
		let operands = scope List<MachineOperand>();
		for (int i = first; i < end; i++)
		{
			operands.Add(inst[i]);
			if (!inst[i].IsReg || !inst[i].Reg.IsVirtual)
				continue;
			// The DBG_VALUE is described by a virtual register that is not live. Discard the DBG_VALUE.
			if (!mIntervals.Has(inst[i].Reg) || (mIntervals[inst[i].Reg].Query(index).ValueOutOrDead == null))
				isDiscarded = true;
		}
		let expression = (MDNode)inst.DebugExpression.Metadata;
		let variable = inst.DescribedVariable;
		if (mVariables.TryAdd(variable, ?, let value))
		{
			*value = new .(variable.mVariable, inst.mDebugLoc);
			mUserValues.Add(*value);
		}
		if (isDiscarded)
		{
			for (var operand in ref operands)
				operand = .Use(.None);
		}
		(*value).AddDef(index, operands, inst.IsIndirectDebugValue && !isDiscarded, inst.IsDebugValueList, expression);
	}

	void AddDebugLabel(MachineInstr inst, SlotIndex index)
	{
		let label = (MDNode)inst[0].Metadata;
		let inlinedAt = inst.mDebugLoc.GetNode("inlinedAt");
		for (let known in ref mUserLabels)
		{
			if ((known.mLabel == label) && (known.mDebugLoc.GetNode("inlinedAt") == inlinedAt) && (known.mIndex == index))
				return;
		}
		mUserLabels.Add(.() { mLabel = label, mDebugLoc = inst.mDebugLoc, mIndex = index });
	}

	public void MapRegister(Register register, DebugUserValue value)
	{
		mRegisterClasses.TryGetValue(register, let leader);
		mRegisterClasses[register] = DebugUserValue.Merge(leader, value);
	}

	DebugUserValue FindClass(Register register) => mRegisterClasses.TryGetValue(register, let value) ? value.Leader : null;

	// Changes by the register allocator

	/// A register was split into others, which have their live ranges already. Where none of them is live the values keep the old one, which may be in memory.
	public void SplitRegister(Register old, Span<Register> registers)
	{
		SplitPHIRegister(old, registers);
		bool changed = false;
		for (var value = FindClass(old); value != null; value = value.mNext)
			changed |= value.SplitRegister(old, registers, mIntervals);
		if (!changed)
			return;
		// Map all of the new virtual registers.
		let value = FindClass(old);
		for (let register in registers)
			MapRegister(register, value);
	}

	void SplitPHIRegister(Register old, Span<Register> registers)
	{
		if (!(mRegisterPHIs.GetAndRemove(old) case .Ok(let entry)))
			return;
		defer delete entry.value;
		// Iterate over all the debug instruction numbers affected by this split.
		for (let number in entry.value)
		{
			var position = ref mPHIPositions[number];
			// Find the new register that covers this position.
			for (let register in registers)
			{
				if (mIntervals[register].IsLiveAt(position.mIndex))
				{
					position.mRegister = register;
					AddRegisterPHI(register, number);
					break;
				}
			}
			// If none of the new registers covers it, the value should have been spilled.
		}
	}

	// Putting instructions back

	/// The instruction to put a debug instruction for an index in front of, or null for the end of the block.
	public MachineInstr FindInsertLocation(MachineBasicBlock block, SlotIndex index)
	{
		let start = mIndexes.GetStart(block);
		var current = index.BaseIndex;
		// Try to find an insert location by going backwards from the index.
		MachineInstr inst;
		while ((inst = mIndexes.GetInstr(current)) == null)
		{
			// We've reached the beginning of the block.
			if (current == start)
			{
				// Retrieve the last PHI/Label/Debug location found when calling SkipPHIsLabelsAndDebug last time. Start searching from there.
				let begin = mSkipped.TryGetValue(block, let skipped) ? skipped.NextBundle : block.mFirst;
				let result = block.SkipPHIsLabelsAndDebug(begin);
				if (result != begin)
					mSkipped[block] = (result != null) ? result.PrevBundle : block.LastBundle;
				return result;
			}
			current = current.PrevIndex;
		}
		// Don't insert anything after the first terminator, though.
		return MachineBasicBlock.SkipDebugForward(inst.IsTerminator ? block.FirstTerminator : inst.NextBundle, false);
	}

	/// Puts all debug instructions back into the function, when registers have their final places.
	public void EmitDebugValues(VirtRegMap map)
	{
		let spillOffsets = scope Dictionary<int32, int>();
		for (let value in mUserValues)
		{
			value.RewriteLocations(map, mFunc, spillOffsets);
			value.EmitDebugValues(spillOffsets, this);
		}
		for (let label in ref mUserLabels)
		{
			let block = mIndexes.GetBlock(label.mIndex);
			let inst = mFunc.CreateInstr(TargetOpcode.DBG_LABEL, label.mDebugLoc);
			inst.Add(.Metadata(label.mLabel));
			block.Insert(inst, FindInsertLocation(block, label.mIndex));
		}
		EmitPHIs(map);
		EmitStashed();
		mSkipped.Clear();
	}

	void EmitPHIs(VirtRegMap map)
	{
		let numbers = scope List<int32>(mPHIPositions.Keys);
		numbers.Sort();
		for (let number in numbers)
		{
			let position = mPHIPositions[number];
			let register = position.mRegister;
			let block = mIndexes.GetBlock(position.mIndex);
			if (map.IsAssigned(register) && map.HasPhysical(register))
			{
				var physical = map.GetPhysical(register);
				if (position.mSubReg != 0)
					physical = mFunc.mRegisterInfo.GetSubReg(physical, position.mSubReg);
				let inst = mFunc.CreateInstr(TargetOpcode.DBG_PHI, null);
				inst.Use(physical).Imm(number);
				block.Insert(inst, block.mFirst);
			}
			else if (map.GetStackSlot(register) != VirtRegMap.cNoStackSlot)
			{
				let regClass = mFunc.mRegInfo.GetClass(register);
				// The value may be in a part of the slot. Only the start can be described.
				if (!mFunc.mInstrInfo.GetStackSlotRange(regClass, position.mSubReg, ?, let offset) || (offset != 0))
					continue;
				let bits = (position.mSubReg != 0) ? (int)mFunc.mRegisterInfo.GetSubRegIndexInfo(position.mSubReg).mSize : (int)regClass.mRegSize;
				let inst = mFunc.CreateInstr(TargetOpcode.DBG_PHI, null);
				inst.Frame(map.GetStackSlot(register)).Imm(number).Imm(bits);
				block.Insert(inst, block.mFirst);
			}
		}
		mFunc.mDebugPHIPositions.Clear();
	}

	void EmitStashed()
	{
		for (int i = 0; i < mStashed.Count;)
		{
			let (index, block) = (mStashed[i].mIndex, mStashed[i].mBlock);
			MachineInstr before;
			// Start block index: find the first non-debug instr in the block, and insert before it.
			if (index == mIndexes.GetStart(block))
				before = FindInsertLocation(block, index);
			else if (let position = mIndexes.GetInstr(index))
				// Insert at the end of any debug instructions.
				before = MachineBasicBlock.SkipDebugForward(position.NextBundle, false);
			else
			{
				// Insert before the next instruction that remains, or at the end of the block.
				let end = mIndexes.GetEnd(block);
				var next = index;
				before = null;
				while (next < end)
				{
					before = mIndexes.GetInstr(next);
					if (before != null)
						break;
					next = mIndexes.GetNextNonNullIndex(next);
				}
				if (before == null)
					before = block.FirstTerminator;
			}
			// All that have the same index, in the same order.
			repeat
			{
				block.Insert(mStashed[i++].mInst, before);
			}
			while ((i < mStashed.Count) && (mStashed[i].mIndex == index));
		}
		mStashed.Clear();
	}
}
