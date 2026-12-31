// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the editor in llvm/lib/CodeGen/SplitKit.cpp and llvm/lib/CodeGen/SplitKit.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Replaces a register by several ones with copies in between. The caller says where each one is used; interval 0 gets the rest. Registers whose parts
/// are live separately are not supported.
class SplitEditor
{
	/// What happens to the rest, which will be in memory.
	public enum SpillMode
	{
		/// It does not overlap the other intervals.
		case Partition;
		/// It can overlap them, so that there are as few copies to it as possible.
		case Size;
		/// The same, but copies are only moved to where they are not executed more often.
		case Speed;
	}

	struct MappedValue
	{
		/// The only new value for the value of the parent, or null if it must be computed from the definitions.
		public VNInfo mValue;
		/// Whether that is so although there may be only one definition.
		public bool mIsForced;
	}

	struct DominatingPoint
	{
		public MachineBasicBlock mBlock;
		public SlotIndex mIndex;
	}

	SplitAnalysis mAnalysis;
	LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	VirtRegMap mMap;
	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	MachineDominatorTree mDominators;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineBlockFrequencyInfo mFrequencies;
	VirtRegAuxInfo mWeights;

	LiveRangeEdit mEdit;
	/// The interval to which code is added.
	int mOpen;
	SpillMode mMode;
	/// Where another interval than 0 is used.
	IntervalMap<SlotIndex, int> mAssignments = new .() ~ delete _;
	/// By interval and number of the parent's value.
	Dictionary<int64, MappedValue> mValues = new .() ~ delete _;
	/// The second one is for all intervals but 0 if they can overlap it.
	LiveIntervalCalc[2] mCalcs = .(new .(), new .()) ~ { delete _[0]; delete _[1]; };

	public this(SplitAnalysis analysis, VirtRegMap map, MachineDominatorTree dominators, MachineBlockFrequencyInfo frequencies, VirtRegAuxInfo weights)
	{
		mAnalysis = analysis;
		mIntervals = analysis.mIntervals;
		mIndexes = mIntervals.mIndexes;
		mMap = map;
		mFunc = map.mFunc;
		mRegInfo = mFunc.mRegInfo;
		mInstrInfo = mFunc.mInstrInfo;
		mRegisterInfo = mFunc.mRegisterInfo;
		mDominators = dominators;
		mFrequencies = frequencies;
		mWeights = weights;
	}

	/// Prepares for a new split.
	public void Reset(LiveRangeEdit edit, SpillMode mode = .Partition)
	{
		mEdit = edit;
		mMode = mode;
		mOpen = 0;
		mAssignments.Clear();
		mValues.Clear();
		mCalcs[0].Reset(mFunc, mIndexes, mDominators, mIntervals.mAlloc);
		if (mode != .Partition)
			mCalcs[1].Reset(mFunc, mIndexes, mDominators, mIntervals.mAlloc);
	}

	LiveIntervalCalc GetCalc(int number) => mCalcs[((mMode != .Partition) && (number != 0)) ? 1 : 0];
	LiveInterval GetInterval(int number) => mIntervals[mEdit[number]];
	static int64 GetKey(int number, VNInfo parentValue) => ((int64)number << 32) | (int64)parentValue.mID;

	/// Defines a value of an interval that is a copy of one of the parent. It is mapped to it if it is the only one.
	VNInfo DefineValue(int number, VNInfo parentValue, SlotIndex index)
	{
		let interval = GetInterval(number);
		let value = interval.CreateValue(index, mIntervals.mAlloc);
		if (mValues.TryAdd(GetKey(number, parentValue), ?, var mapped))
		{
			*mapped = .() { mValue = value };
			return value;
		}
		// This is a complex mapping now.
		if (mapped.mValue != null)
		{
			interval.CreateDeadDef(mapped.mValue);
			*mapped = default;
		}
		interval.CreateDeadDef(value);
		return value;
	}

	/// Has the live range of a value computed from the uses.
	void ForceRecompute(int number, VNInfo parentValue)
	{
		// The dictionary leaves the value of a new entry uninitialized.
		if (!mValues.TryAdd(GetKey(number, parentValue), ?, var mapped) && (mapped.mValue != null))
			GetInterval(number).CreateDeadDef(mapped.mValue);
		*mapped = .() { mIsForced = true };
	}

	SlotIndex BuildCopy(Register source, Register dest, MachineBasicBlock block, MachineInstr before, bool isLate)
	{
		let copy = mFunc.Build(block, before, TargetOpcode.COPY).Def(dest).Use(source);
		copy.mFlags |= .LRSplit;
		return mIndexes.Insert(copy, isLate).GetRegSlot();
	}

	/// Whether the class of the new register would get smaller when an instruction defines it in place of a copy.
	bool RematIncreasesRestriction(MachineInstr def, SlotIndex use)
	{
		let user = mIndexes.GetInstr(use);
		if (user == null)
			return false;
		let defClass = def.GetClassConstraint(0, mInstrInfo, mRegisterInfo);
		if (defClass == null)
			return false;
		let superClass = mRegisterInfo.GetLargestLegalSuperClass(mRegInfo.GetClass(mEdit.mParent.mRegister), mFunc);
		let useClass = user.GetClassConstraintEffect(def[0].Reg, superClass, mInstrInfo, mRegisterInfo, true);
		return useClass.HasSubClass(defClass);
	}

	/// Puts code before an instruction that makes a value of the parent available in an interval.
	VNInfo DefineFromParent(int number, VNInfo parentValue, SlotIndex use, MachineBasicBlock block, MachineInstr before)
	{
		let register = mEdit[number];
		let isLate = number != 0;
		let originalValue = mIntervals[mMap.GetOriginal(register)].GetValue(use);
		if (originalValue != null)
		{
			let def = mIndexes.GetInstr(originalValue.mDef);
			if ((def != null) && mInstrInfo.IsAsCheapAsAMove(def) && mEdit.CanRematerializeAt(def, use) && !RematIncreasesRestriction(def, use))
				return DefineValue(number, parentValue, mEdit.RematerializeAt(block, before, register, parentValue, def, isLate));
		}
		return DefineValue(number, parentValue, BuildCopy(mEdit.mParent.mRegister, register, block, before, isLate));
	}

	/// Starts a new interval and returns its number.
	public int Open()
	{
		// The first one is for the rest.
		if (mEdit.IsEmpty)
			mEdit.CreateEmptyInterval();
		mOpen = mEdit.Count;
		mEdit.CreateEmptyInterval();
		return mOpen;
	}

	/// Goes on with an interval that has been opened.
	public void Select(int number)
	{
		Runtime.Assert((number != 0) && (number < mEdit.Count), "can only select previously opened interval");
		mOpen = number;
	}

	/// Enters the open interval before an instruction. Returns the first index at which it is live.
	public SlotIndex EnterBefore(SlotIndex index)
	{
		let start = index.BaseIndex;
		let parentValue = mEdit.mParent.GetValue(start);
		if (parentValue == null)
			return start;
		let inst = mIndexes.GetInstr(start);
		return DefineFromParent(mOpen, parentValue, start, inst.mParent, inst).mDef;
	}

	public SlotIndex EnterAfter(SlotIndex index)
	{
		let boundary = index.BoundaryIndex;
		let parentValue = mEdit.mParent.GetValue(boundary);
		if (parentValue == null)
			return boundary;
		let inst = mIndexes.GetInstr(boundary);
		return DefineFromParent(mOpen, parentValue, boundary, inst.mParent, inst.NextBundle).mDef;
	}

	/// Enters the open interval at the end of a block and uses it from there.
	public SlotIndex EnterAtEnd(MachineBasicBlock block)
	{
		let end = mIndexes.GetEnd(block);
		var last = end.PrevSlot;
		var parentValue = mEdit.mParent.GetValue(last);
		if (parentValue == null)
			return end;
		let splitPoint = mAnalysis.GetLastSplitPoint(block);
		if (splitPoint < last)
		{
			// The value may be defined after the split point.
			last = splitPoint;
			parentValue = mEdit.mParent.GetValue(last);
			if (parentValue == null)
				return end;
		}
		let value = DefineFromParent(mOpen, parentValue, last, block, mAnalysis.GetLastSplitInstr(block));
		Use(value.mDef, end);
		return value.mDef;
	}

	/// Uses the open interval between two indices.
	public void Use(SlotIndex start, SlotIndex end)
	{
		Runtime.Assert(mOpen != 0, "no interval is open");
		mAssignments.Insert(start, end, mOpen);
	}

	/// Leaves the open interval after an instruction. Returns the first index at which it is not live any more.
	public SlotIndex LeaveAfter(SlotIndex index)
	{
		let boundary = index.BoundaryIndex;
		let parentValue = mEdit.mParent.GetValue(boundary);
		if (parentValue == null)
			return boundary.NextSlot;
		let inst = mIndexes.GetInstr(boundary);
		// The rest can start before an instruction that only reads the register, which is good for folding a reload.
		if ((mMode != .Partition) && !SlotIndex.IsSameInstr(parentValue.mDef, index) && inst.ReadsVirtual(mEdit.mParent.mRegister))
		{
			ForceRecompute(0, parentValue);
			DefineFromParent(0, parentValue, index, inst.mParent, inst);
			return index;
		}
		return DefineFromParent(0, parentValue, boundary, inst.mParent, inst.NextBundle).mDef;
	}

	public SlotIndex LeaveBefore(SlotIndex index)
	{
		let start = index.BaseIndex;
		let parentValue = mEdit.mParent.GetValue(start);
		if (parentValue == null)
			return start.NextSlot;
		let inst = mIndexes.GetInstr(start);
		return DefineFromParent(0, parentValue, start, inst.mParent, inst).mDef;
	}

	/// Leaves the open interval at the start of a block and uses it up to there.
	public SlotIndex LeaveAtTop(MachineBasicBlock block)
	{
		let start = mIndexes.GetStart(block);
		let parentValue = mEdit.mParent.GetValue(start);
		if (parentValue == null)
			return start;
		let value = DefineFromParent(0, parentValue, start, block, block.SkipPHIsLabelsAndDebug(block.mFirst, mEdit[0]));
		Use(start, value.mDef);
		return value.mDef;
	}

	/// Uses the open interval between two indices where the rest is live as well.
	public void Overlap(SlotIndex start, SlotIndex end)
	{
		let parentValue = mEdit.mParent.GetValue(start);
		if (parentValue != null)
			ForceRecompute(0, parentValue);
		// The definition at the end must be of the same register.
		if (let inst = mIndexes.GetInstr(end))
		{
			for (int i < inst.mDesc.mNumDefs)
			{
				if (inst[i].IsReg && inst[i].IsTied && (inst[i].Reg == mEdit.mParent.mRegister))
					return;
			}
		}
		Use(start, end);
	}

	/// Removes copies to the rest that others make unnecessary.
	void RemoveBackCopies(List<VNInfo> copies)
	{
		let interval = GetInterval(0);
		for (let value in copies)
		{
			let def = value.mDef;
			let copy = mIndexes.GetInstr(def);
			var previous = copy.PrevBundle;
			while ((previous != null) && previous.IsDebugOrPseudoInstr)
				previous = previous.PrevBundle;
			mIntervals.RemoveVirtRegDefAt(interval, def);
			mIndexes.Remove(copy);
			copy.Erase();
			// The interval that ended at the copy can end earlier.
			var place = mAssignments.Find(def.PrevSlot);
			if (!place.IsValid || (place.Start >= def) || (place.Stop != def))
				continue;
			let kill = (previous == null) ? SlotIndex() : mIndexes[previous].GetRegSlot();
			if ((previous == null) || !previous.ReadsVirtual(mEdit.mParent.mRegister) || (kill <= place.Start))
				ForceRecompute(place.Value, mEdit.mParent.GetValue(def));
			else
				place.Stop = kill;
		}
	}

	/// The block with the lowest loop depth on the way up from a block to the one of a definition.
	MachineBasicBlock FindShallowDominator(MachineBasicBlock from, MachineBasicBlock def)
	{
		if (from == def)
			return from;
		var block = from, best = from;
		let defLoop = mAnalysis.mLoops.GetLoop(def);
		var bestDepth = int.MaxValue;
		while (true)
		{
			let loop = mAnalysis.mLoops.GetLoop(block);
			if ((loop == null) || (loop == defLoop))
				return block;
			let depth = loop.Depth;
			if (depth < bestDepth)
			{
				best = block;
				bestDepth = depth;
			}
			// Leave the loop.
			let dominator = mDominators.GetNode(loop.Header).mIDom;
			if ((dominator == null) || !mDominators.Dominates(mDominators.GetNode(def), dominator))
				return best;
			block = dominator.mBlock;
		}
	}

	/// Finds the copies of the same value that dominate others. This is for values whose copies are not moved.
	void FindDominatedCopies(HashSet<int> notHoisted, List<VNInfo> copies)
	{
		let parent = mEdit.mParent;
		let equal = scope List<VNInfo>[parent.mValues.Count];
		defer
		{
			for (let values in equal)
				delete values;
		}
		for (let value in GetInterval(0).mValues)
		{
			if (value.IsUnused)
				continue;
			let id = parent.GetValue(value.mDef).mID;
			if (equal[id] == null)
				equal[id] = new .();
			equal[id].Add(value);
		}
		let dominated = scope List<VNInfo>();
		for (let parentValue in parent.mValues)
		{
			let values = equal[parentValue.mID];
			if ((values == null) || !notHoisted.Contains(parentValue.mID))
				continue;
			dominated.Clear();
			for (int i < values.Count)
			{
				for (int j = i + 1; j < values.Count; j++)
				{
					let a = values[i], b = values[j];
					if (dominated.Contains(a) || dominated.Contains(b))
						continue;
					let blockA = mIndexes.GetBlock(a.mDef), blockB = mIndexes.GetBlock(b.mDef);
					if (blockA == blockB)
						dominated.Add((a.mDef < b.mDef) ? b : a);
					else if (mDominators.Dominates(blockA, blockB))
						dominated.Add(b);
					else if (mDominators.Dominates(blockB, blockA))
						dominated.Add(a);
				}
			}
			if (dominated.IsEmpty)
				continue;
			ForceRecompute(0, parentValue);
			copies.AddRange(dominated);
		}
	}

	/// Replaces several copies of a value to the rest by one that dominates them. The rest is live longer then.
	void HoistCopies()
	{
		let interval = GetInterval(0);
		let parent = mEdit.mParent;
		let nearest = scope DominatingPoint[parent.mValues.Count];
		let costs = scope BlockFrequency[parent.mValues.Count];
		let notHoisted = scope HashSet<int>();
		for (let value in interval.mValues)
		{
			if (value.IsUnused)
				continue;
			let parentValue = parent.GetValue(value.mDef);
			// Instructions that are executed again need no copies.
			if (mEdit.DidRematerialize(parentValue))
				continue;
			let block = mIndexes.GetBlock(value.mDef);
			var best = ref nearest[parentValue.mID];
			// Keep a definition that is there anyway.
			if (value.mDef == parentValue.mDef)
			{
				best = .() { mBlock = block, mIndex = value.mDef };
				continue;
			}
			// There is only one copy.
			if (mValues.TryGetValue(GetKey(0, parentValue), let mapped) && (mapped.mValue != null))
				continue;
			if (best.mBlock == null)
				best = .() { mBlock = block, mIndex = value.mDef };
			else if (best.mBlock == block)
			{
				if (!best.mIndex.IsValid || (value.mDef < best.mIndex))
					best.mIndex = value.mDef;
			}
			else
			{
				let near = mDominators.FindNearestCommonDominator(best.mBlock, block);
				if (near == block)
					best = .() { mBlock = block, mIndex = value.mDef };
				else if (near != best.mBlock)
					best = .() { mBlock = near };
				costs[parentValue.mID] += mFrequencies[block];
			}
		}
		// Put copies where the dominating block has none.
		for (let parentValue in parent.mValues)
		{
			var best = ref nearest[parentValue.mID];
			if ((best.mBlock == null) || best.mIndex.IsValid)
				continue;
			best.mBlock = FindShallowDominator(best.mBlock, mIndexes.GetBlock(parentValue.mDef));
			if ((mMode == .Speed) && (mFrequencies[best.mBlock] > costs[parentValue.mID]))
			{
				notHoisted.Add(parentValue.mID);
				continue;
			}
			let splitPoint = mAnalysis.GetLastSplitPoint(best.mBlock);
			if (splitPoint <= parentValue.mDef)
			{
				notHoisted.Add(parentValue.mID);
				continue;
			}
			best.mIndex = DefineFromParent(0, parentValue, splitPoint, best.mBlock, mAnalysis.GetLastSplitInstr(best.mBlock)).mDef;
		}
		let copies = scope List<VNInfo>();
		for (let value in interval.mValues)
		{
			if (value.IsUnused)
				continue;
			let parentValue = parent.GetValue(value.mDef);
			let best = ref nearest[parentValue.mID];
			if ((best.mBlock == null) || (best.mIndex == value.mDef) || notHoisted.Contains(parentValue.mID))
				continue;
			copies.Add(value);
			ForceRecompute(0, parentValue);
		}
		if ((mMode == .Speed) && !notHoisted.IsEmpty)
			FindDominatedCopies(notHoisted, copies);
		RemoveBackCopies(copies);
	}

	/// Fills the new intervals where the mapping is simple. Returns whether some segments must be found from the uses.
	bool TransferValues()
	{
		bool skipped = false;
		var place = mAssignments.First;
		for (let segment in mEdit.mParent.mSegments)
		{
			let parentValue = segment.mValue;
			var start = segment.mStart;
			place.AdvanceTo(start);
			repeat
			{
				// The interval for the next part.
				int number = 0;
				var end = segment.mEnd;
				if (place.IsValid)
				{
					if (place.Start <= start)
					{
						number = place.Value;
						if (place.Stop < end)
						{
							end = place.Stop;
							place.MoveNext();
						}
					}
					else
						end = SlotIndex.Min(end, place.Start);
				}
				let interval = GetInterval(number);
				mValues.TryGetValue(GetKey(number, parentValue), let mapped);
				if (mapped.mValue != null)
				{
					interval.AddSegment(.(start, end, mapped.mValue));
					start = end;
					continue;
				}
				if (mapped.mIsForced)
				{
					skipped = true;
					start = end;
					continue;
				}
				// There are several definitions of the value. Find out which one reaches each block.
				let calc = GetCalc(number);
				var block = mIndexes.GetBlock(start);
				var (blockStart, blockEnd) = mIndexes.GetRange(block);
				if (start != blockStart)
				{
					// The definition is in the block.
					let value = interval.ExtendInBlock(blockStart, SlotIndex.Min(blockEnd, end));
					Runtime.Assert(value != null, "missing def for complex mapped value");
					if (blockEnd <= end)
						calc.SetLiveOut(block, value);
					block = block.mNext;
					blockStart = blockEnd;
				}
				while (blockStart < end)
				{
					blockEnd = mIndexes.GetEnd(block);
					if (blockStart == parentValue.mDef)
					{
						// The parent has a phi there, and so does the new interval.
						let value = interval.ExtendInBlock(blockStart, SlotIndex.Min(blockEnd, end));
						Runtime.Assert(value != null, "missing def for complex mapped parent PHI");
						if (end >= blockEnd)
							calc.SetLiveOut(block, value);
					}
					else if (end < blockEnd)
						calc.AddLiveIn(interval, mDominators.GetNode(block), end);
					else
					{
						calc.AddLiveIn(interval, mDominators.GetNode(block));
						calc.SetLiveOut(block, null);
					}
					blockStart = blockEnd;
					block = block.mNext;
				}
				start = end;
			}
			while (start != segment.mEnd);
		}
		mCalcs[0].CalculateValues();
		if (mMode != .Partition)
			mCalcs[1].CalculateValues();
		return skipped;
	}

	/// Makes the new values for the phis of the parent live out of the blocks before them.
	void ExtendPHIKillRanges()
	{
		let parent = mEdit.mParent;
		for (let value in parent.mValues)
		{
			if (value.IsUnused || !value.IsPHIDef)
				continue;
			let number = mAssignments.Lookup(value.mDef);
			let interval = GetInterval(number);
			let segment = interval.GetSegment(value.mDef);
			if (segment == null)
				continue;
			// The value is not used.
			if (segment.mEnd == value.mDef.DeadSlot)
			{
				let (start, end) = (segment.mStart, segment.mEnd);
				interval.RemoveSegment(start, end, true);
				continue;
			}
			for (let pred in mIndexes.GetBlock(value.mDef).mPredecessors)
			{
				let end = mIndexes.GetEnd(pred);
				if (parent.IsLiveAt(end.PrevSlot))
					GetCalc(number).Extend(interval, end, .None, .());
			}
		}
	}

	/// Replaces the parent in all instructions.
	void Rewrite(bool extendsRanges)
	{
		let parent = mEdit.mParent;
		for (let operand in mRegInfo.Operands(parent.mRegister))
		{
			let inst = operand.mParent;
			var index = mIndexes[inst];
			if (operand.IsDef || operand.IsUndef)
				index = index.GetRegSlot(operand.IsEarlyClobber);
			// Uses take the interval that is live before the instruction.
			let number = mAssignments.Lookup(index);
			let interval = GetInterval(number);
			operand.Reg = interval.mRegister;
			if (!extendsRanges || operand.IsUndef)
				continue;
			if (operand.IsDef)
			{
				// Partial definitions read the register as well.
				if (((operand.SubReg == 0) && !operand.IsEarlyClobber) || !parent.IsLiveAt(index.PrevSlot))
					continue;
			}
			else
				index = index.GetRegSlot(operand.IsTied && inst[inst.FindTiedOperand(inst.IndexOf(operand))].IsEarlyClobber);
			GetCalc(number).Extend(interval, index, .None, .());
		}
	}

	/// Removes definitions that nothing uses since the instruction is executed again elsewhere.
	void DeleteRematVictims()
	{
		let dead = scope List<MachineInstr>();
		for (let register in mEdit.Registers)
		{
			for (let segment in mIntervals[register].mSegments)
			{
				if ((segment.mEnd != segment.mValue.mDef.DeadSlot) || segment.mValue.IsPHIDef)
					continue;
				let inst = mIndexes.GetInstr(segment.mValue.mDef);
				inst.AddRegisterDead(register, mRegisterInfo);
				if (inst.AllDefsAreDead)
					dead.Add(inst);
			}
		}
		if (!dead.IsEmpty)
			mEdit.EliminateDeadDefs(dead);
	}

	/// Has all ranges for a value of the parent, and for those that come together in it, computed from the uses.
	void ForceRecomputeAll(VNInfo parentValue)
	{
		let visited = scope HashSet<VNInfo>();
		let todo = scope List<VNInfo>();
		visited.Add(parentValue);
		todo.Add(parentValue);
		while (!todo.IsEmpty)
		{
			let value = todo.PopBack();
			for (int i < mEdit.Count)
				ForceRecompute(i, value);
			if (!value.IsPHIDef)
				continue;
			for (let pred in mIndexes.GetBlock(value.mDef).mPredecessors)
			{
				let incoming = mEdit.mParent.GetValueBefore(mIndexes.GetEnd(pred));
				if (visited.Add(incoming))
					todo.Add(incoming);
			}
		}
	}

	/// Ends the split. The list gets the number of the interval from which each new register comes.
	public void Finish(List<int> numbers)
	{
		// Transfer the definitions of the parent.
		for (let parentValue in mEdit.mParent.mValues)
		{
			if (parentValue.IsUnused)
				continue;
			DefineValue(mAssignments.Lookup(parentValue.mDef), parentValue, parentValue.mDef);
			if (mEdit.DidRematerialize(parentValue))
				ForceRecomputeAll(parentValue);
		}
		if (mMode != .Partition)
			HoistCopies();
		let skipped = TransferValues();
		Rewrite(skipped);
		if (skipped)
		{
			ExtendPHIKillRanges();
			DeleteRematVictims();
		}
		numbers.Clear();
		for (int i < mEdit.Count)
		{
			GetInterval(i).RenumberValues();
			numbers.Add(i);
		}
		// Parts that are not connected get registers of their own.
		let count = mEdit.Count;
		for (int i < count)
		{
			let register = mEdit[i];
			let parts = mIntervals.SplitSeparateComponents(mIntervals[register], .. scope .());
			for (let part in parts)
			{
				mMap.SetSplitFrom(part.mRegister, mMap.GetOriginal(register));
				numbers.Add(i);
			}
		}
		mEdit.CalculateClassesAndHints(mWeights);
	}

	/// A new interval for the uses in one block.
	public void SplitBlock(SplitAnalysis.BlockInfo info)
	{
		Open();
		let splitPoint = mAnalysis.GetLastSplitPoint(info.mBlock);
		let start = EnterBefore(SlotIndex.Min(info.mFirst, splitPoint));
		if (!info.mLiveOut || (info.mLast < splitPoint))
			Use(start, LeaveAfter(info.mLast));
		else
		{
			// The last use is after the last point for a copy.
			let stop = LeaveBefore(splitPoint);
			Use(start, stop);
			Overlap(stop, info.mLast);
		}
	}

	/// Splits in a block without uses, in which one interval comes in and another goes out, or 0 for the rest. The first one must be left before an
	/// index, and the second one cannot be entered before another, if they are valid.
	public void SplitThroughBlock(int number, int comesIn, SlotIndex leaveBefore, int goesOut, SlotIndex enterAfter)
	{
		let (start, stop) = mIndexes.GetRange(number);
		let block = mFunc.GetBlock(number);
		if (goesOut == 0)
		{
			Select(comesIn);
			LeaveAtTop(block);
			return;
		}
		if (comesIn == 0)
		{
			Select(goesOut);
			EnterAtEnd(block);
			return;
		}
		if ((comesIn == goesOut) && !leaveBefore.IsValid && !enterAfter.IsValid)
		{
			Select(goesOut);
			Use(start, stop);
			return;
		}
		let splitPoint = mAnalysis.GetLastSplitPoint(block);
		if ((comesIn != goesOut) && (!leaveBefore.IsValid || !enterAfter.IsValid || (leaveBefore.BaseIndex > enterAfter.BoundaryIndex)))
		{
			// Change from one to the other where both are free.
			Select(goesOut);
			SlotIndex index;
			if (leaveBefore.IsValid && (leaveBefore < splitPoint))
			{
				index = EnterBefore(leaveBefore);
				Use(index, stop);
			}
			else
				index = EnterAtEnd(block);
			Select(comesIn);
			Use(start, index);
			return;
		}
		// The rest is in between.
		Select(goesOut);
		Use(EnterAfter(enterAfter), stop);
		Select(comesIn);
		Use(start, LeaveBefore(leaveBefore));
	}

	/// Splits in a block with uses into which an interval comes, and out of which the rest goes. The interval must be left before an index if it is
	/// valid.
	public void SplitInBlock(SplitAnalysis.BlockInfo info, int comesIn, SlotIndex leaveBefore)
	{
		let start = mIndexes.GetStart(info.mBlock);
		if (!info.mLiveOut && (!leaveBefore.IsValid || (leaveBefore >= info.mLast)))
		{
			Select(comesIn);
			Use(start, info.mLast);
			return;
		}
		let splitPoint = mAnalysis.GetLastSplitPoint(info.mBlock);
		if (!leaveBefore.IsValid || (leaveBefore > info.mLast.BoundaryIndex))
		{
			Select(comesIn);
			if (info.mLast < splitPoint)
				Use(start, LeaveAfter(info.mLast));
			else
			{
				let index = LeaveBefore(splitPoint);
				Overlap(index, info.mLast);
				Use(start, index);
			}
			return;
		}
		// Something else needs the register before the last use. The uses after that get a new interval.
		Open();
		if (!info.mLiveOut || (info.mLast < splitPoint))
		{
			let to = LeaveAfter(info.mLast);
			let from = EnterBefore(leaveBefore);
			Use(from, to);
			Select(comesIn);
			Use(start, from);
			return;
		}
		let to = LeaveBefore(splitPoint);
		Overlap(to, info.mLast);
		let from = EnterBefore(SlotIndex.Min(to, leaveBefore));
		Use(from, to);
		Select(comesIn);
		Use(start, from);
	}

	/// Splits in a block with uses out of which an interval goes, and into which the rest comes. The interval cannot be entered before an index if it is
	/// valid.
	public void SplitOutBlock(SplitAnalysis.BlockInfo info, int goesOut, SlotIndex enterAfter)
	{
		let stop = mIndexes.GetEnd(info.mBlock);
		let splitPoint = mAnalysis.GetLastSplitPoint(info.mBlock);
		if (!info.mLiveIn && (!enterAfter.IsValid || (enterAfter <= info.mFirst)))
		{
			Select(goesOut);
			Use(info.mFirst, stop);
			return;
		}
		if (!enterAfter.IsValid || (enterAfter < info.mFirst.BaseIndex))
		{
			Select(goesOut);
			Use(EnterBefore(SlotIndex.Min(splitPoint, info.mFirst)), stop);
			return;
		}
		// Something else needs the register after the first use. The uses before that get a new interval.
		Select(goesOut);
		let index = EnterAfter(enterAfter);
		Use(index, stop);
		Open();
		let from = EnterBefore(SlotIndex.Min(index, info.mFirst));
		Use(from, index);
	}
}
