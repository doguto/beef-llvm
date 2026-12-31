// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of JoinVals in llvm/lib/CodeGen/RegisterCoalescer.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Decides what happens with the values of one of two registers when both become one.
/// Conflicts exist where a value is defined while the other register is live. There are two of these objects, one for each of the registers, and they look
/// at each other's values: those that are the same in both become one, and where one is overwritten without anyone needing it, its range is pruned.
class JoinVals
{
	public enum Resolution : uint8
	{
		/// There is no overlap. The value stays.
		case Keep;
		/// The instruction is a copy of the other value or an unneeded IMPLICIT_DEF. The value becomes the other one, and the instruction goes away.
		case Erase;
		/// Both values are defined at the same place, so they become one, but the instruction stays.
		case Merge;
		/// The value overwrites the other one, which must be pruned.
		case Replace;
		/// Whether it can overwrite the other one is not known yet, because of different parts of the register.
		case Unresolved;
		case Impossible;
	}

	struct Val
	{
		public Resolution mResolution;
		/// The lanes that the instruction writes, or 0 as long as the value has not been analyzed.
		public LaneBitmask mWriteLanes;
		/// The lanes that have a value that matters after it.
		public LaneBitmask mValidLanes;
		/// The value of the same register that the instruction reads and changes a part of.
		public VNInfo mRedefined;
		/// The value of the other register at the definition.
		public VNInfo mOther;
		/// The instruction is an IMPLICIT_DEF that can go away if the value is pruned.
		public bool mErasableImplicitDef;
		/// Whether the other register overwrites the value.
		public bool mIsPruned;
		public bool mPrunedComputed;
		/// Whether the instruction is not a copy of the other register, but copies the same value.
		public bool mIsIdentical;

		public bool IsAnalyzed => mWriteLanes != 0;

		public void MustKeepImplicitDef(TargetRegisterInfo registerInfo, MachineInstr inst) mut
		{
			mErasableImplicitDef = false;
			mValidLanes = registerInfo.GetLaneMask(inst[0].SubReg);
		}
	}

	LiveRange mRange;
	readonly Register mRegister;
	/// Which part of the result this register becomes.
	readonly int mSubIndex;
	/// The lanes of the ranges when joining parts of registers.
	readonly LaneBitmask mLanes;
	readonly bool mJoinsSubRanges;
	readonly bool mTracksSubRegLiveness;
	/// The values of the result, shared by both objects.
	List<VNInfo> mNewValues;
	CoalescerPair mPair;
	LiveIntervals mIntervals;
	SlotIndexes mIndexes;
	TargetRegisterInfo mRegisterInfo;
	/// Places in the new values, or -1.
	int[] mAssignments ~ delete _;
	Val[] mVals ~ delete _;

	public this(LiveRange range, Register register, int subIndex, LaneBitmask lanes, List<VNInfo> newValues, CoalescerPair pair, LiveIntervals intervals,
		bool joinsSubRanges, bool tracksSubRegLiveness)
	{
		mRange = range;
		mRegister = register;
		mSubIndex = subIndex;
		mLanes = lanes;
		mNewValues = newValues;
		mPair = pair;
		mIntervals = intervals;
		mIndexes = intervals.mIndexes;
		mRegisterInfo = intervals.mFunc.mRegisterInfo;
		mJoinsSubRanges = joinsSubRanges;
		mTracksSubRegLiveness = tracksSubRegLiveness;
		mVals = new .[range.mValues.Count];
		mAssignments = new .[range.mValues.Count];
		mAssignments.SetAll(-1);
	}

	public Span<int> Assignments => mAssignments;
	public Resolution GetResolution(VNInfo value) => mVals[value.mID].mResolution;

	/// The lanes of the result that an instruction defines, and whether it reads the register as well.
	LaneBitmask ComputeWriteLanes(MachineInstr def, out bool redefines)
	{
		redefines = false;
		LaneBitmask lanes = 0;
		for (let operand in ref def.mOperands)
		{
			if (!operand.IsReg || !operand.IsDef || (operand.Reg != mRegister))
				continue;
			lanes |= mRegisterInfo.GetLaneMask(mRegisterInfo.ComposeSubRegIndices(mSubIndex, operand.SubReg));
			redefines |= operand.ReadsReg;
		}
		return lanes;
	}

	/// The value from which full copies made a value, or null if it is undefined, and the register with it.
	(VNInfo mValue, Register mRegister) FollowCopyChain(VNInfo value)
	{
		var value;
		var register = mRegister;
		while (!value.IsPHIDef)
		{
			let def = value.mDef;
			let inst = mIndexes.GetInstr(def);
			if (!inst.IsFullCopy)
				break;
			let source = inst[1].Reg;
			if (!source.IsVirtual)
				break;
			let interval = mIntervals[source];
			VNInfo valueIn = null;
			if (!mJoinsSubRanges || !interval.HasSubRanges)
				valueIn = interval.Query(def).ValueIn;
			else
			{
				// Query the parts of the source that belong to the lanes. All of them must have the same value.
				for (let range in interval.SubRanges)
				{
					if ((mRegisterInfo.ComposeLaneMask(mSubIndex, range.mLanes) & mLanes) == 0)
						continue;
					let partIn = range.Query(def).ValueIn;
					if (valueIn == null)
						valueIn = partIn;
					else if ((partIn != null) && (valueIn != partIn))
						return (value, register);
				}
			}
			// The copy may read an undefined value.
			if (valueIn == null)
				return (null, source);
			value = valueIn;
			register = source;
		}
		return (value, register);
	}

	bool AreIdentical(VNInfo value, VNInfo otherValue, JoinVals other)
	{
		let (original, register) = FollowCopyChain(value);
		if ((original == otherValue) && (register == other.mRegister))
			return true;
		let (otherOriginal, otherRegister) = other.FollowCopyChain(otherValue);
		// Undefined values are the same if they are in the same register.
		if ((original == null) || (otherOriginal == null))
			return (original == otherOriginal) && (register == otherRegister);
		// Compare the definitions, because values of parts of registers are different objects.
		return (original.mDef == otherOriginal.mDef) && (register == otherRegister);
	}

	Resolution Analyze(int number, JoinVals other)
	{
		var val = ref mVals[number];
		let value = mRange.mValues[number];
		if (value.IsUnused)
		{
			val.mWriteLanes = LaneBitmask.MaxValue;
			return .Keep;
		}
		MachineInstr def = null;
		if (value.IsPHIDef)
			// Assume that all lanes of a PHI are valid.
			val.mValidLanes = val.mWriteLanes = mJoinsSubRanges ? 1 : mRegisterInfo.GetLaneMask(mSubIndex);
		else
		{
			def = mIndexes.GetInstr(value.mDef);
			if (mJoinsSubRanges)
			{
				// The lanes of a part are always the same, so one bit is enough.
				val.mValidLanes = val.mWriteLanes = 1;
				if (def.IsImplicitDef)
				{
					val.mValidLanes = 0;
					val.mErasableImplicitDef = true;
				}
			}
			else
			{
				val.mValidLanes = val.mWriteLanes = ComputeWriteLanes(def, let redefines);
				// A partial definition keeps the lanes that were valid before: %src:sub1 = FOO, with %src live.
				if (redefines)
				{
					val.mRedefined = mRange.Query(value.mDef).ValueIn;
					Runtime.Assert(mTracksSubRegLiveness || (val.mRedefined != null), "instruction is reading nonexistent value");
					if (val.mRedefined != null)
					{
						ComputeAssignment(val.mRedefined.mID, other);
						val.mValidLanes |= mVals[val.mRedefined.mID].mValidLanes;
					}
				}
				// An IMPLICIT_DEF writes undefined values. It can go away if it is pruned, unless its value reaches the end of the block.
				if (def.IsImplicitDef)
					val.mErasableImplicitDef = true;
			}
		}
		// Look for conflicts with values of the other register.
		let query = other.mRange.Query(value.mDef);
		let otherDefined = query.ValueDefined;
		if (otherDefined != null)
		{
			// Both are defined by the same instruction or block. The earlier one, which is early-clobber, decides.
			if (otherDefined.mDef < value.mDef)
				other.ComputeAssignment(otherDefined.mID, this);
			else if ((value.mDef < otherDefined.mDef) && (query.ValueIn != null))
			{
				// This early-clobber definition overlaps a value that ends at the instruction.
				val.mOther = query.ValueIn;
				return .Impossible;
			}
			val.mOther = otherDefined;
			let otherVal = ref other.mVals[otherDefined.mID];
			// Keep this one, and let the analysis of the other one, which comes later or is going on, merge both.
			if (!otherVal.IsAnalyzed || (other.mAssignments[otherDefined.mID] == -1))
				return .Keep;
			// Predecessors of a PHI have been checked for conflicts already.
			if (value.IsPHIDef)
				return .Merge;
			// One instruction cannot define the same lanes twice.
			return ((val.mValidLanes & otherVal.mValidLanes) != 0) ? .Impossible : .Merge;
		}
		// No value is defined at the same place. Look for a live one.
		val.mOther = query.ValueIn;
		if (val.mOther == null)
			return .Keep;
		// The other value comes before this one in the dominator tree, so this ends.
		other.ComputeAssignment(val.mOther.mID, this);
		var otherVal = ref other.mVals[val.mOther.mID];
		if (otherVal.mErasableImplicitDef)
		{
			// An IMPLICIT_DEF whose value was live into another block with a definition must stay, because the value has to be defined on all paths.
			let implicitDef = mIndexes.GetInstr(val.mOther.mDef);
			let block = implicitDef.mParent;
			if (((def != null) && ((def.mParent != block) || mIntervals.IsLiveInto(mRange, block))) || block.HasEHPadSuccessor)
				otherVal.MustKeepImplicitDef(mRegisterInfo, implicitDef);
			else
				// The lanes are undefined, so this value can replace them.
				otherVal.mValidLanes &= ~otherVal.mWriteLanes;
		}
		// The definition of a PHI is before all instructions of the block, and the other register has a value from another PHI or from above.
		if (value.IsPHIDef)
			return .Replace;
		// Undefined values become the other one.
		if (def.IsImplicitDef)
			return .Erase;
		// This is a copy of the other value, and may keep a part with other lanes: %dst:sub1 = COPY %src.
		if (mPair.IsCoalescable(def))
		{
			val.mValidLanes &= ~val.mWriteLanes | otherVal.mValidLanes;
			return .Erase;
		}
		// The other value ends here, so nothing overlaps.
		if (query.IsKill && (query.End <= value.mDef))
			return .Keep;
		// Both may be copies of the same value.
		if (def.IsFullCopy && !mPair.mIsPartial && AreIdentical(value, val.mOther, other))
		{
			val.mIsIdentical = true;
			return .Erase;
		}
		// The ranges of the whole registers were joined before, so the lanes that overlap here are not used.
		if (mJoinsSubRanges)
			return .Replace;
		// The lanes that are overwritten have no value that matters:
		//   %dst:sub0 = FOO
		//   %src = BAR
		//   %dst:sub1 = COPY %src
		if ((val.mWriteLanes & otherVal.mValidLanes) == 0)
			return .Replace;
		// An early-clobber definition overlaps the last use of the other value.
		if (query.IsKill)
			return .Impossible;
		// This writes all lanes that the other register has, and the other one is live after that.
		if ((mRegisterInfo.GetLaneMask(other.mSubIndex) & ~val.mWriteLanes) == 0)
			return .Impossible;
		if (mTracksSubRegLiveness)
		{
			// The ranges of the parts tell exactly which lanes are live.
			let otherInterval = mIntervals[other.mRegister];
			if (!otherInterval.HasSubRanges)
				return ((mRegisterInfo.GetLaneMask(other.mSubIndex) & val.mWriteLanes) == 0) ? .Replace : .Impossible;
			for (let range in otherInterval.SubRanges)
			{
				if ((mRegisterInfo.ComposeLaneMask(other.mSubIndex, range.mLanes) & val.mWriteLanes) == 0)
					continue;
				let partQuery = range.Query(value.mDef);
				if ((partQuery.ValueIn != null) && (partQuery.End > value.mDef))
					return .Impossible;
			}
			return .Replace;
		}
		// Lanes that a later block may use cannot be checked.
		if (query.End >= mIndexes.GetEnd(mIndexes.GetBlock(value.mDef)))
			return .Impossible;
		// The lanes may not be used after this. Look for uses when everything else is known.
		return .Unresolved;
	}

	/// Analyzes a value after those that it depends on.
	void ComputeAssignment(int number, JoinVals other)
	{
		if (mVals[number].IsAnalyzed)
		{
			// Recursion goes up in the dominator tree, so it cannot reach a value that is being analyzed.
			Runtime.Assert(mAssignments[number] != -1, "bad recursion");
			return;
		}
		let resolution = Analyze(number, other);
		mVals[number].mResolution = resolution;
		switch (resolution)
		{
		case .Erase, .Merge:
			mAssignments[number] = other.mAssignments[mVals[number].mOther.mID];
			return;
		case .Replace, .Unresolved:
			// The other value is overwritten. Unresolved ones become this if there is no interference.
			other.mVals[mVals[number].mOther.mID].mIsPruned = true;
		default:
		}
		mAssignments[number] = mNewValues.Count;
		mNewValues.Add(mRange.mValues[number]);
	}

	/// Analyzes all values. Returns false if the registers cannot be joined.
	public bool MapValues(JoinVals other)
	{
		for (int i < mVals.Count)
		{
			ComputeAssignment(i, other);
			if (mVals[i].mResolution == .Impossible)
				return false;
		}
		return true;
	}

	/// Finds how far lanes of the other register that a value overwrites would have been live in the block. Returns false if they leave it.
	bool ComputeTaintExtent(VNInfo value, LaneBitmask tainted, JoinVals other, List<(SlotIndex mEnd, LaneBitmask mLanes)> extent)
	{
		var tainted;
		let blockEnd = mIndexes.GetEnd(mIndexes.GetBlock(value.mDef));
		let segments = other.mRange.mSegments;
		var place = other.mRange.Find(value.mDef);
		while (true)
		{
			let end = segments[place].mEnd;
			if (end >= blockEnd)
				return false;
			// A dead definition has no uses.
			if (end.IsDead)
				break;
			extent.Add((end, tainted));
			// Another definition may read the register and keep some of the lanes.
			place++;
			if ((place == segments.Count) || (segments[place].mStart >= blockEnd))
				break;
			let next = other.mVals[segments[place].mValue.mID];
			tainted &= ~next.mWriteLanes;
			if ((next.mRedefined == null) || (tainted == 0))
				break;
		}
		return true;
	}

	bool UsesLanes(MachineInstr inst, JoinVals other, LaneBitmask lanes)
	{
		if (inst.IsDebugOrPseudoInstr)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsUse || (operand.Reg != other.mRegister) || !operand.ReadsReg)
				continue;
			if ((lanes & mRegisterInfo.GetLaneMask(mRegisterInfo.ComposeSubRegIndices(other.mSubIndex, operand.SubReg))) != 0)
				return true;
		}
		return false;
	}

	/// Checks that nothing uses the lanes that unresolved values overwrite. Returns false if something does.
	public bool ResolveConflicts(JoinVals other)
	{
		for (int i < mVals.Count)
		{
			var val = ref mVals[i];
			if (val.mResolution != .Unresolved)
				continue;
			if (mJoinsSubRanges)
				return false;
			let value = mRange.mValues[i];
			var tainted = val.mWriteLanes & other.mVals[val.mOther.mID].mValidLanes;
			let extent = scope List<(SlotIndex mEnd, LaneBitmask mLanes)>();
			if (!ComputeTaintExtent(value, tainted, other, extent))
				return false;
			// Look at the instructions from the definition on. A definition that is not early-clobber comes after the uses of its own instruction.
			MachineInstr inst = mIndexes.GetBlock(value.mDef).mFirst;
			if (!value.IsPHIDef)
			{
				inst = mIndexes.GetInstr(value.mDef);
				if (!value.mDef.IsEarlyClobber)
					inst = inst.NextBundle;
			}
			int part = 0;
			var last = mIndexes.GetInstr(extent[0].mEnd);
			while (true)
			{
				if (UsesLanes(inst, other, tainted))
					return false;
				if (inst == last)
				{
					// The next segment has other lanes.
					if (++part == extent.Count)
						break;
					last = mIndexes.GetInstr(extent[part].mEnd);
					tainted = extent[part].mLanes;
				}
				inst = inst.NextBundle;
			}
			// The tainted lanes are unused.
			val.mResolution = .Replace;
		}
		return true;
	}

	/// Whether the value that this one becomes is overwritten later, so that this one must be pruned as well.
	bool IsPruned(int number, JoinVals other)
	{
		var val = ref mVals[number];
		if (val.mIsPruned || val.mPrunedComputed || ((val.mResolution != .Erase) && (val.mResolution != .Merge)))
			return val.mIsPruned;
		val.mPrunedComputed = true;
		val.mIsPruned = other.IsPruned(val.mOther.mID, this);
		return val.mIsPruned;
	}

	/// Removes the ranges after definitions that overwrite the other value, and collects the places up to which the result must be made live again.
	public void PruneValues(JoinVals other, List<SlotIndex> ends, bool changesInstrs)
	{
		for (int i < mVals.Count)
		{
			let def = mRange.mValues[i].mDef;
			switch (mVals[i].mResolution)
			{
			case .Keep:
			case .Replace:
				// This value takes over from the other one.
				mIntervals.PruneValue(other.mRange, def, ends);
				// The other one may be an IMPLICIT_DEF that goes away, and then this definition starts without a value.
				let otherVal = ref other.mVals[mVals[i].mOther.mID];
				let erasesImplicitDef = otherVal.mErasableImplicitDef && (otherVal.mResolution == .Keep);
				if (def.IsBlock)
					break;
				if (changesInstrs)
				{
					// The lanes of the other register are live at the definition.
					for (var operand in ref mIndexes.GetInstr(def).mOperands)
					{
						if (!operand.IsReg || !operand.IsDef || (operand.Reg != mRegister))
							continue;
						if ((operand.SubReg != 0) && operand.IsUndef && !erasesImplicitDef)
							operand.IsUndef = false;
						operand.IsDead = false;
					}
				}
				// The value must reach the definition, or else the lanes that it keeps would have no value.
				if (!erasesImplicitDef)
					ends.Add(def);
			case .Erase, .Merge:
				if (IsPruned(i, other))
					// The value and the other one are the same, and both are overwritten before the end.
					mIntervals.PruneValue(mRange, def, ends);
			default:
				Runtime.FatalError("unresolved conflicts");
			}
		}
	}

	/// Whether an instruction that goes away was between a PHI and the end of the block.
	static bool IsLiveThrough(LiveQueryResult query) => (query.ValueIn != null) && query.ValueIn.IsPHIDef && (query.ValueIn == query.ValueOut);

	/// Removes values from the parts of the result whose instructions go away. Adds to the mask the lanes that may be live too long after that.
	public void PruneSubRegValues(LiveInterval interval, ref LaneBitmask shrinkMask)
	{
		bool didPrune = false;
		for (int i < mVals.Count)
		{
			let val = ref mVals[i];
			// Only the instructions of these values go away.
			if ((val.mResolution != .Erase) && ((val.mResolution != .Keep) || !val.mErasableImplicitDef || !val.mIsPruned))
				continue;
			let def = mRange.mValues[i].mDef;
			for (let range in interval.SubRanges)
			{
				let query = range.Query(def);
				let valueOut = query.ValueOutOrDead;
				// Without a value before the copy, the lanes were undefined and remain so. Also remove the definition by a copy of an identical value.
				if ((valueOut != null) && ((query.ValueIn == null) || (val.mIsIdentical && (val.mResolution == .Erase) && (valueOut.mDef == def))))
				{
					let ends = mIntervals.PruneValue(range, def, .. scope .());
					didPrune = true;
					// The value has no definition any more.
					valueOut.MarkUnused();
					// The other copy of the value defines the lanes in place of this one.
					if (val.mIsIdentical && (range.Query(val.mOther.mDef).ValueOutOrDead != null))
						mIntervals.ExtendToIndices(range, ends);
					// Uses that the value reached through a PHI may be gone.
					shrinkMask |= range.mLanes;
					continue;
				}
				// The copy was the last use of the lanes, or a use between a PHI and the end of the block.
				if (((query.ValueIn != null) && (query.ValueOut == null)) || ((val.mResolution == .Erase) && IsLiveThrough(query)))
					shrinkMask |= range.mLanes;
			}
		}
		if (didPrune)
			interval.RemoveEmptySubRanges();
	}

	static bool IsDefInSubRange(LiveInterval interval, SlotIndex def)
	{
		for (let range in interval.SubRanges)
		{
			let value = range.Query(def).ValueOutOrDead;
			if ((value != null) && (value.mDef == def))
				return true;
		}
		return false;
	}

	/// Marks values of the whole register that no part has any more. The range is this one.
	public void PruneMainSegments(LiveInterval interval, ref bool shrinksMainRange)
	{
		for (int i < mVals.Count)
		{
			let value = mRange.mValues[i];
			if ((mVals[i].mResolution != .Keep) || value.IsUnused || value.IsPHIDef || IsDefInSubRange(interval, value.mDef))
				continue;
			mVals[i].mIsPruned = true;
			shrinksMainRange = true;
		}
	}

	bool IsErasableImplicitDef(int number) => mVals[number].mErasableImplicitDef && mVals[number].mIsPruned;

	/// Removes the values of IMPLICIT_DEF instructions that go away, for parts of registers.
	public void RemoveImplicitDefs()
	{
		for (int i < mVals.Count)
		{
			if ((mVals[i].mResolution != .Keep) || !IsErasableImplicitDef(i))
				continue;
			let value = mRange.mValues[i];
			value.MarkUnused();
			mRange.RemoveValue(value);
		}
	}

	/// Removes the instructions of values that became the other one. Copies from other registers mean that those can be shrunk.
	public void EraseInstrs(HashSet<MachineInstr> erased, List<Register> toShrink, LiveInterval interval = null)
	{
		for (int i < mVals.Count)
		{
			let value = mRange.mValues[i];
			// Get the definition before the value is marked.
			let def = value.mDef;
			switch (mVals[i].mResolution)
			{
			case .Keep:
				// If an IMPLICIT_DEF was pruned, its value has no uses.
				if (!IsErasableImplicitDef(i))
					continue;
				RemoveImplicitDef(value, interval);
			case .Erase:
			default:
				continue;
			}
			let inst = mIndexes.GetInstr(def);
			if (inst.IsCopy)
			{
				let source = inst[1].Reg;
				if (source.IsVirtual && (source != mPair.mSource) && (source != mPair.mDest))
					toShrink.Add(source);
			}
			erased.Add(inst);
			mIndexes.Remove(inst);
			inst.Erase();
		}
	}

	void RemoveImplicitDef(VNInfo value, LiveInterval interval)
	{
		let def = value.mDef;
		// The segments of the parts may start again before the end of the segment that is removed.
		let end = (interval != null) ? mRange.mSegments[mRange.FindContaining(def)].mEnd : SlotIndex();
		mRange.RemoveValue(value);
		value.MarkUnused();
		if ((interval == null) || !interval.HasSubRanges)
			return;
		// The first definition of a part after this one, and the last end of the parts that are live here.
		SlotIndex earliestDef = .(), lastEnd = .();
		for (let range in interval.SubRanges)
		{
			let place = range.Find(def);
			if (place == range.mSegments.Count)
				continue;
			let segment = range.mSegments[place];
			if (segment.mStart > def)
				earliestDef = earliestDef.IsValid ? SlotIndex.Min(earliestDef, segment.mStart) : segment.mStart;
			else
				lastEnd = lastEnd.IsValid ? SlotIndex.Max(lastEnd, segment.mEnd) : segment.mEnd;
		}
		// Parts live here had their value before, so the segment of the whole register in front of this one goes on.
		if (!lastEnd.IsValid)
			return;
		var newEnd = SlotIndex.Min(end, lastEnd);
		if (earliestDef.IsValid)
			newEnd = SlotIndex.Min(newEnd, earliestDef);
		let place = mRange.Find(def);
		if (place > 0)
			mRange.mSegments[place - 1].mEnd = newEnd;
	}
}
