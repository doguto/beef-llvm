// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveRangeCalc.cpp and llvm/lib/CodeGen/LiveIntervalCalc.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Computes live ranges from definitions and uses. Values are added where different ones meet, like in SSA form.
class LiveRangeCalc
{
	/// Stands for the end of a block where the register is undefined.
	static VNInfo sUndef = new .(-1, .()) ~ delete _;

	protected MachineFunction mFunc;
	protected MachineRegisterInfo mRegInfo;
	protected TargetRegisterInfo mRegisterInfo;
	protected SlotIndexes mIndexes;
	protected BumpAllocator mAlloc;
	protected MachineDominatorTree mDominators;

	/// Blocks for which the value at the end is known. If it is null, the register is live through but nothing has been found yet.
	BitVector mSeen = new .() ~ delete _;
	/// The values at the ends of blocks by number, with the node of the block in which it is defined, or null if not known yet.
	List<(VNInfo mValue, MachineDomTreeNode mNode)> mLiveOut = new .() ~ delete _;

	/// Blocks at whose start a range is known to have a value on all paths, or none on some.
	class EntryInfo
	{
		public BitVector mDefined ~ delete _;
		public BitVector mUndefined ~ delete _;

		public this(int count)
		{
			mDefined = new .(count);
			mUndefined = new .(count);
		}
	}

	Dictionary<LiveRange, EntryInfo> mEntryInfos = new .() ~ DeleteDictionaryAndValues!(_);

	/// A block in which the register is live from the start.
	struct LiveInBlock
	{
		public LiveRange mRange;
		/// Null once the block is done.
		public MachineDomTreeNode mNode;
		/// Where the register dies, or invalid if it is live through the block.
		public SlotIndex mKill;
		public VNInfo mValue;
	}

	List<LiveInBlock> mLiveIn = new .() ~ delete _;

	/// Prepares for calculations. This is needed when live ranges have changed otherwise.
	public void Reset(MachineFunction func, SlotIndexes indexes, MachineDominatorTree dominators, BumpAllocator alloc)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mIndexes = indexes;
		mDominators = dominators;
		mAlloc = alloc;
		ResetLiveOut();
		mLiveIn.Clear();
	}

	protected void ResetLiveOut()
	{
		let count = mFunc.NumBlockIDs;
		mSeen.Resize(count);
		mSeen.Clear();
		for (let info in mEntryInfos.Values)
			delete info;
		mEntryInfos.Clear();
		mLiveOut.Resize(count);
	}

	/// Says what value a block ends with. For all blocks where the register is live out this comes before AddLiveIn.
	public void SetLiveOut(MachineBasicBlock block, VNInfo value)
	{
		mSeen[block.mNumber] = true;
		mLiveOut[block.mNumber] = (value, null);
	}

	/// Adds a block at whose start the register is live with a value that CalculateValues finds.
	public void AddLiveIn(LiveRange range, MachineDomTreeNode node, SlotIndex kill = .())
	{
		mLiveIn.Add(.() { mRange = range, mNode = node, mKill = kill });
	}

	/// Makes the range reach a use, from all definitions that come to it. The register is undefined after some points.
	public void Extend(LiveRange range, SlotIndex use, Register register, Span<SlotIndex> undefs)
	{
		// The use can be the end of a block.
		let block = mIndexes.GetBlock(use.PrevSlot);
		if ((range.ExtendInBlock(undefs, mIndexes.GetStart(block), use, let isUndef) != null) || isUndef)
			return;
		if (!FindReachingDefs(range, block, use, register, undefs))
			CalculateValues();
	}

	/// Finds the values of the blocks that AddLiveIn has added.
	public void CalculateValues()
	{
		UpdateSSA();
		let updater = scope LiveRangeUpdater();
		for (let entry in mLiveIn)
		{
			// Done already.
			if (entry.mNode == null)
				continue;
			let block = entry.mNode.mBlock;
			var (start, end) = mIndexes.GetRange(block);
			if (entry.mKill.IsValid)
				end = entry.mKill;
			else
				mLiveOut[block.mNumber] = (entry.mValue, null);
			updater.Range = entry.mRange;
			updater.Add(start, end, entry.mValue);
		}
		// While the list is still there.
		updater.Flush();
		mLiveIn.Clear();
	}

	/// Whether a value comes to the start of the block on some path that has no undefined point after the definition.
	bool IsDefinedOnEntry(LiveRange range, Span<SlotIndex> undefs, MachineBasicBlock block, EntryInfo info)
	{
		let number = block.mNumber;
		if (info.mDefined[number])
			return true;
		if (info.mUndefined[number])
			return false;
		let seen = scope BitVector(mFunc.NumBlockIDs);
		let workList = scope List<MachineBasicBlock>();
		void AddPredecessors(MachineBasicBlock of)
		{
			for (let pred in of.mPredecessors)
			{
				if (seen[pred.mNumber])
					continue;
				seen.Add(pred.mNumber);
				workList.Add(pred);
			}
		}
		bool IsDefinedAtEnd(MachineBasicBlock pred, out bool isDone)
		{
			isDone = true;
			if (mSeen[pred.mNumber])
			{
				let value = mLiveOut[pred.mNumber].mValue;
				if ((value != null) && (value != sUndef))
					return true;
			}
			let (start, end) = mIndexes.GetRange(pred);
			// The last segment that starts in the block or before.
			let place = range.UpperBound(end.PrevSlot) - 1;
			if ((place >= 0) && (range.mSegments[place].mEnd > start))
				return !LiveRange.IsUndefIn(undefs, range.mSegments[place].mEnd, end);
			if (info.mUndefined[pred.mNumber] || LiveRange.IsUndefIn(undefs, start, end))
			{
				info.mUndefined[pred.mNumber] = true;
				return false;
			}
			isDone = false;
			return info.mDefined[pred.mNumber];
		}
		AddPredecessors(block);
		for (int i = 0; i < workList.Count; i++)
		{
			let pred = workList[i];
			if (IsDefinedAtEnd(pred, let isDone))
			{
				for (let succ in pred.mSuccessors)
					info.mDefined[succ.mNumber] = true;
				info.mDefined[number] = true;
				return true;
			}
			if (!isDone)
				AddPredecessors(pred);
		}
		info.mUndefined[number] = true;
		return false;
	}

	/// Goes back from the use to all definitions. If there is just one value, this adds the segments and returns true.
	/// Otherwise the blocks where the register is live in are added to the list.
	bool FindReachingDefs(LiveRange range, MachineBasicBlock useBlock, SlotIndex useIndex, Register register, Span<SlotIndex> undefs)
	{
		var use = useIndex;
		let workList = scope List<int>();
		workList.Add(useBlock.mNumber);
		bool isUnique = true, foundUndef = false;
		VNInfo found = null;
		for (int i = 0; i < workList.Count; i++)
		{
			let block = mFunc.GetBlock(workList[i]);
			foundUndef |= block.mPredecessors.IsEmpty;
			for (let pred in block.mPredecessors)
			{
				if (mSeen[pred.mNumber])
				{
					let value = mLiveOut[pred.mNumber].mValue;
					if (value != null)
					{
						isUnique &= (found == null) || (found == value);
						found = value;
					}
					continue;
				}
				let (start, end) = mIndexes.GetRange(pred);
				// Look for a value that lives to the end, or can.
				let value = range.ExtendInBlock(undefs, start, end, let isUndef);
				foundUndef |= isUndef;
				SetLiveOut(pred, isUndef ? sUndef : value);
				if (value != null)
				{
					isUnique &= (found == null) || (found == value);
					found = value;
				}
				if ((value != null) || isUndef)
					continue;
				if (pred != useBlock)
					workList.Add(pred.mNumber);
				else
					// The register is live through the block of the use because of a loop.
					use = .();
			}
		}
		mLiveIn.Clear();
		foundUndef |= (found == null) || (found == sUndef);
		if (!undefs.IsEmpty && foundUndef)
			isUnique = false;
		// Both the updater and the SSA algorithm are faster if the blocks are in order.
		if (workList.Count > 4)
			workList.Sort();
		if (isUnique)
		{
			// The former landing pads of SjLj exceptions read physical registers that nothing sets. The segments have no value then, as in upstream's
			// builds without assertions.
			if ((found == null) && !register.IsPhysical)
				Runtime.FatalError(scope $"use of {register} in '{mFunc.mSource.mName}' has no definition on any path");
			let updater = scope LiveRangeUpdater(range);
			for (let number in workList)
			{
				var (start, end) = mIndexes.GetRange(number);
				// The block of the use is only live up to there.
				if ((number == useBlock.mNumber) && use.IsValid)
					end = use;
				else
					mLiveOut[number] = (found, null);
				updater.Add(start, end, found);
			}
			return true;
		}
		EntryInfo info = null;
		if (!undefs.IsEmpty && !mEntryInfos.TryGetValue(range, out info))
			mEntryInfos[range] = info = new .(mFunc.NumBlockIDs);
		for (let number in workList)
		{
			let block = mFunc.GetBlock(number);
			if (!undefs.IsEmpty && !IsDefinedOnEntry(range, undefs, block, info))
				continue;
			AddLiveIn(range, mDominators.GetNode(block), (block == useBlock) ? use : .());
		}
		return false;
	}

	/// The node of the block where the value at the end of a block is defined.
	MachineDomTreeNode GetDefNode(int number)
	{
		var liveOut = ref mLiveOut[number];
		if (liveOut.mNode == null)
			liveOut.mNode = mDominators.GetNode(mIndexes.GetBlock(liveOut.mValue.mDef));
		return liveOut.mNode;
	}

	/// Gives each block in the list a value, which is new if different ones come from the predecessors.
	void UpdateSSA()
	{
		bool isChanged;
		repeat
		{
			isChanged = false;
			// Values come from the dominators, until there is nothing more to change.
			for (var entry in ref mLiveIn)
			{
				let node = entry.mNode;
				if (node == null)
					continue;
				let block = node.mBlock;
				let idom = node.mIDom;
				(VNInfo mValue, MachineDomTreeNode mNode) dominating = default;
				// It is live out of the dominator unless that has no value.
				bool needsPHI = (idom == null) || !mSeen[idom.mBlock.mNumber];
				if (!needsPHI)
				{
					dominating = mLiveOut[idom.mBlock.mNumber];
					if ((dominating.mValue != null) && (dominating.mValue != sUndef))
						dominating.mNode = GetDefNode(idom.mBlock.mNumber);
					// A value that is defined on the way from the dominator makes a new one necessary.
					for (let pred in block.mPredecessors)
					{
						let value = mLiveOut[pred.mNumber].mValue;
						if ((value == null) || (value == dominating.mValue))
							continue;
						if ((value == sUndef) || mDominators.Dominates(idom, GetDefNode(pred.mNumber)))
						{
							needsPHI = true;
							break;
						}
					}
				}
				if (needsPHI)
				{
					isChanged = true;
					let (start, end) = mIndexes.GetRange(block);
					let value = entry.mRange.CreateValue(start, mAlloc);
					entry.mValue = value;
					entry.mNode = null;
					if (entry.mKill.IsValid)
						entry.mRange.AddSegment(.(start, entry.mKill, value));
					else
					{
						entry.mRange.AddSegment(.(start, end, value));
						mLiveOut[block.mNumber] = (value, node);
					}
				}
				else if ((dominating.mValue != null) && (dominating.mValue != sUndef))
				{
					entry.mValue = dominating.mValue;
					// Not live out.
					if (entry.mKill.IsValid || (mLiveOut[block.mNumber].mValue == dominating.mValue))
						continue;
					isChanged = true;
					mLiveOut[block.mNumber] = dominating;
				}
			}
		}
		while (isChanged);
	}
}

/// Computes the live ranges of registers from their operands.
class LiveIntervalCalc : LiveRangeCalc
{
	void CreateDeadDef(LiveRange range, MachineOperand* operand)
	{
		range.CreateDeadDef(mIndexes.GetIndex(operand.mParent).GetRegSlot(operand.IsEarlyClobber), mAlloc);
	}

	/// Computes the interval of a virtual register.
	public void Calculate(LiveInterval interval, bool tracksSubRegs)
	{
		let register = interval.mRegister;
		// First a segment for each definition. It is important that debug values do not make a difference.
		for (let operand in mRegInfo.OperandsNoDebug(register))
		{
			if (!operand.IsDef && !operand.ReadsReg)
				continue;
			let subReg = operand.SubReg;
			if (interval.HasSubRanges || ((subReg != 0) && tracksSubRegs))
			{
				let lanes = (subReg != 0) ? mRegisterInfo.GetLaneMask(subReg) : mRegInfo.GetMaxLaneMask(register);
				// What has been found so far is for all lanes.
				if (!interval.HasSubRanges && !interval.IsEmpty)
					interval.CreateSubRange(mRegInfo.GetMaxLaneMask(register), interval, mAlloc);
				interval.RefineSubRanges(mAlloc, lanes, scope [&](range) =>
					{
						if (operand.IsDef)
							CreateDeadDef(range, operand);
					}, mIndexes, mRegisterInfo);
			}
			if (operand.IsDef && !interval.HasSubRanges)
				CreateDeadDef(interval, operand);
		}
		// Lanes that are used but never defined have no range.
		interval.RemoveEmptySubRanges();
		if (interval.HasSubRanges)
		{
			for (let range in interval.SubRanges)
			{
				let calc = scope LiveIntervalCalc();
				calc.Reset(mFunc, mIndexes, mDominators, mAlloc);
				calc.ExtendToUses(range, register, range.mLanes, interval);
			}
			interval.Clear();
			ConstructMainRange(interval);
		}
		else
		{
			ResetLiveOut();
			ExtendToUses(interval, register, LaneBitmask.MaxValue);
		}
	}

	/// Computes the range of the whole register from those of its parts.
	public void ConstructMainRange(LiveInterval interval)
	{
		for (let range in interval.SubRanges)
		{
			for (let value in range.mValues)
			{
				if (!value.IsUnused && !value.IsPHIDef)
					interval.CreateDeadDef(value.mDef, mAlloc);
			}
		}
		ResetLiveOut();
		ExtendToUses(interval, interval.mRegister, LaneBitmask.MaxValue, interval);
	}

	/// Adds a segment for each definition of the register.
	public void CreateDeadDefs(LiveRange range, Register register)
	{
		for (let operand in mRegInfo.Defs(register))
			CreateDeadDef(range, operand);
	}

	/// Makes the range reach all uses of a physical register.
	public void ExtendToUses(LiveRange range, Register register) => ExtendToUses(range, register, LaneBitmask.MaxValue);

	/// Makes the range reach all uses of the given lanes. The interval is given if the register has sub ranges.
	void ExtendToUses(LiveRange range, Register register, LaneBitmask lanes, LiveInterval interval = null)
	{
		let undefs = scope List<SlotIndex>();
		interval?.ComputeSubRangeUndefs(undefs, lanes, mRegInfo, mRegisterInfo, mIndexes);
		let isSubRange = lanes != LaneBitmask.MaxValue;
		for (let operand in mRegInfo.OperandsNoDebug(register))
		{
			// They will not be right any more. AddKillFlags sets them again.
			if (operand.IsUse)
				operand.IsKill = false;
			// Definitions of a part read the others, which only matters for the whole.
			if (!operand.ReadsReg || (isSubRange && operand.IsDef))
				continue;
			let subReg = operand.SubReg;
			if (subReg != 0)
			{
				var used = mRegisterInfo.GetLaneMask(subReg);
				if (operand.IsDef)
					used = ~used;
				if ((used & lanes) == 0)
					continue;
			}
			let inst = operand.mParent;
			let number = operand - inst.mOperands.Ptr;
			SlotIndex use;
			if (inst.IsPHI)
				// At the end of the predecessor.
				use = mIndexes.GetEnd(inst.mOperands[number + 1].Block);
			else
			{
				// A use that is tied to an early clobber must not reach the definition.
				bool isEarlyClobber = false;
				if (operand.IsDef)
					isEarlyClobber = operand.IsEarlyClobber;
				else if (inst.IsRegTiedToDef(number))
					isEarlyClobber = inst.mOperands[inst.GetTiedDef(number)].IsEarlyClobber;
				use = mIndexes.GetIndex(inst).GetRegSlot(isEarlyClobber);
			}
			Extend(range, use, register, undefs);
		}
	}
}
