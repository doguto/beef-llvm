// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/{LiveInterval,LiveIntervals,LiveIntervalUnion}.cpp, without value numbers
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Instruction number n covers the positions 4n to 4n + 3: sources are read until 4n + 2, results exist from there on.
/// Results that are written early exist from 4n + 1 on.
static class SlotIndex
{
	public const int cPerInstruction = 4;
	public const int cEarly = 1;
	public const int cResult = 2;
	public const int cDead = 3;
}

/// Half open: from mStart up to, but excluding, mEnd.
struct LiveSegment
{
	public int32 mStart;
	public int32 mEnd;

	public this(int start, int end)
	{
		mStart = (.)start;
		mEnd = (.)end;
	}
}

/// Where a register holds a value that is read later.
class LiveInterval
{
	public Register mReg;
	/// Sorted, and neither overlapping nor touching once the interval is complete.
	public List<LiveSegment> mSegments = new .() ~ delete _;
	/// How much slower the function gets if this is kept in memory; infinite if that is impossible.
	public float mWeight;

	public this(Register register)
	{
		mReg = register;
	}

	public bool IsEmpty => mSegments.IsEmpty;
	public bool IsSpillable => mWeight != float.PositiveInfinity;

	/// Index of the first segment that ends after a position.
	static int Find(List<LiveSegment> segments, int position)
	{
		int low = 0, high = segments.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (segments[middle].mEnd <= position)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	public static bool Overlap(List<LiveSegment> a, List<LiveSegment> b)
	{
		if (a.IsEmpty || b.IsEmpty)
			return false;
		int i = Find(a, b[0].mStart), j = Find(b, a[0].mStart);
		while ((i < a.Count) && (j < b.Count))
		{
			if (a[i].mEnd <= b[j].mStart)
				i++;
			else if (b[j].mEnd <= a[i].mStart)
				j++;
			else
				return true;
		}
		return false;
	}

	public bool Overlaps(LiveInterval other) => Overlap(mSegments, other.mSegments);

	/// Sorts the segments and joins those that touch.
	public static void Normalize(List<LiveSegment> segments)
	{
		if (segments.Count < 2)
			return;
		segments.Sort(scope (a, b) => a.mStart <=> b.mStart);
		int count = 1;
		for (int i = 1; i < segments.Count; i++)
		{
			let current = segments[i];
			var last = ref segments[count - 1];
			if (current.mStart <= last.mEnd)
				last.mEnd = Math.Max(last.mEnd, current.mEnd);
			else
				segments[count++] = current;
		}
		segments.Count = count;
	}

	public void Join(LiveInterval other)
	{
		mSegments.AddRange(other.mSegments);
		Normalize(mSegments);
	}
}

/// Live intervals of all registers of a function.
class LiveIntervals
{
	readonly MachineFunction mFunc;
	/// By index of the virtual register; null for registers that are not used.
	public List<LiveInterval> mIntervals = new .() ~ DeleteContainerAndItems!(_);
	/// Where physical registers are used directly or changed by calls, by unit.
	public List<LiveSegment>[] mFixed ~ DeleteContainerAndItems!(_);
	/// The unit of each physical register. Registers that overlap have the same unit.
	public readonly uint16[] mUnits ~ delete _;
	/// Positions of the first instruction of every block, and behind the last block.
	int32[] mBlockStarts ~ delete _;
	/// Position of every instruction that changes most registers, with its mask.
	List<(int32 mPosition, uint8* mMask)> mMasks = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mFunc = func;
		mUnits = ComputeUnits(func.mRegisterInfo);
		mFixed = new List<LiveSegment>[func.mRegisterInfo.NumRegisters];
		for (let unit in mUnits)
		{
			if (mFixed[unit] == null)
				mFixed[unit] = new .();
		}
		Compute();
	}

	/// The outermost register around each one stands for all of them.
	static uint16[] ComputeUnits(MCRegisterInfo registerInfo)
	{
		let units = new uint16[registerInfo.NumRegisters];
		for (int register < units.Count)
		{
			units[register] = (.)register;
			for (let outer in registerInfo.GetSuperRegs((.)register))
			{
				if (registerInfo.GetSuperRegs(outer).IsEmpty)
					units[register] = outer;
			}
		}
		return units;
	}

	void Number()
	{
		mFunc.RenumberBlocks();
		mBlockStarts = new int32[mFunc.mBlocks.Count + 1];
		int32 number = 0;
		for (let block in mFunc.mBlocks)
		{
			mBlockStarts[@block.Index] = number * SlotIndex.cPerInstruction;
			// A position for registers that are live at the start.
			number++;
			for (let inst in block.Instructions)
				inst.mSlot = number++ * SlotIndex.cPerInstruction;
		}
		mBlockStarts[mFunc.mBlocks.Count] = number * SlotIndex.cPerInstruction;
	}

	/// Which virtual registers have a value at the end of each block.
	uint64[] ComputeLiveOuts(int words)
	{
		let blocks = mFunc.mBlocks;
		let liveIn = new uint64[blocks.Count * words];
		defer delete liveIn;
		let liveOut = new uint64[blocks.Count * words];
		let defined = new uint64[blocks.Count * words];
		defer delete defined;
		for (let block in blocks)
		{
			let start = @block.Index * words;
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsUse || !operand.mReg.IsVirtual || operand.mIsUndef)
						continue;
					let index = operand.mReg.VirtualIndex;
					if (((defined[start + (index >> 6)] >> (index & 63)) & 1) == 0)
						liveIn[start + (index >> 6)] |= (uint64)1 << (index & 63);
				}
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.mIsDef && operand.mReg.IsVirtual)
						defined[start + (operand.mReg.VirtualIndex >> 6)] |= (uint64)1 << (operand.mReg.VirtualIndex & 63);
				}
			}
		}
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (int number = blocks.Count - 1; number >= 0; number--)
			{
				let start = number * words;
				for (let successor in blocks[number].mSuccessors)
				{
					let from = successor.mNumber * words;
					for (int i < words)
						liveOut[start + i] |= liveIn[from + i];
				}
				for (int i < words)
				{
					let updated = liveIn[start + i] | (liveOut[start + i] & ~defined[start + i]);
					changed |= updated != liveIn[start + i];
					liveIn[start + i] = updated;
				}
			}
		}
		return liveOut;
	}

	void Compute()
	{
		Number();
		let count = mFunc.mVirtualRegisters.Count;
		for (int i < count)
			mIntervals.Add(null);
		let words = (count + 63) / 64;
		let liveOut = ComputeLiveOuts(words);
		defer delete liveOut;
		// Position where the value that is live at the moment stops being needed, walking backwards; 0 if there is none.
		let ends = new int32[count];
		defer delete ends;
		let fixedEnds = scope int32[mUnits.Count];
		let liveRegisters = scope List<int>();
		let liveUnits = scope List<uint16>();
		for (let block in mFunc.mBlocks)
		{
			let blockStart = mBlockStarts[@block.Index], blockEnd = mBlockStarts[@block.Index + 1];
			liveRegisters.Clear();
			liveUnits.Clear();
			for (int i < words)
			{
				var bits = liveOut[@block.Index * words + i];
				while (bits != 0)
				{
					let index = i * 64 + MathExtras.CountTrailingZeros(bits);
					bits &= bits - 1;
					ends[index] = blockEnd;
					liveRegisters.Add(index);
				}
			}
			for (var inst = block.mLast; inst != null; inst = inst.mPrev)
			{
				let slot = inst.mSlot;
				for (let operand in ref inst.mOperands)
				{
					if (operand.mKind == .RegisterMask)
						mMasks.Add((slot, operand.mMask));
					if (!operand.IsReg || !operand.mIsDef || !operand.mReg.IsValid)
						continue;
					let start = slot + (operand.mIsEarlyClobber ? SlotIndex.cEarly : SlotIndex.cResult);
					if (operand.mReg.IsVirtual)
					{
						let index = operand.mReg.VirtualIndex;
						AddSegment(index, start, (ends[index] != 0) ? ends[index] : slot + SlotIndex.cDead);
						ends[index] = 0;
					}
					else
					{
						let unit = mUnits[operand.mReg.Physical];
						mFixed[unit].Add(.(start, (fixedEnds[unit] != 0) ? fixedEnds[unit] : slot + SlotIndex.cDead));
						fixedEnds[unit] = 0;
					}
				}
				for (let operand in ref inst.mOperands)
				{
					if (!operand.IsUse || !operand.mReg.IsValid || operand.mIsUndef)
						continue;
					if (operand.mReg.IsVirtual)
					{
						let index = operand.mReg.VirtualIndex;
						if (ends[index] == 0)
						{
							ends[index] = slot + SlotIndex.cResult;
							liveRegisters.Add(index);
						}
					}
					else
					{
						let unit = mUnits[operand.mReg.Physical];
						if (fixedEnds[unit] == 0)
						{
							fixedEnds[unit] = slot + SlotIndex.cResult;
							liveUnits.Add(unit);
						}
					}
				}
			}
			for (let index in liveRegisters)
			{
				if (ends[index] != 0)
					AddSegment(index, blockStart, ends[index]);
				ends[index] = 0;
			}
			for (let unit in liveUnits)
			{
				if (fixedEnds[unit] != 0)
					mFixed[unit].Add(.(blockStart, fixedEnds[unit]));
				fixedEnds[unit] = 0;
			}
		}
		for (let interval in mIntervals)
		{
			if (interval != null)
				LiveInterval.Normalize(interval.mSegments);
		}
		for (let segments in mFixed)
		{
			if (segments != null)
				LiveInterval.Normalize(segments);
		}
		mMasks.Sort(scope (a, b) => a.mPosition <=> b.mPosition);
	}

	void AddSegment(int index, int start, int end)
	{
		if (mIntervals[index] == null)
			mIntervals[index] = new .(.Virtual(index));
		mIntervals[index].mSegments.Add(.(start, end));
	}

	/// The interval of a register that was made for one or two neighboring instructions.
	public LiveInterval AddShortInterval(Register register, int start, int end)
	{
		while (mIntervals.Count <= register.VirtualIndex)
			mIntervals.Add(null);
		AddSegment(register.VirtualIndex, start, end);
		let interval = mIntervals[register.VirtualIndex];
		interval.mWeight = float.PositiveInfinity;
		return interval;
	}

	/// Whether the function uses the physical register directly, or a call changes it, while the interval has a value.
	public bool ConflictsWithFixed(LiveInterval interval, MCRegister register)
	{
		if (LiveInterval.Overlap(interval.mSegments, mFixed[mUnits[register]]))
			return true;
		for (let segment in interval.mSegments)
		{
			int low = 0, high = mMasks.Count;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (mMasks[middle].mPosition + SlotIndex.cDead <= segment.mStart)
					low = middle + 1;
				else
					high = middle;
			}
			for (int i = low; (i < mMasks.Count) && (mMasks[i].mPosition + SlotIndex.cResult < segment.mEnd); i++)
			{
				MachineOperand mask = .() { mMask = mMasks[i].mMask };
				if (mask.Clobbers(register))
					return true;
			}
		}
		return false;
	}
}
