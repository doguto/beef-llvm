// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/StackLifetime.cpp and llvm/include/llvm/Analysis/StackLifetime.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Compute live ranges of allocas. Live ranges are sets of "interesting" instructions: those that may start or end the lifetime of an alloca, and the
/// first instruction of each basic block.
class StackLifetime
{
	/// What is "alive" if control flow may reach the instruction with a different liveness of the alloca.
	public enum LivenessType
	{
		/// May be alive on some path.
		May,
		/// Must be alive on every path.
		Must
	}

	struct Marker
	{
		public int mAlloca;
		public bool mIsStart;
	}

	class BlockInfo
	{
		/// Which slots begin and end in the block.
		public BitVector mBegin = new .() ~ delete _;
		public BitVector mEnd = new .() ~ delete _;
		public BitVector mLiveIn = new .() ~ delete _;
		public BitVector mLiveOut = new .() ~ delete _;
		/// The numbers of the instructions of the block.
		public int mStart;
		public int mLast;
		public List<(int mNumber, Marker mMarker)> mMarkers = new .() ~ delete _;
	}

	readonly IRFunction mFunc;
	readonly LivenessType mType;
	Dictionary<BasicBlock, BlockInfo> mBlocks = new .() ~ DeleteDictionaryAndValues!(_);
	/// The blocks that can be reached, each after one that leads to it.
	List<BasicBlock> mOrder = new .() ~ delete _;
	List<CallBase> mMarkers = new .() ~ delete _;
	int mInstructions;
	int mAllocas;
	Dictionary<AllocaInst, int> mNumbers = new .() ~ delete _;
	List<BitVector> mRanges = new .() ~ DeleteContainerAndItems!(_);
	/// The allocas with at least one lifetime.start. All others live in the entire function.
	BitVector mInteresting = new .() ~ delete _;

	public this(IRFunction func, List<AllocaInst> allocas, LivenessType type)
	{
		mFunc = func;
		mType = type;
		mAllocas = allocas.Count;
		for (int i < mAllocas)
			mNumbers[allocas[i]] = i;
		CollectMarkers();
	}

	/// The lifetime intrinsics of the allocas.
	public List<CallBase> Markers => mMarkers;

	public BitVector GetLiveRange(AllocaInst alloca) => mRanges[mNumbers[alloca]];

	public BitVector CreateFullLiveRange()
	{
		let range = new BitVector(mInstructions);
		range.AddAll();
		return range;
	}

	public BitVector CreateEmptyLiveRange() => new BitVector(mInstructions);

	public void Run()
	{
		for (int i < mAllocas)
			mRanges.Add(mInteresting[i] ? CreateEmptyLiveRange() : CreateFullLiveRange());
		CalculateLocalLiveness();
		CalculateLiveIntervals();
	}

	void CollectMarkers()
	{
		mInteresting.Resize(mAllocas);
		let visited = scope HashSet<BasicBlock>();
		mOrder.Add(mFunc.mFirst);
		visited.Add(mFunc.mFirst);
		for (int i = 0; i < mOrder.Count; i++)
		{
			for (let successor in mOrder[i].GetSuccessors(.. scope .()))
			{
				if (visited.Add(successor))
					mOrder.Add(successor);
			}
		}

		for (let block in mOrder)
		{
			let info = new BlockInfo();
			mBlocks[block] = info;
			for (let bits in BitVector[?](info.mBegin, info.mEnd, info.mLiveIn, info.mLiveOut))
				bits.Resize(mAllocas);
			info.mStart = mInstructions++;
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				let call = InstCast.AsLifetimeIntrinsic(inst);
				if (call == null)
					continue;
				let alloca = call.GetOperand(0) as AllocaInst;
				if (alloca == null)
					continue;
				if (!mNumbers.TryGetValue(alloca, let number))
					continue;
				bool isStart = call.IntrinsicID == .LifetimeStart;
				if (isStart)
					mInteresting.Add(number);
				info.mMarkers.Add((mInstructions++, .() { mAlloca = number, mIsStart = isStart }));
				mMarkers.Add(call);
				(isStart ? info.mEnd : info.mBegin).Remove(number);
				(isStart ? info.mBegin : info.mEnd).Add(number);
			}
			info.mLast = mInstructions;
		}
	}

	static void Subtract(BitVector from, BitVector bits)
	{
		for (let bit in bits)
			from.Remove(bit);
	}

	void Flip(BitVector bits)
	{
		for (int i < mAllocas)
		{
			if (bits[i])
				bits.Remove(i);
			else
				bits.Add(i);
		}
	}

	void CalculateLocalLiveness()
	{
		// For Must, the bits mean "may be dead" until the end of the loop.
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (let block in mOrder)
			{
				let info = mBlocks[block];
				let bits = scope BitVector();
				bool hasPredecessors = false;
				for (let pred in block.GetPredecessors(.. scope .()))
				{
					// If a predecessor is unreachable, ignore it.
					if (!mBlocks.TryGetValue(pred, let predInfo))
						continue;
					hasPredecessors = true;
					bits.Add(predInfo.mLiveOut);
				}
				bits.Resize(mAllocas);
				// Everything is "may be dead" for entry without predecessors.
				if ((mType == .Must) && !hasPredecessors)
					bits.AddAll();
				info.mLiveIn.Add(bits);

				// With both markers in a block, the start comes after the end: the other case was dealt with when the markers were collected.
				Subtract(bits, (mType == .May) ? info.mEnd : info.mBegin);
				bits.Add((mType == .May) ? info.mBegin : info.mEnd);
				if (info.mLiveOut.Add(bits))
					changed = true;
			}
		}
		if (mType == .Must)
		{
			for (let info in mBlocks.Values)
			{
				Flip(info.mLiveIn);
				Flip(info.mLiveOut);
			}
		}
	}

	void CalculateLiveIntervals()
	{
		void AddRange(int alloca, int start, int end)
		{
			for (int i = start; i < end; i++)
				mRanges[alloca].Add(i);
		}

		let starts = scope List<int>();
		for (let info in mBlocks.Values)
		{
			// -1 means that the alloca is not alive.
			starts.Clear();
			for (int i < mAllocas)
				starts.Add(info.mLiveIn[i] ? info.mStart : -1);
			for (let entry in info.mMarkers)
			{
				let alloca = entry.mMarker.mAlloca;
				if (entry.mMarker.mIsStart)
				{
					if (starts[alloca] < 0)
						starts[alloca] = entry.mNumber;
				}
				else if (starts[alloca] >= 0)
				{
					AddRange(alloca, starts[alloca], entry.mNumber);
					starts[alloca] = -1;
				}
			}
			for (int i < mAllocas)
			{
				if (starts[i] >= 0)
					AddRange(i, starts[i], info.mLast);
			}
		}
	}
}
