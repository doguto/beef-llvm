// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SwitchLoweringUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Neighboring cases of a switch that are tested together.
struct CaseCluster
{
	public enum Kind : uint8
	{
		/// All values go to mBlock.
		case Range, JumpTable, BitTests;
	}

	public Kind mKind;
	public ConstantInt mLow, mHigh;
	public MachineBasicBlock mBlock;
	/// In mJumpTables or mBitTests of SwitchLowering.
	public int mIndex;
	public BranchProbability mProbability;

	public static Self Range(ConstantInt low, ConstantInt high, MachineBasicBlock block, BranchProbability probability) =>
		.() { mLow = low, mHigh = high, mBlock = block, mProbability = probability };
	public static Self Special(Kind kind, ConstantInt low, ConstantInt high, int index, BranchProbability probability) =>
		.() { mKind = kind, mLow = low, mHigh = high, mIndex = index, mProbability = probability };
}

/// One comparison and a branch, for a part of a switch or of a condition that was split.
struct CaseBlock
{
	public CondCode mCondition;
	/// If mMiddle is not null, the test is mLeft <= mMiddle && mMiddle <= mRight.
	public Value mLeft, mMiddle, mRight;
	public MachineBasicBlock mTrueBlock, mFalseBlock;
	/// The block that this goes into.
	public MachineBasicBlock mBlock;
	public SDLoc mLoc;
	public BranchProbability mTrueProbability = .Unknown, mFalseProbability = .Unknown;
	public bool mIsUnpredictable;

	public this(CondCode condition, Value left, Value right, Value middle, MachineBasicBlock trueBlock, MachineBasicBlock falseBlock, MachineBasicBlock block, SDLoc loc,
		BranchProbability trueProbability = .Unknown, BranchProbability falseProbability = .Unknown, bool isUnpredictable = false)
	{
		mCondition = condition;
		mLeft = left;
		mMiddle = middle;
		mRight = right;
		mTrueBlock = trueBlock;
		mFalseBlock = falseBlock;
		mBlock = block;
		mLoc = loc;
		mTrueProbability = trueProbability;
		mFalseProbability = falseProbability;
		mIsUnpredictable = isUnpredictable;
	}
}

/// A jump table and the block that checks the range before it.
class JumpTableBlock
{
	// The check
	public APInt mFirst, mLast;
	public Value mValue;
	public MachineBasicBlock mHeaderBlock;
	public bool mIsEmitted;
	/// The value is always in the range.
	public bool mIsFallthroughUnreachable;
	// The jump
	/// Holds the index.
	public Register mRegister;
	public int mTable;
	public MachineBasicBlock mBlock, mDefault;
	public SDLoc mLoc;
}

/// Tests of a value against masks, one after the other.
class BitTestBlock
{
	public struct Case
	{
		public uint64 mMask;
		public MachineBasicBlock mBlock, mTarget;
		public BranchProbability mProbability;
	}

	public APInt mFirst, mRange;
	public Value mValue;
	public Register mRegister;
	public MVT mRegisterVT = .Other;
	public bool mIsEmitted;
	/// Every value in the range has a case.
	public bool mIsContiguousRange;
	public bool mIsFallthroughUnreachable;
	public MachineBasicBlock mParent, mDefault;
	public List<Case> mCases = new .() ~ delete _;
	public BranchProbability mProbability, mDefaultProbability;
}

/// Clusters from mFirst to mLast that still need code in mBlock.
struct SwitchWorkListItem
{
	public MachineBasicBlock mBlock;
	public int mFirst, mLast;
	/// What is known about the value, or null.
	public ConstantInt mGreaterEqual, mLess;
	public BranchProbability mDefaultProbability;
}

/// Finds good ways to do a switch and keeps the code for it that is not written yet.
class SwitchLowering
{
	public delegate void(MachineBasicBlock source, MachineBasicBlock dest, BranchProbability probability) mAddSuccessor ~ delete _;
	readonly FunctionLoweringInfo mFuncInfo;
	public List<CaseBlock> mCases = new .() ~ delete _;
	public List<JumpTableBlock> mJumpTables = new .() ~ DeleteContainerAndItems!(_);
	public List<BitTestBlock> mBitTests = new .() ~ DeleteContainerAndItems!(_);

	public this(FunctionLoweringInfo funcInfo)
	{
		mFuncInfo = funcInfo;
	}

	public void Clear()
	{
		mCases.Clear();
		ClearAndDeleteItems!(mJumpTables);
		ClearAndDeleteItems!(mBitTests);
	}

	static uint64 GetRange(List<CaseCluster> clusters, int first, int last) =>
		(clusters[last].mHigh.mValue - clusters[first].mLow.mValue).LimitedValue((uint64.MaxValue - 1) / 100) + 1;

	/// Sorts cases and joins neighbors that go to the same block.
	public static void SortAndRangeify(List<CaseCluster> clusters)
	{
		clusters.Sort(scope (a, b) => a.mLow.mValue.SLt(b.mLow.mValue) ? -1 : (b.mLow.mValue.SLt(a.mLow.mValue) ? 1 : 0));
		int count = 0;
		for (let cluster in clusters)
		{
			if ((count != 0) && (clusters[count - 1].mBlock == cluster.mBlock) && (cluster.mLow.mValue - clusters[count - 1].mHigh.mValue).IsOne)
			{
				clusters[count - 1].mHigh = cluster.mLow;
				clusters[count - 1].mProbability = clusters[count - 1].mProbability + cluster.mProbability;
			}
			else
				clusters[count++] = cluster;
		}
		clusters.Count = count;
	}

	/// Replaces clusters with jump tables where they are dense enough.
	public void FindJumpTables(List<CaseCluster> clusters, Instruction inst, SDLoc loc, bool optSize)
	{
		let lowering = mFuncInfo.mTLI;
		if (!lowering.AreJTsAllowed(inst.Func))
			return;
		let minEntries = lowering.MinimumJumpTableEntries;
		let smallCount = minEntries / 2;
		let count = clusters.Count;
		if ((count < 2) || (count < minEntries))
			return;

		// Values in the clusters up to an index. Upstream counts with 32 bits.
		let totals = scope uint32[count];
		for (int i < count)
		{
			totals[i] = (uint32)((clusters[i].mHigh.mValue - clusters[i].mLow.mValue).LimitedValue(uint64.MaxValue) &+ 1);
			if (i != 0)
				totals[i] &+= totals[i - 1];
		}
		uint64 CasesBetween(int first, int last) => (uint32)(totals[last] &- ((first == 0) ? 0 : totals[first - 1]));

		if (lowering.IsSuitableForJumpTable(optSize, CasesBetween(0, count - 1), GetRange(clusters, 0, count - 1)))
		{
			if (BuildJumpTable(clusters, 0, count - 1, inst, loc, let cluster))
			{
				clusters[0] = cluster;
				clusters.Count = 1;
				return;
			}
		}
		if (lowering.mTM.mOptLevel == .None)
			return;

		// Split into as few partitions as possible. Among equal counts, prefer tables and single cases over tables with few cases.
		const int cFewCases = 1;
		const int cTable = 1;
		const int cSingleCase = 2;
		let minPartitions = scope int[count];
		let lastElement = scope int[count];
		let scores = scope int[count];
		minPartitions[count - 1] = 1;
		lastElement[count - 1] = count - 1;
		scores[count - 1] = cSingleCase;
		for (int i = count - 2; i >= 0; i--)
		{
			minPartitions[i] = minPartitions[i + 1] + 1;
			lastElement[i] = i;
			scores[i] = scores[i + 1] + cSingleCase;
			for (int j = count - 1; j > i; j--)
			{
				if (!lowering.IsSuitableForJumpTable(optSize, CasesBetween(i, j), GetRange(clusters, i, j)))
					continue;
				let partitions = 1 + ((j == count - 1) ? 0 : minPartitions[j + 1]);
				var score = (j == count - 1) ? 0 : scores[j + 1];
				let entries = j - i + 1;
				if (entries == 1)
					score += cSingleCase;
				else if (entries <= smallCount)
					score += cFewCases;
				else if (entries >= minEntries)
					score += cTable;
				if ((partitions < minPartitions[i]) || ((partitions == minPartitions[i]) && (score > scores[i])))
				{
					minPartitions[i] = partitions;
					lastElement[i] = j;
					scores[i] = score;
				}
			}
		}

		int dest = 0;
		int last;
		for (int first = 0; first < count; first = last + 1)
		{
			last = lastElement[first];
			if ((last - first + 1 >= minEntries) && BuildJumpTable(clusters, first, last, inst, loc, let cluster))
				clusters[dest++] = cluster;
			else
			{
				for (int i = first; i <= last; i++)
					clusters[dest++] = clusters[i];
			}
		}
		clusters.Count = dest;
	}

	/// Whether masks do for clusters, given how many comparisons each block needs.
	bool IsSuitableForBitTests(List<CaseCluster> clusters, int first, int last, bool compareByIdentity)
	{
		let comparisons = scope Dictionary<BasicBlock, int>();
		int total = 0, max = 0;
		for (int i = first; i <= last; i++)
		{
			let isSingle = compareByIdentity ? (clusters[i].mLow == clusters[i].mHigh) : (clusters[i].mLow.mValue == clusters[i].mHigh.mValue);
			let added = isSingle ? 1 : 2;
			if (comparisons.TryAdd(clusters[i].mBlock.mSource, ?, let place))
				*place = 0;
			*place += added;
			total += added;
			max = Math.Max(max, *place);
		}
		return mFuncInfo.mTLI.IsSuitableForBitTests(comparisons.Count, total, max, clusters[first].mLow.mValue, clusters[last].mHigh.mValue, mFuncInfo.mMF.DataLayout);
	}

	bool BuildJumpTable(List<CaseCluster> clusters, int first, int last, Instruction inst, SDLoc loc, out CaseCluster result)
	{
		result = default;
		if (IsSuitableForBitTests(clusters, first, last, false))
			return false;

		var probability = BranchProbability.Zero;
		let table = scope List<MachineBasicBlock>();
		let probabilities = scope Dictionary<MachineBasicBlock, BranchProbability>();
		let defaultBlock = mFuncInfo.GetBlock(inst.SwitchDefault);
		for (int i = first; i <= last; i++)
		{
			let cluster = clusters[i];
			probability = probability + cluster.mProbability;
			if (i != first)
			{
				let gap = (cluster.mLow.mValue - clusters[i - 1].mHigh.mValue).LimitedValue(uint64.MaxValue) - 1;
				for (uint64 j < gap)
					table.Add(defaultBlock);
			}
			let size = (cluster.mHigh.mValue - cluster.mLow.mValue).LimitedValue(uint64.MaxValue) + 1;
			for (uint64 j < size)
				table.Add(cluster.mBlock);
			let known = probabilities.TryGetValue(cluster.mBlock, let old) ? old : BranchProbability.Zero;
			probabilities[cluster.mBlock] = known + cluster.mProbability;
		}

		let block = mFuncInfo.mMF.CreateBlock(inst.mParent);
		let done = scope HashSet<MachineBasicBlock>();
		for (let successor in table)
		{
			if (done.Add(successor))
				mAddSuccessor(block, successor, probabilities.TryGetValue(successor, let known) ? known : .Unknown);
		}
		block.NormalizeProbabilities();

		let header = new JumpTableBlock();
		header.mFirst = clusters[first].mLow.mValue;
		header.mLast = clusters[last].mHigh.mValue;
		header.mValue = inst.GetOperand(0);
		header.mTable = mFuncInfo.mMF.GetOrCreateJumpTables(mFuncInfo.mTLI.GetJumpTableEncoding()).Add(new .(table.GetEnumerator()));
		header.mBlock = block;
		header.mLoc = loc;
		mJumpTables.Add(header);
		result = .Special(.JumpTable, clusters[first].mLow, clusters[last].mHigh, mJumpTables.Count - 1, probability);
		return true;
	}

	/// Replaces clusters with tests of masks where few blocks are the targets.
	public void FindBitTestClusters(List<CaseCluster> clusters, Instruction inst)
	{
		let lowering = mFuncInfo.mTLI;
		let layout = mFuncInfo.mMF.DataLayout;
		if (lowering.mTM.mOptLevel == .None)
			return;
		let pointerVT = lowering.GetPointerTy(layout);
		if (!lowering.IsOperationLegal(ISD.SHL, pointerVT))
			return;
		let bitWidth = pointerVT.Bits;
		let count = clusters.Count;
		let minPartitions = scope int[count];
		let lastElement = scope int[count];
		minPartitions[count - 1] = 1;
		lastElement[count - 1] = count - 1;
		let blocks = scope List<MachineBasicBlock>();
		for (int i = count - 2; i >= 0; i--)
		{
			minPartitions[i] = minPartitions[i + 1] + 1;
			lastElement[i] = i;
			for (int j = Math.Min(count - 1, i + bitWidth - 1); j > i; j--)
			{
				if (!lowering.RangeFitsInWord(clusters[i].mLow.mValue, clusters[j].mHigh.mValue, layout))
					continue;
				bool isRangesOnly = true;
				blocks.Clear();
				for (int k = i; k <= j; k++)
				{
					if (clusters[k].mKind != .Range)
					{
						isRangesOnly = false;
						break;
					}
					if ((blocks.Count <= 3) && !blocks.Contains(clusters[k].mBlock))
						blocks.Add(clusters[k].mBlock);
				}
				if (!isRangesOnly || (blocks.Count > 3))
					break;
				let partitions = 1 + ((j == count - 1) ? 0 : minPartitions[j + 1]);
				if (partitions < minPartitions[i])
				{
					minPartitions[i] = partitions;
					lastElement[i] = j;
				}
			}
		}

		int dest = 0;
		int last;
		for (int first = 0; first < count; first = last + 1)
		{
			last = lastElement[first];
			if (BuildBitTests(clusters, first, last, inst, let cluster))
				clusters[dest++] = cluster;
			else
			{
				for (int i = first; i <= last; i++)
					clusters[dest++] = clusters[i];
			}
		}
		clusters.Count = dest;
	}

	struct CaseBits
	{
		public uint64 mMask;
		public MachineBasicBlock mBlock;
		public int mBits;
		public BranchProbability mProbability;
	}

	bool BuildBitTests(List<CaseCluster> clusters, int first, int last, Instruction inst, out CaseCluster result)
	{
		result = default;
		if ((first == last) || !IsSuitableForBitTests(clusters, first, last, true))
			return false;
		let low = clusters[first].mLow.mValue, high = clusters[last].mHigh.mValue;
		let bitWidth = mFuncInfo.mTLI.GetPointerTy(mFuncInfo.mMF.DataLayout).Bits;
		bool isContiguous = true;
		for (int i = first + 1; i <= last; i++)
		{
			if (clusters[i].mLow.mValue != clusters[i - 1].mHigh.mValue + APInt.One(clusters[i].mLow.mValue.Width))
			{
				isContiguous = false;
				break;
			}
		}

		let block = new BitTestBlock();
		if (low.IsStrictlyPositive && high.SLt(APInt(high.Width, (uint64)bitWidth)))
		{
			// The subtraction of the lowest value is not needed. This adds values that have no case.
			block.mFirst = APInt(low.Width, 0);
			block.mRange = high;
			isContiguous = false;
		}
		else
		{
			block.mFirst = low;
			block.mRange = high - low;
		}

		let targets = scope List<CaseBits>();
		var total = BranchProbability.Zero;
		for (int i = first; i <= last; i++)
		{
			let cluster = clusters[i];
			var index = targets.FindIndex(scope (target) => target.mBlock == cluster.mBlock);
			if (index < 0)
			{
				index = targets.Count;
				targets.Add(.() { mBlock = cluster.mBlock, mProbability = .Zero });
			}
			let from = (cluster.mLow.mValue - block.mFirst).ZExtValue, to = (cluster.mHigh.mValue - block.mFirst).ZExtValue;
			targets[index].mMask |= (uint64.MaxValue >> (int)(63 - (to - from))) << (int)from;
			targets[index].mBits += (int)(to - from) + 1;
			targets[index].mProbability = targets[index].mProbability + cluster.mProbability;
			total = total + cluster.mProbability;
		}
		// The likely ones first, then those with many values.
		targets.Sort(scope (a, b) =>
			{
				if (a.mProbability != b.mProbability)
					return b.mProbability <=> a.mProbability;
				if (a.mBits != b.mBits)
					return b.mBits <=> a.mBits;
				return a.mMask <=> b.mMask;
			});
		for (let target in targets)
		{
			block.mCases.Add(.() { mMask = target.mMask, mBlock = mFuncInfo.mMF.CreateBlock(inst.mParent), mTarget = target.mBlock,
				mProbability = target.mProbability });
		}
		block.mValue = inst.GetOperand(0);
		block.mIsContiguousRange = isContiguous;
		block.mProbability = total;
		mBitTests.Add(block);
		result = .Special(.BitTests, clusters[first].mLow, clusters[last].mHigh, mBitTests.Count - 1, total);
		return true;
	}

	/// How many clusters of a range come before one if the likely ones come first.
	static int GetRank(List<CaseCluster> clusters, CaseCluster cluster, int first, int last)
	{
		int count = 0;
		for (int i = first; i <= last; i++)
		{
			let other = clusters[i];
			if ((other.mProbability != cluster.mProbability) ? (other.mProbability > cluster.mProbability) : other.mLow.mValue.SLt(cluster.mLow.mValue))
				count++;
		}
		return count;
	}

	/// Splits clusters into halves of about the same probability.
	public static void ComputeSplit(List<CaseCluster> clusters, SwitchWorkListItem item, out int lastLeft, out int firstRight, out BranchProbability left,
		out BranchProbability right)
	{
		lastLeft = item.mFirst;
		firstRight = item.mLast;
		left = clusters[lastLeft].mProbability + item.mDefaultProbability / 2;
		right = clusters[firstRight].mProbability + item.mDefaultProbability / 2;
		for (int i = 0; lastLeft + 1 < firstRight; i++)
		{
			// Alternate if both are equal.
			if ((left < right) || ((left == right) && ((i & 1) != 0)))
				left = left + clusters[++lastLeft].mProbability;
			else
				right = right + clusters[--firstRight].mProbability;
		}

		// Up to three clusters are a leaf of the tree. Fill up a leaf if that does not make its new cluster wait longer.
		while (true)
		{
			let leftCount = lastLeft - item.mFirst + 1, rightCount = item.mLast - firstRight + 1;
			if ((Math.Min(leftCount, rightCount) >= 3) || (Math.Max(leftCount, rightCount) <= 3))
				break;
			if (leftCount < rightCount)
			{
				let cluster = clusters[firstRight];
				if (GetRank(clusters, cluster, item.mFirst, lastLeft) > GetRank(clusters, cluster, firstRight, item.mLast))
					break;
				lastLeft++;
				firstRight++;
			}
			else
			{
				let cluster = clusters[lastLeft];
				if (GetRank(clusters, cluster, firstRight, item.mLast) > GetRank(clusters, cluster, item.mFirst, lastLeft))
					break;
				lastLeft--;
				firstRight--;
			}
		}
	}
}
