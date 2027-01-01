// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineBlockPlacement.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Orders the blocks so that likely ways fall through, and aligns loops. Blocks form chains, from the innermost loops outwards, whose blocks will follow
/// each other. Small blocks are duplicated if that lets more ways fall through.
class MachineBlockPlacement
{
	/// Blocks with more predecessors are not looked at closely.
	/// How much of the smallest hot count has to be won for each copied instruction.
	const uint64 cDuplicationHotPercent = 50;
	const int cPredecessorLimit = 1000;
	const int cLoopToColdBlockRatio = 5;
	/// So many triangles in a row are worth duplicating the blocks between them.
	const int cTriangleChainCount = 2;
	static BranchProbability LikelyProbability => .Get(80, 100);
	/// Copying must win so much of the frequency of the entry.
	static BranchProbability DuplicationPenalty => .Get(2, 100);

	class BlockChain
	{
		public List<MachineBasicBlock> mBlocks = new .() ~ delete _;
		/// Edges to it from blocks that are neither placed nor in the chain.
		public int mUnscheduledPredecessors;

		public MachineBasicBlock First => mBlocks[0];
		public MachineBasicBlock Last => mBlocks.Back;
	}

	struct Choice
	{
		public MachineBasicBlock mBlock;
		public bool mShouldDuplicate;
	}

	struct WeightedEdge
	{
		public BlockFrequency mWeight;
		public MachineBasicBlock mSource;
		public MachineBasicBlock mDest;
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineLoopInfo mLoops;
	readonly MachineBlockFrequencyInfo mFrequencies;
	MachinePostDominatorTree mPostDominators ~ delete _;
	TailDuplicator mDuplicator ~ delete _;
	readonly bool mHasProfile;
	/// The frequency that has to be won for each copied instruction, if there is a profile.
	BlockFrequency mDuplicationThreshold;
	/// Whether what is won by a copy is measured in counts of the profile instead of frequencies.
	bool mUsesCounts;

	List<BlockChain> mAllChains = new .() ~ DeleteContainerAndItems!(_);
	/// By block number.
	BlockChain[] mChains ~ delete _;
	/// The first blocks of chains all of whose predecessors have been placed.
	List<MachineBasicBlock> mWork = new .() ~ delete _;
	List<MachineBasicBlock> mEHPadWork = new .() ~ delete _;
	/// Successors that have been chosen in advance.
	Dictionary<MachineBasicBlock, Choice> mComputedEdges = new .() ~ delete _;
	/// The block at which the current loop is best left.
	MachineBasicBlock mPreferredExit;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mLoops = manager.Loops;
		mFrequencies = manager.Frequencies;
		mPostDominators = new .(func);
		mHasProfile = func.mSource.HasProfileData;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations && (func.FirstBlock?.mNext != null))
			scope MachineBlockPlacement(func, manager).Run();
	}

	void Run()
	{
		let hotCount = mHasProfile ? mFunc.Profile.HotCountThreshold : (uint64?)null;
		if (hotCount.HasValue)
		{
			mUsesCounts = true;
			mDuplicationThreshold = BlockFrequency(hotCount.Value * cDuplicationHotPercent / 100);
		}
		else if (mHasProfile)
		{
			var highest = BlockFrequency(0);
			for (let block in mFunc.Blocks)
				highest = Math.Max(highest, mFrequencies[block]);
			mDuplicationThreshold = highest * DuplicationPenalty;
		}
		let optForSize = mFunc.ShouldOptimizeForSize(mFrequencies);
		int count = 0;
		for (let block in mFunc.Blocks)
			count++;
		// The layout by the Ext-TSP model comes last, and replaces this one if only the size matters.
		let allowsExtTSP = (count >= 3) && ((uint64)count <= CodeGenTuning.sExtTSPMaxBlocks);
		let usesExtTSP = allowsExtTSP && (CodeGenTuning.sEnableExtTSP ?? false) && (CodeGenTuning.sExtTSPWithoutProfile || mHasProfile);
		let usesExtTSPForSize = allowsExtTSP && optForSize && CodeGenTuning.sExtTSPForSize;
		let duplicateSize = optForSize ? 1 : CodeGenTuning.sTailDuplicatePlacementSize ?? ((mFunc.OptLevel >= .Aggressive) ? 4 : 2);
		mDuplicator = new .(mFunc, mFrequencies, false, true, duplicateSize);
		if (!usesExtTSPForSize)
		{
			FindTriangleChains();
			BuildAllChains();
		}
		count = 0;
		for (let block in mFunc.Blocks)
			count++;
		if (count > 3)
		{
			// Must not undo what the duplication did.
			if (scope BranchFolder(mFunc, mFrequencies, true, false, duplicateSize + 1).Optimize(mLoops, true))
			{
				delete mPostDominators;
				mPostDominators = new .(mFunc);
				if (!usesExtTSPForSize)
				{
					mComputedEdges.Clear();
					BuildAllChains();
				}
			}
		}
		if (usesExtTSP || usesExtTSPForSize)
		{
			if (usesExtTSP && usesExtTSPForSize)
				CodeGenError.Fatal("-enable-ext-tsp-block-placement and -apply-ext-tsp-for-size cannot be used for the same function");
			ApplyExtTSP(usesExtTSPForSize);
			MakeSingleChain();
		}
		OptimizeBranches();
		AlignBlocks();
	}

	void ApplyExtTSP(bool optForSize)
	{
		let blocks = scope List<MachineBasicBlock>();
		let indices = scope Dictionary<MachineBasicBlock, int>();
		for (let block in mFunc.Blocks)
		{
			indices[block] = blocks.Count;
			blocks.Add(block);
		}
		let counts = scope uint64[blocks.Count];
		let sizes = scope uint64[blocks.Count];
		let jumps = scope List<CodeLayout.EdgeCount>();
		let condition = scope List<MachineOperand>();
		for (int i < blocks.Count)
		{
			let block = blocks[i];
			let frequency = mFrequencies[block];
			counts[i] = optForSize ? 1 : frequency.mValue;
			// An instruction counts as four bytes.
			for (let inst in block.Instructions)
			{
				if (!inst.IsDebugInstr && !inst.IsPseudoProbe)
					sizes[i] += 4;
			}
			if (!optForSize)
			{
				for (let successor in block.mSuccessors)
					jumps.Add(.(i, indices[successor], (frequency * GetProbability(block, successor)).mValue));
				continue;
			}
			condition.Clear();
			if (mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition))
				continue;
			let next = block.GetFallThrough();
			let successors = scope List<MachineBasicBlock>(3);
			if ((target != null) && (target != next))
				successors.Add(target);
			if ((otherwise != null) && (otherwise != next))
				successors.Add(otherwise);
			if (next != null)
				successors.Add(next);
			// A single successor is a bit better, since its jump goes away.
			for (let successor in successors)
				jumps.Add(.(i, indices[successor], (successors.Count == 1) ? 110 : 100));
		}
		let original = scope int[blocks.Count];
		for (int i < original.Count)
			original[i] = i;
		let order = scope List<int>();
		CodeLayout.ComputeExtTSP(sizes, counts, jumps, order);
		let isWorse = optForSize && (CodeLayout.GetExtTSPScore(original, sizes, jumps) > CodeLayout.GetExtTSPScore(.(order.Ptr, order.Count), sizes, jumps));

		mFunc.RenumberBlocks();
		DeleteAndNullify!(mPostDominators);
		bool hasChanges = false;
		for (int i < order.Count)
			hasChanges |= order[i] != i;
		if (isWorse || !hasChanges)
			return;
		let fallThroughs = scope MachineBasicBlock[blocks.Count];
		for (int i < blocks.Count)
			fallThroughs[i] = blocks[i].GetFallThrough();
		for (int i = 1; i < order.Count; i++)
			blocks[order[i]].MoveAfter(blocks[order[i - 1]]);
		for (let index in order)
		{
			let block = blocks[index];
			let fallThrough = fallThroughs[index];
			if ((fallThrough != null) && (block.mNext != fallThrough))
				mInstrInfo.InsertBranch(block, fallThrough, null, .(), block.FindBranchDebugLoc());
			if (!mInstrInfo.AnalyzeBranch(block, ?, ?, scope .()))
				block.UpdateTerminator(fallThrough);
		}
	}

	/// All blocks in their order, for what comes after the layout.
	void MakeSingleChain()
	{
		mComputedEdges.Clear();
		ClearAndDeleteItems!(mAllChains);
		delete mChains;
		mChains = new .[mFunc.NumBlockIDs];
		let chain = mAllChains.Add(.. new .());
		for (let block in mFunc.Blocks)
		{
			chain.mBlocks.Add(block);
			mChains[block.mNumber] = chain;
		}
	}

	BlockChain GetChain(MachineBasicBlock block) => mChains[block.mNumber];
	static BranchProbability GetProbability(MachineBasicBlock from, MachineBasicBlock to) => from.GetSuccessorProbability(from.mSuccessors.IndexOf(to));
	BlockFrequency GetFrequency(MachineBasicBlock from, MachineBasicBlock to) => mFrequencies[from] * GetProbability(from, to);
	static bool IsOutside(BlockFilter filter, MachineBasicBlock block) => (filter != null) && !filter.Contains(block);
	bool IsFirst(MachineBasicBlock block) => (GetChain(block) == null) || (block == GetChain(block).First);
	bool IsLast(MachineBasicBlock block) => (GetChain(block) == null) || (block == GetChain(block).Last);

	/// A chain is ready once all its predecessors are placed.
	void AddWork(BlockChain chain) => (chain.First.mIsEHPad ? mEHPadWork : mWork).Add(chain.First);

	/// The block will be in the chain that is being built, so its successors wait for one block less.
	void MarkSuccessors(BlockChain chain, MachineBasicBlock block, MachineBasicBlock loopHeader, BlockFilter filter)
	{
		for (let successor in block.mSuccessors)
		{
			if (IsOutside(filter, successor))
				continue;
			let other = GetChain(successor);
			if ((other == chain) || (successor == loopHeader) || (other.mUnscheduledPredecessors == 0) || (--other.mUnscheduledPredecessors > 0))
				continue;
			AddWork(other);
		}
	}

	void MarkSuccessors(BlockChain chain, MachineBasicBlock loopHeader, BlockFilter filter)
	{
		for (let block in chain.mBlocks)
			MarkSuccessors(chain, block, loopHeader, filter);
	}

	// Choice of a successor

	/// Finds the successors that could follow in the chain. Returns the probability of all of them, and of those that others have already.
	BranchProbability GetViableSuccessors(MachineBasicBlock block, BlockChain chain, BlockFilter filter, List<MachineBasicBlock> successors)
	{
		var sum = BranchProbability.One;
		for (let successor in block.mSuccessors)
		{
			if (successor.mIsEHPad || IsOutside(filter, successor) || (GetChain(successor) == chain))
				sum = sum - GetProbability(block, successor);
			else if (successor == GetChain(successor).First)
				successors.Add(successor);
		}
		return sum;
	}

	static BranchProbability GetAdjusted(BranchProbability probability, BranchProbability sum) =>
		(probability.Numerator >= sum.Numerator) ? .One : .Get(probability.Numerator, sum.Numerator);

	/// Whether both have the same successors, which do not include the first one itself.
	static bool HasSameSuccessors(MachineBasicBlock block, MachineBasicBlock other)
	{
		if ((block.mSuccessors.Count != other.mSuccessors.Count) || other.IsSuccessor(block))
			return false;
		for (let successor in block.mSuccessors)
		{
			if (!other.IsSuccessor(successor))
				return false;
		}
		return true;
	}

	/// Blocks with a single successor are left to the merging of blocks.
	bool ShouldDuplicate(MachineBasicBlock block) => CodeGenTuning.sEnableTailDuplicatePlacement && (block.mSuccessors.Count != 1) && mDuplicator.ShouldDuplicate(TailDuplicator.IsSimple(block), block);

	/// Whether the cost a is higher than b by enough.
	bool IsClearlyMore(BlockFrequency a, BlockFrequency b) => (a - b) / DuplicationPenalty >= mFrequencies.Entry;

	/// Whether it is better to put a copy of successor behind the block than to let the block branch there. other is the probability of the best way that
	/// could fall through instead.
	///
	/// Without the copy the block goes to its other successor (Qout) and the successor follows its best remaining predecessor (Qin). With it, the ways out
	/// of the copy (U and V) are split between both.
	bool IsWorthDuplicating(MachineBasicBlock block, MachineBasicBlock successor, BranchProbability other, BlockChain chain, BlockFilter filter)
	{
		let successors = scope List<MachineBasicBlock>();
		let sum = GetViableSuccessors(successor, chain, filter, successors);
		let frequency = mFrequencies[successor];
		let taken = GetFrequency(block, successor);
		let lost = mFrequencies[block] * other;
		if (successors.IsEmpty)
			return IsClearlyMore(taken, lost);
		MachineBasicBlock postDominator = null;
		var best = BranchProbability.Zero;
		for (let candidate in successors)
		{
			best = Math.Max(best, GetProbability(successor, candidate));
			if (mPostDominators.Dominates(candidate, successor))
			{
				postDominator = candidate;
				break;
			}
		}
		// The best remaining predecessor, and what comes in from the rest.
		var entering = BlockFrequency(0);
		for (let pred in successor.mPredecessors)
		{
			if ((pred != successor) && (pred != block) && (GetChain(pred) != chain) && !IsOutside(filter, pred))
				entering = Math.Max(entering, GetFrequency(pred, successor));
		}
		let rest = frequency - entering;
		let more = Math.Max(entering, rest), less = Math.Min(entering, rest);
		if ((postDominator == null) || !successor.IsSuccessor(postDominator))
		{
			let otherExits = sum - best;
			return IsClearlyMore(taken + frequency * otherExits, lost + less * best + more * otherExits);
		}
		let toPostDominator = GetProbability(successor, postDominator);
		let elsewhere = sum - toPostDominator;
		if ((toPostDominator > sum / 2) &&
			!HasBetterPredecessor(successor, postDominator, GetChain(postDominator), toPostDominator, chain, filter))
			return IsClearlyMore(taken + frequency * elsewhere, lost + more * elsewhere + less * toPostDominator);
		return IsClearlyMore(taken + frequency * toPostDominator, lost + less * sum + more * toPostDominator);
	}

	/// Whether the block and other ones branch to the same two successors.
	bool IsTrellis(MachineBasicBlock block, List<MachineBasicBlock> viable, BlockChain chain, BlockFilter filter)
	{
		if ((block.mSuccessors.Count != 2) || (viable.Count != 2))
			return false;
		for (let successor in viable)
		{
			if (successor.mPredecessors.Count > cPredecessorLimit)
				return false;
			int count = 0;
			for (let pred in successor.mPredecessors)
			{
				// One successor may lead to the other one, but nowhere else.
				if (block.IsSuccessor(pred))
				{
					for (let next in pred.mSuccessors)
					{
						if (!block.IsSuccessor(next))
							return false;
					}
					continue;
				}
				let predChain = GetChain(pred);
				if ((pred == block) || IsOutside(filter, pred) || (predChain == chain) || (predChain == GetChain(successor)))
					continue;
				count++;
				if (!HasSameSuccessors(pred, block))
					return false;
			}
			if (count < 1)
				return false;
		}
		return true;
	}

	/// The best way out of a trellis, or none if another predecessor should get both edges.
	Choice ChooseInTrellis(MachineBasicBlock block, List<MachineBasicBlock> viable, BlockChain chain, BlockFilter filter)
	{
		let edges = scope List<WeightedEdge>[2](scope .(), scope .());
		for (int i < 2)
		{
			let successor = viable[i];
			for (let pred in successor.mPredecessors)
			{
				if (pred != block)
				{
					let predChain = GetChain(pred);
					if (IsOutside(filter, pred) || (predChain == chain) || (predChain == GetChain(successor)))
						continue;
				}
				edges[i].Add(.() { mWeight = GetFrequency(pred, successor), mSource = pred, mDest = successor });
			}
			StableSort.Sort(edges[i], scope (a, b) => b.mWeight <=> a.mWeight);
		}
		// The two best edges must not leave the same block.
		var bestA = edges[0][0], bestB = edges[1][0];
		if (bestA.mSource == bestB.mSource)
		{
			if (bestA.mWeight + edges[1][1].mWeight < bestB.mWeight + edges[0][1].mWeight)
				bestA = edges[0][1];
			else
				bestB = edges[1][1];
		}
		if (bestB.mSource == block)
			Swap!(bestA, bestB);
		if (bestA.mSource != block)
			return .();
		// One successor leads to the other one, which may be better copied.
		if ((bestA.mDest == bestB.mSource) && ShouldDuplicate(bestB.mDest) && CanDuplicateIntoUnplaced(block, bestB.mDest, chain, filter) &&
			IsWorthDuplicating(block, bestB.mDest, GetProbability(block, bestA.mDest), chain, filter))
			return .() { mBlock = bestB.mDest, mShouldDuplicate = true };
		mComputedEdges[bestB.mSource] = .() { mBlock = bestB.mDest };
		return .() { mBlock = bestA.mDest };
	}

	/// Whether a successor can be copied into enough of its other predecessors.
	bool CanDuplicateIntoUnplaced(MachineBasicBlock block, MachineBasicBlock successor, BlockChain chain, BlockFilter filter)
	{
		if (!ShouldDuplicate(successor))
			return false;
		bool canAll = true;
		int count = 0;
		for (let pred in successor.mPredecessors)
		{
			if ((pred == block) || IsOutside(filter, pred) || ((GetChain(pred) == chain) && !successor.mSuccessors.IsEmpty))
				continue;
			if (mDuplicator.CanDuplicate(successor, pred))
				count++;
			// In a trellis the successor can follow the other predecessor.
			else if ((block.mSuccessors.Count <= 1) || !HasSameSuccessors(pred, block))
				canAll = false;
		}
		if (count == 0)
			return false;
		// With a profile the costs are compared later. A block that returns can be copied anywhere.
		if (mHasProfile || successor.mSuccessors.IsEmpty)
			return true;
		// Each copy, the one behind the block included, should be able to fall through.
		return canAll && (count + 1 <= successor.mSuccessors.Count);
	}

	/// Finds triangles that follow each other, where a block may skip its other successor, and chooses the edges between the joining blocks, as the
	/// comparisons of a single one do not see what the copies are good for.
	void FindTriangleChains()
	{
		/// By the last block.
		let chains = scope Dictionary<MachineBasicBlock, List<MachineBasicBlock>>();
		defer { for (let chain in chains.Values) delete chain; }
		for (let block in mFunc.Blocks)
		{
			if (block.mSuccessors.Count != 2)
				continue;
			MachineBasicBlock join = null;
			for (let successor in block.mSuccessors)
			{
				if (mPostDominators.Dominates(successor, block))
				{
					join = successor;
					break;
				}
			}
			if ((join == null) || (GetProbability(block, join) < .Get(50, 100)) || !ShouldDuplicate(join))
				continue;
			bool canDuplicate = true;
			for (let pred in join.mPredecessors)
			{
				if ((pred != block) && !mDuplicator.CanDuplicate(join, pred))
				{
					canDuplicate = false;
					break;
				}
			}
			if (!canDuplicate)
				continue;
			List<MachineBasicBlock> chain;
			if (chains.TryGetValue(block, let found))
			{
				chain = found;
				chains.Remove(block);
			}
			else
				chain = new .() { block };
			chain.Add(join);
			if (!chains.TryAdd(join, chain))
				delete chain;
		}
		for (let chain in chains.Values)
		{
			if (chain.Count <= cTriangleChainCount)
				continue;
			for (int i < chain.Count - 1)
				mComputedEdges.TryAdd(chain[i], .() { mBlock = chain[i + 1], mShouldDuplicate = true });
		}
	}

	/// How likely an edge must be to break the order of the control flow graph.
	BranchProbability GetLayoutThreshold(MachineBasicBlock block)
	{
		if (!mHasProfile)
			return LikelyProbability;
		if ((block.mSuccessors.Count == 2) &&
			(block.mSuccessors[0].IsSuccessor(block.mSuccessors[1]) || block.mSuccessors[1].IsSuccessor(block.mSuccessors[0])))
			return .Get(2 * 51, 150);
		return .Get(51, 100);
	}

	/// Whether another predecessor should rather be in front of the successor.
	bool HasBetterPredecessor(MachineBasicBlock block, MachineBasicBlock successor, BlockChain successorChain, BranchProbability probability,
		BlockChain chain, BlockFilter filter)
	{
		if ((successorChain.mUnscheduledPredecessors == 0) || (successor.mPredecessors.Count > cPredecessorLimit))
			return false;
		let threshold = GetLayoutThreshold(block);
		let candidate = mFrequencies[block] * probability;
		for (let pred in successor.mPredecessors)
		{
			let predChain = GetChain(pred);
			if ((pred == successor) || (predChain == successorChain) || IsOutside(filter, pred) || (predChain == chain) || (pred != predChain.Last) ||
				(pred == block))
				continue;
			if (GetFrequency(pred, successor) * threshold >= candidate * (BranchProbability.One - threshold))
				return true;
		}
		return false;
	}

	Choice ChooseSuccessor(MachineBasicBlock block, BlockChain chain, BlockFilter filter)
	{
		let successors = scope List<MachineBasicBlock>();
		let sum = GetViableSuccessors(block, chain, filter, successors);
		if (mComputedEdges.TryGetValue(block, let choice))
		{
			mComputedEdges.Remove(block);
			// It may be impossible by now.
			if (block.IsSuccessor(choice.mBlock) && !IsOutside(filter, choice.mBlock) && (GetChain(choice.mBlock) != chain) &&
				(choice.mBlock == GetChain(choice.mBlock).First))
				return choice;
		}
		if (IsTrellis(block, successors, chain, filter))
			return ChooseInTrellis(block, successors, chain, filter);

		Choice best = .();
		var bestProbability = BranchProbability.Zero;
		// Successors that others should be in front of, but that can be copied.
		let copied = scope List<(BranchProbability mProbability, MachineBasicBlock mBlock)>();
		for (let successor in successors)
		{
			let real = GetProbability(block, successor);
			let probability = GetAdjusted(real, sum);
			if (HasBetterPredecessor(block, successor, GetChain(successor), real, chain, filter))
			{
				if (ShouldDuplicate(successor))
					copied.Add((probability, successor));
				continue;
			}
			if ((best.mBlock != null) && (bestProbability >= probability))
				continue;
			best.mBlock = successor;
			bestProbability = probability;
		}
		StableSort.Sort(copied, scope (a, b) => b.mProbability <=> a.mProbability);
		for (let (probability, successor) in copied)
		{
			if (probability < bestProbability)
				break;
			if (CanDuplicateIntoUnplaced(block, successor, chain, filter) && IsWorthDuplicating(block, successor, bestProbability, chain, filter))
				return .() { mBlock = successor, mShouldDuplicate = true };
		}
		return best;
	}

	/// The most frequent block of those that are ready, or the least frequent landing pad.
	MachineBasicBlock ChooseReady(BlockChain chain, List<MachineBasicBlock> work)
	{
		work.RemoveAll(scope (block) => GetChain(block) == chain);
		MachineBasicBlock best = null;
		var bestFrequency = BlockFrequency(0);
		for (let block in work)
		{
			let frequency = mFrequencies[block];
			if ((best != null) && (block.mIsEHPad != (bestFrequency >= frequency)))
				continue;
			best = block;
			bestFrequency = frequency;
		}
		return best;
	}

	/// The first block in the order of the source that is not in the chain yet, or rather the start of its chain.
	MachineBasicBlock GetFirstUnplaced(BlockChain chain, ref MachineBasicBlock next, BlockFilter filter)
	{
		if (filter != null)
		{
			for (; filter.mNextUnplaced < filter.mBlocks.Count; filter.mNextUnplaced++)
			{
				let other = GetChain(filter.mBlocks[filter.mNextUnplaced]);
				if (other != chain)
					return other.First;
			}
			return null;
		}
		for (var block = next; block != null; block = block.mNext)
		{
			if (GetChain(block) != chain)
			{
				next = block;
				return GetChain(block).First;
			}
		}
		return null;
	}

	/// Counts the predecessors that the chain of the block has to wait for.
	void CountPredecessors(MachineBasicBlock block, HashSet<BlockChain> counted, BlockFilter filter)
	{
		let chain = GetChain(block);
		if (!counted.Add(chain))
			return;
		for (let member in chain.mBlocks)
		{
			for (let pred in member.mPredecessors)
			{
				if (!IsOutside(filter, pred) && (GetChain(pred) != chain))
					chain.mUnscheduledPredecessors++;
			}
		}
		if (chain.mUnscheduledPredecessors == 0)
			AddWork(chain);
	}

	/// Appends chains to the one that starts with head until there are none left.
	void BuildChain(MachineBasicBlock head, BlockChain chain, BlockFilter filter)
	{
		var nextUnplaced = mFunc.FirstBlock;
		MarkSuccessors(chain, head, filter);
		var block = chain.Last;
		while (true)
		{
			var (best, shouldDuplicate) = ToTuple(ChooseSuccessor(block, chain, filter));
			shouldDuplicate |= (best != null) && CanDuplicateIntoUnplaced(block, best, chain, filter);
			best = best ?? ChooseReady(chain, mWork) ?? ChooseReady(chain, mEHPadWork) ?? GetFirstUnplaced(chain, ref nextUnplaced, filter);
			if (best == null)
				break;
			if (shouldDuplicate)
			{
				DuplicateRepeatedly(best, ref block, head, chain, filter, ref nextUnplaced);
				// If it was copied into this block, there are new successors to choose from.
				if (!block.IsSuccessor(best))
					continue;
			}
			let next = GetChain(best);
			next.mUnscheduledPredecessors = 0;
			MarkSuccessors(next, head, filter);
			for (let member in next.mBlocks)
			{
				chain.mBlocks.Add(member);
				mChains[member.mNumber] = chain;
			}
			block = chain.Last;
		}
	}

	static (MachineBasicBlock, bool) ToTuple(Choice choice) => (choice.mBlock, choice.mShouldDuplicate);

	// Loops

	/// Whether it helps to put a block of the loop in front of the old top. It does not if its only predecessor could also go to the top.
	static bool CanMoveToTop(MachineBasicBlock block, MachineBasicBlock oldTop)
	{
		if (block.mPredecessors.Count != 1)
			return true;
		let pred = block.mPredecessors[0];
		if (pred.mSuccessors.Count != 2)
			return true;
		return ((pred.mSuccessors[0] == block) ? pred.mSuccessors[1] : pred.mSuccessors[0]) != oldTop;
	}

	/// How often a block outside of the loop could fall through into its top.
	BlockFrequency GetTopFallThrough(MachineBasicBlock top, BlockFilter loop)
	{
		var highest = BlockFrequency(0);
		for (let pred in top.mPredecessors)
		{
			if (loop.Contains(pred) || !IsLast(pred))
				continue;
			let probability = GetProbability(pred, top);
			bool isBest = true;
			for (let successor in pred.mSuccessors)
			{
				if (!loop.Contains(successor) && (GetProbability(pred, successor) > probability) && IsFirst(successor))
				{
					isBest = false;
					break;
				}
			}
			if (isBest)
				highest = Math.Max(highest, GetFrequency(pred, top));
		}
		return highest;
	}

	/// What is won if a block of the loop falls through into the old top, instead of being at the bottom.
	BlockFrequency GetGains(MachineBasicBlock newTop, MachineBasicBlock oldTop, MachineBasicBlock exit, BlockFilter loop)
	{
		let toTop = GetTopFallThrough(oldTop, loop);
		let toExit = (exit != null) ? GetFrequency(newTop, exit) : BlockFrequency(0);
		let backEdge = GetFrequency(newTop, oldTop);
		// The predecessor that no longer falls through, and its next best successor.
		MachineBasicBlock bestPred = null;
		var fromPred = BlockFrequency(0);
		for (let pred in newTop.mPredecessors)
		{
			if (!loop.Contains(pred) || !IsLast(pred))
				continue;
			let frequency = GetFrequency(pred, newTop);
			if (frequency > fromPred)
			{
				fromPred = frequency;
				bestPred = pred;
			}
		}
		var added = BlockFrequency(0);
		if (bestPred != null)
		{
			for (let successor in bestPred.mSuccessors)
			{
				if ((successor == newTop) || (successor == bestPred) || !loop.Contains(successor) || mComputedEdges.ContainsKey(successor) ||
					!IsFirst(successor) || (GetChain(successor) == GetChain(bestPred)))
					continue;
				added = Math.Max(added, GetFrequency(bestPred, successor));
			}
			// It would not have fallen through anyway.
			if (added > GetFrequency(bestPred, newTop))
				added = fromPred = BlockFrequency(0);
		}
		return (backEdge + added) - (toTop + toExit + fromPred);
	}

	MachineBasicBlock FindBetterTop(MachineBasicBlock oldTop, MachineLoop source, BlockFilter loop)
	{
		let chain = GetChain(oldTop);
		if (!loop.Contains(chain.First) || (oldTop != chain.First))
			return oldTop;
		var bestGains = BlockFrequency(0);
		MachineBasicBlock best = null;
		for (let pred in oldTop.mPredecessors)
		{
			if (!loop.Contains(pred) || (pred == source.Header) || (pred.mSuccessors.Count > 2))
				continue;
			MachineBasicBlock other = null;
			if (pred.mSuccessors.Count == 2)
				other = (pred.mSuccessors[0] == oldTop) ? pred.mSuccessors[1] : pred.mSuccessors[0];
			if (!CanMoveToTop(pred, oldTop))
				continue;
			let gains = GetGains(pred, oldTop, other, loop);
			if ((gains.mValue > 0) && ((gains > bestGains) || ((gains.mValue == bestGains.mValue) && pred.IsLayoutSuccessor(oldTop))))
			{
				best = pred;
				bestGains = gains;
			}
		}
		if (best == null)
			return oldTop;
		// Blocks that lead only there can come along.
		while ((best.mPredecessors.Count == 1) && (best.mPredecessors[0].mSuccessors.Count == 1) && (best.mPredecessors[0] != source.Header))
			best = best.mPredecessors[0];
		return best;
	}

	/// The block that should be the first one of the loop.
	MachineBasicBlock FindTop(MachineLoop source, BlockFilter loop)
	{
		var top = source.Header;
		// Another top needs one more branch.
		if (top.ShouldOptimizeForSize(mFrequencies))
			return top;
		while (true)
		{
			let better = FindBetterTop(top, source, loop);
			if (better == top)
				return top;
			mComputedEdges[better] = .() { mBlock = top };
			top = better;
		}
	}

	/// The block with the most frequent way out of the loop, which should be the last one.
	MachineBasicBlock FindExit(MachineLoop source, BlockFilter loop, out BlockFrequency frequency)
	{
		frequency = .(0);
		if (!loop.Contains(GetChain(source.Header).First))
			return null;
		var bestFrequency = BlockFrequency(0);
		int bestDepth = 0;
		MachineBasicBlock exiting = null;
		let toOuterLoop = scope HashSet<MachineBasicBlock>();
		for (let block in source.mBlocks)
		{
			let chain = GetChain(block);
			if (block != chain.Last)
				continue;
			let oldExiting = exiting;
			let oldFrequency = bestFrequency;
			bool hasLoopSuccessor = false;
			for (let successor in block.mSuccessors)
			{
				if (successor.mIsEHPad || (successor == block) || (GetChain(successor) == chain))
					continue;
				if (loop.Contains(successor))
				{
					hasLoopSuccessor = true;
					continue;
				}
				int depth = 0;
				if (let outer = mLoops.GetLoop(successor))
				{
					depth = outer.Depth;
					if (outer.Contains(source))
						toOuterLoop.Add(block);
				}
				let exitFrequency = GetFrequency(block, successor);
				if ((exiting == null) || (depth > bestDepth) || (exitFrequency > bestFrequency) ||
					(block.IsLayoutSuccessor(successor) && (exitFrequency >= bestFrequency * BranchProbability.Get(100 - CodeGenTuning.sExitBlockBias, 100))))
				{
					bestFrequency = exitFrequency;
					exiting = block;
				}
			}
			// Without another way to go on, a rotation wins nothing.
			if (!hasLoopSuccessor)
			{
				exiting = oldExiting;
				bestFrequency = oldFrequency;
			}
		}
		// If there are ways to an outer loop, only they should fall through.
		if ((exiting == null) || (source.mBlocks.Count == 1) || (!toOuterLoop.IsEmpty && !toOuterLoop.Contains(exiting)))
			return null;
		frequency = bestFrequency;
		return exiting;
	}

	bool HasTopFallThrough(MachineBasicBlock top, BlockFilter loop)
	{
		for (let pred in top.mPredecessors)
		{
			if (loop.Contains(pred) || !IsLast(pred))
				continue;
			let probability = GetProbability(pred, top);
			bool isBest = true;
			for (let successor in pred.mSuccessors)
			{
				if (IsFirst(successor) && (GetProbability(pred, successor) > probability))
				{
					isBest = false;
					break;
				}
			}
			if (isBest)
				return true;
		}
		return false;
	}

	/// Puts the exiting block at the end of the loop unless that costs more than it wins.
	void Rotate(BlockChain chain, MachineBasicBlock exiting, BlockFrequency exitFrequency, BlockFilter loop)
	{
		if (exiting == null)
			return;
		let top = chain.First, bottom = chain.Last;
		if ((bottom == exiting) || (top == mFunc.FirstBlock))
			return;
		let hasFallThrough = HasTopFallThrough(top, loop);
		if (hasFallThrough)
		{
			// The bottom is an exit already.
			for (let successor in bottom.mSuccessors)
			{
				if (!loop.Contains(successor) && IsFirst(successor))
					return;
			}
			if (GetTopFallThrough(top, loop) >= exitFrequency)
				return;
		}
		let index = chain.mBlocks.IndexOf(exiting);
		if (index < 0)
			return;
		// The rotation would break one way that falls through without creating another one.
		if (hasFallThrough && exiting.IsSuccessor(chain.mBlocks[index + 1]) && !bottom.IsSuccessor(top))
			return;
		RotateTo(chain, index + 1);
	}

	static void RotateTo(BlockChain chain, int index)
	{
		let moved = scope List<MachineBasicBlock>();
		moved.AddRange(chain.mBlocks.GetRange(0, index));
		chain.mBlocks.RemoveRange(0, index);
		chain.mBlocks.AddRange(moved);
	}

	static BlockFrequency ScaleUp(BlockFrequency frequency, uint32 scale) => (scale == 0) ? .(0) : frequency / BranchProbability.Get(1, scale);

	/// Puts the block at the top that makes the jumps the cheapest.
	void RotateByCost(BlockChain chain, BlockFilter loop)
	{
		let first = chain.First;
		// The entry has to stay the first block.
		if (first == mFunc.FirstBlock)
			return;
		let misfetch = CodeGenTuning.sMisfetchCost, jump = CodeGenTuning.sJumpCost;
		// What it costs if the first block does not follow what comes before the loop.
		var headerCost = BlockFrequency(0);
		for (let pred in first.mPredecessors)
		{
			if (loop.Contains(pred) || !IsLast(pred))
				continue;
			let frequency = GetFrequency(pred, first);
			var cost = ScaleUp(frequency, misfetch);
			if (pred.mSuccessors.Count == 1)
				cost = cost + ScaleUp(frequency, jump);
			if (cost > headerCost)
				headerCost = cost;
		}
		// The most frequent way out of each block.
		let exits = scope List<(MachineBasicBlock mBlock, BlockFrequency mFrequency)>();
		for (let block in chain.mBlocks)
		{
			var largest = BranchProbability.Zero;
			for (let successor in block.mSuccessors)
			{
				if (!loop.Contains(successor) && IsFirst(successor) && (GetProbability(block, successor) > largest))
					largest = GetProbability(block, successor);
			}
			if (largest > .Zero)
				exits.Add((block, mFrequencies[block] * largest));
		}

		var bestCost = BlockFrequency.Max;
		int best = -1;
		for (int i < chain.mBlocks.Count)
		{
			let top = chain.mBlocks[i], bottom = chain.mBlocks[(i == 0) ? chain.mBlocks.Count - 1 : i - 1];
			var cost = (i == 0) ? BlockFrequency(0) : headerCost;
			for (let exit in exits)
			{
				if (exit.mBlock != bottom)
					cost = cost + exit.mFrequency;
			}
			// The way from the bottom to the top needs a jump, and maybe another one behind it.
			if (bottom.IsSuccessor(top))
			{
				let frequency = mFrequencies[bottom];
				if (bottom.mSuccessors.Count == 1)
					cost = cost + ScaleUp(frequency, misfetch + jump);
				else if (bottom.mSuccessors.Count == 2)
				{
					let probability = GetProbability(bottom, top);
					let toTop = frequency * probability;
					let colder = (probability > BranchProbability.Get(1, 2)) ? frequency * probability.Complement : toTop;
					cost = cost + (ScaleUp(toTop, misfetch) + ScaleUp(colder, jump));
				}
			}
			if (cost < bestCost)
			{
				bestCost = cost;
				best = i;
			}
		}
		if (best > 0)
			RotateTo(chain, best);
	}

	/// The blocks of the loop. With a profile those are left out that hardly ever run.
	void CollectBlocks(MachineLoop loop, BlockFilter filter)
	{
		if (mHasProfile)
		{
			var frequency = BlockFrequency(0);
			for (let pred in loop.Header.mPredecessors)
			{
				if (!loop.Contains(pred))
					frequency = frequency + GetFrequency(pred, loop.Header);
			}
			for (let block in loop.mBlocks)
			{
				let own = mFrequencies[block].mValue;
				if (filter.Contains(block) || (own == 0) || (frequency.mValue / own > cLoopToColdBlockRatio))
					continue;
				for (let member in GetChain(block).mBlocks)
					filter.Add(member);
			}
		}
		else
		{
			for (let block in loop.mBlocks)
				filter.Add(block);
		}
		filter.mBlocks.Sort(scope (a, b) => a.mNumber <=> b.mNumber);
	}

	void BuildLoopChains(MachineLoop loop)
	{
		for (let inner in loop.mSubLoops)
			BuildLoopChains((MachineLoop)inner);
		let filter = scope BlockFilter(mFunc);
		CollectBlocks(loop, filter);
		let top = FindTop(loop, filter);
		mPreferredExit = null;
		var exitFrequency = BlockFrequency(0);
		let comparesCosts = CodeGenTuning.sForcePreciseRotationCost || (CodeGenTuning.sPreciseRotationCost && mHasProfile);
		if (!comparesCosts && (top == loop.Header))
			mPreferredExit = FindExit(loop, filter, out exitFrequency);
		let chain = GetChain(top);
		let counted = scope HashSet<BlockChain>();
		counted.Add(chain);
		for (let block in filter.mBlocks)
			CountPredecessors(block, counted, filter);
		BuildChain(top, chain, filter);
		if (comparesCosts)
			RotateByCost(chain, filter);
		else
			Rotate(chain, mPreferredExit, exitFrequency, filter);
		mWork.Clear();
		mEHPadWork.Clear();
	}

	// The whole function

	void BuildAllChains()
	{
		ClearAndDeleteItems!(mAllChains);
		delete mChains;
		mChains = new .[mFunc.NumBlockIDs];
		let condition = scope List<MachineOperand>();
		for (var block = mFunc.FirstBlock; block != null; block = block.mNext)
		{
			let chain = mAllChains.Add(.. new .());
			chain.mBlocks.Add(block);
			mChains[block.mNumber] = chain;
			// If nothing is known about the branches, the next block has to stay there.
			while (true)
			{
				condition.Clear();
				if (!mInstrInfo.AnalyzeBranch(block, ?, ?, condition) || !block.CanFallThrough)
					break;
				block = block.mNext;
				chain.mBlocks.Add(block);
				mChains[block.mNumber] = chain;
			}
		}
		mPreferredExit = null;
		for (let loop in mLoops.mTopLevel)
			BuildLoopChains(loop);
		let counted = scope HashSet<BlockChain>();
		for (let block in mFunc.Blocks)
			CountPredecessors(block, counted, null);
		let chain = GetChain(mFunc.FirstBlock);
		BuildChain(mFunc.FirstBlock, chain, null);

		// The order of the blocks follows the chain.
		let oldNext = scope MachineBasicBlock[mFunc.NumBlockIDs];
		for (let block in mFunc.Blocks)
			oldNext[block.mNumber] = block.mNext;
		var place = mFunc.FirstBlock;
		for (let block in chain.mBlocks)
		{
			if (place != block)
				block.MoveBefore(place);
			else
				place = place.mNext;
			if (block != chain.First)
				UpdateTerminator(block.mPrev, oldNext);
		}
		UpdateTerminator(mFunc.LastBlock, oldNext);
		mWork.Clear();
		mEHPadWork.Clear();
	}

	void UpdateTerminator(MachineBasicBlock block, MachineBasicBlock[] oldNext)
	{
		if (!mInstrInfo.AnalyzeBranch(block, ?, ?, scope .()))
			block.UpdateTerminator(oldNext[block.mNumber]);
	}

	/// If a block ends with two branches, the first one should be the likely one.
	void OptimizeBranches()
	{
		let condition = scope List<MachineOperand>();
		for (let block in GetChain(mFunc.FirstBlock).mBlocks)
		{
			condition.Clear();
			if (mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition, true) || (target == null) || (otherwise == null) || condition.IsEmpty ||
				block.ShouldOptimizeForSize(mFrequencies) || (GetProbability(block, target) >= GetProbability(block, otherwise)) ||
				mInstrInfo.ReverseBranchCondition(condition))
				continue;
			let location = block.FindBranchDebugLoc();
			mInstrInfo.RemoveBranch(block);
			mInstrInfo.InsertBranch(block, otherwise, target, condition, location);
		}
	}

	/// The alignment that metadata asks for.
	static uint64 GetWantedAlign(MachineLoop loop)
	{
		let id = loop.LoopID;
		uint64 align = 1;
		for (int i = 1; i < (id?.mOperands.Count ?? 0); i++)
		{
			let option = id.mOperands[i] as MDNode;
			if ((option != null) && !option.mOperands.IsEmpty && ((option.mOperands[0] as MDString)?.mString == "llvm.loop.align"))
				align = ((ConstantInt)((ValueAsMetadata)option.mOperands[1]).Value).mValue.ZExtValue;
		}
		return align;
	}

	void AlignBlocks()
	{
		if (CodeGenTuning.sAlignAllBlocks != 0)
		{
			for (let block in mFunc.Blocks)
				block.mAlign = 1UL << CodeGenTuning.sAlignAllBlocks;
			return;
		}
		if (mFunc.mSource.HasOptSize)
			return;
		let cold = BranchProbability.Get(1, 5);
		let coldEntry = mFrequencies[mFunc.FirstBlock] * cold;
		let chain = GetChain(mFunc.FirstBlock);
		for (int i = 1; i < chain.mBlocks.Count; i++)
		{
			let block = chain.mBlocks[i];
			let loop = mLoops.GetLoop(block);
			if (loop == null)
				continue;
			let align = Math.Max(mFunc.mSubtarget.GetPrefLoopAlign(loop), GetWantedAlign(loop));
			let frequency = mFrequencies[block];
			// Not worth it for blocks that hardly ever run, in the function or in the loop.
			if ((align == 1) || (frequency < coldEntry) || (frequency < mFrequencies[loop.Header] * cold) || block.ShouldOptimizeForSize(mFrequencies))
				continue;
			// The padding is executed if the previous block falls through.
			let previous = block.mPrev;
			if (!previous.IsSuccessor(block) || !(GetFrequency(previous, block) > frequency * cold))
			{
				block.mAlign = align;
				block.mMaxBytesForAlignment = 0;
			}
		}
	}

	// Duplication

	/// Copies the block into its predecessors, last above all, and does the same with the end of the chain as long as that is possible. last is the end of
	/// the chain afterwards.
	void DuplicateRepeatedly(MachineBasicBlock block, ref MachineBasicBlock last, MachineBasicBlock loopHeader, BlockChain chain, BlockFilter filter,
		ref MachineBasicBlock nextUnplaced)
	{
		if (!TryDuplicate(block, last, chain, filter, ref nextUnplaced, var isInLast))
			return;
		let wasInLast = isInLast;
		// The copy may have made the end of the chain a candidate itself.
		while (isInLast && (chain.mBlocks.Count > 1))
		{
			if (!TryDuplicate(chain.Last, chain.mBlocks[chain.mBlocks.Count - 2], chain, filter, ref nextUnplaced, out isInLast))
				break;
		}
		last = chain.Last;
		if (wasInLast)
			MarkSuccessors(chain, last, loopHeader, filter);
	}

	/// Copies a block into its predecessors. Returns whether it is gone, and in isInLast whether the last block has a copy.
	bool TryDuplicate(MachineBasicBlock block, MachineBasicBlock last, BlockChain chain, BlockFilter filter, ref MachineBasicBlock nextUnplaced,
		out bool isInLast)
	{
		isInLast = false;
		if (!ShouldDuplicate(block))
			return false;
		let candidates = scope List<MachineBasicBlock>();
		bool hasCandidates = false;
		if (mHasProfile)
		{
			FindCandidates(candidates, block, filter);
			if (candidates.IsEmpty)
				return false;
			hasCandidates = candidates.Count < block.mPredecessors.Count;
		}
		bool isRemoved = false;
		var next = nextUnplaced;
		let duplicated = scope List<MachineBasicBlock>();
		mDuplicator.DuplicateAndUpdate(TailDuplicator.IsSimple(block), block, last, duplicated, scope [&](removed) =>
			{
				isRemoved = true;
				if (let own = GetChain(removed))
				{
					own.mBlocks.Remove(removed);
					mChains[removed.mNumber] = null;
				}
				if (next == removed)
					next = next.mNext;
				(removed.mIsEHPad ? mEHPadWork : mWork).Remove(removed);
				filter?.Remove(removed);
				mLoops.RemoveBlock(removed);
				if (mPreferredExit == removed)
					mPreferredExit = null;
			}, hasCandidates ? candidates : null);
		nextUnplaced = next;

		for (let pred in duplicated)
		{
			let predChain = GetChain(pred);
			if (pred == last)
				isInLast = true;
			if ((pred == last) || IsOutside(filter, pred) || (predChain == chain))
				continue;
			for (let successor in pred.mSuccessors)
			{
				if (IsOutside(filter, successor))
					continue;
				let other = GetChain(successor);
				if ((other != chain) && (other != predChain))
					other.mUnscheduledPredecessors++;
			}
		}
		return isRemoved;
	}

	BlockFrequency GetCountOrFrequency(MachineBasicBlock block) =>
		mUsesCounts ? BlockFrequency(mFrequencies.GetProfileCount(block).GetValueOrDefault()) : mFrequencies[block];

	/// What has to be won to copy the block.
	BlockFrequency GetThreshold(MachineBasicBlock block)
	{
		uint64 count = 0;
		for (let inst in block.Instructions)
		{
			if (!inst.IsPHI && !inst.IsMetaInstruction)
				count++;
		}
		return .(mDuplicationThreshold.mValue * count);
	}

	/// Whether the block is clearly the best one to follow the predecessor.
	bool IsBestSuccessor(MachineBasicBlock block, MachineBasicBlock pred, BlockFilter filter)
	{
		if ((block == pred) || IsOutside(filter, pred) || !IsLast(pred))
			return false;
		var best = BranchProbability.Zero;
		for (let successor in pred.mSuccessors)
		{
			if ((successor != block) && !IsOutside(filter, successor) && IsFirst(successor))
				best = Math.Max(best, GetProbability(pred, successor));
		}
		let probability = GetProbability(pred, block);
		return (probability > best) && (GetCountOrFrequency(pred) * (probability - best) > GetThreshold(block));
	}

	/// Finds the predecessors for which a copy is worth it according to the profile.
	void FindCandidates(List<MachineBasicBlock> candidates, MachineBasicBlock block, BlockFilter filter)
	{
		let threshold = GetThreshold(block);
		let preds = scope List<MachineBasicBlock>();
		preds.AddRange(block.mPredecessors);
		StableSort.Sort(preds, scope (a, b) => mFrequencies[b] <=> mFrequencies[a]);
		let successors = scope List<MachineBasicBlock>();
		successors.AddRange(block.mSuccessors);
		StableSort.Sort(successors, scope (a, b) => GetProbability(block, b) <=> GetProbability(block, a));
		// The probability of all but the best successor.
		let others = successors.IsEmpty ? BranchProbability.Zero : BranchProbability.One - GetProbability(block, successors[0]);
		// The best predecessor should fall through to the best successor, and so on.
		int index = 0;
		MachineBasicBlock fallThrough = null;
		for (let pred in preds)
		{
			let frequency = GetCountOrFrequency(pred);
			if (!mDuplicator.CanDuplicate(block, pred))
			{
				if ((fallThrough == null) && IsBestSuccessor(block, pred, filter))
				{
					fallThrough = pred;
					index++;
				}
				continue;
			}
			let oldCost = frequency + frequency * others;
			var newCost = successors.IsEmpty ? BlockFrequency(0) : frequency;
			if (index < successors.Count)
				newCost = newCost - frequency * GetProbability(block, successors[index]);
			if (oldCost - newCost > threshold)
			{
				candidates.Add(pred);
				index++;
			}
		}
		// The original should follow the best predecessor.
		if ((fallThrough == null) && (candidates.Count < preds.Count) && !candidates.IsEmpty)
		{
			candidates[0] = candidates.Back;
			candidates.PopBack();
		}
	}
}
