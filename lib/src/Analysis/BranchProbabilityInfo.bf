// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/BranchProbabilityInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Analysis;

/// Cycles with several entries, which LoopInfo does not know. Each strongly connected component of more than one block has a number.
class CyclicComponents
{
	enum Kind
	{
		case Inner = 0;
		case Header = 1;
		case Exiting = 2;
	}

	public readonly Dictionary<BasicBlock, int> mNumbers = new .() ~ delete _;
	/// The blocks at the borders, by component.
	readonly List<List<(BasicBlock block, Kind kind)>> mBorders = new .() ~ DeleteContainerAndItems!(_);
	readonly HashSet<BasicBlock> mHeaders = new .() ~ delete _;

	/// Tarjan's algorithm.
	public this(IRFunction func)
	{
		let indexes = scope Dictionary<BasicBlock, int>();
		let component = scope List<BasicBlock>();
		let open = scope List<BasicBlock>();
		let visits = scope List<(BasicBlock block, List<BasicBlock> successors, int next, int lowest)>();

		void Visit(BasicBlock block)
		{
			let index = indexes.Count + 1;
			indexes[block] = index;
			open.Add(block);
			visits.Add((block, block.GetSuccessors(.. new .()), 0, index));
		}

		Visit(func.mFirst);
		while (!visits.IsEmpty)
		{
			let current = &visits.Back;
			if (current.next < current.successors.Count)
			{
				let successor = current.successors[current.next++];
				if (indexes.TryGetValue(successor, let index))
					current.lowest = Math.Min(current.lowest, index);
				else
					Visit(successor);
				continue;
			}
			let block = current.block;
			let lowest = current.lowest;
			delete current.successors;
			visits.PopBack();
			if (!visits.IsEmpty)
				visits.Back.lowest = Math.Min(visits.Back.lowest, lowest);
			if (lowest != indexes[block])
				continue;
			component.Clear();
			repeat
			{
				component.Add(open.PopBack());
				indexes[component.Back] = int.MaxValue;
			}
			while (component.Back != block);
			if (component.Count > 1)
				AddComponent(component);
		}
	}

	void AddComponent(List<BasicBlock> component)
	{
		let number = mBorders.Count;
		let borders = mBorders.Add(.. new .());
		let neighbors = scope List<BasicBlock>();
		bool HasOther()
		{
			for (let block in neighbors)
			{
				if (GetNumber(block) != number)
					return true;
			}
			return false;
		}
		for (let block in component)
		{
			// Like upstream, this counts blocks of the component that come later as being outside.
			mNumbers[block] = number;
			Kind kind = .Inner;
			block.GetPredecessors(neighbors);
			if (HasOther())
			{
				kind |= .Header;
				mHeaders.Add(block);
			}
			neighbors.Clear();
			block.GetSuccessors(neighbors);
			if (HasOther())
				kind |= .Exiting;
			neighbors.Clear();
			if (kind != .Inner)
				borders.Add((block, kind));
		}
	}

	/// -1 without a component.
	public int GetNumber(BasicBlock block) => mNumbers.TryGetValue(block, let number) ? number : -1;
	public bool IsHeader(BasicBlock block) => mHeaders.Contains(block);

	/// Appends each header once for every predecessor outside.
	public void GetEnterBlocks(int number, List<BasicBlock> result)
	{
		for (let (block, kind) in mBorders[number])
		{
			if ((kind & .Header) == .Inner)
				continue;
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (GetNumber(pred) != number)
					result.Add(block);
			}
		}
	}

	public void GetExitBlocks(int number, List<BasicBlock> result)
	{
		for (let (block, kind) in mBorders[number])
		{
			if ((kind & .Exiting) == .Inner)
				continue;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (GetNumber(successor) != number)
					result.Add(successor);
			}
		}
	}
}

/// How likely the edges of the control flow graph are taken, from the profile or by heuristics.
class BranchProbabilityInfo : IAnalysis<BranchProbabilityInfo>
{
	public static BranchProbabilityInfo Run(IRFunction func, AnalysisManager analyses) =>
		new .(func, analyses.Get<LoopInfo>(func), analyses.Get<TargetLibraryInfo>(func), analyses.Get<DominatorTree>(func), analyses.Get<PostDominatorTree>(func));
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => false;

	/// Estimated weights of blocks without a profile. Unreachable and never executed blocks have 0.
	const uint32 cLowestWeight = 1;
	const uint32 cColdWeight = 0xffff;
	const uint32 cDefaultWeight = 0xfffff;
	/// How much more likely a loop goes on than it ends.
	const uint32 cLoopFactor = 124 / 4;

	IRFunction mFunc;
	/// Of the successors by number. Blocks that are missing have equally likely edges.
	readonly Dictionary<BasicBlock, List<BranchProbability>> mProbabilities = new .() ~ DeleteDictionaryAndValues!(_);

	/// Of all edges between the two blocks together.
	public BranchProbability GetEdgeProbability(BasicBlock source, BasicBlock dest)
	{
		let successors = source.GetSuccessors(.. scope .());
		if (mProbabilities.TryGetValue(source, let probabilities))
		{
			var sum = BranchProbability.Zero;
			for (int i < successors.Count)
			{
				if (successors[i] == dest)
					sum = sum + probabilities[i];
			}
			return sum;
		}
		uint64 count = 0;
		for (let successor in successors)
		{
			if (successor == dest)
				count++;
		}
		return .Get(count, (.)successors.Count);
	}

	/// Of one edge, by the number of the successor.
	public BranchProbability GetEdgeProbability(BasicBlock source, int successor) =>
		mProbabilities.TryGetValue(source, let probabilities) ? probabilities[successor] : .Get(1, (.)source.Terminator.NumSuccessors);

	/// Whether at least four of five times the edge is taken.
	public bool IsEdgeHot(BasicBlock source, BasicBlock dest) => GetEdgeProbability(source, dest).Numerator > BranchProbability.Get(4, 5).Numerator;

	/// For passes that change the graph.
	public void SetEdgeProbabilities(BasicBlock block, Span<BranchProbability> probabilities)
	{
		EraseBlock(block);
		mProbabilities[block] = new List<BranchProbability>(probabilities);
	}

	public void EraseBlock(BasicBlock block)
	{
		if (mProbabilities.GetAndRemove(block) case .Ok(let pair))
			delete pair.value;
	}

	/// to ends like from.
	public void CopyEdgeProbabilities(BasicBlock from, BasicBlock to)
	{
		if (mProbabilities.TryGetValue(from, let probabilities))
			SetEdgeProbabilities(to, scope List<BranchProbability>(probabilities));
		else
			EraseBlock(to);
	}

	void SetProbabilities(BasicBlock block, params BranchProbability[] probabilities)
	{
		let list = new List<BranchProbability>();
		for (let probability in probabilities)
			list.Add(probability);
		mProbabilities[block] = list;
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.Append("---- Branch Probabilities ----\n");
		for (let block in mFunc.Blocks)
		{
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				strBuffer.Append("  edge ");
				block.PrintName(strBuffer);
				strBuffer.Append(" -> ");
				successor.PrintName(strBuffer);
				let probability = GetEdgeProbability(block, successor);
				// The percentage is rounded to two digits before it is printed.
				let percent = Math.Round((double)probability.Numerator / BranchProbability.One.Numerator * 100.0 * 100.0, .ToEven) / 100.0;
				strBuffer.AppendF($" probability is 0x{probability.Numerator:x8} / 0x80000000 = {percent:F2}%");
				strBuffer.Append(IsEdgeHot(block, successor) ? " [HOT edge]\n" : "\n");
			}
		}
	}

	// Loops, natural or not

	/// The innermost loop, or the number of a component for blocks in none.
	struct LoopKey : this(Loop loop, int component), IHashable
	{
		public bool IsLoop => (loop != null) || (component != -1);
		public int GetHashCode() => (loop != null) ? (int)Internal.UnsafeCastToPtr(loop) >> 4 : component;
		public static bool operator ==(Self a, Self b) => (a.loop === b.loop) && (a.component == b.component);
	}

	// Only while the probabilities are computed.
	LoopInfo mLoops;
	CyclicComponents mComponents;
	DominatorTree mDomTree;
	PostDominatorTree mPostDomTree;
	readonly Dictionary<BasicBlock, uint32> mBlockWeights = new .() ~ delete _;
	readonly Dictionary<LoopKey, uint32> mLoopWeights = new .() ~ delete _;
	/// Blocks whose loops, or that themselves, may have got to know the weight of all successors.
	readonly List<BasicBlock> mBlockWork = new .() ~ delete _;
	readonly List<BasicBlock> mLoopWork = new .() ~ delete _;

	LoopKey GetLoop(BasicBlock block)
	{
		let loop = mLoops.GetLoop(block);
		return .(loop, (loop != null) ? -1 : mComponents.GetNumber(block));
	}

	static bool IsEntering(LoopKey source, LoopKey dest) =>
		((dest.loop != null) && !dest.loop.Contains(source.loop)) || ((dest.component != -1) && (source.component != dest.component));

	bool IsEntering(BasicBlock source, BasicBlock dest) => IsEntering(GetLoop(source), GetLoop(dest));

	public this(IRFunction func, LoopInfo loops, TargetLibraryInfo library, DominatorTree domTree, PostDominatorTree postDomTree)
	{
		mFunc = func;
		mLoops = loops;
		mDomTree = domTree;
		mPostDomTree = postDomTree;
		mComponents = scope .(func);
		EstimateBlockWeights();
		for (let block in GraphUtils.GetPostOrder(func.mFirst, .. scope .()))
		{
			if (block.Terminator.NumSuccessors < 2)
				continue;
			if (!UseProfile(block) && !UseEstimates(block) && !UsePointerComparison(block) && !UseZeroComparison(block, library))
				UseFloatComparison(block);
		}
		mBlockWeights.Clear();
		mLoopWeights.Clear();
		mComponents = null;
	}

	// Profile

	bool UseProfile(BasicBlock block)
	{
		let inst = block.Terminator;
		switch (inst.mOpcode)
		{
		case .Br, .Switch, .IndirectBr, .Invoke, .CallBr:
		default: return false;
		}
		let node = ProfData.GetValidBranchWeightNode(inst);
		if (node == null)
			return false;
		let weights = ProfData.Extract(node, .. scope List<uint64>());
		let count = weights.Count;
		let successors = block.GetSuccessors(.. scope .());
		uint64 sum = 0;
		let isUnreachable = scope bool[count];
		uint32 unreachableCount = 0;
		for (int i < count)
		{
			sum += weights[i];
			if (GetEdgeWeight(block, successors[i]).GetValueOrDefault(1) == 0)
			{
				isUnreachable[i] = true;
				unreachableCount++;
			}
		}
		let reachableCount = (uint32)count - unreachableCount;
		// The sum has to fit in 32 bits.
		if (sum > uint32.MaxValue)
		{
			let factor = sum / uint32.MaxValue + 1;
			sum = 0;
			for (var weight in ref weights)
			{
				weight /= factor;
				sum += weight;
			}
		}
		if ((sum == 0) || (reachableCount == 0))
		{
			for (var weight in ref weights)
				weight = 1;
			sum = (.)count;
		}
		let probabilities = scope BranchProbability[count];
		for (int i < count)
			probabilities[i] = .Get(weights[i], sum);
		if ((unreachableCount > 0) && (reachableCount > 0))
		{
			// The profile does not make unreachable blocks likely. What they lose goes to the others in proportion.
			var unreachable = BranchProbability.Zero;
			var reachable = BranchProbability.Zero;
			for (int i < count)
			{
				if (isUnreachable[i])
				{
					if (probabilities[i].Numerator > 1)
						probabilities[i] = .Raw(1);
					unreachable = unreachable + probabilities[i];
				}
				else
					reachable = reachable + probabilities[i];
			}
			let newReachable = BranchProbability.One - unreachable;
			if (reachable != newReachable)
			{
				for (int i < count)
				{
					if (isUnreachable[i])
						continue;
					if (reachable.IsZero)
						probabilities[i] = newReachable / reachableCount;
					else
					{
						let product = (uint64)newReachable.Numerator * probabilities[i].Numerator;
						probabilities[i] = .Raw((uint32)((product + reachable.Numerator / 2) / reachable.Numerator));
					}
				}
			}
		}
		SetProbabilities(block, params probabilities);
		return true;
	}

	// Estimated weights

	uint32? GetEdgeWeight(BasicBlock source, BasicBlock dest)
	{
		let loop = GetLoop(dest);
		if (IsEntering(GetLoop(source), loop))
			return mLoopWeights.TryGetValue(loop, let weight) ? weight : null;
		return mBlockWeights.TryGetValue(dest, let weight) ? weight : null;
	}

	/// Null unless all are known.
	uint32? GetMaxEdgeWeight(BasicBlock source, List<BasicBlock> successors)
	{
		uint32? result = null;
		for (let successor in successors)
		{
			let weight = GetEdgeWeight(source, successor);
			if (weight == null)
				return null;
			result = Math.Max(result.GetValueOrDefault(0), weight.Value);
		}
		return result;
	}

	bool SetBlockWeight(BasicBlock block, uint32 weight)
	{
		// The first one, from the most important reason, stays.
		if (!mBlockWeights.TryAdd(block, weight))
			return false;
		let loop = GetLoop(block);
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let predLoop = GetLoop(pred);
			if (IsEntering(loop, predLoop))
			{
				if (!mLoopWeights.ContainsKey(predLoop))
					mLoopWork.Add(pred);
			}
			else if (!mBlockWeights.ContainsKey(pred))
				mBlockWork.Add(pred);
		}
		return true;
	}

	/// Gives the weight to all blocks of the same loop from which the block is always reached.
	void Propagate(BasicBlock block, uint32 weight)
	{
		let loop = GetLoop(block);
		let postNode = mPostDomTree.GetNode(block);
		for (var node = mDomTree.GetNode(block); node != null; node = node.mIDom)
		{
			let dominator = node.mBlock;
			if (!mPostDomTree.Dominates(postNode, mPostDomTree.GetNode(dominator)))
				break;
			let domLoop = GetLoop(dominator);
			let isExiting = IsEntering(loop, domLoop);
			if (!IsEntering(domLoop, loop) && !isExiting)
			{
				if (!SetBlockWeight(dominator, weight))
					break;
			}
			else if (isExiting)
				mLoopWork.Add(dominator);
		}
	}

	static uint32? GetInitialWeight(BasicBlock block)
	{
		if ((block.Terminator.mOpcode == .Unreachable) || LoopPeeler.EndsWithDeoptimize(block))
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mOpcode == .Call) && ((CallBase)inst).DoesNotReturn)
					return cLowestWeight;
			}
			return 0;
		}
		if (block.IsEHPad)
			return cLowestWeight;
		for (let inst in block.Instructions)
		{
			if ((inst.mOpcode == .Call) && ((CallBase)inst).HasFnAttr(.Cold))
				return cColdWeight;
		}
		return null;
	}

	void EstimateBlockWeights()
	{
		for (let block in GraphUtils.GetReversePostOrder(mFunc.mFirst, .. scope .()))
		{
			let weight = GetInitialWeight(block);
			if (weight != null)
				Propagate(block, weight.Value);
		}
		let blocks = scope List<BasicBlock>();
		repeat
		{
			while (!mLoopWork.IsEmpty)
			{
				let block = mLoopWork.PopBack();
				let key = GetLoop(block);
				if (mLoopWeights.ContainsKey(key))
					continue;
				blocks.Clear();
				if (key.loop != null)
					key.loop.GetExitBlocks(blocks);
				else
					mComponents.GetExitBlocks(key.component, blocks);
				let weight = GetMaxEdgeWeight(block, blocks);
				if (weight == null)
					continue;
				// A loop may end in a way that is not visible.
				mLoopWeights[key] = Math.Max(weight.Value, cLowestWeight);
				if (key.loop != null)
					key.loop.Header.GetPredecessors(mBlockWork);
				else
					mComponents.GetEnterBlocks(key.component, mBlockWork);
			}
			while (!mBlockWork.IsEmpty)
			{
				let block = mBlockWork.PopBack();
				if (mBlockWeights.ContainsKey(block))
					continue;
				blocks.Clear();
				block.GetSuccessors(blocks);
				let weight = GetMaxEdgeWeight(block, blocks);
				if (weight != null)
					Propagate(block, weight.Value);
			}
		}
		while (!mBlockWork.IsEmpty || !mLoopWork.IsEmpty);
	}

	/// Successors through which a phi of the loop gets a constant that ends the loop or takes the other way in the next iteration.
	static void FindUnlikelySuccessors(BasicBlock block, Loop loop, HashSet<BasicBlock> result)
	{
		let branch = block.Terminator;
		if (!branch.IsConditional)
			return;
		let compare = branch.GetOperand(0) as CmpInst;
		let constant = compare?.GetOperand(1) as Constant;
		if (constant == null)
			return;
		// Operations with constants on the phi.
		let chain = scope List<Instruction>();
		var value = compare.GetOperand(0) as Instruction;
		while ((value != null) && !(value is PHINode) && value.mOpcode.IsBinaryOp && (value.GetOperand(1) is Constant))
		{
			if (!loop.Contains(value.mParent))
				return;
			chain.Add(value);
			value = value.GetOperand(0) as Instruction;
		}
		let phi = value as PHINode;
		if ((phi == null) || !loop.Contains(phi.mParent))
			return;
		let successors = block.GetSuccessors(.. scope .());
		let layout = block.mFunc.mModule.mDataLayout;
		let visited = scope HashSet<PHINode>() { phi };
		let work = scope List<PHINode>() { phi };
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			for (int i < current.NumIncoming)
			{
				let source = current.GetIncomingBlock(i);
				if (!loop.Contains(source))
					continue;
				let incoming = current.GetIncomingValue(i);
				if (let other = incoming as PHINode)
				{
					if (visited.Add(other))
						work.Add(other);
					continue;
				}
				var folded = incoming as Constant;
				if ((folded == null) || !successors.Contains(source))
					continue;
				for (int j = chain.Count - 1; (j >= 0) && (folded != null); j--)
					folded = ConstantFolding.ConstantFoldBinaryOpOperands(chain[j].mOpcode, folded, (Constant)chain[j].GetOperand(1), layout);
				if (folded == null)
					continue;
				let outcome = ConstantFolding.ConstantFoldCompareInstOperands(compare.mPredicate, folded, constant, layout);
				if ((outcome != null) &&
					((outcome.IsZeroValue && (source == successors[0])) || (outcome.IsOneValue && (source == successors[1]))))
					result.Add(source);
			}
		}
	}

	bool UseEstimates(BasicBlock block)
	{
		let loop = GetLoop(block);
		let unlikely = scope HashSet<BasicBlock>();
		if (loop.loop != null)
			FindUnlikelySuccessors(block, loop.loop, unlikely);
		let weights = scope List<uint32>();
		uint64 sum = 0;
		bool isKnown = false;
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			var weight = GetEdgeWeight(block, successor);
			let isZero = weight.GetValueOrDefault(1) == 0;
			if (!isZero && IsEntering(GetLoop(successor), loop))
				weight = Math.Max(cLowestWeight, weight.GetValueOrDefault(cDefaultWeight) / cLoopFactor);
			if (!isZero && unlikely.Contains(successor))
				weight = Math.Max(cLowestWeight, weight.GetValueOrDefault(cDefaultWeight) / 2);
			isKnown |= weight.HasValue;
			weights.Add(weight.GetValueOrDefault(cDefaultWeight));
			sum += weights.Back;
		}
		// Without anything known, or if all are unreachable, other heuristics may do better.
		if (!isKnown || (sum == 0))
			return false;
		if (sum > uint32.MaxValue)
		{
			let factor = sum / uint32.MaxValue + 1;
			sum = 0;
			for (var weight in ref weights)
			{
				weight = Math.Max(cLowestWeight, (uint32)(weight / factor));
				sum += weight;
			}
		}
		let probabilities = scope BranchProbability[weights.Count];
		for (int i < weights.Count)
			probabilities[i] = .Get(weights[i], sum);
		SetProbabilities(block, params probabilities);
		return true;
	}

	// Comparisons

	void SetLikely(BasicBlock block, bool isTrueLikely)
	{
		let likely = BranchProbability.Get(20, 32);
		let unlikely = BranchProbability.Get(12, 32);
		SetProbabilities(block, isTrueLikely ? likely : unlikely, isTrueLikely ? unlikely : likely);
	}

	static CmpInst GetComparison(BasicBlock block) => block.Terminator.IsConditional ? block.Terminator.GetOperand(0) as CmpInst : null;

	/// Pointers are likely different.
	bool UsePointerComparison(BasicBlock block)
	{
		let compare = GetComparison(block);
		if ((compare == null) || !compare.mPredicate.IsEquality || !compare.GetOperand(0).mType.IsPointer)
			return false;
		SetLikely(block, compare.mPredicate == .INE);
		return true;
	}

	static ConstantInt GetInt(Value value)
	{
		if (let inst = value as Instruction)
			return (inst.mOpcode == .BitCast) ? inst.GetOperand(0) as ConstantInt : null;
		return value as ConstantInt;
	}

	/// Integers are likely positive and different from 0 and -1.
	bool UseZeroComparison(BasicBlock block, TargetLibraryInfo library)
	{
		let compare = GetComparison(block);
		if ((compare == null) || !compare.mPredicate.IsInt)
			return false;
		let constant = GetInt(compare.GetOperand(1));
		if (constant == null)
			return false;
		// Tests of one bit say nothing.
		if (let left = compare.GetOperand(0) as Instruction)
		{
			if (left.mOpcode == .And)
			{
				if (let mask = GetInt(left.GetOperand(1)))
				{
					if (mask.mValue.IsPowerOf2)
						return false;
				}
			}
		}
		bool isLibraryComparison = false;
		let call = compare.GetOperand(0) as CallBase;
		if ((library != null) && (call != null) && (call.mOpcode == .Call))
		{
			if (let func = call.CalledFunction)
			{
				// Upstream does not look at whether the type fits.
				if (!func.IsIntrinsic && TargetLibraryInfo.GetLibFunc(func.Name, let known))
				{
					switch (known)
					{
					case .Strcasecmp, .Strcmp, .Strncasecmp, .Strncmp, .Memcmp, .Bcmp: isLibraryComparison = true;
					default:
					}
				}
			}
		}
		let value = constant.mValue;
		bool isTrueLikely;
		switch (compare.mPredicate)
		{
		case .IEQ, .INE:
			if (!isLibraryComparison && !value.IsZero && (value.IsOne || !value.IsAllOnes))
				return false;
			isTrueLikely = compare.mPredicate == .INE;
		case .ISLT:
			if (isLibraryComparison || (!value.IsZero && !value.IsOne))
				return false;
			isTrueLikely = false;
		case .ISGT:
			if (isLibraryComparison || (!value.IsZero && (value.IsOne || !value.IsAllOnes)))
				return false;
			isTrueLikely = true;
		default:
			return false;
		}
		SetLikely(block, isTrueLikely);
		return true;
	}

	/// Floating point values are likely different, and not NaN.
	bool UseFloatComparison(BasicBlock block)
	{
		let compare = GetComparison(block);
		if (compare == null)
			return false;
		switch (compare.mPredicate)
		{
		// Upstream only means UEQ to be unlikely, although OEQ is as well.
		case .ONE, .UNE, .OEQ: SetLikely(block, true);
		case .UEQ: SetLikely(block, false);
		case .ORD, .UNO:
			let likely = BranchProbability.Get(1024 * 1024 - 1, 1024 * 1024);
			let unlikely = BranchProbability.Get(1, 1024 * 1024);
			let isOrdered = compare.mPredicate == .ORD;
			SetProbabilities(block, isOrdered ? likely : unlikely, isOrdered ? unlikely : likely);
		default: return false;
		}
		return true;
	}
}
