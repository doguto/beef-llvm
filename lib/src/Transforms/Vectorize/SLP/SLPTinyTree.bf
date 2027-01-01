// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: the checks for tiny trees and BoUpSLP::getSpillCost
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	bool AreVectorizableGathers(TreeEntry entry, int limit)
	{
		if (!entry.IsGather)
			return false;
		for (let value in entry.mScalars)
		{
			if (mEphValues.Contains(value))
				return false;
		}
		if (AllConstant(entry.mScalars) || IsSplat(entry.mScalars) || (entry.mScalars.Count < limit))
			return true;
		bool areExtracts = entry.HasOpcode(.ExtractElement);
		if (!areExtracts)
		{
			areExtracts = true;
			for (let value in entry.mScalars)
				areExtracts &= IsOpcode(value, .ExtractElement) || (value is UndefValue);
		}
		if (areExtracts && IsFixedVectorShuffle(entry.mScalars, scope .(), mAssumptions).HasValue)
			return true;
		return (entry.HasOpcode(.Load) && !entry.IsAltShuffle) || AnyOfOpcode(entry.mScalars, .Load);
	}

	/// Check if the vectorizable tree is a tiny tree that is fully vectorizable.
	bool IsFullyVectorizableTinyTree(bool forReduction)
	{
		// We only handle trees of heights 1 and 2.
		let root = mTree[0];
		if ((mTree.Count == 1) && ((root.mState == .Vectorize) || (root.mState == .StridedVectorize) || (root.mState == .CompressVectorize) ||
			(forReduction && AreVectorizableGathers(root, root.mScalars.Count) && (root.VectorFactor > 2))))
			return true;
		if (mTree.Count != 2)
			return false;
		// Handle splat and all-constants stores. Also try to vectorize tiny trees with the second gather nodes if they have less scalar operands
		// rather than the initial tree element (may be profitable to shuffle the second gather) or they are extractelements, which form shuffle.
		if ((root.mState == .Vectorize) && AreVectorizableGathers(mTree[1], root.mScalars.Count))
			return true;
		// Gathering cost would be too much for tiny trees.
		return !root.IsGather && (!mTree[1].IsGather || (root.mState == .ScatterVectorize) || (root.mState == .StridedVectorize) ||
			(root.mState == .CompressVectorize));
	}

	bool IsLoadCombineCandidate(Value root, int numElements, bool mustMatchOr)
	{
		// Look past the root to find a source value. Arbitrarily follow the path through operand 0 of any 'or'. Also, peek through optional
		// shift-left-by-multiple-of-8-bits.
		var zextLoad = root;
		bool isOrFound = false;
		while (true)
		{
			let inst = zextLoad as Instruction;
			if (inst == null)
				break;
			if (inst.mOpcode == .Or)
				isOrFound = true;
			else if (inst.mOpcode == .Shl)
			{
				APInt amount = default;
				if (!Match(inst.GetOperand(1), m_APInt(ref amount)) || (amount.URem(8) != 0))
					break;
			}
			else
				break;
			zextLoad = inst.GetOperand(0);
		}
		// Check if the input is an extended load of the required or/shift expression.
		if ((mustMatchOr && !isOrFound) || (zextLoad == root) || !IsOpcode(zextLoad, .ZExt))
			return false;
		let load = ((Instruction)zextLoad).GetOperand(0);
		if (!IsOpcode(load, .Load))
			return false;
		// Require that the total load bit width is a legal integer type. For example, <8 x i8> --> i64 is a legal integer on a 64-bit target. But
		// <16 x i8> --> i128 is not, so the backend probably can't reduce it. Everything else matched - assume that we can fold the whole sequence
		// using load combining.
		return mTarget.IsTypeLegal(root.Context.GetInt((.)load.mType.BitWidth * numElements));
	}

	/// Assume that a legal-sized 'or'-reduction of shifted/zexted loaded values can be load combined in the backend. Load combining may not be
	/// allowed in the IR optimizer, so we do not want to alter the pattern. For example, partially transforming a scalar bswap() pattern into
	/// vector code is effectively impossible for the backend to undo.
	public bool IsLoadCombineReductionCandidate(ReductionKind kind) =>
		(kind == .Or) && IsLoadCombineCandidate(mTree[0].mScalars[0], mTree[0].mScalars.Count, false);

	/// Assume that a vector of stores of bitwise-or/shifted/zexted loaded values can be load combined in the backend.
	public bool IsLoadCombineCandidate(Span<Value> stores)
	{
		// Peek through a final sequence of stores and check if all operations are likely to be load-combined.
		for (let value in stores)
		{
			if (!IsOpcode(value, .Store) || !IsLoadCombineCandidate(((Instruction)value).GetOperand(0), stores.Length, true))
				return false;
		}
		return true;
	}

	static bool IsGatherOfFewExtracts(TreeEntry entry, int limit) =>
		entry.IsGather && !entry.HasOpcode(.ExtractElement) && (CountOf(entry.mScalars, => IsExtractElement) <= limit);

	static bool IsExtractElement(Value value) => IsOpcode(value, .ExtractElement);

	/// The tree consists of phis, buildvectors, split nodes and small nodes with reuses.
	bool HasOnlyCheapNodes()
	{
		const int cLimitTreeSize = 36;
		let storeLoadNodes = scope List<TreeEntry>();
		int numGathers = 0;
		for (let entry in mTree)
		{
			if (!entry.IsGather && (entry.HasOpcode(.Load) || entry.HasOpcode(.Store)))
			{
				storeLoadNodes.Add(entry);
				continue;
			}
			if (entry.IsGather)
				numGathers++;
			let count = entry.mScalars.Count;
			if ((entry.mState == .SplitVectorize) || ((entry.mIdx == 0) && (count == 2) && entry.HasOpcode(.ICmp) && (mTree.Count > cLimitTreeSize)) ||
				(entry.IsGather && !AnyOfOpcode(entry.mScalars, .ExtractElement)))
				continue;
			if (!entry.HasState)
				return false;
			if (entry.Opcode == .PHI)
				continue;
			if (entry.HasCopyableElements && (CountOf(entry.mScalars, => IsConstantOrPhi) >= count / 2))
				continue;
			if ((!entry.mReuseShuffleIndices.IsEmpty || !entry.mReorderIndices.IsEmpty || entry.IsAltShuffle) && (count == 2))
				continue;
			return false;
		}
		if (storeLoadNodes.IsEmpty)
			return true;
		if (mTree.Count <= cLimitTreeSize * storeLoadNodes.Count)
			return false;
		if (numGathers > 0)
			return true;
		for (let entry in storeLoadNodes)
		{
			if (entry.Opcode == .Store)
				return false;
			bool areAllVectorized = true;
			for (let value in entry.mScalars)
				areAllVectorized &= !IsOpcode(value, .Load) || AreAllUsersVectorized((Instruction)value);
			if (areAllVectorized)
				return false;
		}
		return true;
	}

	/// The tree is small, has a vectorized phi, and all its vectorized phis are also gathered.
	bool HasOnlyGatheredPhis(int limit)
	{
		if (mTree.Count > limit)
			return false;
		bool hasPhi = false;
		for (let entry in mTree)
		{
			hasPhi |= (entry.mState == .Vectorize) && (entry.Opcode == .PHI);
			if (IsGatherOfFewExtracts(entry, limit) || entry.HasOpcode(.InsertElement))
				continue;
			if (!entry.HasOpcode(.PHI))
				return false;
			for (let value in entry.mScalars)
			{
				if (!(value is PoisonValue) && !mMustGather.Contains(value))
					return false;
			}
		}
		return hasPhi;
	}

	/// The tree is the vectorization of the phi node from the buildvector.
	bool IsPhiOfBuildVector()
	{
		if ((mTree.Count <= 2) || (mTree[0].mState != .Vectorize) || (mTree[0].Opcode != .InsertElement) || (mTree[1].mState != .Vectorize) ||
			(mTree[1].Opcode != .PHI))
			return false;
		for (int i = 2; i < mTree.Count; i++)
		{
			if (!mTree[i].IsGather)
				return false;
		}
		return true;
	}

	/// One of the gather nodes forms an insertelement buildvector somewhere.
	bool HasGatherOfBuildVector()
	{
		let root = mTree[0];
		let isSingleNodeAllowed = (mTree.Count > 1) || (root.HasState && !root.IsAltShuffle && (root.Opcode != .PHI) &&
			(root.Opcode != .GetElementPtr) && AllSameBlock(root.mScalars));
		for (let entry in mTree)
		{
			if (!entry.IsGather)
				continue;
			bool isAny = true;
			for (let value in entry.mScalars)
			{
				if (IsExtractElement(value) || (value is Constant))
					continue;
				bool isInserted = false;
				if (isSingleNodeAllowed && !value.HasNUsesOrMore(cUsesLimit))
				{
					for (let use in value.Uses)
						isInserted |= IsOpcode(use.mUser, .InsertElement);
				}
				if (!isInserted)
				{
					isAny = false;
					break;
				}
			}
			if (isAny)
				return true;
		}
		return false;
	}

	/// The vectorizable tree is tiny and not fully vectorizable: even less profitable to vectorize than it seems.
	public bool IsTreeTinyAndNotFullyVectorizable(bool forReduction = false)
	{
		// Graph is empty - do nothing.
		if (mTree.IsEmpty)
			return true;
		let root = mTree[0];
		// No need to vectorize inserts of gathered values.
		if ((mTree.Count == 2) && IsOpcode(root.mScalars[0], .InsertElement) && mTree[1].IsGather &&
			((mTree[1].VectorFactor <= 2) || !(IsSplat(mTree[1].mScalars) || AllConstant(mTree[1].mScalars))))
			return true;
		const int cLimit = 4;
		let isThresholdGiven = mOptions.mCostThreshold.HasValue;
		if (!forReduction && !isThresholdGiven)
		{
			// If the graph includes only PHI nodes and gathers, it is defnitely not profitable for the vectorization, we can skip it, if the cost
			// threshold is default. The cost of vectorized PHI nodes is almost always 0 + the cost of gathers/buildvectors.
			bool hasOnlyPhis = true;
			for (let entry in mTree)
				hasOnlyPhis &= IsGatherOfFewExtracts(entry, cLimit) || entry.HasOpcode(.PHI);
			if (hasOnlyPhis || HasOnlyCheapNodes())
				return true;
		}
		if (!forReduction && isThresholdGiven)
		{
			if (HasOnlyGatheredPhis(cLimit))
				return true;
			// If the tree contains only buildvector, 2 non-buildvectors (with root user tree node) and other buildvectors, we can skip it.
			if ((root.mState == .SplitVectorize) && (mTree.Count >= cLimit))
			{
				int count = 0;
				for (let entry in mTree)
				{
					if ((entry != root) && !entry.IsGather && entry.mUserTreeIndex.IsValid && (entry.mUserTreeIndex.mUserTE.mIdx == 0))
						count++;
				}
				if (count == 2)
					return true;
			}
			if (IsPhiOfBuildVector())
				return true;
		}
		// We can vectorize the tree if its size is greater than or equal to the minimum size specified by the MinTreeSize command line option. If we
		// have a tiny tree (a tree whose size is less than MinTreeSize), we can vectorize it if we can prove it fully vectorizable.
		if ((mTree.Count >= mOptions.mMinTreeSize) || IsFullyVectorizableTinyTree(forReduction) || HasGatherOfBuildVector())
			return false;
		let last = mTree.Back;
		if (last.IsGather && last.HasState && last.IsAltShuffle && (last.VectorFactor > 2) && AllSameBlock(last.mScalars) &&
			!last.mScalars[0].mType.IsVector)
		{
			let type = GetWidenedType(last.mScalars[0].mType, last.VectorFactor);
			if (mTarget.GetScalarizationOverhead(type, APInt.AllOnes(last.VectorFactor), true, false, .RecipThroughput) > -mOptions.CostThreshold)
				return false;
		}
		// Otherwise, we can't vectorize the tree. It is both tiny and not fully vectorizable.
		return true;
	}

	/// The tree cannot be extended to a wider one: the gather nodes, except for the constants and the splats, are of scalars that differ.
	public bool IsTreeNotExtendable()
	{
		if (CanonicalGraphSize != TreeSize)
		{
			const int cSmallTree = 3;
			if (!mTree[0].IsNonPowOf2Vec || (CanonicalGraphSize > cSmallTree))
				return false;
			int count = 0;
			for (int i = CanonicalGraphSize; i < mTree.Count; i++)
			{
				if (mTree[i].IsGather && mTree[i].HasOpcode(.Load) && !AllSameBlock(mTree[i].mScalars))
					count++;
			}
			return count == 1;
		}
		bool result = false;
		for (let entry in mTree)
		{
			if (entry.mState == .SplitVectorize)
				return false;
			if (!entry.IsGather)
				continue;
			if (entry.HasState)
			{
				if (entry.Opcode != .Load)
					return false;
			}
			else
			{
				bool areExtractsOrLoads = true;
				for (let value in entry.mScalars)
					areExtractsOrLoads &= IsExtractElement(value) || IsOpcode(value, .Load);
				if (areExtractsOrLoads)
					return false;
			}
			if (IsExtractElement(entry.mScalars[0]) && GetSameOpcode(((Span<Value>)entry.mScalars).Slice(1)).IsValid)
				return false;
			if (!IsSplat(entry.mScalars) && !AllConstant(entry.mScalars))
				result = true;
		}
		return result;
	}

	/// Walks from the bottom of the tree to the top, tracking which values are live. When we see a call instruction that is not part of our tree,
	/// queries TTI to see if there is a cost to keeping values live over it (for example, if spills and fills are required).
	class SpillCost
	{
		BoUpSLP mR;
		InstructionCost mCost = 0;
		Dictionary<TreeEntry, List<TreeEntry>> mOperands = new .() ~ DeleteDictionaryAndValues!(_);
		Dictionary<TreeEntry, Instruction> mLastOfEntry = new .() ~ delete _;
		HashSet<Instruction> mLastInstructions = new .() ~ delete _;
		/// Maps last instruction in the entry to the last instruction for the one of operand entries and the flag. If the flag is true, there are no
		/// calls in between these instructions.
		Dictionary<Instruction, (Instruction inst, bool hasNoCalls)> mChecked = new .() ~ delete _;
		int mBudget;
		int mBudgetLimit;
		/// Memoizes the relationship between blocks, i.e. if there is (at least one) non-vectorized call between the blocks. This allows to skip the
		/// analysis of the same block paths multiple times.
		Dictionary<SLPKey, bool> mBlockPairs = new .() ~ delete _;

		public this(BoUpSLP r)
		{
			mR = r;
			mBudgetLimit = r.mOptions.mScheduleRegionSizeBudget / r.mTree.Count;
		}

		/// An intrinsic that does not become a call.
		bool IsNoCallIntrinsic(CallBase call)
		{
			let id = call.IntrinsicID;
			if (id == .None)
				return false;
			if (ValueTracking.IsAssumeLikeIntrinsic(call))
				return true;
			let types = scope List<IRType>();
			for (int i < call.mNumArgs)
				types.Add(call.GetOperand(i).mType);
			let kind = TargetCostKind.RecipThroughput;
			return mR.mTarget.GetInstructionCost(call, kind) < mR.mTarget.GetCallInstrCost(null, call.mType, types, kind);
		}

		bool HasNoCalls(Instruction first, Instruction end)
		{
			var last = end;
			if (mChecked.TryGetValue(last, let known))
			{
				if ((known.inst == first) || known.inst.ComesBefore(first))
					return known.hasNoCalls;
				last = known.inst;
			}
			else if ((last == first) || last.ComesBefore(first))
				return true;
			let stop = first.mPrev;
			var current = last;
			let inRange = scope List<Instruction>();
			while ((current != stop) && (mBudget <= mBudgetLimit))
			{
				// Vectorized calls, represented as vector intrinsics, do not impact spill cost.
				let call = current as CallBase;
				if ((call != null) && !IsNoCallIntrinsic(call) && !mR.IsVectorized(call))
				{
					for (let inst in inRange)
						mChecked.TryAdd(inst, (current, false));
					return false;
				}
				if (mLastInstructions.Contains(current))
					inRange.Add(current);
				current = current.mPrev;
				mBudget++;
			}
			for (let inst in inRange)
				mChecked.TryAdd(inst, ((current == stop) ? first : current, mBudget <= mBudgetLimit));
			return mBudget <= mBudgetLimit;
		}

		void AddCosts(TreeEntry operand)
		{
			var scalarType = operand.mScalars[0].mType;
			if (mR.mMinBWs.TryGetValue(operand, let width))
				scalarType = scalarType.mContext.GetInt(width.bits);
			mCost += mR.mTarget.GetCostOfKeepingLiveOverCall(GetWidenedType(scalarType, operand.VectorFactor));
			// Handle revec dead vector instructions.
			if (scalarType.IsVector)
				mCost -= operand.mScalars.Count * mR.mTarget.GetCostOfKeepingLiveOverCall(scalarType);
		}

		static Instruction FirstRealInstruction(BasicBlock block)
		{
			var inst = block.FirstNonPHI;
			if (inst.IsEHPad)
				inst = inst.mNext;
			if (block.IsEntry)
			{
				while ((inst != null) && ((inst.mOpcode == .Alloca) || (inst.IntrinsicID == .Pseudoprobe)))
				{
					if (let alloca = inst as AllocaInst)
					{
						if (!alloca.IsStatic)
							break;
					}
					inst = inst.mNext;
				}
			}
			return inst;
		}

		static int SizeOf(BasicBlock block)
		{
			int size = 0;
			for (let inst in block.Instructions)
				size++;
			return size;
		}

		bool CheckPredecessors(BasicBlock root, BasicBlock pred, BasicBlock operandBlock, List<SLPKey> pairsToAdd)
		{
			if (mBlockPairs.TryGetValue(.(root, 0, operandBlock), let known))
				return known;
			let work = scope List<BasicBlock>();
			if (pred != null)
				work.Add(pred);
			else
				root.GetPredecessors(work);
			let visited = scope HashSet<BasicBlock>();
			while (!work.IsEmpty)
			{
				let block = work.PopBack();
				if ((block == operandBlock) || !visited.Add(block))
					continue;
				let pair = SLPKey(block, 0, operandBlock);
				if (mBlockPairs.TryGetValue(pair, let knownPair))
					return knownPair;
				pairsToAdd.Add(pair);
				let size = SizeOf(block);
				if (size > mR.mOptions.mScheduleRegionSizeBudget)
					return false;
				mBudget += size;
				if (mBudget > mBudgetLimit)
					return false;
				if (!(block.Terminator is CatchSwitchInst) && !HasNoCalls(FirstRealInstruction(block), block.Terminator))
					return false;
				block.GetPredecessors(work);
			}
			return true;
		}

		/// Whether a call is between the operand and the entry.
		bool HasCallInBetween(TreeEntry entry, TreeEntry operand)
		{
			let last = mLastOfEntry[entry];
			let isPhi = entry.Opcode == .PHI;
			BasicBlock pred = null;
			if (let phi = entry.MainOp as PHINode)
				pred = phi.GetIncomingBlock(operand.mUserTreeIndex.mEdgeIdx);
			BasicBlock operandBlock;
			Instruction operandLast;
			if (operand.IsGather)
			{
				operandBlock = pred;
				operandLast = operandBlock.Terminator;
				for (let value in operand.mScalars)
				{
					if ((value is Instruction) && mR.IsVectorized(value))
					{
						operandLast = (Instruction)value;
						operandBlock = operandLast.mParent;
						break;
					}
				}
			}
			else
			{
				operandLast = mLastOfEntry[operand];
				operandBlock = operandLast.mParent;
			}
			// Check the call instructions within the same basic blocks.
			if (operandBlock == last.mParent)
				return isPhi ? !HasNoCalls(last, operandLast) : !HasNoCalls(operandLast, last);
			// Check for call instruction in between blocks.
			// 1. Check entry's block to the head.
			if (!isPhi && !HasNoCalls(FirstRealInstruction(last.mParent), last))
				return true;
			// 2. Check op's block from the end.
			if (!HasNoCalls(operandLast, operandBlock.Terminator))
				return true;
			// 3. Check the predecessors of entry's block till op's block.
			let pairs = scope List<SLPKey>();
			let result = CheckPredecessors(last.mParent, pred, operandBlock, pairs);
			for (let pair in pairs)
				mBlockPairs.TryAdd(pair, result);
			return !result;
		}

		public InstructionCost Get()
		{
			let root = mR.mTree[0];
			if (root.IsGather)
				return 0;
			for (let entry in mR.mTree)
			{
				if (!entry.IsGather)
				{
					let last = mR.GetLastInstructionInBundle(entry);
					mLastOfEntry.TryAdd(entry, last);
					mLastInstructions.Add(last);
				}
				if (!entry.mUserTreeIndex.IsValid)
					continue;
				if (!mOperands.TryGetValue(entry.mUserTreeIndex.mUserTE, var list))
					mOperands[entry.mUserTreeIndex.mUserTE] = list = new .();
				list.Add(entry);
			}
			let live = scope List<TreeEntry>();
			live.Add(root);
			while (!live.IsEmpty)
			{
				let entry = live.PopBack();
				if (!mOperands.TryGetValue(entry, let operands))
					continue;
				for (let operand in operands)
				{
					if (!operand.IsGather)
						live.Add(operand);
					if ((entry.mState == .SplitVectorize) || ((entry.Opcode != .PHI) && operand.IsGather) ||
						(operand.IsGather && AllConstant(operand.mScalars)))
						continue;
					mBudget = 0;
					if (HasCallInBetween(entry, operand))
						AddCosts(operand);
				}
			}
			return mCost;
		}
	}

	InstructionCost GetSpillCost() => scope SpillCost(this).Get();
}
