// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/MergeICmps.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Turns chains of integer comparisons into memcmp (the memcmp is later typically inlined as a chain of efficient hardware
/// comparisons). This typically benefits c++ member or nonmember operator==().
///
/// The basic idea is to replace a longer chain of integer comparisons loaded from contiguous memory locations into a shorter
/// chain of larger integer comparisons. Benefits are double:
///  - There are less jumps, and therefore less opportunities for mispredictions and I-cache misses.
///  - Code size is smaller, both because jumps are removed and because the encoding of a 2*n byte compare is smaller than that
///    of two n-byte compares.
///
/// Example:
///
///  struct S {
///    int a;
///    char b;
///    char c;
///    uint16_t d;
///    bool operator==(const S& o) const {
///      return a == o.a && b == o.b && c == o.c && d == o.d;
///    }
///  };
///
///  Is optimized as :
///
///    bool S::operator==(const S& o) const {
///      return memcmp(this, &o, 8) == 0;
///    }
///
///  Which will later be expanded (ExpandMemCmp) as a single 8-bytes icmp.
class MergeICmpsPass : FunctionPass
{
	/// A BCE atom "Binary Compare Expression Atom" represents an integer load
	/// that is a constant offset from a base value, e.g. `a` or `o.c` in the example
	/// at the top.
	struct Atom
	{
		public GetElementPtrInst mGEP;
		public MemoryInst mLoad;
		/// 0 for no atom.
		public int mBaseId;
		public APInt mOffset;

		/// We want to order BCEAtoms by (Base, Offset). However we cannot use
		/// the pointer values for Base because these are non-deterministic.
		/// To make sure that the sort order is stable, we first assign to each atom
		/// base value an index based on its order of appearance in the chain of
		/// comparisons. We call this index `BaseOrdering`. For example, for:
		///    b[3] == c[2] && a[1] == d[1] && b[4] == c[3]
		///    |  block 1 |    |  block 2 |    |  block 3 |
		/// b gets assigned index 0 and a index 1, because b appears as LHS in block 1,
		/// which is before block 2.
		/// We then sort by (BaseOrdering[LHS.Base()], LHS.Offset), which is stable.
		public bool IsLess(Self other) => (mBaseId != other.mBaseId) ? (mBaseId < other.mBaseId) : mOffset.SLt(other.mOffset);
	}

	/// A basic block with a comparison between two BCE atoms, e.g. `a == o.a` in the example at the top.
	/// Note: the terminology is misleading: the comparison is symmetric, so there
	/// is no real {l/r}hs. What we want though is to have the same base on the
	/// left (resp. right), so that we can detect consecutive loads. To ensure this
	/// we put the smallest atom on the left.
	/// The block might do extra work besides the atom comparison. Under some conditions, the block can be
	/// split into the atom comparison part and the "other work" part.
	class CompareBlock
	{
		public Atom mLeft;
		public Atom mRight;
		public int mSizeBits;
		public BasicBlock mBlock;
		/// Instructions relating to the comparison and branch.
		public HashSet<Instruction> mInsts = new .() ~ delete _;
		/// The block requires splitting.
		public bool mRequireSplit;
		/// Original order of this block in the chain.
		public int mOrigOrder;

		bool MayClobber(Instruction inst, MemoryInst load, AAResults aliases) =>
			((inst.mParent != load.mParent) || !inst.ComesBefore(load)) && aliases.GetModRefInfo(inst, MemoryLocation.Get(load)).IsMod;

		/// Returns true if the instruction can be moved in front of those of the comparison.
		bool CanSink(Instruction inst, AAResults aliases)
		{
			// If this instruction may clobber the loads and is in middle of the BCE cmp
			// block instructions, then bail for now.
			if (inst.MayWriteMemory && (MayClobber(inst, mLeft.mLoad, aliases) || MayClobber(inst, mRight.mLoad, aliases)))
				return false;
			// Make sure this instruction does not use any of the BCE cmp block
			// instructions as operand.
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i) as Instruction;
				if ((operand != null) && mInsts.Contains(operand))
					return false;
			}
			return true;
		}

		/// We can separate the BCE-cmp-block instructions and the non-BCE-cmp-block
		/// instructions. Split the old block and move all non-BCE-cmp-insts into the
		/// new parent block.
		public void Split(BasicBlock newParent)
		{
			let others = scope List<Instruction>();
			for (let inst in mBlock.Instructions)
			{
				if (!mInsts.Contains(inst))
					others.Add(inst);
			}
			// Do the actual spliting.
			for (int i = others.Count - 1; i >= 0; i--)
				others[i].MoveTo(newParent, newParent.mFirst, true);
		}

		public bool CanSplit(AAResults aliases)
		{
			for (let inst in mBlock.Instructions)
			{
				if (!mInsts.Contains(inst) && !CanSink(inst, aliases))
					return false;
			}
			return true;
		}

		public bool DoesOtherWork
		{
			get
			{
				// Note: The GEPs and/or loads are not necessarily in the same block.
				for (let inst in mBlock.Instructions)
				{
					if (!mInsts.Contains(inst))
						return true;
				}
				return false;
			}
		}
	}

	/// Assigns increasing ids to values in the order in which they are
	/// seen. See comment in Atom.IsLess.
	class BaseIdentifier
	{
		int mOrder = 1;
		Dictionary<Value, int> mBaseToIndex = new .() ~ delete _;

		/// Returns the id for value `Base`, after assigning one if `Base` has not been
		/// seen before.
		public int GetBaseId(Value value)
		{
			if (mBaseToIndex.TryGetValue(value, let index))
				return index;
			mBaseToIndex[value] = mOrder;
			return mOrder++;
		}
	}

	/// If this value is a load from a constant offset w.r.t. a base address, and
	/// there are no other users of the load or address, returns the base address and
	/// the offset.
	static Atom VisitLoadOperand(Value value, BaseIdentifier baseId)
	{
		let load = value as MemoryInst;
		if ((load == null) || (load.mOpcode != .Load) || load.IsUsedOutsideOfBlock(load.mParent))
			return default;
		// Do not optimize atomic loads to non-atomic memcmp
		if (!load.IsSimpleAccess)
			return default;
		let address = load.Pointer;
		if (address.mType.AddressSpace != 0)
			return default;
		let layout = load.DataLayout;
		// We need to make sure that we can do comparison in any order, so we
		// require memory to be unconditionally dereferenceable.
		if (!Loads.IsDereferenceableAndAligned(address, load.mType, 1, layout))
			return default;

		var offset = APInt(layout.IndexBits(address.mType.AddressSpace), 0);
		var baseValue = address;
		let gep = address as GetElementPtrInst;
		if (gep != null)
		{
			if (gep.IsUsedOutsideOfBlock(load.mParent) || !gep.AccumulateConstantOffset(layout, ref offset))
				return default;
			baseValue = gep.GetOperand(0);
		}
		Atom atom = default;
		atom.mGEP = gep;
		atom.mLoad = load;
		atom.mBaseId = baseId.GetBaseId(baseValue);
		atom.mOffset = offset;
		return atom;
	}

	/// Visit the given comparison. If this is a comparison between two valid
	/// BCE atoms, returns the comparison.
	static CompareBlock VisitICmp(CmpInst compare, CmpPredicate expected, BaseIdentifier baseId)
	{
		// The comparison can only be used once:
		//  - For intermediate blocks, as a branch condition.
		//  - For the final block, as an incoming value for the Phi.
		// If there are any other uses of the comparison, we cannot merge it with
		// other comparisons as we would create an orphan use of the value.
		if (!compare.HasOneUse || (compare.mPredicate != expected))
			return null;
		let left = VisitLoadOperand(compare.GetOperand(0), baseId);
		if (left.mBaseId == 0)
			return null;
		let right = VisitLoadOperand(compare.GetOperand(1), baseId);
		if (right.mBaseId == 0)
			return null;
		let result = new CompareBlock();
		let isSwapped = right.IsLess(left);
		result.mLeft = isSwapped ? right : left;
		result.mRight = isSwapped ? left : right;
		result.mSizeBits = (int)compare.DataLayout.TypeSizeInBits(compare.GetOperand(0).mType);
		result.mInsts.Add(left.mLoad);
		result.mInsts.Add(right.mLoad);
		result.mInsts.Add(compare);
		if (left.mGEP != null)
			result.mInsts.Add(left.mGEP);
		if (right.mGEP != null)
			result.mInsts.Add(right.mGEP);
		return result;
	}

	/// Visit the given comparison block. If this is a comparison between two valid
	/// BCE atoms, returns the comparison.
	static CompareBlock VisitCompareBlock(Value value, BasicBlock block, BasicBlock phiBlock, BaseIdentifier baseId)
	{
		let branch = block.Terminator;
		if ((branch == null) || (branch.mOpcode != .Br))
			return null;
		Value condition;
		CmpPredicate expected;
		if (branch.NumOperands == 1)
		{
			// In this case, we expect an incoming value which is the result of the
			// comparison. This is the last link in the chain of comparisons (note
			// that this does not mean that this is the last incoming value, blocks
			// can be reordered).
			condition = value;
			expected = .IEQ;
		}
		else
		{
			// In this case, we expect a constant incoming value (the comparison is
			// chained).
			if (!((ConstantInt)value).mValue.IsZero)
				return null;
			condition = branch.GetOperand(0);
			expected = (branch.GetSuccessor(1) == phiBlock) ? CmpPredicate.IEQ : CmpPredicate.INE;
		}

		let compare = condition as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp))
			return null;
		let result = VisitICmp(compare, expected, baseId);
		if (result != null)
		{
			result.mBlock = block;
			result.mInsts.Add(branch);
		}
		return result;
	}

	/// A chain of comparisons.
	class Chain
	{
		PHINode mPhi;
		List<CompareBlock> mComparisons = new .() ~ DeleteContainerAndItems!(_);
		/// The list of all blocks in the chain, grouped by contiguity.
		List<List<CompareBlock>> mMerged = new .() ~ DeleteContainerAndItems!(_);
		/// The original entry block (before sorting);
		BasicBlock mEntry;

		public bool AtLeastOneMerged
		{
			get
			{
				for (let blocks in mMerged)
				{
					if (blocks.Count > 1)
						return true;
				}
				return false;
			}
		}

		public this(List<BasicBlock> blocks, PHINode phi, AAResults aliases)
		{
			mPhi = phi;
			// Now look inside blocks to check for BCE comparisons.
			let baseId = scope BaseIdentifier();
			for (let block in blocks)
			{
				// Nothing may jump to the block through an address.
				if (block.HasAddressTaken)
					return;
				let compare = VisitCompareBlock(phi.GetValueFor(block), block, phi.mParent, baseId);
				if (compare == null)
					return;
				if (compare.DoesOtherWork)
				{
					// This is the initial block in the chain, in case this block does other
					// work, we can try to split the block and move the irrelevant
					// instructions to the predecessor.
					//
					// If this is not the initial block in the chain, splitting it wont
					// work.
					//
					// As once split, there will still be instructions before the BCE cmp
					// instructions that do other work in program order, i.e. within the
					// chain before sorting. Unless we can abort the chain at this point
					// and start anew.
					//
					// NOTE: we only handle blocks a with single predecessor for now.
					//
					// Right now we abort the whole chain. We could be
					// merging only the blocks that don't do other work and resume the
					// chain from there.
					let isInitial = mComparisons.IsEmpty;
					if (!isInitial || !compare.CanSplit(aliases))
					{
						delete compare;
						if (isInitial)
							continue;
						return;
					}
					compare.mRequireSplit = true;
				}
				compare.mOrigOrder = mComparisons.Count;
				mComparisons.Add(compare);
			}

			// It is possible we have no suitable comparison to merge.
			if (mComparisons.IsEmpty)
				return;
			mEntry = mComparisons[0].mBlock;
			MergeBlocks();
		}

		static bool AreContiguous(CompareBlock first, CompareBlock second)
		{
			let bytes = (uint64)(first.mSizeBits / 8);
			return (first.mLeft.mBaseId == second.mLeft.mBaseId) && (first.mRight.mBaseId == second.mRight.mBaseId) &&
				(first.mLeft.mOffset + bytes == second.mLeft.mOffset) && (first.mRight.mOffset + bytes == second.mRight.mOffset);
		}

		static int GetMinOrigOrder(List<CompareBlock> blocks)
		{
			int result = int.MaxValue;
			for (let block in blocks)
				result = Math.Min(result, block.mOrigOrder);
			return result;
		}

		/// Given a chain of comparison blocks, groups the blocks into contiguous
		/// ranges that can be merged together into a single comparison.
		void MergeBlocks()
		{
			// Sort to detect continuous offsets.
			let sorted = scope List<CompareBlock>(mComparisons.GetEnumerator());
			Algorithms.StableSort<CompareBlock>(sorted, scope (a, b) =>
				a.mLeft.IsLess(b.mLeft) || (!b.mLeft.IsLess(a.mLeft) && a.mRight.IsLess(b.mRight)));

			for (let block in sorted)
			{
				if (mMerged.IsEmpty || !AreContiguous(mMerged.Back.Back, block))
					mMerged.Add(new .());
				mMerged.Back.Add(block);
			}

			// While we allow reordering for merging, do not reorder unmerged comparisons.
			// Doing so may introduce branch on poison.
			Algorithms.StableSort<List<CompareBlock>>(mMerged, scope (a, b) => GetMinOrigOrder(a) < GetMinOrigOrder(b));
		}

		/// The name of a set of merged basic blocks.
		static void GetMergedName(List<CompareBlock> comparisons, String name)
		{
			for (let compare in comparisons)
			{
				if (@compare.Index == 0)
					name.Append(compare.mBlock.Name);
				else if (!compare.mBlock.Name.IsEmpty)
				{
					name.Append('+');
					name.Append(compare.mBlock.Name);
				}
			}
		}

		/// Determine the branch weights for the resulting conditional branch, resulting
		/// after merging the comparisons.
		static bool ComputeMergedBranchWeights(List<CompareBlock> comparisons, List<uint64> weights)
		{
			if (comparisons.Count == 1)
				return ProfData.Extract(comparisons[0].mBlock.Terminator, weights);
			// The probability to go to the phi block is the disjunction of the
			// probability to go to the phi block from the individual Comparisons. The weights are those of
			// the phi block and of the other.
			uint64 toPhi = 0;
			uint64 toNext = 1;
			for (let compare in comparisons)
			{
				let own = scope List<uint64>();
				if (!ProfData.Extract(compare.mBlock.Terminator, own))
					return false;
				toPhi = toPhi &* (own[1] &+ own[0]) &+ toNext &* own[1];
				toNext = toNext &* own[0];
			}
			weights.Add(toNext);
			weights.Add(toPhi);
			ProfData.Fit(weights);
			return true;
		}

		static Value GetAddress(Atom atom, FoldingBuilder builder)
		{
			if (atom.mGEP == null)
				return atom.mLoad.Pointer;
			let result = (GetElementPtrInst)atom.mGEP.Clone();
			builder.Insert(result);
			return result;
		}

		/// Merges the given contiguous comparison blocks into one memcmp block.
		BasicBlock MergeComparisons(List<CompareBlock> comparisons, BasicBlock insertBefore, BasicBlock next, TargetLibraryInfo library)
		{
			let context = next.Context;
			let first = comparisons[0];
			// Create a new cmp block before next cmp block.
			let block = new BasicBlock(context);
			next.mFunc.Insert(block, insertBefore);
			block.SetName(GetMergedName(comparisons, .. scope .()));
			let builder = scope FoldingBuilder(context);
			builder.SetInsertPoint(block);
			// Add the GEPs from the first BCECmpBlock.
			let left = GetAddress(first.mLeft, builder);
			let right = GetAddress(first.mRight, builder);

			Value isEqual;
			// If there is one block that requires splitting, we do it now, i.e.
			// just before we know we will collapse the chain. The instructions
			// can be executed before any of the instructions in the chain.
			for (let compare in comparisons)
			{
				if (compare.mRequireSplit)
				{
					compare.Split(block);
					break;
				}
			}

			if (comparisons.Count == 1)
			{
				// Use clone to keep the metadata
				let leftLoad = first.mLeft.mLoad.Clone();
				builder.Insert(leftLoad);
				let rightLoad = first.mRight.mLoad.Clone();
				builder.Insert(rightLoad);
				leftLoad.ReplaceUsesOfWith(leftLoad.GetOperand(0), left);
				rightLoad.ReplaceUsesOfWith(rightLoad.GetOperand(0), right);
				// There are no blocks to merge, just do the comparison.
				// If we condition on this IsEqual, we already have its probabilities.
				isEqual = builder.CreateICmpEQ(leftLoad, rightLoad);
			}
			else
			{
				int bits = 0;
				for (let compare in comparisons)
					bits += compare.mSizeBits;
				// memcmp expects a 'size_t' argument and returns 'int'.
				let size = context.GetInt(context.GetInt(library.GetSizeTSize(mPhi.Module)), (uint64)(bits / 8));
				// Create memcmp() == 0.
				let call = BuildLibCalls.EmitMemCmp(left, right, size, builder, mPhi.DataLayout, library);
				isEqual = builder.CreateICmpEQ(call, Constant.NullValue(call.mType));
			}

			let phiBlock = mPhi.mParent;
			// Add a branch to the next basic block in the chain.
			if (next == phiBlock)
			{
				// Continue to phi, passing it the comparison result.
				builder.Br(phiBlock);
				mPhi.AddIncoming(isEqual, block);
			}
			else
			{
				// Continue to next block if equal, exit to phi else.
				let branch = builder.CondBr(isEqual, next, phiBlock);
				let weights = scope List<uint64>();
				if (ComputeMergedBranchWeights(comparisons, weights))
					ProfData.Set(branch, weights);
				mPhi.AddIncoming(context.GetBool(false), block);
			}
			return block;
		}

		public void Simplify(TargetLibraryInfo library)
		{
			// Effectively merge blocks. We go in the reverse direction from the phi block
			// so that the next block is always available to branch to.
			var insertBefore = mEntry;
			var next = mPhi.mParent;
			for (int i = mMerged.Count - 1; i >= 0; i--)
			{
				next = MergeComparisons(mMerged[i], insertBefore, next, library);
				insertBefore = next;
			}

			// Replace the original cmp chain with the new cmp chain by pointing all
			// predecessors of EntryBlock_ to NextCmpBlock instead. This makes all cmp
			// blocks in the old chain unreachable.
			let preds = scope List<BasicBlock>();
			mEntry.GetPredecessors(preds);
			for (let pred in preds)
				pred.Terminator.ReplaceUsesOfWith(mEntry, next);

			// Delete merged blocks. This also removes incoming values in phi.
			let dead = scope List<BasicBlock>();
			for (let blocks in mMerged)
			{
				for (let block in blocks)
					dead.Add(block.mBlock);
			}
			BasicBlockUtils.DeleteDeadBlocks(dead);
		}
	}

	static bool GetOrderedBlocks(PHINode phi, BasicBlock last, int count, List<BasicBlock> blocks)
	{
		// Walk up from the last block to find other blocks.
		blocks.Resize(count);
		var current = last;
		for (int i = count - 1; i > 0; i--)
		{
			// Somebody may jump to the block through an address.
			if (current.HasAddressTaken)
				return false;
			blocks[i] = current;
			let pred = current.SinglePredecessor;
			// The block may have two or more predecessors, or not link back to the phi.
			if ((pred == null) || (phi.GetBlockIndex(pred) < 0))
				return false;
			current = pred;
		}
		blocks[0] = current;
		return true;
	}

	static bool ProcessPhi(PHINode phi, TargetLibraryInfo library, AAResults aliases)
	{
		if (phi.NumIncoming <= 1)
			return false;
		// We are looking for something that has the following structure:
		//   bb1 --eq--> bb2 --eq--> bb3 --eq--> bb4 --+
		//     \            \           \               \
		//      ne           ne          ne              \
		//       \            \           \               v
		//        +------------+-----------+----------> bb_phi
		//
		//  - The last basic block (bb4 here) must branch unconditionally to bb_phi.
		//    It's the only block that contributes a non-constant value to the Phi.
		//  - All other blocks (b1, b2, b3) must have exactly two successors, one of
		//    them being the phi block.
		//  - All intermediate blocks (bb2, bb3) must have only one predecessor.
		//  - Blocks cannot do other work besides the comparison, see DoesOtherWork
		//
		// The blocks are not necessarily ordered in the phi, so we start from the
		// last block and reconstruct the order.
		BasicBlock last = null;
		for (int i < phi.NumIncoming)
		{
			let value = phi.GetIncomingValue(i);
			if (value is ConstantInt)
				continue;
			// There may be several non-constant values.
			if (last != null)
				return false;
			// Non-constant incoming value is not from a cmp instruction or not
			// produced by the last block. We could end up processing the value
			// producing block more than once.
			//
			// This is an uncommon case, so we bail.
			let compare = value as CmpInst;
			if ((compare == null) || (compare.mOpcode != .ICmp) || (compare.mParent != phi.GetIncomingBlock(i)))
				return false;
			last = phi.GetIncomingBlock(i);
		}
		// There may be no non-constant block.
		if ((last == null) || (last.SingleSuccessor != phi.mParent))
			return false;

		let blocks = scope List<BasicBlock>();
		if (!GetOrderedBlocks(phi, last, phi.NumIncoming, blocks))
			return false;
		let chain = scope Chain(blocks, phi, aliases);
		if (!chain.AtLeastOneMerged)
			return false;
		chain.Simplify(library);
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// We only try merging comparisons if the target wants to expand memcmp later.
		// The rationale is to avoid turning small chains into memcmp calls.
		let options = scope MemCmpExpansionOptions();
		analyses.Get<TargetTransformInfo>(func).EnableMemCmpExpansion(func.HasOptSize, true, options);
		// If we don't have memcmp avaiable we can't emit calls to it.
		let library = analyses.Get<TargetLibraryInfo>(func);
		if (!options.IsEnabled || !library.Has(.Memcmp))
			return PreservedAnalyses.All();

		let aliases = analyses.Get<AAResults>(func);
		bool changed = false;
		for (var block = func.mFirst.mNext; block != null; block = block.mNext)
		{
			// A Phi operation is always first in a basic block.
			if (let phi = block.mFirst as PHINode)
				changed |= ProcessPhi(phi, library, aliases);
		}
		return changed ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}
}
