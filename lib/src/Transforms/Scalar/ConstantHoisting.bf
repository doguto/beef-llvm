// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/ConstantHoisting.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Identifies expensive constants to hoist and coalesces them to better prepare them for SelectionDAG-based code generation.
/// This works around the limitations of the basic-block-at-a-time approach.
///
/// First it scans all instructions for integer constants and calculates its cost. If the constant can be folded into the
/// instruction (the cost is TCC_Free) or the cost is just a simple operation (TCC_BASIC), then we don't consider it expensive
/// and leave it alone. This is the default behavior and the default implementation of getIntImmCostInst will always return
/// TCC_Free.
///
/// If the cost is more than TCC_BASIC, then the integer constant can't be folded into the instruction and it might be
/// beneficial to hoist the constant. Similar constants are coalesced to reduce register pressure and materialization code.
///
/// When a constant is hoisted, it is also hidden behind a bitcast to force it to be live-out of the basic block. Otherwise the
/// constant would be just duplicated and each basic block would have its own copy in the SelectionDAG. The SelectionDAG
/// recognizes such constants as opaque and doesn't perform certain transformations on them, which would create a new expensive
/// constant.
///
/// Upstream can also hoist constant getelementptr expressions, but only if an option asks for it.
class ConstantHoistingPass : FunctionPass
{
	/// Keeps track of the user of a constant and the operand index where the
	/// constant is used.
	struct ConstantUser : this(Instruction mInst, int mOperand);

	/// Keeps track of a constant candidate and its uses.
	class ConstantCandidate
	{
		public List<ConstantUser> mUses = new .() ~ delete _;
		public ConstantInt mValue;
		public int64 mCumulativeCost;
	}

	/// This represents a constant that has been rebased with respect to a
	/// base constant. The difference to the base constant is recorded in mOffset, which is null for none.
	struct RebasedConstant : this(ConstantCandidate mCandidate, Constant mOffset);

	/// A base constant and all its rebased constants.
	class ConstantInfo
	{
		public ConstantInt mBase;
		public List<RebasedConstant> mRebased = new .() ~ delete _;
	}

	class InsertionPoints
	{
		public SetVector<BasicBlock> mBlocks = new .() ~ delete _;
		public BlockFrequency mFrequency = .(0);
	}

	TargetTransformInfo mTTI;
	DominatorTree mTree;
	BlockFrequencyInfo mFrequencies;
	BasicBlock mEntry;
	bool mOptForSize;
	List<ConstantCandidate> mCandidates = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<ConstantInt, ConstantCandidate> mCandidateMap = new .() ~ delete _;
	List<ConstantInfo> mInfos = new .() ~ DeleteContainerAndItems!(_);
	/// Keeps track of cast instructions we already cloned.
	Dictionary<Instruction, Instruction> mClonedCasts = new .() ~ delete _;
	List<Instruction> mCastOrder = new .() ~ delete _;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mTTI = analyses.Get<TargetTransformInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mFrequencies = analyses.Get<BlockFrequencyInfo>(func);
		mEntry = func.mFirst;
		mOptForSize = scope ProfileSummaryInfo(func.mModule).ShouldOptimizeForSize(func, mFrequencies);
		// Collect all constant candidates.
		CollectConstantCandidates(func);
		// Combine constants that can be easily materialized with an add from a common
		// base constant.
		if (!mCandidates.IsEmpty)
			FindBaseConstants();
		// Finally hoist the base constant and emit materialization code for dependent
		// constants.
		let changed = EmitBaseConstants();
		// Check all cast instructions we made a copy of and remove them if they
		// have no more users.
		for (let cast in mCastOrder)
		{
			if (!cast.HasUses)
				cast.EraseFromParent();
		}

		mCandidateMap.Clear();
		ClearAndDeleteItems!(mCandidates);
		ClearAndDeleteItems!(mInfos);
		mClonedCasts.Clear();
		mCastOrder.Clear();
		return changed ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}

	// Insertion points

	/// Find the constant materialization insertion point.
	Instruction FindMatInsertPt(Instruction inst, int operand = -1)
	{
		// If the operand is a cast instruction, then we have to materialize the
		// constant before the cast instruction.
		if (operand >= 0)
		{
			let cast = inst.GetOperand(operand) as Instruction;
			if ((cast != null) && cast.mOpcode.IsCast)
				return cast;
		}

		// The simple and common case. This also includes constant expressions.
		if ((inst.mOpcode != .PHI) && !inst.IsEHPad)
			return inst;

		// We can't insert directly before a phi node or an eh pad. Insert before
		// the terminator of the incoming or dominating block.
		BasicBlock block = inst.mParent;
		if ((operand >= 0) && (let phi = inst as PHINode))
		{
			block = phi.GetIncomingBlock(operand / 2);
			if (!block.IsEHPad)
				return block.Terminator;
		}

		// This must be an EH pad. Iterate over immediate dominators until we find a
		// non-EH pad. We need to skip over catchswitch blocks, which are both EH pads
		// and terminators.
		var node = mTree.GetNode(block).mIDom;
		while (node.mBlock.IsEHPad)
			node = node.mIDom;
		return node.mBlock.Terminator;
	}

	/// Given blocks as input, find another set of blocks which collectively
	/// dominates them and have the minimal sum of frequencies.
	void FindBestInsertionSet(SetVector<BasicBlock> blocks)
	{
		// Nodes on the current path to the root.
		let path = scope List<BasicBlock>();
		// Candidates includes any block 'BB' in set 'BBs' that is not strictly
		// dominated by any other blocks in set 'BBs', and all nodes in the path
		// in the dominator tree from Entry to 'BB'.
		let candidates = scope HashSet<BasicBlock>();
		for (let block in blocks)
		{
			// Ignore unreachable basic blocks.
			if (!mTree.IsReachable(block))
				continue;
			path.Clear();
			// Walk up the dominator tree until Entry or another BB in BBs
			// is reached. Insert the nodes on the way to the Path.
			var node = block;
			// The "Path" is a candidate path to be added into Candidates set.
			bool isCandidate = false;
			repeat
			{
				path.Add(node);
				if ((node == mEntry) || candidates.Contains(node))
				{
					isCandidate = true;
					break;
				}
				node = mTree.GetNode(node).mIDom.mBlock;
			}
			while (!blocks.Contains(node));

			// If isCandidate is false, Node is another Block in BBs dominating
			// current 'BB'. Drop the nodes on the Path.
			if (!isCandidate)
				continue;
			// Add nodes on the Path into Candidates.
			for (let item in path)
				candidates.Add(item);
		}

		// Sort the nodes in Candidates in top-down order and save the nodes
		// in Orders.
		let orders = scope List<BasicBlock>();
		orders.Add(mEntry);
		for (int i = 0; i < orders.Count; i++)
		{
			for (let child in mTree.GetNode(orders[i]).mChildren)
			{
				if (candidates.Contains(child.mBlock))
					orders.Add(child.mBlock);
			}
		}

		// Visit Orders in bottom-up order.
		// A map from a BB to the best insertion points for the
		// subtree of BB (subtree not including the BB itself).
		let points = scope Dictionary<BasicBlock, InsertionPoints>();
		defer { for (let value in points.Values) delete value; }
		for (let node in orders)
			points[node] = new .();
		for (int i = orders.Count - 1; i >= 0; i--)
		{
			let node = orders[i];
			let below = points[node];
			let frequency = mFrequencies[node];
			let isCheaper = (below.mFrequency > frequency) || ((below.mFrequency == frequency) && (below.mBlocks.Count > 1));
			// Return the optimal insert points in BBs.
			if (node == mEntry)
			{
				blocks.Clear();
				if (isCheaper)
					blocks.Add(mEntry);
				else
				{
					for (let block in below.mBlocks)
						blocks.Add(block);
				}
				break;
			}

			// Initially, ParentInsertPts is empty and ParentPtsFreq is 0. Every child
			// will update its parent's ParentInsertPts and ParentPtsFreq.
			let parent = points[mTree.GetNode(node).mIDom.mBlock];
			// Choose to insert in Node or in subtree of Node.
			// Don't hoist to EHPad because we may not find a proper place to insert
			// in EHPad.
			// If the total frequency of InsertPts is the same as the frequency of the
			// target Node, and InsertPts contains more than one nodes, choose hoisting
			// to reduce code size.
			if (blocks.Contains(node) || (!node.IsEHPad && isCheaper))
			{
				parent.mBlocks.Add(node);
				parent.mFrequency += frequency;
			}
			else
			{
				for (let block in below.mBlocks)
					parent.mBlocks.Add(block);
				parent.mFrequency += below.mFrequency;
			}
		}
	}

	/// Find insertion points that dominate all uses.
	void FindConstantInsertionPoint(List<Instruction> matInsertPts, List<Instruction> result)
	{
		// Collect all basic blocks.
		let blocks = scope SetVector<BasicBlock>();
		for (let point in matInsertPts)
			blocks.Add(point.mParent);

		if (blocks.Contains(mEntry))
		{
			result.Add(mEntry.mFirst);
			return;
		}
		FindBestInsertionSet(blocks);
		for (let block in blocks)
			result.Add(block.FirstInsertionPoint);
	}

	// Candidates

	/// Record constant integer for instruction inst at an operand.
	///
	/// The operand is not necessarily the constant integer itself. It
	/// could also be a cast instruction or a constant expression that uses the
	/// constant integer.
	void CollectConstantCandidates(Instruction inst, int operand, ConstantInt value)
	{
		if (value.mType.IsVector)
			return;
		// Ask the target about the cost of materializing the constant for the given
		// instruction and operand index.
		let id = inst.IntrinsicID;
		let cost = (id != .None) ? mTTI.GetIntImmCostIntrin(id, operand, value.mValue, value.mType, .SizeAndLatency) :
			mTTI.GetIntImmCostInst(inst.mOpcode, operand, value.mValue, value.mType, .SizeAndLatency, inst);

		// Ignore cheap integer constants.
		if (cost <= TargetTransformInfo.cBasic)
			return;
		if (!mCandidateMap.TryGetValue(value, var candidate))
		{
			candidate = new .() { mValue = value };
			mCandidates.Add(candidate);
			mCandidateMap[value] = candidate;
		}
		candidate.mUses.Add(.(inst, operand));
		candidate.mCumulativeCost += cost.mValue;
	}

	/// Check an operand.
	void CollectConstantCandidates(Instruction inst, int operand)
	{
		let value = inst.GetOperand(operand);
		// Visit constant integers.
		if (let constant = value as ConstantInt)
		{
			CollectConstantCandidates(inst, operand, constant);
			return;
		}

		// Only visit cast instructions, which have been skipped. All other
		// instructions should have already been visited.
		let cast = value as Instruction;
		// Only visit constant cast expressions.
		let expression = value as ConstantExpr;
		if (((cast != null) && cast.mOpcode.IsCast) || ((expression != null) && expression.mOpcode.IsCast))
		{
			// Pretend the constant is directly used by the instruction and ignore
			// the cast.
			if (let constant = ((User)value).GetOperand(0) as ConstantInt)
				CollectConstantCandidates(inst, operand, constant);
		}
	}

	/// Collect all integer constants in the function that cannot be folded
	/// into an instruction itself.
	void CollectConstantCandidates(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			// Ignore unreachable basic blocks.
			if (!mTree.IsReachable(block))
				continue;
			for (let inst in block.Instructions)
			{
				// Skip all cast instructions. They are visited indirectly later on.
				if (inst.mOpcode.IsCast || mTTI.PreferToKeepConstantsAttached(inst, func))
					continue;
				// The cost of materializing the constants (defined in
				// `TargetTransformInfo::getIntImmCostInst`) for instructions which only
				// take constant variables is lower than `TargetTransformInfo::TCC_Basic`.
				// So it's safe for us to collect constant candidates from all
				// IntrinsicInsts.
				for (int i < inst.NumOperands)
				{
					if (Local.CanReplaceOperandWithVariable(inst, i))
						CollectConstantCandidates(inst, i);
				}
			}
		}
	}

	// Base constants

	/// From a list of constants, one needs to picked as the base and the other
	/// constants will be transformed into an offset from that base constant. The
	/// question is which we can pick best? For example, consider these constants
	/// and their number of uses:
	///
	///  Constants| 2 | 4 | 12 | 42 |
	///  NumUses  | 3 | 2 |  8 |  7 |
	///
	/// Selecting constant 12 because it has the most uses will generate negative
	/// offsets for constants 2 and 4 (i.e. -10 and -8 respectively). If negative
	/// offsets lead to less optimal code generation, then there might be better
	/// solutions. Suppose immediates in the range of 0..35 are most optimally
	/// supported by the architecture, then selecting constant 2 is most optimal
	/// because this will generate offsets: 0, 2, 10, 40. Offsets 0, 2 and 10 are in
	/// range 0..35, and thus 3 + 2 + 8 = 13 uses are in range. Selecting 12 would
	/// have only 8 uses in range, so choosing 2 as a base is more optimal. Thus, in
	/// selecting the base constant the range of the offsets is a very important
	/// factor too that we take into account here. This algorithm calculates a total
	/// costs for selecting a constant as the base and substract the costs if
	/// immediates are out of range. It has quadratic complexity, so we call this
	/// function only when we're optimising for size and there are less than 100
	/// constants, we fall back to the straightforward algorithm otherwise
	/// which does not do all the offset calculations.
	int MaximizeConstantsInRange(int start, int end, out int best)
	{
		best = start;
		int numUses = 0;
		if (!mOptForSize || (end - start > 100))
		{
			for (int i = start; i < end; i++)
			{
				numUses += mCandidates[i].mUses.Count;
				if (mCandidates[i].mCumulativeCost > mCandidates[best].mCumulativeCost)
					best = i;
			}
			return numUses;
		}

		InstructionCost maxCost = -1;
		for (int i = start; i < end; i++)
		{
			let candidate = mCandidates[i];
			let value = candidate.mValue.mValue;
			let type = candidate.mValue.mType;
			InstructionCost cost = 0;
			numUses += candidate.mUses.Count;
			for (let user in candidate.mUses)
			{
				let opcode = user.mInst.mOpcode;
				cost += mTTI.GetIntImmCostInst(opcode, user.mOperand, value, type, .SizeAndLatency);
				for (int j = start; j < end; j++)
					cost -= mTTI.GetIntImmCodeSizeCost(opcode, user.mOperand, mCandidates[j].mValue.mValue - value, type);
			}
			if (cost > maxCost)
			{
				maxCost = cost;
				best = i;
			}
		}
		return numUses;
	}

	/// Find the base constant within the given range and rebase all other
	/// constants with respect to the base constant.
	void FindAndMakeBaseConstant(int start, int end)
	{
		let numUses = MaximizeConstantsInRange(start, end, let best);
		// Don't hoist constants that have only one use.
		if (numUses <= 1)
			return;
		let info = new ConstantInfo();
		info.mBase = mCandidates[best].mValue;
		let type = info.mBase.mType;
		// Rebase the constants with respect to the base constant.
		for (int i = start; i < end; i++)
		{
			let diff = mCandidates[i].mValue.mValue - info.mBase.mValue;
			info.mRebased.Add(.(mCandidates[i], diff.IsZero ? null : type.mContext.GetInt(type, diff)));
		}
		mInfos.Add(info);
	}

	/// The type of a memory access at an address that is a constant, or null.
	static IRType GetAccessType(ConstantCandidate candidate)
	{
		for (let user in candidate.mUses)
		{
			if (user.mInst.mOpcode == .Load)
				return user.mInst.mType;
			// Make sure the constant is used as pointer operand of the StoreInst.
			if ((user.mInst.mOpcode == .Store) && (((MemoryInst)user.mInst).Pointer == user.mInst.GetOperand(user.mOperand)))
				return user.mInst.GetOperand(0).mType;
		}
		return null;
	}

	/// Finds and combines constant candidates that can be easily
	/// rematerialized with an add from a common base constant.
	void FindBaseConstants()
	{
		// Sort the constants by value and type.
		Algorithms.StableSort<ConstantCandidate>(mCandidates, scope (a, b) =>
			{
				if (a.mValue.mType != b.mValue.mType)
					return a.mValue.mType.BitWidth < b.mValue.mType.BitWidth;
				return a.mValue.mValue.ULt(b.mValue.mValue);
			});

		// Simple linear scan through the sorted constant candidate vector for viable
		// merge candidates.
		int start = 0;
		for (int i = 1; i < mCandidates.Count; i++)
		{
			if (mCandidates[start].mValue.mType == mCandidates[i].mValue.mType)
			{
				let accessType = GetAccessType(mCandidates[i]);
				// Check if the constant is in range of an add with immediate.
				let diff = mCandidates[i].mValue.mValue - mCandidates[start].mValue.mValue;
				if ((diff.Width <= 64) && mTTI.IsLegalAddImmediate(diff.SExtValue) &&
					((accessType == null) || mTTI.IsLegalAddressingMode(accessType, null, diff.SExtValue, true, 0, 0)))
					continue;
			}
			// We either have now a different constant type or the constant is not in
			// range of an add with immediate anymore.
			FindAndMakeBaseConstant(start, i);
			// Start a new base constant search.
			start = i;
		}
		// Finalize the last base constant search.
		FindAndMakeBaseConstant(start, mCandidates.Count);
	}

	// Rewriting

	/// Updates an operand with a materialized value. If the instruction is a PHI node then special
	/// handling for duplicate values from the same incoming basic block is
	/// required. Returns whether the value was used.
	static bool UpdateOperand(Instruction inst, int operand, Instruction value)
	{
		if (let phi = inst as PHINode)
		{
			// Check if any previous operand of the PHI node has the same incoming basic
			// block. This is a very odd case that happens when the incoming basic block
			// has a switch statement. In this case use the same value as the previous
			// operand(s), otherwise we will fail verification due to different values.
			// The values are actually the same, but the variable names are different
			// and the verifier doesn't like that.
			let incoming = phi.GetIncomingBlock(operand / 2);
			for (int i < operand / 2)
			{
				if (phi.GetIncomingBlock(i) == incoming)
				{
					inst.SetOperand(operand, phi.GetIncomingValue(i));
					return false;
				}
			}
		}
		inst.SetOperand(operand, value);
		return true;
	}

	/// Emit materialization code for a rebased constant and update its user.
	void EmitBaseConstants(Instruction baseValue, Constant offset, Instruction insertBefore, ConstantUser user)
	{
		var value = baseValue;
		if (offset != null)
		{
			value = new Instruction(.Add, baseValue.mType, baseValue, offset);
			value.InsertBefore(insertBefore);
			value.SetName("const_mat");
			value.DebugLoc = user.mInst.DebugLoc;
		}

		let operand = user.mInst.GetOperand(user.mOperand);
		if (operand is ConstantInt)
		{
			if (!UpdateOperand(user.mInst, user.mOperand, value) && (offset != null))
				value.EraseFromParent();
			return;
		}

		if (let cast = operand as Instruction)
		{
			// Check if we already have visited this cast instruction before to avoid
			// unnecessary cloning.
			if (!mClonedCasts.TryGetValue(cast, var clone))
			{
				clone = cast.Clone();
				clone.SetOperand(0, value);
				clone.InsertAfter(cast);
				// Use the same debug location as the original cast instruction.
				clone.DebugLoc = cast.DebugLoc;
				mClonedCasts[cast] = clone;
				mCastOrder.Add(cast);
			}
			UpdateOperand(user.mInst, user.mOperand, clone);
			return;
		}

		// Only constant cast expressions are collected.
		let expression = (ConstantExpr)operand;
		let inst = new Instruction(expression.mOpcode, expression.mType, value);
		inst.InsertBefore(insertBefore);
		// Use the same debug location as the instruction we are about to update.
		inst.DebugLoc = user.mInst.DebugLoc;
		if (!UpdateOperand(user.mInst, user.mOperand, inst))
		{
			inst.EraseFromParent();
			if (offset != null)
				value.EraseFromParent();
		}
	}

	/// Hoist and hide the base constant behind a bitcast and emit
	/// materialization code for derived constants.
	bool EmitBaseConstants()
	{
		bool changed = false;
		for (let info in mInfos)
		{
			let matInsertPts = scope List<Instruction>();
			for (let rebased in info.mRebased)
			{
				for (let user in rebased.mCandidate.mUses)
					matInsertPts.Add(FindMatInsertPt(user.mInst, user.mOperand));
			}
			let points = scope List<Instruction>();
			FindConstantInsertionPoint(matInsertPts, points);
			// We can have an empty set if the function contains unreachable blocks.
			if (points.IsEmpty)
				continue;

			for (let point in points)
			{
				// Emit an instance of the base at this IP.
				// Hoist and hide the base constant behind a bitcast.
				let baseValue = new Instruction(.BitCast, info.mBase.mType, info.mBase);
				baseValue.InsertBefore(point);
				baseValue.SetName("const");
				baseValue.DebugLoc = point.DebugLoc;

				// Emit materialization code for rebased constants depending on this IP.
				int counter = 0;
				for (let rebased in info.mRebased)
				{
					for (let user in rebased.mCandidate.mUses)
					{
						let matInsertPt = matInsertPts[counter++];
						// If Base constant is to be inserted in multiple places,
						// generate rebase for U using the Base dominating U.
						if ((points.Count != 1) && !mTree.Dominates(point.mParent, matInsertPt.mParent))
							continue;
						EmitBaseConstants(baseValue, rebased.mOffset, matInsertPt, user);
						// Use the same debug location as the last user of the constant.
						baseValue.DebugLoc = DebugInfo.GetMergedLocation(baseValue.DebugLoc, user.mInst.DebugLoc);
					}
				}
			}
			changed = true;
		}
		return changed;
	}
}
