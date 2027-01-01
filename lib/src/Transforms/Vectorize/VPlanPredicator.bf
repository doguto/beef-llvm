// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanPredicator.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

/// Computes the masks of blocks and edges. Null is a mask that is always on.
class VPPredicator
{
	VPBuilder mBuilder = new .() ~ delete _;
	Dictionary<VPPair, VPValue> mEdgeMasks = new .() ~ delete _;
	public Dictionary<VPBasicBlock, VPValue> mBlockMasks = new .() ~ delete _;

	VPValue GetEdgeMask(VPBasicBlock from, VPBasicBlock to) => mEdgeMasks.TryGetValue(.(from, to), let mask) ? mask : null;

	VPValue SetEdgeMask(VPBasicBlock from, VPBasicBlock to, VPValue mask)
	{
		mEdgeMasks[.(from, to)] = mask;
		return mask;
	}

	VPValue CreateEdgeMask(VPBasicBlock from, VPBasicBlock to)
	{
		if (let known = GetEdgeMask(from, to))
			return known;
		let sourceMask = mBlockMasks[from];
		if (from.mSuccs.Count == 1)
			return SetEdgeMask(from, to, sourceMask);
		let term = from.Terminator;
		if (term.mOpcode == .Switch)
		{
			CreateSwitchEdgeMasks(term);
			return GetEdgeMask(from, to);
		}
		if (from.mSuccs[0] == from.mSuccs[1])
			return SetEdgeMask(from, to, sourceMask);
		var mask = term.GetOperand(0);
		if (from.mSuccs[0] != to)
			mask = mBuilder.CreateNot(mask, term.mLocation);
		// The condition may be poison if the block is not executed, which a plain 'and' would pass on.
		if (sourceMask != null)
			mask = mBuilder.CreateLogicalAnd(sourceMask, mask, term.mLocation);
		return SetEdgeMask(from, to, mask);
	}

	public void CreateBlockMask(VPBasicBlock block)
	{
		// The phis will be replaced by blends.
		mBuilder.SetInsertPoint(block, block.FirstNonPhi);
		VPValue blockMask = null;
		for (int i < block.mPreds.Count)
		{
			let pred = block.mPreds[i];
			if (block.mPreds.IndexOf(pred) != i)
				continue;
			let edgeMask = CreateEdgeMask((.)pred, block);
			if (edgeMask == null)
			{
				blockMask = null;
				break;
			}
			blockMask = (blockMask == null) ? edgeMask : mBuilder.CreateOr(blockMask, edgeMask);
		}
		mBlockMasks[block] = blockMask;
	}

	public void CreateHeaderMask(VPBasicBlock header, bool foldTail)
	{
		if (!foldTail)
		{
			mBlockMasks[header] = null;
			return;
		}
		// The comparison with the backedge-taken count is used, as the trip count may wrap.
		let plan = header.mPlan;
		let iv = new VPWidenCanonicalIVRecipe(header.mParent.CanonicalIV);
		mBuilder.SetInsertPoint(header, header.FirstNonPhi);
		mBuilder.Insert(iv);
		mBlockMasks[header] = mBuilder.CreateICmp(.IULE, iv, plan.GetOrCreateBackedgeTakenCount());
	}

	void CreateSwitchEdgeMasks(VPRecipe term)
	{
		let from = term.mParent;
		let condition = term.GetOperand(0);
		let defaultBlock = (VPBasicBlock)from.mSuccs[0];
		let targets = scope List<VPBasicBlock>();
		let compares = scope List<List<VPValue>>();
		defer { for (let list in compares) delete list; }
		for (int i = 1; i < from.mSuccs.Count; i++)
		{
			let target = (VPBasicBlock)from.mSuccs[i];
			if (target == defaultBlock)
				continue;
			var index = targets.IndexOf(target);
			if (index < 0)
			{
				index = targets.Count;
				targets.Add(target);
				compares.Add(new .());
			}
			compares[index].Add(mBuilder.CreateICmp(.IEQ, condition, term.GetOperand(i)));
		}
		let sourceMask = mBlockMasks[from];
		VPValue defaultMask = null;
		for (int i < targets.Count)
		{
			var mask = compares[i][0];
			for (int j = 1; j < compares[i].Count; j++)
				mask = mBuilder.CreateOr(mask, compares[i][j]);
			if (sourceMask != null)
				mask = mBuilder.CreateLogicalAnd(sourceMask, mask);
			SetEdgeMask(from, targets[i], mask);
			defaultMask = (defaultMask != null) ? mBuilder.CreateOr(defaultMask, mask) : mask;
		}
		if (defaultMask != null)
		{
			defaultMask = mBuilder.CreateNot(defaultMask);
			if (sourceMask != null)
				defaultMask = mBuilder.CreateLogicalAnd(sourceMask, defaultMask);
		}
		else
			defaultMask = sourceMask;
		SetEdgeMask(from, defaultBlock, defaultMask);
	}

	public void ConvertPhisToBlends(VPBasicBlock block)
	{
		for (let phi in block.Phis)
		{
			bool isSame = true;
			for (int i = 1; i < phi.NumIncoming; i++)
				isSame &= phi.GetOperand(i) == phi.GetOperand(0);
			if (isSame)
			{
				phi.ReplaceAllUsesWith(phi.GetOperand(0));
				phi.EraseFromParent();
				continue;
			}
			let operands = scope List<VPValue>();
			for (int i < phi.NumIncoming)
			{
				operands.Add(phi.GetOperand(i));
				operands.Add(GetEdgeMask(phi.GetIncomingBlock(i), block));
			}
			let blend = new VPBlendRecipe(phi.mUnderlying as PHINode, operands, phi.mLocation);
			mBuilder.Insert(blend);
			phi.ReplaceAllUsesWith(blend);
			phi.EraseFromParent();
		}
	}
}

extension VPlanTransforms
{
	/// Gives each block of the loop a mask and puts the blocks into a row.
	public static void IntroduceMasksAndLinearize(VPlan plan, bool foldTail, Dictionary<VPBasicBlock, VPValue> blockMasks)
	{
		let header = plan.VectorLoopRegion.EntryBasicBlock;
		let blocks = header.ReversePostOrder<VPBasicBlock>(scope .());
		let predicator = scope VPPredicator();
		for (let block in blocks)
		{
			if (block == header)
			{
				predicator.CreateHeaderMask(header, foldTail);
				continue;
			}
			predicator.CreateBlockMask(block);
			predicator.ConvertPhisToBlends(block);
		}
		VPBasicBlock previous = null;
		for (let block in blocks)
		{
			let successors = scope List<VPBlock>();
			successors.AddRange(block.mSuccs);
			if (successors.Count > 1)
				block.Terminator.EraseFromParent();
			for (let succ in successors)
				VPBlock.Disconnect(block, succ);
			if (previous != null)
				VPBlock.Connect(previous, block);
			previous = block;
		}
		// The last lane that is on has the values after the loop.
		if (foldTail)
		{
			let middle = plan.MiddleBlock;
			let builder = scope VPBuilder(middle.Terminator);
			for (let recipe in middle.Recipes)
			{
				VPValue part = null;
				VPValue value = null;
				if (!recipe.MatchInst(.ExtractLastLane, out part) || !part.MatchInst(.ExtractLastPart, out value))
					continue;
				let lastLane = builder.CreateOp(.LastActiveLane, predicator.mBlockMasks[header]);
				recipe.ReplaceAllUsesWith(builder.CreateOp(.ExtractLane, lastLane, value));
			}
		}
		for (let (block, mask) in predicator.mBlockMasks)
			blockMasks[block] = mask;
	}
}
