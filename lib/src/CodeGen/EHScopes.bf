// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/Analysis.cpp and llvm/lib/CodeGen/FuncletLayout.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Which blocks belong to which funclet or other scope of exception handling.
static class EHScopes
{
	static void CollectMembers(Dictionary<MachineBasicBlock, int32> membership, int32 scopeNumber, MachineBasicBlock first)
	{
		let worklist = scope List<MachineBasicBlock>() { first };
		while (!worklist.IsEmpty)
		{
			let visiting = worklist.PopBack();
			// Don't follow blocks which start new scopes.
			if (visiting.mIsEHPad && (visiting != first))
				continue;
			// Don't revisit blocks.
			if (!membership.TryAdd(visiting, scopeNumber))
				continue;
			// Returns are boundaries where scope transfer can occur, don't follow successors.
			if (visiting.IsEHScopeReturnBlock)
				continue;
			for (let successor in visiting.mSuccessors)
				worklist.Add(successor);
		}
	}

	/// Maps each block to the number of the block that its scope starts with. Empty for functions without such scopes. (getEHScopeMembership)
	public static void GetMembership(MachineFunction func, Dictionary<MachineBasicBlock, int32> membership)
	{
		membership.Clear();
		if (!func.mHasEHScopes)
			return;
		let entry = func.FirstBlock;
		let isSEH = EHPersonality.Classify(func.mSource.Personality).IsAsynchronous;
		let scopeBlocks = scope List<MachineBasicBlock>();
		let unreachable = scope List<MachineBasicBlock>();
		let catchPads = scope List<MachineBasicBlock>();
		let catchRetSuccessors = scope List<(MachineBasicBlock mBlock, int32 mScope)>();
		for (let block in func.Blocks)
		{
			if (block.mIsEHScopeEntry)
				scopeBlocks.Add(block);
			else if (isSEH && block.mIsEHPad)
				catchPads.Add(block);
			else if (block.mPredecessors.IsEmpty)
				unreachable.Add(block);
			// Catch pads are not scopes for SEH, so do not consider catchret to transfer control to another scope.
			let terminator = block.FirstTerminator;
			if ((terminator == null) || (terminator.Opcode != func.mInstrInfo.mCatchReturnOpcode))
				continue;
			catchRetSuccessors.Add((terminator[0].Block, (int32)(isSEH ? entry : terminator[1].Block).mNumber));
		}
		if (scopeBlocks.IsEmpty)
			return;
		let root = (int32)entry.mNumber;
		// Identify all the basic blocks reachable from the function entry. All blocks not part of a scope are in the parent function.
		CollectMembers(membership, root, entry);
		for (let block in unreachable)
			CollectMembers(membership, root, block);
		for (let block in scopeBlocks)
			CollectMembers(membership, (.)block.mNumber, block);
		// The catch pads of SEH aren't really scopes, handle them separately.
		for (let block in catchPads)
			CollectMembers(membership, root, block);
		for (let successor in catchRetSuccessors)
			CollectMembers(membership, successor.mScope, successor.mBlock);
		// Add any remaining blocks, which might not otherwise have been identified as unreachable (such as infinite loops).
		for (let block in func.Blocks)
		{
			if (!membership.ContainsKey(block))
				CollectMembers(membership, root, block);
		}
	}

	/// Puts the blocks of each funclet next to each other, behind the function itself.
	public static void RunFuncletLayout(MachineFunction func, MachinePassManager manager)
	{
		let membership = scope Dictionary<MachineBasicBlock, int32>();
		GetMembership(func, membership);
		if (membership.IsEmpty)
			return;
		// Blocks of the same funclet keep their order.
		let blocks = scope List<(MachineBasicBlock mBlock, int mIndex)>();
		for (let block in func.Blocks)
			blocks.Add((block, blocks.Count));
		blocks.Sort(scope (a, b) =>
			{
				let order = membership[a.mBlock] <=> membership[b.mBlock];
				return (order != 0) ? order : a.mIndex <=> b.mIndex;
			});
		for (let entry in blocks)
			func.MoveBlock(entry.mBlock, null);
	}
}
