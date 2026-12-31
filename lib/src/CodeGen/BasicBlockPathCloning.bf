// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/BasicBlockPathCloning.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Copies the blocks on paths that the profile names, so that each copy only has one way in.
static class BasicBlockPathCloning
{
	/// The clone has the successors of the original, but no predecessors.
	static MachineBasicBlock CloneBlock(MachineBasicBlock original, int32 number)
	{
		let func = original.mFunc;
		let instrInfo = func.mInstrInfo;
		let clone = func.CreateBlock(original.mSource, .() { mBase = original.mUniqueID.Value.mBase, mClone = number });
		func.InsertBlock(clone);
		for (let inst in original.Instructions)
			instrInfo.Duplicate(clone, null, inst);
		for (int i < original.mSuccessors.Count)
			clone.CopySuccessor(original, i);
		// Technically, this is only needed for the last block of the path, but we do it for all clones for consistency.
		if (let next = original.GetFallThrough(false))
			instrInfo.InsertBranch(clone, next, null, .(), clone.FindBranchDebugLoc());
		return clone;
	}

	static bool IsValid(MachineFunction func, Dictionary<int32, MachineBasicBlock> blocks, List<int32> path)
	{
		bool Warn(StringView message)
		{
			Console.Error.WriteLine(scope $"warning: {message}");
			return false;
		}
		let name = func.mSource.Name;
		MachineBasicBlock previous = null;
		for (let number in path)
		{
			if (!blocks.TryGetValue(number, let block))
				return Warn(scope $"no block with id {number} in function {name}");
			if (previous != null)
			{
				if (!previous.IsSuccessor(block))
					return Warn(scope $"block #{number} is not a successor of block #{previous.mUniqueID.Value.mBase} in function {name}");
				for (let inst in block.Instructions)
				{
					// CFI instructions are marked as non-duplicable only because of Darwin, so we exclude them from this check.
					if (inst.IsNotDuplicable && (inst.Opcode != TargetOpcode.CFI_INSTRUCTION))
						return Warn(scope $"block #{number} has non-duplicable instructions in function {name}");
				}
				// Avoid cloning blocks which have their address taken since we can't rewire branches to those blocks as easily.
				if (block.mIsMachineBlockAddressTaken)
					return Warn(scope $"block #{number} has its machine block address taken in function {name}");
				if (block.mIsInlineAsmBrIndirectTarget)
					return Warn(scope $"block #{number} is a branch target of an 'asm goto' in function {name}");
			}
			if ((@number.Index != path.Count - 1) && !block.IsEmpty && block.mLast.IsIndirectBranch)
				return Warn(scope $"block #{number} has indirect branch and appears as the non-tail block of a path in function {name}");
			previous = block;
		}
		return true;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let machine = func.TargetMachine;
		if ((machine.mOptions.mBlockSections != .List) || BasicBlockSections.HasProfileMismatch(func))
			return;
		let profile = machine.GetBlockSectionsProfile(func.mSource.mModule).Get(func.mSource.Name);
		if ((profile == null) || profile.mClonePaths.IsEmpty)
			return;
		let blocks = scope Dictionary<int32, MachineBasicBlock>();
		for (let block in func.Blocks)
			blocks.TryAdd(block.mUniqueID.Value.mBase, block);
		let counts = scope Dictionary<int32, int32>();
		int32 CountClone(int32 number)
		{
			let count = counts.GetValueOrDefault(number) + 1;
			counts[number] = count;
			return count;
		}
		for (let path in profile.mClonePaths)
		{
			if (!IsValid(func, blocks, path))
			{
				// We still need to increment the number of clones so we can map to the cluster info correctly.
				for (let number in path)
					CountClone(number);
				continue;
			}
			MachineBasicBlock previous = null;
			for (let number in path)
			{
				let original = blocks[number];
				if (previous == null)
				{
					// The first block in the path is not cloned. We only need to make it branch to the next cloned block in the path. Here, we make its
					// fallthrough explicit so we can change it later.
					if (let next = original.GetFallThrough(false))
						func.mInstrInfo.InsertBranch(original, next, null, .(), original.FindBranchDebugLoc());
					previous = original;
					continue;
				}
				let clone = CloneBlock(original, CountClone(number));
				previous.ReplaceUsesOfBlockWith(original, clone);
				for (let liveIn in original.mLiveIns)
					clone.mLiveIns.Add(liveIn);
				previous = clone;
			}
		}
	}
}
