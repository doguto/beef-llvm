// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineDominators.h and llvm/include/llvm/CodeGen/MachinePostDominators.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

typealias MachineDomTreeNode = DomTreeNode<MachineBasicBlock>;

class MachineDominatorTree : GenericDomTree<MachineBasicBlock>
{
	public this(MachineFunction func, bool isPostDom = false) : base(isPostDom)
	{
		let blocks = scope List<MachineBasicBlock>();
		for (let block in func.Blocks)
			blocks.Add(block);
		Calculate(blocks);
	}

	/// Whether an instruction comes before another one on all paths to that.
	public bool Dominates(MachineInstr a, MachineInstr b)
	{
		if (a.mParent != b.mParent)
			return Dominates(a.mParent, b.mParent);
		for (var inst = a.mParent.mFirst; ; inst = inst.mNext)
		{
			if (inst == a)
				return true;
			if (inst == b)
				return false;
		}
	}
}

class MachinePostDominatorTree : MachineDominatorTree
{
	public this(MachineFunction func) : base(func, true)
	{
	}
}
