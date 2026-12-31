// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineLoopInfo.h and llvm/lib/CodeGen/MachineLoopInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

class MachineLoop : GenericLoop<MachineBasicBlock>
{
	public this(MachineBasicBlock header) : base(header)
	{
	}

	public Self Parent => (Self)mParent;
	public bool Contains(MachineInstr inst) => Contains(inst.mParent);

	/// The metadata about the loop on the branches of the source that go back to the header, or null.
	public MDNode LoopID
	{
		get
		{
			MDNode id = null;
			for (let pred in Header.mPredecessors)
			{
				if (!Contains(pred))
					continue;
				let node = pred.mSource?.Terminator?.GetMetadata((.)MDKind.Loop);
				if ((node == null) || ((id != null) && (id != node)))
					return null;
				id = node;
			}
			return ((id != null) && !id.mOperands.IsEmpty && (id.mOperands[0] == id)) ? id : null;
		}
	}

	/// The first block of the loop in the order of the code, without gaps up to the header.
	public MachineBasicBlock TopBlock
	{
		get
		{
			var block = Header;
			while ((block.mPrev != null) && Contains(block.mPrev))
				block = block.mPrev;
			return block;
		}
	}

	public MachineBasicBlock BottomBlock
	{
		get
		{
			var block = Header;
			while ((block.mNext != null) && Contains(block.mNext))
				block = block.mNext;
			return block;
		}
	}

	/// The block that ends an iteration if it can leave the loop, or else the only one that can.
	public MachineBasicBlock ControlBlock
	{
		get
		{
			let latch = Latch;
			return (latch == null) ? null : IsExiting(latch) ? latch : ExitingBlock;
		}
	}

	/// The only predecessor from outside, if the header is its only successor.
	public MachineBasicBlock Preheader
	{
		get
		{
			let predecessor = Predecessor;
			return ((predecessor != null) && predecessor.IsLegalToHoistInto && (predecessor.mSuccessors.Count == 1)) ? predecessor : null;
		}
	}

	bool IsInvariantPhysReg(Register register, MachineFunction func)
	{
		if (func.mRegInfo.IsConstantPhysReg(register.Physical))
			return true;
		if (!func.mRegisterInfo.ShouldAnalyzePhysRegInLoops(register.Physical))
			return false;
		for (let def in func.mRegInfo.DefInstructions(register))
		{
			if (Contains(def))
				return false;
		}
		return true;
	}

	/// Whether all operands have the same values in all iterations.
	public bool IsInvariant(MachineInstr inst, Register excluded = .None)
	{
		let func = inst.Func;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid || (operand.Reg == excluded))
				continue;
			let register = operand.Reg;
			if (register.IsPhysical)
			{
				if (operand.IsUse)
				{
					if (!IsInvariantPhysReg(register, func) && !func.mRegisterInfo.IsCallerPreservedPhysReg(register.Physical, func) &&
						!func.mInstrInfo.IsIgnorableUse(operand))
						return false;
					continue;
				}
				if (!operand.IsDead || Header.IsLiveIn(register.Physical))
					return false;
			}
			if (!operand.ReadsReg)
				continue;
			if (Contains(func.mRegInfo.GetVirtualDef(register)))
				return false;
		}
		return true;
	}
}

class MachineLoopInfo : GenericLoopInfo<MachineBasicBlock, MachineLoop>
{
	static MachineLoop CreateLoop(MachineBasicBlock header) => new .(header);

	public this(MachineDominatorTree tree) : base(=> CreateLoop)
	{
		Analyze(tree);
	}

	/// The preheader, or a block in front of the header that also goes elsewhere if isSpeculative is set.
	public MachineBasicBlock FindPreheader(MachineLoop loop, bool isSpeculative = false, bool allowsOtherLoops = false)
	{
		let preheader = loop.Preheader;
		if ((preheader != null) || !isSpeculative)
			return preheader;
		let header = loop.Header, latch = loop.Latch;
		if ((header.mPredecessors.Count != 2) || header.HasAddressTaken)
			return null;
		MachineBasicBlock found = null;
		for (let pred in header.mPredecessors)
		{
			if (pred == latch)
				continue;
			if (found != null)
				return null;
			found = pred;
		}
		if (!allowsOtherLoops)
		{
			// It must not be in front of another loop as well.
			for (let successor in found.mSuccessors)
			{
				if ((successor != header) && IsLoopHeader(successor))
					return null;
			}
		}
		return found;
	}
}
