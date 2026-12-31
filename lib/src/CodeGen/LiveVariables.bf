// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/LiveVariables.h and llvm/lib/CodeGen/LiveVariables.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Where values of virtual registers end, found while each still has one definition. Sets the kill and dead flags of the operands of
/// all registers, where physical ones are only followed within a block.
class LiveVariables
{
	public class VarInfo
	{
		/// Blocks, by number, through which the value is live. Neither that of the definition nor those of the last uses are among them.
		public SparseBitVector mAliveBlocks = new .() ~ delete _;
		/// The last use in each block in which the value ends, or the definition if nobody reads it.
		public List<MachineInstr> mKills = new .() ~ delete _;

		public bool RemoveKill(MachineInstr inst)
		{
			let index = mKills.IndexOf(inst);
			if (index < 0)
				return false;
			mKills.RemoveAt(index);
			return true;
		}

		public MachineInstr FindKill(MachineBasicBlock block)
		{
			for (let inst in mKills)
			{
				if (inst.mParent == block)
					return inst;
			}
			return null;
		}

		/// Whether the value comes into the block. The definition is that of the register.
		public bool IsLiveIn(MachineBasicBlock block, MachineInstr definition)
		{
			if (mAliveBlocks.Contains(block.mNumber))
				return true;
			if ((definition != null) && (definition.mParent == block))
				return false;
			return FindKill(block) != null;
		}
	}

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetRegisterInfo mRegisterInfo;
	List<VarInfo> mInfos = new .() ~ DeleteContainerAndItems!(_);

	// While analyzing. The last definition and use of each physical register so far in the block; at most one is set.
	MachineInstr[] mPhysDef ~ delete _;
	MachineInstr[] mPhysUse ~ delete _;
	/// Registers that PHI instructions read at the end of each block.
	List<Register>[] mPHIUses;
	/// Position in the block.
	Dictionary<MachineInstr, int32> mDistance = new .() ~ delete _;
	List<MachineBasicBlock> mWork = new .() ~ delete _;
	List<Register> mUseRegs = new .() ~ delete _;
	List<Register> mDefRegs = new .() ~ delete _;
	List<Register> mPhysDefs = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		Analyze();
	}

	public VarInfo this[Register register]
	{
		get
		{
			let index = register.VirtualIndex;
			while (mInfos.Count <= index)
				mInfos.Add(new .());
			return mInfos[index];
		}
	}

	void MarkAliveInBlock(VarInfo info, MachineBasicBlock defBlock, MachineBasicBlock block)
	{
		mWork.Add(block);
		while (!mWork.IsEmpty)
		{
			let current = mWork.PopBack();
			// The value does not end here any more.
			for (int i < info.mKills.Count)
			{
				if (info.mKills[i].mParent == current)
				{
					info.mKills.RemoveAt(i);
					break;
				}
			}
			if ((current == defBlock) || info.mAliveBlocks.Contains(current.mNumber))
				continue;
			info.mAliveBlocks.Add(current.mNumber);
			Runtime.Assert(!current.IsEntry, "cannot find the definition that reaches a use");
			for (int i = current.mPredecessors.Count - 1; i >= 0; i--)
				mWork.Add(current.mPredecessors[i]);
		}
	}

	void HandleVirtualUse(Register register, MachineBasicBlock block, MachineInstr inst)
	{
		let info = this[register];
		if (!info.mKills.IsEmpty && (info.mKills.Back.mParent == block))
		{
			info.mKills.Back = inst;
			return;
		}
		let defBlock = mRegInfo.GetVirtualDef(register).mParent;
		// In the block of the definition only a PHI around a loop comes here, and the value does not end there.
		if (block == defBlock)
			return;
		if (!info.mAliveBlocks.Contains(block.mNumber))
			info.mKills.Add(inst);
		for (let pred in block.mPredecessors)
			MarkAliveInBlock(info, defBlock, pred);
	}

	/// The last instruction that defines a part of a register.
	MachineInstr FindLastPartialDef(MCRegister register)
	{
		int lastDistance = 0;
		MachineInstr last = null;
		for (let part in mRegisterInfo.SubRegs(register))
		{
			let def = mPhysDef[part];
			if ((def != null) && (mDistance[def] > lastDistance))
			{
				last = def;
				lastDistance = mDistance[def];
			}
		}
		return last;
	}

	void HandlePhysicalUse(MCRegister register, MachineInstr inst)
	{
		let lastDef = mPhysDef[register];
		if (mPhysUse[register] == null)
		{
			// The instruction that defined the last part, or a larger register, now defines this one too.
			if (lastDef == null)
				FindLastPartialDef(register)?.ImplicitDef(register);
			else if (lastDef.FindDef(register, null) < 0)
				lastDef.ImplicitDef(register);
		}
		mPhysUse[register] = inst;
		for (let part in mRegisterInfo.SubRegs(register))
			mPhysUse[part] = inst;
	}

	/// The last instruction that has to do with a register or a part of it.
	MachineInstr FindLastReference(MCRegister register)
	{
		let lastDef = mPhysDef[register];
		var last = mPhysUse[register] ?? lastDef;
		if (last == null)
			return null;
		int lastDistance = mDistance[last];
		for (let part in mRegisterInfo.SubRegs(register))
		{
			let def = mPhysDef[part];
			if ((def != null) && (def != lastDef))
				continue;
			let use = mPhysUse[part];
			if ((use != null) && (mDistance[use] > lastDistance))
			{
				lastDistance = mDistance[use];
				last = use;
			}
		}
		return last;
	}

	/// The value of a physical register ends in front of an instruction, or of the end of the block if inst is null.
	void HandlePhysicalKill(MCRegister register, MachineInstr inst)
	{
		let lastDef = mPhysDef[register];
		let lastUse = mPhysUse[register];
		if ((lastDef == null) && (lastUse == null))
			return;
		var last = lastUse ?? lastDef;
		int lastDistance = mDistance[last];
		// The last instruction that defines a part of it on its own.
		MachineInstr lastPartDef = null;
		int lastPartDistance = 0;
		let usedParts = scope List<MCRegister>(16);
		let parts = mRegisterInfo.SubRegs(register);
		for (let part in parts)
		{
			let def = mPhysDef[part];
			if ((def != null) && (def != lastDef))
			{
				if (mDistance[def] > lastPartDistance)
				{
					lastPartDistance = mDistance[def];
					lastPartDef = def;
				}
				continue;
			}
			let use = mPhysUse[part];
			if (use != null)
			{
				usedParts.Add(part);
				usedParts.AddRange(mRegisterInfo.SubRegs(part));
				if (mDistance[use] > lastDistance)
				{
					lastDistance = mDistance[use];
					last = use;
				}
			}
		}
		if (lastUse == null)
		{
			// Only parts are used, so the definition is dead and defines these parts:
			//   dead EAX = op, implicit-def AL
			//   = op killed AL
			lastDef.AddRegisterDead(register, mRegisterInfo, true);
			for (let part in parts)
			{
				if (!usedParts.Contains(part))
					continue;
				if ((mPhysDef[part] != lastDef) || (lastDef.FindDef(part, null) < 0))
					lastDef.ImplicitDef(part);
				let lastPart = FindLastReference(part);
				if (lastPart != null)
					lastPart.AddRegisterKilled(part, mRegisterInfo, true);
				else
				{
					last.AddRegisterKilled(part, mRegisterInfo, true);
					mPhysUse[part] = last;
					for (let inner in mRegisterInfo.SubRegs(part))
						mPhysUse[inner] = last;
				}
				for (let inner in mRegisterInfo.SubRegs(part))
				{
					for (int i = usedParts.Count - 1; i >= 0; i--)
					{
						if (usedParts[i] == inner)
							usedParts.RemoveAt(i);
					}
				}
			}
		}
		else if ((last == lastDef) && (last != inst))
		{
			// The last one that defines a part reads the rest of the register, to say that it is not dead before.
			if (lastPartDef != null)
				lastPartDef.Add(.Reg(register, .ImplicitKill));
			else
			{
				let index = last.FindDef(register, mRegisterInfo);
				let needsEarlyClobber = last[index].IsEarlyClobber && (last[index].Reg != register);
				last.AddRegisterDead(register, mRegisterInfo, true);
				if (needsEarlyClobber)
				{
					let added = last.FindDef(register, null);
					if (added >= 0)
						last[added].IsEarlyClobber = true;
				}
			}
		}
		else
			last.AddRegisterKilled(register, mRegisterInfo, true);
	}

	void HandleRegisterMask(uint8* mask)
	{
		for (int i = 1; i < mPhysDef.Count; i++)
		{
			let register = (MCRegister)i;
			if (((mPhysDef[i] == null) && (mPhysUse[i] == null)) || !MachineOperand.Clobbers(mask, register))
				continue;
			// Kill the largest register that is changed, which also ends its parts.
			var largest = register;
			for (let outer in mRegisterInfo.SuperRegs(register))
			{
				if ((outer < mPhysDef.Count) && ((mPhysDef[outer] != null) || (mPhysUse[outer] != null)) && MachineOperand.Clobbers(mask, outer))
					largest = outer;
			}
			HandlePhysicalKill(largest, null);
		}
	}

	void HandlePhysicalDef(MCRegister register, MachineInstr inst)
	{
		let parts = mRegisterInfo.SubRegs(register);
		// What was live before.
		let live = scope List<MCRegister>(16);
		if ((mPhysDef[register] != null) || (mPhysUse[register] != null))
			live.AddRange(parts);
		else
		{
			for (let part in parts)
			{
				// If a register of the hierarchy is live, all its parts are.
				if (live.Contains(part))
					continue;
				if ((mPhysDef[part] != null) || (mPhysUse[part] != null))
				{
					live.Add(part);
					live.AddRange(mRegisterInfo.SubRegs(part));
				}
			}
		}
		// Start from the largest piece, for those cases in which only a part of the register is used.
		HandlePhysicalKill(register, inst);
		for (let part in parts)
		{
			if (live.Contains(part))
				HandlePhysicalKill(part, inst);
		}
		if (inst != null)
			mPhysDefs.Add(register);
	}

	void UpdatePhysicalDefs(MachineInstr inst)
	{
		while (!mPhysDefs.IsEmpty)
		{
			let register = mPhysDefs.PopBack().Physical;
			mPhysDef[register] = inst;
			mPhysUse[register] = null;
			for (let part in mRegisterInfo.SubRegs(register))
			{
				mPhysDef[part] = inst;
				mPhysUse[part] = null;
			}
		}
	}

	void RunOnInstr(MachineInstr inst, MachineBasicBlock block)
	{
		mUseRegs.Clear();
		mDefRegs.Clear();
		// Uses of a PHI belong to the ends of the predecessors.
		let count = inst.IsPHI ? 1 : inst.NumOperands;
		bool hasMask = false;
		for (int i < count)
		{
			var operand = ref inst[i];
			if (operand.IsRegMask)
			{
				hasMask = true;
				continue;
			}
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg;
			if (operand.IsUse)
			{
				if (!mRegInfo.IsReserved(register))
					operand.IsKill = false;
				if (operand.ReadsReg)
					mUseRegs.Add(register);
			}
			else
			{
				if (register.IsPhysical && !mRegInfo.IsReserved(register))
					operand.IsDead = false;
				mDefRegs.Add(register);
			}
		}
		for (let register in mUseRegs)
		{
			if (register.IsVirtual)
				HandleVirtualUse(register, block, inst);
			else if (!mRegInfo.IsReserved(register))
				HandlePhysicalUse(register.Physical, inst);
		}
		if (hasMask)
		{
			// Handling may add operands to the instruction, which are at the end.
			for (int i < count)
			{
				if (inst[i].IsRegMask)
					HandleRegisterMask(inst[i].Mask);
			}
		}
		for (let register in mDefRegs)
		{
			if (register.IsVirtual)
			{
				let info = this[register];
				// Dead unless there is a use later.
				if (info.mAliveBlocks.IsEmpty)
					info.mKills.Add(inst);
			}
			else if (!mRegInfo.IsReserved(register))
				HandlePhysicalDef(register.Physical, inst);
		}
		UpdatePhysicalDefs(inst);
	}

	void RunOnBlock(MachineBasicBlock block)
	{
		mPhysDefs.Clear();
		mDistance.Clear();
		int32 distance = 0;
		for (let inst in block.Instructions)
		{
			if (inst.IsDebugOrPseudoInstr)
				continue;
			mDistance[inst] = distance++;
			RunOnInstr(inst, block);
		}
		let uses = mPHIUses[block.mNumber];
		if (uses != null)
		{
			for (let register in uses)
				MarkAliveInBlock(this[register], mRegInfo.GetVirtualDef(register).mParent, block);
		}
		// Only registers that cannot be allocated may be live from one block to the next, such as flags; landing pads get theirs from the unwinder.
		let liveOuts = scope List<MCRegister>();
		for (let successor in block.mSuccessors)
		{
			if (successor.mIsEHPad)
				continue;
			for (let liveIn in successor.mLiveIns)
			{
				if (!mRegisterInfo.IsInAllocatableClass(liveIn.mRegister))
					liveOuts.Add(liveIn.mRegister);
			}
		}
		for (int i < mPhysDef.Count)
		{
			if (((mPhysDef[i] != null) || (mPhysUse[i] != null)) && !liveOuts.Contains((.)i))
				HandlePhysicalDef((.)i, null);
		}
	}

	void Analyze()
	{
		Runtime.Assert(mFunc.Has(.IsSSA), "live variables need SSA form");
		let registerCount = mRegisterInfo.GetNumSupportedRegs(mFunc);
		mPhysDef = new .[registerCount];
		mPhysUse = new .[registerCount];
		mPHIUses = new .[mFunc.NumBlockIDs];
		for (let block in mFunc.Blocks)
		{
			for (let phi in block.PHIs)
			{
				for (int i = 1; i < phi.NumOperands; i += 2)
				{
					if (!phi[i].ReadsReg)
						continue;
					var list = ref mPHIUses[phi[i + 1].Block.mNumber];
					if (list == null)
						list = new .();
					list.Add(phi[i].Reg);
				}
			}
		}
		// Depth first, so that definitions come before uses.
		let visited = scope HashSet<MachineBasicBlock>();
		let stack = scope List<(MachineBasicBlock mBlock, int mNext)>();
		void Visit(MachineBasicBlock block)
		{
			if (!visited.Add(block))
				return;
			RunOnBlock(block);
			mPhysDef.SetAll(null);
			mPhysUse.SetAll(null);
			stack.Add((block, 0));
		}
		Visit(mFunc.FirstBlock);
		while (!stack.IsEmpty)
		{
			let (block, next) = stack.Back;
			if (next == block.mSuccessors.Count)
			{
				stack.PopBack();
				continue;
			}
			stack.Back.mNext++;
			Visit(block.mSuccessors[next]);
		}
		for (int i < mInfos.Count)
		{
			let register = Register.Virtual(i);
			for (let inst in mInfos[i].mKills)
			{
				if (inst == mRegInfo.GetVirtualDef(register))
					inst.AddRegisterDead(register, mRegisterInfo);
				else
					inst.AddRegisterKilled(register, mRegisterInfo);
			}
		}
		DeleteContainerAndItems!(mPHIUses);
		mPHIUses = null;
		DeleteAndNullify!(mPhysDef);
		DeleteAndNullify!(mPhysUse);
		mDistance.Clear();
	}

	/// Brings everything about a register with one definition up to date after changes of its uses.
	public void Recompute(Register register)
	{
		let info = this[register];
		info.mAliveBlocks.Clear();
		info.mKills.Clear();
		let def = mRegInfo.GetUniqueDef(register);
		let defBlock = def.mParent;
		// Blocks at whose end the value is live.
		let work = scope List<MachineBasicBlock>();
		let useBlocks = scope SparseBitVector();
		bool isUsed = false;
		for (let use in mRegInfo.UsesNoDebug(register))
		{
			use.IsKill = false;
			if (!use.ReadsReg)
				continue;
			isUsed = true;
			let user = use.mParent;
			useBlocks.Add(user.mParent.mNumber);
			if (user.IsPHI)
				work.Add(user[user.IndexOf(use) + 1].Block);
			else if (user.mParent != defBlock)
				work.AddRange(user.mParent.mPredecessors);
		}
		if (!isUsed)
		{
			info.mKills.Add(def);
			def.AddRegisterDead(register, null);
			return;
		}
		def.ClearRegisterDeads(register);
		bool isLiveOutOfDefBlock = false;
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (block == defBlock)
			{
				isLiveOutOfDefBlock = true;
				continue;
			}
			if (info.mAliveBlocks.Contains(block.mNumber))
				continue;
			info.mAliveBlocks.Add(block.mNumber);
			work.AddRange(block.mPredecessors);
		}
		// The value ends in the blocks that use it and at whose end it is not live.
		for (let number in useBlocks)
		{
			if (info.mAliveBlocks.Contains(number))
				continue;
			let block = mFunc.GetBlock(number);
			if ((block == defBlock) && isLiveOutOfDefBlock)
				continue;
			for (var inst = block.LastBundle; (inst != null) && !inst.IsPHI; inst = inst.PrevBundle)
			{
				if (!inst.IsDebugOrPseudoInstr && inst.ReadsVirtual(register))
				{
					inst.AddRegisterKilled(register, null);
					info.mKills.Add(inst);
					break;
				}
			}
		}
	}

	public void ReplaceKill(Register register, MachineInstr old, MachineInstr added)
	{
		for (var inst in ref this[register].mKills)
		{
			if (inst == old)
				inst = added;
		}
	}

	public void AddKilled(Register register, MachineInstr inst, bool addIfNotFound = false)
	{
		if (inst.AddRegisterKilled(register, mRegisterInfo, addIfNotFound))
			this[register].mKills.Add(inst);
	}

	public void AddDead(Register register, MachineInstr inst, bool addIfNotFound = false)
	{
		if (inst.AddRegisterDead(register, mRegisterInfo, addIfNotFound))
			this[register].mKills.Add(inst);
	}

	/// Returns false if the register does not end at the instruction.
	public bool RemoveKilled(Register register, MachineInstr inst)
	{
		if (!this[register].RemoveKill(inst))
			return false;
		for (var operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsKill && (operand.Reg == register))
			{
				operand.IsKill = false;
				return true;
			}
		}
		Runtime.FatalError("the register is not used by this instruction");
	}

	public bool RemoveDead(Register register, MachineInstr inst)
	{
		if (!this[register].RemoveKill(inst))
			return false;
		for (var operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && (operand.Reg == register))
			{
				operand.IsDead = false;
				return true;
			}
		}
		Runtime.FatalError("the register is not defined by this instruction");
	}

	/// Nothing ends at the instruction any more.
	public void RemoveAllKilled(MachineInstr inst)
	{
		for (var operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsKill)
				continue;
			operand.IsKill = false;
			if (operand.Reg.IsVirtual)
			{
				let removed = this[operand.Reg].RemoveKill(inst);
				Runtime.Assert(removed, "kill not in register's VarInfo?");
			}
		}
	}

	public bool IsLiveIn(Register register, MachineBasicBlock block) => this[register].IsLiveIn(block, mRegInfo.GetVirtualDef(register));

	/// Whether the value is live at the end of the block, without what PHI instructions in the successors read.
	public bool IsLiveOut(Register register, MachineBasicBlock block)
	{
		let info = this[register];
		for (let successor in block.mSuccessors)
		{
			if (info.mAliveBlocks.Contains(successor.mNumber) || (info.FindKill(successor) != null))
				return true;
		}
		return false;
	}

	/// A new block is on an edge to a successor. liveIns has the numbers of the virtual registers that come into each block, if known.
	public void AddBlock(MachineBasicBlock block, MachineBasicBlock successor, Span<SparseBitVector> liveIns = default)
	{
		for (let phi in successor.PHIs)
		{
			for (int i = 1; i < phi.NumOperands; i += 2)
			{
				if ((phi[i + 1].Block == block) && (liveIns.IsEmpty || phi[i].ReadsReg))
					this[phi[i].Reg].mAliveBlocks.Add(block.mNumber);
			}
		}
		if (!liveIns.IsEmpty)
		{
			for (let index in liveIns[successor.mNumber])
				this[.Virtual(index)].mAliveBlocks.Add(block.mNumber);
			return;
		}
		let defs = scope HashSet<Register>();
		let kills = scope HashSet<Register>();
		for (let inst in successor.Instructions)
		{
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsVirtual)
					continue;
				if (operand.IsDef)
					defs.Add(operand.Reg);
				else if (operand.IsKill && !inst.IsPHI)
					kills.Add(operand.Reg);
			}
		}
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (!defs.Contains(register) && (kills.Contains(register) || this[register].mAliveBlocks.Contains(successor.mNumber)))
				this[register].mAliveBlocks.Add(block.mNumber);
		}
	}
}
