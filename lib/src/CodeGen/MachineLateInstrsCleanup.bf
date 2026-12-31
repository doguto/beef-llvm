// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineLateInstrsCleanup.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Removes instructions that set a register to a constant or an address that it has already, which come from frame indices above all.
class MachineLateInstrsCleanup
{
	/// What is known at the end of a block.
	class BlockInfo
	{
		/// The instruction that a register has its value from.
		public Dictionary<MCRegister, MachineInstr> mDefs = new .() ~ delete _;
		/// Later instructions that kill the register.
		public Dictionary<MCRegister, List<MachineInstr>> mKills = new .() ~ DeleteDictionaryAndValues!(_);

		public bool HasIdentical(MCRegister register, MachineInstr inst) => mDefs.TryGetValue(register, let known) && known.IsIdenticalTo(inst);

		public void RemoveKills(MCRegister register)
		{
			if (mKills.GetAndRemove(register) case .Ok(let entry))
				delete entry.value;
		}
	}

	readonly MachineFunction mFunc;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MCRegister mFrameRegister;
	BlockInfo[] mInfos ~ DeleteContainerAndItems!(_);

	this(MachineFunction func)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mFrameRegister = mRegisterInfo.GetFrameRegister(func);
		mInfos = new .[func.NumBlockIDs];
		for (var info in ref mInfos)
			info = new .();
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || (func.FirstBlock == null))
			return;
		let cleanup = scope MachineLateInstrsCleanup(func);
		for (let block in GraphUtils.GetReversePostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
			cleanup.Visit(block);
	}

	/// Returns the register that gets a value which only depends on the instruction and the frame register, or 0.
	MCRegister GetCandidate(MachineInstr inst)
	{
		bool crossesStore = true;
		if (!inst.IsSafeToMove(ref crossesStore) || inst.IsImplicitDef || inst.IsInlineAsm)
			return 0;
		MCRegister result = 0;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			switch (operand.mKind)
			{
			case .Register:
				if (operand.IsDef)
				{
					if ((i != 0) || operand.IsImplicit || operand.IsDead || !operand.Reg.IsValid)
						return 0;
					result = operand.Reg.Physical;
				}
				else if (operand.Reg.IsValid && (operand.Reg.Physical != mFrameRegister))
					return 0;
			case .Immediate, .CImmediate, .FPImmediate, .ConstantPoolIndex, .Global, .ExternalSymbol:
			default: return 0;
			}
		}
		return result;
	}

	void Visit(MachineBasicBlock block)
	{
		let info = mInfos[block.mNumber];
		if (!block.mPredecessors.IsEmpty && !block.mIsEHPad && !block.mIsInlineAsmBrIndirectTarget)
		{
			for (let (register, def) in mInfos[block.mPredecessors[0].mNumber].mDefs)
			{
				bool isCommon = true;
				for (int i = 1; isCommon && (i < block.mPredecessors.Count); i++)
					isCommon = mInfos[block.mPredecessors[i].mNumber].HasIdentical(register, def);
				if (isCommon)
					info.mDefs[register] = def;
			}
		}

		let changed = scope List<MCRegister>();
		MachineInstr next = null;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.NextBundle;
			if (inst.ModifiesRegister(mFrameRegister, mRegisterInfo))
			{
				info.mDefs.Clear();
				for (let kills in info.mKills.Values)
					delete kills;
				info.mKills.Clear();
				continue;
			}
			let register = GetCandidate(inst);
			if ((register != 0) && info.HasIdentical(register, inst))
			{
				RemoveKills(register, block, scope .(mFunc.NumBlockIDs));
				inst.Erase();
				continue;
			}
			changed.Clear();
			for (let known in info.mDefs.Keys)
			{
				if (inst.ModifiesRegister(known, mRegisterInfo))
					changed.Add(known);
				else if (inst.KillsRegister(known, mRegisterInfo))
				{
					if (!info.mKills.TryGetValue(known, var kills))
						info.mKills[known] = kills = new .();
					kills.Add(inst);
				}
			}
			for (let known in changed)
			{
				info.mDefs.Remove(known);
				info.RemoveKills(known);
			}
			if (register != 0)
				info.mDefs[register] = inst;
		}
	}

	/// The register stays alive from its definition to the end of the block.
	void RemoveKills(MCRegister register, MachineBasicBlock block, BitVector visited)
	{
		visited.Add(block.mNumber);
		let info = mInfos[block.mNumber];
		if (info.mKills.TryGetValue(register, let kills))
		{
			for (let inst in kills)
				inst.ClearRegisterKills(register, mRegisterInfo);
		}
		if (info.mDefs[register].mParent == block)
			return;
		if (!block.IsLiveIn(register))
			block.AddLiveIn(register);
		for (let pred in block.mPredecessors)
		{
			if (!visited[pred.mNumber])
				RemoveKills(register, pred, visited);
		}
	}
}
