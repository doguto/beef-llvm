// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what moves operands between registers and memory in llvm/lib/Target/X86/X86InstrInfo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// The memory operands that load or store, without the other half of what does both.
	static void ExtractMemOperands(MachineInstr inst, MachineFunction func, bool isLoad, List<MachineMemOperand> result) =>
		ExtractMemOperands(inst.MemOperands, func, isLoad, result);

	static void ExtractMemOperands(Span<MachineMemOperand> all, MachineFunction func, bool isLoad, List<MachineMemOperand> result)
	{
		for (let memory in all)
		{
			if (!(isLoad ? memory.IsLoad : memory.IsStore))
				continue;
			if (!(isLoad ? memory.IsStore : memory.IsLoad))
				result.Add(memory);
			else
				result.Add(func.CreateMemOperand(memory, memory.mFlags & ~(isLoad ? MachineMemOperand.Flags.Store : .Load)));
		}
	}

	/// The instruction that fills a register of a class with one element.
	static int GetBroadcastOpcode(X86FoldTableEntry entry, TargetRegisterClass regClass)
	{
		let bits = regClass.mSpillSize;
		int Pick(int of128, int of256, int of512) => (bits == 128) ? of128 : (bits == 256) ? of256 : of512;
		Runtime.Assert((bits == 128) || (bits == 256) || (bits == 512));
		switch (entry.mFlags & X86FoldTables.cBroadcastMask)
		{
		case X86FoldTables.cBroadcastW, X86FoldTables.cBroadcastSH:
			return Pick(X86.VPBROADCASTWZ128rm, X86.VPBROADCASTWZ256rm, X86.VPBROADCASTWZrm);
		case X86FoldTables.cBroadcastD:
			return Pick(X86.VPBROADCASTDZ128rm, X86.VPBROADCASTDZ256rm, X86.VPBROADCASTDZrm);
		case X86FoldTables.cBroadcastQ:
			return Pick(X86.VPBROADCASTQZ128rm, X86.VPBROADCASTQZ256rm, X86.VPBROADCASTQZrm);
		case X86FoldTables.cBroadcastSS:
			return Pick(X86.VBROADCASTSSZ128rm, X86.VBROADCASTSSZ256rm, X86.VBROADCASTSSZrm);
		case X86FoldTables.cBroadcastSD:
			return Pick(X86.VMOVDDUPZ128rm, X86.VBROADCASTSDZ256rm, X86.VBROADCASTSDZrm);
		default:
			Runtime.FatalError("Unexpected broadcast type!");
		}
	}

	/// The instruction that compares a register with itself in place of a comparison with 0, or -1.
	static int GetTestOpcode(int opcode)
	{
		switch (opcode)
		{
		case X86.CMP64ri32:
			return X86.TEST64rr;
		case X86.CMP32ri:
			return X86.TEST32rr;
		case X86.CMP16ri:
			return X86.TEST16rr;
		case X86.CMP8ri:
			return X86.TEST8rr;
		default:
			return -1;
		}
	}

	public override int GetOpcodeAfterMemoryUnfold(int opcode, bool unfoldsLoad, bool unfoldsStore, out int loadIndex)
	{
		loadIndex = 0;
		if (!X86FoldTables.FindUnfolded(opcode, let entry) || (unfoldsLoad && !entry.FoldsLoad) || (unfoldsStore && !entry.FoldsStore))
			return 0;
		loadIndex = entry.Index;
		return entry.mOpcode;
	}

	bool IsAlignedFor(List<MachineMemOperand> memory, TargetRegisterClass regClass) =>
		!memory.IsEmpty && (memory[0].Align >= (uint64)Math.Max(regClass.mSpillSize / 8, 16));

	public override bool UnfoldMemoryOperand(MachineFunction func, MachineInstr inst, Register register, bool unfoldLoad, bool unfoldStore, List<MachineInstr> added)
	{
		if (!X86FoldTables.FindUnfolded(inst.Opcode, let entry) || (unfoldLoad && !entry.FoldsLoad) || (unfoldStore && !entry.FoldsStore))
			return false;
		let index = entry.Index;
		let desc = Get(entry.mOpcode);
		let regClass = GetRegClass(desc, index);
		// Without a memory operand nothing is known about the alignment, and unaligned loads are slow on some processors.
		if (!inst.HasOneMemOperand && (regClass == Class(X86RegClass.VR128)) && mSubtarget.IsUnalignedMem16Slow)
			return false;
		let address = scope List<MachineOperand>();
		let before = scope List<MachineOperand>();
		let after = scope List<MachineOperand>();
		let implicits = scope List<MachineOperand>();
		for (int i < inst.NumOperands)
		{
			let operand = inst[i];
			if ((i >= index) && (i < index + X86.AddrNumOperands))
				address.Add(operand);
			else if (operand.IsReg && operand.IsImplicit)
				implicits.Add(operand);
			else if (i < index)
				before.Add(operand);
			else
				after.Add(operand);
		}
		if (unfoldLoad)
		{
			let memory = ExtractMemOperands(inst, func, true, .. scope .());
			let opcode = entry.IsBroadcast ? GetBroadcastOpcode(entry, regClass) : GetLoadStoreOpcode(register, regClass, IsAlignedFor(memory, regClass), true);
			let load = func.CreateInstr(opcode).Def(register);
			for (var operand in address)
			{
				// The store needs the address after that.
				if (unfoldStore && operand.IsReg)
					operand.IsKill = false;
				load.Add(operand);
			}
			load.SetMemOperands(memory, func);
			added.Add(load);
		}
		var data = new MachineInstr(desc, false, inst.mDebugLoc);
		if (entry.FoldsStore)
			data.Def(register);
		for (let operand in before)
			data.Add(operand);
		if (entry.FoldsLoad)
			data.Use(register);
		for (let operand in after)
			data.Add(operand);
		for (let operand in implicits)
			data.Add(.Reg(operand.Reg, .Implicit | (operand.IsDef ? .Define : .None) | Kill(operand.IsKill) | Dead(operand.IsDead) | Undef(operand.IsUndef)));
		// Change CMP32ri r, 0 back to TEST32rr r, r, and so on.
		let test = GetTestOpcode(data.Opcode);
		if ((test >= 0) && data[1].IsImm && (data[1].Imm == 0))
		{
			data.mDesc = Get(test);
			data[1].ChangeToRegister(data[0].Reg, .None);
		}
		added.Add(data);
		if (unfoldStore)
		{
			let storeClass = GetRegClass(desc, 0);
			let memory = ExtractMemOperands(inst, func, false, .. scope .());
			let store = func.CreateInstr(GetLoadStoreOpcode(register, storeClass, IsAlignedFor(memory, storeClass), false));
			for (let operand in address)
				store.Add(operand);
			store.Use(register, .Kill);
			store.SetMemOperands(memory, func);
			added.Add(store);
		}
		return true;
	}

	static EVT FirstType(TargetRegisterClass regClass) => Enum.Parse<MVT>(regClass.mTypes[0]).Value;

	/// The same for a node that the scheduler wants to split.
	public override bool UnfoldMemoryOperand(SelectionDAG dag, SDNode node, List<SDNode> newNodes)
	{
		if (!node.IsMachineOpcode)
			return false;
		if (!X86FoldTables.FindUnfolded(node.MachineOpcode, let entry))
			return false;
		int opcode = entry.mOpcode;
		let desc = Get(opcode);
		let regClass = GetRegClass(desc, entry.Index);
		let index = entry.Index - desc.mNumDefs;
		let address = scope List<SDValue>();
		let operands = scope List<SDValue>();
		let after = scope List<SDValue>();
		let count = node.NumOperands;
		for (int i < count - 1)
		{
			if ((i >= index) && (i < index + X86.AddrNumOperands))
				address.Add(node[i]);
			else
				((i < index) ? operands : after).Add(node[i]);
		}
		let chain = node[count - 1];
		address.Add(chain);
		SDLoc loc = node;
		let all = node.mMemOperands;
		// Without a memory operand nothing is known about the alignment, and unaligned loads are slow on some processors.
		bool IsSlow(List<MachineMemOperand> memory) => memory.IsEmpty && (regClass == Class(X86RegClass.VR128)) && mSubtarget.IsUnalignedMem16Slow;

		if (entry.FoldsLoad)
		{
			let memory = ExtractMemOperands(all, dag.mMF, true, .. scope .());
			if (IsSlow(memory))
				return false;
			let loadOpcode = entry.IsBroadcast ? GetBroadcastOpcode(entry, regClass) : GetLoadStoreOpcode(default, regClass, IsAlignedFor(memory, regClass), true);
			let load = dag.GetMachineNode(loadOpcode, loc, FirstType(regClass), MVT.Other, address);
			newNodes.Add(load);
			dag.SetNodeMemRefs(load, memory);
			operands.Add(.(load, 0));
		}
		operands.AddRange(after);

		let types = scope List<EVT>();
		if (desc.mNumDefs > 0)
			types.Add(FirstType(GetRegClass(desc, 0)));
		for (int i < node.NumValues)
		{
			let type = node.GetType(i);
			if ((type != MVT.Other) && (i >= desc.mNumDefs))
				types.Add(type);
		}
		// Change CMP32ri r, 0 back to TEST32rr r, r, and so on.
		let test = GetTestOpcode(opcode);
		if ((test >= 0) && SDPattern.IsNullConstant(operands[1]))
		{
			opcode = test;
			operands[1] = operands[0];
		}
		let data = dag.GetMachineNode(opcode, loc, dag.GetVTList(types), operands);
		newNodes.Add(data);

		if (entry.FoldsStore)
		{
			address.PopBack();
			address.Add(.(data, 0));
			address.Add(chain);
			let memory = ExtractMemOperands(all, dag.mMF, false, .. scope .());
			if (IsSlow(memory))
				return false;
			let storeOpcode = GetLoadStoreOpcode(default, GetRegClass(desc, 0), IsAlignedFor(memory, regClass), false);
			let store = dag.GetMachineNode(storeOpcode, loc, MVT.Other, address);
			newNodes.Add(store);
			dag.SetNodeMemRefs(store, memory);
		}
		return true;
	}
}
