// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86AvoidStoreForwardingBlocks.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Splits copies through vector registers that read what a smaller store has just written, as the processor cannot forward that store to such a load.
class X86AvoidStoreForwardingBlocks
{
	/// How many instructions above a load can matter.
	const int cInspectionLimit = 20;
	/// Families with a number of at least this have 256 bits, and the one with half of them is 7 places before.
	const int cFirstWide = 8;

	/// Loads and stores that belong together: unaligned load, aligned load, unaligned store, aligned store.
	static readonly uint16[?][4] cFamilies = .(
		.(X86.MOVUPSrm, X86.MOVAPSrm, X86.MOVUPSmr, X86.MOVAPSmr),
		.(X86.VMOVUPSrm, X86.VMOVAPSrm, X86.VMOVUPSmr, X86.VMOVAPSmr),
		.(X86.VMOVUPDrm, X86.VMOVAPDrm, X86.VMOVUPDmr, X86.VMOVAPDmr),
		.(X86.VMOVDQUrm, X86.VMOVDQArm, X86.VMOVDQUmr, X86.VMOVDQAmr),
		.(X86.VMOVUPSZ128rm, X86.VMOVAPSZ128rm, X86.VMOVUPSZ128mr, X86.VMOVAPSZ128mr),
		.(X86.VMOVUPDZ128rm, X86.VMOVAPDZ128rm, X86.VMOVUPDZ128mr, X86.VMOVAPDZ128mr),
		.(X86.VMOVDQU64Z128rm, X86.VMOVDQA64Z128rm, X86.VMOVDQU64Z128mr, X86.VMOVDQA64Z128mr),
		.(X86.VMOVDQU32Z128rm, X86.VMOVDQA32Z128rm, X86.VMOVDQU32Z128mr, X86.VMOVDQA32Z128mr),
		.(X86.VMOVUPSYrm, X86.VMOVAPSYrm, X86.VMOVUPSYmr, X86.VMOVAPSYmr),
		.(X86.VMOVUPDYrm, X86.VMOVAPDYrm, X86.VMOVUPDYmr, X86.VMOVAPDYmr),
		.(X86.VMOVDQUYrm, X86.VMOVDQAYrm, X86.VMOVDQUYmr, X86.VMOVDQAYmr),
		.(X86.VMOVUPSZ256rm, X86.VMOVAPSZ256rm, X86.VMOVUPSZ256mr, X86.VMOVAPSZ256mr),
		.(X86.VMOVUPDZ256rm, X86.VMOVAPDZ256rm, X86.VMOVUPDZ256mr, X86.VMOVAPDZ256mr),
		.(X86.VMOVDQU64Z256rm, X86.VMOVDQA64Z256rm, X86.VMOVDQU64Z256mr, X86.VMOVDQA64Z256mr),
		.(X86.VMOVDQU32Z256rm, X86.VMOVDQA32Z256rm, X86.VMOVDQU32Z256mr, X86.VMOVDQA32Z256mr));
	static readonly Dictionary<int, int> sLoads = new .() ~ delete _;
	static readonly Dictionary<int, int> sStores = new .() ~ delete _;

	static this()
	{
		for (int i < cFamilies.Count)
		{
			sLoads[cFamilies[i][0]] = i;
			sLoads[cFamilies[i][1]] = i;
			sStores[cFamilies[i][2]] = i;
			sStores[cFamilies[i][3]] = i;
		}
	}

	readonly MachineFunction mFunc;
	readonly MachinePassManager mManager;

	// For the current copy
	int mFamily;
	MachineInstr mLoad;
	MachineInstr mStore;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mManager = manager;
	}

	// Addresses

	static MachineOperand* GetAddress(MachineInstr inst, int part) =>
		&inst[X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc) + part];
	static int64 GetOffset(MachineInstr inst) => GetAddress(inst, X86.AddrDisp).Imm;

	/// Whether the address is a register or a slot plus a constant.
	static bool IsRelevant(MachineInstr inst)
	{
		let start = GetAddress(inst, X86.AddrBaseReg);
		return (start.IsFrameIndex || (start.IsReg && start.Reg.IsValid)) && GetAddress(inst, X86.AddrDisp).IsImm && (GetAddress(inst, X86.AddrScaleAmt).Imm == 1) &&
			!GetAddress(inst, X86.AddrIndexReg).Reg.IsValid && !GetAddress(inst, X86.AddrSegmentReg).Reg.IsValid;
	}

	static bool HasSameBase(MachineInstr a, MachineInstr b)
	{
		let first = GetAddress(a, X86.AddrBaseReg);
		let second = GetAddress(b, X86.AddrBaseReg);
		if (first.IsReg != second.IsReg)
			return false;
		return first.IsReg ? (first.Reg == second.Reg) : (first.Index == second.Index);
	}

	bool MayAlias(MachineMemOperand a, MachineMemOperand b)
	{
		if ((a.Value == null) || (b.Value == null))
			return true;
		// Offsets are not part of the locations, so these start with the lower one.
		let start = Math.Min(a.Offset, b.Offset);
		return !scope AAQuery(mManager.Aliases).IsNoAlias(.(a.Value, .Precise((.)((int64)a.Size.Value + a.Offset - start)), a.mAAInfo),
			.(b.Value, .Precise((.)((int64)b.Size.Value + b.Offset - start)), b.mAAInfo));
	}

	// Blockers

	/// Whether the instruction is a store that a load of a family can be too large for.
	static bool IsSmallStore(int opcode, int family)
	{
		switch (opcode)
		{
		case X86.MOV64mr, X86.MOV64mi32, X86.MOV32mr, X86.MOV32mi, X86.MOV16mr, X86.MOV16mi, X86.MOV8mr, X86.MOV8mi: return true;
		default:
			if (!sStores.TryGetValue(opcode, let store))
				return false;
			// The first family has no VEX prefix.
			return (family >= cFirstWide) && (store > 0) && (store < cFirstWide);
		}
	}

	/// Goes up from an instruction, or from the end of the block, up to a call or the limit. Returns how many instructions it has seen, or -1 after a call.
	static int AddAbove(MachineBasicBlock block, MachineInstr start, int limit, List<MachineInstr> result)
	{
		int count = 0;
		for (var inst = (start != null) ? start.PrevBundle : block.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.IsMetaInstruction)
				continue;
			if (++count >= limit)
				break;
			if (inst.mDesc.IsCall)
				return -1;
			result.Add(inst);
		}
		return count;
	}

	/// The parts that small stores write into what the load reads, by their offset from the base.
	void FindBlockers(List<(int64 mOffset, int64 mSize)> parts)
	{
		let candidates = scope List<MachineInstr>();
		let count = AddAbove(mLoad.mParent, mLoad, cInspectionLimit, candidates);
		if ((count >= 0) && (count < cInspectionLimit))
		{
			for (let pred in mLoad.mParent.mPredecessors)
				AddAbove(pred, null, cInspectionLimit - count, candidates);
		}
		let loadOffset = GetOffset(mLoad);
		for (let inst in candidates)
		{
			if (!IsSmallStore(inst.Opcode, mFamily) || !IsRelevant(inst) || !inst.HasOneMemOperand || !HasSameBase(mLoad, inst))
				continue;
			let offset = GetOffset(inst);
			let size = (int64)inst.MemOperands[0].Size.Value;
			if ((offset < loadOffset) || (offset > loadOffset + LoadSize - size))
				continue;
			// The smallest one of several at the same place counts.
			int place = 0;
			while ((place < parts.Count) && (parts[place].mOffset < offset))
				place++;
			if ((place == parts.Count) || (parts[place].mOffset != offset))
				parts.Insert(place, (offset, size));
			else if (parts[place].mSize > size)
				parts[place].mSize = size;
		}
		// Without those that contain a later one.
		int kept = 0;
		for (let part in parts)
		{
			while ((kept != 0) && (part.mOffset + part.mSize <= parts[kept - 1].mOffset + parts[kept - 1].mSize))
				kept--;
			parts[kept++] = part;
		}
		parts.Resize(kept);
	}

	int LoadSize => (mFamily >= cFirstWide) ? 32 : 16;

	// Copies

	void BuildCopy(int loadOpcode, int storeOpcode, int64 position, int size)
	{
		let block = mLoad.mParent;
		let register = mFunc.mRegInfo.CreateVirtual(mFunc.mInstrInfo.GetRegClass(mFunc.mInstrInfo.Get(loadOpcode), 0));
		MachineMemOperand GetPart(MachineInstr inst) => mFunc.CreateMemOperand(inst.MemOperands[0], position, .Scalar(size * 8));
		let load = mFunc.Build(block, mLoad, loadOpcode, mLoad.mDebugLoc).Def(register).Add(*GetAddress(mLoad, X86.AddrBaseReg)).Imm(1).Reg(.None)
			.Imm(GetOffset(mLoad) + position).Reg(.None);
		load.AddMemOperand(GetPart(mLoad), mFunc);
		let loadBase = GetAddress(load, X86.AddrBaseReg);
		if (loadBase.IsReg)
			loadBase.IsKill = false;

		// Right behind the load, loads and stores alternate.
		let place = IsRightBehind ? mLoad : mStore;
		let store = mFunc.Build(block, place, storeOpcode, place.mDebugLoc).Add(*GetAddress(mStore, X86.AddrBaseReg)).Imm(1).Reg(.None)
			.Imm(GetOffset(mStore) + position).Reg(.None).Reg(register);
		store.AddMemOperand(GetPart(mStore), mFunc);
		let storeBase = GetAddress(store, X86.AddrBaseReg);
		if (storeBase.IsReg)
			storeBase.IsKill = false;
		store[X86.AddrNumOperands].IsKill = mStore[X86.AddrNumOperands].IsKill;
	}

	/// Whether only debug instructions are between the load and the store.
	bool IsRightBehind
	{
		get
		{
			var previous = mStore.mPrev;
			while ((previous != null) && previous.IsDebugOrPseudoInstr)
				previous = previous.mPrev;
			return previous == mLoad;
		}
	}

	/// Copies some bytes, in parts that are as large as possible.
	void BuildCopies(int64 start, int64 size)
	{
		var position = start;
		let end = start + size;
		while (position < end)
		{
			let rest = end - position;
			int part;
			if ((rest >= 16) && (mFamily >= cFirstWide))
			{
				part = 16;
				BuildCopy(cFamilies[mFamily - 7][0], cFamilies[mFamily - 7][2], position, part);
			}
			else if (rest >= 8)
				BuildCopy(X86.MOV64rm, X86.MOV64mr, position, part = 8);
			else if (rest >= 4)
				BuildCopy(X86.MOV32rm, X86.MOV32mr, position, part = 4);
			else if (rest >= 2)
				BuildCopy(X86.MOV16rm, X86.MOV16mr, position, part = 2);
			else
				BuildCopy(X86.MOV8rm, X86.MOV8mr, position, part = 1);
			position += part;
		}
	}

	/// The last new load and store get the kill flags of the old ones.
	void UpdateKills()
	{
		let loadBase = GetAddress(mLoad, X86.AddrBaseReg);
		if (loadBase.IsReg)
			GetAddress(IsRightBehind ? mLoad.mPrev.mPrev : mLoad.mPrev, X86.AddrBaseReg).IsKill = loadBase.IsKill;
		let storeBase = GetAddress(mStore, X86.AddrBaseReg);
		if (storeBase.IsReg)
			GetAddress((IsRightBehind ? mLoad : mStore).mPrev, X86.AddrBaseReg).IsKill = storeBase.IsKill;
	}

	/// The store that is the only use of a load, if both only copy memory, or null.
	MachineInstr FindStore(MachineInstr load, int family)
	{
		let register = load[0].Reg;
		if (!mFunc.mRegInfo.HasOneUseNoDebug(register))
			return null;
		let store = mFunc.mRegInfo.UsesNoDebug(register).First.mParent;
		if (!sStores.TryGetValue(store.Opcode, let storeFamily))
			return null;
		if ((storeFamily != family) || (store.mParent != load.mParent) || !IsRelevant(load) || !IsRelevant(store) ||
			!load.HasOneMemOperand || !store.HasOneMemOperand || MayAlias(load.MemOperands[0], store.MemOperands[0]))
			return null;
		return store;
	}

	void Run()
	{
		let copies = scope List<(int mFamily, MachineInstr mLoad, MachineInstr mStore)>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!sLoads.TryGetValue(inst.Opcode, let family))
					continue;
				let store = FindStore(inst, family);
				if (store != null)
					copies.Add((family, inst, store));
			}
		}
		let parts = scope List<(int64 mOffset, int64 mSize)>();
		let removed = scope List<MachineInstr>();
		for (let copy in copies)
		{
			(mFamily, mLoad, mStore) = copy;
			parts.Clear();
			FindBlockers(parts);
			if (parts.IsEmpty)
				continue;
			let start = GetOffset(mLoad);
			int64 position = 0;
			for (let part in parts)
			{
				// Parts can overlap.
				let partStart = Math.Max(part.mOffset - start, position);
				let partEnd = part.mOffset - start + part.mSize;
				BuildCopies(position, partStart - position);
				BuildCopies(partStart, partEnd - partStart);
				position = partEnd;
			}
			BuildCopies(position, LoadSize - position);
			UpdateKills();
			removed.Add(mLoad);
			removed.Add(mStore);
		}
		// Not before, as an old store can be above another load.
		for (let inst in removed)
			inst.mParent.Erase(inst);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations && !CodeGenTuning.sDisableStoreForwardingBlocks && X86RegisterInfo.Of(func).mIs64Bit)
			scope X86AvoidStoreForwardingBlocks(func, manager).Run();
	}
}
