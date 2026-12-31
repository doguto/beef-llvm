// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/FixupStatepointCallerSaved.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Statepoint instruction in deopt parameters contains values which are meaningful to the runtime and should be able to be read at the moment the call returns. So
/// we can say that we need to encode the fact that these values are "late read" by runtime. If we could express this notion for register allocator it would produce
/// the right form for us. The need to fixup (i.e this pass) is specifically handling the fact that we cannot describe such a late read for the register allocator.
/// Register allocator may put the value on a register clobbered by the call. This pass forces the spill of such registers and replaces corresponding statepoint
/// operands to added spill slots.
class FixupStatepointCallerSaved
{
	/// Which slots were used for the statepoints before, to use them again.
	class SlotCache
	{
		class Line
		{
			public List<int> mSlots = new .() ~ delete _;
			/// The first slot that the current statepoint does not use yet.
			public int mIndex;
		}

		readonly MachineFunction mFunc;
		/// By the size.
		Dictionary<int, Line> mLines = new .() ~ DeleteDictionaryAndValues!(_);
		/// Slots of the landing pad.
		List<int> mReserved = new .() ~ delete _;
		/// Landing pad can be destination of several statepoints. Every register defined by such statepoints must be spilled to the same stack slot.
		Dictionary<MachineBasicBlock, List<(Register register, int slot)>> mPadSlots = new .() ~ DeleteDictionaryAndValues!(_);

		public this(MachineFunction func)
		{
			mFunc = func;
		}

		/// After this, all slots are available except for those that belong to registers of the landing pad.
		public void Reset(MachineBasicBlock pad)
		{
			for (let line in mLines.Values)
				line.mIndex = 0;
			mReserved.Clear();
			if ((pad != null) && mPadSlots.TryGetValue(pad, let slots))
			{
				for (let slot in slots)
					mReserved.Add(slot.slot);
			}
		}

		public int GetSlot(Register register, MachineBasicBlock pad)
		{
			List<(Register register, int slot)> padSlots = null;
			// Check if slot for Reg is already reserved at EHPad.
			if ((pad != null) && mPadSlots.TryGetValue(pad, out padSlots))
			{
				for (let slot in padSlots)
				{
					if (slot.register == register)
						return slot.slot;
				}
			}
			let size = SizeOf(mFunc, register);
			if (!mLines.TryGetValue(size, var line))
				mLines[size] = line = new .();
			while (line.mIndex < line.mSlots.Count)
			{
				let slot = line.mSlots[line.mIndex++];
				if (!mReserved.Contains(slot))
					return slot;
			}
			let slot = mFunc.mFrame.CreateSpillObject(size, (.)size);
			line.mSlots.Add(slot);
			line.mIndex++;
			// Remember assignment {Reg, FI} for EHPad
			if (pad != null)
			{
				if (padSlots == null)
					mPadSlots[pad] = padSlots = new .();
				padSlots.Add((register, slot));
			}
			return slot;
		}
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly SlotCache mSlots ~ delete _;
	/// Keeps track of what reloads were inserted in landing pads.
	readonly List<(MachineBasicBlock pad, Register register, int slot)> mReloads = new .() ~ delete _;

	// The current statepoint

	MachineInstr mInst;
	/// If the statepoint is an invoke, its landing pad.
	MachineBasicBlock mPad;
	uint8* mMask;
	bool mAllowsPointersInCSR;
	readonly List<int> mOperandsToSpill = new .() ~ delete _;
	readonly List<(Register register, int slot)> mSpilled = new .() ~ delete _;
	readonly List<Register> mToReload = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mSlots = new .(func);
	}

	static int SizeOf(MachineFunction func, Register register) => func.mRegisterInfo.GetMinimalClass(register.Physical).mSpillSize / 8;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.mSource.mGC == null)
			return;
		let statepoints = scope List<MachineInstr>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode == TargetOpcode.STATEPOINT)
					statepoints.Add(inst);
			}
		}
		if (statepoints.IsEmpty)
			return;
		let options = func.TargetMachine.mOptions;
		let pass = scope FixupStatepointCallerSaved(func);
		pass.mAllowsPointersInCSR = options.mPassGCPointersInCSR;
		for (let inst in statepoints)
		{
			if (options.mMaxCSRStatepoints.HasValue && (@inst.Index + 1 >= options.mMaxCSRStatepoints.Value))
				pass.mAllowsPointersInCSR = false;
			pass.Process(inst);
		}
	}

	void Process(MachineInstr inst)
	{
		mInst = inst;
		let opers = StatepointOpers(inst);
		// Do nothing for LiveIn, it supports all registers.
		if ((opers.Flags & StatepointFlags.cDeoptLiveIn) != 0)
			return;
		mMask = mRegisterInfo.GetCallPreservedMask(mFunc, opers.CallConv);
		mPad = FindPad();
		mSlots.Reset(mPad);
		mOperandsToSpill.Clear();
		mSpilled.Clear();
		mToReload.Clear();
		if (!FindRegistersToSpill())
			return;
		SpillRegisters();
		InsertReloads(Rewrite());
	}

	MachineBasicBlock FindPad()
	{
		// Invoke statepoint must be last one in block.
		for (var next = mInst.mNext; next != null; next = next.mNext)
		{
			if (next.Opcode == TargetOpcode.STATEPOINT)
				return null;
		}
		for (let successor in mInst.mParent.mSuccessors)
		{
			if (successor.mIsEHPad)
				return successor;
		}
		return null;
	}

	bool IsCalleeSaved(Register register) => !MachineOperand.Clobbers(mMask, register.Physical);

	int FindSpilled(Register register)
	{
		for (int i < mSpilled.Count)
		{
			if (mSpilled[i].register == register)
				return i;
		}
		return -1;
	}

	/// Iterates over statepoint meta args to find caller saver registers. Returns whether there are some.
	bool FindRegistersToSpill()
	{
		// All GC pointer operands assigned to registers produce new value. Since they're tied to their defs, it is enough to collect def registers.
		let defCount = mInst.NumExplicitDefs;
		bool IsRelocated(Register register)
		{
			for (int i < defCount)
			{
				if (mInst[i].Reg == register)
					return true;
			}
			return false;
		}
		for (int i = StatepointOpers(mInst).VariableIndex; i < mInst.NumOperands; i++)
		{
			let operand = ref mInst[i];
			if (!operand.IsReg || operand.IsImplicit || operand.IsUndef)
				continue;
			let register = operand.Reg;
			if (IsCalleeSaved(register) && (mAllowsPointersInCSR || !IsRelocated(register)))
				continue;
			if (FindSpilled(register) < 0)
				mSpilled.Add((register, 0));
			mOperandsToSpill.Add(i);
		}
		return !mSpilled.IsEmpty;
	}

	/// Try to eliminate redundant copy to register which we're going to spill, i.e. try to change "X = COPY Y; SPILL X" to "SPILL Y". If there are no uses of X
	/// between copy and STATEPOINT, that COPY may be eliminated. before is where the spill goes. Returns the register to spill.
	Register PropagateCopy(Register register, ref MachineInstr before, ref bool isKill)
	{
		// First check if statepoint itself uses Reg in non-meta operands.
		let use = mInst.FindUse(register, mRegisterInfo);
		if ((use >= 0) && (use < StatepointOpers(mInst).DeoptCountIndex))
		{
			isKill = false;
			return register;
		}
		MachineInstr def = null;
		bool isUsed = false;
		for (var inst = mInst.PrevBundle; inst != null; inst = inst.PrevBundle)
		{
			isUsed |= inst.ReadsRegister(register, mRegisterInfo);
			if (inst.ModifiesRegister(register, mRegisterInfo))
			{
				def = inst;
				break;
			}
		}
		if ((def == null) || !mInstrInfo.IsCopyInstr(def) || (def[0].Reg != register))
			return register;
		let source = def[1].Reg;
		if (SizeOf(mFunc, register) != SizeOf(mFunc, source))
			return register;
		// Insert spill immediately after Def
		before = def.NextBundle;
		isKill = def[1].IsKill;
		// There can't be any uses after STATEPOINT, so we can eliminate Def.
		if (!isUsed)
			def.Erase();
		// COPY will remain in place, spill will be inserted *after* it, so it is not a kill of source anymore.
		else if (isKill)
			def[1].IsKill = false;
		return source;
	}

	/// Spill all caller saved registers right before statepoint instruction. Remember frame index where register is spilled.
	void SpillRegisters()
	{
		for (var spilled in ref mSpilled)
		{
			spilled.slot = mSlots.GetSlot(spilled.register, mPad);
			bool isKill = true;
			var before = mInst;
			let register = PropagateCopy(spilled.register, ref before, ref isKill);
			mInstrInfo.StoreRegToStackSlot(mInst.mParent, before, register, isKill, spilled.slot, mRegisterInfo.GetMinimalClass(register.Physical), .None);
		}
	}

	void InsertReloads(MachineInstr statepoint)
	{
		let block = statepoint.mParent;
		let next = statepoint.NextBundle;
		for (let register in mToReload)
		{
			let slot = mSpilled[FindSpilled(register)].slot;
			let regClass = mRegisterInfo.GetMinimalClass(register.Physical);
			if (next != null)
				mInstrInfo.LoadRegFromStackSlot(block, next, register, slot, regClass, .None);
			else
				InsertReloadAtEnd(block, register, slot, regClass);
			if ((mPad == null) || mReloads.Contains((mPad, register, slot)))
				continue;
			mReloads.Add((mPad, register, slot));
			let place = mPad.SkipPHIsLabelsAndDebug(mPad.mFirst, register);
			if (place != null)
				mInstrInfo.LoadRegFromStackSlot(mPad, place, register, slot, regClass, .None);
			else
				InsertReloadAtEnd(mPad, register, slot, regClass);
		}
	}

	/// At the end of a block, upstream puts each reload directly behind what was the last instruction.
	void InsertReloadAtEnd(MachineBasicBlock block, Register register, int slot, TargetRegisterClass regClass) =>
		mInstrInfo.LoadRegFromStackSlot(block, null, register, slot, regClass, .None);

	/// Re-write statepoint machine instruction to replace caller saved operands with indirect memory location (frame index).
	MachineInstr Rewrite()
	{
		let result = new MachineInstr(mInst.mDesc, false, mInst.mDebugLoc);
		// New indices for the remaining defs, or -1.
		let indices = scope List<int>();
		let defCount = mInst.NumExplicitDefs;
		for (int i < defCount)
		{
			let register = mInst[i].Reg;
			// We skipped undef uses and did not spill them, so we should not proceed with defs here.
			let isUndef = mInst[mInst.FindTiedOperand(i)].IsUndef;
			if (isUndef ? mAllowsPointersInCSR : (mAllowsPointersInCSR && IsCalleeSaved(register)))
			{
				indices.Add(result.NumOperands);
				result.Def(register);
				continue;
			}
			indices.Add(-1);
			if (!isUndef)
				mToReload.Add(register);
		}
		int spilled = 0;
		for (int i = defCount; i < mInst.NumOperands; i++)
		{
			var operand = mInst[i];
			if ((spilled < mOperandsToSpill.Count) && (i == mOperandsToSpill[spilled]))
			{
				result.Imm(StackMaps.cIndirectMemRefOp).Imm(SizeOf(mFunc, operand.Reg)).Frame(mSpilled[FindSpilled(operand.Reg)].slot).Imm(0);
				spilled++;
				continue;
			}
			let def = (operand.IsReg && operand.IsUse) ? mInst.GetTiedDef(i) : -1;
			if (operand.IsReg)
				operand.TiedTo = 0;
			result.Add(operand);
			if (mAllowsPointersInCSR && (def >= 0))
				result.TieOperands(indices[def], result.NumOperands - 1);
		}
		result.SetMemOperands(mInst.MemOperands, mFunc);
		for (let (register, slot) in mSpilled)
			result.AddMemOperand(mFunc.CreateMemOperand(MachinePointerInfo.FixedStack(mFunc, slot), mToReload.Contains(register) ? .Load | .Store : .Load,
				LLT.Scalar(SizeOf(mFunc, register) * 8), mFunc.mFrame[slot].mAlign), mFunc);
		// Insert new statepoint and erase old one.
		mInst.mParent.Insert(result, mInst);
		mInst.Erase();
		return result;
	}
}
