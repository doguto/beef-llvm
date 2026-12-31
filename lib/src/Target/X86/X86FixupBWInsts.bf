// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FixupBWInsts.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Replaces instructions that write 8 or 16 bits by ones that write 32 if nobody needs the rest of the register. They do not have to wait for its old value
/// and are often shorter.
class X86FixupBWInsts
{
	readonly MachineFunction mFunc;
	readonly TargetRegisterInfo mRegisterInfo;
	bool mIsForSize;
	LiveRegUnits mLive ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mLive = new .(mRegisterInfo);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || !CodeGenTuning.sFixupBWInstructions)
			return;
		let pass = scope X86FixupBWInsts(func);
		for (let block in func.Blocks)
		{
			pass.mIsForSize = block.ShouldOptimizeForSize(manager.ProfileFrequencies);
			pass.Visit(block);
		}
	}

	void Visit(MachineBasicBlock block)
	{
		mLive.Clear();
		mLive.AddLiveOuts(block);
		var inst = block.LastBundle;
		while (inst != null)
		{
			let prev = inst.PrevBundle;
			let replacement = Replace(inst);
			mLive.StepBackward(inst);
			if (replacement != null)
				inst.Erase();
			inst = prev;
		}
	}

	/// The 32-bit register of the result if the other parts of it do not matter, or 0.
	MCRegister GetWideDest(MachineInstr inst)
	{
		let dest = inst[0].Reg.Physical;
		let wide = X86Operand.GetSubSuperRegister(dest, 32);
		// The second byte cannot be written with the others.
		if (mRegisterInfo.GetSubRegIndex(wide, dest) == X86.sub_8bit_hi)
			return 0;
		bool isLive = false;
		for (let unit in mRegisterInfo.GetUnits(wide))
		{
			if (!mLive.mUnits[unit.mUnit])
				continue;
			bool isWritten = false;
			for (let own in mRegisterInfo.GetUnits(dest))
				isWritten |= own.mUnit == unit.mUnit;
			isLive |= !isWritten;
		}
		if (!isLive)
			return wide;

		// Moves may be marked as writing the whole register, with a value for the rest that does not matter.
		switch (inst.Opcode)
		{
		case X86.MOV8rm, X86.MOV16rm, X86.MOV8rr, X86.MOV16rr:
		default: return 0;
		}
		bool isDefined = false;
		for (int i = inst.NumExplicitOperands; i < inst.NumOperands; i++)
		{
			let operand = ref inst[i];
			if (!operand.IsReg)
				continue;
			let register = operand.Reg.Physical;
			if (operand.IsDef && ((register == dest) || mRegisterInfo.IsSubRegister(register, dest)))
				isDefined = true;
			if (operand.IsUse && (register != dest) && !mRegisterInfo.IsSubRegister(dest, register) && mRegisterInfo.Overlap(wide, register))
				return 0;
		}
		return isDefined ? wide : 0;
	}

	MachineInstr Replace(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		// The extending load takes one byte more.
		case X86.MOV8rm: return mIsForSize ? null : ReplaceWith(inst, X86.MOVZX32rm8);
		case X86.MOV16rm: return ReplaceWith(inst, X86.MOVZX32rm16);
		case X86.MOV8rr, X86.MOV16rr: return ReplaceCopy(inst);
		case X86.MOVSX16rr8:
			// This becomes cbtw.
			if ((inst[0].Reg == X86.AX) && (inst[1].Reg == X86.AL))
				return null;
			return ReplaceWith(inst, X86.MOVSX32rr8);
		case X86.MOVSX16rm8: return ReplaceWith(inst, X86.MOVSX32rm8);
		case X86.MOVZX16rr8: return ReplaceWith(inst, X86.MOVZX32rr8);
		case X86.MOVZX16rm8: return ReplaceWith(inst, X86.MOVZX32rm8);
		default: return null;
		}
	}

	MachineInstr ReplaceWith(MachineInstr inst, int opcode)
	{
		let dest = GetWideDest(inst);
		if (dest == 0)
			return null;
		let result = mFunc.Build(inst.mParent, inst, opcode, inst.mDebugLoc).CopyMetadata(inst).Def(dest);
		for (int i = 1; i < inst.NumOperands; i++)
			result.Add(inst[i]);
		result.CloneMemOperands(inst);
		if (inst.mDebugInstrNum != 0)
		{
			mFunc.mDebugSubstitutions.Add(.() { mSourceInst = inst.mDebugInstrNum, mDestInst = mFunc.GetDebugInstrNum(result),
				mSubReg = (.)mRegisterInfo.GetSubRegIndex(dest, inst[0].Reg.Physical) });
		}
		return result;
	}

	MachineInstr ReplaceCopy(MachineInstr inst)
	{
		let dest = GetWideDest(inst);
		if (dest == 0)
			return null;
		let narrow = inst[1].Reg.Physical;
		let source = X86Operand.GetSubSuperRegister(narrow, 32);
		// Both must be the same part.
		if (mRegisterInfo.GetSubRegIndex(source, narrow) != mRegisterInfo.GetSubRegIndex(dest, inst[0].Reg.Physical))
			return null;
		let result = mFunc.Build(inst.mParent, inst, X86.MOV32rr, inst.mDebugLoc).CopyMetadata(inst).Def(dest).Use(source, .Undef).ImplicitUse(narrow);
		for (int i = inst.NumExplicitOperands; i < inst.NumOperands; i++)
		{
			if (inst[i].Reg != (inst[i].IsDef ? dest : source))
				result.Add(inst[i]);
		}
		return result;
	}
}
