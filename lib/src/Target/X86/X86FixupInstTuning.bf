// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FixupInstTuning.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Replaces shuffles and the like by other instructions that do the same faster on the processor, or in less bytes.
class X86FixupInstTuning
{
	readonly TargetInstrInfo mInstrInfo;
	readonly X86Subtarget mFeatures;
	readonly MCSchedModel mModel;
	readonly bool mIsForSize;

	this(MachineFunction func)
	{
		mInstrInfo = func.mInstrInfo;
		mFeatures = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		mModel = func.mSubtarget.SchedModel;
		mIsForSize = func.mSource.HasOptSize;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let pass = scope X86FixupInstTuning(func);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				pass.Visit(inst);
		}
	}

	/// Whether the other instruction has a better throughput, or else a better latency, or else a smaller size.
	bool IsBetter(MachineInstr inst, int opcode, bool isBetterIfEqual = true)
	{
		if (mModel.HasClasses)
		{
			let newClass = mModel.mOpcodeClasses[opcode], oldClass = mModel.mOpcodeClasses[inst.Opcode];
			let newThroughput = mModel.GetReciprocalThroughput(newClass), oldThroughput = mModel.GetReciprocalThroughput(oldClass);
			if (newThroughput != oldThroughput)
				return newThroughput < oldThroughput;
			let newLatency = mModel.GetLatency(newClass), oldLatency = mModel.GetLatency(oldClass);
			if (newLatency != oldLatency)
				return newLatency < oldLatency;
		}
		let newSize = mInstrInfo.Get(opcode).mSize, oldSize = inst.mDesc.mSize;
		if ((newSize != 0) && (oldSize != 0) && (newSize != oldSize))
			return newSize < oldSize;
		return isBetterIfEqual;
	}

	/// vpermilps takes its immediate like a shuffle of the operand with itself.
	void ToShuffle(MachineInstr inst, int opcode)
	{
		if (!IsBetter(inst, opcode))
			return;
		let last = inst.mDesc.NumOperands - 1;
		let mask = inst[last].Imm;
		inst.RemoveOperand(last);
		inst.Add(inst[last - 1]);
		inst.mDesc = mInstrInfo.Get(opcode);
		inst.Add(.Imm((uint32)mask));
	}

	/// The same in the integer domain, which is only good if changing the domain costs nothing.
	bool ToInteger(MachineInstr inst, int opcode)
	{
		if (!mFeatures.HasNoDomainDelayShuffle || !IsBetter(inst, opcode, false))
			return false;
		inst.mDesc = mInstrInfo.Get(opcode);
		return true;
	}

	void UnpackLow(MachineInstr inst, int integerOpcode, int shuffleOpcode) => Unpack(inst, integerOpcode, shuffleOpcode, 0);
	void UnpackHigh(MachineInstr inst, int integerOpcode, int shuffleOpcode) => Unpack(inst, integerOpcode, shuffleOpcode, 0xFF);

	void Unpack(MachineInstr inst, int integerOpcode, int shuffleOpcode, int mask)
	{
		if (ToInteger(inst, integerOpcode) || !IsBetter(inst, shuffleOpcode, false))
			return;
		inst.mDesc = mInstrInfo.Get(shuffleOpcode);
		inst.Add(.Imm(mask));
	}

	/// A shift to the left by one adds the operand to itself.
	void ToAddition(MachineInstr inst, int opcode)
	{
		let last = inst.mDesc.NumOperands - 1;
		if ((inst[last].Imm != 1) || !IsBetter(inst, opcode))
			return;
		inst.mDesc = mInstrInfo.Get(opcode);
		inst.RemoveOperand(last);
		inst.Add(inst[last - 1]);
	}

	/// A blend that only takes the first elements from the second operand.
	bool ToMove(MachineInstr inst, int opcode, int64 mask, int64 wanted)
	{
		let last = inst.mDesc.NumOperands - 1;
		if (((inst[last].Imm & mask) != wanted) || (!mIsForSize && !IsBetter(inst, opcode)))
			return false;
		inst.mDesc = mInstrInfo.Get(opcode);
		inst.RemoveOperand(last);
		return true;
	}

	/// A blend of words that are pairs.
	void BlendDoubleWords(MachineInstr inst)
	{
		if (!mFeatures.HasAVX2 || !IsBetter(inst, X86.VPBLENDDrri))
			return;
		let last = inst.mDesc.NumOperands - 1;
		let words = inst[last].Imm;
		int64 result = 0;
		for (int i < 4)
		{
			let pair = (words >> (2 * i)) & 3;
			if (pair == 3)
				result |= 1 << i;
			else if (pair != 0)
				return;
		}
		inst.mDesc = mInstrInfo.Get(X86.VPBLENDDrri);
		inst[last].Imm = result;
	}

	void Visit(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.BLENDPDrri: ToMove(inst, X86.MOVSDrr, 3, 1);
		case X86.VBLENDPDrri: ToMove(inst, X86.VMOVSDrr, 3, 1);
		case X86.BLENDPSrri:
			if (!ToMove(inst, X86.MOVSSrr, 15, 1))
				ToMove(inst, X86.MOVSDrr, 15, 3);
		case X86.VBLENDPSrri:
			if (!ToMove(inst, X86.VMOVSSrr, 15, 1))
				ToMove(inst, X86.VMOVSDrr, 15, 3);
		case X86.VPBLENDWrri: BlendDoubleWords(inst);
		case X86.VPERMILPDri: ToShuffle(inst, X86.VSHUFPDrri);
		case X86.VPERMILPDYri: ToShuffle(inst, X86.VSHUFPDYrri);
		case X86.VPERMILPDZ128ri: ToShuffle(inst, X86.VSHUFPDZ128rri);
		case X86.VPERMILPDZ256ri: ToShuffle(inst, X86.VSHUFPDZ256rri);
		case X86.VPERMILPDZri: ToShuffle(inst, X86.VSHUFPDZrri);
		case X86.VPERMILPDZ128rikz: ToShuffle(inst, X86.VSHUFPDZ128rrikz);
		case X86.VPERMILPDZ256rikz: ToShuffle(inst, X86.VSHUFPDZ256rrikz);
		case X86.VPERMILPDZrikz: ToShuffle(inst, X86.VSHUFPDZrrikz);
		case X86.VPERMILPDZ128rik: ToShuffle(inst, X86.VSHUFPDZ128rrik);
		case X86.VPERMILPDZ256rik: ToShuffle(inst, X86.VSHUFPDZ256rrik);
		case X86.VPERMILPDZrik: ToShuffle(inst, X86.VSHUFPDZrrik);
		case X86.VPERMILPSri: ToShuffle(inst, X86.VSHUFPSrri);
		case X86.VPERMILPSYri: ToShuffle(inst, X86.VSHUFPSYrri);
		case X86.VPERMILPSZ128ri: ToShuffle(inst, X86.VSHUFPSZ128rri);
		case X86.VPERMILPSZ256ri: ToShuffle(inst, X86.VSHUFPSZ256rri);
		case X86.VPERMILPSZri: ToShuffle(inst, X86.VSHUFPSZrri);
		case X86.VPERMILPSZ128rikz: ToShuffle(inst, X86.VSHUFPSZ128rrikz);
		case X86.VPERMILPSZ256rikz: ToShuffle(inst, X86.VSHUFPSZ256rrikz);
		case X86.VPERMILPSZrikz: ToShuffle(inst, X86.VSHUFPSZrrikz);
		case X86.VPERMILPSZ128rik: ToShuffle(inst, X86.VSHUFPSZ128rrik);
		case X86.VPERMILPSZ256rik: ToShuffle(inst, X86.VSHUFPSZ256rrik);
		case X86.VPERMILPSZrik: ToShuffle(inst, X86.VSHUFPSZrrik);
		case X86.VPERMILPSmi: ToInteger(inst, X86.VPSHUFDmi);
		case X86.VPERMILPSYmi: if (mFeatures.HasAVX2) ToInteger(inst, X86.VPSHUFDYmi);
		case X86.VPERMILPSZ128mi: ToInteger(inst, X86.VPSHUFDZ128mi);
		case X86.VPERMILPSZ256mi: ToInteger(inst, X86.VPSHUFDZ256mi);
		case X86.VPERMILPSZmi: ToInteger(inst, X86.VPSHUFDZmi);
		case X86.VPERMILPSZ128mikz: ToInteger(inst, X86.VPSHUFDZ128mikz);
		case X86.VPERMILPSZ256mikz: ToInteger(inst, X86.VPSHUFDZ256mikz);
		case X86.VPERMILPSZmikz: ToInteger(inst, X86.VPSHUFDZmikz);
		case X86.VPERMILPSZ128mik: ToInteger(inst, X86.VPSHUFDZ128mik);
		case X86.VPERMILPSZ256mik: ToInteger(inst, X86.VPSHUFDZ256mik);
		case X86.VPERMILPSZmik: ToInteger(inst, X86.VPSHUFDZmik);
		case X86.MOVLHPSrr, X86.UNPCKLPDrr: UnpackLow(inst, X86.PUNPCKLQDQrr, X86.SHUFPDrri);
		case X86.VMOVLHPSrr, X86.VUNPCKLPDrr: UnpackLow(inst, X86.VPUNPCKLQDQrr, X86.VSHUFPDrri);
		case X86.VUNPCKLPDYrr: UnpackLow(inst, X86.VPUNPCKLQDQYrr, X86.VSHUFPDYrri);
		case X86.VMOVLHPSZrr, X86.VUNPCKLPDZ128rr: UnpackLow(inst, X86.VPUNPCKLQDQZ128rr, X86.VSHUFPDZ128rri);
		case X86.VUNPCKLPDZ256rr: UnpackLow(inst, X86.VPUNPCKLQDQZ256rr, X86.VSHUFPDZ256rri);
		case X86.VUNPCKLPDZrr: UnpackLow(inst, X86.VPUNPCKLQDQZrr, X86.VSHUFPDZrri);
		case X86.VUNPCKLPDZ128rrk: UnpackLow(inst, X86.VPUNPCKLQDQZ128rrk, X86.VSHUFPDZ128rrik);
		case X86.VUNPCKLPDZ256rrk: UnpackLow(inst, X86.VPUNPCKLQDQZ256rrk, X86.VSHUFPDZ256rrik);
		case X86.VUNPCKLPDZrrk: UnpackLow(inst, X86.VPUNPCKLQDQZrrk, X86.VSHUFPDZrrik);
		case X86.VUNPCKLPDZ128rrkz: UnpackLow(inst, X86.VPUNPCKLQDQZ128rrkz, X86.VSHUFPDZ128rrikz);
		case X86.VUNPCKLPDZ256rrkz: UnpackLow(inst, X86.VPUNPCKLQDQZ256rrkz, X86.VSHUFPDZ256rrikz);
		case X86.VUNPCKLPDZrrkz: UnpackLow(inst, X86.VPUNPCKLQDQZrrkz, X86.VSHUFPDZrrikz);
		case X86.UNPCKHPDrr: UnpackHigh(inst, X86.PUNPCKHQDQrr, X86.SHUFPDrri);
		case X86.VUNPCKHPDrr: UnpackHigh(inst, X86.VPUNPCKHQDQrr, X86.VSHUFPDrri);
		case X86.VUNPCKHPDYrr: UnpackHigh(inst, X86.VPUNPCKHQDQYrr, X86.VSHUFPDYrri);
		case X86.VUNPCKHPDZ128rr: UnpackHigh(inst, X86.VPUNPCKHQDQZ128rr, X86.VSHUFPDZ128rri);
		case X86.VUNPCKHPDZ256rr: UnpackHigh(inst, X86.VPUNPCKHQDQZ256rr, X86.VSHUFPDZ256rri);
		case X86.VUNPCKHPDZrr: UnpackHigh(inst, X86.VPUNPCKHQDQZrr, X86.VSHUFPDZrri);
		case X86.VUNPCKHPDZ128rrk: UnpackHigh(inst, X86.VPUNPCKHQDQZ128rrk, X86.VSHUFPDZ128rrik);
		case X86.VUNPCKHPDZ256rrk: UnpackHigh(inst, X86.VPUNPCKHQDQZ256rrk, X86.VSHUFPDZ256rrik);
		case X86.VUNPCKHPDZrrk: UnpackHigh(inst, X86.VPUNPCKHQDQZrrk, X86.VSHUFPDZrrik);
		case X86.VUNPCKHPDZ128rrkz: UnpackHigh(inst, X86.VPUNPCKHQDQZ128rrkz, X86.VSHUFPDZ128rrikz);
		case X86.VUNPCKHPDZ256rrkz: UnpackHigh(inst, X86.VPUNPCKHQDQZ256rrkz, X86.VSHUFPDZ256rrikz);
		case X86.VUNPCKHPDZrrkz: UnpackHigh(inst, X86.VPUNPCKHQDQZrrkz, X86.VSHUFPDZrrikz);
		case X86.UNPCKLPDrm: ToInteger(inst, X86.PUNPCKLQDQrm);
		case X86.VUNPCKLPDrm: ToInteger(inst, X86.VPUNPCKLQDQrm);
		case X86.VUNPCKLPDYrm: ToInteger(inst, X86.VPUNPCKLQDQYrm);
		case X86.VUNPCKLPDZ128rm: ToInteger(inst, X86.VPUNPCKLQDQZ128rm);
		case X86.VUNPCKLPDZ256rm: ToInteger(inst, X86.VPUNPCKLQDQZ256rm);
		case X86.VUNPCKLPDZrm: ToInteger(inst, X86.VPUNPCKLQDQZrm);
		case X86.VUNPCKLPDZ128rmk: ToInteger(inst, X86.VPUNPCKLQDQZ128rmk);
		case X86.VUNPCKLPDZ256rmk: ToInteger(inst, X86.VPUNPCKLQDQZ256rmk);
		case X86.VUNPCKLPDZrmk: ToInteger(inst, X86.VPUNPCKLQDQZrmk);
		case X86.VUNPCKLPDZ128rmkz: ToInteger(inst, X86.VPUNPCKLQDQZ128rmkz);
		case X86.VUNPCKLPDZ256rmkz: ToInteger(inst, X86.VPUNPCKLQDQZ256rmkz);
		case X86.VUNPCKLPDZrmkz: ToInteger(inst, X86.VPUNPCKLQDQZrmkz);
		case X86.UNPCKHPDrm: ToInteger(inst, X86.PUNPCKHQDQrm);
		case X86.VUNPCKHPDrm: ToInteger(inst, X86.VPUNPCKHQDQrm);
		case X86.VUNPCKHPDYrm: ToInteger(inst, X86.VPUNPCKHQDQYrm);
		case X86.VUNPCKHPDZ128rm: ToInteger(inst, X86.VPUNPCKHQDQZ128rm);
		case X86.VUNPCKHPDZ256rm: ToInteger(inst, X86.VPUNPCKHQDQZ256rm);
		case X86.VUNPCKHPDZrm: ToInteger(inst, X86.VPUNPCKHQDQZrm);
		case X86.VUNPCKHPDZ128rmk: ToInteger(inst, X86.VPUNPCKHQDQZ128rmk);
		case X86.VUNPCKHPDZ256rmk: ToInteger(inst, X86.VPUNPCKHQDQZ256rmk);
		case X86.VUNPCKHPDZrmk: ToInteger(inst, X86.VPUNPCKHQDQZrmk);
		case X86.VUNPCKHPDZ128rmkz: ToInteger(inst, X86.VPUNPCKHQDQZ128rmkz);
		case X86.VUNPCKHPDZ256rmkz: ToInteger(inst, X86.VPUNPCKHQDQZ256rmkz);
		case X86.VUNPCKHPDZrmkz: ToInteger(inst, X86.VPUNPCKHQDQZrmkz);
		case X86.UNPCKLPSrr: ToInteger(inst, X86.PUNPCKLDQrr);
		case X86.VUNPCKLPSrr: ToInteger(inst, X86.VPUNPCKLDQrr);
		case X86.VUNPCKLPSYrr: ToInteger(inst, X86.VPUNPCKLDQYrr);
		case X86.VUNPCKLPSZ128rr: ToInteger(inst, X86.VPUNPCKLDQZ128rr);
		case X86.VUNPCKLPSZ256rr: ToInteger(inst, X86.VPUNPCKLDQZ256rr);
		case X86.VUNPCKLPSZrr: ToInteger(inst, X86.VPUNPCKLDQZrr);
		case X86.VUNPCKLPSZ128rrk: ToInteger(inst, X86.VPUNPCKLDQZ128rrk);
		case X86.VUNPCKLPSZ256rrk: ToInteger(inst, X86.VPUNPCKLDQZ256rrk);
		case X86.VUNPCKLPSZrrk: ToInteger(inst, X86.VPUNPCKLDQZrrk);
		case X86.VUNPCKLPSZ128rrkz: ToInteger(inst, X86.VPUNPCKLDQZ128rrkz);
		case X86.VUNPCKLPSZ256rrkz: ToInteger(inst, X86.VPUNPCKLDQZ256rrkz);
		case X86.VUNPCKLPSZrrkz: ToInteger(inst, X86.VPUNPCKLDQZrrkz);
		case X86.UNPCKHPSrr: ToInteger(inst, X86.PUNPCKHDQrr);
		case X86.VUNPCKHPSrr: ToInteger(inst, X86.VPUNPCKHDQrr);
		case X86.VUNPCKHPSYrr: ToInteger(inst, X86.VPUNPCKHDQYrr);
		case X86.VUNPCKHPSZ128rr: ToInteger(inst, X86.VPUNPCKHDQZ128rr);
		case X86.VUNPCKHPSZ256rr: ToInteger(inst, X86.VPUNPCKHDQZ256rr);
		case X86.VUNPCKHPSZrr: ToInteger(inst, X86.VPUNPCKHDQZrr);
		case X86.VUNPCKHPSZ128rrk: ToInteger(inst, X86.VPUNPCKHDQZ128rrk);
		case X86.VUNPCKHPSZ256rrk: ToInteger(inst, X86.VPUNPCKHDQZ256rrk);
		case X86.VUNPCKHPSZrrk: ToInteger(inst, X86.VPUNPCKHDQZrrk);
		case X86.VUNPCKHPSZ128rrkz: ToInteger(inst, X86.VPUNPCKHDQZ128rrkz);
		case X86.VUNPCKHPSZ256rrkz: ToInteger(inst, X86.VPUNPCKHDQZ256rrkz);
		case X86.VUNPCKHPSZrrkz: ToInteger(inst, X86.VPUNPCKHDQZrrkz);
		case X86.UNPCKLPSrm: ToInteger(inst, X86.PUNPCKLDQrm);
		case X86.VUNPCKLPSrm: ToInteger(inst, X86.VPUNPCKLDQrm);
		case X86.VUNPCKLPSYrm: ToInteger(inst, X86.VPUNPCKLDQYrm);
		case X86.VUNPCKLPSZ128rm: ToInteger(inst, X86.VPUNPCKLDQZ128rm);
		case X86.VUNPCKLPSZ256rm: ToInteger(inst, X86.VPUNPCKLDQZ256rm);
		case X86.VUNPCKLPSZrm: ToInteger(inst, X86.VPUNPCKLDQZrm);
		case X86.VUNPCKLPSZ128rmk: ToInteger(inst, X86.VPUNPCKLDQZ128rmk);
		case X86.VUNPCKLPSZ256rmk: ToInteger(inst, X86.VPUNPCKLDQZ256rmk);
		case X86.VUNPCKLPSZrmk: ToInteger(inst, X86.VPUNPCKLDQZrmk);
		case X86.VUNPCKLPSZ128rmkz: ToInteger(inst, X86.VPUNPCKLDQZ128rmkz);
		case X86.VUNPCKLPSZ256rmkz: ToInteger(inst, X86.VPUNPCKLDQZ256rmkz);
		case X86.VUNPCKLPSZrmkz: ToInteger(inst, X86.VPUNPCKLDQZrmkz);
		case X86.UNPCKHPSrm: ToInteger(inst, X86.PUNPCKHDQrm);
		case X86.VUNPCKHPSrm: ToInteger(inst, X86.VPUNPCKHDQrm);
		case X86.VUNPCKHPSYrm: ToInteger(inst, X86.VPUNPCKHDQYrm);
		case X86.VUNPCKHPSZ128rm: ToInteger(inst, X86.VPUNPCKHDQZ128rm);
		case X86.VUNPCKHPSZ256rm: ToInteger(inst, X86.VPUNPCKHDQZ256rm);
		case X86.VUNPCKHPSZrm: ToInteger(inst, X86.VPUNPCKHDQZrm);
		case X86.VUNPCKHPSZ128rmk: ToInteger(inst, X86.VPUNPCKHDQZ128rmk);
		case X86.VUNPCKHPSZ256rmk: ToInteger(inst, X86.VPUNPCKHDQZ256rmk);
		case X86.VUNPCKHPSZrmk: ToInteger(inst, X86.VPUNPCKHDQZrmk);
		case X86.VUNPCKHPSZ128rmkz: ToInteger(inst, X86.VPUNPCKHDQZ128rmkz);
		case X86.VUNPCKHPSZ256rmkz: ToInteger(inst, X86.VPUNPCKHDQZ256rmkz);
		case X86.VUNPCKHPSZrmkz: ToInteger(inst, X86.VPUNPCKHDQZrmkz);
		case X86.PSLLWri: ToAddition(inst, X86.PADDWrr);
		case X86.VPSLLWri: ToAddition(inst, X86.VPADDWrr);
		case X86.VPSLLWYri: ToAddition(inst, X86.VPADDWYrr);
		case X86.VPSLLWZ128ri: ToAddition(inst, X86.VPADDWZ128rr);
		case X86.VPSLLWZ256ri: ToAddition(inst, X86.VPADDWZ256rr);
		case X86.VPSLLWZri: ToAddition(inst, X86.VPADDWZrr);
		case X86.PSLLDri: ToAddition(inst, X86.PADDDrr);
		case X86.VPSLLDri: ToAddition(inst, X86.VPADDDrr);
		case X86.VPSLLDYri: ToAddition(inst, X86.VPADDDYrr);
		case X86.VPSLLDZ128ri: ToAddition(inst, X86.VPADDDZ128rr);
		case X86.VPSLLDZ256ri: ToAddition(inst, X86.VPADDDZ256rr);
		case X86.VPSLLDZri: ToAddition(inst, X86.VPADDDZrr);
		case X86.PSLLQri: ToAddition(inst, X86.PADDQrr);
		case X86.VPSLLQri: ToAddition(inst, X86.VPADDQrr);
		case X86.VPSLLQYri: ToAddition(inst, X86.VPADDQYrr);
		case X86.VPSLLQZ128ri: ToAddition(inst, X86.VPADDQZ128rr);
		case X86.VPSLLQZ256ri: ToAddition(inst, X86.VPADDQZ256rr);
		case X86.VPSLLQZri: ToAddition(inst, X86.VPADDQZrr);
		default:
		}
	}
}
