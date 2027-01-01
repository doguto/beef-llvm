// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp (what debug information needs)
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	public override bool DescribeLoadedValue(MachineInstr inst, Register register, out MachineOperand value, out MDNode expression)
	{
		let registerInfo = inst.mParent.mFunc.mRegisterInfo;
		let context = inst.mParent.mFunc.mSource.mModule.mContext;
		let described = register.Physical;
		value = default;
		expression = null;
		switch (inst.Opcode)
		{
		case X86.LEA32r, X86.LEA64r, X86.LEA64_32r:
			return DescribeLEA(inst, described, out value, out expression);
		// TODO: Handle MOV8ri and MOV16ri.
		case X86.MOV8ri, X86.MOV16ri: return false;
		case X86.MOV32ri, X86.MOV64ri, X86.MOV64ri32:
			// MOV32ri may be used for producing zero-extended 32-bit immediates in 64-bit parameters, so we need to consider super-registers.
			value = inst[1];
			return registerInfo.IsSuperRegisterEq(inst[0].Reg.Physical, described);
		case X86.MOV8rr, X86.MOV16rr, X86.MOV32rr, X86.MOV64rr:
			let dest = inst[0].Reg.Physical, source = inst[1].Reg.Physical;
			expression = DIExpr.Get(context, .());
			value = .Use(.(source));
			// If the described register is the destination, just return the source.
			if (dest == described)
				return true;
			// If the described register is a sub-register of the destination register, then pick out the source register's corresponding sub-register.
			let index = registerInfo.GetSubRegIndex(dest, described);
			if (index != 0)
			{
				value = .Use(.(registerInfo.GetSubReg(source, index)));
				return true;
			}
			// The remaining case to consider is when the described register is a super-register of the destination register. MOV8rr and MOV16rr does not
			// write to any of the other bytes in the register, meaning that we'd have to describe the value using a combination of the source register and
			// the non-overlapping bits in the described register, which is not currently possible.
			return (inst.Opcode == X86.MOV32rr) && registerInfo.IsSuperRegister(dest, described);
		case X86.XOR32rr:
			// 64-bit parameters are zero-materialized using XOR32rr, so also consider super-registers.
			value = .Imm(0);
			return registerInfo.IsSuperRegisterEq(inst[0].Reg.Physical, described) && (inst[1].Reg == inst[2].Reg);
		case X86.MOVSX64rr32:
			// We may need to describe the lower 32 bits of the MOVSX.
			if (!registerInfo.IsSubRegisterEq(inst[0].Reg.Physical, described))
				return false;
			expression = DIExpr.Get(context, .());
			// If the described register is the destination register we need to sign-extend the source register from 32 bits. The other case we handle is
			// when the described register is the 32-bit sub-register of the destination register, in case we just need to return the source register.
			if (inst[0].Reg == register)
				expression = DIExpr.AppendExt(expression, 32, 64, true);
			value = inst[1];
			return true;
		default: return base.DescribeLoadedValue(inst, register, out value, out expression);
		}
	}

	bool DescribeLEA(MachineInstr inst, MCRegister described, out MachineOperand value, out MDNode expression)
	{
		let registerInfo = inst.mParent.mFunc.mRegisterInfo;
		value = default;
		expression = null;
		let dest = inst[0].Reg;
		// We may need to describe a 64-bit parameter with a 32-bit LEA.
		if (!registerInfo.IsSuperRegisterEq(dest.Physical, described))
			return false;
		// Operand 4 could be global address. For now we do not support such situation.
		if (!inst[4].IsImm || !inst[2].IsImm)
			return false;
		let base_ = inst[1];
		let index = inst[3].Reg;
		let hasBase = base_.IsFrameIndex || (base_.IsReg && base_.Reg.IsValid);
		// Omit situations like: %rsi = lea %rsi, 4, ...
		if ((base_.IsReg && base_.Reg.IsValid && registerInfo.Overlap(base_.Reg, dest)) || (index.IsValid && registerInfo.Overlap(index, dest)))
			return false;
		let scale = inst[2].Imm;
		let ops = scope List<uint64>();
		value = hasBase ? base_ : inst[3];
		if (hasBase && base_.IsReg && (base_.Reg == index) && (scale > 0))
			ops.AddRange(scope uint64[](DIExpr.cConstu, (.)scale + 1, DIExpr.cMul));
		else
		{
			if (hasBase && index.IsValid)
			{
				let number = registerInfo.GetDwarfRegNum(index.Physical);
				if (number < 0)
					return false;
				if (number < 32)
					ops.AddRange(scope uint64[](Dwarf.DW_OP_breg0 + (uint64)number, 0));
				else
					ops.AddRange(scope uint64[](Dwarf.DW_OP_bregx, (.)number, 0));
			}
			if (scale > 1)
				ops.AddRange(scope uint64[](DIExpr.cConstu, (.)scale, DIExpr.cMul));
			if (hasBase && index.IsValid)
				ops.Add(DIExpr.cPlus);
		}
		DIExpr.AppendOffset(ops, inst[4].Imm);
		expression = DIExpr.Get(inst.mParent.mFunc.mSource.mModule.mContext, ops);
		return true;
	}
}
