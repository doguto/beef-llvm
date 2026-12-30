// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/{X86AsmPrinter,X86MCInstLower}.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

class X86AsmPrinter : AsmPrinter
{
	public this(Module module, MCStreamer streamer) : base(module, streamer)
	{
	}

	protected override void EmitNop() => mStreamer.EmitInstruction(scope MCInst(X86.NOOP));

	protected override MCExpr LowerWrapper(GlobalWrapper wrapper)
	{
		let symbol = GetSymbol((GlobalValue)wrapper.GetOperand(0));
		return MCSymbolRefExpr.Create(symbol, mContext, (wrapper.mKind == .DSOLocalEquivalent) ? X86.S_PLT : X86.S_None);
	}

	MCExpr LowerSymbol(MCSymbol symbol, in MachineOperand operand)
	{
		MCExpr expr = MCSymbolRefExpr.Create(symbol, mContext, operand.mTargetFlags);
		if ((operand.mImm != 0) && (operand.mKind != .JumpTable))
			expr = MCBinaryExpr.CreateAdd(expr, MCConstantExpr.Create(operand.mImm, mContext), mContext);
		return expr;
	}

	protected override void EmitInstruction(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.KILL: return;
		case X86.INLINEASM, X86.INLINEASM_BR:
			EmitInlineAsm(inst);
			return;
		case X86.EH_LABEL:
			mStreamer.EmitLabel((MCSymbol)inst[0].mObject);
			return;
		case X86.CFI_INSTRUCTION:
			let register = (int)inst[1].mImm;
			let offset = inst[2].mImm;
			switch ((X86InstrInfo.CFIKind)inst[0].mImm)
			{
			case .DefCfaOffset: mStreamer.EmitCFIDefCfaOffset(offset);
			case .DefCfaRegister: mStreamer.EmitCFIDefCfaRegister(register);
			case .Offset: mStreamer.EmitCFIOffset(register, offset);
			case .DefCfa: mStreamer.EmitCFIDefCfa(register, offset);
			}
			return;
		}
		let lowered = scope MCInst(inst.Opcode, inst.mFlags);
		for (let operand in ref inst.mOperands)
		{
			if (operand.mIsImplicit)
				continue;
			switch (operand.mKind)
			{
			case .Register: lowered.AddReg(operand.mReg.IsValid ? operand.mReg.Physical : 0);
			case .Immediate: lowered.AddImm(operand.mImm);
			case .Block: lowered.AddExpr(LowerSymbol(GetBlockLabel(operand.Block), operand));
			case .Global: lowered.AddExpr(LowerSymbol(GetSymbol((GlobalValue)operand.mObject), operand));
			case .ExternalSymbol: lowered.AddExpr(LowerSymbol(mContext.GetOrCreateSymbol((String)operand.mObject), operand));
			case .Symbol: lowered.AddExpr(LowerSymbol((MCSymbol)operand.mObject, operand));
			case .JumpTable: lowered.AddExpr(LowerSymbol(GetJumpTableSymbol((.)operand.mImm), operand));
			case .RegisterMask:
			case .FrameIndex, .Asm: Runtime.FatalError(scope $"unexpected operand of {X86MCTargetDesc.InstrInfo.GetName(inst.Opcode)}");
			}
		}
		mStreamer.EmitInstruction(lowered);
	}
}
