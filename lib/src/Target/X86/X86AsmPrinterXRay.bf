// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the output for XRay in llvm/lib/Target/X86/X86MCInstLower.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	void EmitFastNops(int count)
	{
		var rest = count;
		while (rest > 0)
			rest -= EmitNop(rest);
	}

	MCSymbol StartSled(StringView name)
	{
		let sled = mContext.CreateTempSymbol(name);
		mStreamer.EmitCodeAlignment(2);
		mStreamer.EmitLabel(sled);
		return sled;
	}

	/// A jump of two bytes over nine bytes, because at runtime, we'd be patching over the full 11 bytes with:
	///   mov %r10, <function id, 32-bit>   // 6 bytes
	///   call <relative offset, 32-bits>   // 5 bytes
	void EmitSled(SledKind kind)
	{
		let sled = StartSled("xray_sled_");
		// Nothing jumps there, but upstream has a label behind the sleds of tail calls.
		let target = (kind == .TailCall) ? mContext.CreateTempSymbol() : null;
		mStreamer.EmitBytes("\xeb\x09");
		EmitFastNops(9);
		if (target != null)
			mStreamer.EmitLabel(target);
		RecordSled(sled, kind);
	}

	void EmitPatchableEntry()
	{
		if (mFunc.mSource.HasFnAttribute("patchable-function-entry"))
			EmitFastNops(GetCount("patchable-function-entry"));
		else
			EmitSled(.FunctionEnter);
	}

	/// The instruction whose opcode and operands follow in inst.
	void LowerPatched(MachineInstr inst, MCInst result, int opcode, int end)
	{
		result.mOpcode = (.)opcode;
		let count = X86MCTargetDesc.InstrInfo.Get(opcode).NumOperands;
		for (int i = 1; i < end; i++)
		{
			// Returns also list the registers with the results.
			if (result.NumOperands == count)
				break;
			let operand = ref inst.mOperands[i];
			if (operand.IsReg)
			{
				if (!operand.IsImplicit)
					result.AddReg(operand.Reg.IsValid ? operand.Reg.Physical : 0);
			}
			else if (operand.IsImm)
				result.AddImm(operand.Imm);
			else if (!operand.IsRegMask)
				result.AddExpr(LowerSymbol(operand));
		}
	}

	void EmitPatchableReturn(MachineInstr inst)
	{
		let sled = StartSled("xray_sled_");
		let lowered = scope MCInst();
		LowerPatched(inst, lowered, (.)inst[0].Imm, inst.NumOperands);
		Emit(lowered);
		EmitFastNops(10);
		RecordSled(sled, .FunctionExit);
	}

	void EmitPatchableTailCall(MachineInstr inst)
	{
		var opcode = (int)inst[0].Imm;
		var end = inst.NumOperands;
		MCSymbol skipLabel = null;
		switch (opcode)
		{
		case X86.TAILJMPr: opcode = X86.JMP32r;
		case X86.TAILJMPm: opcode = X86.JMP32m;
		case X86.TAILJMPr64: opcode = X86.JMP64r;
		case X86.TAILJMPm64: opcode = X86.JMP64m;
		case X86.TAILJMPr64_REX: opcode = X86.JMP64r_REX;
		case X86.TAILJMPm64_REX: opcode = X86.JMP64m_REX;
		case X86.TAILJMPd, X86.TAILJMPd64: opcode = X86.JMP_1;
		case X86.TAILJMPd_CC, X86.TAILJMPd64_CC:
			// Jump around the sled and an unconditional jump instead.
			skipLabel = mContext.CreateTempSymbol();
			let opposite = X86InstrInfo.GetOppositeCondition((.)inst[2].Imm);
			Emit(scope MCInst(X86.JCC_1)..AddExpr(MCSymbolRefExpr.Create(skipLabel, mContext))..AddImm((.)opposite));
			opcode = X86.JMP_1;
			// Drop the condition code.
			end = 2;
		}
		// Unlike for returns, we put the sled before the jump, much like how we do it for the entry.
		EmitSled(.TailCall);
		Comment("TAILCALL");
		let lowered = scope MCInst();
		LowerPatched(inst, lowered, opcode, end);
		Emit(lowered);
		if (skipLabel != null)
			mStreamer.EmitLabel(skipLabel);
	}

	/// A jump across the preparation of arguments and a call of the handler. When it is patched, the jump becomes a no-op.
	void EmitEventCall(MachineInstr inst, bool isTyped)
	{
		Comment(isTyped ? "# XRay Typed Event Log" : "# XRay Custom Event Log");
		let sled = StartSled(isTyped ? "xray_typed_event_sled_" : "xray_event_sled_");
		uint8[2] jump = .(0xEB, isTyped ? 0x14 : 0x0F);
		mStreamer.EmitBinaryData(.(&jump, 2));
		MCRegister[3] destinations = .(X86.RDI, X86.RSI, X86.RDX);
		MCRegister[3] sources = default;
		bool[3] isUsed = default;
		let count = isTyped ? 3 : 2;
		// We spill the values in the registers before we clobber them. In case the arguments are already in the correct register, we emit no-ops
		// appropriately sized to keep the sled the same size in every situation.
		for (int i < count)
		{
			sources[i] = X86Operand.GetSubSuperRegister(inst[i].Reg.Physical, 64);
			if (sources[i] != destinations[i])
			{
				isUsed[i] = true;
				Emit(scope:: MCInst(X86.PUSH64r)..AddReg(destinations[i]));
			}
			else
				EmitFastNops(4);
		}
		// Now that the register values are stashed, move arguments into place.
		// FIXME: This doesn't work if one of the later sources is equal to an earlier destination.
		for (int i < count)
		{
			if (isUsed[i])
				Emit(scope:: MCInst(X86.MOV64rr)..AddReg(destinations[i])..AddReg(sources[i]));
		}
		// The trampoline to be implemented by the XRay runtime.
		let trampoline = mContext.GetOrCreateSymbol(isTyped ? "__xray_TypedEvent" : "__xray_CustomEvent");
		let specifier = mMachine.IsPositionIndependent ? X86.S_PLT : X86.S_None;
		Emit(scope MCInst(X86.CALL64pcrel32)..AddExpr(MCSymbolRefExpr.Create(trampoline, mContext, specifier)));
		for (int i = count - 1; i >= 0; i--)
		{
			if (isUsed[i])
				Emit(scope:: MCInst(X86.POP64r)..AddReg(destinations[i]));
			else
				EmitFastNops(1);
		}
		Comment(isTyped ? "xray typed event end." : "xray custom event end.");
		RecordSled(sled, isTyped ? .TypedEvent : .CustomEvent);
	}
}
