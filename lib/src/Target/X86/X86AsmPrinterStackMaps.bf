// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86MCInstLower.cpp: LowerSTATEPOINT, LowerSTACKMAP, LowerPATCHPOINT, StackMapShadowTracker
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	// The bytes after a stack map that code can be patched into, in which no branch may end

	bool mIsInShadow;
	int mShadowSize, mRequiredShadowSize;
	MCCodeEmitter mShadowEmitter ~ delete _;

	void ResetShadow(int size)
	{
		mRequiredShadowSize = size;
		mShadowSize = 0;
		mIsInShadow = true;
	}

	void CountForShadow(MCInst inst)
	{
		if (!mIsInShadow)
			return;
		if (mShadowEmitter == null)
			mShadowEmitter = X86MCTargetDesc.CreateCodeEmitter(mContext);
		let bytes = scope List<uint8>();
		mShadowEmitter.EncodeInstruction(inst, bytes, scope .());
		mShadowSize += bytes.Count;
		// The shadow is big enough. Stop counting.
		if (mShadowSize >= mRequiredShadowSize)
			mIsInShadow = false;
	}

	/// Fills up the rest of the shadow.
	void EmitShadowPadding()
	{
		if (!mIsInShadow || (mShadowSize >= mRequiredShadowSize))
			return;
		mIsInShadow = false;
		EmitNopSequence(mRequiredShadowSize - mShadowSize);
	}

	/// The calls among the instructions must not return into the shadow, so that no-ops go before them.
	void EmitCall(MCInst inst)
	{
		// Count the size of the call towards the shadow. Then flush the shadow so that we fill with nops before the call, not after it.
		CountForShadow(inst);
		EmitShadowPadding();
		EmitUncounted(inst);
	}

	/// Emits count bytes in as few no-ops as possible.
	void EmitNopSequence(int count)
	{
		var rest = count;
		while (rest > 0)
			rest -= EmitNop(rest);
	}

	MCSymbol EmitStackMapLabel()
	{
		let label = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(label);
		return label;
	}

	/// <id>, <shadowBytes>, ...
	void EmitStackMap(MachineInstr inst)
	{
		EmitShadowPadding();
		mStackMaps.RecordStackMap(EmitStackMapLabel(), inst);
		ResetShadow((int)inst[StackMapOpers.cShadowBytes].Imm);
	}

	/// [<def>], <id>, <numBytes>, <target>, <numArgs>, <cc>, ...
	void EmitPatchPoint(MachineInstr inst)
	{
		EmitShadowPadding();
		mStackMaps.RecordPatchPoint(EmitStackMapLabel(), inst);
		let opers = PatchPointOpers(inst);
		let target = ref opers.Target;
		int size = 0;
		// Check for null target. If target is non-null (i.e. is non-zero or is symbolic) then emit a call.
		if (!target.IsImm || (target.Imm != 0))
		{
			// Emit MOV to materialize the target address and the CALL to target. This is encoded with 12-13 bytes, depending on which register is used.
			let scratch = inst[opers.ScratchIndex].Reg.Physical;
			let move = scope MCInst(X86.MOV64ri)..AddReg(scratch);
			if (target.IsImm)
				move.AddImm(target.Imm);
			else if (target.IsGlobal || target.IsExternalSymbol)
				move.AddExpr(LowerSymbol(target));
			else
				CodeGenError.Fatal("Unrecognized callee operand type.");
			size = X86EncodingOptimization.IsExtendedReg(scratch) ? 13 : 12;
			Emit(move);
			if (Features.UseIndirectThunkCalls)
				CodeGenError.Fatal("Lowering patchpoint with thunks not yet implemented.");
			Emit(scope MCInst(X86.CALL64r)..AddReg(scratch));
		}
		// Emit padding.
		if (opers.NumPatchBytes < size)
			CodeGenError.Fatal("Patchpoint can't request size less than the length of a call.");
		EmitNopSequence(opers.NumPatchBytes - size);
	}

	void EmitStatepoint(MachineInstr inst)
	{
		let opers = StatepointOpers(inst);
		if (opers.NumPatchBytes != 0)
			EmitNopSequence(opers.NumPatchBytes);
		else
		{
			// Lower call target and choose correct opcode
			let target = ref opers.Target;
			let call = scope MCInst(target.IsReg ? X86.CALL64r : X86.CALL64pcrel32);
			// Currently, we only support relative addressing with statepoints. Otherwise, we'll need a scratch register to hold the target address.
			if (target.IsGlobal || target.IsExternalSymbol)
				call.AddExpr(LowerSymbol(target));
			else if (target.IsImm)
				call.AddImm(target.Imm);
			else if (target.IsReg)
			{
				if (Features.UseIndirectThunkCalls)
					CodeGenError.Fatal("Lowering register statepoints with thunks not yet implemented.");
				call.AddReg(target.Reg.Physical);
			}
			else
				CodeGenError.Fatal("Unsupported operand type in statepoint call target");
			EmitUncounted(call);
			EmitNopAfterCallForWindowsEH(inst);
		}
		// Record our statepoint node in the same section used by STACKMAP and PATCHPOINT
		mStackMaps.RecordStatepoint(EmitStackMapLabel(), inst);
	}
}
