// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for COFF of llvm/lib/Target/X86/{X86AsmPrinter,X86MCInstLower}.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	void EmitStartOfCOFFFile()
	{
		EmitCOFFFeatureSymbol();
		EmitCOFFReplaceableFunctionData();
		mImportCallOptimization = mModule.GetModuleFlag("import-call-optimization") != null;
	}

	// The import call optimization: the linker learns where the calls and jumps are that it may change.

	const uint32 cImportBranch = 2, cImportCall = 3, cIndirectBranch = 4, cIndirectCall = 5, cGuardCall = 9, cGuardBranchREX = 0xA;
	const uint32 cSwitchTableFirst = 0x10;

	bool mImportCallOptimization;
	List<(MCSection section, List<(MCSymbol symbol, uint32 kind)> calls)> mImportCalls = new .() ~ { for (let entry in _) delete entry.calls; delete _; };

	void RecordImportCall(uint32 kind)
	{
		let symbol = mContext.CreateTempSymbol("impcall", true);
		mStreamer.EmitLabel(symbol);
		let section = mStreamer.mCurrentSection;
		for (let entry in mImportCalls)
		{
			if (entry.section == section)
			{
				entry.calls.Add((symbol, kind));
				return;
			}
		}
		let calls = new List<(MCSymbol symbol, uint32 kind)>();
		calls.Add((symbol, kind));
		mImportCalls.Add((section, calls));
	}

	static bool IsImportedFunction(MachineOperand operand) => operand.IsGlobal && (operand.TargetFlags == X86II.MO_DLLIMPORT);

	static bool IsCallToCFGuard(MachineInstr inst)
	{
		let target = inst[3];
		return target.IsGlobal && (target.TargetFlags == X86II.MO_NO_FLAG) && CFGuard.IsGuardFunction(target.Global);
	}

	/// Whether the block is a dispatch for a jump table.
	static bool HasJumpTableInfoInBlock(MachineInstr inst)
	{
		for (let other in inst.mParent.Instructions)
		{
			if (other.IsJumpTableDebugInfo)
				return true;
		}
		return false;
	}

	void RecordTailCall(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.TAILJMPm64_REX:
			if (IsCallToCFGuard(inst))
				RecordImportCall(cGuardBranchREX);
		case X86.TAILJMPr64_REX:
			Runtime.Assert(inst[0].Reg.Physical == X86.RAX, "indirect tail calls go through RAX for the import call optimization");
			RecordImportCall(cIndirectBranch);
		default: CodeGenError.Fatal("Unexpected TAILJMP instruction was emitted when import call optimization was enabled");
		}
	}

	void EmitCallWithNop(MachineInstr inst, int size)
	{
		let lowered = scope MCInst();
		Lower(inst, lowered);
		EmitCall(lowered);
		EmitNop(size);
		EmitNopAfterCallForWindowsEH(inst);
	}

	void EmitImportCallSection()
	{
		mStreamer.SwitchSection(mContext.ObjectFileInfo.ImportCallSection);
		// Section always starts with some magic.
		mStreamer.EmitBytes("RetpolineV1\0");
		// Per section that contains an item to record: size in bytes for information in this section, section number.
		// Per call to imported function in section: the kind of item, the offset of the instruction in its parent section.
		for (let entry in mImportCalls)
		{
			mStreamer.EmitInt32((.)entry.calls.Count * 8 + 8);
			mStreamer.EmitCOFFSecNumber(entry.section.mBegin);
			for (let call in entry.calls)
			{
				mStreamer.EmitInt32((.)call.kind);
				mStreamer.EmitCOFFSecOffset(call.symbol);
			}
		}
	}

	public override uint16 GetCodeViewRegNum(MCRegister register) => X86MCTargetDesc.GetCodeViewRegNum(register);

	public override void EmitFPOData(MCSymbol symbol)
	{
		if (Triple(mMachine.mTriple).IsX86_32)
			X86TargetStreamer.Of(mStreamer).EmitFPOData(symbol);
	}

	protected override void EmitFunctionDefinition()
	{
		if (IsCOFF)
			mStreamer.EmitCOFFFunctionDef(mFunctionSymbol, mFunc.mSource.mLinkage.IsLocal);
	}

	/// This is used for the symbol _fltused, which is needed in Windows kernel or driver contexts to find and prevent code from modifying non-GPR registers.
	bool UsesMSVCFloatingPoint()
	{
		if (!Triple(mMachine.mTriple).IsWindowsMSVC)
			return false;
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst.mType.IsFloatingPoint)
						return true;
					for (int i < inst.NumOperands)
					{
						if (inst.GetOperand(i).mType.IsFloatingPoint)
							return true;
					}
				}
			}
		}
		return false;
	}

	/// Returns whether nothing else belongs to the end of the file.
	bool EmitEndOfCOFFFile()
	{
		// We do this whether or not we recorded any items.
		if (mImportCallOptimization)
			EmitImportCallSection();
		if (!UsesMSVCFloatingPoint())
			return false;
		// In Windows' libcmt.lib, there is a file which is linked in only if the symbol _fltused is referenced. Linking this in causes some side-effects:
		//
		// 1. For x86-32, it will set the x87 rounding mode to 53-bit instead of 64-bit mantissas at program start.
		//
		// 2. It links in support routines for floating-point in scanf and printf.
		//
		// MSVC emits an undefined reference to _fltused when there are any floating point operations in the program (including calls). A program that only
		// has: `scanf("%f", &global_float);` may fail to trigger this, but oh well...that's a documented issue.
		mStreamer.EmitSymbolAttribute(mContext.GetOrCreateSymbol(Triple(mMachine.mTriple).IsX86_32 ? "__fltused" : "_fltused"), .Global);
		return true;
	}

	bool EmitsFPOData => Features.IsTargetWin32 && mModule.HasCodeViewFlag;

	protected override void EmitFunctionBodyStart()
	{
		if (EmitsFPOData)
			X86TargetStreamer.Of(mStreamer).EmitFPOProc(mFunctionSymbol, ((X86MachineFunctionInfo)mFunc.mInfo).mArgumentStackSize);
	}

	protected override void EmitFunctionBodyEnd()
	{
		if (EmitsFPOData)
			X86TargetStreamer.Of(mStreamer).EmitFPOEndProc();
	}

	/// Tells the unwinder about the prologue and the epilogues.
	void EmitSEHInstruction(MachineInstr inst)
	{
		int64 Immediate(int index) => inst[index].Imm;
		// Use the .cv_fpo directives if we're emitting CodeView on 32-bit x86.
		if (EmitsFPOData)
		{
			let target = X86TargetStreamer.Of(mStreamer);
			switch (inst.Opcode)
			{
			case X86.SEH_PushReg: target.EmitFPOPushReg((.)Immediate(0));
			case X86.SEH_StackAlloc: target.EmitFPOStackAlloc((.)Immediate(0));
			case X86.SEH_StackAlign: target.EmitFPOStackAlign((.)Immediate(0));
			case X86.SEH_SetFrame: target.EmitFPOSetFrame((.)Immediate(0));
			case X86.SEH_EndPrologue: target.EmitFPOEndPrologue();
			default: Runtime.FatalError("SEH_ directive incompatible with FPO");
			}
			return;
		}
		switch (inst.Opcode)
		{
		case X86.SEH_PushReg: mStreamer.EmitWinCFIPushReg((.)Immediate(0));
		case X86.SEH_SaveReg: mStreamer.EmitWinCFISaveReg((.)Immediate(0), (.)Immediate(1));
		case X86.SEH_SaveXMM: mStreamer.EmitWinCFISaveXMM((.)Immediate(0), (.)Immediate(1));
		case X86.SEH_StackAlloc: mStreamer.EmitWinCFIAllocStack((.)Immediate(0));
		case X86.SEH_SetFrame: mStreamer.EmitWinCFISetFrame((.)Immediate(0), (.)Immediate(1));
		case X86.SEH_PushFrame: mStreamer.EmitWinCFIPushFrame(Immediate(0) != 0);
		case X86.SEH_EndPrologue: mStreamer.EmitWinCFIEndProlog();
		case X86.SEH_BeginEpilogue: mStreamer.EmitWinCFIBeginEpilogue();
		case X86.SEH_EndEpilogue: mStreamer.EmitWinCFIEndEpilogue();
		case X86.SEH_UnwindV2Start: mStreamer.EmitWinCFIUnwindV2Start();
		case X86.SEH_UnwindVersion: mStreamer.EmitWinCFIUnwindVersion((.)Immediate(0));
		default: Runtime.FatalError("expected SEH_ instruction");
		}
	}

	protected override void EmitInlineAsmEnd(MachineInstr inst)
	{
		// If unwinding inline asm ends on a call, wineh may require insertion of a nop.
		if ((inst[InlineAsmFlag.cExtraInfo].Imm & InlineAsmFlag.cExtraMayUnwind) != 0)
			EmitNopAfterCallForWindowsEH(inst);
	}

	/// The unwinder looks up the return address of a call, and that must not be in a part of the function with other handlers or in an epilogue. Emits an
	/// instruction behind the call if it would.
	void EmitNopAfterCallForWindowsEH(MachineInstr call)
	{
		if (!mContext.mAsmInfo.UsesWindowsCFI)
			return;
		let personality = mFunc.mSource.Personality;
		let hasPersonality = (personality != null) && EHPersonality.Classify(personality).IsFunclet;
		var block = call.mParent;
		var inst = call.mNext;
		while (true)
		{
			for (; inst != null; inst = inst.mNext)
			{
				// If there is an EH_LABEL after this CALL, then there is an EH state transition after this CALL. This is exactly the situation which requires
				// NOP padding.
				if (inst.Opcode == TargetOpcode.EH_LABEL)
				{
					if (hasPersonality)
					{
						Emit(X86.NOOP);
						return;
					}
					// We actually want to continue, in case there is an SEH_BeginEpilogue instruction after the EH_LABEL. In some situations, IR is produced
					// that contains EH_LABEL pseudo-instructions, even when we are not generating IP2State tables.
					continue;
				}
				// Somewhat similarly, if the CALL is the last instruction before the SEH epilogue, then we also need a NOP. This is necessary because the
				// Windows stack unwinder will not invoke a function's exception handler if the instruction pointer is in the function prologue or epilogue.
				// We always emit a NOP before SEH_BeginEpilogue, even if there is no personality function (unwind info) for this frame. This is the same
				// behavior as MSVC.
				if (inst.Opcode == X86.SEH_BeginEpilogue)
				{
					Emit(X86.NOOP);
					return;
				}
				// The return address points to this instruction, which has the same EH state as the call itself.
				if (!inst.IsPseudo && !inst.IsMetaInstruction)
					return;
			}
			// MBB order should be finalized by this point, so falling across MBBs is expected.
			block = block.mNext;
			if (block == null)
			{
				// This should only happen with no-return functions. INT3 instead of a NOP is more clear to read, and analysis tools will understand that they
				// should not continue disassembling after the CALL.
				if (hasPersonality)
					Emit(call.mParent.mSuccessors.IsEmpty ? X86.INT3 : X86.NOOP);
				return;
			}
			inst = block.mFirst;
		}
	}
}
