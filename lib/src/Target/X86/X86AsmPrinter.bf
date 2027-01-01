// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/{X86AsmPrinter,X86MCInstLower}.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Turns machine instructions into the ones that the assembler knows.
class X86AsmPrinter : AsmPrinter
{
	/// Whether indirect calls through R11 get a prefix that makes room for patching. (indirect_branch_cs_prefix)
	readonly bool mHasIndirectCSPrefix;
	/// Whether __tls_get_addr is called through the global offset table.
	readonly bool mUsesGOTForTLS;

	public this(Module module, TargetMachine machine, MCStreamer streamer) : base(module, machine, streamer)
	{
		mObjectFile.mDebugThreadLocalSpecifier = X86.S_DTPOFF;
		mObjectFile.mImageRelativeSpecifier = X86.S_COFF_IMGREL;
		mHasIndirectCSPrefix = module.GetModuleFlag("indirect_branch_cs_prefix") != null;
		let useGOT = module.GetModuleFlag("RtLibUseGOT") as ConstantInt;
		mUsesGOTForTLS = (useGOT != null) && !useGOT.IsNullValue && machine.mOptions.mX86RelaxRelocations;
	}

	protected override uint16 PLTSpecifier => X86.S_PLT;
	protected override uint16 GOTPCRelSpecifier => X86.S_GOTPCREL;
	/// An offset from the GOT.
	public override MCExpr GetPICJumpTableBaseExpr(int index)
	{
		// X86-64 uses RIP relative addressing based on the jump table label.
		let subtarget = (X86CodeGenSubtarget)mFunc.mSubtarget;
		if (subtarget.mFeatures.Is64Bit)
			return base.GetPICJumpTableBaseExpr(index);
		// Otherwise, the reference is relative to the PIC base.
		return MCSymbolRefExpr.Create(mFunc.PICBaseSymbol, mContext);
	}

	protected override MCExpr LowerCustomJumpTableEntry(MachineBasicBlock block) => MCSymbolRefExpr.Create(block.Symbol, mContext, X86.S_GOTOFF);
	X86Subtarget Features => ((X86CodeGenSubtarget)mFunc.mSubtarget).mFeatures;

	protected override void EmitStartOfFile()
	{
		if (IsCOFF)
			EmitStartOfCOFFFile();
		else
			EmitPropertyNote();
		mStreamer.EmitSyntaxDirective();
	}

	void EmitPropertyNote()
	{
		// Assemble feature flags that may require creation of a note section.
		uint32 features = 0;
		if (mModule.GetModuleFlag("cf-protection-branch") != null)
			features |= ELF.GNU_PROPERTY_X86_FEATURE_1_IBT;
		if (mModule.GetModuleFlag("cf-protection-return") != null)
			features |= ELF.GNU_PROPERTY_X86_FEATURE_1_SHSTK;
		if (features == 0)
			return;
		// Emit a .note.gnu.property section with the flags.
		let current = mStreamer.mCurrentSection;
		mStreamer.SwitchSection(mContext.GetELFSection(".note.gnu.property", ELF.SHT_NOTE, ELF.SHF_ALLOC));
		// Emitting note header.
		let wordSize = mContext.mAsmInfo.mCodePointerSize;
		mStreamer.EmitValueToAlignment((.)wordSize);
		mStreamer.EmitIntValue(4, 4); // The size of the name.
		mStreamer.EmitIntValue((.)wordSize + 8, 4); // The size of the property.
		mStreamer.EmitIntValue(ELF.NT_GNU_PROPERTY_TYPE_0, 4);
		mStreamer.EmitBytes("GNU\0");
		// Emitting an Elf_Prop for the CET properties.
		mStreamer.EmitInt32((.)ELF.GNU_PROPERTY_X86_FEATURE_1_AND);
		mStreamer.EmitInt32(4); // The size of the data.
		mStreamer.EmitInt32((.)features);
		mStreamer.EmitValueToAlignment((.)wordSize);
		mStreamer.SwitchSection(current);
	}

	FaultMaps mFaultMaps = new .(this) ~ delete _;

	/// FAULTING_OP <def>, <kind>, <block of the handler>, <opcode>, <operands>
	void EmitFaulting(MachineInstr inst)
	{
		let handler = inst[2].Block.Symbol;
		let label = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(label);
		mFaultMaps.Record((.)inst[1].Imm, label, handler);
		let result = scope MCInst((.)inst[3].Imm);
		if (inst[0].Reg.IsValid)
			result.AddReg(inst[0].Reg.Physical);
		for (int i = 4; i < inst.NumOperands; i++)
			LowerOperand(inst[i], result);
		Comment(scope $"on-fault: {handler.mName}");
		Emit(result);
	}

	protected override void EmitEndOfFile()
	{
		if (IsCOFF)
		{
			if (EmitEndOfCOFFFile())
				return;
		}
		else
			mFaultMaps.Serialize();
		// Emit __morestack address if needed for indirect calls.
		if (mMachine.mCodeModel != .Large)
			return;
		let symbol = mContext.LookupSymbol("__morestack_addr");
		if (symbol == null)
			return;
		mStreamer.SwitchSection(mContext.ObjectFileInfo.ReadOnlySection);
		mStreamer.EmitLabel(symbol);
		mStreamer.EmitSymbolValue(mContext.GetOrCreateSymbol("__morestack"), 8);
	}

	protected override void EmitBlockEnd(MachineBasicBlock block)
	{
		EmitTrap(block);
		EndBlockSection(block);
		// Branches go to the start of the next block.
		EmitShadowPadding();
	}

	void EmitTrap(MachineBasicBlock block)
	{
		let features = Features;
		if (!features.HardenSlsRet && !features.HardenSlsIJmp)
			return;
		let last = block.LastNonDebug;
		if (last == null)
			return;
		bool isIndirectJump = last.IsIndirectBranch;
		switch (last.Opcode)
		{
		case X86.TAILJMPr, X86.TAILJMPm, X86.TAILJMPr64, X86.TAILJMPm64, X86.TAILJMPr64_REX, X86.TAILJMPm64_REX: isIndirectJump = true;
		}
		// Keeps the processor from running into what comes behind.
		if ((features.HardenSlsRet && last.IsReturn && !last.IsCall) || (features.HardenSlsIJmp && isIndirectJump))
			EmitUncounted(scope MCInst(X86.INT3));
	}

	// Operands

	MCSymbol GetOperandSymbol(in MachineOperand operand)
	{
		if (operand.IsGlobal)
		{
			if (operand.TargetFlags == X86II.MO_COFFSTUB)
				return GetCOFFStub(operand.Global);
			let symbol = GetSymbolPreferLocal(operand.Global);
			return (operand.TargetFlags == X86II.MO_DLLIMPORT) ? mContext.GetOrCreateSymbol(scope $"__imp_{symbol.mName}") : symbol;
		}
		if (operand.IsExternalSymbol)
		{
			let name = Mangler.AppendName(.. scope .(), operand.SymbolName, mLayout);
			return mContext.GetOrCreateSymbol((operand.TargetFlags == X86II.MO_DLLIMPORT) ? scope:: $"__imp_{name}" : name);
		}
		if (operand.IsSymbol)
			return operand.Symbol;
		if (operand.IsBlock)
			return operand.Block.Symbol;
		if (operand.IsJumpTable)
			return mFunc.GetJTISymbol(operand.Index);
		if (operand.IsConstantPool)
			return GetConstantSymbol(operand.Index);
		if (operand.IsBlockAddress)
			return GetBlockAddressSymbol(operand.BlockAddress.Block);
		Runtime.FatalError("this operand has no symbol");
	}

	static uint16 GetSpecifier(int targetFlags)
	{
		switch (targetFlags)
		{
		// The symbol says it all.
		case X86II.MO_NO_FLAG, X86II.MO_DLLIMPORT, X86II.MO_COFFSTUB: return X86.S_None;
		case X86II.MO_SECREL: return X86.S_COFF_SECREL;
		case X86II.MO_TLSGD: return X86.S_TLSGD;
		case X86II.MO_TLSLD: return X86.S_TLSLD;
		case X86II.MO_TLSLDM: return X86.S_TLSLDM;
		case X86II.MO_GOTTPOFF: return X86.S_GOTTPOFF;
		case X86II.MO_INDNTPOFF: return X86.S_INDNTPOFF;
		case X86II.MO_TPOFF: return X86.S_TPOFF;
		case X86II.MO_DTPOFF: return X86.S_DTPOFF;
		case X86II.MO_NTPOFF: return X86.S_NTPOFF;
		case X86II.MO_GOTNTPOFF: return X86.S_GOTNTPOFF;
		case X86II.MO_GOTPCREL: return X86.S_GOTPCREL;
		case X86II.MO_GOTPCREL_NORELAX: return X86.S_GOTPCREL_NORELAX;
		case X86II.MO_GOT: return X86.S_GOT;
		case X86II.MO_GOTOFF: return X86.S_GOTOFF;
		case X86II.MO_PLT: return X86.S_PLT;
		case X86II.MO_ABS8: return X86.S_ABS8;
		default: CodeGenError.Fatal(scope $"no ELF relocation for the target flag {targetFlags} of an operand");
		}
	}

	MCExpr LowerSymbol(in MachineOperand operand)
	{
		let symbol = GetOperandSymbol(operand);
		MCExpr expr;
		if (operand.TargetFlags == X86II.MO_PIC_BASE_OFFSET)
		{
			// Subtract the pic base.
			expr = MCBinaryExpr.CreateSub(symbol, mFunc.PICBaseSymbol, mContext);
			if (operand.IsJumpTable)
			{
				// If .set directive is supported, use it to reduce the number of relocations the assembler will generate for differences between local
				// labels. This is only safe when the symbols are in the same section so we are restricting it to jumptable references.
				let label = mContext.CreateTempSymbol();
				mStreamer.EmitAssignment(label, expr);
				expr = MCSymbolRefExpr.Create(label, mContext);
			}
		}
		else
			expr = MCSymbolRefExpr.Create(symbol, mContext, GetSpecifier(operand.TargetFlags));
		if (!operand.IsJumpTable && !operand.IsBlock && (operand.Offset != 0))
			expr = MCBinaryExpr.CreateAdd(expr, MCConstantExpr.Create(operand.Offset, mContext), mContext);
		return expr;
	}

	void LowerOperand(in MachineOperand operand, MCInst result)
	{
		if (operand.IsReg)
		{
			// Ignore all implicit register operands.
			if (!operand.IsImplicit)
				result.AddReg(operand.Reg.IsValid ? operand.Reg.Physical : 0);
		}
		else if (operand.IsImm)
			result.AddImm(operand.Imm);
		// Ignore call clobbers.
		else if (!operand.IsRegMask)
			result.AddExpr(LowerSymbol(operand));
	}

	void Lower(MachineInstr inst, MCInst result)
	{
		result.mOpcode = (.)inst.Opcode;
		for (let operand in ref inst.mOperands)
		{
			// Returns also list the registers with the results.
			if (result.NumOperands == inst.mDesc.NumOperands)
				break;
			LowerOperand(operand, result);
		}
		if (X86EncodingOptimization.OptimizeVEX3ToVEX2(result) || X86EncodingOptimization.OptimizeShiftRotateWithImmediateOne(result) ||
			X86EncodingOptimization.OptimizeVPCMPWithImmediateOneOrSix(result) || X86EncodingOptimization.OptimizeMOVSX(result) ||
			(!Features.Is64Bit && (X86EncodingOptimization.OptimizeINCDEC(result) || X86EncodingOptimization.OptimizeMOV(result))) ||
			X86EncodingOptimization.OptimizeToFixedRegisterOrShortImmediateForm(result))
			return;
		// Handle a few special cases to eliminate operand modifiers.
		switch ((int)result.mOpcode)
		{
		// Turn into regular MULX by duplicating the destination.
		case X86.MULX32Hrr: DuplicateDestination(result, X86.MULX32rr);
		case X86.MULX32Hrm: DuplicateDestination(result, X86.MULX32rm);
		case X86.MULX64Hrr: DuplicateDestination(result, X86.MULX64rr);
		case X86.MULX64Hrm: DuplicateDestination(result, X86.MULX64rm);
		case X86.EH_RETURN, X86.EH_RETURN64:
			result.Clear();
			result.mOpcode = (.)ReturnOpcode;
		// Lower to the correct jump instruction.
		case X86.TAILJMPr: result.mOpcode = (.)X86.JMP32r;
		case X86.TAILJMPm: result.mOpcode = (.)X86.JMP32m;
		case X86.TAILJMPr64: result.mOpcode = (.)X86.JMP64r;
		case X86.TAILJMPm64: result.mOpcode = (.)X86.JMP64m;
		case X86.TAILJMPr64_REX: result.mOpcode = (.)X86.JMP64r_REX;
		case X86.TAILJMPm64_REX: result.mOpcode = (.)X86.JMP64m_REX;
		case X86.TAILJMPd, X86.TAILJMPd64: result.mOpcode = (.)X86.JMP_1;
		case X86.TAILJMPd_CC, X86.TAILJMPd64_CC: result.mOpcode = (.)X86.JCC_1;
		case X86.MASKMOVDQU, X86.VMASKMOVDQU:
			if (Features.Is64Bit)
				result.mFlags = X86.IP_HAS_AD_SIZE;
		case X86.BSF16rm, X86.BSF16rr, X86.BSF32rm, X86.BSF32rr, X86.BSF64rm, X86.BSF64rr:
			// Add an REP prefix to BSF instructions so that new processors can recognize as TZCNT, which has better performance than BSF. BSF and TZCNT
			// have different interpretations on ZF bit. So make sure it won't be used later.
			if (!mFunc.mSource.HasOptSize && inst.RegisterDefIsDead(X86.EFLAGS, null))
				result.mFlags = X86.IP_HAS_REPEAT;
		}
	}

	static void DuplicateDestination(MCInst inst, int opcode)
	{
		let old = scope MCInst();
		old.CopyFrom(inst);
		inst.Clear();
		inst.mOpcode = (.)opcode;
		inst.Add(old[0]);
		for (int i < old.NumOperands)
			inst.Add(old[i]);
	}

	/// Whether the bytes of the pseudo instruction have to be as they are, without padding for branches.
	static bool HasFixedLayout(int opcode)
	{
		switch (opcode)
		{
		case X86.PATCHABLE_OP, X86.PATCHABLE_RET, X86.PATCHABLE_TAIL_CALL, X86.PATCHABLE_EVENT_CALL, X86.PATCHABLE_TYPED_EVENT_CALL,
			X86.PATCHABLE_FUNCTION_ENTER, X86.TLS_addr64, X86.TLS_base_addr64, X86.TLS_desc64,
			X86.TLS_addr32, X86.TLS_base_addr32, X86.TLS_desc32, X86.TLS_addrX32, X86.TLS_base_addrX32, X86.STATEPOINT, X86.FAULTING_OP, X86.PATCHPOINT: return true;
		default: return false;
		}
	}

	void AllowPadding(bool isAllowed)
	{
		mStreamer.mAllowsAutoPadding = isAllowed;
		mStreamer.EmitRawComment(isAllowed ? "autopadding" : "noautopadding");
	}

	// Instructions

	/// Emits an instruction that is not a part of the bytes behind a stack map.
	void EmitUncounted(MCInst inst)
	{
		inst.mMode = mStreamer.mMode;
		mStreamer.EmitInstruction(inst);
	}

	void Emit(MCInst inst)
	{
		EmitUncounted(inst);
		CountForShadow(inst);
	}
	void Emit(int opcode) => Emit(scope MCInst(opcode));

	protected override void EmitInstruction(MachineInstr inst)
	{
		// Add comments for values loaded from constant pool.
		if (mIsVerbose)
			EmitTargetComments(inst);
		if (inst.mIsCompressed && mStreamer.ShowsEncoding)
		{
			let encoding = inst.mDesc.mTSFlags & X86II.EncodingMask;
			mStreamer.AddComment(scope $"EVEX TO {(encoding == X86II.LEGACY) ? "LEGACY" : ((encoding == X86II.VEX) ? "VEX" : "EVEX")} Compression ", false);
		}
		let opcode = inst.Opcode;
		let stopsPadding = mStreamer.mAllowsAutoPadding && HasFixedLayout(opcode);
		if (stopsPadding)
			AllowPadding(false);
		defer
		{
			if (stopsPadding)
				AllowPadding(true);
		}
		bool isTailJump = false;
		switch (opcode)
		{
		case X86.SEH_PushReg, X86.SEH_SaveReg, X86.SEH_SaveXMM, X86.SEH_StackAlloc, X86.SEH_StackAlign, X86.SEH_SetFrame, X86.SEH_PushFrame,
			X86.SEH_EndPrologue, X86.SEH_BeginEpilogue, X86.SEH_EndEpilogue, X86.SEH_UnwindV2Start, X86.SEH_UnwindVersion:
			EmitSEHInstruction(inst);
			return;
		case X86.EH_RETURN, X86.EH_RETURN64:
			// Lower these as normal, but add some comments.
			Comment(scope $"eh_return, addr: %{mContext.mRegisterInfo.GetAsmName(inst[0].Reg.Physical)}");
		case X86.TAILJMPd64:
			EmitIndirectPrefix(inst);
			if (mImportCallOptimization && IsImportedFunction(inst[0]))
				RecordImportCall(cImportBranch);
			isTailJump = true;
			Comment("TAILCALL");
		case X86.TAILJMPr, X86.TAILJMPm, X86.TAILJMPd, X86.TAILJMPd_CC, X86.TAILJMPr64, X86.TAILJMPm64, X86.TAILJMPd64_CC, X86.TAILJMPm64_REX,
			X86.TAILJMPr64_REX:
			if (mImportCallOptimization)
				RecordTailCall(inst);
			isTailJump = true;
			Comment("TAILCALL");
		case X86.CALL64pcrel32:
			EmitIndirectPrefix(inst);
			if (mImportCallOptimization && IsImportedFunction(inst[0]))
			{
				RecordImportCall(cImportCall);
				// The linker needs a REX prefix and five more bytes.
				Emit(X86.REX64_PREFIX);
				EmitCallWithNop(inst, 5);
				return;
			}
		case X86.CALL64r:
			if (mImportCallOptimization)
			{
				Runtime.Assert(inst[0].Reg.Physical == X86.RAX, "indirect calls go through RAX for the import call optimization");
				RecordImportCall(cIndirectCall);
				EmitCallWithNop(inst, 3);
				return;
			}
		case X86.CALL64m:
			if (mImportCallOptimization && IsCallToCFGuard(inst))
				RecordImportCall(cGuardCall);
		case X86.JMP64r:
			if (mImportCallOptimization && HasJumpTableInfoInBlock(inst))
				RecordImportCall((.)(cSwitchTableFirst + mContext.mRegisterInfo.GetEncodingValue(inst[0].Reg.Physical)));
		case X86.JMP16r, X86.JMP16m, X86.JMP32r, X86.JMP32m, X86.JMP64m:
			if (mImportCallOptimization && HasJumpTableInfoInBlock(inst))
				CodeGenError.Fatal("Unexpected JMP instruction was emitted for a jump-table when import call optimization was enabled");
		case X86.JCC_1:
			// The prefix 3EH tells the processor that the branch will probably be taken.
			if (CodeGenTuning.sEnableBranchHint && ((X86CodeGenSubtarget)mFunc.mSubtarget).mFeatures.HasBranchHint)
			{
				let index = inst.mParent.mSuccessors.IndexOf(inst[0].Block);
				if ((index >= 0) && (inst.mParent.GetSuccessorProbability(index) > .Get((uint32)CodeGenTuning.sBranchHintThreshold, 100)))
					Emit(X86.DS_PREFIX);
			}
		case X86.ENDBR32, X86.ENDBR64:
			// The place to patch is behind this one.
			if ((mPatchableEntry == null) || (mPatchableEntry != mFunctionBegin) || (inst != mFunc.FirstBlock.mFirst))
				break;
			Emit(opcode);
			mPatchableEntry = mContext.CreateTempSymbol("patch");
			mStreamer.EmitLabel(mPatchableEntry);
			return;
		case X86.FENTRY_CALL:
			Emit(scope MCInst(CallOpcode)..AddExpr(MCSymbolRefExpr.Create(mContext.GetOrCreateSymbol("__fentry__"), mContext)));
			return;
		case X86.PATCHABLE_OP:
			EmitPatchableOp(inst);
			return;
		case X86.PATCHABLE_FUNCTION_ENTER:
			EmitPatchableEntry();
			return;
		case X86.PATCHABLE_RET:
			EmitPatchableReturn(inst);
			return;
		case X86.PATCHABLE_TAIL_CALL:
			EmitPatchableTailCall(inst);
			return;
		case X86.PATCHABLE_EVENT_CALL, X86.PATCHABLE_TYPED_EVENT_CALL:
			EmitEventCall(inst, opcode == X86.PATCHABLE_TYPED_EVENT_CALL);
			return;
		case X86.KCFI_CHECK:
			EmitKCFICheck(inst);
			return;
		case X86.TLS_addr64, X86.TLS_base_addr64, X86.TLS_desc64, X86.TLS_addrX32, X86.TLS_base_addrX32, X86.TLS_addr32, X86.TLS_base_addr32, X86.TLS_desc32:
			EmitTLSAddress(inst);
			return;
		case X86.MOVPC32r:
			EmitPICBase(inst);
			return;
		case X86.ADD32ri:
			if (inst[2].TargetFlags == X86II.MO_GOT_ABSOLUTE_ADDRESS)
			{
				// The symbol is relative to this place, and the register has the address of the base.
				let here = mContext.CreateTempSymbol();
				mStreamer.EmitLabel(here);
				let address = MCBinaryExpr.CreateAdd(MCSymbolRefExpr.Create(GetOperandSymbol(inst[2]), mContext),
					MCBinaryExpr.CreateSub(here, mFunc.PICBaseSymbol, mContext), mContext);
				Emit(scope MCInst(X86.ADD32ri)..AddReg(inst[0].Reg.Physical)..AddReg(inst[1].Reg.Physical)..AddExpr(address));
				return;
			}
		case X86.MORESTACK_RET:
			Emit(ReturnOpcode);
			return;
		case X86.MORESTACK_RET_RESTORE_R10:
			// Return, then restore R10.
			Emit(X86.RET64);
			Emit(scope MCInst(X86.MOV64rr)..AddReg(X86.R10)..AddReg(X86.RAX));
			return;
		case X86.STATEPOINT:
			EmitStatepoint(inst);
			return;
		case X86.FAULTING_OP:
			EmitFaulting(inst);
			return;
		case X86.STACKMAP:
			EmitStackMap(inst);
			return;
		case X86.PATCHPOINT:
			EmitPatchPoint(inst);
			return;
		case X86.UBSAN_UD1:
			Emit(scope MCInst(X86.UD1Lm)..AddReg(X86.EAX)..AddReg(X86.EAX)..AddImm(1)..AddReg(0)..AddImm(inst[0].Imm)..AddReg(0));
			return;
		case X86.CLEANUPRET:
			// Lower these as normal, but add some comments.
			Comment("CLEANUPRET");
			Emit(ReturnOpcode);
			return;
		case X86.CATCHRET:
			Comment("CATCHRET");
			Emit(scope MCInst(ReturnOpcode)..AddReg(Features.Is64Bit ? X86.RAX : X86.EAX));
			return;
		case X86.ASAN_CHECK_MEMACCESS:
			CodeGenError.Fatal(scope $"'{mFunc.mSource.Name}': output for {mFunc.mInstrInfo.GetName(opcode)} is not supported yet");
		}
		let lowered = scope MCInst();
		Lower(inst, lowered);
		if (inst.IsCall)
		{
			EmitCall(lowered);
			// Since tail calls transfer control without leaving a stack frame, there is never a need for NOP padding tail calls.
			if (!isTailJump)
				EmitNopAfterCallForWindowsEH(inst);
		}
		else
			Emit(lowered);
	}

	// FIXME: We can use NOOPL on 32-bit targets with FeatureNOPL.
	int MaxNopSize => Features.Is64Bit ? Features.MaxNopSize : 2;
	int ReturnOpcode => Features.Is64Bit ? X86.RET64 : X86.RET32;
	int CallOpcode => Features.Is64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32;

	/// Loads the address of a label that is in the middle of the two instructions.
	void EmitPICBase(MachineInstr inst)
	{
		let label = mFunc.PICBaseSymbol;
		Emit(scope MCInst(X86.CALLpcrel32)..AddExpr(MCSymbolRefExpr.Create(label, mContext)));
		let changesCFA = mStreamer.HasActiveFrame && !mFunc.mFrameLowering.HasFP(mFunc);
		if (changesCFA)
		{
			mStreamer.EmitCFIAdjustCfaOffset(4);
			((X86MachineFunctionInfo)mFunc.mInfo).mHasCFIAdjustCfa = true;
		}
		mStreamer.EmitLabel(label);
		Emit(scope MCInst(X86.POP32r)..AddReg(inst[0].Reg.Physical));
		if (changesCFA)
			mStreamer.EmitCFIAdjustCfaOffset(-4);
	}


	/// Writes a no-op of at most count bytes that the processor decodes fast, and returns its size.
	int EmitNop(int count)
	{
		let size = Math.Min(count, MaxNopSize);
		if (size == 1)
		{
			Emit(X86.NOOP);
			return 1;
		}
		if (size == 2)
		{
			Emit(scope MCInst(X86.XCHG16ar)..AddReg(X86.AX)..AddReg(X86.AX));
			return 2;
		}
		for (int i = 10; i < size; i++)
			mStreamer.EmitBytes("\x66");
		let isWide = (size == 6) || (size >= 9);
		let hasIndex = (size == 5) || (size == 6) || (size >= 8);
		Emit(scope MCInst(isWide ? X86.NOOPW : X86.NOOPL)..AddReg(X86.RAX)..AddImm(1)..AddReg(hasIndex ? X86.RAX : 0)
			..AddImm((size >= 7) ? 512 : ((size >= 4) ? 8 : 0))..AddReg((size >= 10) ? X86.CS : 0));
		return size;
	}

	protected override void EmitNops(int count)
	{
		for (int i < count)
			Emit(X86.NOOP);
	}

	/// Makes sure that the first instruction has enough bytes to be overwritten at once.
	void EmitPatchableOp(MachineInstr inst)
	{
		var next = inst.mNext;
		while ((next != null) && next.IsMetaInstruction)
			next = next.mNext;
		let minSize = (int)inst[0].Imm;
		if ((next != null) && !next.IsInlineAsm)
		{
			let lowered = scope MCInst();
			Lower(next, lowered);
			let bytes = scope List<uint8>();
			let emitter = X86MCTargetDesc.CreateCodeEmitter(mContext);
			defer delete emitter;
			emitter.EncodeInstruction(lowered, bytes, scope .());
			if (bytes.Count >= minSize)
				return;
		}
		let subtarget = ((X86CodeGenSubtarget)mFunc.mSubtarget).mFeatures;
		let cpu = mFunc.mSource.HasFnAttribute("target-cpu") ? mFunc.mSource.GetFnAttribute("target-cpu").mString : mMachine.mCPU;
		if ((minSize == 2) && !subtarget.Is64Bit && subtarget.IsTargetWindowsMSVC && (cpu.IsEmpty || (cpu == "pentium3")))
		{
			// For compatibility reasons, when targetting MSVC, it is important to generate a 'legacy' NOP in the form of a 8B FF MOV EDI, EDI. Some tools
			// rely specifically on this pattern to be able to patch a function. This is only for 32-bit targets, when using /arch:IA32 or /arch:SSE.
			let move = scope MCInst();
			move.mOpcode = X86.MOV32rr_REV;
			move.AddReg(X86.EDI);
			move.AddReg(X86.EDI);
			mStreamer.EmitInstruction(move);
			return;
		}
		EmitNop(minSize);
	}

	// Checks of the types of functions

	/// The code for a type must not look like an instruction where indirect jumps can go.
	static uint32 MaskKCFIType(uint32 value)
	{
		// ENDBR64 and ENDBR32
		for (let invalid in uint32[?](0xFA1E0FF3, 0xFB1E0FF3))
		{
			// The check uses the negated value, so mask that as well.
			if ((invalid == value) || ((0 &- invalid) == value))
				return value + 1;
		}
		return value;
	}

	/// Keeps the entry of the function aligned behind size bytes and the no-ops for patching.
	void EmitKCFIPadding(int size)
	{
		let alignment = (int)mFunc.mAlign;
		let rest = (size + GetCount("patchable-function-prefix")) % alignment;
		EmitNops((rest == 0) ? 0 : (alignment - rest));
	}

	protected override void EmitKCFIType()
	{
		let source = mFunc.mSource;
		if (source.mModule.GetModuleFlag("kcfi") == null)
			return;
		ConstantInt type = null;
		if (source.mMetadata != null)
		{
			for (let attachment in source.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.KCFIType)
					type = (ConstantInt)((ValueAsMetadata)attachment.mNode.mOperands[0]).Value;
			}
		}
		if (type == null)
		{
			EmitKCFIPadding(0);
			return;
		}
		// Emit a function symbol for the type data to avoid unreachable instruction warnings from binary validation tools, and use the same
		// linkage as the parent function. Note that using local linkage would result in duplicate symbols for weak parent functions.
		let symbol = mContext.GetOrCreateSymbol(scope $"__cfi_{source.Name}");
		EmitLinkage(source, symbol);
		mStreamer.EmitSymbolAttribute(symbol, .TypeFunction);
		mStreamer.EmitLabel(symbol);
		// Embed the type hash in an instruction to avoid special casing object file parsers.
		EmitKCFIPadding(5);
		MCRegister target = X86.EAX;
		if (source.mModule.GetModuleFlag("kcfi-arity") != null)
		{
			// The register tells the number of arguments in registers, or 7 if some are on the stack.
			int arity = 0;
			if (((X86MachineFunctionInfo)mFunc.mInfo).mArgumentStackSize > 0)
				arity = 7;
			else
			{
				for (let liveIn in mFunc.mRegInfo.mLiveIns)
				{
					for (let regClass in int[?](X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64))
					{
						if (mFunc.mRegisterInfo.GetRegClass(regClass).Contains(liveIn.mPhysical))
						{
							arity++;
							break;
						}
					}
				}
			}
			MCRegister[8] registers = .(X86.EAX, X86.ECX, X86.EDX, X86.EBX, X86.ESP, X86.EBP, X86.ESI, X86.EDI);
			target = registers[arity];
		}
		Emit(scope MCInst(X86.MOV32ri)..AddReg(target)..AddImm(MaskKCFIType((.)type.mValue.ZExtValue)));
		let end = mContext.CreateTempSymbol("cfi_func_end");
		mStreamer.EmitLabel(end);
		mStreamer.EmitELFSize(symbol, MCBinaryExpr.CreateSub(end, symbol, mContext));
	}

	void EmitKCFICheck(MachineInstr inst)
	{
		if (!Features.Is64Bit)
			CodeGenError.Fatal("checks of KCFI types are only supported on 64-bit x86");
		let address = inst[0].Reg.Physical;
		let type = MaskKCFIType((.)inst[1].Imm);
		// The check is immediately before the call. If the call target is in R10, we can clobber R11 for the check instead. The type is negated,
		// so that the check itself contains no target for other calls.
		let temporary = (address == X86.R10) ? X86.R11D : X86.R10D;
		Emit(scope MCInst(X86.MOV32ri)..AddReg(temporary)..AddImm(0 &- type));
		Emit(scope MCInst(X86.ADD32rm)..AddReg(0)..AddReg(temporary)..AddReg(address)..AddImm(1)..AddReg(0)
			..AddImm(-(GetCount("patchable-function-prefix") + 4))..AddReg(0));
		let pass = mContext.CreateTempSymbol();
		Emit(scope MCInst(X86.JCC_1)..AddExpr(MCSymbolRefExpr.Create(pass, mContext))..AddImm(X86.COND_E));
		let trap = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(trap);
		Emit(X86.TRAP);
		// Tell the kernel where the traps are.
		let text = mStreamer.mCurrentSection;
		uint32 flags = ELF.SHF_LINK_ORDER | ELF.SHF_ALLOC;
		if (text.mGroup != null)
			flags |= ELF.SHF_GROUP;
		mStreamer.PushSection();
		mStreamer.SwitchSection(mContext.GetELFSection(".kcfi_traps", ELF.SHT_PROGBITS, flags, 0, (text.mGroup != null) ? text.mGroup.mName : "", true,
			text.mUniqueID, text.mBegin));
		let location = mContext.CreateLinkerPrivateTempSymbol();
		mStreamer.EmitLabel(location);
		mStreamer.EmitAbsoluteSymbolDiff(trap, location, 4);
		mStreamer.PopSection();
		mStreamer.EmitLabel(pass);
	}

	void EmitIndirectPrefix(MachineInstr inst)
	{
		if (!mHasIndirectCSPrefix)
			return;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsImplicit && !operand.IsDef && (operand.Reg == .(X86.R11)))
			{
				Emit(X86.CS_PREFIX);
				return;
			}
		}
	}

	/// Calls the runtime for the address of a thread local variable. The linker replaces these sequences, so they consist of fixed bytes.
	void EmitTLSAddress(MachineInstr inst)
	{
		let symbol = GetOperandSymbol(inst[3]);
		MCExpr Reference(uint16 specifier) => MCSymbolRefExpr.Create(symbol, mContext, specifier);
		MCInst AddMemory(MCInst inst, MCRegister baseReg, MCExpr displacement) =>
			inst.AddReg(baseReg).AddImm(1).AddReg(0).AddExpr(displacement).AddReg(0);
		let is64Bit = Features.Is64Bit, isLP64 = Features.IsTarget64BitLP64;
		if ((inst.Opcode == X86.TLS_desc64) || (inst.Opcode == X86.TLS_desc32))
		{
			MCRegister result = isLP64 ? X86.RAX : X86.EAX;
			Emit(AddMemory(scope MCInst(isLP64 ? X86.LEA64r : X86.LEA32r)..AddReg(result), is64Bit ? X86.RIP : X86.EBX, Reference(X86.S_TLSDESC)));
			Emit(AddMemory(scope MCInst(is64Bit ? X86.CALL64m : X86.CALL32m), result, Reference(X86.S_TLSCALL)));
			return;
		}
		if (!is64Bit)
		{
			let isGeneral = inst.Opcode == X86.TLS_addr32;
			let address = scope MCInst(X86.LEA32r)..AddReg(X86.EAX);
			if (isGeneral && !mUsesGOTForTLS)
				address.AddReg(0).AddImm(1).AddReg(X86.EBX).AddExpr(Reference(X86.S_TLSGD)).AddReg(0);
			else
				AddMemory(address, X86.EBX, Reference(isGeneral ? X86.S_TLSGD : X86.S_TLSLDM));
			Emit(address);
			let getAddress32 = mContext.GetOrCreateSymbol("___tls_get_addr");
			if (mUsesGOTForTLS)
				Emit(AddMemory(scope MCInst(X86.CALL32m), X86.EBX, MCSymbolRefExpr.Create(getAddress32, mContext, X86.S_GOT)));
			else
				Emit(scope MCInst(X86.CALLpcrel32)..AddExpr(MCSymbolRefExpr.Create(getAddress32, mContext, X86.S_PLT)));
			return;
		}
		let needsPadding = (inst.Opcode == X86.TLS_addr64) || (inst.Opcode == X86.TLS_addrX32);
		if (needsPadding && isLP64)
			Emit(X86.DATA16_PREFIX);
		Emit(AddMemory(scope MCInst(X86.LEA64r)..AddReg(X86.RDI), X86.RIP, Reference(needsPadding ? X86.S_TLSGD : X86.S_TLSLD)));
		let getAddress = mContext.GetOrCreateSymbol("__tls_get_addr");
		if (needsPadding)
		{
			if (!mUsesGOTForTLS)
				Emit(X86.DATA16_PREFIX);
			Emit(X86.DATA16_PREFIX);
			Emit(X86.REX64_PREFIX);
		}
		if (mUsesGOTForTLS)
			Emit(AddMemory(scope MCInst(X86.CALL64m), X86.RIP, MCSymbolRefExpr.Create(getAddress, mContext, X86.S_GOTPCREL)));
		else
			Emit(scope MCInst(X86.CALL64pcrel32)..AddExpr(MCSymbolRefExpr.Create(getAddress, mContext, X86.S_PLT)));
	}
}
