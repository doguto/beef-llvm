// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/{X86InstrInfo,X86RegisterInfo,X86FrameLowering,X86ExpandPseudo}.cpp, for System V x86-64
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// The stack frame, from high to low addresses: arguments of the caller, return address, saved rbp if there is a frame
/// pointer, other saved registers, frame objects, arguments of the largest call. The stack pointer only moves in the
/// prologue, the epilogues and for allocas of variable size.
class X86InstrInfo : TargetInstrInfo
{
	/// As a frame index: the lowest address behind the arguments of calls.
	public const int cOutgoingAreaEnd = int32.MaxValue;
	/// As a frame index: the caller's stack pointer before it pushed the return address.
	public const int cIncomingArea = int32.MaxValue - 1;

	static MCRegister[6] sCalleeSaved = .(X86.RBX, X86.R12, X86.R13, X86.R14, X86.R15, X86.RBP);

	static uint8[] sCSR64Mask ~ delete _;

	public override int CopyOpcode => X86.COPY;
	public override int ImplicitDefOpcode => X86.IMPLICIT_DEF;
	public override MCRegister StatusRegister => X86.EFLAGS;

	/// The registers a function with the C calling convention preserves.
	public static uint8* CalleeSavedMask
	{
		get
		{
			if (sCSR64Mask == null)
			{
				let registerInfo = X86MCTargetDesc.RegisterInfo;
				sCSR64Mask = new uint8[registerInfo.NumRegisters / 8 + 1];
				void Preserve(MCRegister register)
				{
					sCSR64Mask[register >> 3] |= (uint8)(1 << (register & 7));
				}
				MCRegister[7] preserved = .(X86.RBX, X86.R12, X86.R13, X86.R14, X86.R15, X86.RBP, X86.RSP);
				for (let register in preserved)
				{
					Preserve(register);
					for (let part in registerInfo.GetSubRegs(register))
						Preserve(part.mRegister);
				}
			}
			return sCSR64Mask.Ptr;
		}
	}

	public override Span<MCRegister> GetCalleeSavedRegisters(MachineFunction func)
	{
		if (func.mSource.mAttributes.HasFn(.Naked))
			return .();
		return Span<MCRegister>(&sCalleeSaved, 6);
	}

	public override void GetReservedRegisters(MachineFunction func, bool[] reserved)
	{
		let registerInfo = func.mRegisterInfo;
		void Reserve(MCRegister register)
		{
			reserved[register] = true;
			for (let part in registerInfo.GetSubRegs(register))
				reserved[part.mRegister] = true;
		}
		Reserve(X86.RSP);
		Reserve(X86.RIP);
		if (HasFramePointer(func))
			Reserve(X86.RBP);
		for (int register = X86.R16; register <= X86.R31; register++)
			Reserve((.)register);
		for (int register < reserved.Count)
		{
			// The second byte of a register cannot be used together with most other registers.
			if (X86.IsHighByteReg((.)register) || X86.IsApxExtendedReg((.)register) || X86.Is32ExtendedReg((.)register))
				reserved[register] = true;
		}
	}

	public static bool HasFramePointer(MachineFunction func)
	{
		if (func.mHasVariableSizedObjects || func.mHasFramePointer)
			return true;
		let attribute = (func.mSource.mAttributes.mFn != null) ? func.mSource.mAttributes.mFn.Get("frame-pointer") : null;
		if (attribute == null)
			return false;
		return (attribute.mString == "all") || ((attribute.mString == "non-leaf") && func.mHasCalls);
	}

	static bool IsInClass(MCRegister register, uint16 regClass) => X86MCTargetDesc.RegisterInfo.GetRegClass(regClass).Contains(register);

	public override void CopyPhysReg(MachineFunction func, MachineInstr before, MCRegister dest, MCRegister source)
	{
		int opcode;
		if (IsInClass(dest, X86RegClass.GR64) && IsInClass(source, X86RegClass.GR64))
			opcode = X86.MOV64rr;
		else if (IsInClass(dest, X86RegClass.GR32) && IsInClass(source, X86RegClass.GR32))
			opcode = X86.MOV32rr;
		else if (IsInClass(dest, X86RegClass.GR16) && IsInClass(source, X86RegClass.GR16))
			opcode = X86.MOV16rr;
		else if (IsInClass(dest, X86RegClass.GR8) && IsInClass(source, X86RegClass.GR8))
			opcode = X86.MOV8rr;
		else if (X86.IsXMMReg(dest) && X86.IsXMMReg(source))
			opcode = X86.MOVAPSrr;
		else if (X86.IsYMMReg(dest) && X86.IsYMMReg(source))
			opcode = X86.VMOVAPSYrr;
		else if (X86.IsZMMReg(dest) && X86.IsZMMReg(source))
			opcode = X86.VMOVAPSZrr;
		else if (IsMaskReg(dest) && IsMaskReg(source))
			opcode = X86.KMOVWkk;
		else
			Runtime.FatalError(scope $"cannot copy {func.mRegisterInfo.GetName(source)} to {func.mRegisterInfo.GetName(dest)}");
		func.Build(before.mParent, before, opcode).Def(dest).Use(source);
	}

	public static bool IsMaskReg(MCRegister register) => (register >= X86.K0) && (register <= X86.K7);

	/// The number of a vector register, or -1.
	public static int GetVectorIndex(MCRegister register)
	{
		if (!X86.IsXMMReg(register) && !X86.IsYMMReg(register) && !X86.IsZMMReg(register))
			return -1;
		return X86MCTargetDesc.RegisterInfo.GetEncodingValue(register);
	}

	/// The vector register with a number and a size in bits.
	public static MCRegister GetVectorRegister(int index, int bits)
	{
		let first = (bits == 512) ? X86.ZMM0 : ((bits == 256) ? X86.YMM0 : X86.XMM0);
		let extended = (bits == 512) ? X86.ZMM16 : ((bits == 256) ? X86.YMM16 : X86.XMM16);
		return (.)((index < 16) ? first + index : extended + index - 16);
	}

	/// The 64-bit register around a general purpose register, or 0 if it is another one.
	public static MCRegister GetGR64(MCRegister register)
	{
		if (IsInClass(register, X86RegClass.GR64))
			return register;
		for (let outer in X86MCTargetDesc.RegisterInfo.GetSuperRegs(register))
		{
			if (IsInClass(outer, X86RegClass.GR64))
				return outer;
		}
		return 0;
	}

	/// The instructions that move a register of a class from and to memory.
	public static void GetMemoryOpcodes(MCRegisterClass regClass, out int load, out int store)
	{
		let sample = regClass.mRegisters[0];
		let size = regClass.mSpillSize;
		load = store = 0;
		if (IsMaskReg(sample))
		{
			switch (size)
			{
			case 32: load = X86.KMOVDkm; store = X86.KMOVDmk;
			case 64: load = X86.KMOVQkm; store = X86.KMOVQmk;
			default: load = X86.KMOVWkm; store = X86.KMOVWmk;
			}
		}
		else if (GetVectorIndex(sample) >= 0)
		{
			switch (size)
			{
			case 32: load = X86.MOVSSrm_alt; store = X86.MOVSSmr;
			case 64: load = X86.MOVSDrm_alt; store = X86.MOVSDmr;
			case 128: load = X86.MOVUPSrm; store = X86.MOVUPSmr;
			case 256: load = X86.VMOVUPSYrm; store = X86.VMOVUPSYmr;
			case 512: load = X86.VMOVUPSZrm; store = X86.VMOVUPSZmr;
			}
		}
		else if (GetGR64(sample) != 0)
		{
			switch (size)
			{
			case 8: load = X86.MOV8rm; store = X86.MOV8mr;
			case 16: load = X86.MOV16rm; store = X86.MOV16mr;
			case 32: load = X86.MOV32rm; store = X86.MOV32mr;
			case 64: load = X86.MOV64rm; store = X86.MOV64mr;
			}
		}
		if (load == 0)
			Runtime.FatalError(scope $"cannot spill registers of class {regClass.mName}");
	}

	static void GetSpillOpcodes(MachineFunction func, Register register, out int load, out int store) =>
		GetMemoryOpcodes(func.GetClass(register), out load, out store);

	/// Adds the operands of an address in the frame.
	public static MachineInstr AddFrameAddress(MachineInstr inst, int frameIndex, int64 offset = 0) =>
		inst.Add(.Frame(frameIndex)).Imm(1).Use(.(0)).Imm(offset).Use(.(0));

	public override void StoreToStackSlot(MachineFunction func, MachineBasicBlock block, MachineInstr before, Register source, int frameIndex)
	{
		GetSpillOpcodes(func, source, ?, let store);
		AddFrameAddress(func.Build(block, before, store), frameIndex).Use(source);
	}

	public override void LoadFromStackSlot(MachineFunction func, MachineBasicBlock block, MachineInstr before, Register dest, int frameIndex)
	{
		GetSpillOpcodes(func, dest, let load, ?);
		AddFrameAddress(func.Build(block, before, load).Def(dest), frameIndex);
	}

	public override bool ExpandPostRAPseudo(MachineFunction func, MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.MOV32r0:
			let register = inst[0].mReg;
			let zero = func.CreateInstr(X86.XOR32rr);
			zero.Def(register).Add(.() { mReg = register, mIsUndef = true }).Add(.() { mReg = register, mIsUndef = true });
			inst.mParent.Insert(zero, inst);
		default: return false;
		}
		inst.Erase();
		return true;
	}

	// Frame

	static MachineInstr AddCFI(MachineFunction func, MachineBasicBlock block, MachineInstr before, CFIKind kind, int register, int64 offset) =>
		func.Build(block, before, X86.CFI_INSTRUCTION).Imm((.)kind).Imm(register).Imm(offset);

	public enum CFIKind
	{
		DefCfaOffset,
		DefCfaRegister,
		Offset,
		DefCfa
	}

	static void AdjustStackPointer(MachineFunction func, MachineBasicBlock block, MachineInstr before, int64 amount)
	{
		if (amount == 0)
			return;
		let opcode = (amount < 0) ? X86.SUB64ri32 : X86.ADD64ri32;
		func.Build(block, before, opcode).Def((MCRegister)X86.RSP).Use((MCRegister)X86.RSP).Imm(Math.Abs(amount));
	}

	/// Allocates large frames page by page, so that the guard page is not skipped.
	static bool NeedsProbes(MachineFunction func, int64 size, out StringView symbol)
	{
		symbol = default;
		let attribute = (func.mSource.mAttributes.mFn != null) ? func.mSource.mAttributes.mFn.Get("probe-stack") : null;
		if (attribute != null)
			symbol = attribute.mString;
		return (attribute != null) && (size >= 4096);
	}

	public override void LowerFrame(MachineFunction func)
	{
		if (func.mSource.mAttributes.HasFn(.Naked))
			return;
		let hasFramePointer = HasFramePointer(func);
		func.mSavedRegisters.Remove(X86.RBP);
		let isRBPUsed = !hasFramePointer && UsesRegister(func, X86.RBP);
		if (isRBPUsed)
			func.mSavedRegisters.Add(X86.RBP);

		if (hasFramePointer && UsesRegister(func, X86.RBP))
		{
			func.mContext.ReportError(scope $"inline assembly that changes the frame pointer is not supported yet in function '{func.mSource.Name}'");
			return;
		}

		// Offsets are relative to the caller's stack pointer, that is, the address behind the return address.
		int64 offset = -8;
		if (hasFramePointer)
			offset -= 8;
		offset -= 8 * func.mSavedRegisters.Count;
		let pushed = -offset;
		for (var object in ref func.mFrameObjects)
		{
			if (object.mIsFixed)
				continue;
			offset -= object.mSize;
			let alignment = (int64)Math.Max(object.mAlign, 1);
			offset = -(int64)MathExtras.AlignTo((.)-offset, (.)alignment);
			object.mOffset = offset;
		}
		let outgoing = (int64)MathExtras.AlignTo((.)func.mMaxCallFrameSize, 16);
		func.mMaxCallFrameSize = outgoing;
		var total = -offset + outgoing;
		if (func.mHasCalls || func.mHasVariableSizedObjects || (total != pushed))
			total = (.)MathExtras.AlignTo((.)total, 16);
		let allocated = total - pushed;
		if (total > int32.MaxValue)
		{
			func.mContext.ReportError(scope $"stack frame size ({total}) exceeds limit ({int32.MaxValue}) in function '{func.mSource.Name}'");
			return;
		}

		let entry = func.mBlocks[0];
		let start = entry.mFirst;
		let registerInfo = func.mRegisterInfo;
		let needsUnwindInfo = !func.mSource.mAttributes.HasFn(.NoUnwind) || func.mSource.mAttributes.HasFn(.UWTable) || !func.mLandingPads.IsEmpty;
		int64 cfa = 8;
		void CFI(CFIKind kind, MCRegister register, int64 cfiOffset)
		{
			if (needsUnwindInfo)
				AddCFI(func, entry, start, kind, (register != 0) ? registerInfo.GetDwarfRegNum(register) : 0, cfiOffset);
		}
		if (hasFramePointer)
		{
			func.Build(entry, start, X86.PUSH64r).Use((MCRegister)X86.RBP);
			cfa += 8;
			CFI(.DefCfaOffset, 0, cfa);
			CFI(.Offset, X86.RBP, -16);
			func.Build(entry, start, X86.MOV64rr).Def((MCRegister)X86.RBP).Use((MCRegister)X86.RSP);
			CFI(.DefCfaRegister, X86.RBP, 0);
		}
		for (let register in func.mSavedRegisters)
		{
			func.Build(entry, start, X86.PUSH64r).Use(register);
			cfa += 8;
			if (!hasFramePointer)
				CFI(.DefCfaOffset, 0, cfa);
		}
		if (NeedsProbes(func, allocated, let probe))
		{
			if (probe != "inline-asm")
			{
				func.mContext.ReportError(scope $"stack probes with '{probe}' are not supported yet");
				return;
			}
			var left = allocated;
			while (left >= 4096)
			{
				AdjustStackPointer(func, entry, start, -4096);
				func.Build(entry, start, X86.MOV64mi32).Use((MCRegister)X86.RSP).Imm(1).Use(.(0)).Imm(0).Use(.(0)).Imm(0);
				left -= 4096;
				if ((allocated - left) / 4096 > 512)
				{
					func.mContext.ReportError("stack probes for very large frames are not supported yet");
					return;
				}
			}
			AdjustStackPointer(func, entry, start, -left);
		}
		else
			AdjustStackPointer(func, entry, start, -allocated);
		if (!hasFramePointer && (allocated != 0))
			CFI(.DefCfaOffset, 0, total);
		for (let register in func.mSavedRegisters)
			CFI(.Offset, register, -(hasFramePointer ? 24 : 16) - 8 * @register.Index);

		for (let block in func.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				ReplaceFrameIndices(func, inst, total, hasFramePointer);
				if (!inst.mDesc.IsReturn)
					continue;
				// Tail calls are returns too.
				var position = inst;
				let hasCode = func.mBlocks.Back != block;
				if (func.mHasVariableSizedObjects)
				{
					let saved = -(int64)(8 * func.mSavedRegisters.Count);
					AddRegisterAddress(func.Build(block, position, X86.LEA64r).Def((MCRegister)X86.RSP), X86.RBP, saved);
				}
				else
					AdjustStackPointer(func, block, position, allocated);
				var depth = pushed;
				void EpilogueCFI(CFIKind kind, MCRegister register, int64 cfiOffset)
				{
					if (needsUnwindInfo && hasCode)
						AddCFI(func, block, position, kind, (register != 0) ? registerInfo.GetDwarfRegNum(register) : 0, cfiOffset);
				}
				if (!hasFramePointer && (allocated != 0))
					EpilogueCFI(.DefCfaOffset, 0, depth);
				for (int i = func.mSavedRegisters.Count - 1; i >= 0; i--)
				{
					func.Build(block, position, X86.POP64r).Def(func.mSavedRegisters[i]);
					depth -= 8;
					if (!hasFramePointer)
						EpilogueCFI(.DefCfaOffset, 0, depth);
				}
				if (hasFramePointer)
				{
					func.Build(block, position, X86.POP64r).Def((MCRegister)X86.RBP);
					EpilogueCFI(.DefCfa, X86.RSP, 8);
				}
				// The next block starts with the state behind the prologue again.
				if (needsUnwindInfo && hasCode)
				{
					let next = func.mBlocks[func.mBlocks.IndexOf(block) + 1];
					let first = next.mFirst;
					AddCFI(func, next, first, .DefCfa, registerInfo.GetDwarfRegNum(hasFramePointer ? (MCRegister)X86.RBP : (MCRegister)X86.RSP),
						hasFramePointer ? 16 : total);
				}
			}
		}
	}

	public static MachineInstr AddRegisterAddress(MachineInstr inst, MCRegister register, int64 offset) =>
		inst.Use(register).Imm(1).Use(.(0)).Imm(offset).Use(.(0));

	static bool UsesRegister(MachineFunction func, MCRegister register)
	{
		for (let block in func.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsReg && operand.mReg.IsPhysical && operand.mIsDef && func.mRegisterInfo.RegsOverlap(operand.mReg.Physical, register))
						return true;
				}
			}
		}
		return false;
	}

	static void ReplaceFrameIndices(MachineFunction func, MachineInstr inst, int64 total, bool hasFramePointer)
	{
		for (var operand in ref inst.mOperands)
		{
			if (operand.mKind != .FrameIndex)
				continue;
			let index = operand.FrameIndex;
			MCRegister register = X86.RSP;
			int64 offset;
			if (index == cOutgoingAreaEnd)
				offset = func.mMaxCallFrameSize;
			else
			{
				let position = (index == cIncomingArea) ? 0 : func.mFrameObjects[index].mOffset;
				if (func.mHasVariableSizedObjects)
				{
					register = X86.RBP;
					offset = position + 16;
				}
				else
					offset = position + total;
			}
			operand = .Use(register);
			var displacement = ref inst.mOperands[@operand.Index + X86.AddrDisp];
			Runtime.Assert(displacement.IsImm);
			displacement.mImm += offset;
			if (!MathExtras.IsIntN(32, displacement.mImm))
				Runtime.FatalError("a stack frame offset does not fit into 32 bits");
		}
	}
}
