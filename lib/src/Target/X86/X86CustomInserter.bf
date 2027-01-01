// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp: EmitInstrWithCustomInserter
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Replaces pseudo instructions that need more than one instruction, and often more than one block, right after selection.
struct X86CustomInserter
{
	const int cAddrOperands = 5;
	const int cAddrDisp = 3;

	readonly X86Subtarget mSubtarget;
	readonly MachineFunction mFunc;
	/// The instruction to replace, and its block.
	readonly MachineInstr mInst;
	readonly MachineBasicBlock mBlock;
	readonly MDNode mDebugLoc;

	public this(X86Subtarget subtarget, MachineInstr inst, MachineBasicBlock block)
	{
		mSubtarget = subtarget;
		mFunc = block.mFunc;
		mInst = inst;
		mBlock = block;
		mDebugLoc = inst.mDebugLoc;
	}

	bool IsLP64 => mSubtarget.IsTarget64BitLP64;
	X86MachineFunctionInfo Info => (X86MachineFunctionInfo)mFunc.mInfo;
	/// Of registers for pointers.
	TargetRegisterClass PointerClass => Class(IsLP64 ? X86RegClass.GR64 : X86RegClass.GR32);
	TargetRegisterClass Class(int id) => mFunc.mRegisterInfo.GetRegClass(id);
	Register Create(TargetRegisterClass regClass) => mFunc.CreateVirtual(regClass);

	/// Adds an instruction to the end of a block.
	MachineInstr Append(MachineBasicBlock block, int opcode) => mFunc.Build(block, null, opcode, mDebugLoc).CopyMetadata(mInst);
	/// Adds an instruction in front of the one to replace, which may be in another block by now.
	MachineInstr Build(int opcode) => mFunc.Build(mInst.mParent, mInst, opcode, mDebugLoc).CopyMetadata(mInst);
	void Jump(MachineBasicBlock from, MachineBasicBlock to) => Append(from, X86.JMP_1).Block(to);
	void Branch(MachineBasicBlock from, MachineBasicBlock to, int condition) => Append(from, X86.JCC_1).Block(to).Imm(condition);
	MachineInstr PHI(MachineBasicBlock block, Register result, Register value1, MachineBasicBlock from1, Register value2, MachineBasicBlock from2) =>
		mFunc.Build(block, block.mFirst, X86.PHI, mDebugLoc).CopyMetadata(mInst).Def(result).Use(value1).Block(from1).Use(value2).Block(from2);

	/// A block for the same source, not yet in the function.
	MachineBasicBlock CreateBlock() => mFunc.CreateBlock(mBlock.mSource);
	/// Moves what follows the instruction to another block, together with the successors.
	void MoveRest(MachineBasicBlock to)
	{
		to.Splice(to.mFirst, mBlock, mInst.NextBundle, null);
		to.TransferSuccessorsAndUpdatePHIs(mBlock);
	}

	/// The displacement of an address with something added.
	static MachineOperand Displacement(MachineOperand operand, int64 offset)
	{
		var result = operand;
		if (operand.IsImm)
			result = .Imm(operand.Imm + offset);
		else
			result.Offset += offset;
		return result;
	}

	/// The address in the operands of the instruction from start on, maybe without flags of its registers.
	MachineInstr AddAddress(MachineInstr inst, int start, int64 offset = 0, bool keepFlags = true)
	{
		for (int i < cAddrOperands)
		{
			let operand = mInst[start + i];
			if (i == cAddrDisp)
				inst.Add(Displacement(operand, offset));
			else if (operand.IsReg && !keepFlags)
				inst.Use(operand.Reg);
			else
				inst.Add(operand);
		}
		return inst;
	}

	MachineInstr AddFrameReference(MachineInstr inst, int index) => X86InstrInfo.AddFrameReference(inst, index, mFunc);

	/// Whether a physical register is read behind an instruction, maybe in another block.
	static bool IsPhysRegUsedAfter(MCRegister register, MachineInstr inst)
	{
		for (var next = inst.NextBundle; next != null; next = next.NextBundle)
		{
			if (next.ReadsRegister(register, null))
				return true;
			if (next.DefinesRegister(register, null))
				return false;
		}
		bool isLive = false;
		inst.mParent.ForEachLiveOut(scope [&](liveOut) => { isLive |= (liveOut.mRegister == register) && (liveOut.mLanes != 0); });
		return isLive;
	}

	/// C++ EH creates a new target block to hold the restore code, and wires up the new block to the return destination with a normal jump.
	MachineBasicBlock CatchRet()
	{
		let target = mInst[0].Block;
		let restore = CreateBlock();
		mFunc.InsertBlock(restore, mBlock.mNext);
		restore.TransferSuccessorsAndUpdatePHIs(mBlock);
		mBlock.AddSuccessor(restore);
		mInst[0].Block = restore;
		// Marking this as an EH pad but not a funclet entry block causes PEI to restore stack pointers in the block.
		restore.mIsEHPad = true;
		mFunc.Build(restore, null, X86.JMP_4, mDebugLoc).CopyMetadata(mInst).Block(target);
		return mBlock;
	}

	public MachineBasicBlock Run()
	{
		switch (mInst.Opcode)
		{
		case X86.INDIRECT_THUNK_CALL64, X86.INDIRECT_THUNK_TCRETURN64, X86.INDIRECT_THUNK_CALL32, X86.INDIRECT_THUNK_TCRETURN32: return IndirectThunk();
		case X86.CATCHRET:
			// Only 32-bit code restores the stack pointer by hand.
			return mSubtarget.Is64Bit ? mBlock : CatchRet();
		case TargetOpcode.PREALLOCATED_SETUP:
			let info = (X86MachineFunctionInfo)mFunc.mInfo;
			info.mHasPreallocatedCall = true;
			Build(X86.SUB32ri).Def(X86.ESP).Use(X86.ESP).Imm(info.mPreallocatedStackSizes[mInst[0].Imm]);
			return Finish(mBlock);
		case TargetOpcode.PREALLOCATED_ARG:
			let info = (X86MachineFunctionInfo)mFunc.mInfo;
			X86InstrInfo.AddRegOffset(Build(X86.LEA32r).Def(mInst[0].Reg), X86.ESP, false, (.)info.mPreallocatedArgOffsets[mInst[1].Imm][mInst[2].Imm]);
			return Finish(mBlock);
		case X86.SEG_ALLOCA_32, X86.SEG_ALLOCA_64: return SegmentedAlloca();
		case X86.PROBED_ALLOCA_32, X86.PROBED_ALLOCA_64: return ProbedAlloca();
		case X86.FP80_ADDr, X86.FP80_ADDm32: return AddFP80();
		case X86.FP32_TO_INT16_IN_MEM: return FPToInt(X86.IST_Fp16m32);
		case X86.FP32_TO_INT32_IN_MEM: return FPToInt(X86.IST_Fp32m32);
		case X86.FP32_TO_INT64_IN_MEM: return FPToInt(X86.IST_Fp64m32);
		case X86.FP64_TO_INT16_IN_MEM: return FPToInt(X86.IST_Fp16m64);
		case X86.FP64_TO_INT32_IN_MEM: return FPToInt(X86.IST_Fp32m64);
		case X86.FP64_TO_INT64_IN_MEM: return FPToInt(X86.IST_Fp64m64);
		case X86.FP80_TO_INT16_IN_MEM: return FPToInt(X86.IST_Fp16m80);
		case X86.FP80_TO_INT32_IN_MEM: return FPToInt(X86.IST_Fp32m80);
		case X86.FP80_TO_INT64_IN_MEM: return FPToInt(X86.IST_Fp64m80);
		case X86.XBEGIN: return XBegin();
		case X86.VAARG_64, X86.VAARG_X32: return VAArg();
		case X86.EH_SjLj_SetJmp32, X86.EH_SjLj_SetJmp64: return SetJmp();
		case X86.EH_SjLj_LongJmp32, X86.EH_SjLj_LongJmp64: return LongJmp();
		case TargetOpcode.PATCHABLE_EVENT_CALL, TargetOpcode.PATCHABLE_TYPED_EVENT_CALL: return PatchableEventCall();
		case X86.LCMPXCHG8B: return CompareExchange8();
		case X86.LCMPXCHG16B_NO_RBX: return CompareExchange16();
		case X86.MWAITX: return MWaitX();
		case X86.PTDPBSSD: return TileDotProduct(X86.TDPBSSD);
		case X86.PTDPBSUD: return TileDotProduct(X86.TDPBSUD);
		case X86.PTDPBUSD: return TileDotProduct(X86.TDPBUSD);
		case X86.PTDPBUUD: return TileDotProduct(X86.TDPBUUD);
		case X86.PTDPBF16PS: return TileDotProduct(X86.TDPBF16PS);
		case X86.PTDPFP16PS: return TileDotProduct(X86.TDPFP16PS);
		case X86.PTCMMIMFP16PS: return TileDotProduct(X86.TCMMIMFP16PS);
		case X86.PTCMMRLFP16PS: return TileDotProduct(X86.TCMMRLFP16PS);
		case X86.PTDPBF8PS: return TileDotProduct(X86.TDPBF8PS);
		case X86.PTDPBHF8PS: return TileDotProduct(X86.TDPBHF8PS);
		case X86.PTDPHBF8PS: return TileDotProduct(X86.TDPHBF8PS);
		case X86.PTDPHF8PS: return TileDotProduct(X86.TDPHF8PS);
		case X86.PTMMULTF32PS: return TileDotProduct(X86.TMMULTF32PS);
		case X86.PTILEZERO:
			Build(X86.TILEZERO).Def(Tile(0));
			Info.mAMXProgModel = .DirectReg;
			return Finish(mBlock);
		case X86.PTILEZEROV:
			Info.mAMXProgModel = .ManagedRA;
			return mBlock;
		case X86.PTILELOADD: return TileMemory(X86.TILELOADD, X86.TILELOADD_EVEX, false);
		case X86.PTILELOADDT1: return TileMemory(X86.TILELOADDT1, X86.TILELOADDT1_EVEX, false);
		case X86.PTILESTORED: return TileMemory(X86.TILESTORED, X86.TILESTORED_EVEX, true);
		case X86.PTILELOADDRS: return TileMemory(X86.TILELOADDRS, X86.TILELOADDRS_EVEX, false);
		case X86.PTILELOADDRST1: return TileMemory(X86.TILELOADDRST1, X86.TILELOADDRST1_EVEX, false);
		case X86.PTCVTROWD2PSrri: return TileRow(X86.TCVTROWD2PSrti);
		case X86.PTCVTROWPS2BF16Hrri: return TileRow(X86.TCVTROWPS2BF16Hrti);
		case X86.PTCVTROWPS2PHHrri: return TileRow(X86.TCVTROWPS2PHHrti);
		case X86.PTCVTROWPS2BF16Lrri: return TileRow(X86.TCVTROWPS2BF16Lrti);
		case X86.PTCVTROWPS2PHLrri: return TileRow(X86.TCVTROWPS2PHLrti);
		case X86.PTILEMOVROWrri: return TileRow(X86.TILEMOVROWrti);
		case X86.PTCVTROWD2PSrre: return TileRow(X86.TCVTROWD2PSrte);
		case X86.PTCVTROWPS2BF16Hrre: return TileRow(X86.TCVTROWPS2BF16Hrte);
		case X86.PTCVTROWPS2BF16Lrre: return TileRow(X86.TCVTROWPS2BF16Lrte);
		case X86.PTCVTROWPS2PHHrre: return TileRow(X86.TCVTROWPS2PHHrte);
		case X86.PTCVTROWPS2PHLrre: return TileRow(X86.TCVTROWPS2PHLrte);
		case X86.PTILEMOVROWrre: return TileRow(X86.TILEMOVROWrte);
		case TargetOpcode.STATEPOINT, TargetOpcode.STACKMAP, TargetOpcode.PATCHPOINT:
			// As an implementation detail, STATEPOINT shares the STACKMAP format at this point in the process. We diverge later.
			PatchPointInserter.Run(mInst, mBlock);
			return mBlock;
		case X86.Int_eh_sjlj_setup_dispatch: return SjLjDispatch();
		default: return IsCMov(mInst) ? Select() : Unsupported();
		}
	}

	/// Funclets of 32-bit code, Darwin's thread local variables.
	MachineBasicBlock Unsupported() => null;

	MachineBasicBlock Finish(MachineBasicBlock next)
	{
		mInst.Erase();
		return next;
	}

	MachineBasicBlock XBegin()
	{
		// this:  xbegin fall
		// main:  s0 = -1
		// fall:  eax = XABORT_DEF; s1 = eax
		// sink:  v = phi(s0/main, s1/fall)
		let after = mBlock.mNext;
		let main = CreateBlock(), fall = CreateBlock(), sink = CreateBlock();
		mFunc.InsertBlock(main, after);
		mFunc.InsertBlock(fall, after);
		mFunc.InsertBlock(sink, after);
		if (IsPhysRegUsedAfter(X86.EFLAGS, mInst))
		{
			main.AddLiveIn(X86.EFLAGS);
			fall.AddLiveIn(X86.EFLAGS);
			sink.AddLiveIn(X86.EFLAGS);
		}
		MoveRest(sink);
		let result = mInst[0].Reg;
		let regClass = mFunc.mRegInfo.GetClass(result);
		let mainResult = Create(regClass), fallResult = Create(regClass);
		Append(mBlock, X86.XBEGIN_4).Block(fall);
		mBlock.AddSuccessor(main);
		mBlock.AddSuccessor(fall);
		Append(main, X86.MOV32ri).Def(mainResult).Imm(-1);
		Jump(main, sink);
		main.AddSuccessor(sink);
		Append(fall, X86.XABORT_DEF);
		Append(fall, TargetOpcode.COPY).Def(fallResult).Use(X86.EAX);
		fall.AddSuccessor(sink);
		PHI(sink, result, mainResult, main, fallResult, fall);
		return Finish(sink);
	}

	/// The address of the next variable argument.
	MachineBasicBlock VAArg()
	{
		// Operands: the result, the address of the va_list, the size, the kind (0: in memory, 1: in gp_offset, 2: in fp_offset) and the alignment.
		const int cIntRegisters = 6;
		const int cVectorRegisters = 8;
		let result = mInst[0].Reg;
		let size = mInst[6].Imm;
		let usesGP = mInst[7].Imm == 1, usesFP = mInst[7].Imm == 2;
		let align = mInst[8].Imm;
		let memory = mInst.MemOperands[0];
		let loaded = mFunc.CreateMemOperand(memory, memory.mFlags & ~.Store);
		let stored = mFunc.CreateMemOperand(memory, memory.mFlags & ~.Load);
		let pointer = PointerClass, offsetClass = Class(X86RegClass.GR32);
		int64 maxOffset = cIntRegisters * 8 + (usesFP ? cVectorRegisters * 16 : 0);
		let roundedSize = (size + 7) & ~7;
		MachineBasicBlock overflow = mBlock, inRegisters = null, end = mBlock;
		Register registersResult = .None, overflowResult = result, offset = .None;
		if (usesGP || usesFP)
		{
			// Branch to the overflow area if the offset is too large.
			registersResult = Create(pointer);
			overflowResult = Create(pointer);
			overflow = CreateBlock();
			inRegisters = CreateBlock();
			end = CreateBlock();
			let after = mBlock.mNext;
			mFunc.InsertBlock(inRegisters, after);
			mFunc.InsertBlock(overflow, after);
			mFunc.InsertBlock(end, after);
			MoveRest(end);
			mBlock.AddSuccessor(inRegisters);
			mBlock.AddSuccessor(overflow);
			inRegisters.AddSuccessor(end);
			overflow.AddSuccessor(end);
			offset = Create(offsetClass);
			AddAddress(Append(mBlock, X86.MOV32rm).Def(offset), 1, usesFP ? 4 : 0).With(loaded, mFunc);
			Append(mBlock, X86.CMP32ri).Use(offset).Imm(maxOffset + 8 - roundedSize);
			Branch(mBlock, overflow, X86.COND_AE);

			// The argument is in the area where registers were saved.
			let saveArea = Create(pointer);
			AddAddress(Append(inRegisters, IsLP64 ? X86.MOV64rm : X86.MOV32rm).Def(saveArea), 1, IsLP64 ? 16 : 12).With(loaded, mFunc);
			if (IsLP64)
			{
				let wideOffset = Create(pointer);
				Append(inRegisters, X86.SUBREG_TO_REG).Def(wideOffset).Imm(0).Use(offset).Imm(X86.sub_32bit);
				Append(inRegisters, X86.ADD64rr).Def(registersResult).Use(wideOffset).Use(saveArea);
			}
			else
				Append(inRegisters, X86.ADD32rr).Def(registersResult).Use(offset).Use(saveArea);
			let nextOffset = Create(offsetClass);
			Append(inRegisters, X86.ADD32ri).Def(nextOffset).Use(offset).Imm(usesFP ? 16 : 8);
			AddAddress(Append(inRegisters, X86.MOV32mr), 1, usesFP ? 4 : 0).Use(nextOffset).With(stored, mFunc);
			Jump(inRegisters, end);
		}

		// The argument is in the overflow area.
		let overflowArea = Create(pointer);
		AddAddress(Append(overflow, IsLP64 ? X86.MOV64rm : X86.MOV32rm).Def(overflowArea), 1, 8).With(loaded, mFunc);
		if (align > 8)
		{
			let sum = Create(pointer);
			Append(overflow, IsLP64 ? X86.ADD64ri32 : X86.ADD32ri).Def(sum).Use(overflowArea).Imm(align - 1);
			Append(overflow, IsLP64 ? X86.AND64ri32 : X86.AND32ri).Def(overflowResult).Use(sum).Imm(-align);
		}
		else
			Append(overflow, TargetOpcode.COPY).Def(overflowResult).Use(overflowArea);
		let nextArea = Create(pointer);
		Append(overflow, IsLP64 ? X86.ADD64ri32 : X86.ADD32ri).Def(nextArea).Use(overflowResult).Imm(roundedSize);
		AddAddress(Append(overflow, IsLP64 ? X86.MOV64mr : X86.MOV32mr), 1, 8).Use(nextArea).With(stored, mFunc);
		if (inRegisters != null)
			PHI(end, result, registersResult, inRegisters, overflowResult, overflow);
		return Finish(end);
	}

	// Selects

	/// Marks the flags as killed if nothing behind the instruction reads them.
	static bool KillFlags(MachineInstr inst)
	{
		if (IsPhysRegUsedAfter(X86.EFLAGS, inst))
			return false;
		inst.AddRegisterKilled(X86.EFLAGS, inst.Func.mRegisterInfo);
		return true;
	}

	static bool IsCMov(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.CMOV_FR16, X86.CMOV_FR16X, X86.CMOV_FR32, X86.CMOV_FR32X, X86.CMOV_FR64, X86.CMOV_FR64X, X86.CMOV_GR8, X86.CMOV_GR16, X86.CMOV_GR32,
			X86.CMOV_RFP32, X86.CMOV_RFP64, X86.CMOV_RFP80, X86.CMOV_VR64, X86.CMOV_VR128, X86.CMOV_VR128X, X86.CMOV_VR256, X86.CMOV_VR256X,
			X86.CMOV_VR512, X86.CMOV_VK1, X86.CMOV_VK2, X86.CMOV_VK4, X86.CMOV_VK8, X86.CMOV_VK16, X86.CMOV_VK32, X86.CMOV_VK64:
			return true;
		default: return false;
		}
	}

	/// Turns a select, and others with the same condition that follow, into a branch around an empty block.
	MachineBasicBlock Select()
	{
		let condition = (int)mInst[3].Imm, opposite = X86InstrInfo.GetOppositeCondition(condition);
		var last = mInst, next = mInst;
		while ((next != null) && IsCMov(next) && ((next[3].Imm == condition) || (next[3].Imm == opposite)))
		{
			last = next;
			next = MachineBasicBlock.SkipDebugForward(next.NextBundle);
		}
		// A second select may choose between the first one and the same other value. One phi node is enough then.
		if ((last == mInst) && (next != null) && (next.Opcode == mInst.Opcode) && (next[2].Reg == mInst[2].Reg) && (next[1].Reg == mInst[0].Reg) &&
			next[1].IsKill)
			return CascadedSelect(next);

		let after = mBlock.mNext;
		let falseBlock = CreateBlock(), sink = CreateBlock();
		mFunc.InsertBlock(falseBlock, after);
		mFunc.InsertBlock(sink, after);
		let callFrameSize = (int32)mFunc.mInstrInfo.GetCallFrameSizeAt(mInst);
		falseBlock.mCallFrameSize = callFrameSize;
		sink.mCallFrameSize = callFrameSize;
		if (!last.KillsRegister(X86.EFLAGS, null) && !KillFlags(last))
		{
			falseBlock.AddLiveIn(X86.EFLAGS);
			sink.AddLiveIn(X86.EFLAGS);
		}
		for (var inst = mInst; inst != last;)
		{
			let following = inst.NextBundle;
			if (inst.IsDebugInstr)
				sink.Insert(inst.RemoveFromParent());
			inst = following;
		}
		sink.Splice(null, mBlock, last.NextBundle, null);
		sink.TransferSuccessorsAndUpdatePHIs(mBlock);
		mBlock.AddSuccessor(falseBlock);
		mBlock.AddSuccessor(sink);
		falseBlock.AddSuccessor(sink);
		Branch(mBlock, sink, condition);

		// A select may use the result of one before it. The phi nodes have to use its operands instead.
		let place = sink.mFirst;
		let replaced = scope Dictionary<Register, (Register, Register)>();
		for (var inst = mInst; inst != null; inst = (inst == last) ? null : inst.NextBundle)
		{
			var falseValue = inst[1].Reg, trueValue = inst[2].Reg;
			if (inst[3].Imm == opposite)
				Swap!(falseValue, trueValue);
			if (replaced.TryGetValue(falseValue, let values1))
				falseValue = values1.0;
			if (replaced.TryGetValue(trueValue, let values2))
				trueValue = values2.1;
			mFunc.Build(sink, place, X86.PHI, mDebugLoc).CopyMetadata(mInst).Def(inst[0].Reg).Use(falseValue).Block(falseBlock).Use(trueValue).Block(mBlock);
			replaced[inst[0].Reg] = (falseValue, trueValue);
		}
		mBlock.Erase(mInst, last.NextBundle);
		return sink;
	}

	MachineBasicBlock CascadedSelect(MachineInstr second)
	{
		let after = mBlock.mNext;
		let block1 = CreateBlock(), block2 = CreateBlock(), sink = CreateBlock();
		mFunc.InsertBlock(block1, after);
		mFunc.InsertBlock(block2, after);
		mFunc.InsertBlock(sink, after);
		// The second branch reads the flags, too.
		block1.AddLiveIn(X86.EFLAGS);
		if (!second.KillsRegister(X86.EFLAGS, null) && !KillFlags(second))
		{
			block2.AddLiveIn(X86.EFLAGS);
			sink.AddLiveIn(X86.EFLAGS);
		}
		MoveRest(sink);
		mBlock.AddSuccessor(block1);
		mBlock.AddSuccessor(sink);
		block1.AddSuccessor(block2);
		block1.AddSuccessor(sink);
		block2.AddSuccessor(sink);
		Branch(mBlock, sink, (int)mInst[3].Imm);
		Branch(block1, sink, (int)second[3].Imm);
		PHI(sink, second[0].Reg, mInst[1].Reg, block2, mInst[2].Reg, mBlock).Use(mInst[2].Reg).Block(block1);
		second.Erase();
		return Finish(sink);
	}

	// Stack

	/// Touches every page of the stack between the old and the new stack pointer.
	MachineBasicBlock ProbedAlloca()
	{
		// this:  save the stack pointer, compute the final one
		// test:  leave the loop at the final one
		// block: touch the page, go to the next one
		let is64Bit = IsLP64;
		MCRegister stackPointer = is64Bit ? X86.RSP : X86.ESP;
		let test = CreateBlock(), tail = CreateBlock(), body = CreateBlock();
		let after = mBlock.mNext;
		mFunc.InsertBlock(test, after);
		mFunc.InsertBlock(body, after);
		mFunc.InsertBlock(tail, after);
		let old = Create(PointerClass), final = Create(PointerClass);
		Build(TargetOpcode.COPY).Def(old).Use(stackPointer);
		Build(is64Bit ? X86.SUB64rr : X86.SUB32rr).Def(final).Use(old).Use(mInst[1].Reg);
		Append(test, is64Bit ? X86.CMP64rr : X86.CMP32rr).Use(final).Use(stackPointer);
		Branch(test, tail, X86.COND_GE);
		test.AddSuccessor(body);
		test.AddSuccessor(tail);
		X86InstrInfo.AddRegOffset(Append(body, is64Bit ? X86.XOR64mi32 : X86.XOR32mi), stackPointer, false, 0).Imm(0);
		Append(body, is64Bit ? X86.SUB64ri32 : X86.SUB32ri).Def(stackPointer).Use(stackPointer).Imm((.)X86FrameLowering.GetStackProbeSize(mFunc));
		Jump(body, test);
		body.AddSuccessor(test);
		Append(tail, TargetOpcode.COPY).Def(mInst[0].Reg).Use(final);
		tail.Splice(null, mBlock, mInst.NextBundle, null);
		tail.TransferSuccessorsAndUpdatePHIs(mBlock);
		mBlock.AddSuccessor(test);
		return Finish(tail);
	}

	/// With split stacks, asks the runtime for memory if there is not enough on the stack.
	MachineBasicBlock SegmentedAlloca()
	{
		MCRegister stackPointer = IsLP64 ? X86.RSP : X86.ESP;
		MCRegister argument = IsLP64 ? X86.RDI : X86.EDI, returned = IsLP64 ? X86.RAX : X86.EAX;
		let allocate = CreateBlock(), bump = CreateBlock(), rest = CreateBlock();
		let pointer = PointerClass;
		let allocated = Create(pointer), bumped = Create(pointer), old = Create(pointer), limit = Create(pointer);
		let size = mInst[1].Reg;
		let after = mBlock.mNext;
		mFunc.InsertBlock(bump, after);
		mFunc.InsertBlock(allocate, after);
		mFunc.InsertBlock(rest, after);
		MoveRest(rest);
		Append(mBlock, TargetOpcode.COPY).Def(old).Use(stackPointer);
		Append(mBlock, IsLP64 ? X86.SUB64rr : X86.SUB32rr).Def(limit).Use(old).Use(size);
		Append(mBlock, IsLP64 ? X86.CMP64mr : X86.CMP32mr).Use(.None).Imm(1).Use(.None).Imm(IsLP64 ? 0x70 : mSubtarget.Is64Bit ? 0x40 : 0x30)
			.Use(mSubtarget.Is64Bit ? X86.FS : X86.GS).Use(limit);
		Branch(mBlock, allocate, X86.COND_G);
		Append(bump, TargetOpcode.COPY).Def(stackPointer).Use(limit);
		Append(bump, TargetOpcode.COPY).Def(bumped).Use(limit);
		Jump(bump, rest);
		if (mSubtarget.Is64Bit)
			Append(allocate, IsLP64 ? X86.MOV64rr : X86.MOV32rr).Def(argument).Use(size);
		else
		{
			Append(allocate, X86.SUB32ri).Def(stackPointer).Use(stackPointer).Imm(12);
			Append(allocate, X86.PUSH32r).Use(size);
		}
		let call = Append(allocate, mSubtarget.Is64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32).Add(.External("__morestack_allocate_stack_space"))
			.Add(.RegisterMask(mFunc.mRegisterInfo.GetCallPreservedMask(mFunc, CallingConv.cC)));
		if (mSubtarget.Is64Bit)
			call.ImplicitUse(argument);
		call.ImplicitDef(returned);
		if (!mSubtarget.Is64Bit)
			Append(allocate, X86.ADD32ri).Def(stackPointer).Use(stackPointer).Imm(16);
		Append(allocate, TargetOpcode.COPY).Def(allocated).Use(returned);
		Jump(allocate, rest);
		mBlock.AddSuccessor(bump);
		mBlock.AddSuccessor(allocate);
		allocate.AddSuccessor(rest);
		bump.AddSuccessor(rest);
		PHI(rest, mInst[0].Reg, allocated, allocate, bumped, bump);
		return Finish(rest);
	}

	// Calls

	String GetThunkSymbol(MCRegister register)
	{
		let isInternal = mSubtarget.UseRetpolineIndirectCalls || mSubtarget.UseRetpolineIndirectBranches;
		if (!mSubtarget.UseRetpolineExternalThunk && !isInternal)
			return "__llvm_lvi_thunk_r11";
		// When using an external thunk, we pick names that match the names GCC happens to use as well.
		let isExternal = mSubtarget.UseRetpolineExternalThunk;
		switch (register)
		{
		case X86.EAX: return isExternal ? "__x86_indirect_thunk_eax" : "__llvm_retpoline_eax";
		case X86.ECX: return isExternal ? "__x86_indirect_thunk_ecx" : "__llvm_retpoline_ecx";
		case X86.EDX: return isExternal ? "__x86_indirect_thunk_edx" : "__llvm_retpoline_edx";
		case X86.EDI: return isExternal ? "__x86_indirect_thunk_edi" : "__llvm_retpoline_edi";
		default: return isExternal ? "__x86_indirect_thunk_r11" : "__llvm_retpoline_r11";
		}
	}

	/// Copies the called address to a register for the thunk.
	MachineBasicBlock IndirectThunk()
	{
		// On 32-bit, we use one of eax, ecx, or edx that isn't already a use of the call. If none are available, use edi instead, because ebx is the PIC base
		// register and esi is the base pointer to realigned stack frames with VLAs.
		MCRegister register = 0;
		for (let candidate in mSubtarget.Is64Bit ? scope MCRegister[](X86.R11) : scope MCRegister[](X86.EAX, X86.ECX, X86.EDX, X86.EDI))
		{
			bool isUsed = false;
			for (let operand in mInst.mOperands)
				isUsed |= operand.IsReg && operand.IsUse && (operand.Reg == Register(candidate));
			if (!isUsed)
			{
				register = candidate;
				break;
			}
		}
		if (register == 0)
			CodeGenError.Fatal("calling convention incompatible with retpoline, no available registers");
		Build(TargetOpcode.COPY).Def(register).Use(mInst[0].Reg);
		mInst.RemoveOperand(0);
		mInst.Insert(0, .External(GetThunkSymbol(register)));
		int opcode;
		switch (mInst.Opcode)
		{
		case X86.INDIRECT_THUNK_CALL32: opcode = X86.CALLpcrel32;
		case X86.INDIRECT_THUNK_TCRETURN32: opcode = X86.TCRETURNdi;
		case X86.INDIRECT_THUNK_CALL64: opcode = X86.CALL64pcrel32;
		default: opcode = X86.TCRETURNdi64;
		}
		mInst.mDesc = mFunc.mInstrInfo.Get(opcode);
		mInst.Add(.Reg(register, .Implicit | .Kill));
		return mBlock;
	}

	/// The code that XRay patches in keeps the stack aligned.
	MachineBasicBlock PatchableEventCall()
	{
		mFunc.mFrame.mAdjustsStack = true;
		Build(mFunc.mInstrInfo.mCallFrameSetupOpcode).Imm(0).Imm(0).Imm(0);
		mFunc.Build(mBlock, mInst.NextBundle, mFunc.mInstrInfo.mCallFrameDestroyOpcode, mDebugLoc).CopyMetadata(mInst).Imm(0).Imm(0);
		return mBlock;
	}

	// x87 control word

	/// Sets bits of the control word and returns where the old one is.
	int SetControlWord(int64 bits)
	{
		let old = mFunc.mFrame.CreateObject(2, 2);
		AddFrameReference(Build(X86.FNSTCW16m), old);
		let oldValue = Create(Class(X86RegClass.GR32));
		AddFrameReference(Build(X86.MOVZX32rm16).Def(oldValue), old);
		let wide = Create(Class(X86RegClass.GR32));
		Build(X86.OR32ri).Def(wide).Use(oldValue, .Kill).Imm(bits);
		let narrow = Create(Class(X86RegClass.GR16));
		Build(TargetOpcode.COPY).Def(narrow).Use(wide, .Kill, X86.sub_16bit);
		let changed = mFunc.mFrame.CreateObject(2, 2);
		AddFrameReference(Build(X86.MOV16mr), changed).Use(narrow, .Kill);
		AddFrameReference(Build(X86.FLDCW16m), changed);
		return old;
	}

	/// An addition with the full precision.
	MachineBasicBlock AddFP80()
	{
		let old = SetControlWord(0x300);
		let isMemory = mInst.Opcode == X86.FP80_ADDm32;
		let sum = Build(isMemory ? X86.ADD_Fp80m32 : X86.ADD_Fp80);
		for (int i < (isMemory ? 7 : 3))
			sum.Add(mInst[i]);
		AddFrameReference(Build(X86.FLDCW16m), old);
		return Finish(mBlock);
	}

	/// A conversion that rounds towards zero.
	MachineBasicBlock FPToInt(int opcode)
	{
		let old = SetControlWord(0xC00);
		let store = Build(opcode);
		if (mInst[0].IsReg)
			store.Use(mInst[0].Reg);
		else
			store.Frame(mInst[0].Index);
		store.Imm(mInst[1].Imm).Use(mInst[2].Reg).Add(Displacement(mInst[3], 0)).Use(.None).Use(mInst[cAddrOperands].Reg);
		AddFrameReference(Build(X86.FLDCW16m), old);
		return Finish(mBlock);
	}

	// setjmp and longjmp

	bool ProtectsReturns => mFunc.mSource.mModule.GetModuleFlag("cf-protection-return") != null;

	void With(MachineInstr inst) => inst.SetMemOperands(mInst.MemOperands, mFunc);

	/// Stores the shadow stack pointer in the third slot after the first of the buffer. It is 0 without a shadow stack.
	void SaveShadowStackPointer()
	{
		let pointer = PointerClass;
		let zero = Create(pointer);
		Build(IsLP64 ? X86.XOR64rr : X86.XOR32rr).Def(zero).Use(zero, .Undef).Use(zero, .Undef);
		let shadow = Create(pointer);
		Build(IsLP64 ? X86.RDSSPQ : X86.RDSSPD).Def(shadow).Use(zero);
		With(AddAddress(Build(IsLP64 ? X86.MOV64mr : X86.MOV32mr), 1, 3 * PointerSize).Use(shadow));
	}
	int64 PointerSize => IsLP64 ? 8 : 4;

	/// Loads the base pointer from its slot.
	MachineInstr RestoreBasePointer(MachineBasicBlock block)
	{
		let info = Info;
		if (info.mRestoreBasePointerOffset == 0)
		{
			for (let register in mFunc.mRegInfo.CalleeSavedRegs)
			{
				if (Class(X86RegClass.GR64).Contains(register) || Class(X86RegClass.GR32).Contains(register))
					info.mRestoreBasePointerOffset -= (.)X86RegisterInfo.Of(mFunc).mSlotSize;
			}
		}
		return X86InstrInfo.AddRegOffset(Append(block, IsLP64 ? X86.MOV64rm : X86.MOV32rm).Def(X86RegisterInfo.Of(mFunc).mBasePointer),
			mFunc.mRegisterInfo.GetFrameRegister(mFunc), true, info.mRestoreBasePointerOffset);
	}

	MachineBasicBlock SetJmp()
	{
		// this:    buf[label] = restore; EH_SjLj_Setup restore
		// main:    v_main = 0
		// sink:    v = phi(v_main, v_restore)
		// restore: v_restore = 1, reached from longjmp
		let result = mInst[0].Reg;
		let regClass = mFunc.mRegInfo.GetClass(result);
		let mainResult = Create(regClass), restoreResult = Create(regClass);
		let main = CreateBlock(), sink = CreateBlock(), restore = CreateBlock();
		let after = mBlock.mNext;
		mFunc.InsertBlock(main, after);
		mFunc.InsertBlock(sink, after);
		mFunc.InsertBlock(restore);
		restore.mIsMachineBlockAddressTaken = true;
		MoveRest(sink);
		let machine = mSubtarget.mTM;
		if ((machine.mCodeModel == .Small) && !machine.IsPositionIndependent)
			With(AddAddress(Build(IsLP64 ? X86.MOV64mi32 : X86.MOV32mi), 1, PointerSize).Block(restore));
		else
		{
			let label = Create(PointerClass);
			if (mSubtarget.Is64Bit)
				Build(X86.LEA64r).Def(label).Use(X86.RIP).Imm(0).Use(.None).Block(restore).Use(.None);
			else
			{
				let pic = ((X86InstrInfo)mFunc.mInstrInfo).GetGlobalBaseReg(mFunc);
				Build(X86.LEA32r).Def(label).Use(pic).Imm(0).Use(.None).Add(.Block(restore, mSubtarget.ClassifyBlockAddressReference())).Use(.None);
			}
			With(AddAddress(Build(IsLP64 ? X86.MOV64mr : X86.MOV32mr), 1, PointerSize).Use(label));
		}
		if (ProtectsReturns)
			SaveShadowStackPointer();
		Build(X86.EH_SjLj_Setup).Block(restore).Add(.RegisterMask(mFunc.mRegisterInfo.NoPreservedMask));
		mBlock.AddSuccessor(main);
		mBlock.AddSuccessor(restore);
		Append(main, X86.MOV32r0).Def(mainResult);
		main.AddSuccessor(sink);
		PHI(sink, result, mainResult, main, restoreResult, restore);
		if (mFunc.mRegisterInfo.HasBasePointer(mFunc))
			RestoreBasePointer(restore).With(.FrameSetup);
		Append(restore, X86.MOV32ri).Def(restoreResult).Imm(1);
		Jump(restore, sink);
		restore.AddSuccessor(sink);
		return Finish(sink);
	}

	/// Stores the address to which the unwinder returns into the buffer of the function context.
	void StoreDispatchAddress(MachineBasicBlock dispatch, int context)
	{
		let is64Bit = PointerIs64Bit;
		let machine = mSubtarget.mTM;
		int64 offset = mSubtarget.Is64Bit ? 56 : 36;
		if ((machine.mCodeModel == .Small) && !machine.IsPositionIndependent)
		{
			X86InstrInfo.AddFrameReference(Build(is64Bit ? X86.MOV64mi32 : X86.MOV32mi), mFunc, context, offset).Block(dispatch);
			return;
		}
		let address = Create(Class(is64Bit ? X86RegClass.GR64 : X86RegClass.GR32));
		if (mSubtarget.Is64Bit)
			Build(X86.LEA64r).Def(address).Use(X86.RIP).Imm(1).Use(.None).Block(dispatch).Use(.None);
		else
			Build(X86.LEA32r).Def(address).Use(.None).Imm(1).Use(.None).Add(.Block(dispatch, mSubtarget.ClassifyBlockAddressReference())).Use(.None);
		X86InstrInfo.AddFrameReference(Build(is64Bit ? X86.MOV64mr : X86.MOV32mr), mFunc, context, offset).Use(address);
	}

	bool PointerIs64Bit => mSubtarget.IsTarget64BitLP64;

	/// The block to which the unwinder returns in the SjLj model. It reads the number of the call from the function context and goes to its landing pad.
	MachineBasicBlock SjLjDispatch()
	{
		let context = mFunc.mFrame.mFunctionContextIndex;
		// The landing pads by the numbers of the calls.
		let padsByNumber = scope List<List<MachineBasicBlock>>();
		defer { ClearAndDeleteItems!(padsByNumber); }
		for (let block in mFunc.Blocks)
		{
			if (!block.mIsEHPad)
				continue;
			var first = block.mFirst;
			while (first.IsDebugInstr)
				first = first.mNext;
			Runtime.Assert(first.IsEHLabel, "expected EH_LABEL");
			if (!mFunc.mCallSiteLandingPads.TryGetValue(first[0].Symbol, let numbers))
				continue;
			for (let number in numbers)
			{
				while (padsByNumber.Count <= number)
					padsByNumber.Add(new .());
				padsByNumber[number].Add(block);
			}
		}
		let pads = scope List<MachineBasicBlock>();
		let invokes = scope List<MachineBasicBlock>();
		for (let blocks in padsByNumber)
		{
			for (let pad in blocks)
			{
				pads.Add(pad);
				for (let pred in pad.mPredecessors)
				{
					if (!invokes.Contains(pred))
						invokes.Add(pred);
				}
			}
		}
		Runtime.Assert(!pads.IsEmpty, "No landing pad destinations for the dispatch jump table!");

		let dispatch = mFunc.CreateBlock(null), trap = mFunc.CreateBlock(null), next = mFunc.CreateBlock(null);
		dispatch.mIsEHPad = true;
		Append(trap, X86.TRAP);
		dispatch.AddSuccessor(trap);
		dispatch.AddSuccessor(next);
		mFunc.InsertBlock(dispatch);
		mFunc.InsertBlock(next);
		mFunc.InsertBlock(trap);
		StoreDispatchAddress(dispatch, context);

		let machine = mSubtarget.mTM;
		// As TargetLowering says: PIC tables hold differences.
		let kind = scope X86TargetLowering(mSubtarget).GetJumpTableEncoding();
		let table = mFunc.GetOrCreateJumpTables(kind).Add(new List<MachineBasicBlock>(pads.GetEnumerator()));
		// Add a register mask with no preserved registers. This results in all registers being marked as clobbered.
		let noneKept = MachineOperand.RegisterMask(mFunc.mRegisterInfo.NoPreservedMask);
		if (mFunc.mRegisterInfo.HasBasePointer(mFunc))
			RestoreBasePointer(dispatch).Add(noneKept);
		else
			Append(dispatch, X86.NOOP).Add(noneKept);

		// This is used as an index in a memory operand and therefore can't be SP.
		let index = Create(Class(X86RegClass.GR32_NOSP));
		X86InstrInfo.AddFrameReference(Append(dispatch, X86.MOV32rm).Def(index), mFunc, context, mSubtarget.Is64Bit ? 8 : 4);
		Append(dispatch, X86.CMP32ri).Use(index).Imm(pads.Count);
		Branch(dispatch, trap, X86.COND_AE);

		if (!mSubtarget.Is64Bit)
			Append(next, X86.JMP32m).Use(.None).Imm(4).Use(index).Add(.JumpTable(table)).Use(.None);
		else
		{
			let start = Create(Class(X86RegClass.GR64)), wideIndex = Create(Class(X86RegClass.GR64_NOSP));
			Append(next, X86.LEA64r).Def(start).Use(X86.RIP).Imm(1).Use(.None).Add(.JumpTable(table)).Use(.None);
			Append(next, X86.SUBREG_TO_REG).Def(wideIndex).Imm(0).Use(index).Imm(X86.sub_32bit);
			if (kind == .BlockAddress)
				Append(next, X86.JMP64m).Use(start).Imm(8).Use(wideIndex).Imm(0).Use(.None);
			else if (kind == .LabelDifference32)
			{
				let offset = Create(Class(X86RegClass.GR32)), wideOffset = Create(Class(X86RegClass.GR64)), target = Create(Class(X86RegClass.GR64));
				Append(next, X86.MOV32rm).Def(offset).Use(start).Imm(4).Use(wideIndex).Imm(0).Use(.None);
				Append(next, X86.MOVSX64rr32).Def(wideOffset).Use(offset);
				Append(next, X86.ADD64rr).Def(target).Use(wideOffset).Use(start);
				Append(next, X86.JMP64r).Use(target);
			}
			else
				CodeGenError.Fatal("SjLj exceptions with this kind of jump table");
		}
		for (let pad in pads)
		{
			if (!next.mSuccessors.Contains(pad))
				next.AddSuccessor(pad);
		}

		let formerPads = scope List<MachineBasicBlock>();
		for (let block in invokes)
		{
			// Remove the landing pad successor from the invoke block and replace it with the new dispatch block.
			for (int i = block.mSuccessors.Count - 1; i >= 0; i--)
			{
				let successor = block.mSuccessors[i];
				if (!successor.mIsEHPad)
					continue;
				block.RemoveSuccessor(i);
				formerPads.Add(successor);
			}
			block.AddSuccessor(dispatch);

			// Find the invoke call and mark all of the callee-saved registers as 'implicit defined' so that they're spilled. This prevents code from moving
			// instructions to before the EH block, where they will never be executed.
			var call = block.LastBundle;
			while ((call != null) && !call.IsCall)
				call = call.PrevBundle;
			if (call == null)
				continue;
			let used = scope List<Register>();
			for (let operand in ref call.mOperands)
			{
				if (operand.IsReg)
					used.Add(operand.Reg);
			}
			for (let register in mFunc.mRegInfo.CalleeSavedRegs)
			{
				if (!used.Contains(register))
					call.Def(register, .ImplicitDefine | .Dead);
			}
		}
		// Mark all former landing pads as non-landing pads. The dispatch is the only landing pad now.
		for (let pad in formerPads)
			pad.mIsEHPad = false;
		return Finish(mBlock);
	}

	/// Pops what longjmp skips from the shadow stack, and returns the block that goes on.
	MachineBasicBlock FixShadowStack()
	{
		let is64Bit = IsLP64;
		let pointer = PointerClass;
		let after = mBlock.mNext;
		let check = CreateBlock(), fall = CreateBlock(), fix = CreateBlock(), prepare = CreateBlock(), loop = CreateBlock(), sink = CreateBlock();
		for (let block in MachineBasicBlock[](check, fall, fix, prepare, loop, sink))
			mFunc.InsertBlock(block, after);
		sink.Splice(sink.mFirst, mBlock, mInst, null);
		sink.TransferSuccessorsAndUpdatePHIs(mBlock);
		mBlock.AddSuccessor(check);

		// Is there a shadow stack?
		var zero = Create(Class(X86RegClass.GR32));
		Append(check, X86.MOV32r0).Def(zero);
		if (is64Bit)
		{
			let wide = Create(pointer);
			Append(check, X86.SUBREG_TO_REG).Def(wide).Imm(0).Use(zero).Imm(X86.sub_32bit);
			zero = wide;
		}
		let current = Create(pointer);
		Append(check, is64Bit ? X86.RDSSPQ : X86.RDSSPD).Def(current).Use(zero);
		Append(check, is64Bit ? X86.TEST64rr : X86.TEST32rr).Use(current).Use(current);
		Branch(check, sink, X86.COND_E);
		check.AddSuccessor(sink);
		check.AddSuccessor(fall);

		// Does it have to grow?
		let previous = Create(pointer);
		With(AddAddress(Append(fall, is64Bit ? X86.MOV64rm : X86.MOV32rm).Def(previous), 0, 3 * PointerSize, false));
		let difference = Create(pointer);
		Append(fall, is64Bit ? X86.SUB64rr : X86.SUB32rr).Def(difference).Use(previous).Use(current);
		Branch(fall, sink, X86.COND_BE);
		fall.AddSuccessor(sink);
		fall.AddSuccessor(fix);

		// incssp only reads the low 8 bits of the number of slots.
		let slots = Create(pointer);
		Append(fix, is64Bit ? X86.SHR64ri : X86.SHR32ri).Def(slots).Use(difference).Imm(is64Bit ? 3 : 2);
		Append(fix, is64Bit ? X86.INCSSPQ : X86.INCSSPD).Use(slots);
		let blocks = Create(pointer);
		Append(fix, is64Bit ? X86.SHR64ri : X86.SHR32ri).Def(blocks).Use(slots).Imm(8);
		Branch(fix, sink, X86.COND_E);
		fix.AddSuccessor(sink);
		fix.AddSuccessor(prepare);

		// Two times 128 for each 256.
		let count = Create(pointer);
		Append(prepare, is64Bit ? X86.SHL64ri : X86.SHL32ri).Def(count).Use(blocks).Imm(1);
		let step = Create(pointer);
		Append(prepare, is64Bit ? X86.MOV64ri32 : X86.MOV32ri).Def(step).Imm(128);
		prepare.AddSuccessor(loop);
		let next = Create(pointer), counter = Create(pointer);
		PHI(loop, counter, count, prepare, next, loop);
		Append(loop, is64Bit ? X86.INCSSPQ : X86.INCSSPD).Use(step);
		Append(loop, is64Bit ? X86.DEC64r : X86.DEC32r).Def(next).Use(counter);
		Branch(loop, loop, X86.COND_NE);
		loop.AddSuccessor(sink);
		loop.AddSuccessor(loop);
		return sink;
	}

	MachineBasicBlock LongJmp()
	{
		let is64Bit = IsLP64;
		let target = Create(PointerClass);
		let load = is64Bit ? X86.MOV64rm : X86.MOV32rm;
		let block = ProtectsReturns ? FixShadowStack() : mBlock;
		// The frame pointer, the label and the stack pointer. The registers of the address live until the last load.
		With(AddAddress(Build(load).Def(is64Bit ? X86.RBP : X86.EBP), 0, 0, false).With(.FrameDestroy));
		With(AddAddress(Build(load).Def(target), 0, PointerSize, false));
		With(AddAddress(Build(load).Def(X86RegisterInfo.Of(mFunc).mStackPointer), 0, 2 * PointerSize).With(.FrameDestroy));
		Build(is64Bit ? X86.JMP64r : X86.JMP32r).Use(target);
		return Finish(block);
	}

	// Instructions that need rbx, which may be the base pointer

	bool BasePointerIsRBX
	{
		get
		{
			let register = X86RegisterInfo.Of(mFunc).mBasePointer;
			return mFunc.mRegisterInfo.HasBasePointer(mFunc) && ((register == X86.RBX) || (register == X86.EBX));
		}
	}

	/// Saves the base pointer in a virtual register.
	Register SaveBasePointer()
	{
		let register = X86RegisterInfo.Of(mFunc).mBasePointer;
		if (!mBlock.IsLiveIn(register))
			mBlock.AddLiveIn(register);
		let saved = Create(Class(X86RegClass.GR64));
		Build(TargetOpcode.COPY).Def(saved).Use(X86.RBX);
		return saved;
	}

	/// In 32-bit code the instruction takes four registers, and esi can be the base pointer. So few are left that the address should only need one.
	MachineBasicBlock CompareExchange8()
	{
		if (mSubtarget.Is64Bit || !mFunc.mRegisterInfo.HasBasePointer(mFunc) || !mInst[X86.AddrIndexReg].Reg.IsValid)
			return mBlock;
		let address = Create(PointerClass);
		// The copies to these four registers are glued to the instruction.
		var place = mInst;
		while (place != mBlock.mFirst)
		{
			let before = place.PrevBundle;
			if (!before.DefinesRegister(X86.EAX, null) && !before.DefinesRegister(X86.EBX, null) && !before.DefinesRegister(X86.ECX, null) &&
				!before.DefinesRegister(X86.EDX, null))
				break;
			place = before;
		}
		let lea = mFunc.Build(mBlock, place, X86.LEA32r, mInst.mDebugLoc).Def(address);
		for (int i < cAddrOperands)
		{
			if (mInst[i].IsReg)
				lea.Use(mInst[i].Reg);
			else
				lea.Add(mInst[i]);
		}
		mInst[X86.AddrBaseReg].ChangeToRegister(address, .None);
		mInst[X86.AddrScaleAmt].Imm = 1;
		mInst[X86.AddrIndexReg].Reg = .None;
		mInst[X86.AddrDisp].ChangeToImmediate(0);
		mInst[X86.AddrSegmentReg].Reg = .None;
		return mBlock;
	}

	MachineBasicBlock CompareExchange16()
	{
		if (BasePointerIsRBX)
		{
			let saved = SaveBasePointer();
			let result = Create(Class(X86RegClass.GR64));
			AddAddress(Build(X86.LCMPXCHG16B_SAVE_RBX).Def(result), 0).Add(mInst[cAddrOperands]).Use(saved);
		}
		else
		{
			Build(TargetOpcode.COPY).Def(X86.RBX).Add(mInst[cAddrOperands]);
			AddAddress(Build(X86.LCMPXCHG16B), 0);
		}
		return Finish(mBlock);
	}

	MachineBasicBlock MWaitX()
	{
		if (BasePointerIsRBX)
		{
			let register = X86RegisterInfo.Of(mFunc).mBasePointer;
			if (!mBlock.IsLiveIn(register))
				mBlock.AddLiveIn(register);
		}
		Build(TargetOpcode.COPY).Def(X86.ECX).Use(mInst[0].Reg);
		Build(TargetOpcode.COPY).Def(X86.EAX).Use(mInst[1].Reg);
		if (BasePointerIsRBX)
		{
			let saved = SaveBasePointer();
			Build(X86.MWAITX_SAVE_RBX).Def(Create(Class(X86RegClass.GR64))).Use(mInst[2].Reg).Use(saved);
		}
		else
		{
			Build(TargetOpcode.COPY).Def(X86.EBX).Use(mInst[2].Reg);
			Build(X86.MWAITXrrr);
		}
		return Finish(mBlock);
	}

	// Tiles

	/// The tile register whose number is in an operand.
	Register Tile(int operand) => .((uint32)(X86.TMM0 + mInst[operand].Imm));

	MachineBasicBlock TileDotProduct(int opcode)
	{
		Build(opcode).Def(Tile(0)).Use(Tile(0), .Undef).Use(Tile(1), .Undef).Use(Tile(2), .Undef);
		return Finish(mBlock);
	}

	MachineBasicBlock TileMemory(int opcode, int evexOpcode, bool isStore)
	{
		let inst = Build(mSubtarget.HasEGPR ? evexOpcode : opcode);
		if (isStore)
			AddAddress(inst, 0).Use(Tile(cAddrOperands), .Undef);
		else
			AddAddress(inst.Def(Tile(0)), 1);
		return Finish(mBlock);
	}

	MachineBasicBlock TileRow(int opcode)
	{
		Build(opcode).Add(mInst[0]).Use(Tile(1), .Undef).Add(mInst[2]);
		return Finish(mBlock);
	}
}
