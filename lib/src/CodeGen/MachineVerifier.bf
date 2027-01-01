// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineVerifier.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Finds machine code that breaks the rules that passes rely on.
class MachineVerifier
{
	class BlockInfo
	{
		public bool mIsReachable;
		/// Virtual registers that are read before any definition in the block, each with a reader.
		public Dictionary<Register, MachineInstr> mLiveIn = new .() ~ delete _;
		/// Virtual registers.
		public HashSet<Register> mKilled = new .() ~ delete _;
		public HashSet<Register> mLiveOut = new .() ~ delete _;
		public BitVector mPhysicalLiveOut = new .() ~ delete _;
		/// Defined in front of the block, not killed and not in mLiveOut.
		public HashSet<Register> mPassed = new .() ~ delete _;
		/// Has to be live at the end although the block does not define it.
		public HashSet<Register> mRequired = new .() ~ delete _;

		public bool Require(Register register) => register.IsVirtual && !mLiveOut.Contains(register) && mRequired.Add(register);
		public bool IsLiveOut(Register register) => mLiveOut.Contains(register) || mPassed.Contains(register);
	}

	struct StackState
	{
		public int64 mEntry;
		public int64 mExit;
		public bool mEntryIsSetup;
		public bool mExitIsSetup;
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MachineRegisterInfo mRegInfo;
	readonly String mErrors;
	readonly StringView mBanner;
	int mErrorCount;
	/// Writes instructions into messages, made when first needed.
	AsmWriter mWriter ~ delete _;

	/// By block number.
	BlockInfo[] mBlocks ~ DeleteContainerAndItems!(_);
	BitVector mReserved = new .() ~ delete _;
	HashSet<Register> mLive = new .() ~ delete _;
	BitVector mPhysicalLive = new .() ~ delete _;
	List<Register> mDefined = new .() ~ delete _;
	List<Register> mDead = new .() ~ delete _;
	List<Register> mKilled = new .() ~ delete _;
	List<uint8*> mMasks = new .() ~ delete _;
	MachineInstr mFirstNonPHI;
	MachineInstr mFirstTerminator;

	this(MachineFunction func, String errors, StringView banner)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
		mErrors = errors;
		mBanner = banner;
		mBlocks = new .[func.NumBlockIDs];
		for (var info in ref mBlocks)
			info = new .();
		mPhysicalLive.Resize(mRegisterInfo.NumRegisters);
		if (mRegInfo.mReservedFrozen)
			mReserved.Set(mRegInfo.mReserved);
		else
			mRegisterInfo.GetReservedRegs(func, mReserved);
	}

	/// Appends a message for each problem. The banner says when the check ran.
	public static bool Verify(MachineFunction func, String errors, StringView banner = "")
	{
		// The rest of such a function was compiled in another way.
		if (func.Has(.FailedISel))
			return true;
		let verifier = scope MachineVerifier(func, errors, banner);
		verifier.VerifyFunction();
		if (verifier.mErrorCount == 0)
			return true;
		errors.AppendF($"Found {verifier.mErrorCount} machine code errors.");
		return false;
	}

	bool IsReserved(Register register) => register.IsPhysical && mReserved[register.Physical];
	bool IsAllocatable(MCRegister register) => mRegisterInfo.IsInAllocatableClass(register) && !mReserved[register];
	bool IsLive(Register register) => register.IsVirtual ? mLive.Contains(register) : mPhysicalLive[register.Physical];

	// Messages

	void Report(StringView message)
	{
		if ((mErrorCount++ == 0) && !mBanner.IsEmpty)
			mErrors.AppendF($"# {mBanner}\n");
		mErrors.AppendF($"*** Bad machine code: {message} ***\n- function:    {mFunc.mSource.Name}\n");
	}

	void Report(StringView message, MachineBasicBlock block)
	{
		Report(message);
		mErrors.Append("- basic block: ");
		block.PrintName(mErrors);
		if (block.mSource != null)
			mErrors.Append(" ", block.mSource.Name);
		mErrors.Append("\n");
	}

	MIRPrinter MakePrinter()
	{
		if (mWriter == null)
		{
			mWriter = AsmWriter.ForModule(mFunc.mSource.mModule);
			mWriter.EnterFunction(mFunc.mSource);
		}
		return new .(mFunc, mWriter, mErrors);
	}

	void Report(StringView message, MachineInstr inst)
	{
		Report(message, inst.mParent);
		mErrors.Append("- instruction: ");
		let printer = MakePrinter();
		printer.PrintInstr(inst);
		delete printer;
		mErrors.Append("\n");
	}

	void Report(StringView message, MachineInstr inst, int operand)
	{
		Report(message, inst);
		mErrors.AppendF($"- operand {operand}:   ");
		let printer = MakePrinter();
		printer.PrintOperand(inst, operand);
		delete printer;
		mErrors.Append("\n");
	}

	// The function

	void VerifyFunction()
	{
		if (mFunc.Has(.NoVRegs) && (mRegInfo.NumVirtual > 0))
			Report("Function has NoVRegs property but there are VReg operands");
		if (mFunc.FirstBlock == null)
			return;
		MarkReachable();
		for (let block in mFunc.Blocks)
		{
			CheckDuplicates(block, block.mPredecessors, "MBB has duplicate entries in its predecessor list.");
			CheckDuplicates(block, block.mSuccessors, "MBB has duplicate entries in its successor list.");
		}
		VerifyStackFrame();
		VerifyStackProtector();
		for (let block in mFunc.Blocks)
			VerifyBlock(block);
		VerifyDataFlow();
		for (let entry in mFunc.mCallSites)
		{
			if (!entry.key.IsCall)
				Report("Call site info referencing instruction that is not call");
		}
		if (mFunc.mSource.Subprogram == null)
			return;
		let numbers = scope HashSet<int32>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				if ((inst.mDebugInstrNum != 0) && !numbers.Add(inst.mDebugInstrNum))
					Report("Instruction has a duplicated value tracking number", inst);
			}
		}
	}

	void CheckDuplicates(MachineBasicBlock block, List<MachineBasicBlock> list, StringView message)
	{
		if (list.Count < 2)
			return;
		let seen = scope HashSet<MachineBasicBlock>();
		for (let other in list)
		{
			if (!seen.Add(other))
			{
				Report(message, block);
				return;
			}
		}
	}

	void MarkReachable()
	{
		let work = scope List<MachineBasicBlock>();
		void Visit(MachineBasicBlock block)
		{
			let info = mBlocks[block.mNumber];
			if (info.mIsReachable)
				return;
			info.mIsReachable = true;
			work.Add(block);
		}
		Visit(mFunc.FirstBlock);
		while (!work.IsEmpty)
		{
			for (let successor in work.PopBack().mSuccessors)
				Visit(successor);
		}
	}

	/// The call frames that are open have to be the same on all ways to a block.
	void VerifyStackFrame()
	{
		if (mInstrInfo.mCallFrameSetupOpcode < 0)
			return;
		let states = scope StackState[mFunc.NumBlockIDs];
		let visited = scope bool[mFunc.NumBlockIDs];
		// Blocks on the way from the entry with the index of the next successor.
		let path = scope List<(MachineBasicBlock block, int next)>();
		path.Add((mFunc.FirstBlock, 0));
		visited[mFunc.FirstBlock.mNumber] = true;
		VerifyStackFrame(mFunc.FirstBlock, null, states, visited);
		while (!path.IsEmpty)
		{
			ref (MachineBasicBlock block, int next) top = ref path.Back;
			if (top.next >= top.block.mSuccessors.Count)
			{
				path.PopBack();
				continue;
			}
			let from = top.block;
			let successor = from.mSuccessors[top.next++];
			if (visited[successor.mNumber])
				continue;
			visited[successor.mNumber] = true;
			VerifyStackFrame(successor, from, states, visited);
			path.Add((successor, 0));
		}
	}

	void VerifyStackFrame(MachineBasicBlock block, MachineBasicBlock from, StackState[] states, bool[] visited)
	{
		var state = StackState();
		if (from != null)
		{
			state.mEntry = state.mExit = states[from.mNumber].mExit;
			state.mEntryIsSetup = state.mExitIsSetup = states[from.mNumber].mExitIsSetup;
		}
		if (block.mCallFrameSize != -state.mEntry)
		{
			Report("Call frame size on entry does not match value computed from predecessor", block);
			mErrors.AppendF($"Call frame size on entry {block.mCallFrameSize} does not match value computed from predecessor {-state.mEntry}\n");
		}
		for (let inst in block.Instructions)
		{
			if (!mInstrInfo.IsFrameInstr(inst))
				continue;
			if (!mFunc.Has(.IsSSA) && !mFunc.mFrame.mAdjustsStack)
				Report("AdjustsStack not set in presence of a frame pseudo instruction.", inst);
			let size = mInstrInfo.GetFrameTotalSize(inst);
			if (mInstrInfo.IsFrameSetup(inst))
			{
				if (state.mExitIsSetup)
					Report("FrameSetup is after another FrameSetup", inst);
				state.mExit -= size;
				state.mExitIsSetup = true;
				continue;
			}
			if (!state.mExitIsSetup)
				Report("FrameDestroy is not after a FrameSetup", inst);
			else if (Math.Abs(state.mExit) != size)
			{
				Report("FrameDestroy <n> is after FrameSetup <m>", inst);
				mErrors.AppendF($"FrameDestroy <{size}> is after FrameSetup <{Math.Abs(state.mExit)}>.\n");
			}
			state.mExit += size;
			state.mExitIsSetup = false;
		}
		states[block.mNumber] = state;
		for (let predecessor in block.mPredecessors)
		{
			let other = states[predecessor.mNumber];
			if (visited[predecessor.mNumber] && ((other.mExit != state.mEntry) || (other.mExitIsSetup != state.mEntryIsSetup)))
			{
				Report("The exit stack state of a predecessor is inconsistent.", block);
				mErrors.AppendF($"Predecessor {predecessor} has exit state ({other.mExit}, {other.mExitIsSetup}), while {block} has entry state ({state.mEntry}, {state.mEntryIsSetup}).\n");
			}
		}
		for (let successor in block.mSuccessors)
		{
			let other = states[successor.mNumber];
			if (visited[successor.mNumber] && ((other.mEntry != state.mExit) || (other.mEntryIsSetup != state.mExitIsSetup)))
			{
				Report("The entry stack state of a successor is inconsistent.", block);
				mErrors.AppendF($"Successor {successor} has entry state ({other.mEntry}, {other.mEntryIsSetup}), while {block} has exit state ({state.mExit}, {state.mExitIsSetup}).\n");
			}
		}
		if ((block.LastBundle != null) && block.LastBundle.IsReturn)
		{
			if (state.mExitIsSetup)
				Report("A return block ends with a FrameSetup.", block);
			if (state.mExit != 0)
				Report("A return block ends with a nonzero stack adjustment.", block);
		}
	}

	/// The stack protector has to be next to the return address.
	void VerifyStackProtector()
	{
		let frame = mFunc.mFrame;
		if ((frame.mStackProtectorIndex < 0) || (frame.mStackSize == 0))
			return;
		let start = frame[frame.mStackProtectorIndex].mOffset;
		let end = start + frame[frame.mStackProtectorIndex].mSize;
		for (int i < frame.IndexEnd)
		{
			let object = frame[i];
			if ((i == frame.mStackProtectorIndex) || object.IsDead || (object.mStackID != 0) || object.IsVariableSized || object.mIsSpillSlot)
				continue;
			if ((start < object.mOffset + object.mSize) && (object.mOffset < end))
			{
				Report("Stack protector overlaps with another stack object");
				return;
			}
			if (start <= object.mOffset)
			{
				Report("Stack protector is not the top-most object on the stack");
				return;
			}
		}
	}

	// Blocks

	void VerifyBlock(MachineBasicBlock block)
	{
		BeginBlock(block);
		MachineInstr bundle = null;
		bool isInBundle = false;
		for (let inst in block.AllInstructions)
		{
			if (inst.mParent != block)
			{
				Report("Bad instruction parent pointer", block);
				continue;
			}
			if (isInBundle && !inst.IsBundledWithPred)
				Report("Missing BundledPred flag, BundledSucc was set on predecessor", inst);
			if (!isInBundle && inst.IsBundledWithPred)
				Report("BundledPred flag is set, but BundledSucc not set on predecessor", inst);
			if (!inst.IsInsideBundle)
			{
				if (bundle != null)
					EndBundle(block);
				bundle = inst;
				if (inst.IsTerminator)
					mFirstTerminator = mFirstTerminator ?? inst;
				else if ((mFirstTerminator != null) && (mFirstTerminator.Opcode != TargetOpcode.G_INVOKE_REGION_START))
					Report("Non-terminator instruction after the first terminator", inst);
			}
			else if (bundle == null)
				Report("No bundle header", inst);
			if (VerifyInstr(inst))
			{
				for (int i < inst.NumOperands)
				{
					if (inst[i].mParent != inst)
						Report("Instruction has operand with wrong parent set", inst);
					VerifyOperand(inst, i);
				}
			}
			isInBundle = inst.IsBundledWithSucc;
		}
		if (bundle != null)
			EndBundle(block);
		if (isInBundle)
			Report("BundledSucc flag set on last instruction in block", block.mLast);
		let info = mBlocks[block.mNumber];
		for (let register in mLive)
			info.mLiveOut.Add(register);
		info.mPhysicalLiveOut.Set(mPhysicalLive);
	}

	void BeginBlock(MachineBasicBlock block)
	{
		mFirstTerminator = null;
		mFirstNonPHI = null;
		let tracksLiveness = mFunc.Has(.TracksLiveness);
		if (!mFunc.Has(.NoPHIs) && tracksLiveness && !block.IsEntry && !block.mIsEHPad && !block.mIsInlineAsmBrIndirectTarget)
		{
			for (let liveIn in block.mLiveIns)
			{
				if (!IsAllocatable(liveIn.mRegister))
					continue;
				Report("MBB has allocatable live-in, but isn't entry, landing-pad, or inlineasm-br-indirect-target.", block);
				mErrors.Append("- p. register: ");
				mRegisterInfo.PrintRegister(liveIn.mRegister, mErrors);
				mErrors.Append("\n");
			}
		}
		if ((block.mAddressTakenSource != null) && !block.mAddressTakenSource.HasAddressTaken)
			Report("ir-block-address-taken is associated with basic block not used by a blockaddress.", block);
		int landingPads = 0;
		for (let successor in block.mSuccessors)
		{
			landingPads += successor.mIsEHPad ? 1 : 0;
			if (successor.mFunc != mFunc)
				Report("MBB has successor that isn't part of the function.", block);
			if (!successor.IsPredecessor(block))
			{
				Report("Inconsistent CFG", block);
				mErrors.AppendF($"MBB is not in the predecessor list of the successor {successor}.\n");
			}
		}
		for (let predecessor in block.mPredecessors)
		{
			if (predecessor.mFunc != mFunc)
				Report("MBB has predecessor that isn't part of the function.", block);
			if (!predecessor.IsSuccessor(block))
			{
				Report("Inconsistent CFG", block);
				mErrors.AppendF($"MBB is not in the successor list of the predecessor {predecessor}.\n");
			}
		}
		if ((landingPads > 1) && !EHPersonality.Classify(mFunc.mSource.Personality).IsScoped)
			Report("MBB has more than one landing pad successor", block);
		VerifyBranches(block);

		mLive.Clear();
		mPhysicalLive.Clear();
		if (tracksLiveness)
		{
			for (let liveIn in block.mLiveIns)
				AddPhysical(liveIn.mRegister);
		}
		let pristine = scope BitVector();
		mFunc.mFrame.GetPristineRegs(mFunc, pristine);
		for (let register in pristine)
			AddPhysical((.)register);
		mKilled.Clear();
		mDefined.Clear();
	}

	void AddPhysical(MCRegister register)
	{
		mPhysicalLive.Add(register);
		for (let part in mRegisterInfo.SubRegs(register))
			mPhysicalLive.Add(part);
	}

	/// The branches at the end have to agree with the successors.
	void VerifyBranches(MachineBasicBlock block)
	{
		let condition = scope List<MachineOperand>();
		if (mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition))
			return;
		let last = block.LastBundle;
		if (target == null)
		{
			if (otherwise != null)
				Report("analyzeBranch returned invalid data!", block);
			if ((last != null) && last.IsBarrier && !mInstrInfo.IsPredicated(last))
				Report("MBB exits via unconditional fall-through but ends with a barrier instruction!", block);
			if (!condition.IsEmpty)
				Report("MBB exits via unconditional fall-through but has a condition!", block);
		}
		else
		{
			let isConditional = (otherwise == null) && !condition.IsEmpty;
			let kind = (otherwise != null) ? "conditional branch/branch" : isConditional ? "conditional branch/fall-through" : "unconditional branch";
			if (last == null)
				Report(scope $"MBB exits via {kind} but doesn't contain any instructions!", block);
			else if (last.IsBarrier == isConditional)
				Report(scope $"MBB exits via {kind} but {isConditional ? "ends" : "doesn't end"} with a barrier instruction!", block);
			else if (!last.IsTerminator)
				Report(scope $"MBB exits via {kind} but the branch isn't a terminator instruction!", block);
			if ((otherwise != null) && condition.IsEmpty)
				Report("MBB exits via conditional branch/branch but there's no condition!", block);
		}
		if ((target != null) && !block.IsSuccessor(target))
			Report("MBB exits via jump or conditional branch, but its target isn't a CFG successor!", block);
		if ((otherwise != null) && !block.IsSuccessor(otherwise))
			Report("MBB exits via conditional branch, but its target isn't a CFG successor!", block);
		if (!condition.IsEmpty && (otherwise == null))
		{
			if (block.mNext == null)
				Report("MBB conditionally falls through out of function!", block);
			else if (!block.IsSuccessor(block.mNext))
				Report("MBB exits via conditional branch/fall-through but the CFG successors don't match the actual successors!", block);
		}
		let fallsThrough = (target == null) || (!condition.IsEmpty && (otherwise == null));
		for (let successor in block.mSuccessors)
		{
			if ((successor == target) || (successor == otherwise) || (fallsThrough && (successor == block.mNext)) || successor.mIsEHPad ||
				successor.mIsInlineAsmBrIndirectTarget)
				continue;
			Report("MBB has unexpected successors which are not branch targets, fallthrough, EHPads, or inlineasm_br targets.", block);
		}
	}

	/// Applies the effects of a bundle to the live registers.
	void EndBundle(MachineBasicBlock block)
	{
		let info = mBlocks[block.mNumber];
		void Remove(List<Register> registers)
		{
			for (let register in registers)
			{
				if (register.IsVirtual)
					mLive.Remove(register);
				else
					mPhysicalLive.Remove(register.Physical);
			}
			registers.Clear();
		}
		for (let register in mKilled)
		{
			if (register.IsVirtual)
				info.mKilled.Add(register);
		}
		Remove(mKilled);
		for (let mask in mMasks)
		{
			for (let register in mPhysicalLive)
			{
				if (MachineOperand.Clobbers(mask, (.)register))
					mDead.Add((MCRegister)register);
			}
		}
		mMasks.Clear();
		Remove(mDead);
		for (let register in mDefined)
		{
			if (register.IsVirtual)
				mLive.Add(register);
			else
				mPhysicalLive.Add(register.Physical);
		}
		mDefined.Clear();
	}

	// Instructions

	/// False if there are too few operands to look at.
	bool VerifyInstr(MachineInstr inst)
	{
		let desc = inst.mDesc;
		if (inst.NumOperands < desc.NumOperands)
		{
			Report("Too few operands", inst);
			mErrors.AppendF($"{desc.NumOperands} operands expected, but {inst.NumOperands} given.\n");
			return false;
		}
		if (inst.HasFlag(.NoConvergent) && !desc.Has(.Convergent))
			Report("NoConvergent flag expected only on convergent instructions.", inst);
		if (inst.IsPHI)
		{
			if (mFunc.Has(.NoPHIs))
				Report("Found PHI instruction with NoPHIs property set", inst);
			if (mFirstNonPHI != null)
				Report("Found PHI instruction after non-PHI", inst);
		}
		else if (mFirstNonPHI == null)
			mFirstNonPHI = inst;
		if (inst.IsInlineAsm)
			VerifyInlineAsm(inst);
		if (inst.IsDebugValue && (inst.NumOperands == 4) && (inst.mDebugLoc == null))
			Report("Missing DebugLoc for debug instruction", inst);
		if (inst.IsMetaInstruction && (inst.mDebugInstrNum != 0))
			Report("Metadata instruction should not have a value tracking number", inst);
		for (let memory in inst.MemOperands)
		{
			if (memory.IsLoad && !inst.MayLoad)
				Report("Missing mayLoad flag", inst);
			if (memory.IsStore && !inst.MayStore)
				Report("Missing mayStore flag", inst);
		}
		if (inst.IsPreISelOpcode)
		{
			VerifyGeneric(inst);
			return true;
		}
		let error = scope String();
		if (!mInstrInfo.VerifyInstruction(inst, error))
			Report(error, inst);
		switch (inst.Opcode)
		{
		case TargetOpcode.COPY: VerifyCopy(inst);
		case TargetOpcode.STATEPOINT: VerifyStatepoint(inst);
		case TargetOpcode.INSERT_SUBREG:
			let inserted = (inst[2].SubReg != 0) ? mRegisterInfo.GetSubRegIndexInfo(inst[2].SubReg).mSize : mRegisterInfo.GetRegSizeInBits(inst[2].Reg, mRegInfo);
			if (mRegisterInfo.GetSubRegIndexInfo((.)inst[3].Imm).mSize < inserted)
				Report("INSERT_SUBREG expected inserted value to have equal or lesser size than the subreg it was inserted into", inst);
		case TargetOpcode.REG_SEQUENCE:
			if ((inst.NumOperands & 1) == 0)
			{
				Report("Invalid number of operands for REG_SEQUENCE", inst);
				break;
			}
			for (int i = 1; i < inst.NumOperands; i += 2)
			{
				if (!inst[i].IsReg)
					Report("Invalid register operand for REG_SEQUENCE", inst, i);
				if (!inst[i + 1].IsImm || (inst[i + 1].Imm <= 0) || (inst[i + 1].Imm >= mRegisterInfo.NumSubRegIndices))
					Report("Invalid subregister index operand for REG_SEQUENCE", inst, i + 1);
			}
			if (inst[0].Reg.IsPhysical)
				Report("REG_SEQUENCE does not support physical register results", inst);
			if (inst[0].SubReg != 0)
				Report("Invalid subreg result for REG_SEQUENCE", inst);
		}
		return true;
	}

	void VerifyStatepoint(MachineInstr inst)
	{
		let operands = StatepointOpers(inst);
		if (!inst[operands.IDIndex].IsImm || !inst[operands.PatchBytesIndex].IsImm || !inst[operands.CallArgCountIndex].IsImm)
		{
			Report("meta operands to STATEPOINT not constant!", inst);
			return;
		}
		// The place of each constant depends on those before it, so a wrong one ends the check.
		bool IsConstant(int index)
		{
			if (index >= inst.NumOperands)
			{
				Report("stack map constant to STATEPOINT is out of range!", inst);
				return false;
			}
			if (inst[index - 1].IsImm && (inst[index - 1].Imm == StackMaps.cConstantOp) && inst[index].IsImm)
				return true;
			Report("stack map constant to STATEPOINT not well formed!", inst);
			return false;
		}
		if (!IsConstant(operands.CallConvIndex) || !IsConstant(operands.FlagsIndex) || !IsConstant(operands.DeoptCountIndex) ||
			!IsConstant(operands.GCPointerCountIndex) || !IsConstant(operands.AllocaCountIndex) || !IsConstant(operands.GCMapCountIndex))
			return;
		// All results are relocated pointers.
		let first = operands.FirstGCPointer;
		let last = operands.AllocaCountIndex - 2;
		for (int i < inst.NumExplicitDefs)
		{
			let use = inst.GetTiedUse(i);
			if (use < 0)
			{
				Report("STATEPOINT defs expected to be tied", inst);
				break;
			}
			if ((first < 0) || (use < first) || (use > last))
			{
				Report("STATEPOINT def tied to non-gc operand", inst);
				break;
			}
		}
	}

	void VerifyCopy(MachineInstr inst)
	{
		if (!inst[0].IsReg || !inst[1].IsReg)
			return;
		let dest = inst[0].Reg;
		let source = inst[1].Reg;
		let destType = mRegInfo.GetType(dest);
		let sourceType = mRegInfo.GetType(source);
		if (destType.IsValid && sourceType.IsValid)
		{
			if (destType != sourceType)
				Report("Copy Instruction is illegal with mismatching types", inst);
			return;
		}
		if (!destType.IsValid && !sourceType.IsValid)
			return;
		if (!dest.IsValid || !source.IsValid)
			return;
		// The type may be right for a class of the physical register.
		if ((source.IsPhysical && HasClassFor(source.Physical, destType)) || (dest.IsPhysical && HasClassFor(dest.Physical, sourceType)))
			return;
		let destSize = mRegisterInfo.GetRegSizeInBits(dest, mRegInfo);
		let sourceSize = mRegisterInfo.GetRegSizeInBits(source, mRegInfo);
		if ((destSize != sourceSize) && (inst[0].SubReg == 0) && (inst[1].SubReg == 0))
		{
			Report("Copy Instruction is illegal with mismatching sizes", inst);
			mErrors.AppendF($"Def Size = {destSize}, Src Size = {sourceSize}\n");
		}
	}

	void VerifyInlineAsm(MachineInstr inst)
	{
		if (inst.NumOperands < 2)
		{
			Report("Too few operands on inline asm", inst);
			return;
		}
		if (!inst[0].IsExternalSymbol)
			Report("Asm string must be an external symbol", inst);
		if (!inst[1].IsImm)
			Report("Asm flags must be an immediate", inst);
		else if ((uint64)inst[1].Imm >= 128)
			Report("Unknown asm flags", inst, 1);
		int index = 2;
		while ((index < inst.NumOperands) && inst[index].IsImm)
			index += 1 + InlineAsmFlag(inst[index].Imm).mCount;
		if (index > inst.NumOperands)
			Report("Missing operands in last group", inst);
		if ((index < inst.NumOperands) && inst[index].IsMetadata)
			index++;
		for (; index < inst.NumOperands; index++)
		{
			if (!inst[index].IsReg || !inst[index].IsImplicit)
				Report("Expected implicit register after groups", inst, index);
		}
		if (inst.Opcode != TargetOpcode.INLINEASM_BR)
			return;
		for (int i = 2; i < inst.NumOperands; i++)
		{
			if (!inst[i].IsBlock)
				continue;
			if (!inst.mParent.IsSuccessor(inst[i].Block))
				Report("INLINEASM_BR indirect target missing from successor list", inst, i);
			if (!inst[i].Block.IsPredecessor(inst.mParent))
				Report("INLINEASM_BR indirect target predecessor list missing parent", inst, i);
		}
	}

	/// What holds for all instructions in front of instruction selection.
	void VerifyGeneric(MachineInstr inst)
	{
		if (mFunc.Has(.Selected))
			Report("Unexpected generic instruction in a Selected function", inst);
		if (inst.IsBranch && !inst.IsIndirectBranch)
		{
			bool hasTarget = false;
			for (let operand in inst.mOperands)
				hasTarget |= operand.IsBlock;
			if (!hasTarget)
				Report("Branch instruction is missing a basic block operand or isIndirectBranch property", inst);
		}
		LLT[6] types = default;
		for (int i < inst.mDesc.NumOperands)
		{
			let index = (int)inst.mDesc.mOperands[i].mType - 6;
			if ((index < 0) || (index >= types.Count))
				continue;
			if (!inst[i].IsReg)
			{
				Report("generic instruction must use register operands", inst);
				continue;
			}
			let type = mRegInfo.GetType(inst[i].Reg);
			if (!type.IsValid)
				Report("Generic instruction is missing a virtual register type", inst, i);
			else if (!types[index].IsValid)
				types[index] = type;
			else if (types[index] != type)
				Report("Type mismatch in generic instruction", inst, i);
		}
		for (int i < inst.NumOperands)
		{
			if (inst[i].IsReg && inst[i].Reg.IsPhysical)
				Report("Generic instruction cannot have physical register", inst, i);
		}
		if (inst.NumOperands < inst.mDesc.NumOperands)
			return;
		let error = scope String();
		if (!mInstrInfo.VerifyInstruction(inst, error))
			Report(error, inst);
		VerifyGenericOperands(inst);
	}

	// Operands

	static bool IsValidExcess(in MachineOperand operand) =>
		(operand.IsReg && operand.IsImplicit) || operand.IsRegMask || operand.IsMetadata || operand.IsSymbol;

	void VerifyOperand(MachineInstr inst, int index)
	{
		let desc = inst.mDesc;
		ref MachineOperand operand = ref inst[index];
		int defCount = desc.mNumDefs;
		// A patchpoint may or may not have a result.
		if (inst.Opcode == TargetOpcode.PATCHPOINT)
			defCount = ((index == 0) && operand.IsReg) ? defCount : 0;
		let isOptionalDef = desc.Has(.HasOptionalDef);
		if (index < defCount)
		{
			if (!operand.IsReg)
				Report("Explicit definition must be a register", inst, index);
			else if (!operand.IsDef && !isOptionalDef)
				Report("Explicit definition marked as use", inst, index);
			else if (operand.IsImplicit)
				Report("Explicit definition marked as implicit", inst, index);
		}
		else if (index < desc.NumOperands)
		{
			let expected = desc.mOperands[index];
			// The last one stands for any number of operands.
			if (!inst.IsVariadic || (index != desc.NumOperands - 1))
			{
				if (operand.IsReg)
				{
					if (operand.IsDef && !isOptionalDef && !desc.Has(.VariadicOpsAreDefs))
						Report("Explicit operand marked as def", inst, index);
					if (operand.IsImplicit)
						Report("Explicit operand marked as implicit", inst, index);
					if ((expected.mType == .Immediate) || (expected.mType == .PCRel))
						Report("Expected a non-register operand.", inst, index);
				}
				else if ((expected.mType == .Register) && !operand.IsFrameIndex)
					Report("Expected a register operand.", inst, index);
			}
			if (expected.mTiedTo >= 0)
			{
				if (!operand.IsReg)
					Report("Tied use must be a register", inst, index);
				else if (!operand.IsTied)
					Report("Operand should be tied", inst, index);
				else if (inst.FindTiedOperand(index) != expected.mTiedTo)
					Report("Tied def doesn't match MCInstrDesc", inst, index);
				else if (operand.Reg.IsPhysical)
				{
					ref MachineOperand tied = ref inst[expected.mTiedTo];
					if (!tied.IsReg)
						Report("Tied counterpart must be a register", inst, expected.mTiedTo);
					else if (tied.Reg.IsPhysical && (tied.Reg != operand.Reg))
						Report("Tied physical registers must match.", inst, expected.mTiedTo);
				}
			}
			else if (operand.IsReg && operand.IsTied)
				Report("Explicit operand should not be tied", inst, index);
		}
		else if (!inst.IsVariadic && !IsValidExcess(operand))
			Report("Extra explicit operand on non-variadic instruction", inst, index);
		if ((index < desc.NumOperands) && desc.mOperands[index].mEarlyClobber)
		{
			if (!operand.IsReg)
				Report("Early clobber must be a register", inst);
			if (!operand.IsEarlyClobber)
				Report("Missing earlyClobber flag", inst);
		}
		switch (operand.mKind)
		{
		case .Register: VerifyRegister(inst, index);
		case .RegisterMask: mMasks.Add(operand.Mask);
		case .Block:
			if (inst.IsPHI && !operand.Block.IsSuccessor(inst.mParent))
				Report("PHI operand is not in the CFG", inst, index);
		case .CFIIndex:
			if (operand.Index >= mFunc.mFrameInstructions.Count)
				Report("CFI instruction has invalid index", inst, index);
		default:
		}
	}

	void VerifyRegister(MachineInstr inst, int index)
	{
		let desc = inst.mDesc;
		ref MachineOperand operand = ref inst[index];
		if (inst.IsDebugInstr && operand.IsUse)
		{
			if (!operand.IsDebug)
				Report("Register operand must be marked debug", inst, index);
		}
		else if (operand.IsDebug)
			Report("Register operand must not be marked debug", inst, index);
		let register = operand.Reg;
		if (!register.IsValid)
			return;
		if (mFunc.Has(.TracksLiveness) && !inst.IsDebugInstr)
			CheckLiveness(inst, index);
		if (operand.IsDef && operand.IsUndef && (operand.SubReg == 0) && register.IsVirtual)
			Report("Undef virtual register def operands require a subregister", inst, index);
		if (operand.IsTied)
		{
			let otherIndex = inst.FindTiedOperand(index);
			ref MachineOperand other = ref inst[otherIndex];
			if (!other.IsReg)
				Report("Must be tied to a register", inst, index);
			if (!other.IsTied)
				Report("Missing tie flags on tied operand", inst, index);
			else if (inst.FindTiedOperand(otherIndex) != index)
				Report("Inconsistent tie links", inst, index);
			if (index < desc.mNumDefs)
			{
				if (otherIndex < desc.NumOperands)
				{
					if (desc.GetTiedTo(otherIndex) < 0)
						Report("Explicit def tied to explicit use without tie constraint", inst, index);
				}
				else if (!other.IsImplicit)
					Report("Explicit def should be tied to implicit use", inst, index);
			}
			if (mFunc.Has(.TiedOpsRewritten) && operand.IsUse && (other.Reg != register))
				Report("Two-address instruction operands must be identical", inst, index);
		}
		let subIndex = operand.SubReg;
		let needed = (index < desc.NumOperands) ? mInstrInfo.GetRegClass(desc, index) : null;
		if (register.IsPhysical)
		{
			if (subIndex != 0)
			{
				Report("Illegal subregister index for physical register", inst, index);
				return;
			}
			if ((needed != null) && !needed.Contains(register.Physical))
			{
				Report("Illegal physical register for instruction", inst, index);
				mRegisterInfo.PrintRegister(register, mErrors);
				mErrors.AppendF($" is not a {needed.mName} register.\n");
			}
			if (operand.IsRenamable && IsReserved(register))
				Report("isRenamable set on reserved register", inst, index);
			return;
		}
		let regClass = mRegInfo.GetClass(register);
		if (regClass == null)
		{
			if (operand.IsUndef)
				Report("Generic virtual register use cannot be undef", inst, index);
			// Debug values may name registers that are gone.
			if (mFunc.Has(.TracksDebugUserValues) || !operand.IsUse || !inst.IsDebugValue || !mRegInfo.HasNoDefs(register))
			{
				if (mFunc.Has(.Selected))
				{
					Report("Generic virtual register invalid in a Selected function", inst, index);
					return;
				}
				if (!mRegInfo.GetType(register).IsValid)
				{
					Report("Generic virtual register must have a valid type", inst, index);
					return;
				}
				if ((mRegInfo.GetBank(register) == null) && mFunc.Has(.RegBankSelected))
				{
					Report("Generic virtual register must have a bank in a RegBankSelected function", inst, index);
					return;
				}
			}
			if (subIndex != 0)
				Report("Generic virtual register does not allow subregister index", inst, index);
			else if (!desc.Has(.PreISelOpcode) && (needed != null))
			{
				Report("Virtual register does not match instruction constraint", inst, index);
				mErrors.AppendF($"Expect register class {needed.mName} but got nothing\n");
			}
			return;
		}
		var expected = needed;
		if (subIndex != 0)
		{
			let supported = mRegisterInfo.GetSubClassWithSubReg(regClass, subIndex);
			if (supported != regClass)
			{
				Report((supported == null) ? "Invalid subregister index for virtual register" : "Invalid register class for subregister index", inst, index);
				mErrors.AppendF($"Register class {regClass.mName} does not {(supported == null) ? "" : "fully "}support subreg index {mRegisterInfo.GetSubRegIndexName(subIndex)}\n");
				return;
			}
			if (needed != null)
			{
				let outer = mRegisterInfo.GetLargestLegalSuperClass(regClass, mFunc);
				if (outer == null)
				{
					Report("No largest legal super class exists.", inst, index);
					return;
				}
				expected = mRegisterInfo.GetMatchingSuperRegClass(outer, needed, subIndex);
				if (expected == null)
				{
					Report("No matching super-reg register class.", inst, index);
					return;
				}
			}
		}
		if ((expected != null) && !regClass.HasSuperClassEq(expected))
		{
			Report("Illegal virtual register for instruction", inst, index);
			mErrors.AppendF($"Expected a {expected.mName} register, but got a {regClass.mName} register\n");
		}
	}

	void AddWithSubRegs(List<Register> list, Register register)
	{
		list.Add(register);
		if (register.IsPhysical)
		{
			for (let part in mRegisterInfo.SubRegs(register.Physical))
				list.Add(part);
		}
	}

	void CheckLiveness(MachineInstr inst, int index)
	{
		ref MachineOperand operand = ref inst[index];
		let register = operand.Reg;
		if (operand.ReadsReg)
		{
			if (operand.IsKill)
				AddWithSubRegs(mKilled, register);
			if (!IsLive(register))
			{
				if (register.IsPhysical)
				{
					if (!IsReserved(register) && !IsPartlyLive(inst, register.Physical))
						Report("Using an undefined physical register", inst, index);
				}
				else if (mRegInfo.HasNoDefs(register))
					Report("Reading virtual register without a def", inst, index);
				else
				{
					let info = mBlocks[inst.mParent.mNumber];
					if (info.mKilled.Contains(register))
						Report("Using a killed virtual register", inst, index);
					else if (!inst.IsPHI)
						info.mLiveIn.TryAdd(register, inst);
				}
			}
		}
		if (operand.IsDef)
		{
			AddWithSubRegs(operand.IsDead ? mDead : mDefined, register);
			if (mFunc.Has(.IsSSA) && register.IsVirtual && !mRegInfo.HasOneDef(register))
				Report("Multiple virtual register defs in SSA form", inst, index);
		}
	}

	/// Reading a register is fine if a part of it is defined, or if there is an implicit use of a register around it.
	bool IsPartlyLive(MachineInstr inst, MCRegister register)
	{
		for (let part in mRegisterInfo.SubRegs(register))
		{
			if (mPhysicalLive[part])
				return true;
		}
		for (let other in inst.mOperands)
		{
			if (!other.IsReg || !other.IsUse || !other.IsImplicit || !other.Reg.IsPhysical || (other.Reg == register))
				continue;
			bool isCovered = true;
			for (let unit in mRegisterInfo.GetUnits(register))
			{
				bool isFound = false;
				for (let candidate in mRegisterInfo.GetUnits(other.Reg.Physical))
					isFound |= candidate.mUnit == unit.mUnit;
				isCovered &= isFound;
			}
			if (isCovered)
				return true;
		}
		return false;
	}

	// Data flow between blocks

	void VerifyDataFlow()
	{
		let order = scope List<MachineBasicBlock>();
		GetReversePostOrder(order);
		for (let block in order)
		{
			let info = mBlocks[block.mNumber];
			void Pass(HashSet<Register> registers)
			{
				for (let register in registers)
				{
					if (!info.mKilled.Contains(register) && !info.mLiveOut.Contains(register))
						info.mPassed.Add(register);
				}
			}
			for (let predecessor in block.mPredecessors)
			{
				let from = mBlocks[predecessor.mNumber];
				if (!from.mIsReachable || (from == info))
					continue;
				Pass(from.mLiveOut);
				Pass(from.mPassed);
			}
		}
		for (let block in mFunc.Blocks)
			CheckPHIs(block);
		FindRequired();
		for (let block in mFunc.Blocks)
		{
			let info = mBlocks[block.mNumber];
			for (let register in info.mRequired)
			{
				if (!info.mKilled.Contains(register))
					continue;
				Report("Virtual register killed in block, but needed live out.", block);
				mErrors.AppendF($"Virtual register %{register.VirtualIndex} is used after the block.\n");
			}
		}
		for (let register in mBlocks[mFunc.FirstBlock.mNumber].mRequired)
		{
			Report("Virtual register defs don't dominate all uses.");
			mErrors.AppendF($"- v. register: %{register.VirtualIndex}\n");
		}
		if (!mFunc.Has(.TracksLiveness))
			return;
		for (let block in mFunc.Blocks)
		{
			for (let liveIn in block.mLiveIns)
			{
				// Other registers may be defined through their parts.
				if (!mRegisterInfo.Aliases(liveIn.mRegister).IsEmpty || IsAllocatable(liveIn.mRegister) || mReserved[liveIn.mRegister])
					continue;
				for (let predecessor in block.mPredecessors)
				{
					if (mBlocks[predecessor.mNumber].mPhysicalLiveOut[liveIn.mRegister])
						continue;
					Report("Live in register not found to be live out from predecessor.", block);
					mErrors.AppendF($"{mRegisterInfo.GetName(liveIn.mRegister)} not found to be live out from {predecessor}\n");
				}
			}
		}
	}

	void GetReversePostOrder(List<MachineBasicBlock> order)
	{
		let visited = scope bool[mFunc.NumBlockIDs];
		let path = scope List<(MachineBasicBlock block, int next)>();
		path.Add((mFunc.FirstBlock, 0));
		visited[mFunc.FirstBlock.mNumber] = true;
		while (!path.IsEmpty)
		{
			ref (MachineBasicBlock block, int next) top = ref path.Back;
			if (top.next >= top.block.mSuccessors.Count)
			{
				order.Add(path.PopBack().block);
				continue;
			}
			let successor = top.block.mSuccessors[top.next++];
			if (visited[successor.mNumber])
				continue;
			visited[successor.mNumber] = true;
			path.Add((successor, 0));
		}
		for (int i < order.Count / 2)
			Swap!(order[i], order[order.Count - 1 - i]);
	}

	/// Goes from the uses against the control flow to the definitions.
	void FindRequired()
	{
		let work = scope List<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
		{
			let info = mBlocks[block.mNumber];
			for (let predecessor in block.mPredecessors)
			{
				bool changed = false;
				for (let entry in info.mLiveIn)
					changed |= mBlocks[predecessor.mNumber].Require(entry.key);
				if (changed)
					work.Add(predecessor);
			}
			for (let phi in block.PHIs)
			{
				for (int i = 1; i + 1 < phi.NumOperands; i += 2)
				{
					if (phi[i].IsReg && phi[i].ReadsReg && phi[i + 1].IsBlock && mBlocks[phi[i + 1].Block.mNumber].Require(phi[i].Reg))
						work.Add(phi[i + 1].Block);
				}
			}
		}
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			let info = mBlocks[block.mNumber];
			for (let predecessor in block.mPredecessors)
			{
				if (predecessor == block)
					continue;
				bool changed = false;
				for (let register in info.mRequired)
					changed |= mBlocks[predecessor.mNumber].Require(register);
				if (changed)
					work.Add(predecessor);
			}
		}
	}

	void CheckPHIs(MachineBasicBlock block)
	{
		let isReachable = mBlocks[block.mNumber].mIsReachable;
		let seen = scope HashSet<MachineBasicBlock>();
		bool HasOddFlag(in MachineOperand operand) =>
			operand.IsImplicit || operand.IsInternalRead || operand.IsEarlyClobber || operand.IsDebug || operand.IsTied;
		for (let phi in block.PHIs)
		{
			seen.Clear();
			if ((phi.NumOperands == 0) || !phi[0].IsReg || !phi[0].IsDef)
			{
				Report("Expected first PHI operand to be a register def", phi);
				continue;
			}
			if (HasOddFlag(phi[0]))
				Report("Unexpected flag on PHI operand", phi, 0);
			if (!phi[0].Reg.IsVirtual)
				Report("Expected first PHI operand to be a virtual register", phi, 0);
			for (int i = 1; i + 1 < phi.NumOperands; i += 2)
			{
				if (!phi[i].IsReg)
				{
					Report("Expected PHI operand to be a register", phi, i);
					continue;
				}
				if (HasOddFlag(phi[i]))
					Report("Unexpected flag on PHI operand", phi, i);
				if (!phi[i + 1].IsBlock)
				{
					Report("Expected PHI operand to be a basic block", phi, i + 1);
					continue;
				}
				let from = phi[i + 1].Block;
				if (!from.IsSuccessor(block))
				{
					Report("PHI input is not a predecessor block", phi, i + 1);
					continue;
				}
				if (!isReachable)
					continue;
				seen.Add(from);
				let info = mBlocks[from.mNumber];
				if (!phi[i].IsUndef && info.mIsReachable && !info.IsLiveOut(phi[i].Reg))
					Report("PHI operand is not live-out from predecessor", phi, i);
			}
			if (!isReachable)
				continue;
			for (let predecessor in block.mPredecessors)
			{
				if (seen.Contains(predecessor))
					continue;
				Report("Missing PHI operand", phi);
				mErrors.AppendF($"{predecessor} is a predecessor according to the CFG.\n");
			}
		}
	}
}
