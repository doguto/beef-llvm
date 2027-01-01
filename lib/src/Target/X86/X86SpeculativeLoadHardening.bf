// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86SpeculativeLoadHardening.cpp and X86InstrInfo.cpp (instructions whose time does not depend on the data)
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86InstrInfo
{
	/// Whether the time that the instruction takes tells nothing about the values it computes with. Upstream goes by the mnemonics of real instructions.
	public bool IsDataInvariant(MachineInstr inst)
	{
		if (inst.MayLoad || inst.MayStore)
			return false;
		if (inst.IsCopyLike || inst.IsInsertSubreg)
			return true;
		let name = GetName(inst.Opcode);
		int length = 0;
		while ((length < name.Length) && name[length].IsUpper)
			length++;
		switch (name.Substring(0, length))
		{
		case "IMUL", "BSF", "BSR", "LZCNT", "POPCNT", "TZCNT", "BLCFILL", "BLCI", "BLCIC", "BLCMSK", "BLCS", "BLSFILL", "BLSI", "BLSIC", "BLSMSK", "BLSR", "TZMSK",
			"BEXTR", "BEXTRI", "BZHI", "ROL", "ROR", "SAR", "SHL", "SHR", "SHLD", "SHRD", "ADC", "ADD", "AND", "OR", "SBB", "SUB", "XOR", "ANDN", "DEC", "INC",
			"NEG", "NOT", "MOVSX", "MOVZX", "MOVSXD", "MOV", "RORX", "SARX", "SHLX", "SHRX", "LEA":
		default: return false;
		}
		// Pseudo instructions and forms for the compiler only, which have these names too, and those for x87 registers.
		if (name.Contains("_F") || name.EndsWith("_DB") || name.EndsWith("_NOREX") || name.EndsWith("Locked") || name.EndsWith("ao64") || name.EndsWith("o64a") ||
			name.EndsWith("ImmSExti8") || name.StartsWith("MOV64to"))
			return false;
		switch (inst.Opcode)
		{
		case X86.LEA64_8r, X86.LEA64_16r, X86.MOV32r0, X86.MOV32r1, X86.MOV32r_1, X86.MOV32ri64, X86.MOV64ri: return false;
		default: return true;
		}
	}

	/// Whether the instruction loads a value and the time that it takes tells nothing about it.
	public static bool IsDataInvariantLoad(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.IMUL16rm, X86.IMUL16rmi, X86.IMUL32rm, X86.IMUL32rmi, X86.IMUL64rm, X86.IMUL64rmi32, X86.BSF16rm, X86.BSF32rm, X86.BSF64rm, X86.BSR16rm,
			X86.BSR32rm, X86.BSR64rm, X86.LZCNT16rm, X86.LZCNT32rm, X86.LZCNT64rm, X86.POPCNT16rm, X86.POPCNT32rm, X86.POPCNT64rm, X86.TZCNT16rm,
			X86.TZCNT32rm, X86.TZCNT64rm, X86.BLCFILL32rm, X86.BLCFILL64rm, X86.BLCI32rm, X86.BLCI64rm, X86.BLCIC32rm, X86.BLCIC64rm, X86.BLCMSK32rm,
			X86.BLCMSK64rm, X86.BLCS32rm, X86.BLCS64rm, X86.BLSFILL32rm, X86.BLSFILL64rm, X86.BLSI32rm, X86.BLSI64rm, X86.BLSIC32rm, X86.BLSIC64rm,
			X86.BLSMSK32rm, X86.BLSMSK64rm, X86.BLSR32rm, X86.BLSR64rm, X86.TZMSK32rm, X86.TZMSK64rm, X86.BEXTR32rm, X86.BEXTR64rm, X86.BEXTRI32mi,
			X86.BEXTRI64mi, X86.BZHI32rm, X86.BZHI64rm, X86.ADC8rm, X86.ADC16rm, X86.ADC32rm, X86.ADC64rm, X86.ADD8rm, X86.ADD16rm, X86.ADD32rm, X86.ADD64rm,
			X86.AND8rm, X86.AND16rm, X86.AND32rm, X86.AND64rm, X86.ANDN32rm, X86.ANDN64rm, X86.OR8rm, X86.OR16rm, X86.OR32rm, X86.OR64rm, X86.SBB8rm,
			X86.SBB16rm, X86.SBB32rm, X86.SBB64rm, X86.SUB8rm, X86.SUB16rm, X86.SUB32rm, X86.SUB64rm, X86.XOR8rm, X86.XOR16rm, X86.XOR32rm, X86.XOR64rm,
			X86.MULX32rm, X86.MULX64rm, X86.RORX32mi, X86.RORX64mi, X86.SARX32rm, X86.SARX64rm, X86.SHLX32rm, X86.SHLX64rm, X86.SHRX32rm, X86.SHRX64rm,
			X86.CVTTSD2SI64rm, X86.VCVTTSD2SI64rm, X86.VCVTTSD2SI64Zrm, X86.CVTTSD2SIrm, X86.VCVTTSD2SIrm, X86.VCVTTSD2SIZrm, X86.CVTTSS2SI64rm,
			X86.VCVTTSS2SI64rm, X86.VCVTTSS2SI64Zrm, X86.CVTTSS2SIrm, X86.VCVTTSS2SIrm, X86.VCVTTSS2SIZrm, X86.CVTSI2SDrm, X86.VCVTSI2SDrm, X86.VCVTSI2SDZrm,
			X86.CVTSI2SSrm, X86.VCVTSI2SSrm, X86.VCVTSI2SSZrm, X86.CVTSI642SDrm, X86.VCVTSI642SDrm, X86.VCVTSI642SDZrm, X86.CVTSI642SSrm, X86.VCVTSI642SSrm,
			X86.VCVTSI642SSZrm, X86.CVTSS2SDrm, X86.VCVTSS2SDrm, X86.VCVTSS2SDZrm, X86.CVTSD2SSrm, X86.VCVTSD2SSrm, X86.VCVTSD2SSZrm, X86.VCVTTSD2USI64Zrm,
			X86.VCVTTSD2USIZrm, X86.VCVTTSS2USI64Zrm, X86.VCVTTSS2USIZrm, X86.VCVTUSI2SDZrm, X86.VCVTUSI642SDZrm, X86.VCVTUSI2SSZrm, X86.VCVTUSI642SSZrm,
			X86.MOV8rm, X86.MOV8rm_NOREX, X86.MOV16rm, X86.MOV32rm, X86.MOV64rm, X86.MOVSX16rm8, X86.MOVSX32rm16, X86.MOVSX32rm8, X86.MOVSX32rm8_NOREX,
			X86.MOVSX64rm16, X86.MOVSX64rm32, X86.MOVSX64rm8, X86.MOVZX16rm8, X86.MOVZX32rm16, X86.MOVZX32rm8, X86.MOVZX32rm8_NOREX, X86.MOVZX64rm16,
			X86.MOVZX64rm8:
			return true;
		default: return false;
		}
	}
}

/// Keeps processors that run ahead on a wrongly predicted branch from leaking what they load there. A register holds all ones when the branches taken do not agree
/// with their conditions, and zero otherwise. It is mixed into the addresses of loads, or into the loaded values, and passed between functions in the stack pointer.
class X86SpeculativeLoadHardening
{
	const MCRegister cFlags = X86.EFLAGS;

	/// A block with conditional jumps, from the last to the first.
	class ConditionInfo
	{
		public MachineBasicBlock mBlock;
		public List<MachineInstr> mConditional = new .() ~ delete _;
		public MachineInstr mUnconditional;
	}

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	X86InstrInfo mInfo;
	TargetRegisterInfo mRegisterInfo;
	X86CodeGenSubtarget mSubtarget;
	/// Whether the addresses of labels fit into immediate operands.
	bool mHasAbsoluteLabels;

	Register mInitialState;
	Register mPoison;
	TargetRegisterClass mStateClass;
	MachineSSAUpdater mStates ~ delete _;
	/// Registers in addresses of the current block with their safe copies.
	Dictionary<Register, Register> mHardened = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInfo = (X86InstrInfo)func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mSubtarget = (X86CodeGenSubtarget)func.mSubtarget;
		mHasAbsoluteLabels = (func.TargetMachine.mCodeModel == .Small) && !func.TargetMachine.IsPositionIndependent;
		mStateClass = GetClass(X86RegClass.GR64_NOSP);
		mStates = new .(func);
	}

	TargetRegisterClass GetClass(int id) => mRegisterInfo.GetRegClass(id);
	Register CreateState() => mRegInfo.CreateVirtual(mStateClass);
	Register CreateAddress() => mRegInfo.CreateVirtual(GetClass(X86RegClass.GR64));

	static MachineInstr KillFlags(MachineInstr inst)
	{
		inst[inst.FindUse(cFlags, null)].IsKill = true;
		return inst;
	}

	void SetFlagsDead(MachineInstr inst) => inst.AddRegisterDead(cFlags, mRegisterInfo);

	/// Computes the address of a block or a symbol relative to the instruction pointer.
	void LoadAddress(MachineBasicBlock block, MachineInstr before, MDNode loc, Register result, MachineOperand target) =>
		mFunc.Build(block, before, X86.LEA64r, loc).Def(result).Use(X86.RIP).Imm(1).Reg(.None).Add(target).Reg(.None);

	// Control flow

	/// Gives the edge a block of its own.
	MachineBasicBlock SplitEdge(MachineBasicBlock block, MachineBasicBlock successor, int count, MachineInstr jump, ref MachineInstr unconditional)
	{
		Runtime.Assert(!successor.mIsEHPad, "Shouldn't get edges to EH pads!");
		let added = mFunc.CreateBlock();
		// We have to insert the new block immediately after the current one as we don't know what layout-successor relationships the successor has.
		mFunc.InsertBlock(added, block.mNext);
		if (jump != null)
		{
			Runtime.Assert(jump[0].Block == successor, "Didn't start with the right target!");
			jump[0].Block = added;
			if (unconditional == null)
			{
				let oldLayoutSuccessor = added.mNext;
				Runtime.Assert(block.IsSuccessor(oldLayoutSuccessor), "Without an unconditional branch, the old layout successor should be an actual successor!");
				unconditional = mFunc.Build(block, null, X86.JMP_1).Block(oldLayoutSuccessor);
			}
			if (!added.IsLayoutSuccessor(successor))
				mInfo.InsertBranch(added, successor, null, .(), jump.mDebugLoc);
		}
		else
			Runtime.Assert((unconditional == null) && added.IsLayoutSuccessor(successor), "A successor without a branch must be the next block");

		// If this is the only edge to the successor, we can just replace it in the CFG. Otherwise we need to add a new entry in the CFG for the new successor.
		if (count == 1)
			block.ReplaceSuccessor(successor, added);
		else
			block.SplitSuccessor(successor, added);
		added.AddSuccessor(successor);

		for (let phi in successor.PHIs)
		{
			for (int i = 1; i < phi.NumOperands; i += 2)
			{
				if (phi[i + 1].Block != block)
					continue;
				if (count == 1)
					phi[i + 1].Block = added;
				else
					// The new edge comes in addition.
					phi.Add(phi[i]).Block(added);
				break;
			}
		}
		for (let live in successor.mLiveIns)
			added.mLiveIns.Add(live);
		return added;
	}

	/// Removes operands of PHI instructions for further edges from the same block, so that splitting an edge can add one.
	void CanonicalizePHIs()
	{
		let preds = scope HashSet<MachineBasicBlock>();
		let duplicates = scope List<int>();
		for (let block in mFunc.Blocks)
		{
			for (let phi in block.PHIs)
			{
				for (int i = 1; i < phi.NumOperands; i += 2)
				{
					if (!preds.Add(phi[i + 1].Block))
						duplicates.Add(i);
				}
				while (!duplicates.IsEmpty)
				{
					let index = duplicates.PopBack();
					phi.RemoveOperand(index + 1);
					phi.RemoveOperand(index);
				}
				preds.Clear();
			}
		}
	}

	/// Whether something loads before the first fence of its block.
	bool HasVulnerableLoad()
	{
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.mFirst; (inst != null) && (inst.Opcode != X86.LFENCE); inst = inst.mNext)
			{
				// An MFENCE is modeled as a load but isn't vulnerable to misspeculation.
				if (inst.MayLoad && (inst.Opcode != X86.MFENCE))
					return true;
			}
		}
		return false;
	}

	/// Puts a fence behind each conditional edge.
	void HardenEdgesWithFences()
	{
		let blocks = scope List<MachineBasicBlock>();
		let known = scope HashSet<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
		{
			if (block.mSuccessors.Count <= 1)
				continue;
			let terminator = block.FirstTerminator;
			if ((terminator == null) || !terminator.IsBranch)
				continue;
			for (let successor in block.mSuccessors)
			{
				if (!successor.mIsEHPad && known.Add(successor))
					blocks.Add(successor);
			}
		}
		for (let block in blocks)
			mFunc.Build(block, block.SkipPHIsAndLabels(block.mFirst), X86.LFENCE);
	}

	void CollectConditions(List<ConditionInfo> infos)
	{
		for (let block in mFunc.Blocks)
		{
			if (block.mSuccessors.Count <= 1)
				continue;
			let info = new ConditionInfo();
			info.mBlock = block;
			for (var inst = block.mLast; (inst != null) && inst.IsTerminator; inst = inst.mPrev)
			{
				// We cannot handle terminators that aren't branches.
				if (!inst.IsBranch)
				{
					info.mConditional.Clear();
					break;
				}
				// Neither direct jumps nor indirect ones have a condition. What follows them is never reached.
				if (X86InstrInfo.GetBranchCondition(inst) == X86.COND_INVALID)
				{
					info.mConditional.Clear();
					info.mUnconditional = inst;
					continue;
				}
				info.mConditional.Add(inst);
			}
			if (info.mConditional.IsEmpty)
				delete info;
			else
				infos.Add(info);
		}
	}

	/// Poisons the state if one of the conditions holds.
	Register PoisonIf(MachineBasicBlock block, MachineInstr before, MDNode loc, Register state, int condition, out MachineInstr move)
	{
		let updated = CreateState();
		move = mFunc.Build(block, before, X86.CMOV64rr, loc).Def(updated).Use(state).Use(mPoison).Imm(condition);
		return updated;
	}

	/// At the start of the block that the jump goes to, or of a new one before it, poisons the state if a condition that rules out this way holds.
	void CheckEdge(MachineBasicBlock block, MachineBasicBlock successor, int count, MachineInstr jump, ref MachineInstr unconditional, Span<int> conditions,
		List<MachineInstr> moves)
	{
		let checking = ((count == 1) && (successor.mPredecessors.Count == 1)) ? successor : SplitEdge(block, successor, count, jump, ref unconditional);
		let areFlagsLive = successor.IsLiveIn(cFlags);
		if (!areFlagsLive)
			checking.AddLiveIn(cFlags);
		let before = checking.mFirst;
		Runtime.Assert((before == null) || !before.IsPHI, "Should never have a PHI in the initial checking block as it always has a single predecessor!");
		var state = mInitialState;
		for (let condition in conditions)
		{
			let isFirst = state == mInitialState;
			state = PoisonIf(checking, before, null, state, condition, let move);
			if (!areFlagsLive && (condition == conditions[conditions.Length - 1]))
				KillFlags(move);
			// The first use of the initial state is rewritten when all definitions are known.
			if (isFirst)
				moves.Add(move);
		}
		mStates.AddAvailableValue(checking, state);
	}

	void TraceStateThroughCFG(List<ConditionInfo> infos, List<MachineInstr> moves)
	{
		for (let info in infos)
		{
			let block = info.mBlock;
			var unconditional = info.mUnconditional;
			let otherwise = (unconditional == null) ? block.mNext : (unconditional.Opcode == X86.JMP_1) ? unconditional[0].Block : null;

			// Count how many edges there are to any given successor.
			let counts = scope Dictionary<MachineBasicBlock, int>();
			void Count(MachineBasicBlock successor)
			{
				counts.TryAdd(successor, ?, let count);
				(*count)++;
			}
			if (otherwise != null)
				Count(otherwise);
			for (let jump in info.mConditional)
				Count(jump[0].Block);

			let conditions = scope List<int>();
			for (let jump in info.mConditional)
			{
				let successor = jump[0].Block;
				let condition = X86InstrInfo.GetBranchCondition(jump);
				conditions.Add(condition);
				int[1] inverse = .(X86InstrInfo.GetOppositeCondition(condition));
				CheckEdge(block, successor, counts[successor], jump, ref unconditional, inverse, moves);
				// Decrement the successor count now that we've split one of the edges.
				counts[successor]--;
			}
			// Since we may have split edges and changed the number of successors, normalize the probabilities. This avoids doing it each time we split an edge.
			block.NormalizeProbabilities();

			// Finally, we need to insert cmovs into the "fallthrough" edge. An indirect jump there is handled elsewhere.
			if (otherwise == null)
				continue;
			Runtime.Assert(counts[otherwise] == 1, "every other edge to the unconditional successor must have been split above!");
			// Sort and unique the codes to minimize them.
			conditions.Sort();
			for (int i = conditions.Count - 1; i > 0; i--)
			{
				if (conditions[i] == conditions[i - 1])
					conditions.RemoveAt(i);
			}
			CheckEdge(block, otherwise, 1, unconditional, ref unconditional, conditions, moves);
		}
	}

	/// Splits calls and jumps through memory into a load, which can be hardened, and the rest.
	void UnfoldCallAndJumpLoads()
	{
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((!inst.IsCall && !inst.IsBranch) || !inst.MayLoad)
					continue;
				switch (inst.Opcode)
				{
				case X86.FARCALL16m, X86.FARCALL32m, X86.FARCALL64m, X86.FARJMP16m, X86.FARJMP32m, X86.FARJMP64m:
					// We cannot mitigate far jumps or calls, but we also don't expect them to be vulnerable to Spectre v1.2 style attacks.
				case X86.CALL16m, X86.CALL16m_NT, X86.CALL32m, X86.CALL32m_NT, X86.CALL64m, X86.CALL64m_NT, X86.JMP16m, X86.JMP16m_NT, X86.JMP32m, X86.JMP32m_NT,
					X86.JMP64m, X86.JMP64m_NT, X86.TAILJMPm64, X86.TAILJMPm64_REX, X86.TAILJMPm, X86.TCRETURNmi64, X86.TCRETURN_WINmi64, X86.TCRETURNmi:
					let opcode = mInfo.GetOpcodeAfterMemoryUnfold(inst.Opcode, true, false, let index);
					let regClass = (opcode != 0) ? mInfo.GetRegClass(mInfo.Get(opcode), index) : null;
					if (regClass == null)
						CodeGenError.Fatal("Unable to unfold load!");
					let added = scope List<MachineInstr>();
					if (!mInfo.UnfoldMemoryOperand(mFunc, inst, mRegInfo.CreateVirtual(regClass), true, false, added))
						Runtime.FatalError("Computed unfolded register class but failed to unfold");
					for (let part in added)
						block.Insert(part, inst);
					inst.Erase();
				default:
					CodeGenError.Fatal("Unexpected loading branch or call!");
				}
			}
		}
	}

	/// Compares the place an indirect jump meant to go to with the place where we are.
	void TraceStateThroughIndirectBranches(List<MachineInstr> moves)
	{
		// We use the SSAUpdater to insert PHI nodes for the target addresses of indirect branches, seeded with a register of the right class.
		let addresses = scope MachineSSAUpdater(mFunc);
		addresses.Initialize(CreateAddress());
		let sources = scope HashSet<MachineBasicBlock>();
		let targets = scope HashSet<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
		{
			var last = block.mLast;
			while ((last != null) && last.IsDebugInstr)
				last = last.mPrev;
			if ((last == null) || !last.IsTerminator || !last.IsBranch)
				continue;
			switch (last.Opcode)
			{
			case X86.JMP16m, X86.JMP16m_NT, X86.JMP32m, X86.JMP32m_NT, X86.JMP64m, X86.JMP64m_NT: CodeGenError.Fatal("Memory operand jumps should have been unfolded!");
			case X86.JMP16r: CodeGenError.Fatal("Support for 16-bit indirect branches is not implemented.");
			case X86.JMP32r: CodeGenError.Fatal("Support for 32-bit indirect branches is not implemented.");
			case X86.JMP64r:
			default: continue;
			}
			// We have definitely found an indirect branch. Verify that there are no preceding conditional branches as we don't yet support that.
			for (var other = block.FirstTerminator; other != null; other = other.mNext)
			{
				if (other.IsTerminator && !other.IsDebugInstr && (other != last))
					CodeGenError.Fatal("Unimplemented terminator sequence!");
			}
			addresses.AddAvailableValue(block, last[0].Reg);
			sources.Add(block);
			for (let successor in block.mSuccessors)
				targets.Add(successor);
		}
		if (targets.IsEmpty)
			return;

		for (let block in mFunc.Blocks)
		{
			if (!targets.Contains(block))
				continue;
			Runtime.Assert(!block.mIsEHPad, "Unexpected EH pad as target of an indirect branch!");
			Runtime.Assert(!block.IsLiveIn(cFlags), "Cannot check within a block that already has live-in EFLAGS!");
			for (let pred in block.mPredecessors)
			{
				if (sources.Contains(pred))
					continue;
				// All other ways into the block must be unconditional. They provide its address themselves.
				for (let successor in pred.mSuccessors)
				{
					if (!successor.mIsEHPad && (successor != block))
						CodeGenError.Fatal("Cannot harden a conditional entry to a target of an indirect branch!");
				}
				let before = pred.FirstTerminator;
				let address = CreateAddress();
				if (mHasAbsoluteLabels)
					mFunc.Build(pred, before, X86.MOV64ri32).Def(address).Block(block);
				else
					LoadAddress(pred, before, null, address, .Block(block));
				addresses.AddAvailableValue(pred, address);
			}

			// Materialize the needed address in this block. Note that it goes at the start, and so before the check.
			let target = addresses.GetValueInMiddleOfBlock(block);
			// Mark that this block is the target of something, so that its label is emitted.
			block.mIsMachineBlockAddressTaken = true;
			let before = block.SkipPHIsLabelsAndDebug(block.mFirst);
			if (mHasAbsoluteLabels)
				mFunc.Build(block, before, X86.CMP64ri32).Use(target, .Kill).Block(block);
			else
			{
				let address = CreateAddress();
				LoadAddress(block, before, null, address, .Block(block));
				mFunc.Build(block, before, X86.CMP64rr).Use(target, .Kill).Use(address, .Kill);
			}
			let updated = PoisonIf(block, before, null, mInitialState, X86.COND_NE, let move);
			moves.Add(KillFlags(move));
			mStates.AddAvailableValue(block, updated);
		}
	}

	// Values

	static bool DefinesLiveFlags(MachineInstr inst)
	{
		let index = inst.FindDef(cFlags, null);
		return (index >= 0) && !inst[index].IsDead;
	}

	bool AreFlagsLive(MachineBasicBlock block, MachineInstr place)
	{
		for (var inst = (place != null) ? place.mPrev : block.mLast; inst != null; inst = inst.mPrev)
		{
			let index = inst.FindDef(cFlags, null);
			if (index >= 0)
				return !inst[index].IsDead;
			if (inst.KillsRegister(cFlags, mRegisterInfo))
				return false;
		}
		return block.IsLiveIn(cFlags);
	}

	/// The flags pass through a copy, which X86FlagsCopyLowering turns into tests of single conditions.
	Register SaveFlags(MachineBasicBlock block, MachineInstr before, MDNode loc)
	{
		let register = mRegInfo.CreateVirtual(GetClass(X86RegClass.GR32));
		mFunc.Build(block, before, TargetOpcode.COPY, loc).Def(register).Use(cFlags);
		return register;
	}

	void RestoreFlags(MachineBasicBlock block, MachineInstr before, MDNode loc, Register register) =>
		mFunc.Build(block, before, TargetOpcode.COPY, loc).Def(cFlags).Use(register);

	/// Moves the state into the high bits of the stack pointer. User programs have zeros there, so that an address with ones is no valid one.
	void MergeStateIntoSP(MachineBasicBlock block, MachineInstr before, MDNode loc, Register state)
	{
		let shifted = CreateState();
		SetFlagsDead(mFunc.Build(block, before, X86.SHL64ri, loc).Def(shifted).Use(state, .Kill).Imm(47));
		SetFlagsDead(mFunc.Build(block, before, X86.OR64rr, loc).Def(X86.RSP).Use(X86.RSP).Use(shifted, .Kill));
	}

	Register ExtractStateFromSP(MachineBasicBlock block, MachineInstr before, MDNode loc)
	{
		let state = CreateState();
		let copy = CreateState();
		mFunc.Build(block, before, TargetOpcode.COPY, loc).Def(copy).Use(X86.RSP);
		SetFlagsDead(mFunc.Build(block, before, X86.SAR64ri, loc).Def(state).Use(copy, .Kill).Imm(63));
		return state;
	}

	/// Mixes the state into the registers of an address.
	void HardenLoadAddress(MachineInstr inst, int first)
	{
		let block = inst.mParent;
		let loc = inst.mDebugLoc;
		var areFlagsLive = AreFlagsLive(block, inst);

		// The operands with registers that need a safe copy. A frame index and the stack pointer cannot be changed, and the instruction pointer needs no change.
		let operands = scope List<int>();
		let baseIndex = first + X86.AddrBaseReg;
		let indexIndex = first + X86.AddrIndexReg;
		if (inst[baseIndex].IsReg && inst[baseIndex].Reg.IsValid && (inst[baseIndex].Reg != X86.RSP) && (inst[baseIndex].Reg != X86.RIP))
			operands.Add(baseIndex);
		if (inst[indexIndex].Reg.IsValid && (operands.IsEmpty || (inst[baseIndex].Reg != inst[indexIndex].Reg)))
			operands.Add(indexIndex);
		Runtime.Assert(!operands.IsEmpty, "Should have exactly one or two registers to harden!");
		// If any of the registers have already been hardened in this block, use the copies.
		for (int i = operands.Count - 1; i >= 0; i--)
		{
			if (!mHardened.TryGetValue(inst[operands[i]].Reg, let known))
				continue;
			inst[operands[i]].Reg = known;
			operands.RemoveAt(i);
		}
		if (operands.IsEmpty)
			return;

		let state = mStates.GetValueAtEndOfBlock(block);
		// If EFLAGS are live and we don't have access to instructions that avoid clobbering EFLAGS we need to save and restore them.
		Register flags = .None;
		if (areFlagsLive && !mSubtarget.mFeatures.HasBMI2)
		{
			areFlagsLive = false;
			flags = SaveFlags(block, inst, loc);
		}
		for (let index in operands)
		{
			let register = inst[index].Reg;
			let regClass = mRegInfo.GetClass(register);
			let safe = mRegInfo.CreateVirtual(regClass);
			MachineInstr Build(int opcode, Register result) => mFunc.Build(block, inst, opcode, loc).Def(result);
			bool Is(int id) => regClass.HasSuperClassEq(GetClass(id));

			// If this is a vector register, we'll need somewhat custom logic to handle hardening it.
			if (!mSubtarget.mFeatures.HasVLX && (Is(X86RegClass.VR128) || Is(X86RegClass.VR256)))
			{
				let is128 = Is(X86RegClass.VR128);
				// Move our state into a vector register and broadcast it.
				let vector = mRegInfo.CreateVirtual(GetClass(X86RegClass.VR128));
				Build(X86.VMOV64toPQIrr, vector).Use(state);
				let broadcast = mRegInfo.CreateVirtual(regClass);
				Build(is128 ? X86.VPBROADCASTQrr : X86.VPBROADCASTQYrr, broadcast).Use(vector);
				Build(is128 ? X86.VPORrr : X86.VPORYrr, safe).Use(broadcast).Use(register);
			}
			else if (Is(X86RegClass.VR128X) || Is(X86RegClass.VR256X) || Is(X86RegClass.VR512))
			{
				let is128 = Is(X86RegClass.VR128X);
				let is256 = Is(X86RegClass.VR256X);
				// Broadcast our state into a vector register.
				let broadcast = mRegInfo.CreateVirtual(regClass);
				Build(is128 ? X86.VPBROADCASTQrZ128rr : is256 ? X86.VPBROADCASTQrZ256rr : X86.VPBROADCASTQrZrr, broadcast).Use(state);
				Build(is128 ? X86.VPORQZ128rr : is256 ? X86.VPORQZ256rr : X86.VPORQZrr, safe).Use(broadcast).Use(register);
			}
			else
			{
				if (!Is(X86RegClass.GR64))
					CodeGenError.Fatal("speculative load hardening of this address is only supported on 64-bit x86");
				if (areFlagsLive)
					// We need to avoid touching EFLAGS so shift out all but the least significant bit using the instruction that doesn't update flags.
					Build(X86.SHRX64rr, safe).Use(register).Use(state);
				else
					SetFlagsDead(Build(X86.OR64rr, safe).Use(state).Use(register));
			}
			mHardened[register] = safe;
			inst[index].Reg = safe;
		}
		if (flags.IsValid)
			RestoreFlags(block, inst, loc, flags);
	}

	/// The only instruction that uses the result and can be hardened in place of this one. Returns false if this one has to be, and null if there are no uses left.
	bool FindSingleUse(MachineInstr inst, HashSet<MachineInstr> hardened, out MachineInstr single)
	{
		single = null;
		let result = inst[0].Reg;
		for (let user in mRegInfo.UseInstructions(result))
		{
			// If we're already going to harden this use, it is data invariant, it does not interfere with EFLAGS, and within our block.
			if (hardened.Contains(user))
			{
				// If we've already decided to harden a non-load, we must have sunk some other post-load hardened instruction to it.
				if (!X86InstrInfo.IsDataInvariantLoad(user) || DefinesLiveFlags(user))
					continue;
				// Otherwise, this is a load and the load component can't be data invariant so check how this register is being used.
				let first = X86InstrInfo.GetFirstAddressOperand(user);
				let baseOperand = ref user[first + X86.AddrBaseReg];
				let indexOperand = ref user[first + X86.AddrIndexReg];
				if ((baseOperand.IsReg && (baseOperand.Reg == result)) || (indexOperand.IsReg && (indexOperand.Reg == result)))
					// The load uses the register as part of its address making it not invariant.
					return false;
				continue;
			}
			// If we already have a single use, this would make two.
			if (single != null)
				return false;
			// If this single use isn't data invariant, isn't in this block, or has interfering EFLAGS, we can't sink the hardening to it.
			if (!mInfo.IsDataInvariant(user) || (user.mParent != inst.mParent) || DefinesLiveFlags(user))
				return false;
			// If this instruction defines multiple registers bail as we won't harden all of them.
			if (user.mDesc.mNumDefs > 1)
				return false;
			// If this register isn't a virtual register we can't walk uses of sanely, just bail. Also check that its register class is one of the ones we can harden.
			if (!user[0].IsReg || !CanHarden(user[0].Reg))
				return false;
			single = user;
		}
		return true;
	}

	/// Follows a value to the last of the instructions that only compute with it, so that one hardening does for all loads in between.
	MachineInstr SinkPostLoadHardening(MachineInstr initial, HashSet<MachineInstr> hardened)
	{
		var inst = initial;
		while ((inst != null) && FindSingleUse(inst, hardened, let single))
			inst = single;
		return inst;
	}

	static int GetSizeIndex(TargetRegisterClass regClass)
	{
		switch (regClass.mRegSize)
		{
		case 8: return 0;
		case 16: return 1;
		case 32: return 2;
		case 64: return 3;
		default: return -1;
		}
	}

	bool CanHarden(Register register)
	{
		// We only support hardening virtual registers.
		if (!register.IsVirtual)
			return false;
		let regClass = mRegInfo.GetClass(register);
		// We don't support post-load hardening of vectors.
		let size = GetSizeIndex(regClass);
		if (size < 0)
			return false;
		// If this register class is explicitly constrained to a class that doesn't require REX prefix, we may not be able to satisfy that constraint when
		// emitting the hardening instructions, so bail out here.
		if (regClass == GetClass(int[?](X86RegClass.GR8_NOREX, X86RegClass.GR16_NOREX, X86RegClass.GR32_NOREX, X86RegClass.GR64_NOREX)[size]))
			return false;
		return regClass.HasSuperClassEq(GetClass(int[?](X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64)[size]));
	}

	/// Mixes the state into a value: all bits are ones if the program should not be here.
	Register HardenValue(Register register, MachineBasicBlock block, MachineInstr before, MDNode loc)
	{
		Runtime.Assert(CanHarden(register), "Cannot harden this register!");
		let regClass = mRegInfo.GetClass(register);
		let size = GetSizeIndex(regClass);
		var state = mStates.GetValueAtEndOfBlock(block);
		if (size != 3)
		{
			let narrow = mRegInfo.CreateVirtual(regClass);
			mFunc.Build(block, before, TargetOpcode.COPY, loc).Def(narrow).Use(state, int[?](X86.sub_8bit, X86.sub_16bit, X86.sub_32bit)[size]);
			state = narrow;
		}
		Register flags = .None;
		if (AreFlagsLive(block, before))
			flags = SaveFlags(block, before, loc);
		let result = mRegInfo.CreateVirtual(regClass);
		SetFlagsDead(mFunc.Build(block, before, int[?](X86.OR8rr, X86.OR16rr, X86.OR32rr, X86.OR64rr)[size], loc).Def(result).Use(state).Use(register));
		if (flags.IsValid)
			RestoreFlags(block, before, loc, flags);
		return result;
	}

	Register HardenPostLoad(MachineInstr inst)
	{
		let old = inst[0].Reg;
		// Because we want to completely replace the uses of this def'ed value with the hardened value, create a dedicated new register for the unhardened one.
		let unhardened = mRegInfo.CreateVirtual(mRegInfo.GetClass(old));
		inst[0].Reg = unhardened;
		let result = HardenValue(unhardened, inst.mParent, inst.mNext, inst.mDebugLoc);
		mRegInfo.ReplaceRegister(old, result);
		return result;
	}

	void HardenIndirectCallOrJump(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.FARCALL16m, X86.FARCALL32m, X86.FARCALL64m, X86.FARJMP16m, X86.FARJMP32m, X86.FARJMP64m: return;
		}
		// We should never see a loading instruction at this point, as those should have been unfolded.
		Runtime.Assert(!inst.MayLoad, "Found a lingering loading instruction!");
		// If the first operand isn't a register, this is a branch or call instruction with an immediate operand which doesn't need to be hardened.
		if (!inst[0].IsReg)
			return;
		let old = inst[0].Reg;
		// Try to lookup a hardened version of this register.
		if (!mHardened.TryGetValue(old, var hardened))
		{
			hardened = HardenValue(old, inst.mParent, inst, inst.mDebugLoc);
			mHardened[old] = hardened;
		}
		inst[0].Reg = hardened;
	}

	/// Passes the state to the called function and back, and checks behind the call that the function has returned to the right place.
	void TraceStateThroughCall(MachineInstr inst)
	{
		let block = inst.mParent;
		let loc = inst.mDebugLoc;
		let after = inst.mNext;
		if (CodeGenTuning.sSLHFencesCalls)
		{
			// Tail call, we don't return to this function.
			if (!inst.IsReturn)
				mFunc.Build(block, after, X86.LFENCE, loc);
			return;
		}
		// First, we transfer the predicate state into the called function by merging it into the stack pointer. This will kill the current def of the state.
		MergeStateIntoSP(block, inst, loc, mStates.GetValueAtEndOfBlock(block));
		// If this call is also a return, it is a tail call and we don't need anything else to handle it so just return. Also, if there are no further instructions
		// and no successors, this call does not return so we can also bail.
		if (inst.IsReturn || ((after == null) && block.mSuccessors.IsEmpty))
			return;

		// Create a symbol to track the return address and attach it to the call machine instruction.
		let symbol = mFunc.mContext.CreateTempSymbol("slh_ret_addr");
		inst.PostSymbol = symbol;
		Register expected = .None;
		// If we have no red zones or if the function returns twice (possibly without using the `ret` instruction) like setjmp, we need to save the expected return
		// address prior to the call.
		if (!((X86FrameLowering)mFunc.mFrameLowering).HasRedZone(mFunc) || mFunc.mExposesReturnsTwice)
		{
			expected = CreateAddress();
			if (mHasAbsoluteLabels)
				mFunc.Build(block, inst, X86.MOV64ri32, loc).Def(expected).Add(.Symbol(symbol));
			else
				LoadAddress(block, inst, loc, expected, .Symbol(symbol));
		}
		// If we didn't pre-compute the expected return address into a register, then red zones are enabled and the return address is still available on the stack
		// immediately after the call. As the very first instruction, we load it into a register.
		else
		{
			expected = CreateAddress();
			mFunc.Build(block, after, X86.MOV64rm, loc).Def(expected).Use(X86.RSP).Imm(1).Reg(.None).Imm(-8).Reg(.None);
		}
		// Now we extract the callee's predicate state from the stack pointer.
		let state = ExtractStateFromSP(block, after, loc);
		// Test the expected return address against our actual address.
		if (mHasAbsoluteLabels)
			mFunc.Build(block, after, X86.CMP64ri32, loc).Use(expected, .Kill).Add(.Symbol(symbol));
		else
		{
			let actual = CreateAddress();
			LoadAddress(block, after, loc, actual, .Symbol(symbol));
			mFunc.Build(block, after, X86.CMP64rr, loc).Use(expected, .Kill).Use(actual, .Kill);
		}
		let updated = PoisonIf(block, after, loc, state, X86.COND_NE, let move);
		move[1].IsKill = true;
		KillFlags(move);
		mStates.AddAvailableValue(block, updated);
	}

	// Loads

	static bool IsIn(HashSet<Register> registers, Register register) => register.IsValid && registers.Contains(register);

	/// Decides which loads of the block get a safe address and which a safe result.
	void ChooseLoads(MachineBasicBlock block, HashSet<MachineInstr> postLoad, HashSet<MachineInstr> addresses)
	{
		let hardenedRegisters = scope HashSet<Register>();
		// Values that come from loads with a safe address need no hardening in later addresses.
		let dependent = scope HashSet<Register>();
		for (let inst in block.Instructions)
		{
			let defs = inst.NumExplicitDefs;
			for (int i = defs; i < inst.NumOperands; i++)
			{
				if (!inst[i].IsReg || !dependent.Contains(inst[i].Reg))
					continue;
				for (int j < defs)
				{
					if (inst[j].IsReg)
						dependent.Add(inst[j].Reg);
				}
				break;
			}
			// Both Intel and AMD are guiding that they will change the semantics of LFENCE to be a speculation barrier, so if we see one, there is no more need to
			// guard things in this block.
			if (inst.Opcode == X86.LFENCE)
				break;
			if (!inst.MayLoad || (inst.Opcode == X86.MFENCE))
				continue;
			let first = X86InstrInfo.GetFirstAddressOperand(inst);
			if (first < 0)
				continue;
			Register baseReg = .None;
			if (inst[first + X86.AddrBaseReg].IsReg && (inst[first + X86.AddrBaseReg].Reg != X86.RIP))
				baseReg = inst[first + X86.AddrBaseReg].Reg;
			let indexReg = inst[first + X86.AddrIndexReg].Reg;
			// No register operands, or one that depends on a hardened load.
			if ((!baseReg.IsValid && !indexReg.IsValid) || IsIn(dependent, baseReg) || IsIn(dependent, indexReg))
				continue;

			// If post-load hardening is enabled, this load is compatible with post-load hardening, and we aren't already going to harden one of the address
			// registers, queue it up to be hardened post-load. Notably, even once hardened this won't introduce a useful dependency that could prune out
			// subsequent loads.
			if (CodeGenTuning.sSLHHardensPostLoad && X86InstrInfo.IsDataInvariantLoad(inst) && !DefinesLiveFlags(inst) && (inst.mDesc.mNumDefs == 1) && inst[0].IsReg &&
				CanHarden(inst[0].Reg) && !hardenedRegisters.Contains(baseReg) && !hardenedRegisters.Contains(indexReg))
			{
				postLoad.Add(inst);
				hardenedRegisters.Add(inst[0].Reg);
				continue;
			}
			// Record this instruction for address hardening and record its register operands as being address-hardened.
			addresses.Add(inst);
			if (baseReg.IsValid)
				hardenedRegisters.Add(baseReg);
			if (indexReg.IsValid)
				hardenedRegisters.Add(indexReg);
			for (int i < defs)
			{
				if (inst[i].IsReg)
					dependent.Add(inst[i].Reg);
			}
		}
	}

	/// Returns whether calls and returns still have to be looked at.
	bool HardenLoad(MachineInstr inst, HashSet<MachineInstr> postLoad, HashSet<MachineInstr> addresses)
	{
		if (addresses.Remove(inst))
		{
			HardenLoadAddress(inst, X86InstrInfo.GetFirstAddressOperand(inst));
			return false;
		}
		if (postLoad.Remove(inst))
		{
			Runtime.Assert(!inst.IsCall, "Must not try to post-load harden a call!");
			// If this is a data-invariant load and there is no EFLAGS interference, we want to try and sink any hardening as far as possible.
			if (X86InstrInfo.IsDataInvariantLoad(inst) && !DefinesLiveFlags(inst))
			{
				// Sink the instruction we'll need to harden as far as we can down the graph.
				let sunk = SinkPostLoadHardening(inst, postLoad);
				if (sunk != inst)
				{
					// If the sinking completely removed the need for hardening, there is nothing left to do.
					if (sunk != null)
						postLoad.Add(sunk);
					return false;
				}
			}
			let hardened = HardenPostLoad(inst);
			// Mark the resulting hardened register as such so we don't re-harden.
			mHardened[hardened] = hardened;
			return false;
		}
		// Check for an indirect call or branch that may need its input hardened even if we couldn't find the specific load used, or were able to avoid hardening it.
		if ((inst.IsCall || inst.IsBranch) && CodeGenTuning.sSLHHardensIndirect)
			HardenIndirectCallOrJump(inst);
		return true;
	}

	void HardenBlocks()
	{
		let postLoad = scope HashSet<MachineInstr>();
		let addresses = scope HashSet<MachineInstr>();
		for (let block in mFunc.Blocks)
		{
			if (CodeGenTuning.sSLHHardensLoads)
				ChooseLoads(block, postLoad, addresses);
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if ((CodeGenTuning.sSLHHardensLoads && !HardenLoad(inst, postLoad, addresses)) || !CodeGenTuning.sSLHIsInterprocedural)
					continue;
				if (inst.IsCall)
					TraceStateThroughCall(inst);
				else if (inst.IsReturn && !CodeGenTuning.sSLHFencesCalls)
					MergeStateIntoSP(block, inst, inst.mDebugLoc, mStates.GetValueAtEndOfBlock(block));
			}
			postLoad.Clear();
			addresses.Clear();
			mHardened.Clear();
		}
	}

	void Run()
	{
		if (CodeGenTuning.sSLHUsesFences)
		{
			HardenEdgesWithFences();
			return;
		}
		let entry = mFunc.FirstBlock;
		let before = entry.SkipPHIsLabelsAndDebug(entry.mFirst);
		// See if we have any conditional branching blocks that we will need to trace predicate state through.
		let hasVulnerableLoad = HasVulnerableLoad();
		let infos = scope List<ConditionInfo>();
		defer { ClearAndDeleteItems!(infos); }
		CollectConditions(infos);
		// If we have no interesting conditions or loads, nothing to do here.
		if (!hasVulnerableLoad && infos.IsEmpty)
			return;

		// The poison value is required to be an all-ones value for many aspects of this mitigation.
		mPoison = CreateState();
		mFunc.Build(entry, before, X86.MOV64ri32).Def(mPoison).Imm(-1);
		// If we have loads being hardened and we've asked for call and ret edges to get a full fence-based mitigation, inject that fence.
		if (hasVulnerableLoad && CodeGenTuning.sSLHFencesCalls)
			mFunc.Build(entry, before, X86.LFENCE);
		// If we guarded the entry with an LFENCE and have no conditionals to protect in blocks, then we're done.
		if (CodeGenTuning.sSLHFencesCalls && infos.IsEmpty)
			return;
		if (CodeGenTuning.sSLHIsInterprocedural && !CodeGenTuning.sSLHFencesCalls)
			// Set up the predicate state by extracting it from the incoming stack pointer so we pick up any misspeculation in our caller.
			mInitialState = ExtractStateFromSP(entry, before, null);
		else
		{
			// Otherwise, just build the predicate state itself by zeroing a register as we don't need any initial state.
			mInitialState = CreateState();
			let low = mRegInfo.CreateVirtual(GetClass(X86RegClass.GR32));
			let zero = mFunc.Build(entry, before, X86.MOV32r0).Def(low);
			zero[zero.FindDef(cFlags, null)].IsDead = true;
			mFunc.Build(entry, before, TargetOpcode.SUBREG_TO_REG).Def(mInitialState).Imm(0).Use(low).Imm(X86.sub_32bit);
		}
		// We're going to need to trace predicate state throughout the function's CFG. Prepare for this by setting up our initial state of PHIs with unique
		// predecessor entries and all the initial predicate state.
		CanonicalizePHIs();
		mStates.Initialize(mInitialState);
		mStates.AddAvailableValue(entry, mInitialState);

		let moves = scope List<MachineInstr>();
		TraceStateThroughCFG(infos, moves);
		// We may also enter basic blocks in this function via exception handling control flow. Here, if we are hardening interprocedurally, we need to re-capture
		// the predicate state from the throwing code.
		if (CodeGenTuning.sSLHIsInterprocedural)
		{
			for (let block in mFunc.Blocks)
			{
				if (block.mIsEHPad)
					mStates.AddAvailableValue(block, ExtractStateFromSP(block, block.SkipPHIsAndLabels(block.mFirst), null));
			}
		}
		if (CodeGenTuning.sSLHHardensIndirect)
		{
			// If we are going to harden calls and jumps we need to unfold their memory operands.
			UnfoldCallAndJumpLoads();
			// Then we trace predicate state through the indirect branches.
			TraceStateThroughIndirectBranches(moves);
		}
		// Now that we have the predicate state available at the start of each block in the CFG, trace it through each block, hardening vulnerable instructions as
		// we go.
		HardenBlocks();

		// Now rewrite all the uses of the pred state using the SSA updater to insert PHIs connecting the state between blocks along the CFG edges.
		for (let move in moves)
		{
			for (int i < move.NumOperands)
			{
				if (move[i].IsReg && (move[i].Reg == mInitialState))
					mStates.RewriteUse(&move[i]);
			}
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if ((CodeGenTuning.sHardensSpeculativeLoads || func.mSource.HasFnAttribute(.SpeculativeLoadHardening)) && (func.FirstBlock != null))
			scope X86SpeculativeLoadHardening(func).Run();
	}
}
