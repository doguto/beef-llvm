// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FlagsCopyLowering.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Removes copies of the flags, which no instruction can do well: each condition that is needed behind the copy goes into a register while the flags are
/// there, and is tested again before its use.
class X86FlagsCopyLowering
{
	static readonly Register cFlags = X86.EFLAGS;

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly X86Subtarget mFeatures;
	readonly MachineDominatorTree mDomTree;

	/// Where the flags of the current copy are saved. No instruction is the end of the block.
	MachineBasicBlock mTestBlock;
	MachineInstr mTestPos;
	MDNode mTestLoc;
	/// The register with each condition.
	Register[16] mConditions;

	this(MachineFunction func, MachineDominatorTree domTree)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mFeatures = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		mDomTree = domTree;
	}

	static bool IsSetCC(int opcode)
	{
		switch (opcode)
		{
		case X86.SETCCr, X86.SETCCm, X86.SETCCr_EVEX, X86.SETCCm_EVEX, X86.SETZUCCr, X86.SETZUCCm: return true;
		default: return false;
		}
	}

	/// Instructions that read the carry flag only.
	bool IsArithmetic(int opcode)
	{
		if ((opcode == X86.SETB_C32r) || (opcode == X86.SETB_C64r))
			return true;
		let name = mFunc.mInstrInfo.GetName(opcode);
		return (name.Length > 3) && name[3].IsDigit && (name.StartsWith("ADC") || name.StartsWith("SBB") || name.StartsWith("RCL") || name.StartsWith("RCR"));
	}

	static bool DefinesFlags(MachineInstr inst) => inst.FindDef(cFlags, null) >= 0;

	/// Whether the linker may change the instruction for thread-local storage.
	static bool HasRelocation(MachineInstr inst) => ((inst.Opcode == X86.ADD64rm) || (inst.Opcode == X86.ADD64mr_ND) ||
		(inst.Opcode == X86.ADD64rm_ND)) && (inst[X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags) + X86II.GetOperandBias(inst.mDesc) + X86.AddrDisp].TargetFlags == X86II.MO_GOTTPOFF);

	// Blocks

	/// Puts the second of two conditional jumps with what follows into a block of its own.
	void Split(MachineInstr jump)
	{
		let block = jump.mParent;
		let unsplit = jump.PrevBundle[0].Block;
		bool isEdgeSplit = block.GetFallThrough() == unsplit;
		for (var inst = jump; inst != null; inst = inst.mNext)
		{
			for (let operand in ref inst.mOperands)
				isEdgeSplit |= operand.IsBlock && (operand.Block == unsplit);
		}
		let added = mFunc.CreateBlock();
		mFunc.InsertBlock(added, block.mNext);
		added.Splice(null, block, jump, null);
		for (int i < block.mSuccessors.Count)
		{
			if (isEdgeSplit || (block.mSuccessors[i] != unsplit))
				added.CopySuccessor(block, i);
		}
		if (!isEdgeSplit)
			added.NormalizeProbabilities();
		for (let successor in added.mSuccessors)
		{
			if (successor != unsplit)
				block.ReplaceSuccessor(successor, added);
		}

		for (let successor in added.mSuccessors)
		{
			for (let phi in successor.PHIs)
			{
				for (int i = 1; i < phi.NumOperands; i += 2)
				{
					if (phi[i + 1].Block != block)
						continue;
					if (!isEdgeSplit || (successor != unsplit))
					{
						phi[i + 1].Block = added;
						continue;
					}
					// The edge from the old block stays.
					phi.Add(phi[i]).Block(added);
					break;
				}
			}
		}
	}

	bool HasClobber(MachineInstr first, MachineInstr end, MachineInstr copy)
	{
		for (let inst in MachineBasicBlock.Range(first, end))
		{
			if ((inst != copy) && DefinesFlags(inst))
				return true;
		}
		return false;
	}

	/// Whether something between two blocks, of which the first dominates the other, writes the flags.
	bool HasClobberBetween(MachineBasicBlock begin, MachineBasicBlock end, MachineInstr copy)
	{
		let visited = scope HashSet<MachineBasicBlock>();
		let worklist = scope List<MachineBasicBlock>();
		visited.Add(begin);
		worklist.Add(end);
		while (!worklist.IsEmpty)
		{
			for (let pred in worklist.PopBack().mPredecessors)
			{
				if (!visited.Add(pred))
					continue;
				if (HasClobber(pred.mFirst, null, copy))
					return true;
				worklist.Add(pred);
			}
		}
		return false;
	}

	/// Sets the place where the flags are saved: as high as they are the same, so that several copies share the instructions.
	void FindTestPlace(MachineInstr source, MachineInstr copy)
	{
		mTestBlock = source.mParent;
		mTestPos = source;
		mTestLoc = source.mDebugLoc;
		while (mTestBlock.IsLiveIn(X86.EFLAGS) && !mTestBlock.mPredecessors.IsEmpty && !HasClobber(mTestBlock.mFirst, mTestPos, copy))
		{
			var higher = mTestBlock.mPredecessors[0];
			for (let pred in mTestBlock.mPredecessors)
				higher = mDomTree.FindNearestCommonDominator(higher, pred);
			let terminator = higher.FirstTerminator;
			if (HasClobberBetween(higher, mTestBlock, copy) || ((terminator != null) && HasClobber(terminator, null, copy)))
				return;
			mTestBlock = higher;
			mTestPos = terminator;
			mTestLoc = null;
		}
	}

	// Conditions

	/// Finds conditions that are in registers already.
	void CollectConditions()
	{
		mConditions = default;
		var inst = (mTestPos != null) ? mTestPos.PrevBundle : mTestBlock.LastBundle;
		for (; inst != null; inst = inst.PrevBundle)
		{
			if (IsSetCC(inst.Opcode) && !inst.MayStore && inst[0].IsReg && inst[0].Reg.IsVirtual)
				mConditions[X86InstrInfo.GetCondition(inst)] = inst[0].Reg;
			if (DefinesFlags(inst))
				return;
		}
	}

	Register GetCondition(int condition)
	{
		if (!mConditions[condition].IsValid)
		{
			let register = mRegInfo.CreateVirtual(mFunc.mRegisterInfo.GetRegClass(X86RegClass.GR8));
			let opcode = (mFeatures.HasZU && !mFeatures.PreferLegacySetCC) ? X86.SETZUCCr : X86.SETCCr;
			mFunc.Build(mTestBlock, mTestPos, opcode, mTestLoc).Def(register).Imm(condition);
			mConditions[condition] = register;
		}
		return mConditions[condition];
	}

	void SetFlagsKill(MachineInstr inst)
	{
		inst[inst.FindUse(cFlags, null)].IsKill = true;
	}

	void RewriteSetCC(MachineInstr inst)
	{
		let register = GetCondition(X86InstrInfo.GetCondition(inst));
		if (!inst.MayStore)
		{
			let old = inst[0].Reg;
			mRegInfo.ClearKillFlags(old);
			mRegInfo.ReplaceRegister(old, register);
			inst.mParent.Erase(inst);
			return;
		}
		let store = mFunc.Build(inst.mParent, inst, X86.MOV8mr, inst.mDebugLoc);
		for (int i < X86.AddrNumOperands)
			store.Add(inst[i]);
		store.Reg(register);
		store.CloneMemOperands(inst);
		inst.mParent.Erase(inst);
	}

	/// The carry flag comes back by an addition that overflows if the condition holds.
	void RewriteArithmetic(MachineInstr inst)
	{
		let register = GetCondition(X86.COND_B);
		let result = mRegInfo.CreateVirtual(mFunc.mRegisterInfo.GetRegClass(X86RegClass.GR8));
		mFunc.Build(inst.mParent, inst, mFeatures.HasNDD ? X86.ADD8ri_ND : X86.ADD8ri, inst.mDebugLoc).Def(result, .Dead).Reg(register).Imm(255);
		SetFlagsKill(inst);
	}

	/// The condition of a move between floating point registers, and the same move if a test has found something other than 0, or 0.
	static (int mCondition, int mNotEqual, int mEqual)? GetFPMove(int opcode)
	{
		int condition;
		switch (opcode)
		{
		case X86.CMOVB_Fp32, X86.CMOVB_Fp64, X86.CMOVB_Fp80: condition = X86.COND_B;
		case X86.CMOVE_Fp32, X86.CMOVE_Fp64, X86.CMOVE_Fp80: condition = X86.COND_E;
		case X86.CMOVP_Fp32, X86.CMOVP_Fp64, X86.CMOVP_Fp80: condition = X86.COND_P;
		case X86.CMOVBE_Fp32, X86.CMOVBE_Fp64, X86.CMOVBE_Fp80: condition = X86.COND_BE;
		case X86.CMOVNB_Fp32, X86.CMOVNB_Fp64, X86.CMOVNB_Fp80: condition = X86.COND_AE;
		case X86.CMOVNE_Fp32, X86.CMOVNE_Fp64, X86.CMOVNE_Fp80: condition = X86.COND_NE;
		case X86.CMOVNP_Fp32, X86.CMOVNP_Fp64, X86.CMOVNP_Fp80: condition = X86.COND_NP;
		case X86.CMOVNBE_Fp32, X86.CMOVNBE_Fp64, X86.CMOVNBE_Fp80: condition = X86.COND_A;
		default: return null;
		}
		switch (opcode)
		{
		case X86.CMOVB_Fp32, X86.CMOVE_Fp32, X86.CMOVP_Fp32, X86.CMOVBE_Fp32, X86.CMOVNB_Fp32, X86.CMOVNE_Fp32, X86.CMOVNP_Fp32, X86.CMOVNBE_Fp32:
			return (condition, X86.CMOVNE_Fp32, X86.CMOVE_Fp32);
		case X86.CMOVB_Fp64, X86.CMOVE_Fp64, X86.CMOVP_Fp64, X86.CMOVBE_Fp64, X86.CMOVNB_Fp64, X86.CMOVNE_Fp64, X86.CMOVNP_Fp64, X86.CMOVNBE_Fp64:
			return (condition, X86.CMOVNE_Fp64, X86.CMOVE_Fp64);
		default:
			return (condition, X86.CMOVNE_Fp80, X86.CMOVE_Fp80);
		}
	}

	/// Jumps and conditional moves.
	void RewriteCondition(MachineInstr inst)
	{
		var condition = X86InstrInfo.GetCondition(inst);
		let move = (condition == X86.COND_INVALID) ? GetFPMove(inst.Opcode) : null;
		if (move.HasValue)
			condition = move.Value.mCondition;
		else if (condition == X86.COND_INVALID)
			Runtime.FatalError("Unknown EFLAGS user!");
		let opposite = X86InstrInfo.GetOppositeCondition(condition);
		let isInverted = !mConditions[condition].IsValid && mConditions[opposite].IsValid;
		let register = GetCondition(isInverted ? opposite : condition);
		mFunc.Build(inst.mParent, inst, X86.TEST8rr, inst.mDebugLoc).Reg(register).Reg(register);
		if (move.HasValue)
			inst.mDesc = mFunc.mInstrInfo.Get(isInverted ? move.Value.mEqual : move.Value.mNotEqual);
		else
			inst[inst.mDesc.NumOperands - 1].Imm = isInverted ? X86.COND_E : X86.COND_NE;
		SetFlagsKill(inst);
	}

	// Copies

	/// Blocks from which the block can be reached, with itself.
	static void GetAncestors(MachineBasicBlock block, HashSet<MachineBasicBlock> ancestors)
	{
		let worklist = scope List<MachineBasicBlock>();
		ancestors.Add(block);
		worklist.Add(block);
		while (!worklist.IsEmpty)
		{
			for (let pred in worklist.PopBack().mPredecessors)
			{
				if (ancestors.Add(pred))
					worklist.Add(pred);
			}
		}
	}

	/// Keeps the flags instead of the copy if all instructions between that write them can do without. Returns whether that was possible.
	bool RemoveClobbers(MachineInstr copy, MachineInstr source)
	{
		let ancestors = scope HashSet<MachineBasicBlock>();
		GetAncestors(copy.mParent, ancestors);
		let clobbers = scope List<MachineInstr>();
		for (let block in ancestors)
		{
			let first = (block != source.mParent) ? block.mFirst : source.NextBundle;
			for (let inst in MachineBasicBlock.Range(first, (block != copy.mParent) ? null : copy))
			{
				let def = inst.FindDef(cFlags, null);
				if (def < 0)
					continue;
				if (!inst[def].IsDead || (X86InstrMapping.GetWithoutFlags(inst.Opcode) == 0) || HasRelocation(inst))
					return false;
				clobbers.Add(inst);
			}
		}
		for (let block in ancestors)
		{
			if (block != source.mParent)
				block.AddLiveIn(X86.EFLAGS);
		}
		copy.mParent.Erase(copy);
		if (mRegInfo.HasNoUsesNoDebug(source[0].Reg))
			source.mParent.Erase(source);
		for (let inst in clobbers)
		{
			inst.mDesc = mFunc.mInstrInfo.Get(X86InstrMapping.GetWithoutFlags(inst.Opcode));
			inst.RemoveOperand(inst.FindDef(cFlags, null));
		}
		return true;
	}

	/// Rewrites the uses of the flags that a copy sets.
	void RewriteUses(MachineInstr copy, MachineInstr source)
	{
		// Jumps come last, as they may split blocks.
		let jumps = scope List<MachineInstr>();
		let blocks = scope List<MachineBasicBlock>();
		let visited = scope HashSet<MachineBasicBlock>();
		let copyBlock = copy.mParent;
		blocks.Add(copyBlock);
		while (!blocks.IsEmpty)
		{
			let block = blocks.PopBack();
			// In a loop the part above the copy may come later.
			let isFirst = (block == copyBlock) && !visited.Contains(block);
			bool isKilled = false;
			MachineInstr next;
			for (var inst = isFirst ? copy.mNext : block.mFirst; inst != null; inst = next)
			{
				next = inst.mNext;
				if ((inst == copy) || (inst == source))
					break;
				let use = inst.FindUse(cFlags, null);
				isKilled = inst.ModifiesRegister(cFlags, mFunc.mRegisterInfo);
				if (use < 0)
				{
					if (isKilled)
						break;
					continue;
				}
				isKilled |= inst[use].IsKill;
				if (X86InstrInfo.GetBranchCondition(inst) != X86.COND_INVALID)
				{
					for (var jump = inst; (jump != null) && (X86InstrInfo.GetBranchCondition(jump) != X86.COND_INVALID); jump = jump.mNext)
						jumps.Add(jump);
					break;
				}
				if (inst.IsCopy)
				{
					mRegInfo.ReplaceRegister(inst[0].Reg, source[0].Reg);
					block.Erase(inst);
				}
				else if (IsSetCC(inst.Opcode))
					RewriteSetCC(inst);
				else if (IsArithmetic(inst.Opcode))
					RewriteArithmetic(inst);
				else
					RewriteCondition(inst);
				if (isKilled)
					break;
			}
			if (isKilled)
				continue;
			for (let successor in block.mSuccessors)
			{
				if (!successor.IsLiveIn(X86.EFLAGS) || !visited.Add(successor))
					continue;
				if ((successor == mTestBlock) || !mDomTree.Dominates(mTestBlock, successor))
					Runtime.FatalError("Cannot lower EFLAGS copy when original copy def does not dominate all uses.");
				blocks.Add(successor);
				successor.RemoveLiveIn(X86.EFLAGS);
			}
		}

		MachineBasicBlock last = null;
		for (let jump in jumps)
		{
			// The test before a jump would change the flags for the next one.
			if (jump.mParent == last)
				Split(jump);
			else
				last = jump.mParent;
			RewriteCondition(jump);
		}
	}

	void Run()
	{
		let copies = scope List<MachineInstr>();
		for (let block in GraphUtils.GetReversePostOrder(mFunc.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsCopy && (inst[0].Reg == cFlags))
					copies.Add(inst);
			}
		}
		for (int i = 0; mFeatures.HasNF && (i < copies.Count);)
		{
			if (RemoveClobbers(copies[i], mRegInfo.GetVirtualDef(copies[i][1].Reg)))
				copies.RemoveAt(i);
			else
				i++;
		}
		for (let copy in copies)
		{
			let source = mRegInfo.GetVirtualDef(copy[1].Reg);
			if (!source.IsCopy)
				Runtime.FatalError("Cannot lower EFLAGS copy unless it is defined in turn by a copy!");
			if (!copy[0].IsDead)
			{
				FindTestPlace(source, copy);
				CollectConditions();
				RewriteUses(copy, source);
			}
			copy.mParent.Erase(copy);
			if (mRegInfo.HasNoUses(source[0].Reg))
				source.mParent.Erase(source);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		for (let inst in func.mRegInfo.DefInstructions(cFlags))
		{
			if (inst.IsCopy)
			{
				scope X86FlagsCopyLowering(func, manager.Dominators).Run();
				return;
			}
		}
	}
}
