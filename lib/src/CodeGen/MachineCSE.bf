// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineCSE.cpp and of isPotentiallyReachable in llvm/lib/Analysis/CFG.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Removes instructions that compute what a dominating one has computed. Instructions in two branches first get a copy in front of both.
class MachineCSE
{
	typealias PhysicalDef = (int mIndex, MCRegister mRegister);

	const int cMaxUses = 1024;

	MachineFunction mFunc;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineRegisterInfo mRegInfo;
	MachineDominatorTree mDominators;
	MachineBlockFrequencyInfo mFrequencies;

	/// The innermost instruction for an expression in the scopes of the block and its dominators.
	Dictionary<MachineInstrExpression, MachineInstr> mKnown = new .() ~ delete _;
	/// What the scopes have added, with what was there before, or null.
	List<(MachineInstrExpression mKey, MachineInstr mOld)> mUndo = new .() ~ delete _;

	// Of the instruction at hand: physical registers that it uses or defines, with all that overlap them, and definitions that are read later.
	HashSet<MCRegister> mPhysicalRefs = new .() ~ delete _;
	List<PhysicalDef> mPhysicalDefs = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let pass = scope Self();
		pass.mFunc = func;
		pass.mInstrInfo = func.mInstrInfo;
		pass.mRegisterInfo = func.mRegisterInfo;
		pass.mRegInfo = func.mRegInfo;
		pass.mDominators = manager.Dominators;
		pass.mFrequencies = manager.Frequencies;
		pass.HoistPartiallyRedundant();
		pass.RemoveRedundant();
	}

	// Common subexpressions

	void RemoveRedundant()
	{
		let work = scope List<(MachineDomTreeNode mNode, int mUndoStart)>();
		work.Add((mDominators.mRootNode, -1));
		while (!work.IsEmpty)
		{
			let (node, undoStart) = work.PopBack();
			if (undoStart >= 0)
			{
				// All dominated blocks are done.
				while (mUndo.Count > undoStart)
				{
					let (key, old) = mUndo.PopBack();
					if (old != null)
						mKnown[key] = old;
					else
						mKnown.Remove(key);
				}
				continue;
			}
			work.Add((node, mUndo.Count));
			ProcessBlock(node.mBlock);
			for (let child in node.mChildren)
				work.Add((child, -1));
		}
	}

	MachineInstr Find(MachineInstr inst) => mKnown.TryGetValue(.(inst), let known) ? known : null;

	void Remember(MachineInstr inst)
	{
		// An older one can stay the key, as it is equal.
		mUndo.Add((.(inst), Find(inst)));
		mKnown[.(inst)] = inst;
	}

	void ProcessBlock(MachineBasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			if (!IsCandidate(inst))
				continue;
			var known = Find(inst);
			if ((known == null) && PropagateCopies(inst))
			{
				// What was a SUBREG_TO_REG of a copy may be nothing for this pass any more.
				if (inst.IsCopyLike)
					continue;
				known = Find(inst);
			}
			if ((known == null) && inst.IsCommutable)
			{
				let commuted = mInstrInfo.Commute(inst);
				if (commuted != null)
				{
					known = Find(commuted);
					if (commuted != inst)
						commuted.Erase();
					else if (known == null)
						mInstrInfo.Commute(inst);
				}
			}
			// The physical registers must hold the same at both places.
			bool isCrossBlock = false;
			mPhysicalRefs.Clear();
			mPhysicalDefs.Clear();
			if ((known != null) && FindPhysicalRefs(inst, let definesUse) && (definesUse || !DefsReach(known, inst, ref isCrossBlock)))
				known = null;
			if ((known == null) || (inst.IsConvergent && (known.mParent != block)) || !Replace(inst, known, isCrossBlock))
				Remember(inst);
		}
	}

	static bool IsCandidate(MachineInstr inst)
	{
		if (inst.IsPosition || inst.IsPHI || inst.IsImplicitDef || inst.IsKill || inst.IsInlineAsm || inst.IsDebugInstr || inst.IsJumpTableDebugInfo ||
			inst.IsFakeUse || inst.IsCopyLike)
			return false;
		if (inst.MayStore || inst.IsCall || inst.IsTerminator || inst.MayRaiseFPException || inst.HasUnmodeledSideEffects)
			return false;
		if (inst.MayLoad && !inst.IsDereferenceableInvariantLoad)
			return false;
		// This pseudo is expanded late and with care, so that nothing can get at the value of the guard.
		return inst.Opcode != TargetOpcode.LOAD_STACK_GUARD;
	}

	/// Uses the sources of copies directly. Copies are only removed when nothing else uses them.
	bool PropagateCopies(MachineInstr inst)
	{
		bool changed = false;
		for (var operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsUse || !operand.Reg.IsVirtual)
				continue;
			let register = operand.Reg;
			let isOnlyUse = mRegInfo.HasOneUseNoDebug(register);
			let def = mRegInfo.GetVirtualDef(register);
			if ((def == null) || !def.IsCopy)
				continue;
			let source = def[1].Reg;
			if (!source.IsVirtual || (def[1].SubReg != 0) || !mRegInfo.ConstrainAttributes(source, register))
				continue;
			operand.Reg = source;
			mRegInfo.ClearKillFlags(source);
			if (isOnlyUse)
			{
				def.ChangeDebugValues(source);
				def.Erase();
			}
			changed = true;
		}
		return changed;
	}

	/// Whether nothing reads a physical register behind an instruction, as far as a short look tells.
	bool IsDeadBehind(MCRegister register, MachineInstr inst)
	{
		var current = inst.NextBundle;
		for (int i < mInstrInfo.MachineCSELookAheadLimit)
		{
			current = MachineBasicBlock.SkipDebugForward(current);
			if (current == null)
				// It may be live out.
				return false;
			bool isDefined = false;
			for (let operand in ref current.mOperands)
			{
				if (operand.IsRegMask)
					isDefined |= operand.Clobbers(register);
				if (!operand.IsReg || !operand.Reg.IsPhysical || !mRegisterInfo.Overlap(operand.Reg, register))
					continue;
				if (operand.IsUse)
					return false;
				isDefined = true;
			}
			if (isDefined)
				return true;
			current = current.NextBundle;
		}
		return false;
	}

	void AddPhysicalRef(MCRegister register)
	{
		for (let alias in mRegisterInfo.Aliases(register))
			mPhysicalRefs.Add(alias);
	}

	/// Collects physical registers. Returns whether there are any. definesUse says whether the instruction changes one that it reads.
	bool FindPhysicalRefs(MachineInstr inst, out bool definesUse)
	{
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsUse || !operand.Reg.IsPhysical)
				continue;
			let register = operand.Reg.Physical;
			if (!mRegisterInfo.IsCallerPreservedPhysReg(register, mFunc) && !mInstrInfo.IsIgnorableUse(operand) &&
				!(mRegInfo.mReservedFrozen && mRegInfo.IsConstantPhysReg(register)))
				AddPhysicalRef(register);
		}
		definesUse = false;
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsReg || !inst[i].IsDef || !inst[i].Reg.IsPhysical)
				continue;
			let register = inst[i].Reg.Physical;
			definesUse |= mPhysicalRefs.Contains(register);
			if (!inst[i].IsDead && !IsDeadBehind(register, inst))
				mPhysicalDefs.Add((i, register));
		}
		// Between the two instructions nothing may define them either.
		for (let def in mPhysicalDefs)
			AddPhysicalRef(def.mRegister);
		return !mPhysicalRefs.IsEmpty;
	}

	/// Whether nothing between two instructions changes the physical registers. The first one can be in the only predecessor.
	bool DefsReach(MachineInstr first, MachineInstr inst, ref bool isCrossBlock)
	{
		let block = inst.mParent;
		if (first.mParent != block)
		{
			if (block.SinglePredecessor != first.mParent)
				return false;
			for (let def in mPhysicalDefs)
			{
				// The register allocator could use the register at the start of the block, and reserved ones have a meaning.
				if (mRegInfo.IsAllocatable(def.mRegister) || mRegInfo.IsReserved(def.mRegister))
					return false;
			}
		}
		var current = first.NextBundle;
		var left = mInstrInfo.MachineCSELookAheadLimit;
		while (left > 0)
		{
			while ((current != null) && (current != inst) && current.IsDebugInstr)
				current = current.NextBundle;
			if (current == null)
			{
				isCrossBlock = true;
				current = block.mFirst;
				continue;
			}
			if (current == inst)
				return true;
			for (let operand in ref current.mOperands)
			{
				if (operand.IsRegMask || (operand.IsReg && operand.IsDef && !operand.Reg.IsVirtual && mPhysicalRefs.Contains((.)operand.Reg.mID)))
					return false;
			}
			left--;
			current = current.NextBundle;
		}
		return false;
	}

	/// Whether one register with a longer life is better than computing the value again.
	bool IsProfitable(Register known, Register register, MachineBasicBlock knownBlock, MachineInstr inst)
	{
		// If all uses of the register use the known one as well, that does not live longer.
		if (known.IsVirtual && register.IsVirtual)
		{
			let users = scope HashSet<MachineInstr>();
			int count = 0;
			for (let user in mRegInfo.UseInstructionsNoDebug(known))
			{
				users.Add(user);
				if (++count > cMaxUses)
					break;
			}
			bool livesLonger = count > cMaxUses;
			if (!livesLonger)
			{
				for (let user in mRegInfo.UseInstructionsNoDebug(register))
				{
					if (!users.Contains(user))
					{
						livesLonger = true;
						break;
					}
				}
			}
			if (!livesLonger)
				return true;
		}
		// Cheap instructions are only worth it nearby.
		let block = inst.mParent;
		if (mInstrInfo.IsAsCheapAsAMove(inst) && (knownBlock != block) && !knownBlock.IsSuccessor(block))
			return false;
		// Without virtual registers as sources the instruction can be rematerialized. For copies only that is better.
		bool usesVirtual = false;
		for (let operand in ref inst.mOperands)
			usesVirtual |= operand.IsReg && operand.IsUse && operand.Reg.IsVirtual;
		if (!usesVirtual)
		{
			bool hasOtherUse = false;
			for (let user in mRegInfo.UseInstructionsNoDebug(register))
			{
				if (!user.IsCopyLike)
				{
					hasOtherUse = true;
					break;
				}
			}
			if (!hasOtherUse)
				return false;
		}
		// Values for PHIs are likely to be needed in a register of their own.
		bool hasPHI = false;
		for (let user in mRegInfo.UseInstructionsNoDebug(known))
		{
			hasPHI |= user.IsPHI;
			if (user.mParent == block)
				return true;
		}
		return !hasPHI;
	}

	/// Uses the results of a known instruction in place of another one, which goes away. Returns false if that is not possible or not worth it.
	bool Replace(MachineInstr inst, MachineInstr known, bool isCrossBlock)
	{
		let pairs = scope List<(Register mOld, Register mNew)>();
		let implicitDefs = scope List<Register>();
		let liveDefs = scope List<int>();
		var numDefs = inst.NumExplicitDefs + inst.mDesc.mImplicitDefs.Length;
		for (int i = 0; (numDefs > 0) && (i < inst.NumOperands); i++)
		{
			if (!inst[i].IsReg || !inst[i].IsDef)
				continue;
			numDefs--;
			let old = inst[i].Reg;
			let replacement = known[i].Reg;
			// Implicit definitions that are read now must not be dead in the instruction that stays.
			if (inst[i].IsImplicit && !inst[i].IsDead)
			{
				if (known[i].IsDead)
					liveDefs.Add(i);
				if (old == replacement)
					implicitDefs.Add(old);
			}
			if (old == replacement)
				continue;
			Runtime.Assert(old.IsVirtual && replacement.IsVirtual, "Do not CSE physical register defs!");
			if (!IsProfitable(replacement, old, known.mParent, inst) || !mRegInfo.ConstrainAttributes(replacement, old))
				return false;
			pairs.Add((old, replacement));
		}
		for (let (old, replacement) in pairs)
		{
			mRegInfo.GetUniqueDef(replacement).ClearRegisterDeads(replacement);
			mRegInfo.ReplaceRegister(old, replacement);
			mRegInfo.ClearKillFlags(replacement);
		}
		for (let i in liveDefs)
			known[i].IsDead = false;
		for (let def in mPhysicalDefs)
		{
			if (!inst[def.mIndex].IsDead)
				known[def.mIndex].IsDead = false;
		}
		// The registers now live from one to the other.
		if (known.mParent == inst.mParent)
		{
			for (var current = known; current != inst; current = current.NextBundle)
			{
				for (let register in implicitDefs)
				{
					let use = current.FindUse(register, mRegisterInfo, true);
					if (use >= 0)
						current[use].IsKill = false;
				}
			}
		}
		else
		{
			for (let register in implicitDefs)
				mRegInfo.ClearKillFlags(register);
		}
		if (isCrossBlock)
		{
			for (int i = mPhysicalDefs.Count - 1; i >= 0; i--)
			{
				if (!inst.mParent.IsLiveIn(mPhysicalDefs[i].mRegister))
					inst.mParent.AddLiveIn(mPhysicalDefs[i].mRegister);
			}
		}
		inst.Erase();
		return true;
	}

	// Partial redundancy

	/// Copies instructions that two branches have in common to a common dominator. RemoveRedundant then removes both.
	void HoistPartiallyRedundant()
	{
		let seen = scope Dictionary<MachineInstrExpression, MachineBasicBlock>();
		let work = scope List<MachineDomTreeNode>();
		work.Add(mDominators.mRootNode);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			work.AddRange(node.mChildren);
			let block = node.mBlock;
			for (let inst in block.Instructions)
			{
				if (!CanHoist(inst))
					continue;
				if (!seen.TryAdd(.(inst), ?, let place))
					Hoist(inst, block, ref *place);
				else
					*place = block;
			}
		}
	}

	bool CanHoist(MachineInstr inst)
	{
		if (!IsCandidate(inst) || inst.IsNotDuplicable || inst.MayLoad || mInstrInfo.IsAsCheapAsAMove(inst) || (inst.NumExplicitDefs != 1) ||
			!inst.mDesc.mImplicitDefs.IsEmpty)
			return false;
		mPhysicalRefs.Clear();
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || operand.Reg.IsVirtual)
				continue;
			if (operand.IsDef)
				return false;
			// Also counts the register 0, as upstream does.
			mPhysicalRefs.Add((.)operand.Reg.mID);
		}
		return true;
	}

	/// other is the block with an instruction that computes the same, and becomes the block of the copy.
	void Hoist(MachineInstr inst, MachineBasicBlock block, ref MachineBasicBlock other)
	{
		let dominator = mDominators.FindNearestCommonDominator(block, other);
		if (!dominator.IsLegalToHoistInto || !IsProfitableToHoistInto(dominator, block, other) || (dominator == other))
			return;
		// Only if one can come behind the other, computing it once saves time.
		if ((block.mSource == null) || (other.mSource == null) ||
			!(IsPotentiallyReachable(other.mSource, block.mSource) || IsPotentiallyReachable(block.mSource, other.mSource)))
			return;
		if (inst.IsConvergent && (dominator != block))
			return;
		let place = dominator.FirstTerminator;
		if (!mPhysicalRefs.IsEmpty)
		{
			mPhysicalDefs.Clear();
			bool isCrossBlock = false;
			if ((place == null) || !DefsReach(place, inst, ref isCrossBlock))
				return;
		}
		let register = inst[0].Reg;
		let hoisted = mRegInfo.Clone(register);
		if (!IsProfitable(hoisted, register, dominator, inst))
			return;
		let copy = mInstrInfo.Duplicate(dominator, place, inst);
		copy.mDebugLoc = null;
		copy[0].Reg = hoisted;
		other = dominator;
	}

	bool IsProfitableToHoistInto(MachineBasicBlock target, MachineBasicBlock a, MachineBasicBlock b) =>
		mFunc.mSource.HasMinSize || (mFrequencies[target] <= mFrequencies[a] + mFrequencies[b]);

	/// Whether there may be a path between two blocks. Only a limited number of blocks is looked at.
	static bool IsPotentiallyReachable(BasicBlock from, BasicBlock to)
	{
		const int cMaxBlocks = 32;
		let work = scope List<BasicBlock>();
		let visited = scope HashSet<BasicBlock>();
		work.Add(from);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (!visited.Add(block))
				continue;
			if ((block == to) || (visited.Count == cMaxBlocks))
				return true;
			block.GetSuccessors(work);
		}
		return false;
	}
}
