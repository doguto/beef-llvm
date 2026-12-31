// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PeepholeOptimizer.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Small improvements of instructions with those before them in the block: copies that read an earlier register, comparisons whose flags are
/// already there, immediates and loads as operands. Upstream's hooks for selects and conditional branches do nothing for X86.
class PeepholeOptimizer
{
	/// A register, or a part of it.
	struct RegisterPart : IHashable
	{
		public Register mRegister;
		public int mSubIndex;

		public this(Register register, int subIndex)
		{
			mRegister = register;
			mSubIndex = subIndex;
		}
		public this(MachineOperand operand) : this(operand.Reg, operand.SubReg) {}

		public static bool operator==(Self a, Self b) => (a.mRegister == b.mRegister) && (a.mSubIndex == b.mSubIndex);
		public int GetHashCode() => mRegister.GetHashCode() * 31 + mSubIndex;
	}

	/// Where the instruction that defines a value takes it from.
	struct Source
	{
		public MachineInstr mInst;
		/// More than one for PHIs, 0 if that is not known.
		public int mCount;
		public RegisterPart mFirst;

		public RegisterPart this[int index] => (index == 0) ? mFirst : .(mInst[index * 2 + 1]);
	}
	typealias SourceMap = Dictionary<RegisterPart, Source>;

	const int cMaxPHIs = 10;
	const int cMaxRecurrence = 3;

	MachineFunction mFunc;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineRegisterInfo mRegInfo;

	// Of one block

	/// The first copies of registers.
	Dictionary<RegisterPart, MachineInstr> mCopies = new .() ~ delete _;
	/// Instructions up to the current one.
	HashSet<MachineInstr> mSeen = new .() ~ delete _;
	Dictionary<Register, MachineInstr> mConstants = new .() ~ delete _;
	/// Copies of registers that the allocator does not touch, such as flags, to virtual ones.
	Dictionary<Register, MachineInstr> mReservedCopies = new .() ~ delete _;
	/// Results of loads that the only user could do itself.
	HashSet<Register> mFoldableLoads = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || CodeGenTuning.sDisablePeephole)
			return;
		let pass = scope Self();
		pass.mFunc = func;
		pass.mInstrInfo = func.mInstrInfo;
		pass.mRegisterInfo = func.mRegisterInfo;
		pass.mRegInfo = func.mRegInfo;
		let loops = manager.Loops;
		for (let block in func.Blocks)
			pass.ProcessBlock(block, loops.IsLoopHeader(block));
	}

	void ProcessBlock(MachineBasicBlock block, bool isLoopHeader)
	{
		mCopies.Clear();
		mSeen.Clear();
		mConstants.Clear();
		mReservedCopies.Clear();
		mFoldableLoads.Clear();
		MachineInstr next;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.NextBundle;
			mSeen.Add(inst);
			if (inst.IsDebugInstr || inst.IsPosition)
				continue;
			if (isLoopHeader && inst.IsPHI && OptimizeRecurrence(inst))
				continue;
			if (!inst.IsCopy)
				ForgetReservedCopies(inst);
			if (inst.IsImplicitDef || inst.IsKill)
				continue;
			if (inst.IsInlineAsm || inst.HasUnmodeledSideEffects)
				mReservedCopies.Clear();
			if ((inst.IsBitcast && ReplaceBitcast(inst)) || (inst.IsCompare && OptimizeCompare(inst)))
				continue;
			if (IsCoalescable(inst) && OptimizeCoalescableCopy(inst))
				continue;
			if (inst.IsCopy && (IsRedundantCopy(inst) || IsRedundantReservedCopy(inst)))
			{
				inst.Erase();
				continue;
			}
			if (!NoteConstant(inst))
			{
				UseExtendedValue(inst, block);
				// There can be copies behind it now.
				next = inst.NextBundle;
				if (!mConstants.IsEmpty && FoldImmediate(inst))
					continue;
			}
			if (!NoteLoad(inst) && !mFoldableLoads.IsEmpty)
				inst = FoldLoads(inst);
			if (inst.IsLoadFoldBarrier)
				mFoldableLoads.Clear();
		}
	}

	// Following values

	static bool IsCoalescable(MachineInstr inst) => inst.IsCopy || inst.IsRegSequence || inst.IsInsertSubreg || inst.IsExtractSubreg;

	/// Where a definition takes the part of its value from.
	Source GetSource(MachineOperand* defOperand, int subIndex)
	{
		let def = defOperand.mParent;
		Source From(RegisterPart part) => .() { mInst = def, mCount = 1, mFirst = part };
		/// A part of a part, if all registers of the class have it.
		Source FromPartOf(MachineOperand operand, int part)
		{
			let composed = mRegisterInfo.ComposeSubRegIndices(operand.SubReg, part);
			if (operand.Reg.IsVirtual)
			{
				let regClass = mRegInfo.GetClass(operand.Reg);
				if (mRegisterInfo.GetSubClassWithSubReg(regClass, composed) != regClass)
					return default;
			}
			else if (mRegisterInfo.GetSubReg(operand.Reg.Physical, composed) == 0)
				return default;
			return From(.(operand.Reg, composed));
		}

		if (def.IsCopy)
		{
			if (def[1].IsUndef)
				return default;
			return (subIndex == 0) ? From(.(def[1])) : FromPartOf(def[1], subIndex);
		}
		if (def.IsBitcast)
			return GetBitcastSource(def, defOperand);
		if (def.IsRegSequence)
		{
			for (int i = 1; i < def.NumOperands; i += 2)
			{
				if (!def[i].IsUndef && (def[i + 1].Imm == subIndex))
					return From(.(def[i]));
			}
			// Maybe it is in a larger part.
			let lanes = mRegisterInfo.GetLaneMask(subIndex);
			for (int i = 1; i < def.NumOperands; i += 2)
			{
				let part = (int)def[i + 1].Imm;
				if (def[i].IsUndef || ((lanes & ~mRegisterInfo.GetLaneMask(part)) != 0))
					continue;
				let inner = mRegisterInfo.ReverseComposeSubRegIndices(part, subIndex);
				if (inner != 0)
					return FromPartOf(def[i], inner);
			}
			return default;
		}
		if (def.IsInsertSubreg)
		{
			if (def[2].IsUndef)
				return default;
			let inserted = (int)def[3].Imm;
			if (inserted == subIndex)
				return From(.(def[2]));
			// Another part comes from the base.
			if ((def[1].SubReg != 0) || (mRegInfo.GetClass(def[0].Reg) != mRegInfo.GetClass(def[1].Reg)) ||
				((mRegisterInfo.GetLaneMask(subIndex) & mRegisterInfo.GetLaneMask(inserted)) != 0))
				return default;
			return From(.(def[1].Reg, subIndex));
		}
		if (def.IsExtractSubreg)
			return ((subIndex != 0) || def[1].IsUndef || (def[1].SubReg != 0)) ? default : From(.(def[1].Reg, (int)def[2].Imm));
		if (def.IsSubregToReg)
			return ((subIndex != def[3].Imm) || (def[2].SubReg != 0)) ? default : From(.(def[2].Reg, subIndex));
		if (def.IsPHI)
		{
			for (int i = 1; i < def.NumOperands; i += 2)
			{
				if (def[i].IsUndef)
					return default;
			}
			return .() { mInst = def, mCount = def.NumOperands / 2, mFirst = .(def[1]) };
		}
		return default;
	}

	Source GetBitcastSource(MachineInstr def, MachineOperand* defOperand)
	{
		if (def.MayRaiseFPException || def.HasUnmodeledSideEffects || (def.mDesc.mNumDefs != 1))
			return default;
		// It must have only one source.
		int source = -1;
		for (int i = def.IndexOf(defOperand) + 1; i < def.NumOperands; i++)
		{
			if (!def[i].IsReg || !def[i].Reg.IsValid || (def[i].IsImplicit && def[i].IsDead))
				continue;
			if (source >= 0)
				return default;
			source = i;
		}
		if ((source < 0) || def[source].IsUndef)
			return default;
		// SUBREG_TO_REG says that the instruction clears the other bits.
		for (let user in mRegInfo.UseInstructionsNoDebug(defOperand.Reg))
		{
			if (user.IsSubregToReg)
				return default;
		}
		return .() { mInst = def, mCount = 1, mFirst = .(def[source]) };
	}

	/// Looks for a value further up from where it can be copied without leaving the kind of registers. The way goes into the map.
	bool FindSource(TargetRegisterClass regClass, int subIndex, RegisterPart start, SourceMap map)
	{
		var current = start;
		let work = scope List<RegisterPart>();
		work.Add(start);
		int phis = 0;
		while (!work.IsEmpty)
		{
			current = work.PopBack();
			if (current.mRegister.IsPhysical)
				return false;
			while (true)
			{
				let def = mRegInfo.Defs(current.mRegister).First;
				let source = (def == null) ? Source() : GetSource(def, current.mSubIndex);
				if (source.mCount == 0)
					return false;
				if (!map.TryAdd(current, source))
				{
					// Was here already. That is a cycle for PHIs.
					if (source.mCount > 1)
						return false;
					break;
				}
				if (source.mCount > 1)
				{
					if (++phis >= cMaxPHIs)
						return false;
					for (int i < source.mCount)
						work.Add(source[i]);
					break;
				}
				current = source.mFirst;
				if (current.mRegister.IsPhysical)
					return false;
				if (mRegisterInfo.FindCommonRegClass(regClass, subIndex, mRegInfo.GetClass(current.mRegister), current.mSubIndex) == null)
					continue;
				// PHIs cannot have parts as operands.
				if ((phis > 0) && (current.mSubIndex != 0))
					continue;
				break;
			}
		}
		return current.mRegister != start.mRegister;
	}

	/// The end of the way in the map. Makes new PHIs for those on the way, or returns no register if there are any and that is not wanted.
	RegisterPart GetNewSource(RegisterPart start, SourceMap map, bool makePHIs)
	{
		var current = start;
		while (true)
		{
			if (!map.TryGetValue(current, let source))
				return current;
			if (source.mCount == 1)
			{
				current = source.mFirst;
				continue;
			}
			if (!makePHIs)
				return .(.None, 0);
			let parts = scope List<RegisterPart>();
			for (int i < source.mCount)
				parts.Add(GetNewSource(source[i], map, true));
			let result = mRegInfo.CreateVirtual(mRegInfo.GetClass(parts[0].mRegister));
			let phi = mFunc.Build(source.mInst.mParent, source.mInst, TargetOpcode.PHI, source.mInst.mDebugLoc).Def(result);
			for (let part in parts)
			{
				phi.Reg(part.mRegister, .None, part.mSubIndex).Block(source.mInst[@part.Index * 2 + 2].Block);
				mRegInfo.ClearKillFlags(part.mRegister);
			}
			return .(result, 0);
		}
	}

	// Copies

	/// Lets a copy read a register further up, so that those in between may become dead.
	bool OptimizeCoalescableCopy(MachineInstr inst)
	{
		if (inst[0].Reg.IsPhysical)
			return false;
		bool changed = false;
		let destClass = mRegInfo.GetClass(inst[0].Reg);
		int first = 1, end = 2;
		if (inst.IsInsertSubreg)
		{
			if (inst[0].SubReg != 0)
				return false;
			first = 2;
			end = 3;
		}
		else if (inst.IsRegSequence)
			end = inst.NumOperands;
		for (int i = first; i < end; i += 2)
		{
			int destIndex = inst[0].SubReg;
			var source = RegisterPart(inst[i]);
			if (inst.IsExtractSubreg)
			{
				if (source.mSubIndex != 0)
					return false;
				source.mSubIndex = (int)inst[2].Imm;
			}
			else if (!inst.IsCopy)
				destIndex = (int)inst[i + 1].Imm;
			let map = scope SourceMap();
			if (!FindSource(destClass, destIndex, source, map))
				continue;
			let found = GetNewSource(source, map, false);
			if (!found.mRegister.IsValid)
				continue;
			if (found.mSubIndex != 0)
			{
				let regClass = mRegisterInfo.GetSubClassWithSubReg(mRegInfo.GetClass(found.mRegister), found.mSubIndex);
				if (mRegInfo.ConstrainClass(found.mRegister, regClass) == null)
					continue;
			}
			changed = true;
			inst[i].Reg = found.mRegister;
			if (!inst.IsExtractSubreg)
				inst[i].SubReg = found.mSubIndex;
			else if (found.mSubIndex != 0)
				inst[2].Imm = found.mSubIndex;
			else
			{
				inst.RemoveOperand(2);
				inst.mDesc = mInstrInfo.Get(TargetOpcode.COPY);
			}
			mRegInfo.ClearKillFlags(found.mRegister);
		}
		return changed;
	}

	/// Replaces a move between different kinds of registers if a copy of the value is further up.
	bool ReplaceBitcast(MachineInstr inst)
	{
		let map = scope SourceMap();
		let defs = scope List<RegisterPart>();
		for (int i < inst.mDesc.mNumDefs)
		{
			if (inst[i].IsDead)
				continue;
			let def = RegisterPart(inst[i]);
			if (def.mRegister.IsPhysical || !FindSource(mRegInfo.GetClass(def.mRegister), def.mSubIndex, def, map))
				return false;
			defs.Add(def);
		}
		for (let def in defs)
		{
			let source = GetNewSource(def, map, true);
			let result = mRegInfo.CreateVirtual(mRegInfo.GetClass(def.mRegister));
			if (source.mSubIndex != 0)
			{
				let regClass = mRegisterInfo.GetSubClassWithSubReg(mRegInfo.GetClass(source.mRegister), source.mSubIndex);
				let constrained = mRegInfo.ConstrainClass(source.mRegister, regClass);
				Runtime.Assert(constrained != null, "the register that replaces another one lacks the part");
			}
			let copy = mFunc.Build(inst.mParent, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(result).Reg(source.mRegister, .None, source.mSubIndex);
			if (def.mSubIndex != 0)
			{
				copy[0].SubReg = def.mSubIndex;
				copy[0].IsUndef = true;
			}
			mRegInfo.ReplaceRegister(def.mRegister, result);
			mRegInfo.ClearKillFlags(result);
			mRegInfo.ClearKillFlags(source.mRegister);
			mSeen.Add(copy);
		}
		inst.Erase();
		return true;
	}

	/// Whether an earlier copy of the same register is used now instead.
	bool IsRedundantCopy(MachineInstr inst)
	{
		let source = inst[1].Reg, dest = inst[0].Reg;
		if ((!source.IsVirtual && !mRegInfo.IsConstantPhysReg(source.Physical)) || !dest.IsVirtual)
			return false;
		if (mCopies.TryAdd(.(inst[1]), ?, let known))
		{
			*known = inst;
			return false;
		}
		let previous = (*known)[0].Reg;
		if (mRegInfo.GetClass(dest) != mRegInfo.GetClass(previous))
			return false;
		mRegInfo.ReplaceRegister(dest, previous);
		mRegInfo.ClearKillFlags(previous);
		return true;
	}

	/// To be called before a copy disappears or becomes something else.
	void ForgetCopy(MachineInstr inst)
	{
		if (inst.IsCopy && mCopies.TryGetValue(.(inst[1]), let known) && (known == inst))
			mCopies.Remove(RegisterPart(inst[1]));
	}

	bool IsUnallocatable(Register register) => register.IsPhysical && !mRegInfo.IsAllocatable(register.Physical);

	/// Whether a copy restores a register that still has the value.
	bool IsRedundantReservedCopy(MachineInstr inst)
	{
		let source = inst[1].Reg, dest = inst[0].Reg;
		if (IsUnallocatable(source) && dest.IsVirtual)
		{
			mReservedCopies.TryAdd(source, inst);
			return false;
		}
		if (!source.IsVirtual || !IsUnallocatable(dest))
			return false;
		if (!mReservedCopies.TryGetValue(dest, let copy))
			return false;
		if (copy[0].Reg == source)
			return true;
		mReservedCopies.Remove(dest);
		return false;
	}

	void ForgetReservedCopies(MachineInstr inst)
	{
		if (mReservedCopies.IsEmpty)
			return;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef)
				mReservedCopies.Remove(operand.Reg);
			else if (operand.IsRegMask)
			{
				let clobbered = scope List<Register>();
				for (let register in mReservedCopies.Keys)
				{
					if (operand.Clobbers(register.Physical))
						clobbered.Add(register);
				}
				for (let register in clobbered)
					mReservedCopies.Remove(register);
			}
		}
	}

	// Others

	/// Exchanges operands in a cycle through a PHI so that the same register can hold all values.
	bool OptimizeRecurrence(MachineInstr phi)
	{
		bool IsPHISource(Register register)
		{
			for (int i = 1; i < phi.NumOperands; i += 2)
			{
				if (phi[i].Reg == register)
					return true;
			}
			return false;
		}
		// Operands that have to change places.
		let changes = scope List<(MachineInstr inst, int first, int second)>();
		var register = phi[0].Reg;
		for (int length = 0; !IsPHISource(register); length++)
		{
			if (!mRegInfo.HasOneUseNoDebug(register) || (length >= cMaxRecurrence))
				return false;
			let user = mRegInfo.UseInstructionsNoDebug(register).First;
			var use = user.FindUse(register, null, false);
			if ((user.mDesc.mNumDefs != 1) || !user[0].IsReg || !user[0].Reg.IsVirtual)
				return false;
			var tied = user.GetTiedUse(0);
			if (tied < 0)
				return false;
			if (use != tied)
			{
				int other = TargetInstrInfo.cAnyOperand;
				if (!mInstrInfo.FindCommutedOperands(user, ref use, ref other) || (other != tied))
					return false;
				changes.Add((user, use, other));
			}
			register = user[0].Reg;
		}
		for (let change in changes)
			mInstrInfo.Commute(change.inst, false, change.first, change.second);
		return !changes.IsEmpty;
	}

	bool OptimizeCompare(MachineInstr inst) =>
		mInstrInfo.AnalyzeCompare(inst, let left, let right, let mask, let value) && !left.IsPhysical && !right.IsPhysical &&
		mInstrInfo.OptimizeCompare(inst, left, right, mask, value, mRegInfo);

	/// Lets users of a value that is also extended read the part of the extended one, so that the original may die.
	void UseExtendedValue(MachineInstr inst, MachineBasicBlock block)
	{
		if (!mInstrInfo.IsCoalescableExtInstr(inst, let source, let dest, let subIndex) || dest.IsPhysical || source.IsPhysical ||
			mRegInfo.HasOneUseNoDebug(source))
			return;
		let destClass = mRegisterInfo.GetSubClassWithSubReg(mRegInfo.GetClass(dest), subIndex);
		if (destClass == null)
			return;
		// The source can be wider than what is extended.
		let usesPart = mRegisterInfo.GetSubClassWithSubReg(mRegInfo.GetClass(source), subIndex) != null;
		// Only where the extended value is live anyway.
		let reached = scope HashSet<MachineBasicBlock>();
		let blocksWithPHIs = scope HashSet<MachineBasicBlock>();
		for (let user in mRegInfo.UseInstructionsNoDebug(dest))
		{
			reached.Add(user.mParent);
			if (user.IsPHI)
				blocksWithPHIs.Add(user.mParent);
		}
		let uses = scope List<MachineOperand*>();
		for (let use in mRegInfo.UsesNoDebug(source))
		{
			let user = use.mParent;
			// SUBREG_TO_REG also says something about the other bits.
			if ((user == inst) || user.IsPHI || (usesPart && (use.SubReg != subIndex)) || user.IsSubregToReg)
				continue;
			if (user.mParent == block)
			{
				if (!mSeen.Contains(user))
					uses.Add(use);
			}
			else if (reached.Contains(user.mParent))
				uses.Add(use);
			else
				break;
		}
		bool changed = false;
		for (let use in uses)
		{
			let user = use.mParent;
			// The value could be live from the definition to the end of the block for the PHI only.
			if (blocksWithPHIs.Contains(user.mParent))
				continue;
			if (!changed)
			{
				mRegInfo.ClearKillFlags(dest);
				mRegInfo.ConstrainClass(dest, destClass);
				changed = true;
			}
			let result = mRegInfo.CreateVirtual(mRegInfo.GetClass(usesPart ? user[0].Reg : source));
			mFunc.Build(user.mParent, user, TargetOpcode.COPY, user.mDebugLoc).Def(result).Reg(dest, .None, subIndex);
			if (usesPart)
				use.SubReg = 0;
			use.Reg = result;
		}
	}

	bool NoteConstant(MachineInstr inst)
	{
		if ((inst.mDesc.mNumDefs != 1) || !inst[0].IsReg || !inst[0].Reg.IsVirtual ||
			(!inst.IsMoveImmediate && !mInstrInfo.GetConstantInRegister(inst, inst[0].Reg, ?)))
			return false;
		mConstants.TryAdd(inst[0].Reg, inst);
		return true;
	}

	/// Uses constants as immediates. Returns true if the instruction is gone.
	bool FoldImmediate(MachineInstr inst)
	{
		for (int i < inst.mDesc.NumOperands)
		{
			if (!inst[i].IsReg || inst[i].IsDef || !inst[i].Reg.IsVirtual)
				continue;
			if (!mConstants.TryGetValue(inst[i].Reg, let def))
				continue;
			let register = inst[i].Reg;
			let source = RegisterPart(inst[i]);
			let wasCopy = inst.IsCopy;
			if (!mInstrInfo.FoldImmediate(inst, def, register, mRegInfo))
				continue;
			if (wasCopy && mCopies.TryGetValue(source, let copy) && (copy == inst))
				mCopies.Remove(source);
			// It may have become the same move.
			let dest = inst[0].Reg;
			if ((mRegInfo.GetVirtualDef(register) != null) && inst.IsIdenticalTo(def, .IgnoreVirtualDefs) && dest.IsVirtual &&
				(mRegInfo.GetClass(dest) == mRegInfo.GetClass(register)))
			{
				mRegInfo.ReplaceRegister(dest, register);
				inst.Erase();
				return true;
			}
			return false;
		}
		return false;
	}

	bool NoteLoad(MachineInstr inst)
	{
		if (!inst.CanFoldAsLoad || !inst.MayLoad || (inst.mDesc.mNumDefs != 1))
			return false;
		let register = inst[0].Reg;
		if (!register.IsVirtual || (inst[0].SubReg != 0) || !mRegInfo.HasOneUserNoDebug(register))
			return false;
		mFoldableLoads.Add(register);
		return true;
	}

	/// Makes loads part of the instruction that uses their results, and returns what is there then.
	MachineInstr FoldLoads(MachineInstr original)
	{
		var inst = original;
		for (int i = inst.mDesc.mNumDefs; i < inst.NumOperands; i++)
		{
			if (!inst[i].IsReg || !mFoldableLoads.Contains(inst[i].Reg))
				continue;
			let register = inst[i].Reg;
			let load = mRegInfo.GetVirtualDef(register);
			let folded = FoldLoad(inst, load, register);
			if (folded == null)
				continue;
			mSeen.Remove(inst);
			mSeen.Remove(load);
			mSeen.Add(folded);
			if (inst.ShouldUpdateAdditionalCallInfo)
				mFunc.MoveCallSite(inst, folded);
			ForgetCopy(inst);
			inst.Erase();
			load.Erase();
			mRegInfo.MarkUsesInDebugValueAsUndef(register);
			mFoldableLoads.Remove(register);
			inst = folded;
		}
		return inst;
	}

	MachineInstr FoldLoad(MachineInstr inst, MachineInstr load, Register register)
	{
		bool sawStore = false;
		if (!load.IsSafeToMove(ref sawStore))
			return null;
		let operands = scope List<int>();
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsReg || (inst[i].Reg != register))
				continue;
			if ((inst[i].SubReg != 0) || inst[i].IsDef)
				return null;
			operands.Add(i);
		}
		return mInstrInfo.FoldMemoryOperand(inst, operands, load);
	}
}
