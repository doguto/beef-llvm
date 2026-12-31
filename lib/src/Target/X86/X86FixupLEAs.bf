// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FixupLEAs.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Replaces address computations by additions where these are shorter or faster. On old Atom processors, which compute addresses in an earlier stage, it does
/// the opposite for what other addresses are made of.
class X86FixupLEAs
{
	const int cDest = 0;
	const int cBase = 1 + X86.AddrBaseReg;
	const int cScale = 1 + X86.AddrScaleAmt;
	const int cIndex = 1 + X86.AddrIndexReg;
	const int cOffset = 1 + X86.AddrDisp;
	const int cSegment = 1 + X86.AddrSegmentReg;
	/// How far instructions are searched for one that would make a difference.
	const int cMaxDistance = 5;

	readonly MachineFunction mFunc;
	readonly X86InstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	TargetSchedModel mModel ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = (.)func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mModel = new .(func.mSubtarget);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let pass = scope X86FixupLEAs(func);
		for (let block in func.Blocks)
		{
			let usesIncDec = !features.SlowIncDec || block.ShouldOptimizeForSize(manager.ProfileFrequencies);
			for (var inst = block.mFirst; inst != null; inst = inst.NextBundle)
			{
				if (!IsLEA(inst.Opcode))
					continue;
				var replacement = pass.ReplaceTwoAddress(inst, usesIncDec, features.UseLeaForSP);
				if (replacement == null)
				{
					if (features.SlowLEA)
						replacement = pass.ReplaceSlow(inst);
					else if (features.Slow3OpsLEA)
						replacement = pass.ReplaceThreeOperands(inst, usesIncDec);
				}
				if (replacement != null)
					inst = replacement;
			}
			if (!features.LeaUsesAG)
				continue;
			for (var inst = block.mFirst; inst != null; inst = inst.NextBundle)
				pass.VisitAddress(inst);
		}
	}

	static bool IsLEA(int opcode) => (opcode == X86.LEA32r) || (opcode == X86.LEA64r) || (opcode == X86.LEA64_32r);
	static int GetAddRegister(int opcode) => (opcode == X86.LEA64r) ? X86.ADD64rr : X86.ADD32rr;
	static int GetAddImmediate(int opcode) => (opcode == X86.LEA64r) ? X86.ADD64ri32 : X86.ADD32ri;
	static int GetIncDec(int opcode, bool isInc) => (opcode == X86.LEA64r) ? (isInc ? X86.INC64r : X86.DEC64r) : isInc ? X86.INC32r : X86.DEC32r;

	MachineInstr Build(MachineInstr before, int opcode) => mFunc.Build(before.mParent, before, opcode, before.mDebugLoc);

	/// Puts another instruction for the result in place of one. Returns the new one.
	MachineInstr Finish(MachineInstr old, MachineInstr replacement)
	{
		if ((old.mDebugInstrNum != 0) && old[0].IsReg && old[0].IsDef)
			mFunc.mDebugSubstitutions.Add(.() { mSourceInst = old.mDebugInstrNum, mDestInst = mFunc.GetDebugInstrNum(replacement) });
		old.Erase();
		return replacement;
	}

	/// The part of an address register that a 32-bit result is made of.
	Register GetNarrow(MachineInstr lea, int operand)
	{
		let register = lea[operand].Reg;
		return ((lea.Opcode == X86.LEA64_32r) && register.IsValid) ? mRegisterInfo.GetSubReg(register.Physical, X86.sub_32bit) : register;
	}

	// Additions with two operands

	/// Uses additions if the destination is one of the operands. Returns the last instruction in place of this one, or null.
	MachineInstr ReplaceTwoAddress(MachineInstr inst, bool usesIncDec, bool usesLEAForStack)
	{
		if (inst[cSegment].Reg.IsValid || !inst[cOffset].IsImm || (inst[cScale].Imm > 1) ||
			(inst.mParent.ComputeRegisterLiveness(mRegisterInfo, X86.EFLAGS, inst) != .Dead))
			return null;
		let dest = inst[cDest].Reg;
		if (usesLEAForStack && ((dest == X86.ESP) || (dest == X86.RSP)))
			return null;
		var baseReg = GetNarrow(inst, cBase), index = GetNarrow(inst, cIndex);
		let offset = inst[cOffset].Imm;
		let isWide = inst.Opcode == X86.LEA64_32r;
		if (baseReg.IsValid && index.IsValid && (offset == 0))
			return ((dest == baseReg) || (dest == index)) ? Finish(inst, AddRegisters(inst, dest, baseReg, index)) : ReplaceWithUser(inst);
		if ((dest != baseReg) || index.IsValid)
			return null;
		MachineInstr result;
		if (usesIncDec && ((offset == 1) || (offset == -1)))
			result = Build(inst, GetIncDec(inst.Opcode, offset == 1)).Def(dest).Use(baseReg);
		else
			result = Build(inst, GetAddImmediate(inst.Opcode)).Def(dest).Use(baseReg).Imm(offset);
		if (isWide)
			result.ImplicitUse(inst[cBase].Reg);
		return Finish(inst, result);
	}

	/// The destination is one of the registers.
	MachineInstr AddRegisters(MachineInstr lea, Register dest, Register baseReg, Register index)
	{
		let result = Build(lea, GetAddRegister(lea.Opcode)).Def(dest).Use(dest).Use((dest == baseReg) ? index : baseReg);
		if (lea.Opcode == X86.LEA64_32r)
			result.ImplicitUse(lea[cBase].Reg).ImplicitUse(lea[cIndex].Reg);
		return result;
	}

	/// The only use of a sum if that is a near addition or subtraction, or null.
	MachineInstr FindUser(MachineInstr lea)
	{
		let dest = lea[cDest].Reg;
		int distance = 1;
		for (var inst = lea.NextBundle; inst != null; inst = inst.NextBundle)
		{
			if (inst.IsCall || inst.IsInlineAsm || (distance++ > cMaxDistance))
				return null;
			for (int i < inst.NumOperands)
			{
				let operand = ref inst[i];
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				if (operand.Reg != dest)
				{
					if (mRegisterInfo.Overlap(dest.Physical, operand.Reg.Physical))
						return null;
					continue;
				}
				if (operand.IsDef || !operand.IsKill)
					return null;
				let is64Bit = lea.Opcode == X86.LEA64r;
				if ((inst.Opcode != (is64Bit ? X86.ADD64rr : X86.ADD32rr)) && (inst.Opcode != (is64Bit ? X86.SUB64rr : X86.SUB32rr)))
					return null;
				// The sum must be the second operand, unless the instruction doubles it.
				if ((inst[3 - i].Reg != inst[0].Reg) || !inst.RegisterDefIsDead(X86.EFLAGS, mRegisterInfo))
					return null;
				return inst;
			}
		}
		return null;
	}

	/// Changes d = b + i; a += d into a += b; a += i, which takes two instructions as well but no address computation. Returns the first one, or null.
	MachineInstr ReplaceWithUser(MachineInstr lea)
	{
		let user = FindUser(lea);
		if (user == null)
			return null;
		let dest = user[0].Reg;
		bool isAddressChanged = false, isDestUsed = false;
		MachineOperand* killedBase = null, killedIndex = null;
		bool Overlaps(Register register, Register other) => other.IsValid && mRegisterInfo.Overlap(register.Physical, other.Physical);
		for (var inst = lea.NextBundle; inst != user; inst = inst.NextBundle)
		{
			for (var operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg;
				isDestUsed |= Overlaps(register, dest);
				let isBase = Overlaps(register, lea[cBase].Reg), isIndex = Overlaps(register, lea[cIndex].Reg);
				if (operand.IsDef)
					isAddressChanged |= isBase || isIndex;
				else if (operand.IsKill)
				{
					if (isBase)
						killedBase = &operand;
					if (isIndex)
						killedIndex = &operand;
				}
			}
		}
		var position = user;
		if (isAddressChanged)
		{
			if (isDestUsed)
				return null;
			position = lea;
			killedBase = killedIndex = null;
		}
		var baseReg = GetNarrow(lea, cBase), index = GetNarrow(lea, cIndex);
		if (dest == index)
		{
			if (baseReg == index)
				return null;
			Swap!(baseReg, index);
			Swap!(killedBase, killedIndex);
		}
		if (baseReg == index)
			killedBase = null;
		MachineInstr Add(Register register, bool isKilled)
		{
			let result = mFunc.Build(position.mParent, position, user.Opcode, user.mDebugLoc).Def(dest).Use(dest, .Kill).Use(register, isKilled ? .Kill : .None);
			result.AddRegisterDead(X86.EFLAGS, mRegisterInfo);
			return result;
		}
		let first = Add(baseReg, killedBase != null);
		let second = Add(index, killedIndex != null);
		if (killedBase != null)
			killedBase.IsKill = false;
		if (killedIndex != null)
			killedIndex.IsKill = false;
		lea.Erase();
		Finish(user, second);
		return first;
	}

	// Slow address computations

	/// The processor computes every address slowly.
	MachineInstr ReplaceSlow(MachineInstr inst)
	{
		if (inst[cSegment].Reg.IsValid || !inst[cOffset].IsImm ||
			(inst.mParent.ComputeRegisterLiveness(mRegisterInfo, X86.EFLAGS, inst, 4) != .Dead))
			return null;
		let dest = inst[cDest].Reg, baseReg = inst[cBase].Reg, index = inst[cIndex].Reg;
		if (((dest != baseReg) && (dest != index)) || (inst[cScale].Imm > 1))
			return null;
		MachineInstr result = null;
		if (baseReg.IsValid && index.IsValid)
			result = Build(inst, GetAddRegister(inst.Opcode)).Def(dest).Use(dest).Add(inst[(baseReg == dest) ? cIndex : cBase]);
		if (inst[cOffset].Imm != 0)
			result = Build(inst, GetAddImmediate(inst.Opcode)).Def(dest).Add(inst[(baseReg == dest) ? cBase : cIndex]).Imm(inst[cOffset].Imm);
		return (result != null) ? Finish(inst, result) : null;
	}

	/// These registers need an offset in the encoding when they are the base.
	static bool IsInefficient(Register register) => (register == X86.EBP) || (register == X86.RBP) || (register == X86.R13D) || (register == X86.R13);

	static bool HasOffset(MachineInstr lea) => (lea[cOffset].IsImm && (lea[cOffset].Imm != 0)) || lea[cOffset].IsGlobal || lea[cOffset].IsBlockAddress;

	/// The processor computes addresses with three parts slowly.
	MachineInstr ReplaceThreeOperands(MachineInstr inst, bool usesIncDec)
	{
		if ((!X86InstrInfo.IsThreeOperandsLEA(inst) && !(inst[cBase].IsReg && IsInefficient(inst[cBase].Reg) && inst[cIndex].Reg.IsValid)) ||
			(inst.mParent.ComputeRegisterLiveness(mRegisterInfo, X86.EFLAGS, inst, 4) != .Dead) || inst[cSegment].Reg.IsValid)
			return null;
		let dest = inst[cDest].Reg, baseReg = GetNarrow(inst, cBase), index = GetNarrow(inst, cIndex);
		let isUnscaled = inst[cScale].Imm == 1;
		let isInefficientBase = IsInefficient(baseReg);
		// That would take an instruction more.
		if (isInefficientBase && (dest == baseReg) && !isUnscaled)
			return null;
		let isDestUsed = (dest == baseReg) || (dest == index);
		let hasOffset = HasOffset(inst);
		MachineInstr result = null;
		if (isUnscaled && (baseReg == index) && (hasOffset || (isInefficientBase && !isDestUsed)))
		{
			// lea offset(%x,%x) becomes lea offset(,%x,2).
			return Finish(inst, Build(inst, inst.Opcode).Add(inst[cDest]).Use(.None).Imm(2).Add(inst[cIndex]).Add(inst[cOffset]).Add(inst[cSegment]));
		}
		if (isUnscaled && isDestUsed)
			result = AddRegisters(inst, dest, baseReg, index);
		else if (!isInefficientBase || (!IsInefficient(index) && isUnscaled))
		{
			result = Build(inst, inst.Opcode).Add(inst[cDest]).Add(inst[isInefficientBase ? cIndex : cBase]).Add(inst[cScale])
				.Add(inst[isInefficientBase ? cBase : cIndex]).Imm(0).Add(inst[cSegment]);
		}
		if (result != null)
		{
			if (hasOffset)
			{
				let offset = inst[cOffset];
				if (usesIncDec && offset.IsImm && ((offset.Imm == 1) || (offset.Imm == -1)))
					result = Build(inst, GetIncDec(inst.Opcode, offset.Imm == 1)).Def(dest).Use(dest);
				else
					result = Build(inst, GetAddImmediate(inst.Opcode)).Def(dest).Use(dest).Add(offset);
			}
			return Finish(inst, result);
		}

		// The base is inefficient and not the destination.
		if (inst.Opcode == X86.LEA64_32r)
			return null;
		if (isUnscaled && !hasOffset)
		{
			mInstrInfo.CopyPhysReg(inst.mParent, inst, inst.mDebugLoc, dest.Physical, baseReg.Physical, inst[cBase].IsKill && (baseReg != index), false, false);
			return Finish(inst, Build(inst, GetAddRegister(inst.Opcode)).Def(dest).Use(dest).Add(inst[cIndex]));
		}
		Build(inst, inst.Opcode).Add(inst[cDest]).Use(.None).Add(inst[cScale]).Add(inst[cIndex]).Add(inst[cOffset]).Add(inst[cSegment]);
		return Finish(inst, Build(inst, GetAddRegister(inst.Opcode)).Def(dest).Use(dest).Add(inst[cBase]));
	}

	// Address computations for addresses

	void VisitAddress(MachineInstr inst)
	{
		var address = X86II.GetMemoryOperandNo(inst.mDesc.mTSFlags);
		if (address < 0)
			return;
		address += X86II.GetOperandBias(inst.mDesc);
		for (let part in int[?](X86.AddrBaseReg, X86.AddrIndexReg))
		{
			let operand = inst[address + part];
			if (!operand.IsReg || (operand.Reg == X86.ESP))
				continue;
			let def = FindRecentDef(inst, operand.Reg);
			let replacement = (def != null) ? ConvertToLEA(def) : null;
			if (replacement == null)
				continue;
			// What it is made of should come from there as well.
			VisitAddress(Finish(def, replacement));
		}
	}

	/// The instruction that has written the register only a few cycles before, going around if the block is a loop, or null.
	MachineInstr FindRecentDef(MachineInstr start, Register register)
	{
		let block = start.mParent;
		MachineInstr GetPrevious(MachineInstr inst) => (inst.PrevBundle != null) ? inst.PrevBundle : block.IsSuccessor(block) ? block.LastBundle : null;
		int distance = 1;
		for (var inst = GetPrevious(start); (inst != null) && (inst != start); inst = GetPrevious(inst))
		{
			if (inst.IsCall || inst.IsInlineAsm || (distance > cMaxDistance))
				return null;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsReg && operand.IsDef && (operand.Reg == register))
					return inst;
			}
			distance += mModel.GetLatency(inst);
		}
		return null;
	}

	/// Returns null if that is not possible.
	MachineInstr ConvertToLEA(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.MOV32rr, X86.MOV64rr:
			return Build(inst, (inst.Opcode == X86.MOV32rr) ? X86.LEA32r : X86.LEA64r).Add(inst[0]).Add(inst[1]).Imm(1).Use(.None).Imm(0).Use(.None);
		case X86.ADD64ri32, X86.ADD64ri32_DB, X86.ADD32ri, X86.ADD32ri_DB:
			if (!inst[2].IsImm)
				return null;
		case X86.SHL64ri, X86.SHL32ri, X86.INC64r, X86.INC32r, X86.DEC64r, X86.DEC32r, X86.ADD64rr, X86.ADD64rr_DB, X86.ADD32rr, X86.ADD32rr_DB:
		default: return null;
		}
		return inst.IsConvertibleTo3Addr ? mInstrInfo.ConvertToThreeAddress(inst, null) : null;
	}
}
