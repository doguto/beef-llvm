// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineCopyPropagation.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Knows for register units which copies in the block wrote or read them.
class CopyTracker
{
	class CopyInfo
	{
		/// Whether there is an entry for the unit at all.
		public bool mIsTracked;
		/// Whether both registers of the copy still have the value.
		public bool mIsAvailable;
		/// The copy that wrote the unit.
		public MachineInstr mCopy;
		public MachineInstr mLastReader;
		/// Other instructions that read the unit.
		public List<MachineInstr> mUsers = new .() ~ delete _;
		/// The registers to which it was copied.
		public List<MCRegister> mTargets = new .() ~ delete _;

		public void Reset(MachineInstr copy)
		{
			mIsTracked = true;
			mIsAvailable = copy != null;
			mCopy = copy;
			mLastReader = null;
			mUsers.Clear();
			mTargets.Clear();
		}
	}

	readonly TargetRegisterInfo mRegisterInfo;
	/// By register unit, null for those without copies so far.
	CopyInfo[] mCopies ~ DeleteContainerAndItems!(_);
	/// Units that may be tracked.
	List<int> mUnits = new .() ~ delete _;

	public this(TargetRegisterInfo registerInfo)
	{
		mRegisterInfo = registerInfo;
		mCopies = new .[registerInfo.NumRegUnits];
	}

	public void Clear()
	{
		for (let unit in mUnits)
			mCopies[unit].mIsTracked = false;
		mUnits.Clear();
	}

	public bool IsEmpty
	{
		get
		{
			while (!mUnits.IsEmpty && !mCopies[mUnits.Back].mIsTracked)
				mUnits.PopBack();
			return mUnits.IsEmpty;
		}
	}

	CopyInfo Find(int unit) => ((mCopies[unit] != null) && mCopies[unit].mIsTracked) ? mCopies[unit] : null;
	CopyInfo FindFirst(MCRegister register) => Find(FirstUnit(register));
	int FirstUnit(MCRegister register) => mRegisterInfo.GetUnits(register)[0].mUnit;

	static MCRegister Target(MachineInstr copy) => copy[0].Reg.Physical;
	static MCRegister Source(MachineInstr copy) => copy[1].Reg.Physical;

	CopyInfo Track(int unit)
	{
		if (mCopies[unit] == null)
			mCopies[unit] = new .();
		if (!mCopies[unit].mIsTracked)
		{
			mCopies[unit].Reset(null);
			mUnits.Add(unit);
		}
		return mCopies[unit];
	}

	public void Track(MachineInstr copy)
	{
		let target = Target(copy);
		for (let unit in mRegisterInfo.GetUnits(target))
			Track(unit.mUnit).Reset(copy);
		for (let unit in mRegisterInfo.GetUnits(Source(copy)))
		{
			let info = Track(unit.mUnit);
			if (!info.mTargets.Contains(target))
				info.mTargets.Add(target);
			info.mLastReader = copy;
		}
	}

	void MarkUnavailable(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (let info = Find(unit.mUnit))
				info.mIsAvailable = false;
		}
	}

	/// Forgets the copies that write or read the register, with all their registers.
	public void Invalidate(MCRegister register)
	{
		let copies = scope List<MachineInstr>();
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			if (let info = Find(unit.mUnit))
			{
				if (info.mCopy != null)
					copies.Add(info.mCopy);
				if (info.mLastReader != null)
					copies.Add(info.mLastReader);
			}
		}
		for (let copy in copies)
		{
			for (int i < 2)
			{
				for (let unit in mRegisterInfo.GetUnits(copy[i].Reg.Physical))
				{
					if (let info = Find(unit.mUnit))
						info.mIsTracked = false;
				}
			}
		}
	}

	/// The unit gets a new value.
	public void ClobberUnit(int unit)
	{
		let info = Find(unit);
		if (info == null)
			return;
		for (let target in info.mTargets)
			MarkUnavailable(target);
		if (info.mCopy != null)
		{
			let target = Target(info.mCopy);
			MarkUnavailable(target);
			// The source is no longer copied there.
			for (let sourceUnit in mRegisterInfo.GetUnits(Source(info.mCopy)))
			{
				let source = Find(sourceUnit.mUnit);
				if ((source == null) || (source.mLastReader == null) || !source.mTargets.Remove(target))
					continue;
				if (source.mTargets.IsEmpty && (source.mCopy == null))
					source.mIsTracked = false;
			}
		}
		info.mIsTracked = false;
	}

	public void Clobber(MCRegister register)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
			ClobberUnit(unit.mUnit);
	}

	/// Remembers a reader of the source of a copy further down. False if the register is not the source of one.
	public bool AddUser(MCRegister register, MachineInstr inst)
	{
		let copy = FindCopyReading(FirstUnit(register));
		if ((copy == null) || (Source(copy) != register))
			return false;
		let users = FindFirst(register).mUsers;
		if (!users.Contains(inst))
			users.Add(inst);
		return true;
	}

	public Span<MachineInstr> GetUsers(MCRegister register) => FindFirst(register)?.mUsers ?? default(Span<MachineInstr>);

	/// The copy that wrote the unit.
	public MachineInstr FindCopy(int unit) => Find(unit)?.mCopy;
	/// The only copy that reads the unit, if its result is still there.
	public MachineInstr FindCopyReading(int unit)
	{
		let info = Find(unit);
		return ((info != null) && (info.mTargets.Count == 1)) ? FindAvailable(info.mTargets[0]) : null;
	}
	MachineInstr FindAvailable(MCRegister register)
	{
		let info = FindFirst(register);
		return ((info != null) && info.mIsAvailable) ? info.mCopy : null;
	}

	/// Whether a register mask between the instructions, the first one included, clobbers one of the registers of the copy.
	static bool IsClobbered(MachineInstr copy, MachineInstr first, MachineInstr end)
	{
		for (var inst = first; inst != end; inst = inst.mNext)
		{
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask && (operand.Clobbers(Source(copy)) || operand.Clobbers(Target(copy))))
					return true;
			}
		}
		return false;
	}

	/// A copy below the instruction that could write its result at once to where it is copied.
	public MachineInstr FindAvailableBelow(MachineInstr inst, MCRegister register)
	{
		let copy = FindCopyReading(FirstUnit(register));
		return ((copy != null) && mRegisterInfo.IsSubRegisterEq(Source(copy), register) && !IsClobbered(copy, inst.mNext, copy.mNext)) ? copy : null;
	}

	/// A copy above the instruction that wrote the register, and whose source still has the value.
	public MachineInstr FindAvailableAbove(MachineInstr inst, MCRegister register)
	{
		let copy = FindAvailable(register);
		return ((copy != null) && mRegisterInfo.IsSubRegisterEq(Target(copy), register) && !IsClobbered(copy, copy, inst)) ? copy : null;
	}
}

/// Removes copies between physical registers: those whose value is already there, those that nobody reads, and those whose source, or target, can be
/// used directly.
class MachineCopyPropagation
{
	readonly MachineFunction mFunc;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineRegisterInfo mRegInfo;
	CopyTracker mTracker ~ delete _;
	/// Copies in the block without a reader so far.
	List<MachineInstr> mMaybeDead = new .() ~ delete _;
	/// Debug instructions that use a copy.
	Dictionary<MachineInstr, List<MachineInstr>> mDebugUsers = new .() ~ DeleteDictionaryAndValues!(_);
	/// For each register mask the units that it leaves alone.
	Dictionary<int, BitVector> mPreservedUnits = new .() ~ DeleteDictionaryAndValues!(_);

	this(MachineFunction func)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
		mRegInfo = func.mRegInfo;
		mTracker = new .(mRegisterInfo);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let propagation = scope MachineCopyPropagation(func);
		for (let block in func.Blocks)
		{
			propagation.RunBackward(block);
			propagation.RunForward(block);
		}
	}

	/// Whether it copies between registers that have nothing in common.
	bool IsProperCopy(MachineInstr inst) => inst.IsCopy && !mRegisterInfo.Overlap(inst[0].Reg, inst[1].Reg);

	// Helpers for the operands

	bool HasImplicitOverlap(MachineInstr inst, MachineOperand* use)
	{
		for (int i = inst.NumExplicitDefs; i < inst.NumOperands; i++)
		{
			let operand = &inst[i];
			if ((operand != use) && operand.IsUse && operand.IsImplicit && mRegisterInfo.Overlap(use.Reg, operand.Reg))
				return true;
		}
		return false;
	}

	/// Whether the operand of the instruction may be the register.
	bool Accepts(MachineInstr inst, int index, MCRegister register) =>
		inst.GetClassConstraint(index, mInstrInfo, mRegisterInfo)?.Contains(register) ?? false;

	/// Whether the operand may read the source of the copy.
	bool CanForward(MachineInstr copy, MachineInstr user, int index)
	{
		let source = copy[1].Reg.Physical;
		if (let regClass = user.GetClassConstraint(index, mInstrInfo, mRegisterInfo))
			return regClass.Contains(source);
		if (!user.IsCopy)
			return false;
		// Copies between classes should not become more expensive.
		if (!CrossesClasses(source, user[0].Reg.Physical, let hasClass))
			return hasClass;
		return CrossesClasses(source, copy[0].Reg.Physical, ?);
	}

	/// Whether copies between the registers of some class with both of them need another class.
	bool CrossesClasses(MCRegister a, MCRegister b, out bool hasClass)
	{
		hasClass = false;
		for (int i < mRegisterInfo.NumRegClasses)
		{
			let regClass = mRegisterInfo.GetRegClass(i);
			if (!regClass.Contains(a) || !regClass.Contains(b))
				continue;
			hasClass = true;
			if (mRegisterInfo.GetCrossCopyRegClass(regClass) != regClass)
				return true;
		}
		return false;
	}

	void AddDebugUser(MachineInstr copy, MachineInstr user)
	{
		if (mDebugUsers.TryAdd(copy, ?, let users))
			*users = new .();
		if (!(*users).Contains(user))
			(*users).Add(user);
	}

	/// Erases a copy. Debug instructions that used one of its registers use the other one.
	void Erase(MachineInstr copy, MCRegister old, MCRegister replacement)
	{
		if (mDebugUsers.TryGetValue(copy, let users))
		{
			for (let user in users)
			{
				for (var operand in ref user.mOperands)
				{
					if (operand.IsReg && operand.Reg.IsValid && mRegisterInfo.Overlap(operand.Reg.Physical, old))
						operand.Reg = .(replacement);
				}
			}
		}
		copy.Erase();
	}

	void Reset()
	{
		mMaybeDead.Clear();
		for (let users in mDebugUsers.Values)
			delete users;
		mDebugUsers.Clear();
		mTracker.Clear();
	}

	// Downwards

	void MarkRead(MCRegister register, MachineInstr reader, bool isDebug = false)
	{
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			let copy = mTracker.FindCopy(unit.mUnit);
			if (copy == null)
				continue;
			if (isDebug)
				AddDebugUser(copy, reader);
			else
				mMaybeDead.Remove(copy);
		}
	}

	void MarkLiveOut(MachineBasicBlock block)
	{
		if (mMaybeDead.IsEmpty)
			return;
		for (let successor in block.mSuccessors)
		{
			for (let liveIn in successor.mLiveIns)
			{
				for (let unit in mRegisterInfo.GetUnits(liveIn.mRegister))
				{
					if ((unit.mLanes & liveIn.mLanes) == 0)
						continue;
					if (let copy = mTracker.FindCopy(unit.mUnit))
						mMaybeDead.Remove(copy);
				}
			}
		}
	}

	/// Whether a copy does the same as the earlier one, for the whole registers or for a part of them.
	bool IsRepeated(MachineInstr previous, MCRegister source, MCRegister target)
	{
		let previousSource = previous[1].Reg.Physical;
		let previousTarget = previous[0].Reg.Physical;
		if ((source == previousSource) && (target == previousTarget))
			return true;
		return mRegisterInfo.IsSubRegister(previousSource, source) &&
			(mRegisterInfo.GetSubRegIndex(previousSource, source) == mRegisterInfo.GetSubRegIndex(previousTarget, target));
	}

	/// Removes a copy if an earlier one did the same, with these registers.
	bool EraseIfRedundant(MachineInstr copy, MCRegister source, MCRegister target)
	{
		if (mRegInfo.IsReserved(source) || mRegInfo.IsReserved(target))
			return false;
		let previous = mTracker.FindAvailableAbove(copy, target);
		if ((previous == null) || previous[0].IsDead || !IsRepeated(previous, source, target))
			return false;
		for (var inst = previous; inst != copy; inst = inst.mNext)
			inst.ClearRegisterKills(copy[0].Reg, mRegisterInfo);
		if (!copy[1].IsUndef)
			previous[1].IsUndef = false;
		copy.Erase();
		return true;
	}

	/// Lets the instruction read the sources of copies.
	void ForwardUses(MachineInstr inst)
	{
		if (mTracker.IsEmpty)
			return;
		for (int i < inst.NumOperands)
		{
			var use = &inst[i];
			if (!use.IsUse || use.IsTied || use.IsUndef || use.IsImplicit || !use.Reg.IsValid || !use.IsRenamable)
				continue;
			let register = use.Reg.Physical;
			let copy = mTracker.FindAvailableAbove(inst, register);
			if (copy == null)
				continue;
			let source = copy[1].Reg.Physical;
			var forwarded = source;
			if (register != copy[0].Reg.Physical)
			{
				forwarded = mRegisterInfo.GetSubReg(source, mRegisterInfo.GetSubRegIndex(copy[0].Reg.Physical, register));
				if (forwarded == 0)
					continue;
			}
			if ((mRegInfo.IsReserved(source) && !mRegInfo.IsConstantPhysReg(source)) || !CanForward(copy, inst, i) || HasImplicitOverlap(inst, use))
				continue;
			// A copy whose source and target overlap cannot always be expanded.
			if (inst.IsCopy && inst.ModifiesRegister(.(source), mRegisterInfo) && !inst.DefinesRegister(.(source), null))
				continue;
			use.Reg = .(forwarded);
			if (!copy[1].IsRenamable)
				use.IsRenamable = false;
			use.IsUndef = copy[1].IsUndef;
			for (var other = copy; other != inst.mNext; other = other.mNext)
				other.ClearRegisterKills(.(source), mRegisterInfo);
		}
	}

	BitVector GetPreservedUnits(uint8* mask)
	{
		if (mPreservedUnits.TryAdd((int)(void*)mask, ?, let entry))
		{
			let units = *entry = new .(mRegisterInfo.NumRegUnits);
			for (int i = 1; i < mRegisterInfo.NumRegisters; i++)
			{
				if (MachineOperand.Clobbers(mask, (.)i))
					continue;
				for (let unit in mRegisterInfo.GetUnits((.)i))
					units.Add(unit.mUnit);
			}
		}
		return *entry;
	}

	/// Removes copies whose target the call clobbers.
	void ClobberMask(uint8* mask)
	{
		let preserved = GetPreservedUnits(mask);
		int kept = 0;
		for (int i < mMaybeDead.Count)
		{
			let copy = mMaybeDead[i];
			let register = copy[0].Reg.Physical;
			if (!MachineOperand.Clobbers(mask, register))
			{
				mMaybeDead[kept++] = copy;
				continue;
			}
			// A part of the register may still be known to come from the copy.
			bool isReferenced = false;
			for (let unit in mRegisterInfo.GetUnits(register))
			{
				if (!preserved[unit.mUnit])
					mTracker.ClobberUnit(unit.mUnit);
				else if (mTracker.FindCopy(unit.mUnit) == copy)
					isReferenced = true;
			}
			if (!isReferenced)
				copy.Erase();
		}
		mMaybeDead.Resize(kept);
	}

	void RunForward(MachineBasicBlock block)
	{
		let defs = scope List<MCRegister>();
		MachineInstr next = null;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.NextBundle;
			if (IsProperCopy(inst))
			{
				let target = inst[0].Reg.Physical, source = inst[1].Reg.Physical;
				if (EraseIfRedundant(inst, target, source) || EraseIfRedundant(inst, source, target))
					continue;
			}
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsEarlyClobber || !operand.Reg.IsValid)
					continue;
				if (operand.IsTied)
					MarkRead(operand.Reg.Physical, inst);
				mTracker.Clobber(operand.Reg.Physical);
			}
			ForwardUses(inst);

			let isProperCopy = IsProperCopy(inst);
			if (isProperCopy && !mRegInfo.IsReserved(inst[0].Reg.Physical))
				mMaybeDead.Add(inst);
			defs.Clear();
			uint8* mask = null;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask)
					mask = operand.Mask;
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg.Physical;
				if (operand.IsDef && !operand.IsEarlyClobber)
				{
					if (!mRegInfo.IsConstantPhysReg(register))
						defs.Add(register);
				}
				else if (operand.ReadsReg)
					MarkRead(register, inst, operand.IsDebug);
			}
			if (mask != null)
				ClobberMask(mask);
			for (let register in defs)
				mTracker.Clobber(register);
			if (isProperCopy)
				mTracker.Track(inst);
		}

		let tracksLiveness = mFunc.Has(.TracksLiveness);
		if (tracksLiveness)
			MarkLiveOut(block);
		if (tracksLiveness || block.mSuccessors.IsEmpty)
		{
			for (let copy in mMaybeDead)
				Erase(copy, copy[0].Reg.Physical, copy[1].Reg.Physical);
		}
		Reset();
	}

	// Upwards

	/// Whether all the readers of the source of the copy can read its target.
	bool CanUpdateUsers(MachineInstr copy)
	{
		let source = &copy[1];
		for (let user in mTracker.GetUsers(source.Reg.Physical))
		{
			if (HasImplicitOverlap(user, source))
				return false;
			for (int i = user.NumExplicitDefs; i < user.NumOperands; i++)
			{
				let operand = &user[i];
				if (operand.IsUse && (operand.Reg == source.Reg) &&
					(operand.IsTied || !operand.IsRenamable || !Accepts(user, i, copy[0].Reg.Physical)))
					return false;
			}
		}
		return true;
	}

	/// Lets the instruction write to where its results are copied.
	void PropagateDefs(MachineInstr inst)
	{
		if (mTracker.IsEmpty)
			return;
		for (int i < inst.NumOperands)
		{
			var def = &inst[i];
			if (!def.IsReg || !def.IsDef || def.IsTied || def.IsUndef || def.IsImplicit || !def.Reg.IsValid || !def.IsRenamable)
				continue;
			let copy = mTracker.FindAvailableBelow(inst, def.Reg.Physical);
			if ((copy == null) || (def.Reg != copy[1].Reg) || !Accepts(inst, i, copy[0].Reg.Physical) || HasImplicitOverlap(inst, def) ||
				HasOtherDef(inst, def, copy[0].Reg) || !CanUpdateUsers(copy))
				continue;
			let source = copy[1].Reg;
			def.Reg = copy[0].Reg;
			def.IsRenamable = copy[0].IsRenamable;
			for (let user in mTracker.GetUsers(source.Physical))
			{
				for (int k = user.NumExplicitDefs; k < user.NumOperands; k++)
				{
					var use = &user[k];
					if (!use.IsUse || (use.Reg != source))
						continue;
					use.Reg = copy[0].Reg;
					use.IsRenamable = copy[0].IsRenamable;
				}
			}
			if (!mMaybeDead.Contains(copy))
				mMaybeDead.Add(copy);
		}
	}

	/// Whether another result of the instruction overlaps with the register.
	bool HasOtherDef(MachineInstr inst, MachineOperand* def, Register register)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && (&operand != def) && mRegisterInfo.Overlap(register, operand.Reg))
				return true;
		}
		return false;
	}

	bool IsBackwardCopy(MachineInstr inst) => IsProperCopy(inst) && (inst.NumOperands == inst.NumExplicitOperands) && inst[0].Reg.IsValid &&
		inst[1].Reg.IsValid && !mRegInfo.IsReserved(inst[0].Reg.Physical) && !mRegInfo.IsReserved(inst[1].Reg.Physical) && inst[1].IsRenamable && inst[1].IsKill;

	void RunBackward(MachineBasicBlock block)
	{
		MachineInstr previous = null;
		for (var inst = block.LastBundle; inst != null; inst = previous)
		{
			previous = inst.PrevBundle;
			if (IsBackwardCopy(inst))
			{
				mTracker.Invalidate(inst[1].Reg.Physical);
				mTracker.Invalidate(inst[0].Reg.Physical);
				mTracker.Track(inst);
				continue;
			}
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsEarlyClobber && operand.Reg.IsValid)
					mTracker.Invalidate(operand.Reg.Physical);
			}
			PropagateDefs(inst);
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg.Physical;
				if (operand.IsDef)
					mTracker.Invalidate(register);
				if (!operand.ReadsReg)
					continue;
				if (operand.IsDebug)
				{
					for (let unit in mRegisterInfo.GetUnits(register))
					{
						if (let copy = mTracker.FindCopyReading(unit.mUnit))
							AddDebugUser(copy, inst);
					}
				}
				else if (!mTracker.AddUser(register, inst))
					mTracker.Invalidate(register);
			}
		}
		for (let copy in mMaybeDead)
			Erase(copy, copy[1].Reg.Physical, copy[0].Reg.Physical);
		Reset();
	}
}
