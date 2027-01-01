// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineRegisterInfo.h and llvm/lib/CodeGen/MachineRegisterInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A group of register classes for GlobalISel.
class RegisterBank
{
	public readonly int mID;
	public readonly String mName ~ delete _;
	readonly function bool(int bank, int regClass) mCovers;

	public this(int id, StringView name, function bool(int bank, int regClass) covers)
	{
		mID = id;
		mName = new .(name);
		mCovers = covers;
	}

	public bool Covers(TargetRegisterClass regClass) => mCovers(mID, regClass.mID);
}

/// Registers that the allocator should try first.
struct RegAllocHints
{
	/// 0 if the hints are nothing but registers. Otherwise only the target understands the first one.
	public int32 mType;
	public List<Register> mRegisters;
}

/// The registers of a function: classes of the virtual ones, who defines and uses each, and which are reserved.
class MachineRegisterInfo
{
	struct VirtualRegister
	{
		public TargetRegisterClass mClass;
		public RegisterBank mBank;
		public MachineOperand* mHead;
		/// Of the MIR text, or null.
		public String mName;
		public LLT mType;
		public RegAllocHints mHints;
		public uint8 mFlags;
	}

	public struct LiveIn
	{
		public MCRegister mPhysical;
		/// The register that the value is copied to, or none.
		public Register mVirtual;
	}

	readonly MachineFunction mFunc;
	public readonly TargetRegisterInfo mRegisterInfo;
	List<VirtualRegister> mVirtual = new .() ~ delete _;
	/// The lists of the physical registers.
	MachineOperand*[] mPhysicalHeads ~ delete _;
	Dictionary<StringView, Register> mNames = new .() ~ delete _;
	/// Registers that the allocator does not touch. Their liveness is not tracked.
	public BitVector mReserved = new .() ~ delete _;
	public bool mReservedFrozen;
	/// Registers changed by masks of calls, known after the allocation.
	public BitVector mUsedPhysRegMask = new .() ~ delete _;
	/// Physical registers that have a value when the function starts.
	public List<LiveIn> mLiveIns = new .() ~ delete _;
	/// Registers to save instead of those of the calling convention, if mHasUpdatedCSRs.
	public List<MCRegister> mUpdatedCSRs = new .() ~ delete _;
	public bool mHasUpdatedCSRs;
	public bool mTracksSubRegLiveness;
	/// Told about new registers while a pass needs to know them.
	public delegate void(Register register) mOnNewRegister;
	/// The same for copies of a register; the second argument is the original.
	public delegate void(Register register, Register original) mOnClone;

	public this(MachineFunction func)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mPhysicalHeads = new MachineOperand*[mRegisterInfo.NumRegisters];
		mReserved.Resize(mRegisterInfo.NumRegisters);
		mTracksSubRegLiveness = CodeGenTuning.sTracksSubRegLiveness;
		mUsedPhysRegMask.Resize(mRegisterInfo.NumRegisters);
	}

	public ~this()
	{
		for (let info in ref mVirtual)
		{
			delete info.mName;
			delete info.mHints.mRegisters;
		}
	}

	// Virtual registers

	public int NumVirtual => mVirtual.Count;

	Register Add(VirtualRegister info, StringView name)
	{
		let register = Register.Virtual(mVirtual.Count);
		mVirtual.Add(info);
		if (!name.IsEmpty)
			SetName(register, name);
		return register;
	}

	/// A register without class, bank or type yet.
	public Register CreateIncomplete(StringView name = default) => Add(.(), name);

	public Register CreateVirtual(TargetRegisterClass regClass, StringView name = default)
	{
		Runtime.Assert(regClass.mAllocatable, "the class of a virtual register must be allocatable");
		let register = Add(.() { mClass = regClass }, name);
		if (mOnNewRegister != null)
			mOnNewRegister(register);
		return register;
	}

	public Register CreateGeneric(LLT type, StringView name = default)
	{
		let register = Add(.() { mType = type }, name);
		if (mOnNewRegister != null)
			mOnNewRegister(register);
		return register;
	}

	/// A new register with the class and type of another one.
	public Register Clone(Register original, StringView name = default)
	{
		let info = ref mVirtual[original.VirtualIndex];
		let register = Add(.() { mClass = info.mClass, mBank = info.mBank, mType = info.mType }, name);
		if (mOnClone != null)
			mOnClone(register, original);
		else if (mOnNewRegister != null)
			mOnNewRegister(register);
		return register;
	}

	/// The class, or null for generic registers.
	public TargetRegisterClass GetClass(Register register) => mVirtual[register.VirtualIndex].mClass;
	public void SetClass(Register register, TargetRegisterClass regClass) => mVirtual[register.VirtualIndex].mClass = regClass;
	public RegisterBank GetBank(Register register) => mVirtual[register.VirtualIndex].mBank;
	public void SetBank(Register register, RegisterBank bank) => mVirtual[register.VirtualIndex].mBank = bank;
	/// Invalid unless the register is generic.
	public LLT GetType(Register register) => register.IsVirtual ? mVirtual[register.VirtualIndex].mType : default;
	/// For after the selection, which needs no types.
	public void ClearTypes()
	{
		for (var each in ref mVirtual)
			each.mType = default;
	}
	public void SetType(Register register, LLT type) => mVirtual[register.VirtualIndex].mType = type;
	public uint8 GetFlags(Register register) => mVirtual[register.VirtualIndex].mFlags;
	public void SetFlag(Register register, uint8 flag) => mVirtual[register.VirtualIndex].mFlags |= flag;
	public StringView GetName(Register register) => mVirtual[register.VirtualIndex].mName ?? default(StringView);
	public Register FindByName(StringView name) => mNames.TryGetValue(name, let register) ? register : .None;
	public void SetName(Register register, StringView name)
	{
		var info = ref mVirtual[register.VirtualIndex];
		Runtime.Assert(info.mName == null);
		info.mName = new .(name);
		mNames[info.mName] = register;
	}

	/// Forgets all virtual registers, of which none may be in use.
	public void ClearVirtual()
	{
		for (let info in ref mVirtual)
		{
			Runtime.Assert(info.mHead == null, "a virtual register is still in use");
			delete info.mName;
			delete info.mHints.mRegisters;
		}
		mVirtual.Clear();
		mNames.Clear();
		for (var liveIn in ref mLiveIns)
			liveIn.mVirtual = .None;
	}

	/// Limits a register to what both classes have. Returns null, without a change, if that is less than minCount registers.
	public TargetRegisterClass ConstrainClass(Register register, TargetRegisterClass regClass, int minCount = 0)
	{
		let old = GetClass(register);
		if (old == regClass)
			return regClass;
		let common = mRegisterInfo.GetCommonSubClass(old, regClass);
		if ((common == null) || (common == old))
			return common;
		if (common.Count < minCount)
			return null;
		SetClass(register, common);
		return common;
	}

	/// Whether the register can stand in for the other one, whose class and type it then has too.
	public bool ConstrainAttributes(Register register, Register other, int minCount = 0)
	{
		let type = GetType(register), otherType = GetType(other);
		if (type.IsValid && otherType.IsValid && (type != otherType))
			return false;
		let otherClass = GetClass(other);
		let otherBank = GetBank(other);
		if ((otherClass != null) || (otherBank != null))
		{
			if ((GetClass(register) == null) && (GetBank(register) == null))
			{
				SetClass(register, otherClass);
				SetBank(register, otherBank);
			}
			else if ((GetClass(register) != null) != (otherClass != null))
				return false;
			else if (otherClass != null)
			{
				if (ConstrainClass(register, otherClass, minCount) == null)
					return false;
			}
			else if (GetBank(register) != otherBank)
				return false;
		}
		if (otherType.IsValid)
			SetType(register, otherType);
		return true;
	}

	/// Tries to widen the class to what all instructions that have the register allow.
	public bool RecomputeClass(Register register)
	{
		let instrInfo = mFunc.mInstrInfo;
		let old = GetClass(register);
		var regClass = mRegisterInfo.GetLargestLegalSuperClass(old, mFunc);
		if (regClass == old)
			return false;
		for (let operand in Operands(register))
		{
			if (operand.IsDebug)
				continue;
			let inst = operand.mParent;
			regClass = inst.GetClassConstraintEffect(inst.IndexOf(operand), regClass, instrInfo, mRegisterInfo);
			if ((regClass == null) || (regClass == old))
				return false;
		}
		SetClass(register, regClass);
		return true;
	}

	public LaneBitmask GetMaxLaneMask(Register register) => GetClass(register).mLaneMask;
	public bool ShouldTrackSubRegLiveness(Register register) => mTracksSubRegLiveness && GetClass(register).mHasDisjunctSubRegs;

	// Hints

	/// Replaces the hints by one.
	public void SetHint(Register register, int type, Register hint)
	{
		ClearHints(register);
		var hints = ref mVirtual[register.VirtualIndex].mHints;
		hints.mType = (.)type;
		AddHint(register, hint);
	}
	public void SetSimpleHint(Register register, Register hint) => SetHint(register, 0, hint);
	public void AddHint(Register register, Register hint)
	{
		var hints = ref mVirtual[register.VirtualIndex].mHints;
		if (hints.mRegisters == null)
			hints.mRegisters = new .();
		hints.mRegisters.Add(hint);
	}
	public void ClearHints(Register register)
	{
		var hints = ref mVirtual[register.VirtualIndex].mHints;
		hints.mType = 0;
		if (hints.mRegisters != null)
			hints.mRegisters.Clear();
	}
	/// The list may be null.
	public RegAllocHints GetHints(Register register) => mVirtual[register.VirtualIndex].mHints;
	public (int type, Register hint) GetHint(Register register)
	{
		let hints = GetHints(register);
		return (hints.mType, ((hints.mRegisters == null) || hints.mRegisters.IsEmpty) ? .None : hints.mRegisters[0]);
	}
	/// The only hint if it needs no target to understand it.
	public Register GetSimpleHint(Register register)
	{
		let (type, hint) = GetHint(register);
		return (type != 0) ? .None : hint;
	}

	// The lists of operands

	ref MachineOperand* Head(Register register)
	{
		if (register.IsVirtual)
			return ref mVirtual[register.VirtualIndex].mHead;
		return ref mPhysicalHeads[register.mID];
	}

	/// The list is circular backwards and ends with null forwards. Definitions are in front.
	public void AddToUseList(MachineOperand* operand)
	{
		Runtime.Assert(!operand.IsOnUseList, "already in the list");
		var headRef = ref Head(operand.Reg);
		let head = headRef;
		if (head == null)
		{
			operand.Previous = operand;
			operand.Next = null;
			headRef = operand;
			return;
		}
		let last = head.Previous;
		head.Previous = operand;
		operand.Previous = last;
		if (operand.IsDef)
		{
			operand.Next = head;
			headRef = operand;
		}
		else
		{
			operand.Next = null;
			last.Next = operand;
		}
	}

	public void RemoveFromUseList(MachineOperand* operand)
	{
		Runtime.Assert(operand.IsOnUseList, "not in the list");
		var headRef = ref Head(operand.Reg);
		let head = headRef;
		let next = operand.Next, previous = operand.Previous;
		if (operand == head)
			headRef = next;
		else
			previous.Next = next;
		((next != null) ? next : head).Previous = previous;
		operand.Previous = null;
		operand.Next = null;
	}

	/// Moves an operand to another place in memory.
	public void MoveOperand(MachineOperand* dest, MachineOperand* source)
	{
		*dest = *source;
		if (!source.IsReg || !source.IsOnUseList)
			return;
		var head = ref Head(source.Reg);
		let previous = source.Previous, next = source.Next;
		if (source == head)
			head = dest;
		else
			previous.Next = dest;
		((next != null) ? next : head).Previous = dest;
	}

	/// Walks all operands of a register, definitions first. The current operand may be changed or removed.
	public OperandEnumerator Operands(Register register) => .(Head(register), .All);
	public OperandEnumerator Defs(Register register) => .(Head(register), .Defs);
	public OperandEnumerator Uses(Register register) => .(Head(register), .Uses);
	/// Without those of debug instructions.
	public OperandEnumerator OperandsNoDebug(Register register) => .(Head(register), .All | .NoDebug);
	public OperandEnumerator UsesNoDebug(Register register) => .(Head(register), .Uses | .NoDebug);
	/// The instructions of the operands. Upstream too returns an instruction again if its operands are not next to each other in the list.
	public InstrEnumerator Instructions(Register register) => .(Operands(register));
	public InstrEnumerator InstructionsNoDebug(Register register) => .(OperandsNoDebug(register));
	public InstrEnumerator DefInstructions(Register register) => .(Defs(register));
	public InstrEnumerator UseInstructions(Register register) => .(Uses(register));
	public InstrEnumerator UseInstructionsNoDebug(Register register) => .(UsesNoDebug(register));

	public enum OperandFilter : uint8
	{
		case Defs = 1;
		case Uses = 2;
		case NoDebug = 4;
		public const OperandFilter All = Defs | Uses;
	}

	public struct OperandEnumerator : IEnumerator<MachineOperand*>, IEnumerable<MachineOperand*>
	{
		MachineOperand* mNext;
		OperandFilter mFilter;

		public this(MachineOperand* first, OperandFilter filter)
		{
			mNext = first;
			mFilter = filter;
			Skip();
		}

		void Skip() mut
		{
			while (mNext != null)
			{
				if (mNext.IsDef)
				{
					if (mFilter.HasFlag(.Defs))
						return;
				}
				else if (!mFilter.HasFlag(.Uses))
				{
					// There are no definitions behind the first use.
					mNext = null;
					return;
				}
				else if (!mNext.IsDebug || !mFilter.HasFlag(.NoDebug))
					return;
				mNext = mNext.Next;
			}
		}

		public Self GetEnumerator() => this;
		public bool IsEmpty => mNext == null;
		public MachineOperand* First => mNext;

		public Result<MachineOperand*> GetNext() mut
		{
			if (mNext == null)
				return .Err;
			let operand = mNext;
			mNext = operand.Next;
			Skip();
			return operand;
		}

		/// Whether there is exactly one operand.
		public bool IsSingle
		{
			get
			{
				if (mNext == null)
					return false;
				var copy = this;
				copy.GetNext().IgnoreError();
				return copy.mNext == null;
			}
		}
	}

	public struct InstrEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
	{
		OperandEnumerator mOperands;

		public this(OperandEnumerator operands)
		{
			mOperands = operands;
		}

		public Self GetEnumerator() => this;
		public bool IsEmpty => mOperands.IsEmpty;
		public MachineInstr First => mOperands.IsEmpty ? null : mOperands.First.mParent;

		public Result<MachineInstr> GetNext() mut
		{
			if (mOperands.GetNext() not case .Ok(let operand))
				return .Err;
			let inst = operand.mParent;
			while (!mOperands.IsEmpty && (mOperands.First.mParent == inst))
				mOperands.GetNext().IgnoreError();
			return inst;
		}

		public bool IsSingle
		{
			get
			{
				if (IsEmpty)
					return false;
				var copy = this;
				copy.GetNext().IgnoreError();
				return copy.IsEmpty;
			}
		}
	}

	public bool IsUnused(Register register) => Head(register) == null;
	public bool IsUnusedNoDebug(Register register) => OperandsNoDebug(register).IsEmpty;
	public bool HasNoDefs(Register register) => Defs(register).IsEmpty;
	public bool HasNoUses(Register register) => Uses(register).IsEmpty;
	public bool HasNoUsesNoDebug(Register register) => UsesNoDebug(register).IsEmpty;
	public bool HasOneDef(Register register) => Defs(register).IsSingle;
	public bool HasOneUse(Register register) => Uses(register).IsSingle;
	public bool HasOneUseNoDebug(Register register) => UsesNoDebug(register).IsSingle;
	public bool HasOneUserNoDebug(Register register) => UseInstructionsNoDebug(register).IsSingle;
	public MachineOperand* GetOneDef(Register register) => HasOneDef(register) ? Defs(register).First : null;

	/// The instruction that defines a register in SSA form, or null.
	public MachineInstr GetVirtualDef(Register register) => DefInstructions(register).First;
	/// The same if only one instruction defines the register.
	public MachineInstr GetUniqueDef(Register register) => DefInstructions(register).IsSingle ? DefInstructions(register).First : null;

	/// Where a value comes from if copies do not count. Ends at the source of a copy from a physical register.
	public Register LookThroughCopies(Register register)
	{
		var result = register;
		while (result.IsVirtual)
		{
			let def = GetVirtualDef(result);
			if (!def.IsCopyLike)
				break;
			result = def[def.IsCopy ? 1 : 2].Reg;
		}
		return result;
	}

	public void ReplaceRegister(Register from, Register to)
	{
		if (from == to)
			return;
		for (let operand in Operands(from))
		{
			if (to.IsPhysical)
				operand.SubstPhysical(to.Physical, mRegisterInfo);
			else
				operand.Reg = to;
		}
	}

	public void ClearKillFlags(Register register)
	{
		for (let operand in Uses(register))
			operand.IsKill = false;
	}

	public void MarkUsesInDebugValueAsUndef(Register register)
	{
		for (let inst in UseInstructions(register))
		{
			if (inst.IsDebugValue)
				inst.SetDebugValueUndef();
		}
	}

	// Physical registers

	public void AddLiveIn(MCRegister physical, Register register = .None) => mLiveIns.Add(.() { mPhysical = physical, mVirtual = register });

	/// The virtual register that a live-in register is copied to. Makes it if there is none.
	public Register GetOrAddLiveIn(MCRegister physical, TargetRegisterClass regClass)
	{
		let known = GetLiveInVirtual(physical);
		if (known.IsValid)
			return known;
		let register = CreateVirtual(regClass);
		AddLiveIn(physical, register);
		return register;
	}

	public bool IsLiveIn(Register register)
	{
		for (let liveIn in mLiveIns)
		{
			if ((((Register)liveIn.mPhysical) == register) || (liveIn.mVirtual == register))
				return true;
		}
		return false;
	}

	public MCRegister GetLiveInPhysical(Register register)
	{
		for (let liveIn in mLiveIns)
		{
			if (liveIn.mVirtual == register)
				return liveIn.mPhysical;
		}
		return 0;
	}

	public Register GetLiveInVirtual(MCRegister physical)
	{
		for (let liveIn in mLiveIns)
		{
			if (liveIn.mPhysical == physical)
				return liveIn.mVirtual;
		}
		return .None;
	}

	/// Copies the live-in registers to their virtual ones at the start of the function and drops those that nobody uses.
	public void EmitLiveInCopies(MachineBasicBlock entry)
	{
		int kept = 0;
		for (int i < mLiveIns.Count)
		{
			let liveIn = mLiveIns[i];
			if (liveIn.mVirtual.IsValid)
			{
				if (HasNoUsesNoDebug(liveIn.mVirtual))
					continue;
				// In reverse, like upstream.
				mFunc.Build(entry, entry.mFirst, TargetOpcode.COPY).Def(liveIn.mVirtual).Use(liveIn.mPhysical);
			}
			entry.AddLiveIn(liveIn.mPhysical);
			mLiveIns[kept++] = liveIn;
		}
		mLiveIns.Count = kept;
	}

	public void FreezeReservedRegs()
	{
		// The target asks CanReserve, which needs the old ones if there are any.
		let reserved = scope BitVector(mReserved.Count);
		mRegisterInfo.GetReservedRegs(mFunc, reserved);
		mReserved.Set(reserved);
		mReservedFrozen = true;
	}

	/// Whether the register could become reserved now.
	public bool CanReserve(MCRegister register) => !mReservedFrozen || mReserved[register];
	public bool IsReserved(MCRegister register) => mReserved[register];
	public bool IsReserved(Register register) => register.IsPhysical && mReserved[register.mID];

	/// Whether each register that the unit is a root's part of is reserved.
	public bool IsReservedUnit(MCRegUnit unit)
	{
		for (let root in mRegisterInfo.GetUnitRoots(unit))
		{
			bool isReserved = IsReserved(root);
			for (let outer in mRegisterInfo.SuperRegs(root))
				isReserved |= IsReserved(outer);
			if (!isReserved)
				return false;
		}
		return true;
	}

	public bool IsAllocatable(MCRegister register) => mRegisterInfo.IsInAllocatableClass(register) && !IsReserved(register);

	/// Whether reading the register gives the same value everywhere.
	public bool IsConstantPhysReg(MCRegister register)
	{
		if (mRegisterInfo.IsConstantPhysReg(register))
			return true;
		for (let alias in mRegisterInfo.Aliases(register))
		{
			if (!HasNoDefs(alias) || IsAllocatable(alias))
				return false;
		}
		return true;
	}

	static bool IsNoReturnDef(MachineOperand* operand)
	{
		let inst = operand.mParent;
		if (!inst.IsCall || !inst.mParent.mSuccessors.IsEmpty || inst.mParent.mFunc.mSource.mAttributes.HasFn(.UWTable))
			return false;
		for (let other in ref inst.mOperands)
		{
			if (!other.IsGlobal)
				continue;
			if (let callee = other.Object as IRFunction)
				return callee.mAttributes.HasFn(.NoReturn) && callee.mAttributes.HasFn(.NoUnwind);
		}
		return false;
	}

	/// Whether anything writes the register or a part of it. Calls that do not return only count on request.
	public bool IsPhysRegModified(MCRegister register, bool skipNoReturnDef = false)
	{
		if (mUsedPhysRegMask[register])
			return true;
		for (let alias in mRegisterInfo.Aliases(register))
		{
			for (let operand in Defs(alias))
			{
				if (skipNoReturnDef || !IsNoReturnDef(operand))
					return true;
			}
		}
		return false;
	}

	public bool IsPhysRegUsed(MCRegister register, bool skipMaskTest = false)
	{
		if (!skipMaskTest && mUsedPhysRegMask[register])
			return true;
		for (let alias in mRegisterInfo.Aliases(register))
		{
			if (!IsUnusedNoDebug(alias))
				return true;
		}
		return false;
	}

	/// Adds what a mask does not preserve.
	public void AddPhysRegsUsedFromMask(uint8* mask)
	{
		for (int register < mRegisterInfo.NumRegisters)
		{
			if (MachineOperand.Clobbers(mask, (.)register))
				mUsedPhysRegMask.Add(register);
		}
	}

	public Span<MCRegister> CalleeSavedRegs => mHasUpdatedCSRs ? mUpdatedCSRs : mRegisterInfo.GetCalleeSavedRegs(mFunc);

	public void SetCalleeSavedRegs(Span<MCRegister> registers)
	{
		mUpdatedCSRs.Clear();
		mUpdatedCSRs.AddRange(registers);
		mHasUpdatedCSRs = true;
	}

	public void DisableCalleeSavedReg(MCRegister register)
	{
		if (!mHasUpdatedCSRs)
			SetCalleeSavedRegs(mRegisterInfo.GetCalleeSavedRegs(mFunc));
		for (let alias in mRegisterInfo.Aliases(register))
			mUpdatedCSRs.Remove(alias);
	}
}
