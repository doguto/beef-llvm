// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{Register,MachineOperand}.h and llvm/lib/CodeGen/MachineOperand.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Which parts of a register something is about, one bit for each part that can be told apart. The bits have a meaning only per target.
typealias LaneBitmask = uint64;

/// A physical register of the target, or a virtual one that still needs a place. 0 means none.
struct Register : IHashable
{
	const uint32 cVirtual = 1 << 31;

	public uint32 mID;

	public this(uint32 id)
	{
		mID = id;
	}

	public static Register None => .(0);
	public static Register Virtual(int index) => .(cVirtual | (uint32)index);
	public bool IsValid => mID != 0;
	public bool IsVirtual => (mID & cVirtual) != 0;
	public bool IsPhysical => (mID != 0) && !IsVirtual;
	public int VirtualIndex => (int)(mID & ~cVirtual);
	public MCRegister Physical
	{
		get
		{
			Runtime.Assert(IsPhysical, "a virtual register has no number yet");
			return (.)mID;
		}
	}
	/// The number of a physical register, 0 for none.
	public MCRegister PhysicalOrNone => IsVirtual ? 0 : (.)mID;

	public int GetHashCode() => (int)mID;
	public static bool operator==(Register a, Register b) => a.mID == b.mID;
	public static bool operator!=(Register a, Register b) => a.mID != b.mID;
	public static implicit operator Register(MCRegister register) => .(register);
}

/// What an instruction does with a register.
enum RegState : uint16
{
	case None = 0;
	case Define = 1;
	/// Not part of the encoded instruction.
	case Implicit = 2;
	/// The last use of the value; on a definition the same bit means that nobody reads the value.
	case Kill = 4;
	/// Any other register of the class would do as well.
	case Renamable = 8;
	/// The value does not matter. On a definition of a part: the other parts are not kept.
	case Undef = 16;
	/// Reads a value that the same bundle defines.
	case InternalRead = 32;
	/// Written before all sources are read.
	case EarlyClobber = 64;
	case Debug = 128;
	/// Accepted when an operand is made, stored as Kill.
	case Dead = 256;

	public const RegState ImplicitDefine = Implicit | Define;
	public const RegState ImplicitKill = Implicit | Kill;
}

/// An operand of a machine instruction. Operands of registers are linked into a list per register while their instruction is in a function.
struct MachineOperand
{
	public enum Kind : uint8
	{
		Register,
		Immediate,
		/// An immediate wider than 64 bits.
		CImmediate,
		FPImmediate,
		Block,
		FrameIndex,
		ConstantPoolIndex,
		TargetIndex,
		JumpTable,
		/// The name of a library function.
		ExternalSymbol,
		Global,
		BlockAddress,
		/// Bit set of the registers a call preserves.
		RegisterMask,
		RegisterLiveOut,
		Metadata,
		Symbol,
		CFIIndex,
		IntrinsicID,
		Predicate,
		ShuffleMask,
		DbgInstrRef,
		LaneMask,
		/// An InlineAsm of IR, only from the simple instruction selector.
		Asm
	}

	const uint16 cTargetMask = 0xFFF;
	const int cTiedShift = 12;

	Kind mKindValue;
	RegStateBits mState;
	/// The index of the part of the register or the target flags, and in the upper 4 bits the operand it is tied to, plus one.
	uint16 mTarget;
	uint32 mNumber;
	public MachineInstr mParent;
	/// For registers the neighbors in the list of the register; the first one's previous operand is the last one.
	int mA;
	int mB;

	/// RegState without the bits that are not stored.
	typealias RegStateBits = uint8;

	this(Kind kind)
	{
		this = default;
		mKindValue = kind;
	}

	static Self Make(Kind kind, int a, int b = 0, uint16 flags = 0)
	{
		Self result = .(kind);
		result.mA = a;
		result.mB = b;
		result.mTarget = flags;
		return result;
	}

	static int Address(Object object) => (int)Internal.UnsafeCastToPtr(object);

	public static Self Reg(Register register, RegState state = .None, int subReg = 0)
	{
		Self result = .(.Register);
		var bits = (uint16)state;
		if ((bits & (uint16)RegState.Dead) != 0)
			bits |= (uint16)RegState.Kill;
		result.mState = (.)bits;
		result.mNumber = register.mID;
		result.mTarget = (.)subReg;
		return result;
	}

	public static Self Use(Register register, int subReg = 0) => Reg(register, .None, subReg);
	public static Self Use(Register register, RegState state, int subReg = 0) => Reg(register, state, subReg);
	public static Self Def(Register register) => Reg(register, .Define);
	public static Self Def(Register register, RegState state, int subReg = 0) => Reg(register, state | .Define, subReg);
	public static Self Implicit(Register register, bool isDef = false) => Reg(register, isDef ? .ImplicitDefine : .Implicit);
	public static Self Imm(int64 value) => Make(.Immediate, value);
	public static Self CImm(ConstantInt value) => Make(.CImmediate, Address(value));
	public static Self FPImm(ConstantFP value) => Make(.FPImmediate, Address(value));
	public static Self Block(MachineBasicBlock block, uint16 flags = 0) => Make(.Block, Address(block), 0, flags);
	public static Self Frame(int index, int64 offset = 0) => Make(.FrameIndex, index, offset);
	public static Self ConstantPool(int index, int64 offset = 0, uint16 flags = 0) => Make(.ConstantPoolIndex, index, offset, flags);
	public static Self TargetIndex(int index, int64 offset = 0, uint16 flags = 0) => Make(.TargetIndex, index, offset, flags);
	public static Self JumpTable(int index, uint16 flags = 0) => Make(.JumpTable, index, 0, flags);
	/// The name must live as long as the function, see MachineFunction.CreateSymbolName.
	public static Self External(String name, uint16 flags = 0, int64 offset = 0) => Make(.ExternalSymbol, Address(name), offset, flags);
	public static Self Global(GlobalValue global, int64 offset = 0, uint16 flags = 0) => Make(.Global, Address(global), offset, flags);
	public static Self BlockAddress(BeefLLVM.IR.BlockAddress address, int64 offset = 0, uint16 flags = 0) =>
		Make(.BlockAddress, Address(address), offset, flags);
	public static Self RegisterMask(uint8* mask) => Make(.RegisterMask, (int)(void*)mask);
	public static Self RegisterLiveOut(uint8* mask) => Make(.RegisterLiveOut, (int)(void*)mask);
	public static Self Metadata(BeefLLVM.IR.Metadata node) => Make(.Metadata, Address(node));
	public static Self Symbol(MCSymbol symbol, uint16 flags = 0) => Make(.Symbol, Address(symbol), 0, flags);
	public static Self DbgInstrRef(int inst, int operand) => Make(.DbgInstrRef, inst, operand);
	public static Self CFI(int index) => Make(.CFIIndex, index);
	public static Self IntrinsicID(int id) => Make(.IntrinsicID, id);
	/// A CmpPredicate of IR.
	public static Self Predicate(int predicate) => Make(.Predicate, predicate);
	/// The memory of the mask must live as long as the function.
	public static Self ShuffleMask(Span<int32> mask) => Make(.ShuffleMask, (int)(void*)mask.Ptr, mask.Length);
	public static Self Lanes(LaneBitmask mask) => Make(.LaneMask, (int)mask);
	public static Self Asm(InlineAsm source) => Make(.Asm, Address(source));

	public Kind mKind => mKindValue;
	public bool IsReg => mKindValue == .Register;
	public bool IsImm => mKindValue == .Immediate;
	public bool IsCImm => mKindValue == .CImmediate;
	public bool IsFPImm => mKindValue == .FPImmediate;
	public bool IsBlock => mKindValue == .Block;
	public bool IsFrameIndex => mKindValue == .FrameIndex;
	public bool IsConstantPool => mKindValue == .ConstantPoolIndex;
	public bool IsTargetIndex => mKindValue == .TargetIndex;
	public bool IsJumpTable => mKindValue == .JumpTable;
	public bool IsGlobal => mKindValue == .Global;
	public bool IsExternalSymbol => mKindValue == .ExternalSymbol;
	public bool IsBlockAddress => mKindValue == .BlockAddress;
	public bool IsRegMask => mKindValue == .RegisterMask;
	public bool IsRegLiveOut => mKindValue == .RegisterLiveOut;
	public bool IsMetadata => mKindValue == .Metadata;
	public bool IsSymbol => mKindValue == .Symbol;
	public bool IsCFIIndex => mKindValue == .CFIIndex;
	public bool IsShuffleMask => mKindValue == .ShuffleMask;

	public bool IsUse => IsReg && !IsDef;

	bool Has(RegState bit) => (mState & (uint8)bit) != 0;
	void SetBit(RegState bit, bool value) mut
	{
		if (value)
			mState |= (uint8)bit;
		else
			mState &= (uint8)~(uint8)bit;
	}

	/// The part of RegState that is stored, with Kill for dead definitions.
	public RegState State => (.)mState;

	public bool IsDef
	{
		get => IsReg && Has(.Define);
		set mut
		{
			// Definitions are in front of uses in the list of the register.
			if (Has(.Define) == value)
				return;
			let regInfo = RegInfo;
			if (regInfo != null)
				regInfo.RemoveFromUseList(&this);
			SetBit(.Define, value);
			if (regInfo != null)
				regInfo.AddToUseList(&this);
		}
	}
	public bool IsImplicit { get => Has(.Implicit); set mut => SetBit(.Implicit, value); }
	public bool IsKill { get => Has(.Kill) && !Has(.Define); set mut => SetBit(.Kill, value); }
	public bool IsDead { get => Has(.Kill) && Has(.Define); set mut => SetBit(.Kill, value); }
	public bool IsUndef { get => Has(.Undef); set mut => SetBit(.Undef, value); }
	public bool IsRenamable { get => Has(.Renamable); set mut => SetBit(.Renamable, value); }
	public bool IsInternalRead { get => Has(.InternalRead); set mut => SetBit(.InternalRead, value); }
	public bool IsEarlyClobber { get => IsReg && Has(.EarlyClobber); set mut => SetBit(.EarlyClobber, value); }
	public bool IsDebug { get => Has(.Debug); set mut => SetBit(.Debug, value); }

	/// Whether the instruction reads the register. Writing a part of it reads the rest.
	public bool ReadsReg => !IsUndef && !IsInternalRead && (IsUse || (SubReg != 0));

	MachineRegisterInfo RegInfo => (mParent != null) ? mParent.RegInfo : null;

	public Register Reg
	{
		get => .(mNumber);
		set mut
		{
			if (mNumber == value.mID)
				return;
			IsRenamable = false;
			let regInfo = RegInfo;
			if (regInfo != null)
			{
				regInfo.RemoveFromUseList(&this);
				mNumber = value.mID;
				regInfo.AddToUseList(&this);
			}
			else
				mNumber = value.mID;
		}
	}

	/// Part of the register, 0 for all of it.
	public int SubReg
	{
		get => mTarget & cTargetMask;
		set mut => mTarget = (mTarget & ~cTargetMask) | (uint16)value;
	}
	/// For operands that are not registers, for x86 the relocation to use.
	public uint16 TargetFlags
	{
		get => IsReg ? 0 : (mTarget & cTargetMask);
		set mut => mTarget = (mTarget & ~cTargetMask) | value;
	}
	/// The number of the operand that must be the same register plus one, at most 15, see MachineInstr.FindTiedOperand. 0 if there is none.
	public int TiedTo
	{
		get => mTarget >> cTiedShift;
		set mut => mTarget = (mTarget & cTargetMask) | (uint16)(value << cTiedShift);
	}
	public bool IsTied => IsReg && (TiedTo != 0);

	public int64 Imm { get => mA; set mut => mA = value; }
	/// Of frame, constant pool, target, jump table and CFI indices.
	public int Index { get => mA; set mut => mA = value; }
	/// Of operands that stand for an address.
	public int64 Offset { get => IsReg ? 0 : mB; set mut => mB = value; }
	public Object Object => (mA == 0) ? null : Internal.UnsafeCastToObject((void*)mA);
	public MachineBasicBlock Block { get => (MachineBasicBlock)Object; set mut => mA = Address(value); }
	public GlobalValue Global => (GlobalValue)Object;
	public String SymbolName => (String)Object;
	public MCSymbol Symbol => (MCSymbol)Object;
	public BeefLLVM.IR.BlockAddress BlockAddress => (BeefLLVM.IR.BlockAddress)Object;
	public BeefLLVM.IR.Metadata Metadata { get => (BeefLLVM.IR.Metadata)Object; set mut => mA = Address(value); }
	public ConstantInt CImm => (ConstantInt)Object;
	public ConstantFP FPImm => (ConstantFP)Object;
	/// One bit for each register, 1 if it is preserved.
	public uint8* Mask { get => (uint8*)(void*)mA; set mut => mA = (int)(void*)value; }
	public LaneBitmask Lanes => (.)mA;
	public Span<int32> Shuffle => .((int32*)(void*)mA, mB);
	public (int inst, int operand) InstrRef => (mA, mB);

	/// Whether a call with this mask changes the register.
	public static bool Clobbers(uint8* mask, MCRegister register) => (mask[register >> 3] & (1 << (register & 7))) == 0;
	public bool Clobbers(MCRegister register) => Clobbers(Mask, register);

	// The list of the register

	public MachineOperand* Previous { get => (MachineOperand*)(void*)mA; set mut => mA = (int)(void*)value; }
	public MachineOperand* Next { get => (MachineOperand*)(void*)mB; set mut => mB = (int)(void*)value; }
	public bool IsOnUseList => mA != 0;

	/// Prepares a copy for its place in an instruction.
	public void Detach() mut
	{
		if (IsReg)
			mA = mB = 0;
	}

	void LeaveUseList() mut
	{
		if (IsReg && IsOnUseList)
		{
			if (let regInfo = RegInfo)
				regInfo.RemoveFromUseList(&this);
		}
	}

	/// Replaces the operand by one that is not a register, keeping only its place.
	public void ChangeTo(MachineOperand other) mut
	{
		Runtime.Assert(!IsTied || other.IsReg, "cannot change a tied operand");
		LeaveUseList();
		let parent = mParent;
		this = other;
		mParent = parent;
	}

	public void ChangeToImmediate(int64 value, uint16 flags = 0) mut
	{
		ChangeTo(.Imm(value));
		TargetFlags = flags;
	}

	/// Replaces the operand, which may be a register already, by a register. Ties stay.
	public void ChangeToRegister(Register register, RegState state) mut
	{
		let regInfo = RegInfo;
		if (IsReg && (regInfo != null))
			LeaveUseList();
		let tied = IsReg ? TiedTo : 0;
		let parent = mParent;
		this = .Reg(register, state);
		mParent = parent;
		TiedTo = tied;
		if (regInfo != null)
			regInfo.AddToUseList(&this);
	}

	/// Replaces a virtual register by a part of another one.
	public void SubstVirtual(Register register, int subIndex, TargetRegisterInfo registerInfo) mut
	{
		var index = subIndex;
		if ((index != 0) && (SubReg != 0))
			index = registerInfo.ComposeSubRegIndices(index, SubReg);
		Reg = register;
		if (index != 0)
			SubReg = index;
	}

	/// Replaces a virtual register by a physical one, of which it takes the part that the operand names.
	public void SubstPhysical(MCRegister register, TargetRegisterInfo registerInfo) mut
	{
		var register;
		if (SubReg != 0)
		{
			register = registerInfo.GetSubReg(register, SubReg);
			// The rest of the register is not read.
			SubReg = 0;
			if (IsDef)
				IsUndef = false;
		}
		Reg = register;
	}

	/// Compares what the operand is, not whether it is a last use or the like.
	public bool IsIdenticalTo(in MachineOperand other)
	{
		if ((mKindValue != other.mKindValue) || (TargetFlags != other.TargetFlags))
			return false;
		switch (mKindValue)
		{
		case .Register: return (mNumber == other.mNumber) && (IsDef == other.IsDef) && (SubReg == other.SubReg);
		case .ExternalSymbol: return (SymbolName == other.SymbolName) && (mB == other.mB);
		case .RegisterMask, .RegisterLiveOut:
			if (mA == other.mA)
				return true;
			let func = mParent?.mParent?.mFunc ?? other.mParent?.mParent?.mFunc;
			return (func != null) && (Internal.MemCmp((void*)mA, (void*)other.mA, func.mRegisterInfo.MaskSize) == 0);
		case .ShuffleMask:
			if (mB != other.mB)
				return false;
			for (int i < mB)
			{
				if (Shuffle[i] != other.Shuffle[i])
					return false;
			}
			return true;
		default: return (mA == other.mA) && (mB == other.mB);
		}
	}

	/// Equal for identical operands.
	public int IdentityHash
	{
		get
		{
			switch (mKindValue)
			{
			case .Register: return (int)mNumber ^ (SubReg << 20) ^ ((IsDef ? 1 : 0) << 30);
			case .ExternalSymbol: return SymbolName.GetHashCode() ^ mB;
			case .RegisterMask, .RegisterLiveOut, .ShuffleMask: return (int)mKindValue;
			default: return (mA >> 3) ^ (mA << 7) ^ (mB * 31) ^ ((int)mKindValue << 24) ^ TargetFlags;
			}
		}
	}
}
