// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/AsmParser/{X86Operand,X86AsmParserCommon}.h
using System;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// A parsed operand of an instruction of x86-64 in either syntax. The first one is the mnemonic.
struct X86Operand
{
	public enum Kind : uint8
	{
		case Token, Register, DXRegister, Immediate, Memory;
	}

	/// The operand classes of TableGen that are neither tokens nor registers of one kind.
	public enum Predicate : uint8
	{
		case AVX512RC, ImmSExti64i8, ImmSExti16i8, ImmSExti32i8, ImmSExti64i32, Imm, ImmUnsignedi4, ImmUnsignedi6, ImmUnsignedi8;
		case VK16Pair, VK1Pair, VK2Pair, VK4Pair, VK8Pair, GR16orGR32orGR64, GR32orGR64;
		case AbsMem8, AbsMemMode16, DstIdx16, DstIdx32, DstIdx64, DstIdx8, MemConstOffs64;
		case MemOffs16_16, MemOffs16_32, MemOffs16_8, MemOffs32_16, MemOffs32_32, MemOffs32_64, MemOffs32_8;
		case MemOffs64_16, MemOffs64_32, MemOffs64_64, MemOffs64_8, SrcIdx16, SrcIdx32, SrcIdx64, SrcIdx8, AbsMem;
		case Mem128, Mem16, Mem256, Mem32, Mem32_RC128, Mem32_RC128X, Mem32_RC256, Mem32_RC256X, Mem32_RC512;
		case Mem512, Mem512_GR16, Mem512_GR32, Mem512_GR64, Mem64, Mem64_RC128, Mem64_RC128X, Mem64_RC256, Mem64_RC256X, Mem64_RC512;
		case Mem80, Mem8, SibMem, Mem;
	}

	public Kind mKind;
	public char8* mLocation;
	public StringView mToken;
	/// The register, or the base register of memory.
	public MCRegister mRegister;
	public MCRegister mIndexReg;
	public MCRegister mSegReg;
	public int32 mScale = 1;
	/// Size of memory in bits, 0 if it is not known.
	public int32 mSize;
	/// The size of addresses where the operand is, which decides about the instructions for absolute addresses.
	public int32 mModeSize = 64;
	/// The immediate, or the displacement of memory.
	public MCExpr mExpr;
	/// Whether an address without registers can be the target of a direct jump.
	public bool mMayBeBranchTarget = true;

	this(Kind kind, char8* location)
	{
		mKind = kind;
		mLocation = location;
		mToken = default;
		mRegister = 0;
		mIndexReg = 0;
		mSegReg = 0;
		mSize = 0;
		mExpr = null;
	}

	public static X86Operand CreateToken(StringView token, char8* location) => .(.Token, location) { mToken = token };
	public static X86Operand CreateReg(MCRegister register, char8* location) => .(.Register, location) { mRegister = register };
	public static X86Operand CreateDXReg(char8* location) => .(.DXRegister, location);
	public static X86Operand CreateImm(MCExpr value, char8* location) => .(.Immediate, location) { mExpr = value };
	public static X86Operand CreateMem(MCRegister segReg, MCExpr displacement, MCRegister baseReg, MCRegister indexReg, int scale, char8* location) =>
		.(.Memory, location) { mSegReg = segReg, mExpr = displacement, mRegister = baseReg, mIndexReg = indexReg, mScale = (.)scale };

	public bool IsReg => mKind == .Register;
	public bool IsMem => mKind == .Memory;

	static bool IsIn(MCRegister register, int regClass) => X86MCTargetDesc.RegisterInfo.GetRegClass(regClass).Contains(register);

	public bool IsVectorReg => IsReg && (IsIn(mRegister, X86RegClass.VR64) || IsIn(mRegister, X86RegClass.VR128X) ||
		IsIn(mRegister, X86RegClass.VR256X) || IsIn(mRegister, X86RegClass.VR512));

	/// Whether the operand is memory of that many bits, as far as is known.
	public bool IsMemOfSize(int size) => IsMem && ((mSize == 0) || (mSize == size));

	bool IsAbsMem => IsMem && (mSegReg == 0) && (mRegister == 0) && (mIndexReg == 0) && (mScale == 1) && mMayBeBranchTarget;
	bool IsMemOffs(int size, int modeSize) => (mModeSize == modeSize) && IsMemOfSize(size) && (mRegister == 0) && (mIndexReg == 0) && (mScale == 1);

	bool HasZeroDisplacement
	{
		get
		{
			let constant = mExpr as MCConstantExpr;
			return (constant != null) && (constant.mValue == 0);
		}
	}

	bool IsSrcIdx(int size) => IsMemOfSize(size) && (mIndexReg == 0) && (mScale == 1) &&
		((mRegister == X86.RSI) || (mRegister == X86.ESI) || (mRegister == X86.SI)) && HasZeroDisplacement;
	bool IsDstIdx(int size) => IsMemOfSize(size) && (mIndexReg == 0) && (mScale == 1) && ((mSegReg == 0) || (mSegReg == X86.ES)) &&
		((mRegister == X86.RDI) || (mRegister == X86.EDI) || (mRegister == X86.DI)) && HasZeroDisplacement;

	/// Whether memory has registers of that class, apart from the instruction pointer and the placeholder for no index.
	bool HasAddressRegsIn(int regClass, MCRegister instructionPointer, MCRegister noIndex) =>
		((mRegister == 0) || IsIn(mRegister, regClass) || (mRegister == instructionPointer)) &&
		((mIndexReg == 0) || IsIn(mIndexReg, regClass) || (mIndexReg == noIndex));

	/// Whether the operand is an immediate that can be sign extended from fromBits to toBits.
	bool IsImmSExt(int toBits, int fromBits)
	{
		if (mKind != .Immediate)
			return false;
		// Relaxation takes care of values that are not known.
		let constant = mExpr as MCConstantExpr;
		if (constant == null)
			return true;
		let value = constant.mValue;
		if (MathExtras.IsIntN(fromBits, value))
			return true;
		return (toBits < 64) && MathExtras.IsUIntN(toBits, (.)value) && MathExtras.IsIntN(fromBits, (value << (64 - toBits)) >> (64 - toBits));
	}

	bool IsConstantUnsigned(int bits)
	{
		let constant = (mKind == .Immediate) ? (mExpr as MCConstantExpr) : null;
		return (constant != null) && MathExtras.IsUIntN(bits, (.)constant.mValue);
	}

	public bool Is(Predicate predicate)
	{
		mixin InRange(MCRegister first, MCRegister last)
		{
			(mIndexReg >= first) && (mIndexReg <= last)
		}

		switch (predicate)
		{
		case .AVX512RC, .Imm: return mKind == .Immediate;
		case .ImmSExti64i8: return IsImmSExt(64, 8);
		case .ImmSExti16i8: return IsImmSExt(16, 8);
		case .ImmSExti32i8: return IsImmSExt(32, 8);
		case .ImmSExti64i32: return IsImmSExt(64, 32);
		case .ImmUnsignedi4: return IsConstantUnsigned(4);
		case .ImmUnsignedi6: return IsConstantUnsigned(6);
		case .ImmUnsignedi8:
			if (mKind != .Immediate)
				return false;
			let constant = mExpr as MCConstantExpr;
			return (constant == null) || MathExtras.IsUIntN(8, (.)constant.mValue) || MathExtras.IsIntN(8, constant.mValue);
		case .VK16Pair, .VK1Pair, .VK2Pair, .VK4Pair, .VK8Pair: return IsReg && IsIn(mRegister, X86RegClass.VK1);
		case .GR16orGR32orGR64:
			return IsReg && (IsIn(mRegister, X86RegClass.GR16) || IsIn(mRegister, X86RegClass.GR32) || IsIn(mRegister, X86RegClass.GR64));
		case .GR32orGR64: return IsReg && (IsIn(mRegister, X86RegClass.GR32) || IsIn(mRegister, X86RegClass.GR64));
		case .AbsMem: return IsAbsMem;
		case .AbsMem8:
			if (!IsAbsMem || !IsMemOfSize(8))
				return false;
			let constant = mExpr as MCConstantExpr;
			return (constant == null) || MathExtras.IsIntN(8, constant.mValue);
		case .DstIdx8: return IsDstIdx(8);
		case .DstIdx16: return IsDstIdx(16);
		case .DstIdx32: return IsDstIdx(32);
		case .DstIdx64: return IsDstIdx(64);
		case .SrcIdx8: return IsSrcIdx(8);
		case .SrcIdx16: return IsSrcIdx(16);
		case .SrcIdx32: return IsSrcIdx(32);
		case .SrcIdx64: return IsSrcIdx(64);
		case .AbsMemMode16: return IsAbsMem && (mModeSize == 16);
		case .MemOffs16_8: return IsMemOffs(8, 16);
		case .MemOffs16_16: return IsMemOffs(16, 16);
		case .MemOffs16_32: return IsMemOffs(32, 16);
		case .MemOffs32_8: return IsMemOffs(8, 32);
		case .MemOffs32_16: return IsMemOffs(16, 32);
		case .MemOffs32_32: return IsMemOffs(32, 32);
		case .MemOffs32_64: return IsMemOffs(64, 32);
		case .MemConstOffs64:
			let constant = mExpr as MCConstantExpr;
			return IsMem && IsMemOffs(mSize, 64) && (constant != null) && !MathExtras.IsIntN(32, constant.mValue);
		case .MemOffs64_8: return IsMemOffs(8, 64);
		case .MemOffs64_16: return IsMemOffs(16, 64);
		case .MemOffs64_32: return IsMemOffs(32, 64);
		case .MemOffs64_64: return IsMemOffs(64, 64);
		case .Mem8: return IsMemOfSize(8);
		case .Mem16: return IsMemOfSize(16);
		case .Mem32: return IsMemOfSize(32);
		case .Mem64: return IsMemOfSize(64);
		case .Mem80: return IsMemOfSize(80);
		case .Mem128: return IsMemOfSize(128);
		case .Mem256: return IsMemOfSize(256);
		case .Mem512: return IsMemOfSize(512);
		case .Mem32_RC128: return IsMemOfSize(32) && InRange!(X86.XMM0, X86.XMM15);
		case .Mem64_RC128: return IsMemOfSize(64) && InRange!(X86.XMM0, X86.XMM15);
		case .Mem32_RC256: return IsMemOfSize(32) && InRange!(X86.YMM0, X86.YMM15);
		case .Mem64_RC256: return IsMemOfSize(64) && InRange!(X86.YMM0, X86.YMM15);
		case .Mem32_RC128X: return IsMemOfSize(32) && X86.IsXMMReg(mIndexReg);
		case .Mem64_RC128X: return IsMemOfSize(64) && X86.IsXMMReg(mIndexReg);
		case .Mem32_RC256X: return IsMemOfSize(32) && X86.IsYMMReg(mIndexReg);
		case .Mem64_RC256X: return IsMemOfSize(64) && X86.IsYMMReg(mIndexReg);
		case .Mem32_RC512: return IsMemOfSize(32) && X86.IsZMMReg(mIndexReg);
		case .Mem64_RC512: return IsMemOfSize(64) && X86.IsZMMReg(mIndexReg);
		case .Mem512_GR16: return IsMemOfSize(512) && ((mRegister == 0) || IsIn(mRegister, X86RegClass.GR16));
		case .Mem512_GR32: return IsMemOfSize(512) && HasAddressRegsIn(X86RegClass.GR32, X86.EIP, X86.EIZ);
		case .Mem512_GR64: return IsMemOfSize(512) && HasAddressRegsIn(X86RegClass.GR64, X86.RIP, X86.RIZ);
		case .SibMem: return IsMem && (mRegister != X86.RIP) && (mRegister != X86.EIP);
		case .Mem: return IsMem;
		}
	}

	void AddExpr(MCInst inst)
	{
		if (let constant = mExpr as MCConstantExpr)
			inst.AddImm(constant.mValue);
		else
			inst.AddExpr(mExpr);
	}

	/// The part with size bits, up to 64, of the register that a general purpose register of any size belongs to. For 8 bits it is the low part.
	public static MCRegister GetSubSuperRegister(MCRegister register, int size)
	{
		let registerInfo = X86MCTargetDesc.RegisterInfo;
		let gr64 = registerInfo.GetRegClass(X86RegClass.GR64);
		var whole = register;
		if (!gr64.Contains(whole))
		{
			for (let superReg in registerInfo.GetSuperRegs(register))
			{
				if (gr64.Contains(superReg))
					whole = superReg;
			}
		}
		switch (size)
		{
		case 8: return registerInfo.GetSubReg(whole, X86.sub_8bit);
		case 16: return registerInfo.GetSubReg(whole, X86.sub_16bit);
		case 32: return registerInfo.GetSubReg(whole, X86.sub_32bit);
		case 64: return whole;
		default: Runtime.FatalError(scope $"no general purpose register has {size} bits");
		}
	}

	/// Adds the operand to inst as the method of the operand class with this name does.
	public void AddTo(MCInst inst, StringView method)
	{
		switch (method)
		{
		case "Reg": inst.AddReg(mRegister);
		case "addImmOperands", "addAVX512RCOperands", "addAbsMemOperands": AddExpr(inst);
		case "addMemOperands":
			inst.AddReg(mRegister).AddImm(mScale).AddReg(mIndexReg);
			AddExpr(inst);
			inst.AddReg(mSegReg);
		case "addMemOffsOperands":
			AddExpr(inst);
			inst.AddReg(mSegReg);
		case "addSrcIdxOperands": inst.AddReg(mRegister).AddReg(mSegReg);
		case "addDstIdxOperands": inst.AddReg(mRegister);
		case "addGR32orGR64Operands": inst.AddReg(GetSubSuperRegister(mRegister, 32));
		case "addGR16orGR32orGR64Operands": inst.AddReg(GetSubSuperRegister(mRegister, 16));
		case "addMaskPairOperands": inst.AddReg((.)(X86.K0_K1 + (mRegister - X86.K0) / 2));
		default: Runtime.FatalError(scope $"operand method {method} is not supported");
		}
	}
}
