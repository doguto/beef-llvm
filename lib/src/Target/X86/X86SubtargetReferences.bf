// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86Subtarget.{h,cpp} and MCTargetDesc/X86BaseInfo.h (how symbols are referred to)
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

extension X86II
{
	/// Target flags of operands with symbols.
	public const uint8 MO_NO_FLAG = 0;
	public const uint8 MO_GOT_ABSOLUTE_ADDRESS = 1;
	public const uint8 MO_PIC_BASE_OFFSET = 2;
	public const uint8 MO_GOT = 3;
	public const uint8 MO_GOTOFF = 4;
	public const uint8 MO_GOTPCREL = 5;
	public const uint8 MO_GOTPCREL_NORELAX = 6;
	public const uint8 MO_PLT = 7;
	public const uint8 MO_TLSGD = 8;
	public const uint8 MO_TLSLD = 9;
	public const uint8 MO_TLSLDM = 10;
	public const uint8 MO_GOTTPOFF = 11;
	public const uint8 MO_INDNTPOFF = 12;
	public const uint8 MO_TPOFF = 13;
	public const uint8 MO_DTPOFF = 14;
	public const uint8 MO_NTPOFF = 15;
	public const uint8 MO_GOTNTPOFF = 16;
	public const uint8 MO_DLLIMPORT = 17;
	public const uint8 MO_DARWIN_NONLAZY = 18;
	public const uint8 MO_DARWIN_NONLAZY_PIC_BASE = 19;
	public const uint8 MO_TLVP = 20;
	public const uint8 MO_TLVP_PIC_BASE = 21;
	public const uint8 MO_SECREL = 22;
	public const uint8 MO_ABS8 = 23;
	public const uint8 MO_COFFSTUB = 24;

	/// Whether the operand is a place with the address of the symbol, so that a load is needed.
	public static bool IsGlobalStubReference(uint8 flag) => (flag == MO_DLLIMPORT) || (flag == MO_GOTPCREL) || (flag == MO_GOTPCREL_NORELAX) || (flag == MO_GOT) ||
		(flag == MO_DARWIN_NONLAZY) || (flag == MO_DARWIN_NONLAZY_PIC_BASE) || (flag == MO_COFFSTUB);

	/// Whether the operand is relative to the PIC base register of 32-bit code.
	public static bool IsGlobalRelativeToPICBase(uint8 flag) => (flag == MO_GOTOFF) || (flag == MO_GOT) || (flag == MO_PIC_BASE_OFFSET) ||
		(flag == MO_DARWIN_NONLAZY_PIC_BASE) || (flag == MO_TLVP);
}

extension X86Subtarget
{
	public bool IsPositionIndependent => mTM.IsPositionIndependent;
	public bool IsTargetMCU => mTriple.Contains("iamcu");
	public bool IsPICStyleGOT => !Is64Bit && IsTargetELF && IsPositionIndependent;
	public bool IsPICStyleRIPRel => Is64Bit && IsPositionIndependent;
	public bool IsPICStyleStubPIC => !Is64Bit && IsTargetDarwin && IsPositionIndependent;

	public uint8 ClassifyBlockAddressReference() => ClassifyLocalReference(null);

	/// The flag for something in this module.
	public uint8 ClassifyLocalReference(GlobalValue global)
	{
		if (AllowTaggedGlobals && (mTM.mCodeModel != .Large) && (global != null) && !(global is IRFunction))
			return X86II.MO_GOTPCREL_NORELAX;
		if (!IsPositionIndependent)
			return X86II.MO_NO_FLAG;
		if (Is64Bit)
		{
			if (!IsTargetELF)
				return X86II.MO_NO_FLAG;
			if (mTM.mCodeModel == .Large)
				return X86II.MO_GOTOFF;
			if ((mTM.mCodeModel == .Medium) && (global != null))
				CodeGenError.Fatal("position independent code in the medium code model");
			return X86II.MO_NO_FLAG;
		}
		if (IsTargetCOFF)
			return X86II.MO_NO_FLAG;
		if (IsTargetDarwin)
		{
			// The linker decides where common symbols are.
			if ((global != null) && (global.IsDeclaration || (global.mLinkage == .AvailableExternally) || (global.mLinkage == .Common)))
				return X86II.MO_DARWIN_NONLAZY_PIC_BASE;
			return X86II.MO_PIC_BASE_OFFSET;
		}
		return X86II.MO_GOTOFF;
	}

	/// The flag for a symbol whose address is taken. The global may be null for a symbol without one.
	public uint8 ClassifyGlobalReference(GlobalValue global)
	{
		// The static large model uses 64-bit immediates.
		if ((mTM.mCodeModel == .Large) && !IsPositionIndependent)
			return X86II.MO_NO_FLAG;
		if (let range = (global as GlobalVariable)?.AbsoluteSymbolRange)
			return range.UnsignedMax.ULt(APInt(range.UnsignedMax.Width, 128)) ? X86II.MO_ABS8 : X86II.MO_NO_FLAG;
		if (mTM.ShouldAssumeDSOLocal(global))
			return ClassifyLocalReference(global);
		if (IsTargetCOFF)
		{
			if (global == null)
				return X86II.MO_NO_FLAG;
			return (global.mDLLStorage == .Import) ? X86II.MO_DLLIMPORT : X86II.MO_COFFSTUB;
		}
		if (IsWindows)
			return X86II.MO_NO_FLAG;
		if (Is64Bit)
		{
			if (mTM.mCodeModel == .Large)
				return IsTargetELF ? X86II.MO_GOT : X86II.MO_NO_FLAG;
			if (AllowTaggedGlobals && (global != null) && !(global is IRFunction))
				return X86II.MO_GOTPCREL_NORELAX;
			return X86II.MO_GOTPCREL;
		}
		if (IsTargetDarwin)
			return IsPositionIndependent ? X86II.MO_DARWIN_NONLAZY_PIC_BASE : X86II.MO_DARWIN_NONLAZY;
		return (mTM.mRelocModel == .Static) ? X86II.MO_NO_FLAG : X86II.MO_GOT;
	}

	/// The flag for the callee of a call in a module. The global is null for functions of the runtime library.
	public uint8 ClassifyGlobalFunctionReference(GlobalValue global, Module module)
	{
		if (mTM.ShouldAssumeDSOLocal(global))
			return X86II.MO_NO_FLAG;
		if (IsTargetCOFF)
		{
			if (global == null)
				return X86II.MO_NO_FLAG;
			return (global.mDLLStorage == .Import) ? X86II.MO_DLLIMPORT : X86II.MO_COFFSTUB;
		}
		let func = global as IRFunction;
		if (IsTargetELF)
		{
			// The lazy binding of the PLT destroys registers of this convention.
			if (Is64Bit && (func != null) && (func.mCallingConv == CallingConv.cX86RegCall))
				return X86II.MO_GOTPCREL;
			if (Is64Bit && ((func != null) ? func.HasFnAttribute(.NonLazyBind) : UsesGOTForRuntimeLibrary(module)))
				return X86II.MO_GOTPCREL;
			if (!Is64Bit && (global == null) && (mTM.mRelocModel == .Static))
				return X86II.MO_NO_FLAG;
			return X86II.MO_PLT;
		}
		return (Is64Bit && (func != null) && func.HasFnAttribute(.NonLazyBind)) ? X86II.MO_GOTPCREL : X86II.MO_NO_FLAG;
	}

	/// Whether a call can have a number for its target.
	public bool IsLegalToCallImmediateAddr => !Is64Bit && !IsTargetWin32 && (IsTargetELF || (mTM.mRelocModel == .Static));

	/// Whether calls of the runtime library that the code generator makes go through the GOT.
	static bool UsesGOTForRuntimeLibrary(Module module) => (module.GetModuleFlag("RtLibUseGOT") as ConstantInt)?.mValue.IsZero == false;
}

extension X86TargetLowering
{
	/// Whether SSE registers hold such a scalar.
	public bool IsScalarFPTypeInSSEReg(EVT type) => ((type == MVT.f64) && mSubtarget.HasSSE2) || ((type == MVT.f32) && mSubtarget.HasSSE1) || (type == MVT.f16);

	public static SDValue GetSetCC(int condition, SDValue flags, SDLoc loc, SelectionDAG dag) =>
		dag.GetNode(X86ISD.SETCC, loc, .i8, dag.GetTargetConstant((uint64)condition, loc, .i8), flags);
}
