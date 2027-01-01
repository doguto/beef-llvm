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
	/// Whether the operand is a place with the address of the symbol, so that a load is needed.
	public static bool IsGlobalStubReference(uint16 flag) => (flag == MO_DLLIMPORT) || (flag == MO_GOTPCREL) || (flag == MO_GOTPCREL_NORELAX) || (flag == MO_GOT) ||
		(flag == MO_DARWIN_NONLAZY) || (flag == MO_DARWIN_NONLAZY_PIC_BASE) || (flag == MO_COFFSTUB);

	/// Whether the operand is relative to the PIC base register of 32-bit code.
	public static bool IsGlobalRelativeToPICBase(uint16 flag) => (flag == MO_GOTOFF) || (flag == MO_GOT) || (flag == MO_PIC_BASE_OFFSET) ||
		(flag == MO_DARWIN_NONLAZY_PIC_BASE) || (flag == MO_TLVP);
}

extension X86Subtarget
{
	public bool IsPositionIndependent => mTM.IsPositionIndependent;
	public bool IsTargetMCU => mTriple.Contains("iamcu");
	public bool IsPICStyleGOT => !Is64Bit && IsTargetELF && IsPositionIndependent && (mTM.mCodeModel != .Large);
	public bool IsPICStyleRIPRel => Is64Bit && IsPositionIndependent && (mTM.mCodeModel != .Large);
	public bool IsPICStyleStubPIC => !Is64Bit && IsTargetDarwin && IsPositionIndependent && (mTM.mCodeModel != .Large);

	/// Whether global + offset + base register + scale * index register can be an address, given the code model.
	/// (X86TargetLowering::isLegalAddressingMode)
	public bool IsLegalAddressForMachine(GlobalValue global, int offset, bool hasBase, int scale)
	{
		// X86 allows a sign-extended 32-bit immediate field as a displacement.
		if (!X86ISelHelpers.IsOffsetSuitableForCodeModel(offset, mTM.mCodeModel, global != null))
			return false;
		if (global != null)
		{
			let flags = ClassifyGlobalReference(global);
			// If a reference to this global requires an extra load, we can't fold it.
			if (X86II.IsGlobalStubReference(flags))
				return false;
			// If BaseGV requires a register for the PIC base, we cannot also have a BaseReg specified.
			if (hasBase && X86II.IsGlobalRelativeToPICBase(flags))
				return false;
			// If lower 4G is not available, then we must use rip-relative addressing.
			if (((mTM.mCodeModel != .Small) || IsPositionIndependent) && Is64Bit && ((offset != 0) || (scale > 1)))
				return false;
		}
		switch (scale)
		{
		// These scales always work.
		case 0, 1, 2, 4, 8: return true;
		// These scales are formed with basereg+scalereg. Only accept if there is no basereg yet.
		case 3, 5, 9: return !hasBase;
		default: return false;
		}
	}

	public uint16 ClassifyBlockAddressReference() => ClassifyLocalReference(null);

	/// The flag for something in this module.
	public uint16 ClassifyLocalReference(GlobalValue global)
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
			// Large GlobalValues use GOTOFF, otherwise use RIP-rel access.
			if ((global != null) && mTM.IsLargeGlobalValue(global))
				return X86II.MO_GOTOFF;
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
	public uint16 ClassifyGlobalReference(GlobalValue global)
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
	public uint16 ClassifyGlobalFunctionReference(GlobalValue global, Module module)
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

extension X86CodeGenSubtarget
{
	public override int32 ClassifyGlobalFunctionReference(GlobalValue global) => mFeatures.ClassifyGlobalFunctionReference(global, global.mModule);
}

extension X86TargetLowering
{
	/// Whether SSE registers hold such a scalar.
	public bool IsScalarFPTypeInSSEReg(EVT type) => ((type == MVT.f64) && mSubtarget.HasSSE2) || ((type == MVT.f32) && mSubtarget.HasSSE1) || (type == MVT.f16);

	public static SDValue GetSetCC(int condition, SDValue flags, SDLoc loc, SelectionDAG dag) =>
		dag.GetNode(X86ISD.SETCC, loc, .i8, dag.GetTargetConstant((uint64)condition, loc, .i8), flags);
}
