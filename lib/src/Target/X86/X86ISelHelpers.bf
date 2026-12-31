// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of helpers of instruction selection in llvm/lib/Target/X86/X86ISelLowering.cpp and X86InstrInfo.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

static class X86ISelHelpers
{
	/// A load of a value in its own type, whose address does not change.
	public static bool IsNormalLoad(SDNode node)
	{
		let load = node as LoadSDNode;
		return (load != null) && (load.ExtensionType == .NonExtLoad) && load.IsUnindexed;
	}

	public static bool IsNormalStore(SDNode node)
	{
		let store = node as StoreSDNode;
		return (store != null) && !store.IsTruncatingStore && store.IsUnindexed;
	}

	/// Whether an element of a shuffle mask is in the half open range.
	public static bool IsAnyInRange(Span<int32> mask, int low, int high)
	{
		for (let element in mask)
		{
			if ((element >= low) && (element < high))
				return true;
		}
		return false;
	}

	public static bool IsNonExtLoad(SDNode node)
	{
		let load = node as LoadSDNode;
		return (load != null) && (load.ExtensionType == .NonExtLoad);
	}

	/// Check if Op is a load operation that could be folded into some other x86 instruction as a memory operand.
	public static bool MayFoldLoad(SDValue value, X86Subtarget subtarget, bool assumeSingleUse = false, bool ignoreAlignment = false)
	{
		if ((!assumeSingleUse && !value.HasOneUse) || !IsNormalLoad(value.mNode))
			return false;
		// If this is an unaligned vector, make sure the target supports folding it.
		let load = (LoadSDNode)value.mNode;
		return ignoreAlignment || subtarget.HasAVX || subtarget.HasSSEUnalignedMem || (load.GetType(0).Bits != 128) || (load.Align >= 16);
	}

	/// Return true of the given offset can be fit into displacement field of the instruction.
	public static bool IsOffsetSuitableForCodeModel(int64 offset, CodeModel model, bool hasSymbolicDisplacement)
	{
		// Offset should fit into 32 bit immediate field.
		if (!MathExtras.IsIntN(32, offset))
			return false;
		// If we don't have a symbolic displacement - we don't have any extra restrictions. We can fold large offsets in the large code model because we
		// always use 64-bit offsets.
		if (!hasSymbolicDisplacement || (model == .Large))
			return true;
		// For kernel code model we know that all object resist in the negative half of 32bits address space. We may not accept negative offsets, since
		// they may be just off and we may accept pretty large positive ones.
		if (model == .Kernel)
			return offset >= 0;
		// For other non-large code models we assume that latest small object is 16MB before end of 31 bits boundary. We may also accept pretty large
		// negative constants knowing that all objects are in the positive half of address space.
		return offset < 16 * 1024 * 1024;
	}

	/// Return the source operand # for condition code by the MCID, or -1.
	public static int GetCondSrcNoFromDesc(MCInstrDesc desc)
	{
		let operand = X86InstrInfo.GetConditionOperand(desc);
		return (operand < 0) ? -1 : operand - desc.mNumDefs;
	}

	/// Get the VPCMP immediate for the given condition.
	public static uint8 GetVPCMPImmForCond(CondCode condition)
	{
		switch (condition)
		{
		case .SETNE: return 4;
		case .SETEQ: return 0;
		case .SETULT, .SETLT: return 1;
		case .SETUGT, .SETGT: return 6;
		case .SETUGE, .SETGE: return 5;
		case .SETULE, .SETLE: return 2;
		default: Runtime.FatalError("Unexpected SETCC condition");
		}
	}

	/// Get the VPCMP immediate if the operands are swapped.
	public static uint8 GetSwappedVPCMPImm(uint8 imm)
	{
		switch (imm)
		{
		case 1: return 6; // LT -> NLE
		case 2: return 5; // LE -> NLT
		case 5: return 2; // NLT -> LE
		case 6: return 1; // NLE -> LT
		case 0, 3, 4, 7: return imm; // EQ, FALSE, NE, TRUE
		default: Runtime.FatalError("Unreachable!");
		}
	}

	/// Get the VPCOM immediate if the operands are swapped.
	public static uint8 GetSwappedVPCOMImm(uint8 imm)
	{
		switch (imm)
		{
		case 0: return 2; // LT -> GT
		case 1: return 3; // LE -> GE
		case 2: return 0; // GT -> LT
		case 3: return 1; // GE -> LE
		case 4, 5, 6, 7: return imm; // EQ, NE, FALSE, TRUE
		default: Runtime.FatalError("Unreachable!");
		}
	}

	/// Get the VCMP immediate if the operands are swapped. EQ/NE/TRUE/FALSE/ORD/UNORD don't change; the others toggle bits 3:0.
	public static uint8 GetSwappedVCMPImm(uint8 imm) => (((imm & 3) == 1) || ((imm & 3) == 2)) ? imm ^ 0xf : imm;
}

extension X86InstrInfo
{
	/// Return a virtual register initialized with the the global base register value. Output instructions required to initialize the register in the
	/// function entry block, if necessary.
	public Register GetGlobalBaseReg(MachineFunction func)
	{
		let info = (X86MachineFunctionInfo)func.mInfo;
		if (!info.mGlobalBaseReg.IsValid)
			info.mGlobalBaseReg = func.mRegInfo.CreateVirtual(mRegisterInfo.GetRegClass(mSubtarget.Is64Bit ? X86RegClass.GR64_NOSP : X86RegClass.GR32_NOSP));
		return info.mGlobalBaseReg;
	}
}
