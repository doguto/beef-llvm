// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86CallingConv.cpp and X86RegisterInfo.cpp (registers that calls preserve)
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Where arguments and results go. The functions for the conventions are in X86CallingConvTable.bf.
static class X86CallingConv
{
	static X86Subtarget Subtarget(CCState state) => ((X86TargetLowering)state.mTLI).mSubtarget;
	static bool HasModuleFlag(CCState state, StringView name) => state.mMF.mSource.mModule.GetModuleFlag(name) != null;
	static uint64 SizeOf(CCState state, MVT type) => state.mMF.DataLayout.AllocSize(TypeOf(state, type));
	static uint64 AlignOf(CCState state, MVT type) => state.mMF.DataLayout.ABIAlign(TypeOf(state, type));
	static IRType TypeOf(CCState state, MVT type) => EVT(type).GetType(state.mMF.mSource.mModule.mContext);

	static bool AssignToReg(CCState state, int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, Span<MCRegister> registers, Span<MCRegister> shadows = default)
	{
		let register = state.AllocateReg(registers, shadows);
		if (register == 0)
			return false;
		state.AddLoc(.Reg(index, valVT, register, locVT, info));
		return true;
	}

	// These handle what the tables cannot say. They return whether they found a place.

	static MCRegister[5] sRegCall32 = .(X86.EAX, X86.ECX, X86.EDX, X86.EDI, X86.ESI);
	static MCRegister[6] sVectorCallZMM = .(X86.ZMM0, X86.ZMM1, X86.ZMM2, X86.ZMM3, X86.ZMM4, X86.ZMM5);
	static MCRegister[6] sVectorCallYMM = .(X86.YMM0, X86.YMM1, X86.YMM2, X86.YMM3, X86.YMM4, X86.YMM5);
	static MCRegister[6] sVectorCallXMM = .(X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.XMM4, X86.XMM5);
	static MCRegister[4] sVectorCallGPR = .(X86.RCX, X86.RDX, X86.R8, X86.R9);
	static MCRegister[3] sMCU = .(X86.EAX, X86.EDX, X86.ECX);
	static MCRegister[6] sGPR64 = .(X86.RDI, X86.RSI, X86.RDX, X86.RCX, X86.R8, X86.R9);

	/// A 64-bit mask needs two registers of 32 bits.
	static bool CC_X86_32_RegCall_Assign2Regs(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		let available = scope List<MCRegister>();
		for (let register in sRegCall32)
		{
			if (!state.IsAllocated(register))
				available.Add(register);
		}
		if (available.Count < 2)
			return false;
		for (int i < 2)
			state.AddLoc(.Reg(index, valVT, state.AllocateReg(available[i]), locVT, info, true));
		return true;
	}

	static Span<MCRegister> GetVectorCallSSE(MVT type)
	{
		if (type.IsVector && (type.Bits == 512))
			return sVectorCallZMM;
		if (type.IsVector && (type.Bits == 256))
			return sVectorCallYMM;
		return sVectorCallXMM;
	}

	static bool AssignVectorCallRegister(int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, CCState state)
	{
		for (let register in GetVectorCallSSE(valVT))
		{
			if (!state.IsAllocated(register))
			{
				state.AddLoc(.Reg(index, valVT, state.AllocateReg(register), locVT, info));
				return true;
			}
			// The first pass may have reserved it.
			if (Subtarget(state).Is64Bit && state.IsShadowAllocated(register))
			{
				state.AddLoc(.Reg(index, valVT, register, locVT, info));
				return true;
			}
		}
		CodeGenError.Fatal("no register is left for a homogeneous vector aggregate");
	}

	static bool IsVectorCallSSE(MVT type) => type.IsFloatingPoint || (type.IsVector && (type.Bits >= 128));

	static bool CC_X86_64_VectorCall(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		// The second pass assigns the aggregates only.
		if (flags.mIsSecArgPass)
			return !flags.mIsHva || AssignVectorCallRegister(index, valVT, locVT, info, state);
		if (!IsVectorCallSSE(valVT))
		{
			// Integers after the fourth argument shadow XMM4 and XMM5.
			if (state.IsAllocated(X86.R9))
				state.AllocateReg(GetVectorCallSSE(valVT));
			return false;
		}
		if (!flags.mIsHva || flags.mIsHvaStart)
		{
			state.AllocateReg(sVectorCallGPR);
			let register = state.AllocateReg(GetVectorCallSSE(valVT));
			if (register != 0)
			{
				let registerInfo = state.mMF.mRegisterInfo;
				if (registerInfo.RegsOverlap(register, X86.XMM4) || registerInfo.RegsOverlap(register, X86.XMM5))
					state.AllocateStack(8, 8);
				if (!flags.mIsHva)
				{
					state.AddLoc(.Reg(index, valVT, register, locVT, info));
					return true;
				}
			}
		}
		return flags.mIsHva;
	}

	static bool CC_X86_32_VectorCall(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		if (flags.mIsSecArgPass)
			return !flags.mIsHva || AssignVectorCallRegister(index, valVT, locVT, info, state);
		if (!IsVectorCallSSE(valVT))
			return false;
		if (flags.mIsHva)
			return true;
		let register = state.AllocateReg(GetVectorCallSSE(valVT));
		if (register != 0)
		{
			state.AddLoc(.Reg(index, valVT, register, locVT, info));
			return true;
		}
		// Without a register, a vector goes by address.
		if (!valVT.IsFloatingPoint)
		{
			locVT = .i32;
			info = .Indirect;
			flags.mIsInReg = true;
		}
		return false;
	}

	static bool CC_X86_AnyReg_Error(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		CodeGenError.Fatal("anyregcc is only possible for stackmap and patchpoint");
	}

	static bool CC_X86_32_MCUInReg(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		// All parts of an argument go to registers, or none.
		let pending = state.mPendingLocs;
		if (flags.mIsSplit || !pending.IsEmpty)
		{
			pending.Add(.Pending(index, valVT, locVT, info));
			if (!flags.mIsSplitEnd)
				return true;
		}
		if (pending.IsEmpty)
			return AssignToReg(state, index, valVT, locVT, info, sMCU);
		var first = state.GetFirstUnallocated(sMCU);
		let useRegisters = pending.Count <= Math.Min(2, sMCU.Count - first);
		for (var loc in ref pending)
		{
			if (useRegisters)
				loc.ConvertToReg(state.AllocateReg(sMCU[first++]));
			else
				loc.ConvertToMem(state.AllocateStack(4, 4));
			state.AddLoc(loc);
		}
		pending.Clear();
		return true;
	}

	/// The processor pushes the arguments of interrupt handlers.
	static bool CC_X86_Intr(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		let count = state.mMF.mSource.mArgs.Count;
		let is64Bit = Subtarget(state).Is64Bit;
		let slotSize = is64Bit ? 8 : 4;
		int64 offset;
		if ((count == 1) && (index == 0))
			offset = state.AllocateStack(5 * (uint64)slotSize, 4);
		else if ((count == 2) && (index == 0))
			offset = slotSize;
		else if ((count == 2) && (index == 1))
		{
			offset = 0;
			state.AllocateStack(6 * (uint64)slotSize, 4);
		}
		else
			CodeGenError.Fatal("unsupported x86 interrupt prototype");
		// An additional push aligns the stack.
		if (is64Bit && (count == 2))
			offset += slotSize;
		state.AddLoc(.Mem(index, valVT, offset, locVT, info));
		return true;
	}

	static bool CC_X86_64_Pointer(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		if (locVT != .i64)
		{
			locVT = .i64;
			info = .ZExt;
		}
		return false;
	}

	/// Both halves go to registers or both to the stack.
	static bool CC_X86_64_I128(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		let pending = state.mPendingLocs;
		pending.Add(.Pending(index, valVT, locVT, info));
		if (!flags.mIsInConsecutiveRegsLast)
			return true;
		Runtime.Assert(pending.Count == 2, "an i128 has two halves");
		let registers = state.AllocateRegBlock(sGPR64, pending.Count);
		if (!registers.IsEmpty)
		{
			pending[0].ConvertToReg(registers[0]);
			pending[1].ConvertToReg(registers[1]);
		}
		else
		{
			let offset = state.AllocateStack(16, 16);
			pending[0].ConvertToMem(offset);
			pending[1].ConvertToMem(offset + 8);
		}
		state.AddLoc(pending[0]);
		state.AddLoc(pending[1]);
		pending.Clear();
		return true;
	}

	static bool CC_X86_32_I128_FP128(int index, ref MVT valVT, ref MVT locVT, ref CCValAssign.LocInfo info, ref ArgFlags flags, CCState state)
	{
		let pending = state.mPendingLocs;
		pending.Add(.Pending(index, valVT, locVT, info));
		if (!flags.mIsInConsecutiveRegsLast)
			return true;
		let offset = state.AllocateStack(16, 16);
		for (var loc in ref pending)
		{
			loc.ConvertToMem(offset + 4 * @loc.Index);
			state.AddLoc(loc);
		}
		pending.Clear();
		return true;
	}
}

extension X86CalleeSavedRegs
{
	/// The registers that a function with a convention keeps for its caller.
	static Span<MCRegister> GetForConvention(MachineFunction func, X86Subtarget subtarget, uint32 convention, bool isCall)
	{
		let hasSSE = subtarget.HasSSE1, hasAVX = subtarget.HasAVX, hasAVX512 = subtarget.HasAVX512;
		let is64Bit = subtarget.Is64Bit, isWin64 = subtarget.IsTargetWin64;
		switch (convention)
		{
		case CallingConv.cGHC, CallingConv.cHiPE:
			return default;
		case CallingConv.cAnyReg:
			return hasAVX ? CSR_64_AllRegs_AVX : (Span<MCRegister>)CSR_64_AllRegs;
		case CallingConv.cPreserveMost:
			return isWin64 ? CSR_Win64_RT_MostRegs : (Span<MCRegister>)CSR_64_RT_MostRegs;
		case CallingConv.cPreserveAll:
			return hasAVX ? CSR_64_RT_AllRegs_AVX : (Span<MCRegister>)CSR_64_RT_AllRegs;
		case CallingConv.cPreserveNone:
			return CSR_64_NoneRegs;
		case CallingConv.cCXXFastTLS:
			if (is64Bit)
				return CSR_64_TLS_Darwin;
		case CallingConv.cIntelOCLBI:
			if (is64Bit && hasAVX512)
				return isWin64 ? CSR_Win64_Intel_OCL_BI_AVX512 : (Span<MCRegister>)CSR_64_Intel_OCL_BI_AVX512;
			if (is64Bit && hasAVX)
				return isWin64 ? CSR_Win64_Intel_OCL_BI_AVX : (Span<MCRegister>)CSR_64_Intel_OCL_BI_AVX;
			if (is64Bit && !isWin64)
				return CSR_64_Intel_OCL_BI;
		case CallingConv.cX86RegCall:
			if (is64Bit && isWin64)
				return hasSSE ? CSR_Win64_RegCall : (Span<MCRegister>)CSR_Win64_RegCall_NoSSE;
			if (is64Bit)
				return hasSSE ? CSR_SysV64_RegCall : (Span<MCRegister>)CSR_SysV64_RegCall_NoSSE;
			return hasSSE ? CSR_32_RegCall : (Span<MCRegister>)CSR_32_RegCall_NoSSE;
		case CallingConv.cCFGuardCheck:
			return hasSSE ? CSR_Win32_CFGuard_Check : (Span<MCRegister>)CSR_Win32_CFGuard_Check_NoSSE;
		case CallingConv.cCold:
			if (is64Bit)
				return CSR_64_MostRegs;
		case CallingConv.cWin64:
			return (hasSSE || isCall) ? CSR_Win64 : (Span<MCRegister>)CSR_Win64_NoSSE;
		case CallingConv.cSwiftTail:
			if (!is64Bit)
				return CSR_32;
			return isWin64 ? CSR_Win64_SwiftTail : (Span<MCRegister>)CSR_64_SwiftTail;
		case CallingConv.cX86_64SysV:
			return CSR_64;
		case CallingConv.cX86Intr:
			if (is64Bit)
				return hasAVX512 ? CSR_64_AllRegs_AVX512 : (hasAVX ? CSR_64_AllRegs_AVX : (hasSSE ? CSR_64_AllRegs : (Span<MCRegister>)CSR_64_AllRegs_NoSSE));
			return hasAVX512 ? CSR_32_AllRegs_AVX512 : (hasAVX ? CSR_32_AllRegs_AVX : (hasSSE ? CSR_32_AllRegs_SSE : (Span<MCRegister>)CSR_32_AllRegs));
		default:
		}
		if (!is64Bit)
			return CSR_32;
		if (HasSwiftError(func.mSource))
			return isWin64 ? CSR_Win64_SwiftError : (Span<MCRegister>)CSR_64_SwiftError;
		if (isWin64 || subtarget.IsTargetUEFI64)
			return (hasSSE || isCall) ? CSR_Win64 : (Span<MCRegister>)CSR_Win64_NoSSE;
		return CSR_64;
	}

	static bool HasSwiftError(IRFunction func)
	{
		for (let arg in func.mArgs)
		{
			if (func.mAttributes.HasParam(@arg.Index, .SwiftError))
				return true;
		}
		return false;
	}

	/// The registers that the function itself saves.
	public static Span<MCRegister> GetForFunction(MachineFunction func, X86Subtarget subtarget)
	{
		if (func.mSource.HasFnAttribute("no_callee_saved_registers"))
			return default;
		let convention = func.mSource.HasFnAttribute("no_caller_saved_registers") ? CallingConv.cX86Intr : func.mSource.mCallingConv;
		return GetForConvention(func, subtarget, convention, false);
	}

	/// The bits of all registers that hold their value during a call with a convention, in memory of func.
	public static uint8* GetCallPreservedMask(MachineFunction func, X86Subtarget subtarget, uint32 convention) =>
		MakeMask(func, GetForConvention(func, subtarget, convention, true));
	public static uint8* GetNoPreservedMask(MachineFunction func) => MakeMask(func, default);

	static uint8* MakeMask(MachineFunction func, Span<MCRegister> registers)
	{
		for (let known in func.mRegisterMasks)
		{
			if ((known.registers.Ptr == registers.Ptr) && (known.registers.Length == registers.Length))
				return known.mask;
		}
		let registerInfo = func.mRegisterInfo;
		// Clear, since the memory of a bump allocator is not.
		let size = (registerInfo.NumRegisters + 31) / 32 * 4;
		let mask = (uint8*)func.mAlloc.Alloc(size, 8);
		Internal.MemSet(mask, 0, size);
		for (let register in registers)
		{
			mask[register >> 3] |= (uint8)(1 << (register & 7));
			for (let part in registerInfo.GetSubRegs(register))
				mask[part.mRegister >> 3] |= (uint8)(1 << (part.mRegister & 7));
		}
		func.mRegisterMasks.Add((registers, mask));
		return mask;
	}
}
