// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLoweringCall.cpp (types of arguments and of memory accesses)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// How a vector of i1 is passed with AVX-512. The type is invalid if there is no special rule.
	(MVT type, int count) HandleMaskRegister(int count, uint32 convention)
	{
		let isRegCall = convention == CallingConv.cX86RegCall;
		let isKept = isRegCall || (convention == CallingConv.cIntelOCLBI);
		if (count == 2)
			return (.v2i64, 1);
		if (count == 4)
			return (.v4i32, 1);
		if ((count == 8) && !isKept)
			return (.v8i16, 1);
		if ((count == 16) && !isKept)
			return (.v16i8, 1);
		if ((count == 32) && (!mSubtarget.HasBWI || !isRegCall))
			return (.v32i8, 1);
		if ((count == 64) && mSubtarget.HasBWI && !isRegCall)
			return mSubtarget.UseAVX512Regs ? (.v64i8, 1) : (.v32i8, 2);
		// Odd ones are passed bit by bit.
		if (((count & (count - 1)) != 0) || ((count == 64) && !mSubtarget.HasBWI) || (count > 64))
			return (.i8, count);
		return (.Invalid, 0);
	}

	public override MVT GetRegisterTypeForCallingConv(uint32 convention, EVT type)
	{
		if (type.IsVector)
		{
			if ((type.Scalar == MVT.i1) && mSubtarget.HasAVX512)
			{
				let mask = HandleMaskRegister(type.Count, convention);
				if (mask.type != .Invalid)
					return mask.type;
			}
			if ((type.Scalar == MVT.f16) && (type.Count < 8))
				return .v8f16;
		}
		// Without x87, 32-bit code passes these in integer registers.
		if (((type == MVT.f64) || (type == MVT.f80)) && !mSubtarget.Is64Bit && !mSubtarget.HasX87)
			return .i32;
		if (IsTypeLegal(MVT.f16))
		{
			if (type.IsVector && (type.Scalar == MVT.bf16))
				return GetRegisterTypeForCallingConv(convention, EVT.Vector(MVT.f16, type.Count, type.IsScalableVector));
			if (type == MVT.bf16)
				return .f16;
		}
		return base.GetRegisterTypeForCallingConv(convention, type);
	}

	public override int GetNumRegistersForCallingConv(uint32 convention, EVT type)
	{
		if (type.IsVector)
		{
			if ((type.Scalar == MVT.i1) && mSubtarget.HasAVX512)
			{
				let mask = HandleMaskRegister(type.Count, convention);
				if (mask.type != .Invalid)
					return mask.count;
			}
			if ((type.Scalar == MVT.f16) && (type.Count < 8))
				return 1;
		}
		if (!mSubtarget.Is64Bit && !mSubtarget.HasX87)
		{
			if (type == MVT.f64)
				return 2;
			if (type == MVT.f80)
				return 3;
		}
		if (type.IsVector && (type.Scalar == MVT.bf16) && IsTypeLegal(MVT.f16))
			return GetNumRegistersForCallingConv(convention, EVT.Vector(MVT.f16, type.Count, type.IsScalableVector));
		return base.GetNumRegistersForCallingConv(convention, type);
	}

	public override int GetVectorTypeBreakdownForCallingConv(uint32 convention, EVT givenType, out EVT intermediate, out int numIntermediates, out MVT registerType)
	{
		var type = givenType;
		// Bit by bit, see HandleMaskRegister.
		if (type.IsVector && (type.Scalar == MVT.i1) && mSubtarget.HasAVX512 &&
			(((type.Count & (type.Count - 1)) != 0) || ((type.Count == 64) && !mSubtarget.HasBWI) || (type.Count > 64)))
		{
			registerType = .i8;
			intermediate = MVT.i1;
			numIntermediates = type.Count;
			return numIntermediates;
		}
		if ((type == MVT.v64i1) && mSubtarget.HasBWI && !mSubtarget.UseAVX512Regs && (convention != CallingConv.cX86RegCall))
		{
			registerType = .v32i8;
			intermediate = MVT.v32i1;
			numIntermediates = 2;
			return 2;
		}
		if (type.IsVector && (type.Scalar == MVT.bf16) && IsTypeLegal(MVT.f16))
			type = EVT.Vector(MVT.f16, type.Count, type.IsScalableVector);
		return base.GetVectorTypeBreakdownForCallingConv(convention, type, out intermediate, out numIntermediates, out registerType);
	}

	public override EVT GetSetCCResultType(DataLayout layout, EVT type)
	{
		if (!type.IsVector)
			return MVT.i8;
		if (mSubtarget.HasAVX512)
		{
			// Comparisons of what the type becomes give a mask register or a vector.
			var legal = type;
			while (GetTypeAction(legal) != .Legal)
				legal = GetTypeToTransformTo(legal);
			let isMask = legal.Simple.Is512BitVector || (legal.IsVector && mSubtarget.HasVLX && (mSubtarget.HasBWI || (legal.ScalarBits >= 32)));
			if (isMask)
				return EVT.Vector(MVT.i1, type.Count, type.IsScalableVector);
		}
		return EVT.Vector(EVT.Integer(type.ScalarBits), type.Count, type.IsScalableVector);
	}

	public override bool FunctionArgumentNeedsConsecutiveRegisters(IRType type, uint32 convention, bool isVarArg, DataLayout layout) =>
		// i128 is either in two registers or in memory as a whole.
		(type.IsInteger && (type.BitWidth == 128)) || (!mSubtarget.Is64Bit && (type.mKind == .FP128));

	/// The largest alignment of a vector of 128 bits in the type, up to 16.
	static uint64 GetMaxByValAlign(IRType type, uint64 given)
	{
		var align = given;
		if (align == 16)
			return align;
		if (type.IsVector)
			return (type.PrimitiveSizeInBits == 128) ? 16 : align;
		if (type.IsAggregate)
		{
			for (let element in type.mContained)
				align = Math.Max(align, GetMaxByValAlign(element, 1));
		}
		return align;
	}

	public override uint64 GetByValTypeAlignment(IRType type, DataLayout layout)
	{
		if (mSubtarget.Is64Bit)
			return Math.Max(layout.ABIAlign(type), 8);
		return mSubtarget.HasSSE1 ? GetMaxByValAlign(type, 4) : 4;
	}

	public override EVT GetOptimalMemOpType(MemOp op, AttributeList attributes)
	{
		let width = mSubtarget.PreferVectorWidth;
		if ((attributes == null) || !attributes.HasFn(.NoImplicitFloat))
		{
			if ((op.mSize >= 16) && (!mSubtarget.IsUnalignedMem16Slow || op.IsAligned(16)))
			{
				if ((op.mSize >= 64) && mSubtarget.HasAVX512 && (width >= 512))
					return mSubtarget.HasBWI ? MVT.v64i8 : MVT.v16i32;
				if ((op.mSize >= 32) && mSubtarget.HasAVX && mSubtarget.UseLight256BitInstructions)
					return MVT.v32i8;
				if (mSubtarget.HasSSE2 && (width >= 128))
					return MVT.v16i8;
				if (mSubtarget.HasSSE1 && (mSubtarget.Is64Bit || mSubtarget.HasX87) && (width >= 128))
					return MVT.v4f32;
			}
			else if (((!op.mIsMemset && !op.mIsMemcpyStrSrc) || op.mIsZeroMemset) && (op.mSize >= 8) && !mSubtarget.Is64Bit && mSubtarget.HasSSE2)
				return MVT.f64;
		}
		// Unaligned accesses may be slow, but still faster than smaller ones.
		return (mSubtarget.Is64Bit && (op.mSize >= 8)) ? MVT.i64 : MVT.i32;
	}

	public override bool IsSafeMemOpType(MVT type)
	{
		// x87 registers would change signaling NaNs.
		if (type == .f32)
			return mSubtarget.HasSSE1;
		return (type != .f64) || mSubtarget.HasSSE2;
	}

	static bool IsBitAligned(uint64 align, int bits) => (8 * (int)align) % bits == 0;

	bool IsMemoryAccessFast(EVT type, uint64 align)
	{
		if (IsBitAligned(align, type.Bits))
			return true;
		switch (type.Bits)
		{
		case 128: return !mSubtarget.IsUnalignedMem16Slow;
		case 256: return !mSubtarget.IsUnalignedMem32Slow;
		default: return true;
		}
	}

	public override bool AllowsMisalignedMemoryAccesses(EVT type, int addressSpace, uint64 alignment, MachineMemOperand.Flags flags, out int fast)
	{
		fast = IsMemoryAccessFast(type, alignment) ? 1 : 0;
		if (((flags & .NonTemporal) != 0) && type.IsVector)
		{
			// NT loads need alignment, so an unaligned one becomes a normal load. NT stores cannot be split like that.
			return ((flags & .Load) != 0) && ((alignment < 16) || !mSubtarget.HasSSE41);
		}
		return true;
	}

	public override bool AllowsMemoryAccess(Context context, DataLayout layout, EVT type, int addressSpace, uint64 alignment, MachineMemOperand.Flags flags, out int fast)
	{
		fast = IsMemoryAccessFast(type, alignment) ? 1 : 0;
		if (((flags & .NonTemporal) == 0) || !type.IsVector)
			return true;
		if (AllowsMisalignedMemoryAccesses(type, addressSpace, alignment, flags, ?))
			return true;
		if (!IsBitAligned(alignment, type.Bits))
			return false;
		let isLoad = (flags & .Load) != 0, isStore = (flags & .Store) != 0;
		switch (type.Bits)
		{
		case 128: return (isLoad && mSubtarget.HasSSE41) || (isStore && mSubtarget.HasSSE2);
		case 256: return (isLoad && mSubtarget.HasAVX2) || (isStore && mSubtarget.HasAVX);
		case 512: return mSubtarget.HasAVX512;
		default: return false;
		}
	}

	public override bool UseSoftFloat => mSubtarget.UseSoftFloat;

	/// Libcalls follow -mregparm in 32-bit code.
	public override void MarkLibCallAttributes(MachineFunction func, uint32 convention, List<ArgListEntry> args)
	{
		if (mSubtarget.Is64Bit || ((convention != CallingConv.cC) && (convention != CallingConv.cX86StdCall)))
			return;
		let module = func.mSource.mModule;
		var remaining = (module.GetModuleFlag("NumRegisterParameters") as ConstantInt)?.mValue.ZExtValue ?? 0;
		for (var arg in ref args)
		{
			let size = module.mDataLayout.AllocSize(arg.mType);
			if (!(arg.mType.IsInteger || arg.mType.IsPointer) || (size > 8))
				continue;
			let needed = (size > 4) ? 2UL : 1UL;
			if (remaining < needed)
				return;
			remaining -= needed;
			arg.mIsInReg = true;
		}
	}

	public override EVT GetTypeForExtReturn(EVT type, int32 extendKind)
	{
		// The ABI says nothing about the upper bits, but Darwin extends to 32 bits.
		let isDarwin = mSubtarget.IsTargetDarwin;
		let smallest = ((type == MVT.i1) || (!isDarwin && ((type == MVT.i8) || (type == MVT.i16)))) ? MVT.i8 : MVT.i32;
		let minimum = EVT(GetRegisterType(smallest));
		return (type.Bits < minimum.Bits) ? minimum : type;
	}
}
