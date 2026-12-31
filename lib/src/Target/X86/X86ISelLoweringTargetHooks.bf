// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (hooks for the combiner and the builder)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	public override bool GetTgtMemIntrinsic(CallBase call, MachineFunction func, out IntrinsicInfo info)
	{
		info = default;
		let intrinsic = Intrinsic.Get(call.IntrinsicID).mName;
		let intrData = X86IntrinsicData.GetWithChain(intrinsic);
		if (intrData == null)
		{
			switch (intrinsic)
			{
			case "llvm.x86.aesenc128kl", "llvm.x86.aesdec128kl":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(1));
				info.mMemoryVT = EVT.Integer(48);
				info.mAlign = 1;
				info.mFlags |= .Load;
				return true;
			case "llvm.x86.aesenc256kl", "llvm.x86.aesdec256kl":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(1));
				info.mMemoryVT = EVT.Integer(64);
				info.mAlign = 1;
				info.mFlags |= .Load;
				return true;
			case "llvm.x86.aesencwide128kl", "llvm.x86.aesdecwide128kl":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(0));
				info.mMemoryVT = EVT.Integer(48);
				info.mAlign = 1;
				info.mFlags |= .Load;
				return true;
			case "llvm.x86.aesencwide256kl", "llvm.x86.aesdecwide256kl":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(0));
				info.mMemoryVT = EVT.Integer(64);
				info.mAlign = 1;
				info.mFlags |= .Load;
				return true;
			case "llvm.x86.cmpccxadd32", "llvm.x86.cmpccxadd64", "llvm.x86.atomic.bts", "llvm.x86.atomic.btc", "llvm.x86.atomic.btr":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(0));
				let size = call.mType.ScalarSizeInBits;
				info.mMemoryVT = EVT.Integer(size);
				info.mAlign = (uint64)size;
				info.mFlags |= (MachineMemOperand.Flags.Load | .Store | .Volatile);
				return true;
			case "llvm.x86.atomic.bts.rm", "llvm.x86.atomic.btc.rm", "llvm.x86.atomic.btr.rm":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(0));
				let size = call.GetOperand(1).mType.ScalarSizeInBits;
				info.mMemoryVT = EVT.Integer(size);
				info.mAlign = (uint64)size;
				info.mFlags |= (MachineMemOperand.Flags.Load | .Store | .Volatile);
				return true;
			case "llvm.x86.aadd32", "llvm.x86.aadd64", "llvm.x86.aand32", "llvm.x86.aand64", "llvm.x86.aor32", "llvm.x86.aor64", "llvm.x86.axor32",
				"llvm.x86.axor64", "llvm.x86.atomic.add.cc", "llvm.x86.atomic.sub.cc", "llvm.x86.atomic.or.cc", "llvm.x86.atomic.and.cc", "llvm.x86.atomic.xor.cc":
				info.mOpcode = ISD.INTRINSIC_W_CHAIN;
				info.mPointer = MachinePointerInfo(call.GetOperand(0));
				let size = call.GetOperand(1).mType.ScalarSizeInBits;
				info.mMemoryVT = EVT.Integer(size);
				info.mAlign = (uint64)size;
				info.mFlags |= (MachineMemOperand.Flags.Load | .Store | .Volatile);
				return true;
			}
			return false;
		}
		switch (intrData.mType)
		{
		case X86IntrinsicType.TRUNCATE_TO_MEM_VI8, X86IntrinsicType.TRUNCATE_TO_MEM_VI16, X86IntrinsicType.TRUNCATE_TO_MEM_VI32:
			info.mOpcode = ISD.INTRINSIC_VOID;
			info.mPointer = MachinePointerInfo(call.GetOperand(0));
			let type = EVT.Of(call.GetOperand(1).mType);
			EVT scalarVT = MVT.Other;
			if (intrData.mType == X86IntrinsicType.TRUNCATE_TO_MEM_VI8)
				scalarVT = MVT.i8;
			else if (intrData.mType == X86IntrinsicType.TRUNCATE_TO_MEM_VI16)
				scalarVT = MVT.i16;
			else if (intrData.mType == X86IntrinsicType.TRUNCATE_TO_MEM_VI32)
				scalarVT = MVT.i32;
			info.mMemoryVT = EVT.Vector(scalarVT, type.Count);
			info.mAlign = 1;
			info.mFlags |= .Store;
		case X86IntrinsicType.GATHER, X86IntrinsicType.GATHER_AVX2:
			info.mOpcode = ISD.INTRINSIC_W_CHAIN;
			let dataVT = EVT.Of(call.mType);
			let indexVT = EVT.Of(call.GetOperand(2).mType);
			let numElts = Math.Min(dataVT.Count, indexVT.Count);
			info.mMemoryVT = EVT.Vector(dataVT.Scalar, numElts);
			info.mAlign = 1;
			info.mFlags |= .Load;
		case X86IntrinsicType.SCATTER:
			info.mOpcode = ISD.INTRINSIC_VOID;
			let dataVT = EVT.Of(call.GetOperand(3).mType);
			let indexVT = EVT.Of(call.GetOperand(2).mType);
			let numElts = Math.Min(dataVT.Count, indexVT.Count);
			info.mMemoryVT = EVT.Vector(dataVT.Scalar, numElts);
			info.mAlign = 1;
			info.mFlags |= .Store;
		default:
			return false;
		}
		return true;
	}
}
