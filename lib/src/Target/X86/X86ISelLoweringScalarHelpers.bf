// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/lib/Target/X86/X86ISelLowering.cpp
namespace BeefLLVM.Target;

using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

/// What the lowerings of scalars share.
extension X86TargetLowering
{
	/// The name of the intrinsic whose number an operand holds.
	static StringView IntrinsicName(SDNode node, int operand) => Intrinsic.Get((IntrinsicID)(int)node.GetConstantOperand(operand)).mName;

	static uint64 IntrinsicNumber(StringView name) => (uint64)(int)Intrinsic.Get(name).mID;

	static Constant NullPointer(SelectionDAG dag, int addressSpace) => dag.mContext.GetNull(dag.mContext.GetPointer(addressSpace));

	/// The rounding mode of IR as bits 11 and 10 of the control word, or -1.
	static int X86Rounding(uint64 mode)
	{
		switch (mode)
		{
		case 0: return 3 << 10;
		case 1: return 0;
		case 2: return 2 << 10;
		case 3: return 1 << 10;
		default: return -1;
		}
	}

	static bool SameInteger(APFloat number, APInt integer, bool isSigned)
	{
		let width = integer.Width + 1;
		let wide = isSigned ? integer.SExt(width) : integer.ZExt(width);
		let back = number.ConvertToInteger(width, false, .TowardZero, let isExact);
		return isExact && (back == wide);
	}

	static Constant ConstantVectorOf(Context context, Span<int32> values)
	{
		let type = EVT(MVT.i32).GetType(context);
		let elements = scope System.Collections.List<Constant>();
		for (let value in values)
			elements.Add(ConstantInt.Get(type, (uint64)(uint32)value));
		return ConstantAggregate.Get((Span<Constant>)elements);
	}

	/// Whether a value is the second result of an operation that reports overflow.
	static bool IsOverflowIntrOpRes(SDValue value) => (value.mResNo == 1) && IsOverflowOpcode(value.Opcode);

	static bool IsOverflowOpcode(int32 opcode) => (opcode == ISD.SADDO) || (opcode == ISD.UADDO) || (opcode == ISD.SSUBO) || (opcode == ISD.USUBO) ||
		(opcode == ISD.SMULO) || (opcode == ISD.UMULO);

	/// Whether large stack frames are probed with inline code.
	public bool HasInlineStackProbe(MachineFunction func) => !mSubtarget.IsOSWindows && !mSubtarget.IsTargetUEFI && !func.mSource.HasFnAttribute("no-stack-arg-probe") &&
		(func.mSource.GetFnAttribute("probe-stack")?.mString == "inline-asm");

	/// Whether a function is called to probe the stack.
	public bool HasStackProbeSymbol(MachineFunction func)
	{
		if (HasInlineStackProbe(func))
			return false;
		return func.mSource.HasFnAttribute("probe-stack") || ((mSubtarget.IsOSWindows || mSubtarget.IsTargetUEFI) && !mSubtarget.IsTargetMachO && !func.mSource.HasFnAttribute("no-stack-arg-probe"));
	}
}
