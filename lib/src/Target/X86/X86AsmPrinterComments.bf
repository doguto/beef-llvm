// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the comments on constants in llvm/lib/Target/X86/X86MCInstLower.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

extension X86AsmPrinter
{
	/// The constant that an address refers to, or null.
	Constant GetConstantFromPool(MachineInstr inst, int address)
	{
		let index = ref inst[address + X86.AddrIndexReg];
		let displacement = ref inst[address + X86.AddrDisp];
		if (!index.IsReg || index.Reg.IsValid || !displacement.IsConstantPool || (displacement.Offset != 0))
			return null;
		return mFunc.mConstantPool.mEntries[displacement.Index].mValue;
	}

	/// The size of the vector that an instruction computes.
	static int GetVectorWidth(MachineInstr inst)
	{
		switch (inst.mDesc.mOperands[0].mRegClass)
		{
		case X86RegClass.VR128, X86RegClass.VR128X: return 128;
		case X86RegClass.VR256, X86RegClass.VR256X: return 256;
		case X86RegClass.VR512: return 512;
		default: Runtime.FatalError("the result is not a vector");
		}
	}

	/// The operand index in the form of an instruction without a mask.
	static int GetSourceIndex(MachineInstr inst, int index)
	{
		if (!X86II.IsKMasked(inst.mDesc.mTSFlags))
			return index;
		// Skip mask operand, and passthru operand.
		return index + (X86II.IsKMergeMasked(inst.mDesc.mTSFlags) ? 2 : 1);
	}

	StringView GetOperandName(MachineInstr inst, int index) =>
		inst[index].IsReg ? mContext.mRegisterInfo.GetAsmName(inst[index].Reg.Physical) : "mem";

	/// source is the index of the first one behind the mask.
	void PrintDestination(MachineInstr inst, int source, String text)
	{
		text.Append(GetOperandName(inst, 0));
		// Handle AVX512 MASK/MASXZ write mask comments.
		// MASK: zmmX {%kY}
		// MASKZ: zmmX {%kY} {z}
		if (X86II.IsKMasked(inst.mDesc.mTSFlags))
		{
			text.Append(" {%", GetOperandName(inst, source - 1), "}");
			if (!X86II.IsKMergeMasked(inst.mDesc.mTSFlags))
				text.Append(" {z}");
		}
		text.Append(" = ");
	}

	void CommentShuffle(MachineInstr inst, int source1, int source2, List<int32> mask)
	{
		if (mask.IsEmpty)
			return;
		let text = scope String();
		PrintDestination(inst, source1, text);
		X86InstComments.PrintMask(text, GetOperandName(inst, source1), GetOperandName(inst, source2), mask);
		Comment(text);
	}

	static void PrintNumber(APInt value, String text, bool isZero)
	{
		if (value.Width <= 64)
		{
			(isZero ? 0 : value.ZExtValue).ToString(text);
			return;
		}
		// print multi-word constant as (w0,w1)
		text.Append('(');
		for (int i < (value.Width + 63) / 64)
		{
			if (i > 0)
				text.Append(',');
			(isZero ? 0 : value.GetWord(i)).ToString(text);
		}
		text.Append(')');
	}

	/// Prints the first bits of a constant, or as many zeros.
	static void PrintConstant(Constant constant, int bits, String text, bool isZero = false)
	{
		if (constant is UndefValue)
		{
			text.Append('u');
			return;
		}
		let type = constant.mType;
		if (type.IsVector && !(constant is ConstantAggregateZero) && !(constant is ConstantExpr))
		{
			let element = type.ElementType;
			let elementBits = (int)element.PrimitiveSizeInBits;
			// Upstream only knows the size of elements that are numbers.
			if ((elementBits == 0) || (bits % elementBits != 0))
			{
				text.Append('?');
				return;
			}
			let isPlain = IsData(constant);
			for (int i < Math.Min(bits / elementBits, (int)type.NumElements))
			{
				if (i != 0)
					text.Append(',');
				if (isPlain && !element.IsInteger && (element.mKind != .Half) && (element.mKind != .Float) && (element.mKind != .Double))
					text.Append('?');
				else
					PrintConstant(constant.GetElement(i), elementBits, text, isZero);
			}
			return;
		}
		if (let number = constant as ConstantInt)
			PrintNumber(number.mValue, text, isZero);
		else if (let number = constant as ConstantFP)
			// Force scientific notation to distinguish from integers.
			(isZero ? APFloat.Zero(number.mValue.mKind) : number.mValue).ToDecimalString(text, 0);
		else
			text.Append('?');
	}

	/// For instructions that load a scalar and fill the rest of the register with zeros.
	void CommentZeroUpperMove(MachineInstr inst, int bits)
	{
		let source = GetSourceIndex(inst, 1);
		let text = scope String();
		PrintDestination(inst, source, text);
		let constant = GetConstantFromPool(inst, source);
		if (constant != null)
		{
			text.Append('[');
			PrintConstant(constant, bits, text);
		}
		else
			text.Append("mem[0]");
		for (int i = 1; i < 128 / bits; i++)
		{
			text.Append(',');
			if (constant != null)
				PrintConstant(constant, bits, text, true);
			else
				text.Append("zero");
		}
		if (constant != null)
			text.Append(']');
		Comment(text);
	}

	/// For instructions that fill a register with copies of a constant.
	void CommentBroadcast(MachineInstr inst, int bits)
	{
		let source = GetSourceIndex(inst, 1);
		let constant = GetConstantFromPool(inst, source);
		if (constant == null)
			return;
		let text = scope String();
		PrintDestination(inst, source, text);
		text.Append('[');
		for (int i < GetVectorWidth(inst) / bits)
		{
			if (i != 0)
				text.Append(',');
			PrintConstant(constant, bits, text);
		}
		text.Append(']');
		Comment(text);
	}

	void CommentExtend(MachineInstr inst, int fromBits, int toBits, bool isSigned)
	{
		let source = GetSourceIndex(inst, 1);
		let constant = GetConstantFromPool(inst, source);
		let text = scope String();
		PrintDestination(inst, source, text);
		if ((constant != null) && IsData(constant) && ((int)constant.mType.ElementType.PrimitiveSizeInBits == fromBits))
		{
			text.Append('[');
			for (int i < (int)constant.mType.NumElements)
			{
				if (i != 0)
					text.Append(',');
				if (let number = constant.GetElement(i) as ConstantInt)
					PrintNumber(isSigned ? number.mValue.SExt(toBits) : number.mValue.ZExt(toBits), text, false);
				else
					text.Append('?');
			}
			text.Append(']');
		}
		else if (isSigned)
			return;
		else
		{
			// We didn't find a constant load, fallback to a shuffle mask decode.
			let mask = scope List<int32>();
			X86ShuffleDecode.DecodeZeroExtendMask(fromBits, toBits, GetVectorWidth(inst) / toBits, false, mask);
			X86InstComments.PrintMask(text, "mem", "", mask);
		}
		Comment(text);
	}

	protected override void EmitTargetComments(MachineInstr inst)
	{
		if (inst.Opcode <= TargetOpcode.GENERIC_OP_END)
			return;
		let name = X86InstName(mFunc.mInstrInfo.GetName(inst.Opcode));
		if (!name.mForm.EndsWith("rm") && (name.mForm != "rrm"))
			return;
		let source = GetSourceIndex(inst, 1);
		let mask = scope List<int32>();
		// Lower PSHUFB and VPERMILP normally but add a comment if we can find a constant shuffle mask. We won't be able to do this at the MC layer because
		// the mask isn't an immediate.
		switch (name.mBase)
		{
		case "PSHUFB":
			if (let constant = GetConstantFromPool(inst, source + 1))
			{
				X86ShuffleDecode.DecodePSHUFBMask(constant, GetVectorWidth(inst), mask);
				CommentShuffle(inst, source, source, mask);
			}
		case "PERMILPS", "PERMILPD":
			if (let constant = GetConstantFromPool(inst, source + 1))
			{
				X86ShuffleDecode.DecodeVPERMILPMask(constant, name.mBase.EndsWith('S') ? 32 : 64, GetVectorWidth(inst), mask);
				CommentShuffle(inst, source, source, mask);
			}
		case "PERMIL2PS", "PERMIL2PD":
			let control = ref inst[inst.NumOperands - 1];
			if (!control.IsImm)
				break;
			if (let constant = GetConstantFromPool(inst, 3))
			{
				X86ShuffleDecode.DecodeVPERMIL2PMask(constant, (.)control.Imm, name.mBase.EndsWith('S') ? 32 : 64, GetVectorWidth(inst), mask);
				CommentShuffle(inst, 1, 2, mask);
			}
		case "PPERM":
			if (name.mForm != "rrm")
				break;
			if (let constant = GetConstantFromPool(inst, 3))
			{
				X86ShuffleDecode.DecodeVPPERMMask(constant, GetVectorWidth(inst), mask);
				CommentShuffle(inst, 1, 2, mask);
			}
		case "MMX_MOVQ64":
			if (let number = GetConstantFromPool(inst, 1) as ConstantFP)
			{
				let text = scope String();
				PrintDestination(inst, 1, text);
				number.mValue.mBits.ToString(text..Append("0x"), 16, false);
				Comment(text);
			}
		case "PMADDUBSW", "PMADDWD", "PMULDQ", "PMULUDQ", "PMULLD", "PMULLQ", "PMULLW", "PMULHW", "PMULHUW", "PMULHRSW":
			if (let constant = GetConstantFromPool(inst, source + 1))
			{
				let text = scope String("[");
				PrintConstant(constant, GetVectorWidth(inst), text);
				Comment(text..Append(']'));
			}
		case "MOVSD", "MOVQI2PQI": CommentZeroUpperMove(inst, 64);
		case "MOVSS", "MOVDI2PDI": CommentZeroUpperMove(inst, 32);
		case "MOVSH": CommentZeroUpperMove(inst, 16);
		// For loads from a constant pool to a vector register, print the constant loaded.
		case "MOVAPD", "MOVAPS", "MOVUPD", "MOVUPS", "MOVDQA", "MOVDQU", "MOVDQA64", "MOVDQA32", "MOVDQU64", "MOVDQU32", "MOVDQU16", "MOVDQU8":
			CommentBroadcast(inst, GetVectorWidth(inst));
		case "BROADCASTF128", "BROADCASTI128", "BROADCASTF32X4", "BROADCASTI32X4", "BROADCASTF64X2", "BROADCASTI64X2": CommentBroadcast(inst, 128);
		case "BROADCASTF32X8", "BROADCASTI32X8", "BROADCASTF64X4", "BROADCASTI64X4": CommentBroadcast(inst, 256);
		// For broadcast loads from a constant pool to a vector register, repeatedly print the constant loaded.
		case "MOVDDUP":
			if (GetVectorWidth(inst) == 128)
				CommentBroadcast(inst, 64);
		case "PBROADCASTQ", "BROADCASTSD": CommentBroadcast(inst, 64);
		case "PBROADCASTD", "BROADCASTSS": CommentBroadcast(inst, 32);
		case "PBROADCASTW": CommentBroadcast(inst, 16);
		case "PBROADCASTB": CommentBroadcast(inst, 8);
		case "PMOVSXBD", "PMOVZXBD": CommentExtend(inst, 8, 32, name.mBase[4] == 'S');
		case "PMOVSXBQ", "PMOVZXBQ": CommentExtend(inst, 8, 64, name.mBase[4] == 'S');
		case "PMOVSXBW", "PMOVZXBW": CommentExtend(inst, 8, 16, name.mBase[4] == 'S');
		case "PMOVSXDQ", "PMOVZXDQ": CommentExtend(inst, 32, 64, name.mBase[4] == 'S');
		case "PMOVSXWD", "PMOVZXWD": CommentExtend(inst, 16, 32, name.mBase[4] == 'S');
		case "PMOVSXWQ", "PMOVZXWQ": CommentExtend(inst, 16, 64, name.mBase[4] == 'S');
		}
	}
}
