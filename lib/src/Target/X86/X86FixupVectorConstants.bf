// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FixupVectorConstants.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Makes vector constants in memory smaller, by loads that repeat, extend or fill up a shorter constant.
class X86FixupVectorConstants
{
	enum Method : uint8
	{
		/// The upper part is zero.
		case ZeroUpper, Splat, SignExtend, ZeroExtend;
	}

	struct Fixup : this(int opcode, int count, int bits, Method method);

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly X86Subtarget mFeatures;
	readonly MCSchedModel mModel;
	readonly bool mIsForSize;

	this(MachineFunction func)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mFeatures = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		mModel = func.mSubtarget.SchedModel;
		mIsForSize = func.mSource.HasOptSize;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let pass = scope X86FixupVectorConstants(func);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				pass.Visit(inst);
		}
	}

	// Constants

	/// The value of all elements that are defined, if it is the same one. Instruction selection only makes undefined elements, not poison.
	static Constant GetSplat(Constant value)
	{
		Constant splat = null;
		for (int i < value.NumOperands)
		{
			let element = (Constant)value.GetOperand(i);
			if (element is UndefValue)
				continue;
			if ((splat != null) && (splat != element))
				return null;
			splat = element;
		}
		return splat;
	}

	/// The bits of a constant, with zeros for undefined ones, or null if it does not consist of numbers.
	static APInt? GetBits(Constant value)
	{
		let width = value.mType.PrimitiveSizeInBits;
		if (value is UndefValue)
			return APInt.Zero(width);
		if (let number = value as ConstantInt)
			return number.mValue;
		if (let number = value as ConstantFP)
			return number.mValue.mBits;
		if (!(value is ConstantAggregate) || !value.mType.IsVector)
			return null;
		if (let splat = GetSplat(value))
		{
			if (let bits = GetBits(splat))
				return APInt.Splat(width, bits);
		}
		var result = APInt.Zero(width);
		let count = value.NumOperands;
		for (int i < count)
		{
			let bits = GetBits((Constant)value.GetOperand(i));
			if (bits == null)
				return null;
			result.InsertBits(bits.Value, i * bits.Value.Width);
		}
		return result;
	}

	/// The shortest value of a width that gives the constant when it is repeated, whatever undefined elements become.
	static APInt? GetSplatBits(Constant value, int width)
	{
		if (let bits = GetBits(value))
		{
			let first = bits.Trunc(width);
			if (APInt.Splat(bits.Width, first) == bits)
				return first;
		}
		let elementWidth = value.mType.ScalarSizeInBits;
		if (!(value is ConstantAggregate) || (elementWidth == 0) || ((width % elementWidth) != 0))
			return null;
		let sequence = scope Constant[width / elementWidth];
		for (int i < value.NumOperands)
		{
			let element = (Constant)value.GetOperand(i);
			if (element is UndefValue)
				continue;
			var known = ref sequence[i % sequence.Count];
			if ((known != null) && (known != element))
				return null;
			known = element;
		}
		var result = APInt.Zero(width);
		for (int i < sequence.Count)
		{
			if (sequence[i] == null)
				continue;
			let bits = GetBits(sequence[i]);
			if (bits == null)
				return null;
			result.InsertBits(bits.Value, i * elementWidth);
		}
		return result;
	}

	/// A vector of the bits, whose elements have the type if that has the width.
	static Constant Build(IRType type, APInt bits, int width)
	{
		let context = type.mContext;
		let count = bits.Width / width;
		let element = (type.IsFloatingPoint && (type.PrimitiveSizeInBits == width)) ? type : context.GetInt((.)width);
		let elements = scope Constant[count];
		for (int i < count)
		{
			let part = bits.Extract(width, i * width);
			elements[i] = (element == type) && type.IsFloatingPoint ? context.GetFP(type, .(type.FloatKind, part)) : Constant.IntegerValue(element, part);
		}
		return context.GetAggregate(context.GetVector(element, (uint64)count), elements);
	}

	/// The shorter constant for a register of a width, or null.
	static Constant Shorten(Constant value, int width, Fixup fixup)
	{
		let scalar = value.mType.ScalarType;
		let scalarWidth = scalar.PrimitiveSizeInBits;
		if (fixup.method == .Splat)
		{
			let splat = GetSplatBits(value, fixup.bits);
			if (splat == null)
				return null;
			let elementWidth = Math.Min(scalarWidth, fixup.bits);
			return Build(scalar, splat.Value, ((elementWidth == 8) || (elementWidth == 16) || (elementWidth == 32)) ? elementWidth : 64);
		}

		if ((fixup.method == .ZeroUpper) && (width <= fixup.bits))
			return null;
		let found = GetBits(value);
		if (found == null)
			return null;
		let bits = found.Value.ZExtOrTrunc(width);
		if (fixup.method == .ZeroUpper)
		{
			if (bits.ActiveBits > fixup.bits)
				return null;
			if ((fixup.bits > scalarWidth) && ((fixup.bits % scalarWidth) == 0))
				return Build(scalar, bits, scalarWidth);
			return Constant.IntegerValue(scalar.mContext.GetInt((.)fixup.bits), bits.ZExtOrTrunc(fixup.bits));
		}
		let elementWidth = width / fixup.count;
		var narrow = APInt.Zero(fixup.count * fixup.bits);
		for (int i < fixup.count)
		{
			let element = bits.Extract(elementWidth, i * elementWidth);
			if (((fixup.method == .SignExtend) ? element.SignificantBits : element.ActiveBits) > fixup.bits)
				return null;
			narrow.InsertBits(element.Trunc(fixup.bits), i * fixup.bits);
		}
		return Build(scalar, narrow, fixup.bits);
	}

	// Instructions

	/// The constant that an address refers to, or null.
	Constant GetConstant(MachineInstr inst, int address)
	{
		let index = ref inst[address + X86.AddrIndexReg];
		let offset = ref inst[address + X86.AddrDisp];
		if (!index.IsReg || index.Reg.IsValid || !offset.IsConstantPool || (offset.Offset != 0))
			return null;
		return mFunc.mConstantPool.mEntries[offset.Index].mValue;
	}

	/// Whether an instruction is not slower, although a smaller constant may take a cycle more.
	bool IsGood(MachineInstr inst, Fixup fixup, int width)
	{
		if (mIsForSize || !mModel.HasClasses)
			return true;
		let oldClass = mModel.mOpcodeClasses[inst.Opcode], newClass = mModel.mOpcodeClasses[fixup.opcode];
		let oldThroughput = mModel.GetReciprocalThroughput(oldClass), newThroughput = mModel.GetReciprocalThroughput(newClass);
		if (oldThroughput != newThroughput)
			return newThroughput < oldThroughput;
		let tolerance = (width - fixup.count * fixup.bits + 127) / 128;
		let oldLatency = mModel.GetLatency(oldClass), newLatency = mModel.GetLatency(newClass);
		return (oldLatency == newLatency) || (newLatency < oldLatency + tolerance);
	}

	/// Uses the first replacement that is possible. Those without an opcode are left out. The width is that of the constant if it is 0.
	bool Replace(MachineInstr inst, int address, int givenWidth, params Span<Fixup> fixups)
	{
		let value = GetConstant(inst, address);
		if (value == null)
			return false;
		let width = (givenWidth != 0) ? givenWidth : value.mType.PrimitiveSizeInBits;
		for (let fixup in fixups)
		{
			if ((fixup.opcode == 0) || !IsGood(inst, fixup, width))
				continue;
			let shorter = Shorten(value, width, fixup);
			if (shorter == null)
				continue;
			let index = mFunc.mConstantPool.GetIndex(shorter, (uint64)fixup.bits / 8);
			inst.mDesc = mInstrInfo.Get(fixup.opcode);
			inst[address + X86.AddrDisp].Index = index;
			return true;
		}
		return false;
	}

	bool ReplaceByBroadcast(MachineInstr inst, int opcode, int bits) =>
		X86FoldTables.FindBroadcastBySize(opcode, bits, let entry) && Replace(inst, entry.Index, 0, .(entry.mOpcode, 1, bits, .Splat));

	bool Visit(MachineInstr inst)
	{
		let hasAVX2 = mFeatures.HasAVX2, hasBWI = mFeatures.HasBWI;
		// Integer loads may serve floats if changing the domain costs nothing.
		let isAnyDomain = mFeatures.HasAVX512 || mFeatures.HasNoDomainDelayMov;
		switch (inst.Opcode)
		{
		case X86.MOVAPDrm, X86.MOVAPSrm, X86.MOVUPDrm, X86.MOVUPSrm:
			return Replace(inst, 1, 128,
				.(X86.MOVSSrm, 1, 32, .ZeroUpper), .(mFeatures.HasSSE2 ? X86.MOVSDrm : 0, 1, 64, .ZeroUpper));
		case X86.VMOVAPDrm, X86.VMOVAPSrm, X86.VMOVUPDrm, X86.VMOVUPSrm:
			return Replace(inst, 1, 128,
				.(isAnyDomain ? X86.VPMOVSXBQrm : 0, 2, 8, .SignExtend), .(isAnyDomain ? X86.VPMOVZXBQrm : 0, 2, 8, .ZeroExtend),
				.(X86.VMOVSSrm, 1, 32, .ZeroUpper), .(X86.VBROADCASTSSrm, 1, 32, .Splat), .(isAnyDomain ? X86.VPMOVSXBDrm : 0, 4, 8, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXBDrm : 0, 4, 8, .ZeroExtend), .(isAnyDomain ? X86.VPMOVSXWQrm : 0, 2, 16, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXWQrm : 0, 2, 16, .ZeroExtend), .(X86.VMOVSDrm, 1, 64, .ZeroUpper), .(X86.VMOVDDUPrm, 1, 64, .Splat),
				.(isAnyDomain ? X86.VPMOVSXWDrm : 0, 4, 16, .SignExtend), .(isAnyDomain ? X86.VPMOVZXWDrm : 0, 4, 16, .ZeroExtend),
				.(isAnyDomain ? X86.VPMOVSXDQrm : 0, 2, 32, .SignExtend), .(isAnyDomain ? X86.VPMOVZXDQrm : 0, 2, 32, .ZeroExtend));
		case X86.VMOVAPDYrm, X86.VMOVAPSYrm, X86.VMOVUPDYrm, X86.VMOVUPSYrm:
			return Replace(inst, 1, 256,
				.(X86.VBROADCASTSSYrm, 1, 32, .Splat), .(hasAVX2 && isAnyDomain ? X86.VPMOVSXBQYrm : 0, 4, 8, .SignExtend),
				.(hasAVX2 && isAnyDomain ? X86.VPMOVZXBQYrm : 0, 4, 8, .ZeroExtend), .(X86.VBROADCASTSDYrm, 1, 64, .Splat),
				.(hasAVX2 && isAnyDomain ? X86.VPMOVSXBDYrm : 0, 8, 8, .SignExtend), .(hasAVX2 && isAnyDomain ? X86.VPMOVZXBDYrm : 0, 8, 8, .ZeroExtend),
				.(hasAVX2 && isAnyDomain ? X86.VPMOVSXWQYrm : 0, 4, 16, .SignExtend), .(hasAVX2 && isAnyDomain ? X86.VPMOVZXWQYrm : 0, 4, 16, .ZeroExtend),
				.(X86.VBROADCASTF128rm, 1, 128, .Splat), .(hasAVX2 && isAnyDomain ? X86.VPMOVSXWDYrm : 0, 8, 16, .SignExtend),
				.(hasAVX2 && isAnyDomain ? X86.VPMOVZXWDYrm : 0, 8, 16, .ZeroExtend), .(hasAVX2 && isAnyDomain ? X86.VPMOVSXDQYrm : 0, 4, 32, .SignExtend),
				.(hasAVX2 && isAnyDomain ? X86.VPMOVZXDQYrm : 0, 4, 32, .ZeroExtend));
		case X86.VMOVAPDZ128rm, X86.VMOVAPSZ128rm, X86.VMOVUPDZ128rm, X86.VMOVUPSZ128rm:
			return Replace(inst, 1, 128,
				.(isAnyDomain ? X86.VPMOVSXBQZ128rm : 0, 2, 8, .SignExtend), .(isAnyDomain ? X86.VPMOVZXBQZ128rm : 0, 2, 8, .ZeroExtend),
				.(X86.VMOVSSZrm, 1, 32, .ZeroUpper), .(X86.VBROADCASTSSZ128rm, 1, 32, .Splat), .(isAnyDomain ? X86.VPMOVSXBDZ128rm : 0, 4, 8, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXBDZ128rm : 0, 4, 8, .ZeroExtend), .(isAnyDomain ? X86.VPMOVSXWQZ128rm : 0, 2, 16, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXWQZ128rm : 0, 2, 16, .ZeroExtend), .(X86.VMOVSDZrm, 1, 64, .ZeroUpper), .(X86.VMOVDDUPZ128rm, 1, 64, .Splat),
				.(isAnyDomain ? X86.VPMOVSXWDZ128rm : 0, 4, 16, .SignExtend), .(isAnyDomain ? X86.VPMOVZXWDZ128rm : 0, 4, 16, .ZeroExtend),
				.(isAnyDomain ? X86.VPMOVSXDQZ128rm : 0, 2, 32, .SignExtend), .(isAnyDomain ? X86.VPMOVZXDQZ128rm : 0, 2, 32, .ZeroExtend));
		case X86.VMOVAPDZ256rm, X86.VMOVAPSZ256rm, X86.VMOVUPDZ256rm, X86.VMOVUPSZ256rm:
			return Replace(inst, 1, 256,
				.(X86.VBROADCASTSSZ256rm, 1, 32, .Splat), .(isAnyDomain ? X86.VPMOVSXBQZ256rm : 0, 4, 8, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXBQZ256rm : 0, 4, 8, .ZeroExtend), .(X86.VBROADCASTSDZ256rm, 1, 64, .Splat),
				.(isAnyDomain ? X86.VPMOVSXBDZ256rm : 0, 8, 8, .SignExtend), .(isAnyDomain ? X86.VPMOVZXBDZ256rm : 0, 8, 8, .ZeroExtend),
				.(isAnyDomain ? X86.VPMOVSXWQZ256rm : 0, 4, 16, .SignExtend), .(isAnyDomain ? X86.VPMOVZXWQZ256rm : 0, 4, 16, .ZeroExtend),
				.(X86.VBROADCASTF32X4Z256rm, 1, 128, .Splat), .(isAnyDomain ? X86.VPMOVSXWDZ256rm : 0, 8, 16, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXWDZ256rm : 0, 8, 16, .ZeroExtend), .(isAnyDomain ? X86.VPMOVSXDQZ256rm : 0, 4, 32, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXDQZ256rm : 0, 4, 32, .ZeroExtend));
		case X86.VMOVAPDZrm, X86.VMOVAPSZrm, X86.VMOVUPDZrm, X86.VMOVUPSZrm:
			return Replace(inst, 1, 512,
				.(X86.VBROADCASTSSZrm, 1, 32, .Splat), .(X86.VBROADCASTSDZrm, 1, 64, .Splat), .(isAnyDomain ? X86.VPMOVSXBQZrm : 0, 8, 8, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXBQZrm : 0, 8, 8, .ZeroExtend), .(X86.VBROADCASTF32X4Zrm, 1, 128, .Splat),
				.(isAnyDomain ? X86.VPMOVSXBDZrm : 0, 16, 8, .SignExtend), .(isAnyDomain ? X86.VPMOVZXBDZrm : 0, 16, 8, .ZeroExtend),
				.(isAnyDomain ? X86.VPMOVSXWQZrm : 0, 8, 16, .SignExtend), .(isAnyDomain ? X86.VPMOVZXWQZrm : 0, 8, 16, .ZeroExtend),
				.(X86.VBROADCASTF64X4Zrm, 1, 256, .Splat), .(isAnyDomain ? X86.VPMOVSXWDZrm : 0, 16, 16, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXWDZrm : 0, 16, 16, .ZeroExtend), .(isAnyDomain ? X86.VPMOVSXDQZrm : 0, 8, 32, .SignExtend),
				.(isAnyDomain ? X86.VPMOVZXDQZrm : 0, 8, 32, .ZeroExtend));
		case X86.MOVDQArm, X86.MOVDQUrm:
			return Replace(inst, 1, 128,
				.(mFeatures.HasSSE41 ? X86.PMOVSXBQrm : 0, 2, 8, .SignExtend), .(mFeatures.HasSSE41 ? X86.PMOVZXBQrm : 0, 2, 8, .ZeroExtend),
				.(X86.MOVDI2PDIrm, 1, 32, .ZeroUpper), .(mFeatures.HasSSE41 ? X86.PMOVSXBDrm : 0, 4, 8, .SignExtend),
				.(mFeatures.HasSSE41 ? X86.PMOVZXBDrm : 0, 4, 8, .ZeroExtend), .(mFeatures.HasSSE41 ? X86.PMOVSXWQrm : 0, 2, 16, .SignExtend),
				.(mFeatures.HasSSE41 ? X86.PMOVZXWQrm : 0, 2, 16, .ZeroExtend), .(X86.MOVQI2PQIrm, 1, 64, .ZeroUpper),
				.(mFeatures.HasSSE41 ? X86.PMOVSXBWrm : 0, 8, 8, .SignExtend), .(mFeatures.HasSSE41 ? X86.PMOVZXBWrm : 0, 8, 8, .ZeroExtend),
				.(mFeatures.HasSSE41 ? X86.PMOVSXWDrm : 0, 4, 16, .SignExtend), .(mFeatures.HasSSE41 ? X86.PMOVZXWDrm : 0, 4, 16, .ZeroExtend),
				.(mFeatures.HasSSE41 ? X86.PMOVSXDQrm : 0, 2, 32, .SignExtend), .(mFeatures.HasSSE41 ? X86.PMOVZXDQrm : 0, 2, 32, .ZeroExtend));
		case X86.VMOVDQArm, X86.VMOVDQUrm:
			return Replace(inst, 1, 128,
				.(hasAVX2 ? X86.VPBROADCASTBrm : 0, 1, 8, .Splat), .(hasAVX2 ? X86.VPBROADCASTWrm : 0, 1, 16, .Splat), .(X86.VPMOVSXBQrm, 2, 8, .SignExtend),
				.(X86.VPMOVZXBQrm, 2, 8, .ZeroExtend), .(X86.VMOVDI2PDIrm, 1, 32, .ZeroUpper),
				.(hasAVX2 ? X86.VPBROADCASTDrm : X86.VBROADCASTSSrm, 1, 32, .Splat), .(X86.VPMOVSXBDrm, 4, 8, .SignExtend),
				.(X86.VPMOVZXBDrm, 4, 8, .ZeroExtend), .(X86.VPMOVSXWQrm, 2, 16, .SignExtend), .(X86.VPMOVZXWQrm, 2, 16, .ZeroExtend),
				.(X86.VMOVQI2PQIrm, 1, 64, .ZeroUpper), .(hasAVX2 ? X86.VPBROADCASTQrm : X86.VMOVDDUPrm, 1, 64, .Splat),
				.(X86.VPMOVSXBWrm, 8, 8, .SignExtend), .(X86.VPMOVZXBWrm, 8, 8, .ZeroExtend), .(X86.VPMOVSXWDrm, 4, 16, .SignExtend),
				.(X86.VPMOVZXWDrm, 4, 16, .ZeroExtend), .(X86.VPMOVSXDQrm, 2, 32, .SignExtend), .(X86.VPMOVZXDQrm, 2, 32, .ZeroExtend));
		case X86.VMOVDQAYrm, X86.VMOVDQUYrm:
			return Replace(inst, 1, 256,
				.(hasAVX2 ? X86.VPBROADCASTBYrm : 0, 1, 8, .Splat), .(hasAVX2 ? X86.VPBROADCASTWYrm : 0, 1, 16, .Splat),
				.(hasAVX2 ? X86.VPBROADCASTDYrm : X86.VBROADCASTSSYrm, 1, 32, .Splat), .(hasAVX2 ? X86.VPMOVSXBQYrm : 0, 4, 8, .SignExtend),
				.(hasAVX2 ? X86.VPMOVZXBQYrm : 0, 4, 8, .ZeroExtend), .(hasAVX2 ? X86.VPBROADCASTQYrm : X86.VBROADCASTSDYrm, 1, 64, .Splat),
				.(hasAVX2 ? X86.VPMOVSXBDYrm : 0, 8, 8, .SignExtend), .(hasAVX2 ? X86.VPMOVZXBDYrm : 0, 8, 8, .ZeroExtend),
				.(hasAVX2 ? X86.VPMOVSXWQYrm : 0, 4, 16, .SignExtend), .(hasAVX2 ? X86.VPMOVZXWQYrm : 0, 4, 16, .ZeroExtend),
				.(hasAVX2 ? X86.VBROADCASTI128rm : X86.VBROADCASTF128rm, 1, 128, .Splat), .(hasAVX2 ? X86.VPMOVSXBWYrm : 0, 16, 8, .SignExtend),
				.(hasAVX2 ? X86.VPMOVZXBWYrm : 0, 16, 8, .ZeroExtend), .(hasAVX2 ? X86.VPMOVSXWDYrm : 0, 8, 16, .SignExtend),
				.(hasAVX2 ? X86.VPMOVZXWDYrm : 0, 8, 16, .ZeroExtend), .(hasAVX2 ? X86.VPMOVSXDQYrm : 0, 4, 32, .SignExtend),
				.(hasAVX2 ? X86.VPMOVZXDQYrm : 0, 4, 32, .ZeroExtend));
		case X86.VMOVDQA32Z128rm, X86.VMOVDQA64Z128rm, X86.VMOVDQU32Z128rm, X86.VMOVDQU64Z128rm:
			return Replace(inst, 1, 128,
				.(hasBWI ? X86.VPBROADCASTBZ128rm : 0, 1, 8, .Splat), .(hasBWI ? X86.VPBROADCASTWZ128rm : 0, 1, 16, .Splat),
				.(X86.VPMOVSXBQZ128rm, 2, 8, .SignExtend), .(X86.VPMOVZXBQZ128rm, 2, 8, .ZeroExtend), .(X86.VMOVDI2PDIZrm, 1, 32, .ZeroUpper),
				.(X86.VPBROADCASTDZ128rm, 1, 32, .Splat), .(X86.VPMOVSXBDZ128rm, 4, 8, .SignExtend), .(X86.VPMOVZXBDZ128rm, 4, 8, .ZeroExtend),
				.(X86.VPMOVSXWQZ128rm, 2, 16, .SignExtend), .(X86.VPMOVZXWQZ128rm, 2, 16, .ZeroExtend), .(X86.VMOVQI2PQIZrm, 1, 64, .ZeroUpper),
				.(X86.VPBROADCASTQZ128rm, 1, 64, .Splat), .(hasBWI ? X86.VPMOVSXBWZ128rm : 0, 8, 8, .SignExtend),
				.(hasBWI ? X86.VPMOVZXBWZ128rm : 0, 8, 8, .ZeroExtend), .(X86.VPMOVSXWDZ128rm, 4, 16, .SignExtend),
				.(X86.VPMOVZXWDZ128rm, 4, 16, .ZeroExtend), .(X86.VPMOVSXDQZ128rm, 2, 32, .SignExtend), .(X86.VPMOVZXDQZ128rm, 2, 32, .ZeroExtend));
		case X86.VMOVDQA32Z256rm, X86.VMOVDQA64Z256rm, X86.VMOVDQU32Z256rm, X86.VMOVDQU64Z256rm:
			return Replace(inst, 1, 256,
				.(hasBWI ? X86.VPBROADCASTBZ256rm : 0, 1, 8, .Splat), .(hasBWI ? X86.VPBROADCASTWZ256rm : 0, 1, 16, .Splat),
				.(X86.VPBROADCASTDZ256rm, 1, 32, .Splat), .(X86.VPMOVSXBQZ256rm, 4, 8, .SignExtend), .(X86.VPMOVZXBQZ256rm, 4, 8, .ZeroExtend),
				.(X86.VPBROADCASTQZ256rm, 1, 64, .Splat), .(X86.VPMOVSXBDZ256rm, 8, 8, .SignExtend), .(X86.VPMOVZXBDZ256rm, 8, 8, .ZeroExtend),
				.(X86.VPMOVSXWQZ256rm, 4, 16, .SignExtend), .(X86.VPMOVZXWQZ256rm, 4, 16, .ZeroExtend), .(X86.VBROADCASTI32X4Z256rm, 1, 128, .Splat),
				.(hasBWI ? X86.VPMOVSXBWZ256rm : 0, 16, 8, .SignExtend), .(hasBWI ? X86.VPMOVZXBWZ256rm : 0, 16, 8, .ZeroExtend),
				.(X86.VPMOVSXWDZ256rm, 8, 16, .SignExtend), .(X86.VPMOVZXWDZ256rm, 8, 16, .ZeroExtend), .(X86.VPMOVSXDQZ256rm, 4, 32, .SignExtend),
				.(X86.VPMOVZXDQZ256rm, 4, 32, .ZeroExtend));
		case X86.VMOVDQA32Zrm, X86.VMOVDQA64Zrm, X86.VMOVDQU32Zrm, X86.VMOVDQU64Zrm:
			return Replace(inst, 1, 512,
				.(hasBWI ? X86.VPBROADCASTBZrm : 0, 1, 8, .Splat), .(hasBWI ? X86.VPBROADCASTWZrm : 0, 1, 16, .Splat), .(X86.VPBROADCASTDZrm, 1, 32, .Splat),
				.(X86.VPBROADCASTQZrm, 1, 64, .Splat), .(X86.VPMOVSXBQZrm, 8, 8, .SignExtend), .(X86.VPMOVZXBQZrm, 8, 8, .ZeroExtend),
				.(X86.VBROADCASTI32X4Zrm, 1, 128, .Splat), .(X86.VPMOVSXBDZrm, 16, 8, .SignExtend), .(X86.VPMOVZXBDZrm, 16, 8, .ZeroExtend),
				.(X86.VPMOVSXWQZrm, 8, 16, .SignExtend), .(X86.VPMOVZXWQZrm, 8, 16, .ZeroExtend), .(X86.VBROADCASTI64X4Zrm, 1, 256, .Splat),
				.(hasBWI ? X86.VPMOVSXBWZrm : 0, 32, 8, .SignExtend), .(hasBWI ? X86.VPMOVZXBWZrm : 0, 32, 8, .ZeroExtend),
				.(X86.VPMOVSXWDZrm, 16, 16, .SignExtend), .(X86.VPMOVZXWDZrm, 16, 16, .ZeroExtend), .(X86.VPMOVSXDQZrm, 8, 32, .SignExtend),
				.(X86.VPMOVZXDQZrm, 8, 32, .ZeroExtend));
		default:
		}

		if ((inst.mDesc.mTSFlags & X86II.EncodingMask) == X86II.EVEX)
			return ReplaceByBroadcast(inst, inst.Opcode, 32) || ReplaceByBroadcast(inst, inst.Opcode, 64);
		// Bitwise operations have been replaced by shorter ones although only the longer encoding has broadcasts.
		if (mFeatures.HasVLX && !mFeatures.HasDQI)
		{
			int wide32, wide64;
			switch (inst.Opcode)
			{
			case X86.VANDPDrm, X86.VANDPSrm, X86.VPANDrm: (wide32, wide64) = (X86.VPANDDZ128rm, X86.VPANDQZ128rm);
			case X86.VANDPDYrm, X86.VANDPSYrm, X86.VPANDYrm: (wide32, wide64) = (X86.VPANDDZ256rm, X86.VPANDQZ256rm);
			case X86.VANDNPDrm, X86.VANDNPSrm, X86.VPANDNrm: (wide32, wide64) = (X86.VPANDNDZ128rm, X86.VPANDNQZ128rm);
			case X86.VANDNPDYrm, X86.VANDNPSYrm, X86.VPANDNYrm: (wide32, wide64) = (X86.VPANDNDZ256rm, X86.VPANDNQZ256rm);
			case X86.VORPDrm, X86.VORPSrm, X86.VPORrm: (wide32, wide64) = (X86.VPORDZ128rm, X86.VPORQZ128rm);
			case X86.VORPDYrm, X86.VORPSYrm, X86.VPORYrm: (wide32, wide64) = (X86.VPORDZ256rm, X86.VPORQZ256rm);
			case X86.VXORPDrm, X86.VXORPSrm, X86.VPXORrm: (wide32, wide64) = (X86.VPXORDZ128rm, X86.VPXORQZ128rm);
			case X86.VXORPDYrm, X86.VXORPSYrm, X86.VPXORYrm: (wide32, wide64) = (X86.VPXORDZ256rm, X86.VPXORQZ256rm);
			default: return false;
			}
			return ReplaceByBroadcast(inst, wide32, 32) || ReplaceByBroadcast(inst, wide64, 64);
		}
		return false;
	}
}
