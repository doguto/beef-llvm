// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the predicates in X86GenGlobalISel.inc, which is made from llvm/lib/Target/X86/*.td; see scripts/gen/x86_globalisel.py
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86InstructionSelector
{
	const String cMatchTable = Compiler.ReadText("data/x86-global-isel.txt");

	static uint8[] DecodeTable() => X86DAGToDAGISel.DecodeTable(cMatchTable);

	protected override bool HasFeatures(int set)
	{
		for (int i = set * cFeatureSetSize; i < (set + 1) * cFeatureSetSize; i++)
		{
			if ((sFeatureSets[i] != 255) && !mFeatures[sFeatureSets[i]])
				return false;
		}
		return true;
	}

	protected override bool TestImmediate(int predicate, int64 value)
	{
		switch (predicate)
		{
		// AndMask64
		case 1: return MathExtras.IsMask((uint64)value) && !MathExtras.IsUIntN(32, (uint64)value);
		// BTCBTSMask64
		case 2: return !MathExtras.IsIntN(32, value) && MathExtras.IsPowerOf2((uint64)value);
		// BTRMask64
		case 3: return !MathExtras.IsUIntN(32, (uint64)value) && !MathExtras.IsIntN(32, value) && MathExtras.IsPowerOf2(~(uint64)value);
		// i16immSExt8, i32immSExt8, i64immSExt8
		case 4, 5, 6: return MathExtras.IsIntN(8, value);
		// i64immSExt32, i64timmSExt32
		case 7, 10: return MathExtras.IsIntN(32, value);
		// i64immZExt32
		case 8: return MathExtras.IsUIntN(32, (uint64)value);
		// i64immZExt32SExt8
		case 9: return MathExtras.IsUIntN(32, (uint64)value) && MathExtras.IsIntN(8, (int32)value);
		// immff00_ffff
		case 11: return (value >= 0xff00) && (value <= 0xffff);
		default: Runtime.FatalError("unknown predicate");
		}
	}

	protected override bool TestImmediate(int predicate, APFloat value)
	{
		switch (predicate)
		{
		// fpimm0
		case 1: return value.IsExactlyValue(0);
		// fpimm1
		case 2: return value.IsExactlyValue(1);
		// fpimmneg0
		case 3: return value.IsExactlyValue(-0.0);
		// fpimmneg1
		case 4: return value.IsExactlyValue(-1);
		default: Runtime.FatalError("unknown predicate");
		}
	}

	protected override bool TestInstr(int predicate, MachineInstr inst)
	{
		if (predicate == 7)
			return inst.HasFlag(.Disjoint);
		if (predicate == 3)
			return true;
		let memory = inst.MemOperands[0];
		switch (predicate)
		{
		// alignedload, alignedstore
		case 1, 2: return memory.Align >= (uint64)memory.mType.Bytes;
		// loadi8
		case 4: return inst.Opcode == TargetOpcode.G_LOAD;
		// loadi16, loadi32
		case 5, 6:
			// Reads as much as the result has, or could read more.
			if (memory.mType.Bytes * 8 == mRegInfo.GetType(inst[0].Reg).Bits)
				return true;
			let bytes = (predicate == 5) ? 2 : 4;
			return (memory.Align >= (uint64)bytes) && !memory.IsAtomic && !memory.IsVolatile;
		default: Runtime.FatalError("unknown predicate");
		}
	}
}
