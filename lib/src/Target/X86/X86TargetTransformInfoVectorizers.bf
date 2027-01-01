// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetTransformInfo.cpp (what the SLP vectorizer and the load store vectorizer ask)
using System;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TTIImpl
{
	public override int GetNumberOfRegisters(bool ofVectors, IRType scalar = null)
	{
		if (ofVectors && !Has(.SSE1))
			return 0;
		if (!mSubtarget.Is64Bit)
			return 8;
		let isGeneral = !ofVectors && ((scalar == null) || !scalar.IsFloatingPoint);
		return Has(isGeneral ? .EGPR : .AVX512) ? 32 : 16;
	}

	// movddup
	public override bool IsLegalBroadcastLoad(IRType element, int count) => Has(.SSE3) && (count == 2) && (element == element.mContext.DoubleType);

	/// ADDSUBPS and ADDSUBPD
	public override bool IsLegalAltInstr(IRType vector, Opcode opcode0, Opcode opcode1, BitVector mask)
	{
		let count = CountOf(vector);
		if (!MathExtras.IsPowerOf2((uint64)count))
			return false;
		// We expect FSub for even lanes and FAdd for odd lanes.
		for (int lane < count)
		{
			if ((mask[lane] ? opcode1 : opcode0) != ((lane % 2 == 0) ? .FSub : .FAdd))
				return false;
		}
		let context = vector.mContext;
		return Has(.SSE3) && (((vector.ElementType == context.FloatType) && (count % 4 == 0)) ||
			((vector.ElementType == context.DoubleType) && (count % 2 == 0)));
	}

	public override int GetStoreMinimumVF(int factor, IRType memoryElement, IRType valueElement) =>
		(Has(.F16C) && (memoryElement.mKind == .Half)) ? 4 : base.GetStoreMinimumVF(factor, memoryElement, valueElement);

	public override InstructionCost GetPointersChainCost(Span<Value> pointers, Value start, PointersChainInfo info, IRType accessType, TargetCostKind kind)
	{
		// If all the pointers have known stride all the differences are translated into constants. X86 memory addressing allows encoding it into
		// displacement. So we just need to take the base GEP cost.
		if (info.mIsSameBase && info.mIsKnownStride)
			return (start is GetElementPtrInst) ? GetChainGEPCost((.)start, null, kind) : cFree;
		return base.GetPointersChainCost(pointers, start, info, accessType, kind);
	}

	public override bool PreferAlternateOpcodeVectorization => false;
	public override int GetLoadStoreVecRegBitWidth(int addressSpace) => VectorRegisterBitWidth;
}
