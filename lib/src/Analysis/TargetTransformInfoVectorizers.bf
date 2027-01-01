// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/TargetTransformInfoImpl.h (what the SLP vectorizer and the load store vectorizer ask)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// Describes the values that are pointers of a chain of accesses.
struct PointersChainInfo
{
	/// All the GEPs in a set have same base address.
	public bool mIsSameBase;
	/// True if distance between any two neighbouring pointers is a known value.
	public bool mIsKnownStride;

	public this(bool isSameBase, bool isKnownStride)
	{
		mIsSameBase = isSameBase;
		mIsKnownStride = isKnownStride;
	}

	public static Self KnownStride => .(true, true);
	public static Self UnknownStride => .(true, false);
}

extension TargetTransformInfo
{
	/// The number of legal registers that a type takes.
	public virtual int GetNumberOfParts(IRType type) => 1;
	public virtual bool IsLegalStridedLoadStore(IRType type, uint64 align) => false;
	public virtual bool IsLegalInterleavedAccessType(IRType type, int factor, uint64 align, int addressSpace) => false;
	/// A load of an element together with its broadcast.
	public virtual bool IsLegalBroadcastLoad(IRType element, int count) => false;
	/// One instruction does both operations, each in the lanes that the mask has.
	public virtual bool IsLegalAltInstr(IRType vector, Opcode opcode0, Opcode opcode1, BitVector mask) => false;
	public virtual InstructionCost GetAltInstrCost(IRType vector, Opcode opcode0, Opcode opcode1, BitVector mask, TargetCostKind kind) =>
		IsLegalAltInstr(vector, opcode0, opcode1, mask) ? cBasic : .Invalid;
	public virtual bool IsFPVectorizationPotentiallyUnsafe => false;
	public virtual bool PreferAlternateOpcodeVectorization => true;
	public virtual int GetStoreMinimumVF(int factor, IRType memoryElement, IRType valueElement) => factor;
	/// 0 means no limit.
	public virtual int GetMaximumVF(int elementWidth, Opcode opcode) => 0;
	public virtual int GetNumberOfRegisters(bool ofVectors, IRType scalar = null) => 8;
	public virtual InstructionCost GetCallInstrCost(IRFunction func, IRType type, Span<IRType> arguments, TargetCostKind kind) => 1;
	public virtual InstructionCost GetExtractWithExtendCost(Opcode opcode, IRType to, IRType vector, int index, TargetCostKind kind) => 1;
	/// The id is that of the intrinsic for two operands.
	public virtual InstructionCost GetMinMaxReductionCost(IntrinsicID id, IRType type, InstFlags flags, TargetCostKind kind) => 1;
	/// Of accesses by an intrinsic with this data type.
	public virtual InstructionCost GetMemIntrinsicInstrCost(IntrinsicID id, IRType type, Value pointer, bool hasVariableMask, uint64 alignment,
		int addressSpace, TargetCostKind kind) => 1;
	/// Of an intrinsic, where splitting it into scalar calls costs the limit, unless that is invalid. A call gives its operands.
	public virtual InstructionCost GetIntrinsicCostWithLimit(IntrinsicID id, IRType type, Span<IRType> arguments, InstFlags flags, InstructionCost limit,
		TargetCostKind kind, CallBase call = null) => GetIntrinsicTypeCost(id, type, arguments, kind);
	public virtual InstructionCost GetCostOfKeepingLiveOverCall(IRType type) => 0;

	/// Of insertions into a vector that is not poison, in contrast to GetScalarizationOverhead.
	public virtual InstructionCost GetInsertionOverhead(IRType type, APInt demandedElements, TargetCostKind kind) =>
		GetScalarizationOverhead(type, demandedElements, true, false, kind);

	public virtual InstructionCost GetPointersChainCost(Span<Value> pointers, Value start, PointersChainInfo info, IRType accessType, TargetCostKind kind)
	{
		// In the basic model we take into account GEP instructions only. Typically, if the base is not a GEP and all the pointers are relative to
		// the same base address, all the rest are either GEP instructions, PHIs, bitcasts or constants. When we have same base, we just
		// calculate cost of each non-base GEP as an ADD operation if any their index is a non-const. If no known dependencies between the
		// pointers cost is calculated as a sum of costs of GEP instructions.
		InstructionCost cost = 0;
		for (let pointer in pointers)
		{
			let gep = pointer as GetElementPtrInst;
			if (gep == null)
				continue;
			if (info.mIsSameBase && (pointer != start))
			{
				bool areConstant = true;
				for (int i = 1; i < gep.NumOperands; i++)
					areConstant &= gep.GetOperand(i) is ConstantInt;
				if (!areConstant)
					cost += GetArithmeticInstrCost(.Add, gep.mType, kind);
			}
			else
				cost += GetChainGEPCost(gep, accessType, kind);
		}
		return cost;
	}

	protected InstructionCost GetChainGEPCost(GetElementPtrInst gep, IRType accessType, TargetCostKind kind)
	{
		let operands = scope List<Value>();
		for (let operand in gep.Operands)
			operands.Add(operand);
		return GetGEPCost(gep, operands, accessType, kind);
	}

	// The load store vectorizer
	public virtual int GetLoadStoreVecRegBitWidth(int addressSpace) => 128;
	public virtual int GetLoadVectorFactor(int factor, int loadSize, int chainSizeInBytes, IRType vector) => factor;
	public virtual int GetStoreVectorFactor(int factor, int storeSize, int chainSizeInBytes, IRType vector) => factor;
}
