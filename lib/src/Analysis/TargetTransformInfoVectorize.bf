// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/TargetTransformInfoImpl.h: what the loop vectorizer asks
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

extension TargetTransformInfo
{
	// Registers

	public virtual int GetNumberOfRegisters(int registerClass) => 8;
	/// A number for GetNumberOfRegisters
	public virtual int GetRegisterClassForType(bool isVector, IRType type = null) => isVector ? 1 : 0;
	public virtual int GetRegUsageForType(IRType type) => 1;
	/// How many copies of a loop body are worthwhile at most.
	public virtual int GetMaxInterleaveFactor(ElementCount count) => 1;

	// Memory

	/// A pointer type that is a vector stands for the addresses of all lanes. The expression is given to find out about strides.
	public virtual InstructionCost GetAddressComputationCost(IRType pointerType, ScalarEvolution evolution, SCEV pointer, TargetCostKind kind) => 0;
	public virtual bool PrefersVectorizedAddressing => true;
	/// Whether elements can be loaded into and stored from vectors without a detour.
	public virtual bool SupportsEfficientVectorElementLoadStore => false;
	public virtual bool EnableInterleavedAccessVectorization => false;
	public virtual bool EnableMaskedInterleavedAccessVectorization => false;

	static bool IsNaturallyAligned(uint64 size, uint64 alignment) => (alignment >= size) && MathExtras.IsPowerOf2(size);
	public virtual bool IsLegalNTLoad(IRType type, uint64 alignment) => IsNaturallyAligned((.)mLayout.StoreSize(type), alignment);
	public virtual bool IsLegalNTStore(IRType type, uint64 alignment) => IsNaturallyAligned((.)mLayout.StoreSize(type), alignment);

	/// Accesses a vector that holds the elements of `factor` vectors in turn. The indices are those of the vectors that are used.
	public virtual InstructionCost GetInterleavedMemoryOpCost(Opcode opcode, IRType type, int factor, Span<int> indices, uint64 alignment, int addressSpace,
		TargetCostKind kind, bool usesMaskForCondition = false, bool usesMaskForGaps = false) => 1;

	/// Of a masked load or store, a gather or a scatter. The pointer is only of interest for the last two.
	public virtual InstructionCost GetMaskedAccessCost(IntrinsicID id, IRType type, Value pointer, bool hasVariableMask, uint64 alignment, int addressSpace,
		TargetCostKind kind) => 1;

	// Operations

	/// The type is that of the function's result.
	public virtual InstructionCost GetCallInstrCost(IRFunction func, IRType type, Span<IRType> parameters, TargetCostKind kind) => 1;
	/// The identifier is that of the intrinsic for two operands.
	public virtual InstructionCost GetMinMaxReductionCost(IntrinsicID id, IRType type, InstFlags flags, TargetCostKind kind) => 1;
	public virtual InstructionCost GetOperandsScalarizationOverhead(Span<IRType> types, TargetCostKind kind) => 0;
	public virtual InstructionCost GetIndexedVectorInstrCostFromEnd(Opcode opcode, IRType type, TargetCostKind kind, int index) => 1;

	/// Arguments may be missing if they are not known; the call is the one in the original code, if there is one.
	public virtual InstructionCost GetIntrinsicCost(IntrinsicID id, IRType type, Span<Value> arguments, Span<IRType> types, InstFlags flags, CallBase call,
		TargetCostKind kind) => GetIntrinsicInstrCost(Intrinsic.Get(id).mName, type, arguments, call, kind);

	/// The number of registers a value of the type takes, 0 if it cannot be in registers
	public virtual int GetNumberOfParts(IRType type) => 1;

	// Preferences

	public virtual bool PreferEpilogueVectorization => true;
	public virtual int EpilogueVectorizationMinVF => 16;
	public virtual bool ShouldMaximizeVectorBandwidth => false;
	public virtual bool PreferPredicatedReductionSelect => false;
	public virtual bool EnableAggressiveInterleaving(bool hasReductions) => false;
	public virtual bool ShouldConsiderVectorizationRegPressure => false;
	public virtual int MinTripCountTailFoldingThreshold => 0;
}
