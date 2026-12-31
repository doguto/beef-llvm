// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what the loop passes ask of llvm/include/llvm/Analysis/TargetTransformInfo.h, with the answers of
// llvm/include/llvm/Analysis/TargetTransformInfoImpl.h for unknown targets
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

extension TargetTransformInfo
{
	/// Taking the low part of an integer costs nothing.
	public virtual bool IsTruncateFree(IRType from, IRType to) => false;

	/// The cost of having a constant as an operand of an instruction.
	/// The cost to have a constant in a register.
	public virtual InstructionCost GetIntImmCost(APInt value, IRType type, TargetCostKind kind) => cBasic;
	public virtual InstructionCost GetIntImmCostInst(Opcode opcode, int operand, APInt value, IRType type, TargetCostKind kind) => cFree;

	/// There is a fast instruction that counts the set bits of an integer.
	public virtual bool HasFastPopcount(int bits) => false;

	/// Bytes per element up to which there is a library function to copy elements atomically.
	public virtual int AtomicMemIntrinsicMaxElementSize => 0;

	/// The operations a loop may have to run from a buffer of the processor, or 0 if that does not matter.
	public virtual uint32 LoopBufferSize => 0;

	/// Whether an instruction costs too much to run it where its result may not be needed.
	public virtual bool IsExpensiveToSpeculativelyExecute(Instruction inst) => GetInstructionCost(inst, .SizeAndLatency) >= cExpensive;

	/// Return true if sinking I's operands to the same basic block as I is profitable, e.g. because the operands can be folded
	/// into a target instruction during instruction selection. After calling the function ops contains the Uses to sink ordered
	/// by dominance (dominating users come first).
	public virtual bool IsProfitableToSinkOperands(Instruction inst, List<Use*> ops) => false;

	/// Return true if it's significantly cheaper to shift a vector by a uniform scalar than by an amount which will vary across
	/// each lane. On x86 before AVX2 for example, there is a "psllw" instruction for the former case, but no simple instruction
	/// for a general "a << b" operation on vectors.
	public virtual bool IsVectorShiftByScalarCheap(IRType type) => false;

	/// Whether the type promotion of an address may be worth it even if it does not get folded.
	public virtual bool ShouldConsiderAddressTypePromotion(Instruction inst, out bool allowPromotionWithoutCommonHeader)
	{
		allowPromotionWithoutCommonHeader = false;
		return false;
	}
}
