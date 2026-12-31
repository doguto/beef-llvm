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

/// How a target wants calls of memcmp to be expanded.
class MemCmpExpansionOptions
{
	/// Maximum number of load operations.
	public int mMaxNumLoads;
	/// The list of available load sizes (in bytes), sorted in decreasing order.
	public List<int> mLoadSizes = new .() ~ delete _;
	/// For memcmp expansion when the memcmp result is only compared equal or
	/// not-equal to 0, allow up to this number of load pairs per block. As an
	/// example, this may allow 'memcmp(a, b, 3) == 0' in a single block:
	///   a0 = load2bytes &a[0]
	///   b0 = load2bytes &b[0]
	///   a2 = load1byte  &a[2]
	///   b2 = load1byte  &b[2]
	///   r  = cmp eq (a0 ^ b0 | a2 ^ b2), 0
	public int mNumLoadsPerBlock = 1;
	/// Set to true to allow overlapping loads. For example, 7-byte compares can
	/// be done with two 4-byte compares instead of 4+2+1-byte compares. This
	/// requires all loads in LoadSizes to be doable in an unaligned way.
	public bool mAllowOverlappingLoads;
	/// Sizes of memcmp tails that can be merged into one block, although they cannot be loaded with just one load instruction.
	public List<int> mAllowedTailExpansions = new .() ~ delete _;

	public bool IsEnabled => mMaxNumLoads > 0;
}

extension TargetTransformInfo
{
	/// Taking the low part of an integer costs nothing.
	public virtual bool IsTruncateFree(IRType from, IRType to) => false;

	/// The cost to have a constant in a register.
	public virtual InstructionCost GetIntImmCost(APInt value, IRType type, TargetCostKind kind) => cBasic;
	/// The cost of having a constant as an operand of an instruction.
	public virtual InstructionCost GetIntImmCostInst(Opcode opcode, int operand, APInt value, IRType type, TargetCostKind kind, Instruction inst = null) =>
		cFree;
	public virtual InstructionCost GetIntImmCostIntrin(IntrinsicID id, int operand, APInt value, IRType type, TargetCostKind kind) => cFree;
	/// The expected cost for the given integer when optimising for size. This is different than the other integer immediate cost
	/// functions in that it is subtarget agnostic.
	public virtual InstructionCost GetIntImmCodeSizeCost(Opcode opcode, int operand, APInt value, IRType type) => 0;
	/// It can be advantageous to detach complex constants from their uses to make their generation cheaper. This hook allows
	/// targets to report when such transformations might negatively effect the code generation of the underlying operation.
	public virtual bool PreferToKeepConstantsAttached(Instruction inst, IRFunction func) => false;
	/// Whether an integer can be the immediate operand of an addition.
	public virtual bool IsLegalAddImmediate(int64 value) => false;

	/// Fills options, which leave memcmp alone if they stay as they are. isZeroCmp tells that only equality matters.
	public virtual void EnableMemCmpExpansion(bool optSize, bool isZeroCmp, MemCmpExpansionOptions options) {}

	/// Return true if the hardware has a fast square-root instruction.
	public virtual bool HaveFastSqrt(IRType type) => false;
	/// Return true if it is faster to check if a floating-point value is NaN (or not-NaN) versus a comparison against a constant
	/// FP zero value. Targets should override this if materializing a 0.0 for comparison is generally as cheap as checking for
	/// ordered.
	public virtual bool IsFCmpOrdCheaperThanFCmpZero(IRType type) => true;

	/// Whether a reduction intrinsic becomes a sequence of shuffles.
	public virtual bool ShouldExpandReduction(CallBase call) => true;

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
