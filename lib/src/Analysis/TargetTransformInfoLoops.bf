// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what the loop passes ask of llvm/include/llvm/Analysis/TargetTransformInfo.h, with the answers of
// llvm/include/llvm/Analysis/TargetTransformInfoImpl.h for unknown targets
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

extension TargetTransformInfo
{
	/// Taking the low part of an integer costs nothing.
	public virtual bool IsTruncateFree(IRType from, IRType to) => false;

	/// The cost of having a constant as an operand of an instruction.
	public virtual InstructionCost GetIntImmCostInst(Opcode opcode, int operand, APInt value, IRType type, TargetCostKind kind) => cFree;

	/// There is a fast instruction that counts the set bits of an integer.
	public virtual bool HasFastPopcount(int bits) => false;

	/// Bytes per element up to which there is a library function to copy elements atomically.
	public virtual int AtomicMemIntrinsicMaxElementSize => 0;

	/// The operations a loop may have to run from a buffer of the processor, or 0 if that does not matter.
	public virtual uint32 LoopBufferSize => 0;
}
