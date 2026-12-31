// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/SelectionDAGTargetInfo.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// What a target knows about its nodes, and the code it has for functions of the C library. Functions return nothing to leave the work to the caller.
class SelectionDAGTargetInfo
{
	public virtual StringView GetTargetNodeName(int32 opcode) => "";
	public virtual bool IsTargetMemoryOpcode(int32 opcode) => false;
	public virtual bool IsTargetStrictFPOpcode(int32 opcode) => false;
	/// All opcodes that access memory count, as upstream.
	public virtual bool MayRaiseFPException(int32 opcode) => IsTargetStrictFPOpcode(opcode) || IsTargetMemoryOpcode(opcode);
	public virtual bool DisableGenericCombines(CodeGenOptLevel optLevel) => false;

	/// These return the chain.
	public virtual SDValue EmitTargetCodeForMemcpy(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile,
		bool alwaysInline, MachinePointerInfo destInfo, MachinePointerInfo sourceInfo) => default;
	public virtual SDValue EmitTargetCodeForMemmove(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile,
		MachinePointerInfo destInfo, MachinePointerInfo sourceInfo) => default;
	public virtual SDValue EmitTargetCodeForMemset(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue value, SDValue size, uint64 alignment, bool isVolatile,
		bool alwaysInline, MachinePointerInfo destInfo) => default;

	/// These return the result and the chain.
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForMemcmp(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue a, SDValue b, SDValue size, CallBase call) => default;
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForMemchr(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue source, SDValue character, SDValue length,
		MachinePointerInfo info) => default;
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForStrcpy(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue source, MachinePointerInfo destInfo,
		MachinePointerInfo sourceInfo, bool isStpcpy, CallBase call) => default;
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForStrcmp(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue a, SDValue b, MachinePointerInfo infoA,
		MachinePointerInfo infoB) => default;
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForStrlen(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue source, CallBase call) => default;
	public virtual (SDValue result, SDValue chain) EmitTargetCodeForStrnlen(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue source, SDValue maxLength,
		MachinePointerInfo info) => default;
}
