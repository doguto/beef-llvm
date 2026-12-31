// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86SelectionDAGInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Memory operations with the string instructions.
class X86SelectionDAGInfo : SelectionDAGTargetInfo
{
	readonly X86Subtarget mSubtarget;

	public this(X86Subtarget subtarget)
	{
		mSubtarget = subtarget;
	}

	public override StringView GetTargetNodeName(int32 opcode) => X86ISD.GetName(opcode);
	public override bool IsTargetMemoryOpcode(int32 opcode) => (opcode >= X86ISD.FIRST_MEMORY_OPCODE) && (opcode <= X86ISD.LAST_MEMORY_OPCODE);
	public override bool IsTargetStrictFPOpcode(int32 opcode) => (opcode >= X86ISD.FIRST_STRICTFP_OPCODE) && (opcode <= X86ISD.LAST_STRICTFP_OPCODE);

	/// Whether the base pointer may be needed, which is in the way if it is one of the registers of the instruction.
	/// It is RBX here, which none of them uses. ESI, the one of 32-bit code, is used by rep movs.
	bool IsBaseRegConflictPossible(SelectionDAG dag, bool usesSource)
	{
		let frame = dag.mMF.mFrame;
		// Whether there is a base pointer is only known after the selection of all blocks.
		return !mSubtarget.Is64Bit && usesSource && (frame.mHasVariableSizedObjects || frame.mHasOpaqueSPAdjustment);
	}

	MVT GetOptimalRepType(uint64 align)
	{
		switch (align)
		{
		case 1: return .i8;
		case 2: return .i16;
		case 4: return .i32;
		default: return mSubtarget.Is64Bit ? .i64 : .i32;
		}
	}

	/// Copies values into the registers and makes the instruction.
	static SDValue EmitRep(int32 opcode, SelectionDAG dag, SDLoc loc, SDValue givenChain, MVT type, Span<(MCRegister register, SDValue value)> inputs)
	{
		var chain = givenChain;
		SDValue glue = default;
		for (let input in inputs)
		{
			chain = dag.GetCopyToReg(chain, loc, input.register, input.value, glue);
			glue = chain.GetValue(1);
		}
		SDValue[3] operands = .(chain, dag.GetValueType(type), glue);
		return dag.GetNode(opcode, loc, dag.GetVTList(MVT.Other, MVT.Glue), Span<SDValue>(&operands, 3));
	}

	SDValue EmitRepStos(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue value, SDValue size, MVT type)
	{
		let isWide = mSubtarget.IsTarget64BitLP64;
		MCRegister accumulator;
		switch (type)
		{
		case .i8: accumulator = X86.AL;
		case .i16: accumulator = X86.AX;
		case .i32: accumulator = X86.EAX;
		default: accumulator = X86.RAX;
		}
		(MCRegister register, SDValue value)[3] inputs = .((accumulator, value), (isWide ? X86.RCX : X86.ECX, size), (isWide ? X86.RDI : X86.EDI, dest));
		return EmitRep(X86ISD.REP_STOS, dag, loc, chain, type, .(&inputs, 3));
	}

	SDValue EmitRepMovs(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue source, SDValue size, MVT type)
	{
		let isWide = mSubtarget.IsTarget64BitLP64;
		(MCRegister register, SDValue value)[3] inputs = .((isWide ? X86.RCX : X86.ECX, size), (isWide ? X86.RDI : X86.EDI, dest), (isWide ? X86.RSI : X86.ESI, source));
		return EmitRep(X86ISD.REP_MOVS, dag, loc, chain, type, .(&inputs, 3));
	}

	public override SDValue EmitTargetCodeForMemset(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue value, SDValue size, uint64 alignment, bool isVolatile,
		bool alwaysInline, MachinePointerInfo destInfo)
	{
		// The instruction cannot use another segment.
		if ((destInfo.mAddressSpace >= 256) || IsBaseRegConflictPossible(dag, false))
			return default;
		let constantSize = size.mNode as ConstantSDNode;
		if (constantSize == null)
			return default;
		let bytes = constantSize.ZExtValue;
		let constant = value.mNode as ConstantSDNode;

		if (dag.mMF.mSource.HasMinSize)
		{
			// rep stosd has the size of rep stosb and needs a smaller count.
			if ((constant != null) && ((bytes & 31) == 0) && ((constant.ZExtValue & 255) == 0))
			{
				let zero = dag.GetConstant(0, loc, MVT.i32);
				return EmitRepStos(dag, loc, chain, dest, zero, dag.GetIntPtrConstant(bytes / 4, loc), .i32);
			}
			return EmitRepStos(dag, loc, chain, dest, value, dag.GetIntPtrConstant(bytes, loc), .i8);
		}
		// The library is faster then.
		if ((bytes > (uint64)mSubtarget.MaxInlineSizeThreshold) || (alignment < 4))
			return default;

		var blockType = MVT.i8;
		var blockValue = value;
		if (constant != null)
		{
			blockType = GetOptimalRepType(alignment);
			let pattern = (constant.ZExtValue & 255) &* 0x0101010101010101UL;
			blockValue = dag.GetConstant(pattern & (uint64.MaxValue >> (64 - blockType.Bits)), loc, blockType);
		}
		let blockBytes = (uint64)blockType.Bits / 8;
		let left = bytes % blockBytes;
		let count = dag.GetIntPtrConstant(bytes / blockBytes, loc);
		let rep = EmitRepStos(dag, loc, chain, dest, blockValue, count, blockType);
		if (left == 0)
			return rep;

		let offset = bytes - left;
		let address = dag.GetNode(ISD.ADD, loc, dest.Type, dest, dag.GetConstant(offset, loc, dest.Type));
		let rest = dag.GetMemset(chain, loc, address, value, dag.GetConstant(left, loc, size.Type), alignment, isVolatile, alwaysInline, null, destInfo.WithOffset((.)offset));
		return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, rep, rest);
	}

	public override SDValue EmitTargetCodeForMemcpy(SelectionDAG dag, SDLoc loc, SDValue chain, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile,
		bool alwaysInline, MachinePointerInfo destInfo, MachinePointerInfo sourceInfo)
	{
		if ((destInfo.mAddressSpace >= 256) || (sourceInfo.mAddressSpace >= 256) || IsBaseRegConflictPossible(dag, true))
			return default;
		// If enabled and available, use fast short rep mov.
		if (CodeGenTuning.sUseFSRMForMemcpy && mSubtarget.HasFSRM)
			return EmitRepMovs(dag, loc, chain, dest, source, size, .i8);
		let constantSize = size.mNode as ConstantSDNode;
		if (constantSize == null)
			return default;
		let bytes = constantSize.ZExtValue;

		if (dag.mMF.mSource.HasMinSize)
			return EmitRepMovs(dag, loc, chain, dest, source, dag.GetIntPtrConstant(bytes, loc), .i8);
		if (!alwaysInline && (bytes > (uint64)mSubtarget.MaxInlineSizeThreshold))
			return default;
		if (mSubtarget.HasERMSB)
			return EmitRepMovs(dag, loc, chain, dest, source, dag.GetIntPtrConstant(bytes, loc), .i8);
		if (!alwaysInline && (alignment < 4))
			return default;

		let blockType = GetOptimalRepType(alignment);
		let blockBytes = (uint64)blockType.Bits / 8;
		let left = bytes % blockBytes;
		let rep = EmitRepMovs(dag, loc, chain, dest, source, dag.GetIntPtrConstant(bytes / blockBytes, loc), blockType);
		if (left == 0)
			return rep;

		let offset = bytes - left;
		let destLeft = dag.GetNode(ISD.ADD, loc, dest.Type, dest, dag.GetConstant(offset, loc, dest.Type));
		let sourceLeft = dag.GetNode(ISD.ADD, loc, source.Type, source, dag.GetConstant(offset, loc, source.Type));
		let sizeLeft = dag.GetConstant(left, loc, size.Type);
		let rest = dag.GetMemcpy(chain, loc, destLeft, sourceLeft, sizeLeft, alignment, isVolatile, true, null, null, destInfo.WithOffset((.)offset), sourceInfo.WithOffset((.)offset));
		return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, rep, rest);
	}
}
