// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of a small part of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// The custom lowering of what simple functions need. The port of X86ISelLowering.cpp replaces this file.
extension X86TargetLowering
{
	public override SDValue LowerOperation(SDValue op, SelectionDAG dag)
	{
		switch (op.Opcode)
		{
		case ISD.BUILD_VECTOR: return LowerBUILDVECTOR(op, dag);
		case ISD.CONCAT_VECTORS: return LowerCONCATVECTORS(op, mSubtarget, dag);
		case ISD.VECTOR_SHUFFLE: return LowerVECTORSHUFFLE(op, mSubtarget, dag);
		case ISD.VECTOR_COMPRESS: return LowerVECTORCOMPRESS(op, mSubtarget, dag);
		case ISD.VSELECT: return LowerVSELECT(op, dag);
		case ISD.EXTRACT_VECTOR_ELT: return LowerEXTRACTVECTORELT(op, dag);
		case ISD.INSERT_VECTOR_ELT: return LowerINSERTVECTORELT(op, dag);
		case ISD.INSERT_SUBVECTOR: return LowerINSERTSUBVECTOR(op, mSubtarget, dag);
		case ISD.EXTRACT_SUBVECTOR: return LowerEXTRACTSUBVECTOR(op, mSubtarget, dag);
		case ISD.SCALAR_TO_VECTOR: return LowerSCALARTOVECTOR(op, mSubtarget, dag);
		case ISD.SHL, ISD.SRL, ISD.SRA: return LowerShift(op, mSubtarget, dag);
		case ISD.ConstantPool: return LowerConstantPool(op, dag);
		case ISD.JumpTable: return LowerJumpTable(op, dag);
		case ISD.BlockAddress: return LowerBlockAddress(op, dag);
		case ISD.GlobalAddress: return LowerGlobalAddress(op, dag);
		case ISD.ExternalSymbol: return LowerExternalSymbol(op, dag);
		case ISD.FADD, ISD.FSUB:
			// Only sums of elements of a vector may become something else.
			if ((op[0].Opcode != ISD.EXTRACT_VECTOR_ELT) || (op[1].Opcode != ISD.EXTRACT_VECTOR_ELT))
				return op;
		default:
		}
		let text = scope String();
		scope SelectionDAGDumper(dag, text).Node(op.mNode);
		CodeGenError.Fatal(scope $"custom lowering of '{text}'");
	}
}
