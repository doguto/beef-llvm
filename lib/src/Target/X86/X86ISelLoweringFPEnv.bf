// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (the floating-point environment)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	SDValue LowerGETROUNDING(SDValue op, SelectionDAG dag)
	{
		// The rounding mode is in bits 11:10 of FPSR, and has the following
		// settings:
		// 00 Round to nearest
		// 01 Round to -inf
		// 10 Round to +inf
		// 11 Round to 0
		// GET_ROUNDING, on the other hand, expects the following:
		// -1 Undefined
		// 0 Round to 0
		// 1 Round to nearest
		// 2 Round to +inf
		// 3 Round to -inf
		// To perform the conversion, we use a packed lookup table of the four 2-bit
		// values that we can index by FPSP[11:10]
		// 0x2d --> (0b00,10,11,01) --> (0,2,3,1) >> FPSR[11:10]
		// (0x2d >> ((FPSR & 0xc00) >> 9)) & 3
		let mf = dag.mMF;
		let type = op.SimpleType;
		SDLoc loc = op;
		// Save FP Control Word to stack slot
		let ssfi = mf.mFrame.CreateObject(2, 2, false);
		let stackSlot = dag.GetFrameIndex(ssfi, GetPointerTy(dag.mDataLayout));
		let mpi = MachinePointerInfo.FixedStack(mf, ssfi);
		var chain = op[0];
		SDValue[?] ops = .(chain, stackSlot);
		chain = dag.GetMemIntrinsicNode(X86ISD.FNSTCW16m, loc, dag.GetVTList(MVT.Other), ops, MVT.i16, mpi, 2, .Store);
		// Load FP Control Word from stack slot
		let cwd = dag.GetLoad(MVT.i16, loc, chain, stackSlot, mpi, 2);
		chain = cwd.GetValue(1);
		// Mask and turn the control bits into a shift for the lookup table.
		var shift = dag.GetNode(ISD.SRL, loc, MVT.i16, dag.GetNode(ISD.AND, loc, MVT.i16, cwd, dag.GetConstant(0xc00, loc, MVT.i16)), dag.GetConstant(9, loc,
			MVT.i8));
		shift = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, shift);
		let lut = dag.GetConstant(0x2d, loc, MVT.i32);
		var retVal = dag.GetNode(ISD.AND, loc, MVT.i32, dag.GetNode(ISD.SRL, loc, MVT.i32, lut, shift), dag.GetConstant(3, loc, MVT.i32));
		retVal = dag.GetZExtOrTrunc(retVal, loc, type);
		return dag.GetMergeValues(SDValue[?](retVal, chain), loc);
	}

	SDValue LowerSETROUNDING(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		SDLoc loc = op;
		var chain = op.mNode[0];
		// FP control word may be set only from data in memory. So we need to allocate
		// stack space to save/load FP control word.
		let oldCWFrameIdx = mf.mFrame.CreateObject(4, 4, false);
		let stackSlot = dag.GetFrameIndex(oldCWFrameIdx, GetPointerTy(dag.mDataLayout));
		let mpi = MachinePointerInfo.FixedStack(mf, oldCWFrameIdx);
		let mmo = mf.CreateMemOperand(mpi, .Store, LLT.Scalar(16), 2);
		// Store FP control word into memory.
		SDValue[?] ops = .(chain, stackSlot);
		chain = dag.GetMemIntrinsicNode(X86ISD.FNSTCW16m, loc, dag.GetVTList(MVT.Other), ops, MVT.i16, mmo);
		// Load FP Control Word from stack slot and clear RM field (bits 11:10).
		var cwd = dag.GetLoad(MVT.i16, loc, chain, stackSlot, mpi);
		chain = cwd.GetValue(1);
		cwd = dag.GetNode(ISD.AND, loc, MVT.i16, cwd.GetValue(0), dag.GetConstant(0xf3ff, loc, MVT.i16));
		// Calculate new rounding mode.
		var newRM = op.mNode[1];
		SDValue rmBits = default;
		if (let cVal = newRM.mNode as ConstantSDNode)
		{
			let rm = cVal.ZExtValue;
			var fieldVal = X86Rounding(rm);
			if (fieldVal == -1)
			{
				CodeGenError.Fatal("rounding mode is not supported by X86 hardware");
			}
			rmBits = dag.GetConstant((uint64)fieldVal, loc, MVT.i16);
		}
		else
		{
			// Need to convert argument into bits of control word:
			//    0 Round to 0       -> 11
			//    1 Round to nearest -> 00
			//    2 Round to +inf    -> 10
			//    3 Round to -inf    -> 01
			// The 2-bit value needs then to be shifted so that it occupies bits 11:10.
			// To make the conversion, put all these values into a value 0xc9 and shift
			// it left depending on the rounding mode:
			//    (0xc9 << 4) & 0xc00 = X86::rmTowardZero
			//    (0xc9 << 6) & 0xc00 = X86::rmToNearest
			//    ...
			// (0xc9 << (2 * NewRM + 4)) & 0xc00
			let shiftValue = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, dag.GetNode(ISD.ADD, loc, MVT.i32, dag.GetNode(ISD.SHL, loc, MVT.i32, newRM, dag.GetConstant(1,
				loc, MVT.i8)), dag.GetConstant(4, loc, MVT.i32)));
			let shifted = dag.GetNode(ISD.SHL, loc, MVT.i16, dag.GetConstant(0xc9, loc, MVT.i16), shiftValue);
			rmBits = dag.GetNode(ISD.AND, loc, MVT.i16, shifted, dag.GetConstant(0xc00, loc, MVT.i16));
		}
		// Update rounding mode bits and store the new FP Control Word into stack.
		cwd = dag.GetNode(ISD.OR, loc, MVT.i16, cwd, rmBits);
		chain = dag.GetStore(chain, loc, cwd, stackSlot, mpi, 2);
		// Load FP control word from the slot.
		SDValue[?] opsLD = .(chain, stackSlot);
		let mmol = mf.CreateMemOperand(mpi, .Load, LLT.Scalar(16), 2);
		chain = dag.GetMemIntrinsicNode(X86ISD.FLDCW16m, loc, dag.GetVTList(MVT.Other), opsLD, MVT.i16, mmol);
		// If target supports SSE, set MXCSR as well. Rounding mode is encoded in the
		// same way but in bits 14:13.
		if (mSubtarget.HasSSE1)
		{
			// Store MXCSR into memory.
			chain = dag.GetNode(ISD.INTRINSIC_VOID, loc, dag.GetVTList(MVT.Other), chain, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.sse.stmxcsr"), loc, MVT.i32), stackSlot);
			// Load MXCSR from stack slot and clear RM field (bits 14:13).
			var cwd = dag.GetLoad(MVT.i32, loc, chain, stackSlot, mpi);
			chain = cwd.GetValue(1);
			cwd = dag.GetNode(ISD.AND, loc, MVT.i32, cwd.GetValue(0), dag.GetConstant(0xffff9fff, loc, MVT.i32));
			// Shift X87 RM bits from 11:10 to 14:13.
			rmBits = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, rmBits);
			rmBits = dag.GetNode(ISD.SHL, loc, MVT.i32, rmBits, dag.GetConstant(3, loc, MVT.i8));
			// Update rounding mode bits and store the new FP Control Word into stack.
			cwd = dag.GetNode(ISD.OR, loc, MVT.i32, cwd, rmBits);
			chain = dag.GetStore(chain, loc, cwd, stackSlot, mpi, 4);
			// Load MXCSR from the slot.
			chain = dag.GetNode(ISD.INTRINSIC_VOID, loc, dag.GetVTList(MVT.Other), chain, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.sse.ldmxcsr"), loc, MVT.i32), stackSlot);
		}
		return chain;
	}

	const int cX87StateSize = 28;
	const int cFPStateSize = 32;
	const int cFPStateSizeInBits = cFPStateSize * 8;
	SDValue LowerGETFPENVMEM(SDValue op, SelectionDAG dag)
	{
		var op;
		let mf = dag.mMF;
		SDLoc loc = op;
		var chain = op.mNode[0];
		let ptr = op.mNode[1];
		let node = (FPStateAccessSDNode)op.mNode;
		let memVT = node.mMemoryVT;
		var mmo = ((FPStateAccessSDNode)op.mNode).mMMO;
		// Get x87 state, if it presents.
		if (mSubtarget.HasX87)
		{
			chain = dag.GetMemIntrinsicNode(X86ISD.FNSTENVm, loc, dag.GetVTList(MVT.Other), SDValue[?](chain, ptr), memVT, mmo);
			// FNSTENV changes the exception mask, so load back the stored environment.
			let newFlags = MachineMemOperand.Flags.Load | (mmo.mFlags & ~.Store);
			mmo = mf.CreateMemOperand(mmo.mPointer, newFlags, mmo.mType, mmo.mBaseAlign);
			chain = dag.GetMemIntrinsicNode(X86ISD.FLDENVm, loc, dag.GetVTList(MVT.Other), SDValue[?](chain, ptr), memVT, mmo);
		}
		// If target supports SSE, get MXCSR as well.
		if (mSubtarget.HasSSE1)
		{
			// Get pointer to the MXCSR location in memory.
			let ptrVT = dag.mTLI.GetPointerTy(dag.mDataLayout);
			let mxcsrAddr = dag.GetNode(ISD.ADD, loc, ptrVT, ptr, dag.GetConstant((uint64)cX87StateSize, loc, ptrVT));
			// Store MXCSR into memory.
			chain = dag.GetNode(ISD.INTRINSIC_VOID, loc, dag.GetVTList(MVT.Other), chain, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.sse.stmxcsr"), loc, MVT.i32), mxcsrAddr);
		}
		return chain;
	}

	static SDValue CreateSetFPEnvNodes(SDValue ptr, SDValue chain, SDLoc loc, EVT memVT, MachineMemOperand mmo, SelectionDAG dag, X86Subtarget subtarget)
	{
		var chain;
		// Set x87 state, if it presents.
		if (subtarget.HasX87)
			chain = dag.GetMemIntrinsicNode(X86ISD.FLDENVm, loc, dag.GetVTList(MVT.Other), SDValue[?](chain, ptr), memVT, mmo);
		// If target supports SSE, set MXCSR as well.
		if (subtarget.HasSSE1)
		{
			// Get pointer to the MXCSR location in memory.
			let ptrVT = dag.mTLI.GetPointerTy(dag.mDataLayout);
			let mxcsrAddr = dag.GetNode(ISD.ADD, loc, ptrVT, ptr, dag.GetConstant((uint64)cX87StateSize, loc, ptrVT));
			// Load MXCSR from memory.
			chain = dag.GetNode(ISD.INTRINSIC_VOID, loc, dag.GetVTList(MVT.Other), chain, dag.GetTargetConstant(IntrinsicNumber("llvm.x86.sse.ldmxcsr"), loc, MVT.i32), mxcsrAddr);
		}
		return chain;
	}

	SDValue LowerSETFPENVMEM(SDValue op, SelectionDAG dag)
	{
		var op;
		SDLoc loc = op;
		let chain = op.mNode[0];
		let ptr = op.mNode[1];
		let node = (FPStateAccessSDNode)op.mNode;
		let memVT = node.mMemoryVT;
		let mmo = ((FPStateAccessSDNode)op.mNode).mMMO;
		return CreateSetFPEnvNodes(ptr, chain, loc, memVT, mmo, dag, mSubtarget);
	}

	SDValue LowerRESETFPENV(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		SDLoc loc = op;
		let chain = op.mNode[0];
		let itemTy = EVT(MVT.i32).GetType(dag.mContext);
		let fpEnvTy = dag.mContext.GetArray(itemTy, 8);
		let fpEnvVals = scope List<Constant>();
		// x87 FPU Control Word: mask all floating-point exceptions, sets rounding to
		// nearest. FPU precision is set to 53 bits on Windows and 64 bits otherwise
		// for compatibility with glibc.
		int x87cw = mSubtarget.IsTargetWindowsMSVC ? 0x27F : 0x37F;
		fpEnvVals.Add(ConstantInt.Get(itemTy, (uint64)x87cw));
		let zero = ConstantInt.Get(itemTy, 0);
		for (int i = 0; i < 6; ++i)
			fpEnvVals.Add(zero);
		// MXCSR: mask all floating-point exceptions, sets rounding to nearest, clear
		// all exceptions, sets DAZ and FTZ to 0.
		fpEnvVals.Add(ConstantInt.Get(itemTy, 0x1F80));
		let fpEnvBits = ConstantAggregate.Get(fpEnvTy, params (Span<Constant>)fpEnvVals);
		let ptrVT = dag.mTLI.GetPointerTy(dag.mDataLayout);
		let env = dag.GetConstantPool(fpEnvBits, ptrVT);
		let mpi = MachinePointerInfo.ConstantPool(dag.mMF);
		let mmo = mf.CreateMemOperand(mpi, .Store, LLT.Scalar(cX87StateSize * 8), 4);
		return CreateSetFPEnvNodes(env, chain, loc, MVT.i32, mmo, dag, mSubtarget);
	}
}
