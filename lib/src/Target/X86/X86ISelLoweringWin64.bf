// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (the library calls for i128 of 64-bit Windows)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Puts a value of 128 bits where a library function finds it, which takes the address.
	static SDValue StoreForWin64Call(SelectionDAG dag, SDLoc loc, SDValue value, ref SDValue chain)
	{
		let slot = dag.CreateStackTemporary(value.Type, 16);
		let info = MachinePointerInfo.FixedStack(dag.mMF, ((FrameIndexSDNode)slot.mNode).mIndex);
		chain = dag.GetStore(chain, loc, value, slot, info, 16);
		return slot;
	}

	SDValue LowerWin64I128OP(SDValue op, SelectionDAG dag)
	{
		let type = op.Type;
		let loc = SDLoc(op);
		if (op[1].mNode is ConstantSDNode)
		{
			let result = scope List<SDValue>();
			if (ExpandDIVREMByConstant(op.mNode, result, MVT.i64, dag))
				return dag.GetNode(ISD.BUILD_PAIR, loc, type, result[0], result[1]);
		}
		RTLIB libcall;
		bool isSigned = false;
		switch (op.Opcode)
		{
		case ISD.SDIV: isSigned = true; libcall = .SDIV_I128;
		case ISD.UDIV: libcall = .UDIV_I128;
		case ISD.SREM: isSigned = true; libcall = .SREM_I128;
		case ISD.UREM: libcall = .UREM_I128;
		default: Runtime.FatalError("Unexpected request for libcall!");
		}
		var chain = dag.EntryNode;
		let call = scope CallLoweringInfo(dag);
		call.mLoc = loc;
		for (int i < op.mNode.NumOperands)
			call.mArgs.Add(.(StoreForWin64Call(dag, loc, op[i], ref chain), dag.mContext.GetPointer(0)));
		call.mChain = chain;
		call.SetLibCallee(libcall, EVT(MVT.v2i64).GetType(dag.mContext));
		call.mIsInReg = true;
		call.mRetSExt = isSigned;
		call.mRetZExt = !isSigned;
		return dag.GetBitcast(type, LowerCallTo(call).result);
	}

	SDValue LowerWin64FPToInt128(SDValue op, SelectionDAG dag, ref SDValue chain)
	{
		let type = op.Type;
		let isStrict = op.mNode.IsStrictFPOpcode;
		let arg = op[isStrict ? 1 : 0];
		let isSigned = (op.Opcode == ISD.FP_TO_SINT) || (op.Opcode == ISD.STRICT_FP_TO_SINT);
		let libcall = isSigned ? RTLIB.GetFPToSInt(arg.Type, type) : RTLIB.GetFPToUInt(arg.Type, type);
		chain = isStrict ? op[0] : dag.EntryNode;
		// Expect the i128 argument returned as a v2i64 in xmm0, cast back to the expected VT (i128).
		MakeLibCallOptions options = default;
		let result = MakeLibCall(dag, libcall, MVT.v2i64, arg, options, SDLoc(op), chain);
		chain = result.chain;
		return dag.GetBitcast(type, result.result);
	}

	SDValue LowerWin64Int128ToFP(SDValue op, SelectionDAG dag)
	{
		let type = op.Type;
		let loc = SDLoc(op);
		let isStrict = op.mNode.IsStrictFPOpcode;
		let arg = op[isStrict ? 1 : 0];
		let isSigned = (op.Opcode == ISD.SINT_TO_FP) || (op.Opcode == ISD.STRICT_SINT_TO_FP);
		let libcall = isSigned ? RTLIB.GetSIntToFP(arg.Type, type) : RTLIB.GetUIntToFP(arg.Type, type);
		var chain = isStrict ? op[0] : dag.EntryNode;
		// Pass the i128 argument as an indirect argument on the stack.
		let slot = StoreForWin64Call(dag, loc, arg, ref chain);
		MakeLibCallOptions options = default;
		let result = MakeLibCall(dag, libcall, type, slot, options, loc, chain);
		return isStrict ? dag.GetMergeValues(SDValue[?](result.result, result.chain), loc) : result.result;
	}
}
