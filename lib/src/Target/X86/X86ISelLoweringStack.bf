// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (dynamic allocation, variable arguments and frames)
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
	/// Bail out when we don't have native compare instructions.
	/// Special case for
	/// setcc([su]{add,sub,mul}o == 0)
	/// setcc([su]{add,sub,mul}o != 1)
	/// For FCMP_OEQ, we can emit
	/// two branches instead of an explicit AND instruction with a
	/// separate test. However, we only do this if this block doesn't
	/// have a fall-through edge, because this requires an explicit
	/// jmp when the condition is false.
	/// Look for an unconditional branch following this conditional branch.
	/// We need this because we need to reverse the successors in order
	/// to implement FCMP_OEQ.
	/// For FCMP_UNE, we can emit
	/// two branches instead of an explicit OR instruction with a
	/// separate test.
	/// IsFP
	/// Look past the truncate if the high bits are known zero.
	/// Add an AND with 1 if we don't already have one.
	/// Lower dynamic stack allocation to _alloca call for Cygwin/Mingw targets.
	/// Calls to _alloca are needed to probe the stack when allocating more than 4k
	/// bytes in one go. Touching the stack at 4K increments is necessary to ensure
	/// that the guard pages used by the OS virtual memory manager are allocated in
	/// correct sequence.
	SDValue LowerDYNAMICSTACKALLOC(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		let splitStack = mf.mSource.HasFnAttribute("split-stack");
		let emitStackProbeCall = HasStackProbeSymbol(mf);
		let lower = (mSubtarget.IsOSWindows && !mSubtarget.IsTargetMachO) || splitStack || emitStackProbeCall;
		SDLoc loc = op;
		// Get the inputs.
		let node = op.mNode;
		var chain = op[0];
		let size = op[1];
		let alignment = op.GetConstantOperand(2);
		let type = node.GetType(0);
		// Chain the dynamic stack allocation so that it doesn't modify the stack
		// pointer when other instructions are using the stack.
		chain = dag.GetCallSeqStart(chain, 0, 0, loc);
		let is64Bit = mSubtarget.Is64Bit;
		let spTy = op.Type.Simple;
		SDValue result = default;
		if (!lower)
		{
			let tli = dag.mTLI;
			let spReg = tli.GetStackPointerRegisterToSaveRestore();
			let tfi = mf.mFrameLowering;
			let stackAlign = tfi.mStackAlign;
			if (HasInlineStackProbe(mf))
			{
				result = dag.GetNode(X86ISD.PROBED_ALLOCA, loc, EVT[?](spTy, MVT.Other), SDValue[?](chain, size));
				chain = result.GetValue(1);
			}
			else
			{
				let sp = dag.GetCopyFromReg(chain, loc, spReg, type);
				chain = sp.GetValue(1);
				result = dag.GetNode(ISD.SUB, loc, type, sp, size);
				// Value
			}
			if ((alignment != 0) && ((uint64)alignment > stackAlign))
				result = dag.GetNode(ISD.AND, loc, type, result, dag.GetSignedConstant((int64)~(uint64)(alignment - 1), loc, type));
			chain = dag.GetCopyToReg(chain, loc, spReg, result);
			// Output chain
		}
		else if (splitStack)
		{
			if (is64Bit)
			{
				// The 64 bit implementation of segmented stacks needs to clobber both r10
				// r11. This makes it impossible to use it along with nested parameters.
				let f = mf.mSource;
				for (let a in f.mArgs)
				{
					if (f.mAttributes.HasParam(@a.Index, .Nest))
						Runtime.FatalError("Cannot use segmented stacks with functions that have nested arguments.");
				}
			}
			result = dag.GetNode(X86ISD.SEG_ALLOCA, loc, EVT[?](spTy, MVT.Other), SDValue[?](chain, size));
			chain = result.GetValue(1);
		}
		else
		{
			let nodeTys = dag.GetVTList(MVT.Other, MVT.Glue);
			chain = dag.GetNode(X86ISD.DYN_ALLOCA, loc, nodeTys, chain, size);
			((X86MachineFunctionInfo)mf.mInfo).mHasDynAlloca = true;
			let spReg = mStackPointerRegister;
			var sp = dag.GetCopyFromReg(chain, loc, spReg, spTy);
			chain = sp.GetValue(1);
			if (alignment != 0)
			{
				sp = dag.GetNode(ISD.AND, loc, type, sp.GetValue(0), dag.GetSignedConstant((int64)~(uint64)(alignment - 1), loc, type));
				chain = dag.GetCopyToReg(chain, loc, spReg, sp);
			}
			result = sp;
		}
		chain = dag.GetCallSeqEnd(chain, 0, 0, SDValue(), loc);
		SDValue[?] ops = .(result, chain);
		return dag.GetMergeValues(ops, loc);
	}

	SDValue LowerVASTART(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		let ptr = op[1];
		let ptrVT = ptr.Type;
		let funcInfo = (X86MachineFunctionInfo)mf.mInfo;
		let sv = ((SrcValueSDNode)op[2].mNode).mValue;
		SDLoc loc = op;
		if (!mSubtarget.Is64Bit || mSubtarget.IsCallingConvWin64(mf.mSource.mCallingConv))
		{
			// vastart just stores the address of the VarArgsFrameIndex slot into the
			// memory location argument.
			let fr = dag.GetFrameIndex(funcInfo.mVarArgsFrameIndex, ptrVT);
			return dag.GetStore(op[0], loc, fr, ptr, MachinePointerInfo(sv));
		}
		// __va_list_tag:
		//   gp_offset         (0 - 6 * 8)
		//   fp_offset         (48 - 48 + 8 * 16)
		//   overflow_arg_area (point to parameters coming in memory).
		//   reg_save_area
		let memOps = scope List<SDValue>();
		var fin = op[1];
		// Store gp_offset
		var store = dag.GetStore(op[0], loc, dag.GetConstant((uint64)funcInfo.mVarArgsGPOffset, loc, MVT.i32), fin, MachinePointerInfo(sv));
		memOps.Add(store);
		// Store fp_offset
		fin = dag.GetMemBasePlusOffset(fin, 4, loc);
		store = dag.GetStore(op[0], loc, dag.GetConstant((uint64)funcInfo.mVarArgsFPOffset, loc, MVT.i32), fin, MachinePointerInfo(sv, 4));
		memOps.Add(store);
		// Store ptr to overflow_arg_area
		fin = dag.GetNode(ISD.ADD, loc, ptrVT, fin, dag.GetIntPtrConstant(4, loc));
		let ovfin = dag.GetFrameIndex(funcInfo.mVarArgsFrameIndex, ptrVT);
		store = dag.GetStore(op[0], loc, ovfin, fin, MachinePointerInfo(sv, 8));
		memOps.Add(store);
		// Store ptr to reg_save_area.
		fin = dag.GetNode(ISD.ADD, loc, ptrVT, fin, dag.GetIntPtrConstant(mSubtarget.IsTarget64BitLP64 ? 8 : 4, loc));
		let rsfin = dag.GetFrameIndex(funcInfo.mRegSaveFrameIndex, ptrVT);
		store = dag.GetStore(op[0], loc, rsfin, fin, MachinePointerInfo(sv, mSubtarget.IsTarget64BitLP64 ? 16 : 12));
		memOps.Add(store);
		return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, memOps);
	}

	SDValue LowerVAARG(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		if (mSubtarget.IsCallingConvWin64(mf.mSource.mCallingConv))
			return dag.ExpandVAArg(op.mNode);
		var chain = op[0];
		let srcPtr = op[1];
		let sv = ((SrcValueSDNode)op[2].mNode).mValue;
		int align = (int)op.GetConstantOperand(3);
		SDLoc loc = op;
		let argVT = op.mNode.GetType(0);
		let argTy = argVT.GetType(dag.mContext);
		uint32 argSize = (uint32)(uint64)dag.mDataLayout.TypeAllocSize(argTy);
		uint8 argMode = 0;
		// Decide which area this value should be read from.
		// TODO: Implement the AMD64 ABI in its entirety. This simple
		// selection mechanism works only for the basic types.
		if (argVT.IsFloatingPoint && (argSize <= 16))
		{
			argMode = 2;
			// Argument passed in XMM register. Use fp_offset.
		}
		else
		{
			argMode = 1;
			// Argument passed in GPR64 register(s). Use gp_offset.
		}
		if (argMode == 2)
		{
			// Make sure using fp_offset makes sense.
		}
		// Insert VAARG node into the DAG
		// VAARG returns two values: Variable Argument Address, Chain
		SDValue[?] instOps = .(chain, srcPtr, dag.GetTargetConstant(argSize, loc, MVT.i32), dag.GetTargetConstant(argMode, loc, MVT.i8),
			dag.GetTargetConstant((uint64)align, loc, MVT.i32));
		let vts = dag.GetVTList(srcPtr.Type, MVT.Other);
		let vaarg = dag.GetMemIntrinsicNode(mSubtarget.IsTarget64BitLP64 ?
			X86ISD.VAARG_64 : X86ISD.VAARG_X32, loc, vts, instOps, MVT.i64, MachinePointerInfo(sv), 0, .Load | .Store);
		chain = vaarg.GetValue(1);
		// Load the next argument and return it
		return dag.GetLoad(argVT, loc, chain, vaarg, MachinePointerInfo());
	}

	static SDValue LowerVACOPY(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		// X86-64 va_list is a struct { i32, i32, i8*, i8* }, except on Windows,
		// where a va_list is still an i8*.
		if (subtarget.IsCallingConvWin64(dag.mMF.mSource.mCallingConv))
			return dag.ExpandVACopy(op.mNode);
		let chain = op[0];
		let dstPtr = op[1];
		let srcPtr = op[2];
		let dstSV = ((SrcValueSDNode)op[3].mNode).mValue;
		let srcSV = ((SrcValueSDNode)op[4].mNode).mValue;
		SDLoc loc = op;
		return dag.GetMemcpy(chain, loc, dstPtr, srcPtr, dag.GetIntPtrConstant(subtarget.IsTarget64BitLP64 ? 24 : 16, loc), subtarget.IsTarget64BitLP64 ?
			8 : 4, false, false, null, null, MachinePointerInfo(dstSV), MachinePointerInfo(srcSV));
	}

	SDValue LowerRETURNADDR(SDValue op, SelectionDAG dag)
	{
		let mfi = dag.mMF.mFrame;
		mfi.mIsReturnAddressTaken = true;
		int depth = (int)op.GetConstantOperand(0);
		SDLoc loc = op;
		let ptrVT = op.Type;
		if (depth > 0)
		{
			let frameAddr = LowerFRAMEADDR(op, dag);
			let regInfo = dag.mMF.mRegisterInfo;
			let offset = dag.GetConstant((uint64)(mSubtarget.Is64Bit ? 8 : 4), loc, ptrVT);
			return dag.GetLoad(ptrVT, loc, dag.EntryNode, dag.GetNode(ISD.ADD, loc, ptrVT, frameAddr, offset), MachinePointerInfo());
		}
		// Just load the return address.
		let retAddrFI = GetReturnAddressFrameIndex(dag);
		return dag.GetLoad(ptrVT, loc, dag.EntryNode, retAddrFI, MachinePointerInfo());
	}

	SDValue LowerADDROFRETURNADDR(SDValue op, SelectionDAG dag)
	{
		dag.mMF.mFrame.mIsReturnAddressTaken = true;
		return GetReturnAddressFrameIndex(dag);
	}

	SDValue LowerFRAMEADDR(SDValue op, SelectionDAG dag)
	{
		let mf = dag.mMF;
		let mfi = mf.mFrame;
		let funcInfo = (X86MachineFunctionInfo)mf.mInfo;
		let regInfo = dag.mMF.mRegisterInfo;
		let type = op.Type;
		mfi.mIsFrameAddressTaken = true;
		if (((X86FrameLowering)mf.mFrameLowering).mUsesWindowsCFI)
		{
			// Depth > 0 makes no sense on targets which use Windows unwind codes.  It
			// is not possible to crawl up the stack without looking at the unwind codes
			// simultaneously.
			var frameAddrIndex = (int)funcInfo.mFrameAddressIndex;
			if (frameAddrIndex == 0)
			{
				// Set up a frame object for the return address.
				let slotSize = (mSubtarget.Is64Bit ? 8 : 4);
				frameAddrIndex = mf.mFrame.CreateFixedObject(slotSize, 0, false);
				funcInfo.mFrameAddressIndex = (.)frameAddrIndex;
			}
			return dag.GetFrameIndex(frameAddrIndex, type);
		}
		let frameReg = Register(regInfo.GetFrameRegister(dag.mMF));
		SDLoc loc = op;
		// FIXME probably not meaningful
		int depth = (int)op.GetConstantOperand(0);
		var frameAddr = dag.GetCopyFromReg(dag.EntryNode, loc, frameReg, type);
		while (depth-- != 0)
			frameAddr = dag.GetLoad(type, loc, dag.EntryNode, frameAddr, MachinePointerInfo());
		return frameAddr;
	}

	SDValue LowerEHRETURN(SDValue op, SelectionDAG dag)
	{
		var chain = op[0];
		let offset = op[1];
		let handler = op[2];
		SDLoc loc = op;
		let ptrVT = GetPointerTy(dag.mDataLayout);
		let regInfo = dag.mMF.mRegisterInfo;
		let frameReg = Register(regInfo.GetFrameRegister(dag.mMF));
		let frame = dag.GetCopyFromReg(dag.EntryNode, loc, frameReg, ptrVT);
		let storeAddrReg = Register((ptrVT == MVT.i64) ? X86.RCX : X86.ECX);
		var storeAddr = dag.GetNode(ISD.ADD, loc, ptrVT, frame, dag.GetIntPtrConstant((uint64)(mSubtarget.Is64Bit ? 8 : 4), loc));
		storeAddr = dag.GetNode(ISD.ADD, loc, ptrVT, storeAddr, offset);
		chain = dag.GetStore(chain, loc, handler, storeAddr, MachinePointerInfo());
		chain = dag.GetCopyToReg(chain, loc, storeAddrReg, storeAddr);
		return dag.GetNode(X86ISD.EH_RETURN, loc, MVT.Other, chain, dag.GetRegister(storeAddrReg, ptrVT));
	}

	SDValue LowerEHSJLJSETJMP(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		if (!mSubtarget.Is64Bit)
		{
			// If the subtarget is not 64bit, we may need the global base reg after isel expand pseudo, i.e., after CGBR pass ran. Therefore, ask for the
			// GlobalBaseReg now, so that it is created before.
			((X86InstrInfo)dag.mMF.mInstrInfo).GetGlobalBaseReg(dag.mMF);
		}
		return dag.GetNode(X86ISD.EH_SJLJ_SETJMP, loc, dag.GetVTList(MVT.i32, MVT.Other), op[0], op[1]);
	}

	SDValue LowerEHSJLJLONGJMP(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		return dag.GetNode(X86ISD.EH_SJLJ_LONGJMP, loc, MVT.Other, op[0], op[1]);
	}

	SDValue LowerEHSJLJSETUPDISPATCH(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		return dag.GetNode(X86ISD.EH_SJLJ_SETUP_DISPATCH, loc, MVT.Other, op[0]);
	}

	static SDValue LowerADJUSTTRAMPOLINE(SDValue op, SelectionDAG dag) => op[0];

	SDValue LowerINITTRAMPOLINE(SDValue op, SelectionDAG dag)
	{
		let root = op[0];
		let trmp = op[1];
		// trampoline
		let fPtr = op[2];
		// nested function
		let nest = op[3];
		// 'nest' parameter value
		SDLoc loc = op;
		let trmpAddr = ((SrcValueSDNode)op[4].mNode).mValue;
		let tri = dag.mMF.mRegisterInfo;
		// Upstream writes code that loads pointers of eight bytes, of which only four are there.
		if (mSubtarget.IsTarget64BitILP32)
			CodeGenError.Fatal("trampolines are not supported with 32-bit pointers in 64-bit mode");
		if (mSubtarget.Is64Bit)
		{
			SDValue[6] outChains = ?;
			// Large code-model.
			uint8 jmp64r = 0xFF;
			// 64-bit jmp through register opcode.
			uint8 mov64ri = 0xB8;
			// X86::MOV64ri opcode.
			uint8 n86r10 = (uint8)(tri.GetEncodingValue(X86.R10) & 0x7);
			uint8 n86r11 = (uint8)(tri.GetEncodingValue(X86.R11) & 0x7);
			uint8 rexWb = (0x40 | 0x08) | 0x01;
			// REX prefix
			// Load the pointer to the nested function into R11.
			int opCode = (((int)mov64ri | n86r11) << 8) | rexWb;
			// movabsq r11
			var addr = trmp;
			outChains[0] = dag.GetStore(root, loc, dag.GetConstant((uint64)opCode, loc, MVT.i16), addr, MachinePointerInfo(trmpAddr));
			addr = dag.GetNode(ISD.ADD, loc, MVT.i64, trmp, dag.GetConstant(2, loc, MVT.i64));
			outChains[1] = dag.GetStore(root, loc, fPtr, addr, MachinePointerInfo(trmpAddr, 2), 2);
			// Load the 'nest' parameter value into R10.
			// R10 is specified in X86CallingConv.td
			opCode = (((int)mov64ri | n86r10) << 8) | rexWb;
			// movabsq r10
			addr = dag.GetNode(ISD.ADD, loc, MVT.i64, trmp, dag.GetConstant(10, loc, MVT.i64));
			outChains[2] = dag.GetStore(root, loc, dag.GetConstant((uint64)opCode, loc, MVT.i16), addr, MachinePointerInfo(trmpAddr, 10));
			addr = dag.GetNode(ISD.ADD, loc, MVT.i64, trmp, dag.GetConstant(12, loc, MVT.i64));
			outChains[3] = dag.GetStore(root, loc, nest, addr, MachinePointerInfo(trmpAddr, 12), 2);
			// Jump to the nested function.
			opCode = ((int)jmp64r << 8) | rexWb;
			// jmpq *...
			addr = dag.GetNode(ISD.ADD, loc, MVT.i64, trmp, dag.GetConstant(20, loc, MVT.i64));
			outChains[4] = dag.GetStore(root, loc, dag.GetConstant((uint64)opCode, loc, MVT.i16), addr, MachinePointerInfo(trmpAddr, 20));
			uint8 modRM = (uint8)((n86r11 | (4 << 3)) | (3 << 6));
			// ...r11
			addr = dag.GetNode(ISD.ADD, loc, MVT.i64, trmp, dag.GetConstant(22, loc, MVT.i64));
			outChains[5] = dag.GetStore(root, loc, dag.GetConstant(modRM, loc, MVT.i8), addr, MachinePointerInfo(trmpAddr, 22));
			return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, outChains);
		}
		else
		{
			let func = (IRFunction)((SrcValueSDNode)op[5].mNode).mValue;
			MCRegister nestReg;
			switch (func.mCallingConv)
			{
			case CallingConv.cC, CallingConv.cX86StdCall:
				// Pass 'nest' parameter in ECX. Must be kept in sync with X86CallingConv.td
				nestReg = X86.ECX;
				// Check that ECX wasn't needed by an 'inreg' parameter.
				if (!func.IsVarArg)
				{
					uint64 inRegCount = 0;
					for (let arg in func.mArgs)
					{
						// FIXME: should only count parameters that are lowered to integers.
						if (arg.HasAttribute(.InReg))
							inRegCount += ((uint64)dag.mDataLayout.TypeSizeInBits(arg.mType) + 31) / 32;
					}
					if (inRegCount > 2)
						CodeGenError.Fatal("Nest register in use - reduce number of inreg parameters!");
				}
			case CallingConv.cX86FastCall, CallingConv.cX86ThisCall, CallingConv.cFast, CallingConv.cTail, CallingConv.cSwiftTail:
				// Pass 'nest' parameter in EAX. Must be kept in sync with X86CallingConv.td
				nestReg = X86.EAX;
			default: CodeGenError.Fatal("Unsupported calling convention");
			}
			SDValue At(uint64 offset) => dag.GetNode(ISD.ADD, loc, MVT.i32, trmp, dag.GetConstant(offset, loc, MVT.i32));
			// The jump is relative to its end.
			let displacement = dag.GetNode(ISD.SUB, loc, MVT.i32, fPtr, At(10));
			SDValue[4] outChains = ?;
			// mov nest, register
			outChains[0] = dag.GetStore(root, loc, dag.GetConstant((uint64)(0xB8 | (tri.GetEncodingValue(nestReg) & 7)), loc, MVT.i8), trmp, MachinePointerInfo(trmpAddr));
			outChains[1] = dag.GetStore(root, loc, nest, At(1), MachinePointerInfo(trmpAddr, 1), 1);
			// jmp function
			outChains[2] = dag.GetStore(root, loc, dag.GetConstant(0xE9, loc, MVT.i8), At(5), MachinePointerInfo(trmpAddr, 5), 1);
			outChains[3] = dag.GetStore(root, loc, displacement, At(6), MachinePointerInfo(trmpAddr, 6), 1);
			return dag.GetNode(ISD.TokenFactor, loc, MVT.Other, outChains);
		}
	}

	SDValue LowerFRAMETOARGSOFFSET(SDValue op, SelectionDAG dag) => dag.GetIntPtrConstant((uint64)(SlotSize * 2), op);
}
