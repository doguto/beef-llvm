// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (thread-local addresses)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// ForCall=
	static SDValue GetTLSADDR(SelectionDAG dag, GlobalAddressSDNode ga, EVT ptrVT, int returnReg, uint8 operandFlags, bool loadGlobalBaseReg = false,
		bool localDynamic = false)
	{
		let mfi = dag.mMF.mFrame;
		let nodeTys = dag.GetVTList(MVT.Other, MVT.Glue);
		SDLoc loc = ga;
		SDValue tga = default;
		let useTLSDESC = dag.mMF.TargetMachine.mOptions.mEnableTLSDESC;
		var chain = dag.EntryNode;
		SDValue ret = default;
		if (localDynamic && useTLSDESC)
		{
			tga = dag.GetTargetExternalSymbol("_TLS_MODULE_BASE_", ptrVT, operandFlags);
			// Reuse existing GetTLSADDR node if we can find it.
			if (tga.mNode.HasOneUse)
			{
				// TLSDESC uses TGA.
				let tlsDescOp = tga.mNode.FirstUser;
				// CALLSEQ_END uses TGA via a chain and glue.
				let callSeqEndOp = tlsDescOp.GluedUser;
				// CopyFromReg uses CALLSEQ_END via a chain and glue.
				let copyFromRegOp = callSeqEndOp.GluedUser;
				ret = SDValue(copyFromRegOp, 0);
			}
		}
		else
			tga = dag.GetTargetGlobalAddress(ga.mGlobal, loc, ga.GetType(0), ga.mOffset, operandFlags);
		if (!ret.IsValid)
		{
			int32 callType = useTLSDESC ? X86ISD.TLSDESC : (localDynamic ? X86ISD.TLSBASEADDR : X86ISD.TLSADDR);
			chain = dag.GetCallSeqStart(chain, 0, 0, loc);
			if (loadGlobalBaseReg)
			{
				SDValue inGlue = default;
				chain = dag.GetCopyToReg(chain, loc, Register(X86.EBX), dag.GetNode(X86ISD.GlobalBaseReg, loc, ptrVT), inGlue);
				inGlue = chain.GetValue(1);
				chain = dag.GetNode(callType, loc, nodeTys, SDValue[?](chain, tga, inGlue));
			}
			else
				chain = dag.GetNode(callType, loc, nodeTys, SDValue[?](chain, tga));
			chain = dag.GetCallSeqEnd(chain, 0, 0, chain.GetValue(1), loc);
			// TLSADDR will be codegen'ed as call. Inform MFI that function has calls.
			mfi.mHasCalls = true;
			let glue = chain.GetValue(1);
			ret = dag.GetCopyFromReg(chain, loc, Register((uint32)returnReg), ptrVT, glue);
		}
		if (!useTLSDESC)
			return ret;
		int seg = ((X86TargetLowering)dag.mTLI).mSubtarget.Is64Bit ? X86AS.FS : X86AS.GS;
		let ptr = NullPointer(dag, seg);
		let offset = dag.GetLoad(ptrVT, loc, dag.EntryNode, dag.GetIntPtrConstant(0, loc), MachinePointerInfo(ptr));
		return dag.GetNode(ISD.ADD, loc, ptrVT, ret, offset);
	}

	/// Lower ISD::GlobalTLSAddress using the "general dynamic" model, 32 bit
	static SDValue LowerToTLSGeneralDynamicModel32(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT) => GetTLSADDR(dag, ga, ptrVT, X86.EAX, X86II.MO_TLSGD,
		true);

	/// Lower ISD::GlobalTLSAddress using the "general dynamic" model, 64 bit LP64
	static SDValue LowerToTLSGeneralDynamicModel64(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT) => GetTLSADDR(dag, ga, ptrVT, X86.RAX, X86II.MO_TLSGD);

	/// Lower ISD::GlobalTLSAddress using the "general dynamic" model, 64 bit ILP32
	static SDValue LowerToTLSGeneralDynamicModelX32(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT) => GetTLSADDR(dag, ga, ptrVT, X86.EAX, X86II.MO_TLSGD);

	static SDValue LowerToTLSLocalDynamicModel(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT, bool is64Bit, bool is64BitLP64)
	{
		SDLoc loc = ga;
		// Get the start address of the TLS block for this module.
		((X86MachineFunctionInfo)dag.mMF.mInfo).mNumLocalDynamics++;
		SDValue baseValue = default;
		if (is64Bit)
		{
			int returnReg = is64BitLP64 ? X86.RAX : X86.EAX;
			baseValue = GetTLSADDR(dag, ga, ptrVT, returnReg, X86II.MO_TLSLD, false, true);
		}
		else
			baseValue = GetTLSADDR(dag, ga, ptrVT, X86.EAX, X86II.MO_TLSLDM, true, true);
		// Note: the CleanupLocalDynamicTLSPass will remove redundant computations
		// of Base.
		// Build x@dtpoff.
		uint8 operandFlags = X86II.MO_DTPOFF;
		int32 wrapperKind = X86ISD.Wrapper;
		let tga = dag.GetTargetGlobalAddress(ga.mGlobal, loc, ga.GetType(0), ga.mOffset, operandFlags);
		let offset = dag.GetNode(wrapperKind, loc, ptrVT, tga);
		// Add x@dtpoff with the base.
		return dag.GetNode(ISD.ADD, loc, ptrVT, offset, baseValue);
	}

	/// Lower ISD::GlobalTLSAddress using the "initial exec" or "local exec" model.
	static SDValue LowerToTLSExecModel(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT, ThreadLocalMode model, bool is64Bit, bool isPIC)
	{
		SDLoc loc = ga;
		// Get the Thread Pointer, which is %gs:0 (32-bit) or %fs:0 (64-bit).
		let ptr = NullPointer(dag, is64Bit ? X86AS.FS : X86AS.GS);
		let threadPointer = dag.GetLoad(ptrVT, loc, dag.EntryNode, dag.GetIntPtrConstant(0, loc), MachinePointerInfo(ptr));
		uint8 operandFlags = 0;
		// Most TLS accesses are not RIP relative, even on x86-64.  One exception is
		// initialexec.
		int32 wrapperKind = X86ISD.Wrapper;
		if (model == ThreadLocalMode.LocalExec)
			operandFlags = is64Bit ? X86II.MO_TPOFF : X86II.MO_NTPOFF;
		else if (model == ThreadLocalMode.InitialExec)
		{
			if (is64Bit)
			{
				operandFlags = X86II.MO_GOTTPOFF;
				wrapperKind = X86ISD.WrapperRIP;
			}
			else
				operandFlags = isPIC ? X86II.MO_GOTNTPOFF : X86II.MO_INDNTPOFF;
		}
		else
			Runtime.FatalError("Unexpected model");
		// emit "addl x@ntpoff,%eax" (local exec)
		// or "addl x@indntpoff,%eax" (initial exec)
		// or "addl x@gotntpoff(%ebx) ,%eax" (initial exec, 32-bit pic)
		let tga = dag.GetTargetGlobalAddress(ga.mGlobal, loc, ga.GetType(0), ga.mOffset, operandFlags);
		var offset = dag.GetNode(wrapperKind, loc, ptrVT, tga);
		if (model == ThreadLocalMode.InitialExec)
		{
			if (isPIC && !is64Bit)
				offset = dag.GetNode(ISD.ADD, loc, ptrVT, dag.GetNode(X86ISD.GlobalBaseReg, SDLoc(), ptrVT), offset);
			offset = dag.GetLoad(ptrVT, loc, dag.EntryNode, offset, MachinePointerInfo.GOT(dag.mMF));
		}
		// The address of the thread local variable is the add of the thread
		// pointer with the offset of the variable.
		return dag.GetNode(ISD.ADD, loc, ptrVT, threadPointer, offset);
	}

	SDValue LowerGlobalTLSAddress(SDValue op, SelectionDAG dag)
	{
		var op;
		let ga = (GlobalAddressSDNode)op.mNode;
		if (dag.mTLI.mTM.mOptions.mEmulatedTLS)
			return LowerToTLSEmulatedModel(ga, dag);
		let gv = ga.mGlobal;
		let ptrVT = op.Type;
		let positionIndependent = dag.mTLI.mTM.IsPositionIndependent;
		if (mSubtarget.IsTargetELF)
		{
			let model = dag.mTLI.mTM.GetTLSModel(gv);
			switch (model)
			{
			case ThreadLocalMode.GeneralDynamic:
				if (mSubtarget.Is64Bit)
				{
					if (mSubtarget.IsTarget64BitLP64)
						return LowerToTLSGeneralDynamicModel64(ga, dag, ptrVT);
					return LowerToTLSGeneralDynamicModelX32(ga, dag, ptrVT);
				}
				return LowerToTLSGeneralDynamicModel32(ga, dag, ptrVT);
			case ThreadLocalMode.LocalDynamic:
				return LowerToTLSLocalDynamicModel(ga, dag, ptrVT, mSubtarget.Is64Bit, mSubtarget.IsTarget64BitLP64);
			case ThreadLocalMode.InitialExec, ThreadLocalMode.LocalExec:
				return LowerToTLSExecModel(ga, dag, ptrVT, model, mSubtarget.Is64Bit, positionIndependent);
			case ThreadLocalMode.None:
			}
			Runtime.FatalError("Unknown TLS model.");
		}
		if (mSubtarget.IsOSWindows)
			return LowerToTLSWindows(ga, dag, ptrVT, SDLoc(op));
		CodeGenError.Fatal("thread-local variables of this target");
	}

	/// Uses the implicit TLS architecture:
	///   mov     rdx, qword [gs:abs 58H]   ; the pointer to ThreadLocalStorage from the TEB
	///   mov     ecx, dword [rel _tls_index]   ; the index, from the C runtime
	///   mov     rcx, qword [rdx+rcx*8]
	///   mov     eax, .tls$:tlsvar
	///   [rax+rcx] contains the address
	SDValue LowerToTLSWindows(GlobalAddressSDNode ga, SelectionDAG dag, EVT ptrVT, SDLoc loc)
	{
		let chain = dag.EntryNode;
		// Get the Thread Pointer, which is %fs:__tls_array (32-bit) or %gs:0x58 (64-bit). On MinGW, __tls_array is not available, so directly use its
		// literal value of 0x2C.
		let pointer = dag.mContext.GetNull(dag.mContext.GetPointer(mSubtarget.Is64Bit ? 256 : 257));
		let tlsArray = mSubtarget.Is64Bit ? dag.GetIntPtrConstant(0x58, loc) : Triple(mTM.mTriple).IsMinGW ? dag.GetIntPtrConstant(0x2C, loc) :
			dag.GetExternalSymbol("_tls_array", ptrVT);
		let threadPointer = dag.GetLoad(ptrVT, loc, chain, tlsArray, MachinePointerInfo(pointer));
		var res = threadPointer;
		if (ga.mGlobal.mThreadLocal != .LocalExec)
		{
			// Load the _tls_index variable
			var index = dag.GetExternalSymbol("_tls_index", ptrVT);
			if (mSubtarget.Is64Bit)
				index = dag.GetExtLoad(.ZExtLoad, loc, ptrVT, chain, index, MachinePointerInfo(), MVT.i32);
			else
				index = dag.GetLoad(ptrVT, loc, chain, index, MachinePointerInfo());
			let scale = dag.GetConstant(mSubtarget.Is64Bit ? 3 : 2, loc, MVT.i8);
			index = dag.GetNode(ISD.SHL, loc, ptrVT, index, scale);
			res = dag.GetNode(ISD.ADD, loc, ptrVT, threadPointer, index);
		}
		res = dag.GetLoad(ptrVT, loc, chain, res, MachinePointerInfo());
		// Get the offset of start of .tls section
		let symbol = dag.GetTargetGlobalAddress(ga.mGlobal, loc, ga.GetType(0), ga.mOffset, X86II.MO_SECREL);
		let offset = dag.GetNode(X86ISD.Wrapper, loc, ptrVT, symbol);
		// The address of the thread local variable is the add of the thread pointer with the offset of the variable.
		return dag.GetNode(ISD.ADD, loc, ptrVT, res, offset);
	}

	public override bool AddressingModeSupportsTLS(GlobalValue gv)
	{
		var gv;
		if (mSubtarget.Is64Bit && mSubtarget.IsTargetELF)
		{
			let tm = mTM;
			let model = tm.GetTLSModel(gv);
			switch (model)
			{
			case ThreadLocalMode.LocalExec, ThreadLocalMode.InitialExec:
				return true;
			case ThreadLocalMode.None, ThreadLocalMode.LocalDynamic, ThreadLocalMode.GeneralDynamic:
				return false;
			}
		}
		return false;
	}
}
