// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (intrinsics with a chain)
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
	static SDValue GetAVX2GatherNode(int32 opc, SDValue op, SelectionDAG dag, SDValue src, SDValue mask, SDValue baseValue, SDValue index, SDValue scaleOp,
		SDValue chain, X86Subtarget subtarget)
	{
		var op;
		var src;
		var mask;
		var scaleOp;
		SDLoc loc = op;
		let c = scaleOp.mNode as ConstantSDNode;
		// Scale must be constant.
		if (c == null)
			return default;
		let tli = dag.mTLI;
		let scale = dag.GetTargetConstant(c.ZExtValue, loc, tli.GetPointerTy(dag.mDataLayout));
		let maskVT = mask.Type.ChangeVectorElementTypeToInteger();
		let vts = dag.GetVTList(op.Type, MVT.Other);
		// If source is undef or we know it won't be used, use a zero vector
		// to break register dependency.
		// TODO: use undef instead and let BreakFalseDeps deal with it?
		if (src.IsUndef || SDPattern.IsBuildVectorAllOnes(mask.mNode))
			src = GetZeroVector(op.SimpleType, subtarget, dag, loc);
		// Cast mask to an integer type.
		mask = dag.GetBitcast(maskVT, mask);
		let memIntr = (MemIntrinsicSDNode)op.mNode;
		SDValue[?] ops = .(chain, src, mask, baseValue, index, scale);
		let res = dag.GetMemIntrinsicNode(X86ISD.MGATHER, loc, vts, ops, memIntr.mMemoryVT, memIntr.mMMO);
		return dag.GetMergeValues(SDValue[?](res, res.GetValue(1)), loc);
	}

	static SDValue GetGatherNode(SDValue op, SelectionDAG dag, SDValue src, SDValue mask, SDValue baseValue, SDValue index, SDValue scaleOp, SDValue chain,
		X86Subtarget subtarget)
	{
		var op;
		var src;
		var mask;
		var scaleOp;
		let type = op.SimpleType;
		SDLoc loc = op;
		let c = scaleOp.mNode as ConstantSDNode;
		// Scale must be constant.
		if (c == null)
			return default;
		let tli = dag.mTLI;
		let scale = dag.GetTargetConstant(c.ZExtValue, loc, tli.GetPointerTy(dag.mDataLayout));
		let minElts = Math.Min(index.SimpleType.Count, type.Count);
		let maskVT = MVT.Vector(MVT.i1, minElts);
		// We support two versions of the gather intrinsics. One with scalar mask and
		// one with vXi1 mask. Convert scalar to vXi1 if necessary.
		if (mask.Type != maskVT)
			mask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
		let vts = dag.GetVTList(op.Type, MVT.Other);
		// If source is undef or we know it won't be used, use a zero vector
		// to break register dependency.
		// TODO: use undef instead and let BreakFalseDeps deal with it?
		if (src.IsUndef || SDPattern.IsBuildVectorAllOnes(mask.mNode))
			src = GetZeroVector(op.SimpleType, subtarget, dag, loc);
		let memIntr = (MemIntrinsicSDNode)op.mNode;
		SDValue[?] ops = .(chain, src, mask, baseValue, index, scale);
		let res = dag.GetMemIntrinsicNode(X86ISD.MGATHER, loc, vts, ops, memIntr.mMemoryVT, memIntr.mMMO);
		return dag.GetMergeValues(SDValue[?](res, res.GetValue(1)), loc);
	}

	static SDValue GetScatterNode(int32 opc, SDValue op, SelectionDAG dag, SDValue src, SDValue mask, SDValue baseValue, SDValue index, SDValue scaleOp,
		SDValue chain, X86Subtarget subtarget)
	{
		var op;
		var mask;
		var scaleOp;
		SDLoc loc = op;
		let c = scaleOp.mNode as ConstantSDNode;
		// Scale must be constant.
		if (c == null)
			return default;
		let tli = dag.mTLI;
		let scale = dag.GetTargetConstant(c.ZExtValue, loc, tli.GetPointerTy(dag.mDataLayout));
		let minElts = Math.Min(index.SimpleType.Count, src.SimpleType.Count);
		let maskVT = MVT.Vector(MVT.i1, minElts);
		// We support two versions of the scatter intrinsics. One with scalar mask and
		// one with vXi1 mask. Convert scalar to vXi1 if necessary.
		if (mask.Type != maskVT)
			mask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
		let memIntr = (MemIntrinsicSDNode)op.mNode;
		let vts = dag.GetVTList(MVT.Other);
		SDValue[?] ops = .(chain, src, mask, baseValue, index, scale);
		let res = dag.GetMemIntrinsicNode(X86ISD.MSCATTER, loc, vts, ops, memIntr.mMemoryVT, memIntr.mMMO);
		return res;
	}

	static SDValue GetPrefetchNode(int32 opc, SDValue op, SelectionDAG dag, SDValue mask, SDValue baseValue, SDValue index, SDValue scaleOp, SDValue chain,
		X86Subtarget subtarget)
	{
		var scaleOp;
		SDLoc loc = op;
		let c = scaleOp.mNode as ConstantSDNode;
		// Scale must be constant.
		if (c == null)
			return default;
		let tli = dag.mTLI;
		let scale = dag.GetTargetConstant(c.ZExtValue, loc, tli.GetPointerTy(dag.mDataLayout));
		let disp = dag.GetTargetConstant(0, loc, MVT.i32);
		let segment = dag.GetRegister(Register((uint32)0), MVT.i32);
		let maskVT = MVT.Vector(MVT.i1, index.SimpleType.Count);
		let vMask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
		SDValue[?] ops = .(vMask, baseValue, scale, index, disp, segment, chain);
		let res = dag.GetMachineNode(opc, loc, MVT.Other, ops);
		return SDValue(res, 0);
	}

	/// Handles the lowering of builtin intrinsics with chain that return their
	/// value into registers EDX:EAX.
	/// If operand ScrReg is a valid register identifier, then operand 2 of N is
	/// copied to SrcReg. The assumption is that SrcReg is an implicit input to
	/// TargetOpcode.
	/// Returns a Glue value which can be used to add extra copy-from-reg if the
	/// expanded intrinsics implicitly defines extra registers (i.e. not just
	/// EDX:EAX).
	static SDValue ExpandIntrinsicWChainHelper(SDNode n, SDLoc loc, SelectionDAG dag, int32 targetOpcode, int srcReg, X86Subtarget subtarget,
		List<SDValue> results)
	{
		var chain = n[0];
		SDValue glue = default;
		if (srcReg != 0)
		{
			chain = dag.GetCopyToReg(chain, loc, Register((uint32)srcReg), n[2], glue);
			glue = chain.GetValue(1);
		}
		let tys = dag.GetVTList(MVT.Other, MVT.Glue);
		SDValue[?] n1Ops = .(chain, glue);
		let n1 = dag.GetMachineNode(targetOpcode, loc, tys, Span<SDValue>(&n1Ops, (glue.mNode != null) ? 2 : 1));
		chain = SDValue(n1, 0);
		// Reads the content of XCR and returns it in registers EDX:EAX.
		SDValue lo = default;
		SDValue hi = default;
		if (subtarget.Is64Bit)
		{
			lo = dag.GetCopyFromReg(chain, loc, Register(X86.RAX), MVT.i64, SDValue(n1, 1));
			hi = dag.GetCopyFromReg(lo.GetValue(1), loc, Register(X86.RDX), MVT.i64, lo.GetValue(2));
		}
		else
		{
			lo = dag.GetCopyFromReg(chain, loc, Register(X86.EAX), MVT.i32, SDValue(n1, 1));
			hi = dag.GetCopyFromReg(lo.GetValue(1), loc, Register(X86.EDX), MVT.i32, lo.GetValue(2));
		}
		chain = hi.GetValue(1);
		glue = hi.GetValue(2);
		if (subtarget.Is64Bit)
		{
			// Merge the two 32-bit values into a 64-bit one.
			let tmp = dag.GetNode(ISD.SHL, loc, MVT.i64, hi, dag.GetConstant(32, loc, MVT.i8));
			results.Add(dag.GetNode(ISD.OR, loc, MVT.i64, lo, tmp));
			results.Add(chain);
			return glue;
		}
		// Use a buildpair to merge the two 32-bit values into a 64-bit one.
		SDValue[?] ops = .(lo, hi);
		let pair = dag.GetNode(ISD.BUILD_PAIR, loc, MVT.i64, ops);
		results.Add(pair);
		results.Add(chain);
		return glue;
	}

	/// Handles the lowering of builtin intrinsics that read the time stamp counter
	/// (x86_rdtsc and x86_rdtscp). This function is also used to custom lower
	/// READCYCLECOUNTER nodes.
	static void GetReadTimeStampCounter(SDNode n, SDLoc loc, int32 opcode, SelectionDAG dag, X86Subtarget subtarget, List<SDValue> results)
	{
		// The processor's time-stamp counter (a 64-bit MSR) is stored into the
		// EDX:EAX registers. EDX is loaded with the high-order 32 bits of the MSR
		// and the EAX register is loaded with the low-order 32 bits.
		let glue = ExpandIntrinsicWChainHelper(n, loc, dag, opcode, 0, subtarget, results);
		if (opcode != X86.RDTSCP)
			return;
		let chain = results[1];
		// Instruction RDTSCP loads the IA32:TSC_AUX_MSR (address C000_0103H) into
		// the ECX register. Add 'ecx' explicitly to the chain.
		let ecx = dag.GetCopyFromReg(chain, loc, Register(X86.ECX), MVT.i32, glue);
		results[1] = ecx;
		results.Add(ecx.GetValue(1));
	}

	static SDValue LowerREADCYCLECOUNTER(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let results = scope List<SDValue>();
		SDLoc loc = op;
		GetReadTimeStampCounter(op.mNode, loc, X86.RDTSC, dag, subtarget, results);
		return dag.GetMergeValues(results, loc);
	}

	/// Emit Truncating Store with signed or unsigned saturation.
	static SDValue EmitTruncSStore(bool signedSat, SDValue chain, SDLoc loc, SDValue val, SDValue ptr, EVT memVT, MachineMemOperand mmo, SelectionDAG dag)
	{
		let vts = dag.GetVTList(MVT.Other);
		let undef = dag.GetUndef(ptr.Type);
		SDValue[?] ops = .(chain, val, ptr, undef);
		int32 opc = signedSat ? X86ISD.VTRUNCSTORES : X86ISD.VTRUNCSTOREUS;
		return dag.GetMemIntrinsicNode(opc, loc, vts, ops, memVT, mmo);
	}

	/// Emit Masked Truncating Store with signed or unsigned saturation.
	static SDValue EmitMaskedTruncSStore(bool signedSat, SDValue chain, SDLoc loc, SDValue val, SDValue ptr, SDValue mask, EVT memVT, MachineMemOperand mmo,
		SelectionDAG dag)
	{
		let vts = dag.GetVTList(MVT.Other);
		SDValue[?] ops = .(chain, val, ptr, mask);
		int32 opc = signedSat ? X86ISD.VMTRUNCSTORES : X86ISD.VMTRUNCSTOREUS;
		return dag.GetMemIntrinsicNode(opc, loc, vts, ops, memVT, mmo);
	}

	public static bool IsExtendedSwiftAsyncFrameSupported(X86Subtarget subtarget, MachineFunction mf)
	{
		if (!subtarget.Is64Bit)
			return false;
		// 64-bit targets support extended Swift async frame setup,
		// except for targets that use the windows 64 prologue.
		return !subtarget.IsOSWindows;
	}

	static SDValue LowerINTRINSICWCHAIN(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let intNo = IntrinsicName(op.mNode, 1);
		let intrData = X86IntrinsicData.GetWithChain(intNo);
		if (intrData == null)
		{
			switch (intNo)
			{
			case "llvm.swift.async.context.addr":
				SDLoc loc = op;
				let mf = dag.mMF;
				let x86fi = (X86MachineFunctionInfo)mf.mInfo;
				if (IsExtendedSwiftAsyncFrameSupported(subtarget, mf))
				{
					mf.mFrame.mIsFrameAddressTaken = true;
					x86fi.mHasSwiftAsyncContext = true;
					let chain = op.mNode[0];
					let copyRBP = dag.GetCopyFromReg(chain, loc, Register(X86.RBP), MVT.i64);
					let result = SDValue(dag.GetMachineNode(X86.SUB64ri32, loc, MVT.i64, copyRBP, dag.GetTargetConstant(8, loc, MVT.i32)), 0);
					// Return { result, chain }.
					return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, result, copyRBP.GetValue(1));
				}
				else
				{
					// No special extended frame, create or reuse an existing stack slot.
					int ptrSize = subtarget.Is64Bit ? 8 : 4;
					if (!x86fi.mSwiftAsyncContextFrameIndex.HasValue)
						x86fi.mSwiftAsyncContextFrameIndex = mf.mFrame.CreateObject(ptrSize, (uint64)ptrSize, false);
					let result = dag.GetFrameIndex(x86fi.mSwiftAsyncContextFrameIndex.Value, (ptrSize == 8) ? MVT.i64 : MVT.i32);
					// Return { result, chain }.
					return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, result, op.mNode[0]);
				}
			case "llvm.x86.seh.ehregnode", "llvm.x86.seh.ehguard":
				let ehInfo = dag.mMF.mWinEHInfo;
				if (ehInfo == null)
					CodeGenError.Fatal(scope $"{intNo} only lives in functions using WinEH");
				// Cast the operand to an alloca, and remember the frame index.
				let slot = op.mNode[2].mNode as FrameIndexSDNode;
				if (slot == null)
					CodeGenError.Fatal(scope $"{intNo} expects a static alloca");
				if (intNo == "llvm.x86.seh.ehguard")
					ehInfo.mEHGuardFrameIndex = slot.mIndex;
				else
					ehInfo.mEHRegNodeFrameIndex = slot.mIndex;
				// Return the chain operand without making any DAG nodes.
				return op.mNode[0];
			case "llvm.x86.rdpkru":
				SDLoc loc = op;
				let vts = dag.GetVTList(MVT.i32, MVT.Other);
				// Create a RDPKRU node and pass 0 to the ECX parameter.
				return dag.GetNode(X86ISD.RDPKRU, loc, vts, op[0], dag.GetConstant(0, loc, MVT.i32));
			case "llvm.x86.wrpkru":
				SDLoc loc = op;
				// Create a WRPKRU node, pass the input to the EAX parameter,  and pass 0
				// to the EDX and ECX parameters.
				return dag.GetNode(X86ISD.WRPKRU, loc, MVT.Other, op[0], op[2], dag.GetConstant(0, loc, MVT.i32), dag.GetConstant(0, loc, MVT.i32));
			case "llvm.asan.check.memaccess":
				// Mark this as adjustsStack because it will be lowered to a call.
				dag.mMF.mFrame.mAdjustsStack = true;
				// Don't do anything here, we will expand these intrinsics out later.
				return op;
			case "llvm.x86.flags.read.u32", "llvm.x86.flags.read.u64", "llvm.x86.flags.write.u32", "llvm.x86.flags.write.u64":
				// We need a frame pointer because this will get lowered to a PUSH/POP
				// sequence.
				let mfi = dag.mMF.mFrame;
				mfi.mHasCopyImplyingStackAdjustment = true;
				// Don't do anything here, we will expand these intrinsics out later
				// during FinalizeISel in EmitInstrWithCustomInserter.
				return op;
			case "llvm.x86.lwpins32", "llvm.x86.lwpins64", "llvm.x86.umwait", "llvm.x86.tpause":
				SDLoc loc = op;
				let chain = op.mNode[0];
				let vts = dag.GetVTList(MVT.i32, MVT.Other);
				int32 opcode = 0;
				switch (intNo)
				{
				case "llvm.x86.umwait":
					opcode = X86ISD.UMWAIT;
				case "llvm.x86.tpause":
					opcode = X86ISD.TPAUSE;
				case "llvm.x86.lwpins32", "llvm.x86.lwpins64":
					opcode = X86ISD.LWPINS;
				default:
					Runtime.FatalError("Impossible intrinsic");
				}
				let operation = dag.GetNode(opcode, loc, vts, chain, op.mNode[2], op.mNode[3], op.mNode[4]);
				let setCC = GetSetCC(X86.COND_B, operation.GetValue(0), loc, dag);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, setCC, operation.GetValue(1));
			case "llvm.x86.enqcmd", "llvm.x86.enqcmds":
				SDLoc loc = op;
				let chain = op[0];
				let vts = dag.GetVTList(MVT.i32, MVT.Other);
				int32 opcode = 0;
				switch (intNo)
				{
				case "llvm.x86.enqcmd":
					opcode = X86ISD.ENQCMD;
				case "llvm.x86.enqcmds":
					opcode = X86ISD.ENQCMDS;
				default:
					Runtime.FatalError("Impossible intrinsic!");
				}
				let operation = dag.GetNode(opcode, loc, vts, chain, op[2], op[3]);
				let setCC = GetSetCC(X86.COND_E, operation.GetValue(0), loc, dag);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, setCC, operation.GetValue(1));
			case "llvm.x86.aesenc128kl", "llvm.x86.aesdec128kl", "llvm.x86.aesenc256kl", "llvm.x86.aesdec256kl":
				SDLoc loc = op;
				let vts = dag.GetVTList(MVT.v2i64, MVT.i32, MVT.Other);
				let chain = op[0];
				int32 opcode = 0;
				switch (intNo)
				{
				case "llvm.x86.aesenc128kl":
					opcode = X86ISD.AESENC128KL;
				case "llvm.x86.aesdec128kl":
					opcode = X86ISD.AESDEC128KL;
				case "llvm.x86.aesenc256kl":
					opcode = X86ISD.AESENC256KL;
				case "llvm.x86.aesdec256kl":
					opcode = X86ISD.AESDEC256KL;
				default:
					Runtime.FatalError("Impossible intrinsic");
				}
				let memIntr = (MemIntrinsicSDNode)op.mNode;
				let mmo = memIntr.mMMO;
				let memVT = memIntr.mMemoryVT;
				let operation = dag.GetMemIntrinsicNode(opcode, loc, vts, SDValue[?](chain, op[2], op[3]), memVT, mmo);
				let zf = GetSetCC(X86.COND_E, operation.GetValue(1), loc, dag);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, SDValue[?](zf, operation.GetValue(0), operation.GetValue(2)));
			case "llvm.x86.aesencwide128kl", "llvm.x86.aesdecwide128kl", "llvm.x86.aesencwide256kl", "llvm.x86.aesdecwide256kl":
				SDLoc loc = op;
				let vts = dag.GetVTList(EVT[?](MVT.i32, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.v2i64, MVT.Other));
				let chain = op[0];
				int32 opcode = 0;
				switch (intNo)
				{
				case "llvm.x86.aesencwide128kl":
					opcode = X86ISD.AESENCWIDE128KL;
				case "llvm.x86.aesdecwide128kl":
					opcode = X86ISD.AESDECWIDE128KL;
				case "llvm.x86.aesencwide256kl":
					opcode = X86ISD.AESENCWIDE256KL;
				case "llvm.x86.aesdecwide256kl":
					opcode = X86ISD.AESDECWIDE256KL;
				default:
					Runtime.FatalError("Impossible intrinsic");
				}
				let memIntr = (MemIntrinsicSDNode)op.mNode;
				let mmo = memIntr.mMMO;
				let memVT = memIntr.mMemoryVT;
				let operation = dag.GetMemIntrinsicNode(opcode, loc, vts, SDValue[?](chain, op[2], op[3], op[4], op[5], op[6], op[7], op[8], op[9], op[10]), memVT,
					mmo);
				let zf = GetSetCC(X86.COND_E, operation.GetValue(0), loc, dag);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, SDValue[?](zf, operation.GetValue(1), operation.GetValue(2), operation.GetValue(3),
					operation.GetValue(4), operation.GetValue(5), operation.GetValue(6), operation.GetValue(7), operation.GetValue(8), operation.GetValue(9)));
			case "llvm.x86.testui":
				SDLoc loc = op;
				let chain = op[0];
				let vts = dag.GetVTList(MVT.i32, MVT.Other);
				let operation = dag.GetNode(X86ISD.TESTUI, loc, vts, chain);
				let setCC = GetSetCC(X86.COND_B, operation.GetValue(0), loc, dag);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, setCC, operation.GetValue(1));
			case "llvm.x86.atomic.bts.rm", "llvm.x86.atomic.btc.rm", "llvm.x86.atomic.btr.rm":
				SDLoc loc = op;
				let type = op.SimpleType;
				var chain = op[0];
				let op1 = op[2];
				let op2 = op[3];
				int32 opc = (intNo == "llvm.x86.atomic.bts.rm") ? X86ISD.LBTS_RM : ((intNo == "llvm.x86.atomic.btc.rm") ? X86ISD.LBTC_RM : X86ISD.LBTR_RM);
				let mmo = ((MemIntrinsicSDNode)op.mNode).mMMO;
				var res = dag.GetMemIntrinsicNode(opc, loc, dag.GetVTList(MVT.i32, MVT.Other), SDValue[?](chain, op1, op2), type, mmo);
				chain = res.GetValue(1);
				res = dag.GetZExtOrTrunc(GetSetCC(X86.COND_B, res, loc, dag), loc, type);
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, res, chain);
			case "llvm.x86.atomic.bts", "llvm.x86.atomic.btc", "llvm.x86.atomic.btr":
				SDLoc loc = op;
				let type = op.SimpleType;
				var chain = op[0];
				let op1 = op[2];
				let op2 = op[3];
				int32 opc = (intNo == "llvm.x86.atomic.bts") ? X86ISD.LBTS : ((intNo == "llvm.x86.atomic.btc") ? X86ISD.LBTC : X86ISD.LBTR);
				let size = dag.GetConstant((uint64)type.ScalarBits, loc, MVT.i32);
				let mmo = ((MemIntrinsicSDNode)op.mNode).mMMO;
				var res = dag.GetMemIntrinsicNode(opc, loc, dag.GetVTList(MVT.i32, MVT.Other), SDValue[?](chain, op1, op2, size), type, mmo);
				chain = res.GetValue(1);
				res = dag.GetZExtOrTrunc(GetSetCC(X86.COND_B, res, loc, dag), loc, type);
				int imm = (int)op2.mNode.AsZExtValue;
				if (imm != 0)
					res = dag.GetNode(ISD.SHL, loc, type, res, dag.GetShiftAmountConstant((uint64)imm, type, loc));
				return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, res, chain);
			case "llvm.x86.cmpccxadd32", "llvm.x86.cmpccxadd64":
				SDLoc loc = op;
				let chain = op[0];
				let addr = op[2];
				let src1 = op[3];
				let src2 = op[4];
				let cc = op[5];
				let mmo = ((MemIntrinsicSDNode)op.mNode).mMMO;
				let operation = dag.GetMemIntrinsicNode(X86ISD.CMPCCXADD, loc, op.mNode.mTypes, SDValue[?](chain, addr, src1, src2, cc), MVT.i32, mmo);
				return operation;
			case "llvm.x86.aadd32", "llvm.x86.aadd64", "llvm.x86.aand32", "llvm.x86.aand64", "llvm.x86.aor32", "llvm.x86.aor64", "llvm.x86.axor32",
				"llvm.x86.axor64":
				SDLoc loc = op;
				let chain = op[0];
				let op1 = op[2];
				let op2 = op[3];
				let type = op2.SimpleType;
				int32 opc = 0;
				switch (intNo)
				{
				case "llvm.x86.aadd32", "llvm.x86.aadd64":
					opc = X86ISD.AADD;
				case "llvm.x86.aand32", "llvm.x86.aand64":
					opc = X86ISD.AAND;
				case "llvm.x86.aor32", "llvm.x86.aor64":
					opc = X86ISD.AOR;
				case "llvm.x86.axor32", "llvm.x86.axor64":
					opc = X86ISD.AXOR;
				default:
					Runtime.FatalError("Unknown Intrinsic");
				}
				let mmo = ((MemSDNode)op.mNode).mMMO;
				return dag.GetMemIntrinsicNode(opc, loc, op.mNode.mTypes, SDValue[?](chain, op1, op2), type, mmo);
			case "llvm.x86.atomic.add.cc", "llvm.x86.atomic.sub.cc", "llvm.x86.atomic.or.cc", "llvm.x86.atomic.and.cc", "llvm.x86.atomic.xor.cc":
				SDLoc loc = op;
				var chain = op[0];
				let op1 = op[2];
				let op2 = op[3];
				let cc = (int)op.GetConstantOperand(4);
				let type = op2.SimpleType;
				int32 opc = 0;
				switch (intNo)
				{
				case "llvm.x86.atomic.add.cc":
					opc = X86ISD.LADD;
				case "llvm.x86.atomic.sub.cc":
					opc = X86ISD.LSUB;
				case "llvm.x86.atomic.or.cc":
					opc = X86ISD.LOR;
				case "llvm.x86.atomic.and.cc":
					opc = X86ISD.LAND;
				case "llvm.x86.atomic.xor.cc":
					opc = X86ISD.LXOR;
				default:
					Runtime.FatalError("Unknown Intrinsic");
				}
				let mmo = ((MemIntrinsicSDNode)op.mNode).mMMO;
				let lockArith = dag.GetMemIntrinsicNode(opc, loc, dag.GetVTList(MVT.i32, MVT.Other), SDValue[?](chain, op1, op2), type, mmo);
				chain = lockArith.GetValue(1);
				return dag.GetMergeValues(SDValue[?](GetSetCC(cc, lockArith, loc, dag), chain), loc);
			}
			return default;
		}
		SDLoc loc = op;
		switch (intrData.mType)
		{
		case X86IntrinsicType.RDSEED, X86IntrinsicType.RDRAND:
			// Emit the node with the right value type.
			let vts = dag.GetVTList(op.mNode.GetType(0), MVT.i32, MVT.Other);
			let result = dag.GetNode(intrData.mOpc0, loc, vts, op[0]);
			// If the value returned by RDRAND/RDSEED was valid (CF=1), return 1.
			// Otherwise return the value from Rand, which is always 0, casted to i32.
			SDValue[?] ops = .(dag.GetZExtOrTrunc(result, loc, op.mNode.GetType(1)), dag.GetConstant(1, loc, op.mNode.GetType(1)),
				dag.GetTargetConstant((uint64)X86.COND_B, loc, MVT.i8), SDValue(result.mNode, 1));
			let isValid = dag.GetNode(X86ISD.CMOV, loc, op.mNode.GetType(1), ops);
			// Return { result, isValid, chain }.
			return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, result, isValid, SDValue(result.mNode, 2));
		case X86IntrinsicType.GATHER_AVX2:
			let chain = op[0];
			let src = op[2];
			let baseValue = op[3];
			let index = op[4];
			let mask = op[5];
			let scale = op[6];
			return GetAVX2GatherNode(intrData.mOpc0, op, dag, src, mask, baseValue, index, scale, chain, subtarget);
		case X86IntrinsicType.GATHER:
			//gather(v1, mask, index, base, scale);
			let chain = op[0];
			let src = op[2];
			let baseValue = op[3];
			let index = op[4];
			let mask = op[5];
			let scale = op[6];
			return GetGatherNode(op, dag, src, mask, baseValue, index, scale, chain, subtarget);
		case X86IntrinsicType.SCATTER:
			//scatter(base, mask, index, v1, scale);
			let chain = op[0];
			let baseValue = op[2];
			let mask = op[3];
			let index = op[4];
			let src = op[5];
			let scale = op[6];
			return GetScatterNode(intrData.mOpc0, op, dag, src, mask, baseValue, index, scale, chain, subtarget);
		case X86IntrinsicType.PREFETCH:
			let hintVal = op.GetConstantOperandAPInt(6);
			int32 opcode = (hintVal == 2) ? intrData.mOpc1 : intrData.mOpc0;
			let chain = op[0];
			let mask = op[2];
			let index = op[3];
			let baseValue = op[4];
			let scale = op[5];
			return GetPrefetchNode(opcode, op, dag, mask, baseValue, index, scale, chain, subtarget);
		// Read Time Stamp Counter (RDTSC) and Processor ID (RDTSCP).
		case X86IntrinsicType.RDTSC:
			let results = scope List<SDValue>();
			GetReadTimeStampCounter(op.mNode, loc, intrData.mOpc0, dag, subtarget, results);
			return dag.GetMergeValues(results, loc);
		// Read Performance Monitoring Counters.
		case X86IntrinsicType.RDPMC, X86IntrinsicType.RDPRU, X86IntrinsicType.XGETBV:
			let results = scope List<SDValue>();
			// RDPMC uses ECX to select the index of the performance counter to read.
			// RDPRU uses ECX to select the processor register to read.
			// XGETBV uses ECX to select the index of the XCR register to return.
			// The result is stored into registers EDX:EAX.
			ExpandIntrinsicWChainHelper(op.mNode, loc, dag, intrData.mOpc0, X86.ECX, subtarget, results);
			return dag.GetMergeValues(results, loc);
		// XTEST intrinsics.
		case X86IntrinsicType.XTEST:
			let vts = dag.GetVTList(op.mNode.GetType(0), MVT.Other);
			let inTrans = dag.GetNode(intrData.mOpc0, loc, vts, op[0]);
			let setCC = GetSetCC(X86.COND_NE, inTrans, loc, dag);
			let ret = dag.GetNode(ISD.ZERO_EXTEND, loc, op.mNode.GetType(0), setCC);
			return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, ret, SDValue(inTrans.mNode, 1));
		case X86IntrinsicType.TRUNCATE_TO_MEM_VI8, X86IntrinsicType.TRUNCATE_TO_MEM_VI16, X86IntrinsicType.TRUNCATE_TO_MEM_VI32:
			let mask = op[4];
			let dataToTruncate = op[3];
			let addr = op[2];
			let chain = op[0];
			let memIntr = op.mNode as MemIntrinsicSDNode;
			let memVT = memIntr.mMemoryVT;
			let truncationOp = intrData.mOpc0;
			switch (truncationOp)
			{
			case X86ISD.VTRUNC:
				if (SDPattern.IsAllOnesConstant(mask))
					return dag.GetTruncStore(chain, loc, dataToTruncate, addr, memVT, memIntr.mMMO);
				let maskVT = MVT.Vector(MVT.i1, memVT.Count);
				let vMask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
				let offset = dag.GetUndef(vMask.Type);
				return dag.GetMaskedStore(chain, loc, dataToTruncate, addr, offset, vMask, memVT, memIntr.mMMO, MemIndexedMode.Unindexed, true);
			case X86ISD.VTRUNCUS, X86ISD.VTRUNCS:
				let isSigned = truncationOp == X86ISD.VTRUNCS;
				if (SDPattern.IsAllOnesConstant(mask))
					return EmitTruncSStore(isSigned, chain, loc, dataToTruncate, addr, memVT, memIntr.mMMO, dag);
				let maskVT = MVT.Vector(MVT.i1, memVT.Count);
				let vMask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
				return EmitMaskedTruncSStore(isSigned, chain, loc, dataToTruncate, addr, vMask, memVT, memIntr.mMMO, dag);
			default:
				Runtime.FatalError("Unsupported truncstore intrinsic");
			}
		case X86IntrinsicType.INTR_TYPE_CAST_MMX:
			return default;
		default:
			Runtime.FatalError("Unknown Intrinsic Type");
		// handled in combineINTRINSIC_*
		}
	}
}
