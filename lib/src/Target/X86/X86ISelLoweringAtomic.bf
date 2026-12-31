// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (atomic operations)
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
	/// Emit a locked operation on a stack location which does not change any
	/// memory location, but does involve a lock prefix.  Location is chosen to be
	/// a) very likely accessed only by a single thread to minimize cache traffic,
	/// and b) definitely dereferenceable.  Returns the new Chain result.
	static SDValue EmitLockedStackOp(SelectionDAG dag, X86Subtarget subtarget, SDValue chain, SDLoc loc)
	{
		// Implementation notes:
		// 1) LOCK prefix creates a full read/write reordering barrier for memory
		// operations issued by the current processor.  As such, the location
		// referenced is not relevant for the ordering properties of the instruction.
		// See: Intel® 64 and IA-32 ArchitecturesSoftware Developer’s Manual,
		// 8.2.3.9  Loads and Stores Are Not Reordered with Locked Instructions
		// 2) Using an immediate operand appears to be the best encoding choice
		// here since it doesn't require an extra register.
		// 3) OR appears to be very slightly faster than ADD. (Though, the difference
		// is small enough it might just be measurement noise.)
		// 4) When choosing offsets, there are several contributing factors:
		//   a) If there's no redzone, we default to TOS.  (We could allocate a cache
		//      line aligned stack object to improve this case.)
		//   b) To minimize our chances of introducing a false dependence, we prefer
		//      to offset the stack usage from TOS slightly.
		//   c) To minimize concerns about cross thread stack usage - in particular,
		//      the idiomatic MyThreadPool.run([&StackVars]() {...}) pattern which
		//      captures state in the TOS frame and accesses it from many threads -
		//      we want to use an offset such that the offset is in a distinct cache
		//      line from the TOS frame.
		// For a general discussion of the tradeoffs and benchmark results, see:
		// https://shipilev.net/blog/2014/on-the-fence-with-dependencies/
		let mf = dag.mMF;
		int spOffset = (subtarget.Is64Bit && !subtarget.IsCallingConvWin64(mf.mSource.mCallingConv) && !mf.mSource.HasFnAttribute(.NoRedZone)) ? -64 : 0;
		if (subtarget.Is64Bit)
		{
			let zero = dag.GetTargetConstant(0, loc, MVT.i32);
			SDValue[?] ops = .(dag.GetRegister(Register(X86.RSP), MVT.i64), dag.GetTargetConstant(1, loc, MVT.i8), dag.GetRegister(Register((uint32)0), MVT.i64),
				dag.GetTargetConstant((uint64)spOffset, loc, MVT.i32), dag.GetRegister(Register((uint32)0), MVT.i16), zero, chain);
			let res = dag.GetMachineNode(X86.OR32mi8Locked, loc, MVT.i32, MVT.Other, ops);
			return SDValue(res, 1);
		}
		let zero = dag.GetTargetConstant(0, loc, MVT.i32);
		SDValue[?] ops = .(dag.GetRegister(Register(X86.ESP), MVT.i32), dag.GetTargetConstant(1, loc, MVT.i8), dag.GetRegister(Register((uint32)0), MVT.i32),
			dag.GetTargetConstant((uint64)spOffset, loc, MVT.i32), dag.GetRegister(Register((uint32)0), MVT.i16), zero, chain);
		let res = dag.GetMachineNode(X86.OR32mi8Locked, loc, MVT.i32, MVT.Other, ops);
		return SDValue(res, 1);
	}

	static SDValue LowerATOMICFENCE(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		// The number of upstream, as the builder writes it: sequentially consistent is 7.
		let fenceOrdering = op.GetConstantOperand(1);
		let fenceSSID = (uint8)op.GetConstantOperand(2);
		// The only fence that needs an instruction is a sequentially-consistent
		// cross-thread fence.
		if ((fenceOrdering == 7) && (fenceSSID == 1))
		{
			if (!subtarget.AvoidMFence && subtarget.HasMFence)
				return dag.GetNode(X86ISD.MFENCE, loc, MVT.Other, op[0]);
			let chain = op[0];
			return EmitLockedStackOp(dag, subtarget, chain, loc);
		}
		// MEMBARRIER is a compiler barrier; it codegens to a no-op.
		return dag.GetNode(ISD.MEMBARRIER, loc, MVT.Other, op[0]);
	}

	static SDValue LowerCMPSWAP(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let t = op.SimpleType;
		SDLoc loc = op;
		int reg = 0;
		int size = 0;
		switch (t)
		{
		case MVT.i8:
			reg = X86.AL;
			size = 1;
		case MVT.i16:
			reg = X86.AX;
			size = 2;
		case MVT.i32:
			reg = X86.EAX;
			size = 4;
		case MVT.i64:
			reg = X86.RAX;
			size = 8;
		default:
			Runtime.FatalError("Invalid value type!");
		}
		let cpIn = dag.GetCopyToReg(op[0], loc, Register((uint32)reg), op[2], SDValue());
		SDValue[?] ops = .(cpIn.GetValue(0), op[1], op[3], dag.GetTargetConstant((uint64)size, loc, MVT.i8), cpIn.GetValue(1));
		let tys = dag.GetVTList(MVT.Other, MVT.Glue);
		let mmo = ((AtomicSDNode)op.mNode).mMMO;
		let result = dag.GetMemIntrinsicNode(X86ISD.LCMPXCHG_DAG, loc, tys, ops, t, mmo);
		let cpOut = dag.GetCopyFromReg(result.GetValue(0), loc, Register((uint32)reg), t, result.GetValue(1));
		let eflags = dag.GetCopyFromReg(cpOut.GetValue(1), loc, Register(X86.EFLAGS), MVT.i32, cpOut.GetValue(2));
		let success = GetSetCC(X86.COND_E, eflags, loc, dag);
		return dag.GetNode(ISD.MERGE_VALUES, loc, op.mNode.mTypes, cpOut, success, eflags.GetValue(1));
	}

	static SDValue LowerAtomicArithWithLOCK(SDValue n, SelectionDAG dag, X86Subtarget subtarget)
	{
		var n;
		int32 newOpc = 0;
		switch (n.mNode.mOpcode)
		{
		case ISD.ATOMIC_LOAD_ADD:
			newOpc = X86ISD.LADD;
		case ISD.ATOMIC_LOAD_SUB:
			newOpc = X86ISD.LSUB;
		case ISD.ATOMIC_LOAD_OR:
			newOpc = X86ISD.LOR;
		case ISD.ATOMIC_LOAD_XOR:
			newOpc = X86ISD.LXOR;
		case ISD.ATOMIC_LOAD_AND:
			newOpc = X86ISD.LAND;
		default:
			Runtime.FatalError("Unknown ATOMIC_LOAD_ opcode");
		}
		let mmo = ((MemSDNode)n.mNode).mMMO;
		return dag.GetMemIntrinsicNode(newOpc, n, dag.GetVTList(MVT.i32, MVT.Other), SDValue[?](n.mNode[0], n.mNode[1], n.mNode[2]), n.mNode.GetSimpleType(0),
			mmo);
	}

	/// Lower atomic_load_ops into LOCK-prefixed operations.
	static SDValue LowerAtomicArith(SDValue n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let an = (AtomicSDNode)n.mNode;
		let chain = n.mNode[0];
		let lhs = n.mNode[1];
		let rhs = n.mNode[2];
		int32 opc = n.mNode.mOpcode;
		let type = n.mNode.GetSimpleType(0);
		SDLoc loc = n;
		// We can lower atomic_load_add into LXADD. However, any other atomicrmw op
		// can only be lowered when the result is unused.  They should have already
		// been transformed into a cmpxchg loop in AtomicExpand.
		if (n.mNode.HasAnyUseOfValue(0))
		{
			// Handle (atomic_load_sub p, v) as (atomic_load_add p, -v), to be able to
			// select LXADD if LOCK_SUB can't be selected.
			// Handle (atomic_load_xor p, SignBit) as (atomic_load_add p, SignBit) so we
			// can use LXADD as opposed to cmpxchg.
			if ((opc == ISD.ATOMIC_LOAD_SUB) || ((opc == ISD.ATOMIC_LOAD_XOR) && SDPattern.IsMinSignedConstant(rhs)))
				return dag.GetAtomic(ISD.ATOMIC_LOAD_ADD, loc, type, chain, lhs, dag.GetNegative(rhs, loc, type), an.mMMO);
			return n;
		}
		// Specialized lowering for the canonical form of an idemptotent atomicrmw.
		// The core idea here is that since the memory location isn't actually
		// changing, all we need is a lowering for the *ordering* impacts of the
		// atomicrmw.  As such, we can chose a different operation and memory
		// location to minimize impact on other code.
		// The above holds unless the node is marked volatile in which
		// case it needs to be preserved according to the langref.
		if ((opc == ISD.ATOMIC_LOAD_OR) && SDPattern.IsNullConstant(rhs) && !an.IsVolatile)
		{
			// On X86, the only ordering which actually requires an instruction is
			// seq_cst which isn't SingleThread, everything just needs to be preserved
			// during codegen and then dropped. Note that we expect (but don't assume),
			// that orderings other than seq_cst and acq_rel have been canonicalized to
			// a store or load.
			if ((an.mMMO.mOrdering == AtomicOrdering.SequentiallyConsistent) && String.IsNullOrEmpty(an.mMMO.mSyncScope))
			{
				// Prefer a locked operation against a stack location to minimize cache
				// traffic.  This assumes that stack locations are very likely to be
				// accessed only by the owning thread.
				let newChain = EmitLockedStackOp(dag, subtarget, chain, loc);
				// NOTE: The getUNDEF is needed to give something for the unused result 0.
				return dag.GetNode(ISD.MERGE_VALUES, loc, n.mNode.mTypes, dag.GetUndef(type), newChain);
			}
			// MEMBARRIER is a compiler barrier; it codegens to a no-op.
			let newChain = dag.GetNode(ISD.MEMBARRIER, loc, MVT.Other, chain);
			// NOTE: The getUNDEF is needed to give something for the unused result 0.
			return dag.GetNode(ISD.MERGE_VALUES, loc, n.mNode.mTypes, dag.GetUndef(type), newChain);
		}
		let lockOp = LowerAtomicArithWithLOCK(n, dag, subtarget);
		// RAUW the chain, but don't worry about the result, as it's unused.
		// NOTE: The getUNDEF is needed to give something for the unused result 0.
		return dag.GetNode(ISD.MERGE_VALUES, loc, n.mNode.mTypes, dag.GetUndef(type), lockOp.GetValue(1));
	}

	static SDValue LowerATOMICSTORE(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let node = (AtomicSDNode)op.mNode;
		SDLoc loc = node;
		let type = node.mMemoryVT;
		let isSeqCst = node.mMMO.mOrdering == AtomicOrdering.SequentiallyConsistent;
		let isTypeLegal = dag.mTLI.IsTypeLegal(type);
		// If this store is not sequentially consistent and the type is legal
		// we can just keep it.
		if (!isSeqCst && isTypeLegal)
			return op;
		if (!isTypeLegal && !subtarget.UseSoftFloat && !dag.mMF.mSource.HasFnAttribute(.NoImplicitFloat))
		{
			SDValue chain = default;
			// For illegal i128 atomic_store, when AVX is enabled, we can simply emit a
			// vector store.
			if ((type == MVT.i128) && subtarget.Is64Bit && subtarget.HasAVX)
			{
				let vecVal = dag.GetBitcast(MVT.v2i64, node.Val);
				chain = dag.GetStore(node.Chain, loc, vecVal, node.BasePtr, node.mMMO);
			}
			// For illegal i64 atomic_stores, we can try to use MOVQ or MOVLPS if SSE
			// is enabled.
			if (type == MVT.i64)
			{
				let bcValue = SDPattern.PeekThroughBitcasts(node.Val);
				if ((bcValue.Type == MVT.f64) && (subtarget.HasX87 || subtarget.HasSSE2))
				{
					// If the i64 was bitcast from a f64 then we can do the f64 atomic store
					// directly with FSTPL/MOVSD.
					chain = dag.GetStore(node.Chain, loc, bcValue, node.BasePtr, node.mMMO);
				}
				else if (subtarget.HasSSE1)
				{
					var sclToVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, node.Val);
					let stVT = subtarget.HasSSE2 ? MVT.v2i64 : MVT.v4f32;
					sclToVec = dag.GetBitcast(stVT, sclToVec);
					let tys = dag.GetVTList(MVT.Other);
					SDValue[?] ops = .(node.Chain, sclToVec, node.BasePtr);
					chain = dag.GetMemIntrinsicNode(X86ISD.VEXTRACT_STORE, loc, tys, ops, MVT.i64, node.mMMO);
				}
				else if (subtarget.HasX87)
				{
					// First load this into an 80-bit X87 register using a stack temporary.
					// This will put the whole integer into the significand.
					let stackPtr = dag.CreateStackTemporary(MVT.i64);
					let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
					let mpi = MachinePointerInfo.FixedStack(dag.mMF, spfi);
					chain = dag.GetStore(node.Chain, loc, node.Val, stackPtr, mpi, uint64(), .Store);
					let tys = dag.GetVTList(MVT.f80, MVT.Other);
					SDValue[?] ldOps = .(chain, stackPtr);
					let value = dag.GetMemIntrinsicNode(X86ISD.FILD, loc, tys, ldOps, MVT.i64, mpi, 0, .Load);
					chain = value.GetValue(1);
					// Now use an FIST to do the atomic store.
					SDValue[?] storeOps = .(chain, value, node.BasePtr);
					chain = dag.GetMemIntrinsicNode(X86ISD.FIST, loc, dag.GetVTList(MVT.Other), storeOps, MVT.i64, node.mMMO);
				}
			}
			if (chain.IsValid)
			{
				// If this is a sequentially consistent store, also emit an appropriate
				// barrier.
				if (isSeqCst)
					chain = EmitLockedStackOp(dag, subtarget, chain, loc);
				return chain;
			}
		}
		// Convert seq_cst store -> xchg
		// Convert wide store -> swap (-> cmpxchg8b/cmpxchg16b)
		// FIXME: 16-byte ATOMIC_SWAP isn't actually hooked up at the moment.
		let swap = dag.GetAtomic(ISD.ATOMIC_SWAP, loc, node.mMemoryVT, node[0], node[2], node[1], node.mMMO);
		return swap.GetValue(1);
	}
}
