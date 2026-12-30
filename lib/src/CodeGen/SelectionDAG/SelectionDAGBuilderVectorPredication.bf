// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (constrained floating-point operations and vector predication)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	/// The node of a constrained operation, or -1 for another intrinsic.
	static int32 GetConstrainedOpcode(IntrinsicID id)
	{
		switch (id)
		{
		case .ExperimentalConstrainedFadd: return ISD.STRICT_FADD;
		case .ExperimentalConstrainedFsub: return ISD.STRICT_FSUB;
		case .ExperimentalConstrainedFmul: return ISD.STRICT_FMUL;
		case .ExperimentalConstrainedFdiv: return ISD.STRICT_FDIV;
		case .ExperimentalConstrainedFrem: return ISD.STRICT_FREM;
		case .ExperimentalConstrainedFpext: return ISD.STRICT_FP_EXTEND;
		case .ExperimentalConstrainedSitofp: return ISD.STRICT_SINT_TO_FP;
		case .ExperimentalConstrainedUitofp: return ISD.STRICT_UINT_TO_FP;
		case .ExperimentalConstrainedFptosi: return ISD.STRICT_FP_TO_SINT;
		case .ExperimentalConstrainedFptoui: return ISD.STRICT_FP_TO_UINT;
		case .ExperimentalConstrainedFptrunc: return ISD.STRICT_FP_ROUND;
		case .ExperimentalConstrainedFcmp: return ISD.STRICT_FSETCC;
		case .ExperimentalConstrainedFcmps: return ISD.STRICT_FSETCCS;
		case .ExperimentalConstrainedAcos: return ISD.STRICT_FACOS;
		case .ExperimentalConstrainedAsin: return ISD.STRICT_FASIN;
		case .ExperimentalConstrainedAtan: return ISD.STRICT_FATAN;
		case .ExperimentalConstrainedAtan2: return ISD.STRICT_FATAN2;
		case .ExperimentalConstrainedCeil: return ISD.STRICT_FCEIL;
		case .ExperimentalConstrainedCos: return ISD.STRICT_FCOS;
		case .ExperimentalConstrainedCosh: return ISD.STRICT_FCOSH;
		case .ExperimentalConstrainedExp: return ISD.STRICT_FEXP;
		case .ExperimentalConstrainedExp2: return ISD.STRICT_FEXP2;
		case .ExperimentalConstrainedFloor: return ISD.STRICT_FFLOOR;
		case .ExperimentalConstrainedFma: return ISD.STRICT_FMA;
		case .ExperimentalConstrainedLog: return ISD.STRICT_FLOG;
		case .ExperimentalConstrainedLog10: return ISD.STRICT_FLOG10;
		case .ExperimentalConstrainedLog2: return ISD.STRICT_FLOG2;
		case .ExperimentalConstrainedLrint: return ISD.STRICT_LRINT;
		case .ExperimentalConstrainedLlrint: return ISD.STRICT_LLRINT;
		case .ExperimentalConstrainedLround: return ISD.STRICT_LROUND;
		case .ExperimentalConstrainedLlround: return ISD.STRICT_LLROUND;
		case .ExperimentalConstrainedMaxnum: return ISD.STRICT_FMAXNUM;
		case .ExperimentalConstrainedMinnum: return ISD.STRICT_FMINNUM;
		case .ExperimentalConstrainedMaximum: return ISD.STRICT_FMAXIMUM;
		case .ExperimentalConstrainedMinimum: return ISD.STRICT_FMINIMUM;
		case .ExperimentalConstrainedNearbyint: return ISD.STRICT_FNEARBYINT;
		case .ExperimentalConstrainedPow: return ISD.STRICT_FPOW;
		case .ExperimentalConstrainedPowi: return ISD.STRICT_FPOWI;
		case .ExperimentalConstrainedLdexp: return ISD.STRICT_FLDEXP;
		case .ExperimentalConstrainedRint: return ISD.STRICT_FRINT;
		case .ExperimentalConstrainedRound: return ISD.STRICT_FROUND;
		case .ExperimentalConstrainedRoundeven: return ISD.STRICT_FROUNDEVEN;
		case .ExperimentalConstrainedSin: return ISD.STRICT_FSIN;
		case .ExperimentalConstrainedSinh: return ISD.STRICT_FSINH;
		case .ExperimentalConstrainedSqrt: return ISD.STRICT_FSQRT;
		case .ExperimentalConstrainedTan: return ISD.STRICT_FTAN;
		case .ExperimentalConstrainedTanh: return ISD.STRICT_FTANH;
		case .ExperimentalConstrainedTrunc: return ISD.STRICT_FTRUNC;
		case .ExperimentalConstrainedFmuladd: return ISD.STRICT_FMA;
		default: return -1;
		}
	}

	/// The node of an operation with a mask and a vector length, or -1 for another intrinsic.
	static int32 GetISDForVPIntrinsic(CallBase call)
	{
		bool HasPoisonOnZero() => ((ConstantInt)call.GetOperand(1)).mValue.IsOne;
		switch (call.IntrinsicID)
		{
		case .VpCtlz: return HasPoisonOnZero() ? ISD.VP_CTLZ_ZERO_UNDEF : ISD.VP_CTLZ;
		case .VpCttz: return HasPoisonOnZero() ? ISD.VP_CTTZ_ZERO_UNDEF : ISD.VP_CTTZ;
		case .VpCttzElts: return HasPoisonOnZero() ? ISD.VP_CTTZ_ELTS_ZERO_UNDEF : ISD.VP_CTTZ_ELTS;
		case .VpReduceFadd: return FlagsOf(call).Has(.AllowReassociation) ? ISD.VP_REDUCE_FADD : ISD.VP_REDUCE_SEQ_FADD;
		case .VpReduceFmul: return FlagsOf(call).Has(.AllowReassociation) ? ISD.VP_REDUCE_FMUL : ISD.VP_REDUCE_SEQ_FMUL;
		case .VpIcmp, .VpFcmp: return ISD.VP_SETCC;
		case .VpSmin: return ISD.VP_SMIN;
		case .VpSmax: return ISD.VP_SMAX;
		case .VpUmin: return ISD.VP_UMIN;
		case .VpUmax: return ISD.VP_UMAX;
		case .VpBswap: return ISD.VP_BSWAP;
		case .VpBitreverse: return ISD.VP_BITREVERSE;
		case .VpCtpop: return ISD.VP_CTPOP;
		case .VpFshl: return ISD.VP_FSHL;
		case .VpFshr: return ISD.VP_FSHR;
		case .VpSaddSat: return ISD.VP_SADDSAT;
		case .VpUaddSat: return ISD.VP_UADDSAT;
		case .VpSsubSat: return ISD.VP_SSUBSAT;
		case .VpUsubSat: return ISD.VP_USUBSAT;
		case .VpFneg: return ISD.VP_FNEG;
		case .VpFabs: return ISD.VP_FABS;
		case .VpSqrt: return ISD.VP_SQRT;
		case .VpFma: return ISD.VP_FMA;
		case .VpFmuladd: return ISD.VP_FMULADD;
		case .VpCopysign: return ISD.VP_FCOPYSIGN;
		case .VpMinnum: return ISD.VP_FMINNUM;
		case .VpMaxnum: return ISD.VP_FMAXNUM;
		case .VpMinimum: return ISD.VP_FMINIMUM;
		case .VpMaximum: return ISD.VP_FMAXIMUM;
		case .VpCeil: return ISD.VP_FCEIL;
		case .VpFloor: return ISD.VP_FFLOOR;
		case .VpRound: return ISD.VP_FROUND;
		case .VpRoundeven: return ISD.VP_FROUNDEVEN;
		case .VpRoundtozero: return ISD.VP_FROUNDTOZERO;
		case .VpRint: return ISD.VP_FRINT;
		case .VpNearbyint: return ISD.VP_FNEARBYINT;
		case .VpLrint: return ISD.VP_LRINT;
		case .VpLlrint: return ISD.VP_LLRINT;
		case .VpPtrtoint: return ISD.VP_PTRTOINT;
		case .VpInttoptr: return ISD.VP_INTTOPTR;
		case .VpIsFpclass: return ISD.VP_IS_FPCLASS;
		case .VpSelect: return ISD.VP_SELECT;
		case .VpMerge: return ISD.VP_MERGE;
		case .ExperimentalVpSplice: return ISD.EXPERIMENTAL_VP_SPLICE;
		case .ExperimentalVpReverse: return ISD.EXPERIMENTAL_VP_REVERSE;
		case .VpAdd: return ISD.VP_ADD;
		case .VpAnd: return ISD.VP_AND;
		case .VpAshr: return ISD.VP_SRA;
		case .VpLshr: return ISD.VP_SRL;
		case .VpMul: return ISD.VP_MUL;
		case .VpOr: return ISD.VP_OR;
		case .VpSdiv: return ISD.VP_SDIV;
		case .VpShl: return ISD.VP_SHL;
		case .VpSrem: return ISD.VP_SREM;
		case .VpSub: return ISD.VP_SUB;
		case .VpUdiv: return ISD.VP_UDIV;
		case .VpUrem: return ISD.VP_UREM;
		case .VpXor: return ISD.VP_XOR;
		case .VpReduceAdd: return ISD.VP_REDUCE_ADD;
		case .VpReduceMul: return ISD.VP_REDUCE_MUL;
		case .VpReduceAnd: return ISD.VP_REDUCE_AND;
		case .VpReduceOr: return ISD.VP_REDUCE_OR;
		case .VpReduceXor: return ISD.VP_REDUCE_XOR;
		case .VpReduceSmax: return ISD.VP_REDUCE_SMAX;
		case .VpReduceSmin: return ISD.VP_REDUCE_SMIN;
		case .VpReduceUmax: return ISD.VP_REDUCE_UMAX;
		case .VpReduceUmin: return ISD.VP_REDUCE_UMIN;
		case .VpReduceFmax: return ISD.VP_REDUCE_FMAX;
		case .VpReduceFmin: return ISD.VP_REDUCE_FMIN;
		case .VpReduceFmaximum: return ISD.VP_REDUCE_FMAXIMUM;
		case .VpReduceFminimum: return ISD.VP_REDUCE_FMINIMUM;
		case .VpFadd: return ISD.VP_FADD;
		case .VpFsub: return ISD.VP_FSUB;
		case .VpFmul: return ISD.VP_FMUL;
		case .VpFdiv: return ISD.VP_FDIV;
		case .VpFrem: return ISD.VP_FREM;
		case .VpFptoui: return ISD.VP_FP_TO_UINT;
		case .VpFptosi: return ISD.VP_FP_TO_SINT;
		case .VpUitofp: return ISD.VP_UINT_TO_FP;
		case .VpSitofp: return ISD.VP_SINT_TO_FP;
		case .VpFptrunc: return ISD.VP_FP_ROUND;
		case .VpFpext: return ISD.VP_FP_EXTEND;
		case .VpTrunc: return ISD.VP_TRUNCATE;
		case .VpZext: return ISD.VP_ZERO_EXTEND;
		case .VpSext: return ISD.VP_SIGN_EXTEND;
		case .VpAbs: return ISD.VP_ABS;
		case .VpStore: return ISD.VP_STORE;
		case .ExperimentalVpStridedStore: return ISD.EXPERIMENTAL_VP_STRIDED_STORE;
		case .VpScatter: return ISD.VP_SCATTER;
		case .VpLoad: return ISD.VP_LOAD;
		case .VpLoadFf: return ISD.VP_LOAD_FF;
		case .ExperimentalVpStridedLoad: return ISD.EXPERIMENTAL_VP_STRIDED_LOAD;
		case .VpGather: return ISD.VP_GATHER;
		default: return -1;
		}
	}

	/// Chains an operation to later ones as its exception behavior asks.
	void PushFPOpOutChain(SDValue result, ExceptionBehavior behavior)
	{
		Runtime.Assert(result.mNode.NumValues == 2, "constrained operations have a chain");
		// Those that may trap must not move across calls, but they can be left out if they are unused.
		if (behavior == .Strict)
			mPendingConstrainedFPStrict.Add(result.GetValue(1));
		else
			mPendingConstrainedFP.Add(result.GetValue(1));
	}

	void VisitConstrainedFPIntrinsic(CallBase call, int32 constrainedOpcode)
	{
		var opcode = constrainedOpcode;
		let loc = Loc;
		let behavior = call.ExceptionBehavior.Value;
		let operands = scope List<SDValue>();
		operands.Add(GetFPOperationRoot(behavior));
		for (int i < call.mNumArgs)
		{
			if (!(call.GetOperand(i) is MetadataAsValue))
				operands.Add(GetValue(call.GetOperand(i)));
		}
		let type = TypeOf(call);
		let types = mDAG.GetVTList(type, MVT.Other);
		let flags = FlagsOf(call).With(.NoFPExcept, behavior == .Ignore);
		let id = call.IntrinsicID;
		if ((id == .ExperimentalConstrainedFmuladd) && ((TLI.mTM.mOptions.mAllowFPOpFusion == .Strict) || !TLI.IsFMAFasterThanFMulAndFAdd(MF, type)))
		{
			operands.PopBack();
			let product = mDAG.GetNode(ISD.STRICT_FMUL, loc, types, operands, flags);
			PushFPOpOutChain(product, behavior);
			opcode = ISD.STRICT_FADD;
			operands.Clear();
			operands.Add(product.GetValue(1));
			operands.Add(product);
			operands.Add(GetValue(call.GetOperand(2)));
		}
		if (opcode == ISD.STRICT_FP_ROUND)
			operands.Add(mDAG.GetTargetConstant(0, loc, TLI.GetPointerTy(Layout)));
		else if ((opcode == ISD.STRICT_FSETCC) || (opcode == ISD.STRICT_FSETCCS))
		{
			var condition = CodeGenAnalysis.GetFCmpCondCode(call.ConstrainedPredicate);
			if (TLI.mTM.mOptions.mNoNaNsFPMath)
				condition = CodeGenAnalysis.GetFCmpCodeWithoutNaN(condition);
			operands.Add(mDAG.GetCondCode(condition));
		}
		let result = mDAG.GetNode(opcode, loc, types, operands, flags);
		PushFPOpOutChain(result, behavior);
		SetValue(call, result);
	}

	// Vector predication

	MachineMemOperand MakeVPOperand(CallBase call, int pointerIndex, MachinePointerInfo info, EVT alignedType, MDNode ranges = null)
	{
		let given = call.GetGivenParamAlign(pointerIndex);
		return MF.CreateMemOperand(info, TLI.GetVPIntrinsicMemOperandFlags(call), .None, (given != 0) ? given : mDAG.GetEVTAlign(alignedType), AAMDNodes(call), ranges);
	}

	void VisitVPLoad(CallBase call, List<EVT> types, List<SDValue> operands, int32 opcode)
	{
		let loc = Loc;
		let pointer = call.GetOperand(0);
		let type = types[0];
		let isOrdered = !PointsToConstantMemory(.GetAfter(pointer, AAMDNodes(call)));
		let chain = isOrdered ? mDAG.Root : mDAG.EntryNode;
		let ranges = call.GetMetadata((.)MDKind.Range);
		SDValue load;
		if (opcode == ISD.VP_LOAD)
			load = mDAG.GetLoadVP(.Unindexed, .NonExtLoad, type, loc, chain, operands[0], mDAG.GetUndef(operands[0].Type), operands[1], operands[2], type,
				MakeVPOperand(call, 0, .(pointer), type, ranges));
		else if (opcode == ISD.VP_LOAD_FF)
		{
			load = mDAG.GetLoadFFVP(type, loc, chain, operands[0], operands[1], operands[2], MakeVPOperand(call, 0, .(pointer), type, ranges));
			let length = mDAG.GetNode(ISD.TRUNCATE, loc, types[1], load.GetValue(1));
			if (isOrdered)
				mPendingLoads.Add(load.GetValue(2));
			SetValue(call, mDAG.GetMergeValues(SDValue[?](load, length), loc));
			return;
		}
		else
			load = mDAG.GetStridedLoadVP(.Unindexed, .NonExtLoad, type, loc, chain, operands[0], mDAG.GetUndef(operands[0].Type), operands[1], operands[2], operands[3], type,
				MakeVPOperand(call, 0, .Unknown(pointer.mType.AddressSpace), type.Scalar, ranges));
		if (isOrdered)
			mPendingLoads.Add(load.GetValue(1));
		SetValue(call, load);
	}

	void VisitVPGather(CallBase call, EVT type, List<SDValue> operands)
	{
		let loc = Loc;
		let pointers = call.GetOperand(0);
		let mmo = MakeVPOperand(call, 0, .Unknown(pointers.mType.ScalarType.AddressSpace), type.Scalar, call.GetMetadata((.)MDKind.Range));
		GetGatherAddress(pointers, call.mParent, (.)type.Scalar.StoreSize, let base_, var index, let scale);
		index = ExtendGatherIndex(index);
		let load = mDAG.GetGatherVP(mDAG.GetVTList(type, MVT.Other), type, loc, SDValue[?](mDAG.Root, base_, index, scale, operands[1], operands[2]), mmo, .SignedScaled);
		mPendingLoads.Add(load.GetValue(1));
		SetValue(call, load);
	}

	void VisitVPStore(CallBase call, List<SDValue> operands, int32 opcode)
	{
		let loc = Loc;
		let pointer = call.GetOperand(1);
		let type = operands[0].Type;
		SDValue store;
		if (opcode == ISD.VP_STORE)
		{
			let offset = mDAG.GetUndef(operands[1].Type);
			let mmo = MakeVPOperand(call, 1, .(pointer), type);
			store = mDAG.GetStoreVP(GetMemoryRoot(), loc, operands[0], operands[1], offset, operands[2], operands[3], type, mmo, .Unindexed);
		}
		else if (opcode == ISD.VP_SCATTER)
		{
			let mmo = MakeVPOperand(call, 1, .Unknown(pointer.mType.ScalarType.AddressSpace), type.Scalar);
			GetGatherAddress(pointer, call.mParent, (.)type.Scalar.StoreSize, let base_, var index, let scale);
			index = ExtendGatherIndex(index);
			store = mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), type, loc, SDValue[?](GetMemoryRoot(), operands[0], base_, index, scale, operands[2], operands[3]), mmo, .SignedScaled);
		}
		else
		{
			let mmo = MakeVPOperand(call, 1, .Unknown(pointer.mType.AddressSpace), type.Scalar);
			let root = GetMemoryRoot();
			store = mDAG.GetStridedStoreVP(root, loc, operands[0], operands[1], mDAG.GetUndef(operands[1].Type), operands[2], operands[3], operands[4], type, mmo, .Unindexed);
		}
		mDAG.SetRoot(store);
		SetValue(call, store);
	}

	void VisitVPCmp(CallBase call)
	{
		let loc = Loc;
		let name = ((MDString)((MetadataAsValue)call.GetOperand(2)).mMetadata).mString;
		let isFP = call.IntrinsicID == .VpFcmp;
		CondCode condition = default;
		bool isFound = false;
		for (int i = isFP ? 0 : (int)CmpPredicate.IEQ; i <= (isFP ? (int)CmpPredicate.FTrue : (int)CmpPredicate.ISLE); i++)
		{
			let predicate = (CmpPredicate)i;
			if (predicate.Name != name)
				continue;
			isFound = true;
			condition = isFP ? CodeGenAnalysis.GetFCmpCondCode(predicate) : CodeGenAnalysis.GetICmpCondCode(predicate);
			if (isFP && TLI.mTM.mOptions.mNoNaNsFPMath)
				condition = CodeGenAnalysis.GetFCmpCodeWithoutNaN(condition);
		}
		if (!isFound)
			CodeGenError.Fatal(scope $"predicate '{name}' of a comparison");
		let lhs = GetValue(call.GetOperand(0));
		let rhs = GetValue(call.GetOperand(1));
		let mask = GetValue(call.GetOperand(3));
		let length = mDAG.GetNode(ISD.ZERO_EXTEND, loc, TLI.VPExplicitVectorLengthTy, GetValue(call.GetOperand(4)));
		SetValue(call, mDAG.GetSetCCVP(loc, TypeOf(call), lhs, rhs, condition, mask, length));
	}

	void VisitVectorPredicationIntrinsic(CallBase call, int32 opcode)
	{
		if (opcode == ISD.VP_SETCC)
		{
			VisitVPCmp(call);
			return;
		}
		let loc = Loc;
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, call.mType, types);
		let typeList = mDAG.GetVTList((Span<EVT>)types);
		let operands = scope List<SDValue>();
		for (int i < call.mNumArgs)
			operands.Add(GetValue(call.GetOperand(i)));
		// The vector length is always the last argument.
		operands.Back = mDAG.GetNode(ISD.ZERO_EXTEND, loc, TLI.VPExplicitVectorLengthTy, operands.Back);

		let flags = FlagsOf(call);
		switch (opcode)
		{
		case ISD.VP_LOAD, ISD.VP_LOAD_FF, ISD.EXPERIMENTAL_VP_STRIDED_LOAD: VisitVPLoad(call, types, operands, opcode);
		case ISD.VP_GATHER: VisitVPGather(call, types[0], operands);
		case ISD.VP_STORE, ISD.VP_SCATTER, ISD.EXPERIMENTAL_VP_STRIDED_STORE: VisitVPStore(call, operands, opcode);
		case ISD.VP_FMULADD:
			if ((TLI.mTM.mOptions.mAllowFPOpFusion != .Strict) && TLI.IsFMAFasterThanFMulAndFAdd(MF, types[0]))
				SetValue(call, mDAG.GetNode(ISD.VP_FMA, loc, typeList, operands, flags));
			else
			{
				let product = mDAG.GetNode(ISD.VP_FMUL, loc, typeList, SDValue[?](operands[0], operands[1], operands[3], operands[4]), flags);
				SetValue(call, mDAG.GetNode(ISD.VP_FADD, loc, typeList, SDValue[?](product, operands[2], operands[3], operands[4]), flags));
			}
		case ISD.VP_IS_FPCLASS:
			let test = mDAG.GetTargetConstant(((ConstantSDNode)operands[1].mNode).ZExtValue, loc, MVT.i32);
			SetValue(call, mDAG.GetNode(ISD.VP_IS_FPCLASS, loc, types[0], SDValue[?](operands[0], test, operands[2], operands[3])));
		case ISD.VP_INTTOPTR, ISD.VP_PTRTOINT:
			let isToPointer = opcode == ISD.VP_INTTOPTR;
			let memoryVT = TLI.GetMemValueType(Layout, isToPointer ? call.mType : call.GetOperand(0).mType);
			var value = mDAG.GetVPPtrExtOrTrunc(loc, isToPointer ? types[0] : memoryVT, operands[0], operands[1], operands[2]);
			value = mDAG.GetVPZExtOrTrunc(loc, isToPointer ? memoryVT : types[0], value, operands[1], operands[2]);
			SetValue(call, value);
		case ISD.VP_ABS, ISD.VP_CTLZ, ISD.VP_CTLZ_ZERO_UNDEF, ISD.VP_CTTZ, ISD.VP_CTTZ_ZERO_UNDEF, ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF:
			// The node says what the flag says.
			SetValue(call, mDAG.GetNode(opcode, loc, typeList, SDValue[?](operands[0], operands[2], operands[3])));
		default: SetValue(call, mDAG.GetNode(opcode, loc, typeList, operands, flags));
		}
	}
}
