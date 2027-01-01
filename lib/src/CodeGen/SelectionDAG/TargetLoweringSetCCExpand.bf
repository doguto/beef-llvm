// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (comparisons without a legal type and jump tables)
using System;
using System.Collections;
using BeefLLVM.TargetParser;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// Soften the operands of a comparison. This code is shared among BR_CC,
	/// SELECT_CC, and SETCC handlers.
	public void SoftenSetCCOperands(SelectionDAG dag, EVT type, ref SDValue newLHS, ref SDValue newRHS, ref CondCode ccCode, SDLoc loc, SDValue oldLHS, SDValue oldRHS)
	{
		SDValue chain = default;
		return SoftenSetCCOperands(dag, type, ref newLHS, ref newRHS, ref ccCode, loc, oldLHS, oldRHS, ref chain);
	}

	public void SoftenSetCCOperands(SelectionDAG dag, EVT type, ref SDValue newLHS, ref SDValue newRHS, ref CondCode ccCode, SDLoc loc, SDValue oldLHS,
		SDValue oldRHS, ref SDValue chain, bool isSignaling = false)
	{
		// FIXME: Currently we cannot really respect all IEEE predicates due to libgcc
		// not supporting it. We can update this code when libgcc provides such
		// functions.
		// Expand into one or more soft-fp libcall(s).
		var lc1 = RTLIB.UNKNOWN_LIBCALL;
		var lc2 = RTLIB.UNKNOWN_LIBCALL;
		var shouldInvertCC = false;
		switch (ccCode)
		{
		case CondCode.SETEQ, CondCode.SETOEQ:
			lc1 = (type == MVT.f32) ? RTLIB.OEQ_F32 : ((type == MVT.f64) ? RTLIB.OEQ_F64 : ((type == MVT.f128) ? RTLIB.OEQ_F128 : RTLIB.OEQ_PPCF128));
		case CondCode.SETNE, CondCode.SETUNE:
			lc1 = (type == MVT.f32) ? RTLIB.UNE_F32 : ((type == MVT.f64) ? RTLIB.UNE_F64 : ((type == MVT.f128) ? RTLIB.UNE_F128 : RTLIB.UNE_PPCF128));
		case CondCode.SETGE, CondCode.SETOGE:
			lc1 = (type == MVT.f32) ? RTLIB.OGE_F32 : ((type == MVT.f64) ? RTLIB.OGE_F64 : ((type == MVT.f128) ? RTLIB.OGE_F128 : RTLIB.OGE_PPCF128));
		case CondCode.SETLT, CondCode.SETOLT:
			lc1 = (type == MVT.f32) ? RTLIB.OLT_F32 : ((type == MVT.f64) ? RTLIB.OLT_F64 : ((type == MVT.f128) ? RTLIB.OLT_F128 : RTLIB.OLT_PPCF128));
		case CondCode.SETLE, CondCode.SETOLE:
			lc1 = (type == MVT.f32) ? RTLIB.OLE_F32 : ((type == MVT.f64) ? RTLIB.OLE_F64 : ((type == MVT.f128) ? RTLIB.OLE_F128 : RTLIB.OLE_PPCF128));
		case CondCode.SETGT, CondCode.SETOGT:
			lc1 = (type == MVT.f32) ? RTLIB.OGT_F32 : ((type == MVT.f64) ? RTLIB.OGT_F64 : ((type == MVT.f128) ? RTLIB.OGT_F128 : RTLIB.OGT_PPCF128));
		case CondCode.SETO:
			shouldInvertCC = true;
			fallthrough;
		case CondCode.SETUO:
			lc1 = (type == MVT.f32) ? RTLIB.UO_F32 : ((type == MVT.f64) ? RTLIB.UO_F64 : ((type == MVT.f128) ? RTLIB.UO_F128 : RTLIB.UO_PPCF128));
		case CondCode.SETONE:
			shouldInvertCC = true;
			fallthrough;
		case CondCode.SETUEQ:
			lc1 = (type == MVT.f32) ? RTLIB.UO_F32 : ((type == MVT.f64) ? RTLIB.UO_F64 : ((type == MVT.f128) ? RTLIB.UO_F128 : RTLIB.UO_PPCF128));
			lc2 = (type == MVT.f32) ? RTLIB.OEQ_F32 : ((type == MVT.f64) ? RTLIB.OEQ_F64 : ((type == MVT.f128) ? RTLIB.OEQ_F128 : RTLIB.OEQ_PPCF128));
		default:
			shouldInvertCC = true;
			switch (ccCode)
			{
			case CondCode.SETULT:
				lc1 = (type == MVT.f32) ? RTLIB.OGE_F32 : ((type == MVT.f64) ? RTLIB.OGE_F64 : ((type == MVT.f128) ? RTLIB.OGE_F128 : RTLIB.OGE_PPCF128));
			case CondCode.SETULE:
				lc1 = (type == MVT.f32) ? RTLIB.OGT_F32 : ((type == MVT.f64) ? RTLIB.OGT_F64 : ((type == MVT.f128) ? RTLIB.OGT_F128 : RTLIB.OGT_PPCF128));
			case CondCode.SETUGT:
				lc1 = (type == MVT.f32) ? RTLIB.OLE_F32 : ((type == MVT.f64) ? RTLIB.OLE_F64 : ((type == MVT.f128) ? RTLIB.OLE_F128 : RTLIB.OLE_PPCF128));
			case CondCode.SETUGE:
				lc1 = (type == MVT.f32) ? RTLIB.OLT_F32 : ((type == MVT.f64) ? RTLIB.OLT_F64 : ((type == MVT.f128) ? RTLIB.OLT_F128 : RTLIB.OLT_PPCF128));
			default:
				CodeGenError.Fatal("Do not know how to soften this setcc!");
			}
		}
		// Use the target specific return value for comparison lib calls.
		let retVT = CmpLibcallReturnType;
		SDValue[?] ops = .(newLHS, newRHS);
		MakeLibCallOptions callOptions = default;
		EVT[?] opsVT = .(oldLHS.Type, oldRHS.Type);
		callOptions.mOpsBeforeSoften = opsVT;
		callOptions.mResultBeforeSoften = retVT;
		callOptions.mIsSoften = true;
		let call = MakeLibCall(dag, lc1, retVT, ops, callOptions, loc, chain);
		newLHS = call.result;
		newRHS = dag.GetConstant(0, loc, retVT);
		let lc1Impl = lc1;
		if (!HasLibcall(lc1Impl))
			CodeGenError.Fatal("no libcall available to soften floating-point compare");
		ccCode = GetSoftFloatCmpLibcallPredicate(lc1Impl);
		if (shouldInvertCC)
			ccCode = ccCode.GetInverse(retVT);
		if (lc2 == RTLIB.UNKNOWN_LIBCALL)
		{
			// Update Chain.
			chain = call.chain;
		}
		else
		{
			let lc2Impl = lc2;
			if (!HasLibcall(lc2Impl))
				CodeGenError.Fatal("no libcall available to soften floating-point compare");
			let setCCVT = GetSetCCResultType(dag.mDataLayout, retVT);
			if (GetBooleanContents(retVT) == BooleanContent.ZeroOrOne)
				newLHS = dag.GetNode(ISD.AssertZext, loc, retVT, call.result, dag.GetValueType(MVT.i1));
			let tmp = dag.GetSetCC(loc, setCCVT, newLHS, newRHS, ccCode);
			let call2 = MakeLibCall(dag, lc2, retVT, ops, callOptions, loc, chain);
			ccCode = GetSoftFloatCmpLibcallPredicate(lc2Impl);
			if (shouldInvertCC)
				ccCode = ccCode.GetInverse(retVT);
			newLHS = dag.GetSetCC(loc, setCCVT, call2.result, newRHS, ccCode);
			if (chain.IsValid)
				chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, call.chain, call2.chain);
			newLHS = dag.GetNode(shouldInvertCC ? ISD.AND : ISD.OR, loc, tmp.Type, tmp, newLHS);
			newRHS = default;
		}
	}

	public virtual SDValue GetPICJumpTableRelocBase(SDValue table, SelectionDAG dag) => table;

	/// This returns the relocation base for the given PIC jumptable, the same as
	/// getPICJumpTableRelocBase, but as an MCExpr.
	public virtual MCExpr GetPICJumpTableRelocBaseExpr(MachineFunction mf, int jti, MCContext ctx) => MCSymbolRefExpr.Create(mf.GetJTISymbol(jti), ctx);

	public virtual SDValue ExpandIndirectJTBranch(SDLoc loc, SDValue value, SDValue addr, int jti, SelectionDAG dag)
	{
		// Jump table debug info is only needed if CodeView is enabled.
		let chain = Triple(dag.mMF.mSource.mModule.mTargetTriple).IsOSBinFormatCOFF ? dag.GetJumpTableDebugInfo(jti, value, loc) : value;
		return dag.GetNode(ISD.BRIND, loc, MVT.Other, chain, addr);
	}

	public virtual bool IsOffsetFoldingLegal(GlobalAddressSDNode ga)
	{
		let tm = mTM;
		let gv = ga.mGlobal;
		// If the address is not even local to this DSO we will have to load it from
		// a got and then add the offset.
		if (!tm.ShouldAssumeDSOLocal(gv))
			return false;
		// If the code is position independent we will have to add a base register.
		if (mTM.IsPositionIndependent)
			return false;
		// Otherwise we can do it.
		return true;
	}
}
