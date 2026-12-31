// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeVectorTypes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension DAGTypeLegalizer
{
	///  Result Vector Scalarization: <1 x ty> -> ty.
	void ScalarizeVectorResult(SDNode n, int resNo)
	{
		SDValue r = default;
		switch (n.mOpcode)
		{
		case ISD.LOOP_DEPENDENCE_WAR_MASK, ISD.LOOP_DEPENDENCE_RAW_MASK:
			r = ScalarizeVecResLOOPDEPENDENCEMASK(n);
		case ISD.MERGE_VALUES:
			r = ScalarizeVecResMERGEVALUES(n, resNo);
		case ISD.BITCAST:
			r = ScalarizeVecResBITCAST(n);
		case ISD.BUILD_VECTOR:
			r = ScalarizeVecResBUILDVECTOR(n);
		case ISD.EXTRACT_SUBVECTOR:
			r = ScalarizeVecResEXTRACTSUBVECTOR(n);
		case ISD.FP_ROUND:
			r = ScalarizeVecResFPROUND(n);
		case ISD.AssertZext, ISD.AssertSext, ISD.FPOWI, ISD.AssertNoFPClass:
			r = ScalarizeVecResUnaryOpWithExtraInput(n);
		case ISD.INSERT_VECTOR_ELT:
			r = ScalarizeVecResINSERTVECTORELT(n);
		case ISD.ATOMIC_LOAD:
			r = ScalarizeVecResATOMICLOAD((AtomicSDNode)n);
		case ISD.LOAD:
			r = ScalarizeVecResLOAD((LoadSDNode)n);
		case ISD.SCALAR_TO_VECTOR:
			r = ScalarizeVecResSCALARTOVECTOR(n);
		case ISD.SIGN_EXTEND_INREG:
			r = ScalarizeVecResInregOp(n);
		case ISD.VSELECT:
			r = ScalarizeVecResVSELECT(n);
		case ISD.SELECT:
			r = ScalarizeVecResSELECT(n);
		case ISD.SELECT_CC:
			r = ScalarizeVecResSELECTCC(n);
		case ISD.SETCC:
			r = ScalarizeVecResSETCC(n);
		case ISD.POISON, ISD.UNDEF:
			r = ScalarizeVecResUNDEF(n);
		case ISD.VECTOR_SHUFFLE:
			r = ScalarizeVecResVECTORSHUFFLE(n);
		case ISD.IS_FPCLASS:
			r = ScalarizeVecResISFPCLASS(n);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			r = ScalarizeVecResVecInregOp(n);
		case ISD.ABS, ISD.ANY_EXTEND, ISD.BITREVERSE, ISD.BSWAP, ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTPOP, ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF, ISD.FABS, ISD.FACOS,
			ISD.FASIN, ISD.FATAN, ISD.FCEIL, ISD.FCOS, ISD.FCOSH, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.FLOG, ISD.FLOG10, ISD.FLOG2, ISD.FNEARBYINT,
			ISD.FNEG, ISD.FREEZE, ISD.ARITH_FENCE, ISD.FP_EXTEND, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.FRINT, ISD.LRINT, ISD.LLRINT, ISD.FROUND, ISD.FROUNDEVEN,
			ISD.LROUND, ISD.LLROUND, ISD.FSIN, ISD.FSINH, ISD.FSQRT, ISD.FTAN, ISD.FTANH, ISD.FTRUNC, ISD.SIGN_EXTEND, ISD.SINT_TO_FP, ISD.TRUNCATE,
			ISD.UINT_TO_FP, ISD.ZERO_EXTEND, ISD.FCANONICALIZE:
			r = ScalarizeVecResUnaryOp(n);
		case ISD.ADDRSPACECAST:
			r = ScalarizeVecResADDRSPACECAST(n);
		case ISD.FMODF, ISD.FFREXP, ISD.FSINCOS, ISD.FSINCOSPI:
			r = ScalarizeVecResUnaryOpWithTwoResults(n, resNo);
		case ISD.ADD, ISD.AND, ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.FADD, ISD.FCOPYSIGN, ISD.FDIV, ISD.FMUL, ISD.FMINNUM, ISD.FMAXNUM,
			ISD.FMINNUM_IEEE, ISD.FMAXNUM_IEEE, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM, ISD.FLDEXP, ISD.ABDS, ISD.ABDU, ISD.SMIN, ISD.SMAX,
			ISD.UMIN, ISD.UMAX, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.FPOW, ISD.FATAN2, ISD.FREM, ISD.FSUB, ISD.MUL,
			ISD.MULHS, ISD.MULHU, ISD.OR, ISD.SDIV, ISD.SREM, ISD.SUB, ISD.UDIV, ISD.UREM, ISD.XOR, ISD.SHL, ISD.SRA, ISD.SRL, ISD.ROTL, ISD.ROTR, ISD.CLMUL,
			ISD.CLMULR, ISD.CLMULH:
			r = ScalarizeVecResBinOp(n);
		case ISD.SCMP, ISD.UCMP:
			r = ScalarizeVecResCMP(n);
		case ISD.FMA, ISD.FSHL, ISD.FSHR:
			r = ScalarizeVecResTernaryOp(n);
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FREM, ISD.STRICT_FP_EXTEND, ISD.STRICT_SINT_TO_FP,
			ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_ROUND, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FACOS,
			ISD.STRICT_FASIN, ISD.STRICT_FATAN, ISD.STRICT_FATAN2, ISD.STRICT_FCEIL, ISD.STRICT_FCOS, ISD.STRICT_FCOSH, ISD.STRICT_FEXP, ISD.STRICT_FEXP2,
			ISD.STRICT_FFLOOR, ISD.STRICT_FMA, ISD.STRICT_FLOG, ISD.STRICT_FLOG10, ISD.STRICT_FLOG2, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND,
			ISD.STRICT_LLROUND, ISD.STRICT_FMAXNUM, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FNEARBYINT, ISD.STRICT_FPOW,
			ISD.STRICT_FPOWI, ISD.STRICT_FLDEXP, ISD.STRICT_FRINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FSIN, ISD.STRICT_FSINH, ISD.STRICT_FSQRT,
			ISD.STRICT_FTAN, ISD.STRICT_FTANH, ISD.STRICT_FTRUNC:
			r = ScalarizeVecResStrictFPOp(n);
		case ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT:
			r = ScalarizeVecResFPTOXINTSAT(n);
		case ISD.UADDO, ISD.SADDO, ISD.USUBO, ISD.SSUBO, ISD.UMULO, ISD.SMULO:
			r = ScalarizeVecResOverflowOp(n, resNo);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			r = ScalarizeVecResFIX(n);
		default:
			Runtime.FatalError("Do not know how to scalarize the result of this operator!");
		}
		// If R is null, the sub-method took care of registering the result.
		if (r.mNode != null)
			SetScalarizedVector(SDValue(n, resNo), r);
	}

	SDValue ScalarizeVecResBinOp(SDNode n)
	{
		let lhs = GetScalarizedVector(n[0]);
		let rhs = GetScalarizedVector(n[1]);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, n.mFlags);
	}

	SDValue ScalarizeVecResCMP(SDNode n)
	{
		SDLoc loc = n;
		var lhs = n[0];
		var rhs = n[1];
		if (GetTypeAction(lhs.Type) == .ScalarizeVector)
		{
			lhs = GetScalarizedVector(lhs);
			rhs = GetScalarizedVector(rhs);
		}
		else
		{
			let type = lhs.Type.Scalar;
			lhs = mDAG.GetExtractVectorElt(loc, type, lhs, 0);
			rhs = mDAG.GetExtractVectorElt(loc, type, rhs, 0);
		}
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0).Scalar, lhs, rhs);
	}

	SDValue ScalarizeVecResTernaryOp(SDNode n)
	{
		let op0 = GetScalarizedVector(n[0]);
		let op1 = GetScalarizedVector(n[1]);
		let op2 = GetScalarizedVector(n[2]);
		return mDAG.GetNode(n.mOpcode, n, op0.Type, op0, op1, op2, n.mFlags);
	}

	SDValue ScalarizeVecResFIX(SDNode n)
	{
		let op0 = GetScalarizedVector(n[0]);
		let op1 = GetScalarizedVector(n[1]);
		let op2 = n[2];
		return mDAG.GetNode(n.mOpcode, n, op0.Type, op0, op1, op2, n.mFlags);
	}

	SDValue ScalarizeVecResUnaryOpWithTwoResults(SDNode n, int resNo)
	{
		let elt = GetScalarizedVector(n[0]);
		let vt0 = n.GetType(0);
		let vt1 = n.GetType(1);
		SDLoc loc = n;
		let scalarNode = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(vt0.Scalar, vt1.Scalar), elt).mNode;
		// Replace the other vector result not being explicitly scalarized here.
		int otherNo = 1 - resNo;
		let otherVT = n.GetType(otherNo);
		if (GetTypeAction(otherVT) == .ScalarizeVector)
			SetScalarizedVector(SDValue(n, otherNo), SDValue(scalarNode, otherNo));
		else
		{
			let otherVal = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, otherVT, SDValue(scalarNode, otherNo));
			ReplaceValueWith(SDValue(n, otherNo), otherVal);
		}
		return SDValue(scalarNode, resNo);
	}

	SDValue ScalarizeVecResStrictFPOp(SDNode n)
	{
		let type = n.GetType(0).Scalar;
		let numOpers = n.NumOperands;
		let chain = n[0];
		EVT[?] valueVTs = .(type, MVT.Other);
		SDLoc loc = n;
		let opers = scope List<SDValue>()..Resize(numOpers);
		// The Chain is the first operand.
		opers[0] = chain;
		// Now process the remaining operands.
		for (int i = 1; i < numOpers; i++)
		{
			var oper = n[i];
			let operVT = oper.Type;
			if (operVT.IsVector)
			{
				if (GetTypeAction(operVT) == .ScalarizeVector)
					oper = GetScalarizedVector(oper);
				else
					oper = mDAG.GetExtractVectorElt(loc, operVT.Scalar, oper, 0);
			}
			opers[i] = oper;
		}
		let result = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(valueVTs), opers, n.mFlags);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), result.GetValue(1));
		return result;
	}

	SDValue ScalarizeVecResOverflowOp(SDNode n, int resNo)
	{
		SDLoc loc = n;
		let resVT = n.GetType(0);
		let ovVT = n.GetType(1);
		SDValue scalarLHS = default;
		SDValue scalarRHS = default;
		if (GetTypeAction(resVT) == .ScalarizeVector)
		{
			scalarLHS = GetScalarizedVector(n[0]);
			scalarRHS = GetScalarizedVector(n[1]);
		}
		else
		{
			let elemsLHS = scope List<SDValue>();
			let elemsRHS = scope List<SDValue>();
			mDAG.ExtractVectorElements(n[0], elemsLHS);
			mDAG.ExtractVectorElements(n[1], elemsRHS);
			scalarLHS = elemsLHS[0];
			scalarRHS = elemsRHS[0];
		}
		let scalarVTs = mDAG.GetVTList(resVT.Scalar, ovVT.Scalar);
		let scalarNode = mDAG.GetNode(n.mOpcode, loc, scalarVTs, SDValue[?](scalarLHS, scalarRHS), n.mFlags).mNode;
		// Replace the other vector result not being explicitly scalarized here.
		int otherNo = 1 - resNo;
		let otherVT = n.GetType(otherNo);
		if (GetTypeAction(otherVT) == .ScalarizeVector)
			SetScalarizedVector(SDValue(n, otherNo), SDValue(scalarNode, otherNo));
		else
		{
			let otherVal = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, otherVT, SDValue(scalarNode, otherNo));
			ReplaceValueWith(SDValue(n, otherNo), otherVal);
		}
		return SDValue(scalarNode, resNo);
	}

	SDValue ScalarizeVecResMERGEVALUES(SDNode n, int resNo)
	{
		let op = DisintegrateMERGEVALUES(n, resNo);
		return GetScalarizedVector(op);
	}

	SDValue ScalarizeVecResLOOPDEPENDENCEMASK(SDNode n)
	{
		SDLoc loc = n;
		let sourceValue = n[0];
		let sinkValue = n[1];
		let eltSizeInBytes = n[2];
		let laneOffset = n[3];
		let ptrVT = sourceValue.mNode.GetType(0);
		let isReadAfterWrite = n.mOpcode == ISD.LOOP_DEPENDENCE_RAW_MASK;
		// Take the difference between the pointers and divided by the element size,
		// to see how many lanes separate them.
		var diff = mDAG.GetNode(ISD.SUB, loc, ptrVT, sinkValue, sourceValue);
		if (isReadAfterWrite)
			diff = mDAG.GetNode(ISD.ABS, loc, ptrVT, diff);
		diff = mDAG.GetNode(ISD.SDIV, loc, ptrVT, diff, eltSizeInBytes);
		// The pointers do not alias if:
		//  * Diff <= 0 || LaneOffset < Diff (WAR_MASK)
		//  * Diff == 0 || LaneOffset < abs(Diff) (RAW_MASK)
		// Note: If LaneOffset is zero, both cases will fold to "true".
		let cmpVT = mTLI.GetSetCCResultType(mDAG.mDataLayout, diff.Type);
		let zero = mDAG.GetConstant(0, loc, ptrVT);
		let cmp = mDAG.GetSetCC(loc, cmpVT, diff, zero, isReadAfterWrite ? CondCode.SETEQ : CondCode.SETLE);
		return mDAG.GetNode(ISD.OR, loc, cmpVT, cmp, mDAG.GetSetCC(loc, cmpVT, laneOffset, diff, CondCode.SETULT));
	}

	SDValue ScalarizeVecResBITCAST(SDNode n)
	{
		var op = n[0];
		if (GetTypeAction(op.Type) == .ScalarizeVector)
			op = GetScalarizedVector(op);
		let newVT = n.GetType(0).Scalar;
		return mDAG.GetNode(ISD.BITCAST, n, newVT, op);
	}

	SDValue ScalarizeVecResBUILDVECTOR(SDNode n)
	{
		let eltVT = n.GetType(0).Scalar;
		let inOp = n[0];
		// The BUILD_VECTOR operands may be of wider element types and
		// we may need to truncate them back to the requested return type.
		if (eltVT.IsInteger)
			return mDAG.GetNode(ISD.TRUNCATE, n, eltVT, inOp);
		return inOp;
	}

	SDValue ScalarizeVecResEXTRACTSUBVECTOR(SDNode n) => mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, n, n.GetType(0).Scalar, n[0], n[1]);

	SDValue ScalarizeVecResFPROUND(SDNode n)
	{
		SDLoc loc = n;
		var op = n[0];
		let opVT = op.Type;
		// The result needs scalarizing, but it's not a given that the source does.
		// See similar logic in ScalarizeVecRes_UnaryOp.
		if (GetTypeAction(opVT) == .ScalarizeVector)
			op = GetScalarizedVector(op);
		else
		{
			let type = opVT.Scalar;
			op = mDAG.GetExtractVectorElt(loc, type, op, 0);
		}
		return mDAG.GetNode(ISD.FP_ROUND, loc, n.GetType(0).Scalar, op, n[1]);
	}

	SDValue ScalarizeVecResUnaryOpWithExtraInput(SDNode n)
	{
		let op = GetScalarizedVector(n[0]);
		return mDAG.GetNode(n.mOpcode, n, op.Type, op, n[1]);
	}

	SDValue ScalarizeVecResINSERTVECTORELT(SDNode n)
	{
		// The value to insert may have a wider type than the vector element type,
		// so be sure to truncate it to the element type if necessary.
		var op = n[1];
		let eltVT = n.GetType(0).Scalar;
		if (op.Type != eltVT)
			op = mDAG.GetNode(ISD.TRUNCATE, n, eltVT, op);
		return op;
	}

	SDValue ScalarizeVecResATOMICLOAD(AtomicSDNode n)
	{
		let result = mDAG.GetAtomicLoad(n.ExtensionType, n, n.mMemoryVT.Scalar, n.GetType(0).Scalar, n.Chain, n.BasePtr, n.mMMO);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), result.GetValue(1));
		return result;
	}

	SDValue ScalarizeVecResLOAD(LoadSDNode n)
	{
		let result = mDAG.GetLoad(MemIndexedMode.Unindexed, n.ExtensionType, n.GetType(0).Scalar, n, n.Chain, n.BasePtr, mDAG.GetUndef(n.BasePtr.Type),
			n.PointerInfo, n.mMemoryVT.Scalar, n.BaseAlign, n.mMMO.mFlags, n.AAInfo);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), result.GetValue(1));
		return result;
	}

	SDValue ScalarizeVecResUnaryOp(SDNode n)
	{
		// Get the dest type - it doesn't always match the input type, e.g. int_to_fp.
		let destVT = n.GetType(0).Scalar;
		var op = n[0];
		let opVT = op.Type;
		SDLoc loc = n;
		// The result needs scalarizing, but it's not a given that the source does.
		// This is a workaround for targets where it's impossible to scalarize the
		// result of a conversion, because the source type is legal.
		// For instance, this happens on AArch64: v1i1 is illegal but v1i{8,16,32}
		// are widened to v8i8, v4i16, and v2i32, which is legal, because v1i64 is
		// legal and was not scalarized.
		// See the similar logic in ScalarizeVecRes_SETCC
		if (GetTypeAction(opVT) == .ScalarizeVector)
			op = GetScalarizedVector(op);
		else
		{
			let type = opVT.Scalar;
			op = mDAG.GetExtractVectorElt(loc, type, op, 0);
		}
		return mDAG.GetNode(n.mOpcode, n, destVT, op, n.mFlags);
	}

	SDValue ScalarizeVecResInregOp(SDNode n)
	{
		let eltVT = n.GetType(0).Scalar;
		let extVT = ((VTSDNode)n[1].mNode).mVT.Scalar;
		let lhs = GetScalarizedVector(n[0]);
		return mDAG.GetNode(n.mOpcode, n, eltVT, lhs, mDAG.GetValueType(extVT));
	}

	SDValue ScalarizeVecResVecInregOp(SDNode n)
	{
		SDLoc loc = n;
		var op = n[0];
		let opVT = op.Type;
		let opEltVT = opVT.Scalar;
		let eltVT = n.GetType(0).Scalar;
		if (GetTypeAction(opVT) == .ScalarizeVector)
			op = GetScalarizedVector(op);
		else
			op = mDAG.GetExtractVectorElt(loc, opEltVT, op, 0);
		switch (n.mOpcode)
		{
		case ISD.ANY_EXTEND_VECTOR_INREG:
			return mDAG.GetNode(ISD.ANY_EXTEND, loc, eltVT, op);
		case ISD.SIGN_EXTEND_VECTOR_INREG:
			return mDAG.GetNode(ISD.SIGN_EXTEND, loc, eltVT, op);
		case ISD.ZERO_EXTEND_VECTOR_INREG:
			return mDAG.GetNode(ISD.ZERO_EXTEND, loc, eltVT, op);
		}
		Runtime.FatalError("Illegal extend_vector_inreg opcode");
	}

	SDValue ScalarizeVecResADDRSPACECAST(SDNode n)
	{
		let destVT = n.GetType(0).Scalar;
		var op = n[0];
		let opVT = op.Type;
		SDLoc loc = n;
		// The result needs scalarizing, but it's not a given that the source does.
		// This is a workaround for targets where it's impossible to scalarize the
		// result of a conversion, because the source type is legal.
		// For instance, this happens on AArch64: v1i1 is illegal but v1i{8,16,32}
		// are widened to v8i8, v4i16, and v2i32, which is legal, because v1i64 is
		// legal and was not scalarized.
		// See the similar logic in ScalarizeVecRes_SETCC
		if (GetTypeAction(opVT) == .ScalarizeVector)
			op = GetScalarizedVector(op);
		else
		{
			let type = opVT.Scalar;
			op = mDAG.GetExtractVectorElt(loc, type, op, 0);
		}
		let addrSpaceCastN = (AddrSpaceCastSDNode)n;
		let srcAS = addrSpaceCastN.mSrcAddressSpace;
		let destAS = addrSpaceCastN.mDestAddressSpace;
		return mDAG.GetAddrSpaceCast(loc, destVT, op, srcAS, destAS);
	}

	SDValue ScalarizeVecResSCALARTOVECTOR(SDNode n)
	{
		// If the operand is wider than the vector element type then it is implicitly
		// truncated.  Make that explicit here.
		let eltVT = n.GetType(0).Scalar;
		let inOp = n[0];
		if (inOp.Type != eltVT)
			return mDAG.GetNode(ISD.TRUNCATE, n, eltVT, inOp);
		return inOp;
	}

	SDValue ScalarizeVecResVSELECT(SDNode n)
	{
		var cond = n[0];
		let opVT = cond.Type;
		SDLoc loc = n;
		// The vselect result and true/value operands needs scalarizing, but it's
		// not a given that the Cond does. For instance, in AVX512 v1i1 is legal.
		// See the similar logic in ScalarizeVecRes_SETCC
		if (GetTypeAction(opVT) == .ScalarizeVector)
			cond = GetScalarizedVector(cond);
		else
		{
			let type = opVT.Scalar;
			cond = mDAG.GetExtractVectorElt(loc, type, cond, 0);
		}
		let lhs = GetScalarizedVector(n[1]);
		var scalarBool = mTLI.GetBooleanContents(false, false);
		var vecBool = mTLI.GetBooleanContents(true, false);
		// If integer and float booleans have different contents then we can't
		// reliably optimize in all cases. There is a full explanation for this in
		// DAGCombiner::visitSELECT() where the same issue affects folding
		// (select C, 0, 1) to (xor C, 1).
		if (mTLI.GetBooleanContents(false, false) != mTLI.GetBooleanContents(false, true))
		{
			// At least try the common case where the boolean is generated by a
			// comparison.
			if (cond.mNode.mOpcode == ISD.SETCC)
			{
				let opVT = cond.mNode[0].Type;
				scalarBool = mTLI.GetBooleanContents(opVT.Scalar);
				vecBool = mTLI.GetBooleanContents(opVT);
			}
			else
				scalarBool = BooleanContent.Undefined;
		}
		let condVT = cond.Type;
		if (scalarBool != vecBool)
		{
			switch (scalarBool)
			{
			case BooleanContent.Undefined:
				break;
			case BooleanContent.ZeroOrOne:
				// Vector read from all ones, scalar expects a single 1 so mask.
				cond = mDAG.GetNode(ISD.AND, n, condVT, cond, mDAG.GetConstant(1, n, condVT));
			case BooleanContent.ZeroOrNegativeOne:
				// Vector reads from a one, scalar from all ones so sign extend.
				cond = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, n, condVT, cond, mDAG.GetValueType(MVT.i1));
			}
		}
		// Truncate the condition if needed
		let boolVT = GetSetCCResultType(condVT);
		if (boolVT.BitsLT(condVT))
			cond = mDAG.GetNode(ISD.TRUNCATE, n, boolVT, cond);
		return mDAG.GetSelect(n, lhs.Type, cond, lhs, GetScalarizedVector(n[2]));
	}

	SDValue ScalarizeVecResSELECT(SDNode n)
	{
		let lhs = GetScalarizedVector(n[1]);
		return mDAG.GetSelect(n, lhs.Type, n[0], lhs, GetScalarizedVector(n[2]));
	}

	SDValue ScalarizeVecResSELECTCC(SDNode n)
	{
		let lhs = GetScalarizedVector(n[2]);
		return mDAG.GetNode(ISD.SELECT_CC, n, lhs.Type, n[0], n[1], lhs, GetScalarizedVector(n[3]), n[4]);
	}

	SDValue ScalarizeVecResUNDEF(SDNode n) => mDAG.GetUndef(n.GetType(0).Scalar);

	SDValue ScalarizeVecResVECTORSHUFFLE(SDNode n)
	{
		// Figure out if the scalar is the LHS or RHS and return it.
		var arg = n[2][0];
		if (arg.IsUndef)
			return mDAG.GetUndef(n.GetType(0).Scalar);
		int op = !(((ConstantSDNode)arg.mNode).IsZero) ? 1 : 0;
		return GetScalarizedVector(n[op]);
	}

	SDValue ScalarizeVecResFPTOXINTSAT(SDNode n)
	{
		var src = n[0];
		let srcVT = src.Type;
		SDLoc loc = n;
		// Handle case where result is scalarized but operand is not
		if (GetTypeAction(srcVT) == .ScalarizeVector)
			src = GetScalarizedVector(src);
		else
			src = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, srcVT.Scalar, src, mDAG.GetConstant(0, loc, mTLI.GetVectorIdxTy(mDAG.mDataLayout)));
		let dstVT = n.GetType(0).Scalar;
		return mDAG.GetNode(n.mOpcode, loc, dstVT, src, n[1]);
	}

	SDValue ScalarizeVecResSETCC(SDNode n)
	{
		var lhs = n[0];
		var rhs = n[1];
		let opVT = lhs.Type;
		let nvt = n.GetType(0).Scalar;
		SDLoc loc = n;
		// The result needs scalarizing, but it's not a given that the source does.
		if (GetTypeAction(opVT) == .ScalarizeVector)
		{
			lhs = GetScalarizedVector(lhs);
			rhs = GetScalarizedVector(rhs);
		}
		else
		{
			let type = opVT.Scalar;
			lhs = mDAG.GetExtractVectorElt(loc, type, lhs, 0);
			rhs = mDAG.GetExtractVectorElt(loc, type, rhs, 0);
		}
		// Turn it into a scalar SETCC.
		let res = mDAG.GetNode(ISD.SETCC, loc, MVT.i1, lhs, rhs, n[2]);
		// Vectors may have a different boolean contents to scalars.  Promote the
		// value appropriately.
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(opVT));
		return mDAG.GetNode(extendCode, loc, nvt, res);
	}

	SDValue ScalarizeVecResISFPCLASS(SDNode n)
	{
		SDLoc loc = n;
		var arg = n[0];
		let test = n[1];
		let argVT = arg.Type;
		let resultVT = n.GetType(0).Scalar;
		if (GetTypeAction(argVT) == .ScalarizeVector)
			arg = GetScalarizedVector(arg);
		else
		{
			let type = argVT.Scalar;
			arg = mDAG.GetExtractVectorElt(loc, type, arg, 0);
		}
		let res = mDAG.GetNode(ISD.IS_FPCLASS, loc, MVT.i1, SDValue[?](arg, test), n.mFlags);
		// Vectors may have a different boolean contents to scalars.  Promote the
		// value appropriately.
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(argVT));
		return mDAG.GetNode(extendCode, loc, resultVT, res);
	}

	///  Operand Vector Scalarization <1 x ty> -> ty.
	bool ScalarizeVectorOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = ScalarizeVecOpBITCAST(n);
		case ISD.FAKE_USE:
			res = ScalarizeVecOpFAKEUSE(n);
		case ISD.ANY_EXTEND, ISD.ZERO_EXTEND, ISD.SIGN_EXTEND, ISD.TRUNCATE, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.LROUND,
			ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			res = ScalarizeVecOpUnaryOp(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = ScalarizeVecOpUnaryOpWithExtraInput(n);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT:
			res = ScalarizeVecOpUnaryOpStrictFP(n);
		case ISD.CONCAT_VECTORS:
			res = ScalarizeVecOpCONCATVECTORS(n);
		case ISD.INSERT_SUBVECTOR:
			res = ScalarizeVecOpINSERTSUBVECTOR(n, opNo);
		case ISD.EXTRACT_VECTOR_ELT:
			res = ScalarizeVecOpEXTRACTVECTORELT(n);
		case ISD.VSELECT:
			res = ScalarizeVecOpVSELECT(n);
		case ISD.SETCC:
			res = ScalarizeVecOpVSETCC(n);
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			res = ScalarizeVecOpVSTRICTFSETCC(n, opNo);
		case ISD.STORE:
			res = ScalarizeVecOpSTORE((StoreSDNode)n, opNo);
		case ISD.STRICT_FP_ROUND:
			res = ScalarizeVecOpSTRICTFPROUND(n, opNo);
		case ISD.FP_ROUND:
			res = ScalarizeVecOpFPROUND(n, opNo);
		case ISD.STRICT_FP_EXTEND:
			res = ScalarizeVecOpSTRICTFPEXTEND(n);
		case ISD.FP_EXTEND:
			res = ScalarizeVecOpFPEXTEND(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			res = ScalarizeVecOpVECREDUCE(n);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			res = ScalarizeVecOpVECREDUCESEQ(n);
		case ISD.SCMP, ISD.UCMP:
			res = ScalarizeVecOpCMP(n);
		default:
			Runtime.FatalError("Do not know how to scalarize this operator's operand!");
		}
		// If the result is null, the sub-method took care of registering results etc.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this.
		if (res.mNode == n)
			return true;
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	/// If the value to convert is a vector that needs to be scalarized, it must be
	/// <1 x ty>. Convert the element instead.
	SDValue ScalarizeVecOpBITCAST(SDNode n)
	{
		let elt = GetScalarizedVector(n[0]);
		return mDAG.GetNode(ISD.BITCAST, n, n.GetType(0), elt);
	}

	/// Need to legalize vector operands of fake uses. Must be <1 x ty>.
	SDValue ScalarizeVecOpFAKEUSE(SDNode n)
	{
		let elt = GetScalarizedVector(n[1]);
		return mDAG.GetNode(ISD.FAKE_USE, SDLoc(), MVT.Other, n[0], elt);
	}

	/// If the input is a vector that needs to be scalarized, it must be <1 x ty>.
	/// Do the operation on the element instead.
	SDValue ScalarizeVecOpUnaryOp(SDNode n)
	{
		let elt = GetScalarizedVector(n[0]);
		let op = mDAG.GetNode(n.mOpcode, n, n.GetType(0).Scalar, elt);
		// Revectorize the result so the types line up with what the uses of this
		// expression expect.
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), op);
	}

	/// Same as ScalarizeVecOp_UnaryOp with an extra operand (for example a
	/// typesize).
	SDValue ScalarizeVecOpUnaryOpWithExtraInput(SDNode n)
	{
		let elt = GetScalarizedVector(n[0]);
		let op = mDAG.GetNode(n.mOpcode, n, n.GetType(0).Scalar, elt, n[1]);
		// Revectorize the result so the types line up with what the uses of this
		// expression expect.
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), op);
	}

	/// If the input is a vector that needs to be scalarized, it must be <1 x ty>.
	/// Do the strict FP operation on the element instead.
	SDValue ScalarizeVecOpUnaryOpStrictFP(SDNode n)
	{
		let elt = GetScalarizedVector(n[1]);
		var res = mDAG.GetNode(n.mOpcode, n, mDAG.GetVTList(n.GetType(0).Scalar, MVT.Other), SDValue[?](n[0], elt));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		// Revectorize the result so the types line up with what the uses of this
		// expression expect.
		res = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), res);
		// Do our own replacement and return SDValue() to tell the caller that we
		// handled all replacements since caller can only handle a single result.
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	/// The vectors to concatenate have length one - use a BUILD_VECTOR instead.
	SDValue ScalarizeVecOpCONCATVECTORS(SDNode n)
	{
		let ops = scope List<SDValue>()..Resize(n.NumOperands);
		let e = n.NumOperands;
		for (int i = 0; i < e; i++)
			ops[i] = GetScalarizedVector(n[i]);
		return mDAG.GetBuildVector(n.GetType(0), n, ops);
	}

	/// The inserted subvector is to be scalarized - use insert vector element
	/// instead.
	SDValue ScalarizeVecOpINSERTSUBVECTOR(SDNode n, int opNo)
	{
		// We should not be attempting to scalarize the containing vector
		let elt = GetScalarizedVector(n[1]);
		let containingVec = n[0];
		return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, n, containingVec.Type, containingVec, elt, n[2]);
	}

	/// If the input is a vector that needs to be scalarized, it must be <1 x ty>,
	/// so just return the element, ignoring the index.
	SDValue ScalarizeVecOpEXTRACTVECTORELT(SDNode n)
	{
		let type = n.GetType(0);
		var res = GetScalarizedVector(n[0]);
		if (res.Type != type)
			res = type.IsFloatingPoint ? mDAG.GetNode(ISD.FP_EXTEND, n, type, res) : mDAG.GetNode(ISD.ANY_EXTEND, n, type, res);
		return res;
	}

	/// If the input condition is a vector that needs to be scalarized, it must be
	/// <1 x i1>, so just convert to a normal ISD::SELECT
	/// (still with vector output type since that was acceptable if we got here).
	SDValue ScalarizeVecOpVSELECT(SDNode n)
	{
		let scalarCond = GetScalarizedVector(n[0]);
		let type = n.GetType(0);
		return mDAG.GetNode(ISD.SELECT, n, type, scalarCond, n[1], n[2]);
	}

	/// If the operand is a vector that needs to be scalarized then the
	/// result must be v1i1, so just convert to a scalar SETCC and wrap
	/// with a scalar_to_vector since the res type is legal if we got here
	SDValue ScalarizeVecOpVSETCC(SDNode n)
	{
		let type = n.GetType(0);
		let lhs = GetScalarizedVector(n[0]);
		let rhs = GetScalarizedVector(n[1]);
		let opVT = n[0].Type;
		let nvt = type.Scalar;
		SDLoc loc = n;
		// Turn it into a scalar SETCC.
		var res = mDAG.GetNode(ISD.SETCC, loc, MVT.i1, lhs, rhs, n[2]);
		// Vectors may have a different boolean contents to scalars.  Promote the
		// value appropriately.
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(opVT));
		res = mDAG.GetNode(extendCode, loc, nvt, res);
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, res);
	}

	/// Similiar to ScalarizeVecOp_VSETCC, with added logic to update chains.
	SDValue ScalarizeVecOpVSTRICTFSETCC(SDNode n, int opNo)
	{
		let type = n.GetType(0);
		let ch = n[0];
		let lhs = GetScalarizedVector(n[1]);
		let rhs = GetScalarizedVector(n[2]);
		let cc = n[3];
		let opVT = n[1].Type;
		let nvt = type.Scalar;
		SDLoc loc = n;
		var res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(MVT.i1, MVT.Other), SDValue[?](ch, lhs, rhs, cc));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(opVT));
		res = mDAG.GetNode(extendCode, loc, nvt, res);
		res = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, res);
		// Do our own replacement and return SDValue() to tell the caller that we
		// handled all replacements since caller can only handle a single result.
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	/// If the value to store is a vector that needs to be scalarized, it must be
	/// <1 x ty>. Just store the element.
	SDValue ScalarizeVecOpSTORE(StoreSDNode n, int opNo)
	{
		SDLoc loc = n;
		if (n.IsTruncatingStore)
			return mDAG.GetTruncStore(n.Chain, loc, GetScalarizedVector(n[1]), n.BasePtr, n.PointerInfo, n.mMemoryVT.Scalar, n.BaseAlign, n.mMMO.mFlags, n.AAInfo);
		return mDAG.GetStore(n.Chain, loc, GetScalarizedVector(n[1]), n.BasePtr, n.PointerInfo, n.BaseAlign, n.mMMO.mFlags, n.AAInfo);
	}

	/// If the value to round is a vector that needs to be scalarized, it must be
	/// <1 x ty>. Convert the element instead.
	SDValue ScalarizeVecOpFPROUND(SDNode n, int opNo)
	{
		let elt = GetScalarizedVector(n[0]);
		let res = mDAG.GetNode(ISD.FP_ROUND, n, n.GetType(0).Scalar, elt, n[1]);
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), res);
	}

	SDValue ScalarizeVecOpSTRICTFPROUND(SDNode n, int opNo)
	{
		let elt = GetScalarizedVector(n[1]);
		var res = mDAG.GetNode(ISD.STRICT_FP_ROUND, n, mDAG.GetVTList(n.GetType(0).Scalar, MVT.Other), SDValue[?](n[0], elt, n[2]));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		res = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), res);
		// Do our own replacement and return SDValue() to tell the caller that we
		// handled all replacements since caller can only handle a single result.
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	/// If the value to extend is a vector that needs to be scalarized, it must be
	/// <1 x ty>. Convert the element instead.
	SDValue ScalarizeVecOpFPEXTEND(SDNode n)
	{
		let elt = GetScalarizedVector(n[0]);
		let res = mDAG.GetNode(ISD.FP_EXTEND, n, n.GetType(0).Scalar, elt);
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), res);
	}

	/// If the value to extend is a vector that needs to be scalarized, it must be
	/// <1 x ty>. Convert the element instead.
	SDValue ScalarizeVecOpSTRICTFPEXTEND(SDNode n)
	{
		let elt = GetScalarizedVector(n[1]);
		var res = mDAG.GetNode(ISD.STRICT_FP_EXTEND, n, mDAG.GetVTList(n.GetType(0).Scalar, MVT.Other), SDValue[?](n[0], elt));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		res = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), res);
		// Do our own replacement and return SDValue() to tell the caller that we
		// handled all replacements since caller can only handle a single result.
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	SDValue ScalarizeVecOpVECREDUCE(SDNode n)
	{
		var res = GetScalarizedVector(n[0]);
		// Result type may be wider than element type.
		if (res.Type != n.GetType(0))
			res = mDAG.GetNode(ISD.ANY_EXTEND, n, n.GetType(0), res);
		return res;
	}

	SDValue ScalarizeVecOpVECREDUCESEQ(SDNode n)
	{
		let accOp = n[0];
		let vecOp = n[1];
		int32 baseOpc = SDPattern.GetVecReduceBaseOpcode(n.mOpcode);
		let op = GetScalarizedVector(vecOp);
		return mDAG.GetNode(baseOpc, n, n.GetType(0), accOp, op, n.mFlags);
	}

	SDValue ScalarizeVecOpCMP(SDNode n)
	{
		let lhs = GetScalarizedVector(n[0]);
		let rhs = GetScalarizedVector(n[1]);
		let resVT = n.GetType(0).Scalar;
		let cmp = mDAG.GetNode(n.mOpcode, n, resVT, lhs, rhs);
		return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, n.GetType(0), cmp);
	}

	///  Result Vector Splitting
	/// This method is called when the specified result of the specified node is
	/// found to need vector splitting. At this point, the node may also have
	/// invalid operands or may have other results that need legalization, we just
	/// know that (at least) one result needs vector splitting.
	void SplitVectorResult(SDNode n, int resNo)
	{
		SDValue lo = default;
		SDValue hi = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		case ISD.LOOP_DEPENDENCE_RAW_MASK, ISD.LOOP_DEPENDENCE_WAR_MASK:
			SplitVecResLOOPDEPENDENCEMASK(n, ref lo, ref hi);
		case ISD.MERGE_VALUES:
			SplitResMERGEVALUES(n, resNo, ref lo, ref hi);
		case ISD.AssertZext:
			SplitVecResAssertZext(n, ref lo, ref hi);
		case ISD.VSELECT, ISD.SELECT, ISD.VP_MERGE, ISD.VP_SELECT:
			SplitResSelect(n, ref lo, ref hi);
		case ISD.SELECT_CC:
			SplitResSELECTCC(n, ref lo, ref hi);
		case ISD.POISON, ISD.UNDEF:
			SplitResUNDEF(n, ref lo, ref hi);
		case ISD.BITCAST:
			SplitVecResBITCAST(n, ref lo, ref hi);
		case ISD.BUILD_VECTOR:
			SplitVecResBUILDVECTOR(n, ref lo, ref hi);
		case ISD.CONCAT_VECTORS:
			SplitVecResCONCATVECTORS(n, ref lo, ref hi);
		case ISD.EXTRACT_SUBVECTOR:
			SplitVecResEXTRACTSUBVECTOR(n, ref lo, ref hi);
		case ISD.INSERT_SUBVECTOR:
			SplitVecResINSERTSUBVECTOR(n, ref lo, ref hi);
		case ISD.FPOWI, ISD.FLDEXP, ISD.FCOPYSIGN:
			SplitVecResFPOpMultiType(n, ref lo, ref hi);
		case ISD.IS_FPCLASS:
			SplitVecResISFPCLASS(n, ref lo, ref hi);
		case ISD.INSERT_VECTOR_ELT:
			SplitVecResINSERTVECTORELT(n, ref lo, ref hi);
		case ISD.SPLAT_VECTOR, ISD.SCALAR_TO_VECTOR:
			SplitVecResScalarOp(n, ref lo, ref hi);
		case ISD.STEP_VECTOR:
			SplitVecResSTEPVECTOR(n, ref lo, ref hi);
		case ISD.SIGN_EXTEND_INREG:
			SplitVecResInregOp(n, ref lo, ref hi);
		case ISD.LOAD:
			SplitVecResLOAD((LoadSDNode)n, ref lo, ref hi);
		case ISD.VP_LOAD:
			SplitVecResVPLOAD((VPLoadStoreSDNode)n, ref lo, ref hi);
		case ISD.VP_LOAD_FF:
			SplitVecResVPLOADFF((VPLoadFFSDNode)n, ref lo, ref hi);
		case ISD.EXPERIMENTAL_VP_STRIDED_LOAD:
			SplitVecResVPSTRIDEDLOAD((VPLoadStoreSDNode)n, ref lo, ref hi);
		case ISD.MLOAD:
			SplitVecResMLOAD((MaskedLoadSDNode)n, ref lo, ref hi);
		case ISD.MGATHER, ISD.VP_GATHER:
			SplitVecResGather((MemSDNode)n, ref lo, ref hi, true);
		case ISD.VECTOR_COMPRESS:
			SplitVecResVECTORCOMPRESS(n, ref lo, ref hi);
		case ISD.SETCC, ISD.VP_SETCC:
			SplitVecResSETCC(n, ref lo, ref hi);
		case ISD.VECTOR_REVERSE:
			SplitVecResVECTORREVERSE(n, ref lo, ref hi);
		case ISD.VECTOR_SHUFFLE:
			SplitVecResVECTORSHUFFLE((ShuffleVectorSDNode)n, ref lo, ref hi);
		case ISD.VECTOR_SPLICE_LEFT, ISD.VECTOR_SPLICE_RIGHT:
			SplitVecResVECTORSPLICE(n, ref lo, ref hi);
		case ISD.VECTOR_DEINTERLEAVE:
			SplitVecResVECTORDEINTERLEAVE(n);
			return;
		case ISD.VECTOR_INTERLEAVE:
			SplitVecResVECTORINTERLEAVE(n);
			return;
		case ISD.VAARG:
			SplitVecResVAARG(n, ref lo, ref hi);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			SplitVecResExtVecInRegOp(n, ref lo, ref hi);
		case ISD.ABS, ISD.VP_ABS, ISD.BITREVERSE, ISD.VP_BITREVERSE, ISD.BSWAP, ISD.VP_BSWAP, ISD.CTLZ, ISD.VP_CTLZ, ISD.CTTZ, ISD.VP_CTTZ,
			ISD.CTLZ_ZERO_UNDEF, ISD.VP_CTLZ_ZERO_UNDEF, ISD.CTTZ_ZERO_UNDEF, ISD.VP_CTTZ_ZERO_UNDEF, ISD.CTPOP, ISD.VP_CTPOP, ISD.FABS, ISD.VP_FABS, ISD.FACOS,
			ISD.FASIN, ISD.FATAN, ISD.FCEIL, ISD.VP_FCEIL, ISD.FCOS, ISD.FCOSH, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.VP_FFLOOR, ISD.FLOG, ISD.FLOG10,
			ISD.FLOG2, ISD.FNEARBYINT, ISD.VP_FNEARBYINT, ISD.FNEG, ISD.VP_FNEG, ISD.FREEZE, ISD.ARITH_FENCE, ISD.FP_EXTEND, ISD.VP_FP_EXTEND, ISD.FP_ROUND,
			ISD.VP_FP_ROUND, ISD.FP_TO_SINT, ISD.VP_FP_TO_SINT, ISD.FP_TO_UINT, ISD.VP_FP_TO_UINT, ISD.FRINT, ISD.VP_FRINT, ISD.LRINT, ISD.VP_LRINT, ISD.LLRINT,
			ISD.VP_LLRINT, ISD.FROUND, ISD.VP_FROUND, ISD.FROUNDEVEN, ISD.VP_FROUNDEVEN, ISD.LROUND, ISD.LLROUND, ISD.FSIN, ISD.FSINH, ISD.FSQRT, ISD.VP_SQRT,
			ISD.FTAN, ISD.FTANH, ISD.FTRUNC, ISD.VP_FROUNDTOZERO, ISD.SINT_TO_FP, ISD.VP_SINT_TO_FP, ISD.TRUNCATE, ISD.VP_TRUNCATE, ISD.UINT_TO_FP,
			ISD.VP_UINT_TO_FP, ISD.FCANONICALIZE, ISD.AssertNoFPClass:
			SplitVecResUnaryOp(n, ref lo, ref hi);
		case ISD.ADDRSPACECAST:
			SplitVecResADDRSPACECAST(n, ref lo, ref hi);
		case ISD.FMODF, ISD.FFREXP, ISD.FSINCOS, ISD.FSINCOSPI:
			SplitVecResUnaryOpWithTwoResults(n, resNo, ref lo, ref hi);
		case ISD.ANY_EXTEND, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.VP_SIGN_EXTEND, ISD.VP_ZERO_EXTEND:
			SplitVecResExtendOp(n, ref lo, ref hi);
		case ISD.ADD, ISD.VP_ADD, ISD.SUB, ISD.VP_SUB, ISD.MUL, ISD.VP_MUL, ISD.CLMUL, ISD.CLMULR, ISD.CLMULH, ISD.MULHS, ISD.MULHU, ISD.ABDS, ISD.ABDU,
			ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.FADD, ISD.VP_FADD, ISD.FSUB, ISD.VP_FSUB, ISD.FMUL, ISD.VP_FMUL, ISD.FMINNUM,
			ISD.FMINNUM_IEEE, ISD.VP_FMINNUM, ISD.FMAXNUM, ISD.FMAXNUM_IEEE, ISD.VP_FMAXNUM, ISD.FMINIMUM, ISD.VP_FMINIMUM, ISD.FMAXIMUM, ISD.VP_FMAXIMUM,
			ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM, ISD.SDIV, ISD.VP_SDIV, ISD.UDIV, ISD.VP_UDIV, ISD.FDIV, ISD.VP_FDIV, ISD.FPOW, ISD.FATAN2, ISD.AND, ISD.VP_AND,
			ISD.OR, ISD.VP_OR, ISD.XOR, ISD.VP_XOR, ISD.SHL, ISD.VP_SHL, ISD.SRA, ISD.VP_SRA, ISD.SRL, ISD.VP_SRL, ISD.UREM, ISD.VP_UREM, ISD.SREM, ISD.VP_SREM,
			ISD.FREM, ISD.VP_FREM, ISD.SMIN, ISD.VP_SMIN, ISD.SMAX, ISD.VP_SMAX, ISD.UMIN, ISD.VP_UMIN, ISD.UMAX, ISD.VP_UMAX, ISD.SADDSAT, ISD.VP_SADDSAT,
			ISD.UADDSAT, ISD.VP_UADDSAT, ISD.SSUBSAT, ISD.VP_SSUBSAT, ISD.USUBSAT, ISD.VP_USUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.ROTL, ISD.ROTR, ISD.VP_FCOPYSIGN:
			SplitVecResBinOp(n, ref lo, ref hi);
		case ISD.FMA, ISD.VP_FMA, ISD.FSHL, ISD.VP_FSHL, ISD.FSHR, ISD.VP_FSHR:
			SplitVecResTernaryOp(n, ref lo, ref hi);
		case ISD.SCMP, ISD.UCMP:
			SplitVecResCMP(n, ref lo, ref hi);
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FREM, ISD.STRICT_FP_EXTEND, ISD.STRICT_SINT_TO_FP,
			ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_ROUND, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FACOS,
			ISD.STRICT_FASIN, ISD.STRICT_FATAN, ISD.STRICT_FATAN2, ISD.STRICT_FCEIL, ISD.STRICT_FCOS, ISD.STRICT_FCOSH, ISD.STRICT_FEXP, ISD.STRICT_FEXP2,
			ISD.STRICT_FFLOOR, ISD.STRICT_FMA, ISD.STRICT_FLOG, ISD.STRICT_FLOG10, ISD.STRICT_FLOG2, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND,
			ISD.STRICT_LLROUND, ISD.STRICT_FMAXNUM, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FNEARBYINT, ISD.STRICT_FPOW,
			ISD.STRICT_FPOWI, ISD.STRICT_FLDEXP, ISD.STRICT_FRINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FSIN, ISD.STRICT_FSINH, ISD.STRICT_FSQRT,
			ISD.STRICT_FTAN, ISD.STRICT_FTANH, ISD.STRICT_FTRUNC:
			SplitVecResStrictFPOp(n, ref lo, ref hi);
		case ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT:
			SplitVecResFPTOXINTSAT(n, ref lo, ref hi);
		case ISD.UADDO, ISD.SADDO, ISD.USUBO, ISD.SSUBO, ISD.UMULO, ISD.SMULO:
			SplitVecResOverflowOp(n, resNo, ref lo, ref hi);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			SplitVecResFIX(n, ref lo, ref hi);
		case ISD.EXPERIMENTAL_VP_SPLICE:
			SplitVecResVPSPLICE(n, ref lo, ref hi);
		case ISD.EXPERIMENTAL_VP_REVERSE:
			SplitVecResVPREVERSE(n, ref lo, ref hi);
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			SplitVecResPARTIALREDUCEMLA(n, ref lo, ref hi);
		case ISD.GET_ACTIVE_LANE_MASK:
			SplitVecResGETACTIVELANEMASK(n, ref lo, ref hi);
		default:
			Runtime.FatalError("Do not know how to split the result of this operator!");
		}
		// If Lo/Hi is null, the sub-method took care of registering results etc.
		if (lo.mNode != null)
			SetSplitVector(SDValue(n, resNo), lo, hi);
	}

	void IncrementPointer(MemSDNode n, EVT memVT, ref MachinePointerInfo mpi, ref SDValue ptr, uint64* scaledOffset = null)
	{
		SDLoc loc = n;
		int incrementSize = memVT.Bits / 8;
		if (memVT.IsScalableVector)
		{
			let bytesIncrement = mDAG.GetVScale(loc, ptr.Type, APInt(ptr.Bits, (uint64)incrementSize));
			mpi = .Unknown(n.PointerInfo.mAddressSpace);
			if (scaledOffset != null)
				*scaledOffset += (uint64)incrementSize;
			ptr = mDAG.GetNode(ISD.ADD, loc, ptr.Type, ptr, bytesIncrement, SDNodeFlags.NoUnsignedWrap);
		}
		else
		{
			mpi = n.PointerInfo.WithOffset(incrementSize);
			// Increment the pointer to the other half.
			ptr = mDAG.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
		}
	}

	(SDValue, SDValue) SplitMask(SDValue mask) => SplitMask(mask, mask);

	(SDValue, SDValue) SplitMask(SDValue mask, SDLoc loc)
	{
		SDValue maskLo = default;
		SDValue maskHi = default;
		let maskVT = mask.Type;
		if (GetTypeAction(maskVT) == .SplitVector)
			GetSplitVector(mask, ref maskLo, ref maskHi);
		else
			(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		return (maskLo, maskHi);
	}

	void SplitVecResBinOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		GetSplitVector(n[0], ref lhsLo, ref lhsHi);
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetSplitVector(n[1], ref rhsLo, ref rhsHi);
		SDLoc loc = n;
		let flags = n.mFlags;
		int32 opcode = n.mOpcode;
		if (n.NumOperands == 2)
		{
			lo = mDAG.GetNode(opcode, loc, lhsLo.Type, lhsLo, rhsLo, flags);
			hi = mDAG.GetNode(opcode, loc, lhsHi.Type, lhsHi, rhsHi, flags);
			return;
		}
		SDValue maskLo = default;
		SDValue maskHi = default;
		(maskLo, maskHi) = SplitMask(n[2]);
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(n[3], n.GetType(0), loc);
		lo = mDAG.GetNode(opcode, loc, lhsLo.Type, SDValue[?](lhsLo, rhsLo, maskLo, evlLo), flags);
		hi = mDAG.GetNode(opcode, loc, lhsHi.Type, SDValue[?](lhsHi, rhsHi, maskHi, evlHi), flags);
	}

	void SplitVecResTernaryOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue op0Lo = default;
		SDValue op0Hi = default;
		GetSplitVector(n[0], ref op0Lo, ref op0Hi);
		SDValue op1Lo = default;
		SDValue op1Hi = default;
		GetSplitVector(n[1], ref op1Lo, ref op1Hi);
		SDValue op2Lo = default;
		SDValue op2Hi = default;
		GetSplitVector(n[2], ref op2Lo, ref op2Hi);
		SDLoc loc = n;
		let flags = n.mFlags;
		int32 opcode = n.mOpcode;
		if (n.NumOperands == 3)
		{
			lo = mDAG.GetNode(opcode, loc, op0Lo.Type, op0Lo, op1Lo, op2Lo, flags);
			hi = mDAG.GetNode(opcode, loc, op0Hi.Type, op0Hi, op1Hi, op2Hi, flags);
			return;
		}
		SDValue maskLo = default;
		SDValue maskHi = default;
		(maskLo, maskHi) = SplitMask(n[3]);
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(n[4], n.GetType(0), loc);
		lo = mDAG.GetNode(opcode, loc, op0Lo.Type, SDValue[?](op0Lo, op1Lo, op2Lo, maskLo, evlLo), flags);
		hi = mDAG.GetNode(opcode, loc, op0Hi.Type, SDValue[?](op0Hi, op1Hi, op2Hi, maskHi, evlHi), flags);
	}

	void SplitVecResCMP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let ctxt = mDAG.mContext;
		SDLoc loc = n;
		let lhs = n[0];
		let rhs = n[1];
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		if (GetTypeAction(lhs.Type) == .SplitVector)
		{
			GetSplitVector(lhs, ref lhsLo, ref lhsHi);
			GetSplitVector(rhs, ref rhsLo, ref rhsHi);
		}
		else
		{
			(lhsLo, lhsHi) = mDAG.SplitVector(lhs, loc);
			(rhsLo, rhsHi) = mDAG.SplitVector(rhs, loc);
		}
		let splitResVT = n.GetType(0).HalfCount;
		lo = mDAG.GetNode(n.mOpcode, loc, splitResVT, lhsLo, rhsLo);
		hi = mDAG.GetNode(n.mOpcode, loc, splitResVT, lhsHi, rhsHi);
	}

	void SplitVecResFIX(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		GetSplitVector(n[0], ref lhsLo, ref lhsHi);
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetSplitVector(n[1], ref rhsLo, ref rhsHi);
		SDLoc loc = n;
		let op2 = n[2];
		int32 opcode = n.mOpcode;
		lo = mDAG.GetNode(opcode, loc, lhsLo.Type, lhsLo, rhsLo, op2, n.mFlags);
		hi = mDAG.GetNode(opcode, loc, lhsHi.Type, lhsHi, rhsHi, op2, n.mFlags);
	}

	void SplitVecResBITCAST(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// We know the result is a vector.  The input may be either a vector or a
		// scalar value.
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		SDLoc loc = n;
		let inOp = n[0];
		let inVT = inOp.Type;
		// Handle some special cases efficiently.
		switch (GetTypeAction(inVT))
		{
		case .Legal, .PromoteInteger, .PromoteFloat, .SoftPromoteHalf,
			.SoftenFloat, .ScalarizeVector, .WidenVector:
			break;
		case .ExpandInteger, .ExpandFloat:
			if (loVT == hiVT)
			{
				GetExpandedOp(inOp, ref lo, ref hi);
				if (mDAG.mDataLayout.mBigEndian)
					Swap!(lo, hi);
				lo = mDAG.GetNode(ISD.BITCAST, loc, loVT, lo);
				hi = mDAG.GetNode(ISD.BITCAST, loc, hiVT, hi);
				return;
			}
		case .SplitVector:
			GetSplitVector(inOp, ref lo, ref hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, loVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, hiVT, hi);
			return;
		case .ScalarizeScalableVector:
			Runtime.FatalError("Scalarization of scalable vectors is not supported.");
		}
		if (loVT.IsScalableVector)
		{
			let (inLo, inHi) = mDAG.SplitVectorOperand(n, 0);
			lo = mDAG.GetNode(ISD.BITCAST, loc, loVT, inLo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, hiVT, inHi);
			return;
		}
		// In the general case, convert the input to an integer and split it by hand.
		var loIntVT = EVT.Integer(loVT.Bits);
		var hiIntVT = EVT.Integer(hiVT.Bits);
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(loIntVT, hiIntVT);
		SplitInteger(BitConvertToInteger(inOp), loIntVT, hiIntVT, ref lo, ref hi);
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(lo, hi);
		lo = mDAG.GetNode(ISD.BITCAST, loc, loVT, lo);
		hi = mDAG.GetNode(ISD.BITCAST, loc, hiVT, hi);
	}

	void SplitVecResLOOPDEPENDENCEMASK(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		EVT loVT = default;
		EVT hiVT = default;
		let ptrA = n[0];
		let ptrB = n[1];
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		// The lane offset for the "Lo" half of the mask is unchanged.
		lo = mDAG.GetNode(n.mOpcode, loc, loVT, ptrA, ptrB, n[2], n[3]);
		// The lane offset for the "Hi" half of the mask is incremented by the number
		// of elements in the "Lo" half.
		int laneOffset = (int)(n.GetConstantOperand(3) + (uint64)loVT.Count);
		// Note: The lane offset is implicitly scalable for scalable masks.
		hi = mDAG.GetNode(n.mOpcode, loc, hiVT, ptrA, ptrB, n[2], mDAG.GetConstant((uint64)laneOffset, loc, MVT.i64));
	}

	void SplitVecResBUILDVECTOR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let loNumElts = loVT.Count;
		let loOps = scope List<SDValue>();
		for (int i < loNumElts)
			loOps.Add(n[i]);
		lo = mDAG.GetBuildVector(loVT, loc, loOps);
		let hiOps = scope List<SDValue>(n.Operands.Skip(loNumElts));
		hi = mDAG.GetBuildVector(hiVT, loc, hiOps);
	}

	void SplitVecResCONCATVECTORS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		int numSubvectors = n.NumOperands / 2;
		if (numSubvectors == 1)
		{
			lo = n[0];
			hi = n[1];
			return;
		}
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let loOps = scope List<SDValue>();
		for (int i < numSubvectors)
			loOps.Add(n[i]);
		lo = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, loVT, loOps);
		let hiOps = scope List<SDValue>(n.Operands.Skip(numSubvectors));
		hi = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, hiVT, hiOps);
	}

	void SplitVecResEXTRACTSUBVECTOR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let vec = n[0];
		let idx = n[1];
		SDLoc loc = n;
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, loVT, vec, idx);
		let idxVal = idx.mNode.AsZExtValue;
		hi = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, hiVT, vec, mDAG.GetVectorIdxConstant(idxVal + (uint64)loVT.Count, loc));
	}

	void SplitVecResINSERTSUBVECTOR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let vec = n[0];
		let subVec = n[1];
		let idx = n[2];
		SDLoc loc = n;
		GetSplitVector(vec, ref lo, ref hi);
		let vecVT = vec.Type;
		let loVT = lo.Type;
		let subVecVT = subVec.Type;
		let vecElems = vecVT.Count;
		let subElems = subVecVT.Count;
		let loElems = loVT.Count;
		// If we know the index is in the first half, and we know the subvector
		// doesn't cross the boundary between the halves, we can avoid spilling the
		// vector, and insert into the lower half of the split vector directly.
		int idxVal = (int)idx.mNode.AsZExtValue;
		if ((idxVal + subElems) <= loElems)
		{
			lo = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, loVT, lo, subVec, idx);
			return;
		}
		// Similarly if the subvector is fully in the high half, but mind that we
		// can't tell whether a fixed-length subvector is fully within the high half
		// of a scalable vector.
		if ((vecVT.IsScalableVector == subVecVT.IsScalableVector) && (idxVal >= loElems) && ((idxVal + subElems) <= vecElems))
		{
			hi = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, hi.Type, hi, subVec, mDAG.GetVectorIdxConstant((uint64)(idxVal - loElems), loc));
			return;
		}
		if ((GetTypeAction(subVecVT) == .WidenVector) && vec.IsUndef && (subVecVT.Scalar == MVT.i1))
		{
			let wideSubVec = GetWidenedVector(subVec);
			if (wideSubVec.Type == vecVT)
			{
				(lo, hi) = mDAG.SplitVector(wideSubVec, wideSubVec);
				return;
			}
		}
		// Spill the vector to the stack.
		// In cases where the vector is illegal it will be broken down into parts
		// and stored in parts - we should use the alignment for the smallest part.
		let smallestAlign = mDAG.GetReducedAlign(vecVT, false);
		var stackPtr = mDAG.CreateStackTemporary(vecVT.StoreSize, smallestAlign);
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		var store = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, ptrInfo, smallestAlign);
		// Store the new subvector into the specified index.
		let subVecPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, vecVT, subVecVT, idx);
		store = mDAG.GetStore(store, loc, subVec, subVecPtr, MachinePointerInfo.UnknownStack(mf));
		// Load the Lo part from the stack slot.
		lo = mDAG.GetLoad(lo.Type, loc, store, stackPtr, ptrInfo, smallestAlign);
		// Increment the pointer to the other part.
		let load = (LoadSDNode)lo.mNode;
		var mpi = load.PointerInfo;
		IncrementPointer(load, loVT, ref mpi, ref stackPtr);
		// Load the Hi part from the stack slot.
		hi = mDAG.GetLoad(hi.Type, loc, store, stackPtr, mpi, smallestAlign);
	}

	/// Handle splitting an FP where the second operand does not match the first
	/// type. The second operand may be a scalar, or a vector that has exactly as
	/// many elements as the first
	void SplitVecResFPOpMultiType(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		GetSplitVector(n[0], ref lhsLo, ref lhsHi);
		SDLoc loc = n;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		let rhs = n[1];
		let rhsvt = rhs.Type;
		if (rhsvt.IsVector)
		{
			if (GetTypeAction(rhsvt) == .SplitVector)
				GetSplitVector(rhs, ref rhsLo, ref rhsHi);
			else
				(rhsLo, rhsHi) = mDAG.SplitVector(rhs, rhs);
			lo = mDAG.GetNode(n.mOpcode, loc, lhsLo.Type, lhsLo, rhsLo);
			hi = mDAG.GetNode(n.mOpcode, loc, lhsHi.Type, lhsHi, rhsHi);
		}
		else
		{
			lo = mDAG.GetNode(n.mOpcode, loc, lhsLo.Type, lhsLo, rhs);
			hi = mDAG.GetNode(n.mOpcode, loc, lhsHi.Type, lhsHi, rhs);
		}
	}

	void SplitVecResISFPCLASS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		SDValue argLo = default;
		SDValue argHi = default;
		let test = n[1];
		let fpValue = n[0];
		if (GetTypeAction(fpValue.Type) == .SplitVector)
			GetSplitVector(fpValue, ref argLo, ref argHi);
		else
			(argLo, argHi) = mDAG.SplitVector(fpValue, fpValue);
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetNode(ISD.IS_FPCLASS, loc, loVT, argLo, test, n.mFlags);
		hi = mDAG.GetNode(ISD.IS_FPCLASS, loc, hiVT, argHi, test, n.mFlags);
	}

	void SplitVecResInregOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		GetSplitVector(n[0], ref lhsLo, ref lhsHi);
		SDLoc loc = n;
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(((VTSDNode)n[1].mNode).mVT);
		lo = mDAG.GetNode(n.mOpcode, loc, lhsLo.Type, lhsLo, mDAG.GetValueType(loVT));
		hi = mDAG.GetNode(n.mOpcode, loc, lhsHi.Type, lhsHi, mDAG.GetValueType(hiVT));
	}

	void SplitVecResExtVecInRegOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		SDLoc loc = n;
		SDValue inLo = default;
		SDValue inHi = default;
		if (GetTypeAction(n0.Type) == .SplitVector)
			GetSplitVector(n0, ref inLo, ref inHi);
		else
			(inLo, inHi) = mDAG.SplitVectorOperand(n, 0);
		let inLoVT = inLo.Type;
		let inNumElements = inLoVT.Count;
		EVT outLoVT = default;
		EVT outHiVT = default;
		(outLoVT, outHiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let outNumElements = outLoVT.Count;
		// *_EXTEND_VECTOR_INREG instructions extend the lowest elements of the
		// input vector (i.e. we only use InLo):
		// OutLo will extend the first OutNumElements from InLo.
		// OutHi will extend the next OutNumElements from InLo.
		// Shuffle the elements from InLo for OutHi into the bottom elements to
		// create a 'fake' InHi.
		let splitHi = scope List<int32>()..Resize(inNumElements, -1);
		for (int i = 0; i != outNumElements; i++)
			splitHi[i] = (int32)(i + outNumElements);
		inHi = mDAG.GetVectorShuffle(inLoVT, loc, inLo, mDAG.GetUndef(inLoVT), splitHi);
		lo = mDAG.GetNode(opcode, loc, outLoVT, inLo);
		hi = mDAG.GetNode(opcode, loc, outHiVT, inHi);
	}

	void SplitVecResStrictFPOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let numOps = n.NumOperands;
		var chain = n[0];
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let opsLo = scope List<SDValue>()..Resize(numOps);
		let opsHi = scope List<SDValue>()..Resize(numOps);
		// The Chain is the first operand.
		opsLo[0] = chain;
		opsHi[0] = chain;
		// Now process the remaining operands.
		for (int i = 1; i < numOps; i++)
		{
			let op = n[i];
			var opLo = op;
			var opHi = op;
			let inVT = op.Type;
			if (inVT.IsVector)
			{
				// If the input also splits, handle it directly for a
				// compile time speedup. Otherwise split it by hand.
				if (GetTypeAction(inVT) == .SplitVector)
					GetSplitVector(op, ref opLo, ref opHi);
				else
					(opLo, opHi) = mDAG.SplitVectorOperand(n, i);
			}
			opsLo[i] = opLo;
			opsHi[i] = opHi;
		}
		EVT[?] loValueVTs = .(loVT, MVT.Other);
		EVT[?] hiValueVTs = .(hiVT, MVT.Other);
		lo = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(loValueVTs), opsLo, n.mFlags);
		hi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(hiValueVTs), opsHi, n.mFlags);
		// Build a factor node to remember that this Op is independent of the
		// other one.
		chain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
	}

	SDValue UnrollVectorOpStrictFP(SDNode n, int resNE)
	{
		var resNE;
		var chain = n[0];
		let type = n.GetType(0);
		var ne = type.Count;
		let eltVT = type.Scalar;
		SDLoc loc = n;
		let scalars = scope List<SDValue>();
		let operands = scope List<SDValue>()..Resize(n.NumOperands);
		// If ResNE is 0, fully unroll the vector op.
		if (resNE == 0)
			resNE = ne;
		else if (ne > resNE)
			ne = resNE;
		//The results of each unrolled operation, including the chain.
		let chainVTs = mDAG.GetVTList(eltVT, MVT.Other);
		let chains = scope List<SDValue>();
		int i = 0;
		for (i = 0; i != ne; i++)
		{
			operands[0] = chain;
			let e = n.NumOperands;
			for (int j = 1; j != e; j++)
			{
				let operand = n[j];
				let operandVT = operand.Type;
				if (operandVT.IsVector)
				{
					let operandEltVT = operandVT.Scalar;
					operands[j] = mDAG.GetExtractVectorElt(loc, operandEltVT, operand, i);
				}
				else
					operands[j] = operand;
			}
			let scalar = mDAG.GetNode(n.mOpcode, loc, chainVTs, operands, n.mFlags);
			//Add in the scalar as well as its chain value to the
			//result vectors.
			scalars.Add(scalar);
			chains.Add(scalar.GetValue(1));
		}
		for (; i < resNE; i++)
			scalars.Add(mDAG.GetUndef(eltVT));
		// Build a new factor node to connect the chain back together.
		chain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		ReplaceValueWith(SDValue(n, 1), chain);
		// Create a new BUILD_VECTOR node
		let vecVT = EVT.Vector(eltVT, resNE);
		return mDAG.GetBuildVector(vecVT, loc, scalars);
	}

	void SplitVecResOverflowOp(SDNode n, int resNo, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let resVT = n.GetType(0);
		let ovVT = n.GetType(1);
		EVT loResVT = default;
		EVT hiResVT = default;
		EVT loOvVT = default;
		EVT hiOvVT = default;
		(loResVT, hiResVT) = mDAG.GetSplitDestVTs(resVT);
		(loOvVT, hiOvVT) = mDAG.GetSplitDestVTs(ovVT);
		SDValue loLHS = default;
		SDValue hiLHS = default;
		SDValue loRHS = default;
		SDValue hiRHS = default;
		if (GetTypeAction(resVT) == .SplitVector)
		{
			GetSplitVector(n[0], ref loLHS, ref hiLHS);
			GetSplitVector(n[1], ref loRHS, ref hiRHS);
		}
		else
		{
			(loLHS, hiLHS) = mDAG.SplitVectorOperand(n, 0);
			(loRHS, hiRHS) = mDAG.SplitVectorOperand(n, 1);
		}
		int32 opcode = n.mOpcode;
		let loVTs = mDAG.GetVTList(loResVT, loOvVT);
		let hiVTs = mDAG.GetVTList(hiResVT, hiOvVT);
		let loNode = mDAG.GetNode(opcode, loc, loVTs, SDValue[?](loLHS, loRHS), n.mFlags).mNode;
		let hiNode = mDAG.GetNode(opcode, loc, hiVTs, SDValue[?](hiLHS, hiRHS), n.mFlags).mNode;
		lo = SDValue(loNode, resNo);
		hi = SDValue(hiNode, resNo);
		// Replace the other vector result not being explicitly split here.
		int otherNo = 1 - resNo;
		let otherVT = n.GetType(otherNo);
		if (GetTypeAction(otherVT) == .SplitVector)
			SetSplitVector(SDValue(n, otherNo), SDValue(loNode, otherNo), SDValue(hiNode, otherNo));
		else
		{
			let otherVal = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, otherVT, SDValue(loNode, otherNo), SDValue(hiNode, otherNo));
			ReplaceValueWith(SDValue(n, otherNo), otherVal);
		}
	}

	void SplitVecResINSERTVECTORELT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		var vec = n[0];
		var elt = n[1];
		var idx = n[2];
		SDLoc loc = n;
		GetSplitVector(vec, ref lo, ref hi);
		if (let cIdx = idx.mNode as ConstantSDNode)
		{
			int idxVal = (int)cIdx.ZExtValue;
			let loNumElts = lo.Type.Count;
			if (idxVal < loNumElts)
			{
				lo = mDAG.GetNode(ISD.INSERT_VECTOR_ELT, loc, lo.Type, lo, elt, idx);
				return;
			}
			else if (!vec.Type.IsScalableVector)
			{
				hi = mDAG.GetInsertVectorElt(loc, hi, elt, idxVal - loNumElts);
				return;
			}
		}
		// Make the vector elements byte-addressable if they aren't already.
		var vecVT = vec.Type;
		var eltVT = vecVT.Scalar;
		if (!eltVT.IsByteSized)
		{
			eltVT = eltVT.ChangeTypeToInteger().RoundInteger;
			vecVT = vecVT.ChangeElementType(eltVT);
			vec = mDAG.GetNode(ISD.ANY_EXTEND, loc, vecVT, vec);
			// Extend the element type to match if needed.
			if (eltVT.BitsGT(elt.Type))
				elt = mDAG.GetNode(ISD.ANY_EXTEND, loc, eltVT, elt);
		}
		// Spill the vector to the stack.
		// In cases where the vector is illegal it will be broken down into parts
		// and stored in parts - we should use the alignment for the smallest part.
		let smallestAlign = mDAG.GetReducedAlign(vecVT, false);
		var stackPtr = mDAG.CreateStackTemporary(vecVT.StoreSize, smallestAlign);
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		var store = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, ptrInfo, smallestAlign);
		// Store the new element.  This may be larger than the vector element type,
		// so use a truncating store.
		let eltPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, vecVT, idx);
		store = mDAG.GetTruncStore(store, loc, elt, eltPtr, MachinePointerInfo.UnknownStack(mf), eltVT, MathExtras.CommonAlignment(smallestAlign,
			(uint64)(eltVT.Bits / 8)));
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(vecVT);
		// Load the Lo part from the stack slot.
		lo = mDAG.GetLoad(loVT, loc, store, stackPtr, ptrInfo, smallestAlign);
		// Increment the pointer to the other part.
		let load = (LoadSDNode)lo.mNode;
		var mpi = load.PointerInfo;
		IncrementPointer(load, loVT, ref mpi, ref stackPtr);
		hi = mDAG.GetLoad(hiVT, loc, store, stackPtr, mpi, smallestAlign);
		// If we adjusted the original type, we need to truncate the results.
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		if (loVT != lo.Type)
			lo = mDAG.GetNode(ISD.TRUNCATE, loc, loVT, lo);
		if (hiVT != hi.Type)
			hi = mDAG.GetNode(ISD.TRUNCATE, loc, hiVT, hi);
	}

	void SplitVecResSTEPVECTOR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let step = n[0];
		lo = mDAG.GetNode(ISD.STEP_VECTOR, loc, loVT, step);
		// Hi = Lo + (EltCnt * Step)
		let eltVT = step.Type;
		let stepVal = step.mNode.AsAPIntValue;
		var startOfHi = mDAG.GetVScale(loc, eltVT, stepVal * APInt(stepVal.Width, (uint64)loVT.Count));
		startOfHi = mDAG.GetSExtOrTrunc(startOfHi, loc, hiVT.Scalar);
		startOfHi = mDAG.GetNode(ISD.SPLAT_VECTOR, loc, hiVT, startOfHi);
		hi = mDAG.GetNode(ISD.STEP_VECTOR, loc, hiVT, step);
		hi = mDAG.GetNode(ISD.ADD, loc, hiVT, hi, startOfHi);
	}

	void SplitVecResScalarOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetNode(n.mOpcode, loc, loVT, n[0]);
		if (n.mOpcode == ISD.SCALAR_TO_VECTOR)
			hi = mDAG.GetPoison(hiVT);
		else
			hi = lo;
	}

	void SplitVecResLOAD(LoadSDNode ld, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = ld;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(ld.GetType(0));
		let extType = ld.ExtensionType;
		var ch = ld.Chain;
		var ptr = ld.BasePtr;
		let offset = mDAG.GetUndef(ptr.Type);
		let memoryVT = ld.mMemoryVT;
		let mmoFlags = ld.mMMO.mFlags;
		let aaInfo = ld.AAInfo;
		EVT loMemVT = default;
		EVT hiMemVT = default;
		(loMemVT, hiMemVT) = mDAG.GetSplitDestVTs(memoryVT);
		if (!loMemVT.IsByteSized || !hiMemVT.IsByteSized)
		{
			SDValue value = default;
			SDValue newChain = default;
			(value, newChain) = mTLI.ScalarizeVectorLoad(ld, mDAG);
			(lo, hi) = mDAG.SplitVector(value, loc);
			ReplaceValueWith(SDValue(ld, 1), newChain);
			return;
		}
		lo = mDAG.GetLoad(MemIndexedMode.Unindexed, extType, loVT, loc, ch, ptr, offset, ld.PointerInfo, loMemVT, ld.BaseAlign, mmoFlags, aaInfo);
		MachinePointerInfo mpi = default;
		IncrementPointer(ld, loMemVT, ref mpi, ref ptr);
		hi = mDAG.GetLoad(MemIndexedMode.Unindexed, extType, hiVT, loc, ch, ptr, offset, mpi, hiMemVT, ld.BaseAlign, mmoFlags, aaInfo);
		// Build a factor node to remember that this load is independent of the
		// other one.
		ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(ld, 1), ch);
	}

	void SplitVecResVPLOAD(VPLoadStoreSDNode ld, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = ld;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(ld.GetType(0));
		let extType = ld.ExtensionType;
		var ch = ld.Chain;
		var ptr = ld.BasePtr;
		let offset = ld.Offset;
		let alignment = ld.BaseAlign;
		let mask = ld.Mask;
		let evl = ld.VectorLength;
		let memoryVT = ld.mMemoryVT;
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(memoryVT, loVT, out hiIsEmpty);
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if (mask.Opcode == ISD.SETCC)
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref maskLo, ref maskHi);
			else
				(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		}
		// Split EVL operand
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(evl, ld.GetType(0), loc);
		var mmo = mDAG.mMF.CreateMemOperand(ld.PointerInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, ld.AAInfo, ld.Ranges);
		lo = mDAG.GetLoadVP(ld.AddressingMode, extType, loVT, loc, ch, ptr, offset, maskLo, evlLo, loMemVT, mmo, ld.IsExpandingLoad);
		if (hiIsEmpty)
		{
			// The hi vp_load has zero storage size. We therefore simply set it to
			// the low vp_load and rely on subsequent removal from the chain.
			hi = lo;
		}
		else
		{
			// Generate hi vp_load.
			ptr = mTLI.IncrementMemoryAddress(ptr, maskLo, loc, loMemVT, mDAG, ld.IsExpandingLoad);
			MachinePointerInfo mpi = default;
			if (loMemVT.IsScalableVector)
				mpi = .Unknown(ld.PointerInfo.mAddressSpace);
			else
				mpi = ld.PointerInfo.WithOffset(loMemVT.StoreSize);
			mmo = mDAG.mMF.CreateMemOperand(mpi, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, ld.AAInfo, ld.Ranges);
			hi = mDAG.GetLoadVP(ld.AddressingMode, extType, hiVT, loc, ch, ptr, offset, maskHi, evlHi, hiMemVT, mmo, ld.IsExpandingLoad);
		}
		// Build a factor node to remember that this load is independent of the
		// other one.
		ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(ld, 1), ch);
	}

	void SplitVecResVPLOADFF(VPLoadFFSDNode ld, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = ld;
		let (loVT, hiVT) = mDAG.GetSplitDestVTs(ld.GetType(0));
		let ch = ld.Chain;
		let ptr = ld.BasePtr;
		let alignment = ld.BaseAlign;
		let mask = ld.Mask;
		let evl = ld.VectorLength;
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if (mask.Opcode == ISD.SETCC)
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref maskLo, ref maskHi);
			else
				(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		}
		// Split EVL operand
		let (evlLo, evlHi) = mDAG.SplitEVL(evl, ld.GetType(0), loc);
		let mmo = mDAG.mMF.CreateMemOperand(ld.PointerInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, ld.AAInfo, ld.Ranges);
		lo = mDAG.GetLoadFFVP(loVT, loc, ch, ptr, maskLo, evlLo, mmo);
		// Fill the upper half with poison.
		hi = mDAG.GetPoison(hiVT);
		ReplaceValueWith(SDValue(ld, 1), lo.GetValue(1));
		ReplaceValueWith(SDValue(ld, 2), lo.GetValue(2));
	}

	void SplitVecResVPSTRIDEDLOAD(VPLoadStoreSDNode sld, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = sld;
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(sld.GetType(0));
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(sld.mMemoryVT, loVT, out hiIsEmpty);
		let mask = sld.Mask;
		SDValue loMask = default;
		SDValue hiMask = default;
		if (mask.Opcode == ISD.SETCC)
			SplitVecResSETCC(mask.mNode, ref loMask, ref hiMask);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref loMask, ref hiMask);
			else
				(loMask, hiMask) = mDAG.SplitVector(mask, loc);
		}
		SDValue loEVL = default;
		SDValue hiEVL = default;
		(loEVL, hiEVL) = mDAG.SplitEVL(sld.VectorLength, sld.GetType(0), loc);
		// Generate the low vp_strided_load
		lo = mDAG.GetStridedLoadVP(sld.AddressingMode, sld.ExtensionType, loVT, loc, sld.Chain, sld.BasePtr, sld.Offset, sld.Stride,
			loMask, loEVL, loMemVT, sld.mMMO, sld.IsExpandingLoad);
		if (hiIsEmpty)
		{
			// The high vp_strided_load has zero storage size. We therefore simply set
			// it to the low vp_strided_load and rely on subsequent removal from the
			// chain.
			hi = lo;
		}
		else
		{
			// Generate the high vp_strided_load.
			// To calculate the high base address, we need to sum to the low base
			// address stride number of bytes for each element already loaded by low,
			// that is: Ptr = Ptr + (LoEVL * Stride)
			let ptrVT = sld.BasePtr.Type;
			let increment = mDAG.GetNode(ISD.MUL, loc, ptrVT, loEVL, mDAG.GetSExtOrTrunc(sld.Stride, loc, ptrVT));
			let ptr = mDAG.GetNode(ISD.ADD, loc, ptrVT, sld.BasePtr, increment);
			var alignment = sld.BaseAlign;
			if (loMemVT.IsScalableVector)
				alignment = MathExtras.CommonAlignment(alignment, (uint64)(loMemVT.Bits / 8));
			let mmo = mDAG.mMF.CreateMemOperand(MachinePointerInfo.Unknown(sld.PointerInfo.mAddressSpace), MachineMemOperand.Flags.Load,
				MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, sld.AAInfo, sld.Ranges);
			hi = mDAG.GetStridedLoadVP(sld.AddressingMode, sld.ExtensionType, hiVT, loc, sld.Chain, ptr, sld.Offset, sld.Stride, hiMask, hiEVL,
				hiMemVT, mmo, sld.IsExpandingLoad);
		}
		// Build a factor node to remember that this load is independent of the
		// other one.
		let ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(sld, 1), ch);
	}

	void SplitVecResMLOAD(MaskedLoadSDNode mld, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = mld;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(mld.GetType(0));
		var ch = mld.Chain;
		var ptr = mld.BasePtr;
		let offset = mld.Offset;
		let mask = mld.Mask;
		let passThru = mld.PassThru;
		let alignment = mld.BaseAlign;
		let extType = mld.ExtensionType;
		let mmoFlags = mld.mMMO.mFlags;
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if (mask.Opcode == ISD.SETCC)
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref maskLo, ref maskHi);
			else
				(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		}
		let memoryVT = mld.mMemoryVT;
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(memoryVT, loVT, out hiIsEmpty);
		SDValue passThruLo = default;
		SDValue passThruHi = default;
		if (GetTypeAction(passThru.Type) == .SplitVector)
			GetSplitVector(passThru, ref passThruLo, ref passThruHi);
		else
			(passThruLo, passThruHi) = mDAG.SplitVector(passThru, loc);
		var mmo = mDAG.mMF.CreateMemOperand(mld.PointerInfo, mmoFlags, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, mld.AAInfo, mld.Ranges);
		lo = mDAG.GetMaskedLoad(loVT, loc, ch, ptr, offset, maskLo, passThruLo, loMemVT, mmo, mld.AddressingMode, extType, mld.IsExpandingLoad);
		if (hiIsEmpty)
		{
			// The hi masked load has zero storage size. We therefore simply set it to
			// the low masked load and rely on subsequent removal from the chain.
			hi = lo;
		}
		else
		{
			// Generate hi masked load.
			ptr = mTLI.IncrementMemoryAddress(ptr, maskLo, loc, loMemVT, mDAG, mld.IsExpandingLoad);
			MachinePointerInfo mpi = default;
			if (loMemVT.IsScalableVector)
				mpi = .Unknown(mld.PointerInfo.mAddressSpace);
			else
				mpi = mld.PointerInfo.WithOffset(loMemVT.StoreSize);
			mmo = mDAG.mMF.CreateMemOperand(mpi, mmoFlags, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, mld.AAInfo, mld.Ranges);
			hi = mDAG.GetMaskedLoad(hiVT, loc, ch, ptr, offset, maskHi, passThruHi, hiMemVT, mmo, mld.AddressingMode, extType, mld.IsExpandingLoad);
		}
		// Build a factor node to remember that this load is independent of the
		// other one.
		ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(mld, 1), ch);
	}

	void SplitVecResGather(MemSDNode n, ref SDValue lo, ref SDValue hi, bool splitSETCC = false)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		var ch = n.Chain;
		let ptr = n.BasePtr;
		SDValue mask, index, scale;
		if (let msc = n as MaskedGatherSDNode)
			(mask, index, scale) = (msc.Mask, msc.Index, msc.Scale);
		else
		{
			let vpsc = (VPGatherScatterSDNode)n;
			(mask, index, scale) = (vpsc.Mask, vpsc.Index, vpsc.Scale);
		}
		let memoryVT = n.mMemoryVT;
		let alignment = n.BaseAlign;
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if (splitSETCC && (mask.Opcode == ISD.SETCC))
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
			(maskLo, maskHi) = SplitMask(mask, loc);
		EVT loMemVT = default;
		EVT hiMemVT = default;
		// Split MemoryVT
		(loMemVT, hiMemVT) = mDAG.GetSplitDestVTs(memoryVT);
		SDValue indexHi = default;
		SDValue indexLo = default;
		if (GetTypeAction(index.Type) == .SplitVector)
			GetSplitVector(index, ref indexLo, ref indexHi);
		else
			(indexLo, indexHi) = mDAG.SplitVector(index, loc);
		let mmoFlags = n.mMMO.mFlags;
		let mmo = mDAG.mMF.CreateMemOperand(n.PointerInfo, mmoFlags, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		if (let mgt = n as MaskedGatherSDNode)
		{
			let passThru = mgt.PassThru;
			SDValue passThruLo = default;
			SDValue passThruHi = default;
			if (GetTypeAction(passThru.Type) == .SplitVector)
				GetSplitVector(passThru, ref passThruLo, ref passThruHi);
			else
				(passThruLo, passThruHi) = mDAG.SplitVector(passThru, loc);
			let extType = mgt.ExtensionType;
			let indexTy = mgt.IndexType;
			SDValue[?] opsLo = .(ch, passThruLo, maskLo, ptr, indexLo, scale);
			lo = mDAG.GetMaskedGather(mDAG.GetVTList(loVT, MVT.Other), loMemVT, loc, opsLo, mmo, indexTy, extType);
			SDValue[?] opsHi = .(ch, passThruHi, maskHi, ptr, indexHi, scale);
			hi = mDAG.GetMaskedGather(mDAG.GetVTList(hiVT, MVT.Other), hiMemVT, loc, opsHi, mmo, indexTy, extType);
		}
		else
		{
			let vpgt = (VPGatherScatterSDNode)n;
			SDValue evlLo = default;
			SDValue evlHi = default;
			(evlLo, evlHi) = mDAG.SplitEVL(vpgt.VectorLength, memoryVT, loc);
			SDValue[?] opsLo = .(ch, ptr, indexLo, scale, maskLo, evlLo);
			lo = mDAG.GetGatherVP(mDAG.GetVTList(loVT, MVT.Other), loMemVT, loc, opsLo, mmo, vpgt.IndexType);
			SDValue[?] opsHi = .(ch, ptr, indexHi, scale, maskHi, evlHi);
			hi = mDAG.GetGatherVP(mDAG.GetVTList(hiVT, MVT.Other), hiMemVT, loc, opsHi, mmo, vpgt.IndexType);
		}
		// Build a factor node to remember that this load is independent of the
		// other one.
		ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), ch);
	}

	void SplitVecResVECTORCOMPRESS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// This is not "trivial", as there is a dependency between the two subvectors.
		// Depending on the number of 1s in the mask, the elements from the Hi vector
		// need to be moved to the Lo vector. Passthru values make this even harder.
		// We try to use VECTOR_COMPRESS if the target has custom lowering with
		// smaller types and passthru is undef, as it is most likely faster than the
		// fully expand path. Otherwise, just do the full expansion as one "big"
		// operation and then extract the Lo and Hi vectors from that. This gets
		// rid of VECTOR_COMPRESS and all other operands can be legalized later.
		SDLoc loc = n;
		let vecVT = n.GetType(0);
		let (loVT, hiVT) = mDAG.GetSplitDestVTs(vecVT);
		var hasCustomLowering = false;
		var checkVT = loVT;
		while (checkVT.Count > 1)
		{
			// TLI.isOperationLegalOrCustom requires a legal type, but we could have a
			// custom lowering for illegal types. So we do the checks separately.
			if (mTLI.IsOperationLegal(ISD.VECTOR_COMPRESS, checkVT) || mTLI.IsOperationCustom(ISD.VECTOR_COMPRESS, checkVT))
			{
				hasCustomLowering = true;
				break;
			}
			checkVT = checkVT.HalfCount;
		}
		let passthru = n[2];
		if (!hasCustomLowering)
		{
			let compressed = mTLI.ExpandVECTORCOMPRESS(n, mDAG);
			(lo, hi) = mDAG.SplitVector(compressed, loc, loVT, hiVT);
			return;
		}
		// Try to VECTOR_COMPRESS smaller vectors and combine via a stack store+load.
		let mask = n[1];
		SDValue loMask = default;
		SDValue hiMask = default;
		(lo, hi) = mDAG.SplitVectorOperand(n, 0);
		(loMask, hiMask) = SplitMask(mask);
		let undefPassthru = mDAG.GetUndef(loVT);
		lo = mDAG.GetNode(ISD.VECTOR_COMPRESS, loc, loVT, lo, loMask, undefPassthru);
		hi = mDAG.GetNode(ISD.VECTOR_COMPRESS, loc, hiVT, hi, hiMask, undefPassthru);
		let stackPtr = mDAG.CreateStackTemporary(vecVT.StoreSize, mDAG.GetReducedAlign(vecVT, false));
		let mf = mDAG.mMF;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, ((FrameIndexSDNode)stackPtr.mNode).mIndex);
		let maskVT = loMask.Type;
		// We store LoVec and then insert HiVec starting at offset=|1s| in LoMask.
		let wideMaskVT = EVT.Vector(MVT.i32, maskVT.Count, maskVT.IsScalableVector);
		let wideMask = mDAG.GetNode(ISD.ZERO_EXTEND, loc, wideMaskVT, loMask);
		var offset = mDAG.GetNode(ISD.VECREDUCE_ADD, loc, MVT.i32, wideMask);
		offset = mTLI.GetVectorElementPointer(mDAG, stackPtr, vecVT, offset);
		var chain = mDAG.EntryNode;
		chain = mDAG.GetStore(chain, loc, lo, stackPtr, ptrInfo);
		chain = mDAG.GetStore(chain, loc, hi, offset, MachinePointerInfo.UnknownStack(mf));
		var compressed = mDAG.GetLoad(vecVT, loc, chain, stackPtr, ptrInfo);
		if (!passthru.IsUndef)
			compressed = mDAG.GetNode(ISD.VSELECT, loc, vecVT, mask, compressed, passthru);
		(lo, hi) = mDAG.SplitVector(compressed, loc);
	}

	void SplitVecResSETCC(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		// If the input also splits, handle it directly. Otherwise split it by hand.
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		if (GetTypeAction(n[0].Type) == .SplitVector)
			GetSplitVector(n[0], ref ll, ref lh);
		else
			(ll, lh) = mDAG.SplitVectorOperand(n, 0);
		if (GetTypeAction(n[1].Type) == .SplitVector)
			GetSplitVector(n[1], ref rl, ref rh);
		else
			(rl, rh) = mDAG.SplitVectorOperand(n, 1);
		if (n.mOpcode == ISD.SETCC)
		{
			lo = mDAG.GetNode(n.mOpcode, loc, loVT, ll, rl, n[2]);
			hi = mDAG.GetNode(n.mOpcode, loc, hiVT, lh, rh, n[2]);
		}
		else
		{
			SDValue maskLo = default;
			SDValue maskHi = default;
			SDValue evlLo = default;
			SDValue evlHi = default;
			(maskLo, maskHi) = SplitMask(n[3]);
			(evlLo, evlHi) = mDAG.SplitEVL(n[4], n.GetType(0), loc);
			lo = mDAG.GetNode(n.mOpcode, loc, loVT, ll, rl, n[2], maskLo, evlLo);
			hi = mDAG.GetNode(n.mOpcode, loc, hiVT, lh, rh, n[2], maskHi, evlHi);
		}
	}

	void SplitVecResUnaryOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Get the dest types - they may not match the input types, e.g. int_to_fp.
		EVT loVT = default;
		EVT hiVT = default;
		SDLoc loc = n;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		// If the input also splits, handle it directly for a compile time speedup.
		// Otherwise split it by hand.
		let inVT = n[0].Type;
		if (GetTypeAction(inVT) == .SplitVector)
			GetSplitVector(n[0], ref lo, ref hi);
		else
			(lo, hi) = mDAG.SplitVectorOperand(n, 0);
		let flags = n.mFlags;
		int32 opcode = n.mOpcode;
		if (n.NumOperands <= 2)
		{
			if ((opcode == ISD.FP_ROUND) || (opcode == ISD.AssertNoFPClass))
			{
				lo = mDAG.GetNode(opcode, loc, loVT, lo, n[1], flags);
				hi = mDAG.GetNode(opcode, loc, hiVT, hi, n[1], flags);
			}
			else
			{
				lo = mDAG.GetNode(opcode, loc, loVT, lo, flags);
				hi = mDAG.GetNode(opcode, loc, hiVT, hi, flags);
			}
			return;
		}
		SDValue maskLo = default;
		SDValue maskHi = default;
		(maskLo, maskHi) = SplitMask(n[1]);
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(n[2], n.GetType(0), loc);
		lo = mDAG.GetNode(opcode, loc, loVT, SDValue[?](lo, maskLo, evlLo), flags);
		hi = mDAG.GetNode(opcode, loc, hiVT, SDValue[?](hi, maskHi, evlHi), flags);
	}

	void SplitVecResADDRSPACECAST(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let (loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		// If the input also splits, handle it directly for a compile time speedup.
		// Otherwise split it by hand.
		let inVT = n[0].Type;
		if (GetTypeAction(inVT) == .SplitVector)
			GetSplitVector(n[0], ref lo, ref hi);
		else
			(lo, hi) = mDAG.SplitVectorOperand(n, 0);
		let addrSpaceCastN = (AddrSpaceCastSDNode)n;
		let srcAS = addrSpaceCastN.mSrcAddressSpace;
		let destAS = addrSpaceCastN.mDestAddressSpace;
		lo = mDAG.GetAddrSpaceCast(loc, loVT, lo, srcAS, destAS);
		hi = mDAG.GetAddrSpaceCast(loc, hiVT, hi, srcAS, destAS);
	}

	void SplitVecResUnaryOpWithTwoResults(SDNode n, int resNo, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let (loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		let (loVT1, hiVT1) = mDAG.GetSplitDestVTs(n.GetType(1));
		// If the input also splits, handle it directly for a compile time speedup.
		// Otherwise split it by hand.
		let inVT = n[0].Type;
		if (GetTypeAction(inVT) == .SplitVector)
			GetSplitVector(n[0], ref lo, ref hi);
		else
			(lo, hi) = mDAG.SplitVectorOperand(n, 0);
		lo = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(loVT, loVT1), lo, n.mFlags);
		hi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(hiVT, hiVT1), hi, n.mFlags);
		let hiNode = hi.mNode;
		let loNode = lo.mNode;
		// Replace the other vector result not being explicitly split here.
		int otherNo = 1 - resNo;
		let otherVT = n.GetType(otherNo);
		if (GetTypeAction(otherVT) == .SplitVector)
			SetSplitVector(SDValue(n, otherNo), SDValue(loNode, otherNo), SDValue(hiNode, otherNo));
		else
		{
			let otherVal = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, otherVT, SDValue(loNode, otherNo), SDValue(hiNode, otherNo));
			ReplaceValueWith(SDValue(n, otherNo), otherVal);
		}
	}

	void SplitVecResExtendOp(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let srcVT = n[0].Type;
		let destVT = n.GetType(0);
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(destVT);
		// We can do better than a generic split operation if the extend is doing
		// more than just doubling the width of the elements and the following are
		// true:
		//   - The number of vector elements is even,
		//   - the source type is legal,
		//   - the type of a split source is illegal,
		//   - the type of an extended (by doubling element size) source is legal, and
		//   - the type of that extended source when split is legal.
		// This won't necessarily completely legalize the operation, but it will
		// more effectively move in the right direction and prevent falling down
		// to scalarization in many cases due to the input vector being split too
		// far.
		if ((srcVT.Count % 2 == 0) && ((srcVT.ScalarBits * 2) < destVT.ScalarBits))
		{
			let ctx = mDAG.mContext;
			let newSrcVT = srcVT.WidenIntegerElements;
			let splitSrcVT = srcVT.HalfCount;
			EVT splitLoVT = default;
			EVT splitHiVT = default;
			(splitLoVT, splitHiVT) = mDAG.GetSplitDestVTs(newSrcVT);
			if (mTLI.IsTypeLegal(srcVT) && !mTLI.IsTypeLegal(splitSrcVT) && mTLI.IsTypeLegal(newSrcVT) && mTLI.IsTypeLegal(splitLoVT))
			{
				if (!n.IsVPOpcode)
				{
					// Extend the source vector by one step.
					let newSrc = mDAG.GetNode(n.mOpcode, loc, newSrcVT, n[0]);
					// Get the low and high halves of the new, extended one step, vector.
					(lo, hi) = mDAG.SplitVector(newSrc, loc);
					// Extend those vector halves the rest of the way.
					lo = mDAG.GetNode(n.mOpcode, loc, loVT, lo);
					hi = mDAG.GetNode(n.mOpcode, loc, hiVT, hi);
					return;
				}
				// Extend the source vector by one step.
				let newSrc = mDAG.GetNode(n.mOpcode, loc, newSrcVT, n[0], n[1], n[2]);
				// Get the low and high halves of the new, extended one step, vector.
				(lo, hi) = mDAG.SplitVector(newSrc, loc);
				SDValue maskLo = default;
				SDValue maskHi = default;
				(maskLo, maskHi) = SplitMask(n[1]);
				SDValue evlLo = default;
				SDValue evlHi = default;
				(evlLo, evlHi) = mDAG.SplitEVL(n[2], n.GetType(0), loc);
				// Extend those vector halves the rest of the way.
				lo = mDAG.GetNode(n.mOpcode, loc, loVT, SDValue[?](lo, maskLo, evlLo));
				hi = mDAG.GetNode(n.mOpcode, loc, hiVT, SDValue[?](hi, maskHi, evlHi));
				return;
			}
		}
		// Fall back to the generic unary operator splitting otherwise.
		SplitVecResUnaryOp(n, ref lo, ref hi);
	}

	void SplitVecResVECTORSHUFFLE(ShuffleVectorSDNode n, ref SDValue lo, ref SDValue hi)
	{
		// The low and high parts of the original input give four input vectors.
		SDValue[4] inputs = default;
		GetSplitVector(n[0], ref inputs[0], ref inputs[1]);
		GetSplitVector(n[1], ref inputs[2], ref inputs[3]);
		scope ShuffleSplitter(mDAG, n, inputs).Run(n.Mask, ref lo, ref hi);
	}

	void SplitVecResVAARG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let ovt = n.GetType(0);
		let nvt = ovt.HalfCount;
		var chain = n[0];
		let ptr = n[1];
		let sv = n[2];
		SDLoc loc = n;
		let alignment = mDAG.mDataLayout.ABIAlign(nvt.GetType(mDAG.mContext));
		lo = mDAG.GetVAArg(nvt, loc, chain, ptr, sv, (int)alignment);
		hi = mDAG.GetVAArg(nvt, loc, lo.GetValue(1), ptr, sv, (int)alignment);
		chain = hi.GetValue(1);
		// Modified the chain - switch anything that used the old chain to use
		// the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
	}

	void SplitVecResFPTOXINTSAT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT dstVTLo = default;
		EVT dstVTHi = default;
		(dstVTLo, dstVTHi) = mDAG.GetSplitDestVTs(n.GetType(0));
		SDLoc loc = n;
		SDValue srcLo = default;
		SDValue srcHi = default;
		let srcVT = n[0].Type;
		if (GetTypeAction(srcVT) == .SplitVector)
			GetSplitVector(n[0], ref srcLo, ref srcHi);
		else
			(srcLo, srcHi) = mDAG.SplitVectorOperand(n, 0);
		lo = mDAG.GetNode(n.mOpcode, loc, dstVTLo, srcLo, n[1]);
		hi = mDAG.GetNode(n.mOpcode, loc, dstVTHi, srcHi, n[1]);
	}

	void SplitVecResVECTORREVERSE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue inLo = default;
		SDValue inHi = default;
		GetSplitVector(n[0], ref inLo, ref inHi);
		SDLoc loc = n;
		lo = mDAG.GetNode(ISD.VECTOR_REVERSE, loc, inHi.Type, inHi);
		hi = mDAG.GetNode(ISD.VECTOR_REVERSE, loc, inLo.Type, inLo);
	}

	void SplitVecResVECTORSPLICE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let expanded = mTLI.ExpandVectorSplice(n, mDAG);
		(lo, hi) = mDAG.SplitVector(expanded, loc);
	}

	void SplitVecResVPREVERSE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		let val = n[0];
		let mask = n[1];
		let evl = n[2];
		SDLoc loc = n;
		// Fallback to VP_STRIDED_STORE to stack followed by VP_LOAD.
		let alignment = mDAG.GetReducedAlign(type, false);
		let memVT = EVT.Vector(type.Scalar, type.Count, type.IsScalableVector);
		let stackPtr = mDAG.CreateStackTemporary(memVT.StoreSize, alignment);
		let ptrVT = stackPtr.Type;
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		let storeMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
		let loadMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
		int eltWidth = type.ScalarBits / 8;
		let numElemMinus1 = mDAG.GetNode(ISD.SUB, loc, ptrVT, mDAG.GetZExtOrTrunc(evl, loc, ptrVT), mDAG.GetConstant(1, loc, ptrVT));
		let startOffset = mDAG.GetNode(ISD.MUL, loc, ptrVT, numElemMinus1, mDAG.GetConstant((uint64)eltWidth, loc, ptrVT));
		let storePtr = mDAG.GetNode(ISD.ADD, loc, ptrVT, stackPtr, startOffset);
		let stride = mDAG.GetConstant((uint64)-eltWidth, loc, ptrVT);
		let trueMask = mDAG.GetBoolConstant(true, loc, mask.Type, type);
		let store = mDAG.GetStridedStoreVP(mDAG.EntryNode, loc, val, storePtr, mDAG.GetUndef(ptrVT), stride, trueMask, evl, memVT, storeMMO,
			MemIndexedMode.Unindexed);
		let load = mDAG.GetLoadVP(type, loc, store, stackPtr, mask, evl, loadMMO);
		(lo, hi) = mDAG.SplitVector(load, loc);
	}

	void SplitVecResVPSPLICE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		let v1 = n[0];
		let v2 = n[1];
		let imm = ((ConstantSDNode)n[2].mNode).SExtValue;
		let mask = n[3];
		var evl1 = n[4];
		let evl2 = n[5];
		SDLoc loc = n;
		// Since EVL2 is considered the real VL it gets promoted during
		// SelectionDAGBuilder. Promote EVL1 here if needed.
		if (GetTypeAction(evl1.Type) == .PromoteInteger)
			evl1 = ZExtPromotedInteger(evl1);
		let alignment = mDAG.GetReducedAlign(type, false);
		let memVT = EVT.Vector(type.Scalar, type.Count * 2, type.IsScalableVector);
		var stackPtr = mDAG.CreateStackTemporary(memVT.StoreSize, alignment);
		let ptrVT = stackPtr.Type;
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		let storeMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
		let loadMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
		var stackPtr2 = mTLI.GetVectorElementPointer(mDAG, stackPtr, type, evl1);
		let trueMask = mDAG.GetBoolConstant(true, loc, mask.Type, type);
		let storeV1 = mDAG.GetStoreVP(mDAG.EntryNode, loc, v1, stackPtr, mDAG.GetUndef(ptrVT), trueMask, evl1, v1.Type, storeMMO, MemIndexedMode.Unindexed);
		let storeV2 = mDAG.GetStoreVP(storeV1, loc, v2, stackPtr2, mDAG.GetUndef(ptrVT), trueMask, evl2, v2.Type, storeMMO, MemIndexedMode.Unindexed);
		SDValue load = default;
		if (imm >= 0)
		{
			stackPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, type, n[2]);
			load = mDAG.GetLoadVP(type, loc, storeV2, stackPtr, mask, evl2, loadMMO);
		}
		else
		{
			uint64 trailingElts = (uint64)-imm;
			int eltWidth = type.ScalarBits / 8;
			var trailingBytes = mDAG.GetConstant(trailingElts * (uint64)eltWidth, loc, ptrVT);
			// Make sure TrailingBytes doesn't exceed the size of vec1.
			let offsetToV2 = mDAG.GetNode(ISD.SUB, loc, ptrVT, stackPtr2, stackPtr);
			trailingBytes = mDAG.GetNode(ISD.UMIN, loc, ptrVT, trailingBytes, offsetToV2);
			// Calculate the start address of the spliced result.
			stackPtr2 = mDAG.GetNode(ISD.SUB, loc, ptrVT, stackPtr2, trailingBytes);
			load = mDAG.GetLoadVP(type, loc, storeV2, stackPtr2, mask, evl2, loadMMO);
		}
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(type);
		lo = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, loVT, load, mDAG.GetVectorIdxConstant(0, loc));
		hi = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, hiVT, load, mDAG.GetVectorIdxConstant((uint64)loVT.Count, loc));
	}

	void SplitVecResPARTIALREDUCEMLA(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let acc = n[0];
		let input1 = n[1];
		let input2 = n[2];
		SDValue accLo = default;
		SDValue accHi = default;
		GetSplitVector(acc, ref accLo, ref accHi);
		int32 opcode = n.mOpcode;
		// If the input types don't need splitting, just accumulate into the
		// low part of the accumulator.
		if (GetTypeAction(input1.Type) != .SplitVector)
		{
			lo = mDAG.GetNode(opcode, loc, accLo.Type, accLo, input1, input2);
			hi = accHi;
			return;
		}
		SDValue input1Lo = default;
		SDValue input1Hi = default;
		SDValue input2Lo = default;
		SDValue input2Hi = default;
		GetSplitVector(input1, ref input1Lo, ref input1Hi);
		GetSplitVector(input2, ref input2Lo, ref input2Hi);
		let resultVT = accLo.Type;
		lo = mDAG.GetNode(opcode, loc, resultVT, accLo, input1Lo, input2Lo);
		hi = mDAG.GetNode(opcode, loc, resultVT, accHi, input1Hi, input2Hi);
	}

	void SplitVecResGETACTIVELANEMASK(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let op0 = n[0];
		let op1 = n[1];
		let opVT = op0.Type;
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, loc, loVT, op0, op1);
		let loElts = mDAG.GetElementCount(loc, opVT, loVT.Count, loVT.IsScalableVector);
		let hiStartVal = mDAG.GetNode(ISD.UADDSAT, loc, opVT, op0, loElts);
		hi = mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, loc, hiVT, hiStartVal, op1);
	}

	void SplitVecResVECTORDEINTERLEAVE(SDNode n)
	{
		let factor = n.NumOperands;
		let ops = scope List<SDValue>()..Resize(factor * 2);
		for (int i = 0; i != factor; i++)
		{
			SDValue opLo = default;
			SDValue opHi = default;
			GetSplitVector(n[i], ref opLo, ref opHi);
			ops[i * 2] = opLo;
			ops[(i * 2) + 1] = opHi;
		}
		let vts = scope List<EVT>()..Resize(factor, ops[0].Type);
		SDLoc loc = n;
		let resLo = mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, vts, Span<SDValue>(ops.Ptr, factor));
		let resHi = mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, vts, Span<SDValue>(ops.Ptr + factor, factor));
		for (int i = 0; i != factor; i++)
			SetSplitVector(SDValue(n, i), resLo.GetValue(i), resHi.GetValue(i));
	}

	void SplitVecResVECTORINTERLEAVE(SDNode n)
	{
		let factor = n.NumOperands;
		let ops = scope List<SDValue>()..Resize(factor * 2);
		for (int i = 0; i != factor; i++)
		{
			SDValue opLo = default;
			SDValue opHi = default;
			GetSplitVector(n[i], ref opLo, ref opHi);
			ops[i] = opLo;
			ops[i + factor] = opHi;
		}
		let vts = scope List<EVT>()..Resize(factor, ops[0].Type);
		SDLoc loc = n;
		SDValue[?] res = .(mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, vts, Span<SDValue>(ops.Ptr, factor)), mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, vts, Span<SDValue>(ops.Ptr + factor, factor)));
		for (int i = 0; i != factor; i++)
		{
			int idxLo = 2 * i;
			int idxHi = (2 * i) + 1;
			SetSplitVector(SDValue(n, i), res[idxLo / factor].GetValue(idxLo % factor), res[idxHi / factor].GetValue(idxHi % factor));
		}
	}

	///  Operand Vector Splitting
	/// This method is called when the specified operand of the specified node is
	/// found to need vector splitting. At this point, all of the result types of
	/// the node are known to be legal, but other operands of the node may need
	/// legalization as well as the specified one.
	bool SplitVectorOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		// See if the target wants to custom split this node.
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		switch (n.mOpcode)
		{
		case ISD.VP_SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.SETCC:
			res = SplitVecOpVSETCC(n);
		case ISD.BITCAST:
			res = SplitVecOpBITCAST(n);
		case ISD.EXTRACT_SUBVECTOR:
			res = SplitVecOpEXTRACTSUBVECTOR(n);
		case ISD.INSERT_SUBVECTOR:
			res = SplitVecOpINSERTSUBVECTOR(n, opNo);
		case ISD.EXTRACT_VECTOR_ELT:
			res = SplitVecOpEXTRACTVECTORELT(n);
		case ISD.CONCAT_VECTORS:
			res = SplitVecOpCONCATVECTORS(n);
		case ISD.VP_TRUNCATE, ISD.TRUNCATE:
			res = SplitVecOpTruncateHelper(n);
		case ISD.STRICT_FP_ROUND, ISD.VP_FP_ROUND, ISD.FP_ROUND:
			res = SplitVecOpFPROUND(n);
		case ISD.FCOPYSIGN:
			res = SplitVecOpFPOpDifferentTypes(n);
		case ISD.STORE:
			res = SplitVecOpSTORE((StoreSDNode)n, opNo);
		case ISD.VP_STORE:
			res = SplitVecOpVPSTORE((VPLoadStoreSDNode)n, opNo);
		case ISD.EXPERIMENTAL_VP_STRIDED_STORE:
			res = SplitVecOpVPSTRIDEDSTORE((VPLoadStoreSDNode)n, opNo);
		case ISD.MSTORE:
			res = SplitVecOpMSTORE((MaskedStoreSDNode)n, opNo);
		case ISD.MSCATTER, ISD.VP_SCATTER:
			res = SplitVecOpScatter((MemSDNode)n, opNo);
		case ISD.MGATHER, ISD.VP_GATHER:
			res = SplitVecOpGather((MemSDNode)n, opNo);
		case ISD.VSELECT:
			res = SplitVecOpVSELECT(n, opNo);
		case ISD.VECTOR_COMPRESS:
			res = SplitVecOpVECTORCOMPRESS(n, opNo);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.VP_SINT_TO_FP, ISD.VP_UINT_TO_FP:
			if (n.GetType(0).BitsLT((n[n.IsStrictFPOpcode ? 1 : 0]).Type))
				res = SplitVecOpTruncateHelper(n);
			else
				res = SplitVecOpUnaryOp(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = SplitVecOpFPTOXINTSAT(n);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.VP_FP_TO_SINT, ISD.VP_FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_EXTEND,
			ISD.FP_EXTEND, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.FTRUNC, ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			res = SplitVecOpUnaryOp(n);
		case ISD.FLDEXP:
			res = SplitVecOpFPOpDifferentTypes(n);
		case ISD.SCMP, ISD.UCMP:
			res = SplitVecOpCMP(n);
		case ISD.FAKE_USE:
			res = SplitVecOpFAKEUSE(n);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			res = SplitVecOpExtVecInRegOp(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			res = SplitVecOpVECREDUCE(n, opNo);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			res = SplitVecOpVECREDUCESEQ(n);
		case ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_SEQ_FMUL, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND,
			ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX,
			ISD.VP_REDUCE_FMIN, ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM:
			res = SplitVecOpVPREDUCE(n, opNo);
		case ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF:
			res = SplitVecOpVPCttzElements(n);
		case ISD.EXPERIMENTAL_VECTOR_HISTOGRAM:
			res = SplitVecOpVECTORHISTOGRAM(n);
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			res = SplitVecOpPARTIALREDUCEMLA(n);
		default:
			Runtime.FatalError("Do not know how to split this operator's operand!");
		}
		// If the result is null, the sub-method took care of registering results etc.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this.
		if (res.mNode == n)
			return true;
		if (n.IsStrictFPOpcode)
		{
		}
		else
		{
		}
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	SDValue SplitVecOpVSELECT(SDNode n, int opNo)
	{
		// The only possibility for an illegal operand is the mask, since result type
		// legalization would have handled this node already otherwise.
		let mask = n[0];
		let src0 = n[1];
		let src1 = n[2];
		let src0VT = src0.Type;
		SDLoc loc = n;
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(n[0], ref lo, ref hi);
		EVT loOpVT = default;
		EVT hiOpVT = default;
		(loOpVT, hiOpVT) = mDAG.GetSplitDestVTs(src0VT);
		SDValue loOp0 = default;
		SDValue hiOp0 = default;
		SDValue loOp1 = default;
		SDValue hiOp1 = default;
		SDValue loMask = default;
		SDValue hiMask = default;
		(loOp0, hiOp0) = mDAG.SplitVector(src0, loc);
		(loOp1, hiOp1) = mDAG.SplitVector(src1, loc);
		(loMask, hiMask) = mDAG.SplitVector(mask, loc);
		let loSelect = mDAG.GetNode(ISD.VSELECT, loc, loOpVT, loMask, loOp0, loOp1);
		let hiSelect = mDAG.GetNode(ISD.VSELECT, loc, hiOpVT, hiMask, hiOp0, hiOp1);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, src0VT, loSelect, hiSelect);
	}

	SDValue SplitVecOpVECTORCOMPRESS(SDNode n, int opNo)
	{
		// The only possibility for an illegal operand is the mask, since result type
		// legalization would have handled this node already otherwise.
		// To split the mask, we need to split the result type too, so we can just
		// reuse that logic here.
		SDValue lo = default;
		SDValue hi = default;
		SplitVecResVECTORCOMPRESS(n, ref lo, ref hi);
		let vecVT = n.GetType(0);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, n, vecVT, lo, hi);
	}

	SDValue SplitVecOpVECREDUCE(SDNode n, int opNo)
	{
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		let vecOp = n[opNo];
		let vecVT = vecOp.Type;
		GetSplitVector(vecOp, ref lo, ref hi);
		EVT loOpVT = default;
		EVT hiOpVT = default;
		(loOpVT, hiOpVT) = mDAG.GetSplitDestVTs(vecVT);
		// Use the appropriate scalar instruction on the split subvectors before
		// reducing the now partially reduced smaller vector.
		int32 combineOpc = SDPattern.GetVecReduceBaseOpcode(n.mOpcode);
		let partial = mDAG.GetNode(combineOpc, loc, loOpVT, lo, hi, n.mFlags);
		return mDAG.GetNode(n.mOpcode, loc, resVT, partial, n.mFlags);
	}

	SDValue SplitVecOpVECREDUCESEQ(SDNode n)
	{
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		let accOp = n[0];
		let vecOp = n[1];
		let flags = n.mFlags;
		let vecVT = vecOp.Type;
		GetSplitVector(vecOp, ref lo, ref hi);
		EVT loOpVT = default;
		EVT hiOpVT = default;
		(loOpVT, hiOpVT) = mDAG.GetSplitDestVTs(vecVT);
		// Reduce low half.
		let partial = mDAG.GetNode(n.mOpcode, loc, resVT, accOp, lo, flags);
		// Reduce high half, using low half result as initial value.
		return mDAG.GetNode(n.mOpcode, loc, resVT, partial, hi, flags);
	}

	SDValue SplitVecOpVPREDUCE(SDNode n, int opNo)
	{
		int32 opc = n.mOpcode;
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		let vecOp = n[opNo];
		let vecVT = vecOp.Type;
		GetSplitVector(vecOp, ref lo, ref hi);
		SDValue maskLo = default;
		SDValue maskHi = default;
		(maskLo, maskHi) = SplitMask(n[2]);
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(n[3], vecVT, loc);
		let flags = n.mFlags;
		let resLo = mDAG.GetNode(opc, loc, resVT, SDValue[?](n[0], lo, maskLo, evlLo), flags);
		return mDAG.GetNode(opc, loc, resVT, SDValue[?](resLo, hi, maskHi, evlHi), flags);
	}

	SDValue SplitVecOpUnaryOp(SDNode n)
	{
		// The result has a legal vector type, but the input needs splitting.
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		GetSplitVector(n[n.IsStrictFPOpcode ? 1 : 0], ref lo, ref hi);
		let inVT = lo.Type;
		let outVT = EVT.Vector(resVT.Scalar, inVT.Count, inVT.IsScalableVector);
		if (n.IsStrictFPOpcode)
		{
			lo = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(outVT, MVT.Other), SDValue[?](n[0], lo));
			hi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(outVT, MVT.Other), SDValue[?](n[0], hi));
			// Build a factor node to remember that this operation is independent
			// of the other one.
			let ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
			// Legalize the chain result - switch anything that used the old chain to
			// use the new one.
			ReplaceValueWith(SDValue(n, 1), ch);
		}
		else if (n.NumOperands == 3)
		{
			SDValue maskLo = default;
			SDValue maskHi = default;
			SDValue evlLo = default;
			SDValue evlHi = default;
			(maskLo, maskHi) = SplitMask(n[1]);
			(evlLo, evlHi) = mDAG.SplitEVL(n[2], n.GetType(0), loc);
			lo = mDAG.GetNode(n.mOpcode, loc, outVT, lo, maskLo, evlLo);
			hi = mDAG.GetNode(n.mOpcode, loc, outVT, hi, maskHi, evlHi);
		}
		else
		{
			lo = mDAG.GetNode(n.mOpcode, loc, outVT, lo);
			hi = mDAG.GetNode(n.mOpcode, loc, outVT, hi);
		}
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
	}

	/// Split a FAKE_USE use of a vector into FAKE_USEs of hi and lo part.
	SDValue SplitVecOpFAKEUSE(SDNode n)
	{
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(n[1], ref lo, ref hi);
		let chain = mDAG.GetNode(ISD.FAKE_USE, SDLoc(), MVT.Other, n[0], lo);
		return mDAG.GetNode(ISD.FAKE_USE, SDLoc(), MVT.Other, chain, hi);
	}

	SDValue SplitVecOpBITCAST(SDNode n)
	{
		// For example, i64 = BITCAST v4i16 on alpha.  Typically the vector will
		// end up being split all the way down to individual components.  Convert the
		// split pieces into integers and reassemble.
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(n[0], ref lo, ref hi);
		SDLoc loc = n;
		if (resVT.IsScalableVector)
		{
			let (loVT, hiVT) = mDAG.GetSplitDestVTs(resVT);
			lo = mDAG.GetNode(ISD.BITCAST, loc, loVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, hiVT, hi);
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
		}
		lo = BitConvertToInteger(lo);
		hi = BitConvertToInteger(hi);
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(lo, hi);
		return mDAG.GetNode(ISD.BITCAST, loc, resVT, JoinIntegers(lo, hi));
	}

	SDValue SplitVecOpINSERTSUBVECTOR(SDNode n, int opNo)
	{
		// We know that the result type is legal.
		let resVT = n.GetType(0);
		let vec = n[0];
		let subVec = n[1];
		let idx = n[2];
		SDLoc loc = n;
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(subVec, ref lo, ref hi);
		let idxVal = idx.mNode.AsZExtValue;
		uint64 loElts = (uint64)lo.Type.Count;
		let firstInsertion = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, vec, lo, idx);
		let secondInsertion = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, firstInsertion, hi, mDAG.GetVectorIdxConstant(idxVal + loElts, loc));
		return secondInsertion;
	}

	SDValue SplitVecOpEXTRACTSUBVECTOR(SDNode n)
	{
		// We know that the extracted result type is legal.
		let subVT = n.GetType(0);
		let idx = n[1];
		SDLoc loc = n;
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(n[0], ref lo, ref hi);
		let loElts = lo.Type.Count;
		// Note: For scalable vectors, the index is scaled by vscale.
		let idxVal = (int)idx.mNode.AsZExtValue;
		uint64 idxValMin = (uint64)idxVal;
		let srcVT = n[0].Type;
		let numResultElts = subVT.Count;
		// If the extracted elements are all in the low half, do a simple extract.
		if ((idxVal + numResultElts <= loElts))
			return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, lo, idx);
		let loEltsMin = loElts;
		if ((idxValMin < (uint64)loEltsMin) && subVT.IsFixedLengthVector && srcVT.IsFixedLengthVector)
		{
			// Extracted subvector crosses vector split, so we need to blend the two
			// halves.
			// TODO: May be able to emit partial extract_subvector.
			let elts = scope List<SDValue>();
			elts.Reserve(numResultElts);
			// This is not valid for scalable vectors. If SubVT is scalable, this is the
			// same as unrolling a scalable dimension (invalid). If ScrVT is scalable,
			// `Lo[LoEltsMin]` may not be the last element of `Lo`.
			mDAG.ExtractVectorElements(lo, elts, (int)idxValMin, (int)((uint64)loEltsMin - idxValMin));
			mDAG.ExtractVectorElements(hi, elts, 0, subVT.Count - elts.Count);
			return mDAG.GetBuildVector(subVT, loc, elts);
		}
		if (subVT.IsScalableVector == srcVT.IsScalableVector)
		{
			let extractIdx = idxVal - loElts;
			if (extractIdx % numResultElts == 0)
				return mDAG.GetExtractSubvector(loc, subVT, hi, extractIdx);
			let hiVT = hi.Type;
			// We cannot create an extract_subvector that isn't a multiple of the
			// result size, which may go out of bounds for the last elements. Shuffle
			// the desired elements down to 0 and do a simple 0 extract.
			let mask = scope List<int32>()..Resize(hiVT.Count, -1);
			for (int i = 0; i != numResultElts; i++)
				mask[i] = (int32)(extractIdx + i);
			let shuffle = mDAG.GetVectorShuffle(hiVT, loc, hi, mDAG.GetPoison(hiVT), mask);
			return mDAG.GetExtractSubvector(loc, subVT, shuffle, 0);
		}
		// After this point the DAG node only permits extracting fixed-width
		// subvectors from scalable vectors.
		// If the element type is i1 and we're not promoting the result, then we may
		// end up loading the wrong data since the bits are packed tightly into
		// bytes. For example, if we extract a v4i1 (legal) from a nxv4i1 (legal)
		// type at index 4, then we will load a byte starting at index 0.
		if (subVT.Scalar == MVT.i1)
			Runtime.FatalError("Don't know how to extract fixed-width predicate subvector from a scalable predicate vector");
		// Spill the vector to the stack. We should use the alignment for
		// the smallest part.
		let vec = n[0];
		let vecVT = vec.Type;
		let smallestAlign = mDAG.GetReducedAlign(vecVT, false);
		var stackPtr = mDAG.CreateStackTemporary(vecVT.StoreSize, smallestAlign);
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		let store = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, ptrInfo, smallestAlign);
		// Extract the subvector by loading the correct part.
		stackPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, vecVT, subVT, idx);
		return mDAG.GetLoad(subVT, loc, store, stackPtr, MachinePointerInfo.UnknownStack(mDAG.mMF));
	}

	SDValue SplitVecOpEXTRACTVECTORELT(SDNode n)
	{
		var vec = n[0];
		var idx = n[1];
		var vecVT = vec.Type;
		if (let index = idx.mNode as ConstantSDNode)
		{
			let idxVal = index.ZExtValue;
			SDValue lo = default;
			SDValue hi = default;
			GetSplitVector(vec, ref lo, ref hi);
			uint64 loElts = (uint64)lo.Type.Count;
			if (idxVal < loElts)
				return SDValue(mDAG.UpdateNodeOperands(n, lo, idx), 0);
			else if (!vec.Type.IsScalableVector)
				return SDValue(mDAG.UpdateNodeOperands(n, hi, mDAG.GetConstant(idxVal - loElts, n, idx.Type)), 0);
		}
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(0), true))
			return default;
		// Make the vector elements byte-addressable if they aren't already.
		SDLoc loc = n;
		var eltVT = vecVT.Scalar;
		if (!eltVT.IsByteSized)
		{
			eltVT = eltVT.ChangeTypeToInteger().RoundInteger;
			vecVT = vecVT.ChangeElementType(eltVT);
			vec = mDAG.GetNode(ISD.ANY_EXTEND, loc, vecVT, vec);
			let newExtract = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, vec, idx);
			return mDAG.GetAnyExtOrTrunc(newExtract, loc, n.GetType(0));
		}
		// Store the vector to the stack.
		// In cases where the vector is illegal it will be broken down into parts
		// and stored in parts - we should use the alignment for the smallest part.
		let smallestAlign = mDAG.GetReducedAlign(vecVT, false);
		var stackPtr = mDAG.CreateStackTemporary(vecVT.StoreSize, smallestAlign);
		let mf = mDAG.mMF;
		let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
		let store = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, ptrInfo, smallestAlign);
		// Load back the required element.
		stackPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, vecVT, idx);
		// EXTRACT_VECTOR_ELT can extend the element type to the width of the return
		// type, leaving the high bits undefined. But it can't truncate.
		return mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, n.GetType(0), store, stackPtr, MachinePointerInfo.UnknownStack(mDAG.mMF), eltVT,
			MathExtras.CommonAlignment(smallestAlign, (uint64)(eltVT.Bits / 8)));
	}

	SDValue SplitVecOpExtVecInRegOp(SDNode n)
	{
		SDValue lo = default;
		SDValue hi = default;
		// *_EXTEND_VECTOR_INREG only reference the lower half of the input, so
		// splitting the result has the same effect as splitting the input operand.
		SplitVecResExtVecInRegOp(n, ref lo, ref hi);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, n, n.GetType(0), lo, hi);
	}

	SDValue SplitVecOpGather(MemSDNode n, int opNo)
	{
		SDValue lo = default;
		SDValue hi = default;
		SplitVecResGather(n, ref lo, ref hi);
		let res = mDAG.GetNode(ISD.CONCAT_VECTORS, n, n.GetType(0), lo, hi);
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	SDValue SplitVecOpVPSTORE(VPLoadStoreSDNode n, int opNo)
	{
		let ch = n.Chain;
		var ptr = n.BasePtr;
		let offset = n.Offset;
		let mask = n.Mask;
		let evl = n.VectorLength;
		let data = n.Val;
		var alignment = n.BaseAlign;
		SDLoc loc = n;
		SDValue dataLo = default;
		SDValue dataHi = default;
		if (GetTypeAction(data.Type) == .SplitVector)
			GetSplitVector(data, ref dataLo, ref dataHi);
		else
			(dataLo, dataHi) = mDAG.SplitVector(data, loc);
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if ((opNo == 1) && (mask.Opcode == ISD.SETCC))
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref maskLo, ref maskHi);
			else
				(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		}
		let memoryVT = n.mMemoryVT;
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(memoryVT, dataLo.Type, out hiIsEmpty);
		// Split EVL
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(evl, data.Type, loc);
		SDValue lo = default;
		SDValue hi = default;
		var mmo = mDAG.mMF.CreateMemOperand(n.PointerInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		lo = mDAG.GetStoreVP(ch, loc, dataLo, ptr, offset, maskLo, evlLo, loMemVT, mmo, n.AddressingMode, n.IsTruncatingStore, n.IsCompressingStore);
		// If the hi vp_store has zero storage size, only the lo vp_store is needed.
		if (hiIsEmpty)
			return lo;
		ptr = mTLI.IncrementMemoryAddress(ptr, maskLo, loc, loMemVT, mDAG, n.IsCompressingStore);
		MachinePointerInfo mpi = default;
		if (loMemVT.IsScalableVector)
		{
			alignment = MathExtras.CommonAlignment(alignment, (uint64)(loMemVT.Bits / 8));
			mpi = .Unknown(n.PointerInfo.mAddressSpace);
		}
		else
			mpi = n.PointerInfo.WithOffset(loMemVT.StoreSize);
		mmo = mDAG.mMF.CreateMemOperand(mpi, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		hi = mDAG.GetStoreVP(ch, loc, dataHi, ptr, offset, maskHi, evlHi, hiMemVT, mmo, n.AddressingMode, n.IsTruncatingStore, n.IsCompressingStore);
		// Build a factor node to remember that this store is independent of the
		// other one.
		return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
	}

	SDValue SplitVecOpVPSTRIDEDSTORE(VPLoadStoreSDNode n, int opNo)
	{
		SDLoc loc = n;
		let data = n.Val;
		SDValue loData = default;
		SDValue hiData = default;
		if (GetTypeAction(data.Type) == .SplitVector)
			GetSplitVector(data, ref loData, ref hiData);
		else
			(loData, hiData) = mDAG.SplitVector(data, loc);
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(n.mMemoryVT, loData.Type, out hiIsEmpty);
		let mask = n.Mask;
		SDValue loMask = default;
		SDValue hiMask = default;
		if ((opNo == 1) && (mask.Opcode == ISD.SETCC))
			SplitVecResSETCC(mask.mNode, ref loMask, ref hiMask);
		else if (GetTypeAction(mask.Type) == .SplitVector)
			GetSplitVector(mask, ref loMask, ref hiMask);
		else
			(loMask, hiMask) = mDAG.SplitVector(mask, loc);
		SDValue loEVL = default;
		SDValue hiEVL = default;
		(loEVL, hiEVL) = mDAG.SplitEVL(n.VectorLength, data.Type, loc);
		// Generate the low vp_strided_store
		let lo = mDAG.GetStridedStoreVP(n.Chain, loc, loData, n.BasePtr, n.Offset, n.Stride, loMask, loEVL, loMemVT, n.mMMO, n.AddressingMode,
			n.IsTruncatingStore, n.IsCompressingStore);
		// If the high vp_strided_store has zero storage size, only the low
		// vp_strided_store is needed.
		if (hiIsEmpty)
			return lo;
		// Generate the high vp_strided_store.
		// To calculate the high base address, we need to sum to the low base
		// address stride number of bytes for each element already stored by low,
		// that is: Ptr = Ptr + (LoEVL * Stride)
		let ptrVT = n.BasePtr.Type;
		let increment = mDAG.GetNode(ISD.MUL, loc, ptrVT, loEVL, mDAG.GetSExtOrTrunc(n.Stride, loc, ptrVT));
		let ptr = mDAG.GetNode(ISD.ADD, loc, ptrVT, n.BasePtr, increment);
		var alignment = n.BaseAlign;
		if (loMemVT.IsScalableVector)
			alignment = MathExtras.CommonAlignment(alignment, (uint64)(loMemVT.Bits / 8));
		let mmo = mDAG.mMF.CreateMemOperand(MachinePointerInfo.Unknown(n.PointerInfo.mAddressSpace), MachineMemOperand.Flags.Store,
			MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		let hi = mDAG.GetStridedStoreVP(n.Chain, loc, hiData, ptr, n.Offset, n.Stride, hiMask, hiEVL, hiMemVT, mmo, n.AddressingMode,
			n.IsTruncatingStore, n.IsCompressingStore);
		// Build a factor node to remember that this store is independent of the
		// other one.
		return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
	}

	SDValue SplitVecOpMSTORE(MaskedStoreSDNode n, int opNo)
	{
		let ch = n.Chain;
		var ptr = n.BasePtr;
		let offset = n.Offset;
		let mask = n.Mask;
		let data = n.Val;
		var alignment = n.BaseAlign;
		SDLoc loc = n;
		SDValue dataLo = default;
		SDValue dataHi = default;
		if (GetTypeAction(data.Type) == .SplitVector)
			GetSplitVector(data, ref dataLo, ref dataHi);
		else
			(dataLo, dataHi) = mDAG.SplitVector(data, loc);
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if ((opNo == 1) && (mask.Opcode == ISD.SETCC))
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
		{
			if (GetTypeAction(mask.Type) == .SplitVector)
				GetSplitVector(mask, ref maskLo, ref maskHi);
			else
				(maskLo, maskHi) = mDAG.SplitVector(mask, loc);
		}
		let memoryVT = n.mMemoryVT;
		EVT loMemVT = default;
		EVT hiMemVT = default;
		var hiIsEmpty = false;
		(loMemVT, hiMemVT) = mDAG.GetDependentSplitDestVTs(memoryVT, dataLo.Type, out hiIsEmpty);
		SDValue lo = default;
		SDValue hi = default;
		SDValue res = default;
		var mmo = mDAG.mMF.CreateMemOperand(n.PointerInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		lo = mDAG.GetMaskedStore(ch, loc, dataLo, ptr, offset, maskLo, loMemVT, mmo, n.AddressingMode, n.IsTruncatingStore, n.IsCompressingStore);
		if (hiIsEmpty)
		{
			// The hi masked store has zero storage size.
			// Only the lo masked store is needed.
			res = lo;
		}
		else
		{
			ptr = mTLI.IncrementMemoryAddress(ptr, maskLo, loc, loMemVT, mDAG, n.IsCompressingStore);
			MachinePointerInfo mpi = default;
			if (loMemVT.IsScalableVector)
			{
				alignment = MathExtras.CommonAlignment(alignment, (uint64)(loMemVT.Bits / 8));
				mpi = .Unknown(n.PointerInfo.mAddressSpace);
			}
			else
				mpi = n.PointerInfo.WithOffset(loMemVT.StoreSize);
			mmo = mDAG.mMF.CreateMemOperand(mpi, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
			hi = mDAG.GetMaskedStore(ch, loc, dataHi, ptr, offset, maskHi, hiMemVT, mmo, n.AddressingMode, n.IsTruncatingStore, n.IsCompressingStore);
			// Build a factor node to remember that this store is independent of the
			// other one.
			res = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
		}
		return res;
	}

	SDValue SplitVecOpScatter(MemSDNode n, int opNo)
	{
		let ch = n.Chain;
		let ptr = n.BasePtr;
		let memoryVT = n.mMemoryVT;
		let alignment = n.BaseAlign;
		SDLoc loc = n;
		SDValue mask, index, scale, data;
		if (let msc = n as MaskedScatterSDNode)
			(mask, index, scale, data) = (msc.Mask, msc.Index, msc.Scale, msc.Val);
		else
		{
			let vpsc = (VPGatherScatterSDNode)n;
			(mask, index, scale, data) = (vpsc.Mask, vpsc.Index, vpsc.Scale, vpsc.Val);
		}
		// Split all operands
		EVT loMemVT = default;
		EVT hiMemVT = default;
		(loMemVT, hiMemVT) = mDAG.GetSplitDestVTs(memoryVT);
		SDValue dataLo = default;
		SDValue dataHi = default;
		if (GetTypeAction(data.Type) == .SplitVector)
			GetSplitVector(data, ref dataLo, ref dataHi);
		else
			(dataLo, dataHi) = mDAG.SplitVector(data, loc);
		// Split Mask operand
		SDValue maskLo = default;
		SDValue maskHi = default;
		if ((opNo == 1) && (mask.Opcode == ISD.SETCC))
			SplitVecResSETCC(mask.mNode, ref maskLo, ref maskHi);
		else
			(maskLo, maskHi) = SplitMask(mask, loc);
		SDValue indexHi = default;
		SDValue indexLo = default;
		if (GetTypeAction(index.Type) == .SplitVector)
			GetSplitVector(index, ref indexLo, ref indexHi);
		else
			(indexLo, indexHi) = mDAG.SplitVector(index, loc);
		SDValue lo = default;
		let mmoFlags = n.mMMO.mFlags;
		let mmo = mDAG.mMF.CreateMemOperand(n.PointerInfo, mmoFlags, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment, n.AAInfo, n.Ranges);
		if (let msc = n as MaskedScatterSDNode)
		{
			SDValue[?] opsLo = .(ch, dataLo, maskLo, ptr, indexLo, scale);
			lo = mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), loMemVT, loc, opsLo, mmo, msc.IndexType, msc.IsTruncatingStore);
			// The order of the Scatter operation after split is well defined. The "Hi"
			// part comes after the "Lo". So these two operations should be chained one
			// after another.
			SDValue[?] opsHi = .(lo, dataHi, maskHi, ptr, indexHi, scale);
			return mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), hiMemVT, loc, opsHi, mmo, msc.IndexType, msc.IsTruncatingStore);
		}
		let vpsc = (VPGatherScatterSDNode)n;
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(vpsc.VectorLength, data.Type, loc);
		SDValue[?] opsLo = .(ch, dataLo, ptr, indexLo, scale, maskLo, evlLo);
		lo = mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), loMemVT, loc, opsLo, mmo, vpsc.IndexType);
		// The order of the Scatter operation after split is well defined. The "Hi"
		// part comes after the "Lo". So these two operations should be chained one
		// after another.
		SDValue[?] opsHi = .(lo, dataHi, ptr, indexHi, scale, maskHi, evlHi);
		return mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), hiMemVT, loc, opsHi, mmo, vpsc.IndexType);
	}

	SDValue SplitVecOpSTORE(StoreSDNode n, int opNo)
	{
		SDLoc loc = n;
		let isTruncating = n.IsTruncatingStore;
		let ch = n.Chain;
		var ptr = n.BasePtr;
		let memoryVT = n.mMemoryVT;
		let alignment = n.BaseAlign;
		let mmoFlags = n.mMMO.mFlags;
		let aaInfo = n.AAInfo;
		SDValue lo = default;
		SDValue hi = default;
		GetSplitVector(n[1], ref lo, ref hi);
		EVT loMemVT = default;
		EVT hiMemVT = default;
		(loMemVT, hiMemVT) = mDAG.GetSplitDestVTs(memoryVT);
		// Scalarize if the split halves are not byte-sized.
		if (!loMemVT.IsByteSized || !hiMemVT.IsByteSized)
			return mTLI.ScalarizeVectorStore(n, mDAG);
		if (isTruncating)
			lo = mDAG.GetTruncStore(ch, loc, lo, ptr, n.PointerInfo, loMemVT, alignment, mmoFlags, aaInfo);
		else
			lo = mDAG.GetStore(ch, loc, lo, ptr, n.PointerInfo, alignment, mmoFlags, aaInfo);
		MachinePointerInfo mpi = default;
		IncrementPointer(n, loMemVT, ref mpi, ref ptr);
		if (isTruncating)
			hi = mDAG.GetTruncStore(ch, loc, hi, ptr, mpi, hiMemVT, alignment, mmoFlags, aaInfo);
		else
			hi = mDAG.GetStore(ch, loc, hi, ptr, mpi, alignment, mmoFlags, aaInfo);
		return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
	}

	SDValue SplitVecOpCONCATVECTORS(SDNode n)
	{
		SDLoc loc = n;
		// The input operands all must have the same type, and we know the result
		// type is valid.  Convert this to a buildvector which extracts all the
		// input elements.
		// TODO: If the input elements are power-two vectors, we could convert this to
		// a new CONCAT_VECTORS node with elements that are half-wide.
		let elts = scope List<SDValue>();
		let eltVT = n.GetType(0).Scalar;
		for (let op in n.Operands)
		{
			let e = op.Type.Count;
			for (int i = 0; i != e; i++)
				elts.Add(mDAG.GetExtractVectorElt(loc, eltVT, op, i));
		}
		return mDAG.GetBuildVector(n.GetType(0), loc, elts);
	}

	SDValue SplitVecOpTruncateHelper(SDNode n)
	{
		// The result type is legal, but the input type is illegal.  If splitting
		// ends up with the result type of each half still being legal, just
		// do that.  If, however, that would result in an illegal result type,
		// we can try to get more clever with power-two vectors. Specifically,
		// split the input type, but also widen the result element size, then
		// concatenate the halves and truncate again.  For example, consider a target
		// where v8i8 is legal and v8i32 is not (ARM, which doesn't have 256-bit
		// vectors). To perform a "%res = v8i8 trunc v8i32 %in" we do:
		//   %inlo = v4i32 extract_subvector %in, 0
		//   %inhi = v4i32 extract_subvector %in, 4
		//   %lo16 = v4i16 trunc v4i32 %inlo
		//   %hi16 = v4i16 trunc v4i32 %inhi
		//   %in16 = v8i16 concat_vectors v4i16 %lo16, v4i16 %hi16
		//   %res = v8i8 trunc v8i16 %in16
		// Without this transform, the original truncate would end up being
		// scalarized, which is pretty much always a last resort.
		int opNo = n.IsStrictFPOpcode ? 1 : 0;
		let inVec = n[opNo];
		let inVT = inVec.mNode.GetType(0);
		let outVT = n.GetType(0);
		let numElements = outVT.Count;
		let isFloat = outVT.IsFloatingPoint;
		int inElementSize = inVT.ScalarBits;
		int outElementSize = outVT.ScalarBits;
		// Determine the split output VT. If its legal we can just split dirctly.
		EVT loOutVT = default;
		EVT hiOutVT = default;
		(loOutVT, hiOutVT) = mDAG.GetSplitDestVTs(outVT);
		// If the input elements are only 1/2 the width of the result elements,
		// just use the normal splitting. Our trick only work if there's room
		// to split more than once.
		if (IsTypeLegal(loOutVT) || (inElementSize <= (outElementSize * 2)))
			return SplitVecOpUnaryOp(n);
		SDLoc loc = n;
		// Don't touch if this will be scalarized.
		var finalVT = inVT;
		while (GetTypeAction(finalVT) == .SplitVector)
			finalVT = finalVT.HalfCount;
		if (GetTypeAction(finalVT) == .ScalarizeVector)
			return SplitVecOpUnaryOp(n);
		// Get the split input vector.
		SDValue inLoVec = default;
		SDValue inHiVec = default;
		GetSplitVector(inVec, ref inLoVec, ref inHiVec);
		// Truncate them to 1/2 the element size.
		// This assumes the number of elements is a power of two; any vector that
		// isn't should be widened, not split.
		let halfElementVT = isFloat ? EVT.FloatingPoint(inElementSize / 2) : EVT.Integer(inElementSize / 2);
		let halfVT = EVT.Vector(halfElementVT, (numElements / 2), outVT.IsScalableVector);
		SDValue halfLo = default;
		SDValue halfHi = default;
		SDValue chain = default;
		if (n.IsStrictFPOpcode)
		{
			halfLo = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(halfVT, MVT.Other), SDValue[?](n[0], inLoVec));
			halfHi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(halfVT, MVT.Other), SDValue[?](n[0], inHiVec));
			// Legalize the chain result - switch anything that used the old chain to
			// use the new one.
			chain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, halfLo.GetValue(1), halfHi.GetValue(1));
		}
		else
		{
			halfLo = mDAG.GetNode(n.mOpcode, loc, halfVT, inLoVec);
			halfHi = mDAG.GetNode(n.mOpcode, loc, halfVT, inHiVec);
		}
		// Concatenate them to get the full intermediate truncation result.
		let interVT = EVT.Vector(halfElementVT, numElements, outVT.IsScalableVector);
		let interVec = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, interVT, halfLo, halfHi);
		// Now finish up by truncating all the way down to the original result
		// type. This should normally be something that ends up being legal directly,
		// but in theory if a target has very wide vectors and an annoyingly
		// restricted set of legal types, this split can chain to build things up.
		if (n.IsStrictFPOpcode)
		{
			let res = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(outVT, MVT.Other), SDValue[?](chain, interVec, mDAG.GetTargetConstant(0, loc,
				mTLI.GetPointerTy(mDAG.mDataLayout))));
			// Relink the chain
			ReplaceValueWith(SDValue(n, 1), SDValue(res.mNode, 1));
			return res;
		}
		return isFloat ? mDAG.GetNode(ISD.FP_ROUND, loc, outVT, interVec, mDAG.GetTargetConstant(0, loc, mTLI.GetPointerTy(mDAG.mDataLayout))) :
			mDAG.GetNode(ISD.TRUNCATE, loc, outVT, interVec);
	}

	SDValue SplitVecOpVSETCC(SDNode n)
	{
		int32 opc = n.mOpcode;
		let isStrict = (opc == ISD.STRICT_FSETCC) || (opc == ISD.STRICT_FSETCCS);
		// The result has a legal vector type, but the input needs splitting.
		SDValue lo0 = default;
		SDValue hi0 = default;
		SDValue lo1 = default;
		SDValue hi1 = default;
		SDValue loRes = default;
		SDValue hiRes = default;
		SDLoc loc = n;
		GetSplitVector(n[isStrict ? 1 : 0], ref lo0, ref hi0);
		GetSplitVector(n[isStrict ? 2 : 1], ref lo1, ref hi1);
		let type = n.GetType(0);
		let partResVT = lo0.Type.ChangeElementType(type.Scalar);
		if (opc == ISD.SETCC)
		{
			loRes = mDAG.GetNode(ISD.SETCC, loc, partResVT, lo0, lo1, n[2]);
			hiRes = mDAG.GetNode(ISD.SETCC, loc, partResVT, hi0, hi1, n[2]);
		}
		else if (isStrict)
		{
			loRes = mDAG.GetNode(opc, loc, mDAG.GetVTList(partResVT, n.GetType(1)), n[0], lo0, lo1, n[3]);
			hiRes = mDAG.GetNode(opc, loc, mDAG.GetVTList(partResVT, n.GetType(1)), n[0], hi0, hi1, n[3]);
			let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, loRes.GetValue(1), hiRes.GetValue(1));
			ReplaceValueWith(SDValue(n, 1), newChain);
		}
		else
		{
			SDValue maskLo = default;
			SDValue maskHi = default;
			SDValue evlLo = default;
			SDValue evlHi = default;
			(maskLo, maskHi) = SplitMask(n[3]);
			(evlLo, evlHi) = mDAG.SplitEVL(n[4], n.GetType(0), loc);
			loRes = mDAG.GetNode(ISD.VP_SETCC, loc, partResVT, lo0, lo1, n[2], maskLo, evlLo);
			hiRes = mDAG.GetNode(ISD.VP_SETCC, loc, partResVT, hi0, hi1, n[2], maskHi, evlHi);
		}
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, loRes, hiRes);
	}

	SDValue SplitVecOpFPROUND(SDNode n)
	{
		// The result has a legal vector type, but the input needs splitting.
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		GetSplitVector(n[n.IsStrictFPOpcode ? 1 : 0], ref lo, ref hi);
		let inVT = lo.Type;
		let outVT = EVT.Vector(resVT.Scalar, inVT.Count, inVT.IsScalableVector);
		if (n.IsStrictFPOpcode)
		{
			lo = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(outVT, MVT.Other), SDValue[?](n[0], lo, n[2]));
			hi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(outVT, MVT.Other), SDValue[?](n[0], hi, n[2]));
			// Legalize the chain result - switch anything that used the old chain to
			// use the new one.
			let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
			ReplaceValueWith(SDValue(n, 1), newChain);
		}
		else if (n.mOpcode == ISD.VP_FP_ROUND)
		{
			SDValue maskLo = default;
			SDValue maskHi = default;
			SDValue evlLo = default;
			SDValue evlHi = default;
			(maskLo, maskHi) = SplitMask(n[1]);
			(evlLo, evlHi) = mDAG.SplitEVL(n[2], n.GetType(0), loc);
			lo = mDAG.GetNode(ISD.VP_FP_ROUND, loc, outVT, lo, maskLo, evlLo);
			hi = mDAG.GetNode(ISD.VP_FP_ROUND, loc, outVT, hi, maskHi, evlHi);
		}
		else
		{
			lo = mDAG.GetNode(ISD.FP_ROUND, loc, outVT, lo, n[1]);
			hi = mDAG.GetNode(ISD.FP_ROUND, loc, outVT, hi, n[1]);
		}
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
	}

	/// Split a vector type in an FP binary operation where the second operand has a
	/// different type from the first.
	/// The result (and the first input) has a legal vector type, but the second
	/// input needs splitting.
	SDValue SplitVecOpFPOpDifferentTypes(SDNode n)
	{
		SDLoc loc = n;
		EVT lhsLoVT = default;
		EVT lhsHiVT = default;
		(lhsLoVT, lhsHiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		if (!IsTypeLegal(lhsLoVT) || !IsTypeLegal(lhsHiVT))
			return mDAG.UnrollVectorOp(n, n.GetType(0).Count);
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		(lhsLo, lhsHi) = mDAG.SplitVector(n[0], loc, lhsLoVT, lhsHiVT);
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		(rhsLo, rhsHi) = mDAG.SplitVector(n[1], loc);
		let lo = mDAG.GetNode(n.mOpcode, loc, lhsLoVT, lhsLo, rhsLo);
		let hi = mDAG.GetNode(n.mOpcode, loc, lhsHiVT, lhsHi, rhsHi);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, n.GetType(0), lo, hi);
	}

	SDValue SplitVecOpCMP(SDNode n)
	{
		let ctxt = mDAG.mContext;
		SDLoc loc = n;
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetSplitVector(n[0], ref lhsLo, ref lhsHi);
		GetSplitVector(n[1], ref rhsLo, ref rhsHi);
		let resVT = n.GetType(0);
		let splitOpEC = lhsLo.Type.Count;
		let newResVT = EVT.Vector(resVT.Scalar, splitOpEC, lhsLo.Type.IsScalableVector);
		let lo = mDAG.GetNode(n.mOpcode, loc, newResVT, lhsLo, rhsLo);
		let hi = mDAG.GetNode(n.mOpcode, loc, newResVT, lhsHi, rhsHi);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
	}

	SDValue SplitVecOpFPTOXINTSAT(SDNode n)
	{
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		SDLoc loc = n;
		GetSplitVector(n[0], ref lo, ref hi);
		let inVT = lo.Type;
		let newResVT = EVT.Vector(resVT.Scalar, inVT.Count, inVT.IsScalableVector);
		lo = mDAG.GetNode(n.mOpcode, loc, newResVT, lo, n[1]);
		hi = mDAG.GetNode(n.mOpcode, loc, newResVT, hi, n[1]);
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, resVT, lo, hi);
	}

	SDValue SplitVecOpVPCttzElements(SDNode n)
	{
		SDLoc loc = n;
		let resVT = n.GetType(0);
		SDValue lo = default;
		SDValue hi = default;
		let vecOp = n[0];
		GetSplitVector(vecOp, ref lo, ref hi);
		let (maskLo, maskHi) = SplitMask(n[1]);
		let (evlLo, evlHi) = mDAG.SplitEVL(n[2], vecOp.Type, loc);
		let vLo = mDAG.GetZExtOrTrunc(evlLo, loc, resVT);
		// if VP_CTTZ_ELTS(Lo) != EVLLo => VP_CTTZ_ELTS(Lo).
		// else => EVLLo + (VP_CTTZ_ELTS(Hi) or VP_CTTZ_ELTS_ZERO_UNDEF(Hi)).
		let resLo = mDAG.GetNode(ISD.VP_CTTZ_ELTS, loc, resVT, lo, maskLo, evlLo);
		let resLoNotEVL = mDAG.GetSetCC(loc, GetSetCCResultType(resVT), resLo, vLo, CondCode.SETNE);
		let resHi = mDAG.GetNode(n.mOpcode, loc, resVT, hi, maskHi, evlHi);
		return mDAG.GetSelect(loc, resVT, resLoNotEVL, resLo, mDAG.GetNode(ISD.ADD, loc, resVT, vLo, resHi));
	}

	SDValue SplitVecOpVECTORHISTOGRAM(SDNode n)
	{
		let hg = (MaskedHistogramSDNode)n;
		SDLoc loc = hg;
		let inc = hg.Inc;
		let ptr = hg.BasePtr;
		let scale = hg.Scale;
		let intID = hg.IntID;
		let memVT = hg.mMemoryVT;
		let mmo = hg.mMMO;
		let indexType = hg.IndexType;
		SDValue indexLo = default;
		SDValue indexHi = default;
		SDValue maskLo = default;
		SDValue maskHi = default;
		(indexLo, indexHi) = mDAG.SplitVector(hg.Index, loc);
		(maskLo, maskHi) = mDAG.SplitVector(hg.Mask, loc);
		SDValue[?] opsLo = .(hg.Chain, inc, maskLo, ptr, indexLo, scale, intID);
		let lo = mDAG.GetMaskedHistogram(mDAG.GetVTList(MVT.Other), memVT, loc, opsLo, mmo, indexType);
		SDValue[?] opsHi = .(lo, inc, maskHi, ptr, indexHi, scale, intID);
		return mDAG.GetMaskedHistogram(mDAG.GetVTList(MVT.Other), memVT, loc, opsHi, mmo, indexType);
	}

	SDValue SplitVecOpPARTIALREDUCEMLA(SDNode n)
	{
		let acc = n[0];
		SDLoc loc = n;
		SDValue input1Lo = default;
		SDValue input1Hi = default;
		SDValue input2Lo = default;
		SDValue input2Hi = default;
		GetSplitVector(n[1], ref input1Lo, ref input1Hi);
		GetSplitVector(n[2], ref input2Lo, ref input2Hi);
		int32 opcode = n.mOpcode;
		let resultVT = acc.Type;
		let lo = mDAG.GetNode(opcode, loc, resultVT, acc, input1Lo, input2Lo);
		return mDAG.GetNode(opcode, loc, resultVT, lo, input1Hi, input2Hi);
	}

	///  Result Vector Widening
	void ReplaceOtherWidenResults(SDNode n, SDNode widenNode, int widenResNo)
	{
		let numResults = n.NumValues;
		for (int resNo < numResults)
		{
			if (resNo == widenResNo)
				continue;
			let resVT = n.GetType(resNo);
			if (GetTypeAction(resVT) == .WidenVector)
				SetWidenedVector(SDValue(n, resNo), SDValue(widenNode, resNo));
			else
			{
				SDLoc loc = n;
				let resVal = mDAG.GetExtractSubvector(loc, resVT, SDValue(widenNode, resNo), 0);
				ReplaceValueWith(SDValue(n, resNo), resVal);
			}
		}
	}

	void WidenVectorResult(SDNode n, int resNo)
	{
		// See if the target wants to custom widen this node.
		if (CustomWidenLowerNode(n, n.GetType(resNo)))
			return;
		SDValue res = default;
		bool UnrollExpandedOp()
		{
			// We're going to widen this vector op to a legal type by padding with undef
			// elements. If the wide vector op is eventually going to be expanded to
			// scalar libcalls, then unroll into scalar ops now to avoid unnecessary
			// libcalls on the undef elements.
			let type = n.GetType(0);
			let wideVecVT = mTLI.GetTypeToTransformTo(type);
			if (!mTLI.IsOperationLegalOrCustomOrPromote(n.mOpcode, wideVecVT) && mTLI.IsOperationExpandOrLibCall(n.mOpcode, type.Scalar))
			{
				res = mDAG.UnrollVectorOp(n, wideVecVT.Count);
				if (n.NumValues > 1)
					ReplaceOtherWidenResults(n, res.mNode, resNo);
				return true;
			}
			return false;
		}
		switch (n.mOpcode)
		{
		case ISD.LOOP_DEPENDENCE_RAW_MASK, ISD.LOOP_DEPENDENCE_WAR_MASK:
			res = WidenVecResLOOPDEPENDENCEMASK(n);
		case ISD.MERGE_VALUES:
			res = WidenVecResMERGEVALUES(n, resNo);
		case ISD.ADDRSPACECAST:
			res = WidenVecResADDRSPACECAST(n);
		case ISD.AssertZext:
			res = WidenVecResAssertZext(n);
		case ISD.BITCAST:
			res = WidenVecResBITCAST(n);
		case ISD.BUILD_VECTOR:
			res = WidenVecResBUILDVECTOR(n);
		case ISD.CONCAT_VECTORS:
			res = WidenVecResCONCATVECTORS(n);
		case ISD.INSERT_SUBVECTOR:
			res = WidenVecResINSERTSUBVECTOR(n);
		case ISD.EXTRACT_SUBVECTOR:
			res = WidenVecResEXTRACTSUBVECTOR(n);
		case ISD.INSERT_VECTOR_ELT:
			res = WidenVecResINSERTVECTORELT(n);
		case ISD.LOAD:
			res = WidenVecResLOAD(n);
		case ISD.STEP_VECTOR, ISD.SPLAT_VECTOR, ISD.SCALAR_TO_VECTOR:
			res = WidenVecResScalarOp(n);
		case ISD.SIGN_EXTEND_INREG:
			res = WidenVecResInregOp(n);
		case ISD.VSELECT, ISD.SELECT, ISD.VP_SELECT, ISD.VP_MERGE:
			res = WidenVecResSelect(n);
		case ISD.SELECT_CC:
			res = WidenVecResSELECTCC(n);
		case ISD.VP_SETCC, ISD.SETCC:
			res = WidenVecResSETCC(n);
		case ISD.POISON, ISD.UNDEF:
			res = WidenVecResUNDEF(n);
		case ISD.VECTOR_SHUFFLE:
			res = WidenVecResVECTORSHUFFLE((ShuffleVectorSDNode)n);
		case ISD.VP_LOAD:
			res = WidenVecResVPLOAD((VPLoadStoreSDNode)n);
		case ISD.VP_LOAD_FF:
			res = WidenVecResVPLOADFF((VPLoadFFSDNode)n);
		case ISD.EXPERIMENTAL_VP_STRIDED_LOAD:
			res = WidenVecResVPSTRIDEDLOAD((VPLoadStoreSDNode)n);
		case ISD.VECTOR_COMPRESS:
			res = WidenVecResVECTORCOMPRESS(n);
		case ISD.MLOAD:
			res = WidenVecResMLOAD((MaskedLoadSDNode)n);
		case ISD.MGATHER:
			res = WidenVecResMGATHER((MaskedGatherSDNode)n);
		case ISD.VP_GATHER:
			res = WidenVecResVPGATHER((VPGatherScatterSDNode)n);
		case ISD.VECTOR_REVERSE:
			res = WidenVecResVECTORREVERSE(n);
		case ISD.GET_ACTIVE_LANE_MASK:
			res = WidenVecResGETACTIVELANEMASK(n);
		case ISD.ADD, ISD.VP_ADD, ISD.AND, ISD.VP_AND, ISD.MUL, ISD.VP_MUL, ISD.MULHS, ISD.MULHU, ISD.ABDS, ISD.ABDU, ISD.OR, ISD.VP_OR, ISD.SUB, ISD.VP_SUB,
			ISD.XOR, ISD.VP_XOR, ISD.SHL, ISD.VP_SHL, ISD.SRA, ISD.VP_SRA, ISD.SRL, ISD.VP_SRL, ISD.CLMUL, ISD.CLMULR, ISD.CLMULH, ISD.FMINNUM, ISD.FMINNUM_IEEE,
			ISD.VP_FMINNUM, ISD.FMAXNUM, ISD.FMAXNUM_IEEE, ISD.VP_FMAXNUM, ISD.FMINIMUM, ISD.VP_FMINIMUM, ISD.FMAXIMUM, ISD.VP_FMAXIMUM, ISD.FMINIMUMNUM,
			ISD.FMAXIMUMNUM, ISD.SMIN, ISD.VP_SMIN, ISD.SMAX, ISD.VP_SMAX, ISD.UMIN, ISD.VP_UMIN, ISD.UMAX, ISD.VP_UMAX, ISD.UADDSAT, ISD.VP_UADDSAT, ISD.SADDSAT,
			ISD.VP_SADDSAT, ISD.USUBSAT, ISD.VP_USUBSAT, ISD.SSUBSAT, ISD.VP_SSUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.ROTL, ISD.ROTR, ISD.AVGFLOORS, ISD.AVGFLOORU,
			ISD.AVGCEILS, ISD.AVGCEILU, ISD.VP_SDIV, ISD.VP_UDIV, ISD.VP_SREM, ISD.VP_UREM, ISD.VP_FADD, ISD.VP_FSUB, ISD.VP_FMUL, ISD.VP_FDIV, ISD.VP_FREM,
			ISD.VP_FCOPYSIGN:
			res = WidenVecResBinary(n);
		case ISD.SCMP, ISD.UCMP:
			res = WidenVecResCMP(n);
		case ISD.FPOW, ISD.FATAN2, ISD.FREM:
			if (UnrollExpandedOp())
				break;
			// If the target has custom/legal support for the scalar FP intrinsic ops
			// (they are probably not destined to become libcalls), then widen those
			// like any other binary ops.
			fallthrough;
		case ISD.FADD, ISD.FMUL, ISD.FSUB, ISD.FDIV, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM:
			res = WidenVecResBinaryCanTrap(n);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT:
			res = WidenVecResBinaryWithExtraScalarOp(n);
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FREM, ISD.STRICT_FP_EXTEND, ISD.STRICT_SINT_TO_FP,
			ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_ROUND, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FACOS,
			ISD.STRICT_FASIN, ISD.STRICT_FATAN, ISD.STRICT_FATAN2, ISD.STRICT_FCEIL, ISD.STRICT_FCOS, ISD.STRICT_FCOSH, ISD.STRICT_FEXP, ISD.STRICT_FEXP2,
			ISD.STRICT_FFLOOR, ISD.STRICT_FMA, ISD.STRICT_FLOG, ISD.STRICT_FLOG10, ISD.STRICT_FLOG2, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND,
			ISD.STRICT_LLROUND, ISD.STRICT_FMAXNUM, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FNEARBYINT, ISD.STRICT_FPOW,
			ISD.STRICT_FPOWI, ISD.STRICT_FLDEXP, ISD.STRICT_FRINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FSIN, ISD.STRICT_FSINH, ISD.STRICT_FSQRT,
			ISD.STRICT_FTAN, ISD.STRICT_FTANH, ISD.STRICT_FTRUNC:
			res = WidenVecResStrictFP(n);
		case ISD.UADDO, ISD.SADDO, ISD.USUBO, ISD.SSUBO, ISD.UMULO, ISD.SMULO:
			res = WidenVecResOverflowOp(n, resNo);
		case ISD.FCOPYSIGN:
			res = WidenVecResFCOPYSIGN(n);
		case ISD.IS_FPCLASS, ISD.FPTRUNC_ROUND:
			res = WidenVecResUnarySameEltsWithScalarArg(n);
		case ISD.FLDEXP, ISD.FPOWI:
			if (!UnrollExpandedOp())
				res = WidenVecResExpOp(n);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			res = WidenVecResEXTENDVECTORINREG(n);
		case ISD.ANY_EXTEND, ISD.FP_EXTEND, ISD.VP_FP_EXTEND, ISD.FP_ROUND, ISD.VP_FP_ROUND, ISD.FP_TO_SINT, ISD.VP_FP_TO_SINT, ISD.FP_TO_UINT,
			ISD.VP_FP_TO_UINT, ISD.SIGN_EXTEND, ISD.VP_SIGN_EXTEND, ISD.SINT_TO_FP, ISD.VP_SINT_TO_FP, ISD.VP_TRUNCATE, ISD.TRUNCATE, ISD.UINT_TO_FP,
			ISD.VP_UINT_TO_FP, ISD.ZERO_EXTEND, ISD.VP_ZERO_EXTEND:
			res = WidenVecResConvert(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = WidenVecResFPTOXINTSAT(n);
		case ISD.LRINT, ISD.LLRINT, ISD.VP_LRINT, ISD.VP_LLRINT, ISD.LROUND, ISD.LLROUND:
			res = WidenVecResXROUND(n);
		case ISD.FACOS, ISD.FASIN, ISD.FATAN, ISD.FCEIL, ISD.FCOS, ISD.FCOSH, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.FLOG, ISD.FLOG10, ISD.FLOG2,
			ISD.FNEARBYINT, ISD.FRINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FSIN, ISD.FSINH, ISD.FSQRT, ISD.FTAN, ISD.FTANH, ISD.FTRUNC:
			if (UnrollExpandedOp())
				break;
			// If the target has custom/legal support for the scalar FP intrinsic ops
			// (they are probably not destined to become libcalls), then widen those
			// like any other unary ops.
			fallthrough;
		case ISD.ABS, ISD.VP_ABS, ISD.BITREVERSE, ISD.VP_BITREVERSE, ISD.BSWAP, ISD.VP_BSWAP, ISD.CTLZ, ISD.VP_CTLZ, ISD.CTLZ_ZERO_UNDEF,
			ISD.VP_CTLZ_ZERO_UNDEF, ISD.CTPOP, ISD.VP_CTPOP, ISD.CTTZ, ISD.VP_CTTZ, ISD.CTTZ_ZERO_UNDEF, ISD.VP_CTTZ_ZERO_UNDEF, ISD.FNEG, ISD.VP_FNEG, ISD.FABS,
			ISD.VP_FABS, ISD.VP_SQRT, ISD.VP_FCEIL, ISD.VP_FFLOOR, ISD.VP_FRINT, ISD.VP_FNEARBYINT, ISD.VP_FROUND, ISD.VP_FROUNDEVEN, ISD.VP_FROUNDTOZERO,
			ISD.FREEZE, ISD.ARITH_FENCE, ISD.FCANONICALIZE, ISD.AssertNoFPClass:
			res = WidenVecResUnary(n);
		case ISD.FMA, ISD.VP_FMA, ISD.FSHL, ISD.VP_FSHL, ISD.FSHR, ISD.VP_FSHR:
			res = WidenVecResTernary(n);
		case ISD.FMODF, ISD.FFREXP, ISD.FSINCOS, ISD.FSINCOSPI:
			if (!UnrollExpandedOp())
				res = WidenVecResUnaryOpWithTwoResults(n, resNo);
		default:
			Runtime.FatalError("Do not know how to widen the result of this operator!");
		}
		// If Res is null, the sub-method took care of registering the result.
		if (res.mNode != null)
			SetWidenedVector(SDValue(n, resNo), res);
	}

	SDValue WidenVecResTernary(SDNode n)
	{
		// Ternary op widening.
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = GetWidenedVector(n[1]);
		let inOp3 = GetWidenedVector(n[2]);
		if (n.NumOperands == 3)
			return mDAG.GetNode(n.mOpcode, loc, widenVT, inOp1, inOp2, inOp3);
		let mask = GetWidenedMask(n[3], widenVT.Count);
		return mDAG.GetNode(n.mOpcode, loc, widenVT, SDValue[?](inOp1, inOp2, inOp3, mask, n[4]));
	}

	SDValue WidenVecResBinary(SDNode n)
	{
		// Binary op widening.
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = GetWidenedVector(n[1]);
		if (n.NumOperands == 2)
			return mDAG.GetNode(n.mOpcode, loc, widenVT, inOp1, inOp2, n.mFlags);
		let mask = GetWidenedMask(n[2], widenVT.Count);
		return mDAG.GetNode(n.mOpcode, loc, widenVT, SDValue[?](inOp1, inOp2, mask, n[3]), n.mFlags);
	}

	SDValue WidenVecResCMP(SDNode n)
	{
		let ctxt = mDAG.mContext;
		SDLoc loc = n;
		var lhs = n[0];
		var rhs = n[1];
		var opVT = lhs.Type;
		if (GetTypeAction(opVT) == .WidenVector)
		{
			lhs = GetWidenedVector(lhs);
			rhs = GetWidenedVector(rhs);
			opVT = lhs.Type;
		}
		let widenResVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenResEC = widenResVT.Count;
		if (widenResEC == opVT.Count)
			return mDAG.GetNode(n.mOpcode, loc, widenResVT, lhs, rhs);
		return mDAG.UnrollVectorOp(n, widenResVT.Count);
	}

	SDValue WidenVecResBinaryWithExtraScalarOp(SDNode n)
	{
		// Binary op widening, but with an extra operand that shouldn't be widened.
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = GetWidenedVector(n[1]);
		let inOp3 = n[2];
		return mDAG.GetNode(n.mOpcode, loc, widenVT, inOp1, inOp2, inOp3, n.mFlags);
	}

	/// Given a vector of operations that have been broken up to widen, see
	/// if we can collect them together into the next widest legal VT. This
	/// implementation is trap-safe.
	static SDValue CollectOpsToWiden(SelectionDAG dag, TargetLowering tli, List<SDValue> concatOps, int concatEnd, EVT type, EVT maxVT, EVT widenVT)
	{
		var concatEnd;
		var type;
		// Check to see if we have a single operation with the widen type.
		if (concatEnd == 1)
		{
			type = concatOps[0].Type;
			if (type == widenVT)
				return concatOps[0];
		}
		SDLoc loc = concatOps[0];
		let widenEltVT = widenVT.Scalar;
		// while (Some element of ConcatOps is not of type MaxVT) {
		//   From the end of ConcatOps, collect elements of the same type and put
		//   them into an op of the next larger supported type
		// }
		while (concatOps[concatEnd - 1].Type != maxVT)
		{
			int idx = concatEnd - 1;
			type = concatOps[idx--].Type;
			while ((idx >= 0) && (concatOps[idx].Type == type))
				idx--;
			int nextSize = type.IsVector ? type.Count : 1;
			EVT nextVT = default;
			repeat
			{
				nextSize *= 2;
				nextVT = EVT.Vector(widenEltVT, nextSize, type.IsScalableVector);
			}
			while (!tli.IsTypeLegal(nextVT));
			if (!type.IsVector)
			{
				// Scalar type, create an INSERT_VECTOR_ELEMENT of type NextVT
				var vecOp = dag.GetUndef(nextVT);
				int numToInsert = (concatEnd - idx) - 1;
				int opIdx = idx + 1;
				for (int i = 0; i < numToInsert; i++, opIdx++)
					vecOp = dag.GetInsertVectorElt(loc, vecOp, concatOps[opIdx], i);
				concatOps[idx + 1] = vecOp;
				concatEnd = idx + 2;
			}
			else
			{
				// Vector type, create a CONCAT_VECTORS of type NextVT
				let undefVec = dag.GetUndef(type);
				int opsToConcat = nextSize / type.Count;
				let subConcatOps = scope List<SDValue>()..Resize(opsToConcat);
				int realVals = (concatEnd - idx) - 1;
				int subConcatEnd = 0;
				int subConcatIdx = idx + 1;
				while (subConcatEnd < realVals)
					subConcatOps[subConcatEnd++] = concatOps[++idx];
				while (subConcatEnd < opsToConcat)
					subConcatOps[subConcatEnd++] = undefVec;
				concatOps[subConcatIdx] = dag.GetNode(ISD.CONCAT_VECTORS, loc, nextVT, subConcatOps);
				concatEnd = subConcatIdx + 1;
			}
		}
		// Check to see if we have a single operation with the widen type.
		if (concatEnd == 1)
		{
			type = concatOps[0].Type;
			if (type == widenVT)
				return concatOps[0];
		}
		// add undefs of size MaxVT until ConcatOps grows to length of WidenVT
		int numOps = widenVT.Count / maxVT.Count;
		if (numOps != concatEnd)
		{
			let undefVal = dag.GetUndef(maxVT);
			for (var j = concatEnd; j < numOps; j++)
				concatOps[j] = undefVal;
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, Span<SDValue>(concatOps.Ptr, numOps));
	}

	SDValue WidenVecResBinaryCanTrap(SDNode n)
	{
		// Binary op widening for operations that can trap.
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenEltVT = widenVT.Scalar;
		var type = widenVT;
		var numElts = type.Count;
		let flags = n.mFlags;
		while (!mTLI.IsTypeLegal(type) && (numElts != 1))
		{
			numElts = numElts / 2;
			type = EVT.Vector(widenEltVT, numElts, type.IsScalableVector);
		}
		if ((numElts != 1) && !mTLI.CanOpTrap(n.mOpcode, type))
		{
			// Operation doesn't trap so just widen as normal.
			let inOp1 = GetWidenedVector(n[0]);
			let inOp2 = GetWidenedVector(n[1]);
			return mDAG.GetNode(n.mOpcode, loc, widenVT, inOp1, inOp2, flags);
		}
		// Generate a vp.op if it is custom/legal for the target.  This avoids need
		// to split and tile the subvectors (below), because the inactive lanes can
		// simply be disabled. To avoid possible recursion, only do this if the
		// widened mask type is legal.
		let vpOpcode = ISD.GetVPForBaseOpcode(opcode);
		if (vpOpcode.HasValue && mTLI.IsOperationLegalOrCustom(vpOpcode.Value, widenVT))
		{
			let wideMaskVT = EVT.Vector(MVT.i1, widenVT.Count, widenVT.IsScalableVector);
			if (mTLI.IsTypeLegal(wideMaskVT))
			{
				let inOp1 = GetWidenedVector(n[0]);
				let inOp2 = GetWidenedVector(n[1]);
				let mask = mDAG.GetAllOnesConstant(loc, wideMaskVT);
				let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, n.GetType(0).Count, n.GetType(0).IsScalableVector);
				return mDAG.GetNode(vpOpcode.Value, loc, widenVT, inOp1, inOp2, mask, evl, flags);
			}
		}
		// FIXME: Improve support for scalable vectors.
		// No legal vector version so unroll the vector operation and then widen.
		if (numElts == 1)
			return mDAG.UnrollVectorOp(n, widenVT.Count);
		// Since the operation can trap, apply operation on the original vector.
		let maxVT = type;
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = GetWidenedVector(n[1]);
		var curNumElts = n.GetType(0).Count;
		let concatOps = scope List<SDValue>()..Resize(curNumElts);
		int concatEnd = 0;
		// Current ConcatOps index.
		int idx = 0;
		// Current Idx into input vectors.
		// NumElts := greatest legal vector size (at most WidenVT)
		// while (orig. vector has unhandled elements) {
		//   take munches of size NumElts from the beginning and add to ConcatOps
		//   NumElts := next smaller supported vector size or 1
		// }
		while (curNumElts != 0)
		{
			while (curNumElts >= numElts)
			{
				let eOp1 = mDAG.GetExtractSubvector(loc, type, inOp1, idx);
				let eOp2 = mDAG.GetExtractSubvector(loc, type, inOp2, idx);
				concatOps[concatEnd++] = mDAG.GetNode(opcode, loc, type, eOp1, eOp2, flags);
				idx += numElts;
				curNumElts -= numElts;
			}
			repeat
			{
				numElts = numElts / 2;
				type = EVT.Vector(widenEltVT, numElts, type.IsScalableVector);
			}
			while (!mTLI.IsTypeLegal(type) && (numElts != 1));
			if (numElts == 1)
			{
				for (int i = 0; i != curNumElts; i++, idx++)
				{
					let eOp1 = mDAG.GetExtractVectorElt(loc, widenEltVT, inOp1, idx);
					let eOp2 = mDAG.GetExtractVectorElt(loc, widenEltVT, inOp2, idx);
					concatOps[concatEnd++] = mDAG.GetNode(opcode, loc, widenEltVT, eOp1, eOp2, flags);
				}
				curNumElts = 0;
			}
		}
		return CollectOpsToWiden(mDAG, mTLI, concatOps, concatEnd, type, maxVT, widenVT);
	}

	SDValue WidenVecResStrictFP(SDNode n)
	{
		switch (n.mOpcode)
		{
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			return WidenVecResSTRICTFSETCC(n);
		case ISD.STRICT_FP_EXTEND, ISD.STRICT_FP_ROUND, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP:
			return WidenVecResConvertStrictFP(n);
		default:
			break;
		}
		// StrictFP op widening for operations that can trap.
		let numOpers = n.NumOperands;
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenEltVT = widenVT.Scalar;
		var type = widenVT;
		var numElts = type.Count;
		while (!mTLI.IsTypeLegal(type) && (numElts != 1))
		{
			numElts = numElts / 2;
			type = EVT.Vector(widenEltVT, numElts, type.IsScalableVector);
		}
		// No legal vector version so unroll the vector operation and then widen.
		if (numElts == 1)
			return UnrollVectorOpStrictFP(n, widenVT.Count);
		// Since the operation can trap, apply operation on the original vector.
		let maxVT = type;
		let inOps = scope List<SDValue>();
		var curNumElts = n.GetType(0).Count;
		let concatOps = scope List<SDValue>()..Resize(curNumElts);
		let chains = scope List<SDValue>();
		int concatEnd = 0;
		// Current ConcatOps index.
		int idx = 0;
		// Current Idx into input vectors.
		// The Chain is the first operand.
		inOps.Add(n[0]);
		// Now process the remaining operands.
		for (int i = 1; i < numOpers; i++)
		{
			var oper = n[i];
			let opVT = oper.Type;
			if (opVT.IsVector)
			{
				if (GetTypeAction(opVT) == .WidenVector)
					oper = GetWidenedVector(oper);
				else
				{
					let wideOpVT = EVT.Vector(opVT.Scalar, widenVT.Count, widenVT.IsScalableVector);
					oper = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, wideOpVT, mDAG.GetUndef(wideOpVT), oper, mDAG.GetVectorIdxConstant(0, loc));
				}
			}
			inOps.Add(oper);
		}
		// NumElts := greatest legal vector size (at most WidenVT)
		// while (orig. vector has unhandled elements) {
		//   take munches of size NumElts from the beginning and add to ConcatOps
		//   NumElts := next smaller supported vector size or 1
		// }
		while (curNumElts != 0)
		{
			while (curNumElts >= numElts)
			{
				let eOps = scope List<SDValue>();
				for (int i = 0; i < numOpers; i++)
				{
					var op = inOps[i];
					let opVT = op.Type;
					if (opVT.IsVector)
					{
						let opExtractVT = EVT.Vector(opVT.Scalar, type.Count, type.IsScalableVector);
						op = mDAG.GetExtractSubvector(loc, opExtractVT, op, idx);
					}
					eOps.Add(op);
				}
				EVT[?] operVT = .(type, MVT.Other);
				let oper = mDAG.GetNode(opcode, loc, operVT, eOps);
				concatOps[concatEnd++] = oper;
				chains.Add(oper.GetValue(1));
				idx += numElts;
				curNumElts -= numElts;
			}
			repeat
			{
				numElts = numElts / 2;
				type = EVT.Vector(widenEltVT, numElts, type.IsScalableVector);
			}
			while (!mTLI.IsTypeLegal(type) && (numElts != 1));
			if (numElts == 1)
			{
				for (int i = 0; i != curNumElts; i++, idx++)
				{
					let eOps = scope List<SDValue>();
					for (int i = 0; i < numOpers; i++)
					{
						var op = inOps[i];
						let opVT = op.Type;
						if (opVT.IsVector)
							op = mDAG.GetExtractVectorElt(loc, opVT.Scalar, op, idx);
						eOps.Add(op);
					}
					EVT[?] widenVT = .(widenEltVT, MVT.Other);
					let oper = mDAG.GetNode(opcode, loc, widenVT, eOps);
					concatOps[concatEnd++] = oper;
					chains.Add(oper.GetValue(1));
				}
				curNumElts = 0;
			}
		}
		// Build a factor node to remember all the Ops that have been created.
		SDValue newChain = default;
		if (chains.Count == 1)
			newChain = chains[0];
		else
			newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		ReplaceValueWith(SDValue(n, 1), newChain);
		return CollectOpsToWiden(mDAG, mTLI, concatOps, concatEnd, type, maxVT, widenVT);
	}

	SDValue WidenVecResOverflowOp(SDNode n, int resNo)
	{
		SDLoc loc = n;
		let resVT = n.GetType(0);
		let ovVT = n.GetType(1);
		EVT wideResVT = default;
		EVT wideOvVT = default;
		SDValue wideLHS = default;
		SDValue wideRHS = default;
		// TODO: This might result in a widen/split loop.
		if (resNo == 0)
		{
			wideResVT = mTLI.GetTypeToTransformTo(resVT);
			wideOvVT = EVT.Vector(ovVT.Scalar, wideResVT.Count, wideResVT.IsScalableVector);
			wideLHS = GetWidenedVector(n[0]);
			wideRHS = GetWidenedVector(n[1]);
		}
		else
		{
			wideOvVT = mTLI.GetTypeToTransformTo(ovVT);
			wideResVT = EVT.Vector(resVT.Scalar, wideOvVT.Count, wideOvVT.IsScalableVector);
			let zero = mDAG.GetVectorIdxConstant(0, loc);
			wideLHS = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, wideResVT, mDAG.GetUndef(wideResVT), n[0], zero);
			wideRHS = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, wideResVT, mDAG.GetUndef(wideResVT), n[1], zero);
		}
		let wideVTs = mDAG.GetVTList(wideResVT, wideOvVT);
		let wideNode = mDAG.GetNode(n.mOpcode, loc, wideVTs, wideLHS, wideRHS).mNode;
		// Replace the other vector result not being explicitly widened here.
		int otherNo = 1 - resNo;
		let otherVT = n.GetType(otherNo);
		if (GetTypeAction(otherVT) == .WidenVector)
			SetWidenedVector(SDValue(n, otherNo), SDValue(wideNode, otherNo));
		else
		{
			let zero = mDAG.GetVectorIdxConstant(0, loc);
			let otherVal = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, otherVT, SDValue(wideNode, otherNo), zero);
			ReplaceValueWith(SDValue(n, otherNo), otherVal);
		}
		return SDValue(wideNode, resNo);
	}

	SDValue WidenVecResConvert(SDNode n)
	{
		let ctx = mDAG.mContext;
		var inOp = n[0];
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenEC = widenVT.Count;
		var inVT = inOp.Type;
		int32 opcode = n.mOpcode;
		let flags = n.mFlags;
		// Handle the case of ZERO_EXTEND where the promoted InVT element size does
		// not equal that of WidenVT.
		if ((n.mOpcode == ISD.ZERO_EXTEND) && (GetTypeAction(inVT) == .PromoteInteger) &&
			(mTLI.GetTypeToTransformTo(inVT).ScalarBits != widenVT.ScalarBits))
		{
			inOp = ZExtPromotedInteger(inOp);
			inVT = inOp.Type;
			if (widenVT.ScalarBits < inVT.ScalarBits)
				opcode = ISD.TRUNCATE;
		}
		let inEltVT = inVT.Scalar;
		let inWidenVT = EVT.Vector(inEltVT, widenEC, widenVT.IsScalableVector);
		var inVTEC = inVT.Count;
		if (GetTypeAction(inVT) == .WidenVector)
		{
			inOp = GetWidenedVector(n[0]);
			inVT = inOp.Type;
			inVTEC = inVT.Count;
			if (inVTEC == widenEC)
			{
				if (n.NumOperands == 1)
					return mDAG.GetNode(opcode, loc, widenVT, inOp, flags);
				if (n.NumOperands == 3)
				{
					let mask = GetWidenedMask(n[1], widenVT.Count);
					return mDAG.GetNode(opcode, loc, widenVT, inOp, mask, n[2]);
				}
				return mDAG.GetNode(opcode, loc, widenVT, inOp, n[1], flags);
			}
			if (widenVT.Bits == inVT.Bits)
			{
				// If both input and result vector types are of same width, extend
				// operations should be done with SIGN/ZERO_EXTEND_VECTOR_INREG, which
				// accepts fewer elements in the result than in the input.
				if (opcode == ISD.ANY_EXTEND)
					return mDAG.GetNode(ISD.ANY_EXTEND_VECTOR_INREG, loc, widenVT, inOp);
				if (opcode == ISD.SIGN_EXTEND)
					return mDAG.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, widenVT, inOp);
				if (opcode == ISD.ZERO_EXTEND)
					return mDAG.GetNode(ISD.ZERO_EXTEND_VECTOR_INREG, loc, widenVT, inOp);
			}
			// For TRUNCATE, try to widen using the legal EC of the input type instead
			// if the legalisation action for that intermediate type is not widening.
			// E.g. for trunc nxv1i64 -> nxv1i8 where
			//  - nxv1i64 input gets widened to nxv2i64
			//  - nxv1i8 output gets widened to nxv16i8
			// Then one can try widening the result to nxv2i8 (instead of going all the
			// way to nxv16i8) if this later allows type promotion.
			let midResVT = EVT.Vector(widenVT.Scalar, inVTEC, inVT.IsScalableVector);
			if ((n.mOpcode == ISD.TRUNCATE) && (GetTypeAction(midResVT) == .PromoteInteger))
			{
				let midRes = mDAG.GetNode(ISD.TRUNCATE, loc, midResVT, inOp, flags);
				return mDAG.GetInsertSubvector(loc, mDAG.GetPoison(widenVT), midRes, 0);
			}
		}
		if (mTLI.IsTypeLegal(inWidenVT))
		{
			// Because the result and the input are different vector types, widening
			// the result could create a legal type but widening the input might make
			// it an illegal type that might lead to repeatedly splitting the input
			// and then widening it. To avoid this, we widen the input only if
			// it results in a legal type.
			if ((widenEC % inVTEC == 0))
			{
				// Widen the input and call convert on the widened input vector.
				int numConcat = widenEC / inVTEC;
				let ops = scope List<SDValue>()..Resize(numConcat, mDAG.GetPoison(inVT));
				ops[0] = inOp;
				let inVec = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, inWidenVT, ops);
				if (n.NumOperands == 1)
					return mDAG.GetNode(opcode, loc, widenVT, inVec, flags);
				return mDAG.GetNode(opcode, loc, widenVT, inVec, n[1], flags);
			}
			if ((inVTEC % widenEC == 0))
			{
				let inVal = mDAG.GetExtractSubvector(loc, inWidenVT, inOp, 0);
				// Extract the input and convert the shorten input vector.
				if (n.NumOperands == 1)
					return mDAG.GetNode(opcode, loc, widenVT, inVal, flags);
				return mDAG.GetNode(opcode, loc, widenVT, inVal, n[1], flags);
			}
		}
		// Otherwise unroll into some nasty scalar code and rebuild the vector.
		let eltVT = widenVT.Scalar;
		let ops = scope List<SDValue>()..Resize(widenEC, mDAG.GetPoison(eltVT));
		// Use the original element count so we don't do more scalar opts than
		// necessary.
		let minElts = n.GetType(0).Count;
		for (int i = 0; i < minElts; i++)
		{
			let val = mDAG.GetExtractVectorElt(loc, inEltVT, inOp, i);
			if (n.NumOperands == 1)
				ops[i] = mDAG.GetNode(opcode, loc, eltVT, val, flags);
			else
				ops[i] = mDAG.GetNode(opcode, loc, eltVT, val, n[1], flags);
		}
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	SDValue WidenVecResFPTOXINTSAT(SDNode n)
	{
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenNumElts = widenVT.Count;
		var src = n[0];
		var srcVT = src.Type;
		// Also widen the input.
		if (GetTypeAction(srcVT) == .WidenVector)
		{
			src = GetWidenedVector(src);
			srcVT = src.Type;
		}
		// Input and output not widened to the same size, give up.
		if (widenNumElts != srcVT.Count)
			return mDAG.UnrollVectorOp(n, widenNumElts);
		return mDAG.GetNode(n.mOpcode, loc, widenVT, src, n[1]);
	}

	SDValue WidenVecResXROUND(SDNode n)
	{
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenNumElts = widenVT.Count;
		var src = n[0];
		var srcVT = src.Type;
		// Also widen the input.
		if (GetTypeAction(srcVT) == .WidenVector)
		{
			src = GetWidenedVector(src);
			srcVT = src.Type;
		}
		// Input and output not widened to the same size, give up.
		if (widenNumElts != srcVT.Count)
			return mDAG.UnrollVectorOp(n, widenNumElts);
		if (n.NumOperands == 1)
			return mDAG.GetNode(n.mOpcode, loc, widenVT, src);
		let mask = GetWidenedMask(n[1], widenVT.Count);
		return mDAG.GetNode(n.mOpcode, loc, widenVT, src, mask, n[2]);
	}

	SDValue WidenVecResConvertStrictFP(SDNode n)
	{
		let inOp = n[1];
		SDLoc loc = n;
		let newOps = scope List<SDValue>(n.Operands);
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenNumElts = widenVT.Count;
		let inVT = inOp.Type;
		let inEltVT = inVT.Scalar;
		int32 opcode = n.mOpcode;
		// FIXME: Optimizations need to be implemented here.
		// Otherwise unroll into some nasty scalar code and rebuild the vector.
		let eltVT = widenVT.Scalar;
		EVT[?] eltVTs = .(eltVT, MVT.Other);
		let ops = scope List<SDValue>()..Resize(widenNumElts, mDAG.GetPoison(eltVT));
		let opChains = scope List<SDValue>();
		// Use the original element count so we don't do more scalar opts than
		// necessary.
		let minElts = n.GetType(0).Count;
		for (int i = 0; i < minElts; i++)
		{
			newOps[1] = mDAG.GetExtractVectorElt(loc, inEltVT, inOp, i);
			ops[i] = mDAG.GetNode(opcode, loc, eltVTs, newOps);
			opChains.Add(ops[i].GetValue(1));
		}
		let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, opChains);
		ReplaceValueWith(SDValue(n, 1), newChain);
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	SDValue WidenVecResEXTENDVECTORINREG(SDNode n)
	{
		int32 opcode = n.mOpcode;
		var inOp = n[0];
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenSVT = widenVT.Scalar;
		let widenNumElts = widenVT.Count;
		var inVT = inOp.Type;
		let inSVT = inVT.Scalar;
		let inVTNumElts = inVT.Count;
		if (GetTypeAction(inVT) == .WidenVector)
		{
			inOp = GetWidenedVector(inOp);
			inVT = inOp.Type;
			if (inVT.Bits == widenVT.Bits)
			{
				switch (opcode)
				{
				case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
					return mDAG.GetNode(opcode, loc, widenVT, inOp);
				}
			}
		}
		// Unroll, extend the scalars and rebuild the vector.
		let ops = scope List<SDValue>();
		let e = Math.Min(inVTNumElts, widenNumElts);
		for (int i = 0; i != e; i++)
		{
			var val = mDAG.GetExtractVectorElt(loc, inSVT, inOp, i);
			switch (opcode)
			{
			case ISD.ANY_EXTEND_VECTOR_INREG:
				val = mDAG.GetNode(ISD.ANY_EXTEND, loc, widenSVT, val);
			case ISD.SIGN_EXTEND_VECTOR_INREG:
				val = mDAG.GetNode(ISD.SIGN_EXTEND, loc, widenSVT, val);
			case ISD.ZERO_EXTEND_VECTOR_INREG:
				val = mDAG.GetNode(ISD.ZERO_EXTEND, loc, widenSVT, val);
			default:
				Runtime.FatalError("A *_EXTEND_VECTOR_INREG node was expected");
			}
			ops.Add(val);
		}
		while (ops.Count != widenNumElts)
			ops.Add(mDAG.GetPoison(widenSVT));
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	SDValue WidenVecResFCOPYSIGN(SDNode n)
	{
		// If this is an FCOPYSIGN with same input types, we can treat it as a
		// normal (can trap) binary op.
		if (n[0].Type == n[1].Type)
			return WidenVecResBinaryCanTrap(n);
		// If the types are different, fall back to unrolling.
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.UnrollVectorOp(n, widenVT.Count);
	}

	/// Result and first source operand are different scalar types, but must have
	/// the same number of elements. There is an additional control argument which
	/// should be passed through unchanged.
	SDValue WidenVecResUnarySameEltsWithScalarArg(SDNode n)
	{
		let fpValue = n[0];
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		if (GetTypeAction(fpValue.Type) != .WidenVector)
			return mDAG.UnrollVectorOp(n, widenVT.Count);
		let arg = GetWidenedVector(fpValue);
		return mDAG.GetNode(n.mOpcode, n, widenVT, SDValue[?](arg, n[1]), n.mFlags);
	}

	SDValue WidenVecResExpOp(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp = GetWidenedVector(n[0]);
		let rhs = n[1];
		let expVT = rhs.Type;
		var expOp = rhs;
		if (expVT.IsVector)
		{
			let wideExpVT = widenVT.ChangeVectorElementType(expVT.Scalar);
			expOp = ModifyToType(rhs, wideExpVT);
		}
		return mDAG.GetNode(n.mOpcode, n, widenVT, inOp, expOp);
	}

	SDValue WidenVecResUnary(SDNode n)
	{
		// Unary op widening.
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp = GetWidenedVector(n[0]);
		if (n.NumOperands == 1)
			return mDAG.GetNode(n.mOpcode, n, widenVT, inOp, n.mFlags);
		if (n.mOpcode == ISD.AssertNoFPClass)
			return mDAG.GetNode(n.mOpcode, n, widenVT, inOp, n[1], n.mFlags);
		let mask = GetWidenedMask(n[1], widenVT.Count);
		return mDAG.GetNode(n.mOpcode, n, widenVT, SDValue[?](inOp, mask, n[2]));
	}

	SDValue WidenVecResInregOp(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let extVT = EVT.Vector(((VTSDNode)n[1].mNode).mVT.Scalar, widenVT.Count, widenVT.IsScalableVector);
		let widenLHS = GetWidenedVector(n[0]);
		return mDAG.GetNode(n.mOpcode, n, widenVT, widenLHS, mDAG.GetValueType(extVT));
	}

	SDValue WidenVecResUnaryOpWithTwoResults(SDNode n, int resNo)
	{
		let vt0 = n.GetType(0);
		let vt1 = n.GetType(1);
		let ctx = mDAG.mContext;
		let inOp = GetWidenedVector(n[0]);
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(resNo));
		let widenEC = widenVT.Count;
		let widenVT0 = EVT.Vector(vt0.Scalar, widenEC, widenVT.IsScalableVector);
		let widenVT1 = EVT.Vector(vt1.Scalar, widenEC, widenVT.IsScalableVector);
		let widenNode = mDAG.GetNode(n.mOpcode, n, mDAG.GetVTList(widenVT0, widenVT1), inOp).mNode;
		ReplaceOtherWidenResults(n, widenNode, resNo);
		return SDValue(widenNode, resNo);
	}

	SDValue WidenVecResMERGEVALUES(SDNode n, int resNo)
	{
		let widenVec = DisintegrateMERGEVALUES(n, resNo);
		return GetWidenedVector(widenVec);
	}

	SDValue WidenVecResADDRSPACECAST(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp = GetWidenedVector(n[0]);
		let addrSpaceCastN = (AddrSpaceCastSDNode)n;
		return mDAG.GetAddrSpaceCast(n, widenVT, inOp, addrSpaceCastN.mSrcAddressSpace, addrSpaceCastN.mDestAddressSpace);
	}

	SDValue WidenVecResBITCAST(SDNode n)
	{
		var inOp = n[0];
		var inVT = inOp.Type;
		let type = n.GetType(0);
		let widenVT = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		switch (GetTypeAction(inVT))
		{
		case .Legal:
			break;
		case .ScalarizeScalableVector:
			Runtime.FatalError("Scalarization of scalable vectors is not supported.");
		case .PromoteInteger:
			// If the incoming type is a vector that is being promoted, then
			// we know that the elements are arranged differently and that we
			// must perform the conversion using a stack slot.
			if (inVT.IsVector)
				break;
			// If the InOp is promoted to the same size, convert it.  Otherwise,
			// fall out of the switch and widen the promoted input.
			var nInOp = GetPromotedInteger(inOp);
			let nInVT = nInOp.Type;
			if (widenVT.BitsEQ(nInVT))
			{
				// For big endian targets we need to shift the input integer or the
				// interesting bits will end up at the wrong place.
				if (mDAG.mDataLayout.mBigEndian)
				{
					int shiftAmt = nInVT.Bits - inVT.Bits;
					nInOp = mDAG.GetNode(ISD.SHL, loc, nInVT, nInOp, mDAG.GetShiftAmountConstant((uint64)shiftAmt, nInVT, loc));
				}
				return mDAG.GetNode(ISD.BITCAST, loc, widenVT, nInOp);
			}
			inOp = nInOp;
			inVT = nInVT;
		case .SoftenFloat, .PromoteFloat, .SoftPromoteHalf, .ExpandInteger,
			.ExpandFloat, .ScalarizeVector, .SplitVector:
			break;
		case .WidenVector:
			inOp = GetWidenedVector(inOp);
			inVT = inOp.Type;
			if (widenVT.BitsEQ(inVT))
				return mDAG.GetNode(ISD.BITCAST, loc, widenVT, inOp);
		}
		int widenSize = widenVT.Bits;
		int inSize = inVT.Bits;
		int inScalarSize = inVT.ScalarBits;
		// x86mmx is not an acceptable vector element type, so don't try.
		if (((widenSize % inScalarSize) == 0) && (inVT != MVT.x86mmx))
		{
			// Determine new input vector type.  The new input vector type will use
			// the same element type (if its a vector) or use the input type as a
			// vector.  It is the same size as the type to widen to.
			EVT newInVT = default;
			int newNumParts = widenSize / inSize;
			if (inVT.IsVector)
			{
				let inEltVT = inVT.Scalar;
				newInVT = EVT.Vector(inEltVT, widenSize / inEltVT.Bits);
			}
			else
			{
				// For big endian systems, using the promoted input scalar type
				// to produce the scalar_to_vector would put the desired bits into
				// the least significant byte(s) of the wider element zero. This
				// will mean that the users of the result vector are using incorrect
				// bits. Use the original input type instead. Although either input
				// type can be used on little endian systems, for consistency we
				// use the original type there as well.
				let origInVT = n[0].Type;
				newNumParts = widenSize / origInVT.Bits;
				newInVT = EVT.Vector(origInVT, newNumParts);
			}
			if (mTLI.IsTypeLegal(newInVT))
			{
				SDValue newVec = default;
				if (inVT.IsVector)
				{
					// Because the result and the input are different vector types, widening
					// the result could create a legal type but widening the input might
					// make it an illegal type that might lead to repeatedly splitting the
					// input and then widening it. To avoid this, we widen the input only if
					// it results in a legal type.
					if ((widenSize % inSize) == 0)
					{
						let ops = scope List<SDValue>()..Resize(newNumParts, mDAG.GetPoison(inVT));
						ops[0] = inOp;
						newVec = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, newInVT, ops);
					}
					else
					{
						let ops = scope List<SDValue>();
						mDAG.ExtractVectorElements(inOp, ops);
						for (int extra = (widenSize / inScalarSize) - ops.Count; extra > 0; extra--)
			ops.Add(mDAG.GetPoison(inVT.Scalar));
						newVec = mDAG.GetNode(ISD.BUILD_VECTOR, loc, newInVT, ops);
					}
				}
				else
					newVec = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, newInVT, inOp);
				return mDAG.GetNode(ISD.BITCAST, loc, widenVT, newVec);
			}
		}
		return CreateStackStoreLoad(inOp, widenVT);
	}

	SDValue WidenVecResLOOPDEPENDENCEMASK(SDNode n) => mDAG.GetNode(n.mOpcode, n, mTLI.GetTypeToTransformTo(n.GetType(0)), n[0], n[1], n[2],
		n[3]);

	SDValue WidenVecResBUILDVECTOR(SDNode n)
	{
		SDLoc loc = n;
		// Build a vector with poison for the new nodes.
		let type = n.GetType(0);
		// Integer BUILD_VECTOR operands may be larger than the node's vector element
		// type. The POISONs need to have the same type as the existing operands.
		let eltVT = n[0].Type;
		let numElts = type.Count;
		let widenVT = mTLI.GetTypeToTransformTo(type);
		let widenNumElts = widenVT.Count;
		let newOps = scope List<SDValue>(n.Operands);
		for (int extra = widenNumElts - numElts; extra > 0; extra--)
			newOps.Add(mDAG.GetPoison(eltVT));
		return mDAG.GetBuildVector(widenVT, loc, newOps);
	}

	SDValue WidenVecResCONCATVECTORS(SDNode n)
	{
		let inVT = n[0].Type;
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let numOperands = n.NumOperands;
		var inputWidened = false;
		// Indicates we need to widen the input.
		if (GetTypeAction(inVT) != .WidenVector)
		{
			let widenNumElts = widenVT.Count;
			let numInElts = inVT.Count;
			if ((widenNumElts % numInElts) == 0)
			{
				// Add undef vectors to widen to correct length.
				int numConcat = widenNumElts / numInElts;
				let undefVal = mDAG.GetPoison(inVT);
				let ops = scope List<SDValue>()..Resize(numConcat);
				for (int i = 0; i < numOperands; i++)
					ops[i] = n[i];
				for (var i = numOperands; i != numConcat; i++)
					ops[i] = undefVal;
				return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, ops);
			}
		}
		else
		{
			inputWidened = true;
			if (widenVT == mTLI.GetTypeToTransformTo(inVT))
			{
				// The inputs and the result are widen to the same value.
				int i = 0;
				for (i = 1; i < numOperands; i++)
				{
					if (!n[i].IsUndef)
						break;
				}
				if (i == numOperands)
					return GetWidenedVector(n[0]);
				if (numOperands == 2)
				{
					let widenNumElts = widenVT.Count;
					let numInElts = inVT.Count;
					// Replace concat of two operands with a shuffle.
					let maskOps = scope List<int32>()..Resize(widenNumElts, -1);
					for (int i = 0; i < numInElts; i++)
					{
						maskOps[i] = (int32)i;
						maskOps[i + numInElts] = (int32)(i + widenNumElts);
					}
					return mDAG.GetVectorShuffle(widenVT, loc, GetWidenedVector(n[0]), GetWidenedVector(n[1]), maskOps);
				}
			}
		}
		let widenNumElts = widenVT.Count;
		let numInElts = inVT.Count;
		// Fall back to use extracts and build vector.
		let eltVT = widenVT.Scalar;
		let ops = scope List<SDValue>()..Resize(widenNumElts);
		int idx = 0;
		for (int i = 0; i < numOperands; i++)
		{
			var inOp = n[i];
			if (inputWidened)
				inOp = GetWidenedVector(inOp);
			for (int j = 0; j < numInElts; j++)
				ops[idx++] = mDAG.GetExtractVectorElt(loc, eltVT, inOp, j);
		}
		let undefVal = mDAG.GetPoison(eltVT);
		for (; idx < widenNumElts; idx++)
			ops[idx] = undefVal;
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	SDValue WidenVecResINSERTSUBVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		let widenVT = mTLI.GetTypeToTransformTo(type);
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = n[1];
		let idx = n[2];
		SDLoc loc = n;
		return mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, widenVT, inOp1, inOp2, idx);
	}

	SDValue WidenVecResEXTRACTSUBVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		let widenVT = mTLI.GetTypeToTransformTo(type);
		var inOp = n[0];
		let idx = n[1];
		SDLoc loc = n;
		let inOpTypeAction = GetTypeAction(inOp.Type);
		if (inOpTypeAction == .WidenVector)
			inOp = GetWidenedVector(inOp);
		let inVT = inOp.Type;
		// Check if we can just return the input vector after widening.
		let idxVal = idx.mNode.AsZExtValue;
		if ((idxVal == 0) && (inVT == widenVT))
			return inOp;
		// Check if we can extract from the vector.
		let widenNumElts = widenVT.Count;
		let inNumElts = inVT.Count;
		let vtNumElts = type.Count;
		if (((idxVal % (uint64)widenNumElts) == 0) && ((idxVal + (uint64)widenNumElts) < (uint64)inNumElts))
			return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, widenVT, inOp, idx);
		if (type.IsScalableVector)
		{
			// Try to split the operation up into smaller extracts and concat the
			// results together, e.g.
			//    nxv6i64 extract_subvector(nxv12i64, 6)
			// <->
			//  nxv8i64 concat(
			//    nxv2i64 extract_subvector(nxv16i64, 6)
			//    nxv2i64 extract_subvector(nxv16i64, 8)
			//    nxv2i64 extract_subvector(nxv16i64, 10)
			//    undef)
			let gcd = (int)MathExtras.GreatestCommonDivisor((uint64)vtNumElts, (uint64)widenNumElts);
			let partVT = EVT.Vector(eltVT, gcd, true);
			// Avoid recursion around e.g. nxv1i8.
			if (GetTypeAction(partVT) != .WidenVector)
			{
				let parts = scope List<SDValue>();
				int i = 0;
				for (; i < (vtNumElts / gcd); i++)
					parts.Add(mDAG.GetExtractSubvector(loc, partVT, inOp, (int)(idxVal + (uint64)(i * gcd))));
				for (; i < (widenNumElts / gcd); i++)
					parts.Add(mDAG.GetPoison(partVT));
				return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, parts);
			}
			// Fallback to extracting through memory.
			let alignment = mDAG.GetReducedAlign(inVT, false);
			var stackPtr = mDAG.CreateStackTemporary(inVT.StoreSize, alignment);
			let mf = mDAG.mMF;
			let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
			let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
			let storeMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
			let loadMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
			// Write out the input vector.
			let ch = mDAG.GetStore(mDAG.EntryNode, loc, inOp, stackPtr, storeMMO);
			// Build a mask to match the length of the non-widened result.
			let mask = mDAG.GetMaskFromElementCount(loc, widenVT, type.Count, type.IsScalableVector);
			// Read back the sub-vector setting the remaining lanes to poison.
			stackPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, inVT, type, idx);
			return mDAG.GetMaskedLoad(widenVT, loc, ch, stackPtr, mDAG.GetUndef(stackPtr.Type), mask, mDAG.GetPoison(widenVT), type, loadMMO,
				MemIndexedMode.Unindexed, LoadExtType.NonExtLoad);
		}
		// We could try widening the input to the right length but for now, extract
		// the original elements, fill the rest with undefs and build a vector.
		let ops = scope List<SDValue>()..Resize(widenNumElts);
		int i = 0;
		for (i = 0; i < vtNumElts; i++)
			ops[i] = mDAG.GetExtractVectorElt(loc, eltVT, inOp, (int)(idxVal + (uint64)i));
		let undefVal = mDAG.GetPoison(eltVT);
		for (; i < widenNumElts; i++)
			ops[i] = undefVal;
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	SDValue WidenVecResAssertZext(SDNode n)
	{
		let inOp = ModifyToType(n[0], mTLI.GetTypeToTransformTo(n.GetType(0)), true);
		return mDAG.GetNode(ISD.AssertZext, n, inOp.Type, inOp, n[1]);
	}

	SDValue WidenVecResINSERTVECTORELT(SDNode n)
	{
		let inOp = GetWidenedVector(n[0]);
		return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, n, inOp.Type, inOp, n[1], n[2]);
	}

	SDValue WidenVecResLOAD(SDNode n)
	{
		let ld = (LoadSDNode)n;
		let extType = ld.ExtensionType;
		// A vector must always be stored in memory as-is, i.e. without any padding
		// between the elements, since various code depend on it, e.g. in the
		// handling of a bitcast of a vector type to int, which may be done with a
		// vector store followed by an integer load. A vector that does not have
		// elements that are byte-sized must therefore be stored as an integer
		// built out of the extracted vector elements.
		if (!ld.mMemoryVT.IsByteSized)
		{
			SDValue value = default;
			SDValue newChain = default;
			(value, newChain) = mTLI.ScalarizeVectorLoad(ld, mDAG);
			ReplaceValueWith(SDValue(ld, 0), value);
			ReplaceValueWith(SDValue(ld, 1), newChain);
			return default;
		}
		// Generate a vector-predicated load if it is custom/legal on the target. To
		// avoid possible recursion, only do this if the widened mask type is legal.
		// FIXME: Not all targets may support EVL in VP_LOAD. These will have been
		// removed from the IR by the ExpandVectorPredication pass but we're
		// reintroducing them here.
		let type = ld.GetType(0);
		let wideVT = mTLI.GetTypeToTransformTo(type);
		let wideMaskVT = GetSetCCResultType(wideVT);
		if ((extType == LoadExtType.NonExtLoad) && mTLI.IsOperationLegalOrCustom(ISD.VP_LOAD, wideVT) && mTLI.IsTypeLegal(wideMaskVT))
		{
			SDLoc loc = n;
			let mask = mDAG.GetAllOnesConstant(loc, wideMaskVT);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, type.Count, type.IsScalableVector);
			let newLoad = mDAG.GetLoadVP(ld.AddressingMode, LoadExtType.NonExtLoad, wideVT, loc, ld.Chain, ld.BasePtr, ld.Offset, mask, evl, ld.mMemoryVT, ld.mMMO);
			// Modified the chain - switch anything that used the old chain to use
			// the new one.
			ReplaceValueWith(SDValue(n, 1), newLoad.GetValue(1));
			return newLoad;
		}
		SDValue result = default;
		let ldChain = scope List<SDValue>();
		// Chain for the series of load
		if (extType != LoadExtType.NonExtLoad)
			result = GenWidenVectorExtLoads(ldChain, ld, extType);
		else
			result = GenWidenVectorLoads(ldChain, ld);
		if (result.IsValid)
		{
			// If we generate a single load, we can use that for the chain.  Otherwise,
			// build a factor node to remember the multiple loads are independent and
			// chain to that.
			SDValue newChain = default;
			if (ldChain.Count == 1)
				newChain = ldChain[0];
			else
				newChain = mDAG.GetNode(ISD.TokenFactor, ld, MVT.Other, ldChain);
			// Modified the chain - switch anything that used the old chain to use
			// the new one.
			ReplaceValueWith(SDValue(n, 1), newChain);
			return result;
		}
		if (type.IsVector)
		{
			// If all else fails replace the load with a wide masked load.
			SDLoc loc = n;
			let mask = mDAG.GetMaskFromElementCount(loc, wideVT, type.Count, type.IsScalableVector);
			let newLoad = mDAG.GetMaskedLoad(wideVT, loc, ld.Chain, ld.BasePtr, ld.Offset, mask, mDAG.GetPoison(wideVT), ld.mMemoryVT, ld.mMMO, ld.AddressingMode,
				ld.ExtensionType);
			ReplaceValueWith(SDValue(n, 1), newLoad.GetValue(1));
			return newLoad;
		}
		Runtime.FatalError("Unable to widen vector load");
	}

	SDValue WidenVecResVPLOAD(VPLoadStoreSDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		var mask = n.Mask;
		let evl = n.VectorLength;
		let extType = n.ExtensionType;
		SDLoc loc = n;
		// The mask should be widened as well
		mask = GetWidenedVector(mask);
		let res = mDAG.GetLoadVP(n.AddressingMode, extType, widenVT, loc, n.Chain, n.BasePtr, n.Offset, mask, evl, n.mMemoryVT, n.mMMO,
			n.IsExpandingLoad);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue WidenVecResVPLOADFF(VPLoadFFSDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		var mask = n.Mask;
		let evl = n.VectorLength;
		SDLoc loc = n;
		// The mask should be widened as well
		mask = GetWidenedVector(mask);
		let res = mDAG.GetLoadFFVP(widenVT, loc, n.Chain, n.BasePtr, mask, evl, n.mMMO);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		ReplaceValueWith(SDValue(n, 2), res.GetValue(2));
		return res;
	}

	SDValue WidenVecResVPSTRIDEDLOAD(VPLoadStoreSDNode n)
	{
		SDLoc loc = n;
		// The mask should be widened as well
		var mask = n.Mask;
		mask = GetWidenedVector(mask);
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let res = mDAG.GetStridedLoadVP(n.AddressingMode, n.ExtensionType, widenVT, loc, n.Chain, n.BasePtr, n.Offset, n.Stride, mask,
			n.VectorLength, n.mMemoryVT, n.mMMO, n.IsExpandingLoad);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue WidenVecResVECTORCOMPRESS(SDNode n)
	{
		let vec = n[0];
		let mask = n[1];
		let passthru = n[2];
		let wideVecVT = mTLI.GetTypeToTransformTo(vec.Type);
		let wideMaskVT = EVT.Vector(mask.Type.Scalar, wideVecVT.Count, wideVecVT.IsScalableVector);
		let wideVec = ModifyToType(vec, wideVecVT);
		let wideMask = ModifyToType(mask, wideMaskVT, true);
		let widePassthru = ModifyToType(passthru, wideVecVT);
		return mDAG.GetNode(ISD.VECTOR_COMPRESS, n, wideVecVT, wideVec, wideMask, widePassthru);
	}

	SDValue WidenVecResMLOAD(MaskedLoadSDNode n)
	{
		let type = n.GetType(0);
		let widenVT = mTLI.GetTypeToTransformTo(type);
		var mask = n.Mask;
		let maskVT = mask.Type;
		let passThru = GetWidenedVector(n.PassThru);
		let extType = n.ExtensionType;
		SDLoc loc = n;
		let wideMaskVT = EVT.Vector(maskVT.Scalar, widenVT.Count, widenVT.IsScalableVector);
		if ((extType == LoadExtType.NonExtLoad) && mTLI.IsOperationLegalOrCustom(ISD.VP_LOAD, widenVT) && mTLI.IsTypeLegal(wideMaskVT) &&
			(n.PassThru.mNode.IsUndef || type.IsScalableVector))
		{
			mask = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(wideMaskVT), mask, 0);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, type.Count, type.IsScalableVector);
			let newLoad = mDAG.GetLoadVP(n.AddressingMode, LoadExtType.NonExtLoad, widenVT, loc, n.Chain, n.BasePtr, n.Offset, mask, evl, n.mMemoryVT, n.mMMO);
			var newVal = newLoad;
			// Manually merge with vp.select
			if (!n.PassThru.mNode.IsUndef)
				newVal = mDAG.GetNode(ISD.VP_SELECT, loc, widenVT, mask, newVal, passThru, evl);
			// Modified the chain - switch anything that used the old chain to use
			// the new one.
			ReplaceValueWith(SDValue(n, 1), newLoad.GetValue(1));
			return newVal;
		}
		// The mask should be widened as well
		mask = ModifyToType(mask, wideMaskVT, true);
		let res = mDAG.GetMaskedLoad(widenVT, loc, n.Chain, n.BasePtr, n.Offset, mask, passThru, n.mMemoryVT, n.mMMO, n.AddressingMode, extType,
			n.IsExpandingLoad);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue WidenVecResMGATHER(MaskedGatherSDNode n)
	{
		let wideVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		var mask = n.Mask;
		let maskVT = mask.Type;
		let passThru = GetWidenedVector(n.PassThru);
		let scale = n.Scale;
		let numElts = wideVT.Count;
		SDLoc loc = n;
		// The mask should be widened as well
		let wideMaskVT = EVT.Vector(maskVT.Scalar, wideVT.Count, wideVT.IsScalableVector);
		mask = ModifyToType(mask, wideMaskVT, true);
		// Widen the Index operand
		var index = n.Index;
		let wideIndexVT = EVT.Vector(index.Type.Scalar, numElts);
		index = ModifyToType(index, wideIndexVT);
		SDValue[?] ops = .(n.Chain, passThru, mask, n.BasePtr, index, scale);
		// Widen the MemoryType
		let wideMemVT = EVT.Vector(n.mMemoryVT.Scalar, numElts);
		let res = mDAG.GetMaskedGather(mDAG.GetVTList(wideVT, MVT.Other), wideMemVT, loc, ops, n.mMMO, n.IndexType, n.ExtensionType);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue WidenVecResVPGATHER(VPGatherScatterSDNode n)
	{
		let wideVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		var mask = n.Mask;
		let scale = n.Scale;
		let wideEC = wideVT.Count;
		SDLoc loc = n;
		let index = GetWidenedVector(n.Index);
		let wideMemVT = EVT.Vector(n.mMemoryVT.Scalar, wideEC, wideVT.IsScalableVector);
		mask = GetWidenedMask(mask, wideEC);
		SDValue[?] ops = .(n.Chain, n.BasePtr, index, scale, mask, n.VectorLength);
		let res = mDAG.GetGatherVP(mDAG.GetVTList(wideVT, MVT.Other), wideMemVT, loc, ops, n.mMMO, n.IndexType);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue WidenVecResScalarOp(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(n.mOpcode, n, widenVT, n[0]);
	}

	/// Return true is this is a SETCC node or a strict version of it.
	static bool IsSETCCOp(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			return true;
		}
		return false;
	}

	/// Return true if this is a node that could have two SETCCs as operands.
	static bool IsLogicalMaskOp(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.AND, ISD.OR, ISD.XOR:
			return true;
		}
		return false;
	}

	/// If N is a SETCC or a strict variant of it, return the type
	/// of the compare operands.
	static EVT GetSETCCOperandType(SDValue n)
	{
		int opNo = n.mNode.IsStrictFPOpcode ? 1 : 0;
		return n.mNode[opNo].Type;
	}

	/// This is used just for the assert in convertMask(). Check that this either
	/// a SETCC or a previously handled SETCC by convertMask().
	/// Return a mask of vector type MaskVT to replace InMask. Also adjust MaskVT
	/// to ToMaskVT if needed with vector extension or truncation.
	SDValue ConvertMask(SDValue inMask, EVT maskVT, EVT toMaskVT)
	{
		// Currently a SETCC or a AND/OR/XOR with two SETCCs are handled.
		// FIXME: This code seems to be too restrictive, we might consider
		// generalizing it or dropping it.
		// Make a new Mask node, with a legal result VT.
		SDValue mask = default;
		let ops = scope List<SDValue>();
		let e = inMask.mNode.NumOperands;
		for (int i = 0; i < e; i++)
			ops.Add(inMask.mNode[i]);
		if (inMask.mNode.IsStrictFPOpcode)
		{
			mask = mDAG.GetNode(inMask.mNode.mOpcode, inMask, mDAG.GetVTList(maskVT, MVT.Other), ops);
			ReplaceValueWith(inMask.GetValue(1), mask.GetValue(1));
		}
		else
			mask = mDAG.GetNode(inMask.mNode.mOpcode, inMask, maskVT, ops);
		// If MaskVT has smaller or bigger elements than ToMaskVT, a vector sign
		// extend or truncate is needed.
		let ctx = mDAG.mContext;
		int maskScalarBits = maskVT.ScalarBits;
		int toMaskScalBits = toMaskVT.ScalarBits;
		if (maskScalarBits < toMaskScalBits)
		{
			let extVT = EVT.Vector(toMaskVT.Scalar, maskVT.Count, maskVT.IsScalableVector);
			mask = mDAG.GetNode(ISD.SIGN_EXTEND, mask, extVT, mask);
		}
		else if (maskScalarBits > toMaskScalBits)
		{
			let truncVT = EVT.Vector(toMaskVT.Scalar, maskVT.Count, maskVT.IsScalableVector);
			mask = mDAG.GetNode(ISD.TRUNCATE, mask, truncVT, mask);
		}
		// Adjust Mask to the right number of elements.
		let currMaskNumEls = mask.mNode.GetType(0).Count;
		if (currMaskNumEls > toMaskVT.Count)
			mask = mDAG.GetExtractSubvector(mask, toMaskVT, mask, 0);
		else if (currMaskNumEls < toMaskVT.Count)
		{
			int numSubVecs = toMaskVT.Count / currMaskNumEls;
			let subVT = mask.mNode.GetType(0);
			let subOps = scope List<SDValue>()..Resize(numSubVecs, mDAG.GetUndef(subVT));
			subOps[0] = mask;
			mask = mDAG.GetNode(ISD.CONCAT_VECTORS, mask, toMaskVT, subOps);
		}
		return mask;
	}

	/// This method tries to handle some special cases for the vselect mask
	/// and if needed adjusting the mask vector type to match that of the VSELECT.
	/// Without it, many cases end up with scalarization of the SETCC, with many
	/// unnecessary instructions.
	SDValue WidenVSELECTMask(SDNode n)
	{
		let ctx = mDAG.mContext;
		var cond = n[0];
		if (n.mOpcode != ISD.VSELECT)
			return default;
		if (!IsSETCCOp(cond.mNode.mOpcode) && !IsLogicalMaskOp(cond.mNode.mOpcode))
			return default;
		// If this is a splitted VSELECT that was previously already handled, do
		// nothing.
		var condVT = cond.mNode.GetType(0);
		if (condVT.ScalarBits != 1)
			return default;
		var vSelVT = n.GetType(0);
		// This method can't handle scalable vector types.
		// FIXME: This support could be added in the future.
		if (vSelVT.IsScalableVector)
			return default;
		// Only handle vector types which are a power of 2.
		if (!MathExtras.IsPowerOf2((uint64)vSelVT.Bits))
			return default;
		// Don't touch if this will be scalarized.
		var finalVT = vSelVT;
		while (GetTypeAction(finalVT) == .SplitVector)
			finalVT = finalVT.HalfCount;
		if (finalVT.Count == 1)
			return default;
		// If there is support for an i1 vector mask, don't touch.
		if (IsSETCCOp(cond.Opcode))
		{
			var setCCOpVT = GetSETCCOperandType(cond);
			while (mTLI.GetTypeAction(setCCOpVT) != .Legal)
				setCCOpVT = mTLI.GetTypeToTransformTo(setCCOpVT);
			let setCCResVT = GetSetCCResultType(setCCOpVT);
			if (setCCResVT.ScalarBits == 1)
				return default;
		}
		else if (condVT.Scalar == MVT.i1)
		{
			// If there is support for an i1 vector mask (or only scalar i1 conditions),
			// don't touch.
			while (mTLI.GetTypeAction(condVT) != .Legal)
				condVT = mTLI.GetTypeToTransformTo(condVT);
			if (condVT.Scalar == MVT.i1)
				return default;
		}
		// Widen the vselect result type if needed.
		if (GetTypeAction(vSelVT) == .WidenVector)
			vSelVT = mTLI.GetTypeToTransformTo(vSelVT);
		// The mask of the VSELECT should have integer elements.
		var toMaskVT = vSelVT;
		if (!toMaskVT.Scalar.IsInteger)
			toMaskVT = toMaskVT.ChangeVectorElementTypeToInteger();
		SDValue mask = default;
		if (IsSETCCOp(cond.mNode.mOpcode))
		{
			let maskVT = GetSetCCResultType(GetSETCCOperandType(cond));
			mask = ConvertMask(cond, maskVT, toMaskVT);
		}
		else if (IsLogicalMaskOp(cond.mNode.mOpcode) && IsSETCCOp(cond.mNode[0].Opcode) && IsSETCCOp(cond.mNode[1].Opcode))
		{
			// Cond is (AND/OR/XOR (SETCC, SETCC))
			var setcc0 = cond.mNode[0];
			var setcc1 = cond.mNode[1];
			let vt0 = GetSetCCResultType(GetSETCCOperandType(setcc0));
			let vt1 = GetSetCCResultType(GetSETCCOperandType(setcc1));
			int scalarBits0 = vt0.ScalarBits;
			int scalarBits1 = vt1.ScalarBits;
			int scalarBitsToMask = toMaskVT.ScalarBits;
			EVT maskVT = default;
			// If the two SETCCs have different VTs, either extend/truncate one of
			// them to the other "towards" ToMaskVT, or truncate one and extend the
			// other to ToMaskVT.
			if (scalarBits0 != scalarBits1)
			{
				let narrowVT = (scalarBits0 < scalarBits1) ? vt0 : vt1;
				let wideVT = (narrowVT == vt0) ? vt1 : vt0;
				if (scalarBitsToMask >= wideVT.ScalarBits)
					maskVT = wideVT;
				else if (scalarBitsToMask <= narrowVT.ScalarBits)
					maskVT = narrowVT;
				else
					maskVT = toMaskVT;
			}
			else
				maskVT = vt0;
			// Make new SETCCs and logical nodes.
			setcc0 = ConvertMask(setcc0, vt0, maskVT);
			setcc1 = ConvertMask(setcc1, vt1, maskVT);
			cond = mDAG.GetNode(cond.mNode.mOpcode, cond, maskVT, setcc0, setcc1);
			// Convert the logical op for VSELECT if needed.
			mask = ConvertMask(cond, maskVT, toMaskVT);
		}
		else
			return default;
		return mask;
	}

	SDValue WidenVecResSelect(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenEC = widenVT.Count;
		var cond1 = n[0];
		let condVT = cond1.Type;
		int32 opcode = n.mOpcode;
		if (condVT.IsVector)
		{
			let wideCond = WidenVSELECTMask(n);
			if (wideCond.IsValid)
			{
				let inOp1 = GetWidenedVector(n[1]);
				let inOp2 = GetWidenedVector(n[2]);
				return mDAG.GetNode(opcode, n, widenVT, wideCond, inOp1, inOp2);
			}
			let condEltVT = condVT.Scalar;
			let condWidenVT = EVT.Vector(condEltVT, widenEC, widenVT.IsScalableVector);
			if (GetTypeAction(condVT) == .WidenVector)
				cond1 = GetWidenedVector(cond1);
			// If we have to split the condition there is no point in widening the
			// select. This would result in an cycle of widening the select ->
			// widening the condition operand -> splitting the condition operand ->
			// splitting the select -> widening the select. Instead split this select
			// further and widen the resulting type.
			if (GetTypeAction(condVT) == .SplitVector)
			{
				let splitSelect = SplitVecOpVSELECT(n, 0);
				let res = ModifyToType(splitSelect, widenVT);
				return res;
			}
			if (cond1.Type != condWidenVT)
				cond1 = ModifyToType(cond1, condWidenVT);
		}
		let inOp1 = GetWidenedVector(n[1]);
		let inOp2 = GetWidenedVector(n[2]);
		if ((opcode == ISD.VP_SELECT) || (opcode == ISD.VP_MERGE))
			return mDAG.GetNode(opcode, n, widenVT, cond1, inOp1, inOp2, n[3]);
		return mDAG.GetNode(opcode, n, widenVT, cond1, inOp1, inOp2);
	}

	SDValue WidenVecResSELECTCC(SDNode n)
	{
		let inOp1 = GetWidenedVector(n[2]);
		let inOp2 = GetWidenedVector(n[3]);
		return mDAG.GetNode(ISD.SELECT_CC, n, inOp1.Type, n[0], n[1], inOp1, inOp2, n[4]);
	}

	SDValue WidenVecResUNDEF(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetUndef(widenVT);
	}

	SDValue WidenVecResVECTORSHUFFLE(ShuffleVectorSDNode n)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(type);
		let numElts = type.Count;
		let widenNumElts = widenVT.Count;
		let inOp1 = GetWidenedVector(n[0]);
		let inOp2 = GetWidenedVector(n[1]);
		// Adjust mask based on new input vector length.
		let newMask = scope List<int32>()..Resize(widenNumElts, -1);
		for (int i = 0; i != numElts; i++)
		{
			let idx = n.Mask[i];
			if (idx < numElts)
				newMask[i] = idx;
			else
				newMask[i] = (int32)((idx - numElts) + widenNumElts);
		}
		return mDAG.GetVectorShuffle(widenVT, loc, inOp1, inOp2, newMask);
	}

	SDValue WidenVecResVECTORREVERSE(SDNode n)
	{
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		SDLoc loc = n;
		let widenVT = mTLI.GetTypeToTransformTo(type);
		let opValue = GetWidenedVector(n[0]);
		let reverseVal = mDAG.GetNode(ISD.VECTOR_REVERSE, loc, widenVT, opValue);
		let widenNumElts = widenVT.Count;
		let vtNumElts = type.Count;
		int idxVal = widenNumElts - vtNumElts;
		if (type.IsScalableVector)
		{
			// Try to split the 'Widen ReverseVal' into smaller extracts and concat the
			// results together, e.g.(nxv6i64 -> nxv8i64)
			//    nxv8i64 vector_reverse
			// <->
			//  nxv8i64 concat(
			//    nxv2i64 extract_subvector(nxv8i64, 2)
			//    nxv2i64 extract_subvector(nxv8i64, 4)
			//    nxv2i64 extract_subvector(nxv8i64, 6)
			//    nxv2i64 undef)
			let gcd = (int)MathExtras.GreatestCommonDivisor((uint64)vtNumElts, (uint64)widenNumElts);
			let partVT = EVT.Vector(eltVT, gcd, true);
			let parts = scope List<SDValue>();
			int i = 0;
			for (; i < (vtNumElts / gcd); i++)
				parts.Add(mDAG.GetExtractSubvector(loc, partVT, reverseVal, idxVal + (i * gcd)));
			for (; i < (widenNumElts / gcd); i++)
				parts.Add(mDAG.GetPoison(partVT));
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, parts);
		}
		// Use VECTOR_SHUFFLE to combine new vector from 'ReverseVal' for
		// fixed-vectors.
		let mask = scope List<int32>()..Resize(widenNumElts, -1);
		for (int i < vtNumElts)
			mask[i] = (int32)(idxVal + i);
		return mDAG.GetVectorShuffle(widenVT, loc, reverseVal, mDAG.GetUndef(widenVT), mask);
	}

	SDValue WidenVecResGETACTIVELANEMASK(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, n, nvt, n.Operands);
	}

	SDValue WidenVecResSETCC(SDNode n)
	{
		let widenVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		let widenEC = widenVT.Count;
		var inOp1 = n[0];
		let inVT = inOp1.Type;
		let widenInVT = EVT.Vector(inVT.Scalar, widenEC, widenVT.IsScalableVector);
		// The input and output types often differ here, and it could be that while
		// we'd prefer to widen the result type, the input operands have been split.
		// In this case, we also need to split the result of this node as well.
		if (GetTypeAction(inVT) == .SplitVector)
		{
			let splitVSetCC = SplitVecOpVSETCC(n);
			let res = ModifyToType(splitVSetCC, widenVT);
			return res;
		}
		// If the inputs also widen, handle them directly. Otherwise widen by hand.
		var inOp2 = n[1];
		if (GetTypeAction(inVT) == .WidenVector)
		{
			inOp1 = GetWidenedVector(inOp1);
			inOp2 = GetWidenedVector(inOp2);
		}
		else
		{
			let poison = mDAG.GetPoison(widenInVT);
			let zeroIdx = mDAG.GetVectorIdxConstant(0, n);
			inOp1 = mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, widenInVT, poison, inOp1, zeroIdx);
			inOp2 = mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, widenInVT, poison, inOp2, zeroIdx);
		}
		// Assume that the input and output will be widen appropriately.  If not,
		// we will have to unroll it at some point.
		if (n.mOpcode == ISD.VP_SETCC)
		{
			let mask = GetWidenedMask(n[3], widenVT.Count);
			return mDAG.GetNode(ISD.VP_SETCC, n, widenVT, inOp1, inOp2, n[2], mask, n[4]);
		}
		return mDAG.GetNode(ISD.SETCC, n, widenVT, inOp1, inOp2, n[2]);
	}

	SDValue WidenVecResSTRICTFSETCC(SDNode n)
	{
		let type = n.GetType(0);
		let widenVT = mTLI.GetTypeToTransformTo(type);
		let widenNumElts = widenVT.Count;
		let numElts = type.Count;
		let eltVT = type.Scalar;
		SDLoc loc = n;
		let chain = n[0];
		let lhs = n[1];
		let rhs = n[2];
		let cc = n[3];
		let tmpEltVT = lhs.Type.Scalar;
		// Fully unroll and reassemble.
		let scalars = scope List<SDValue>()..Resize(widenNumElts, mDAG.GetPoison(eltVT));
		let chains = scope List<SDValue>()..Resize(numElts);
		for (int i = 0; i != numElts; i++)
		{
			let lhsElem = mDAG.GetExtractVectorElt(loc, tmpEltVT, lhs, i);
			let rhsElem = mDAG.GetExtractVectorElt(loc, tmpEltVT, rhs, i);
			scalars[i] = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(MVT.i1, MVT.Other), SDValue[?](chain, lhsElem, rhsElem, cc));
			chains[i] = scalars[i].GetValue(1);
			scalars[i] = mDAG.GetSelect(loc, eltVT, scalars[i], mDAG.GetBoolConstant(true, loc, eltVT, type), mDAG.GetBoolConstant(false, loc,
				eltVT, type));
		}
		let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		ReplaceValueWith(SDValue(n, 1), newChain);
		return mDAG.GetBuildVector(widenVT, loc, scalars);
	}

	/// Widen Vector Operand
	bool WidenVectorOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		// See if the target wants to custom widen this node.
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = WidenVecOpBITCAST(n);
		case ISD.FAKE_USE:
			res = WidenVecOpFAKEUSE(n);
		case ISD.CONCAT_VECTORS:
			res = WidenVecOpCONCATVECTORS(n);
		case ISD.INSERT_SUBVECTOR:
			res = WidenVecOpINSERTSUBVECTOR(n);
		case ISD.EXTRACT_SUBVECTOR:
			res = WidenVecOpEXTRACTSUBVECTOR(n);
		case ISD.EXTRACT_VECTOR_ELT:
			res = WidenVecOpEXTRACTVECTORELT(n);
		case ISD.STORE:
			res = WidenVecOpSTORE(n);
		case ISD.VP_STORE:
			res = WidenVecOpVPSTORE(n, opNo);
		case ISD.EXPERIMENTAL_VP_STRIDED_STORE:
			res = WidenVecOpVPSTRIDEDSTORE(n, opNo);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			res = WidenVecOpEXTENDVECTORINREG(n);
		case ISD.MSTORE:
			res = WidenVecOpMSTORE(n, opNo);
		case ISD.MGATHER:
			res = WidenVecOpMGATHER(n, opNo);
		case ISD.MSCATTER:
			res = WidenVecOpMSCATTER(n, opNo);
		case ISD.VP_SCATTER:
			res = WidenVecOpVPSCATTER(n, opNo);
		case ISD.SETCC:
			res = WidenVecOpSETCC(n);
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			res = WidenVecOpSTRICTFSETCC(n);
		case ISD.VSELECT:
			res = WidenVecOpVSELECT(n);
		case ISD.FLDEXP, ISD.FCOPYSIGN, ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			res = WidenVecOpUnrollVectorOp(n);
		case ISD.IS_FPCLASS:
			res = WidenVecOpISFPCLASS(n);
		case ISD.ANY_EXTEND, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
			res = WidenVecOpEXTEND(n);
		case ISD.SCMP, ISD.UCMP:
			res = WidenVecOpCMP(n);
		case ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND, ISD.FP_ROUND, ISD.STRICT_FP_ROUND, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT,
			ISD.STRICT_FP_TO_UINT, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.TRUNCATE:
			res = WidenVecOpConvert(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = WidenVecOpFPTOXINTSAT(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			res = WidenVecOpVECREDUCE(n);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			res = WidenVecOpVECREDUCESEQ(n);
		case ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_SEQ_FMUL, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND,
			ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX,
			ISD.VP_REDUCE_FMIN, ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM:
			res = WidenVecOpVPREDUCE(n);
		case ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF:
			res = WidenVecOpVPCttzElements(n);
		case ISD.VECTOR_FIND_LAST_ACTIVE:
			res = WidenVecOpVECTORFINDLASTACTIVE(n);
		default:
			Runtime.FatalError("Do not know how to widen this operator's operand!");
		}
		// If Res is null, the sub-method took care of registering the result.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this.
		if (res.mNode == n)
			return true;
		if (n.IsStrictFPOpcode)
		{
		}
		else
		{
		}
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	SDValue WidenVecOpEXTEND(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var inOp = n[0];
		inOp = GetWidenedVector(inOp);
		// We may need to further widen the operand until it has the same total
		// vector size as the result.
		var inVT = inOp.Type;
		if (!inVT.BitsEQ(type))
		{
			let inEltVT = inVT.Scalar;
			for (let fixedVT in MVTRange.Vectors)
			{
				let fixedEltVT = fixedVT.Scalar;
				if (mTLI.IsTypeLegal(fixedVT) && EVT(fixedVT).BitsEQ(type) && (fixedEltVT == inEltVT))
				{
					if (fixedVT.Count > inVT.Count)
						inOp = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(fixedVT), inOp, 0);
					else
						inOp = mDAG.GetExtractSubvector(loc, fixedVT, inOp, 0);
					break;
				}
			}
			inVT = inOp.Type;
			if (!inVT.BitsEQ(type))
				return WidenVecOpConvert(n);
		}
		// Use special DAG nodes to represent the operation of extending the
		// low lanes.
		switch (n.mOpcode)
		{
		case ISD.ANY_EXTEND:
			return mDAG.GetNode(ISD.ANY_EXTEND_VECTOR_INREG, loc, type, inOp);
		case ISD.SIGN_EXTEND:
			return mDAG.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, type, inOp);
		case ISD.ZERO_EXTEND:
			return mDAG.GetNode(ISD.ZERO_EXTEND_VECTOR_INREG, loc, type, inOp);
		default:
			Runtime.FatalError("Extend legalization on extend operation!");
		}
	}

	SDValue WidenVecOpCMP(SDNode n)
	{
		SDLoc loc = n;
		let opVT = n[0].Type;
		let resVT = n.GetType(0);
		var lhs = GetWidenedVector(n[0]);
		var rhs = GetWidenedVector(n[1]);
		// 1. EXTRACT_SUBVECTOR
		// 2. SIGN_EXTEND/ZERO_EXTEND
		// 3. CMP
		lhs = mDAG.GetExtractSubvector(loc, opVT, lhs, 0);
		rhs = mDAG.GetExtractSubvector(loc, opVT, rhs, 0);
		// At this point the result type is guaranteed to be valid, so we can use it
		// as the operand type by extending it appropriately
		int32 extendOpcode = (n.mOpcode == ISD.SCMP) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
		lhs = mDAG.GetNode(extendOpcode, loc, resVT, lhs);
		rhs = mDAG.GetNode(extendOpcode, loc, resVT, rhs);
		return mDAG.GetNode(n.mOpcode, loc, resVT, lhs, rhs);
	}

	SDValue WidenVecOpUnrollVectorOp(SDNode n) => mDAG.UnrollVectorOp(n);

	SDValue WidenVecOpISFPCLASS(SDNode n)
	{
		SDLoc loc = n;
		let resultVT = n.GetType(0);
		let test = n[1];
		let wideArg = GetWidenedVector(n[0]);
		// Process this node similarly to SETCC.
		var wideResultVT = GetSetCCResultType(wideArg.Type);
		if (resultVT.Scalar == MVT.i1)
			wideResultVT = EVT.Vector(MVT.i1, wideResultVT.Count, wideResultVT.IsScalableVector);
		let wideNode = mDAG.GetNode(ISD.IS_FPCLASS, loc, wideResultVT, SDValue[?](wideArg, test), n.mFlags);
		// Extract the needed results from the result vector.
		let resVT = EVT.Vector(wideResultVT.Scalar, resultVT.Count, resultVT.IsScalableVector);
		let cc = mDAG.GetExtractSubvector(loc, resVT, wideNode, 0);
		let opVT = n[0].Type;
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(opVT));
		return mDAG.GetNode(extendCode, loc, resultVT, cc);
	}

	SDValue WidenVecOpConvert(SDNode n)
	{
		// Since the result is legal and the input is illegal.
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		SDLoc loc = n;
		var inOp = n[n.IsStrictFPOpcode ? 1 : 0];
		inOp = GetWidenedVector(inOp);
		let inVT = inOp.Type;
		int32 opcode = n.mOpcode;
		// See if a widened result type would be legal, if so widen the node.
		// FIXME: This isn't safe for StrictFP. Other optimization here is needed.
		let wideVT = EVT.Vector(eltVT, inVT.Count, inVT.IsScalableVector);
		if (mTLI.IsTypeLegal(wideVT) && !n.IsStrictFPOpcode)
		{
			SDValue res = default;
			if (n.IsStrictFPOpcode)
			{
				if (opcode == ISD.STRICT_FP_ROUND)
					res = mDAG.GetNode(opcode, loc, mDAG.GetVTList(wideVT, MVT.Other), SDValue[?](n[0], inOp, n[2]));
				else
					res = mDAG.GetNode(opcode, loc, mDAG.GetVTList(wideVT, MVT.Other), SDValue[?](n[0], inOp));
				// Legalize the chain result - switch anything that used the old chain to
				// use the new one.
				ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
			}
			else
			{
				if (opcode == ISD.FP_ROUND)
					res = mDAG.GetNode(opcode, loc, wideVT, inOp, n[1]);
				else
					res = mDAG.GetNode(opcode, loc, wideVT, inOp);
			}
			return mDAG.GetExtractSubvector(loc, type, res, 0);
		}
		let inEltVT = inVT.Scalar;
		// Unroll the convert into some scalar code and create a nasty build vector.
		let numElts = type.Count;
		let ops = scope List<SDValue>()..Resize(numElts);
		if (n.IsStrictFPOpcode)
		{
			let newOps = scope List<SDValue>(n.Operands);
			let opChains = scope List<SDValue>();
			for (int i = 0; i < numElts; i++)
			{
				newOps[1] = mDAG.GetExtractVectorElt(loc, inEltVT, inOp, i);
				ops[i] = mDAG.GetNode(opcode, loc, mDAG.GetVTList(eltVT, MVT.Other), newOps);
				opChains.Add(ops[i].GetValue(1));
			}
			let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, opChains);
			ReplaceValueWith(SDValue(n, 1), newChain);
		}
		else
		{
			for (int i = 0; i < numElts; i++)
				ops[i] = mDAG.GetNode(opcode, loc, eltVT, mDAG.GetExtractVectorElt(loc, inEltVT, inOp, i));
		}
		return mDAG.GetBuildVector(type, loc, ops);
	}

	SDValue WidenVecOpFPTOXINTSAT(SDNode n)
	{
		let dstVT = n.GetType(0);
		let src = GetWidenedVector(n[0]);
		let srcVT = src.Type;
		let wideNumElts = srcVT.Count;
		SDLoc loc = n;
		// See if a widened result type would be legal, if so widen the node.
		let wideDstVT = EVT.Vector(dstVT.Scalar, wideNumElts);
		if (mTLI.IsTypeLegal(wideDstVT))
		{
			let res = mDAG.GetNode(n.mOpcode, loc, wideDstVT, src, n[1]);
			return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, dstVT, res, mDAG.GetConstant(0, loc, mTLI.GetVectorIdxTy(mDAG.mDataLayout)));
		}
		// Give up and unroll.
		return mDAG.UnrollVectorOp(n);
	}

	SDValue WidenVecOpBITCAST(SDNode n)
	{
		let type = n.GetType(0);
		let inOp = GetWidenedVector(n[0]);
		let inWidenVT = inOp.Type;
		SDLoc loc = n;
		// Check if we can convert between two legal vector types and extract.
		let inWidenSize = inWidenVT.Bits;
		let size = type.Bits;
		// x86mmx is not an acceptable vector element type, so don't try.
		if (!type.IsVector && (type != MVT.x86mmx) && (inWidenVT.SizeFactor(type) != 0))
		{
			int newNumElts = inWidenVT.SizeFactor(type);
			let newVT = EVT.Vector(type, newNumElts, inWidenVT.IsScalableVector);
			if (mTLI.IsTypeLegal(newVT))
			{
				let bitOp = mDAG.GetNode(ISD.BITCAST, loc, newVT, inOp);
				return mDAG.GetExtractVectorElt(loc, type, bitOp, 0);
			}
		}
		// Handle a case like bitcast v12i8 -> v3i32. Normally that would get widened
		// to v16i8 -> v4i32, but for a target where v3i32 is legal but v12i8 is not,
		// we end up here. Handling the case here with EXTRACT_SUBVECTOR avoids
		// having to copy via memory.
		if (type.IsVector)
		{
			let eltVT = type.Scalar;
			int eltSize = eltVT.Bits;
			if (inWidenSize % eltSize == 0)
			{
				let newNumElts = (inWidenVT.Count * inWidenVT.ScalarBits / eltSize);
				let newVT = EVT.Vector(eltVT, newNumElts);
				if (mTLI.IsTypeLegal(newVT))
				{
					let bitOp = mDAG.GetNode(ISD.BITCAST, loc, newVT, inOp);
					return mDAG.GetExtractSubvector(loc, type, bitOp, 0);
				}
			}
		}
		return CreateStackStoreLoad(inOp, type);
	}

	/// Vectors with sizes that are not powers of 2 need to be widened to the
	/// next largest power of 2. For example, we may get a vector of 3 32-bit
	/// integers or of 6 16-bit integers, both of which have to be widened to a
	/// 128-bit vector.
	SDValue WidenVecOpFAKEUSE(SDNode n)
	{
		let widenedOp = GetWidenedVector(n[1]);
		return mDAG.GetNode(ISD.FAKE_USE, SDLoc(), MVT.Other, n[0], widenedOp);
	}

	SDValue WidenVecOpCONCATVECTORS(SDNode n)
	{
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		let inVT = n[0].Type;
		SDLoc loc = n;
		// If the widen width for this operand is the same as the width of the concat
		// and all but the first operand is undef, just use the widened operand.
		let numOperands = n.NumOperands;
		if (type == mTLI.GetTypeToTransformTo(inVT))
		{
			int i = 0;
			for (i = 1; i < numOperands; i++)
			{
				if (!n[i].IsUndef)
					break;
			}
			if (i == numOperands)
				return GetWidenedVector(n[0]);
		}
		// Otherwise, fall back to a nasty build vector.
		let numElts = type.Count;
		let ops = scope List<SDValue>()..Resize(numElts);
		let numInElts = inVT.Count;
		int idx = 0;
		for (int i = 0; i < numOperands; i++)
		{
			var inOp = n[i];
			inOp = GetWidenedVector(inOp);
			for (int j = 0; j < numInElts; j++)
				ops[idx++] = mDAG.GetExtractVectorElt(loc, eltVT, inOp, j);
		}
		return mDAG.GetBuildVector(type, loc, ops);
	}

	SDValue WidenVecOpINSERTSUBVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		var subVec = n[1];
		let inVec = n[0];
		let origVT = subVec.Type;
		subVec = GetWidenedVector(subVec);
		let subVT = subVec.Type;
		// Whether or not all the elements of the widened SubVec will be inserted into
		// valid indices of VT.
		var indicesValid = false;
		// If we statically know that VT can fit SubVT, the indices are valid.
		if (type.KnownBitsGE(subVT))
			indicesValid = true;
		else if (type.IsScalableVector && subVT.IsFixedLengthVector)
		{
			// Otherwise, if we're inserting a fixed vector into a scalable vector and
			// we know the minimum vscale we can work out if it's valid ourselves.
			let vScaleMin = (int)ValueTracking.GetVScaleRange(mDAG.Source, 64).UnsignedMin.ZExtValue;
			if (type.Bits * vScaleMin >= subVT.Bits)
				indicesValid = true;
		}
		if (!indicesValid)
			Runtime.FatalError("Don't know how to widen the operands for INSERT_SUBVECTOR");
		SDLoc loc = n;
		// We need to make sure that the indices are still valid, otherwise we might
		// widen what was previously well-defined to something undefined.
		if (inVec.IsUndef && (n.GetConstantOperand(2) == 0))
			return mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, inVec, subVec, n[2]);
		if (origVT.IsScalableVector)
		{
			// When the widened types match, overwriting the start of a vector is
			// effectively a merge operation that can be implement as a vselect.
			if ((subVT == type) && (n.GetConstantOperand(2) == 0))
			{
				let mask = mDAG.GetMaskFromElementCount(loc, type, origVT.Count, origVT.IsScalableVector);
				return mDAG.GetNode(ISD.VSELECT, loc, type, mask, subVec, inVec);
			}
			// Fallback to inserting through memory.
			let alignment = mDAG.GetReducedAlign(type, false);
			let stackPtr = mDAG.CreateStackTemporary(type.StoreSize, alignment);
			let mf = mDAG.mMF;
			let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
			let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
			let storeMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
			let loadMMO = mDAG.mMF.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, MachineMemOperand.TypeOf(.BeforeOrAfterPointer), alignment);
			// Write out the vector being inserting into.
			var ch = mDAG.GetStore(mDAG.EntryNode, loc, inVec, stackPtr, storeMMO);
			// Build a mask to match the length of the sub-vector.
			let mask = mDAG.GetMaskFromElementCount(loc, subVT, origVT.Count, origVT.IsScalableVector);
			// Overwrite the sub-vector at the required offset.
			let subVecPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, type, origVT, n[2]);
			ch = mDAG.GetMaskedStore(ch, loc, subVec, subVecPtr, mDAG.GetUndef(subVecPtr.Type), mask, type, storeMMO, MemIndexedMode.Unindexed,
				LoadExtType.NonExtLoad != 0);
			// Read back the result.
			return mDAG.GetLoad(type, loc, ch, stackPtr, loadMMO);
		}
		// If the operands can't be widened legally, just replace the INSERT_SUBVECTOR
		// with a series of INSERT_VECTOR_ELT
		int idx = (int)n.GetConstantOperand(2);
		var insertElt = inVec;
		let e = origVT.Count;
		for (int i = 0; i != e; i++)
		{
			let extractElt = mDAG.GetExtractVectorElt(loc, type.Scalar, subVec, i);
			insertElt = mDAG.GetInsertVectorElt(loc, insertElt, extractElt, i + idx);
		}
		return insertElt;
	}

	SDValue WidenVecOpEXTRACTSUBVECTOR(SDNode n)
	{
		let inOp = GetWidenedVector(n[0]);
		return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, n.GetType(0), inOp, n[1]);
	}

	SDValue WidenVecOpEXTRACTVECTORELT(SDNode n)
	{
		let inOp = GetWidenedVector(n[0]);
		return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, n, n.GetType(0), inOp, n[1]);
	}

	SDValue WidenVecOpEXTENDVECTORINREG(SDNode n)
	{
		let inOp = GetWidenedVector(n[0]);
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0), inOp);
	}

	SDValue WidenVecOpSTORE(SDNode n)
	{
		// We have to widen the value, but we want only to store the original
		// vector type.
		let st = (StoreSDNode)n;
		if (!st.mMemoryVT.Scalar.IsByteSized)
			return mTLI.ScalarizeVectorStore(st, mDAG);
		if (st.IsTruncatingStore)
			return mTLI.ScalarizeVectorStore(st, mDAG);
		// Generate a vector-predicated store if it is custom/legal on the target.
		// To avoid possible recursion, only do this if the widened mask type is
		// legal.
		// FIXME: Not all targets may support EVL in VP_STORE. These will have been
		// removed from the IR by the ExpandVectorPredication pass but we're
		// reintroducing them here.
		var stVal = st.Val;
		let stVT = stVal.Type;
		let wideVT = mTLI.GetTypeToTransformTo(stVT);
		let wideMaskVT = GetSetCCResultType(wideVT);
		if (mTLI.IsOperationLegalOrCustom(ISD.VP_STORE, wideVT) && mTLI.IsTypeLegal(wideMaskVT))
		{
			// Widen the value.
			SDLoc loc = n;
			stVal = GetWidenedVector(stVal);
			let mask = mDAG.GetAllOnesConstant(loc, wideMaskVT);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, stVT.Count, stVT.IsScalableVector);
			return mDAG.GetStoreVP(st.Chain, loc, stVal, st.BasePtr, st.Offset, mask, evl, stVT, st.mMMO, st.AddressingMode);
		}
		let stChain = scope List<SDValue>();
		if (GenWidenVectorStores(stChain, st))
		{
			if (stChain.Count == 1)
				return stChain[0];
			return mDAG.GetNode(ISD.TokenFactor, st, MVT.Other, stChain);
		}
		if (stVT.IsVector)
		{
			// If all else fails replace the store with a wide masked store.
			SDLoc loc = n;
			let wideStVal = GetWidenedVector(stVal);
			let mask = mDAG.GetMaskFromElementCount(loc, wideVT, stVT.Count, stVT.IsScalableVector);
			return mDAG.GetMaskedStore(st.Chain, loc, wideStVal, st.BasePtr, st.Offset, mask, st.mMemoryVT, st.mMMO, st.AddressingMode, st.IsTruncatingStore);
		}
		Runtime.FatalError("Unable to widen vector store");
	}

	SDValue WidenVecOpVPSTORE(SDNode n, int opNo)
	{
		let st = (VPLoadStoreSDNode)n;
		var mask = st.Mask;
		var stVal = st.Val;
		SDLoc loc = n;
		if (opNo == 1)
		{
			// Widen the value.
			stVal = GetWidenedVector(stVal);
			// We only handle the case where the mask needs widening to an
			// identically-sized type as the vector inputs.
			mask = GetWidenedVector(mask);
		}
		else
		{
			mask = GetWidenedVector(mask);
			// We only handle the case where the stored value needs widening to an
			// identically-sized type as the mask.
			stVal = GetWidenedVector(stVal);
		}
		return mDAG.GetStoreVP(st.Chain, loc, stVal, st.BasePtr, st.Offset, mask, st.VectorLength, st.mMemoryVT, st.mMMO, st.AddressingMode,
			st.IsTruncatingStore, st.IsCompressingStore);
	}

	SDValue WidenVecOpVPSTRIDEDSTORE(SDNode n, int opNo)
	{
		let sst = (VPLoadStoreSDNode)n;
		var mask = sst.Mask;
		var stVal = sst.Val;
		SDLoc loc = n;
		stVal = GetWidenedVector(stVal);
		mask = GetWidenedVector(mask);
		return mDAG.GetStridedStoreVP(sst.Chain, loc, stVal, sst.BasePtr, sst.Offset, sst.Stride, mask, sst.VectorLength, sst.mMemoryVT,
			sst.mMMO, sst.AddressingMode, sst.IsTruncatingStore, sst.IsCompressingStore);
	}

	SDValue WidenVecOpMSTORE(SDNode n, int opNo)
	{
		let mst = (MaskedStoreSDNode)n;
		var mask = mst.Mask;
		let maskVT = mask.Type;
		var stVal = mst.Val;
		let type = stVal.Type;
		SDLoc loc = n;
		EVT wideVT = default;
		EVT wideMaskVT = default;
		if (opNo == 1)
		{
			// Widen the value.
			stVal = GetWidenedVector(stVal);
			wideVT = stVal.Type;
			wideMaskVT = EVT.Vector(maskVT.Scalar, wideVT.Count, wideVT.IsScalableVector);
		}
		else
		{
			wideMaskVT = mTLI.GetTypeToTransformTo(maskVT);
			let valueVT = stVal.Type;
			wideVT = EVT.Vector(valueVT.Scalar, wideMaskVT.Count, wideMaskVT.IsScalableVector);
		}
		if (mTLI.IsOperationLegalOrCustom(ISD.VP_STORE, wideVT) && mTLI.IsTypeLegal(wideMaskVT))
		{
			mask = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(wideMaskVT), mask, 0);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, type.Count, type.IsScalableVector);
			return mDAG.GetStoreVP(mst.Chain, loc, stVal, mst.BasePtr, mst.Offset, mask, evl, mst.mMemoryVT, mst.mMMO, mst.AddressingMode);
		}
		if (opNo == 1)
		{
			// The mask should be widened as well.
			mask = ModifyToType(mask, wideMaskVT, true);
		}
		else
		{
			// Widen the mask.
			mask = ModifyToType(mask, wideMaskVT, true);
			stVal = ModifyToType(stVal, wideVT);
		}
		return mDAG.GetMaskedStore(mst.Chain, loc, stVal, mst.BasePtr, mst.Offset, mask, mst.mMemoryVT, mst.mMMO, mst.AddressingMode, false,
			mst.IsCompressingStore);
	}

	SDValue WidenVecOpMGATHER(SDNode n, int opNo)
	{
		let mg = (MaskedGatherSDNode)n;
		let dataOp = mg.PassThru;
		let mask = mg.Mask;
		let scale = mg.Scale;
		// Just widen the index. It's allowed to have extra elements.
		let index = GetWidenedVector(mg.Index);
		SDLoc loc = n;
		SDValue[?] ops = .(mg.Chain, dataOp, mask, mg.BasePtr, index, scale);
		let res = mDAG.GetMaskedGather(mg.mTypes, mg.mMemoryVT, loc, ops, mg.mMMO, mg.IndexType, mg.ExtensionType);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		ReplaceValueWith(SDValue(n, 0), res.GetValue(0));
		return default;
	}

	SDValue WidenVecOpMSCATTER(SDNode n, int opNo)
	{
		let msc = (MaskedScatterSDNode)n;
		var dataOp = msc.Val;
		var mask = msc.Mask;
		var index = msc.Index;
		let scale = msc.Scale;
		var wideMemVT = msc.mMemoryVT;
		if (opNo == 1)
		{
			dataOp = GetWidenedVector(dataOp);
			let numElts = dataOp.Type.Count;
			// Widen index.
			let indexVT = index.Type;
			let wideIndexVT = EVT.Vector(indexVT.Scalar, numElts);
			index = ModifyToType(index, wideIndexVT);
			// The mask should be widened as well.
			let maskVT = mask.Type;
			let wideMaskVT = EVT.Vector(maskVT.Scalar, numElts);
			mask = ModifyToType(mask, wideMaskVT, true);
			// Widen the MemoryType
			wideMemVT = EVT.Vector(msc.mMemoryVT.Scalar, numElts);
		}
		else if (opNo == 4)
		{
			// Just widen the index. It's allowed to have extra elements.
			index = GetWidenedVector(index);
		}
		else
			Runtime.FatalError("Can't widen this operand of mscatter");
		SDValue[?] ops = .(msc.Chain, dataOp, mask, msc.BasePtr, index, scale);
		return mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), wideMemVT, n, ops, msc.mMMO, msc.IndexType, msc.IsTruncatingStore);
	}

	SDValue WidenVecOpVPSCATTER(SDNode n, int opNo)
	{
		let vpsc = (VPGatherScatterSDNode)n;
		var dataOp = vpsc.Val;
		var mask = vpsc.Mask;
		var index = vpsc.Index;
		let scale = vpsc.Scale;
		var wideMemVT = vpsc.mMemoryVT;
		if (opNo == 1)
		{
			dataOp = GetWidenedVector(dataOp);
			index = GetWidenedVector(index);
			let wideEC = dataOp.Type.Count;
			mask = GetWidenedMask(mask, wideEC);
			wideMemVT = EVT.Vector(vpsc.mMemoryVT.Scalar, wideEC, dataOp.Type.IsScalableVector);
		}
		else if (opNo == 3)
		{
			// Just widen the index. It's allowed to have extra elements.
			index = GetWidenedVector(index);
		}
		else
			Runtime.FatalError("Can't widen this operand of VP_SCATTER");
		SDValue[?] ops = .(vpsc.Chain, dataOp, vpsc.BasePtr, index, scale, mask, vpsc.VectorLength);
		return mDAG.GetScatterVP(mDAG.GetVTList(MVT.Other), wideMemVT, n, ops, vpsc.mMMO, vpsc.IndexType);
	}

	SDValue WidenVecOpSETCC(SDNode n)
	{
		let inOp0 = GetWidenedVector(n[0]);
		let inOp1 = GetWidenedVector(n[1]);
		SDLoc loc = n;
		let type = n.GetType(0);
		// WARNING: In this code we widen the compare instruction with garbage.
		// This garbage may contain denormal floats which may be slow. Is this a real
		// concern ? Should we zero the unused lanes if this is a float compare ?
		// Get a new SETCC node to compare the newly widened operands.
		// Only some of the compared elements are legal.
		var svt = GetSetCCResultType(inOp0.Type);
		// The result type is legal, if its vXi1, keep vXi1 for the new SETCC.
		if (type.Scalar == MVT.i1)
			svt = EVT.Vector(MVT.i1, svt.Count, svt.IsScalableVector);
		let wideSETCC = mDAG.GetNode(ISD.SETCC, n, svt, inOp0, inOp1, n[2]);
		// Extract the needed results from the result vector.
		let resVT = EVT.Vector(svt.Scalar, type.Count, type.IsScalableVector);
		let cc = mDAG.GetExtractSubvector(loc, resVT, wideSETCC, 0);
		let opVT = n[0].Type;
		let extendCode = TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(opVT));
		return mDAG.GetNode(extendCode, loc, type, cc);
	}

	SDValue WidenVecOpSTRICTFSETCC(SDNode n)
	{
		let chain = n[0];
		let lhs = GetWidenedVector(n[1]);
		let rhs = GetWidenedVector(n[2]);
		let cc = n[3];
		SDLoc loc = n;
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		let tmpEltVT = lhs.Type.Scalar;
		let numElts = type.Count;
		// Unroll into a build vector.
		let scalars = scope List<SDValue>()..Resize(numElts);
		let chains = scope List<SDValue>()..Resize(numElts);
		for (int i = 0; i != numElts; i++)
		{
			let lhsElem = mDAG.GetExtractVectorElt(loc, tmpEltVT, lhs, i);
			let rhsElem = mDAG.GetExtractVectorElt(loc, tmpEltVT, rhs, i);
			scalars[i] = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(MVT.i1, MVT.Other), SDValue[?](chain, lhsElem, rhsElem, cc));
			chains[i] = scalars[i].GetValue(1);
			scalars[i] = mDAG.GetSelect(loc, eltVT, scalars[i], mDAG.GetBoolConstant(true, loc, eltVT, type), mDAG.GetBoolConstant(false, loc,
				eltVT, type));
		}
		let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		ReplaceValueWith(SDValue(n, 1), newChain);
		return mDAG.GetBuildVector(type, loc, scalars);
	}

	static int32 GetExtendForIntVecReduction(int32 opc)
	{
		switch (opc)
		{
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR:
			return ISD.ANY_EXTEND;
		case ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN:
			return ISD.SIGN_EXTEND;
		case ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN:
			return ISD.ZERO_EXTEND;
		default:
			Runtime.FatalError("Expected integer vector reduction");
		}
	}

	SDValue WidenVecOpVECREDUCE(SDNode n)
	{
		SDLoc loc = n;
		var op = GetWidenedVector(n[0]);
		let type = n.GetType(0);
		let origVT = n[0].Type;
		let wideVT = op.Type;
		let elemVT = origVT.Scalar;
		let flags = n.mFlags;
		int32 opc = n.mOpcode;
		int32 baseOpc = SDPattern.GetVecReduceBaseOpcode(opc);
		let neutralElem = mDAG.GetNeutralElement(baseOpc, loc, elemVT, flags);
		// Pad the vector with the neutral element.
		let origElts = origVT.Count;
		let wideElts = wideVT.Count;
		// Generate a vp.reduce_op if it is custom/legal for the target.  This avoids
		// needing to pad the source vector, because the inactive lanes can simply be
		// disabled and not contribute to the result.
		let vpOpcode = ISD.GetVPForBaseOpcode(opc);
		if (vpOpcode.HasValue && mTLI.IsOperationLegalOrCustom(vpOpcode.Value, wideVT))
		{
			var start = neutralElem;
			if (type.IsInteger)
				start = mDAG.GetNode(GetExtendForIntVecReduction(opc), loc, type, start);
			let wideMaskVT = EVT.Vector(MVT.i1, wideVT.Count, wideVT.IsScalableVector);
			let mask = mDAG.GetAllOnesConstant(loc, wideMaskVT);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, origVT.Count, origVT.IsScalableVector);
			return mDAG.GetNode(vpOpcode.Value, loc, type, SDValue[?](start, op, mask, evl), flags);
		}
		if (wideVT.IsScalableVector)
		{
			let gcd = (int)MathExtras.GreatestCommonDivisor((uint64)origElts, (uint64)wideElts);
			let splatVT = EVT.Vector(elemVT, gcd, true);
			let splatNeutral = mDAG.GetSplatVector(splatVT, loc, neutralElem);
			for (var idx = origElts; idx < wideElts; idx = idx + gcd)
				op = mDAG.GetInsertSubvector(loc, op, splatNeutral, idx);
			return mDAG.GetNode(opc, loc, type, op, flags);
		}
		for (int idx = origElts; idx < wideElts; idx++)
			op = mDAG.GetInsertVectorElt(loc, op, neutralElem, idx);
		return mDAG.GetNode(opc, loc, type, op, flags);
	}

	SDValue WidenVecOpVECREDUCESEQ(SDNode n)
	{
		SDLoc loc = n;
		let accOp = n[0];
		let vecOp = n[1];
		var op = GetWidenedVector(vecOp);
		let type = n.GetType(0);
		let origVT = vecOp.Type;
		let wideVT = op.Type;
		let elemVT = origVT.Scalar;
		let flags = n.mFlags;
		int32 opc = n.mOpcode;
		int32 baseOpc = SDPattern.GetVecReduceBaseOpcode(opc);
		let neutralElem = mDAG.GetNeutralElement(baseOpc, loc, elemVT, flags);
		// Pad the vector with the neutral element.
		let origElts = origVT.Count;
		let wideElts = wideVT.Count;
		// Generate a vp.reduce_op if it is custom/legal for the target.  This avoids
		// needing to pad the source vector, because the inactive lanes can simply be
		// disabled and not contribute to the result.
		let vpOpcode = ISD.GetVPForBaseOpcode(opc);
		if (vpOpcode.HasValue && mTLI.IsOperationLegalOrCustom(vpOpcode.Value, wideVT))
		{
			let wideMaskVT = EVT.Vector(MVT.i1, wideVT.Count, wideVT.IsScalableVector);
			let mask = mDAG.GetAllOnesConstant(loc, wideMaskVT);
			let evl = mDAG.GetElementCount(loc, mTLI.VPExplicitVectorLengthTy, origVT.Count, origVT.IsScalableVector);
			return mDAG.GetNode(vpOpcode.Value, loc, type, SDValue[?](accOp, op, mask, evl), flags);
		}
		if (wideVT.IsScalableVector)
		{
			let gcd = (int)MathExtras.GreatestCommonDivisor((uint64)origElts, (uint64)wideElts);
			let splatVT = EVT.Vector(elemVT, gcd, true);
			let splatNeutral = mDAG.GetSplatVector(splatVT, loc, neutralElem);
			for (var idx = origElts; idx < wideElts; idx = idx + gcd)
				op = mDAG.GetInsertSubvector(loc, op, splatNeutral, idx);
			return mDAG.GetNode(opc, loc, type, accOp, op, flags);
		}
		for (int idx = origElts; idx < wideElts; idx++)
			op = mDAG.GetInsertVectorElt(loc, op, neutralElem, idx);
		return mDAG.GetNode(opc, loc, type, accOp, op, flags);
	}

	SDValue WidenVecOpVPREDUCE(SDNode n)
	{
		SDLoc loc = n;
		let op = GetWidenedVector(n[1]);
		let mask = GetWidenedMask(n[2], op.Type.Count);
		return mDAG.GetNode(n.mOpcode, loc, n.GetType(0), SDValue[?](n[0], op, mask, n[3]), n.mFlags);
	}

	SDValue WidenVecOpVSELECT(SDNode n)
	{
		// This only gets called in the case that the left and right inputs and
		// result are of a legal odd vector type, and the condition is illegal i1 of
		// the same odd width that needs widening.
		let type = n.GetType(0);
		let cond = GetWidenedVector(n[0]);
		let leftIn = mDAG.WidenVector(n[1], n);
		let rightIn = mDAG.WidenVector(n[2], n);
		SDLoc loc = n;
		let select = mDAG.GetNode(n.mOpcode, loc, leftIn.Type, cond, leftIn, rightIn);
		return mDAG.GetExtractSubvector(loc, type, select, 0);
	}

	SDValue WidenVecOpVPCttzElements(SDNode n)
	{
		SDLoc loc = n;
		let source = GetWidenedVector(n[0]);
		let srcVT = source.Type;
		let mask = GetWidenedMask(n[1], srcVT.Count);
		return mDAG.GetNode(n.mOpcode, loc, n.GetType(0), SDValue[?](source, mask, n[2]), n.mFlags);
	}

	SDValue WidenVecOpVECTORFINDLASTACTIVE(SDNode n)
	{
		SDLoc loc = n;
		let mask = n[0];
		let origMaskVT = mask.Type;
		var wideMask = GetWidenedVector(mask);
		let wideMaskVT = wideMask.Type;
		// Pad the mask with zeros to ensure inactive lanes don't affect the result.
		let origElts = origMaskVT.Count;
		let wideElts = wideMaskVT.Count;
		if (origElts != wideElts)
		{
			let zeroMask = mDAG.GetConstant(0, loc, wideMaskVT);
			wideMask = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, wideMaskVT, zeroMask, mask, mDAG.GetVectorIdxConstant(0, loc));
		}
		return mDAG.GetNode(ISD.VECTOR_FIND_LAST_ACTIVE, loc, n.GetType(0), wideMask);
	}

	/// Vector Widening Utilities
	/// Utility function to find the type to chop up a widen vector for load/store
	///  TLI:       Target lowering used to determine legal types.
	///  Width:     Width left need to load/store.
	///  WidenVT:   The widen vector type to load to/store from
	///  Align:     If 0, don't allow use of a wider type
	///  WidenEx:   If Align is not 0, the amount additional we can load/store from.
	static EVT? FindMemType(SelectionDAG dag, TargetLowering tli, int width, EVT widenVT, int align = 0, int widenEx = 0)
	{
		let widenEltVT = widenVT.Scalar;
		let scalable = widenVT.IsScalableVector;
		int widenWidth = widenVT.Bits;
		int widenEltWidth = widenEltVT.Bits;
		int alignInBits = align * 8;
		var retVT = widenEltVT;
		// Don't bother looking for an integer type if the vector is scalable, skip
		// to vector types.
		if (!scalable)
		{
			// If we have one element to load/store, return it.
			if (width == widenEltWidth)
				return retVT;
			// See if there is larger legal integer than the element type to load/store.
			for (let memVT in MVTRange.Integers.Reversed)
			{
				int memVTWidth = memVT.Bits;
				if (memVT.Bits <= widenEltWidth)
					break;
				let action = tli.GetTypeAction(memVT);
				if (((action == .Legal) || (action == .PromoteInteger)) && ((widenWidth % memVTWidth) == 0) &&
					MathExtras.IsPowerOf2((uint32)(widenWidth / memVTWidth)) && ((memVTWidth <= width) || ((align != 0) && (memVTWidth <= alignInBits) &&
					(memVTWidth <= (width + widenEx)))))
				{
					if (memVTWidth == widenWidth)
						return memVT;
					retVT = memVT;
					break;
				}
			}
		}
		// See if there is a larger vector type to load/store that has the same vector
		// element type and is evenly divisible with the WidenVT.
		for (let memVT in MVTRange.Vectors.Reversed)
		{
			// Skip vector MVTs which don't match the scalable property of WidenVT.
			if (scalable != memVT.IsScalableVector)
				continue;
			int memVTWidth = memVT.Bits;
			let action = tli.GetTypeAction(memVT);
			if (((action == .Legal) || (action == .PromoteInteger)) && (widenEltVT == memVT.Scalar) &&
				((widenWidth % memVTWidth) == 0) && MathExtras.IsPowerOf2((uint32)(widenWidth / memVTWidth)) && ((memVTWidth <= width) || ((align != 0) &&
				(memVTWidth <= alignInBits) && (memVTWidth <= (width + widenEx)))))
			{
				if ((retVT.Bits < memVTWidth) || (memVT == widenVT))
					return memVT;
			}
		}
		// Using element-wise loads and stores for widening operations is not
		// supported for scalable vectors
		if (scalable)
			return null;
		return retVT;
	}

	/// Builds a vector type from scalar loads
	///  VecTy: Resulting Vector type
	///  LDOps: Load operators to build a vector type
	///  [Start,End) the list of loads to use.
	static SDValue BuildVectorFromScalar(SelectionDAG dag, EVT vecTy, List<SDValue> ldOps, int start, int end)
	{
		SDLoc loc = ldOps[start];
		var ldTy = ldOps[start].Type;
		int width = vecTy.Bits;
		int numElts = width / ldTy.Bits;
		var newVecVT = EVT.Vector(ldTy, numElts);
		int idx = 1;
		var vecOp = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, newVecVT, ldOps[start]);
		for (int i = start + 1; i != end; i++)
		{
			let newLdTy = ldOps[i].Type;
			if (newLdTy != ldTy)
			{
				numElts = width / newLdTy.Bits;
				newVecVT = EVT.Vector(newLdTy, numElts);
				vecOp = dag.GetNode(ISD.BITCAST, loc, newVecVT, vecOp);
				// Readjust position and vector position based on new load type.
				idx = idx * ldTy.Bits / newLdTy.Bits;
				ldTy = newLdTy;
			}
			vecOp = dag.GetInsertVectorElt(loc, vecOp, ldOps[i], idx++);
		}
		return dag.GetNode(ISD.BITCAST, loc, vecTy, vecOp);
	}

	SDValue GenWidenVectorLoads(List<SDValue> ldChain, LoadSDNode ld)
	{
		// The strategy assumes that we can efficiently load power-of-two widths.
		// The routine chops the vector into the largest vector loads with the same
		// element type or scalar loads and then recombines it to the widen vector
		// type.
		let widenVT = mTLI.GetTypeToTransformTo(ld.GetType(0));
		let ldVT = ld.mMemoryVT;
		SDLoc loc = ld;
		// Load information
		let chain = ld.Chain;
		var basePtr = ld.BasePtr;
		let mmoFlags = ld.mMMO.mFlags;
		let aaInfo = ld.AAInfo;
		let ldWidth = ldVT.Bits;
		let widenWidth = widenVT.Bits;
		let widthDiff = widenWidth - ldWidth;
		// Allow wider loads if they are sufficiently aligned to avoid memory faults
		// and if the original load is simple.
		int ldAlign = (!ld.IsSimple || ldVT.IsScalableVector) ? 0 : (int)ld.Align;
		// Find the vector type that can load from.
		let firstVT = FindMemType(mDAG, mTLI, ldWidth, widenVT, ldAlign, widthDiff);
		if (!firstVT.HasValue)
			return default;
		let memVTs = scope List<EVT>();
		let firstVTWidth = firstVT.Value.Bits;
		// Unless we're able to load in one instruction we must work out how to load
		// the remainder.
		if (!(ldWidth <= firstVTWidth))
		{
			var newVT = firstVT;
			var remainingWidth = ldWidth;
			var newVTWidth = firstVTWidth;
			repeat
			{
				remainingWidth -= newVTWidth;
				if ((remainingWidth < newVTWidth))
				{
					// The current type we are using is too large. Find a better size.
					newVT = FindMemType(mDAG, mTLI, remainingWidth, widenVT, ldAlign, widthDiff);
					if (!newVT.HasValue)
						return default;
					newVTWidth = newVT.Value.Bits;
				}
				memVTs.Add(newVT.Value);
			}
			while ((remainingWidth > newVTWidth));
		}
		var ldOp = mDAG.GetLoad(firstVT.Value, loc, chain, basePtr, ld.PointerInfo, ld.BaseAlign, mmoFlags, aaInfo);
		ldChain.Add(ldOp.GetValue(1));
		// Check if we can load the element with one instruction.
		if (memVTs.IsEmpty)
		{
			if (!firstVT.Value.IsVector)
			{
				int numElts = widenWidth / firstVTWidth;
				let newVecVT = EVT.Vector(firstVT.Value, numElts);
				let vecOp = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, newVecVT, ldOp);
				return mDAG.GetNode(ISD.BITCAST, loc, widenVT, vecOp);
			}
			if (firstVT == widenVT)
				return ldOp;
			// TODO: We don't currently have any tests that exercise this code path.
			int numConcat = widenWidth / firstVTWidth;
			let concatOps = scope List<SDValue>()..Resize(numConcat);
			let undefVal = mDAG.GetUndef(firstVT.Value);
			concatOps[0] = ldOp;
			for (int i = 1; i != numConcat; i++)
				concatOps[i] = undefVal;
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, concatOps);
		}
		// Load vector by using multiple loads from largest vector to scalar.
		let ldOps = scope List<SDValue>();
		ldOps.Add(ldOp);
		uint64 scaledOffset = 0;
		var mpi = ld.PointerInfo;
		// First incremement past the first load.
		IncrementPointer((LoadSDNode)ldOp.mNode, firstVT.Value, ref mpi, ref basePtr, &scaledOffset);
		for (let memVT in memVTs)
		{
			uint64 newAlign = (scaledOffset == 0) ? ld.BaseAlign : MathExtras.CommonAlignment(ld.Align, scaledOffset);
			var l = mDAG.GetLoad(memVT, loc, chain, basePtr, mpi, newAlign, mmoFlags, aaInfo);
			ldOps.Add(l);
			ldChain.Add(l.GetValue(1));
			IncrementPointer((LoadSDNode)l.mNode, memVT, ref mpi, ref basePtr, &scaledOffset);
		}
		// Build the vector from the load operations.
		let end = ldOps.Count;
		if (!ldOps[0].Type.IsVector)
			return BuildVectorFromScalar(mDAG, widenVT, ldOps, 0, end);
		// If the load contains vectors, build the vector using concat vector.
		// All of the vectors used to load are power-of-2, and the scalar loads can be
		// combined to make a power-of-2 vector.
		let concatOps = scope List<SDValue>()..Resize(end);
		int i = end - 1;
		var idx = end;
		var ldTy = ldOps[i].Type;
		// First, combine the scalar loads to a vector.
		if (!ldTy.IsVector)
		{
			i--;
			for (; i >= 0; i--)
			{
				ldTy = ldOps[i].Type;
				if (ldTy.IsVector)
					break;
			}
			concatOps[--idx] = BuildVectorFromScalar(mDAG, ldTy, ldOps, i + 1, end);
		}
		concatOps[--idx] = ldOps[i];
		i--;
		for (; i >= 0; i--)
		{
			let newLdTy = ldOps[i].Type;
			if (newLdTy != ldTy)
			{
				// Create a larger vector.
				let ldTySize = ldTy.Bits;
				let newLdTySize = newLdTy.Bits;
				int numOps = newLdTySize / ldTySize;
				let widenOps = scope List<SDValue>()..Resize(numOps);
				int j = 0;
				for (; j != (end - idx); j++)
					widenOps[j] = concatOps[idx + j];
				for (; j != numOps; j++)
					widenOps[j] = mDAG.GetUndef(ldTy);
				concatOps[end - 1] = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, newLdTy, widenOps);
				idx = end - 1;
				ldTy = newLdTy;
			}
			concatOps[--idx] = ldOps[i];
		}
		if (widenWidth == ldTy.Bits * (end - idx))
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, Span<SDValue>(&concatOps[idx], end - idx));
		// We need to fill the rest with undefs to build the vector.
		int numOps = widenWidth / ldTy.Bits;
		let widenOps = scope List<SDValue>()..Resize(numOps);
		let undefVal = mDAG.GetUndef(ldTy);
		{
			int i = 0;
			for (; i != (end - idx); i++)
				widenOps[i] = concatOps[idx + i];
			for (; i != numOps; i++)
				widenOps[i] = undefVal;
		}
		return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, widenVT, widenOps);
	}

	SDValue GenWidenVectorExtLoads(List<SDValue> ldChain, LoadSDNode ld, LoadExtType extType)
	{
		// For extension loads, it may not be more efficient to chop up the vector
		// and then extend it. Instead, we unroll the load and build a new vector.
		let widenVT = mTLI.GetTypeToTransformTo(ld.GetType(0));
		let ldVT = ld.mMemoryVT;
		SDLoc loc = ld;
		// Load information
		let chain = ld.Chain;
		let basePtr = ld.BasePtr;
		let mmoFlags = ld.mMMO.mFlags;
		let aaInfo = ld.AAInfo;
		if (ldVT.IsScalableVector)
			return default;
		let eltVT = widenVT.Scalar;
		let ldEltVT = ldVT.Scalar;
		let numElts = ldVT.Count;
		// Load each element and widen.
		let widenNumElts = widenVT.Count;
		let ops = scope List<SDValue>()..Resize(widenNumElts);
		int increment = ldEltVT.Bits / 8;
		ops[0] = mDAG.GetExtLoad(extType, loc, eltVT, chain, basePtr, ld.PointerInfo, ldEltVT, ld.BaseAlign, mmoFlags, aaInfo);
		ldChain.Add(ops[0].GetValue(1));
		int i = 0;
		var offset = increment;
		for (i = 1; i < numElts; i++, offset += increment)
		{
			let newBasePtr = mDAG.GetObjectPtrOffset(loc, basePtr, (uint64)offset);
			ops[i] = mDAG.GetExtLoad(extType, loc, eltVT, chain, newBasePtr, ld.PointerInfo.WithOffset(offset), ldEltVT, ld.BaseAlign, mmoFlags, aaInfo);
			ldChain.Add(ops[i].GetValue(1));
		}
		// Fill the rest with undefs.
		let undefVal = mDAG.GetUndef(eltVT);
		for (; i != widenNumElts; i++)
			ops[i] = undefVal;
		return mDAG.GetBuildVector(widenVT, loc, ops);
	}

	bool GenWidenVectorStores(List<SDValue> stChain, StoreSDNode st)
	{
		// The strategy assumes that we can efficiently store power-of-two widths.
		// The routine chops the vector into the largest vector stores with the same
		// element type or scalar stores.
		let chain = st.Chain;
		var basePtr = st.BasePtr;
		let mmoFlags = st.mMMO.mFlags;
		let aaInfo = st.AAInfo;
		let valOp = GetWidenedVector(st.Val);
		SDLoc loc = st;
		let stVT = st.mMemoryVT;
		var stWidth = stVT.Bits;
		let valVT = valOp.Type;
		let valWidth = valVT.Bits;
		let valEltVT = valVT.Scalar;
		int valEltWidth = valEltVT.Bits;
		int idx = 0;
		// current index to store
		var mpi = st.PointerInfo;
		uint64 scaledOffset = 0;
		// A breakdown of how to widen this vector store. Each element of the vector
		// is a memory VT combined with the number of times it is to be stored to,
		// e,g., v5i32 -> {{v2i32,2},{i32,1}}
		let memVTs = scope List<(EVT, int)>();
		while ((stWidth != 0))
		{
			// Find the largest vector type we can store with.
			let newVT = FindMemType(mDAG, mTLI, stWidth, valVT);
			if (!newVT.HasValue)
				return false;
			memVTs.Add((newVT.Value, 0));
			let newVTWidth = newVT.Value.Bits;
			repeat
			{
				stWidth -= newVTWidth;
				memVTs.Back.1++;
			}
			while ((stWidth != 0) && (stWidth >= newVTWidth));
		}
		for (let pair in memVTs)
		{
			let newVT = pair.0;
			var count = pair.1;
			let newVTWidth = newVT.Bits;
			if (newVT.IsVector)
			{
				let numVTElts = newVT.Count;
				repeat
				{
					uint64 newAlign = (scaledOffset == 0) ? st.BaseAlign : MathExtras.CommonAlignment(st.Align, scaledOffset);
					let eOp = mDAG.GetExtractSubvector(loc, newVT, valOp, idx);
					var partStore = mDAG.GetStore(chain, loc, eOp, basePtr, mpi, newAlign, mmoFlags, aaInfo);
					stChain.Add(partStore);
					idx += numVTElts;
					IncrementPointer((StoreSDNode)partStore.mNode, newVT, ref mpi, ref basePtr, &scaledOffset);
				}
				while (--count != 0);
			}
			else
			{
				// Cast the vector to the scalar type we can store.
				int numElts = valWidth / newVTWidth;
				let newVecVT = EVT.Vector(newVT, numElts);
				let vecOp = mDAG.GetNode(ISD.BITCAST, loc, newVecVT, valOp);
				// Readjust index position based on new vector type.
				idx = (idx * valEltWidth) / newVTWidth;
				repeat
				{
					let eOp = mDAG.GetExtractVectorElt(loc, newVT, vecOp, idx++);
					var partStore = mDAG.GetStore(chain, loc, eOp, basePtr, mpi, st.BaseAlign, mmoFlags, aaInfo);
					stChain.Add(partStore);
					IncrementPointer((StoreSDNode)partStore.mNode, newVT, ref mpi, ref basePtr);
				}
				while (--count != 0);
				// Restore index back to be relative to the original widen element type.
				idx = (idx * newVTWidth) / valEltWidth;
			}
		}
		return true;
	}

	/// Modifies a vector input (widen or narrows) to a vector of NVT.  The
	/// input vector must have the same element type as NVT.
	/// FillWithZeroes specifies that the vector should be widened with zeroes.
	SDValue ModifyToType(SDValue inOp, EVT nvt, bool fillWithZeroes = false)
	{
		// Note that InOp might have been widened so it might already have
		// the right width or it might need be narrowed.
		let inVT = inOp.Type;
		SDLoc loc = inOp;
		// Check if InOp already has the right width.
		if (inVT == nvt)
			return inOp;
		let inEC = inVT.Count;
		let widenEC = nvt.Count;
		if ((inVT.IsScalableVector == nvt.IsScalableVector) && (widenEC % inEC == 0))
		{
			let numConcat = widenEC / inEC;
			let ops = scope List<SDValue>()..Resize(numConcat);
			let fillVal = fillWithZeroes ? mDAG.GetConstant(0, loc, inVT) : mDAG.GetUndef(inVT);
			ops[0] = inOp;
			for (int i = 1; i != numConcat; i++)
				ops[i] = fillVal;
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, nvt, ops);
		}
		if ((inVT.IsScalableVector == nvt.IsScalableVector) && (inEC % widenEC == 0))
			return mDAG.GetExtractSubvector(loc, nvt, inOp, 0);
		let inNumElts = inEC;
		let widenNumElts = widenEC;
		// Fall back to extract and build (+ mask, if padding with zeros).
		let ops = scope List<SDValue>()..Resize(widenNumElts);
		let eltVT = nvt.Scalar;
		let minNumElts = Math.Min(widenNumElts, inNumElts);
		int idx = 0;
		for (idx = 0; idx < minNumElts; idx++)
			ops[idx] = mDAG.GetExtractVectorElt(loc, eltVT, inOp, idx);
		let undefVal = mDAG.GetUndef(eltVT);
		for (; idx < widenNumElts; idx++)
			ops[idx] = undefVal;
		let widened = mDAG.GetBuildVector(nvt, loc, ops);
		if (!fillWithZeroes)
			return widened;
		let maskOps = scope List<SDValue>();
		for (int extra = minNumElts; extra > 0; extra--)
			maskOps.Add(mDAG.GetAllOnesConstant(loc, eltVT));
		for (int extra = widenNumElts - minNumElts; extra > 0; extra--)
			maskOps.Add(mDAG.GetConstant(0, loc, eltVT));
		return mDAG.GetNode(ISD.AND, loc, nvt, widened, mDAG.GetBuildVector(nvt, loc, maskOps));
	}
}
