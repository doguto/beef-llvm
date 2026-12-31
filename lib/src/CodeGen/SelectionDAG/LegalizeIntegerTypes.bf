// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeIntegerTypes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension DAGTypeLegalizer
{
	///  Integer Result Promotion
	/// PromoteIntegerResult - This method is called when a result of a node is
	/// found to be in need of promotion to a larger type.  At this point, the node
	/// may also have invalid operands or may have other results that need
	/// expansion, we just know that (at least) one result needs promotion.
	void PromoteIntegerResult(SDNode n, int resNo)
	{
		SDValue res = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		case ISD.MERGE_VALUES:
			res = PromoteIntResMERGEVALUES(n, resNo);
		case ISD.AssertSext:
			res = PromoteIntResAssertSext(n);
		case ISD.AssertZext:
			res = PromoteIntResAssertZext(n);
		case ISD.BITCAST:
			res = PromoteIntResBITCAST(n);
		case ISD.VP_BITREVERSE, ISD.BITREVERSE:
			res = PromoteIntResBITREVERSE(n);
		case ISD.VP_BSWAP, ISD.BSWAP:
			res = PromoteIntResBSWAP(n);
		case ISD.BUILD_PAIR:
			res = PromoteIntResBUILDPAIR(n);
		case ISD.Constant:
			res = PromoteIntResConstant(n);
		case ISD.VP_CTLZ_ZERO_UNDEF, ISD.VP_CTLZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTLZ:
			res = PromoteIntResCTLZ(n);
		case ISD.CTLS:
			res = PromoteIntResCTLS(n);
		case ISD.PARITY, ISD.VP_CTPOP, ISD.CTPOP:
			res = PromoteIntResCTPOPPARITY(n);
		case ISD.VP_CTTZ_ZERO_UNDEF, ISD.VP_CTTZ, ISD.CTTZ_ZERO_UNDEF, ISD.CTTZ:
			res = PromoteIntResCTTZ(n);
		case ISD.VP_CTTZ_ELTS_ZERO_UNDEF, ISD.VP_CTTZ_ELTS:
			res = PromoteIntResVPCttzElements(n);
		case ISD.EXTRACT_VECTOR_ELT:
			res = PromoteIntResEXTRACTVECTORELT(n);
		case ISD.LOAD:
			res = PromoteIntResLOAD((LoadSDNode)n);
		case ISD.VP_LOAD:
			res = PromoteIntResVPLOAD((VPLoadStoreSDNode)n);
		case ISD.MLOAD:
			res = PromoteIntResMLOAD((MaskedLoadSDNode)n);
		case ISD.MGATHER:
			res = PromoteIntResMGATHER((MaskedGatherSDNode)n);
		case ISD.VECTOR_COMPRESS:
			res = PromoteIntResVECTORCOMPRESS(n);
		case ISD.SELECT, ISD.VSELECT, ISD.VP_SELECT, ISD.VP_MERGE:
			res = PromoteIntResSelect(n);
		case ISD.SELECT_CC:
			res = PromoteIntResSELECTCC(n);
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.SETCC:
			res = PromoteIntResSETCC(n);
		case ISD.SMIN, ISD.SMAX:
			res = PromoteIntResSExtIntBinOp(n);
		case ISD.UMIN, ISD.UMAX:
			res = PromoteIntResUMINUMAX(n);
		case ISD.SHL, ISD.VP_SHL:
			res = PromoteIntResSHL(n);
		case ISD.SIGN_EXTEND_INREG:
			res = PromoteIntResSIGNEXTENDINREG(n);
		case ISD.SRA, ISD.VP_SRA:
			res = PromoteIntResSRA(n);
		case ISD.SRL, ISD.VP_SRL:
			res = PromoteIntResSRL(n);
		case ISD.VP_TRUNCATE, ISD.TRUNCATE:
			res = PromoteIntResTRUNCATE(n);
		case ISD.POISON, ISD.UNDEF:
			res = PromoteIntResUNDEF(n);
		case ISD.VAARG:
			res = PromoteIntResVAARG(n);
		case ISD.VSCALE:
			res = PromoteIntResVSCALE(n);
		case ISD.EXTRACT_SUBVECTOR:
			res = PromoteIntResEXTRACTSUBVECTOR(n);
		case ISD.INSERT_SUBVECTOR:
			res = PromoteIntResINSERTSUBVECTOR(n);
		case ISD.VECTOR_REVERSE:
			res = PromoteIntResVECTORREVERSE(n);
		case ISD.VECTOR_SHUFFLE:
			res = PromoteIntResVECTORSHUFFLE(n);
		case ISD.VECTOR_SPLICE_LEFT, ISD.VECTOR_SPLICE_RIGHT:
			res = PromoteIntResVECTORSPLICE(n);
		case ISD.VECTOR_INTERLEAVE, ISD.VECTOR_DEINTERLEAVE:
			res = PromoteIntResVECTORINTERLEAVEDEINTERLEAVE(n);
			return;
		case ISD.INSERT_VECTOR_ELT:
			res = PromoteIntResINSERTVECTORELT(n);
		case ISD.BUILD_VECTOR:
			res = PromoteIntResBUILDVECTOR(n);
		case ISD.SPLAT_VECTOR, ISD.SCALAR_TO_VECTOR:
			res = PromoteIntResScalarOp(n);
		case ISD.STEP_VECTOR:
			res = PromoteIntResSTEPVECTOR(n);
		case ISD.CONCAT_VECTORS:
			res = PromoteIntResCONCATVECTORS(n);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			res = PromoteIntResEXTENDVECTORINREG(n);
		case ISD.VECTOR_FIND_LAST_ACTIVE:
			res = PromoteIntResVECTORFINDLASTACTIVE(n);
		case ISD.GET_ACTIVE_LANE_MASK:
			res = PromoteIntResGETACTIVELANEMASK(n);
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA:
			res = PromoteIntResPARTIALREDUCEMLA(n);
		case ISD.SIGN_EXTEND, ISD.VP_SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.VP_ZERO_EXTEND, ISD.ANY_EXTEND:
			res = PromoteIntResINTEXTEND(n);
		case ISD.VP_FP_TO_SINT, ISD.VP_FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			res = PromoteIntResFPTOXINT(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = PromoteIntResFPTOXINTSAT(n);
		case ISD.FP_TO_BF16, ISD.FP_TO_FP16:
			res = PromoteIntResFPTOFP16BF16(n);
		case ISD.STRICT_FP_TO_BF16, ISD.STRICT_FP_TO_FP16:
			res = PromoteIntResSTRICTFPTOFP16BF16(n);
		case ISD.GET_ROUNDING:
			res = PromoteIntResGETROUNDING(n);
		case ISD.AND, ISD.OR, ISD.XOR, ISD.ADD, ISD.SUB, ISD.MUL, ISD.VP_AND, ISD.VP_OR, ISD.VP_XOR, ISD.VP_ADD, ISD.VP_SUB, ISD.VP_MUL:
			res = PromoteIntResSimpleIntBinOp(n);
		case ISD.ABDS, ISD.AVGCEILS, ISD.AVGFLOORS, ISD.VP_SMIN, ISD.VP_SMAX, ISD.SDIV, ISD.SREM, ISD.VP_SDIV, ISD.VP_SREM:
			res = PromoteIntResSExtIntBinOp(n);
		case ISD.ABDU, ISD.AVGCEILU, ISD.AVGFLOORU, ISD.VP_UMIN, ISD.VP_UMAX, ISD.UDIV, ISD.UREM, ISD.VP_UDIV, ISD.VP_UREM:
			res = PromoteIntResZExtIntBinOp(n);
		case ISD.SADDO, ISD.SSUBO:
			res = PromoteIntResSADDSUBO(n, resNo);
		case ISD.UADDO, ISD.USUBO:
			res = PromoteIntResUADDSUBO(n, resNo);
		case ISD.SMULO, ISD.UMULO:
			res = PromoteIntResXMULO(n, resNo);
		case ISD.ADDE, ISD.SUBE, ISD.UADDO_CARRY, ISD.USUBO_CARRY:
			res = PromoteIntResUADDSUBOCARRY(n, resNo);
		case ISD.SADDO_CARRY, ISD.SSUBO_CARRY:
			res = PromoteIntResSADDSUBOCARRY(n, resNo);
		case ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT, ISD.USHLSAT:
			res = PromoteIntResADDSUBSHLSAT(n, n.IsVPOpcode);
		case ISD.VP_SADDSAT, ISD.VP_UADDSAT, ISD.VP_SSUBSAT, ISD.VP_USUBSAT:
			res = PromoteIntResADDSUBSHLSAT(n, n.IsVPOpcode);
		case ISD.SCMP, ISD.UCMP:
			res = PromoteIntResCMP(n);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT:
			res = PromoteIntResMULFIX(n);
		case ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			res = PromoteIntResDIVFIX(n);
		case ISD.ABS:
			res = PromoteIntResABS(n);
		case ISD.ATOMIC_LOAD:
			res = PromoteIntResAtomic0((AtomicSDNode)n);
		case ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_CLR, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND,
			ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX, ISD.ATOMIC_SWAP:
			res = PromoteIntResAtomic1((AtomicSDNode)n);
		case ISD.ATOMIC_CMP_SWAP, ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS:
			res = PromoteIntResAtomicCmpSwap((AtomicSDNode)n, resNo);
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN,
			ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN:
			res = PromoteIntResVECREDUCE(n);
		case ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN,
			ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN:
			res = PromoteIntResVPREDUCE(n);
		case ISD.LOOP_DEPENDENCE_WAR_MASK, ISD.LOOP_DEPENDENCE_RAW_MASK:
			res = PromoteIntResLOOPDEPENDENCEMASK(n);
		case ISD.FREEZE:
			res = PromoteIntResFREEZE(n);
		case ISD.ROTL, ISD.ROTR:
			res = PromoteIntResRotate(n);
		case ISD.FSHL, ISD.FSHR:
			res = PromoteIntResFunnelShift(n);
		case ISD.VP_FSHL, ISD.VP_FSHR:
			res = PromoteIntResVPFunnelShift(n);
		case ISD.CLMUL, ISD.CLMULH, ISD.CLMULR:
			res = PromoteIntResCLMUL(n);
		case ISD.IS_FPCLASS:
			res = PromoteIntResISFPCLASS(n);
		case ISD.FFREXP:
			res = PromoteIntResFFREXP(n);
		case ISD.LRINT, ISD.LLRINT:
			res = PromoteIntResXRINT(n);
		case ISD.PATCHPOINT:
			res = PromoteIntResPATCHPOINT(n);
		case ISD.READ_REGISTER:
			res = PromoteIntResREADREGISTER(n);
		default:
			CodeGenError.Fatal("Do not know how to promote this operator!");
		}
		// If the result is null then the sub-method took care of registering it.
		if (res.mNode != null)
			SetPromotedInteger(SDValue(n, resNo), res);
	}

	SDValue PromoteIntResMERGEVALUES(SDNode n, int resNo)
	{
		let op = DisintegrateMERGEVALUES(n, resNo);
		return GetPromotedInteger(op);
	}

	SDValue PromoteIntResLOOPDEPENDENCEMASK(SDNode n)
	{
		let type = n.GetType(0);
		let newVT = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(n.mOpcode, n, newVT, n.Operands);
	}

	SDValue PromoteIntResAssertSext(SDNode n)
	{
		// Sign-extend the new bits, and continue the assertion.
		let op = SExtPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.AssertSext, n, op.Type, op, n[1]);
	}

	SDValue PromoteIntResAssertZext(SDNode n)
	{
		// Zero the new bits, and continue the assertion.
		let op = ZExtPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.AssertZext, n, op.Type, op, n[1]);
	}

	SDValue PromoteIntResAtomic0(AtomicSDNode n)
	{
		let resVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		var extType = n.ExtensionType;
		if (extType == LoadExtType.NonExtLoad)
		{
			switch (mTLI.GetExtendForAtomicOps())
			{
			case ISD.SIGN_EXTEND:
				extType = LoadExtType.SExtLoad;
			case ISD.ZERO_EXTEND:
				extType = LoadExtType.ZExtLoad;
			case ISD.ANY_EXTEND:
				extType = LoadExtType.ExtLoad;
			default:
				Runtime.FatalError("Invalid atomic op extension");
			}
		}
		let res = mDAG.GetAtomicLoad(extType, n, n.mMemoryVT, resVT, n.Chain, n.BasePtr, n.mMMO);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResAtomic1(AtomicSDNode n)
	{
		var op2 = n[2];
		switch (mTLI.GetExtendForAtomicRMWArg(n.mOpcode))
		{
		case ISD.SIGN_EXTEND:
			op2 = SExtPromotedInteger(op2);
		case ISD.ZERO_EXTEND:
			op2 = ZExtPromotedInteger(op2);
		case ISD.ANY_EXTEND:
			op2 = GetPromotedInteger(op2);
		default:
			Runtime.FatalError("Invalid atomic op extension");
		}
		let res = mDAG.GetAtomic(n.mOpcode, n, n.mMemoryVT, n.Chain, n.BasePtr, op2, n.mMMO);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResAtomicCmpSwap(AtomicSDNode n, int resNo)
	{
		if (resNo == 1)
		{
			var svt = GetSetCCResultType(n[2].Type);
			let nvt = mTLI.GetTypeToTransformTo(n.GetType(1));
			// Only use the result of getSetCCResultType if it is legal,
			// otherwise just use the promoted result type (NVT).
			if (!mTLI.IsTypeLegal(svt))
				svt = nvt;
			let vts = mDAG.GetVTList(n.GetType(0), svt, MVT.Other);
			let res = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, n, n.mMemoryVT, vts, n.Chain, n.BasePtr, n[2], n[3], n.mMMO);
			ReplaceValueWith(SDValue(n, 0), res.GetValue(0));
			ReplaceValueWith(SDValue(n, 2), res.GetValue(2));
			return mDAG.GetSExtOrTrunc(res.GetValue(1), n, nvt);
		}
		// Op2 is used for the comparison and thus must be extended according to the
		// target's atomic operations. Op3 is merely stored and so can be left alone.
		var op2 = n[2];
		let op3 = GetPromotedInteger(n[3]);
		switch (mTLI.GetExtendForAtomicCmpSwapArg())
		{
		case ISD.SIGN_EXTEND:
			op2 = SExtPromotedInteger(op2);
		case ISD.ZERO_EXTEND:
			op2 = ZExtPromotedInteger(op2);
		case ISD.ANY_EXTEND:
			op2 = GetPromotedInteger(op2);
		default:
			Runtime.FatalError("Invalid atomic op extension");
		}
		let vts = mDAG.GetVTList(op2.Type, n.GetType(1), MVT.Other);
		let res = mDAG.GetAtomicCmpSwap(n.mOpcode, n, n.mMemoryVT, vts, n.Chain, n.BasePtr, op2, op3, n.mMMO);
		// Update the use to N with the newly created Res.
		let numResults = n.NumValues;
		for (int i = 1; i < numResults; i++)
			ReplaceValueWith(SDValue(n, i), res.GetValue(i));
		return res;
	}

	SDValue PromoteIntResBITCAST(SDNode n)
	{
		var inOp = n[0];
		let inVT = inOp.Type;
		let nInVT = mTLI.GetTypeToTransformTo(inVT);
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		SDLoc loc = n;
		switch (GetTypeAction(inVT))
		{
		case .Legal:
			break;
		case .PromoteInteger:
			if (nOutVT.BitsEQ(nInVT) && !nOutVT.IsVector && !nInVT.IsVector)
				return mDAG.GetNode(ISD.BITCAST, loc, nOutVT, GetPromotedInteger(inOp));
		case .SoftenFloat:
			return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, GetSoftenedFloat(inOp));
		case .SoftPromoteHalf:
			return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, GetSoftPromotedHalf(inOp));
		case .PromoteFloat:
			// Convert the promoted float by hand.
			if (!nOutVT.IsVector)
				return mDAG.GetNode(ISD.FP_TO_FP16, loc, nOutVT, GetPromotedFloat(inOp));
		case .ExpandInteger, .ExpandFloat:
			break;
		case .ScalarizeVector:
			if (!nOutVT.IsVector)
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, BitConvertToInteger(GetScalarizedVector(inOp)));
		case .ScalarizeScalableVector:
			Runtime.FatalError("Scalarization of scalable vectors is not supported.");
		case .SplitVector:
			if (!nOutVT.IsVector)
			{
				// For example, i32 = BITCAST v2i16 on alpha.  Convert the split
				// pieces of the input into integers and reassemble in the final type.
				SDValue lo = default;
				SDValue hi = default;
				GetSplitVector(n[0], ref lo, ref hi);
				lo = BitConvertToInteger(lo);
				hi = BitConvertToInteger(hi);
				if (mDAG.mDataLayout.mBigEndian)
					Swap!(lo, hi);
				inOp = mDAG.GetNode(ISD.ANY_EXTEND, loc, EVT.Integer(nOutVT.Bits), JoinIntegers(lo, hi));
				return mDAG.GetNode(ISD.BITCAST, loc, nOutVT, inOp);
			}
		case .WidenVector:
			if (nOutVT.BitsEQ(nInVT) && !nOutVT.IsVector)
			{
				var res = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, GetWidenedVector(inOp));
				// For big endian targets we need to shift the casted value or the
				// interesting bits will end up at the wrong place.
				if (mDAG.mDataLayout.mBigEndian)
				{
					int shiftAmt = nInVT.Bits - inVT.Bits;
					res = mDAG.GetNode(ISD.SRL, loc, nOutVT, res, mDAG.GetShiftAmountConstant((uint64)shiftAmt, nOutVT, loc));
				}
				return res;
			}
			// If the output type is also a vector and widening it to the same size
			// as the widened input type would be a legal type, we can widen the bitcast
			// and handle the promotion after.
			if (nOutVT.IsVector)
			{
				let widenInSize = nInVT.Bits;
				let outSize = outVT.Bits;
				if (nInVT.SizeFactor(outVT) != 0)
				{
					int scale = nInVT.SizeFactor(outVT);
					let wideOutVT = EVT.Vector(outVT.Scalar, outVT.Count * scale, outVT.IsScalableVector);
					if (IsTypeLegal(wideOutVT))
					{
						inOp = mDAG.GetBitcast(wideOutVT, GetWidenedVector(inOp));
						inOp = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT, inOp, mDAG.GetVectorIdxConstant(0, loc));
						return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, inOp);
					}
				}
			}
		}
		// TODO: Handle big endian
		if (!nOutVT.IsVector && inOp.Type.IsVector && !mDAG.mDataLayout.mBigEndian)
		{
			// Pad the vector operand with undef and cast to a wider integer.
			let eltVT = inOp.Type.Scalar;
			let eltSize = eltVT.Bits;
			let outSize = nOutVT.Bits;
			if (nOutVT.SizeFactor(eltVT) != 0)
			{
				int numEltsWithPadding = nOutVT.SizeFactor(eltVT);
				let wideVecVT = EVT.Vector(eltVT, numEltsWithPadding);
				if (IsTypeLegal(wideVecVT))
				{
					let inserted = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, wideVecVT, mDAG.GetUndef(wideVecVT), inOp, mDAG.GetVectorIdxConstant(0, loc));
					return mDAG.GetNode(ISD.BITCAST, loc, nOutVT, inserted);
				}
			}
		}
		return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, CreateStackStoreLoad(inOp, outVT));
	}

	SDValue PromoteIntResFREEZE(SDNode n)
	{
		let v = GetPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.FREEZE, n, v.Type, v);
	}

	SDValue PromoteIntResBSWAP(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		let ovt = n.GetType(0);
		let nvt = op.Type;
		SDLoc loc = n;
		// If the larger BSWAP isn't supported by the target, try to expand now.
		// If we expand later we'll end up with more operations since we lost the
		// original type. We only do this for scalars since we have a shuffle
		// based lowering for vectors in LegalizeVectorOps.
		if (!ovt.IsVector && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.BSWAP, nvt))
		{
			let res = mTLI.ExpandBSWAP(n, mDAG);
			if (res.IsValid)
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, res);
		}
		int diffBits = nvt.ScalarBits - ovt.ScalarBits;
		let shAmt = mDAG.GetShiftAmountConstant((uint64)diffBits, nvt, loc);
		if (n.mOpcode == ISD.BSWAP)
			return mDAG.GetNode(ISD.SRL, loc, nvt, mDAG.GetNode(ISD.BSWAP, loc, nvt, op), shAmt);
		let mask = n[1];
		let evl = n[2];
		return mDAG.GetNode(ISD.VP_SRL, loc, nvt, mDAG.GetNode(ISD.VP_BSWAP, loc, nvt, op, mask, evl), shAmt, mask, evl);
	}

	SDValue PromoteIntResBITREVERSE(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		let ovt = n.GetType(0);
		let nvt = op.Type;
		SDLoc loc = n;
		// If the larger BITREVERSE isn't supported by the target, try to expand now.
		// If we expand later we'll end up with more operations since we lost the
		// original type. We only do this for scalars since we have a shuffle
		// based lowering for vectors in LegalizeVectorOps.
		if (!ovt.IsVector && ovt.IsSimple && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.BITREVERSE, nvt))
		{
			let res = mTLI.ExpandBITREVERSE(n, mDAG);
			if (res.IsValid)
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, res);
		}
		int diffBits = nvt.ScalarBits - ovt.ScalarBits;
		let shAmt = mDAG.GetShiftAmountConstant((uint64)diffBits, nvt, loc);
		if (n.mOpcode == ISD.BITREVERSE)
			return mDAG.GetNode(ISD.SRL, loc, nvt, mDAG.GetNode(ISD.BITREVERSE, loc, nvt, op), shAmt);
		let mask = n[1];
		let evl = n[2];
		return mDAG.GetNode(ISD.VP_SRL, loc, nvt, mDAG.GetNode(ISD.VP_BITREVERSE, loc, nvt, op, mask, evl), shAmt, mask, evl);
	}

	SDValue PromoteIntResBUILDPAIR(SDNode n) => mDAG.GetNode(ISD.ANY_EXTEND, n, mTLI.GetTypeToTransformTo(n.GetType(0)), JoinIntegers(n[0],
		n[1]));

	SDValue PromoteIntResConstant(SDNode n)
	{
		let type = n.GetType(0);
		// FIXME there is no actual debug info here
		SDLoc loc = n;
		// Zero extend things like i1, sign extend everything else.  It shouldn't
		// matter in theory which one we pick, but this tends to give better code?
		int32 opc = type.IsByteSized ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
		let result = mDAG.GetNode(opc, loc, mTLI.GetTypeToTransformTo(type), SDValue(n, 0));
		return result;
	}

	SDValue PromoteIntResCTLZ(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		SDLoc loc = n;
		// If the larger CTLZ isn't supported by the target, try to expand now.
		// If we expand later we'll end up with more operations since we lost the
		// original type.
		if (!ovt.IsVector && mTLI.IsTypeLegal(nvt) && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.CTLZ, nvt) &&
			!mTLI.IsOperationLegalOrCustomOrPromote(ISD.CTLZ_ZERO_UNDEF, nvt))
		{
			var result = mTLI.ExpandCTLZ(n, mDAG);
			if (result.IsValid)
			{
				result = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, result);
				return result;
			}
		}
		int32 ctlzOpcode = n.mOpcode;
		if ((ctlzOpcode == ISD.CTLZ) || (ctlzOpcode == ISD.VP_CTLZ))
		{
			// Subtract off the extra leading bits in the bigger type.
			let extractLeadingBits = mDAG.GetConstant((uint64)(nvt.ScalarBits - ovt.ScalarBits), loc, nvt);
			if (!n.IsVPOpcode)
			{
				// Zero extend to the promoted type and do the count there.
				let op = ZExtPromotedInteger(n[0]);
				return mDAG.GetNode(ISD.SUB, loc, nvt, mDAG.GetNode(n.mOpcode, loc, nvt, op), extractLeadingBits);
			}
			let mask = n[1];
			let evl = n[2];
			// Zero extend to the promoted type and do the count there.
			let op = VPZExtPromotedInteger(n[0], mask, evl);
			return mDAG.GetNode(ISD.VP_SUB, loc, nvt, mDAG.GetNode(n.mOpcode, loc, nvt, op, mask, evl), extractLeadingBits, mask, evl);
		}
		if ((ctlzOpcode == ISD.CTLZ_ZERO_UNDEF) || (ctlzOpcode == ISD.VP_CTLZ_ZERO_UNDEF))
		{
			// Any Extend the argument
			var op = GetPromotedInteger(n[0]);
			// Op = Op << (sizeinbits(NVT) - sizeinbits(Old VT))
			int shlAmount = nvt.ScalarBits - ovt.ScalarBits;
			let shiftConst = mDAG.GetShiftAmountConstant((uint64)shlAmount, op.Type, loc);
			if (!n.IsVPOpcode)
			{
				op = mDAG.GetNode(ISD.SHL, loc, nvt, op, shiftConst);
				return mDAG.GetNode(ctlzOpcode, loc, nvt, op);
			}
			let mask = n[1];
			let evl = n[2];
			op = mDAG.GetNode(ISD.VP_SHL, loc, nvt, op, shiftConst, mask, evl);
			return mDAG.GetNode(ctlzOpcode, loc, nvt, op, mask, evl);
		}
		Runtime.FatalError("Invalid CTLZ Opcode");
	}

	SDValue PromoteIntResCTLS(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		SDLoc loc = n;
		let extractLeadingBits = mDAG.GetConstant((uint64)(nvt.ScalarBits - ovt.ScalarBits), loc, nvt);
		let op = SExtPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.SUB, loc, nvt, mDAG.GetNode(ISD.CTLS, loc, nvt, op), extractLeadingBits);
	}

	SDValue PromoteIntResCTPOPPARITY(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		// If the larger CTPOP isn't supported by the target, try to expand now.
		// If we expand later we'll end up with more operations since we lost the
		// original type.
		// TODO: Expand ISD::PARITY. Need to move ExpandPARITY from LegalizeDAG to
		// TargetLowering.
		if ((n.mOpcode == ISD.CTPOP) && !ovt.IsVector && mTLI.IsTypeLegal(nvt) && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.CTPOP, nvt))
		{
			var result = mTLI.ExpandCTPOP(n, mDAG);
			if (result.IsValid)
			{
				result = mDAG.GetNode(ISD.ANY_EXTEND, n, nvt, result);
				return result;
			}
		}
		// Zero extend to the promoted type and do the count or parity there.
		if (!n.IsVPOpcode)
		{
			let op = ZExtPromotedInteger(n[0]);
			return mDAG.GetNode(n.mOpcode, n, op.Type, op);
		}
		let mask = n[1];
		let evl = n[2];
		let op = VPZExtPromotedInteger(n[0], mask, evl);
		return mDAG.GetNode(n.mOpcode, n, op.Type, op, mask, evl);
	}

	SDValue PromoteIntResCTTZ(SDNode n)
	{
		var op = GetPromotedInteger(n[0]);
		let ovt = n.GetType(0);
		let nvt = op.Type;
		SDLoc loc = n;
		// If the larger CTTZ isn't supported by the target, try to expand now.
		// If we expand later we'll end up with more operations since we lost the
		// original type. Don't expand if we can use CTPOP or CTLZ expansion on the
		// larger type.
		if (!ovt.IsVector && mTLI.IsTypeLegal(nvt) && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.CTTZ, nvt) &&
			!mTLI.IsOperationLegalOrCustomOrPromote(ISD.CTTZ_ZERO_UNDEF, nvt) && !mTLI.IsOperationLegal(ISD.CTPOP, nvt) && !mTLI.IsOperationLegal(ISD.CTLZ, nvt))
		{
			var result = mTLI.ExpandCTTZ(n, mDAG);
			if (result.IsValid)
			{
				result = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, result);
				return result;
			}
		}
		int32 newOpc = n.mOpcode;
		if ((newOpc == ISD.CTTZ) || (newOpc == ISD.VP_CTTZ))
		{
			// The count is the same in the promoted type except if the original
			// value was zero.  This can be handled by setting the bit just off
			// the top of the original type.
			let topBit = APInt.OneBit(nvt.ScalarBits, ovt.ScalarBits);
			if (newOpc == ISD.CTTZ)
			{
				op = mDAG.GetNode(ISD.OR, loc, nvt, op, mDAG.GetConstant(topBit, loc, nvt));
				newOpc = ISD.CTTZ_ZERO_UNDEF;
			}
			else
			{
				op = mDAG.GetNode(ISD.VP_OR, loc, nvt, op, mDAG.GetConstant(topBit, loc, nvt), n[1], n[2]);
				newOpc = ISD.VP_CTTZ_ZERO_UNDEF;
			}
		}
		if (!n.IsVPOpcode)
			return mDAG.GetNode(newOpc, loc, nvt, op);
		return mDAG.GetNode(newOpc, loc, nvt, op, n[1], n[2]);
	}

	SDValue PromoteIntResVPCttzElements(SDNode n)
	{
		SDLoc loc = n;
		let newVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(n.mOpcode, loc, newVT, n.Operands);
	}

	SDValue PromoteIntResEXTRACTVECTORELT(SDNode n)
	{
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let op0 = n[0];
		let op1 = n[1];
		// If the input also needs to be promoted, do that first so we can get a
		// get a good idea for the output type.
		if (mTLI.GetTypeAction(op0.Type) == .PromoteInteger)
		{
			let inValue = GetPromotedInteger(op0);
			// If the new type is larger than NVT, use it. We probably won't need to
			// promote it again.
			let svt = inValue.Type.Scalar;
			if (svt.BitsGE(nvt))
			{
				let ext = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, svt, inValue, op1);
				return mDAG.GetAnyExtOrTrunc(ext, loc, nvt);
			}
		}
		return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, nvt, op0, op1);
	}

	SDValue PromoteIntResFPTOXINT(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int32 newOpc = mTLI.GetPreferredFPToIntOpcode(n.mOpcode, n.GetType(0), nvt);
		SDLoc loc = n;
		SDValue res = default;
		if (n.IsStrictFPOpcode)
		{
			res = mDAG.GetNode(newOpc, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](n[0], n[1]));
			// Legalize the chain result - switch anything that used the old chain to
			// use the new one.
			ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		}
		else if ((newOpc == ISD.VP_FP_TO_SINT) || (newOpc == ISD.VP_FP_TO_UINT))
			res = mDAG.GetNode(newOpc, loc, nvt, SDValue[?](n[0], n[1], n[2]));
		else
			res = mDAG.GetNode(newOpc, loc, nvt, n[0]);
		// Assert that the converted value fits in the original type.  If it doesn't
		// (eg: because the value being converted is too big), then the result of the
		// original operation was undefined anyway, so the assert is still correct.
		// NOTE: fp-to-uint to fp-to-sint promotion guarantees zero extend. For example:
		//   before legalization: fp-to-uint16, 65534. -> 0xfffe
		//   after legalization: fp-to-sint32, 65534. -> 0x0000fffe
		return mDAG.GetNode(((n.mOpcode == ISD.FP_TO_UINT) || (n.mOpcode == ISD.STRICT_FP_TO_UINT) ||
			(n.mOpcode == ISD.VP_FP_TO_UINT)) ? ISD.AssertZext : ISD.AssertSext, loc, nvt, res, mDAG.GetValueType(n.GetType(0).Scalar));
	}

	SDValue PromoteIntResFPTOXINTSAT(SDNode n)
	{
		// Promote the result type, while keeping the original width in Op1.
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		return mDAG.GetNode(n.mOpcode, loc, nvt, n[0], n[1]);
	}

	SDValue PromoteIntResFPTOFP16BF16(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		return mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
	}

	SDValue PromoteIntResSTRICTFPTOFP16BF16(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), n[0], n[1]);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResXRINT(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		return mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
	}

	SDValue PromoteIntResGETROUNDING(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), n[0]);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResINTEXTEND(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		if (GetTypeAction(n[0].Type) == .PromoteInteger)
		{
			let res = GetPromotedInteger(n[0]);
			// If the result and operand types are the same after promotion, simplify
			// to an in-register extension. Unless this is a VP_*_EXTEND.
			if ((nvt == res.Type) && (n.NumOperands == 1))
			{
				// The high bits are not guaranteed to be anything.  Insert an extend.
				if (n.mOpcode == ISD.SIGN_EXTEND)
					return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, nvt, res, mDAG.GetValueType(n[0].Type));
				if (n.mOpcode == ISD.ZERO_EXTEND)
					return mDAG.GetZeroExtendInReg(res, loc, n[0].Type);
				return res;
			}
		}
		// Otherwise, just extend the original operand all the way to the larger type.
		if (n.NumOperands != 1)
			return mDAG.GetNode(n.mOpcode, loc, nvt, n[0], n[1], n[2]);
		return mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
	}

	SDValue PromoteIntResLOAD(LoadSDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let extType = SDPattern.IsNonExtLoad(n) ? LoadExtType.ExtLoad : n.ExtensionType;
		SDLoc loc = n;
		let res = mDAG.GetExtLoad(extType, loc, nvt, n.Chain, n.BasePtr, n.mMemoryVT, n.mMMO);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResVPLOAD(VPLoadStoreSDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let extType = (n.ExtensionType == LoadExtType.NonExtLoad) ? LoadExtType.ExtLoad : n.ExtensionType;
		SDLoc loc = n;
		let res = mDAG.GetExtLoadVP(extType, loc, nvt, n.Chain, n.BasePtr, n.Mask, n.VectorLength, n.mMemoryVT, n.mMMO, n.IsExpandingLoad);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResMLOAD(MaskedLoadSDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let extPassThru = GetPromotedInteger(n.PassThru);
		var extType = n.ExtensionType;
		if (extType == LoadExtType.NonExtLoad)
			extType = LoadExtType.ExtLoad;
		SDLoc loc = n;
		let res = mDAG.GetMaskedLoad(nvt, loc, n.Chain, n.BasePtr, n.Offset, n.Mask, extPassThru, n.mMemoryVT, n.mMMO, n.AddressingMode, extType,
			n.IsExpandingLoad);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResMGATHER(MaskedGatherSDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let extPassThru = GetPromotedInteger(n.PassThru);
		var extType = n.ExtensionType;
		if (extType == LoadExtType.NonExtLoad)
			extType = LoadExtType.ExtLoad;
		SDLoc loc = n;
		SDValue[?] ops = .(n.Chain, extPassThru, n.Mask, n.BasePtr, n.Index, n.Scale);
		let res = mDAG.GetMaskedGather(mDAG.GetVTList(nvt, MVT.Other), n.mMemoryVT, loc, ops, n.mMMO, n.IndexType, extType);
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteIntResVECTORCOMPRESS(SDNode n)
	{
		let vec = GetPromotedInteger(n[0]);
		let passthru = GetPromotedInteger(n[2]);
		return mDAG.GetNode(ISD.VECTOR_COMPRESS, n, vec.Type, vec, n[1], passthru);
	}

	/// Promote the overflow flag of an overflowing arithmetic node.
	SDValue PromoteIntResOverflow(SDNode n)
	{
		// Change the return type of the boolean result while obeying
		// getSetCCResultType.
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(1));
		let type = n.GetType(0);
		let svt = GetSetCCResultType(type);
		SDValue[3] ops = .(n[0], n[1], default);
		let numOps = n.NumOperands;
		if (numOps == 3)
			ops[2] = PromoteTargetBoolean(n[2], type);
		SDLoc loc = n;
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(type, svt), Span<SDValue>(&ops, numOps));
		// Modified the sum result - switch anything that used the old sum to use
		// the new one.
		ReplaceValueWith(SDValue(n, 0), res);
		// Convert to the expected type.
		return mDAG.GetBoolExtOrTrunc(res.GetValue(1), loc, nvt, type);
	}

	SDValue PromoteIntResADDSUBSHLSAT(SDNode n, bool isVP)
	{
		// If the promoted type is legal, we can convert this to:
		//   1. ANY_EXTEND iN to iM
		//   2. SHL by M-N
		//   3. [US][ADD|SUB|SHL]SAT
		//   4. L/ASHR by M-N
		// Else it is more efficient to convert this to a min and a max
		// operation in the higher precision arithmetic.
		SDLoc loc = n;
		var op1 = n[0];
		var op2 = n[1];
		let matcher = MatchContext(mDAG, n, isVP);
		int32 opcode = matcher.RootBaseOpcode;
		int oldBits = op1.ScalarBits;
		// USUBSAT can always be promoted as long as we have zero/sign-extended the
		// args.
		if (opcode == ISD.USUBSAT)
		{
			SExtOrZExtPromotedOperands(ref op1, ref op2);
			return matcher.GetNode(ISD.USUBSAT, loc, op1.Type, op1, op2);
		}
		if (opcode == ISD.UADDSAT)
		{
			let ovt = op1.Type;
			let nvt = mTLI.GetTypeToTransformTo(ovt);
			// We can promote if we use sign-extend. Do this if the target prefers.
			if (mTLI.IsSExtCheaperThanZExt(ovt, nvt))
			{
				op1 = SExtPromotedInteger(op1);
				op2 = SExtPromotedInteger(op2);
				return matcher.GetNode(ISD.UADDSAT, loc, nvt, op1, op2);
			}
			op1 = ZExtPromotedInteger(op1);
			op2 = ZExtPromotedInteger(op2);
			int newBits = nvt.ScalarBits;
			let maxVal = APInt.LowBitsSet(newBits, oldBits);
			let satMax = mDAG.GetConstant(maxVal, loc, nvt);
			let add = matcher.GetNode(ISD.ADD, loc, nvt, op1, op2);
			return matcher.GetNode(ISD.UMIN, loc, nvt, add, satMax);
		}
		let isShift = (opcode == ISD.USHLSAT) || (opcode == ISD.SSHLSAT);
		// FIXME: We need vp-aware PromotedInteger functions.
		if (isShift)
		{
			op1 = GetPromotedInteger(op1);
			if (GetTypeAction(op2.Type) == .PromoteInteger)
				op2 = ZExtPromotedInteger(op2);
		}
		else
		{
			op1 = SExtPromotedInteger(op1);
			op2 = SExtPromotedInteger(op2);
		}
		let promotedType = op1.Type;
		int newBits = promotedType.ScalarBits;
		// Shift cannot use a min/max expansion, we can't detect overflow if all of
		// the bits have been shifted out.
		if (isShift || (matcher.IsOperationLegal(opcode, promotedType)))
		{
			int32 shiftOp = 0;
			switch (opcode)
			{
			case ISD.SADDSAT, ISD.SSUBSAT, ISD.SSHLSAT:
				shiftOp = ISD.SRA;
			case ISD.USHLSAT:
				shiftOp = ISD.SRL;
			default:
				Runtime.FatalError("Expected opcode to be signed or unsigned saturation addition, subtraction or left shift");
			}
			int shlAmount = newBits - oldBits;
			let shiftAmount = mDAG.GetShiftAmountConstant((uint64)shlAmount, promotedType, loc);
			op1 = mDAG.GetNode(ISD.SHL, loc, promotedType, op1, shiftAmount);
			if (!isShift)
				op2 = matcher.GetNode(ISD.SHL, loc, promotedType, op2, shiftAmount);
			let result = matcher.GetNode(opcode, loc, promotedType, op1, op2);
			return matcher.GetNode(shiftOp, loc, promotedType, result, shiftAmount);
		}
		int32 addOp = (opcode == ISD.SADDSAT) ? ISD.ADD : ISD.SUB;
		let minVal = APInt.SignedMin(oldBits).SExt(newBits);
		let maxVal = APInt.SignedMax(oldBits).SExt(newBits);
		let satMin = mDAG.GetConstant(minVal, loc, promotedType);
		let satMax = mDAG.GetConstant(maxVal, loc, promotedType);
		var result = matcher.GetNode(addOp, loc, promotedType, op1, op2);
		result = matcher.GetNode(ISD.SMIN, loc, promotedType, result, satMax);
		result = matcher.GetNode(ISD.SMAX, loc, promotedType, result, satMin);
		return result;
	}

	SDValue PromoteIntResMULFIX(SDNode n)
	{
		// Can just promote the operands then continue with operation.
		SDLoc loc = n;
		SDValue op1Promoted = default;
		SDValue op2Promoted = default;
		let signed = (n.mOpcode == ISD.SMULFIX) || (n.mOpcode == ISD.SMULFIXSAT);
		let saturating = (n.mOpcode == ISD.SMULFIXSAT) || (n.mOpcode == ISD.UMULFIXSAT);
		if (signed)
		{
			op1Promoted = SExtPromotedInteger(n[0]);
			op2Promoted = SExtPromotedInteger(n[1]);
		}
		else
		{
			op1Promoted = ZExtPromotedInteger(n[0]);
			op2Promoted = ZExtPromotedInteger(n[1]);
		}
		let oldType = n[0].Type;
		let promotedType = op1Promoted.Type;
		int diffSize = promotedType.ScalarBits - oldType.ScalarBits;
		if (saturating)
		{
			// Promoting the operand and result values changes the saturation width,
			// which is extends the values that we clamp to on saturation. This could be
			// resolved by shifting one of the operands the same amount, which would
			// also shift the result we compare against, then shifting back.
			op1Promoted = mDAG.GetNode(ISD.SHL, loc, promotedType, op1Promoted, mDAG.GetShiftAmountConstant((uint64)diffSize, promotedType, loc));
			let result = mDAG.GetNode(n.mOpcode, loc, promotedType, op1Promoted, op2Promoted, n[2]);
			int32 shiftOp = signed ? ISD.SRA : ISD.SRL;
			return mDAG.GetNode(shiftOp, loc, promotedType, result, mDAG.GetShiftAmountConstant((uint64)diffSize, promotedType, loc));
		}
		return mDAG.GetNode(n.mOpcode, loc, promotedType, op1Promoted, op2Promoted, n[2]);
	}

	static SDValue SaturateWidenedDIVFIX(SDValue v, ref SDLoc loc, int satW, bool signed, TargetLowering tli, SelectionDAG dag)
	{
		var v;
		let type = v.Type;
		int vtw = type.ScalarBits;
		if (!signed)
		{
			// Saturate to the unsigned maximum by getting the minimum of V and the
			// maximum.
			return dag.GetNode(ISD.UMIN, loc, type, v, dag.GetConstant(APInt.LowBitsSet(vtw, satW), loc, type));
		}
		// Saturate to the signed maximum (the low SatW - 1 bits) by taking the
		// signed minimum of it and V.
		v = dag.GetNode(ISD.SMIN, loc, type, v, dag.GetConstant(APInt.LowBitsSet(vtw, satW - 1), loc, type));
		// Saturate to the signed minimum (the high SatW + 1 bits) by taking the
		// signed maximum of it and V.
		v = dag.GetNode(ISD.SMAX, loc, type, v, dag.GetConstant(APInt.HighBitsSet(vtw, (vtw - satW) + 1), loc, type));
		return v;
	}

	static SDValue EarlyExpandDIVFIX(SDNode n, SDValue lhs, SDValue rhs, int scale, TargetLowering tli, SelectionDAG dag, int satW = 0)
	{
		var lhs;
		var rhs;
		let type = lhs.Type;
		int vtSize = type.ScalarBits;
		let signed = (n.mOpcode == ISD.SDIVFIX) || (n.mOpcode == ISD.SDIVFIXSAT);
		let saturating = (n.mOpcode == ISD.SDIVFIXSAT) || (n.mOpcode == ISD.UDIVFIXSAT);
		SDLoc loc = n;
		// Widen the types by a factor of two. This is guaranteed to expand, since it
		// will always have enough high bits in the LHS to shift into.
		let wideVT = type.ChangeElementType(EVT.Integer(vtSize * 2));
		lhs = dag.GetExtOrTrunc(signed, lhs, loc, wideVT);
		rhs = dag.GetExtOrTrunc(signed, rhs, loc, wideVT);
		var res = tli.ExpandFixedPointDiv(n.mOpcode, loc, lhs, rhs, scale, dag);
		if (saturating)
		{
			// If the caller has told us to saturate at something less, use that width
			// instead of the type before doubling. However, it cannot be more than
			// what we just widened!
			res = SaturateWidenedDIVFIX(res, ref loc, (satW == 0) ? vtSize : satW, signed, tli, dag);
		}
		return dag.GetZExtOrTrunc(res, loc, type);
	}

	SDValue PromoteIntResDIVFIX(SDNode n)
	{
		SDLoc loc = n;
		SDValue op1Promoted = default;
		SDValue op2Promoted = default;
		let signed = (n.mOpcode == ISD.SDIVFIX) || (n.mOpcode == ISD.SDIVFIXSAT);
		let saturating = (n.mOpcode == ISD.SDIVFIXSAT) || (n.mOpcode == ISD.UDIVFIXSAT);
		if (signed)
		{
			op1Promoted = SExtPromotedInteger(n[0]);
			op2Promoted = SExtPromotedInteger(n[1]);
		}
		else
		{
			op1Promoted = ZExtPromotedInteger(n[0]);
			op2Promoted = ZExtPromotedInteger(n[1]);
		}
		let promotedType = op1Promoted.Type;
		int scale = (int)n.GetConstantOperand(2);
		// If the type is already legal and the operation is legal in that type, we
		// should not early expand.
		if (mTLI.IsTypeLegal(promotedType))
		{
			let action = mTLI.GetFixedPointOperationAction(n.mOpcode, promotedType, scale);
			if ((action == LegalizeAction.Legal) || (action == LegalizeAction.Custom))
			{
				int diff = promotedType.ScalarBits - n.GetType(0).ScalarBits;
				if (saturating)
					op1Promoted = mDAG.GetNode(ISD.SHL, loc, promotedType, op1Promoted, mDAG.GetShiftAmountConstant((uint64)diff, promotedType, loc));
				var res = mDAG.GetNode(n.mOpcode, loc, promotedType, op1Promoted, op2Promoted, n[2]);
				if (saturating)
					res = mDAG.GetNode(signed ? ISD.SRA : ISD.SRL, loc, promotedType, res, mDAG.GetShiftAmountConstant((uint64)diff, promotedType, loc));
				return res;
			}
		}
		// See if we can perform the division in this type without expanding.
		var res = mTLI.ExpandFixedPointDiv(n.mOpcode, loc, op1Promoted, op2Promoted, scale, mDAG);
		if (res.IsValid)
		{
			if (saturating)
				res = SaturateWidenedDIVFIX(res, ref loc, n.GetType(0).ScalarBits, signed, mTLI, mDAG);
			return res;
		}
		// If we cannot, expand it to twice the type width. If we are saturating, give
		// it the original width as a saturating width so we don't need to emit
		// two saturations.
		return EarlyExpandDIVFIX(n, op1Promoted, op2Promoted, scale, mTLI, mDAG, n.GetType(0).ScalarBits);
	}

	SDValue PromoteIntResSADDSUBO(SDNode n, int resNo)
	{
		if (resNo == 1)
			return PromoteIntResOverflow(n);
		// The operation overflowed iff the result in the larger type is not the
		// sign extension of its truncation to the original type.
		let lhs = SExtPromotedInteger(n[0]);
		let rhs = SExtPromotedInteger(n[1]);
		let ovt = n[0].Type;
		let nvt = lhs.Type;
		SDLoc loc = n;
		// Do the arithmetic in the larger type.
		int32 opcode = (n.mOpcode == ISD.SADDO) ? ISD.ADD : ISD.SUB;
		let res = mDAG.GetNode(opcode, loc, nvt, lhs, rhs);
		// Calculate the overflow flag: sign extend the arithmetic result from
		// the original type.
		var ofl = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, nvt, res, mDAG.GetValueType(ovt));
		// Overflowed if and only if this is not equal to Res.
		ofl = mDAG.GetSetCC(loc, n.GetType(1), ofl, res, CondCode.SETNE);
		// Use the calculated overflow everywhere.
		ReplaceValueWith(SDValue(n, 1), ofl);
		return res;
	}

	SDValue PromoteIntResCMP(SDNode n)
	{
		let promotedResultTy = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(n.mOpcode, n, promotedResultTy, n[0], n[1]);
	}

	SDValue PromoteIntResSelect(SDNode n)
	{
		let mask = n[0];
		let lhs = GetPromotedInteger(n[1]);
		let rhs = GetPromotedInteger(n[2]);
		int32 opcode = n.mOpcode;
		if ((opcode == ISD.VP_SELECT) || (opcode == ISD.VP_MERGE))
			return mDAG.GetNode(opcode, n, lhs.Type, mask, lhs, rhs, n[3]);
		return mDAG.GetNode(opcode, n, lhs.Type, mask, lhs, rhs);
	}

	SDValue PromoteIntResSELECTCC(SDNode n)
	{
		let lhs = GetPromotedInteger(n[2]);
		let rhs = GetPromotedInteger(n[3]);
		return mDAG.GetNode(ISD.SELECT_CC, n, lhs.Type, n[0], n[1], lhs, rhs, n[4]);
	}

	SDValue PromoteIntResSETCC(SDNode n)
	{
		int opNo = n.IsStrictFPOpcode ? 1 : 0;
		var inVT = n[opNo].Type;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		var svt = GetSetCCResultType(inVT);
		// If we got back a type that needs to be promoted, this likely means the
		// the input type also needs to be promoted. So get the promoted type for
		// the input and try the query again.
		if (GetTypeAction(svt) == .PromoteInteger)
		{
			if (GetTypeAction(inVT) == .PromoteInteger)
			{
				inVT = mTLI.GetTypeToTransformTo(inVT);
				svt = GetSetCCResultType(inVT);
			}
			else
			{
				// Input type isn't promoted, just use the default promoted type.
				svt = nvt;
			}
		}
		SDLoc loc = n;
		// Get the SETCC result using the canonical SETCC type.
		SDValue setCC = default;
		if (n.IsStrictFPOpcode)
		{
			let vts = mDAG.GetVTList(svt, MVT.Other);
			SDValue[?] opers = .(n[0], n[1], n[2], n[3]);
			setCC = mDAG.GetNode(n.mOpcode, loc, vts, opers, n.mFlags);
			// Legalize the chain result - switch anything that used the old chain to
			// use the new one.
			ReplaceValueWith(SDValue(n, 1), setCC.GetValue(1));
		}
		else
			setCC = mDAG.GetNode(n.mOpcode, loc, svt, n[0], n[1], n[2], n.mFlags);
		// Convert to the expected type.
		return mDAG.GetSExtOrTrunc(setCC, loc, nvt);
	}

	SDValue PromoteIntResISFPCLASS(SDNode n)
	{
		SDLoc loc = n;
		let arg = n[0];
		let test = n[1];
		let nResVT = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(ISD.IS_FPCLASS, loc, nResVT, arg, test);
	}

	SDValue PromoteIntResFFREXP(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(1));
		let type = n.GetType(0);
		SDLoc loc = n;
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(type, nvt), n[0]);
		ReplaceValueWith(SDValue(n, 0), res);
		return res.GetValue(1);
	}

	SDValue PromoteIntResSHL(SDNode n)
	{
		let lhs = GetPromotedInteger(n[0]);
		var rhs = n[1];
		if (n.mOpcode != ISD.VP_SHL)
		{
			if (GetTypeAction(rhs.Type) == .PromoteInteger)
				rhs = ZExtPromotedInteger(rhs);
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		}
		let mask = n[2];
		let evl = n[3];
		if (GetTypeAction(rhs.Type) == .PromoteInteger)
			rhs = VPZExtPromotedInteger(rhs, mask, evl);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, mask, evl);
	}

	SDValue PromoteIntResSIGNEXTENDINREG(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, n, op.Type, op, n[1]);
	}

	SDValue PromoteIntResSimpleIntBinOp(SDNode n)
	{
		// The input may have strange things in the top bits of the registers, but
		// these operations don't care.  They may have weird bits going out, but
		// that too is okay if they are integer operations.
		let lhs = GetPromotedInteger(n[0]);
		let rhs = GetPromotedInteger(n[1]);
		if (n.NumOperands == 2)
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, n[2], n[3]);
	}

	SDValue PromoteIntResSExtIntBinOp(SDNode n)
	{
		if (n.NumOperands == 2)
		{
			// Sign extend the input.
			let lhs = SExtPromotedInteger(n[0]);
			let rhs = SExtPromotedInteger(n[1]);
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		}
		let mask = n[2];
		let evl = n[3];
		// Sign extend the input.
		let lhs = VPSExtPromotedInteger(n[0], mask, evl);
		let rhs = VPSExtPromotedInteger(n[1], mask, evl);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, mask, evl);
	}

	SDValue PromoteIntResZExtIntBinOp(SDNode n)
	{
		if (n.NumOperands == 2)
		{
			// Zero extend the input.
			let lhs = ZExtPromotedInteger(n[0]);
			let rhs = ZExtPromotedInteger(n[1]);
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		}
		// Zero extend the input.
		let mask = n[2];
		let evl = n[3];
		let lhs = VPZExtPromotedInteger(n[0], mask, evl);
		let rhs = VPZExtPromotedInteger(n[1], mask, evl);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, mask, evl);
	}

	SDValue PromoteIntResUMINUMAX(SDNode n)
	{
		var lhs = n[0];
		var rhs = n[1];
		// It doesn't matter if we sign extend or zero extend in the inputs. So do
		// whatever is best for the target and the promoted operands.
		SExtOrZExtPromotedOperands(ref lhs, ref rhs);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
	}

	SDValue PromoteIntResSRA(SDNode n)
	{
		var rhs = n[1];
		if (n.mOpcode != ISD.VP_SRA)
		{
			// The input value must be properly sign extended.
			let lhs = SExtPromotedInteger(n[0]);
			if (GetTypeAction(rhs.Type) == .PromoteInteger)
				rhs = ZExtPromotedInteger(rhs);
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		}
		let mask = n[2];
		let evl = n[3];
		// The input value must be properly sign extended.
		let lhs = VPSExtPromotedInteger(n[0], mask, evl);
		if (GetTypeAction(rhs.Type) == .PromoteInteger)
			rhs = VPZExtPromotedInteger(rhs, mask, evl);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, mask, evl);
	}

	SDValue PromoteIntResSRL(SDNode n)
	{
		var rhs = n[1];
		if (n.mOpcode != ISD.VP_SRL)
		{
			// The input value must be properly zero extended.
			let lhs = ZExtPromotedInteger(n[0]);
			if (GetTypeAction(rhs.Type) == .PromoteInteger)
				rhs = ZExtPromotedInteger(rhs);
			return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs);
		}
		let mask = n[2];
		let evl = n[3];
		// The input value must be properly zero extended.
		let lhs = VPZExtPromotedInteger(n[0], mask, evl);
		if (GetTypeAction(rhs.Type) == .PromoteInteger)
			rhs = VPZExtPromotedInteger(rhs, mask, evl);
		return mDAG.GetNode(n.mOpcode, n, lhs.Type, lhs, rhs, mask, evl);
	}

	SDValue PromoteIntResRotate(SDNode n)
	{
		// Lower the rotate to shifts and ORs which can be promoted.
		let res = mTLI.ExpandROT(n, true, mDAG);
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	SDValue PromoteIntResFunnelShift(SDNode n)
	{
		var hi = GetPromotedInteger(n[0]);
		var lo = GetPromotedInteger(n[1]);
		var amt = n[2];
		if (GetTypeAction(amt.Type) == .PromoteInteger)
			amt = ZExtPromotedInteger(amt);
		let amtVT = amt.Type;
		SDLoc loc = n;
		let oldVT = n[0].Type;
		let type = lo.Type;
		int32 opcode = n.mOpcode;
		let isFSHR = opcode == ISD.FSHR;
		int oldBits = oldVT.ScalarBits;
		int newBits = type.ScalarBits;
		// Amount has to be interpreted modulo the old bit width.
		amt = mDAG.GetNode(ISD.UREM, loc, amtVT, amt, mDAG.GetConstant((uint64)oldBits, loc, amtVT));
		// If the promoted type is twice the size (or more), then we use the
		// traditional funnel 'double' shift codegen. This isn't necessary if the
		// shift amount is constant.
		// fshl(x,y,z) -> (((aext(x) << bw) | zext(y)) << (z % bw)) >> bw.
		// fshr(x,y,z) -> (((aext(x) << bw) | zext(y)) >> (z % bw)).
		if ((newBits >= (2 * oldBits)) && !(amt.mNode is ConstantSDNode) && !mTLI.IsOperationLegalOrCustom(opcode, type))
		{
			let hiShift = mDAG.GetShiftAmountConstant((uint64)oldBits, type, loc);
			hi = mDAG.GetNode(ISD.SHL, loc, type, hi, hiShift);
			lo = mDAG.GetZeroExtendInReg(lo, loc, oldVT);
			var res = mDAG.GetNode(ISD.OR, loc, type, hi, lo);
			res = mDAG.GetNode(isFSHR ? ISD.SRL : ISD.SHL, loc, type, res, amt);
			if (!isFSHR)
				res = mDAG.GetNode(ISD.SRL, loc, type, res, hiShift);
			return res;
		}
		// Shift Lo up to occupy the upper bits of the promoted type.
		lo = mDAG.GetNode(ISD.SHL, loc, type, lo, mDAG.GetShiftAmountConstant((uint64)(newBits - oldBits), type, loc));
		// Increase Amount to shift the result into the lower bits of the promoted
		// type.
		if (isFSHR)
			amt = mDAG.GetNode(ISD.ADD, loc, amtVT, amt, mDAG.GetConstant((uint64)(newBits - oldBits), loc, amtVT));
		return mDAG.GetNode(opcode, loc, type, hi, lo, amt);
	}

	/// A vp version of PromoteIntRes_FunnelShift.
	SDValue PromoteIntResVPFunnelShift(SDNode n)
	{
		var hi = GetPromotedInteger(n[0]);
		var lo = GetPromotedInteger(n[1]);
		var amt = n[2];
		let mask = n[3];
		let evl = n[4];
		if (GetTypeAction(amt.Type) == .PromoteInteger)
			amt = VPZExtPromotedInteger(amt, mask, evl);
		let amtVT = amt.Type;
		SDLoc loc = n;
		let oldVT = n[0].Type;
		let type = lo.Type;
		int32 opcode = n.mOpcode;
		let isFSHR = opcode == ISD.VP_FSHR;
		int oldBits = oldVT.ScalarBits;
		int newBits = type.ScalarBits;
		// Amount has to be interpreted modulo the old bit width.
		amt = mDAG.GetNode(ISD.VP_UREM, loc, amtVT, amt, mDAG.GetConstant((uint64)oldBits, loc, amtVT), mask, evl);
		// If the promoted type is twice the size (or more), then we use the
		// traditional funnel 'double' shift codegen. This isn't necessary if the
		// shift amount is constant.
		// fshl(x,y,z) -> (((aext(x) << bw) | zext(y)) << (z % bw)) >> bw.
		// fshr(x,y,z) -> (((aext(x) << bw) | zext(y)) >> (z % bw)).
		if ((newBits >= (2 * oldBits)) && !(amt.mNode is ConstantSDNode) && !mTLI.IsOperationLegalOrCustom(opcode, type))
		{
			let hiShift = mDAG.GetConstant((uint64)oldBits, loc, type);
			hi = mDAG.GetNode(ISD.VP_SHL, loc, type, hi, hiShift, mask, evl);
			lo = mDAG.GetVPZeroExtendInReg(lo, mask, evl, loc, oldVT);
			var res = mDAG.GetNode(ISD.VP_OR, loc, type, hi, lo, mask, evl);
			res = mDAG.GetNode(isFSHR ? ISD.VP_SRL : ISD.VP_SHL, loc, type, res, amt, mask, evl);
			if (!isFSHR)
				res = mDAG.GetNode(ISD.VP_SRL, loc, type, res, hiShift, mask, evl);
			return res;
		}
		// Shift Lo up to occupy the upper bits of the promoted type.
		let shiftOffset = mDAG.GetConstant((uint64)(newBits - oldBits), loc, amtVT);
		lo = mDAG.GetNode(ISD.VP_SHL, loc, type, lo, shiftOffset, mask, evl);
		// Increase Amount to shift the result into the lower bits of the promoted
		// type.
		if (isFSHR)
			amt = mDAG.GetNode(ISD.VP_ADD, loc, amtVT, amt, shiftOffset, mask, evl);
		return mDAG.GetNode(opcode, loc, type, hi, lo, amt, mask, evl);
	}

	SDValue PromoteIntResCLMUL(SDNode n)
	{
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		let oldVT = n[0].Type;
		let type = mTLI.GetTypeToTransformTo(oldVT);
		if (opcode == ISD.CLMUL)
		{
			if (!mTLI.IsOperationLegalOrCustomOrPromote(ISD.CLMUL, type))
			{
				let res = mTLI.ExpandCLMUL(n, mDAG);
				if (res.IsValid)
					return mDAG.GetNode(ISD.ANY_EXTEND, loc, type, res);
			}
			let x = GetPromotedInteger(n[0]);
			let y = GetPromotedInteger(n[1]);
			return mDAG.GetNode(ISD.CLMUL, loc, type, x, y);
		}
		let x = ZExtPromotedInteger(n[0]);
		let y = ZExtPromotedInteger(n[1]);
		int oldBits = oldVT.ScalarBits;
		int newBits = type.ScalarBits;
		if (newBits < (2 * oldBits))
		{
			let clmul = mDAG.GetNode(ISD.CLMUL, loc, type, x, y);
			var shAmt = (opcode == ISD.CLMULH) ? oldBits : (oldBits - 1);
			let lo = mDAG.GetNode(ISD.SRL, loc, type, clmul, mDAG.GetShiftAmountConstant((uint64)shAmt, type, loc));
			let clmulh = mDAG.GetNode(ISD.CLMULH, loc, type, x, y);
			shAmt = (opcode == ISD.CLMULH) ? (newBits - oldBits) : ((newBits - oldBits) + 1);
			let hi = mDAG.GetNode(ISD.SHL, loc, type, clmulh, mDAG.GetShiftAmountConstant((uint64)shAmt, type, loc));
			return mDAG.GetNode(ISD.OR, loc, type, lo, hi);
		}
		let clmul = mDAG.GetNode(ISD.CLMUL, loc, type, x, y);
		var shAmt = (opcode == ISD.CLMULH) ? oldBits : (oldBits - 1);
		return mDAG.GetNode(ISD.SRL, loc, type, clmul, mDAG.GetShiftAmountConstant((uint64)shAmt, type, loc));
	}

	SDValue PromoteIntResTRUNCATE(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDValue res = default;
		let inOp = n[0];
		SDLoc loc = n;
		switch (GetTypeAction(inOp.Type))
		{
		case .Legal, .ExpandInteger:
			res = inOp;
		case .PromoteInteger:
			res = GetPromotedInteger(inOp);
		case .SplitVector:
			let inVT = inOp.Type;
			let numElts = inVT.Count;
			SDValue eOp1 = default;
			SDValue eOp2 = default;
			GetSplitVector(inOp, ref eOp1, ref eOp2);
			let halfNVT = EVT.Vector(nvt.Scalar, (numElts / 2), inVT.IsScalableVector);
			if (n.mOpcode == ISD.TRUNCATE)
			{
				eOp1 = mDAG.GetNode(ISD.TRUNCATE, loc, halfNVT, eOp1);
				eOp2 = mDAG.GetNode(ISD.TRUNCATE, loc, halfNVT, eOp2);
			}
			else
			{
				SDValue maskLo = default;
				SDValue maskHi = default;
				SDValue evlLo = default;
				SDValue evlHi = default;
				(maskLo, maskHi) = SplitMask(n[1]);
				(evlLo, evlHi) = mDAG.SplitEVL(n[2], n.GetType(0), loc);
				eOp1 = mDAG.GetNode(ISD.VP_TRUNCATE, loc, halfNVT, eOp1, maskLo, evlLo);
				eOp2 = mDAG.GetNode(ISD.VP_TRUNCATE, loc, halfNVT, eOp2, maskHi, evlHi);
			}
			return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, nvt, eOp1, eOp2);
		// TODO: VP_TRUNCATE need to handle when TypeWidenVector access to some
		// targets.
		case .WidenVector:
			let wideInOp = GetWidenedVector(inOp);
			// Truncate widened InOp.
			let numElem = wideInOp.Type.Count;
			let truncVT = EVT.Vector(n.GetType(0).Scalar, numElem, wideInOp.Type.IsScalableVector);
			let wideTrunc = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, wideInOp);
			// Zero extend so that the elements are of same type as those of NVT
			let extVT = EVT.Vector(nvt.Scalar, numElem, wideInOp.Type.IsScalableVector);
			let wideExt = mDAG.GetNode(ISD.ZERO_EXTEND, loc, extVT, wideTrunc);
			// Extract the low NVT subvector.
			let zeroIdx = mDAG.GetVectorIdxConstant(0, loc);
			return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, wideExt, zeroIdx);
		default:
			Runtime.FatalError("Unknown type action!");
		}
		// Truncate to NVT instead of VT
		if (n.mOpcode == ISD.VP_TRUNCATE)
			return mDAG.GetNode(ISD.VP_TRUNCATE, loc, nvt, res, n[1], n[2]);
		return mDAG.GetNode(ISD.TRUNCATE, loc, nvt, res);
	}

	SDValue PromoteIntResUADDSUBO(SDNode n, int resNo)
	{
		if (resNo == 1)
			return PromoteIntResOverflow(n);
		// The operation overflowed iff the result in the larger type is not the
		// zero extension of its truncation to the original type.
		let lhs = ZExtPromotedInteger(n[0]);
		let rhs = ZExtPromotedInteger(n[1]);
		let ovt = n[0].Type;
		let nvt = lhs.Type;
		SDLoc loc = n;
		// Do the arithmetic in the larger type.
		int32 opcode = (n.mOpcode == ISD.UADDO) ? ISD.ADD : ISD.SUB;
		let res = mDAG.GetNode(opcode, loc, nvt, lhs, rhs);
		// Calculate the overflow flag: zero extend the arithmetic result from
		// the original type.
		var ofl = mDAG.GetZeroExtendInReg(res, loc, ovt);
		// Overflowed if and only if this is not equal to Res.
		ofl = mDAG.GetSetCC(loc, n.GetType(1), ofl, res, CondCode.SETNE);
		// Use the calculated overflow everywhere.
		ReplaceValueWith(SDValue(n, 1), ofl);
		return res;
	}

	/// Handle promotion for the ADDE/SUBE/UADDO_CARRY/USUBO_CARRY nodes. Notice that
	/// the third operand of ADDE/SUBE nodes is carry flag, which differs from
	/// the UADDO_CARRY/USUBO_CARRY nodes in that the third operand is carry Boolean.
	SDValue PromoteIntResUADDSUBOCARRY(SDNode n, int resNo)
	{
		if (resNo == 1)
			return PromoteIntResOverflow(n);
		// We need to sign-extend the operands so the carry value computed by the
		// wide operation will be equivalent to the carry value computed by the
		// narrow operation.
		// An UADDO_CARRY can generate carry only if any of the operands has its
		// most significant bit set. Sign extension propagates the most significant
		// bit into the higher bits which means the extra bit that the narrow
		// addition would need (i.e. the carry) will be propagated through the higher
		// bits of the wide addition.
		// A USUBO_CARRY can generate borrow only if LHS < RHS and this property will
		// be preserved by sign extension.
		let lhs = SExtPromotedInteger(n[0]);
		let rhs = SExtPromotedInteger(n[1]);
		EVT[?] valueVTs = .(lhs.Type, n.GetType(1));
		// Do the arithmetic in the wide type.
		let res = mDAG.GetNode(n.mOpcode, n, mDAG.GetVTList(valueVTs), lhs, rhs, n[2]);
		// Update the users of the original carry/borrow value.
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return SDValue(res.mNode, 0);
	}

	SDValue PromoteIntResSADDSUBOCARRY(SDNode n, int resNo)
	{
		return PromoteIntResOverflow(n);
	}

	SDValue PromoteIntResABS(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		// If a larger ABS or SMAX isn't supported by the target, try to expand now.
		// If we expand later we'll end up sign extending more than just the sra input
		// in sra+xor+sub expansion.
		if (!ovt.IsVector && !mTLI.IsOperationLegalOrCustomOrPromote(ISD.ABS, nvt) && !mTLI.IsOperationLegal(ISD.SMAX, nvt))
		{
			let res = mTLI.ExpandABS(n, mDAG);
			if (res.IsValid)
				return mDAG.GetNode(ISD.ANY_EXTEND, n, nvt, res);
		}
		let op0 = SExtPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.ABS, n, op0.Type, op0);
	}

	SDValue PromoteIntResXMULO(SDNode n, int resNo)
	{
		// Promote the overflow bit trivially.
		if (resNo == 1)
			return PromoteIntResOverflow(n);
		var lhs = n[0];
		var rhs = n[1];
		SDLoc loc = n;
		let smallVT = lhs.Type;
		// To determine if the result overflowed in a larger type, we extend the
		// input to the larger type, do the multiply (checking if it overflows),
		// then also check the high bits of the result to see if overflow happened
		// there.
		if (n.mOpcode == ISD.SMULO)
		{
			lhs = SExtPromotedInteger(lhs);
			rhs = SExtPromotedInteger(rhs);
		}
		else
		{
			lhs = ZExtPromotedInteger(lhs);
			rhs = ZExtPromotedInteger(rhs);
		}
		let vts = mDAG.GetVTList(lhs.Type, n.GetType(1));
		let mul = mDAG.GetNode(n.mOpcode, loc, vts, lhs, rhs);
		// Overflow occurred if it occurred in the larger type, or if the high part
		// of the result does not zero/sign-extend the low part.  Check this second
		// possibility first.
		SDValue overflow = default;
		if (n.mOpcode == ISD.UMULO)
		{
			// Unsigned overflow occurred if the high part is non-zero.
			int shift = smallVT.ScalarBits;
			let hi = mDAG.GetNode(ISD.SRL, loc, mul.Type, mul, mDAG.GetShiftAmountConstant((uint64)shift, mul.Type, loc));
			overflow = mDAG.GetSetCC(loc, n.GetType(1), hi, mDAG.GetConstant(0, loc, hi.Type), CondCode.SETNE);
		}
		else
		{
			// Signed overflow occurred if the high part does not sign extend the low.
			let sExt = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, mul.Type, mul, mDAG.GetValueType(smallVT));
			overflow = mDAG.GetSetCC(loc, n.GetType(1), sExt, mul, CondCode.SETNE);
		}
		// The only other way for overflow to occur is if the multiplication in the
		// larger type itself overflowed.
		overflow = mDAG.GetNode(ISD.OR, loc, n.GetType(1), overflow, SDValue(mul.mNode, 1));
		// Use the calculated overflow everywhere.
		ReplaceValueWith(SDValue(n, 1), overflow);
		return mul;
	}

	SDValue PromoteIntResUNDEF(SDNode n) => mDAG.GetUndef(mTLI.GetTypeToTransformTo(n.GetType(0)));

	SDValue PromoteIntResVSCALE(SDNode n)
	{
		let type = mTLI.GetTypeToTransformTo(n.GetType(0));
		let mulImm = n.GetConstantOperandAPInt(0);
		return mDAG.GetVScale(n, type, mulImm.SExt(type.Bits));
	}

	SDValue PromoteIntResVAARG(SDNode n)
	{
		var chain = n[0];
		// Get the chain.
		let ptr = n[1];
		// Get the pointer.
		let type = n.GetType(0);
		SDLoc loc = n;
		let regVT = mTLI.GetRegisterType(type);
		let numRegs = mTLI.GetNumRegisters(type);
		// The argument is passed as NumRegs registers of type RegVT.
		let parts = scope List<SDValue>()..Resize(numRegs);
		for (int i = 0; i < numRegs; i++)
		{
			parts[i] = mDAG.GetVAArg(regVT, loc, chain, ptr, n[2], (int)n.GetConstantOperand(3));
			chain = parts[i].GetValue(1);
		}
		// Handle endianness of the load.
		if (mDAG.mDataLayout.mBigEndian)
		{
			for (int i < numRegs / 2)
				Swap!(parts[i], parts[numRegs - 1 - i]);
		}
		// Assemble the parts in the promoted type.
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		var res = mDAG.GetNode(ISD.ZERO_EXTEND, loc, nvt, parts[0]);
		for (int i = 1; i < numRegs; i++)
		{
			var part = mDAG.GetNode(ISD.ZERO_EXTEND, loc, nvt, parts[i]);
			// Shift it to the right position and "or" it in.
			part = mDAG.GetNode(ISD.SHL, loc, nvt, part, mDAG.GetShiftAmountConstant((uint64)(i * regVT.Bits), nvt, loc));
			res = mDAG.GetNode(ISD.OR, loc, nvt, res, part);
		}
		// Modified the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
		return res;
	}

	///  Integer Operand Promotion
	/// PromoteIntegerOperand - This method is called when the specified operand of
	/// the specified node is found to need promotion.  At this point, all of the
	/// result types of the node are known to be legal, but other operands of the
	/// node may need promotion or expansion as well as the specified one.
	bool PromoteIntegerOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		switch (n.mOpcode)
		{
		case ISD.ANY_EXTEND:
			res = PromoteIntOpANYEXTEND(n);
		case ISD.ATOMIC_STORE:
			res = PromoteIntOpATOMICSTORE((AtomicSDNode)n);
		case ISD.BITCAST:
			res = PromoteIntOpBITCAST(n);
		case ISD.BR_CC:
			res = PromoteIntOpBRCC(n, opNo);
		case ISD.BRCOND:
			res = PromoteIntOpBRCOND(n, opNo);
		case ISD.BUILD_PAIR:
			res = PromoteIntOpBUILDPAIR(n);
		case ISD.BUILD_VECTOR:
			res = PromoteIntOpBUILDVECTOR(n);
		case ISD.CONCAT_VECTORS:
			res = PromoteIntOpCONCATVECTORS(n);
		case ISD.EXTRACT_VECTOR_ELT:
			res = PromoteIntOpEXTRACTVECTORELT(n);
		case ISD.FAKE_USE:
			res = PromoteIntOpFAKEUSE(n);
		case ISD.INSERT_VECTOR_ELT:
			res = PromoteIntOpINSERTVECTORELT(n, opNo);
		case ISD.SPLAT_VECTOR, ISD.SCALAR_TO_VECTOR:
			res = PromoteIntOpScalarOp(n);
		case ISD.VSELECT, ISD.SELECT:
			res = PromoteIntOpSELECT(n, opNo);
		case ISD.SELECT_CC:
			res = PromoteIntOpSELECTCC(n, opNo);
		case ISD.VP_SETCC, ISD.SETCC:
			res = PromoteIntOpSETCC(n, opNo);
		case ISD.SIGN_EXTEND:
			res = PromoteIntOpSIGNEXTEND(n);
		case ISD.VP_SIGN_EXTEND:
			res = PromoteIntOpVPSIGNEXTEND(n);
		case ISD.VP_SINT_TO_FP, ISD.SINT_TO_FP:
			res = PromoteIntOpSINTTOFP(n);
		case ISD.STRICT_SINT_TO_FP:
			res = PromoteIntOpSTRICTSINTTOFP(n);
		case ISD.STORE:
			res = PromoteIntOpSTORE((StoreSDNode)n, opNo);
		case ISD.VP_STORE:
			res = PromoteIntOpVPSTORE((VPLoadStoreSDNode)n, opNo);
		case ISD.MSTORE:
			res = PromoteIntOpMSTORE((MaskedStoreSDNode)n, opNo);
		case ISD.MLOAD:
			res = PromoteIntOpMLOAD((MaskedLoadSDNode)n, opNo);
		case ISD.MGATHER:
			res = PromoteIntOpMGATHER((MaskedGatherSDNode)n, opNo);
		case ISD.MSCATTER:
			res = PromoteIntOpMSCATTER((MaskedScatterSDNode)n, opNo);
		case ISD.VECTOR_COMPRESS:
			res = PromoteIntOpVECTORCOMPRESS(n, opNo);
		case ISD.VP_TRUNCATE, ISD.TRUNCATE:
			res = PromoteIntOpTRUNCATE(n);
		case ISD.BF16_TO_FP, ISD.FP16_TO_FP, ISD.VP_UINT_TO_FP, ISD.UINT_TO_FP:
			res = PromoteIntOpUINTTOFP(n);
		case ISD.STRICT_FP16_TO_FP, ISD.STRICT_UINT_TO_FP:
			res = PromoteIntOpSTRICTUINTTOFP(n);
		case ISD.ZERO_EXTEND:
			res = PromoteIntOpZEROEXTEND(n);
		case ISD.VP_ZERO_EXTEND:
			res = PromoteIntOpVPZEROEXTEND(n);
		case ISD.EXTRACT_SUBVECTOR:
			res = PromoteIntOpEXTRACTSUBVECTOR(n);
		case ISD.INSERT_SUBVECTOR:
			res = PromoteIntOpINSERTSUBVECTOR(n);
		case ISD.SHL, ISD.SRA, ISD.SRL, ISD.ROTL, ISD.ROTR, ISD.SSHLSAT, ISD.USHLSAT:
			res = PromoteIntOpShift(n);
		case ISD.SCMP, ISD.UCMP:
			res = PromoteIntOpCMP(n);
		case ISD.FSHL, ISD.FSHR:
			res = PromoteIntOpFunnelShift(n);
		case ISD.FRAMEADDR, ISD.RETURNADDR:
			res = PromoteIntOpFRAMERETURNADDR(n);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			res = PromoteIntOpFIX(n);
		case ISD.FPOWI, ISD.STRICT_FPOWI, ISD.FLDEXP, ISD.STRICT_FLDEXP:
			res = PromoteIntOpExpOp(n);
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN,
			ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN:
			res = PromoteIntOpVECREDUCE(n);
		case ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN,
			ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN:
			res = PromoteIntOpVPREDUCE(n, opNo);
		case ISD.SET_ROUNDING:
			res = PromoteIntOpSETROUNDING(n);
		case ISD.STACKMAP:
			res = PromoteIntOpSTACKMAP(n, opNo);
		case ISD.PATCHPOINT:
			res = PromoteIntOpPATCHPOINT(n, opNo);
		case ISD.WRITE_REGISTER:
			res = PromoteIntOpWRITEREGISTER(n, opNo);
		case ISD.EXPERIMENTAL_VP_STRIDED_LOAD, ISD.EXPERIMENTAL_VP_STRIDED_STORE:
			res = PromoteIntOpVPSTRIDED(n, opNo);
		case ISD.EXPERIMENTAL_VP_SPLICE:
			res = PromoteIntOpVPSPLICE(n, opNo);
		case ISD.EXPERIMENTAL_VECTOR_HISTOGRAM:
			res = PromoteIntOpVECTORHISTOGRAM(n, opNo);
		case ISD.VECTOR_FIND_LAST_ACTIVE:
			res = PromoteIntOpVECTORFINDLASTACTIVE(n, opNo);
		case ISD.GET_ACTIVE_LANE_MASK:
			res = PromoteIntOpGETACTIVELANEMASK(n);
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA:
			res = PromoteIntOpPARTIALREDUCEMLA(n);
		default:
			CodeGenError.Fatal("Do not know how to promote this operator's operand!");
		}
		// If the result is null, the sub-method took care of registering results etc.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this.
		if (res.mNode == n)
			return true;
		let isStrictFp = n.IsStrictFPOpcode;
		ReplaceValueWith(SDValue(n, 0), res);
		if (isStrictFp)
			ReplaceValueWith(SDValue(n, 1), SDValue(res.mNode, 1));
		return false;
	}

	/// These operands can be either sign extended or zero extended as long as we
	/// treat them the same. If an extension is free, choose that. Otherwise, follow
	/// target preference.
	void SExtOrZExtPromotedOperands(ref SDValue lhs, ref SDValue rhs)
	{
		let opL = GetPromotedInteger(lhs);
		let opR = GetPromotedInteger(rhs);
		if (mTLI.IsSExtCheaperThanZExt(lhs.Type, opL.Type))
		{
			// The target would prefer to promote the comparison operand with sign
			// extension. Honor that unless the promoted values are already zero
			// extended.
			let opLEffectiveBits = mDAG.ComputeKnownBits(opL).CountMaxActiveBits;
			let opREffectiveBits = mDAG.ComputeKnownBits(opR).CountMaxActiveBits;
			if ((opLEffectiveBits <= lhs.ScalarBits) && (opREffectiveBits <= rhs.ScalarBits))
			{
				lhs = opL;
				rhs = opR;
				return;
			}
			// The promoted values aren't zero extended, use a sext_inreg.
			lhs = SExtPromotedInteger(lhs);
			rhs = SExtPromotedInteger(rhs);
			return;
		}
		// Prefer to promote the comparison operand with zero extension.
		// If the width of OpL/OpR excluding the duplicated sign bits is no greater
		// than the width of LHS/RHS, we can avoid/ inserting a zext_inreg operation
		// that we might not be able to remove.
		let opLEffectiveBits = mDAG.ComputeMaxSignificantBits(opL);
		let opREffectiveBits = mDAG.ComputeMaxSignificantBits(opR);
		if ((opLEffectiveBits <= lhs.ScalarBits) && (opREffectiveBits <= rhs.ScalarBits))
		{
			lhs = opL;
			rhs = opR;
			return;
		}
		// Otherwise, use zext_inreg.
		lhs = ZExtPromotedInteger(lhs);
		rhs = ZExtPromotedInteger(rhs);
	}

	/// PromoteSetCCOperands - Promote the operands of a comparison.  This code is
	/// shared among BR_CC, SELECT_CC, and SETCC handlers.
	void PromoteSetCCOperands(ref SDValue lhs, ref SDValue rhs, CondCode ccCode)
	{
		// We have to insert explicit sign or zero extends. Note that we could
		// insert sign extends for ALL conditions. For those operations where either
		// zero or sign extension would be valid, we ask the target which extension
		// it would prefer.
		// Signed comparisons always require sign extension.
		if (ccCode.IsSignedInt)
		{
			lhs = SExtPromotedInteger(lhs);
			rhs = SExtPromotedInteger(rhs);
			return;
		}
		SExtOrZExtPromotedOperands(ref lhs, ref rhs);
	}

	SDValue PromoteIntOpANYEXTEND(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		return mDAG.GetNode(ISD.ANY_EXTEND, n, n.GetType(0), op);
	}

	SDValue PromoteIntOpATOMICSTORE(AtomicSDNode n)
	{
		let op1 = GetPromotedInteger(n[1]);
		return mDAG.GetAtomic(n.mOpcode, n, n.mMemoryVT, n.Chain, op1, n.BasePtr, n.mMMO);
	}

	SDValue PromoteIntOpBITCAST(SDNode n)
	{
		let outVT = n.GetType(0);
		let inOp = n[0];
		let inVT = inOp.Type;
		let nInVT = mTLI.GetTypeToTransformTo(inVT);
		SDLoc loc = n;
		switch (GetTypeAction(inVT))
		{
		case .PromoteInteger:
			// TODO: Handle big endian & vector input type.
			if (outVT.IsVector && !inVT.IsVector && !mDAG.mDataLayout.mBigEndian)
			{
				let eltVT = outVT.Scalar;
				let eltSize = eltVT.Bits;
				let nInSize = nInVT.Bits;
				if (nInVT.SizeFactor(eltVT) != 0)
				{
					int numEltsWithPadding = nInVT.SizeFactor(eltVT);
					let wideVecVT = EVT.Vector(eltVT, numEltsWithPadding);
					if (IsTypeLegal(wideVecVT))
					{
						let promoted = GetPromotedInteger(inOp);
						let cast = mDAG.GetNode(ISD.BITCAST, loc, wideVecVT, promoted);
						return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT, cast, mDAG.GetVectorIdxConstant(0, loc));
					}
				}
			}
		default:
			break;
		}
		// This should only occur in unusual situations like bitcasting to an
		// x86_fp80, so just turn it into a store+load
		return CreateStackStoreLoad(inOp, outVT);
	}

	SDValue PromoteIntOpBRCC(SDNode n, int opNo)
	{
		var lhs = n[2];
		var rhs = n[3];
		PromoteSetCCOperands(ref lhs, ref rhs, ((CondCodeSDNode)n[1].mNode).mCondition);
		// The chain (Op#0), CC (#1) and basic block destination (Op#4) are always
		// legal types.
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], n[1], lhs, rhs, n[4]), 0);
	}

	SDValue PromoteIntOpBRCOND(SDNode n, int opNo)
	{
		// Promote all the way up to the canonical SetCC type.
		let cond = PromoteTargetBoolean(n[1], MVT.Other);
		// The chain (Op#0) and basic block destination (Op#2) are always legal types.
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], cond, n[2]), 0);
	}

	SDValue PromoteIntOpBUILDPAIR(SDNode n)
	{
		// Since the result type is legal, the operands must promote to it.
		let ovt = n[0].Type;
		let lo = ZExtPromotedInteger(n[0]);
		var hi = GetPromotedInteger(n[1]);
		SDLoc loc = n;
		hi = mDAG.GetNode(ISD.SHL, loc, n.GetType(0), hi, mDAG.GetShiftAmountConstant((uint64)ovt.Bits, n.GetType(0), loc));
		return mDAG.GetNode(ISD.OR, loc, n.GetType(0), lo, hi);
	}

	SDValue PromoteIntOpBUILDVECTOR(SDNode n)
	{
		// The vector type is legal but the element type is not.  This implies
		// that the vector is a power-of-two in length and that the element
		// type does not have a strange size (eg: it is not i1).
		let vecVT = n.GetType(0);
		let numElts = vecVT.Count;
		// Promote the inserted value.  The type does not need to match the
		// vector element type.  Check that any extra bits introduced will be
		// truncated away.
		let newOps = scope List<SDValue>();
		for (int i = 0; i < numElts; i++)
			newOps.Add(GetPromotedInteger(n[i]));
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpINSERTVECTORELT(SDNode n, int opNo)
	{
		if (opNo == 1)
		{
			// Promote the inserted value.  This is valid because the type does not
			// have to match the vector element type.
			// Check that any extra bits introduced will be truncated away.
			return SDValue(mDAG.UpdateNodeOperands(n, n[0], GetPromotedInteger(n[1]), n[2]), 0);
		}
		// Promote the index.
		let idx = mDAG.GetZExtOrTrunc(n[2], n, mTLI.GetVectorIdxTy(mDAG.mDataLayout));
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], n[1], idx), 0);
	}

	SDValue PromoteIntOpScalarOp(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		// Integer SPLAT_VECTOR/SCALAR_TO_VECTOR operands are implicitly truncated,
		// so just promote the operand in place.
		return SDValue(mDAG.UpdateNodeOperands(n, op), 0);
	}

	SDValue PromoteIntOpSELECT(SDNode n, int opNo)
	{
		var cond = n[0];
		let opTy = n[1].Type;
		if (n.mOpcode == ISD.VSELECT)
		{
			let res = WidenVSELECTMask(n);
			if (res.IsValid)
				return mDAG.GetNode(n.mOpcode, n, n.GetType(0), res, n[1], n[2]);
		}
		// Promote all the way up to the canonical SetCC type.
		let opVT = (n.mOpcode == ISD.SELECT) ? opTy.Scalar : opTy;
		cond = PromoteTargetBoolean(cond, opVT);
		return SDValue(mDAG.UpdateNodeOperands(n, cond, n[1], n[2]), 0);
	}

	SDValue PromoteIntOpSELECTCC(SDNode n, int opNo)
	{
		var lhs = n[0];
		var rhs = n[1];
		PromoteSetCCOperands(ref lhs, ref rhs, ((CondCodeSDNode)n[4].mNode).mCondition);
		// The CC (#4) and the possible return values (#2 and #3) have legal types.
		return SDValue(mDAG.UpdateNodeOperands(n, lhs, rhs, n[2], n[3], n[4]), 0);
	}

	SDValue PromoteIntOpSETCC(SDNode n, int opNo)
	{
		var lhs = n[0];
		var rhs = n[1];
		PromoteSetCCOperands(ref lhs, ref rhs, ((CondCodeSDNode)n[2].mNode).mCondition);
		// The CC (#2) is always legal.
		if (n.mOpcode == ISD.SETCC)
			return SDValue(mDAG.UpdateNodeOperands(n, lhs, rhs, n[2]), 0);
		return SDValue(mDAG.UpdateNodeOperands(n, lhs, rhs, n[2], n[3], n[4]), 0);
	}

	SDValue PromoteIntOpShift(SDNode n) => SDValue(mDAG.UpdateNodeOperands(n, n[0], ZExtPromotedInteger(n[1])), 0);

	SDValue PromoteIntOpCMP(SDNode n)
	{
		var lhs = n[0];
		var rhs = n[1];
		if (n.mOpcode == ISD.SCMP)
		{
			lhs = SExtPromotedInteger(lhs);
			rhs = SExtPromotedInteger(rhs);
		}
		else
			SExtOrZExtPromotedOperands(ref lhs, ref rhs);
		return SDValue(mDAG.UpdateNodeOperands(n, lhs, rhs), 0);
	}

	SDValue PromoteIntOpFunnelShift(SDNode n) => SDValue(mDAG.UpdateNodeOperands(n, n[0], n[1], ZExtPromotedInteger(n[2])), 0);

	SDValue PromoteIntOpSIGNEXTEND(SDNode n)
	{
		var op = GetPromotedInteger(n[0]);
		SDLoc loc = n;
		op = mDAG.GetNode(ISD.ANY_EXTEND, loc, n.GetType(0), op);
		return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, op.Type, op, mDAG.GetValueType(n[0].Type));
	}

	SDValue PromoteIntOpVPSIGNEXTEND(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var op = GetPromotedInteger(n[0]);
		// FIXME: There is no VP_ANY_EXTEND yet.
		op = mDAG.GetNode(ISD.VP_ZERO_EXTEND, loc, type, op, n[1], n[2]);
		int diff = type.ScalarBits - n[0].ScalarBits;
		let shAmt = mDAG.GetShiftAmountConstant((uint64)diff, type, loc);
		// FIXME: There is no VP_SIGN_EXTEND_INREG so use a pair of shifts.
		let shl = mDAG.GetNode(ISD.VP_SHL, loc, type, op, shAmt, n[1], n[2]);
		return mDAG.GetNode(ISD.VP_SRA, loc, type, shl, shAmt, n[1], n[2]);
	}

	SDValue PromoteIntOpSINTTOFP(SDNode n)
	{
		if (n.mOpcode == ISD.VP_SINT_TO_FP)
			return SDValue(mDAG.UpdateNodeOperands(n, SExtPromotedInteger(n[0]), n[1], n[2]), 0);
		return SDValue(mDAG.UpdateNodeOperands(n, SExtPromotedInteger(n[0])), 0);
	}

	SDValue PromoteIntOpSTRICTSINTTOFP(SDNode n) => SDValue(mDAG.UpdateNodeOperands(n, n[0], SExtPromotedInteger(n[1])), 0);

	SDValue PromoteIntOpSTORE(StoreSDNode n, int opNo)
	{
		let ch = n.Chain;
		let ptr = n.BasePtr;
		SDLoc loc = n;
		let val = GetPromotedInteger(n.Val);
		// Get promoted value.
		// Truncate the value and store the result.
		return mDAG.GetTruncStore(ch, loc, val, ptr, n.mMemoryVT, n.mMMO);
	}

	SDValue PromoteIntOpVPSTORE(VPLoadStoreSDNode n, int opNo)
	{
		let dataOp = GetPromotedInteger(n.Val);
		return mDAG.GetTruncStoreVP(n.Chain, n, dataOp, n.BasePtr, n.Mask, n.VectorLength, n.mMemoryVT, n.mMMO, n.IsCompressingStore);
	}

	SDValue PromoteIntOpMSTORE(MaskedStoreSDNode n, int opNo)
	{
		var dataOp = n.Val;
		var mask = n.Mask;
		if (opNo == 4)
		{
			// The Mask. Update in place.
			let dataVT = dataOp.Type;
			mask = PromoteTargetBoolean(mask, dataVT);
			let newOps = scope List<SDValue>(n.Operands);
			newOps[4] = mask;
			return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
		}
		dataOp = GetPromotedInteger(dataOp);
		return mDAG.GetMaskedStore(n.Chain, n, dataOp, n.BasePtr, n.Offset, mask, n.mMemoryVT, n.mMMO, n.AddressingMode, true, n.IsCompressingStore);
	}

	SDValue PromoteIntOpMLOAD(MaskedLoadSDNode n, int opNo)
	{
		let dataVT = n.GetType(0);
		let mask = PromoteTargetBoolean(n[opNo], dataVT);
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = mask;
		let res = mDAG.UpdateNodeOperands(n, newOps);
		if (res == n)
			return SDValue(res, 0);
		// Update triggered CSE, do our own replacement since caller can't.
		ReplaceValueWith(SDValue(n, 0), SDValue(res, 0));
		ReplaceValueWith(SDValue(n, 1), SDValue(res, 1));
		return default;
	}

	SDValue PromoteIntOpMGATHER(MaskedGatherSDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		if (opNo == 2)
		{
			// The Mask
			let dataVT = n.GetType(0);
			newOps[opNo] = PromoteTargetBoolean(n[opNo], dataVT);
		}
		else if (opNo == 4)
		{
			// The Index
			if (n.IsIndexSigned)
				newOps[opNo] = SExtPromotedInteger(n[opNo]);
			else
				newOps[opNo] = ZExtPromotedInteger(n[opNo]);
		}
		else
			newOps[opNo] = GetPromotedInteger(n[opNo]);
		let res = mDAG.UpdateNodeOperands(n, newOps);
		if (res == n)
			return SDValue(res, 0);
		// Update triggered CSE, do our own replacement since caller can't.
		ReplaceValueWith(SDValue(n, 0), SDValue(res, 0));
		ReplaceValueWith(SDValue(n, 1), SDValue(res, 1));
		return default;
	}

	SDValue PromoteIntOpMSCATTER(MaskedScatterSDNode n, int opNo)
	{
		var truncateStore = n.IsTruncatingStore;
		let newOps = scope List<SDValue>(n.Operands);
		if (opNo == 2)
		{
			// The Mask
			let dataVT = n.Val.Type;
			newOps[opNo] = PromoteTargetBoolean(n[opNo], dataVT);
		}
		else if (opNo == 4)
		{
			// The Index
			if (n.IsIndexSigned)
				newOps[opNo] = SExtPromotedInteger(n[opNo]);
			else
				newOps[opNo] = ZExtPromotedInteger(n[opNo]);
		}
		else
		{
			newOps[opNo] = GetPromotedInteger(n[opNo]);
			truncateStore = true;
		}
		return mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), n.mMemoryVT, n, newOps, n.mMMO, n.IndexType, truncateStore);
	}

	SDValue PromoteIntOpVECTORCOMPRESS(SDNode n, int opNo)
	{
		let vec = n[0];
		let type = vec.Type;
		let passthru = n[2];
		let mask = PromoteTargetBoolean(n[1], type);
		return mDAG.GetNode(ISD.VECTOR_COMPRESS, n, type, vec, mask, passthru);
	}

	SDValue PromoteIntOpTRUNCATE(SDNode n)
	{
		let op = GetPromotedInteger(n[0]);
		if (n.mOpcode == ISD.VP_TRUNCATE)
			return mDAG.GetNode(ISD.VP_TRUNCATE, n, n.GetType(0), op, n[1], n[2]);
		return mDAG.GetNode(ISD.TRUNCATE, n, n.GetType(0), op);
	}

	SDValue PromoteIntOpUINTTOFP(SDNode n)
	{
		if (n.mOpcode == ISD.VP_UINT_TO_FP)
			return SDValue(mDAG.UpdateNodeOperands(n, ZExtPromotedInteger(n[0]), n[1], n[2]), 0);
		return SDValue(mDAG.UpdateNodeOperands(n, ZExtPromotedInteger(n[0])), 0);
	}

	SDValue PromoteIntOpSTRICTUINTTOFP(SDNode n) => SDValue(mDAG.UpdateNodeOperands(n, n[0], ZExtPromotedInteger(n[1])), 0);

	SDValue PromoteIntOpZEROEXTEND(SDNode n)
	{
		SDLoc loc = n;
		let src = n[0];
		var op = GetPromotedInteger(src);
		let type = n.GetType(0);
		// If this zext has the nneg flag and the target prefers sext, see if the
		// promoted input is already sign extended.
		// TODO: Should we have some way to set nneg on ISD::AND instead?
		if (n.mFlags.Has(.NonNeg) && (op.Type == type) && mTLI.IsSExtCheaperThanZExt(src.Type, type))
		{
			let opEffectiveBits = mDAG.ComputeMaxSignificantBits(op);
			if (opEffectiveBits <= src.ScalarBits)
				return op;
		}
		op = mDAG.GetNode(ISD.ANY_EXTEND, loc, type, op);
		return mDAG.GetZeroExtendInReg(op, loc, src.Type);
	}

	SDValue PromoteIntOpVPZEROEXTEND(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		var op = GetPromotedInteger(n[0]);
		// FIXME: There is no VP_ANY_EXTEND yet.
		op = mDAG.GetNode(ISD.VP_ZERO_EXTEND, loc, type, op, n[1], n[2]);
		return mDAG.GetVPZeroExtendInReg(op, n[1], n[2], loc, n[0].Type);
	}

	SDValue PromoteIntOpFIX(SDNode n)
	{
		let op2 = ZExtPromotedInteger(n[2]);
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], n[1], op2), 0);
	}

	SDValue PromoteIntOpFRAMERETURNADDR(SDNode n)
	{
		// Promote the RETURNADDR/FRAMEADDR argument to a supported integer width.
		let op = ZExtPromotedInteger(n[0]);
		return SDValue(mDAG.UpdateNodeOperands(n, op), 0);
	}

	SDValue PromoteIntOpExpOp(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let chain = isStrict ? n[0] : SDValue();
		let isPowI = (n.mOpcode == ISD.FPOWI) || (n.mOpcode == ISD.STRICT_FPOWI);
		int opOffset = isStrict ? 1 : 0;
		// The integer operand is the last operand in FPOWI (or FLDEXP) (so the result
		// and floating point operand is already type legalized).
		let lc = isPowI ? RTLIB.GetFP("POWI", n.GetType(0)) : RTLIB.GetFP("LDEXP", n.GetType(0));
		let lcImpl = lc;
		if (!mTLI.HasLibcall(lcImpl))
		{
			// Scalarize vector FPOWI instead of promoting the type. This allows the
			// scalar FPOWIs to be visited and converted to libcalls before promoting
			// the type.
			// FIXME: This should be done in LegalizeVectorOps/LegalizeDAG, but call
			// lowering needs the unpromoted EVT.
			if (isPowI && n.GetType(0).IsVector)
				return mDAG.UnrollVectorOp(n);
			let newOps = scope List<SDValue>(n.Operands);
			newOps[1 + opOffset] = SExtPromotedInteger(n[1 + opOffset]);
			return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
		}
		// We can't just promote the exponent type in FPOWI, since we want to lower
		// the node to a libcall and we if we promote to a type larger than
		// sizeof(int) the libcall might not be according to the targets ABI. Instead
		// we rewrite to a libcall here directly, letting makeLibCall handle promotion
		// if the target accepts it according to shouldSignExtendTypeInLibCall.
		// The exponent should fit in a sizeof(int) type for the libcall to be valid.
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		SDValue[?] ops = .(n[0 + opOffset], n[1 + opOffset]);
		let tmp = mTLI.MakeLibCall(mDAG, lcImpl, n.GetType(0), ops, callOptions, n, chain);
		ReplaceValueWith(SDValue(n, 0), tmp.result);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return default;
	}

	static int32 GetExtendForIntVecReduction(SDNode n)
	{
		switch (n.mOpcode)
		{
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL,
			ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR:
			return ISD.ANY_EXTEND;
		case ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN:
			return ISD.SIGN_EXTEND;
		case ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN:
			return ISD.ZERO_EXTEND;
		default:
			Runtime.FatalError("Expected integer vector reduction");
		}
	}

	SDValue PromoteIntOpVectorReduction(SDNode n, SDValue v)
	{
		switch (GetExtendForIntVecReduction(n))
		{
		case ISD.ANY_EXTEND:
			return GetPromotedInteger(v);
		case ISD.SIGN_EXTEND:
			return SExtPromotedInteger(v);
		case ISD.ZERO_EXTEND:
			return ZExtPromotedInteger(v);
		default:
			Runtime.FatalError("Impossible extension kind for integer reduction");
		}
	}

	SDValue PromoteIntOpVECREDUCE(SDNode n)
	{
		SDLoc loc = n;
		var op = PromoteIntOpVectorReduction(n, n[0]);
		let origEltVT = n[0].Type.Scalar;
		let inVT = op.Type;
		let eltVT = inVT.Scalar;
		let resVT = n.GetType(0);
		int32 opcode = n.mOpcode;
		// An i1 vecreduce_xor is equivalent to vecreduce_add, use that instead if
		// vecreduce_xor is not legal
		if ((opcode == ISD.VECREDUCE_XOR) && (origEltVT == MVT.i1) && !mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_XOR, inVT) &&
			mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_ADD, inVT))
			opcode = ISD.VECREDUCE_ADD;
		else if ((opcode == ISD.VECREDUCE_OR) && (origEltVT == MVT.i1) && !mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_OR, inVT) &&
			mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_UMAX, inVT))
		{
			opcode = ISD.VECREDUCE_UMAX;
			// Can't use promoteTargetBoolean here because we still need
			// to either sign_ext or zero_ext in the undefined case.
			switch (mTLI.GetBooleanContents(inVT))
			{
			case BooleanContent.Undefined, BooleanContent.ZeroOrOne:
				op = ZExtPromotedInteger(n[0]);
			case BooleanContent.ZeroOrNegativeOne:
				op = SExtPromotedInteger(n[0]);
			}
		}
		else if ((opcode == ISD.VECREDUCE_AND) && (origEltVT == MVT.i1) && !mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_AND, inVT) &&
			mTLI.IsOperationLegalOrCustom(ISD.VECREDUCE_UMIN, inVT))
		{
			opcode = ISD.VECREDUCE_UMIN;
			// Can't use promoteTargetBoolean here because we still need
			// to either sign_ext or zero_ext in the undefined case.
			switch (mTLI.GetBooleanContents(inVT))
			{
			case BooleanContent.Undefined, BooleanContent.ZeroOrOne:
				op = ZExtPromotedInteger(n[0]);
			case BooleanContent.ZeroOrNegativeOne:
				op = SExtPromotedInteger(n[0]);
			}
		}
		if (resVT.BitsGE(eltVT))
			return mDAG.GetNode(opcode, n, resVT, op);
		// Result size must be >= element size. If this is not the case after
		// promotion, also promote the result type and then truncate.
		let reduce = mDAG.GetNode(opcode, loc, eltVT, op);
		return mDAG.GetNode(ISD.TRUNCATE, loc, resVT, reduce);
	}

	SDValue PromoteIntOpVPREDUCE(SDNode n, int opNo)
	{
		SDLoc loc = n;
		var op = n[opNo];
		let newOps = scope List<SDValue>(n.Operands);
		if (opNo == 2)
		{
			// Mask
			// Update in place.
			newOps[2] = PromoteTargetBoolean(op, n[1].Type);
			return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
		}
		op = PromoteIntOpVectorReduction(n, op);
		newOps[opNo] = op;
		let type = n.GetType(0);
		let eltVT = op.Type.Scalar;
		if (type.BitsGE(eltVT))
			return mDAG.GetNode(n.mOpcode, n, type, newOps);
		// Result size must be >= element/start-value size. If this is not the case
		// after promotion, also promote both the start value and result type and
		// then truncate.
		newOps[0] = mDAG.GetNode(GetExtendForIntVecReduction(n), loc, eltVT, n[0]);
		let reduce = mDAG.GetNode(n.mOpcode, loc, eltVT, newOps);
		return mDAG.GetNode(ISD.TRUNCATE, loc, type, reduce);
	}

	SDValue PromoteIntOpSETROUNDING(SDNode n)
	{
		let op = ZExtPromotedInteger(n[1]);
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], op), 0);
	}

	SDValue PromoteIntOpSTACKMAP(SDNode n, int opNo)
	{
		// Because the first two arguments are guaranteed legal.
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = GetPromotedInteger(newOps[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpPATCHPOINT(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = GetPromotedInteger(newOps[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpWRITEREGISTER(SDNode n, int opNo)
	{
		CodeGenError.Fatal("cannot use llvm.write_register with illegal type");
		return n[0];
	}

	SDValue PromoteIntOpVPSTRIDED(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = SExtPromotedInteger(n[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpVPSPLICE(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		if (opNo == 2)
		{
			// Offset operand
			newOps[opNo] = SExtPromotedInteger(n[opNo]);
			return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
		}
		newOps[opNo] = ZExtPromotedInteger(n[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpVECTORHISTOGRAM(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[1] = GetPromotedInteger(n[1]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpVECTORFINDLASTACTIVE(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = GetPromotedInteger(n[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpGETACTIVELANEMASK(SDNode n)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[0] = ZExtPromotedInteger(n[0]);
		newOps[1] = ZExtPromotedInteger(n[1]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue PromoteIntOpPARTIALREDUCEMLA(SDNode n)
	{
		let newOps = scope List<SDValue>(n.Operands);
		switch (n.mOpcode)
		{
		case ISD.PARTIAL_REDUCE_SMLA:
			newOps[1] = SExtPromotedInteger(n[1]);
			newOps[2] = SExtPromotedInteger(n[2]);
		case ISD.PARTIAL_REDUCE_UMLA:
			newOps[1] = ZExtPromotedInteger(n[1]);
			newOps[2] = ZExtPromotedInteger(n[2]);
		case ISD.PARTIAL_REDUCE_SUMLA:
			newOps[1] = SExtPromotedInteger(n[1]);
			newOps[2] = ZExtPromotedInteger(n[2]);
		default:
			Runtime.FatalError("unexpected opcode");
		}
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	///  Integer Result Expansion
	/// ExpandIntegerResult - This method is called when the specified result of the
	/// specified node is found to need expansion.  At this point, the node may also
	/// have invalid operands or may have other results that need promotion, we just
	/// know that (at least) one result needs expansion.
	void ExpandIntegerResult(SDNode n, int resNo)
	{
		SDValue lo = default;
		SDValue hi = default;
		lo = hi = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		case ISD.ARITH_FENCE:
			SplitResARITHFENCE(n, ref lo, ref hi);
		case ISD.MERGE_VALUES:
			SplitResMERGEVALUES(n, resNo, ref lo, ref hi);
		case ISD.SELECT:
			SplitResSelect(n, ref lo, ref hi);
		case ISD.SELECT_CC:
			SplitResSELECTCC(n, ref lo, ref hi);
		case ISD.POISON, ISD.UNDEF:
			SplitResUNDEF(n, ref lo, ref hi);
		case ISD.FREEZE:
			SplitResFREEZE(n, ref lo, ref hi);
		case ISD.SETCC:
			ExpandIntResSETCC(n, ref lo, ref hi);
		case ISD.BITCAST:
			ExpandResBITCAST(n, ref lo, ref hi);
		case ISD.BUILD_PAIR:
			ExpandResBUILDPAIR(n, ref lo, ref hi);
		case ISD.EXTRACT_ELEMENT:
			ExpandResEXTRACTELEMENT(n, ref lo, ref hi);
		case ISD.EXTRACT_VECTOR_ELT:
			ExpandResEXTRACTVECTORELT(n, ref lo, ref hi);
		case ISD.VAARG:
			ExpandResVAARG(n, ref lo, ref hi);
		case ISD.ANY_EXTEND:
			ExpandIntResANYEXTEND(n, ref lo, ref hi);
		case ISD.AssertSext:
			ExpandIntResAssertSext(n, ref lo, ref hi);
		case ISD.AssertZext:
			ExpandIntResAssertZext(n, ref lo, ref hi);
		case ISD.BITREVERSE:
			ExpandIntResBITREVERSE(n, ref lo, ref hi);
		case ISD.BSWAP:
			ExpandIntResBSWAP(n, ref lo, ref hi);
		case ISD.PARITY:
			ExpandIntResPARITY(n, ref lo, ref hi);
		case ISD.Constant:
			ExpandIntResConstant(n, ref lo, ref hi);
		case ISD.ABS:
			ExpandIntResABS(n, ref lo, ref hi);
		case ISD.ABDS, ISD.ABDU:
			ExpandIntResABD(n, ref lo, ref hi);
		case ISD.CTLZ_ZERO_UNDEF, ISD.CTLZ:
			ExpandIntResCTLZ(n, ref lo, ref hi);
		case ISD.CTPOP:
			ExpandIntResCTPOP(n, ref lo, ref hi);
		case ISD.CTTZ_ZERO_UNDEF, ISD.CTTZ:
			ExpandIntResCTTZ(n, ref lo, ref hi);
		case ISD.GET_ROUNDING:
			ExpandIntResGETROUNDING(n, ref lo, ref hi);
		case ISD.STRICT_FP_TO_SINT, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.FP_TO_UINT:
			ExpandIntResFPTOXINT(n, ref lo, ref hi);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			ExpandIntResFPTOXINTSAT(n, ref lo, ref hi);
		case ISD.STRICT_LROUND, ISD.STRICT_LRINT, ISD.LROUND, ISD.LRINT, ISD.STRICT_LLROUND, ISD.STRICT_LLRINT, ISD.LLROUND, ISD.LLRINT:
			ExpandIntResXROUNDXRINT(n, ref lo, ref hi);
		case ISD.LOAD:
			ExpandIntResLOAD((LoadSDNode)n, ref lo, ref hi);
		case ISD.MUL:
			ExpandIntResMUL(n, ref lo, ref hi);
		case ISD.READCYCLECOUNTER, ISD.READSTEADYCOUNTER:
			ExpandIntResREADCOUNTER(n, ref lo, ref hi);
		case ISD.SDIV:
			ExpandIntResSDIV(n, ref lo, ref hi);
		case ISD.SIGN_EXTEND:
			ExpandIntResSIGNEXTEND(n, ref lo, ref hi);
		case ISD.SIGN_EXTEND_INREG:
			ExpandIntResSIGNEXTENDINREG(n, ref lo, ref hi);
		case ISD.SREM:
			ExpandIntResSREM(n, ref lo, ref hi);
		case ISD.TRUNCATE:
			ExpandIntResTRUNCATE(n, ref lo, ref hi);
		case ISD.UDIV:
			ExpandIntResUDIV(n, ref lo, ref hi);
		case ISD.UREM:
			ExpandIntResUREM(n, ref lo, ref hi);
		case ISD.ZERO_EXTEND:
			ExpandIntResZEROEXTEND(n, ref lo, ref hi);
		case ISD.ATOMIC_LOAD:
			ExpandIntResATOMICLOAD(n, ref lo, ref hi);
		case ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_CLR, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND,
			ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX, ISD.ATOMIC_SWAP, ISD.ATOMIC_CMP_SWAP:
			let tmp = ExpandAtomic(n);
			SplitInteger(tmp.result, ref lo, ref hi);
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		case ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS:
			let an = (AtomicSDNode)n;
			let vts = mDAG.GetVTList(n.GetType(0), MVT.Other);
			let tmp = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP, n, an.mMemoryVT, vts, n[0], n[1], n[2], n[3], an.mMMO);
			// Expanding to the strong ATOMIC_CMP_SWAP node means we can determine
			// success simply by comparing the loaded value against the ingoing
			// comparison.
			let success = mDAG.GetSetCC(n, n.GetType(1), tmp, n[2], CondCode.SETEQ);
			SplitInteger(tmp, ref lo, ref hi);
			ReplaceValueWith(SDValue(n, 1), success);
			ReplaceValueWith(SDValue(n, 2), tmp.GetValue(1));
		case ISD.AND, ISD.OR, ISD.XOR:
			ExpandIntResLogical(n, ref lo, ref hi);
		case ISD.UMAX, ISD.SMAX, ISD.UMIN, ISD.SMIN:
			ExpandIntResMINMAX(n, ref lo, ref hi);
		case ISD.SCMP, ISD.UCMP:
			ExpandIntResCMP(n, ref lo, ref hi);
		case ISD.ADD, ISD.SUB:
			ExpandIntResADDSUB(n, ref lo, ref hi);
		case ISD.ADDC, ISD.SUBC:
			ExpandIntResADDSUBC(n, ref lo, ref hi);
		case ISD.ADDE, ISD.SUBE:
			ExpandIntResADDSUBE(n, ref lo, ref hi);
		case ISD.UADDO_CARRY, ISD.USUBO_CARRY:
			ExpandIntResUADDSUBOCARRY(n, ref lo, ref hi);
		case ISD.SADDO_CARRY, ISD.SSUBO_CARRY:
			ExpandIntResSADDSUBOCARRY(n, ref lo, ref hi);
		case ISD.SHL, ISD.SRA, ISD.SRL:
			ExpandIntResShift(n, ref lo, ref hi);
		case ISD.SADDO, ISD.SSUBO:
			ExpandIntResSADDSUBO(n, ref lo, ref hi);
		case ISD.UADDO, ISD.USUBO:
			ExpandIntResUADDSUBO(n, ref lo, ref hi);
		case ISD.UMULO, ISD.SMULO:
			ExpandIntResXMULO(n, ref lo, ref hi);
		case ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT:
			ExpandIntResADDSUBSAT(n, ref lo, ref hi);
		case ISD.SSHLSAT, ISD.USHLSAT:
			ExpandIntResSHLSAT(n, ref lo, ref hi);
		case ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU:
			ExpandIntResAVG(n, ref lo, ref hi);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT:
			ExpandIntResMULFIX(n, ref lo, ref hi);
		case ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			ExpandIntResDIVFIX(n, ref lo, ref hi);
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN,
			ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN:
			ExpandIntResVECREDUCE(n, ref lo, ref hi);
		case ISD.ROTL, ISD.ROTR:
			ExpandIntResRotate(n, ref lo, ref hi);
		case ISD.FSHL, ISD.FSHR:
			ExpandIntResFunnelShift(n, ref lo, ref hi);
		case ISD.CLMUL, ISD.CLMULR, ISD.CLMULH:
			ExpandIntResCLMUL(n, ref lo, ref hi);
		case ISD.VSCALE:
			ExpandIntResVSCALE(n, ref lo, ref hi);
		case ISD.READ_REGISTER:
			ExpandIntResREADREGISTER(n, ref lo, ref hi);
		default:
			CodeGenError.Fatal("Do not know how to expand the result of this operator!");
		}
		// If Lo/Hi is null, the sub-method took care of registering results etc.
		if (lo.mNode != null)
			SetExpandedInteger(SDValue(n, resNo), lo, hi);
	}

	/// Lower an atomic node to the appropriate builtin call.
	(SDValue result, SDValue chain) ExpandAtomic(SDNode node)
	{
		int32 opc = node.mOpcode;
		let type = ((AtomicSDNode)node).mMemoryVT.Simple;
		let order = ((AtomicSDNode)node).mMMO.MergedOrdering;
		// Lower to outline atomic libcall if outline atomics enabled,
		// or to sync libcall otherwise
		var lc = RTLIB.GetOutlineAtomic(opc, order, type);
		let retVT = node.GetType(0);
		MakeLibCallOptions callOptions = default;
		let ops = scope List<SDValue>();
		var lcImpl = lc;
		if (mTLI.HasLibcall(lcImpl))
		{
			ops.AddRange(node.Operands.Skip(2));
			ops.Add(node[1]);
		}
		else
		{
			lc = RTLIB.GetSync(opc, type);
			ops.AddRange(node.Operands.Skip(1));
			lcImpl = lc;
		}
		return mTLI.MakeLibCall(mDAG, lcImpl, retVT, ops, callOptions, node, node[0]);
	}

	/// N is a shift by a value that needs to be expanded,
	/// and the shift amount is a constant 'Amt'.  Expand the operation.
	void ExpandShiftByConstant(SDNode n, APInt amt, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// Expand the incoming operand to be shifted, so that we have its parts
		SDValue inL = default;
		SDValue inH = default;
		GetExpandedInteger(n[0], ref inL, ref inH);
		// Though Amt shouldn't usually be 0, it's possible. E.g. when legalization
		// splitted a vector shift, like this: <op1, op2> SHL <0, 2>.
		if (amt.IsZero)
		{
			lo = inL;
			hi = inH;
			return;
		}
		let nvt = inL.Type;
		int vtBits = n.GetType(0).Bits;
		int nvtBits = nvt.Bits;
		if (n.mOpcode == ISD.SHL)
		{
			if (amt.UGe((uint64)vtBits))
				lo = hi = mDAG.GetConstant(0, loc, nvt);
			else if (amt.UGt((uint64)nvtBits))
			{
				lo = mDAG.GetConstant(0, loc, nvt);
				hi = mDAG.GetNode(ISD.SHL, loc, nvt, inL, mDAG.GetShiftAmountConstant(amt - ((uint64)nvtBits), nvt, loc));
			}
			else if (amt == ((uint64)nvtBits))
			{
				lo = mDAG.GetConstant(0, loc, nvt);
				hi = inL;
			}
			else
			{
				lo = mDAG.GetNode(ISD.SHL, loc, nvt, inL, mDAG.GetShiftAmountConstant(amt, nvt, loc));
				hi = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SHL, loc, nvt, inH, mDAG.GetShiftAmountConstant(amt, nvt, loc)), mDAG.GetNode(ISD.SRL, loc, nvt,
					inL, mDAG.GetShiftAmountConstant(-amt + ((uint64)nvtBits), nvt, loc)));
			}
			return;
		}
		if (n.mOpcode == ISD.SRL)
		{
			if (amt.UGe((uint64)vtBits))
				lo = hi = mDAG.GetConstant(0, loc, nvt);
			else if (amt.UGt((uint64)nvtBits))
			{
				lo = mDAG.GetNode(ISD.SRL, loc, nvt, inH, mDAG.GetShiftAmountConstant(amt - ((uint64)nvtBits), nvt, loc));
				hi = mDAG.GetConstant(0, loc, nvt);
			}
			else if (amt == ((uint64)nvtBits))
			{
				lo = inH;
				hi = mDAG.GetConstant(0, loc, nvt);
			}
			else
			{
				lo = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SRL, loc, nvt, inL, mDAG.GetShiftAmountConstant(amt, nvt, loc)), mDAG.GetNode(ISD.SHL, loc, nvt,
					inH, mDAG.GetShiftAmountConstant(-amt + ((uint64)nvtBits), nvt, loc)));
				hi = mDAG.GetNode(ISD.SRL, loc, nvt, inH, mDAG.GetShiftAmountConstant(amt, nvt, loc));
			}
			return;
		}
		if (amt.UGe((uint64)vtBits))
			hi = lo = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetShiftAmountConstant((uint64)(nvtBits - 1), nvt, loc));
		else if (amt.UGt((uint64)nvtBits))
		{
			lo = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetShiftAmountConstant(amt - ((uint64)nvtBits), nvt, loc));
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetShiftAmountConstant((uint64)(nvtBits - 1), nvt, loc));
		}
		else if (amt == ((uint64)nvtBits))
		{
			lo = inH;
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetShiftAmountConstant((uint64)(nvtBits - 1), nvt, loc));
		}
		else
		{
			lo = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SRL, loc, nvt, inL, mDAG.GetShiftAmountConstant(amt, nvt, loc)), mDAG.GetNode(ISD.SHL, loc, nvt,
				inH, mDAG.GetShiftAmountConstant(-amt + ((uint64)nvtBits), nvt, loc)));
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetShiftAmountConstant(amt, nvt, loc));
		}
	}

	/// ExpandShiftWithKnownAmountBit - Try to determine whether we can simplify
	/// this shift based on knowledge of the high bit of the shift amount.  If we
	/// can tell this, we know that it is >= 32 or < 32, without knowing the actual
	/// shift amount.
	bool ExpandShiftWithKnownAmountBit(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		int32 opc = n.mOpcode;
		let inValue = n[0];
		var amt = n[1];
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let shTy = amt.Type;
		int shBits = shTy.ScalarBits;
		int nvtBits = nvt.ScalarBits;
		SDLoc loc = n;
		let highBitMask = APInt.HighBitsSet(shBits, shBits - MathExtras.Log2((uint32)nvtBits));
		let known = mDAG.ComputeKnownBits(amt);
		// If we don't know anything about the high bits, exit.
		if (((known.mZero | known.mOne) & highBitMask) == 0)
			return false;
		// Get the incoming operand to be shifted.
		SDValue inL = default;
		SDValue inH = default;
		GetExpandedInteger(inValue, ref inL, ref inH);
		// If we know that any of the high bits of the shift amount are one, then we
		// can do this as a couple of simple shifts.
		if (known.mOne.Intersects(highBitMask))
		{
			// Mask out the high bit, which we know is set.
			amt = mDAG.GetNode(ISD.AND, loc, shTy, amt, mDAG.GetConstant(~highBitMask, loc, shTy));
			switch (opc)
			{
			case ISD.SHL:
				lo = mDAG.GetConstant(0, loc, nvt);
				// Low part is zero.
				hi = mDAG.GetNode(ISD.SHL, loc, nvt, inL, amt);
				// High part from Lo part.
				return true;
			case ISD.SRL:
				hi = mDAG.GetConstant(0, loc, nvt);
				// Hi part is zero.
				lo = mDAG.GetNode(ISD.SRL, loc, nvt, inH, amt);
				// Lo part from Hi part.
				return true;
			case ISD.SRA:
				hi = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetConstant((uint64)(nvtBits - 1), loc, shTy));
				lo = mDAG.GetNode(ISD.SRA, loc, nvt, inH, amt);
				// Lo part from Hi part.
				return true;
			default:
				Runtime.FatalError("Unknown shift");
			}
		}
		// If we know that all of the high bits of the shift amount are zero, then we
		// can do this as a couple of simple shifts.
		if (highBitMask.IsSubsetOf(known.mZero))
		{
			// Calculate 31-x. 31 is used instead of 32 to avoid creating an undefined
			// shift if x is zero.  We can use XOR here because x is known to be smaller
			// than 32.
			let amt2 = mDAG.GetNode(ISD.XOR, loc, shTy, amt, mDAG.GetConstant((uint64)(nvtBits - 1), loc, shTy));
			int32 op1 = 0;
			int32 op2 = 0;
			switch (opc)
			{
			case ISD.SHL:
				op1 = ISD.SHL;
				op2 = ISD.SRL;
			case ISD.SRL, ISD.SRA:
				op1 = ISD.SRL;
				op2 = ISD.SHL;
			default:
				Runtime.FatalError("Unknown shift");
			}
			// When shifting right the arithmetic for Lo and Hi is swapped.
			if (opc != ISD.SHL)
				Swap!(inL, inH);
			// Use a little trick to get the bits that move from Lo to Hi. First
			// shift by one bit.
			let sh1 = mDAG.GetNode(op2, loc, nvt, inL, mDAG.GetConstant(1, loc, shTy));
			// Then compute the remaining shift with amount-1.
			let sh2 = mDAG.GetNode(op2, loc, nvt, sh1, amt2);
			lo = mDAG.GetNode(opc, loc, nvt, inL, amt);
			hi = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(op1, loc, nvt, inH, amt), sh2);
			if (opc != ISD.SHL)
				Swap!(hi, lo);
			return true;
		}
		return false;
	}

	/// ExpandShiftWithUnknownAmountBit - Fully general expansion of integer shift
	/// of any size.
	bool ExpandShiftWithUnknownAmountBit(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let amt = n[1];
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let shTy = amt.Type;
		int nvtBits = nvt.Bits;
		SDLoc loc = n;
		// Get the incoming operand to be shifted.
		SDValue inL = default;
		SDValue inH = default;
		GetExpandedInteger(n[0], ref inL, ref inH);
		let nvBitsNode = mDAG.GetConstant((uint64)nvtBits, loc, shTy);
		let amtExcess = mDAG.GetNode(ISD.SUB, loc, shTy, amt, nvBitsNode);
		let amtLack = mDAG.GetNode(ISD.SUB, loc, shTy, nvBitsNode, amt);
		let isShort = mDAG.GetSetCC(loc, GetSetCCResultType(shTy), amt, nvBitsNode, CondCode.SETULT);
		let isZero = mDAG.GetSetCC(loc, GetSetCCResultType(shTy), amt, mDAG.GetConstant(0, loc, shTy), CondCode.SETEQ);
		SDValue loS = default;
		SDValue hiS = default;
		SDValue loL = default;
		SDValue hiL = default;
		switch (n.mOpcode)
		{
		case ISD.SHL:
			loS = mDAG.GetNode(ISD.SHL, loc, nvt, inL, amt);
			hiS = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SHL, loc, nvt, inH, amt), mDAG.GetNode(ISD.SRL, loc, nvt, inL, amtLack));
			// Long: ShAmt >= NVTBits
			loL = mDAG.GetConstant(0, loc, nvt);
			// Lo part is zero.
			hiL = mDAG.GetNode(ISD.SHL, loc, nvt, inL, amtExcess);
			// Hi from Lo part.
			lo = mDAG.GetSelect(loc, nvt, isShort, loS, loL);
			hi = mDAG.GetSelect(loc, nvt, isZero, inH, mDAG.GetSelect(loc, nvt, isShort, hiS, hiL));
			return true;
		case ISD.SRL:
			hiS = mDAG.GetNode(ISD.SRL, loc, nvt, inH, amt);
			loS = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SRL, loc, nvt, inL, amt), mDAG.GetNode(ISD.SHL, loc, nvt, inH, amtLack));
			// Long: ShAmt >= NVTBits
			hiL = mDAG.GetConstant(0, loc, nvt);
			// Hi part is zero.
			loL = mDAG.GetNode(ISD.SRL, loc, nvt, inH, amtExcess);
			// Lo from Hi part.
			lo = mDAG.GetSelect(loc, nvt, isZero, inL, mDAG.GetSelect(loc, nvt, isShort, loS, loL));
			hi = mDAG.GetSelect(loc, nvt, isShort, hiS, hiL);
			return true;
		case ISD.SRA:
			hiS = mDAG.GetNode(ISD.SRA, loc, nvt, inH, amt);
			loS = mDAG.GetNode(ISD.OR, loc, nvt, mDAG.GetNode(ISD.SRL, loc, nvt, inL, amt), mDAG.GetNode(ISD.SHL, loc, nvt, inH, amtLack));
			// Long: ShAmt >= NVTBits
			hiL = mDAG.GetNode(ISD.SRA, loc, nvt, inH, mDAG.GetConstant((uint64)(nvtBits - 1), loc, shTy));
			loL = mDAG.GetNode(ISD.SRA, loc, nvt, inH, amtExcess);
			// Lo from Hi part.
			lo = mDAG.GetSelect(loc, nvt, isZero, inL, mDAG.GetSelect(loc, nvt, isShort, loS, loL));
			hi = mDAG.GetSelect(loc, nvt, isShort, hiS, hiL);
			return true;
		default:
			Runtime.FatalError("Unknown shift");
		}
	}

	static (CondCode, int32) GetExpandedMinMaxOps(int op)
	{
		switch (op)
		{
		case ISD.SMAX:
			return (CondCode.SETGT, ISD.UMAX);
		case ISD.UMAX:
			return (CondCode.SETUGT, ISD.UMAX);
		case ISD.SMIN:
			return (CondCode.SETLT, ISD.UMIN);
		case ISD.UMIN:
			return (CondCode.SETULT, ISD.UMIN);
		default:
			Runtime.FatalError("invalid min/max opcode");
		}
	}

	void ExpandIntResSETCC(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let lhs = n[0];
		let rhs = n[1];
		let newVT = GetSetCCResultType(lhs.Type);
		// Taking the same approach as ScalarizeVecRes_SETCC
		var res = mDAG.GetNode(ISD.SETCC, loc, newVT, lhs, rhs, n[2]);
		res = mDAG.GetBoolExtOrTrunc(res, loc, n.GetType(0), newVT);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResMINMAX(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let lhs = n[0];
		var rhs = n[1];
		// If the upper halves are all sign bits, then we can perform the MINMAX on
		// the lower half and sign-extend the result to the upper half.
		int numBits = n.GetType(0).ScalarBits;
		int numHalfBits = numBits / 2;
		if ((mDAG.ComputeNumSignBits(lhs) > numHalfBits) && (mDAG.ComputeNumSignBits(rhs) > numHalfBits))
		{
			SDValue lhsl = default;
			SDValue lhsh = default;
			SDValue rhsl = default;
			SDValue rhsh = default;
			GetExpandedInteger(lhs, ref lhsl, ref lhsh);
			GetExpandedInteger(rhs, ref rhsl, ref rhsh);
			let nvt = lhsl.Type;
			lo = mDAG.GetNode(n.mOpcode, loc, nvt, lhsl, rhsl);
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)(numHalfBits - 1), nvt, loc));
			return;
		}
		// The Lo of smin(X, -1) is LHSL if X is negative. Otherwise it's -1.
		// The Lo of smax(X, 0) is 0 if X is negative. Otherwise it's LHSL.
		if (((n.mOpcode == ISD.SMAX) && SDPattern.IsNullConstant(rhs)) || ((n.mOpcode == ISD.SMIN) && SDPattern.IsAllOnesConstant(rhs)))
		{
			SDValue lhsl = default;
			SDValue lhsh = default;
			SDValue rhsl = default;
			SDValue rhsh = default;
			GetExpandedInteger(lhs, ref lhsl, ref lhsh);
			GetExpandedInteger(rhs, ref rhsl, ref rhsh);
			let nvt = lhsl.Type;
			let cct = GetSetCCResultType(nvt);
			let hiNeg = mDAG.GetSetCC(loc, cct, lhsh, mDAG.GetConstant(0, loc, nvt), CondCode.SETLT);
			if (n.mOpcode == ISD.SMIN)
				lo = mDAG.GetSelect(loc, nvt, hiNeg, lhsl, mDAG.GetAllOnesConstant(loc, nvt));
			else
				lo = mDAG.GetSelect(loc, nvt, hiNeg, mDAG.GetConstant(0, loc, nvt), lhsl);
			hi = mDAG.GetNode(n.mOpcode, loc, nvt, SDValue[?](lhsh, rhsh));
			return;
		}
		APInt? rhsVal = null;
		if (let rhsConst = rhs.mNode as ConstantSDNode)
			rhsVal = rhsConst.APIntValue;
		// The high half of MIN/MAX is always just the the MIN/MAX of the
		// high halves of the operands.  Expand this way if it appears profitable.
		if ((rhsVal != null) && ((n.mOpcode == ISD.UMIN) || (n.mOpcode == ISD.UMAX)) &&
			((rhsVal.Value.CountLeadingOnes() >= numHalfBits) || (rhsVal.Value.CountLeadingZeros() >= numHalfBits)))
		{
			SDValue lhsl = default;
			SDValue lhsh = default;
			SDValue rhsl = default;
			SDValue rhsh = default;
			GetExpandedInteger(lhs, ref lhsl, ref lhsh);
			GetExpandedInteger(rhs, ref rhsl, ref rhsh);
			let nvt = lhsl.Type;
			let cct = GetSetCCResultType(nvt);
			int32 loOpc = 0;
			CondCode condC = default;
			(condC, loOpc) = GetExpandedMinMaxOps(n.mOpcode);
			hi = mDAG.GetNode(n.mOpcode, loc, nvt, SDValue[?](lhsh, rhsh));
			// We need to know whether to select Lo part that corresponds to 'winning'
			// Hi part or if Hi parts are equal.
			let isHiLeft = mDAG.GetSetCC(loc, cct, lhsh, rhsh, condC);
			let isHiEq = mDAG.GetSetCC(loc, cct, lhsh, rhsh, CondCode.SETEQ);
			// Lo part corresponding to the 'winning' Hi part
			let loCmp = mDAG.GetSelect(loc, nvt, isHiLeft, lhsl, rhsl);
			// Recursed Lo part if Hi parts are equal, this uses unsigned version
			let loMinMax = mDAG.GetNode(loOpc, loc, nvt, SDValue[?](lhsl, rhsl));
			lo = mDAG.GetSelect(loc, nvt, isHiEq, loMinMax, loCmp);
			return;
		}
		// Expand to "a < b ? a : b" etc.  Prefer ge/le if that simplifies
		// the compare.
		CondCode pred = default;
		switch (n.mOpcode)
		{
		case ISD.SMAX:
			if ((rhsVal != null) && (rhsVal.Value.CountTrailingZeros() >= numHalfBits))
				pred = CondCode.SETGE;
			else
				pred = CondCode.SETGT;
		case ISD.SMIN:
			if ((rhsVal != null) && (rhsVal.Value.CountTrailingOnes() >= numHalfBits))
				pred = CondCode.SETLE;
			else
				pred = CondCode.SETLT;
		case ISD.UMAX:
			if ((rhsVal != null) && (rhsVal.Value.CountTrailingZeros() >= numHalfBits))
				pred = CondCode.SETUGE;
			else
				pred = CondCode.SETUGT;
		case ISD.UMIN:
			if ((rhsVal != null) && (rhsVal.Value.CountTrailingOnes() >= numHalfBits))
				pred = CondCode.SETULE;
			else
				pred = CondCode.SETULT;
		default:
			Runtime.FatalError("How did we get here?");
		}
		let type = n.GetType(0);
		let cct = GetSetCCResultType(type);
		let cond = mDAG.GetSetCC(loc, cct, lhs, rhs, pred);
		let result = mDAG.GetSelect(loc, type, cond, lhs, rhs);
		SplitInteger(result, ref lo, ref hi);
	}

	void ExpandIntResCMP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let expandedCMP = mTLI.ExpandCMP(n, mDAG);
		SplitInteger(expandedCMP, ref lo, ref hi);
	}

	void ExpandIntResADDSUB(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// Expand the subcomponents.
		SDValue lhsl = default;
		SDValue lhsh = default;
		SDValue rhsl = default;
		SDValue rhsh = default;
		GetExpandedInteger(n[0], ref lhsl, ref lhsh);
		GetExpandedInteger(n[1], ref rhsl, ref rhsh);
		let nvt = lhsl.Type;
		SDValue[?] loOps = .(lhsl, rhsl);
		SDValue[3] hiOps = .(lhsh, rhsh, default);
		let hasOpCarry = mTLI.IsOperationLegalOrCustom((n.mOpcode == ISD.ADD) ? ISD.UADDO_CARRY : ISD.USUBO_CARRY, mTLI.GetTypeToExpandTo(nvt));
		if (hasOpCarry)
		{
			let vtList = mDAG.GetVTList(nvt, GetSetCCResultType(nvt));
			if (n.mOpcode == ISD.ADD)
			{
				lo = mDAG.GetNode(ISD.UADDO, loc, vtList, loOps);
				hiOps[2] = lo.GetValue(1);
				hi = mDAG.ComputeKnownBits(hiOps[2]).IsZero ? mDAG.GetNode(ISD.ADD, loc, nvt, Span<SDValue>(&hiOps, 2)) : mDAG.GetNode(ISD.UADDO_CARRY, loc, vtList,
					hiOps);
			}
			else
			{
				lo = mDAG.GetNode(ISD.USUBO, loc, vtList, loOps);
				hiOps[2] = lo.GetValue(1);
				hi = mDAG.ComputeKnownBits(hiOps[2]).IsZero ? mDAG.GetNode(ISD.SUB, loc, nvt, Span<SDValue>(&hiOps, 2)) : mDAG.GetNode(ISD.USUBO_CARRY, loc, vtList,
					hiOps);
			}
			return;
		}
		// Do not generate ADDC/ADDE or SUBC/SUBE if the target does not support
		// them.  TODO: Teach operation legalization how to expand unsupported
		// ADDC/ADDE/SUBC/SUBE.  The problem is that these operations generate
		// a carry of type MVT::Glue, but there doesn't seem to be any way to
		// generate a value of this type in the expanded code sequence.
		let hasCarry = mTLI.IsOperationLegalOrCustom((n.mOpcode == ISD.ADD) ? ISD.ADDC : ISD.SUBC, mTLI.GetTypeToExpandTo(nvt));
		if (hasCarry)
		{
			let vtList = mDAG.GetVTList(nvt, MVT.Glue);
			if (n.mOpcode == ISD.ADD)
			{
				lo = mDAG.GetNode(ISD.ADDC, loc, vtList, loOps);
				hiOps[2] = lo.GetValue(1);
				hi = mDAG.GetNode(ISD.ADDE, loc, vtList, hiOps);
			}
			else
			{
				lo = mDAG.GetNode(ISD.SUBC, loc, vtList, loOps);
				hiOps[2] = lo.GetValue(1);
				hi = mDAG.GetNode(ISD.SUBE, loc, vtList, hiOps);
			}
			return;
		}
		let hasOVF = mTLI.IsOperationLegalOrCustom((n.mOpcode == ISD.ADD) ? ISD.UADDO : ISD.USUBO, mTLI.GetTypeToExpandTo(nvt));
		let boolType = mTLI.GetBooleanContents(nvt);
		if (hasOVF)
		{
			let ovfVT = GetSetCCResultType(nvt);
			let vtList = mDAG.GetVTList(nvt, ovfVT);
			int32 revOpc = 0;
			if (n.mOpcode == ISD.ADD)
			{
				revOpc = ISD.SUB;
				lo = mDAG.GetNode(ISD.UADDO, loc, vtList, loOps);
				hi = mDAG.GetNode(ISD.ADD, loc, nvt, Span<SDValue>(&hiOps, 2));
			}
			else
			{
				revOpc = ISD.ADD;
				lo = mDAG.GetNode(ISD.USUBO, loc, vtList, loOps);
				hi = mDAG.GetNode(ISD.SUB, loc, nvt, Span<SDValue>(&hiOps, 2));
			}
			var ovf = lo.GetValue(1);
			switch (boolType)
			{
			case BooleanContent.Undefined:
				ovf = mDAG.GetNode(ISD.AND, loc, ovfVT, mDAG.GetConstant(1, loc, ovfVT), ovf);
				fallthrough;
			case BooleanContent.ZeroOrOne:
				ovf = mDAG.GetZExtOrTrunc(ovf, loc, nvt);
				hi = mDAG.GetNode(n.mOpcode, loc, nvt, hi, ovf);
			case BooleanContent.ZeroOrNegativeOne:
				ovf = mDAG.GetSExtOrTrunc(ovf, loc, nvt);
				hi = mDAG.GetNode(revOpc, loc, nvt, hi, ovf);
			}
			return;
		}
		if (n.mOpcode == ISD.ADD)
		{
			lo = mDAG.GetNode(ISD.ADD, loc, nvt, loOps);
			SDValue cmp = default;
			// Special case: X+1 has a carry out if X+1==0. This may reduce the live
			// range of X. We assume comparing with 0 is cheap.
			if (SDPattern.IsOneConstant(loOps[1]))
				cmp = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), lo, mDAG.GetConstant(0, loc, nvt), CondCode.SETEQ);
			else if (SDPattern.IsAllOnesConstant(loOps[1]))
			{
				if (SDPattern.IsAllOnesConstant(hiOps[1]))
					cmp = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), loOps[0], mDAG.GetConstant(0, loc, nvt), CondCode.SETEQ);
				else
					cmp = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), loOps[0], mDAG.GetConstant(0, loc, nvt), CondCode.SETNE);
			}
			else
				cmp = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), lo, loOps[0], CondCode.SETULT);
			SDValue carry = default;
			if (boolType == BooleanContent.ZeroOrOne)
				carry = mDAG.GetZExtOrTrunc(cmp, loc, nvt);
			else
				carry = mDAG.GetSelect(loc, nvt, cmp, mDAG.GetConstant(1, loc, nvt), mDAG.GetConstant(0, loc, nvt));
			if (SDPattern.IsAllOnesConstant(loOps[1]) && SDPattern.IsAllOnesConstant(hiOps[1]))
				hi = mDAG.GetNode(ISD.SUB, loc, nvt, hiOps[0], carry);
			else
			{
				hi = mDAG.GetNode(ISD.ADD, loc, nvt, Span<SDValue>(&hiOps, 2));
				hi = mDAG.GetNode(ISD.ADD, loc, nvt, hi, carry);
			}
		}
		else
		{
			lo = mDAG.GetNode(ISD.SUB, loc, nvt, loOps);
			hi = mDAG.GetNode(ISD.SUB, loc, nvt, Span<SDValue>(&hiOps, 2));
			let cmp = mDAG.GetSetCC(loc, GetSetCCResultType(loOps[0].Type), loOps[0], loOps[1], CondCode.SETULT);
			SDValue borrow = default;
			if (boolType == BooleanContent.ZeroOrOne)
				borrow = mDAG.GetZExtOrTrunc(cmp, loc, nvt);
			else
				borrow = mDAG.GetSelect(loc, nvt, cmp, mDAG.GetConstant(1, loc, nvt), mDAG.GetConstant(0, loc, nvt));
			hi = mDAG.GetNode(ISD.SUB, loc, nvt, hi, borrow);
		}
	}

	void ExpandIntResADDSUBC(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Expand the subcomponents.
		SDValue lhsl = default;
		SDValue lhsh = default;
		SDValue rhsl = default;
		SDValue rhsh = default;
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lhsl, ref lhsh);
		GetExpandedInteger(n[1], ref rhsl, ref rhsh);
		let vtList = mDAG.GetVTList(lhsl.Type, MVT.Glue);
		SDValue[?] loOps = .(lhsl, rhsl);
		SDValue[3] hiOps = .(lhsh, rhsh, default);
		if (n.mOpcode == ISD.ADDC)
		{
			lo = mDAG.GetNode(ISD.ADDC, loc, vtList, loOps);
			hiOps[2] = lo.GetValue(1);
			hi = mDAG.GetNode(ISD.ADDE, loc, vtList, hiOps);
		}
		else
		{
			lo = mDAG.GetNode(ISD.SUBC, loc, vtList, loOps);
			hiOps[2] = lo.GetValue(1);
			hi = mDAG.GetNode(ISD.SUBE, loc, vtList, hiOps);
		}
		// Legalized the flag result - switch anything that used the old flag to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), hi.GetValue(1));
	}

	void ExpandIntResADDSUBE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Expand the subcomponents.
		SDValue lhsl = default;
		SDValue lhsh = default;
		SDValue rhsl = default;
		SDValue rhsh = default;
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lhsl, ref lhsh);
		GetExpandedInteger(n[1], ref rhsl, ref rhsh);
		let vtList = mDAG.GetVTList(lhsl.Type, MVT.Glue);
		SDValue[?] loOps = .(lhsl, rhsl, n[2]);
		SDValue[3] hiOps = .(lhsh, rhsh, default);
		lo = mDAG.GetNode(n.mOpcode, loc, vtList, loOps);
		hiOps[2] = lo.GetValue(1);
		hi = mDAG.GetNode(n.mOpcode, loc, vtList, hiOps);
		// Legalized the flag result - switch anything that used the old flag to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), hi.GetValue(1));
	}

	void ExpandIntResUADDSUBO(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let lhs = n[0];
		let rhs = n[1];
		SDLoc loc = n;
		SDValue ovf = default;
		int32 carryOp = 0;
		int32 noCarryOp = 0;
		CondCode cond = default;
		switch (n.mOpcode)
		{
		case ISD.UADDO:
			carryOp = ISD.UADDO_CARRY;
			noCarryOp = ISD.ADD;
			cond = CondCode.SETULT;
		case ISD.USUBO:
			carryOp = ISD.USUBO_CARRY;
			noCarryOp = ISD.SUB;
			cond = CondCode.SETUGT;
		default:
			Runtime.FatalError("Node has unexpected Opcode");
		}
		let hasCarryOp = mTLI.IsOperationLegalOrCustom(carryOp, mTLI.GetTypeToExpandTo(lhs.Type));
		if (hasCarryOp)
		{
			// Expand the subcomponents.
			SDValue lhsl = default;
			SDValue lhsh = default;
			SDValue rhsl = default;
			SDValue rhsh = default;
			GetExpandedInteger(lhs, ref lhsl, ref lhsh);
			GetExpandedInteger(rhs, ref rhsl, ref rhsh);
			let vtList = mDAG.GetVTList(lhsl.Type, n.GetType(1));
			SDValue[?] loOps = .(lhsl, rhsl);
			SDValue[3] hiOps = .(lhsh, rhsh, default);
			lo = mDAG.GetNode(n.mOpcode, loc, vtList, loOps);
			hiOps[2] = lo.GetValue(1);
			hi = mDAG.GetNode(carryOp, loc, vtList, hiOps);
			ovf = hi.GetValue(1);
		}
		else
		{
			// Expand the result by simply replacing it with the equivalent
			// non-overflow-checking operation.
			let sum = mDAG.GetNode(noCarryOp, loc, lhs.Type, lhs, rhs);
			SplitInteger(sum, ref lo, ref hi);
			if ((n.mOpcode == ISD.UADDO) && SDPattern.IsOneConstant(rhs))
			{
				// Special case: uaddo X, 1 overflowed if X+1 == 0. We can detect this
				// with (Lo | Hi) == 0.
				let or = mDAG.GetNode(ISD.OR, loc, lo.Type, lo, hi);
				ovf = mDAG.GetSetCC(loc, n.GetType(1), or, mDAG.GetConstant(0, loc, lo.Type), CondCode.SETEQ);
			}
			else if ((n.mOpcode == ISD.UADDO) && SDPattern.IsAllOnesConstant(rhs))
			{
				// Special case: uaddo X, -1 overflows if X == 0.
				ovf = mDAG.GetSetCC(loc, n.GetType(1), lhs, mDAG.GetConstant(0, loc, lhs.Type), CondCode.SETNE);
			}
			else
			{
				// Calculate the overflow: addition overflows iff a + b < a, and
				// subtraction overflows iff a - b > a.
				ovf = mDAG.GetSetCC(loc, n.GetType(1), sum, lhs, cond);
			}
		}
		// Legalized the flag result - switch anything that used the old flag to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), ovf);
	}

	void ExpandIntResUADDSUBOCARRY(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Expand the subcomponents.
		SDValue lhsl = default;
		SDValue lhsh = default;
		SDValue rhsl = default;
		SDValue rhsh = default;
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lhsl, ref lhsh);
		GetExpandedInteger(n[1], ref rhsl, ref rhsh);
		let vtList = mDAG.GetVTList(lhsl.Type, n.GetType(1));
		SDValue[?] loOps = .(lhsl, rhsl, n[2]);
		SDValue[?] hiOps = .(lhsh, rhsh, SDValue());
		lo = mDAG.GetNode(n.mOpcode, loc, vtList, loOps);
		hiOps[2] = lo.GetValue(1);
		hi = mDAG.GetNode(n.mOpcode, loc, vtList, hiOps);
		// Legalized the flag result - switch anything that used the old flag to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), hi.GetValue(1));
	}

	void ExpandIntResSADDSUBOCARRY(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Expand the subcomponents.
		SDValue lhsl = default;
		SDValue lhsh = default;
		SDValue rhsl = default;
		SDValue rhsh = default;
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lhsl, ref lhsh);
		GetExpandedInteger(n[1], ref rhsl, ref rhsh);
		let vtList = mDAG.GetVTList(lhsl.Type, n.GetType(1));
		// We need to use an unsigned carry op for the lo part.
		int32 carryOp = (n.mOpcode == ISD.SADDO_CARRY) ? ISD.UADDO_CARRY : ISD.USUBO_CARRY;
		lo = mDAG.GetNode(carryOp, loc, vtList, SDValue[?](lhsl, rhsl, n[2]));
		hi = mDAG.GetNode(n.mOpcode, loc, vtList, SDValue[?](lhsh, rhsh, lo.GetValue(1)));
		// Legalized the flag result - switch anything that used the old flag to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), hi.GetValue(1));
	}

	void ExpandIntResANYEXTEND(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let op = n[0];
		if (op.Type.BitsLE(nvt))
		{
			// The low part is any extension of the input (which degenerates to a copy).
			lo = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, op);
			hi = mDAG.GetUndef(nvt);
			// The high part is undefined.
		}
		else
		{
			// For example, extension of an i48 to an i64.  The operand type necessarily
			// promotes to the result type, so will end up being expanded too.
			let res = GetPromotedInteger(op);
			// Split the promoted operand.  This will simplify when it is expanded.
			SplitInteger(res, ref lo, ref hi);
		}
	}

	void ExpandIntResAssertSext(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lo, ref hi);
		let nvt = lo.Type;
		let evt = ((VTSDNode)n[1].mNode).mVT;
		int nvtBits = nvt.Bits;
		int evtBits = evt.Bits;
		if (nvtBits < evtBits)
			hi = mDAG.GetNode(ISD.AssertSext, loc, nvt, hi, mDAG.GetValueType(EVT.Integer(evtBits - nvtBits)));
		else
		{
			lo = mDAG.GetNode(ISD.AssertSext, loc, nvt, lo, mDAG.GetValueType(evt));
			// The high part replicates the sign bit of Lo, make it explicit.
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)(nvtBits - 1), nvt, loc));
		}
	}

	void ExpandIntResAssertZext(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lo, ref hi);
		let nvt = lo.Type;
		let evt = ((VTSDNode)n[1].mNode).mVT;
		int nvtBits = nvt.Bits;
		int evtBits = evt.Bits;
		if (nvtBits < evtBits)
			hi = mDAG.GetNode(ISD.AssertZext, loc, nvt, hi, mDAG.GetValueType(EVT.Integer(evtBits - nvtBits)));
		else
		{
			lo = mDAG.GetNode(ISD.AssertZext, loc, nvt, lo, mDAG.GetValueType(evt));
			// The high part must be zero, make it explicit.
			hi = mDAG.GetConstant(0, loc, nvt);
		}
	}

	void ExpandIntResBITREVERSE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref hi, ref lo);
		// Note swapped operands.
		lo = mDAG.GetNode(ISD.BITREVERSE, loc, lo.Type, lo);
		hi = mDAG.GetNode(ISD.BITREVERSE, loc, hi.Type, hi);
	}

	void ExpandIntResBSWAP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref hi, ref lo);
		// Note swapped operands.
		lo = mDAG.GetNode(ISD.BSWAP, loc, lo.Type, lo);
		hi = mDAG.GetNode(ISD.BSWAP, loc, hi.Type, hi);
	}

	void ExpandIntResPARITY(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// parity(HiLo) -> parity(Lo^Hi)
		GetExpandedInteger(n[0], ref lo, ref hi);
		let nvt = lo.Type;
		lo = mDAG.GetNode(ISD.PARITY, loc, nvt, mDAG.GetNode(ISD.XOR, loc, nvt, lo, hi));
		hi = mDAG.GetConstant(0, loc, nvt);
	}

	void ExpandIntResConstant(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int nBitWidth = nvt.Bits;
		let constant = (ConstantSDNode)n;
		let cst = constant.APIntValue;
		let isTarget = constant.IsTargetOpcode;
		let isOpaque = constant.IsOpaque;
		SDLoc loc = n;
		lo = mDAG.GetConstant(cst.Trunc(nBitWidth), loc, nvt, isTarget, isOpaque);
		hi = mDAG.GetConstant(cst.LShr(nBitWidth).Trunc(nBitWidth), loc, nvt, isTarget, isOpaque);
	}

	void ExpandIntResABS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let n0 = n[0];
		GetExpandedInteger(n0, ref lo, ref hi);
		let nvt = lo.Type;
		// If the upper half is all sign bits, then we can perform the ABS on the
		// lower half and zero-extend.
		if (mDAG.ComputeNumSignBits(n0) > nvt.ScalarBits)
		{
			lo = mDAG.GetNode(ISD.ABS, loc, nvt, lo);
			hi = mDAG.GetConstant(0, loc, nvt);
			return;
		}
		// If we have USUBO_CARRY, use the expanded form of the sra+xor+sub sequence
		// we use in LegalizeDAG. The SUB part of the expansion is based on
		// ExpandIntRes_ADDSUB which also uses USUBO_CARRY/USUBO after checking that
		// USUBO_CARRY is LegalOrCustom. Each of the pieces here can be further
		// expanded if needed. Shift expansion has a special case for filling with
		// sign bits so that we will only end up with one SRA.
		let hasSubCarry = mTLI.IsOperationLegalOrCustom(ISD.USUBO_CARRY, mTLI.GetTypeToExpandTo(nvt));
		if (hasSubCarry)
		{
			let sign = mDAG.GetNode(ISD.SRA, loc, nvt, hi, mDAG.GetShiftAmountConstant((uint64)(nvt.Bits - 1), nvt, loc));
			let vtList = mDAG.GetVTList(nvt, GetSetCCResultType(nvt));
			lo = mDAG.GetNode(ISD.XOR, loc, nvt, lo, sign);
			hi = mDAG.GetNode(ISD.XOR, loc, nvt, hi, sign);
			lo = mDAG.GetNode(ISD.USUBO, loc, vtList, lo, sign);
			hi = mDAG.GetNode(ISD.USUBO_CARRY, loc, vtList, hi, sign, lo.GetValue(1));
			return;
		}
		// abs(HiLo) -> (Hi < 0 ? -HiLo : HiLo)
		let type = n.GetType(0);
		let neg = mDAG.GetNode(ISD.SUB, loc, type, mDAG.GetConstant(0, loc, type), n0);
		SDValue negLo = default;
		SDValue negHi = default;
		SplitInteger(neg, ref negLo, ref negHi);
		let hiIsNeg = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), hi, mDAG.GetConstant(0, loc, nvt), CondCode.SETLT);
		lo = mDAG.GetSelect(loc, nvt, hiIsNeg, negLo, lo);
		hi = mDAG.GetSelect(loc, nvt, hiIsNeg, negHi, hi);
	}

	void ExpandIntResCTLZ(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// ctlz (HiLo) -> Hi != 0 ? ctlz(Hi) : (ctlz(Lo)+32)
		GetExpandedInteger(n[0], ref lo, ref hi);
		let nvt = lo.Type;
		let hiNotZero = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), hi, mDAG.GetConstant(0, loc, nvt), CondCode.SETNE);
		let loLZ = mDAG.GetNode(n.mOpcode, loc, nvt, lo);
		let hiLZ = mDAG.GetNode(ISD.CTLZ_ZERO_UNDEF, loc, nvt, hi);
		lo = mDAG.GetSelect(loc, nvt, hiNotZero, hiLZ, mDAG.GetNode(ISD.ADD, loc, nvt, loLZ, mDAG.GetConstant((uint64)nvt.Bits, loc, nvt)));
		hi = mDAG.GetConstant(0, loc, nvt);
	}

	void ExpandIntResABD(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let result = mTLI.ExpandABD(n, mDAG);
		SplitInteger(result, ref lo, ref hi);
	}

	void ExpandIntResCTPOP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let op = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		if (mTLI.GetOperationAction(ISD.CTPOP, type) == LegalizeAction.LibCall)
		{
			let lc = RTLIB.GetFP("CTPOP", type);
			let lcImpl = lc;
			if (mTLI.HasLibcall(lcImpl))
			{
				MakeLibCallOptions callOptions = default;
				let intVT = EVT.Integer(mDAG.mLibInfo.IntSize);
				let res = mTLI.MakeLibCall(mDAG, lcImpl, intVT, op, callOptions, loc).result;
				SplitInteger(mDAG.GetSExtOrTrunc(res, loc, type), ref lo, ref hi);
				return;
			}
			// If the function is not available, fall back on the expansion.
		}
		// ctpop(HiLo) -> ctpop(Hi)+ctpop(Lo)
		GetExpandedInteger(op, ref lo, ref hi);
		let nvt = lo.Type;
		lo = mDAG.GetNode(ISD.ADD, loc, nvt, mDAG.GetNode(ISD.CTPOP, loc, nvt, lo), mDAG.GetNode(ISD.CTPOP, loc, nvt, hi));
		hi = mDAG.GetConstant(0, loc, nvt);
	}

	void ExpandIntResCTTZ(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// cttz (HiLo) -> Lo != 0 ? cttz(Lo) : (cttz(Hi)+32)
		GetExpandedInteger(n[0], ref lo, ref hi);
		let nvt = lo.Type;
		let loNotZero = mDAG.GetSetCC(loc, GetSetCCResultType(nvt), lo, mDAG.GetConstant(0, loc, nvt), CondCode.SETNE);
		let loLZ = mDAG.GetNode(ISD.CTTZ_ZERO_UNDEF, loc, nvt, lo);
		let hiLZ = mDAG.GetNode(n.mOpcode, loc, nvt, hi);
		lo = mDAG.GetSelect(loc, nvt, loNotZero, loLZ, mDAG.GetNode(ISD.ADD, loc, nvt, hiLZ, mDAG.GetConstant((uint64)nvt.Bits, loc, nvt)));
		hi = mDAG.GetConstant(0, loc, nvt);
	}

	void ExpandIntResGETROUNDING(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int nBitWidth = nvt.Bits;
		lo = mDAG.GetNode(ISD.GET_ROUNDING, loc, mDAG.GetVTList(nvt, MVT.Other), n[0]);
		let chain = lo.GetValue(1);
		// The high part is the sign of Lo, as -1 is a valid value for GET_ROUNDING
		hi = mDAG.GetNode(ISD.SRA, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)(nBitWidth - 1), nvt, loc));
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
	}

	/// Helper for producing an FP_EXTEND/STRICT_FP_EXTEND of Op.
	static SDValue FpExtendHelper(SDValue op, ref SDValue chain, bool isStrict, EVT type, SDLoc loc, SelectionDAG dag)
	{
		var op;
		if (isStrict)
		{
			op = dag.GetNode(ISD.STRICT_FP_EXTEND, loc, dag.GetVTList(type, MVT.Other), SDValue[?](chain, op));
			chain = op.GetValue(1);
			return op;
		}
		return dag.GetNode(ISD.FP_EXTEND, loc, type, op);
	}

	void ExpandIntResFPTOXINT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let isSigned = (n.mOpcode == ISD.FP_TO_SINT) || (n.mOpcode == ISD.STRICT_FP_TO_SINT);
		let isStrict = n.IsStrictFPOpcode;
		var chain = isStrict ? n[0] : SDValue();
		var op = n[isStrict ? 1 : 0];
		if (GetTypeAction(op.Type) == .PromoteFloat)
			op = GetPromotedFloat(op);
		// If the input is bf16 or needs to be soft promoted, extend to f32.
		if ((GetTypeAction(op.Type) == .SoftPromoteHalf) || (op.Type == MVT.bf16))
			op = FpExtendHelper(op, ref chain, isStrict, MVT.f32, loc, mDAG);
		// NOTE: We need a variable that lives across makeLibCall so
		// CallOptions.setTypeListBeforeSoften can save a reference to it.
		let opVT = op.Type;
		let lc = isSigned ? RTLIB.GetFPToSInt(opVT, type) : RTLIB.GetFPToUInt(opVT, type);
		MakeLibCallOptions callOptions = default;
		EVT[?] softTypes = .(opVT);
		if (GetTypeAction(op.Type) == .SoftenFloat)
			callOptions.SetTypesBeforeSoften(softTypes, type);
		else
			callOptions.mIsSigned = true;
		// FIXME: Is this needed?
		let tmp = mTLI.MakeLibCall(mDAG, lc, type, op, callOptions, loc, chain);
		SplitInteger(tmp.result, ref lo, ref hi);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
	}

	void ExpandIntResFPTOXINTSAT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let res = mTLI.ExpandFPTOINTSAT(n, mDAG);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResXROUNDXRINT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let isStrict = n.IsStrictFPOpcode;
		var op = n[isStrict ? 1 : 0];
		var chain = isStrict ? n[0] : SDValue();
		var type = op.Type;
		if (type == MVT.f16)
		{
			// Extend to f32.
			type = MVT.f32;
			op = FpExtendHelper(op, ref chain, isStrict, type, loc, mDAG);
		}
		var lc = RTLIB.UNKNOWN_LIBCALL;
		if ((n.mOpcode == ISD.LROUND) || (n.mOpcode == ISD.STRICT_LROUND))
			lc = RTLIB.GetFP("LROUND", type);
		else if ((n.mOpcode == ISD.LRINT) || (n.mOpcode == ISD.STRICT_LRINT))
			lc = RTLIB.GetFP("LRINT", type);
		else if ((n.mOpcode == ISD.LLROUND) || (n.mOpcode == ISD.STRICT_LLROUND))
			lc = RTLIB.GetFP("LLROUND", type);
		else if ((n.mOpcode == ISD.LLRINT) || (n.mOpcode == ISD.STRICT_LLRINT))
			lc = RTLIB.GetFP("LLRINT", type);
		else
			Runtime.FatalError("Unexpected opcode!");
		let retVT = n.GetType(0);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		let tmp = mTLI.MakeLibCall(mDAG, lc, retVT, op, callOptions, loc, chain);
		SplitInteger(tmp.result, ref lo, ref hi);
		if (n.IsStrictFPOpcode)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
	}

	void ExpandIntResLOAD(LoadSDNode n, ref SDValue lo, ref SDValue hi)
	{
		if (SDPattern.IsNormalLoad(n))
		{
			ExpandResNormalLoad(n, ref lo, ref hi);
			return;
		}
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		var ch = n.Chain;
		var ptr = n.BasePtr;
		let extType = n.ExtensionType;
		let mmoFlags = n.mMMO.mFlags;
		let aaInfo = n.AAInfo;
		SDLoc loc = n;
		if (n.mMemoryVT.BitsLE(nvt))
		{
			let memVT = n.mMemoryVT;
			lo = mDAG.GetExtLoad(extType, loc, nvt, ch, ptr, n.PointerInfo, memVT, n.BaseAlign, mmoFlags, aaInfo);
			// Remember the chain.
			ch = lo.GetValue(1);
			if (extType == LoadExtType.SExtLoad)
			{
				// The high part is obtained by SRA'ing all but one of the bits of the
				// lo part.
				int loSize = lo.Bits;
				hi = mDAG.GetNode(ISD.SRA, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)(loSize - 1), nvt, loc));
			}
			else if (extType == LoadExtType.ZExtLoad)
			{
				// The high part is just a zero.
				hi = mDAG.GetConstant(0, loc, nvt);
			}
			else
			{
				// The high part is undefined.
				hi = mDAG.GetUndef(nvt);
			}
		}
		else if (!mDAG.mDataLayout.mBigEndian)
		{
			// Little-endian - low bits are at low addresses.
			lo = mDAG.GetLoad(nvt, loc, ch, ptr, n.PointerInfo, n.BaseAlign, mmoFlags, aaInfo);
			int excessBits = n.mMemoryVT.Bits - nvt.Bits;
			let nevt = EVT.Integer(excessBits);
			// Increment the pointer to the other half.
			int incrementSize = nvt.Bits / 8;
			ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)incrementSize, loc);
			hi = mDAG.GetExtLoad(extType, loc, nvt, ch, ptr, n.PointerInfo.WithOffset(incrementSize), nevt, n.BaseAlign, mmoFlags, aaInfo);
			// Build a factor node to remember that this load is independent of the
			// other one.
			ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		}
		else
		{
			// Big-endian - high bits are at low addresses.  Favor aligned loads at
			// the cost of some bit-fiddling.
			let memVT = n.mMemoryVT;
			int eBytes = memVT.StoreSize;
			int incrementSize = nvt.Bits / 8;
			int excessBits = (eBytes - incrementSize) * 8;
			// Load both the high bits and maybe some of the low bits.
			hi = mDAG.GetExtLoad(extType, loc, nvt, ch, ptr, n.PointerInfo, EVT.Integer(memVT.Bits - excessBits), n.BaseAlign, mmoFlags, aaInfo);
			// Increment the pointer to the other half.
			ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)incrementSize, loc);
			// Load the rest of the low bits.
			lo = mDAG.GetExtLoad(LoadExtType.ZExtLoad, loc, nvt, ch, ptr, n.PointerInfo.WithOffset(incrementSize), EVT.Integer(excessBits), n.BaseAlign, mmoFlags,
				aaInfo);
			// Build a factor node to remember that this load is independent of the
			// other one.
			ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
			if (excessBits < nvt.Bits)
			{
				// Transfer low bits from the bottom of Hi to the top of Lo.
				lo = mDAG.GetNode(ISD.OR, loc, nvt, lo, mDAG.GetNode(ISD.SHL, loc, nvt, hi, mDAG.GetShiftAmountConstant((uint64)excessBits, nvt, loc)));
				// Move high bits to the right position in Hi.
				hi = mDAG.GetNode((extType == LoadExtType.SExtLoad) ? ISD.SRA : ISD.SRL, loc, nvt, hi, mDAG.GetShiftAmountConstant((uint64)(nvt.Bits - excessBits),
					nvt, loc));
			}
		}
		// Legalize the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), ch);
	}

	void ExpandIntResLogical(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		GetExpandedInteger(n[0], ref ll, ref lh);
		GetExpandedInteger(n[1], ref rl, ref rh);
		SDNodeFlags flags = default;
		if (n.mOpcode == ISD.OR)
			flags = flags.With(.Disjoint, n.mFlags.Has(.Disjoint));
		lo = mDAG.GetNode(n.mOpcode, loc, ll.Type, ll, rl, flags);
		hi = mDAG.GetNode(n.mOpcode, loc, ll.Type, lh, rh, flags);
	}

	void ExpandIntResMUL(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		GetExpandedInteger(n[0], ref ll, ref lh);
		GetExpandedInteger(n[1], ref rl, ref rh);
		if (mTLI.ExpandMUL(n, ref lo, ref hi, nvt, mDAG, MulExpansionKind.OnlyLegalOrCustom, ll, lh, rl, rh))
			return;
		// If nothing else, we can make a libcall.
		let lc = RTLIB.GetFP("MUL", type);
		let lcImpl = lc;
		if (!mTLI.HasLibcall(lcImpl))
		{
			// Perform a wide multiplication where the wide type is the original VT and
			// the 4 parts are the split arguments.
			mTLI.ForceExpandMultiply(mDAG, loc, false, ref lo, ref hi, ll, rl, lh, rh);
			return;
		}
		// Note that we don't need to do a wide MUL here since we don't care about the
		// upper half of the result if it exceeds VT.
		SDValue[?] ops = .(n[0], n[1]);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		SplitInteger(mTLI.MakeLibCall(mDAG, lcImpl, type, ops, callOptions, loc).result, ref lo, ref hi);
	}

	void ExpandIntResREADCOUNTER(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let vts = mDAG.GetVTList(nvt, nvt, MVT.Other);
		let r = mDAG.GetNode(n.mOpcode, loc, vts, n[0]);
		lo = r.GetValue(0);
		hi = r.GetValue(1);
		ReplaceValueWith(SDValue(n, 1), r.GetValue(2));
	}

	void ExpandIntResAVG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let result = mTLI.ExpandAVG(n, mDAG);
		SplitInteger(result, ref lo, ref hi);
	}

	void ExpandIntResADDSUBSAT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let result = mTLI.ExpandAddSubSat(n, mDAG);
		SplitInteger(result, ref lo, ref hi);
	}

	void ExpandIntResSHLSAT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let result = mTLI.ExpandShlSat(n, mDAG);
		SplitInteger(result, ref lo, ref hi);
	}

	/// This performs an expansion of the integer result for a fixed point
	/// multiplication. The default expansion performs rounding down towards
	/// negative infinity, though targets that do care about rounding should specify
	/// a target hook for rounding and provide their own expansion or lowering of
	/// fixed point multiplication to be consistent with rounding.
	void ExpandIntResMULFIX(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		int vtSize = type.ScalarBits;
		let lhs = n[0];
		let rhs = n[1];
		let scale = n.GetConstantOperand(2);
		let saturating = (n.mOpcode == ISD.SMULFIXSAT) || (n.mOpcode == ISD.UMULFIXSAT);
		let signed = (n.mOpcode == ISD.SMULFIX) || (n.mOpcode == ISD.SMULFIXSAT);
		// Handle special case when scale is equal to zero.
		if (scale == 0)
		{
			SDValue result = default;
			if (!saturating)
				result = mDAG.GetNode(ISD.MUL, loc, type, lhs, rhs);
			else
			{
				let boolVT = GetSetCCResultType(type);
				int32 mulOp = signed ? ISD.SMULO : ISD.UMULO;
				result = mDAG.GetNode(mulOp, loc, mDAG.GetVTList(type, boolVT), lhs, rhs);
				let product = result.GetValue(0);
				let overflow = result.GetValue(1);
				if (signed)
				{
					let minVal = APInt.SignedMin(vtSize);
					let maxVal = APInt.SignedMax(vtSize);
					let satMin = mDAG.GetConstant(minVal, loc, type);
					let satMax = mDAG.GetConstant(maxVal, loc, type);
					let zero = mDAG.GetConstant(0, loc, type);
					// Xor the inputs, if resulting sign bit is 0 the product will be
					// positive, else negative.
					let xor = mDAG.GetNode(ISD.XOR, loc, type, lhs, rhs);
					let prodNeg = mDAG.GetSetCC(loc, boolVT, xor, zero, CondCode.SETLT);
					result = mDAG.GetSelect(loc, type, prodNeg, satMin, satMax);
					result = mDAG.GetSelect(loc, type, overflow, result, product);
				}
				else
				{
					// For unsigned multiplication, we only need to check the max since we
					// can't really overflow towards zero.
					let maxVal = APInt.AllOnes(vtSize);
					let satMax = mDAG.GetConstant(maxVal, loc, type);
					result = mDAG.GetSelect(loc, type, overflow, satMax, product);
				}
			}
			SplitInteger(result, ref lo, ref hi);
			return;
		}
		// For SMULFIX[SAT] we only expect to find Scale<VTSize, but this assert will
		// cover for unhandled cases below, while still being valid for UMULFIX[SAT].
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		GetExpandedInteger(lhs, ref ll, ref lh);
		GetExpandedInteger(rhs, ref rl, ref rh);
		let result = scope List<SDValue>();
		int32 loHiOp = signed ? ISD.SMUL_LOHI : ISD.UMUL_LOHI;
		if (!mTLI.ExpandMULLOHI(loHiOp, type, loc, lhs, rhs, result, nvt, mDAG, MulExpansionKind.OnlyLegalOrCustom, ll, lh, rl, rh))
		{
			result.Clear();
			result.Resize(4);
			SDValue loTmp = default;
			SDValue hiTmp = default;
			mTLI.ForceExpandWideMUL(mDAG, loc, signed, lhs, rhs, ref loTmp, ref hiTmp);
			SplitInteger(loTmp, ref result[0], ref result[1]);
			SplitInteger(hiTmp, ref result[2], ref result[3]);
		}
		int nvtSize = nvt.ScalarBits;
		// After getting the multiplication result in 4 parts, we need to perform a
		// shift right by the amount of the scale to get the result in that scale.
		// Let's say we multiply 2 64 bit numbers. The resulting value can be held in
		// 128 bits that are cut into 4 32-bit parts:
		//      HH       HL       LH       LL
		//  |---32---|---32---|---32---|---32---|
		// 128      96       64       32        0
		//                    |------VTSize-----|
		//                             |NVTSize-|
		// The resulting Lo and Hi would normally be in LL and LH after the shift. But
		// to avoid unneccessary shifting of all 4 parts, we can adjust the shift
		// amount and get Lo and Hi using two funnel shifts. Or for the special case
		// when Scale is a multiple of NVTSize we can just pick the result without
		// shifting.
		int part0 = (int)(scale / (uint64)nvtSize);
		// Part holding lowest bit needed.
		if ((scale % (uint64)nvtSize) != 0)
		{
			let shiftAmount = mDAG.GetShiftAmountConstant(scale % (uint64)nvtSize, nvt, loc);
			lo = mDAG.GetNode(ISD.FSHR, loc, nvt, result[part0 + 1], result[part0], shiftAmount);
			hi = mDAG.GetNode(ISD.FSHR, loc, nvt, result[part0 + 2], result[part0 + 1], shiftAmount);
		}
		else
		{
			lo = result[part0];
			hi = result[part0 + 1];
		}
		// Unless saturation is requested we are done. The result is in <Hi,Lo>.
		if (!saturating)
			return;
		// Can not overflow when there is no integer part.
		if (scale == (uint64)vtSize)
			return;
		// To handle saturation we must check for overflow in the multiplication.
		// Unsigned overflow happened if the upper (VTSize - Scale) bits (of Result)
		// aren't all zeroes.
		// Signed overflow happened if the upper (VTSize - Scale + 1) bits (of Result)
		// aren't all ones or all zeroes.
		// We cannot overflow past HH when multiplying 2 ints of size VTSize, so the
		// highest bit of HH determines saturation direction in the event of signed
		// saturation.
		let resultHL = result[2];
		let resultHH = result[3];
		SDValue satMax = default;
		SDValue satMin = default;
		let nvtZero = mDAG.GetConstant(0, loc, nvt);
		let nvtNeg1 = mDAG.GetAllOnesConstant(loc, nvt);
		let boolNVT = GetSetCCResultType(nvt);
		if (!signed)
		{
			if (scale < (uint64)nvtSize)
			{
				// Overflow happened if ((HH | (HL >> Scale)) != 0).
				let hlAdjusted = mDAG.GetNode(ISD.SRL, loc, nvt, resultHL, mDAG.GetShiftAmountConstant(scale, nvt, loc));
				let tmp = mDAG.GetNode(ISD.OR, loc, nvt, hlAdjusted, resultHH);
				satMax = mDAG.GetSetCC(loc, boolNVT, tmp, nvtZero, CondCode.SETNE);
			}
			else if (scale == (uint64)nvtSize)
			{
				// Overflow happened if (HH != 0).
				satMax = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtZero, CondCode.SETNE);
			}
			else if (scale < (uint64)vtSize)
			{
				// Overflow happened if ((HH >> (Scale - NVTSize)) != 0).
				let hlAdjusted = mDAG.GetNode(ISD.SRL, loc, nvt, resultHL, mDAG.GetShiftAmountConstant(scale - (uint64)nvtSize, nvt, loc));
				satMax = mDAG.GetSetCC(loc, boolNVT, hlAdjusted, nvtZero, CondCode.SETNE);
			}
			else
				Runtime.FatalError("Scale must be less or equal to VTSize for UMULFIXSAT(and saturation can't happen with Scale==VTSize).");
			hi = mDAG.GetSelect(loc, nvt, satMax, nvtNeg1, hi);
			lo = mDAG.GetSelect(loc, nvt, satMax, nvtNeg1, lo);
			return;
		}
		if (scale < (uint64)nvtSize)
		{
			// The number of overflow bits we can check are VTSize - Scale + 1 (we
			// include the sign bit). If these top bits are > 0, then we overflowed past
			// the max value. If these top bits are < -1, then we overflowed past the
			// min value. Otherwise, we did not overflow.
			int overflowBits = (int)(((uint64)vtSize - scale) + 1);
			let hlHiMask = mDAG.GetConstant(APInt.HighBitsSet(nvtSize, overflowBits - nvtSize), loc, nvt);
			let hlLoMask = mDAG.GetConstant(APInt.LowBitsSet(nvtSize, vtSize - overflowBits), loc, nvt);
			// We overflow max if HH > 0 or (HH == 0 && HL > HLLoMask).
			let hhgt0 = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtZero, CondCode.SETGT);
			let hheq0 = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtZero, CondCode.SETEQ);
			let hlugt = mDAG.GetSetCC(loc, boolNVT, resultHL, hlLoMask, CondCode.SETUGT);
			satMax = mDAG.GetNode(ISD.OR, loc, boolNVT, hhgt0, mDAG.GetNode(ISD.AND, loc, boolNVT, hheq0, hlugt));
			// We overflow min if HH < -1 or (HH == -1 && HL < HLHiMask).
			let hhlt = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtNeg1, CondCode.SETLT);
			let hheq = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtNeg1, CondCode.SETEQ);
			let hlult = mDAG.GetSetCC(loc, boolNVT, resultHL, hlHiMask, CondCode.SETULT);
			satMin = mDAG.GetNode(ISD.OR, loc, boolNVT, hhlt, mDAG.GetNode(ISD.AND, loc, boolNVT, hheq, hlult));
		}
		else if (scale == (uint64)nvtSize)
		{
			// We overflow max if HH > 0 or (HH == 0 && HL sign bit is 1).
			let hhgt0 = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtZero, CondCode.SETGT);
			let hheq0 = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtZero, CondCode.SETEQ);
			let hlNeg = mDAG.GetSetCC(loc, boolNVT, resultHL, nvtZero, CondCode.SETLT);
			satMax = mDAG.GetNode(ISD.OR, loc, boolNVT, hhgt0, mDAG.GetNode(ISD.AND, loc, boolNVT, hheq0, hlNeg));
			// We overflow min if HH < -1 or (HH == -1 && HL sign bit is 0).
			let hhlt = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtNeg1, CondCode.SETLT);
			let hheq = mDAG.GetSetCC(loc, boolNVT, resultHH, nvtNeg1, CondCode.SETEQ);
			let hlPos = mDAG.GetSetCC(loc, boolNVT, resultHL, nvtZero, CondCode.SETGE);
			satMin = mDAG.GetNode(ISD.OR, loc, boolNVT, hhlt, mDAG.GetNode(ISD.AND, loc, boolNVT, hheq, hlPos));
		}
		else if (scale < (uint64)vtSize)
		{
			// This is similar to the case when we saturate if Scale < NVTSize, but we
			// only need to check HH.
			int overflowBits = (int)(((uint64)vtSize - scale) + 1);
			let hhHiMask = mDAG.GetConstant(APInt.HighBitsSet(nvtSize, overflowBits), loc, nvt);
			let hhLoMask = mDAG.GetConstant(APInt.LowBitsSet(nvtSize, nvtSize - overflowBits), loc, nvt);
			satMax = mDAG.GetSetCC(loc, boolNVT, resultHH, hhLoMask, CondCode.SETGT);
			satMin = mDAG.GetSetCC(loc, boolNVT, resultHH, hhHiMask, CondCode.SETLT);
		}
		else
			Runtime.FatalError("Illegal scale for signed fixed point mul.");
		// Saturate to signed maximum.
		let maxHi = APInt.SignedMax(nvtSize);
		let maxLo = APInt.AllOnes(nvtSize);
		hi = mDAG.GetSelect(loc, nvt, satMax, mDAG.GetConstant(maxHi, loc, nvt), hi);
		lo = mDAG.GetSelect(loc, nvt, satMax, mDAG.GetConstant(maxLo, loc, nvt), lo);
		// Saturate to signed minimum.
		let minHi = APInt.SignedMin(nvtSize);
		hi = mDAG.GetSelect(loc, nvt, satMin, mDAG.GetConstant(minHi, loc, nvt), hi);
		lo = mDAG.GetSelect(loc, nvt, satMin, nvtZero, lo);
	}

	void ExpandIntResDIVFIX(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		// Try expanding in the existing type first.
		var res = mTLI.ExpandFixedPointDiv(n.mOpcode, loc, n[0], n[1], (int)n.GetConstantOperand(2), mDAG);
		if (!res.IsValid)
			res = EarlyExpandDIVFIX(n, n[0], n[1], (int)n.GetConstantOperand(2), mTLI, mDAG);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResSADDSUBO(SDNode node, ref SDValue lo, ref SDValue hi)
	{
		let lhs = node[0];
		let rhs = node[1];
		SDLoc loc = node;
		SDValue ovf = default;
		let isAdd = node.mOpcode == ISD.SADDO;
		int32 carryOp = isAdd ? ISD.SADDO_CARRY : ISD.SSUBO_CARRY;
		let hasCarryOp = mTLI.IsOperationLegalOrCustom(carryOp, mTLI.GetTypeToExpandTo(lhs.Type));
		if (hasCarryOp)
		{
			// Expand the subcomponents.
			SDValue lhsl = default;
			SDValue lhsh = default;
			SDValue rhsl = default;
			SDValue rhsh = default;
			GetExpandedInteger(lhs, ref lhsl, ref lhsh);
			GetExpandedInteger(rhs, ref rhsl, ref rhsh);
			let vtList = mDAG.GetVTList(lhsl.Type, node.GetType(1));
			lo = mDAG.GetNode(isAdd ? ISD.UADDO : ISD.USUBO, loc, vtList, SDValue[?](lhsl, rhsl));
			hi = mDAG.GetNode(carryOp, loc, vtList, SDValue[?](lhsh, rhsh, lo.GetValue(1)));
			ovf = hi.GetValue(1);
		}
		else
		{
			// Expand the result by simply replacing it with the equivalent
			// non-overflow-checking operation.
			let sum = mDAG.GetNode((node.mOpcode == ISD.SADDO) ? ISD.ADD : ISD.SUB, loc, lhs.Type, lhs, rhs);
			SplitInteger(sum, ref lo, ref hi);
			// Compute the overflow.
			//   LHSSign -> LHS < 0
			//   RHSSign -> RHS < 0
			//   SumSign -> Sum < 0
			//   Add:
			//   Overflow -> (LHSSign == RHSSign) && (LHSSign != SumSign)
			//   Sub:
			//   Overflow -> (LHSSign != RHSSign) && (LHSSign != SumSign)
			// To get better codegen we can rewrite this by doing bitwise math on
			// the integers and extract the final sign bit at the end. So the
			// above becomes:
			//   Add:
			//   Overflow -> (~(LHS ^ RHS) & (LHS ^ Sum)) < 0
			//   Sub:
			//   Overflow -> ((LHS ^ RHS) & (LHS ^ Sum)) < 0
			// NOTE: This is different than the expansion we do in expandSADDSUBO
			// because it is more costly to determine the RHS is > 0 for SSUBO with the
			// integers split.
			let type = lhs.Type;
			var signsMatch = mDAG.GetNode(ISD.XOR, loc, type, lhs, rhs);
			if (isAdd)
				signsMatch = mDAG.GetNot(loc, signsMatch, type);
			let sumSignNE = mDAG.GetNode(ISD.XOR, loc, type, lhs, sum);
			ovf = mDAG.GetNode(ISD.AND, loc, type, signsMatch, sumSignNE);
			let oType = node.GetType(1);
			ovf = mDAG.GetSetCC(loc, oType, ovf, mDAG.GetConstant(0, loc, type), CondCode.SETLT);
		}
		// Use the calculated overflow everywhere.
		ReplaceValueWith(SDValue(node, 1), ovf);
	}

	void ExpandIntResSDIV(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		SDValue[?] ops = .(n[0], n[1]);
		if (mTLI.GetOperationAction(ISD.SDIVREM, type) == LegalizeAction.Custom)
		{
			let res = mDAG.GetNode(ISD.SDIVREM, loc, mDAG.GetVTList(type, type), ops);
			SplitInteger(res.GetValue(0), ref lo, ref hi);
			return;
		}
		let lc = RTLIB.GetFP("SDIV", type);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		SplitInteger(mTLI.MakeLibCall(mDAG, lc, type, ops, callOptions, loc).result, ref lo, ref hi);
	}

	void ExpandIntResShiftThroughStack(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let shiftee = n[0];
		let type = shiftee.Type;
		var shAmt = n[1];
		let shAmtVT = shAmt.Type;
		var loadVT = type;
		repeat
		{
			loadVT = mTLI.GetTypeToTransformTo(loadVT);
		}
		while (!mTLI.IsTypeLegal(loadVT));
		int shiftUnitInBits = loadVT.StoreSizeInBits;
		let isOneStepShift = mDAG.ComputeKnownBits(shAmt).CountMinTrailingZeros >= MathExtras.Log2((uint32)shiftUnitInBits);
		// If we can't do it as one step, we'll have two uses of shift amount,
		// and thus must freeze it.
		if (!isOneStepShift)
			shAmt = mDAG.GetFreeze(shAmt);
		int vtBitWidth = type.ScalarBits;
		int vtByteWidth = vtBitWidth / 8;
		int stackSlotByteWidth = 2 * vtByteWidth;
		int stackSlotBitWidth = 8 * stackSlotByteWidth;
		let stackSlotVT = EVT.Integer(stackSlotBitWidth);
		// Get a temporary stack slot 2x the width of our VT.
		// FIXME: reuse stack slots?
		let stackAlign = mDAG.GetReducedAlign(stackSlotVT, false);
		let stackPtr = mDAG.CreateStackTemporary(stackSlotVT.StoreSize, stackAlign);
		let ptrTy = stackPtr.Type;
		var ch = mDAG.EntryNode;
		let stackPtrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, ((FrameIndexSDNode)stackPtr.mNode).mIndex);
		// Extend the value, that is being shifted, to the entire stack slot's width.
		SDValue init = default;
		if (n.mOpcode != ISD.SHL)
		{
			int32 wideningOpc = (n.mOpcode == ISD.SRA) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			init = mDAG.GetNode(wideningOpc, loc, stackSlotVT, shiftee);
		}
		else
		{
			// For left-shifts, pad the Shiftee's LSB with zeros to twice it's width.
			let allZeros = mDAG.GetConstant(0, loc, type);
			init = mDAG.GetNode(ISD.BUILD_PAIR, loc, stackSlotVT, allZeros, shiftee);
		}
		// And spill it into the stack slot.
		ch = mDAG.GetStore(ch, loc, init, stackPtr, stackPtrInfo, stackAlign);
		// Now, compute the full-byte offset into stack slot from where we can load.
		// We have shift amount, which is in bits. Offset should point to an aligned
		// address.
		SDNodeFlags flags = default;
		flags = flags.With(.Exact, isOneStepShift);
		let srlTmp = mDAG.GetNode(ISD.SRL, loc, shAmtVT, shAmt, mDAG.GetConstant((uint64)MathExtras.Log2((uint32)shiftUnitInBits), loc, shAmtVT), flags);
		let bitOffset = mDAG.GetNode(ISD.SHL, loc, shAmtVT, srlTmp, mDAG.GetConstant((uint64)MathExtras.Log2((uint32)shiftUnitInBits), loc, shAmtVT));
		var byteOffset = mDAG.GetNode(ISD.SRL, loc, shAmtVT, bitOffset, mDAG.GetConstant(3, loc, shAmtVT), SDNodeFlags.Exact);
		// And clamp it, because OOB load is an immediate UB,
		// while shift overflow would have *just* been poison.
		byteOffset = mDAG.GetNode(ISD.AND, loc, shAmtVT, byteOffset, mDAG.GetConstant((uint64)(vtByteWidth - 1), loc, shAmtVT));
		// We have exactly two strategies on indexing into stack slot here:
		// 1. upwards starting from the beginning of the slot
		// 2. downwards starting from the middle of the slot
		// On little-endian machine, we pick 1. for right shifts and 2. for left-shift
		// and vice versa on big-endian machine.
		var willIndexUpwards = n.mOpcode != ISD.SHL;
		if (mDAG.mDataLayout.mBigEndian)
			willIndexUpwards = !willIndexUpwards;
		SDValue adjStackPtr = default;
		if (willIndexUpwards)
			adjStackPtr = stackPtr;
		else
		{
			adjStackPtr = mDAG.GetMemBasePlusOffset(stackPtr, mDAG.GetConstant((uint64)vtByteWidth, loc, ptrTy), loc);
			byteOffset = mDAG.GetNegative(byteOffset, loc, shAmtVT);
		}
		// Get the pointer somewhere into the stack slot from which we need to load.
		byteOffset = mDAG.GetSExtOrTrunc(byteOffset, loc, ptrTy);
		adjStackPtr = mDAG.GetMemBasePlusOffset(adjStackPtr, byteOffset, loc);
		// And load it! While the load is not legal, legalizing it is obvious.
		var res = mDAG.GetLoad(type, loc, ch, adjStackPtr, MachinePointerInfo.UnknownStack(mDAG.mMF), MathExtras.CommonAlignment(stackAlign,
			(uint64)loadVT.StoreSize));
		// If we may still have a remaining bits to shift by, do so now.
		if (!isOneStepShift)
		{
			let shAmtRem = mDAG.GetNode(ISD.AND, loc, shAmtVT, shAmt, mDAG.GetConstant((uint64)(shiftUnitInBits - 1), loc, shAmtVT));
			res = mDAG.GetNode(n.mOpcode, loc, type, res, shAmtRem);
		}
		// Finally, split the computed value.
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResShift(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		int32 opc = n.mOpcode;
		SDLoc loc = n;
		// If we can emit an efficient shift operation, do so now.  Check to see if
		// the RHS is a constant.
		if (let cn = n[1].mNode as ConstantSDNode)
			return ExpandShiftByConstant(n, cn.APIntValue, ref lo, ref hi);
		// If we can determine that the high bit of the shift is zero or one, even if
		// the low bits are variable, emit this shift in an optimized form.
		if (ExpandShiftWithKnownAmountBit(n, ref lo, ref hi))
			return;
		// If this target supports shift_PARTS, use it.  First, map to the _PARTS opc.
		int32 partsOpc = 0;
		if (opc == ISD.SHL)
			partsOpc = ISD.SHL_PARTS;
		else if (opc == ISD.SRL)
			partsOpc = ISD.SRL_PARTS;
		else
			partsOpc = ISD.SRA_PARTS;
		// Next check to see if the target supports this SHL_PARTS operation or if it
		// will custom expand it. Don't lower this to SHL_PARTS when we optimise for
		// size, but create a libcall instead.
		let nvt = mTLI.GetTypeToTransformTo(type);
		let action = mTLI.GetOperationAction(partsOpc, nvt);
		let legalOrCustom = ((action == LegalizeAction.Legal) && mTLI.IsTypeLegal(nvt)) || (action == LegalizeAction.Custom);
		int expansionFactor = 1;
		// That VT->NVT expansion is one step. But will we re-expand NVT?
		for (var tmpVT = nvt; ; )
		{
			let newTMPVT = mTLI.GetTypeToTransformTo(tmpVT);
			if (newTMPVT == tmpVT)
				break;
			tmpVT = newTMPVT;
			expansionFactor++;
		}
		let s = mTLI.PreferredShiftLegalizationStrategy(mDAG, n, expansionFactor);
		if (s == ShiftLegalizationStrategy.ExpandThroughStack)
			return ExpandIntResShiftThroughStack(n, ref lo, ref hi);
		if (legalOrCustom && (s != ShiftLegalizationStrategy.LowerToLibcall))
		{
			// Expand the subcomponents.
			SDValue lhsl = default;
			SDValue lhsh = default;
			GetExpandedInteger(n[0], ref lhsl, ref lhsh);
			let type = lhsl.Type;
			// If the shift amount operand is coming from a vector legalization it may
			// have an illegal type.  Fix that first by casting the operand, otherwise
			// the new SHL_PARTS operation would need further legalization.
			var shiftOp = n[1];
			let shiftTy = mTLI.GetShiftAmountTy(type, mDAG.mDataLayout);
			if (shiftOp.Type != shiftTy)
				shiftOp = mDAG.GetZExtOrTrunc(shiftOp, loc, shiftTy);
			SDValue[?] ops = .(lhsl, lhsh, shiftOp);
			lo = mDAG.GetNode(partsOpc, loc, mDAG.GetVTList(type, type), ops);
			hi = lo.GetValue(1);
			return;
		}
		// Otherwise, emit a libcall.
		var lc = RTLIB.UNKNOWN_LIBCALL;
		bool isSigned = false;
		if (opc == ISD.SHL)
		{
			isSigned = false;
			// sign irrelevant
			lc = RTLIB.GetFP("SHL", type);
		}
		else if (opc == ISD.SRL)
		{
			isSigned = false;
			lc = RTLIB.GetFP("SRL", type);
		}
		else
		{
			isSigned = true;
			lc = RTLIB.GetFP("SRA", type);
		}
		let libcallImpl = lc;
		if (mTLI.HasLibcall(libcallImpl))
		{
			let shAmtTy = EVT.Integer(mDAG.mLibInfo.IntSize);
			let shAmt = mDAG.GetZExtOrTrunc(n[1], loc, shAmtTy);
			SDValue[?] ops = .(n[0], shAmt);
			MakeLibCallOptions callOptions = default;
			callOptions.mIsSigned = isSigned;
			SplitInteger(mTLI.MakeLibCall(mDAG, libcallImpl, type, ops, callOptions, loc).result, ref lo, ref hi);
			return;
		}
		if (!ExpandShiftWithUnknownAmountBit(n, ref lo, ref hi))
			Runtime.FatalError("Unsupported shift!");
	}

	void ExpandIntResSIGNEXTEND(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let op = n[0];
		if (op.Type.BitsLE(nvt))
		{
			// The low part is sign extension of the input (degenerates to a copy).
			lo = mDAG.GetNode(ISD.SIGN_EXTEND, loc, nvt, n[0]);
			// The high part is obtained by SRA'ing all but one of the bits of low part.
			int loSize = nvt.Bits;
			hi = mDAG.GetNode(ISD.SRA, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)(loSize - 1), nvt, loc));
		}
		else
		{
			// For example, extension of an i48 to an i64.  The operand type necessarily
			// promotes to the result type, so will end up being expanded too.
			let res = GetPromotedInteger(op);
			// Split the promoted operand.  This will simplify when it is expanded.
			SplitInteger(res, ref lo, ref hi);
			int excessBits = op.Bits - nvt.Bits;
			hi = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, hi.Type, hi, mDAG.GetValueType(EVT.Integer(excessBits)));
		}
	}

	void ExpandIntResSIGNEXTENDINREG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedInteger(n[0], ref lo, ref hi);
		let evt = ((VTSDNode)n[1].mNode).mVT;
		if (evt.BitsLE(lo.Type))
		{
			// sext_inreg the low part if needed.
			lo = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, lo.Type, lo, n[1]);
			// The high part gets the sign extension from the lo-part.  This handles
			// things like sextinreg V:i64 from i8.
			hi = mDAG.GetNode(ISD.SRA, loc, hi.Type, lo, mDAG.GetShiftAmountConstant((uint64)(hi.Bits - 1), hi.Type, loc));
		}
		else
		{
			// For example, extension of an i48 to an i64.  Leave the low part alone,
			// sext_inreg the high part.
			int excessBits = evt.Bits - lo.Bits;
			hi = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, hi.Type, hi, mDAG.GetValueType(EVT.Integer(excessBits)));
		}
	}

	void ExpandIntResSREM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		SDValue[?] ops = .(n[0], n[1]);
		if (mTLI.GetOperationAction(ISD.SDIVREM, type) == LegalizeAction.Custom)
		{
			let res = mDAG.GetNode(ISD.SDIVREM, loc, mDAG.GetVTList(type, type), ops);
			SplitInteger(res.GetValue(1), ref lo, ref hi);
			return;
		}
		let lc = RTLIB.GetFP("SREM", type);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		SplitInteger(mTLI.MakeLibCall(mDAG, lc, type, ops, callOptions, loc).result, ref lo, ref hi);
	}

	void ExpandIntResTRUNCATE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let inOp = n[0];
		let inVT = inOp.Type;
		SDLoc loc = n;
		lo = mDAG.GetNode(ISD.TRUNCATE, loc, nvt, inOp);
		hi = mDAG.GetNode(ISD.SRL, loc, inVT, inOp, mDAG.GetShiftAmountConstant((uint64)nvt.Bits, inVT, loc));
		hi = mDAG.GetNode(ISD.TRUNCATE, loc, nvt, hi);
	}

	void ExpandIntResXMULO(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		if (n.mOpcode == ISD.UMULO)
		{
			// This section expands the operation into the following sequence of
			// instructions. `iNh` here refers to a type which has half the bit width of
			// the type the original operation operated on.
			// %0 = %LHS.HI != 0 && %RHS.HI != 0
			// %1 = { iNh, i1 } @umul.with.overflow.iNh(iNh %LHS.HI, iNh %RHS.LO)
			// %2 = { iNh, i1 } @umul.with.overflow.iNh(iNh %RHS.HI, iNh %LHS.LO)
			// %3 = mul nuw iN (%LHS.LOW as iN), (%RHS.LOW as iN)
			// %4 = add iNh %1.0, %2.0 as iN
			// %5 = { iNh, i1 } @uadd.with.overflow.iNh(iNh %4, iNh %3.HIGH)
			// %lo = %3.LO
			// %hi = %5.0
			// %ovf = %0 || %1.1 || %2.1 || %5.1
			let lhs = n[0];
			let rhs = n[1];
			SDValue lhsHigh = default;
			SDValue lhsLow = default;
			SDValue rhsHigh = default;
			SDValue rhsLow = default;
			GetExpandedInteger(lhs, ref lhsLow, ref lhsHigh);
			GetExpandedInteger(rhs, ref rhsLow, ref rhsHigh);
			let halfVT = lhsLow.Type;
			let bitVT = n.GetType(1);
			let vtHalfWithO = mDAG.GetVTList(halfVT, bitVT);
			let halfZero = mDAG.GetConstant(0, loc, halfVT);
			var overflow = mDAG.GetNode(ISD.AND, loc, bitVT, mDAG.GetSetCC(loc, bitVT, lhsHigh, halfZero, CondCode.SETNE), mDAG.GetSetCC(loc, bitVT, rhsHigh,
				halfZero, CondCode.SETNE));
			let one = mDAG.GetNode(ISD.UMULO, loc, vtHalfWithO, lhsHigh, rhsLow);
			overflow = mDAG.GetNode(ISD.OR, loc, bitVT, overflow, one.GetValue(1));
			let two = mDAG.GetNode(ISD.UMULO, loc, vtHalfWithO, rhsHigh, lhsLow);
			overflow = mDAG.GetNode(ISD.OR, loc, bitVT, overflow, two.GetValue(1));
			let highSum = mDAG.GetNode(ISD.ADD, loc, halfVT, one, two);
			// Cannot use `UMUL_LOHI` directly, because some 32-bit targets (ARM) do not
			// know how to expand `i64,i64 = umul_lohi a, b` and abort (why isn’t this
			// operation recursively legalized?).
			// Many backends understand this pattern and will convert into LOHI
			// themselves, if applicable.
			let three = mDAG.GetNode(ISD.MUL, loc, type, mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, lhsLow), mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, rhsLow));
			SplitInteger(three, ref lo, ref hi);
			hi = mDAG.GetNode(ISD.UADDO, loc, vtHalfWithO, hi, highSum);
			overflow = mDAG.GetNode(ISD.OR, loc, bitVT, overflow, hi.GetValue(1));
			ReplaceValueWith(SDValue(n, 1), overflow);
			return;
		}
		let retTy = type.GetType(mDAG.mContext);
		let ptrVT = mTLI.GetPointerTy(mDAG.mDataLayout);
		let ptrTy = EVT(ptrVT).GetType(mDAG.mContext);
		// Replace this with a libcall that will check overflow.
		let lc = RTLIB.GetFP("MULO", type);
		let lcImpl = lc;
		// If we don't have the libcall or if the function we are compiling is the
		// implementation of the expected libcall (avoid inf-loop), expand inline.
		if ((!mTLI.HasLibcall(lcImpl)) || (mTLI.GetLibcallName(lcImpl) == mDAG.Source.mName))
		{
			// FIXME: This is not an optimal expansion, but better than crashing.
			SDValue mulLo = default;
			SDValue mulHi = default;
			mTLI.ForceExpandWideMUL(mDAG, loc, true, n[0], n[1], ref mulLo, ref mulHi);
			let sra = mDAG.GetNode(ISD.SRA, loc, type, mulLo, mDAG.GetShiftAmountConstant((uint64)(type.ScalarBits - 1), type, loc));
			let overflow = mDAG.GetSetCC(loc, n.GetType(1), mulHi, sra, CondCode.SETNE);
			SplitInteger(mulLo, ref lo, ref hi);
			ReplaceValueWith(SDValue(n, 1), overflow);
			return;
		}
		let temp = mDAG.CreateStackTemporary(ptrVT);
		// Temporary for the overflow value, default it to zero.
		let chain = mDAG.GetStore(mDAG.EntryNode, loc, mDAG.GetConstant(0, loc, ptrVT), temp, MachinePointerInfo());
		let args = scope List<ArgListEntry>();
		for (let op in n.Operands)
		{
			let argVT = op.Type;
			let argTy = argVT.GetType(mDAG.mContext);
			var entry = ArgListEntry(op, argTy);
			entry.mIsSExt = true;
			entry.mIsZExt = false;
			args.Add(entry);
		}
		// Also pass the address of the overflow check.
		var entry = ArgListEntry(temp, mDAG.mContext.GetPointer());
		entry.mIsSExt = true;
		entry.mIsZExt = false;
		args.Add(entry);
		let cli = scope CallLoweringInfo(mDAG);
		cli.mLoc = loc;
		cli.mChain = chain;
		cli.mArgs.AddRange(args);
		cli.SetLibCallee(lcImpl, retTy);
		cli.mRetSExt = true;
		let callInfo = mTLI.LowerCallTo(cli);
		SplitInteger(callInfo.result, ref lo, ref hi);
		let temp2 = mDAG.GetLoad(ptrVT, loc, callInfo.chain, temp, MachinePointerInfo());
		let ofl = mDAG.GetSetCC(loc, n.GetType(1), temp2, mDAG.GetConstant(0, loc, ptrVT), CondCode.SETNE);
		// Use the overflow from the libcall everywhere.
		ReplaceValueWith(SDValue(n, 1), ofl);
	}

	void ExpandIntResUDIV(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		SDValue[?] ops = .(n[0], n[1]);
		if (mTLI.GetOperationAction(ISD.UDIVREM, type) == LegalizeAction.Custom)
		{
			let res = mDAG.GetNode(ISD.UDIVREM, loc, mDAG.GetVTList(type, type), ops);
			SplitInteger(res.GetValue(0), ref lo, ref hi);
			return;
		}
		// Try to expand UDIV by constant.
		if (n[1].mNode is ConstantSDNode)
		{
			let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
			// Only if the new type is legal.
			if (IsTypeLegal(nvt))
			{
				SDValue inL = default;
				SDValue inH = default;
				GetExpandedInteger(n[0], ref inL, ref inH);
				let result = scope List<SDValue>();
				if (mTLI.ExpandDIVREMByConstant(n, result, nvt, mDAG, inL, inH))
				{
					lo = result[0];
					hi = result[1];
					return;
				}
			}
		}
		let lc = RTLIB.GetFP("UDIV", type);
		MakeLibCallOptions callOptions = default;
		SplitInteger(mTLI.MakeLibCall(mDAG, lc, type, ops, callOptions, loc).result, ref lo, ref hi);
	}

	void ExpandIntResUREM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		SDLoc loc = n;
		SDValue[?] ops = .(n[0], n[1]);
		if (mTLI.GetOperationAction(ISD.UDIVREM, type) == LegalizeAction.Custom)
		{
			let res = mDAG.GetNode(ISD.UDIVREM, loc, mDAG.GetVTList(type, type), ops);
			SplitInteger(res.GetValue(1), ref lo, ref hi);
			return;
		}
		// Try to expand UREM by constant.
		if (n[1].mNode is ConstantSDNode)
		{
			let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
			// Only if the new type is legal.
			if (IsTypeLegal(nvt))
			{
				SDValue inL = default;
				SDValue inH = default;
				GetExpandedInteger(n[0], ref inL, ref inH);
				let result = scope List<SDValue>();
				if (mTLI.ExpandDIVREMByConstant(n, result, nvt, mDAG, inL, inH))
				{
					lo = result[0];
					hi = result[1];
					return;
				}
			}
		}
		let lc = RTLIB.GetFP("UREM", type);
		MakeLibCallOptions callOptions = default;
		SplitInteger(mTLI.MakeLibCall(mDAG, lc, type, ops, callOptions, loc).result, ref lo, ref hi);
	}

	void ExpandIntResZEROEXTEND(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let op = n[0];
		if (op.Type.BitsLE(nvt))
		{
			// The low part is zero extension of the input (degenerates to a copy).
			lo = mDAG.GetNode(ISD.ZERO_EXTEND, loc, nvt, n[0]);
			hi = mDAG.GetConstant(0, loc, nvt);
			// The high part is just a zero.
		}
		else
		{
			// For example, extension of an i48 to an i64.  The operand type necessarily
			// promotes to the result type, so will end up being expanded too.
			let res = GetPromotedInteger(op);
			// Split the promoted operand.  This will simplify when it is expanded.
			SplitInteger(res, ref lo, ref hi);
			int excessBits = op.Bits - nvt.Bits;
			hi = mDAG.GetZeroExtendInReg(hi, loc, EVT.Integer(excessBits));
		}
	}

	void ExpandIntResATOMICLOAD(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let type = ((AtomicSDNode)n).mMemoryVT;
		let vts = mDAG.GetVTList(type, MVT.i1, MVT.Other);
		let zero = mDAG.GetConstant(0, loc, type);
		let swap = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, loc, ((AtomicSDNode)n).mMemoryVT, vts, n[0], n[1], zero, zero,
			((AtomicSDNode)n).mMMO);
		ReplaceValueWith(SDValue(n, 0), swap.GetValue(0));
		ReplaceValueWith(SDValue(n, 1), swap.GetValue(2));
	}

	void ExpandIntResVECREDUCE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// TODO For VECREDUCE_(AND|OR|XOR) we could split the vector and calculate
		// both halves independently.
		let res = mTLI.ExpandVecReduce(n, mDAG);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResRotate(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Delegate to funnel-shift expansion.
		SDLoc loc = n;
		int32 opcode = (n.mOpcode == ISD.ROTL) ? ISD.FSHL : ISD.FSHR;
		let res = mDAG.GetNode(opcode, loc, n.GetType(0), n[0], n[0], n[1]);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResFunnelShift(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Values numbered from least significant to most significant.
		SDValue in1 = default;
		SDValue in2 = default;
		SDValue in3 = default;
		SDValue in4 = default;
		GetExpandedInteger(n[0], ref in3, ref in4);
		GetExpandedInteger(n[1], ref in1, ref in2);
		let halfVT = in1.Type;
		SDLoc loc = n;
		int32 opc = n.mOpcode;
		let shAmt = n[2];
		let shAmtVT = shAmt.Type;
		let shAmtCCVT = GetSetCCResultType(shAmtVT);
		// If the shift amount is at least half the bitwidth, swap the inputs.
		int halfVTBits = halfVT.ScalarBits;
		let andNode = mDAG.GetNode(ISD.AND, loc, shAmtVT, shAmt, mDAG.GetConstant((uint64)halfVTBits, loc, shAmtVT));
		let cond = mDAG.GetSetCC(loc, shAmtCCVT, andNode, mDAG.GetConstant(0, loc, shAmtVT), (opc == ISD.FSHL) ? CondCode.SETNE : CondCode.SETEQ);
		// Expand to a pair of funnel shifts.
		let newShAmtVT = mTLI.GetShiftAmountTy(halfVT, mDAG.mDataLayout);
		let newShAmt = mDAG.GetAnyExtOrTrunc(shAmt, loc, newShAmtVT);
		let select1 = mDAG.GetNode(ISD.SELECT, loc, halfVT, cond, in1, in2);
		let select2 = mDAG.GetNode(ISD.SELECT, loc, halfVT, cond, in2, in3);
		let select3 = mDAG.GetNode(ISD.SELECT, loc, halfVT, cond, in3, in4);
		lo = mDAG.GetNode(opc, loc, halfVT, select2, select1, newShAmt);
		hi = mDAG.GetNode(opc, loc, halfVT, select3, select2, newShAmt);
	}

	void ExpandIntResCLMUL(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		if (n.mOpcode != ISD.CLMUL)
		{
			let res = mTLI.ExpandCLMUL(n, mDAG);
			return SplitInteger(res, ref lo, ref hi);
		}
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		GetExpandedInteger(n[0], ref ll, ref lh);
		GetExpandedInteger(n[1], ref rl, ref rh);
		let halfVT = ll.Type;
		SDLoc loc = n;
		// The low bits are a direct CLMUL of the the low bits.
		lo = mDAG.GetNode(ISD.CLMUL, loc, halfVT, ll, rl);
		// We compute two Hi-Lo cross-products, XOR them, and XOR it with the overflow
		// of the CLMUL of the low bits (given by CLMULH of the low bits) to yield the
		// final high bits.
		let loH = mDAG.GetNode(ISD.CLMULH, loc, halfVT, ll, rl);
		let hiLoCross1 = mDAG.GetNode(ISD.CLMUL, loc, halfVT, ll, rh);
		let hiLoCross2 = mDAG.GetNode(ISD.CLMUL, loc, halfVT, lh, rl);
		let hiLoCross = mDAG.GetNode(ISD.XOR, loc, halfVT, hiLoCross1, hiLoCross2);
		hi = mDAG.GetNode(ISD.XOR, loc, halfVT, loH, hiLoCross);
	}

	void ExpandIntResVSCALE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		let halfVT = EVT.Integer(n.GetType(0).Bits / 2);
		SDLoc loc = n;
		// We assume VSCALE(1) fits into a legal integer.
		let one = APInt(halfVT.Bits, 1);
		var vScaleBase = mDAG.GetVScale(loc, halfVT, one);
		vScaleBase = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, vScaleBase);
		let res = mDAG.GetNode(ISD.MUL, loc, type, vScaleBase, n[0]);
		SplitInteger(res, ref lo, ref hi);
	}

	void ExpandIntResREADREGISTER(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		CodeGenError.Fatal("cannot use llvm.read_register with illegal type");
		ReplaceValueWith(SDValue(n, 1), n[0]);
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetPoison(loVT);
		hi = mDAG.GetPoison(hiVT);
	}

	///  Integer Operand Expansion
	/// ExpandIntegerOperand - This method is called when the specified operand of
	/// the specified node is found to need expansion.  At this point, all of the
	/// result types of the node are known to be legal, but other operands of the
	/// node may need promotion or expansion as well as the specified one.
	bool ExpandIntegerOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = ExpandOpBITCAST(n);
		case ISD.BR_CC:
			res = ExpandIntOpBRCC(n);
		case ISD.BUILD_VECTOR:
			res = ExpandOpBUILDVECTOR(n);
		case ISD.EXTRACT_ELEMENT:
			res = ExpandOpEXTRACTELEMENT(n);
		case ISD.FAKE_USE:
			res = ExpandOpFAKEUSE(n);
		case ISD.INSERT_VECTOR_ELT:
			res = ExpandOpINSERTVECTORELT(n);
		case ISD.SCALAR_TO_VECTOR:
			res = ExpandOpSCALARTOVECTOR(n);
		case ISD.SPLAT_VECTOR:
			res = ExpandIntOpSPLATVECTOR(n);
		case ISD.SELECT_CC:
			res = ExpandIntOpSELECTCC(n);
		case ISD.SETCC:
			res = ExpandIntOpSETCC(n);
		case ISD.SETCCCARRY:
			res = ExpandIntOpSETCCCARRY(n);
		case ISD.STRICT_SINT_TO_FP, ISD.SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.UINT_TO_FP:
			res = ExpandIntOpXINTTOFP(n);
		case ISD.STORE:
			res = ExpandIntOpSTORE((StoreSDNode)n, opNo);
		case ISD.TRUNCATE:
			res = ExpandIntOpTRUNCATE(n);
		case ISD.SHL, ISD.SRA, ISD.SRL, ISD.ROTL, ISD.ROTR:
			res = ExpandIntOpShift(n);
		case ISD.RETURNADDR, ISD.FRAMEADDR:
			res = ExpandIntOpRETURNADDR(n);
		case ISD.SCMP, ISD.UCMP:
			res = ExpandIntOpCMP(n);
		case ISD.ATOMIC_STORE:
			res = ExpandIntOpATOMICSTORE(n);
		case ISD.STACKMAP:
			res = ExpandIntOpSTACKMAP(n, opNo);
		case ISD.PATCHPOINT:
			res = ExpandIntOpPATCHPOINT(n, opNo);
		case ISD.EXPERIMENTAL_VP_STRIDED_LOAD, ISD.EXPERIMENTAL_VP_STRIDED_STORE:
			res = ExpandIntOpVPSTRIDED(n, opNo);
		case ISD.WRITE_REGISTER:
			res = ExpandIntOpWRITEREGISTER(n, opNo);
		default:
			CodeGenError.Fatal("Do not know how to expand this operator's operand!");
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

	/// IntegerExpandSetCCOperands - Expand the operands of a comparison.  This code
	/// is shared among BR_CC, SELECT_CC, and SETCC handlers.
	void IntegerExpandSetCCOperands(ref SDValue newLHS, ref SDValue newRHS, ref CondCode ccCode, SDLoc loc)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetExpandedInteger(newLHS, ref lhsLo, ref lhsHi);
		GetExpandedInteger(newRHS, ref rhsLo, ref rhsHi);
		if ((ccCode == CondCode.SETEQ) || (ccCode == CondCode.SETNE))
		{
			if ((rhsLo == rhsHi) && SDPattern.IsAllOnesConstant(rhsLo))
			{
				// Equality comparison to -1.
				newLHS = mDAG.GetNode(ISD.AND, loc, lhsLo.Type, lhsLo, lhsHi);
				newRHS = rhsLo;
				return;
			}
			newLHS = mDAG.GetNode(ISD.XOR, loc, lhsLo.Type, lhsLo, rhsLo);
			newRHS = mDAG.GetNode(ISD.XOR, loc, lhsLo.Type, lhsHi, rhsHi);
			newLHS = mDAG.GetNode(ISD.OR, loc, newLHS.Type, newLHS, newRHS);
			newRHS = mDAG.GetConstant(0, loc, newLHS.Type);
			return;
		}
		// If this is a comparison of the sign bit, just look at the top part.
		// X > -1,  x < 0
		if (let cst = newRHS.mNode as ConstantSDNode)
		{
			if (((ccCode == CondCode.SETLT) && cst.IsZero) || ((ccCode == CondCode.SETGT) && cst.IsAllOnes))
			{
				// X > -1
				newLHS = lhsHi;
				newRHS = rhsHi;
				return;
			}
		}
		// FIXME: This generated code sucks.
		CondCode lowCC = default;
		switch (ccCode)
		{
		case CondCode.SETLT, CondCode.SETULT:
			lowCC = CondCode.SETULT;
		case CondCode.SETGT, CondCode.SETUGT:
			lowCC = CondCode.SETUGT;
		case CondCode.SETLE, CondCode.SETULE:
			lowCC = CondCode.SETULE;
		case CondCode.SETGE, CondCode.SETUGE:
			lowCC = CondCode.SETUGE;
		default:
			Runtime.FatalError("Unknown integer setcc!");
		}
		// LoCmp = lo(op1) < lo(op2)   // Always unsigned comparison
		// HiCmp = hi(op1) < hi(op2)   // Signedness depends on operands
		// dest  = hi(op1) == hi(op2) ? LoCmp : HiCmp;
		// NOTE: on targets without efficient SELECT of bools, we can always use
		// this identity: (B1 ? B2 : B3) --> (B1 & B2)|(!B1&B3)
		let dagCombineInfo = scope DAGCombinerInfo(mDAG, CombineLevel.AfterLegalizeTypes, true, null);
		SDValue loCmp = default;
		SDValue hiCmp = default;
		if (mTLI.IsTypeLegal(lhsLo.Type) && mTLI.IsTypeLegal(rhsLo.Type))
			loCmp = mTLI.SimplifySetCC(GetSetCCResultType(lhsLo.Type), lhsLo, rhsLo, lowCC, false, dagCombineInfo, loc);
		if (loCmp.mNode == null)
			loCmp = mDAG.GetSetCC(loc, GetSetCCResultType(lhsLo.Type), lhsLo, rhsLo, lowCC);
		if (mTLI.IsTypeLegal(lhsHi.Type) && mTLI.IsTypeLegal(rhsHi.Type))
			hiCmp = mTLI.SimplifySetCC(GetSetCCResultType(lhsHi.Type), lhsHi, rhsHi, ccCode, false, dagCombineInfo, loc);
		if (hiCmp.mNode == null)
			hiCmp = mDAG.GetNode(ISD.SETCC, loc, GetSetCCResultType(lhsHi.Type), lhsHi, rhsHi, mDAG.GetCondCode(ccCode));
		let loCmpC = loCmp.mNode as ConstantSDNode;
		let hiCmpC = hiCmp.mNode as ConstantSDNode;
		let eqAllowed = ccCode.IsTrueWhenEqual;
		// FIXME: Is the HiCmpC->isOne() here correct for
		// ZeroOrNegativeOneBooleanContent.
		if ((eqAllowed && ((hiCmpC != null) && hiCmpC.IsZero)) || (!eqAllowed && (((hiCmpC != null) && hiCmpC.IsOne) || ((loCmpC != null) && loCmpC.IsZero))))
		{
			// For LE / GE, if high part is known false, ignore the low part.
			// For LT / GT: if low part is known false, return the high part.
			//              if high part is known true, ignore the low part.
			newLHS = hiCmp;
			newRHS = default;
			return;
		}
		if (lhsHi == rhsHi)
		{
			// Comparing the low bits is enough.
			newLHS = loCmp;
			newRHS = default;
			return;
		}
		// Lower with SETCCCARRY if the target supports it.
		let hiVT = lhsHi.Type;
		let expandVT = mTLI.GetTypeToExpandTo(hiVT);
		let hasSETCCCARRY = mTLI.IsOperationLegalOrCustom(ISD.SETCCCARRY, expandVT);
		// FIXME: Make all targets support this, then remove the other lowering.
		if (hasSETCCCARRY)
		{
			// SETCCCARRY can detect < and >= directly. For > and <=, flip
			// operands and condition code.
			var flipOperands = false;
			switch (ccCode)
			{
			case CondCode.SETGT:
				ccCode = CondCode.SETLT;
				flipOperands = true;
			case CondCode.SETUGT:
				ccCode = CondCode.SETULT;
				flipOperands = true;
			case CondCode.SETLE:
				ccCode = CondCode.SETGE;
				flipOperands = true;
			case CondCode.SETULE:
				ccCode = CondCode.SETUGE;
				flipOperands = true;
			default:
				break;
			}
			if (flipOperands)
			{
				Swap!(lhsLo, rhsLo);
				Swap!(lhsHi, rhsHi);
			}
			// Perform a wide subtraction, feeding the carry from the low part into
			// SETCCCARRY. The SETCCCARRY operation is essentially looking at the high
			// part of the result of LHS - RHS. It is negative iff LHS < RHS. It is
			// zero or positive iff LHS >= RHS.
			let loVT = lhsLo.Type;
			let vtList = mDAG.GetVTList(loVT, GetSetCCResultType(loVT));
			let lowCmp = mDAG.GetNode(ISD.USUBO, loc, vtList, lhsLo, rhsLo);
			let res = mDAG.GetNode(ISD.SETCCCARRY, loc, GetSetCCResultType(hiVT), lhsHi, rhsHi, lowCmp.GetValue(1), mDAG.GetCondCode(ccCode));
			newLHS = res;
			newRHS = default;
			return;
		}
		newLHS = mTLI.SimplifySetCC(GetSetCCResultType(hiVT), lhsHi, rhsHi, CondCode.SETEQ, false, dagCombineInfo, loc);
		if (newLHS.mNode == null)
			newLHS = mDAG.GetSetCC(loc, GetSetCCResultType(hiVT), lhsHi, rhsHi, CondCode.SETEQ);
		newLHS = mDAG.GetSelect(loc, loCmp.Type, newLHS, loCmp, hiCmp);
		newRHS = default;
	}

	SDValue ExpandIntOpBRCC(SDNode n)
	{
		var newLHS = n[2];
		var newRHS = n[3];
		var ccCode = ((CondCodeSDNode)n[1].mNode).mCondition;
		IntegerExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n);
		// If ExpandSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], mDAG.GetCondCode(ccCode), newLHS, newRHS, n[4]), 0);
	}

	SDValue ExpandIntOpSELECTCC(SDNode n)
	{
		var newLHS = n[0];
		var newRHS = n[1];
		var ccCode = ((CondCodeSDNode)n[4].mNode).mCondition;
		IntegerExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n);
		// If ExpandSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, newLHS, newRHS, n[2], n[3], mDAG.GetCondCode(ccCode)), 0);
	}

	SDValue ExpandIntOpSETCC(SDNode n)
	{
		var newLHS = n[0];
		var newRHS = n[1];
		var ccCode = ((CondCodeSDNode)n[2].mNode).mCondition;
		IntegerExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n);
		// If ExpandSetCCOperands returned a scalar, use it.
		if (newRHS.mNode == null)
			return newLHS;
		// Otherwise, update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, newLHS, newRHS, mDAG.GetCondCode(ccCode)), 0);
	}

	SDValue ExpandIntOpSETCCCARRY(SDNode n)
	{
		let lhs = n[0];
		let rhs = n[1];
		let carry = n[2];
		let cond = n[3];
		SDLoc loc = n;
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetExpandedInteger(lhs, ref lhsLo, ref lhsHi);
		GetExpandedInteger(rhs, ref rhsLo, ref rhsHi);
		// Expand to a USUBO_CARRY for the low part and a SETCCCARRY for the high.
		let vtList = mDAG.GetVTList(lhsLo.Type, carry.Type);
		let lowCmp = mDAG.GetNode(ISD.USUBO_CARRY, loc, vtList, lhsLo, rhsLo, carry);
		return mDAG.GetNode(ISD.SETCCCARRY, loc, n.GetType(0), lhsHi, rhsHi, lowCmp.GetValue(1), cond);
	}

	SDValue ExpandIntOpSPLATVECTOR(SDNode n)
	{
		// Split the operand and replace with SPLAT_VECTOR_PARTS.
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedInteger(n[0], ref lo, ref hi);
		return mDAG.GetNode(ISD.SPLAT_VECTOR_PARTS, n, n.GetType(0), lo, hi);
	}

	SDValue ExpandIntOpShift(SDNode n)
	{
		// The value being shifted is legal, but the shift amount is too big.
		// It follows that either the result of the shift is undefined, or the
		// upper half of the shift amount is zero.  Just use the lower half.
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedInteger(n[1], ref lo, ref hi);
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], lo), 0);
	}

	SDValue ExpandIntOpCMP(SDNode n) => mTLI.ExpandCMP(n, mDAG);

	SDValue ExpandIntOpRETURNADDR(SDNode n)
	{
		// The argument of RETURNADDR / FRAMEADDR builtin is 32 bit contant.  This
		// surely makes pretty nice problems on 8/16 bit targets. Just truncate this
		// constant to valid type.
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedInteger(n[0], ref lo, ref hi);
		return SDValue(mDAG.UpdateNodeOperands(n, lo), 0);
	}

	SDValue ExpandIntOpXINTTOFP(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let isSigned = (n.mOpcode == ISD.SINT_TO_FP) || (n.mOpcode == ISD.STRICT_SINT_TO_FP);
		let chain = isStrict ? n[0] : SDValue();
		let op = n[isStrict ? 1 : 0];
		let dstVT = n.GetType(0);
		let lc = isSigned ? RTLIB.GetSIntToFP(op.Type, dstVT) : RTLIB.GetUIntToFP(op.Type, dstVT);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = true;
		let tmp = mTLI.MakeLibCall(mDAG, lc, dstVT, op, callOptions, n, chain);
		if (!isStrict)
			return tmp.result;
		ReplaceValueWith(SDValue(n, 1), tmp.chain);
		ReplaceValueWith(SDValue(n, 0), tmp.result);
		return default;
	}

	SDValue ExpandIntOpSTORE(StoreSDNode n, int opNo)
	{
		if (SDPattern.IsNormalStore(n))
			return ExpandOpNormalStore(n, opNo);
		let type = n[1].Type;
		let nvt = mTLI.GetTypeToTransformTo(type);
		let ch = n.Chain;
		var ptr = n.BasePtr;
		let mmoFlags = n.mMMO.mFlags;
		let aaInfo = n.AAInfo;
		SDLoc loc = n;
		SDValue lo = default;
		SDValue hi = default;
		if (n.mMemoryVT.BitsLE(nvt))
		{
			GetExpandedInteger(n.Val, ref lo, ref hi);
			return mDAG.GetTruncStore(ch, loc, lo, ptr, n.PointerInfo, n.mMemoryVT, n.BaseAlign, mmoFlags, aaInfo);
		}
		if (!mDAG.mDataLayout.mBigEndian)
		{
			// Little-endian - low bits are at low addresses.
			GetExpandedInteger(n.Val, ref lo, ref hi);
			lo = mDAG.GetStore(ch, loc, lo, ptr, n.PointerInfo, n.BaseAlign, mmoFlags, aaInfo);
			int excessBits = n.mMemoryVT.Bits - nvt.Bits;
			let nevt = EVT.Integer(excessBits);
			// Increment the pointer to the other half.
			int incrementSize = nvt.Bits / 8;
			ptr = mDAG.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
			hi = mDAG.GetTruncStore(ch, loc, hi, ptr, n.PointerInfo.WithOffset(incrementSize), nevt, n.BaseAlign, mmoFlags, aaInfo);
			return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
		}
		// Big-endian - high bits are at low addresses.  Favor aligned stores at
		// the cost of some bit-fiddling.
		GetExpandedInteger(n.Val, ref lo, ref hi);
		let extVT = n.mMemoryVT;
		int eBytes = extVT.StoreSize;
		int incrementSize = nvt.Bits / 8;
		int excessBits = (eBytes - incrementSize) * 8;
		let hiVT = EVT.Integer(extVT.Bits - excessBits);
		if (excessBits < nvt.Bits)
		{
			// Transfer high bits from the top of Lo to the bottom of Hi.
			hi = mDAG.GetNode(ISD.SHL, loc, nvt, hi, mDAG.GetShiftAmountConstant((uint64)(nvt.Bits - excessBits), nvt, loc));
			hi = mDAG.GetNode(ISD.OR, loc, nvt, hi, mDAG.GetNode(ISD.SRL, loc, nvt, lo, mDAG.GetShiftAmountConstant((uint64)excessBits, nvt, loc)));
		}
		// Store both the high bits and maybe some of the low bits.
		hi = mDAG.GetTruncStore(ch, loc, hi, ptr, n.PointerInfo, hiVT, n.BaseAlign, mmoFlags, aaInfo);
		// Increment the pointer to the other half.
		ptr = mDAG.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
		// Store the lowest ExcessBits bits in the second half.
		lo = mDAG.GetTruncStore(ch, loc, lo, ptr, n.PointerInfo.WithOffset(incrementSize), EVT.Integer(excessBits), n.BaseAlign, mmoFlags, aaInfo);
		return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
	}

	SDValue ExpandIntOpTRUNCATE(SDNode n)
	{
		SDValue inL = default;
		SDValue inH = default;
		GetExpandedInteger(n[0], ref inL, ref inH);
		// Just truncate the low part of the source.
		return mDAG.GetNode(ISD.TRUNCATE, n, n.GetType(0), inL);
	}

	SDValue ExpandIntOpATOMICSTORE(SDNode n)
	{
		SDLoc loc = n;
		let swap = mDAG.GetAtomic(ISD.ATOMIC_SWAP, loc, ((AtomicSDNode)n).mMemoryVT, n[0], n[2], n[1], ((AtomicSDNode)n).mMMO);
		return swap.GetValue(1);
	}

	SDValue ExpandIntOpVPSTRIDED(SDNode n, int opNo)
	{
		SDValue hi = default;
		// The upper half is dropped out.
		let newOps = scope List<SDValue>(n.Operands);
		GetExpandedInteger(n[opNo], ref newOps[opNo], ref hi);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue ExpandIntOpWRITEREGISTER(SDNode n, int opNo)
	{
		CodeGenError.Fatal("cannot use llvm.write_register with illegal type");
		return n[0];
	}

	SDValue PromoteIntResVECTORSPLICE(SDNode n)
	{
		SDLoc loc = n;
		let v0 = GetPromotedInteger(n[0]);
		let v1 = GetPromotedInteger(n[1]);
		let outVT = v0.Type;
		return mDAG.GetNode(n.mOpcode, loc, outVT, v0, v1, n[2]);
	}

	SDValue PromoteIntResVECTORINTERLEAVEDEINTERLEAVE(SDNode n)
	{
		SDLoc loc = n;
		let factor = n.NumOperands;
		let ops = scope List<SDValue>()..Resize(factor);
		for (int i < factor)
			ops[i] = GetPromotedInteger(n[i]);
		let resVTs = scope List<EVT>()..Resize(factor, ops[0].Type);
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(resVTs), ops);
		for (int i < factor)
			SetPromotedInteger(SDValue(n, i), res.GetValue(i));
		return default;
	}

	SDValue PromoteIntResEXTRACTSUBVECTOR(SDNode n)
	{
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let nOutVTElem = nOutVT.Scalar;
		SDLoc loc = n;
		let baseIdx = n[1];
		// TODO: We may be able to use this for types other than scalable
		// vectors and fix those tests that expect BUILD_VECTOR to be used
		if (outVT.IsScalableVector)
		{
			let inOp0 = n[0];
			let inVT = inOp0.Type;
			// Try and extract from a smaller type so that it eventually falls
			// into the promotion code below.
			if ((GetTypeAction(inVT) == .SplitVector) || (GetTypeAction(inVT) == .Legal))
			{
				let nInVT = inVT.HalfCount;
				let nElts = (uint64)nInVT.Count;
				let idxVal = baseIdx.mNode.AsZExtValue;
				let step1 = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nInVT, inOp0, mDAG.GetConstant(idxVal - (idxVal % nElts), loc, baseIdx.Type));
				let step2 = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT, step1, mDAG.GetConstant(idxVal % nElts, loc, baseIdx.Type));
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, step2);
			}
			// Try and extract from a widened type.
			if (GetTypeAction(inVT) == .WidenVector)
			{
				SDValue[?] ops = .(GetWidenedVector(inOp0), baseIdx);
				let ext = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, outVT, ops);
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, ext);
			}
			// Promote operands and see if this is handled by target lowering,
			// Otherwise, use the BUILD_VECTOR approach below
			if (GetTypeAction(inVT) == .PromoteInteger)
			{
				// Collect the (promoted) operands
				SDValue[?] ops = .(GetPromotedInteger(inOp0), baseIdx);
				let promEltVT = ops[0].Type.Scalar;
				let extVT = nOutVT.ChangeVectorElementType(promEltVT);
				let ext = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, extVT, ops);
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVT, ext);
			}
		}
		if (outVT.IsScalableVector)
			Runtime.FatalError("Unable to promote scalable types using BUILD_VECTOR");
		var inOp0 = n[0];
		if (GetTypeAction(inOp0.Type) == .PromoteInteger)
			inOp0 = GetPromotedInteger(inOp0);
		let inVT = inOp0.Type;
		let inSVT = inVT.Scalar;
		let outNumElems = outVT.Count;
		let ops = scope List<SDValue>();
		ops.Reserve(outNumElems);
		for (int i = 0; i != outNumElems; i++)
		{
			// Extract the element from the original vector.
			let index = mDAG.GetNode(ISD.ADD, loc, baseIdx.Type, baseIdx, mDAG.GetConstant((uint64)i, loc, baseIdx.Type));
			let ext = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, inSVT, n[0], index);
			let op = mDAG.GetAnyExtOrTrunc(ext, loc, nOutVTElem);
			// Insert the converted element to the new vector.
			ops.Add(op);
		}
		return mDAG.GetBuildVector(nOutVT, loc, ops);
	}

	SDValue PromoteIntResINSERTSUBVECTOR(SDNode n)
	{
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		SDLoc loc = n;
		var vec = n[0];
		var subVec = n[1];
		let idx = n[2];
		let subVecVT = subVec.Type;
		let nSubVT = EVT.Vector(nOutVT.Scalar, subVecVT.Count, subVecVT.IsScalableVector);
		vec = GetPromotedInteger(vec);
		subVec = mDAG.GetNode(ISD.ANY_EXTEND, loc, nSubVT, subVec);
		return mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, nOutVT, vec, subVec, idx);
	}

	SDValue PromoteIntResVECTORREVERSE(SDNode n)
	{
		SDLoc loc = n;
		let v0 = GetPromotedInteger(n[0]);
		let outVT = v0.Type;
		return mDAG.GetNode(ISD.VECTOR_REVERSE, loc, outVT, v0);
	}

	SDValue PromoteIntResVECTORSHUFFLE(SDNode n)
	{
		let sv = (ShuffleVectorSDNode)n;
		let type = n.GetType(0);
		SDLoc loc = n;
		let newMask = sv.Mask.Slice(0, type.Count);
		let v0 = GetPromotedInteger(n[0]);
		let v1 = GetPromotedInteger(n[1]);
		let outVT = v0.Type;
		return mDAG.GetVectorShuffle(outVT, loc, v0, v1, newMask);
	}

	SDValue PromoteIntResBUILDVECTOR(SDNode n)
	{
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let numElems = n.NumOperands;
		let nOutVTElem = nOutVT.Scalar;
		let nOutBoolType = mTLI.GetBooleanContents(nOutVT);
		int32 nOutExtOpc = TargetLoweringBase.GetExtendForContent(nOutBoolType);
		SDLoc loc = n;
		let ops = scope List<SDValue>();
		ops.Reserve(numElems);
		for (int i = 0; i != numElems; i++)
		{
			var op = n[i];
			let opVT = op.Type;
			// BUILD_VECTOR integer operand types are allowed to be larger than the
			// result's element type. This may still be true after the promotion. For
			// example, we might be promoting (<v?i1> = BV <i32>, <i32>, ...) to
			// (v?i16 = BV <i32>, <i32>, ...), and we can't any_extend <i32> to <i16>.
			if (opVT.BitsLT(nOutVTElem))
			{
				int32 extOpc = ISD.ANY_EXTEND;
				// Attempt to extend constant bool vectors to match target's BooleanContent.
				// While not necessary, this improves chances of the constant correctly
				// folding with compare results (e.g. for NOT patterns).
				if ((opVT == MVT.i1) && (op.Opcode == ISD.Constant))
					extOpc = nOutExtOpc;
				op = mDAG.GetNode(extOpc, loc, nOutVTElem, op);
			}
			ops.Add(op);
		}
		return mDAG.GetBuildVector(nOutVT, loc, ops);
	}

	SDValue PromoteIntResScalarOp(SDNode n)
	{
		SDLoc loc = n;
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let nOutElemVT = nOutVT.Scalar;
		let op = mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutElemVT, n[0]);
		return mDAG.GetNode(n.mOpcode, loc, nOutVT, op);
	}

	SDValue PromoteIntResSTEPVECTOR(SDNode n)
	{
		SDLoc loc = n;
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let stepVal = n.GetConstantOperandAPInt(0);
		return mDAG.GetStepVector(loc, nOutVT, stepVal.SExt(nOutVT.ScalarBits));
	}

	SDValue PromoteIntResCONCATVECTORS(SDNode n)
	{
		SDLoc loc = n;
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let numOperands = n.NumOperands;
		let numOutElem = nOutVT.Count;
		let outElemTy = nOutVT.Scalar;
		if (outVT.IsScalableVector)
		{
			// Find the largest promoted element type for each of the operands.
			var maxElementVT = n[0].Type.Scalar;
			for (int i = 1; i < numOperands; i++)
			{
				if (maxElementVT.ScalarBits < n[i].Type.ScalarBits)
					maxElementVT = n[i].Type.Scalar;
			}
			// Then promote all vectors to the largest element type.
			let ops = scope List<SDValue>();
			for (int i = 0; i < numOperands; i++)
			{
				var op = n[i];
				let opVT = op.Type;
				if (GetTypeAction(opVT) == .PromoteInteger)
					op = GetPromotedInteger(op);
				else
				{
				}
				if (opVT.Scalar.ScalarBits < maxElementVT.ScalarBits)
					op = mDAG.GetAnyExtOrTrunc(op, loc, opVT.ChangeVectorElementType(maxElementVT));
				ops.Add(op);
			}
			// Do the CONCAT on the promoted type and finally truncate to (the promoted)
			// NOutVT.
			return mDAG.GetAnyExtOrTrunc(mDAG.GetNode(ISD.CONCAT_VECTORS, loc, outVT.ChangeVectorElementType(maxElementVT), ops), loc, nOutVT);
		}
		let numElem = n[0].Type.Count;
		// Take the elements from the first vector.
		let ops = scope List<SDValue>()..Resize(numOutElem);
		for (int i = 0; i < numOperands; i++)
		{
			var op = n[i];
			if (GetTypeAction(op.Type) == .PromoteInteger)
				op = GetPromotedInteger(op);
			let sclrTy = op.Type.Scalar;
			for (int j = 0; j < numElem; j++)
			{
				let ext = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, sclrTy, op, mDAG.GetVectorIdxConstant((uint64)j, loc));
				ops[(i * numElem) + j] = mDAG.GetAnyExtOrTrunc(ext, loc, outElemTy);
			}
		}
		return mDAG.GetBuildVector(nOutVT, loc, ops);
	}

	SDValue PromoteIntResEXTENDVECTORINREG(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		// For operands whose TypeAction is to promote, extend the promoted node
		// appropriately (ZERO_EXTEND or SIGN_EXTEND) from the original pre-promotion
		// type, and then construct a new *_EXTEND_VECTOR_INREG node to the promote-to
		// type..
		if (GetTypeAction(n[0].Type) == .PromoteInteger)
		{
			SDValue promoted = default;
			switch (n.mOpcode)
			{
			case ISD.SIGN_EXTEND_VECTOR_INREG:
				promoted = SExtPromotedInteger(n[0]);
			case ISD.ZERO_EXTEND_VECTOR_INREG:
				promoted = ZExtPromotedInteger(n[0]);
			case ISD.ANY_EXTEND_VECTOR_INREG:
				promoted = GetPromotedInteger(n[0]);
			default:
				Runtime.FatalError("Node has unexpected Opcode");
			}
			int newSize = nvt.Bits;
			if (promoted.Type.Bits > newSize)
			{
				let extractVT = EVT.Vector(promoted.Type.Scalar, newSize / promoted.ScalarBits, nvt.IsScalableVector);
				promoted = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, extractVT, promoted, mDAG.GetVectorIdxConstant(0, loc));
			}
			return mDAG.GetNode(n.mOpcode, loc, nvt, promoted);
		}
		// Directly extend to the appropriate transform-to type.
		return mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
	}

	SDValue PromoteIntResVECTORFINDLASTACTIVE(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(ISD.VECTOR_FIND_LAST_ACTIVE, n, nvt, n.Operands);
	}

	SDValue PromoteIntResGETACTIVELANEMASK(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, n, nvt, n.Operands);
	}

	SDValue PromoteIntResPARTIALREDUCEMLA(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let extAcc = GetPromotedInteger(n[0]);
		return mDAG.GetNode(n.mOpcode, loc, nvt, extAcc, n[1], n[2]);
	}

	SDValue PromoteIntResINSERTVECTORELT(SDNode n)
	{
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		let nOutVTElem = nOutVT.Scalar;
		SDLoc loc = n;
		let v0 = GetPromotedInteger(n[0]);
		let convElem = mDAG.GetNode(ISD.ANY_EXTEND, loc, nOutVTElem, n[1]);
		return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, loc, nOutVT, v0, convElem, n[2]);
	}

	SDValue PromoteIntResVECREDUCE(SDNode n)
	{
		// The VECREDUCE result size may be larger than the element size, so
		// we can simply change the result type.
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(n.mOpcode, loc, nvt, n.Operands);
	}

	SDValue PromoteIntResVPREDUCE(SDNode n)
	{
		// The VP_REDUCE result size may be larger than the element size, so we can
		// simply change the result type. However the start value and result must be
		// the same.
		SDLoc loc = n;
		let start = PromoteIntOpVectorReduction(n, n[0]);
		return mDAG.GetNode(n.mOpcode, loc, start.Type, start, n[1], n[2], n[3]);
	}

	SDValue PromoteIntResPATCHPOINT(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let vtList = mDAG.GetVTList(nvt, MVT.Other, MVT.Glue);
		let ops = scope List<SDValue>(n.Operands);
		let res = mDAG.GetNode(ISD.PATCHPOINT, loc, vtList, ops);
		// Replace chain and glue uses with the new patchpoint.
		SDValue[?] from = .(SDValue(n, 1), SDValue(n, 2));
		SDValue[?] to = .(res.GetValue(1), res.GetValue(2));
		mDAG.ReplaceAllUsesOfValuesWith(from, to);
		return res.GetValue(0);
	}

	SDValue PromoteIntResREADREGISTER(SDNode n)
	{
		CodeGenError.Fatal("cannot use llvm.read_register with illegal type");
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		ReplaceValueWith(SDValue(n, 1), n[0]);
		return mDAG.GetPoison(nvt);
	}

	SDValue PromoteIntOpEXTRACTVECTORELT(SDNode n)
	{
		SDLoc loc = n;
		let v0 = GetPromotedInteger(n[0]);
		let v1 = mDAG.GetZExtOrTrunc(n[1], loc, mTLI.GetVectorIdxTy(mDAG.mDataLayout));
		let ext = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, v0.mNode.GetType(0).Scalar, v0, v1);
		// EXTRACT_VECTOR_ELT can return types which are wider than the incoming
		// element types. If this is the case then we need to expand the outgoing
		// value and not truncate it.
		return mDAG.GetAnyExtOrTrunc(ext, loc, n.GetType(0));
	}

	SDValue PromoteIntOpINSERTSUBVECTOR(SDNode n)
	{
		SDLoc loc = n;
		// The result type is equal to the first input operand's type, so the
		// type that needs promoting must be the second source vector.
		var v0 = n[0];
		let v1 = GetPromotedInteger(n[1]);
		let idx = n[2];
		let promVT = EVT.Vector(v1.Type.Scalar, v0.Type.Count, v0.Type.IsScalableVector);
		v0 = mDAG.GetAnyExtOrTrunc(v0, loc, promVT);
		let ext = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, promVT, v0, v1, idx);
		return mDAG.GetAnyExtOrTrunc(ext, loc, n.GetType(0));
	}

	/// FIXME: We wouldn't need this if clang could promote short integers
	/// that are arguments to FAKE_USE.
	SDValue PromoteIntOpFAKEUSE(SDNode n)
	{
		SDLoc loc = n;
		let v0 = n[0];
		let v1 = n[1];
		let inVT1 = v1.Type;
		let vPromoted = mDAG.GetNode(ISD.ANY_EXTEND, loc, mTLI.GetTypeToTransformTo(inVT1), v1);
		return mDAG.GetNode(n.mOpcode, loc, n.GetType(0), v0, vPromoted);
	}

	SDValue PromoteIntOpEXTRACTSUBVECTOR(SDNode n)
	{
		SDLoc loc = n;
		let v0 = GetPromotedInteger(n[0]);
		let inVT = v0.Type.Simple;
		let outVT = MVT.Vector(inVT.Scalar, n.GetType(0).Count);
		let ext = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, outVT, v0, n[1]);
		return mDAG.GetNode(ISD.TRUNCATE, loc, n.GetType(0), ext);
	}

	SDValue PromoteIntOpCONCATVECTORS(SDNode n)
	{
		SDLoc loc = n;
		let resVT = n.GetType(0);
		let numElems = n.NumOperands;
		if (resVT.IsScalableVector)
		{
			var resVec = mDAG.GetUndef(resVT);
			for (int opIdx = 0; opIdx < numElems; opIdx++)
			{
				let op = n[opIdx];
				let opNumElts = op.Type.Count;
				resVec = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, resVT, resVec, op, mDAG.GetIntPtrConstant((uint64)(opIdx * opNumElts), loc));
			}
			return resVec;
		}
		let retSclrTy = n.GetType(0).Scalar;
		let newOps = scope List<SDValue>();
		newOps.Reserve(numElems);
		// For each incoming vector
		for (int vecIdx = 0; vecIdx != numElems; vecIdx++)
		{
			let incoming = GetPromotedInteger(n[vecIdx]);
			let sclrTy = incoming.mNode.GetType(0).Scalar;
			let numElem = incoming.mNode.GetType(0).Count;
			for (int i = 0; i < numElem; i++)
			{
				// Extract element from incoming vector
				let ex = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, sclrTy, incoming, mDAG.GetVectorIdxConstant((uint64)i, loc));
				let tr = mDAG.GetNode(ISD.TRUNCATE, loc, retSclrTy, ex);
				newOps.Add(tr);
			}
		}
		return mDAG.GetBuildVector(n.GetType(0), loc, newOps);
	}

	SDValue ExpandIntOpSTACKMAP(SDNode n, int opNo)
	{
		var op = n[opNo];
		// FIXME: Non-constant operands are not yet handled:
		//  - https://github.com/llvm/llvm-project/issues/26431
		//  - https://github.com/llvm/llvm-project/issues/55957
		let cn = op.mNode as ConstantSDNode;
		if (cn == null)
			return default;
		// Copy operands before the one being expanded.
		let newOps = scope List<SDValue>();
		for (int i < opNo)
			newOps.Add(n[i]);
		let ty = op.Type;
		SDLoc loc = n;
		if (cn.mValue.mValue.ActiveBits < 64)
		{
			newOps.Add(mDAG.GetTargetConstant(SelectionDAGISel.cStackMapConstantOp, loc, MVT.i64));
			newOps.Add(mDAG.GetTargetConstant(cn.ZExtValue, loc, ty));
		}
		else
		{
			// FIXME: https://github.com/llvm/llvm-project/issues/55609
			return default;
		}
		// Copy remaining operands.
		for (int i = opNo + 1; i < n.NumOperands; i++)
			newOps.Add(n[i]);
		let newNode = mDAG.GetNode(n.mOpcode, loc, n.mTypes, newOps);
		for (int resNum < n.NumValues)
			ReplaceValueWith(SDValue(n, resNum), newNode.GetValue(resNum));
		return default;
		// Signal that we have replaced the node already.
	}

	SDValue ExpandIntOpPATCHPOINT(SDNode n, int opNo)
	{
		var op = n[opNo];
		// FIXME: Non-constant operands are not yet handled:
		//  - https://github.com/llvm/llvm-project/issues/26431
		//  - https://github.com/llvm/llvm-project/issues/55957
		let cn = op.mNode as ConstantSDNode;
		if (cn == null)
			return default;
		// Copy operands before the one being expanded.
		let newOps = scope List<SDValue>();
		for (int i < opNo)
			newOps.Add(n[i]);
		let ty = op.Type;
		SDLoc loc = n;
		if (cn.mValue.mValue.ActiveBits < 64)
		{
			newOps.Add(mDAG.GetTargetConstant(SelectionDAGISel.cStackMapConstantOp, loc, MVT.i64));
			newOps.Add(mDAG.GetTargetConstant(cn.ZExtValue, loc, ty));
		}
		else
		{
			// FIXME: https://github.com/llvm/llvm-project/issues/55609
			return default;
		}
		// Copy remaining operands.
		for (int i = opNo + 1; i < n.NumOperands; i++)
			newOps.Add(n[i]);
		let newNode = mDAG.GetNode(n.mOpcode, loc, n.mTypes, newOps);
		for (int resNum < n.NumValues)
			ReplaceValueWith(SDValue(n, resNum), newNode.GetValue(resNum));
		return default;
		// Signal that we have replaced the node already.
	}
}
