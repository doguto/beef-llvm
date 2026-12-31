// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (LowerOperation)
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	public override SDValue LowerOperation(SDValue op, SelectionDAG dag)
	{
		switch (op.Opcode)
		{
		case ISD.ATOMIC_FENCE: return LowerATOMICFENCE(op, mSubtarget, dag);
		case ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS: return LowerCMPSWAP(op, mSubtarget, dag);
		case ISD.CTPOP: return LowerCTPOP(op, mSubtarget, dag);
		case ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_AND: return LowerAtomicArith(op, dag, mSubtarget);
		case ISD.ATOMIC_STORE: return LowerATOMICSTORE(op, dag, mSubtarget);
		case ISD.BITREVERSE: return LowerBITREVERSE(op, mSubtarget, dag);
		case ISD.PARITY: return LowerPARITY(op, mSubtarget, dag);
		case ISD.BUILD_VECTOR: return LowerBUILDVECTOR(op, dag);
		case ISD.CONCAT_VECTORS: return LowerCONCATVECTORS(op, mSubtarget, dag);
		case ISD.VECTOR_SHUFFLE: return LowerVECTORSHUFFLE(op, mSubtarget, dag);
		case ISD.VECTOR_COMPRESS: return LowerVECTORCOMPRESS(op, mSubtarget, dag);
		case ISD.VSELECT: return LowerVSELECT(op, dag);
		case ISD.EXTRACT_VECTOR_ELT: return LowerEXTRACTVECTORELT(op, dag);
		case ISD.INSERT_VECTOR_ELT: return LowerINSERTVECTORELT(op, dag);
		case ISD.INSERT_SUBVECTOR: return LowerINSERTSUBVECTOR(op, mSubtarget, dag);
		case ISD.EXTRACT_SUBVECTOR: return LowerEXTRACTSUBVECTOR(op, mSubtarget, dag);
		case ISD.SCALAR_TO_VECTOR: return LowerSCALARTOVECTOR(op, mSubtarget, dag);
		case ISD.ConstantPool: return LowerConstantPool(op, dag);
		case ISD.GlobalAddress: return LowerGlobalAddress(op, dag);
		case ISD.GlobalTLSAddress: return LowerGlobalTLSAddress(op, dag);
		case ISD.ExternalSymbol: return LowerExternalSymbol(op, dag);
		case ISD.BlockAddress: return LowerBlockAddress(op, dag);
		case ISD.SHL_PARTS, ISD.SRA_PARTS, ISD.SRL_PARTS: return LowerShiftParts(op, dag);
		case ISD.FSHL, ISD.FSHR: return LowerFunnelShift(op, mSubtarget, dag);
		case ISD.FCANONICALIZE: return LowerFCanonicalize(op, dag);
		case ISD.STRICT_SINT_TO_FP, ISD.SINT_TO_FP: return LowerSINTTOFP(op, dag);
		case ISD.STRICT_UINT_TO_FP, ISD.UINT_TO_FP: return LowerUINTTOFP(op, dag);
		case ISD.TRUNCATE: return LowerTRUNCATE(op, dag);
		case ISD.ZERO_EXTEND: return LowerZEROEXTEND(op, mSubtarget, dag);
		case ISD.SIGN_EXTEND: return LowerSIGNEXTEND(op, mSubtarget, dag);
		case ISD.ANY_EXTEND: return LowerANYEXTEND(op, mSubtarget, dag);
		case ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG: return LowerEXTENDVECTORINREG(op, mSubtarget, dag);
		case ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT: return LowerFPTOINT(op, dag);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT: return LowerFPTOINTSAT(op, dag);
		case ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND: return LowerFPEXTEND(op, dag);
		case ISD.FP_ROUND, ISD.STRICT_FP_ROUND: return LowerFPROUND(op, dag);
		case ISD.FP16_TO_FP, ISD.STRICT_FP16_TO_FP: return LowerFP16TOFP(op, dag);
		case ISD.FP_TO_FP16, ISD.STRICT_FP_TO_FP16: return LowerFPTOFP16(op, dag);
		case ISD.FP_TO_BF16: return LowerFPTOBF16(op, dag);
		case ISD.LOAD: return LowerLoad(op, mSubtarget, dag);
		case ISD.STORE: return LowerStore(op, mSubtarget, dag);
		case ISD.FADD, ISD.FSUB: return LowerFaddFsub(op, dag);
		case ISD.FROUND: return LowerFROUND(op, dag);
		case ISD.FABS, ISD.FNEG: return LowerFABSorFNEG(op, dag);
		case ISD.FCOPYSIGN: return LowerFCOPYSIGN(op, dag);
		case ISD.FGETSIGN: return LowerFGETSIGN(op, dag);
		case ISD.LRINT, ISD.LLRINT: return LowerLRINTLLRINT(op, dag);
		case ISD.SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS: return LowerSETCC(op, dag);
		case ISD.SETCCCARRY: return LowerSETCCCARRY(op, dag);
		case ISD.SELECT: return LowerSELECT(op, dag);
		case ISD.BRCOND: return LowerBRCOND(op, dag);
		case ISD.JumpTable: return LowerJumpTable(op, dag);
		case ISD.VASTART: return LowerVASTART(op, dag);
		case ISD.VAARG: return LowerVAARG(op, dag);
		case ISD.VACOPY: return LowerVACOPY(op, mSubtarget, dag);
		case ISD.INTRINSIC_WO_CHAIN: return LowerINTRINSICWOCHAIN(op, dag);
		case ISD.INTRINSIC_VOID, ISD.INTRINSIC_W_CHAIN: return LowerINTRINSICWCHAIN(op, mSubtarget, dag);
		case ISD.RETURNADDR: return LowerRETURNADDR(op, dag);
		case ISD.ADDROFRETURNADDR: return LowerADDROFRETURNADDR(op, dag);
		case ISD.FRAMEADDR: return LowerFRAMEADDR(op, dag);
		case ISD.FRAME_TO_ARGS_OFFSET: return LowerFRAMETOARGSOFFSET(op, dag);
		case ISD.DYNAMIC_STACKALLOC: return LowerDYNAMICSTACKALLOC(op, dag);
		case ISD.EH_RETURN: return LowerEHRETURN(op, dag);
		case ISD.EH_SJLJ_SETJMP: return LowerEHSJLJSETJMP(op, dag);
		case ISD.EH_SJLJ_LONGJMP: return LowerEHSJLJLONGJMP(op, dag);
		case ISD.EH_SJLJ_SETUP_DISPATCH: return LowerEHSJLJSETUPDISPATCH(op, dag);
		case ISD.INIT_TRAMPOLINE: return LowerINITTRAMPOLINE(op, dag);
		case ISD.ADJUST_TRAMPOLINE: return LowerADJUSTTRAMPOLINE(op, dag);
		case ISD.GET_ROUNDING: return LowerGETROUNDING(op, dag);
		case ISD.SET_ROUNDING: return LowerSETROUNDING(op, dag);
		case ISD.GET_FPENV_MEM: return LowerGETFPENVMEM(op, dag);
		case ISD.SET_FPENV_MEM: return LowerSETFPENVMEM(op, dag);
		case ISD.RESET_FPENV: return LowerRESETFPENV(op, dag);
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF: return LowerCTLZ(op, mSubtarget, dag);
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF: return LowerCTTZ(op, mSubtarget, dag);
		case ISD.MUL: return LowerMUL(op, mSubtarget, dag);
		case ISD.MULHS, ISD.MULHU: return LowerMULH(op, mSubtarget, dag);
		case ISD.ROTL, ISD.ROTR: return LowerRotate(op, mSubtarget, dag);
		case ISD.SRA, ISD.SRL, ISD.SHL: return LowerShift(op, mSubtarget, dag);
		case ISD.SADDO, ISD.UADDO, ISD.SSUBO, ISD.USUBO: return LowerXALUO(op, dag);
		case ISD.SMULO, ISD.UMULO: return LowerMULO(op, mSubtarget, dag);
		case ISD.READCYCLECOUNTER: return LowerREADCYCLECOUNTER(op, mSubtarget, dag);
		case ISD.BITCAST: return LowerBITCAST(op, mSubtarget, dag);
		case ISD.SADDO_CARRY, ISD.SSUBO_CARRY, ISD.UADDO_CARRY, ISD.USUBO_CARRY: return LowerADDSUBOCARRY(op, dag);
		case ISD.ADD, ISD.SUB: return LowerAddSub(op, dag, mSubtarget);
		case ISD.UADDSAT, ISD.SADDSAT, ISD.USUBSAT, ISD.SSUBSAT: return LowerADDSATSUBSAT(op, dag, mSubtarget);
		case ISD.SMAX, ISD.SMIN, ISD.UMAX, ISD.UMIN: return LowerMINMAX(op, mSubtarget, dag);
		case ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM: return LowerFMINIMUMFMAXIMUM(op, mSubtarget, dag);
		case ISD.ABS: return LowerABS(op, mSubtarget, dag);
		case ISD.ABDS, ISD.ABDU: return LowerABD(op, mSubtarget, dag);
		case ISD.AVGCEILU: return LowerAVG(op, mSubtarget, dag);
		case ISD.MLOAD: return LowerMLOAD(op, mSubtarget, dag);
		case ISD.MSTORE: return LowerMSTORE(op, mSubtarget, dag);
		case ISD.MGATHER: return LowerMGATHER(op, mSubtarget, dag);
		case ISD.MSCATTER: return LowerMSCATTER(op, mSubtarget, dag);
		case ISD.GC_TRANSITION_START, ISD.GC_TRANSITION_END: return LowerGCTRANSITION(op, dag);
		case ISD.ADDRSPACECAST: return LowerADDRSPACECAST(op, dag);
		case X86ISD.CVTPS2PH: return LowerCVTPS2PH(op, dag);
		case ISD.PREFETCH: return LowerPREFETCH(op, mSubtarget, dag);
		case ISD.FLDEXP: return LowerFLDEXP(op, mSubtarget, dag);
		default:
		}
		let text = scope String();
		scope SelectionDAGDumper(dag, text).Node(op.mNode);
		CodeGenError.Fatal(scope $"custom lowering of '{text}'");
	}
}
