// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (integer arithmetic, minimums and maximums)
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
	static SDValue LowerAddSub(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		if ((type == MVT.i16) || (type == MVT.i32))
			return LowerAddSubToHorizontalOp(op, loc, dag, subtarget);
		if ((type == MVT.v32i16) || (type == MVT.v64i8))
			return SplitVectorIntBinary(op, dag, loc);
		return SplitVectorIntBinary(op, dag, loc);
	}

	static SDValue LowerADDSATSUBSAT(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		let x = op[0];
		let y = op[1];
		int32 opcode = op.Opcode;
		SDLoc loc = op;
		if ((type == MVT.v32i16) || (type == MVT.v64i8) || (type.Is256BitVector && !subtarget.HasInt256))
			return SplitVectorIntBinary(op, dag, loc);
		// Avoid the generic expansion with min/max if we don't have pminu*/pmaxu*.
		let tli = dag.mTLI;
		let setCCResultType = tli.GetSetCCResultType(dag.mDataLayout, type);
		int bitWidth = type.ScalarBits;
		if (opcode == ISD.USUBSAT)
		{
			if (!tli.IsOperationLegal(ISD.UMAX, type) || UseVPTERNLOG(subtarget, type))
			{
				// Handle a special-case with a bit-hack instead of cmp+select:
				// usubsat X, SMIN --> (X ^ SMIN) & (X s>> BW-1)
				// If the target can use VPTERNLOG, DAGToDAG will match this as
				// "vpsra + vpternlog" which is better than "vpmax + vpsub" with a
				// "broadcast" constant load.
				let c = SDPattern.IsConstOrConstSplat(y, true);
				if ((c != null) && c.APIntValue.IsSignedMin)
				{
					let signMask = dag.GetConstant(c.APIntValue, loc, type);
					let shiftAmt = dag.GetConstant((uint64)(bitWidth - 1), loc, type);
					let xor = dag.GetNode(ISD.XOR, loc, type, x, signMask);
					let sra = dag.GetNode(ISD.SRA, loc, type, x, shiftAmt);
					return dag.GetNode(ISD.AND, loc, type, xor, sra);
				}
			}
			if (!tli.IsOperationLegal(ISD.UMAX, type))
			{
				// usubsat X, Y --> (X >u Y) ? X - Y : 0
				let sub = dag.GetNode(ISD.SUB, loc, type, x, y);
				let cmp = dag.GetSetCC(loc, setCCResultType, x, y, CondCode.SETUGT);
				// TODO: Move this to DAGCombiner?
				if ((setCCResultType == type) && (dag.ComputeNumSignBits(cmp) == type.ScalarBits))
					return dag.GetNode(ISD.AND, loc, type, cmp, sub);
				return dag.GetSelect(loc, type, cmp, sub, dag.GetConstant(0, loc, type));
			}
		}
		if (((opcode == ISD.SADDSAT) || (opcode == ISD.SSUBSAT)) && (!type.IsVector || (type == MVT.v2i64)))
		{
			let minVal = APInt.SignedMin(bitWidth);
			let maxVal = APInt.SignedMax(bitWidth);
			let zero = dag.GetConstant(0, loc, type);
			var result = dag.GetNode((opcode == ISD.SADDSAT) ? ISD.SADDO : ISD.SSUBO, loc, dag.GetVTList(type, setCCResultType), x, y);
			let sumDiff = result.GetValue(0);
			let overflow = result.GetValue(1);
			let satMin = dag.GetConstant(minVal, loc, type);
			let satMax = dag.GetConstant(maxVal, loc, type);
			let sumNeg = dag.GetSetCC(loc, setCCResultType, sumDiff, zero, CondCode.SETLT);
			result = dag.GetSelect(loc, type, sumNeg, satMax, satMin);
			return dag.GetSelect(loc, type, overflow, result, sumDiff);
		}
		// Use default expansion.
		return default;
	}

	static SDValue LowerABS(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		if ((type == MVT.i16) || (type == MVT.i32) || (type == MVT.i64))
		{
			// Since X86 does not have CMOV for 8-bit integer, we don't convert
			// 8-bit integer abs to NEG and CMOV.
			let n0 = op[0];
			let neg = dag.GetNode(X86ISD.SUB, loc, dag.GetVTList(type, MVT.i32), dag.GetConstant(0, loc, type), n0);
			SDValue[?] ops = .(n0, neg, dag.GetTargetConstant((uint64)X86.COND_NS, loc, MVT.i8), SDValue(neg.mNode, 1));
			return dag.GetNode(X86ISD.CMOV, loc, type, ops);
		}
		// ABS(vXi64 X) --> VPBLENDVPD(X, 0-X, X).
		if (((type == MVT.v2i64) || (type == MVT.v4i64)) && subtarget.HasSSE41)
		{
			let src = op[0];
			let neg = dag.GetNegative(src, loc, type);
			return dag.GetNode(X86ISD.BLENDV, loc, type, src, neg, src);
		}
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntUnary(op, dag, loc);
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !subtarget.HasBWI)
			return SplitVectorIntUnary(op, dag, loc);
		// Default to expand.
		return default;
	}

	static SDValue LowerAVG(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		// For AVX1 cases, split to use legal ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntBinary(op, dag, loc);
		if ((type == MVT.v32i16) || (type == MVT.v64i8))
			return SplitVectorIntBinary(op, dag, loc);
		// Default to expand.
		return default;
	}

	static SDValue LowerMINMAX(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		int sizeInBits = type.Bits;
		int eltSizeInBits = type.ScalarBits;
		let isMax = (op.Opcode == ISD.SMAX) || (op.Opcode == ISD.UMAX);
		let isSigned = (op.Opcode == ISD.SMAX) || (op.Opcode == ISD.SMIN);
		SDLoc loc = op;
		// For AVX1 cases, split to use legal ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntBinary(op, dag, loc);
		if ((type == MVT.v32i16) || (type == MVT.v64i8))
			return SplitVectorIntBinary(op, dag, loc);
		// See if the vector elements have sufficient leading bits to allow a
		// smaller minmax opcode to be used.
		if (type.IsVector && (eltSizeInBits > 8))
		{
			let n0 = op[0];
			let n1 = op[1];
			var cls = dag.ComputeNumSignBits(n0);
			if (cls != 1)
				cls = Math.Min(cls, dag.ComputeNumSignBits(n1));
			var clz = dag.ComputeKnownBits(n0).CountMinLeadingZeros;
			if (clz != 0)
				clz = Math.Min(clz, dag.ComputeKnownBits(n1).CountMinLeadingZeros);
			for (int bits = 8; bits < eltSizeInBits; bits <<= 1)
			{
				int? opcode = null;
				if (clz >= (eltSizeInBits - bits))
					opcode = isMax ? ISD.UMAX : ISD.UMIN;
				else if ((isSigned ? cls : clz) > (eltSizeInBits - bits))
					opcode = isMax ? ISD.SMAX : ISD.SMIN;
				if (opcode.HasValue)
				{
					let reducedSVT = MVT.Integer(bits);
					let reducedVT = MVT.Vector(reducedSVT, sizeInBits / bits);
					return dag.GetBitcast(type, dag.GetNode((int32)opcode.Value, loc, reducedVT, dag.GetBitcast(reducedVT, n0), dag.GetBitcast(reducedVT, n1)));
				}
			}
		}
		// Default to expand.
		return default;
	}

	static SDValue LowerFMINIMUMFMAXIMUM(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let tli = dag.mTLI;
		let type = op.Type;
		var x = op[0];
		var y = op[1];
		SDLoc loc = op;
		let isMaxOp = (op.Opcode == ISD.FMAXIMUM) || (op.Opcode == ISD.FMAXIMUMNUM);
		let isNum = (op.Opcode == ISD.FMINIMUMNUM) || (op.Opcode == ISD.FMAXIMUMNUM);
		if (subtarget.HasAVX10_2 && tli.IsTypeLegal(type))
		{
			int32 opc = 0;
			if (type.IsVector)
				opc = X86ISD.VMINMAX;
			else if ((type == MVT.f16) || (type == MVT.f32) || (type == MVT.f64))
				opc = X86ISD.VMINMAXS;
			if (opc != 0)
			{
				let imm = dag.GetTargetConstant((uint64)((isMaxOp ? 1 : 0) + (isNum ? 16 : 0)), loc, MVT.i32);
				return dag.GetNode(opc, loc, type, x, y, imm, op.mNode.mFlags);
			}
		}
		let sizeInBits = (uint64)type.ScalarBits;
		var preferredZero = APInt.Zero((int)sizeInBits);
		var oppositeZero = preferredZero;
		let ivt = type.ChangeTypeToInteger();
		int32 minMaxOp = 0;
		if (isMaxOp)
		{
			minMaxOp = X86ISD.FMAX;
			oppositeZero.SetSignBit();
		}
		else
		{
			preferredZero.SetSignBit();
			minMaxOp = X86ISD.FMIN;
		}
		let setCCType = tli.GetSetCCResultType(dag.mDataLayout, type);
		// The tables below show the expected result of Max in cases of NaN and
		// signed zeros.
		//                 Y                       Y
		//             Num   xNaN              +0     -0
		//     Num  |  Max |   Y  |     +0  |  +0  |  +0  |
		// X        ---------------  X      ---------------
		//    xNaN  |   X  |  X/Y |     -0  |  +0  |  -0  |
		// It is achieved by means of FMAX/FMIN with preliminary checks and operand
		// reordering.
		// We check if any of operands is NaN and return NaN. Then we check if any of
		// operands is zero or negative zero (for fmaximum and fminimum respectively)
		// to ensure the correct zero is returned.
		bool MatchesZero(SDValue op, APInt zero)
		{
			var op;
			op = SDPattern.PeekThroughBitcasts(op);
			if (let cstOp = op.mNode as ConstantFPSDNode)
				return cstOp.APFValue.mBits == zero;
			if (let cstOp = op.mNode as ConstantSDNode)
				return cstOp.APIntValue == zero;
			if ((op.mNode.mOpcode == ISD.BUILD_VECTOR) || (op.mNode.mOpcode == ISD.SPLAT_VECTOR))
			{
				for (let opVal in op.mNode.Operands)
				{
					if (opVal.IsUndef)
						continue;
					let cstOp = opVal.mNode as ConstantFPSDNode;
					if (cstOp == null)
						return false;
					if (!cstOp.APFValue.IsZero)
						continue;
					if (cstOp.APFValue.mBits != zero)
						return false;
				}
				return true;
			}
			return false;
		}
		let isXNeverNaN = dag.IsKnownNeverNaN(x);
		let isYNeverNaN = dag.IsKnownNeverNaN(y);
		let ignoreSignedZero = (dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) || op.mNode.mFlags.Has(.NoSignedZeros) || dag.IsKnownNeverZeroFloat(x) ||
			dag.IsKnownNeverZeroFloat(y);
		SDValue newX = default;
		SDValue newY = default;
		if (ignoreSignedZero || MatchesZero(y, preferredZero) || MatchesZero(x, oppositeZero))
		{
			// Operands are already in right order or order does not matter.
			newX = x;
			newY = y;
		}
		else if (MatchesZero(x, preferredZero) || MatchesZero(y, oppositeZero))
		{
			newX = y;
			newY = x;
		}
		else if (!type.IsVector && ((type == MVT.f16) || subtarget.HasDQI) && (op.mNode.mFlags.Has(.NoNaNs) || isXNeverNaN || isYNeverNaN))
		{
			if (isXNeverNaN)
				Swap!(ref x, ref y);
			// VFPCLASSS consumes a vector type. So provide a minimal one corresponded
			// xmm register.
			let vectorType = MVT.Vector(type.Simple, (int)(128 / sizeInBits));
			let vx = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vectorType, x);
			// Bits of classes:
			// Bits  Imm8[0] Imm8[1] Imm8[2] Imm8[3] Imm8[4]  Imm8[5]  Imm8[6] Imm8[7]
			// Class    QNAN PosZero NegZero  PosINF  NegINF Denormal Negative    SNAN
			let imm = dag.GetTargetConstant((minMaxOp == X86ISD.FMAX) ? 0b11 : 0b101, loc, MVT.i32);
			let isNanZero = dag.GetNode(X86ISD.VFPCLASSS, loc, MVT.v1i1, vx, imm);
			let ins = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v8i1, dag.GetConstant(0, loc, MVT.v8i1), isNanZero, dag.GetVectorIdxConstant(0, loc));
			let needSwap = dag.GetBitcast(MVT.i8, ins);
			newX = dag.GetSelect(loc, type, needSwap, y, x);
			newY = dag.GetSelect(loc, type, needSwap, x, y);
			return dag.GetNode(minMaxOp, loc, type, newX, newY, op.mNode.mFlags);
		}
		else
		{
			SDValue isXSigned = default;
			if (subtarget.Is64Bit || (type != MVT.f64))
			{
				let xInt = dag.GetNode(ISD.BITCAST, loc, ivt, x);
				let zeroCst = dag.GetConstant(0, loc, ivt);
				isXSigned = dag.GetSetCC(loc, setCCType, xInt, zeroCst, CondCode.SETLT);
			}
			else
			{
				let ins = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v2f64, dag.GetConstantFP(0, loc, MVT.v2f64), x, dag.GetVectorIdxConstant(0, loc));
				let vx = dag.GetNode(ISD.BITCAST, loc, MVT.v4f32, ins);
				var hi = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f32, vx, dag.GetVectorIdxConstant(1, loc));
				hi = dag.GetBitcast(MVT.i32, hi);
				let zeroCst = dag.GetConstant(0, loc, MVT.i32);
				let setCCType = tli.GetSetCCResultType(dag.mDataLayout, MVT.i32);
				isXSigned = dag.GetSetCC(loc, setCCType, hi, zeroCst, CondCode.SETLT);
			}
			if (minMaxOp == X86ISD.FMAX)
			{
				newX = dag.GetSelect(loc, type, isXSigned, x, y);
				newY = dag.GetSelect(loc, type, isXSigned, y, x);
			}
			else
			{
				newX = dag.GetSelect(loc, type, isXSigned, y, x);
				newY = dag.GetSelect(loc, type, isXSigned, x, y);
			}
		}
		let ignoreNaN = (dag.mTLI.mTM.mOptions.mNoNaNsFPMath) || op.mNode.mFlags.Has(.NoNaNs) || (isXNeverNaN && isYNeverNaN);
		// If we did no ordering operands for signed zero handling and we need
		// to process NaN and we know that one of the operands is not NaN then:
		//  - For minimum/maximum, put it in the first operand,
		//  - For minimumnum/maximumnum, put it in the second operand,
		// and we will not need to post handle NaN after max/min.
		if (ignoreSignedZero && !ignoreNaN && dag.IsKnownNeverNaN(isNum ? newX : newY))
			Swap!(ref newX, ref newY);
		let minMax = dag.GetNode(minMaxOp, loc, type, newX, newY, op.mNode.mFlags);
		if (ignoreNaN || dag.IsKnownNeverNaN(isNum ? newY : newX))
			return minMax;
		let naNSrc = isNum ? minMax : newX;
		let isNaN = dag.GetSetCC(loc, setCCType, naNSrc, naNSrc, CondCode.SETUO);
		return dag.GetSelect(loc, type, isNaN, newX, minMax);
	}

	static SDValue LowerABD(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		// For AVX1 cases, split to use legal ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntBinary(op, dag, loc);
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !subtarget.UseBWIRegs)
			return SplitVectorIntBinary(op, dag, loc);
		let isSigned = op.Opcode == ISD.ABDS;
		let tli = dag.mTLI;
		if (subtarget.CanUseCMOV && type.IsScalarInteger)
		{
			int cc = isSigned ? X86.COND_L : X86.COND_B;
			int32 extOpc = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			// abds(lhs, rhs) -> select(slt(lhs,rhs),sub(rhs,lhs),sub(lhs,rhs))
			// abdu(lhs, rhs) -> select(ult(lhs,rhs),sub(rhs,lhs),sub(lhs,rhs))
			if (type.Bits >= 32)
			{
				let vts = dag.GetVTList(type, MVT.i32);
				let lhs = dag.GetFreeze(op[0]);
				let rhs = dag.GetFreeze(op[1]);
				let diff0 = dag.GetNode(X86ISD.SUB, loc, vts, lhs, rhs);
				let diff1 = dag.GetNode(X86ISD.SUB, loc, vts, rhs, lhs);
				return dag.GetNode(X86ISD.CMOV, loc, type, diff1, diff0, dag.GetTargetConstant((uint64)cc, loc, MVT.i8), diff1.GetValue(1));
			}
			// abds(lhs, rhs) -> trunc(abs(sub(sext(lhs), sext(rhs))))
			// abdu(lhs, rhs) -> trunc(abs(sub(zext(lhs), zext(rhs))))
			let wideBits = Math.Max(2 * type.ScalarBits, 32);
			let wideVT = MVT.Integer(wideBits);
			if (tli.IsTypeLegal(wideVT))
			{
				let wideVTs = dag.GetVTList(wideVT, MVT.i32);
				let lhs = dag.GetNode(extOpc, loc, wideVT, op[0]);
				let rhs = dag.GetNode(extOpc, loc, wideVT, op[1]);
				let diff0 = dag.GetNode(X86ISD.SUB, loc, wideVTs, lhs, rhs);
				let diff1 = dag.GetNode(X86ISD.SUB, loc, wideVTs, rhs, lhs);
				let absDiff = dag.GetNode(X86ISD.CMOV, loc, wideVT, diff1, diff0, dag.GetTargetConstant((uint64)cc, loc, MVT.i8), diff1.GetValue(1));
				return dag.GetNode(ISD.TRUNCATE, loc, type, absDiff);
			}
		}
		// Default to expand.
		return default;
	}

	static SDValue LowerMUL(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.SimpleType;
		// Decompose 256-bit ops into 128-bit ops.
		if (type.Is256BitVector && !subtarget.HasInt256)
			return SplitVectorIntBinary(op, dag, loc);
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !subtarget.HasBWI)
			return SplitVectorIntBinary(op, dag, loc);
		let a = op[0];
		let b = op[1];
		// Lower v16i8/v32i8/v64i8 mul as sign-extension to v8i16/v16i16/v32i16
		// vector pairs, multiply and truncate.
		if ((type == MVT.v16i8) || (type == MVT.v32i8) || (type == MVT.v64i8))
		{
			let numElts = type.Count;
			int numLanes = type.Bits / 128;
			int numEltsPerLane = numElts / numLanes;
			if (((type == MVT.v16i8) && subtarget.HasInt256) || ((type == MVT.v32i8) && subtarget.CanExtendTo512BW))
			{
				let exVT = MVT.Vector(MVT.i16, type.Count);
				return dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetNode(ISD.MUL, loc, exVT, dag.GetNode(ISD.ANY_EXTEND, loc, exVT, a), dag.GetNode(ISD.ANY_EXTEND, loc,
					exVT, b)));
			}
			let exVT = MVT.Vector(MVT.i16, numElts / 2);
			// For vXi8 mul, try PMADDUBSW to avoid the need for extension.
			// Don't do this if we only need to unpack one half.
			if (subtarget.HasSSSE3)
			{
				let bIsBuildVector = b.mNode is BuildVectorSDNode;
				var isLoLaneAllZeroOrUndef = bIsBuildVector;
				var isHiLaneAllZeroOrUndef = bIsBuildVector;
				if (bIsBuildVector)
				{
					for (int idx < b.mNode.NumOperands)
					{
						if ((idx % numEltsPerLane) >= (numEltsPerLane / 2))
							isHiLaneAllZeroOrUndef &= SDPattern.IsNullConstantOrUndef(b[idx]);
						else
							isLoLaneAllZeroOrUndef &= SDPattern.IsNullConstantOrUndef(b[idx]);
					}
				}
				if (!(isLoLaneAllZeroOrUndef || isHiLaneAllZeroOrUndef))
				{
					let mask = dag.GetBitcast(type, dag.GetConstant(0x00FF, loc, exVT));
					let bHi = dag.GetNode(X86ISD.ANDNP, loc, type, mask, b);
					var rLo = dag.GetNode(ISD.MUL, loc, exVT, dag.GetBitcast(exVT, a), dag.GetBitcast(exVT, b));
					var rHi = dag.GetNode(X86ISD.VPMADDUBSW, loc, exVT, a, bHi);
					rLo = dag.GetNode(ISD.AND, loc, type, dag.GetBitcast(type, rLo), mask);
					rHi = dag.GetNode(X86ISD.VSHLI, loc, exVT, rHi, dag.GetTargetConstant(8, loc, MVT.i8));
					return dag.GetNode(ISD.OR, loc, type, rLo, dag.GetBitcast(type, rHi));
				}
			}
			// Extract the lo/hi parts to any extend to i16.
			// We're going to mask off the low byte of each result element of the
			// pmullw, so it doesn't matter what's in the high byte of each 16-bit
			// element.
			let undef = dag.GetUndef(type);
			let aLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, a, undef));
			let aHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, a, undef));
			let bLo = dag.GetBitcast(exVT, GetUnpackl(dag, loc, type, b, undef));
			let bHi = dag.GetBitcast(exVT, GetUnpackh(dag, loc, type, b, undef));
			// Multiply, mask the lower 8bits of the lo/hi results and pack.
			let rLo = dag.GetNode(ISD.MUL, loc, exVT, aLo, bLo);
			let rHi = dag.GetNode(ISD.MUL, loc, exVT, aHi, bHi);
			return GetPack(dag, subtarget, loc, type, rLo, rHi);
		}
		// Lower v4i32 mul as 2x shuffle, 2x pmuludq, 2x shuffle.
		if (type == MVT.v4i32)
		{
			// Extract the odd parts.
			const int32[?] unpackMask = .(1, 1, 3, 3);
			let aodds = dag.GetVectorShuffle(type, loc, a, a, unpackMask);
			let bodds = dag.GetVectorShuffle(type, loc, b, b, unpackMask);
			// Multiply the even parts.
			var evens = dag.GetNode(X86ISD.PMULUDQ, loc, MVT.v2i64, dag.GetBitcast(MVT.v2i64, a), dag.GetBitcast(MVT.v2i64, b));
			// Now multiply odd parts.
			var odds = dag.GetNode(X86ISD.PMULUDQ, loc, MVT.v2i64, dag.GetBitcast(MVT.v2i64, aodds), dag.GetBitcast(MVT.v2i64, bodds));
			evens = dag.GetBitcast(type, evens);
			odds = dag.GetBitcast(type, odds);
			// Merge the two vectors back together with a shuffle. This expands into 2
			// shuffles.
			const int32[?] shufMask = .(0, 4, 2, 6);
			return dag.GetVectorShuffle(type, loc, evens, odds, shufMask);
		}
		//  Ahi = psrlqi(a, 32);
		//  Bhi = psrlqi(b, 32);
		//  AloBlo = pmuludq(a, b);
		//  AloBhi = pmuludq(a, Bhi);
		//  AhiBlo = pmuludq(Ahi, b);
		//  Hi = psllqi(AloBhi + AhiBlo, 32);
		//  return AloBlo + Hi;
		let aKnown = dag.ComputeKnownBits(a);
		let bKnown = dag.ComputeKnownBits(b);
		let lowerBitsMask = APInt.LowBitsSet(64, 32);
		let aLoIsZero = lowerBitsMask.IsSubsetOf(aKnown.mZero);
		let bLoIsZero = lowerBitsMask.IsSubsetOf(bKnown.mZero);
		let upperBitsMask = APInt.HighBitsSet(64, 32);
		let aHiIsZero = upperBitsMask.IsSubsetOf(aKnown.mZero);
		let bHiIsZero = upperBitsMask.IsSubsetOf(bKnown.mZero);
		let zero = dag.GetConstant(0, loc, type);
		// Only multiply lo/hi halves that aren't known to be zero.
		var aloBlo = zero;
		if (!aLoIsZero && !bLoIsZero)
			aloBlo = dag.GetNode(X86ISD.PMULUDQ, loc, type, a, b);
		var aloBhi = zero;
		if (!aLoIsZero && !bHiIsZero)
		{
			let bhi = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, type, b, 32, dag);
			aloBhi = dag.GetNode(X86ISD.PMULUDQ, loc, type, a, bhi);
		}
		var ahiBlo = zero;
		if (!aHiIsZero && !bLoIsZero)
		{
			let ahi = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, type, a, 32, dag);
			ahiBlo = dag.GetNode(X86ISD.PMULUDQ, loc, type, ahi, b);
		}
		var hi = dag.GetNode(ISD.ADD, loc, type, aloBhi, ahiBlo);
		hi = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, type, hi, 32, dag);
		return dag.GetNode(ISD.ADD, loc, type, aloBlo, hi);
	}
}
