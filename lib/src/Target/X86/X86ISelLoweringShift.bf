// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Helper to get immediate/variable SSE shift opcode from other shift opcodes.
	static int32 GetTargetVShiftUniformOpcode(int32 opc, bool isVariable)
	{
		switch (opc)
		{
		case ISD.SHL, X86ISD.VSHL, X86ISD.VSHLI:
			return isVariable ? X86ISD.VSHL : X86ISD.VSHLI;
		case ISD.SRL, X86ISD.VSRL, X86ISD.VSRLI:
			return isVariable ? X86ISD.VSRL : X86ISD.VSRLI;
		case ISD.SRA, X86ISD.VSRA, X86ISD.VSRAI:
			return isVariable ? X86ISD.VSRA : X86ISD.VSRAI;
		}
		Runtime.FatalError("Unknown target vector shift node");
	}

	/// Handle vector element shifts where the shift amount is a constant.
	/// Takes immediate version of shift as input.
	static SDValue GetTargetVShiftByConstNode(int32 opc, SDLoc loc, MVT type, SDValue srcOp, uint64 shiftAmt, SelectionDAG dag)
	{
		var srcOp;
		var shiftAmt;
		let elementType = type.Scalar;
		// Bitcast the source vector to the output type, this is mainly necessary for
		// vXi8/vXi64 shifts.
		if (type != srcOp.SimpleType)
			srcOp = dag.GetBitcast(type, srcOp);
		// Fold this packed shift into its first operand if ShiftAmt is 0.
		if (shiftAmt == 0)
			return srcOp;
		// Check for ShiftAmt >= element width
		if (shiftAmt >= (uint64)elementType.Bits)
		{
			if (opc == X86ISD.VSRAI)
				shiftAmt = (uint64)(elementType.Bits - 1);
			else
				return dag.GetConstant(0, loc, type);
		}
		// Fold this packed vector shift into a build vector if SrcOp is a
		// vector of Constants or UNDEFs.
		if (SDPattern.IsBuildVectorOfConstants(srcOp.mNode))
		{
			int32 shiftOpc = 0;
			switch (opc)
			{
			case X86ISD.VSHLI:
				shiftOpc = ISD.SHL;
			case X86ISD.VSRLI:
				shiftOpc = ISD.SRL;
			case X86ISD.VSRAI:
				shiftOpc = ISD.SRA;
			default:
				Runtime.FatalError("Unknown opcode!");
			}
			let amt = dag.GetConstant(shiftAmt, loc, type);
			let c = dag.FoldConstantArithmetic(shiftOpc, loc, type, SDValue[?](srcOp, amt));
			if (c.IsValid)
				return c;
		}
		return dag.GetNode(opc, loc, type, srcOp, dag.GetTargetConstant(shiftAmt, loc, MVT.i8));
	}

	/// Handle vector element shifts by a splat shift amount
	static SDValue GetTargetVShiftNode(int32 opc, SDLoc loc, MVT type, SDValue srcOp, SDValue shAmt, int shAmtIdx, X86Subtarget subtarget, SelectionDAG dag)
	{
		var opc;
		var shAmt;
		var amtVT = shAmt.SimpleType;
		// Move the splat element to the bottom element.
		if (shAmtIdx != 0)
		{
			let mask = scope List<int32>()..Resize(amtVT.Count, -1);
			mask[0] = (.)shAmtIdx;
			shAmt = dag.GetVectorShuffle(amtVT, loc, shAmt, dag.GetUndef(amtVT), mask);
		}
		// Peek through any zext node if we can get back to a 128-bit source.
		if ((amtVT.ScalarBits == 64) && ((shAmt.Opcode == ISD.ZERO_EXTEND) || (shAmt.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG)) && shAmt[0].Type.IsSimple &&
			shAmt[0].Type.Is128BitVector)
		{
			shAmt = shAmt[0];
			amtVT = shAmt.SimpleType;
		}
		// See if we can mask off the upper elements using the existing source node.
		// The shift uses the entire lower 64-bits of the amount vector, so no need to
		// do this for vXi64 types.
		var isMasked = false;
		if (amtVT.ScalarBits < 64)
		{
			if ((shAmt.Opcode == ISD.BUILD_VECTOR) || (shAmt.Opcode == ISD.SCALAR_TO_VECTOR))
			{
				// If the shift amount has come from a scalar, then zero-extend the scalar
				// before moving to the vector.
				shAmt = dag.GetZExtOrTrunc(shAmt[0], loc, MVT.i32);
				shAmt = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, shAmt);
				shAmt = dag.GetNode(X86ISD.VZEXT_MOVL, loc, MVT.v4i32, shAmt);
				amtVT = MVT.v4i32;
				isMasked = true;
			}
			else if (shAmt.Opcode == ISD.AND)
			{
				// See if the shift amount is already masked (e.g. for rotation modulo),
				// then we can zero-extend it by setting all the other mask elements to
				// zero.
				let maskElts = scope List<SDValue>()..Resize(amtVT.Count, dag.GetConstant(0, loc, amtVT.Scalar));
				maskElts[0] = dag.GetAllOnesConstant(loc, amtVT.Scalar);
				var mask = dag.GetBuildVector(amtVT, loc, maskElts);
				if ((mask = dag.FoldConstantArithmetic(ISD.AND, loc, amtVT, SDValue[?](shAmt[1], mask))).IsValid)
				{
					shAmt = dag.GetNode(ISD.AND, loc, amtVT, shAmt[0], mask);
					isMasked = true;
				}
			}
		}
		// Extract if the shift amount vector is larger than 128-bits.
		if (amtVT.Bits > 128)
		{
			shAmt = Extract128BitVector(shAmt, 0, dag, loc);
			amtVT = shAmt.SimpleType;
		}
		// Zero-extend bottom element to v2i64 vector type, either by extension or
		// shuffle masking.
		if (!isMasked && (amtVT.ScalarBits < 64))
		{
			if ((amtVT == MVT.v4i32) && ((shAmt.Opcode == X86ISD.VBROADCAST) || (shAmt.Opcode == X86ISD.VBROADCAST_LOAD)))
				shAmt = dag.GetNode(X86ISD.VZEXT_MOVL, shAmt, MVT.v4i32, shAmt);
			else if (subtarget.HasSSE41)
				shAmt = dag.GetNode(ISD.ZERO_EXTEND_VECTOR_INREG, shAmt, MVT.v2i64, shAmt);
			else
			{
				let freeBytes = (128 - amtVT.ScalarBits) / 8;
				let byteShift = dag.GetTargetConstant((uint64)freeBytes, shAmt, MVT.i8);
				shAmt = dag.GetBitcast(MVT.v16i8, shAmt);
				shAmt = dag.GetNode(X86ISD.VSHLDQ, shAmt, MVT.v16i8, shAmt, byteShift);
				shAmt = dag.GetNode(X86ISD.VSRLDQ, shAmt, MVT.v16i8, shAmt, byteShift);
			}
		}
		// Change opcode to non-immediate version.
		opc = (.)GetTargetVShiftUniformOpcode(opc, true);
		// The return type has to be a 128-bit type with the same element
		// type as the input type.
		let eltVT = type.Scalar;
		let shVT = MVT.Vector(eltVT, 128 / eltVT.Bits);
		shAmt = dag.GetBitcast(shVT, shAmt);
		return dag.GetNode(opc, loc, type, srcOp, shAmt);
	}

	/// Return true if the required (according to Opcode) shift-imm form is natively
	/// supported by the Subtarget
	static bool SupportedVectorShiftWithImm(EVT type, X86Subtarget subtarget, int32 opcode)
	{
		if (!type.IsSimple)
			return false;
		if (!(type.Is128BitVector || type.Is256BitVector || type.Is512BitVector))
			return false;
		if (type.ScalarBits < 16)
			return false;
		if (type.Is512BitVector && subtarget.UseAVX512Regs && ((type.ScalarBits > 16) || subtarget.HasBWI))
			return true;
		let lShift = (type.Is128BitVector && subtarget.HasSSE2) || (type.Is256BitVector && subtarget.HasInt256);
		let aShift = lShift && (subtarget.HasAVX512 || ((type != MVT.v2i64) && (type != MVT.v4i64)));
		return (opcode == ISD.SRA) ? aShift : lShift;
	}

	/// The shift amount is a variable, but it is the same for all vector lanes.
	/// These instructions are defined together with shift-immediate.
	static bool SupportedVectorShiftWithBaseAmnt(EVT type, X86Subtarget subtarget, int32 opcode) => SupportedVectorShiftWithImm(type, subtarget, opcode);

	/// Return true if the required (according to Opcode) variable-shift form is
	/// natively supported by the Subtarget
	static bool SupportedVectorVarShift(EVT type, X86Subtarget subtarget, int32 opcode)
	{
		if (!type.IsSimple)
			return false;
		if (!(type.Is128BitVector || type.Is256BitVector || type.Is512BitVector))
			return false;
		if (!subtarget.HasInt256 || (type.ScalarBits < 16))
			return false;
		// vXi16 supported only on AVX-512, BWI
		if ((type.ScalarBits == 16) && !subtarget.HasBWI)
			return false;
		if (subtarget.HasAVX512 && (subtarget.UseAVX512Regs || !type.Is512BitVector))
			return true;
		let lShift = type.Is128BitVector || type.Is256BitVector;
		let aShift = lShift && (type != MVT.v2i64) && (type != MVT.v4i64);
		return (opcode == ISD.SRA) ? aShift : lShift;
	}

	static SDValue LowerShiftByScalarImmediate(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		var r = op[0];
		let amt = op[1];
		int32 x86Opc = (.)GetTargetVShiftUniformOpcode(op.Opcode, false);
		int eltSizeInBits = type.ScalarBits;
		SDValue ArithmeticShiftRight64(uint64 shiftAmt)
		{
			let exVT = MVT.Vector(MVT.i32, type.Count * 2);
			var ex = dag.GetBitcast(exVT, r);
			// ashr(R, 63) === cmp_slt(R, 0)
			if ((shiftAmt == 63) && subtarget.HasSSE42)
				return dag.GetNode(X86ISD.PCMPGT, loc, type, dag.GetConstant(0, loc, type), r);
			if (shiftAmt >= 32)
			{
				// Splat sign to upper i32 dst, and SRA upper i32 src to lower i32.
				let upper = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, exVT, ex, 31, dag);
				let lower = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, exVT, ex, shiftAmt - 32, dag);
				if (type == MVT.v2i64)
					ex = dag.GetVectorShuffle(exVT, loc, upper, lower, int32[?](5, 1, 7, 3));
				if (type == MVT.v4i64)
					ex = dag.GetVectorShuffle(exVT, loc, upper, lower, int32[?](9, 1, 11, 3, 13, 5, 15, 7));
			}
			else
			{
				// SRA upper i32, SRL whole i64 and select lower i32.
				let upper = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, exVT, ex, shiftAmt, dag);
				var lower = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, type, r, shiftAmt, dag);
				lower = dag.GetBitcast(exVT, lower);
				if (type == MVT.v2i64)
					ex = dag.GetVectorShuffle(exVT, loc, upper, lower, int32[?](4, 1, 6, 3));
				if (type == MVT.v4i64)
					ex = dag.GetVectorShuffle(exVT, loc, upper, lower, int32[?](8, 1, 10, 3, 12, 5, 14, 7));
			}
			return dag.GetBitcast(type, ex);
		}
		// Optimize shl/srl/sra with constant shift amount.
		APInt apIntShiftAmt = default;
		if (!IsConstantSplat(amt, ref apIntShiftAmt))
			return default;
		// If the shift amount is out of range, return undef.
		if (apIntShiftAmt.UGe((uint64)eltSizeInBits))
			return dag.GetUndef(type);
		let shiftAmt = apIntShiftAmt.ZExtValue;
		if (SupportedVectorShiftWithImm(type, subtarget, op.Opcode))
			return GetTargetVShiftByConstNode(x86Opc, loc, type, r, shiftAmt, dag);
		// i64 SRA needs to be performed as partial shifts.
		if (((!subtarget.HasXOP && (type == MVT.v2i64)) || (subtarget.HasInt256 && (type == MVT.v4i64))) && (op.Opcode == ISD.SRA))
			return ArithmeticShiftRight64(shiftAmt);
		// If we're logical shifting an all-signbits value then we can just perform as
		// a mask.
		if (((op.Opcode == ISD.SHL) || (op.Opcode == ISD.SRL)) && (dag.ComputeNumSignBits(r) == eltSizeInBits))
		{
			var mask = dag.GetAllOnesConstant(loc, type);
			mask = dag.GetNode(op.Opcode, loc, type, mask, amt);
			return dag.GetNode(ISD.AND, loc, type, r, mask);
		}
		if ((type == MVT.v16i8) || (subtarget.HasInt256 && (type == MVT.v32i8)) || (subtarget.HasBWI && (type == MVT.v64i8)))
		{
			let numElts = type.Count;
			let shiftVT = MVT.Vector(MVT.i16, numElts / 2);
			// Simple i8 add case
			if ((op.Opcode == ISD.SHL) && (shiftAmt == 1))
			{
				// R may be undef at run-time, but (shl R, 1) must be an even number (LSB
				// must be 0). (add undef, undef) however can be any value. To make this
				// safe, we must freeze R to ensure that register allocation uses the same
				// register for an undefined value. This ensures that the result will
				// still be even and preserves the original semantics.
				r = dag.GetFreeze(r);
				return dag.GetNode(ISD.ADD, loc, type, r, r);
			}
			// ashr(R, 7)  === cmp_slt(R, 0)
			if ((op.Opcode == ISD.SRA) && (shiftAmt == 7))
			{
				let zeros = dag.GetConstant(0, loc, type);
				if (type.Is512BitVector)
				{
					let cmp = dag.GetSetCC(loc, MVT.v64i1, zeros, r, CondCode.SETGT);
					return dag.GetNode(ISD.SIGN_EXTEND, loc, type, cmp);
				}
				return dag.GetNode(X86ISD.PCMPGT, loc, type, zeros, r);
			}
			// XOP can shift v16i8 directly instead of as shift v8i16 + mask.
			if ((type == MVT.v16i8) && subtarget.HasXOP)
				return default;
			if (subtarget.HasGFNI)
			{
				let mask = GetGFNICtrlMask(op.Opcode, dag, loc, type, (int)shiftAmt);
				return dag.GetNode(X86ISD.GF2P8AFFINEQB, loc, type, r, mask, dag.GetTargetConstant(0, loc, MVT.i8));
			}
			if (op.Opcode == ISD.SHL)
			{
				// Make a large shift.
				var shl = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, shiftVT, r, shiftAmt, dag);
				shl = dag.GetBitcast(type, shl);
				// Zero out the rightmost bits.
				let mask = APInt.HighBitsSet(8, (int)(8 - shiftAmt));
				return dag.GetNode(ISD.AND, loc, type, shl, dag.GetConstant(mask, loc, type));
			}
			if (op.Opcode == ISD.SRL)
			{
				// Make a large shift.
				var srl = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, shiftVT, r, shiftAmt, dag);
				srl = dag.GetBitcast(type, srl);
				// Zero out the leftmost bits.
				let mask = APInt.LowBitsSet(8, (int)(8 - shiftAmt));
				return dag.GetNode(ISD.AND, loc, type, srl, dag.GetConstant(mask, loc, type));
			}
			if (op.Opcode == ISD.SRA)
			{
				// ashr(R, Amt) === sub(xor(lshr(R, Amt), Mask), Mask)
				var res = dag.GetNode(ISD.SRL, loc, type, r, amt);
				let mask = dag.GetConstant((uint64)(128 >> shiftAmt), loc, type);
				res = dag.GetNode(ISD.XOR, loc, type, res, mask);
				res = dag.GetNode(ISD.SUB, loc, type, res, mask);
				return res;
			}
			Runtime.FatalError("Unknown shift opcode.");
		}
		return default;
	}

	static SDValue LowerShiftByScalarVariable(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		let r = op[0];
		let amt = op[1];
		int32 opcode = op.Opcode;
		let x86OpcI = GetTargetVShiftUniformOpcode(opcode, false);
		int baseShAmtIdx = -1;
		let baseShAmt = dag.GetSplatSourceVector(amt, out baseShAmtIdx);
		if (baseShAmt.IsValid)
		{
			if (SupportedVectorShiftWithBaseAmnt(type, subtarget, opcode))
				return GetTargetVShiftNode((.)x86OpcI, loc, type, r, baseShAmt, baseShAmtIdx, subtarget, dag);
			// vXi8 shifts - shift as v8i16 + mask result.
			if ((((type == MVT.v16i8) && !subtarget.CanExtendTo512DQ) || ((type == MVT.v32i8) && !subtarget.CanExtendTo512BW) || (type == MVT.v64i8)) &&
				!subtarget.HasXOP)
			{
				let numElts = type.Count;
				let extVT = MVT.Vector(MVT.i16, numElts / 2);
				if (SupportedVectorShiftWithBaseAmnt(extVT, subtarget, opcode))
				{
					int32 logicalOp = (opcode == ISD.SHL) ? ISD.SHL : ISD.SRL;
					let logicalX86Op = GetTargetVShiftUniformOpcode(logicalOp, false);
					// Create the mask using vXi16 shifts. For shift-rights we need to move
					// the upper byte down before splatting the vXi8 mask.
					var bitMask = dag.GetAllOnesConstant(loc, extVT);
					bitMask = GetTargetVShiftNode((.)logicalX86Op, loc, extVT, bitMask, baseShAmt, baseShAmtIdx, subtarget, dag);
					if (opcode != ISD.SHL)
						bitMask = GetTargetVShiftByConstNode((.)logicalX86Op, loc, extVT, bitMask, 8, dag);
					bitMask = dag.GetBitcast(type, bitMask);
					bitMask = dag.GetVectorShuffle(type, loc, bitMask, bitMask, scope List<int32>()..Resize(numElts, 0));
					var res = GetTargetVShiftNode((.)logicalX86Op, loc, extVT, dag.GetBitcast(extVT, r), baseShAmt, baseShAmtIdx, subtarget, dag);
					res = dag.GetBitcast(type, res);
					res = dag.GetNode(ISD.AND, loc, type, res, bitMask);
					if (opcode == ISD.SRA)
					{
						// ashr(R, Amt) === sub(xor(lshr(R, Amt), SignMask), SignMask)
						// SignMask = lshr(SignBit, Amt) - safe to do this with PSRLW.
						var signMask = dag.GetConstant(0x8080, loc, extVT);
						signMask = GetTargetVShiftNode((.)logicalX86Op, loc, extVT, signMask, baseShAmt, baseShAmtIdx, subtarget, dag);
						signMask = dag.GetBitcast(type, signMask);
						res = dag.GetNode(ISD.XOR, loc, type, res, signMask);
						res = dag.GetNode(ISD.SUB, loc, type, res, signMask);
					}
					return res;
				}
			}
		}
		return default;
	}

	/// Convert a shift/rotate left amount to a multiplication scale factor.
	static SDValue ConvertShiftLeftToScale(SDValue amt, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var amt;
		let type = amt.SimpleType;
		if (!((type == MVT.v8i16) || (type == MVT.v4i32) || (subtarget.HasInt256 && (type == MVT.v16i16)) || (subtarget.HasAVX512 &&
			(type == MVT.v32i16)) || (!subtarget.HasAVX512 && (type == MVT.v16i8)) || (subtarget.HasInt256 && (type == MVT.v32i8)) || (subtarget.HasBWI &&
			(type == MVT.v64i8))))
			return default;
		let svt = type.Scalar;
		int svtBits = svt.Bits;
		let numElems = type.Count;
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(amt, svtBits, ref undefElts, eltBits))
		{
			let one = APInt(svtBits, 1);
			let elts = scope List<SDValue>()..Resize(numElems, dag.GetUndef(svt));
			for (int i = 0; i != numElems; i++)
			{
				if (undefElts[i] || eltBits[i].UGe((uint64)svtBits))
					continue;
				let shAmt = eltBits[i].ZExtValue;
				elts[i] = dag.GetConstant(one.Shl((int)shAmt), loc, svt);
			}
			return dag.GetBuildVector(type, loc, elts);
		}
		// If the target doesn't support variable shifts, use either FP conversion
		// or integer multiplication to avoid shifting each element individually.
		if (type == MVT.v4i32)
		{
			amt = dag.GetNode(ISD.SHL, loc, type, amt, dag.GetConstant(23, loc, type));
			amt = dag.GetNode(ISD.ADD, loc, type, amt, dag.GetConstant(0x3f800000, loc, type));
			amt = dag.GetBitcast(MVT.v4f32, amt);
			return dag.GetNode(ISD.FP_TO_SINT, loc, type, amt);
		}
		// AVX2 can more effectively perform this as a zext/trunc to/from v8i32.
		if ((type == MVT.v8i16) && !subtarget.HasAVX2)
		{
			let z = dag.GetConstant(0, loc, type);
			var lo = dag.GetBitcast(MVT.v4i32, GetUnpackl(dag, loc, type, amt, z));
			var hi = dag.GetBitcast(MVT.v4i32, GetUnpackh(dag, loc, type, amt, z));
			lo = ConvertShiftLeftToScale(lo, loc, subtarget, dag);
			hi = ConvertShiftLeftToScale(hi, loc, subtarget, dag);
			if (subtarget.HasSSE41)
				return dag.GetNode(X86ISD.PACKUS, loc, type, lo, hi);
			return GetPack(dag, subtarget, loc, type, lo, hi);
		}
		return default;
	}

	static SDValue LowerShift(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		var r = op[0];
		var amt = op[1];
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		let constantAmt = SDPattern.IsBuildVectorOfConstants(amt.mNode);
		int32 opc = op.Opcode;
		let x86OpcV = GetTargetVShiftUniformOpcode(opc, true);
		let x86OpcI = GetTargetVShiftUniformOpcode(opc, false);
		let v = LowerShiftByScalarImmediate(op, dag, subtarget);
		if (v.IsValid)
			return v;
		let v = LowerShiftByScalarVariable(op, dag, subtarget);
		if (v.IsValid)
			return v;
		if (SupportedVectorVarShift(type, subtarget, opc))
			return op;
		// i64 vector arithmetic shift can be emulated with the transform:
		// M = lshr(SIGN_MASK, Amt)
		// ashr(R, Amt) === sub(xor(lshr(R, Amt), M), M)
		if ((((type == MVT.v2i64) && !subtarget.HasXOP) || ((type == MVT.v4i64) && subtarget.HasInt256)) && (opc == ISD.SRA))
		{
			let s = dag.GetConstant(APInt.SignedMin(64), loc, type);
			let m = dag.GetNode(ISD.SRL, loc, type, s, amt);
			r = dag.GetNode(ISD.SRL, loc, type, r, amt);
			r = dag.GetNode(ISD.XOR, loc, type, r, m);
			r = dag.GetNode(ISD.SUB, loc, type, r, m);
			return r;
		}
		// XOP has 128-bit variable logical/arithmetic shifts.
		// +ve/-ve Amt = shift left/right.
		if (subtarget.HasXOP && ((type == MVT.v2i64) || (type == MVT.v4i32) || (type == MVT.v8i16) || (type == MVT.v16i8)))
		{
			if ((opc == ISD.SRL) || (opc == ISD.SRA))
				amt = dag.GetNegative(amt, loc, type);
			if ((opc == ISD.SHL) || (opc == ISD.SRL))
				return dag.GetNode(X86ISD.VPSHL, loc, type, r, amt);
			if (opc == ISD.SRA)
				return dag.GetNode(X86ISD.VPSHA, loc, type, r, amt);
		}
		// 2i64 vector logical shifts can efficiently avoid scalarization - do the
		// shifts per-lane and then shuffle the partial results back together.
		if ((type == MVT.v2i64) && (opc != ISD.SRA))
		{
			// Splat the shift amounts so the scalar shifts above will catch it.
			let amt0 = dag.GetVectorShuffle(type, loc, amt, amt, int32[?](0, 0));
			let amt1 = dag.GetVectorShuffle(type, loc, amt, amt, int32[?](1, 1));
			let r0 = dag.GetNode(opc, loc, type, r, amt0);
			let r1 = dag.GetNode(opc, loc, type, r, amt1);
			return dag.GetVectorShuffle(type, loc, r0, r1, int32[?](0, 3));
		}
		// Build a map of inrange constant amounts with element mask where they occur.
		let uniqueCstAmt = scope List<(int amount, APInt elements)>();
		if (constantAmt)
		{
			for (int i < numElts)
			{
				let a = amt[i];
				if (a.IsUndef || a.mNode.AsAPIntValue.UGe((uint64)eltSizeInBits))
					continue;
				int cstAmt = (int)a.mNode.AsAPIntValue.ZExtValue;
				var isNew = true;
				for (var known in ref uniqueCstAmt)
				{
					if (known.amount != cstAmt)
						continue;
					known.elements.SetBit(i);
					isNew = false;
				}
				if (isNew)
					uniqueCstAmt.Add((cstAmt, APInt.OneBit(numElts, i)));
			}
		}
		// If possible, lower this shift as a sequence of two shifts by
		// constant plus a BLENDing shuffle instead of scalarizing it.
		// Example:
		//   (v4i32 (srl A, (build_vector < X, Y, Y, Y>)))
		// Could be rewritten as:
		//   (v4i32 (MOVSS (srl A, <Y,Y,Y,Y>), (srl A, <X,X,X,X>)))
		// The advantage is that the two shifts from the example would be
		// lowered as X86ISD::VSRLI nodes in parallel before blending.
		if ((uniqueCstAmt.Count == 2) && ((type == MVT.v8i16) || (type == MVT.v4i32) || ((type == MVT.v16i16) && subtarget.HasInt256)))
		{
			// Upstream walks through a SmallDenseMap with 16 buckets, whose first bucket for a number is 37 times the number.
			let bucketOfFirst = (uniqueCstAmt[0].amount * 37) & 15;
			var bucketOfSecond = (uniqueCstAmt[1].amount * 37) & 15;
			if (bucketOfFirst == bucketOfSecond)
				bucketOfSecond = (bucketOfSecond + 1) & 15;
			let first = (bucketOfFirst < bucketOfSecond) ? 0 : 1;
			let amtA = uniqueCstAmt[first].amount;
			let amtB = uniqueCstAmt[1 - first].amount;
			let maskA = uniqueCstAmt[first].elements;
			let maskB = uniqueCstAmt[1 - first].elements;
			let shuffleMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
			for (int i = 0; i != numElts; i++)
			{
				if (maskA[i])
					shuffleMask[i] = (.)i;
				if (maskB[i])
					shuffleMask[i] = (.)(i + numElts);
			}
			// Only perform this blend if we can perform it without loading a mask.
			if (((type != MVT.v16i16) || Is128BitLaneRepeatedShuffleMask(type, shuffleMask)) &&
				((type == MVT.v4i32) || subtarget.HasSSE41 || (opc != ISD.SHL) || CanWidenShuffleElements(shuffleMask)))
			{
				let shift1 = dag.GetNode(opc, loc, type, r, dag.GetConstant((uint64)amtA, loc, type));
				let shift2 = dag.GetNode(opc, loc, type, r, dag.GetConstant((uint64)amtB, loc, type));
				return dag.GetVectorShuffle(type, loc, shift1, shift2, shuffleMask);
			}
		}
		// Constant ISD::SRA/SRL/SHL can be performed efficiently on vXiN vectors by
		// using vYiM vector operations where X*N == Y*M and M > N.
		if (constantAmt && ((type == MVT.v16i8) || (type == MVT.v32i8) || (type == MVT.v64i8) || (type == MVT.v8i16) || (type == MVT.v16i16) ||
			(type == MVT.v32i16)) && !subtarget.HasXOP)
		{
			let narrowScalarVT = type.Scalar;
			// We can do this extra fast if each pair of narrow elements is shifted by
			// the same amount by doing this SWAR style: use a shift to move the valid
			// bits to the right position, mask out any bits which crossed from one
			// element to the other.
			// This optimized lowering is only valid if the elements in a pair can
			// be treated identically.
			let amtWideElts = scope List<SDValue>();
			for (int i < numElts)
				amtWideElts.Add(amt[i]);
			let tmpAmtWideElts = scope List<SDValue>();
			var wideEltSizeInBits = eltSizeInBits;
			while (wideEltSizeInBits < 32)
			{
				// AVX1 does not have psrlvd, etc. which makes interesting 32-bit shifts
				// unprofitable.
				if ((wideEltSizeInBits >= 16) && !subtarget.HasAVX2)
					break;
				tmpAmtWideElts.Resize((amtWideElts.Count / 2));
				var sameShifts = true;
				let e = amtWideElts.Count;
				for (int srcI = 0; srcI != e; srcI += 2)
				{
					int dstI = srcI / 2;
					// Both elements are undef? Make a note and keep going.
					if (amtWideElts[srcI].IsUndef && amtWideElts[srcI + 1].IsUndef)
					{
						tmpAmtWideElts[dstI] = amtWideElts[srcI];
						continue;
					}
					// Even element is undef? We will shift it by the same shift amount as
					// the odd element.
					if (amtWideElts[srcI].IsUndef)
					{
						tmpAmtWideElts[dstI] = amtWideElts[srcI + 1];
						continue;
					}
					// Odd element is undef? We will shift it by the same shift amount as
					// the even element.
					if (amtWideElts[srcI + 1].IsUndef)
					{
						tmpAmtWideElts[dstI] = amtWideElts[srcI];
						continue;
					}
					// Both elements are equal.
					if (amtWideElts[srcI].mNode.AsAPIntValue == amtWideElts[srcI + 1].mNode.AsAPIntValue)
					{
						tmpAmtWideElts[dstI] = amtWideElts[srcI];
						continue;
					}
					// One of the provisional wide elements will not have the same shift
					// amount. Let's bail.
					sameShifts = false;
					break;
				}
				if (!sameShifts)
					break;
				wideEltSizeInBits *= 2;
				amtWideElts.Set(tmpAmtWideElts);
			}
			APInt apIntShiftAmt = default;
			let isConstantSplat = IsConstantSplat(amt, ref apIntShiftAmt);
			var profitable = true;
			// AVX512BW brings support for vpsllvw.
			if (((wideEltSizeInBits * amtWideElts.Count) >= 512) && (wideEltSizeInBits < 32) && !subtarget.HasBWI)
				profitable = false;
			// Leave AVX512 uniform arithmetic shifts alone, they can be implemented
			// fairly cheaply in other ways.
			if (((wideEltSizeInBits * amtWideElts.Count) >= 512) && isConstantSplat)
				profitable = false;
			// Leave it up to GFNI if we have it around.
			// TODO: gf2p8affine is usually higher latency and more port restricted. It
			// is probably a win to use other strategies in some cases.
			if ((eltSizeInBits == 8) && subtarget.HasGFNI)
				profitable = false;
			// AVX1 does not have vpand which makes our masking impractical. It does
			// have vandps but that is an FP instruction and crossing FP<->int typically
			// has some cost.
			if (((wideEltSizeInBits * amtWideElts.Count) >= 256) && ((wideEltSizeInBits < 32) || isConstantSplat) && !subtarget.HasAVX2)
				profitable = false;
			let wideNumElts = amtWideElts.Count;
			// We are only dealing with identical pairs.
			if (profitable && (wideNumElts != numElts))
			{
				let wideScalarVT = MVT.Integer(wideEltSizeInBits);
				let wideVT = MVT.Vector(wideScalarVT, wideNumElts);
				// Cast the operand to vXiM.
				let rWide = dag.GetBitcast(wideVT, r);
				// Create our new vector of shift amounts.
				var amtWide = dag.GetBuildVector(MVT.Vector(narrowScalarVT, wideNumElts), loc, amtWideElts);
				amtWide = dag.GetZExtOrTrunc(amtWide, loc, wideVT);
				// Perform the actual shift.
				int32 logicalOpc = (opc == ISD.SRA) ? (int32)ISD.SRL : opc;
				let shiftedR = dag.GetNode(logicalOpc, loc, wideVT, rWide, amtWide);
				// Now we need to construct a mask which will "drop" bits that get
				// shifted past the LSB/MSB. For a logical shift left, it will look
				// like:
				//   FullMask = (1 << EltSizeInBits) - 1
				//   Mask = FullMask << Amt
				// This masking ensures that bits cannot migrate from one narrow lane to
				// another. The construction of this mask will be constant folded.
				// The mask for a logical right shift is nearly identical, the only
				// difference is that the all ones mask is shifted right instead of left.
				let splatFullMask = dag.GetAllOnesConstant(loc, type);
				var mask = dag.GetNode(logicalOpc, loc, type, splatFullMask, amt);
				mask = dag.GetBitcast(wideVT, mask);
				// Finally, we mask the shifted vector with the SWAR mask.
				var masked = dag.GetNode(ISD.AND, loc, wideVT, shiftedR, mask);
				masked = dag.GetBitcast(type, masked);
				if (opc != ISD.SRA)
				{
					// Logical shifts are complete at this point.
					return masked;
				}
				// At this point, we have done a *logical* shift right. We now need to
				// sign extend the result so that we get behavior equivalent to an
				// arithmetic shift right. Post-shifting by AmtWide, our narrow elements
				// are `EltSizeInBits-AmtWide` bits wide.
				// To convert our `EltSizeInBits-AmtWide` bit unsigned numbers to signed
				// numbers as wide as `EltSizeInBits`, we need to replicate the bit at
				// position `EltSizeInBits-AmtWide` into the MSBs of each narrow lane. We
				// can use the following trick to accomplish this:
				//   SignBitMask = 1 << (EltSizeInBits-AmtWide-1)
				//   (Masked ^ SignBitMask) - SignBitMask
				// When the sign bit is already clear, this will compute:
				//   Masked + SignBitMask - SignBitMask
				// This is equal to Masked which is what we want: the sign bit was clear
				// so sign extending should be a no-op.
				// When the sign bit is set, this will compute:
				//   Masked - SignBitmask - SignBitMask
				// This is equal to Masked - 2*SignBitMask which will correctly sign
				// extend our result.
				let splatHighBit = dag.GetConstant(APInt.SignedMin(eltSizeInBits), loc, type);
				// This does not induce recursion, all operands are constants.
				let signBitMask = dag.GetNode(logicalOpc, loc, type, splatHighBit, amt);
				let flippedSignBit = dag.GetNode(ISD.XOR, loc, type, masked, signBitMask);
				let subtraction = dag.GetNode(ISD.SUB, loc, type, flippedSignBit, signBitMask);
				return subtraction;
			}
		}
		// If possible, lower this packed shift into a vector multiply instead of
		// expanding it into a sequence of scalar shifts.
		// For v32i8 cases, it might be quicker to split/extend to vXi16 shifts.
		if ((opc == ISD.SHL) && !((type == MVT.v32i8) && (subtarget.HasXOP || subtarget.CanExtendTo512BW)))
		{
			let scale = ConvertShiftLeftToScale(amt, loc, subtarget, dag);
			if (scale.IsValid)
				return dag.GetNode(ISD.MUL, loc, type, r, scale);
		}
		// Constant ISD::SRL can be performed efficiently on vXi16 vectors as we
		// can replace with ISD::MULHU, creating scale factor from (NumEltBits - Amt).
		if ((opc == ISD.SRL) && constantAmt && ((type == MVT.v8i16) || ((type == MVT.v16i16) && subtarget.HasInt256)))
		{
			let eltBits = dag.GetConstant((uint64)eltSizeInBits, loc, type);
			let rAmt = dag.GetNode(ISD.SUB, loc, type, eltBits, amt);
			let scale = ConvertShiftLeftToScale(rAmt, loc, subtarget, dag);
			if (scale.IsValid)
			{
				let zero = dag.GetConstant(0, loc, type);
				let zAmt = dag.GetSetCC(loc, type, amt, zero, CondCode.SETEQ);
				let res = dag.GetNode(ISD.MULHU, loc, type, r, scale);
				return dag.GetSelect(loc, type, zAmt, r, res);
			}
		}
		// Constant ISD::SRA can be performed efficiently on vXi16 vectors as we
		// can replace with ISD::MULHS, creating scale factor from (NumEltBits - Amt).
		// TODO: Special case handling for shift by 0/1, really we can afford either
		// of these cases in pre-SSE41/XOP/AVX512 but not both.
		if ((opc == ISD.SRA) && constantAmt && ((type == MVT.v8i16) || ((type == MVT.v16i16) && subtarget.HasInt256)) && ((subtarget.HasSSE41 &&
			!subtarget.HasXOP && !subtarget.HasAVX512) || dag.IsKnownNeverZero(amt)))
		{
			let eltBits = dag.GetConstant((uint64)eltSizeInBits, loc, type);
			let rAmt = dag.GetNode(ISD.SUB, loc, type, eltBits, amt);
			let scale = ConvertShiftLeftToScale(rAmt, loc, subtarget, dag);
			if (scale.IsValid)
			{
				let amt0 = dag.GetSetCC(loc, type, amt, dag.GetConstant(0, loc, type), CondCode.SETEQ);
				let amt1 = dag.GetSetCC(loc, type, amt, dag.GetConstant(1, loc, type), CondCode.SETEQ);
				let sra1 = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, type, r, 1, dag);
				var res = dag.GetNode(ISD.MULHS, loc, type, r, scale);
				res = dag.GetSelect(loc, type, amt0, r, res);
				return dag.GetSelect(loc, type, amt1, sra1, res);
			}
		}
		// v4i32 Non Uniform Shifts.
		// If the shift amount is constant we can shift each lane using the SSE2
		// immediate shifts, else we need to zero-extend each lane to the lower i64
		// and shift using the SSE2 variable shifts.
		// The separate results can then be blended together.
		if (type == MVT.v4i32)
		{
			SDValue amt0 = default;
			SDValue amt1 = default;
			SDValue amt2 = default;
			SDValue amt3 = default;
			if (constantAmt)
			{
				amt0 = dag.GetVectorShuffle(type, loc, amt, dag.GetUndef(type), int32[?](0, 0, 0, 0));
				amt1 = dag.GetVectorShuffle(type, loc, amt, dag.GetUndef(type), int32[?](1, 1, 1, 1));
				amt2 = dag.GetVectorShuffle(type, loc, amt, dag.GetUndef(type), int32[?](2, 2, 2, 2));
				amt3 = dag.GetVectorShuffle(type, loc, amt, dag.GetUndef(type), int32[?](3, 3, 3, 3));
			}
			else
			{
				// The SSE2 shifts use the lower i64 as the same shift amount for
				// all lanes and the upper i64 is ignored. On AVX we're better off
				// just zero-extending, but for SSE just duplicating the top 16-bits is
				// cheaper and has the same effect for out of range values.
				if (subtarget.HasAVX)
				{
					let z = dag.GetConstant(0, loc, type);
					amt0 = dag.GetVectorShuffle(type, loc, amt, z, int32[?](0, 4, -1, -1));
					amt1 = dag.GetVectorShuffle(type, loc, amt, z, int32[?](1, 5, -1, -1));
					amt2 = dag.GetVectorShuffle(type, loc, amt, z, int32[?](2, 6, -1, -1));
					amt3 = dag.GetVectorShuffle(type, loc, amt, z, int32[?](3, 7, -1, -1));
				}
				else
				{
					let amt01 = dag.GetBitcast(MVT.v8i16, amt);
					let amt23 = dag.GetVectorShuffle(MVT.v8i16, loc, amt01, amt01, int32[?](4, 5, 6, 7, -1, -1, -1, -1));
					let msk02 = GetV4X86ShuffleImm8ForMask(int32[?](0, 1, 1, 1), loc, dag);
					let msk13 = GetV4X86ShuffleImm8ForMask(int32[?](2, 3, 3, 3), loc, dag);
					amt0 = dag.GetNode(X86ISD.PSHUFLW, loc, MVT.v8i16, amt01, msk02);
					amt1 = dag.GetNode(X86ISD.PSHUFLW, loc, MVT.v8i16, amt01, msk13);
					amt2 = dag.GetNode(X86ISD.PSHUFLW, loc, MVT.v8i16, amt23, msk02);
					amt3 = dag.GetNode(X86ISD.PSHUFLW, loc, MVT.v8i16, amt23, msk13);
				}
			}
			int32 shOpc = constantAmt ? opc : (int32)x86OpcV;
			let r0 = dag.GetNode(shOpc, loc, type, r, dag.GetBitcast(type, amt0));
			let r1 = dag.GetNode(shOpc, loc, type, r, dag.GetBitcast(type, amt1));
			let r2 = dag.GetNode(shOpc, loc, type, r, dag.GetBitcast(type, amt2));
			let r3 = dag.GetNode(shOpc, loc, type, r, dag.GetBitcast(type, amt3));
			// Merge the shifted lane results optimally with/without PBLENDW.
			// TODO - ideally shuffle combining would handle this.
			if (subtarget.HasSSE41)
			{
				let r02 = dag.GetVectorShuffle(type, loc, r0, r2, int32[?](0, -1, 6, -1));
				let r13 = dag.GetVectorShuffle(type, loc, r1, r3, int32[?](-1, 1, -1, 7));
				return dag.GetVectorShuffle(type, loc, r02, r13, int32[?](0, 5, 2, 7));
			}
			let r01 = dag.GetVectorShuffle(type, loc, r0, r1, int32[?](0, -1, -1, 5));
			let r23 = dag.GetVectorShuffle(type, loc, r2, r3, int32[?](2, -1, -1, 7));
			return dag.GetVectorShuffle(type, loc, r01, r23, int32[?](0, 3, 4, 7));
		}
		// If we're shifting (per-lane) uniform vXi8 constants, we can use PSHUFB to
		// look up the pre-computed shift values.
		if (((type == MVT.v16i8) && subtarget.HasSSSE3) || ((type == MVT.v32i8) && subtarget.HasInt256) || ((type == MVT.v64i8) && subtarget.HasBWI))
		{
			int numLanes = type.Bits / 128;
			int numEltsPerLane = numElts / numLanes;
			let lut = scope List<APInt>();
			for (int lane = 0; lane != numLanes; lane++)
			{
				int loElt = lane * numEltsPerLane;
				let eltMask = APInt.BitsSet(numElts, loElt, loElt + numEltsPerLane);
				let knownLane = dag.ComputeKnownBits(r, eltMask);
				if (!knownLane.IsConstant)
					break;
				let laneSplat = knownLane.Constant;
				for (int i = 0; i != 8; i++)
				{
					if (opc == ISD.SHL)
						lut.Add(laneSplat.Shl(i));
					else if (opc == ISD.SRL)
						lut.Add(laneSplat.LShr(i));
					else if (opc == ISD.SRA)
						lut.Add(laneSplat.AShr(i));
				}
				AddRepeated(lut, 8, APInt.Zero(8));
			}
			if (lut.Count == numElts)
			{
				let undefs = APInt.Splat(numElts, APInt(16, 0xFF00));
				let mask = GetConstVector(lut, undefs, type, dag, loc);
				return dag.GetNode(X86ISD.PSHUFB, loc, type, mask, amt);
			}
		}
		// It's worth extending once and using the vXi16/vXi32 shifts for smaller
		// types, but without AVX512 the extra overheads to get from vXi8 to vXi32
		// make the existing SSE solution better.
		// NOTE: We honor prefered vector width before promoting to 512-bits.
		if ((subtarget.HasInt256 && (type == MVT.v8i16)) || (subtarget.CanExtendTo512DQ && (type == MVT.v16i16)) || (subtarget.CanExtendTo512DQ &&
			(type == MVT.v16i8)) || (subtarget.CanExtendTo512BW && (type == MVT.v32i8)) || (subtarget.HasBWI && subtarget.HasVLX && (type == MVT.v16i8)))
		{
			let evtSVT = subtarget.HasBWI ? MVT.i16 : MVT.i32;
			let extVT = MVT.Vector(evtSVT, numElts);
			int32 extOpc = (opc == ISD.SRA) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			r = dag.GetNode(extOpc, loc, extVT, r);
			amt = dag.GetNode(ISD.ZERO_EXTEND, loc, extVT, amt);
			return dag.GetNode(ISD.TRUNCATE, loc, type, dag.GetNode(opc, loc, extVT, r, amt));
		}
		// Constant ISD::SRA/SRL can be performed efficiently on vXi8 vectors as we
		// extend to vXi16 to perform a MUL scale effectively as a MUL_LOHI.
		if (constantAmt && ((opc == ISD.SRA) || (opc == ISD.SRL)) && ((type == MVT.v16i8) || ((type == MVT.v32i8) &&
			subtarget.HasInt256) || ((type == MVT.v64i8) && subtarget.HasBWI)) && !subtarget.HasXOP)
		{
			let vt16 = MVT.Vector(MVT.i16, numElts / 2);
			let cst8 = dag.GetTargetConstant(8, loc, MVT.i8);
			// Extend constant shift amount to vXi16 (it doesn't matter if the type
			// isn't legal).
			let exVT = MVT.Vector(MVT.i16, numElts);
			amt = dag.GetZExtOrTrunc(amt, loc, exVT);
			amt = dag.GetNode(ISD.SUB, loc, exVT, dag.GetConstant(8, loc, exVT), amt);
			amt = dag.GetNode(ISD.SHL, loc, exVT, dag.GetConstant(1, loc, exVT), amt);
			if ((type == MVT.v16i8) && subtarget.HasInt256)
			{
				let isSigned = opc == ISD.SRA;
				r = dag.GetExtOrTrunc(isSigned, r, loc, exVT);
				r = dag.GetNode(ISD.MUL, loc, exVT, r, amt);
				r = dag.GetNode(X86ISD.VSRLI, loc, exVT, r, cst8);
				return dag.GetZExtOrTrunc(r, loc, type);
			}
			let loAmt = scope List<SDValue>();
			let hiAmt = scope List<SDValue>();
			for (int i = 0; i != numElts; i += 16)
			{
				for (int j = 0; j != 8; j++)
				{
					loAmt.Add(amt[i + j]);
					hiAmt.Add(amt[(i + j) + 8]);
				}
			}
			let loA = dag.GetBuildVector(vt16, loc, loAmt);
			let hiA = dag.GetBuildVector(vt16, loc, hiAmt);
			var loR = dag.GetBitcast(vt16, GetUnpackl(dag, loc, type, r, r));
			var hiR = dag.GetBitcast(vt16, GetUnpackh(dag, loc, type, r, r));
			loR = dag.GetNode((.)x86OpcI, loc, vt16, loR, cst8);
			hiR = dag.GetNode((.)x86OpcI, loc, vt16, hiR, cst8);
			loR = dag.GetNode(ISD.MUL, loc, vt16, loR, loA);
			hiR = dag.GetNode(ISD.MUL, loc, vt16, hiR, hiA);
			loR = dag.GetNode(X86ISD.VSRLI, loc, vt16, loR, cst8);
			hiR = dag.GetNode(X86ISD.VSRLI, loc, vt16, hiR, cst8);
			return dag.GetNode(X86ISD.PACKUS, loc, type, loR, hiR);
		}
		if ((type == MVT.v64i8) && subtarget.CanExtendTo512BW)
		{
			// On AVX512BW, we can use variable 16-bit shifts to implement variable
			// 8-bit shifts. For this, we split the input into two vectors, RLo and RHi.
			// The i-th lane of RLo contains the (2*i)-th lane of R, and the i-th lane
			// of RHi contains the (2*i+1)-th lane of R. After shifting, these vectors
			// can efficiently be merged together using a masked move.
			let extVT = MVT.v32i16;
			SDValue rLo = default;
			SDValue rHi = default;
			// Isolate lower and upper lanes of Amt by masking odd lanes in AmtLo and
			// right shifting AmtHi.
			let amtLo = dag.GetNode(ISD.AND, loc, extVT, dag.GetBitcast(extVT, amt), dag.GetConstant(0x00ff, loc, extVT));
			let amtHi = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, extVT, dag.GetBitcast(extVT, amt), 8, dag);
			switch (opc)
			{
			case ISD.SHL:
				rLo = dag.GetBitcast(extVT, r);
				rHi = dag.GetNode(ISD.AND, loc, extVT, rLo, dag.GetConstant(0xff00, loc, extVT));
			case ISD.SRL:
				rHi = dag.GetBitcast(extVT, r);
				rLo = dag.GetNode(ISD.AND, loc, extVT, rHi, dag.GetConstant(0x00ff, loc, extVT));
			case ISD.SRA:
				rHi = dag.GetBitcast(extVT, r);
				rLo = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, extVT, rHi, 8, dag);
				rLo = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, extVT, rLo, 8, dag);
			default:
				Runtime.FatalError("Unexpected Shift Op");
			}
			let shiftedLo = dag.GetBitcast(type, dag.GetNode(opc, loc, extVT, rLo, amtLo));
			let shiftedHi = dag.GetBitcast(type, dag.GetNode(opc, loc, extVT, rHi, amtHi));
			// To merge the shifted vectors back together, we select even lanes
			// from ShiftedLo and odd lanes from ShiftedHi.
			let selectMask = dag.GetBitcast(MVT.v64i1, dag.GetConstant(0x5555555555555555, loc, MVT.i64));
			return dag.GetSelect(loc, type, selectMask, shiftedLo, shiftedHi);
		}
		if ((type == MVT.v16i8) || ((type == MVT.v32i8) && subtarget.HasInt256 && !subtarget.HasXOP) || ((type == MVT.v64i8) && subtarget.HasBWI))
		{
			let extVT = MVT.Vector(MVT.i16, numElts / 2);
			SDValue SignBitSelect(MVT selVT, SDValue sel, SDValue v0, SDValue v1)
			{
				var v1;
				var v0;
				var sel;
				if (type.Is512BitVector)
				{
					// On AVX512BW targets we make use of the fact that VSELECT lowers
					// to a masked blend which selects bytes based just on the sign bit
					// extracted to a mask.
					let maskVT = MVT.Vector(MVT.i1, numElts);
					v0 = dag.GetBitcast(type, v0);
					v1 = dag.GetBitcast(type, v1);
					sel = dag.GetBitcast(type, sel);
					sel = dag.GetSetCC(loc, maskVT, dag.GetConstant(0, loc, type), sel, CondCode.SETGT);
					return dag.GetBitcast(selVT, dag.GetSelect(loc, type, sel, v0, v1));
				}
				else if (subtarget.HasSSE41)
				{
					// On SSE41 targets we can use PBLENDVB which selects bytes based just
					// on the sign bit.
					v0 = dag.GetBitcast(type, v0);
					v1 = dag.GetBitcast(type, v1);
					sel = dag.GetBitcast(type, sel);
					return dag.GetBitcast(selVT, dag.GetNode(X86ISD.BLENDV, loc, type, sel, v0, v1));
				}
				// On pre-SSE41 targets we test for the sign bit by comparing to
				// zero - a negative value will set all bits of the lanes to true
				// and VSELECT uses that in its OR(AND(V0,C),AND(V1,~C)) lowering.
				let z = dag.GetConstant(0, loc, selVT);
				let c = dag.GetNode(X86ISD.PCMPGT, loc, selVT, z, sel);
				return dag.GetSelect(loc, selVT, c, v0, v1);
			}
			let knownAmt = dag.ComputeKnownBits(amt).Trunc(3);
			if (knownAmt.IsZero)
				return r;
			let minLZ = knownAmt.CountMinLeadingZeros;
			// Turn 'a' into a mask suitable for VSELECT: a = a << 5;
			// We can safely do this using i16 shifts as we're only interested in
			// the 3 lower bits of each byte. If the amount is even smaller, we can
			// shift the mask further and skip additional incremental shifts.
			amt = dag.GetBitcast(extVT, amt);
			let maskShift = 5 + minLZ;
			amt = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, extVT, amt, (uint64)maskShift, dag);
			amt = dag.GetBitcast(type, amt);
			if ((opc == ISD.SHL) || (opc == ISD.SRL))
			{
				if (minLZ < 1)
				{
					// r = VSELECT(r, shift(r, 4), a);
					let m = dag.GetNode(opc, loc, type, r, dag.GetConstant(4, loc, type));
					r = SignBitSelect(type, amt, m, r);
					// a += a
					amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
				}
				if (minLZ < 2)
				{
					// r = VSELECT(r, shift(r, 2), a);
					let m = dag.GetNode(opc, loc, type, r, dag.GetConstant(2, loc, type));
					r = SignBitSelect(type, amt, m, r);
					// a += a
					amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
				}
				// return VSELECT(r, shift(r, 1), a);
				let m = dag.GetNode(opc, loc, type, r, dag.GetConstant(1, loc, type));
				r = SignBitSelect(type, amt, m, r);
				return r;
			}
			if (opc == ISD.SRA)
			{
				// For SRA we need to unpack each byte to the higher byte of a i16 vector
				// so we can correctly sign extend. We don't care what happens to the
				// lower byte.
				var aLo = GetUnpackl(dag, loc, type, dag.GetUndef(type), amt);
				var aHi = GetUnpackh(dag, loc, type, dag.GetUndef(type), amt);
				var rLo = GetUnpackl(dag, loc, type, dag.GetUndef(type), r);
				var rHi = GetUnpackh(dag, loc, type, dag.GetUndef(type), r);
				aLo = dag.GetBitcast(extVT, aLo);
				aHi = dag.GetBitcast(extVT, aHi);
				rLo = dag.GetBitcast(extVT, rLo);
				rHi = dag.GetBitcast(extVT, rHi);
				SDValue mLo = default;
				SDValue mHi = default;
				if (minLZ < 1)
				{
					// r = VSELECT(r, shift(r, 4), a);
					mLo = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rLo, 4, dag);
					mHi = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rHi, 4, dag);
					rLo = SignBitSelect(extVT, aLo, mLo, rLo);
					rHi = SignBitSelect(extVT, aHi, mHi, rHi);
					// a += a
					aLo = dag.GetNode(ISD.ADD, loc, extVT, aLo, aLo);
					aHi = dag.GetNode(ISD.ADD, loc, extVT, aHi, aHi);
				}
				if (minLZ < 2)
				{
					// r = VSELECT(r, shift(r, 2), a);
					mLo = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rLo, 2, dag);
					mHi = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rHi, 2, dag);
					rLo = SignBitSelect(extVT, aLo, mLo, rLo);
					rHi = SignBitSelect(extVT, aHi, mHi, rHi);
					// a += a
					aLo = dag.GetNode(ISD.ADD, loc, extVT, aLo, aLo);
					aHi = dag.GetNode(ISD.ADD, loc, extVT, aHi, aHi);
				}
				// r = VSELECT(r, shift(r, 1), a);
				mLo = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rLo, 1, dag);
				mHi = GetTargetVShiftByConstNode((.)x86OpcI, loc, extVT, rHi, 1, dag);
				rLo = SignBitSelect(extVT, aLo, mLo, rLo);
				rHi = SignBitSelect(extVT, aHi, mHi, rHi);
				// Logical shift the result back to the lower byte, leaving a zero upper
				// byte meaning that we can safely pack with PACKUSWB.
				rLo = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, extVT, rLo, 8, dag);
				rHi = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, extVT, rHi, 8, dag);
				return dag.GetNode(X86ISD.PACKUS, loc, type, rLo, rHi);
			}
		}
		if (subtarget.HasInt256 && !subtarget.HasXOP && (type == MVT.v16i16))
		{
			let extVT = MVT.v8i32;
			let z = dag.GetConstant(0, loc, type);
			var aLo = GetUnpackl(dag, loc, type, amt, z);
			var aHi = GetUnpackh(dag, loc, type, amt, z);
			var rLo = GetUnpackl(dag, loc, type, z, r);
			var rHi = GetUnpackh(dag, loc, type, z, r);
			aLo = dag.GetBitcast(extVT, aLo);
			aHi = dag.GetBitcast(extVT, aHi);
			rLo = dag.GetBitcast(extVT, rLo);
			rHi = dag.GetBitcast(extVT, rHi);
			var lo = dag.GetNode(opc, loc, extVT, rLo, aLo);
			var hi = dag.GetNode(opc, loc, extVT, rHi, aHi);
			lo = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, extVT, lo, 16, dag);
			hi = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, extVT, hi, 16, dag);
			return dag.GetNode(X86ISD.PACKUS, loc, type, lo, hi);
		}
		if (type == MVT.v8i16)
		{
			// If we have a constant shift amount, the non-SSE41 path is best as
			// avoiding bitcasts make it easier to constant fold and reduce to PBLENDW.
			let useSSE41 = subtarget.HasSSE41 && !SDPattern.IsBuildVectorOfConstants(amt.mNode);
			SDValue SignBitSelect(SDValue sel, SDValue v0, SDValue v1)
			{
				var v1;
				var v0;
				var sel;
				// On SSE41 targets we can use PBLENDVB which selects bytes based just on
				// the sign bit.
				if (useSSE41)
				{
					let extVT = MVT.Vector(MVT.i8, numElts * 2);
					v0 = dag.GetBitcast(extVT, v0);
					v1 = dag.GetBitcast(extVT, v1);
					sel = dag.GetBitcast(extVT, sel);
					return dag.GetBitcast(type, dag.GetNode(X86ISD.BLENDV, loc, extVT, sel, v0, v1));
				}
				// On pre-SSE41 targets we splat the sign bit - a negative value will
				// set all bits of the lanes to true and VSELECT uses that in
				// its OR(AND(V0,C),AND(V1,~C)) lowering.
				let c = GetTargetVShiftByConstNode(X86ISD.VSRAI, loc, type, sel, 15, dag);
				return dag.GetSelect(loc, type, c, v0, v1);
			}
			// Turn 'a' into a mask suitable for VSELECT: a = a << 12;
			if (useSSE41)
			{
				// On SSE41 targets we need to replicate the shift mask in both
				// bytes for PBLENDVB.
				amt = dag.GetNode(ISD.OR, loc, type, GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, type, amt, 4, dag), GetTargetVShiftByConstNode(X86ISD.VSHLI, loc,
					type, amt, 12, dag));
			}
			else
				amt = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, type, amt, 12, dag);
			// r = VSELECT(r, shift(r, 8), a);
			var m = GetTargetVShiftByConstNode((.)x86OpcI, loc, type, r, 8, dag);
			r = SignBitSelect(amt, m, r);
			// a += a
			amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
			// r = VSELECT(r, shift(r, 4), a);
			m = GetTargetVShiftByConstNode((.)x86OpcI, loc, type, r, 4, dag);
			r = SignBitSelect(amt, m, r);
			// a += a
			amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
			// r = VSELECT(r, shift(r, 2), a);
			m = GetTargetVShiftByConstNode((.)x86OpcI, loc, type, r, 2, dag);
			r = SignBitSelect(amt, m, r);
			// a += a
			amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
			// return VSELECT(r, shift(r, 1), a);
			m = GetTargetVShiftByConstNode((.)x86OpcI, loc, type, r, 1, dag);
			r = SignBitSelect(amt, m, r);
			return r;
		}
		// Decompose 256-bit shifts into 128-bit shifts.
		if (type.Is256BitVector)
			return SplitVectorIntBinary(op, dag, loc);
		if ((type == MVT.v32i16) || (type == MVT.v64i8))
			return SplitVectorIntBinary(op, dag, loc);
		return default;
	}
}
