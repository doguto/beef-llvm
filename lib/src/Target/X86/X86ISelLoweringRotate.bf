// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (funnel shifts and rotates)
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
	static SDValue LowerFunnelShift(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		let type = op.SimpleType;
		SDLoc loc = op;
		var op0 = op[0];
		var op1 = op[1];
		var amt = op[2];
		int eltSizeInBits = type.ScalarBits;
		let isFSHR = op.Opcode == ISD.FSHR;
		if (type.IsVector)
		{
			APInt apIntShiftAmt = default;
			let isCstSplat = IsConstantSplat(amt, ref apIntShiftAmt);
			let numElts = type.Count;
			// For non-VLX VBMI2 targets, widen 128/256-bit to 512-bit so
			// the rest of the lowering/isel can select the VBMI2 forms.
			// Only Custom types (v8i16, v4i32, v2i64, v16i16, v8i32, v4i64) can
			// reach LowerFunnelShift with VBMI2 but no VLX, so no type check needed.
			if (subtarget.HasVBMI2 && !subtarget.HasVLX && (eltSizeInBits > 8))
				return GetAVX512Node(isFSHR ? ISD.FSHR : ISD.FSHL, loc, type, SDValue[?](op0, op1, amt), dag, subtarget);
			// fshl(x,y,z) -> unpack(y,x) << (z & (bw-1))) >> bw.
			// fshr(x,y,z) -> unpack(y,x) >> (z & (bw-1))).
			if (isCstSplat)
			{
				// TODO: Can't use generic expansion as UNDEF amt elements can be
				// converted to other values when folded to shift amounts, losing the
				// splat.
				let shiftAmt = apIntShiftAmt.URem((uint64)eltSizeInBits);
				uint64 shXAmt = isFSHR ? ((uint64)eltSizeInBits - shiftAmt) : shiftAmt;
				uint64 shYAmt = isFSHR ? shiftAmt : ((uint64)eltSizeInBits - shiftAmt);
				let wideVT = MVT.Vector(MVT.i16, numElts / 2);
				if ((eltSizeInBits == 8) && (subtarget.HasXOP || (UseVPTERNLOG(subtarget, type) && SupportedVectorShiftWithImm(wideVT, subtarget, ISD.SHL))))
				{
					// For vXi8 cases on Subtargets that can perform VPCMOV/VPTERNLOG
					// bit-select - lower using vXi16 shifts and then perform the bitmask at
					// the original vector width to handle cases where we split.
					let maskX = APInt.HighBitsSet(8, (int)(8 - shXAmt));
					let maskY = APInt.LowBitsSet(8, (int)(8 - shYAmt));
					var shX = dag.GetNode(ISD.SHL, loc, wideVT, dag.GetBitcast(wideVT, op0), dag.GetShiftAmountConstant(shXAmt, wideVT, loc));
					var shY = dag.GetNode(ISD.SRL, loc, wideVT, dag.GetBitcast(wideVT, op1), dag.GetShiftAmountConstant(shYAmt, wideVT, loc));
					shX = dag.GetNode(ISD.AND, loc, type, dag.GetBitcast(type, shX), dag.GetConstant(maskX, loc, type));
					shY = dag.GetNode(ISD.AND, loc, type, dag.GetBitcast(type, shY), dag.GetConstant(maskY, loc, type));
					return dag.GetNode(ISD.OR, loc, type, shX, shY);
				}
				let shX = dag.GetNode(ISD.SHL, loc, type, op0, dag.GetShiftAmountConstant(shXAmt, type, loc));
				let shY = dag.GetNode(ISD.SRL, loc, type, op1, dag.GetShiftAmountConstant(shYAmt, type, loc));
				return dag.GetNode(ISD.OR, loc, type, shX, shY);
			}
			let amtMask = dag.GetConstant((uint64)(eltSizeInBits - 1), loc, type);
			var amtMod = dag.GetNode(ISD.AND, loc, type, amt, amtMask);
			let isCst = SDPattern.IsBuildVectorOfConstants(amtMod.mNode);
			// Constant vXi16 funnel shifts can be efficiently handled by default.
			if (isCst && (eltSizeInBits == 16))
				return default;
			int32 shiftOpc = isFSHR ? ISD.SRL : ISD.SHL;
			let extSVT = MVT.Integer(2 * eltSizeInBits);
			let extVT = MVT.Vector(extSVT, numElts / 2);
			// Split 256-bit integers on XOP/pre-AVX2 targets.
			// Split 512-bit integers on non 512-bit BWI targets.
			if ((type.Is256BitVector && ((subtarget.HasXOP && (eltSizeInBits < 16)) || !subtarget.HasAVX2)) || (type.Is512BitVector && !subtarget.UseBWIRegs &&
				(eltSizeInBits < 32)))
			{
				// Pre-mask the amount modulo using the wider vector.
				op = dag.GetNode(op.Opcode, loc, type, op0, op1, amtMod);
				return SplitVectorOp(op, dag, loc);
			}
			// Attempt to fold scalar shift as unpack(y,x) << zext(splat(z))
			if (SupportedVectorShiftWithBaseAmnt(extVT, subtarget, shiftOpc))
			{
				int scalarAmtIdx = -1;
				let scalarAmt = dag.GetSplatSourceVector(amtMod, out scalarAmtIdx);
				if (scalarAmt.IsValid)
				{
					// Uniform vXi16 funnel shifts can be efficiently handled by default.
					if (eltSizeInBits == 16)
						return default;
					var lo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, op1, op0));
					var hi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, op1, op0));
					lo = GetTargetVShiftNode(shiftOpc, loc, extVT, lo, scalarAmt, scalarAmtIdx, subtarget, dag);
					hi = GetTargetVShiftNode(shiftOpc, loc, extVT, hi, scalarAmt, scalarAmtIdx, subtarget, dag);
					return GetPack(dag, subtarget, loc, type, lo, hi, !isFSHR);
				}
			}
			let wideSVT = MVT.Integer(Math.Min(eltSizeInBits * 2, subtarget.HasBWI ? 16 : 32));
			let wideVT = MVT.Vector(wideSVT, numElts);
			// If per-element shifts are legal, fallback to generic expansion.
			if (SupportedVectorVarShift(type, subtarget, shiftOpc) || subtarget.HasXOP)
				return default;
			// Attempt to fold as:
			// fshl(x,y,z) -> (((aext(x) << bw) | zext(y)) << (z & (bw-1))) >> bw.
			// fshr(x,y,z) -> (((aext(x) << bw) | zext(y)) >> (z & (bw-1))).
			if (SupportedVectorVarShift(wideVT, subtarget, shiftOpc) && SupportedVectorShiftWithImm(wideVT, subtarget, shiftOpc))
			{
				op0 = dag.GetNode(ISD.ANY_EXTEND, loc, wideVT, op0);
				op1 = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, op1);
				amtMod = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, amtMod);
				op0 = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, wideVT, op0, (uint64)eltSizeInBits, dag);
				var res = dag.GetNode(ISD.OR, loc, wideVT, op0, op1);
				res = dag.GetNode(shiftOpc, loc, wideVT, res, amtMod);
				if (!isFSHR)
					res = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, wideVT, res, (uint64)eltSizeInBits, dag);
				return dag.GetNode(ISD.TRUNCATE, loc, type, res);
			}
			// Attempt to fold per-element (ExtVT) shift as unpack(y,x) << zext(z)
			if (((isCst || !subtarget.HasAVX512) && !isFSHR && (eltSizeInBits <= 16)) || SupportedVectorVarShift(extVT, subtarget, shiftOpc))
			{
				let z = dag.GetConstant(0, loc, type);
				let rLo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, op1, op0));
				let rHi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, op1, op0));
				let aLo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, amtMod, z));
				let aHi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, amtMod, z));
				let lo = dag.GetNode(shiftOpc, loc, extVT, rLo, aLo);
				let hi = dag.GetNode(shiftOpc, loc, extVT, rHi, aHi);
				return GetPack(dag, subtarget, loc, type, lo, hi, !isFSHR);
			}
			// Fallback to generic expansion.
			return default;
		}
		// Expand slow SHLD/SHRD cases if we are not optimizing for size.
		let optForSize = dag.ShouldOptForSize;
		let expandFunnel = !optForSize && subtarget.IsSHLDSlow;
		// fshl(x,y,z) -> (((aext(x) << bw) | zext(y)) << (z & (bw-1))) >> bw.
		// fshr(x,y,z) -> (((aext(x) << bw) | zext(y)) >> (z & (bw-1))).
		if (((type == MVT.i8) || (expandFunnel && (type == MVT.i16))) && !(amt.mNode is ConstantSDNode))
		{
			let mask = dag.GetConstant((uint64)(eltSizeInBits - 1), loc, amt.Type);
			let hiShift = dag.GetConstant((uint64)eltSizeInBits, loc, amt.Type);
			op0 = dag.GetAnyExtOrTrunc(op0, loc, MVT.i32);
			op1 = dag.GetZExtOrTrunc(op1, loc, MVT.i32);
			amt = dag.GetNode(ISD.AND, loc, amt.Type, amt, mask);
			var res = dag.GetNode(ISD.SHL, loc, MVT.i32, op0, hiShift);
			res = dag.GetNode(ISD.OR, loc, MVT.i32, res, op1);
			if (isFSHR)
				res = dag.GetNode(ISD.SRL, loc, MVT.i32, res, amt);
			else
			{
				res = dag.GetNode(ISD.SHL, loc, MVT.i32, res, amt);
				res = dag.GetNode(ISD.SRL, loc, MVT.i32, res, hiShift);
			}
			return dag.GetZExtOrTrunc(res, loc, type);
		}
		if ((type == MVT.i8) || expandFunnel)
			return default;
		// i16 needs to modulo the shift amount, but i32/i64 have implicit modulo.
		if (type == MVT.i16)
		{
			amt = dag.GetNode(ISD.AND, loc, amt.Type, amt, dag.GetConstant(15, loc, amt.Type));
			int32 fshOp = isFSHR ? X86ISD.FSHR : X86ISD.FSHL;
			return dag.GetNode(fshOp, loc, type, op0, op1, amt);
		}
		return op;
	}

	static SDValue LowerRotate(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		let type = op.SimpleType;
		SDLoc loc = op;
		var r = op[0];
		var amt = op[1];
		int32 opcode = op.Opcode;
		int eltSizeInBits = type.ScalarBits;
		let numElts = type.Count;
		var isROTL = opcode == ISD.ROTL;
		// Check for constant splat rotation amount.
		APInt cstSplatValue = default;
		let isCstSplat = IsConstantSplat(amt, ref cstSplatValue);
		// Check for splat rotate by zero.
		if (isCstSplat && (cstSplatValue.URem((uint64)eltSizeInBits) == 0))
			return r;
		// AVX512 implicitly uses modulo rotation amounts.
		if ((subtarget.HasVLX || subtarget.HasAVX512) && (32 <= eltSizeInBits))
		{
			// Attempt to rotate by immediate.
			if (isCstSplat)
			{
				int32 rotOpc = isROTL ? X86ISD.VROTLI : X86ISD.VROTRI;
				let rotAmt = cstSplatValue.URem((uint64)eltSizeInBits);
				return dag.GetNode(rotOpc, loc, type, r, dag.GetTargetConstant(rotAmt, loc, MVT.i8));
			}
			// Else, fall-back on VPROLV/VPRORV.
			return op;
		}
		// AVX512 VBMI2 vXi16 - lower to funnel shifts.
		if (subtarget.HasVBMI2 && (16 == eltSizeInBits))
		{
			int32 funnelOpc = isROTL ? ISD.FSHL : ISD.FSHR;
			return dag.GetNode(funnelOpc, loc, type, r, r, amt);
		}
		let z = dag.GetConstant(0, loc, type);
		if (!isROTL)
		{
			// If the ISD::ROTR amount is constant, we're always better converting to
			// ISD::ROTL.
			let negAmt = dag.FoldConstantArithmetic(ISD.SUB, loc, type, SDValue[?](z, amt));
			if (negAmt.IsValid)
				return dag.GetNode(ISD.ROTL, loc, type, r, negAmt);
			// XOP targets always prefers ISD::ROTL.
			if (subtarget.HasXOP)
				return dag.GetNode(ISD.ROTL, loc, type, r, dag.GetNode(ISD.SUB, loc, type, z, amt));
		}
		// Attempt to use GFNI gf2p8affine to rotate vXi8 by an uniform constant.
		if (isCstSplat && subtarget.HasGFNI && (type.Scalar == MVT.i8) && dag.mTLI.IsTypeLegal(type))
		{
			let rotAmt = cstSplatValue.URem((uint64)eltSizeInBits);
			let mask = GetGFNICtrlMask(opcode, dag, loc, type, (int)rotAmt);
			return dag.GetNode(X86ISD.GF2P8AFFINEQB, loc, type, r, mask, dag.GetTargetConstant(0, loc, MVT.i8));
		}
		// Split 256-bit integers on XOP/pre-AVX2 targets.
		if (type.Is256BitVector && (subtarget.HasXOP || !subtarget.HasAVX2))
			return SplitVectorIntBinary(op, dag, loc);
		// XOP has 128-bit vector variable + immediate rotates.
		// +ve/-ve Amt = rotate left/right - just need to handle ISD::ROTL.
		// XOP implicitly uses modulo rotation amounts.
		if (subtarget.HasXOP)
		{
			// Attempt to rotate by immediate.
			if (isCstSplat)
			{
				let rotAmt = cstSplatValue.URem((uint64)eltSizeInBits);
				return dag.GetNode(X86ISD.VROTLI, loc, type, r, dag.GetTargetConstant(rotAmt, loc, MVT.i8));
			}
			// Use general rotate by variable (per-element).
			return op;
		}
		// Rotate by an uniform constant - expand back to shifts.
		// TODO: Can't use generic expansion as UNDEF amt elements can be converted
		// to other values when folded to shift amounts, losing the splat.
		if (isCstSplat)
		{
			let rotAmt = cstSplatValue.URem((uint64)eltSizeInBits);
			uint64 shlAmt = isROTL ? rotAmt : ((uint64)eltSizeInBits - rotAmt);
			uint64 srlAmt = isROTL ? ((uint64)eltSizeInBits - rotAmt) : rotAmt;
			let shl = dag.GetNode(ISD.SHL, loc, type, r, dag.GetShiftAmountConstant(shlAmt, type, loc));
			let srl = dag.GetNode(ISD.SRL, loc, type, r, dag.GetShiftAmountConstant(srlAmt, type, loc));
			return dag.GetNode(ISD.OR, loc, type, shl, srl);
		}
		// Split 512-bit integers on non 512-bit BWI targets.
		if (type.Is512BitVector && !subtarget.UseBWIRegs)
			return SplitVectorIntBinary(op, dag, loc);
		let extSVT = MVT.Integer(2 * eltSizeInBits);
		let extVT = MVT.Vector(extSVT, numElts / 2);
		let amtMask = dag.GetConstant((uint64)(eltSizeInBits - 1), loc, type);
		let amtMod = dag.GetNode(ISD.AND, loc, type, amt, amtMask);
		// Attempt to fold as unpack(x,x) << zext(splat(y)):
		// rotl(x,y) -> (unpack(x,x) << (y & (bw-1))) >> bw.
		// rotr(x,y) -> (unpack(x,x) >> (y & (bw-1))).
		if ((eltSizeInBits == 8) || (eltSizeInBits == 16) || (eltSizeInBits == 32))
		{
			int baseRotAmtIdx = -1;
			let baseRotAmt = dag.GetSplatSourceVector(amtMod, out baseRotAmtIdx);
			if (baseRotAmt.IsValid)
			{
				if ((eltSizeInBits == 16) && subtarget.HasSSE41)
				{
					int32 funnelOpc = isROTL ? ISD.FSHL : ISD.FSHR;
					return dag.GetNode(funnelOpc, loc, type, r, r, amt);
				}
				int32 shiftX86Opc = isROTL ? X86ISD.VSHLI : X86ISD.VSRLI;
				var lo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, r, r));
				var hi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, r, r));
				lo = GetTargetVShiftNode(shiftX86Opc, loc, extVT, lo, baseRotAmt, baseRotAmtIdx, subtarget, dag);
				hi = GetTargetVShiftNode(shiftX86Opc, loc, extVT, hi, baseRotAmt, baseRotAmtIdx, subtarget, dag);
				return GetPack(dag, subtarget, loc, type, lo, hi, isROTL);
			}
		}
		let constantAmt = SDPattern.IsBuildVectorOfConstants(amt.mNode);
		int32 shiftOpc = isROTL ? ISD.SHL : ISD.SRL;
		// Attempt to fold as unpack(x,x) << zext(y):
		// rotl(x,y) -> (unpack(x,x) << (y & (bw-1))) >> bw.
		// rotr(x,y) -> (unpack(x,x) >> (y & (bw-1))).
		// Const vXi16/vXi32 are excluded in favor of MUL-based lowering.
		if (!(constantAmt && (eltSizeInBits != 8)) && !SupportedVectorVarShift(type, subtarget, shiftOpc) &&
			(constantAmt || SupportedVectorVarShift(extVT, subtarget, shiftOpc)))
		{
			let rLo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, r, r));
			let rHi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, r, r));
			let aLo = dag.GetBitcast(extVT, GetUnpackl(dag, loc, type, amtMod, z));
			let aHi = dag.GetBitcast(extVT, GetUnpackh(dag, loc, type, amtMod, z));
			let lo = dag.GetNode(shiftOpc, loc, extVT, rLo, aLo);
			let hi = dag.GetNode(shiftOpc, loc, extVT, rHi, aHi);
			return GetPack(dag, subtarget, loc, type, lo, hi, isROTL);
		}
		// v16i8/v32i8/v64i8: Split rotation into rot4/rot2/rot1 stages and select by
		// the amount bit.
		// TODO: We're doing nothing here that we couldn't do for funnel shifts.
		if (eltSizeInBits == 8)
		{
			let wideVT = MVT.Vector(subtarget.HasBWI ? MVT.i16 : MVT.i32, numElts);
			// Attempt to fold as:
			// rotl(x,y) -> (((aext(x) << bw) | zext(x)) << (y & (bw-1))) >> bw.
			// rotr(x,y) -> (((aext(x) << bw) | zext(x)) >> (y & (bw-1))).
			if (SupportedVectorVarShift(wideVT, subtarget, shiftOpc) && SupportedVectorShiftWithImm(wideVT, subtarget, shiftOpc))
			{
				// If we're rotating by constant, just use default promotion.
				if (constantAmt)
					return default;
				// See if we can perform this by widening to vXi16 or vXi32.
				r = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, r);
				r = dag.GetNode(ISD.OR, loc, wideVT, r, GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, wideVT, r, 8, dag));
				amt = dag.GetNode(ISD.ZERO_EXTEND, loc, wideVT, amtMod);
				r = dag.GetNode(shiftOpc, loc, wideVT, r, amt);
				if (isROTL)
					r = GetTargetVShiftByConstNode(X86ISD.VSRLI, loc, wideVT, r, 8, dag);
				return dag.GetNode(ISD.TRUNCATE, loc, type, r);
			}
			// We don't need ModuloAmt here as we just peek at individual bits.
			SDValue SignBitSelect(MVT selVT, SDValue sel, SDValue v0, SDValue v1)
			{
				var v1;
				var v0;
				var sel;
				if (subtarget.HasSSE41)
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
			// ISD::ROTR is currently only profitable on AVX512 targets with VPTERNLOG.
			if (!isROTL && !UseVPTERNLOG(subtarget, type))
			{
				amt = dag.GetNode(ISD.SUB, loc, type, z, amt);
				isROTL = true;
			}
			int32 shiftLHS = isROTL ? ISD.SHL : ISD.SRL;
			int32 shiftRHS = isROTL ? ISD.SRL : ISD.SHL;
			// Turn 'a' into a mask suitable for VSELECT: a = a << 5;
			// We can safely do this using i16 shifts as we're only interested in
			// the 3 lower bits of each byte.
			amt = dag.GetBitcast(extVT, amt);
			amt = dag.GetNode(ISD.SHL, loc, extVT, amt, dag.GetConstant(5, loc, extVT));
			amt = dag.GetBitcast(type, amt);
			// r = VSELECT(r, rot(r, 4), a);
			SDValue m = default;
			m = dag.GetNode(ISD.OR, loc, type, dag.GetNode(shiftLHS, loc, type, r, dag.GetConstant(4, loc, type)), dag.GetNode(shiftRHS, loc, type, r,
				dag.GetConstant(4, loc, type)));
			r = SignBitSelect(type, amt, m, r);
			// a += a
			amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
			// r = VSELECT(r, rot(r, 2), a);
			m = dag.GetNode(ISD.OR, loc, type, dag.GetNode(shiftLHS, loc, type, r, dag.GetConstant(2, loc, type)), dag.GetNode(shiftRHS, loc, type, r,
				dag.GetConstant(6, loc, type)));
			r = SignBitSelect(type, amt, m, r);
			// a += a
			amt = dag.GetNode(ISD.ADD, loc, type, amt, amt);
			// return VSELECT(r, rot(r, 1), a);
			m = dag.GetNode(ISD.OR, loc, type, dag.GetNode(shiftLHS, loc, type, r, dag.GetConstant(1, loc, type)), dag.GetNode(shiftRHS, loc, type, r,
				dag.GetConstant(7, loc, type)));
			return SignBitSelect(type, amt, m, r);
		}
		let isSplatAmt = dag.IsSplatValue(amt);
		let legalVarShifts = SupportedVectorVarShift(type, subtarget, ISD.SHL) && SupportedVectorVarShift(type, subtarget, ISD.SRL);
		// Fallback for splats + all supported variable shifts.
		// Fallback for non-constants AVX2 vXi16 as well.
		if (isSplatAmt || legalVarShifts || (subtarget.HasAVX2 && !constantAmt))
		{
			amt = dag.GetNode(ISD.AND, loc, type, amt, amtMask);
			var amtR = dag.GetConstant((uint64)eltSizeInBits, loc, type);
			amtR = dag.GetNode(ISD.SUB, loc, type, amtR, amt);
			let shl = dag.GetNode(isROTL ? ISD.SHL : ISD.SRL, loc, type, r, amt);
			let srl = dag.GetNode(isROTL ? ISD.SRL : ISD.SHL, loc, type, r, amtR);
			return dag.GetNode(ISD.OR, loc, type, shl, srl);
		}
		// Everything below assumes ISD::ROTL.
		if (!isROTL)
		{
			amt = dag.GetNode(ISD.SUB, loc, type, z, amt);
			isROTL = true;
		}
		// ISD::ROT* uses modulo rotate amounts.
		amt = dag.GetNode(ISD.AND, loc, type, amt, amtMask);
		// As with shifts, attempt to convert the rotation amount to a multiplication
		// factor, fallback to general expansion.
		let scale = ConvertShiftLeftToScale(amt, loc, subtarget, dag);
		if (!scale.IsValid)
			return default;
		// v8i16/v16i16: perform unsigned multiply hi/lo and OR the results.
		if (eltSizeInBits == 16)
		{
			let lo = dag.GetNode(ISD.MUL, loc, type, r, scale);
			let hi = dag.GetNode(ISD.MULHU, loc, type, r, scale);
			return dag.GetNode(ISD.OR, loc, type, lo, hi);
		}
		// v4i32: make use of the PMULUDQ instruction to multiply 2 lanes of v4i32
		// to v2i64 results at a time. The upper 32-bits contain the wrapped bits
		// that can then be OR'd with the lower 32-bits.
		const int32[?] oddMask = .(1, 1, 3, 3);
		let r13 = dag.GetVectorShuffle(type, loc, r, r, oddMask);
		let scale13 = dag.GetVectorShuffle(type, loc, scale, scale, oddMask);
		var res02 = dag.GetNode(X86ISD.PMULUDQ, loc, MVT.v2i64, dag.GetBitcast(MVT.v2i64, r), dag.GetBitcast(MVT.v2i64, scale));
		var res13 = dag.GetNode(X86ISD.PMULUDQ, loc, MVT.v2i64, dag.GetBitcast(MVT.v2i64, r13), dag.GetBitcast(MVT.v2i64, scale13));
		res02 = dag.GetBitcast(type, res02);
		res13 = dag.GetBitcast(type, res13);
		return dag.GetNode(ISD.OR, loc, type, dag.GetVectorShuffle(type, loc, res02, res13, int32[?](0, 4, 2, 6)), dag.GetVectorShuffle(type, loc, res02, res13,
			int32[?](1, 5, 3, 7)));
	}
}
