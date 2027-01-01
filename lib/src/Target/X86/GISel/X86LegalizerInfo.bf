// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/GISel/X86LegalizerInfo.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.Target;

/// Which generic instructions x86 has for which types.
class X86LegalizerInfo : LegalizerInfo
{
	readonly X86Subtarget mSubtarget;

	static bool IsOneOf(LLT type, params Span<LLT> types) 
	{
		for (let each in types)
		{
			if (each == type)
				return true;
		}
		return false;
	}

	static bool IsPair(LLT a, LLT b, params Span<LLT> types)
	{
		for (int i = 0; i < types.Length; i += 2)
		{
			if ((types[i] == a) && (types[i + 1] == b))
				return true;
		}
		return false;
	}

	public this(X86Subtarget sti)
	{
		mSubtarget = sti;
		let is64Bit = sti.Is64Bit;
		let hasCMOV = sti.CanUseCMOV;
		let hasSSE1 = sti.HasSSE1;
		let hasSSE2 = sti.HasSSE2;
		let hasSSE41 = sti.HasSSE41;
		let hasAVX = sti.HasAVX;
		let hasAVX2 = sti.HasAVX2;
		let hasAVX512 = sti.HasAVX512;
		let hasVLX = sti.HasVLX;
		let hasDQI = sti.HasAVX512 && sti.HasDQI;
		let hasBWI = sti.HasAVX512 && sti.HasBWI;
		let useX87 = !sti.UseSoftFloat && sti.HasX87;
		let hasPOPCNT = sti.HasPOPCNT;
		let hasLZCNT = sti.HasLZCNT;
		let hasBMI = sti.HasBMI;
		let p0 = LLT.Pointer(0, sti.IsTarget64BitLP64 ? 64 : 32);
		let s1 = LLT.Scalar(1);
		let s8 = LLT.Scalar(8);
		let s16 = LLT.Scalar(16);
		let s32 = LLT.Scalar(32);
		let s64 = LLT.Scalar(64);
		let s80 = LLT.Scalar(80);
		let s128 = LLT.Scalar(128);
		let sMaxScalar = sti.Is64Bit ? s64 : s32;
		let v2s32 = LLT.Vector(2, 32);
		let v4s8 = LLT.Vector(4, 8);
		let v16s8 = LLT.Vector(16, 8);
		let v8s16 = LLT.Vector(8, 16);
		let v4s32 = LLT.Vector(4, 32);
		let v2s64 = LLT.Vector(2, 64);
		let v2p0 = LLT.Vector(2, p0);
		let v32s8 = LLT.Vector(32, 8);
		let v16s16 = LLT.Vector(16, 16);
		let v8s32 = LLT.Vector(8, 32);
		let v4s64 = LLT.Vector(4, 64);
		let v4p0 = LLT.Vector(4, p0);
		let v64s8 = LLT.Vector(64, 8);
		let v32s16 = LLT.Vector(32, 16);
		let v16s32 = LLT.Vector(16, 32);
		let v8s64 = LLT.Vector(8, 64);
		let s8MaxVector = hasAVX512 ? v64s8 : (hasAVX ? v32s8 : v16s8);
		let s16MaxVector = hasAVX512 ? v32s16 : (hasAVX ? v16s16 : v8s16);
		let s32MaxVector = hasAVX512 ? v16s32 : (hasAVX ? v8s32 : v4s32);
		let s64MaxVector = hasAVX512 ? v8s64 : (hasAVX ? v4s64 : v2s64);
		// todo: AVX512 bool vector predicate types
		// implicit/constants
		// 32/64-bits needs support for s64/s128 to handle cases:
		// s64 = EXTEND (G_IMPLICIT_DEF s32) -> s64 = G_IMPLICIT_DEF
		// s128 = EXTEND (G_IMPLICIT_DEF s32/s64) -> s128 = G_IMPLICIT_DEF
		Rules(TargetOpcode.G_IMPLICIT_DEF, TargetOpcode.G_PHI, TargetOpcode.G_FREEZE, TargetOpcode.G_CONSTANT_FOLD_BARRIER)
			.LegalFor(p0, s1, s8, s16, s32, s64).LegalFor(useX87, s80).LegalFor(is64Bit, s128).LegalFor(hasSSE2, v16s8, v8s16, v4s32, v2s64)
			.LegalFor(hasAVX, v32s8, v16s16, v8s32, v4s64).LegalFor(hasAVX512, v64s8, v32s16, v16s32, v8s64).WidenScalarOrEltToNextPow2(0, 8)
			.ClampScalarOrElt(0, s8, sMaxScalar).MoreElementsToNextPow2(0).ClampMinNumElements(0, s8, 16).ClampMinNumElements(0, s16, 8)
			.ClampMinNumElements(0, s32, 4).ClampMinNumElements(0, s64, 2).ClampMaxNumElements(0, s8, hasAVX512 ? 64 : (hasAVX ? 32 : 16))
			.ClampMaxNumElements(0, s16, hasAVX512 ? 32 : (hasAVX ? 16 : 8)).ClampMaxNumElements(0, s32, hasAVX512 ? 16 : (hasAVX ? 8 : 4))
			.ClampMaxNumElements(0, s64, hasAVX512 ? 8 : (hasAVX ? 4 : 2)).ClampMaxNumElements(0, p0, is64Bit ? s64MaxVector.Count : s32MaxVector.Count)
			.ScalarizeIfEltWiderThan(0, 64);
		Rules(TargetOpcode.G_CONSTANT).LegalFor(p0, s8, s16, s32).LegalFor(is64Bit, s64).WidenScalarToNextPow2(0, 8).ClampScalar(0, s8, sMaxScalar);
		Rules(TargetOpcode.G_LROUND, TargetOpcode.G_LLROUND).WidenScalarIfType(1, s16, s32).Libcall();
		Rules(TargetOpcode.G_FCOS, TargetOpcode.G_FCOSH, TargetOpcode.G_FACOS, TargetOpcode.G_FSIN, TargetOpcode.G_FSINH, TargetOpcode.G_FASIN, TargetOpcode.G_FTAN, TargetOpcode.G_FTANH, TargetOpcode.G_FATAN, TargetOpcode.G_FATAN2, TargetOpcode.G_FPOW, TargetOpcode.G_FEXP, TargetOpcode.G_FEXP2, TargetOpcode.G_FEXP10, TargetOpcode.G_FLOG, TargetOpcode.G_FLOG2, TargetOpcode.G_FLOG10, TargetOpcode.G_FPOWI, TargetOpcode.G_FSINCOS, TargetOpcode.G_FCEIL, TargetOpcode.G_FFLOOR)
			.Libcall();
		Rules(TargetOpcode.G_FSQRT).LegalFor(hasSSE1 || useX87, s32).LegalFor(hasSSE2 || useX87, s64).LegalFor(useX87, s80);
		Rules(TargetOpcode.G_GET_ROUNDING, TargetOpcode.G_SET_ROUNDING).CustomFor(s32);
		// merge/unmerge
		for (let op in int[2](TargetOpcode.G_MERGE_VALUES, TargetOpcode.G_UNMERGE_VALUES))
		{
			int bigTyIdx = (op == TargetOpcode.G_MERGE_VALUES) ? 0 : 1;
			int litTyIdx = (op == TargetOpcode.G_MERGE_VALUES) ? 1 : 0;
			Rules(op).WidenScalarToNextPow2(litTyIdx, 8).WidenScalarToNextPow2(bigTyIdx, 16).MinScalar(litTyIdx, s8).MinScalar(bigTyIdx,
				s32).LegalIf(new [=] (q) =>
			{
				switch (q.mTypes[bigTyIdx].Bits)
				{
				case 16, 32, 64, 128, 256, 512:
					break;
				default:
					return false;
				}
				switch (q.mTypes[litTyIdx].Bits)
				{
				case 8, 16, 32, 64, 128, 256:
					return true;
				default:
					return false;
				}
			});
		}
		Rules(TargetOpcode.G_UMIN, TargetOpcode.G_UMAX, TargetOpcode.G_SMIN, TargetOpcode.G_SMAX).WidenScalarToNextPow2(0, 32).Lower();
		// integer addition/subtraction
		Rules(TargetOpcode.G_ADD, TargetOpcode.G_SUB).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64).LegalFor(hasSSE2, v16s8, v8s16, v4s32, v2s64)
			.LegalFor(hasAVX2, v32s8, v16s16, v8s32, v4s64).LegalFor(hasAVX512, v16s32, v8s64).LegalFor(hasBWI, v64s8, v32s16).ClampMinNumElements(0, s8, 16)
			.ClampMinNumElements(0, s16, 8).ClampMinNumElements(0, s32, 4).ClampMinNumElements(0, s64, 2)
			.ClampMaxNumElements(0, s8, hasBWI ? 64 : (hasAVX2 ? 32 : 16)).ClampMaxNumElements(0, s16, hasBWI ? 32 : (hasAVX2 ? 16 : 8))
			.ClampMaxNumElements(0, s32, hasAVX512 ? 16 : (hasAVX2 ? 8 : 4)).ClampMaxNumElements(0, s64, hasAVX512 ? 8 : (hasAVX2 ? 4 : 2))
			.WidenScalarToNextPow2(0, 32).ClampScalar(0, s8, sMaxScalar).Scalarize(0);
		Rules(TargetOpcode.G_UADDE, TargetOpcode.G_UADDO, TargetOpcode.G_USUBE, TargetOpcode.G_USUBO).LegalForPairs(s8, s8, s16, s8, s32, s8)
			.LegalForPairs(is64Bit, s64, s8).WidenScalarToNextPow2(0, 32).ClampScalar(0, s8, sMaxScalar).ClampScalar(1, s8, s8).Scalarize(0);
		// integer multiply
		Rules(TargetOpcode.G_MUL).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64).LegalFor(hasSSE2, v8s16).LegalFor(hasSSE41, v4s32)
			.LegalFor(hasAVX2, v16s16, v8s32).LegalFor(hasAVX512, v16s32).LegalFor(hasDQI, v8s64).LegalFor(hasDQI && hasVLX, v2s64, v4s64)
			.LegalFor(hasBWI, v32s16).ClampMinNumElements(0, s16, 8).ClampMinNumElements(0, s32, 4).ClampMinNumElements(0, s64, hasVLX ? 2 : 8)
			.ClampMaxNumElements(0, s16, hasBWI ? 32 : (hasAVX2 ? 16 : 8)).ClampMaxNumElements(0, s32, hasAVX512 ? 16 : (hasAVX2 ? 8 : 4))
			.ClampMaxNumElements(0, s64, 8).WidenScalarToNextPow2(0, 32).ClampScalar(0, s8, sMaxScalar).Scalarize(0);
		Rules(TargetOpcode.G_SMULH, TargetOpcode.G_UMULH).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64).WidenScalarToNextPow2(0, 32)
			.ClampScalar(0, s8, sMaxScalar).Scalarize(0);
		// integer divisions
		Rules(TargetOpcode.G_SDIV, TargetOpcode.G_SREM, TargetOpcode.G_UDIV, TargetOpcode.G_UREM).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64)
			.LibcallFor(s64).ClampScalar(0, s8, sMaxScalar);
		// integer shifts
		Rules(TargetOpcode.G_SHL, TargetOpcode.G_LSHR, TargetOpcode.G_ASHR).LegalForPairs(s8, s8, s16, s8, s32, s8).LegalForPairs(is64Bit, s64, s8)
			.ClampScalar(0, s8, sMaxScalar).ClampScalar(1, s8, s8);
		// integer logic
		Rules(TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64)
			.LegalFor(hasSSE2, v16s8, v8s16, v4s32, v2s64).LegalFor(hasAVX, v32s8, v16s16, v8s32, v4s64).LegalFor(hasAVX512, v64s8, v32s16, v16s32, v8s64)
			.ClampMinNumElements(0, s8, 16).ClampMinNumElements(0, s16, 8).ClampMinNumElements(0, s32, 4).ClampMinNumElements(0, s64, 2)
			.ClampMaxNumElements(0, s8, hasAVX512 ? 64 : (hasAVX ? 32 : 16)).ClampMaxNumElements(0, s16, hasAVX512 ? 32 : (hasAVX ? 16 : 8))
			.ClampMaxNumElements(0, s32, hasAVX512 ? 16 : (hasAVX ? 8 : 4)).ClampMaxNumElements(0, s64, hasAVX512 ? 8 : (hasAVX ? 4 : 2))
			.WidenScalarToNextPow2(0, 32).ClampScalar(0, s8, sMaxScalar).Scalarize(0);
		// integer comparison
		let intTypes32 = scope LLT[](s8, s16, s32, p0);
		let intTypes64 = scope LLT[](s8, s16, s32, s64, p0);
		Rules(TargetOpcode.G_ICMP).LegalForCartesianProduct(scope LLT[](s8), is64Bit ? intTypes64 : intTypes32).ClampScalar(0, s8, s8)
			.WidenScalarToNextPow2(1, 8).ClampScalar(1, s8, sMaxScalar);
		// bswap
		Rules(TargetOpcode.G_BSWAP).LegalFor(s32).LegalFor(is64Bit, s64).WidenScalarToNextPow2(0, 32).ClampScalar(0, s32, sMaxScalar);
		// popcount
		Rules(TargetOpcode.G_CTPOP).LegalForPairs(hasPOPCNT, s16, s16, s32, s32).LegalForPairs(hasPOPCNT && is64Bit, s64, s64).WidenScalarToNextPow2(1, 16)
			.ClampScalar(1, s16, sMaxScalar).ScalarSameSizeAs(0, 1);
		// count leading zeros (LZCNT)
		Rules(TargetOpcode.G_CTLZ).LegalForPairs(hasLZCNT, s16, s16, s32, s32).LegalForPairs(hasLZCNT && is64Bit, s64, s64).WidenScalarToNextPow2(1, 16)
			.ClampScalar(1, s16, sMaxScalar).ScalarSameSizeAs(0, 1);
		// count trailing zeros
		Rules(TargetOpcode.G_CTTZ_ZERO_UNDEF).LegalForPairs(s16, s16, s32, s32).LegalForPairs(is64Bit, s64, s64).WidenScalarToNextPow2(1, 16)
			.ClampScalar(1, s16, sMaxScalar).ScalarSameSizeAs(0, 1);
		Rules(TargetOpcode.G_CTTZ).LegalForPairs(hasBMI, s16, s16, s32, s32).LegalForPairs(hasBMI && is64Bit, s64, s64).WidenScalarToNextPow2(1, 16)
			.ClampScalar(1, s16, sMaxScalar).ScalarSameSizeAs(0, 1);
		Rules(TargetOpcode.G_BRCOND).LegalFor(s1);
		// pointer handling
		let ptrTypes32 = scope LLT[](s1, s8, s16, s32);
		let ptrTypes64 = scope LLT[](s1, s8, s16, s32, s64);
		Rules(TargetOpcode.G_PTRTOINT).LegalForCartesianProduct(is64Bit ? ptrTypes64 : ptrTypes32, scope LLT[](p0)).MaxScalar(0, sMaxScalar)
			.WidenScalarToNextPow2(0, 8);
		Rules(TargetOpcode.G_INTTOPTR).LegalForPairs(p0, sMaxScalar);
		Rules(TargetOpcode.G_CONSTANT_POOL).LegalFor(p0);
		Rules(TargetOpcode.G_PTR_ADD).LegalForPairs(p0, s32).LegalForPairs(is64Bit, p0, s64).WidenScalarToNextPow2(1, 32).ClampScalar(1, s32, sMaxScalar);
		Rules(TargetOpcode.G_FRAME_INDEX, TargetOpcode.G_GLOBAL_VALUE).LegalFor(p0);
		// load/store: add more corner cases
		for (let op in int[2](TargetOpcode.G_LOAD, TargetOpcode.G_STORE))
		{
			let action = Rules(op);
			action.LegalForTypesWithMemDesc(s8, p0, s8, s16, p0, s16, s32, p0, s32, s80, p0, s80, p0, p0, p0, v4s8, p0, v4s8);
			if (is64Bit)
				action.LegalForTypesWithMemDesc(s64, p0, s64, v2s32, p0, v2s32);
			if (hasSSE1)
				action.LegalForTypesWithMemDesc(v4s32, p0, v4s32);
			if (hasSSE2)
			{
				action.LegalForTypesWithMemDesc(v16s8, p0, v16s8, v8s16, p0, v8s16, v2s64, p0, v2s64, v2p0, p0, v2p0);
			}
			if (hasAVX)
			{
				action.LegalForTypesWithMemDesc(v32s8, p0, v32s8, v16s16, p0, v16s16, v8s32, p0, v8s32, v4s64, p0,
					v4s64, v4p0, p0, v4p0);
			}
			if (hasAVX512)
			{
				action.LegalForTypesWithMemDesc(v64s8, p0, v64s8, v32s16, p0, v32s16, v16s32, p0, v16s32, v8s64, p0,
					v8s64);
			}
			// X86 supports extending loads but not stores for GPRs
			if (op == TargetOpcode.G_LOAD)
			{
				action.LegalForTypesWithMemDesc(s8, p0, s1, s16, p0, s8, s32, p0, s8, s32, p0, s16);
				if (is64Bit)
					action.LegalForTypesWithMemDesc(s64, p0, s8, s64, p0, s16, s64, p0, s32);
			}
			else
				action.CustomIf(new [=] (query) => query.mTypes[0] != query.mMMODescrs[0].mMemoryTy);
			action.WidenScalarToNextPow2(0, 8).ClampScalar(0, s8, sMaxScalar).Scalarize(0);
		}
		for (let op in int[2](TargetOpcode.G_SEXTLOAD, TargetOpcode.G_ZEXTLOAD))
		{
			let action = Rules(op);
			action.LegalForTypesWithMemDesc(s16, p0, s8, s32, p0, s8, s32, p0, s16);
			if (is64Bit)
				action.LegalForTypesWithMemDesc(s64, p0, s8, s64, p0, s16, s64, p0, s32);
			// TODO - SSE41/AVX2/AVX512F/AVX512BW vector extensions
		}
		// sext, zext, and anyext
		Rules(TargetOpcode.G_ANYEXT).LegalFor(s8, s16, s32, s128).LegalFor(is64Bit, s64).WidenScalarToNextPow2(0, 8).ClampScalar(0, s8, sMaxScalar)
			.WidenScalarToNextPow2(1, 8).ClampScalar(1, s8, sMaxScalar).Scalarize(0);
		Rules(TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT).LegalFor(s8, s16, s32).LegalFor(is64Bit, s64).WidenScalarToNextPow2(0, 8)
			.ClampScalar(0, s8, sMaxScalar).WidenScalarToNextPow2(1, 8).ClampScalar(1, s8, sMaxScalar).Scalarize(0);
		Rules(TargetOpcode.G_SEXT_INREG).Lower();
		// fp constants
		Rules(TargetOpcode.G_FCONSTANT).LegalFor(s32, s64).LegalFor(useX87, s80);
		// fp arithmetic
		Rules(TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV).LegalFor(s32, s64).LegalFor(hasSSE1, v4s32)
			.LegalFor(hasSSE2, v2s64).LegalFor(hasAVX, v8s32, v4s64).LegalFor(hasAVX512, v16s32, v8s64).LegalFor(useX87, s80);
		Rules(TargetOpcode.G_FABS).LegalFor(useX87, s80).LegalFor(useX87 && !is64Bit, s64).Lower();
		// fp comparison
		Rules(TargetOpcode.G_FCMP).LegalFor(hasSSE1 || useX87, s8, s32).LegalFor(hasSSE2 || useX87, s8, s64).LegalFor(useX87, s8, s80).ClampScalar(0, s8, s8)
			.ClampScalar(1, s32, hasSSE2 ? s64 : s32).WidenScalarToNextPow2(1);
		// fp conversions
		Rules(TargetOpcode.G_FPEXT).LegalForPairs(hasSSE2, s64, s32).LegalForPairs(hasAVX, v4s64, v4s32).LegalForPairs(hasAVX512, v8s64, v8s32).Libcall();
		Rules(TargetOpcode.G_FPTRUNC).LegalForPairs(hasSSE2, s32, s64).LegalForPairs(hasAVX, v4s32, v4s64).LegalForPairs(hasAVX512, v8s32, v8s64);
		Rules(TargetOpcode.G_SITOFP).LegalForPairs(hasSSE1, s32, s32).LegalForPairs(hasSSE1 && is64Bit, s32, s64).LegalForPairs(hasSSE2, s64, s32)
			.LegalForPairs(hasSSE2 && is64Bit, s64, s64).ClampScalar(1, (useX87 && !hasSSE1) ? s16 : s32, sMaxScalar).WidenScalarToNextPow2(1)
			.CustomForCartesianProduct(useX87, scope LLT[](s32, s64, s80), scope LLT[](s16, s32, s64)).ClampScalar(0, s32, hasSSE2 ? s64 : s32)
			.WidenScalarToNextPow2(0);
		Rules(TargetOpcode.G_FPTOSI).LegalForPairs(hasSSE1, s32, s32).LegalForPairs(hasSSE1 && is64Bit, s64, s32).LegalForPairs(hasSSE2, s32, s64)
			.LegalForPairs(hasSSE2 && is64Bit, s64, s64).ClampScalar(0, (useX87 && !hasSSE1) ? s16 : s32, sMaxScalar).WidenScalarToNextPow2(0)
			.CustomForCartesianProduct(useX87, scope LLT[](s16, s32, s64), scope LLT[](s32, s64, s80)).ClampScalar(1, s32, hasSSE2 ? s64 : s32)
			.WidenScalarToNextPow2(1);
		// For G_UITOFP and G_FPTOUI without AVX512, we have to custom legalize types
		// <= s32 manually. Otherwise, in custom handler there is no way to
		// understand whether s32 is an original type and we need to promote it to
		// s64 or s32 is obtained after widening and we shouldn't widen it to s64.
		// For AVX512 we simply widen types as there is direct mapping from opcodes
		// to asm instructions.
		Rules(TargetOpcode.G_UITOFP).LegalForPairs(hasAVX512, s32, s32, s32, s64, s64, s32, s64, s64)
			.CustomIf(new [=] (query) => !hasAVX512 && ((hasSSE1 && (query.mTypes[0] == s32)) || (hasSSE2 && (query.mTypes[0] == s64))) && query.mTypes[1].IsScalar && (query.mTypes[1].Bits < (is64Bit ? 64 : 32)))
			.LowerIf(new [=] (query) => !hasAVX512 && ((hasSSE1 && (query.mTypes[0] == s32)) || (hasSSE2 && (query.mTypes[0] == s64))) && (is64Bit && (query.mTypes[1] == s64)))
			.ClampScalar(0, s32, hasSSE2 ? s64 : s32).WidenScalarToNextPow2(0).ClampScalar(1, s32, sMaxScalar).WidenScalarToNextPow2(1);
		Rules(TargetOpcode.G_FPTOUI).LegalForPairs(hasAVX512, s32, s32, s32, s64, s64, s32, s64, s64)
			.CustomIf(new [=] (query) => !hasAVX512 && ((hasSSE1 && (query.mTypes[1] == s32)) || (hasSSE2 && (query.mTypes[1] == s64))) && query.mTypes[0].IsScalar && (query.mTypes[0].Bits < (is64Bit ? 64 : 32)))
			.LowerIf(new [=] (query) => !hasAVX512 && ((hasSSE1 && (query.mTypes[1] == s32)) || (hasSSE2 && (query.mTypes[1] == s64))) && (is64Bit && (query.mTypes[0] == s64)))
			.ClampScalar(0, s32, sMaxScalar).WidenScalarToNextPow2(0).ClampScalar(1, s32, hasSSE2 ? s64 : s32).WidenScalarToNextPow2(1);
		// vector ops
		Rules(TargetOpcode.G_BUILD_VECTOR)
			// With AVX512 everything goes here: the predicate for it is never called upstream.
			.CustomIf(new [=] (query) => (hasSSE1 && IsOneOf(query.mTypes[0], v4s32)) || (hasSSE2 && IsOneOf(query.mTypes[0], v2s64, v8s16, v16s8)) || (hasAVX && IsOneOf(query.mTypes[0], v4s64, v8s32, v16s16, v32s8)) || hasAVX512)
			.ClampNumElements(0, v16s8, s8MaxVector).ClampNumElements(0, v8s16, s16MaxVector).ClampNumElements(0, v4s32, s32MaxVector)
			.ClampNumElements(0, v2s64, s64MaxVector).MoreElementsToNextPow2(0);
		Rules(TargetOpcode.G_EXTRACT, TargetOpcode.G_INSERT).LegalIf(new [=] (query) =>
		{
			int subIdx = (query.mOpcode == TargetOpcode.G_EXTRACT) ? 0 : 1;
			int fullIdx = (query.mOpcode == TargetOpcode.G_EXTRACT) ? 1 : 0;
			return (hasAVX && IsPair(query.mTypes[subIdx], query.mTypes[fullIdx], v16s8, v32s8, v8s16, v16s16, v4s32, v8s32, v2s64, v4s64)) ||
				(hasAVX512 && IsPair(query.mTypes[subIdx], query.mTypes[fullIdx], v16s8, v64s8, v32s8, v64s8, v8s16, v32s16, v16s16, v32s16, v4s32,
				v16s32, v8s32, v16s32, v2s64, v8s64, v4s64, v8s64));
		});
		// todo: only permit dst types up to max legal vector register size?
		Rules(TargetOpcode.G_CONCAT_VECTORS).LegalForPairs(hasSSE1, v32s8, v16s8, v16s16, v8s16, v8s32, v4s32, v4s64, v2s64)
			.LegalForPairs(hasAVX, v64s8, v16s8, v64s8, v32s8, v32s16, v8s16, v32s16, v16s16, v16s32, v4s32, v16s32, v8s32, v8s64, v2s64, v8s64, v4s64);
		// todo: vectors and address spaces
		Rules(TargetOpcode.G_SELECT).LegalForPairs(s16, s32, s32, s32, p0, s32).LegalForPairs(!hasCMOV, s8, s32).LegalForPairs(is64Bit, s64, s32)
			.LegalForPairs(useX87, s80, s32).ClampScalar(1, s32, s32).WidenScalarToNextPow2(0, 8).ClampScalar(0, hasCMOV ? s16 : s8, sMaxScalar);
		// memory intrinsics
		Rules(TargetOpcode.G_MEMCPY, TargetOpcode.G_MEMMOVE, TargetOpcode.G_MEMSET).Libcall();
		Rules(TargetOpcode.G_DYN_STACKALLOC, TargetOpcode.G_STACKSAVE, TargetOpcode.G_STACKRESTORE).Lower();
		// fp intrinsics
		Rules(TargetOpcode.G_INTRINSIC_ROUNDEVEN, TargetOpcode.G_INTRINSIC_TRUNC).Scalarize(0).MinScalar(0, LLT.Scalar(32)).Libcall();
	}

	public override bool LegalizeCustom(LegalizerHelper helper, MachineInstr mi)
	{
		let mri = helper.mMIRBuilder.mRegInfo;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_BUILD_VECTOR: return LegalizeBuildVector(mi, mri, helper);
		case TargetOpcode.G_FPTOUI: return LegalizeFPTOUI(mi, mri, helper);
		case TargetOpcode.G_UITOFP: return LegalizeUITOFP(mi, mri, helper);
		case TargetOpcode.G_STORE: return LegalizeNarrowingStore(mi, mri, helper);
		case TargetOpcode.G_SITOFP: return LegalizeSITOFP(mi, mri, helper);
		case TargetOpcode.G_FPTOSI: return LegalizeFPTOSI(mi, mri, helper);
		case TargetOpcode.G_GET_ROUNDING: return LegalizeGETROUNDING(mi, mri, helper);
		case TargetOpcode.G_SET_ROUNDING: return LegalizeSETROUNDING(mi, mri, helper);
		default: return false;
		}
	}

	bool LegalizeSITOFP(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mirBuilder = helper.mMIRBuilder;
		let mf = mi.Func;
		let dst = mi[0].Reg, src = mi[1].Reg;
		let dstTy = mri.GetType(dst), srcTy = mri.GetType(src);
		let memSize = srcTy.Bytes;
		MachinePointerInfo ptrInfo = default;
		let alignmt = helper.GetStackTemporaryAlignment(srcTy);
		let slotPointer = helper.CreateStackTemporary(memSize, alignmt, out ptrInfo);
		let storeMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(memSize * 8), (uint64)memSize);
		// Store the integer value on the FPU stack.
		mirBuilder.BuildStore(src, slotPointer, storeMMO);
		let loadMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(memSize * 8), (uint64)memSize);
		mirBuilder.BuildInstr(X86.G_FILD).Def(dst).Use(slotPointer[0].Reg).Memory(loadMMO);
		mi.Erase();
		return true;
	}

	bool LegalizeFPTOSI(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mf = mi.Func;
		let mirBuilder = helper.mMIRBuilder;
		let dst = mi[0].Reg, src = mi[1].Reg;
		let dstTy = mri.GetType(dst), srcTy = mri.GetType(src);
		let memSize = dstTy.Bytes;
		MachinePointerInfo ptrInfo = default;
		let alignmt = helper.GetStackTemporaryAlignment(dstTy);
		let slotPointer = helper.CreateStackTemporary(memSize, alignmt, out ptrInfo);
		let storeMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(memSize * 8), (uint64)memSize);
		mirBuilder.BuildInstr(X86.G_FIST).Use(src).Use(slotPointer[0].Reg).Memory(storeMMO);
		mirBuilder.BuildLoad(dst, slotPointer, ptrInfo, (uint64)memSize);
		mi.Erase();
		return true;
	}

	bool LegalizeBuildVector(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mirBuilder = helper.mMIRBuilder;
		let buildVector = mi;
		let dst = buildVector[0].Reg;
		let dstTy = mri.GetType(dst);
		let mf = mirBuilder.mFunc;
		let ctx = mf.mSource.mModule.mContext;
		uint64 dstTySize = (uint64)dstTy.ScalarBits;
		let cstIdxs = scope List<Constant>();
		for (int i < (buildVector.NumOperands - 1))
		{
			let source = buildVector[i + 1].Reg;
			let valueAndReg = GISel.GetIConstantVRegValWithLookThrough(source, mri);
			if (valueAndReg.HasValue)
			{
				cstIdxs.Add(ctx.GetInt(ctx.GetInt(valueAndReg.Value.mValue.Width), valueAndReg.Value.mValue));
				continue;
			}
			let fpValueAndReg = GISel.GetFConstantVRegValWithLookThrough(source, mri);
			if (fpValueAndReg.HasValue)
			{
				cstIdxs.Add(ctx.GetFP(GISel.GetFPType(ctx, fpValueAndReg.Value.mValue.mKind), fpValueAndReg.Value.mValue));
				continue;
			}
			if (GISel.GetOpcodeDef(TargetOpcode.G_IMPLICIT_DEF, source, mri) != null)
			{
				cstIdxs.Add(ctx.GetUndef(ctx.GetInt((.)dstTySize)));
				continue;
			}
			return false;
		}
		let constVal = ctx.GetAggregate(ctx.GetVector(cstIdxs[0].mType, (.)cstIdxs.Count), cstIdxs);
		let loc = mirBuilder.DataLayout;
		let addrSpace = loc.mGlobalsAddressSpace;
		let alignment = loc.ABIAlign(constVal.mType);
		let addr = mirBuilder.BuildConstantPool(LLT.Pointer(addrSpace, loc.PointerBits(addrSpace)), mf.mConstantPool.GetIndex(constVal,
			alignment));
		let mmo = mf.CreateMemOperand(MachinePointerInfo.ConstantPool(mf), MachineMemOperand.Flags.Load, dstTy, alignment);
		mirBuilder.BuildLoad(dst, addr, mmo);
		mi.Erase();
		return true;
	}

	bool LegalizeFPTOUI(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mirBuilder = helper.mMIRBuilder;
		let dst = mi[0].Reg, src = mi[1].Reg;
		let dstTy = mri.GetType(dst), srcTy = mri.GetType(src);
		let dstSizeInBits = dstTy.ScalarBits;
		let s32 = LLT.Scalar(32);
		let s64 = LLT.Scalar(64);
		// Simply reuse FPTOSI when it is possible to widen the type
		if (dstSizeInBits <= 32)
		{
			let casted = mirBuilder.BuildFPTOSI((dstTy == s32) ? s64 : s32, src);
			mirBuilder.BuildTrunc(dst, casted);
			mi.Erase();
			return true;
		}
		return false;
	}

	bool LegalizeUITOFP(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mirBuilder = helper.mMIRBuilder;
		let dst = mi[0].Reg, src = mi[1].Reg;
		let dstTy = mri.GetType(dst), srcTy = mri.GetType(src);
		let s32 = LLT.Scalar(32);
		let s64 = LLT.Scalar(64);
		// Simply reuse SITOFP when it is possible to widen the type
		if (srcTy.Bits <= 32)
		{
			let ext = mirBuilder.BuildZExt((srcTy == s32) ? s64 : s32, src);
			mirBuilder.BuildSITOFP(dst, ext);
			mi.Erase();
			return true;
		}
		return false;
	}

	bool LegalizeNarrowingStore(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let store = mi;
		let mirBuilder = helper.mMIRBuilder;
		var mmo = store.MemOperands[0];
		let mf = mirBuilder.mFunc;
		let valTy = mri.GetType(store[0].Reg);
		let newMMO = mf.CreateMemOperand(mmo, mmo.mPointer, valTy);
		helper.mObserver.ChangingInstr(store);
		store.SetMemOperands(scope MachineMemOperand[](newMMO), mf);
		helper.mObserver.ChangedInstr(store);
		return true;
	}

	bool LegalizeGETROUNDING(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		// The rounding mode is in bits 11:10 of FPSR, and has the following
		// settings:
		// 00 Round to nearest
		// 01 Round to -inf
		// 10 Round to +inf
		// 11 Round to 0
		// GET_ROUNDING, on the other hand, expects the following:
		// -1 Undefined
		// 0 Round to 0
		// 1 Round to nearest
		// 2 Round to +inf
		// 3 Round to -inf
		// To perform the conversion, we use a packed lookup table of the four 2-bit
		// values that we can index by FPSP[11:10]
		// 0x2d --> (0b00,10,11,01) --> (0,2,3,1) >> FPSR[11:10]
		// (0x2d >> ((FPSR >> 9) & 6)) & 3
		let mirBuilder = helper.mMIRBuilder;
		let mf = mirBuilder.mFunc;
		let dst = mi[0].Reg;
		let dstTy = mri.GetType(dst);
		let s8 = LLT.Scalar(8);
		let s16 = LLT.Scalar(16);
		let s32 = LLT.Scalar(32);
		// Save FP Control Word to stack slot
		int memSize = 2;
		let alignment = 2;
		MachinePointerInfo ptrInfo = default;
		let stackTemp = helper.CreateStackTemporary(memSize, alignment, out ptrInfo);
		let stackPtr = stackTemp[0].Reg;
		let storeMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(memSize * 8), alignment);
		// Store FP Control Word to stack slot using G_FNSTCW16
		mirBuilder.BuildInstr(X86.G_FNSTCW16).Use(stackPtr).Memory(storeMMO);
		// Load FP Control Word from stack slot
		let loadMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(memSize * 8), alignment);
		let cwd32 = mirBuilder.BuildZExt(s32, mirBuilder.BuildLoad(s16, stackPtr, loadMMO));
		let shifted8 = mirBuilder.BuildTrunc(s8, mirBuilder.BuildLShr(s32, cwd32, mirBuilder.BuildConstant(s8, 9)));
		let masked32 = mirBuilder.BuildZExt(s32, mirBuilder.BuildAnd(s8, shifted8, mirBuilder.BuildConstant(s8, 6)));
		// LUT is a packed lookup table (0x2d) used to map the 2-bit x87 FPU rounding
		// mode (from bits 11:10 of the control word) to the values expected by
		// GET_ROUNDING. The mapping is performed by shifting LUT right by the
		// extracted rounding mode and masking the result with 3 to obtain the final
		let lut = mirBuilder.BuildConstant(s32, 0x2d);
		let lutShifted = mirBuilder.BuildLShr(s32, lut, masked32);
		let retVal = mirBuilder.BuildAnd(s32, lutShifted, mirBuilder.BuildConstant(s32, 3));
		let retValTrunc = mirBuilder.BuildZExtOrTrunc(dstTy, retVal);
		mirBuilder.BuildCopy(dst, retValTrunc);
		mi.Erase();
		return true;
	}

	bool LegalizeSETROUNDING(MachineInstr mi, MachineRegisterInfo mri, LegalizerHelper helper)
	{
		let mirBuilder = helper.mMIRBuilder;
		let mf = mirBuilder.mFunc;
		let src = mi[0].Reg;
		let s8 = LLT.Scalar(8);
		let s16 = LLT.Scalar(16);
		let s32 = LLT.Scalar(32);
		// Allocate stack slot for control word and MXCSR (4 bytes).
		int memSize = 4;
		let alignment = 4;
		MachinePointerInfo ptrInfo = default;
		let stackTemp = helper.CreateStackTemporary(memSize, alignment, out ptrInfo);
		let stackPtr = stackTemp[0].Reg;
		let storeMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(16), 2);
		mirBuilder.BuildInstr(X86.G_FNSTCW16).Use(stackPtr).Memory(storeMMO);
		let loadMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(16), 2);
		let cwd16 = mirBuilder.BuildLoad(s16, stackPtr, loadMMO);
		// Clear RM field (bits 11:10)
		let clearedCWD = mirBuilder.BuildAnd(s16, cwd16, mirBuilder.BuildConstant(s16, 0xf3ff));
		// Check if Src is a constant
		let srcDef = mri.GetVirtualDef(src);
		Register rmBits = default;
		Register mxcsrrmBits = default;
		if ((srcDef != null) && (srcDef.Opcode == TargetOpcode.G_CONSTANT))
		{
			let rm = GISel.GetIConstantFromReg(src, mri).ZExtValue;
			// The rounding mode in bits 11 and 10 of the control word.
			int fieldVal = 0;
			switch (rm)
			{
			case 0: fieldVal = 3 << 10;
			case 1: fieldVal = 0;
			case 2: fieldVal = 2 << 10;
			case 3: fieldVal = 1 << 10;
			default: CodeGenError.Fatal("rounding mode is not supported by X86 hardware");
			}
			fieldVal = fieldVal << 3;
			rmBits = mirBuilder.BuildConstant(s16, fieldVal)[0].Reg;
			mxcsrrmBits = mirBuilder.BuildConstant(s32, fieldVal)[0].Reg;
		}
		else
		{
			// Convert Src (rounding mode) to bits for control word
			// (0xc9 << (2 * Src + 4)) & 0xc00
			let src32 = mirBuilder.BuildZExtOrTrunc(s32, src);
			let shiftAmt = mirBuilder.BuildAdd(s32, mirBuilder.BuildShl(s32, src32, mirBuilder.BuildConstant(s32, 1)), mirBuilder.BuildConstant(s32, 4));
			let shiftAmt8 = mirBuilder.BuildTrunc(s8, shiftAmt);
			let shifted = mirBuilder.BuildShl(s16, mirBuilder.BuildConstant(s16, 0xc9), shiftAmt8);
			rmBits = mirBuilder.BuildAnd(s16, shifted, mirBuilder.BuildConstant(s16, 0xc00))[0].Reg;
			// For non-constant case, we still need to compute MXCSR bits dynamically
			let rmBits32 = mirBuilder.BuildZExt(s32, rmBits);
			mxcsrrmBits = mirBuilder.BuildShl(s32, rmBits32, mirBuilder.BuildConstant(s32, 3))[0].Reg;
		}
		// Update rounding mode bits
		let newCWD = mirBuilder.BuildOr(s16, clearedCWD, rmBits, MachineInstr.Flags.Disjoint);
		// Store new FP Control Word to stack
		let storeNewMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(16), 2);
		mirBuilder.BuildStore(newCWD, stackPtr, storeNewMMO);
		// Load FP control word from the slot using G_FLDCW16
		let loadNewMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(16), 2);
		mirBuilder.BuildInstr(X86.G_FLDCW16).Use(stackPtr).Memory(loadNewMMO);
		if (mSubtarget.HasSSE1)
		{
			// Store MXCSR to stack (use STMXCSR)
			let storeMXCSRMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(32), 4);
			mirBuilder.BuildInstr(TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS).Add(.IntrinsicID((int)Intrinsic.Lookup("llvm.x86.sse.stmxcsr").mID)).Use(stackPtr).Memory(storeMXCSRMMO);
			// Load MXCSR from stack
			let loadMXCSRMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(32), 4);
			let mxcsr = mirBuilder.BuildLoad(s32, stackPtr, loadMXCSRMMO);
			// Clear RM field (bits 14:13)
			let clearedMXCSR = mirBuilder.BuildAnd(s32, mxcsr, mirBuilder.BuildConstant(s32, 0xffff9fff));
			// Update rounding mode bits
			let newMXCSR = mirBuilder.BuildOr(s32, clearedMXCSR, mxcsrrmBits);
			// Store new MXCSR to stack
			let storeNewMXCSRMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Store, .Scalar(32), 4);
			mirBuilder.BuildStore(newMXCSR, stackPtr, storeNewMXCSRMMO);
			// Load MXCSR from stack (use LDMXCSR)
			let loadNewMXCSRMMO = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, .Scalar(32), 4);
			mirBuilder.BuildInstr(TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS).Add(.IntrinsicID((int)Intrinsic.Lookup("llvm.x86.sse.ldmxcsr").mID)).Use(stackPtr).Memory(loadNewMXCSRMMO);
		}
		mi.Erase();
		return true;
	}
}
