// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the immediate costs and other queries of loop passes in llvm/lib/Target/X86/X86TargetTransformInfo.cpp,
// with the loop buffers in llvm/lib/Target/X86/X86.td and X86Sched*.td
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Target;

extension X86TTIImpl
{
	public override bool IsTruncateFree(IRType from, IRType to) => from.IsInteger && to.IsInteger && (from.BitWidth > to.BitWidth);
	public override bool HasFastPopcount(int bits) => Has(.POPCNT);
	public override int AtomicMemIntrinsicMaxElementSize => 16;

	static InstructionCost GetIntImmCost(int64 value) => (value == 0) ? cFree : ((value == (int32)value) ? cBasic : 2 * cBasic);

	static InstructionCost GetIntImmCost(APInt value)
	{
		let bits = value.Width;
		// Those are never hoisted.
		if ((bits > 128) || value.IsZero)
			return cFree;
		// The sum of the parts with 64 bits.
		let extended = value.SExtOrTrunc((bits + 63) / 64 * 64);
		InstructionCost cost = 0;
		for (int shift = 0; shift < bits; shift += 64)
			cost += GetIntImmCost(extended.AShr(shift).SExtOrTrunc(64).SExtValue);
		return (cost < 1) ? 1 : cost;
	}

	public override InstructionCost GetIntImmCost(APInt value, IRType type, TargetCostKind kind) => GetIntImmCost(value);

	public override InstructionCost GetIntImmCostIntrin(IntrinsicID id, int operand, APInt value, IRType type, TargetCostKind kind)
	{
		let bits = value.Width;
		switch (id)
		{
		case .SaddWithOverflow, .UaddWithOverflow, .SsubWithOverflow, .UsubWithOverflow, .SmulWithOverflow, .UmulWithOverflow:
			if ((operand == 1) && (bits <= 64) && value.IsSignedIntN(32))
				return cFree;
		case .ExperimentalStackmap:
			if ((operand < 2) || (bits <= 64))
				return cFree;
		case .ExperimentalPatchpointVoid, .ExperimentalPatchpoint:
			if ((operand < 4) || (bits <= 64))
				return cFree;
		default:
			return cFree;
		}
		return GetIntImmCost(value);
	}

	public override bool IsLegalAddImmediate(int64 value) => value == (int32)value;
	public override bool IsLegalICmpImmediate(int64 value) => value == (int32)value;

	/// Indexed addresses take one more allocation in out of order execution, and keep stores from some ports.
	public override InstructionCost GetScalingFactorCost(IRType accessType, GlobalValue global, int offset, bool hasBase, int scale, int addressSpace)
	{
		if (!IsLegalAddressingMode(accessType, global, offset, hasBase, scale, addressSpace))
			return .Invalid;
		return (scale != 0) ? 1 : 0;
	}

	/// X86 specific here are "instruction number 1st priority".
	public override bool IsLSRCostLess(LSRCost a, LSRCost b) => a.IsLess(b, true);
	public override bool CanMacroFuseCmp => Has(.MacroFusion) || Has(.BranchFusion);

	public override int GetNumberOfScalarRegisters(IRType type)
	{
		if (!mSubtarget.mIs64Bit)
			return 8;
		return (((type != null) && type.IsFloatingPoint) ? Has(.AVX512) : Has(.EGPR)) ? 32 : 16;
	}

	public override bool PreferToKeepConstantsAttached(Instruction inst, IRFunction func)
	{
		switch (inst.mOpcode)
		{
		case .SDiv, .SRem, .UDiv, .URem:
			// Division by a constant becomes a multiplication, except where size counts most and no vector is divided.
			return (inst.GetOperand(1) is ConstantInt) && !func.HasMinSize;
		default:
			return false;
		}
	}

	public override void EnableMemCmpExpansion(bool optSize, bool isZeroCmp, MemCmpExpansionOptions options)
	{
		options.mMaxNumLoads = 2;
		options.mNumLoadsPerBlock = 2;
		// All GPR and vector loads can be unaligned.
		options.mAllowOverlappingLoads = true;
		if (isZeroCmp)
		{
			// Only enable vector loads for equality comparison. Right now the vector
			// version is not as fast for three way compare (see #33329).
			let width = mSubtarget.PreferVectorWidth;
			if ((width >= 512) && Has(.AVX512))
				options.mLoadSizes.Add(64);
			if ((width >= 256) && Has(.AVX))
				options.mLoadSizes.Add(32);
			if ((width >= 128) && Has(.SSE2))
				options.mLoadSizes.Add(16);
		}
		if (mSubtarget.mIs64Bit)
			options.mLoadSizes.Add(8);
		options.mLoadSizes.Add(4);
		options.mLoadSizes.Add(2);
		options.mLoadSizes.Add(1);
	}

	/// The square root is available for every type that has registers.
	public override bool AllowsMisalignedMemoryAccesses(int bits, int addressSpace, uint64 alignment, out bool isFast)
	{
		let result = Lowering.AllowsMisalignedMemoryAccesses(EVT.Integer(bits), addressSpace, alignment, .None, let fast);
		isFast = fast != 0;
		return result;
	}

	public override bool HaveFastSqrt(IRType type) => IsTypeLegal(type);
	public override bool IsFCmpOrdCheaperThanFCmpZero(IRType type) => false;

	public override InstructionCost GetIntImmCostInst(Opcode opcode, int operand, APInt value, IRType type, TargetCostKind kind,
		Instruction inst = null)
	{
		let isWide = (operand == 1) && (value.Width == 64);
		int immediate = -1;
		switch (opcode)
		{
		case .GetElementPtr:
			// The address is always hoisted, so that folding offsets into it makes no new constants.
			return (operand == 0) ? 2 * cBasic : cFree;
		case .Store: immediate = 0;
		case .ICmp:
			// Whether a value fits in 32 bits is tested by a shift.
			if (isWide && ((value.ZExtValue == 0x100000000) || (value.ZExtValue == 0xFFFFFFFF)))
				return cFree;
			if (isWide && (let compare = inst as CmpInst) && compare.mPredicate.IsEquality &&
				(ValueTracking.ComputeKnownBits(compare.GetOperand(0), compare.DataLayout).CountMinTrailingZeros >= 32))
				return cFree;
			immediate = 1;
		case .And:
			// Done with 32 bits, which clears the others.
			if (isWide && value.IsIntN(32))
				return cFree;
			// BEXTR or BZHI take only a length.
			if (isWide && mSubtarget.mIs64Bit && Has(.BMI) && value.IsMask)
				return cBasic;
			immediate = 1;
		case .Add, .Sub:
			// The opposite instruction can take this one.
			if (isWide && (value.ZExtValue == 0x80000000))
				return cFree;
			immediate = 1;
		case .Mul, .Or, .Xor: immediate = 1;
		case .Shl, .LShr, .AShr:
			if (operand == 1)
				return cFree;
		case .Trunc, .ZExt, .SExt, .IntToPtr, .PtrToInt, .BitCast, .PHI, .Call, .Select, .Ret, .Load:
		default:
			// Also for divisions, which become something else later.
			return cFree;
		}
		let cost = GetIntImmCost(value);
		return ((operand == immediate) && (cost <= (value.Width + 63) / 64 * cBasic)) ? cFree : cost;
	}

	public override uint32 LoopBufferSize
	{
		get
		{
			switch (mSubtarget.mTuneCPU)
			{
			case "generic", "yonah", "core2", "core_2_duo_ssse3", "penryn", "core_2_duo_sse4_1", "nehalem", "corei7", "core_i7_sse4_2", "westmere",
				"core_aes_pclmulqdq", "sandybridge", "corei7-avx", "core_2nd_gen_avx", "ivybridge", "core-avx-i", "core_3rd_gen_avx", "x86-64",
				"x86-64-v2": return 28;
			case "haswell", "core-avx2", "core_4th_gen_avx", "core_4th_gen_avx_tsx", "knl", "mic_avx512", "knm", "x86-64-v3", "broadwell",
				"core_5th_gen_avx", "core_5th_gen_avx_tsx", "skylake", "skylake-avx512", "skx", "skylake_avx512", "cascadelake", "cooperlake",
				"cannonlake", "x86-64-v4", "icelake-client", "icelake_client", "rocketlake", "icelake-server", "icelake_server", "tigerlake": return 50;
			case "bonnell", "atom", "silvermont", "slm", "atom_sse4_2", "atom_sse4_2_movbe", "goldmont", "goldmont_plus", "goldmont-plus", "tremont":
				return 10;
			case "sapphirerapids", "alderlake", "gracemont", "sierraforest", "grandridge", "raptorlake", "meteorlake", "arrowlake", "arrowlake-s",
				"arrowlake_s", "pantherlake", "wildcatlake", "novalake", "clearwaterforest", "emeraldrapids", "graniterapids", "graniterapids-d",
				"graniterapids_d", "diamondrapids": return 72;
			case "lunarlake": return 200;
			case "znver3": return 96;
			case "znver4", "znver5": return 108;
			default: return 0;
			}
		}
	}

	public override bool IsExpensiveToSpeculativelyExecute(Instruction inst)
	{
		// FDIV is always expensive, even if it has a very low uop count.
		if (inst.mOpcode == .FDiv)
			return true;
		return base.IsExpensiveToSpeculativelyExecute(inst);
	}

	public override bool IsVectorShiftByScalarCheap(IRType type)
	{
		let bits = type.ScalarSizeInBits;
		// XOP has v16i8/v8i16/v4i32/v2i64 variable vector shifts.
		// Splitting for v32i8/v16i16 on XOP+AVX2 targets is still preferred.
		if (Has(.XOP) && ((bits == 8) || (bits == 16) || (bits == 32) || (bits == 64)))
			return false;
		// AVX2 has vpsllv[dq] instructions (and other shifts) that make variable
		// shifts just as cheap as scalar ones.
		if (Has(.AVX2) && ((bits == 32) || (bits == 64)))
			return false;
		// AVX512BW has shifts such as vpsllvw.
		if (Has(.BWI) && (bits == 16))
			return false;
		// Otherwise, it's significantly cheaper to shift by a scalar amount than by a
		// fully general vector.
		return true;
	}

	public override bool IsProfitableToSinkOperands(Instruction inst, List<Use*> ops)
	{
		if (inst.mType.mKind != .FixedVector)
			return false;
		if ((inst.mOpcode == .Mul) && inst.mType.ElementType.IsIntegerOf(64))
		{
			for (int i < inst.NumOperands)
			{
				let use = &inst.mOperands[i];
				// Make sure we are not already sinking this operand
				bool isKnown = false;
				for (let op in ops)
					isKnown |= op.mValue == use.mValue;
				if (isKnown)
					continue;
				// Look for PMULDQ pattern where the input is a sext_inreg from vXi32 or
				// the PMULUDQ pattern where the input is a zext_inreg from vXi32.
				if (Has(.SSE41) && Match(use.mValue, m_AShr(m_Shl(m_Value(), m_SpecificInt(32)), m_SpecificInt(32))))
				{
					ops.Add(&((Instruction)use.mValue).mOperands[0]);
					ops.Add(use);
				}
				else if (Has(.SSE2) && Match(use.mValue, m_And(m_Value(), m_SpecificInt(0xffffffff))))
					ops.Add(use);
			}
			return !ops.IsEmpty;
		}
		// A uniform shift amount in a vector shift or funnel shift may be much
		// cheaper than a generic variable vector shift, so make that pattern visible
		// to SDAG by sinking the shuffle instruction next to the shift.
		int amountOperand = -1;
		if (inst.IsShift)
			amountOperand = 1;
		else if ((inst.IntrinsicID == .Fshl) || (inst.IntrinsicID == .Fshr))
			amountOperand = 2;
		if (amountOperand == -1)
			return false;
		let shuffle = inst.GetOperand(amountOperand) as ShuffleVectorInst;
		if ((shuffle != null) && (VectorUtils.GetSplatIndex(shuffle.mMask) >= 0) && IsVectorShiftByScalarCheap(inst.mType))
		{
			ops.Add(&inst.mOperands[amountOperand]);
			return true;
		}
		return false;
	}
}
