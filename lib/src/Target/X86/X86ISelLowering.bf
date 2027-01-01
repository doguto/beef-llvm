// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.h and X86ISelLowering.cpp (what is legal)
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// How X86 lowers IR to a SelectionDAG and makes the graph legal.
class X86TargetLowering : TargetLowering
{
	public readonly X86Subtarget mSubtarget;

	public override Register GetRegisterByName(StringView name, EVT type, MachineFunction func)
	{
		if (((name == "ebp") || (name == "rbp")) && !func.mFrameLowering.HasFP(func))
			CodeGenError.Fatal(scope $"register {name} is allocatable: function has no frame pointer");
		switch (name)
		{
		case "esp": return X86.ESP;
		case "rsp": return X86.RSP;
		case "ebp": return X86.EBP;
		case "rbp": return X86.RBP;
		case "r14": return X86.R14;
		case "r15": return X86.R15;
		default: return .None;
		}
	}

	public this(X86Subtarget subtarget) : base(subtarget.mTM, X86MCTargetDesc.GetRegisterInfo(subtarget.Width), subtarget.Width == .I386)
	{
		mSubtarget = subtarget;
		SetActions();
	}

	void AddRegisterClass(MVT type, uint16 regClass) => AddRegisterClass(type, mRegisterInfo.GetRegClass(regClass));

	void SetActions()
	{
		let useX87 = !mSubtarget.UseSoftFloat && mSubtarget.HasX87;
		let pointerType = mSubtarget.IsTarget64BitLP64 ? MVT.i64 : MVT.i32;
		// Set up the TargetLowering object.
		// X86 is weird. It always uses i8 for shift amounts and setcc results.
		mBooleanContents = .ZeroOrOne;
		mBooleanFloatContents = .ZeroOrOne;
		// X86-SSE is even stranger. It uses -1 or 0 for vector masks.
		mBooleanVectorContents = .ZeroOrNegativeOne;
		// X86 instruction cache is coherent with its data cache so we can use the
		// default expansion to a no-op.
		SetOperationAction(ISD.CLEAR_CACHE, .Other, .Expand);
		// For 64-bit, since we have so many registers, use the ILP scheduler.
		// For 32-bit, use the register pressure specific scheduling.
		// For Atom, always use ILP scheduling.
		mSchedPreference = (mSubtarget.IsAtom || mSubtarget.Is64Bit) ? .ILP : .RegPressure;
		mStackPointerRegister = .(mSubtarget.IsTarget64BitLP64 ? X86.RSP : X86.ESP);
		// Bypass expensive divides and use cheaper ones.
		if ((mTM == null) || (mTM.mOptLevel >= .Default))
		{
			if (mSubtarget.HasSlowDivide32)
				mBypassSlowDivWidths[32] = 8;
			if (mSubtarget.HasSlowDivide64 && mSubtarget.Is64Bit)
				mBypassSlowDivWidths[64] = 32;
		}
		if (mSubtarget.CanUseCMPXCHG16B)
			mMaxAtomicSizeInBits = 128;
		else if (mSubtarget.CanUseCMPXCHG8B)
			mMaxAtomicSizeInBits = 64;
		else
			mMaxAtomicSizeInBits = 32;
		mMaxDivRemBitWidth = mSubtarget.Is64Bit ? 128 : 64;
		mMaxLargeFPConvertBitWidth = 128;
		// Set up the register classes.
		AddRegisterClass(.i8, X86RegClass.GR8);
		AddRegisterClass(.i16, X86RegClass.GR16);
		AddRegisterClass(.i32, X86RegClass.GR32);
		if (mSubtarget.Is64Bit)
			AddRegisterClass(.i64, X86RegClass.GR64);
		for (let type in MVTRange.Integers)
			SetLoadExtAction(.SExtLoad, type, .i1, .Promote);
		// We don't accept any truncstore of integer registers.
		SetTruncStoreAction(.i64, .i32, .Expand);
		SetTruncStoreAction(.i64, .i16, .Expand);
		SetTruncStoreAction(.i64, .i8, .Expand);
		SetTruncStoreAction(.i32, .i16, .Expand);
		SetTruncStoreAction(.i32, .i8, .Expand);
		SetTruncStoreAction(.i16, .i8, .Expand);
		SetTruncStoreAction(.f64, .f32, .Expand);
		// SETOEQ and SETUNE require checking two conditions.
		for (let type in MVT[?](.f32, .f64, .f80))
		{
			SetCondCodeAction(.SETOEQ, type, .Expand);
			SetCondCodeAction(.SETUNE, type, .Expand);
		}
		// Integer absolute.
		if (mSubtarget.CanUseCMOV)
		{
			SetOperationAction(ISD.ABS, .Custom, .i16, .i32);
			if (mSubtarget.Is64Bit)
				SetOperationAction(ISD.ABS, .i64, .Custom);
		}
		// Absolute difference.
		for (let opcode in int32[?](ISD.ABDS, ISD.ABDU))
		{
			SetOperationAction(opcode, .Custom, .i8, .i16, .i32);
			if (mSubtarget.Is64Bit)
				SetOperationAction(opcode, .i64, .Custom);
		}
		// Signed saturation subtraction.
		SetOperationAction(ISD.SSUBSAT, .Custom, .i8, .i16, .i32);
		if (mSubtarget.Is64Bit)
			SetOperationAction(ISD.SSUBSAT, .i64, .Custom);
		// Funnel shifts.
		for (let opcode in int32[?](ISD.FSHL, ISD.FSHR))
		{
			// For slow shld targets we only lower for code size.
			let shiftDoubleAction = mSubtarget.IsSHLDSlow ? LegalizeAction.Custom : LegalizeAction.Legal;
			SetOperationAction(opcode, .Custom, .i8, .i16);
			SetOperationAction(opcode, .i32, shiftDoubleAction);
			if (mSubtarget.Is64Bit)
				SetOperationAction(opcode, .i64, shiftDoubleAction);
		}
		if (!mSubtarget.UseSoftFloat)
		{
			// Promote all UINT_TO_FP to larger SINT_TO_FP's, as X86 doesn't have this
			// operation.
			SetOperationActions(.i8, .Promote, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			SetOperationActions(.i16, .Promote, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			// We have an algorithm for SSE2, and we turn this into a 64-bit
			// FILD or VCVTUSI2SS/SD for other targets.
			SetOperationActions(.i32, .Custom, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			// We have an algorithm for SSE2->double, and we turn this into a
			// 64-bit FILD followed by conditional FADD for other targets.
			SetOperationActions(.i64, .Custom, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			// Promote i8 SINT_TO_FP to larger SINT_TO_FP's, as X86 doesn't have
			// this operation.
			SetOperationActions(.i8, .Promote, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			// SSE has no i16 to fp conversion, only i32. We promote in the handler
			// to allow f80 to use i16 and f64 to use i16 with sse1 only
			SetOperationActions(.i16, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			// f32 and f64 cases are Legal with SSE1/SSE2, f80 case is not
			SetOperationActions(.i32, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			// In 32-bit mode these are custom lowered.  In 64-bit mode F32 and F64
			// are Legal, f80 is custom lowered.
			SetOperationActions(.i64, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			// Promote i8 FP_TO_SINT to larger FP_TO_SINTS's, as X86 doesn't have
			// this operation.
			SetOperationAction(ISD.FP_TO_SINT, .i8, .Promote);
			// FIXME: This doesn't generate invalid exception when it should. PR44019.
			SetOperationAction(ISD.STRICT_FP_TO_SINT, .i8, .Promote);
			SetOperationActions(.i16, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT);
			SetOperationActions(.i32, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT);
			// In 32-bit mode these are custom lowered.  In 64-bit mode F32 and F64
			// are Legal, f80 is custom lowered.
			SetOperationActions(.i64, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT);
			// Handle FP_TO_UINT by promoting the destination to a larger signed
			// conversion.
			SetOperationAction(ISD.FP_TO_UINT, .i8, .Promote);
			// FIXME: This doesn't generate invalid exception when it should. PR44019.
			SetOperationAction(ISD.STRICT_FP_TO_UINT, .i8, .Promote);
			SetOperationAction(ISD.FP_TO_UINT, .i16, .Promote);
			// FIXME: This doesn't generate invalid exception when it should. PR44019.
			SetOperationAction(ISD.STRICT_FP_TO_UINT, .i16, .Promote);
			SetOperationActions(.i32, .Custom, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
			SetOperationActions(.i64, .Custom, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
			SetOperationAction(ISD.LRINT, .Custom, .f32, .f64);
			SetOperationAction(ISD.LLRINT, .Custom, .f32, .f64);
			if (!mSubtarget.Is64Bit)
			{
				SetOperationActions(.i64, .Custom, ISD.LRINT, ISD.LLRINT);
			}
		}
		if (mSubtarget.HasSSE2)
		{
			// Custom lowering for saturating float to int conversions.
			// We handle promotion to larger result types manually.
			for (let type in MVT[?](.i8, .i16, .i32))
			{
				SetOperationActions(type, .Custom, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			}
			SetOperationAction(ISD.FCANONICALIZE, .Custom, .f32, .f64);
			if (mSubtarget.Is64Bit)
			{
				SetOperationActions(.i64, .Custom, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			}
		}
		if (mSubtarget.HasAVX10_2)
		{
			SetOperationActions(.v2i32, .Custom, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			SetOperationActions(.v8i64, .Legal, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			for (let type in MVT[?](.i32, .v4i32, .v8i32, .v16i32, .v2i64, .v4i64))
			{
				SetOperationActions(type, .Legal, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			}
			if (mSubtarget.Is64Bit)
			{
				SetOperationActions(.i64, .Legal, ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT);
			}
		}
		// Handle address space casts between mixed sized pointers.
		SetOperationAction(ISD.ADDRSPACECAST, .Custom, .i32, .i64);
		// TODO: when we have SSE, these could be more efficient, by using movd/movq.
		if (!mSubtarget.HasSSE2)
		{
			SetOperationAction(ISD.BITCAST, .Expand, .f32, .i32);
			SetOperationAction(ISD.FCANONICALIZE, .Custom, .f32, .f64);
			if (mSubtarget.Is64Bit)
			{
				SetOperationAction(ISD.BITCAST, .f64, .Expand);
				// Without SSE, i64->f64 goes through memory.
				SetOperationAction(ISD.BITCAST, .i64, .Expand);
			}
		}
		else if (!mSubtarget.Is64Bit)
			SetOperationAction(ISD.BITCAST, .i64, .Custom);
		// Scalar integer divide and remainder are lowered to use operations that
		// produce two results, to match the available instructions. This exposes
		// the two-result form to trivial CSE, which is able to combine x/y and x%y
		// into a single instruction.
		//
		// Scalar integer multiply-high is also lowered to use two-result
		// operations, to match the available instructions. However, plain multiply
		// (low) operations are left as Legal, as there are single-result
		// instructions for this in x86. Using the two-result multiply instructions
		// when both high and low results are needed must be arranged by dagcombine.
		for (let type in MVT[?](.i8, .i16, .i32, .i64))
		{
			SetOperationActions(type, .Expand, ISD.MULHS, ISD.MULHU, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM);
		}
		SetOperationAction(ISD.BR_JT, .Other, .Expand);
		SetOperationAction(ISD.BRCOND, .Other, .Custom);
		for (let type in MVT[?](.f32, .f64, .f80, .f128, .i8, .i16, .i32, .i64))
		{
			SetOperationActions(type, .Expand, ISD.BR_CC, ISD.SELECT_CC);
		}
		if (mSubtarget.Is64Bit)
			SetOperationAction(ISD.SIGN_EXTEND_INREG, .i32, .Legal);
		SetOperationAction(ISD.SIGN_EXTEND_INREG, .Legal, .i16, .i8);
		SetOperationAction(ISD.SIGN_EXTEND_INREG, .i1, .Expand);
		SetOperationAction(ISD.FREM, .LibCall, .f32, .f64, .f80, .f128);
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasX87)
		{
			SetOperationAction(ISD.GET_ROUNDING, .i32, .Custom);
			SetOperationActions(.Other, .Custom, ISD.SET_ROUNDING, ISD.GET_FPENV_MEM, ISD.SET_FPENV_MEM, ISD.RESET_FPENV);
		}
		// Promote the i8 variants and force them on up to i32 which has a shorter
		// encoding.
		SetOperationPromotedToType(ISD.CTTZ, .i8, .i32);
		SetOperationPromotedToType(ISD.CTTZ_ZERO_UNDEF, .i8, .i32);
		// Promoted i16. tzcntw has a false dependency on Intel CPUs. For BSF, we emit
		// a REP prefix to encode it as TZCNT for modern CPUs so it makes sense to
		// promote that too.
		SetOperationPromotedToType(ISD.CTTZ, .i16, .i32);
		SetOperationPromotedToType(ISD.CTTZ_ZERO_UNDEF, .i16, .i32);
		if (!mSubtarget.HasBMI)
		{
			SetOperationAction(ISD.CTTZ, .i32, .Custom);
			SetOperationAction(ISD.CTTZ_ZERO_UNDEF, .i32, .Legal);
			if (mSubtarget.Is64Bit)
			{
				SetOperationAction(ISD.CTTZ, .i64, .Custom);
				SetOperationAction(ISD.CTTZ_ZERO_UNDEF, .i64, .Legal);
			}
		}
		if (mSubtarget.HasLZCNT)
		{
			// When promoting the i8 variants, force them to i32 for a shorter
			// encoding.
			SetOperationPromotedToType(ISD.CTLZ, .i8, .i32);
			SetOperationPromotedToType(ISD.CTLZ_ZERO_UNDEF, .i8, .i32);
		}
		else
		{
			for (let type in MVT[?](.i8, .i16, .i32, .i64))
			{
				if (type == .i64 && !mSubtarget.Is64Bit)
					continue;
				SetOperationActions(type, .Custom, ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF);
			}
		}
		for (let opcode in int32[?](ISD.FP16_TO_FP, ISD.STRICT_FP16_TO_FP, ISD.FP_TO_FP16, ISD.STRICT_FP_TO_FP16))
		{
			// Special handling for half-precision floating point conversions.
			// If we don't have F16C support, then lower half float conversions
			// into library calls.
			SetOperationAction(opcode, .f32, (!mSubtarget.UseSoftFloat && mSubtarget.HasF16C) ? LegalizeAction.Custom : .Expand);
			// There's never any support for operations beyond MVT::f32.
			SetOperationAction(opcode, .Expand, .f64, .f80, .f128);
		}
		for (let type in MVT[?](.f32, .f64, .f80, .f128))
		{
			SetOperationActions(type, .Expand, ISD.STRICT_FP_TO_BF16, ISD.STRICT_BF16_TO_FP);
		}
		for (let type in MVT[?](.f32, .f64, .f80, .f128))
		{
			SetLoadExtAction(.ExtLoad, type, .f16, .Expand);
			SetLoadExtAction(.ExtLoad, type, .bf16, .Expand);
			SetTruncStoreAction(type, .f16, .Expand);
			SetTruncStoreAction(type, .bf16, .Expand);
			SetOperationAction(ISD.BF16_TO_FP, type, .Expand);
			SetOperationAction(ISD.FP_TO_BF16, type, .Custom);
		}
		SetOperationAction(ISD.PARITY, .Custom, .i8, .i16, .i32);
		if (mSubtarget.Is64Bit)
			SetOperationAction(ISD.PARITY, .i64, .Custom);
		if (mSubtarget.HasPOPCNT)
		{
			SetOperationPromotedToType(ISD.CTPOP, .i8, .i32);
			// popcntw is longer to encode than popcntl and also has a false dependency
			// on the dest that popcntl hasn't had since Cannon Lake.
			SetOperationPromotedToType(ISD.CTPOP, .i16, .i32);
		}
		else
		{
			SetOperationAction(ISD.CTPOP, .Custom, .i8, .i16, .i32, .i64);
		}
		SetOperationAction(ISD.READCYCLECOUNTER, .i64, .Custom);
		if (!mSubtarget.HasMOVBE)
			SetOperationAction(ISD.BSWAP, .i16, .Expand);
		// X86 wants to expand cmov itself.
		for (let type in MVT[?](.f32, .f64, .f80, .f128))
		{
			SetOperationActions(type, .Custom, ISD.SELECT, ISD.SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS);
		}
		for (let type in MVT[?](.i8, .i16, .i32, .i64))
		{
			if (type == .i64 && !mSubtarget.Is64Bit)
				continue;
			SetOperationActions(type, .Custom, ISD.SELECT, ISD.SETCC);
		}
		// Custom action for SELECT MMX and expand action for SELECT_CC MMX
		SetOperationAction(ISD.SELECT, .x86mmx, .Custom);
		SetOperationAction(ISD.SELECT_CC, .x86mmx, .Expand);
		SetOperationAction(ISD.EH_RETURN, .Other, .Custom);
		// NOTE: EH_SJLJ_SETJMP/_LONGJMP are not recommended, since
		// LLVM/Clang supports zero-cost DWARF and SEH exception handling.
		SetOperationAction(ISD.EH_SJLJ_SETJMP, .i32, .Custom);
		SetOperationActions(.Other, .Custom, ISD.EH_SJLJ_LONGJMP, ISD.EH_SJLJ_SETUP_DISPATCH);
		// Darwin ABI issue.
		for (let type in MVT[?](.i32, .i64))
		{
			if (type == .i64 && !mSubtarget.Is64Bit)
				continue;
			SetOperationActions(type, .Custom, ISD.ConstantPool, ISD.JumpTable, ISD.GlobalAddress, ISD.GlobalTLSAddress, ISD.ExternalSymbol, ISD.BlockAddress);
		}
		// 64-bit shl, sra, srl (iff 32-bit x86)
		for (let type in MVT[?](.i32, .i64))
		{
			if (type == .i64 && !mSubtarget.Is64Bit)
				continue;
			SetOperationActions(type, .Custom, ISD.SHL_PARTS, ISD.SRA_PARTS, ISD.SRL_PARTS);
		}
		if (mSubtarget.HasSSEPrefetch)
			SetOperationAction(ISD.PREFETCH, .Other, .Custom);
		SetOperationAction(ISD.ATOMIC_FENCE, .Other, .Custom);
		// Expand certain atomics
		for (let type in MVT[?](.i8, .i16, .i32, .i64))
		{
			SetOperationActions(type, .Custom, ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_OR,
				ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_STORE);
		}
		if (!mSubtarget.Is64Bit)
			SetOperationAction(ISD.ATOMIC_LOAD, .i64, .Custom);
		if (mSubtarget.Is64Bit && mSubtarget.HasAVX)
		{
			// All CPUs supporting AVX will atomically load/store aligned 128-bit
			// values, so we can emit [V]MOVAPS/[V]MOVDQA.
			SetOperationActions(.i128, .Custom, ISD.ATOMIC_LOAD, ISD.ATOMIC_STORE);
		}
		if (mSubtarget.CanUseCMPXCHG16B)
			SetOperationAction(ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, .i128, .Custom);
		// FIXME - use subtarget debug flags
		if (!mSubtarget.IsTargetDarwin && !mSubtarget.IsTargetELF && !mSubtarget.IsTargetCygMing && !mSubtarget.IsTargetWin64)
		{
			SetOperationAction(ISD.EH_LABEL, .Other, .Expand);
		}
		SetOperationAction(ISD.FRAME_TO_ARGS_OFFSET, .Custom, .i32, .i64);
		SetOperationActions(.Other, .Custom, ISD.INIT_TRAMPOLINE, ISD.ADJUST_TRAMPOLINE);
		SetOperationActions(.Other, .Legal, ISD.TRAP, ISD.DEBUGTRAP);
		if (mSubtarget.IsTargetPS)
			SetOperationAction(ISD.UBSANTRAP, .Other, .Expand);
		else
			SetOperationAction(ISD.UBSANTRAP, .Other, .Legal);
		// VASTART needs to be custom lowered to use the VarArgsFrameIndex
		SetOperationAction(ISD.VASTART, .Other, .Custom);
		SetOperationAction(ISD.VAEND, .Other, .Expand);
		let is64Bit = mSubtarget.Is64Bit;
		SetOperationActions(.Other, is64Bit ? LegalizeAction.Custom : .Expand, ISD.VAARG, ISD.VACOPY);
		SetOperationActions(.Other, .Expand, ISD.STACKSAVE, ISD.STACKRESTORE);
		SetOperationAction(ISD.DYNAMIC_STACKALLOC, pointerType, .Custom);
		// GC_TRANSITION_START and GC_TRANSITION_END need custom lowering.
		SetOperationActions(.Other, .Custom, ISD.GC_TRANSITION_START, ISD.GC_TRANSITION_END);
		SetOperationAction(ISD.STRICT_FP_EXTEND, .f64, .Legal);
		void SetF16Action(MVT type, LegalizeAction action)
		{
			SetOperationActions(type, action, ISD.FABS, ISD.FNEG);
			SetOperationAction(ISD.FCOPYSIGN, type, .Expand);
			SetOperationActions(type, action, ISD.FREM, ISD.FMA, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM,
				ISD.FSIN, ISD.FCOS, ISD.FSINCOS, ISD.FTAN, ISD.FSQRT, ISD.FPOW, ISD.FPOWI, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FEXP, ISD.FEXP2, ISD.FEXP10,
				ISD.FCEIL, ISD.FFLOOR, ISD.FNEARBYINT, ISD.FRINT, ISD.BR_CC, ISD.SETCC);
			SetOperationAction(ISD.SELECT, type, .Custom);
			SetOperationActions(type, action, ISD.SELECT_CC, ISD.FROUND, ISD.FROUNDEVEN, ISD.FTRUNC, ISD.FLDEXP, ISD.FSINCOSPI);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE2)
		{
			// f16, f32 and f64 use SSE.
			// Set up the FP register classes.
			AddRegisterClass(.f16, mSubtarget.HasAVX512 ? X86RegClass.FR16X : X86RegClass.FR16);
			AddRegisterClass(.f32, mSubtarget.HasAVX512 ? X86RegClass.FR32X : X86RegClass.FR32);
			AddRegisterClass(.f64, mSubtarget.HasAVX512 ? X86RegClass.FR64X : X86RegClass.FR64);
			// Disable f32->f64 extload as we can only generate this in one instruction
			// under optsize. So its easier to pattern match (fpext (load)) for that
			// case instead of needing to emit 2 instructions for extload in the
			// non-optsize case.
			SetLoadExtAction(.ExtLoad, .f64, .f32, .Expand);
			for (let type in MVT[?](.f32, .f64))
			{
				// Use ANDPD to simulate FABS.
				SetOperationAction(ISD.FABS, type, .Custom);
				// Use XORP to simulate FNEG.
				SetOperationAction(ISD.FNEG, type, .Custom);
				// Use ANDPD and ORPD to simulate FCOPYSIGN.
				SetOperationAction(ISD.FCOPYSIGN, type, .Custom);
				// These might be better off as horizontal vector ops.
				SetOperationActions(type, .Custom, ISD.FADD, ISD.FSUB);
				// We don't support sin/cos/fmod
				SetOperationActions(type, .Expand, ISD.FSIN, ISD.FCOS, ISD.FSINCOS);
			}
			// Half type will be promoted by default.
			SetF16Action(.f16, .Promote);
			SetOperationActions(.f16, .Promote, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV);
			SetOperationActions(.f16, .Custom, ISD.FABS, ISD.FNEG, ISD.FCOPYSIGN, ISD.FP_ROUND);
			SetOperationAction(ISD.FP_EXTEND, .Custom, .f32, .f64);
			SetOperationActions(.f16, .Promote, ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FMA, ISD.STRICT_FMINNUM,
				ISD.STRICT_FMAXNUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FSQRT, ISD.STRICT_FPOW, ISD.STRICT_FLDEXP, ISD.STRICT_FLOG,
				ISD.STRICT_FLOG2, ISD.STRICT_FLOG10, ISD.STRICT_FEXP, ISD.STRICT_FEXP2, ISD.STRICT_FCEIL, ISD.STRICT_FFLOOR, ISD.STRICT_FNEARBYINT,
				ISD.STRICT_FRINT, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FTRUNC);
			SetOperationActions(.f16, .Custom, ISD.STRICT_FP_ROUND, ISD.FCANONICALIZE);
			SetOperationAction(ISD.STRICT_FP_EXTEND, .Custom, .f32, .f64);
			SetOperationActions(.f16, .Expand, ISD.LLROUND, ISD.LROUND, ISD.LRINT, ISD.LLRINT);
			SetOperationActions(.f16, .Promote, ISD.STRICT_LLROUND, ISD.STRICT_LROUND, ISD.STRICT_LRINT, ISD.STRICT_LLRINT);
			// Lower this to MOVMSK plus an AND.
			SetOperationAction(ISD.FGETSIGN, .Custom, .i64, .i32);
		}
		else if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE1 && (useX87 || is64Bit))
		{
			// Use SSE for f32, x87 for f64.
			// Set up the FP register classes.
			AddRegisterClass(.f32, X86RegClass.FR32);
			if (useX87)
				AddRegisterClass(.f64, X86RegClass.RFP64);
			// Use ANDPS to simulate FABS.
			SetOperationAction(ISD.FABS, .f32, .Custom);
			// Use XORP to simulate FNEG.
			SetOperationAction(ISD.FNEG, .f32, .Custom);
			if (useX87)
				SetOperationAction(ISD.UNDEF, .f64, .Expand);
			// Use ANDPS and ORPS to simulate FCOPYSIGN.
			if (useX87)
				SetOperationAction(ISD.FCOPYSIGN, .f64, .Expand);
			SetOperationAction(ISD.FCOPYSIGN, .f32, .Custom);
			// We don't support sin/cos/fmod
			SetOperationActions(.f32, .Expand, ISD.FSIN, ISD.FCOS, ISD.FSINCOS);
			if (useX87)
			{
				// Always expand sin/cos functions even though x87 has an instruction.
				SetOperationActions(.f64, .Expand, ISD.FSIN, ISD.FCOS, ISD.FSINCOS);
			}
		}
		else if (useX87)
		{
			// f32 and f64 in x87.
			// Set up the FP register classes.
			AddRegisterClass(.f64, X86RegClass.RFP64);
			AddRegisterClass(.f32, X86RegClass.RFP32);
			for (let type in MVT[?](.f32, .f64))
			{
				SetOperationActions(type, .Expand, ISD.UNDEF, ISD.FCOPYSIGN);
				// Always expand sin/cos functions even though x87 has an instruction.
				SetOperationActions(type, .Expand, ISD.FSIN, ISD.FCOS, ISD.FSINCOS);
			}
		}
		// Expand FP32 immediates into loads from the stack, save special cases.
		if (IsTypeLegal(.f32))
		{
			if (useX87 && (GetRegClassFor(.f32).mID == X86RegClass.RFP32))
			{
				AddLegalFPImmediate(APFloat.FromFloat(0.0f));
				// FLD0
				AddLegalFPImmediate(APFloat.FromFloat(1.0f));
				// FLD1
				AddLegalFPImmediate(APFloat.Zero(.Single, true));
				// FLD0/FCHS
				AddLegalFPImmediate(APFloat.FromFloat(-1.0f));
				// FLD1/FCHS
			}
			else
				// SSE immediates.
				AddLegalFPImmediate(APFloat.FromFloat(0.0f));
			// xorps
		}
		// Expand FP64 immediates into loads from the stack, save special cases.
		if (IsTypeLegal(.f64))
		{
			if (useX87 && (GetRegClassFor(.f64).mID == X86RegClass.RFP64))
			{
				AddLegalFPImmediate(APFloat.FromDouble(0.0));
				// FLD0
				AddLegalFPImmediate(APFloat.FromDouble(1.0));
				// FLD1
				AddLegalFPImmediate(APFloat.Zero(.Double, true));
				// FLD0/FCHS
				AddLegalFPImmediate(APFloat.FromDouble(-1.0));
				// FLD1/FCHS
			}
			else
				// SSE immediates.
				AddLegalFPImmediate(APFloat.FromDouble(0.0));
			// xorpd
		}
		// Support fp16 0 immediate.
		if (IsTypeLegal(.f16))
			AddLegalFPImmediate(APFloat.Zero(.Half));
		// Handle constrained floating-point operations of scalar.
		SetOperationAction(ISD.STRICT_FADD, .Legal, .f32, .f64);
		SetOperationAction(ISD.STRICT_FSUB, .Legal, .f32, .f64);
		SetOperationAction(ISD.STRICT_FMUL, .Legal, .f32, .f64);
		SetOperationAction(ISD.STRICT_FDIV, .Legal, .f32, .f64);
		SetOperationAction(ISD.STRICT_FP_ROUND, .Legal, .f32, .f64);
		SetOperationAction(ISD.STRICT_FSQRT, .Legal, .f32, .f64);
		// We don't support FMA.
		SetOperationAction(ISD.FMA, .Expand, .f64, .f32);
		// f80 always uses X87.
		if (useX87)
		{
			AddRegisterClass(.f80, X86RegClass.RFP80);
			SetOperationActions(.f80, .Expand, ISD.UNDEF, ISD.FCOPYSIGN);
			// FLD0 and FLD1, with FCHS
			AddLegalFPImmediate(APFloat.Zero(.X87Extended));
			AddLegalFPImmediate(APFloat.Zero(.X87Extended, true));
			AddLegalFPImmediate(APFloat.FromDouble(1.0).Convert(.X87Extended));
			AddLegalFPImmediate(APFloat.FromDouble(-1.0).Convert(.X87Extended));
			// Always expand sin/cos functions even though x87 has an instruction.
			// clang-format off
			SetOperationActions(.f80, .Expand, ISD.FSIN, ISD.FCOS, ISD.FSINCOS, ISD.FTAN, ISD.FASIN, ISD.FACOS, ISD.FATAN, ISD.FATAN2, ISD.FSINH, ISD.FCOSH,
				ISD.FTANH);
			// clang-format on
			SetOperationActions(.f80, .Expand, ISD.FFLOOR, ISD.FCEIL, ISD.FTRUNC, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUNDEVEN, ISD.FMA);
			SetOperationActions(.f80, .LibCall, ISD.LROUND, ISD.LLROUND);
			SetOperationActions(.f80, .Custom, ISD.LRINT, ISD.LLRINT);
			// Handle constrained floating-point operations of scalar.
			SetOperationActions(.f80, .Legal, ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FSQRT);
			SetOperationAction(ISD.FCANONICALIZE, .f80, .Custom);
			if (IsTypeLegal(.f16))
			{
				SetOperationActions(.f80, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			}
			else
			{
				SetOperationAction(ISD.STRICT_FP_EXTEND, .f80, .Legal);
			}
			// FIXME: When the target is 64-bit, STRICT_FP_ROUND will be overwritten
			// as Custom.
			SetOperationAction(ISD.STRICT_FP_ROUND, .f80, .Legal);
		}
		// f128 uses xmm registers, but most operations require libcalls.
		if (!mSubtarget.UseSoftFloat && mSubtarget.Is64Bit && mSubtarget.HasSSE1)
		{
			AddRegisterClass(.f128, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			AddLegalFPImmediate(APFloat.Zero(.Quad));
			// xorps
			SetOperationActions(.f128, .LibCall, ISD.FADD, ISD.STRICT_FADD, ISD.FSUB, ISD.STRICT_FSUB, ISD.FDIV, ISD.STRICT_FDIV, ISD.FMUL, ISD.STRICT_FMUL,
				ISD.FMA, ISD.STRICT_FMA);
			SetOperationActions(.f128, .Custom, ISD.FABS, ISD.FNEG, ISD.FCOPYSIGN);
			// clang-format off
			SetOperationActions(.f128, .LibCall, ISD.FSIN, ISD.STRICT_FSIN, ISD.FCOS, ISD.STRICT_FCOS, ISD.FSINCOS, ISD.FTAN, ISD.STRICT_FTAN);
			// clang-format on
			// No STRICT_FSINCOS
			SetOperationActions(.f128, .LibCall, ISD.FSQRT, ISD.STRICT_FSQRT);
			SetOperationActions(.f128, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			// We need to custom handle any FP_ROUND with an f128 input, but
			// LegalizeDAG uses the result type to know when to run a custom handler.
			// So we have to list all legal floating point result types here.
			if (IsTypeLegal(.f32))
			{
				SetOperationActions(.f32, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
			}
			if (IsTypeLegal(.f64))
			{
				SetOperationActions(.f64, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
			}
			if (IsTypeLegal(.f80))
			{
				SetOperationActions(.f80, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND, ISD.FCANONICALIZE);
			}
			SetOperationAction(ISD.SETCC, .f128, .Custom);
			SetLoadExtAction(.ExtLoad, .f128, .f32, .Expand);
			SetLoadExtAction(.ExtLoad, .f128, .f64, .Expand);
			SetLoadExtAction(.ExtLoad, .f128, .f80, .Expand);
			SetTruncStoreAction(.f128, .f32, .Expand);
			SetTruncStoreAction(.f128, .f64, .Expand);
			SetTruncStoreAction(.f128, .f80, .Expand);
		}
		// Always use a library call for pow.
		SetOperationAction(ISD.FPOW, .Expand, .f32, .f64, .f80, .f128);
		SetOperationActions(.f80, .Expand, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FMINNUM, ISD.FMAXNUM);
		// Some FP actions are always expanded for vector types.
		for (let type in MVT[?](.v8f16, .v16f16, .v32f16, .v4f32, .v8f32, .v16f32, .v2f64, .v4f64, .v8f64))
		{
			// clang-format off
			SetOperationActions(type, .Expand, ISD.FSIN, ISD.FSINCOS, ISD.FCOS, ISD.FTAN, ISD.FREM, ISD.FCOPYSIGN, ISD.FPOW, ISD.FLOG, ISD.FLOG2, ISD.FLOG10,
				ISD.FEXP, ISD.FEXP2, ISD.FEXP10);
			// clang-format on
		}
		// First set operation action for all vector types to either promote
		// (for widening) or expand (for scalarization). Then we will selectively
		// turn on ones that can be effectively codegen'd.
		for (let type in MVTRange.FixedLengthVectors)
		{
			SetOperationActions(type, .Expand, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM, ISD.EXTRACT_VECTOR_ELT, ISD.INSERT_VECTOR_ELT, ISD.EXTRACT_SUBVECTOR,
				ISD.INSERT_SUBVECTOR, ISD.FMA, ISD.FFLOOR, ISD.FCEIL, ISD.FTRUNC, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUNDEVEN, ISD.SMUL_LOHI, ISD.MULHS,
				ISD.UMUL_LOHI, ISD.MULHU, ISD.SDIVREM, ISD.UDIVREM, ISD.CTPOP, ISD.CTTZ, ISD.CTLZ, ISD.ROTL, ISD.ROTR, ISD.BSWAP, ISD.SETCC, ISD.FP_TO_UINT,
				ISD.FP_TO_SINT, ISD.UINT_TO_FP, ISD.SINT_TO_FP, ISD.SIGN_EXTEND_INREG, ISD.TRUNCATE, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND,
				ISD.SELECT_CC);
			for (let inner in MVTRange.FixedLengthVectors)
			{
				SetTruncStoreAction(inner, type, .Expand);
				SetLoadExtAction(.SExtLoad, inner, type, .Expand);
				SetLoadExtAction(.ZExtLoad, inner, type, .Expand);
				// N.b. ISD::EXTLOAD legality is basically ignored except for i1-like
				// types, we have to deal with them whether we ask for Expansion or not.
				// Setting Expand causes its own optimisation problems though, so leave
				// them legal.
				if (type.Scalar == .i1)
					SetLoadExtAction(.ExtLoad, inner, type, .Expand);
				// EXTLOAD for MVT::f16 vectors is not legal because f16 vectors are
				// split/scalarized right now.
				if (type.Scalar == .f16 || type.Scalar == .bf16)
					SetLoadExtAction(.ExtLoad, inner, type, .Expand);
			}
		}
		// FIXME: In order to prevent SSE instructions being expanded to MMX ones
		// with -msoft-float, disable use of MMX as well.
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasMMX)
		{
			AddRegisterClass(.x86mmx, X86RegClass.VR64);
			// No operations on x86mmx supported, everything uses intrinsics.
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE1)
		{
			AddRegisterClass(.v4f32, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			SetOperationActions(.f32, .Custom, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM);
			SetOperationActions(.v4f32, .Custom, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN, ISD.BUILD_VECTOR, ISD.VECTOR_SHUFFLE, ISD.VSELECT, ISD.EXTRACT_VECTOR_ELT,
				ISD.SELECT, ISD.FCANONICALIZE);
			SetOperationActions(.v2f32, .Custom, ISD.LOAD, ISD.STORE, ISD.FCANONICALIZE);
			SetOperationActions(.v4f32, .Legal, ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FSQRT);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE2)
		{
			AddRegisterClass(.v2f64, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			// FIXME: Unfortunately, -soft-float and -no-implicit-float mean XMM
			// registers cannot be used even for integer operations.
			AddRegisterClass(.v16i8, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			AddRegisterClass(.v8i16, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			AddRegisterClass(.v8f16, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			AddRegisterClass(.v4i32, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			AddRegisterClass(.v2i64, mSubtarget.HasVLX ? X86RegClass.VR128X : X86RegClass.VR128);
			for (let type in MVT[?](.f64, .v4f32, .v2f64))
			{
				SetOperationActions(type, .Custom, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM);
			}
			for (let type in MVT[?](.v2i8, .v4i8, .v8i8, .v2i16, .v4i16, .v2i32))
			{
				SetOperationActions(type, .Custom, ISD.SDIV, ISD.SREM, ISD.UDIV, ISD.UREM);
			}
			SetOperationAction(ISD.MUL, .Custom, .v2i8, .v4i8, .v8i8, .v16i8, .v4i32, .v2i64);
			SetOperationActions(.v4i32, .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationActions(.v16i8, .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationActions(.v8i16, .Legal, ISD.MULHU, ISD.MULHS, ISD.MUL);
			SetOperationAction(ISD.AVGCEILU, .Legal, .v16i8, .v8i16);
			SetOperationActions(.v16i8, .Custom, ISD.SMULO, ISD.UMULO);
			SetOperationAction(ISD.UMULO, .v2i32, .Custom);
			SetOperationActions(.v2f64, .Custom, ISD.FNEG, ISD.FCANONICALIZE, ISD.FABS, ISD.FCOPYSIGN);
			SetOperationAction(ISD.LRINT, .Custom, .v4f32, .v2i32);
			SetOperationActions(.i128, .Custom, ISD.AND, ISD.OR, ISD.XOR);
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, type == .v8i16 ? LegalizeAction.Legal : .Custom, ISD.SMAX, ISD.SMIN);
				SetOperationActions(type, type == .v16i8 ? LegalizeAction.Legal : .Custom, ISD.UMAX, ISD.UMIN);
			}
			SetOperationActions(.v16i8, .Legal, ISD.UADDSAT, ISD.SADDSAT, ISD.USUBSAT, ISD.SSUBSAT);
			SetOperationActions(.v8i16, .Legal, ISD.UADDSAT, ISD.SADDSAT, ISD.USUBSAT, ISD.SSUBSAT);
			SetOperationAction(ISD.USUBSAT, .Custom, .v4i32, .v2i64);
			SetOperationAction(ISD.INSERT_VECTOR_ELT, .Custom, .v16i8, .v8i16, .v4i32, .v4f32);
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, .Custom, ISD.SETCC, ISD.CTPOP, ISD.ABS, ISD.ABDS, ISD.ABDU);
				// The condition codes aren't legal in SSE/AVX and under AVX512 we use
				// setcc all the way to isel and prefer SETGT in some isel patterns.
				SetCondCodeAction(.SETLT, type, .Custom);
				SetCondCodeAction(.SETLE, type, .Custom);
			}
			SetOperationAction(ISD.SETCC, .Custom, .v2f64, .v4f32);
			SetOperationAction(ISD.STRICT_FSETCC, .Custom, .v2f64, .v4f32);
			SetOperationAction(ISD.STRICT_FSETCCS, .Custom, .v2f64, .v4f32);
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32))
			{
				SetOperationActions(type, .Custom, ISD.SCALAR_TO_VECTOR, ISD.BUILD_VECTOR, ISD.VECTOR_SHUFFLE, ISD.VSELECT, ISD.EXTRACT_VECTOR_ELT);
			}
			for (let type in MVT[?](.v8f16, .v2f64, .v2i64))
			{
				SetOperationActions(type, .Custom, ISD.BUILD_VECTOR, ISD.VECTOR_SHUFFLE, ISD.VSELECT);
				if (type == .v2i64 && !mSubtarget.Is64Bit)
					continue;
				SetOperationActions(type, .Custom, ISD.INSERT_VECTOR_ELT, ISD.EXTRACT_VECTOR_ELT);
			}
			SetF16Action(.v8f16, .Expand);
			SetOperationActions(.v8f16, .Expand, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV);
			SetOperationActions(.v8f16, .Custom, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN);
			// Custom lower v2i64 and v2f64 selects.
			SetOperationAction(ISD.SELECT, .Custom, .v2f64, .v2i64, .v4i32, .v8i16, .v8f16, .v16i8);
			SetOperationActions(.v4i32, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT);
			SetOperationActions(.v2i32, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT);
			SetOperationAction(ISD.STRICT_FP_TO_SINT, .Custom, .v4i32, .v2i32);
			// Custom legalize these to avoid over promotion or custom promotion.
			for (let type in MVT[?](.v2i8, .v4i8, .v8i8, .v2i16, .v4i16))
			{
				SetOperationActions(type, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT);
			}
			SetOperationActions(.v4i32, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			SetOperationActions(.v2i32, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			SetOperationActions(.v4i32, .Custom, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			// Fast v2f32 UINT_TO_FP( v2i32 ) custom conversion.
			SetOperationActions(.v2f32, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.FP_EXTEND,
				ISD.STRICT_FP_EXTEND, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
			// We want to legalize this to an f64 load rather than an i64 load on
			// 64-bit targets and two 32-bit loads on a 32-bit target. Similar for
			// store.
			SetOperationAction(ISD.LOAD, .Custom, .v2i32, .v4i16, .v8i8);
			SetOperationAction(ISD.STORE, .Custom, .v2i32, .v4i16, .v8i8);
			// Add 32-bit vector stores to help vectorization opportunities.
			SetOperationAction(ISD.STORE, .Custom, .v2i16, .v4i8);
			SetOperationAction(ISD.BITCAST, .Custom, .v2i32, .v4i16, .v8i8);
			if (!mSubtarget.HasAVX512)
				SetOperationAction(ISD.BITCAST, .v16i1, .Custom);
			SetOperationAction(ISD.SIGN_EXTEND_VECTOR_INREG, .Custom, .v2i64, .v4i32, .v8i16);
			SetOperationAction(ISD.SIGN_EXTEND, .v4i64, .Custom);
			SetOperationAction(ISD.TRUNCATE, .Custom, .v2i8, .v2i16, .v2i32, .v2i64, .v4i8, .v4i16, .v4i32, .v4i64, .v8i8, .v8i16, .v8i32, .v8i64, .v16i8,
				.v16i16, .v16i32, .v16i64);
			// In the customized shift lowering, the legal v4i32/v2i64 cases
			// in AVX2 will be recognized.
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, .Custom, ISD.SRL, ISD.SHL, ISD.SRA);
				if (type == .v2i64)
					continue;
				SetOperationActions(type, .Custom, ISD.ROTL, ISD.ROTR, ISD.FSHL, ISD.FSHR);
			}
			SetOperationActions(.v2f64, .Legal, ISD.STRICT_FSQRT, ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasGFNI)
		{
			SetOperationAction(ISD.BITREVERSE, .Custom, .i8, .i16, .i32, .i64);
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationAction(ISD.BITREVERSE, type, .Custom);
			}
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSSE3)
		{
			SetOperationAction(ISD.ABS, .Legal, .v16i8, .v8i16, .v4i32);
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, .Custom, ISD.BITREVERSE, ISD.CTLZ);
			}
			// These might be better off as horizontal vector ops.
			SetOperationAction(ISD.ADD, .Custom, .i16, .i32);
			SetOperationAction(ISD.SUB, .Custom, .i16, .i32);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE41)
		{
			for (let type in MVT[?](.f32, .f64, .v4f32, .v2f64))
			{
				SetOperationActions(type, .Legal, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FTRUNC, ISD.STRICT_FTRUNC, ISD.FRINT,
					ISD.STRICT_FRINT, ISD.FNEARBYINT, ISD.STRICT_FNEARBYINT, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN);
				SetOperationAction(ISD.FROUND, type, .Custom);
			}
			SetOperationAction(ISD.SMAX, .Legal, .v16i8, .v4i32);
			SetOperationAction(ISD.UMAX, .Legal, .v8i16, .v4i32);
			SetOperationAction(ISD.SMIN, .Legal, .v16i8, .v4i32);
			SetOperationAction(ISD.UMIN, .Legal, .v8i16, .v4i32);
			SetOperationAction(ISD.UADDSAT, .v4i32, .Custom);
			SetOperationActions(.v2i64, .Custom, ISD.SADDSAT, ISD.SSUBSAT);
			// FIXME: Do we need to handle scalar-to-vector here?
			SetOperationAction(ISD.MUL, .v4i32, .Legal);
			SetOperationAction(ISD.SMULO, .v2i32, .Custom);
			// We directly match byte blends in the backend as they match the VSELECT
			// condition form.
			SetOperationAction(ISD.VSELECT, .v16i8, .Legal);
			// SSE41 brings specific instructions for doing vector sign extend even in
			// cases where we don't have SRA.
			for (let type in MVT[?](.v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, .Legal, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG);
			}
			// SSE41 also has vector sign/zero extending loads, PMOV[SZ]X
			for (let extType in LoadExtType[?](.SExtLoad, .ZExtLoad))
			{
				SetLoadExtAction(extType, .v8i16, .v8i8, .Legal);
				SetLoadExtAction(extType, .v4i32, .v4i8, .Legal);
				SetLoadExtAction(extType, .v2i64, .v2i8, .Legal);
				SetLoadExtAction(extType, .v4i32, .v4i16, .Legal);
				SetLoadExtAction(extType, .v2i64, .v2i16, .Legal);
				SetLoadExtAction(extType, .v2i64, .v2i32, .Legal);
			}
			if (mSubtarget.Is64Bit && !mSubtarget.HasAVX512)
			{
				// We need to scalarize v4i64->v432 uint_to_fp using cvtsi2ss, but we can
				// do the pre and post work in the vector domain.
				SetOperationActions(.v4i64, .Custom, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				// We need to mark SINT_TO_FP as Custom even though we want to expand it
				// so that DAG combine doesn't try to turn it into uint_to_fp.
				SetOperationActions(.v4i64, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			}
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasSSE42)
		{
			SetOperationAction(ISD.UADDSAT, .v2i64, .Custom);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasXOP)
		{
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64, .v32i8, .v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.ROTL, ISD.ROTR);
			}
			// XOP can efficiently perform BITREVERSE with VPPERM.
			for (let type in MVT[?](.i8, .i16, .i32, .i64))
				SetOperationAction(ISD.BITREVERSE, type, .Custom);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasAVX)
		{
			let hasInt256 = mSubtarget.HasInt256;
			AddRegisterClass(.v32i8, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v16i16, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v16f16, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v8i32, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v8f32, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v4i64, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			AddRegisterClass(.v4f64, mSubtarget.HasVLX ? X86RegClass.VR256X : X86RegClass.VR256);
			for (let type in MVT[?](.v8f32, .v4f64))
			{
				SetOperationActions(type, .Legal, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FTRUNC, ISD.STRICT_FTRUNC, ISD.FRINT,
					ISD.STRICT_FRINT, ISD.FNEARBYINT, ISD.STRICT_FNEARBYINT, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN);
				SetOperationActions(type, .Custom, ISD.FROUND, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM,
					ISD.FCANONICALIZE);
			}
			SetOperationAction(ISD.LRINT, .Custom, .v8f32, .v4f64);
			SetOperationActions(.i256, .Custom, ISD.AND, ISD.OR, ISD.XOR);
			// (fp_to_int:v8i16 (v8f32 ..)) requires the result type to be promoted
			// even though v8i16 is a legal type.
			SetOperationPromotedToType(ISD.FP_TO_SINT, .v8i16, .v8i32);
			SetOperationPromotedToType(ISD.FP_TO_UINT, .v8i16, .v8i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, .v8i16, .v8i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, .v8i16, .v8i32);
			SetOperationActions(.v8i32, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
			SetOperationAction(ISD.FP_EXTEND, .v8f32, .Expand);
			SetOperationAction(ISD.FP_ROUND, .v8f16, .Expand);
			SetOperationActions(.v4f64, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			SetOperationAction(ISD.STRICT_FP_ROUND, .v4f32, .Legal);
			SetOperationAction(ISD.STRICT_FADD, .Legal, .v8f32, .v4f64);
			SetOperationAction(ISD.STRICT_FSUB, .Legal, .v8f32, .v4f64);
			SetOperationAction(ISD.STRICT_FMUL, .Legal, .v8f32, .v4f64);
			SetOperationAction(ISD.STRICT_FDIV, .Legal, .v8f32, .v4f64);
			SetOperationAction(ISD.STRICT_FSQRT, .Legal, .v8f32, .v4f64);
			if (!mSubtarget.HasAVX512)
				SetOperationAction(ISD.BITCAST, .v32i1, .Custom);
			// In the customized shift lowering, the legal v8i32/v4i64 cases
			// in AVX2 will be recognized.
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.SRL, ISD.SHL, ISD.SRA, ISD.ABDS, ISD.ABDU);
				if (type == .v4i64)
					continue;
				SetOperationActions(type, .Custom, ISD.ROTL, ISD.ROTR, ISD.FSHL, ISD.FSHR);
			}
			// These types need custom splitting if their input is a 128-bit vector.
			SetOperationAction(ISD.SIGN_EXTEND, .Custom, .v8i64, .v16i32);
			SetOperationAction(ISD.ZERO_EXTEND, .Custom, .v8i64, .v16i32);
			SetOperationAction(ISD.SELECT, .Custom, .v4f64, .v4i64, .v8i32, .v16i16, .v16f16, .v32i8, .v8f32);
			for (let type in MVT[?](.v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND);
			}
			SetOperationAction(ISD.TRUNCATE, .Custom, .v32i8, .v32i16, .v32i32, .v32i64);
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.SETCC, ISD.CTPOP, ISD.CTLZ, ISD.BITREVERSE);
				// The condition codes aren't legal in SSE/AVX and under AVX512 we use
				// setcc all the way to isel and prefer SETGT in some isel patterns.
				SetCondCodeAction(.SETLT, type, .Custom);
				SetCondCodeAction(.SETLE, type, .Custom);
			}
			SetOperationAction(ISD.SETCC, .Custom, .v4f64, .v8f32);
			SetOperationAction(ISD.STRICT_FSETCC, .Custom, .v4f64, .v8f32);
			SetOperationAction(ISD.STRICT_FSETCCS, .Custom, .v4f64, .v8f32);
			if (mSubtarget.HasAnyFMA)
			{
				for (let type in MVT[?](.f32, .f64, .v4f32, .v8f32, .v2f64, .v4f64))
				{
					SetOperationActions(type, .Legal, ISD.FMA, ISD.STRICT_FMA);
				}
			}
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, hasInt256 ? LegalizeAction.Legal : .Custom, ISD.ADD, ISD.SUB);
			}
			SetOperationAction(ISD.MUL, .v4i64, .Custom);
			SetOperationAction(ISD.MUL, hasInt256 ? LegalizeAction.Legal : .Custom, .v8i32, .v16i16);
			SetOperationAction(ISD.MUL, .v32i8, .Custom);
			SetOperationActions(.v8i32, .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationActions(.v16i16, hasInt256 ? LegalizeAction.Legal : .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationActions(.v32i8, .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationAction(ISD.AVGCEILU, hasInt256 ? LegalizeAction.Legal : .Custom, .v16i16, .v32i8);
			SetOperationActions(.v32i8, .Custom, ISD.SMULO, ISD.UMULO);
			SetOperationActions(.v4i64, .Custom, ISD.ABS, ISD.SMAX, ISD.UMAX, ISD.SMIN, ISD.UMIN);
			SetOperationActions(.v32i8, hasInt256 ? LegalizeAction.Legal : .Custom, ISD.UADDSAT, ISD.SADDSAT, ISD.USUBSAT, ISD.SSUBSAT);
			SetOperationActions(.v16i16, hasInt256 ? LegalizeAction.Legal : .Custom, ISD.UADDSAT, ISD.SADDSAT, ISD.USUBSAT, ISD.SSUBSAT);
			SetOperationActions(.v8i32, .Custom, ISD.UADDSAT, ISD.USUBSAT);
			SetOperationActions(.v4i64, .Custom, ISD.UADDSAT, ISD.USUBSAT);
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32))
			{
				SetOperationActions(type, hasInt256 ? LegalizeAction.Legal : .Custom, ISD.ABS, ISD.SMAX, ISD.UMAX, ISD.SMIN, ISD.UMIN);
			}
			for (let type in MVT[?](.v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG);
			}
			if (hasInt256)
			{
				// The custom lowering for UINT_TO_FP for v8i32 becomes interesting
				// when we have a 256bit-wide blend with immediate.
				SetOperationActions(.v8i32, .Custom, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				// AVX2 also has wider vector sign/zero extending loads, VPMOV[SZ]X
				for (let extType in LoadExtType[?](.SExtLoad, .ZExtLoad))
				{
					SetLoadExtAction(extType, .v16i16, .v16i8, .Legal);
					SetLoadExtAction(extType, .v8i32, .v8i8, .Legal);
					SetLoadExtAction(extType, .v4i64, .v4i8, .Legal);
					SetLoadExtAction(extType, .v8i32, .v8i16, .Legal);
					SetLoadExtAction(extType, .v4i64, .v4i16, .Legal);
					SetLoadExtAction(extType, .v4i64, .v4i32, .Legal);
				}
			}
			for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64, .v4f32, .v8f32, .v2f64, .v4f64))
			{
				SetOperationAction(ISD.MLOAD, type, mSubtarget.HasVLX ? LegalizeAction.Legal : .Custom);
				SetOperationAction(ISD.MSTORE, type, .Legal);
			}
			// Extract subvector is special because the value type
			// (result) is 128-bit but the source is 256-bit wide.
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64, .v8f16, .v4f32, .v2f64))
			{
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, type, .Legal);
			}
			// Custom lower several nodes for 256-bit types.
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32, .v4i64, .v16f16, .v8f32, .v4f64))
			{
				SetOperationActions(type, .Custom, ISD.BUILD_VECTOR, ISD.VECTOR_SHUFFLE, ISD.VSELECT, ISD.INSERT_VECTOR_ELT, ISD.EXTRACT_VECTOR_ELT,
					ISD.SCALAR_TO_VECTOR);
				SetOperationAction(ISD.INSERT_SUBVECTOR, type, .Legal);
				SetOperationActions(type, .Custom, ISD.CONCAT_VECTORS, ISD.STORE);
			}
			SetF16Action(.v16f16, .Expand);
			SetOperationActions(.v16f16, .Custom, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN);
			SetOperationActions(.v16f16, .Expand, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV);
			if (hasInt256)
			{
				SetOperationAction(ISD.VSELECT, .v32i8, .Legal);
				// Custom legalize 2x32 to get a little better code.
				SetOperationAction(ISD.MGATHER, .Custom, .v2f32, .v2i32);
				for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64, .v4f32, .v8f32, .v2f64, .v4f64))
					SetOperationAction(ISD.MGATHER, type, .Custom);
			}
		}
		if (!mSubtarget.UseSoftFloat && !mSubtarget.HasFP16 && mSubtarget.HasF16C)
		{
			for (let type in MVT[?](.f16, .v2f16, .v4f16, .v8f16))
			{
				SetOperationActions(type, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
			}
			for (let type in MVT[?](.f32, .v2f32, .v4f32, .v8f32))
			{
				SetOperationActions(type, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			}
			for (let opcode in int32[?](ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV))
			{
				SetOperationPromotedToType(opcode, .v8f16, .v8f32);
				SetOperationPromotedToType(opcode, .v16f16, .v16f32);
			}
			SetOperationAction(ISD.SETCC, .Custom, .v8f16, .v16f16);
		}
		// This block controls legalization of the mask vector sizes that are
		// available with AVX512. 512-bit vectors are in a separate block controlled
		// by useAVX512Regs.
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasAVX512)
		{
			AddRegisterClass(.v1i1, X86RegClass.VK1);
			AddRegisterClass(.v2i1, X86RegClass.VK2);
			AddRegisterClass(.v4i1, X86RegClass.VK4);
			AddRegisterClass(.v8i1, X86RegClass.VK8);
			AddRegisterClass(.v16i1, X86RegClass.VK16);
			SetOperationActions(.v1i1, .Custom, ISD.SELECT, ISD.EXTRACT_VECTOR_ELT, ISD.BUILD_VECTOR);
			SetOperationPromotedToType(ISD.FP_TO_SINT, .v8i1, .v8i32);
			SetOperationPromotedToType(ISD.FP_TO_UINT, .v8i1, .v8i32);
			SetOperationPromotedToType(ISD.FP_TO_SINT, .v4i1, .v4i32);
			SetOperationPromotedToType(ISD.FP_TO_UINT, .v4i1, .v4i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, .v8i1, .v8i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, .v8i1, .v8i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, .v4i1, .v4i32);
			SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, .v4i1, .v4i32);
			SetOperationActions(.v2i1, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT);
			SetOperationAction(ISD.FCANONICALIZE, .Custom, .v8f16, .v16f16, .v32f16);
			// There is no byte sized k-register load or store without AVX512DQ.
			if (!mSubtarget.HasDQI)
			{
				SetOperationAction(ISD.LOAD, .Custom, .v1i1, .v2i1, .v4i1, .v8i1);
				SetOperationAction(ISD.STORE, .Custom, .v1i1, .v2i1, .v4i1, .v8i1);
			}
			// Extends of v16i1/v8i1/v4i1/v2i1 to 128-bit vectors.
			for (let type in MVT[?](.v16i8, .v8i16, .v4i32, .v2i64))
			{
				SetOperationActions(type, .Custom, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND);
			}
			for (let type in MVT[?](.v1i1, .v2i1, .v4i1, .v8i1, .v16i1))
				SetOperationAction(ISD.VSELECT, type, .Expand);
			for (let type in MVT[?](.v2i1, .v4i1, .v8i1, .v16i1))
			{
				SetOperationActions(type, .Custom, ISD.SETCC, ISD.SELECT, ISD.TRUNCATE, ISD.BUILD_VECTOR, ISD.CONCAT_VECTORS, ISD.EXTRACT_VECTOR_ELT,
					ISD.INSERT_SUBVECTOR, ISD.INSERT_VECTOR_ELT, ISD.VECTOR_SHUFFLE);
			}
			for (let type in MVT[?](.v1i1, .v2i1, .v4i1, .v8i1))
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, type, .Custom);
		}
		if (mSubtarget.HasDQI && mSubtarget.HasVLX)
		{
			for (let type in MVT[?](.v4f32, .v8f32, .v2f64, .v4f64))
			{
				SetOperationActions(type, .Legal, ISD.LRINT, ISD.LLRINT);
			}
		}
		// This block controls legalization for 512-bit operations with 8/16/32/64 bit
		// elements. 512-bits can be disabled based on prefer-vector-width and
		// required-vector-width function attributes.
		if (!mSubtarget.UseSoftFloat && mSubtarget.UseAVX512Regs)
		{
			let hasBWI = mSubtarget.HasBWI;
			AddRegisterClass(.v16i32, X86RegClass.VR512);
			AddRegisterClass(.v16f32, X86RegClass.VR512);
			AddRegisterClass(.v8i64, X86RegClass.VR512);
			AddRegisterClass(.v8f64, X86RegClass.VR512);
			AddRegisterClass(.v32i16, X86RegClass.VR512);
			AddRegisterClass(.v32f16, X86RegClass.VR512);
			AddRegisterClass(.v64i8, X86RegClass.VR512);
			for (let extType in LoadExtType[?](.ZExtLoad, .SExtLoad))
			{
				SetLoadExtAction(extType, .v16i32, .v16i8, .Legal);
				SetLoadExtAction(extType, .v16i32, .v16i16, .Legal);
				SetLoadExtAction(extType, .v8i64, .v8i8, .Legal);
				SetLoadExtAction(extType, .v8i64, .v8i16, .Legal);
				SetLoadExtAction(extType, .v8i64, .v8i32, .Legal);
				if (hasBWI)
					SetLoadExtAction(extType, .v32i16, .v32i8, .Legal);
			}
			for (let type in MVT[?](.v16f32, .v8f64))
			{
				SetOperationActions(type, .Custom, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM, ISD.FNEG, ISD.FABS);
				SetOperationActions(type, .Legal, ISD.FMA, ISD.STRICT_FMA);
				SetOperationActions(type, .Custom, ISD.FCOPYSIGN, ISD.FCANONICALIZE);
			}
			SetOperationAction(ISD.LRINT, mSubtarget.HasDQI ? LegalizeAction.Legal : .Custom, .v16f32, .v8f64);
			if (mSubtarget.HasDQI)
				SetOperationAction(ISD.LLRINT, .v8f64, .Legal);
			SetOperationActions(.i512, .Custom, ISD.AND, ISD.OR, ISD.XOR);
			for (let type in MVT[?](.v16i1, .v16i8))
			{
				SetOperationPromotedToType(ISD.FP_TO_SINT, type, .v16i32);
				SetOperationPromotedToType(ISD.FP_TO_UINT, type, .v16i32);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, type, .v16i32);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, type, .v16i32);
			}
			for (let type in MVT[?](.v16i16, .v16i32))
			{
				SetOperationActions(type, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT);
			}
			SetOperationActions(.v16i32, .Custom, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP);
			SetOperationActions(.v8f64, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			SetOperationAction(ISD.STRICT_FADD, .Legal, .v16f32, .v8f64);
			SetOperationAction(ISD.STRICT_FSUB, .Legal, .v16f32, .v8f64);
			SetOperationAction(ISD.STRICT_FMUL, .Legal, .v16f32, .v8f64);
			SetOperationAction(ISD.STRICT_FDIV, .Legal, .v16f32, .v8f64);
			SetOperationAction(ISD.STRICT_FSQRT, .Legal, .v16f32, .v8f64);
			SetOperationAction(ISD.STRICT_FP_ROUND, .v8f32, .Legal);
			SetTruncStoreAction(.v8i64, .v8i8, .Legal);
			SetTruncStoreAction(.v8i64, .v8i16, .Legal);
			SetTruncStoreAction(.v8i64, .v8i32, .Legal);
			SetTruncStoreAction(.v16i32, .v16i8, .Legal);
			SetTruncStoreAction(.v16i32, .v16i16, .Legal);
			if (hasBWI)
				SetTruncStoreAction(.v32i16, .v32i8, .Legal);
			// With 512-bit vectors and no VLX, we prefer to widen MLOAD/MSTORE
			// to 512-bit rather than use the AVX2 instructions so that we can use
			// k-masks.
			if (!mSubtarget.HasVLX)
			{
				for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64, .v4f32, .v8f32, .v2f64, .v4f64))
				{
					SetOperationActions(type, .Custom, ISD.MLOAD, ISD.MSTORE);
				}
			}
			SetOperationAction(ISD.TRUNCATE, .Legal, .v8i32, .v16i16);
			SetOperationAction(ISD.TRUNCATE, .v32i8, hasBWI ? LegalizeAction.Legal : .Custom);
			SetOperationAction(ISD.ZERO_EXTEND, .Custom, .v32i16, .v16i32, .v8i64);
			SetOperationAction(ISD.ANY_EXTEND, .Custom, .v32i16, .v16i32, .v8i64);
			SetOperationAction(ISD.SIGN_EXTEND, .Custom, .v32i16, .v16i32, .v8i64);
			if (hasBWI)
			{
				// Extends from v64i1 masks to 512-bit vectors.
				SetOperationActions(.v64i8, .Custom, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND);
			}
			for (let type in MVT[?](.v16f32, .v8f64))
			{
				SetOperationActions(type, .Legal, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FTRUNC, ISD.STRICT_FTRUNC, ISD.FRINT,
					ISD.STRICT_FRINT, ISD.FNEARBYINT, ISD.STRICT_FNEARBYINT, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN);
				SetOperationAction(ISD.FROUND, type, .Custom);
			}
			for (let type in MVT[?](.v32i16, .v16i32, .v8i64))
			{
				SetOperationActions(type, .Custom, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG);
			}
			SetOperationActions(.v32i16, hasBWI ? LegalizeAction.Legal : .Custom, ISD.ADD, ISD.SUB);
			SetOperationActions(.v64i8, hasBWI ? LegalizeAction.Legal : .Custom, ISD.ADD, ISD.SUB);
			SetOperationAction(ISD.MUL, .v8i64, .Custom);
			SetOperationAction(ISD.MUL, .v16i32, .Legal);
			SetOperationAction(ISD.MUL, .v32i16, hasBWI ? LegalizeAction.Legal : .Custom);
			SetOperationAction(ISD.MUL, .v64i8, .Custom);
			SetOperationActions(.v16i32, .Custom, ISD.MULHU, ISD.MULHS);
			SetOperationActions(.v32i16, hasBWI ? LegalizeAction.Legal : .Custom, ISD.MULHS, ISD.MULHU);
			SetOperationActions(.v64i8, .Custom, ISD.MULHS, ISD.MULHU);
			SetOperationAction(ISD.AVGCEILU, hasBWI ? LegalizeAction.Legal : .Custom, .v32i16, .v64i8);
			SetOperationActions(.v64i8, .Custom, ISD.SMULO, ISD.UMULO);
			for (let type in MVT[?](.v64i8, .v32i16, .v16i32, .v8i64))
			{
				SetOperationActions(type, .Custom, ISD.SRL, ISD.SHL, ISD.SRA, ISD.ROTL, ISD.ROTR, ISD.SETCC, ISD.ABDS, ISD.ABDU, ISD.BITREVERSE);
				// The condition codes aren't legal in SSE/AVX and under AVX512 we use
				// setcc all the way to isel and prefer SETGT in some isel patterns.
				SetCondCodeAction(.SETLT, type, .Custom);
				SetCondCodeAction(.SETLE, type, .Custom);
			}
			SetOperationAction(ISD.SETCC, .Custom, .v8f64, .v16f32);
			SetOperationAction(ISD.STRICT_FSETCC, .Custom, .v8f64, .v16f32);
			SetOperationAction(ISD.STRICT_FSETCCS, .Custom, .v8f64, .v16f32);
			for (let type in MVT[?](.v16i32, .v8i64))
			{
				SetOperationActions(type, .Legal, ISD.SMAX, ISD.UMAX, ISD.SMIN, ISD.UMIN, ISD.ABS);
				SetOperationAction(ISD.CTPOP, type, .Custom);
			}
			for (let type in MVT[?](.v64i8, .v32i16))
			{
				SetOperationAction(ISD.ABS, type, hasBWI ? LegalizeAction.Legal : .Custom);
				SetOperationAction(ISD.CTPOP, type, mSubtarget.HasBITALG ? LegalizeAction.Legal : .Custom);
				SetOperationAction(ISD.CTLZ, type, .Custom);
				SetOperationActions(type, hasBWI ? LegalizeAction.Legal : .Custom, ISD.SMAX, ISD.UMAX, ISD.SMIN, ISD.UMIN, ISD.UADDSAT, ISD.SADDSAT,
					ISD.USUBSAT, ISD.SSUBSAT);
			}
			SetOperationActions(.v64i8, .Custom, ISD.FSHL, ISD.FSHR);
			SetOperationActions(.v32i16, .Custom, ISD.FSHL, ISD.FSHR);
			SetOperationActions(.v16i32, .Custom, ISD.FSHL, ISD.FSHR);
			if (mSubtarget.HasDQI || mSubtarget.HasFP16)
				for (let opcode in int32[?](ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT))
					SetOperationAction(opcode, .v8i64, .Custom);
			if (mSubtarget.HasDQI)
				SetOperationAction(ISD.MUL, .v8i64, .Legal);
			if (mSubtarget.HasCDI)
			{
				// NonVLX sub-targets extend 128/256 vectors to use the 512 version.
				for (let type in MVT[?](.v16i32, .v8i64))
				{
					SetOperationAction(ISD.CTLZ, type, .Legal);
				}
			}
			// Subtarget.hasCDI()
			if (mSubtarget.HasVPOPCNTDQ)
			{
				for (let type in MVT[?](.v16i32, .v8i64))
					SetOperationAction(ISD.CTPOP, type, .Legal);
			}
			// Extract subvector is special because the value type
			// (result) is 256-bit but the source is 512-bit wide.
			// 128-bit was made Legal under AVX1.
			for (let type in MVT[?](.v32i8, .v16i16, .v8i32, .v4i64, .v16f16, .v8f32, .v4f64))
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, type, .Legal);
			for (let type in MVT[?](.v64i8, .v32i16, .v16i32, .v8i64, .v32f16, .v16f32, .v8f64))
			{
				SetOperationAction(ISD.CONCAT_VECTORS, type, .Custom);
				SetOperationAction(ISD.INSERT_SUBVECTOR, type, .Legal);
				SetOperationActions(type, .Custom, ISD.SELECT, ISD.VSELECT, ISD.BUILD_VECTOR, ISD.EXTRACT_VECTOR_ELT, ISD.VECTOR_SHUFFLE, ISD.SCALAR_TO_VECTOR,
					ISD.INSERT_VECTOR_ELT);
			}
			SetF16Action(.v32f16, .Expand);
			SetOperationActions(.v16f16, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
			SetOperationActions(.v16f32, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			for (let opcode in int32[?](ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV))
				SetOperationPromotedToType(opcode, .v32f16, .v32f32);
			SetOperationAction(ISD.SETCC, .v32f16, .Custom);
			for (let type in MVT[?](.v16i32, .v8i64, .v16f32, .v8f64))
			{
				SetOperationActions(type, .Legal, ISD.MLOAD, ISD.MSTORE);
				SetOperationActions(type, .Custom, ISD.MGATHER, ISD.MSCATTER);
			}
			if (hasBWI)
			{
				for (let type in MVT[?](.v64i8, .v32i16))
				{
					SetOperationActions(type, .Legal, ISD.MLOAD, ISD.MSTORE);
				}
			}
			else
			{
				SetOperationAction(ISD.STORE, .Custom, .v32i16, .v64i8);
			}
			if (mSubtarget.HasVBMI2)
			{
				for (let type in MVT[?](.v32i16, .v16i32, .v8i64))
				{
					SetOperationActions(type, .Legal, ISD.FSHL, ISD.FSHR);
				}
				SetOperationActions(.v32i16, .Custom, ISD.ROTL, ISD.ROTR);
			}
			SetOperationActions(.v32f16, .Custom, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN);
		}
		// useAVX512Regs
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasVBMI2)
		{
			for (let type in MVT[?](.v8i16, .v4i32, .v2i64, .v16i16, .v8i32, .v4i64))
			{
				SetOperationActions(type, mSubtarget.HasVLX ? LegalizeAction.Legal : .Custom, ISD.FSHL, ISD.FSHR);
			}
		}
		// This block controls legalization for operations that don't have
		// pre-AVX512 equivalents. Without VLX we use 512-bit operations for
		// narrower widths.
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasAVX512)
		{
			for (let type in MVT[?](.f16, .f32, .f64, .v8f16, .v4f32, .v2f64, .v16f16, .v8f32, .v4f64, .v32f16, .v16f32, .v8f64))
				SetOperationAction(ISD.FLDEXP, type, .Custom);
			// These operations are handled on non-VLX by artificially widening in
			// isel patterns.
			SetOperationAction(ISD.STRICT_FP_TO_UINT, .Custom, .v8i32, .v4i32, .v2i32);
			if (mSubtarget.HasDQI)
			{
				// Fast v2f32 SINT_TO_FP( v2i64 ) custom conversion.
				// v2f32 UINT_TO_FP is already custom under SSE2.
				// v2i64 FP_TO_S/UINT(v2f32) custom conversion.
				SetOperationActions(.v2f32, .Custom, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT);
			}
			for (let type in MVT[?](.v2i64, .v4i64))
			{
				SetOperationActions(type, .Legal, ISD.SMAX, ISD.UMAX, ISD.SMIN, ISD.UMIN, ISD.ABS);
			}
			for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64))
			{
				SetOperationActions(type, .Custom, ISD.ROTL, ISD.ROTR);
			}
			// Custom legalize 2x32 to get a little better code.
			SetOperationAction(ISD.MSCATTER, .Custom, .v2f32, .v2i32);
			for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64, .v4f32, .v8f32, .v2f64, .v4f64))
				SetOperationAction(ISD.MSCATTER, type, .Custom);
			if (mSubtarget.HasDQI)
			{
				for (let opcode in int32[?](ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT))
				{
					SetOperationAction(opcode, .Custom, .v2i64, .v4i64);
				}
				SetOperationAction(ISD.MUL, .Legal, .v2i64, .v4i64);
			}
			if (mSubtarget.HasCDI)
			{
				for (let type in MVT[?](.i256, .i512))
				{
					if (type == .i512 && !mSubtarget.UseAVX512Regs)
						continue;
					SetOperationActions(type, .Custom, ISD.CTLZ, ISD.CTTZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTTZ_ZERO_UNDEF);
				}
				for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64))
				{
					SetOperationAction(ISD.CTLZ, type, .Legal);
				}
			}
			// Subtarget.hasCDI()
			if (mSubtarget.HasVPOPCNTDQ)
			{
				for (let type in MVT[?](.v4i32, .v8i32, .v2i64, .v4i64))
					SetOperationAction(ISD.CTPOP, type, .Legal);
			}
			// We can try to convert vectors to different sizes to leverage legal
			// `vpcompress` cases. So we mark these supported vector sizes as Custom and
			// then specialize to Legal below.
			for (let type in MVT[?](.v8i32, .v8f32, .v4i32, .v4f32, .v4i64, .v4f64, .v2i64, .v2f64, .v16i8, .v8i16, .v16i16, .v8i8))
				SetOperationAction(ISD.VECTOR_COMPRESS, type, .Custom);
			// Legal vpcompress depends on various AVX512 extensions.
			// Legal in AVX512F
			for (let type in MVT[?](.v16i32, .v16f32, .v8i64, .v8f64))
				SetOperationAction(ISD.VECTOR_COMPRESS, type, .Legal);
			// Legal in AVX512F + AVX512VL
			if (mSubtarget.HasVLX)
				for (let type in MVT[?](.v8i32, .v8f32, .v4i32, .v4f32, .v4i64, .v4f64, .v2i64, .v2f64))
					SetOperationAction(ISD.VECTOR_COMPRESS, type, .Legal);
			// Legal in AVX512F + AVX512VBMI2
			if (mSubtarget.HasVBMI2)
				for (let type in MVT[?](.v32i16, .v64i8))
					SetOperationAction(ISD.VECTOR_COMPRESS, type, .Legal);
			// Legal in AVX512F + AVX512VL + AVX512VBMI2
			if (mSubtarget.HasVBMI2 && mSubtarget.HasVLX)
				for (let type in MVT[?](.v16i8, .v8i16, .v32i8, .v16i16))
					SetOperationAction(ISD.VECTOR_COMPRESS, type, .Legal);
		}
		// This block control legalization of v32i1/v64i1 which are available with
		// AVX512BW..
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasBWI)
		{
			AddRegisterClass(.v32i1, X86RegClass.VK32);
			AddRegisterClass(.v64i1, X86RegClass.VK64);
			for (let type in MVT[?](.v32i1, .v64i1))
			{
				SetOperationAction(ISD.VSELECT, type, .Expand);
				SetOperationActions(type, .Custom, ISD.TRUNCATE, ISD.SETCC, ISD.EXTRACT_VECTOR_ELT, ISD.INSERT_VECTOR_ELT, ISD.SELECT, ISD.BUILD_VECTOR,
					ISD.VECTOR_SHUFFLE, ISD.CONCAT_VECTORS, ISD.INSERT_SUBVECTOR);
			}
			for (let type in MVT[?](.v16i1, .v32i1))
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, type, .Custom);
			// Extends from v32i1 masks to 256-bit vectors.
			SetOperationActions(.v32i8, .Custom, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND);
			for (let type in MVT[?](.v32i8, .v16i8, .v16i16, .v8i16, .v16f16, .v8f16))
			{
				SetOperationActions(type, mSubtarget.HasVLX ? LegalizeAction.Legal : .Custom, ISD.MLOAD, ISD.MSTORE);
			}
			// These operations are handled on non-VLX by artificially widening in
			// isel patterns.
			// TODO: Custom widen in lowering on non-VLX and drop the isel patterns?
			if (mSubtarget.HasBITALG)
			{
				for (let type in MVT[?](.v16i8, .v32i8, .v8i16, .v16i16))
					SetOperationAction(ISD.CTPOP, type, .Legal);
			}
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasFP16)
		{
			void SetGroup(MVT type)
			{
				SetOperationActions(type, .Legal, ISD.FADD, ISD.STRICT_FADD, ISD.FSUB, ISD.STRICT_FSUB, ISD.FMUL, ISD.STRICT_FMUL, ISD.FDIV, ISD.STRICT_FDIV,
					ISD.FSQRT, ISD.STRICT_FSQRT, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FTRUNC, ISD.STRICT_FTRUNC, ISD.FRINT,
					ISD.STRICT_FRINT, ISD.FNEARBYINT, ISD.STRICT_FNEARBYINT, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN);
				SetOperationAction(ISD.FROUND, type, .Custom);
				SetOperationActions(type, .Legal, ISD.LOAD, ISD.STORE, ISD.FMA, ISD.STRICT_FMA, ISD.VSELECT);
				SetOperationActions(type, .Custom, ISD.BUILD_VECTOR, ISD.SELECT, ISD.FNEG, ISD.FABS, ISD.FCOPYSIGN, ISD.EXTRACT_VECTOR_ELT, ISD.VECTOR_SHUFFLE,
					ISD.SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS);
			}
			// AVX512_FP16 scalar operations
			SetGroup(.f16);
			SetOperationActions(.f16, .Promote, ISD.FREM, ISD.STRICT_FREM);
			SetOperationActions(.f16, .Expand, ISD.SELECT_CC, ISD.BR_CC);
			SetOperationAction(ISD.STRICT_FROUND, .f16, .Promote);
			SetOperationActions(.f16, .Legal, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN);
			SetOperationActions(.f16, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM);
			SetOperationActions(.f32, .Legal, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			SetOperationActions(.f16, .Legal, ISD.LRINT, ISD.LLRINT);
			SetCondCodeAction(.SETOEQ, .f16, .Expand);
			SetCondCodeAction(.SETUNE, .f16, .Expand);
			if (mSubtarget.UseAVX512Regs)
			{
				SetGroup(.v32f16);
				SetOperationAction(ISD.SCALAR_TO_VECTOR, .v32f16, .Custom);
				SetOperationActions(.v32i16, .Legal, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				SetOperationActions(.v16f16, .Legal, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
				SetOperationAction(ISD.FP_EXTEND, .v16f32, .Custom);
				SetOperationAction(ISD.STRICT_FP_EXTEND, .v16f32, .Legal);
				SetOperationAction(ISD.FP_EXTEND, .v8f64, .Custom);
				SetOperationAction(ISD.STRICT_FP_EXTEND, .v8f64, .Legal);
				SetOperationAction(ISD.INSERT_VECTOR_ELT, .v32f16, .Custom);
				SetOperationActions(.v32i16, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
				SetOperationPromotedToType(ISD.FP_TO_SINT, .v32i8, .v32i16);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, .v32i8, .v32i16);
				SetOperationPromotedToType(ISD.FP_TO_UINT, .v32i8, .v32i16);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, .v32i8, .v32i16);
				SetOperationPromotedToType(ISD.FP_TO_SINT, .v32i1, .v32i16);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_SINT, .v32i1, .v32i16);
				SetOperationPromotedToType(ISD.FP_TO_UINT, .v32i1, .v32i16);
				SetOperationPromotedToType(ISD.STRICT_FP_TO_UINT, .v32i1, .v32i16);
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, .v16f16, .Legal);
				SetOperationAction(ISD.INSERT_SUBVECTOR, .v32f16, .Legal);
				SetOperationAction(ISD.CONCAT_VECTORS, .v32f16, .Custom);
				SetLoadExtAction(.ExtLoad, .v8f64, .v8f16, .Legal);
				SetLoadExtAction(.ExtLoad, .v16f32, .v16f16, .Legal);
				SetOperationActions(.v32f16, .Custom, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM);
				SetOperationAction(ISD.LRINT, .v32f16, .Legal);
				SetOperationAction(ISD.LLRINT, .v8f16, .Legal);
			}
			SetOperationActions(.v8i16, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
			if (mSubtarget.HasVLX)
			{
				SetGroup(.v8f16);
				SetGroup(.v16f16);
				SetOperationAction(ISD.SCALAR_TO_VECTOR, .v8f16, .Legal);
				SetOperationAction(ISD.SCALAR_TO_VECTOR, .v16f16, .Custom);
				SetOperationActions(.v16i16, .Legal, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
				SetOperationActions(.v8i16, .Legal, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP);
				SetOperationActions(.v16i16, .Legal, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				SetOperationActions(.v8i16, .Legal, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				SetOperationActions(.v8f16, .Legal, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
				SetOperationAction(ISD.FP_EXTEND, .v8f32, .Custom);
				SetOperationAction(ISD.STRICT_FP_EXTEND, .v8f32, .Legal);
				SetOperationAction(ISD.FP_EXTEND, .v4f64, .Custom);
				SetOperationAction(ISD.STRICT_FP_EXTEND, .v4f64, .Legal);
				// INSERT_VECTOR_ELT v8f16 extended to VECTOR_SHUFFLE
				SetOperationAction(ISD.INSERT_VECTOR_ELT, .Custom, .v8f16, .v16f16);
				SetOperationAction(ISD.EXTRACT_SUBVECTOR, .v8f16, .Legal);
				SetOperationAction(ISD.INSERT_SUBVECTOR, .v16f16, .Legal);
				SetOperationAction(ISD.CONCAT_VECTORS, .v16f16, .Custom);
				SetLoadExtAction(.ExtLoad, .v4f64, .v4f16, .Legal);
				SetLoadExtAction(.ExtLoad, .v2f64, .v2f16, .Legal);
				SetLoadExtAction(.ExtLoad, .v8f32, .v8f16, .Legal);
				SetLoadExtAction(.ExtLoad, .v4f32, .v4f16, .Legal);
				// Need to custom widen these to prevent scalarization.
				SetOperationActions(.v4f16, .Custom, ISD.LOAD, ISD.STORE);
				SetOperationActions(.v8f16, .Custom, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM);
				SetOperationActions(.v16f16, .Custom, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM);
				SetOperationAction(ISD.LRINT, .Legal, .v8f16, .v16f16);
			}
		}
		if (!mSubtarget.UseSoftFloat && (mSubtarget.HasAVXNECONVERT || mSubtarget.HasBF16))
		{
			AddRegisterClass(.v8bf16, mSubtarget.HasAVX512 ? X86RegClass.VR128X : X86RegClass.VR128);
			AddRegisterClass(.v16bf16, mSubtarget.HasAVX512 ? X86RegClass.VR256X : X86RegClass.VR256);
			// We set the type action of bf16 to TypeSoftPromoteHalf, but we don't
			// provide the method to promote BUILD_VECTOR and INSERT_VECTOR_ELT.
			// Set the operation action Custom to do the customization later.
			SetOperationActions(.bf16, .Custom, ISD.BUILD_VECTOR, ISD.INSERT_VECTOR_ELT);
			for (let type in MVT[?](.v8bf16, .v16bf16))
			{
				SetF16Action(type, .Expand);
				if (!mSubtarget.HasBF16)
					SetOperationAction(ISD.VSELECT, type, .Custom);
				SetOperationActions(type, .Custom, ISD.BUILD_VECTOR, ISD.VECTOR_SHUFFLE);
				SetOperationAction(ISD.INSERT_SUBVECTOR, type, .Legal);
				SetOperationAction(ISD.CONCAT_VECTORS, type, .Custom);
			}
			for (let opcode in int32[?](ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV))
			{
				SetOperationPromotedToType(opcode, .v8bf16, .v8f32);
				SetOperationPromotedToType(opcode, .v16bf16, .v16f32);
			}
			SetOperationAction(ISD.SETCC, .Custom, .v8bf16, .v16bf16);
			SetOperationAction(ISD.FP_ROUND, .v8bf16, .Custom);
			AddLegalFPImmediate(APFloat.Zero(.BFloat));
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasBF16 && mSubtarget.UseAVX512Regs)
		{
			AddRegisterClass(.v32bf16, X86RegClass.VR512);
			SetF16Action(.v32bf16, .Expand);
			for (let opcode in int32[?](ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV))
				SetOperationPromotedToType(opcode, .v32bf16, .v32f32);
			SetOperationActions(.v32bf16, .Custom, ISD.SETCC, ISD.BUILD_VECTOR);
			SetOperationAction(ISD.FP_ROUND, .v16bf16, .Custom);
			SetOperationAction(ISD.VECTOR_SHUFFLE, .v32bf16, .Custom);
			SetOperationAction(ISD.INSERT_SUBVECTOR, .v32bf16, .Legal);
			SetOperationAction(ISD.CONCAT_VECTORS, .v32bf16, .Custom);
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasAVX10_2)
		{
			SetOperationActions(.v32bf16, .Legal, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FSQRT, ISD.FMA);
			SetOperationActions(.v32bf16, .Custom, ISD.SETCC, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM);
			for (let type in MVT[?](.v8bf16, .v16bf16))
			{
				SetOperationActions(type, .Legal, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FSQRT, ISD.FMA);
				SetOperationActions(type, .Custom, ISD.SETCC, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM);
			}
			for (let type in MVT[?](.f16, .f32, .f64))
			{
				SetCondCodeAction(.SETOEQ, type, .Custom);
				SetCondCodeAction(.SETUNE, type, .Custom);
			}
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasVLX)
		{
			SetTruncStoreAction(.v4i64, .v4i8, .Legal);
			SetTruncStoreAction(.v4i64, .v4i16, .Legal);
			SetTruncStoreAction(.v4i64, .v4i32, .Legal);
			SetTruncStoreAction(.v8i32, .v8i8, .Legal);
			SetTruncStoreAction(.v8i32, .v8i16, .Legal);
			SetTruncStoreAction(.v2i64, .v2i8, .Legal);
			SetTruncStoreAction(.v2i64, .v2i16, .Legal);
			SetTruncStoreAction(.v2i64, .v2i32, .Legal);
			SetTruncStoreAction(.v4i32, .v4i8, .Legal);
			SetTruncStoreAction(.v4i32, .v4i16, .Legal);
			if (mSubtarget.HasBWI)
			{
				SetTruncStoreAction(.v16i16, .v16i8, .Legal);
				SetTruncStoreAction(.v8i16, .v8i8, .Legal);
			}
			if (mSubtarget.HasFP16)
			{
				// vcvttph2[u]dq v4f16 -> v4i32/64, v2f16 -> v2i32/64
				SetOperationActions(.v2f16, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
				SetOperationActions(.v4f16, .Custom, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT);
				// vcvt[u]dq2ph v4i32/64 -> v4f16, v2i32/64 -> v2f16
				SetOperationActions(.v2f16, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				SetOperationActions(.v4f16, .Custom, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP);
				// vcvtps2phx v4f32 -> v4f16, v2f32 -> v2f16
				SetOperationActions(.v2f16, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
				SetOperationActions(.v4f16, .Custom, ISD.FP_ROUND, ISD.STRICT_FP_ROUND);
				// vcvtph2psx v4f16 -> v4f32, v2f16 -> v2f32
				SetOperationActions(.v2f16, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
				SetOperationActions(.v4f16, .Custom, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND);
			}
		}
		if (!mSubtarget.UseSoftFloat && mSubtarget.HasAMXTILE)
		{
			AddRegisterClass(.x86amx, X86RegClass.TILE);
		}
		// We want to custom lower some of our intrinsics.
		SetOperationActions(.Other, .Custom, ISD.INTRINSIC_WO_CHAIN, ISD.INTRINSIC_W_CHAIN, ISD.INTRINSIC_VOID);
		if (!mSubtarget.Is64Bit)
		{
			SetOperationAction(ISD.INTRINSIC_W_CHAIN, .i64, .Custom);
		}
		// Only custom-lower 64-bit SADDO and friends on 64-bit because we don't
		// handle type legalization for these operations here.
		//
		// FIXME: We really should do custom legalization for addition and
		// subtraction on x86-32 once PR3203 is fixed.  We really can't do much better
		// than generic legalization for 64-bit multiplication-with-overflow, though.
		for (let type in MVT[?](.i8, .i16, .i32, .i64))
		{
			if (type == .i64 && !mSubtarget.Is64Bit)
				continue;
			// Add/Sub/Mul with overflow operations are custom lowered.
			SetOperationActions(type, .Custom, ISD.SADDO, ISD.UADDO, ISD.SSUBO, ISD.USUBO, ISD.SMULO, ISD.UMULO);
			// Support carry in as value rather than glue.
			SetOperationActions(type, .Custom, ISD.UADDO_CARRY, ISD.USUBO_CARRY, ISD.SETCCCARRY, ISD.SADDO_CARRY, ISD.SSUBO_CARRY);
		}
		// Combine sin / cos into _sincos_stret if it is available.
		SetOperationAction(ISD.FSINCOS, .Expand, .f64, .f32);
		if (mSubtarget.IsTargetWin64)
		{
			SetOperationActions(.i128, .Custom, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.SINT_TO_FP, ISD.UINT_TO_FP,
				ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP);
		}
		// On 32 bit MSVC, `fmodf(f32)` is not defined - only `fmod(f64)`
		// is. We should promote the value to 64-bits to solve this.
		// This is what the CRT headers do - `fmodf` is an inline header
		// function casting to f64 and calling `fmod`.
		if (mSubtarget.Is32Bit && (mSubtarget.IsTargetWindowsMSVC || mSubtarget.IsTargetWindowsItanium))
			// clang-format off
			for (let opcode in int32[?](ISD.FACOS, ISD.STRICT_FACOS, ISD.FASIN, ISD.STRICT_FASIN, ISD.FATAN, ISD.STRICT_FATAN, ISD.FATAN2, ISD.STRICT_FATAN2, ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FCOS, ISD.STRICT_FCOS, ISD.FCOSH, ISD.STRICT_FCOSH, ISD.FEXP, ISD.STRICT_FEXP, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FREM, ISD.STRICT_FREM, ISD.FLOG, ISD.STRICT_FLOG, ISD.FLOG10, ISD.STRICT_FLOG10, ISD.FPOW, ISD.STRICT_FPOW, ISD.FSIN, ISD.STRICT_FSIN, ISD.FSINH, ISD.STRICT_FSINH, ISD.FTAN, ISD.STRICT_FTAN, ISD.FTANH, ISD.STRICT_FTANH, ISD.FMODF))
				if (IsOperationExpandOrLibCall(opcode, .f32))
					SetOperationAction(opcode, .f32, .Promote);
		// clang-format on
		// On MSVC, both 32-bit and 64-bit, ldexpf(f32) is not defined.  MinGW has
		// it, but it's just a wrapper around ldexp.
		if (mSubtarget.IsOSWindows)
		{
			for (let opcode in int32[?](ISD.FLDEXP, ISD.STRICT_FLDEXP, ISD.FFREXP))
				if (IsOperationExpand(opcode, .f32))
					SetOperationAction(opcode, .f32, .Promote);
		}
		SetOperationPromotedToType(ISD.ATOMIC_LOAD, .f16, .i16);
		SetOperationPromotedToType(ISD.ATOMIC_LOAD, .f32, .i32);
		SetOperationPromotedToType(ISD.ATOMIC_LOAD, .f64, .i64);
		// We have target-specific dag combine patterns for the following nodes:
		SetTargetDAGCombine(ISD.VECTOR_SHUFFLE, ISD.SCALAR_TO_VECTOR, ISD.INSERT_VECTOR_ELT, ISD.EXTRACT_VECTOR_ELT, ISD.CONCAT_VECTORS,
			ISD.INSERT_SUBVECTOR, ISD.EXTRACT_SUBVECTOR, ISD.BITCAST, ISD.VSELECT, ISD.SELECT, ISD.SHL, ISD.SRA, ISD.SRL, ISD.OR, ISD.AND, ISD.AVGCEILS,
			ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.BITREVERSE, ISD.ADD, ISD.SADDSAT, ISD.SSUBSAT, ISD.FADD, ISD.FSUB, ISD.FNEG, ISD.FMA,
			ISD.STRICT_FMA, ISD.FMINNUM, ISD.FMAXNUM, ISD.SUB, ISD.LOAD, ISD.LRINT, ISD.LLRINT, ISD.MLOAD, ISD.STORE, ISD.MSTORE, ISD.TRUNCATE,
			ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_INREG, ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG,
			ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.FP_TO_SINT, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.FP_TO_SINT_SAT,
			ISD.FP_TO_UINT_SAT, ISD.SETCC, ISD.MUL, ISD.XOR, ISD.MSCATTER, ISD.MGATHER, ISD.FP16_TO_FP, ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND, ISD.FP_ROUND,
			ISD.STRICT_FP_ROUND, ISD.FSHL, ISD.FSHR, ISD.INTRINSIC_VOID, ISD.INTRINSIC_WO_CHAIN, ISD.INTRINSIC_W_CHAIN);
		ComputeRegisterProperties();
		mMaxStoresPerMemset = 16;
		mMaxStoresPerMemsetOptSize = 8;
		mMaxStoresPerMemcpy = 8;
		mMaxStoresPerMemcpyOptSize = 4;
		mMaxStoresPerMemmove = 8;
		mMaxStoresPerMemmoveOptSize = 4;
		// TODO: These control memcmp expansion in CGP and could be raised higher, but
		// that needs to benchmarked and balanced with the potential use of vector
		// load/store types (PR33329, PR33914).
		mMaxLoadsPerMemcmp = 2;
		mMaxLoadsPerMemcmpOptSize = 2;
		// Default loop alignment, which can be overridden by -align-loops.
		mPrefLoopAlignment = 16;
		// An out-of-order CPU can speculatively execute past a predictable branch,
		// but a conditional move could be stalled by an expensive earlier operation.
		mPredictableSelectIsExpensive = mSubtarget.IsOutOfOrder;
		mEnableExtLdPromotion = true;
		mPrefFunctionAlignment = 16;
		// Default to having -disable-strictnode-mutation on
		mIsStrictFPEnabled = true;
	}

	static MCRegister[2] sRoundingControlRegisters = .(X86.FPCW, X86.MXCSR);
	public override Span<MCRegister> GetRoundingControlRegisters() => sRoundingControlRegisters;
	static MCRegister[1] sScratchRegisters = .(X86.R11);
	public override Span<MCRegister> GetScratchRegisters(uint32 convention) => sScratchRegisters;
}
