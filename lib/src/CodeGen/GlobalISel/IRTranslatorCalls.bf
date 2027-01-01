// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp (calls and intrinsics)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

extension IRTranslator
{
	/// The opcode for an intrinsic that only needs a definition and a use for each argument, or -1.
	static int GetSimpleOpcode(IntrinsicID id)
	{
		switch (id)
		{
		case .Acos: return TargetOpcode.G_FACOS;
		case .Asin: return TargetOpcode.G_FASIN;
		case .Atan: return TargetOpcode.G_FATAN;
		case .Atan2: return TargetOpcode.G_FATAN2;
		case .Bswap: return TargetOpcode.G_BSWAP;
		case .Bitreverse: return TargetOpcode.G_BITREVERSE;
		case .Fshl: return TargetOpcode.G_FSHL;
		case .Fshr: return TargetOpcode.G_FSHR;
		case .Ceil: return TargetOpcode.G_FCEIL;
		case .Cos: return TargetOpcode.G_FCOS;
		case .Cosh: return TargetOpcode.G_FCOSH;
		case .Ctpop: return TargetOpcode.G_CTPOP;
		case .Exp: return TargetOpcode.G_FEXP;
		case .Exp2: return TargetOpcode.G_FEXP2;
		case .Exp10: return TargetOpcode.G_FEXP10;
		case .Fabs: return TargetOpcode.G_FABS;
		case .Copysign: return TargetOpcode.G_FCOPYSIGN;
		case .Minnum: return TargetOpcode.G_FMINNUM;
		case .Maxnum: return TargetOpcode.G_FMAXNUM;
		case .Minimum: return TargetOpcode.G_FMINIMUM;
		case .Maximum: return TargetOpcode.G_FMAXIMUM;
		case .Minimumnum: return TargetOpcode.G_FMINIMUMNUM;
		case .Maximumnum: return TargetOpcode.G_FMAXIMUMNUM;
		case .Canonicalize: return TargetOpcode.G_FCANONICALIZE;
		case .Floor: return TargetOpcode.G_FFLOOR;
		case .Fma: return TargetOpcode.G_FMA;
		case .Log: return TargetOpcode.G_FLOG;
		case .Log2: return TargetOpcode.G_FLOG2;
		case .Log10: return TargetOpcode.G_FLOG10;
		case .Ldexp: return TargetOpcode.G_FLDEXP;
		case .Nearbyint: return TargetOpcode.G_FNEARBYINT;
		case .Pow: return TargetOpcode.G_FPOW;
		case .Powi: return TargetOpcode.G_FPOWI;
		case .Rint: return TargetOpcode.G_FRINT;
		case .Round: return TargetOpcode.G_INTRINSIC_ROUND;
		case .Roundeven: return TargetOpcode.G_INTRINSIC_ROUNDEVEN;
		case .Sin: return TargetOpcode.G_FSIN;
		case .Sinh: return TargetOpcode.G_FSINH;
		case .Sqrt: return TargetOpcode.G_FSQRT;
		case .Tan: return TargetOpcode.G_FTAN;
		case .Tanh: return TargetOpcode.G_FTANH;
		case .Trunc: return TargetOpcode.G_INTRINSIC_TRUNC;
		case .Readcyclecounter: return TargetOpcode.G_READCYCLECOUNTER;
		case .Readsteadycounter: return TargetOpcode.G_READSTEADYCOUNTER;
		case .Ptrmask: return TargetOpcode.G_PTRMASK;
		case .Lrint: return TargetOpcode.G_INTRINSIC_LRINT;
		case .Llrint: return TargetOpcode.G_INTRINSIC_LLRINT;
		case .VectorReduceFmin: return TargetOpcode.G_VECREDUCE_FMIN;
		case .VectorReduceFmax: return TargetOpcode.G_VECREDUCE_FMAX;
		case .VectorReduceFminimum: return TargetOpcode.G_VECREDUCE_FMINIMUM;
		case .VectorReduceFmaximum: return TargetOpcode.G_VECREDUCE_FMAXIMUM;
		case .VectorReduceAdd: return TargetOpcode.G_VECREDUCE_ADD;
		case .VectorReduceMul: return TargetOpcode.G_VECREDUCE_MUL;
		case .VectorReduceAnd: return TargetOpcode.G_VECREDUCE_AND;
		case .VectorReduceOr: return TargetOpcode.G_VECREDUCE_OR;
		case .VectorReduceXor: return TargetOpcode.G_VECREDUCE_XOR;
		case .VectorReduceSmax: return TargetOpcode.G_VECREDUCE_SMAX;
		case .VectorReduceSmin: return TargetOpcode.G_VECREDUCE_SMIN;
		case .VectorReduceUmax: return TargetOpcode.G_VECREDUCE_UMAX;
		case .VectorReduceUmin: return TargetOpcode.G_VECREDUCE_UMIN;
		case .ExperimentalVectorCompress: return TargetOpcode.G_VECTOR_COMPRESS;
		case .Lround: return TargetOpcode.G_LROUND;
		case .Llround: return TargetOpcode.G_LLROUND;
		case .GetFpenv: return TargetOpcode.G_GET_FPENV;
		case .GetFpmode: return TargetOpcode.G_GET_FPMODE;
		// FADD/FMUL require checking the flags, so are handled elsewhere.
		default: return -1;
		}
	}

	static int GetConstrainedOpcode(IntrinsicID id)
	{
		switch (id)
		{
		case .ExperimentalConstrainedFadd: return TargetOpcode.G_STRICT_FADD;
		case .ExperimentalConstrainedFsub: return TargetOpcode.G_STRICT_FSUB;
		case .ExperimentalConstrainedFmul: return TargetOpcode.G_STRICT_FMUL;
		case .ExperimentalConstrainedFdiv: return TargetOpcode.G_STRICT_FDIV;
		case .ExperimentalConstrainedFrem: return TargetOpcode.G_STRICT_FREM;
		case .ExperimentalConstrainedFma: return TargetOpcode.G_STRICT_FMA;
		case .ExperimentalConstrainedSqrt: return TargetOpcode.G_STRICT_FSQRT;
		case .ExperimentalConstrainedLdexp: return TargetOpcode.G_STRICT_FLDEXP;
		default: return -1;
		}
	}

	bool TranslateCall(CallBase call)
	{
		if (ContainsBF16(call))
			return false;
		// FIXME: support Windows dllimport function calls.
		if (call.CalledFunction?.mDLLStorage == .Import)
			return false;
		// FIXME: support control flow guard targets, and statepoints and related.
		if ((call.FindBundle("cfguardtarget") >= 0) || call.IsStatepoint || call.IsGCRelocate || call.IsGCResult)
			return false;
		if (call.IsInlineAsm)
			return TranslateInlineAsm(call);
		let func = call.CalledFunction;
		if ((func == null) || (func.IntrinsicID == .None))
		{
			if (!TranslateCallBase(call))
				return false;
			if ((func != null) && func.HasFnAttribute("dontcall-error"))
				CodeGenError.Fatal(scope $"call to '{func.Name}' declared with 'error' attribute: {func.GetFnAttribute("dontcall-error").mString}");
			return true;
		}
		return TranslateKnownIntrinsic(call, func.IntrinsicID) || TranslateIntrinsic(call, func.mIntrinsic);
	}

	/// x86 has no way to lower this, so upstream leaves it to the other selector too.
	bool TranslateInlineAsm(CallBase call) => false;

	bool TranslateCallBase(CallBase call)
	{
		// FIXME: signed pointers and tokens for convergence need operands that nothing makes yet.
		if ((call.FindBundle("ptrauth") >= 0) || (call.FindBundle("convergencectrl") >= 0))
			return false;
		let results = GetRegisters(call);
		let args = scope List<List<Register>>();
		for (int i < call.mNumArgs)
			args.Add(GetRegisters(call.GetOperand(i)));
		// We don't set HasCalls on MFI here yet because call lowering may decide to optimize into tail calls. Instead, we defer that to
		// selection where a final scan is done to check if any instructions are calls.
		if (!mCallLowering.LowerCall(mBuilder, call, results, args, .None, scope () => GetRegister(call.Callee)))
			return false;
		// Check if we just inserted a tail call.
		let last = (mBuilder.mPosition != null) ? mBuilder.mPosition.mPrev : mBuilder.mBlock.mLast;
		mHasTailCall = (last != null) && last.IsCall && last.IsReturn;
		return true;
	}

	/// An intrinsic that is left for the target, with all its arguments.
	bool TranslateIntrinsic(CallBase call, Intrinsic intrinsic)
	{
		if ((call.FindBundle("convergencectrl") >= 0) || (call.FindBundle("deactivation-symbol") >= 0))
			return false;
		// Ignore the callsite attributes. Backend code is most likely not expecting an intrinsic to sometimes have side effects and
		// sometimes not.
		let inst = mBuilder.BuildIntrinsic(intrinsic, (Span<Register>)GetRegisters(call));
		if (call.IsFPMathOperator)
			inst.mFlags = FlagsOf(call);
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			// If this is required to be an immediate, don't materialize it in a register.
			if (call.ParamHasAttr(i, .ImmArg))
			{
				if (let integer = arg as ConstantInt)
					inst.Imm(integer.SExtValue);
				else
					inst.Add(.FPImm((ConstantFP)arg));
			}
			else if (let metadata = arg as MetadataAsValue)
			{
				let node = metadata.mMetadata as MDNode;
				if (node == null)
					return false;
				inst.Add(.Metadata(node));
			}
			else
			{
				let registers = GetRegisters(arg);
				if (registers.Count != 1)
					return false;
				inst.Use(registers[0]);
			}
		}
		// Add a MachineMemOperand if it is a target mem intrinsic.
		if (mTLI.GetTgtMemIntrinsic(call, mMF, let info))
		{
			let type = info.mMemoryVT.IsSimple ? LLT.Of(info.mMemoryVT.Simple) : LLT.Scalar(info.mMemoryVT.StoreSizeInBits);
			let align = (info.mAlign != 0) ? info.mAlign : mLayout.ABIAlign(info.mMemoryVT.GetType(mSource.Context));
			inst.With(mMF.CreateMemOperand(info.mPointer, info.mFlags, type, align, AAMDNodes(call), null, info.mSyncScope, info.mOrdering, info.mFailureOrdering), mMF);
		}
		return true;
	}

	/// Translates an intrinsic that is known here. Returns false for others.
	bool TranslateKnownIntrinsic(CallBase call, IntrinsicID id)
	{
		Value Arg(int index) => call.GetOperand(index);
		uint64 IntArg(int index) => ((ConstantInt)call.GetOperand(index)).ZExtValue;
		bool WithScale(int opcode)
		{
			let result = GetRegister(call);
			let left = GetRegister(Arg(0));
			mBuilder.BuildInstr(opcode, result, left, GetRegister(Arg(1)), IntArg(2));
			return true;
		}
		bool WithOverflow(int opcode)
		{
			let results = GetRegisters(call);
			let left = GetRegister(Arg(0));
			let right = GetRegister(Arg(1));
			mBuilder.BuildInstr(opcode, scope DstOp[](results[0], results[1]), scope SrcOp[](left, right));
			return true;
		}
		/// One argument, which upstream translates before the result.
		void Unary(int opcode, MachineInstr.Flags flags = .None)
		{
			let source = GetRegister(Arg(0));
			mBuilder.BuildInstr(opcode, GetRegister(call), source, flags);
		}
		void WithTwoResults(int opcode)
		{
			let results = GetRegisters(call);
			mBuilder.BuildInstr(opcode, scope DstOp[](results[0], results[1]), GetRegister(Arg(0)), FlagsOf(call));
		}
		bool Binary(int opcode) => TranslateBinary((.)opcode, call, mBuilder);

		let simple = GetSimpleOpcode(id);
		if (simple >= 0)
		{
			let sources = scope List<SrcOp>();
			for (int i < call.mNumArgs)
				sources.Add(GetRegister(Arg(i)));
			mBuilder.BuildInstr(simple, GetRegister(call), sources, FlagsOf(call));
			return true;
		}
		let constrained = GetConstrainedOpcode(id);
		if (constrained >= 0)
		{
			var flags = FlagsOf(call);
			if (call.ExceptionBehavior == .Ignore)
				flags |= .NoFPExcept;
			let sources = scope List<SrcOp>();
			for (int i < call.mNumArgs)
			{
				if (!(Arg(i) is MetadataAsValue))
					sources.Add(GetRegister(Arg(i)));
			}
			mBuilder.BuildInstr(constrained, GetRegister(call), sources, flags);
			return true;
		}

		switch (id)
		{
		case .LifetimeStart, .LifetimeEnd:
			// No stack colouring in O0, discard region information.
			if (!mOptimizes)
				return true;
			let object = Arg(0) as AllocaInst;
			if ((object != null) && object.IsStatic)
				mBuilder.BuildInstr((id == .LifetimeStart) ? TargetOpcode.LIFETIME_START : TargetOpcode.LIFETIME_END).Frame((.)GetFrameIndex(object));
			return true;
		case .FakeUse:
			let sources = scope List<SrcOp>();
			for (int i < call.mNumArgs)
			{
				for (let register in GetRegisters(Arg(i)))
					sources.Add(register);
			}
			mBuilder.BuildInstr(TargetOpcode.FAKE_USE, Span<DstOp>(), sources);
			mMF.mHasFakeUses = true;
			return true;
		case .VaStart:
			let size = mLayout.PointerBits() / 8;
			let list = GetRegister(Arg(0));
			mBuilder.BuildInstr(TargetOpcode.G_VASTART, Span<DstOp>(), list).With(
				mMF.CreateMemOperand(.(Arg(0)), .Store, LLT.Scalar(size * 8), Math.Max(Local.GetKnownAlignment(Arg(0), mLayout), 1)), mMF);
			return true;
		case .UaddWithOverflow: return WithOverflow(TargetOpcode.G_UADDO);
		case .SaddWithOverflow: return WithOverflow(TargetOpcode.G_SADDO);
		case .UsubWithOverflow: return WithOverflow(TargetOpcode.G_USUBO);
		case .SsubWithOverflow: return WithOverflow(TargetOpcode.G_SSUBO);
		case .UmulWithOverflow: return WithOverflow(TargetOpcode.G_UMULO);
		case .SmulWithOverflow: return WithOverflow(TargetOpcode.G_SMULO);
		case .UaddSat: return Binary(TargetOpcode.G_UADDSAT);
		case .SaddSat: return Binary(TargetOpcode.G_SADDSAT);
		case .UsubSat: return Binary(TargetOpcode.G_USUBSAT);
		case .SsubSat: return Binary(TargetOpcode.G_SSUBSAT);
		case .UshlSat: return Binary(TargetOpcode.G_USHLSAT);
		case .SshlSat: return Binary(TargetOpcode.G_SSHLSAT);
		case .Umin: return Binary(TargetOpcode.G_UMIN);
		case .Umax: return Binary(TargetOpcode.G_UMAX);
		case .Smin: return Binary(TargetOpcode.G_SMIN);
		case .Smax: return Binary(TargetOpcode.G_SMAX);
		// FIXME: Preserve the flag for the smallest number.
		case .Abs: return TranslateUnary(TargetOpcode.G_ABS, call, mBuilder);
		case .SmulFix: return WithScale(TargetOpcode.G_SMULFIX);
		case .UmulFix: return WithScale(TargetOpcode.G_UMULFIX);
		case .SmulFixSat: return WithScale(TargetOpcode.G_SMULFIXSAT);
		case .UmulFixSat: return WithScale(TargetOpcode.G_UMULFIXSAT);
		case .SdivFix: return WithScale(TargetOpcode.G_SDIVFIX);
		case .UdivFix: return WithScale(TargetOpcode.G_UDIVFIX);
		case .SdivFixSat: return WithScale(TargetOpcode.G_SDIVFIXSAT);
		case .UdivFixSat: return WithScale(TargetOpcode.G_UDIVFIXSAT);
		case .Fmuladd:
			let result = GetRegister(call);
			let a = GetRegister(Arg(0));
			let b = GetRegister(Arg(1));
			let c = GetRegister(Arg(2));
			let flags = FlagsOf(call);
			if ((mMF.TargetMachine.mOptions.mAllowFPOpFusion != .Strict) && mTLI.IsFMAFasterThanFMulAndFAdd(mMF, mTLI.GetValueType(mLayout, call.mType)))
				mBuilder.BuildFMA(result, a, b, c, flags);
			else
			{
				let product = mBuilder.BuildFMul(TypeOf(call.mType), a, b, flags);
				mBuilder.BuildFAdd(result, product, c, flags);
			}
			return true;
		case .ConvertFromFp16: Unary(TargetOpcode.G_FPEXT, FlagsOf(call));
			return true;
		case .ConvertToFp16: Unary(TargetOpcode.G_FPTRUNC, FlagsOf(call));
			return true;
		case .Frexp: WithTwoResults(TargetOpcode.G_FFREXP);
			return true;
		case .Modf: WithTwoResults(TargetOpcode.G_FMODF);
			return true;
		case .Sincos: WithTwoResults(TargetOpcode.G_FSINCOS);
			return true;
		case .FptosiSat: Unary(TargetOpcode.G_FPTOSI_SAT);
			return true;
		case .FptouiSat: Unary(TargetOpcode.G_FPTOUI_SAT);
			return true;
		case .MemcpyInline: return TranslateMemFunc(call, TargetOpcode.G_MEMCPY_INLINE);
		case .Memcpy: return TranslateMemFunc(call, TargetOpcode.G_MEMCPY);
		case .Memmove: return TranslateMemFunc(call, TargetOpcode.G_MEMMOVE);
		case .Memset: return TranslateMemFunc(call, TargetOpcode.G_MEMSET);
		case .EhTypeidFor:
			mBuilder.BuildConstant(GetRegister(call), (int64)mMF.GetTypeID(CodeGenAnalysis.ExtractTypeInfo(Arg(0))));
			return true;
		case .Stackguard: return GetStackGuard(GetRegister(call));
		case .Stackprotector:
			// The guard's value.
			let guard = GetRegister(Arg(0));
			let slot = (AllocaInst)Arg(1);
			let index = GetFrameIndex(slot);
			mMF.mFrame.mStackProtectorIndex = index;
			mBuilder.BuildStore(guard, GetRegister(slot), mMF.CreateMemOperand(.FixedStack(mMF, index), .Store | .Volatile, TypeOf(Arg(0).mType), 8));
			return true;
		case .Stacksave:
			mBuilder.BuildInstr(TargetOpcode.G_STACKSAVE, GetRegister(call), Span<SrcOp>());
			return true;
		case .Stackrestore:
			mBuilder.BuildInstr(TargetOpcode.G_STACKRESTORE, Span<DstOp>(), GetRegister(Arg(0)));
			return true;
		case .Cttz: Unary((IntArg(1) == 0) ? TargetOpcode.G_CTTZ : TargetOpcode.G_CTTZ_ZERO_UNDEF);
			return true;
		case .Ctlz: Unary((IntArg(1) == 0) ? TargetOpcode.G_CTLZ : TargetOpcode.G_CTLZ_ZERO_UNDEF);
			return true;
		case .InvariantStart:
			mBuilder.BuildUndef(GetRegister(call));
			return true;
		case .Expect, .ExpectWithProbability, .Annotation, .PtrAnnotation, .LaunderInvariantGroup, .StripInvariantGroup:
			// Drop the intrinsic, but forward the value.
			Unary(TargetOpcode.COPY);
			return true;
		case .VaEnd, .InvariantEnd, .Assume, .ExperimentalNoaliasScopeDecl, .VarAnnotation, .Sideeffect: return true;
		case .ReadVolatileRegister, .ReadRegister:
			mBuilder.BuildInstr(TargetOpcode.G_READ_REGISTER, GetRegister(call), Span<SrcOp>()).Add(.Metadata((MDNode)((MetadataAsValue)Arg(0)).mMetadata));
			return true;
		case .WriteRegister:
			let written = GetRegister(Arg(1));
			mBuilder.BuildInstr(TargetOpcode.G_WRITE_REGISTER).Add(.Metadata((MDNode)((MetadataAsValue)Arg(0)).mMetadata)).Use(written);
			return true;
		case .VectorReduceFadd, .VectorReduceFmul:
			// Need to check for the reassoc flag to decide whether we want a sequential reduction opcode or not.
			let isAdd = id == .VectorReduceFadd;
			let scalarOpcode = isAdd ? TargetOpcode.G_FADD : TargetOpcode.G_FMUL;
			let dest = GetRegister(call);
			let start = GetRegister(Arg(0));
			let vector = GetRegister(Arg(1));
			let flags = FlagsOf(call);
			if (!flags.HasFlag(.FmReassoc))
			{
				// The sequential ordering case.
				let sequential = isAdd ? TargetOpcode.G_VECREDUCE_SEQ_FADD : TargetOpcode.G_VECREDUCE_SEQ_FMUL;
				mBuilder.BuildInstr(mRegInfo.GetType(vector).IsVector ? sequential : scalarOpcode, dest, start, vector, flags);
				return true;
			}
			// We split the operation into a separate G_FADD/G_FMUL + the reduce, since the associativity doesn't matter.
			let reduced = mBuilder.BuildInstr(isAdd ? TargetOpcode.G_VECREDUCE_FADD : TargetOpcode.G_VECREDUCE_FMUL, mRegInfo.GetType(dest), vector, flags);
			mBuilder.BuildInstr(scalarOpcode, dest, start, reduced, flags);
			return true;
		case .Trap: return TranslateTrap(call, TargetOpcode.G_TRAP);
		case .Debugtrap: return TranslateTrap(call, TargetOpcode.G_DEBUGTRAP);
		case .Ubsantrap: return TranslateTrap(call, TargetOpcode.G_UBSANTRAP);
		case .AllowRuntimeCheck, .AllowUbsanCheck:
			let yes = GetRegister(ConstantInt.True(call.Context));
			mBuilder.BuildCopy(GetRegister(call), yes);
			return true;
		case .FptruncRound:
			let rounding = call.RoundingMode;
			if (!rounding.HasValue)
				return false;
			let wide = GetRegister(Arg(0));
			// The numbers of upstream.
			let modes = int[?](1, 0, 2, 3, 4, 7);
			mBuilder.BuildInstr(TargetOpcode.G_INTRINSIC_FPTRUNC_ROUND, GetRegister(call), wide, FlagsOf(call)).Imm(modes[(int)rounding.Value]);
			return true;
		case .IsFpclass:
			let tested = GetRegister(Arg(0));
			mBuilder.BuildInstr(TargetOpcode.G_IS_FPCLASS, GetRegister(call), tested).Imm((int64)IntArg(1));
			return true;
		case .SetFpenv:
			mBuilder.BuildSetFPEnv(GetRegister(Arg(0)));
			return true;
		case .ResetFpenv:
			mBuilder.BuildResetFPEnv();
			return true;
		case .SetFpmode:
			mBuilder.BuildSetFPMode(GetRegister(Arg(0)));
			return true;
		case .ResetFpmode:
			mBuilder.BuildResetFPMode();
			return true;
		case .GetRounding:
			mBuilder.BuildGetRounding(GetRegister(call));
			return true;
		case .SetRounding:
			mBuilder.BuildSetRounding(GetRegister(Arg(0)));
			return true;
		case .Vscale:
			mBuilder.BuildVScale(GetRegister(call), 1);
			return true;
		case .Scmp, .Ucmp:
			let right = GetRegister(Arg(1));
			let left = GetRegister(Arg(0));
			mBuilder.BuildInstr((id == .Scmp) ? TargetOpcode.G_SCMP : TargetOpcode.G_UCMP, GetRegister(call), left, right);
			return true;
		case .VectorExtract: return TranslateExtractVector(call, mBuilder);
		case .VectorInsert: return TranslateInsertVector(call, mBuilder);
		case .Stepvector:
			mBuilder.BuildStepVector(GetRegister(call), 1);
			return true;
		case .RelocNone:
			let name = ((MDString)((MetadataAsValue)Arg(0)).mMetadata).mString;
			mBuilder.BuildInstr(TargetOpcode.RELOC_NONE).Add(.External(mMF.CreateSymbolName(name)));
			return true;
		case .Prefetch:
			let isWrite = IntArg(1) != 0;
			let mmo = mMF.CreateMemOperand(.(Arg(0)), isWrite ? .Store : .Load, LLT.None, 1);
			mBuilder.BuildPrefetch(GetRegister(Arg(0)), isWrite ? 1 : 0, (int)IntArg(2), (int)IntArg(3), mmo);
			return true;
		case .VectorInterleave2:
			// Canonicalize interleave2 to G_SHUFFLE_VECTOR (similar to SelectionDAG).
			if (!TypeOf(Arg(0).mType).IsFixedVector)
				return false;
			let first = GetRegister(Arg(0));
			let second = GetRegister(Arg(1));
			let count = mRegInfo.GetType(first).Count;
			let mask = scope List<int32>();
			for (int i < count)
				mask..Add((.)i).Add((.)(i + count));
			mBuilder.BuildShuffleVector(GetRegister(call), first, second, mask);
			return true;
		case .VectorDeinterleave2:
			// Canonicalize deinterleave2 to shuffles that extract sub-vectors (similar to SelectionDAG).
			if (!TypeOf(Arg(0).mType).IsFixedVector)
				return false;
			let whole = GetRegister(Arg(0));
			let undef = mBuilder.BuildUndef(mRegInfo.GetType(whole));
			let halves = GetRegisters(call);
			let half = mRegInfo.GetType(halves[0]).Count;
			for (int part < 2)
			{
				let stride = scope List<int32>();
				for (int i < half)
					stride.Add((.)(i * 2 + part));
				mBuilder.BuildShuffleVector(halves[part], whole, undef, stride);
			}
			return true;
		default: return false;
		}
	}

	bool TranslateMemFunc(CallBase call, int opcode)
	{
		let source = call.GetOperand(1);
		// If the source is undef, then just emit a nop.
		if (source is UndefValue)
			return true;
		let registers = scope List<Register>();
		int pointerBits = int.MaxValue;
		// The last argument tells whether it is volatile.
		for (int i < call.mNumArgs - 1)
		{
			let register = GetRegister(call.GetOperand(i));
			let type = mRegInfo.GetType(register);
			if (type.IsPointer)
				pointerBits = Math.Min(type.Bits, pointerBits);
			registers.Add(register);
		}
		// The size operand should be the minimum of the pointer sizes.
		let sizeType = LLT.Scalar(pointerBits);
		if (mRegInfo.GetType(registers.Back) != sizeType)
			registers.Back = mBuilder.BuildZExtOrTrunc(sizeType, registers.Back)[0].Reg;
		let inst = mBuilder.BuildInstr(opcode);
		for (let register in registers)
			inst.Use(register);
		// We need to propagate the tail call flag from the IR inst as an argument. Otherwise, we have to pessimize and assume later that
		// we cannot tail call any memory intrinsics.
		if (opcode != TargetOpcode.G_MEMCPY_INLINE)
			inst.Imm(call.IsTailCall ? 1 : 0);

		// Create mem operands to store the alignment and volatile info.
		var loadFlags = MachineMemOperand.Flags.Load, storeFlags = MachineMemOperand.Flags.Store;
		if (((ConstantInt)call.GetOperand(call.mNumArgs - 1)).ZExtValue != 0)
		{
			loadFlags |= .Volatile;
			storeFlags |= .Volatile;
		}
		let aaInfo = AAMDNodes(call);
		let isSet = opcode == TargetOpcode.G_MEMSET;
		let size = isSet ? null : call.GetOperand(2) as ConstantInt;
		if ((mAnalyses.mAliases != null) && (size != null) && mAnalyses.mAliases.PointsToConstantMemory(MemoryLocation(source, .Precise(size.ZExtValue), aaInfo)))
			loadFlags |= .Invariant | .Dereferenceable;
		inst.With(mMF.CreateMemOperand(.(call.GetOperand(0)), storeFlags, LLT.Scalar(8), Math.Max(call.DestAlign, 1), aaInfo), mMF);
		if (!isSet)
			inst.With(mMF.CreateMemOperand(.(source), loadFlags, LLT.Scalar(8), Math.Max(call.SourceAlign, 1), aaInfo), mMF);
		return true;
	}

	bool TranslateTrap(CallBase call, int opcode)
	{
		let handler = call.GetFnAttr("trap-func-name")?.mString;
		if ((handler == null) || handler.IsEmpty)
		{
			let inst = mBuilder.BuildInstr(opcode);
			if (opcode == TargetOpcode.G_UBSANTRAP)
				inst.Imm((int64)((ConstantInt)call.GetOperand(0)).ZExtValue);
			return true;
		}
		let info = scope GCallInfo();
		if (opcode == TargetOpcode.G_UBSANTRAP)
			info.mOrigArgs.Add(new CallArgInfo(GetRegisters(call.GetOperand(0)), call.GetOperand(0).mType, 0));
		info.mCallee = .External(handler);
		info.mCall = call;
		info.mOrigRet = new CallArgInfo(Span<Register>(), mSource.Context.VoidType, 0);
		return mCallLowering.LowerCall(mBuilder, info);
	}

	bool GetStackGuard(Register dest)
	{
		let global = mTLI.GetSDagStackGuard(mSource.mModule);
		if (global == null)
			return false;
		mRegInfo.SetClass(dest, mTLI.GetRegClassFor(mTLI.GetPointerTy(mLayout)));
		mBuilder.BuildInstr(TargetOpcode.LOAD_STACK_GUARD, dest, Span<SrcOp>()).With(
			mMF.CreateMemOperand(.(global), .Load | .Invariant | .Dereferenceable, PointerType, mLayout.ABIAlign(mSource.Context.GetPointer(0))), mMF);
		return true;
	}
}
