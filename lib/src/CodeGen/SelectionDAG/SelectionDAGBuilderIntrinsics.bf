// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (generic intrinsics)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	void VisitIntrinsicCall(CallBase call)
	{
		let id = call.IntrinsicID;
		SDValue Arg(int index) => GetValue(call.GetOperand(index));
		uint64 IntArg(int index) => ((ConstantInt)call.GetOperand(index)).mValue.ZExtValue;
		let loc = Loc;
		let flags = FlagsOf(call);
		let pointerVT = EVT(TLI.GetPointerTy(Layout));

		// An operation of all operands in the type of the first, or the result.
		void Unary(int32 opcode, SDNodeFlags flags = .None)
		{
			let value = Arg(0);
			SetValue(call, mDAG.GetNode(opcode, loc, value.Type, value, flags));
		}
		void Binary(int32 opcode, SDNodeFlags flags = .None)
		{
			let lhs = Arg(0);
			let rhs = Arg(1);
			SetValue(call, mDAG.GetNode(opcode, loc, lhs.Type, lhs, rhs, flags));
		}
		void Ternary(int32 opcode, SDNodeFlags flags = .None)
		{
			let a = Arg(0);
			let b = Arg(1);
			let c = Arg(2);
			SetValue(call, mDAG.GetNode(opcode, loc, a.Type, a, b, c, flags));
		}
		// A node that has a chain as operand and as its last result.
		void Chained(int32 opcode, EVT type, SDValue root, params Span<SDValue> operands)
		{
			let all = scope List<SDValue>();
			all.Add(root);
			all.AddRange(operands);
			let node = mDAG.GetNode(opcode, loc, mDAG.GetVTList(type, MVT.Other), all);
			SetValue(call, node);
			mDAG.SetRoot(node.GetValue(1));
		}
		void Effect(int32 opcode, params Span<SDValue> operands)
		{
			let all = scope List<SDValue>();
			all.Add(GetRoot());
			all.AddRange(operands);
			mDAG.SetRoot(mDAG.GetNode(opcode, loc, MVT.Other, all));
		}
		void FinishMemory(SDValue chain)
		{
			// The chain is missing after a tail call.
			if (chain.IsValid)
				mDAG.SetRoot(chain);
			else
				mHasTailCall = true;
		}

		let constrained = GetConstrainedOpcode(id);
		if (constrained >= 0)
		{
			VisitConstrainedFPIntrinsic(call, constrained);
			return;
		}
		let predicated = GetISDForVPIntrinsic(call);
		if (predicated >= 0)
		{
			VisitVectorPredicationIntrinsic(call, predicated);
			return;
		}

		switch (id)
		{
		case .Vscale:
			let type = TypeOf(call);
			SetValue(call, mDAG.GetVScale(loc, type, APInt(type.Bits, 1)));
		case .VaStart: VisitVAStart(call);
		case .VaEnd: VisitVAEnd(call);
		case .VaCopy: VisitVACopy(call);
		case .Returnaddress: SetValue(call, mDAG.GetNode(ISD.RETURNADDR, loc, TypeOf(call), Arg(0)));
		case .Addressofreturnaddress: SetValue(call, mDAG.GetNode(ISD.ADDROFRETURNADDR, loc, TypeOf(call)));
		case .Sponentry: SetValue(call, mDAG.GetNode(ISD.SPONENTRY, loc, TypeOf(call)));
		case .Frameaddress: SetValue(call, mDAG.GetNode(ISD.FRAMEADDR, loc, TLI.GetFrameIndexTy(Layout), Arg(0)));
		case .ReadRegister, .ReadVolatileRegister:
			let root = GetRoot();
			Chained(ISD.READ_REGISTER, TypeOf(call), root, mDAG.GetMDNode((MDNode)((MetadataAsValue)call.GetOperand(0)).mMetadata));
		case .WriteRegister:
			let root = GetRoot();
			let name = mDAG.GetMDNode((MDNode)((MetadataAsValue)call.GetOperand(0)).mMetadata);
			mDAG.SetRoot(mDAG.GetNode(ISD.WRITE_REGISTER, loc, MVT.Other, root, name, Arg(1)));

		case .Memcpy, .MemcpyInline, .Memmove:
			let dest = Arg(0);
			let source = Arg(1);
			let size = Arg(2);
			let alignment = Math.Min(Math.Max(call.DestAlign, 1), Math.Max(call.SourceAlign, 1));
			let isVolatile = IntArg(3) != 0;
			let root = isVolatile ? GetRoot() : GetMemoryRoot();
			let destInfo = MachinePointerInfo(call.GetOperand(0)), sourceInfo = MachinePointerInfo(call.GetOperand(1));
			if (id == .Memmove)
				FinishMemory(mDAG.GetMemmove(root, loc, dest, source, size, alignment, isVolatile, call, null, destInfo, sourceInfo, AAMDNodes(call), mAA));
			else
				FinishMemory(mDAG.GetMemcpy(root, loc, dest, source, size, alignment, isVolatile, id == .MemcpyInline, call, null, destInfo, sourceInfo, AAMDNodes(call), mAA));
		case .Memset, .MemsetInline:
			let dest = Arg(0);
			let value = Arg(1);
			let size = Arg(2);
			let isVolatile = IntArg(3) != 0;
			let root = isVolatile ? GetRoot() : GetMemoryRoot();
			FinishMemory(mDAG.GetMemset(root, loc, dest, value, size, Math.Max(call.DestAlign, 1), isVolatile, id == .MemsetInline, call, .(call.GetOperand(0)), AAMDNodes(call)));
		case .MemcpyElementUnorderedAtomic, .MemmoveElementUnorderedAtomic, .MemsetElementUnorderedAtomic:
			let dest = Arg(0);
			let source = Arg(1);
			let size = Arg(2);
			let sizeType = call.GetOperand(2).mType;
			let isTailCall = call.IsTailCall && CodeGenAnalysis.IsInTailCallPosition(call, TLI);
			let root = GetRoot();
			if (id == .MemcpyElementUnorderedAtomic)
				FinishMemory(mDAG.GetAtomicMemcpy(root, loc, dest, source, size, sizeType, IntArg(3), isTailCall));
			else if (id == .MemmoveElementUnorderedAtomic)
				FinishMemory(mDAG.GetAtomicMemmove(root, loc, dest, source, size, sizeType, IntArg(3), isTailCall));
			else
				FinishMemory(mDAG.GetAtomicMemset(root, loc, dest, source, size, sizeType, IntArg(3), isTailCall));

		case .CodeviewAnnotation:
			// Emit a label associated with this metadata.
			let label = MF.mContext.CreateTempSymbol("annotation");
			MF.mCodeViewAnnotations.Add((label, (MDNode)((MetadataAsValue)call.GetOperand(0)).mMetadata));
			mDAG.SetRoot(mDAG.GetLabelNode(ISD.ANNOTATION_LABEL, loc, GetRoot(), label));
		case .EhTypeidFor: SetValue(call, mDAG.GetConstant((uint64)MF.GetTypeID(CodeGenAnalysis.ExtractTypeInfo(call.GetOperand(0))), loc, MVT.i32));
		case .EhReturnI32, .EhReturnI64:
			MF.mCallsEHReturn = true;
			let root = GetControlRoot();
			let offset = Arg(0);
			mDAG.SetRoot(mDAG.GetNode(ISD.EH_RETURN, loc, MVT.Other, root, offset, Arg(1)));
		case .EhUnwindInit: MF.mCallsUnwindInit = true;
		case .EhDwarfCfa: SetValue(call, mDAG.GetNode(ISD.EH_DWARF_CFA, loc, pointerVT, Arg(0)));
		case .XrayCustomevent, .XrayTypedevent:
			// Here we want to make sure that the intrinsic behaves as if it has a specific calling convention, with all arguments in registers.
			let isTyped = call.IntrinsicID == .XrayTypedevent;
			let operands = scope List<SDValue>();
			for (int i < (isTyped ? 3 : 2))
				operands.Add(Arg(i));
			operands.Add(GetRoot());
			let event = mDAG.GetMachineNode(isTyped ? TargetOpcode.PATCHABLE_TYPED_EVENT_CALL : TargetOpcode.PATCHABLE_EVENT_CALL, loc, MVT.Other, MVT.Glue,
				(Span<SDValue>)operands);
			mDAG.SetRoot(.(event, 0));
		case .EhSjljCallsite:
			Runtime.Assert(mFuncInfo.mCurrentCallSite == 0, "Overlapping call sites!");
			mFuncInfo.mCurrentCallSite = (.)((ConstantInt)call.GetOperand(0)).ZExtValue;
		case .EhSjljFunctioncontext:
			MF.mFrame.mFunctionContextIndex = mFuncInfo.mStaticAllocaMap[(AllocaInst)call.GetOperand(0).StripPointerCasts()];
		case .EhSjljSetjmp:
			let root = GetRoot();
			Chained(ISD.EH_SJLJ_SETJMP, MVT.i32, root, Arg(0));
		case .EhSjljLongjmp:
			let root = GetRoot();
			mDAG.SetRoot(mDAG.GetNode(ISD.EH_SJLJ_LONGJMP, loc, MVT.Other, root, Arg(0)));
		case .EhSjljSetupDispatch: Effect(ISD.EH_SJLJ_SETUP_DISPATCH);

		case .MaskedGather: VisitMaskedGather(call);
		case .MaskedLoad: VisitMaskedLoad(call);
		case .MaskedScatter: VisitMaskedScatter(call);
		case .MaskedStore: VisitMaskedStore(call);
		case .MaskedExpandload: VisitMaskedLoad(call, true);
		case .MaskedCompressstore: VisitMaskedStore(call, true);

		case .Powi: ExpandPowI(call);
		case .Log: SetValue(call, ExpandLog(loc, Arg(0), flags));
		case .Log2: SetValue(call, ExpandLog2(loc, Arg(0), flags));
		case .Log10: SetValue(call, ExpandLog10(loc, Arg(0), flags));
		case .Exp: SetValue(call, ExpandExp(loc, Arg(0), flags));
		case .Exp2: SetValue(call, ExpandExp2(loc, Arg(0), flags));
		case .Pow: SetValue(call, ExpandPow(loc, Arg(0), Arg(1), flags));
		case .Sqrt: Unary(ISD.FSQRT, flags);
		case .Fabs: Unary(ISD.FABS, flags);
		case .Sin: Unary(ISD.FSIN, flags);
		case .Cos: Unary(ISD.FCOS, flags);
		case .Tan: Unary(ISD.FTAN, flags);
		case .Asin: Unary(ISD.FASIN, flags);
		case .Acos: Unary(ISD.FACOS, flags);
		case .Atan: Unary(ISD.FATAN, flags);
		case .Sinh: Unary(ISD.FSINH, flags);
		case .Cosh: Unary(ISD.FCOSH, flags);
		case .Tanh: Unary(ISD.FTANH, flags);
		case .Exp10: Unary(ISD.FEXP10, flags);
		case .Floor: Unary(ISD.FFLOOR, flags);
		case .Ceil: Unary(ISD.FCEIL, flags);
		case .Trunc: Unary(ISD.FTRUNC, flags);
		case .Rint: Unary(ISD.FRINT, flags);
		case .Nearbyint: Unary(ISD.FNEARBYINT, flags);
		case .Round: Unary(ISD.FROUND, flags);
		case .Roundeven: Unary(ISD.FROUNDEVEN, flags);
		case .Canonicalize: Unary(ISD.FCANONICALIZE, flags);
		case .ArithmeticFence: Unary(ISD.ARITH_FENCE, flags);
		case .Atan2: Binary(ISD.FATAN2, flags);
		case .Minnum: Binary(ISD.FMINNUM, flags);
		case .Maxnum: Binary(ISD.FMAXNUM, flags);
		case .Minimum: Binary(ISD.FMINIMUM, flags);
		case .Maximum: Binary(ISD.FMAXIMUM, flags);
		case .Minimumnum: Binary(ISD.FMINIMUMNUM, flags);
		case .Maximumnum: Binary(ISD.FMAXIMUMNUM, flags);
		case .Copysign: Binary(ISD.FCOPYSIGN, flags);
		case .Ldexp: Binary(ISD.FLDEXP, flags);
		case .Fma: Ternary(ISD.FMA, flags);
		case .Lround: SetValue(call, mDAG.GetNode(ISD.LROUND, loc, TypeOf(call), Arg(0)));
		case .Llround: SetValue(call, mDAG.GetNode(ISD.LLROUND, loc, TypeOf(call), Arg(0)));
		case .Lrint: SetValue(call, mDAG.GetNode(ISD.LRINT, loc, TypeOf(call), Arg(0)));
		case .Llrint: SetValue(call, mDAG.GetNode(ISD.LLRINT, loc, TypeOf(call), Arg(0)));
		case .Modf, .Sincos, .Sincospi, .Frexp:
			let types = scope List<EVT>();
			CodeGenAnalysis.ComputeValueVTs(TLI, Layout, call.mType, types);
			int32 opcode = (id == .Modf) ? ISD.FMODF : ((id == .Sincos) ? ISD.FSINCOS : ((id == .Sincospi) ? ISD.FSINCOSPI : ISD.FFREXP));
			let list = mDAG.GetVTList((Span<EVT>)types);
			SetValue(call, mDAG.GetNode(opcode, loc, list, SDValue[?](Arg(0)), flags));
		case .FptruncRound:
			let name = ((MDString)((MetadataAsValue)call.GetOperand(1)).mMetadata).mString;
			CodeGenError.Fatal(scope $"llvm.fptrunc.round with {name}");
		case .Fmuladd:
			let type = TypeOf(call);
			if ((TLI.mTM.mOptions.mAllowFPOpFusion != .Strict) && TLI.IsFMAFasterThanFMulAndFAdd(MF, type))
				Ternary(ISD.FMA, flags);
			else if (TLI.IsOperationLegalOrCustom(ISD.FMULADD, type))
				Ternary(ISD.FMULADD, flags);
			else
			{
				let lhs = Arg(0);
				let product = mDAG.GetNode(ISD.FMUL, loc, lhs.Type, lhs, Arg(1), flags);
				SetValue(call, mDAG.GetNode(ISD.FADD, loc, lhs.Type, product, Arg(2), flags));
			}
		case .ConvertToFp16:
			let value = Arg(0);
			let half = mDAG.GetNode(ISD.FP_ROUND, loc, MVT.f16, value, mDAG.GetTargetConstant(0, loc, MVT.i32));
			SetValue(call, mDAG.GetNode(ISD.BITCAST, loc, MVT.i16, half));
		case .ConvertFromFp16: SetValue(call, mDAG.GetNode(ISD.FP_EXTEND, loc, TypeOf(call), mDAG.GetNode(ISD.BITCAST, loc, MVT.f16, Arg(0))));
		case .FptosiSat, .FptouiSat:
			let type = TypeOf(call);
			let value = Arg(0);
			SetValue(call, mDAG.GetNode((id == .FptosiSat) ? ISD.FP_TO_SINT_SAT : ISD.FP_TO_UINT_SAT, loc, type, value, mDAG.GetValueType(type.Scalar)));
		case .SetRounding:
			let root = GetRoot();
			let result = mDAG.GetNode(ISD.SET_ROUNDING, loc, MVT.Other, root, Arg(0));
			SetValue(call, result);
			mDAG.SetRoot(result);
		case .GetRounding: Chained(ISD.GET_ROUNDING, MVT.i32, GetRoot());
		case .IsFpclass:
			let type = TypeOf(call);
			let valueVT = TypeOf(call.GetOperand(0));
			let test = (FPClassTest)(uint32)IntArg(1);
			let value = Arg(0);
			SDNodeFlags noExcept = MF.mSource.HasFnAttribute(.StrictFP) ? .None : .NoFPExcept;
			// If the target has nothing for it, this is the time to use what is known about the environment.
			if (!TLI.IsOperationLegal(ISD.IS_FPCLASS, valueVT) && !TLI.IsOperationCustom(ISD.IS_FPCLASS, valueVT))
				SetValue(call, TLI.ExpandISFPClass(type, value, test, noExcept, loc, mDAG));
			else
				SetValue(call, mDAG.GetNode(ISD.IS_FPCLASS, loc, type, value, mDAG.GetTargetConstant(IntArg(1), loc, MVT.i32), noExcept));
		case .GetFpenv: VisitGetFPEnv(call);
		case .SetFpenv: VisitSetFPEnv(call);
		case .ResetFpenv: Effect(ISD.RESET_FPENV);
		case .GetFpmode: Chained(ISD.GET_FPMODE, TypeOf(call), mDAG.Root);
		case .SetFpmode: mDAG.SetRoot(mDAG.GetNode(ISD.SET_FPMODE, loc, MVT.Other, mDAG.Root, Arg(0)));
		case .ResetFpmode: Effect(ISD.RESET_FPMODE);
		case .Pcmarker:
			let value = Arg(0);
			mDAG.SetRoot(mDAG.GetNode(ISD.PCMARKER, loc, MVT.Other, GetRoot(), value));
		case .Readcyclecounter: Chained(ISD.READCYCLECOUNTER, MVT.i64, GetRoot());
		case .Readsteadycounter: Chained(ISD.READSTEADYCOUNTER, MVT.i64, GetRoot());

		case .Bitreverse: Unary(ISD.BITREVERSE);
		case .Bswap: Unary(ISD.BSWAP);
		case .Cttz: Unary((IntArg(1) == 0) ? ISD.CTTZ : ISD.CTTZ_ZERO_UNDEF);
		case .Ctlz: Unary((IntArg(1) == 0) ? ISD.CTLZ : ISD.CTLZ_ZERO_UNDEF);
		case .Ctpop: Unary(ISD.CTPOP);
		case .Fshl, .Fshr:
			let isLeft = id == .Fshl;
			let x = Arg(0);
			let y = Arg(1);
			let amount = Arg(2);
			if (x == y)
				SetValue(call, mDAG.GetNode(isLeft ? ISD.ROTL : ISD.ROTR, loc, x.Type, x, amount));
			else
				SetValue(call, mDAG.GetNode(isLeft ? ISD.FSHL : ISD.FSHR, loc, x.Type, x, y, amount));
		case .Clmul: Binary(ISD.CLMUL);
		case .SaddSat: Binary(ISD.SADDSAT);
		case .UaddSat: Binary(ISD.UADDSAT);
		case .SsubSat: Binary(ISD.SSUBSAT);
		case .UsubSat: Binary(ISD.USUBSAT);
		case .SshlSat, .UshlSat:
			let value = Arg(0);
			var amount = Arg(1);
			let amountVT = TLI.GetShiftAmountTy(value.Type, Layout);
			if (!call.mType.IsVector && (amount.Type != amountVT))
				amount = mDAG.GetZExtOrTrunc(amount, loc, amountVT);
			SetValue(call, mDAG.GetNode((id == .SshlSat) ? ISD.SSHLSAT : ISD.USHLSAT, loc, value.Type, value, amount));
		case .SmulFix: Ternary(ISD.SMULFIX);
		case .UmulFix: Ternary(ISD.UMULFIX);
		case .SmulFixSat: Ternary(ISD.SMULFIXSAT);
		case .UmulFixSat: Ternary(ISD.UMULFIXSAT);
		case .SdivFix: ExpandDivFix(call, ISD.SDIVFIX);
		case .UdivFix: ExpandDivFix(call, ISD.UDIVFIX);
		case .SdivFixSat: ExpandDivFix(call, ISD.SDIVFIXSAT);
		case .UdivFixSat: ExpandDivFix(call, ISD.UDIVFIXSAT);
		case .Smax: Binary(ISD.SMAX);
		case .Smin: Binary(ISD.SMIN);
		case .Umax: Binary(ISD.UMAX);
		case .Umin: Binary(ISD.UMIN);
		// Whether the least value is poison is lost.
		case .Abs: Unary(ISD.ABS);
		case .Scmp, .Ucmp:
			let lhs = Arg(0);
			SetValue(call, mDAG.GetNode((id == .Scmp) ? ISD.SCMP : ISD.UCMP, loc, TypeOf(call), lhs, Arg(1)));
		case .UaddWithOverflow, .SaddWithOverflow, .UsubWithOverflow, .SsubWithOverflow, .UmulWithOverflow, .SmulWithOverflow:
			int32 opcode;
			switch (id)
			{
			case .UaddWithOverflow: opcode = ISD.UADDO;
			case .SaddWithOverflow: opcode = ISD.SADDO;
			case .UsubWithOverflow: opcode = ISD.USUBO;
			case .SsubWithOverflow: opcode = ISD.SSUBO;
			case .UmulWithOverflow: opcode = ISD.UMULO;
			default: opcode = ISD.SMULO;
			}
			let lhs = Arg(0);
			let rhs = Arg(1);
			let overflowVT = lhs.Type.IsVector ? EVT.Vector(MVT.i1, lhs.Type.Count, lhs.Type.IsScalableVector) : EVT(MVT.i1);
			SetValue(call, mDAG.GetNode(opcode, loc, mDAG.GetVTList(lhs.Type, overflowVT), SDValue[?](lhs, rhs)));

		case .Stackaddress: Chained(ISD.STACKADDRESS, TypeOf(call), GetRoot());
		case .Stacksave: Chained(ISD.STACKSAVE, TypeOf(call), GetRoot());
		case .Stackrestore:
			let value = Arg(0);
			mDAG.SetRoot(mDAG.GetNode(ISD.STACKRESTORE, loc, MVT.Other, GetRoot(), value));
		case .GetDynamicAreaOffset:
			// This node has no chain result, so that the root stays.
			let root = GetRoot();
			let result = mDAG.GetNode(ISD.GET_DYNAMIC_AREA_OFFSET, loc, TypeOf(call), root);
			mDAG.SetRoot(root);
			SetValue(call, result);

		case .Annotation, .PtrAnnotation, .LaunderInvariantGroup, .StripInvariantGroup, .Expect, .ExpectWithProbability, .ThreadlocalAddress:
			SetValue(call, Arg(0));
		case .TypeTest, .PublicTypeTest, .AllowRuntimeCheck, .AllowUbsanCheck: SetValue(call, GetValue(ConstantInt.True(call.mType.mContext)));
		case .Assume, .ExperimentalNoaliasScopeDecl, .VarAnnotation, .Sideeffect, .InvariantEnd, .Donothing, .DbgValue, .DbgDeclare, .DbgLabel, .DbgAssign:
			// Nothing remains of these.
		case .InvariantStart: SetValue(call, mDAG.GetUndef(TypeOf(call)));

		case .InitTrampoline:
			let root = GetRoot();
			let trampoline = Arg(0);
			let func = Arg(1);
			let nest = Arg(2);
			mDAG.SetRoot(mDAG.GetNode(ISD.INIT_TRAMPOLINE, loc, MVT.Other, SDValue[?](root, trampoline, func, nest, mDAG.GetSrcValue(call.GetOperand(0)),
				mDAG.GetSrcValue(call.GetOperand(1).StripPointerCasts()))));
		case .AdjustTrampoline: SetValue(call, mDAG.GetNode(ISD.ADJUST_TRAMPOLINE, loc, pointerVT, Arg(0)));

		case .Trap, .Debugtrap, .Ubsantrap: VisitTrap(call);
		case .Prefetch:
			let access = (IntArg(1) == 0) ? MachineMemOperand.Flags.Load : MachineMemOperand.Flags.Store;
			let root = mDAG.Root;
			let address = Arg(0);
			SDValue[?] operands = .(root, address, mDAG.GetTargetConstant(IntArg(1), loc, MVT.i32), mDAG.GetTargetConstant(IntArg(2), loc, MVT.i32),
				mDAG.GetTargetConstant(IntArg(3), loc, MVT.i32));
			let result = mDAG.GetMemIntrinsicNode(ISD.PREFETCH, loc, mDAG.GetVTList(MVT.Other), operands, EVT.Integer(8), .(call.GetOperand(0)), 0, access);
			// Later accesses must not move up over it.
			mPendingLoads.Add(result);
			mDAG.SetRoot(GetRoot());
		case .LifetimeStart, .LifetimeEnd:
			// Stack coloring only runs with optimization.
			if (!Optimizes)
				return;
			let object = call.GetOperand(0) as AllocaInst;
			if ((object != null) && mFuncInfo.mStaticAllocaMap.TryGetValue(object, let frameIndex))
				mDAG.SetRoot(mDAG.GetLifetimeNode(id == .LifetimeStart, loc, GetRoot(), frameIndex));
		case .Pseudoprobe: mDAG.SetRoot(mDAG.GetPseudoProbeNode(loc, GetRoot(), IntArg(0), IntArg(1), (.)IntArg(2)));
		case .ClearCache:
			let root = mDAG.Root;
			let start = Arg(0);
			let result = mDAG.GetNode(ISD.CLEAR_CACHE, loc, MVT.Other, root, start, Arg(1));
			SetValue(call, result);
			mDAG.SetRoot(result);
		case .FakeUse:
			let value = call.GetOperand(0);
			// Do not make a value only for this.
			let isThere = FindValue(value, ?) || mFuncInfo.mValueMap.ContainsKey(value) || (value is Constant);
			if (!isThere)
				return;
			let used = GetValue(value);
			if (!used.IsUndef)
				Effect(ISD.FAKE_USE, used);
		case .RelocNone:
			let name = ((MDString)((MetadataAsValue)call.GetOperand(0)).mMetadata).mString;
			Effect(ISD.RELOC_NONE, mDAG.GetTargetExternalSymbol(name, TLI.GetProgramPointerTy(Layout)));
		case .Ptrmask: VisitPtrMask(call);

		// Vectors
		case .Stepvector: SetValue(call, mDAG.GetStepVector(loc, TypeOf(call)));
		case .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor, .VectorReduceSmax, .VectorReduceSmin, .VectorReduceUmax,
			.VectorReduceUmin, .VectorReduceFadd, .VectorReduceFmul, .VectorReduceFmax, .VectorReduceFmin, .VectorReduceFmaximum, .VectorReduceFminimum:
			VisitVectorReduce(call);
		case .VectorPartialReduceAdd:
			let sum = Arg(0);
			let input = Arg(1);
			SetValue(call, mDAG.GetNode(ISD.PARTIAL_REDUCE_UMLA, loc, sum.Type, sum, input, mDAG.GetConstant(1, loc, input.Type)));
		case .VectorPartialReduceFadd:
			let sum = Arg(0);
			let input = Arg(1);
			SetValue(call, mDAG.GetNode(ISD.PARTIAL_REDUCE_FMLA, loc, sum.Type, sum, input, mDAG.GetConstantFP(1.0, loc, input.Type)));
		case .GetActiveLaneMask: VisitGetActiveLaneMask(call);
		case .ExperimentalGetVectorLength: VisitGetVectorLength(call);
		case .ExperimentalCttzElts: VisitCttzElts(call);
		case .VectorInsert:
			let vector = Arg(0);
			let part = Arg(1);
			SetValue(call, mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, TypeOf(call), vector, part, mDAG.GetVectorIdxConstant(IntArg(2), loc)));
		case .VectorExtract:
			let vector = Arg(0);
			SetValue(call, mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, TypeOf(call), vector, mDAG.GetVectorIdxConstant(IntArg(1), loc)));
		case .ExperimentalVectorMatch: VisitVectorMatch(call);
		case .VectorReverse: VisitVectorReverse(call);
		case .VectorSpliceLeft, .VectorSpliceRight: VisitVectorSplice(call);
		case .VectorInterleave2: VisitVectorInterleave(call, 2);
		case .VectorInterleave3: VisitVectorInterleave(call, 3);
		case .VectorInterleave4: VisitVectorInterleave(call, 4);
		case .VectorInterleave5: VisitVectorInterleave(call, 5);
		case .VectorInterleave6: VisitVectorInterleave(call, 6);
		case .VectorInterleave7: VisitVectorInterleave(call, 7);
		case .VectorInterleave8: VisitVectorInterleave(call, 8);
		case .VectorDeinterleave2: VisitVectorDeinterleave(call, 2);
		case .VectorDeinterleave3: VisitVectorDeinterleave(call, 3);
		case .VectorDeinterleave4: VisitVectorDeinterleave(call, 4);
		case .VectorDeinterleave5: VisitVectorDeinterleave(call, 5);
		case .VectorDeinterleave6: VisitVectorDeinterleave(call, 6);
		case .VectorDeinterleave7: VisitVectorDeinterleave(call, 7);
		case .VectorDeinterleave8: VisitVectorDeinterleave(call, 8);
		case .ExperimentalVectorCompress: Ternary(ISD.VECTOR_COMPRESS, flags);
		case .ExperimentalVectorExtractLastActive: VisitVectorExtractLastActive(call);
		case .ExperimentalVectorHistogramAdd: VisitVectorHistogram(call);
		case .LoopDependenceWarMask, .LoopDependenceRawMask:
			let source = Arg(0);
			let sink = Arg(1);
			let size = Arg(2);
			SetValue(call, mDAG.GetNode((id == .LoopDependenceWarMask) ? ISD.LOOP_DEPENDENCE_WAR_MASK : ISD.LOOP_DEPENDENCE_RAW_MASK, loc, TypeOf(call),
				SDValue[?](source, sink, size, mDAG.GetConstant(0, loc, MVT.i64))));
		case .ExperimentalConvergenceAnchor: SetValue(call, mDAG.GetNode(ISD.CONVERGENCECTRL_ANCHOR, loc, MVT.Untyped));
		case .ExperimentalConvergenceEntry: SetValue(call, mDAG.GetNode(ISD.CONVERGENCECTRL_ENTRY, loc, MVT.Untyped));

		case .ExperimentalStackmap: VisitStackmap(call);
		case .ExperimentalPatchpoint, .ExperimentalPatchpointVoid: VisitPatchpoint(call);
		case .ExperimentalGcStatepoint: LowerStatepoint(call);
		case .ExperimentalGcResult: VisitGCResult(call);
		case .ExperimentalGcRelocate: VisitGCRelocate(call);
		case .ExperimentalDeoptimize: LowerDeoptimizeCall(call);
		case .Gcroot:
			let alloca = ((Value)call.GetOperand(0)).StripPointerCasts();
			MF.mGCInfo.mRoots.Add((((FrameIndexSDNode)GetValue(alloca).mNode).mIndex, 0));
		case .Stackguard: VisitStackguard(call);
		case .Stackprotector: VisitStackprotector(call);
		case .CallbrLandingpad: VisitCallBrLandingPad(call);
		case .CallPreallocatedSetup:
			let node = mDAG.GetNode(ISD.PREALLOCATED_SETUP, Loc, MVT.Other, GetRoot(), mDAG.GetSrcValue(FindPreallocatedCall(call)));
			SetValue(call, node);
			mDAG.SetRoot(node);
		case .CallPreallocatedArg:
			let index = mDAG.GetTargetConstant((.)((ConstantInt)call.GetOperand(1)).ZExtValue, Loc, MVT.i32);
			let node = mDAG.GetNode(ISD.PREALLOCATED_ARG, Loc, mDAG.GetVTList(TLI.GetPointerTy(Layout), MVT.Other),
				SDValue[?](GetRoot(), mDAG.GetSrcValue(FindPreallocatedCall((.)call.GetOperand(0))), index));
			SetValue(call, node);
			mDAG.SetRoot(node.GetValue(1));
		case .Localescape:
			// Directly emit some LOCAL_ESCAPE machine instrs. Label assignment emission is the same on all targets.
			for (int i < call.mNumArgs)
			{
				let slot = call.GetOperand(i).StripPointerCasts();
				// Skip null pointers. They represent a hole in index space.
				if (slot is ConstantPointerNull)
					continue;
				let name = MF.mContext.GetOrCreateFrameAllocSymbol(DwarfDebug.DropManglingEscape(MF.mSource.Name), i);
				MF.Build(mFuncInfo.mBlock, mFuncInfo.mInsertPoint, TargetOpcode.LOCAL_ESCAPE, Loc.mDebugLoc).Add(.Symbol(name))
					.Frame(mFuncInfo.mStaticAllocaMap[(AllocaInst)slot]);
			}
		case .Localrecover:
			// Get the symbol that defines the frame offset.
			let func = (IRFunction)call.GetOperand(0).StripPointerCasts();
			let name = MF.mContext.GetOrCreateFrameAllocSymbol(DwarfDebug.DropManglingEscape(func.Name),
				(.)Math.Min(((ConstantInt)call.GetOperand(2)).ZExtValue, (uint64)int32.MaxValue));
			let frame = GetValue(call.GetOperand(1));
			// Create a MCSymbol for the label to avoid any target lowering that would make this PC relative.
			let offset = mDAG.GetNode(ISD.LOCAL_RECOVER, Loc, frame.Type, mDAG.GetMCSymbol(name, frame.Type));
			// Add the offset to the FP.
			SetValue(call, mDAG.GetMemBasePlusOffset(frame, offset, Loc));
		case .EhExceptionpointer, .EhExceptioncode:
			// Get the exception pointer vreg, copy from it, and resize it to fit.
			let type = TLI.GetPointerTy(Layout);
			let register = mFuncInfo.GetCatchPadExceptionPointer(call.GetOperand(0), TLI.GetRegClassFor(type));
			var value = mDAG.GetCopyFromReg(mDAG.EntryNode, Loc, register, type);
			if (call.IntrinsicID == .EhExceptioncode)
				value = mDAG.GetZExtOrTrunc(value, Loc, MVT.i32);
			SetValue(call, value);
		case .Objectsize, .IsConstant, .LoadRelative, .TypeCheckedLoad, .TypeCheckedLoadRelative, .MatrixMultiply, .MatrixTranspose, .MatrixColumnMajorLoad,
			.MatrixColumnMajorStore,
			.Gcread, .Gcwrite, .InstrprofCover, .InstrprofIncrement, .InstrprofTimestamp, .InstrprofValueProfile,
			.InstrprofMcdcParameters, .InstrprofMcdcTvbitmapUpdate, .IcallBranchFunnel, .ExperimentalConvergenceLoop, .None:
			// Other passes lower some of these before. The rest is not there yet.
			CodeGenError.Fatal(scope $"intrinsic '{call.IntrinsicName}' in the code generator");
		default: VisitTargetIntrinsic(call);
		}
	}

	void ExpandPowI(CallBase call)
	{
		let loc = Loc;
		let value = GetValue(call.GetOperand(0));
		let power = GetValue(call.GetOperand(1));
		let type = value.Type;
		if (let constant = power.mNode as ConstantSDNode)
		{
			let exponent = (int)constant.SExtValue;
			if (exponent == 0)
			{
				SetValue(call, mDAG.GetConstantFP(1.0, loc, type));
				return;
			}
			if (TLI.IsBeneficialToExpandPowI(exponent, mDAG.ShouldOptForSize))
			{
				// Square and multiply.
				SDValue result = .();
				var square = value;
				for (var rest = Math.Abs(exponent); rest != 0; rest >>= 1)
				{
					if ((rest & 1) != 0)
						result = result.IsValid ? mDAG.GetNode(ISD.FMUL, loc, type, result, square) : square;
					square = mDAG.GetNode(ISD.FMUL, loc, type, square, square);
				}
				if (exponent < 0)
					result = mDAG.GetNode(ISD.FDIV, loc, type, mDAG.GetConstantFP(1.0, loc, type), result);
				SetValue(call, result);
				return;
			}
		}
		SetValue(call, mDAG.GetNode(ISD.FPOWI, loc, type, value, power));
	}

	/// Legalization cannot always widen fixed point divisions, since the wide type may be illegal. So this happens here.
	void ExpandDivFix(CallBase call, int32 opcode)
	{
		let loc = Loc;
		var lhs = GetValue(call.GetOperand(0));
		var rhs = GetValue(call.GetOperand(1));
		let scale = GetValue(call.GetOperand(2));
		let type = lhs.Type;
		let isSigned = (opcode == ISD.SDIVFIX) || (opcode == ISD.SDIVFIXSAT);
		let isSaturating = (opcode == ISD.SDIVFIXSAT) || (opcode == ISD.UDIVFIXSAT);
		let digits = (int)((ConstantSDNode)scale.mNode).ZExtValue;
		if (((digits > 0) || (isSaturating && isSigned)) && (TLI.IsTypeLegal(type) || (type.IsVector && TLI.IsTypeLegal(type.Scalar))))
		{
			let action = TLI.GetFixedPointOperationAction(opcode, type, digits);
			if ((action != .Legal) && (action != .Custom))
			{
				let elementVT = EVT.Integer(type.ScalarBits + 1);
				let wideVT = type.IsVector ? EVT.Vector(elementVT, type.Count, type.IsScalableVector) : elementVT;
				lhs = mDAG.GetExtOrTrunc(isSigned, lhs, loc, wideVT);
				rhs = mDAG.GetExtOrTrunc(isSigned, rhs, loc, wideVT);
				let one = mDAG.GetConstant(1, loc, TLI.GetShiftAmountTy(wideVT, Layout));
				// Saturation has to happen at the old width, so shift up to have it there.
				if (isSaturating)
					lhs = mDAG.GetNode(ISD.SHL, loc, wideVT, lhs, one);
				var result = mDAG.GetNode(opcode, loc, wideVT, lhs, rhs, scale);
				if (isSaturating)
					result = mDAG.GetNode(isSigned ? ISD.SRA : ISD.SRL, loc, wideVT, result, one);
				SetValue(call, mDAG.GetZExtOrTrunc(result, loc, type));
				return;
			}
		}
		SetValue(call, mDAG.GetNode(opcode, loc, type, lhs, rhs, scale));
	}

	void VisitTrap(CallBase call)
	{
		let loc = Loc;
		let name = call.GetFnAttr("trap-func-name")?.mString;
		let isUbsan = call.IntrinsicID == .Ubsantrap;
		if ((name == null) || name.IsEmpty)
		{
			let root = GetRoot();
			if (isUbsan)
				mDAG.SetRoot(mDAG.GetNode(ISD.UBSANTRAP, loc, MVT.Other, root, mDAG.GetTargetConstant(((ConstantInt)call.GetOperand(0)).mValue.ZExtValue, loc, MVT.i32)));
			else
				mDAG.SetRoot(mDAG.GetNode((call.IntrinsicID == .Trap) ? ISD.TRAP : ISD.DEBUGTRAP, loc, MVT.Other, root));
			if (call.CannotMerge)
			{
				var info = mDAG.GetExtraInfo(mDAG.Root.mNode);
				info.mNoMerge = true;
				mDAG.SetExtraInfo(mDAG.Root.mNode, info);
			}
			return;
		}
		let info = scope CallLoweringInfo(mDAG);
		if (isUbsan)
			info.mArgs.Add(.(GetValue(call.GetOperand(0)), call.GetOperand(0).mType, call.GetOperand(0)));
		info.mLoc = loc;
		info.mChain = GetRoot();
		info.SetLibCallee(CallingConv.cC, call.mType, mDAG.GetExternalSymbol(name, TLI.GetPointerTy(Layout)));
		info.mNoMerge = call.CannotMerge;
		mDAG.SetRoot(TLI.LowerCallTo(info).chain);
	}

	void VisitGetFPEnv(CallBase call)
	{
		let loc = Loc;
		let type = TypeOf(call);
		let root = GetRoot();
		SDValue result;
		if (TLI.IsOperationLegalOrCustom(ISD.GET_FPENV, type))
			result = mDAG.GetNode(ISD.GET_FPENV, loc, mDAG.GetVTList(type, MVT.Other), SDValue[?](root));
		else
		{
			// The environment goes through memory.
			let alignment = mDAG.GetEVTAlign(type);
			let slot = mDAG.CreateStackTemporary(type, alignment);
			let info = MachinePointerInfo.FixedStack(MF, ((FrameIndexSDNode)slot.mNode).mIndex);
			let mmo = MF.CreateMemOperand(info, .Store, .None, alignment);
			let chain = mDAG.GetGetFPEnv(root, loc, slot, type, mmo);
			result = mDAG.GetLoad(type, loc, chain, slot, info);
		}
		SetValue(call, result);
		mDAG.SetRoot(result.GetValue(1));
	}

	void VisitSetFPEnv(CallBase call)
	{
		let loc = Loc;
		let value = GetValue(call.GetOperand(0));
		let type = value.Type;
		var chain = GetRoot();
		if (TLI.IsOperationLegalOrCustom(ISD.SET_FPENV, type))
			chain = mDAG.GetNode(ISD.SET_FPENV, loc, MVT.Other, chain, value);
		else
		{
			let alignment = mDAG.GetEVTAlign(type);
			let slot = mDAG.CreateStackTemporary(type, alignment);
			let info = MachinePointerInfo.FixedStack(MF, ((FrameIndexSDNode)slot.mNode).mIndex);
			chain = mDAG.GetStore(chain, loc, value, slot, info, alignment, .Store);
			chain = mDAG.GetSetFPEnv(chain, loc, slot, type, MF.CreateMemOperand(info, .Load, .None, alignment));
		}
		mDAG.SetRoot(chain);
	}

	void VisitPtrMask(CallBase call)
	{
		let loc = Loc;
		let pointer = GetValue(call.GetOperand(0));
		var mask = GetValue(call.GetOperand(1));
		let type = TypeOf(call.GetOperand(0));
		let memoryVT = TLI.GetMemValueType(Layout, call.GetOperand(0).mType);
		// Bits outside of the index stay.
		if (mask.Type.ScalarBits < memoryVT.ScalarBits)
		{
			let highOnes = mDAG.GetNode(ISD.SHL, loc, type, mDAG.GetAllOnesConstant(loc, type), mDAG.GetShiftAmountConstant((.)mask.Type.ScalarBits, type, loc));
			mask = mDAG.GetNode(ISD.OR, loc, type, mDAG.GetZExtOrTrunc(mask, loc, type), highOnes);
		}
		else if (mask.Type != type)
			mask = mDAG.GetPtrExtOrTrunc(mask, loc, type);
		SetValue(call, mDAG.GetNode(ISD.AND, loc, type, pointer, mask));
	}

	// Vectors

	void VisitVectorReduce(CallBase call)
	{
		let loc = Loc;
		let first = GetValue(call.GetOperand(0));
		let second = (call.mNumArgs > 1) ? GetValue(call.GetOperand(1)) : SDValue();
		let type = TypeOf(call);
		let flags = FlagsOf(call);
		int32 opcode;
		switch (call.IntrinsicID)
		{
		case .VectorReduceFadd, .VectorReduceFmul:
			let isSum = call.IntrinsicID == .VectorReduceFadd;
			if (flags.Has(.AllowReassociation))
			{
				let reduced = mDAG.GetNode(isSum ? ISD.VECREDUCE_FADD : ISD.VECREDUCE_FMUL, loc, type, second, flags);
				SetValue(call, mDAG.GetNode(isSum ? ISD.FADD : ISD.FMUL, loc, type, first, reduced, flags));
			}
			else
				SetValue(call, mDAG.GetNode(isSum ? ISD.VECREDUCE_SEQ_FADD : ISD.VECREDUCE_SEQ_FMUL, loc, type, first, second, flags));
			return;
		case .VectorReduceAdd: opcode = ISD.VECREDUCE_ADD;
		case .VectorReduceMul: opcode = ISD.VECREDUCE_MUL;
		case .VectorReduceAnd: opcode = ISD.VECREDUCE_AND;
		case .VectorReduceOr: opcode = ISD.VECREDUCE_OR;
		case .VectorReduceXor: opcode = ISD.VECREDUCE_XOR;
		case .VectorReduceSmax: opcode = ISD.VECREDUCE_SMAX;
		case .VectorReduceSmin: opcode = ISD.VECREDUCE_SMIN;
		case .VectorReduceUmax: opcode = ISD.VECREDUCE_UMAX;
		case .VectorReduceUmin: opcode = ISD.VECREDUCE_UMIN;
		case .VectorReduceFmax: opcode = ISD.VECREDUCE_FMAX;
		case .VectorReduceFmin: opcode = ISD.VECREDUCE_FMIN;
		case .VectorReduceFmaximum: opcode = ISD.VECREDUCE_FMAXIMUM;
		default: opcode = ISD.VECREDUCE_FMINIMUM;
		}
		SetValue(call, mDAG.GetNode(opcode, loc, type, first, flags));
	}

	void VisitGetActiveLaneMask(CallBase call)
	{
		let loc = Loc;
		let type = TypeOf(call);
		let index = GetValue(call.GetOperand(0));
		let tripCount = GetValue(call.GetOperand(1));
		if (!TLI.ShouldExpandGetActiveLaneMask(type, index.Type))
		{
			SetValue(call, mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, loc, type, index, tripCount));
			return;
		}
		let vectorVT = EVT.Vector(index.Type, type.Count, type.IsScalableVector);
		let vectorIndex = mDAG.GetSplat(vectorVT, loc, index);
		let vectorTripCount = mDAG.GetSplat(vectorVT, loc, tripCount);
		let induction = mDAG.GetNode(ISD.UADDSAT, loc, vectorVT, vectorIndex, mDAG.GetStepVector(loc, vectorVT));
		SetValue(call, mDAG.GetSetCC(loc, type, induction, vectorTripCount, .SETULT));
	}

	void VisitGetVectorLength(CallBase call)
	{
		let loc = Loc;
		let factor = (int)((ConstantInt)call.GetOperand(1)).mValue.ZExtValue;
		let isScalable = !((ConstantInt)call.GetOperand(2)).mValue.IsZero;
		var count = GetValue(call.GetOperand(0));
		if (!TLI.ShouldExpandGetVectorLength(count.Type, factor, isScalable))
		{
			VisitTargetIntrinsic(call);
			return;
		}
		// umin(count, the most elements that fit).
		let type = TypeOf(call);
		if (count.Type.BitsLT(type))
			count = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, count);
		let limit = mDAG.GetElementCount(loc, count.Type, factor, isScalable);
		let least = mDAG.GetNode(ISD.UMIN, loc, count.Type, count, limit);
		SetValue(call, mDAG.GetNode(ISD.TRUNCATE, loc, type, least));
	}

	void VisitCttzElts(CallBase call)
	{
		let loc = Loc;
		var mask = GetValue(call.GetOperand(0));
		if (!TLI.ShouldExpandCttzElements(mask.Type))
		{
			VisitTargetIntrinsic(call);
			return;
		}
		let count = mask.Type.Count;
		let isScalable = mask.Type.IsScalableVector;
		if (isScalable)
			CodeGenError.Fatal("llvm.experimental.cttz.elts of a scalable vector");
		if (mask.Type.Scalar != MVT.i1)
			mask = mDAG.GetSetCC(loc, EVT.Vector(MVT.i1, count), mask, mDAG.GetConstant(0, loc, mask.Type), .SETNE);
		// The elements only have to hold the count, or one less if no element set is poison.
		let isPoison = !((ConstantInt)call.GetOperand(1)).mValue.IsZero;
		let largest = isPoison ? (count - 1) : count;
		var bits = Math.Min((int)TypeOf(call).Bits, APInt(64, (uint64)largest).ActiveBits);
		bits = Math.Max(MathExtras.PowerOf2Ceil(bits), 8);
		let elementVT = EVT.Integer(bits);
		let vectorVT = EVT.Vector(elementVT, count);
		let length = mDAG.GetElementCount(loc, elementVT, count, false);
		let steps = mDAG.GetStepVector(loc, vectorVT);
		let splat = mDAG.GetSplat(vectorVT, loc, length);
		let distance = mDAG.GetNode(ISD.SUB, loc, vectorVT, splat, steps);
		let extended = mDAG.GetNode(ISD.SIGN_EXTEND, loc, vectorVT, mask);
		let active = mDAG.GetNode(ISD.AND, loc, vectorVT, distance, extended);
		let most = mDAG.GetNode(ISD.VECREDUCE_UMAX, loc, elementVT, active);
		SetValue(call, mDAG.GetZExtOrTrunc(mDAG.GetNode(ISD.SUB, loc, elementVT, length, most), loc, TypeOf(call)));
	}

	void VisitVectorMatch(CallBase call)
	{
		let loc = Loc;
		let values = GetValue(call.GetOperand(0));
		let needles = GetValue(call.GetOperand(1));
		let mask = GetValue(call.GetOperand(2));
		let count = needles.Type.Count;
		if (!TLI.ShouldExpandVectorMatch(values.Type, count))
		{
			VisitTargetIntrinsic(call);
			return;
		}
		let type = mask.Type;
		var result = mDAG.GetConstant(0, loc, type);
		for (int i < count)
		{
			let needle = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, needles.Type.Scalar, needles, mDAG.GetVectorIdxConstant((uint64)i, loc));
			let splat = mDAG.GetNode(ISD.SPLAT_VECTOR, loc, values.Type, needle);
			result = mDAG.GetNode(ISD.OR, loc, type, result, mDAG.GetSetCC(loc, type, values, splat, .SETEQ));
		}
		SetValue(call, mDAG.GetNode(ISD.AND, loc, type, result, mask));
	}

	void VisitVectorExtractLastActive(CallBase call)
	{
		let loc = Loc;
		let data = GetValue(call.GetOperand(0));
		let mask = GetValue(call.GetOperand(1));
		let type = TypeOf(call);
		let index = mDAG.GetNode(ISD.VECTOR_FIND_LAST_ACTIVE, loc, TLI.GetVectorIdxTy(Layout), mask);
		var result = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, data, index);
		let other = call.GetOperand(2);
		if (!(other is UndefValue))
		{
			let passThru = GetValue(other);
			let anyActive = mDAG.GetNode(ISD.VECREDUCE_OR, loc, mask.Type.Scalar, mask);
			result = mDAG.GetSelect(loc, type, anyActive, result, passThru);
		}
		SetValue(call, result);
	}

	void VisitVectorHistogram(CallBase call)
	{
		let loc = Loc;
		let pointers = call.GetOperand(0);
		let increment = GetValue(call.GetOperand(1));
		let mask = GetValue(call.GetOperand(2));
		let type = increment.Type;
		let root = mDAG.Root;
		GetGatherAddress(pointers, call.mParent, (.)type.Scalar.StoreSize, let base_, var index, let scale);
		let mmo = MF.CreateMemOperand(.Unknown(pointers.mType.ScalarType.AddressSpace), .Load | .Store, .None, mDAG.GetEVTAlign(type), AAMDNodes(call), call.GetMetadata((.)MDKind.Range));
		index = ExtendGatherIndex(index);
		let id = mDAG.GetTargetConstant((uint64)call.IntrinsicID.Underlying, loc, MVT.i32);
		let result = mDAG.GetMaskedHistogram(mDAG.GetVTList(MVT.Other), type, loc, SDValue[?](root, increment, mask, base_, index, scale, id), mmo, .SignedScaled);
		SetValue(call, result);
		mDAG.SetRoot(result);
	}

	void VisitVectorReverse(CallBase call)
	{
		let loc = Loc;
		let type = TypeOf(call);
		let value = GetValue(call.GetOperand(0));
		if (type.IsScalableVector)
		{
			SetValue(call, mDAG.GetNode(ISD.VECTOR_REVERSE, loc, type, value));
			return;
		}
		let mask = scope List<int32>();
		for (int i < type.Count)
			mask.Add((.)(type.Count - 1 - i));
		SetValue(call, mDAG.GetVectorShuffle(type, loc, value, mDAG.GetUndef(type), mask));
	}

	void VisitVectorSplice(CallBase call)
	{
		let loc = Loc;
		let type = TypeOf(call);
		let first = GetValue(call.GetOperand(0));
		let second = GetValue(call.GetOperand(1));
		let offset = ((ConstantInt)call.GetOperand(2)).mValue.ZExtValue;
		let isLeft = call.IntrinsicID == .VectorSpliceLeft;
		if (type.IsScalableVector)
		{
			SetValue(call, mDAG.GetNode(isLeft ? ISD.VECTOR_SPLICE_LEFT : ISD.VECTOR_SPLICE_RIGHT, loc, type, first, second,
				mDAG.GetConstant(offset, loc, TLI.GetVectorIdxTy(Layout))));
			return;
		}
		let start = isLeft ? (int)offset : (type.Count - (int)offset);
		let mask = scope List<int32>();
		for (int i < type.Count)
			mask.Add((.)(start + i));
		SetValue(call, mDAG.GetVectorShuffle(type, loc, first, second, mask));
	}

	void VisitVectorInterleave(CallBase call, int factor)
	{
		let loc = Loc;
		let type = TypeOf(call);
		let parts = scope List<SDValue>();
		for (int i < factor)
			parts.Add(GetValue(call.GetOperand(i)));
		let partVT = parts[0].Type;
		if (!type.IsScalableVector && (factor == 2))
		{
			let whole = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, parts);
			let mask = scope List<int32>();
			for (int i < partVT.Count)
			{
				mask.Add((.)i);
				mask.Add((.)(i + partVT.Count));
			}
			SetValue(call, mDAG.GetVectorShuffle(type, loc, whole, mDAG.GetUndef(type), mask));
			return;
		}
		// The node has one result for each part.
		let types = scope List<EVT>();
		for (int i < factor)
			types.Add(partVT);
		let node = mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, mDAG.GetVTList((Span<EVT>)types), parts);
		let results = scope List<SDValue>();
		for (int i < factor)
			results.Add(node.GetValue(i));
		SetValue(call, mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, results));
	}

	void VisitVectorDeinterleave(CallBase call, int factor)
	{
		let loc = Loc;
		let whole = GetValue(call.GetOperand(0));
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, call.mType, types);
		let type = types[0];
		let parts = scope List<SDValue>();
		for (int i < factor)
			parts.Add(mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, whole, mDAG.GetVectorIdxConstant((uint64)(type.Count * i), loc)));
		if (!type.IsScalableVector && (factor == 2))
		{
			SDValue[2] results = ?;
			for (int start < 2)
			{
				let mask = scope List<int32>();
				for (int i < type.Count)
					mask.Add((.)(start + 2 * i));
				results[start] = mDAG.GetVectorShuffle(type, loc, parts[0], parts[1], mask);
			}
			SetValue(call, mDAG.GetMergeValues(results, loc));
			return;
		}
		SetValue(call, mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, mDAG.GetVTList((Span<EVT>)types), parts));
	}
}
