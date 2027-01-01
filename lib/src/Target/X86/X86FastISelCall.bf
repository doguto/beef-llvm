// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp: arguments, returns, calls and intrinsics
using System;
using System.Collections;
using BeefLLVM.TargetParser;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86FastISel
{
	static MCRegister[6] sGPR32Args = .(X86.EDI, X86.ESI, X86.EDX, X86.ECX, X86.R8D, X86.R9D);
	static MCRegister[6] sGPR64Args = .(X86.RDI, X86.RSI, X86.RDX, X86.RCX, X86.R8, X86.R9);
	static MCRegister[8] sXMMArgs = .(X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.XMM4, X86.XMM5, X86.XMM6, X86.XMM7);

	/// Handles functions whose arguments are all simple numbers in registers.
	protected override bool FastLowerArguments()
	{
		let func = mMF.mSource;
		if (func.FunctionType.mVarArg || (func.mCallingConv != CallingConv.cC) || mSubtarget.IsCallingConvWin64(func.mCallingConv) || !mSubtarget.Is64Bit || mSubtarget.UseSoftFloat)
			return false;
		int gprCount = 0, xmmCount = 0;
		for (let arg in func.mArgs)
		{
			if (arg.HasAttribute(.ByVal) || arg.HasAttribute(.InReg) || arg.HasAttribute(.StructRet) || arg.HasAttribute(.SwiftSelf) || arg.HasAttribute(.SwiftAsync) ||
				arg.HasAttribute(.SwiftError) || arg.HasAttribute(.Nest) || arg.mType.IsStruct || arg.mType.IsArray || arg.mType.IsVector)
				return false;
			let type = mTLI.GetValueType(mDL, arg.mType);
			if (!type.IsSimple)
				return false;
			switch (type.Simple)
			{
			case MVT.i32, MVT.i64: gprCount++;
			case MVT.f32, MVT.f64:
				if (!mSubtarget.HasSSE1)
					return false;
				xmmCount++;
			default: return false;
			}
			if ((gprCount > 6) || (xmmCount > 8))
				return false;
		}
		gprCount = 0;
		xmmCount = 0;
		for (let arg in func.mArgs)
		{
			let type = mTLI.GetValueType(mDL, arg.mType).Simple;
			let regClass = mTLI.GetRegClassFor(type);
			let source = (type == MVT.i32) ? sGPR32Args[gprCount++] : ((type == MVT.i64) ? sGPR64Args[gprCount++] : sXMMArgs[xmmCount++]);
			// Without another copy, the register would not count as live into the function if only bitcasts use it.
			let value = mMRI.GetOrAddLiveIn(source, regClass);
			let result = CreateResultReg(regClass);
			Build(TargetOpcode.COPY).Def(result).Use(value, .Kill);
			UpdateValueMap(arg, result);
		}
		return true;
	}

	bool IsGuaranteedTailCall(uint32 convention) => ((convention == CallingConv.cFast) && mTM.mOptions.mGuaranteedTailCallOpt) || (convention == CallingConv.cTail) ||
		(convention == CallingConv.cSwiftTail);

	bool SelectRet(Instruction inst)
	{
		let func = mMF.mSource;
		let info = (X86MachineFunctionInfo)mMF.mInfo;
		if (!mFuncInfo.mCanLowerReturn || mTLI.SupportsSplitCSR(mMF))
			return false;
		for (let arg in func.mArgs)
		{
			if (mTLI.SupportSwiftError && arg.HasAttribute(.SwiftError))
				return false;
		}
		let convention = func.mCallingConv;
		switch (convention)
		{
		case CallingConv.cC, CallingConv.cFast, CallingConv.cX86FastCall, CallingConv.cX86StdCall, CallingConv.cX86ThisCall, CallingConv.cX86_64SysV, CallingConv.cWin64:
		default: return false;
		}
		if (!MathExtras.IsUIntN(16, (uint64)info.mBytesToPopOnReturn) || IsGuaranteedTailCall(convention) || func.FunctionType.mVarArg)
			return false;
		let returned = scope List<Register>();
		if (inst.NumOperands > 0)
		{
			let outs = scope List<OutputArg>();
			mTLI.GetReturnInfo(func, outs);
			let locs = scope List<CCValAssign>();
			scope CCState(convention, false, mMF, mTLI, locs).AnalyzeReturn(outs, => X86CallingConv.RetCC_X86);
			let value = (Value)inst.GetOperand(0);
			let register = GetRegForValue(value);
			if (!register.IsValid || (locs.Count != 1))
				return false;
			let place = locs[0];
			// The tables do not say everything about results on the x87 stack.
			if ((place.mInfo != .Full) || !place.IsReg || (place.Register == X86.FP0) || (place.Register == X86.FP1))
				return false;
			var source = Register(register.mID + (uint32)place.mIndex);
			var sourceVT = mTLI.GetValueType(mDL, value.mType);
			if (sourceVT != place.mValVT)
			{
				let flags = outs[0].mFlags;
				if (((sourceVT != MVT.i1) && (sourceVT != MVT.i8) && (sourceVT != MVT.i16)) || (!flags.mIsZExt && !flags.mIsSExt))
					return false;
				if (sourceVT == MVT.i1)
				{
					if (flags.mIsSExt)
						return false;
					source = FastEmitZExtFromI1(MVT.i8, source);
					sourceVT = MVT.i8;
				}
				if (sourceVT != place.mValVT)
					source = FastEmitR(sourceVT.Simple, place.mValVT, flags.mIsZExt ? ISD.ZERO_EXTEND : ISD.SIGN_EXTEND, source);
			}
			// A copy between classes is very unlikely.
			if (!mMRI.GetClass(source).Contains(place.Register))
				return false;
			Build(TargetOpcode.COPY).Def(Register(place.Register)).Use(source);
			returned.Add(Register(place.Register));
		}
		// The address of the result is returned too. It was saved in the first block.
		if ((func.mAttributes.HasParam(0, .StructRet) || func.mAttributes.HasParam(1, .StructRet)) && (convention != CallingConv.cSwift) && (convention != CallingConv.cSwiftTail))
		{
			let result = Register(mSubtarget.IsTarget64BitLP64 ? X86.RAX : X86.EAX);
			Build(TargetOpcode.COPY).Def(result).Use(info.mSRetReturnReg);
			returned.Add(result);
		}
		MachineInstr ret;
		if (info.mBytesToPopOnReturn != 0)
			ret = Build(mSubtarget.Is64Bit ? X86.RETI64 : X86.RETI32).Imm(info.mBytesToPopOnReturn);
		else
			ret = Build(mSubtarget.Is64Bit ? X86.RET64 : X86.RET32);
		for (let register in returned)
			ret.Use(register, .Implicit);
		return true;
	}

	/// How many bytes a function with an address for its result removes from the stack.
	int BytesPoppedForSRet(CallInfo info)
	{
		if (mSubtarget.Is64Bit || mSubtarget.IsTargetMCU || Triple(mSubtarget.mTriple).IsMSVCRT)
			return 0;
		switch (info.mCallConv)
		{
		case CallingConv.cFast, CallingConv.cGHC, CallingConv.cHiPE, CallingConv.cTail, CallingConv.cSwiftTail: return 0;
		default:
		}
		let call = info.mCall;
		return ((call != null) && ((call.mNumArgs == 0) || !call.ParamHasAttr(0, .StructRet) || call.ParamHasAttr(0, .InReg))) ? 0 : 4;
	}

	bool CanLowerCall(CallInfo info)
	{
		let call = info.mCall;
		let convention = info.mCallConv;
		// The ABI may convert results of illegal types. Then the register would not have the type that other blocks expect.
		let types = scope List<IRType>();
		CodeGenAnalysis.ComputeValueTypes(mDL, info.mRetType, types);
		for (let irType in types)
		{
			if (IsTypeLegal(irType, let type))
				continue;
			if ((type == MVT.Other) || (mTLI.GetRegisterTypeForCallingConv(convention, type) != mTLI.GetRegisterType(type)))
				return false;
		}
		if ((call != null) && (call.HasFnAttr(.NoCfCheck) || call.HasFnAttr("no_caller_saved_registers") || call.HasFnAttr("no_callee_saved_registers")))
			return false;
		if (mSubtarget.UseIndirectThunkCalls)
			return false;
		switch (convention)
		{
		case CallingConv.cC, CallingConv.cFast, CallingConv.cSwift, CallingConv.cX86FastCall, CallingConv.cX86StdCall, CallingConv.cX86ThisCall, CallingConv.cWin64,
			CallingConv.cX86_64SysV, CallingConv.cCFGuardCheck:
		default: return false;
		}
		if (info.mIsTailCall || IsGuaranteedTailCall(convention) || (info.mIsVarArg && mSubtarget.IsCallingConvWin64(convention)))
			return false;
		for (let flags in ref info.mOutFlags)
		{
			if (flags.mIsSwiftError || flags.mIsPreallocated || flags.mIsInAlloca)
				return false;
		}
		return !mSubtarget.Is64Bit || !ImportCallOptimization;
	}

	Register ExtendArgument(CCValAssign place, Register source, ref MVT type)
	{
		var value = source;
		Register Extend(int32 opcode) => FastEmitR(type, place.mLocVT, opcode, value);
		Register result;
		switch (place.mInfo)
		{
		case .Full: return value;
		case .SExt:
			if (type == MVT.i1)
				return .None;
			result = Extend(ISD.SIGN_EXTEND);
		case .ZExt:
			if (type == MVT.i1)
			{
				value = FastEmitZExtFromI1(MVT.i8, value);
				if (!value.IsValid)
					return .None;
				type = MVT.i8;
			}
			result = Extend(ISD.ZERO_EXTEND);
		case .AExt:
			result = Extend(ISD.ANY_EXTEND);
			if (!result.IsValid)
				result = Extend(ISD.ZERO_EXTEND);
			if (!result.IsValid)
				result = Extend(ISD.SIGN_EXTEND);
		case .BCvt: result = Extend(ISD.BITCAST);
		// Vectors and values that are passed through memory.
		default: return .None;
		}
		Runtime.Assert(result.IsValid, "cannot extend an argument");
		type = place.mLocVT;
		return result;
	}

	protected override bool FastLowerCall(CallInfo info)
	{
		if (!CanLowerCall(info))
			return false;
		let convention = info.mCallConv;
		let call = info.mCall;
		let is64Bit = mSubtarget.Is64Bit;
		let isWin64 = mSubtarget.IsCallingConvWin64(convention);
		let types = scope List<MVT>();
		let registers = scope List<Register>();
		let outs = scope List<OutputArg>();
		for (int i < info.mOutValues.Count)
		{
			let flags = info.mOutFlags[i];
			// Small constants need no extension if they are 32 bits wide from the start.
			if (let constant = info.mOutValues[i] as ConstantInt)
			{
				if (constant.mType.BitWidth < 32)
					info.mOutValues[i] = Context.GetInt(Context.GetInt(32), flags.mIsSExt ? constant.mValue.SExt(32) : constant.mValue.ZExt(32));
			}
			let value = info.mOutValues[i];
			var type = MVT.Other;
			Register register;
			let trunc = value as Instruction;
			if ((trunc != null) && (trunc.mOpcode == .Trunc) && trunc.mType.IsIntegerOf(1) && (call != null) && (trunc.mParent == call.mParent) && trunc.HasOneUse)
			{
				// Passes a boolean without truncating it first.
				let source = (Value)trunc.GetOperand(0);
				register = GetRegForValue(source);
				if (!register.IsValid || !IsTypeLegal(source.mType, out type))
					return false;
				register = FastEmitRI(type, type, ISD.AND, register, 1);
			}
			else
			{
				if (!IsTypeLegal(value.mType, out type) || (type.IsVector && (type.Scalar == MVT.i1)))
					return false;
				register = GetRegForValue(value);
			}
			if (!register.IsValid)
				return false;
			registers.Add(register);
			types.Add(type);
			outs.Add(.(flags, type, type, value.mType, i, 0));
		}
		let locs = scope List<CCValAssign>();
		let state = scope CCState(convention, info.mIsVarArg, mMF, mTLI, locs);
		if (isWin64)
			state.AllocateStack(32, 8);
		state.AnalyzeCallOperands(outs, => X86CallingConv.CC_X86);
		let size = (int)state.AlignedCallFrameSize;
		Build(mTII.mCallFrameSetupOpcode).Imm(size).Imm(0).Imm(0);

		for (let place in locs)
		{
			let value = info.mOutValues[place.mIndex];
			var type = types[place.mIndex];
			if (type == MVT.x86mmx)
				return false;
			let register = ExtendArgument(place, registers[place.mIndex], ref type);
			if (!register.IsValid)
				return false;
			if (place.IsReg)
			{
				Build(TargetOpcode.COPY).Def(Register(place.Register)).Use(register);
				info.mOutRegs.Add(Register(place.Register));
				continue;
			}
			if (value is UndefValue)
				continue;
			let flags = info.mOutFlags[place.mIndex];
			var address = X86AddressMode();
			address.mBase = Register(mSubtarget.IsTarget64BitLP64 ? X86.RSP : X86.ESP);
			address.mDisp = place.Offset;
			let memory = mMF.CreateMemOperand(.Stack(mMF, place.Offset), .Store, .Scalar((.)EVT(type).StoreSize * 8), mDL.ABIAlign(value.mType));
			if (flags.mIsByVal)
			{
				var source = X86AddressMode();
				source.mBase = register;
				if (!TryEmitSmallMemcpy(address, source, (uint64)flags.mByValSize))
					return false;
			}
			else if ((value is ConstantInt) || (value is ConstantPointerNull))
			{
				// Other values must not be evaluated again.
				if (!EmitStore(type, value, ref address, memory))
					return false;
			}
			else if (!EmitStore(type, register, ref address, memory))
				return false;
		}
		// Calls through the PLT need the GOT pointer there.
		if (mSubtarget.IsPICStyleGOT)
			Build(TargetOpcode.COPY).Def(Register(X86.EBX)).Use(((X86InstrInfo)mTII).GetGlobalBaseReg(mMF));
		let hasVectorCount = is64Bit && info.mIsVarArg && !isWin64;
		if (hasVectorCount)
			Build(X86.MOV8ri).Def(Register(X86.AL)).Imm(state.GetFirstUnallocated(sXMMArgs));

		var target = X86AddressMode();
		// A library function only has a symbol.
		if ((info.mCallee != null) && !SelectCallAddress(info.mCallee, ref target))
			return false;
		MachineInstr inst;
		if ((info.mSymbol == null) && (target.mGlobal == null))
		{
			if (!target.mBase.IsValid)
				return false;
			// The register may be a part of the address and so in the wrong class.
			inst = Build(is64Bit ? X86.CALL64r : X86.CALL32r).Use(target.mBase);
		}
		else
		{
			var flags = mSubtarget.ClassifyGlobalFunctionReference(target.mGlobal, mMF.mSource.mModule);
			let func = target.mGlobal as IRFunction;
			if ((flags == X86II.MO_PLT) && !is64Bit && (mTM.mRelocModel == .Static) && (func != null) && func.IsIntrinsic)
				flags = X86II.MO_NO_FLAG;
			// Functions of other libraries may be called through a pointer in memory.
			let needsLoad = (flags == X86II.MO_DLLIMPORT) || (flags == X86II.MO_GOTPCREL) || (flags == X86II.MO_GOTPCREL_NORELAX) || (flags == X86II.MO_COFFSTUB);
			inst = Build(needsLoad ? (is64Bit ? X86.CALL64m : X86.CALL32m) : (is64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32));
			if (needsLoad)
				inst.Use(is64Bit ? Register(X86.RIP) : .None).Imm(1).Use(.None);
			inst.Add((info.mSymbol != null) ? MachineOperand.Symbol(info.mSymbol, flags) : MachineOperand.Global(target.mGlobal, 0, flags));
			if (needsLoad)
				inst.Use(.None);
		}
		inst.Add(.RegisterMask(mTRI.GetCallPreservedMask(mMF, convention)));
		if (mSubtarget.IsPICStyleGOT)
			inst.Use(Register(X86.EBX), .Implicit);
		if (hasVectorCount)
			inst.Use(Register(X86.AL), .Implicit);
		for (let register in info.mOutRegs)
			inst.Use(register, .Implicit);
		let popped = X86TargetLowering.IsCalleePop(convention, is64Bit, info.mIsVarArg, mTM.mOptions.mGuaranteedTailCallOpt) ? size : BytesPoppedForSRet(info);
		Build(mTII.mCallFrameDestroyOpcode).Imm(size).Imm(popped);
		CopyResults(info);
		info.mInst = inst;
		if (mTM.mOptions.mEmitCallGraphSection && (info.mCall != null) && info.mCall.IsIndirectCall)
			mMF.AddCallSite(inst, scope CallSiteInfo()..SetCalleeTypes(info.mCall));
		return true;
	}

	/// Copies the results of a call to virtual registers.
	void CopyResults(CallInfo info)
	{
		let locs = scope List<CCValAssign>();
		scope CCState(info.mCallConv, info.mIsVarArg, mMF, mTLI, locs).AnalyzeCallResult(info.mIns, => X86CallingConv.RetCC_X86);
		let result = mFuncInfo.CreateRegs(info.mRetType);
		for (int i < locs.Count)
		{
			let place = locs[i];
			let type = place.mValVT;
			let register = Register(result.mID + (uint32)i);
			let source = Register(place.Register);
			if (((type == MVT.f32) || (type == MVT.f64)) && (mSubtarget.Is64Bit || info.mIns[i].mFlags.mIsInReg) && !mSubtarget.HasSSE1)
				CodeGenError.Fatal("SSE register return with SSE disabled");
			info.mInRegs.Add(source);
			if (((place.Register != X86.FP0) && (place.Register != X86.FP1)) || !IsScalarFPTypeInSSEReg(type))
			{
				Build(TargetOpcode.COPY).Def(register).Use(source);
				continue;
			}
			// The x87 stack and SSE registers can only exchange values through memory, which also rounds this one.
			let wide = CreateResultReg(GetClass(X86RegClass.RFP80));
			Build(TargetOpcode.COPY).Def(wide).Use(source);
			let isFloat = type == MVT.f32;
			let bytes = type.Bits / 8;
			let slot = mMF.mFrame.CreateObject((.)bytes, (.)bytes);
			X86InstrInfo.AddFrameReference(Build(isFloat ? X86.ST_Fp80m32 : X86.ST_Fp80m64), mMF, slot).Use(wide);
			X86InstrInfo.AddFrameReference(Build(isFloat ? X86.MOVSSrm_alt : X86.MOVSDrm_alt).Def(register), mMF, slot);
		}
		info.mResultReg = result;
		info.mNumResultRegs = locs.Count;
	}

	// Intrinsics

	bool IsMemcpySmall(uint64 size) => size <= (mSubtarget.Is64Bit ? 32 : 16);

	/// Copies a few bytes with integer registers.
	bool TryEmitSmallMemcpy(X86AddressMode givenDest, X86AddressMode givenSource, uint64 size)
	{
		if (!IsMemcpySmall(size))
			return false;
		var dest = givenDest, source = givenSource;
		var rest = size;
		while (rest != 0)
		{
			let type = ((rest >= 8) && mSubtarget.Is64Bit) ? MVT.i64 : ((rest >= 4) ? MVT.i32 : ((rest >= 2) ? MVT.i16 : MVT.i8));
			bool isDone = EmitLoad(type, ref source, null, let register);
			isDone &= EmitStore(type, register, ref dest);
			Runtime.Assert(isDone, "cannot copy an integer");
			let bytes = (int64)type.Bits / 8;
			rest -= (uint64)bytes;
			dest.mDisp += bytes;
			source.mDisp += bytes;
		}
		return true;
	}

	protected override bool FastLowerIntrinsicCall(CallBase call)
	{
		switch (call.IntrinsicID)
		{
		case .ConvertFromFp16, .ConvertToFp16: return SelectHalfConversion(call);
		case .Frameaddress: return SelectFrameAddress(call);
		case .Memcpy:
			if (call.IsVolatileMemIntrinsic)
				return false;
			if (let size = call.GetOperand(2) as ConstantInt)
			{
				if (IsMemcpySmall(size.ZExtValue))
				{
					var dest = X86AddressMode();
					var source = X86AddressMode();
					return SelectAddress(call.GetOperand(0), ref dest) && SelectAddress(call.GetOperand(1), ref source) && TryEmitSmallMemcpy(dest, source, size.ZExtValue);
				}
			}
			return HasPointerSize(call) && (((Value)call.GetOperand(1)).mType.AddressSpace <= 255) && (((Value)call.GetOperand(0)).mType.AddressSpace <= 255) &&
				LowerCallTo(call, "memcpy", 3);
		case .Memset:
			return !call.IsVolatileMemIntrinsic && HasPointerSize(call) && (((Value)call.GetOperand(0)).mType.AddressSpace <= 255) && LowerCallTo(call, "memset", 3);
		case .Stackprotector:
			let slot = (AllocaInst)call.GetOperand(1);
			mMF.mFrame.mStackProtectorIndex = mFuncInfo.mStaticAllocaMap[slot];
			var address = X86AddressMode();
			return SelectAddress(slot, ref address) && EmitStore(PointerVT, (Value)call.GetOperand(0), ref address);
		case .Trap:
			Build(X86.TRAP);
			return true;
		case .Sqrt: return SelectSqrt(call);
		case .SaddWithOverflow, .UaddWithOverflow, .SsubWithOverflow, .UsubWithOverflow, .SmulWithOverflow, .UmulWithOverflow: return SelectOverflow(call);
		default:
		}
		switch (call.IntrinsicName)
		{
		case "llvm.x86.sse.cvttss2si", "llvm.x86.sse.cvttss2si64": return mSubtarget.HasSSE1 && SelectTruncatingConversion(call, false);
		case "llvm.x86.sse2.cvttsd2si", "llvm.x86.sse2.cvttsd2si64": return mSubtarget.HasSSE2 && SelectTruncatingConversion(call, true);
		case "llvm.x86.sse42.crc32.32.8": return SelectCRC32(call, X86.CRC32r32r8, X86.CRC32r32r8_EVEX);
		case "llvm.x86.sse42.crc32.32.16": return SelectCRC32(call, X86.CRC32r32r16, X86.CRC32r32r16_EVEX);
		case "llvm.x86.sse42.crc32.32.32": return SelectCRC32(call, X86.CRC32r32r32, X86.CRC32r32r32_EVEX);
		case "llvm.x86.sse42.crc32.64.64": return SelectCRC32(call, X86.CRC32r64r64, X86.CRC32r64r64_EVEX);
		default: return false;
		}
	}

	bool HasPointerSize(CallBase call) => ((Value)call.GetOperand(2)).mType.IsIntegerOf(mSubtarget.Is64Bit ? 64 : 32);

	bool SelectHalfConversion(CallBase call)
	{
		if (mSubtarget.UseSoftFloat || !mSubtarget.HasF16C)
			return false;
		let value = (Value)call.GetOperand(0);
		let isToHalf = call.IntrinsicID == .ConvertToFp16;
		var source = GetRegForValue(value);
		if (!source.IsValid || ((isToHalf ? value.mType : call.mType).mKind != .Float))
			return false;
		let vector = mTLI.GetRegClassFor(MVT.v8i16);
		Register result;
		if (isToHalf)
		{
			// The 4 is for the rounding mode of MXCSR.
			source = FastEmitInst(mSubtarget.HasVLX ? X86.VCVTPS2PHZ128rr : X86.VCVTPS2PHrr, vector, scope Register[](source), scope uint64[](4));
			let wide = CreateResultReg(GetClass(X86RegClass.GR32));
			Build(mSubtarget.HasAVX512 ? X86.VMOVPDI2DIZrr : X86.VMOVPDI2DIrr).Def(wide).Use(source, .Kill);
			result = FastEmitExtractSubReg(MVT.i16, wide, X86.sub_16bit);
		}
		else
		{
			source = FastEmitR(MVT.i16, MVT.i32, ISD.ZERO_EXTEND, source);
			source = FastEmitR(MVT.i32, MVT.v4i32, ISD.SCALAR_TO_VECTOR, source);
			source = FastEmitInst(mSubtarget.HasVLX ? X86.VCVTPH2PSZ128rr : X86.VCVTPH2PSrr, vector, scope Register[](source));
			result = CreateResultReg(mTLI.GetRegClassFor(MVT.f32));
			Build(TargetOpcode.COPY).Def(result).Use(source, .Kill);
		}
		UpdateValueMap(call, result);
		return true;
	}

	bool SelectFrameAddress(CallBase call)
	{
		if (mSubtarget.IsOSWindows)
			return false;
		if (!IsTypeLegal(call.mType, let type))
			return false;
		let is64Bit = type == MVT.i64;
		let regClass = GetClass(is64Bit ? X86RegClass.GR64 : X86RegClass.GR32);
		// This has to be set before asking for the frame register.
		mMF.mFrame.mIsFrameAddressTaken = true;
		var frame = mTRI.GetFrameRegister(mMF);
		if (mSubtarget.IsTarget64BitILP32)
			frame = X86Operand.GetSubSuperRegister(frame, 32);
		// Later passes do not like uses of the frame register itself.
		var address = EmitCopy(regClass, Register(frame));
		// Each frame starts with the address of the one before.
		for (int i < (int)((ConstantInt)call.GetOperand(0)).ZExtValue)
		{
			let next = CreateResultReg(regClass);
			Build(is64Bit ? X86.MOV64rm : X86.MOV32rm).Def(next).Use(address).Imm(1).Use(.None).Imm(0).Use(.None);
			address = next;
		}
		UpdateValueMap(call, address);
		return true;
	}

	bool SelectSqrt(CallBase call)
	{
		if (!mSubtarget.HasSSE1)
			return false;
		if (!IsTypeLegal(call.mType, let type))
			return false;
		int opcode;
		switch (type)
		{
		case MVT.f32: opcode = mSubtarget.HasAVX512 ? X86.VSQRTSSZr : (mSubtarget.HasAVX ? X86.VSQRTSSr : X86.SQRTSSr);
		case MVT.f64: opcode = mSubtarget.HasAVX512 ? X86.VSQRTSDZr : (mSubtarget.HasAVX ? X86.VSQRTSDr : X86.SQRTSDr);
		default: return false;
		}
		return ConvertFP(call, opcode, mTLI.GetRegClassFor(type));
	}

	/// An operation and the flag for its overflow, which becomes the second result.
	bool SelectOverflow(CallBase call)
	{
		const uint16[4] cInc = .(X86.INC8r, X86.INC16r, X86.INC32r, X86.INC64r);
		const uint16[4] cDec = .(X86.DEC8r, X86.DEC16r, X86.DEC32r, X86.DEC64r);
		const uint16[4] cMul = .(X86.MUL8r, X86.MUL16r, X86.MUL32r, X86.MUL64r);
		const uint16[4] cIMul = .(X86.IMUL8r, X86.IMUL16rr, X86.IMUL32rr, X86.IMUL64rr);
		const uint16[4] cAccumulator = .(X86.AL, X86.AX, X86.EAX, X86.RAX);
		if (!IsTypeLegal(call.mType.mContained[0], let type))
			return false;
		let width = WidthIndex(type);
		if (width < 0)
			return false;
		var left = (Value)call.GetOperand(0), right = (Value)call.GetOperand(1);
		int32 opcode;
		int code = X86.COND_O;
		bool isCommutative = true;
		switch (call.IntrinsicID)
		{
		case .SaddWithOverflow: opcode = ISD.ADD;
		case .UaddWithOverflow:
			opcode = ISD.ADD;
			code = X86.COND_B;
		case .SsubWithOverflow:
			opcode = ISD.SUB;
			isCommutative = false;
		case .UsubWithOverflow:
			opcode = ISD.SUB;
			code = X86.COND_B;
			isCommutative = false;
		case .SmulWithOverflow: opcode = X86ISD.SMUL;
		default: opcode = X86ISD.UMUL;
		}
		if ((left is ConstantInt) && !(right is ConstantInt) && isCommutative)
			Swap!(left, right);
		let op0 = GetRegForValue(left);
		if (!op0.IsValid)
			return false;
		let regClass = mTLI.GetRegClassFor(type);
		Register result = default, op1 = default;
		if (let constant = right as ConstantInt)
		{
			if (constant.mValue.IsOne && ((opcode == ISD.ADD) || (opcode == ISD.SUB)) && (code == X86.COND_O))
			{
				result = CreateResultReg(regClass);
				Build((opcode == ISD.SUB) ? cDec[width] : cInc[width]).Def(result).Use(op0);
			}
			else
				result = FastEmitRI(type, type, opcode, op0, constant.ZExtValue);
		}
		if (!result.IsValid)
		{
			op1 = GetRegForValue(right);
			if (!op1.IsValid)
				return false;
			result = FastEmitRR(type, type, opcode, op0, op1);
		}
		// The tables do not have all multiplications. Some have the first operand in a fixed register.
		if (!result.IsValid && ((opcode == X86ISD.UMUL) || (opcode == X86ISD.SMUL)))
		{
			if ((opcode == X86ISD.UMUL) || (width == 0))
			{
				Build(TargetOpcode.COPY).Def(Register(cAccumulator[width])).Use(op0);
				result = FastEmitInst((opcode == X86ISD.UMUL) ? cMul[width] : cIMul[0], regClass, scope Register[](op1));
			}
			else
				result = FastEmitInst(cIMul[width], regClass, scope Register[](op0, op1));
		}
		if (!result.IsValid)
			return false;
		let overflow = CreateResultReg(GetClass(X86RegClass.GR8));
		Runtime.Assert(overflow.mID == result.mID + 1, "the registers of the two results have to follow each other");
		Build(SetCCOpcode).Def(overflow).Imm(code);
		UpdateValueMap(call, result, 2);
		return true;
	}

	bool SelectTruncatingConversion(CallBase call, bool isDouble)
	{
		if (!IsTypeLegal(call.mType, let type))
			return false;
		let is64 = type == MVT.i64;
		int opcode;
		if (isDouble)
			opcode = mSubtarget.HasAVX512 ? (is64 ? X86.VCVTTSD2SI64Zrr : X86.VCVTTSD2SIZrr) :
				(mSubtarget.HasAVX ? (is64 ? X86.VCVTTSD2SI64rr : X86.VCVTTSD2SIrr) : (is64 ? X86.CVTTSD2SI64rr : X86.CVTTSD2SIrr));
		else
			opcode = mSubtarget.HasAVX512 ? (is64 ? X86.VCVTTSS2SI64Zrr : X86.VCVTTSS2SIZrr) :
				(mSubtarget.HasAVX ? (is64 ? X86.VCVTTSS2SI64rr : X86.VCVTTSS2SIrr) : (is64 ? X86.CVTTSS2SI64rr : X86.CVTTSS2SIrr));
		// Only the first element of the vector counts.
		var value = (Value)call.GetOperand(0);
		while ((value is Instruction) && (((Instruction)value).mOpcode == .InsertElement))
		{
			let insert = (Instruction)value;
			let index = insert.GetOperand(2) as ConstantInt;
			if (index == null)
				break;
			if (index.ZExtValue == 0)
			{
				value = insert.GetOperand(1);
				break;
			}
			value = insert.GetOperand(0);
		}
		let source = GetRegForValue(value);
		if (!source.IsValid)
			return false;
		let result = CreateResultReg(mTLI.GetRegClassFor(type));
		Build(opcode).Def(result).Use(source);
		UpdateValueMap(call, result);
		return true;
	}

	bool SelectCRC32(CallBase call, int opcode, int extendedOpcode)
	{
		if (!mSubtarget.HasCRC32)
			return false;
		if (!IsTypeLegal(call.mType, let type))
			return false;
		let left = GetRegForValue(call.GetOperand(0));
		let right = GetRegForValue(call.GetOperand(1));
		if (!left.IsValid || !right.IsValid)
			return false;
		UpdateValueMap(call, FastEmitInst(mSubtarget.HasEGPR ? extendedOpcode : opcode, GetClass((type == MVT.i64) ? X86RegClass.GR64 : X86RegClass.GR32),
			scope Register[](left, right)));
		return true;
	}
}
