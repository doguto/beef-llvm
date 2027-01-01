// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLoweringCall.cpp (formal arguments and return values)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Conventions that keep all registers but those with results.
	static bool ShouldDisableRetRegFromCSR(uint32 convention) =>
		(convention == CallingConv.cX86RegCall) || (convention == CallingConv.cPreserveMost) || (convention == CallingConv.cPreserveAll);
	static bool ShouldDisableArgRegFromCSR(uint32 convention) => convention == CallingConv.cX86RegCall;

	static bool CanGuaranteeTCO(uint32 convention)
	{
		switch (convention)
		{
		case CallingConv.cFast, CallingConv.cGHC, CallingConv.cX86RegCall, CallingConv.cHiPE, CallingConv.cTail, CallingConv.cSwiftTail: return true;
		default: return false;
		}
	}

	static bool MayTailCallThisCC(uint32 convention)
	{
		switch (convention)
		{
		case CallingConv.cC, CallingConv.cWin64, CallingConv.cX86_64SysV, CallingConv.cPreserveNone, CallingConv.cX86ThisCall, CallingConv.cX86StdCall,
			CallingConv.cX86VectorCall, CallingConv.cX86FastCall, CallingConv.cSwift:
			return true;
		default:
			return CanGuaranteeTCO(convention);
		}
	}

	static bool ShouldGuaranteeTCO(uint32 convention, bool isGuaranteed) =>
		(isGuaranteed && CanGuaranteeTCO(convention)) || (convention == CallingConv.cTail) || (convention == CallingConv.cSwiftTail);

	/// Whether a function takes its arguments off the stack when it returns.
	public static bool IsCalleePop(uint32 convention, bool is64Bit, bool isVarArg, bool isGuaranteed)
	{
		if (!isVarArg && ShouldGuaranteeTCO(convention, isGuaranteed))
			return true;
		switch (convention)
		{
		case CallingConv.cX86StdCall, CallingConv.cX86FastCall, CallingConv.cX86ThisCall, CallingConv.cX86VectorCall: return !is64Bit;
		default: return false;
		}
	}

	/// Whether the callee takes the address of the result off the stack: the ABI of 32-bit ELF.
	bool HasCalleePopSRet(ArgFlags first)
	{
		if (mSubtarget.Is64Bit || !first.mIsSRet || first.mIsInReg)
			return false;
		return !Triple(mSubtarget.mTriple).IsMSVCRT && !mSubtarget.IsTargetMCU;
	}

	int GetAlignedArgumentStackSize(int size) =>
		(.)MathExtras.AlignTo((uint64)(size + SlotSize), mSubtarget.StackAlignment) - SlotSize;

	static X86MachineFunctionInfo Info(MachineFunction func) => (X86MachineFunctionInfo)func.mInfo;
	SDValue CopyByValArgument(SDValue source, SDValue dest, SDValue chain, ArgFlags flags, SelectionDAG dag, SDLoc loc) =>
		dag.GetMemcpy(chain, loc, dest, source, dag.GetIntPtrConstant(flags.mByValSize, loc), flags.NonZeroByValAlign, false, true, null, null, .(), .());

	// Return values

	public override bool CanLowerReturn(uint32 convention, MachineFunction func, bool isVarArg, List<OutputArg> outs, IRType returnType)
	{
		let locs = scope List<CCValAssign>();
		return scope CCState(convention, isVarArg, func, this, locs).CheckReturn(outs, => X86CallingConv.RetCC_X86);
	}

	/// A vector of i1 in a general register.
	static SDValue LowerMasksToReg(SDValue value, EVT type, SDLoc loc, SelectionDAG dag)
	{
		let from = value.Type;
		if (from == MVT.v1i1)
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, value, dag.GetIntPtrConstant(0, loc));
		if (((from == MVT.v8i1) && ((type == MVT.i8) || (type == MVT.i32))) || ((from == MVT.v16i1) && ((type == MVT.i16) || (type == MVT.i32))))
		{
			let copied = dag.GetBitcast((from == MVT.v8i1) ? MVT.i8 : MVT.i16, value);
			return (type == MVT.i32) ? dag.GetNode(ISD.ANY_EXTEND, loc, type, copied) : copied;
		}
		if (((from == MVT.v32i1) && (type == MVT.i32)) || ((from == MVT.v64i1) && (type == MVT.i64)))
			return dag.GetBitcast(type, value);
		return dag.GetNode(ISD.ANY_EXTEND, loc, type, value);
	}

	/// The reverse of LowerMasksToReg.
	static SDValue LowerRegToMasks(SDValue value, EVT type, SDLoc loc, SelectionDAG dag)
	{
		if (type == MVT.v1i1)
			return dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, value);
		if (type == MVT.v64i1)
			return dag.GetBitcast(type, value);
		return dag.GetBitcast(type, dag.GetNode(ISD.TRUNCATE, loc, MVT.Integer(type.Count), value));
	}

	/// Passes v64i1 in two registers of 32-bit code.
	static void PassV64i1InRegs(SDLoc loc, SelectionDAG dag, SDValue value, List<(Register register, SDValue value)> registers, CCValAssign first, CCValAssign second)
	{
		let (low, high) = dag.SplitScalar(dag.GetBitcast(MVT.i64, value), loc, MVT.i32, MVT.i32);
		registers.Add((first.Register, low));
		registers.Add((second.Register, high));
	}

	static SDValue GetV64i1Argument(CCValAssign first, CCValAssign second, SDValue root, SelectionDAG dag, SDLoc loc, SDValue* glue)
	{
		SDValue low, high;
		if (glue == null)
		{
			let func = dag.mMF;
			let regClass = func.mRegisterInfo.GetRegClass(X86RegClass.GR32);
			low = dag.GetCopyFromReg(root, loc, func.mRegInfo.GetOrAddLiveIn(first.Register, regClass), MVT.i32);
			high = dag.GetCopyFromReg(root, loc, func.mRegInfo.GetOrAddLiveIn(second.Register, regClass), MVT.i32);
		}
		else
		{
			low = dag.GetCopyFromReg(root, loc, first.Register, MVT.i32, *glue);
			*glue = low.GetValue(2);
			high = dag.GetCopyFromReg(root, loc, second.Register, MVT.i32, *glue);
			*glue = high.GetValue(2);
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v64i1, dag.GetBitcast(MVT.v32i1, low), dag.GetBitcast(MVT.v32i1, high));
	}

	/// Vector registers need SSE.
	void CheckReturnRegister(MCRegister register, EVT type)
	{
		if ((register < X86.XMM0) || (register > X86.XMM31))
			return;
		if (!mSubtarget.HasSSE1)
			CodeGenError.Fatal("SSE register return with SSE disabled");
		if (!mSubtarget.HasSSE2 && (type == MVT.f64))
			CodeGenError.Fatal("SSE2 register return with SSE2 disabled");
	}

	static bool IsX87Register(MCRegister register) => (register == X86.FP0) || (register == X86.FP1);

	public override SDValue LowerReturn(SDValue givenChain, uint32 convention, bool isVarArg, List<OutputArg> outs, List<SDValue> outValues, SDLoc loc, SelectionDAG dag)
	{
		var chain = givenChain;
		let func = dag.mMF;
		let info = Info(func);
		let keepsCallersRegisters = ShouldDisableRetRegFromCSR(convention) || func.mSource.HasFnAttribute("no_caller_saved_registers");
		if ((convention == CallingConv.cX86Intr) && !outs.IsEmpty)
			CodeGenError.Fatal("X86 interrupts may not return any value");

		let locs = scope List<CCValAssign>();
		scope CCState(convention, isVarArg, func, this, locs).AnalyzeReturn(outs, => X86CallingConv.RetCC_X86);
		let values = scope List<(Register register, SDValue value)>();
		int index = 0;
		for (int i = 0; i < locs.Count; i++)
		{
			let place = locs[i];
			Runtime.Assert(place.IsReg, "can only return in registers");
			if (keepsCallersRegisters)
				func.mRegInfo.DisableCalleeSavedReg(place.Register);
			var value = outValues[index++];
			let type = value.Type;
			switch (place.mInfo)
			{
			case .SExt: value = dag.GetNode(ISD.SIGN_EXTEND, loc, place.mLocVT, value);
			case .ZExt: value = dag.GetNode(ISD.ZERO_EXTEND, loc, place.mLocVT, value);
			case .AExt:
				value = (type.IsVector && (type.Scalar == MVT.i1)) ? LowerMasksToReg(value, place.mLocVT, loc, dag) :
					dag.GetNode(ISD.ANY_EXTEND, loc, place.mLocVT, value);
			case .BCvt: value = dag.GetBitcast(place.mLocVT, value);
			default:
			}
			CheckReturnRegister(place.Register, type);

			// The x87 stack gets its values at the return itself, in f80.
			if (IsX87Register(place.Register))
			{
				if (IsScalarFPTypeInSSEReg(place.mValVT))
					value = dag.GetNode(ISD.FP_EXTEND, loc, MVT.f80, value);
				values.Add((place.Register, value));
				continue;
			}
			// 64-bit code returns MMX vectors in vector registers.
			if (mSubtarget.Is64Bit && (type == MVT.x86mmx) && ((place.Register == X86.XMM0) || (place.Register == X86.XMM1)))
			{
				value = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, dag.GetBitcast(MVT.i64, value));
				if (!mSubtarget.HasSSE2)
					value = dag.GetBitcast(MVT.v4f32, value);
			}
			if (place.mIsCustom)
			{
				PassV64i1InRegs(loc, dag, value, values, place, locs[++i]);
				if (keepsCallersRegisters)
					func.mRegInfo.DisableCalleeSavedReg(locs[i].Register);
			}
			else
				values.Add((place.Register, value));
		}

		SDValue glue = default;
		let operands = scope List<SDValue>();
		operands.Add(chain);
		operands.Add(dag.GetTargetConstant((uint32)info.mBytesToPopOnReturn, loc, MVT.i32));
		for (let value in values)
		{
			if (IsX87Register((.)value.register.mID))
			{
				operands.Add(value.value);
				continue;
			}
			chain = dag.GetCopyToReg(chain, loc, value.register, value.value, glue);
			glue = chain.GetValue(1);
			operands.Add(dag.GetRegister(value.register, value.value.Type));
		}

		// The ABIs return the address of the result in RAX. LowerFormalArguments kept it in a virtual register for us.
		if (info.mSRetReturnReg.IsValid)
		{
			// The chain from before the copies: this copy must not come between glued nodes.
			let pointerVT = EVT(GetPointerTy(dag.mDataLayout));
			let value = dag.GetCopyFromReg(operands[0], loc, info.mSRetReturnReg, pointerVT);
			let register = (mSubtarget.Is64Bit && !mSubtarget.IsTarget64BitILP32) ? X86.RAX : X86.EAX;
			chain = dag.GetCopyToReg(chain, loc, register, value, glue);
			glue = chain.GetValue(1);
			operands.Add(dag.GetRegister(register, pointerVT));
			if (keepsCallersRegisters && (convention != CallingConv.cPreserveAll) && (convention != CallingConv.cPreserveMost))
				func.mRegInfo.DisableCalleeSavedReg(register);
		}
		for (let register in ((X86RegisterInfo)func.mRegisterInfo).GetCalleeSavedRegsViaCopy(func))
			operands.Add(dag.GetRegister(register, .i64));

		operands[0] = chain;
		if (glue.IsValid)
			operands.Add(glue);
		return dag.GetNode((convention == CallingConv.cX86Intr) ? X86ISD.IRET : X86ISD.RET_GLUE, loc, MVT.Other, (Span<SDValue>)operands);
	}

	public override bool IsUsedByReturnOnly(SDNode node, ref SDValue chain)
	{
		if ((node.NumValues != 1) || !node.HasNUsesOfValue(1, 0))
			return false;
		var copyChain = chain;
		let copy = node.FirstUser;
		if (copy.mOpcode == ISD.CopyToReg)
		{
			// Glue would mean that another register comes before it.
			if (copy[copy.NumOperands - 1].Type == MVT.Glue)
				return false;
			copyChain = copy[0];
		}
		else if (copy.mOpcode != ISD.FP_EXTEND)
			return false;

		bool hasReturn = false;
		for (let user in copy.Users)
		{
			// More than chain, pop count, register and glue: more than one value is returned.
			if ((user.mOpcode != X86ISD.RET_GLUE) || (user.NumOperands > 4) || ((user.NumOperands == 4) && (user[3].Type != MVT.Glue)))
				return false;
			hasReturn = true;
		}
		if (hasReturn)
			chain = copyChain;
		return hasReturn;
	}

	/// Whether the value sits in a wider integer register as a mask.
	static bool IsMaskInInteger(CCValAssign place) => place.mValVT.IsVector && (place.mValVT.Scalar == .i1) &&
		((place.mLocVT == .i64) || (place.mLocVT == .i32) || (place.mLocVT == .i16) || (place.mLocVT == .i8));

	/// Copies the results of a call out of registers. Takes the registers out of mask, if there is one.
	SDValue LowerCallResult(SDValue givenChain, SDValue givenGlue, uint32 convention, bool isVarArg, List<InputArg> ins, SDLoc loc, SelectionDAG dag, List<SDValue> inValues,
		uint8* mask)
	{
		var chain = givenChain;
		var glue = givenGlue;
		let locs = scope List<CCValAssign>();
		scope CCState(convention, isVarArg, dag.mMF, this, locs).AnalyzeCallResult(ins, => X86CallingConv.RetCC_X86);
		for (int i = 0; i < locs.Count; i++)
		{
			let place = locs[i];
			EVT copyVT = place.mLocVT;
			if (mask != null)
				RemoveFromMask(mask, place.Register, dag.mMF);
			CheckReturnRegister(place.Register, copyVT);

			// Values for SSE registers have to go through memory. Popping f80 and rounding makes that happen.
			let isX87 = IsX87Register(place.Register);
			bool needsRound = false;
			if (isX87 && IsScalarFPTypeInSSEReg(place.mValVT))
			{
				if (!mSubtarget.HasX87)
					CodeGenError.Fatal("X87 register return with X87 disabled");
				copyVT = MVT.f80;
				needsRound = copyVT != place.mLocVT;
			}

			SDValue value;
			if (place.mIsCustom)
				value = GetV64i1Argument(place, locs[++i], chain, dag, loc, &glue);
			else
			{
				if (isX87)
				{
					SDValue[3] operands = .(chain, dag.GetRegister(place.Register, copyVT), glue);
					value = dag.GetNode(X86ISD.POP_FROM_X87_REG, loc, dag.GetVTList(copyVT, MVT.Other, MVT.Glue), Span<SDValue>(&operands, glue.IsValid ? 3 : 2));
				}
				else
					value = dag.GetCopyFromReg(chain, loc, place.Register, copyVT, glue);
				chain = value.GetValue(1);
				glue = value.GetValue(2);
			}
			if (needsRound)
				value = dag.GetNode(ISD.FP_ROUND, loc, place.mValVT, value, dag.GetIntPtrConstant(1, loc, true));
			if (place.IsExtended)
				value = IsMaskInInteger(place) ? LowerRegToMasks(value, place.mValVT, loc, dag) : dag.GetNode(ISD.TRUNCATE, loc, place.mValVT, value);
			if (place.mInfo == .BCvt)
				value = dag.GetBitcast(place.mValVT, value);
			inValues.Add(value);
		}
		return chain;
	}

	static void RemoveFromMask(uint8* mask, MCRegister register, MachineFunction func)
	{
		mask[register >> 3] &= (.)~(1 << (register & 7));
		for (let part in func.mRegisterInfo.GetSubRegs(register))
			mask[part.mRegister >> 3] &= (.)~(1 << (part.mRegister & 7));
	}

	// Formal arguments

	/// Loads an argument from the stack, or returns the address of a byval argument.
	SDValue LowerMemArgument(SDValue chain, uint32 convention, InputArg arg, SDLoc loc, SelectionDAG dag, CCValAssign place)
	{
		let func = dag.mMF;
		let frame = func.mFrame;
		// Tail calls write to the area of the arguments.
		let isImmutable = !ShouldGuaranteeTCO(convention, mTM.mOptions.mGuaranteedTailCallOpt) && !arg.mFlags.mIsByVal;
		let pointerVT = EVT(GetPointerTy(dag.mDataLayout));
		let isMaskExtended = place.IsExtended && (place.mValVT.Scalar == .i1) && (place.mValVT.Bits != place.mLocVT.Bits);
		let type = ((place.mInfo == .Indirect) || isMaskExtended) ? place.mLocVT : place.mValVT;

		if (arg.mFlags.mIsByVal)
		{
			// Its alignment may matter to the caller, so it may have an alias.
			let size = Math.Max((int64)arg.mFlags.mByValSize, 1);
			return dag.GetFrameIndex(frame.CreateFixedObject(size, place.Offset, isImmutable, true), pointerVT);
		}

		let isScalarized = arg.mArgVT.IsVector && !place.mLocVT.IsVector;
		if (arg.mFlags.mIsCopyElisionCandidate && (place.mInfo != .Indirect) && !isMaskExtended && !isScalarized)
		{
			if (arg.mPartOffset == 0)
			{
				// The first part makes the object for the whole argument, mutable as it may become an alloca.
				let index = frame.CreateFixedObject(arg.mArgVT.StoreSize, place.Offset, false);
				return dag.GetLoad(type, loc, chain, dag.GetFrameIndex(index, pointerVT), MachinePointerInfo.FixedStack(func, index));
			}
			// The others find it.
			let begin = place.Offset, end = begin + type.Bits / 8;
			for (int index = frame.IndexBegin; index < 0; index++)
			{
				let object = ref frame[index];
				if ((object.mOffset > begin) || (end > object.mOffset + object.mSize))
					continue;
				let address = dag.GetNode(ISD.ADD, loc, pointerVT, dag.GetFrameIndex(index, pointerVT), dag.GetIntPtrConstant((.)arg.mPartOffset, loc));
				return dag.GetLoad(type, loc, chain, address, MachinePointerInfo.FixedStack(func, index, arg.mPartOffset));
			}
		}

		let index = frame.CreateFixedObject(type.Bits / 8, place.Offset, isImmutable);
		if (place.mInfo == .ZExt)
			frame[index].mIsZExt = true;
		else if (place.mInfo == .SExt)
			frame[index].mIsSExt = true;
		let align = (mSubtarget.IsTargetWindowsMSVC && !mSubtarget.Is64Bit && (type != .f80)) ? 4UL : 0;
		let value = dag.GetLoad(type, loc, chain, dag.GetFrameIndex(index, pointerVT), MachinePointerInfo.FixedStack(func, index), align);
		if (!isMaskExtended)
			return value;
		return dag.GetNode(place.mValVT.IsVector ? ISD.SCALAR_TO_VECTOR : ISD.TRUNCATE, loc, place.mValVT, value);
	}

	/// The registers with arguments of a function with variable arguments.
	static MCRegister[6] sArgumentGPRs = .(X86.RDI, X86.RSI, X86.RDX, X86.RCX, X86.R8, X86.R9);
	static MCRegister[4] sWin64ArgumentGPRs = .(X86.RCX, X86.RDX, X86.R8, X86.R9);
	static MCRegister[8] sArgumentXMMs = .(X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.XMM4, X86.XMM5, X86.XMM6, X86.XMM7);
	Span<MCRegister> GetArgumentGPRs(uint32 convention) => mSubtarget.IsCallingConvWin64(convention) ? .(&sWin64ArgumentGPRs, 4) : .(&sArgumentGPRs, 6);
	Span<MCRegister> GetArgumentXMMs(uint32 convention) =>
		// Win64 passes them in general registers too.
		(mSubtarget.IsCallingConvWin64(convention) || mSubtarget.UseSoftFloat || !mSubtarget.HasSSE1) ? .() : .(&sArgumentXMMs, 8);

	/// Not a valid index, to find uses of what was not set.
	const int32 cUnsetFrameIndex = 0xAAAAAAA;

	/// Makes the register save area for va_start and stores the registers there.
	void CreateVarArgArea(ref SDValue chain, int stackSize, uint32 convention, CCState state, SDLoc loc, SelectionDAG dag)
	{
		let func = dag.mMF;
		let frame = func.mFrame;
		let info = Info(func);
		if (mSubtarget.Is64Bit || ((convention != CallingConv.cX86FastCall) && (convention != CallingConv.cX86ThisCall)))
			info.mVarArgsFrameIndex = (.)frame.CreateFixedObject(1, stackSize, true);
		if (!mSubtarget.Is64Bit)
			return;

		let gprs = GetArgumentGPRs(convention), xmms = GetArgumentXMMs(convention);
		let numGPRs = state.GetFirstUnallocated(gprs), numXMMs = state.GetFirstUnallocated(xmms);
		if (mSubtarget.IsCallingConvWin64(convention))
		{
			// The caller left room for the registers.
			info.mRegSaveFrameIndex = (.)frame.CreateFixedObject(1, numGPRs * 8, false);
			if (numGPRs < 4)
				info.mVarArgsFrameIndex = info.mRegSaveFrameIndex;
		}
		else
		{
			info.mVarArgsGPOffset = (.)numGPRs * 8;
			info.mVarArgsFPOffset = (.)(gprs.Length * 8 + numXMMs * 16);
			info.mRegSaveFrameIndex = (.)frame.CreateObject(gprs.Length * 8 + xmms.Length * 16, 16);
		}

		let liveGPRs = scope List<SDValue>(), liveXMMs = scope List<SDValue>();
		SDValue count = default;
		let info64 = func.mRegisterInfo.GetRegClass(X86RegClass.GR64);
		for (let register in gprs.Slice(numGPRs))
			liveGPRs.Add(dag.GetCopyFromReg(chain, loc, func.mRegInfo.GetOrAddLiveIn(register, info64), MVT.i64));
		if (numXMMs < xmms.Length)
		{
			// AL says how many vector registers have arguments.
			let al = func.mRegInfo.GetOrAddLiveIn(X86.AL, func.mRegisterInfo.GetRegClass(X86RegClass.GR8));
			count = dag.GetCopyFromReg(chain, loc, al, MVT.i8);
			for (let register in xmms.Slice(numXMMs))
			{
				func.mRegInfo.AddLiveIn(register);
				liveXMMs.Add(dag.GetRegister(register, MVT.v4f32));
			}
		}

		let stores = scope List<SDValue>();
		let pointerVT = EVT(GetPointerTy(dag.mDataLayout));
		let area = dag.GetFrameIndex(info.mRegSaveFrameIndex, pointerVT);
		int offset = info.mVarArgsGPOffset;
		for (let value in liveGPRs)
		{
			let address = dag.GetNode(ISD.ADD, loc, pointerVT, area, dag.GetIntPtrConstant((.)offset, loc));
			stores.Add(dag.GetStore(value.GetValue(1), loc, value, address, MachinePointerInfo.FixedStack(func, info.mRegSaveFrameIndex, offset)));
			offset += 8;
		}
		if (!liveXMMs.IsEmpty)
		{
			let operands = scope List<SDValue>();
			operands.Add(chain);
			operands.Add(count);
			operands.Add(area);
			operands.Add(dag.GetTargetConstant(info.mVarArgsFPOffset, loc, MVT.i32));
			operands.AddRange(liveXMMs);
			let mmo = func.CreateMemOperand(MachinePointerInfo.FixedStack(func, info.mRegSaveFrameIndex, offset), .Store, LLT.Scalar(128 * 8), 16);
			stores.Add(dag.GetMemIntrinsicNode(X86ISD.VASTART_SAVE_XMM_REGS, loc, dag.GetVTList(MVT.Other), (Span<SDValue>)operands, MVT.i8, mmo));
		}
		if (!stores.IsEmpty)
			chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)stores);
	}

	/// Keeps all registers that may have arguments for a musttail call that passes them on.
	void ForwardMustTailParameters(ref SDValue chain, uint32 convention, CCState state, SDLoc loc, SelectionDAG dag)
	{
		let func = dag.mMF;
		let is64Bit = mSubtarget.Is64Bit;
		MVT[2] types = .(is64Bit ? .i64 : .i32, .Other);
		if (mSubtarget.UseAVX512Regs && (is64Bit || (convention == CallingConv.cX86VectorCall) || (convention == CallingConv.cIntelOCLBI)))
			types[1] = .v16f32;
		else if (mSubtarget.HasAVX)
			types[1] = .v8f32;
		else if (mSubtarget.HasSSE2)
			types[1] = .v4f32;

		let forwards = Info(func).mForwardedMustTailRegs;
		state.AnalyzeMustTailForwardedRegisters(forwards, .(&types, (types[1] == .Other) ? 1 : 2), => X86CallingConv.CC_X86);
		if (is64Bit && !mSubtarget.IsCallingConvWin64(convention) && !state.IsAllocated(X86.AL))
		{
			let al = func.mRegInfo.GetOrAddLiveIn(X86.AL, func.mRegisterInfo.GetRegClass(X86RegClass.GR8));
			forwards.Add(.() { mVirtual = al, mPhysical = X86.AL, mType = .i8 });
		}
		// Live-in registers are only defined in the entry block, so copy them.
		for (var forward in ref forwards)
		{
			let value = dag.GetCopyFromReg(chain, loc, forward.mVirtual, forward.mType);
			forward.mVirtual = func.mRegInfo.CreateVirtual((TargetRegisterClass)GetRegClassFor(forward.mType));
			chain = dag.GetCopyToReg(chain, loc, forward.mVirtual, value);
		}
	}

	uint16 GetArgumentRegClass(EVT type)
	{
		let hasAVX512 = mSubtarget.HasAVX512, hasVLX = mSubtarget.HasVLX;
		switch (type.SimpleOrInvalid)
		{
		case .i8: return X86RegClass.GR8;
		case .i16: return X86RegClass.GR16;
		case .i32: return X86RegClass.GR32;
		case .i64: return X86RegClass.GR64;
		case .f16: return hasAVX512 ? X86RegClass.FR16X : X86RegClass.FR16;
		case .f32: return hasAVX512 ? X86RegClass.FR32X : X86RegClass.FR32;
		case .f64: return hasAVX512 ? X86RegClass.FR64X : X86RegClass.FR64;
		case .f80: return X86RegClass.RFP80;
		case .f128: return X86RegClass.VR128;
		case .x86mmx: return X86RegClass.VR64;
		case .v1i1: return X86RegClass.VK1;
		case .v8i1: return X86RegClass.VK8;
		case .v16i1: return X86RegClass.VK16;
		case .v32i1: return X86RegClass.VK32;
		case .v64i1: return X86RegClass.VK64;
		default:
			if (type.Is512BitVector)
				return X86RegClass.VR512;
			if (type.Is256BitVector)
				return hasVLX ? X86RegClass.VR256X : X86RegClass.VR256;
			if (type.Is128BitVector)
				return hasVLX ? X86RegClass.VR128X : X86RegClass.VR128;
			CodeGenError.Fatal(scope $"unknown argument type: {type}");
		}
	}

	public override SDValue LowerFormalArguments(SDValue givenChain, uint32 convention, bool isVarArg, List<InputArg> ins, SDLoc loc, SelectionDAG dag, List<SDValue> inValues)
	{
		var chain = givenChain;
		let func = dag.mMF;
		let info = Info(func);
		let source = func.mSource;
		if (!source.mLinkage.IsLocal && mSubtarget.IsTargetCygMing && (source.mName == "main"))
			info.mForceFramePointer = true;
		let is64Bit = mSubtarget.Is64Bit;
		let isWin64 = mSubtarget.IsCallingConvWin64(convention);
		if (convention == CallingConv.cX86VectorCall)
			CodeGenError.Fatal("the calling convention x86_vectorcallcc is not supported");

		let locs = scope List<CCValAssign>();
		let state = scope CCState(convention, isVarArg, func, this, locs);
		// The home of the register arguments.
		if (isWin64)
			state.AllocateStack(32, 8);
		state.AnalyzeFormalArguments(ins, => X86CallingConv.CC_X86);

		int index = 0;
		for (int i = 0; i < locs.Count; i++, index++)
		{
			let place = locs[i];
			SDValue value;
			if (place.IsReg)
			{
				EVT type = place.mLocVT;
				if (place.mIsCustom)
					value = GetV64i1Argument(place, locs[++i], chain, dag, loc, null);
				else
				{
					let register = func.mRegInfo.GetOrAddLiveIn(place.Register, func.mRegisterInfo.GetRegClass(GetArgumentRegClass(type)));
					value = dag.GetCopyFromReg(chain, loc, register, type);
				}
				// Say what the caller did, so that extensions of the value can go away.
				if (place.mInfo == .SExt)
					value = dag.GetNode(ISD.AssertSext, loc, type, value, dag.GetValueType(place.mValVT));
				else if (place.mInfo == .ZExt)
					value = dag.GetNode(ISD.AssertZext, loc, type, value, dag.GetValueType(place.mValVT));
				else if (place.mInfo == .BCvt)
					value = dag.GetBitcast(place.mValVT, value);
				if (place.IsExtended)
				{
					// MMX values come in vector registers.
					if (type.IsVector && (place.mValVT.Scalar != .i1))
						value = dag.GetNode(X86ISD.MOVDQ2Q, loc, place.mValVT, value);
					else if (IsMaskInInteger(place))
						value = LowerRegToMasks(value, place.mValVT, loc, dag);
					else
						value = dag.GetNode(ISD.TRUNCATE, loc, place.mValVT, value);
				}
			}
			else
				value = LowerMemArgument(chain, convention, ins[index], loc, dag, place);

			if ((place.mInfo == .Indirect) && !(ins[index].mFlags.mIsByVal && place.IsReg))
				value = dag.GetLoad(place.mValVT, loc, chain, value, MachinePointerInfo());
			inValues.Add(value);
		}

		for (int i < ins.Count)
		{
			let flags = ins[i].mFlags;
			if (flags.mIsSwiftAsync)
			{
				if (IsExtendedSwiftAsyncFrameSupported(mSubtarget, func))
					info.mHasSwiftAsyncContext = true;
				else
				{
					let size = SlotSize;
					let slot = func.mFrame.CreateObject(size, (.)size);
					info.mSwiftAsyncContextFrameIndex = slot;
					let store = dag.GetStore(dag.EntryNode, loc, inValues[i], dag.GetFrameIndex(slot, MVT.Integer(size * 8)), MachinePointerInfo.FixedStack(func, slot));
					chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, store, chain);
				}
			}
			// Swift does not return the address.
			if ((convention == CallingConv.cSwift) || (convention == CallingConv.cSwiftTail))
				continue;
			// The ABIs want the address of the result in RAX at the return.
			if (flags.mIsSRet)
			{
				let pointerVT = GetPointerTy(dag.mDataLayout);
				info.mSRetReturnReg = func.mRegInfo.CreateVirtual((TargetRegisterClass)GetRegClassFor(pointerVT));
				let copy = dag.GetCopyToReg(dag.EntryNode, loc, info.mSRetReturnReg, inValues[i]);
				chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, copy, chain);
				break;
			}
		}

		var stackSize = (int)state.mStackSize;
		let isGuaranteed = mTM.mOptions.mGuaranteedTailCallOpt;
		if (ShouldGuaranteeTCO(convention, isGuaranteed))
			stackSize = GetAlignedArgumentStackSize(stackSize);
		if (isVarArg)
		{
			info.mVarArgsFrameIndex = cUnsetFrameIndex;
			info.mRegSaveFrameIndex = cUnsetFrameIndex;
			if (func.mFrame.mHasVAStart)
				CreateVarArgArea(ref chain, stackSize, convention, state, loc, dag);
			if (func.mFrame.mHasMustTailInVarArgFunc)
				ForwardMustTailParameters(ref chain, convention, state, loc, dag);
		}

		if (IsCalleePop(convention, is64Bit, isVarArg, isGuaranteed))
			info.mBytesToPopOnReturn = (.)stackSize;
		else if ((convention == CallingConv.cX86Intr) && (ins.Count == 2))
			// The error code of an exception.
			info.mBytesToPopOnReturn = is64Bit ? 16 : 4;
		else
			info.mBytesToPopOnReturn = (!CanGuaranteeTCO(convention) && HasCalleePopSRet(ins.IsEmpty ? default(ArgFlags) : ins[0].mFlags)) ? 4 : 0;
		if (!is64Bit)
			info.mRegSaveFrameIndex = cUnsetFrameIndex;
		info.mArgumentStackSize = (.)stackSize;
		if ((func.mWinEHInfo != null) && (EHPersonality.Classify(source.Personality) == .CoreCLR))
			// Every funclet needs a copy of this slot in its (mostly empty) frame, and the offset from the bottom of this and each funclet's frame must be the
			// same, so the size of funclets' (mostly empty) frames is dictated by how far this slot is from the bottom.
			func.mWinEHInfo.mPSPSymFrameIndex = (.)func.mFrame.CreateObject(8, 8);

		if (ShouldDisableArgRegFromCSR(convention) || source.HasFnAttribute("no_caller_saved_registers"))
		{
			for (let liveIn in func.mRegInfo.mLiveIns)
				func.mRegInfo.DisableCalleeSavedReg(liveIn.mPhysical);
		}
		if (convention == CallingConv.cPreserveNone)
		{
			for (let arg in ins)
				CheckPreserveNone(arg.mFlags);
		}
		return chain;
	}

	static void CheckPreserveNone(ArgFlags flags)
	{
		if (flags.mIsSwiftSelf || flags.mIsSwiftAsync || flags.mIsSwiftError)
			CodeGenError.Fatal("Swift attributes can't be used with preserve_none");
	}
}
