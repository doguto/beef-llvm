// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLoweringCall.cpp (calls)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	SDValue LowerMemOpCallTo(SDValue chain, SDValue stack, SDValue value, SDLoc loc, SelectionDAG dag, CCValAssign place, ArgFlags flags, bool isByVal)
	{
		let address = dag.GetNode(ISD.ADD, loc, GetPointerTy(dag.mDataLayout), stack, dag.GetIntPtrConstant((.)place.Offset, loc));
		if (isByVal)
			return CopyByValArgument(value, address, chain, flags, dag, loc);
		let align = (mSubtarget.IsTargetWindowsMSVC && !mSubtarget.Is64Bit && (value.Type != MVT.f80)) ? 4UL : 0;
		return dag.GetStore(chain, loc, value, address, MachinePointerInfo.Stack(dag.mMF, place.Offset), align);
	}

	/// How a tail call gets a byval argument to its place, where arguments of the caller may be.
	enum ByValCopy
	{
		case None, Once, ViaTemporary;
	}

	static ByValCopy GetByValCopy(SelectionDAG dag, SDValue source, SDValue dest)
	{
		// Globals are not in the frame.
		if ((source.mNode is GlobalAddressSDNode) || (source.mNode is ExternalSymbolSDNode))
			return .Once;
		let from = source.mNode as FrameIndexSDNode, to = dest.mNode as FrameIndexSDNode;
		if ((from == null) || (to == null))
			return .ViaTemporary;
		let frame = dag.mMF.mFrame;
		// Locals and registers that the prologue spilled do not overlap with arguments.
		if ((from.mIndex >= 0) || (frame[from.mIndex].mOffset < 0))
			return .Once;
		return (frame[from.mIndex].mOffset == frame[to.mIndex].mOffset) ? .None : .ViaTemporary;
	}

	public override SDValue LowerCall(CallLoweringInfo call, List<SDValue> inValues)
	{
		let dag = call.mDAG;
		let loc = call.mLoc;
		let outs = call.mOuts;
		let outValues = call.mOutValues;
		var chain = call.mChain;
		var callee = call.mCallee;
		let convention = call.mCallConv;
		let isVarArg = call.mIsVarArg;
		let func = dag.mMF;
		let frame = func.mFrame;
		let module = func.mSource.mModule;
		let info = Info(func);
		let is64Bit = mSubtarget.Is64Bit;
		let isWin64 = mSubtarget.IsCallingConvWin64(convention);
		let isGuaranteed = ShouldGuaranteeTCO(convention, mTM.mOptions.mGuaranteedTailCallOpt);
		let isCalleePopSRet = !isGuaranteed && HasCalleePopSRet(outs.IsEmpty ? default(ArgFlags) : outs[0].mFlags);
		let pointerVT = EVT(GetPointerTy(dag.mDataLayout));
		let inst = call.mCall;
		let isInvoke = (inst != null) && (inst.mOpcode == .Invoke);
		let isCallInst = (inst != null) && (inst.mOpcode == .Call);
		let keepsAllRegisters = isCallInst && inst.HasFnAttr("no_caller_saved_registers");
		let isIndirect = isCallInst && inst.IsIndirectCall;
		let isMustTail = isCallInst && inst.IsMustTailCall;

		// The prefix notrack is only possible on a call.
		let isNoTrack = isIndirect && inst.HasFnAttr(.NoCfCheck) && (module.GetModuleFlag("cf-protection-branch") != null);
		if (isNoTrack)
			call.mIsTailCall = false;
		if (convention == CallingConv.cX86Intr)
			CodeGenError.Fatal("X86 interrupts may not be called directly");
		if (convention == CallingConv.cX86VectorCall)
			CodeGenError.Fatal("the calling convention x86_vectorcallcc is not supported");
		if (isIndirect && !isWin64 && (module.GetModuleFlag("import-call-optimization") != null))
			CodeGenError.Fatal("Indirect calls must have a normal calling convention if Import Call Optimization is enabled");

		let locs = scope List<CCValAssign>();
		let state = scope CCState(convention, isVarArg, func, this, locs);
		if (isWin64)
			state.AllocateStack(32, 8);
		state.AnalyzeCallOperands(outs, => X86CallingConv.CC_X86);

		if (mSubtarget.IsPICStyleGOT && !isGuaranteed && !isMustTail)
		{
			// The PLT needs EBX, which a tail call would have to restore before.
			let global = callee.mNode as GlobalAddressSDNode;
			if ((global == null) || (!global.mGlobal.mLinkage.IsLocal && (global.mGlobal.mVisibility == .Default)))
				call.mIsTailCall = false;
		}
		// A sibling call does not move the stack pointer.
		bool isSibcall = false;
		if (call.mIsTailCall)
		{
			isSibcall = IsEligibleForTailCallOptimization(call, state, locs, isCalleePopSRet);
			if (!isMustTail)
			{
				call.mIsTailCall = isSibcall;
				// With guaranteed tail calls the stack moves although the call would not need it.
				isSibcall = isSibcall && !isGuaranteed;
			}
		}
		let isTailCall = call.mIsTailCall;
		if (isMustTail && !isTailCall)
			CodeGenError.Fatal("failed to perform tail call elimination on a call site marked musttail");

		var numBytes = (int)state.AlignedCallFrameSize;
		if (isSibcall)
			// The arguments are already where they belong.
			numBytes = 0;
		else if (isGuaranteed && CanGuaranteeTCO(convention))
			numBytes = GetAlignedArgumentStackSize(numBytes);

		// How far the return address moves.
		int difference = 0;
		if (isTailCall && isGuaranteed && !isSibcall)
		{
			difference = info.mBytesToPopOnReturn - numBytes;
			info.mTailCallReturnAddressDelta = (.)Math.Min(info.mTailCallReturnAddressDelta, difference);
		}

		var numBytesToPush = numBytes;
		SDValue stack = default;
		// Where to copy byval arguments of a tail call from, which are read before anything is written.
		let byValSources = scope List<SDValue>();
		SDValue byValChain = default;
		if (isTailCall)
		{
			byValSources.Resize(outValues.Count);
			let chains = scope List<SDValue>();
			for (let place in locs)
			{
				let flags = outs[place.mIndex].mFlags;
				if (!flags.mIsByVal)
					continue;
				let source = outValues[place.mIndex];
				if (!stack.IsValid)
					stack = dag.GetCopyFromReg(chain, loc, StackRegister, pointerVT);
				let slot = frame.CreateFixedObject(place.mLocVT.Bits / 8, place.Offset + difference, true);
				switch (GetByValCopy(dag, source, dag.GetFrameIndex(slot, pointerVT)))
				{
				case .None:
				case .Once: byValSources[place.mIndex] = source;
				case .ViaTemporary:
					let temporary = dag.GetFrameIndex(frame.CreateObject(flags.mByValSize, flags.NonZeroByValAlign), pointerVT);
					chains.Add(CopyByValArgument(source, temporary, chain, flags, dag, loc));
					byValSources[place.mIndex] = temporary;
				}
			}
			if (!chains.IsEmpty)
				byValChain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)chains);
		}

		if (!outs.IsEmpty && outs[outs.Count - 1].mFlags.mIsInAlloca)
		{
			// The program allocated the stack already.
			numBytesToPush = 0;
			if (!locs[locs.Count - 1].IsMem)
				CodeGenError.Fatal("cannot use inalloca attribute on a register parameter");
			if (locs[locs.Count - 1].Offset != 0)
				CodeGenError.Fatal("any parameter with the inalloca attribute must be the only memory argument");
		}
		else if (call.mIsPreallocated)
		{
			let id = info.GetPreallocatedID(inst);
			let offsets = info.mPreallocatedArgOffsets[id];
			offsets.Clear();
			for (int i < outValues.Count)
			{
				if (inst.ParamHasAttr(i, .Preallocated))
					offsets.Add(locs[i].Offset);
			}
			info.mPreallocatedStackSizes[id] = numBytes;
			numBytesToPush = 0;
		}

		if (!isSibcall && !isMustTail)
			chain = dag.GetCallSeqStart(chain, (.)numBytesToPush, (.)(numBytes - numBytesToPush), loc);
		SDValue returnAddress = default;
		if (isTailCall && (difference != 0))
		{
			returnAddress = dag.GetLoad(pointerVT, loc, chain, GetReturnAddressFrameIndex(dag), MachinePointerInfo());
			chain = returnAddress.GetValue(1);
		}

		let callSite = (mTM.mOptions.mEmitCallSiteInfo || mTM.mOptions.mEmitCallGraphSection) ? dag.CreateCallSiteInfo() : null;
		if (mTM.mOptions.mEmitCallGraphSection && (call.mCall != null) && call.mCall.IsIndirectCall)
			callSite.SetCalleeTypes(call.mCall);
		let registers = scope List<(Register register, SDValue value)>();
		let stores = scope List<SDValue>();
		int index = -1;
		for (int i = 0; i < locs.Count; i++)
		{
			let flags = outs[++index].mFlags;
			if (flags.mIsInAlloca || flags.mIsPreallocated)
				continue;
			let place = locs[i];
			EVT type = place.mLocVT;
			var value = outValues[index];
			var isByVal = flags.mIsByVal;
			switch (place.mInfo)
			{
			case .Full:
			case .SExt: value = dag.GetNode(ISD.SIGN_EXTEND, loc, type, value);
			case .ZExt: value = dag.GetNode(ISD.ZERO_EXTEND, loc, type, value);
			case .AExt:
				if (value.Type.IsVector && (value.Type.Scalar == MVT.i1))
					value = LowerMasksToReg(value, type, loc, dag);
				else if (type.Is128BitVector)
				{
					// MMX values are passed in vector registers.
					value = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, dag.GetBitcast(MVT.i64, value));
					int32[2] low = .(2, 1);
					value = dag.GetVectorShuffle(MVT.v2i64, loc, dag.GetUndef(MVT.v2i64), value, .(&low, 2));
				}
				else
					value = dag.GetNode(ISD.ANY_EXTEND, loc, type, value);
			case .BCvt: value = dag.GetBitcast(type, value);
			case .Indirect:
				if (isByVal)
				{
					// Win64 passes the address of a copy.
					let slot = dag.GetFrameIndex(frame.CreateObject(flags.mByValSize, Math.Max(16, flags.NonZeroByValAlign)), pointerVT);
					chain = CopyByValArgument(value, slot, chain, flags, dag, loc);
					value = slot;
					isByVal = false;
				}
				else
				{
					let slot = dag.CreateStackTemporary(place.mValVT);
					chain = dag.GetStore(chain, loc, value, slot, MachinePointerInfo.FixedStack(func, ((FrameIndexSDNode)slot.mNode).mIndex));
					value = slot;
				}
			default: CodeGenError.Fatal(scope $"unknown kind of argument: {place.mInfo}");
			}

			if (place.mIsCustom)
				PassV64i1InRegs(loc, dag, value, registers, place, locs[++i]);
			else if (place.IsReg)
			{
				registers.Add((place.Register, value));
				if (mTM.mOptions.mEmitCallSiteInfo)
					callSite.mArgRegs.Add((place.Register, i));
				if (isVarArg && isWin64)
				{
					// Variable arguments are in both kinds of registers.
					let number = (int)place.Register - X86.XMM0;
					if ((number >= 0) && (number < 4))
						registers.Add((sWin64ArgumentGPRs[number], value));
				}
			}
			else if (!isSibcall && (!isTailCall || (isByVal && !isMustTail)))
			{
				if (!stack.IsValid)
					stack = dag.GetCopyFromReg(chain, loc, StackRegister, pointerVT);
				stores.Add(LowerMemOpCallTo(chain, stack, value, loc, dag, place, flags, isByVal));
			}
		}
		if (!stores.IsEmpty)
			chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)stores);

		if (mSubtarget.IsPICStyleGOT)
		{
			if (!isTailCall)
			{
				// The PLT wants the address of the GOT in EBX.
				if (convention != CallingConv.cX86RegCall)
					registers.Add((X86.EBX, dag.GetNode(X86ISD.GlobalBaseReg, .(), pointerVT)));
			}
			else
			{
				// A tail call through the GOT instead.
				let global = callee.mNode as GlobalAddressSDNode;
				if ((global != null) && !global.mGlobal.mLinkage.IsLocal && (global.mGlobal.mVisibility == .Default))
					callee = LowerGlobalAddress(callee, dag);
				else if (callee.mNode is ExternalSymbolSDNode)
					callee = LowerExternalSymbol(callee, dag);
			}
		}

		if (is64Bit && isVarArg && !isWin64 && !isMustTail && (mSubtarget.HasSSE1 || (module.GetModuleFlag("SkipRaxSetup") == null)))
		{
			// An upper bound of the number of vector registers with arguments.
			let count = state.GetFirstUnallocated(.(&sArgumentXMMs, 8));
			registers.Add((X86.AL, dag.GetConstant((.)count, loc, MVT.i8)));
		}
		if (isVarArg && isMustTail)
		{
			for (let forward in info.mForwardedMustTailRegs)
				registers.Add((forward.mPhysical, dag.GetCopyFromReg(chain, loc, forward.mVirtual, forward.mType)));
		}

		if (isTailCall && !isSibcall)
		{
			// Everything that is read from the area of the arguments has to be read before.
			chain = dag.GetStackArgumentTokenFactor(chain);
			if (byValChain.IsValid)
				chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, chain, byValChain);
			stores.Clear();
			index = -1;
			for (int i = 0; i < locs.Count; i++)
			{
				let place = locs[i];
				index++;
				if (place.IsReg)
				{
					if (place.mIsCustom)
						i++;
					continue;
				}
				let flags = outs[index].mFlags;
				if (flags.mIsInAlloca || flags.mIsPreallocated)
					continue;
				let slot = frame.CreateFixedObject((place.mLocVT.Bits + 7) / 8, place.Offset + difference, true);
				let address = dag.GetFrameIndex(slot, pointerVT);
				if (!flags.mIsByVal)
					stores.Add(dag.GetStore(chain, loc, outValues[index], address, MachinePointerInfo.FixedStack(func, slot)));
				else if (byValSources[index].IsValid)
					stores.Add(CopyByValArgument(byValSources[index], address, chain, flags, dag, loc));
			}
			if (!stores.IsEmpty)
				chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)stores);
			if (difference != 0)
			{
				let slot = frame.CreateFixedObject(SlotSize, difference - SlotSize, false);
				chain = dag.GetStore(chain, loc, returnAddress, dag.GetFrameIndex(slot, pointerVT), MachinePointerInfo.FixedStack(func, slot));
			}
		}

		SDValue glue = default;
		for (let value in registers)
		{
			chain = dag.GetCopyToReg(chain, loc, value.register, value.value, glue);
			glue = chain.GetValue(1);
		}

		bool isImportCall = false;
		if (mTM.mCodeModel == .Large)
		{
			// Every call goes through a register, as the distance may not fit.
		}
		else if ((callee.Opcode == ISD.GlobalAddress) || (callee.Opcode == ISD.ExternalSymbol))
			callee = LowerGlobalOrExternal(callee, dag, true, out isImportCall);
		else if (mSubtarget.IsTarget64BitILP32 && (callee.Type == MVT.i32))
			callee = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, callee);

		if (!isSibcall && isTailCall && !isMustTail)
		{
			chain = dag.GetCallSeqEnd(chain, (uint64)numBytes, 0, glue, loc);
			glue = chain.GetValue(1);
		}
		let operands = scope List<SDValue>();
		operands.Add(chain);
		operands.Add(callee);
		if (isTailCall)
			operands.Add(dag.GetSignedTargetConstant(difference, loc, MVT.i32));
		for (let value in registers)
			operands.Add(dag.GetRegister(value.register, value.value.Type));
		uint8* resultMask;
		operands.Add(dag.GetRegisterMask(GetCallMask(call, keepsAllRegisters, registers, func, out resultMask)));
		if (glue.IsValid)
			operands.Add(glue);

		mixin Finish(SDNode node)
		{
			if (isIndirect && (call.mCFIType != null))
				node.mCFIType = (.)call.mCFIType.mValue.ZExtValue;
			let heapSite = isTailCall ? null : inst?.GetMetadata((.)dag.mContext.GetMDKind("heapallocsite"));
			if (call.mNoMerge || (callSite != null) || (heapSite != null))
			{
				var extra = dag.GetExtraInfo(node);
				extra.mNoMerge = call.mNoMerge;
				extra.mCallSite = callSite;
				extra.mHeapAllocSite = heapSite as MDNode;
				dag.SetExtraInfo(node, extra);
			}
		}

		if (isTailCall)
		{
			frame.mHasTailCall = true;
			let result = dag.GetNode(X86ISD.TC_RETURN, loc, MVT.Other, (Span<SDValue>)operands);
			Finish!(result.mNode);
			return result;
		}

		if (inst?.mBundles != null)
		{
			for (let bundle in inst.mBundles)
			{
				if (bundle.mTag == "clang.arc.attachedcall")
					CodeGenError.Fatal("the operand bundle clang.arc.attachedcall is not supported");
			}
		}
		let opcode = isImportCall ? X86ISD.IMP_CALL : (isNoTrack ? X86ISD.NT_CALL : X86ISD.CALL);
		chain = dag.GetNode(opcode, loc, dag.GetVTList(MVT.Other, MVT.Glue), (Span<SDValue>)operands);
		glue = chain.GetValue(1);
		Finish!(chain.mNode);

		int popped = 0;
		if (IsCalleePop(convention, is64Bit, isVarArg, mTM.mOptions.mGuaranteedTailCallOpt))
			popped = numBytes;
		else if (!CanGuaranteeTCO(convention) && isCalleePopSRet)
			popped = 4;
		if (!isSibcall)
		{
			chain = dag.GetCallSeqEnd(chain, (uint64)numBytes, (.)popped, glue, loc);
			glue = chain.GetValue(1);
		}
		if (convention == CallingConv.cPreserveNone)
		{
			for (let arg in outs)
				CheckPreserveNone(arg.mFlags);
		}
		return LowerCallResult(chain, glue, convention, isVarArg, call.mIns, loc, dag, inValues, resultMask);
	}

	MCRegister StackRegister => mSubtarget.IsTarget64BitLP64 ? X86.RSP : X86.ESP;

	/// Which registers survive the call. resultMask is set if the mask is only for this call and registers with results must leave it.
	uint8* GetCallMask(CallLoweringInfo call, bool keepsAllRegisters, List<(Register register, SDValue value)> registers, MachineFunction func, out uint8* resultMask)
	{
		resultMask = null;
		let info = Info(func);
		let inst = call.mCall;
		let isInvoke = (inst != null) && (inst.mOpcode == .Invoke);
		var convention = keepsAllRegisters ? CallingConv.cX86Intr : call.mCallConv;
		if ((inst != null) && inst.HasFnAttr("no_callee_saved_registers"))
			convention = CallingConv.cGHC;
		var mask = func.mRegisterInfo.GetCallPreservedMask(func, convention);
		if (mask == null)
			CodeGenError.Fatal(scope $"no mask of preserved registers for calling convention {convention}");

		// The frame and base pointer have to be saved around calls that change them.
		if (MachineOperand.Clobbers(mask, X86RegisterInfo.Of(func).mFramePointer))
		{
			info.mIsFPClobberedByCall = true;
			info.mIsFPClobberedByInvoke |= isInvoke;
		}
		if (MachineOperand.Clobbers(mask, X86RegisterInfo.Of(func).mBasePointer))
		{
			info.mIsBPClobberedByCall = true;
			info.mIsBPClobberedByInvoke |= isInvoke;
		}
		if (!mSubtarget.Is64Bit && isInvoke && EHPersonality.Classify(func.mSource.Personality).IsFunclet)
			mask = func.mRegisterInfo.NoPreservedMask;

		let removesArguments = ShouldDisableArgRegFromCSR(call.mCallConv) || keepsAllRegisters;
		if (!removesArguments && !ShouldDisableRetRegFromCSR(call.mCallConv))
			return mask;
		resultMask = func.CreateRegisterMask();
		Internal.MemCpy(resultMask, mask, func.mRegisterInfo.MaskSize);
		if (removesArguments)
		{
			for (let value in registers)
				RemoveFromMask(resultMask, (.)value.register.mID, func);
		}
		return resultMask;
	}

	// Tail calls

	/// Whether an argument on the stack is already in its place, as the caller got it there.
	bool MatchingStackOffset(SDValue given, int64 offset, ArgFlags flags, MachineFunction func, CCValAssign place)
	{
		var arg = given;
		var bytes = (int64)arg.Bits / 8;
		while (true)
		{
			let opcode = arg.Opcode;
			if ((opcode == ISD.ZERO_EXTEND) || (opcode == ISD.ANY_EXTEND) || (opcode == ISD.BITCAST) || (opcode == ISD.AssertZext))
			{
				arg = arg[0];
				continue;
			}
			if ((opcode == ISD.TRUNCATE) && (arg[0].Opcode == ISD.AssertZext) && (((VTSDNode)arg[0][1].mNode).mVT == arg.Type))
			{
				arg = arg[0][0];
				continue;
			}
			break;
		}

		int index;
		if (arg.Opcode == ISD.CopyFromReg)
		{
			let register = ((RegisterSDNode)arg[1].mNode).mRegister;
			let def = register.IsVirtual ? func.mRegInfo.GetVirtualDef(register) : null;
			if (def == null)
				return false;
			if (!flags.mIsByVal)
			{
				if (!func.mInstrInfo.IsLoadFromStackSlot(def, out index).IsValid)
					return false;
			}
			else
			{
				let isLea = (def.Opcode == X86.LEA32r) || (def.Opcode == X86.LEA64r) || (def.Opcode == X86.LEA64_32r);
				if (!isLea || !def[1].IsFrameIndex)
					return false;
				index = def[1].Index;
				bytes = flags.mByValSize;
			}
		}
		else if (let load = arg.mNode as LoadSDNode)
		{
			// The address of the argument is needed, not its value.
			let address = flags.mIsByVal ? null : load.BasePtr.mNode as FrameIndexSDNode;
			if (address == null)
				return false;
			index = address.mIndex;
		}
		else if ((arg.Opcode == ISD.FrameIndex) && flags.mIsByVal)
		{
			index = ((FrameIndexSDNode)arg.mNode).mIndex;
			bytes = flags.mByValSize;
		}
		else
			return false;

		if (index >= 0)
			return false;
		let object = ref func.mFrame[index];
		if (offset != object.mOffset)
			return false;
		// Something may have changed it, but nobody writes to a byval argument here without a copy.
		if (!flags.mIsByVal && !func.mFrame.IsImmutable(index))
			return false;
		if ((place.mLocVT.Bits > arg.Bits) && ((flags.mIsZExt != object.mIsZExt) || (flags.mIsSExt != object.mIsSExt)))
			return false;
		return bytes == object.mSize;
	}

	/// Whether the call passes on the address that the caller has to return.
	static bool MayBeSRetTailCallCompatible(CallLoweringInfo call, Register callerRegister)
	{
		for (int i < call.mOuts.Count)
		{
			if (!call.mOuts[i].mFlags.mIsSRet)
				continue;
			let value = call.mOutValues[i];
			for (let user in value.mNode.Users)
			{
				if ((user.mOpcode == ISD.CopyToReg) && (((RegisterSDNode)user[1].mNode).mRegister == callerRegister) && (user[2] == value))
					return true;
			}
			return false;
		}
		return false;
	}

	/// Whether arguments in registers that the caller has to preserve are what the caller got there.
	static bool ParametersInCSRMatch(MachineRegisterInfo registers, uint8* preserved, List<CCValAssign> locs, List<SDValue> values)
	{
		for (int i < locs.Count)
		{
			if (!locs[i].IsReg || MachineOperand.Clobbers(preserved, locs[i].Register))
				continue;
			var value = values[i];
			if (value.Opcode == ISD.AssertZext)
				value = value[0];
			if ((value.Opcode != ISD.CopyFromReg) || (registers.GetLiveInPhysical(((RegisterSDNode)value[1].mNode).mRegister) != locs[i].Register))
				return false;
		}
		return true;
	}

	bool IsEligibleForTailCallOptimization(CallLoweringInfo call, CCState state, List<CCValAssign> locs, bool isCalleePopSRet)
	{
		let convention = call.mCallConv;
		if (!MayTailCallThisCC(convention))
			return false;
		let func = call.mDAG.mMF;
		let info = Info(func);
		let caller = func.mSource;
		// The callee leaves nothing on the x87 stack, and the caller has to.
		if ((caller.FunctionType.ReturnType.mKind == .X86FP80) && (call.mRetType.mKind != .X86FP80))
			return false;
		let callerConvention = caller.mCallingConv;
		let isCalleeWin64 = mSubtarget.IsCallingConvWin64(convention), isCallerWin64 = mSubtarget.IsCallingConvWin64(callerConvention);
		let isGuaranteed = mTM.mOptions.mGuaranteedTailCallOpt;
		// The shadow space and the preserved registers are different.
		if (isCalleeWin64 != isCallerWin64)
			return false;
		if (ShouldGuaranteeTCO(convention, isGuaranteed))
			return CanGuaranteeTCO(convention) && (callerConvention == convention);

		// From here on for calls without any move of the stack.
		if (func.mRegisterInfo.HasStackRealignment(func))
			return false;
		if (info.mSRetReturnReg.IsValid)
		{
			if (!MayBeSRetTailCallCompatible(call, info.mSRetReturnReg))
				return false;
		}
		else if (isCalleePopSRet)
			return false;

		if (call.mIsVarArg && !call.mOuts.IsEmpty)
		{
			if (isCalleeWin64)
				return false;
			for (let place in locs)
			{
				if (!place.IsReg)
					return false;
			}
		}

		// An unused result on the x87 stack would have to be popped.
		for (let arg in call.mIns)
		{
			if (arg.mIsUsed)
				continue;
			let results = scope List<CCValAssign>();
			scope CCState(convention, false, func, this, results).AnalyzeCallResult(call.mIns, => X86CallingConv.RetCC_X86);
			for (let place in results)
			{
				if (IsX87Register(place.Register))
					return false;
			}
			break;
		}
		if (!CCState.ResultsCompatible(convention, callerConvention, func, this, call.mIns, => X86CallingConv.RetCC_X86, => X86CallingConv.RetCC_X86))
			return false;

		// The callee has to preserve what the caller has to.
		let callerPreserved = func.mRegisterInfo.GetCallPreservedMask(func, callerConvention);
		if (callerConvention != convention)
		{
			let calleePreserved = func.mRegisterInfo.GetCallPreservedMask(func, convention);
			for (int i < func.mRegisterInfo.MaskSize)
			{
				if ((callerPreserved[i] & ~calleePreserved[i]) != 0)
					return false;
			}
		}
		if (caller.HasFnAttribute("no_caller_saved_registers"))
			return false;

		let stackSize = (int)state.mStackSize;
		if (!call.mOuts.IsEmpty)
		{
			if (stackSize > 0)
			{
				for (int i < locs.Count)
				{
					if (locs[i].mInfo == .Indirect)
						return false;
					if (!locs[i].IsReg && !MatchingStackOffset(call.mOutValues[i], locs[i].Offset, call.mOuts[i].mFlags, func, locs[i]))
						return false;
				}
			}
			// 32-bit code needs a free register for the address, and another one for the GOT.
			let isPIC = mTM.IsPositionIndependent;
			let isDirect = (call.mCallee.mNode is GlobalAddressSDNode) || (call.mCallee.mNode is ExternalSymbolSDNode);
			if (!mSubtarget.Is64Bit && (!isDirect || isPIC))
			{
				int used = 0;
				for (let place in locs)
				{
					if (place.IsReg && ((place.Register == X86.EAX) || (place.Register == X86.EDX) || (place.Register == X86.ECX)))
						used++;
				}
				if (used >= (isPIC ? 2 : 3))
					return false;
			}
			if (!ParametersInCSRMatch(func.mRegInfo, callerPreserved, locs, call.mOutValues))
				return false;
		}

		let calleePops = IsCalleePop(convention, mSubtarget.Is64Bit, call.mIsVarArg, isGuaranteed);
		if (info.mBytesToPopOnReturn != 0)
			return calleePops && (info.mBytesToPopOnReturn == stackSize);
		return !calleePops || (stackSize == 0);
	}
}
