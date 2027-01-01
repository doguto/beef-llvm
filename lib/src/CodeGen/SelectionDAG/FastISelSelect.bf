// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/FastISel.cpp: selection of the instructions that all targets share, and calls
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension FastISel
{
	/// Selects one instruction. If this returns false, nothing of it is left in the block.
	public bool SelectInstruction(Instruction inst)
	{
		// Local values are not shared between instructions. This helps the register allocator and debuggers, and few could be.
		FlushLocalValueMap();
		let savedLocalValue = LastLocalValue;
		if (inst.IsTerminator && !HandlePhisInSuccessorBlocks(inst.mParent))
		{
			// Some PHI nodes may have made local values before one failed.
			RemoveDeadLocalValueCode(savedLocalValue);
			return false;
		}
		let call = inst as CallBase;
		if (call != null)
		{
			if (call.mBundles != null)
			{
				for (let bundle in call.mBundles)
				{
					if (bundle.mTag != "funclet")
						return false;
				}
			}
		}
		SetLocation(inst);
		mSavedInsertPoint = mFuncInfo.mInsertPoint;
		// A trap may be a call of a function.
		if ((inst.mOpcode == .Call) && (call.IntrinsicID == .Trap) && (call.GetFnAttr("trap-func-name") != null))
			return false;

		if (SelectOperator(inst, inst.mOpcode))
		{
			SetLocation(null);
			return true;
		}
		RemoveUnfinishedCode();
		mSavedInsertPoint = mFuncInfo.mInsertPoint;
		if (FastSelectInstruction(inst))
		{
			SetLocation(null);
			return true;
		}
		RemoveUnfinishedCode();
		SetLocation(null);
		// The graph handles the PHI nodes again.
		if (inst.IsTerminator)
		{
			RemoveDeadLocalValueCode(savedLocalValue);
			mFuncInfo.mPHINodesToUpdate.Resize(mFuncInfo.mOrigNumPHINodesToUpdate);
		}
		return false;
	}

	void RemoveUnfinishedCode()
	{
		RecomputeInsertPoint();
		if (mSavedInsertPoint != mFuncInfo.mInsertPoint)
			RemoveDeadCode(mFuncInfo.mInsertPoint, mSavedInsertPoint);
	}

	/// Removes the local values after the given one, which is null at the start of the block.
	void RemoveDeadLocalValueCode(MachineInstr last)
	{
		if (LastLocalValue == last)
			return;
		let firstDead = (last != null) ? last.mNext : mFuncInfo.mBlock.FirstNonPHI;
		LastLocalValue = last;
		RemoveDeadCode(firstDead, mFuncInfo.mInsertPoint);
	}

	/// Selects an instruction or a constant expression in the same way for all targets.
	protected bool SelectOperator(User user, Opcode opcode)
	{
		switch (opcode)
		{
		case .Add: return SelectBinaryOp(user, ISD.ADD);
		case .FAdd: return SelectBinaryOp(user, ISD.FADD);
		case .Sub: return SelectBinaryOp(user, ISD.SUB);
		case .FSub: return SelectBinaryOp(user, ISD.FSUB);
		case .Mul: return SelectBinaryOp(user, ISD.MUL);
		case .FMul: return SelectBinaryOp(user, ISD.FMUL);
		case .SDiv: return SelectBinaryOp(user, ISD.SDIV);
		case .UDiv: return SelectBinaryOp(user, ISD.UDIV);
		case .FDiv: return SelectBinaryOp(user, ISD.FDIV);
		case .SRem: return SelectBinaryOp(user, ISD.SREM);
		case .URem: return SelectBinaryOp(user, ISD.UREM);
		case .FRem: return SelectBinaryOp(user, ISD.FREM);
		case .Shl: return SelectBinaryOp(user, ISD.SHL);
		case .LShr: return SelectBinaryOp(user, ISD.SRL);
		case .AShr: return SelectBinaryOp(user, ISD.SRA);
		case .And: return SelectBinaryOp(user, ISD.AND);
		case .Or: return SelectBinaryOp(user, ISD.OR);
		case .Xor: return SelectBinaryOp(user, ISD.XOR);
		case .FNeg: return SelectFNeg(user, user.GetOperand(0));
		case .GetElementPtr: return SelectGetElementPtr(user);
		case .Br:
			let branch = (Instruction)user;
			if (branch.NumSuccessors != 1)
				return false;
			FastEmitBranch(mFuncInfo.GetBlock(branch.GetSuccessor(0)), branch.DebugLoc);
			return true;
		case .Unreachable:
			if (!SelectionDAGBuilder.ShouldLowerToTrap((Instruction)user, mTM.mOptions))
				return true;
			return FastEmit(MVT.Other, MVT.Other, ISD.TRAP).IsValid;
		case .Alloca: return IsStaticAlloca(user);
		case .Call: return SelectCall((CallBase)user);
		case .BitCast: return SelectBitCast(user);
		case .FPToSI: return SelectCast(user, ISD.FP_TO_SINT);
		case .ZExt: return SelectCast(user, ISD.ZERO_EXTEND);
		case .SExt: return SelectCast(user, ISD.SIGN_EXTEND);
		case .Trunc: return SelectCast(user, ISD.TRUNCATE);
		case .SIToFP: return SelectCast(user, ISD.SINT_TO_FP);
		case .IntToPtr, .PtrToInt, .PtrToAddr:
			let sourceVT = mTLI.GetValueType(mDL, ((Value)user.GetOperand(0)).mType);
			let resultVT = mTLI.GetValueType(mDL, user.mType);
			if (resultVT.Bits != sourceVT.Bits)
				return SelectCast(user, (resultVT.Bits > sourceVT.Bits) ? ISD.ZERO_EXTEND : ISD.TRUNCATE);
			return SelectAsOperand(user);
		case .ExtractValue: return SelectExtractValue(user);
		case .Freeze: return SelectFreeze(user);
		default: return false;
		}
	}

	/// The value is the same as the first operand.
	protected bool SelectAsOperand(User user)
	{
		let register = GetRegForValue(user.GetOperand(0));
		if (!register.IsValid)
			return false;
		UpdateValueMap(user, register);
		return true;
	}

	/// Remembers the result of a value that got one.
	protected bool Finish(User user, Register result)
	{
		if (!result.IsValid)
			return false;
		UpdateValueMap(user, result);
		return true;
	}

	protected bool SelectBinaryOp(User user, int32 firstOpcode)
	{
		var opcode = firstOpcode;
		var realVT = mTLI.GetValueType(mDL, user.mType, true);
		if ((realVT == MVT.Other) || !realVT.IsSimple)
			return false;
		if (!mTLI.IsTypeLegal(realVT))
		{
			// These need no clean upper bits.
			if ((realVT != MVT.i1) || !ISD.IsBitwiseLogicOp(opcode))
				return false;
			realVT = mTLI.GetTypeToTransformTo(realVT);
		}
		let type = realVT.Simple;
		let inst = user as Instruction;
		let left = (Value)user.GetOperand(0), right = (Value)user.GetOperand(1);
		// Without optimization, nothing has moved constants to the right.
		if ((left is ConstantInt) && (inst != null) && inst.IsCommutative)
		{
			let other = GetRegForValue(right);
			return other.IsValid && Finish(user, FastEmitRIOrRR(type, opcode, other, ((ConstantInt)left).ZExtValue, type));
		}
		let op0 = GetRegForValue(left);
		if (!op0.IsValid)
			return false;
		if (let constant = right as ConstantInt)
		{
			var imm = (uint64)constant.SExtValue;
			if ((opcode == ISD.SDIV) && (inst != null) && inst.IsExact && MathExtras.IsPowerOf2(imm))
			{
				imm = (.)MathExtras.Log2(imm);
				opcode = ISD.SRA;
			}
			if ((opcode == ISD.UREM) && (inst != null) && MathExtras.IsPowerOf2(imm))
			{
				imm--;
				opcode = ISD.AND;
			}
			return Finish(user, FastEmitRIOrRR(type, opcode, op0, imm, type));
		}
		let op1 = GetRegForValue(right);
		return op1.IsValid && Finish(user, FastEmitRR(type, type, opcode, op0, op1));
	}

	protected bool SelectGetElementPtr(User gep)
	{
		var address = GetRegForValue(gep.GetOperand(0));
		if (!address.IsValid || gep.mType.IsVector)
			return false;
		// Offsets are added together as long as they are small.
		const uint64 cMaxOffset = 2048;
		uint64 offset = 0;
		let type = mTLI.GetValueType(mDL, gep.mType).Simple;

		bool AddOffset()
		{
			address = FastEmitRIOrRR(type, ISD.ADD, address, offset, type);
			offset = 0;
			return address.IsValid;
		}

		for (var step = GepTypes.GepTypeBegin(gep); step != GepTypes.GepTypeEnd(gep); step++)
		{
			let index = step.Operand;
			if (step.IsStruct)
			{
				let field = ((ConstantInt)index).ZExtValue;
				if (field == 0)
					continue;
				offset = offset &+ (uint64)mDL.GetStructLayout(step.StructType).mOffsets[(int)field];
				if ((offset >= cMaxOffset) && !AddOffset())
					return false;
				continue;
			}
			let stride = (uint64)step.GetSequentialElementStride(mDL).mSize;
			if (let constant = index as ConstantInt)
			{
				if (constant.mValue.IsZero)
					continue;
				offset = offset &+ stride &* (uint64)constant.mValue.SExtOrTrunc(64).SExtValue;
				if ((offset >= cMaxOffset) && !AddOffset())
					return false;
				continue;
			}
			if ((offset != 0) && !AddOffset())
				return false;
			var register = GetRegForGEPIndex(type, index);
			if (!register.IsValid)
				return false;
			if (stride != 1)
			{
				register = FastEmitRIOrRR(type, ISD.MUL, register, stride, type);
				if (!register.IsValid)
					return false;
			}
			address = FastEmitRR(type, type, ISD.ADD, address, register);
			if (!address.IsValid)
				return false;
		}
		if ((offset != 0) && !AddOffset())
			return false;
		UpdateValueMap(gep, address);
		return true;
	}

	protected bool SelectCast(User user, int32 opcode)
	{
		let sourceVT = mTLI.GetValueType(mDL, ((Value)user.GetOperand(0)).mType);
		let resultVT = mTLI.GetValueType(mDL, user.mType);
		if ((sourceVT == MVT.Other) || !sourceVT.IsSimple || (resultVT == MVT.Other) || !resultVT.IsSimple || !mTLI.IsTypeLegal(resultVT) || !mTLI.IsTypeLegal(sourceVT))
			return false;
		let source = GetRegForValue(user.GetOperand(0));
		return source.IsValid && Finish(user, FastEmitR(sourceVT.Simple, resultVT.Simple, opcode, source));
	}

	protected bool SelectBitCast(User user)
	{
		let sourceVT = mTLI.GetValueType(mDL, ((Value)user.GetOperand(0)).mType);
		let resultVT = mTLI.GetValueType(mDL, user.mType);
		if ((sourceVT == MVT.Other) || (resultVT == MVT.Other) || !mTLI.IsTypeLegal(sourceVT) || !mTLI.IsTypeLegal(resultVT))
			return false;
		if (sourceVT == resultVT)
			return SelectAsOperand(user);
		let source = GetRegForValue(user.GetOperand(0));
		return source.IsValid && Finish(user, FastEmitR(sourceVT.Simple, resultVT.Simple, ISD.BITCAST, source));
	}

	protected bool SelectFreeze(User user)
	{
		let source = GetRegForValue(user.GetOperand(0));
		if (!source.IsValid)
			return false;
		let type = mTLI.GetValueType(mDL, user.mType);
		if ((type == MVT.Other) || !mTLI.IsTypeLegal(type))
			return false;
		let result = CreateResultReg(mTLI.GetRegClassFor(type.Simple));
		Build(TargetOpcode.COPY).Def(result).Use(source);
		UpdateValueMap(user, result);
		return true;
	}

	protected bool SelectFNeg(User user, Value value)
	{
		let source = GetRegForValue(value);
		if (!source.IsValid)
			return false;
		let realVT = mTLI.GetValueType(mDL, user.mType);
		let type = realVT.Simple;
		let direct = FastEmitR(type, type, ISD.FNEG, source);
		if (direct.IsValid)
			return Finish(user, direct);
		// Otherwise flip the sign bit as an integer.
		let bits = (int)realVT.Bits;
		if (bits > 64)
			return false;
		let intVT = EVT(MVT.Integer(bits));
		if (!mTLI.IsTypeLegal(intVT))
			return false;
		let integer = FastEmitR(type, intVT.Simple, ISD.BITCAST, source);
		if (!integer.IsValid)
			return false;
		let flipped = FastEmitRIOrRR(intVT.Simple, ISD.XOR, integer, (uint64)1 << (bits - 1), intVT.Simple);
		return flipped.IsValid && Finish(user, FastEmitR(intVT.Simple, type, ISD.BITCAST, flipped));
	}

	protected bool SelectExtractValue(User user)
	{
		let inst = user as ValueIndexInst;
		if (inst == null)
			return false;
		let realVT = mTLI.GetValueType(mDL, inst.mType, true);
		if (!realVT.IsSimple || (!mTLI.IsTypeLegal(realVT) && (realVT != MVT.i1)))
			return false;
		let aggregate = (Value)inst.GetOperand(0);
		var register = Register.None;
		if (mFuncInfo.mValueMap.TryGetValue(aggregate, let known))
			register = known;
		else if (aggregate is Instruction)
			register = mFuncInfo.InitializeRegForValue(aggregate);
		else
			return false;
		// The parts of an aggregate have registers that follow each other.
		let index = CodeGenAnalysis.ComputeLinearIndex(aggregate.mType, inst.mIndices);
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, mDL, aggregate.mType, types);
		for (int i < index)
			register = Register(register.mID + (uint32)mTLI.GetNumRegisters(types[i]));
		UpdateValueMap(inst, register);
		return true;
	}

	// Calls

	protected bool SelectCall(CallBase call)
	{
		if (let assembly = call.Callee as InlineAsm)
		{
			if (!assembly.mConstraints.IsEmpty)
				return false;
			let extraInfo = (assembly.mSideEffect ? InlineAsmFlag.cExtraHasSideEffects : 0) | (assembly.mAlignStack ? InlineAsmFlag.cExtraIsAlignStack : 0) |
				(assembly.mCanThrow ? InlineAsmFlag.cExtraMayUnwind : 0) | (call.IsConvergent ? InlineAsmFlag.cExtraIsConvergent : 0) |
				(assembly.mIntelDialect ? InlineAsmFlag.cExtraIntelDialect : 0);
			let inst = Build(TargetOpcode.INLINEASM).Add(.External(assembly.mAsm)).Imm(extraInfo);
			if (let place = call.GetMetadata((.)Context.GetMDKind("srcloc")))
				inst.Add(.Metadata(place));
			return true;
		}
		return (call.IntrinsicID != .None) ? SelectIntrinsicCall(call) : LowerCall(call);
	}

	bool SelectIntrinsicCall(CallBase call)
	{
		switch (call.IntrinsicID)
		{
		// These have no meaning here.
		case .LifetimeStart, .LifetimeEnd, .Donothing, .Sideeffect, .Assume, .ExperimentalNoaliasScopeDecl, .FakeUse: return true;
		case .AllowRuntimeCheck, .AllowUbsanCheck: return Finish(call, GetRegForValue(ConstantInt.True(Context)));
		case .LaunderInvariantGroup, .StripInvariantGroup, .Expect, .ExpectWithProbability: return SelectAsOperand(call);
		case .ExperimentalStackmap: return SelectStackmap(call);
		case .ExperimentalPatchpoint, .ExperimentalPatchpointVoid: return SelectPatchpoint(call);
		case .XrayCustomevent, .XrayTypedevent:
			let isTyped = call.IntrinsicID == .XrayTypedevent;
			let registers = scope Register[isTyped ? 3 : 2];
			for (int i < registers.Count)
				registers[i] = GetRegForValue(call.GetOperand(i));
			let inst = Build(isTyped ? TargetOpcode.PATCHABLE_TYPED_EVENT_CALL : TargetOpcode.PATCHABLE_EVENT_CALL);
			for (let register in registers)
				inst.Use(register);
			return true;
		default: return FastLowerIntrinsicCall(call);
		}
	}

	protected bool LowerCall(CallBase call)
	{
		let info = scope CallInfo();
		for (int i < call.mNumArgs)
		{
			let value = (Value)call.GetOperand(i);
			if (value.mType.IsEmptyType)
				continue;
			var entry = ArgListEntry(default, value.mType, value);
			entry.SetAttributes(call, i);
			info.mArgs.Add(entry);
		}
		// What depends on the target is checked later.
		var isTailCall = call.IsTailCall && CodeGenAnalysis.IsInTailCallPosition(call, mTLI);
		if (!call.IsMustTailCall && (mMF.mSource.GetFnAttribute("disable-tail-calls")?.mString == "true"))
			isTailCall = false;
		info.SetCallee(call.mType, call.mFunctionType, call.Callee, null, call, -1);
		info.mIsTailCall = isTailCall;
		if (!LowerCallTo(info))
			return false;
		let func = call.CalledFunction;
		if ((func != null) && func.HasFnAttribute("dontcall-error"))
			CodeGenError.Fatal(scope $"call to '{func.Name}' declared with 'error' attribute: {func.GetFnAttribute("dontcall-error").mString}");
		return true;
	}

	/// Calls a library function instead of an intrinsic, with the first arguments of that.
	protected bool LowerCallTo(CallBase call, StringView name, int numArgs)
	{
		let info = scope CallInfo();
		for (int i < numArgs)
		{
			let value = (Value)call.GetOperand(i);
			var entry = ArgListEntry(default, value.mType, value);
			entry.SetAttributes(call, i);
			info.mArgs.Add(entry);
		}
		mTLI.MarkLibCallAttributes(mMF, call.mCallingConv, info.mArgs);
		info.SetCallee(call.mType, call.mFunctionType, call.Callee, mMF.mContext.GetOrCreateSymbol(Mangler.AppendName(.. scope .(), name, mMF.mSource.DataLayout)), call, numArgs);
		return LowerCallTo(info);
	}

	protected bool LowerCallTo(CallInfo info)
	{
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, mDL, info.mRetType, types);
		let outs = scope List<OutputArg>();
		mTLI.GetReturnInfo(info.mRetType, info.mCallConv, info.mRetSExt, info.mRetZExt, info.mIsInReg, mDL, outs);
		if (!mTLI.CanLowerReturn(info.mCallConv, mMF, info.mIsVarArg, outs, info.mRetType))
			return false;
		for (let type in types)
		{
			let registerVT = mTLI.GetRegisterType(type);
			for (int i < mTLI.GetNumRegisters(type))
			{
				var flags = ArgFlags();
				flags.mIsSExt = info.mRetSExt;
				flags.mIsZExt = info.mRetZExt;
				flags.mIsInReg = info.mIsInReg;
				info.mIns.Add(.(flags, registerVT, type, info.mRetType, info.mIsReturnValueUsed, InputArg.cNoArgIndex, 0));
			}
		}
		for (let arg in ref info.mArgs)
		{
			var flags = ArgFlags();
			flags.mIsZExt = arg.mIsZExt;
			flags.mIsSExt = arg.mIsSExt;
			flags.mIsInReg = arg.mIsInReg;
			flags.mIsSRet = arg.mIsSRet;
			flags.mIsSwiftSelf = arg.mIsSwiftSelf;
			flags.mIsSwiftAsync = arg.mIsSwiftAsync;
			flags.mIsSwiftError = arg.mIsSwiftError;
			flags.mIsCFGuardTarget = arg.mIsCFGuardTarget;
			flags.mIsInAlloca = arg.mIsInAlloca;
			flags.mIsPreallocated = arg.mIsPreallocated;
			// Assignments that do not know the other two then still know how many bytes there are.
			flags.mIsByVal = arg.mIsByVal || arg.mIsInAlloca || arg.mIsPreallocated;
			var memoryAlign = arg.mAlign;
			if (flags.mIsByVal)
			{
				if (memoryAlign == 0)
					memoryAlign = mTLI.GetByValTypeAlignment(arg.mIndirectType, mDL);
				flags.mByValSize = (.)mDL.AllocSize(arg.mIndirectType);
			}
			else if (memoryAlign == 0)
				memoryAlign = mDL.ABIAlign(arg.mType);
			flags.mMemAlign = memoryAlign;
			flags.mIsNest = arg.mIsNest;
			flags.mIsInConsecutiveRegs = mTLI.FunctionArgumentNeedsConsecutiveRegisters(arg.mIsByVal ? arg.mIndirectType : arg.mType, info.mCallConv, info.mIsVarArg, mDL);
			flags.mOrigAlign = mDL.ABIAlign(arg.mType);
			info.mOutValues.Add(arg.mValue);
			info.mOutFlags.Add(flags);
		}
		if (!FastLowerCall(info))
			return false;
		info.mInst.SetPhysRegsDeadExcept(info.mInRegs, mTRI);
		if (info.mCall == null)
			return true;
		if (info.mNumResultRegs != 0)
			UpdateValueMap(info.mCall, info.mResultReg, info.mNumResultRegs);
		if (let site = info.mCall.GetMetadata((.)Context.GetMDKind("heapallocsite")))
			info.mInst.HeapAllocMarker = site;
		return true;
	}
}
