// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: rules for the individual opcodes except exception handling
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Verifier
{
	void Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Ret: VisitReturn(inst);
		case .Br:
			Check!((inst.NumOperands == 1) || inst.GetOperand(0).mType.IsIntegerOf(1), "Branch condition is not 'i1' type!", inst);
			VisitTerminator(inst);
		case .Switch: VisitSwitch(inst);
		case .IndirectBr:
			Check!(inst.GetOperand(0).mType.IsPointer, "Indirectbr operand must have pointer type!", inst);
			VisitTerminator(inst);
		case .Unreachable: VisitTerminator(inst);
		case .Resume: VisitResume(inst);
		case .CleanupRet: VisitCleanupReturn(inst);
		case .CatchRet:
			Check!(OpcodeOf(inst.GetOperand(0)) == .CatchPad, "CatchReturnInst needs to be provided a CatchPad", inst);
			VisitTerminator(inst);
		case .CatchSwitch: VisitCatchSwitch((CatchSwitchInst)inst);
		case .CleanupPad: VisitCleanupPad(inst);
		case .CatchPad: VisitCatchPad(inst);
		case .LandingPad: VisitLandingPad((LandingPadInst)inst);
		case .Call:
			let call = (CallBase)inst;
			VisitCallBase(call);
			if (call.mTailKind == .MustTail)
				VerifyMustTail(call);
		case .Invoke:
			VisitCallBase((CallBase)inst);
			Check!(IsEHPad(inst.GetSuccessor(1).FirstNonPhi), "The unwind destination does not have an exception handling instruction!", inst);
			VisitTerminator(inst);
		case .CallBr: VisitCallBr((CallBase)inst);
		case .FNeg:
			Check!(inst.mType == inst.GetOperand(0).mType, "Unary operators must have same type foroperands and result!", inst);
			Check!(inst.mType.IsFPOrFPVector, "FNeg operator only works with float types!", inst);
			VisitCommon(inst);
		case .ICmp, .FCmp: VisitCompare((CmpInst)inst);
		case .Alloca: VisitAlloca((AllocaInst)inst);
		case .Load, .Store: VisitLoadStore((MemoryInst)inst);
		case .Fence:
			Check!(((MemoryInst)inst).mOrdering >= .Acquire, "fence instructions may only have acquire, release, acq_rel, or seq_cst ordering.", inst);
			VisitCommon(inst);
		case .AtomicCmpXchg, .AtomicRMW: VisitAtomic((MemoryInst)inst);
		case .GetElementPtr: VisitGetElementPtr((GetElementPtrInst)inst);
		case .PHI:
			Check!((inst.mPrev == null) || (inst.mPrev.mOpcode == .PHI), "PHI nodes not grouped at top of basic block!", inst);
			Check!(!IsTokenLike(inst.mType), "PHI nodes cannot have token type!");
			for (int i < ((PHINode)inst).NumIncoming)
				Check!(((PHINode)inst).GetIncomingValue(i).mType == inst.mType, "PHI node operands are not the same type as the result!", inst);
			VisitCommon(inst);
		case .Select:
			Check!(IsValidSelect(inst), "Invalid operands for select instruction!", inst);
			Check!(inst.GetOperand(1).mType == inst.mType, "Select values must have same type as select instruction!", inst);
			VisitCommon(inst);
		case .ExtractElement:
			Check!(inst.GetOperand(0).mType.IsVector && inst.GetOperand(1).mType.IsInteger, "Invalid extractelement operands!", inst);
			VisitCommon(inst);
		case .InsertElement:
			let vector = inst.GetOperand(0).mType;
			Check!(vector.IsVector && (inst.GetOperand(1).mType == vector.ElementType) && inst.GetOperand(2).mType.IsInteger,
				"Invalid insertelement operands!", inst);
			VisitCommon(inst);
		case .ShuffleVector:
			Check!(IsValidShuffle((ShuffleVectorInst)inst), "Invalid shufflevector operands!", inst);
			VisitCommon(inst);
		case .ExtractValue:
			Check!(ValueIndexInst.GetIndexedType(inst.GetOperand(0).mType, ((ValueIndexInst)inst).mIndices) == inst.mType,
				"Invalid ExtractValueInst operands!", inst);
			VisitCommon(inst);
		case .InsertValue:
			Check!(ValueIndexInst.GetIndexedType(inst.GetOperand(0).mType, ((ValueIndexInst)inst).mIndices) == inst.GetOperand(1).mType,
				"Invalid InsertValueInst operands!", inst);
			VisitCommon(inst);
		case .VAArg, .Freeze: VisitCommon(inst);
		default:
			if (inst.mOpcode.IsBinaryOp)
				VisitBinary(inst);
			else
				VisitCast(inst);
		}
	}

	static bool SameShape(IRType a, IRType b) => (a.IsVector == b.IsVector) &&
		(!a.IsVector || ((a.NumElements == b.NumElements) && (a.IsScalableVector == b.IsScalableVector)));

	static bool IsValidSelect(Instruction inst)
	{
		let condition = inst.GetOperand(0).mType;
		let type = inst.GetOperand(1).mType;
		if ((type != inst.GetOperand(2).mType) || type.IsToken || !condition.ScalarType.IsIntegerOf(1))
			return false;
		return !condition.IsVector || SameShape(condition, type);
	}

	static bool IsValidShuffle(ShuffleVectorInst shuffle)
	{
		let type = shuffle.GetOperand(0).mType;
		if (!type.IsVector || (type != shuffle.GetOperand(1).mType))
			return false;
		let mask = shuffle.mMask;
		for (let lane in mask)
		{
			if ((lane != ShuffleVectorInst.cPoison) && (lane >= (int64)type.NumElements * 2))
				return false;
			if (type.IsScalableVector && ((lane > 0) || (lane != mask[0])))
				return false;
		}
		return true;
	}

	void VisitBinary(Instruction inst)
	{
		let type = inst.mType;
		let operandType = inst.GetOperand(0).mType;
		Check!(operandType == inst.GetOperand(1).mType, "Both operands to a binary operator are not of the same type!", inst);
		if (inst.mOpcode.IsFloatBinaryOp)
		{
			Check!(type.IsFPOrFPVector, "Floating-point arithmetic operators only work with floating-point types!", inst);
			Check!(type == operandType, "Floating-point arithmetic operators must have same type for operands and result!", inst);
		}
		else if (inst.mOpcode.IsShift)
		{
			Check!(type.IsIntOrIntVector, "Shifts only work with integral types!", inst);
			Check!(type == operandType, "Shift return type must be same as operands!", inst);
		}
		else if ((inst.mOpcode == .And) || (inst.mOpcode == .Or) || (inst.mOpcode == .Xor))
		{
			Check!(type.IsIntOrIntVector, "Logical operators only work with integral types!", inst);
			Check!(type == operandType, "Logical operators must have same type for operands and result!", inst);
		}
		else
		{
			Check!(type.IsIntOrIntVector, "Integer arithmetic operators only work with integral types!", inst);
			Check!(type == operandType, "Integer arithmetic operators must have same type for operands and result!", inst);
		}
		VisitCommon(inst);
	}

	void VisitCompare(CmpInst inst)
	{
		let type = inst.GetOperand(0).mType;
		let isInt = inst.mOpcode == .ICmp;
		Check!(type == inst.GetOperand(1).mType,
			isInt ? "Both operands to ICmp instruction are not of the same type!" : "Both operands to FCmp instruction are not of the same type!", inst);
		if (isInt)
			Check!(type.IsIntOrIntVector || type.IsPtrOrPtrVector, "Invalid operand types for ICmp instruction", inst);
		else
			Check!(type.IsFPOrFPVector, "Invalid operand types for FCmp instruction", inst);
		Check!(inst.mPredicate.IsInt == isInt, isInt ? "Invalid predicate in ICmp instruction!" : "Invalid predicate in FCmp instruction!", inst);
		VisitCommon(inst);
	}

	// Casts

	static bool IsValidBitCast(IRType from, IRType to)
	{
		if (!from.IsFirstClass || !to.IsFirstClass || from.IsAggregate || to.IsAggregate)
			return false;
		if (from.IsPtrOrPtrVector != to.IsPtrOrPtrVector)
			return false;
		if (!from.IsPtrOrPtrVector)
			return (from.PrimitiveSizeInBits == to.PrimitiveSizeInBits) && (from.IsScalableVector == to.IsScalableVector);
		if (from.AddressSpace != to.AddressSpace)
			return false;
		if (from.IsVector && to.IsVector)
			return SameShape(from, to);
		if (from.IsVector || to.IsVector)
		{
			let vector = from.IsVector ? from : to;
			return (vector.NumElements == 1) && !vector.IsScalableVector;
		}
		return true;
	}

	void CheckPtrToAddr(IRType from, IRType to, Value subject)
	{
		Check!(from.IsPtrOrPtrVector, "PtrToAddr source must be pointer", subject);
		Check!(to.IsIntOrIntVector, "PtrToAddr result must be integral", subject);
		Check!(from.IsVector == to.IsVector, "PtrToAddr type mismatch", subject);
		Check!(SameShape(from, to), "PtrToAddr vector length mismatch", subject);
		Check!(mLayout.GetIndexType(from) == to, "PtrToAddr result must be address width", subject);
	}

	void VisitCast(Instruction inst)
	{
		let from = inst.GetOperand(0).mType;
		let to = inst.mType;
		let sameKind = from.IsVector == to.IsVector;
		let fromBits = from.ScalarType.PrimitiveSizeInBits, toBits = to.ScalarType.PrimitiveSizeInBits;
		switch (inst.mOpcode)
		{
		case .Trunc:
			Check!(from.IsIntOrIntVector, "Trunc only operates on integer", inst);
			Check!(to.IsIntOrIntVector, "Trunc only produces integer", inst);
			Check!(sameKind, "trunc source and destination must both be a vector or neither", inst);
			Check!(fromBits > toBits, "DestTy too big for Trunc", inst);
		case .ZExt:
			Check!(from.IsIntOrIntVector, "ZExt only operates on integer", inst);
			Check!(to.IsIntOrIntVector, "ZExt only produces an integer", inst);
			Check!(sameKind, "zext source and destination must both be a vector or neither", inst);
			Check!(fromBits < toBits, "Type too small for ZExt", inst);
		case .SExt:
			Check!(from.IsIntOrIntVector, "SExt only operates on integer", inst);
			Check!(to.IsIntOrIntVector, "SExt only produces an integer", inst);
			Check!(sameKind, "sext source and destination must both be a vector or neither", inst);
			Check!(fromBits < toBits, "Type too small for SExt", inst);
		case .FPTrunc:
			Check!(from.IsFPOrFPVector, "FPTrunc only operates on FP", inst);
			Check!(to.IsFPOrFPVector, "FPTrunc only produces an FP", inst);
			Check!(sameKind, "fptrunc source and destination must both be a vector or neither", inst);
			Check!(fromBits > toBits, "DestTy too big for FPTrunc", inst);
		case .FPExt:
			Check!(from.IsFPOrFPVector, "FPExt only operates on FP", inst);
			Check!(to.IsFPOrFPVector, "FPExt only produces an FP", inst);
			Check!(sameKind, "fpext source and destination must both be a vector or neither", inst);
			Check!(fromBits < toBits, "DestTy too small for FPExt", inst);
		case .UIToFP, .SIToFP, .FPToUI, .FPToSI:
			let fromInt = (inst.mOpcode == .UIToFP) || (inst.mOpcode == .SIToFP);
			let name = (inst.mOpcode == .UIToFP) ? "UIToFP" : (inst.mOpcode == .SIToFP) ? "SIToFP" : (inst.mOpcode == .FPToUI) ? "FPToUI" : "FPToSI";
			StringView problem = !sameKind ? "source and dest must both be vector or scalar" :
				fromInt ? (!from.IsIntOrIntVector ? "source must be integer or integer vector" : !to.IsFPOrFPVector ? "result must be FP or FP vector" : "") :
				(!from.IsFPOrFPVector ? "source must be FP or FP vector" : !to.IsIntOrIntVector ? "result must be integer or integer vector" : "");
			if (problem.IsEmpty && !SameShape(from, to))
				problem = "source and dest vector length mismatch";
			if (!problem.IsEmpty)
			{
				Fail(scope $"{name} {problem}", inst);
				return;
			}
		case .PtrToAddr: CheckPtrToAddr(from, to, inst);
		case .PtrToInt:
			Check!(from.IsPtrOrPtrVector, "PtrToInt source must be pointer", inst);
			Check!(to.IsIntOrIntVector, "PtrToInt result must be integral", inst);
			Check!(sameKind, "PtrToInt type mismatch", inst);
			Check!(SameShape(from, to), "PtrToInt Vector length mismatch", inst);
		case .IntToPtr:
			Check!(from.IsIntOrIntVector, "IntToPtr source must be an integral", inst);
			Check!(to.IsPtrOrPtrVector, "IntToPtr result must be a pointer", inst);
			Check!(sameKind, "IntToPtr type mismatch", inst);
			Check!(SameShape(from, to), "IntToPtr Vector length mismatch", inst);
		case .BitCast: Check!(IsValidBitCast(from, to), "Invalid bitcast", inst);
		case .AddrSpaceCast:
			Check!(from.IsPtrOrPtrVector, "AddrSpaceCast source must be a pointer", inst);
			Check!(to.IsPtrOrPtrVector, "AddrSpaceCast result must be a pointer", inst);
			Check!(from.AddressSpace != to.AddressSpace, "AddrSpaceCast must be between different address spaces", inst);
			Check!(SameShape(from, to), "AddrSpaceCast vector pointer number of elements mismatch", inst);
		default: Runtime.FatalError("unknown opcode in the verifier");
		}
		VisitCommon(inst);
	}

	// Memory

	void CheckAtomicSize(IRType type, Instruction inst)
	{
		let size = mLayout.SizeInBits(type);
		Check!(size >= 8, "atomic memory access' size must be byte-sized", inst);
		Check!((size & (size - 1)) == 0, "atomic memory access' operand must have a power-of-two size", inst);
	}

	void VisitLoadStore(MemoryInst inst)
	{
		let isLoad = inst.mOpcode == .Load;
		let type = inst.AccessType;
		Check!(inst.Pointer.mType.IsPointer, isLoad ? "Load operand must be a pointer." : "Store operand must be a pointer.", inst);
		Check!(inst.mAlign <= cMaxAlign, "huge alignment values are unsupported", inst);
		Check!(type.IsSized, isLoad ? "loading unsized types is not allowed" : "storing unsized types is not allowed", inst);
		if (inst.IsAtomic)
		{
			Check!((inst.mOrdering != (isLoad ? AtomicOrdering.Release : AtomicOrdering.Acquire)) && (inst.mOrdering != .AcquireRelease),
				isLoad ? "Load cannot have Release ordering" : "Store cannot have Acquire ordering", inst);
			let scalar = type.ScalarType;
			Check!(scalar.IsInteger || scalar.IsPointer || scalar.IsFloatingPoint,
				isLoad ? "atomic load operand must have integer, pointer, floating point, or vector type!" :
				"atomic store operand must have integer, pointer, floating point, or vector type!", inst);
			CheckAtomicSize(type, inst);
		}
		else
			Check!(inst.mSyncScope == null, isLoad ? "Non-atomic load cannot have SynchronizationScope specified" :
				"Non-atomic store cannot have SynchronizationScope specified", inst);
		VisitCommon(inst);
	}

	void VisitAtomic(MemoryInst inst)
	{
		let type = inst.GetOperand(1).mType;
		if (inst.mOpcode == .AtomicCmpXchg)
			Check!(type.IsInteger || type.IsPointer, "cmpxchg operand must have integer or pointer type", inst);
		else
		{
			Check!(inst.mOrdering != .Unordered, "atomicrmw instructions cannot be unordered.", inst);
			let operation = inst.mOperation;
			let isFloat = operation.IsFloat;
			let isValid = (operation == .Xchg) ? (type.IsInteger || type.IsFloatingPoint || type.IsPointer) :
				isFloat ? (type.IsFPOrFPVector && !type.IsScalableVector) : type.IsInteger;
			if (!isValid)
			{
				Fail(scope $"atomicrmw {operation.Name} operand must have {(operation == .Xchg) ? "integer or floating point type!" :
					isFloat ? "floating-point or fixed vector of floating-point type!" : "integer type!"}", inst);
				return;
			}
		}
		CheckAtomicSize(type, inst);
		VisitCommon(inst);
	}

	static bool HasParamAttr(CallBase call, int index, AttrKind kind) => GetParamAttr(call, index, kind) != null;

	/// The attribute of an argument, from the call or the function called.
	static IRAttribute GetParamAttr(CallBase call, int index, AttrKind kind)
	{
		let own = call.mAttributes.GetParam(index)?.Get(kind);
		return (own != null) ? own : call.CalledFunction?.mAttributes.GetParam(index)?.Get(kind);
	}

	void VerifySwiftErrorValue(Value value)
	{
		for (let use in value.Uses)
		{
			let user = use.mUser as Instruction;
			Check!((user != null) && ((user.mOpcode == .Load) || (user.mOpcode == .Store) || (user.mOpcode == .Call) || (user.mOpcode == .Invoke)),
				"swifterror value can only be loaded and stored from, or as a swifterror argument!", value);
			Check!((user.mOpcode != .Store) || (user.GetOperand(1) == value), "swifterror value should be the second operand when used by stores", value);
			let call = user as CallBase;
			if (call == null)
				continue;
			for (int i < call.mNumArgs)
			{
				if ((call.GetOperand(i) == value) && !HasParamAttr(call, i, .SwiftError))
				{
					Fail("swifterror value when used in a callsite should be marked with swifterror attribute", value);
					break;
				}
			}
		}
	}

	void VisitAlloca(AllocaInst inst)
	{
		let type = inst.mAllocatedType;
		Check!(type.IsSized, "Cannot allocate unsized type", inst);
		Check!(!ContainsTargetExt(type, scope (target) => !CanBeLocal(target), scope .()), "Alloca has illegal target extension type", inst);
		Check!(inst.GetOperand(0).mType.IsInteger, "Alloca array size must have integer type", inst);
		Check!(inst.mAlign <= cMaxAlign, "huge alignment values are unsupported", inst);
		if (inst.mSwiftError)
		{
			Check!(type.IsPointer, "swifterror alloca must have pointer type", inst);
			Check!(!inst.IsArrayAllocation, "swifterror alloca must not be array allocation", inst);
			VerifySwiftErrorValue(inst);
		}
		if (mTriple.IsAMDGPU)
			Check!(inst.mType.AddressSpace == 5, "alloca on amdgpu must be in addrspace(5)", inst);
		VisitCommon(inst);
	}

	void VisitGetElementPtr(GetElementPtrInst inst)
	{
		let pointer = inst.GetOperand(0).mType;
		let source = inst.mSourceType;
		Check!(pointer.IsPtrOrPtrVector, "GEP base pointer is not a vector or a vector of pointers", inst);
		Check!(source.IsSized, "GEP into unsized type!", inst);
		Check!(!source.IsStruct || !source.IsScalable, "getelementptr cannot target structure that contains scalable vectortype", inst);
		let operands = scope List<Value>();
		for (int i < inst.NumOperands)
		{
			operands.Add(inst.GetOperand(i));
			Check!((i == 0) || operands[i].mType.IsIntOrIntVector, "GEP indexes must be integers", inst);
		}
		Check!(GetElementPtrInst.GetIndexedType(source, operands) != null, "Invalid indices for GEP pointer type!", inst);
		Check!(inst.mType.IsPtrOrPtrVector, "GEP is not of right type for indices!", inst);
		if (inst.mType.IsVector)
		{
			Check!(!pointer.IsVector || SameShape(pointer, inst.mType), "Vector GEP result width doesn't match operand's", inst);
			for (let operand in operands)
				Check!(!operand.mType.IsVector || SameShape(operand.mType, inst.mType), "Invalid GEP index vector width", inst);
		}
		Check!(pointer.AddressSpace == inst.mType.AddressSpace, "GEP address space doesn't match type", inst);
		VisitCommon(inst);
	}

	// Calls

	static bool IsCallable(uint32 convention)
	{
		switch (convention)
		{
		// amdgpu_cs_chain, amdgpu_cs_chain_preserve, amdgpu_gfx_whole_wave, amdgpu_{cs,es,gs,hs,kernel,ls,ps,vs}, spir_kernel
		case 104, 105, 124, 90, 96, 88, 93, 91, 95, 89, 87, 76: return false;
		default: return true;
		}
	}

	/// Looks through address calculations that stay inside the object.
	static Value StripInBoundsOffsets(Value value)
	{
		var current = value;
		while (true)
		{
			let opcode = OpcodeOf(current);
			let flags = (current is Instruction) ? ((Instruction)current).mFlags : (current is ConstantExpr) ? ((ConstantExpr)current).mFlags : InstFlags.None;
			if ((opcode != .BitCast) && (opcode != .AddrSpaceCast) && ((opcode != .GetElementPtr) || !flags.HasFlag(.InBounds)))
				return current;
			current = ((User)current).GetOperand(0);
		}
	}

	void VisitCallBr(CallBase call)
	{
		if (let assembly = call.Callee as InlineAsm)
		{
			Check!(!assembly.mCanThrow, "Unwinding from Callbr is not allowed");
			VerifyInlineAsmCall(call);
		}
		else
		{
			Check!(call.CalledFunction != null, "Callbr: indirect function / invalid signature");
			Check!((call.mBundles == null) || call.mBundles.IsEmpty, "Callbr for intrinsics currently doesn't support operand bundles");
			if (call.CalledFunction.mIntrinsic?.mName == "llvm.amdgcn.kill")
			{
				Check!(call.NumSuccessors == 2, "Callbr amdgcn_kill only supports one indirect dest");
				let first = call.GetSuccessor(1).mFirst;
				Check!((first.mOpcode == .Unreachable) || ((first.mOpcode == .Call) && ((CallBase)first).IntrinsicName.StartsWith("llvm.amdgcn.unreachable")),
					"Callbr amdgcn_kill indirect dest needs to be unreachable");
			}
			else
				Fail("Callbr currently only supports asm-goto and selected intrinsics");
			if (call.CalledFunction.mIntrinsic != null)
				VisitIntrinsicCall(call.CalledFunction.mIntrinsic, call);
		}
		VisitTerminator(call);
	}

	void VerifyInlineAsmCall(CallBase call)
	{
		int argument = 0, labels = 0;
		let constraints = ((InlineAsm)call.Callee).mConstraints;
		if (!constraints.IsEmpty)
		{
			for (let text in constraints.Split(','))
			{
				if (text.StartsWith('!'))
				{
					labels++;
					continue;
				}
				let isOutput = text.StartsWith('=');
				let isIndirect = text.StartsWith('*') || text.StartsWith("=*");
				if (text.StartsWith('~') || (isOutput && !isIndirect))
					continue;
				if (isIndirect)
				{
					Check!(call.GetOperand(argument).mType.IsPointer, "Operand for indirect constraint must have pointer type", call);
					Check!(HasParamAttr(call, argument, .ElementType), "Operand for indirect constraint must have elementtype attribute", call);
				}
				else
					Check!(!HasParamAttr(call, argument, .ElementType), "Elementtype attribute can only be applied for indirect constraints", call);
				argument++;
			}
		}
		if (call.mOpcode == .CallBr)
			Check!(labels == call.NumSuccessors - 1, "Number of label constraints does not match number of callbr dests", call);
		else
			Check!(labels == 0, "Label constraints can only be used with callbr", call);
	}

	static bool Contains(IRAttribute range, BeefLLVM.ADT.APInt value)
	{
		let lower = range.mBounds[0], upper = range.mBounds[1];
		if (lower == upper)
			return lower.IsAllOnes;
		return lower.ULt(upper) ? (lower.ULe(value) && value.ULt(upper)) : (lower.ULe(value) || value.ULt(upper));
	}

	static int CountBundles(CallBase call, StringView tag)
	{
		int count = 0;
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
				count += (bundle.mTag == tag) ? 1 : 0;
		}
		return count;
	}

	/// The first input of the first bundle with the tag, or null.
	static Value GetBundleInput(CallBase call, StringView tag)
	{
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if ((bundle.mTag == tag) && (bundle.mCount > 0))
					return call.GetOperand(bundle.mBegin);
			}
		}
		return null;
	}

	void VisitCallBase(CallBase call)
	{
		let callee = call.Callee;
		let type = call.mFunctionType;
		let attributes = call.mAttributes;
		let count = type.NumParams;
		Check!(callee.mType.IsPointer, "Called function must be a pointer!", call);
		if (type.mVarArg)
			Check!(call.mNumArgs >= count, "Called function requires more parameters than were provided!", call);
		else
			Check!(call.mNumArgs == count, "Incorrect number of arguments passed to called function!", call);
		for (int i < count)
			Check!(call.GetOperand(i).mType == type.GetParam(i), "Call parameter type does not match function signature!", call);
		Check!(FitsParameters(attributes, call.mNumArgs), "Attribute after last parameter!", call);
		let func = StripPointerCasts(callee) as IRFunction;
		let isIntrinsic = (func != null) && func.IsIntrinsic;
		Check!(!isIntrinsic || (func.mValueType == type), "Intrinsic called with incompatible signature", call);
		Check!(IsCallable(call.mCallingConv), "calling convention does not permit calls", call);
		if (!isIntrinsic)
		{
			for (let part in type.mContained)
			{
				if (part.IsSized && (mLayout.ABIAlign(part) > cMaxAlign))
					Fail((@part.Index == 0) ? "Incorrect alignment of return type to called function!" :
						"Incorrect alignment of argument passed to called function!", call);
			}
		}
		Check!(!attributes.HasFn(.Speculatable) || ((func != null) && func.mAttributes.HasFn(.Speculatable)),
			"speculatable attribute may not apply to call sites", call);
		Check!(!attributes.HasFn(.Preallocated) || (call.CalledFunction?.mIntrinsic?.mName == "llvm.call.preallocated.arg"),
			"preallocated as a call site attribute can only be on llvm.call.preallocated.arg");
		VerifyFunctionAttributes(type, attributes, call, isIntrinsic, callee is InlineAsm);
		if ((call.mNumArgs > 0) && (count > 0) && HasParamAttr(call, call.mNumArgs - 1, .InAlloca))
		{
			let alloca = StripInBoundsOffsets(call.GetOperand(count - 1)) as AllocaInst;
			Check!((alloca == null) || alloca.mInAlloca, "inalloca argument for call has mismatched alloca", call);
		}
		for (int i < count)
		{
			let argument = call.GetOperand(i);
			if (HasParamAttr(call, i, .SwiftError))
			{
				if (let alloca = StripInBoundsOffsets(argument) as AllocaInst)
				{
					Check!(alloca.mSwiftError, "swifterror argument for call has mismatched alloca", call);
					continue;
				}
				let parameter = argument as Argument;
				Check!(parameter != null, "swifterror argument should come from an alloca or parameter", call);
				Check!(parameter.mFunc.mAttributes.HasParam(parameter.mIndex, .SwiftError), "swifterror argument for call has mismatched parameter", call);
			}
			Check!(!attributes.HasParam(i, .ImmArg) || ((func != null) && func.mAttributes.HasParam(i, .ImmArg)),
				"immarg may not apply only to call sites", call);
			if (HasParamAttr(call, i, .ImmArg))
			{
				Check!((argument is ConstantInt) || (argument is ConstantFP), "immarg operand has non-immediate parameter", argument);
				let range = GetParamAttr(call, i, .Range);
				let number = argument as ConstantInt;
				if ((range != null) && (number != null) && !Contains(range, number.mValue))
				{
					Fail(scope $"immarg value {number.SExtValue} out of range [{range.mBounds[0].SExtValue}, {range.mBounds[1].SExtValue})", call);
					return;
				}
			}
			if (HasParamAttr(call, i, .Preallocated))
				Check!((CountBundles(call, "preallocated") != 0) != (call.mTailKind == .MustTail),
					"preallocated operand either requires a preallocated bundle or the call to be musttail (but not both)", argument);
		}
		if (type.mVarArg)
		{
			bool sawNest = false, sawReturned = false;
			for (int i < count)
			{
				sawNest |= attributes.HasParam(i, .Nest);
				sawReturned |= attributes.HasParam(i, .Returned);
			}
			for (int i = count; i < call.mNumArgs; i++)
			{
				let attrs = attributes.GetParam(i);
				let argumentType = call.GetOperand(i).mType;
				VerifyParameterAttributes(attrs, argumentType, call);
				if (Has(attrs, .Nest))
				{
					Check!(!sawNest, "More than one parameter has attribute nest!", call);
					sawNest = true;
				}
				if (Has(attrs, .Returned))
				{
					Check!(!sawReturned, "More than one parameter has attribute returned!", call);
					Check!(CanLosslesslyBitCast(argumentType, type.ReturnType), "Incompatible argument and return types for 'returned' attribute", call);
					sawReturned = true;
				}
				Check!(!Has(attrs, .StructRet) || (call.CalledFunction?.mIntrinsic?.mName == "llvm.experimental.gc.statepoint"),
					"Attribute 'sret' cannot be used for vararg call arguments!", call);
				Check!(!Has(attrs, .InAlloca) || (i == call.mNumArgs - 1), "inalloca isn't on the last argument!", call);
			}
		}
		if (!isIntrinsic)
		{
			for (int i < count)
			{
				Check!(!type.GetParam(i).IsMetadata, "Function has metadata parameter but isn't an intrinsic", call);
				Check!(!IsTokenLike(type.GetParam(i)), "Function has token parameter but isn't an intrinsic", call);
			}
		}
		let called = call.CalledFunction;
		if (called == null)
		{
			Check!(!IsTokenLike(type.ReturnType), "Return type cannot be token for indirect call!");
			Check!(type.ReturnType.mKind != .X86AMX, "Return type cannot be x86_amx for indirect call!");
		}
		else if (called.mIntrinsic != null)
			VisitIntrinsicCall(called.mIntrinsic, call);

		if (call.mBundles != null)
		{
			let seen = scope HashSet<StringView>();
			for (let bundle in call.mBundles)
			{
				let isFirst = seen.Add(bundle.mTag);
				let input = (bundle.mCount > 0) ? call.GetOperand(bundle.mBegin) : null;
				switch (bundle.mTag)
				{
				case "deopt": Check!(isFirst, "Multiple deopt operand bundles", call);
				case "gc-transition": Check!(isFirst, "Multiple gc-transition operand bundles", call);
				case "gc-live": Check!(isFirst, "Multiple gc-live operand bundles", call);
				case "funclet":
					Check!(isFirst, "Multiple funclet operand bundles", call);
					Check!(bundle.mCount == 1, "Expected exactly one funclet bundle operand", call);
					Check!(IsFuncletPad(input), "Funclet bundle operands should correspond to a FuncletPadInst", call);
				case "cfguardtarget":
					Check!(isFirst, "Multiple CFGuardTarget operand bundles", call);
					Check!(bundle.mCount == 1, "Expected exactly one cfguardtarget bundle operand", call);
				case "ptrauth":
					Check!(isFirst, "Multiple ptrauth operand bundles", call);
					Check!(bundle.mCount == 2, "Expected exactly two ptrauth bundle operands", call);
					Check!((input is ConstantInt) && input.mType.IsIntegerOf(32), "Ptrauth bundle key operand must be an i32 constant", call);
					Check!(call.GetOperand(bundle.mBegin + 1).mType.IsIntegerOf(64), "Ptrauth bundle discriminator operand must be an i64", call);
				case "kcfi":
					Check!(isFirst, "Multiple kcfi operand bundles", call);
					Check!(bundle.mCount == 1, "Expected exactly one kcfi bundle operand", call);
					Check!((input is ConstantInt) && input.mType.IsIntegerOf(32), "Kcfi bundle operand must be an i32 constant", call);
				case "preallocated":
					Check!(isFirst, "Multiple preallocated operand bundles", call);
					Check!(bundle.mCount == 1, "Expected exactly one preallocated bundle operand", call);
					Check!((input is CallBase) && ((CallBase)input).IntrinsicName == "llvm.call.preallocated.setup",
						"\"preallocated\" argument must be a token from llvm.call.preallocated.setup", call);
				case "clang.arc.attachedcall":
					Check!(isFirst, "Multiple \"clang.arc.attachedcall\" operand bundles", call);
					VerifyAttachedCall(call, bundle);
				default:
				}
			}
		}
		Check!((called == null) || (CountBundles(call, "ptrauth") == 0), "Direct call cannot have a ptrauth bundle", call);
		if ((called != null) && !called.IsInterposable && !called.IsDeclaration && (GetSubprogram(call.Func) != null) && (GetSubprogram(called) != null))
			CheckDI!(call.GetMetadata((.)MDKind.Dbg) != null, "inlinable function call in a function with debug info must have a !dbg location", call);
		if ((callee is InlineAsm) && (call.mOpcode != .CallBr))
			VerifyInlineAsmCall(call);
		mConvergence.VisitCall(call);
		VisitCommon(call);
	}

	void VerifyAttachedCall(CallBase call, OperandBundle bundle)
	{
		let returnType = call.mFunctionType.ReturnType;
		Check!(returnType.IsPointer || (call.HasFnAttr(.NoReturn) && returnType.IsVoid),
			"a call with operand bundle \"clang.arc.attachedcall\" must call a function returning a pointer or a non-returning function that has a void return type", call);
		let func = (bundle.mCount == 1) ? call.GetOperand(bundle.mBegin) as IRFunction : null;
		Check!(func != null, "operand bundle \"clang.arc.attachedcall\" requires one function as an argument", call);
		switch (func.Name)
		{
		case "llvm.objc.retainAutoreleasedReturnValue", "llvm.objc.claimAutoreleasedReturnValue", "llvm.objc.unsafeClaimAutoreleasedReturnValue",
			"objc_retainAutoreleasedReturnValue", "objc_claimAutoreleasedReturnValue", "objc_unsafeClaimAutoreleasedReturnValue":
		default: Fail("invalid function argument", call);
		}
	}

	// musttail

	const AttrKind[?] cABIAttributes = .(.StructRet, .ByVal, .InAlloca, .InReg, .StackAlignment, .SwiftSelf, .SwiftAsync, .SwiftError, .Preallocated, .ByRef);

	/// The attribute if it changes how the argument is passed, else null.
	static IRAttribute GetABIAttribute(AttributeList attributes, int index, AttrKind kind)
	{
		if ((kind == .Alignment) && !attributes.HasParam(index, .ByVal) && !attributes.HasParam(index, .ByRef))
			return null;
		return attributes.GetParam(index)?.Get(kind);
	}

	static bool HaveSameABI(AttributeList a, AttributeList b, int index)
	{
		bool IsSame(AttrKind kind)
		{
			let first = GetABIAttribute(a, index, kind);
			let second = GetABIAttribute(b, index, kind);
			if ((first == null) || (second == null))
				return first == second;
			return (first.mInt == second.mInt) && (first.mType == second.mType);
		}
		for (let kind in cABIAttributes)
		{
			if (!IsSame(kind))
				return false;
		}
		return IsSame(.Alignment);
	}

	void VerifyTailAttributes(AttributeList attributes, int count, StringView place)
	{
		for (int i < count)
		{
			for (let kind in AttrKind[?](.InAlloca, .InReg, .SwiftError, .Preallocated, .ByRef))
			{
				if (attributes.HasParam(i, kind))
				{
					Fail(scope $"{kind.Name} attribute not allowed in {place}");
					break;
				}
			}
		}
	}

	void VerifyMustTail(CallBase call)
	{
		Check!(!(call.Callee is InlineAsm), "cannot use musttail call with inline asm", call);
		let func = call.Func;
		let callerType = func.FunctionType;
		let calleeType = call.mFunctionType;
		Check!(callerType.mVarArg == calleeType.mVarArg, "cannot guarantee tail call due to mismatched varargs", call);
		Check!(callerType.ReturnType == calleeType.ReturnType, "cannot guarantee tail call due to mismatched return types", call);
		Check!(func.mCallingConv == call.mCallingConv, "cannot guarantee tail call due to mismatched calling conv", call);
		Value result = call;
		var next = call.mNext;
		if ((next != null) && (next.mOpcode == .BitCast))
		{
			Check!(next.GetOperand(0) == result, "bitcast following musttail call must use the call", next);
			result = next;
			next = next.mNext;
		}
		Check!((next != null) && (next.mOpcode == .Ret), "musttail call must precede a ret with an optional bitcast", call);
		Check!((next.NumOperands == 0) || (next.GetOperand(0) == result) || (next.GetOperand(0) is UndefValue), "musttail call result must be returned", next);
		const uint32 cSwiftTail = 20;
		if ((call.mCallingConv == cSwiftTail) || (call.mCallingConv == CallingConv.cTail))
		{
			let name = (call.mCallingConv == cSwiftTail) ? "swifttailcc" : "tailcc";
			VerifyTailAttributes(func.mAttributes, callerType.NumParams, scope $"{name} musttail caller");
			VerifyTailAttributes(call.mAttributes, calleeType.NumParams, scope $"{name} musttail callee");
			if (callerType.mVarArg)
				Fail(scope $"cannot guarantee {name} tail call for varargs function");
			return;
		}
		if (call.CalledFunction?.mIntrinsic == null)
		{
			Check!(callerType.NumParams == calleeType.NumParams, "cannot guarantee tail call due to mismatched parameter counts", call);
			for (int i < callerType.NumParams)
				Check!(callerType.GetParam(i) == calleeType.GetParam(i), "cannot guarantee tail call due to mismatched parameter types", call);
		}
		for (int i < callerType.NumParams)
			Check!(HaveSameABI(func.mAttributes, call.mAttributes, i),
				"cannot guarantee tail call due to mismatched ABI impacting function attributes", call);
	}
}
