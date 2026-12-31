// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/FastISel.cpp: selectStackmap, selectPatchpoint
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension FastISel
{
	bool AddStackMapLiveVars(CallBase call, int start, List<MachineOperand> operands)
	{
		for (int i = start; i < call.mNumArgs; i++)
		{
			let value = (Value)call.GetOperand(i);
			// Check for constants and encode them with a StackMaps::ConstantOp prefix.
			if (let constant = value as ConstantInt)
			{
				operands.Add(.Imm(StackMaps.cConstantOp));
				operands.Add(.Imm(constant.mValue.SExtValue));
			}
			else if (value is ConstantPointerNull)
			{
				operands.Add(.Imm(StackMaps.cConstantOp));
				operands.Add(.Imm(0));
			}
			else if (let alloca = value as AllocaInst)
			{
				// Values coming from a stack location also require a special encoding, but that is added later on by the target specific frame index elimination
				// implementation.
				if (!mFuncInfo.mStaticAllocaMap.TryGetValue(alloca, let index))
					return false;
				operands.Add(.Frame(index));
			}
			else
			{
				let register = GetRegForValue(value);
				if (!register.IsValid)
					return false;
				operands.Add(.Use(register));
			}
		}
		return true;
	}

	/// Registers that code patched in may use, as implicit def and early clobber.
	void AddScratchRegisters(uint32 convention, MachineInstr inst)
	{
		for (let register in mTLI.GetScratchRegisters(convention))
			inst.Reg(register, .Define | .Implicit | .EarlyClobber);
	}

	/// The stackmap intrinsic only records the live variables (the arguments passed to it) and emits NOPS (if requested). Unlike the patchpoint intrinsic, this won't
	/// be lowered to a function call. This means we don't have to worry about calling conventions and target-specific lowering code. Instead we perform the call
	/// lowering right here: CALLSEQ_START(0, 0...), STACKMAP(id, nbytes, ...), CALLSEQ_END(0, 0)
	bool SelectStackmap(CallBase call)
	{
		let operands = scope List<MachineOperand>();
		for (let i in int[?](StackMapOpers.cID, StackMapOpers.cShadowBytes))
			operands.Add(.Imm((int64)((ConstantInt)call.GetOperand(i)).mValue.ZExtValue));
		if (!AddStackMapLiveVars(call, StackMapOpers.cVariables, operands))
			return false;
		let start = Build(mTII.mCallFrameSetupOpcode);
		for (int i < start.mDesc.NumOperands)
			start.Imm(0);
		let inst = Build(TargetOpcode.STACKMAP);
		for (let operand in operands)
			inst.Add(operand);
		AddScratchRegisters(call.mCallingConv, inst);
		Build(mTII.mCallFrameDestroyOpcode).Imm(0).Imm(0);
		mMF.mFrame.mHasStackMap = true;
		return true;
	}

	/// <ty> @llvm.experimental.patchpoint.<ty>(i64 <id>, i32 <numBytes>, i8* <target>, i32 <numArgs>, [Args...], [live variables...])
	bool SelectPatchpoint(CallBase call)
	{
		let isAnyReg = call.mCallingConv == CallingConv.cAnyReg;
		let hasDef = !call.mType.IsVoid;
		let callee = ((Value)call.GetOperand(PatchPointOpers.cTarget)).StripPointerCasts();
		// Check if we can lower the return type when using anyregcc.
		EVT resultType = default;
		if (isAnyReg && hasDef)
		{
			resultType = mTLI.GetValueType(mDL, call.mType, true);
			if (!resultType.IsSimple || (resultType == MVT.Other))
				return false;
		}
		// Get the real number of arguments participating in the call <numArgs>
		let numArgs = (int)((ConstantInt)call.GetOperand(PatchPointOpers.cArgCount)).mValue.ZExtValue;
		// Skip the four meta args: <id>, <numNopBytes>, <target>, <numArgs>
		let numMeta = PatchPointOpers.cCallConv;
		Runtime.Assert(call.mNumArgs >= numMeta + numArgs, "Not enough arguments provided to the patchpoint intrinsic");

		// For AnyRegCC the arguments are lowered later on manually.
		let info = scope CallInfo();
		info.mIsPatchPoint = true;
		if (!isAnyReg)
		{
			for (int i = numMeta; i < numMeta + numArgs; i++)
			{
				let value = (Value)call.GetOperand(i);
				var entry = ArgListEntry(default, value.mType, value);
				entry.SetAttributes(call, i);
				info.mArgs.Add(entry);
			}
		}
		info.mRetType = isAnyReg ? Context.VoidType : call.mType;
		info.mCallConv = call.mCallingConv;
		info.mCallee = callee;
		info.mNumFixedArgs = info.mArgs.Count;
		if (!LowerCallTo(info))
			return false;

		let operands = scope List<MachineOperand>();
		// Add an explicit result reg if we use the anyreg calling convention.
		if (isAnyReg && hasDef)
		{
			info.mResultReg = CreateResultReg(mTLI.GetRegClassFor(resultType.Simple));
			info.mNumResultRegs = 1;
			operands.Add(.Def(info.mResultReg));
		}
		for (let i in int[?](PatchPointOpers.cID, PatchPointOpers.cBytes))
			operands.Add(.Imm((int64)((ConstantInt)call.GetOperand(i)).mValue.ZExtValue));
		// Add the call target.
		if (let global = callee as GlobalValue)
			operands.Add(.Global(global, 0));
		else if (callee is ConstantPointerNull)
			operands.Add(.Imm(0));
		else
		{
			Value address = null;
			if (let inst = callee as Instruction)
				address = (inst.mOpcode == .IntToPtr) ? (Value)inst.GetOperand(0) : null;
			else if (let expr = callee as ConstantExpr)
				address = (expr.mOpcode == .IntToPtr) ? (Value)expr.GetOperand(0) : null;
			if (let constant = address as ConstantInt)
				operands.Add(.Imm((int64)constant.mValue.ZExtValue));
			else
				CodeGenError.Fatal("Unsupported callee address.");
		}
		// Adjust <numArgs> to account for any arguments that have been passed on the stack instead.
		operands.Add(.Imm(isAnyReg ? numArgs : info.mOutRegs.Count));
		operands.Add(.Imm(call.mCallingConv));
		// Add the arguments we omitted previously. The register allocator should place these in any free register.
		if (isAnyReg)
		{
			for (int i = numMeta; i < numMeta + numArgs; i++)
			{
				let register = GetRegForValue(call.GetOperand(i));
				if (!register.IsValid)
					return false;
				operands.Add(.Use(register));
			}
		}
		// Push the arguments from the call instruction.
		for (let register in info.mOutRegs)
			operands.Add(.Use(register));
		// Push live variables for the stack map.
		if (!AddStackMapLiveVars(call, numMeta + numArgs, operands))
			return false;
		operands.Add(.RegisterMask(mTRI.GetCallPreservedMask(mMF, call.mCallingConv)));

		// Insert the patchpoint instruction before the call generated by the target.
		let inst = mMF.Build(info.mInst.mParent, info.mInst, TargetOpcode.PATCHPOINT, mDebugLoc);
		if (mPCSections != null)
			inst.PCSections = mPCSections;
		for (let operand in operands)
			inst.Add(operand);
		AddScratchRegisters(call.mCallingConv, inst);
		// Add implicit defs (return values).
		for (let register in info.mInRegs)
			inst.Reg(register, .Define | .Implicit);
		inst.SetPhysRegsDeadExcept(info.mInRegs, mTRI);
		// Delete the original call instruction.
		info.mInst.Erase();
		mMF.mFrame.mHasPatchPoint = true;
		if (info.mNumResultRegs != 0)
			UpdateValueMap(call, info.mResultReg, info.mNumResultRegs);
		return true;
	}
}
