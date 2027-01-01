// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/FastISel.cpp (debug records)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension FastISel
{
	/// Handles the debug records in front of an instruction, from the last one to the first one like all code here.
	public void HandleDbgInfo(Instruction inst)
	{
		if (!inst.HasDbgRecords)
			return;
		SetLocation(null);
		for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
		{
			let record = inst.mDbgRecords[i];
			FlushLocalValueMap();
			RecomputeInsertPoint();
			if (record.IsLabel)
			{
				Build(TargetOpcode.DBG_LABEL, record.DebugLoc).Add(.Metadata((MDNode)record.mArgs[0]));
				continue;
			}
			let value = (record.Location is DIArgList) ? null : record.LocationValue;
			// Without a place for the value, the record is lost.
			if (!record.IsDeclare)
				LowerDbgValue(value, record.Expression, record.Variable, record.DebugLoc);
			else if (!mFuncInfo.mPreprocessedDeclares.Contains(record))
				LowerDbgDeclare(value, record.Expression, record.Variable, record.DebugLoc);
		}
	}

	void BuildDbgValue(MDNode debugLoc, bool isIndirect, MachineOperand location, MDNode variable, MDNode expression) =>
		mFuncInfo.mBlock.Insert(mMF.CreateDebugValue(debugLoc, isIndirect, location, variable, expression), mFuncInfo.mInsertPoint);

	/// This is patched up later by FinalizeDebugInstrRefs.
	void BuildDbgInstrRef(MDNode debugLoc, Register register, MDNode variable, MDNode expression, bool isIndirect)
	{
		let ops = scope List<uint64>()..Add(DIExpr.cArg)..Add(0);
		if (isIndirect)
			ops.Add(DIExpr.cDeref);
		let inst = Build(TargetOpcode.DBG_INSTR_REF, debugLoc);
		inst.Add(.Metadata(variable));
		inst.Add(.Metadata(DIExpr.Prepend(expression, ops, false)));
		inst.Add(.Use(register));
	}

	bool LowerDbgValue(Value value, MDNode expression, MDNode variable, MDNode debugLoc)
	{
		var expression;
		if ((value == null) || (value is UndefValue))
		{
			// An undef DBG_VALUE terminates any prior location.
			BuildDbgValue(debugLoc, false, .Use(.None), variable, expression);
			return true;
		}
		if (var constant = value as ConstantInt)
		{
			// See if there's an expression to constant-fold.
			expression = DIExpr.ConstantFold(expression, ref constant);
			let isWide = constant.mValue.Width > 64;
			BuildDbgValue(debugLoc, true, isWide ? .CImm(constant) : .Imm((int64)constant.ZExtValue), variable, expression);
			return true;
		}
		if (let constant = value as ConstantFP)
		{
			BuildDbgValue(debugLoc, true, .FPImm(constant), variable, expression);
			return true;
		}
		if ((value is Argument) && DIExpr.IsEntryValue(expression))
		{
			// As per the Verifier, this case is only valid for swift async Args.
			let register = GetRegForValue(value);
			for (let liveIn in mMRI.mLiveIns)
			{
				if ((register != liveIn.mVirtual) && (register != (Register)liveIn.mPhysical))
					continue;
				BuildDbgValue(debugLoc, false, .Use((Register)liveIn.mPhysical), variable, expression);
				return true;
			}
			return false;
		}
		if (let alloca = value as AllocaInst)
		{
			if (mFuncInfo.mStaticAllocaMap.TryGetValue(alloca, let slot))
			{
				BuildDbgValue(debugLoc, false, .Frame(slot), variable, expression);
				return true;
			}
		}
		let register = LookUpRegForValue(value);
		if (!register.IsValid)
			return false;
		// FIXME: This does not handle register-indirect values at offset 0.
		if (mMF.mUseDebugInstrRef)
			BuildDbgInstrRef(debugLoc, register, variable, expression, false);
		else
			BuildDbgValue(debugLoc, false, .Use(register), variable, expression);
		return true;
	}

	bool LowerDbgDeclare(Value address, MDNode expression, MDNode variable, MDNode debugLoc)
	{
		if ((address == null) || (address is UndefValue))
			return false;
		var register = LookUpRegForValue(address);
		// If we have a VLA that has a "use" in a metadata node that's then used here but it has no other uses, then we have a problem: if we assign it a vreg and
		// fast isel later on has to use the selection DAG isel, it will want to copy the value to the vreg. However, there are no uses, which goes counter to what
		// selection DAG isel expects.
		if (!register.IsValid && address.HasUses && (address is Instruction))
		{
			let alloca = address as AllocaInst;
			if ((alloca == null) || !mFuncInfo.mStaticAllocaMap.ContainsKey(alloca))
				register = mFuncInfo.InitializeRegForValue(address);
		}
		// We can't yet handle anything else here because it would require generating code, thus altering codegen because of debug info.
		if (!register.IsValid)
			return false;
		// A dbg.declare describes the address of a source variable.
		if (mMF.mUseDebugInstrRef)
			BuildDbgInstrRef(debugLoc, register, variable, expression, true);
		else
			BuildDbgValue(debugLoc, true, .Use(register), variable, expression);
		return true;
	}
}
