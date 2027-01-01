// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGISel.cpp (debug records)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension SelectionDAGISel
{
	/// If a declaration says where the variable was on entry, puts the register into the table of variables.
	bool ProcessIfEntryValueDbgDeclare(Value value, MDNode expression, MDNode variable, MDNode debugLoc)
	{
		Register register = .None;
		if (!DIExpr.IsEntryValue(expression) || !(value is Argument) || !mFuncInfo.mValueMap.TryGetValue(value, out register))
			return false;
		// Find the corresponding livein physical register to this argument.
		for (let liveIn in mMF.mRegInfo.mLiveIns)
		{
			if (liveIn.mVirtual != register)
				continue;
			// Append an op deref to account for the fact that this is a dbg_declare.
			mMF.mVariables.Add(.() { mVariable = variable, mExpression = DIExpr.Append(expression, scope List<uint64>()..Add(DIExpr.cDeref)), mLocation = debugLoc,
				mRegister = liveIn.mPhysical });
			return true;
		}
		return false;
	}

	/// Puts a variable into the table of those that live in a stack slot all the time. Fails for others.
	bool ProcessDbgDeclare(Value value, MDNode expression, MDNode variable, MDNode debugLoc)
	{
		if (value == null)
			return false;
		if (ProcessIfEntryValueDbgDeclare(value, expression, variable, debugLoc))
			return true;
		if (!value.mType.IsPointer)
			return false;
		// Look through casts and constant offset GEPs. These mostly come from inalloca.
		let layout = mMF.DataLayout;
		var offset = APInt.Zero(layout.IndexBits(value.mType.AddressSpace));
		let address = value.StripAndAccumulateConstantOffsets(layout, ref offset, false);
		// Check if the variable is a static alloca or a byval or inalloca argument passed in memory. If it is not, then we will ignore this intrinsic and handle this
		// during isel like dbg.value.
		int slot;
		if (let alloca = address as AllocaInst)
		{
			if (!mFuncInfo.mStaticAllocaMap.TryGetValue(alloca, out slot))
				return false;
		}
		else if (let arg = address as Argument)
		{
			let index = mFuncInfo.GetArgumentFrameIndex(arg);
			if (!index.HasValue)
				return false;
			slot = index.Value;
		}
		else
			return false;
		mMF.mVariables.Add(.() { mVariable = variable, mExpression = offset.IsZero ? expression : DIExpr.PrependOffset(expression, (int64)offset.ZExtValue),
			mLocation = debugLoc, mIsInStackSlot = true, mSlot = (.)slot });
		return true;
	}

	/// Collect llvm.dbg.declare information. This is done after argument lowering in case the declarations refer to arguments.
	void ProcessDbgDeclares()
	{
		mFuncInfo.mVarLocs = AssignmentTrackingAnalysis.Run(mMF.mSource, mMF.mUseDebugInstrRef);
		if (let tracked = mFuncInfo.mVarLocs)
		{
			for (let location in tracked.mSingleLocations)
			{
				let values = location.GetValues(.. scope .());
				ProcessDbgDeclare(values.IsEmpty ? null : values[0], location.mExpression, tracked.GetVariable(location.mVariable).mVariable, location.mDebugLoc);
			}
			return;
		}
		for (let block in mMF.mSource.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.HasDbgRecords)
					continue;
				for (let record in inst.mDbgRecords)
				{
					if (record.IsDeclare && ProcessDbgDeclare(record.LocationValue, record.Expression, record.Variable, record.DebugLoc))
						mFuncInfo.mPreprocessedDeclares.Add(record);
				}
			}
		}
	}

	/// Insert DBG_VALUE instructions for function arguments to the entry block.
	void InsertArgDbgValues()
	{
		let values = mFuncInfo.mArgDbgValues;
		let entry = mMF.FirstBlock;
		let registers = mMF.mRegInfo;
		for (int i = values.Count - 1; i >= 0; i--)
		{
			let inst = values[i];
			let location = ref inst[inst.DebugOperandRange.first];
			let register = location.IsFrameIndex ? mMF.mRegisterInfo.GetFrameRegister(mMF) : location.Reg;
			if (register.IsPhysical)
				entry.Insert(inst, entry.mFirst);
			else
			{
				let def = registers.GetVirtualDef(register);
				if (def == null)
				{
					// The register is dead.
					delete inst;
					continue;
				}
				// FIXME: VR def may not be in entry block.
				def.mParent.InsertAfter(inst, def);
			}
			// Don't try and extend through copies in instruction referencing mode.
			if (mMF.mUseDebugInstrRef || !register.IsPhysical)
				continue;
			// If Reg is live-in then update debug info to track its copy in a vreg.
			let copy = registers.GetLiveInVirtual(register.Physical);
			if (!copy.IsValid)
				continue;
			let def = registers.GetVirtualDef(copy);
			let variable = (MDNode)inst.DebugVariable.Metadata, expression = (MDNode)inst.DebugExpression.Metadata;
			let isIndirect = inst.IsIndirectDebugValue;
			// Def is never a terminator here, so it is ok to increment InsertPos.
			entry.InsertAfter(mMF.CreateDebugValue(inst.mDebugLoc, isIndirect, .Use(copy), variable, expression), def);
			// If this vreg is directly copied into an exported register then that COPY instructions also need DBG_VALUE, if it is the only user of it.
			MachineInstr copyUse = null;
			for (let user in registers.UseInstructions(copy))
			{
				if (user.IsDebugValue)
					continue;
				if (user.IsCopy && (copyUse == null) && (user.mParent == entry))
				{
					copyUse = user;
					continue;
				}
				// Otherwise this is another use or second copy use.
				copyUse = null;
				break;
			}
			if ((copyUse == null) || (mMF.mRegisterInfo.GetRegSizeInBits(copy, registers) != mMF.mRegisterInfo.GetRegSizeInBits(copyUse[0].Reg, registers)))
				continue;
			// Use the debug location of the argument, which describes where the variable was declared, rather than whatever is attached to the copy.
			entry.InsertAfter(mMF.CreateDebugValue(inst.mDebugLoc, isIndirect, .Use(copyUse[0].Reg), variable, expression), copyUse);
		}
		values.Clear();
	}
}
