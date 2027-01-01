// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/InstrEmitter.cpp (debug values)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension InstrEmitter
{
	public bool HasRegister(SDValue value) => mRegisters.ContainsKey(value);

	/// A machine instruction for a debug value. It is not in the block yet.
	public MachineInstr EmitDbgValue(SDDbgValue value)
	{
		value.mIsEmitted = true;
		// An invalidated SDNode must generate an undef DBG_VALUE: although the original value is no longer computed, earlier DBG_VALUEs live ranges must not leak
		// into later code.
		if (value.mIsInvalidated)
			return EmitDbgNoLocation(value);
		// Attempt to produce a DBG_INSTR_REF if we've been asked to.
		if (mMF.mUseDebugInstrRef)
			return EmitDbgInstrRef(value);
		return EmitDbgWithoutRef(value);
	}

	MachineInstr EmitDbgWithoutRef(SDDbgValue value) => value.mIsVariadic ? EmitDbgValueList(value) : EmitDbgValueFromSingleOp(value);

	static MachineOperand GetConstantOperand(Value constant)
	{
		if (let integer = constant as ConstantInt)
		{
			let width = integer.mValue.Width;
			if (width > 64)
				return .CImm(integer);
			return .Imm((width == 1) ? (int64)integer.ZExtValue : integer.mValue.SExtValue);
		}
		if (let float = constant as ConstantFP)
			return .FPImm(float);
		// Note: This assumes that all nullptr constants are zero-valued.
		if (constant is ConstantPointerNull)
			return .Imm(0);
		// Undef or unhandled value type, so return an undef operand.
		return .Use(.None);
	}

	void AddDbgValueLocations(MachineInstr inst, List<SDDbgOperand> locations)
	{
		for (let location in locations)
		{
			switch (location.mKind)
			{
			case .FrameIndex: inst.Frame(location.mFrameIndex);
			case .Register: inst.Use(location.mRegister);
			case .Constant: inst.Add(GetConstantOperand(location.mConstant));
			case .Node:
				// It's possible we replaced this SDNode with other(s) and therefore didn't generate code for it. It's better to catch these cases where they happen
				// and transfer the debug info, but trying to guarantee that in all cases would be very fragile; this is a safeguard for any that were missed.
				if (HasRegister(location.mValue))
					AddOperand(inst, location.mValue, inst.NumOperands, inst.mDesc, false, false);
				else
					inst.Use(.None);
			}
		}
	}

	MachineInstr EmitDbgInstrRef(SDDbgValue value)
	{
		// If this variable location does not depend on any instructions or contains any stack locations, produce it as a standard debug value instead.
		bool hasOnlyConstants = true;
		for (let location in value.mLocations)
		{
			if (location.mKind == .FrameIndex)
				return EmitDbgWithoutRef(value);
			hasOnlyConstants &= location.mKind == .Constant;
		}
		if (hasOnlyConstants)
			return EmitDbgWithoutRef(value);
		var expression = value.mExpression;
		// Immediately fold any indirectness from the LLVM-IR intrinsic into the expression:
		if (value.mIsIndirect)
			expression = DIExpr.Append(expression, scope List<uint64>()..Add(DIExpr.cDeref));
		// If this is not already a variadic expression, it must be modified to become one.
		if (!value.mIsVariadic)
			expression = DIExpr.ConvertToVariadic(expression);

		let operands = scope List<MachineOperand>();
		for (let location in value.mLocations)
		{
			if (location.mKind == .Constant)
			{
				operands.Add(GetConstantOperand(location.mConstant));
				continue;
			}
			Register register;
			if (location.mKind == .Register)
				register = location.mRegister;
			else
			{
				// No VReg -> produce a DBG_VALUE $noreg instead.
				if (!HasRegister(location.mValue))
					return EmitDbgNoLocation(value);
				register = GetRegister(location.mValue);
			}
			// It may not be immediately possible to identify the MachineInstr that defines a VReg, it can depend for example on the order blocks are emitted in.
			// When this happens, or when further analysis is needed later, produce an instruction like this:
			//
			//    DBG_INSTR_REF !123, !456, %0:gr64
			//
			// i.e., point the instruction at the vreg, and patch it up later in MachineFunction.FinalizeDebugInstrRefs.
			// Avoid copy like instructions: they don't define values, only move them.
			let def = mRegInfo.GetUniqueDef(register);
			if ((def == null) || def.IsCopyLike || mTII.IsCopyInstr(def))
			{
				operands.Add(.Use(register));
				continue;
			}
			// Find the operand number which defines the specified VReg.
			int index = 0;
			while (!(def[index].IsReg && def[index].IsDef && (def[index].Reg == register)))
				index++;
			// Make the DBG_INSTR_REF refer to that instruction, and that operand.
			operands.Add(.DbgInstrRef(mMF.GetDebugInstrNum(def), index));
		}
		let inst = Build(TargetOpcode.DBG_INSTR_REF, value.mDebugLoc);
		inst.Add(.Metadata(value.mVariable));
		inst.Add(.Metadata(expression));
		for (let operand in operands)
			inst.Add(operand);
		return inst;
	}

	MachineInstr EmitDbgNoLocation(SDDbgValue value) =>
		mMF.CreateDebugValue(value.mDebugLoc, false, .Use(.None), value.mVariable, DIExpr.ConvertToUndef(value.mExpression));

	MachineInstr EmitDbgValueList(SDDbgValue value)
	{
		// DBG_VALUE_LIST := "DBG_VALUE_LIST" var, expression, loc (, loc)*
		let inst = Build(TargetOpcode.DBG_VALUE_LIST, value.mDebugLoc);
		inst.Add(.Metadata(value.mVariable));
		inst.Add(.Metadata(value.mExpression));
		AddDbgValueLocations(inst, value.mLocations);
		return inst;
	}

	MachineInstr EmitDbgValueFromSingleOp(SDDbgValue value)
	{
		var expression = value.mExpression;
		let locations = scope List<SDDbgOperand>(value.mLocations);
		// See about constant-folding the expression.
		if (locations[0].mKind == .Constant)
		{
			if (var constant = locations[0].mConstant as ConstantInt)
			{
				expression = DIExpr.ConstantFold(expression, ref constant);
				locations[0] = SDDbgOperand(constant);
			}
		}
		// DBG_VALUE := "DBG_VALUE" loc, isIndirect, var, expr
		let inst = Build(TargetOpcode.DBG_VALUE, value.mDebugLoc);
		AddDbgValueLocations(inst, locations);
		if (value.mIsIndirect)
			inst.Imm(0);
		else
			inst.Use(.None);
		inst.Add(.Metadata(value.mVariable));
		inst.Add(.Metadata(expression));
		return inst;
	}

	public MachineInstr EmitDbgLabel(SDDbgLabel label)
	{
		let inst = Build(TargetOpcode.DBG_LABEL, label.mDebugLoc);
		inst.Add(.Metadata(label.mLabel));
		return inst;
	}
}
