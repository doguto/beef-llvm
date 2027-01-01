// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfDebug.cpp (entries for calls)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Finds what the argument registers of a call hold, going backwards from the call.
class CallSiteParameters
{
	/// An argument whose value follows from a register by an expression.
	struct Param
	{
		public Register mRegister;
		public MDNode mExpression;

		public this(Register register, MDNode expression)
		{
			mRegister = register;
			mExpression = expression;
		}
	}

	/// A register with the arguments that depend on it
	class Forwarding
	{
		public Register mRegister;
		public List<Param> mParams = new .() ~ delete _;
	}

	MachineFunction mFunc;
	TargetRegisterInfo mRegisterInfo;
	MDNode mEmptyExpression;
	List<Forwarding> mWorklist = new .() ~ DeleteContainerAndItems!(_);
	HashSet<int> mClobberedUnits = new .() ~ delete _;
	List<DbgCallSiteParam> mResults;

	/// Owns nothing of results.
	public this(MachineFunction func, List<DbgCallSiteParam> results)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mEmptyExpression = DIExpr.Get(func.mSource.mModule.mContext, .());
		mResults = results;
	}

	static bool HasElements(MDNode expression) => (expression.mFields != null) && !expression.mFields.IsEmpty;

	static MDNode Combine(MDNode original, MDNode addition)
	{
		let elements = DIExpr.GetElements(addition, .. scope .());
		// Avoid multiple DW_OP_stack_values.
		if (DIExpr.IsImplicit(original) && DIExpr.IsImplicit(addition))
			elements.RemoveAll(scope (element) => element == DIExpr.cStackValue);
		return elements.IsEmpty ? original : DIExpr.Append(original, elements);
	}

	/// Adds results for parameters. expression may be null.
	void Finish(DbgValueLocEntry value, MDNode expression, List<Param> described)
	{
		for (let param in described)
		{
			let shouldCombine = (expression != null) && HasElements(param.mExpression);
			// Entry values cannot be combined with other expressions.
			if (shouldCombine && DIExpr.IsEntryValue(expression))
				continue;
			let combined = shouldCombine ? Combine(expression, param.mExpression) : expression;
			mResults.Add(new .(param.mRegister, new .(combined, value)));
		}
	}

	static Forwarding Find(List<Forwarding> worklist, Register register)
	{
		for (let entry in worklist)
		{
			if (entry.mRegister == register)
				return entry;
		}
		return null;
	}

	static void Add(List<Forwarding> worklist, Register register, MDNode expression, List<Param> added)
	{
		var entry = Find(worklist, register);
		if (entry == null)
		{
			entry = new .() { mRegister = register };
			worklist.Add(entry);
		}
		for (let param in added)
			entry.mParams.Add(.(param.mRegister, Combine(expression, param.mExpression)));
	}

	bool IsClobbered(Register register)
	{
		if (!register.IsPhysical)
			return false;
		for (let unit in mRegisterInfo.GetUnits(register.Physical))
		{
			if (mClobberedUnits.Contains(unit.mUnit))
				return true;
		}
		return false;
	}

	void Interpret(MachineInstr inst)
	{
		let clobbered = scope List<int>();
		let defs = scope List<Forwarding>();
		if (!inst.IsDebugInstr)
		{
			for (int i < inst.NumOperands)
			{
				let operand = inst[i];
				if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsPhysical)
					continue;
				for (let entry in mWorklist)
				{
					if (mRegisterInfo.Overlap(entry.mRegister.Physical, operand.Reg.Physical) && !defs.Contains(entry))
						defs.Add(entry);
				}
				for (let unit in mRegisterInfo.GetUnits(operand.Reg.Physical))
					clobbered.Add(unit.mUnit);
			}
		}
		// Registers that become forwarding ones are kept apart until the instruction has been handled, since it may define them too.
		let added = scope List<Forwarding>();
		defer { ClearAndDeleteItems!(added); }
		for (let entry in defs)
		{
			if (!mFunc.mInstrInfo.DescribeLoadedValue(inst, entry.mRegister, let operand, let expression))
				continue;
			if (operand.IsImm)
				Finish(.(operand.Imm), expression, entry.mParams);
			else if (operand.IsReg)
			{
				let source = operand.Reg;
				let isStackOrFrame = source.IsPhysical && ((source.Physical == mFunc.mFrameLowering.InitialCFARegister) ||
					(source.Physical == mRegisterInfo.GetFrameRegister(mFunc)));
				if (!IsClobbered(source) && (isStackOrFrame || (source.IsPhysical && mRegisterInfo.IsCalleeSavedPhysReg(source.Physical, mFunc))))
					Finish(.(MachineLocation(source, isStackOrFrame)), expression, entry.mParams);
				else
					Add(added, source, expression, entry.mParams);
			}
		}
		for (let entry in defs)
		{
			mWorklist.Remove(entry);
			delete entry;
		}
		for (let unit in clobbered)
			mClobberedUnits.Add(unit);
		for (let entry in added)
			Add(mWorklist, entry.mRegister, mEmptyExpression, entry.mParams);
	}

	public void Collect(MachineInstr call)
	{
		// There is no information for the call instruction.
		if (!mFunc.mCallSites.TryGetValue(call, let info))
			return;
		for (let argument in info.mArgRegs)
			mWorklist.Add(new .() { mRegister = argument.register, mParams = { new List<Param>()..Add(.(argument.register, mEmptyExpression)) } });
		// Do not emit anything for undef forwarding registers.
		for (int i < call.NumOperands)
		{
			let operand = call[i];
			if (!operand.IsReg || operand.IsDef || !operand.IsUndef)
				continue;
			if (let entry = Find(mWorklist, operand.Reg))
			{
				mWorklist.Remove(entry);
				delete entry;
			}
		}
		for (var inst = call.mPrev; inst != null; inst = inst.mPrev)
		{
			// Another call, or everything is known.
			if (inst.IsCall || mWorklist.IsEmpty)
				return;
			if (inst.NumOperands != 0)
				Interpret(inst);
		}
		// What is left in the first block has not changed since the entry.
		if (call.mParent != mFunc.FirstBlock)
			return;
		let expression = DIExpr.Get(mEmptyExpression.mContext, scope uint64[](DIExpr.cEntryValue, 1));
		for (let entry in mWorklist)
			Finish(.(MachineLocation(entry.mRegister)), expression, entry.mParams);
	}
}

extension DwarfDebug
{
	void ConstructCallSiteEntries(MDNode subprogram, DwarfCompileUnit unit, DIE scopeDie, MachineFunction func)
	{
		// Add a call site-related attribute (DWARF5, Sec. 3.3.1.3). Do this only if the subprogram is required to have one.
		if (!subprogram.HasFlag(DIFlags.cAllCallsDescribed) || !subprogram.IsDefinition)
			return;
		// Use DW_AT_call_all_calls to express that call site entries are present for both tail and non-tail calls. Don't use
		// DW_AT_call_all_source_calls because one of its requirements is not met: call site entries for optimized-out calls are elided.
		unit.AddFlag(scopeDie, unit.GetDwarf5OrGNUAttribute(BeefLLVM.BinaryFormat.Dwarf.DW_AT_call_all_calls));
		let instrInfo = func.mInstrInfo;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				// Skip instructions which aren't calls. Both calls and tail-calling jump instructions are classified correctly here. Those of the frame
				// setup are not interesting to the user.
				if (!inst.IsCandidateForAdditionalCallInfo(.Any) || inst.mFlags.HasFlag(.FrameSetup))
					continue;
				let heapAllocMarker = inst.HeapAllocMarker;
				let allocatedType = ((heapAllocMarker != null) && heapAllocMarker.IsType) ? heapAllocMarker : null;
				// If this is a direct call, find the callee's subprogram. In the case of an indirect call find the register or memory location that holds
				// the callee address.
				let callee = instrInfo.GetCalleeOperand(inst);
				MachineLocation target = .(.None);
				int64 offset = 0;
				MDNode calleeSubprogram = null;
				IRFunction calleeFunc = null;
				if (callee.IsReg && callee.Reg.IsPhysical)
				{
					if (instrInfo.GetMemOperandWithOffset(inst, let baseOperand, out offset) && baseOperand.IsReg)
						target = .(baseOperand.Reg, true);
					if (!target.mIsIndirect)
						target = .(callee.Reg);
				}
				else if (callee.mKind == .Global)
				{
					calleeFunc = callee.Global as IRFunction;
					calleeSubprogram = calleeFunc?.Subprogram;
				}
				// Omit DIE if we can't tell where the call goes *and* we don't want to add metadata to it.
				if ((calleeSubprogram == null) && !target.mRegister.IsValid && (allocatedType == null))
					continue;
				let isTail = instrInfo.IsTailCall(inst);
				// For non-tail calls, the return PC is needed to disambiguate paths in the call graph which could lead to some target function. For tail
				// calls, no return PC information is needed, unless tuning for GDB in DWARF4 mode in which case we fake a return PC for compatibility.
				let returnLabel = (!isTail || unit.UseGNUAnalogForDwarf5Feature) ? GetLabelAfterInsn(inst) : null;
				// For tail calls, it's necessary to record the address of the branch instruction so that the debugger can show where the tail call
				// occurred.
				let callLabel = isTail ? GetLabelBeforeInsn(inst) : null;
				let die = unit.ConstructCallSiteEntryDIE(scopeDie, calleeSubprogram, calleeFunc, isTail, returnLabel, callLabel, target, offset,
					allocatedType);
				if (mEmitEntryValues)
				{
					let parameters = scope List<DbgCallSiteParam>();
					defer { ClearAndDeleteItems!(parameters); }
					scope CallSiteParameters(func, parameters).Collect(inst);
					unit.ConstructCallSiteParameterDIEs(die, parameters);
				}
			}
		}
	}
}
