// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/RegisterUsageInfo.cpp, RegUsageInfoCollector.cpp and RegUsageInfoPropagate.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Which registers each function of a module really changes, for register allocation across functions. Functions must be compiled after what
/// they call.
class RegisterUsageInfo
{
	/// Set once a function is there
	TargetRegisterInfo mRegisterInfo;
	/// Register masks
	Dictionary<IRFunction, uint8[]> mMasks = new .() ~ DeleteDictionaryAndValues!(_);

	/// Prints what each function changes, in the order of their names. (-print-regusage)
	public void Print()
	{
		let functions = scope List<IRFunction>();
		for (let func in mMasks.Keys)
			functions.Add(func);
		functions.Sort(scope (a, b) => a.Name <=> b.Name);
		let text = scope String();
		for (let func in functions)
		{
			let registers = mRegisterInfo;
			let mask = mMasks[func];
			text.Append(func.Name, " Clobbered Registers: ");
			for (int register = 1; register < registers.NumRegisters; register++)
			{
				if (MachineOperand.Clobbers(&mask[0], (.)register))
				{
					registers.PrintRegister((.)register, text);
					text.Append(' ');
				}
			}
			text.Append('\n');
		}
		Console.Error.Write(text);
	}

	/// Notes what a finished function changes. (RegUsageInfoCollector)
	public static void Collect(MachineFunction func, MachinePassManager manager)
	{
		let usage = func.TargetMachine.mRegisterUsage;
		// If there are no callers, nobody asks.
		if ((usage == null) || !func.mSource.HasUses)
			return;
		let registers = func.mRegisterInfo;
		usage.mRegisterInfo = registers;
		let mask = new uint8[registers.MaskSize];
		Internal.MemSet(&mask[0], 0xFF, mask.Count);
		void SetDefined(MCRegister register) => mask[register / 8] &= (.)~(1 << (register % 8));

		let saved = scope BitVector();
		saved.Resize(registers.NumRegisters);
		if (func.mFrame.mIsCalleeSavedValid)
		{
			for (let info in func.mFrame.mCalleeSaved)
				saved.Add(info.mRegister);
			for (let register in registers.GetCalleeSavedRegs(func))
			{
				if (!saved[register])
					continue;
				for (let part in registers.SubRegs(register))
					saved.Add(part);
			}
		}

		// Masks never contain "no register".
		SetDefined(0);
		for (MCRegister register = 1; register < registers.NumRegisters; register++)
		{
			// Don't count registers that are saved and restored.
			if (saved[register])
				continue;
			if (!func.mRegInfo.Defs(register).IsEmpty)
			{
				// With all of its aliases that are not saved
				for (let alias in registers.Aliases(register))
				{
					if (!saved[alias])
						SetDefined(alias);
				}
				continue;
			}
			// What a mask clobbers contains all aliases already.
			if (func.mRegInfo.mUsedPhysRegMask[register])
				SetDefined(register);
		}
		if (usage.mMasks.TryAdd(func.mSource, ?, var place))
			*place = mask;
		else
		{
			delete *place;
			*place = mask;
		}
	}

	/// The first function that an operand names
	static IRFunction GetCallee(MachineInstr call)
	{
		for (let operand in ref call.mOperands)
		{
			if (operand.IsGlobal)
				return operand.Global as IRFunction;
			if (operand.IsExternalSymbol)
				return call.mParent.mFunc.mSource.mModule.GetNamed(operand.SymbolName) as IRFunction;
		}
		return null;
	}

	/// Replaces the masks of calls to functions that are compiled already. (RegUsageInfoPropagation)
	public static void Propagate(MachineFunction func, MachinePassManager manager)
	{
		let usage = func.TargetMachine.mRegisterUsage;
		if ((usage == null) || (!func.mFrame.mHasCalls && !func.mFrame.mHasTailCall))
			return;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.IsCall)
					continue;
				let callee = GetCallee(inst);
				if ((callee == null) || !callee.IsDefinitionExact)
					continue;
				if (!usage.mMasks.TryGetValue(callee, let mask))
					continue;
				for (var operand in ref inst.mOperands)
				{
					if (operand.IsRegMask)
						operand = MachineOperand.RegisterMask(&mask[0]);
				}
			}
		}
	}

	/// Whether callers can save the registers that callees usually save. (TargetFrameLowering::isSafeForNoCSROpt)
	public static bool IsSafeWithoutSaving(IRFunction func)
	{
		if (!func.mLinkage.IsLocal || func.HasAddressTaken || !func.HasFnAttribute(.NoRecurse))
			return false;
		for (let user in func.Users)
		{
			if (let call = user as CallBase)
			{
				if (call.IsTailCall)
					return false;
			}
		}
		return true;
	}
}
