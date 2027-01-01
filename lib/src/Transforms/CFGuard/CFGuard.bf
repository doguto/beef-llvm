// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/CFGuard/CFGuard.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms;

/// Adds Control Flow Guard (CFG) checks on indirect function calls/invokes. These checks ensure that the target address corresponds to the start of an
/// address-taken function. X86_64 targets use the dispatch mechanism: the call goes to a function that checks the target and jumps to it. X86, ARM, and AArch64
/// targets call a function that checks the target before the call itself.
class CFGuardPass : FunctionPass
{
	const String cCheckName = "__guard_check_icall_fptr";
	const String cDispatchName = "__guard_dispatch_icall_fptr";

	bool mDispatches;

	public this(bool dispatches)
	{
		mDispatches = dispatches;
	}

	public override bool IsRequired => true;

	/// Only add checks if the module has the cfguard=2 flag.
	static bool IsEnabled(Module module)
	{
		let flag = module.GetModuleFlag("cfguard") as ConstantInt;
		return (flag != null) && (flag.ZExtValue == 2);
	}

	/// Declares the variable with the address of the function of the system.
	public void Initialize(Module module)
	{
		if (IsEnabled(module))
			GetGuardFunction(module);
	}

	Constant GetGuardFunction(Module module)
	{
		let name = mDispatches ? cDispatchName : cCheckName;
		if (let existing = module.GetNamed(name))
			return existing;
		let global = module.AddGlobal(name, module.mContext.GetPointer(0), false, .External, null);
		global.mDSOLocal = true;
		return global;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (!IsEnabled(func.mModule))
			return .All();
		// The original instructions will be deleted as the checks are added.
		let indirectCalls = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && call.IsIndirectCall && !call.HasFnAttr("guard_nocf"))
					indirectCalls.Add(call);
			}
		}
		if (indirectCalls.IsEmpty)
			return .All();
		let guardFunction = GetGuardFunction(func.mModule);
		for (let call in indirectCalls)
		{
			if (mDispatches)
				InsertDispatch(call, guardFunction);
			else
				InsertCheck(call, guardFunction);
		}
		return .None();
	}

	static void GetInputs(CallBase call, OperandBundle bundle, List<Value> inputs)
	{
		for (int i < bundle.mCount)
			inputs.Add(call.GetBundleInput(bundle, i));
	}

	static void InsertCheck(CallBase call, Constant guardFunction)
	{
		let context = call.Context;
		let builder = scope FoldingBuilder(call);
		let pointer = context.GetPointer(0);
		let load = builder.CreateLoad(pointer, guardFunction);
		// The CFGuard check should always be a call, even if the original CallBase is an Invoke or CallBr instruction.
		let check = new CallBase(.Call, context.GetFunction(context.VoidType, scope IRType[](pointer)), load, scope Value[](call.Callee));
		// If the indirect call is called within catchpad or cleanuppad, we need to copy "funclet" bundle of the call.
		let funclet = call.FindBundle("funclet");
		if (funclet >= 0)
			check.AddBundle("funclet", GetInputs(call, call.GetOperandBundleAt(funclet), .. scope .()));
		builder.Insert(check);
		// Ensure that the first argument is passed in the correct register (e.g. ECX on 32-bit X86 targets).
		check.mCallingConv = CallingConv.cCFGuardCheck;
	}

	static void InsertDispatch(CallBase call, Constant guardFunction)
	{
		let builder = scope FoldingBuilder(call);
		let callee = call.Callee;
		// Load the global as a pointer to a function of the same type.
		let load = builder.CreateLoad(callee.mType, guardFunction);
		// Add the original call target as a cfguardtarget operand bundle.
		let copy = call.CloneWithoutBundles();
		copy.CopyOperandBundles(call);
		copy.AddBundle("cfguardtarget", scope Value[](callee));
		copy.InsertBefore(call);
		// Change the target of the call to be the guard dispatch function.
		copy.SetOperand(copy.NumOperands - 1, load);
		copy.TakeName(call);
		call.ReplaceAllUsesWith(copy);
		call.EraseFromParent();
	}
}

static class CFGuard
{
	/// Whether this is one of the functions through which the checked calls go.
	public static bool IsGuardFunction(GlobalValue value) =>
		(value.mLinkage == .External) && ((value.Name == "__guard_check_icall_fptr") || (value.Name == "__guard_dispatch_icall_fptr"));
}
