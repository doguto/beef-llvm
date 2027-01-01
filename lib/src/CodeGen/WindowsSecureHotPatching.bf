// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/WindowsSecureHotPatching.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Makes functions for hot patches reach global variables through "__ref_*" pointers, which the loader of patches points to the variables of the image
/// that runs already.
class WindowsSecureHotPatching
{
	/// A list of names, and names separated by line breaks, from the command line
	public static String sFunctionsList = new .() ~ delete _;
	public static String sFunctionsFile = new .() ~ delete _;

	const StringView cMark = "marked_for_windows_hot_patching";

	Module mModule;
	Dictionary<GlobalVariable, GlobalVariable> mReferences = new .() ~ delete _;

	// For one function. Upstream goes through the loads in the order of a hash table of pointers; here it is that of the first use.
	Dictionary<GlobalVariable, Value> mLoads = new .() ~ delete _;
	List<GlobalVariable> mOrder = new .() ~ delete _;

	this(Module module)
	{
		mModule = module;
	}

	public static void Run(Module module)
	{
		let names = scope HashSet<StringView>();
		for (let name in sFunctionsList.Split(','))
			names.Add(name);
		for (var line in sFunctionsFile.Split('\n'))
		{
			if (line.EndsWith('\r'))
				line.RemoveFromEnd(1);
			if (!line.IsEmpty)
				names.Add(line);
		}
		let patcher = scope WindowsSecureHotPatching(module);
		for (let func in module.mFunctions)
		{
			if ((func.mLinkage == .AvailableExternally) || func.IsDeclaration)
				continue;
			if (names.Contains(func.Name) && !func.HasFnAttribute(cMark))
				func.AddFnAttr(cMark, "");
			if (func.HasFnAttribute(cMark))
				patcher.RunOn(func);
		}
	}

	static bool ContainsPointers(IRType type)
	{
		if (type.IsPointer)
			return true;
		if (!type.IsArray && !type.IsStruct)
			return false;
		for (let element in type.mContained)
		{
			if (ContainsPointers(element))
				return true;
		}
		return false;
	}

	/// Patches have their own copies of read-only variables, unless those contain addresses.
	static bool NeedsRedirect(GlobalVariable global)
	{
		if (global.mAttributes?.Get("allow_direct_access_in_hot_patch_function") != null)
			return false;
		// The metadata of C++ RTTI is not constant, but never changes either.
		if (!global.mIsConstant)
			return !global.Name.StartsWith("??_R");
		return ContainsPointers(global.mValueType);
	}

	/// Notes the variables in a constant that need a load.
	bool Search(Value value)
	{
		if (let global = value as GlobalVariable)
		{
			if (!NeedsRedirect(global))
				return false;
			if (mLoads.TryAdd(global, null))
				mOrder.Add(global);
			return true;
		}
		bool found = false;
		if (let expression = value as ConstantExpr)
		{
			for (int i < expression.NumOperands)
				found |= Search(expression.GetOperand(i));
		}
		return found;
	}

	GlobalVariable GetReference(GlobalVariable global)
	{
		if (mReferences.TryGetValue(global, let known))
			return known;
		let reference = mModule.AddGlobal(scope $"__ref_{global.Name}", mModule.mContext.GetPointer(0), false, .LinkOnceAny, global);
		// Keeps programs from changing the pointer; the loader can.
		reference.mSection = new .(".rdata");
		mReferences[global] = reference;
		return reference;
	}

	/// The value of a constant as instructions before `before`, or null if it contains nothing to replace.
	Value Rewrite(Value constant, Instruction before)
	{
		if (let global = constant as GlobalVariable)
			return NeedsRedirect(global) ? mLoads[global] : null;
		let expression = constant as ConstantExpr;
		if (expression == null)
			return null;
		let operands = scope List<Value>();
		bool replaced = false;
		for (int i < expression.NumOperands)
		{
			let operand = expression.GetOperand(i);
			let value = Rewrite(operand, before);
			replaced |= value != null;
			operands.Add(value ?? operand);
		}
		if (!replaced)
			return null;
		Instruction inst;
		switch (expression.mOpcode)
		{
		case .GetElementPtr: inst = new GetElementPtrInst(expression.mType, expression.mSourceType, params operands);
		case .ShuffleVector: inst = new ShuffleVectorInst(expression.mType, operands[0], operands[1], expression.mMask);
		default: inst = new Instruction(expression.mOpcode, expression.mType, params operands);
		}
		inst.mFlags = expression.mFlags;
		inst.InsertBefore(before);
		return inst;
	}

	void RunOn(IRFunction func)
	{
		mLoads.Clear();
		mOrder.Clear();
		let uses = scope List<(Instruction inst, int operand)>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (int i < inst.NumOperands)
				{
					if (Search(inst.GetOperand(i)))
						uses.Add((inst, i));
				}
			}
		}
		if (uses.IsEmpty)
			return;
		if (func.GetMetadata((.)MDKind.Dbg) != null)
			CodeGenError.Fatal(scope $"'{func.Name}': debug information for the variables of hot patching is not supported yet");

		let first = func.mFirst.mFirst;
		for (let global in mOrder)
		{
			let reference = GetReference(global);
			let load = new MemoryInst(.Load, reference.mValueType, reference);
			load.mAlign = mModule.mDataLayout.ABIAlign(reference.mValueType);
			load.InsertBefore(first);
			mLoads[global] = load;
		}
		for (let use in uses)
			use.inst.SetOperand(use.operand, Rewrite(use.inst.GetOperand(use.operand), first));
	}
}
