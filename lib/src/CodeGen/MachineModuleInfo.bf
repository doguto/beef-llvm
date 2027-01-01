// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineModuleInfo.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The machine functions of a module.
class MachineModuleInfo
{
	public delegate TargetSubtargetInfo CreateSubtarget(IRFunction func);

	public readonly Module mModule;
	public readonly MCContext mContext;
	CreateSubtarget mCreateSubtarget ~ delete _;
	/// In the order they were made.
	public List<MachineFunction> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	List<TargetSubtargetInfo> mSubtargets = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<IRFunction, MachineFunction> mBySource = new .() ~ delete _;

	/// Owns the delegate, but not the module and the context.
	public this(Module module, MCContext context, CreateSubtarget createSubtarget)
	{
		mModule = module;
		mContext = context;
		mCreateSubtarget = createSubtarget;
	}

	public ~this()
	{
		// Functions use their subtargets until the end.
		ClearAndDeleteItems!(mFunctions);
	}

	public MachineFunction Get(IRFunction func) => mBySource.TryGetValue(func, let known) ? known : null;

	/// A new function for the source, in place of the one there may be.
	public MachineFunction Recreate(IRFunction func)
	{
		if (mBySource.GetAndRemove(func) case .Ok(let old))
		{
			mFunctions.Remove(old.value);
			delete old.value;
		}
		return GetOrCreate(func);
	}

	public MachineFunction GetOrCreate(IRFunction func)
	{
		if (mBySource.TryGetValue(func, let known))
			return known;
		let subtarget = mCreateSubtarget(func);
		mSubtargets.Add(subtarget);
		let result = new MachineFunction(func, mContext, subtarget);
		result.mNumber = mFunctions.Count;
		if (func.mGC != null)
			result.mGCInfo = new .();
		mFunctions.Add(result);
		mBySource[func] = result;
		return result;
	}
}
