// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LowerEmuTLS.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Adds the control variable "__emutls_v.*" and, if there is an initial value other than 0, "__emutls_t.*" for each thread-local variable. The code calls
/// __emutls_get_address with the former.
static class LowerEmuTLS
{
	public static void Run(Module module)
	{
		let variables = scope List<GlobalVariable>();
		for (let global in module.mGlobals)
		{
			if (global.mThreadLocal != .None)
				variables.Add(global);
		}
		for (let global in variables)
			AddVariables(module, global);
	}

	static void CopyLinkage(Module module, GlobalVariable from, GlobalVariable to)
	{
		to.mLinkage = from.mLinkage;
		to.mVisibility = from.mVisibility;
		to.mDSOLocal = from.mDSOLocal;
		if (from.mComdat != null)
		{
			to.mComdat = module.GetOrAddComdat(to.Name);
			to.mComdat.mSelection.Set(from.mComdat.mSelection);
		}
	}

	static void AddVariables(Module module, GlobalVariable global)
	{
		let name = scope $"__emutls_v.{global.Name}";
		if (module.GetNamed(name) != null)
			return;
		let context = module.mContext;
		let layout = module.mDataLayout;
		let pointer = context.GetPointer(0);
		let word = layout.GetIntPtrType(pointer);
		var initial = global.Initializer;
		if ((initial != null) && (initial == context.GetNull(initial.mType)))
			initial = null;

		// The size, the alignment, what the library notes there, and the initial value.
		let controlType = context.GetStruct(scope IRType[](word, word, pointer, pointer));
		let control = module.AddGlobal(name, controlType, false, .External, null);
		CopyLinkage(module, global, control);
		if (global.Initializer == null)
			return;

		let type = global.mValueType;
		let align = (global.mAlign != 0) ? global.mAlign : layout.ABIAlign(type);
		Constant template = context.GetNull(pointer);
		if (initial != null)
		{
			let variable = module.AddGlobal(scope $"__emutls_t.{global.Name}", type, true, .External, initial);
			variable.mAlign = align;
			CopyLinkage(module, global, variable);
			template = variable;
		}
		control.Initializer = context.GetAggregate(controlType,
			scope Constant[](context.GetInt(word, layout.StoreSize(type)), context.GetInt(word, align), context.GetNull(pointer), template));
		control.mAlign = Math.Max(layout.ABIAlign(word), layout.ABIAlign(pointer));
	}
}
