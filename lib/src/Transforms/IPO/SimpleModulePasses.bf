// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/{StripDeadPrototypes,ElimAvailExtern,ForceFunctionAttrs,InferFunctionAttrs,Annotation2Metadata}.cpp and
// of inferAttributesFromOthers in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// strip-dead-prototypes: removes declarations without uses.
class StripDeadPrototypesPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
		{
			if (!func.IsDeclaration || func.HasUses)
				continue;
			analyses.Clear(func);
			module.Erase(func);
			changed = true;
		}
		for (let global in scope List<GlobalVariable>(module.mGlobals.GetEnumerator()))
		{
			if (global.IsDeclaration && !global.HasUses)
				module.Erase(global);
		}
		return changed ? .None() : .All();
	}
}

/// elim-avail-extern: makes declarations of definitions that another module has as well.
class EliminateAvailableExternallyPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		for (let global in module.mGlobals)
		{
			if (global.mLinkage != .AvailableExternally)
				continue;
			if (global.HasInitializer)
			{
				let initializer = global.Initializer;
				global.DropInitializer();
				if (Constant.IsSafeToDestroy(initializer))
					initializer.Destroy();
			}
			global.RemoveDeadConstantUsers();
			global.mLinkage = .External;
			changed = true;
		}
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration || (func.mLinkage != .AvailableExternally))
				continue;
			analyses.Clear(func);
			func.DeleteBody();
			func.RemoveDeadConstantUsers();
			changed = true;
		}
		return changed ? .None() : .All();
	}
}

/// forceattrs: adds and removes attributes that the options -force-attribute and -force-remove-attribute name.
class ForceFunctionAttrsPass : ModulePass
{
	static bool Parse(StringView text, IRFunction func, out AttrKind kind)
	{
		var text;
		kind = default;
		let colon = text.IndexOf(':');
		if (colon >= 0)
		{
			if (text.Substring(0, colon) != func.Name)
				return false;
			text = text.Substring(colon + 1);
		}
		return AttrKind.FromName(text, out kind) && kind.AppliesToFunction;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let added = analyses.GetOptionValues("force-attribute", .. scope .());
		let removed = analyses.GetOptionValues("force-remove-attribute", .. scope .());
		if (added.IsEmpty && removed.IsEmpty)
			return .All();
		for (let func in module.mFunctions)
		{
			for (let text in added)
			{
				if (Parse(text, func, let kind) && !func.HasFnAttribute(kind))
					func.AddFnAttr(kind);
			}
			for (let text in removed)
			{
				if (Parse(text, func, let kind))
					func.RemoveFnAttr(kind);
			}
		}
		return .None();
	}
}

/// inferattrs: adds what is known about library functions to their declarations.
class InferFunctionAttrsPass : ModulePass
{
	/// Adds attributes that follow from others.
	public static bool InferFromOthers(IRFunction func)
	{
		bool changed = false;
		if (!func.HasFnAttribute(.NoSync) && func.DoesNotAccessMemory && !func.IsConvergent)
		{
			func.AddFnAttr(.NoSync);
			changed = true;
		}
		if (!func.HasFnAttribute(.NoFree) && func.OnlyReadsMemory)
		{
			func.AddFnAttr(.NoFree);
			changed = true;
		}
		if (!func.HasFnAttribute(.MustProgress) && func.WillReturn)
		{
			func.AddFnAttr(.MustProgress);
			changed = true;
		}
		return changed;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration || func.HasOptNone)
				continue;
			if (!func.HasFnAttribute(.NoBuiltin))
				changed |= BuildLibCalls.InferNonMandatoryLibFuncAttrs(func, analyses.Get<TargetLibraryInfo>(func));
			changed |= InferFromOthers(func);
		}
		return changed ? .None() : .All();
	}
}
