// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/StripSymbols.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// strip and strip-nondebug: remove the names of values, local globals and types. strip removes debug info too.
class StripSymbolsPass : ModulePass
{
	bool mKeepDebugInfo;

	public this(bool keepDebugInfo)
	{
		mKeepDebugInfo = keepDebugInfo;
	}

	bool Keeps(StringView name) => mKeepDebugInfo && name.StartsWith("llvm.dbg");

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (!mKeepDebugInfo)
			scope AutoUpgrade(module).StripDebugInfo();
		let used = scope List<GlobalValue>();
		for (let isCompilerUsed in bool[?](false, true))
		{
			if (let list = ModuleUtils.CollectUsed(module, used, isCompilerUsed))
				used.Add(list);
		}
		for (let global in module.GetGlobalValues(.. scope .()))
		{
			if (!(global is GlobalIndirect) && global.mLinkage.IsLocal && !used.Contains(global) && !Keeps(global.Name))
				module.mSymbols.SetName(global, "");
			let func = global as IRFunction;
			if (func == null)
				continue;
			for (let argument in func.mArgs)
			{
				if (!Keeps(argument.Name))
					func.mSymbols.SetName(argument, "");
			}
			for (let block in func.Blocks)
			{
				if (!Keeps(block.Name))
					func.mSymbols.SetName(block, "");
				for (let inst in block.Instructions)
				{
					if (inst.HasName && !Keeps(inst.Name))
						func.mSymbols.SetName(inst, "");
				}
			}
		}
		for (let type in module.mContext.GetNamedStructs(.. scope .()))
		{
			if (!Keeps(type.mName))
				module.mContext.ClearTypeName(type);
		}
		return .CFG();
	}
}

/// strip-dead-cg-profile: removes edges of functions that no longer exist from the profile.
class StripDeadCGProfilePass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let profile = module.GetModuleFlagMetadata("CG Profile") as MDNode;
		if (profile == null)
			return .All();
		let kept = module.mContext.CreateNode();
		kept.mDistinct = true;
		for (let edge in profile.mOperands)
		{
			let node = edge as MDNode;
			if ((node != null) && !node.mOperands.Contains(null))
				kept.mOperands.Add(edge);
		}
		module.SetModuleFlag("CG Profile", kept);
		return .None();
	}
}
