// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/ConstantMerge.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// constmerge: makes constant variables with the same contents one, where their addresses do not matter.
class ConstantMergePass : ModulePass
{
	static bool IsBetterCanonical(GlobalVariable a, GlobalVariable b)
	{
		if (a.mLinkage.IsLocal != b.mLinkage.IsLocal)
			return b.mLinkage.IsLocal;
		return a.mUnnamedAddr == .Global;
	}

	static bool HasOtherMetadata(GlobalVariable global)
	{
		if (global.mMetadata != null)
		{
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind != (.)MDKind.Dbg)
					return true;
			}
		}
		return false;
	}

	static uint64 GetAlign(GlobalVariable global) => (global.mAlign != 0) ? global.mAlign : global.DataLayout.PreferredAlign(global);

	static bool IsUnmergeable(GlobalVariable global, List<GlobalValue> used) =>
		!global.mIsConstant || !global.HasDefinitiveInitializer || (global.mType.AddressSpace != 0) || (global.mSection != null) || global.IsThreadLocal ||
		used.Contains(global);

	static bool MakeMergeable(GlobalVariable old, GlobalVariable replacement)
	{
		if ((old.mUnnamedAddr != .Global) && (replacement.mUnnamedAddr != .Global))
			return false;
		if (HasOtherMetadata(old))
			return false;
		if (old.mUnnamedAddr != .Global)
			replacement.mUnnamedAddr = .None;
		return true;
	}

	static void Replace(Module module, GlobalVariable old, GlobalVariable replacement)
	{
		if ((old.mAlign != 0) || (replacement.mAlign != 0))
			replacement.mAlign = Math.Max(GetAlign(old), GetAlign(replacement));
		if (old.mMetadata != null)
		{
			for (let attachment in old.mMetadata)
				replacement.AddMetadata(attachment.mKind, attachment.mNode);
		}
		old.ReplaceAllUsesWith(replacement);
		module.Erase(old);
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let used = scope List<GlobalValue>();
		ModuleUtils.CollectUsed(module, used, false);
		ModuleUtils.CollectUsed(module, used, true);
		bool changed = false;
		// Variables that refer to others may become the same once those are merged.
		while (true)
		{
			bool isAgain = false;
			let canonical = scope Dictionary<Constant, GlobalVariable>();
			for (let global in scope List<GlobalVariable>(module.mGlobals.GetEnumerator()))
			{
				global.RemoveDeadConstantUsers();
				if (!global.HasUses && global.mLinkage.IsLocal)
				{
					module.Erase(global);
					isAgain = true;
					continue;
				}
				if (IsUnmergeable(global, used) || global.mLinkage.IsWeakForLinker || HasOtherMetadata(global))
					continue;
				if (canonical.TryAdd(global.Initializer, ?, var slot) || IsBetterCanonical(global, *slot))
					*slot = global;
			}
			let replacements = scope List<(GlobalVariable mOld, GlobalVariable mNew)>();
			for (let global in module.mGlobals)
			{
				if (IsUnmergeable(global, used) || !global.mLinkage.IsLocal)
					continue;
				if (canonical.TryGetValue(global.Initializer, let found) && (found != global) && MakeMergeable(global, found))
					replacements.Add((global, found));
			}
			for (let pair in replacements)
			{
				Replace(module, pair.mOld, pair.mNew);
				isAgain = true;
			}
			if (!isAgain)
				break;
			changed = true;
		}
		return changed ? .None() : .All();
	}
}
