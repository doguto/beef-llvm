// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/Internalize.cpp and llvm/lib/Support/GlobPattern.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// internalize: makes globals local that nothing outside the module needs.
class InternalizePass : ModulePass
{
	/// Names that the options of the pass or -internalize-public-api-list give. Patterns with *, ? and [...] are allowed.
	List<String> mPreserved = new .() ~ DeleteContainerAndItems!(_);
	HashSet<String> mAlways = new .() ~ DeleteContainerAndItems!(_);
	bool mUsesOptions = true;
	bool mIsWasm;

	class ComdatInfo
	{
		public int mSize;
		public bool mIsExternal;
	}

	/// Options such as preserve-gv=name;preserve-gv=other.
	public static Self Create(StringView options)
	{
		let pass = new Self();
		for (let option in options.Split(';', .RemoveEmptyEntries))
		{
			if (!option.StartsWith("preserve-gv="))
			{
				delete pass;
				return null;
			}
			pass.mPreserved.Add(new .(option.Substring(12)));
			pass.mUsesOptions = false;
		}
		return pass;
	}

	static bool Matches(StringView pattern, StringView text)
	{
		var pattern, text;
		while (!pattern.IsEmpty)
		{
			switch (pattern[0])
			{
			case '*':
				pattern.RemoveFromStart(1);
				for (int i <= text.Length)
				{
					if (Matches(pattern, text.Substring(i)))
						return true;
				}
				return false;
			case '?':
				if (text.IsEmpty)
					return false;
				pattern.RemoveFromStart(1);
			case '[':
				let end = pattern.IndexOf(']', 2);
				if (text.IsEmpty || (end < 0))
					return false;
				var set = pattern.Substring(1, end - 1);
				let isInverted = set.StartsWith('^') || set.StartsWith('!');
				if (isInverted)
					set.RemoveFromStart(1);
				bool found = false;
				for (int i = 0; i < set.Length; i++)
				{
					if ((i + 2 < set.Length) && (set[i + 1] == '-'))
					{
						found |= (text[0] >= set[i]) && (text[0] <= set[i + 2]);
						i += 2;
					}
					else
						found |= text[0] == set[i];
				}
				if (found == isInverted)
					return false;
				pattern.RemoveFromStart(end + 1);
			default:
				if ((pattern[0] == '\\') && (pattern.Length > 1))
					pattern.RemoveFromStart(1);
				if (!text.StartsWith(pattern[0]))
					return false;
				pattern.RemoveFromStart(1);
			}
			text.RemoveFromStart(1);
		}
		return text.IsEmpty;
	}

	void Preserve(StringView name)
	{
		if (mAlways.TryAddAlt(name, let entry))
			*entry = new .(name);
	}

	bool ShouldPreserve(GlobalValue global, List<StringView> names)
	{
		if (global.IsDeclaration || (global.mLinkage == .AvailableExternally) || (global.mDLLStorage == .Export))
			return true;
		if ((global is GlobalVariable) && ((GlobalVariable)global).mExternallyInitialized)
			return true;
		if (global.mLinkage.IsLocal)
			return false;
		if (mAlways.ContainsAlt(global.Name))
			return true;
		for (let pattern in names)
		{
			if (mUsesOptions ? Matches(pattern, global.Name) : (pattern == global.Name))
				return true;
		}
		return false;
	}

	bool MaybeInternalize(GlobalValue global, Dictionary<Comdat, ComdatInfo> comdats, List<StringView> names)
	{
		if (let comdat = global.ObjectComdat)
		{
			comdats.TryGetValue(comdat, let info);
			if ((info != null) && info.mIsExternal)
				return false;
			if (!(global is GlobalIndirect))
			{
				// The group may still tie its sections together.
				if (info.mSize == 1)
					((GlobalObject)global).mComdat = null;
				else if (!mIsWasm)
					comdat.mSelection.Set("nodeduplicate");
			}
			if (global.mLinkage.IsLocal)
				return false;
		}
		else if (global.mLinkage.IsLocal || ShouldPreserve(global, names))
			return false;
		global.mVisibility = .Default;
		global.mLinkage = .Internal;
		return true;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let names = scope List<StringView>();
		for (let name in mPreserved)
			names.Add(name);
		if (mUsesOptions)
		{
			for (let value in analyses.GetOptionValues("internalize-public-api-list", .. scope .()))
			{
				for (let name in value.Split(','))
				{
					if (name.Contains('{'))
						analyses.ReportUnsupported(scope $"the pattern {name}");
					names.Add(name);
				}
			}
		}
		let globals = module.GetGlobalValues(.. scope .());
		globals.RemoveAll(scope (global) => (global is GlobalIndirect) && ((GlobalIndirect)global).mIsIFunc);
		let used = ModuleUtils.CollectUsed(module, .. scope .(), false);
		let comdats = scope Dictionary<Comdat, ComdatInfo>();
		defer { for (let info in comdats.Values) delete info; }
		for (let global in globals)
		{
			let comdat = global.ObjectComdat;
			if (comdat == null)
				continue;
			if (comdats.TryAdd(comdat, ?, var info))
				*info = new .();
			(*info).mSize++;
			if (ShouldPreserve(global, names))
				(*info).mIsExternal = true;
		}
		for (let global in used)
			Preserve(global.Name);
		Preserve("llvm.used");
		Preserve("llvm.compiler.used");
		Preserve("llvm.global_ctors");
		Preserve("llvm.global_dtors");
		Preserve("llvm.global.annotations");
		Preserve("__stack_chk_fail");
		StringView triple = module.mTargetTriple;
		Preserve(triple.Contains("-aix") ? "__ssp_canary_word" : "__stack_chk_guard");
		if (triple.StartsWith("nvptx"))
			Preserve("__llvm_rpc_client");
		mIsWasm = triple.StartsWith("wasm");
		bool changed = false;
		for (let global in globals)
			changed |= MaybeInternalize(global, comdats, names);
		return changed ? .None() : .All();
	}
}
