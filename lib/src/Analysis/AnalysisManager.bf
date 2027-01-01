// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{PassManager,Analysis}.h (function analyses)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The result of an analysis of one function, computed on demand and cached by an AnalysisManager.
interface IAnalysis<T>
{
	static T Run(IRFunction func, AnalysisManager analyses);
	/// Stays valid as long as blocks and edges stay the same.
	static bool DependsOnlyOnCFG { get; }
	/// No pass can make it wrong: it computes nothing in advance, or notices changes itself. It is only dropped together
	/// with something that it uses.
	static bool IsStateless { get; }
}

/// What a pass left intact.
class PreservedAnalyses
{
	bool mAll;
	bool mCFG;
	List<Type> mTypes = new .() ~ delete _;
	/// Function analyses may be valid, but something was changed.
	public bool mIsModuleChanged;

	/// The pass changed nothing.
	public static Self All() => new .() { mAll = true, mCFG = true };
	/// The analyses of functions were taken care of already.
	public static Self AllFunctions(bool isChanged) => new .() { mAll = true, mCFG = true, mIsModuleChanged = isChanged };
	public static Self None() => new .() { mIsModuleChanged = true };
	/// Instructions changed, but neither blocks nor edges.
	public static Self CFG() => new .() { mCFG = true, mIsModuleChanged = true };

	/// The pass kept this analysis up to date.
	public Self Preserve<T>()
	{
		mTypes.Add(typeof(T));
		return this;
	}

	/// Leaves only what the other keeps as well.
	public void Intersect(PreservedAnalyses other)
	{
		mIsModuleChanged |= other.mIsModuleChanged;
		if (other.mAll)
			return;
		if (mAll)
			mTypes.AddRange(other.mTypes);
		else
			mTypes.RemoveAll(scope (type) => !other.mTypes.Contains(type));
		mAll = false;
		mCFG &= other.mCFG;
	}

	public bool IsAll => mAll;
	public bool IsPreserved(Type type, bool onlyCFG) => (mAll && !(mIsModuleChanged && (type == typeof(LazyCallGraph)))) || (onlyCFG && mCFG) || mTypes.Contains(type);
}

/// Caches analysis results until a pass invalidates them. An analysis may keep references to the results it used, so it
/// is dropped together with any of them.
class AnalysisManager
{
	class Entry
	{
		public Type mType;
		public Object mResult ~ delete _;
		public bool mOnlyCFG;
		public bool mIsStateless;
		public List<Type> mUsed = new .() ~ delete _;
	}

	/// In order of computation, so that a result follows those it used.
	Dictionary<IRFunction, List<Entry>> mResults = new .() ~ { for (let list in _.Values) DeleteEntries(list); delete _; };
	/// Names of the alias analyses to use, in order. Null for the default ones.
	public List<String> mAliasAnalyses ~ DeleteContainerAndItems!(_);
	/// Options of the command line that passes for tests look at, by name.
	public HashSet<String> mFlags = new .() ~ DeleteContainerAndItems!(_);
	/// What a pass or analysis would have needed but is not ported, or empty. The results are worthless then.
	public String mUnsupported = new .() ~ delete _;
	/// What code is generated for, which decides how globals are addressed. Null in the optimizer.
	public BeefLLVM.CodeGen.TargetMachine mMachine;
	LazyCallGraph mCallGraph ~ delete _;
	ProfileSummaryInfo mProfileSummary ~ delete _;
	/// Null unless a pipeline asked for it.
	public GlobalsAA mGlobalsAA ~ delete _;
	/// Analyses being computed right now.
	List<Entry> mActive = new .() ~ delete _;

	static void DeleteEntries(List<Entry> entries)
	{
		while (!entries.IsEmpty)
			delete entries.PopBack();
		delete entries;
	}

	public bool HasFlag(StringView name) => mFlags.ContainsAlt(name);

	/// The number in a flag of the form name=number, or 0 and 1 for name=false and name=true.
	public int GetOption(StringView name, int defaultValue)
	{
		for (let flag in mFlags)
		{
			if (flag.StartsWith(name) && (flag.Length > name.Length) && (flag[name.Length] == '='))
			{
				let value = flag.Substring(name.Length + 1);
				return (value == "true") ? 1 : int.Parse(value).GetValueOrDefault();
			}
		}
		return defaultValue;
	}

	/// All values given to an option that may appear several times.
	public void GetOptionValues(StringView name, List<StringView> values)
	{
		for (let flag in mFlags)
		{
			if (flag.StartsWith(name) && (flag.Length > name.Length) && (flag[name.Length] == '='))
				values.Add(flag.Substring(name.Length + 1));
		}
	}

	public void SetFlag(StringView name)
	{
		if (mFlags.TryAddAlt(name, let entry))
			*entry = new .(name);
	}

	/// Makes the run fail at the end. For decisions that would differ from upstream's if they were made on a guess.
	public void ReportUnsupported(StringView what)
	{
		if (mUnsupported.IsEmpty)
			mUnsupported.AppendF($"{what} is not supported yet");
	}

	public T GetCached<T>(IRFunction func) where T : class
	{
		if (mResults.TryGetValue(func, let entries))
		{
			for (let entry in entries)
			{
				if (entry.mType == typeof(T))
					return (T)entry.mResult;
			}
		}
		return null;
	}

	public T Get<T>(IRFunction func) where T : class, IAnalysis<T>
	{
		if (!mActive.IsEmpty && !mActive.Back.mUsed.Contains(typeof(T)))
			mActive.Back.mUsed.Add(typeof(T));
		if (let cached = GetCached<T>(func))
			return cached;
		let entry = new Entry() { mType = typeof(T), mOnlyCFG = T.DependsOnlyOnCFG, mIsStateless = T.IsStateless };
		mActive.Add(entry);
		let result = T.Run(func, this);
		mActive.PopBack();
		entry.mResult = result;
		if (!mResults.ContainsKey(func))
			mResults[func] = new .();
		mResults[func].Add(entry);
		return result;
	}

	public LazyCallGraph GetCallGraph(Module module)
	{
		if (mCallGraph == null)
			mCallGraph = new .(module, this);
		return mCallGraph;
	}

	/// Null if none was computed yet and the caller does not insist on it.
	public ProfileSummaryInfo GetProfileSummary(Module module, bool compute = false)
	{
		if ((mProfileSummary == null) && compute)
			mProfileSummary = new .(module);
		return mProfileSummary;
	}

	/// For a pass that gives the module another profile.
	public ProfileSummaryInfo RefreshProfileSummary(Module module)
	{
		delete mProfileSummary;
		return mProfileSummary = new .(module);
	}

	/// Drops analyses of the whole module after a pass.
	public void InvalidateModule(PreservedAnalyses preserved)
	{
		if (preserved.mIsModuleChanged && !preserved.IsPreserved(typeof(LazyCallGraph), false))
			DeleteAndNullify!(mCallGraph);
	}

	public void Invalidate(IRFunction func, PreservedAnalyses preserved)
	{
		if (preserved.IsAll)
			return;
		if (!mResults.TryGetValue(func, let entries))
			return;
		let dropped = scope List<Entry>();
		for (let entry in entries)
		{
			bool keep = entry.mIsStateless || preserved.IsPreserved(entry.mType, entry.mOnlyCFG);
			for (let gone in dropped)
				keep &= !entry.mUsed.Contains(gone.mType);
			if (keep)
				continue;
			dropped.Add(entry);
			@entry.Remove();
		}
		while (!dropped.IsEmpty)
			delete dropped.PopBack();
	}

	/// Drops one result of a function and those that used it.
	public void Abandon<T>(IRFunction func) where T : class
	{
		if (!mResults.TryGetValue(func, let entries))
			return;
		let dropped = scope List<Entry>();
		for (let entry in entries)
		{
			bool keep = entry.mType != typeof(T);
			for (let gone in dropped)
				keep &= !entry.mUsed.Contains(gone.mType);
			if (keep)
				continue;
			dropped.Add(entry);
			@entry.Remove();
		}
		while (!dropped.IsEmpty)
			delete dropped.PopBack();
	}

	/// Drops everything. Has to happen while the functions exist, as results may refer to their values.
	public void Clear()
	{
		DeleteAndNullify!(mCallGraph);
		DeleteAndNullify!(mProfileSummary);
		DeleteAndNullify!(mGlobalsAA);
		for (let entries in mResults.Values)
			DeleteEntries(entries);
		mResults.Clear();
	}

	/// Drops everything about a function, which may be about to go away.
	public void Clear(IRFunction func)
	{
		if (mResults.GetAndRemove(func) case .Ok(let pair))
			DeleteEntries(pair.value);
	}
}
