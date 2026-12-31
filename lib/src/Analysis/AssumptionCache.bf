// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/AssumptionCache.cpp and llvm/lib/Analysis/DomConditionCache.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The llvm.assume calls of a function, and which of them say something about a value.
///
/// Passes have to register the assumptions they create; erased ones drop out by themselves.
class AssumptionCache : IAnalysis<AssumptionCache>, IValueHandle
{
	/// In place of a bundle index: the assumption's condition is about the value.
	public const int cExprResultIndex = int.MaxValue;

	/// Lives as long as the cache, while the call may be erased earlier.
	class Assumption
	{
		public CallBase mCall;
	}

	public struct Element
	{
		Assumption mAssumption;
		/// Number of the operand bundle, or cExprResultIndex.
		public int mIndex;

		public this(Assumption assumption, int index)
		{
			mAssumption = assumption;
			mIndex = index;
		}

		/// Null when the call no longer exists.
		public CallBase mAssume => mAssumption.mCall;
		public bool IsSame(Self other) => (mAssumption == other.mAssumption) && (mIndex == other.mIndex);
	}

	IRFunction mFunc;
	List<Assumption> mAssumptions = new .() ~ DeleteContainerAndItems!(_);
	/// Calls that no pass registered, but that values are known to be affected by after an update.
	List<Assumption> mUnregistered = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Value, List<Element>> mAffected = new .() ~ DeleteDictionaryAndValues!(_);
	/// The function is only scanned when something is asked for.
	bool mScanned;

	public this(IRFunction func) { mFunc = func; }

	public ~this() { Clear(); }

	public static AssumptionCache Run(IRFunction func, AnalysisManager analyses) => new .(func);
	/// The cache keeps itself current, so no pass invalidates it.
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => true;

	/// Forgets everything; the function is scanned again when needed.
	public void Clear()
	{
		let context = mFunc.Context;
		for (let assumption in mAssumptions)
		{
			if (assumption.mCall != null)
				context.RemoveHandle(assumption.mCall, this);
		}
		for (let assumption in mUnregistered)
		{
			if (assumption.mCall != null)
				context.RemoveHandle(assumption.mCall, this);
		}
		for (let value in mAffected.Keys)
			context.RemoveHandle(value, this);
		ClearAndDeleteItems!(mAssumptions);
		ClearAndDeleteItems!(mUnregistered);
		for (let list in mAffected.Values)
			delete list;
		mAffected.Clear();
		mScanned = false;
	}

	/// The function has no assumptions at all.
	public bool IsEmpty
	{
		get
		{
			if (!mScanned)
				Scan();
			return mAssumptions.IsEmpty;
		}
	}

	/// Including calls that were removed since.
	public int Count
	{
		get
		{
			if (!mScanned)
				Scan();
			return mAssumptions.Count;
		}
	}

	/// Null if it was removed.
	public CallBase GetCall(int index) => mAssumptions[index].mCall;

	void Scan()
	{
		mScanned = true;
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.IntrinsicID == .Assume)
					Add((CallBase)inst);
			}
		}
	}

	void Add(CallBase call)
	{
		let known = Find(call);
		if (known != null)
			mUnregistered.Remove(known);
		else
			call.Context.AddHandle(call, this);
		let assumption = known ?? new Assumption() { mCall = call };
		if (!mAssumptions.Contains(assumption))
			mAssumptions.Add(assumption);
		AddAffectedValues(assumption);
	}

	Assumption Find(CallBase call)
	{
		for (let assumption in mAssumptions)
		{
			if (assumption.mCall == call)
				return assumption;
		}
		for (let assumption in mUnregistered)
		{
			if (assumption.mCall == call)
				return assumption;
		}
		return null;
	}

	void AddAffectedValues(Assumption assumption)
	{
		let call = assumption.mCall;
		// This has to agree with computeKnownBitsFromAssume in ValueTracking.
		void AddAffected(Value value, int index)
		{
			if (!(value is Argument) && !(value is GlobalValue) && !(value is Instruction))
				return;
			AddElement(value, .(assumption, index));
		}
		for (int i < (call.mBundles?.Count ?? 0))
			FindValuesAffectedByOperandBundle(call, i, scope [&] (value) => { AddAffected(value, i); });
		ValueTracking.FindValuesAffectedByCondition(call.GetOperand(0), true, scope [&] (value) => { AddAffected(value, cExprResultIndex); });
	}

	void AddElement(Value value, Element element)
	{
		if (mAffected.TryAdd(value, ?, let list))
		{
			*list = new .();
			value.Context.AddHandle(value, this);
		}
		for (let known in *list)
		{
			if (known.IsSame(element))
				return;
		}
		(*list).Add(element);
	}

	/// Calls add for the values that an operand bundle of an assumption says something about.
	public static void FindValuesAffectedByOperandBundle(CallBase call, int index, delegate void(Value value) add)
	{
		let bundle = call.mBundles[index];
		if (bundle.mTag == "separate_storage")
		{
			add(ValueTracking.GetUnderlyingObject(call.GetOperand(bundle.mBegin)));
			add(ValueTracking.GetUnderlyingObject(call.GetOperand(bundle.mBegin + 1)));
		}
		else if ((bundle.mCount > 0) && (bundle.mTag != "ignore"))
			add(call.GetOperand(bundle.mBegin));
	}

	/// Takes up a new assumption. Without a scan before, a later one will find it.
	public void Register(CallBase call)
	{
		if (mScanned)
			Add(call);
	}

	/// Has to be called when the condition of an assumption was changed. One that was not registered stays so.
	public void Update(CallBase call)
	{
		if (!mScanned)
			return;
		var assumption = Find(call);
		if (assumption == null)
		{
			assumption = new .() { mCall = call };
			mUnregistered.Add(assumption);
			call.Context.AddHandle(call, this);
		}
		AddAffectedValues(assumption);
	}

	public void Unregister(CallBase call)
	{
		if (let assumption = Find(call))
		{
			assumption.mCall = null;
			call.Context.RemoveHandle(call, this);
		}
	}

	/// Assumptions about the value. Some calls in the result may be null.
	public Span<Element> AssumptionsFor(Value value)
	{
		if (!mScanned)
			Scan();
		return mAffected.TryGetValue(value, let list) ? (Span<Element>)list : default;
	}

	/// Adds all assumptions of the function to a list.
	public void GetAssumptions(List<CallBase> result)
	{
		if (!mScanned)
			Scan();
		for (let assumption in mAssumptions)
		{
			if (assumption.mCall != null)
				result.Add(assumption.mCall);
		}
	}

	public bool HasAssumptions
	{
		get
		{
			if (!mScanned)
				Scan();
			return !mAssumptions.IsEmpty;
		}
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (replacement == null)
		{
			if (let call = value as CallBase)
				Unregister(call);
		}
		if (mAffected.GetAndRemove(value) case .Ok(let pair))
		{
			defer delete pair.value;
			value.Context.RemoveHandle(value, this);
			if ((replacement is Instruction) || (replacement is Argument))
			{
				for (let element in pair.value)
					AddElement(replacement, element);
			}
		}
	}
}

/// Conditional branches by the values that their conditions say something about.
class DomConditionCache
{
	Dictionary<Value, List<Instruction>> mAffected = new .() ~ DeleteDictionaryAndValues!(_);

	public void RegisterBranch(Instruction branch)
	{
		ValueTracking.FindValuesAffectedByCondition(branch.GetOperand(0), false, scope [&] (value) =>
			{
				let list = GetOrAdd(value);
				if (!list.Contains(branch))
					list.Add(branch);
			});
	}

	List<Instruction> GetOrAdd(Value value)
	{
		if (mAffected.TryAdd(value, ?, var list))
			*list = new .();
		return *list;
	}

	public Span<Instruction> ConditionsFor(Value value) => mAffected.TryGetValue(value, let list) ? (Span<Instruction>)list : default;

	/// Has to be called before a value is erased.
	public void RemoveValue(Value value)
	{
		if (mAffected.GetAndRemove(value) case .Ok(let pair))
			delete pair.value;
	}
}
