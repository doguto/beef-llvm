// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/GlobalStatus.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// What happens to a global whose address does not escape.
class GlobalStatus
{
	public enum StoredKind
	{
		/// No store, so the global could be a constant.
		NotStored,
		/// Only its initial value is stored.
		InitializerStored,
		/// One value is stored, apart from the initializer, by any number of stores.
		StoredOnce,
		Stored
	}

	public bool mIsCompared, mIsLoaded, mHasMultipleAccessingFunctions;
	public int mNumStores;
	public StoredKind mStored = .NotStored;
	public MemoryInst mStoredOnceStore;
	public IRFunction mAccessingFunction;
	public AtomicOrdering mOrdering = .NotAtomic;

	public Value StoredOnceValue => (mStoredOnceStore != null) ? mStoredOnceStore.GetOperand(0) : null;

	static AtomicOrdering Stronger(AtomicOrdering a, AtomicOrdering b)
	{
		if (((a == .Acquire) && (b == .Release)) || ((b == .Acquire) && (a == .Release)))
			return .AcquireRelease;
		return ((int)a > (int)b) ? a : b;
	}

	/// Returns false if the address may escape or something else is not understood.
	public bool Analyze(Value value) => !AnalyzeUses(value, scope .());

	bool AnalyzeUses(Value value, HashSet<Value> visited)
	{
		if (let global = value as GlobalVariable)
		{
			if (global.mExternallyInitialized)
				mStored = .StoredOnce;
		}
		for (let use in value.Uses)
		{
			if (let constant = use.mUser as Constant)
			{
				if ((constant is ConstantExpr) && constant.mType.IsPointer)
				{
					if (AnalyzeUses(constant, visited))
						return true;
				}
				else if (!Constant.IsSafeToDestroy(constant))
					return true;
				continue;
			}
			let inst = use.mUser as Instruction;
			if (inst == null)
				return true;
			if (!mHasMultipleAccessingFunctions)
			{
				let func = inst.Func;
				if (mAccessingFunction == null)
					mAccessingFunction = func;
				else if (mAccessingFunction != func)
					mHasMultipleAccessingFunctions = true;
			}
			switch (inst.mOpcode)
			{
			case .Load:
				mIsLoaded = true;
				if (inst.IsVolatile)
					return true;
				mOrdering = Stronger(mOrdering, ((MemoryInst)inst).mOrdering);
			case .Store:
				if ((inst.GetOperand(0) == value) || inst.IsVolatile)
					return true;
				mNumStores++;
				mOrdering = Stronger(mOrdering, ((MemoryInst)inst).mOrdering);
				if (mStored == .Stored)
					break;
				let global = inst.GetOperand(1).StripPointerCasts() as GlobalVariable;
				if (global == null)
				{
					mStored = .Stored;
					break;
				}
				let stored = inst.GetOperand(0);
				if ((stored is Constant) && ((Constant)stored).IsThreadDependent)
					return true;
				if ((global.HasInitializer && (stored == global.Initializer)) || (InstCast.IsLoadInst(stored) && (((User)stored).GetOperand(0) == global)))
				{
					if (mStored < .InitializerStored)
						mStored = .InitializerStored;
				}
				else if (mStored < .StoredOnce)
				{
					mStored = .StoredOnce;
					mStoredOnceStore = (MemoryInst)inst;
				}
				else if ((mStored != .StoredOnce) || (StoredOnceValue != stored))
					mStored = .Stored;
			case .GetElementPtr, .AddrSpaceCast:
				if (AnalyzeUses(inst, visited))
					return true;
			case .Select, .PHI:
				if (visited.Add(inst) && AnalyzeUses(inst, visited))
					return true;
			case .ICmp, .FCmp:
				mIsCompared = true;
			case .Call, .Invoke, .CallBr:
				let call = (CallBase)inst;
				if (InstCast.IsMemTransferInst(call))
				{
					if (call.IsVolatileMemIntrinsic)
						return true;
					if (call.GetOperand(0) == value)
						mStored = .Stored;
					if (call.GetOperand(1) == value)
						mIsLoaded = true;
				}
				else if (InstCast.IsMemSetInst(call))
				{
					if (call.IsVolatileMemIntrinsic)
						return true;
					mStored = .Stored;
				}
				else if (call.IntrinsicID == .ThreadlocalAddress)
				{
					if (AnalyzeUses(call, visited))
						return true;
				}
				else
				{
					if (!call.IsCallee(use))
						return true;
					mIsLoaded = true;
				}
			default:
				return true;
			}
		}
		return false;
	}
}
