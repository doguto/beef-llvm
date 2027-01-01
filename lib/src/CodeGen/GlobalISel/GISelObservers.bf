// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/{GISelChangeObserver,GISelWorkList}.h and llvm/lib/CodeGen/GlobalISel/GISelChangeObserver.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Gets to know every change of the instructions while the passes of GlobalISel run.
abstract class GISelChangeObserver : MachineFunctionObserver
{
	List<MachineInstr> mChangingAllUsesOfReg = new .() ~ delete _;

	/// The instruction is about to be erased.
	public abstract void ErasingInstr(MachineInstr inst);
	/// The instruction is in its place, but may not have its operands yet.
	public abstract void CreatedInstr(MachineInstr inst);
	public abstract void ChangingInstr(MachineInstr inst);
	public abstract void ChangedInstr(MachineInstr inst);

	public override void OnInsert(MachineInstr inst) => CreatedInstr(inst);
	public override void OnRemove(MachineInstr inst) => ErasingInstr(inst);

	/// To be called before a register is replaced everywhere, and FinishedChangingAllUsesOfReg after that.
	public void ChangingAllUsesOfReg(MachineRegisterInfo regInfo, Register reg)
	{
		for (let user in regInfo.UseInstructions(reg))
		{
			ChangingInstr(user);
			mChangingAllUsesOfReg.Add(user);
		}
	}

	public void FinishedChangingAllUsesOfReg()
	{
		for (let user in mChangingAllUsesOfReg)
			ChangedInstr(user);
		mChangingAllUsesOfReg.Clear();
	}
}

/// Passes everything on to several others.
class GISelObserverWrapper : GISelChangeObserver
{
	List<GISelChangeObserver> mObservers = new .() ~ delete _;

	public void AddObserver(GISelChangeObserver observer) => mObservers.Add(observer);
	public this()
	{
	}
	public this(GISelChangeObserver observer)
	{
		AddObserver(observer);
	}

	public void RemoveObserver(GISelChangeObserver observer) => mObservers.Remove(observer);

	public override void ErasingInstr(MachineInstr inst)
	{
		for (let observer in mObservers)
			observer.ErasingInstr(inst);
	}
	public override void CreatedInstr(MachineInstr inst)
	{
		for (let observer in mObservers)
			observer.CreatedInstr(inst);
	}
	public override void ChangingInstr(MachineInstr inst)
	{
		for (let observer in mObservers)
			observer.ChangingInstr(inst);
	}
	public override void ChangedInstr(MachineInstr inst)
	{
		for (let observer in mObservers)
			observer.ChangedInstr(inst);
	}
}

/// A stack of instructions that contains each at most once. Removing one leaves a hole.
class GISelWorkList
{
	List<MachineInstr> mList = new .() ~ delete _;
	Dictionary<MachineInstr, int> mIndex = new .() ~ delete _;

	public bool IsEmpty => mIndex.IsEmpty;
	public int Count => mIndex.Count;

	/// For the first instructions, which must be different ones. Complete has to follow.
	public void DeferredInsert(MachineInstr inst) => mList.Add(inst);

	public void Complete()
	{
		for (let inst in mList)
		{
			let isNew = mIndex.TryAdd(inst, @inst.Index);
			Runtime.Assert(isNew, "Duplicate elements in the list");
		}
	}

	public void Insert(MachineInstr inst)
	{
		if (mIndex.TryAdd(inst, mList.Count))
			mList.Add(inst);
	}

	public void Remove(MachineInstr inst)
	{
		if (mIndex.GetAndRemove(inst) case .Ok(let entry))
			mList[entry.value] = null;
	}

	public void Clear()
	{
		mList.Clear();
		mIndex.Clear();
	}

	public MachineInstr Pop()
	{
		MachineInstr inst;
		repeat
		{
			inst = mList.PopBack();
		}
		while (inst == null);
		mIndex.Remove(inst);
		return inst;
	}
}
