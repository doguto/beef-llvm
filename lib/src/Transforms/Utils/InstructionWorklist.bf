// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/Utils/InstructionWorklist.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Instructions to visit, a stack without duplicates.
class InstructionWorklist
{
	/// Removed instructions leave null behind.
	List<Instruction> mWorklist = new .() ~ delete _;
	Dictionary<Instruction, int> mPositions = new .() ~ delete _;
	/// Added in reverse order when the current combination is done, so that they are visited in the order they were added.
	SetVector<Instruction> mDeferred = new .() ~ delete _;

	public bool IsEmpty => mWorklist.IsEmpty && mDeferred.IsEmpty;

	/// Visits instructions in the order they are added. This is usually the right method.
	public void Add(Instruction inst) => mDeferred.Add(inst);

	public void AddValue(Value value)
	{
		if (let inst = value as Instruction)
			Add(inst);
	}

	/// Visits instructions pushed first last.
	public void Push(Instruction inst)
	{
		if (mPositions.TryAdd(inst, mWorklist.Count))
			mWorklist.Add(inst);
	}

	public void PushValue(Value value)
	{
		if (let inst = value as Instruction)
			Push(inst);
	}

	public Instruction PopDeferred() => mDeferred.IsEmpty ? null : mDeferred.PopBack();

	public void Reserve(int count) => mWorklist.Reserve(count + 16);

	public void Remove(Instruction inst)
	{
		if (mPositions.GetAndRemove(inst) case .Ok(let pair))
			mWorklist[pair.value] = null;
		mDeferred.Remove(inst);
	}

	/// Null for a removed instruction, too.
	public Instruction RemoveOne()
	{
		if (mWorklist.IsEmpty)
			return null;
		let inst = mWorklist.PopBack();
		if (inst != null)
			mPositions.Remove(inst);
		return inst;
	}

	/// To be called when an instruction became simpler, as its users might now, too.
	public void PushUsersToWorkList(Instruction inst)
	{
		for (let user in inst.Users)
			Push((Instruction)user);
	}

	/// To be called after a use of the value is gone.
	public void HandleUseCountDecrement(Value value)
	{
		if (let inst = value as Instruction)
		{
			Add(inst);
			// Many folds have one-use limitations. If there's only one use left, revisit that use.
			if (inst.HasOneUse)
				Add(inst.UserBack);
		}
	}

	public void Zap() => mPositions.Clear();
}
