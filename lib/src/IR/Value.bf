// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Value,Use,User}.h and llvm/lib/IR/{Value,Use,User}.cpp
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.IR;

/// One operand slot. Slots referring to the same value form an intrusive doubly linked list.
struct Use
{
	public Value mValue;
	public User mUser;
	public Use* mNext;
	/// The pointer that points at this slot: the value's list head or the previous slot's mNext.
	Use** mLink;

	/// Index in the user's operand list.
	public int OperandIndex mut => &this - mUser.mOperands;

	public void Set(Value value) mut
	{
		if (mValue != null)
			Unlink();
		mValue = value;
		if ((value != null) && value.TracksUses)
		{
			mNext = value.mUseList;
			if (mNext != null)
				mNext.mLink = &mNext;
			mLink = &value.mUseList;
			value.mUseList = &this;
		}
	}

	void Unlink() mut
	{
		if (mLink == null)
			return;
		*mLink = mNext;
		if (mNext != null)
			mNext.mLink = mLink;
		mNext = null;
		mLink = null;
	}

	/// Exchanges the values. Each keeps the place in its use list, which decides the order in which predecessors are seen.
	public void Swap(ref Use other) mut
	{
		if (mValue == other.mValue)
			return;
		Swap!(mValue, other.mValue);
		Swap!(mNext, other.mNext);
		Swap!(mLink, other.mLink);
		Relocated();
		other.Relocated();
	}

	/// Repairs the neighbours after this slot was copied to a new address.
	public void Relocated() mut
	{
		if (mLink == null)
			return;
		*mLink = &this;
		if (mNext != null)
			mNext.mLink = &mNext;
	}
}

/// Keeps facts about values that do not hold any more for a value that is replaced, or whose memory may be reused after it is
/// erased.
interface IValueWatcher
{
	public void Forget(Value value);
}

/// Anything an instruction can refer to.
///
/// Values belong to their Context and are freed with it, all at once and without unlinking. Code that removes
/// single values must erase them (Instruction.EraseFromParent and friends), which unlinks the operands first.
abstract class Value
{
	public IRType mType;
	/// Null when unnamed. Set through the owning symbol table.
	public String mName ~ delete _;
	public Use* mUseList;
	/// Some metadata refers to this value. Such references are not part of the use list.
	public bool mHasMetadata;
	/// The watchers of the context want to know when all uses are replaced or the value is erased.
	public bool mIsWatched;

	public this(IRType type)
	{
		mType = type;
	}

	public Context Context => mType.mContext;
	public bool HasName => mName != null;
	public StringView Name => (mName != null) ? mName : "";

	/// Constants without operands are shared by the whole context and do not record their uses.
	public virtual bool TracksUses => true;

	public bool HasUses => mUseList != null;
	public bool HasOneUse => (mUseList != null) && (mUseList.mNext == null);
	public UseEnumerator Uses => .(mUseList);

	public int NumUses
	{
		get
		{
			int count = 0;
			for (Use* use = mUseList; use != null; use = use.mNext)
				count++;
			return count;
		}
	}

	/// Makes every user refer to value instead. Uniqued constants that refer to this one are rebuilt.
	public void ReplaceAllUsesWith(Value value)
	{
		Debug.Assert(value != this);
		if (mIsWatched)
			Context.NotifyWatchers(this);
		if (mHasMetadata)
			Context.ReplaceValueMetadata(this, value);
		while (mUseList != null)
		{
			if (let constant = mUseList.mUser as Constant)
			{
				if (!(constant is GlobalValue))
				{
					constant.HandleOperandChange(this, value);
					continue;
				}
			}
			mUseList.Set(value);
		}
	}

	/// The uses that count for use list orders. Incoming blocks of phi nodes do not.
	public void GetOrderedUses(List<Use*> uses)
	{
		for (Use* use = mUseList; use != null; use = use.mNext)
		{
			if (!(this is BasicBlock) || !(use.mUser is PHINode))
				uses.Add(use);
		}
	}

	/// Reorders the use list: the ordered use at position i moves to position indexes[i].
	public void SortUses(Span<uint32> indexes)
	{
		let uses = scope List<Use*>();
		GetOrderedUses(uses);
		let order = scope Use*[indexes.Length];
		for (let use in uses)
			order[indexes[@use.Index]] = use;
		// Each use goes to the front of the list, so the last one is added first.
		for (let use in order)
			use.Set(null);
		for (int i = order.Count - 1; i >= 0; i--)
			order[i].Set(this);
	}

	/// Appends the value as an operand would print it, with its type.
	public override void ToString(String strBuffer) => AsmWriter.PrintOperand(this, strBuffer, true);
}

/// Walks a use list. The current use may be changed or removed during the walk.
struct UseEnumerator : IEnumerator<Use*>
{
	Use* mNext;

	public this(Use* first)
	{
		mNext = first;
	}

	public Self GetEnumerator() => this;

	public Result<Use*> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let current = mNext;
		mNext = current.mNext;
		return current;
	}
}

/// A value with operands.
abstract class User : Value
{
	public Use* mOperands ~ delete _;
	int32 mNumOperands;
	int32 mCapacity;

	public this(IRType type) : base(type)
	{
	}

	public int NumOperands => mNumOperands;
	protected int OperandCapacity => mCapacity;

	public Value GetOperand(int index)
	{
		Debug.Assert((index >= 0) && (index < mNumOperands));
		return mOperands[index].mValue;
	}

	public void SetOperand(int index, Value value)
	{
		Debug.Assert((index >= 0) && (index < mNumOperands));
		mOperands[index].Set(value);
	}

	public void ReserveOperands(int count)
	{
		if (count <= mCapacity)
			return;
		let grown = new Use[count]*;
		for (int i < count)
		{
			grown[i] = (i < mNumOperands) ? mOperands[i] : default;
			grown[i].mUser = this;
			grown[i].Relocated();
		}
		delete mOperands;
		mOperands = grown;
		mCapacity = (int32)count;
	}

	public void AddOperand(Value value)
	{
		if (mNumOperands == mCapacity)
			ReserveOperands(Math.Max(mCapacity * 2, 2));
		mOperands[mNumOperands++].Set(value);
	}

	public void AddOperands(Span<Value> values)
	{
		ReserveOperands(mNumOperands + values.Length);
		for (let value in values)
			AddOperand(value);
	}

	/// Removes a slot, shifting later operands down.
	public void RemoveOperand(int index)
	{
		for (int i = index; i < mNumOperands - 1; i++)
			mOperands[i].Set(mOperands[i + 1].mValue);
		mOperands[--mNumOperands].Set(null);
	}

	/// Unlinks every operand, leaving the slots null.
	public void DropAllReferences()
	{
		for (int i < mNumOperands)
			mOperands[i].Set(null);
	}

	public void ReplaceUsesOfWith(Value from, Value to)
	{
		// The use would move to the front of the list.
		if (from == to)
			return;
		for (int i < mNumOperands)
		{
			if (mOperands[i].mValue == from)
				mOperands[i].Set(to);
		}
	}
}
