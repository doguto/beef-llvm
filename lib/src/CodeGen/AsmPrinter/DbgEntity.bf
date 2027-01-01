// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfDebug.h (the variables and labels)
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A variable or label of a function, maybe inlined.
abstract class DbgEntity
{
	/// The DILocalVariable or DILabel.
	public readonly MDNode mEntity;
	/// Null if the entity is not inlined.
	public readonly MDNode mInlinedAt;
	public DIE mDie;

	protected this(MDNode entity, MDNode inlinedAt)
	{
		mEntity = entity;
		mInlinedAt = inlinedAt;
	}

	public abstract uint32 Tag { get; }
	public StringView Name => mEntity.Name;
}

class DbgLabel : DbgEntity
{
	/// In front of the DBG_LABEL, or null.
	public MCSymbol mSymbol;

	public this(MDNode label, MDNode inlinedAt, MCSymbol symbol = null) : base(label, inlinedAt)
	{
		mSymbol = symbol;
	}

	public override uint32 Tag => Dwarf.DW_TAG_label;
}

class DbgVariable : DbgEntity
{
	public enum Kind
	{
		None,
		/// A value that is right in the whole scope.
		Single,
		/// A location list.
		Multi,
		/// Stack slots.
		FrameIndex,
		EntryValue
	}

	public struct FrameIndexExpr
	{
		public int mFrameIndex;
		public MDNode mExpression;
	}

	public struct EntryValueInfo
	{
		public MCRegister mRegister;
		public MDNode mExpression;
	}

	public Kind mKind;
	public DbgValueLoc mValue ~ delete _;
	/// Of the value, or null. Null also for register values with an expression without operations that have no fragment.
	public MDNode mExpression;
	public int mListIndex;
	public uint8? mListTagOffset;
	/// Sorted by the fragments.
	public List<FrameIndexExpr> mFrameIndices ~ delete _;
	public List<EntryValueInfo> mEntryValues ~ delete _;

	public this(MDNode variable, MDNode inlinedAt) : base(variable, inlinedAt)
	{
	}

	public override uint32 Tag => (mEntity.GetUInt("arg") != 0) ? Dwarf.DW_TAG_formal_parameter : Dwarf.DW_TAG_variable;
	public MDNode Type => mEntity.DeclaredType;
	public bool IsArtificial => mEntity.IsArtificial || ((Type != null) && Type.IsArtificial);
	public bool IsObjectPointer => mEntity.HasFlag(DIFlags.cObjectPointer) || ((Type != null) && Type.HasFlag(DIFlags.cObjectPointer));

	/// Takes over value.
	public void SetSingle(DbgValueLoc value)
	{
		mKind = .Single;
		delete mValue;
		mValue = value;
		mExpression = value.mExpression;
		let elements = scope List<uint64>();
		DIExpr.GetElements(mExpression, elements);
		if (elements.IsEmpty)
			mExpression = null;
	}

	public void SetMulti(int listIndex, uint8? tagOffset)
	{
		mKind = .Multi;
		mListIndex = listIndex;
		mListTagOffset = tagOffset;
	}

	static uint64 FragmentOffset(MDNode expression)
	{
		let fragment = (expression != null) ? DIExpr.GetFragment(expression) : null;
		return fragment.HasValue ? fragment.Value.mOffset : 0;
	}

	public void AddFrameIndex(MDNode expression, int frameIndex)
	{
		if (mKind != .FrameIndex)
		{
			mKind = .FrameIndex;
			mFrameIndices = new .();
		}
		// The verifier does not catch the same variable twice in one slot.
		int position = 0;
		for (let known in mFrameIndices)
		{
			if (FragmentOffset(known.mExpression) == FragmentOffset(expression))
				return;
			if (FragmentOffset(known.mExpression) < FragmentOffset(expression))
				position = @known.Index + 1;
		}
		mFrameIndices.Insert(position, FrameIndexExpr() { mFrameIndex = frameIndex, mExpression = expression });
	}

	public void AddEntryValue(MCRegister register, MDNode expression)
	{
		if (mKind != .EntryValue)
		{
			mKind = .EntryValue;
			mEntryValues = new .();
		}
		int position = 0;
		for (let known in mEntryValues)
		{
			if (FragmentOffset(known.mExpression) == FragmentOffset(expression))
				return;
			if (FragmentOffset(known.mExpression) < FragmentOffset(expression))
				position = @known.Index + 1;
		}
		mEntryValues.Insert(position, EntryValueInfo() { mRegister = register, mExpression = expression });
	}
}
