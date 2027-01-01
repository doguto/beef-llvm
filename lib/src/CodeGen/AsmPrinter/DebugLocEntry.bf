// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DebugLocEntry.h
// Port of llvm/lib/CodeGen/AsmPrinter/DebugLocStream.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// One of the operands of a debug value.
struct DbgValueLocEntry
{
	public enum Kind : uint8
	{
		Location, Integer, ConstantFP, ConstantInt, TargetIndex
	}

	public Kind mKind;
	public MachineLocation mLocation;
	/// The integer, or the offset of a target index.
	public int64 mInteger;
	public Constant mConstant;
	public int32 mTargetIndex;

	public this(int64 value)
	{
		this = default;
		mKind = .Integer;
		mInteger = value;
	}

	public this(Constant constant)
	{
		this = default;
		mKind = (constant is ConstantFP) ? .ConstantFP : .ConstantInt;
		mConstant = constant;
	}

	public this(MachineLocation location)
	{
		this = default;
		mKind = .Location;
		mLocation = location;
	}

	public static bool operator==(Self a, Self b) => (a.mKind == b.mKind) && (a.mLocation == b.mLocation) && (a.mInteger == b.mInteger) &&
		(a.mConstant == b.mConstant) && (a.mTargetIndex == b.mTargetIndex);
}

/// The value that a debug instruction describes.
class DbgValueLoc
{
	public MDNode mExpression;
	public List<DbgValueLocEntry> mEntries = new .() ~ delete _;
	public bool mIsVariadic;

	public this(MDNode expression, bool isVariadic)
	{
		mExpression = expression;
		mIsVariadic = isVariadic;
	}

	public this(MDNode expression, DbgValueLocEntry entry)
	{
		mExpression = expression;
		mEntries.Add(entry);
	}

	/// The value of a DBG_VALUE or DBG_VALUE_LIST.
	public this(MachineInstr inst)
	{
		mExpression = (MDNode)inst.DebugExpression.Metadata;
		mIsVariadic = inst.IsDebugValueList;
		let isIndirect = inst.IsNonListDebugValue && inst[1].IsImm;
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			let operand = inst[i];
			switch (operand.mKind)
			{
			case .Register: mEntries.Add(.(MachineLocation(operand.Reg, isIndirect)));
			case .Immediate: mEntries.Add(.(operand.Imm));
			case .FPImmediate, .CImmediate: mEntries.Add(.((Constant)operand.Object));
			case .TargetIndex:
				DbgValueLocEntry entry = default;
				entry.mKind = .TargetIndex;
				entry.mTargetIndex = (.)operand.Index;
				entry.mInteger = operand.Offset;
				mEntries.Add(entry);
			default:
				Runtime.FatalError("unexpected operand of a DBG_VALUE");
			}
		}
	}

	public DbgValueLoc Copy()
	{
		let copy = new DbgValueLoc(mExpression, mIsVariadic);
		copy.mEntries.AddRange(mEntries);
		return copy;
	}

	public bool IsFragment => DIExpr.IsFragment(mExpression);
	public bool IsEntryValue => (mExpression != null) && DIExpr.IsEntryValue(mExpression);

	/// Whether no register of the value is missing.
	public bool IsDefined
	{
		get
		{
			for (let entry in mEntries)
			{
				if ((entry.mKind == .Location) && !entry.mLocation.mRegister.IsValid)
					return false;
			}
			return true;
		}
	}

	public bool Equals(DbgValueLoc other)
	{
		if ((mExpression != other.mExpression) || (mIsVariadic != other.mIsVariadic) || (mEntries.Count != other.mEntries.Count))
			return false;
		for (int i < mEntries.Count)
		{
			if (!(mEntries[i] == other.mEntries[i]))
				return false;
		}
		return true;
	}
}

/// The values of a variable, one per fragment, in a range of addresses.
class DebugLocEntry
{
	public MCSymbol mBegin;
	public MCSymbol mEnd;
	public List<DbgValueLoc> mValues = new .() ~ DeleteContainerAndItems!(_);

	/// Takes copies of the values.
	public this(MCSymbol begin, MCSymbol end, List<DbgValueLoc> values)
	{
		mBegin = begin;
		mEnd = end;
		for (let value in values)
			mValues.Add(value.Copy());
		if (mValues.Count > 1)
			SortUniqueValues();
	}

	/// Extends the range of this entry by next if that follows with the same values.
	public bool MergeRanges(DebugLocEntry next)
	{
		if ((mEnd != next.mBegin) || !HasSameValues(next))
			return false;
		mEnd = next.mEnd;
		return true;
	}

	public bool HasSameValues(DebugLocEntry other)
	{
		if (mValues.Count != other.mValues.Count)
			return false;
		for (int i < mValues.Count)
		{
			if (!mValues[i].Equals(other.mValues[i]))
				return false;
		}
		return true;
	}

	void SortUniqueValues()
	{
		static uint64 OffsetOf(DbgValueLoc value) => DIExpr.GetFragment(value.mExpression).Value.mOffset;
		for (int i = 1; i < mValues.Count; i++)
		{
			for (int j = i; (j > 0) && (OffsetOf(mValues[j]) < OffsetOf(mValues[j - 1])); j--)
				Swap!(mValues[j], mValues[j - 1]);
		}
		for (int i = mValues.Count - 1; i > 0; i--)
		{
			if (mValues[i].mExpression == mValues[i - 1].mExpression)
			{
				delete mValues[i];
				mValues.RemoveAt(i);
			}
		}
	}

	/// Appends the list entry with this range and the values.
	public void Finalize(AsmPrinter printer, DebugLocStream stream, MDNode basicType, DwarfCompileUnit unit)
	{
		let entry = stream.AddEntry(mBegin, mEnd);
		let expression = scope DebugLocDwarfExpression(printer.DwarfVersion, entry.mStreamer, unit);
		if (mValues[0].IsFragment)
		{
			for (let value in mValues)
				DwarfDebug.EmitDebugLocValue(printer, basicType, value, expression);
		}
		else
		{
			if (mValues.Count != 1)
				Runtime.FatalError("only fragments may have more than one value");
			DwarfDebug.EmitDebugLocValue(printer, basicType, mValues[0], expression);
		}
		expression.FinishExpression();
		if (expression.mTagOffset.HasValue)
			stream.mLists.Back.mTagOffset = expression.mTagOffset;
	}
}

/// The location lists of the module.
class DebugLocStream
{
	public class Entry
	{
		public MCSymbol mBegin;
		public MCSymbol mEnd;
		public BufferByteStreamer mStreamer ~ delete _;
	}

	public class LocationList
	{
		public DwarfCompileUnit mUnit;
		public MCSymbol mLabel;
		public uint8? mTagOffset;
		public List<Entry> mEntries = new .() ~ DeleteContainerAndItems!(_);
	}

	public List<LocationList> mLists = new .() ~ DeleteContainerAndItems!(_);
	readonly bool mHasComments;

	public this(bool hasComments)
	{
		mHasComments = hasComments;
	}

	public void StartList(DwarfCompileUnit unit) => mLists.Add(new .() { mUnit = unit });

	public Entry AddEntry(MCSymbol begin, MCSymbol end)
	{
		let entry = new Entry() { mBegin = begin, mEnd = end, mStreamer = new .(mHasComments) };
		mLists.Back.mEntries.Add(entry);
		return entry;
	}

	/// Drops an entry without an expression.
	public void FinalizeEntry()
	{
		let entries = mLists.Back.mEntries;
		if (entries.Back.mStreamer.mBytes.IsEmpty)
			delete entries.PopBack();
	}

	/// Drops a list without entries and returns false then.
	public bool FinalizeList(AsmPrinter printer)
	{
		if (mLists.Back.mEntries.IsEmpty)
		{
			delete mLists.PopBack();
			return false;
		}
		mLists.Back.mLabel = printer.mContext.CreateTempSymbol("debug_loc");
		return true;
	}
}
