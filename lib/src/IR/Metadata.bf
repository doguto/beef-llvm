// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Metadata,DebugInfoMetadata}.h and llvm/lib/IR/Metadata.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

abstract class Metadata
{
	public int mId;
	/// Debug records that refer to this function-local value or DIAssignID, oldest first. Null when there are none.
	public List<DbgRecord> mDbgUsers ~ delete _;
}

class MDString : Metadata
{
	public readonly String mString ~ delete _;

	public this(StringView str)
	{
		mString = new .(str);
	}
}

/// A value used as a metadata operand.
class ValueAsMetadata : Metadata
{
	/// Kept current by the context when the value is replaced or erased.
	public Value mValue;
	/// Set when the value was replaced by one that already had metadata.
	public ValueAsMetadata mForward;

	public this(Value value)
	{
		mValue = value;
	}

	public Value Value => Resolve().mValue;

	public ValueAsMetadata Resolve()
	{
		var current = this;
		while (current.mForward != null)
			current = current.mForward;
		return current;
	}

	public bool TracksDbgUsers => (mValue is Instruction) || (mValue is Argument);
}

/// Function-local values listed in a debug record: !DIArgList(...).
class DIArgList : Metadata
{
	public List<ValueAsMetadata> mArgs = new .() ~ delete _;
}

/// A tuple node, !{...}. Operands may be null.
class MDNode : Metadata
{
	public List<Metadata> mOperands = new .() ~ delete _;
	public bool mDistinct;
	public readonly Context mContext;
	/// Null for tuples; otherwise the name after the exclamation mark, such as DILocation.
	public DINodeKind mKind;
	/// Specialized nodes only. Holds the fields that differ from their defaults, in printing order.
	public List<DIField> mFields ~ DeleteContainerAndItems!(_);

	public this(Context context)
	{
		mContext = context;
	}

	/// The nodes this one refers to, in the order that numbers them.
	public void GetReferences(List<Metadata> references)
	{
		references.AddRange(mOperands);
		if (mFields == null)
			return;
		for (let index in mKind.mNodeOrder)
		{
			let field = GetField(mKind.mFields[index].mName);
			if ((field != null) && (field.mNode != null))
				references.Add(field.mNode);
		}
	}

	public DIField GetField(StringView name)
	{
		if (mFields != null)
		{
			for (let field in mFields)
			{
				if (field.mName == name)
					return field;
			}
		}
		return null;
	}
}

/// One field of a specialized node: a metadata reference, or its canonical text.
class DIField
{
	public StringView mName;
	public Metadata mNode;
	/// Null when the field refers to metadata.
	public String mText ~ delete _;
	String mDecoded ~ delete _;
	/// The value of a field that is a string: mText without quotes and escapes.
	public StringView StringValue
	{
		get
		{
			if (mText == null)
				return "";
			if (!mText.StartsWith('"'))
				return mText;
			let text = mText.Substring(1, mText.Length - 2);
			if (!text.Contains('\\'))
				return text;
			if (mDecoded == null)
				mDecoded = StringExtras.Unescape(text, .. new .());
			return mDecoded;
		}
	}
	/// Not printed, but makes the node differ from one without the field: an explicit size of 0, for example.
	public bool mHidden;
}

class NamedMDNode
{
	public String mName ~ delete _;
	public List<MDNode> mOperands = new .() ~ delete _;
}

/// Passes metadata as a function argument.
class MetadataAsValue : Value
{
	public Metadata mMetadata;

	public this(IRType type, Metadata metadata) : base(type)
	{
		mMetadata = metadata;
	}

	public override bool TracksUses => false;
}

/// A debug record attached in front of an instruction: #dbg_value(...) and friends.
class DbgRecord
{
	/// The part after #dbg_: value, declare, assign, label or declare_value.
	public String mKind ~ delete _;
	/// Location, variable, expression, for assign also the id, address and address expression, and last the source location.
	public List<Metadata> mArgs = new .() ~ delete _;
	/// The instruction that carries the record. Null while the record is not tracked.
	public Instruction mInst;

	public this()
	{
	}

	public this(StringView kind, params Span<Metadata> args)
	{
		mKind = new .(kind);
		mArgs.AddRange(args);
	}

	public bool IsDeclare => mKind == "declare";
	public bool IsLabel => mKind == "label";
	public bool IsAssign => mKind == "assign";
	/// The location is the variable's value, not its address.
	public bool IsValue => (mKind == "value") || (mKind == "declare_value");
	public Metadata Location => mArgs[0];
	public MDNode Variable => (MDNode)mArgs[1];
	public MDNode Expression => (MDNode)mArgs[2];
	public MDNode AssignID => IsAssign ? (MDNode)mArgs[3] : null;
	public Metadata Address => mArgs[4];
	public MDNode AddressExpression => (MDNode)mArgs[5];
	public MDNode DebugLoc => (MDNode)mArgs.Back;

	/// The only location operand, or null for lists and empty locations.
	public Value LocationValue => (Location as ValueAsMetadata)?.Value;

	/// The location operands, one for each entry of a list.
	public void GetLocationValues(List<Value> values)
	{
		if (let list = Location as DIArgList)
		{
			for (let arg in list.mArgs)
				values.Add(arg.Value);
		}
		else if (let value = LocationValue)
			values.Add(value);
	}

	/// The variable's value is not known from here on.
	public bool IsKillLocation
	{
		get
		{
			if (Location is MDNode)
				return true;
			let values = GetLocationValues(.. scope .());
			if (values.IsEmpty)
				return (Expression.mFields == null) || Expression.mFields.IsEmpty;
			for (let value in values)
			{
				if (value is UndefValue)
					return true;
			}
			return false;
		}
	}

	/// Replaces a location operand everywhere it occurs, and the address of an assign record.
	public void ReplaceLocationValue(Value from, Value to)
	{
		let inst = mInst;
		Untrack();
		let context = from.Context;
		if (let list = Location as DIArgList)
		{
			// Copies of the record may share the list.
			let copy = context.CreateArgList();
			for (let arg in list.mArgs)
				copy.mArgs.Add((arg.Value == from) ? context.GetValueMetadata(to) : arg);
			mArgs[0] = copy;
		}
		else if (LocationValue == from)
			mArgs[0] = context.GetValueMetadata(to);
		if (IsAssign && ((Address as ValueAsMetadata)?.Value == from))
			mArgs[4] = context.GetValueMetadata(to);
		Track(inst);
	}

	/// Links an assign record to other stores.
	public void SetAssignID(MDNode id)
	{
		let inst = mInst;
		Untrack();
		mArgs[3] = id;
		Track(inst);
	}

	public void KillLocation()
	{
		for (let value in GetLocationValues(.. scope .()))
		{
			let poison = value.Context.GetPoison(value.mType);
			if (value != poison)
				ReplaceLocationValue(value, poison);
		}
	}

	/// Calls action for every piece of metadata that keeps a list of its records.
	void ForEachTracked(delegate void(Metadata) action)
	{
		for (var arg in ref mArgs)
		{
			if (let list = arg as DIArgList)
			{
				for (var item in ref list.mArgs)
				{
					item = item.Resolve();
					if (item.TracksDbgUsers)
						action(item);
				}
			}
			else if (let value = arg as ValueAsMetadata)
			{
				arg = value.Resolve();
				if (value.Resolve().TracksDbgUsers)
					action(arg);
			}
		}
		if (IsAssign)
			action(mArgs[3]);
	}

	/// Makes the record known to what it refers to. Records that change must be untracked first and tracked again.
	public void Track(Instruction inst)
	{
		mInst = inst;
		ForEachTracked(scope (metadata) =>
			{
				if (metadata.mDbgUsers == null)
					metadata.mDbgUsers = new .();
				if (metadata.mDbgUsers.IsEmpty || (metadata.mDbgUsers.Back != this))
					metadata.mDbgUsers.Add(this);
			});
	}

	public void Untrack()
	{
		if (mInst == null)
			return;
		mInst = null;
		ForEachTracked(scope (metadata) => { metadata.mDbgUsers?.Remove(this); });
	}

	/// Exchanges one argument of a tracked record.
	public void SetArg(int index, Metadata metadata)
	{
		let inst = mInst;
		Untrack();
		mArgs[index] = metadata;
		Track(inst);
	}

	/// Exchanges a location, also inside lists and assign addresses.
	public void ReplaceValue(ValueAsMetadata from, ValueAsMetadata to)
	{
		for (var arg in ref mArgs)
		{
			if (let list = arg as DIArgList)
			{
				for (var item in ref list.mArgs)
				{
					if (item == from)
						item = to;
				}
			}
			else if (arg == from)
				arg = to;
		}
	}

	public DbgRecord Clone()
	{
		let copy = new DbgRecord(mKind);
		for (let arg in mArgs)
		{
			if (let list = arg as DIArgList)
			{
				// Lists are edited in place, so every record has its own.
				let listCopy = DebugLoc.mContext.CreateArgList();
				listCopy.mArgs.AddRange(list.mArgs);
				copy.mArgs.Add(listCopy);
			}
			else
				copy.mArgs.Add(arg);
		}
		return copy;
	}

	/// Removes the record from its instruction and frees it.
	public void EraseFromParent()
	{
		let inst = mInst;
		Untrack();
		inst.mDbgRecords.Remove(this);
		delete this;
	}
}
