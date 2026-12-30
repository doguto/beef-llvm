// Port of llvm/include/llvm/IR/{Metadata,DebugInfoMetadata}.h and llvm/lib/IR/Metadata.cpp
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.IR;

abstract class Metadata
{
	public int mId;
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

	public Value Value
	{
		get
		{
			var current = this;
			while (current.mForward != null)
				current = current.mForward;
			return current.mValue;
		}
	}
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
	/// Null for tuples; otherwise the name after the exclamation mark, such as DILocation.
	public DINodeKind mKind;
	/// Specialized nodes only. Holds the fields that differ from their defaults, in printing order.
	public List<DIField> mFields ~ DeleteContainerAndItems!(_);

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
	public List<Metadata> mArgs = new .() ~ delete _;
}

/// A specialized node class.
class DINodeKind
{
	public StringView mName;

	/// Written out at every use instead of being numbered.
	public bool IsInline => mName == "DIExpression";
}
