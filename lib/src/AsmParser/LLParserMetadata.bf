// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the metadata parts of llvm/lib/AsmParser/LLParser.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;

namespace BeefLLVM.AsmParser;

extension LLParser
{
	class NumberedNode
	{
		public MDNode mNode;
		/// The first use, or -1 once defined.
		public int mPos;
	}

	Dictionary<uint64, NumberedNode> mNumberedNodes = new .() ~ DeleteDictionaryAndValues!(_);
	/// Every node of the module, before equal nodes are merged.
	List<MDNode> mNodes = new .() ~ delete _;
	/// The types with identifiers.
	List<MDNode> mIdentifiedTypes = new .() ~ delete _;
	bool mSeenOldDebugInfo;
	bool mSeenNewDebugInfo;

	MDNode NewNode()
	{
		let node = mContext.CreateNode();
		mNodes.Add(node);
		return node;
	}

	MDNode ParseNodeId()
	{
		let pos = Pos;
		let id = ParseUInt32();
		if (mNumberedNodes.TryGetValue(id, let known))
			return known.mNode;
		let entry = new NumberedNode();
		entry.mNode = NewNode();
		entry.mPos = pos;
		mNumberedNodes[id] = entry;
		return entry.mNode;
	}

	void ParseNamedMetadata()
	{
		let name = mLex.mToken.mText;
		Next();
		Expect('=');
		Expect('!');
		Expect('{');
		if (mFailed)
			return;
		let list = mModule.GetOrAddNamedMetadata(name);
		if (!IsPunct('}'))
		{
			repeat
			{
				if ((Kind == .MetadataVar) && (mLex.mToken.mText == "DIExpression"))
				{
					let node = NewNode();
					ParseSpecializedNode(node);
					list.mOperands.Add(node);
				}
				else
				{
					Expect('!');
					list.mOperands.Add(ParseNodeId());
				}
			}
			while (Eat(','));
		}
		Expect('}');
	}

	void ParseStandaloneMetadata()
	{
		Next();
		let pos = Pos;
		let id = ParseUInt32();
		Expect('=');
		if (mFailed)
			return;
		NumberedNode entry;
		if (mNumberedNodes.TryGetValue(id, out entry))
		{
			if (entry.mPos < 0)
			{
				Error(pos, "Metadata id is already used");
				return;
			}
		}
		else
		{
			entry = new .();
			entry.mNode = NewNode();
			mNumberedNodes[id] = entry;
		}
		// Uses inside the node itself refer to the node being filled in.
		entry.mPos = -1;
		if (AtType)
		{
			ErrorHere("unexpected type in metadata definition");
			return;
		}
		entry.mNode.mDistinct = EatWord("distinct");
		if (Kind == .MetadataVar)
			ParseSpecializedNode(entry.mNode);
		else
		{
			Expect('!');
			ParseNodeOperands(entry.mNode.mOperands);
		}
	}

	void ParseNodeOperands(List<Metadata> operands)
	{
		Expect('{');
		if (Eat('}'))
			return;
		repeat
		{
			operands.Add(EatWord("null") ? null : ParseMetadata(false));
		}
		while (Eat(','));
		Expect('}');
	}

	/// A node reference or a node written in place.
	MDNode ParseNode()
	{
		if (Kind == .MetadataVar)
		{
			let node = NewNode();
			ParseSpecializedNode(node);
			return node;
		}
		Expect('!');
		return ParseNodeTail();
	}

	MDNode ParseNodeTail()
	{
		if (!IsPunct('{'))
			return ParseNodeId();
		let node = NewNode();
		ParseNodeOperands(node.mOperands);
		return node;
	}

	/// Local values are only allowed inside a function, and there only in arguments of calls and debug records.
	Metadata ParseMetadata(bool allowLocal)
	{
		if (Kind == .MetadataVar)
		{
			if (mLex.mToken.mText != "DIArgList")
				return ParseNode();
			if (!allowLocal)
			{
				ErrorHere("found DIArgList outside of function");
				return NewNode();
			}
			Next();
			let list = mContext.CreateArgList();
			Expect('(');
			if (!IsPunct(')'))
			{
				repeat
				{
					let value = ParseValueMetadata(true);
					if (value != null)
						list.mArgs.Add(value);
				}
				while (Eat(','));
			}
			Expect(')');
			return list;
		}
		if (!Eat('!'))
			return ParseValueMetadata(allowLocal);
		if (Kind == .String)
			return mContext.GetMDString(ParseString());
		return ParseNodeTail();
	}

	/// Null after an error.
	ValueAsMetadata ParseValueMetadata(bool allowLocal)
	{
		let pos = Pos;
		if (!AtType)
		{
			ErrorHere("expected metadata operand");
			return null;
		}
		let type = ParseType();
		if (type.IsMetadata)
			Error(pos, "invalid metadata-value-metadata roundtrip");
		let reference = scope ValueRef();
		ParseValueRef(reference, type);
		let value = Convert(type, reference, allowLocal ? mState : null);
		return mFailed ? null : mContext.GetValueMetadata(value);
	}

	/// The part of a call argument after its type, metadata.
	Value ParseMetadataValue()
	{
		let metadata = ParseMetadata(true);
		// Nodes may still be merged with equal ones, so their wrappers are not shared yet.
		if (metadata is MDNode)
			return mContext.Own(new MetadataAsValue(mContext.MetadataType, metadata));
		return mFailed ? ErrorValue(mContext.Int8Type) : mContext.GetMetadataValue(metadata);
	}

	MDAttachment ParseAttachment()
	{
		if (Kind != .MetadataVar)
		{
			ErrorHere("expected metadata after comma");
			return default;
		}
		let kind = mContext.GetMDKind(mLex.mToken.mText);
		Next();
		return .() { mKind = kind, mNode = ParseNode() };
	}

	void ParseGlobalAttachment(GlobalObject global)
	{
		let attachment = ParseAttachment();
		if (!mFailed)
			global.AddMetadata(attachment.mKind, attachment.mNode);
	}

	void ParseInstructionAttachment(Instruction inst)
	{
		let attachment = ParseAttachment();
		if (!mFailed)
			inst.SetMetadata(attachment.mKind, attachment.mNode);
	}

	/// The part after "#dbg_" is one word with the prefix.
	DbgRecord ParseDebugRecord()
	{
		let record = new DbgRecord();
		let pos = Pos;
		var word = TakeWord();
		if (word.StartsWith("dbg_"))
			word.RemoveFromStart(4);
		record.mKind = new .(word);
		// true: a value, possibly local. false: a node.
		let fields = scope List<bool>();
		switch (word)
		{
		case "label": fields.AddRange(scope bool[](false, false));
		case "value", "declare", "declare_value": fields.AddRange(scope bool[](true, false, false, false));
		case "assign": fields.AddRange(scope bool[](true, false, false, false, true, false, false));
		default: Error(pos, "expected debug record type here");
		}
		Expect('(');
		for (let isValue in fields)
		{
			if (@isValue.Index > 0)
				Expect(',');
			let metadata = isValue ? ParseMetadata(true) : ParseNode();
			if (metadata != null)
				record.mArgs.Add(metadata);
		}
		Expect(')');
		return record;
	}

	// Specialized nodes

	void ParseSpecializedNode(MDNode node)
	{
		let pos = Pos;
		let kind = DINodeKind.Find(mLex.mToken.mText);
		if (kind == null)
		{
			ErrorHere("expected metadata type");
			return;
		}
		node.mKind = kind;
		Next();
		Expect('(');
		if (kind.mName == "DIExpression")
		{
			// Expressions are never distinct.
			node.mDistinct = false;
			ParseExpression(node);
			return;
		}
		if ((kind.mName == "DIAssignID") && !node.mDistinct)
			Error(pos, "missing 'distinct', required for !DIAssignID()");
		if ((kind.mName == "DICompileUnit") && !node.mDistinct)
			Error(pos, "missing 'distinct', required for !DICompileUnit");
		let builder = scope DINodeBuilder(node);
		let values = builder.mValues;
		if (!IsPunct(')'))
		{
			repeat
			{
				if (Kind != .LabelStr)
				{
					ErrorHere("expected field label here");
					break;
				}
				let name = mLex.mToken.mText;
				let index = kind.IndexOf(name);
				if (index < 0)
				{
					ErrorHere(scope $"invalid field '{name}'");
					break;
				}
				if (values[index].mSeen)
				{
					ErrorHere(scope $"field '{name}' cannot be specified more than once");
					break;
				}
				Next();
				values[index].mSeen = true;
				ParseField(node, kind.mFields[index], values[index]);
			}
			while (Eat(','));
		}
		let end = Pos;
		Expect(')');
		for (let spec in kind.mFields)
		{
			if (spec.mRequired && !values[@spec.Index].mSeen)
				Error(end, scope $"missing required field '{spec.mName}'");
		}
		if (mFailed)
			return;
		if (!builder.Finish())
			Error(pos, builder.mError);
		else if (!NodeUniquer.GetTypeIdentifier(node).IsEmpty)
			mIdentifiedTypes.Add(node);
	}

	void ParseField(MDNode node, DIFieldSpec spec, DINodeBuilder.FieldValue value)
	{
		let token = mLex.mToken;
		let isInteger = Kind == .Integer;
		switch (spec.mType)
		{
		case .Node: ParseNodeField(spec, value);
		case .SignedOrNode, .BoundNode, .Bound:
			if (!isInteger)
			{
				ParseNodeField(spec, value);
				DINodeBuilder.NormalizeInteger(spec, value);
				return;
			}
			let number = ParseSigned(spec);
			if (spec.mType == .BoundNode)
				value.mNode = mContext.GetValueMetadata(mContext.GetInt(mContext.Int64Type, (uint64)number));
			else
				number.ToString(value.mText);
		case .UnsignedOrNode:
			if (isInteger)
				ParseUnsigned(spec, uint64.MaxValue).ToString(value.mText);
			else
			{
				ParseNodeField(spec, value);
				DINodeBuilder.NormalizeInteger(spec, value);
			}
		case .String:
			let pos = Pos;
			value.mText.Set(ParseString());
			if (spec.mNonNull && value.mText.IsEmpty)
				Error(pos, scope $"'{spec.mName}' cannot be empty");
		case .Bool:
			if (!IsWord("true") && !IsWord("false"))
				ErrorHere("expected 'true' or 'false'");
			value.mText.Set(TakeWord());
		case .Unsigned: ParseUnsigned(spec, (spec.mMax != 0) ? spec.mMax : uint32.MaxValue).ToString(value.mText);
		case .Signed: ParseSigned(spec).ToString(value.mText);
		case .Integer:
			if (!isInteger)
			{
				ErrorHere("expected integer");
				return;
			}
			token.mInt.ToString(value.mText, 10, token.mSigned);
			value.mNumber = token.mSigned ? 1 : 0;
			Next();
		case .Operands: ParseNodeOperands(node.mOperands);
		case .Flags, .SubprogramFlags:
			uint32 flags = 0;
			repeat
			{
				if (Kind == .Integer)
					flags |= ParseUInt32();
				else
				{
					let word = (Kind == .Keyword) ? mLex.mToken.mText : "";
					bool found = false;
					for (let (name, number) in spec.mType.GetNames(?))
					{
						if ((name == word) && (number != 0))
						{
							flags |= number;
							found = true;
						}
					}
					if (!found)
						ErrorHere(word.IsEmpty ? "expected debug info flag" : scope:: $"invalid debug info flag '{word}'");
					Next();
				}
			}
			while (Eat('|'));
			value.mNumber = flags;
			spec.mType.AppendFlags(flags, value.mText);
		default:
			let names = spec.mType.GetNames(let max);
			if (isInteger && (spec.mType != .Checksum))
			{
				value.SetNumber(spec.mType, ParseUnsigned(spec, max));
				return;
			}
			if (Kind == .Keyword)
			{
				for (let (name, number) in names)
				{
					if (name == token.mText)
					{
						value.SetNumber(spec.mType, number);
						Next();
						return;
					}
				}
			}
			ErrorHere(scope $"invalid value for '{spec.mName}'");
		}
	}

	void ParseNodeField(DIFieldSpec spec, DINodeBuilder.FieldValue value)
	{
		if (IsWord("null"))
		{
			if (spec.mNonNull)
				ErrorHere(scope $"'{spec.mName}' cannot be null");
			Next();
			// Fields that may also hold a number do not print an explicit null.
			if (!spec.mType.IsNode)
				value.mSeen = false;
			return;
		}
		value.mNode = ParseMetadata(false);
	}

	uint64 ParseUnsigned(DIFieldSpec spec, uint64 max)
	{
		let token = mLex.mToken;
		if ((token.mKind != .Integer) || token.mSigned)
		{
			ErrorHere("expected unsigned integer");
			return 0;
		}
		if ((token.mInt.ActiveBits > 64) || (token.mInt.ZExtValue > max))
		{
			ErrorHere(scope $"value for '{spec.mName}' too large, limit is {max}");
			return 0;
		}
		Next();
		return token.mInt.ZExtValue;
	}

	int64 ParseSigned(DIFieldSpec spec)
	{
		let token = mLex.mToken;
		if (token.mKind != .Integer)
		{
			ErrorHere("expected signed integer");
			return 0;
		}
		let low = (spec.mName == "count") ? -1 : (spec.mName == "thisAdjustment") ? int32.MinValue : int64.MinValue;
		let high = (spec.mName == "thisAdjustment") ? int32.MaxValue : int64.MaxValue;
		let fits = token.mSigned ? (token.mInt.SignificantBits <= 64) : (token.mInt.ActiveBits < 64);
		let isNegative = token.mSigned && token.mInt.IsNegative;
		if (!fits || (token.mInt.SExtOrTrunc(64).SExtValue < low && token.mSigned) || (!isNegative && ((int64)token.mInt.ZExtOrTrunc(64).ZExtValue > high)))
		{
			ErrorHere(isNegative ? scope:: $"value for '{spec.mName}' too small, limit is {low}" : scope:: $"value for '{spec.mName}' too large, limit is {high}");
			return 0;
		}
		Next();
		return Extend(token, 64).SExtValue;
	}

	/// Everything after the opening parenthesis.
	void ParseExpression(MDNode node)
	{
		let elements = scope List<uint64>();
		if (!IsPunct(')'))
		{
			repeat
			{
				if (Kind == .Keyword)
				{
					let word = mLex.mToken.mText;
					bool found = false;
					for (let names in Span<(StringView, uint32)>[?](DwarfNames.cOperation, DwarfNames.cEncoding))
					{
						for (let (name, number) in names)
						{
							if (!found && (name == word))
							{
								elements.Add(number);
								found = true;
							}
						}
					}
					if (!found)
						ErrorHere(scope $"invalid DWARF op '{word}'");
					Next();
				}
				else if ((Kind != .Integer) || mLex.mToken.mSigned)
					ErrorHere("expected unsigned integer");
				else if (mLex.mToken.mInt.ActiveBits > 64)
					ErrorHere(scope $"element too large, limit is {uint64.MaxValue}");
				else
				{
					elements.Add(mLex.mToken.mInt.ZExtValue);
					Next();
				}
			}
			while (Eat(','));
		}
		Expect(')');
		if (mFailed || elements.IsEmpty)
			return;
		node.mFields = new .();
		node.mFields.Add(new DIField() { mName = "", mText = new String() });
		DIExpressionText.Print(elements, node.mFields[0].mText);
	}

	void FinishModule()
	{
		ApplyGroups();
		if (!mPendingBlocks.IsEmpty)
			Error(mPendingBlocks[0].mFunc.mPos, "expected function name in blockaddress");
		ResolveEquivalents();
		for (let entry in mNumberedTypes)
		{
			if (entry.value.mPos >= 0)
				Error(entry.value.mPos, scope $"use of undefined type '%{entry.key}'");
		}
		for (let entry in mNamedTypes)
		{
			if (entry.value.mPos >= 0)
				Error(entry.value.mPos, scope $"use of undefined type named '{entry.key}'");
		}
		for (let entry in mForwardComdats)
			Error(entry.value, scope $"use of undefined comdat '${entry.key}'");
		if (!mFailed)
			DeclareIntrinsics();
		for (let entry in mForwardGlobals)
			Error(entry.value.mPos, scope $"use of undefined value '@{entry.key}'");
		for (let entry in mForwardGlobalIds)
			Error(entry.value.mPos, scope $"use of undefined value '@{entry.key}'");
		for (let entry in mNumberedNodes)
		{
			if (entry.value.mPos >= 0)
				Error(entry.value.mPos, scope $"use of undefined metadata '!{entry.key}'");
		}
		if (mFailed)
			return;
		let replaced = (mSlots != null) ? scope:: Dictionary<MDNode, MDNode>() : null;
		NodeUniquer.Run(mModule, mNodes, replaced, mIdentifiedTypes);
		if (mSlots != null)
			SaveSlots(mSlots, replaced);
		mContext.UnwrapMetadataValues();

		let upgrade = scope AutoUpgrade(mModule);
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let tag = inst.GetMetadata((.)MDKind.TBAA);
					if (tag != null)
						inst.SetMetadata((.)MDKind.TBAA, upgrade.UpgradeTBAA(tag));
				}
			}
		}
		upgrade.UpgradeModule();
		if (!upgrade.mError.IsEmpty)
			Error(Pos, upgrade.mError);
		else
			mError.Set(upgrade.mWarning);
	}

	/// Intrinsics may be called without a declaration, and without the suffix for overloaded types.
	void DeclareIntrinsics()
	{
		let names = scope List<StringView>();
		for (let name in mForwardGlobals.Keys)
		{
			if (name.StartsWith("llvm."))
				names.Add(name);
		}
		names.Sort(scope (a, b) => a <=> b);
		let upgrade = scope AutoUpgrade(mModule);
		for (let name in names)
		{
			let forward = mForwardGlobals[name];
			let intrinsic = Intrinsic.Lookup(name);
			var use = forward.mValue.mUseList;
			while (use != null)
			{
				let current = use;
				use = use.mNext;
				let call = current.mUser as CallBase;
				if ((call == null) || (current.OperandIndex != call.NumOperands - 1))
				{
					Error(forward.mPos, "intrinsic can only be used as callee");
					return;
				}
				let overloads = scope List<IRType>();
				if ((intrinsic != null) && intrinsic.MatchSignature(call.mFunctionType, overloads))
				{
					current.Set(intrinsic.Declare(mModule, params overloads));
					continue;
				}
				let old = mModule.AddFunction(name, call.mFunctionType);
				current.Set(old);
				if (!upgrade.UpgradeDeclaration(old, let replacement))
				{
					if (!upgrade.mError.IsEmpty)
						Error(forward.mPos, upgrade.mError);
					else
						Error(forward.mPos, (intrinsic == null) ? scope:: $"unknown intrinsic '{name}'" : "invalid intrinsic signature");
					return;
				}
				upgrade.UpgradeCall(call, replacement);
				if (!upgrade.mError.IsEmpty)
				{
					Error(forward.mPos, upgrade.mError);
					return;
				}
				if (!old.HasUses)
					mModule.Erase(old);
			}
			delete forward.mValue;
			mForwardGlobals.Remove(name);
		}
	}
}
