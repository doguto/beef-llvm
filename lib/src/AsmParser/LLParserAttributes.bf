// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the attribute parts of llvm/lib/AsmParser/LLParser.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.AsmParser;

extension LLParser
{
	struct GroupUse
	{
		public Value mOwner;
		public List<uint64> mGroups;
	}

	Dictionary<uint64, AttrBuilder> mAttrGroups = new .() ~ DeleteDictionaryAndValues!(_);
	/// Groups may be defined after their uses, so they are applied at the end.
	List<GroupUse> mGroupUses = new .() ~ { for (let use in _) delete use.mGroups; delete _; };

	void UseGroups(Value owner, List<uint64> groups)
	{
		if (!groups.IsEmpty)
			mGroupUses.Add(.() { mOwner = owner, mGroups = new .(groups.GetEnumerator()) });
	}

	void ApplyGroups()
	{
		for (let use in mGroupUses)
		{
			let func = use.mOwner as IRFunction;
			let variable = use.mOwner as GlobalVariable;
			let call = use.mOwner as CallBase;
			let builder = scope AttrBuilder();
			builder.AddAll((func != null) ? func.mAttributes.mFn : (call != null) ? call.mAttributes.mFn : variable.mAttributes);
			for (let id in use.mGroups)
			{
				if (mAttrGroups.TryGetValue(id, let group))
					builder.AddAll(group);
			}
			if (func != null)
			{
				let align = builder.Get(.Alignment);
				if (align != null)
				{
					func.mAlign = align.mInt;
					builder.Remove(.Alignment);
				}
				func.mAttributes.mFn = builder.Build(mContext);
			}
			else if (call != null)
				call.mAttributes.mFn = builder.Build(mContext);
			else
				variable.mAttributes = builder.Build(mContext);
		}
	}

	void ParseAttributeGroup()
	{
		let pos = Pos;
		Next();
		if (Kind != .AttrGroupId)
		{
			ErrorHere("expected attribute group id");
			return;
		}
		let id = mLex.mToken.mUInt;
		Next();
		Expect('=');
		Expect('{');
		if (mFailed)
			return;
		// A repeated definition replaces the earlier one.
		if (mAttrGroups.GetAndRemove(id) case .Ok(let old))
			delete old.value;
		let builder = new AttrBuilder();
		mAttrGroups[id] = builder;
		ParseFunctionAttributes(builder, null);
		Expect('}');
		if (builder.IsEmpty)
			Error(pos, "attribute group has no attributes");
	}

	/// Attributes of a function, call or global variable. Inside a group, groups is null.
	void ParseFunctionAttributes(AttrBuilder builder, List<uint64> groups)
	{
		uint64 effects = IRAttribute.UniformMemory(3);
		bool hasEffects = false;
		while (!mFailed && !IsPunct('}'))
		{
			let pos = Pos;
			if (Kind == .String)
			{
				ParseStringAttribute(builder);
				continue;
			}
			if (Kind == .AttrGroupId)
			{
				if (groups == null)
				{
					ErrorHere("cannot have an attribute group reference in an attribute group");
					return;
				}
				groups.Add(mLex.mToken.mUInt);
				Next();
				continue;
			}
			if ((Kind == .Keyword) && LegacyMemory(mLex.mToken.mText, let mask))
			{
				effects &= mask;
				hasEffects = true;
				Next();
				continue;
			}
			if (!AttrKind.FromName(Word, let kind))
			{
				if (groups == null)
					ErrorHere("unterminated attribute group");
				break;
			}
			// "align N" after a function's attributes is parsed here as well.
			ParseAttribute(kind, builder, groups == null);
			if (!kind.AppliesToFunction && (kind != .Alignment))
				Error(pos, "this attribute does not apply to functions");
		}
		if (hasEffects && (effects != IRAttribute.UniformMemory(3)))
			builder.Add(new .(.Memory, effects));
	}

	/// Spellings from before the memory attribute.
	static bool LegacyMemory(StringView word, out uint64 mask)
	{
		switch (word)
		{
		case "readnone": mask = 0;
		case "readonly": mask = IRAttribute.UniformMemory(1);
		case "writeonly": mask = IRAttribute.UniformMemory(2);
		case "argmemonly": mask = 3;
		case "inaccessiblememonly": mask = 3 << 2;
		case "inaccessiblemem_or_argmemonly": mask = 3 | (3 << 2);
		default:
			mask = 0;
			return false;
		}
		return true;
	}

	void ParseStringAttribute(AttrBuilder builder)
	{
		let key = ParseString();
		let value = Eat('=') ? ParseString() : "";
		builder.Add(new .(key, value));
	}

	/// Attributes of a parameter or return value; null when there are none.
	AttributeSet ParseParamAttributes(bool isParam)
	{
		let builder = scope AttrBuilder();
		while (!mFailed)
		{
			let pos = Pos;
			if (Kind == .String)
				ParseStringAttribute(builder);
			else if (EatWord("nocapture"))
				builder.Add(new .(.Captures, 0));
			else if ((Kind == .Keyword) && AttrKind.FromName(mLex.mToken.mText, let kind))
			{
				ParseAttribute(kind, builder, false);
				if (isParam ? !kind.AppliesToParam : !kind.AppliesToReturn)
					Error(pos, isParam ? "this attribute does not apply to parameters" : "this attribute does not apply to return values");
			}
			else
				break;
		}
		return mFailed ? null : builder.Build(mContext);
	}

	void ParseAttribute(AttrKind kind, AttrBuilder builder, bool inGroup)
	{
		if (kind.IsTypeAttr)
		{
			Next();
			Expect('(');
			let type = ParseType();
			Expect(')');
			builder.Add(new .(kind, 0, type));
			return;
		}
		if ((kind == .Memory) || (kind == .Captures))
		{
			// Turned on before the parenthesis is behind us, since "ret:" may follow it directly.
			mLex.mIgnoreColon = true;
			Next();
			Expect('(');
			let value = (kind == .Memory) ? ParseMemory() : ParseCaptures();
			mLex.mIgnoreColon = false;
			Expect(')');
			builder.Add(new .(kind, value));
			return;
		}
		let pos = Pos;
		if ((kind == .Alignment) && !inGroup)
		{
			builder.Add(new .(kind, ParseOptionalAlignment(true)));
			return;
		}
		Next();
		uint64 value = 0;
		switch (kind)
		{
		case .Alignment:
			Expect('=');
			value = ParseUInt32();
			CheckAlignment(pos, value);
		case .StackAlignment:
			if (inGroup)
			{
				Expect('=');
				value = ParseUInt32();
			}
			else
				value = ParseParenthesized();
			if (!MathExtras.IsPowerOf2(value))
				Error(pos, "stack alignment is not a power of two");
		case .Dereferenceable, .DereferenceableOrNull:
			if (inGroup && Eat('='))
				value = ParseUInt64();
			else
				value = ParseParenthesized();
			if (value == 0)
				Error(pos, "dereferenceable bytes must be non-zero");
		case .AllocSize, .VScaleRange:
			Expect('(');
			let first = ParseUInt32();
			var second = (kind == .AllocSize) ? IRAttribute.cAbsent : first;
			if (Eat(','))
			{
				let secondPos = Pos;
				second = ParseUInt32();
				if ((kind == .AllocSize) && (second == first))
					Error(secondPos, "'allocsize' indices can't refer to the same parameter");
			}
			if ((kind == .VScaleRange) && (second == 0))
				second = IRAttribute.cAbsent;
			Expect(')');
			value = IRAttribute.PackPair(first, second);
		case .UWTable:
			value = 2;
			if (Eat('('))
			{
				if (EatWord("sync"))
					value = 1;
				else
					ExpectWord("async");
				Expect(')');
			}
		case .AllocKind:
			Expect('(');
			let text = ParseString();
			for (let part in text.Split(','))
			{
				int index = 0;
				while ((index < IRAttribute.cAllocKinds.Count) && (IRAttribute.cAllocKinds[index] != part))
					index++;
				if (index == IRAttribute.cAllocKinds.Count)
					Error(pos, scope $"unknown allockind {part}");
				value |= (uint64)1 << index;
			}
			Expect(')');
		case .NoFPClass:
			Expect('(');
			value = ParseFPClasses();
			Expect(')');
		case .Range:
			Expect('(');
			let typePos = Pos;
			let type = ParseType();
			if (!type.IsInteger)
			{
				Error(typePos, "the range must have integer type!");
				return;
			}
			let low = ParseAPInt(type.BitWidth);
			Expect(',');
			let high = ParseAPInt(type.BitWidth);
			if ((low == high) && !low.IsZero)
				ErrorHere("the range represent the empty set but limits aren't 0!");
			Expect(')');
			AddBounds(builder, kind, scope APInt[](low, high));
			return;
		case .Initializes:
			let bounds = scope List<APInt>();
			Expect('(');
			repeat
			{
				Expect('(');
				bounds.Add(ParseAPInt(64));
				Expect(',');
				bounds.Add(ParseAPInt(64));
				if (bounds[bounds.Count - 2] == bounds.Back)
					ErrorHere("the range should not represent the full or empty set!");
				Expect(')');
			}
			while (Eat(','));
			Expect(')');
			for (int i = 1; i < bounds.Count; i++)
			{
				if (!bounds[i - 1].SLt(bounds[i]))
					Error(pos, "Invalid (unordered or overlapping) range list");
			}
			AddBounds(builder, kind, bounds);
			return;
		default:
		}
		builder.Add(new .(kind, value));
	}

	static void AddBounds(AttrBuilder builder, AttrKind kind, Span<APInt> bounds)
	{
		let attr = new IRAttribute(kind);
		attr.mBounds = new .()..AddRange(bounds);
		builder.Add(attr);
	}

	uint64 ParseParenthesized()
	{
		Expect('(');
		let value = ParseUInt64();
		Expect(')');
		return value;
	}

	static int IndexOf(Span<StringView> names, StringView name)
	{
		for (int i < names.Length)
		{
			if (names[i] == name)
				return i;
		}
		return -1;
	}

	uint64 ParseMemory()
	{
		uint64 effects = 0;
		bool seenLocation = false;
		repeat
		{
			var word = TakeWord();
			int location = -1;
			for (int i < IRAttribute.cMemoryLocations.Count)
			{
				if (!word.IsEmpty && (IRAttribute.cMemoryLocations[i] == word))
					location = i;
			}
			if (location >= 0)
			{
				Expect(':');
				word = TakeWord();
			}
			uint64 access = 0;
			switch (word)
			{
			case "none": access = 0;
			case "read": access = 1;
			case "write": access = 2;
			case "readwrite": access = 3;
			default: ErrorHere((location >= 0) ? "expected access kind (none, read, write, readwrite)" :
				"expected memory location (argmem, inaccessiblemem, errnomem) or access kind (none, read, write, readwrite)");
			}
			if (location >= 0)
			{
				effects = (effects & ~((uint64)3 << (location * 2))) | (access << (location * 2));
				seenLocation = true;
			}
			else
			{
				if (seenLocation)
					ErrorHere("default access kind must be specified first");
				effects = IRAttribute.UniformMemory(access);
			}
		}
		while (Eat(','));
		return effects;
	}

	uint64 ParseCaptures()
	{
		uint64 other = 0;
		uint64 ret = 0;
		bool hasRet = false, seenComponent = false;
		repeat
		{
			if (EatWord("ret"))
			{
				Expect(':');
				if (hasRet)
					ErrorHere("duplicate 'ret' location");
				hasRet = true;
				seenComponent = false;
			}
			let current = hasRet ? ret : other;
			let word = TakeWord();
			uint64 component = 0;
			switch (word)
			{
			case "none":
			case "address_is_null": component = IRAttribute.cCaptureAddressIsNull;
			case "address": component = IRAttribute.cCaptureAddress;
			case "provenance": component = IRAttribute.cCaptureProvenance;
			case "read_provenance": component = IRAttribute.cCaptureReadProvenance;
			default: ErrorHere("expected one of 'none', 'address', 'address_is_null', 'provenance' or 'read_provenance'");
			}
			if (seenComponent && ((component == 0) || (current == 0)))
				ErrorHere("cannot use 'none' with other component");
			seenComponent = true;
			if (hasRet)
				ret |= component;
			else
				other |= component;
		}
		while (Eat(','));
		return other | ((hasRet ? ret : other) << 4);
	}

	uint64 ParseFPClasses()
	{
		if (Kind == .Integer)
		{
			let pos = Pos;
			let value = ParseUInt64();
			if ((value == 0) || (value > 0x3FF))
				Error(pos, "invalid mask value for 'nofpclass'");
			return value;
		}
		uint64 classes = 0;
		repeat
		{
			let word = TakeWord();
			uint32 bits = 0;
			for (let (name, mask) in IRAttribute.cFPClasses)
			{
				if (name == word)
					bits = mask;
			}
			if (bits == 0)
				ErrorHere("expected nofpclass test mask");
			classes |= bits;
		}
		while (!mFailed && !IsPunct(')'));
		return classes;
	}
}
