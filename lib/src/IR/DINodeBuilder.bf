// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the rules for fields in llvm/lib/AsmParser/LLParser.cpp and llvm/lib/IR/AsmWriter.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// Fills in a specialized node from the values of its fields. Fields left alone get their defaults.
class DINodeBuilder
{
	/// What is given about one field.
	public class FieldValue
	{
		public bool mSeen;
		public Metadata mNode;
		/// Set for everything but metadata.
		public String mText = new .() ~ delete _;
		public uint64 mNumber;

		public void SetNumber(DIFieldType type, uint64 value)
		{
			mNumber = value;
			mText.Clear();
			type.AppendNumber(value, mText);
		}
	}

	MDNode mNode;
	DINodeKind mKind;
	/// In the order of DINodeKind.mFields.
	public FieldValue[] mValues ~ DeleteContainerAndItems!(_);
	public String mError = new .() ~ delete _;

	/// The kind of the node must be set, and whether it is distinct.
	public this(MDNode node)
	{
		mNode = node;
		mKind = node.mKind;
		mValues = new .[mKind.mFields.Count];
		for (var value in ref mValues)
			value = new .();
	}

	void Error(StringView message)
	{
		if (mError.IsEmpty)
			mError.Set(message);
	}

	/// Marks for AdjustFields; no field that gets one can have such a text itself.
	const StringView cHidden = "<hidden>";
	const StringView cShownZero = "<0>";

	/// The rules that involve more than one field.
	void AdjustFields()
	{
		FieldValue Get(StringView name) => mValues[mKind.IndexOf(name)];

		switch (mKind.mName)
		{
		case "DIEnumerator":
			if ((Get("isUnsigned").mText == "true") && Get("value").mText.StartsWith('-'))
				Error("unsigned enumerator with negative value");
		case "DIFile":
			if (Get("checksumkind").mSeen != Get("checksum").mSeen)
				Error("'checksumkind' and 'checksum' must be provided together");
		case "DICompileUnit":
			let isNamed = Get("sourceLanguageName").mSeen;
			if (!isNamed && !Get("language").mSeen)
				Error("missing one of 'language' or 'sourceLanguageName', required for !DICompileUnit");
			if (isNamed && Get("language").mSeen)
				Error("can only specify one of 'language' and 'sourceLanguageName' on !DICompileUnit");
			if (Get("sourceLanguageVersion").mSeen && !isNamed)
				Error("'sourceLanguageVersion' requires an associated 'sourceLanguageName' on !DICompileUnit");
		case "DIDerivedType":
			let key = Get("ptrAuthKey");
			if (key.mText.IsEmpty || (key.mText == "0"))
			{
				for (let name in StringView[?]("ptrAuthIsAddressDiscriminated", "ptrAuthExtraDiscriminator", "ptrAuthIsaPointer", "ptrAuthAuthenticatesNullValues"))
					Get(name).mText.Set(cHidden);
			}
		case "DIFixedPointType":
			if (Get("kind").mText == "Rational")
			{
				Get("factor").mText.Set(cHidden);
				for (let name in StringView[?]("numerator", "denominator"))
				{
					if (Get(name).mText.IsEmpty)
						Get(name).mText.Set("0");
				}
			}
			else
			{
				Get("numerator").mText.Set(cHidden);
				Get("denominator").mText.Set(cHidden);
			}
		case "DIMacroFile": Get("type").mText.Set(cHidden);
		case "DISubprogram":
			let flags = Get("spFlags");
			let virtuality = Get("virtuality");
			if (!flags.mSeen)
			{
				uint32 bits = (uint32)virtuality.mNumber;
				if (Get("isLocal").mText == "true")
					bits |= 4;
				if (Get("isDefinition").mText != "false")
					bits |= 8;
				if (Get("isOptimized").mText == "true")
					bits |= 0x10;
				flags.mNumber = bits;
				flags.mText.Clear();
				DIFieldType.SubprogramFlags.AppendFlags(bits, flags.mText);
			}
			if (((flags.mNumber & 8) != 0) && !mNode.mDistinct)
				Error("missing 'distinct', required for !DISubprogram that is a Definition");
			// A virtual function shows its index even when that is zero.
			if (((flags.mNumber & 3) != 0) && (Get("virtualIndex").mText.IsEmpty || (Get("virtualIndex").mText == "0")))
				Get("virtualIndex").mText.Set(cShownZero);
			for (let name in StringView[?]("isLocal", "isDefinition", "isOptimized", "virtuality"))
				Get(name).mText.Set(cHidden);
		default:
		}
	}

	/// Prints constants in fields that allow plain numbers the same way as those numbers.
	public static void NormalizeInteger(DIFieldSpec spec, FieldValue value)
	{
		if (spec.mType == .BoundNode)
			return;
		if (let expression = value.mNode as MDNode)
		{
			if ((spec.mType != .Bound) || (expression.mKind == null) || !expression.mKind.IsInline || (expression.mFields == null))
				return;
			let words = scope List<StringView>();
			for (let word in expression.mFields[0].mText.Split(", "))
				words.Add(word);
			let isConstant = (words[0] == "DW_OP_consts") && ((words.Count == 2) || (((words.Count == 3) || (words.Count == 6)) &&
				(words[2] == "DW_OP_stack_value") && ((words.Count == 3) || (words[3] == "DW_OP_LLVM_fragment"))));
			if (!isConstant)
				return;
			((int64)uint64.Parse(words[1]).Value).ToString(value.mText);
			value.mNode = null;
			return;
		}
		let constant = value.mNode as ValueAsMetadata;
		let number = (constant != null) ? constant.Value as ConstantInt : null;
		if ((number == null) || (number.mValue.SignificantBits > 64) || (spec.mType == .Bound))
			return;
		value.mNode = null;
		if (spec.mType == .UnsignedOrNode)
			number.ZExtValue.ToString(value.mText);
		else
			number.SExtValue.ToString(value.mText);
	}

	/// False, with mError set, when the fields do not fit together.
	public bool Finish()
	{
		AdjustFields();
		if (!mError.IsEmpty)
			return false;
		for (let spec in mKind.mFields)
		{
			let value = mValues[@spec.Index];
			if ((spec.mType == .Operands) || (value.mText == cHidden))
				continue;
			let isNode = (value.mNode != null) || spec.mType.IsNode;
			bool isPrinted;
			if (isNode)
				isPrinted = (value.mNode != null) || spec.mAlways;
			else if (value.mText == cShownZero)
			{
				value.mText.Set("0");
				isPrinted = true;
			}
			else
			{
				if (!value.mSeen && value.mText.IsEmpty)
				{
					value.mText.Set(spec.mDefault);
					if (value.mText.IsEmpty && spec.mAlways && !(spec.mType.GetNames(?).IsEmpty))
						spec.mType.AppendNumber(0, value.mText);
				}
				isPrinted = spec.mAlways || (spec.mIfGiven ? (value.mSeen && (spec.mDefault.IsEmpty || (value.mText != spec.mDefault))) :
					((value.mText != spec.mDefault) && !((spec.mDefault == "0") && value.mText.IsEmpty)));
			}
			let isHidden = !isPrinted && value.mSeen && (spec.mType == .UnsignedOrNode);
			if (!isPrinted && !isHidden)
				continue;
			if (mNode.mFields == null)
				mNode.mFields = new .();
			let field = new DIField() { mName = spec.mName, mNode = value.mNode, mHidden = isHidden };
			if (!isNode)
			{
				field.mText = new .();
				if (spec.mType == .String)
				{
					field.mText.Append('"');
					StringExtras.AppendEscaped(field.mText, value.mText);
					field.mText.Append('"');
				}
				else
					field.mText.Append(value.mText);
			}
			mNode.mFields.Add(field);
		}
		return true;
	}
}
