// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the debug info parts of llvm/lib/Bitcode/Writer/BitcodeWriter.cpp and llvm/lib/Bitcode/Reader/MetadataLoader.cpp,
// and of the operand orders in llvm/lib/IR/DebugInfoMetadata.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

enum DIItemKind
{
	/// A number, or the id of metadata plus one.
	case Field;
	/// A bit of the record's first element.
	case HeadBit;
	case Zero;
	/// One more than the number; 0 when the field is absent.
	case PlusOne;
	/// The id of metadata that cannot be null.
	case Id;
	/// Absent is written as 32 or 64 one bits.
	case OrMax32, OrMax64;
	/// Left out when absent.
	case Optional;
	/// Two elements or more: the sizes in words and bits, then the words.
	case Wide;
	/// The five ptrAuth fields in one number.
	case PtrAuth;
	/// The language in one of its two forms.
	case Language;
}

struct DIItem
{
	public DIItemKind mKind;
	/// Index in DINodeKind.mFields, or -1.
	public int mField;
	/// HeadBit only.
	public int mBit;
}

/// How a specialized node class looks in bitcode.
class DIRecord
{
	public uint32 mCode;
	/// The first element, apart from bit 0, which says that the node is distinct.
	public uint64 mHead;
	/// Old records may be shorter than the current ones.
	public int mMinLength;
	public DINodeKind mKind;
	public List<DIItem> mItems = new .() ~ delete _;
	/// Indices of the fields that refer to metadata in memory, strings included, in upstream's operand order.
	public List<int> mOperands = new .() ~ delete _;

	// Class, record code, first element, least number of elements, the elements after the first, and after "|" the operands
	// where they are not simply the metadata among the elements. A suffix on an element gives its DIItemKind:
	// "@n" HeadBit, "+" PlusOne, "!" Id, "^" OrMax32, "^^" OrMax64, "?" Optional, "#" Wide.
	const String cTable = """
		DILocation 7 0 5 line column scope! inlinedAt isImplicitCode atomGroup atomRank
		DIAssignID 47 0 1
		DISubrange 13 4 3 count lowerBound upperBound stride
		DIGenericSubrange 45 0 5 count lowerBound upperBound stride
		DIBasicType 15 2 6 tag name size align encoding flags num_extra_inhabitants dataSize
		DIFixedPointType 49 2 11 tag name size align encoding flags kind factor numerator# denominator#
		DIStringType 41 2 8 tag name stringLength stringLengthExpression stringLocationExpression size align encoding | name size stringLength stringLengthExpression stringLocationExpression
		DIDerivedType 17 2 12 tag name file line scope baseType size align offset flags extraData dwarfAddressSpace+ annotations %ptrauth | file scope name size offset baseType extraData annotations
		DISubrangeType 48 2 13 name file line scope size align flags baseType lowerBound upperBound stride bias | file scope name size baseType lowerBound upperBound stride bias
		DICompositeType 18 6 16 tag name file line scope baseType size align offset flags elements runtimeLang vtableHolder templateParams identifier discriminator dataLocation associated allocated rank annotations num_extra_inhabitants specification enumKind^ bitStride | file scope name size offset baseType elements vtableHolder templateParams identifier discriminator dataLocation associated allocated rank annotations specification bitStride
		DISubroutineType 19 2 3 flags types cc
		DIFile 16 0 3 filename directory checksumkind checksum source?
		DICompileUnit 20 0 14 %language file producer isOptimized flags runtimeVersion splitDebugFilename emissionKind enums retainedTypes 0 globals imports dwoId macros splitDebugInlining debugInfoForProfiling nameTableKind rangesBaseAddress sysroot sdk sourceLanguageVersion | file producer flags splitDebugFilename enums retainedTypes globals imports macros sysroot sdk
		DISubprogram 21 6 18 scope name linkageName file line type scopeLine containingType spFlags virtualIndex flags unit templateParams declaration retainedNodes thisAdjustment thrownTypes annotations targetFuncName keyInstructions | file scope name linkageName type unit declaration retainedNodes containingType templateParams thrownTypes annotations targetFuncName
		DILexicalBlock 22 0 5 scope file line column | file scope
		DILexicalBlockFile 23 0 4 scope file discriminator | file scope
		DINamespace 24 0 3 exportSymbols@1 scope name
		DICommonBlock 44 0 6 scope declaration name file line
		DIMacro 33 0 5 type line name value
		DIMacroFile 34 0 5 type line file nodes
		DIModule 32 0 6 file scope name configMacros includePath apinotes line isDecl
		DITemplateTypeParameter 25 0 3 name type defaulted
		DITemplateValueParameter 26 0 5 tag name type defaulted value
		DIGlobalVariable 27 4 11 scope name linkageName file line type isLocal isDefinition declaration templateParams align annotations | scope name file type name linkageName declaration templateParams annotations
		DILocalVariable 28 2 8 scope name file line type arg flags align annotations
		DILabel 40 0 5 isArtificial@1 scope name file line column coroSuspendIdx^^
		DIGlobalVariableExpression 37 0 3 var expr
		DIObjCProperty 30 0 8 name file line setter getter attributes type | name file getter setter type
		DIImportedEntity 31 0 6 tag scope entity line name file elements | scope entity name file elements
		""";

	/// Filled on first use, as it needs the static tables of DINodeKind.
	static List<DIRecord> sRecords ~ { if (_ != null) DeleteContainerAndItems!(_); };
	static List<DIRecord> Records => sRecords ?? (sRecords = Load());

	static List<DIRecord> Load()
	{
		let records = new List<DIRecord>();
		for (let line in StringView(cTable).Split('\n', StringSplitOptions.RemoveEmptyEntries))
		{
			let record = new DIRecord();
			records.Add(record);
			bool inOperands = false;
			for (let part in line.Split(' ', StringSplitOptions.RemoveEmptyEntries))
			{
				switch (@part.MatchIndex)
				{
				case 0: record.mKind = DINodeKind.Find(part);
				case 1: record.mCode = uint32.Parse(part);
				case 2: record.mHead = uint64.Parse(part);
				case 3: record.mMinLength = int.Parse(part);
				default:
					if (part == "|")
						inOperands = true;
					else if (inOperands)
						record.mOperands.Add(record.mKind.IndexOf(part));
					else
						record.mItems.Add(record.ParseItem(part));
				}
			}
			if (inOperands)
				continue;
			for (let item in record.mItems)
			{
				if ((item.mField >= 0) && IsMetadata(record.mKind.mFields[item.mField].mType))
					record.mOperands.Add(item.mField);
			}
		}
		return records;
	}

	typealias SuffixKind = (StringView mSuffix, DIItemKind mKind);

	DIItem ParseItem(StringView text)
	{
		if (text == "0")
			return .() { mKind = .Zero, mField = -1 };
		if (text == "%ptrauth")
			return .() { mKind = .PtrAuth, mField = -1 };
		if (text == "%language")
			return .() { mKind = .Language, mField = -1 };
		let bit = text.IndexOf('@');
		if (bit >= 0)
			return .() { mKind = .HeadBit, mField = mKind.IndexOf(text.Substring(0, bit)), mBit = int.Parse(text.Substring(bit + 1)) };
		for (let (suffix, kind) in SuffixKind[?](("+", .PlusOne), ("!", .Id), ("^^", .OrMax64), ("^", .OrMax32), ("?", .Optional), ("#", .Wide)))
		{
			if (text.EndsWith(suffix))
				return .() { mKind = kind, mField = mKind.IndexOf(text.Substring(0, text.Length - suffix.Length)) };
		}
		return .() { mField = mKind.IndexOf(text) };
	}

	/// Null for classes with a layout of their own: GenericDINode, DIEnumerator and DIExpression.
	public static DIRecord Find(DINodeKind kind)
	{
		for (let record in Records)
		{
			if (record.mKind == kind)
				return record;
		}
		return null;
	}

	public static DIRecord Find(uint32 code)
	{
		for (let record in Records)
		{
			if (record.mCode == code)
				return record;
		}
		return null;
	}

	/// Held as metadata by upstream. The other types are plain numbers.
	public static bool IsMetadata(DIFieldType type) => (type <= .String);

	/// The text of a string field without quotes and escapes.
	public static void Unquote(StringView text, String strBuffer)
	{
		for (int i = 1; i < text.Length - 1; i++)
		{
			if (text[i] != '\\')
				strBuffer.Append(text[i]);
			else if (text[i + 1] == '\\')
				strBuffer.Append(text[++i]);
			else
			{
				strBuffer.Append((char8)(StringExtrasDigit(text[i + 1]) * 16 + StringExtrasDigit(text[i + 2])));
				i += 2;
			}
		}
	}

	static int StringExtrasDigit(char8 c) => BeefLLVM.Support.StringExtras.DigitValue(c);

	/// The metadata upstream keeps in a field. Null when there is none.
	public static Metadata GetMetadata(Context context, MDNode node, DIFieldSpec spec)
	{
		let field = node.GetField(spec.mName);
		if (field == null)
			return null;
		if (field.mText == null)
			return field.mNode;
		if (spec.mType == .String)
		{
			let text = Unquote(field.mText, .. scope .());
			// Only the source of a file tells an empty string from none.
			return (text.IsEmpty && (spec.mName != "source")) ? null : context.GetMDString(text);
		}
		let number = (field.mText.StartsWith('-')) ? (uint64)int64.Parse(field.mText).Value : uint64.Parse(field.mText).Value;
		if (spec.mType != .Bound)
			return context.GetValueMetadata(context.GetInt(context.Int64Type, number));
		let expression = context.CreateNode();
		expression.mKind = DINodeKind.Find("DIExpression");
		expression.mFields = new .();
		expression.mFields.Add(new DIField() { mName = "", mText = new $"DW_OP_consts, {number}" });
		return context.UniqueNode(expression);
	}

	/// The number a text stands for: a plain number, a name, or flags joined by "|".
	public static uint64 ParseNumber(DIFieldType type, StringView text)
	{
		if (text.IsEmpty || (text == "false"))
			return 0;
		if (text == "true")
			return 1;
		uint64 result = 0;
		let names = type.GetNames(?);
		for (let part in text.Split(" | "))
		{
			if (part[0].IsDigit)
				result |= uint64.Parse(part);
			else if (part[0] == '-')
				result |= (uint64)int64.Parse(part).Value;
			else
			{
				for (let (name, number) in names)
				{
					if (name == part)
					{
						result |= number;
						break;
					}
				}
			}
		}
		return result;
	}

	/// False when the field is absent, in which case value is the default.
	public static bool GetNumber(MDNode node, DIFieldSpec spec, out uint64 value)
	{
		let field = node.GetField(spec.mName);
		value = ParseNumber(spec.mType, (field != null) ? field.mText : spec.mDefault);
		return field != null;
	}

	public static uint64 GetNumber(MDNode node, StringView name)
	{
		GetNumber(node, node.mKind.mFields[node.mKind.IndexOf(name)], let value);
		return value;
	}

	/// The integer as the parser of the text form sizes it: with as few bits as possible, but at least one.
	public static APInt ParseInteger(StringView text)
	{
		let negative = text.StartsWith('-');
		let digits = negative ? text.Substring(1) : text;
		let width = digits.Length * 64 / 19 + 3;
		var value = APInt.Zero(width);
		let ten = APInt(width, 10);
		for (let c in digits.RawChars)
			value = value * ten + APInt(width, (uint64)(c - '0'));
		if (negative)
		{
			value = -value;
			return value.Trunc(Math.Max(value.SignificantBits, 1));
		}
		return value.Trunc(Math.Max(value.ActiveBits, 1));
	}

	/// The elements of an expression, from its canonical text.
	public static void GetElements(MDNode expression, List<uint64> elements)
	{
		if (expression.mFields == null)
			return;
		for (let word in expression.mFields[0].mText.Split(", "))
		{
			if (word[0].IsDigit)
			{
				elements.Add(uint64.Parse(word));
				continue;
			}
			let names = word.StartsWith("DW_ATE_") ? DIFieldType.Encoding.GetNames(?) : BeefLLVM.BinaryFormat.DwarfNames.cOperation;
			for (let (name, number) in names)
			{
				if (name == word)
				{
					elements.Add(number);
					break;
				}
			}
		}
	}
}
