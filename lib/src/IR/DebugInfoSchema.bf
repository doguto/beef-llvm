// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the node descriptions in llvm/lib/AsmParser/LLParser.cpp (parsing), llvm/lib/IR/AsmWriter.cpp (printing)
// and llvm/lib/IR/DebugInfoMetadata.cpp (operand order)
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.IR;

/// How the value of a field is written.
enum DIFieldType
{
	/// Any metadata.
	case Node;
	/// An integer or metadata. Integers are kept as text, except for BoundNode, which prints them as i64 constants,
	/// and Bound, whose integers stand for a constant expression.
	case SignedOrNode, UnsignedOrNode, Bound, BoundNode;
	case String, Bool, Unsigned, Signed, Integer;
	/// The operands of the node itself.
	case Operands;
	// Named numbers.
	case Tag, Encoding, Virtuality, Language, LanguageName, CallingConv, EnumKind, Macinfo, EmissionKind, NameTable, FixedPoint, Checksum;
	case Flags, SubprogramFlags;

	const StringView[?] cCodes = .("md", "int|md", "uint|md", "bound", "i64|md", "str", "bool", "uint", "int", "ap", "operands", "tag", "enc", "virt",
		"lang", "lname", "cc", "enumkind", "macinfo", "emission", "nametable", "fixed", "checksum", "flags", "spflags");

	public static DIFieldType FromCode(StringView code)
	{
		for (int i < cCodes.Count)
		{
			if (cCodes[i] == code)
				return (.)i;
		}
		Runtime.FatalError(scope $"unknown field type {code}");
	}

	public bool IsNode => this == .Node;

	static readonly (StringView, uint32)[?] cEmissionKinds = .(("NoDebug", 0), ("FullDebug", 1), ("LineTablesOnly", 2), ("DebugDirectivesOnly", 3));
	static readonly (StringView, uint32)[?] cNameTables = .(("Default", 0), ("GNU", 1), ("None", 2), ("Apple", 3));
	static readonly (StringView, uint32)[?] cFixedPoints = .(("Binary", 0), ("Decimal", 1), ("Rational", 2));
	static readonly (StringView, uint32)[?] cChecksums = .(("CSK_MD5", 1), ("CSK_SHA1", 2), ("CSK_SHA256", 3));

	/// The names a numeric field may use, and the largest number it accepts.
	public Span<(StringView, uint32)> GetNames(out uint64 max)
	{
		max = uint32.MaxValue;
		switch (this)
		{
		case .Tag: max = 0xFFFF; return DwarfNames.cTag;
		case .Encoding: max = 0xFF; return DwarfNames.cEncoding;
		case .Virtuality: max = 2; return DwarfNames.cVirtuality;
		case .Language: max = 0xFFFF; return DwarfNames.cLanguage;
		case .LanguageName: return DwarfNames.cLanguageName;
		case .CallingConv: max = 0xFF; return DwarfNames.cCallingConv;
		case .EnumKind: max = 1; return DwarfNames.cEnumKind;
		case .Macinfo: max = 0xFF; return DwarfNames.cMacinfo;
		case .EmissionKind: max = 3; return cEmissionKinds;
		case .NameTable: max = 3; return cNameTables;
		case .FixedPoint: max = 2; return cFixedPoints;
		case .Checksum: max = 3; return cChecksums;
		case .Flags: return DwarfNames.cDIFlags;
		case .SubprogramFlags: return DwarfNames.cDISPFlags;
		default: return default;
		}
	}

	/// Appends the name of a number, or the number itself when it has none.
	public void AppendNumber(uint64 value, String strBuffer)
	{
		for (let (name, number) in GetNames(?))
		{
			if (number == value)
			{
				strBuffer.Append(name);
				return;
			}
		}
		value.ToString(strBuffer);
	}

	public void AppendFlags(uint32 value, String strBuffer)
	{
		var rest = value;
		let parts = scope List<uint32>();
		if (this == .Flags)
		{
			// Accessibility and inheritance are numbers packed into two bits each.
			for (let mask in uint32[?](3, 0x30000, 0x24))
			{
				let part = rest & mask;
				if ((part == 0) || ((mask == 0x24) && (part != mask)))
					continue;
				parts.Add(part);
				rest &= ~mask;
			}
		}
		for (let (name, number) in GetNames(?))
		{
			if (((number & (number - 1)) != 0) || ((rest & number) == 0))
				continue;
			parts.Add(number);
			rest &= ~number;
		}
		for (let part in parts)
		{
			if (@part.Index > 0)
				strBuffer.Append(" | ");
			AppendNumber(part, strBuffer);
		}
		if ((rest != 0) || (value == 0))
		{
			if (!parts.IsEmpty)
				strBuffer.Append(" | ");
			rest.ToString(strBuffer);
		}
	}
}

/// A field a specialized node class accepts.
class DIFieldSpec
{
	public StringView mName;
	public DIFieldType mType;
	/// The text of a value that is not printed; empty when there is none.
	public StringView mDefault;
	/// Zero when the type decides.
	public uint64 mMax;
	public bool mRequired;
	public bool mNonNull;
	/// Printed even when the source leaves it out.
	public bool mAlways;
	/// Printed whenever the source has it, even with the default value.
	public bool mIfGiven;
}

/// A specialized node class.
class DINodeKind
{
	public StringView mName;
	/// In printing order.
	public List<DIFieldSpec> mFields = new .() ~ DeleteContainerAndItems!(_);
	/// Indices into mFields of the metadata fields, in the order that numbers the nodes they refer to.
	public List<int> mNodeOrder = new .() ~ delete _;

	/// Written out at every use instead of being numbered.
	public bool IsInline => mName == "DIExpression";

	public int IndexOf(StringView field)
	{
		for (let spec in mFields)
		{
			if (spec.mName == field)
				return @spec.Index;
		}
		return -1;
	}

	// One node class per line: the name, its fields in printing order, and after "|" the metadata fields in operand
	// order where that differs. A field is name:type, then "<" with its largest value, "=" with its default, and the
	// marks "*" required, "." not null, "!" always printed, "?" printed if given.
	const String cSchema = """
		DILocation line:uint! column:uint<65535 scope:md*.! inlinedAt:md isImplicitCode:bool=false atomGroup:uint<max atomRank:uint<255
		DIAssignID
		GenericDINode tag:tag*! header:str operands:operands
		DISubrange count:int|md?. lowerBound:int|md? upperBound:int|md? stride:int|md?
		DIGenericSubrange count:bound? lowerBound:bound? upperBound:bound? stride:bound?
		DIEnumerator name:str*! value:ap*! isUnsigned:bool=false
		DIBasicType tag:tag=DW_TAG_base_type name:str size:uint|md align:uint dataSize:uint encoding:enc=0 num_extra_inhabitants:uint flags:flags
		DIFixedPointType tag:tag=DW_TAG_base_type name:str size:uint|md align:uint encoding:enc=0 flags:flags kind:fixed! numerator:ap denominator:ap factor:int
		DIStringType tag:tag=DW_TAG_string_type name:str stringLength:md stringLengthExpression:md stringLocationExpression:md size:uint|md align:uint encoding:enc=0 | size stringLength stringLengthExpression stringLocationExpression
		DIDerivedType tag:tag*! name:str scope:md file:md line:uint baseType:md*! size:uint|md align:uint offset:uint|md flags:flags extraData:md dwarfAddressSpace:uint=4294967295? annotations:md ptrAuthKey:uint<7 ptrAuthIsAddressDiscriminated:bool! ptrAuthExtraDiscriminator:uint<65535 ptrAuthIsaPointer:bool! ptrAuthAuthenticatesNullValues:bool! | file scope size offset baseType extraData annotations
		DISubrangeType name:str scope:md file:md line:uint size:uint|md align:uint flags:flags baseType:md! lowerBound:i64|md upperBound:i64|md stride:i64|md bias:i64|md | file scope size baseType lowerBound upperBound stride bias
		DICompositeType tag:tag*! name:str scope:md file:md line:uint baseType:md size:uint|md align:uint offset:uint|md num_extra_inhabitants:uint flags:flags elements:md runtimeLang:lang=0 vtableHolder:md templateParams:md identifier:str discriminator:md dataLocation:md associated:md allocated:md rank:int|md? annotations:md specification:md enumKind:enumkind? bitStride:md | file scope size offset baseType elements vtableHolder templateParams discriminator dataLocation associated allocated rank annotations specification bitStride
		DISubroutineType flags:flags cc:cc=0 types:md*!
		DIFile filename:str*! directory:str*! checksumkind:checksum? checksum:str? source:str?
		DICompileUnit sourceLanguageName:lname? sourceLanguageVersion:uint language:lang? file:md*.! producer:str isOptimized:bool! flags:str runtimeVersion:uint! splitDebugFilename:str emissionKind:emission! enums:md retainedTypes:md globals:md imports:md macros:md dwoId:uint<max splitDebugInlining:bool=true debugInfoForProfiling:bool=false nameTableKind:nametable=Default rangesBaseAddress:bool=false sysroot:str sdk:str
		DISubprogram name:str linkageName:str scope:md! file:md line:uint type:md scopeLine:uint containingType:md virtualIndex:uint thisAdjustment:int flags:flags spFlags:spflags! unit:md templateParams:md declaration:md retainedNodes:md thrownTypes:md annotations:md targetFuncName:str keyInstructions:bool=false isLocal:bool=false isDefinition:bool=true isOptimized:bool=false virtuality:virt=DW_VIRTUALITY_none | file scope type unit declaration retainedNodes containingType templateParams thrownTypes annotations
		DILexicalBlock scope:md*.! file:md line:uint column:uint<65535 | file scope
		DILexicalBlockFile scope:md*.! file:md discriminator:uint*! | file scope
		DINamespace name:str scope:md*! exportSymbols:bool=false
		DICommonBlock scope:md*! declaration:md! name:str file:md line:uint
		DIMacro type:macinfo*! line:uint name:str* value:str
		DIMacroFile type:macinfo=DW_MACINFO_start_file line:uint file:md*! nodes:md
		DIModule scope:md*! name:str* configMacros:str includePath:str apinotes:str file:md line:uint isDecl:bool=false | file scope
		DITemplateTypeParameter name:str type:md*! defaulted:bool=false
		DITemplateValueParameter tag:tag=DW_TAG_template_value_parameter name:str type:md defaulted:bool=false value:md*!
		DIGlobalVariable name:str. linkageName:str scope:md! file:md line:uint type:md isLocal:bool! isDefinition:bool=true! declaration:md templateParams:md align:uint annotations:md
		DILocalVariable name:str arg:uint<65535 scope:md*.! file:md line:uint type:md flags:flags align:uint annotations:md
		DILabel scope:md*.! name:str* file:md* line:uint* column:uint<65535 isArtificial:bool=false coroSuspendIdx:uint<max?
		DIExpression
		DIGlobalVariableExpression var:md* expr:md*
		DIObjCProperty name:str file:md line:uint setter:str getter:str attributes:uint type:md
		DIImportedEntity tag:tag*! name:str scope:md*! entity:md file:md line:uint elements:md | scope entity file elements
		""";

	static List<DINodeKind> sKinds = Load() ~ DeleteContainerAndItems!(_);

	/// Null when there is no such class.
	public static DINodeKind Find(StringView name)
	{
		for (let kind in sKinds)
		{
			if (kind.mName == name)
				return kind;
		}
		return null;
	}

	static List<DINodeKind> Load()
	{
		let kinds = new List<DINodeKind>();
		for (let line in StringView(cSchema).Split('\n', StringSplitOptions.RemoveEmptyEntries))
		{
			let kind = new DINodeKind();
			kinds.Add(kind);
			bool inOrder = false;
			for (let word in line.Split(' ', StringSplitOptions.RemoveEmptyEntries))
			{
				if (kind.mName.IsEmpty)
					kind.mName = word;
				else if (word == "|")
					inOrder = true;
				else if (inOrder)
					kind.mNodeOrder.Add(kind.IndexOf(word));
				else
					kind.mFields.Add(ParseSpec(word));
			}
			if (!inOrder)
			{
				for (int i < kind.mFields.Count)
					kind.mNodeOrder.Add(i);
			}
		}
		return kinds;
	}

	static DIFieldSpec ParseSpec(StringView word)
	{
		let spec = new DIFieldSpec();
		let colon = word.IndexOf(':');
		spec.mName = word.Substring(0, colon);
		var rest = word.Substring(colon + 1);
		while (true)
		{
			switch (rest[rest.Length - 1])
			{
			case '*': spec.mRequired = true;
			case '.': spec.mNonNull = true;
			case '!': spec.mAlways = true;
			case '?': spec.mIfGiven = true;
			default:
				let equals = rest.IndexOf('=');
				if (equals >= 0)
				{
					spec.mDefault = rest.Substring(equals + 1);
					rest.Length = equals;
				}
				let less = rest.IndexOf('<');
				if (less >= 0)
				{
					let max = rest.Substring(less + 1);
					spec.mMax = (max == "max") ? uint64.MaxValue : uint64.Parse(max).Value;
					rest.Length = less;
				}
				spec.mType = DIFieldType.FromCode(rest);
				if (spec.mDefault.IsEmpty)
				{
					switch (spec.mType)
					{
					case .Unsigned, .UnsignedOrNode, .Signed, .Flags, .SubprogramFlags: spec.mDefault = "0";
					case .Bool: spec.mDefault = "false";
					default:
					}
				}
				return spec;
			}
			rest.Length--;
		}
	}
}
