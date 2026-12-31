// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/{ELFAttributes,ELFAttrParserCompact,ELFAttrParserExtended}.cpp and the attribute tables of ARM, AArch64, Hexagon, MSP430 and RISC-V there
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// An attribute of the sections that say what an object file was built for.
struct ELFAttribute
{
	public enum Kind
	{
		case Unhandled, Integer, String, Enumeration, Profile, AlignNeeded, AlignPreserved, Compatibility, NoDefaults, AlsoCompatible, StackAlign, AtomicABI;
	}

	public uint32 mTag;
	public StringView mName;
	public Kind mKind;
	/// The descriptions of the values from zero on, separated by bars.
	public StringView mValues;
	/// How messages call the attribute if that is not its name.
	public StringView mLabel;

	public this(uint32 tag, StringView name, Kind kind)
	{
		mTag = tag;
		mName = name;
		mKind = kind;
		mValues = "";
		mLabel = name;
	}

	public this(uint32 tag, StringView name, StringView values, StringView label = "")
	{
		mTag = tag;
		mName = name;
		mKind = .Enumeration;
		mValues = values;
		mLabel = label.IsEmpty ? name : label;
	}

	/// The description of a value. False if there is none; it can be empty.
	public bool Describe(uint64 value, out StringView text)
	{
		var rest = value;
		for (let part in mValues.Split('|'))
		{
			if (rest-- == 0)
			{
				text = part;
				return true;
			}
		}
		text = "";
		return false;
	}
}

/// What the attributes of each vendor mean.
static class ELFAttributeTables
{
	public static readonly ELFAttribute[?] cARM = .(
		.(1, "File", .Unhandled),
		.(2, "Section", .Unhandled),
		.(3, "Symbol", .Unhandled),
		.(4, "CPU_raw_name", .String),
		.(5, "CPU_name", .String),
		.(6, "CPU_arch", "Pre-v4|ARM v4|ARM v4T|ARM v5T|ARM v5TE|ARM v5TEJ|ARM v6|ARM v6KZ|ARM v6T2|ARM v6K|ARM v7|ARM v6-M|ARM v6S-M|ARM v7E-M|ARM v8-A|ARM v8-R|ARM v8-M Baseline|ARM v8-M Mainline||||ARM v8.1-M Mainline|ARM v9-A"),
		.(7, "CPU_arch_profile", .Profile),
		.(8, "ARM_ISA_use", "Not Permitted|Permitted"),
		.(9, "THUMB_ISA_use", "Not Permitted|Thumb-1|Thumb-2|Permitted"),
		.(10, "FP_arch", "Not Permitted|VFPv1|VFPv2|VFPv3|VFPv3-D16|VFPv4|VFPv4-D16|ARMv8-a FP|ARMv8-a FP-D16"),
		.(11, "WMMX_arch", "Not Permitted|WMMXv1|WMMXv2"),
		.(12, "Advanced_SIMD_arch", "Not Permitted|NEONv1|NEONv2+FMA|ARMv8-a NEON|ARMv8.1-a NEON"),
		.(48, "MVE_arch", "Not Permitted|MVE integer|MVE integer and float"),
		.(13, "PCS_config", "None|Bare Platform|Linux Application|Linux DSO|Palm OS 2004|Reserved (Palm OS)|Symbian OS 2004|Reserved (Symbian OS)"),
		.(14, "ABI_PCS_R9_use", "v6|Static Base|TLS|Unused"),
		.(15, "ABI_PCS_RW_data", "Absolute|PC-relative|SB-relative|Not Permitted"),
		.(16, "ABI_PCS_RO_data", "Absolute|PC-relative|Not Permitted"),
		.(17, "ABI_PCS_GOT_use", "Not Permitted|Direct|GOT-Indirect"),
		.(18, "ABI_PCS_wchar_t", "Not Permitted|Unknown|2-byte|Unknown|4-byte"),
		.(19, "ABI_FP_rounding", "IEEE-754|Runtime"),
		.(20, "ABI_FP_denormal", "Unsupported|IEEE-754|Sign Only"),
		.(21, "ABI_FP_exceptions", "Not Permitted|IEEE-754"),
		.(22, "ABI_FP_user_exceptions", "Not Permitted|IEEE-754"),
		.(23, "ABI_FP_number_model", "Not Permitted|Finite Only|RTABI|IEEE-754"),
		.(24, "ABI_align_needed", .AlignNeeded),
		.(25, "ABI_align_preserved", .AlignPreserved),
		.(26, "ABI_enum_size", "Not Permitted|Packed|Int32|External Int32"),
		.(27, "ABI_HardFP_use", "Tag_FP_arch|Single-Precision|Reserved|Tag_FP_arch (deprecated)"),
		.(28, "ABI_VFP_args", "AAPCS|AAPCS VFP|Custom|Not Permitted"),
		.(29, "ABI_WMMX_args", "AAPCS|iWMMX|Custom"),
		.(30, "ABI_optimization_goals", "None|Speed|Aggressive Speed|Size|Aggressive Size|Debugging|Best Debugging"),
		.(31, "ABI_FP_optimization_goals", "None|Speed|Aggressive Speed|Size|Aggressive Size|Accuracy|Best Accuracy"),
		.(32, "compatibility", .Compatibility),
		.(34, "CPU_unaligned_access", "Not Permitted|v6-style"),
		.(36, "FP_HP_extension", "If Available|Permitted"),
		.(38, "ABI_FP_16bit_format", "Not Permitted|IEEE-754|VFPv3"),
		.(42, "MPextension_use", "Not Permitted|Permitted"),
		.(44, "DIV_use", "If Available|Not Permitted|Permitted"),
		.(46, "DSP_extension", "Not Permitted|Permitted"),
		.(50, "PAC_extension", "Not Permitted|Permitted in NOP space|Permitted"),
		.(52, "BTI_extension", "Not Permitted|Permitted in NOP space|Permitted"),
		.(74, "BTI_use", "Not Used|Used"),
		.(76, "PACRET_use", "Not Used|Used"),
		.(64, "nodefaults", .NoDefaults),
		.(65, "also_compatible_with", .AlsoCompatible),
		.(66, "T2EE_use", "Not Permitted|Permitted"),
		.(67, "conformance", .Unhandled),
		.(68, "Virtualization_use", "Not Permitted|TrustZone|Virtualization Extensions|TrustZone + Virtualization Extensions"));

	public static readonly ELFAttribute[?] cHexagon = .(
		.(4, "arch", .Integer),
		.(5, "hvx_arch", .Integer),
		.(6, "hvx_ieeefp", .Integer),
		.(7, "hvx_qfloat", .Integer),
		.(8, "zreg", .Integer),
		.(9, "audio", .Integer),
		.(10, "cabac", .Integer));

	public static readonly ELFAttribute[?] cMSP430 = .(
		.(4, "ISA", "None|MSP430|MSP430X"),
		.(6, "Code_Model", "None|Small|Large", "Code Model"),
		.(8, "Data_Model", "None|Small|Large|Restricted", "Data Model"),
		.(10, "Enum_Size", "None|Small|Integer|Don't Care", "Enum Size"));

	public static readonly ELFAttribute[?] cRISCV = .(
		.(4, "stack_align", .StackAlign),
		.(5, "arch", .String),
		.(6, "unaligned_access", "No unaligned access|Unaligned access", "Unaligned_access"),
		.(8, "priv_spec", .Integer),
		.(10, "priv_spec_minor", .Integer),
		.(12, "priv_spec_revision", .Integer),
		.(14, "atomic_abi", .AtomicABI));
}

/// Reads attribute sections and prints them, if there is a printer.
class ELFAttributeParser
{
	const uint8 cFormatVersion = (.)'A';

	Span<ELFAttribute> mAttributes;
	StringView mVendor;
	ScopedPrinter W;
	DataExtractor mData;
	DataExtractor.Cursor mCursor;
	TextArena mText = new .() ~ delete _;
	/// The values that were found.
	public Dictionary<uint32, uint32> mValues = new .() ~ delete _;
	public Dictionary<uint32, StringView> mStrings = new .() ~ delete _;

	public this(StringView vendor, Span<ELFAttribute> attributes, ScopedPrinter printer)
	{
		mVendor = vendor;
		mAttributes = attributes;
		W = printer;
	}

	/// A message, which lives as long as this.
	StringView Text(StringView format, params Span<Object> args) => mText.Format(format, params args);

	bool Find(uint64 tag, out ELFAttribute found)
	{
		for (let attribute in mAttributes)
		{
			if (attribute.mTag == tag)
			{
				found = attribute;
				return true;
			}
		}
		found = .((uint32)tag, "", .Unhandled);
		return false;
	}

	void Print(ELFAttribute attribute, uint64 value, StringView description)
	{
		mValues.TryAdd(attribute.mTag, (.)value);
		if (W == null)
			return;
		W.ObjectBegin("Attribute");
		W.Number("Tag", attribute.mTag);
		W.Number("Value", (uint32)value);
		if (!attribute.mName.IsEmpty)
			W.Text("TagName", attribute.mName);
		if (!description.IsEmpty)
			W.Text("Description", description);
		W.ObjectEnd();
	}

	void PrintValue(ELFAttribute attribute, uint64? number, StringView text)
	{
		if (W == null)
			return;
		W.ObjectBegin("Attribute");
		W.Number("Tag", attribute.mTag);
		if (!attribute.mName.IsEmpty)
			W.Text("TagName", attribute.mName);
		if (number != null)
			W.Number("Value", number.Value);
		else
			W.Text("Value", text);
		W.ObjectEnd();
	}

	void IntegerAttribute(ELFAttribute attribute)
	{
		let value = mData.ULEB128(ref mCursor);
		mValues.TryAdd(attribute.mTag, (.)value);
		PrintValue(attribute, value, "");
	}

	void StringAttribute(ELFAttribute attribute)
	{
		let text = mData.CStr(ref mCursor);
		mStrings[attribute.mTag] = text;
		PrintValue(attribute, null, text);
	}

	Result<void, StringView> ParseAttribute(ELFAttribute attribute)
	{
		uint64 Value() => mData.ULEB128(ref mCursor);
		switch (attribute.mKind)
		{
		case .Unhandled:
		case .Integer: IntegerAttribute(attribute);
		case .String: StringAttribute(attribute);
		case .Enumeration:
			let value = Value();
			let isKnown = attribute.Describe(value, let text);
			Print(attribute, value, text);
			if (!isKnown)
				return .Err(Text("unknown {} value: {}", attribute.mLabel, value));
		case .Profile:
			let value = Value();
			StringView profile = "Unknown";
			switch (value)
			{
			case (.)'A': profile = "Application";
			case (.)'R': profile = "Real-time";
			case (.)'M': profile = "Microcontroller";
			case (.)'S': profile = "Classic";
			case 0: profile = "None";
			}
			Print(attribute, value, profile);
		case .AlignNeeded, .AlignPreserved:
			let value = Value();
			let isNeeded = attribute.mKind == .AlignNeeded;
			StringView text = "Invalid";
			switch (value)
			{
			case 0: text = isNeeded ? "Not Permitted" : "Not Required";
			case 1: text = isNeeded ? "8-byte alignment" : "8-byte data alignment";
			case 2: text = isNeeded ? "4-byte alignment" : "8-byte data and code alignment";
			case 3: text = "Reserved";
			default:
				if (value <= 12)
					text = isNeeded ? Text("8-byte alignment, {}-byte extended alignment", 1 << (int)value) : Text("8-byte stack alignment, {}-byte data alignment", 1 << (int)value);
			}
			Print(attribute, value, text);
		case .NoDefaults: Print(attribute, Value(), "Unspecified Tags UNDEFINED");
		case .StackAlign:
			let value = Value();
			Print(attribute, value, Text("Stack alignment is {}-bytes", value));
		case .AtomicABI:
			let value = Value();
			Print(attribute, value, Text("Atomic ABI is {}", value));
		case .Compatibility:
			let value = Value();
			let text = mData.CStr(ref mCursor);
			if (W == null)
				break;
			W.ObjectBegin("Attribute");
			W.Number("Tag", attribute.mTag);
			W.StartLine().Write("Value: ").Dec(value).Write(", ").Write(text).Write('\n');
			W.Text("TagName", attribute.mName);
			W.Text("Description", (value == 0) ? "No Specific Requirements" : (value == 1) ? "AEABI Conformant" : "AEABI Non-Conformant");
			W.ObjectEnd();
		case .AlsoCompatible: return AlsoCompatible(attribute);
		}
		return .Ok;
	}

	/// The value is an attribute itself.
	Result<void, StringView> AlsoCompatible(ELFAttribute attribute)
	{
		const uint32 cCPUArch = 6;
		const uint32 cConformance = 67;
		let start = mCursor.mOffset;
		let raw = mData.CStr(ref mCursor);
		let end = mCursor.mOffset;
		mCursor.mOffset = start;
		StringView error = default;
		let description = scope String();
		let tag = mData.ULEB128(ref mCursor);
		if (!Find(tag, let inner))
			error = Text("{} is not a valid tag number", tag);
		else if (inner.mKind == .AlsoCompatible)
			error = Text("Tag_{} cannot be recursively defined", inner.mName);
		else if ((inner.mKind == .String) || (inner.mKind == .Compatibility) || (tag == cConformance))
			description.AppendF("Tag_{} = {}", inner.mName, mData.CStr(ref mCursor));
		else
		{
			let value = mData.ULEB128(ref mCursor);
			StringView text = "";
			if ((tag == cCPUArch) && !inner.Describe(value, out text))
				error = Text("{} is not a valid Tag_{} value", value, inner.mName);
			else
			{
				description.AppendF("Tag_{} = {}", inner.mName, value);
				if (!text.IsEmpty)
					description.AppendF(" ({})", text);
			}
		}
		mStrings[attribute.mTag] = raw;
		if (W != null)
		{
			W.ObjectBegin("Attribute");
			W.Number("Tag", attribute.mTag);
			W.Text("TagName", attribute.mName);
			W.StartLine().Write("Value: ").Escaped(raw).Write('\n');
			if (!description.IsEmpty)
				W.Text("Description", description);
			W.ObjectEnd();
		}
		mCursor.mOffset = end;
		return (error.Ptr == null) ? .Ok : .Err(error);
	}

	Result<void, StringView> ParseAttributeList(uint32 length)
	{
		let end = mCursor.mOffset + length;
		while (true)
		{
			let start = mCursor.mOffset;
			if (start >= end)
				return .Ok;
			let tag = mData.ULEB128(ref mCursor);
			Find(tag, let attribute);
			if (attribute.mKind != .Unhandled)
			{
				Try!(ParseAttribute(attribute));
				continue;
			}
			if (tag < 32)
				return .Err(Text("invalid tag 0x{0:x} at offset 0x{1:x}", tag, start));
			if (tag % 2 == 0)
				IntegerAttribute(attribute);
			else
				StringAttribute(attribute);
		}
	}

	Result<void, StringView> ParseSubsection(uint32 length)
	{
		let end = mCursor.mOffset - 4 + length;
		let vendor = mData.CStr(ref mCursor);
		if (W != null)
		{
			W.Number("SectionLength", length);
			W.Text("Vendor", vendor);
		}
		if (!vendor.Equals(mVendor, true))
		{
			mCursor.mOffset = end;
			return .Ok;
		}
		StringView[4] tagNames = .("", "Tag_File", "Tag_Section", "Tag_Symbol");
		StringView[4] scopeNames = .("", "FileAttributes", "SectionAttributes", "SymbolAttributes");
		StringView[4] indexNames = .("", "", "Sections", "Symbols");
		while (mCursor.mOffset < end)
		{
			let tag = mData.U8(ref mCursor);
			let size = mData.U32(ref mCursor);
			if (mCursor.HasFailed)
				return .Err(Text("{}", mCursor.mError));
			let isKnown = (tag >= 1) && (tag <= 3);
			if (W != null)
			{
				if (isKnown)
					W.Hex("Tag", tagNames[tag], tag);
				else
					W.Hex("Tag", tag);
				W.Number("Size", size);
			}
			if (size < 5)
				return .Err(Text("invalid attribute size {0} at offset 0x{1:x}", size, mCursor.mOffset - 5));
			if (!isKnown)
				return .Err(Text("unrecognized tag 0x{0:x} at offset 0x{1:x}", tag, mCursor.mOffset - 5));
			let indices = scope List<uint8>();
			while (tag != 1)
			{
				let index = mData.ULEB128(ref mCursor);
				if (mCursor.HasFailed || (index == 0))
					break;
				indices.Add((.)index);
			}
			if (W != null)
			{
				W.ObjectBegin(scopeNames[tag]);
				if (!indices.IsEmpty)
					W.Numbers<uint8>(indexNames[tag], indices);
			}
			let result = ParseAttributeList(size - 5);
			if (W != null)
				W.ObjectEnd();
			Try!(result);
		}
		return .Ok;
	}

	void Start(Span<uint8> section, bool isLE)
	{
		mData = .(section, isLE);
		mCursor = .(0);
	}

	/// The error lives as long as this.
	public Result<void, StringView> Parse(Span<uint8> section, bool isLE)
	{
		Start(section, isLE);
		let version = mData.U8(ref mCursor);
		if (version != cFormatVersion)
			return .Err(Text("unrecognized format-version: 0x{0:x}", version));
		uint32 number = 0;
		while (!mData.IsEnd(mCursor))
		{
			let length = mData.U32(ref mCursor);
			if (mCursor.HasFailed)
				return .Err(Text("{}", mCursor.mError));
			if (W != null)
			{
				W.StartLine().Write("Section ").Dec(++number).Write(" {\n");
				W.mIndent++;
			}
			if ((length < 4) || (mCursor.mOffset - 4 + length > mData.Size))
				return .Err(Text("invalid section length {0} at offset 0x{1:x}", length, mCursor.mOffset - 4));
			Try!(ParseSubsection(length));
			if (W != null)
				W.ObjectEnd();
		}
		return mCursor.HasFailed ? .Err(Text("{}", mCursor.mError)) : .Ok;
	}

	static StringView ExtendedTagName(StringView vendor, uint64 tag)
	{
		if (vendor == "aeabi_pauthabi")
			return (tag == 1) ? "Tag_PAuth_Platform" : (tag == 2) ? "Tag_PAuth_Schema" : "";
		if (vendor == "aeabi_feature_and_bits")
			return (tag == 0) ? "Tag_Feature_BTI" : (tag == 1) ? "Tag_Feature_PAC" : (tag == 2) ? "Tag_Feature_GCS" : "";
		return "";
	}

	/// The format that AArch64 uses.
	public Result<void, StringView> ParseExtended(Span<uint8> section, bool isLE)
	{
		Start(section, isLE);
		mixin Check()
		{
			if (mCursor.HasFailed)
				return .Err(Text("{}", mCursor.mError));
		}
		let version = mData.U8(ref mCursor);
		Check!();
		if (version != cFormatVersion)
			return .Err(Text("unrecognized format-version: 0x{0:x}", version));
		uint32 number = 0;
		while (!mData.IsEnd(mCursor))
		{
			let length = mData.U32(ref mCursor);
			Check!();
			if ((length < 8) || (length > mData.Size - mCursor.mOffset + 4))
				return .Err(Text("invalid Extended Build Attributes subsection size at offset: {0:x}", mCursor.mOffset - 4));
			let vendor = mData.CStr(ref mCursor);
			Check!();
			let isOptional = mData.U8(ref mCursor);
			Check!();
			if (isOptional > 1)
				return .Err(Text("\ninvalid Optionality at offset {0:x}: {1:x} (Options are 1|0)", mCursor.mOffset - 4, isOptional));
			let type = mData.U8(ref mCursor);
			Check!();
			if (type > 1)
				return .Err(Text("\ninvalid Type at offset {0:x}: {1:x} (Options are 1|0)", mCursor.mOffset - 4, type));
			if (W != null)
			{
				W.StartLine().Write("Section ").Dec(++number).Write(" {\n");
				W.mIndent++;
				W.Number("SectionLength", length);
				W.StartLine().Write("VendorName: ").Write(vendor).Write(" Optionality: ").Write((isOptional == 1) ? "optional" : "required").Write(" Type: ").Write((type == 1) ? "ntbs" : "uleb128").Write('\n');
				W.ObjectBegin("Attributes");
			}
			let end = mCursor.mOffset + (uint32)(length - (4 + (uint32)vendor.Length + 1 + 1 + 1));
			while (mCursor.mOffset < end)
			{
				let tag = mData.ULEB128(ref mCursor);
				Check!();
				StringView name = ExtendedTagName(vendor, (uint32)tag);
				if (name.IsEmpty)
					name = Text("{}", tag);
				if (type == 1)
				{
					let text = mData.CStr(ref mCursor);
					Check!();
					W?.Text(name, text);
				}
				else
				{
					let value = mData.ULEB128(ref mCursor);
					Check!();
					W?.Number(name, value);
				}
			}
			if (W != null)
			{
				W.ObjectEnd();
				W.ObjectEnd();
			}
		}
		return .Ok;
	}
}
