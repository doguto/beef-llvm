// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDie.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// An entry of a unit. The default value is no entry.
struct DWARFDie : IHashable
{
	public DWARFUnit mUnit;
	public uint32 mIndex;

	public this()
	{
		mUnit = null;
		mIndex = 0;
	}

	public this(DWARFUnit unit, uint32 index)
	{
		mUnit = unit;
		mIndex = index;
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mUnit) * 31 + mIndex;
	[Commutable]
	public static bool operator ==(Self a, Self b) => (a.mUnit == b.mUnit) && (a.mIndex == b.mIndex);

	public bool IsValid => mUnit != null;
	ref DWARFEntry Entry => ref mUnit.LoadedEntries[mIndex];
	public uint64 Offset => Entry.mOffset;
	public DWARFAbbreviation Abbreviation => (mUnit == null) ? null : Entry.mAbbreviation;
	/// Zero for the end of a list of children, and for no entry.
	public uint32 Tag => (Abbreviation == null) ? 0 : Abbreviation.mTag;
	public bool IsNull => Abbreviation == null;
	public bool HasChildren => (Abbreviation != null) && Abbreviation.mHasChildren;
	public bool IsSubprogram => Tag == Dwarf.DW_TAG_subprogram;
	public bool IsSubroutine => (Tag == Dwarf.DW_TAG_subprogram) || (Tag == Dwarf.DW_TAG_inlined_subroutine);

	// The tree.

	public Self Parent => (!IsValid || (Entry.mParent == DWARFEntry.cNone)) ? .() : .(mUnit, Entry.mParent);
	public Self Sibling => (!IsValid || (Entry.mSibling == 0)) ? .() : .(mUnit, Entry.mSibling);
	public Self FirstChild => (!HasChildren || (mIndex + 1 >= mUnit.LoadedEntries.Count)) ? .() : .(mUnit, mIndex + 1);

	/// The entry that ends the list of children. There is none if the unit ends too early.
	public Self LastChild
	{
		get
		{
			if (!HasChildren)
				return .();
			if (Entry.mSibling != 0)
				return .(mUnit, Entry.mSibling - 1);
			let entries = mUnit.LoadedEntries;
			if ((mIndex == 0) && (entries.Count > 1) && (entries.Back.mAbbreviation == null))
				return .(mUnit, (.)entries.Count - 1);
			return .();
		}
	}

	public struct ChildEnumerator : IEnumerator<DWARFDie>
	{
		DWARFDie mNext, mEnd;

		public this(DWARFDie parent)
		{
			mNext = parent.FirstChild;
			mEnd = parent.LastChild;
		}

		public Result<DWARFDie> GetNext() mut
		{
			if (!mNext.IsValid || (mNext == mEnd))
				return .Err;
			let result = mNext;
			mNext = result.Sibling;
			return result;
		}
	}

	/// The children without the end of the list.
	public ChildEnumerator GetEnumerator() => .(this);

	// Attributes.

	public DWARFFormValue? Find(uint32 attribute)
	{
		let abbreviation = Abbreviation;
		return (abbreviation == null) ? null : abbreviation.FindValue(Offset, attribute, mUnit);
	}

	public DWARFFormValue? Find(uint32 attribute0, uint32 attribute1) => Find(attribute0) ?? Find(attribute1);

	/// Looks into the entries that this one refers to as well.
	public DWARFFormValue? FindRecursively(params Span<uint32> attributes)
	{
		let work = scope List<Self>();
		let seen = scope List<Self>();
		work.Add(this);
		seen.Add(this);
		while (!work.IsEmpty)
		{
			let die = work.PopBack();
			if (!die.IsValid)
				continue;
			for (let attribute in attributes)
			{
				let value = die.Find(attribute);
				if (value != null)
					return value;
			}
			for (let attribute in uint32[?](Dwarf.DW_AT_abstract_origin, Dwarf.DW_AT_specification, Dwarf.DW_AT_signature))
			{
				let next = die.Referenced(attribute);
				if (next.IsValid && !seen.Contains(next))
				{
					seen.Add(next);
					work.Add(next);
				}
			}
		}
		return null;
	}

	public Self Referenced(uint32 attribute)
	{
		let value = Find(attribute);
		return (value == null) ? .() : Referenced(value.Value);
	}

	public Self Referenced(DWARFFormValue value)
	{
		let relative = value.AsRelativeReference;
		if (relative != null)
			return value.mUnit.EntryForOffset(value.mUnit.mOffset &+ relative.Value);
		if (value.mForm == Dwarf.DW_FORM_ref_addr)
		{
			let unit = mUnit.mVector.ForOffset(value.mValue);
			return (unit == null) ? .() : unit.EntryForOffset(value.mValue);
		}
		if (value.mForm == Dwarf.DW_FORM_ref_sig8)
			return TypeOfUnit(value.mValue);
		return .();
	}

	Self TypeOfUnit(uint64 signature)
	{
		let unit = mUnit.mContext.TypeUnitForHash(signature, mUnit.mIsDWO);
		return (unit == null) ? .() : unit.EntryForOffset(unit.mTypeOffset + unit.mOffset);
	}

	/// The type itself where this entry only names the unit that has it.
	public Self ResolveTypeUnitReference()
	{
		let signature = Find(Dwarf.DW_AT_signature);
		if (signature != null)
		{
			let value = signature.Value.AsReference;
			if ((value != null) && (mUnit.mContext.TypeUnitForHash(value.Value, mUnit.mIsDWO) != null))
				return TypeOfUnit(value.Value);
		}
		return this;
	}

	public Self ReferencedType(uint32 attribute = Dwarf.DW_AT_type) => Referenced(attribute).ResolveTypeUnitReference();

	uint64? HighPC(uint64 low)
	{
		if (low == Dwarf.Tombstone(mUnit.AddressSize))
			return null;
		let high = Find(Dwarf.DW_AT_high_pc);
		if (high == null)
			return null;
		let address = high.Value.AsAddress;
		if (address != null)
			return address;
		let size = high.Value.AsUnsigned;
		return (size == null) ? null : (low &+ size.Value);
	}

	public DWARFAddressRange? LowAndHighPC
	{
		get
		{
			let low = DWARFFormValue.ToSectionedAddress(Find(Dwarf.DW_AT_low_pc));
			if (low == null)
				return null;
			let high = HighPC(low.Value.mAddress);
			return (high == null) ? null : DWARFAddressRange(low.Value.mAddress, high.Value, low.Value.mSection);
		}
	}

	public Result<void, StringView> AddressRanges(List<DWARFAddressRange> ranges)
	{
		if (IsNull)
			return .Ok;
		let range = LowAndHighPC;
		if (range != null)
		{
			ranges.Add(range.Value);
			return .Ok;
		}
		let value = Find(Dwarf.DW_AT_ranges);
		if (value == null)
			return .Ok;
		let offset = value.Value.AsSectionOffset;
		if (offset == null)
			return .Err(mUnit.mContext.Text("unsupported form {} of DW_AT_ranges", Dwarf.FormName(value.Value.mForm)));
		if (value.Value.mForm == Dwarf.DW_FORM_rnglistx)
			return mUnit.RangesAt(mUnit.RangeListOffset((.)offset.Value), ranges);
		return mUnit.RangesAt(offset.Value, ranges);
	}

	public bool ContainsAddress(uint64 address)
	{
		let ranges = scope List<DWARFAddressRange>();
		if (AddressRanges(ranges) case .Err)
			return false;
		for (let range in ranges)
		{
			if ((range.mLow <= address) && (address < range.mHigh))
				return true;
		}
		return false;
	}

	public uint64? Language => IsValid ? DWARFFormValue.ToUnsigned(mUnit.Root().Find(Dwarf.DW_AT_language)) : null;

	public Result<void, StringView> Locations(uint32 attribute, List<DWARFLocationExpression> locations)
	{
		let context = mUnit.mContext;
		let value = Find(attribute);
		if (value == null)
			return .Err(context.Text("No {}", Dwarf.AttributeName(attribute)));
		let offset = value.Value.AsSectionOffset;
		if (offset != null)
		{
			let start = (value.Value.mForm == Dwarf.DW_FORM_loclistx) ? mUnit.LocationListOffset((.)offset.Value) : offset.Value;
			return mUnit.mLocations.Collect(start, mUnit.BaseAddress, mUnit, locations);
		}
		let block = value.Value.AsBlock;
		if (block == null)
			return .Err(context.Text("Unsupported {} encoding: {}", Dwarf.AttributeName(attribute), Dwarf.FormName(value.Value.mForm)));
		locations.Add(.() { mRange = null, mExpression = block.Value });
		return .Ok;
	}

	// Names. They have no pointer if there is none.

	public StringView ShortName => IsValid ? DWARFFormValue.ToString(FindRecursively(Dwarf.DW_AT_name)) : default;
	public StringView LinkageName => IsValid ? DWARFFormValue.ToString(FindRecursively(Dwarf.DW_AT_MIPS_linkage_name, Dwarf.DW_AT_linkage_name)) : default;

	public StringView Name(DINameKind kind)
	{
		if (kind == .None)
			return default;
		if (kind == .LinkageName)
		{
			let name = LinkageName;
			if (name.Ptr != null)
				return name;
		}
		return ShortName;
	}

	public StringView SubroutineName(DINameKind kind) => IsSubroutine ? Name(kind) : default;

	/// The name with template arguments. The other string gets the name as it was before it was simplified, if that is known.
	public void FullName(String strBuffer, String original = null)
	{
		if ((ShortName.Ptr != null) && (Tag != Dwarf.DW_TAG_GNU_template_parameter_pack))
			scope DWARFTypePrinter(strBuffer, mUnit.mContext).AddUnqualifiedName(this, original);
	}

	public uint64 DeclLine => DWARFFormValue.ToUnsigned(FindRecursively(Dwarf.DW_AT_decl_line)) ?? 0;

	public void DeclFile(FileLineInfoKind kind, String path)
	{
		let value = FindRecursively(Dwarf.DW_AT_decl_file);
		if (value != null)
			value.Value.AsFile(kind, path);
	}

	/// Where an inlined function is called.
	public void CallerFrame(out uint32 file, out uint32 line, out uint32 column, out uint32 discriminator)
	{
		file = (.)(DWARFFormValue.ToUnsigned(Find(Dwarf.DW_AT_call_file)) ?? 0);
		line = (.)(DWARFFormValue.ToUnsigned(Find(Dwarf.DW_AT_call_line)) ?? 0);
		column = (.)(DWARFFormValue.ToUnsigned(Find(Dwarf.DW_AT_call_column)) ?? 0);
		discriminator = (.)(DWARFFormValue.ToUnsigned(Find(Dwarf.DW_AT_GNU_discriminator)) ?? 0);
	}

	/// The size of a type in bytes.
	public uint64? TypeSize(uint64 pointerSize)
	{
		let visited = scope HashSet<Self>();
		var die = this;
		uint64 factor = 1;
		while (visited.Add(die))
		{
			let size = DWARFFormValue.ToUnsigned(die.Find(Dwarf.DW_AT_byte_size));
			if (size != null)
				return factor &* size.Value;
			let type = die.Referenced(Dwarf.DW_AT_type);
			switch (die.Tag)
			{
			case Dwarf.DW_TAG_pointer_type, Dwarf.DW_TAG_reference_type, Dwarf.DW_TAG_rvalue_reference_type: return factor &* pointerSize;
			case Dwarf.DW_TAG_ptr_to_member_type: return factor &* pointerSize &* ((type.Tag == Dwarf.DW_TAG_subroutine_type) ? 2 : 1);
			case Dwarf.DW_TAG_array_type:
				for (let child in die)
				{
					if (child.Tag != Dwarf.DW_TAG_subrange_type)
						continue;
					let count = DWARFFormValue.ToUnsigned(child.Find(Dwarf.DW_AT_count));
					if (count != null)
						factor &*= count.Value;
					let upper = child.Find(Dwarf.DW_AT_upper_bound);
					if ((upper == null) || (upper.Value.AsSigned == null))
						continue;
					let lower = child.Find(Dwarf.DW_AT_lower_bound);
					let start = (lower == null) ? 0 : (lower.Value.AsSigned ?? 0);
					factor &*= (uint64)(upper.Value.AsSigned.Value &- start &+ 1);
				}
			}
			if (!type.IsValid)
				return null;
			die = type;
		}
		return null;
	}

	// Output.

	/// With the parents and children that the options ask for.
	public void Dump(OutStream stream, int indent, DIDumpOptions options)
	{
		if (!IsValid)
			return;
		var indent;
		if (options.mShowParents)
		{
			let parents = scope List<Self>();
			for (var parent = Parent; parent.IsValid; parent = parent.Parent)
			{
				if ((options.mParentRecurseDepth > 0) && ((uint32)parents.Count >= options.mParentRecurseDepth))
					break;
				parents.Add(parent);
			}
			for (int i = parents.Count - 1; i >= 0; i--)
			{
				parents[i].DumpAlone(stream, indent, options);
				indent += 2;
			}
		}
		// Without recursion, since damaged files can be nested very deeply.
		var die = this;
		uint32 depth = 0;
		while (true)
		{
			let isWanted = (depth == 0) || options.mFilterChildTags.IsEmpty || Contains(options.mFilterChildTags, die.Tag);
			if (isWanted)
			{
				die.DumpAlone(stream, indent + (int)depth * 2, options);
				if (options.mShowChildren && (options.mChildRecurseDepth > depth) && die.FirstChild.IsValid)
				{
					die = die.FirstChild;
					depth++;
					continue;
				}
			}
			while ((depth > 0) && !die.Sibling.IsValid)
			{
				die = die.Parent;
				depth--;
			}
			if (depth == 0)
				break;
			die = die.Sibling;
		}
	}

	static bool Contains(Span<uint32> tags, uint32 tag)
	{
		for (let known in tags)
		{
			if (known == tag)
				return true;
		}
		return false;
	}

	/// Without parents and children.
	public void DumpAlone(OutStream stream, int indent, DIDumpOptions options)
	{
		if (options.mShowAddresses)
			stream.Write('\n').Hex(Offset, 10).Write(": ");
		stream.Indent(indent);
		let abbreviation = Abbreviation;
		if (abbreviation == null)
		{
			stream.Write("NULL\n");
			return;
		}
		let text = scope String();
		Dwarf.Tag(text, abbreviation.mTag);
		stream.Write(text);
		if (options.mVerbose)
		{
			stream.Write(" [").Dec(abbreviation.mCode).Write("] ").Write(abbreviation.mHasChildren ? '*' : ' ');
			if (Parent.IsValid)
				stream.Write(" (").Hex(Parent.Offset, 10).Write(')');
		}
		stream.Write('\n');

		let data = mUnit.InfoExtractor;
		var offset = Offset + abbreviation.mCodeSize;
		for (let row in abbreviation.mAttributes)
		{
			var value = DWARFFormValue(row.mForm);
			if (row.IsImplicitConst)
				value.mValue = (.)row.mImplicitConst;
			else
				value.Extract(data, ref offset, mUnit.mParams, mUnit.mContext, mUnit);
			DumpAttribute(stream, row.mAttribute, value, indent, options);
		}
	}

	/// The part of a line before the name of an attribute.
	const int cBaseIndent = 12;

	void DumpAttribute(OutStream stream, uint32 attribute, DWARFFormValue value, int indent, DIDumpOptions options)
	{
		let context = mUnit.mContext;
		let isVerbose = options.mVerbose;
		let text = scope String();
		Dwarf.Attribute(text, attribute);
		stream.Indent(cBaseIndent + indent + 2).Write(text);
		if (isVerbose || options.mShowForm)
			stream.Write(" [").Write(Dwarf.Form(.. scope String(), value.mForm)).Write(']');
		stream.Write("\t(");

		text.Clear();
		let constant = value.AsUnsigned;
		if ((attribute == Dwarf.DW_AT_decl_file) || (attribute == Dwarf.DW_AT_call_file))
		{
			let table = context.LineTableForUnit(mUnit);
			if ((table != null) && (constant != null))
			{
				let path = scope String();
				if (table.mPrologue.FileNameByIndex(constant.Value, mUnit.CompilationDir, .AbsoluteFilePath, path))
					text.Append("\"", path, "\"");
			}
		}
		else if (constant != null)
			text.Append(Dwarf.AttributeValue(attribute, (.)constant.Value));

		StringView version = "";
		if ((attribute == Dwarf.DW_AT_language_version) && (constant != null))
		{
			let language = DWARFFormValue.ToUnsigned(Find(Dwarf.DW_AT_language_name));
			if (language != null)
				version = Dwarf.LanguageDescription((.)language.Value, (.)constant.Value);
		}
		let hasRawVersion = isVerbose || version.IsEmpty;
		let listIndent = cBaseIndent + 1 + indent + 4;

		mixin DumpConstant()
		{
			if (constant != null)
				stream.Dec(constant.Value);
			else
				value.Dump(stream, options);
		}
		if (!text.IsEmpty)
			stream.Write(text);
		else if ((attribute == Dwarf.DW_AT_decl_line) || (attribute == Dwarf.DW_AT_decl_column) || (attribute == Dwarf.DW_AT_call_line) || (attribute == Dwarf.DW_AT_call_column))
			DumpConstant!();
		else if (attribute == Dwarf.DW_AT_language_version)
		{
			if (hasRawVersion)
				DumpConstant!();
		}
		else if ((attribute == Dwarf.DW_AT_low_pc) && (value.AsAddress == Dwarf.Tombstone(mUnit.AddressSize)))
		{
			if (isVerbose)
			{
				value.Dump(stream, options);
				stream.Write(" (dead code)");
			}
			else
				stream.Write("dead code");
		}
		else if ((attribute == Dwarf.DW_AT_high_pc) && !options.mShowForm && !isVerbose && (constant != null))
		{
			if (options.mShowAddresses)
			{
				let range = LowAndHighPC;
				if (range != null)
					DWARFFormValue.DumpAddress(stream, mUnit.AddressSize, range.Value.mHigh);
				else
					value.Dump(stream, options);
			}
		}
		else if (CanHaveLocationList(attribute) && value.Is(.SectionOffset))
		{
			var offset = value.AsSectionOffset.Value;
			if (value.mForm == Dwarf.DW_FORM_loclistx)
			{
				value.Dump(stream, options);
				offset = mUnit.LocationListOffset((.)offset);
			}
			mUnit.mLocations.DumpList(ref offset, stream, mUnit.BaseAddress, mUnit, options, listIndent);
		}
		else if (value.Is(.Exprloc) || (CanHaveLocationExpression(attribute) && value.Is(.Block)))
		{
			var expression = DWARFExpression(.(value.mBytes, context.mObject.mIsLE, 0), mUnit.AddressSize, mUnit.mParams.OffsetSize);
			expression.Dump(stream, options, mUnit);
		}
		else
			value.Dump(stream, options);

		if (options.mShowAddresses)
			text.Set(" ");
		else
			text.Clear();
		switch (attribute)
		{
		case Dwarf.DW_AT_specification, Dwarf.DW_AT_abstract_origin, Dwarf.DW_AT_call_origin, Dwarf.DW_AT_import:
			let name = Referenced(value).Name(.LinkageName);
			if (name.Ptr != null)
				stream.Write(text).Write('"').Write(name).Write('"');
		case Dwarf.DW_AT_APPLE_property:
			switch (Referenced(value).ApplePropertyName)
			{
			case .Ok(let name): stream.Write(text).Write('"').Write(name).Write('"');
			case .Err(let error): context.Error(context.Text("decoding DW_AT_APPLE_property_name: {}", error));
			}
		case Dwarf.DW_AT_type, Dwarf.DW_AT_containing_type:
			let type = Referenced(value).ResolveTypeUnitReference();
			if (!type.IsNull)
			{
				scope DWARFTypePrinter(text, context).AddQualifiedName(type);
				stream.Write(text.Substring(0, options.mShowAddresses ? 1 : 0)).Write('"').Write(text.Substring(options.mShowAddresses ? 1 : 0)).Write('"');
			}
		case Dwarf.DW_AT_APPLE_property_attribute:
			if (constant != null)
				DumpAppleProperty(stream, constant.Value);
		case Dwarf.DW_AT_ranges:
			if (value.mForm == Dwarf.DW_FORM_rnglistx)
			{
				var offset = DWARFFormValue(Dwarf.DW_FORM_sec_offset, mUnit.RangeListOffset((.)value.AsSectionOffset.Value));
				offset.Dump(stream, options);
			}
			let ranges = scope List<DWARFAddressRange>();
			if (AddressRanges(ranges) case .Err(let error))
				context.Error(context.Text("decoding address ranges: {}", context.Flat(error)));
			else if (options.mShowAddresses)
			{
				for (let range in ranges)
				{
					stream.Write('\n').Indent(listIndent);
					range.Dump(stream, mUnit.AddressSize, options, context.mObject);
				}
			}
		case Dwarf.DW_AT_language_version:
			if (!version.IsEmpty)
				stream.Write(hasRawVersion ? " " : "").Write(version);
		}
		stream.Write(")\n");
	}

	Result<StringView, StringView> ApplePropertyName
	{
		get
		{
			if (!IsValid)
				return .Err("invalid DIE");
			if (Tag != Dwarf.DW_TAG_APPLE_property)
				return .Err("not referencing a DW_TAG_APPLE_property");
			let name = Find(Dwarf.DW_AT_APPLE_property_name);
			return (name == null) ? .Ok("") : name.Value.AsString;
		}
	}

	static void DumpAppleProperty(OutStream stream, uint64 value)
	{
		stream.Write(" (");
		bool isFirst = true;
		for (int i < 64)
		{
			let bit = value & (1UL << i);
			if (bit == 0)
				continue;
			if (!isFirst)
				stream.Write(", ");
			isFirst = false;
			let name = Dwarf.Name(DwarfNames.cApplePropertyAttribute, (uint32)bit);
			if (!name.IsEmpty)
				stream.Write(name);
			else
				stream.Write("DW_APPLE_PROPERTY_0x").HexDigits(bit);
		}
		stream.Write(')');
	}

	public static bool CanHaveLocationList(uint32 attribute)
	{
		switch (attribute)
		{
		case Dwarf.DW_AT_location, Dwarf.DW_AT_string_length, Dwarf.DW_AT_return_addr, Dwarf.DW_AT_data_member_location, Dwarf.DW_AT_frame_base,
			Dwarf.DW_AT_static_link, Dwarf.DW_AT_segment, Dwarf.DW_AT_use_location, Dwarf.DW_AT_vtable_elem_location:
			return true;
		default: return false;
		}
	}

	public static bool CanHaveLocationExpression(uint32 attribute)
	{
		switch (attribute)
		{
		case Dwarf.DW_AT_location, Dwarf.DW_AT_byte_size, Dwarf.DW_AT_bit_offset, Dwarf.DW_AT_bit_size, Dwarf.DW_AT_string_length, Dwarf.DW_AT_lower_bound,
			Dwarf.DW_AT_return_addr, Dwarf.DW_AT_bit_stride, Dwarf.DW_AT_upper_bound, Dwarf.DW_AT_count, Dwarf.DW_AT_data_member_location, Dwarf.DW_AT_frame_base,
			Dwarf.DW_AT_segment, Dwarf.DW_AT_static_link, Dwarf.DW_AT_use_location, Dwarf.DW_AT_vtable_elem_location, Dwarf.DW_AT_allocated, Dwarf.DW_AT_associated,
			Dwarf.DW_AT_data_location, Dwarf.DW_AT_byte_stride, Dwarf.DW_AT_rank, Dwarf.DW_AT_call_value, Dwarf.DW_AT_call_origin, Dwarf.DW_AT_call_target,
			Dwarf.DW_AT_call_target_clobbered, Dwarf.DW_AT_call_data_location, Dwarf.DW_AT_call_data_value, Dwarf.DW_AT_GNU_call_site_value,
			Dwarf.DW_AT_GNU_call_site_target, Dwarf.DW_AT_GNU_call_site_target_clobbered:
			return true;
		default: return false;
		}
	}
}
