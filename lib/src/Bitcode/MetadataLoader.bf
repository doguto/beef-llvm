// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Reader/MetadataLoader.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

extension BitcodeReader
{
	/// By number: those of the module, then those of the current function.
	List<Metadata> mMetadata = new .() ~ delete _;
	/// Every node of the module, before equal nodes are merged.
	List<MDNode> mNodes = new .() ~ delete _;
	/// Kinds of attachments by the numbers of the file.
	Dictionary<uint64, int> mMetadataKinds = new .() ~ delete _;

	/// A record that refers to metadata, and is read once all of its block has a number.
	struct PendingMetadata
	{
		public uint32 mCode;
		/// The record's elements in a list for all of them.
		public int mFirst;
		public int mCount;
		/// The node or argument list to fill in.
		public Metadata mTarget;
	}

	/// Null after an error.
	Metadata GetMetadata(uint64 id)
	{
		if (id < (uint64)mMetadata.Count)
			return mMetadata[(int)id];
		Fail("Invalid metadata reference");
		return null;
	}

	/// Null for zero as well.
	Metadata GetMetadataOrNull(uint64 idPlusOne) => (idPlusOne == 0) ? null : GetMetadata(idPlusOne - 1);

	int TakeMetadataKind()
	{
		if (mMetadataKinds.TryGetValue(Take(), let kind))
			return kind;
		Fail("Invalid ID");
		return 0;
	}

	/// The class is null for a tuple.
	MDNode NewNode(StringView kind)
	{
		let node = mContext.CreateNode();
		if (!kind.IsEmpty)
			node.mKind = DINodeKind.Find(kind);
		mNodes.Add(node);
		return node;
	}

	void ReadMetadataKinds()
	{
		mStream.EnterBlock(BlockId.cMetadataKind);
		while (NextRecord(let code))
		{
			if (code == MetadataCode.cKind)
				ReadMetadataKind();
		}
	}

	void ReadMetadataKind()
	{
		let id = Take();
		let name = TakeText(.. scope .());
		if (name.IsEmpty)
			Fail("Invalid record");
		else if (!mMetadataKinds.TryAdd(id, mContext.GetMDKind(name)))
			Fail("Conflicting METADATA_KIND records");
	}

	void ReadMetadata()
	{
		mStream.EnterBlock(BlockId.cMetadata);
		let elements = scope List<uint64>();
		let pending = scope List<PendingMetadata>();
		while (true)
		{
			mRecord.Clear();
			mNext = 0;
			if (!(mStream.Advance(true) case .Record(let abbrev)))
				break;
			Span<uint8> blob = default;
			let code = mStream.ReadRecord(abbrev, mRecord, &blob);
			if (Failed)
				return;
			Metadata target = null;
			switch (code)
			{
			case MetadataCode.cStrings:
				ReadMetadataStrings(blob);
				continue;
			case MetadataCode.cStringOld:
				let text = TakeText(.. scope .());
				mSeenOldLoopTag |= text.StartsWith("llvm.vectorizer.");
				mMetadata.Add(mContext.GetMDString(text));
				continue;
			case MetadataCode.cKind:
				ReadMetadataKind();
				continue;
			// Of use only for loading nodes one by one.
			case MetadataCode.cIndexOffset, MetadataCode.cIndex: continue;
			case MetadataCode.cValue:
				let type = TakeType();
				let value = Failed ? null : GetValue(Take(), type);
				if (Failed)
					return;
				if (type.IsMetadata || type.IsVoid)
				{
					Fail("Invalid record");
					return;
				}
				mMetadata.Add(mContext.GetValueMetadata(value));
				continue;
			case MetadataCode.cName, MetadataCode.cNamedNode, MetadataCode.cGlobalDeclAttachment:
			case MetadataCode.cArgList: target = mContext.CreateArgList();
			case MetadataCode.cNode, MetadataCode.cDistinctNode: target = NewNode("");
			case MetadataCode.cGenericDebug: target = NewNode("GenericDINode");
			case MetadataCode.cEnumerator: target = NewNode("DIEnumerator");
			case MetadataCode.cExpression: target = NewNode("DIExpression");
			default:
				let layout = DIRecord.Find(code);
				if (layout == null)
				{
					Unsupported(scope $"metadata record {code} is");
					return;
				}
				target = NewNode(layout.mKind.mName);
			}
			if (target != null)
				mMetadata.Add(target);
			pending.Add(.() { mCode = code, mFirst = elements.Count, mCount = mRecord.Count, mTarget = target });
			elements.AddRange(mRecord);
		}

		void Load(PendingMetadata entry)
		{
			mRecord.Clear();
			mRecord.AddRange(((Span<uint64>)elements).Slice(entry.mFirst, entry.mCount));
			mNext = 0;
		}
		// Other nodes look into expressions, so these are first.
		for (let entry in pending)
		{
			if (Failed)
				return;
			if (entry.mCode != MetadataCode.cExpression)
				continue;
			Load(entry);
			FillExpression((MDNode)entry.mTarget);
		}
		let name = scope String();
		bool hasName = false;
		for (let entry in pending)
		{
			if (Failed)
				return;
			if (entry.mCode == MetadataCode.cExpression)
				continue;
			Load(entry);
			if (hasName != (entry.mCode == MetadataCode.cNamedNode))
			{
				Fail("METADATA_NAME not followed by METADATA_NAMED_NODE");
				return;
			}
			switch (entry.mCode)
			{
			case MetadataCode.cName:
				name.Clear();
				TakeText(name);
				hasName = true;
			case MetadataCode.cNamedNode:
				hasName = false;
				let list = mModule.GetOrAddNamedMetadata(name);
				while (HasMore && !Failed)
				{
					let node = GetMetadata(Take()) as MDNode;
					if (node == null)
						Fail("Invalid named metadata: expect fwd ref to MDNode");
					list.mOperands.Add(node);
				}
			case MetadataCode.cGlobalDeclAttachment:
				let global = GetValue(Take(), null) as GlobalObject;
				if (!Failed && (global != null))
					ReadGlobalAttachment(global);
			case MetadataCode.cArgList:
				while (HasMore && !Failed)
				{
					let arg = GetMetadata(Take()) as ValueAsMetadata;
					if (arg == null)
						Fail("Invalid record");
					((DIArgList)entry.mTarget).mArgs.Add(arg);
				}
			default: FillNode((MDNode)entry.mTarget, entry.mCode);
			}
		}
		if (hasName)
			Fail("METADATA_NAME not followed by METADATA_NAMED_NODE");
	}

	/// Pairs of a kind and a node, up to the end of the record.
	void ReadGlobalAttachment(GlobalObject global)
	{
		while (HasMore && !Failed)
		{
			let kind = TakeMetadataKind();
			let node = GetMetadata(Take()) as MDNode;
			if (Failed)
				return;
			if (node == null)
				Fail("Invalid metadata attachment: expect fwd ref to MDNode");
			else
				global.AddMetadata(kind, node);
		}
	}

	/// The lengths of the strings, then their characters.
	void ReadMetadataStrings(Span<uint8> blob)
	{
		let count = Take();
		let offset = Take();
		if (Failed || (count == 0) || (offset > (uint64)blob.Length))
		{
			Fail("Invalid record: metadata strings corrupt offset");
			return;
		}
		let lengths = scope BitstreamReader(blob.Slice(0, (int)offset));
		var rest = blob.Slice((int)offset);
		for (uint64 i < count)
		{
			let length = lengths.ReadVBR(6);
			if (lengths.Failed)
			{
				Fail("Invalid record: metadata strings bad length");
				return;
			}
			if (length > (uint64)rest.Length)
			{
				Fail("Invalid record: metadata strings truncated chars");
				return;
			}
			mMetadata.Add(mContext.GetMDString(.((char8*)rest.Ptr, (int)length)));
			rest = rest.Slice((int)length);
		}
	}

	void FillExpression(MDNode node)
	{
		let version = Take() >> 1;
		if (version != 3)
		{
			if (version < 3)
				Unsupported("old form of DIExpression is");
			else
				Fail("Invalid record");
			return;
		}
		if (!HasMore)
			return;
		let text = new String();
		node.mFields = new .();
		node.mFields.Add(new DIField() { mName = "", mText = text });
		DIExpressionText.Print(((Span<uint64>)mRecord).Slice(1), text);
	}

	/// The text of metadata that has to be a string. False when it is null.
	bool GetText(uint64 idPlusOne, String strBuffer)
	{
		let metadata = GetMetadataOrNull(idPlusOne);
		if (metadata == null)
			return false;
		if (let string = metadata as MDString)
		{
			strBuffer.Append(string.mString);
			return true;
		}
		Fail("Invalid metadata: expect a string");
		return false;
	}

	/// Gives a node its contents from mRecord. Not for DIExpression.
	void FillNode(MDNode node, uint32 code)
	{
		if (node.mKind == null)
		{
			node.mDistinct = code == MetadataCode.cDistinctNode;
			for (let id in mRecord)
				node.mOperands.Add(GetMetadataOrNull(id));
			return;
		}
		if (mRecord.IsEmpty)
		{
			Fail("Invalid record");
			return;
		}
		node.mDistinct = ((mRecord[0] & 1) != 0) || (code == MetadataCode.cCompileUnit);
		let layout = DIRecord.Find(code);
		if ((code == MetadataCode.cSubprogram) && (mRecord.Count > 9))
			node.mDistinct |= (mRecord[9] & 8) != 0;
		if ((code == MetadataCode.cAssignId) && !node.mDistinct)
			Fail("Invalid DIAssignID record. Must be distinct");
		let builder = scope DINodeBuilder(node);
		if (code == MetadataCode.cGenericDebug)
			FillGeneric(node, builder);
		else if (code == MetadataCode.cEnumerator)
			FillEnumerator(builder);
		else
			FillFields(layout, builder);
		if (!Failed && !builder.Finish())
			Fail(builder.mError);
	}

	static DINodeBuilder.FieldValue GetField(DINodeKind kind, DINodeBuilder builder, StringView name) => builder.mValues[kind.IndexOf(name)];

	void FillGeneric(MDNode node, DINodeBuilder builder)
	{
		if ((mRecord.Count < 4) || (mRecord[2] != 0))
		{
			Fail("Invalid record");
			return;
		}
		SetNumber(node.mKind, builder, "tag", mRecord[1]);
		let header = GetField(node.mKind, builder, "header");
		header.mSeen = GetText(mRecord[3], header.mText);
		for (int i = 4; i < mRecord.Count; i++)
			node.mOperands.Add(GetMetadataOrNull(mRecord[i]));
	}

	void FillEnumerator(DINodeBuilder builder)
	{
		if (mRecord.Count < 3)
		{
			Fail("Invalid record");
			return;
		}
		let kind = DINodeKind.Find("DIEnumerator");
		let isUnsigned = (mRecord[0] & 2) != 0;
		APInt number;
		if ((mRecord[0] & 4) != 0)
		{
			mNext = 1;
			let width = TakeWidth();
			mNext = 3;
			number = TakeWide((uint64)(mRecord.Count - 3), width);
		}
		else
			number = .(64, DecodeSigned(mRecord[1]));
		let value = GetField(kind, builder, "value");
		value.mSeen = true;
		number.ToString(value.mText, 10, !isUnsigned);
		let name = GetField(kind, builder, "name");
		name.mSeen = GetText(mRecord[2], name.mText);
		SetNumber(kind, builder, "isUnsigned", isUnsigned ? 1 : 0);
	}

	static void SetNumber(DINodeKind kind, DINodeBuilder builder, StringView name, uint64 number)
	{
		let index = kind.IndexOf(name);
		SetNumber(kind.mFields[index], builder.mValues[index], number);
	}

	static void SetNumber(DIFieldSpec spec, DINodeBuilder.FieldValue value, uint64 number)
	{
		value.mSeen = true;
		switch (spec.mType)
		{
		case .Bool:
			value.mNumber = (number != 0) ? 1 : 0;
			value.mText.Set((number != 0) ? "true" : "false");
		case .Signed:
			value.mNumber = number;
			((int32)number).ToString(value.mText..Clear());
		case .Flags, .SubprogramFlags:
			value.mNumber = (uint32)number;
			value.mText.Clear();
			spec.mType.AppendFlags((uint32)number, value.mText);
		default: value.SetNumber(spec.mType, ((spec.mMax == uint64.MaxValue) || (spec.mType == .UnsignedOrNode)) ? number : (uint32)number);
		}
	}

	void FillFields(DIRecord layout, DINodeBuilder builder)
	{
		let kind = layout.mKind;
		// Whether sizes and offsets are metadata. In older files they are plain numbers.
		uint64 sizeBit = 0;
		uint64 required = layout.mHead;
		if (kind.IndexOf("size") >= 0)
		{
			sizeBit = (layout.mCode == MetadataCode.cCompositeType) ? 4 : 2;
			required = 0;
		}
		let count = mRecord.Count;
		bool isOld = (mRecord[0] & required) != required;
		switch (layout.mCode)
		{
		case MetadataCode.cModule: isOld |= count < 8;
		case MetadataCode.cTemplateValue: isOld |= count == 5;
		case MetadataCode.cStringType: isOld |= count == 8;
		case MetadataCode.cImportedEntity: isOld |= count == 6;
		// The last element may be annotations or pointer authentication.
		case MetadataCode.cDerivedType: isOld |= count == 14;
		default:
		}
		if (count < layout.mMinLength)
		{
			Fail("Invalid record");
			return;
		}
		if (isOld)
		{
			Unsupported(scope $"old form of {kind.mName} is");
			return;
		}

		mNext = 1;
		for (let item in layout.mItems)
		{
			let spec = (item.mField >= 0) ? kind.mFields[item.mField] : null;
			let value = (item.mField >= 0) ? builder.mValues[item.mField] : null;
			if (item.mKind == .HeadBit)
			{
				SetNumber(spec, value, (mRecord[0] >> item.mBit) & 1);
				continue;
			}
			// What older files leave out at the end has its default.
			if (!HasMore || Failed)
				continue;
			let number = Take();
			if (item.mKind == .Wide)
			{
				let width = (uint32)number;
				if ((width < 1) || (width > Context.cMaxIntWidth))
				{
					Fail("Invalid bit width");
					return;
				}
				const uint64 cUnsignedFixed = 14;
				value.mSeen = true;
				TakeWide(number >> 32, (.)width).ToString(value.mText, 10, GetField(kind, builder, "encoding").mNumber != cUnsignedFixed);
				continue;
			}
			if ((spec != null) && DIRecord.IsMetadata(spec.mType))
			{
				if ((spec.mType == .UnsignedOrNode) && ((mRecord[0] & sizeBit) == 0))
					SetNumber(spec, value, number);
				else if (spec.mType == .String)
					value.mSeen = GetText(number, value.mText);
				else
				{
					value.mNode = (item.mKind == .Id) ? GetMetadata(number) : GetMetadataOrNull(number);
					value.mSeen = value.mNode != null;
					if (value.mSeen && (spec.mType != .Node))
						DINodeBuilder.NormalizeInteger(spec, value);
					if (!value.mSeen && spec.mRequired && spec.mNonNull)
						Fail(scope $"Invalid record: {kind.mName} without {spec.mName}");
				}
				continue;
			}
			switch (item.mKind)
			{
			case .Zero:
				// The subprograms of a compile unit, which now refer to it instead.
				if (number != 0)
					Unsupported("compile unit with a list of subprograms is");
			case .PlusOne:
				if (number != 0)
					SetNumber(spec, value, number - 1);
			case .OrMax32:
				if ((uint32)number != uint32.MaxValue)
					SetNumber(spec, value, number);
			case .OrMax64:
				if (number != uint64.MaxValue)
					SetNumber(spec, value, number);
			case .PtrAuth:
				if (number == 0)
					break;
				SetNumber(kind, builder, "ptrAuthKey", number & 15);
				SetNumber(kind, builder, "ptrAuthIsAddressDiscriminated", (number >> 4) & 1);
				SetNumber(kind, builder, "ptrAuthExtraDiscriminator", (number >> 5) & 0xFFFF);
				SetNumber(kind, builder, "ptrAuthIsaPointer", (number >> 21) & 1);
				SetNumber(kind, builder, "ptrAuthAuthenticatesNullValues", (number >> 22) & 1);
			case .Language:
				let isVersioned = (number >> 63) != 0;
				SetNumber(kind, builder, isVersioned ? "sourceLanguageName" : "language", (uint32)number);
			default: SetNumber(spec, value, number);
			}
		}
		if (HasMore && !Failed)
			Fail("Invalid record");
		if (Failed)
			return;

		// The rules that involve more than one element.
		switch (layout.mCode)
		{
		case MetadataCode.cLocation:
			let column = GetField(kind, builder, "column");
			if (column.mNumber > 0xFFFF)
				column.SetNumber(.Unsigned, 0);
		case MetadataCode.cFile:
			let checksumKind = GetField(kind, builder, "checksumkind");
			let checksum = GetField(kind, builder, "checksum");
			if ((checksumKind.mNumber == 0) || !checksum.mSeen)
			{
				checksumKind.mSeen = false;
				checksumKind.mText.Clear();
				checksum.mSeen = false;
				checksum.mText.Clear();
			}
		case MetadataCode.cCompileUnit:
			let version = GetField(kind, builder, "sourceLanguageVersion");
			if (!GetField(kind, builder, "sourceLanguageName").mSeen)
			{
				version.mSeen = false;
				version.mText.Clear();
			}
		case MetadataCode.cSubprogram:
			// The flag for the main subprogram was once among the general ones.
			const uint64 cOldMain = 1 << 21;
			const uint64 cMain = 0x100;
			let flags = GetField(kind, builder, "flags").mNumber;
			if ((flags & cOldMain) != 0)
			{
				SetNumber(kind, builder, "flags", flags & ~cOldMain);
				SetNumber(kind, builder, "spFlags", GetField(kind, builder, "spFlags").mNumber | cMain);
			}
		default:
		}
	}
}
