// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Writer/BitcodeWriter.cpp: metadata
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

extension BitcodeWriter
{
	/// Blocks with more nodes than this get an index of the nodes' positions.
	const int cIndexThreshold = 25;

	int mLocationAbbrev, mGenericAbbrev;

	void AddMetadata(Metadata metadata) => mRecord.Add((uint64)mValues.GetMetadataId(metadata));
	void AddMetadataOrNull(Metadata metadata) => mRecord.Add((uint64)mValues.GetMetadataOrNullId(metadata));

	void WriteMetadataKinds()
	{
		mStream.EnterBlock(BlockId.cMetadataKind, 3);
		for (int kind < mContext.NumMDKinds)
		{
			mRecord.Add((uint64)kind);
			AddChars(mContext.GetMDKindName(kind));
			Emit(MetadataCode.cKind);
		}
		mStream.ExitBlock();
	}

	void AddLocationAbbrev()
	{
		mLocationAbbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cLocation), .Fixed(1), .VBR(6), .VBR(8), .VBR(6), .VBR(6), .Fixed(1), .VBR(6), .Fixed(3)));
	}

	void AddGenericAbbrev()
	{
		mGenericAbbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cGenericDebug), .Fixed(1), .VBR(6), .Fixed(1), .VBR(6), .Array, .VBR(6)));
	}

	void WriteModuleMetadata()
	{
		if (!mValues.HasMetadata && mModule.mNamedMetadata.IsEmpty)
			return;
		mStream.EnterBlock(BlockId.cMetadata, 4);
		// All abbreviations come first, so that readers can jump to any node.
		AddLocationAbbrev();
		AddGenericAbbrev();
		let offsetAbbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cIndexOffset), .Fixed(32), .Fixed(32)));
		let indexAbbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cIndex), .Array, .VBR(6)));
		WriteMetadataStrings();
		let hasIndex = mValues.NonStrings.Length > cIndexThreshold;
		if (hasIndex)
		{
			mRecord.Add(0);
			mRecord.Add(0);
			Emit(MetadataCode.cIndexOffset, offsetAbbrev);
		}
		let start = mStream.Position;
		let positions = scope List<uint64>();
		WriteNodes(positions);
		if (hasIndex)
		{
			mStream.Backpatch64(start - 64, mStream.Position - start);
			var previous = start;
			for (let position in positions)
			{
				mRecord.Add(position - previous);
				previous = position;
			}
			Emit(MetadataCode.cIndex, indexAbbrev);
		}

		if (!mModule.mNamedMetadata.IsEmpty)
		{
			let nameAbbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cName), .Array, .Fixed(8)));
			for (let named in mModule.mNamedMetadata)
			{
				AddBytes(named.mName);
				Emit(MetadataCode.cName, nameAbbrev);
				for (let node in named.mOperands)
					AddMetadata(node);
				Emit(MetadataCode.cNamedNode);
			}
		}
		void WriteDeclaration(GlobalObject global)
		{
			if ((global.mMetadata == null) || global.mMetadata.IsEmpty)
				return;
			AddValue(global);
			AddAttachments(global.mMetadata);
			Emit(MetadataCode.cGlobalDeclAttachment);
		}
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration)
				WriteDeclaration(func);
		}
		for (let ifunc in mModule.mIFuncs)
			WriteDeclaration(ifunc);
		for (let global in mModule.mGlobals)
			WriteDeclaration(global);
		mStream.ExitBlock();
	}

	void WriteFunctionMetadata()
	{
		if (!mValues.HasMetadata)
			return;
		mStream.EnterBlock(BlockId.cMetadata, 3);
		mLocationAbbrev = 0;
		mGenericAbbrev = 0;
		WriteMetadataStrings();
		WriteNodes(null);
		mStream.ExitBlock();
	}

	/// All strings in one record: their lengths, then their characters.
	void WriteMetadataStrings()
	{
		let strings = mValues.Strings;
		if (strings.IsEmpty)
			return;
		let blob = scope List<uint8>();
		{
			let lengths = scope BitstreamWriter(blob);
			for (let string in strings)
				lengths.EmitVBR((uint64)((MDString)string).mString.Length, 6);
		}
		mRecord.Add((uint64)strings.Length);
		mRecord.Add((uint64)blob.Count);
		for (let string in strings)
		{
			let text = ((MDString)string).mString;
			blob.AddRange(.((uint8*)text.Ptr, text.Length));
		}
		let abbrev = mStream.AddAbbrev(new .(.Literal(MetadataCode.cStrings), .VBR(6), .VBR(6), .Blob));
		mStream.EmitRecord(MetadataCode.cStrings, mRecord, abbrev, blob);
		mRecord.Clear();
	}

	/// Appends where each record starts, unless positions is null.
	void WriteNodes(List<uint64> positions)
	{
		for (let metadata in mValues.NonStrings)
		{
			positions?.Add(mStream.Position);
			if (let node = metadata as MDNode)
				WriteNode(node);
			else if (let list = metadata as DIArgList)
			{
				for (let arg in list.mArgs)
					AddMetadata(arg);
				Emit(MetadataCode.cArgList);
			}
			else
			{
				AddTypeAndValue(mValues.Lower(((ValueAsMetadata)metadata).Value));
				Emit(MetadataCode.cValue);
			}
		}
	}

	void WriteNode(MDNode node)
	{
		if (node.mKind == null)
		{
			for (let operand in node.mOperands)
				AddMetadataOrNull(operand);
			Emit(node.mDistinct ? MetadataCode.cDistinctNode : MetadataCode.cNode);
			return;
		}
		let distinct = (uint64)(node.mDistinct ? 1 : 0);
		mRecord.Add(distinct);
		DIFieldSpec Spec(StringView name) => node.mKind.mFields[node.mKind.IndexOf(name)];
		switch (node.mKind.mName)
		{
		case "GenericDINode":
			if (mGenericAbbrev == 0)
				AddGenericAbbrev();
			mRecord.Add(DIRecord.GetNumber(node, "tag"));
			// A version for each tag, unused so far.
			mRecord.Add(0);
			AddMetadataOrNull(DIRecord.GetMetadata(mContext, node, Spec("header")));
			for (let operand in node.mOperands)
				AddMetadataOrNull(operand);
			Emit(MetadataCode.cGenericDebug, mGenericAbbrev);
			return;
		case "DIEnumerator":
			let isUnsigned = DIRecord.GetNumber(node, "isUnsigned") != 0;
			let text = StringView(node.GetField("value").mText);
			var number = DIRecord.ParseInteger(text);
			// A signed enumerator must not become negative.
			if (!isUnsigned && !text.StartsWith('-') && number.IsNegative)
				number = number.ZExt(number.Width + 1);
			mRecord[0] |= 4 | (isUnsigned ? 2 : 0);
			mRecord.Add((uint64)number.Width);
			AddMetadataOrNull(DIRecord.GetMetadata(mContext, node, Spec("name")));
			AddWords(number);
			Emit(MetadataCode.cEnumerator);
			return;
		case "DIExpression":
			mRecord[0] |= 3 << 1;
			DIRecord.GetElements(node, mRecord);
			Emit(MetadataCode.cExpression);
			return;
		}

		let layout = DIRecord.Find(node.mKind);
		mRecord[0] |= layout.mHead;
		for (let item in layout.mItems)
		{
			let spec = (item.mField >= 0) ? node.mKind.mFields[item.mField] : null;
			if ((spec != null) && DIRecord.IsMetadata(spec.mType))
			{
				let metadata = DIRecord.GetMetadata(mContext, node, spec);
				if (item.mKind == .Id)
					AddMetadata(metadata);
				else if ((item.mKind != .Optional) || (metadata != null))
					AddMetadataOrNull(metadata);
				continue;
			}
			uint64 number = 0;
			bool isPresent = false;
			if ((spec != null) && (item.mKind != .Wide))
				isPresent = DIRecord.GetNumber(node, spec, out number);
			switch (item.mKind)
			{
			case .HeadBit: mRecord[0] |= number << item.mBit;
			case .Zero: mRecord.Add(0);
			case .PlusOne: mRecord.Add(isPresent ? number + 1 : 0);
			case .OrMax32: mRecord.Add(isPresent ? number : uint32.MaxValue);
			case .OrMax64: mRecord.Add(isPresent ? number : uint64.MaxValue);
			case .Wide:
				let field = node.GetField(spec.mName);
				let value = DIRecord.ParseInteger((field != null) ? field.mText : "0");
				mRecord.Add(((uint64)ActiveWords(value) << 32) | (uint64)value.Width);
				AddWords(value);
			case .PtrAuth:
				mRecord.Add(DIRecord.GetNumber(node, "ptrAuthKey") | (DIRecord.GetNumber(node, "ptrAuthIsAddressDiscriminated") << 4) |
					(DIRecord.GetNumber(node, "ptrAuthExtraDiscriminator") << 5) | (DIRecord.GetNumber(node, "ptrAuthIsaPointer") << 21) |
					(DIRecord.GetNumber(node, "ptrAuthAuthenticatesNullValues") << 22));
			case .Language:
				let isVersioned = node.GetField("sourceLanguageName") != null;
				mRecord.Add(DIRecord.GetNumber(node, isVersioned ? "sourceLanguageName" : "language") | (isVersioned ? (uint64)1 << 63 : 0));
			default: mRecord.Add(number);
			}
		}
		let isLocation = layout.mCode == MetadataCode.cLocation;
		if (isLocation && (mLocationAbbrev == 0))
			AddLocationAbbrev();
		Emit(layout.mCode, isLocation ? mLocationAbbrev : 0);
	}

	void AddAttachments(List<MDAttachment> attachments)
	{
		let sorted = scope List<MDAttachment>();
		ValueEnumerator.GetSortedMetadata(attachments, sorted);
		for (let attachment in sorted)
		{
			mRecord.Add((uint64)attachment.mKind);
			AddMetadata(attachment.mNode);
		}
	}

	void WriteAttachments(IRFunction func)
	{
		mStream.EnterBlock(BlockId.cMetadataAttachment, 3);
		if ((func.mMetadata != null) && !func.mMetadata.IsEmpty)
		{
			AddAttachments(func.mMetadata);
			Emit(MetadataCode.cAttachment);
		}
		let attachments = scope List<MDAttachment>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				attachments.Clear();
				ValueEnumerator.GetSortedMetadata(inst, attachments);
				if (attachments.IsEmpty)
					continue;
				mRecord.Add((uint64)mValues.GetInstructionId(inst));
				AddAttachments(attachments);
				Emit(MetadataCode.cAttachment);
			}
		}
		mStream.ExitBlock();
	}

	void WriteDebugLocation(MDNode location)
	{
		void Number(StringView name) => mRecord.Add(DIRecord.GetNumber(location, name));
		void Node(StringView name) => AddMetadataOrNull(location.GetField(name)?.mNode);
		Number("line");
		Number("column");
		Node("scope");
		Node("inlinedAt");
		Number("isImplicitCode");
		Number("atomGroup");
		Number("atomRank");
		// Instruction records hold 32 bits per number.
		mRecord[5] = (uint32)mRecord[5];
		Emit(FunctionCode.cDebugLoc, cDebugLocAbbrev);
	}

	void WriteDebugRecord(DbgRecord record)
	{
		let args = record.mArgs;
		AddMetadata(args.Back);
		if (record.mKind == "label")
		{
			AddMetadata(args[0]);
			Emit(FunctionCode.cDebugRecordLabel);
			return;
		}
		AddMetadata(args[1]);
		AddMetadata(args[2]);
		if (record.mKind == "value")
		{
			// A value that is known already can do without its metadata.
			if (let location = args[0] as ValueAsMetadata)
			{
				let value = mValues.Lower(location.Value);
				if (mValues.GetValueId(value) < mNextId)
				{
					PushValue(value);
					Emit(FunctionCode.cDebugRecordValueSimple, cDebugValueAbbrev);
					return;
				}
			}
			AddMetadata(args[0]);
			Emit(FunctionCode.cDebugRecordValue);
			return;
		}
		AddMetadata(args[0]);
		if (record.mKind == "assign")
		{
			AddMetadata(args[3]);
			AddMetadata(args[5]);
			AddMetadata(args[4]);
			Emit(FunctionCode.cDebugRecordAssign);
		}
		else
			Emit((record.mKind == "declare") ? FunctionCode.cDebugRecordDeclare : FunctionCode.cDebugRecordDeclareValue);
	}
}
