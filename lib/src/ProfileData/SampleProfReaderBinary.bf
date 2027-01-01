// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the binary formats in llvm/lib/ProfileData/SampleProfReader.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

abstract class SampleProfileReaderBinary : SampleProfileReader
{
	const uint64 cVersion = 103;

	protected uint8* mData, mEnd;
	protected List<FunctionId> mNames = new .() ~ delete _;
	protected List<List<SampleContextFrame>> mContexts = new .() ~ DeleteContainerAndItems!(_);
	/// The hashes of the names or contexts, or 0 where they are not computed yet.
	List<uint64> mHashes = new .() ~ delete _;
	protected bool mHasTypes;

	public override List<FunctionId> NameTable => mNames;

	/// 0 if there is no number.
	public static uint64 PeekMagic(StringView text)
	{
		uint64 value = 0;
		for (int i < Math.Min(text.Length, 10))
		{
			let byte = (uint8)text[i];
			value |= (uint64)(byte & 0x7F) << (i * 7);
			if ((byte & 0x80) == 0)
				return value;
		}
		return 0;
	}

	Result<T, SampleProfError> Fail<T>(SampleProfError error)
	{
		ReportError(0, error.Message);
		return .Err(error);
	}

	protected Result<uint64, SampleProfError> ReadNumber(uint64 max = uint64.MaxValue)
	{
		uint64 value = 0;
		int shift = 0;
		for (;;)
		{
			if (mData >= mEnd)
				return Fail<uint64>(.Truncated);
			let byte = *mData++;
			if (shift < 64)
				value |= (uint64)(byte & 0x7F) << shift;
			shift += 7;
			if ((byte & 0x80) == 0)
				break;
		}
		if (value > max)
			return Fail<uint64>(.Malformed);
		return value;
	}

	protected Result<uint32, SampleProfError> ReadNumber32() => (uint32)Try!(ReadNumber(uint32.MaxValue));

	protected Result<uint64, SampleProfError> ReadFixedNumber()
	{
		if (mData + 8 > mEnd)
			return Fail<uint64>(.Truncated);
		let value = *(uint64*)mData;
		mData += 8;
		return value;
	}

	Result<StringView, SampleProfError> ReadString()
	{
		int length = 0;
		while ((mData + length < mEnd) && (mData[length] != 0))
			length++;
		if (mData + length >= mEnd)
			return Fail<StringView>(.Truncated);
		let text = StringView((char8*)mData, length);
		mData += length + 1;
		return text;
	}

	protected Result<FunctionId, SampleProfError> ReadName(out int index)
	{
		index = 0;
		index = (int)Try!(ReadNumber(int64.MaxValue));
		if (index >= mNames.Count)
			return .Err(.TruncatedNameTable);
		return mNames[index];
	}

	protected Result<FunctionId, SampleProfError> ReadName() => ReadName(?);

	protected Result<(SampleContext context, uint64 hash), SampleProfError> ReadContext()
	{
		SampleContext context;
		int index;
		if (mIsCS)
		{
			index = (int)Try!(ReadNumber(int64.MaxValue));
			if (index >= mContexts.Count)
				return .Err(.TruncatedNameTable);
			context = .((Span<SampleContextFrame>)mContexts[index]);
		}
		else
			context = .(Try!(ReadName(out index)));
		if (mHashes[index] == 0)
			mHashes[index] = context.Hash;
		return (context, mHashes[index]);
	}

	protected void ResetHashes(int count)
	{
		mHashes.Clear();
		for (int i < count)
			mHashes.Add(0);
	}

	protected Result<LineLocation, SampleProfError> ReadLocation(bool checksLine = true)
	{
		let line = Try!(ReadNumber());
		if (checksLine && (line > 0xFFFF))
			return .Err(.IllegalLineOffset);
		let discriminator = Try!(ReadNumber());
		return LineLocation((uint32)line, (uint32)discriminator);
	}

	LineLocation Mask(LineLocation location) => .(location.mLine, location.mDiscriminator & DiscriminatorMask);

	Result<void, SampleProfError> ReadTypes(FunctionSamples samples)
	{
		let numCallsites = Try!(ReadNumber32());
		for (uint32 i < numCallsites)
		{
			let types = samples.GetTypes(Mask(Try!(ReadLocation())));
			let numTypes = Try!(ReadNumber32());
			for (uint32 j < numTypes)
			{
				let type = Try!(ReadName());
				let count = Try!(ReadNumber());
				if (types.TryAdd(type, let entry))
					*entry = count;
				else
					ReportError(0, scope $"Duplicate vtable type {type} at the same location. Additional counters will be ignored.", true);
			}
		}
		return .Ok;
	}

	Result<void, SampleProfError> ReadProfile(FunctionSamples samples)
	{
		samples.AddTotal(Try!(ReadNumber()));
		let numRecords = Try!(ReadNumber32());
		for (uint32 i < numRecords)
		{
			let location = Mask(Try!(ReadLocation()));
			let count = Try!(ReadNumber());
			let numCalls = Try!(ReadNumber32());
			let record = samples.GetBody(location);
			for (uint32 j < numCalls)
			{
				let target = Try!(ReadName());
				record.AddTarget(target, Try!(ReadNumber()));
			}
			record.AddSamples(count);
		}
		let numCallsites = Try!(ReadNumber32());
		for (uint32 i < numCallsites)
		{
			let location = Mask(Try!(ReadLocation(false)));
			let name = Try!(ReadName());
			let callee = samples.GetCallee(location, name);
			callee.mContext.SetFunction(name);
			Try!(ReadProfile(callee));
		}
		if (mHasTypes)
			Try!(ReadTypes(samples));
		return .Ok;
	}

	protected Result<void, SampleProfError> ReadFunction()
	{
		let headSamples = Try!(ReadNumber());
		let (context, hash) = Try!(ReadContext());
		if (mProfiles.TryAdd(hash, let entry))
			*entry = new .();
		let samples = *entry;
		samples.mContext = context;
		samples.AddHead(headSamples);
		if (context.HasContext)
			mNumCSProfiles++;
		return ReadProfile(samples);
	}

	protected override Result<void, SampleProfError> ReadContent()
	{
		mIsFS = sIsFS;
		FunctionSamples.sIsFS = mIsFS;
		while (mData < mEnd)
			Try!(ReadFunction());
		return .Ok;
	}

	protected Result<void, SampleProfError> ReadNameTable()
	{
		let count = (int)Try!(ReadNumber(int64.MaxValue));
		mNames.Clear();
		for (int i < count)
			mNames.Add(.(Try!(ReadString())));
		if (!mIsCS)
			ResetHashes(count);
		return .Ok;
	}

	protected Result<void, SampleProfError> ReadMagic()
	{
		mData = (uint8*)mText.Ptr;
		mEnd = mData + mText.Length;
		if (Try!(ReadNumber()) != mFormat.Magic)
			return .Err(.BadMagic);
		if (Try!(ReadNumber()) != cVersion)
			return .Err(.UnsupportedVersion);
		return .Ok;
	}

	protected override Result<void, SampleProfError> ReadHeader()
	{
		Try!(ReadMagic());
		Try!(ReadSummary());
		return ReadNameTable();
	}

	protected Result<void, SampleProfError> ReadSummary()
	{
		DeleteAndNullify!(mSummary);
		mSummary = new .();
		mSummary.mKind = .Sample;
		mSummary.mTotalCount = Try!(ReadNumber());
		mSummary.mMaxCount = Try!(ReadNumber());
		mSummary.mMaxFunctionCount = Try!(ReadNumber());
		mSummary.mNumCounts = (.)Try!(ReadNumber());
		mSummary.mNumFunctions = (.)Try!(ReadNumber());
		let numEntries = Try!(ReadNumber());
		for (uint64 i < numEntries)
		{
			let cutoff = Try!(ReadNumber());
			let minCount = Try!(ReadNumber());
			mSummary.mDetailed.Add(.(cutoff, minCount, Try!(ReadNumber())));
		}
		return .Ok;
	}
}

class SampleProfileReaderRawBinary : SampleProfileReaderBinary
{
	public this() { mFormat = .Binary; }
}

/// A file with sections, so that parts of it can be skipped.
class SampleProfileReaderExtBinary : SampleProfileReaderBinary
{
	public List<SampleSectionHeader> mSections = new .() ~ delete _;
	ProfileSymbolList mSymbols ~ delete _;
	Dictionary<uint64, uint64> mOffsets = new .() ~ delete _;
	/// Instead of mOffsets, where the order or the names matter.
	List<(SampleContext context, uint64 offset)> mOffsetList = new .() ~ delete _;
	HashSet<StringView> mFunctions = new .() ~ delete _;
	Dictionary<uint64, Span<uint8>> mMetadata = new .() ~ delete _;
	Span<uint8> mProfileSection;
	bool mHasAttribute;
	List<List<uint8>> mDecompressed = new .() ~ DeleteContainerAndItems!(_);

	public this() { mFormat = .ExtBinary; }

	public override ProfileSymbolList TakeSymbolList()
	{
		let symbols = mSymbols;
		mSymbols = null;
		return symbols;
	}

	protected override Result<void, SampleProfError> ReadHeader()
	{
		Try!(ReadMagic());
		let count = Try!(ReadFixedNumber());
		for (uint64 i < count)
		{
			SampleSectionHeader header;
			header.mType = (.)Try!(ReadFixedNumber());
			header.mFlags = Try!(ReadFixedNumber());
			header.mOffset = Try!(ReadFixedNumber());
			header.mSize = Try!(ReadFixedNumber());
			header.mLayoutIndex = (.)i;
			mSections.Add(header);
		}
		return .Ok;
	}

	protected override Result<void, SampleProfError> ReadContent()
	{
		for (let section in mSections)
		{
			if ((section.mSize == 0) || (mSkipsFlat && section.Has(SampleSection.cFlat)))
				continue;
			if ((section.mOffset > (uint64)mText.Length) || (section.mSize > (uint64)mText.Length - section.mOffset))
				return .Err(.Truncated);
			mData = (uint8*)mText.Ptr + section.mOffset;
			mEnd = mData + section.mSize;
			if (section.Has(SampleSection.cCompress))
				Try!(Decompress());
			let end = mEnd;
			Try!(ReadSection(section));
			if (mData != end)
				return .Err(.Malformed);
		}
		return .Ok;
	}

	/// Continues with the content of a compressed section.
	Result<void, SampleProfError> Decompress()
	{
		let size = Try!(ReadNumber(int32.MaxValue));
		let compressedSize = Try!(ReadNumber());
		if (compressedSize > (uint64)(mEnd - mData))
			return .Err(.Truncated);
		let content = new List<uint8>();
		mDecompressed.Add(content);
		if (Inflate.Zlib(.(mData, (.)compressedSize), (.)size, content) case .Err)
			return .Err(.UncompressFailed);
		mData = content.Ptr;
		mEnd = mData + content.Count;
		return .Ok;
	}

	Result<void, SampleProfError> ReadSection(SampleSectionHeader section)
	{
		switch (section.mType)
		{
		case .ProfSummary:
			Try!(ReadSummary());
			mSummary.mIsPartial = section.Has(SampleSection.cPartial);
			if (section.Has(SampleSection.cFullContext))
				FunctionSamples.sIsCS = mIsCS = true;
			if (section.Has(SampleSection.cIsPreInlined))
				FunctionSamples.sIsPreInlined = mIsPreInlined = true;
			if (section.Has(SampleSection.cFSDiscriminator))
				FunctionSamples.sIsFS = mIsFS = true;
			if (section.Has(SampleSection.cHasTypes))
				mHasTypes = true;
		case .NameTable:
			mIsMD5 |= section.Has(SampleSection.cMD5Name);
			FunctionSamples.sHasUniqSuffix = section.Has(SampleSection.cHasUniqSuffix);
			Try!(ReadNames(section.Has(SampleSection.cMD5Name), section.Has(SampleSection.cFixedLengthMD5)));
		case .CSNameTable: Try!(ReadContexts());
		case .LBRProfile:
			mProfileSection = .(mData, mEnd - mData);
			if (mModule == null)
			{
				while (mData < mEnd)
					Try!(ReadFunction());
			}
			else
			{
				let end = mEnd;
				mFunctions.Clear();
				for (let func in mModule.mFunctions)
					mFunctions.Add(FunctionSamples.GetCanonicalName(func));
				Try!(ReadListed(mFunctions));
				mData = end;
			}
		case .FuncOffsetTable:
			// Without a module, everything is read.
			if (mModule == null)
				mData = mEnd;
			else
				Try!(ReadOffsets());
		case .FuncMetadata:
			mIsProbeBased = section.Has(SampleSection.cIsProbeBased);
			FunctionSamples.sIsProbeBased = mIsProbeBased;
			mHasAttribute = section.Has(SampleSection.cHasAttribute);
			while (mData < mEnd)
			{
				let (context, hash) = Try!(ReadContext());
				let start = mData;
				Try!(ReadMetadata(mProfiles.Get(hash)));
				mMetadata[hash] = .(start, mData - start);
			}
		case .ProfileSymbolList:
			if (mSymbols == null)
				mSymbols = new .();
			let error = mSymbols.Read(.(mData, mEnd - mData));
			if (error != .Success)
				return .Err(error);
			mData = mEnd;
		default: mData = mEnd;
		}
		return .Ok;
	}

	Result<void, SampleProfError> ReadNames(bool isMD5, bool hasFixedLength)
	{
		if (!isMD5 && !hasFixedLength)
			return ReadNameTable();
		if (!isMD5)
			Console.Error.Write("If FixedLengthMD5 is true, UseMD5 has to be true");
		let count = (int)Try!(ReadNumber(int64.MaxValue));
		mNames.Clear();
		for (int i < count)
			mNames.Add(.(hasFixedLength ? Try!(ReadFixedNumber()) : Try!(ReadNumber())));
		if (!mIsCS)
			ResetHashes(count);
		return .Ok;
	}

	Result<void, SampleProfError> ReadContexts()
	{
		let count = (int)Try!(ReadNumber(int64.MaxValue));
		if (mIsCS)
			ResetHashes(0);
		for (int i < count)
		{
			let frames = new List<SampleContextFrame>();
			mContexts.Add(frames);
			let numFrames = Try!(ReadNumber32());
			for (uint32 j < numFrames)
			{
				let name = Try!(ReadName());
				frames.Add(.(name, Try!(ReadLocation())));
			}
		}
		if (mIsCS)
			ResetHashes(mContexts.Count);
		return .Ok;
	}

	bool UsesOffsetList => mIsCS || (!mIsMD5 && (mRemapper != null));

	Result<void, SampleProfError> ReadOffsets()
	{
		mOffsets.Clear();
		mOffsetList.Clear();
		let count = Try!(ReadNumber());
		for (uint64 i < count)
		{
			let (context, hash) = Try!(ReadContext());
			let offset = Try!(ReadNumber());
			if (UsesOffsetList)
				mOffsetList.Add((context, offset));
			else
				mOffsets[hash] = offset;
		}
		return .Ok;
	}

	Result<void, SampleProfError> ReadAt(uint64 offset)
	{
		if (offset >= (uint64)mProfileSection.Length)
			return .Err(.Malformed);
		mData = mProfileSection.Ptr + offset;
		mEnd = mProfileSection.EndPtr;
		return ReadFunction();
	}

	/// Reads the functions with these names. For profiles with contexts, all that have the same beginning as one of them.
	Result<void, SampleProfError> ReadListed(HashSet<StringView> functions)
	{
		if (mRemapper != null)
		{
			for (let name in functions)
				mRemapper.Insert(name);
		}
		if (UsesOffsetList)
		{
			let hashes = scope HashSet<uint64>();
			if (mIsMD5)
			{
				for (let name in functions)
					hashes.Add(MCPseudoProbe.GetGUID(name));
			}
			SampleContext? common = null;
			for (let (context, offset) in mOffsetList)
			{
				let func = context.mFunc;
				let isListed = mIsMD5 ? hashes.Contains(func.Hash) : functions.Contains(func.Name) || ((mRemapper != null) && mRemapper.Exists(func.Name));
				if (!mIsCS)
				{
					if (isListed)
						Try!(ReadAt(offset));
					continue;
				}
				if (isListed && ((common == null) || !common.Value.IsPrefixOf(context)))
					common = context;
				if ((common != null) && common.Value.IsPrefixOf(context))
					Try!(ReadAt(offset));
			}
			return .Ok;
		}
		for (let name in functions)
		{
			if (mOffsets.TryGetValue(MCPseudoProbe.GetGUID(name), let offset))
				Try!(ReadAt(offset));
		}
		return .Ok;
	}

	protected override Result<void, SampleProfError> ReadFunctions(HashSet<StringView> functions)
	{
		if (functions.IsEmpty)
			return .Ok;
		Try!(ReadListed(functions));
		for (let name in functions)
		{
			let samples = mProfiles.Find(name);
			Span<uint8> metadata = default;
			if ((samples == null) || !mMetadata.TryGetValue(samples.mContext.Hash, out metadata))
				continue;
			mData = metadata.Ptr;
			mEnd = metadata.EndPtr;
			Try!(ReadMetadata(samples));
		}
		return .Ok;
	}

	/// samples is null for functions that were not read.
	Result<void, SampleProfError> ReadMetadata(FunctionSamples samples)
	{
		if (mData >= mEnd)
			return .Ok;
		if (mIsProbeBased)
		{
			let hash = Try!(ReadNumber());
			if (samples != null)
				samples.mFunctionHash = hash;
		}
		if (mHasAttribute)
		{
			let attributes = Try!(ReadNumber32());
			if (samples != null)
				samples.mContext.mAttributes = (.)attributes;
		}
		if (mIsCS)
			return .Ok;
		let numCallsites = Try!(ReadNumber32());
		for (uint32 i < numCallsites)
		{
			let location = Try!(ReadLocation(false));
			let (context, hash) = Try!(ReadContext());
			Try!(ReadMetadata(samples?.GetCallee(location, context.mFunc)));
		}
		return .Ok;
	}

	static void WriteFlags(SampleSectionHeader section, String text)
	{
		let flags = scope List<StringView>();
		void Flag(uint64 flag, StringView name)
		{
			if (section.Has(flag))
				flags.Add(name);
		}
		Flag(SampleSection.cCompress, "compressed");
		Flag(SampleSection.cFlat, "flat");
		switch (section.mType)
		{
		case .NameTable:
			if (section.Has(SampleSection.cFixedLengthMD5))
				flags.Add("fixlenmd5");
			else
				Flag(SampleSection.cMD5Name, "md5");
			Flag(SampleSection.cHasUniqSuffix, "uniq");
		case .ProfSummary:
			Flag(SampleSection.cPartial, "partial");
			Flag(SampleSection.cFullContext, "context");
			Flag(SampleSection.cIsPreInlined, "preInlined");
			Flag(SampleSection.cFSDiscriminator, "fs-discriminator");
		case .FuncOffsetTable: Flag(SampleSection.cOrdered, "ordered");
		case .FuncMetadata:
			Flag(SampleSection.cIsProbeBased, "probe");
			Flag(SampleSection.cHasAttribute, "attr");
		default:
		}
		text.Append('{');
		text.Join(",", flags.GetEnumerator());
		text.Append('}');
	}

	public override bool DumpSections(String text)
	{
		uint64 total = 0, fileSize = 0;
		for (let section in mSections)
		{
			text.AppendF($"{section.mType.Name} - Offset: {section.mOffset}, Size: {section.mSize}, Flags: ");
			WriteFlags(section, text);
			text.Append('\n');
			total += section.mSize;
			fileSize = Math.Max(fileSize, section.mOffset + section.mSize);
		}
		text.AppendF($"Header Size: {mSections[0].mOffset}\nTotal Sections Size: {total}\nFile Size: {fileSize}\n");
		return true;
	}
}
