// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/SampleProfWriter.cpp and llvm/include/llvm/ProfileData/SampleProfWriter.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData;

/// Writes a profile made from samples to memory.
abstract class SampleProfileWriter
{
	/// -extbinary-write-vtable-type-prof
	public static bool sWritesTypes;

	public List<uint8> mBytes = new .() ~ delete _;
	protected ProfileSummary mSummary ~ delete _;
	protected SampleProfileFormat mFormat;

	// Only some formats have these.
	public virtual void SetCompressAllSections() {}
	public virtual void SetUseMD5() {}
	public virtual void SetPartialProfile() {}
	public virtual void SetSymbolList(ProfileSymbolList symbols) {}
	public virtual void SetSplitLayout() {}

	public static Result<SampleProfileWriter, SampleProfError> Create(SampleProfileFormat format)
	{
		if ((FunctionSamples.sIsCS || FunctionSamples.sIsProbeBased) && (format == .Binary))
			return .Err(.UnsupportedWritingFormat);
		switch (format)
		{
		case .Binary: return new SampleProfileWriterRawBinary();
		case .ExtBinary: return new SampleProfileWriterExtBinary();
		case .Text: return new SampleProfileWriterText();
		case .GCC: return .Err(.UnsupportedWritingFormat);
		default: return .Err(.UnrecognizedFormat);
		}
	}

	public SampleProfError Write(SampleProfileMap profiles) => (WriteAll(profiles) case .Err(let error)) ? error : .Success;

	protected abstract Result<void, SampleProfError> WriteAll(SampleProfileMap profiles);
	protected abstract Result<void, SampleProfError> WriteFunction(FunctionSamples samples);

	protected Result<void, SampleProfError> WriteFunctions(SampleProfileMap profiles)
	{
		let sorted = scope List<(uint64 hash, FunctionSamples samples)>();
		profiles.GetSorted(sorted);
		for (let entry in sorted)
			Try!(WriteFunction(entry.samples));
		return .Ok;
	}

	/// Removes the functions with the fewest samples until the result fits.
	public SampleProfError WriteWithSizeLimit(SampleProfileMap profiles, int limit)
	{
		if (limit == 0)
			return Write(profiles);
		let sorted = scope List<(uint64 hash, FunctionSamples samples)>();
		profiles.GetSorted(sorted);
		for (;;)
		{
			mBytes.Clear();
			let error = Write(profiles);
			if (error != .Success)
				return error;
			if (mBytes.Count <= limit)
				return .Success;
			// Functions with many samples have more lines as well, so the size grows with the square.
			let ratio = (double)limit / mBytes.Count;
			let wanted = (int)Math.Round(profiles.Count * ratio * ratio, .AwayFromZero);
			for (int i < Math.Max(profiles.Count - wanted, 1))
				profiles.Delete(sorted.PopBack().hash);
			if (profiles.IsEmpty)
				return .TooLarge;
		}
	}
}

class SampleProfileWriterText : SampleProfileWriter
{
	int mIndent;
	bool mMarksFlat;
	String mText = new .() ~ delete _;

	public this() { mFormat = .Text; }

	public override void SetSplitLayout() { mMarksFlat = true; }

	protected override Result<void, SampleProfError> WriteAll(SampleProfileMap profiles)
	{
		mText.Clear();
		Try!(WriteFunctions(profiles));
		mBytes.AddRange(.((uint8*)mText.Ptr, mText.Length));
		return .Ok;
	}

	void WriteTypes(LineLocation location, TypeCountMap types, int indent)
	{
		if ((types == null) || types.IsEmpty)
			return;
		mText.Append(' ', indent);
		mText.AppendF($"{location}: vtables ");
		for (let entry in types)
			mText.AppendF($"{entry.key}:{entry.value} ");
		mText.Append('\n');
	}

	protected override Result<void, SampleProfError> WriteFunction(FunctionSamples samples)
	{
		if (FunctionSamples.sIsCS)
			mText.AppendF($"[{samples.mContext}]:{samples.mTotalSamples}");
		else
			mText.AppendF($"{samples.Function}:{samples.mTotalSamples}");
		if (mIndent == 0)
			mText.AppendF($":{samples.mHeadSamples}");
		mText.Append('\n');
		for (let entry in samples.mBody)
		{
			mText.Append(' ', mIndent + 1);
			entry.key.ToString(mText);
			mText.Append(": ");
			entry.value.Write(mText, "");
			mText.Append('\n');
			WriteTypes(entry.key, samples.FindTypes(entry.key), mIndent + 1);
		}
		mIndent++;
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				mText.Append(' ', mIndent);
				mText.AppendF($"{site.key}: ");
				Try!(WriteFunction(callee.value));
			}
			WriteTypes(site.key, samples.FindTypes(site.key), mIndent);
		}
		mIndent--;
		if (FunctionSamples.sIsProbeBased)
		{
			mText.Append(' ', mIndent + 1);
			mText.AppendF($"!CFGChecksum: {samples.mFunctionHash}\n");
		}
		if (samples.mContext.mAttributes != 0)
		{
			mText.Append(' ', mIndent + 1);
			mText.AppendF($"!Attributes: {(uint32)samples.mContext.mAttributes}\n");
		}
		if ((mIndent == 0) && mMarksFlat && samples.mCallsites.IsEmpty)
			mText.Append(" !Flat\n");
		return .Ok;
	}
}

abstract class SampleProfileWriterBinary : SampleProfileWriter
{
	const uint64 cVersion = 103;

	/// The names in the order of the table, and their indices.
	protected List<FunctionId> mNames = new .() ~ delete _;
	protected Dictionary<FunctionId, uint32> mNameIndices = new .() ~ delete _;
	protected bool mWritesTypes;

	protected void WriteNumber(uint64 value) { LEB128.EncodeULEB128(value, mBytes); }

	protected void WriteFixedNumber(uint64 value)
	{
		for (int i < 8)
			mBytes.Add((uint8)(value >> (i * 8)));
	}

	protected void WriteMagic()
	{
		WriteNumber(mFormat.Magic);
		WriteNumber(cVersion);
	}

	protected void WriteSummary(SampleProfileMap profiles)
	{
		delete mSummary;
		mSummary = ProfileSummaryBuilder.ComputeForSamples(profiles);
		WriteNumber(mSummary.mTotalCount);
		WriteNumber(mSummary.mMaxCount);
		WriteNumber(mSummary.mMaxFunctionCount);
		WriteNumber(mSummary.mNumCounts);
		WriteNumber(mSummary.mNumFunctions);
		WriteNumber((.)mSummary.mDetailed.Count);
		for (let entry in mSummary.mDetailed)
		{
			WriteNumber(entry.mCutoff);
			WriteNumber(entry.mMinCount);
			WriteNumber(entry.mNumCounts);
		}
	}

	protected void AddName(FunctionId name) { mNameIndices.TryAdd(name, 0); }

	protected void AddNames(FunctionSamples samples)
	{
		for (let entry in samples.mBody)
		{
			if (entry.value.mTargets != null)
			{
				for (let target in entry.value.mTargets)
					AddName(target.key);
			}
		}
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				AddName(callee.value.Function);
				AddNames(callee.value);
			}
		}
		if (!mWritesTypes || (samples.mTypeCounts == null))
			return;
		for (let entry in samples.mTypeCounts)
		{
			for (let type in entry.value)
				AddName(type.key);
		}
	}

	/// Fixes the order of the names.
	protected void SortNames()
	{
		mNames.Clear();
		for (let name in mNameIndices.Keys)
			mNames.Add(name);
		mNames.Sort(scope (a, b) => a <=> b);
		for (int i < mNames.Count)
			mNameIndices[mNames[i]] = (.)i;
	}

	protected void WriteNameTable()
	{
		SortNames();
		WriteNumber((.)mNames.Count);
		let text = scope String();
		for (let name in mNames)
		{
			text.Clear();
			name.ToString(text);
			mBytes.AddRange(.((uint8*)text.Ptr, text.Length));
			mBytes.Add(0);
		}
	}

	protected Result<void, SampleProfError> WriteName(FunctionId name)
	{
		if (!mNameIndices.TryGetValue(name, let index))
			return .Err(.TruncatedNameTable);
		WriteNumber(index);
		return .Ok;
	}

	protected virtual Result<void, SampleProfError> WriteContext(SampleContext context) => WriteName(context.mFunc);

	protected void WriteLocation(LineLocation location)
	{
		WriteNumber(location.mLine);
		WriteNumber(location.mDiscriminator);
	}

	static protected uint64 CountCallees(FunctionSamples samples)
	{
		int count = 0;
		for (let site in samples.mCallsites)
			count += site.value.Count;
		return (.)count;
	}

	Result<void, SampleProfError> WriteBody(FunctionSamples samples)
	{
		Try!(WriteContext(samples.mContext));
		WriteNumber(samples.mTotalSamples);
		WriteNumber((.)samples.mBody.Count);
		let targets = scope List<(FunctionId target, uint64 count)>();
		for (let entry in samples.mBody)
		{
			WriteLocation(entry.key);
			WriteNumber(entry.value.mSamples);
			WriteNumber((.)entry.value.NumTargets);
			targets.Clear();
			SampleRecord.Sort(entry.value.mTargets, targets);
			for (let (target, count) in targets)
			{
				Try!(WriteName(target));
				WriteNumber(count);
			}
		}
		WriteNumber(CountCallees(samples));
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				WriteLocation(site.key);
				Try!(WriteBody(callee.value));
			}
		}
		if (!mWritesTypes)
			return .Ok;
		WriteNumber((.)(samples.mTypeCounts?.Count ?? 0));
		if (samples.mTypeCounts == null)
			return .Ok;
		for (let entry in samples.mTypeCounts)
		{
			WriteLocation(entry.key);
			WriteNumber((.)entry.value.Count);
			for (let type in entry.value)
			{
				Try!(WriteName(type.key));
				WriteNumber(type.value);
			}
		}
		return .Ok;
	}

	protected override Result<void, SampleProfError> WriteFunction(FunctionSamples samples)
	{
		WriteNumber(samples.mHeadSamples);
		return WriteBody(samples);
	}
}

class SampleProfileWriterRawBinary : SampleProfileWriterBinary
{
	public this() { mFormat = .Binary; }

	protected override Result<void, SampleProfError> WriteAll(SampleProfileMap profiles)
	{
		mNameIndices.Clear();
		WriteMagic();
		WriteSummary(profiles);
		for (let entry in profiles)
		{
			AddName(entry.value.mContext.mFunc);
			AddNames(entry.value);
		}
		WriteNameTable();
		return WriteFunctions(profiles);
	}
}

/// A file with sections, whose order in the header is not the one they are written in.
class SampleProfileWriterExtBinary : SampleProfileWriterBinary
{
	List<SampleSectionHeader> mLayout = new .() ~ delete _;
	bool mIsSplit, mUsesMD5;
	ProfileSymbolList mSymbols;
	/// In the order of the functions.
	List<(SampleContext context, uint64 offset)> mOffsets = new .() ~ delete _;
	Dictionary<uint64, uint32> mContextIndices = new .() ~ delete _;
	List<SampleContext> mContexts = new .() ~ delete _;
	int mProfileStart;

	public this()
	{
		mFormat = .ExtBinary;
		mWritesTypes = sWritesTypes;
		SetLayout(.ProfSummary, .NameTable, .CSNameTable, .FuncOffsetTable, .LBRProfile, .ProfileSymbolList, .FuncMetadata);
	}

	void SetLayout(params Span<SampleSection> sections)
	{
		mLayout.Clear();
		for (let section in sections)
			mLayout.Add(.() { mType = section });
	}

	/// Keeps functions into which something was inlined apart from the others. Has to come before other settings.
	public override void SetSplitLayout()
	{
		mIsSplit = true;
		SetLayout(.ProfSummary, .NameTable, .FuncOffsetTable, .LBRProfile, .FuncOffsetTable, .LBRProfile, .ProfileSymbolList, .FuncMetadata);
	}

	void AddFlag(SampleSection type, uint64 flag)
	{
		for (var section in ref mLayout)
		{
			if (section.mType == type)
				section.mFlags |= flag;
		}
	}

	public override void SetCompressAllSections()
	{
		for (var section in ref mLayout)
			section.mFlags |= SampleSection.cCompress;
	}

	public override void SetUseMD5()
	{
		mUsesMD5 = true;
		AddFlag(.NameTable, SampleSection.cMD5Name | SampleSection.cFixedLengthMD5);
	}

	public override void SetPartialProfile() { AddFlag(.ProfSummary, SampleSection.cPartial); }

	/// Does not take ownership.
	public override void SetSymbolList(ProfileSymbolList symbols) { mSymbols = symbols; }

	protected override Result<void, SampleProfError> WriteContext(SampleContext context)
	{
		if (!context.HasContext)
			return WriteName(context.mFunc);
		if (!mContextIndices.TryGetValue(context.Hash, let index))
			return .Err(.TruncatedNameTable);
		WriteNumber(index);
		return .Ok;
	}

	protected override Result<void, SampleProfError> WriteFunction(FunctionSamples samples)
	{
		mOffsets.Add((samples.mContext, (.)(mBytes.Count - mProfileStart)));
		return base.WriteFunction(samples);
	}

	void WriteNames(SampleProfileMap profiles)
	{
		for (let entry in profiles)
		{
			let context = entry.value.mContext;
			AddName(context.mFunc);
			if (context.HasContext)
			{
				for (let frame in context.mFrames)
					AddName(frame.mFunc);
				mContexts.Add(context);
			}
			AddNames(entry.value);
		}
		if (mUsesMD5)
		{
			SortNames();
			WriteNumber((.)mNames.Count);
			for (let name in mNames)
				WriteFixedNumber(name.Hash);
			return;
		}
		for (let name in mNameIndices.Keys)
		{
			if (name.Name.Contains(FunctionSamples.cUniqSuffix))
			{
				AddFlag(.NameTable, SampleSection.cHasUniqSuffix);
				break;
			}
		}
		WriteNameTable();
	}

	Result<void, SampleProfError> WriteContexts()
	{
		mContexts.Sort(scope (a, b) => a <=> b);
		WriteNumber((.)mContexts.Count);
		for (let context in mContexts)
		{
			mContextIndices[context.Hash] = (.)@context.Index;
			WriteNumber((.)context.mFrames.Length);
			for (let frame in context.mFrames)
			{
				Try!(WriteName(frame.mFunc));
				WriteLocation(frame.mLocation);
			}
		}
		return .Ok;
	}

	Result<void, SampleProfError> WriteOffsets()
	{
		WriteNumber((.)mOffsets.Count);
		if (FunctionSamples.sIsCS)
		{
			mOffsets.Sort(scope (a, b) => a.context <=> b.context);
			AddFlag(.FuncOffsetTable, SampleSection.cOrdered);
		}
		for (let (context, offset) in mOffsets)
		{
			Try!(WriteContext(context));
			WriteNumber(offset);
		}
		mOffsets.Clear();
		return .Ok;
	}

	Result<void, SampleProfError> WriteMetadata(FunctionSamples samples)
	{
		Try!(WriteContext(samples.mContext));
		if (FunctionSamples.sIsProbeBased)
			WriteNumber(samples.mFunctionHash);
		if (FunctionSamples.sIsCS || FunctionSamples.sIsPreInlined)
			WriteNumber((uint32)samples.mContext.mAttributes);
		if (FunctionSamples.sIsCS)
			return .Ok;
		WriteNumber(CountCallees(samples));
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				WriteLocation(site.key);
				Try!(WriteMetadata(callee.value));
			}
		}
		return .Ok;
	}

	Result<void, SampleProfError> WriteSection(int layoutIndex, SampleProfileMap profiles)
	{
		let type = mLayout[layoutIndex].mType;
		switch (type)
		{
		case .ProfileSymbolList:
			if (mSymbols?.mIsCompressed ?? false)
				AddFlag(type, SampleSection.cCompress);
		case .FuncMetadata:
			if (FunctionSamples.sIsProbeBased)
				AddFlag(type, SampleSection.cIsProbeBased);
			if (FunctionSamples.sIsCS || FunctionSamples.sIsPreInlined)
				AddFlag(type, SampleSection.cHasAttribute);
		case .ProfSummary:
			if (FunctionSamples.sIsCS)
				AddFlag(type, SampleSection.cFullContext);
			if (FunctionSamples.sIsPreInlined)
				AddFlag(type, SampleSection.cIsPreInlined);
			if (FunctionSamples.sIsFS)
				AddFlag(type, SampleSection.cFSDiscriminator);
			if (sWritesTypes)
				AddFlag(type, SampleSection.cHasTypes);
		default:
		}
		let start = mBytes.Count;
		switch (type)
		{
		case .ProfSummary: WriteSummary(profiles);
		case .NameTable: WriteNames(profiles);
		case .CSNameTable: Try!(WriteContexts());
		case .LBRProfile:
			mProfileStart = start;
			Try!(WriteFunctions(profiles));
		case .FuncOffsetTable: Try!(WriteOffsets());
		case .FuncMetadata:
			if (FunctionSamples.sIsProbeBased || FunctionSamples.sIsCS || FunctionSamples.sIsPreInlined)
			{
				for (let entry in profiles)
					Try!(WriteMetadata(entry.value));
			}
		case .ProfileSymbolList: mSymbols?.Write(mBytes);
		default:
		}
		// The result would have to be what zlib makes of it.
		if (mLayout[layoutIndex].Has(SampleSection.cCompress) && (mBytes.Count != start))
			return .Err(.CompressionNotSupported);
		mLayout[layoutIndex].mOffset = (.)start;
		mLayout[layoutIndex].mSize = (.)(mBytes.Count - start);
		return .Ok;
	}

	protected override Result<void, SampleProfError> WriteAll(SampleProfileMap profiles)
	{
		mNameIndices.Clear();
		mContexts.Clear();
		mContextIndices.Clear();
		mOffsets.Clear();
		WriteMagic();
		WriteFixedNumber((.)mLayout.Count);
		let table = mBytes.Count;
		for (int i < mLayout.Count * 4)
			WriteFixedNumber(0);
		if (!mIsSplit)
		{
			for (let index in int[?](0, 1, 2, 4, 5, 3, 6))
				Try!(WriteSection(index, profiles));
		}
		else
		{
			// These do not own the profiles.
			let withInlined = scope SampleProfileMap(), flat = scope SampleProfileMap();
			defer { withInlined.Clear(); flat.Clear(); }
			for (let entry in profiles)
			{
				(entry.value.mCallsites.IsEmpty ? flat : withInlined).TryAdd(entry.key, let target);
				*target = entry.value;
			}
			Try!(WriteSection(0, profiles));
			Try!(WriteSection(1, profiles));
			Try!(WriteSection(3, withInlined));
			Try!(WriteSection(2, withInlined));
			mLayout[5].mFlags |= SampleSection.cFlat;
			Try!(WriteSection(5, flat));
			mLayout[4].mFlags |= SampleSection.cFlat;
			Try!(WriteSection(4, flat));
			Try!(WriteSection(6, profiles));
			Try!(WriteSection(7, profiles));
		}
		for (int i < mLayout.Count)
		{
			let section = mLayout[i];
			var fields = uint64[4]((.)section.mType, section.mFlags, section.mOffset, section.mSize);
			Internal.MemCpy(&mBytes[table + i * 32], &fields, 32);
		}
		return .Ok;
	}
}
