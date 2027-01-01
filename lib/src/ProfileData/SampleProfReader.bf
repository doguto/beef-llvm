// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/SampleProfReader.cpp and llvm/include/llvm/ProfileData/SampleProfReader.h
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.ProfileData;

/// What is wrong with a profile, as lines of text.
class ProfileDiagnostics
{
	public String mText = new .() ~ delete _;
	public bool mHasErrors;

	public void Report(StringView file, int line, StringView message, bool isWarning = false)
	{
		mText.Append(isWarning ? "warning: " : "error: ");
		if (!file.IsEmpty)
		{
			mText.Append(file);
			if (line > 0)
				mText.AppendF($":{line}");
			mText.Append(": ");
		}
		mText.Append(message, "\n");
		mHasErrors |= !isWarning;
	}
}

enum SampleProfileFormat : uint8
{
	case None = 0, Text = 1, GCC = 3, ExtBinary = 4, Binary = 0xFF;

	/// "SPROF42" and the format
	public uint64 Magic => ((uint64)0x5350524F463432 << 8) | (uint8)this;
}

enum SampleSection : uint64
{
	case Invalid = 0, ProfSummary = 1, NameTable = 2, ProfileSymbolList = 3, FuncOffsetTable = 4, FuncMetadata = 5, CSNameTable = 6, LBRProfile = 32;

	// Flags of all sections, and after that those of single ones
	public const uint64 cCompress = 1, cFlat = 2;
	public const uint64 cMD5Name = 1UL << 32, cFixedLengthMD5 = 2UL << 32, cHasUniqSuffix = 4UL << 32;
	public const uint64 cPartial = 1UL << 32, cFullContext = 2UL << 32, cFSDiscriminator = 4UL << 32, cIsPreInlined = 16UL << 32, cHasTypes = 32UL << 32;
	public const uint64 cIsProbeBased = 1UL << 32, cHasAttribute = 2UL << 32;
	public const uint64 cOrdered = 1UL << 32;

	public StringView Name
	{
		get
		{
			switch (this)
			{
			case .Invalid: return "InvalidSection";
			case .ProfSummary: return "ProfileSummarySection";
			case .NameTable: return "NameTableSection";
			case .ProfileSymbolList: return "ProfileSymbolListSection";
			case .FuncOffsetTable: return "FuncOffsetTableSection";
			case .FuncMetadata: return "FunctionMetadata";
			case .CSNameTable: return "CSNameTableSection";
			case .LBRProfile: return "LBRProfileSection";
			default: return "UnknownSection";
			}
		}
	}
}

struct SampleSectionHeader
{
	public SampleSection mType;
	public uint64 mFlags, mOffset, mSize;
	public int mLayoutIndex;
	public bool Has(uint64 flag) => (mFlags & flag) != 0;
}

/// Reads a profile made from samples. Names in the result point into the file, which the reader keeps.
abstract class SampleProfileReader
{
	/// -profile-isfs
	public static bool sIsFS;
	/// For the pass whose discriminators are read last, the last bit of them. Later ones are cut off.
	const int cBaseBits = Discriminators.cBaseBits, cPassBits = Discriminators.cPassBits;

	public SampleProfileMap mProfiles = new .() ~ delete _;
	public ProfileSummary mSummary ~ delete _;
	public String mFileName ~ delete _;
	protected String mText ~ delete _;
	public ProfileDiagnostics mDiagnostics;
	public SampleProfileFormat mFormat;
	public bool mIsProbeBased, mIsCS, mIsPreInlined, mIsFS, mIsMD5;
	/// Leaves out functions into which nothing was inlined.
	public bool mSkipsFlat;
	protected int mNumCSProfiles;
	/// Reads only the functions of this module, if the format allows it.
	public Module mModule;
	/// From names of the module to those of the profile, by hash
	public Dictionary<uint64, FunctionId> mNameMap;
	public SampleProfileRemapper mRemapper ~ delete _;
	int mLastBit = 31;

	protected uint32 DiscriminatorMask => (!mIsFS || (mLastBit >= 31)) ? uint32.MaxValue : (1U << (mLastBit + 1)) - 1;

	public SampleProfError Read()
	{
		if (ReadContent() case .Err(let error))
			return error;
		mRemapper?.Apply();
		FunctionSamples.sUseMD5 = mIsMD5;
		return .Success;
	}

	protected abstract Result<void, SampleProfError> ReadHeader();
	protected abstract Result<void, SampleProfError> ReadContent();

	/// Reads more functions of a file of which only a part was read.
	public SampleProfError ReadMore(HashSet<StringView> functions)
	{
		let missing = scope HashSet<StringView>();
		for (let name in functions)
		{
			if (mProfiles.Find(name) == null)
				missing.Add(name);
		}
		return (ReadFunctions(missing) case .Err(let error)) ? error : .Success;
	}

	protected virtual Result<void, SampleProfError> ReadFunctions(HashSet<StringView> functions) => .Err(.NotImplemented);

	/// The caller owns it then.
	public virtual ProfileSymbolList TakeSymbolList() => null;
	public virtual List<FunctionId> NameTable => null;
	public virtual void SetUseMD5() { mIsMD5 = true; }
	public virtual bool DumpSections(String text) => false;

	protected void ReportError(int line, StringView message, bool isWarning = false) { mDiagnostics.Report(mFileName, line, message, isWarning); }

	public FunctionSamples GetSamplesFor(IRFunction func) => GetSamplesFor(FunctionSamples.GetCanonicalName(func));

	public FunctionSamples GetSamplesFor(StringView functionName)
	{
		var name = functionName;
		if (let samples = mProfiles.Find(name))
			return samples;
		if ((mNameMap != null) && mNameMap.TryGetValue(FunctionId(name).Hash, let mapped))
		{
			name = mapped.Name;
			if (let samples = mProfiles.Find(name))
				return samples;
		}
		if (let other = mRemapper?.LookUpNameInProfile(name))
			return mProfiles.Find(other);
		return null;
	}

	public void Dump(String text)
	{
		let sorted = scope List<(uint64 hash, FunctionSamples samples)>();
		mProfiles.GetSorted(sorted);
		for (let entry in sorted)
			DumpFunction(entry.samples, text);
	}

	public void DumpFunction(FunctionSamples samples, String text)
	{
		text.AppendF($"Function: {samples.mContext}: ");
		samples.Print(text);
	}

	/// pass is 0 for the discriminators of the compiler's input, or counts the passes that add flow-sensitive ones.
	public static Result<SampleProfileReader, SampleProfError> Create(StringView fileName, ProfileDiagnostics diagnostics, int pass = 0, StringView remapFile = "")
	{
		let text = new String();
		if (BeefLLVM.ProfileData.ProfileFile.Read(fileName, text) case .Err)
		{
			delete text;
			return .Err(.CannotRead);
		}
		return Create(text, (fileName == "-") ? "<stdin>" : fileName, diagnostics, pass, remapFile);
	}

	/// Takes ownership of the text.
	public static Result<SampleProfileReader, SampleProfError> Create(String text, StringView fileName, ProfileDiagnostics diagnostics, int pass = 0, StringView remapFile = "")
	{
		SampleProfileReader reader = null;
		SampleProfError error = .Success;
		let magic = SampleProfileReaderBinary.PeekMagic(text);
		if (magic == SampleProfileFormat.Binary.Magic)
			reader = new SampleProfileReaderRawBinary();
		else if (magic == SampleProfileFormat.ExtBinary.Magic)
			reader = new SampleProfileReaderExtBinary();
		else if (text.StartsWith("adcg*704\0"))
			error = .GCCNotSupported;
		else if (SampleProfileReaderText.HasFormat(text))
			reader = new SampleProfileReaderText();
		else
			error = .UnrecognizedFormat;
		if (reader == null)
		{
			delete text;
			return .Err(error);
		}
		reader.mText = text;
		reader.mFileName = new .(fileName);
		reader.mDiagnostics = diagnostics;
		if (!remapFile.IsEmpty)
		{
			error = SampleProfileRemapper.Create(remapFile, reader, diagnostics, out reader.mRemapper);
			if (error != .Success)
				diagnostics.Report(remapFile, 0, scope $"Could not create remapper: {error.Message}");
		}
		if (error == .Success)
		{
			if (reader.ReadHeader() case .Err(let problem))
				error = problem;
		}
		if (error != .Success)
		{
			delete reader;
			return .Err(error);
		}
		reader.mLastBit = cBaseBits + pass * cPassBits - 1;
		return reader;
	}
}

static class ProfileFile
{
	/// "-" is standard input.
	public static Result<void> Read(StringView fileName, String text)
	{
		let stream = scope FileStream();
		if (fileName == "-")
			stream.OpenStd(.In);
		else if (!File.Exists(fileName) || (stream.Open(fileName, .Read, .Read) case .Err))
			return .Err;
		let buffer = scope uint8[65536]*;
		while ((stream.TryRead(.(buffer, 65536)) case .Ok(let count)) && (count > 0))
			text.Append(StringView((char8*)buffer, count));
		return .Ok;
	}
}

class SampleProfileReaderText : SampleProfileReader
{
	List<List<SampleContextFrame>> mContexts = new .() ~ DeleteContainerAndItems!(_);

	public this() { mFormat = .Text; }

	public override void SetUseMD5() {}

	protected override Result<void, SampleProfError> ReadHeader() => .Ok;

	/// Returns false at the end. Skips comments and empty lines.
	static bool NextLine(StringView text, ref int position, ref int number, out StringView line)
	{
		while (position < text.Length)
		{
			var end = text.IndexOf('\n', position);
			if (end < 0)
				end = text.Length;
			line = text.Substring(position, end - position);
			if (line.EndsWith('\r'))
				line.RemoveFromEnd(1);
			position = end + 1;
			number++;
			if (!line.IsEmpty && (line[0] != '#'))
				return true;
		}
		line = default;
		return false;
	}

	/// Digits only
	static bool ParseNumber(StringView text, out uint64 number)
	{
		number = 0;
		for (let c in text.RawChars)
		{
			if (!c.IsDigit)
				return false;
			let digit = (uint64)(c - '0');
			if (number > (uint64.MaxValue - digit) / 10)
				return false;
			number = number * 10 + digit;
		}
		return !text.IsEmpty;
	}

	static bool ParseNumber(StringView text, out uint32 number)
	{
		uint64 value = 0;
		let isValid = ParseNumber(text, out value) && (value <= uint32.MaxValue);
		number = (.)value;
		return isValid;
	}

	static bool ParseHead(StringView line, out StringView name, out uint64 samples, out uint64 headSamples)
	{
		name = default;
		samples = headSamples = 0;
		if (line[0] == ' ')
			return false;
		let second = line.LastIndexOf(':');
		let first = (second < 1) ? -1 : line.Substring(0, second).LastIndexOf(':');
		if (first < 0)
			return false;
		name = line.Substring(0, first);
		return ParseNumber(line.Substring(first + 1, second - first - 1), out samples) && ParseNumber(line.Substring(second + 1), out headSamples);
	}

	public static bool HasFormat(StringView text)
	{
		int position = 0, number = 0;
		return NextLine(text, ref position, ref number, let line) && ParseHead(line, ?, ?, ?);
	}

	enum LineKind
	{
		CallSite,
		Body,
		Metadata,
		Types
	}

	struct Line
	{
		public LineKind mKind = .Body;
		public int mDepth;
		public uint64 mSamples;
		public LineLocation mLocation;
		public StringView mCallee;
		public uint64 mFunctionHash;
		public uint32 mAttributes;
		public bool mIsFlat;
	}

	const String cTypesPrefix = "vtables ";

	static bool ParseTypes(StringView text, Dictionary<StringView, uint64> types)
	{
		for (let item in text.Split(' ', .RemoveEmptyEntries))
		{
			let colon = item.IndexOf(':');
			uint64 count = 0;
			if ((colon < 0) || !ParseNumber(item.Substring(colon + 1), out count) || !types.TryAdd(item.Substring(0, colon), count))
				return false;
		}
		return true;
	}

	/// name:count, where the name may have colons as well.
	static bool ParseTargets(StringView text, Dictionary<StringView, uint64> targets)
	{
		var rest = text;
		for (;;)
		{
			while (rest.StartsWith(' '))
				rest.RemoveFromStart(1);
			var colon = rest.IndexOf(':');
			if (colon <= 0)
				return false;
			int end = 0;
			uint64 count = 0;
			for (;;)
			{
				let space = rest.IndexOf(' ', colon + 1);
				end = (space < 0) ? rest.Length : space;
				if (ParseNumber(rest.Substring(colon + 1, end - colon - 1), out count))
					break;
				let next = rest.IndexOf(':', colon + 1);
				if (next < 0)
					return false;
				colon = next;
			}
			targets[rest.Substring(0, colon)] = count;
			if (end == rest.Length)
				return true;
			rest = rest.Substring(end);
		}
	}

	static bool ParseLine(StringView text, ref Line line, Dictionary<StringView, uint64> targets)
	{
		while ((line.mDepth < text.Length) && (text[line.mDepth] == ' '))
			line.mDepth++;
		if ((line.mDepth == 0) || (line.mDepth == text.Length))
			return false;
		let content = text.Substring(line.mDepth);
		if (content[0] == '!')
		{
			line.mKind = .Metadata;
			if (text == " !Flat")
			{
				line.mIsFlat = true;
				return true;
			}
			StringView Value(int prefix) => StringView(content, prefix)..Trim();
			if (content.StartsWith("!CFGChecksum:"))
				return ParseNumber(Value(13), out line.mFunctionHash);
			return content.StartsWith("!Attributes:") && ParseNumber(Value(12), out line.mAttributes);
		}
		let colon = content.IndexOf(':');
		let location = (colon < 0) ? content : content.Substring(0, colon);
		let dot = location.IndexOf('.');
		if (!ParseNumber((dot < 0) ? location : location.Substring(0, dot), out line.mLocation.mLine))
			return false;
		if (dot < 0)
		{
			if (line.mLocation.mLine > 0xFFFF)
				return false;
		}
		else if (!ParseNumber(location.Substring(dot + 1), out line.mLocation.mDiscriminator))
			return false;
		if ((colon < 0) || (colon + 2 >= content.Length))
			return false;
		let rest = content.Substring(colon + 2);
		if (rest[0].IsDigit)
		{
			let space = rest.IndexOf(' ');
			if (!ParseNumber((space < 0) ? rest : rest.Substring(0, space), out line.mSamples))
				return false;
			return (space < 0) || ParseTargets(rest.Substring(space), targets);
		}
		if (rest.StartsWith(cTypesPrefix))
		{
			line.mKind = .Types;
			return ParseTypes(rest.Substring(cTypesPrefix.Length), targets);
		}
		line.mKind = .CallSite;
		let last = rest.LastIndexOf(':');
		line.mCallee = (last < 0) ? rest : rest.Substring(0, last);
		return ParseNumber((last < 0) ? rest : rest.Substring(last + 1), out line.mSamples);
	}

	protected override Result<void, SampleProfError> ReadContent()
	{
		mIsFS = sIsFS;
		FunctionSamples.sIsFS = mIsFS;
		let stack = scope List<FunctionSamples>();
		let flat = scope List<FunctionSamples>();
		let targets = scope Dictionary<StringView, uint64>();
		int position = 0, number = 0, metadataDepth = 0, numProbeProfiles = 0;
		var result = SampleProfError.Success;
		while (NextLine(mText, ref position, ref number, let text))
		{
			let isBlank = scope:: String(text)..Trim();
			if (isBlank.IsEmpty || isBlank.StartsWith('#'))
				continue;
			if (text[0] != ' ')
			{
				if (!ParseHead(text, let name, let samples, let headSamples))
				{
					ReportError(number, scope $"Expected 'mangled_name:NUM:NUM', found {text}");
					return .Err(.Malformed);
				}
				metadataDepth = 0;
				SampleContext context;
				if (name.StartsWith('['))
				{
					let frames = new List<SampleContextFrame>();
					mContexts.Add(frames);
					SampleContext.ParseFrames(name.Substring(1, Math.Max(name.Length - 2, 0)), frames);
					context = .((Span<SampleContextFrame>)frames);
					mNumCSProfiles++;
				}
				else
					context = .(FunctionId(name));
				let profile = mProfiles.Create(context);
				result.Merge(profile.AddTotal(samples));
				result.Merge(profile.AddHead(headSamples));
				stack.Clear();
				stack.Add(profile);
				continue;
			}
			var line = Line();
			targets.Clear();
			if (!ParseLine(text, ref line, targets))
			{
				switch (line.mKind)
				{
				case .Metadata: ReportError(number, scope $"Cannot parse metadata: {text}");
				case .Types: ReportError(number, scope $"Expected 'vtables [mangled_vtable:NUM]+', found {text}");
				default: ReportError(number, scope $"Expected 'NUM[.NUM]: NUM[ mangled_name:NUM]*', found {text}");
				}
				return .Err(.Malformed);
			}
			if ((line.mKind != .Metadata) && (line.mDepth == metadataDepth))
			{
				ReportError(number, scope $"Found non-metadata after metadata: {text}");
				return .Err(.Malformed);
			}
			if (stack.IsEmpty)
				return .Err(.Malformed);
			line.mLocation.mDiscriminator &= DiscriminatorMask;
			while (stack.Count > line.mDepth)
				stack.PopBack();
			let profile = stack.Back;
			switch (line.mKind)
			{
			case .CallSite:
				let callee = profile.GetCallee(line.mLocation, .(line.mCallee));
				callee.mContext.SetFunction(.(line.mCallee));
				result.Merge(callee.AddTotal(line.mSamples));
				stack.Add(callee);
				metadataDepth = 0;
			case .Types:
				let types = profile.GetTypes(line.mLocation);
				for (let entry in targets)
				{
					types.TryAdd(.(entry.key), let count);
					result.Merge(SaturatingMath.Add(ref *count, entry.value, 1));
				}
			case .Body:
				let record = profile.GetBody(line.mLocation);
				for (let entry in targets)
					result.Merge(record.AddTarget(.(entry.key), entry.value));
				result.Merge(record.AddSamples(line.mSamples));
			case .Metadata:
				if (line.mFunctionHash != 0)
				{
					profile.mFunctionHash = line.mFunctionHash;
					if (line.mDepth == 1)
						numProbeProfiles++;
				}
				profile.mContext.mAttributes = (.)line.mAttributes;
				if (profile.mContext.HasAttribute(.ShouldBeInlined))
					mIsPreInlined = true;
				metadataDepth = line.mDepth;
				if (!line.mIsFlat)
					break;
				if (line.mDepth == 1)
					flat.Add(profile);
				else
					ReportError(number, "!Flat may only be used at top level function.", true);
			}
		}
		if (mSkipsFlat)
		{
			for (let samples in flat)
				mProfiles.Delete(samples.mContext.Hash);
		}
		mIsCS = mNumCSProfiles > 0;
		mIsProbeBased = numProbeProfiles > 0;
		FunctionSamples.sIsProbeBased = mIsProbeBased;
		FunctionSamples.sIsCS = mIsCS;
		FunctionSamples.sIsPreInlined = mIsPreInlined;
		if (result != .Success)
			return .Err(result);
		mSummary = ProfileSummaryBuilder.ComputeForSamples(mProfiles);
		return .Ok;
	}
}
