// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/ProfileData/SampleProf.h and llvm/lib/ProfileData/SampleProf.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.ProfileData;

enum SampleProfError
{
	case Success, BadMagic, UnsupportedVersion, TooLarge, Truncated, Malformed, UnrecognizedFormat, UnsupportedWritingFormat, TruncatedNameTable,
		NotImplemented, CounterOverflow, OStreamSeekUnsupported, UncompressFailed, ZlibUnavailable, HashMismatch, IllegalLineOffset;
	// Of our own
	case CannotRead, CompressionNotSupported, GCCNotSupported;

	public StringView Message
	{
		get
		{
			switch (this)
			{
			case .Success: return "Success";
			case .BadMagic: return "Invalid sample profile data (bad magic)";
			case .UnsupportedVersion: return "Unsupported sample profile format version";
			case .TooLarge: return "Too much profile data";
			case .Truncated: return "Truncated profile data";
			case .Malformed: return "Malformed sample profile data";
			case .UnrecognizedFormat: return "Unrecognized sample profile encoding format";
			case .UnsupportedWritingFormat: return "Profile encoding format unsupported for writing operations";
			case .TruncatedNameTable: return "Truncated function name table";
			case .NotImplemented: return "Unimplemented feature";
			case .CounterOverflow: return "Counter overflow";
			case .OStreamSeekUnsupported: return "Ostream does not support seek";
			case .UncompressFailed: return "Uncompress failure";
			case .ZlibUnavailable: return "Zlib is unavailable";
			case .HashMismatch: return "Function hash mismatch";
			case .IllegalLineOffset: return "Illegal line offset in sample profile data";
			case .CannotRead: return "No such file or directory";
			case .CompressionNotSupported: return "writing compressed sections of sample profiles is not supported yet";
			case .GCCNotSupported: return "sample profiles in the format of GCC are not supported yet";
			}
		}
	}

	/// Keeps the first error.
	public void Merge(Self other) mut
	{
		if (this == .Success)
			this = other;
	}
}

static class SaturatingMath
{
	/// a * b + c
	public static uint64 MultiplyAdd(uint64 a, uint64 b, uint64 c, out bool overflows)
	{
		overflows = (a != 0) && (b > uint64.MaxValue / a);
		if (overflows)
			return uint64.MaxValue;
		let product = a * b;
		overflows = product > uint64.MaxValue - c;
		return overflows ? uint64.MaxValue : product + c;
	}

	/// Adds value times weight to the sum.
	public static SampleProfError Add(ref uint64 sum, uint64 value, uint64 weight)
	{
		sum = MultiplyAdd(value, weight, sum, let overflows);
		return overflows ? .CounterOverflow : .Success;
	}
}

/// A line, counted from that of the function, or the number of a probe.
struct LineLocation : this(uint32 mLine, uint32 mDiscriminator), IHashable
{
	public static int operator<=>(Self a, Self b) => (a.mLine != b.mLine) ? a.mLine <=> b.mLine : a.mDiscriminator <=> b.mDiscriminator;
	public uint64 Hash => ((uint64)mDiscriminator << 32) | mLine;
	public int GetHashCode() => (.)Hash;

	public override void ToString(String strBuffer)
	{
		mLine.ToString(strBuffer);
		if (mDiscriminator > 0)
			strBuffer.AppendF($".{mDiscriminator}");
	}
}

typealias TypeCountMap = SortedMap<FunctionId, uint64>;

/// The samples of a line, and what it called.
class SampleRecord
{
	public uint64 mSamples;
	public SortedMap<FunctionId, uint64> mTargets ~ delete _;

	public bool HasCalls => (mTargets != null) && !mTargets.IsEmpty;
	public int NumTargets => mTargets?.Count ?? 0;

	public SampleProfError AddSamples(uint64 samples, uint64 weight = 1) => SaturatingMath.Add(ref mSamples, samples, weight);

	public SampleProfError AddTarget(FunctionId target, uint64 samples, uint64 weight = 1)
	{
		if (mTargets == null)
			mTargets = new .();
		mTargets.TryAdd(target, let count);
		return SaturatingMath.Add(ref *count, samples, weight);
	}

	/// Returns how many there were.
	public uint64 RemoveTarget(FunctionId target)
	{
		if (mTargets == null)
			return 0;
		let count = mTargets.Get(target);
		mTargets.Remove(target);
		return count;
	}

	public uint64 TargetSum
	{
		get
		{
			uint64 sum = 0;
			if (mTargets != null)
			{
				for (let target in mTargets)
					sum = sum &+ target.value;
			}
			return sum;
		}
	}

	/// The most frequent ones first
	public static void Sort(SortedMap<FunctionId, uint64> targets, List<(FunctionId target, uint64 count)> result)
	{
		if (targets == null)
			return;
		for (let target in targets)
			result.Add((target.key, target.value));
		result.Sort(scope (a, b) => (a.count != b.count) ? b.count <=> a.count : a.target <=> b.target);
	}

	public SampleProfError Merge(SampleRecord other, uint64 weight = 1)
	{
		var result = AddSamples(other.mSamples, weight);
		if (other.mTargets != null)
		{
			for (let target in other.mTargets)
				result.Merge(AddTarget(target.key, target.value, weight));
		}
		return result;
	}

	/// The samples and calls as in text profiles, behind a prefix for calls.
	public void Write(String text, StringView callPrefix)
	{
		mSamples.ToString(text);
		if (!HasCalls)
			return;
		text.Append(callPrefix);
		let sorted = scope List<(FunctionId target, uint64 count)>();
		Sort(mTargets, sorted);
		for (let (target, count) in sorted)
		{
			text.Append(' ');
			target.ToString(text);
			text.Append(':');
			count.ToString(text);
		}
	}
}

enum ContextState : uint32
{
	case Unknown = 0;
	/// From the profile
	case Raw = 1;
	/// Made when a context was promoted
	case Synthetic = 2;
	/// Inlined into the caller
	case Inlined = 4;
	/// Merged into the base profile
	case Merged = 8;
}

enum ContextAttribute : uint32
{
	case None = 0;
	/// The profiled build inlined the function there.
	case WasInlined = 1;
	case ShouldBeInlined = 2;
	case DuplicatedIntoBase = 4;
}

/// A function and where it calls the next one
struct SampleContextFrame : this(FunctionId mFunc, LineLocation mLocation)
{
	public static bool operator==(Self a, Self b) => (a.mLocation == b.mLocation) && (a.mFunc == b.mFunc);

	public uint64 Hash
	{
		get
		{
			let location = mLocation.Hash;
			return mFunc.Hash &+ (location << 5) &+ location;
		}
	}

	public void ToString(String strBuffer, bool withLocation)
	{
		mFunc.ToString(strBuffer);
		if (withLocation)
		{
			strBuffer.Append(':');
			mLocation.ToString(strBuffer);
		}
	}
}

/// A function, maybe with the calls that led to it. The frames belong to others.
struct SampleContext
{
	public FunctionId mFunc;
	public Span<SampleContextFrame> mFrames;
	public ContextState mState;
	public ContextAttribute mAttributes;

	public this() { this = default; }

	public this(FunctionId func)
	{
		this = default;
		mFunc = func;
	}

	public this(Span<SampleContextFrame> frames, ContextState state = .Raw)
	{
		this = default;
		SetContext(frames, state);
	}

	public void SetContext(Span<SampleContextFrame> frames, ContextState state) mut
	{
		mFrames = frames;
		mFunc = frames[frames.Length - 1].mFunc;
		mState = state;
	}

	public void SetFunction(FunctionId func) mut
	{
		mFunc = func;
		mFrames = default;
		mState = .Unknown;
	}

	public bool HasContext => mState != .Unknown;
	public bool IsBase => mFrames.Length == 1;
	public bool HasState(ContextState state) => (mState & state) != 0;
	public bool HasAttribute(ContextAttribute attribute) => (mAttributes & attribute) != 0;

	/// Parses "main:3 @ foo:5.1 @ bar".
	public static void ParseFrames(StringView text, List<SampleContextFrame> frames)
	{
		var rest = text;
		while (!rest.IsEmpty)
		{
			let end = rest.IndexOf(" @ ");
			let frame = (end < 0) ? rest : rest.Substring(0, end);
			rest = (end < 0) ? "" : rest.Substring(end + 3);
			let colon = frame.IndexOf(':');
			var location = LineLocation(0, 0);
			if (colon >= 0)
			{
				let place = frame.Substring(colon + 1);
				let dot = place.IndexOf('.');
				location.mLine = (.)int32.Parse((dot < 0) ? place : place.Substring(0, dot)).GetValueOrDefault();
				if (dot >= 0)
					location.mDiscriminator = uint32.Parse(place.Substring(dot + 1)).GetValueOrDefault();
			}
			frames.Add(.(.((colon < 0) ? frame : frame.Substring(0, colon)), location));
		}
	}

	public static void WriteFrames(Span<SampleContextFrame> frames, String strBuffer, bool includeLeafLocation = false)
	{
		for (int i < frames.Length)
		{
			if (i > 0)
				strBuffer.Append(" @ ");
			frames[i].ToString(strBuffer, (i != frames.Length - 1) || includeLeafLocation);
		}
	}

	public override void ToString(String strBuffer)
	{
		if (HasContext)
			WriteFrames(mFrames, strBuffer);
		else
			mFunc.ToString(strBuffer);
	}

	public uint64 Hash
	{
		get
		{
			if (!HasContext)
				return mFunc.Hash;
			let hashes = scope List<uint64>();
			for (let frame in mFrames)
				hashes.Add(frame.Hash);
			return Hashing.CombineRange(hashes);
		}
	}

	static bool AreEqual(Span<SampleContextFrame> a, Span<SampleContextFrame> b)
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (!(a[i] == b[i]))
				return false;
		}
		return true;
	}

	public static bool operator==(Self a, Self b) => (a.mState == b.mState) && (a.mFunc == b.mFunc) && AreEqual(a.mFrames, b.mFrames);

	public static int operator<=>(Self a, Self b)
	{
		if (a.mState != b.mState)
			return (uint32)a.mState <=> (uint32)b.mState;
		if (!a.HasContext)
			return a.mFunc <=> b.mFunc;
		for (int i < Math.Min(a.mFrames.Length, b.mFrames.Length))
		{
			var result = a.mFrames[i].mFunc <=> b.mFrames[i].mFunc;
			if (result == 0)
				result = a.mFrames[i].mLocation <=> b.mFrames[i].mLocation;
			if (result != 0)
				return result;
		}
		return a.mFrames.Length <=> b.mFrames.Length;
	}

	public bool IsPrefixOf(Self other)
	{
		let count = mFrames.Length;
		if (other.mFrames.Length < count)
			return false;
		return (mFrames[count - 1].mFunc == other.mFrames[count - 1].mFunc) && AreEqual(mFrames.Slice(0, count - 1), other.mFrames.Slice(0, count - 1));
	}
}

typealias FunctionSamplesMap = SortedMap<FunctionId, FunctionSamples>;

/// Finds other names of functions in a profile.
interface INameRemapper
{
	StringView? LookUpNameInProfile(StringView name);
}

/// The samples of a function, apart from those of other contexts.
class FunctionSamples
{
	// These describe the profile as a whole. They hold for the whole process, as in upstream.
	public static bool sIsProbeBased, sIsCS, sIsPreInlined, sUseMD5, sHasUniqSuffix = true, sIsFS;

	public const String cLLVMSuffix = ".llvm.";
	public const String cPartSuffix = ".part.";
	public const String cUniqSuffix = ".__uniq.";

	/// That of the control flow graph
	public uint64 mFunctionHash;
	public SampleContext mContext;
	public uint64 mTotalSamples, mHeadSamples;
	public SortedMap<LineLocation, SampleRecord> mBody = new .() ~ delete _;
	public SortedMap<LineLocation, FunctionSamplesMap> mCallsites = new .() ~ delete _;
	public SortedMap<LineLocation, TypeCountMap> mTypeCounts ~ delete _;
	/// From places in the code to those in an outdated profile. Belongs to others.
	public Dictionary<LineLocation, LineLocation> mLocationMap;
	/// The names of hashes. Belongs to others.
	public Dictionary<uint64, StringView> mGUIDToName;

	public this() {}

	public this(SampleContext context)
	{
		mContext = context;
	}

	public ~this()
	{
		ClearBody();
		RemoveCallsites();
		if (mTypeCounts != null)
		{
			for (let entry in mTypeCounts)
				delete entry.value;
		}
	}

	public void ClearBody()
	{
		for (let entry in mBody)
			delete entry.value;
		mBody.Clear();
	}

	public void RemoveCallsites()
	{
		for (let site in mCallsites)
		{
			for (let callee in site.value)
				delete callee.value;
			delete site.value;
		}
		mCallsites.Clear();
	}

	public Self Clone()
	{
		let result = new Self();
		result.mFunctionHash = mFunctionHash;
		result.mContext = mContext;
		result.mTotalSamples = mTotalSamples;
		result.mHeadSamples = mHeadSamples;
		result.mLocationMap = mLocationMap;
		result.mGUIDToName = mGUIDToName;
		for (let entry in mBody)
			result.GetBody(entry.key).Merge(entry.value);
		for (let site in mCallsites)
		{
			let callees = result.GetCallees(site.key, false);
			for (let callee in site.value)
			{
				callees.TryAdd(callee.key, let clone);
				*clone = callee.value.Clone();
			}
		}
		if (mTypeCounts != null)
		{
			for (let entry in mTypeCounts)
				result.AddTypes(entry.key, entry.value, 1, false);
		}
		return result;
	}

	public FunctionId Function => mContext.mFunc;
	public uint64 GUID => mContext.mFunc.Hash;
	public bool IsEmpty => mTotalSamples == 0;

	public StringView GetName(FunctionId func)
	{
		if (!sUseMD5)
			return func.Name;
		StringView name = default;
		mGUIDToName.TryGetValue(func.Hash, out name);
		return name;
	}

	public StringView Name => GetName(mContext.mFunc);

	public SampleProfError AddTotal(uint64 count, uint64 weight = 1) => SaturatingMath.Add(ref mTotalSamples, count, weight);
	public SampleProfError AddHead(uint64 count, uint64 weight = 1) => SaturatingMath.Add(ref mHeadSamples, count, weight);
	public void RemoveTotal(uint64 count) { mTotalSamples -= Math.Min(mTotalSamples, count); }

	/// The record for a line, which is added if necessary.
	public SampleRecord GetBody(LineLocation location)
	{
		if (mBody.TryAdd(location, let record))
			*record = new .();
		return *record;
	}

	/// Returns how many samples there were.
	public uint64 RemoveTargetAndBody(LineLocation location, FunctionId func)
	{
		if (!mBody.TryGet(location, let record))
			return 0;
		let count = Math.Min(record.RemoveTarget(func), record.mSamples);
		record.mSamples -= count;
		if (record.mSamples == 0)
		{
			delete record;
			mBody.Remove(location);
		}
		return count;
	}

	public LineLocation MapLocation(LineLocation location)
	{
		if ((mLocationMap != null) && mLocationMap.TryGetValue(location, let mapped))
			return mapped;
		return location;
	}

	/// The profiles of functions that were inlined at a place, which may be empty.
	public FunctionSamplesMap GetCallees(LineLocation location, bool isInCode = true)
	{
		if (mCallsites.TryAdd(isInCode ? MapLocation(location) : location, let callees))
			*callees = new .();
		return *callees;
	}

	public FunctionSamples GetCallee(LineLocation location, FunctionId func)
	{
		if (GetCallees(location).TryAdd(func, let callee))
			*callee = new .();
		return *callee;
	}

	/// Null if there are none.
	public FunctionSamplesMap FindCallees(LineLocation location) => mCallsites.Get(MapLocation(location));
	public SampleRecord FindBody(LineLocation location) => mBody.Get(MapLocation(location));
	public TypeCountMap FindTypes(LineLocation location) => mTypeCounts?.Get(MapLocation(location));

	public TypeCountMap GetTypes(LineLocation location, bool isInCode = true)
	{
		if (mTypeCounts == null)
			mTypeCounts = new .();
		if (mTypeCounts.TryAdd(isInCode ? MapLocation(location) : location, let types))
			*types = new .();
		return *types;
	}

	public SampleProfError AddTypes(LineLocation location, TypeCountMap other, uint64 weight = 1, bool isInCode = true)
	{
		let types = GetTypes(location, isInCode);
		var result = SampleProfError.Success;
		for (let entry in other)
		{
			types.TryAdd(entry.key, let count);
			result.Merge(SaturatingMath.Add(ref *count, entry.value, weight));
		}
		return result;
	}

	/// No line may have fewer samples than its calls.
	public void UpdateBodyFromTargets()
	{
		for (let entry in mBody)
			entry.value.mSamples = Math.Max(entry.value.mSamples, entry.value.TargetSum);
	}

	public void UpdateTotal()
	{
		mTotalSamples = 0;
		for (let entry in mBody)
			AddTotal(entry.value.mSamples);
		for (let site in mCallsites)
		{
			for (let callee in site.value)
			{
				callee.value.UpdateTotal();
				AddTotal(callee.value.mTotalSamples);
			}
		}
	}

	public void SetSynthetic()
	{
		mContext.mState |= .Synthetic;
		for (let site in mCallsites)
		{
			for (let callee in site.value)
				callee.value.SetSynthetic();
		}
	}

	public void SetAttribute(ContextAttribute attribute)
	{
		mContext.mAttributes |= attribute;
		for (let site in mCallsites)
		{
			for (let callee in site.value)
				callee.value.SetAttribute(attribute);
		}
	}

	/// How often the function was entered. For inlined ones there is no count of that, so the first line decides.
	public uint64 HeadSamplesEstimate
	{
		get
		{
			if (sIsCS && (mHeadSamples != 0))
				return mHeadSamples;
			uint64 count = 0;
			if (!mBody.IsEmpty && (mCallsites.IsEmpty || ((mBody[0].key <=> mCallsites[0].key) < 0)))
				count = mBody[0].value.mSamples;
			else if (!mCallsites.IsEmpty)
			{
				for (let callee in mCallsites[0].value)
					count = count &+ callee.value.HeadSamplesEstimate;
			}
			return (count != 0) ? count : (mTotalSamples > 0) ? 1 : 0;
		}
	}

	public uint64 GetMaxCountInside(bool skipCallsites = false)
	{
		uint64 max = 0;
		for (let entry in mBody)
			max = Math.Max(max, entry.value.mSamples);
		if (skipCallsites)
			return max;
		for (let site in mCallsites)
		{
			for (let callee in site.value)
				max = Math.Max(max, callee.value.GetMaxCountInside());
		}
		return max;
	}

	public SampleProfError Merge(FunctionSamples other, uint64 weight = 1)
	{
		if (mGUIDToName == null)
			mGUIDToName = other.mGUIDToName;
		if (mContext.mFunc.IsEmpty)
			mContext = other.mContext;
		if (mFunctionHash == 0)
			mFunctionHash = other.mFunctionHash;
		else if (mFunctionHash != other.mFunctionHash)
			return .HashMismatch;
		var result = AddTotal(other.mTotalSamples, weight);
		result.Merge(AddHead(other.mHeadSamples, weight));
		for (let entry in other.mBody)
			result.Merge(GetBody(entry.key).Merge(entry.value, weight));
		for (let site in other.mCallsites)
		{
			let callees = GetCallees(site.key);
			for (let callee in site.value)
			{
				if (callees.TryAdd(callee.key, let samples))
					*samples = new .();
				result.Merge((*samples).Merge(callee.value, weight));
			}
		}
		if (other.mTypeCounts != null)
		{
			for (let entry in other.mTypeCounts)
				result.Merge(AddTypes(entry.key, entry.value, weight));
		}
		return result;
	}

	/// The functions that the profiled build inlined or called often, but that have no definition in the module.
	public void FindInlinedFunctions(HashSet<uint64> result, delegate IRFunction(FunctionId func) find, uint64 threshold)
	{
		if (mTotalSamples <= threshold)
			return;
		if (find(Function)?.IsDeclaration ?? true)
			result.Add(GUID);
		for (let entry in mBody)
		{
			if (entry.value.mTargets == null)
				continue;
			for (let target in entry.value.mTargets)
			{
				if ((target.value > threshold) && (find(target.key)?.IsDeclaration ?? true))
					result.Add(target.key.Hash);
			}
		}
		for (let site in mCallsites)
		{
			for (let callee in site.value)
				callee.value.FindInlinedFunctions(result, find, threshold);
		}
	}

	static int LastIndexOf(StringView text, StringView part)
	{
		for (int i = text.Length - part.Length; i >= 0; i--)
		{
			if (text.Substring(i).StartsWith(part))
				return i;
		}
		return -1;
	}

	public static StringView GetCanonicalName(IRFunction func) =>
		GetCanonicalName(func.Name, func.GetFnAttribute("sample-profile-suffix-elision-policy")?.mString ?? "");

	public static StringView GetCanonicalName(StringView name, StringView policy = "selected") =>
		GetCanonicalName(name, policy, cLLVMSuffix, cPartSuffix, cUniqSuffix);

	public static StringView GetCanonicalCoroutineName(StringView name) => GetCanonicalName(name, "selected", ".cleanup", ".destroy", ".resume");

	static StringView GetCanonicalName(StringView name, StringView policy, params Span<StringView> suffixes)
	{
		switch (policy)
		{
		case "", "all":
			let dot = name.IndexOf('.');
			return (dot < 0) ? name : name.Substring(0, dot);
		case "selected":
			var candidate = name;
			for (let suffix in suffixes)
			{
				if ((suffix == cUniqSuffix) && sHasUniqSuffix)
					continue;
				let start = LastIndexOf(candidate, suffix);
				if (start < 0)
					continue;
				let dot = candidate.LastIndexOf('.');
				if ((dot == start) || (dot == start + suffix.Length - 1))
					candidate = candidate.Substring(0, start);
			}
			return candidate;
		default: return name;
		}
	}

	/// How the profile names a function.
	public static FunctionId GetRepresentation(StringView name) =>
		(name.IsEmpty || !sUseMD5) ? .(name) : .(BeefLLVM.MC.MCPseudoProbe.GetGUID(name));

	/// The distance from the line of the function
	public static uint32 GetOffset(MDNode location) =>
		((uint32)location.GetUInt("line") &- (uint32)(location.ScopeNode.Subprogram?.GetUInt("line") ?? 0)) & 0xFFFF;

	public static LineLocation GetCallsite(MDNode location, bool isFS = false)
	{
		if (sIsProbeBased)
			return .(PseudoProbe.GetIndex(location.Discriminator), 0);
		return .(GetOffset(location), isFS ? location.Discriminator : Discriminators.GetBase(location.Discriminator));
	}

	static StringView GetLinkageOrPlainName(MDNode location)
	{
		let subprogram = location.ScopeNode?.Subprogram;
		if (subprogram == null)
			return "";
		let name = subprogram.LinkageName;
		return name.IsEmpty ? subprogram.GetString("name") : name;
	}

	/// The profile of the inlined function that a place belongs to, or null.
	public FunctionSamples FindFunctionSamples(MDNode location, INameRemapper remapper = null, Dictionary<uint64, FunctionId> nameMap = null)
	{
		let stack = scope List<(LineLocation location, StringView name)>();
		var previous = location;
		for (var site = location.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
		{
			stack.Add((GetCallsite(site, sIsFS), GetLinkageOrPlainName(previous)));
			previous = site;
		}
		var samples = this;
		for (int i = stack.Count - 1; (i >= 0) && (samples != null); i--)
			samples = samples.FindCallee(stack[i].location, stack[i].name, remapper, nameMap);
		return samples;
	}

	/// The profile of a function inlined at a place. Without a name, that with the most samples.
	public FunctionSamples FindCallee(LineLocation location, StringView calleeName, INameRemapper remapper, Dictionary<uint64, FunctionId> nameMap = null)
	{
		var name = GetCanonicalName(calleeName);
		let callees = FindCallees(location);
		if (callees == null)
			return null;
		if (callees.TryGet(GetRepresentation(name), let samples))
			return samples;
		if ((nameMap != null) && nameMap.TryGetValue(FunctionId(name).Hash, let mapped))
		{
			name = mapped.Name;
			if (callees.TryGet(GetRepresentation(name), let samples))
				return samples;
		}
		if (let other = remapper?.LookUpNameInProfile(name))
		{
			if (callees.TryGet(GetRepresentation(other), let samples))
				return samples;
		}
		if (!name.IsEmpty)
			return null;
		uint64 max = 0;
		FunctionSamples result = null;
		for (let callee in callees)
		{
			if (callee.value.mTotalSamples >= max)
			{
				max = callee.value.mTotalSamples;
				result = callee.value;
			}
		}
		return result;
	}

	public void FindAllNames(HashSet<FunctionId> names)
	{
		names.Add(Function);
		for (let entry in mBody)
		{
			if (entry.value.mTargets != null)
			{
				for (let target in entry.value.mTargets)
					names.Add(target.key);
			}
		}
		for (let site in mCallsites)
		{
			for (let callee in site.value)
			{
				names.Add(callee.key);
				callee.value.FindAllNames(names);
			}
		}
	}

	static void PrintTypes(String text, LineLocation location, TypeCountMap types)
	{
		if (types.IsEmpty)
			return;
		text.AppendF($"{location}: vtables: ");
		for (let entry in types)
			text.AppendF($"{entry.key}:{entry.value} ");
		text.Append('\n');
	}

	public void Print(String text, int indent = 0)
	{
		if (mFunctionHash != 0)
			text.AppendF($"CFG checksum {mFunctionHash}\n");
		text.AppendF($"{mTotalSamples}, {mHeadSamples}, {mBody.Count} sampled lines\n");
		text.Append(' ', indent);
		if (!mBody.IsEmpty)
		{
			text.Append("Samples collected in the function's body {\n");
			for (let entry in mBody)
			{
				text.Append(' ', indent + 2);
				entry.key.ToString(text);
				text.Append(": ");
				entry.value.Write(text, ", calls:");
				text.Append('\n');
				if (let types = FindTypes(entry.key))
				{
					text.Append(' ', indent + 2);
					PrintTypes(text, entry.key, types);
				}
			}
			text.Append(' ', indent);
			text.Append("}\n");
		}
		else
			text.Append("No samples collected in the function's body\n");
		text.Append(' ', indent);
		if (!mCallsites.IsEmpty)
		{
			text.Append("Samples collected in inlined callsites {\n");
			for (let site in mCallsites)
			{
				for (let callee in site.value)
				{
					text.Append(' ', indent + 2);
					text.AppendF($"{site.key}: inlined callee: {callee.value.Function}: ");
					callee.value.Print(text, indent + 4);
				}
				if (let types = mTypeCounts?.Get(site.key))
				{
					text.Append(' ', indent + 2);
					PrintTypes(text, site.key, types);
				}
			}
			text.Append(' ', indent);
			text.Append("}\n");
		}
		else
			text.Append("No inlined callsites in this function\n");
	}
}

/// The profiles of functions by the hash of their name or context. Owns them.
class SampleProfileMap : UnorderedMap<FunctionSamples>
{
	public ~this()
	{
		DeleteProfiles();
	}

	void DeleteProfiles()
	{
		for (let entry in this)
			delete entry.value;
	}

	public void DeleteAll()
	{
		DeleteProfiles();
		Clear();
	}

	public FunctionSamples Create(SampleContext context)
	{
		if (TryAdd(context.Hash, let samples))
			*samples = new .(context);
		return *samples;
	}

	/// As operator[] of upstream: a new profile has no context yet.
	public FunctionSamples GetOrAdd(SampleContext context)
	{
		if (TryAdd(context.Hash, let samples))
			*samples = new .();
		return *samples;
	}

	public FunctionSamples Find(SampleContext context) => Get(context.Hash);
	public FunctionSamples Find(StringView name) => Get(FunctionId(name).Hash);

	public void Delete(uint64 hash)
	{
		delete Get(hash);
		Remove(hash);
	}

	/// Those with the most samples first
	public void GetSorted(List<(uint64 hash, FunctionSamples samples)> sorted)
	{
		for (let entry in this)
			sorted.Add((entry.key, entry.value));
		sorted.Sort(scope (a, b) => (a.samples.mTotalSamples != b.samples.mTotalSamples) ?
			b.samples.mTotalSamples <=> a.samples.mTotalSamples : a.samples.mContext <=> b.samples.mContext);
	}

	/// Merges the profiles of rare contexts, or removes them. (SampleContextTrimmer)
	public void TrimAndMergeCold(uint64 threshold, bool trims, bool merges, int frameLength, bool trimsOnlyBase)
	{
		if ((!trims && !merges) || (threshold == 0))
			return;
		let onlyBase = trimsOnlyBase && !merges;
		let cold = scope List<(uint64 hash, FunctionSamples samples)>();
		for (let entry in this)
		{
			if ((entry.value.mTotalSamples < threshold) && (!onlyBase || entry.value.mContext.IsBase))
				cold.Add((entry.key, entry.value));
		}
		let merged = scope SampleProfileMap();
		for (let (hash, samples) in cold)
		{
			if (merges)
			{
				var frames = samples.mContext.mFrames;
				if (frameLength < frames.Length)
					frames = frames.Slice(frames.Length - frameLength);
				merged.Create(.(frames)).Merge(samples);
			}
			Delete(hash);
		}
		for (let entry in merged)
		{
			let context = entry.value.mContext;
			if (trims && (entry.value.mTotalSamples < threshold) && (Find(context) == null))
				continue;
			GetOrAdd(context).Merge(entry.value);
		}
	}
}

/// Changes profiles with contexts into nested ones, and flattens either kind.
class ProfileConverter
{
	/// Keeps an additional profile of each function that has all of its contexts merged.
	public static bool sGeneratesMergedBase;

	class FrameNode
	{
		public SortedMap<uint64, FrameNode> mChildren = new .() ~ { for (let child in _) delete child.value; delete _; };
		public FunctionId mFunc;
		public FunctionSamples mSamples;
		public LineLocation mCallsite;

		public FrameNode GetChild(LineLocation callsite, FunctionId callee)
		{
			if (mChildren.TryAdd(SampleContextFrame(callee, callsite).Hash, let child))
				*child = new .() { mFunc = callee, mCallsite = callsite };
			return *child;
		}
	}

	SampleProfileMap mProfiles;
	FrameNode mRoot = new .() ~ delete _;

	public this(SampleProfileMap profiles)
	{
		mProfiles = profiles;
		for (let entry in profiles)
		{
			var node = mRoot;
			var callsite = LineLocation(0, 0);
			for (let frame in entry.value.mContext.mFrames)
			{
				node = node.GetChild(callsite, frame.mFunc);
				callsite = frame.mLocation;
			}
			node.mSamples = entry.value;
		}
	}

	/// Nests the profiles of all contexts in those of their callers.
	public void ConvertCS() { Convert(mRoot); }

	void Convert(FrameNode node)
	{
		let samples = node.mSamples;
		for (let entry in node.mChildren)
		{
			let child = entry.value;
			Convert(child);
			let childSamples = child.mSamples;
			if (childSamples == null)
				continue;
			let func = childSamples.mContext.mFunc;
			let oldHash = childSamples.mContext.Hash;
			childSamples.mContext.SetFunction(func);
			uint64 newHash = 0;
			if (samples != null)
			{
				if (samples.GetCallees(child.mCallsite).TryAdd(func, let nested))
					*nested = childSamples.Clone();
				samples.AddTotal(childSamples.mTotalSamples);
				samples.RemoveTotal(samples.RemoveTargetAndBody(child.mCallsite, func));
			}
			if ((samples == null) || sGeneratesMergedBase)
			{
				let copy = childSamples.Clone();
				mProfiles.GetOrAdd(childSamples.mContext).Merge(copy);
				delete copy;
				newHash = childSamples.mContext.Hash;
				if (samples != null)
					samples.GetCallee(child.mCallsite, func).mContext.mAttributes |= .DuplicatedIntoBase;
			}
			if (newHash != oldHash)
				mProfiles.Delete(oldHash);
		}
	}

	/// Makes one profile for each function, without inlined functions.
	public static void Flatten(SampleProfileMap profiles, SampleProfileMap result, bool isCS = false)
	{
		for (let entry in profiles)
		{
			if (isCS)
				result.Create(.(entry.value.Function)).Merge(entry.value);
			else
				FlattenNested(result, entry.value);
		}
	}

	/// Replaces the profiles.
	public static void Flatten(ref SampleProfileMap profiles, bool isCS = false)
	{
		let result = new SampleProfileMap();
		Flatten(profiles, result, isCS);
		delete profiles;
		profiles = result;
	}

	static void FlattenNested(SampleProfileMap result, FunctionSamples samples)
	{
		FunctionSamples profile;
		if (result.TryAdd(samples.mContext.Hash, let entry))
		{
			profile = samples.Clone();
			*entry = profile;
			profile.RemoveCallsites();
			profile.mTotalSamples = 0;
		}
		else
		{
			profile = *entry;
			for (let line in samples.mBody)
				profile.GetBody(line.key).Merge(line.value);
		}
		var total = samples.mTotalSamples;
		for (let site in samples.mCallsites)
		{
			for (let callee in site.value)
			{
				// Inlined functions become called ones.
				let head = callee.value.HeadSamplesEstimate;
				let record = profile.GetBody(site.key);
				record.AddSamples(head);
				record.AddTarget(callee.value.Function, head);
				total -= Math.Min(total, callee.value.mTotalSamples);
				total = total &+ head;
				FlattenNested(result, callee.value);
			}
		}
		profile.AddTotal(total);
		profile.mHeadSamples = profile.HeadSamplesEstimate;
	}
}

/// The functions of the profiled program. Those without samples are cold rather than new.
class ProfileSymbolList
{
	public static uint64 sCutoff = uint64.MaxValue;

	HashSet<String> mNames = new .() ~ DeleteContainerAndItems!(_);
	public bool mIsCompressed;

	public int Count => mNames.Count;
	public bool Contains(StringView name) => mNames.ContainsAlt(name);

	public void Add(StringView name)
	{
		if (mNames.TryAddAlt(name, let entry))
			*entry = new .(name);
	}

	public void Merge(ProfileSymbolList other)
	{
		for (let name in other.mNames)
			Add(name);
	}

	public SampleProfError Read(Span<uint8> data)
	{
		int start = 0;
		uint64 count = 0;
		while ((start < data.Length) && (count < sCutoff))
		{
			int end = start;
			while ((end < data.Length) && (data[end] != 0))
				end++;
			Add(.((char8*)data.Ptr + start, end - start));
			start = end + 1;
			count++;
		}
		return ((start != data.Length) && (count != sCutoff)) ? .Malformed : .Success;
	}

	void GetSorted(List<StringView> names)
	{
		for (let name in mNames)
			names.Add(name);
		names.Sort(scope (a, b) => FunctionId(a) <=> FunctionId(b));
	}

	public void Write(List<uint8> bytes)
	{
		let names = scope List<StringView>();
		GetSorted(names);
		for (let name in names)
		{
			bytes.AddRange(.((uint8*)name.Ptr, name.Length));
			bytes.Add(0);
		}
	}

	public void Dump(String text)
	{
		text.Append("======== Dump profile symbol list ========\n");
		let names = scope List<StringView>();
		GetSorted(names);
		for (let name in names)
			text.Append(name, "\n");
	}
}
