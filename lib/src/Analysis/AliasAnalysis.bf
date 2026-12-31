// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/AliasAnalysis.cpp and llvm/include/llvm/Analysis/AliasAnalysis.h
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

struct AliasResult
{
	public enum Kind : uint8
	{
		/// The accesses never touch the same byte.
		NoAlias,
		MayAlias,
		/// They overlap, but do not start at the same address.
		PartialAlias,
		/// They start at the same address.
		MustAlias
	}

	public Kind mKind;
	public bool mHasOffset;
	/// Start of the second access relative to the first one, for PartialAlias.
	public int32 mOffset;

	public this(Kind kind)
	{
		mKind = kind;
		mHasOffset = false;
		mOffset = 0;
	}

	public static Self NoAlias => .(Kind.NoAlias);
	public static Self MayAlias => .(Kind.MayAlias);
	public static Self PartialAlias => .(Kind.PartialAlias);
	public static Self MustAlias => .(Kind.MustAlias);

	/// Offsets are not compared.
	public static bool operator==(Self a, Self b) => a.mKind == b.mKind;
	public static bool operator!=(Self a, Self b) => a.mKind != b.mKind;
	/// Offsets have to be the same, too.
	public bool IsSame(Self other) => (mKind == other.mKind) && (mHasOffset == other.mHasOffset) && (mOffset == other.mOffset);

	/// Offsets that need more than 23 bits are not kept, as upstream.
	public void SetOffset(int64 offset) mut
	{
		if ((offset >= -(1 << 22)) && (offset < (1 << 22)))
		{
			mHasOffset = true;
			mOffset = (.)offset;
		}
	}

	/// The result for the same accesses in the other order.
	public Self Swapped(bool isSwapped = true)
	{
		var result = this;
		if (isSwapped && mHasOffset)
			result.SetOffset(-(int64)mOffset);
		return result;
	}

	public override void ToString(String text)
	{
		mKind.ToString(text);
		if (mHasOffset)
			text.AppendF(" (off {})", mOffset);
	}
}

/// Tells whether others may know a pointer at some point.
abstract class CaptureAnalysis
{
	/// Which provenance of an object is captured before an instruction, or, if orAt is set, also by it. Without an
	/// instruction it is asked for the end of the function.
	public abstract CaptureComponents GetCapturesBefore(Value object, Instruction inst, bool orAt);
}

/// Asks once for the whole function.
class SimpleCaptureAnalysis : CaptureAnalysis
{
	Dictionary<Value, CaptureComponents> mCache ~ delete _;

	public override CaptureComponents GetCapturesBefore(Value object, Instruction inst, bool orAt)
	{
		if (!AAResults.IsIdentifiedFunctionLocal(object))
			return .Provenance;
		if (mCache == null)
			mCache = new .();
		if (mCache.TryGetValue(object, let known))
			return known;
		let captured = CaptureTracking.MayBeCaptured(object, false, .Provenance, => CaptureTracking.StopAtFullProvenance);
		mCache[object] = captured;
		return captured;
	}
}

/// Finds the place that all captures follow. Tell it about removed instructions.
class EarliestEscapeAnalysis : CaptureAnalysis
{
	DominatorTree mTree;
	LoopInfo mLoops;
	Dictionary<Value, (Instruction inst, CaptureComponents captured)> mEarliest = new .() ~ delete _;
	Dictionary<Instruction, List<Value>> mObjects = new .() ~ DeleteDictionaryAndValues!(_);

	/// The loops may be null.
	public this(DominatorTree tree, LoopInfo loops = null)
	{
		mTree = tree;
		mLoops = loops;
	}

	public override CaptureComponents GetCapturesBefore(Value object, Instruction inst, bool orAt)
	{
		if (!AAResults.IsIdentifiedFunctionLocal(object))
			return .Provenance;
		if (!mEarliest.TryGetValue(object, var earliest))
		{
			earliest.inst = CaptureTracking.FindEarliest(object, mTree.mRoots[0].mFunc, false, mTree, .Provenance, out earliest.captured);
			mEarliest[object] = earliest;
			if (earliest.inst != null)
			{
				if (mObjects.TryAdd(earliest.inst, ?, let objects))
					*objects = new .();
				(*objects).Add(object);
			}
		}
		if (earliest.inst == null)
			return .None;
		if (inst == null)
			return earliest.captured;
		if (inst == earliest.inst)
			return (orAt || Reachability.IsInCycle(inst, mTree, mLoops)) ? earliest.captured : .None;
		return Reachability.Between(earliest.inst, inst, null, mTree, mLoops) ? earliest.captured : .None;
	}

	public void RemoveInstruction(Instruction inst)
	{
		if (mObjects.GetAndRemove(inst) case .Ok(let pair))
		{
			for (let object in pair.value)
				mEarliest.Remove(object);
			delete pair.value;
		}
	}
}

/// State of one alias query with all queries that it leads to, or of many queries while the function stays the same.
class AAQuery
{
	public struct Location : IHashable
	{
		public Value mPtr;
		public LocationSize mSize;
		public bool mMayBeCrossIteration;

		public this(Value ptr, LocationSize size, bool mayBeCrossIteration)
		{
			mPtr = ptr;
			mSize = size;
			mMayBeCrossIteration = mayBeCrossIteration;
		}

		public static bool operator==(Self a, Self b) => (a.mPtr == b.mPtr) && (a.mSize == b.mSize) && (a.mMayBeCrossIteration == b.mMayBeCrossIteration);
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPtr) / 16 * 31 + mSize.GetHashCode() * 2 + (mMayBeCrossIteration ? 1 : 0);
	}

	public struct Pair : IHashable
	{
		public Location mA, mB;

		public this(Location a, Location b)
		{
			mA = a;
			mB = b;
		}

		public static bool operator==(Self a, Self b) => (a.mA == b.mA) && (a.mB == b.mB);
		public int GetHashCode() => mA.GetHashCode() * 37 + mB.GetHashCode();
	}

	public struct Entry
	{
		public const int32 cDefinitive = -2, cAssumptionBased = -1;

		public AliasResult mResult;
		/// How often this unproven NoAlias was used, or one of the constants.
		public int32 mNumUses;

		public this(AliasResult result, int32 numUses)
		{
			mResult = result;
			mNumUses = numUses;
		}

		/// Does not rely on anything unproven.
		public bool IsDefinitive => mNumUses == cDefinitive;
		public bool IsAssumption => mNumUses >= 0;
	}

	public AAResults mAA;
	public CaptureAnalysis mCaptures;
	SimpleCaptureAnalysis mOwnCaptures ~ delete _;
	public Dictionary<Pair, Entry> mCache = new .() ~ delete _;
	public int mDepth;
	/// Uses of unproven NoAlias assumptions so far.
	public int32 mNumAssumptionUses;
	/// Cached results that become wrong if an assumption does.
	public List<Pair> mAssumptionBased = new .() ~ delete _;
	/// The accesses may belong to different iterations of a loop, so equal values may stand for different addresses.
	public bool mMayBeCrossIteration;
	/// Cleared by passes that do not keep the tree current.
	public bool mUseTree = true;

	public this(AAResults aa, CaptureAnalysis captures = null)
	{
		mAA = aa;
		mCaptures = captures ?? (mOwnCaptures = new .());
	}

	// Queries that share what this one has found out already (BatchAAResults).
	public AliasResult Alias(MemoryLocation a, MemoryLocation b, Instruction context = null) => mAA.Alias(a, b, this, context);
	public bool IsNoAlias(MemoryLocation a, MemoryLocation b) => Alias(a, b) == .NoAlias;
	public bool IsMustAlias(MemoryLocation a, MemoryLocation b) => Alias(a, b) == .MustAlias;
	public bool IsMustAlias(Value a, Value b) => IsMustAlias(.(a, .Precise(1)), .(b, .Precise(1)));
	public ModRefInfo GetModRefInfoMask(MemoryLocation location, bool ignoreLocals = false) => mAA.GetModRefInfoMask(location, this, ignoreLocals);
	public bool PointsToConstantMemory(MemoryLocation location, bool orLocal = false) => GetModRefInfoMask(location, orLocal).IsNone;
	public ModRefInfo GetModRefInfo(Instruction inst, MemoryLocation? location) => mAA.GetModRefInfo(inst, location, this);
	public ModRefInfo GetModRefInfo(Instruction a, Instruction b) => mAA.GetModRefInfo(a, b, this);
	public ModRefEffects GetEffects(CallBase call) => mAA.GetEffects(call, this);
	public ModRefInfo CallCapturesBefore(Instruction inst, MemoryLocation location, DominatorTree tree) => mAA.CallCapturesBefore(inst, location, tree, this);
}

/// One way to find out about aliasing. Each method answers "anything is possible" if it does not know.
abstract class AliasAnalysis
{
	public virtual AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context) => .MayAlias;
	/// Whether the location may be errno.
	public virtual AliasResult AliasErrno(MemoryLocation location, Module module) => .MayAlias;
	/// What can be done to the location at all: constant memory is never modified. With ignoreLocals, memory that only
	/// the function itself sees does not count.
	public virtual ModRefInfo GetModRefInfoMask(MemoryLocation location, AAQuery query, bool ignoreLocals) => .ModRef;
	public virtual ModRefInfo GetArgModRefInfo(CallBase call, int index) => .ModRef;
	public virtual ModRefEffects GetEffects(CallBase call, AAQuery query) => .Unknown;
	public virtual ModRefEffects GetEffects(IRFunction func) => .Unknown;
	public virtual ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query) => .ModRef;
	public virtual ModRefInfo GetModRefInfo(CallBase a, CallBase b, AAQuery query) => .ModRef;
}

/// The answers of all alias analyses together.
class AAResults : IAnalysis<AAResults>
{
	TargetLibraryInfo mLibrary;
	List<AliasAnalysis> mAnalyses = new .() ~ DeleteContainerAndItems!(_);

	public this(TargetLibraryInfo library) { mLibrary = library; }

	/// Takes ownership.
	public void Add(AliasAnalysis analysis) { mAnalyses.Add(analysis); }

	/// Names for AnalysisManager.mAliasAnalyses.
	public static bool IsKnownName(StringView name) => (name == "basic-aa") || (name == "scoped-noalias-aa") || (name == "tbaa") || (name == "globals-aa");

	public static AAResults Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		let results = new AAResults(library);
		void Add(StringView name)
		{
			switch (name)
			{
			case "basic-aa": results.Add(new BasicAA(func, library, analyses.Get<AssumptionCache>(func), analyses.Get<DominatorTree>(func)));
			case "scoped-noalias-aa": results.Add(new ScopedNoAliasAA());
			// The type sanitizer looks for accesses that break its rules.
			case "tbaa" when func.mAttributes.HasFn(.SanitizeType): break;
			case "tbaa": results.Add(new TypeBasedAA());
			// Used only if it was computed for the module already.
			case "globals-aa":
				if (analyses.mGlobalsAA != null)
					results.Add(new GlobalsAAReference(analyses.mGlobalsAA));
			default: Runtime.FatalError(scope $"Unknown alias analysis {name}");
			}
		}
		if (analyses.mAliasAnalyses != null)
		{
			for (let name in analyses.mAliasAnalyses)
				Add(name);
		}
		else
		{
			Add("basic-aa");
			Add("scoped-noalias-aa");
			Add("tbaa");
			Add("globals-aa");
		}
		return results;
	}

	/// Answers are computed when asked, so only the dominator tree can get outdated.
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => true;

	public AliasResult Alias(MemoryLocation a, MemoryLocation b) => Alias(a, b, scope .(this), null);

	public AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context)
	{
		AliasResult result = .MayAlias;
		query.mDepth++;
		for (let analysis in mAnalyses)
		{
			result = analysis.Alias(a, b, query, context);
			if (result != .MayAlias)
				break;
		}
		query.mDepth--;
		return result;
	}

	public bool IsNoAlias(MemoryLocation a, MemoryLocation b) => Alias(a, b) == .NoAlias;
	public bool IsMustAlias(MemoryLocation a, MemoryLocation b) => Alias(a, b) == .MustAlias;
	public bool IsMustAlias(Value a, Value b) => IsMustAlias(.(a, .Precise(1)), .(b, .Precise(1)));

	public AliasResult AliasErrno(MemoryLocation location, Module module)
	{
		for (let analysis in mAnalyses)
		{
			let result = analysis.AliasErrno(location, module);
			if (result != .MayAlias)
				return result;
		}
		return .MayAlias;
	}

	public ModRefInfo GetModRefInfoMask(MemoryLocation location, bool ignoreLocals = false) => GetModRefInfoMask(location, scope .(this), ignoreLocals);

	public ModRefInfo GetModRefInfoMask(MemoryLocation location, AAQuery query, bool ignoreLocals = false)
	{
		ModRefInfo result = .ModRef;
		for (let analysis in mAnalyses)
		{
			result &= analysis.GetModRefInfoMask(location, query, ignoreLocals);
			if (result.IsNone)
				break;
		}
		return result;
	}

	public bool PointsToConstantMemory(MemoryLocation location, bool orLocal = false) => GetModRefInfoMask(location, orLocal).IsNone;

	public ModRefInfo GetArgModRefInfo(CallBase call, int index)
	{
		ModRefInfo result = .ModRef;
		for (let analysis in mAnalyses)
			result &= analysis.GetArgModRefInfo(call, index);
		return result;
	}

	public ModRefEffects GetEffects(CallBase call) => GetEffects(call, scope .(this));

	public ModRefEffects GetEffects(CallBase call, AAQuery query)
	{
		var result = ModRefEffects.Unknown;
		for (let analysis in mAnalyses)
		{
			result &= analysis.GetEffects(call, query);
			if (result.DoesNotAccessMemory)
				break;
		}
		return result;
	}

	public ModRefEffects GetEffects(IRFunction func)
	{
		var result = ModRefEffects.Unknown;
		for (let analysis in mAnalyses)
			result &= analysis.GetEffects(func);
		return result;
	}

	public ModRefInfo GetModRefInfo(Instruction a, Instruction b) => GetModRefInfo(a, b, scope .(this));

	/// What a does to the memory that b accesses.
	public ModRefInfo GetModRefInfo(Instruction a, Instruction b, AAQuery query)
	{
		if (!a.MayReadOrWriteMemory || !b.MayReadOrWriteMemory)
			return .NoModRef;
		if (let call = b as CallBase)
			return GetModRefInfo(a, call, query);
		return GetModRefInfo(a, MemoryLocation.GetOrNone(b), query).IsNone ? .NoModRef : .ModRef;
	}

	ModRefInfo GetModRefInfo(Instruction inst, CallBase other, AAQuery query)
	{
		if (let call = inst as CallBase)
			return GetModRefInfo(call, other, query);
		let location = MemoryLocation.GetOrNone(inst);
		// A fence or something like it has no location.
		if (location == null)
			return .ModRef;
		return GetModRefInfo(other, location.Value, query).IsNone ? .NoModRef : .ModRef;
	}

	ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query)
	{
		ModRefInfo result = .ModRef;
		for (let analysis in mAnalyses)
		{
			result &= analysis.GetModRefInfo(call, location, query);
			if (result.IsNone)
				return .NoModRef;
		}
		// Nothing modifies constant memory.
		return result & GetModRefInfoMask(location);
	}

	ModRefInfo GetModRefInfo(CallBase a, CallBase b, AAQuery query)
	{
		ModRefInfo result = .ModRef;
		for (let analysis in mAnalyses)
		{
			result &= analysis.GetModRefInfo(a, b, query);
			if (result.IsNone)
				return .NoModRef;
		}
		let effectsA = GetEffects(a, query);
		if (effectsA.DoesNotAccessMemory)
			return .NoModRef;
		let effectsB = GetEffects(b, query);
		if (effectsB.DoesNotAccessMemory)
			return .NoModRef;
		if (effectsA.OnlyReadsMemory && effectsB.OnlyReadsMemory)
			return .NoModRef;
		if (effectsA.OnlyReadsMemory)
			result &= .Ref;
		else if (effectsA.OnlyWritesMemory)
			result &= .Mod;

		if (effectsB.OnlyAccessesArgPointees)
		{
			ModRefInfo found = .NoModRef;
			for (int i < b.mNumArgs)
			{
				if (!b.GetOperand(i).mType.IsPointer)
					continue;
				let access = GetArgModRefInfo(b, i);
				// Reads do not depend on other reads.
				ModRefInfo mask = access.IsMod ? .ModRef : access.IsRef ? .Mod : .NoModRef;
				mask &= GetModRefInfo(a, MemoryLocation.GetForArgument(b, i, mLibrary), query);
				found = (found | mask) & result;
				if (found == result)
					break;
			}
			return found;
		}

		if (effectsA.OnlyAccessesArgPointees)
		{
			ModRefInfo found = .NoModRef;
			for (int i < a.mNumArgs)
			{
				if (!a.GetOperand(i).mType.IsPointer)
					continue;
				let access = GetArgModRefInfo(a, i);
				let other = GetModRefInfo(b, MemoryLocation.GetForArgument(a, i, mLibrary), query);
				if ((access.IsMod && !other.IsNone) || (access.IsRef && other.IsMod))
					found = (found | access) & result;
				if (found == result)
					break;
			}
			return found;
		}
		return result;
	}

	public ModRefInfo GetModRefInfo(Instruction inst, MemoryLocation? location) => GetModRefInfo(inst, location, scope .(this));

	/// What an instruction does to a location, or, without one, to any memory.
	public ModRefInfo GetModRefInfo(Instruction inst, MemoryLocation? location, AAQuery query)
	{
		if (let call = inst as CallBase)
			return (location == null) ? GetEffects(call, query).ModRef : GetModRefInfo(call, location.Value, query);
		// Null is nothing known, also for a location without a pointer.
		let isKnown = (location != null) && (location.Value.mPtr != null);

		bool IsNoAlias() => isKnown && (Alias(.Get(inst), location.Value, query, inst) == .NoAlias);
		switch (inst.mOpcode)
		{
		case .Load:
			if (((MemoryInst)inst).mOrdering > .Unordered)
				return .ModRef;
			return IsNoAlias() ? .NoModRef : .Ref;
		case .Store:
			if (((MemoryInst)inst).mOrdering > .Unordered)
				return .ModRef;
			if (IsNoAlias())
				return .NoModRef;
			return (isKnown && !GetModRefInfoMask(location.Value).IsMod) ? .NoModRef : .Mod;
		case .AtomicCmpXchg, .AtomicRMW:
			if (((MemoryInst)inst).mOrdering > .Monotonic)
				return .ModRef;
			return IsNoAlias() ? .NoModRef : .ModRef;
		case .VAArg:
			if (IsNoAlias())
				return .NoModRef;
			return isKnown ? GetModRefInfoMask(location.Value, query) : .ModRef;
		case .Fence, .CatchPad, .CatchRet: return isKnown ? GetModRefInfoMask(location.Value, query) : .ModRef;
		default: return .NoModRef;
		}
	}

	/// What a call may do to a location that only a capture before it would let it know.
	public ModRefInfo CallCapturesBefore(Instruction inst, MemoryLocation location, DominatorTree tree, AAQuery query)
	{
		if (tree == null)
			return .ModRef;
		let object = ValueTracking.GetUnderlyingObject(location.mPtr);
		if (!IsIdentifiedFunctionLocal(object))
			return .ModRef;
		let call = inst as CallBase;
		if ((call == null) || (call == object))
			return .ModRef;
		if (CaptureTracking.MayBeCapturedBefore(object, true, inst, tree, true, .Provenance).Anything)
			return .ModRef;

		ModRefInfo result = .NoModRef;
		for (int i < call.NumOperands)
		{
			let operand = call.GetOperand(i);
			if (!call.IsDataOperand(i) || !operand.mType.IsPointer)
				continue;
			// This is a capture, which was not found before the call.
			if (((CaptureComponents)(call.GetCaptureInfo(i) & 15)).AnyProvenance)
				continue;
			if (Alias(.GetBeforeOrAfter(operand), .GetBeforeOrAfter(object), query, call) == .NoAlias)
				continue;
			if ((i < call.mNumArgs) && call.ParamHasAttr(i, .ReadNone))
				continue;
			if (!call.OnlyReadsMemory(i))
				return .ModRef;
			result = .Ref;
		}
		return result;
	}

	/// Whether one of the instructions from first to last, in the same block, accesses the location in a way of mode.
	public bool CanRangeModRef(Instruction first, Instruction last, MemoryLocation location, ModRefInfo mode)
	{
		for (var inst = first; true; inst = inst.mNext)
		{
			if (!(GetModRefInfo(inst, location) & mode).IsNone)
				return true;
			if (inst == last)
				return false;
		}
	}

	public bool CanModify(BasicBlock block, MemoryLocation location) => CanRangeModRef(block.mFirst, block.mLast, location, .Mod);

	/// Returns memory that nothing else points to.
	public static bool IsNoAliasCall(Value value) => (value is CallBase) && (((CallBase)value).GetRetAttr(.NoAlias) != null);

	static bool IsNoAliasOrByValArgument(Value value)
	{
		let argument = value as Argument;
		return (argument != null) && (argument.mFunc.mAttributes.HasParam(argument.mIndex, .NoAlias) || argument.mFunc.mAttributes.HasParam(argument.mIndex, .ByVal));
	}

	/// The value stands for an object of its own, different from all other identified objects.
	public static bool IsIdentifiedObject(Value value) =>
		(value is AllocaInst) || ((value is GlobalValue) && !IsAlias(value)) || IsNoAliasCall(value) || IsNoAliasOrByValArgument(value);

	static bool IsAlias(Value value) => (value is GlobalIndirect) && !((GlobalIndirect)value).mIsIFunc;

	/// The object cannot be known to others, unless the function tells them.
	public static bool IsIdentifiedFunctionLocal(Value value) => (value is AllocaInst) || IsNoAliasCall(value) || IsNoAliasOrByValArgument(value);

	/// The pointer comes from somewhere that only knows captured addresses.
	public static bool IsEscapeSource(Value value)
	{
		if (let call = value as CallBase)
		{
			if (ValueTracking.IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(call, true))
				return false;
			// An argument that only the result captures may be the result.
			for (int i < call.mNumArgs)
			{
				if (!call.GetOperand(i).mType.IsPointer)
					continue;
				let info = call.GetCaptureInfo(i);
				if (((info >> 4) & ~info & 15) != 0)
					return false;
			}
			return true;
		}
		if (let inst = value as Instruction)
		{
			switch (inst.mOpcode)
			{
			case .Load, .IntToPtr, .ExtractValue, .ExtractElement: return true;
			default: return false;
			}
		}
		return (value as ConstantExpr)?.mOpcode == .IntToPtr;
	}

	/// The caller cannot see what is in the object when the function unwinds, maybe only if it was not captured.
	public static bool IsNotVisibleOnUnwind(Value object, out bool requiresNoCapture)
	{
		requiresNoCapture = false;
		if (object is AllocaInst)
			return true;
		if (let argument = object as Argument)
		{
			let attributes = argument.mFunc.mAttributes;
			return attributes.HasParam(argument.mIndex, .ByVal) || attributes.HasParam(argument.mIndex, .DeadOnUnwind);
		}
		requiresNoCapture = IsNoAliasCall(object);
		return requiresNoCapture;
	}

	/// A store to the object may be added, maybe only to the bytes that are explicitly dereferenceable.
	public static bool IsWritableObject(Value object, out bool onlyDereferenceable)
	{
		onlyDereferenceable = false;
		if (object is AllocaInst)
			return true;
		if (let argument = object as Argument)
		{
			let attributes = argument.mFunc.mAttributes;
			if (attributes.HasParam(argument.mIndex, .Writable) && attributes.HasParam(argument.mIndex, .NoAlias))
			{
				onlyDereferenceable = true;
				return true;
			}
			return attributes.HasParam(argument.mIndex, .ByVal);
		}
		return IsNoAliasCall(object);
	}
}
