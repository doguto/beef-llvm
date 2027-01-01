// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/IndirectCallPromotion.cpp, llvm/lib/Analysis/IndirectCallPromotionAnalysis.cpp and of
// InstrProfSymtab::create for modules in llvm/lib/ProfileData/InstrProf.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// Finds functions by the hashes of their names in profiles.
class PGOFunctionHashes
{
	Dictionary<uint64, IRFunction> mFunctions = new .() ~ delete _;

	public this(Module module, AnalysisManager analyses, bool isInLTO)
	{
		for (let func in module.mFunctions)
		{
			if (func.Name.IsEmpty)
				continue;
			for (int i < 2)
			{
				let name = PGOOptions.GetName(analyses, func, isInLTO, .. scope .(), i == 1);
				mFunctions.TryAdd(InstrProfFormat.Hash(name), func);
				mFunctions.TryAdd(InstrProfFormat.Hash(InstrProfSymtab.GetCanonicalName(name)), func);
			}
		}
	}

	public IRFunction this[uint64 hash] => mFunctions.TryGetValue(hash, let func) ? func : null;
}

/// The counts of vtables by the hashes of their names, in the order of a hash table upstream
class VTableCounts
{
	const int cBuckets = 16;
	List<(uint64 mHash, uint64 mCount)> mItems = new .() ~ delete _;
	uint16 mUsed;
	uint8[cBuckets] mBuckets;

	public bool IsEmpty => mItems.IsEmpty;
	public int Count => mItems.Count;

	public void Set(uint64 hash, uint64 count)
	{
		for (var item in ref mItems)
		{
			if (item.mHash == hash)
			{
				item.mCount = count;
				return;
			}
		}
		var mixed = hash &* 0xBF58476D1CE4E5B9;
		mixed ^= mixed >> 31;
		// Upstream's table grows too, but by default there are no more than six of them.
		var bucket = (int)(mixed % cBuckets);
		for (int step = 1; (mItems.Count < cBuckets) && ((mUsed & (1 << bucket)) != 0); step++)
			bucket = (bucket + step) % cBuckets;
		mUsed |= (.)(1 << bucket);
		mBuckets[bucket] = (.)mItems.Count;
		mItems.Add((hash, count));
	}

	public void Subtract(uint64 hash, uint64 count)
	{
		for (var item in ref mItems)
		{
			if (item.mHash == hash)
				item.mCount = item.mCount &- count;
		}
	}

	public void GetInOrder(List<ValueProfile.Entry> result)
	{
		if (mItems.Count > cBuckets)
		{
			for (let item in mItems)
				result.Add(.(item.mHash, item.mCount));
			return;
		}
		for (int i < cBuckets)
		{
			if ((mUsed & (1 << i)) != 0)
				result.Add(.(mItems[mBuckets[i]].mHash, mItems[mBuckets[i]].mCount));
		}
	}

	public List<(uint64 mHash, uint64 mCount)>.Enumerator GetEnumerator() => mItems.GetEnumerator();
}

/// What llvm.type.test says about the vtables of an object that a virtual call belongs to
struct VirtualCall : this(uint64 mOffset, Instruction mTable, StringView mType);

/// Finds virtual calls and the vtables that they can use.
class VTableProfiles
{
	Module mModule;
	Dictionary<CallBase, VirtualCall> mCalls = new .() ~ delete _;
	Dictionary<uint64, GlobalVariable> mTables = new .() ~ delete _;

	public this(Module module, AnalysisManager analyses, bool isInLTO)
	{
		mModule = module;
		for (let global in module.mGlobals)
		{
			if (global.Name.IsEmpty || (global.GetMetadata((.)MDKind.Type) == null))
				continue;
			let name = PGOOptions.GetName(analyses, global, isInLTO, .. scope .());
			mTables.TryAdd(InstrProfFormat.Hash(name), global);
			mTables.TryAdd(InstrProfFormat.Hash(InstrProfSymtab.GetCanonicalName(name)), global);
		}
		let test = module.GetNamed("llvm.type.test");
		if (test == null)
			return;
		for (let use in test.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || (call.mOpcode != .Call))
				continue;
			if (let type = (call.GetOperand(1) as MetadataAsValue)?.mMetadata as MDString)
				AddCalls(call, type.mString, analyses.Get<DominatorTree>(call.Func));
		}
	}

	/// (findDevirtualizableCallsForTypeTest)
	void AddCalls(CallBase test, StringView type, DominatorTree tree)
	{
		for (let use in test.Uses)
		{
			if (((use.mUser as CallBase)?.IntrinsicID ?? .None) == .Assume)
			{
				AddLoads(test.GetOperand(0).StripPointerCasts(), 0, test, type, tree);
				return;
			}
		}
	}

	void AddLoads(Value pointer, int64 offset, CallBase test, StringView type, DominatorTree tree)
	{
		for (let use in pointer.Uses)
		{
			let user = use.mUser as Instruction;
			if (user == null)
				continue;
			switch (user.mOpcode)
			{
			case .BitCast: AddLoads(user, offset, test, type, tree);
			case .Load: AddCalls(user, offset, test, type, tree);
			case .GetElementPtr:
				let step = (GetElementPtrInst)user;
				if ((step.GetOperand(0) != pointer) || !step.HasAllConstantIndices)
					continue;
				var distance = APInt(64, 0);
				if (step.AccumulateConstantOffset(mModule.mDataLayout, ref distance))
					AddLoads(user, offset + distance.SExtValue, test, type, tree);
			case .Call:
				let call = (CallBase)user;
				if (call.IntrinsicID == .LoadRelative)
				{
					if (let distance = call.GetOperand(1) as ConstantInt)
						AddCalls(user, offset + distance.SExtValue, test, type, tree);
				}
			default:
			}
		}
	}

	void AddCalls(Value pointer, int64 offset, CallBase test, StringView type, DominatorTree tree)
	{
		for (let use in pointer.Uses)
		{
			let user = use.mUser as Instruction;
			// Uses behind a comparison of the pointer to the function need not be calls of this object's functions.
			if ((user == null) || (user.Func != test.Func) || !tree.Dominates(test, user))
				continue;
			if (user.mOpcode == .BitCast)
				AddCalls(user, offset, test, type, tree);
			else if ((user.mOpcode == .Call) || (user.mOpcode == .Invoke))
			{
				let call = (CallBase)user;
				if (!call.IsIndirectCall)
					continue;
				if (let table = PGOFunctionPlan.GetVTable(call))
					mCalls[call] = .((.)offset, table, type);
			}
		}
	}

	public bool TryGetCall(CallBase call, out VirtualCall result) => mCalls.TryGetValue(call, out result);
	public GlobalVariable GetTable(uint64 hash) => mTables.TryGetValue(hash, let table) ? table : null;

	/// Where pointers to the vtable of a type point to
	public static bool FindAddressPoint(GlobalVariable table, StringView type, out uint64 offset)
	{
		offset = 0;
		for (let attachment in table.mMetadata)
		{
			if ((attachment.mKind != (.)MDKind.Type) || ((attachment.mNode.mOperands[1] as MDString)?.mString != type))
				continue;
			offset = MDConst.Extract(attachment.mNode.mOperands[0]).ZExtValue;
			return true;
		}
		return false;
	}

	public bool HasType(uint64 hash, Span<StringView> types)
	{
		if (types.IsEmpty)
			return false;
		for (let type in types)
		{
			if (FindAddressPoint(GetTable(hash), type, ?))
				return true;
		}
		return false;
	}
}

/// pgo-icall-prom: calls the most frequent targets of indirect calls directly.
class PGOIndirectCallPromotionPass : ModulePass
{
	class Candidate
	{
		public IRFunction mTarget;
		public uint64 mCount;
		public int mIndex;
		/// Those of the vtables that have this function
		public VTableCounts mTables = new .() ~ delete _;
		public List<Constant> mAddressPoints = new .() ~ delete _;
	}

	bool mIsInLTO, mIsSampled;
	AnalysisManager mAnalyses;
	uint64 mPromotions, mSites;

	public this(bool isInLTO = false, bool isSampled = false)
	{
		mIsInLTO = isInLTO;
		mIsSampled = isSampled;
	}

	bool Is(StringView name, bool fallback = false) => PGOOptions.Is(mAnalyses, name, fallback);
	uint64 Number(StringView name, uint64 fallback) => PGOOptions.Number(mAnalyses, name, fallback);
	bool IsCutOff { get { let limit = Number("icp-cutoff", 0); return (limit != 0) && (mPromotions >= limit); } }

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		mPromotions = mSites = 0;
		if (Is("disable-icp"))
			return .All();
		VTableProfiles tables = null;
		if (Is("enable-vtable-profile-use"))
			tables = scope:: .(module, analyses, mIsInLTO || Is("icp-lto"));
		let functions = scope PGOFunctionHashes(module, analyses, mIsInLTO || Is("icp-lto"));
		let isSampled = mIsSampled || Is("icp-samplepgo");
		let summary = analyses.GetProfileSummary(module, true);
		let allowsWarm = !Is("icp-allow-hot-only", true);
		bool changed = false;
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration || func.HasOptNone)
				continue;
			let calls = scope List<CallBase>();
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (let call = inst as CallBase)
					{
						if (call.IsIndirectCall)
							calls.Add(call);
					}
				}
			}
			for (let call in calls)
				changed |= Promote(call, functions, tables, summary, allowsWarm, isSampled);
			if (IsCutOff)
				break;
		}
		return changed ? .None() : .All();
	}

	/// The first targets that are frequent enough
	int CountProfitable(List<ValueProfile.Entry> entries, uint64 total)
	{
		let limit = (int)Number("icp-max-prom", 3);
		let minimum = Number("icp-minimum-count-threshold", 0);
		let restPercent = Number("icp-remaining-percent-threshold", 30), totalPercent = Number("icp-total-percent-threshold", 5);
		var rest = total;
		int index = 0;
		for (; (index < limit) && (index < entries.Count); index++)
		{
			let count = entries[index].mCount;
			if ((count < minimum) || (count &* 100 < restPercent &* rest) || (count &* 100 < totalPercent &* total))
				break;
			rest &-= count;
		}
		return index;
	}

	bool Promote(CallBase call, PGOFunctionHashes functions, VTableProfiles tables, ProfileSummaryInfo summary, bool allowsWarm, bool isSampled)
	{
		let entries = scope List<ValueProfile.Entry>();
		uint64 total = 0;
		ValueProfile.Get(call, .IndirectCallTarget, (.)Number("icp-max-prom", 3), ref total, entries);
		let limit = CountProfitable(entries, total);
		if (limit == 0)
			return false;
		if (summary.HasProfileSummary && (summary.IsColdCount(total) || (!allowsWarm && !summary.IsHotCount(total))))
			return false;

		let skip = Number("icp-csskip", 0);
		if ((skip != 0) && (++mSites <= skip))
			return false;
		let candidates = scope List<Candidate>();
		defer { ClearAndDeleteItems!(candidates); }
		for (int i < limit)
		{
			if ((Is("icp-invoke-only") && (call.mOpcode == .Call)) || (Is("icp-call-only") && (call.mOpcode == .Invoke)) || IsCutOff)
				break;
			let target = functions[entries[i].mValue];
			if ((target == null) || (target.IsDeclaration && !Is("icp-allow-decls")) || CallPromotion.GetObstacle(call, target).HasValue)
			{
				if (Is("icp-allow-candidate-skip"))
					continue;
				break;
			}
			candidates.Add(new .() { mTarget = target, mCount = entries[i].mCount, mIndex = i });
		}
		if (candidates.IsEmpty)
			return false;
		let counts = scope VTableCounts();
		let table = (tables != null) ? FindTables(call, tables, candidates, counts) : null;
		let comparesTables = (tables != null) && IsComparisonOfTablesGood(candidates, tables);
		for (let candidate in candidates)
		{
			if (comparesTables)
			{
				for (let item in candidate.mTables)
					counts.Subtract(item.mHash, item.mCount);
				let block = call.mParent;
				CallPromotion.PromoteWithTables(call, table, candidate.mTarget, candidate.mAddressPoints,
					ValueProfile.CreateWeights(call.Context, candidate.mCount, total - candidate.mCount));
				Sink(block, call.mParent);
			}
			else
			{
				ValueProfile.PromoteIndirectCall(call, candidate.mTarget, candidate.mCount, total, isSampled);
				// How many of the calls each vtable stands for is not known, so they get shares.
				uint64 sum = 0;
				for (let item in candidate.mTables)
					sum += item.mCount;
				for (let item in candidate.mTables)
					counts.Subtract(item.mHash, (APInt(128, candidate.mCount) * APInt(128, item.mCount)).UDiv(APInt(128, sum)).ZExtValue);
			}
			total -= candidate.mCount;
			mPromotions++;
			entries[candidate.mIndex] = .(entries[candidate.mIndex].mValue, 0);
		}
		// What is left stays with the indirect call.
		call.SetMetadata((.)MDKind.Prof, null);
		SortCounts(entries);
		if (total != 0)
			ValueProfile.Set(call, entries, total, .IndirectCallTarget, limit);
		if ((table != null) && (table.GetMetadata((.)MDKind.Prof) != null))
		{
			table.SetMetadata((.)MDKind.Prof, null);
			entries.Clear();
			counts.GetInOrder(entries);
			SortCounts(entries);
			uint64 rest = 0;
			for (let entry in entries)
				rest += entry.mCount;
			ValueProfile.Set(table, entries, rest, .VTableTarget, entries.Count);
		}
		return true;
	}

	static void SortCounts(List<ValueProfile.Entry> entries)
	{
		Algorithms.StableSort(entries, scope (a, b) => a.mCount > b.mCount);
		while (!entries.IsEmpty && (entries.Back.mCount == 0))
			entries.PopBack();
	}

	/// Matches the profile of the vtable that the function is loaded from with the candidates. Returns what loads the vtable. (computeVTableInfos)
	Instruction FindTables(CallBase call, VTableProfiles tables, List<Candidate> candidates, VTableCounts counts)
	{
		if (!tables.TryGetCall(call, let info))
			return null;
		let entries = scope List<ValueProfile.Entry>();
		uint64 total = 0;
		ValueProfile.Get(info.mTable, .VTableTarget, (.)Number("icp-max-num-vtables", 6), ref total, entries);
		let context = call.Context;
		for (let entry in entries)
		{
			counts.Set(entry.mValue, entry.mCount);
			let table = tables.GetTable(entry.mValue);
			if (table == null)
				continue;
			if (!VTableProfiles.FindAddressPoint(table, info.mType, let point))
				continue;
			let callee = CallPromotion.GetFunctionInTable(table, point + info.mOffset);
			if (callee == null)
				continue;
			Candidate found = null;
			for (let candidate in candidates)
			{
				if (candidate.mTarget == callee)
					found = candidate;
			}
			if (found == null)
				continue;
			found.mTables.Set(entry.mValue, entry.mCount);
			found.mAddressPoints.Add(ConstantFold.GetGEP(context.Int8Type, scope Constant[](table, context.GetInt(context.Int32Type, point)), .InBounds | .NUSW));
		}
		return info.mTable;
	}

	/// The load of the function is not needed on the way where the vtable is known, but then the vtables have to explain the calls.
	bool IsComparisonOfTablesGood(List<Candidate> candidates, VTableProfiles tables)
	{
		let ignored = scope List<StringView>();
		if (PGOOptions.TryGet(mAnalyses, "icp-ignored-base-types", let list))
			ignored.AddRange(list.Split(','));
		float threshold = 0.995f;
		if (PGOOptions.TryGet(mAnalyses, "icp-vtable-percentage-threshold", let text))
			threshold = float.Parse(text).GetValueOrDefault();
		for (let candidate in candidates)
		{
			uint64 sum = 0;
			for (let item in candidate.mTables)
			{
				sum += item.mCount;
				if (tables.HasType(item.mHash, ignored))
					return false;
			}
			if ((float)sum < (float)candidate.mCount * threshold)
				return false;
			let limit = (@candidate.Index == candidates.Count - 1) ? (int)Number("icp-max-num-vtable-last-candidate", 1) : 1;
			if (candidate.mAddressPoints.Count > limit)
				return false;
		}
		return true;
	}

	/// Moves what only the indirect call needs, such as the load of the function, next to it.
	static void Sink(BasicBlock from, BasicBlock to)
	{
		for (let use in to.Uses)
		{
			let user = use.mUser as Instruction;
			if ((user != null) && (user.mOpcode != .PHI) && (user.mParent != from))
				return;
		}
		for (var inst = from.Terminator.mPrev; inst != null;)
		{
			let current = inst;
			inst = inst.mPrev;
			if (CanSink(current, to))
			{
				let point = to.FirstInsertionPoint;
				current.MoveBefore(point);
			}
		}
	}

	static bool CanSink(Instruction inst, BasicBlock to)
	{
		bool isUsed = false;
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			if ((user as CallBase)?.IntrinsicID == .Pseudoprobe)
				continue;
			let block = (user.mOpcode == .PHI) ? ((PHINode)user).GetIncomingBlock(use.OperandIndex / 2) : user.mParent;
			if (block != to)
				return false;
			isUsed = true;
		}
		if (!isUsed || (inst.mOpcode == .PHI) || inst.IsEHPad || inst.MayThrow || !inst.WillReturn || (inst.mOpcode == .Alloca))
			return false;
		if (let call = inst as CallBase)
		{
			if (call.IsInlineAsm || call.CannotMerge || call.IsConvergent)
				return false;
		}
		if (inst.MayWriteMemory)
			return false;
		if (inst.MayReadMemory)
		{
			for (var next = inst.mNext; next != null; next = next.mNext)
			{
				if (next.MayWriteMemory)
					return false;
			}
		}
		return true;
	}
}
