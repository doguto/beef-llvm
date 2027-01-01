// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ProfileSummaryInfo.cpp, llvm/lib/IR/ProfileSummary.cpp and llvm/include/llvm/Transforms/Utils/SizeOpts.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// What a profile of the whole program says about execution counts, read from the flags of a module.
class ProfileSummary
{
	public enum Kind : uint8
	{
		case Instr, CSInstr, Sample;
	}

	/// The largest counts make up this part of the total, in millionths. The smallest one of them is mMinCount, and there are mNumCounts.
	public struct Entry : this(uint64 mCutoff, uint64 mMinCount, uint64 mNumCounts)
	{
	}

	public Kind mKind;
	public List<Entry> mDetailed = new .() ~ delete _;
	public bool mIsPartial;
	public double mPartialRatio;
	public uint64 mTotalCount, mMaxCount, mMaxInternalCount, mMaxFunctionCount;
	public uint32 mNumCounts, mNumFunctions;

	/// The second operand of a pair, if the first one is this name.
	static Metadata GetPair(Metadata pair, StringView key)
	{
		let node = pair as MDNode;
		return ((node != null) && (node.mOperands.Count == 2) && ((node.mOperands[0] as MDString)?.mString == key)) ? node.mOperands[1] : null;
	}

	static Value GetValue(Metadata pair, StringView key) => (GetPair(pair, key) as ValueAsMetadata)?.Value;

	/// Reads a summary. Returns null if it has another form.
	public static ProfileSummary FromMetadata(MDNode tuple)
	{
		if ((tuple == null) || (tuple.mOperands.Count < 8) || (tuple.mOperands.Count > 10))
			return null;
		let format = GetPair(tuple.mOperands[0], "ProfileFormat") as MDString;
		if (format == null)
			return null;
		Kind kind;
		switch (format.mString)
		{
		case "SampleProfile": kind = .Sample;
		case "InstrProf": kind = .Instr;
		case "CSInstrProf": kind = .CSInstr;
		default: return null;
		}
		int index = 1;
		uint64[6] totals = ?;
		for (let key in String[?]("TotalCount", "MaxCount", "MaxInternalCount", "MaxFunctionCount", "NumCounts", "NumFunctions"))
		{
			let value = GetValue(tuple.mOperands[index], key) as ConstantInt;
			if (value == null)
				return null;
			totals[index++ - 1] = value.ZExtValue;
		}
		let summary = scope ProfileSummary();
		summary.mKind = kind;
		if (let partial = GetValue(tuple.mOperands[index], "IsPartialProfile") as ConstantInt)
		{
			summary.mIsPartial = !partial.mValue.IsZero;
			index++;
		}
		if (index == tuple.mOperands.Count)
			return null;
		if (let ratio = GetValue(tuple.mOperands[index], "PartialProfileRatio") as ConstantFP)
		{
			summary.mPartialRatio = ratio.mValue.ToDouble();
			index++;
		}
		if (index == tuple.mOperands.Count)
			return null;
		let entries = GetPair(tuple.mOperands[index], "DetailedSummary") as MDNode;
		if (entries == null)
			return null;
		let result = new ProfileSummary();
		result.mKind = kind;
		result.mIsPartial = summary.mIsPartial;
		result.mPartialRatio = summary.mPartialRatio;
		result.mTotalCount = totals[0];
		result.mMaxCount = totals[1];
		result.mMaxInternalCount = totals[2];
		result.mMaxFunctionCount = totals[3];
		result.mNumCounts = (.)totals[4];
		result.mNumFunctions = (.)totals[5];
		for (let operand in entries.mOperands)
		{
			let entry = operand as MDNode;
			uint64[3] values = default;
			bool isValid = (entry != null) && (entry.mOperands.Count == 3);
			for (int i = 0; isValid && (i < 3); i++)
			{
				if (let value = (entry.mOperands[i] as ValueAsMetadata)?.Value as ConstantInt)
					values[i] = value.mValue.ZExtValue;
				else
					isValid = false;
			}
			if (!isValid)
			{
				delete result;
				return null;
			}
			result.mDetailed.Add(.(values[0], values[1], values[2]));
		}
		return result;
	}

	/// The form in which modules keep it.
	public MDNode ToMetadata(Context context, bool addPartial = true, bool addRatio = true)
	{
		let int32Type = context.GetInt(32), int64Type = context.GetInt(64);
		MDNode Pair(StringView key, Metadata value) => context.GetTuple(context.GetMDString(key), value);
		MDNode Number(StringView key, uint64 value) => Pair(key, context.GetValueMetadata(context.GetInt(int64Type, value)));
		let parts = scope List<Metadata>();
		let format = (mKind == .Instr) ? "InstrProf" : (mKind == .CSInstr) ? "CSInstrProf" : "SampleProfile";
		parts.Add(Pair("ProfileFormat", context.GetMDString(format)));
		parts.Add(Number("TotalCount", mTotalCount));
		parts.Add(Number("MaxCount", mMaxCount));
		parts.Add(Number("MaxInternalCount", mMaxInternalCount));
		parts.Add(Number("MaxFunctionCount", mMaxFunctionCount));
		parts.Add(Number("NumCounts", mNumCounts));
		parts.Add(Number("NumFunctions", mNumFunctions));
		if (addPartial)
			parts.Add(Number("IsPartialProfile", mIsPartial ? 1 : 0));
		if (addRatio)
			parts.Add(Pair("PartialProfileRatio", context.GetValueMetadata(context.GetFP(context.DoubleType, APFloat.FromDouble(mPartialRatio)))));
		let entries = scope List<Metadata>();
		for (let entry in mDetailed)
		{
			entries.Add(context.GetTuple(context.GetValueMetadata(context.GetInt(int32Type, entry.mCutoff)),
				context.GetValueMetadata(context.GetInt(int64Type, entry.mMinCount)), context.GetValueMetadata(context.GetInt(int32Type, entry.mNumCounts))));
		}
		parts.Add(Pair("DetailedSummary", context.GetTuple(params entries)));
		return context.GetTuple(params parts);
	}

	/// The first entry that covers this part of the total.
	public Entry GetEntry(uint64 percentile)
	{
		if (percentile == 0)
			return .(0, uint64.MaxValue, 0);
		for (let entry in mDetailed)
		{
			if (entry.mCutoff >= percentile)
				return entry;
		}
		Runtime.FatalError("Desired percentile exceeds the maximum cutoff");
	}

	public uint64 HotCountThreshold => ProfileSummaryInfo.sHotCount ?? GetEntry(ProfileSummaryInfo.sCutoffHot).mMinCount;
	public uint64 ColdCountThreshold => ProfileSummaryInfo.sColdCount ?? GetEntry(ProfileSummaryInfo.sCutoffCold).mMinCount;
}

/// Tells hot from cold counts by the summary of the profile, if the module has one.
class ProfileSummaryInfo
{
	// Options of the process, as in upstream
	public static uint64 sCutoffHot = 990000, sCutoffCold = 999999;
	/// Take the place of the counts derived from the cutoffs.
	public static uint64? sHotCount, sColdCount;
	public static uint64 sHugeWorkingSet = 15000, sLargeWorkingSet = 12500;
	/// Optimize for size wherever there is a profile, or never because of it.
	public static bool sForcesSize, sEnableSize = true;
	/// Only cold code, unless there is much code that runs often.
	public static bool sSizeNeedsLargeWorkingSet = true, sSizeOnlyColdCode;
	const double cPartialSampleScale = 0.008;
	/// The cutoffs to decide what is optimized for size.
	const uint64 cSizeCutoffInstr = 950000;
	const uint64 cSizeCutoffSample = 990000;

	ProfileSummary mSummary ~ delete _;
	uint64 mHotCount, mColdCount;
	bool mHasHugeWorkingSet, mHasLargeWorkingSet;

	public this(Module module)
	{
		for (let key in String[?]("CSProfileSummary", "ProfileSummary"))
		{
			mSummary = ProfileSummary.FromMetadata(module.GetModuleFlagMetadata(key) as MDNode);
			if (mSummary != null)
				break;
		}
		if (mSummary == null)
			return;
		let hot = mSummary.GetEntry(sCutoffHot);
		mHotCount = mSummary.HotCountThreshold;
		mColdCount = mSummary.ColdCountThreshold;
		// A count must not be both.
		if (mHotCount == mColdCount)
		{
			if (mColdCount > 0)
				mColdCount--;
			else
				mHotCount++;
		}
		var count = hot.mNumCounts;
		if (HasPartialSampleProfile)
			count = (uint64)((double)count * mSummary.mPartialRatio * cPartialSampleScale);
		mHasHugeWorkingSet = count > sHugeWorkingSet;
		mHasLargeWorkingSet = count > sLargeWorkingSet;
	}

	/// The smallest count that is hot, or null without a profile.
	public uint64? HotCountThreshold => (mSummary != null) ? mHotCount : (uint64?)null;
	public bool HasProfileSummary => mSummary != null;
	public bool HasSampleProfile => (mSummary != null) && (mSummary.mKind == .Sample);
	public bool HasInstrumentationProfile => (mSummary != null) && (mSummary.mKind == .Instr);
	public bool HasPartialSampleProfile => HasSampleProfile && mSummary.mIsPartial;
	public bool HasHugeWorkingSetSize => mHasHugeWorkingSet;
	public bool HasLargeWorkingSetSize => mHasLargeWorkingSet;

	public bool IsHotCount(uint64? count) => (mSummary != null) && count.HasValue && (count.Value >= mHotCount);
	public bool IsColdCount(uint64? count) => (mSummary != null) && count.HasValue && (count.Value <= mColdCount);
	public bool IsHotCount(uint64 percentile, uint64? count) => (mSummary != null) && count.HasValue && (count.Value >= mSummary.GetEntry(percentile).mMinCount);
	public bool IsColdCount(uint64 percentile, uint64? count) => (mSummary != null) && count.HasValue && (count.Value <= mSummary.GetEntry(percentile).mMinCount);

	public bool IsFunctionHotnessUnknown(IRFunction func) => func.EntryCount == null;

	/// Calls something with the counts of the blocks of a function until it returns false.
	public delegate void BlockCounts(delegate bool(uint64? count) visit);

	/// Whether the entry or any block is hot.
	bool IsFunctionHot(uint64? entryCount, BlockCounts blocks, delegate bool(uint64? count) isHot)
	{
		if (mSummary == null)
			return false;
		bool result = isHot(entryCount);
		if (!result)
			blocks(scope [&] (count) => !(result = isHot(count)));
		return result;
	}

	/// Whether all that has counts is cold.
	bool IsFunctionCold(uint64? entryCount, BlockCounts blocks, delegate bool(uint64? count) isCold)
	{
		if ((mSummary == null) || (entryCount.HasValue && !isCold(entryCount)))
			return false;
		bool result = true;
		blocks(scope [&] (count) => result = isCold(count));
		return result;
	}

	/// The number of samples in a call, if it has any. (extractProfTotalWeight)
	static uint64? GetTotalWeight(Instruction inst)
	{
		let prof = inst.GetMetadata((.)MDKind.Prof);
		if ((prof == null) || prof.mOperands.IsEmpty)
			return null;
		uint64? Number(int index) => (((prof.mOperands[index] as ValueAsMetadata)?.Value) as ConstantInt)?.ZExtValue;
		switch ((prof.mOperands[0] as MDString)?.mString)
		{
		case "branch_weights":
			uint64 sum = 0;
			for (int i = (prof.mOperands.Count > 1) && (prof.mOperands[1] is MDString) ? 2 : 1; i < prof.mOperands.Count; i++)
				sum += Number(i) ?? 0;
			return sum;
		case "VP": return (prof.mOperands.Count > 3) ? Number(2) : null;
		default: return null;
		}
	}

	/// The samples in all calls of a function together count like those in a block.
	void VisitCounts(IRFunction func, BlockFrequencyInfo frequencies, delegate bool(uint64? count) visit)
	{
		if (HasSampleProfile)
		{
			uint64 total = 0;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if ((inst.mOpcode == .Call) || (inst.mOpcode == .Invoke))
						total &+= GetTotalWeight(inst) ?? 0;
				}
			}
			if (!visit(total))
				return;
		}
		for (let block in func.Blocks)
		{
			if (!visit(frequencies.GetProfileCount(block)))
				return;
		}
	}

	public bool IsFunctionHotInCallGraph(IRFunction func, BlockFrequencyInfo frequencies) =>
		IsFunctionHot(func.EntryCount?.mValue.ZExtValue, scope (visit) => VisitCounts(func, frequencies, visit), scope (count) => IsHotCount(count));
	public bool IsFunctionColdInCallGraph(IRFunction func, BlockFrequencyInfo frequencies) =>
		IsFunctionCold(func.EntryCount?.mValue.ZExtValue, scope (visit) => VisitCounts(func, frequencies, visit), scope (count) => IsColdCount(count));

	bool SizeOptimizesOnlyColdCode => sSizeOnlyColdCode || (sSizeNeedsLargeWorkingSet && !mHasLargeWorkingSet);

	/// Whether the profile suggests to make a function small rather than fast.
	public bool ShouldOptimizeForSize(IRFunction func, BlockFrequencyInfo frequencies)
	{
		if (func.HasOptSize)
			return true;
		if ((mSummary == null) || (frequencies == null))
			return false;
		return ShouldOptimizeForSize(func.EntryCount?.mValue.ZExtValue, scope (visit) => VisitCounts(func, frequencies, visit));
	}

	/// The same for a function with these counts, if there is a summary.
	public bool ShouldOptimizeForSize(uint64? entryCount, BlockCounts blocks)
	{
		if (sForcesSize)
			return true;
		if (!sEnableSize)
			return false;
		if (SizeOptimizesOnlyColdCode)
			return IsFunctionCold(entryCount, blocks, scope (count) => IsColdCount(count));
		if (HasSampleProfile)
			return IsFunctionCold(entryCount, blocks, scope (count) => IsColdCount(cSizeCutoffSample, count));
		return !IsFunctionHot(entryCount, blocks, scope (count) => IsHotCount(cSizeCutoffInstr, count));
	}

	/// The same for a block with this count.
	public bool ShouldOptimizeForSize(uint64? count)
	{
		if (mSummary == null)
			return false;
		if (sForcesSize)
			return true;
		if (!sEnableSize)
			return false;
		if (SizeOptimizesOnlyColdCode)
			return IsColdCount(count);
		if (HasSampleProfile)
			return IsColdCount(cSizeCutoffSample, count);
		return !IsHotCount(cSizeCutoffInstr, count);
	}

	public bool ShouldOptimizeForSize(BasicBlock block, BlockFrequencyInfo frequencies) =>
		block.mFunc.HasOptSize || ((frequencies != null) && (mSummary != null) && ShouldOptimizeForSize(frequencies.GetProfileCount(block)));
}
