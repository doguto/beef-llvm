// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/PGOMemOPSizeOpt.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// pgo-memop-opt: makes versions of calls of memcpy and the like for their most frequent sizes.
class PGOMemOPSizeOptPass : FunctionPass
{
	AnalysisManager mAnalyses;
	bool mScales;
	uint64 mMinCount;

	uint64 Number(StringView name, uint64 fallback) => PGOOptions.Number(mAnalyses, name, fallback);

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		if (PGOOptions.Is(analyses, "disable-memop-opt") || func.HasOptSize)
			return .All();
		mScales = PGOOptions.Is(analyses, "pgo-memop-scale-count", true);
		mMinCount = Number("pgo-memop-count-threshold", 1000);
		let comparesToo = PGOOptions.Is(analyses, "pgo-memop-optimize-memcmp-bcmp", true);
		let library = analyses.Get<TargetLibraryInfo>(func);
		let calls = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				if (InstCast.IsMemIntrinsic(inst))
				{
					if (call.IntrinsicID == .Memmove)
						continue;
				}
				else
				{
					if (!comparesToo || (call.mOpcode != .Call))
						continue;
					if (!library.GetLibFunc(call, let known))
						continue;
					if ((known != .Memcmp) && (known != .Bcmp))
						continue;
				}
				if (!(call.GetOperand(2) is ConstantInt))
					calls.Add(call);
			}
		}
		if (calls.IsEmpty)
			return .All();
		let frequencies = analyses.Get<BlockFrequencyInfo>(func);
		let tree = analyses.GetCached<DominatorTree>(func);
		bool changed = false;
		for (let call in calls)
			changed |= Optimize(call, frequencies, tree);
		if (!changed)
			return .All();
		return PreservedAnalyses.None().Preserve<DominatorTree>();
	}

	bool Optimize(CallBase call, BlockFrequencyInfo frequencies, DominatorTree tree)
	{
		const int cBuckets = 22;
		let func = call.Func;
		uint64 oldTotal = 0;
		let entries = scope List<ValueProfile.Entry>();
		ValueProfile.Get(call, .MemOPSize, cBuckets, ref oldTotal, entries);
		if (entries.IsEmpty)
			return false;
		var total = oldTotal;
		if (mScales)
		{
			let count = frequencies.GetProfileCount(call.mParent);
			if (!count.HasValue)
				return false;
			total = count.Value;
		}
		if ((total < mMinCount) || (oldTotal == 0))
			return false;

		let percent = Number("pgo-memop-percent-threshold", 40), maxSize = Number("memop-value-prof-max-opt-size", 128);
		let maxVersions = (int)Number("pgo-memop-max-version", 3);
		var rest = total, oldRest = oldTotal;
		let sizes = scope List<uint64>();
		let counts = scope List<uint64>() { 0 };
		let others = scope List<ValueProfile.Entry>();
		for (int i < entries.Count)
		{
			let entry = entries[i];
			var count = entry.mCount;
			if (mScales)
				count = (((count != 0) && (total > uint64.MaxValue / count)) ? uint64.MaxValue : count * total) / oldTotal;
			if (!InstrProfFormat.IsSingleValueRange(entry.mValue) || ((int64)entry.mValue > (int64)maxSize))
			{
				others.Add(entry);
				continue;
			}
			if ((count < mMinCount) || (count < rest &* percent / 100))
			{
				others.AddRange(entries.GetRange(i));
				break;
			}
			if (sizes.Contains(entry.mValue))
			{
				Console.Error.WriteLine($"warning: Invalid Profile Data in Function {func.Name}: Two identical values in MemOp value counts.");
				return false;
			}
			sizes.Add(entry.mValue);
			counts.Add(count);
			rest &-= count;
			oldRest &-= entry.mCount;
			if (sizes.Count == maxVersions)
			{
				others.AddRange(entries.GetRange(i + 1));
				break;
			}
		}
		if (sizes.IsEmpty)
			return false;
		counts[0] = rest;
		uint64 max = 0;
		for (let count in counts)
			max = Math.Max(max, count);

		let block = call.mParent;
		let frequency = frequencies[block];
		let otherwise = BasicBlockUtils.SplitBlock(block, call, tree);
		let merge = BasicBlockUtils.SplitBlock(otherwise, call.mNext, tree);
		merge.SetName("MemOP.Merge");
		frequencies[merge] = frequency;
		otherwise.SetName("MemOP.Default");
		let context = func.mModule.mContext;
		let location = block.Terminator.DebugLoc;
		block.Terminator.EraseFromParent();
		let choice = new Instruction(.Switch, context.VoidType, call.GetOperand(2), otherwise);
		choice.ReserveCases(sizes.Count);
		block.Insert(choice);
		PHINode phi = null;
		if (!call.mType.IsVoid)
		{
			phi = PHINode.Create(call.mType);
			merge.Insert(phi, merge.FirstNonPhi, true);
			phi.SetName("MemOP.RVMerge");
			call.ReplaceAllUsesWith(phi);
			phi.AddIncoming(call, otherwise);
		}
		call.SetMetadata((.)MDKind.Prof, null);
		if ((oldRest > 0) || (sizes.Count != entries.Count))
			ValueProfile.Set(call, others, oldRest, .MemOPSize, entries.Count);
		for (let size in sizes)
		{
			let version = new BasicBlock(context);
			func.Insert(version, otherwise);
			version.SetName(scope $"MemOP.Case.{size}");
			let copy = (CallBase)call.Clone();
			let constant = context.GetInt(call.GetOperand(2).mType, size);
			copy.SetOperand(2, constant);
			version.Insert(copy);
			version.Insert(new Instruction(.Br, context.VoidType, merge));
			choice.AddCase((.)constant, version);
			phi?.AddIncoming(copy, version);
			tree?.InsertEdge(block, version);
			tree?.InsertEdge(version, merge);
		}
		if (max != 0)
			PGOOptions.SetWeights(mAnalyses, choice, counts, max);
		return true;
	}
}
