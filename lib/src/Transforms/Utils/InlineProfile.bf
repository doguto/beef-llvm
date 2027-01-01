// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/InlineFunction.cpp: profiles, with scaleProfData of llvm/lib/IR/ProfDataUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

static class InlineProfile
{
	/// Marks a value profile entry that must not be promoted any more; not a count.
	const uint64 cNoMorePromotion = uint64.MaxValue;

	static uint64 Scale(uint64 count, uint64 numerator, uint64 denominator) =>
		(APInt(128, count) * APInt(128, numerator)).UDiv(APInt(128, denominator)).LimitedValue();

	/// Multiplies the counts attached to a call, or to a load of a vtable, by a fraction.
	public static void Scale(Instruction inst, uint64 numerator, uint64 denominator)
	{
		let node = inst.GetMetadata((.)MDKind.Prof);
		let name = (node == null) ? null : node.mOperands[0] as MDString;
		if (name == null)
			return;
		let isWeights = name.mString == "branch_weights";
		if (!isWeights && (name.mString != "VP"))
			return;
		// Several weights are ratios and no counts.
		if (!ProfData.IsValueProfile(node) && (!(inst is CallBase) || ProfData.IsBranchWeights(node)))
			return;
		let context = inst.Context;
		Metadata Make(IRType type, uint64 value) => context.GetValueMetadata(context.GetInt(type, value));
		let operands = scope List<Metadata>();
		operands.Add(name);
		if (isWeights)
		{
			let index = (node.mOperands[1] is MDString) ? 2 : 1;
			let count = MDConst.Extract(node.mOperands[index]).ZExtValue;
			operands.Add(Make(context.Int32Type, Math.Min(Scale(count, numerator, denominator), uint32.MaxValue)));
		}
		else
		{
			for (int i = 1; i < node.mOperands.Count; i += 2)
			{
				operands.Add(node.mOperands[i]);
				let count = MDConst.Extract(node.mOperands[i + 1]).ZExtValue;
				if (count == cNoMorePromotion)
					operands.Add(node.mOperands[i + 1]);
				else
					operands.Add(Make(context.Int64Type, Scale(count, numerator, denominator)));
			}
		}
		inst.SetMetadata((.)MDKind.Prof, context.GetTuple(params operands));
	}

	static void ScaleCall(CallBase call, uint64 numerator, uint64 denominator)
	{
		if ((call.mOpcode == .CallBr) || (denominator == 0))
			return;
		Scale(call, numerator, denominator);
		if (call.CalledFunction != null)
			return;
		let load = call.Callee as Instruction;
		if ((load == null) || (load.mOpcode != .Load))
			return;
		let table = load.GetOperand(0).StripInBoundsConstantOffsets() as Instruction;
		if (table != null)
			Scale(table, numerator, denominator);
	}

	/// The imports are the functions to inline from other modules, or null to keep those that are there.
	public static void SetEntryCount(IRFunction func, uint64 count, HashSet<uint64> imports = null)
	{
		let context = func.mModule.mContext;
		let operands = scope List<Metadata>();
		let old = func.GetMetadata((.)MDKind.Prof);
		if ((old != null) && (imports == null))
			operands.AddRange(old.mOperands);
		else
			operands.Add(context.GetMDString("function_entry_count"));
		let value = context.GetValueMetadata(context.GetInt(context.Int64Type, count));
		if (operands.Count > 1)
			operands[1] = value;
		else
			operands.Add(value);
		if (imports != null)
		{
			let sorted = scope List<uint64>();
			sorted.AddRange(imports);
			sorted.Sort();
			for (let guid in sorted)
				operands.Add(context.GetValueMetadata(context.GetInt(context.Int64Type, guid)));
		}
		func.SetMetadata((.)MDKind.Prof, context.GetTuple(params operands));
	}

	/// Divides the counts of a function between it and the copies of its calls, if there are such.
	public static void UpdateCallee(IRFunction callee, int64 delta, ValueMap map = null)
	{
		let entry = callee.EntryCount;
		if (entry == null)
			return;
		let prior = entry.mValue.ZExtValue;
		let count = ((delta < 0) && ((uint64)-delta > prior)) ? 0 : prior &+ (uint64)delta;
		if (map != null)
		{
			for (let pair in map.mValues)
			{
				let copy = pair.value as CallBase;
				if ((copy != null) && (pair.key is CallBase) && (((CallBase)pair.key).mOpcode == copy.mOpcode))
					ScaleCall(copy, prior - count, prior);
			}
		}
		if (delta == 0)
			return;
		SetEntryCount(callee, count);
		for (let block in callee.Blocks)
		{
			// Blocks that were not copied never run at that call.
			if ((map != null) && (map.Find(block) == null))
				continue;
			for (let inst in block.Instructions)
			{
				if (let call = inst as CallBase)
					ScaleCall(call, count, prior);
			}
		}
	}

	/// How often a call ran.
	public static uint64? GetCallCount(ProfileSummaryInfo summary, CallBase call, BlockFrequencyInfo frequencies)
	{
		if (summary == null)
			return null;
		if (summary.HasSampleProfile)
			return ProfData.ExtractTotal(call, let total) ? total : (uint64?)null;
		return frequencies?.GetProfileCount(call.mParent);
	}

	/// The entry of the copy runs as often as the call did, its other blocks in proportion.
	public static void UpdateFrequencies(BasicBlock site, ValueMap map, IRFunction callee, BlockFrequencyInfo callerInfo, BlockFrequencyInfo calleeInfo)
	{
		let blocks = scope HashSet<BasicBlock>();
		for (let pair in map.mValues)
		{
			let from = pair.key as BasicBlock, to = pair.value as BasicBlock;
			if ((from == null) || (to == null))
				continue;
			var frequency = calleeInfo[from];
			// Blocks may have been merged.
			if (!blocks.Add(to) && (callerInfo[to].mValue > frequency.mValue))
				frequency = callerInfo[to];
			callerInfo[to] = frequency;
		}
		let entry = (BasicBlock)map.Find(callee.mFirst);
		let now = callerInfo[site];
		let old = callerInfo[entry].mValue;
		for (let block in blocks)
			callerInfo[block] = .(Scale(callerInfo[block].mValue, now.mValue, old));
		callerInfo[entry] = now;
	}
}
