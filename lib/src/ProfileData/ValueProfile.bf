// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of annotateValueSite and getValueProfDataFromInst in llvm/lib/ProfileData/InstrProf.cpp, and of promoteIndirectCall in
// llvm/lib/Transforms/Instrumentation/IndirectCallPromotion.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.ProfileData;

/// !{!"VP", i32 kind, i64 total, i64 value, i64 count, ...}: the values that an instruction saw while profiling
static class ValueProfile
{
	public enum Kind : uint32 { IndirectCallTarget, MemOPSize, VTableTarget }

	public struct Entry : this(uint64 mValue, uint64 mCount);

	/// In place of a count: the value is the target of a call that was promoted already.
	public const uint64 cPromoted = uint64.MaxValue;

	static MDNode GetNode(Instruction inst, Kind kind)
	{
		let node = inst.GetMetadata((.)MDKind.Prof);
		if (!ProfData.IsValueProfile(node))
			return null;
		let number = MDConst.Extract(node.mOperands[1]);
		return ((number != null) && (number.ZExtValue == kind.Underlying)) ? node : null;
	}

	/// The total stays as it is without a profile.
	public static void Get(Instruction inst, Kind kind, int limit, ref uint64 total, List<Entry> entries, bool withPromoted = false)
	{
		let node = GetNode(inst, kind);
		if (node == null)
			return;
		total = MDConst.Extract(node.mOperands[2]).ZExtValue;
		for (int i = 3; (i + 1 < node.mOperands.Count) && (entries.Count < limit); i += 2)
		{
			let count = MDConst.Extract(node.mOperands[i + 1]).ZExtValue;
			if (withPromoted || (count != cPromoted))
				entries.Add(.(MDConst.Extract(node.mOperands[i]).ZExtValue, count));
		}
	}

	public static void Set(Instruction inst, Span<Entry> entries, uint64 total, Kind kind, int limit)
	{
		if (entries.IsEmpty)
			return;
		let context = inst.Context;
		let wide = context.GetInt(64);
		let operands = scope List<Metadata>() { context.GetMDString("VP"),
			context.GetValueMetadata(context.GetInt(context.GetInt(32), kind.Underlying)), context.GetValueMetadata(context.GetInt(wide, total)) };
		for (let entry in entries.Slice(0, Math.Min(entries.Length, limit)))
		{
			operands.Add(context.GetValueMetadata(context.GetInt(wide, entry.mValue)));
			operands.Add(context.GetValueMetadata(context.GetInt(wide, entry.mCount)));
		}
		inst.SetMetadata((.)MDKind.Prof, context.GetTuple(params operands));
	}

	public static MDNode CreateWeights(Context context, uint64 ifTrue, uint64 ifFalse)
	{
		let max = Math.Max(ifTrue, ifFalse);
		let scale = (max < uint32.MaxValue) ? 1 : max / uint32.MaxValue + 1;
		return ProfData.CreateBranchWeights(context, uint64[?](ifTrue / scale, ifFalse / scale));
	}

	/// Calls the function directly when the pointer is the same, which count out of total calls do. Returns the direct call.
	public static CallBase PromoteIndirectCall(CallBase call, IRFunction callee, uint64 count, uint64 total, bool attachesCount)
	{
		let direct = CallPromotion.PromoteWithVersion(call, callee, CreateWeights(call.Context, count, total &- count));
		if (attachesCount)
			ProfData.SetFitted(direct, uint64[?](count));
		return direct;
	}
}
