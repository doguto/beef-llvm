// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/ProfDataUtils.cpp and MDBuilder::createBranchWeights in llvm/lib/IR/MDBuilder.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Branch weights: !{!"branch_weights", [!"expected",] i32 1, i32 2, ...}. There are at least two.
static class ProfData
{
	static bool HasName(MDNode node, StringView name, int minOperands) =>
		(node != null) && (node.mOperands.Count >= minOperands) && ((node.mOperands[0] as MDString)?.mString == name);

	public static bool IsBranchWeights(MDNode node) => HasName(node, "branch_weights", 3);
	public static bool IsValueProfile(MDNode node) => HasName(node, "VP", 5);
	public static bool HasBranchWeights(Instruction inst) => GetBranchWeightNode(inst) != null;

	/// The weights come from __builtin_expect rather than from a profile.
	public static bool HasOrigin(MDNode node) => IsBranchWeights(node) && (node.mOperands[1] is MDString);

	public static MDNode GetBranchWeightNode(Instruction inst)
	{
		let node = inst.GetMetadata((.)MDKind.Prof);
		return IsBranchWeights(node) ? node : null;
	}

	/// The weights of a terminator, if there is one for each successor.
	public static MDNode GetValidBranchWeightNode(Instruction inst)
	{
		let node = GetBranchWeightNode(inst);
		return ((node != null) && (node.mOperands.Count - (HasOrigin(node) ? 2 : 1) == inst.NumSuccessors)) ? node : null;
	}

	public static bool Extract(MDNode node, List<uint64> weights)
	{
		if (!IsBranchWeights(node))
			return false;
		for (int i = HasOrigin(node) ? 2 : 1; i < node.mOperands.Count; i++)
			weights.Add(MDConst.Extract(node.mOperands[i]).ZExtValue);
		return true;
	}

	public static bool Extract(Instruction inst, List<uint64> weights) => Extract(inst.GetMetadata((.)MDKind.Prof), weights);

	/// The weights of a conditional branch or select.
	public static bool Extract(Instruction inst, out uint64 ifTrue, out uint64 ifFalse)
	{
		ifTrue = ifFalse = 0;
		let weights = scope List<uint64>();
		if (!Extract(inst, weights) || (weights.Count != 2))
			return false;
		ifTrue = weights[0];
		ifFalse = weights[1];
		return true;
	}

	/// How often the instruction ran.
	public static bool ExtractTotal(Instruction inst, out uint64 total)
	{
		total = 0;
		let node = inst.GetMetadata((.)MDKind.Prof);
		let name = (node == null) ? null : node.mOperands[0] as MDString;
		if (name == null)
			return false;
		if (name.mString == "branch_weights")
		{
			for (int i = HasOrigin(node) ? 2 : 1; i < node.mOperands.Count; i++)
				total += MDConst.Extract(node.mOperands[i]).ZExtValue;
			return true;
		}
		if ((name.mString == "VP") && (node.mOperands.Count > 3))
		{
			total = MDConst.Extract(node.mOperands[2]).ZExtValue;
			return true;
		}
		return false;
	}

	/// Shifts weights right until all of them fit 32 bits.
	public static void Fit(List<uint64> weights)
	{
		uint64 max = 0;
		for (let weight in weights)
			max = Math.Max(max, weight);
		int shift = 0;
		while ((max >> shift) > uint32.MaxValue)
			shift++;
		for (var weight in ref weights)
			weight >>= shift;
	}

	public static MDNode CreateBranchWeights(Context context, Span<uint64> weights, bool isExpected = false)
	{
		let operands = scope List<Metadata>();
		operands.Add(context.GetMDString("branch_weights"));
		if (isExpected)
			operands.Add(context.GetMDString("expected"));
		for (let weight in weights)
			operands.Add(context.GetValueMetadata(context.GetInt32((uint32)weight)));
		return context.GetTuple(params operands);
	}

	/// Weights that are all zero say nothing and are left out.
	public static void Set(Instruction inst, Span<uint64> weights, bool isExpected = false, bool elideAllZero = false)
	{
		bool allZero = elideAllZero;
		for (let weight in weights)
			allZero &= weight == 0;
		inst.SetMetadata((.)MDKind.Prof, allZero ? null : CreateBranchWeights(inst.Context, weights, isExpected));
	}

	public static void SetFitted(Instruction inst, Span<uint64> weights, bool isExpected = false, bool elideAllZero = false)
	{
		let fitted = scope List<uint64>()..AddRange(weights);
		Fit(fitted);
		Set(inst, fitted, isExpected, elideAllZero);
	}

	/// Records that nothing is known, in functions with a profile. The function is needed while inst is not in it.
	public static void SetUnknownIfProfiled(Instruction inst, StringView passName, IRFunction func = null)
	{
		let context = inst.Context;
		if ((func ?? inst.Func).HasPositiveEntryCount)
			inst.SetMetadata((.)MDKind.Prof, context.GetTuple(context.GetMDString("unknown"), context.GetMDString(passName)));
	}

	public static bool IsUnknown(MDNode node) => (node.mOperands.Count == 2) && ((node.mOperands[0] as MDString)?.mString == "unknown");
}

/// Keeps the branch weights of a switch in step with its cases. The first weight is that of the default.
class SwitchProfile
{
	Instruction mSwitch;
	List<uint64> mWeights ~ delete _;
	bool mChanged;

	public this(Instruction inst)
	{
		mSwitch = inst;
		let weights = new List<uint64>();
		if ((ProfData.GetBranchWeightNode(inst) != null) && ProfData.Extract(inst, weights) && (weights.Count == inst.NumSuccessors))
			mWeights = weights;
		else
			delete weights;
	}

	public ~this()
	{
		if (!mChanged)
			return;
		bool allZero = true;
		for (let weight in mWeights)
			allZero &= weight == 0;
		if (allZero || (mWeights.Count < 2))
			mSwitch.SetMetadata((.)MDKind.Prof, null);
		else
			ProfData.Set(mSwitch, mWeights, ProfData.HasOrigin(ProfData.GetBranchWeightNode(mSwitch)));
	}

	public bool HasWeights => mWeights != null;

	public uint64? GetWeight(int successor) => (mWeights != null) ? mWeights[successor] : null;

	public void SetWeight(int successor, uint64? weight)
	{
		if (weight == null)
			return;
		if ((mWeights == null) && (weight.Value != 0))
			MakeWeights();
		if ((mWeights != null) && (mWeights[successor] != weight.Value))
		{
			mWeights[successor] = weight.Value;
			mChanged = true;
		}
	}

	void MakeWeights()
	{
		mWeights = new .();
		for (int i < mSwitch.NumSuccessors)
			mWeights.Add(0);
	}

	/// The last case takes the place of the removed one.
	public void RemoveCase(int index)
	{
		if (mWeights != null)
		{
			mWeights[index + 1] = mWeights.Back;
			mWeights.PopBack();
			mChanged = true;
		}
		mSwitch.RemoveCase(index);
	}

	public void AddCase(ConstantInt value, BasicBlock block, uint64? weight)
	{
		mSwitch.AddCase(value, block);
		if (mWeights != null)
		{
			mWeights.Add(weight ?? 0);
			mChanged = true;
		}
		else if ((weight != null) && (weight.Value != 0))
		{
			MakeWeights();
			mWeights.Back = weight.Value;
			mChanged = true;
		}
	}

	/// The destination and weight of a case become those of the default.
	public void ReplaceDefault(int caseIndex)
	{
		if (mWeights != null)
		{
			mWeights[0] = mWeights[caseIndex + 1];
			mChanged = true;
		}
		mSwitch.SetOperand(1, mSwitch.GetCaseBlock(caseIndex));
	}
}

extension Context
{
	public Constant GetInt32(uint64 value) => GetInt(Int32Type, value);
}
