// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LowerExpectIntrinsic.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// lower-expect: turns llvm.expect into branch weights.
class LowerExpectPass : FunctionPass
{
	AnalysisManager mAnalyses;
	int mLikely, mUnlikely;

	static CallBase AsExpect(Value value)
	{
		let id = value.IntrinsicID;
		return ((id == .Expect) || (id == .ExpectWithProbability)) ? (CallBase)value : null;
	}

	(uint64 mLikely, uint64 mUnlikely) GetWeights(CallBase call, int numBranches)
	{
		if (call.IntrinsicID == .Expect)
			return ((.)mLikely, (.)mUnlikely);
		let chance = ((ConstantFP)call.GetOperand(2)).mValue.ToDouble();
		let rest = (1.0 - chance) / (numBranches - 1);
		return ((uint64)Math.Ceiling(chance * (double)(int32.MaxValue - 1) + 1.0), (uint64)Math.Ceiling(rest * (double)(int32.MaxValue - 1) + 1.0));
	}

	void HandleSwitch(Instruction inst)
	{
		let call = AsExpect(inst.GetOperand(0));
		let expected = (call != null) ? call.GetOperand(1) as ConstantInt : null;
		if (expected == null)
			return;
		let (likely, unlikely) = GetWeights(call, inst.NumCases + 1);
		let weights = scope List<uint64>();
		for (int i < inst.NumCases + 1)
			weights.Add(unlikely);
		weights[inst.FindCaseValue(expected) + 1] = likely;
		MisExpect.CheckExpectation(mAnalyses, inst, weights);
		inst.SetOperand(0, call.GetOperand(0));
		ProfData.Set(inst, weights, true);
	}

	/// A branch that decides whether control comes through this edge of the phi node.
	static Instruction GetDominatingBranch(PHINode phi, int index)
	{
		var block = phi.GetIncomingBlock(index);
		if (block.Terminator.IsConditional)
			return block.Terminator;
		block = block.SinglePredecessor;
		return ((block != null) && block.Terminator.IsConditional) ? block.Terminator : null;
	}

	/// If constants flow into the expected value, the branches in front of it are known to be likely or not.
	void HandlePhi(CallBase call)
	{
		let expected = call.GetOperand(1) as ConstantInt;
		if (expected == null)
			return;
		bool isLikely = true;
		if (call.IntrinsicID == .ExpectWithProbability)
			isLikely = ((ConstantFP)call.GetOperand(2)).mValue.ToDouble() > 0.5;
		var value = call.GetOperand(0);
		let operations = scope List<Instruction>();
		while (!(value is PHINode))
		{
			let inst = value as Instruction;
			if (inst == null)
				return;
			switch (inst.mOpcode)
			{
			case .ZExt, .SExt:
			case .Xor:
				if (!(inst.GetOperand(1) is ConstantInt))
					return;
			default: return;
			}
			operations.Add(inst);
			value = inst.GetOperand(0);
		}
		let phi = (PHINode)value;
		for (int i < phi.NumIncoming)
		{
			let constant = phi.GetIncomingValue(i) as ConstantInt;
			if (constant == null)
				continue;
			var result = constant.mValue;
			for (int j = operations.Count - 1; j >= 0; j--)
			{
				let inst = operations[j];
				switch (inst.mOpcode)
				{
				case .Xor: result = result ^ ((ConstantInt)inst.GetOperand(1)).mValue;
				case .ZExt: result = result.ZExt(inst.mType.PrimitiveSizeInBits);
				default: result = result.SExt(inst.mType.PrimitiveSizeInBits);
				}
			}
			if (isLikely == (expected.mValue == result))
				continue;
			let branch = GetDominatingBranch(phi, i);
			if (branch == null)
				continue;
			var (likely, unlikely) = GetWeights(call, 2);
			if (!isLikely)
				Swap!(likely, unlikely);
			let source = phi.GetIncomingBlock(i);
			bool IsReachedBy(BasicBlock successor) => (source == successor) || ((source == branch.mParent) && (successor == phi.mParent));
			if (IsReachedBy(branch.GetSuccessor(1)))
				SetWeights(branch, likely, unlikely);
			else if (IsReachedBy(branch.GetSuccessor(0)))
				SetWeights(branch, unlikely, likely);
		}
	}

	static void SetWeights(Instruction inst, uint64 first, uint64 second) =>
		inst.SetMetadata((.)MDKind.Prof, ProfData.CreateBranchWeights(inst.Context, scope uint64[](first, second), true));

	/// A branch or select.
	void HandleCondition(Instruction inst)
	{
		let compare = inst.GetOperand(0) as CmpInst;
		CallBase call;
		uint64 other = 0;
		bool isEqual = false;
		if ((compare == null) || (compare.mOpcode != .ICmp))
			call = AsExpect(inst.GetOperand(0));
		else
		{
			let constant = compare.GetOperand(1) as ConstantInt;
			if (!compare.mPredicate.IsEquality || (constant == null) || (constant.mType.PrimitiveSizeInBits > 64))
				return;
			call = AsExpect(compare.GetOperand(0));
			other = constant.mValue.ZExtValue;
			isEqual = compare.mPredicate == .IEQ;
		}
		let expected = (call != null) ? call.GetOperand(1) as ConstantInt : null;
		if (expected == null)
			return;
		let (likely, unlikely) = GetWeights(call, 2);
		let isTrue = (expected.mValue.ZExtValue == other) == isEqual;
		if ((compare != null) && (compare.mOpcode == .ICmp))
			compare.SetOperand(0, call.GetOperand(0));
		else
			inst.SetOperand(0, call.GetOperand(0));
		MisExpect.CheckExpectation(mAnalyses, inst, uint64[?](isTrue ? likely : unlikely, isTrue ? unlikely : likely));
		SetWeights(inst, isTrue ? likely : unlikely, isTrue ? unlikely : likely);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		mLikely = analyses.GetOption("likely-branch-weight", 2000);
		mUnlikely = analyses.GetOption("unlikely-branch-weight", 1);
		bool changed = false;
		for (let block in func.Blocks)
		{
			if (block.Terminator.IsConditional)
				HandleCondition(block.Terminator);
			else if (block.Terminator.mOpcode == .Switch)
				HandleSwitch(block.Terminator);
			for (Instruction inst = block.mLast; inst != null;)
			{
				let current = inst;
				inst = inst.mPrev;
				if (current.mOpcode == .Select)
					HandleCondition(current);
				else if (let call = AsExpect(current))
				{
					HandlePhi(call);
					call.ReplaceAllUsesWith(call.GetOperand(0));
					call.EraseFromParent();
					changed = true;
				}
			}
		}
		return changed ? .None() : .All();
	}
}
