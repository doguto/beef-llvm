// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SpeculativeExecution.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Scalar;

/// speculative-execution: moves cheap instructions out of blocks that a branch skips.
class SpeculativeExecutionPass : FunctionPass
{
	bool mOnlyIfDivergent;

	public this(bool onlyIfDivergent = false) { mOnlyIfDivergent = onlyIfDivergent; }

	static InstructionCost GetCost(Instruction inst, TargetTransformInfo target)
	{
		switch (inst.mOpcode)
		{
		case .GetElementPtr, .Add, .Mul, .And, .Or, .Select, .Shl, .Sub, .LShr, .AShr, .Xor, .ZExt, .SExt, .Call, .BitCast, .PtrToInt, .PtrToAddr,
			.IntToPtr, .AddrSpaceCast, .FPToUI, .FPToSI, .UIToFP, .SIToFP, .FPExt, .FPTrunc, .FAdd, .FSub, .FMul, .FDiv, .FRem, .FNeg, .ICmp, .FCmp, .Trunc,
			.Freeze, .ExtractElement, .InsertElement, .ShuffleVector, .ExtractValue, .InsertValue:
			return target.GetInstructionCost(inst, .SizeAndLatency);
		default: return .Invalid;
		}
	}

	static bool Hoist(BasicBlock from, BasicBlock to, TargetTransformInfo target, AnalysisManager analyses)
	{
		let maxCost = analyses.GetOption("spec-exec-max-speculation-cost", 7);
		let maxLeft = analyses.GetOption("spec-exec-max-not-hoisted", 5);
		let left = scope HashSet<Instruction>();
		InstructionCost total = 0;
		for (let inst in from.Instructions)
		{
			let cost = GetCost(inst, target);
			bool isHoisted = cost.IsValid && ValueTracking.IsSafeToSpeculativelyExecute(inst);
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i) as Instruction;
				isHoisted &= (operand == null) || !left.Contains(operand);
			}
			if (isHoisted)
			{
				total += cost;
				if (total > maxCost)
					return false;
			}
			else
			{
				left.Add(inst);
				if (left.Count > maxLeft)
					return false;
			}
		}
		for (let inst in from.Instructions)
		{
			if (left.Contains(inst))
				continue;
			inst.MoveBefore(to.Terminator);
			DebugInfo.DropLocation(inst);
		}
		return true;
	}

	static bool RunOnBlock(BasicBlock block, TargetTransformInfo target, AnalysisManager analyses)
	{
		let branch = block.Terminator;
		if (!branch.IsConditional)
			return false;
		let a = branch.GetSuccessor(0), b = branch.GetSuccessor(1);
		if ((block == a) || (block == b) || (a == b))
			return false;
		let isOnlyA = a.SinglePredecessor != null, isOnlyB = b.SinglePredecessor != null;
		if (isOnlyA && (a.SingleSuccessor == b))
			return Hoist(a, block, target, analyses);
		if (isOnlyB && (b.SingleSuccessor == a))
			return Hoist(b, block, target, analyses);
		let next = b.SingleSuccessor;
		if (isOnlyA && isOnlyB && (next != null) && (next != block) && (next == a.SingleSuccessor))
		{
			if (b.mFirst == b.mLast)
				return Hoist(a, block, target, analyses);
			if (a.mFirst == a.mLast)
				return Hoist(b, block, target, analyses);
		}
		return false;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let target = analyses.Get<TargetTransformInfo>(func);
		// Only GPUs have divergent branches.
		if (mOnlyIfDivergent || analyses.HasFlag("spec-exec-only-if-divergent-target"))
			return .All();
		bool changed = false;
		for (let block in func.Blocks)
			changed |= RunOnBlock(block, target, analyses);
		return changed ? .CFG() : .All();
	}
}
