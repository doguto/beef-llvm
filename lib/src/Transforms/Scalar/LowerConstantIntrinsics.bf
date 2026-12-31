// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LowerConstantIntrinsics.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Lowers all remaining 'objectsize' and 'is.constant' intrinsic calls and provides constant propagation and basic CFG
/// cleanup on the result.
class LowerConstantIntrinsicsPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses) =>
		Run(func, analyses.Get<TargetLibraryInfo>(func)) ? PreservedAnalyses.None() : PreservedAnalyses.All();

	static bool ReplaceConditionalBranchesOnConstant(Instruction call, Value newValue)
	{
		bool hasDeadBlocks = false;
		let unsimplifiedUsers = scope SetVector<Instruction>();
		InstructionSimplify.ReplaceAndRecursivelySimplify(call, newValue, null, null, null, unsimplifiedUsers);
		// The users can contain PHI nodes that may be removed when replacing the branch instructions. Only branches
		// matter here, which nothing but this loop removes, so they are picked first.
		let branches = scope List<Instruction>();
		for (let user in unsimplifiedUsers)
		{
			if ((user.mOpcode == .Br) && (user.NumSuccessors == 2))
				branches.Add(user);
		}
		for (let branch in branches)
		{
			let condition = branch.GetOperand(0) as ConstantInt;
			if (condition == null)
				continue;
			let target = branch.GetSuccessor(condition.mValue.IsZero ? 1 : 0), other = branch.GetSuccessor(condition.mValue.IsZero ? 0 : 1);
			if (target == other)
				continue;
			let source = branch.mParent;
			other.RemovePredecessor(source, true);
			let jump = new Instruction(.Br, source.Context.VoidType, target);
			source.Insert(jump);
			jump.DebugLoc = branch.DebugLoc;
			branch.EraseFromParent();
			if (!other.HasPredecessors)
				hasDeadBlocks = true;
		}
		return hasDeadBlocks;
	}

	public static bool Run(IRFunction func, TargetLibraryInfo library)
	{
		bool hasDeadBlocks = false;
		let worklist = scope List<WeakValue>();
		defer { ClearAndDeleteItems!(worklist); }
		for (let block in GraphUtils.GetReversePostOrder(func.mFirst, .. scope .()))
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && ((call.IntrinsicID == .IsConstant) || (call.IntrinsicID == .Objectsize)))
					worklist.Add(new .(call));
			}
		}
		for (let item in worklist)
		{
			// Items on the worklist can be mutated by earlier recursive replaces.
			// This can remove the intrinsic as dead (VH == null), but also replace
			// the intrinsic in place.
			let call = item.Value as CallBase;
			if (call == null)
				continue;
			Value newValue;
			switch (call.IntrinsicID)
			{
			case .IsConstant:
				let constant = call.GetOperand(0) as Constant;
				newValue = func.Context.GetBool((constant != null) && constant.IsManifestConstant);
			case .Objectsize:
				newValue = MemoryBuiltins.LowerObjectSizeCall(call, func.DataLayout, library, null, true);
			default:
				continue;
			}
			hasDeadBlocks |= ReplaceConditionalBranchesOnConstant(call, newValue);
		}
		if (hasDeadBlocks)
			Local.RemoveUnreachableBlocks(func);
		return !worklist.IsEmpty;
	}
}
