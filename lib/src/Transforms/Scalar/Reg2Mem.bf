// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/Reg2Mem.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Keeps every value that another block uses in memory. Afterwards there are no PHI nodes.
class RegToMemPass : FunctionPass
{
	static bool Escapes(Instruction inst)
	{
		if (!inst.mType.IsSized)
			return false;
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			if ((user.mParent != inst.mParent) || (user is PHINode))
				return true;
		}
		return false;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		CriticalEdges.SplitAll(func, .(analyses.Get<DominatorTree>(func), analyses.Get<LoopInfo>(func)));
		// The new allocas go between those that are there and this instruction.
		var first = func.mFirst.mFirst;
		while (first is AllocaInst)
			first = first.mNext;
		let context = func.Context;
		let point = new Instruction(.BitCast, context.Int32Type, context.GetInt(context.Int32Type, 0));
		let builder = scope FoldingBuilder(first);
		builder.SetInsertPoint(first, first == func.mFirst.mFirst);
		builder.mLocation = null;
		builder.Insert(point, "reg2mem alloca point");

		let values = scope List<Instruction>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!((inst is AllocaInst) && block.IsEntry) && Escapes(inst))
					values.Add(inst);
			}
		}
		for (int i = values.Count - 1; i >= 0; i--)
			DemoteRegToStack.Demote(values[i], false, point);

		let phis = scope List<PHINode>();
		for (let block in func.Blocks)
		{
			for (let phi in block.Phis)
				phis.Add(phi);
		}
		for (int i = phis.Count - 1; i >= 0; i--)
			DemoteRegToStack.Demote(phis[i], point);

		let preserved = PreservedAnalyses.None();
		preserved.Preserve<DominatorTree>();
		preserved.Preserve<LoopInfo>();
		return preserved;
	}
}
