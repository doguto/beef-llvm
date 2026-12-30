// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/{InstSimplifyPass,DCE}.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// instsimplify: replaces instructions by values that exist already.
class InstSimplifyPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		let tree = analyses.Get<DominatorTree>(func);
		let query = SimplifyQuery(func.DataLayout, library, tree, analyses.Get<AssumptionCache>(func));
		// The first round looks at everything, later ones at the users of what changed.
		var current = scope HashSet<Instruction>(), next = scope HashSet<Instruction>();
		let dead = scope List<Instruction>();
		bool changed = false;
		repeat
		{
			for (let block in func.Blocks)
			{
				// Instructions may use themselves in unreachable code.
				if (!tree.IsReachable(block))
					continue;
				for (let inst in block.Instructions)
				{
					if (!current.IsEmpty && !current.Contains(inst))
						continue;
					if (Local.IsTriviallyDead(inst))
					{
						dead.Add(inst);
						changed = true;
						continue;
					}
					if (!inst.HasUses)
						continue;
					let value = InstructionSimplify.Simplify(inst, query);
					if (value == null)
						continue;
					for (let user in inst.Users)
						next.Add((Instruction)user);
					inst.ReplaceAllUsesWith(value);
					changed = true;
					if (Local.IsTriviallyDead(inst))
						dead.Add(inst);
				}
				Local.RecursivelyDeleteTriviallyDeadInstructions(dead, library);
			}
			Swap!(current, next);
			next.Clear();
		}
		while (!current.IsEmpty);
		return changed ? .CFG() : .All();
	}
}

/// dce: deletes instructions without users or effect.
class DCEPass : FunctionPass
{
	static bool Delete(Instruction inst, SetVector<Instruction> worklist, TargetLibraryInfo library)
	{
		if (!Local.IsTriviallyDead(inst, library))
			return false;
		Local.SalvageDebugInfo(inst);
		let dead = scope List<Instruction>();
		Local.DropOperands(inst, library, dead);
		for (let source in dead)
			worklist.Add(source);
		inst.EraseFromParent();
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		let worklist = scope SetVector<Instruction>();
		bool changed = false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!worklist.Contains(inst))
					changed |= Delete(inst, worklist, library);
			}
		}
		while (!worklist.IsEmpty)
			changed |= Delete(worklist.PopBack(), worklist, library);
		return changed ? .CFG() : .All();
	}
}
