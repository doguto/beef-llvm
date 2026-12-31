// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopInstSimplify.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// loop-instsimplify: replaces instructions of a loop by simpler values that exist already.
class LoopInstSimplifyPass : LoopPass
{
	public override bool Run(Loop loop, LoopPassContext context)
	{
		let library = context.mAnalyses.Get<TargetLibraryInfo>(context.mFunc);
		let assumptions = context.mAnalyses.Get<AssumptionCache>(context.mFunc);
		let layout = context.mFunc.DataLayout;
		let memory = context.mMemory;
		let updater = (memory != null) ? scope MemorySSAUpdater(memory) : null;
		let order = scope LoopBlocksDFS(loop, context.mLoops);
		var current = scope HashSet<Instruction>(), next = scope HashSet<Instruction>();
		let seenPhis = scope HashSet<PHINode>();
		let dead = scope List<Instruction>();
		bool changed = false;
		while (true)
		{
			for (int index < order.Count)
			{
				for (let inst in order.GetRPO(index).Instructions)
				{
					if (let phi = inst as PHINode)
						seenPhis.Add(phi);
					if (!inst.HasUses)
					{
						if (Local.IsTriviallyDead(inst, library))
							dead.Add(inst);
						continue;
					}
					// All are looked at once, and then only those whose operands changed.
					let isFirst = current.IsEmpty;
					if (!isFirst && !current.Contains(inst))
						continue;
					let value = InstructionSimplify.Simplify(inst, SimplifyQuery(layout, library, context.mTree, assumptions, inst));
					if ((value == null) || !context.mLoops.ReplacementPreservesLCSSA(inst, value))
						continue;
					while (inst.HasUses)
					{
						let use = inst.mUseList;
						let user = (Instruction)use.mUser;
						use.Set(value);
						// In unreachable code an instruction can be its own operand.
						if ((value == inst) || !context.mTree.IsReachable(user.mParent))
						{
							if (value == inst)
								break;
							continue;
						}
						if ((let phi = user as PHINode) && seenPhis.Contains(phi))
						{
							next.Add(phi);
							continue;
						}
						if (!isFirst && loop.Contains(user.mParent))
							current.Add(user);
					}
					if ((memory != null) && (let simple = value as Instruction))
					{
						let old = memory.GetAccess(inst), replacement = memory.GetAccess(simple);
						if ((old != null) && (replacement != null))
							old.ReplaceAllUsesWith(replacement);
					}
					if (Local.IsTriviallyDead(inst, library))
						dead.Add(inst);
					changed = true;
				}
			}
			if (!dead.IsEmpty)
			{
				changed = true;
				Local.RecursivelyDeleteTriviallyDeadInstructions(dead, library, scope (inst) =>
					{
						updater?.Remove(inst);
						next.Remove(inst);
					});
			}
			if (next.IsEmpty)
				return changed;
			Swap!(next, current);
			next.Clear();
			seenPhis.Clear();
			dead.Clear();
		}
	}
}
