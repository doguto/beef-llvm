// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/AddDiscriminators.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// Gives instructions of one source line that are in different blocks different discriminators, so that samples of a profile tell the blocks apart.
/// Calls of one line also get different ones within a block.
class AddDiscriminatorsPass : FunctionPass
{
	static bool IsCallToFunction(Instruction inst) => (inst.mOpcode == .Invoke) || ((inst.mOpcode == .Call) && (inst.IntrinsicID == .None));

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (func.Subprogram == null)
			return .All();
		bool changed = false;
		if (Discriminators.sIsFlowSensitive)
			Discriminators.AddVariable(func.mModule);
		// By file and line
		let blocks = scope Dictionary<String, HashSet<BasicBlock>>();
		let counts = scope Dictionary<String, uint32>();
		defer { for (let entry in blocks) { delete entry.key; delete entry.value; } }
		String GetKey(Instruction inst)
		{
			let file = inst.DebugLoc.ScopeNode?.File?.GetString("filename") ?? "";
			let line = DebugInfo.GetNumber(inst.DebugLoc, "line");
			let text = scope $"{line} {file}";
			if (blocks.TryGet(text, let known, ?))
				return known;
			let key = new String(text);
			blocks[key] = new .();
			counts[key] = 0;
			return key;
		}

		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				// Other intrinsics depend on the level of debug info. These can become loads and stores.
				if ((inst.DebugLoc == null) || ((inst.mOpcode == .Call) && (inst.IntrinsicID != .None) && !InstCast.IsMemIntrinsic(inst)))
					continue;
				let key = GetKey(inst);
				let isNew = blocks[key].Add(block);
				if (blocks[key].Count == 1)
					continue;
				if (isNew)
					counts[key]++;
				inst.DebugLoc = Discriminators.CloneWithBase(inst.DebugLoc, counts[key]);
				changed = true;
			}
		}
		for (let block in func.Blocks)
		{
			let calls = scope HashSet<String>();
			for (let inst in block.Instructions)
			{
				if (!IsCallToFunction(inst) || (inst.DebugLoc == null))
					continue;
				let key = GetKey(inst);
				if (calls.Add(key))
					continue;
				counts[key]++;
				inst.DebugLoc = Discriminators.CloneWithBase(inst.DebugLoc, counts[key]);
				changed = true;
			}
		}
		return changed ? .None() : .All();
	}
}
