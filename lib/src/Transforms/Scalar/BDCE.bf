// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/BDCE.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// bdce: deletes instructions of which no bit matters, and operands that make no difference to the bits that do.
class BDCEPass : FunctionPass
{
	/// If an instruction is trivialized (dead), then the chain of users of that
	/// instruction may need to be cleared of assumptions that can no longer be
	/// guaranteed correct.
	static void ClearAssumptionsOfUsers(Instruction inst, DemandedBits db)
	{
		// If all bits of a user are demanded, then we know that nothing below that
		// in the def-use chain needs to be changed.
		if (db.GetDemandedBits(inst).IsAllOnes)
			return;

		// Initialize the worklist with eligible direct users.
		let visited = scope HashSet<Instruction>();
		let workList = scope List<Instruction>();
		for (let ju in inst.Users)
		{
			let j = (Instruction)ju;
			if (j.mType.IsIntOrIntVector)
			{
				visited.Add(j);
				workList.Add(j);
			}
			// Note that we need to check for non-int types above before asking for
			// demanded bits. Normally, the only way to reach an instruction with an
			// non-int type is via an instruction that has side effects (or otherwise
			// will demand its input bits). However, if we have a readnone function
			// that returns an unsized type (e.g., void), we must avoid asking for the
			// demanded bits of the function call's return value. A void-returning
			// readnone function is always dead (and so we can stop walking the use/def
			// chain here), but the check is necessary to avoid asserting.
		}

		// DFS through subsequent users while tracking visits to avoid cycles.
		while (!workList.IsEmpty)
		{
			var j = workList.PopBack();

			// NSW, NUW, and exact are based on operands that might have changed.
			j.DropPoisonGeneratingAnnotations();

			// We do not have to worry about llvm.assume, because it demands its
			// operand, so trivializing can't change it.
			// If all bits of a user are demanded, then we know that nothing below
			// that in the def-use chain needs to be changed.
			if (db.GetDemandedBits(j).IsAllOnes)
				continue;

			for (let ku in j.Users)
			{
				let k = (Instruction)ku;
				if (visited.Add(k) && k.mType.IsIntOrIntVector)
					workList.Add(k);
			}
		}
	}

	/// The value that can replace inst, given the bits that matter.
	static Value Simplify(Instruction inst, DemandedBits bits)
	{
		if (inst.mOpcode == .SExt)
		{
			// No bit of the extension is needed.
			let numExtended = inst.mType.ScalarSizeInBits - inst.GetOperand(0).mType.ScalarSizeInBits;
			if (bits.GetDemandedBits(inst).CountLeadingZeros() < numExtended)
				return null;
			ClearAssumptionsOfUsers(inst, bits);
			return scope FoldingBuilder(inst).Cast(.ZExt, inst.GetOperand(0), inst.mType, inst.Name);
		}
		if ((inst.mOpcode != .And) && (inst.mOpcode != .Or) && (inst.mOpcode != .Xor))
			return null;
		let demanded = bits.GetDemandedBits(inst);
		APInt mask = default;
		if (demanded.IsAllOnes || !Match(inst.GetOperand(1), m_APInt(ref mask)))
			return null;
		if ((inst.mOpcode == .And) ? !demanded.IsSubsetOf(mask) : demanded.Intersects(mask))
			return null;
		ClearAssumptionsOfUsers(inst, bits);
		return inst.GetOperand(0);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let bits = analyses.Get<DemandedBits>(func);
		let dead = scope List<Instruction>();
		bool changed = false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayHaveSideEffects && !inst.HasUses)
					continue;
				if (bits.IsInstructionDead(inst) || (inst.mType.IsIntOrIntVector && bits.GetDemandedBits(inst).IsZero && Local.WouldBeTriviallyDead(inst)))
				{
					dead.Add(inst);
					continue;
				}
				if (let value = Simplify(inst, bits))
				{
					inst.ReplaceAllUsesWith(value);
					dead.Add(inst);
					continue;
				}
				for (let use in inst.OperandUses)
				{
					let value = use.mValue;
					if (!value.mType.IsIntOrIntVector || (!(value is Instruction) && !(value is Argument)) || !bits.IsUseDead(use))
						continue;
					ClearAssumptionsOfUsers(inst, bits);
					use.Set(ConstantInt.Get(value.mType, 0));
					changed = true;
				}
			}
		}
		if (dead.IsEmpty && !changed)
			return .All();
		for (int i = dead.Count - 1; i >= 0; i--)
		{
			Local.SalvageDebugInfo(dead[i]);
			dead[i].DropAllReferences();
		}
		for (let inst in dead)
			inst.EraseFromParent();
		return .CFG();
	}
}
