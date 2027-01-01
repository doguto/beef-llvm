// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for relocated pointers in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// Only then the new address is cheaper than the relocation.
	static bool HasSmallOffsets(GetElementPtrInst inst)
	{
		for (int i = 1; i < inst.NumOperands; i++)
		{
			let index = inst.GetOperand(i) as ConstantInt;
			if ((index == null) || (index.ZExtValue > 20))
				return false;
		}
		return true;
	}

	static uint64 RelocateIndex(CallBase relocate, int operand) => ((ConstantInt)relocate.GetOperand(operand)).ZExtValue;

	/// Replaces relocations of pointers into the object of a relocated base in the same block.
	static bool SimplifyRelocatesOffBase(CallBase relocatedBase, List<CallBase> targets)
	{
		bool changed = false;
		// The base has to come before all others.
		for (var inst = relocatedBase.mParent.FirstInsertionPoint; inst != relocatedBase; inst = inst.mNext)
		{
			let relocate = AsGCRelocateInst(inst);
			if ((relocate != null) && (relocate.GetOperand(0) == relocatedBase.GetOperand(0)) && (RelocateIndex(relocate, 1) == RelocateIndex(relocatedBase, 1)))
			{
				relocatedBase.MoveBefore(relocate);
				changed = true;
				break;
			}
		}
		for (let relocate in targets)
		{
			// It is too expensive to find out whether a block dominates another.
			if (relocatedBase.mParent != relocate.mParent)
				continue;
			let basePtr = relocate.BasePtr;
			let derived = relocate.DerivedPtr as GetElementPtrInst;
			if ((derived == null) || (derived.GetOperand(0) != basePtr) || !HasSmallOffsets(derived))
				continue;
			let builder = scope FoldingBuilder(relocatedBase.mNext);
			let offsets = scope List<Value>();
			for (int i = 1; i < derived.NumOperands; i++)
				offsets.Add(derived.GetOperand(i));
			let replacement = builder.CreateGEP(derived.mSourceType, relocatedBase, offsets);
			if (let inst = replacement as Instruction)
				inst.DebugLoc = relocate.DebugLoc;
			replacement.TakeName(relocate);
			relocate.ReplaceAllUsesWith(replacement);
			relocate.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	/// A pointer with a small offset from another one that the garbage collector relocates as well does not need its own relocation:
	///
	///   %ptr = gep %base, 15
	///   %tok = statepoint(..., %base, %ptr)
	///   %base' = relocate(%tok, 4, 4)
	///   %ptr' = relocate(%tok, 4, 5)       becomes  %ptr' = gep %base', 15
	static bool SimplifyOffsetableRelocate(CallBase statepoint)
	{
		// The first relocation for each pair of indexes, in the order of the uses.
		let relocates = scope List<CallBase>();
		int count = 0;
		for (let use in statepoint.Uses)
		{
			let relocate = AsGCRelocateInst(use.mUser);
			if (relocate == null)
				continue;
			count++;
			bool isKnown = false;
			for (let other in relocates)
				isKnown |= (RelocateIndex(other, 1) == RelocateIndex(relocate, 1)) && (RelocateIndex(other, 2) == RelocateIndex(relocate, 2));
			if (!isKnown)
				relocates.Add(relocate);
		}
		if (count < 2)
			return false;

		let bases = scope List<CallBase>();
		let targets = scope List<List<CallBase>>();
		defer { ClearAndDeleteItems!(targets); }
		for (let relocate in relocates)
		{
			let baseIndex = RelocateIndex(relocate, 1);
			if (baseIndex == RelocateIndex(relocate, 2))
				continue;
			for (let other in relocates)
			{
				if ((RelocateIndex(other, 1) != baseIndex) || (RelocateIndex(other, 2) != baseIndex))
					continue;
				var index = bases.IndexOf(other);
				if (index < 0)
				{
					index = bases.Count;
					bases.Add(other);
					targets.Add(new .());
				}
				targets[index].Add(relocate);
				break;
			}
		}
		bool changed = false;
		for (int i < bases.Count)
			changed |= SimplifyRelocatesOffBase(bases[i], targets[i]);
		return changed;
	}

	static bool SimplifyRelocates(IRFunction func)
	{
		let statepoints = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IntrinsicID == .ExperimentalGcStatepoint)
					statepoints.Add((CallBase)inst);
			}
		}
		bool changed = false;
		for (let statepoint in statepoints)
			changed |= SimplifyOffsetableRelocate(statepoint);
		return changed;
	}
}
