// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/MergedLoadStoreMotion.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// mldst-motion: merges stores to the same address on both sides of a diamond into one behind it.
class MergedLoadStoreMotionPass : FunctionPass
{
	const int cCompileTimeLimit = 250;

	bool mSplitFooter;

	public this(bool splitFooter = false) { mSplitFooter = splitFooter; }

	static bool IsDiamondHead(BasicBlock block)
	{
		let branch = block.Terminator;
		if ((branch == null) || !branch.IsConditional)
			return false;
		let a = branch.GetSuccessor(0), b = branch.GetSuccessor(1);
		if ((a.SinglePredecessor == null) || (b.SinglePredecessor == null))
			return false;
		let tail = a.SingleSuccessor;
		return (tail != null) && (tail == b.SingleSuccessor);
	}

	/// Whether anything behind the store in its block could see or change the value, or leave the block.
	static bool HasBarrierAfter(MemoryInst store, AAResults aliases)
	{
		let location = MemoryLocation.Get(store);
		let last = store.mParent.mLast;
		for (Instruction inst = store.mNext; inst != last; inst = inst.mNext)
		{
			if (inst.MayThrow)
				return true;
		}
		for (Instruction inst = store.mNext; inst != null; inst = inst.mNext)
		{
			if (aliases.GetModRefInfo(inst, location) != .NoModRef)
				return true;
		}
		return false;
	}

	static MemoryInst FindMatch(BasicBlock block, MemoryInst store, AAResults aliases)
	{
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if (inst.mOpcode != .Store)
				continue;
			let other = (MemoryInst)inst;
			if (aliases.IsMustAlias(MemoryLocation.Get(store), MemoryLocation.Get(other)) && !HasBarrierAfter(other, aliases) && !HasBarrierAfter(store, aliases) &&
				store.HasSameSpecialState(other) && Instruction.IsBitOrNoopPointerCastable(store.GetOperand(0).mType, other.GetOperand(0).mType, store.DataLayout))
				return other;
		}
		return null;
	}

	static bool CanSinkAddresses(MemoryInst a, MemoryInst b)
	{
		if (a.Pointer == b.Pointer)
			return true;
		let gepA = a.Pointer as GetElementPtrInst, gepB = b.Pointer as GetElementPtrInst;
		return (gepA != null) && (gepB != null) && gepA.IsIdenticalTo(gepB) && gepA.HasOneUse && (gepA.mParent == a.mParent) && gepB.HasOneUse &&
			(gepB.mParent == b.mParent);
	}

	static void Sink(BasicBlock block, MemoryInst a, MemoryInst b)
	{
		let pointerA = a.Pointer, pointerB = b.Pointer;
		let point = block.FirstInsertionPt;
		a.AndIRFlags(b);
		Local.CombineMetadataForCSE(a, b, true);
		Local.ApplyMergedLocation(a, a.DebugLoc, b.DebugLoc);
		Local.MergeDIAssignID(a, a, b);
		let builder = scope FoldingBuilder(a);
		a.SetOperand(0, builder.CreateBitOrPointerCast(a.GetOperand(0), b.GetOperand(0).mType));

		let merged = (MemoryInst)a.Clone();
		block.Insert(merged, point.mInst, point.mAtHead);
		let valueA = a.GetOperand(0), valueB = b.GetOperand(0);
		if (valueA != valueB)
		{
			let phi = PHINode.Create(valueA.mType, scope $"{valueB.Name}.sink");
			block.Insert(phi, block.mFirst, true);
			Local.ApplyMergedLocation(phi, a.DebugLoc, b.DebugLoc);
			phi.AddIncoming(valueA, a.mParent);
			phi.AddIncoming(valueB, b.mParent);
			merged.SetOperand(0, phi);
		}
		a.EraseFromParent();
		b.EraseFromParent();
		if (pointerA == pointerB)
			return;
		let gepA = (Instruction)pointerA, gepB = (Instruction)pointerB;
		let gep = gepA.Clone();
		gep.InsertBefore(merged);
		Local.ApplyMergedLocation(gep, gepA.DebugLoc, gepB.DebugLoc);
		merged.SetOperand(1, gep);
		gepA.ReplaceAllUsesWith(gep);
		gepA.EraseFromParent();
		gepB.ReplaceAllUsesWith(gep);
		gepB.EraseFromParent();
	}

	bool MergeStores(BasicBlock head, AAResults aliases)
	{
		let branch = head.Terminator;
		let a = branch.GetSuccessor(0), b = branch.GetSuccessor(1);
		let tail = a.SingleSuccessor;
		if ((a == b) || (!mSplitFooter && tail.HasNPredecessorsOrMore(3)))
			return false;
		int size = 0;
		for (let inst in b.Instructions)
		{
			if (!inst.IsDebugOrPseudoInst)
				size++;
		}
		var sink = tail;
		bool changed = false;
		int numStores = 0;
		for (Instruction inst = a.mLast; inst != null;)
		{
			let store = inst as MemoryInst;
			let isStore = inst.mOpcode == .Store;
			inst = inst.mPrev;
			if (!isStore || !store.IsSimple)
				continue;
			if (++numStores * size >= cCompileTimeLimit)
				break;
			let other = FindMatch(b, store, aliases);
			if (other == null)
				continue;
			if (!CanSinkAddresses(store, other))
				break;
			if ((sink == tail) && tail.HasNPredecessorsOrMore(3))
			{
				sink = BasicBlockUtils.SplitBlockPredecessors(tail, scope BasicBlock[](a, b), ".sink.split");
				if (sink == null)
					break;
			}
			changed = true;
			Sink(sink, store, other);
			inst = a.mLast;
		}
		return changed;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let aliases = analyses.Get<AAResults>(func);
		bool changed = false;
		for (let block in scope List<BasicBlock>(func.Blocks))
		{
			if (IsDiamondHead(block))
				changed |= MergeStores(block, aliases);
		}
		return !changed ? .All() : mSplitFooter ? .None() : .CFG();
	}
}
