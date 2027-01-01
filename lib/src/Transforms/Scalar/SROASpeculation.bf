// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Transforms/Scalar/SROA.cpp that move memory accesses across phi nodes and selects
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// An access through a select, and for which of its addresses it may run ahead of the condition.
struct SelectAccess
{
	public MemoryInst mAccess;
	public bool mSafeIfTrue, mSafeIfFalse;

	public bool IsSafe => mSafeIfTrue && mSafeIfFalse;
}

static class SROASpeculation
{
	/// All users are loads of one type in the same block that can move to the predecessors.
	public static bool IsSafePhi(PHINode phi)
	{
		let layout = phi.Module.mDataLayout;
		uint64 align = 1;
		IRType type = null;
		for (let use in phi.Uses)
		{
			let load = use.mUser as MemoryInst;
			if ((load == null) || (load.mOpcode != .Load) || !load.IsSimpleAccess || (load.mParent != phi.mParent))
				return false;
			if ((type != null) && (type != load.mType))
				return false;
			type = load.mType;
			for (Instruction inst = phi; inst != load; inst = inst.mNext)
			{
				if (inst.MayWriteMemory)
					return false;
			}
			align = Math.Max(align, load.mAlign);
		}
		if ((type == null) || type.IsScalable)
			return false;
		let size = APInt(layout.IndexBits(phi.mType.AddressSpace), layout.StoreSize(type));
		for (int i < phi.NumIncoming)
		{
			let terminator = phi.GetIncomingBlock(i).Terminator;
			let value = phi.GetIncomingValue(i);
			if ((terminator == value) || terminator.MayHaveSideEffects)
				return false;
			// Without other successors the load runs either way.
			if ((terminator.NumSuccessors != 1) && !Loads.IsSafeToLoadUnconditionally(value, align, size, layout, terminator))
				return false;
		}
		return true;
	}

	public static void SpeculatePhi(PHINode phi)
	{
		let builder = scope FoldingBuilder(phi);
		let first = (MemoryInst)phi.mUseList.mUser;
		let type = first.mType, align = first.mAlign;
		let tags = AAMDNodes(first);
		let result = builder.Phi(type, scope $"{phi.Name}.sroa.speculated");
		while (phi.HasUses)
		{
			let load = (Instruction)phi.mUseList.mUser;
			load.ReplaceAllUsesWith(result);
			load.EraseFromParent();
		}
		let loads = scope Dictionary<BasicBlock, Value>();
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			if (loads.TryAdd(pred, let _, let loaded))
			{
				builder.SetInsertPoint(pred.Terminator);
				let load = builder.Load(type, phi.GetIncomingValue(i), align, scope $"{phi.Name}.sroa.speculate.load.{pred.Name}");
				if (!tags.IsEmpty)
					tags.ApplyTo(load);
				*loaded = load;
			}
			result.AddIncoming(*loaded, pred);
		}
		phi.EraseFromParent();
	}

	/// Collects the accesses behind a select. Fails when some of them cannot be rewritten.
	public static bool FindSelectAccesses(Instruction select, bool preserveCFG, List<SelectAccess> accesses)
	{
		let layout = select.Module.mDataLayout;
		for (let use in select.Uses)
		{
			var user = (Instruction)use.mUser;
			if ((user.mOpcode == .BitCast) && user.HasOneUse)
				user = (Instruction)user.mUseList.mUser;
			let access = user as MemoryInst;
			if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)) || access.IsVolatile)
				return false;
			var item = SelectAccess() { mAccess = access };
			if ((access.mOpcode == .Load) && access.IsSimpleAccess)
			{
				bool IsSafe(int index) =>
					Loads.IsSafeToLoadUnconditionally(select.GetOperand(index), access.mType, access.mAlign, layout, access);
				item.mSafeIfTrue = IsSafe(1);
				if (item.mSafeIfTrue || !preserveCFG)
					item.mSafeIfFalse = (select.GetOperand(2) != select.GetOperand(1)) && IsSafe(2);
			}
			if (preserveCFG && !item.IsSafe)
				return false;
			accesses.Add(item);
		}
		return true;
	}

	static void SpeculateLoad(Instruction select, MemoryInst load)
	{
		let builder = scope FoldingBuilder(load);
		let tags = AAMDNodes(load);
		MemoryInst LoadFrom(int index, StringView suffix)
		{
			let result = builder.Load(load.mType, select.GetOperand(index), load.mAlign, scope $"{load.Name}.sroa.speculate.load.{suffix}");
			if (!tags.IsEmpty)
				tags.ApplyTo(result);
			return result;
		}
		let ifTrue = LoadFrom(1, "true"), ifFalse = LoadFrom(2, "false");
		load.ReplaceAllUsesWith(builder.Select(select.GetOperand(0), ifTrue, ifFalse, scope $"{load.Name}.sroa.speculated", select));
	}

	/// Gives the access a branch of its own for each address that must not be touched ahead of the condition.
	static void BranchAroundAccess(Instruction select, SelectAccess item, DomTreeUpdater updater)
	{
		let access = item.mAccess;
		let head = access.mParent, symbols = access.Func.mSymbols;
		let anySafe = item.mSafeIfTrue || item.mSafeIfFalse;
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(select.GetOperand(0), access, !anySafe, select.GetMetadata((.)MDKind.Prof), let ifTrue, let ifFalse,
			updater);
		let branch = head.Terminator;
		if (item.mSafeIfTrue)
			branch.SwapSuccessors();
		let tail = access.mParent;
		symbols.SetName(tail, scope $"{head.Name}.cont");
		PHINode phi = null;
		if (access.mOpcode == .Load)
		{
			phi = new PHINode(access.mType);
			phi.InsertBefore(access);
			phi.DebugLoc = access.DebugLoc;
		}
		for (int i < 2)
		{
			let successor = branch.GetSuccessor(i);
			let block = (successor == tail) ? head : successor;
			let suffix = (i == 0) ? "then" : "else";
			let copy = (MemoryInst)access.Clone();
			if (block != head)
				symbols.SetName(block, scope $"{head.Name}.{suffix}");
			else
				copy.DropUBImplyingMetadata();
			copy.InsertBefore(block.Terminator);
			copy.SetOperand((access.mOpcode == .Load) ? 0 : 1, select.GetOperand(1 + i));
			if (phi != null)
			{
				symbols.SetName(copy, scope $"{access.Name}.{suffix}.val");
				phi.AddIncoming(copy, block);
			}
		}
		if (phi != null)
		{
			let name = scope String(access.Name);
			symbols.SetName(access, "");
			symbols.SetName(phi, name);
			access.ReplaceAllUsesWith(phi);
		}
	}

	/// Returns whether blocks were split.
	public static bool RewriteSelect(Instruction select, List<SelectAccess> accesses, DomTreeUpdater updater)
	{
		bool changedCFG = false;
		for (let item in accesses)
		{
			if (item.IsSafe)
				SpeculateLoad(select, item.mAccess);
			else
			{
				BranchAroundAccess(select, item, updater);
				changedCFG = true;
			}
			item.mAccess.EraseFromParent();
		}
		// Only casts are left.
		while (select.HasUses)
			((Instruction)select.mUseList.mUser).EraseFromParent();
		select.EraseFromParent();
		return changedCFG;
	}
}
