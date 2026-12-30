// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (exception handling and unreachable code)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

extension SimplifyCFG
{
	// Invokes of the same function that unwind to the same block

	static bool HasNormalDest(CallBase invoke) => invoke.NormalDest.FirstNonPhi.mOpcode != .Unreachable;

	static bool AreCompatible(CallBase a, CallBase b)
	{
		if (a.CannotMerge || b.CannotMerge || a.IsInlineAsm || b.IsInlineAsm)
			return false;
		// Direct calls should not become indirect.
		if ((a.IsIndirectCall != b.IsIndirectCall) || (!a.IsIndirectCall && (a.Callee != b.Callee)))
			return false;
		if (HasNormalDest(a) != HasNormalDest(b))
			return false;
		if (HasNormalDest(a) && ((a.NormalDest != b.NormalDest) || !AreIncomingValuesCompatible(a.NormalDest, a.mParent, b.mParent, a, b)))
			return false;
		if (!AreIncomingValuesCompatible(a.UnwindDest, a.mParent, b.mParent) || !b.IsSameOperationAs(a, false, false, true))
			return false;
		for (int i < a.NumOperands)
		{
			if (a.IsDataOperand(i) && (a.GetOperand(i) != b.GetOperand(i)) && !Local.CanReplaceOperandWithVariable(a, i))
				return false;
		}
		return true;
	}

	static void MergeInvokes(List<CallBase> invokes)
	{
		let first = invokes[0];
		let firstBlock = first.mParent, func = firstBlock.mFunc;
		let context = first.Context;
		let next = firstBlock.mNext;
		let hasNormalDest = HasNormalDest(first);
		BasicBlock AddBlock(StringView suffix)
		{
			let block = new BasicBlock(context);
			func.Insert(block, next);
			func.mSymbols.SetName(block, scope $"{firstBlock.Name}{suffix}");
			return block;
		}
		let mergedBlock = AddBlock(".invoke");
		let merged = (CallBase)first.Clone();
		mergedBlock.Insert(merged);
		if (!hasNormalDest)
		{
			let dest = AddBlock(".cont");
			dest.Insert(new Instruction(.Unreachable, context.VoidType));
			merged.SetOperand(merged.NumOperands - 3, dest);
		}

		for (int i < merged.NumOperands)
		{
			let isCallee = i == merged.NumOperands - 1;
			if (isCallee ? !first.IsIndirectCall : !merged.IsDataOperand(i))
				continue;
			bool isSame = true;
			for (let invoke in invokes)
				isSame &= invoke.GetOperand(i) == merged.GetOperand(i);
			if (isSame)
				continue;
			let phi = new PHINode(merged.GetOperand(i).mType);
			phi.InsertBefore(merged);
			for (let invoke in invokes)
				phi.AddIncoming(invoke.GetOperand(i), invoke.mParent);
			merged.SetOperand(i, phi);
		}
		for (let successor in mergedBlock.GetSuccessors(.. scope .()))
			AddPredecessor(successor, mergedBlock, firstBlock);

		var location = first.DebugLoc;
		for (let invoke in invokes)
		{
			let block = invoke.mParent;
			location = DebugInfo.GetMergedLocation(location, invoke.DebugLoc);
			for (let successor in block.GetSuccessors(.. scope .()))
				successor.RemovePredecessor(block, true);
			merged.TryIntersectAttributes(invoke);
			invoke.ReplaceAllUsesWith(merged);
			let jump = new Instruction(.Br, context.VoidType, mergedBlock);
			let jumpLocation = invoke.DebugLoc;
			block.Insert(jump);
			jump.DebugLoc = jumpLocation;
			invoke.EraseFromParent();
		}
		merged.DebugLoc = location;
	}

	/// Merges invokes that unwind to the landing pad of the block as if they were sunk into a common successor.
	static bool MergeCompatibleInvokes(BasicBlock block)
	{
		if (!block.IsLandingPad)
			return false;
		let sets = scope List<List<CallBase>>();
		defer { ClearAndDeleteItems!(sets); }
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let invoke = (CallBase)pred.Terminator;
			List<CallBase> found = null;
			for (let set in sets)
			{
				if (AreCompatible(set[0], invoke))
				{
					found = set;
					break;
				}
			}
			if (found == null)
				sets.Add(found = new .());
			found.Add(invoke);
		}
		bool changed = false;
		for (let set in sets)
		{
			if (set.Count < 2)
				continue;
			MergeInvokes(set);
			changed = true;
		}
		return changed;
	}

	// Cleanups that do nothing

	/// Whether nothing but ends of lifetimes is left before end.
	static bool IsCleanupEmpty(Instruction start, Instruction end)
	{
		for (var inst = start; inst != end; inst = inst.mNext)
		{
			if (!IsIntrinsic(inst, "llvm.lifetime.end"))
				return false;
		}
		return true;
	}

	bool SimplifyResume(Instruction resume)
	{
		let block = resume.mParent;
		let value = resume.GetOperand(0);
		if (let phi = value as PHINode)
			return SimplifyCommonResume(resume, phi);
		let pad = block.FirstNonPhi;
		if (!(pad is LandingPadInst) || (value != pad) || !IsCleanupEmpty(pad.mNext, resume))
			return false;
		for (let pred in block.GetPredecessors(.. scope .()))
			Local.RemoveUnwindEdge(pred);
		DeleteBlock(block);
		return true;
	}

	/// Several landing pads share the resume. Some may have nothing to do before.
	bool SimplifyCommonResume(Instruction resume, PHINode value)
	{
		let block = resume.mParent;
		if (!IsCleanupEmpty(block.FirstNonPhi, resume))
			return false;
		let trivial = scope List<BasicBlock>();
		for (int i < value.NumIncoming)
		{
			let incoming = value.GetIncomingBlock(i);
			// Not all of its paths may lead here.
			if (incoming.UniqueSuccessor != block)
				continue;
			let pad = incoming.FirstNonPhi;
			if ((pad is LandingPadInst) && (value.GetIncomingValue(i) == pad) && IsCleanupEmpty(pad.mNext, incoming.Terminator) &&
				!trivial.Contains(incoming))
				trivial.Add(incoming);
		}
		if (trivial.IsEmpty)
			return false;
		for (let pad in trivial)
		{
			while (value.GetBlockIndex(pad) >= 0)
				block.RemovePredecessor(pad);
			for (let pred in pad.GetPredecessors(.. scope .()))
				Local.RemoveUnwindEdge(pred);
			pad.Terminator.EraseFromParent();
			pad.Insert(new Instruction(.Unreachable, resume.Context.VoidType));
		}
		if (!block.HasPredecessors)
			DeleteBlock(block);
		return true;
	}

	/// Removes a cleanup pad without anything to do, so that exceptions go on to where it unwinds to.
	bool RemoveEmptyCleanup(Instruction cleanupRet)
	{
		let block = cleanupRet.mParent;
		let pad = (Instruction)cleanupRet.GetOperand(0);
		// More uses would be calls or other pads inside.
		if ((pad.mParent != block) || !pad.HasOneUse || !IsCleanupEmpty(pad.mNext, cleanupRet))
			return false;
		let preds = block.GetPredecessors(.. scope .());
		let unwindDest = (cleanupRet.NumOperands > 1) ? (BasicBlock)cleanupRet.GetOperand(1) : null;
		if (unwindDest != null)
		{
			for (let phi in unwindDest.Phis)
			{
				let value = phi.GetValueFor(block);
				let source = value as PHINode;
				for (let pred in preds)
					phi.AddIncoming(((source != null) && (source.mParent == block)) ? source.GetValueFor(pred) : value, pred);
			}
			// Phi nodes that are used further on have to survive.
			let before = unwindDest.FirstNonPhi;
			for (var inst = block.mFirst; inst is PHINode;)
			{
				let phi = (PHINode)inst;
				inst = inst.mNext;
				if (!phi.HasUses || !phi.IsUsedOutsideOfBlock(block))
					continue;
				for (let pred in unwindDest.GetPredecessors(.. scope .()))
				{
					if (pred != block)
						phi.AddIncoming(phi, pred);
				}
				phi.MoveBefore(before);
				phi.AddIncoming(phi.Context.GetPoison(phi.mType), block);
			}
		}
		for (let pred in preds)
		{
			if (unwindDest == null)
			{
				Local.RemoveUnwindEdge(pred);
				continue;
			}
			block.RemovePredecessor(pred, true);
			pred.Terminator.ReplaceUsesOfWith(block, unwindDest);
		}
		DeleteBlock(block);
		return true;
	}

	/// Two cleanup pads in a row become one.
	static bool MergeCleanupPad(Instruction cleanupRet)
	{
		if (cleanupRet.NumOperands < 2)
			return false;
		let unwindDest = (BasicBlock)cleanupRet.GetOperand(1);
		if ((unwindDest.SinglePredecessor != cleanupRet.mParent) || (unwindDest.mFirst.mOpcode != .CleanupPad))
			return false;
		unwindDest.mFirst.ReplaceAllUsesWith(cleanupRet.GetOperand(0));
		unwindDest.mFirst.EraseFromParent();
		let block = cleanupRet.mParent;
		block.Insert(new Instruction(.Br, cleanupRet.Context.VoidType, unwindDest));
		cleanupRet.EraseFromParent();
		return true;
	}

	bool SimplifyCleanupReturn(Instruction cleanupRet)
	{
		// The pad was in code that got unreachable. The block is about to go as well.
		if (cleanupRet.GetOperand(0) is UndefValue)
			return false;
		return MergeCleanupPad(cleanupRet) || RemoveEmptyCleanup(cleanupRet);
	}

	// Unreachable

	static void ReplaceByUnreachable(Instruction inst)
	{
		new Instruction(.Unreachable, inst.Context.VoidType).InsertBefore(inst);
		inst.EraseFromParent();
	}

	bool SimplifyUnreachable(Instruction unreachable)
	{
		let block = unreachable.mParent;
		bool changed = false;
		unreachable.DropDbgRecords();
		while ((unreachable.mPrev != null) && ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(unreachable.mPrev))
		{
			let inst = unreachable.mPrev;
			inst.DropDbgRecords();
			if (inst.HasUses)
				inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
			inst.EraseFromParent();
			changed = true;
		}
		if (block.mFirst != unreachable)
			return changed;

		// Nothing is left, so the predecessors need not come here.
		let preds = scope List<BasicBlock>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (!preds.Contains(pred))
				preds.Add(pred);
		}
		for (let pred in preds)
			changed |= RemoveEdgeToUnreachable(pred.Terminator, block);

		if (!block.HasPredecessors && !block.IsEntry)
		{
			DeleteBlock(block);
			return true;
		}
		return changed;
	}

	bool RemoveEdgeToUnreachable(Instruction terminator, BasicBlock block)
	{
		switch (terminator.mOpcode)
		{
		case .Br:
			if (terminator.IsUnconditional || (terminator.GetSuccessor(0) == terminator.GetSuccessor(1)))
			{
				ReplaceByUnreachable(terminator);
				return true;
			}
			// Keep what the branch says about the condition.
			let builder = scope FoldingBuilder(terminator);
			let isFirst = terminator.GetSuccessor(0) == block;
			let condition = terminator.GetOperand(0);
			let assumption = builder.CallIntrinsic("llvm.assume", default, scope Value[](isFirst ? Not(builder, condition) : condition));
			builder.Br(terminator.GetSuccessor(isFirst ? 1 : 0));
			mAssumptions?.Register(assumption);
			EraseTerminatorAndDCECond(terminator);
			return true;
		case .Switch:
			let profile = scope SwitchProfile(terminator);
			bool changed = false;
			for (int i = 0; i < terminator.NumCases;)
			{
				if (terminator.GetCaseBlock(i) != block)
				{
					i++;
					continue;
				}
				block.RemovePredecessor(terminator.mParent, true);
				profile.RemoveCase(i);
				changed = true;
			}
			// The default stays. Dead cases may still take its place.
			return changed;
		case .Invoke:
			if (((CallBase)terminator).UnwindDest != block)
				return false;
			let call = (CallBase)Local.RemoveUnwindEdge(terminator.mParent);
			if (!call.DoesNotThrow)
				call.AddFnAttr(.NoUnwind);
			return true;
		case .CatchSwitch:
			return RemoveHandlers((CatchSwitchInst)terminator, block);
		case .CleanupRet:
			ReplaceByUnreachable(terminator);
			return true;
		default:
			return false;
		}
	}

	bool RemoveHandlers(CatchSwitchInst inst, BasicBlock block)
	{
		let pred = inst.mParent;
		if (inst.mHasUnwindDest && (inst.GetOperand(inst.NumOperands - 1) == block))
		{
			Local.RemoveUnwindEdge(pred);
			return true;
		}
		bool changed = false;
		for (int i = inst.NumHandlers; i > 0; i--)
		{
			if (inst.GetOperand(i) == block)
			{
				inst.RemoveOperand(i);
				changed = true;
			}
		}
		if (inst.NumHandlers != 0)
			return changed;
		if (inst.mHasUnwindDest)
			// Where the switch would have gone on to.
			pred.ReplaceAllUsesWith(inst.GetOperand(inst.NumOperands - 1));
		else
		{
			for (let previous in pred.GetPredecessors(.. scope .()))
				Local.RemoveUnwindEdge(previous);
		}
		ReplaceByUnreachable(inst);
		return true;
	}
}
