// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the functions that restructure control flow in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.Transforms.Utils;

extension Local
{
	/// Upstream's option max-phi-entries-increase-after-removing-empty-block.
	const int cMaxPhiEntriesIncrease = 1000;

	public static List<BasicBlock> GetPredecessors(BasicBlock block) => block.GetPredecessors(.. new .());

	/// Whether !llvm.loop says more than where the loop is.
	public static bool HasNonDebugLoopMetadata(Instruction inst)
	{
		let loop = inst.GetMetadata((.)MDKind.Loop);
		if (loop == null)
			return false;
		for (int i = 1; i < loop.mOperands.Count; i++)
		{
			if (!DebugInfo.IsKind(loop.mOperands[i] as MDNode, "DILocation"))
				return true;
		}
		return false;
	}

	/// Puts the contents of the only predecessor of dest, which must have no other successor, in front of dest and erases it.
	public static void MergeBasicBlockIntoOnlyPred(BasicBlock dest, DomTreeUpdater updater = null)
	{
		while (dest.mFirst is PHINode)
		{
			let phi = (PHINode)dest.mFirst;
			let value = phi.GetIncomingValue(0);
			phi.ReplaceAllUsesWith((value == phi) ? PoisonValue.Get(phi.mType) : value);
			phi.EraseFromParent();
		}
		let pred = dest.SinglePredecessor;
		let isEntry = pred.IsEntry;
		let updates = scope List<CFGUpdate>();
		if (updater != null)
		{
			let preds = GetUniquePredecessors(pred, .. scope .());
			for (let other in preds)
			{
				if (other != pred)
					updates.Add(.Insert(other, dest));
			}
			for (let other in preds)
				updates.Add(.Delete(other, pred));
			updates.Add(.Delete(pred, dest));
		}
		BasicBlockUtils.ForgetAddress(dest);
		pred.Terminator.EraseFromParent();
		pred.ReplaceAllUsesWith(dest);
		pred.SpliceBefore(dest.mFirst);
		if (isEntry)
			BasicBlockUtils.MoveAfter(dest, pred);
		if (updater == null)
		{
			pred.EraseFromParent();
			return;
		}
		pred.Insert(new Instruction(.Unreachable, pred.Context.VoidType));
		updater.ApplyUpdatesPermissive(updates);
		updater.DeleteBlock(pred);
		if (isEntry)
			updater.Recalculate(dest.mFunc);
	}

	static void GetUniquePredecessors(BasicBlock block, List<BasicBlock> result)
	{
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (!result.Contains(pred))
				result.Add(pred);
		}
	}

	// Empty blocks

	/// One of the values can stand for both.
	static bool CanMergeValues(Value a, Value b) => (a == b) || (a is UndefValue) || (b is UndefValue);

	/// Whether the phi nodes of successor agree on what comes from predecessors that it shares with block.
	static bool CanPropagatePredecessorsForPhis(BasicBlock block, BasicBlock successor, HashSet<BasicBlock> preds)
	{
		if (successor.SinglePredecessor != null)
			return true;
		for (let phi in successor.Phis)
		{
			let value = phi.GetValueFor(block);
			let source = value as PHINode;
			let isFromBlock = (source != null) && (source.mParent == block);
			for (int i < phi.NumIncoming)
			{
				let pred = phi.GetIncomingBlock(i);
				if (preds.Contains(pred) && !CanMergeValues(isFromBlock ? source.GetValueFor(pred) : value, phi.GetIncomingValue(i)))
					return false;
			}
		}
		return true;
	}

	/// Whether the predecessors can skip block although it has to stay for commonPred, the only one shared with successor.
	static bool CanRedirectPredsOfEmptyBlock(BasicBlock block, BasicBlock successor, HashSet<BasicBlock> preds, out BasicBlock commonPred)
	{
		commonPred = null;
		if (!(block.mFirst is PHINode) || !(successor.mFirst is PHINode) || !block.HasNPredecessorsOrMore(2))
			return false;
		for (let pred in preds)
		{
			if (pred.Terminator.mOpcode == .IndirectBr)
				return false;
		}
		for (let pred in successor.GetPredecessors(.. scope .()))
		{
			if (!preds.Contains(pred))
				continue;
			if (commonPred != null)
				return false;
			commonPred = pred;
		}
		return true;
	}

	static bool IntroducesTooManyPhiEntries(BasicBlock block, BasicBlock successor)
	{
		let count = block.GetPredecessors(.. scope .()).Count;
		if (count == 1)
			return false;
		int numChanged = 0;
		for (let phi in successor.Phis)
		{
			let source = phi.GetValueFor(block) as PHINode;
			if ((source == null) || (source.mParent != block))
				numChanged++;
		}
		return (count - 1) * numChanged > cMaxPhiEntriesIncrease;
	}

	/// Replaces the entry of phi for block by entries for the predecessors of block, except commonPred.
	static void RedirectValuesToPhi(BasicBlock block, List<BasicBlock> preds, PHINode phi, BasicBlock commonPred)
	{
		let old = phi.GetValueFor(block);
		phi.RemoveIncoming(phi.GetBlockIndex(block));

		// Entries for the same block must be equal, so undef takes over what another entry says.
		let known = scope Dictionary<BasicBlock, Value>();
		for (int i < phi.NumIncoming)
		{
			if (!(phi.GetIncomingValue(i) is UndefValue))
				known.TryAdd(phi.GetIncomingBlock(i), phi.GetIncomingValue(i));
		}
		void Add(Value value, BasicBlock pred)
		{
			var selected = value;
			if (!(value is UndefValue))
				known.TryAdd(pred, value);
			else if (known.TryGetValue(pred, let other))
				selected = other;
			phi.AddIncoming(selected, pred);
		}
		let source = old as PHINode;
		if ((source != null) && (source.mParent == block))
		{
			for (int i < source.NumIncoming)
			{
				if (source.GetIncomingBlock(i) != commonPred)
					Add(source.GetIncomingValue(i), source.GetIncomingBlock(i));
			}
			if (commonPred != null)
				phi.AddIncoming(source.GetValueFor(commonPred), block);
		}
		else
		{
			for (let pred in preds)
			{
				if (pred != commonPred)
					Add(old, pred);
			}
			if (commonPred != null)
				phi.AddIncoming(old, block);
		}

		// Of undef and poison for the same block, undef has to win.
		let undefined = scope List<int>();
		int numPoison = 0;
		for (int i < phi.NumIncoming)
		{
			let value = phi.GetIncomingValue(i);
			if (!(value is UndefValue))
				continue;
			if (known.TryGetValue(phi.GetIncomingBlock(i), let other))
			{
				phi.SetIncomingValue(i, other);
				continue;
			}
			undefined.Add(i);
			if (value is PoisonValue)
				numPoison++;
		}
		if ((numPoison != 0) && (numPoison != undefined.Count))
		{
			for (let i in undefined)
				phi.SetIncomingValue(i, UndefValue.Get(phi.mType));
		}
	}

	/// Block holds nothing but phi nodes and a branch without condition. Lets the predecessors jump to its successor.
	public static bool TryToSimplifyUncondBranchFromEmptyBlock(BasicBlock block, DomTreeUpdater updater = null)
	{
		let successor = block.Terminator.GetSuccessor(0);
		if (block == successor)
			return false;
		let predList = block.GetPredecessors(.. scope .());
		let preds = scope HashSet<BasicBlock>();
		for (let pred in predList)
			preds.Add(pred);

		BasicBlock commonPred = null;
		let killable = CanPropagatePredecessorsForPhis(block, successor, preds);
		if (!killable && !CanRedirectPredsOfEmptyBlock(block, successor, preds, out commonPred))
			return false;
		if (IntroducesTooManyPhiEntries(block, successor))
			return false;
		// Phi nodes with users other than those in the successor would have to move there, which fails with several
		// predecessors. The block is something like a loop preheader then.
		if (successor.SinglePredecessor == null)
		{
			for (let phi in block.Phis)
			{
				for (let use in phi.Uses)
				{
					let user = use.mUser as PHINode;
					if ((user == null) || (user.GetIncomingBlock(use) != block))
						return false;
				}
			}
		}
		// If block and a predecessor both are latches, the metadata of the inner loop would get lost.
		let loop = block.Terminator.GetMetadata((.)MDKind.Loop);
		let keepLoop = HasNonDebugLoopMetadata(block.Terminator);
		if (keepLoop)
		{
			for (let pred in predList)
			{
				if (HasNonDebugLoopMetadata(pred.Terminator))
					return false;
			}
		}

		let updates = scope List<CFGUpdate>();
		if (updater != null)
		{
			let known = successor.GetPredecessors(.. scope .());
			let unique = GetUniquePredecessors(block, .. scope .());
			for (let pred in unique)
			{
				if (!known.Contains(pred))
					updates.Add(.Insert(pred, successor));
			}
			for (let pred in unique)
			{
				if (pred != commonPred)
					updates.Add(.Delete(pred, block));
			}
			if (killable)
				updates.Add(.Delete(block, successor));
		}

		for (let phi in successor.Phis)
			RedirectValuesToPhi(block, predList, phi, commonPred);

		if (successor.SinglePredecessor != null)
		{
			// Phi nodes and debug records are still valid there. Upstream loses the loop metadata in this case.
			block.Terminator.EraseFromParent();
			block.SpliceBefore(successor.FirstNonPhi);
		}
		else
		{
			while (block.mFirst is PHINode)
				block.mFirst.EraseFromParent();
			if (keepLoop)
			{
				for (let pred in predList)
					pred.Terminator.SetMetadata((.)MDKind.Loop, loop);
			}
		}

		if (killable)
		{
			block.ReplaceAllUsesWith(successor);
			if (successor.Name.IsEmpty)
				TakeName(successor, block);
			while (block.mLast != null)
				block.mLast.EraseFromParent();
			if (updater == null)
			{
				block.EraseFromParent();
				return true;
			}
			block.Insert(new Instruction(.Unreachable, block.Context.VoidType));
			updater.ApplyUpdates(updates);
			updater.DeleteBlock(block);
			return true;
		}
		for (let use in block.Uses)
		{
			let user = use.mUser as Instruction;
			if ((user != null) && !(user is PHINode) && (user.mParent != commonPred) && preds.Contains(user.mParent))
				use.Set(successor);
		}
		updater?.ApplyUpdates(updates);
		return true;
	}

	/// Moves the name of from to value.
	public static void TakeName(Value value, Value from)
	{
		let func = (value as Instruction)?.Func ?? (value as BasicBlock)?.mFunc ?? (from as Instruction)?.Func ?? (from as BasicBlock)?.mFunc;
		if (func == null)
			return;
		let name = scope String(from.Name);
		func.mSymbols.SetName(from, "");
		func.mSymbols.SetName(value, name);
	}

	/// Replaces phi nodes of a block by equal ones.
	public static bool EliminateDuplicatePHINodes(BasicBlock block)
	{
		let duplicates = scope HashSet<PHINode>();
		let changed = EliminateDuplicatePHINodes(block, duplicates);
		for (let phi in duplicates)
			phi.EraseFromParent();
		return changed;
	}

	/// The same, but the caller has to erase the duplicates.
	public static bool EliminateDuplicatePHINodes(BasicBlock block, HashSet<PHINode> duplicates)
	{
		bool changed = false;
		let buckets = scope Dictionary<int, List<PHINode>>();
		void Clear()
		{
			for (let bucket in buckets.Values)
				delete bucket;
			buckets.Clear();
		}
		defer Clear();
		int Hash(PHINode phi)
		{
			int hash = (int)Internal.UnsafeCastToPtr(phi.mType);
			for (int i < phi.NumOperands)
				hash = hash &* 31 &+ (int)Internal.UnsafeCastToPtr(phi.GetOperand(i));
			return hash;
		}
		for (var inst = block.mFirst; inst is PHINode; )
		{
			let phi = (PHINode)inst;
			inst = inst.mNext;
			if (duplicates.Contains(phi))
				continue;
			if (!buckets.TryAdd(Hash(phi), ?, var bucket))
			{
				PHINode same = null;
				for (let candidate in *bucket)
				{
					if ((candidate != phi) && phi.IsIdenticalToWhenDefined(candidate))
						same = candidate;
				}
				if (same != null)
				{
					phi.ReplaceAllUsesWith(same);
					duplicates.Add(phi);
					changed = true;
					// Phi nodes that used this one have changed, so start over.
					Clear();
					inst = block.mFirst;
					continue;
				}
			}
			else
				*bucket = new .();
			(*bucket).Add(phi);
		}
		return changed;
	}

	// Unreachable code

	/// Empties a block that is not reachable. Only the terminator and exception pads stay.
	public static int RemoveAllNonTerminatorAndEHPadInstructions(BasicBlock block)
	{
		int count = 0;
		var end = block.Terminator;
		end.DropDbgRecords();
		for (int i < end.NumOperands)
		{
			let operand = end.GetOperand(i);
			if ((operand is Instruction) && !operand.mType.IsToken)
				end.SetOperand(i, PoisonValue.Get(operand.mType));
		}
		while (end != block.mFirst)
		{
			let inst = end.mPrev;
			if (inst.HasUses && !inst.mType.IsToken)
				inst.ReplaceAllUsesWith(PoisonValue.Get(inst.mType));
			inst.DropDbgRecords();
			if (inst.IsEHPad || inst.mType.IsToken)
			{
				end = inst;
				continue;
			}
			inst.EraseFromParent();
			count++;
		}
		return count;
	}

	/// Ends the block with unreachable in front of inst. Phi nodes in successors with one entry left stay if keepPhis is set.
	public static int ChangeToUnreachable(Instruction inst, bool keepPhis = false)
	{
		let block = inst.mParent;
		for (let successor in block.GetSuccessors(.. scope .()))
			successor.RemovePredecessor(block, !keepPhis);
		let end = new Instruction(.Unreachable, block.Context.VoidType);
		end.InsertBefore(inst);
		end.DebugLoc = inst.DebugLoc;
		int count = 0;
		while (end.mNext != null)
		{
			let dead = end.mNext;
			if (dead.HasUses)
				dead.ReplaceAllUsesWith(PoisonValue.Get(dead.mType));
			dead.EraseFromParent();
			count++;
		}
		block.FlushTrailingRecords();
		return count;
	}

	/// A call like the invoke, without a name and not in a block.
	public static CallBase CreateCallMatchingInvoke(CallBase invoke)
	{
		let operands = scope List<Value>();
		for (int i < invoke.NumOperands)
		{
			if (!(invoke.GetOperand(i) is BasicBlock))
				operands.Add(invoke.GetOperand(i));
		}
		let call = invoke.CloneCall(operands, .Call);
		call.CopyMetadata(invoke);
		if (ProfData.ExtractTotal(call, let total))
			call.SetMetadata((.)MDKind.Prof, (total > uint32.MaxValue) ? null : ProfData.CreateBranchWeights(call.Context, scope uint64[](total)));
		return call;
	}

	/// Turns an invoke into a call and a branch to its normal destination.
	public static CallBase ChangeToCall(CallBase invoke)
	{
		let block = invoke.mParent;
		let normal = invoke.NormalDest, unwind = invoke.UnwindDest;
		let call = CreateCallMatchingInvoke(invoke);
		call.InsertBefore(invoke);
		TakeName(call, invoke);
		invoke.ReplaceAllUsesWith(call);
		let jump = new Instruction(.Br, block.Context.VoidType, normal);
		jump.InsertBefore(invoke);
		jump.DebugLoc = invoke.DebugLoc;
		unwind.RemovePredecessor(block, true);
		invoke.EraseFromParent();
		return call;
	}

	/// Turns instructions that are certain to have undefined behavior into unreachable, on all blocks that can be reached.
	static bool MarkAliveBlocks(IRFunction func, HashSet<BasicBlock> reachable)
	{
		let worklist = scope List<BasicBlock>();
		worklist.Add(func.mFirst);
		reachable.Add(func.mFirst);
		bool changed = false;
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			changed |= CutUnreachableCode(block);
			let end = block.Terminator;
			if (end.mOpcode == .Invoke)
				changed |= SimplifyInvoke((CallBase)end);
			else if (let catchSwitch = end as CatchSwitchInst)
				changed |= RemoveDuplicateHandlers(catchSwitch);
			changed |= ConstantFoldTerminator(block, true);
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (reachable.Add(successor))
					worklist.Add(successor);
			}
		}
		return changed;
	}

	static bool IsNullOrUndef(Value pointer, IRFunction func) =>
		(pointer is UndefValue) || ((pointer is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(func, pointer.mType.AddressSpace));

	static bool CutUnreachableCode(BasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			if (inst.mOpcode == .Store)
			{
				// Passes that keep the control flow use such stores for unreachable. Volatile ones may trap in a defined way.
				if (!inst.IsVolatile && IsNullOrUndef(inst.GetOperand(1), block.mFunc))
				{
					ChangeToUnreachable(inst);
					return true;
				}
				continue;
			}
			if (inst.mOpcode != .Call)
				continue;
			let call = (CallBase)inst;
			if (call.CalledFunction == null)
			{
				if (IsNullOrUndef(call.Callee, block.mFunc))
				{
					ChangeToUnreachable(call);
					return true;
				}
			}
			else if (call.IntrinsicID == .Assume)
			{
				let condition = call.GetOperand(0);
				if ((condition is UndefValue) || ((condition as Constant)?.IsNullValue ?? false))
				{
					ChangeToUnreachable(call);
					return true;
				}
			}
			else if (call.IntrinsicID == .ExperimentalGuard)
			{
				// The guard itself leaves the function when its condition does not hold.
				if (((call.GetOperand(0) as Constant)?.IsNullValue ?? false) && (call.mNext.mOpcode != .Unreachable))
				{
					ChangeToUnreachable(call.mNext);
					return true;
				}
			}
			if (call.DoesNotReturn && !call.IsMustTailCall)
			{
				if (call.mNext.mOpcode == .Unreachable)
					return false;
				ChangeToUnreachable(call.mNext);
				return true;
			}
		}
		return false;
	}

	static bool SimplifyInvoke(CallBase invoke)
	{
		let func = invoke.Func;
		if (IsNullOrUndef(invoke.Callee, func))
		{
			ChangeToUnreachable(invoke);
			return true;
		}
		bool changed = false;
		let block = invoke.mParent;
		if (invoke.DoesNotReturn && (invoke.NormalDest.mFirst.mOpcode != .Unreachable))
		{
			// The old destination may have other predecessors.
			let old = invoke.NormalDest;
			old.RemovePredecessor(block, true);
			let dead = new BasicBlock(block.Context);
			func.Insert(dead, old);
			func.mSymbols.SetName(dead, scope $"{old.Name}.unreachable");
			dead.Insert(new Instruction(.Unreachable, block.Context.VoidType));
			invoke.SetSuccessor(0, dead);
			changed = true;
		}
		if (invoke.DoesNotThrow && EHPersonality.CanSimplifyInvokeNoUnwind(func))
		{
			if (!invoke.HasUses && !invoke.MayHaveSideEffects)
			{
				let unwind = invoke.UnwindDest;
				new Instruction(.Br, block.Context.VoidType, invoke.NormalDest).InsertBefore(invoke);
				unwind.RemovePredecessor(block, true);
				invoke.EraseFromParent();
			}
			else
				ChangeToCall(invoke);
			changed = true;
		}
		return changed;
	}

	/// The first of several equal handlers catches everything.
	static bool RemoveDuplicateHandlers(CatchSwitchInst inst)
	{
		bool changed = false;
		let pads = scope List<Instruction>();
		for (int i = 1; i <= inst.NumHandlers; )
		{
			let pad = ((BasicBlock)inst.GetOperand(i)).FirstNonPhi;
			bool isDuplicate = false;
			for (let other in pads)
				isDuplicate |= pad.IsIdenticalTo(other);
			if (isDuplicate)
			{
				inst.RemoveOperand(i);
				changed = true;
				continue;
			}
			pads.Add(pad);
			i++;
		}
		return changed;
	}

	/// Replaces a terminator by one like it that unwinds to the caller. An invoke becomes a call.
	public static Instruction RemoveUnwindEdge(BasicBlock block)
	{
		let end = block.Terminator;
		if (end.mOpcode == .Invoke)
			return ChangeToCall((CallBase)end);
		BasicBlock unwind = null;
		Instruction result = null;
		if (end.mOpcode == .CleanupRet)
		{
			unwind = (BasicBlock)end.GetOperand(1);
			result = new Instruction(.CleanupRet, end.mType, end.GetOperand(0));
		}
		else if (let old = end as CatchSwitchInst)
		{
			unwind = (BasicBlock)old.GetOperand(old.NumOperands - 1);
			let catchSwitch = new CatchSwitchInst(old.mType, old.GetOperand(0));
			for (int i < old.NumHandlers)
				catchSwitch.AddOperand(old.GetOperand(i + 1));
			result = catchSwitch;
		}
		else
			Runtime.FatalError("Could not find unwind successor");
		result.InsertBefore(end);
		TakeName(result, end);
		result.DebugLoc = end.DebugLoc;
		unwind.RemovePredecessor(block, true);
		end.ReplaceAllUsesWith(result);
		end.EraseFromParent();
		return result;
	}

	/// Erases blocks that cannot be reached, after looking for instructions behind which nothing can be.
	public static bool RemoveUnreachableBlocks(IRFunction func)
	{
		let reachable = scope HashSet<BasicBlock>();
		bool changed = MarkAliveBlocks(func, reachable);
		let dead = scope List<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (!reachable.Contains(block))
				dead.Add(block);
		}
		if (dead.IsEmpty)
			return changed;
		BasicBlockUtils.DeleteDeadBlocks(dead);
		return true;
	}

	// Hoisting

	/// Moves all instructions of block but the terminator in front of before. They lose what held only in their old place.
	public static void HoistAllInstructionsInto(Instruction before, BasicBlock block)
	{
		while (block.mFirst != block.Terminator)
		{
			let inst = block.mFirst;
			inst.DropUBImplyingMetadata();
			for (let record in DebugInfo.FindUsers(inst, .. scope .()))
				record.EraseFromParent();
			inst.DropDbgRecords();
			if (inst.IsDebugOrPseudoInst)
			{
				inst.EraseFromParent();
				continue;
			}
			inst.DebugLoc = before.DebugLoc;
			inst.MoveBefore(before);
		}
	}
}
