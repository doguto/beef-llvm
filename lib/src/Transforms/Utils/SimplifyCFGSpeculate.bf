// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (speculation and threading), GetIfCondition of
// llvm/lib/Transforms/Utils/BasicBlockUtils.cpp and dropLocation of llvm/lib/IR/DebugInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Instructions that only assumptions depend on. They have to be offered from the last to the first.
class EphemeralValues
{
	HashSet<Instruction> mValues = new .() ~ delete _;

	public bool Track(Instruction inst)
	{
		if (!SimplifyCFG.[Friend]IsIntrinsic(inst, "llvm.assume"))
		{
			if (inst.MayHaveSideEffects || inst.IsTerminator)
				return false;
			for (let use in inst.Uses)
			{
				if (!mValues.Contains((.)use.mUser))
					return false;
			}
		}
		mValues.Add(inst);
		return true;
	}

	public bool Contains(Instruction inst) => mValues.Contains(inst);
}

extension SimplifyCFG
{
	InstructionCost GetSpeculationCost(User inst) => mTarget.GetInstructionCost(inst, .SizeAndLatency);

	static TargetCostKind GetCostKind(BasicBlock block) => block.mFunc.HasMinSize ? .CodeSize : .SizeAndLatency;

	/// Removes the location of an instruction that moves to where it did not run before. Calls keep the scope.
	static void DropLocation(Instruction inst)
	{
		if (inst.DebugLoc == null)
			return;
		let call = inst as CallBase;
		MDNode subprogram = null;
		if (let attachments = inst.Func.mMetadata)
		{
			for (let attachment in attachments)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					subprogram = attachment.mNode;
			}
		}
		if ((call != null) && (subprogram != null) && (call.IntrinsicName.IsEmpty || call.IntrinsicName.StartsWith("llvm.objc.")))
			inst.DebugLoc = DebugInfo.GetLocation(inst.Context, 0, 0, subprogram, null);
		else
			inst.DebugLoc = null;
	}

	// Loads and stores that do not fault when their condition is false

	bool IsSafeCheapLoadStore(Instruction inst)
	{
		if ((inst.mOpcode != .Load) && (inst.mOpcode != .Store))
			return false;
		let access = (MemoryInst)inst;
		return access.IsSimpleAccess && ((inst.mOpcode == .Load) ? mOptions.mHoistLoadsWithCondFaulting : mOptions.mHoistStoresWithCondFaulting) &&
			 mTarget.HasConditionalLoadStoreForType(access.AccessType, inst.mOpcode == .Store) &&
			(access.mAlign < (1UL << 32));
	}

	/// Replaces loads and stores by masked ones in front of the branch. With invert, they have been moved there already and
	/// run if the condition differs from invert. Otherwise they are still in the successors.
	void HoistConditionalLoadsStores(Instruction branch, List<Instruction> accesses, bool? invert, Instruction select)
	{
		let context = branch.Context;
		let block = branch.mParent;
		let maskType = context.GetVector(context.Int1Type, 1, false);
		let condition = branch.GetOperand(0);
		Value mask = null, maskTrue = null, maskFalse = null;
		let maskBuilder = scope FoldingBuilder((invert == null) ? branch : (select ?? accesses.Back));
		if (invert != null)
			mask = maskBuilder.Cast(.BitCast, invert.Value ? maskBuilder.Binary(.Xor, condition, 1) : condition, maskType);
		else
		{
			maskFalse = maskBuilder.Cast(.BitCast, maskBuilder.Binary(.Xor, condition, 1), maskType);
			maskTrue = maskBuilder.Cast(.BitCast, condition, maskType);
		}
		Value StripBitCasts(Value value)
		{
			var result = value;
			while ((result as Instruction)?.mOpcode == .BitCast)
				result = ((Instruction)result).GetOperand(0);
			return result;
		}

		for (let inst in accesses)
		{
			let access = (MemoryInst)inst;
			let builder = scope FoldingBuilder((invert != null) ? inst : branch);
			if (invert == null)
				mask = (inst.mParent == branch.GetSuccessor(0)) ? maskTrue : maskFalse;
			let vectorType = context.GetVector(access.AccessType, 1, false);
			CallBase masked;
			if (inst.mOpcode == .Load)
			{
				PHINode phi = null;
				Value otherwise = context.GetPoison(vectorType);
				if (invert != null)
				{
					for (let use in inst.Uses)
					{
						phi = use.mUser as PHINode;
						if (phi != null)
							otherwise = builder.Cast(.BitCast, StripBitCasts(phi.GetValueFor(block)), vectorType);
						else if ((select != null) && (((Instruction)use.mUser).mParent == block))
							builder.SetInsertPoint((Instruction)use.mUser);
					}
				}
				masked = builder.CallIntrinsic("llvm.masked.load", scope IRType[](vectorType, access.Pointer.mType), scope Value[](access.Pointer, mask, otherwise), "");
				masked.SetParamAlign(0, access.mAlign);
				let result = builder.Cast(.BitCast, masked, inst.mType);
				if (phi != null)
					phi.SetIncomingValue(phi.GetBlockIndex(block), result);
				inst.ReplaceAllUsesWith(result);
			}
			else
			{
				let stored = builder.Cast(.BitCast, StripBitCasts(inst.GetOperand(0)), vectorType);
				masked = builder.CallIntrinsic("llvm.masked.store", scope IRType[](vectorType, access.Pointer.mType), scope Value[](stored, access.Pointer, mask));
				masked.SetParamAlign(1, access.mAlign);
			}
			// For the elements of a vector, the attribute says the same.
			if (let ranges = inst.GetMetadata((.)MDKind.Range))
				masked.AddRangeRetAttr(ConstantRange.GetConstantRangeFromMetadata(ranges));
			DebugInfo.DeleteAssignMarkers(inst);
			inst.DropMetadataExcept(.Annotation);
			inst.SetMetadata((.)MDKind.DIAssignID, null);
			masked.CopyMetadata(inst);
			inst.EraseFromParent();
		}
	}

	// Speculating one block

	/// The value of memory that a store would replace, if storing it again does no harm. Null if that is not known.
	static Value GetValueToStoreAgain(Instruction inst, BasicBlock block)
	{
		if ((inst.mOpcode != .Store) || !inst.IsSimpleAccess)
			return null;
		let store = (MemoryInst)inst;
		let type = store.AccessType;
		int left = 9;
		for (var current = block.mLast; current != null; current = current.mPrev)
		{
			if (IsIntrinsic(current, "llvm.pseudoprobe"))
				continue;
			if (left-- == 0)
				break;
			if (current.MayWriteMemory && (current.mOpcode != .Store))
				return null;
			if ((current.mOpcode != .Load) && (current.mOpcode != .Store))
				continue;
			let access = (MemoryInst)current;
			let isSame = (access.Pointer == store.Pointer) && (access.AccessType == type) && access.IsSimpleAccess && (access.mAlign >= store.mAlign);
			if (current.mOpcode == .Store)
				return isSame ? current.GetOperand(0) : null;
			if (!isSame)
				continue;
			// After a load, the memory must also be writable, and no other thread may know it.
			let object = ValueTracking.GetUnderlyingObject(store.Pointer);
			if (AAResults.IsWritableObject(object, let onlyDereferenceable) &&
				(CaptureTracking.MayBeCaptured(object, false, .Provenance) == .None) &&
				(!onlyDereferenceable || Loads.IsDereferenceableAndAligned(store.Pointer, type, 1, inst.DataLayout)))
				return current;
		}
		return null;
	}

	/// Whether at least one phi node of end needs a select when then gets merged into block, and none is too expensive.
	bool ValidateRequiredSelects(BasicBlock block, BasicBlock then, BasicBlock end, ref int numSpeculated, ref InstructionCost cost)
	{
		let kind = GetCostKind(block);
		bool hasSelects = false;
		for (let phi in end.Phis)
		{
			let original = phi.GetValueFor(block), other = phi.GetValueFor(then);
			if (original == other)
				continue;
			cost += mTarget.GetCmpSelInstrCost(.Select, phi.mType, CmpInst.ResultType(phi.mType), null, kind);
			// Removing the edge is better.
			if (PassingValueIsAlwaysUndefined(original, phi) || PassingValueIsAlwaysUndefined(other, phi))
				return false;
			hasSelects = true;
			let expression = original as ConstantExpr, otherExpression = other as ConstantExpr;
			if ((expression == null) && (otherExpression == null))
				continue;
			InstructionCost constantCost = 0;
			if (expression != null)
				constantCost += GetSpeculationCost(expression);
			if (otherExpression != null)
				constantCost += GetSpeculationCost(otherExpression);
			if (constantCost > 2 * mOptions.mPhiNodeFoldingThreshold)
				return false;
			// Only one expression, as if it was an instruction.
			if (++numSpeculated > 1)
				return false;
		}
		return hasSelects;
	}

	/// Without weights, a branch is worth to be removed. The block runs if the condition is not invert, or both
	/// successors run with their conditions if invert is null.
	bool IsProfitableToSpeculate(Instruction branch, bool? invert)
	{
		if (branch.GetMetadata((.)MDKind.Unpredictable) != null)
			return true;
		if (!ProfData.Extract(branch, let ifTrue, let ifFalse) || (ifTrue + ifFalse == 0))
			return true;
		if (invert == null)
			return false;
		return Probability.Get(invert.Value ? ifTrue : ifFalse, ifTrue + ifFalse) < Likely;
	}

	/// Moves the only instruction of a conditional block in front of the branch:
	/// if (c) x = a + b;   ->   t = a + b; x = c ? t : x;
	bool SpeculativelyExecuteBlock(Instruction branch, BasicBlock then)
	{
		if (!mOptions.mSpeculateBlocks)
			return false;
		let condition = branch.GetOperand(0);
		if ((condition as Instruction)?.mOpcode == .FCmp)
			return false;
		let block = branch.mParent;
		let end = then.Terminator.GetSuccessor(0);
		let invert = then != branch.GetSuccessor(0);
		if (!IsProfitableToSpeculate(branch, invert))
			return false;

		let useCounts = scope Dictionary<Instruction, int>();
		let probes = scope List<Instruction>();
		let conditional = scope List<Instruction>();
		int numSpeculated = 0;
		Value storeAgain = null;
		Instruction store = null;
		let ephemeral = scope EphemeralValues();
		for (var inst = then.mLast.mPrev; inst != null; inst = inst.mPrev)
		{
			if (IsIntrinsic(inst, "llvm.pseudoprobe"))
			{
				probes.Add(inst);
				continue;
			}
			if (ephemeral.Track(inst))
				continue;
			let isConditional = mOptions.mHoistLoadsStoresWithCondFaulting && IsSafeCheapLoadStore(inst) &&
				(conditional.Count < mOptions.mHoistLoadsStoresWithCondFaultingThreshold);
			if (isConditional)
				conditional.Add(inst);
			else if (++numSpeculated > 1)
				return false;
			if (!isConditional && !ValueTracking.IsSafeToSpeculativelyExecute(inst, branch, mAssumptions))
			{
				if (storeAgain == null)
					storeAgain = GetValueToStoreAgain(inst, block);
				else
					return false;
				if (storeAgain == null)
					return false;
			}
			if (!isConditional && (storeAgain == null) && (GetSpeculationCost(inst) > mOptions.mPhiNodeFoldingThreshold))
				return false;
			if ((store == null) && (storeAgain != null))
				store = inst;
			for (let use in inst.OperandUses)
			{
				let operand = use.mValue as Instruction;
				if ((operand == null) || (operand.mParent != block) || operand.MayHaveSideEffects)
					continue;
				if (useCounts.TryAdd(operand, ?, let count))
					*count = 0;
				++*count;
			}
		}
		// What only the block uses could move there instead, so it counts as speculated.
		for (let (inst, count) in useCounts)
		{
			if (inst.HasNUses(count) && (++numSpeculated > 1))
				return false;
		}
		InstructionCost cost = 0;
		var isUseful = (store != null) || !conditional.IsEmpty;
		isUseful |= ValidateRequiredSelects(block, then, end, ref numSpeculated, ref cost);
		if (!isUseful || (cost > mOptions.mPhiNodeFoldingThreshold))
			return false;

		Instruction select = null;
		let builder = scope FoldingBuilder(branch) { mNoFolding = true };
		if (store != null)
		{
			let original = store.GetOperand(0);
			select = (Instruction)builder.Select(condition, invert ? storeAgain : original, invert ? original : storeAgain, "spec.store.select", branch);
			store.SetOperand(0, select);
			Local.ApplyMergedLocation(store, branch.DebugLoc, store.DebugLoc);
			// The variable now has the selected value.
			for (let record in DebugInfo.GetAssignMarkers(store, .. scope .()))
			{
				if (record.GetLocationValues(.. scope .()).Contains(original))
					ReplaceLocation(record, original, select);
			}
		}
		for (var inst = then.mFirst; inst != null;)
		{
			let next = inst.mNext;
			if (inst != store)
				DropLocation(inst);
			inst.DropUBImplyingMetadata();
			if (ephemeral.Contains(inst))
			{
				inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
				inst.EraseFromParent();
			}
			inst = next;
		}
		// The values of variables would no longer depend on the condition.
		for (let inst in then.Instructions)
		{
			if (inst.mDbgRecords == null)
				continue;
			for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
			{
				if (!inst.mDbgRecords[i].IsAssign)
					inst.mDbgRecords[i].EraseFromParent();
			}
		}
		// Assign records at the end of the block stay behind with its terminator.
		if (then.mFirst != then.mLast)
			then.mFirst.AbsorbDbgRecords(branch.mDbgRecords, true);
		while (then.mFirst != then.mLast)
			then.mFirst.MoveTo(block, branch, true);
		if (!conditional.IsEmpty)
			HoistConditionalLoadsStores(branch, conditional, invert, select);

		builder.SetInsertPoint(branch);
		for (let phi in end.Phis)
		{
			let original = phi.GetValueFor(block), other = phi.GetValueFor(then);
			if (original == other)
				continue;
			let value = builder.Select(condition, invert ? original : other, invert ? other : original, "spec.select", branch);
			phi.SetIncomingValue(phi.GetBlockIndex(block), value);
			phi.SetIncomingValue(phi.GetBlockIndex(then), value);
		}
		for (let probe in probes)
			probe.EraseFromParent();
		return true;
	}

	/// Only the location, not the address of an assign record.
	static void ReplaceLocation(DbgRecord record, Value from, Value to)
	{
		let metadata = from.Context.GetValueMetadata(to);
		if (let list = record.Location as DIArgList)
		{
			let inst = record.mInst;
			record.Untrack();
			for (var arg in ref list.mArgs)
			{
				if (arg.Value == from)
					arg = metadata;
			}
			record.Track(inst);
		}
		else
			record.SetArg(0, metadata);
	}

	// Threading edges

	/// Whether block can get to blocks without passing definition on the way back to its predecessors. Collects them, and
	/// fails if there are too many.
	bool FindReaching(BasicBlock block, BasicBlock definition, HashSet<BasicBlock> reaching)
	{
		let worklist = scope List<BasicBlock>();
		worklist.Add(block);
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			if ((current == definition) || !reaching.Add(current))
				continue;
			if (reaching.Count > mOptions.mMaxJumpThreadingLiveBlocks)
				return false;
			current.GetPredecessors(worklist);
		}
		return true;
	}

	bool IsSimpleEnoughToThreadThrough(BasicBlock block, HashSet<BasicBlock> useBlocks)
	{
		int size = 0;
		let ephemeral = scope EphemeralValues();
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if ((inst.mOpcode == .Call) && (((CallBase)inst).CannotDuplicate || ((CallBase)inst).IsConvergent))
				return false;
			if (!ephemeral.Track(inst) && (inst.mOpcode != .PHI) && (size++ > mOptions.mMaxSmallBlockSize))
				return false;
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (user.mParent != block)
					useBlocks.Add(user.mParent);
				else if (user is PHINode)
					return false;
			}
		}
		return true;
	}

	/// The value of a condition after passing from one block to another.
	static ConstantInt GetKnownValueOnEdge(Value value, BasicBlock from, BasicBlock to)
	{
		if ((value as Instruction)?.mParent == to)
			return null;
		let branch = from.Terminator;
		if (!branch.IsConditional || (branch.GetOperand(0) != value) || (branch.GetSuccessor(0) == branch.GetSuccessor(1)))
			return null;
		return (ConstantInt)value.Context.GetInt(value.mType, (branch.GetSuccessor(0) == to) ? 1 : 0);
	}

	/// Lets predecessors that decide the condition of the branch jump to the right successor. False if there are none, and
	/// null if there may be more.
	bool? FoldCondBranchOnKnownValueOnce(Instruction branch)
	{
		let block = branch.mParent;
		let condition = branch.GetOperand(0);
		let knownValues = scope List<(ConstantInt value, List<BasicBlock> preds)>();
		defer { for (let known in knownValues) delete known.preds; }
		void AddKnown(ConstantInt value, BasicBlock pred)
		{
			for (let known in knownValues)
			{
				if (known.value == value)
				{
					if (!known.preds.Contains(pred))
						known.preds.Add(pred);
					return;
				}
			}
			let preds = new List<BasicBlock>();
			preds.Add(pred);
			knownValues.Add((value, preds));
		}
		let phi = condition as PHINode;
		if ((phi != null) && (phi.mParent == block))
		{
			if (phi.NumIncoming == 1)
			{
				BasicBlockUtils.FoldSingleEntryPhis(block);
				return true;
			}
			for (int i < phi.NumIncoming)
			{
				if (let value = phi.GetIncomingValue(i) as ConstantInt)
					AddKnown(value, phi.GetIncomingBlock(i));
			}
		}
		else
		{
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (let value = GetKnownValueOnEdge(condition, pred, block))
					AddKnown(value, pred);
			}
		}
		if (knownValues.IsEmpty)
			return false;

		// Values defined here and used elsewhere would need phi nodes, unless all paths to the uses still come by here.
		let useBlocks = scope HashSet<BasicBlock>();
		if (!IsSimpleEnoughToThreadThrough(block, useBlocks))
			return false;
		if (useBlocks.Contains(branch.GetSuccessor(0)) && useBlocks.Contains(branch.GetSuccessor(1)))
			return false;
		let reaching = scope HashSet<BasicBlock>();
		for (let useBlock in useBlocks)
		{
			if (!FindReaching(useBlock, block, reaching))
				return false;
		}

		for (let known in knownValues)
		{
			let dest = branch.GetSuccessor(known.value.mValue.IsZero ? 1 : 0);
			if ((dest == block) || reaching.Contains(dest))
				continue;
			bool hasIndirect = false;
			for (let pred in known.preds)
				hasIndirect |= pred.Terminator.mOpcode == .IndirectBr;
			if (hasIndirect)
				continue;
			let edge = BasicBlockUtils.SplitBlockPredecessors(block, known.preds, ".critedge");
			if (edge == null)
				continue;
			block.mFunc.mSymbols.SetName(edge, scope $"{dest.Name}.critedge");
			block.mFunc.Unlink(edge);
			dest.mFunc.Insert(edge, dest);
			AddPredecessor(dest, edge, block);
			CloneIntoEdge(branch, edge, known.value);
			block.RemovePredecessor(edge, true);
			let jump = edge.Terminator;
			jump.SetSuccessor(0, dest);
			jump.DebugLoc = branch.DebugLoc;
			return null;
		}
		return false;
	}

	/// Copies what comes before the branch to an edge on which its condition is known.
	void CloneIntoEdge(Instruction branch, BasicBlock edge, ConstantInt value)
	{
		let block = branch.mParent;
		let before = edge.FirstInsertionPoint;
		let map = scope ValueMapper();
		map.Add(branch.GetOperand(0), value);
		// The first instruction whose records have not been copied yet.
		var recordSource = block.mFirst;
		for (var inst = block.mFirst; inst != branch; inst = inst.mNext)
		{
			if (let phi = inst as PHINode)
			{
				map.Add(phi, phi.GetValueFor(edge));
				continue;
			}
			var copy = inst.Clone();
			edge.Insert(copy, before);
			if (inst.HasName)
				edge.mFunc.mSymbols.SetName(copy, scope $"{inst.Name}.c");
			map.MapAtom(inst.DebugLoc);
			map.Remap(copy);
			let simplified = InstructionSimplify.Simplify(copy, SimplifyQuery(mLayout, null, null, mAssumptions));
			if (inst.HasUses)
				map.Add(inst, simplified ?? copy);
			if ((simplified != null) && !copy.MayHaveSideEffects)
			{
				copy.EraseFromParent();
				copy = null;
			}
			if (copy == null)
				continue;
			for (; recordSource != inst.mNext; recordSource = recordSource.mNext)
				CloneDbgRecords(recordSource, copy);
			if (IsIntrinsic(copy, "llvm.assume"))
				mAssumptions?.Register((CallBase)copy);
		}
		for (; recordSource != branch.mNext; recordSource = recordSource.mNext)
			CloneDbgRecords(recordSource, before);
	}

	bool FoldCondBranchOnKnownValue(Instruction branch)
	{
		// Jumps into a loop past its header would make it irreducible.
		if (mOptions.mNeedCanonicalLoop && mLoopHeaders.Contains(branch.mParent))
			return false;
		bool changed = false;
		while (true)
		{
			let result = FoldCondBranchOnKnownValueOnce(branch);
			if (result != null)
				return changed || result.Value;
			changed = true;
		}
	}

	// Phi nodes of an if statement

	/// The branch that decides from which of its two predecessors a block is entered, or null.
	static Instruction GetIfCondition(BasicBlock block, out BasicBlock ifTrue, out BasicBlock ifFalse)
	{
		ifTrue = ifFalse = null;
		BasicBlock pred1, pred2;
		if (let phi = block.mFirst as PHINode)
		{
			if (phi.NumIncoming != 2)
				return null;
			pred1 = phi.GetIncomingBlock(0);
			pred2 = phi.GetIncomingBlock(1);
		}
		else
		{
			let preds = block.GetPredecessors(.. scope .());
			if (preds.Count != 2)
				return null;
			pred1 = preds[0];
			pred2 = preds[1];
		}
		if ((pred1.Terminator.mOpcode != .Br) || (pred2.Terminator.mOpcode != .Br))
			return null;
		if (pred2.Terminator.IsConditional)
		{
			if (pred1.Terminator.IsConditional)
				return null;
			Swap!(pred1, pred2);
		}
		let branch = pred1.Terminator;
		if (branch.IsConditional)
		{
			// An if without else.
			if (pred2.SinglePredecessor == null)
				return null;
			if ((branch.GetSuccessor(0) == block) && (branch.GetSuccessor(1) == pred2))
			{
				ifTrue = pred1;
				ifFalse = pred2;
				return branch;
			}
			if ((branch.GetSuccessor(0) == pred2) && (branch.GetSuccessor(1) == block))
			{
				ifTrue = pred2;
				ifFalse = pred1;
				return branch;
			}
			return null;
		}
		let common = pred1.SinglePredecessor;
		if ((common == null) || (common != pred2.SinglePredecessor) || (common.Terminator.mOpcode != .Br))
			return null;
		let isFirst = common.Terminator.GetSuccessor(0) == pred1;
		ifTrue = isFirst ? pred1 : pred2;
		ifFalse = isFirst ? pred2 : pred1;
		return common.Terminator;
	}

	/// What a budget has been spent on.
	class SpeculationPlan
	{
		public HashSet<Instruction> mInsts = new .() ~ delete _;
		public HashSet<Instruction> mFree = new .() ~ delete _;
		public InstructionCost mCost = 0;
		public InstructionCost mBudget;
	}

	/// Whether the value is available at before, or can be with instructions from conditional blocks that are worth it.
	bool DominatesMergePoint(Value value, BasicBlock block, Instruction before, SpeculationPlan plan, int depth = 0)
	{
		if (depth == cMaxSpeculationDepth)
			return false;
		let inst = value as Instruction;
		if (inst == null)
			return true;
		if (inst.mParent == block)
			return false;
		// Only blocks that jump here unconditionally are part of the if statement.
		let branch = inst.mParent.Terminator;
		if (!branch.IsUnconditional || (branch.GetSuccessor(0) != block))
			return true;
		if (plan.mInsts.Contains(inst))
			return true;
		if (!ValueTracking.IsSafeToSpeculativelyExecute(inst, before, mAssumptions))
			return false;
		// Arithmetic with overflow check counts as one instruction together with the extraction of its result.
		let overflow = ((inst.mOpcode == .ExtractValue) && inst.GetOperand(0).HasOneUse) ? inst.GetOperand(0) as CallBase : null;
		if ((overflow != null) && overflow.IntrinsicBase.EndsWith(".with.overflow"))
		{
			plan.mFree.Add(overflow);
			plan.mCost += 1;
		}
		else if (!plan.mFree.Contains(inst))
			plan.mCost += GetSpeculationCost(inst);
		// One instruction may cost anything. CodeGenPrepare would undo it if nothing came of it.
		if ((plan.mCost > plan.mBudget) && (!mOptions.mSpeculateOneExpensiveInst || !plan.mInsts.IsEmpty || (depth > 0) || !plan.mCost.IsValid))
			return false;
		for (let use in inst.OperandUses)
		{
			if (!DominatesMergePoint(use.mValue, block, before, plan, depth + 1))
				return false;
		}
		plan.mInsts.Add(inst);
		return true;
	}

	/// Whether two values are a negation and something that can be negated for free, for which there are better ways than
	/// to select.
	static bool CanHoistNotFromBothValues(Value a, Value b)
	{
		let isFirstNot = Match(a, m_Not(m_Value()));
		let not = isFirstNot ? a : b, other = isFirstNot ? b : a;
		return Match(not, m_Not(m_Value())) && (Match(other, m_Not(m_Value())) || Match(other, m_AnyIntegralConstant()));
	}

	static bool IsBinaryOrLogical(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return false;
		return inst.mOpcode.IsBinaryOp || ((inst.mOpcode == .Select) && (Match(inst.GetOperand(1), m_ImmConstant()) || Match(inst.GetOperand(2), m_ImmConstant())));
	}

	/// Replaces the phi nodes of an if statement by selects.
	bool FoldTwoEntryPhi(PHINode phi)
	{
		let block = phi.mParent;
		let branch = GetIfCondition(block, let ifTrue, let ifFalse);
		if (branch == null)
			return false;
		let condition = branch.GetOperand(0);
		if (condition is ConstantInt)
			return false;
		let ifBlocks = scope List<BasicBlock>();
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingBlock(i).Terminator.IsUnconditional)
				ifBlocks.Add(phi.GetIncomingBlock(i));
		}
		let isUnpredictable = branch.GetMetadata((.)MDKind.Unpredictable) != null;
		if (!isUnpredictable && ProfData.Extract(branch, let trueWeight, let falseWeight) && (trueWeight + falseWeight != 0))
		{
			let trueProbability = Probability.Get(trueWeight, trueWeight + falseWeight);
			let falseProbability = trueProbability.Complement;
			if (ifBlocks.Count == 1)
			{
				if (((branch.GetSuccessor(0) == block) ? trueProbability : falseProbability) >= Likely)
					return false;
			}
			else if ((trueProbability >= Likely) || (falseProbability >= Likely))
				return false;
		}
		if (((condition as PHINode)?.mParent == block))
			return false;
		int numPhis = 0;
		for (let _ in block.Phis)
		{
			if (numPhis++ > 2)
				return false;
		}

		let plan = scope SpeculationPlan();
		plan.mBudget = mOptions.mTwoEntryPhiNodeFoldingThreshold;
		if (mOptions.mSpeculateUnpredictables && isUnpredictable)
			plan.mBudget += mTarget.BranchMispredictPenalty;
		bool changed = false;
		for (var inst = block.mFirst; inst is PHINode;)
		{
			let current = (PHINode)inst;
			inst = inst.mNext;
			if (let simplified = InstructionSimplify.Simplify(current, SimplifyQuery(mLayout, current)))
			{
				current.ReplaceAllUsesWith(simplified);
				current.EraseFromParent();
				changed = true;
				continue;
			}
			if (!DominatesMergePoint(current.GetIncomingValue(0), block, branch, plan) ||
				!DominatesMergePoint(current.GetIncomingValue(1), block, branch, plan))
				return changed;
		}
		let first = block.mFirst as PHINode;
		if (first == null)
			return true;

		// Folding of branches makes better code of conditions that are combined from others.
		let value0 = first.GetIncomingValue(0), value1 = first.GetIncomingValue(1);
		if (first.mType.IsInteger && (first.mType.BitWidth == 1) && (IsBinaryOrLogical(value0) || IsBinaryOrLogical(value1) || IsBinaryOrLogical(condition)) &&
			!CanHoistNotFromBothValues(value0, value1))
			return changed;
		for (let ifBlock in ifBlocks)
		{
			for (var inst = ifBlock.mFirst; !inst.IsTerminator; inst = inst.mNext)
			{
				if (!plan.mInsts.Contains(inst) && !inst.IsDebugOrPseudoInst)
					return changed;
			}
			if (ifBlock.HasAddressTaken)
				return changed;
		}

		for (let ifBlock in ifBlocks)
			Local.HoistAllInstructionsInto(branch, ifBlock);
		let builder = scope FoldingBuilder(branch) { mNoFolding = true };
		while (block.mFirst is PHINode)
		{
			let current = (PHINode)block.mFirst;
			let select = (Instruction)builder.Select(condition, current.GetValueFor(ifTrue), current.GetValueFor(ifFalse), "", branch);
			if (current.IsFPMathOperator)
				select.mFlags |= current.mFlags & .FastMath;
			current.ReplaceAllUsesWith(select);
			Local.TakeName(select, current);
			current.EraseFromParent();
		}
		builder.Br(block);
		branch.EraseFromParent();
		return true;
	}
}
