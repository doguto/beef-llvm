// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (common code of several blocks)
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Goes backwards through several blocks at once, starting in front of their terminators.
class LockstepReverseIterator
{
	List<BasicBlock> mBlocks;
	public List<Instruction> mInsts = new .() ~ delete _;
	/// All blocks still have an instruction.
	public bool mIsValid;

	public this(List<BasicBlock> blocks)
	{
		mBlocks = blocks;
		Reset();
	}

	public void Reset()
	{
		mInsts.Clear();
		mIsValid = true;
		for (let block in mBlocks)
		{
			let inst = block.Terminator.mPrev;
			if (inst == null)
			{
				mIsValid = false;
				return;
			}
			mInsts.Add(inst);
		}
	}

	public void Back()
	{
		if (!mIsValid)
			return;
		// Several steps back and forth must meet again, so nothing changes at the start of a block.
		for (let inst in mInsts)
		{
			if (inst.mPrev == null)
			{
				mIsValid = false;
				return;
			}
		}
		for (var inst in ref mInsts)
			inst = inst.mPrev;
	}

	public void Forward()
	{
		if (!mIsValid)
			return;
		for (var inst in ref mInsts)
			inst = inst.mNext;
	}
}

extension SimplifyCFG
{
	// Hoisting

	/// What common instructions would have to move across.
	enum SkippedKinds
	{
		case None = 0;
		case ReadsMemory = 1;
		case SideEffect = 2;
		/// Control may not get past an instruction.
		case ControlFlow = 4;
	}

	static SkippedKinds GetSkippedKinds(Instruction inst)
	{
		SkippedKinds kinds = .None;
		if (inst.MayReadMemory)
			kinds |= .ReadsMemory;
		if (inst.MayHaveSideEffects || (inst.mOpcode == .Alloca))
			kinds |= .SideEffect;
		if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
			kinds |= .ControlFlow;
		return kinds;
	}

	static bool IsSafeToHoist(Instruction inst, SkippedKinds skipped)
	{
		if (skipped.HasFlag(.ReadsMemory) && inst.MayWriteMemory)
			return false;
		if (skipped.HasFlag(.SideEffect) && (inst.MayReadMemory || inst.MayHaveSideEffects || (inst.mOpcode == .Alloca)))
			return false;
		if (skipped.HasFlag(.ControlFlow) && !ValueTracking.IsSafeToSpeculativelyExecute(inst))
			return false;
		// These have to stay in front of a return.
		if (IsIntrinsic(inst, "llvm.experimental.deoptimize"))
			return false;
		for (let use in inst.OperandUses)
		{
			if ((use.mValue as Instruction)?.mParent == inst.mParent)
				return false;
		}
		return true;
	}

	bool ShouldHoist(Instruction a, Instruction b)
	{
		if ((a.mOpcode == .Call) && (b.mOpcode == .Call) && (((CallBase)a).IsMustTailCall != ((CallBase)b).IsMustTailCall))
			return false;
		if (!mTarget.IsProfitableToHoist(a) || !mTarget.IsProfitableToHoist(b))
			return false;
		bool CanMerge(Instruction inst)
		{
			let call = inst as CallBase;
			return (call == null) || (!call.CannotMerge && !call.IsConvergent);
		}
		return CanMerge(a) && CanMerge(b);
	}

	static bool AreIdentical(DbgRecord a, DbgRecord b)
	{
		if ((a.mKind != b.mKind) || (a.mArgs.Count != b.mArgs.Count))
			return false;
		// The source location does not count.
		for (int i < a.mArgs.Count - 1)
		{
			let x = a.mArgs[i], y = b.mArgs[i];
			if (x == y)
				continue;
			let listX = x as DIArgList, listY = y as DIArgList;
			if ((listX == null) || (listY == null) || (listX.mArgs.Count != listY.mArgs.Count))
				return false;
			for (int j < listX.mArgs.Count)
			{
				if (listX.mArgs[j] != listY.mArgs[j])
					return false;
			}
		}
		return true;
	}

	/// Moves the records in front of terminator that all of the instructions have at the same position.
	static void HoistIdenticalDbgRecords(Instruction terminator, List<Instruction> insts)
	{
		int count = int.MaxValue;
		for (let inst in insts)
			count = Math.Min(count, inst.HasDbgRecords ? inst.mDbgRecords.Count : 0);
		int index = 0;
		for (int i < count)
		{
			let first = insts[0].mDbgRecords[index];
			bool areEqual = true;
			for (let inst in insts)
				areEqual &= AreIdentical(first, inst.mDbgRecords[index]);
			if (!areEqual)
			{
				index++;
				continue;
			}
			for (let inst in insts)
			{
				let record = inst.mDbgRecords[index];
				record.Untrack();
				inst.mDbgRecords.RemoveAt(index);
				terminator.AddDbgRecord(record);
			}
		}
	}

	static bool AreIdenticalUpToCommutativity(Instruction a, Instruction b)
	{
		if (a.IsIdenticalToWhenDefined(b, true))
			return true;
		if (let compare = a as CmpInst)
		{
			let other = b as CmpInst;
			return (other != null) && (compare.mPredicate == other.mPredicate.Swapped) && (a.GetOperand(0) == b.GetOperand(1)) &&
				(a.GetOperand(1) == b.GetOperand(0));
		}
		if (!a.IsCommutative || !a.IsSameOperationAs(b) || (a.GetOperand(0) != b.GetOperand(1)) || (a.GetOperand(1) != b.GetOperand(0)))
			return false;
		for (int i = 2; i < a.NumOperands; i++)
		{
			if (a.GetOperand(i) != b.GetOperand(i))
				return false;
		}
		return true;
	}

	static bool HaveSameMMRA(Instruction a, Instruction b) => a.GetMetadata((.)MDKind.MMRA) == b.GetMetadata((.)MDKind.MMRA);

	/// Kept takes the place of dropped, whose uses it has already.
	static void MergeInto(Instruction kept, Instruction dropped)
	{
		kept.AndIRFlags(dropped);
		if (let call = kept as CallBase)
			call.TryIntersectAttributes((.)dropped);
	}

	/// Moves instructions that all successors have to the end of the block. With allEqualOnly, only if the successors do
	/// not differ at all.
	bool HoistCommonCodeFromSuccessors(Instruction terminator, bool allEqualOnly)
	{
		let block = terminator.mParent;
		if (terminator.NumSuccessors < 2)
			return false;
		let successors = GetUniqueSuccessors(block, .. scope .());
		for (let successor in successors)
		{
			if (successor.HasAddressTaken)
				return false;
			// Other blocks may get to unreachable code.
			if ((successor.UniquePredecessor == null) && (successor.mFirst.mOpcode != .Unreachable))
				return false;
		}
		// The next instruction of each successor, and what was skipped there.
		let current = scope List<Instruction>();
		let skipped = scope List<SkippedKinds>();
		for (let successor in successors)
		{
			if (successor.mFirst.mOpcode == .PHI)
				return false;
			current.Add(successor.mFirst);
			skipped.Add(.None);
		}
		if (allEqualOnly && !AreAllEqual(successors))
			return false;

		if (current.Count > 2)
		{
			for (int i = current.Count - 1; i >= 0; i--)
			{
				if (current[i].mOpcode == .Unreachable)
				{
					current.RemoveAt(i);
					skipped.RemoveAt(i);
				}
			}
			if (current.Count < 2)
				return false;
		}

		bool changed = false;
		int numSkipped = 0;
		while (true)
		{
			let first = current[0];
			bool areIdentical = true;
			bool hasTerminator = false;
			for (let inst in current)
			{
				hasTerminator |= inst.IsTerminator;
				areIdentical = areIdentical && ((inst == first) || (AreIdenticalUpToCommutativity(first, inst) && HaveSameMMRA(first, inst)));
			}
			if (hasTerminator)
			{
				if ((numSkipped != 0) || !areIdentical)
				{
					HoistIdenticalDbgRecords(terminator, current);
					return changed;
				}
				return HoistIdenticalTerminator(terminator, current, successors) || changed;
			}
			if (areIdentical)
			{
				areIdentical = IsSafeToHoist(first, skipped[0]);
				for (int i = 1; areIdentical && (i < current.Count); i++)
					areIdentical = IsSafeToHoist(current[i], skipped[i]) && ShouldHoist(first, current[i]);
			}
			if (areIdentical)
			{
				HoistIdenticalDbgRecords(terminator, current);
				current[0] = first.mNext;
				first.MoveBefore(terminator);
				for (int i = 1; i < current.Count; i++)
				{
					let inst = current[i];
					current[i] = inst.mNext;
					inst.ReplaceAllUsesWith(first);
					MergeInto(first, inst);
					Local.CombineMetadataForCSE(first, inst, true);
					Local.ApplyMergedLocation(first, first.DebugLoc, inst.DebugLoc);
					inst.EraseFromParent();
				}
				changed = true;
				continue;
			}
			if (numSkipped >= mOptions.mHoistCommonSkipLimit)
			{
				HoistIdenticalDbgRecords(terminator, current);
				return changed;
			}
			for (int i < current.Count)
			{
				skipped[i] |= GetSkippedKinds(current[i]);
				current[i] = current[i].mNext;
			}
			numSkipped++;
		}
	}

	static bool AreAllEqual(List<BasicBlock> blocks)
	{
		int Count(BasicBlock block)
		{
			int result = 0;
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
				result++;
			return result;
		}
		let count = Count(blocks[0]);
		for (let block in blocks)
		{
			if ((block != blocks[0]) && (!block.Terminator.IsIdenticalTo(blocks[0].Terminator) || (Count(block) != count)))
				return false;
		}
		let iterator = scope LockstepReverseIterator(blocks);
		while (iterator.mIsValid)
		{
			for (let inst in iterator.mInsts)
			{
				if ((inst != iterator.mInsts[0]) && !AreIdenticalUpToCommutativity(iterator.mInsts[0], inst))
					return false;
			}
			iterator.Back();
		}
		return true;
	}

	/// Whether phi nodes do not tell apart the invokes at the end of two blocks.
	static bool IsSafeToHoistInvoke(Instruction a, Instruction b)
	{
		for (let successor in a.mParent.GetSuccessors(.. scope .()))
		{
			for (let phi in successor.Phis)
			{
				let valueA = phi.GetValueFor(a.mParent), valueB = phi.GetValueFor(b.mParent);
				if ((valueA != valueB) && ((valueA == a) || (valueB == b)))
					return false;
			}
		}
		return true;
	}

	/// All successors only have the same terminator left, which takes the place of terminator.
	bool HoistIdenticalTerminator(Instruction terminator, List<Instruction> insts, List<BasicBlock> uniqueSuccessors)
	{
		let isBranch = terminator.mOpcode == .Br;
		let block = terminator.mParent;
		let first = insts[0], second = insts[1];
		if ((first.mOpcode == .Invoke) && (!isBranch || !IsSafeToHoistInvoke(first, second)))
			return false;
		if (first.mOpcode == .CallBr)
			return false;
		let targets = first.mParent.GetSuccessors(.. scope .());
		for (let target in targets)
		{
			for (let phi in target.Phis)
			{
				let value = phi.GetValueFor(first.mParent);
				for (int i = 1; i < insts.Count; i++)
				{
					let other = phi.GetValueFor(insts[i].mParent);
					if (value == other)
						continue;
					// The values need a select. An undefined one better removes the edge.
					if (!isBranch || PassingValueIsAlwaysUndefined(value, phi) || PassingValueIsAlwaysUndefined(other, phi))
						return false;
				}
			}
		}

		HoistIdenticalDbgRecords(terminator, insts);
		let copy = first.Clone();
		block.Insert(copy, terminator);
		if (!copy.mType.IsVoid)
		{
			for (let inst in insts)
				inst.ReplaceAllUsesWith(copy);
			Local.TakeName(copy, first);
		}
		var location = first.DebugLoc;
		for (let inst in insts)
			location = DebugInfo.GetMergedLocation(location, inst.DebugLoc);
		copy.DebugLoc = location;

		if (isBranch)
		{
			let builder = scope FoldingBuilder(copy) { mNoFolding = true };
			let selects = scope List<(Value a, Value b, Value select)>();
			for (let target in targets)
			{
				for (let phi in target.Phis)
				{
					let valueA = phi.GetValueFor(first.mParent), valueB = phi.GetValueFor(second.mParent);
					if (valueA == valueB)
						continue;
					Value select = null;
					for (let known in selects)
					{
						if ((known.a == valueA) && (known.b == valueB))
							select = known.select;
					}
					if (select == null)
					{
						select = builder.Select(terminator.GetOperand(0), valueA, valueB, scope $"{valueA.Name}.{valueB.Name}", terminator);
						if (phi.IsFPMathOperator && (select is Instruction))
							((Instruction)select).mFlags |= phi.mFlags & .FastMath;
						selects.Add((valueA, valueB, select));
					}
					for (int i < phi.NumIncoming)
					{
						let incoming = phi.GetIncomingBlock(i);
						if ((incoming == first.mParent) || (incoming == second.mParent))
							phi.SetIncomingValue(i, select);
					}
				}
			}
		}
		for (let target in targets)
			AddPredecessor(target, block, first.mParent);
		EraseTerminatorAndDCECond(terminator);
		return true;
	}

	// Sinking

	static bool ReplacingOperandWithVariableIsCheap(Instruction inst, int index)
	{
		// Divisions by constants become multiplications, and the constant arguments of intrinsics often matter.
		if (inst.IsIntDivRem)
			return index != 1;
		return (inst as CallBase)?.IntrinsicName.IsEmpty ?? true;
	}

	static bool HaveSameKindOfCallee<T>(List<T> insts) where T : Instruction
	{
		let first = (CallBase)(Instruction)insts[0];
		for (let inst in insts)
		{
			let call = (CallBase)(Instruction)inst;
			if ((call.IsIndirectCall != first.IsIndirectCall) || (!call.IsIndirectCall && (call.Callee != first.Callee)))
				return false;
		}
		return true;
	}

	/// Whether the instructions can become one with the help of phi nodes for its operands. The values that phi nodes would
	/// have to choose from are noted by operand.
	static bool CanSink(List<Instruction> insts, Dictionary<Use*, List<Value>> phiOperands)
	{
		let first = insts[0];
		let numUses = first.NumUses;
		for (let inst in insts)
		{
			if ((inst.mOpcode == .PHI) || inst.IsEHPad || (inst.mOpcode == .Alloca) || inst.mType.IsToken)
				return false;
			// Nothing can leave an endless loop.
			if (inst.mParent.SingleSuccessor == inst.mParent)
				return false;
			if (let call = inst as CallBase)
			{
				if (call.IsInlineAsm || call.CannotMerge || call.IsConvergent)
					return false;
			}
			if (inst.NumUses != numUses)
				return false;
		}
		for (let inst in insts)
		{
			if (!inst.IsSameOperationAs(first, false, false, true) || !HaveSameMMRA(inst, first))
				return false;
		}
		// The uses must be in what sinks as well or in the phi nodes there already.
		for (let use in first.Uses)
		{
			if (!phiOperands.TryGetValue(use, let values))
				return false;
			for (int i < insts.Count)
			{
				if (values[i] != insts[i])
					return false;
			}
		}
		// Direct calls should not become indirect.
		if ((first is CallBase) && !HaveSameKindOfCallee(insts))
			return false;

		for (int i < first.NumOperands)
		{
			let operand = first.GetOperand(i);
			bool isSame = true;
			for (let inst in insts)
				isSame &= inst.GetOperand(i) == operand;
			if (isSame)
				continue;
			if (((operand is Constant) && !ReplacingOperandWithVariableIsCheap(first, i)) || !Local.CanReplaceOperandWithVariable(first, i))
				return false;
			AddValues(phiOperands, first.GetOperandUse(i), insts, scope (inst) => inst.GetOperand(i));
		}
		return true;
	}

	static void AddValues<T>(Dictionary<Use*, List<Value>> phiOperands, Use* use, List<T> items, delegate Value(T) getValue)
	{
		if (phiOperands.TryAdd(use, ?, var list))
			*list = new .();
		for (let item in items)
			(*list).Add(getValue(item));
	}

	/// Replaces the last instructions of the blocks in front of their terminators by one in the common successor.
	static void SinkLastInstruction(List<BasicBlock> blocks)
	{
		let end = blocks[0].Terminator.GetSuccessor(0);
		let insts = scope List<Instruction>();
		for (let block in blocks)
			insts.Add(block.Terminator.mPrev);
		let first = insts[0];
		let operands = scope List<Value>();
		for (int i < first.NumOperands)
		{
			let operand = first.GetOperand(i);
			bool isSame = true;
			for (let inst in insts)
				isSame &= inst.GetOperand(i) == operand;
			if (isSame)
			{
				operands.Add(operand);
				continue;
			}
			let phi = new PHINode(operand.mType);
			end.Insert(phi, end.mFirst, true);
			end.mFunc.mSymbols.SetName(phi, scope $"{operand.Name}.sink");
			for (let inst in insts)
				phi.AddIncoming(inst.GetOperand(i), inst.mParent);
			operands.Add(phi);
		}
		for (int i < operands.Count)
			first.SetOperand(i, operands[i]);
		first.MoveTo(end, end.FirstInsertionPoint, false, true);

		for (let inst in insts)
		{
			if (inst == first)
				continue;
			Local.ApplyMergedLocation(first, first.DebugLoc, inst.DebugLoc);
			Local.CombineMetadataForCSE(first, inst, true);
			MergeInto(first, inst);
		}
		// The users are phi nodes that merge the instructions.
		let phis = scope List<PHINode>();
		for (let use in first.Uses)
			phis.Add((PHINode)use.mUser);
		for (let phi in phis)
		{
			phi.ReplaceAllUsesWith(first);
			phi.EraseFromParent();
		}
		for (let inst in insts)
		{
			if (inst == first)
				continue;
			inst.ReplaceAllUsesWith(first);
			inst.EraseFromParent();
		}
	}

	/// Whether a value flows into the address of an access.
	static bool IsAddress(Instruction inst, int index) =>
		((inst.mOpcode == .Load) && (index == 0)) || ((inst.mOpcode == .Store) && (index == 1));

	/// Whether one phi node is enough for the instructions if the others in sinking go along.
	static bool IsProfitableToSink(LockstepReverseIterator iterator, Dictionary<Use*, List<Value>> phiOperands, HashSet<Instruction> sinking)
	{
		int numPhis = 0;
		let first = iterator.mInsts[0];
		for (int i < first.NumOperands)
		{
			if (!phiOperands.TryGetValue(first.GetOperandUse(i), let values))
				continue;
			bool needsPhi = false;
			bool hasGEP = false;
			for (let value in values)
			{
				let inst = value as Instruction;
				needsPhi |= (inst == null) || !sinking.Contains(inst);
				hasGEP |= GEPOperator.Match(value, ?);
			}
			if (!needsPhi)
				continue;
			numPhis++;
			// Addressing modes would not see the address computation any more.
			if (IsAddress(first, i) && hasGEP)
				return false;
		}
		return numPhis <= 1;
	}

	/// Moves equal instructions at the end of the predecessors into the block.
	bool SinkCommonCodeFromPredecessors(BasicBlock block)
	{
		let preds = scope List<BasicBlock>();
		bool hasOtherPreds = false;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (pred.Terminator.IsUnconditional)
				preds.Add(pred);
			else
				hasOtherPreds = true;
		}
		if (preds.Count < 2)
			return false;

		let phiOperands = scope Dictionary<Use*, List<Value>>();
		defer ClearAndDeleteValues(phiOperands);
		for (let phi in block.Phis)
			AddValues(phiOperands, phi.GetOperandUse(phi.GetBlockIndex(preds[0]) * 2), preds, scope (pred) => phi.GetValueFor(pred));

		int count = 0;
		let sinking = scope HashSet<Instruction>();
		let iterator = scope LockstepReverseIterator(preds);
		while (iterator.mIsValid && CanSink(iterator.mInsts, phiOperands))
		{
			for (let inst in iterator.mInsts)
				sinking.Add(inst);
			count++;
			iterator.Back();
		}
		if (count == 0)
			return false;

		let isCold = IsFollowedByDeoptOrUnreachable(block);
		if (!isCold)
		{
			// The instructions furthest down whose operands do not take too many phi nodes. Sinking them only makes
			// sense together with those that they depend on.
			iterator.Reset();
			int index = 0;
			let profitable = scope HashSet<Instruction>();
			while ((index < count) && IsProfitableToSink(iterator, phiOperands, sinking))
			{
				for (let inst in iterator.mInsts)
					profitable.Add(inst);
				iterator.Back();
				index++;
			}
			if (index == 0)
				return false;
			if (index < count)
			{
				// The ones that stay behind may have been what made others profitable.
				count = index;
				sinking.Clear();
				for (let inst in profitable)
					sinking.Add(inst);
				iterator.Forward();
				index--;
				while (index >= 0)
				{
					for (let inst in iterator.mInsts)
						profitable.Remove(inst);
					if (!IsProfitableToSink(iterator, phiOperands, sinking))
					{
						count = index;
						sinking.Clear();
						for (let inst in profitable)
							sinking.Add(inst);
					}
					iterator.Forward();
					index--;
				}
			}
			if (count == 0)
				return false;
		}

		bool changed = false;
		if (hasOtherPreds)
		{
			// The other predecessors need the edge to be split. That pays off only for what could not be speculated.
			if (!isCold)
			{
				iterator.Reset();
				bool isProfitable = false;
				for (int i < count)
				{
					if (!ValueTracking.IsSafeToSpeculativelyExecute(iterator.mInsts[0]))
					{
						isProfitable = true;
						break;
					}
					iterator.Back();
				}
				if (!isProfitable)
					return false;
			}
			if (BasicBlockUtils.SplitBlockPredecessors(block, preds, ".sink.split") == null)
				return false;
			changed = true;
		}
		for (int i < count)
		{
			SinkLastInstruction(preds);
			changed = true;
		}
		return changed;
	}

	static void ClearAndDeleteValues(Dictionary<Use*, List<Value>> map)
	{
		for (let list in map.Values)
			delete list;
		map.Clear();
	}
}
