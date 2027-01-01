// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineSink.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Moves instructions to a successor if only code behind that uses their results, so that other paths do not run them.
/// Upstream can also fold addresses into uses, which is only on for AArch64 and RISC-V, and sink into cycles, which is off.
class MachineSink
{
	struct BlockPair : IHashable
	{
		public MachineBasicBlock mFrom, mTo;

		public this(MachineBasicBlock from, MachineBasicBlock to)
		{
			mFrom = from;
			mTo = to;
		}

		public static bool operator==(Self a, Self b) => (a.mFrom == b.mFrom) && (a.mTo == b.mTo);
		public int GetHashCode() => mFrom.GetHashCode() * 31 + mTo.GetHashCode();
	}

	struct RegisterTo : IHashable
	{
		public Register mRegister;
		public MachineBasicBlock mTo;

		public static bool operator==(Self a, Self b) => (a.mRegister == b.mRegister) && (a.mTo == b.mTo);
		public int GetHashCode() => mRegister.GetHashCode() * 31 + mTo.GetHashCode();
	}

	/// Edges that are taken at most this often, in percent, are worth a block.
	const int cRareEdgePercent = 40;

	MachineFunction mFunc;
	MachinePassManager mManager;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineRegisterInfo mRegInfo;
	MachineCycleInfo mCycles ~ delete _;
	RegisterClassInfo mClassInfo ~ delete _;
	AAQuery mAliases ~ delete _;

	// Of one round over the function

	/// Edges that some instruction wanted to be split, whether that was worth it or not.
	HashSet<BlockPair> mCandidates = new .() ~ delete _;
	/// The first block in front of an edge that a copy of the register wanted to use.
	Dictionary<RegisterTo, MachineBasicBlock> mMergeCandidates = new .() ~ delete _;
	/// Edges to split at the end of the round.
	List<BlockPair> mToSplit = new .() ~ delete _;
	HashSet<BlockPair> mToSplitSet = new .() ~ delete _;

	// Of one block

	/// Debug values behind the current instruction by the registers they read, and whether there is another value of the variable behind them.
	Dictionary<Register, List<(MachineInstr mInst, bool mIsReordered)>> mDebugUsers = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<DebugVariable> mSeenVariables = new .() ~ delete _;
	/// Successors, and blocks further down that the block dominates directly, rare ones first.
	Dictionary<MachineBasicBlock, List<MachineBasicBlock>> mSuccessors = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<MachineBasicBlock, List<int32>> mPressures = new .() ~ DeleteDictionaryAndValues!(_);

	// Of the whole run

	/// Whether something between two blocks makes it impossible to move any load, if that is known.
	Dictionary<BlockPair, bool> mHasBarrier = new .() ~ delete _;
	Dictionary<BlockPair, List<MachineInstr>> mStores = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<Register> mKillFlagsToClear = new .() ~ delete _;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mManager = manager;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
		mCycles = new .(func);
		mClassInfo = new .(func);
		mAliases = new .(manager.Aliases);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations)
			scope Self(func, manager).Run();
	}

	void Run()
	{
		bool changed;
		repeat
		{
			changed = false;
			mCandidates.Clear();
			mMergeCandidates.Clear();
			mToSplit.Clear();
			mToSplitSet.Clear();
			for (let block in mFunc.Blocks)
				changed |= ProcessBlock(block);
			for (let edge in mToSplit)
			{
				let added = edge.mFrom.SplitCriticalEdge(edge.mTo, mManager);
				if (added == null)
					continue;
				mCycles.OnEdgeSplit(edge.mFrom, added, edge.mTo);
				changed = true;
			}
		}
		while (changed);
		for (let register in mKillFlagsToClear)
			mRegInfo.ClearKillFlags(register);
	}

	bool ProcessBlock(MachineBasicBlock block)
	{
		if ((block.mSuccessors.Count <= 1) || (block.mFirst == null) || !mManager.Dominators.IsReachable(block))
			return false;
		bool changed = false, sawStore = false;
		MachineInstr previous;
		for (var inst = block.LastBundle; inst != null; inst = previous)
		{
			previous = inst.PrevBundle;
			if (inst.IsDebugOrPseudoInstr || inst.IsFakeUse)
			{
				if (inst.IsDebugValue)
					AddDebugUser(inst);
				continue;
			}
			changed |= Coalesce(inst) || Sink(inst, ref sawStore);
		}
		for (let users in mDebugUsers.Values)
			delete users;
		mDebugUsers.Clear();
		mSeenVariables.Clear();
		ClearAndDeleteValues(mSuccessors);
		ClearAndDeleteValues(mPressures);
		return changed;
	}

	/// Records the registers that a debug value reads, so that it is known what to sink if a definition sinks.
	void AddDebugUser(MachineInstr inst)
	{
		let isSeen = !mSeenVariables.Add(inst.DescribedVariable);
		let (start, end) = inst.DebugOperandRange;
		for (int i = start; i < end; i++)
		{
			if (!inst[i].IsReg || !inst[i].Reg.IsVirtual)
				continue;
			if (mDebugUsers.TryAdd(inst[i].Reg, ?, let users))
				*users = new .();
			(*users).Add((inst, isSeen));
		}
	}

	static void ClearAndDeleteValues<T>(Dictionary<MachineBasicBlock, T> dictionary) where T : delete
	{
		for (let value in dictionary.Values)
			delete value;
		dictionary.Clear();
	}

	/// Removes a copy that is the only use of its source, as it could get between that and the uses.
	bool Coalesce(MachineInstr inst)
	{
		if (!inst.IsCopy)
			return false;
		let source = inst[1].Reg, dest = inst[0].Reg;
		if (!source.IsVirtual || !dest.IsVirtual || !mRegInfo.HasOneUseNoDebug(source) || (mRegInfo.GetClass(source) != mRegInfo.GetClass(dest)) ||
			mRegInfo.GetVirtualDef(source).IsCopyLike)
			return false;
		mRegInfo.ReplaceRegister(dest, source);
		inst.Erase();
		mRegInfo.ClearKillFlags(source);
		return true;
	}

	// Splitting edges

	bool IsWorthSplitting(MachineInstr inst, MachineBasicBlock from, MachineBasicBlock to, out MachineBasicBlock deferred)
	{
		deferred = null;
		// More than one instruction makes up for the branch, and expensive ones do so alone.
		if (!mCandidates.Add(.(from, to)) || (!inst.IsCopy && !mInstrInfo.IsAsCheapAsAMove(inst)))
			return true;
		// So do copies of a register in several blocks, which can be coalesced then.
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsValid)
				continue;
			let key = RegisterTo() { mRegister = mRegInfo.LookThroughCopies(operand.Reg), mTo = to };
			if (mMergeCandidates.TryAdd(key, ?, let first))
			{
				*first = from;
				continue;
			}
			deferred = *first;
			return true;
		}
		let successor = from.mSuccessors.IndexOf(to);
		if ((successor >= 0) && (from.GetSuccessorProbability(successor) <= BranchProbability.Get(cRareEdgePercent, 100)))
			return true;
		// If this is the only use of something in the block, that can move as well.
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsUse && operand.Reg.IsVirtual && mRegInfo.HasOneUseNoDebug(operand.Reg) &&
				(mRegInfo.GetVirtualDef(operand.Reg).mParent == inst.mParent))
				return true;
		}
		return mInstrInfo.ShouldBreakCriticalEdgeToSink(inst);
	}

	bool IsLegalToSplit(MachineBasicBlock from, MachineBasicBlock to, bool isForPHIs)
	{
		if ((from == to) || !from.IsSuccessor(to))
			return false;
		// Back edges run more often than what is in front of the cycle, and in irreducible cycles nothing is known.
		let cycle = mCycles[from];
		if ((cycle != null) && (cycle == mCycles[to]) && (!cycle.IsReducible || (cycle.Header == to)))
			return false;
		if (isForPHIs)
			return true;
		// The new block would not dominate the uses otherwise.
		for (let pred in to.mPredecessors)
		{
			if ((pred != from) && !mManager.Dominators.Dominates(to, pred))
				return false;
		}
		return true;
	}

	/// The instruction can move in the next round if the edge is split.
	void RequestSplit(MachineInstr inst, MachineBasicBlock from, MachineBasicBlock to, bool isForPHIs)
	{
		if (!IsWorthSplitting(inst, from, to, let deferred))
			return;
		if ((deferred != null) && !mToSplitSet.Contains(.(deferred, to)) && !IsLegalToSplit(deferred, to, isForPHIs))
			return;
		if (!IsLegalToSplit(from, to, isForPHIs))
			return;
		AddToSplit(.(from, to));
		if (deferred != null)
			AddToSplit(.(deferred, to));
	}

	void AddToSplit(BlockPair edge)
	{
		if (mToSplitSet.Add(edge))
			mToSplit.Add(edge);
	}

	// Pressure

	List<int32> GetPressure(MachineBasicBlock block)
	{
		if (mPressures.TryGetValue(block, let known))
			return known;
		let tracker = scope RegPressureTracker();
		tracker.Init(mFunc, mClassInfo, null, block, null, true);
		while (tracker.mPos != block.mFirst)
			tracker.Recede();
		tracker.CloseRegion();
		return mPressures[block] = new List<int32>()..AddRange(tracker.mPressure.mMax);
	}

	/// Whether a further live register of the class would need more registers than there are.
	bool ExceedsPressureLimit(TargetRegisterClass regClass, MachineBasicBlock block)
	{
		let pressure = GetPressure(block);
		for (let set in regClass.mPressureSets)
		{
			if (pressure[set] + regClass.mPressureWeight >= mClassInfo.GetPressureSetLimit(set))
				return true;
		}
		return false;
	}

	// Finding the place

	/// Whether all uses are behind the start of the block. isForPHIs is set if all are in its PHIs for the block with the definition, and
	/// isLocal if one is in that block.
	bool AreUsesDominated(Register register, MachineBasicBlock block, MachineBasicBlock defBlock, ref bool isForPHIs, ref bool isLocal)
	{
		if (mRegInfo.HasNoUsesNoDebug(register))
			return true;
		bool areAllPHIs = true;
		for (let use in mRegInfo.UsesNoDebug(register))
		{
			let user = use.mParent;
			if ((user.mParent != block) || !user.IsPHI || (user[user.IndexOf(use) + 1].Block != defBlock))
			{
				areAllPHIs = false;
				break;
			}
		}
		if (areAllPHIs)
		{
			isForPHIs = true;
			return true;
		}
		for (let use in mRegInfo.UsesNoDebug(register))
		{
			let user = use.mParent;
			var useBlock = user.mParent;
			if (user.IsPHI)
				useBlock = user[user.IndexOf(use) + 1].Block;
			else if (useBlock == defBlock)
			{
				isLocal = true;
				return false;
			}
			if (!mManager.Dominators.Dominates(block, useBlock))
				return false;
		}
		return true;
	}

	List<MachineBasicBlock> GetSuccessors(MachineInstr inst, MachineBasicBlock block)
	{
		if (mSuccessors.TryGetValue(block, let known))
			return known;
		let result = new List<MachineBasicBlock>()..AddRange(block.mSuccessors);
		if (block == inst.mParent)
		{
			for (let child in mManager.Dominators.GetNode(block).mChildren)
			{
				if (!block.IsSuccessor(child.mBlock))
					result.Add(child.mBlock);
			}
		}
		let usesDepth = !CodeGenTuning.sSinkUsesFrequencies || block.ShouldOptimizeForSize(mManager.Frequencies);
		let frequencies = mManager.Frequencies;
		StableSort.Sort(result, scope (a, b) =>
			{
				let first = frequencies[a].mValue, second = frequencies[b].mValue;
				return (usesDepth || ((first == 0) && (second == 0))) ? mCycles.GetDepth(a) <=> mCycles.GetDepth(b) : first <=> second;
			});
		return mSuccessors[block] = result;
	}

	bool ReadsVaryingPhysReg(MachineOperand operand) => !mRegInfo.IsConstantPhysReg(operand.Reg.Physical) && !mInstrInfo.IsIgnorableUse(operand);

	bool IsProfitable(Register register, MachineInstr inst, MachineBasicBlock block, MachineBasicBlock target)
	{
		if (block == target)
			return false;
		// It is if the target does not always run after the block, or runs less often.
		if (!mManager.PostDominators.Dominates(target, block) || (mCycles.GetDepth(block) > mCycles.GetDepth(target)))
			return true;
		bool hasUse = false;
		for (let user in mRegInfo.UseInstructionsNoDebug(register))
			hasUse |= (user.mParent == target) && !user.IsPHI;
		if (!hasUse)
			return true;
		// Maybe it can move on from there.
		bool isForPHIs = false;
		let next = FindTarget(inst, target, ref isForPHIs);
		if (next != null)
			return IsProfitable(register, inst, target, next);
		// Shorter live ranges in a cycle are worth it if they do not only move the problem.
		let cycle = mCycles[block];
		if (cycle == null)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.Reg.IsPhysical)
			{
				if (operand.IsUse && ReadsVaryingPhysReg(operand))
					return false;
				continue;
			}
			if (operand.IsDef)
			{
				bool isLocal = false;
				if (!AreUsesDominated(operand.Reg, target, block, ref isForPHIs, ref isLocal))
					return false;
				continue;
			}
			let def = mRegInfo.GetVirtualDef(operand.Reg);
			if (def == null)
				continue;
			// What is live through the cycle anyway does not count.
			if ((mCycles[def.mParent] != cycle) || (def.IsPHI && cycle.IsSingleEntry(def.mParent)))
				continue;
			if (ExceedsPressureLimit(mRegInfo.GetClass(operand.Reg), target))
				return false;
		}
		return true;
	}

	/// The block to which an instruction in another one can move, or null.
	MachineBasicBlock FindTarget(MachineInstr inst, MachineBasicBlock block, ref bool isForPHIs)
	{
		MachineBasicBlock target = null;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg;
			if (register.IsPhysical)
			{
				if (operand.IsUse ? ReadsVaryingPhysReg(operand) : !operand.IsDead)
					return null;
				continue;
			}
			if (operand.IsUse)
				continue;
			if (!mInstrInfo.IsSafeToMoveRegClassDefs(mRegInfo.GetClass(register)))
				return null;
			bool isLocal = false;
			if (target != null)
			{
				// Uses of all results must be there.
				if (!AreUsesDominated(register, target, block, ref isForPHIs, ref isLocal))
					return null;
				continue;
			}
			for (let successor in GetSuccessors(inst, block))
			{
				isLocal = false;
				if (AreUsesDominated(register, successor, block, ref isForPHIs, ref isLocal))
				{
					target = successor;
					break;
				}
				if (isLocal)
					return null;
			}
			if ((target == null) || !IsProfitable(register, inst, block, target))
				return null;
		}
		if ((target == null) || (target == block) || target.mIsEHPad || target.mIsInlineAsmBrIndirectTarget || !mInstrInfo.IsSafeToSink(inst, target))
			return null;
		return target;
	}

	/// Whether a load would be moved away from the null check that it could do itself.
	bool PreventsImplicitNullCheck(MachineInstr inst)
	{
		let block = inst.mParent;
		if (block.mPredecessors.Count != 1)
			return false;
		let pred = block.mPredecessors[0];
		if (pred.mSource?.Terminator.GetMetadata((.)MDKind.MakeImplicit) == null)
			return false;
		if (!mInstrInfo.GetMemOperandWithOffset(inst, let base_, ?) || !base_.IsReg || !inst.MayLoad || inst.IsPredicable)
			return false;
		if (mInstrInfo.AnalyzeBranchPredicate(pred, let predicate))
			return false;
		return predicate.mLeft.IsReg && predicate.mRight.IsImm && (predicate.mRight.Imm == 0) && (predicate.mPredicate != .Invalid) &&
			(predicate.mLeft.Reg == base_.Reg);
	}

	// Memory

	/// Whether a load cannot move from one block to another because of what is between them.
	bool HasStoreBetween(MachineBasicBlock from, MachineBasicBlock to, MachineInstr inst)
	{
		let dominators = mManager.Dominators;
		let postDominators = mManager.PostDominators;
		if (!dominators.Dominates(from, to) || !postDominators.Dominates(to, from))
			return true;
		let pair = BlockPair(from, to);
		if (mHasBarrier.TryGetValue(pair, let isKnown))
			return isKnown;
		if (mStores.TryGetValue(pair, let known))
		{
			for (let store in known)
			{
				if (store.MayAlias(mAliases, inst, false))
					return true;
			}
			return false;
		}
		bool sawStore = false, hasAlias = false;
		let visited = scope HashSet<MachineBasicBlock>();
		let work = scope List<MachineBasicBlock>();
		// Those that always run before the target.
		let handled = scope List<MachineBasicBlock>();
		work.Add(from);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (!visited.Add(block))
				continue;
			for (int i = block.mSuccessors.Count - 1; i >= 0; i--)
				work.Add(block.mSuccessors[i]);
			if ((block == to) || (block == from) || !postDominators.Dominates(to, block))
				continue;
			handled.Add(block);
			bool isBarrier = (handled.Count > CodeGenTuning.sSinkLoadBlocks) || IsLargerThan(block, CodeGenTuning.sSinkLoadInstrsPerBlock);
			if (!isBarrier)
			{
				for (let other in block.Instructions)
				{
					if (other.IsCall || other.HasOrderedMemoryRef)
					{
						isBarrier = true;
						break;
					}
					if (!other.MayStore)
						continue;
					sawStore = true;
					hasAlias |= other.MayAlias(mAliases, inst, false);
					if (mStores.TryAdd(pair, ?, let stores))
						*stores = new .();
					(*stores).Add(other);
				}
			}
			if (!isBarrier)
				continue;
			// The same holds for ways that lead through here.
			for (let other in handled)
			{
				if (other == block)
					continue;
				if (dominators.Dominates(other, block))
					mHasBarrier[.(other, to)] = true;
				else if (dominators.Dominates(block, other))
					mHasBarrier[.(from, other)] = true;
			}
			mHasBarrier[pair] = true;
			return true;
		}
		if (!sawStore)
			mHasBarrier[pair] = false;
		return hasAlias;
	}

	static bool IsLargerThan(MachineBasicBlock block, int limit)
	{
		int count = 0;
		for (var inst = block.FirstNonDebug; inst != null; inst = MachineBasicBlock.SkipDebugForward(inst.NextBundle))
		{
			if (++count > limit)
				return true;
		}
		return false;
	}

	// Moving

	bool Sink(MachineInstr inst, ref bool sawStore)
	{
		if (!mInstrInfo.ShouldSink(inst) || !inst.IsSafeToMove(ref sawStore) || inst.IsConvergent || PreventsImplicitNullCheck(inst))
			return false;
		bool isForPHIs = false;
		let block = inst.mParent;
		let target = FindTarget(inst, block, ref isForPHIs);
		if (target == null)
			return false;
		// A dead definition in the wrong place would destroy the value.
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && operand.Reg.IsPhysical && target.IsLiveIn(operand.Reg.Physical))
				return false;
		}
		if (target.mPredecessors.Count > 1)
		{
			// Other ways to the target must not run the instruction, unless it does not matter.
			var hasStore = !inst.MayLoad || HasStoreBetween(block, target, inst);
			if (!inst.IsSafeToMove(ref hasStore) || !mManager.Dominators.Dominates(block, target) ||
				((mCycles[target] != null) && (!mCycles[target].IsReducible || (mCycles[target].Header == target))))
			{
				RequestSplit(inst, block, target, isForPHIs);
				return false;
			}
		}
		if (isForPHIs)
		{
			// There is no place for it in the target.
			RequestSplit(inst, block, target, true);
			return false;
		}
		let place = target.SkipPHIsAndLabels(target.mFirst);
		if (PrologueInterferes(target, place, inst, mRegInfo))
			return false;
		// Debug users of any register that this instruction defines
		let toSink = scope DebugUsers();
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsVirtual)
				continue;
			if (!mDebugUsers.TryGetValue(operand.Reg, let users))
				continue;
			for (let (user, isReordered) in users)
			{
				if (!isReordered)
					toSink.Add(user, operand.Reg, false);
				// This would re-order assignments. If we can't copy-propagate it, it can't be recovered.
				else if (!PropagateDebugCopy(inst, user, operand.Reg))
					user.SetDebugValueUndef();
			}
		}
		// After sinking, some debug users may not be dominated any more. If possible, copy-propagate their operands.
		if (inst.IsCopy && (mFunc.mSource.Subprogram != null))
			SalvageDebugUsersOfCopy(inst, target);
		Move(inst, target, place, toSink);
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsUse)
				mKillFlagsToClear.Add(operand.Reg);
		}
		return true;
	}

	/// Whether the instruction uses or defines what instructions that must stay at the start of a block work with. regInfo can be null.
	public static bool PrologueInterferes(MachineBasicBlock block, MachineInstr end, MachineInstr inst, MachineRegisterInfo regInfo)
	{
		let instrInfo = block.mFunc.mInstrInfo;
		let registerInfo = block.mFunc.mRegisterInfo;
		for (var other = block.FirstNonPHI; other != end; other = other.NextBundle)
		{
			if (!instrInfo.IsBasicBlockPrologue(other))
				continue;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg;
				if (operand.IsUse)
				{
					if (register.IsPhysical && (instrInfo.IsIgnorableUse(operand) || ((regInfo != null) && regInfo.IsConstantPhysReg(register.Physical))))
						continue;
					if (other.ModifiesRegister(register, registerInfo))
						return true;
					continue;
				}
				let def = other.FindDef(register, registerInfo, false, true);
				if (other.ReadsRegister(register, registerInfo) || ((def >= 0) && !other[def].IsDead))
					return true;
			}
		}
		return false;
	}

	/// Moves an instruction with the debug values that read its results.
	public static void Move(MachineInstr inst, MachineBasicBlock target, MachineInstr place, DebugUsers users)
	{
		inst.mDebugLoc = (place != null) ? DebugInfo.GetMergedLocation(inst.mDebugLoc, place.mDebugLoc) : null;
		target.Splice(place, inst.mParent, inst, inst.NextBundle);
		// The original debug values become undefined, which ends any earlier location of the variable, as we've optimised away the value at this point.
		for (let (user, registers) in users.mUsers)
		{
			target.Insert(user.Clone(), place);
			for (let register in registers)
			{
				if (user.HasDebugOperandForReg(register) && !PropagateDebugCopy(inst, user, register))
				{
					user.SetDebugValueUndef();
					break;
				}
			}
		}
	}

	/// If the instruction that moves is a copy, has a debug value read its source. Don't do this if there's any subregister weirdness involved.
	static bool PropagateDebugCopy(MachineInstr sunk, MachineInstr user, Register register)
	{
		let func = sunk.mParent.mFunc;
		if (!func.mInstrInfo.IsCopyInstr(sunk))
			return false;
		let dest = ref sunk[0];
		let source = ref sunk[1];
		// Trying to forward between physical and virtual registers is too hard. Only try virtual register copy-forwarding before register allocation, and physical
		// register copy-forwarding after it.
		let isAllocated = func.mRegInfo.NumVirtual == 0;
		if ((register.IsVirtual != source.Reg.IsVirtual) || (register.IsVirtual == isAllocated))
			return false;
		let (start, end) = user.DebugOperandRange;
		if (!isAllocated)
		{
			for (int i = start; i < end; i++)
			{
				if (user[i].IsReg && (user[i].Reg == register) && ((user[i].SubReg != source.SubReg) || (user[i].SubReg != dest.SubReg)))
					return false;
			}
		}
		// We may be sinking a debug value of a sub or super-register of this copy.
		else if (register != dest.Reg)
			return false;
		for (int i = start; i < end; i++)
		{
			if (user[i].IsReg && (user[i].Reg == register))
			{
				user[i].Reg = source.Reg;
				user[i].SubReg = source.SubReg;
			}
		}
		return true;
	}

	/// Debug values in other blocks that the target does not dominate read the source of the copy instead.
	void SalvageDebugUsersOfCopy(MachineInstr copy, MachineBasicBlock target)
	{
		let users = scope List<MachineInstr>();
		let register = copy[0].Reg;
		if (!register.IsVirtual)
			return;
		for (let user in mRegInfo.UseInstructions(register))
		{
			// If it is in the same block, it will either sink or be a use before the definition.
			if (user.IsDebugValue && (user.mParent != copy.mParent) && !mManager.Dominators.Dominates(target, user.mParent))
				users.Add(user);
		}
		for (let user in users)
		{
			let (start, end) = user.DebugOperandRange;
			for (int i = start; i < end; i++)
			{
				if (user[i].IsReg && (user[i].Reg == register))
				{
					user[i].Reg = copy[1].Reg;
					user[i].SubReg = copy[1].SubReg;
				}
			}
		}
	}
}

/// Debug values that move with an instruction, and the registers of it that they read.
class DebugUsers
{
	public List<(MachineInstr mInst, List<Register> mRegisters)> mUsers = new .() ~ delete _;

	public ~this()
	{
		for (let user in mUsers)
			delete user.mRegisters;
	}

	/// Upstream keeps a list with duplicates before register allocation, and one without after it.
	public void Add(MachineInstr inst, Register register, bool isUnique)
	{
		if (isUnique)
		{
			for (let user in mUsers)
			{
				if (user.mInst != inst)
					continue;
				user.mRegisters.Add(register);
				return;
			}
		}
		mUsers.Add((inst, new List<Register>()..Add(register)));
	}
}

/// Moves copies between physical registers to the only successor that needs them. That lets shrink wrapping do more.
class PostRAMachineSink
{
	MachineFunction mFunc;
	/// What instructions behind the current one define and read.
	LiveRegUnits mModified ~ delete _;
	LiveRegUnits mUsed ~ delete _;
	/// Successors that only the block leads to, with what is live into them.
	List<MachineBasicBlock> mTargets = new .() ~ delete _;
	/// Debug values behind the current instruction by the register units they read, with the register.
	Dictionary<MCRegUnit, List<(MachineInstr mInst, Register mRegister)>> mDebugUsers = new .() ~ DeleteDictionaryAndValues!(_);
	List<int> mUses = new .() ~ delete _;
	List<MCRegister> mDefs = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations)
			return;
		let pass = scope Self();
		pass.mFunc = func;
		pass.mModified = new .(func.mRegisterInfo);
		pass.mUsed = new .(func.mRegisterInfo);
		for (let block in func.Blocks)
			pass.ProcessBlock(block);
	}

	void ProcessBlock(MachineBasicBlock block)
	{
		mTargets.Clear();
		for (let successor in block.mSuccessors)
		{
			if (!successor.mLiveIns.IsEmpty && (successor.mPredecessors.Count == 1))
				mTargets.Add(successor);
		}
		if (mTargets.IsEmpty)
			return;
		mModified.Clear();
		mUsed.Clear();
		for (let users in mDebugUsers.Values)
			delete users;
		mDebugUsers.Clear();
		MachineInstr previous;
		for (var inst = block.LastBundle; inst != null; inst = previous)
		{
			previous = inst.PrevBundle;
			if (inst.IsDebugValue)
			{
				AddDebugUser(inst);
				continue;
			}
			if (!mFunc.mInstrInfo.ShouldPostRASink(inst) || inst.IsDebugOrPseudoInstr)
				continue;
			// Arguments and results of calls need their copies next to them.
			if (inst.IsCall)
				return;
			if (!TrySink(inst))
				LiveRegUnits.AccumulateUsedAndModified(inst, mModified, mUsed, mFunc.mRegisterInfo);
		}
	}

	/// Records a debug value, which must move if its register does.
	void AddDebugUser(MachineInstr inst)
	{
		let (start, end) = inst.DebugOperandRange;
		// If a register changes behind it, moving the copy would be rejected.
		for (int i = start; i < end; i++)
		{
			if (inst[i].IsReg && inst[i].Reg.IsPhysical && !mModified.IsAvailable(inst[i].Reg.Physical))
				return;
		}
		for (int i = start; i < end; i++)
		{
			if (!inst[i].IsReg || !inst[i].Reg.IsPhysical)
				continue;
			for (let unit in mFunc.mRegisterInfo.GetUnits(inst[i].Reg.Physical))
			{
				if (mDebugUsers.TryAdd(unit.mUnit, ?, let users))
					*users = new .();
				(*users).Add((inst, inst[i].Reg));
			}
		}
	}

	bool TrySink(MachineInstr inst)
	{
		if (!inst.IsCopy || !inst[0].IsRenamable || DependsOnLater(inst))
			return false;
		let target = FindTarget(inst.mParent);
		if (target == null)
			return false;
		let place = target.SkipPHIsAndLabels(target.mFirst);
		if (MachineSink.PrologueInterferes(target, place, inst, null))
			return false;
		let toSink = scope DebugUsers();
		for (let register in mDefs)
		{
			for (let unit in mFunc.mRegisterInfo.GetUnits(register))
			{
				if (!mDebugUsers.TryGetValue(unit.mUnit, let users))
					continue;
				for (let (user, read) in users)
					toSink.Add(user, read, true);
			}
		}
		// If the source is used behind the copy, the copy is now the last use.
		for (let i in mUses)
		{
			let register = inst[i].Reg;
			if (mUsed.IsAvailable(register.Physical))
				continue;
			for (var later = inst.NextBundle; later != null; later = later.NextBundle)
			{
				if (!later.KillsRegister(register, mFunc.mRegisterInfo))
					continue;
				later.ClearRegisterKills(register, mFunc.mRegisterInfo);
				inst[i].IsKill = true;
				break;
			}
		}
		MachineSink.Move(inst, target, place, toSink);
		for (let register in mDefs)
		{
			for (int i = target.mLiveIns.Count - 1; i >= 0; i--)
			{
				if (mFunc.mRegisterInfo.Overlap(target.mLiveIns[i].mRegister, register))
					target.mLiveIns.RemoveAt(i);
			}
		}
		for (let i in mUses)
			target.AddLiveIn(inst[i].Reg.Physical);
		target.SortUniqueLiveIns();
		return true;
	}

	/// Whether the copy cannot move to the end of the block. Otherwise collects its operands.
	bool DependsOnLater(MachineInstr inst)
	{
		mUses.Clear();
		mDefs.Clear();
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsReg || !inst[i].Reg.IsValid)
				continue;
			let register = inst[i].Reg.Physical;
			if (!mModified.IsAvailable(register) || (inst[i].IsDef && !mUsed.IsAvailable(register)))
				return true;
			if (inst[i].IsDef)
				mDefs.Add(register);
			else
				mUses.Add(i);
		}
		return false;
	}

	/// The only successor into which the results of the copy are live, or null.
	MachineBasicBlock FindTarget(MachineBasicBlock block)
	{
		MachineBasicBlock result = null;
		for (let register in mDefs)
		{
			MachineBasicBlock found = null;
			for (let successor in block.mSuccessors)
			{
				if (!IsLiveInto(successor, register) || (successor == found))
					continue;
				if ((found != null) || !mTargets.Contains(successor))
					return null;
				found = successor;
			}
			if ((found == null) || ((result != null) && (result != found)))
				return null;
			result = found;
		}
		return result;
	}

	bool IsLiveInto(MachineBasicBlock block, MCRegister register)
	{
		for (let liveIn in block.mLiveIns)
		{
			for (let part in mFunc.mRegisterInfo.GetUnits(liveIn.mRegister))
			{
				if (((part.mLanes & liveIn.mLanes) != 0) && mFunc.mRegisterInfo.HasUnit(register, part.mUnit))
					return true;
			}
		}
		return false;
	}
}
