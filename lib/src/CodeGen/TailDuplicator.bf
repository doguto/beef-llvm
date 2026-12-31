// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/{TailDuplicator,TailDuplication}.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Copies small blocks into the ends of their predecessors, which saves jumps.
class TailDuplicator
{
	/// The most instructions in a block that is copied.
	const int cSize = 2;
	const int cIndirectBranchSize = 20;
	/// Blocks with more predecessors and at the same time more successors would lead to too many PHI operands.
	const int cMaxPredecessors = 16;
	const int cMaxSuccessors = 16;

	typealias ValueCopy = (Register mDest, Register mSource, int mSubReg);

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	bool mIsPreRegAlloc;
	/// Whether this is a part of block placement, which gives the order of blocks later.
	bool mIsLayout;
	int mMaxSize;
	/// Null without a profile.
	MachineBlockFrequencyInfo mFrequencies;

	/// Values that are now defined in several blocks, in the order in which they were found.
	List<Register> mUpdated = new .() ~ delete _;
	Dictionary<Register, List<(MachineBasicBlock mBlock, Register mValue)>> mUpdatedValues = new .() ~ DeleteDictionaryAndValues!(_);

	public this(MachineFunction func, MachineBlockFrequencyInfo frequencies, bool isPreRegAlloc, bool isLayout = false, int maxSize = 0)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mIsPreRegAlloc = isPreRegAlloc;
		mIsLayout = isLayout;
		mMaxSize = maxSize;
		mFrequencies = frequencies;
	}

	public static void RunEarly(MachineFunction func, MachinePassManager manager)
	{
		func.SetProperty(.NoPHIs, false);
		Run(func, manager, true);
	}
	public static void RunLate(MachineFunction func, MachinePassManager manager) => Run(func, manager, false);

	static void Run(MachineFunction func, MachinePassManager manager, bool isPreRegAlloc)
	{
		if (func.SkipsOptimizations)
			return;
		let duplicator = scope Self(func, manager.ProfileFrequencies, isPreRegAlloc);
		while (duplicator.DuplicateBlocks()) { }
	}

	bool DuplicateBlocks()
	{
		bool changed = false;
		var block = mFunc.FirstBlock.mNext;
		while (block != null)
		{
			let next = block.mNext;
			let isSimple = IsSimple(block);
			if (ShouldDuplicate(isSimple, block))
				changed |= DuplicateAndUpdate(isSimple, block);
			block = next;
		}
		return changed;
	}

	/// Duplicates a block and repairs PHI instructions and uses. forcedPredecessor will be in front of the block. The blocks that got copies are added to
	/// duplicated. onRemoval is called before the block is deleted.
	public bool DuplicateAndUpdate(bool isSimple, MachineBasicBlock block, MachineBasicBlock forcedPredecessor = null, List<MachineBasicBlock> duplicated = null,
		delegate void(MachineBasicBlock) onRemoval = null, List<MachineBasicBlock> candidates = null)
	{
		let successors = scope List<MachineBasicBlock>();
		for (let successor in block.mSuccessors)
		{
			if (!successors.Contains(successor))
				successors.Add(successor);
		}
		let changed = scope List<MachineBasicBlock>();
		let copies = scope List<MachineInstr>();
		if (!Duplicate(isSimple, block, forcedPredecessor, changed, copies, candidates))
			return false;

		let isDead = block.mPredecessors.IsEmpty && !block.HasAddressTaken;
		if (mIsPreRegAlloc)
			UpdateSuccessorPHIs(block, isDead, changed, successors);
		if (isDead)
		{
			onRemoval?.Invoke(block);
			while (!block.mSuccessors.IsEmpty)
				block.RemoveSuccessor(block.mSuccessors.Count - 1);
			block.Erase();
		}
		UpdateSSA();

		// Later copies of the same value may have made some of these redundant.
		for (let copy in copies)
		{
			if (!copy.IsCopy)
				continue;
			let dest = copy[0].Reg;
			let source = copy[1].Reg;
			if (mRegInfo.HasOneUseNoDebug(source) && (mRegInfo.ConstrainClass(source, mRegInfo.GetClass(dest)) != null))
			{
				mRegInfo.ReplaceRegister(dest, source);
				copy.Erase();
			}
		}
		duplicated?.AddRange(changed);
		return true;
	}

	/// Points uses at the definition that reaches them.
	void UpdateSSA()
	{
		if (mUpdated.IsEmpty)
			return;
		let updater = scope MachineSSAUpdater(mFunc);
		let uses = scope List<MachineOperand*>();
		let debugUses = scope List<MachineOperand*>();
		for (let register in mUpdated)
		{
			updater.Initialize(register);
			// The original definition is gone if the block was dead.
			let def = mRegInfo.GetVirtualDef(register);
			let defBlock = def?.mParent;
			if (def != null)
				updater.AddAvailableValue(defBlock, register);
			for (let value in mUpdatedValues[register])
				updater.AddAvailableValue(value.mBlock, value.mValue);
			uses.Clear();
			debugUses.Clear();
			for (let use in mRegInfo.Uses(register))
				(use.mParent.IsDebugValue ? debugUses : uses).Add(use);
			for (let use in uses)
			{
				if ((use.mParent.mParent != defBlock) || use.mParent.IsPHI)
					updater.RewriteUse(use);
			}
			for (let use in debugUses)
				use.Reg = updater.GetValueInMiddleOfBlock(use.mParent.mParent, true);
		}
		mUpdated.Clear();
		for (let values in mUpdatedValues.Values)
			delete values;
		mUpdatedValues.Clear();
	}

	bool IsLiveOut(Register register, MachineBasicBlock block)
	{
		for (let user in mRegInfo.UseInstructionsNoDebug(register))
		{
			if (user.mParent != block)
				return true;
		}
		return false;
	}

	/// The index of the value that a PHI has for a predecessor, or 0.
	static int GetPHISource(MachineInstr phi, MachineBasicBlock predecessor)
	{
		for (int i = 1; i < phi.NumOperands; i += 2)
		{
			if (phi[i + 1].Block == predecessor)
				return i;
		}
		return 0;
	}

	void AddUpdate(Register original, Register value, MachineBasicBlock block)
	{
		if (mUpdatedValues.TryAdd(original, ?, let values))
		{
			*values = new .();
			mUpdated.Add(original);
		}
		(*values).Add((block, value));
	}

	/// The value of a PHI in a predecessor becomes a copy.
	void ProcessPHI(MachineInstr phi, MachineBasicBlock tail, MachineBasicBlock pred, Dictionary<Register, (Register, int)> values, List<ValueCopy> copies,
		HashSet<Register> usedByPHIs, bool removes)
	{
		let dest = phi[0].Reg;
		let index = GetPHISource(phi, pred);
		let source = phi[index].Reg;
		let subReg = phi[index].SubReg;
		values.TryAdd(dest, (source, subReg));

		// Loops can need the copy.
		let copied = mRegInfo.CreateVirtual(mRegInfo.GetClass(dest));
		copies.Add((copied, source, subReg));
		if (IsLiveOut(dest, tail) || usedByPHIs.Contains(dest))
			AddUpdate(dest, copied, pred);
		if (!removes)
			return;
		phi.RemovePHIValuesFor(pred);
		if (phi.NumOperands != 1)
			return;
		if (tail.HasAddressTaken)
			phi.mDesc = mInstrInfo.Get(TargetOpcode.IMPLICIT_DEF);
		else
			phi.Erase();
	}

	void DuplicateInstruction(MachineInstr inst, MachineBasicBlock tail, MachineBasicBlock pred, Dictionary<Register, (Register, int)> values,
		HashSet<Register> usedByPHIs)
	{
		if (inst.IsCFIInstruction)
		{
			mFunc.Build(pred, null, TargetOpcode.CFI_INSTRUCTION, MachineBasicBlock.FindDebugLoc(pred.mFirst)).Add(inst[0]).mFlags = inst.mFlags;
			return;
		}
		let copy = mInstrInfo.Duplicate(pred, null, inst);
		if (!mIsPreRegAlloc)
			return;
		for (int i < copy.NumOperands)
		{
			if (!copy[i].IsReg || !copy[i].Reg.IsVirtual)
				continue;
			let register = copy[i].Reg;
			let regClass = mRegInfo.GetClass(register);
			if (copy[i].IsDef)
			{
				let added = mRegInfo.CreateVirtual(regClass);
				copy[i].Reg = added;
				values.TryAdd(register, (added, 0));
				if (IsLiveOut(register, tail) || usedByPHIs.Contains(register))
					AddUpdate(register, added, pred);
				continue;
			}
			if (!values.TryGetValue(register, let known))
				continue;
			let (value, subReg) = known;
			let valueClass = mRegInfo.GetClass(value);
			TargetRegisterClass common;
			if (subReg != 0)
			{
				common = mFunc.mRegisterInfo.GetMatchingSuperRegClass(valueClass, regClass, subReg);
				if (common != null)
					mRegInfo.SetClass(value, common);
			}
			else
				// Debug instructions do not constrain anything.
				common = copy.IsDebugInstr ? valueClass : mRegInfo.ConstrainClass(value, regClass);
			if (common != null)
			{
				copy[i].Reg = value;
				copy[i].SubReg = mFunc.mRegisterInfo.ComposeSubRegIndices(subReg, copy[i].SubReg);
			}
			else
			{
				// Later uses can have the copy as well.
				let copied = mRegInfo.CreateVirtual(regClass);
				mFunc.Build(pred, copy, TargetOpcode.COPY, copy.mDebugLoc).Def(copied).Use(value, subReg);
				values[register] = (copied, 0);
				copy[i].Reg = copied;
			}
			copy[i].IsKill = false;
		}
	}

	/// The successors have the predecessors with copies as further predecessors.
	void UpdateSuccessorPHIs(MachineBasicBlock block, bool isDead, List<MachineBasicBlock> changed, List<MachineBasicBlock> successors)
	{
		for (let successor in successors)
		{
			for (let phi in successor.PHIs)
			{
				var index = GetPHISource(phi, block);
				let register = phi[index].Reg;
				if (isDead)
				{
					// The first one can be reused.
					for (int i = phi.NumOperands - 2; i != index; i -= 2)
					{
						if (phi[i + 1].Block == block)
						{
							phi.RemoveOperand(i + 1);
							phi.RemoveOperand(i);
						}
					}
				}
				else
					index = 0;
				void AddValue(Register value, MachineBasicBlock pred, ref int place)
				{
					if (place != 0)
					{
						phi[place].Reg = value;
						phi[place + 1].Block = pred;
						place = 0;
					}
					else
						phi.Use(value).Block(pred);
				}
				if (mUpdatedValues.TryGetValue(register, let values))
				{
					// The block defines the value.
					for (let value in values)
					{
						// Can be a predecessor that only got copies for PHI instructions.
						if (value.mBlock.IsSuccessor(successor))
							AddValue(value.mValue, value.mBlock, ref index);
					}
				}
				else
				{
					// The value is live into the block.
					for (let pred in changed)
						AddValue(register, pred, ref index);
				}
				if (index != 0)
				{
					phi.RemoveOperand(index + 1);
					phi.RemoveOperand(index);
				}
			}
		}
	}

	/// Whether a block is worth copying.
	public bool ShouldDuplicate(bool isSimple, MachineBasicBlock tail)
	{
		// Other passes should have joined it with the next block.
		if ((!mIsLayout && tail.CanFallThrough) || tail.IsSuccessor(tail))
			return false;
		var maxCount = (mMaxSize == 0) ? cSize : mMaxSize;
		if (tail.ShouldOptimizeForSize(mFrequencies))
			maxCount = 1;
		// A branch that cannot be analyzed must not fall through.
		if (mInstrInfo.AnalyzeBranch(tail, ?, ?, scope .()) && tail.CanFallThrough)
			return false;
		let hasIndirectBranch = (tail.mLast != null) && tail.LastBundle.IsIndirectBranch;
		if (hasIndirectBranch)
		{
			// Copies let the processor predict the targets separately. After register allocation this is only good for computed gotos.
			if (mIsPreRegAlloc)
				maxCount = cIndirectBranchSize;
			else if (IsComputedGoto(tail))
				maxCount = Math.Max(maxCount, 10);
		}
		int count = 0, numPHIs = 0;
		for (let inst in tail.Instructions)
		{
			if ((inst.IsNotDuplicable && !inst.IsCFIInstruction) || inst.IsConvergent)
				return false;
			// Copies of returns before the epilogue is known, and of calls, are too large.
			if (mIsPreRegAlloc && (inst.IsReturn || inst.IsCall))
				return false;
			if (inst.Opcode == TargetOpcode.INLINEASM_BR)
				return false;
			if (inst.IsBundle)
				count += inst.BundleSize;
			else if (inst.IsPHI)
				numPHIs++;
			else if (!inst.IsMetaInstruction)
				count++;
			if (count > maxCount)
				return false;
		}
		if (mIsPreRegAlloc && (tail.mPredecessors.Count > cMaxPredecessors) && (tail.mSuccessors.Count > cMaxSuccessors))
		{
			if (numPHIs != 0)
				return false;
			for (let successor in tail.mSuccessors)
			{
				if (successor.mFirst?.IsPHI == true)
					return false;
			}
		}
		// PHI values that are parts of registers cannot be rewritten.
		for (let successor in tail.mSuccessors)
		{
			for (let phi in successor.PHIs)
			{
				if (phi[GetPHISource(phi, tail)].SubReg != 0)
					return false;
			}
		}
		return (hasIndirectBranch && mIsPreRegAlloc) || isSimple || !mIsPreRegAlloc || CanDuplicateIntoAll(tail);
	}

	static bool IsComputedGoto(MachineBasicBlock block)
	{
		for (let successor in block.mSuccessors)
		{
			if (!successor.IsIRBlockAddressTaken)
				return false;
		}
		return !block.mSuccessors.IsEmpty;
	}

	/// Whether the block only jumps to another one.
	public static bool IsSimple(MachineBasicBlock block)
	{
		if ((block.mSuccessors.Count != 1) || block.mPredecessors.IsEmpty)
			return false;
		let first = block.FirstNonDebug;
		return (first == null) || first.IsUnconditionalBranch;
	}

	/// Whether the predecessor goes to the block without a condition.
	bool EndsWithJump(MachineBasicBlock pred)
	{
		if (pred.mSuccessors.Count > 1)
			return false;
		let condition = scope List<MachineOperand>();
		return !mInstrInfo.AnalyzeBranch(pred, ?, ?, condition) && condition.IsEmpty;
	}

	bool CanDuplicateIntoAll(MachineBasicBlock block)
	{
		for (let pred in block.mPredecessors)
		{
			if (!EndsWithJump(pred))
				return false;
		}
		return true;
	}

	/// Whether a copy can be at the end of a predecessor.
	public bool CanDuplicate(MachineBasicBlock tail, MachineBasicBlock pred) => EndsWithJump(pred) && !tail.mIsInlineAsmBrIndirectTarget;

	static bool HaveCommonPHISuccessor(MachineBasicBlock a, MachineBasicBlock b)
	{
		for (let successor in a.mSuccessors)
		{
			if (b.IsSuccessor(successor) && (successor.mFirst?.IsPHI == true))
				return true;
		}
		return false;
	}

	/// Sends the predecessors of a block that only jumps to its successor.
	bool DuplicateSimple(MachineBasicBlock tail, List<MachineBasicBlock> changed)
	{
		bool isChanged = false;
		let target = tail.mSuccessors[0];
		let preds = scope List<MachineBasicBlock>(tail.mPredecessors.GetEnumerator());
		let condition = scope List<MachineOperand>();
		for (let pred in preds)
		{
			condition.Clear();
			if (pred.HasEHPadSuccessor || pred.MayHaveInlineAsmBr || HaveCommonPHISuccessor(pred, tail))
				continue;
			if (mInstrInfo.AnalyzeBranch(pred, var first, var second, condition))
				continue;
			isChanged = true;
			let next = pred.mNext;
			// Make the targets explicit.
			if (condition.IsEmpty)
				second = first;
			first = first ?? next;
			second = second ?? next;
			if (second == tail)
				second = target;
			if (first == tail)
				first = target;
			// And simplify them again.
			if (first == second)
			{
				condition.Clear();
				second = null;
			}
			if (second == next)
				second = null;
			if ((first == next) && (second == null))
				first = null;
			let debugLoc = pred.FindBranchDebugLoc();
			mInstrInfo.RemoveBranch(pred);
			if (!pred.IsSuccessor(target))
				pred.ReplaceSuccessor(tail, target);
			else
				pred.RemoveSuccessor(tail, true);
			if (first != null)
				mInstrInfo.InsertBranch(pred, first, second, condition, debugLoc);
			changed.Add(pred);
		}
		return isChanged;
	}

	/// Copies a block into predecessors. The new copies for the values of PHI instructions are added to copies.
	bool Duplicate(bool isSimple, MachineBasicBlock tail, MachineBasicBlock forcedPredecessor, List<MachineBasicBlock> changed, List<MachineInstr> copies,
		List<MachineBasicBlock> candidates)
	{
		if (isSimple)
			return DuplicateSimple(tail, changed);
		// In block placement a block may fall through, and its copies then need a jump.
		let updatesTerminators = tail.CanFallThrough;
		let usedByPHIs = scope HashSet<Register>();
		for (let phi in tail.PHIs)
		{
			for (int i = 1; i < phi.NumOperands; i += 2)
				usedByPHIs.Add(phi[i].Reg);
		}
		bool isChanged = false;
		let preds = scope List<MachineBasicBlock>((candidates ?? tail.mPredecessors).GetEnumerator());
		let values = scope Dictionary<Register, (Register, int)>();
		let copyInfos = scope List<ValueCopy>();
		for (let pred in preds)
		{
			if (!CanDuplicate(tail, pred))
				continue;
			// Falling through is better than a copy.
			if (!mIsLayout || (mFunc.mSource.EntryCount == null))
			{
				if ((forcedPredecessor != null) ? (forcedPredecessor == pred) : (pred.IsLayoutSuccessor(tail) && pred.CanFallThrough))
					continue;
			}
			changed.Add(pred);
			mInstrInfo.RemoveBranch(pred);
			values.Clear();
			copyInfos.Clear();
			for (let inst in tail.Instructions)
			{
				if (inst.IsPHI)
					ProcessPHI(inst, tail, pred, values, copyInfos, usedByPHIs, true);
				else
					DuplicateInstruction(inst, tail, pred, values, usedByPHIs);
			}
			AppendCopies(pred, copyInfos, copies);
			pred.RemoveSuccessor(0);
			for (int i < tail.mSuccessors.Count)
				pred.AddSuccessor(tail.mSuccessors[i], tail.GetSuccessorProbability(i));
			if (updatesTerminators)
				pred.UpdateTerminator(tail.mNext);
			isChanged = true;
		}

		// If the block is now only reached from the one in front of it, both can be joined.
		let previous = forcedPredecessor ?? tail.mPrev;
		if ((previous.SingleSuccessor == tail) && (tail.mPredecessors.Count == 1) && !tail.HasAddressTaken)
		{
			let condition = scope List<MachineOperand>();
			if (!mInstrInfo.AnalyzeBranch(previous, let first, ?, condition) && condition.IsEmpty && ((first == null) || (first == tail)))
			{
				let hasRemoved = mInstrInfo.RemoveBranch(previous) != 0;
				if (previous.FirstTerminator == null)
				{
					if (mIsPreRegAlloc)
					{
						values.Clear();
						copyInfos.Clear();
						for (let inst in tail.Instructions)
						{
							if (inst.IsPHI)
								ProcessPHI(inst, tail, previous, values, copyInfos, usedByPHIs, true);
							else
							{
								DuplicateInstruction(inst, tail, previous, values, usedByPHIs);
								inst.Erase();
							}
						}
						AppendCopies(previous, copyInfos, copies);
					}
					else
						previous.Splice(null, tail);
					previous.RemoveSuccessor(0);
					previous.TransferSuccessors(tail);
					if (updatesTerminators)
						previous.UpdateTerminator(tail.mNext);
					changed.Add(previous);
					isChanged = true;
				}
				else if (!isChanged)
					return hasRemoved;
				isChanged |= hasRemoved;
			}
		}
		if (!mIsPreRegAlloc || !isChanged)
			return isChanged;

		// The other predecessors need the values of PHI instructions as well: other blocks now have PHI instructions for them.
		for (let pred in preds)
		{
			if (changed.Contains(pred) || (pred.mSuccessors.Count != 1))
				continue;
			values.Clear();
			copyInfos.Clear();
			for (let phi in tail.PHIs)
				ProcessPHI(phi, tail, pred, values, copyInfos, usedByPHIs, false);
			AppendCopies(pred, copyInfos, copies);
		}
		return true;
	}

	void AppendCopies(MachineBasicBlock block, List<ValueCopy> infos, List<MachineInstr> copies)
	{
		let place = block.FirstTerminator;
		for (let info in infos)
			copies.Add(mFunc.Build(block, place, TargetOpcode.COPY, null).Def(info.mDest).Use(info.mSource, info.mSubReg));
	}
}
