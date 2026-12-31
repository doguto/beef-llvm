// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ShrinkWrap.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Finds blocks for the prologue and the epilogue, so that paths that need no stack frame do without them.
class ShrinkWrap
{
	readonly MachineFunction mFunc;
	readonly TargetFrameLowering mLowering;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineDominatorTree mDominators;
	readonly MachinePostDominatorTree mPostDominators;
	readonly MachineLoopInfo mLoops;
	readonly MachineBlockFrequencyInfo mFrequencies;
	RegisterClassInfo mClasses ~ delete _;
	/// The registers that the prologue will save. Null until they are needed.
	BitVector mSaved ~ delete _;
	/// The places for the prologue and the epilogue, or null.
	MachineBasicBlock mSave, mRestore;

	this(MachineFunction func, MachinePassManager manager)
	{
		mFunc = func;
		mLowering = func.mFrameLowering;
		mInstrInfo = func.mInstrInfo;
		mDominators = manager.Dominators;
		mPostDominators = manager.PostDominators;
		mLoops = manager.Loops;
		mFrequencies = manager.Frequencies;
		mClasses = new .(func);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let source = func.mSource;
		// The frame has to be there wherever a sanitizer may look at the stack.
		let isWanted = CodeGenTuning.sEnableShrinkWrap ?? (func.mFrameLowering.EnablesShrinkWrapping(func) &&
			!source.HasFnAttribute(.SanitizeAddress) && !source.HasFnAttribute(.SanitizeThread) && !source.HasFnAttribute(.SanitizeMemory) &&
			!source.HasFnAttribute(.SanitizeType) && !source.HasFnAttribute(.SanitizeHWAddress));
		if (func.SkipsOptimizations || (func.FirstBlock == null) || !isWanted)
			return;
		let wrapper = scope ShrinkWrap(func, manager);
		if (!wrapper.Run())
			return;
		ClearAndDeleteItems!(func.mFrame.mSavePoints);
		ClearAndDeleteItems!(func.mFrame.mRestorePoints);
		func.mFrame.mSavePoints.Add(new .(wrapper.mSave));
		func.mFrame.mRestorePoints.Add(new .(wrapper.mRestore));
	}

	/// Returns whether there are places that are worth it.
	bool Run()
	{
		let order = scope List<MachineBasicBlock>();
		GraphUtils.GetReversePostOrder(mFunc.FirstBlock, order);
		if (IsIrreducible(order))
			return false;
		let hasCandidate = FindCandidate(order);
		return SplitRestore(hasCandidate) || hasCandidate;
	}

	/// Whether there is a way back to a block that is not the header of a loop.
	bool IsIrreducible(List<MachineBasicBlock> order)
	{
		let visited = scope BitVector(mFunc.NumBlockIDs);
		for (let block in order)
		{
			visited.Add(block.mNumber);
			for (let successor in block.mSuccessors)
			{
				if (!visited[successor.mNumber])
					continue;
				var loop = mLoops.GetLoop(block);
				while ((loop != null) && (loop.Header != successor))
					loop = loop.Parent;
				if (loop == null)
					return true;
			}
		}
		return false;
	}

	bool IsInteresting => (mSave != null) && (mSave != mFunc.FirstBlock) && (mRestore != null);

	// What needs the frame

	static bool MayAccessStack(MachineMemOperand memory)
	{
		if (memory.Value != null)
		{
			let object = ValueTracking.GetUnderlyingObject(memory.Value);
			if (let argument = object as Argument)
				return argument.HasPassPointeeByValueCopyAttr;
			return !(object is GlobalValue);
		}
		return (memory.PseudoValue == null) || ((memory.PseudoValue.mKind != .JumpTable) && (memory.PseudoValue.mKind != .ConstantPool));
	}

	bool NeedsFrame(MachineInstr inst, bool isStackAddressUsed)
	{
		if (isStackAddressUsed && inst.MayLoadOrStore)
		{
			if (inst.IsCall || inst.HasUnmodeledSideEffects || inst.MemOperands.IsEmpty)
				return true;
			for (let memory in inst.MemOperands)
			{
				if (MayAccessStack(memory))
					return true;
			}
		}
		if (mInstrInfo.IsFrameInstr(inst))
			return true;
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg)
			{
				if (!operand.Reg.IsValid || (!operand.IsDef && !operand.ReadsReg))
					continue;
				let register = operand.Reg.Physical;
				if ((!inst.IsCall && (register == mInstrInfo.StackPointer)) || (mClasses.GetLastCalleeSavedAlias(register) != 0))
					return true;
			}
			else if (operand.IsRegMask)
			{
				if (mSaved == null)
				{
					mSaved = new .();
					mLowering.DetermineCalleeSaves(mFunc, mSaved);
				}
				for (let register in mSaved)
				{
					if (operand.Clobbers((.)register))
						return true;
				}
			}
			else if (operand.IsFrameIndex && !inst.IsDebugValue)
				return true;
		}
		return false;
	}

	bool NeedsFrame(MachineBasicBlock block, bool isStackAddressUsed)
	{
		for (let inst in block.Instructions)
		{
			if (NeedsFrame(inst, isStackAddressUsed))
				return true;
		}
		return false;
	}

	// The places

	/// Null if only the virtual exit is common to all.
	static MachineBasicBlock FindCommon(List<MachineBasicBlock> blocks, MachineDominatorTree tree)
	{
		MachineBasicBlock common = null;
		for (let block in blocks)
		{
			common = (common == null) ? block : tree.FindNearestCommonDominator(common, block);
			if (common == null)
				return null;
		}
		return common;
	}

	/// The same, but null as well if it is the given block.
	static MachineBasicBlock FindStrict(MachineBasicBlock block, List<MachineBasicBlock> blocks, MachineDominatorTree tree)
	{
		let common = FindCommon(blocks, tree);
		return (common == block) ? null : common;
	}

	void GetReachablePredecessors(MachineBasicBlock block, List<MachineBasicBlock> result)
	{
		for (let pred in block.mPredecessors)
		{
			if (mDominators.IsReachable(pred))
				result.Add(pred);
		}
	}

	/// Moves the places so that the frame is there in the block as well.
	void Include(MachineBasicBlock block)
	{
		mSave = (mSave == null) ? block : mDominators.FindNearestCommonDominator(mSave, block);
		if (mRestore == null)
			mRestore = block;
		else
			mRestore = mPostDominators.IsReachable(block) ? mPostDominators.FindNearestCommonDominator(mRestore, block) : null;
		if (mRestore == block)
		{
			// The epilogue would come in front of the terminators.
			for (var inst = block.FirstTerminator; inst != null; inst = inst.NextBundle)
			{
				if (!NeedsFrame(inst, true))
					continue;
				mRestore = FindStrict(block, block.mSuccessors, mPostDominators);
				break;
			}
		}
		while (mRestore != null)
		{
			if (!mDominators.Dominates(mSave, mRestore))
			{
				mSave = mDominators.FindNearestCommonDominator(mSave, mRestore);
				continue;
			}
			let isPostDominated = mPostDominators.Dominates(mRestore, mSave);
			if (isPostDominated && (mLoops.GetLoop(mSave) == null) && (mLoops.GetLoop(mRestore) == null))
				return;
			if (!isPostDominated)
				mRestore = mPostDominators.FindNearestCommonDominator(mRestore, mSave);
			if ((mRestore == null) || ((mLoops.GetLoop(mSave) == null) && (mLoops.GetLoop(mRestore) == null)))
				continue;
			// Out of the loop.
			if (mLoops.GetDepth(mSave) > mLoops.GetDepth(mRestore))
			{
				mSave = FindStrict(mSave, GetReachablePredecessors(mSave, .. scope .()), mDominators);
				if (mSave == null)
					return;
				continue;
			}
			var exit = mRestore;
			for (let exiting in mLoops.GetLoop(mRestore).GetExitingBlocks(.. scope .()))
			{
				exit = FindStrict(exit, exiting.mSuccessors, mPostDominators);
				if (exit == null)
					break;
			}
			mRestore = ((exit != null) && (mLoops.GetDepth(exit) < mLoops.GetDepth(mRestore))) ? exit : null;
		}
	}

	bool FindCandidate(List<MachineBasicBlock> order)
	{
		// Blocks out of which the address of something on the stack may come. All until the opposite is known.
		let usesStackAddress = scope BitVector(mFunc.NumBlockIDs);
		usesStackAddress.AddAll();
		for (let block in order)
		{
			if (block.mIsEHFuncletEntry)
				return false;
			if (block.mIsEHPad || block.mIsInlineAsmBrIndirectTarget)
			{
				Include(block);
				if (!IsInteresting)
					return false;
				continue;
			}
			bool isUsed = false;
			for (let pred in block.mPredecessors)
				isUsed |= usesStackAddress[pred.mNumber];
			if (NeedsFrame(block, isUsed))
			{
				Include(block);
				if (!IsInteresting)
					return false;
				isUsed = true;
			}
			if (!isUsed)
				usesStackAddress.Remove(block.mNumber);
		}
		if (!IsInteresting)
			return false;
		let entry = mFrequencies.Entry;
		while ((mSave != null) && (mRestore != null))
		{
			let isSaveCheap = entry >= mFrequencies[mSave];
			let isPrologue = isSaveCheap && (entry >= mFrequencies[mRestore]) && mLowering.CanUseAsPrologue(mSave);
			if (isPrologue && mLowering.CanUseAsEpilogue(mRestore))
				break;
			MachineBasicBlock block;
			if (!isPrologue)
				block = mSave = FindStrict(mSave, mSave.mPredecessors, mDominators);
			else
				block = mRestore = FindStrict(mRestore, mRestore.mSuccessors, mPostDominators);
			if (block == null)
				break;
			Include(block);
		}
		return IsInteresting;
	}

	// Splitting the block of the epilogue

	/// Paths with and without a frame may meet in the block of the epilogue. Then the epilogue gets a block of its own, for the paths with one, which
	/// allows for a later prologue. Returns whether there are new places.
	bool SplitRestore(bool hasCandidate)
	{
		var oldSave = mSave, oldRestore = mRestore;
		if (!hasCandidate)
		{
			oldSave = mFunc.FirstBlock;
			oldRestore = null;
			for (let block in mFunc.Blocks)
			{
				if (block.mIsEHFuncletEntry)
					return false;
				if (block.IsReturnBlock)
				{
					if (oldRestore != null)
						return false;
					oldRestore = block;
				}
			}
		}
		if ((oldSave == null) || (oldRestore == null) || (oldRestore == oldSave) || !mDominators.Dominates(oldSave, oldRestore) ||
			!mPostDominators.Dominates(oldRestore, oldSave))
			return false;
		for (let block in mFunc.Blocks)
		{
			if (block.mIsInlineAsmBrIndirectTarget)
				return false;
		}
		// Blocks that need the frame, and those that can be reached from them.
		let dirty = scope BitVector(mFunc.NumBlockIDs);
		let work = scope List<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
		{
			if (mDominators.IsReachable(block) && (block.mIsEHPad || NeedsFrame(block, true)))
				work.Add(block);
		}
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (dirty[block.mNumber])
				continue;
			dirty.Add(block.mNumber);
			work.AddRange(block.mSuccessors);
		}

		if (NeedsFrame(oldRestore, true))
			return false;
		let dirtyPreds = scope List<MachineBasicBlock>();
		let cleanPreds = scope List<MachineBasicBlock>();
		let condition = scope List<MachineOperand>();
		for (let pred in oldRestore.mPredecessors)
		{
			condition.Clear();
			if (mInstrInfo.AnalyzeBranch(pred, ?, ?, condition))
				return false;
			(dirty[pred.mNumber] ? dirtyPreds : cleanPreds).Add(pred);
		}
		if (cleanPreds.IsEmpty || dirtyPreds.IsEmpty)
			return false;

		var save = FindCommon(dirtyPreds, mDominators);
		while (save != null)
		{
			bool hasDirtyPred = false;
			for (let pred in save.mPredecessors)
				hasDirtyPred |= dirty[pred.mNumber];
			// The entry is sometimes said to be more frequent than a block in a loop.
			if (!hasDirtyPred && (mFrequencies.Entry >= mFrequencies[save]) && (mLoops.GetLoop(save) == null))
				break;
			let preds = GetReachablePredecessors(save, .. scope .());
			if (preds.IsEmpty)
				break;
			save = FindCommon(preds, mDominators);
		}
		if ((save == null) || (save == oldSave) || IsReachableBackwards(save, cleanPreds) || !mLowering.CanUseAsPrologue(save))
			return false;
		let restore = CreateRestore(oldRestore, dirtyPreds);
		if (!mLowering.CanUseAsEpilogue(restore))
		{
			RemoveRestore(restore, oldRestore, dirtyPreds);
			return false;
		}
		mSave = save;
		mRestore = restore;
		return true;
	}

	static bool IsReachableBackwards(MachineBasicBlock target, List<MachineBasicBlock> from)
	{
		let visited = scope HashSet<MachineBasicBlock>();
		let work = scope List<MachineBasicBlock>();
		work.AddRange(from);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (block == target)
				return true;
			if (visited.Add(block))
				work.AddRange(block.mPredecessors);
		}
		return false;
	}

	MachineBasicBlock CreateRestore(MachineBasicBlock old, List<MachineBasicBlock> preds)
	{
		let restore = mFunc.CreateBlock();
		let fallThrough = GetFallThrough(old, preds, .. scope .());
		mFunc.InsertBlock(restore, null);
		for (let liveIn in old.mLiveIns)
			restore.AddLiveIn(liveIn.mRegister);
		mInstrInfo.InsertBranch(restore, old, null, .(), null);
		Redirect(preds, old, restore, fallThrough);
		restore.AddSuccessor(old);
		return restore;
	}

	void RemoveRestore(MachineBasicBlock restore, MachineBasicBlock old, List<MachineBasicBlock> preds)
	{
		let fallThrough = GetFallThrough(restore, preds, .. scope .());
		restore.RemoveSuccessor(old);
		Redirect(preds, restore, old, fallThrough);
		restore.Erase();
	}

	static void GetFallThrough(MachineBasicBlock block, List<MachineBasicBlock> preds, List<MachineBasicBlock> result)
	{
		for (let pred in preds)
		{
			if (pred.GetFallThrough(false) == block)
				result.Add(pred);
		}
	}

	void Redirect(List<MachineBasicBlock> preds, MachineBasicBlock old, MachineBasicBlock target, List<MachineBasicBlock> fallThrough)
	{
		for (let pred in preds)
			pred.ReplaceUsesOfBlockWith(old, target);
		for (let block in fallThrough)
			UpdateTerminator(block, target);
	}

	void UpdateTerminator(MachineBasicBlock block, MachineBasicBlock target)
	{
		if (!block.IsLayoutSuccessor(target))
			mInstrInfo.InsertBranch(block, target, null, .(), block.FindBranchDebugLoc());
	}
}
