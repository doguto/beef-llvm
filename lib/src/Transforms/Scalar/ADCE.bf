// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/ADCE.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Assumes that instructions are dead until something that matters turns out to need them.
class AggressiveDeadCodeElimination
{
	class BlockInfo
	{
		public BasicBlock mBlock;
		public Instruction mTerminator;
		/// It contains live instructions.
		public bool mIsLive;
		public bool mIsUnconditional;
		public bool mHasLivePhis;
		/// The branches that decide whether control gets here have to be live.
		public bool mIsControlLive;
		/// Number in post-order from the exits backwards.
		public int mPostOrder;
	}

	IRFunction mFunc;
	PostDominatorTree mPostTree;
	Dictionary<BasicBlock, BlockInfo> mBlocks = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<Instruction> mLive = new .() ~ delete _;
	/// Live instructions of which the operands have not been looked at yet.
	List<Instruction> mWorklist = new .() ~ delete _;
	/// Scopes and locations of live instructions, with those around them.
	HashSet<MDNode> mLiveScopes = new .() ~ delete _;
	/// Blocks that need the branches they depend on.
	List<BlockInfo> mNewControlLive = new .() ~ delete _;
	/// For each block the blocks whose branches decide whether control gets there.
	Dictionary<BasicBlock, List<BlockInfo>> mControlDependences = new .() ~ DeleteDictionaryAndValues!(_);
	public bool mChangedControlFlow;

	public this(IRFunction func, PostDominatorTree postTree)
	{
		mFunc = func;
		mPostTree = postTree;
	}

	public bool Run()
	{
		Initialize();
		repeat
		{
			while (!mWorklist.IsEmpty)
			{
				let inst = mWorklist.PopBack();
				for (let use in inst.OperandUses)
				{
					if (let source = use.mValue as Instruction)
						MarkLive(source);
				}
				if (let phi = inst as PHINode)
					MarkPhiLive(phi);
			}
			// Now that data flow is settled, the branches that decide whether live instructions run are live too.
			while (!mNewControlLive.IsEmpty)
			{
				if (!mControlDependences.TryGetValue(mNewControlLive.PopBack().mBlock, let sources))
					continue;
				for (let source in sources)
					MarkLive(source.mTerminator);
			}
		}
		while (!mWorklist.IsEmpty);
		return RemoveDeadInstructions();
	}

	void Initialize()
	{
		for (let block in mFunc.Blocks)
		{
			let end = block.Terminator;
			mBlocks[block] = new .() { mBlock = block, mTerminator = end, mIsUnconditional = (end.mOpcode == .Br) && (end.NumSuccessors == 1) };
		}
		ComputeControlDependences();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (IsAlwaysLive(inst))
					MarkLive(inst);
			}
		}
		MarkLoopsLive();
		// Blocks from which no path leads to a return.
		let subtree = scope List<DomNode>();
		for (let child in mPostTree.mRootNode.mChildren)
		{
			if (child.mBlock.Terminator.mOpcode != .Ret)
				subtree.Add(child);
		}
		while (!subtree.IsEmpty)
		{
			let node = subtree.PopBack();
			MarkLive(node.mBlock.Terminator);
			subtree.AddRange(node.mChildren);
		}
		let entry = mBlocks[mFunc.mFirst];
		entry.mIsLive = true;
		if (entry.mIsUnconditional)
			MarkLive(entry.mTerminator);
	}

	/// A block depends on a branch when one way leads there for certain and another may not.
	void ComputeControlDependences()
	{
		for (let block in mFunc.Blocks)
		{
			let successors = block.GetSuccessors(.. scope .());
			if (successors.Count < 2)
				continue;
			let node = mPostTree.GetNode(block);
			let info = mBlocks[block];
			for (let successor in successors)
			{
				for (var at = mPostTree.GetNode(successor); (at != null) && (at.mBlock != null) && (at != node?.mIDom); at = at.mIDom)
				{
					if (mControlDependences.TryAdd(at.mBlock, ?, var sources))
						*sources = new .();
					if ((*sources).IsEmpty || ((*sources).Back != info))
						(*sources).Add(info);
				}
			}
		}
	}

	/// A loop without effects might still not end, so the branch back stays.
	void MarkLoopsLive()
	{
		let onStack = scope Dictionary<BasicBlock, bool>();
		let stack = scope List<(BasicBlock mBlock, List<BasicBlock> mSuccessors, int mNext)>();
		defer { for (let entry in stack) delete entry.mSuccessors; }
		void Enter(BasicBlock block)
		{
			onStack[block] = true;
			let successors = block.GetSuccessors(.. new .());
			stack.Add((block, successors, 0));
			if (mLive.Contains(block.Terminator))
				return;
			for (let successor in successors)
			{
				if (onStack.TryGetValue(successor, let isActive) && isActive)
				{
					MarkLive(block.Terminator);
					break;
				}
			}
		}
		Enter(mFunc.mFirst);
		while (!stack.IsEmpty)
		{
			let top = &stack.Back;
			if (top.mNext == top.mSuccessors.Count)
			{
				onStack[top.mBlock] = false;
				delete top.mSuccessors;
				stack.PopBack();
				continue;
			}
			let next = top.mSuccessors[top.mNext++];
			if (!onStack.ContainsKey(next))
				Enter(next);
		}
	}

	static bool IsAlwaysLive(Instruction inst)
	{
		if (inst.IsEHPad || inst.MayHaveSideEffects)
		{
			// Counting the values of a constant is pointless.
			let call = inst as CallBase;
			return (call == null) || (inst.mOpcode != .Call) || (call.CalledFunction == null) ||
				(call.CalledFunction.Name != "__llvm_profile_instrument_target") || !(call.GetOperand(0) is Constant);
		}
		return inst.IsTerminator && (inst.mOpcode != .Br) && (inst.mOpcode != .Switch);
	}

	void MarkLive(Instruction inst)
	{
		if (!mLive.Add(inst))
			return;
		mWorklist.Add(inst);
		CollectLiveScopes(inst.DebugLoc);
		let info = mBlocks[inst.mParent];
		if ((info.mTerminator == inst) && !info.mIsUnconditional)
		{
			// The edges stay, so the destinations do as well.
			for (let successor in inst.mParent.GetSuccessors(.. scope .()))
				MarkLive(mBlocks[successor]);
		}
		MarkLive(info);
	}

	void MarkLive(BlockInfo info)
	{
		if (info.mIsLive)
			return;
		info.mIsLive = true;
		MarkControlLive(info);
		if (info.mIsUnconditional)
			MarkLive(info.mTerminator);
	}

	void MarkControlLive(BlockInfo info)
	{
		if (info.mIsControlLive)
			return;
		info.mIsControlLive = true;
		mNewControlLive.Add(info);
	}

	/// The value depends on the way control took.
	void MarkPhiLive(PHINode phi)
	{
		let info = mBlocks[phi.mParent];
		if (info.mHasLivePhis)
			return;
		info.mHasLivePhis = true;
		for (int i < phi.NumIncoming)
			MarkControlLive(mBlocks[phi.GetIncomingBlock(i)]);
	}

	void CollectLiveScopes(MDNode location)
	{
		for (var at = location; (at != null) && mLiveScopes.Add(at); at = DebugInfo.GetNode(at, "inlinedAt"))
		{
			for (var scopeNode = DebugInfo.GetNode(at, "scope"); (scopeNode != null) && mLiveScopes.Add(scopeNode); )
			{
				if (DebugInfo.IsKind(scopeNode, "DISubprogram"))
					break;
				scopeNode = DebugInfo.GetNode(scopeNode, "scope");
			}
		}
	}

	bool RemoveDeadInstructions()
	{
		UpdateDeadRegions();
		bool droppedRecords = false;
		// Stores and allocations that debug records are linked to.
		let linked = scope HashSet<MDNode>();
		DebugInfo.GetLinkedIDs(mFunc, linked);
		let dead = scope List<Instruction>();
		for (var block = mFunc.mLast; block != null; block = block.mPrev)
		{
			for (var inst = block.mLast; inst != null; inst = inst.mPrev)
			{
				if (inst.mDbgRecords != null)
				{
					for (let record in scope List<DbgRecord>(inst.mDbgRecords.GetEnumerator()))
					{
						if ((record.IsAssign && linked.Contains(record.AssignID)) || mLiveScopes.Contains(DebugInfo.GetNode(record.DebugLoc, "scope")))
							continue;
						record.EraseFromParent();
						droppedRecords = true;
					}
				}
				if (mLive.Contains(inst))
					continue;
				dead.Add(inst);
				Local.SalvageDebugInfo(inst);
			}
		}
		for (let inst in dead)
			inst.DropAllReferences();
		for (let inst in dead)
			inst.EraseFromParent();
		return mChangedControlFlow || !dead.IsEmpty || droppedRecords;
	}

	/// Replaces branches that decide nothing by jumps to the successor closest to the end of the function.
	void UpdateDeadRegions()
	{
		bool hasOrder = false;
		for (let block in mFunc.Blocks)
		{
			let info = mBlocks[block];
			if (mLive.Contains(info.mTerminator))
				continue;
			if (info.mIsUnconditional)
			{
				mLive.Add(info.mTerminator);
				continue;
			}
			if (!hasOrder)
			{
				ComputeReversePostOrder();
				hasOrder = true;
			}
			let successors = block.GetSuccessors(.. scope .());
			BlockInfo preferred = null;
			for (let successor in successors)
			{
				let candidate = mBlocks[successor];
				if ((preferred == null) || (preferred.mPostOrder < candidate.mPostOrder))
					preferred = candidate;
			}
			bool isFirst = true;
			for (let successor in successors)
			{
				if (isFirst && (successor == preferred.mBlock))
					isFirst = false;
				else
					successor.RemovePredecessor(block, true);
			}
			let end = info.mTerminator;
			CollectLiveScopes(end.DebugLoc);
			let jump = scope FoldingBuilder(end).Br(preferred.mBlock);
			jump.DebugLoc = end.DebugLoc;
			mLive.Add(jump);
			info.mTerminator = jump;
			end.EraseFromParent();
			mChangedControlFlow = true;
		}
	}

	/// Leaves out blocks from which no exit can be reached. All branches there are live.
	void ComputeReversePostOrder()
	{
		let visited = scope HashSet<BasicBlock>();
		let stack = scope List<(BasicBlock mBlock, List<BasicBlock> mPreds, int mNext)>();
		int number = 0;
		for (let exit in mFunc.Blocks)
		{
			if ((exit.Terminator.NumSuccessors != 0) || !visited.Add(exit))
				continue;
			stack.Add((exit, exit.GetPredecessors(.. new .()), 0));
			while (!stack.IsEmpty)
			{
				let top = &stack.Back;
				if (top.mNext == top.mPreds.Count)
				{
					mBlocks[top.mBlock].mPostOrder = number++;
					delete top.mPreds;
					stack.PopBack();
					continue;
				}
				let next = top.mPreds[top.mNext++];
				if (visited.Add(next))
					stack.Add((next, next.GetPredecessors(.. new .()), 0));
			}
		}
	}
}

/// adce
class ADCEPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let elimination = scope AggressiveDeadCodeElimination(func, analyses.Get<PostDominatorTree>(func));
		if (!elimination.Run())
			return .All();
		return elimination.mChangedControlFlow ? .None() : .CFG();
	}
}
