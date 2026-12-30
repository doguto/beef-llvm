// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LoopRotationUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Turns loops that test at the top into loops that test at the bottom, by copying the header in front of the loop.
class LoopRotation
{
	public DominatorTree mTree;
	public LoopInfo mLoops;
	/// May be null.
	public ScalarEvolution mEvolution;
	public MemorySSAUpdater mMemory;
	public AssumptionCache mAssumptions;
	public TargetTransformInfo mTarget;
	public SimplifyQuery mQuery;
	public int mMaxHeaderSize = int.MaxValue;
	/// Leave the latch alone.
	public bool mRotationOnly;
	/// Rotate also if the latch leaves the loop already.
	public bool mIsUtilMode;
	public bool mPrepareForLTO;
	Loop mLoop;

	public bool Run(Loop loop)
	{
		mLoop = loop;
		let id = loop.LoopID;
		let simplified = !mRotationOnly && SimplifyLatch();
		if (!Rotate(simplified) && !simplified)
			return false;
		if (id != null)
			loop.SetLoopID(id);
		return true;
	}

	/// A header phi that is only used behind the header goes away with the rotation.
	bool IsProfitableForExitingLatch(BasicBlock exit)
	{
		for (let phi in mLoop.Header.Phis)
		{
			bool isUsedElsewhere = false;
			for (let use in phi.Uses)
				isUsedElsewhere |= ((Instruction)use.mUser).mParent != exit;
			if (!isUsedElsewhere)
				return true;
		}
		return false;
	}

	bool IsSmallEnough(BasicBlock header)
	{
		let ephemerals = CodeMetrics.GetEphemeralValues(mLoop, mAssumptions, .. scope .());
		var metrics = CodeMetrics();
		metrics.Add(header, mTarget, ephemerals, mPrepareForLTO);
		return !metrics.mCannotDuplicate && (metrics.mConvergence == .None) && (metrics.mNumInsts <= mMaxHeaderSize)
			&& (!mPrepareForLTO || (metrics.mNumInlineCandidates == 0));
	}

	bool Rotate(bool simplifiedLatch)
	{
		let loop = mLoop;
		if (loop.mBlocks.Count == 1)
			return false;
		let header = loop.Header;
		let latch = loop.Latch;
		let branch = header.Terminator;
		if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2) || !loop.IsExiting(header) || (latch == null))
			return false;
		let isSwapped = loop.Contains(branch.GetSuccessor(0));
		let exit = branch.GetSuccessor(isSwapped ? 1 : 0);
		let newHeader = branch.GetSuccessor(isSwapped ? 0 : 1);
		if (loop.IsExiting(latch) && !simplifiedLatch && !mIsUtilMode && !IsProfitableForExitingLatch(exit))
			return false;
		if (!IsSmallEnough(header))
			return false;
		let preheader = loop.Preheader;
		if ((preheader == null) || !loop.HasDedicatedExits)
			return false;

		if (mEvolution != null)
		{
			mEvolution.ForgetTopmostLoop(loop);
			mEvolution.ForgetBlockAndLoopDispositions();
		}
		BasicBlockUtils.FoldSingleEntryPhis(newHeader);

		let map = scope ValueMap();
		let clones = scope Dictionary<Value, Value>();
		for (let phi in header.Phis)
			map.Set(phi, phi.GetValueFor(preheader));
		let entry = preheader.Terminator;
		CopyHeader(header, entry, map, clones);
		CloneScopes(header, newHeader, preheader, map);

		// The copied branch leads to the same blocks.
		for (let successor in header.GetSuccessors(.. scope .()))
		{
			for (let phi in successor.Phis)
				phi.AddIncoming(phi.GetValueFor(header), preheader);
		}
		let entryRecords = entry.mDbgRecords;
		if (entryRecords != null)
			entry.mPrev.AbsorbDbgRecords(entryRecords, false);
		entry.EraseFromParent();
		let entryBranch = preheader.Terminator;

		mMemory?.UpdateForClonedBlockIntoPredecessor(header, preheader, clones);
		let inserted = scope List<PHINode>();
		RewriteUses(header, preheader, map, inserted);
		if (!inserted.IsEmpty)
			SSAUpdater.InsertDebugValuesForPhis(header, inserted);
		loop.MoveToHeader(newHeader);
		UpdateEdges(preheader, exit, newHeader, header, entryBranch);

		let condition = entryBranch.GetOperand(0) as ConstantInt;
		let isConditional = (condition == null) || (entryBranch.GetSuccessor(condition.IsNullValue ? 1 : 0) != newHeader);
		UpdateWeights(entryBranch, branch, isConditional, isSwapped);
		if (isConditional)
			SplitEdges(preheader, newHeader, exit);
		else
		{
			exit.RemovePredecessor(preheader);
			let jump = new Instruction(.Br, preheader.Context.VoidType, newHeader);
			jump.InsertBefore(entryBranch);
			jump.DebugLoc = entryBranch.DebugLoc;
			entryBranch.EraseFromParent();
			mTree.DeleteEdge(preheader, exit);
			mMemory?.RemoveEdge(preheader, exit);
		}

		let pred = header.UniquePredecessor;
		if (BasicBlockUtils.MergeBlockIntoPredecessor(header, mTree, mLoops, mMemory))
			BasicBlockUtils.RemoveRedundantDbgRecords(pred, DebugInfo.GetLinkedIDs(pred.mFunc, .. scope .()));
		return true;
	}

	/// Copies what is in the header in front of entry, the branch into the loop, or moves it there if it is invariant.
	void CopyHeader(BasicBlock header, Instruction entry, ValueMap map, Dictionary<Value, Value> clones)
	{
		int GetRecordCount(Instruction inst) => (inst.mDbgRecords != null) ? inst.mDbgRecords.Count : 0;
		let numEntryRecords = GetRecordCount(entry);
		let known = scope List<DbgRecord>();
		for (int i < numEntryRecords)
		{
			if (!entry.mDbgRecords[i].IsLabel)
				known.Add(entry.mDbgRecords[i]);
		}

		// Records like those in front of the loop are not repeated.
		void CopyRecords(Instruction from, Instruction to, int start)
		{
			let old = GetRecordCount(to);
			Cloning.CloneRecords(from, to, start);
			for (int i = GetRecordCount(to) - 1; i >= old; i--)
			{
				let record = to.mDbgRecords[i];
				map.Remap(record);
				for (let other in known)
				{
					if (!IsSameRecord(record, other))
						continue;
					record.Untrack();
					to.mDbgRecords.RemoveAt(i);
					delete record;
					break;
				}
			}
		}

		var inst = header.FirstNonPhi;
		// The first record of inst to copy. Records of hoisted instructions stay behind and pile up at the next one.
		// Those from before are copied already. -1 if there are none.
		int nextRecord = (GetRecordCount(inst) > 0) ? 0 : -1;
		let isCoroutine = header.mFunc.IsPresplitCoroutine;
		while (inst != null)
		{
			let next = inst.mNext;
			if (mLoop.HasInvariantOperands(inst) && !inst.MayReadOrWriteMemory && !inst.IsTerminator && (inst.mOpcode != .Alloca) && !isCoroutine)
			{
				if (nextRecord >= 0)
					CopyRecords(inst, entry, nextRecord);
				nextRecord = (GetRecordCount(next) > 0) ? GetRecordCount(inst) : -1;
				inst.MoveBefore(entry);
				inst = next;
				continue;
			}

			let copy = inst.Clone();
			map.AddAtom(copy.DebugLoc);
			copy.InsertBefore(entry);
			if (nextRecord >= 0)
				CopyRecords(inst, copy, nextRecord);
			nextRecord = -1;
			map.Remap(copy);
			let value = InstructionSimplify.Simplify(copy, mQuery);
			if ((value != null) && mLoops.ReplacementPreservesLCSSA(copy, value))
			{
				map.Set(inst, value);
				if (!copy.MayHaveSideEffects)
				{
					copy.EraseFromParent();
					inst = next;
					continue;
				}
			}
			else
				map.Set(inst, copy);
			if (inst.HasName)
				copy.SetName(inst.Name);
			if (let call = copy as CallBase)
			{
				if (call.IntrinsicID == .Assume)
					mAssumptions.Register(call);
			}
			clones[inst] = copy;
			inst = next;
		}
	}

	static bool IsSameRecord(DbgRecord a, DbgRecord b)
	{
		if (a.IsLabel || (a.Variable != b.Variable) || (a.Expression != b.Expression))
			return false;
		let valuesA = a.GetLocationValues(.. scope .()), valuesB = b.GetLocationValues(.. scope .());
		if (valuesA.Count != valuesB.Count)
			return false;
		for (int i < valuesA.Count)
		{
			if (valuesA[i] != valuesB[i])
				return false;
		}
		return true;
	}

	/// Scopes declared in the header now begin in the copy and inside of the loop. Each gets its own, so that accesses of
	/// different iterations are not taken for independent.
	static void CloneScopes(BasicBlock header, BasicBlock newHeader, BasicBlock preheader, ValueMap map)
	{
		let declarations = scope List<Instruction>();
		let lists = scope List<MDNode>();
		for (let inst in header.Instructions)
		{
			if (!Cloning.IsScopeDeclaration(inst))
				continue;
			declarations.Add(inst);
			lists.Add(Cloning.GetScopeList(inst));
		}
		if (declarations.IsEmpty)
			return;
		let place = newHeader.FirstNonPhi;
		for (let declaration in declarations)
			declaration.Clone().InsertBefore(place);
		var block = header;
		Cloning.CloneAndAdaptScopes(lists, .(&block, 1), "h.rot");
		let scopes = scope Dictionary<Metadata, MDNode>();
		Cloning.CloneScopes(lists, "pre.rot", scopes);
		for (var inst = (Instruction)map.Find(declarations[0]); inst != null; inst = inst.mNext)
			Cloning.AdaptScopes(inst, scopes);
	}

	/// Behind the copy there are two versions of each value from the old header. Merges them where they meet.
	void RewriteUses(BasicBlock header, BasicBlock preheader, ValueMap map, List<PHINode> inserted)
	{
		for (let phi in header.Phis)
		{
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) == preheader)
				{
					phi.RemoveIncoming(i);
					break;
				}
			}
		}
		let updater = scope SSAUpdater(inserted);
		for (let inst in header.Instructions)
		{
			if (!inst.HasUses)
				continue;
			let before = map.Find(inst);
			updater.Initialize(inst.mType, inst.Name);
			mEvolution?.ForgetValue(inst);
			updater.AddAvailableValue(header, inst);
			updater.AddAvailableValue(preheader, before);
			Use* next;
			for (var use = inst.mUseList; use != null; use = next)
			{
				next = use.mNext;
				let user = (Instruction)use.mUser;
				if (user.mOpcode != .PHI)
				{
					if (user.mParent == header)
						continue;
					if (user.mParent == preheader)
					{
						use.Set(before);
						continue;
					}
				}
				updater.RewriteUse(use);
			}
			for (let record in DebugInfo.FindUsers(inst, .. scope .()))
			{
				let block = record.mInst.mParent;
				if (block == header)
					continue;
				Value value;
				if (block == preheader)
					value = before;
				else if (updater.FindValue(block) != null)
					value = updater.GetValueInMiddleOfBlock(block);
				else
					value = PoisonValue.Get(inst.mType);
				record.ReplaceLocationValue(inst, value);
			}
		}
	}

	/// The preheader now leads to exit and newHeader instead of the old header.
	void UpdateEdges(BasicBlock preheader, BasicBlock exit, BasicBlock newHeader, BasicBlock header, Instruction entryBranch)
	{
		if (mMemory == null)
		{
			mTree.InsertEdge(preheader, exit);
			mTree.InsertEdge(preheader, newHeader);
			mTree.DeleteEdge(preheader, header);
			return;
		}
		// New edges are only understood while the old one exists, so let the block have all three for a moment.
		let context = preheader.Context;
		let selector = context.GetInt(context.Int32Type, 0);
		let all = new Instruction(.Switch, context.VoidType, selector, exit);
		all.AddCase((ConstantInt)context.GetInt(context.Int32Type, 1), newHeader);
		all.AddCase((ConstantInt)context.GetInt(context.Int32Type, 2), header);
		preheader.Unlink(entryBranch);
		preheader.Insert(all);
		let ifTrue = entryBranch.GetOperand(1), ifFalse = entryBranch.GetOperand(2);
		entryBranch.SetOperand(1, null);
		entryBranch.SetOperand(2, null);
		mTree.InsertEdge(preheader, exit);
		mTree.InsertEdge(preheader, newHeader);
		var edges = BasicBlockEdge[2](.(preheader, exit), .(preheader, newHeader));
		mMemory.InsertEdges(edges);
		all.EraseFromParent();
		entryBranch.SetOperand(1, ifTrue);
		entryBranch.SetOperand(2, ifFalse);
		preheader.Insert(entryBranch);
		mTree.DeleteEdge(preheader, header);
		mMemory.RemoveEdge(preheader, header);
	}

	/// Gives the loop a preheader and exits of its own again.
	void SplitEdges(BasicBlock preheader, BasicBlock newHeader, BasicBlock exit)
	{
		var options = CriticalEdgeOptions(mTree, mLoops, mMemory);
		options.mPreserveLCSSA = true;
		let newPreheader = CriticalEdges.Split(preheader, newHeader, options);
		newPreheader.SetName(scope $"{newHeader.Name}.lr.ph");
		for (let pred in exit.GetPredecessors(.. scope .()))
		{
			let loop = mLoops.GetLoop(pred);
			if ((loop == null) || loop.Contains(exit) || (pred.Terminator.mOpcode == .IndirectBr))
				continue;
			let split = CriticalEdges.Split(pred, exit, options);
			if (split != null)
				BasicBlockUtils.MoveBefore(split, exit);
		}
	}

	/// Distributes the weights of the old branch over the two that take its place, so that the exit and the loop are
	/// reached as often as before. How often the loop is not entered at all is a guess.
	static void UpdateWeights(Instruction entry, Instruction latch, bool isConditional, bool isSwapped)
	{
		let node = ProfData.GetBranchWeightNode(entry);
		if ((node == null) || (node != ProfData.GetBranchWeightNode(latch)))
			return;
		let weights = scope List<uint64>();
		if (!ProfData.Extract(node, weights) || (weights.Count != 2))
			return;
		// How often the loop is entered and not entered for loops with many iterations.
		const uint32 cNotEntered = 1;
		const uint32 cEntered = 127;
		var exit = (uint32)weights[isSwapped ? 1 : 0], back = (uint32)weights[isSwapped ? 0 : 1];
		uint32 entryExit = 0, latchExit, enter, latchBack;
		if ((exit > 0) && (back > 0))
		{
			if (isConditional)
			{
				if (back >= exit)
				{
					entryExit = cNotEntered;
					while (exit < cEntered + entryExit)
					{
						const uint32 cHighBit = 1U << 31;
						if (((back | exit) & cHighBit) != 0)
							break;
						back <<= 1;
						exit <<= 1;
					}
				}
				else
					entryExit = exit - back;
			}
			else if (exit > back)
				back = exit;
			latchExit = enter = exit - entryExit;
			latchBack = back - enter;
		}
		else if (exit == 0)
		{
			latchExit = 0;
			enter = (back == 0) ? 0 : 1;
			latchBack = back;
		}
		else
		{
			entryExit = latchExit = 1;
			enter = latchBack = 0;
		}
		ProfData.Set(latch, isSwapped ? uint64[2](latchBack, latchExit) : uint64[2](latchExit, latchBack));
		if (isConditional)
			ProfData.Set(entry, isSwapped ? uint64[2](enter, entryExit) : uint64[2](entryExit, enter));
	}

	/// At most one simple operation, apart from conversions.
	bool IsCheapToSpeculate(BasicBlock block)
	{
		let hasManyExits = mLoop.ExitingBlock == null;
		bool found = false;
		for (var inst = block.mFirst; inst != block.Terminator; inst = inst.mNext)
		{
			if (!ValueTracking.IsSafeToSpeculativelyExecute(inst))
				return false;
			switch (inst.mOpcode)
			{
			case .Trunc, .ZExt, .SExt: continue;
			case .GetElementPtr:
				if (!((GetElementPtrInst)inst).HasAllConstantIndices)
					return false;
			case .Add, .Sub, .And, .Or, .Xor, .Shl, .LShr, .AShr:
			default: return false;
			}
			let operand = !(inst.GetOperand(0) is Constant) ? inst.GetOperand(0) : inst.GetOperand(1);
			if ((operand is Constant) || found)
				return false;
			if (hasManyExits)
			{
				// More uses behind the loop would keep two values alive.
				for (let use in operand.Uses)
				{
					if (!mLoop.Contains(((Instruction)use.mUser).mParent))
						return false;
				}
			}
			found = true;
		}
		return true;
	}

	/// Moves the little that is in the latch into the exiting block in front of it.
	bool SimplifyLatch()
	{
		let latch = mLoop.Latch;
		if (latch == null)
			return false;
		let jump = latch.Terminator;
		if ((jump.mOpcode != .Br) || (jump.NumSuccessors != 1))
			return false;
		let preds = latch.GetPredecessors(.. scope .());
		if ((preds.Count != 1) || !mLoop.IsExiting(preds[0]) || (preds[0].Terminator.mOpcode != .Br) || !IsCheapToSpeculate(latch))
			return false;
		if (!BasicBlockUtils.HoistBlockIntoPredecessor(latch, mTree, mLoops, mMemory))
			return false;
		mEvolution?.ForgetBlockAndLoopDispositions();
		return true;
	}
}
