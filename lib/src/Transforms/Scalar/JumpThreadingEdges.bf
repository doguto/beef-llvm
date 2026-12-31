// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/JumpThreading.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// The changes of the graph.
extension JumpThreadingPass
{
	static bool HasIndirectBranch(BasicBlock block) => block.Terminator.mOpcode == .IndirectBr;

	/// Lets predecessors for which the condition of the terminator is known skip the block.
	bool ProcessThreadableEdges(Value condition, BasicBlock block, bool wantAddress, Instruction context)
	{
		if (mLoopHeaders.Contains(block))
			return false;
		let known = scope KnownValues();
		if (!ComputeKnownInPreds(condition, block, known, wantAddress, context))
			return MaybeThreadThroughTwoBlocks(block, condition);

		let end = block.Terminator;
		let seen = scope HashSet<BasicBlock>();
		// The destination is null for undefined values, which may go anywhere.
		let destinations = scope List<(BasicBlock pred, BasicBlock dest)>();
		BasicBlock onlyDest = null;
		Constant onlyValue = null;
		bool hasManyDests = false, hasManyValues = false;
		for (let (value, pred) in known)
		{
			if (!seen.Add(pred))
				continue;
			BasicBlock dest;
			if (value is UndefValue)
				dest = null;
			else if (end.mOpcode == .Br)
				dest = end.GetSuccessor(((ConstantInt)value).mValue.IsZero ? 1 : 0);
			else if (end.mOpcode == .Switch)
			{
				let index = end.FindCaseValue((ConstantInt)value);
				dest = (index < 0) ? end.SwitchDefault : end.GetCaseBlock(index);
			}
			else
				dest = ((BlockAddress)value).Block;
			if (destinations.IsEmpty)
			{
				onlyDest = dest;
				onlyValue = value;
				hasManyDests = false;
				hasManyValues = false;
			}
			else
			{
				hasManyDests |= onlyDest != dest;
				hasManyValues |= onlyValue != value;
			}
			// An edge of an indirect branch cannot be redirected.
			if (!HasIndirectBranch(pred))
				destinations.Add((pred, dest));
		}
		if (destinations.IsEmpty)
			return false;

		if (!hasManyDests && (onlyDest != null) && (block.GetPredecessors(.. scope .()).Count == destinations.Count))
		{
			bool isKept = false;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if ((successor == onlyDest) && !isKept)
					isKept = true;
				else
					successor.RemovePredecessor(block);
			}
			let successors = block.GetSuccessors(.. scope .());
			ReplaceTerminator(end, onlyDest);
			DeleteEdges(block, successors);
			GetProbabilities()?.EraseBlock(block);
			if (let inst = condition as Instruction)
			{
				if (!inst.HasUses && !inst.MayHaveSideEffects)
					inst.EraseFromParent();
				else if (!hasManyValues && (onlyValue != null))
					ReplaceFoldableUses(inst, onlyValue, block);
			}
			return true;
		}

		var popular = onlyDest;
		if (hasManyDests)
		{
			destinations.RemoveAll(scope (entry) => (entry.dest != null) && mLoopHeaders.Contains(entry.dest));
			if (destinations.IsEmpty)
				return false;
			popular = FindMostPopularDest(block, destinations);
		}
		let preds = scope List<BasicBlock>();
		for (let (pred, dest) in destinations)
		{
			if (dest != popular)
				continue;
			for (let successor in pred.GetSuccessors(.. scope .()))
			{
				if (successor == block)
					preds.Add(pred);
			}
		}
		if (popular == null)
			popular = end.GetSuccessor(GetBestSuccessorForUndef(block));
		return TryThreadEdge(block, preds, popular);
	}

	/// The first one wins among equals.
	static BasicBlock FindMostPopularDest(BasicBlock block, List<(BasicBlock pred, BasicBlock dest)> destinations)
	{
		BasicBlock best = null;
		int most = 0;
		let candidates = scope List<BasicBlock>()..Add(null);
		block.GetSuccessors(candidates);
		for (let candidate in candidates)
		{
			// Undefined values do not count.
			int count = 0;
			for (let entry in destinations)
				count += ((entry.dest == candidate) && (candidate != null)) ? 1 : 0;
			if (count > most)
			{
				best = candidate;
				most = count;
			}
		}
		return best;
	}

	/// Copies a block with a branch on a phi node into a predecessor.
	bool ProcessBranchOnPhi(PHINode phi)
	{
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			let end = pred.Terminator;
			if ((end.mOpcode == .Br) && !end.IsConditional && DuplicateIntoPred(phi.mParent, scope BasicBlock[](pred)))
				return true;
		}
		return false;
	}

	/// A branch on x ^ y where one of them is known for some predecessors.
	bool ProcessBranchOnXor(Instruction xor)
	{
		let block = xor.mParent;
		if ((xor.GetOperand(0) is ConstantInt) || (xor.GetOperand(1) is ConstantInt) || !(block.mFirst is PHINode) || block.FirstNonPhi.IsEHPad)
			return false;
		let known = scope KnownValues();
		int side = 0;
		if (!ComputeKnownInPreds(xor.GetOperand(0), block, known, false, xor))
		{
			side = 1;
			if (!ComputeKnownInPreds(xor.GetOperand(1), block, known, false, xor))
				return false;
		}
		int trueCount = 0, falseCount = 0;
		for (let entry in known)
		{
			if (entry.value is UndefValue)
				continue;
			if (((ConstantInt)entry.value).mValue.IsZero)
				falseCount++;
			else
				trueCount++;
		}
		Constant split = null;
		if (trueCount > falseCount)
			split = block.Context.GetBool(true);
		else if ((trueCount != 0) || (falseCount != 0))
			split = block.Context.GetBool(false);
		let preds = scope List<BasicBlock>();
		for (let entry in known)
		{
			if ((entry.value == split) || (entry.value is UndefValue))
				preds.Add(entry.pred);
		}
		if (preds.Count == ((PHINode)block.mFirst).NumIncoming)
		{
			// It is the same for all of them.
			let other = xor.GetOperand(1 - side);
			if (split == null)
			{
				xor.ReplaceAllUsesWith(UndefValue.Get(xor.mType));
				xor.EraseFromParent();
			}
			else if (split.IsNullValue && (xor != other))
			{
				xor.ReplaceAllUsesWith(other);
				xor.EraseFromParent();
			}
			else
				xor.SetOperand(side, split);
			return true;
		}
		for (let pred in preds)
		{
			if (HasIndirectBranch(pred))
				return false;
		}
		return DuplicateIntoPred(block, preds);
	}

	// Copies

	/// newPred goes to block with the same values as oldPred, or the copies of them.
	static void AddPhiEntries(BasicBlock block, BasicBlock oldPred, BasicBlock newPred, ValueMap map)
	{
		for (let phi in block.Phis)
			phi.AddIncoming(map.Map(phi.GetValueFor(oldPred)), newPred);
	}

	static void RemapOperands(Instruction inst, ValueMap map)
	{
		for (int i < inst.NumOperands)
		{
			if ((inst.GetOperand(i) is Instruction) && (let value = map.Find(inst.GetOperand(i))))
				inst.SetOperand(i, value);
		}
	}

	static void RemapRecords(Instruction inst, ValueMap map)
	{
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
			map.Remap(record);
	}

	/// Lets uses of instructions in block outside of it refer to the copies in newBlock where these reach them.
	void UpdateSSA(BasicBlock block, BasicBlock newBlock, ValueMap map)
	{
		let updater = scope SSAUpdater();
		let uses = scope List<Use*>();
		for (let inst in block.Instructions)
		{
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (let phi = user as PHINode)
				{
					if (phi.GetIncomingBlock(use) == block)
						continue;
				}
				else if (user.mParent == block)
					continue;
				uses.Add(use);
			}
			bool hasRecords = false;
			if (inst.mHasMetadata)
			{
				for (let record in DebugInfo.FindUsers(inst, .. scope .()))
					hasRecords |= record.IsValue && (record.mInst.mParent != block);
			}
			if (uses.IsEmpty && !hasRecords)
				continue;
			updater.Initialize(inst.mType, inst.Name);
			updater.AddAvailableValue(block, inst);
			updater.AddAvailableValue(newBlock, map.Find(inst));
			while (!uses.IsEmpty)
				updater.RewriteUse(uses.PopBack());
			if (hasRecords)
				updater.UpdateDebugValues(inst);
		}
	}

	static void RemapAtoms(Instruction first, Instruction end, ValueMap map)
	{
		for (var inst = first; inst != end; inst = inst.mNext)
			map.RemapAtom(inst);
	}

	/// Appends copies of the instructions of a block up to end, which may be null, to newBlock, which is reached from pred.
	void CloneInstructions(BasicBlock block, Instruction end, BasicBlock newBlock, BasicBlock pred, ValueMap map)
	{
		let symbols = mFunc.mSymbols;
		for (let phi in block.Phis)
		{
			let copy = new PHINode(phi.mType, 1);
			newBlock.Insert(copy);
			if (phi.HasName)
				symbols.SetName(copy, scope $"{phi.Name}");
			copy.AddIncoming(phi.GetValueFor(pred), pred);
			map.Set(phi, copy);
			map.AddAtom(phi.DebugLoc);
		}
		let scopeLists = scope List<MDNode>();
		for (var inst = block.FirstNonPhi; inst != end; inst = inst.mNext)
		{
			if (Cloning.IsScopeDeclaration(inst))
				scopeLists.Add(Cloning.GetScopeList(inst));
		}
		let scopes = scope Dictionary<Metadata, MDNode>();
		Cloning.CloneScopes(scopeLists, "thread", scopes);
		for (var inst = block.FirstNonPhi; inst != end; inst = inst.mNext)
		{
			let copy = inst.Clone();
			newBlock.Insert(copy);
			if (inst.HasName)
				symbols.SetName(copy, scope $"{inst.Name}");
			map.Set(inst, copy);
			if (!scopeLists.IsEmpty)
				Cloning.AdaptScopes(copy, scopes);
			Cloning.CloneRecords(inst, copy);
			RemapRecords(copy, map);
			map.AddAtom(copy.DebugLoc);
			RemapOperands(copy, map);
		}
	}

	/// Points all edges from pred to block at newBlock.
	static void RedirectEdges(BasicBlock pred, BasicBlock block, BasicBlock newBlock)
	{
		let end = pred.Terminator;
		for (int i < end.NumSuccessors)
		{
			if (end.GetSuccessor(i) != block)
				continue;
			block.RemovePredecessor(pred);
			end.SetSuccessor(i, newBlock);
		}
	}

	BasicBlock AddThreadBlock(BasicBlock block, BasicBlock after)
	{
		let result = new BasicBlock(block.Context);
		mFunc.Insert(result, after.mNext);
		mFunc.mSymbols.SetName(result, scope $"{block.Name}.thread");
		return result;
	}

	static BlockFrequency Scale(BlockFrequency frequency, BranchProbability probability) => .(probability.Scale(frequency.mValue));

	// Two blocks

	/// block and its only predecessor may both have to be copied to thread a jump.
	bool MaybeThreadThroughTwoBlocks(BasicBlock block, Value condition)
	{
		let branch = block.Terminator;
		if (branch.mOpcode != .Br)
			return false;
		let pred = block.SinglePredecessor;
		if ((pred == null) || !pred.Terminator.IsConditional || (pred.SinglePredecessor != null))
			return false;
		if (pred.GetSuccessors(.. scope .()).Contains(pred) || mLoopHeaders.Contains(pred) || pred.FirstNonPhi.IsEHPad)
			return false;
		int zeroCount = 0, oneCount = 0;
		BasicBlock zeroPred = null, onePred = null;
		for (let predPred in pred.GetPredecessors(.. scope .()))
		{
			if (HasIndirectBranch(predPred))
				continue;
			let constant = EvaluateOnPredEdge(block, predPred, condition, scope .()) as ConstantInt;
			if (constant == null)
				continue;
			if (constant.mValue.IsZero)
			{
				zeroCount++;
				zeroPred = predPred;
			}
			else if (constant.mValue.IsOne)
			{
				oneCount++;
				onePred = predPred;
			}
		}
		BasicBlock from;
		if (zeroCount == 1)
			from = zeroPred;
		else if (oneCount == 1)
			from = onePred;
		else
			return false;
		let dest = branch.GetSuccessor((from == zeroPred) ? 1 : 0);
		if ((dest == block) || mLoopHeaders.Contains(block) || mLoopHeaders.Contains(dest))
			return false;
		let cost = GetDuplicationCost(block, branch), predCost = GetDuplicationCost(pred, pred.Terminator);
		if ((cost > mThreshold) || (predCost > mThreshold) || (cost + predCost > mThreshold))
			return false;
		ThreadThroughTwoBlocks(from, pred, block, dest);
		return true;
	}

	void ThreadThroughTwoBlocks(BasicBlock from, BasicBlock pred, BasicBlock block, BasicBlock dest)
	{
		let frequencies = GetFrequencies(HasProfile(block));
		let probabilities = GetProbabilities(frequencies != null);
		let predBranch = pred.Terminator;
		let newBlock = AddThreadBlock(pred, pred);
		if (frequencies != null)
			frequencies[newBlock] = Scale(frequencies[from], probabilities.GetEdgeProbability(from, pred));
		let map = scope ValueMap();
		CloneInstructions(pred, null, newBlock, from, map);
		probabilities?.CopyEdgeProbabilities(pred, newBlock);
		RedirectEdges(from, pred, newBlock);
		AddPhiEntries(predBranch.GetSuccessor(0), pred, newBlock, map);
		AddPhiEntries(predBranch.GetSuccessor(1), pred, newBlock, map);
		mUpdater.ApplyUpdatesPermissive(scope CFGUpdate[](.Insert(newBlock, predBranch.GetSuccessor(0)), .Insert(newBlock, predBranch.GetSuccessor(1)),
			.Insert(from, newBlock), .Delete(from, pred)));
		RemapAtoms(newBlock.mFirst, null, map);
		UpdateSSA(pred, newBlock, map);
		// The copy may be simple now, and the original too, as it has one predecessor less.
		Local.SimplifyInstructionsInBlock(newBlock, mLibrary);
		Local.SimplifyInstructionsInBlock(pred, mLibrary);
		ThreadEdge(block, scope BasicBlock[](newBlock), dest);
	}

	// One block

	bool TryThreadEdge(BasicBlock block, Span<BasicBlock> preds, BasicBlock dest)
	{
		if ((dest == block) || mLoopHeaders.Contains(block) || mLoopHeaders.Contains(dest) ||
			(GetDuplicationCost(block, block.Terminator) > mThreshold))
			return false;
		ThreadEdge(block, preds, dest);
		return true;
	}

	/// Lets preds go to dest through a copy of block.
	void ThreadEdge(BasicBlock block, Span<BasicBlock> preds, BasicBlock dest)
	{
		let hasProfile = HasProfile(block);
		let frequencies = GetFrequencies(hasProfile);
		let probabilities = GetProbabilities(frequencies != null);
		let pred = (preds.Length == 1) ? preds[0] : SplitPreds(block, preds, ".thr_comm");
		mValues.ThreadEdge(block, dest);
		let newBlock = AddThreadBlock(block, pred);
		if (frequencies != null)
			frequencies[newBlock] = Scale(frequencies[pred], probabilities.GetEdgeProbability(pred, block));
		let map = scope ValueMap();
		let end = block.Terminator;
		CloneInstructions(block, end, newBlock, pred, map);
		let jump = new Instruction(.Br, mFunc.Context.VoidType, dest);
		newBlock.Insert(jump);
		jump.DebugLoc = end.DebugLoc;
		Cloning.CloneRecords(end, jump);
		RemapRecords(jump, map);
		AddPhiEntries(dest, block, newBlock, map);
		RedirectEdges(pred, block, newBlock);
		mUpdater.ApplyUpdatesPermissive(scope CFGUpdate[](.Insert(newBlock, dest), .Insert(pred, newBlock), .Delete(pred, block)));
		RemapAtoms(newBlock.mFirst, null, map);
		UpdateSSA(block, newBlock, map);
		Local.SimplifyInstructionsInBlock(newBlock, mLibrary);
		if (frequencies != null)
			UpdateWeights(block, newBlock, dest, frequencies, probabilities, hasProfile);
	}

	/// Puts a block in front of block for the predecessors.
	BasicBlock SplitPreds(BasicBlock block, Span<BasicBlock> preds, StringView suffix)
	{
		let frequencies = GetFrequencies();
		let edges = scope Dictionary<BasicBlock, uint64>();
		if (frequencies != null)
		{
			let probabilities = GetProbabilities(true);
			for (let pred in preds)
				edges.TryAdd(pred, Scale(frequencies[pred], probabilities.GetEdgeProbability(pred, block)).mValue);
		}
		// In front of a landing pad there are two new blocks.
		let old = scope HashSet<BasicBlock>();
		for (let pred in block.GetPredecessors(.. scope .()))
			old.Add(pred);
		let result = BasicBlockUtils.SplitBlockPredecessors(block, preds, suffix);
		let newBlocks = scope List<BasicBlock>()..Add(result);
		for (let newBlock in block.GetPredecessors(.. scope .()))
		{
			if (!old.Contains(newBlock) && (newBlock != result))
				newBlocks.Add(newBlock);
		}
		let updates = scope List<CFGUpdate>();
		for (let newBlock in newBlocks)
		{
			updates.Add(.Insert(newBlock, block));
			var sum = BlockFrequency(0);
			for (let pred in newBlock.GetPredecessors(.. scope .()))
			{
				updates.Add(.Delete(pred, block));
				updates.Add(.Insert(pred, newBlock));
				sum = sum + BlockFrequency(edges.TryGetValue(pred, let edge) ? edge : 0);
			}
			if (frequencies != null)
				frequencies[newBlock] = sum;
		}
		mUpdater.ApplyUpdatesPermissive(updates);
		return result;
	}

	/// newBlock took over part of what went from block to dest.
	static void UpdateWeights(BasicBlock block, BasicBlock newBlock, BasicBlock dest, BlockFrequencyInfo frequencies, BranchProbabilityInfo probabilities,
		bool hasProfile)
	{
		let oldFrequency = frequencies[block], newFrequency = frequencies[newBlock];
		frequencies[block] = oldFrequency - newFrequency;
		let edges = scope List<uint64>();
		uint64 max = 0;
		let successors = block.GetSuccessors(.. scope .());
		for (int i < successors.Count)
		{
			var edge = Scale(oldFrequency, probabilities.GetEdgeProbability(block, i));
			if (successors[i] == dest)
				edge = edge - newFrequency;
			edges.Add(edge.mValue);
			max = Math.Max(max, edge.mValue);
		}
		let result = scope List<BranchProbability>();
		for (let edge in edges)
			result.Add((max == 0) ? .Get(1, (.)edges.Count) : .Get(edge, max));
		if (max != 0)
			BranchProbability.Normalize(result);
		probabilities.SetEdgeProbabilities(block, result);
		if ((result.Count >= 2) && hasProfile)
		{
			let weights = scope List<uint64>();
			for (let probability in result)
				weights.Add(probability.Numerator);
			let end = block.Terminator;
			ProfData.Set(end, weights, ProfData.HasOrigin(end.GetMetadata((.)MDKind.Prof)));
		}
	}

	/// Copies block, which ends in a conditional branch, to the end of the predecessors.
	bool DuplicateIntoPred(BasicBlock block, Span<BasicBlock> preds)
	{
		if (mLoopHeaders.Contains(block) || (GetDuplicationCost(block, block.Terminator) > mThreshold))
			return false;
		var pred = (preds.Length == 1) ? preds[0] : SplitPreds(block, preds, ".thr_comm");
		let updates = scope List<CFGUpdate>()..Add(.Delete(pred, block));
		var jump = pred.Terminator;
		if ((jump.mOpcode != .Br) || jump.IsConditional)
		{
			let oldPred = pred;
			pred = BasicBlockUtils.SplitEdge(pred, block);
			updates.Add(.Insert(oldPred, pred));
			updates.Add(.Insert(pred, block));
			updates.Add(.Delete(oldPred, block));
			jump = pred.Terminator;
		}
		let map = scope ValueMap();
		for (let phi in block.Phis)
			map.Set(phi, phi.GetValueFor(pred));
		let last = jump.mPrev;
		for (var inst = block.FirstNonPhi; inst != null; inst = inst.mNext)
		{
			var copy = inst.Clone();
			copy.InsertBefore(jump);
			RemapOperands(copy, map);
			RemapRecords(copy, map);
			map.AddAtom(copy.DebugLoc);
			let simple = InstructionSimplify.Simplify(copy, SimplifyQuery(mLayout, mLibrary, null, null, copy));
			map.Set(inst, simple ?? copy);
			if ((simple != null) && !copy.MayHaveSideEffects)
			{
				copy.EraseFromParent();
				if (inst.mDbgRecords != null)
				{
					for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
						jump.AddDbgRecord(inst.mDbgRecords[i].Clone(), true);
				}
				continue;
			}
			if (inst.HasName)
				mFunc.mSymbols.SetName(copy, scope $"{inst.Name}");
			Cloning.CloneRecords(inst, copy);
		}
		let branch = block.Terminator;
		AddPhiEntries(branch.GetSuccessor(0), block, pred, map);
		AddPhiEntries(branch.GetSuccessor(1), block, pred, map);
		// In the order of the operands upstream
		updates.Add(.Insert(pred, branch.GetSuccessor(1)));
		updates.Add(.Insert(pred, branch.GetSuccessor(0)));
		RemapAtoms((last != null) ? last.mNext : pred.mFirst, jump, map);
		UpdateSSA(block, pred, map);
		block.RemovePredecessor(pred);
		jump.EraseFromParent();
		GetProbabilities()?.CopyEdgeProbabilities(block, pred);
		mUpdater.ApplyUpdatesPermissive(updates);
		return true;
	}

	// Selects

	static bool IsLocalSelect(Value value, BasicBlock block, out Instruction select)
	{
		select = value as Instruction;
		if ((select == null) || (select.mOpcode != .Select) || (select.mParent != block) || !select.HasOneUse)
			return false;
		let end = block.Terminator;
		return (end.mOpcode == .Br) && !end.IsConditional;
	}

	/// Turns a select at the end of pred that a phi node in block uses into a branch.
	void UnfoldSelect(BasicBlock pred, BasicBlock block, Instruction select, PHINode phi, int index)
	{
		let end = pred.Terminator;
		let newBlock = new BasicBlock(block.Context);
		mFunc.Insert(newBlock, block);
		mFunc.mSymbols.SetName(newBlock, "select.unfold");
		let branch = new Instruction(.Br, block.Context.VoidType, select.GetOperand(0), newBlock, block);
		branch.InsertBefore(end);
		branch.ApplyMergedLocation(end.DebugLoc, select.DebugLoc);
		branch.CopyMetadata(select, .Prof);
		end.MoveTo(newBlock, null);
		phi.SetIncomingValue(index, select.GetOperand(2));
		phi.AddIncoming(select.GetOperand(1), newBlock);
		uint64 trueWeight = 1, falseWeight = 1;
		if (ProfData.Extract(select, let ifTrue, let ifFalse))
		{
			trueWeight = ifTrue;
			falseWeight = ifFalse;
			if (trueWeight + falseWeight != 0)
			{
				let sum = trueWeight + falseWeight;
				GetProbabilities()?.SetEdgeProbabilities(pred, scope BranchProbability[](.Get(trueWeight, sum), .Get(falseWeight, sum)));
			}
			else
				trueWeight = falseWeight = 1;
		}
		if (let frequencies = GetFrequencies())
			frequencies[newBlock] = Scale(frequencies[pred], .Get(trueWeight, trueWeight + falseWeight));
		select.EraseFromParent();
		mUpdater.ApplyUpdatesPermissive(scope CFGUpdate[](.Insert(newBlock, block), .Insert(pred, newBlock)));
		for (let other in block.Phis)
		{
			if (other != phi)
				other.AddIncoming(other.GetValueFor(pred), newBlock);
		}
	}

	/// For a switch on a phi node of selects.
	bool TryToUnfoldSelect(Instruction inst, BasicBlock block)
	{
		let phi = inst.GetOperand(0) as PHINode;
		if ((phi == null) || (phi.mParent != block))
			return false;
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			if (!IsLocalSelect(phi.GetIncomingValue(i), pred, let select))
				continue;
			UnfoldSelect(pred, block, select, phi, i);
			return true;
		}
		return false;
	}

	/// For a branch on the comparison of a phi node of selects if the result is known for one of the operands.
	bool TryToUnfoldSelect(CmpInst compare, BasicBlock block)
	{
		let phi = compare.GetOperand(0) as PHINode;
		if (!block.Terminator.IsConditional || (phi == null) || (phi.mParent != block))
			return false;
		let constant = (Constant)compare.GetOperand(1);
		for (int i < phi.NumIncoming)
		{
			let pred = phi.GetIncomingBlock(i);
			if (!IsLocalSelect(phi.GetIncomingValue(i), pred, let select))
				continue;
			let ifTrue = mValues.GetPredicateOnEdge(compare.mPredicate, select.GetOperand(1), constant, pred, block, compare);
			let ifFalse = mValues.GetPredicateOnEdge(compare.mPredicate, select.GetOperand(2), constant, pred, block, compare);
			if (ifTrue != ifFalse)
			{
				UnfoldSelect(pred, block, select, phi, i);
				return true;
			}
		}
		return false;
	}

	static Instruction FindUnfoldableSelect(PHINode phi, BasicBlock block)
	{
		bool IsCandidate(Instruction select, Value condition) =>
			(select.mParent == block) && (select.GetOperand(0) == condition) && condition.mType.IsIntegerOf(1) &&
			!Match(select, m_LogicalAnd()) && !Match(select, m_LogicalOr());

		for (let use in phi.Uses)
		{
			let user = (Instruction)use.mUser;
			if (user.mOpcode == .ICmp)
			{
				if ((user.mParent == block) && user.HasOneUse && (user.GetOperand(1 - use.OperandIndex) is ConstantInt) &&
					(let select = user.UserBack as Instruction) && (select.mOpcode == .Select) && IsCandidate(select, user))
					return select;
			}
			else if ((user.mOpcode == .Select) && IsCandidate(user, phi))
				return user;
		}
		return null;
	}

	/// Turns a select in the block that depends on a phi node of constants into a branch, so that jumps can be threaded.
	bool TryToUnfoldSelectInBlock(BasicBlock block)
	{
		if (mFunc.HasFnAttribute(.SanitizeMemory) || mLoopHeaders.Contains(block))
			return false;
		for (let phi in block.Phis)
		{
			bool hasConstant = false;
			for (int i < phi.NumIncoming)
				hasConstant |= phi.GetIncomingValue(i) is ConstantInt;
			if (!hasConstant)
				continue;
			let select = FindUnfoldableSelect(phi, block);
			if (select == null)
				continue;
			var condition = select.GetOperand(0);
			if (!ValueTracking.IsGuaranteedNotToBeUndefOrPoison(condition, null, select))
			{
				let freeze = Instruction.CreateFreeze(condition);
				freeze.InsertBefore(select);
				mFunc.mSymbols.SetName(freeze, "cond.fr");
				condition = freeze;
			}
			BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, select, false, ProfData.GetBranchWeightNode(select), let newBlock, ?);
			let merged = new PHINode(select.mType, 2);
			select.mParent.Insert(merged, select);
			merged.AddIncoming(select.GetOperand(1), newBlock);
			merged.AddIncoming(select.GetOperand(2), block);
			merged.DebugLoc = select.DebugLoc;
			select.ReplaceAllUsesWith(merged);
			select.EraseFromParent();
			let rest = merged.mParent;
			let updates = scope List<CFGUpdate>() { .Insert(block, rest), .Insert(block, newBlock), .Insert(newBlock, rest) };
			for (let successor in rest.GetSuccessors(.. scope .()))
			{
				updates.Add(.Delete(block, successor));
				updates.Add(.Insert(rest, successor));
			}
			mUpdater.ApplyUpdatesPermissive(updates);
			return true;
		}
		return false;
	}

	// Guards

	/// A guard behind the two sides of a branch that makes it superfluous on one of them.
	bool ProcessGuards(BasicBlock block)
	{
		let preds = block.GetPredecessors(.. scope .());
		if ((preds.Count != 2) || (preds[0] == preds[1]))
			return false;
		let parent = preds[0].SinglePredecessor;
		if ((parent == null) || (parent != preds[1].SinglePredecessor) || (parent.Terminator.mOpcode != .Br))
			return false;
		for (let inst in block.Instructions)
		{
			if (InstCast.IsGuard(inst) && ThreadGuard(block, (CallBase)inst, parent.Terminator))
				return true;
		}
		return false;
	}

	bool ThreadGuard(BasicBlock block, CallBase guard, Instruction branch)
	{
		let guardCondition = guard.GetOperand(0), condition = branch.GetOperand(0);
		bool isTrueSafe = false;
		if ((let implied = ValueTracking.IsImpliedCondition(condition, guardCondition, mLayout)) && implied)
			isTrueSafe = true;
		else if (!(let implied = ValueTracking.IsImpliedCondition(condition, guardCondition, mLayout, false)) || !implied)
			return false;
		let unguardedPred = branch.GetSuccessor(isTrueSafe ? 0 : 1), guardedPred = branch.GetSuccessor(isTrueSafe ? 1 : 0);
		let after = guard.mNext;
		if (GetDuplicationCost(block, after) > mThreshold)
			return false;
		let guardedMap = scope ValueMap(), unguardedMap = scope ValueMap();
		let guarded = Cloning.DuplicateInSplitEdge(block, guardedPred, after, guardedMap);
		mUpdater.ApplyUpdates(scope CFGUpdate[](.Delete(guardedPred, block), .Insert(guardedPred, guarded), .Insert(guarded, block)));
		let unguarded = Cloning.DuplicateInSplitEdge(block, unguardedPred, guard, unguardedMap);
		mUpdater.ApplyUpdates(scope CFGUpdate[](.Delete(unguardedPred, block), .Insert(unguardedPred, unguarded), .Insert(unguarded, block)));
		let old = scope List<Instruction>();
		for (var inst = block.FirstNonPhi; inst != after; inst = inst.mNext)
			old.Add(inst);
		let position = block.FirstInsertionPoint;
		for (int i = old.Count - 1; i >= 0; i--)
		{
			let inst = old[i];
			if (inst.HasUses)
			{
				let phi = new PHINode(inst.mType, 2);
				phi.AddIncoming(unguardedMap.Find(inst), unguarded);
				phi.AddIncoming(guardedMap.Find(inst), guarded);
				phi.DebugLoc = inst.DebugLoc;
				block.Insert(phi, position);
				inst.ReplaceAllUsesWith(phi);
			}
			inst.DropDbgRecords();
			inst.EraseFromParent();
		}
		return true;
	}

	// Loads

	/// Replaces a load of what is known at the ends of some predecessors by a phi node, with a load in the only other one.
	bool SimplifyPartiallyRedundantLoad(MemoryInst load)
	{
		if (load.IsVolatile || (load.mOrdering > .Unordered))
			return false;
		let block = load.mParent;
		if ((block.SinglePredecessor != null) || block.FirstNonPhi.IsEHPad)
			return false;
		let pointer = load.Pointer;
		if (IsIn(pointer, block) && !(pointer is PHINode))
			return false;

		let query = scope AAQuery(mAnalyses.Get<AAResults>(mFunc));
		query.mUseTree = false;
		bool isLoadCSE = false;
		int scanned = 0;
		Instruction position = load;
		var available = Loads.FindAvailablePtrLoadStore(MemoryLocation.Get(load), load.mType, load.IsAtomic, block, ref position, cMaxScan, query,
			ref isLoadCSE, ref scanned);
		if (available != null)
		{
			if (isLoadCSE)
			{
				Local.CombineMetadataForCSE((Instruction)available, load, false);
				mValues.Forget(available);
			}
			// Only possible in unreachable code.
			if (available == load)
				available = PoisonValue.Get(load.mType);
			if (available.mType != load.mType)
			{
				let cast = Instruction.CreateBitOrPointerCast(available, load.mType);
				cast.InsertBefore(load);
				cast.DebugLoc = load.DebugLoc;
				available = cast;
			}
			load.ReplaceAllUsesWith(available);
			load.EraseFromParent();
			return true;
		}
		// Something in the block is in the way.
		if (position != block.mFirst)
			return false;

		let preds = block.GetPredecessors(.. scope .());
		let seen = scope HashSet<BasicBlock>();
		let values = scope Dictionary<BasicBlock, Value>();
		let loads = scope List<Instruction>();
		BasicBlock unavailable = null;
		for (let pred in preds)
		{
			if (!seen.Add(pred))
				continue;
			let own = MemoryLocation.Get(load);
			var location = own;
			location.mPtr = pointer.DoPHITranslation(block, pred);
			scanned = 0;
			position = null;
			var value = Loads.FindAvailablePtrLoadStore(location, load.mType, load.IsAtomic, pred, ref position, cMaxScan, query, ref isLoadCSE, ref scanned);
			// Also look at blocks that always lead to the predecessor.
			var current = pred;
			while ((value == null) && (current != null) && (position == current.mFirst) && (scanned < cMaxScan))
			{
				current = current.SinglePredecessor;
				if (current == null)
					break;
				position = null;
				value = Loads.FindAvailablePtrLoadStore(location, load.mType, load.IsAtomic, current, ref position, cMaxScan - scanned, query, ref isLoadCSE, ref scanned);
			}
			if (value == null)
			{
				unavailable = pred;
				continue;
			}
			if (isLoadCSE)
				loads.Add((Instruction)value);
			values[pred] = value;
		}
		if (values.IsEmpty)
			return false;

		// The load moves to where it may not have been executed.
		if ((seen.Count != values.Count) && !ValueTracking.IsSafeToSpeculativelyExecute(load))
		{
			for (var inst = block.mFirst; inst != load; inst = inst.mNext)
			{
				if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
					return false;
			}
		}
		BasicBlock loadBlock = null;
		if ((seen.Count == values.Count + 1) && (unavailable.Terminator.NumSuccessors == 1))
			loadBlock = unavailable;
		else if (seen.Count != values.Count)
		{
			let others = scope List<BasicBlock>();
			for (let pred in preds)
			{
				if (HasIndirectBranch(pred))
					return false;
				if (!values.ContainsKey(pred))
					others.Add(pred);
			}
			loadBlock = SplitPreds(block, others, "thread-pre-split");
		}
		if (loadBlock != null)
		{
			let copy = new MemoryInst(.Load, load.mType, pointer.DoPHITranslation(block, loadBlock)) { mAlign = load.mAlign, mOrdering = load.mOrdering };
			if (load.mSyncScope != null)
				copy.mSyncScope = new .(load.mSyncScope);
			copy.InsertBefore(loadBlock.Terminator);
			mFunc.mSymbols.SetName(copy, scope $"{load.Name}.pr");
			copy.DebugLoc = load.DebugLoc;
			copy.CopyMetadata(load, .TBAA, .TBAAStruct, .AliasScope, .NoAlias, .NoAliasAddrSpace);
			values[loadBlock] = copy;
		}

		let phi = new PHINode(load.mType);
		block.Insert(phi, block.mFirst);
		Local.TakeName(phi, load);
		phi.DebugLoc = load.DebugLoc;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			var value = values[pred];
			if (value.mType != load.mType)
			{
				let end = pred.Terminator;
				let cast = Instruction.CreateBitOrPointerCast(value, load.mType);
				cast.InsertBefore(end);
				cast.DebugLoc = (end.NumSuccessors == 1) ? load.DebugLoc : null;
				values[pred] = value = cast;
			}
			phi.AddIncoming(value, pred);
		}
		for (let other in loads)
		{
			Local.CombineMetadataForCSE(other, load, true);
			mValues.Forget(other);
		}
		load.ReplaceAllUsesWith(phi);
		load.EraseFromParent();
		return true;
	}
}
