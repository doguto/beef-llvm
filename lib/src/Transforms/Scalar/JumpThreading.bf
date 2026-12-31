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
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// jump-threading: lets predecessors of a block jump to the successor that is known for them.
class JumpThreadingPass : FunctionPass
{
	const int cMaxScan = 6;

	IRFunction mFunc;
	AnalysisManager mAnalyses;
	TargetLibraryInfo mLibrary;
	TargetTransformInfo mTarget;
	LazyValueInfo mValues;
	DomTreeUpdater mUpdater;
	DataLayout mLayout;
	/// Null until they are needed or if there are none.
	BranchProbabilityInfo mProbabilities;
	BlockFrequencyInfo mFrequencies;
	bool mHasGuards;
	bool mHasChangedSinceUpdate;
	readonly int mDefaultThreshold;
	int mThreshold, mPhiThreshold, mImplicationThreshold;
	HashSet<BasicBlock> mLoopHeaders = new .() ~ delete _;
	HashSet<BasicBlock> mUnreachable = new .() ~ delete _;

	typealias KnownValues = List<(Constant value, BasicBlock pred)>;

	/// A threshold of -1 stands for the default.
	public this(int threshold = -1)
	{
		mDefaultThreshold = (threshold == -1) ? 6 : threshold;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mFunc = func;
		mAnalyses = analyses;
		mLayout = func.DataLayout;
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mValues = analyses.Get<LazyValueInfo>(func);
		mProbabilities = null;
		mFrequencies = null;
		mHasChangedSinceUpdate = false;
		let guard = func.mModule.GetFunction("llvm.experimental.guard");
		mHasGuards = (guard != null) && guard.HasUses;
		mThreshold = analyses.GetOption("jump-threading-threshold", func.HasMinSize ? 3 : mDefaultThreshold);
		mPhiThreshold = analyses.GetOption("jump-threading-phi-threshold", 76);
		mImplicationThreshold = analyses.GetOption("jump-threading-implication-search-threshold", 3);
		let tree = analyses.Get<DominatorTree>(func);
		mUpdater = scope .(tree);
		mUnreachable.Clear();
		for (let block in func.Blocks)
		{
			if (!tree.IsReachable(block))
				mUnreachable.Add(block);
		}
		mLoopHeaders.Clear();
		if (!analyses.HasFlag("jump-threading-across-loop-headers") && (analyses.GetOption("jump-threading-across-loop-headers", 0) == 0))
			FindLoopHeaders();

		bool everChanged = false;
		while (ProcessBlocks())
			everChanged = true;
		mLoopHeaders.Clear();
		mUnreachable.Clear();
		if (!everChanged)
			return .All();
		let linkedIDs = DebugInfo.GetLinkedIDs(func, .. scope .());
		for (let block in func.Blocks)
			BasicBlockUtils.RemoveRedundantDbgRecords(block, linkedIDs);
		mUpdater.Flush();
		return PreservedAnalyses.None()..Preserve<LazyValueInfo>()..Preserve<DominatorTree>();
	}

	bool ProcessBlocks()
	{
		bool changed = false;
		for (var block = mFunc.mFirst; block != null;)
		{
			if (mUnreachable.Contains(block))
			{
				block = block.mNext;
				continue;
			}
			while (ProcessBlock(block))
				changed = mHasChangedSinceUpdate = true;
			let current = block;
			block = block.mNext;
			if (current.IsEntry || mUpdater.IsPendingDeletion(current))
				continue;
			if (!current.HasPredecessors)
			{
				Forget(current);
				BasicBlockUtils.DeleteDeadBlock(current, mUpdater);
				changed = mHasChangedSinceUpdate = true;
				continue;
			}
			let end = current.Terminator;
			if ((end.mOpcode != .Br) || end.IsConditional)
				continue;
			var first = current.FirstNonPhi;
			while (first.IsDebugOrPseudoInst)
				first = first.mNext;
			if (!first.IsTerminator || mLoopHeaders.Contains(current) || mLoopHeaders.Contains(end.GetSuccessor(0)))
				continue;
			// The block is gone afterwards if this works.
			if (Local.TryToSimplifyUncondBranchFromEmptyBlock(current, mUpdater))
			{
				Forget(current);
				changed = mHasChangedSinceUpdate = true;
			}
		}
		return changed;
	}

	/// Only uses the address of the block, which is erased or about to be.
	void Forget(BasicBlock block)
	{
		mLoopHeaders.Remove(block);
		mUnreachable.Remove(block);
		mProbabilities?.EraseBlock(block);
	}

	void FindLoopHeaders()
	{
		let visited = scope HashSet<BasicBlock>()..Add(mFunc.mFirst);
		let onStack = scope HashSet<BasicBlock>()..Add(mFunc.mFirst);
		let stack = scope List<(BasicBlock block, int next)>()..Add((mFunc.mFirst, 0));
		while (!stack.IsEmpty)
		{
			let block = stack.Back.block;
			let end = block.Terminator;
			if (stack.Back.next == end.NumSuccessors)
			{
				onStack.Remove(block);
				stack.PopBack();
				continue;
			}
			let successor = end.GetSuccessor(stack.Back.next++);
			if (visited.Add(successor))
			{
				onStack.Add(successor);
				stack.Add((successor, 0));
			}
			else if (onStack.Contains(successor))
				mLoopHeaders.Add(successor);
		}
	}

	// Frequencies

	BranchProbabilityInfo GetProbabilities(bool force = false)
	{
		if (mProbabilities == null)
			mProbabilities = mAnalyses.GetCached<BranchProbabilityInfo>(mFunc);
		if ((mProbabilities == null) && force)
		{
			UpdateAnalyses();
			mProbabilities = mAnalyses.Get<BranchProbabilityInfo>(mFunc);
		}
		return mProbabilities;
	}

	BlockFrequencyInfo GetFrequencies(bool force = false)
	{
		if (mFrequencies == null)
			mFrequencies = mAnalyses.GetCached<BlockFrequencyInfo>(mFunc);
		if ((mFrequencies == null) && force)
		{
			UpdateAnalyses();
			mFrequencies = mAnalyses.Get<BlockFrequencyInfo>(mFunc);
		}
		return mFrequencies;
	}

	/// Drops what the changes so far have made wrong before something else is computed.
	void UpdateAnalyses()
	{
		if (!mHasChangedSinceUpdate)
			return;
		mHasChangedSinceUpdate = false;
		mUpdater.Flush();
		let preserved = PreservedAnalyses.None()..Preserve<LazyValueInfo>()..Preserve<DominatorTree>()..Preserve<BranchProbabilityInfo>()..Preserve<BlockFrequencyInfo>();
		mAnalyses.Invalidate(mFunc, preserved);
		delete preserved;
	}

	static bool HasProfile(BasicBlock block)
	{
		let end = block.Terminator;
		return (end.NumSuccessors >= 2) && (ProfData.GetValidBranchWeightNode(end) != null);
	}

	/// Gives a branch to a phi node of constants the weights that the branch on the phi node implies.
	static void UpdatePredecessorProfile(PHINode phi, BasicBlock block)
	{
		let branch = block.Terminator;
		if (!branch.IsConditional)
			return;
		if (!ProfData.Extract(branch, let trueWeight, let falseWeight))
			return;
		if (trueWeight + falseWeight == 0)
			return;
		for (int i < phi.NumIncoming)
		{
			let constant = phi.GetIncomingValue(i) as ConstantInt;
			if ((constant == null) || !constant.mType.IsIntegerOf(1))
				continue;
			let probability = BranchProbability.Get(constant.mValue.IsOne ? trueWeight : falseWeight, trueWeight + falseWeight);
			// Go back to the conditional branch that leads here.
			BasicBlock pred = phi.GetIncomingBlock(i), successor = block;
			let visited = scope HashSet<BasicBlock>();
			while (!pred.Terminator.IsConditional)
			{
				visited.Add(pred);
				let single = pred.SinglePredecessor;
				if ((single == null) || visited.Contains(single))
					return;
				successor = pred;
				pred = single;
			}
			let predBranch = pred.Terminator;
			if (ProfData.Extract(predBranch, ?, ?) || (probability.Numerator >= BranchProbability.Get(50, 100).Numerator))
				continue;
			uint64[2] weights = .(probability.Numerator, probability.Complement.Numerator);
			if (predBranch.GetSuccessor(0) != successor)
				Swap!(weights[0], weights[1]);
			ProfData.Set(predBranch, weights, ProfData.HasOrigin(predBranch.GetMetadata((.)MDKind.Prof)));
		}
	}

	// Costs

	/// Estimates the instructions in front of stopAt, or returns int.MaxValue if they cannot be copied.
	int GetDuplicationCost(BasicBlock block, Instruction stopAt)
	{
		int phiCount = 0;
		for (let phi in block.Phis)
		{
			if (++phiCount > mPhiThreshold)
				return int.MaxValue;
		}
		int bonus = 0;
		if (block.Terminator == stopAt)
			bonus = (stopAt.mOpcode == .Switch) ? 6 : (stopAt.mOpcode == .IndirectBr) ? 8 : 0;
		let limit = mThreshold + bonus;
		int size = 0;
		for (var inst = block.FirstNonPhi; inst != stopAt; inst = inst.mNext)
		{
			if (size > limit)
				return size;
			if ((inst.mType.mKind == .Token) && inst.IsUsedOutsideOfBlock(block))
				return int.MaxValue;
			let call = (inst.mOpcode == .Call) ? (CallBase)inst : null;
			if ((call != null) && (call.CannotDuplicate || call.IsConvergent))
				return int.MaxValue;
			if (mTarget.GetInstructionCost(inst, .SizeAndLatency) == 0)
				continue;
			size++;
			if (call != null)
			{
				if (!InstCast.IsIntrinsicInst(call))
					size += 3;
				else if (!call.mType.IsVector)
					size++;
			}
		}
		return Math.Max(size - bonus, 0);
	}

	/// The successor with the fewest predecessors.
	static int GetBestSuccessorForUndef(BasicBlock block)
	{
		int best = 0;
		int fewest = int.MaxValue;
		let successors = block.GetSuccessors(.. scope .());
		for (int i < successors.Count)
		{
			let count = successors[i].GetPredecessors(.. scope .()).Count;
			if (count < fewest)
			{
				best = i;
				fewest = count;
			}
		}
		return best;
	}

	// Blocks

	static bool IsAddressTakenAndUsed(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if (let address = use.mUser as BlockAddress)
			{
				address.RemoveDeadConstantUsers();
				return address.HasUses;
			}
		}
		return false;
	}

	/// Puts block and its only predecessor together.
	bool MergeIntoOnlyPred(BasicBlock block)
	{
		let pred = block.SinglePredecessor;
		if (pred == null)
			return false;
		let end = pred.Terminator;
		if (end.IsSpecialTerminator || (end.NumSuccessors != 1) || (pred == block) || IsAddressTakenAndUsed(block) || mUnreachable.Contains(pred))
			return false;
		if (BasicBlockUtils.[Friend]HasLoopOrEntryConvergenceToken(block) && BasicBlockUtils.[Friend]HasLoopOrEntryConvergenceToken(pred))
			return false;
		if (mLoopHeaders.Contains(pred))
			mLoopHeaders.Add(block);
		mValues.EraseBlock(pred);
		Forget(pred);
		Local.MergeBasicBlockIntoOnlyPred(block, mUpdater);
		// Facts about block may come from the end of it, and not hold everywhere in the longer one.
		if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(block))
			mValues.EraseBlock(block);
		return true;
	}

	/// The edges from a block to successors that it had may be gone.
	void DeleteEdges(BasicBlock block, Span<BasicBlock> successors)
	{
		let updates = scope List<CFGUpdate>();
		for (let successor in successors)
			updates.Add(.Delete(block, successor));
		mUpdater.ApplyUpdatesPermissive(updates);
	}

	/// Replaces a terminator by a branch to one of its successors.
	static void ReplaceTerminator(Instruction end, BasicBlock target)
	{
		let jump = new Instruction(.Br, end.Context.VoidType, target);
		jump.InsertBefore(end);
		jump.DebugLoc = end.DebugLoc;
		end.EraseFromParent();
	}

	static Constant GetKnownConstant(Value value, bool wantAddress)
	{
		if (value == null)
			return null;
		if (let undef = value as UndefValue)
			return undef;
		if (wantAddress)
			return value.StripPointerCasts() as BlockAddress;
		return value as ConstantInt;
	}

	bool ProcessBlock(BasicBlock block)
	{
		if (!block.HasPredecessors && !block.IsEntry)
			return false;
		if (MergeIntoOnlyPred(block) || TryToUnfoldSelectInBlock(block) || (mHasGuards && ProcessGuards(block)))
			return true;

		bool wantAddress = false;
		Value condition;
		let end = block.Terminator;
		switch (end.mOpcode)
		{
		case .Br:
			if (!end.IsConditional)
				return false;
			condition = end.GetOperand(0);
		case .Switch: condition = end.GetOperand(0);
		case .IndirectBr:
			if (end.NumSuccessors == 0)
				return false;
			condition = end.GetOperand(0).StripPointerCasts();
			wantAddress = true;
		default: return false;
		}

		bool isFolded = false;
		if (let inst = condition as Instruction)
		{
			if (let simple = ConstantFolding.ConstantFoldInstruction(inst, mLayout, mLibrary))
			{
				inst.ReplaceAllUsesWith(simple);
				if (Local.IsTriviallyDead(inst, mLibrary))
					inst.EraseFromParent();
				condition = simple;
				isFolded = true;
			}
		}

		Instruction freeze = condition as Instruction;
		if (freeze?.mOpcode != .Freeze)
			freeze = null;
		if ((condition is UndefValue) || ((freeze != null) && (freeze.GetOperand(0) is UndefValue) && freeze.HasOneUse))
		{
			let best = GetBestSuccessorForUndef(block);
			for (int i < end.NumSuccessors)
			{
				if (i != best)
					end.GetSuccessor(i).RemovePredecessor(block);
			}
			let successors = block.GetSuccessors(.. scope .());
			ReplaceTerminator(end, successors[best]);
			DeleteEdges(block, successors);
			freeze?.EraseFromParent();
			return true;
		}
		if (GetKnownConstant(condition, wantAddress) != null)
		{
			let successors = block.GetSuccessors(.. scope .());
			Local.ConstantFoldTerminator(block, true);
			DeleteEdges(block, successors);
			GetProbabilities()?.EraseBlock(block);
			return true;
		}
		let conditionInst = condition as Instruction;
		if (conditionInst == null)
			return ProcessThreadableEdges(condition, block, wantAddress, end) || isFolded;

		let unfrozen = (freeze != null) ? freeze.GetOperand(0) : conditionInst;
		if (let compare = unfrozen as CmpInst)
		{
			if (let constant = compare.GetOperand(1) as Constant)
			{
				let result = mValues.GetPredicateAt(compare.mPredicate, compare.GetOperand(0), constant, end, false);
				if ((result != null) && ReplaceFoldableUses(compare, result, block))
					return true;
				if (TryToUnfoldSelect(compare, block))
					return true;
			}
		}
		if ((block.Terminator.mOpcode == .Switch) && TryToUnfoldSelect(block.Terminator, block))
			return true;

		// Threading over a comparison of a loaded value is easier if the load is gone.
		Value simplified = unfrozen;
		if ((let compare = unfrozen as CmpInst) && (compare.GetOperand(1) is Constant))
			simplified = compare.GetOperand(0);
		if ((let load = simplified as MemoryInst) && (load.mOpcode == .Load) && SimplifyPartiallyRedundantLoad(load))
			return true;

		let isBranch = block.Terminator.mOpcode == .Br;
		if ((let phi = conditionInst as PHINode) && (phi.mParent == block) && isBranch)
			UpdatePredecessorProfile(phi, block);
		if (ProcessThreadableEdges(conditionInst, block, wantAddress, end))
			return true;
		if ((let phi = unfrozen as PHINode) && (phi.mParent == block) && isBranch)
			return ProcessBranchOnPhi(phi);
		if ((conditionInst.mOpcode == .Xor) && (conditionInst.mParent == block) && isBranch)
			return ProcessBranchOnXor(conditionInst);
		return ProcessImpliedCondition(block);
	}

	/// Replaces uses for which the value is known because the end of the block is reached.
	static bool ReplaceFoldableUses(Instruction condition, Value value, BasicBlock block)
	{
		bool changed = false;
		if (condition.mParent == block)
			changed = Local.ReplaceNonLocalUsesWith(condition, value) != 0;
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if (inst.mDbgRecords != null)
			{
				for (let record in inst.mDbgRecords)
				{
					if (!record.IsLabel && record.GetLocationValues(.. scope .()).Contains(condition))
						record.ReplaceLocationValue(condition, value);
				}
			}
			if ((inst == condition) || !ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
				break;
			for (int i < inst.NumOperands)
			{
				if (inst.GetOperand(i) == condition)
				{
					inst.SetOperand(i, value);
					changed = true;
				}
			}
		}
		if (!condition.HasUses && !condition.MayHaveSideEffects)
		{
			condition.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	/// Folds a branch that a branch before it decides.
	bool ProcessImpliedCondition(BasicBlock block)
	{
		let branch = block.Terminator;
		if (!branch.IsConditional)
			return false;
		var condition = branch.GetOperand(0);
		var freeze = condition as Instruction;
		if ((freeze != null) && (freeze.mOpcode == .Freeze) && freeze.HasOneUse)
			condition = freeze.GetOperand(0);
		else
			freeze = null;
		BasicBlock current = block, pred = block.SinglePredecessor;
		for (int i = 0; (pred != null) && (i < mImplicationThreshold); i++)
		{
			let predBranch = pred.Terminator;
			if (!predBranch.IsConditional)
				return false;
			let isTrue = predBranch.GetSuccessor(0) == current;
			let predCondition = predBranch.GetOperand(0);
			var implied = ValueTracking.IsImpliedCondition(predCondition, condition, mLayout, isTrue);
			if (!implied.HasValue && (freeze != null) && (let predFreeze = predCondition as Instruction) && (predFreeze.mOpcode == .Freeze) &&
				(predFreeze.GetOperand(0) == freeze.GetOperand(0)))
				implied = isTrue;
			if (implied.HasValue)
			{
				var removed = branch.GetSuccessor(implied.Value ? 1 : 0);
				removed.RemovePredecessor(block, true);
				ReplaceTerminator(branch, branch.GetSuccessor(implied.Value ? 0 : 1));
				freeze?.EraseFromParent();
				DeleteEdges(block, .(&removed, 1));
				GetProbabilities()?.EraseBlock(block);
				return true;
			}
			current = pred;
			pred = current.SinglePredecessor;
		}
		return false;
	}

	// Known values

	static bool IsIn(Value value, BasicBlock block) => (let inst = value as Instruction) && (inst.mParent == block);

	/// Finds predecessors for which the value is a constant.
	bool ComputeKnownInPreds(Value value, BasicBlock block, KnownValues result, bool wantAddress, Instruction context) =>
		ComputeKnownInPreds(value, block, result, wantAddress, scope .(), context);

	bool ComputeKnownInPreds(Value value, BasicBlock block, KnownValues result, bool wantAddress, HashSet<Value> active, Instruction context)
	{
		if (!active.Add(value))
			return false;

		void AddKnown(Value constant, BasicBlock pred)
		{
			let known = GetKnownConstant(constant, wantAddress);
			if (known != null)
				result.Add((known, pred));
		}

		let preds = block.GetPredecessors(.. scope .());
		if (let known = GetKnownConstant(value, wantAddress))
		{
			for (let pred in preds)
				result.Add((known, pred));
			return !result.IsEmpty;
		}
		let inst = value as Instruction;
		if ((inst == null) || (inst.mParent != block))
		{
			for (let pred in preds)
			{
				var constant = mValues.GetConstantOnEdge(value, pred, block, context);
				if (constant == null)
				{
					if ((let compare = value as CmpInst) && (let other = compare.GetOperand(1) as Constant))
						constant = mValues.GetPredicateOnEdge(compare.mPredicate, compare.GetOperand(0), other, pred, block, context);
				}
				AddKnown(constant, pred);
			}
			return !result.IsEmpty;
		}
		if (let phi = inst as PHINode)
		{
			for (int i < phi.NumIncoming)
			{
				let incoming = phi.GetIncomingValue(i);
				let pred = phi.GetIncomingBlock(i);
				if (let known = GetKnownConstant(incoming, wantAddress))
					result.Add((known, pred));
				else
					AddKnown(mValues.GetConstantOnEdge(incoming, pred, block, context), pred);
			}
			return !result.IsEmpty;
		}
		if (inst.mOpcode.IsCast)
		{
			let sources = scope KnownValues();
			ComputeKnownInPreds(inst.GetOperand(0), block, sources, wantAddress, active, context);
			for (let source in sources)
			{
				let folded = ConstantFolding.ConstantFoldCastOperand(inst.mOpcode, source.value, inst.mType, mLayout);
				if (folded != null)
					result.Add((folded, source.pred));
			}
			return !result.IsEmpty;
		}
		if (inst.mOpcode == .Freeze)
		{
			ComputeKnownInPreds(inst.GetOperand(0), block, result, wantAddress, active, context);
			result.RemoveAll(scope (known) => !ValueTracking.IsGuaranteedNotToBeUndefOrPoison(known.value));
			return !result.IsEmpty;
		}
		if (inst.mType.PrimitiveSizeInBits == 1)
		{
			if (wantAddress)
				return false;
			Value a = null, b = null;
			let isOr = Match(inst, m_LogicalOr(m_Value(ref a), m_Value(ref b)));
			if (isOr || Match(inst, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			{
				let knownA = scope KnownValues(), knownB = scope KnownValues();
				ComputeKnownInPreds(a, block, knownA, false, active, context);
				ComputeKnownInPreds(b, block, knownB, false, active, context);
				// One operand with this value decides.
				let deciding = inst.Context.GetBool(isOr);
				let decided = scope HashSet<BasicBlock>();
				for (let known in knownA)
				{
					if ((known.value == deciding) || (known.value is UndefValue))
					{
						result.Add((deciding, known.pred));
						decided.Add(known.pred);
					}
				}
				for (let known in knownB)
				{
					if (((known.value == deciding) || (known.value is UndefValue)) && !decided.Contains(known.pred))
						result.Add((deciding, known.pred));
				}
				return !result.IsEmpty;
			}
			if ((inst.mOpcode == .Xor) && (let one = inst.GetOperand(1) as ConstantInt) && one.mValue.IsOne)
			{
				ComputeKnownInPreds(inst.GetOperand(0), block, result, false, active, context);
				for (var known in ref result)
					known.value = ConstantFolding.ConstantFoldBinaryOpOperands(.Xor, known.value, Constant.AllOnesValue(known.value.mType), mLayout);
				return !result.IsEmpty;
			}
		}
		else if (inst.mOpcode.IsBinaryOp)
		{
			if (wantAddress)
				return false;
			if (let right = inst.GetOperand(1) as ConstantInt)
			{
				let left = scope KnownValues();
				ComputeKnownInPreds(inst.GetOperand(0), block, left, false, active, context);
				for (let known in left)
					AddKnown(ConstantFolding.ConstantFoldBinaryOpOperands(inst.mOpcode, known.value, right, mLayout), known.pred);
			}
			return !result.IsEmpty;
		}
		if (let compare = inst as CmpInst)
		{
			if (wantAddress)
				return false;
			let left = compare.GetOperand(0), right = compare.GetOperand(1);
			let predicate = compare.mPredicate;
			let at = context ?? compare;
			let phi = (left as PHINode) ?? right as PHINode;
			if ((phi != null) && (phi.mParent == block) && !mLoopHeaders.Contains(block))
			{
				for (int i < phi.NumIncoming)
				{
					let pred = phi.GetIncomingBlock(i);
					let a = (phi == left) ? phi.GetIncomingValue(i) : left.DoPHITranslation(block, pred);
					let b = (phi == left) ? right.DoPHITranslation(block, pred) : phi.GetIncomingValue(i);
					var outcome = InstructionSimplify.SimplifyCmpInst(predicate, a, b, SimplifyQuery(mLayout));
					if (outcome == null)
					{
						let constant = b as Constant;
						if ((constant == null) || IsIn(a, block))
							continue;
						outcome = mValues.GetPredicateOnEdge(predicate, a, constant, pred, block, at);
					}
					AddKnown(outcome, pred);
				}
				return !result.IsEmpty;
			}
			if ((let constant = right as Constant) && !compare.mType.IsVector)
			{
				if (!IsIn(left, block))
				{
					for (let pred in preds)
						AddKnown(mValues.GetPredicateOnEdge(predicate, left, constant, pred, block, at), pred);
					return !result.IsEmpty;
				}
				// (x + number) compared with a constant
				let add = left as Instruction;
				if ((let limit = constant as ConstantInt) && (add.mOpcode == .Add) && (let number = add.GetOperand(1) as ConstantInt) &&
					!IsIn(add.GetOperand(0), block))
				{
					let range = ConstantRange.MakeExactICmpRegion(predicate, limit.mValue);
					for (let pred in preds)
					{
						let known = mValues.GetConstantRangeOnEdge(add.GetOperand(0), pred, block, context ?? add).Add(ConstantRange(number.mValue));
						if (range.Contains(known))
							result.Add((ConstantInt.True(compare.mType), pred));
						else if (range.Inverse().Contains(known))
							result.Add((ConstantInt.False(compare.mType), pred));
					}
					return !result.IsEmpty;
				}
				let knownLeft = scope KnownValues();
				ComputeKnownInPreds(left, block, knownLeft, false, active, context);
				for (let known in knownLeft)
					AddKnown(ConstantFolding.ConstantFoldCompareInstOperands(predicate, known.value, constant, mLayout), known.pred);
				return !result.IsEmpty;
			}
		}
		if (inst.mOpcode == .Select)
		{
			let ifTrue = GetKnownConstant(inst.GetOperand(1), wantAddress), ifFalse = GetKnownConstant(inst.GetOperand(2), wantAddress);
			let conditions = scope KnownValues();
			if (((ifTrue != null) || (ifFalse != null)) && ComputeKnownInPreds(inst.GetOperand(0), block, conditions, false, active, context))
			{
				for (let known in conditions)
				{
					bool isTrue = ifTrue != null;
					if (let number = known.value as ConstantInt)
						isTrue = number.mValue.IsOne;
					let chosen = isTrue ? ifTrue : ifFalse;
					if (chosen != null)
						result.Add((chosen, known.pred));
				}
				return !result.IsEmpty;
			}
		}
		// The value may be the same for all of them.
		let constant = GetKnownConstant(mValues.GetConstant(value, context), wantAddress);
		if (constant != null)
		{
			for (let pred in preds)
				result.Add((constant, pred));
		}
		return !result.IsEmpty;
	}

	/// The value in block, which has one predecessor, if that was reached from predPred.
	Constant EvaluateOnPredEdge(BasicBlock block, BasicBlock predPred, Value value, HashSet<Value> active)
	{
		if (!active.Add(value))
			return null;
		defer active.Remove(value);
		if (let constant = value as Constant)
			return constant;
		let pred = block.SinglePredecessor;
		if (!IsIn(value, block) && !IsIn(value, pred))
			return mValues.GetConstantOnEdge(value, predPred, pred, null);
		if (let phi = value as PHINode)
			return (phi.mParent == pred) ? phi.GetValueFor(predPred) as Constant : null;
		if ((let compare = value as CmpInst) && (compare.mParent == block))
		{
			let a = EvaluateOnPredEdge(block, predPred, compare.GetOperand(0), active);
			let b = EvaluateOnPredEdge(block, predPred, compare.GetOperand(1), active);
			if ((a != null) && (b != null))
				return ConstantFolding.ConstantFoldCompareInstOperands(compare.mPredicate, a, b, mLayout);
		}
		return null;
	}
}
