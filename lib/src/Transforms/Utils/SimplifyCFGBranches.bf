// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (merging conditional branches)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

extension SimplifyCFG
{
	/// Weights of two branches in a row. One without weights counts as even. False if neither has any.
	static bool GetWeights(Instruction first, Instruction second, out uint64 firstTrue, out uint64 firstFalse, out uint64 secondTrue,
		out uint64 secondFalse)
	{
		let hasFirst = ProfData.Extract(first, out firstTrue, out firstFalse);
		let hasSecond = ProfData.Extract(second, out secondTrue, out secondFalse);
		if (!hasFirst)
			firstTrue = firstFalse = 1;
		if (!hasSecond)
			secondTrue = secondFalse = 1;
		return hasFirst || hasSecond;
	}

	/// Exchanges the successors together with the meaning of the condition.
	static void InvertBranch(Instruction branch, FoldingBuilder builder)
	{
		let condition = branch.GetOperand(0);
		let compare = condition as CmpInst;
		if ((compare != null) && compare.HasOneUse)
			compare.mPredicate = compare.mPredicate.Inverse;
		else
			branch.SetOperand(0, Not(builder, condition, scope $"{condition.Name}.not"));
		branch.SwapSuccessors();
	}

	// Two branches of which one successor is the same

	/// How to combine the conditions of a branch and that of a predecessor. False if they have no successor in common, or
	/// if the predecessor hardly ever goes to the second branch.
	bool GetCommonDest(Instruction branch, Instruction predBranch, out Opcode opcode, out bool invertPred)
	{
		let ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
		let predTrue = predBranch.GetSuccessor(0), predFalse = predBranch.GetSuccessor(1);
		opcode = .Or;
		invertPred = false;
		bool isPredTrue;
		if (predTrue == ifTrue)
			isPredTrue = true;
		else if (predFalse == ifFalse)
		{
			opcode = .And;
			isPredTrue = false;
		}
		else if (predTrue == ifFalse)
		{
			opcode = .And;
			invertPred = true;
			isPredTrue = true;
		}
		else if (predFalse == ifTrue)
		{
			invertPred = true;
			isPredTrue = false;
		}
		else
			return false;
		uint64 trueWeight = 0, falseWeight = 0;
		if ((mTarget == null) || (predBranch.GetMetadata((.)MDKind.Unpredictable) != null) || !ProfData.Extract(predBranch, out trueWeight, out falseWeight) ||
			(trueWeight + falseWeight == 0))
			return true;
		let probability = Probability.Get(trueWeight, trueWeight + falseWeight);
		return (isPredTrue ? probability : probability.Complement) < Likely;
	}

	/// Copies what comes before the branch at the end of block to its predecessor.
	static void CloneIntoPredecessor(BasicBlock block, Instruction predBranch, ValueMapper map)
	{
		let pred = predBranch.mParent;
		let symbols = pred.mFunc.mSymbols;
		bool IsSameLocation(MDNode a, MDNode b) => BasicBlockUtils.WithoutAtom(a) == BasicBlockUtils.WithoutAtom(b);

		for (var inst = block.mFirst; !inst.IsTerminator; inst = inst.mNext)
		{
			let copy = inst.Clone();
			if (IsSameLocation(copy.DebugLoc, predBranch.DebugLoc))
				map.MapAtom(copy.DebugLoc);
			else
				copy.DebugLoc = null;
			map.Remap(copy);
			copy.DropUBImplyingMetadata();
			copy.InsertBefore(predBranch);
			CloneDbgRecords(inst, copy);
			if (copy.mDbgRecords != null)
			{
				for (let record in copy.mDbgRecords)
					map.Remap(record);
			}
			Local.TakeName(copy, inst);
			symbols.SetName(inst, scope $"{copy.Name}.old");
			map.Add(inst, copy);
			// Other uses are in this block or in phi nodes of its successors.
			Use* next;
			for (var use = inst.mUseList; use != null; use = next)
			{
				next = use.mNext;
				let phi = use.mUser as PHINode;
				if ((phi != null) && (phi.GetIncomingBlock(use) == pred))
					phi.SetOperand(use.OperandIndex, copy);
			}
		}
		// The branch now also stands for the second one.
		let predLocation = predBranch.DebugLoc, location = block.Terminator.DebugLoc;
		if ((predLocation != null) && (location != null) && (DebugInfo.GetNumber(predLocation, "atomGroup") == 0) &&
			(DebugInfo.GetNumber(location, "atomGroup") != 0) && IsSameLocation(predLocation, location))
		{
			predBranch.DebugLoc = location;
			map.RemapAtom(predBranch);
		}
	}

	void MergeIntoPredecessor(Instruction branch, Instruction predBranch)
	{
		let block = branch.mParent;
		let pred = predBranch.mParent;
		GetCommonDest(branch, predBranch, let opcode, let invertPred);
		let builder = scope FoldingBuilder(predBranch);
		let annotation = branch.GetMetadata((.)MDKind.Annotation);
		if (annotation != null)
			builder.mOnInsert = new [=annotation] (inst) => { inst.SetMetadata((.)MDKind.Annotation, annotation); };
		if (invertPred)
			InvertBranch(predBranch, builder);
		let isFirst = predBranch.GetSuccessor(0) == block;
		let newSuccessor = branch.GetSuccessor(isFirst ? 0 : 1);
		// Before the predecessor gets there, as phi nodes may use what is copied.
		AddPredecessor(newSuccessor, pred, block);

		let hasWeights = GetWeights(predBranch, branch, let predTrue, let predFalse, let ownTrue, let ownFalse);
		uint64[2] weights;
		if (isFirst)
			weights = .(predTrue &* ownTrue, predFalse &* (ownFalse &+ ownTrue) &+ predTrue &* ownFalse);
		else
			weights = .(predTrue &* (ownFalse &+ ownTrue) &+ predFalse &* ownTrue, predFalse &* ownFalse);
		if (hasWeights)
			ProfData.SetFitted(predBranch, weights, false, true);
		else
			predBranch.SetMetadata((.)MDKind.Prof, null);
		predBranch.SetSuccessor(isFirst ? 0 : 1, newSuccessor);
		// The block may have been a latch.
		if (let loop = branch.GetMetadata((.)MDKind.Loop))
			predBranch.SetMetadata((.)MDKind.Loop, loop);

		let map = scope ValueMapper();
		CloneIntoPredecessor(block, predBranch, map);
		CloneDbgRecords(branch, predBranch);
		if (predBranch.mDbgRecords != null)
		{
			for (let record in predBranch.mDbgRecords)
				map.Remap(record);
		}

		let condition = map.Find(branch.GetOperand(0));
		let predCondition = predBranch.GetOperand(0);
		let combined = LogicalOp(builder, opcode, predCondition, condition, "or.cond");
		predBranch.SetOperand(0, combined);
		if (hasWeights && ((combined as Instruction)?.mOpcode == .Select))
			ProfData.SetFitted((.)combined, weights, false, true);
	}

	/// For passes that only merge branches, whatever that costs.
	this()
	{
		mOptions = .();
	}

	/// Makes a predecessor of the block, which may be left without any, go to its successors by both conditions.
	public static bool FoldIntoPredecessor(Instruction branch) => scope SimplifyCFG().FoldBranchToCommonDest(branch);

	/// if (a) if (b) x else y else y   ->   if (a && b) x else y
	bool FoldBranchToCommonDest(Instruction branch)
	{
		if (branch.IsUnconditional)
			return false;
		let block = branch.mParent;
		let kind = GetCostKind(block);
		let condition = branch.GetOperand(0) as Instruction;
		if ((condition == null) || (condition.mParent != block) || !condition.HasOneUse ||
			!((condition is CmpInst) || condition.mOpcode.IsBinaryOp || (condition.mOpcode == .Select) || (condition.mOpcode == .Trunc)))
			return false;
		if ((branch.GetSuccessor(0) == block) || (branch.GetSuccessor(1) == block))
			return false;

		let preds = scope List<Instruction>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let predBranch = pred.Terminator;
			if (!predBranch.IsConditional || !CanMergeTerminators(branch, predBranch))
				continue;
			if (!GetCommonDest(branch, predBranch, let opcode, let invertPred))
				continue;
			if (mTarget == null)
			{
				preds.Add(predBranch);
				continue;
			}
			var cost = mTarget.GetArithmeticInstrCost(opcode, condition.mType, kind);
			let predCondition = predBranch.GetOperand(0);
			if (invertPred && (!predCondition.HasOneUse || !(predCondition is CmpInst)))
				cost += mTarget.GetArithmeticInstrCost(.Xor, condition.mType, kind);
			if (!(cost > cBranchFoldThreshold))
				preds.Add(predBranch);
		}
		if (preds.IsEmpty)
			return false;

		// Few other instructions may come along, and only if no use of them needs a phi node.
		int numBonus = 0;
		bool hasVector = false;
		for (let inst in block.Instructions)
		{
			if ((inst == condition) || (inst == branch))
				continue;
			if (!ValueTracking.IsSafeToSpeculativelyExecute(inst))
				return false;
			hasVector |= inst.mType.IsVector;
			for (let use in inst.OperandUses)
				hasVector |= use.mValue.mType.IsVector;
			if ((mTarget == null) || (mTarget.GetInstructionCost(inst, kind) != 0))
			{
				numBonus += preds.Count;
				if (numBonus > mOptions.mBonusInstThreshold * cBranchFoldVectorMultiplier)
					return false;
			}
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				let phi = user as PHINode;
				if ((phi != null) ? (phi.GetIncomingBlock(use) != block) : ((user.mParent != block) || !inst.ComesBefore(user)))
					return false;
			}
		}
		if (numBonus > mOptions.mBonusInstThreshold * (hasVector ? cBranchFoldVectorMultiplier : 1))
			return false;
		MergeIntoPredecessor(branch, preds[0]);
		return true;
	}

	// Stores to the same address under two conditions

	/// The only store in one of the blocks, which may be null.
	static MemoryInst FindOnlyStore(BasicBlock a, BasicBlock b)
	{
		Instruction result = null;
		for (let block in BasicBlock[2](a, b))
		{
			if (block == null)
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode != .Store)
					continue;
				if (result != null)
					return null;
				result = inst;
			}
		}
		return (MemoryInst)result;
	}

	/// Makes a value from block usable in its successor. When control comes from the other predecessor, it is the alternative.
	static Value MakeAvailableInSuccessor(Value value, BasicBlock block, Value alternative = null)
	{
		let successor = block.SingleSuccessor;
		let preds = successor.GetPredecessors(.. scope .());
		for (let phi in successor.Phis)
		{
			if (phi.GetValueFor(block) != value)
				continue;
			if ((alternative == null) || (phi.GetValueFor((preds[0] == block) ? preds[1] : preds[0]) == alternative))
				return phi;
		}
		if ((alternative == null) && ((value as Instruction)?.mParent != block))
			return value;
		let phi = new PHINode(value.mType);
		successor.Insert(phi, successor.mFirst, true);
		successor.mFunc.mSymbols.SetName(phi, "simplifycfg.merge");
		phi.AddIncoming(value, block);
		for (let pred in preds)
		{
			if (pred != block)
				phi.AddIncoming(alternative ?? value.Context.GetPoison(value.mType), pred);
		}
		return phi;
	}

	/// Whether instructions other than stores are few and simple enough to always run in the end.
	bool IsWorthwhileWithoutStore(BasicBlock block)
	{
		if (block == null)
			return true;
		InstructionCost cost = 0;
		for (let inst in block.Instructions)
		{
			if (inst.IsTerminator || (inst.mOpcode == .Store))
				continue;
			if (!inst.mOpcode.IsBinaryOp && (inst.mOpcode != .GetElementPtr))
				return false;
			cost += GetSpeculationCost(inst);
			if (cost > mOptions.mPhiNodeFoldingThreshold)
				return false;
		}
		return true;
	}

	static bool AccessesMemory(BasicBlock block, Instruction except = null)
	{
		for (let inst in block.Instructions)
		{
			if ((inst != except) && (inst.MayReadMemory || inst.MayWriteMemory))
				return true;
		}
		return false;
	}

	/// Two if statements in a row, that may have an else part (which is null otherwise), and the block after them. Each stores
	/// to the address in one part.
	bool MergeStoresToAddress(BasicBlock firstElse, BasicBlock firstThen, BasicBlock secondElse, BasicBlock secondThen, BasicBlock postBlock,
		Value address, bool firstInverted, bool secondInverted)
	{
		let first = FindOnlyStore(firstElse, firstThen), second = FindOnlyStore(secondElse, secondThen);
		if ((first == null) || (second == null) || !first.IsUnordered || !second.IsUnordered || (first.AccessType != second.AccessType))
			return false;
		// Nothing may look at the memory between them.
		let secondHead = secondThen.SinglePredecessor;
		if (AccessesMemory(secondHead) || AccessesMemory(secondThen, second) || ((secondElse != null) && AccessesMemory(secondElse, second)))
			return false;
		for (var inst = first.mNext; inst != null; inst = inst.mNext)
		{
			if (inst.MayReadMemory || inst.MayWriteMemory)
				return false;
		}
		if (!mOptions.mMergeCondStoresAggressively && (!IsWorthwhileWithoutStore(firstElse) || !IsWorthwhileWithoutStore(firstThen) ||
			!IsWorthwhileWithoutStore(secondElse) || !IsWorthwhileWithoutStore(secondThen)))
			return false;
		var postBlock;
		if (postBlock.HasNPredecessorsOrMore(3))
		{
			BasicBlock[2] preds = .(secondThen, secondElse ?? secondHead);
			postBlock = BasicBlockUtils.SplitBlockPredecessors(postBlock, preds, "condstore.split");
			if (postBlock == null)
				return false;
		}

		let firstBranch = firstThen.SinglePredecessor.Terminator, secondBranch = secondHead.Terminator;
		let firstValue = MakeAvailableInSuccessor(first.GetOperand(0), first.mParent);
		let value = MakeAvailableInSuccessor(second.GetOperand(0), second.mParent, firstValue);
		let before = postBlock.FirstInsertionPoint;
		let builder = scope FoldingBuilder(before.Context);
		builder.SetInsertPoint(before, true);
		builder.mLocation = before.DebugLoc;
		let invertFirst = firstInverted != (first.mParent != firstElse), invertSecond = secondInverted != (second.mParent != secondElse);
		let firstCondition = invertFirst ? Not(builder, firstBranch.GetOperand(0)) : firstBranch.GetOperand(0);
		let secondCondition = invertSecond ? Not(builder, secondBranch.GetOperand(0)) : secondBranch.GetOperand(0);
		let combined = builder.Binary(.Or, firstCondition, secondCondition);
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(combined, before, false, null, let storeBlock, ?);
		if (ProfData.HasBranchWeights(firstBranch) && ProfData.HasBranchWeights(secondBranch) &&
			ProfData.Extract(firstBranch, var firstTrue, var firstFalse) && ProfData.Extract(secondBranch, var secondTrue, var secondFalse))
		{
			if (invertFirst)
				Swap!(firstTrue, firstFalse);
			if (invertSecond)
				Swap!(secondTrue, secondFalse);
			ProfData.SetFitted(postBlock.Terminator, uint64[2](firstTrue &* (secondTrue &+ secondFalse) &+ firstFalse &* secondTrue, firstFalse &* secondFalse),
				false, true);
		}
		builder.SetInsertPoint(storeBlock.Terminator);
		builder.mLocation = storeBlock.Terminator.DebugLoc;
		let store = builder.Store(value, address, Math.Min(first.mAlign, second.mAlign));
		void SetMerged(MDKind kind, function MDNode(MDNode a, MDNode b) merge)
		{
			store.SetMetadata((.)kind, merge(first.GetMetadata((.)kind), second.GetMetadata((.)kind)));
		}
		SetMerged(.TBAA, => TypeBasedAA.GetMostGeneric);
		SetMerged(.AliasScope, => MetadataMerge.AliasScope);
		SetMerged(.NoAlias, => MetadataMerge.Intersect);
		SetMerged(.NoAliasAddrSpace, => MetadataMerge.NoAliasAddrSpace);
		second.EraseFromParent();
		first.EraseFromParent();
		return true;
	}

	/// if (a) *p = x; if (b) *p = y;   ->   if (a || b) *p = b ? y : x;
	bool MergeConditionalStores(Instruction first, Instruction second)
	{
		let middle = second.mParent;
		var firstElse = first.GetSuccessor(0), firstThen = first.GetSuccessor(1);
		var secondElse = second.GetSuccessor(0), secondThen = second.GetSuccessor(1);
		let postBlock = (secondElse.SingleSuccessor == secondThen) ? secondThen : secondThen.SingleSuccessor;
		if (postBlock == null)
			return false;
		// Make the first part the one that may be missing.
		bool firstInverted = false, secondInverted = false;
		if (firstThen == middle)
		{
			Swap!(firstElse, firstThen);
			firstInverted = true;
		}
		if (secondThen == postBlock)
		{
			Swap!(secondElse, secondThen);
			secondInverted = true;
		}
		if (firstElse == middle)
			firstElse = null;
		if (secondElse == postBlock)
			secondElse = null;
		bool IsBetween(BasicBlock block, BasicBlock pred, BasicBlock successor) =>
			(block.SinglePredecessor == pred) && (block.SingleSuccessor == successor);
		if (!IsBetween(firstThen, first.mParent, middle) || !IsBetween(secondThen, middle, postBlock) ||
			((firstElse != null) && !IsBetween(firstElse, first.mParent, middle)) ||
			((secondElse != null) && !IsBetween(secondElse, middle, postBlock)) || (middle.GetPredecessors(.. scope .()).Count != 2))
			return false;

		let firstAddresses = scope List<Value>();
		let secondAddresses = scope HashSet<Value>();
		void Collect(BasicBlock block, bool isFirst)
		{
			if (block == null)
				return;
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode != .Store)
					continue;
				let address = inst.GetOperand(1);
				if (!isFirst)
					secondAddresses.Add(address);
				else if (!firstAddresses.Contains(address))
					firstAddresses.Add(address);
			}
		}
		Collect(firstElse, true);
		Collect(firstThen, true);
		Collect(secondElse, false);
		Collect(secondThen, false);
		bool changed = false;
		for (let address in firstAddresses)
		{
			if (secondAddresses.Contains(address))
				changed |= MergeStoresToAddress(firstElse, firstThen, secondElse, secondThen, postBlock, address, firstInverted, secondInverted);
		}
		return changed;
	}

	// Branches on the end of another one

	static bool IsWidenableBranch(Instruction branch)
	{
		let condition = branch.GetOperand(0) as Instruction;
		if ((condition == null) || !condition.HasOneUse)
			return false;
		bool IsWidenable(Value value) => IsIntrinsic(value as Instruction, "llvm.experimental.widenable.condition");
		if (IsWidenable(condition))
			return true;
		if (condition.mOpcode != .And)
			return false;
		let a = condition.GetOperand(0), b = condition.GetOperand(1);
		return (IsWidenable(a) && a.HasOneUse) || (IsWidenable(b) && b.HasOneUse);
	}

	/// After a branch that may leave the function at will, another deoptimization is not needed.
	static bool WidenCondBranch(Instruction predBranch, Instruction branch)
	{
		let block = branch.mParent;
		let exit = predBranch.GetSuccessor(1);
		if (!IsWidenableBranch(predBranch) || (predBranch.GetSuccessor(0) != block) || (block.SinglePredecessor == null) ||
			(exit.mFirst is PHINode) || (exit.Terminator.NumSuccessors != 0))
			return false;
		for (int i = 1; i >= 0; i--)
		{
			let successor = branch.GetSuccessor(i);
			let end = successor.Terminator;
			if ((successor == exit) || (end.mOpcode != .Ret) || !IsIntrinsic(end.mPrev, "llvm.experimental.deoptimize"))
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.MayWriteMemory || inst.MayHaveSideEffects)
					return false;
			}
			successor.RemovePredecessor(block, true);
			branch.SetSuccessor(i, exit);
			return true;
		}
		return false;
	}

	/// The branch follows directly on that of a predecessor.
	bool SimplifyCondBranchToCondBranch(Instruction predBranch, Instruction branch)
	{
		let block = branch.mParent, pred = predBranch.mParent;
		let context = branch.Context;
		if ((predBranch.GetOperand(0) == branch.GetOperand(0)) && (predBranch.GetSuccessor(0) != predBranch.GetSuccessor(1)) &&
			(block.SinglePredecessor != null))
		{
			branch.SetOperand(0, context.GetBool(predBranch.GetSuccessor(0) == block));
			return true;
		}
		if (WidenCondBranch(predBranch, branch) || (mOptions.mMergeCondStores && MergeConditionalStores(predBranch, branch)))
			return true;

		// With nothing in between, both conditions can be checked at once if they have a successor in common.
		if (block.mFirst != branch)
			return false;
		int predIndex = -1, index = 0;
		for (int i < 4)
		{
			if (predBranch.GetSuccessor(i / 2) == branch.GetSuccessor(i % 2))
			{
				predIndex = i / 2;
				index = i % 2;
				break;
			}
		}
		if ((predIndex < 0) || (predBranch.GetSuccessor(predIndex) == block))
			return false;
		uint64[2] predWeights = default;
		if ((predBranch.GetMetadata((.)MDKind.Unpredictable) == null) && ProfData.Extract(predBranch, out predWeights[0], out predWeights[1]) &&
			(predWeights[0] + predWeights[1] != 0) && (Probability.Get(predWeights[predIndex], predWeights[0] + predWeights[1]) >= Likely))
			return false;
		let common = predBranch.GetSuccessor(predIndex);
		int numPhis = 0;
		for (let _ in common.Phis)
		{
			if (numPhis++ > 2)
				return false;
		}
		var other = branch.GetSuccessor(index ^ 1);
		if (other == block)
		{
			// The second branch would test the same condition for ever.
			other = new BasicBlock(context);
			block.mFunc.Insert(other, null);
			block.mFunc.mSymbols.SetName(other, "infloop");
			other.Insert(new Instruction(.Br, context.VoidType, other));
		}

		let builder = scope FoldingBuilder(predBranch) { mNoFolding = true };
		var predCondition = predBranch.GetOperand(0), condition = branch.GetOperand(0);
		if (predIndex == 1)
			predCondition = Not(builder, predCondition, scope $"{predCondition.Name}.not");
		if (index == 1)
			condition = Not(builder, condition, scope $"{condition.Name}.not");
		let combined = LogicalOp(builder, .Or, predCondition, condition, "brmerge");
		predBranch.SetOperand(0, combined);
		predBranch.SetSuccessor(0, common);
		predBranch.SetSuccessor(1, other);

		let hasWeights = GetWeights(predBranch, branch, var predCommon, var predOther, var ownCommon, var ownOther);
		if (predIndex == 1)
			Swap!(predCommon, predOther);
		if (index == 1)
			Swap!(ownCommon, ownOther);
		void SetWeights(Value select)
		{
			if (hasWeights && ((select as Instruction)?.mOpcode == .Select))
				ProfData.SetFitted((.)select, uint64[2](predCommon, predOther), false, true);
		}
		if (hasWeights)
			ProfData.SetFitted(predBranch, uint64[2](predCommon &* (ownCommon &+ ownOther) &+ predOther &* ownCommon, predOther &* ownOther), false, true);
		SetWeights(combined);

		AddPredecessor(other, pred, block);
		for (let phi in common.Phis)
		{
			let value = phi.GetValueFor(block);
			let predPosition = phi.GetBlockIndex(pred);
			let predValue = phi.GetIncomingValue(predPosition);
			if (value == predValue)
				continue;
			let select = builder.Select(predCondition, predValue, value, scope $"{predValue.Name}.mux");
			phi.SetIncomingValue(predPosition, select);
			SetWeights(select);
		}
		return true;
	}
}
