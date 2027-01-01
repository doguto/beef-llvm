// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/CallSiteSplitting.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// callsite-splitting: gives each of two predecessors its own copy of a call if more is known about an argument there.
class CallSiteSplittingPass : FunctionPass
{
	class Pred
	{
		public BasicBlock mBlock;
		/// Comparisons with constants that hold there.
		public List<(CmpInst compare, CmpPredicate predicate)> mConditions = new .() ~ delete _;

		public this(BasicBlock block)
		{
			mBlock = block;
		}
	}

	int mThreshold;
	DominatorTree mTree;
	TargetTransformInfo mTarget;

	static bool IsRelevant(CmpInst compare, CallBase call)
	{
		for (int i < call.mNumArgs)
		{
			let argument = call.GetOperand(i);
			if (!(argument is Constant) && !call.ParamHasAttr(i, .NonNull) && (argument == compare.GetOperand(0)))
				return true;
		}
		return false;
	}

	static void RecordCondition(CallBase call, BasicBlock from, BasicBlock to, Pred pred)
	{
		let branch = from.Terminator;
		if (!branch.IsConditional)
			return;
		let compare = branch.GetOperand(0) as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp) || !(compare.GetOperand(1) is Constant) || !compare.mPredicate.IsEquality || !IsRelevant(compare, call))
			return;
		pred.mConditions.Add((compare, (branch.GetSuccessor(0) == to) ? compare.mPredicate : compare.mPredicate.Inverse));
	}

	static void RecordConditions(CallBase call, Pred pred, BasicBlock stopAt)
	{
		var to = pred.mBlock;
		let visited = scope HashSet<BasicBlock>();
		while (to != stopAt)
		{
			let from = to.SinglePredecessor;
			if ((from == null) || visited.Contains(from))
				break;
			RecordCondition(call, from, to, pred);
			visited.Add(from);
			to = from;
		}
	}

	static void AddConditions(CallBase call, Pred pred)
	{
		for (let (compare, predicate) in pred.mConditions)
		{
			let constant = (Constant)compare.GetOperand(1);
			for (int i < call.mNumArgs)
			{
				if (call.GetOperand(i) != compare.GetOperand(0))
					continue;
				if (predicate == .IEQ)
				{
					call.RemoveParamAttr(i, .NonNull);
					call.SetOperand(i, constant);
				}
				else if (constant.mType.IsPointer && constant.IsNullValue)
					call.AddParamAttr(i, .NonNull);
			}
		}
	}

	bool CanSplit(CallBase call)
	{
		if ((call.mOpcode != .Call) || call.IsConvergent || call.CannotDuplicate)
			return false;
		let block = call.mParent;
		let preds = block.GetPredecessors(.. scope .());
		if ((preds.Count != 2) || (preds[0].Terminator.mOpcode == .IndirectBr) || (preds[1].Terminator.mOpcode == .IndirectBr))
			return false;
		if (block.FirstNonPhi.IsEHPad)
			return false;
		InstructionCost cost = 0;
		for (var inst = block.mFirst; inst != call; inst = inst.mNext)
		{
			cost = cost + mTarget.GetInstructionCost(inst, .CodeSize);
			if (cost >= mThreshold)
				return false;
		}
		return true;
	}

	static Instruction CloneForMustTail(Instruction inst, Instruction before, Value value)
	{
		let copy = inst.Clone();
		copy.InsertBefore(before);
		if (inst.HasName)
			before.Func.mSymbols.SetName(copy, scope $"{inst.Name}");
		if (value != null)
			copy.SetOperand(0, value);
		return copy;
	}

	/// A musttail call must be followed by a return, with only a cast in between.
	static void CopyReturn(BasicBlock block, Instruction call, Instruction newCall)
	{
		let end = block.Terminator;
		var next = call.mNext;
		Value value = newCall;
		if (next.mOpcode == .BitCast)
		{
			value = CloneForMustTail(next, end, value);
			next = next.mNext;
		}
		CloneForMustTail(next, end, block.mFunc.ReturnType.IsVoid ? null : value);
	}

	void Split(CallBase call, Span<Pred> preds)
	{
		let updater = scope DomTreeUpdater(mTree);
		defer updater.Flush();
		let block = call.mParent;
		let func = block.mFunc;
		let isMustTail = call.mTailKind == .MustTail;
		PHINode merged = null;
		if (!isMustTail && call.HasUses)
		{
			merged = new PHINode(call.mType, 2);
			merged.DebugLoc = call.DebugLoc;
		}
		let maps = scope ValueMap[2](scope .(), scope .());
		let splits = scope BasicBlock[2];
		for (int i < 2)
		{
			let pred = preds[i].mBlock;
			let split = splits[i] = Cloning.DuplicateInSplitEdge(block, pred, call.mNext, maps[i]);
			updater.ApplyUpdates(scope CFGUpdate[](.Delete(pred, block), .Insert(pred, split), .Insert(split, block)));
			let newCall = (CallBase)split.Terminator.mPrev;
			AddConditions(newCall, preds[i]);
			for (let phi in block.Phis)
			{
				for (int j < call.mNumArgs)
				{
					if (call.GetOperand(j) == phi)
						newCall.SetOperand(j, phi.GetValueFor(split));
				}
			}
			merged?.AddIncoming(newCall, split);
			if (isMustTail)
				CopyReturn(split, call, newCall);
		}
		if (isMustTail)
		{
			for (let split in splits)
			{
				block.RemovePredecessor(split);
				split.Terminator.EraseFromParent();
				updater.ApplyUpdates(scope CFGUpdate[](.Delete(split, block)));
			}
			BasicBlockUtils.DeleteDeadBlock(block, updater);
			return;
		}
		let first = block.mFirst;
		if (merged != null)
		{
			block.Insert(merged, first);
			func.mSymbols.SetName(merged, "phi.call");
			call.ReplaceAllUsesWith(merged);
		}
		// The copies take the place of everything up to the call.
		Instruction current = call;
		while (current != null)
		{
			let inst = current;
			current = inst.mPrev;
			let isFirst = inst == first;
			if (inst.HasUses)
			{
				if (inst is PHINode)
				{
					if (isFirst)
						break;
					continue;
				}
				let phi = new PHINode(inst.mType, 2);
				phi.DebugLoc = inst.DebugLoc;
				for (let map in maps)
				{
					let value = (Instruction)map.Find(inst);
					phi.AddIncoming(value, value.mParent);
				}
				block.Insert(phi, block.mFirst);
				inst.ReplaceAllUsesWith(phi);
			}
			inst.DropDbgRecords();
			inst.EraseFromParent();
			if (isFirst)
				break;
		}
	}

	static bool IsPredicatedOnPhi(CallBase call)
	{
		let block = call.mParent;
		if (call != block.FirstNonPhi)
			return false;
		for (let phi in block.Phis)
		{
			for (int i < call.mNumArgs)
			{
				if (call.GetOperand(i) != phi)
					continue;
				if (phi.GetIncomingBlock(0) == phi.GetIncomingBlock(1))
					return false;
				if ((phi.GetIncomingValue(0) != phi.GetIncomingValue(1)) && (phi.GetIncomingValue(0) is Constant) && (phi.GetIncomingValue(1) is Constant))
					return true;
			}
		}
		return false;
	}

	bool TrySplit(CallBase call)
	{
		if ((call.mNumArgs == 0) || !CanSplit(call))
			return false;
		let block = call.mParent;
		let blocks = block.GetPredecessors(.. scope .());
		if (blocks[0] != blocks[1])
		{
			let first = scope Pred(blocks[1]), second = scope Pred(blocks[0]);
			let stopAt = mTree.GetNode(block)?.mIDom.mBlock;
			for (let pred in Pred[2](first, second))
			{
				RecordCondition(call, pred.mBlock, block, pred);
				RecordConditions(call, pred, stopAt);
			}
			if (!first.mConditions.IsEmpty || !second.mConditions.IsEmpty)
			{
				Split(call, scope Pred[](first, second));
				return true;
			}
		}
		if (!IsPredicatedOnPhi(call))
			return false;
		Split(call, scope Pred[](scope .(blocks[0]), scope .(blocks[1])));
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mThreshold = analyses.GetOption("callsite-splitting-duplication-threshold", 5);
		bool changed = false;
		let blocks = scope List<BasicBlock>();
		for (let block in func.Blocks)
			blocks.Add(block);
		for (let block in blocks)
		{
			let end = block.Terminator;
			var inst = block.FirstNonPhi;
			while (inst != end)
			{
				let call = inst as CallBase;
				inst = inst.mNext;
				if ((call == null) || Local.IsTriviallyDead(call, library))
					continue;
				let callee = call.CalledFunction;
				if ((callee == null) || callee.IsDeclaration)
					continue;
				let isMustTail = call.mTailKind == .MustTail;
				changed |= TrySplit(call);
				if (isMustTail)
					break;
			}
		}
		if (!changed)
			return .All();
		return PreservedAnalyses.None().Preserve<DominatorTree>();
	}
}
