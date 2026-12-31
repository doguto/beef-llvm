// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/PredicateInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

struct PredicateConstraint
{
	public CmpPredicate mPredicate;
	public Value mOtherOp;
}

/// Why something is known about a copy of a value.
class PredicateFact
{
	/// The value before any copies, and the one this copy was made of, which is what the condition refers to.
	public Value mOriginal, mRenamed;
	public Value mCondition;
	/// Set for facts from an assumption, which hold after it.
	public CallBase mAssume;
	/// Else they hold along this edge.
	public BasicBlock mFrom, mTo;
	public bool mIsTrueEdge = true;
	/// For an edge of a switch.
	public ConstantInt mCaseValue;

	/// What the copy satisfies.
	public PredicateConstraint? Constraint
	{
		get
		{
			if (mCaseValue != null)
			{
				if (mCondition != mRenamed)
					return null;
				return .() { mPredicate = .IEQ, mOtherOp = mCaseValue };
			}
			if (mCondition == mRenamed)
				return .() { mPredicate = .IEQ, mOtherOp = mIsTrueEdge ? ConstantInt.True(mCondition.mType) : ConstantInt.False(mCondition.mType) };
			if (Match(mCondition, m_NUWTrunc(m_Specific(mRenamed))))
				return .() { mPredicate = mIsTrueEdge ? .INE : .IEQ, mOtherOp = Constant.NullValue(mRenamed.mType) };
			let compare = mCondition as CmpInst;
			if (compare == null)
				return null;
			PredicateConstraint result;
			if (compare.GetOperand(0) == mRenamed)
				result = .() { mPredicate = compare.mPredicate, mOtherOp = compare.GetOperand(1) };
			else if (compare.GetOperand(1) == mRenamed)
				result = .() { mPredicate = compare.mPredicate.Swapped, mOtherOp = compare.GetOperand(0) };
			else
				return null;
			if (!mIsTrueEdge)
				result.mPredicate = result.mPredicate.Inverse;
			return result;
		}
	}
}

/// Gives values a new name wherever a branch, switch or assumption says something about them.
/// The copies are bitcasts to the same type, which whoever builds this has to remove again.
class PredicateInfo
{
	/// Bounds the work for long chains of conditions.
	const int cMaxConditions = 8;

	/// Where something is within a block.
	enum Place
	{
		First,
		Middle,
		/// Uses by phis of successors.
		Last
	}

	/// A use, or a fact for which there may be a copy, in the order of the dominator tree.
	struct Entry
	{
		public int mDFSIn, mDFSOut;
		public Place mPlace;
		public Use* mUse;
		public PredicateFact mFact;
		public int mOrder;
		/// The copy, once it was needed.
		public Value mCopy;
	}

	IRFunction mFunc;
	DominatorTree mTree;
	List<PredicateFact> mFacts = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Value, List<PredicateFact>> mFactsOf = new .() ~ DeleteDictionaryAndValues!(_);
	List<Value> mToRename = new .() ~ delete _;
	Dictionary<Instruction, PredicateFact> mCopies = new .() ~ delete _;

	public this(IRFunction func, DominatorTree tree, AssumptionCache assumptions)
	{
		mFunc = func;
		mTree = tree;
		tree.UpdateDFSNumbers();
		for (let block in func.Blocks)
		{
			if (!tree.IsReachable(block))
				continue;
			let end = block.Terminator;
			if ((end.mOpcode == .Br) && (end.NumSuccessors == 2) && (end.GetSuccessor(0) != end.GetSuccessor(1)))
				ProcessBranch(end);
			else if (end.mOpcode == .Switch)
				ProcessSwitch(end);
		}
		for (let assume in assumptions.GetAssumptions(.. scope .()))
		{
			if (tree.IsReachable(assume.mParent))
				ProcessConditions(assume.GetOperand(0), true, scope () => new PredicateFact() { mAssume = assume });
		}
		for (let value in mToRename)
			RenameUses(value);
	}

	public PredicateFact GetFact(Instruction inst) => mCopies.TryGetValue(inst, let fact) ? fact : null;

	/// Puts the original values back.
	public void RemoveCopies()
	{
		for (var block = mFunc.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; )
			{
				let next = inst.mNext;
				if ((inst.mOpcode == .BitCast) && mCopies.ContainsKey(inst))
				{
					inst.ReplaceAllUsesWith(inst.GetOperand(0));
					inst.EraseFromParent();
				}
				inst = next;
			}
		}
		mCopies.Clear();
	}

	void AddFact(Value value, PredicateFact fact)
	{
		fact.mOriginal = value;
		mFacts.Add(fact);
		if (mFactsOf.TryAdd(value, ?, var facts))
		{
			*facts = new .();
			mToRename.Add(value);
		}
		(*facts).Add(fact);
	}

	/// With a single use, which is that in the condition, there is nothing to gain.
	static bool ShouldRename(Value value) => ((value is Instruction) || (value is Argument)) && !value.HasOneUse;

	/// Everything that follows when the condition is true, or false.
	void ProcessConditions(Value condition, bool isTrue, delegate PredicateFact() makeFact)
	{
		let worklist = scope List<Value>() { condition };
		let visited = scope HashSet<Value>();
		while (!worklist.IsEmpty)
		{
			let part = worklist.PopBack();
			if (!visited.Add(part))
				continue;
			if (visited.Count > cMaxConditions)
				break;
			Value a = null, b = null;
			if (isTrue ? Match(part, m_LogicalAnd(m_Value(ref a), m_Value(ref b))) : Match(part, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
			{
				worklist.Add(b);
				worklist.Add(a);
			}
			let values = scope List<Value>() { part };
			if (let compare = part as CmpInst)
			{
				if (compare.GetOperand(0) != compare.GetOperand(1))
				{
					values.Add(compare.GetOperand(0));
					values.Add(compare.GetOperand(1));
				}
			}
			else if (Match(part, m_NUWTrunc(m_Value(ref a))))
				values.Add(a);
			for (let value in values)
			{
				if (!ShouldRename(value))
					continue;
				let fact = makeFact();
				fact.mCondition = part;
				AddFact(value, fact);
			}
		}
	}

	void ProcessBranch(Instruction branch)
	{
		for (int i < 2)
		{
			let block = branch.mParent, successor = branch.GetSuccessor(i);
			if (successor != block)
				ProcessConditions(branch.GetOperand(0), i == 0, scope () => new PredicateFact() { mFrom = block, mTo = successor, mIsTrueEdge = i == 0 });
		}
	}

	void ProcessSwitch(Instruction end)
	{
		let condition = end.GetOperand(0);
		if (!ShouldRename(condition))
			return;
		let numEdges = scope Dictionary<BasicBlock, int>();
		for (let successor in end.mParent.GetSuccessors(.. scope .()))
		{
			if (numEdges.TryAdd(successor, ?, let count))
				*count = 0;
			(*count)++;
		}
		for (int i < end.NumCases)
		{
			let target = end.GetCaseBlock(i);
			if (numEdges[target] == 1)
				AddFact(condition, new .() { mFrom = end.mParent, mTo = target, mCaseValue = (.)end.GetCaseValue(i), mCondition = condition });
		}
	}

	static (BasicBlock mFrom, BasicBlock mTo) GetEdge(Entry entry)
	{
		if (entry.mUse == null)
			return (entry.mFact.mFrom, entry.mFact.mTo);
		let phi = (PHINode)entry.mUse.mUser;
		return (phi.GetIncomingBlock(entry.mUse.OperandIndex / 2), phi.mParent);
	}

	int Compare(Entry a, Entry b)
	{
		if (a.mDFSIn != b.mDFSIn)
			return a.mDFSIn <=> b.mDFSIn;
		if (a.mPlace != b.mPlace)
			return a.mPlace <=> b.mPlace;
		switch (a.mPlace)
		{
		case .First: return 0;
		case .Last:
			// By the edge, and copies before the uses they are for.
			let order = mTree.GetNode(GetEdge(a).mTo).mDFSIn <=> mTree.GetNode(GetEdge(b).mTo).mDFSIn;
			return (order != 0) ? order : ((a.mUse != null) ? 1 : 0) <=> ((b.mUse != null) ? 1 : 0);
		case .Middle:
			// The copy goes right after the assumption.
			let first = (a.mUse != null) ? (Instruction)a.mUse.mUser : a.mFact.mAssume.mNext;
			let second = (b.mUse != null) ? (Instruction)b.mUse.mUser : b.mFact.mAssume.mNext;
			return (first == second) ? 0 : (first.ComesBefore(second) ? -1 : 1);
		}
	}

	bool IsInScope(Entry top, Entry entry)
	{
		if (top.mPlace != .Last)
			return (entry.mDFSIn >= top.mDFSIn) && (entry.mDFSOut <= top.mDFSOut);
		// A copy for phis is only good for those along its edge.
		if (entry.mUse == null)
			return (entry.mPlace == .Last) && (GetEdge(top) == GetEdge(entry));
		if (!(entry.mUse.mUser is PHINode) || (GetEdge(entry).mFrom != top.mFact.mFrom))
			return false;
		return mTree.EdgeDominates(top.mFact.mFrom, top.mFact.mTo, entry.mUse);
	}

	void AddEntry(List<Entry> entries, BasicBlock block, Entry entry)
	{
		// Unreachable blocks are of no interest.
		if (let node = mTree.GetNode(block))
		{
			var entry;
			entry.mDFSIn = node.mDFSIn;
			entry.mDFSOut = node.mDFSOut;
			entries.Add(entry);
		}
	}

	/// Goes through copies and uses in dominator tree order with a stack of the copies in scope.
	/// Copies are only created once a use needs them.
	void RenameUses(Value value)
	{
		let entries = scope List<Entry>();
		for (let fact in mFactsOf[value])
		{
			if (fact.mAssume != null)
				AddEntry(entries, fact.mAssume.mParent, .() { mPlace = .Middle, mFact = fact });
			else if (fact.mTo.SinglePredecessor == null)
				AddEntry(entries, fact.mFrom, .() { mPlace = .Last, mFact = fact });
			else
				AddEntry(entries, fact.mTo, .() { mPlace = .First, mFact = fact });
		}
		for (let use in value.Uses)
		{
			let user = use.mUser as Instruction;
			// Lifetimes have to refer to the allocation itself.
			if ((user == null) || user.IsLifetimeStartOrEnd)
				continue;
			if (let phi = user as PHINode)
				AddEntry(entries, phi.GetIncomingBlock(use.OperandIndex / 2), .() { mPlace = .Last, mUse = use });
			else
				AddEntry(entries, user.mParent, .() { mPlace = .Middle, mUse = use });
		}
		// Equal ones keep their order.
		for (var entry in ref entries)
			entry.mOrder = @entry.Index;
		entries.Sort(scope (a, b) => { let order = Compare(a, b); return (order != 0) ? order : a.mOrder <=> b.mOrder; });

		int counter = 0;
		let stack = scope List<Entry>();
		for (let entry in entries)
		{
			while (!stack.IsEmpty && !IsInScope(stack.Back, entry))
				stack.PopBack();
			if (entry.mFact != null)
				stack.Add(entry);
			else if (!stack.IsEmpty)
			{
				if (stack.Back.mCopy == null)
					Materialize(stack, value, ref counter);
				entry.mUse.Set(stack.Back.mCopy);
			}
		}
	}

	/// Creates all copies on the stack that do not exist yet, each of the one below.
	void Materialize(List<Entry> stack, Value value, ref int counter)
	{
		int start = stack.Count;
		while ((start > 0) && (stack[start - 1].mCopy == null))
			start--;
		let source = (start == 0) ? value : stack[start - 1].mCopy;
		for (int i = start; i < stack.Count; i++)
		{
			let operand = (i == 0) ? value : stack[i - 1].mCopy;
			let fact = stack[i].mFact;
			fact.mRenamed = source;
			let copy = new Instruction(.BitCast, operand.mType);
			copy.AddOperand(operand);
			// For an edge before the branch, and else right after the assumption.
			if (fact.mAssume == null)
				copy.InsertBefore(fact.mFrom.Terminator);
			else
				copy.InsertBefore(fact.mAssume.mNext);
			if (fact.mAssume == null)
				mFunc.mSymbols.SetName(copy, scope $"{operand.Name}.{counter++}");
			mCopies[copy] = fact;
			stack[i].mCopy = copy;
		}
	}
}
