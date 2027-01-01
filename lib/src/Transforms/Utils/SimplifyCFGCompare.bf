// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (comparisons of a value with constants)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Takes comparisons of one value apart that are combined by "or", or by "and" if they ask for inequality.
class ConstantComparisons
{
	DataLayout mLayout;
	/// Null if the condition has another form.
	public Value mCompared;
	/// One operand that is something else.
	public Value mExtra;
	public List<ConstantInt> mValues = new .() ~ delete _;
	public int mNumCompares;
	/// The condition holds for the values, not for all others.
	public bool mIsEqual;
	bool mIgnoreFirst;
	bool mSeveralCompared;

	public this(Instruction condition, DataLayout layout)
	{
		mLayout = layout;
		Gather(condition);
		if ((mCompared != null) || !mSeveralCompared)
			return;
		// Maybe the first one is the odd one out.
		mExtra = null;
		mValues.Clear();
		mNumCompares = 0;
		mIgnoreFirst = true;
		Gather(condition);
	}

	/// Pointers may be compared with null and with integers that got cast.
	public static ConstantInt GetConstantInt(Value value, DataLayout layout)
	{
		let result = value as ConstantInt;
		if ((result != null) || !(value is Constant) || !value.mType.IsPointer)
			return result;
		if (layout.HasUnstablePointers(value.mType.AddressSpace))
			return null;
		let context = value.Context;
		let type = layout.GetIntPtrType(value.mType);
		if (value is ConstantPointerNull)
			return (.)context.GetInt(type, 0);
		if (let expression = value as ConstantExpr)
		{
			let source = (expression.mOpcode == .IntToPtr) ? expression.GetOperand(0) as ConstantInt : null;
			if (source != null)
				return (.)context.GetInt(type, source.mValue.ZExtOrTrunc(type.BitWidth));
		}
		return null;
	}

	bool SetCompared(Value value)
	{
		if (mIgnoreFirst)
		{
			mIgnoreFirst = false;
			return false;
		}
		if ((mCompared != null) && (mCompared != value))
		{
			mSeveralCompared = true;
			return false;
		}
		mCompared = value;
		return true;
	}

	/// Adds the values that a comparison holds for, or does not hold for without isEqual.
	bool AddCompare(Instruction condition, bool isEqual)
	{
		var inst = condition;
		var isEqual;
		if (Match(inst, m_Not(m_Instruction(ref inst))))
			isEqual = !isEqual;
		let context = inst.Context;
		Value value = null;
		if (Match(inst, m_NUWTrunc(m_Value(ref value))))
		{
			if (!SetCompared(value))
				return false;
			mNumCompares++;
			mValues.Add((.)context.GetInt(value.mType, isEqual ? 1 : 0));
			return true;
		}
		let compare = inst as CmpInst;
		let constant = (inst.mOpcode == .ICmp) ? GetConstantInt(inst.GetOperand(1), mLayout) : null;
		if (constant == null)
			return false;
		let operand = compare.GetOperand(0);
		let bits = constant.mValue;
		APInt mask = default;
		if (compare.mPredicate == (isEqual ? .IEQ : .INE))
		{
			// instcombine fuses comparisons with two values that differ in one bit:
			// (x & ~bit) == y   ->   x == y || x == (y | bit), if y does not have the bit
			// (x | bit) == y    ->   x == y || x == (y & ~bit), if y has the bit
			APInt? other = null;
			if (Match(operand, m_And(m_Value(ref value), m_APInt(ref mask))) && (~mask).IsPowerOf2 && ((bits & mask) == bits))
				other = bits | ~mask;
			else if (Match(operand, m_Or(m_Value(ref value), m_APInt(ref mask))) && mask.IsPowerOf2 && ((bits | mask) == bits))
				other = bits & ~mask;
			if (!SetCompared((other != null) ? value : operand))
				return false;
			mValues.Add(constant);
			if (other != null)
				mValues.Add((.)context.GetInt(constant.mType, other.Value));
			mNumCompares++;
			return true;
		}

		// Small ranges, like x < 3.
		var span = ConstantRange.MakeExactICmpRegion(compare.mPredicate, bits);
		var candidate = operand;
		if (Match(operand, m_Add(m_Value(ref value), m_APInt(ref mask))))
		{
			span = span.Subtract(mask);
			candidate = value;
		}
		if (!isEqual)
			span = span.Inverse();
		if (span.IsSizeLargerThan(8) || span.IsEmptySet || !SetCompared(candidate))
			return false;
		var current = span.Lower;
		repeat
		{
			mValues.Add((.)context.GetInt(constant.mType, current));
			current = SimplifyCFG.[Friend]Plus(current, 1);
		}
		while (current != span.Upper);
		mNumCompares++;
		return true;
	}

	bool MatchChain(Value value, bool isEqual, ref Value a, ref Value b) =>
		isEqual ? Match(value, m_LogicalOr(m_Value(ref a), m_Value(ref b))) : Match(value, m_LogicalAnd(m_Value(ref a), m_Value(ref b)));

	void Gather(Instruction condition)
	{
		Value a = null, b = null;
		if (MatchChain(condition, true, ref a, ref b))
			mIsEqual = true;
		else if (MatchChain(condition, false, ref a, ref b))
			mIsEqual = false;
		else
			return;
		let stack = scope List<Value>()..Add(a)..Add(b);
		let visited = scope HashSet<Value>()..Add(condition)..Add(a)..Add(b);
		while (!stack.IsEmpty)
		{
			let value = stack.PopBack();
			if (let inst = value as Instruction)
			{
				if (MatchChain(inst, mIsEqual, ref a, ref b))
				{
					if (visited.Add(b))
						stack.Add(b);
					if (visited.Add(a))
						stack.Add(a);
					continue;
				}
				if (AddCompare(inst, mIsEqual))
					continue;
			}
			if (mExtra != null)
			{
				mCompared = null;
				return;
			}
			mExtra = value;
		}
	}
}

extension SimplifyCFG
{
	/// Where a terminator goes for a value.
	struct ValueCase : this(ConstantInt mValue, BasicBlock mDest);

	/// The value that a terminator only compares with constants for equality, or null.
	Value GetComparedValue(Instruction terminator)
	{
		Value value = null;
		if (terminator.mOpcode == .Switch)
		{
			// Do not make quadratically large tables.
			if (!terminator.mParent.HasNPredecessorsOrMore(128 / terminator.NumSuccessors))
				value = terminator.GetOperand(0);
		}
		else if (terminator.IsConditional && terminator.GetOperand(0).HasOneUse)
		{
			let condition = terminator.GetOperand(0) as Instruction;
			if (condition?.mOpcode == .ICmp)
			{
				if (((CmpInst)condition).mPredicate.IsEquality && (ConstantComparisons.GetConstantInt(condition.GetOperand(1), mLayout) != null))
					value = condition.GetOperand(0);
			}
			else if ((condition?.mOpcode == .Trunc) && condition.mFlags.HasFlag(.NUW))
				value = condition.GetOperand(0);
		}
		let cast = value as Instruction;
		if (cast?.mOpcode == .PtrToInt)
		{
			let pointer = cast.GetOperand(0);
			if (!mLayout.HasUnstablePointers(pointer.mType.AddressSpace) && (cast.mType == mLayout.GetIntPtrType(pointer.mType)))
				return pointer;
		}
		return value;
	}

	/// Returns the block for all other values.
	BasicBlock GetCases(Instruction terminator, List<ValueCase> cases)
	{
		if (terminator.mOpcode == .Switch)
		{
			for (int i < terminator.NumCases)
				cases.Add(.(terminator.GetCaseValue(i), terminator.GetCaseBlock(i)));
			return terminator.SwitchDefault;
		}
		let condition = (Instruction)terminator.GetOperand(0);
		bool isEqual = false;
		ConstantInt value;
		if (let compare = condition as CmpInst)
		{
			isEqual = compare.mPredicate == .IEQ;
			value = ConstantComparisons.GetConstantInt(compare.GetOperand(1), mLayout);
		}
		else
			value = (.)condition.Context.GetInt(condition.GetOperand(0).mType, 0);
		cases.Add(.(value, terminator.GetSuccessor(isEqual ? 0 : 1)));
		return terminator.GetSuccessor(isEqual ? 1 : 0);
	}

	static void RemoveCasesTo(BasicBlock dest, List<ValueCase> cases) => cases.RemoveAll(scope (item) => item.mDest == dest);

	/// The only predecessor compares the same value, so some cases are known already.
	bool SimplifyEqualityComparisonWithOnlyPredecessor(Instruction terminator, BasicBlock pred)
	{
		let predValue = GetComparedValue(pred.Terminator);
		if ((predValue == null) || (predValue != GetComparedValue(terminator)))
			return false;
		let block = terminator.mParent;
		let predCases = scope List<ValueCase>(), cases = scope List<ValueCase>();
		let predDefault = GetCases(pred.Terminator, predCases);
		RemoveCasesTo(predDefault, predCases);
		let ownDefault = GetCases(terminator, cases);
		RemoveCasesTo(ownDefault, cases);
		let builder = scope FoldingBuilder(terminator);

		if (predDefault == block)
		{
			// The values that went elsewhere cannot come here.
			let dead = scope HashSet<ConstantInt>();
			for (let item in predCases)
				dead.Add(item.mValue);
			bool overlaps = false;
			for (let item in cases)
				overlaps |= dead.Contains(item.mValue);
			if (!overlaps)
				return false;
			if (terminator.mOpcode == .Br)
			{
				builder.Br(ownDefault);
				cases[0].mDest.RemovePredecessor(block, true);
				EraseTerminatorAndDCECond(terminator);
				return true;
			}
			let profile = scope SwitchProfile(terminator);
			for (int i = terminator.NumCases - 1; i >= 0; i--)
			{
				if (!dead.Contains(terminator.GetCaseValue(i)))
					continue;
				terminator.GetCaseBlock(i).RemovePredecessor(block, true);
				profile.RemoveCase(i);
			}
			return true;
		}

		// Otherwise the value is known, if there is just one that comes here.
		ConstantInt value = null;
		for (let item in predCases)
		{
			if (item.mDest != block)
				continue;
			if (value != null)
				return false;
			value = item.mValue;
		}
		var dest = ownDefault;
		for (let item in cases)
		{
			if (item.mValue != value)
				continue;
			dest = item.mDest;
			break;
		}
		bool isKept = false;
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			if ((successor == dest) && !isKept)
				isKept = true;
			else
				successor.RemovePredecessor(block, true);
		}
		builder.Br(dest);
		EraseTerminatorAndDCECond(terminator);
		return true;
	}

	/// With the weight for the other values first.
	static void GetCaseWeights(Instruction terminator, List<uint64> weights)
	{
		ProfData.Extract(terminator, weights);
		if ((terminator.mOpcode == .Br) && ((terminator.GetOperand(0) as CmpInst)?.mPredicate == .IEQ) && !weights.IsEmpty)
			Swap!(weights[0], weights[weights.Count - 1]);
	}

	/// Merges the comparisons of a block into that at the end of a predecessor.
	void FoldValueComparisonIntoPredecessor(Instruction terminator, ref Value compared, Instruction predTerminator)
	{
		let block = terminator.mParent, pred = predTerminator.mParent;
		let context = terminator.Context;
		let cases = scope List<ValueCase>(), predCases = scope List<ValueCase>();
		let ownDefault = GetCases(terminator, cases);
		var predDefault = GetCases(predTerminator, predCases);
		// Successors that the predecessor gets, once per edge.
		let newSuccessors = scope List<BasicBlock>();

		let weights = scope List<uint64>(), ownWeights = scope List<uint64>();
		var predHasWeights = ProfData.HasBranchWeights(predTerminator), hasWeights = ProfData.HasBranchWeights(terminator);
		if (predHasWeights)
		{
			GetCaseWeights(predTerminator, weights);
			if (weights.Count != predCases.Count + 1)
				predHasWeights = hasWeights = false;
		}
		else if (hasWeights)
		{
			for (int i <= predCases.Count)
				weights.Add(1);
		}
		if (hasWeights)
		{
			GetCaseWeights(terminator, ownWeights);
			if (ownWeights.Count != cases.Count + 1)
				predHasWeights = hasWeights = false;
		}
		else if (predHasWeights)
		{
			for (int i <= cases.Count)
				ownWeights.Add(1);
		}
		let useWeights = predHasWeights || hasWeights;
		void RemovePredCase(int index)
		{
			if (useWeights)
			{
				weights[index + 1] = weights.Back;
				weights.PopBack();
			}
			predCases[index] = predCases.Back;
			predCases.PopBack();
		}

		if (predDefault == block)
		{
			// The predecessor's cases come first. What is left goes by the cases here.
			let handled = scope HashSet<ConstantInt>();
			for (int i = 0; i < predCases.Count;)
			{
				if (predCases[i].mDest != block)
				{
					handled.Add(predCases[i++].mValue);
					continue;
				}
				if (useWeights)
					weights[0] += weights[i + 1];
				RemovePredCase(i);
			}
			if (predDefault != ownDefault)
			{
				predDefault.RemovePredecessor(pred, true);
				predDefault = ownDefault;
				newSuccessors.Add(ownDefault);
			}
			let numFromPred = weights.Count;
			uint64 total = 0;
			for (int i < cases.Count)
			{
				if (handled.Contains(cases[i].mValue) || (cases[i].mDest == ownDefault))
					continue;
				predCases.Add(cases[i]);
				newSuccessors.Add(cases[i].mDest);
				if (useWeights)
				{
					weights.Add(weights[0] &* ownWeights[i + 1]);
					total &+= ownWeights[i + 1];
				}
			}
			if (useWeights)
			{
				total &+= ownWeights[0];
				for (int i = 1; i < numFromPred; i++)
					weights[i] = weights[i] &* total;
				weights[0] = weights[0] &* ownWeights[0];
			}
		}
		else
		{
			// Only the values of some cases come here.
			let handled = scope List<(ConstantInt value, uint64 weight)>();
			let positions = scope Dictionary<ConstantInt, int>();
			for (int i = 0; i < predCases.Count;)
			{
				if (predCases[i].mDest != block)
				{
					i++;
					continue;
				}
				positions[predCases[i].mValue] = handled.Count;
				handled.Add((predCases[i].mValue, useWeights ? weights[i + 1] : 0));
				RemovePredCase(i);
			}
			void AddCase(uint64 weight, ValueCase item)
			{
				if (useWeights)
					weights.Add(weight);
				predCases.Add(item);
				newSuccessors.Add(item.mDest);
			}
			for (let item in cases)
			{
				if (!positions.TryGetValue(item.mValue, let position) || (handled[position].value == null))
					continue;
				AddCase(handled[position].weight, item);
				handled[position].value = null;
			}
			handled.RemoveAll(scope (item) => item.value == null);
			handled.Sort(scope (a, b) => a.value.mValue.ULt(b.value.mValue) ? -1 : 1);
			for (let item in handled)
				AddCase(item.weight, .(item.value, ownDefault));
		}
		for (let successor in newSuccessors)
			AddPredecessor(successor, pred, block);

		let builder = scope FoldingBuilder(predTerminator);
		if (compared.mType.IsPointer)
			compared = builder.Cast(.PtrToInt, compared, mLayout.GetIntPtrType(compared.mType), "magicptr");
		let inst = new Instruction(.Switch, context.VoidType, compared, predDefault);
		builder.Insert(inst);
		inst.DebugLoc = predTerminator.DebugLoc;
		inst.ReserveCases(predCases.Count);
		for (let item in predCases)
			inst.AddCase(item.mValue, item.mDest);
		if (useWeights)
			ProfData.SetFitted(inst, weights, false, true);
		EraseTerminatorAndDCECond(predTerminator);

		// Edges back to this block mean that nothing can change any more: a loop without an end.
		BasicBlock loop = null;
		for (int i < inst.NumSuccessors)
		{
			if (inst.GetSuccessor(i) != block)
				continue;
			if (loop == null)
			{
				loop = new BasicBlock(context);
				block.mFunc.Insert(loop, null);
				block.mFunc.mSymbols.SetName(loop, "infloop");
				loop.Insert(new Instruction(.Br, context.VoidType, loop));
			}
			inst.SetSuccessor(i, loop);
		}
	}

	bool FoldValueComparisonIntoPredecessors(Instruction terminator)
	{
		let block = terminator.mParent;
		var compared = GetComparedValue(terminator);
		bool changed = false;
		let preds = scope List<BasicBlock>();
		let seen = scope HashSet<BasicBlock>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (seen.Add(pred))
				preds.Add(pred);
		}
		while (!preds.IsEmpty)
		{
			let pred = preds.PopBack();
			let predTerminator = pred.Terminator;
			if ((pred == block) || (GetComparedValue(predTerminator) != compared))
				continue;
			let failed = scope List<BasicBlock>();
			if (!CanMergeTerminators(terminator, predTerminator, failed))
			{
				BasicBlock[1] blocks = .(block);
				for (let successor in failed)
				{
					if (BasicBlockUtils.SplitBlockPredecessors(successor, blocks, ".fold.split") == null)
						return false;
				}
			}
			FoldValueComparisonIntoPredecessor(terminator, ref compared, predTerminator);
			changed = true;
		}
		return changed;
	}

	/// Makes a switch of a branch on several comparisons of a value.
	bool SimplifyBranchOnICmpChain(Instruction branch)
	{
		let condition = branch.GetOperand(0) as Instruction;
		if (condition == null)
			return false;
		let compares = scope ConstantComparisons(condition, mLayout);
		var compared = compares.mCompared;
		if ((compared == null) || (compares.mNumCompares <= 1))
			return false;
		// From the largest value to the smallest.
		let values = compares.mValues;
		values.Sort(scope (a, b) => (a == b) ? 0 : a.mValue.ULt(b.mValue) ? 1 : -1);
		for (int i = values.Count - 1; i > 0; i--)
		{
			if (values[i] == values[i - 1])
				values.RemoveAt(i);
		}
		// The branch for the extra condition would not be worth it.
		if ((compares.mExtra != null) && (values.Count < 2))
			return false;
		uint64 edgeWeight = 0, defaultWeight = 0;
		let hasProfile = ProfData.Extract(branch, out edgeWeight, out defaultWeight);
		var edge = branch.GetSuccessor(0), otherwise = branch.GetSuccessor(1);
		if (!compares.mIsEqual)
		{
			Swap!(edge, otherwise);
			Swap!(edgeWeight, defaultWeight);
		}
		var block = branch.mParent;
		let builder = scope FoldingBuilder(branch);
		if (compares.mExtra != null)
		{
			let rest = BasicBlockUtils.SplitBlock(block, branch, null, null, "switch.early.test");
			let old = block.Terminator;
			builder.SetInsertPoint(old);
			builder.mLocation = old.DebugLoc;
			// The switch would not have looked at poison.
			var extra = compares.mExtra;
			if (!ValueTracking.IsGuaranteedNotToBeUndefOrPoison(extra, mAssumptions, branch))
				extra = builder.Insert(new Instruction(.Freeze, extra.mType, extra));
			let test = compares.mIsEqual ? builder.CondBr(extra, edge, rest) : builder.CondBr(extra, rest, edge);
			ProfData.SetUnknownIfProfiled(test, "simplifycfg");
			old.EraseFromParent();
			AddPredecessor(edge, block, rest);
			block = rest;
		}
		builder.SetInsertPoint(branch);
		builder.mLocation = branch.DebugLoc;
		let context = branch.Context;
		if (compared.mType.IsPointer)
			compared = builder.Cast(.PtrToInt, compared, mLayout.GetIntPtrType(compared.mType), "magicptr");
		if ((values.Front.mValue - values.Back.mValue).LimitedValue() == (uint64)(values.Count - 1))
		{
			let range = ConstantRange.GetNonEmpty(values.Back.mValue, Plus(values.Front.mValue, 1));
			CmpPredicate predicate = default;
			APInt limit = default, offset = default;
			range.GetEquivalentICmp(ref predicate, ref limit, ref offset);
			var value = compared;
			if (!offset.IsZero)
				value = builder.Binary(.Add, value, context.GetInt(compared.mType, offset));
			let compare = builder.Compare(predicate, value, context.GetInt(compared.mType, limit));
			let result = builder.CondBr(compare, edge, otherwise);
			if (hasProfile)
				ProfData.Set(result, uint64[2](edgeWeight, defaultWeight));
		}
		else
		{
			let inst = new Instruction(.Switch, context.VoidType, compared, otherwise);
			builder.Insert(inst);
			inst.ReserveCases(values.Count);
			for (let value in values)
				inst.AddCase(value, edge);
			if (hasProfile)
			{
				let weights = scope List<uint64>()..Add(defaultWeight);
				for (int i < values.Count)
					weights.Add(edgeWeight / (uint64)values.Count);
				ProfData.Set(inst, weights);
			}
			for (let phi in edge.Phis)
			{
				let value = phi.GetValueFor(block);
				for (int i < values.Count - 1)
					phi.AddIncoming(value, block);
			}
		}
		EraseTerminatorAndDCECond(branch);
		return true;
	}

	/// A block after a switch that only compares the same value with one constant, maybe to select something, can be
	/// another case of the switch.
	bool SimplifyUncondBranchWithICmp(CmpInst compare, Instruction select)
	{
		let block = compare.mParent;
		if ((block.mFirst is PHINode) || !compare.HasOneUse || ((select != null) && !select.HasOneUse))
			return false;
		let pred = block.SinglePredecessor;
		if ((pred == null) || (pred.Terminator.mOpcode != .Switch))
			return false;
		let context = block.Context;
		let value = (ConstantInt)compare.GetOperand(1);
		Value ifTrue = context.GetBool(true), ifFalse = context.GetBool(false);
		Instruction result = compare;
		if (select != null)
		{
			if (select.GetOperand(0) != compare)
				return false;
			ifTrue = select.GetOperand(1);
			ifFalse = select.GetOperand(2);
			result = select;
		}
		let user = (Instruction)result.mUseList.mUser;
		let inst = pred.Terminator;
		if (inst.GetOperand(0) != compare.GetOperand(0))
			return false;
		// Only one case leads here, so the value is known.
		if (inst.SwitchDefault != block)
		{
			compare.SetOperand(0, inst.FindCaseDest(block));
			if (let simplified = InstructionSimplify.Simplify(compare, SimplifyQuery(mLayout, compare)))
			{
				compare.ReplaceAllUsesWith(simplified);
				compare.EraseFromParent();
			}
			return Again();
		}
		// The value has a case of its own.
		if (inst.FindCaseValue(value) >= 0)
		{
			compare.ReplaceAllUsesWith(context.GetBool(compare.mPredicate != .IEQ));
			compare.EraseFromParent();
			return Again();
		}
		// Only for the one phi node of the next block.
		let successor = block.Terminator.GetSuccessor(0);
		let phi = user as PHINode;
		if ((phi == null) || (phi != successor.mFirst) || (phi.mNext is PHINode))
			return false;
		if (compare.mPredicate == .INE)
			Swap!(ifTrue, ifFalse);
		result.ReplaceAllUsesWith(ifFalse);
		select?.EraseFromParent();
		compare.EraseFromParent();

		let edge = new BasicBlock(context);
		block.mFunc.Insert(edge, block);
		block.mFunc.mSymbols.SetName(edge, "switch.edge");
		{
			// The new case gets half of the weight.
			let profile = scope SwitchProfile(inst);
			uint64? weight = profile.GetWeight(0);
			if (weight != null)
			{
				weight = (weight.Value + 1) >> 1;
				profile.SetWeight(0, weight);
			}
			profile.AddCase(value, edge, weight);
		}
		let jump = new Instruction(.Br, context.VoidType, successor);
		edge.Insert(jump);
		jump.DebugLoc = inst.DebugLoc;
		phi.AddIncoming(ifTrue, edge);
		return true;
	}
}
