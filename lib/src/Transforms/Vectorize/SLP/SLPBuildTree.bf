// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::buildTree
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	/// The edge of a node that holds a part of the scalars of its gathered user.
	const int cPartEdge = -1;

	/// Construct a vectorizable tree that starts at the roots, ignoring users for the purpose of scheduling and extraction that are in the list.
	public void BuildTree(List<Value> roots, HashSet<Value> userIgnoreList = null)
	{
		DeleteTree();
		if (userIgnoreList != null)
			mUserIgnoreList = userIgnoreList;
		if (AllSameType(roots))
			BuildTreeRec(roots, 0, .());
	}

	/// Tries to build split node.
	bool TrySplitNode(List<Value> values, InstructionsState state, int depth, EdgeInfo user)
	{
		let op1 = scope List<Value>(), op2 = scope List<Value>();
		let order = scope List<int32>();
		if (!CanBuildSplitNode(values, state, op1, op2, order))
			return false;
		let entry = NewTreeEntry(values, .SplitVectorize, null, state, user, default, order);
		for (int i < 2)
		{
			let operand = (i == 0) ? op1 : op2;
			let opState = GetSameOpcode(operand);
			entry.mCombinedEntriesWithIndices.Add((mTree.Count, (i == 0) ? 0 : op1.Count));
			// Build gather node for loads, they will be gathered later.
			if (opState.IsValid && ((opState.mMainOp.mOpcode == .Load) || (GetSameValuesTreeEntry(opState.mMainOp, operand, true) != null)))
				NewGatherTreeEntry(operand, opState, .(entry, i));
			else
				BuildTreeRec(operand, depth, .(entry, i));
		}
		return true;
	}

	static bool AreOnlyConstsWithPHIs(Span<Value> values)
	{
		bool areConsts = false;
		for (let value in values)
		{
			if (value is PoisonValue)
				continue;
			if (value is Constant)
				areConsts = true;
			else if (!(value is PHINode))
				return false;
		}
		return areConsts;
	}

	/// The values, which are operands of the entry, and the operands of the instruction that has the operand at the index, have enough bits for a
	/// half sized type.
	void CheckExtraBitWidth(TreeEntry entry, int index, Instruction main, bool withDemandedBits = false)
	{
		let operand = main.GetOperand(index);
		int numSignBits = ValueTracking.ComputeNumSignBits(operand, mLayout, mAssumptions, null, mDominators);
		if (withDemandedBits && (operand is Instruction))
			numSignBits = Math.Max(numSignBits, mDemandedBits.GetDemandedBits((Instruction)operand).CountLeadingZeros());
		if (numSignBits * 2 >= (int)mLayout.SizeInBits(operand.mType))
			mExtraBitWidthNodes.Add(GetOperandEntry(entry, index).mIdx);
	}

	void BuildOperandNodes(TreeEntry entry, int depth, int count)
	{
		for (int i < count)
			BuildTreeRec(entry.GetOperand(i), depth + 1, .(entry, i));
	}

	/// Reorder operands if reordering would enable vectorization.
	void ReorderInstructionOperands(List<Value> values, List<List<Value>> operands, InstructionsState state)
	{
		let reordered = scope VLOperands(values, operands, state, this);
		reordered.Reorder();
		for (int i < 2)
		{
			for (int lane < values.Count)
				operands[i][lane] = reordered.GetValue(i, lane);
		}
	}

	/// This is the recursive part of BuildTree.
	void BuildTreeRec(Span<Value> original, int depth, EdgeInfo user)
	{
		let values = scope List<Value>();
		values.AddRange(original);
		let reuses = scope List<int32>();
		if (AreOnlyConstsWithPHIs(values))
		{
			NewGatherTreeEntry(values, .Invalid, user);
			return;
		}
		var legality = GetScalarsVectorizationLegality(values, depth, user, false);
		var state = legality.mState;
		if (!legality.mIsLegal)
		{
			if (legality.mTrySplitVectorize)
			{
				let (main, alt) = GetMainAltOpsNoStateVL(values);
				// Last chance to try to vectorize alternate node.
				if ((main != null) && (alt != null) && TrySplitNode(values, .(main, alt), depth, user))
					return;
			}
			if (!state.IsValid)
				legality = GetScalarsVectorizationLegality(values, depth, user, true);
			if (!legality.mIsLegal)
			{
				if (legality.mTryToFindDuplicates)
					TryToFindDuplicates(values, reuses, state, user);
				NewGatherTreeEntry(values, state, user, reuses);
				return;
			}
			state = legality.mState;
		}
		// FIXME: investigate if there are profitable cases for 4 and less values.
		if (state.IsAltShuffle && TrySplitNode(values, state, depth, user))
			return;
		// Check that every instruction appears once in this bundle.
		if (!TryToFindDuplicates(values, reuses, state, user, true))
		{
			NewGatherTreeEntry(values, state, user, reuses);
			return;
		}
		// Perform specific checks for each particular instruction kind.
		let order = scope List<int32>();
		let pointers = scope List<Value>();
		let entryState = GetScalarsVectorizationState(state, values, user.IsValid && (user.mUserTE.mState == .ScatterVectorize), order, pointers);
		if (entryState == .NeedToGather)
		{
			NewGatherTreeEntry(values, state, user, reuses);
			return;
		}
		let main = state.mMainOp;
		let schedule = GetBlockScheduling(main.mParent);
		let uniqueValues = scope SetVector<Value>();
		for (let value in values)
			uniqueValues.Add(value);
		if (!schedule.TryScheduleBundle(uniqueValues.mItems, state, user, let bundle))
		{
			// Last chance to try to vectorize alternate node.
			if (state.IsAltShuffle && reuses.IsEmpty && TrySplitNode(values, state, depth, user))
				return;
			NewGatherTreeEntry(values, state, user, reuses);
			mNonScheduledFirst.Add(values[0]);
			if ((state.Opcode == .Load) && (schedule.mRegionSize < schedule.mRegionSizeLimit))
				RegisterNonVectorizableLoads(values);
			return;
		}
		let operands = scope List<List<Value>>();
		defer { ClearAndDeleteItems!(operands); }
		BuildOperands(state, values, operands);
		TreeEntry NewEntry(Span<int32> entryReuses, Span<int32> entryOrder = default, EntryState newState = .Vectorize)
		{
			return NewTreeEntry(values, newState, bundle, state, user, entryReuses, entryOrder);
		}
		let opcode = state.IsAltShuffle ? Opcode.ShuffleVector : state.Opcode;
		switch (opcode)
		{
		case .PHI:
			let entry = NewEntry(reuses);
			entry.SetOperands(operands);
			// Postpone PHI nodes creation
			let phiOps = scope List<int>();
			for (int i < operands.Count)
			{
				if (operands[i].IsEmpty)
					continue;
				let opState = GetSameOpcode(operands[i]);
				if (!opState.IsValid || (opState.Opcode != .PHI) || opState.IsAltShuffle)
					BuildTreeRec(operands[i], depth + 1, .(entry, i));
				else
					phiOps.Add(i);
			}
			for (let i in phiOps)
				BuildTreeRec(operands[i], depth + 1, .(entry, i));
		case .ExtractValue, .ExtractElement:
			if (!order.IsEmpty)
				FixupOrderingIndices(order);
			// This is a special case, as it does not gather, but at the same time we are not extending this function towards the operands.
			NewEntry(reuses, order).SetOperands(operands);
		case .InsertElement:
			let indices = scope List<(int index, int lane)>();
			for (int i < values.Count)
				indices.Add((GetElementIndex(values[i]).Value, i));
			StableSort.Sort(indices, scope (a, b) => a.index <=> b.index);
			FillMask(order, values.Count, (.)values.Count);
			bool isIdentity = true;
			for (int i < values.Count)
			{
				order[indices[i].lane] = (.)i;
				isIdentity &= indices[i].lane == i;
			}
			if (isIdentity)
				order.Clear();
			let entry = NewEntry(default, order);
			entry.SetOperands(operands);
			BuildTreeRec(entry.GetOperand(1), depth + 1, .(entry, 1));
		case .Load:
			FixupOrderingIndices(order);
			let isScatter = entryState == .ScatterVectorize;
			let entry = NewEntry(reuses, isScatter ? default : order, entryState);
			if (!order.IsEmpty && !isScatter)
			{
				let mask = scope List<int32>();
				InversePermutation(order, mask);
				ReorderScalars(operands[0], mask);
			}
			entry.SetOperands(operands);
			if (isScatter)
				BuildTreeRec(pointers, depth + 1, .(entry, 0));
		case .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc, .BitCast:
			let (previousMax, previousMin) = mCastMaxMinBWSizes ?? (0, uint32.MaxValue);
			let size = (int)mLayout.SizeInBits(main.mType), sourceSize = (int)mLayout.SizeInBits(main.GetOperand(0).mType);
			if ((opcode == .ZExt) || (opcode == .SExt))
				mCastMaxMinBWSizes = (Math.Max(size, previousMax), Math.Min(sourceSize, previousMin));
			else if (opcode == .Trunc)
				mCastMaxMinBWSizes = (Math.Max(sourceSize, previousMax), Math.Min(size, previousMin));
			let entry = NewEntry(reuses);
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, main.NumOperands);
			if (opcode == .Trunc)
				mExtraBitWidthNodes.Add(GetOperandEntry(entry, 0).mIdx);
			else if ((opcode == .SIToFP) || (opcode == .UIToFP))
				CheckExtraBitWidth(entry, 0, main, true);
		case .ICmp, .FCmp:
			let predicate = ((CmpInst)main).mPredicate;
			let entry = NewEntry(reuses);
			if (((CmpInst)main).IsCommutative)
				// Commutative predicate - collect + sort operands of the instructions so that each side is more likely to have the same opcode.
				ReorderInstructionOperands(values, operands, state);
			else
			{
				// Collect operands - commute if it uses the swapped predicate.
				for (int i < values.Count)
				{
					if (!(values[i] is PoisonValue) && (((CmpInst)values[i]).mPredicate != predicate))
						Swap!(operands[0][i], operands[1][i]);
				}
			}
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, 2);
			if (opcode == .ICmp)
			{
				CheckExtraBitWidth(entry, 0, main);
				CheckExtraBitWidth(entry, 1, main);
			}
		case .Select, .FNeg, .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor,
			.Freeze:
			let entry = NewEntry(reuses);
			if (main.IsBinaryOp && IsCommutative(main))
				ReorderInstructionOperands(values, operands, state);
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, main.NumOperands);
		case .GetElementPtr:
			let entry = NewEntry(reuses);
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, operands.Count);
		case .Store:
			if (!order.IsEmpty)
				FixupOrderingIndices(order);
			let entry = NewEntry(reuses, order);
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, 1);
		case .Call:
			let call = (CallBase)main;
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			let entry = NewEntry(reuses);
			if (IsCommutative(main))
				ReorderInstructionOperands(values, operands, state);
			entry.SetOperands(operands);
			for (int i < call.mNumArgs)
			{
				// For scalar operands no need to create an entry since no need to vectorize it.
				if (!VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
					BuildTreeRec(entry.GetOperand(i), depth + 1, .(entry, i));
			}
		case .ShuffleVector:
			let entry = NewEntry(reuses);
			let compare = main as CmpInst;
			bool areAllCommutative = true;
			for (let value in values)
				areAllCommutative &= (compare == null) || (value is PoisonValue) || ((CmpInst)value).IsCommutative;
			if (!areAllCommutative)
			{
				let alternate = (CmpInst)state.mAltOp;
				// Collect operands - commute if it uses the swapped predicate or alternate operation.
				for (int i < values.Count)
				{
					if (values[i] is PoisonValue)
						continue;
					let inst = (CmpInst)values[i];
					let base_ = IsAlternateInstruction(inst, compare, alternate) ? alternate : compare;
					if (base_.mPredicate == inst.mPredicate.Swapped)
						Swap!(operands[0][i], operands[1][i]);
				}
				entry.SetOperands(operands);
				BuildOperandNodes(entry, depth, 2);
				return;
			}
			if (main.IsBinaryOp || (compare != null))
				ReorderInstructionOperands(values, operands, state);
			entry.SetOperands(operands);
			BuildOperandNodes(entry, depth, main.NumOperands);
		default:
			Runtime.FatalError("slp-vectorizer: unexpected vectorization of the instructions");
		}
	}

	bool IsMainInstruction(Instruction inst, Instruction main, Instruction alt) => InstructionsState(main, alt).GetMatchingMainOpOrAltOp(inst) == main;

	bool IsAlternateInstruction(Instruction inst, Instruction main, Instruction alt)
	{
		if (let compare = main as CmpInst)
		{
			let current = (CmpInst)inst;
			if (IsCmpSameOrSwapped(compare, current))
				return false;
			if (IsCmpSameOrSwapped((CmpInst)alt, current))
				return true;
			return (compare.mPredicate != current.mPredicate) && (compare.mPredicate != current.mPredicate.Swapped);
		}
		return InstructionsState(main, alt).GetMatchingMainOpOrAltOp(inst) == alt;
	}
}
