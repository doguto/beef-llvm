// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: InstructionsCompatibilityAnalysis, getScalarsVectorizationLegality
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
	/// Checks if the opcode is supported as the main opcode for copyable elements.
	static bool IsSupportedCopyableOpcode(Opcode opcode)
	{
		switch (opcode)
		{
		case .Add, .Sub, .LShr, .Shl, .SDiv, .UDiv, .And, .Or, .Xor, .FAdd, .FSub, .FMul, .FDiv: return true;
		default: return false;
		}
	}

	static bool IsAnyOperandOf(HashSet<Value> operands, List<Instruction> insts)
	{
		for (let inst in insts)
		{
			if (operands.Contains(inst))
				return true;
		}
		return false;
	}

	/// Identifies the best candidate value, which represents main opcode operation. Currently the best candidate is the instruction with the
	/// parent block with the highest DFS incoming number (block, that dominates other).
	Instruction FindMainInstruction(Span<Value> values)
	{
		BasicBlock parent = null;
		// Exclude operands instructions immediately to improve compile time, it will be unable to schedule anyway.
		let operands = scope HashSet<Value>();
		let opcodes = scope List<Opcode>();
		let candidates = scope List<List<Instruction>>();
		defer { ClearAndDeleteItems!(candidates); }
		bool anyUndef = false;
		for (let value in values)
		{
			let inst = value as Instruction;
			if (inst == null)
			{
				anyUndef |= value is UndefValue;
				continue;
			}
			if (!mDominators.IsReachable(inst.mParent))
				continue;
			if (!candidates.IsEmpty && (parent != inst.mParent))
			{
				if (mDominators.GetNode(parent).mDFSIn >= mDominators.GetNode(inst.mParent).mDFSIn)
					continue;
				opcodes.Clear();
				ClearAndDeleteItems!(candidates);
				operands.Clear();
			}
			parent = inst.mParent;
			var index = opcodes.IndexOf(inst.mOpcode);
			if (index < 0)
			{
				index = opcodes.Count;
				opcodes.Add(inst.mOpcode);
				candidates.Add(new .());
			}
			candidates[index].Add(inst);
			for (let operand in inst.Operands)
				operands.Add(operand);
		}
		int bestCount = 0;
		Instruction main = null;
		bool isUsedOutside = false;
		for (let insts in candidates)
		{
			bool areUsedOutside = true;
			for (let inst in insts)
				areUsedOutside &= IsUsedOutsideBlock(inst);
			if (isUsedOutside && !areUsedOutside)
				continue;
			if (!isUsedOutside && areUsedOutside)
				bestCount = 0;
			// If have inner dependencies - skip.
			if ((insts.Count < bestCount) || (!areUsedOutside && IsAnyOperandOf(operands, insts)))
				continue;
			isUsedOutside = areUsedOutside;
			for (let inst in insts)
			{
				let opcode = inst.mOpcode;
				if (anyUndef && (opcode.IsIntDivRem || (opcode == .FDiv) || (opcode == .FRem) || (opcode == .Call)))
					continue;
				if (IsSupportedCopyableOpcode(opcode) && (!DoesNotNeedToBeScheduled(inst) || !IsVectorized(inst)))
				{
					main = inst;
					bestCount = insts.Count;
					break;
				}
			}
		}
		// Do not match, if any copyable is a terminator from the same block as the main operation.
		if (main != null)
		{
			for (let value in values)
			{
				let inst = value as Instruction;
				if ((inst != null) && (inst.mParent == main.mParent) && inst.IsTerminator)
					return null;
			}
		}
		return main;
	}

	static void AssignOperands(List<List<Value>> operands, int count, int size, Value value)
	{
		for (int i < count)
		{
			let list = new List<Value>();
			for (int j < size)
				list.Add(value);
			operands.Add(list);
		}
	}

	/// Builds operands for the original instructions.
	void BuildOriginalOperands(InstructionsState state, Span<Value> values, List<List<Value>> operands)
	{
		let main = state.mMainOp;
		let count = values.Length;
		switch (state.IsAltShuffle ? Opcode.ShuffleVector : state.Opcode)
		{
		case .PHI:
			// Keeps the reordered operands to avoid code duplication.
			BuildPHIOperands((PHINode)main, values, operands);
		case .ExtractValue, .ExtractElement:
			// This is a special case, as it does not gather, but at the same time we are not extending BuildTreeRec towards the operands.
			AssignOperands(operands, 1, count, main.GetOperand(0));
		case .InsertElement:
			AssignOperands(operands, 2, count, null);
			for (int i < count)
			{
				operands[0][i] = ((Instruction)values[i]).GetOperand(0);
				operands[1][i] = ((Instruction)values[i]).GetOperand(1);
			}
		case .Load:
			AssignOperands(operands, 1, count, PoisonValue.Get(((MemoryInst)main).Pointer.mType));
			for (int i < count)
			{
				if (IsOpcode(values[i], .Load))
					operands[0][i] = ((MemoryInst)values[i]).Pointer;
			}
		case .GetElementPtr:
			AssignOperands(operands, 2, count, null);
			// Need to cast all indices to the same type before vectorization to avoid crash. Required to be able to find correct matches between
			// different gather nodes and reuse the vectorized values rather than trying to gather them again.
			var type = main.GetOperand(1).mType;
			for (let value in values)
			{
				if ((value is GetElementPtrInst) && (((Instruction)value).GetOperand(1).mType != main.GetOperand(1).mType))
					type = mLayout.GetIndexType(main.GetOperand(0).mType.ScalarType);
			}
			for (int i < count)
			{
				let gep = values[i] as GetElementPtrInst;
				if (gep == null)
				{
					operands[0][i] = values[i];
					operands[1][i] = Constant.NullValue(type);
					continue;
				}
				operands[0][i] = gep.GetOperand(0);
				let index = gep.GetOperand(1);
				if (let number = index as ConstantInt)
					operands[1][i] = ConstantFolding.ConstantFoldIntegerCast(number, type, number.mValue.IsNegative, mLayout);
				else
					operands[1][i] = index;
			}
		case .Call:
			let call = (CallBase)main;
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			for (int i < call.mNumArgs)
			{
				if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
					continue;
				let list = new List<Value>();
				operands.Add(list);
				for (let value in values)
					list.Add((value is Instruction) ? ((Instruction)value).GetOperand(i) : PoisonValue.Get(main.GetOperand(i).mType));
			}
		case .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc, .BitCast, .ICmp, .FCmp, .Select, .FNeg,
			.Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor, .Freeze, .Store,
			.ShuffleVector:
			AssignOperands(operands, main.NumOperands, count, null);
			for (int i < count)
			{
				let inst = values[i] as Instruction;
				let converted = scope List<Value>();
				if (inst != null)
					state.ConvertTo(inst, converted);
				for (let operand in operands)
					operand[i] = (inst != null) ? converted[@operand.Index] : PoisonValue.Get(main.GetOperand(@operand.Index).mType);
			}
		default:
			Runtime.FatalError("slp-vectorizer: unexpected vectorization of the instructions");
		}
	}

	/// Generates the list of operands for the new nodes, in which copyable values are represented as idempotent instructions.
	void BuildOperands(InstructionsState state, Span<Value> values, List<List<Value>> operands)
	{
		if (!state.AreInstructionsWithCopyableElements)
		{
			BuildOriginalOperands(state, values, operands);
			return;
		}
		let main = state.mMainOp;
		// For Add, it is 0. For Or, it should choose between false and the operand itself, since V or V == V.
		let identity = ConstantExpr.BinOpIdentity(main.mOpcode, main.mType, !main.IsCommutative);
		AssignOperands(operands, main.NumOperands, values.Length, null);
		for (int i < values.Length)
		{
			let converted = scope List<Value>();
			if (values[i] is PoisonValue)
				converted.AddRange(scope Value[](values[i], values[i]));
			else if (!state.IsCopyableElement(values[i]))
				state.ConvertTo((Instruction)values[i], converted);
			else
				converted.AddRange(scope Value[](values[i], identity));
			for (int j < converted.Count)
				operands[j][i] = converted[j];
		}
	}

	/// The index of the best pair, if the values are a candidate.
	bool IsRootPair(Value v1, Value v2)
	{
		if ((v1 != v2) && (v1 is PHINode))
			return false;
		let i1 = v1 as Instruction, i2 = v2 as Instruction;
		if ((i1 != null) && (i2 != null) && (i1.mOpcode == i2.mOpcode) && (i1.mParent != i2.mParent))
			return false;
		return FindBestRootPair(scope (Value first, Value second)[]((v1, ((i1 != null) || (i2 != null)) ? v2 : v1))) >= 0;
	}

	/// The operand is constant, (almost) a splat or has a chance to be vectorized itself.
	bool IsCopyableOperandVectorizable(Span<Value> values)
	{
		if (AllConstant(values) || IsSplat(values))
			return true;
		// Check if it is "almost" splat, i.e. has >= 4 elements and only single one is different.
		if (values.Length >= 4)
		{
			let counters = scope Dictionary<Value, int>();
			for (let value in values)
			{
				if (value is UndefValue)
					continue;
				counters.TryAdd(value, 0);
				counters[value]++;
			}
			if (counters.Count == 2)
			{
				for (let count in counters.Values)
				{
					if (count == 1)
						return true;
				}
			}
		}
		// First operand not a constant or splat? Last attempt - check for potential vectorization.
		let state = BuildInstructionsState(values, true);
		if (!state.IsValid || ((state.Opcode == .PHI) && !AllSameBlock(values)))
			return false;
		int numCopyables = 0;
		for (let value in values)
		{
			if (state.IsCopyableElement(value))
				numCopyables++;
		}
		return numCopyables <= values.Length / 2;
	}

	/// Checks if the values are compatible operations, with or without "copyable" elements.
	public InstructionsState BuildInstructionsState(Span<Value> values, bool tryCopyables, bool withProfitabilityCheck = false, bool skipSameCodeCheck = false)
	{
		if (!skipSameCodeCheck && AllSameBlock(values))
		{
			let state = GetSameOpcode(values);
			if (state.IsValid)
				return state;
		}
		if (!mOptions.mVectorizeCopyableElements || !tryCopyables)
			return .Invalid;
		let main = FindMainInstruction(values);
		if (main == null)
			return .Invalid;
		let state = InstructionsState(main, main, true);
		if (!withProfitabilityCheck)
			return state;
		// Check if it is profitable to vectorize the instruction.
		let operands = scope List<List<Value>>();
		defer { ClearAndDeleteItems!(operands); }
		BuildOperands(state, values, operands);
		let count = values.Length;
		if (count == 2)
		{
			// Check if the operands allow better vectorization.
			let first = operands[0], second = operands[1];
			if (!(IsRootPair(first[0], first[1]) && IsRootPair(second[0], second[1])) &&
				!(IsCommutative(main) && IsRootPair(first[0], second[1]) && IsRootPair(second[0], first[1])))
				return .Invalid;
			let scalarCost = InstructionCostOf(main, .RecipThroughput);
			let vectorCost = mTarget.GetArithmeticInstrCost(main.mOpcode, GetWidenedType(main.mType, count), .RecipThroughput);
			return (vectorCost > scalarCost) ? .Invalid : state;
		}
		int numCopyables = 0;
		bool areCopyablesPhis = true;
		for (let value in values)
		{
			if (!state.IsCopyableElement(value))
				continue;
			numCopyables++;
			areCopyablesPhis &= value is PHINode;
		}
		if (numCopyables < count / 2)
			return state;
		// Too many phi copyables - exit.
		if (areCopyablesPhis && ((numCopyables >= count - count / 24) || ((numCopyables >= count - 1) && (count > 4)) ||
			(numCopyables >= cMaxPHINumOperands)))
			return .Invalid;
		// Check profitability if number of copyables > half of the values.
		// 1. Reorder operands for better matching.
		if (IsCommutative(main))
		{
			for (let operand in operands)
			{
				// Make instructions the first operands, and constants the second operands.
				if ((!(operand[0] is Instruction) && (operand.Back is Instruction)) || (operand[0] is Constant))
					Swap!(operand[0], operand[operand.Count - 1]);
			}
		}
		// 2. Check, if operands can be vectorized.
		int numInsts = 0;
		for (let value in operands.Back)
		{
			if (value is Instruction)
				numInsts++;
		}
		return ((numInsts > 1) || !IsCopyableOperandVectorizable(operands[0])) ? .Invalid : state;
	}

	/// Describes whether and how scalars can be vectorized.
	struct ScalarsVectorizationLegality
	{
		public InstructionsState mState;
		public bool mIsLegal;
		public bool mTryToFindDuplicates;
		public bool mTrySplitVectorize;

		public this(InstructionsState state, bool isLegal, bool tryToFindDuplicates = true, bool trySplitVectorize = false)
		{
			mState = state;
			mIsLegal = isLegal;
			mTryToFindDuplicates = tryToFindDuplicates;
			mTrySplitVectorize = trySplitVectorize;
		}
	}

	/// GEPs with one index in one block and other values that are not scheduled: the pointers of a masked gather.
	bool AreScatterGEPsInSameBlock(Span<Value> values, TreeEntry user)
	{
		if ((user == null) || (user.mState != .ScatterVectorize) || !values[0].mType.IsPointer || (values.Length <= 2))
			return false;
		BasicBlock block = null;
		for (let value in values)
		{
			let gep = value as GetElementPtrInst;
			if (gep == null)
			{
				if (!DoesNotNeedToBeScheduled(value))
					return false;
				continue;
			}
			if (block == null)
				block = gep.mParent;
			if ((block != gep.mParent) || (gep.NumOperands != 2))
				return false;
		}
		return (block != null) && PointerDistance.SortPtrAccesses(values, user.MainOp.mType, mLayout, mEvolution, scope .());
	}

	static Instruction AsSingleUse(Value value) => value.HasOneUse ? value as Instruction : null;

	/// A zext or sext, with a single use, of a load with a single use.
	static bool IsExtendedLoad(Value value, Opcode opcode)
	{
		let inst = AsSingleUse(value);
		if ((inst == null) || ((inst.mOpcode != .ZExt) && (inst.mOpcode != .SExt)) || (inst.mOpcode != opcode))
			return false;
		let load = AsSingleUse(inst.GetOperand(0));
		return (load != null) && (load.mOpcode == .Load);
	}

	/// If alternate op node with 2 elements with gathered operands - do not vectorize.
	bool IsNotProfitableForVectorization(InstructionsState state, Span<Value> values, int depth)
	{
		if (!state.IsAltShuffle || (values.Length > 2) || (mTree.Count < mOptions.mMinTreeSize))
			return false;
		if (depth >= mOptions.mRecursionMaxDepth - 1)
			return true;
		// Check if all operands are extracts, part of vector node or can build a regular vectorize node.
		int sum = 0;
		bool areAllFew = true;
		for (let value in values)
		{
			int count = 0;
			for (let operand in ((Instruction)value).Operands)
			{
				if ((operand is Instruction) || IsVectorLikeInstWithConstOps(operand))
					count++;
			}
			sum += count;
			areAllFew &= count < 2;
		}
		let isCommutative = IsCommutative(state.mMainOp) || IsCommutative(state.mAltOp);
		if (isCommutative ? (sum < 2) : areAllFew)
			return true;
		let i1 = (Instruction)values[0], i2 = (Instruction)values[values.Length - 1];
		let numOperands = state.mMainOp.NumOperands;
		int numGood = 0;
		for (int i < numOperands)
		{
			if (FindBestRootPair(scope (Value first, Value second)[]((i1.GetOperand(i), i2.GetOperand(i))), cScoreSplat) >= 0)
				numGood++;
		}
		if (numGood >= numOperands / 2)
			return false;
		if (numOperands > 2)
			return true;
		if (isCommutative)
		{
			// Check permuted operands.
			for (int i < numOperands)
			{
				if (FindBestRootPair(scope (Value first, Value second)[]((i1.GetOperand(i), i2.GetOperand((i + 1) % numOperands))), cScoreSplat) >= 0)
					return false;
			}
		}
		return true;
	}

	/// The scalars of an alternate node, some of which are vectorized already, are cheaper to gather.
	bool PreferScalarizedAltNode(Span<Value> values)
	{
		let count = values.Length;
		APInt extracted = .((.)count, 0);
		APInt notVectorized = .AllOnes((.)count);
		for (int i < count)
		{
			let inst = values[i] as Instruction;
			if ((inst == null) || DoesNotNeedToBeScheduled(inst))
				continue;
			bool areExtracts = true;
			for (let operand in inst.Operands)
				areExtracts &= IsOpcode(operand, .ExtractElement);
			if (areExtracts)
				continue;
			if (IsVectorized(inst))
				notVectorized.ClearBit((.)i);
			else if (!HasOneUser(inst) && !AreAllUsersVectorized(inst, mUserIgnoreList))
				extracted.SetBit((.)i);
		}
		if (notVectorized.IsAllOnes)
			return false;
		if (count == 2)
			return true;
		// Rough cost estimation, if the vector code (+ potential extracts) is more profitable than the scalar + buildvector.
		let type = values[0].mType;
		let vectorType = GetWidenedType(type, count);
		let kind = TargetCostKind.RecipThroughput;
		return ShuffleCost(.PermuteTwoSrc, vectorType, default, kind) + ScalarizationOverhead(type, vectorType, extracted, false, true, kind) >
			ScalarizationOverhead(type, vectorType, notVectorized, true, false, kind, false);
	}

	/// Checks if the specified list of the instructions/values can be vectorized and fills required data before actual scheduling of the
	/// instructions.
	ScalarsVectorizationLegality GetScalarsVectorizationLegality(Span<Value> values, int depth, EdgeInfo user, bool tryCopyables)
	{
		var state = BuildInstructionsState(values, tryCopyables, true, tryCopyables);
		if (!state.IsValid)
		{
			if (!AreScatterGEPsInSameBlock(values, user.mUserTE))
				return .(state, false, true, true);
			// Reset the state to make it GetElementPtr kind of node.
			for (let value in values)
			{
				if (value is GetElementPtrInst)
				{
					state = GetSameOpcode(scope Value[](value));
					break;
				}
			}
		}
		// Don't handle vectors. Do not try to pack to avoid extra instructions here.
		if (!mOptions.mReVec && GetValueType(values[0]).IsVector)
			return .(state, false, false);
		// Check that all of the users of the scalars that we want to vectorize are schedulable.
		let main = state.mMainOp;
		let block = main.mParent;
		// Don't go into unreachable blocks. They may contain instructions with dependency cycles which confuse the final scheduling. Do not
		// vectorize EH and non-returning blocks, not profitable in most cases.
		if (block.IsEHPad || (block.Terminator?.mOpcode == .Unreachable) || !mDominators.IsReachable(block))
			return .(state, false);
		// Don't go into catchswitch blocks, which can happen with PHIs. Such blocks can only have PHIs and the catchswitch. There is no place to
		// insert a shuffle if we need to, so just avoid that issue.
		if (block.Terminator?.mOpcode == .CatchSwitch)
			return .(state, false, false);
		// Don't handle scalable vectors
		if ((state.Opcode == .ExtractElement) && main.GetOperand(0).mType.IsScalableVector)
			return .(state, false);
		// Gather if we hit the recursion depth limit, unless this is a load (or z/sext of a load), in which case peek through to include it in the
		// tree, without ballooning over-budget.
		if (depth >= mOptions.mRecursionMaxDepth)
		{
			bool areLoads = main.mOpcode == .Load;
			if (!areLoads)
			{
				areLoads = true;
				for (let value in values)
					areLoads &= IsExtendedLoad(value, state.Opcode);
			}
			if (state.IsAltShuffle || (values.Length < 4) || !areLoads)
				return .(state, false);
		}
		// Check if this is a duplicate of another entry.
		for (let entry in GetTreeEntries(main))
		{
			if (entry.IsSame(values))
				return .(state, false);
			bool isSubset = true;
			for (let value in values)
				isSubset &= (value is PoisonValue) || entry.mScalars.Contains(value) ||
					((state.Opcode == .PHI) && (value is PHINode) && (mLoops.GetLoop(block) != null) && IsVectorized(value));
			if (isSubset)
				return .(state, false);
		}
		// If all of the operands are identical or constant we have a simple solution. If we deal with insert/extract instructions, they all must
		// have constant indices, otherwise we should gather them, not try to vectorize.
		if (IsSplat(values) || (((main.mOpcode == .InsertElement) || (main.mOpcode == .ExtractValue) || (main.mOpcode == .ExtractElement)) &&
			!All(values, => IsVectorLikeInstWithConstOps)) || IsNotProfitableForVectorization(state, values, depth))
			return .(state, false);
		// Don't vectorize ephemeral values. Do not try to pack to avoid extra instructions here.
		for (let value in values)
		{
			if (mEphValues.Contains(value))
				return .(state, false, false);
		}
		// We now know that this is a vector of instructions of the same type from the same block. Check that none of the instructions in the
		// bundle are already in the tree and the node may be not profitable for the vectorization as the small alternate node.
		if (state.IsAltShuffle && PreferScalarizedAltNode(values))
			return .(state, false);
		// The reduction nodes (stored in the ignore list) also should stay scalar.
		if (mUserIgnoreList != null)
		{
			for (let value in values)
			{
				if (mUserIgnoreList.Contains(value))
					return .(state, false);
			}
		}
		return .(state, true);
	}
}
