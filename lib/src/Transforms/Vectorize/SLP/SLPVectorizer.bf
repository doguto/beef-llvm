// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: the pass, and where it finds the roots of trees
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

/// slp-vectorizer: combines independent scalar instructions into vector instructions, bottom up from stores, reductions, lists of compares,
/// inserted elements, phis and index computations.
class SLPVectorizerPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (analyses.GetOption("vectorize-slp", 1) == 0)
			return .All();
		// If the target claims to have no vector registers don't attempt vectorization.
		if (analyses.Get<TargetTransformInfo>(func).GetNumberOfRegisters(true) == 0)
			return .All();
		// Don't vectorize when the attribute NoImplicitFloat is used.
		if (func.HasFnAttribute(.NoImplicitFloat))
			return .All();
		let vectorizer = scope SLPVectorizer(func, analyses);
		return vectorizer.Run() ? .CFG() : .All();
	}
}

/// Lists of instructions by a value, in the order in which the values were found.
class InstructionLists
{
	public List<Value> mKeys = new .() ~ delete _;
	public Dictionary<Value, List<Instruction>> mLists = new .() ~ DeleteDictionaryAndValues!(_);

	public void Add(Value key, Instruction inst)
	{
		if (mLists.TryAdd(key, ?, var list))
		{
			*list = new .();
			mKeys.Add(key);
		}
		(*list).Add(inst);
	}

	public void Clear()
	{
		mKeys.Clear();
		ClearWithValues!(mLists);
	}
}

class SLPVectorizer : SLPBase
{
	const int cMaxPHINumOperands = 128;

	BoUpSLP mR ~ delete _;
	IRFunction mFunc;
	/// The store instructions in a basic block organized by base pointer.
	InstructionLists mStores = new .() ~ delete _;
	/// The getelementptr instructions in a basic block organized by base pointer.
	InstructionLists mGEPs = new .() ~ delete _;

	public this(IRFunction func, AnalysisManager analyses) : base(func, analyses)
	{
		mFunc = func;
		mR = new .(func, analyses);
	}

	// A general note: the vectorizer must use BoUpSLP.EraseInstruction to delete instructions.
	public bool Run()
	{
		bool changed = false;
		// Update DFS numbers now so that we can use them for ordering.
		mR.mDominators.UpdateDFSNumbers();
		// Scan the blocks in the function in post order.
		for (let block in GraphUtils.GetPostOrder(mFunc.mFirst, .. scope List<BasicBlock>()))
		{
			if (block.IsEHPad || (block.Terminator?.mOpcode == .Unreachable))
				continue;
			// Start new block - clear the list of reduction roots.
			mR.ClearReductionData();
			CollectSeedInstructions(block);
			// Vectorize trees that end at stores.
			if (!mStores.mKeys.IsEmpty)
				changed |= VectorizeStoreChains();
			// Vectorize trees that end at reductions.
			changed |= VectorizeChainsInBlock(block);
			// Vectorize the index computations of getelementptr instructions. This is primarily intended to catch gather-like idioms ending at
			// non-consecutive loads.
			if (!mGEPs.mKeys.IsEmpty)
				changed |= VectorizeGEPIndices();
		}
		if (changed)
			mR.OptimizeGatherSequence();
		return changed;
	}

	/// Collect store and getelementptr instructions and organize them according to the underlying object of their pointer operands.
	void CollectSeedInstructions(BasicBlock block)
	{
		mStores.Clear();
		mGEPs.Clear();
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			// Ignore store instructions that are volatile or have a pointer operand that doesn't point to a scalar type.
			if (inst.mOpcode == .Store)
			{
				let store = (MemoryInst)inst;
				if (store.IsSimple && IsValidElementType(store.GetOperand(0).mType))
					mStores.Add(ValueTracking.GetUnderlyingObject(store.Pointer), store);
			}
			// Ignore getelementptr instructions that have more than one index, a constant index, or a pointer operand that doesn't point to a scalar
			// type.
			else if ((inst.mOpcode == .GetElementPtr) && (inst.NumOperands == 2))
			{
				let index = inst.GetOperand(1);
				if (!(index is Constant) && IsValidElementType(index.mType) && !inst.mType.IsVector)
					mGEPs.Add(inst.GetOperand(0), inst);
			}
		}
	}

	/// Try to vectorize a list of operands.
	bool TryToVectorizeList(Span<Value> values, bool maxVFOnly = false)
	{
		if (values.Length < 2)
			return false;
		// Check that all of the parts are instructions of the same type, we permit an alternate opcode via InstructionsState.
		let state = GetSameOpcode(values);
		if (!state.IsValid)
			return false;
		let first = state.mMainOp;
		// Make sure invalid types (including vector type) are rejected before determining vectorization factor for scalar instructions.
		for (let value in values)
		{
			if (!IsOpcode(value, .InsertElement) && !IsValidElementType(value.mType))
				return false;
		}
		let scalarType = GetValueType(values[0]);
		let size = mR.GetVectorElementSize(first);
		let minVF = mR.GetMinVF(size);
		let maxVF = Math.Min(mR.GetMaximumVF(size, state.Opcode), Math.Max(GetFloorFullVectorNumberOfElements(scalarType, values.Length), minVF));
		if (maxVF < 2)
			return false;
		bool changed = false;
		int nextInst = 0;
		let maxInst = values.Length;
		let firstType = first.mType;
		for (int vf = maxVF; (nextInst + 1 < maxInst) && (vf >= minVF); vf = GetFloorFullVectorNumberOfElements(firstType, vf - 1))
		{
			// No actual vectorization should happen, if number of parts is the same as provided vectorization factor (i.e. the scalar type is used
			// for vector code during codegen).
			if (mTarget.GetNumberOfParts(GetWidenedType(scalarType, vf)) == vf)
				continue;
			for (int i = nextInst; i < maxInst; i++)
			{
				let actualVF = Math.Min(maxInst - i, vf);
				if (!HasFullVectorsOrPowerOf2(scalarType, actualVF))
					continue;
				if ((maxVFOnly && (actualVF < maxVF)) || ((vf > minVF) && (actualVF < vf)) || ((vf == minVF) && (actualVF < 2)))
					break;
				let ops = scope List<Value>();
				for (int j = i; (j < maxInst) && (ops.Count < actualVF); j++)
				{
					// Check that a previous iteration of this loop did not delete the Value.
					let inst = values[j] as Instruction;
					if ((inst == null) || !mR.IsDeleted(inst))
						ops.Add(values[j]);
				}
				// Not enough vectorizable instructions - exit.
				if (ops.Count != actualVF)
					break;
				mR.BuildTree(ops);
				if (mR.IsTreeTinyAndNotFullyVectorizable())
					continue;
				if (ComputeCost(!IsOpcode(ops[0], .InsertElement)) < -mOptions.CostThreshold)
				{
					mR.VectorizeTree();
					// Move to the next bundle.
					i += vf - 1;
					nextInst = i + 1;
					changed = true;
				}
			}
		}
		return changed;
	}

	// Aggregates

	static int? GetAggregateSize(Instruction insert)
	{
		int size = 1;
		var type = insert.mType;
		while (true)
		{
			if (type.IsStruct)
			{
				// check homogeneity
				let fields = type.mContained;
				if (fields.IsEmpty)
					return null;
				for (let field in fields)
				{
					if (field != fields[0])
						return null;
				}
				size *= fields.Count;
				type = fields[0];
			}
			else if (type.IsArray)
			{
				size *= (int)type.NumElements;
				type = type.ElementType;
			}
			else if (type.IsFixedVector)
				return size * (int)type.NumElements;
			else
				return (type.IsInteger || type.IsFloatingPoint || type.IsPointer || (type.mKind == .X86AMX) || type.IsVector) ? size : null;
		}
	}

	void FindBuildAggregateRec(Instruction start, List<Value> operands, List<Value> inserts, int offset)
	{
		var insert = start;
		repeat
		{
			let inserted = insert.GetOperand(1);
			let index = GetElementIndex(insert, offset);
			if (!index.HasValue || mR.IsDeleted(insert))
				return;
			if (IsInsert(inserted))
				FindBuildAggregateRec((Instruction)inserted, operands, inserts, index.Value);
			else
			{
				operands[index.Value] = inserted;
				inserts[index.Value] = insert;
			}
			insert = insert.GetOperand(0) as Instruction;
		}
		while ((insert != null) && IsInsert(insert) && insert.HasOneUse);
	}

	static bool IsInsert(Value value) => IsOpcode(value, .InsertElement) || IsOpcode(value, .InsertValue);

	/// Recognize construction of vectors like
	///  %ra = insertelement <4 x float> poison, float %s0, i32 0
	///  %rb = insertelement <4 x float> %ra, float %s1, i32 1
	///  %rc = insertelement <4 x float> %rb, float %s2, i32 2
	///  %rd = insertelement <4 x float> %rc, float %s3, i32 3
	/// starting from the last insertelement or insertvalue instruction. Also recognize homogeneous aggregates like {<2 x float>, <2 x float>},
	/// {{float, float}, {float, float}}, [2 x {float, float}] and so on.
	bool FindBuildAggregate(Instruction last, List<Value> operands, List<Value> inserts)
	{
		let size = GetAggregateSize(last);
		if (!size.HasValue)
			return false;
		for (int i < size.Value)
		{
			operands.Add(null);
			inserts.Add(null);
		}
		FindBuildAggregateRec(last, operands, inserts, 0);
		operands.RemoveAll(scope (value) => value == null);
		inserts.RemoveAll(scope (value) => value == null);
		return operands.Count >= 2;
	}

	static bool IsExtractOrUndef(Value value) => IsOpcode(value, .ExtractElement) || (value is UndefValue);

	bool VectorizeInsertInst(Instruction insert, bool maxVFOnly)
	{
		let operands = scope List<Value>(), inserts = scope List<Value>();
		if (insert.mOpcode == .InsertValue)
		{
			if ((mR.CanMapToVector(insert.mType) == 0) || !FindBuildAggregate(insert, operands, inserts) || (maxVFOnly && (operands.Count == 2)))
				return false;
			// Aggregate value is unlikely to be processed in vector register.
			return TryToVectorizeList(operands, maxVFOnly);
		}
		if (!FindBuildAggregate(insert, operands, inserts))
			return false;
		if (All(operands, => IsExtractOrUndef) && IsFixedVectorShuffle(operands, scope List<int32>(), mAssumptions).HasValue)
			return false;
		// Only 2 elements of buildvector, trying reduction first.
		return !(maxVFOnly && (inserts.Count == 2)) && TryToVectorizeList(inserts, maxVFOnly);
	}

	// Reductions

	/// Try and get a reduction instruction from a phi node: consider possible reductions if they come from either the block or a containing loop
	/// latch.
	Instruction GetReductionInstr(PHINode phi, BasicBlock block)
	{
		// There are situations where the reduction value is not dominated by the reduction phi. Vectorizing such cases has been reported to cause
		// miscompiles. See PR25787.
		Instruction IncomingFrom(BasicBlock from)
		{
			for (int i < 2)
			{
				if (phi.GetIncomingBlock(i) == from)
				{
					let inst = phi.GetIncomingValue(i) as Instruction;
					return ((inst != null) && mR.mDominators.Dominates(phi.mParent, inst.mParent)) ? inst : null;
				}
			}
			return null;
		}
		// Return the incoming value if it comes from the same BB as the phi node.
		if (let inst = IncomingFrom(block))
			return inst;
		// Otherwise, check whether we have a loop latch to look at. This reduction pattern occasionally turns up.
		let latch = mR.mLoops.GetLoop(block)?.Latch;
		return (latch != null) ? IncomingFrom(latch) : null;
	}

	static bool MatchReductionOp(Instruction inst, out Value op0, out Value op1)
	{
		op0 = op1 = null;
		var isMatch = inst.IsBinaryOp;
		switch (inst.IntrinsicID)
		{
		case .Maxnum, .Minnum, .Maximum, .Minimum, .Smax, .Smin, .Umax, .Umin: isMatch = true;
		default:
		}
		if (!isMatch)
			return false;
		op0 = inst.GetOperand(0);
		op1 = inst.GetOperand(1);
		return true;
	}

	/// We could have an initial reduction that is not an add.
	///  r *= v1 + v2 + v3 + v4
	/// In such a case start looking for a tree rooted in the first '+'. Returns the new root if found, which may be null if not an instruction.
	static Instruction TryGetSecondaryReductionRoot(PHINode phi, Instruction root)
	{
		let index = HorizontalReduction.GetFirstOperandIndex(root);
		let lhs = root.GetOperand(index), rhs = root.GetOperand(index + 1);
		return (lhs == phi) ? rhs as Instruction : (rhs == phi) ? lhs as Instruction : null;
	}

	static bool IsReductionCandidate(Instruction inst) => (inst.mOpcode == .Select) || MatchReductionOp(inst, ?, ?);

	/// Try to find horizontal reduction or otherwise, collect instructions for postponed vectorization attempts.
	bool VectorizeHorReduction(PHINode phi, Instruction root, BasicBlock block, WeakValueList postponed)
	{
		if (!mOptions.mVectorizeHor)
			return false;
		let tryOperandsAsNewSeeds = (phi != null) && root.IsBinaryOp;
		if ((root.mParent != block) || (root is PHINode))
			return false;
		// Start analysis starting from Root instruction. If horizontal reduction is found, try to vectorize it. If it is not a horizontal reduction
		// or vectorization is not possible or not effective, and currently analyzed instruction is a binary operation, try to vectorize the
		// operands, using pre-order DFS traversal order. If the operands were not vectorized, repeat the same procedure considering each operand as
		// a possible root of the horizontal reduction.
		// Interrupt the process if the Root instruction itself was vectorized or all sub-trees not higher that RecursionMaxDepth were
		// analyzed/vectorized. If a horizintal reduction was not matched or vectorized we collect instructions for possible later attempts for
		// vectorization.
		let queue = scope List<(Instruction inst, int level)>();
		int position = 0;
		// If we can find a secondary reduction root, use that instead.
		Instruction newRoot = null;
		if (tryOperandsAsNewSeeds && IsReductionCandidate(root) && (HorizontalReduction.KindOf(root) != .None))
			newRoot = TryGetSecondaryReductionRoot(phi, root);
		queue.Add((newRoot ?? root, 0));
		let visited = scope HashSet<Value>();
		bool result = false;
		while (position < queue.Count)
		{
			let (inst, level) = queue[position++];
			// Do not try to analyze instruction that has already been vectorized. This may happen when we vectorize instruction operands on a previous
			// iteration while stack was populated before that happened.
			if (mR.IsDeleted(inst))
				continue;
			Value vectorized = null;
			if (!mR.IsAnalyzedReductionRoot(inst) && IsReductionCandidate(inst))
			{
				let reduction = scope HorizontalReduction(mR);
				if (reduction.MatchAssociativeReduction(inst))
					vectorized = reduction.TryToReduce();
			}
			if (vectorized != null)
			{
				result = true;
				if (let vectorInst = vectorized as Instruction)
				{
					// Try to find another reduction.
					queue.Add((vectorInst, level));
					continue;
				}
				if (mR.IsDeleted(inst))
					continue;
			}
			else
			{
				// We could not vectorize the instruction so try to use it as a future seed.
				var seed = inst;
				if (tryOperandsAsNewSeeds && (seed == root))
				{
					seed = null;
					if (MatchReductionOp(root, let op0, let op1))
						seed = ((op0 == phi) ? op1 : op0) as Instruction;
					if (seed == null)
						break;
				}
				// Do not collect CmpInst or InsertElementInst/InsertValueInst as their analysis is done separately.
				if (!(seed is CmpInst) && !IsInsert(seed))
					postponed.Add(seed);
			}
			// Try to vectorize operands. Continue analysis for the instruction from the same basic block only to save compile time.
			if (level + 1 >= mOptions.mRecursionMaxDepth)
				continue;
			for (let operand in inst.Operands)
			{
				if (!visited.Add(operand))
					continue;
				let op = operand as Instruction;
				// Do not try to vectorize CmpInst operands, this is done separately.
				if ((op != null) && !(op is PHINode) && !(op is CmpInst) && !IsInsert(op) && !mR.IsDeleted(op) && (op.mParent == block))
					queue.Add((op, level + 1));
			}
		}
		return result;
	}

	/// Tries to reduce just two operands of a reduction operation, if that costs less than the operation.
	bool TryToReduceOperands(Instruction inst, Value op0, Value op1)
	{
		if (!IsReductionCandidate(inst))
			return false;
		let type = inst.mType;
		if (!IsValidElementType(type) || type.IsPointer)
			return false;
		let reduction = scope HorizontalReduction(mR, inst, scope Value[](op0, op1));
		if (!reduction.MatchReductionForOperands())
			return false;
		// Check the cost of operations.
		let vectorType = GetWidenedType(type, 2);
		let kind = TargetCostKind.RecipThroughput;
		let scalarCost = mTarget.GetScalarizationOverhead(vectorType, .AllOnes((.)GetNumElements(vectorType)), false, true, kind) +
			mTarget.GetInstructionCost(inst, kind);
		switch (HorizontalReduction.KindOf(inst))
		{
		case .Add, .Mul, .Or, .And, .Xor, .FAdd, .FMul:
		default: return false;
		}
		if (mTarget.GetArithmeticReductionCost(inst.mOpcode, vectorType, kind, inst.mFlags & .FastMath) >= scalarCost)
			return false;
		return reduction.TryToReduce() != null;
	}


	/// Try to vectorize trees that start at insertvalue instructions, compares and binary operations.
	bool TryToVectorize(Instruction inst)
	{
		if ((inst == null) || !(inst.IsBinaryOp || (inst is CmpInst)) || inst.mType.IsVector)
			return false;
		// Skip potential FMA candidates.
		if (((inst.mOpcode == .FAdd) || (inst.mOpcode == .FSub)) && mR.CanConvertToFMA(scope Value[](inst), GetSameOpcode(scope Value[](inst))).IsValid)
			return false;
		let block = inst.mParent;
		// Vectorize in current basic block only.
		let op0 = inst.GetOperand(0) as Instruction, op1 = inst.GetOperand(1) as Instruction;
		bool IsUsable(Instruction op) => (op != null) && (op.mParent == block) && !mR.IsDeleted(op);
		if (!IsUsable(op0) || !IsUsable(op1))
			return false;
		// First collect all possible candidates
		let candidates = scope List<(Value first, Value second)>();
		candidates.Add((op0, op1));
		bool IsUsableBinary(Value op) => (op is Instruction) && ((Instruction)op).IsBinaryOp && IsUsable((Instruction)op);
		if (op0.IsBinaryOp && op1.IsBinaryOp)
		{
			// Try to skip B.
			if (op1.HasOneUse)
			{
				if (IsUsableBinary(op1.GetOperand(0)))
					candidates.Add((op0, op1.GetOperand(0)));
				if (IsUsableBinary(op1.GetOperand(1)))
					candidates.Add((op0, op1.GetOperand(1)));
			}
			// Try to skip A.
			if (op0.HasOneUse)
			{
				if (IsUsableBinary(op0.GetOperand(0)))
					candidates.Add((op0.GetOperand(0), op1));
				if (IsUsableBinary(op0.GetOperand(1)))
					candidates.Add((op0.GetOperand(1), op1));
			}
		}
		if (candidates.Count == 1)
			return TryToReduceOperands(inst, op0, op1) || TryToVectorizeList(scope Value[](op0, op1));
		// We have multiple options. Try to pick the single best.
		let best = mR.FindBestRootPair(candidates);
		if (best < 0)
			return false;
		return ((best == 0) && TryToReduceOperands(inst, op0, op1)) || TryToVectorizeList(scope Value[](candidates[best].first, candidates[best].second));
	}

	bool TryToVectorize(WeakValueList insts)
	{
		bool result = false;
		for (int i < insts.Count)
		{
			let inst = insts[i] as Instruction;
			if ((inst != null) && !mR.IsDeleted(inst))
				result |= TryToVectorize(inst);
		}
		return result;
	}

	/// Make an attempt to vectorize reduction and then try to vectorize postponed binary operations.
	bool VectorizeRootInstruction(PHINode phi, Instruction root, BasicBlock block)
	{
		let postponed = scope WeakValueList();
		var result = VectorizeHorReduction(phi, root, block, postponed);
		result |= TryToVectorize(postponed);
		return result;
	}

	// Sequences

	void AddAlive(List<Value> from, List<Value> to)
	{
		for (let value in from)
		{
			let inst = value as Instruction;
			if ((inst != null) && !mR.IsDeleted(inst))
				to.Add(value);
		}
	}

	bool IsAlive(Value value)
	{
		let inst = value as Instruction;
		return (inst != null) && !mR.IsDeleted(inst);
	}

	bool TryToVectorizeSequence(List<Value> incoming, delegate bool(Value, Value) isLess, delegate bool(Span<Value>, Value) areCompatible,
		delegate bool(List<Value>, bool) tryToVectorize, bool maxVFOnly)
	{
		bool changed = false;
		// Sort by type, parent, operands.
		StableSort.Sort(incoming, scope (a, b) => isLess(a, b) ? -1 : 0);
		// Try to vectorize elements base on their type.
		let candidates = scope List<Value>(), values = scope List<Value>();
		let end = incoming.Count;
		for (int start = 0; start < end;)
		{
			values.Clear();
			// Look for the next elements with the same type, parent and operand kinds.
			if (!IsAlive(incoming[start]))
			{
				start++;
				continue;
			}
			int next = start;
			while ((next < end) && (!IsAlive(incoming[next]) || areCompatible(values, incoming[next])))
			{
				if (IsAlive(incoming[next]))
					values.Add(incoming[next]);
				next++;
			}
			// Try to vectorize them. The vectorization is a 3-state attempt:
			// 1. Try to vectorize instructions with the same/alternate opcodes with the size of maximal register at first.
			// 2. Try to vectorize remaining instructions with the same type, if possible. This may result in the better vectorization results rather
			// than if we try just to vectorize instructions with the same/alternate opcodes.
			// 3. Final attempt to try to vectorize all instructions with the same/alternate ops only, this may result in some extra final
			// vectorization.
			let type = incoming[start].mType;
			if ((values.Count > 1) && tryToVectorize(values, maxVFOnly))
			{
				// Success start over because instructions might have been changed.
				changed = true;
				let previous = scope List<Value>(candidates.GetEnumerator());
				candidates.Clear();
				AddAlive(previous, candidates);
			}
			// The minimum number of elements that we will attempt to vectorize.
			else if ((values.Count < Math.Max(2, mR.MaxVecRegSize / mR.GetVectorElementSize(incoming[start]))) &&
				(candidates.IsEmpty || (candidates[0].mType == type)))
				AddAlive(values, candidates);
			// Final attempt to vectorize instructions with the same types.
			if ((candidates.Count > 1) && ((next == end) || (incoming[next].mType != type)))
			{
				if (tryToVectorize(candidates, false))
				{
					// Success start over because instructions might have been changed.
					changed = true;
				}
				else if (maxVFOnly)
				{
					// Try to vectorize using small vectors.
					let small = scope List<Value>();
					for (int i = 0; i < candidates.Count;)
					{
						small.Clear();
						if (!IsAlive(candidates[i]))
						{
							i++;
							continue;
						}
						int nextSmall = i;
						while ((nextSmall < candidates.Count) &&
							(!IsAlive(candidates[nextSmall]) || areCompatible(.(&candidates[nextSmall], 1), candidates[i])))
						{
							if (IsAlive(candidates[nextSmall]))
								small.Add(candidates[nextSmall]);
							nextSmall++;
						}
						if ((small.Count > 1) && tryToVectorize(small, false))
							changed = true;
						i = nextSmall;
					}
				}
				candidates.Clear();
			}
			// Start over at the next instruction of a different type (or the end).
			start = next;
		}
		return changed;
	}

	// Compares

	/// Compare two cmp instructions. For compatibility, true if the two have same/swapped predicates and most compatible corresponding operands.
	/// Otherwise, a strict weak ordering relation: true if the first instruction is "less" than the second, i.e. its predicate is less than the
	/// predicate of the second or the operands IDs are less than the operands IDs of the second cmp instruction.
	bool CompareCmp(Value v1, Value v2, bool isCompatibility)
	{
		if (v1 == v2)
			return isCompatibility;
		let cmp1 = (CmpInst)v1, cmp2 = (CmpInst)v2;
		let type1 = cmp1.GetOperand(0).mType, type2 = cmp2.GetOperand(0).mType;
		if (type1.mKind != type2.mKind)
			return (type1.mKind < type2.mKind) && !isCompatibility;
		let size1 = type1.ScalarType.PrimitiveSizeInBits, size2 = type2.ScalarType.PrimitiveSizeInBits;
		if (size1 != size2)
			return (size1 < size2) && !isCompatibility;
		CmpPredicate BaseOf(CmpPredicate predicate) => (predicate.Swapped < predicate) ? predicate.Swapped : predicate;
		let base1 = BaseOf(cmp1.mPredicate), base2 = BaseOf(cmp2.mPredicate);
		if (base1 != base2)
			return (base1 < base2) && !isCompatibility;
		// Compare operands.
		let isBase1 = cmp1.mPredicate == base1, isBase2 = cmp2.mPredicate == base1;
		for (int i < 2)
		{
			let op1 = cmp1.GetOperand(isBase1 ? i : 1 - i), op2 = cmp2.GetOperand(isBase2 ? i : 1 - i);
			if (op1 == op2)
				continue;
			let id1 = ValueIDOf(op1), id2 = ValueIDOf(op2);
			if (id1 != id2)
				return (id1 < id2) && !isCompatibility;
			let inst1 = op1 as Instruction, inst2 = op2 as Instruction;
			if ((inst1 == null) || (inst2 == null))
				continue;
			if (isCompatibility)
			{
				if (inst1.mParent != inst2.mParent)
					return false;
			}
			else
			{
				// Try to compare nodes with same parent.
				let node1 = DFSNumber(inst1), node2 = DFSNumber(inst2);
				if (node1 < 0)
					return node2 >= 0;
				if (node1 != node2)
					return (node2 >= 0) && (node1 < node2);
			}
			let state = GetSameOpcode(scope Value[](inst1, inst2));
			if (state.IsValid && (isCompatibility || !state.IsAltShuffle))
				continue;
			if (isCompatibility)
				return false;
			if (inst1.mOpcode != inst2.mOpcode)
				return inst1.mOpcode < inst2.mOpcode;
		}
		return isCompatibility;
	}

	/// Used by a select in another block, so it may be a part of a reduction there.
	static bool IsPossiblyReducedInOtherBlock(Value value)
	{
		for (let use in value.Uses)
		{
			if (IsOpcode(use.mUser, .Select) && (((Instruction)use.mUser).mParent != ((Instruction)value).mParent))
				return true;
		}
		return false;
	}

	/// Tries to vectorize compares, starting with the last one.
	bool VectorizeCmpInsts(SetVector<Instruction> compares, BasicBlock block)
	{
		bool changed = false;
		// Try to find reductions first.
		for (int i = compares.Count - 1; i >= 0; i--)
		{
			let compare = compares[i];
			if (mR.IsDeleted(compare))
				continue;
			for (int op < 2)
			{
				if (let root = compare.GetOperand(op) as Instruction)
				{
					changed |= VectorizeRootInstruction(null, root, block);
					if (mR.IsDeleted(compare))
						break;
				}
			}
		}
		// Try to vectorize operands as vector bundles.
		for (int i = compares.Count - 1; i >= 0; i--)
		{
			if (!mR.IsDeleted(compares[i]))
				changed |= TryToVectorize(compares[i]);
		}
		// Try to vectorize list of compares. Sort by type, compare predicate, etc.
		let values = scope List<Value>();
		for (int i = compares.Count - 1; i >= 0; i--)
		{
			if (!mR.IsDeleted(compares[i]) && IsValidElementType(GetValueType(compares[i])))
				values.Add(compares[i]);
		}
		if (values.Count <= 1)
			return changed;
		changed |= TryToVectorizeSequence(values, scope (a, b) => CompareCmp(a, b, false),
			scope (list, value) => list.IsEmpty || CompareCmp(value, list[list.Length - 1], true),
			scope (candidates, maxVFOnly) => !Any(candidates, => IsPossiblyReducedInOtherBlock) && TryToVectorizeList(candidates, maxVFOnly), true);
		return changed;
	}

	/// Tries to vectorize constructs started from InsertValueInst or InsertElementInst instructions.
	bool VectorizeInserts(SetVector<Instruction> inserts, BasicBlock block)
	{
		bool changed = false;
		let postponed = scope WeakValueList();
		for (int i = inserts.Count - 1; i >= 0; i--)
		{
			let insert = inserts[i];
			// pass1 - try to match and vectorize a buildvector sequence for MaxVF only.
			if (mR.IsDeleted(insert))
				continue;
			changed |= VectorizeInsertInst(insert, true);
			// pass2 - try to vectorize reductions only
			if (mR.IsDeleted(insert))
				continue;
			changed |= VectorizeHorReduction(null, insert, block, postponed);
			if (mR.IsDeleted(insert))
				continue;
			// pass3 - try to match and vectorize a buildvector sequence.
			changed |= VectorizeInsertInst(insert, false);
		}
		// Now try to vectorize postponed instructions.
		changed |= TryToVectorize(postponed);
		inserts.Clear();
		return changed;
	}

	// Phis

	bool IsPhiLess(Dictionary<Value, List<Value>> opcodes, Value v1, Value v2)
	{
		if (v1 == v2)
			return false;
		// It is fine to compare type IDs here, since we expect only vectorizable types, like ints, floats and pointers, we don't care about other
		// type.
		if (v1.mType.mKind != v2.mType.mKind)
			return v1.mType.mKind < v2.mType.mKind;
		let size1 = v1.mType.ScalarType.PrimitiveSizeInBits, size2 = v2.mType.ScalarType.PrimitiveSizeInBits;
		if (size1 != size2)
			return size1 < size2;
		let opcodes1 = opcodes[v1], opcodes2 = opcodes[v2];
		if (opcodes1.Count != opcodes2.Count)
			return opcodes1.Count < opcodes2.Count;
		for (int i < opcodes1.Count)
		{
			let op1 = opcodes1[i], op2 = opcodes2[i];
			// Instructions come first.
			let inst1 = op1 as Instruction, inst2 = op2 as Instruction;
			if ((inst1 != null) && (inst2 != null))
			{
				let node1 = DFSNumber(inst1), node2 = DFSNumber(inst2);
				if (node1 < 0)
					return node2 >= 0;
				if (node1 != node2)
					return (node2 >= 0) && (node1 < node2);
				let state = GetSameOpcode(scope Value[](inst1, inst2));
				if (state.IsValid && !state.IsAltShuffle && (inst1.mOpcode == inst2.mOpcode))
				{
					if (inst1.mOpcode != .ExtractElement)
						continue;
					// Sort on ExtractElementInsts primarily by vector operands. Prefer program order of the vector operands.
					let vector1 = inst1.GetOperand(0) as Instruction, vector2 = inst2.GetOperand(0) as Instruction;
					if (vector1 != vector2)
					{
						if ((vector1 == null) || (vector2 == null))
							return vector1 != null;
						let vectorNode1 = DFSNumber(vector1), vectorNode2 = DFSNumber(vector2);
						if (vectorNode1 < 0)
							return vectorNode2 >= 0;
						if (vectorNode1 != vectorNode2)
							return (vectorNode2 >= 0) && (vectorNode1 < vectorNode2);
						return vector1.ComesBefore(vector2);
					}
					// If we have the same vector operand, try to sort by constant index. Bring constants to the top. First elements come first.
					let id1 = GetExtractIndex(inst1), id2 = GetExtractIndex(inst2);
					if (id1.HasValue != id2.HasValue)
						return id1.HasValue;
					if (id1.HasValue)
						return id1.Value < id2.Value;
					continue;
				}
				if (inst1.mOpcode == inst2.mOpcode)
					continue;
				return inst1.mOpcode < inst2.mOpcode;
			}
			if ((inst1 != null) || (inst2 != null))
				return inst1 != null;
			// Non-undef constants come next.
			let isUndef1 = op1 is UndefValue, isUndef2 = op2 is UndefValue;
			let isConstant1 = (op1 is Constant) && !isUndef1, isConstant2 = (op2 is Constant) && !isUndef2;
			if (isConstant1 && isConstant2)
				continue;
			if (isConstant1 || isConstant2)
				return isConstant1;
			// Non-constant non-instructions come next.
			if (!isUndef1 && !isUndef2)
			{
				let valueId1 = ValueIDOf(op1), valueId2 = ValueIDOf(op2);
				if (valueId1 == valueId2)
					continue;
				return valueId1 < valueId2;
			}
			// Undefs come last.
			if (!isUndef1)
				return true;
			if (!isUndef2)
				return false;
		}
		return false;
	}

	bool AreCompatiblePhis(Dictionary<Value, List<Value>> opcodes, Span<Value> values, Value v1)
	{
		if (values.IsEmpty || (v1 == values[values.Length - 1]))
			return true;
		let v2 = values[values.Length - 1];
		if (v1.mType != v2.mType)
			return false;
		let opcodes1 = opcodes[v1], opcodes2 = opcodes[v2];
		if (opcodes1.Count != opcodes2.Count)
			return false;
		for (int i < opcodes1.Count)
		{
			let op1 = opcodes1[i], op2 = opcodes2[i];
			// Undefs are compatible with any other value.
			if ((op1 is UndefValue) || (op2 is UndefValue))
				continue;
			let inst1 = op1 as Instruction, inst2 = op2 as Instruction;
			if ((inst1 != null) && (inst2 != null))
			{
				if (mR.IsDeleted(inst1) || mR.IsDeleted(inst2) || (inst1.mParent != inst2.mParent) || !GetSameOpcode(scope Value[](inst1, inst2)).IsValid)
					return false;
				continue;
			}
			if ((op1 is Constant) && (op2 is Constant))
				continue;
			if (ValueIDOf(op1) != ValueIDOf(op2))
				return false;
		}
		return true;
	}

	/// Maps phi nodes to the non-phi nodes found in the use tree for each phi node. Allows better to identify the chains that can be vectorized in
	/// the better way.
	static void CollectPhiOpcodes(Value phi, List<Value> opcodes)
	{
		let nodes = scope List<Value>();
		nodes.Add(phi);
		let visited = scope HashSet<Value>();
		while (!nodes.IsEmpty)
		{
			let node = (PHINode)nodes.PopBack();
			if (!visited.Add(node))
				continue;
			for (int i < node.NumIncoming)
			{
				let incoming = node.GetIncomingValue(i);
				if (incoming is PHINode)
					nodes.Add(incoming);
				else
					opcodes.Add(incoming);
			}
		}
	}

	bool VectorizePhis(BasicBlock block)
	{
		bool changed = false;
		let incoming = scope List<Value>();
		let visited = scope HashSet<Value>();
		let phiToOpcodes = scope Dictionary<Value, List<Value>>();
		defer { ClearWithValues!(phiToOpcodes); }
		while (true)
		{
			// Collect the incoming values from the PHIs.
			incoming.Clear();
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				let phi = inst as PHINode;
				if ((phi == null) || (phi.NumIncoming > cMaxPHINumOperands))
					break;
				// No need to analyze deleted, vectorized and non-vectorizable instructions.
				if (!visited.Contains(phi) && !mR.IsDeleted(phi) && IsValidElementType(phi.mType))
					incoming.Add(phi);
			}
			if (incoming.Count <= 1)
				return changed;
			// Find the corresponding non-phi nodes for better matching when trying to build the tree.
			for (let phi in incoming)
			{
				let opcodes = ListOf(phiToOpcodes, phi);
				if (opcodes.IsEmpty)
					CollectPhiOpcodes(phi, opcodes);
			}
			let haveVectorized = TryToVectorizeSequence(incoming, scope (a, b) => IsPhiLess(phiToOpcodes, a, b),
				scope (values, phi) => AreCompatiblePhis(phiToOpcodes, values, phi), scope (candidates, maxVFOnly) => TryToVectorizeList(candidates, maxVFOnly), true);
			if (!haveVectorized)
				return changed;
			changed = true;
			bool isOutdated = false;
			for (let phi in phiToOpcodes.Keys)
				isOutdated |= mR.IsDeleted((Instruction)phi);
			if (isOutdated)
				ClearWithValues!(phiToOpcodes);
			for (let phi in incoming)
				visited.Add(phi);
		}
	}

	// Blocks

	/// True if it is an instruction without users, like terminator, or function call with ignored return value, store. Ignore unused instructions
	/// (basing on instruction type, except for calls and invokes).
	static bool HasNoUsers(Instruction inst) => !inst.HasUses && (inst.mType.IsVoid || (inst.mOpcode == .Call) || (inst.mOpcode == .Invoke));

	/// Scan the basic block and look for patterns that are likely to start a vectorization chain.
	bool VectorizeChainsInBlock(BasicBlock block)
	{
		bool changed = VectorizePhis(block);
		let visited = scope HashSet<Instruction>();
		let inserts = scope SetVector<Instruction>(), compares = scope SetVector<Instruction>();

		// Vectorizes inserts and, if wanted, also compares.
		bool VectorizeInsertsAndCmps(bool withCompares)
		{
			bool isChanged = VectorizeInserts(inserts, block);
			if (withCompares)
			{
				isChanged |= VectorizeCmpInsts(compares, block);
				compares.Clear();
			}
			return isChanged;
		}
		// Postponed instructions should not be vectorized here, delay their vectorization.
		bool IsPostponed(Instruction inst) => (inst is CmpInst) ? compares.Contains(inst) : IsInsert(inst) && inserts.Contains(inst);

		// A restart goes on with the second instruction, like upstream.
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			// Skip instructions with scalable type. The num of elements is unknown at compile-time for scalable type. Skip instructions marked for
			// the deletion.
			if (inst.mType.IsScalableVector || mR.IsDeleted(inst))
				continue;
			// We may go through BB multiple times so skip the one we have checked.
			if (!visited.Add(inst))
			{
				if (HasNoUsers(inst) && VectorizeInsertsAndCmps(inst.mOpcode.IsTerminator))
				{
					// We would like to start over since some instructions are deleted and the iterator may become invalid value.
					changed = true;
					inst = block.mFirst;
				}
				continue;
			}
			// Try to vectorize reductions that use PHINodes.
			if (let phi = inst as PHINode)
			{
				// Check that the PHI is a reduction PHI.
				if (phi.NumIncoming == 2)
				{
					// Try to match and vectorize a horizontal reduction.
					let root = GetReductionInstr(phi, block);
					if ((root != null) && VectorizeRootInstruction(phi, root, block))
					{
						changed = true;
						inst = block.mFirst;
						continue;
					}
				}
				// Try to vectorize the incoming values of the PHI, to catch reductions that feed into PHIs.
				for (int i < phi.NumIncoming)
				{
					// Skip if the incoming block is the current BB for now. Also, bypass unreachable IR for efficiency and to avoid crashing.
					// TODO: Collect the skipped incoming values and try to vectorize them after processing BB.
					let from = phi.GetIncomingBlock(i);
					if ((block == from) || !mR.mDominators.IsReachable(from))
						continue;
					let incoming = phi.GetIncomingValue(i) as Instruction;
					if ((incoming == null) || IsPostponed(incoming) || !VectorizeRootInstruction(null, incoming, from))
						continue;
					changed = true;
					if (mR.IsDeleted(phi))
					{
						inst = block.mFirst;
						break;
					}
				}
				continue;
			}
			if (HasNoUsers(inst))
			{
				bool opsChanged = false;
				bool tryRoot = mOptions.mStartHorAtStore || (inst.mOpcode != .Store);
				if (!tryRoot)
				{
					// Try to vectorize chain in store, if this is the only store to the address in the block.
					// TODO: This is just a temporarily solution to save compile time. Need to investigate if we can safely turn on
					// slp-vectorize-hor-store instead to allow lookup for reduction chains in all non-vectorized stores (need to check side effects and
					// compile time).
					let isOnly = !mStores.mLists.TryGetValue(ValueTracking.GetUnderlyingObject(((MemoryInst)inst).Pointer), let stores) || (stores.Count == 1);
					tryRoot = isOnly && inst.GetOperand(0).HasOneUse;
				}
				if (tryRoot)
				{
					for (let operand in inst.Operands)
					{
						// Try to match and vectorize a horizontal reduction.
						let op = operand as Instruction;
						if ((op != null) && !IsPostponed(op))
							opsChanged |= VectorizeRootInstruction(null, op, block);
					}
				}
				// Start vectorization of post-process list of instructions from the top-tree instructions to try to vectorize as many instructions as
				// possible.
				opsChanged |= VectorizeInsertsAndCmps(inst.mOpcode.IsTerminator);
				if (opsChanged)
				{
					// We would like to start over since some instructions are deleted and the iterator may become invalid value.
					changed = true;
					inst = block.mFirst;
					continue;
				}
			}
			if (IsInsert(inst))
				inserts.Add(inst);
			else if (inst is CmpInst)
				compares.Add(inst);
		}
		return changed;
	}

	// Index computations

	/// Vectorize the index computations of the getelementptr instructions collected in mGEPs.
	bool VectorizeGEPIndices()
	{
		bool changed = false;
		for (let key in mGEPs.mKeys)
		{
			let list = mGEPs.mLists[key];
			// If the getelementptr list has fewer than two elements, there's nothing to do.
			if (list.Count < 2)
				continue;
			// Process the GEP list in chunks suitable for the target's supported vector size. If a vector register can't hold 1 element, we are
			// done. We are trying to vectorize the index computations, so the maximum number of elements is based on the size of the index
			// expression, rather than the size of the GEP itself (the target's pointer size).
			Instruction first = null;
			for (let gep in list)
			{
				if (!mR.IsDeleted(gep))
				{
					first = gep;
					break;
				}
			}
			if (first == null)
				continue;
			let maxElements = mR.MaxVecRegSize / mR.GetVectorElementSize(first.GetOperand(1));
			if (maxElements == 0)
				continue;
			for (int start = 0; start < list.Count; start += maxElements)
			{
				let end = Math.Min(list.Count, start + maxElements);
				// Initialize a set a candidate getelementptrs. Note that we use a SetVector here to preserve program order. If the index
				// computations are vectorizable and begin with loads, we want to minimize the chance of having to reorder them later.
				// Some of the candidates may have already been vectorized after we initially collected them or their index is optimized to constant
				// value. If so, they are marked as deleted, so remove them from the set of candidates.
				let candidates = scope SetVector<Instruction>();
				for (int i = start; i < end; i++)
				{
					if (!mR.IsDeleted(list[i]) && !(list[i].GetOperand(1) is Constant))
						candidates.Add(list[i]);
				}
				// Remove from the set of candidates all pairs of getelementptrs with constant differences. Such getelementptrs are likely not good
				// candidates for vectorization in a bottom-up phase since one can be computed from the other. We also ensure all candidate
				// getelementptr indices are unique.
				for (int i = start; (i < end) && (candidates.Count > 1); i++)
				{
					let gepI = list[i];
					if (!candidates.Contains(gepI))
						continue;
					let scevI = mR.mEvolution.GetSCEV(gepI);
					for (int j = i + 1; (j < end) && (candidates.Count > 1); j++)
					{
						let gepJ = list[j];
						// Upstream asks for the SCEV of deleted instructions, too, which are detached.
						if (mR.IsDeleted(gepJ))
							continue;
						if (mR.mEvolution.GetMinusSCEV(scevI, mR.mEvolution.GetSCEV(gepJ)) is SCEVConstant)
						{
							candidates.Remove(gepI);
							candidates.Remove(gepJ);
						}
						else if (gepI.GetOperand(1) == gepJ.GetOperand(1))
							candidates.Remove(gepJ);
					}
				}
				// We break out of the above computation as soon as we know there are fewer than two candidates remaining.
				if (candidates.Count < 2)
					continue;
				// Add the single, non-constant index of each candidate to the bundle. We ensured the indices met these constraints when we originally
				// collected the getelementptrs.
				let bundle = scope List<Value>();
				for (let gep in candidates)
					bundle.Add(gep.GetOperand(1));
				// Try and vectorize the indices. We are currently only interested in gather-like cases of the form:
				//
				// ... = g[a[0] - b[0]] + g[a[1] - b[1]] + ...
				//
				// where the loads of "a", the loads of "b", and the subtractions can be performed in parallel. It's likely that detecting this pattern
				// in a bottom-up phase will be simpler and less costly than building a full-blown top-down phase beginning at the consecutive loads.
				changed |= TryToVectorizeList(bundle);
			}
		}
		return changed;
	}
}
