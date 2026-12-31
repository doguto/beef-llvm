// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VectorCombine.cpp: the driver, and folds of loads, extracts and inserts
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Vectorize;

/// vector-combine: combines scalar and vector operations by the target's costs.
class VectorCombinePass : FunctionPass
{
	bool mEarlyFoldsOnly;

	public this(bool earlyFoldsOnly)
	{
		mEarlyFoldsOnly = earlyFoldsOnly;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let combiner = scope VectorCombine(func, analyses, mEarlyFoldsOnly);
		return combiner.Run() ? .CFG() : .All();
	}
}

class VectorCombine
{
	const TargetCostKind cKind = .RecipThroughput;

	IRFunction mFunc;
	InstSimplifyBuilder mBuilder ~ delete _;
	TargetTransformInfo mTarget;
	DominatorTree mTree;
	AAResults mAA;
	AssumptionCache mAssumptions;
	DataLayout mLayout;
	bool mEarlyFoldsOnly;
	InstructionWorklist mWorklist = new .() ~ delete _;
	/// Next instruction to visit during the initial walk.
	Instruction mNextInst;
	int mMaxInstrsToScan;
	bool mNoBinopExtractShuffle, mIsDisabled;

	public this(IRFunction func, AnalysisManager analyses, bool earlyFoldsOnly)
	{
		mFunc = func;
		mLayout = func.mModule.mDataLayout;
		mBuilder = new .(func.Context, mLayout);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mAA = analyses.Get<AAResults>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mEarlyFoldsOnly = earlyFoldsOnly;
		mMaxInstrsToScan = analyses.GetOption("vector-combine-max-scan-instrs", 30);
		mNoBinopExtractShuffle = analyses.HasFlag("disable-binop-extract-shuffle");
		mIsDisabled = analyses.HasFlag("disable-vector-combine");
	}

	Context Context => mFunc.Context;
	SimplifyQuery Query => .(mLayout);

	// The driver

	public bool Run()
	{
		// Don't attempt vectorization if the target does not support vectors.
		if (mIsDisabled || !mTarget.HasVectorRegisters)
			return false;
		bool changed = false;
		for (let block in mFunc.Blocks)
		{
			// Ignore unreachable basic blocks.
			if (!mTree.IsReachable(block))
				continue;
			// Use early increment, as instructions may be erased.
			for (var inst = block.mFirst; inst != null; inst = mNextInst)
			{
				mNextInst = inst.mNext;
				if (!inst.IsDebugOrPseudoInst)
					changed |= Fold(inst);
			}
		}
		mNextInst = null;
		while (!mWorklist.IsEmpty)
		{
			let inst = mWorklist.RemoveOne();
			if (inst == null)
				continue;
			if (Local.IsTriviallyDead(inst))
			{
				Erase(inst);
				continue;
			}
			changed |= Fold(inst);
		}
		return changed;
	}

	bool Fold(Instruction inst)
	{
		mBuilder.SetInsertPoint(inst);
		let isFixed = inst.mType.IsVector && !inst.mType.IsScalableVector;
		let opcode = inst.mOpcode;

		// These folds should be beneficial regardless of when this pass is run in the optimization pipeline.
		// The type checking is for run-time efficiency. We can avoid wasting time dispatching to folding functions if there's
		// no chance of matching.
		if (isFixed)
		{
			if ((opcode == .InsertElement) && VectorizeLoadInsert(inst))
				return true;
			if ((opcode == .ShuffleVector) && WidenSubvectorLoad(inst))
				return true;
		}
		// This transform works with scalable and fixed vectors
		if (inst.mType.IsVector)
		{
			if (ScalarizeOpOrCmp(inst) || ScalarizeLoad(inst) || ScalarizeExtExtract(inst) || ScalarizeVPIntrinsic(inst) || FoldInterleaveIntrinsics(inst))
				return true;
		}
		if ((opcode == .Store) && FoldSingleElementStore(inst))
			return true;

		// If this is an early pipeline invocation of this pass, we are done.
		if (mEarlyFoldsOnly)
			return false;

		// Otherwise, try folds that improve codegen but may interfere with early IR canonicalizations.
		if (isFixed)
		{
			switch (opcode)
			{
			case .InsertElement: return FoldInsExtFNeg(inst) || FoldInsExtBinop(inst) || FoldInsExtVectorToShuffle(inst);
			case .ShuffleVector:
				return FoldPermuteOfBinops(inst) || FoldShuffleOfBinops(inst) || FoldShuffleOfSelects(inst) || FoldShuffleOfCastops(inst) ||
					FoldShuffleOfShuffles(inst) || FoldPermuteOfIntrinsic(inst) || FoldShufflesOfLengthChangingShuffles(inst) ||
					FoldShuffleOfIntrinsics(inst) || FoldSelectShuffle(inst) || FoldShuffleToIdentity(inst);
			case .Load: return ShrinkLoadForShuffles(inst);
			case .BitCast: return FoldBitcastShuffle(inst);
			case .And, .Or, .Xor: return FoldBitOpOfCastops(inst) || FoldBitOpOfCastConstant(inst);
			case .PHI: return ShrinkPhiOfShuffles(inst);
			default: return ShrinkType(inst);
			}
		}
		switch (opcode)
		{
		case .Call: return FoldShuffleFromReductions(inst) || FoldCastFromReductions(inst);
		case .ExtractElement: return FoldShuffleChainsToReduce(inst);
		case .ICmp, .FCmp: return FoldExtractExtract(inst);
		default:
			if ((opcode == .Or) && FoldConcatOfBoolMasks(inst))
				return true;
			return opcode.IsBinaryOp && (FoldExtractExtract(inst) || FoldExtractedCmps(inst) || FoldBinopOfReductions(inst));
		}
	}

	void Replace(Instruction old, Value value, bool erase = true)
	{
		old.ReplaceAllUsesWith(value);
		if (let inst = value as Instruction)
		{
			inst.TakeName(old);
			mWorklist.PushUsersToWorkList(inst);
			mWorklist.PushValue(inst);
		}
		if (erase && Local.IsTriviallyDead(old))
			Erase(old);
		else
			mWorklist.Push(old);
	}

	static int Address(Value value) => (int)Internal.UnsafeCastToPtr(value);

	void Erase(Instruction inst)
	{
		let operands = scope List<Value>();
		for (int i < inst.NumOperands)
			operands.Add(inst.GetOperand(i));
		mWorklist.Remove(inst);
		inst.EraseFromParent();

		// Push remaining users of the operands and then the operand itself - allows further folds that were hindered by OneUse limits.
		// An erased instruction must not be touched, so the set has addresses.
		let visited = scope HashSet<int>();
		for (let operand in operands)
		{
			if (visited.Contains(Address(operand)))
				continue;
			let source = operand as Instruction;
			if (source == null)
				continue;
			if (Local.RecursivelyDeleteTriviallyDeadInstructions(source, null, scope [&] (dead) =>
				{
					mWorklist.Remove(dead);
					if (dead == mNextInst)
						mNextInst = mNextInst.mNext;
					visited.Add(Address(dead));
				}))
				continue;
			mWorklist.PushUsersToWorkList(source);
			mWorklist.PushValue(source);
		}
	}

	// Costs

	InstructionCost ArithmeticCost(Opcode opcode, IRType type) => mTarget.GetArithmeticInstrCost(opcode, type, cKind);
	InstructionCost CastCost(Opcode opcode, IRType to, IRType from, Instruction inst = null) => mTarget.GetCastInstrCost(opcode, to, from, .None, cKind, inst);
	InstructionCost CompareCost(Opcode opcode, IRType type, IRType condition, CmpPredicate? predicate) =>
		mTarget.GetCmpSelInstrCost(opcode, type, condition, predicate, cKind);
	InstructionCost CompareCost(CmpInst compare, IRType type) => CompareCost(compare.mOpcode, type, CompareType(type), compare.mPredicate);
	InstructionCost ShuffleCost(ShuffleKind kind, IRType to, IRType from, Span<int32> mask, Span<Value> args = default, Instruction context = null) =>
		mTarget.GetShuffleCost(kind, to, from, mask, cKind, 0, null, args, context);
	InstructionCost InstCost(Value user) => mTarget.GetInstructionCost((User)user, cKind);
	InstructionCost ReductionCost(Opcode opcode, IRType type) => mTarget.GetArithmeticReductionCost(opcode, type, cKind);

	/// Of an extract or insert, perhaps for another type of the vector.
	InstructionCost ElementCost(Instruction inst, IRType type, int index)
	{
		let isInsert = inst.mOpcode == .InsertElement;
		return mTarget.GetVectorInstrCost(inst.mOpcode, type, cKind, index, isInsert ? inst.GetOperand(0) : null, isInsert ? inst.GetOperand(1) : null);
	}

	IRType CompareType(IRType type) => type.WithScalarType(Context.Int1Type);
	IRType Vector(IRType element, int count) => Context.GetVector(element, (.)count);
	static bool IsFixed(IRType type) => type.IsVector && !type.IsScalableVector;
	static int Count(IRType type) => (int)type.NumElements;

	static void Fill(List<int32> mask, int count, int32 value = -1)
	{
		mask.Clear();
		for (int i < count)
			mask.Add(value);
	}

	static void Identity(List<int32> mask, int count)
	{
		mask.Clear();
		for (int i < count)
			mask.Add((.)i);
	}

	static Value PeekThroughBitcasts(Value value)
	{
		var value;
		while ((value as Instruction)?.mOpcode == .BitCast)
			value = ((Instruction)value).GetOperand(0);
		return value;
	}

	// Loads

	/// Whether the load is candidate for widening.
	bool CanWidenLoad(MemoryInst load)
	{
		// Do not widen load if atomic/volatile or under asan/hwasan/memtag/tsan. The widened load may load data from dirty
		// regions or create data races non-existent in the source.
		if ((load == null) || (load.mOpcode != .Load) || !load.IsSimple || !load.HasOneUse || mFunc.HasFnAttribute(.SanitizeMemTag) ||
			Loads.MustSuppressSpeculation(load))
			return false;
		// We are potentially transforming byte-sized (8-bit) memory accesses, so make sure we have all of our type-based
		// constraints in place for this target.
		let size = load.mType.ScalarType.PrimitiveSizeInBits;
		let minSize = mTarget.MinVectorRegisterBitWidth;
		return (size != 0) && (minSize != 0) && (minSize % size == 0) && (size % 8 == 0);
	}

	bool VectorizeLoadInsert(Instruction inst)
	{
		// Match insert into fixed vector of scalar value.
		// TODO: Handle non-zero insert index.
		Value scalar = null;
		if (!Match(inst, m_InsertElt(m_Poison(), m_OneUse(m_Value(ref scalar)), m_ZeroInt())))
			return false;
		// Optionally match an extract from another vector.
		Value x = null;
		let hasExtract = Match(scalar, m_ExtractElt(m_Value(ref x), m_ZeroInt()));
		if (!hasExtract)
			x = scalar;
		let load = x as MemoryInst;
		if (!CanWidenLoad(load))
			return false;

		let scalarType = scalar.mType;
		let scalarSize = scalarType.PrimitiveSizeInBits;
		// Check safety of replacing the scalar load with a larger vector load.
		// We use minimal alignment (maximum flexibility) because we only care about the dereferenceable region. When calculating
		// cost and creating a new op, we may use a larger value based on alignment attributes.
		var source = load.Pointer.StripPointerCasts();
		let minCount = mTarget.MinVectorRegisterBitWidth / scalarSize;
		let minType = Vector(scalarType, minCount);
		int offsetIndex = 0;
		var alignment = load.mAlign;
		if (!Loads.IsSafeToLoadUnconditionally(source, minType, 1, mLayout, load, mAssumptions, mTree))
		{
			// It is not safe to load directly from the pointer, but we can still peek through gep offsets and check if it safe to
			// load from a base address with updated alignment. If it is, we can shuffle the element(s) into place after loading.
			var offset = APInt(mLayout.IndexBits(source.mType.AddressSpace), 0);
			source = source.StripAndAccumulateConstantOffsets(mLayout, ref offset, false);
			// We want to shuffle the result down from a high element of a vector, so the offset must be positive.
			if (offset.IsNegative)
				return false;
			// The offset must be a multiple of the scalar element to shuffle cleanly in the element's size.
			let bytes = (uint64)scalarSize / 8;
			if (offset.ZExtValue % bytes != 0)
				return false;
			// If we load MinVecNumElts, will our target element still be loaded?
			offsetIndex = (int)(offset.ZExtValue / bytes);
			if (offsetIndex >= minCount)
				return false;
			if (!Loads.IsSafeToLoadUnconditionally(source, minType, 1, mLayout, load, mAssumptions, mTree))
				return false;
			// Update alignment with offset value. Note that the offset could be negated to more accurately represent
			// "(new) SrcPtr - Offset = (old) SrcPtr", but negating the value does not affect the result.
			alignment = MathExtras.CommonAlignment(alignment, offset.ZExtValue);
		}
		// Original pattern: insertelt undef, load [free casts of] PtrOp, 0
		// Use the greater of the alignment on the load or its source pointer.
		alignment = Math.Max(source.GetPointerAlignment(mLayout), alignment);
		let space = load.Pointer.mType.AddressSpace;
		var oldCost = mTarget.GetMemoryOpCost(.Load, load.mType, alignment, space, cKind);
		oldCost += mTarget.GetScalarizationOverhead(minType, APInt.OneBit(minCount, 0), true, hasExtract, cKind);
		// New pattern: load VecPtr
		var newCost = mTarget.GetMemoryOpCost(.Load, minType, alignment, space, cKind);
		// Optionally, we are shuffling the loaded vector element(s) into place.
		// For the mask set everything but element 0 to undef to prevent poison from propagating from the extra loaded memory.
		// This will also optionally shrink/grow the vector from the loaded size to the output size.
		// We assume this operation has no cost in codegen if there was no offset.
		let mask = scope List<int32>();
		Fill(mask, Count(inst.mType));
		mask[0] = (.)offsetIndex;
		if (offsetIndex != 0)
			newCost += ShuffleCost(.PermuteSingleSrc, inst.mType, minType, mask);
		// We can aggressively convert to the vector form because the backend can invert this transform if it does not result in a
		// performance win.
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;

		// It is safe and potentially profitable to load a vector directly:
		// inselt undef, load Scalar, 0 --> load VecPtr
		let builder = scope FoldingBuilder(load);
		let pointer = builder.CreatePointerBitCastOrAddrSpaceCast(source, Context.GetPointer(space));
		let loaded = builder.CreateAlignedLoad(minType, pointer, alignment);
		Replace(inst, builder.CreateShuffleVector(loaded, mask));
		return true;
	}

	/// If we are loading a vector and then inserting it into a larger vector with undefined elements, try to load the larger vector
	/// and eliminate the insert. This removes a shuffle in IR and may allow combining of other loaded values.
	bool WidenSubvectorLoad(Instruction inst)
	{
		// Match subvector insert of fixed vector.
		let shuffle = (ShuffleVectorInst)inst;
		if (!shuffle.IsIdentityWithPadding)
			return false;
		// Allow a non-canonical shuffle mask that is choosing elements from op1.
		let count = Count(shuffle.GetOperand(0).mType);
		int operand = 0;
		for (let element in shuffle.mMask)
		{
			if (element >= count)
				operand = 1;
		}
		let load = shuffle.GetOperand(operand) as MemoryInst;
		if (!CanWidenLoad(load))
			return false;
		// We use minimal alignment (maximum flexibility) because we only care about the dereferenceable region. When calculating
		// cost and creating a new op, we may use a larger value based on alignment attributes.
		let source = load.Pointer.StripPointerCasts();
		if (!Loads.IsSafeToLoadUnconditionally(source, inst.mType, 1, mLayout, load, mAssumptions, mTree))
			return false;
		let alignment = Math.Max(source.GetPointerAlignment(mLayout), load.mAlign);
		let space = load.Pointer.mType.AddressSpace;
		// Original pattern: insert_subvector (load PtrOp)
		// This conservatively assumes that the cost of a subvector insert into an undef value is 0. We could add that cost if the
		// cost model accurately reflects the real cost of that operation.
		let oldCost = mTarget.GetMemoryOpCost(.Load, load.mType, alignment, space, cKind);
		// New pattern: load PtrOp
		let newCost = mTarget.GetMemoryOpCost(.Load, inst.mType, alignment, space, cKind);
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;
		let builder = scope FoldingBuilder(load);
		let pointer = builder.CreatePointerBitCastOrAddrSpaceCast(source, Context.GetPointer(space));
		Replace(inst, builder.CreateAlignedLoad(inst.mType, pointer, alignment));
		return true;
	}

	// Extracts

	static int ConstantIndex(Instruction extract) => (int)((ConstantInt)extract.GetOperand(1)).ZExtValue;

	/// Determine which, if any, of the inputs should be replaced by a shuffle followed by extract from a different index.
	/// If no particular index is preferred, it is negative.
	Instruction GetShuffleExtract(Instruction ext0, Instruction ext1, int preferredIndex = -1)
	{
		let index0 = ConstantIndex(ext0), index1 = ConstantIndex(ext1);
		// If the extract indexes are identical, no shuffle is needed.
		if (index0 == index1)
			return null;
		let type = ext0.GetOperand(0).mType;
		let cost0 = ElementCost(ext0, type, index0), cost1 = ElementCost(ext1, type, index1);
		// If both costs are invalid no shuffle is needed
		if (!cost0.IsValid && !cost1.IsValid)
			return null;
		// We are extracting from 2 different indexes, so one operand must be shuffled before performing a vector operation and/or
		// extract. The more expensive extract will be replaced by a shuffle.
		if (cost0 > cost1)
			return ext0;
		if (cost1 > cost0)
			return ext1;
		// If the costs are equal and there is a preferred extract index, shuffle the opposite operand.
		if (preferredIndex == index0)
			return ext1;
		if (preferredIndex == index1)
			return ext0;
		// Otherwise, replace the extract with the higher index.
		return (index0 > index1) ? ext0 : ext1;
	}

	/// Compare the relative costs of 2 extracts followed by scalar operation vs. vector operation(s) followed by extract. Return
	/// true if the existing instructions are cheaper than a vector alternative. Otherwise, return false and if one of the extracts
	/// should be transformed to a shufflevector, set that.
	bool IsExtractExtractCheap(Instruction ext0, Instruction ext1, Instruction inst, out Instruction toShuffle, int preferredIndex)
	{
		toShuffle = null;
		let isBinary = inst.mOpcode.IsBinaryOp;
		let source0 = ext0.GetOperand(0), source1 = ext1.GetOperand(0);
		let type = source0.mType;
		// Get cost estimates for scalar and vector versions of the operation.
		let scalarCost = isBinary ? ArithmeticCost(inst.mOpcode, ext0.mType) : CompareCost((CmpInst)inst, ext0.mType);
		let vectorCost = isBinary ? ArithmeticCost(inst.mOpcode, type) : CompareCost((CmpInst)inst, type);
		// Get cost estimates for the extract elements. These costs will factor into both sequences.
		let index0 = ConstantIndex(ext0), index1 = ConstantIndex(ext1);
		let cost0 = ElementCost(ext0, type, index0), cost1 = ElementCost(ext1, type, index1);
		// A more expensive extract will always be replaced by a splat shuffle.
		// TODO: Evaluate whether that always results in lowest cost. Alternatively, check the cost of creating a broadcast shuffle
		// and shuffling both operands to element 0.
		let bestExtract = (cost0 > cost1) ? index0 : index1, bestInsert = (cost0 > cost1) ? index1 : index0;
		let cheapCost = (cost1 < cost0) ? cost1 : cost0;

		// Extra uses of the extracts mean that we include those costs in the vector total because those instructions will not be
		// eliminated.
		InstructionCost oldCost, newCost;
		if ((source0 == source1) && (index0 == index1))
		{
			// Handle a special case. If the 2 extracts are identical, adjust the formulas to account for that. The extra use charge
			// allows for either the CSE'd pattern or an unoptimized form with identical values:
			// opcode (extelt V, C), (extelt V, C) --> extelt (opcode V, V), C
			let hasUseTax = (ext0 == ext1) ? !ext0.HasNUses(2) : (!ext0.HasOneUse || !ext1.HasOneUse);
			oldCost = cheapCost + scalarCost;
			newCost = vectorCost + cheapCost + cheapCost * (hasUseTax ? 1 : 0);
		}
		else
		{
			// Handle the general case. Each extract is actually a different value:
			// opcode (extelt V0, C0), (extelt V1, C1) --> extelt (opcode V0, V1), C
			oldCost = cost0 + cost1 + scalarCost;
			newCost = vectorCost + cheapCost + cost0 * (ext0.HasOneUse ? 0 : 1) + cost1 * (ext1.HasOneUse ? 0 : 1);
		}

		toShuffle = GetShuffleExtract(ext0, ext1, preferredIndex);
		if (toShuffle != null)
		{
			if (isBinary && mNoBinopExtractShuffle)
				return true;
			// If we are extracting from 2 different indexes, then one operand must be shuffled before performing the vector
			// operation. The shuffle mask is poison except for 1 lane that is being translated to the remaining extraction lane.
			// Therefore, it is a splat shuffle. Ex:
			// ShufMask = { poison, poison, 0, poison }
			// TODO: The cost model has an option for a "broadcast" shuffle (splat-from-element-0), but no option for a more general
			// splat.
			let mask = scope List<int32>();
			if (!type.IsScalableVector)
			{
				Fill(mask, Count(type));
				mask[bestInsert] = (.)bestExtract;
			}
			newCost += ShuffleCost(.PermuteSingleSrc, type, type, mask, scope Value[](toShuffle));
		}
		// Aggressively form a vector op if the cost is equal because the transform may enable further optimization. Codegen can
		// reverse this transform (scalarize) if it was not profitable.
		return oldCost < newCost;
	}

	/// Create a shuffle that translates (shifts) 1 element from the input vector to a new element location.
	Value CreateShiftShuffle(Value vector, int oldIndex, int newIndex)
	{
		// The shuffle mask is poison except for 1 lane that is being translated to the new element index. Example for
		// OldIndex == 2 and NewIndex == 0: ShufMask = { 2, poison, poison, poison }
		let mask = scope List<int32>();
		Fill(mask, Count(vector.mType));
		mask[newIndex] = (.)oldIndex;
		return mBuilder.CreateShuffleVector(vector, mask, "shift");
	}

	/// Given an extract element instruction with constant index operand, shuffle the source vector (shift the scalar element) to a
	/// new index for extraction. Return null if the input can be constant folded.
	Value TranslateExtract(Instruction extract, int newIndex)
	{
		// Shufflevectors can only be created for fixed-width vectors.
		let source = extract.GetOperand(0);
		// If the extract can be constant-folded, this code is unsimplified. Defer to other passes to handle that.
		if (!IsFixed(source.mType) || (source is Constant))
			return null;
		return CreateShiftShuffle(source, ConstantIndex(extract), newIndex);
	}

	/// Match an instruction with extracted vector operands.
	bool FoldExtractExtract(Instruction inst)
	{
		// It is not safe to transform things like div, urem, etc. because we may create undefined behavior when executing those on
		// unknown vector elements.
		if (!ValueTracking.IsSafeToSpeculativelyExecute(inst))
			return false;
		Instruction ext0 = null, ext1 = null;
		SameSignPredicate predicate = .();
		let isCompare = Match(inst, m_Cmp(ref predicate, m_Instruction(ref ext0), m_Instruction(ref ext1)));
		if (!isCompare && !Match(inst, m_BinOp(m_Instruction(ref ext0), m_Instruction(ref ext1))))
			return false;
		Value v0 = null, v1 = null;
		uint64 c0 = 0, c1 = 0;
		if (!Match(ext0, m_ExtractElt(m_Value(ref v0), m_ConstantInt(ref c0))) || !Match(ext1, m_ExtractElt(m_Value(ref v1), m_ConstantInt(ref c1))) ||
			(v0.mType != v1.mType))
			return false;

		// If the scalar value 'I' is going to be re-inserted into a vector, then try to create an extract to that same element. The
		// extract/insert can be reduced to a "select shuffle".
		// TODO: If we add a larger pattern match that starts from an insert, this probably becomes unnecessary.
		uint64 insertIndex = 0;
		let hasInsert = inst.HasOneUse && Match(inst.UserBack, m_InsertElt(m_Value(), m_Value(), m_ConstantInt(ref insertIndex)));
		if (IsExtractExtractCheap(ext0, ext1, inst, let toChange, hasInsert ? (int)insertIndex : -1))
			return false;

		Value operand0 = v0, operand1 = v1;
		if (toChange != null)
		{
			let shuffled = TranslateExtract(toChange, (int)((toChange == ext0) ? c1 : c0));
			if (shuffled == null)
				return false;
			if (toChange == ext0)
				operand0 = shuffled;
			else
				operand1 = shuffled;
		}
		let index = (toChange == ext0) ? ext1.GetOperand(1) : ext0.GetOperand(1);
		Value result;
		if (isCompare)
		{
			// cmp Pred (extelt V0, ExtIndex), (extelt V1, ExtIndex) --> extelt (cmp Pred V0, V1), ExtIndex
			result = mBuilder.CreateExtractElement(mBuilder.CreateCmp(((CmpInst)inst).mPredicate, operand0, operand1), index, "foldExtExtCmp");
		}
		else
		{
			// bo (extelt V0, ExtIndex), (extelt V1, ExtIndex) --> extelt (bo V0, V1), ExtIndex
			let vector = mBuilder.CreateBinOp(inst.mOpcode, operand0, operand1, "foldExtExtBinop");
			// All IR flags are safe to back-propagate because any potential poison created in unused vector elements is discarded by
			// the extract.
			(vector as Instruction)?.CopyIRFlags(inst);
			result = mBuilder.CreateExtractElement(vector, index, "foldExtExtBinop");
		}
		mWorklist.Push(ext0);
		mWorklist.Push(ext1);
		Replace(inst, result);
		return true;
	}

	/// Try to replace an extract + scalar fneg + insert with a vector fneg + shuffle.
	bool FoldInsExtFNeg(Instruction inst)
	{
		// Match an insert (op (extract)) pattern.
		Value destination = null, source = null;
		uint64 insertIndex = 0, extractIndex = 0;
		Instruction negation = null, extract = null;
		if (!Match(inst, m_InsertElt(m_Value(ref destination), m_OneUse(m_Instruction(ref negation)), m_ConstantInt(ref insertIndex))))
			return false;
		// Note: This handles the canonical fneg instruction and "fsub -0.0, X".
		if (!Match(negation, m_FNeg(m_Instruction(ref extract))) || !Match(extract, m_ExtractElt(m_Value(ref source), m_ConstantInt(ref extractIndex))))
			return false;
		let type = destination.mType, sourceType = source.mType;
		if (!IsFixed(sourceType) || (type.ScalarType != sourceType.ScalarType))
			return false;
		// Ignore if insert/extract index is out of bounds or destination vector has one element
		let count = Count(type);
		if ((extractIndex > sourceType.NumElements) || (insertIndex >= (.)count) || (count == 1))
			return false;
		// We are inserting the negated element into the same lane that we extracted from. This is equivalent to a select-shuffle
		// that chooses all but the negated element from the destination vector.
		let mask = scope List<int32>();
		Identity(mask, count);
		mask[(int)insertIndex] = (.)((int)extractIndex % count + count);
		var oldCost = ArithmeticCost(.FNeg, type.ScalarType) + ElementCost(inst, type, (int)insertIndex);
		// If the extract has one use, it will be eliminated, so count it in the original cost. If it has more than one use, ignore
		// the cost because it will be the same before/after.
		if (extract.HasOneUse)
			oldCost += ElementCost(extract, sourceType, (int)extractIndex);
		var newCost = ArithmeticCost(.FNeg, sourceType) + ShuffleCost(.PermuteTwoSrc, type, type, mask);
		let changesLength = Count(sourceType) != count;
		// If the lengths of the two vectors are not equal, we need to add a length-change vector. Add this cost.
		let sourceMask = scope List<int32>();
		if (changesLength)
		{
			Fill(sourceMask, count);
			sourceMask[(int)extractIndex % count] = (.)extractIndex;
			newCost += ShuffleCost(.PermuteSingleSrc, type, sourceType, sourceMask);
		}
		if (newCost > oldCost)
			return false;
		let vector = InstructionSimplify.SimplifyUnOp(.FNeg, source, FastMathFlags(negation.mFlags & .FastMath), Query) ?? mBuilder.CreateFNegFMF(source, negation);
		Value shuffle;
		if (changesLength)
		{
			// shuffle DestVec, (shuffle (fneg SrcVec), poison, SrcMask), Mask
			let longer = mBuilder.CreateShuffleVector(vector, sourceMask);
			shuffle = mBuilder.CreateShuffleVector(destination, longer, mask);
			mWorklist.PushValue(longer);
		}
		else
			// shuffle DestVec, (fneg SrcVec), Mask
			shuffle = mBuilder.CreateShuffleVector(destination, vector, mask);
		mWorklist.PushValue(vector);
		Replace(inst, shuffle);
		return true;
	}

	/// Try to fold insert(binop(x,y),binop(a,b),idx) --> binop(insert(x,a,idx),insert(y,b,idx))
	bool FoldInsExtBinop(Instruction inst)
	{
		Instruction vector = null, scalar = null;
		uint64 index = 0;
		if (!Match(inst, m_InsertElt(m_OneUse(m_BinOp(ref vector)), m_OneUse(m_BinOp(ref scalar)), m_ConstantInt(ref index))))
			return false;
		// TODO: Add support for addlike etc.
		if (vector.mOpcode != scalar.mOpcode)
			return false;
		let type = inst.mType;
		let oldCost = InstCost(inst) + InstCost(vector) + InstCost(scalar);
		let newCost = ArithmeticCost(vector.mOpcode, type) +
			mTarget.GetVectorInstrCost(.InsertElement, type, cKind, (int)index, vector.GetOperand(0), scalar.GetOperand(0)) +
			mTarget.GetVectorInstrCost(.InsertElement, type, cKind, (int)index, vector.GetOperand(1), scalar.GetOperand(1));
		if (newCost > oldCost)
			return false;
		let insert0 = mBuilder.CreateInsertElement(vector.GetOperand(0), scalar.GetOperand(0), index);
		let insert1 = mBuilder.CreateInsertElement(vector.GetOperand(1), scalar.GetOperand(1), index);
		let result = mBuilder.CreateBinOp(vector.mOpcode, insert0, insert1);
		if (let made = result as Instruction)
		{
			made.CopyIRFlags(vector);
			made.AndIRFlags(scalar);
		}
		mWorklist.PushValue(insert0);
		mWorklist.PushValue(insert1);
		Replace(inst, result);
		return true;
	}

	/// insert (DstVec, (extract SrcVec, ExtIdx), InsIdx) --> shuffle (DstVec, SrcVec, Mask)
	bool FoldInsExtVectorToShuffle(Instruction inst)
	{
		Value destination = null, source = null;
		uint64 extractIndex = 0, insertIndex = 0;
		if (!Match(inst, m_InsertElt(m_Value(ref destination), m_ExtractElt(m_Value(ref source), m_ConstantInt(ref extractIndex)), m_ConstantInt(ref insertIndex))))
			return false;
		let type = inst.mType, sourceType = source.mType;
		// We can try combining vectors with different element sizes.
		if (!IsFixed(sourceType) || (sourceType.ElementType != type.ElementType))
			return false;
		let count = Count(type), sourceCount = Count(sourceType);
		if ((insertIndex >= (.)count) || (extractIndex >= (.)sourceCount) || (count == 1))
			return false;
		// Insertion into poison is a cheaper single operand shuffle.
		ShuffleKind kind;
		let mask = scope List<int32>();
		let changesLength = sourceCount != count;
		let swaps = (destination is PoisonValue) && !(source is UndefValue);
		if (swaps)
		{
			kind = .PermuteSingleSrc;
			Fill(mask, count);
			mask[(int)insertIndex] = (.)((int)extractIndex % count);
			Swap!(destination, source);
		}
		else
		{
			kind = .PermuteTwoSrc;
			Identity(mask, count);
			mask[(int)insertIndex] = (.)((int)extractIndex % count + count);
		}
		// Cost
		let extract = (Instruction)inst.GetOperand(1);
		let insertCost = ElementCost(inst, type, (int)insertIndex), extractCost = ElementCost(extract, type, (int)extractIndex);
		let oldCost = extractCost + insertCost;
		InstructionCost newCost = 0;
		let lengthMask = scope List<int32>();
		if (!changesLength)
		{
			// Ignore 'free' identity insertion shuffle.
			// TODO: getShuffleCost should return TCC_Free for Identity shuffles.
			if (!ShuffleVectorInst.IsIdentityMask(mask, sourceCount))
				newCost += ShuffleCost(kind, type, type, mask, scope Value[](destination, source));
		}
		else
		{
			// When creating a length-changing-vector, always try to keep the relevant element in an equivalent position, so that bulk
			// shuffles are more likely to be useful.
			Fill(lengthMask, count);
			lengthMask[(int)extractIndex % count] = (.)extractIndex;
			// Add cost for expanding or narrowing
			newCost = ShuffleCost(.PermuteSingleSrc, type, sourceType, lengthMask);
			newCost += ShuffleCost(kind, type, type, mask);
		}
		if (!extract.HasOneUse)
			newCost += extractCost;
		if (oldCost < newCost)
			return false;
		if (changesLength)
		{
			if (!swaps)
				source = mBuilder.CreateShuffleVector(source, lengthMask);
			else
				destination = mBuilder.CreateShuffleVector(destination, lengthMask);
		}
		// Canonicalize undef param to RHS to help further folds.
		if ((destination is UndefValue) && !(source is UndefValue))
		{
			ShuffleVectorInst.CommuteMask(mask, count);
			Swap!(destination, source);
		}
		Replace(inst, mBuilder.CreateShuffleVector(destination, source, mask));
		return true;
	}
}
