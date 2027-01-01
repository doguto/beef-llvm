// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VectorCombine.cpp: reductions, and folds of whole trees of operations and shuffles
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Vectorize;

extension VectorCombine
{
	static IntrinsicID ReductionFor(Opcode opcode)
	{
		switch (opcode)
		{
		case .Add: return .VectorReduceAdd;
		case .Mul: return .VectorReduceMul;
		case .And: return .VectorReduceAnd;
		case .Or: return .VectorReduceOr;
		case .Xor: return .VectorReduceXor;
		default: return .None;
		}
	}

	static IntrinsicID ReductionFor(IntrinsicID minMax)
	{
		switch (minMax)
		{
		case .Umin: return .VectorReduceUmin;
		case .Umax: return .VectorReduceUmax;
		case .Smin: return .VectorReduceSmin;
		case .Smax: return .VectorReduceSmax;
		default: return .None;
		}
	}

	static bool IsIntReduction(IntrinsicID id)
	{
		switch (id)
		{
		case .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor, .VectorReduceSmin, .VectorReduceSmax,
			.VectorReduceUmin, .VectorReduceUmax: return true;
		default: return false;
		}
	}

	static bool IsExtension(Instruction inst) => (inst?.mOpcode == .ZExt) || (inst?.mOpcode == .SExt);

	void AnalyzeCostOfVecReduction(CallBase call, out InstructionCost before, out InstructionCost after)
	{
		before = 0;
		let operand = call.GetOperand(0) as Instruction;
		let type = call.GetOperand(0).mType;
		let opcode = ExpandReductionsPass.GetArithmeticReductionInstruction(call.IntrinsicID);
		if (IsExtension(operand))
		{
			let from = operand.GetOperand(0).mType;
			before = CastCost(operand.mOpcode, type, from, operand);
			after = mTarget.GetExtendedReductionCost(opcode, operand.mOpcode == .ZExt, call.mType, from, cKind);
			return;
		}
		// The other case upstream checks for, the sum of extended products, is one of extended elements and never gets there.
		after = ReductionCost(opcode, type);
	}

	/// binop(vector_reduce(x), vector_reduce(y)) --> vector_reduce(binop(x, y))
	bool FoldBinopOfReductions(Instruction inst)
	{
		let opcode = inst.mOpcode;
		let id = (opcode == .Sub) ? IntrinsicID.VectorReduceAdd : ReductionFor(opcode);
		if (id == .None)
			return false;
		let call0 = inst.GetOperand(0) as CallBase, call1 = inst.GetOperand(1) as CallBase;
		if ((call0 == null) || (call0.IntrinsicID != id) || !call0.HasOneUse || (call1 == null) || (call1.IntrinsicID != id) || !call1.HasOneUse)
			return false;
		let v0 = call0.GetOperand(0), v1 = call1.GetOperand(0);
		let type = v0.mType;
		if (v1.mType != type)
			return false;
		let reduction = ExpandReductionsPass.GetArithmeticReductionInstruction(id);
		AnalyzeCostOfVecReduction(call0, let before0, let after0);
		AnalyzeCostOfVecReduction(call1, let before1, let after1);
		let oldCost = after0 + after1 + InstCost(inst);
		let newCost = before0 + before1 + ArithmeticCost(opcode, type) + ReductionCost(reduction, type);
		if ((newCost >= oldCost) || !newCost.IsValid)
			return false;
		let vector = (opcode == .Or) ? mBuilder.CreateOr(v0, v1, "", inst.mFlags.HasFlag(.Disjoint)) : mBuilder.CreateBinOp(opcode, v0, v1);
		Replace(inst, mBuilder.CreateIntrinsic(id, scope IRType[](type), scope Value[](vector)));
		return true;
	}

	/// Given a commutative reduction, the order of the input lanes does not alter the results. We can use this to remove certain shuffles
	/// feeding the reduction, removing the need to shuffle at all.
	bool FoldShuffleFromReductions(Instruction inst)
	{
		let call = (CallBase)inst;
		if (!IsIntReduction(call.IntrinsicID))
			return false;
		// Find all the inputs when looking through operations that do not alter the lane order (binops, for example). Currently we look for
		// a single shuffle, and can ignore splat values.
		let work = scope List<Value>();
		let visited = scope SetVector<Value>();
		ShuffleVectorInst shuffle = null;
		if (call.GetOperand(0) is Instruction)
			work.Add(call.GetOperand(0));
		for (int i = 0; i < work.Count; i++)
		{
			let value = work[i];
			if (visited.Contains(value))
				continue;
			// Splats don't change the order, so can be safely ignored.
			if (VectorUtils.IsSplatValue(value))
				continue;
			visited.Add(value);
			let source = value as Instruction;
			if (source == null)
				return false;
			if (source.mOpcode.IsBinaryOp)
			{
				for (int j < source.NumOperands)
					work.Add(source.GetOperand(j));
				continue;
			}
			let found = source as ShuffleVectorInst;
			if ((found == null) || ((shuffle != null) && (shuffle != found)))
				return false;
			shuffle = found;
		}
		if (shuffle == null)
			return false;
		// Check all uses of the binary ops and shuffles are also included in the lane-invariant operations (Visited should be the list of
		// lanewise instructions, including the shuffle that we found).
		for (let value in visited)
		{
			for (let user in value.Users)
			{
				if (!visited.Contains(user) && (user != inst))
					return false;
			}
		}
		let type = call.GetOperand(0).mType, from = shuffle.GetOperand(0).mType;
		if (!IsFixed(type) || !IsFixed(from))
			return false;
		// Find the mask from sorting the lanes into order. This is most likely to become a identity or concat mask. Undef elements are
		// pushed to the end.
		let sorted = scope List<int32>()..AddRange(shuffle.mMask);
		sorted.Sort(scope (a, b) => (uint32)a <=> (uint32)b);
		let kind = AllBelow(sorted, Count(from)) ? ShuffleKind.PermuteSingleSrc : ShuffleKind.PermuteTwoSrc;
		let oldCost = ShuffleCost(kind, type, from, shuffle.mMask), newCost = ShuffleCost(kind, type, from, sorted);
		if (newCost < oldCost)
		{
			mBuilder.SetInsertPoint(shuffle);
			Replace(shuffle, mBuilder.CreateShuffleVector(shuffle.GetOperand(0), shuffle.GetOperand(1), sorted));
			return true;
		}
		// See if we can re-use foldSelectShuffle, getting it to reduce the size of the shuffle into a nicer order, as it can ignore the order
		// of the shuffles.
		return FoldSelectShuffle(shuffle, true);
	}

	/// For a given chain of patterns of the following form:
	///
	///   %1 = shufflevector <n x ty1> %0, <n x ty1> poison <n x ty2> mask
	///   %2 = tail call <n x ty1> llvm.<umin/umax/smin/smax>(<n x ty1> %0, <n x ty1> %1)
	///     OR
	///   %2 = add/mul/or/and/xor <n x ty1> %0, %1
	///   ...
	///   %i = extractelement <n x ty1> %(i-1), 0
	///
	/// Where: mask follows a partition pattern that halves the elements each time. Then it is a reduction of %0.
	bool FoldShuffleChainsToReduce(Instruction inst)
	{
		// Try to match ExtractElement
		Value last = null;
		if (!Match(inst, m_ExtractElt(m_Value(ref last), m_Zero())))
			return false;
		if (!IsFixed(last.mType))
			return false;
		let count = Count(last.mType);
		if (count < 2)
			return false;
		// Number of levels would be ~log2(n), considering we always partition the vector by half for this fold pattern.
		let levels = MathExtras.Log2Ceil((.)count);
		int visited = 0;
		int half = 1, parity = 0;
		// This is how we generalise halving to vectors with an odd number of elements: a set bit tells that the lower part has one more.
		int bit = levels - 1;
		for (int current = count; current > 1; current = (current + 1) / 2)
		{
			if ((current & 1) != 0)
				parity |= 1 << bit;
			bit--;
		}

		InstructionCost oldCost = 0;
		IntrinsicID? commonID = null;
		Opcode? commonOpcode = null;
		bool isFirst = true, wantsOperation = true;
		// The operands of the operation seen last: that with the shuffle comes second.
		Value previous0 = null, previous1 = null;
		let work = scope List<Value>()..Add(last);
		for (int i = 0; i < work.Count; i++)
		{
			let value = work[i] as Instruction;
			if (value == null)
				return false;
			let call = value as CallBase;
			let isMinMax = (call != null) && (call.IntrinsicID != .None);
			if (isMinMax || value.mOpcode.IsBinaryOp)
			{
				if (!wantsOperation || (!isFirst && ((previous0 == null) || (previous1 == null))))
					return false;
				// For the first found operation, it must be the operand of the extract, otherwise the unshuffled operand of the last one.
				if (value != (isFirst ? last : previous0))
					return false;
				isFirst = false;
				if (isMinMax)
				{
					if (!commonID.HasValue)
						commonID = call.IntrinsicID;
					if ((call.IntrinsicID != commonID.Value) || !commonID.Value.IsIntMinMax)
						return false;
				}
				else
				{
					if (!commonOpcode.HasValue)
						commonOpcode = value.mOpcode;
					if ((value.mOpcode != commonOpcode.Value) || (ReductionFor(value.mOpcode) == .None))
						return false;
				}
				previous0 = value.GetOperand(0);
				previous1 = value.GetOperand(1);
				wantsOperation = false;
				oldCost += isMinMax ? mTarget.GetIntrinsicTypeCost(commonID.Value, value.mType, scope IRType[](previous0.mType, previous1.mType), cKind) :
					ArithmeticCost(commonOpcode.Value, value.mType);
				if (!(previous1 is ShuffleVectorInst))
					Swap!(previous0, previous1);
				work.Add(previous1);
				work.Add(previous0);
			}
			else if (let shuffle = value as ShuffleVectorInst)
			{
				// We shouldn't have any null values in the previous vectors, is so, there was a mismatch in pattern.
				if (wantsOperation || (previous0 == null) || (previous1 == null) || (shuffle != previous1))
					return false;
				let mask = shuffle.mMask;
				if ((shuffle.GetOperand(0) != previous0) || !Match(shuffle.GetOperand(1), m_Poison()))
					return false;
				// Subtract the parity mask when checking the condition.
				for (int j < mask.Count)
				{
					if ((j < half) ? (mask[j] != half + j - (parity & 1)) : (mask[j] != -1))
						return false;
				}
				// Update mask values.
				half *= 2;
				half -= parity & 1;
				parity >>= 1;
				oldCost += ShuffleCost(.PermuteSingleSrc, shuffle.mType, shuffle.mType, mask);
				visited++;
				if ((parity == 0) && (visited == levels))
					break;
				wantsOperation = true;
			}
			else
				return false;
		}
		// Pattern should end with a shuffle op.
		if (wantsOperation)
			return false;
		let source = previous0;
		if (source == null)
			return false;
		let id = commonID.HasValue ? ReductionFor(commonID.Value) : ReductionFor(commonOpcode.Value);
		if (id == .None)
			return false;
		let newCost = mTarget.GetIntrinsicTypeCost(id, source.mType, scope IRType[](source.mType), cKind);
		if (newCost >= oldCost)
			return false;
		Replace(inst, mBuilder.CreateIntrinsic(id, scope IRType[](source.mType), scope Value[](source)));
		return true;
	}

	/// Determine if its more efficient to fold:
	///   reduce(trunc(x)) -> trunc(reduce(x)).
	///   reduce(sext(x))  -> sext(reduce(x)).
	///   reduce(zext(x))  -> zext(reduce(x)).
	bool FoldCastFromReductions(Instruction inst)
	{
		let call = (CallBase)inst;
		let id = call.IntrinsicID;
		bool truncOnly = false;
		switch (id)
		{
		case .VectorReduceAdd, .VectorReduceMul: truncOnly = true;
		case .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor:
		default: return false;
		}
		let cast = call.GetOperand(0) as Instruction;
		if ((cast == null) || !cast.HasOneUse || !((cast.mOpcode == .Trunc) || (!truncOnly && IsExtension(cast))))
			return false;
		let opcode = ExpandReductionsPass.GetArithmeticReductionInstruction(id);
		let source = cast.GetOperand(0);
		let from = source.mType, type = cast.mType, to = inst.mType;
		let oldCost = ReductionCost(opcode, type) + CastCost(cast.mOpcode, type, from, cast);
		let newCost = ReductionCost(opcode, from) + CastCost(cast.mOpcode, to, type.ScalarType);
		if ((oldCost <= newCost) || !newCost.IsValid)
			return false;
		let reduced = mBuilder.CreateIntrinsic(from.ScalarType, id, scope Value[](source));
		Replace(inst, mBuilder.CreateCast(cast.mOpcode, reduced, to));
		return true;
	}

	/// Returns true if this ShuffleVectorInst eventually feeds into a vector reduction intrinsic (e.g., vector_reduce_add) by only following
	/// chains of shuffles and binary operators (in any combination/order). The search does not go deeper than the given Depth.
	static bool FeedsIntoVectorReduction(ShuffleVectorInst shuffle)
	{
		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>()..Add(shuffle);
		bool found = false;
		while (!work.IsEmpty)
		{
			for (let value in work.PopBack().Users)
			{
				let user = value as Instruction;
				if ((user == null) || !visited.Add(user))
					continue;
				if (visited.Count > 32)
					return false;
				if (let call = user as CallBase)
				{
					// More than one reduction reached
					if (found || !IsIntReduction(call.IntrinsicID))
						return false;
					found = true;
					continue;
				}
				if (!user.mOpcode.IsBinaryOp && !(user is ShuffleVectorInst))
					return false;
				work.Add(user);
			}
		}
		return found;
	}

	struct MaskEntry
	{
		public int32 mElement;
		public int32 mPosition;

		public this(int32 element, int32 position)
		{
			mElement = element;
			mPosition = position;
		}
	}

	/// The position of the element, which is appended if it is not there.
	static int32 Reconstruct(List<MaskEntry> entries, int32 element, int first)
	{
		for (let entry in entries)
		{
			if (entry.mElement == element)
				return (.)(first + @entry.Index);
		}
		let position = (int32)(first + entries.Count);
		entries.Add(.(element, position));
		return position;
	}

	static int32 IndexOfPosition(List<MaskEntry> entries, int32 position)
	{
		for (let entry in entries)
		{
			if (entry.mPosition == position)
				return (.)@entry.Index;
		}
		Runtime.FatalError("Expected all entries in Mask");
	}

	/// Whether the mask was not there yet.
	static bool AddMask(List<List<int32>> masks, Span<int32> mask)
	{
		for (let other in masks)
		{
			if (AreEqual(other, mask))
				return false;
		}
		masks.Add(new List<int32>()..AddRange(mask));
		return true;
	}

	/// The cost of a shuffle, where equal parts of the size of a register count once.
	InstructionCost AdjustedShuffleCost(IRType type, Span<int32> mask, int maxElements, List<List<int32>> seen)
	{
		let cost = ShuffleCost(.PermuteTwoSrc, type, type, mask);
		let groups = mask.Length / maxElements;
		if (groups < 2)
			return cost;
		int unique = 0;
		for (int i < groups)
		{
			if (AddMask(seen, mask.Slice(i * maxElements, maxElements)))
				unique++;
		}
		return cost.IsValid ? InstructionCost(cost.mValue * unique / groups) : cost;
	}

	/// This method looks for groups of shuffles acting on binops, of the form:
	///   %x = shuffle ...
	///   %y = shuffle ...
	///   %a = binop %x, %y
	///   %b = binop %x, %y
	///   shuffle %a, %b, selectmask
	/// We may, especially if the shuffle is wider than legal, be able to convert the shuffle to a form where only parts of a and b need to be
	/// computed. On architectures with no obvious "select" shuffle, this can reduce the total number of operations if the target reports them as
	/// cheaper.
	bool FoldSelectShuffle(Instruction inst, bool fromReduction = false)
	{
		let root = (ShuffleVectorInst)inst;
		let type = inst.mType;
		let op0 = root.GetOperand(0) as Instruction, op1 = root.GetOperand(1) as Instruction;
		if ((op0 == null) || (op1 == null) || (op0 == op1) || !op0.mOpcode.IsBinaryOp || !op1.mOpcode.IsBinaryOp || (type != op0.mType))
			return false;
		let shuffle0A = op0.GetOperand(0) as Instruction, shuffle0B = op0.GetOperand(1) as Instruction;
		let shuffle1A = op1.GetOperand(0) as Instruction, shuffle1B = op1.GetOperand(1) as Instruction;
		let inputs = scope SetVector<Instruction>();
		for (let input in scope Instruction[](shuffle0A, shuffle0B, shuffle1A, shuffle1B))
		{
			if (input == null)
				return false;
			inputs.Add(input);
		}
		for (let input in inputs)
		{
			if ((input.NumOperands == 0) || (input.GetOperand(0).mType != type))
				return false;
			for (let value in input.Users)
			{
				let user = (Instruction)value;
				if ((user != op0) && (user != op1) && !((user is ShuffleVectorInst) && (inputs.Contains(user) || Local.IsTriviallyDead(user))))
					return false;
			}
		}

		// Collect all the uses that are shuffles that we can transform together. We may not have a single shuffle, but a group that can all
		// be transformed together profitably.
		let shuffles = scope List<ShuffleVectorInst>();
		for (let operation in scope Instruction[](op0, op1))
		{
			for (let value in operation.Users)
			{
				let user = value as ShuffleVectorInst;
				if ((user == null) || (user.mType != type) || ((user.GetOperand(0) != op0) && (user.GetOperand(0) != op1)) ||
					((user.GetOperand(1) != op0) && (user.GetOperand(1) != op1)))
					return false;
				if (!shuffles.Contains(user))
					shuffles.Add(user);
			}
		}
		// From a reduction, we need to be processing a single shuffle, otherwise the other uses will not be lane-invariant.
		if (fromReduction && (shuffles.Count > 1))
			return false;
		// Add any shuffle uses for the shuffles we have found, to include them in our cost calculations.
		if (!fromReduction)
		{
			// Upstream adds to the list in a loop over it, which sees only the shuffles it began with.
			let initial = shuffles.Count;
			for (int i < initial)
			{
				for (let value in shuffles[i].Users)
				{
					let user = value as ShuffleVectorInst;
					if ((user != null) && (user.GetOperand(1) is UndefValue) && (user.mType == type))
						shuffles.Add(user);
				}
			}
		}

		// For each of the output shuffles, we try to sort all the first vector elements to the beginning, followed by the second array elements
		// at the end. If the binops are legalized to smaller vectors, this may reduce total number of binops. We compute the ReconstructMask mask
		// needed to convert back to the original lane order.
		let v1 = scope List<MaskEntry>(), v2 = scope List<MaskEntry>();
		let originalMasks = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(originalMasks); }
		int maxV1 = 0, maxV2 = 0;
		let count = Count(type);
		for (let shuffle in shuffles)
		{
			let mask = scope:: List<int32>()..AddRange(shuffle.mMask);
			// Check the operands are the same as the original, or reversed (in which case we need to commute the mask).
			var operand0 = shuffle.GetOperand(0), operand1 = shuffle.GetOperand(1);
			if (operand1 is UndefValue)
			{
				let inner = (ShuffleVectorInst)operand0;
				operand0 = inner.GetOperand(0);
				operand1 = inner.GetOperand(1);
				for (var element in ref mask)
				{
					if (element >= inner.mMask.Count)
						return false;
					if (element >= 0)
						element = inner.mMask[element];
				}
			}
			if ((operand0 == op1) && (operand1 == op0))
			{
				Swap!(operand0, operand1);
				ShuffleVectorInst.CommuteMask(mask, count);
			}
			if ((operand0 != op0) || (operand1 != op1))
				return false;
			// Calculate the reconstruction mask for this shuffle, as the mask needed to take the packed values from Op0/Op1 and reconstructing
			// to the original order.
			let reconstructed = new List<int32>();
			originalMasks.Add(reconstructed);
			for (let element in mask)
			{
				if (element < 0)
					reconstructed.Add(-1);
				else if (element < count)
				{
					maxV1 = Math.Max(maxV1, element);
					reconstructed.Add(Reconstruct(v1, element, 0));
				}
				else
				{
					maxV2 = Math.Max(maxV2, element - count);
					reconstructed.Add(Reconstruct(v2, (.)(element - count), count));
				}
			}
			// For reductions, we know that the lane ordering out doesn't alter the result. In-order can help simplify the shuffle away.
			if (fromReduction)
				reconstructed.Sort();
		}
		// If the Maximum element used from V1 and V2 are not larger than the new vectors, the vectors are already packes and performing the
		// optimization again will likely not help any further. This also prevents us from getting stuck in a cycle in case the costs do not
		// also rule it out.
		if (v1.IsEmpty || v2.IsEmpty || ((maxV1 == v1.Count - 1) && (maxV2 == v2.Count - 1)))
			return false;

		// GetBaseMaskValue takes one of the inputs, which may either be a shuffle, a shuffle of another shuffle, or not a shuffle (that is
		// treated like a identity shuffle).
		int32 GetBaseMaskValue(Instruction input, int32 element)
		{
			let shuffle = input as ShuffleVectorInst;
			if (shuffle == null)
				return element;
			if (shuffle.GetOperand(1) is UndefValue)
			{
				let inner = shuffle.GetOperand(0) as ShuffleVectorInst;
				if ((inner != null) && inputs.Contains(inner))
				{
					// Poison elements stay so; upstream reads in front of the mask.
					let middle = shuffle.mMask[element];
					return (middle < 0) ? -1 : inner.mMask[middle];
				}
			}
			return shuffle.mMask[element];
		}
		// Attempt to sort the inputs my ascending mask values to make simpler input shuffles and push complex shuffles down to the uses. We sort on
		// the first of the two input shuffle orders, to try and get at least one input into a nice order.
		Algorithms.StableSort(v1, scope [&] (a, b) => GetBaseMaskValue(shuffle0A, a.mElement) < GetBaseMaskValue(shuffle0A, b.mElement));
		Algorithms.StableSort(v2, scope [&] (a, b) => GetBaseMaskValue(shuffle1A, a.mElement) < GetBaseMaskValue(shuffle1A, b.mElement));

		// Calculate our ReconstructMasks from the OrigReconstructMasks and the modified order of the input shuffles.
		let masks = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(masks); }
		for (let original in originalMasks)
		{
			let mask = new List<int32>();
			masks.Add(mask);
			for (let element in original)
				mask.Add((element < 0) ? -1 : (element < count) ? IndexOfPosition(v1, element) : (int32)count + IndexOfPosition(v2, element));
		}

		// Calculate the masks needed for the new input shuffles, which get padded with undef
		let mask0A = scope List<int32>(), mask0B = scope List<int32>(), mask1A = scope List<int32>(), mask1B = scope List<int32>();
		for (let entry in v1)
		{
			mask0A.Add(GetBaseMaskValue(shuffle0A, entry.mElement));
			mask0B.Add(GetBaseMaskValue(shuffle0B, entry.mElement));
		}
		for (let entry in v2)
		{
			mask1A.Add(GetBaseMaskValue(shuffle1A, entry.mElement));
			mask1B.Add(GetBaseMaskValue(shuffle1B, entry.mElement));
		}
		for (let mask in scope List<int32>[](mask0A, mask0B, mask1A, mask1B))
		{
			while (mask.Count < count)
				mask.Add(-1);
		}

		InstructionCost CostOf(Instruction input)
		{
			let shuffle = input as ShuffleVectorInst;
			return (shuffle == null) ? 0 : ShuffleCost((shuffle.GetOperand(1) is UndefValue) ? .PermuteSingleSrc : .PermuteTwoSrc, type, type, shuffle.mMask);
		}
		let elementSize = type.ElementType.PrimitiveSizeInBits;
		// Upstream divides by zero for pointers; those have no operation.
		let maxElements = mTarget.VectorRegisterBitWidth / elementSize;
		// When there are multiple shufflevector operations on the same input, especially when the vector length is larger than the register size,
		// identical shuffle patterns may occur across different groups of elements. To avoid overestimating the cost by counting these repeated
		// shuffles more than once, we only account for unique shuffle patterns. This adjustment prevents inflated costs in the cost model for wide
		// vectors that require multiple registers.
		if (maxElements == 0)
			return false;
		let seen = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(seen); }

		var before = ArithmeticCost(op0.mOpcode, type) + ArithmeticCost(op1.mOpcode, type);
		for (let shuffle in shuffles)
			before += CostOf(shuffle);
		// This set helps us only cost each unique shuffle once.
		let first = inputs[0] as ShuffleVectorInst;
		bool haveSameOperands = (inputs.Count >= 2) && (first != null);
		for (let input in inputs)
			haveSameOperands = haveSameOperands && (input is ShuffleVectorInst) && (input.GetOperand(0) == first.GetOperand(0)) && (input.GetOperand(1) == first.GetOperand(1));
		for (let input in inputs)
			before += haveSameOperands ? AdjustedShuffleCost(type, ((ShuffleVectorInst)input).mMask, maxElements, seen) : CostOf(input);

		// The new binops will be unpredicated for lanes past the used shuffle lengths. FIXME: This types.size() may not be legal.
		var after = ArithmeticCost(op0.mOpcode, Vector(type.ScalarType, v1.Count)) + ArithmeticCost(op1.mOpcode, Vector(type.ScalarType, v2.Count));
		ClearAndDeleteItems!(seen);
		for (let mask in masks)
			after += AdjustedShuffleCost(type, mask, maxElements, seen);
		ClearAndDeleteItems!(seen);
		for (let mask in scope List<int32>[](mask0A, mask0B, mask1A, mask1B))
		{
			if (AddMask(seen, mask))
				after += ShuffleCost(.PermuteTwoSrc, type, type, mask);
		}
		if ((before < after) || ((before == after) && !FeedsIntoVectorReduction(root)))
			return false;

		// The cost model has passed, create the new instructions.
		Value GetShuffleOperand(Instruction input, int operand)
		{
			let shuffle = input as ShuffleVectorInst;
			if (shuffle == null)
				return input;
			if (shuffle.GetOperand(1) is UndefValue)
			{
				let inner = shuffle.GetOperand(0) as ShuffleVectorInst;
				if ((inner != null) && inputs.Contains(inner))
					return inner.GetOperand(operand);
			}
			return shuffle.GetOperand(operand);
		}
		Value MakeInput(Instruction input, List<int32> mask)
		{
			mBuilder.SetInsertPoint(input.InsertionPointAfterDef);
			return mBuilder.CreateShuffleVector(GetShuffleOperand(input, 0), GetShuffleOperand(input, 1), mask);
		}
		let new0A = MakeInput(shuffle0A, mask0A), new0B = MakeInput(shuffle0B, mask0B);
		let new1A = MakeInput(shuffle1A, mask1A), new1B = MakeInput(shuffle1B, mask1B);
		mBuilder.SetInsertPoint(op0);
		let result0 = mBuilder.CreateBinOp(op0.mOpcode, new0A, new0B);
		(result0 as Instruction)?.CopyIRFlags(op0, true);
		mBuilder.SetInsertPoint(op1);
		let result1 = mBuilder.CreateBinOp(op1.mOpcode, new1A, new1B);
		(result1 as Instruction)?.CopyIRFlags(op1, true);
		for (int i < masks.Count)
		{
			mBuilder.SetInsertPoint(shuffles[i]);
			Replace(shuffles[i], mBuilder.CreateShuffleVector(result0, result1, masks[i]), false);
		}
		mWorklist.PushValue(new0A);
		mWorklist.PushValue(new0B);
		mWorklist.PushValue(new1A);
		mWorklist.PushValue(new1B);
		return true;
	}

	/// Check if instruction depends on ZExt and this ZExt can be moved after the instruction. Move ZExt if it is profitable. For example:
	///   logic(zext(x),y) -> zext(logic(x,trunc(y)))
	///   lshr((zext(x),y) -> zext(lshr(x,trunc(y)))
	/// Cost model calculations takes into account if zext(x) has other users and whether it can be propagated through them too.
	bool ShrinkType(Instruction inst)
	{
		Value source = null, other = null;
		if (!Match(inst, m_c_BitwiseLogic(m_ZExt(m_Value(ref source)), m_Value(ref other))) &&
			!Match(inst, m_LShr(m_ZExt(m_Value(ref source)), m_Value(ref other))))
			return false;
		let extended = inst.GetOperand((inst.GetOperand(0) == other) ? 1 : 0);
		let big = inst.mType, small = source.mType;
		let width = small.ElementType.PrimitiveSizeInBits;
		if (inst.mOpcode == .LShr)
		{
			// Check that the shift amount is less than the number of bits in the smaller type. Otherwise, the smaller lshr will return a poison
			// value.
			let known = ValueTracking.ComputeKnownBits(inst.GetOperand(1), mLayout);
			if (known.MaxValue.UGe((.)width))
				return false;
		}
		else
		{
			// Check that the expression overall uses at most the same number of bits as ZExted
			if (ValueTracking.ComputeKnownBits(inst, mLayout).CountMaxActiveBits > width)
				return false;
		}
		// Calculate costs of leaving current IR as it is and moving ZExt operation later, along with adding truncates if needed
		let extendCost = CastCost(.ZExt, big, small);
		var currentCost = extendCost;
		InstructionCost shrinkCost = 0;
		// Calculate total cost and check that we can propagate through all ZExt users
		for (let value in extended.Users)
		{
			let user = (Instruction)value;
			if (user != inst)
			{
				if (!user.mOpcode.IsBinaryOp)
					return false;
				// Check if we can propagate ZExt through its other users
				if (ValueTracking.ComputeKnownBits(user, mLayout).CountMaxActiveBits > width)
					return false;
			}
			currentCost += ArithmeticCost(user.mOpcode, big);
			shrinkCost += ArithmeticCost(user.mOpcode, small);
			shrinkCost += extendCost;
		}
		// If the other instruction operand is not a constant, we'll need to generate a truncate instruction. So we have to adjust cost
		if (!(other is Constant))
			shrinkCost += CastCost(.Trunc, small, big);
		// If the cost of shrinking types and leaving the IR is the same, we'll lean towards modifying the IR because shrinking opens opportunities
		// for other shrinking optimisations.
		if (shrinkCost > currentCost)
			return false;
		mBuilder.SetInsertPoint(inst);
		var a = source;
		var b = mBuilder.CreateTrunc(other, small);
		// Keep the order of operands the same
		if (inst.GetOperand(0) == other)
			Swap!(a, b);
		let result = (Instruction)mBuilder.CreateBinOp(inst.mOpcode, a, b);
		result.CopyIRFlags(inst);
		result.CopyMetadata(inst);
		Replace(inst, mBuilder.CreateZExt(result, big));
		return true;
	}

	// Trees of operations with shuffles at the leaves

	/// An element of a value, or none if that is poison.
	struct InstLane
	{
		public Value mValue;
		public int32 mLane;

		public this(Value value, int32 lane)
		{
			mValue = value;
			mLane = lane;
		}
	}

	/// The place where an operand is used, together with the operand's first element.
	struct Leaf : IHashable
	{
		public Value mValue;
		public Use* mUse;

		public this(Value value, Use* use)
		{
			mValue = value;
			mUse = use;
		}

		public int GetHashCode() => (int)(void*)mUse;
		public static bool operator==(Self a, Self b) => (a.mValue == b.mValue) && (a.mUse == b.mUse);
	}

	static InstLane LookThroughShuffles(Value value, int32 lane)
	{
		var value, lane;
		while (true)
		{
			let shuffle = value as ShuffleVectorInst;
			if (shuffle == null)
				break;
			let count = Count(shuffle.GetOperand(0).mType);
			let element = shuffle.mMask[lane];
			if (element < 0)
				return .(null, -1);
			let isSecond = element >= count;
			value = shuffle.GetOperand(isSecond ? 1 : 0);
			lane = isSecond ? (int32)(element - count) : element;
		}
		return .(value, lane);
	}

	static void GenerateLanesFromOperand(List<InstLane> item, int operand, List<InstLane> result)
	{
		for (let lane in item)
			result.Add((lane.mValue != null) ? LookThroughShuffles(((Instruction)lane.mValue).GetOperand(operand), lane.mLane) : .(null, -1));
	}

	/// Detect concat of multiple values into a vector
	bool IsFreeConcat(List<InstLane> item)
	{
		let type = item[0].mValue.mType;
		let count = Count(type);
		if ((item.Count == count) || (count == 1) || (item.Count % count != 0))
			return false;
		// Check that the concat is free, usually meaning that the type will be split during legalization.
		let mask = scope List<int32>();
		Identity(mask, count * 2);
		if (ShuffleCost(.PermuteTwoSrc, Vector(type.ScalarType, count * 2), type, mask) != 0)
			return false;
		let slices = item.Count / count;
		// Currently we generate a tree of shuffles for the concats, which limits us to a power2.
		if (!MathExtras.IsPowerOf2((.)slices))
			return false;
		for (int slice < slices)
		{
			let value = item[slice * count].mValue;
			if ((value == null) || (value.mType != type))
				return false;
			for (int element < count)
			{
				let lane = item[slice * count + element];
				if ((lane.mLane != element) || (lane.mValue != value))
					return false;
			}
		}
		return true;
	}

	/// The leaves of a tree by what they become.
	class Leaves
	{
		public HashSet<Leaf> mIdentity = new .() ~ delete _;
		public HashSet<Leaf> mSplat = new .() ~ delete _;
		public HashSet<Leaf> mConcat = new .() ~ delete _;
	}

	/// The flags that all operations have in common.
	static void PropagateIRFlags(Value value, List<InstLane> item)
	{
		let inst = value as Instruction;
		if (inst == null)
			return;
		inst.CopyIRFlags(item[0].mValue);
		for (let lane in item)
		{
			if ((lane.mValue != null) && (lane.mValue is Instruction) && (((Instruction)lane.mValue).mOpcode == ((Instruction)item[0].mValue).mOpcode))
				inst.AndIRFlags(lane.mValue);
		}
	}

	Value GenerateNewInstTree(List<InstLane> item, Use* from, IRType type, Leaves leaves)
	{
		let front = item[0].mValue;
		let leaf = Leaf(front, from);
		if (leaves.mIdentity.Contains(leaf))
			return front;
		if (leaves.mSplat.Contains(leaf))
		{
			let mask = scope List<int32>();
			Fill(mask, Count(type), item[0].mLane);
			return mBuilder.CreateShuffleVector(front, mask);
		}
		if (leaves.mConcat.Contains(leaf))
		{
			var count = Count(front.mType);
			let values = scope List<Value>();
			for (int i < item.Count / count)
				values.Add(item[i * count].mValue);
			while (values.Count > 1)
			{
				count *= 2;
				let mask = scope:: List<int32>();
				Identity(mask, count);
				let pairs = values.Count / 2;
				for (int i < pairs)
					values[i] = mBuilder.CreateShuffleVector(values[i * 2], values[i * 2 + 1], mask);
				values.Count = pairs;
			}
			return values[0];
		}

		let inst = (Instruction)front;
		let call = inst as CallBase;
		let count = (call != null) ? call.mNumArgs : inst.NumOperands;
		let operands = scope List<Value>();
		for (int i < count)
		{
			if ((call != null) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(call.IntrinsicID, i))
			{
				operands.Add(call.GetOperand(i));
				continue;
			}
			let lanes = scope:: List<InstLane>();
			GenerateLanesFromOperand(item, i, lanes);
			operands.Add(GenerateNewInstTree(lanes, inst.GetOperandUse(i), type, leaves));
		}
		let to = inst.mType.ScalarType;
		let toType = Vector(to, Count(type));
		Value result;
		if (inst.mOpcode.IsBinaryOp)
			result = mBuilder.CreateBinOp(inst.mOpcode, operands[0], operands[1]);
		else if (let compare = inst as CmpInst)
			result = mBuilder.CreateCmp(compare.mPredicate, operands[0], operands[1]);
		else if (inst.mOpcode == .Select)
			result = mBuilder.CreateSelect(operands[0], operands[1], operands[2], "", inst);
		else if (inst.mOpcode.IsCast)
			result = mBuilder.CreateCast(inst.mOpcode, operands[0], toType);
		else if (call != null)
			result = mBuilder.CreateIntrinsic(toType, call.IntrinsicID, operands);
		else
			result = InstructionSimplify.SimplifyUnOp(inst.mOpcode, operands[0], Query) ?? mBuilder.CreateUnOp(inst.mOpcode, operands[0]);
		PropagateIRFlags(result, item);
		return result;
	}

	static bool AreLanesEquivalent(List<InstLane> item)
	{
		let front = item[0].mValue as Instruction;
		if (front == null)
			return false;
		for (int i = 1; i < item.Count; i++)
		{
			let value = item[i].mValue;
			if (value == null)
				continue;
			let inst = value as Instruction;
			if ((inst == null) || !inst.HasOneUser || (inst.mOpcode != front.mOpcode))
				return false;
			if (let compare = inst as CmpInst)
			{
				if (compare.mPredicate != ((CmpInst)front).mPredicate)
					return false;
			}
			if (inst.mOpcode.IsCast && (inst.GetOperand(0).mType.ScalarType != front.GetOperand(0).mType.ScalarType))
				return false;
			if ((inst.mOpcode == .Select) && (!inst.GetOperand(0).mType.IsVector || (inst.GetOperand(0).mType != front.GetOperand(0).mType)))
				return false;
			if (let call = inst as CallBase)
			{
				if ((call.IntrinsicID == .None) || (call.IntrinsicID != ((CallBase)front).IntrinsicID) || (call.mBundles != null))
					return false;
			}
		}
		return true;
	}

	enum LeafKind { None, Identity, Splat }

	LeafKind GetLeafKind(List<InstLane> item, IRType type)
	{
		let front = item[0].mValue;
		// Look for an identity value.
		if ((item[0].mLane == 0) && (Count(front.mType) == Count(type)))
		{
			bool isIdentity = true;
			for (int i = 1; isIdentity && (i < item.Count); i++)
			{
				let value = item[i].mValue;
				isIdentity = (value == null) || ((value.mType == front.mType) && (PeekThroughBitcasts(value) == PeekThroughBitcasts(front)) && (item[i].mLane == i));
			}
			if (isIdentity)
				return .Identity;
		}
		// Look for constants, for the moment only supporting constant splats.
		let splat = (front as Constant)?.GetSplatValue();
		if (splat != null)
		{
			bool isSplat = true;
			for (int i = 1; isSplat && (i < item.Count); i++)
			{
				let value = item[i].mValue;
				isSplat = (value == null) || ((value as Constant)?.GetSplatValue() == splat);
			}
			if (isSplat)
				return .Splat;
		}
		// Look for a splat value.
		for (int i = 1; i < item.Count; i++)
		{
			if ((item[i].mValue != null) && ((item[i].mValue != front) || (item[i].mLane != item[0].mLane)))
				return .None;
		}
		return .Splat;
	}

	struct TreeItem
	{
		public List<InstLane> mLanes;
		public Use* mFrom;
	}

	/// Starting from a shuffle, look up through operands tracking the shuffled index of each lane. If we can simplify away the shuffles to
	/// identities then do so.
	bool FoldShuffleToIdentity(Instruction inst)
	{
		let type = inst.mType;
		if (!inst.HasUses)
			return false;
		let start = scope List<InstLane>();
		for (int i < Count(type))
			start.Add(LookThroughShuffles(inst, (.)i));

		let work = scope List<TreeItem>();
		let owned = scope List<List<InstLane>>();
		defer { ClearAndDeleteItems!(owned); }
		work.Add(TreeItem() { mLanes = start, mFrom = inst.mUseList });
		let leaves = scope Leaves();
		int visited = 0;
		while (!work.IsEmpty)
		{
			if (++visited > mMaxInstrsToScan)
				return false;
			let current = work.PopBack();
			let item = current.mLanes;
			let front = item[0].mValue;
			// If we found an undef first lane then bail out to keep things simple.
			if (front == null)
				return false;
			let leaf = Leaf(front, current.mFrom);
			switch (GetLeafKind(item, type))
			{
			case .Identity:
				leaves.mIdentity.Add(leaf);
				continue;
			case .Splat:
				leaves.mSplat.Add(leaf);
				continue;
			case .None:
			}

			// We need each element to be the same type of value, and check that each element has a single use.
			if (AreLanesEquivalent(item))
			{
				let source = (Instruction)front;
				let opcode = source.mOpcode;
				// The number of operands to look at, or negative if the operation is not supported.
				int operands = -1;
				let call = source as CallBase;
				if (opcode.IsBinaryOp || (source is CmpInst))
				{
					// Check the operator is one that we support.
					// We exclude div/rem in case they hit UB from poison lanes.
					if (IsIntDivRem(opcode))
						return false;
					operands = 2;
				}
				else
				{
					switch (opcode)
					{
					case .FNeg, .Trunc, .ZExt, .SExt, .FPToSI, .FPToUI, .SIToFP, .UIToFP: operands = 1;
					case .BitCast:
						// TODO: Handle vector widening/narrowing bitcasts.
						let from = source.GetOperand(0).mType;
						if (IsFixed(source.mType) && IsFixed(from) && (Count(from) == Count(source.mType)))
							operands = 1;
					case .Select: operands = 3;
					default:
						if ((call != null) && VectorUtils.IsTriviallyVectorizable(call.IntrinsicID) && (call.mBundles == null))
							operands = call.mNumArgs;
					}
				}
				if (operands >= 0)
				{
					for (int i < operands)
					{
						if ((call != null) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(call.IntrinsicID, i))
						{
							for (let lane in item)
							{
								if ((lane.mValue != null) && (((Instruction)lane.mValue).GetOperand(i) != source.GetOperand(i)))
									return false;
							}
							continue;
						}
						let lanes = new List<InstLane>();
						owned.Add(lanes);
						GenerateLanesFromOperand(item, i, lanes);
						work.Add(TreeItem() { mLanes = lanes, mFrom = source.GetOperandUse(i) });
					}
					continue;
				}
			}
			if (!IsFreeConcat(item))
				return false;
			leaves.mConcat.Add(leaf);
		}
		if (visited <= 1)
			return false;

		// If we got this far, we know the shuffles are superfluous and can be removed. Scan through again and generate the new tree of
		// instructions.
		mBuilder.SetInsertPoint(inst);
		Replace(inst, GenerateNewInstTree(start, inst.mUseList, type, leaves));
		return true;
	}
}
