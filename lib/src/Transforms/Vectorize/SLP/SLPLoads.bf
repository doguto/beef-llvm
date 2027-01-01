// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: loads that can be vectorized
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
	bool ArePointersCompatible(Value a, Value b, bool compareOpcodes = true)
	{
		if (ValueTracking.GetUnderlyingObject(a, mOptions.mRecursionMaxDepth) != ValueTracking.GetUnderlyingObject(b, mOptions.mRecursionMaxDepth))
			return false;
		let gepA = a as GetElementPtrInst, gepB = b as GetElementPtrInst;
		if (((gepA != null) && (gepA.NumOperands != 2)) || ((gepB != null) && (gepB.NumOperands != 2)))
			return false;
		if (((gepA == null) || IsConstant(gepA.GetOperand(1))) && ((gepB == null) || IsConstant(gepB.GetOperand(1))))
			return true;
		return !compareOpcodes ||
			((gepA != null) && (gepB != null) && GetSameOpcode(scope Value[](gepA.GetOperand(1), gepB.GetOperand(1))).IsValid);
	}

	/// The smallest alignment of the accesses.
	static uint64 ComputeCommonAlignment(Span<Value> values)
	{
		uint64 alignment = uint64.MaxValue;
		for (let value in values)
			alignment = Math.Min(alignment, ((MemoryInst)value).mAlign);
		return alignment;
	}

	public static bool IsReverseOrder(Span<int32> order)
	{
		for (int i < order.Length)
		{
			if ((order[i] != order.Length) && (order[i] != order.Length - i - 1))
				return false;
		}
		return true;
	}

	/// The first and the last pointer with respect to the order.
	static (Value first, Value last) EndsOf(Span<Value> values, List<int32> order) =>
		order.IsEmpty ? (values[0], values[values.Length - 1]) : (values[order[0]], values[order.Back]);

	int? PointersDiff(IRType type, Value a, Value b, bool strictCheck = false) =>
		PointerDistance.GetPointersDiff(type, a, type, b, mLayout, mEvolution, strictCheck);

	/// Builds compress-like mask for shuffles for the given pointers, ordered with order. Returns whether the mask represents strided access.
	bool BuildCompressMask(Span<Value> pointers, List<int32> order, IRType type, List<int32> mask)
	{
		let count = pointers.Length;
		FillMask(mask, count);
		// The first element always set.
		mask[0] = 0;
		// Check if the mask represents strided access.
		int? stride = 0;
		let first = EndsOf(pointers, order).first;
		for (int i = 1; i < count; i++)
		{
			let position = PointersDiff(type, first, order.IsEmpty ? pointers[i] : pointers[order[i]]);
			// A negative distance has no value that fits either.
			if (!position.HasValue || (position.Value > uint32.MaxValue))
				return false;
			mask[i] = (.)position.Value;
			if (!stride.HasValue)
				continue;
			if (stride.Value == 0)
				stride = position.Value;
			else if (position.Value != stride.Value * i)
				stride = null;
		}
		return stride.HasValue;
	}

	/// Checks if the values can be transformed to a (masked)load + compress or (masked) interleaved load.
	bool IsMaskedLoadCompress(Span<Value> values, Span<Value> pointers, List<int32> order, delegate bool(Value) areAllUsersVectorized, CompressData result)
	{
		let type = values[0].mType;
		let count = values.Length;
		let vectorType = GetWidenedType(type, count);
		let kind = TargetCostKind.RecipThroughput;
		let mask = scope List<int32>();
		if (!order.IsEmpty)
			InversePermutation(order, mask);
		// Check external uses.
		for (int i < count)
		{
			if (areAllUsersVectorized(values[i]))
				continue;
			if (mTarget.GetVectorInstrCost(.ExtractElement, vectorType, kind, mask.IsEmpty ? i : mask[i]) <= InstructionCostOf((Instruction)values[i], kind))
				return false;
		}
		let (pointer0, pointerN) = EndsOf(pointers, order);
		let difference = PointersDiff(type, pointer0, pointerN);
		if (!difference.HasValue)
			return false;
		// Check for very large distances between elements. A negative distance is one, too.
		if ((uint64)difference.Value / (.)count >= (.)(mTarget.VectorRegisterBitWidth / 8))
			return false;
		result.mLoadType = GetWidenedType(type, difference.Value + 1);
		let (load, lastLoad) = EndsOf(values, order);
		let alignment = ((MemoryInst)load).mAlign;
		let addressSpace = pointer0.mType.AddressSpace;
		result.mIsMasked = !Loads.IsSafeToLoadUnconditionally(pointer0, result.mLoadType, alignment, mLayout, (Instruction)lastLoad, mAssumptions, mDominators);
		if (result.mIsMasked && !mTarget.IsLegalMaskedLoad(result.mLoadType, alignment))
			return false;
		// TODO: perform the analysis of each scalar load for better safe-load-unconditionally analysis.
		let isStrided = BuildCompressMask(pointers, order, type, result.mMask);
		let orderedPointers = scope List<Value>();
		Assign(orderedPointers, pointers);
		if (!order.IsEmpty)
			ReorderScalars(orderedPointers, mask);
		let (scalarGEPCost, vectorGEPCost) = GetGEPCosts(orderedPointers, orderedPointers[0], .GetElementPtr, kind, type, result.mLoadType);
		let gatherCost = ScalarizationOverhead(type, vectorType, APInt.AllOnes((.)count), true, false, kind) + ScalarsCost(values, kind) + scalarGEPCost;
		let loadCost = result.mIsMasked ?
			mTarget.GetMemIntrinsicInstrCost(.MaskedLoad, result.mLoadType, null, false, alignment, addressSpace, kind) :
			mTarget.GetMemoryOpCost(.Load, result.mLoadType, alignment, addressSpace, kind);
		if (isStrided && !result.mIsMasked && order.IsEmpty)
		{
			// Check for potential segmented(interleaved) loads.
			var alignedType = GetWidenedType(type, GetFullVectorNumberOfElements(type, difference.Value + 1));
			if (!Loads.IsSafeToLoadUnconditionally(pointer0, alignedType, alignment, mLayout, (Instruction)values[count - 1], mAssumptions, mDominators))
				alignedType = result.mLoadType;
			if (mTarget.IsLegalInterleavedAccessType(alignedType, result.mMask[1], alignment, addressSpace))
				Unsupported("the cost of interleaved loads");
		}
		let compressCost = ShuffleCost(.PermuteSingleSrc, result.mLoadType, result.mMask, kind);
		if (!order.IsEmpty)
		{
			let previous = scope List<int32>();
			Assign(previous, result.mMask);
			for (int i < count)
				result.mMask[i] = previous[mask[i]];
		}
		return vectorGEPCost + loadCost + compressCost < gatherCost;
	}

	/// Strided accesses are not ported: no target of this port has them.
	void CheckNoStridedAccess(IRType vectorType, uint64 alignment)
	{
		if (mTarget.IsLegalStridedLoadStore(vectorType, alignment))
			Unsupported("strided loads and stores");
	}

	/// The pointers are mostly not GEPs, or not of the same object.
	bool ArePointersScattered(Span<Value> pointers)
	{
		int count = 0;
		for (let pointer in pointers)
		{
			if (pointer is GetElementPtrInst)
				count++;
		}
		if (count < pointers.Length - 1)
			return true;
		for (let pointer in pointers)
		{
			if (ValueTracking.GetUnderlyingObject(pointer) != ValueTracking.GetUnderlyingObject(pointers[0]))
				return true;
		}
		return false;
	}

	/// The cost to build the vector of pointers: of a buildvector if scattered, of a splat otherwise.
	InstructionCost GatherPointersCost(bool areScattered, IRType type, int count, TargetCostKind kind)
	{
		let vectorType = GetWidenedType(type, count);
		if (areScattered)
			return ScalarizationOverhead(type, vectorType, APInt.AllOnes((.)count), true, false, kind);
		return ScalarizationOverhead(type, vectorType, APInt((.)count, 1), true, false, kind) + ShuffleCost(.Broadcast, vectorType, default, kind);
	}

	/// Correctly identify compare the cost of loads + shuffles rather than strided/masked gather loads. Returns true if vectorized + shuffles
	/// representation is better than just gather.
	bool CheckForShuffledLoads(Span<Value> values, MemoryInst load0, List<Value> pointers, uint64 commonAlignment, int* bestVF, bool profitableGatherPointers)
	{
		if (bestVF != null)
			*bestVF = 0;
		let type = load0.mType;
		let count = values.Length;
		let vectorType = GetWidenedType(type, count);
		// Compare masked gather cost and loads + insert subvector costs.
		let kind = TargetCostKind.RecipThroughput;
		var (scalarGEPCost, vectorGEPCost) = GetGEPCosts(pointers, pointers[0], .GetElementPtr, kind, type, vectorType);
		// Estimate the cost of masked gather GEP. If not a splat, roughly estimate as a buildvector, otherwise estimate as splat.
		let areScattered = ArePointersScattered(pointers);
		vectorGEPCost += GatherPointersCost(areScattered, pointers[0].mType.ScalarType, count, kind);
		// The cost of masked gather.
		let maskedGatherCost = mTarget.GetMemIntrinsicInstrCost(.MaskedGather, vectorType, load0.Pointer, false, commonAlignment,
			load0.Pointer.mType.AddressSpace, kind) + (profitableGatherPointers ? 0 : vectorGEPCost);
		let gatherCost = ScalarizationOverhead(type, vectorType, APInt.AllOnes((.)count), true, false, kind) + ScalarsCost(values, kind) + scalarGEPCost;
		let limit = InstructionCost(-mOptions.CostThreshold);
		// The list of loads is small - directly compare masked gather cost and gather cost.
		if (count < 4)
			return maskedGatherCost - gatherCost >= limit;
		// FIXME: The following code has not been updated for non-power-of-2 vectors (and not whole registers). The splitting logic here does not
		// cover the original vector if the vector factor is not a power of two.
		if (!HasFullVectorsOrPowerOf2(type, count))
			return false;
		let minVF = GetMinVF(2 * (int)mLayout.SizeInBits(type));
		// Iterate through possible vectorization factors and check if vectorized + shuffles is better than just gather.
		let demanded = scope BitVector(count);
		// Upstream keeps the demanded elements from one factor to the next.
		for (int vf = GetFloorFullVectorNumberOfElements(type, count - 1); vf >= minVF; vf = GetFloorFullVectorNumberOfElements(type, vf - 1))
		{
			let states = scope List<LoadsState>();
			for (int start = 0; start + vf <= count; start += vf)
			{
				let slice = values.Slice(start, vf);
				let order = scope List<int32>();
				var state = CanVectorizeLoads(slice, slice[0], order, scope .(), bestVF, false);
				// Check that the sorted loads are consecutive.
				if (state == .Gather)
				{
					if (bestVF != null)
					{
						demanded.AddAll();
						break;
					}
					for (int i < vf)
						demanded.Add(start + i);
					continue;
				}
				// If need the reorder - consider as high-cost masked gather for now.
				if ((state != .ScatterVectorize) && !order.IsEmpty && !IsReverseOrder(order))
					state = .ScatterVectorize;
				states.Add(state);
			}
			// All loads gathered - try smaller VF.
			if (demanded.IsFull)
				continue;
			// Can be vectorized later as a serie of loads/insertelements.
			InstructionCost vectorLoadCost = 0;
			if (!demanded.IsEmpty)
			{
				vectorLoadCost = ScalarizationOverhead(type, vectorType, demanded, true, false, kind) + scalarGEPCost;
				for (int i < count)
				{
					if (demanded[i])
						vectorLoadCost += InstructionCostOf((Instruction)values[i], kind);
				}
			}
			let subType = GetWidenedType(type, vf);
			for (let state in states)
			{
				let i = @state.Index;
				let load = (MemoryInst)values[i * vf];
				let addressSpace = load.Pointer.mType.AddressSpace;
				InstructionCost gepCost = 0;
				if ((state != .ScatterVectorize) || !profitableGatherPointers)
					gepCost = GetGEPCosts(((Span<Value>)pointers).Slice(i * vf, vf), load.Pointer, .GetElementPtr, kind, type, subType).vector;
				switch (state)
				{
				case .Vectorize:
					vectorLoadCost += mTarget.GetMemoryOpCost(.Load, subType, load.mAlign, addressSpace, kind) + gepCost;
				case .CompressVectorize:
					vectorLoadCost += mTarget.GetMemIntrinsicInstrCost(.MaskedLoad, subType, null, false, commonAlignment, addressSpace, kind) +
						ShuffleCost(.PermuteSingleSrc, subType, default, kind);
				case .ScatterVectorize:
					gepCost += GatherPointersCost(areScattered, type, vf, kind);
					vectorLoadCost += mTarget.GetMemIntrinsicInstrCost(.MaskedGather, subType, load.Pointer, false, commonAlignment, addressSpace, kind) + gepCost;
				default:
				}
				if (i > 0)
				{
					let mask = scope List<int32>();
					for (int j < count)
						mask.Add((.)((j / vf == i) ? count + j % vf : j));
					vectorLoadCost += ShuffleCost(.InsertSubvector, vectorType, mask, kind, i * vf, subType);
				}
			}
			// If masked gather cost is higher - better to vectorize, so consider it as a gather node. It will be better estimated later.
			if ((maskedGatherCost >= vectorLoadCost) && (vectorLoadCost - gatherCost < limit))
			{
				if (bestVF != null)
					*bestVF = vf;
				return true;
			}
		}
		return maskedGatherCost - gatherCost >= limit;
	}

	/// Checks if the given array of loads can be represented as a vectorized, scatter or just simple gather.
	public LoadsState CanVectorizeLoads(Span<Value> values, Value value0, List<int32> order, List<Value> pointers, int* bestVF = null,
		bool tryRecursiveCheck = true)
	{
		// Check that a vectorized load would load the same memory as a scalar load. For example, we don't want to vectorize loads that are smaller
		// than 8-bit. Even though we have a packed struct {<i2, i2, i2, i2>} LLVM treats loading/storing it as an i8 struct. If we vectorize
		// loads/stores from such a struct, we read/write packed bits disagreeing with the unvectorized version.
		if (bestVF != null)
			*bestVF = 0;
		if (AreKnownNonVectorizableLoads(values))
			return .Gather;
		let type = value0.mType;
		if (mLayout.SizeInBits(type) != mLayout.AllocSize(type) * 8)
			return .Gather;
		// Make sure all loads in the bundle are simple - we can't vectorize atomic or volatile loads.
		pointers.Clear();
		for (let value in values)
		{
			if (!IsOpcode(value, .Load) || !((MemoryInst)value).IsSimple)
				return .Gather;
			pointers.Add(((MemoryInst)value).Pointer);
		}
		order.Clear();
		let count = values.Length;
		// Check the order of pointer operands or that all pointers are the same.
		let isSorted = PointerDistance.SortPtrAccesses(pointers, type, mLayout, mEvolution, order);
		let vectorType = GetWidenedType(type, count);
		let commonAlignment = ComputeCommonAlignment(values);
		CheckNoStridedAccess(vectorType, commonAlignment);
		if (isSorted)
		{
			let (pointer0, pointerN) = EndsOf(pointers, order);
			// SortPtrAccesses validates the distance for all pointers relative to the first of the list, so compute the span using it as intermediate.
			let difference = PointersDiff(type, pointers[0], pointerN).Value - PointersDiff(type, pointers[0], pointer0).Value;
			// Check that the sorted loads are consecutive.
			if (difference == count - 1)
				return .Vectorize;
			if (IsMaskedLoadCompress(values, pointers, order, scope (value) => AreAllUsersVectorized((Instruction)value, mUserIgnoreList), scope .()))
				return .CompressVectorize;
		}
		if (!mTarget.IsLegalMaskedGather(vectorType, commonAlignment) || mTarget.ForceScalarizeMaskedGather(vectorType, commonAlignment))
			return .Gather;
		if (!isSorted)
		{
			for (let pointer in pointers)
			{
				if (!ArePointersCompatible(pointer, pointers[0]))
					return .Gather;
			}
		}
		// TODO: need to improve analysis of the pointers, if not all of them are GEPs or have > 2 operands, we end up with a gather node, which
		// just increases the cost.
		let loop = mLoops.GetLoop(((Instruction)value0).mParent);
		int numInvariant = 0;
		if (loop != null)
		{
			for (let pointer in pointers)
			{
				if (loop.IsInvariant(pointer))
					numInvariant++;
			}
		}
		let profitableGatherPointers = (loop != null) && (count > 2) && (numInvariant <= count / 2);
		if (!profitableGatherPointers)
		{
			for (let pointer in pointers)
			{
				if (let gep = pointer as GetElementPtrInst)
				{
					if ((gep.NumOperands != 2) || !((gep.GetOperand(1) is Constant) || (gep.GetOperand(1) is Instruction)))
						return .Gather;
				}
				else if (!DoesNotNeedToBeScheduled(pointer))
					return .Gather;
			}
		}
		// Check if potential masked gather can be represented as series of loads + insertsubvectors. If masked gather cost is higher - better to
		// vectorize, so consider it as a gather node. It will be better estimated later.
		if (!tryRecursiveCheck ||
			!CheckForShuffledLoads(values, (MemoryInst)value0, pointers, commonAlignment, bestVF, profitableGatherPointers))
			return .ScatterVectorize;
		return .Gather;
	}

	class PointerCluster
	{
		public List<(Value pointer, int offset, int32 index)> mItems = new .() ~ delete _;
	}

	/// The first pointer is derived from the second one.
	bool ComparePointers(Value pointer1, Value pointer2)
	{
		let first = scope HashSet<Value>(), second = scope HashSet<Value>();
		var p1 = pointer1, p2 = pointer2;
		int depth = 0;
		while (!first.Contains(p2) && !second.Contains(p1))
		{
			if ((p1 == p2) || (depth > mOptions.mRecursionMaxDepth))
				return false;
			first.Add(p1);
			second.Add(p2);
			p1 = ValueTracking.GetUnderlyingObject(p1, 1);
			p2 = ValueTracking.GetUnderlyingObject(p2, 1);
			depth++;
		}
		return first.Contains(p2) && !second.Contains(p1);
	}

	bool ClusterSortPtrAccesses(Span<Value> pointers, Span<BasicBlock> blocks, IRType type, List<int32> sortedIndices)
	{
		// Map from bases to clusters, into which we insert each pointer, sort and return the sorted indices with values next to one another.
		let baseIndices = scope Dictionary<SLPKey, int>();
		let bases = scope List<List<PointerCluster>>();
		defer { for (let list in bases) DeleteContainerAndItems!(list); }
		sortedIndices.Clear();
		for (int i < pointers.Length)
		{
			let pointer = pointers[i];
			let key = SLPKey(blocks[i], 0, ValueTracking.GetUnderlyingObject(pointer, mOptions.mRecursionMaxDepth));
			if (!baseIndices.TryGetValue(key, var index))
			{
				baseIndices[key] = index = bases.Count;
				bases.Add(new .());
			}
			bool isFound = false;
			for (let cluster in bases[index])
			{
				let difference = PointersDiff(type, cluster.mItems[0].pointer, pointer, true);
				if (!difference.HasValue)
					continue;
				cluster.mItems.Add((pointer, difference.Value, (.)i));
				isFound = true;
				break;
			}
			if (isFound)
				continue;
			// If we haven't found enough to usefully cluster, return early.
			if ((i > 0) && (bases.Count > pointers.Length / 2 - 1))
				return false;
			// Not found already - add a new Base
			let cluster = new PointerCluster();
			cluster.mItems.Add((pointer, 0, (.)i));
			bases[index].Add(cluster);
		}
		if ((baseIndices.Count == pointers.Length) || ((bases.Count == 1) && ((bases[0].Count == 1) || (bases[0].Count == pointers.Length))))
			return false;
		// For each of the bases sort the pointers by Offset and check if any of the base become consecutively allocated.
		for (let list in bases)
		{
			for (let cluster in list)
			{
				let items = cluster.mItems;
				if (items.Count <= 1)
					continue;
				StableSort.Sort(items, scope (a, b) => a.offset <=> b.offset);
				// Fill the indices only if it looks worth-while to sort the pointers.
				for (int i < items.Count)
				{
					if (items[i].offset != i + items[0].offset)
						return false;
				}
			}
			StableSort.Sort(list, scope (a, b) => ComparePointers(a.mItems[0].pointer, b.mItems[0].pointer) ? -1 :
				(ComparePointers(b.mItems[0].pointer, a.mItems[0].pointer) ? 1 : 0));
		}
		for (let list in bases)
		{
			for (let cluster in list)
			{
				for (let item in cluster.mItems)
					sortedIndices.Add(item.index);
			}
		}
		return true;
	}

	bool FindPartiallyOrderedLoads(TreeEntry entry, List<int32> order)
	{
		let pointers = scope List<Value>();
		let blocks = scope List<BasicBlock>();
		for (let value in entry.mScalars)
		{
			if (!IsOpcode(value, .Load) || !((MemoryInst)value).IsSimple)
				return false;
			pointers.Add(((MemoryInst)value).Pointer);
			blocks.Add(((Instruction)value).mParent);
		}
		return !mLoadEntriesToVectorize.Contains(entry.mIdx) && ClusterSortPtrAccesses(pointers, blocks, entry.mScalars[0].mType, order);
	}
}
