// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: runs of stores to consecutive addresses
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

/// A group of stores that we'll try to bundle together using vector ops. They are ordered using the signed distance of their address operand to
/// the address of this group's base.
class RelatedStores
{
	/// The index of the base instruction, i.e. the one with a 0 pointer distance.
	int mBase;
	/// Indices of stores, ordered by the distance from the base. Each distance occurs once.
	public List<(int distance, int index)> mStores = new .() ~ delete _;

	public this(int index)
	{
		Reset(index);
	}

	void Reset(int newBase)
	{
		mBase = newBase;
		mStores.Clear();
		InsertOrLookup(newBase, 0);
	}

	/// Tries to insert the store with a pointer distance. Returns the store that already has it.
	public int? InsertOrLookup(int index, int distance)
	{
		int position = mStores.Count;
		while ((position > 0) && (mStores[position - 1].distance >= distance))
			position--;
		if ((position < mStores.Count) && (mStores[position].distance == distance))
			return mStores[position].index;
		mStores.Insert(position, (distance, index));
		return null;
	}

	/// The distance of the store's pointer to that of the base, if they are related.
	public int? GetPointerDiff(MemoryInst store, Span<Value> all, DataLayout layout, ScalarEvolution evolution)
	{
		let start = (MemoryInst)all[mBase];
		return PointerDistance.GetPointersDiff(start.GetOperand(0).mType, start.Pointer, store.GetOperand(0).mType, store.Pointer, layout, evolution, true);
	}

	/// Recompute the pointer distances to be based on another store. Stores whose index is less than the limit will be dropped.
	public void Rebase(int minSafeIdx, int newBase, int distFromCurBase)
	{
		let previous = scope List<(int distance, int index)>(mStores.GetEnumerator());
		Reset(newBase);
		// Re-insert stores that come after MinSafeIdx to try and vectorize them again. Their distance will be "rebased" to use the new base as
		// reference.
		for (let (distance, index) in previous)
		{
			if (index >= minSafeIdx)
				InsertOrLookup(index, distance - distFromCurBase);
		}
	}

	/// Remove all stores up to the last one that has been vectorized from this group.
	public void ClearVectorizedStores(HashSet<Value> vectorized, Span<Value> all)
	{
		int count = mStores.Count;
		while ((count > 0) && !vectorized.Contains(all[mStores[count - 1].index]))
			count--;
		mStores.RemoveRange(0, count);
	}
}

extension SLPVectorizer
{
	const int cMaxAttempts = 4, cStoresLimit = 64;

	/// Chains of stores that were tried: the first and last ones with their values, and the length.
	struct StoreChainKey : this(Value mFirst, Value mFirstValue, Value mLast, Value mLastValue, int mCount), IHashable
	{
		static int HashOf(Object object) => (int)Internal.UnsafeCastToPtr(object) / 16;
		public int GetHashCode() => (((HashOf(mFirst) * 31 + HashOf(mFirstValue)) * 31 + HashOf(mLast)) * 31 + HashOf(mLastValue)) * 31 + mCount;
		public static bool operator==(Self a, Self b) => (a.mFirst === b.mFirst) && (a.mFirstValue === b.mFirstValue) && (a.mLast === b.mLast) &&
			(a.mLastValue === b.mLastValue) && (a.mCount == b.mCount);
	}

	static Value StoredValue(Value store) => ((Instruction)store).GetOperand(0);

	static bool IsSafeToRemove(Instruction inst) => (!(inst is CallBase) || !inst.MayHaveSideEffects) && !inst.mOpcode.IsTerminator && !inst.IsEHPad;

	/// Null means that the chain cannot be scheduled. Size gets the size of the graph.
	bool? VectorizeStoreChain(List<Value> chain, int minVF, out int size)
	{
		size = 0;
		let elementSize = mR.GetVectorElementSize(chain[0]);
		let vf = chain.Count;
		if (!IsPowerOf2(elementSize) || !HasFullVectorsOrPowerOf2(StoredValue(chain[0]).mType, vf) || (vf < 2) || (vf < minVF))
		{
			// Check if vectorizing with a non-power-of-2 VF should be considered. At the moment, only consider cases where VF + 1 is a power-of-2,
			// i.e. almost all vector lanes are used.
			if (!mOptions.mVectorizeNonPowerOf2 || ((vf < minVF) && (vf + 1 != minVF)))
				return false;
		}
		let values = scope SetVector<Value>();
		for (let store in chain)
			values.Add(StoredValue(store));
		// Operands are not same/alt opcodes or non-power-of-2 uniques - exit.
		let state = mR.BuildInstructionsState(values.mItems, true);
		if ((values.Count > 1) && All(values.mItems, => IsInstruction))
		{
			let isAllowedSize = HasFullVectorsOrPowerOf2(values[0].mType, values.Count) || (mOptions.mVectorizeNonPowerOf2 && IsPowerOf2(values.Count + 1));
			if ((!isAllowedSize && state.IsValid && (state.Opcode != .Load) && (!IsSafeToRemove(state.mMainOp) || HasUsersOutside(values.mItems, chain))) ||
				((values.Count > chain.Count / 2) && !state.IsValid))
			{
				size = (!isAllowedSize && state.IsValid) ? 1 : 2;
				return false;
			}
		}
		if (mR.IsLoadCombineCandidate(chain))
			return true;
		mR.BuildTree(chain);
		// Check if tree tiny and store itself or its value is not vectorized.
		if (mR.IsTreeTinyAndNotFullyVectorizable())
		{
			if (mR.IsGathered(chain[0]) || mR.IsNotScheduled(StoredValue(chain[0])))
				return null;
			size = mR.CanonicalGraphSize;
			return false;
		}
		let cost = ComputeCost(false);
		size = mR.CanonicalGraphSize;
		// cut off masked gather small trees
		if (state.IsValid && (state.Opcode == .Load))
			size = 2;
		if (cost < -mOptions.CostThreshold)
		{
			mR.VectorizeTree();
			return true;
		}
		return false;
	}

	/// Reorders the tree that was built and narrows its types, then returns its cost.
	InstructionCost ComputeCost(bool ignoreReorder)
	{
		if (mR.IsProfitableToReorder())
		{
			mR.ReorderTopToBottom();
			mR.ReorderBottomToTop(ignoreReorder);
		}
		mR.TransformNodes();
		mR.ComputeMinimumValueSizes();
		let treeCost = mR.CalculateTreeCostAndTrimNonProfitable();
		mR.BuildExternalUses();
		return mR.GetTreeCost(treeCost);
	}

	static bool IsInstruction(Value value) => value is Instruction;

	static bool HasUsersOutside(Span<Value> values, List<Value> chain)
	{
		let stores = scope HashSet<Value>();
		for (let store in chain)
			stores.Add(store);
		for (let value in values)
		{
			if (IsOpcode(value, .ExtractElement))
				continue;
			if (value.NumUses > chain.Count)
				return true;
			for (let use in value.Uses)
			{
				if (!stores.Contains(use.mUser))
					return true;
			}
		}
		return false;
	}

	/// Checks if the quadratic mean deviation is less than 90% of the mean size.
	static bool CheckTreeSizes(Span<(int first, int second)> sizes, bool isFirst)
	{
		int count = 0;
		int sum = 0;
		for (let range in sizes)
		{
			let size = isFirst ? range.first : range.second;
			if (size == 1)
				continue;
			count++;
			sum += size;
		}
		if ((count == 0) || (sum / count == 0))
			return true;
		let mean = sum / count;
		int deviation = 0;
		for (let range in sizes)
		{
			let size = isFirst ? range.first : range.second;
			if (size != 1)
				deviation += (size - mean) * (size - mean);
		}
		return (deviation / count) * 96 / (mean * mean) == 0;
	}

	/// The first position from start that is (not) vectorized, or the number of positions.
	static int FindRange(List<(int first, int second)> sizes, int start, bool isFirst, bool isVectorized)
	{
		for (int i = start; i < sizes.Count; i++)
		{
			if (((isFirst ? sizes[i].first : sizes[i].second) == 0) == isVectorized)
				return i;
		}
		return sizes.Count;
	}

	static void MarkVectorized(List<(int first, int second)> sizes, int start, int end)
	{
		for (int i = start; i < end; i++)
			sizes[i] = (0, 0);
	}

	/// Tries to vectorize parts of stores to consecutive addresses.
	bool VectorizeConsecutiveStores(List<Value> operands, HashSet<StoreChainKey> visited, HashSet<Value> vectorizedStores)
	{
		if ((operands.Count <= 1) ||
			!visited.Add(.(operands[0], StoredValue(operands[0]), operands.Back, StoredValue(operands.Back), operands.Count)))
			return false;
		let elementSize = mR.GetVectorElementSize(operands[0]);
		let maxElements = BitFloor(mR.MaxVecRegSize / elementSize);
		int maxVF = Math.Min(mR.GetMaximumVF(elementSize, .Store), maxElements);
		let stored = StoredValue(operands[0]);
		let storeType = stored.mType;
		let valueType = IsOpcode(stored, .Trunc) ? ((Instruction)stored).GetOperand(0).mType : storeType;
		// When REVEC is enabled, StoreTy and ValueTy may be FixedVectorType. But GetStoreMinimumVF only support scalar type as arguments. As a
		// result, we need to use the element type of StoreTy and ValueTy to retrieve the VF and then transform it back. Remember: VF is defined as
		// the number we want to vectorize, not the number of elements in the final vector.
		let scalarType = storeType.ScalarType;
		int minVF = BitCeil(mTarget.GetStoreMinimumVF(mR.GetMinVF((int)mLayout.StoreSize(scalarType) * 8), scalarType, valueType.ScalarType));
		minVF = Math.Max(2, minVF / GetNumElements(storeType));
		if (maxVF < minVF)
			return false;
		int nonPowerOf2VF = 0;
		if (mOptions.mVectorizeNonPowerOf2)
		{
			// First try vectorizing with a non-power-of-2 VF. At the moment, only consider cases where VF + 1 is a power-of-2, i.e. almost all vector
			// lanes are used.
			let candidate = Math.Clamp(operands.Count, minVF, maxVF);
			if (IsPowerOf2(candidate + 1))
				nonPowerOf2VF = candidate;
		}
		// MaxRegVF represents the number of instructions (scalar, or vector in case of revec) that can be vectorized to naturally fit in a vector
		// register.
		let maxRegVF = maxVF;
		maxVF = Math.Min(maxVF, BitFloor(operands.Count));
		if (maxVF < minVF)
			return false;
		let candidateVFs = scope List<int>();
		for (int vf = Math.Max(maxVF, nonPowerOf2VF); vf >= minVF; vf = DivideCeil(vf, 2))
			candidateVFs.Add(vf);
		bool changed = false;
		int end = operands.Count;
		// The sizes of the trees that were tried with each store for factors within a register and above it. 0 if the store is vectorized.
		let rangeSizes = scope List<(int first, int second)>();
		for (int i < operands.Count)
			rangeSizes.Add((1, 1));
		let nonSchedulable = scope Dictionary<Value, (int max, int min)>();
		let slice = scope List<Value>();
		for (int attempt = 1;; attempt++)
		{
			bool repeatChanged = false;
			bool anyProfitableGraph = false;
			for (let vf in candidateVFs)
			{
				anyProfitableGraph = false;
				let isFirst = vf >= maxRegVF;
				int firstUnvecStore = FindRange(rangeSizes, 0, isFirst, false);
				// Form slices of size VF starting from FirstUnvecStore and try to vectorize them.
				while (firstUnvecStore < end)
				{
					int maxSliceEnd = Math.Min(end, FindRange(rangeSizes, firstUnvecStore, isFirst, true));
					for (int start = firstUnvecStore; start + vf <= maxSliceEnd;)
					{
						let sizes = ((Span<(int first, int second)>)rangeSizes).Slice(start, vf);
						if (!CheckTreeSizes(sizes, isFirst))
						{
							start++;
							continue;
						}
						Assign(slice, ((Span<Value>)operands).Slice(start, vf));
						if (nonSchedulable.TryGetValue(slice[0], let known) && (known.max > 0) && (known.min <= vf))
						{
							// VF is too ambitious. Try to vectorize another slice before trying a smaller VF.
							start += known.max;
							continue;
						}
						let result = VectorizeStoreChain(slice, minVF, let treeSize);
						if (!result.HasValue)
						{
							// Update the range of non schedulable VFs for slices starting here.
							let max = nonSchedulable.TryGetValue(operands[start], let old) ? old.max : vf;
							nonSchedulable[operands[start]] = (max, vf);
						}
						else if (result.Value)
						{
							// Mark the vectorized stores so that we don't vectorize them again.
							for (let store in slice)
								vectorizedStores.Add(store);
							anyProfitableGraph = repeatChanged = changed = true;
							// If we vectorized initial block, no need to try to vectorize it again.
							MarkVectorized(rangeSizes, start, start + vf);
							if (start < firstUnvecStore + minVF)
							{
								MarkVectorized(rangeSizes, firstUnvecStore, start);
								firstUnvecStore = start + vf;
							}
							// Unsigned: a slice end that is too small for the difference never counts as less.
							if ((uint32)start > (uint32)(maxSliceEnd - vf - minVF))
							{
								MarkVectorized(rangeSizes, start + vf, maxSliceEnd);
								if (maxSliceEnd == end)
									end = start;
								maxSliceEnd = start;
							}
							start += vf;
							continue;
						}
						if ((vf > 2) && result.HasValue)
						{
							bool isProfitable = true;
							for (let size in sizes)
								isProfitable &= treeSize >= (isFirst ? size.first : size.second);
							if (!isProfitable)
							{
								start += vf;
								continue;
							}
						}
						// Check for the very big VFs that we're not rebuilding same trees, just with larger number of elements.
						if ((vf > maxRegVF) && (treeSize > 1))
						{
							bool areSame = true;
							for (let size in sizes)
								areSame &= treeSize == size.first;
							if (areSame)
							{
								start += vf;
								while ((start != maxSliceEnd) && (rangeSizes[start].first == treeSize))
									start++;
								continue;
							}
						}
						if (treeSize > 1)
						{
							for (int i = start; i < start + vf; i++)
							{
								if (isFirst)
									rangeSizes[i].second = Math.Max(rangeSizes[i].second, treeSize);
								else
									rangeSizes[i].first = Math.Max(rangeSizes[i].first, treeSize);
							}
						}
						start++;
						anyProfitableGraph = true;
					}
					if (firstUnvecStore >= end)
						break;
					if ((maxSliceEnd - firstUnvecStore < vf) && (maxSliceEnd - firstUnvecStore >= minVF))
						anyProfitableGraph = true;
					firstUnvecStore = FindRange(rangeSizes, maxSliceEnd, isFirst, false);
				}
				if (!anyProfitableGraph && isFirst && IsPowerOf2(vf))
					break;
			}
			// All values vectorized - exit.
			bool isDone = true;
			for (let size in rangeSizes)
				isDone &= (size.first == 0) && (size.second == 0);
			if (isDone)
				break;
			// Check if tried all attempts or no need for the last attempts at all.
			if ((attempt >= cMaxAttempts) || ((attempt > 1) && (repeatChanged || !anyProfitableGraph)))
				break;
			let maxTotalNum = (int)Math.Min((uint32)operands.Count, (uint32)(end - FindRange(rangeSizes, 0, true, false) + 1));
			let vf = BitCeil(candidateVFs[0]) * 2;
			let limit = (maxTotalNum == 0) ? 0 : GetFloorFullVectorNumberOfElements(storeType, maxTotalNum);
			candidateVFs.Clear();
			if (BitFloor(limit) == vf)
				candidateVFs.Add(limit);
			if ((vf > maxTotalNum) || (vf >= cStoresLimit))
				break;
			for (var size in ref rangeSizes)
			{
				if (size.first != 0)
					size.first = Math.Max(size.second, size.first);
			}
			// Last attempt to vectorize max number of elements, if all previous attempts were unsuccessful because of the cost issues.
			candidateVFs.Add(vf);
		}
		return changed;
	}

	/// Splits related stores into runs of consecutive ones.
	bool VectorizeRelatedStores(RelatedStores related, Span<Value> stores, HashSet<StoreChainKey> visited, HashSet<Value> vectorizedStores)
	{
		bool changed = false;
		int previous = -1;
		let operands = scope List<Value>();
		for (int i < related.mStores.Count)
		{
			let (distance, index) = related.mStores[i];
			if (operands.IsEmpty || (distance - previous == 1))
			{
				operands.Add(stores[index]);
				previous = distance;
				if (i != related.mStores.Count - 1)
					continue;
			}
			changed |= VectorizeConsecutiveStores(operands, visited, vectorizedStores);
			operands.Clear();
			operands.Add(stores[index]);
			previous = distance;
		}
		return changed;
	}

	/// Vectorize the stores, which are in reverse order.
	bool VectorizeStores(List<Value> stores, HashSet<StoreChainKey> visited)
	{
		// We may run into multiple chains that merge into a single chain. We mark the stores that we vectorized so that we don't visit the same
		// store twice.
		let vectorizedStores = scope HashSet<Value>();
		bool changed = false;
		// Groups of stores to vectorize
		let groups = scope List<RelatedStores>();
		defer { ClearAndDeleteItems!(groups); }
		IRType previousType = null;
		for (int i < stores.Count)
		{
			let store = (MemoryInst)stores[i];
			if (mR.IsDeleted(store))
				continue;
			// Check that we do not try to vectorize stores of different types.
			let type = store.GetOperand(0).mType;
			if ((previousType != null) && (previousType != type))
			{
				for (let group in groups)
					changed |= VectorizeRelatedStores(group, stores, visited, vectorizedStores);
				ClearAndDeleteItems!(groups);
			}
			previousType = type;
			// Insert the store to the group of related ones. If the store with the same distance is found already - stop insertion, try to vectorize
			// already found stores. If some stores from this sequence were not vectorized - try to vectorize them with the new store later. But this
			// logic is applied only to the stores, that come before the previous store with the same distance. Most likely the others have memory
			// dependencies and no need to waste compile time to try to vectorize them.
			RelatedStores related = null;
			int? distance = null;
			for (let group in groups)
			{
				distance = group.GetPointerDiff(store, stores, mLayout, mR.mEvolution);
				if (distance.HasValue)
				{
					related = group;
					break;
				}
			}
			// We did not find a comparable store, start a new group.
			if (related == null)
			{
				groups.Add(new .(i));
				continue;
			}
			// If there is already a store in the group with the same PtrDiff, try to vectorize the existing instructions before adding the current
			// store. Otherwise, insert this store and keep collecting.
			let same = related.InsertOrLookup(i, distance.Value);
			if (same.HasValue)
			{
				changed |= VectorizeRelatedStores(related, stores, visited, vectorizedStores);
				related.ClearVectorizedStores(vectorizedStores, stores);
				related.Rebase(same.Value + 1, i, distance.Value);
			}
		}
		// Final vectorization attempt.
		for (let group in groups)
			changed |= VectorizeRelatedStores(group, stores, visited, vectorizedStores);
		return changed;
	}

	/// Value operands must be compatible (have the same opcode, same parent), otherwise it is definitely not profitable to try to vectorize them.
	bool IsStoreLess(Value store1, Value store2)
	{
		let value1 = StoredValue(store1), value2 = StoredValue(store2);
		if (value1.mType.mKind != value2.mType.mKind)
			return value1.mType.mKind < value2.mType.mKind;
		let size1 = value1.mType.ScalarType.PrimitiveSizeInBits, size2 = value2.mType.ScalarType.PrimitiveSizeInBits;
		if (size1 != size2)
			return size1 < size2;
		// UndefValues are compatible with all other values.
		let inst1 = value1 as Instruction, inst2 = value2 as Instruction;
		if ((inst1 != null) && (inst2 != null))
		{
			if (inst1.mParent != inst2.mParent)
				return DFSNumber(inst1) < DFSNumber(inst2);
			return inst1.mOpcode < inst2.mOpcode;
		}
		if ((inst1 != null) != (inst2 != null))
			return inst1 != null;
		return ValueIDOf(value1) < ValueIDOf(value2);
	}

	/// The position of its block in the dominator tree, or -1 for unreachable ones.
	int DFSNumber(Instruction inst)
	{
		let node = mR.mDominators.GetNode(inst.mParent);
		return (node != null) ? node.mDFSIn : -1;
	}

	bool AreCompatibleStores(Span<Value> values, Value store1, ref bool sameParent)
	{
		if (values.IsEmpty)
		{
			sameParent = true;
			return true;
		}
		let store2 = values[values.Length - 1];
		if (store1 == store2)
			return true;
		let value1 = StoredValue(store1), value2 = StoredValue(store2);
		if ((value1.mType != value2.mType) || (((MemoryInst)store1).Pointer.mType != ((MemoryInst)store2).Pointer.mType))
			return false;
		// Undefs are compatible with any other value.
		if ((value1 is UndefValue) || (value2 is UndefValue) || ((value1 is Constant) && (value2 is Constant)))
			return true;
		// Check if the operands of the stores can be vectorized. They can be vectorized, if they have compatible operands or have operands, which
		// can be vectorized as copyables.
		let inst1 = value1 as Instruction, inst2 = value2 as Instruction;
		if ((inst1 != null) || (inst2 != null))
		{
			// Accept only tail-following non-compatible values for now.
			// TODO: investigate if it is possible to vectorize incompatible values, if the copyables are first in the list.
			if (inst2 == null)
				return false;
			sameParent &= (inst1 != null) && (inst1.mParent == inst2.mParent);
			let stored = scope List<Value>();
			for (let store in values)
				stored.Add(StoredValue(store));
			stored.Add(value1);
			if (mR.BuildInstructionsState(stored, mOptions.mVectorizeCopyableElements, true, !sameParent).IsValid)
				return true;
			if (!sameParent)
				return false;
		}
		return ValueIDOf(value1) == ValueIDOf(value2);
	}

	/// Vectorize the store instructions collected in mStores.
	bool VectorizeStoreChains()
	{
		bool changed = false;
		// Attempt to sort and vectorize each of the store-groups.
		let attempted = scope HashSet<StoreChainKey>();
		bool[1] sameParent = .(true);
		for (let key in mStores.mKeys)
		{
			let stores = mStores.mLists[key];
			if ((stores.Count < 2) || !IsValidElementType(StoredValue(stores[0]).mType))
				continue;
			// Reverse stores to do bottom-to-top analysis. This is important if the values are stores to the same addresses several times, in this
			// case need to follow the stores order (reversed to meet the memory dependecies).
			let reversed = scope List<Value>();
			for (int i = stores.Count - 1; i >= 0; i--)
				reversed.Add(stores[i]);
			changed |= TryToVectorizeSequence(reversed, scope => IsStoreLess, scope [&] (values, store) => AreCompatibleStores(values, store, ref sameParent[0]),
				scope (candidates, maxVFOnly) => VectorizeStores(candidates, attempted), false);
		}
		return changed;
	}
}
