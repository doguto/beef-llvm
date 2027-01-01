// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: orders that existing vectors suggest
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
	/// Returns the number of elements of the vector type with the same layout, or 0 if there is none.
	public int CanMapToVector(IRType type)
	{
		int count = 1;
		var element = type;
		while (element.IsStruct || element.IsArray || element.IsFixedVector)
		{
			if (element.IsStruct)
			{
				let fields = element.mContained;
				if (fields.IsEmpty)
					return 0;
				for (let field in fields)
				{
					if (field != fields[0])
						return 0;
				}
				count *= fields.Count;
				element = fields[0];
			}
			else
			{
				count *= (int)element.NumElements;
				element = element.ElementType;
			}
		}
		if (!IsValidElementType(element) || (count == 0))
			return 0;
		let size = (int)mLayout.StoreSize(GetWidenedType(element, count)) * 8;
		if ((size < mMinVecRegSize) || (size > mMaxVecRegSize) || (size != (int)mLayout.StoreSize(type) * 8))
			return 0;
		return count;
	}

	/// Returns true if the extractelements can be replaced by their source vector, otherwise the order may be one in which they can.
	bool CanReuseExtract(Span<Value> values, List<int32> order, bool isResizeAllowed = false)
	{
		Instruction first = null;
		for (let value in values)
		{
			if (IsOpcode(value, .ExtractElement) || IsOpcode(value, .ExtractValue))
			{
				first = (Instruction)value;
				break;
			}
		}
		// Check if all of the extracts come from the same vector and from the correct offset.
		let vector = first.GetOperand(0);
		order.Clear();
		let size = values.Length;
		// We have to extract from a vector/aggregate with the same number of elements.
		int count;
		if (first.mOpcode == .ExtractValue)
		{
			count = CanMapToVector(vector.mType);
			// Check if load can be rewritten as load of vector.
			if ((count == 0) || !IsOpcode(vector, .Load) || !((MemoryInst)vector).IsSimple || (vector.NumUses != size))
				return false;
		}
		else
			count = GetNumElements(vector.mType);
		if (!isResizeAllowed && (count != size))
			return false;
		let indices = scope List<int32>();
		FillMask(indices, size);
		int min = count, max = 0;
		for (int i < size)
		{
			let inst = values[i] as Instruction;
			if (inst == null)
				continue;
			if (inst.GetOperand(0) != vector)
				return false;
			if ((inst.mOpcode == .ExtractElement) && (inst.GetOperand(1) is UndefValue))
				continue;
			let index = GetExtractIndex(inst);
			if (!index.HasValue)
				return false;
			if (index.Value >= count)
				continue;
			indices[i] = (.)index.Value;
			min = Math.Min(min, index.Value);
			max = Math.Max(max, index.Value);
		}
		// Upstream's numbers are unsigned: without any index the distance wraps around unless it is 1 - count + 0.
		if ((uint32)(max - min + 1) > (.)size)
			return false;
		if (max + 1 <= size)
			min = 0;
		// Check that all of the indices extract from the correct offset.
		bool shouldKeepOrder = true;
		FillMask(order, size, (.)size);
		for (int i < size)
		{
			if (indices[i] == cPoison)
				continue;
			let index = indices[i] - min;
			if (order[index] != size)
			{
				order.Clear();
				return false;
			}
			shouldKeepOrder &= index == i;
			order[index] = (.)i;
		}
		if (shouldKeepOrder)
			order.Clear();
		return shouldKeepOrder;
	}

	/// Checks if all users of the instruction are the part of the vectorization tree.
	public bool AreAllUsersVectorized(Instruction inst, HashSet<Value> vectorizedValues = null)
	{
		if (inst.HasOneUse && ((vectorizedValues == null) || vectorizedValues.Contains(inst)))
			return true;
		for (let use in inst.Uses)
		{
			let user = use.mUser;
			if (!IsVectorized(user) && !IsVectorLikeInstWithConstOps(user) && !(IsOpcode(user, .ExtractElement) && mMustGather.Contains(user)))
				return false;
		}
		return true;
	}

	static bool IsSplatMask(Span<int32> mask)
	{
		int32 single = cPoison;
		for (let index in mask)
		{
			if (single == cPoison)
				single = index;
			else if ((index != cPoison) && (index != single))
				return false;
		}
		return true;
	}

	static void FillRange(List<int32> list, int start, int count, int32 value)
	{
		for (int i < count)
			list[start + i] = value;
	}

	/// Tries to include the order of a shuffle mask, which is analyzed part by part. Parts that are shuffles of several vectors are marked.
	static void TransformMaskToOrder(List<int32> order, Span<int32> mask, Span<Value> gathered, int partSize, int numParts, BitVector shuffledSubMasks,
		delegate int(int part) getVF)
	{
		let numScalars = (int32)gathered.Length;
		for (int part < numParts)
		{
			if (shuffledSubMasks[part])
				continue;
			let vf = getVF(part);
			if (vf == 0)
				continue;
			let start = part * partSize;
			let limit = GetNumElems(order.Count, partSize, part);
			bool isShuffle = false;
			for (int k < limit)
				isShuffle |= order[start + k] != numScalars;
			// Try to include as much elements from the mask as possible.
			int firstMin = int32.MaxValue;
			if (!isShuffle)
			{
				for (int k < limit)
				{
					let index = mask[start + k];
					if (index == cPoison)
					{
						let value = gathered[start + k];
						if (IsConstant(value) && !(value is PoisonValue))
						{
							isShuffle = true;
							break;
						}
						continue;
					}
					if (index >= vf)
					{
						isShuffle = true;
						break;
					}
					firstMin = Math.Min(firstMin, index);
				}
			}
			firstMin = (firstMin / partSize) * partSize;
			if (!isShuffle)
			{
				for (int k < limit)
				{
					if (mask[start + k] == cPoison)
						continue;
					let index = mask[start + k] - firstMin;
					if (index >= partSize)
					{
						isShuffle = true;
						break;
					}
					if ((order[start + index] > start + k) && (order[start + index] != start + index))
						order[start + index] = (.)(start + k);
				}
			}
			// Shuffle of at least 2 vectors - ignore.
			if (isShuffle)
			{
				FillRange(order, start, limit, numScalars);
				shuffledSubMasks.Add(part);
			}
		}
	}

	/// Checks if the specified gather tree entry can be represented as a shuffled vector entry and/or permutation of extractelements, and finds
	/// the order that saves the shuffle.
	bool FindReusedOrderedScalars(TreeEntry entry, bool isTopToBottom, bool ignoreReorder, List<int32> order)
	{
		// Try to find subvector extract/insert patterns and reorder only such patterns.
		let gathered = scope List<Value>();
		Assign(gathered, entry.mScalars);
		let type = gathered[0].mType;
		let numScalars = gathered.Count;
		if (!IsValidElementType(type))
			return false;
		var numParts = GetNumberOfParts(GetWidenedType(type, numScalars), numScalars);
		let extractMask = scope List<int32>(), mask = scope List<int32>();
		let entries = scope List<List<TreeEntry>>();
		defer { ClearAndDeleteItems!(entries); }
		let extractShuffles = TryToGatherExtractElements(gathered, extractMask, numParts, .. scope .());
		let gatherShuffles = IsGatherShuffledEntry(entry, gathered, mask, entries, numParts, .. scope .(), true);
		// No shuffled operands - ignore.
		if (gatherShuffles.IsEmpty && extractShuffles.IsEmpty)
			return false;
		if ((gatherShuffles.Count == 1) && (gatherShuffles[0].Value == .PermuteSingleSrc) && entries[0][0].IsSame(entry.mScalars))
		{
			let found = entries[0][0];
			// If the full matched node in whole tree rotation - no need to consider the matching order, rotating the whole tree.
			if (isTopToBottom)
				return false;
			// No need to keep the order for the same user node.
			if (found.mUserTreeIndex.mUserTE == entry.mUserTreeIndex.mUserTE)
				return false;
			// No need to keep the order for the matched root node, if it can be freely reordered.
			if (!ignoreReorder && (found.mIdx == 0))
				return false;
			// If shuffling 2 elements only and the matching node has reverse reuses - no need to count order, both work fine.
			if (!found.mReuseShuffleIndices.IsEmpty && (entry.VectorFactor == 2) && (mask.Count == 2))
			{
				for (let index in found.mReuseShuffleIndices)
				{
					if (index % 2 != @index.Index % 2)
						return false;
				}
			}
			// Perfect match in the graph, will reuse the previously vectorized node. Cost is 0.
			Iota(order, numScalars);
			return true;
		}
		FillMask(order, numScalars, (.)numScalars);
		// Exclusive broadcast mask - ignore.
		if ((extractShuffles.IsEmpty && IsSplatMask(mask) && ((entries.Count != 1) || entries[0][0].mReorderIndices.IsEmpty)) ||
			(gatherShuffles.IsEmpty && IsSplatMask(extractMask)))
			return false;
		let shuffledSubMasks = scope BitVector(numParts);
		var partSize = GetPartNumElems(numScalars, numParts);
		if (!extractShuffles.IsEmpty)
		{
			TransformMaskToOrder(order, extractMask, gathered, partSize, numParts, shuffledSubMasks, scope (part) =>
				{
					if (!extractShuffles[part].HasValue)
						return 0;
					int vf = 0;
					for (int i < GetNumElems(entry.VectorFactor, partSize, part))
					{
						int k = part * partSize + i;
						if (extractMask[k] == cPoison)
							continue;
						if (!entry.mReuseShuffleIndices.IsEmpty)
							k = entry.mReuseShuffleIndices[k];
						if (k == cPoison)
							continue;
						if (!entry.mReorderIndices.IsEmpty)
							k = entry.mReorderIndices.IndexOf((.)k);
						if (IsOpcode(entry.mScalars[k], .ExtractElement))
							vf = Math.Max(vf, GetNumElements(((Instruction)entry.mScalars[k]).GetOperand(0).mType));
					}
					return vf;
				});
		}
		// Check special corner case - single shuffle of the same entry.
		if ((gatherShuffles.Count == 1) && (numParts != 1))
		{
			if (!shuffledSubMasks.IsEmpty)
				return false;
			partSize = numScalars;
			numParts = 1;
		}
		if (!entries.IsEmpty)
		{
			TransformMaskToOrder(order, mask, gathered, partSize, numParts, shuffledSubMasks, scope (part) =>
				gatherShuffles[part].HasValue ? Math.Max(entries[part][0].VectorFactor, entries[part].Back.VectorFactor) : 0);
		}
		int numUndefs = 0;
		for (let index in order)
		{
			if (index == numScalars)
				numUndefs++;
		}
		return !shuffledSubMasks.IsFull && ((numScalars <= 2) || (numUndefs < numScalars / 2));
	}

	/// Check if two insertelement instructions are from the same buildvector.
	static bool AreTwoInsertFromSameBuildVector(Instruction user, Instruction value, delegate Value(Instruction) getBaseOperand)
	{
		// Instructions must be from the same basic blocks, and of the same type. Multiple used inserts are separate nodes.
		if ((user.mParent != value.mParent) || (user.mType != value.mType) || (!user.HasOneUse && !value.HasOneUse))
			return false;
		var insert1 = user, insert2 = value;
		let first1 = GetElementIndex(insert1), first2 = GetElementIndex(insert2);
		if (!first1.HasValue || !first2.HasValue)
			return false;
		// Go through the vector operand of insertelement instructions trying to find either the first as the original vector for the second or the
		// second as the original vector for the first.
		let reused = scope BitVector(GetNumElements(user.mType));
		bool isReused = false;
		Instruction Step(Instruction insert, int fallback, Instruction start)
		{
			let index = GetElementIndex(insert) ?? fallback;
			isReused |= reused[index];
			reused.Add(index);
			if (((insert != start) && !insert.HasOneUse) || isReused)
				return null;
			let next = getBaseOperand(insert) as Instruction;
			return ((next != null) && (next.mOpcode == .InsertElement)) ? next : null;
		}
		repeat
		{
			if ((insert2 == user) && (insert1 == null))
				return user.HasOneUse;
			if ((insert1 == value) && (insert2 == null))
				return value.HasOneUse;
			if ((insert1 != null) && (insert1 != value))
				insert1 = Step(insert1, first2.Value, user);
			if ((insert2 != null) && (insert2 != user))
				insert2 = Step(insert2, first1.Value, value);
		}
		while (!isReused && ((insert1 != null) || (insert2 != null)));
		return false;
	}

	/// The order of a node whose scalars are reused.
	bool GetReusedReorderingData(TreeEntry entry, bool isTopToBottom, bool ignoreReorder, List<int32> order)
	{
		// FIXME: Support ReuseShuffleIndices for non-power-of-two vectors.
		if (IsSplat(entry.mScalars))
			return false;
		// Check if reuse shuffle indices can be improved by reordering. For this, check that reuse mask is "clustered", i.e. each scalar values is
		// used once in each submask of size <number_of_scalars>.
		// Example: 4 scalar values.
		// ReuseShuffleIndices mask: 0, 1, 2, 3, 3, 2, 0, 1 - clustered.
		//                           0, 1, 2, 3, 3, 3, 1, 0 - not clustered, because element 3 is used twice in the second submask.
		let size = entry.mScalars.Count, vf = entry.VectorFactor;
		if (entry.IsGather)
		{
			let current = scope List<int32>();
			if (FindReusedOrderedScalars(entry, isTopToBottom, ignoreReorder, current))
			{
				FixupOrderingIndices(current);
				let mask = scope List<int32>();
				InversePermutation(current, mask);
				AddMask(mask, entry.mReuseShuffleIndices);
				FillMask(order, vf, (.)vf);
				for (int start = 0; start + size <= vf; start += size)
				{
					for (int i < size)
					{
						if (mask[start + i] != cPoison)
							order[mask[start + i] + start] = (.)(i + start);
					}
				}
				return true;
			}
		}
		if ((size == 2) && (vf == 4) && (GetNumberOfParts(GetWidenedType(entry.mScalars[0].mType, 2 * vf)) == 1))
			return false;
		if (vf % size != 0)
			return false;
		let reorderMask = scope List<int32>();
		if (entry.mReorderIndices.IsEmpty)
			Iota(reorderMask, size);
		else
			InversePermutation(entry.mReorderIndices, reorderMask);
		if (!IsOneUseSingleSourceMask(entry.mReuseShuffleIndices, size))
		{
			AddMask(reorderMask, entry.mReuseShuffleIndices);
			FillMask(order, vf, (.)vf);
			let numParts = DivideCeil(vf, size);
			let used = scope BitVector(numParts);
			for (int start = 0; start < vf; start += size)
			{
				int value = cPoison;
				int undefCount = 0;
				for (int i < Math.Min(size, vf - start))
				{
					let index = reorderMask[start + i];
					if (index == cPoison)
						undefCount++;
					else if (value == cPoison)
						value = index;
					else if (index != value)
						return false;
				}
				if ((value >= numParts) || (value == cPoison) || used[value] || (undefCount > size / 2))
					return false;
				used.Add(value);
				for (int k < numParts)
				{
					let index = value + size * k;
					if ((index < vf) && (start + k < vf))
						order[index] = (.)(start + k);
				}
			}
			return true;
		}
		// Try build correct order for extractelement instructions.
		let reusedMask = scope List<int32>();
		Assign(reusedMask, entry.mReuseShuffleIndices);
		if (entry.HasOpcode(.ExtractElement))
		{
			bool areAllWithin = true;
			for (let value in entry.mScalars)
			{
				if (value is PoisonValue)
					continue;
				let index = GetExtractIndex((Instruction)value);
				areAllWithin &= index.HasValue && (index.Value < size);
			}
			if (areAllWithin)
			{
				for (int i < vf)
				{
					if (reusedMask[i] == cPoison)
						continue;
					let index = GetExtractIndex((Instruction)entry.mScalars[reorderMask[reusedMask[i]]]).Value;
					let position = reorderMask.IndexOf((.)index);
					reusedMask[i] = (.)((position < 0) ? size : position);
				}
			}
		}
		// Build the order of the VF size, need to reorder reuses shuffles, they are always of VF size.
		Iota(order, vf);
		for (int start = 0; start < vf; start += size)
		{
			let current = scope List<int32>(), subMask = scope List<int32>();
			Assign(current, entry.mReorderIndices);
			if (reusedMask[start] == cPoison)
				Iota(subMask, size);
			else
				Assign(subMask, ((Span<int32>)reusedMask).Slice(start, size));
			ReorderOrder(current, subMask);
			for (let position in current)
				order[start + @position.Index] = (.)(position + start);
		}
		if (!entry.IsGather)
			return true;
		for (int i < vf)
		{
			if (order[i] != i)
				return true;
		}
		return false; // No need to reorder.
	}

	bool IsBlockBefore(BasicBlock a, BasicBlock b)
	{
		if (!mDominators.IsReachable(a))
			return false;
		if (!mDominators.IsReachable(b))
			return true;
		return mDominators.GetNode(a).mDFSIn < mDominators.GetNode(b).mDFSIn;
	}

	static bool IsIndexLess(int? a, int? b) => b.HasValue && (!a.HasValue || (a.Value < b.Value));

	/// The order of phis: that of their uses in buildvectors or extracts.
	bool ComparePhis(Value a, Value b, Instruction headA, Instruction headB)
	{
		if ((a == b) || (!a.HasUses && !b.HasUses))
			return false;
		if (a is PoisonValue)
			return true;
		if (b is PoisonValue)
			return false;
		let usesA = a.NumUses, usesB = b.NumUses;
		if (usesA != usesB)
			return usesA < usesB;
		let userA = (Instruction)a.mUseList.mUser, userB = (Instruction)b.mUseList.mUser;
		if (userA.mParent != userB.mParent)
			return IsBlockBefore(userA.mParent, userB.mParent);
		let isInsertA = userA.mOpcode == .InsertElement, isInsertB = userB.mOpcode == .InsertElement;
		if (isInsertA != isInsertB)
			return isInsertA;
		if (isInsertA)
		{
			if ((headA != null) && (headB == null))
				return true;
			if (headA == null)
				return false;
			if (headA == headB)
				return IsIndexLess(GetElementIndex(userA), GetElementIndex(userB));
			if (headA.mParent != headB.mParent)
				return IsBlockBefore(headA.mParent, headB.mParent);
			return headA.ComesBefore(headB);
		}
		let isExtractA = userA.mOpcode == .ExtractElement, isExtractB = userB.mOpcode == .ExtractElement;
		if (isExtractA != isExtractB)
			return isExtractA;
		if (!isExtractA)
			return false;
		let sourceA = userA.GetOperand(0), sourceB = userB.GetOperand(0);
		let instA = sourceA as Instruction, instB = sourceB as Instruction;
		let argumentA = sourceA as Argument, argumentB = sourceB as Argument;
		if ((instB == null) && (argumentB == null))
			return (instA != null) || (argumentA != null);
		if (sourceA == sourceB)
			return IsIndexLess(GetElementIndex(userA), GetElementIndex(userB));
		if ((instA == null) && (instB != null))
			return false;
		if ((instA != null) && (instB != null))
			return (instA.mParent != instB.mParent) ? IsBlockBefore(instA.mParent, instB.mParent) : instA.ComesBefore(instB);
		if (argumentA == null)
			return false;
		// An instruction and an argument: upstream has no answer for the first one being an instruction, which ends above.
		return (argumentB != null) && (argumentA.mIndex < argumentB.mIndex);
	}

	static Instruction AsInsertElement(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.mOpcode == .InsertElement)) ? inst : null;
	}

	/// Checks if the order of the node matters: gets one if the node has or suggests one. An empty one is the natural order.
	bool GetReorderingData(TreeEntry entry, bool isTopToBottom, bool ignoreReorder, List<int32> order)
	{
		order.Clear();
		// No need to reorder if need to shuffle reuses, still need to shuffle the node.
		if (!entry.mReuseShuffleIndices.IsEmpty)
			return GetReusedReorderingData(entry, isTopToBottom, ignoreReorder, order);
		let scalars = entry.mScalars;
		if ((entry.mState == .SplitVectorize) || (((entry.mState == .Vectorize) || (entry.mState == .CompressVectorize)) &&
			((entry.Opcode == .Load) || (entry.Opcode == .ExtractElement) || (entry.Opcode == .ExtractValue) ||
			(isTopToBottom && ((entry.Opcode == .Store) || (entry.Opcode == .InsertElement))))))
		{
			Assign(order, entry.mReorderIndices);
			return true;
		}
		if (!isTopToBottom && ignoreReorder && (entry.mState == .Vectorize) && entry.IsAltShuffle)
		{
			let mask = scope List<int32>();
			entry.BuildAltOpShuffleMask(scope (inst) => IsAlternateInstruction(inst, entry.MainOp, entry.AltOp), mask);
			let vf = entry.VectorFactor;
			FillMask(order, vf, (.)vf);
			for (int i < vf)
			{
				if (mask[i] != cPoison)
					order[mask[i] % vf] = (.)i;
			}
			return true;
		}
		if (!entry.mReorderIndices.IsEmpty)
		{
			Assign(order, entry.mReorderIndices);
			return true;
		}
		if ((entry.mState == .Vectorize) && (entry.Opcode == .PHI))
		{
			let heads = scope List<Instruction>();
			for (let value in scalars)
			{
				Instruction head = null;
				if (!(value is Constant) && value.HasUses)
				{
					var insert = AsInsertElement(value.mUseList.mUser);
					let block = insert?.mParent;
					while ((insert != null) && insert.HasOneUse && (insert.mParent == block))
					{
						head = insert;
						insert = AsInsertElement(insert.GetOperand(0));
					}
				}
				heads.Add(head);
			}
			Iota(order, scalars.Count);
			StableSort.Sort(order, scope (a, b) => ComparePhis(scalars[a], scalars[b], heads[a], heads[b]) ? -1 :
				(ComparePhis(scalars[b], scalars[a], heads[b], heads[a]) ? 1 : 0));
			return !IsIdentityOrder(order); // No need to reorder.
		}
		if (!entry.IsGather || (entry.HasState && entry.IsAltShuffle && !mScalarsInSplitNodes.ContainsKey(entry.MainOp)) || !AllSameType(scalars))
			return false;
		// TODO: add analysis of other gather nodes with extractelement instructions and other values/instructions, not only undefs.
		bool areExtracts = entry.HasOpcode(.ExtractElement);
		if (!areExtracts)
		{
			areExtracts = AnyOfOpcode(scalars, .ExtractElement);
			for (let value in scalars)
				areExtracts &= (value is UndefValue) || IsOpcode(value, .ExtractElement);
		}
		for (let value in scalars)
			areExtracts &= !IsOpcode(value, .ExtractElement) || ((Instruction)value).GetOperand(0).mType.IsFixedVector;
		// Check that gather of extractelements can be represented as just a shuffle of a single vector.
		if (areExtracts && (CanReuseExtract(scalars, order, true) || !order.IsEmpty))
			return true;
		order.Clear();
		// If the gather node is <undef, v, .., poison> and insertelement poison, v, 0 [+ permute] is cheaper than insertelement poison, v, n - try
		// to reorder. If rotating the whole graph, exclude the permute cost, the whole graph might be transformed.
		let count = scalars.Count;
		let isSplat = IsSplat(scalars);
		if (isSplat && !AllConstant(scalars) && (CountOf(scalars, => IsUndef) == count - 1))
		{
			int index = 0;
			while ((index < count) && IsConstant(scalars[index]))
				index++;
			if (index == 0)
				return true;
			let type = GetWidenedType(scalars[0].mType, count);
			if (index < count)
			{
				let trial = scope List<int32>(), mask = scope List<int32>();
				FillMask(trial, count, (.)count);
				trial[index] = 0;
				FixupOrderingIndices(trial);
				InversePermutation(trial, mask);
				let permuteCost = isTopToBottom ? 0 : ShuffleCost(.PermuteSingleSrc, type, mask);
				let poison = PoisonValue.Get(type);
				let firstCost = mTarget.GetVectorInstrCost(.InsertElement, type, .RecipThroughput, 0, poison, scalars[index]);
				let indexCost = mTarget.GetVectorInstrCost(.InsertElement, type, .RecipThroughput, index, poison, scalars[index]);
				if (firstCost + permuteCost < indexCost)
				{
					FillMask(order, count, (.)count);
					order[index] = 0;
					return true;
				}
			}
		}
		if (isSplat)
			return false;
		if ((count >= 3) && FindPartiallyOrderedLoads(entry, order))
			return true;
		// Check if can include the order of vectorized loads. For masked gathers do extra analysis later, so include such nodes into a special
		// list.
		if (entry.HasOpcode(.Load))
		{
			let state = CanVectorizeLoads(scalars, scalars[0], order, scope .());
			if ((state == .Vectorize) || (state == .CompressVectorize))
				return true;
		}
		order.Clear();
		// FIXME: Remove the non-power-of-two check once FindReusedOrderedScalars has been auditted for correctness with non-power-of-two vectors.
		return (!mOptions.mVectorizeNonPowerOf2 || !HasNonWholeRegisterOrNonPowerOf2Vec(entry)) &&
			FindReusedOrderedScalars(entry, isTopToBottom, ignoreReorder, order);
	}

	/// The node vectorizes a number of elements that does not form whole vectors.
	bool HasNonWholeRegisterOrNonPowerOf2Vec(TreeEntry entry) => !HasFullVectorsOrPowerOf2(GetValueType(entry.mScalars[0]), entry.mScalars.Count);
}
