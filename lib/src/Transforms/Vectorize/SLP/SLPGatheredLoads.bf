// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::tryToVectorizeGatheredLoads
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

/// Loads with their distances from the first one.
typealias LoadCluster = List<(MemoryInst load, int distance)>;

extension BoUpSLP
{
	/// Finds the loads that the cluster shares with or can add to an already gathered one. Returns -1 if there is none.
	int FindMatchingLoads(LoadCluster loads, List<LoadCluster> gathered, SetVector<int> toAdd, SetVector<int> repeated, ref int offset, ref int start)
	{
		let load = loads[0].load;
		for (int i = start; i < gathered.Count; i++)
		{
			let data = gathered[i];
			toAdd.Clear();
			if ((load.mParent != data[0].load.mParent) || (load.mType != data[0].load.mType))
				continue;
			let distance = PointersDiff(load.mType, load.Pointer, data[0].load.Pointer, true);
			if (!distance.HasValue)
				continue;
			let distances = scope HashSet<int>();
			let dataLoads = scope HashSet<MemoryInst>();
			for (let item in data)
			{
				distances.Add(item.distance);
				dataLoads.Add(item.load);
			}
			// Found matching gathered loads - check if all loads are unique or can be effectively vectorized.
			int numUniques = 0;
			for (let item in loads)
			{
				let isUsed = dataLoads.Contains(item.load);
				if (isUsed)
					repeated.Add(@item.Index);
				else if (!distances.Contains(distance.Value + item.distance))
				{
					numUniques++;
					toAdd.Add(@item.Index);
				}
			}
			let numOthers = loads.Count - numUniques;
			if ((numUniques > 0) && ((numOthers == 0) || ((numOthers >= 2) && (numOthers >= loads.Count / 2) &&
				(IsPowerOf2(data.Count + numUniques) || (BitCeil(data.Count) < BitCeil(data.Count + numUniques))))))
			{
				offset = distance.Value;
				start = i + 1;
				return i;
			}
		}
		toAdd.Clear();
		return -1;
	}

	/// Tries to find subvector of loads and builds new vector of only loads if can be profitable.
	void GatherPossiblyVectorizableLoads(Span<Value> values, List<LoadCluster> gathered, bool addNew = true)
	{
		if (values.IsEmpty || !IsValidElementType(GetValueType(values[0])))
			return;
		let clusters = scope List<LoadCluster>();
		defer { ClearAndDeleteItems!(clusters); }
		for (let value in values)
		{
			if (!IsOpcode(value, .Load))
				continue;
			let load = (MemoryInst)value;
			if (IsDeleted(load) || IsVectorized(load) || !load.IsSimple)
				continue;
			bool isFound = false;
			ClusterLoop: for (let cluster in clusters)
			{
				let distance = PointerDistance.GetPointersDiff(load.mType, load.Pointer, cluster[0].load.mType, cluster[0].load.Pointer, mLayout, mEvolution, true);
				if (!distance.HasValue)
					continue;
				bool isKnown = false;
				for (let item in cluster)
				{
					if (item.distance != distance.Value)
						continue;
					if (item.load != load)
						continue ClusterLoop;
					isKnown = true;
				}
				if (!isKnown)
					cluster.Add((load, distance.Value));
				isFound = true;
				break;
			}
			if (!isFound)
			{
				let cluster = new LoadCluster();
				cluster.Add((load, 0));
				clusters.Add(cluster);
			}
		}
		for (let data in clusters)
		{
			int start = 0, offset = 0;
			let toAdd = scope SetVector<int>(), localToAdd = scope SetVector<int>(), repeated = scope SetVector<int>();
			int found;
			while ((found = FindMatchingLoads(data, gathered, localToAdd, repeated, ref offset, ref start)) >= 0)
			{
				for (let index in localToAdd)
				{
					gathered[found].Add((data[index].load, data[index].distance + offset));
					toAdd.Add(index);
				}
			}
			let rest = scope LoadCluster();
			for (int i < data.Count)
			{
				if (!toAdd.Contains(i) && !repeated.Contains(i))
					rest.Add(data[i]);
			}
			if (rest.IsEmpty)
				continue;
			if (!addNew)
			{
				let load = data[0].load;
				for (let other in gathered)
				{
					if ((other[0].load.mParent == load.mParent) && (other[0].load.mType == load.mType))
						other.AddRange(rest);
				}
			}
			let copy = new LoadCluster();
			copy.AddRange(data);
			gathered.Add(copy);
			let copyOfRest = new LoadCluster();
			copyOfRest.AddRange(rest);
			gathered.Add(copyOfRest);
		}
	}

	bool IsMaskedGatherSupported(List<Value> loads)
	{
		let alignment = ComputeCommonAlignment(loads);
		let type = GetWidenedType(loads[0].mType, loads.Count);
		return mTarget.IsLegalMaskedGather(type, alignment) && !mTarget.ForceScalarizeMaskedGather(type, alignment);
	}

	/// It is profitable to vectorize 2 loads if they have a single use, or if they are not broadcast where the target has such loads.
	bool CanVectorizeTwoLoads(Span<Value> slice)
	{
		let isLegalBroadcastLoad = mTarget.IsLegalBroadcastLoad(slice[0].mType, 2);
		for (let load in slice)
		{
			if (load.HasOneUse || !isLegalBroadcastLoad)
				continue;
			if (load.HasNUsesOrMore(cUsesLimit))
				return false;
			for (let use in load.Uses)
			{
				let inst = use.mUser as Instruction;
				if ((inst != null) && IsDeleted(inst))
					continue;
				for (let entry in GetTreeEntries(use.mUser))
				{
					for (let operand in entry.mOperands)
					{
						bool isBroadcast = true;
						for (let value in operand)
							isBroadcast &= (value == load) || (value is PoisonValue);
						// Found legal broadcast - do not vectorize.
						if (isBroadcast)
							return false;
					}
				}
			}
		}
		return true;
	}

	bool IsPairOfGatherNode(Value first, Value last)
	{
		for (let entry in mValueToGatherNodes[first])
		{
			let scalars = entry.mScalars;
			if ((scalars.Count == 2) && (((scalars[0] == first) && (scalars[1] == last)) || ((scalars[0] == last) && (scalars[1] == first))))
				return true;
		}
		return false;
	}

	/// The slices of the loads that can be vectorized. The remaining ones are added to nonVectorized.
	void GetVectorizedRanges(List<Value> loads, HashSet<Value> vectorizedLoads, List<Value> nonVectorized, bool isFinal, int maxVF,
		List<(Span<Value> slice, LoadsState state)> results)
	{
		let all = (Span<Value>)loads;
		let type = loads[0].mType;
		int startIndex = 0;
		let candidates = scope List<int>();
		if (mOptions.mVectorizeNonPowerOf2 && IsPowerOf2(maxVF + 1))
			candidates.Add(maxVF);
		for (int count = GetFloorFullVectorNumberOfElements(type, maxVF); count > 1; count = GetFloorFullVectorNumberOfElements(type, count - 1))
		{
			candidates.Add(count);
			if (mOptions.mVectorizeNonPowerOf2 && (count > 2))
				candidates.Add(count - 1);
		}
		if (isFinal && candidates.IsEmpty)
			return;
		int bestVF = isFinal ? candidates.Back : 0;
		for (let count in candidates)
		{
			if (isFinal && (count > bestVF))
				continue;
			let maskedGathers = scope List<int>();
			for (int start = startIndex; start < loads.Count; start++)
			{
				let slice = all.Slice(start, Math.Min(count, loads.Count - start));
				let first = slice[0], last = slice[slice.Length - 1];
				if (vectorizedLoads.Contains(first) || vectorizedLoads.Contains(last) || AreKnownNonVectorizableLoads(slice))
					continue;
				// Check if it is profitable to try vectorizing gathered loads. It is profitable if we have more than 3 consecutive loads or if we have
				// less but all users are vectorized or deleted.
				bool isAllowed;
				if (count == 2)
					isAllowed = CanVectorizeTwoLoads(slice);
				else
					isAllowed = ((count >= 3) || IsPairOfGatherNode(first, last)) && HasFullVectorsOrPowerOf2(type, slice.Length);
				if (isAllowed)
				{
					// Try to build vector load.
					let state = CanVectorizeLoads(slice, first, scope .(), scope .(), &bestVF);
					if ((state != .Gather) || ((bestVF > 1) && (count == 2 * bestVF)))
					{
						if (state == .ScatterVectorize)
						{
							if (maskedGathers.IsEmpty || (start >= maskedGathers.Back + count))
								maskedGathers.Add(start);
							continue;
						}
						if (state != .Gather)
						{
							results.Add((slice, state));
							for (let load in slice)
								vectorizedLoads.Add(load);
							// If we vectorized initial block, no need to try to vectorize it again.
							if (start == startIndex)
								startIndex += count;
						}
						// Check if the whole array was vectorized already - exit.
						if (startIndex >= loads.Count)
							break;
						// Erase last masked gather candidate, if another candidate within the range is found to be better.
						if (!maskedGathers.IsEmpty && (start < maskedGathers.Back + count))
							maskedGathers.PopBack();
						start += count - 1;
						continue;
					}
				}
				if (!isAllowed || (bestVF == 0))
					RegisterNonVectorizableLoads(slice);
			}
			// Mark masked gathers candidates as vectorized, if any.
			for (let start in maskedGathers)
			{
				let slice = all.Slice(start, Math.Min(count, loads.Count - start));
				results.Add((slice, .ScatterVectorize));
				for (let load in slice)
					vectorizedLoads.Add(load);
				// If we vectorized initial block, no need to try to vectorize it again.
				if (start == startIndex)
					startIndex += count;
			}
		}
		for (let load in loads)
		{
			if (!vectorizedLoads.Contains(load))
				nonVectorized.Add(load);
		}
	}

	/// The postponed load entries with the sets of their scalars.
	class PostponedLoads
	{
		public List<int> mEntries = new .() ~ delete _;
		public List<HashSet<Value>> mSets = new .() ~ DeleteContainerAndItems!(_);
	}

	/// The slice has loads of a postponed node that is consecutive but not a part of the slice. Counts the scalars of those that are.
	bool CutsConsecutiveNode(Span<Value> slice, PostponedLoads postponed, ref int consecutiveNodesSize)
	{
		for (let index in postponed.mEntries)
		{
			int start = 0;
			while ((start < slice.Length) && !postponed.mSets[@index.Index].Contains(slice[start]))
				start++;
			if (start == slice.Length)
				continue;
			let scalars = mTree[index].mScalars;
			let state = CanVectorizeLoads(scalars, scalars[0], scope .(), scope .());
			if ((state == .ScatterVectorize) || (state == .CompressVectorize))
				continue;
			consecutiveNodesSize += scalars.Count;
			if ((slice.Length - start < scalars.Count) || !SameValues(slice.Slice(start, scalars.Count), scalars))
				return true;
		}
		return false;
	}

	/// Check if the subslice is to be-vectorized entry, which is not equal to entry.
	bool IsPartOfPostponedNode(Span<Value> slice, PostponedLoads postponed)
	{
		for (let index in postponed.mEntries)
		{
			if (SameValues(slice, mTree[index].mScalars))
				continue;
			bool isSubset = true;
			for (let value in slice)
				isSubset &= postponed.mSets[@index.Index].Contains(value);
			if (isSubset)
				return true;
		}
		return false;
	}

	void BuildGatheredLoads(Span<Value> slice, PostponedLoads postponed)
	{
		// Select maximum VF as a maximum of user gathered nodes and distance between scalar loads in these nodes.
		int maxVF = slice.Length;
		if (maxVF != 2)
		{
			int userMaxVF = 0;
			let entryToPosition = scope Dictionary<TreeEntry, int>();
			for (int i < slice.Length)
			{
				for (let entry in mValueToGatherNodes[slice[i]])
				{
					entryToPosition.TryAdd(entry, i);
					userMaxVF = Math.Max(Math.Max(userMaxVF, entry.mScalars.Count), i - entryToPosition[entry] + 1);
				}
			}
			// Upstream looks for interleaved loads here, which no target of this port has.
			let load = (MemoryInst)slice[0];
			if (mTarget.IsLegalInterleavedAccessType(GetWidenedType(load.mType, slice.Length), 2, load.mAlign, load.Pointer.mType.AddressSpace))
				Unsupported("interleaved loads");
			// Cannot represent the loads as consecutive vectorizable nodes - just exit.
			int consecutiveNodesSize = 0;
			if (CutsConsecutiveNode(slice, postponed, ref consecutiveNodesSize))
				return;
			// Try to build long masked gather loads.
			userMaxVF = BitCeil(userMaxVF);
			for (int i < slice.Length / userMaxVF)
			{
				if (CanVectorizeLoads(slice.Slice(i * userMaxVF, userMaxVF), slice[i * userMaxVF], scope .(), scope .()) == .ScatterVectorize)
				{
					userMaxVF = maxVF;
					break;
				}
			}
			if (slice.Length != consecutiveNodesSize)
				maxVF = Math.Min(maxVF, userMaxVF);
		}
		for (int vf = maxVF; vf >= 2; vf /= 2)
		{
			bool isVectorized = true;
			for (int start = 0; start < slice.Length; start += vf)
			{
				let part = slice.Slice(start, Math.Min(vf, slice.Length - start));
				if (IsVectorized(part[0]) || IsPartOfPostponedNode(part, postponed))
					continue;
				let size = mTree.Count;
				BuildTreeRec(part, 0, .());
				if (size == mTree.Count)
					isVectorized = false;
			}
			if (isVectorized)
				break;
		}
	}

	void ProcessGatheredLoads(List<LoadCluster> gathered, PostponedLoads postponed, bool isFinal, List<Value> nonVectorized)
	{
		for (let cluster in gathered)
		{
			if (cluster.Count <= 1)
			{
				nonVectorized.Add(cluster.Back.load);
				continue;
			}
			// Sort loads by distance.
			let sorted = scope LoadCluster();
			sorted.AddRange(cluster);
			StableSort.Sort(sorted, scope (a, b) => b.distance <=> a.distance);
			let originalLoads = scope List<Value>(), loads = scope List<Value>();
			for (let item in cluster)
				originalLoads.Add(item.load);
			int maxConsecutive = 0, currentConsecutive = 1, lastDistance = sorted[0].distance;
			let allowMaskedGather = IsMaskedGatherSupported(originalLoads);
			for (let item in sorted)
			{
				if (IsVectorized(item.load))
					continue;
				if (lastDistance - item.distance == currentConsecutive)
				{
					currentConsecutive++;
					maxConsecutive = Math.Max(maxConsecutive, currentConsecutive);
					loads.Add(item.load);
					continue;
				}
				if (!allowMaskedGather && (currentConsecutive == 1) && !loads.IsEmpty)
					loads.PopBack();
				currentConsecutive = 1;
				lastDistance = item.distance;
				loads.Add(item.load);
			}
			if (loads.Count <= 1)
				continue;
			if (allowMaskedGather)
				maxConsecutive = loads.Count;
			else if (maxConsecutive < 2)
				continue;
			let vectorizedLoads = scope HashSet<Value>();
			var remaining = scope List<Value>();
			var results = scope List<(Span<Value> slice, LoadsState state)>();
			GetVectorizedRanges(loads, vectorizedLoads, remaining, isFinal, maxConsecutive, results);
			bool areScatter = true;
			for (let result in results)
				areScatter &= result.state == .ScatterVectorize;
			if (areScatter && !results.IsEmpty && !remaining.IsEmpty && (originalLoads.Count == loads.Count) && (maxConsecutive == loads.Count))
			{
				vectorizedLoads.Clear();
				let unsortedRemaining = scope:: List<Value>();
				let unsortedResults = scope:: List<(Span<Value> slice, LoadsState state)>();
				GetVectorizedRanges(originalLoads, vectorizedLoads, unsortedRemaining, isFinal, originalLoads.Count, unsortedResults);
				if (remaining.Count >= unsortedRemaining.Count)
				{
					remaining = unsortedRemaining;
					results = unsortedResults;
				}
			}
			for (let (slice, _) in results)
			{
				bool isAnyVectorized = false;
				for (let value in slice)
					isAnyVectorized |= IsVectorized(value);
				if (!isAnyVectorized)
				{
					BuildGatheredLoads(slice, postponed);
					continue;
				}
				for (let value in slice)
				{
					if (!IsVectorized(value))
						remaining.Add(value);
				}
			}
			nonVectorized.AddRange(remaining);
		}
	}

	/// Checks if it is profitable to vectorize gathered loads, and adds nodes for those.
	void TryToVectorizeGatheredLoads(List<List<LoadCluster>> gatheredLoads)
	{
		mGatheredLoadsEntriesFirst = mTree.Count;
		let postponed = scope PostponedLoads();
		for (let index in mLoadEntriesToVectorize)
		{
			postponed.mEntries.Add(index);
			let set = new HashSet<Value>();
			for (let value in mTree[index].mScalars)
				set.Add(value);
			postponed.mSets.Add(set);
		}
		for (let gathered in gatheredLoads)
		{
			let nonVectorized = scope List<Value>();
			ProcessGatheredLoads(gathered, postponed, false, nonVectorized);
			int count = 0;
			for (let cluster in gathered)
				count += cluster.Count;
			if (gathered.IsEmpty || nonVectorized.IsEmpty || (count == nonVectorized.Count) || !IsMaskedGatherSupported(nonVectorized))
				continue;
			let finalLoads = scope List<LoadCluster>();
			// Reinsert non-vectorized loads to other list of loads with the same base pointers.
			for (let load in nonVectorized)
				GatherPossiblyVectorizableLoads(scope Value[](load), finalLoads, false);
			// Final attempt to vectorize non-vectorized loads.
			ProcessGatheredLoads(finalLoads, postponed, true, scope .());
			ClearAndDeleteItems!(finalLoads);
		}
		// Try to vectorize postponed load entries, previously marked as gathered.
		for (let index in postponed.mEntries)
		{
			let entry = mTree[index];
			let scalars = scope List<Value>();
			Assign(scalars, entry.mScalars);
			// Avoid reordering, if possible.
			if (!entry.mReorderIndices.IsEmpty)
			{
				// Build a mask out of the reorder indices and reorder scalars per this mask.
				let mask = scope List<int32>();
				InversePermutation(entry.mReorderIndices, mask);
				ReorderScalars(scalars, mask);
			}
			BuildTreeRec(scalars, 0, .());
		}
		// If no new entries created, consider it as no gathered loads entries must be handled.
		if (mGatheredLoadsEntriesFirst.Value == mTree.Count)
			mGatheredLoadsEntriesFirst = null;
	}
}
