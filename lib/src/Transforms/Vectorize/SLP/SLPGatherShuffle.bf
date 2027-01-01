// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::tryToGatherExtractElements, isGatherShuffledEntry and getGatherCost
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
	static bool HasConstantIndex(Instruction extract)
	{
		let index = extract.GetOperand(1);
		return (index is ConstantInt) || (index is UndefValue);
	}

	/// Tries to find extractelement instructions with constant indices from fixed vector type and gather such instructions into a bunch, which
	/// highly likely might be detected as a shuffle of 1 or 2 input vectors. If this attempt was successful, the matched scalars are replaced by
	/// poison values in the list for future analysis.
	ShuffleKind? TryToGatherSingleRegisterExtractElements(Span<Value> values, List<int32> mask)
	{
		// Scan list of gathered scalars for extractelements that can be represented as shuffles.
		let vectors = scope List<Value>();
		let positions = scope List<List<int>>();
		defer { ClearAndDeleteItems!(positions); }
		let undefExtracts = scope List<int>();
		for (int i < values.Length)
		{
			if (!IsOpcode(values[i], .ExtractElement))
			{
				if (values[i] is UndefValue)
					undefExtracts.Add(i);
				continue;
			}
			let extract = (Instruction)values[i];
			let vector = extract.GetOperand(0);
			if (!vector.mType.IsFixedVector || !HasConstantIndex(extract))
				continue;
			let index = GetExtractIndex(extract);
			let count = (int)vector.mType.NumElements;
			// Undefined index.
			if (!index.HasValue || (index.Value >= count))
			{
				undefExtracts.Add(i);
				continue;
			}
			let extractMask = scope BitVector(count);
			extractMask.AddAll();
			extractMask.Remove(index.Value);
			if (IsUndefVector(vector, extractMask))
			{
				undefExtracts.Add(i);
				continue;
			}
			var known = vectors.IndexOf(vector);
			if (known < 0)
			{
				known = vectors.Count;
				vectors.Add(vector);
				positions.Add(new .());
			}
			positions[known].Add(i);
		}
		// Sort the vector operands by the maximum number of uses in extractelements. Find the best pair of the vectors or a single vector.
		int first = -1, second = -1;
		for (int i < vectors.Count)
		{
			if ((first < 0) || (positions[i].Count > positions[first].Count))
			{
				second = first;
				first = i;
			}
			else if ((second < 0) || (positions[i].Count > positions[second].Count))
				second = i;
		}
		let singleMax = (first < 0) ? 0 : positions[first].Count + undefExtracts.Count;
		let pairMax = (second < 0) ? 0 : singleMax + positions[second].Count;
		if ((singleMax == 0) && undefExtracts.IsEmpty)
			return null;
		// Check if better to perform a shuffle of 2 vectors or just of a single vector.
		let saved = scope List<Value>();
		Assign(saved, values);
		let extracts = scope List<Value>();
		for (int i < values.Length)
			extracts.Add(PoisonValue.Get(values[0].mType));
		void Take(List<int> indices)
		{
			for (let index in indices)
				Swap!(extracts[index], values[index]);
		}
		if (first >= 0)
			Take(positions[first]);
		if ((second >= 0) && (pairMax > singleMax))
			Take(positions[second]);
		// Add extracts from undefs too.
		Take(undefExtracts);
		// Check that gather of extractelements can be represented as just a shuffle of a single/two vectors the scalars are extracted from.
		let result = IsFixedVectorShuffle(extracts, mask, mAssumptions);
		if (!result.HasValue || IsAllPoison(mask))
		{
			// TODO: try to check other subsets if possible. Restore the original values if attempt was not successful.
			for (int i < values.Length)
				values[i] = saved[i];
			return null;
		}
		// Restore unused scalars from mask, if some of the extractelements were not selected for shuffle.
		for (int i < values.Length)
		{
			if ((mask[i] == cPoison) && !(extracts[i] is PoisonValue) && (extracts[i] is UndefValue))
				Swap!(values[i], extracts[i]);
		}
		return result;
	}

	/// The same for each of the registers. The result is empty if nothing was found.
	void TryToGatherExtractElements(List<Value> values, List<int32> mask, int numParts, List<ShuffleKind?> result)
	{
		result.Clear();
		FillMask(mask, values.Count);
		let sliceSize = GetPartNumElems(values.Count, numParts);
		bool isAny = false;
		for (int part < numParts)
		{
			let slice = ((Span<Value>)values).Slice(part * sliceSize, GetNumElems(values.Count, sliceSize, part));
			let subMask = scope List<int32>();
			let kind = TryToGatherSingleRegisterExtractElements(slice, subMask);
			result.Add(kind);
			isAny |= kind.HasValue;
			for (int i < subMask.Count)
				mask[part * sliceSize + i] = subMask[i];
		}
		if (!isAny)
			result.Clear();
	}

	/// Checks if the gathered values (one register of these) can be represented as a shuffle of entries.
	class GatherShuffleFinder
	{
		BoUpSLP mR;
		TreeEntry mTE;
		Span<Value> mValues;
		EdgeInfo mUser;
		Instruction mInsertPoint;
		BasicBlock mInsertBlock;
		/// The possible sources of each of the input vectors.
		List<HashSet<TreeEntry>> mUsedEntries = new .() ~ DeleteContainerAndItems!(_);
		/// The index of the input vector of the value.
		Dictionary<Value, int> mUsedValues = new .() ~ delete _;
		bool mIsSplatOrUndefs;

		public this(BoUpSLP r, TreeEntry entry, Span<Value> values)
		{
			mR = r;
			mTE = entry;
			mValues = values;
		}

		// Edges that are part of a gathered node have the largest index.
		static bool IsEarlierEdge(int a, int b) => (uint32)a < (uint32)b;

		EdgeInfo GetUserEntry(TreeEntry start)
		{
			var entry = start;
			while (entry.mUserTreeIndex.IsValid && (entry.mUserTreeIndex.mEdgeIdx == cPartEdge))
				entry = entry.mUserTreeIndex.mUserTE;
			return (entry == mR.mTree[0]) ? .(entry, 0) : entry.mUserTreeIndex;
		}

		static bool HasGatherUser(TreeEntry start)
		{
			for (var entry = start; (entry.mIdx != 0) && entry.mUserTreeIndex.IsValid; entry = entry.mUserTreeIndex.mUserTE)
			{
				if (entry.mUserTreeIndex.mEdgeIdx == cPartEdge)
					return true;
			}
			return false;
		}

		static PHINode PhiOf(TreeEntry entry) => ((entry.mState != .SplitVectorize) && entry.HasState) ? entry.MainOp as PHINode : null;

		/// The argument is an instruction where vector code for some other tree entry (one that shares one or more scalars with the entry) is going to
		/// be generated. This returns true if insertion point of vector code for the entry dominates that point (otherwise dependency is the other way
		/// around). The other node is not limited to be of a gather kind. Gather nodes are not scheduled and their vector code is inserted before their
		/// first user. If user is PHI, that is supposed to be at the end of a predecessor block. Otherwise it is the last instruction among scalars of
		/// the user node. So, instead of checking dependency between instructions themselves, we check dependency between their insertion points for
		/// vector code (since each scalar instruction ends up as a lane of a vector instruction).
		bool CheckOrdering(Instruction insertPoint)
		{
			let block = insertPoint.mParent;
			if (!mR.mDominators.IsReachable(block))
				return false;
			// Check the order of the gather nodes users.
			if (mInsertPoint.mParent != block)
				return !mR.mDominators.Dominates(mInsertBlock, block) && mR.mDominators.Dominates(block, mInsertBlock);
			return !mInsertPoint.ComesBefore(insertPoint);
		}

		/// The node is the source of all of the values.
		bool CheckAndUseSameNode(TreeEntry entry)
		{
			if (((entry.VectorFactor != mValues.Length) && (entry.mScalars.Count != mValues.Length)) || (!entry.IsSame(mValues) && !entry.IsSame(mTE.mScalars)))
				return false;
			ClearAndDeleteItems!(mUsedEntries);
			mUsedEntries.Add(new .() { entry });
			for (let value in mValues)
			{
				if (!IsConstant(value))
					mUsedValues.TryAdd(value, 0);
			}
			return true;
		}

		static bool CheckParentNodes(TreeEntry user1, TreeEntry user2, int edgeOf2)
		{
			let edges = scope Dictionary<TreeEntry, int>();
			var edge = edgeOf2;
			for (var user = user2; user != null; user = user.mUserTreeIndex.mUserTE)
			{
				edges.TryAdd(user, edge);
				edge = user.mUserTreeIndex.mEdgeIdx;
			}
			for (var user = user1; user != null;)
			{
				let index = user.mUserTreeIndex.mEdgeIdx;
				user = user.mUserTreeIndex.mUserTE;
				if ((user != null) && edges.TryGetValue(user, let known))
					return IsEarlierEdge(index, known);
			}
			return false;
		}

		bool CheckNonSchedulableOrdering(TreeEntry entry, Instruction insertPoint) => mUser.mUserTE.HasCopyableElements &&
			!mUser.mUserTE.IsCopyableElement(mInsertPoint) && IsUsedOutsideBlock(mInsertPoint) && (insertPoint.mNext == mInsertPoint) &&
			(!entry.HasCopyableElements || !entry.IsCopyableElement(insertPoint) || !IsUsedOutsideBlock(insertPoint));

		static bool AreAllUsedOutside(TreeEntry entry) => All(entry.mScalars, => IsUsedOutsideBlock);

		static bool IsPhiNode(TreeEntry entry) => entry.HasOpcode(.PHI) && !entry.IsAltShuffle;

		/// Whether the vector of the other gather node is emitted first if both are at the same place.
		bool IsEmittedBefore(EdgeInfo use, Instruction insertPoint)
		{
			let user = mUser.mUserTE;
			// Check nodes, which might be emitted first.
			if ((user.mState == .Vectorize) && !IsPhiNode(user) && AreAllUsedOutside(user) &&
				((use.mUserTE.mState != .Vectorize) || IsPhiNode(use.mUserTE) || !AreAllUsedOutside(use.mUserTE)))
				return false;
			// If the schedulable insertion point is used in multiple entries - just exit, no known ordering at this point, available only after real
			// scheduling.
			if (!DoesNotNeedToBeScheduled(insertPoint) && ((user != use.mUserTE) || IsEarlierEdge(mUser.mEdgeIdx, use.mEdgeIdx)))
				return false;
			// If the users are the PHI nodes with the same incoming blocks - skip.
			if ((user.mState == .Vectorize) && (user.Opcode == .PHI) && (use.mUserTE.mState == .Vectorize) && (use.mUserTE.Opcode == .PHI) && (user != use.mUserTE))
				return false;
			// If 2 gathers are operands of the same entry (regardless of whether user is PHI or else), compare operands indices, use the earlier one as
			// the base.
			if ((user == use.mUserTE) && IsEarlierEdge(mUser.mEdgeIdx, use.mEdgeIdx))
				return false;
			// If the user instruction is used for some reason in different vectorized nodes - make it depend on index.
			if ((user != use.mUserTE) && ((user.mIdx < use.mUserTE.mIdx) || HasGatherUser(user)))
				return false;
			// If the user node is the operand of the other user node - skip.
			return !CheckParentNodes(user, use.mUserTE, use.mEdgeIdx);
		}

		/// Adds the gather node to the sources of the value. True if the node is reused as a whole.
		bool TryGatherNode(TreeEntry entry, HashSet<TreeEntry> sources)
		{
			if ((entry == mTE) || (entry.mIdx == 0) || mR.mDeletedNodes.Contains(entry))
				return false;
			let use = entry.mUserTreeIndex;
			let phi = PhiOf(use.mUserTE);
			let insertPoint = (phi != null) ? phi.GetIncomingBlock(use.mEdgeIdx).Terminator : mR.GetLastInstructionInBundle(use.mUserTE);
			if ((mInsertPoint == insertPoint) && !IsEmittedBefore(use, insertPoint))
				return false;
			let user = mUser.mUserTE;
			if (!user.IsGather && (phi == null) && (user.mDoesNotNeedToSchedule != use.mUserTE.mDoesNotNeedToSchedule) &&
				use.mUserTE.mScalars.Contains(mInsertPoint))
				return false;
			// Check if the user node of the TE comes after user node of TEPtr, otherwise TEPtr depends on TE.
			if (((mInsertBlock != insertPoint.mParent) || IsEarlierEdge(mUser.mEdgeIdx, use.mEdgeIdx) || (user != use.mUserTE)) &&
				(!CheckOrdering(insertPoint) ||
				(use.mUserTE.HasCopyableElements && IsUsedOutsideBlock(mInsertPoint) && use.mUserTE.mScalars.Contains(mInsertPoint))))
				return false;
			// The node is reused - exit.
			if (CheckAndUseSameNode(entry))
				return true;
			// The parent node is copyable with last inst used outside? And the last inst is the next inst for the lastinst of TEPtr? Exit, if yes, to
			// preserve def-use chain.
			if (!CheckNonSchedulableOrdering(use.mUserTE, insertPoint))
				sources.Add(entry);
			return false;
		}

		enum Found
		{
			Nothing,
			Source,
			/// The value cannot be taken from an entry.
			SkipValue,
			/// The values are those of the entry.
			SameNode
		}

		bool IsCombinedEntry(TreeEntry entry)
		{
			for (let (index, lane) in mTE.mCombinedEntriesWithIndices)
			{
				if (index == entry.mIdx)
					return true;
			}
			return false;
		}

		Found TrySplitNodes(Value value, HashSet<TreeEntry> sources)
		{
			for (let entry in mR.GetSplitTreeEntries(value))
			{
				if ((entry == mTE) || (entry == mUser.mUserTE) || mR.IsRemovedNode(entry))
					continue;
				if (!IsCombinedEntry(entry))
				{
					let last = mR.GetLastInstructionInBundle(entry);
					if ((last == mInsertPoint) || !CheckOrdering(last))
						return .SkipValue;
				}
				// The node is reused - exit.
				if (CheckAndUseSameNode(entry))
					return .SameNode;
				sources.Add(entry);
				return .Source;
			}
			return .Nothing;
		}

		Found TryVectorNodes(Value value, bool forOrder, HashSet<TreeEntry> sources)
		{
			let entries = mR.GetTreeEntries(value);
			for (let first in entries)
			{
				if ((first == mTE) || mR.IsRemovedNode(first))
					continue;
				var entry = first;
				if (forOrder && (entry.mIdx < (mR.mGatheredLoadsEntriesFirst ?? 0)) && (entries.Length > 1) && (entry.mState != .Vectorize))
				{
					// Iterate through all vectorized nodes.
					entry = null;
					for (int i = 1; (i < entries.Length) && (entry == null); i++)
					{
						if (entries[i].mState == .Vectorize)
							entry = entries[i];
					}
					if (entry == null)
						return .SkipValue;
				}
				if (!IsCombinedEntry(entry))
				{
					let last = mR.GetLastInstructionInBundle(entry);
					if ((last == mInsertPoint) || !CheckOrdering(last) || CheckNonSchedulableOrdering(entry, last))
						return .SkipValue;
				}
				// The node is reused - exit.
				if (CheckAndUseSameNode(entry))
					return .SameNode;
				sources.Add(entry);
				return .Source;
			}
			return .Nothing;
		}

		/// Finds all tree entries used by the gathered values. If no common entries found - not a shuffle.
		/// Here we build a set of tree nodes for each gathered value and trying to find the intersection between these sets. If we have at least one
		/// common tree node for each gathered value - we have just a permutation of the single vector. If we have 2 different sets, we're in situation
		/// where we have a permutation of 2 input vectors.
		void FindSources(bool forOrder)
		{
			let visited = scope HashSet<Value>();
			for (let value in mValues)
			{
				if (IsConstant(value) || !visited.Add(value))
					continue;
				// Build a list of tree entries where the value is used.
				let sources = scope HashSet<TreeEntry>();
				let gatherNodes = scope List<TreeEntry>();
				if (mR.mValueToGatherNodes.TryGetValue(value, let known))
					gatherNodes.AddRange(known.mItems);
				if (mR.mTransformedToGatherNodes.ContainsKey(mTE))
				{
					void AddTransformed(Span<TreeEntry> entries)
					{
						for (let entry in entries)
						{
							if ((mTE != entry) && mR.mTransformedToGatherNodes.ContainsKey(entry) && entry.mUserTreeIndex.IsValid &&
								!entry.mUserTreeIndex.mUserTE.IsGather)
								gatherNodes.Add(entry);
						}
					}
					AddTransformed(mR.GetSplitTreeEntries(value));
					AddTransformed(mR.GetTreeEntries(value));
				}
				for (let entry in gatherNodes)
				{
					if (TryGatherNode(entry, sources))
						break;
				}
				let split = TrySplitNodes(value, sources);
				if (split == .SkipValue)
					continue;
				if (split == .SameNode)
					break;
				let vectorized = TryVectorNodes(value, forOrder, sources);
				if (vectorized == .SkipValue)
					continue;
				if (vectorized == .SameNode)
					break;
				if (!sources.IsEmpty)
					AddSources(value, sources);
			}
		}

		void AddSources(Value value, HashSet<TreeEntry> sources)
		{
			// Need to check if there are any previously used tree nodes which use the value. If there are no such nodes, consider that we have another one
			// input vector.
			for (let used in mUsedEntries)
			{
				// Do we have a non-empty intersection of previously listed tree entries and tree entries using current value?
				let common = scope List<TreeEntry>();
				for (let entry in used)
				{
					if (sources.Contains(entry))
						common.Add(entry);
				}
				if (common.IsEmpty)
					continue;
				// Yes, write the new subset and continue analysis for the next scalar.
				used.Clear();
				for (let entry in common)
					used.Add(entry);
				mUsedValues.TryAdd(value, @used.Index);
				return;
			}
			// No non-empty intersection found - need to add a second set of possible source vectors. If the number of input vectors is greater than 2 -
			// not a permutation, fallback to the regular gather.
			// TODO: support multiple reshuffled nodes.
			if (mUsedEntries.Count == 2)
				return;
			let added = new HashSet<TreeEntry>();
			for (let entry in sources)
				added.Add(entry);
			mUsedEntries.Add(added);
			mUsedValues.TryAdd(value, mUsedEntries.Count - 1);
		}

		static void GetSorted(HashSet<TreeEntry> entries, List<TreeEntry> result)
		{
			for (let entry in entries)
				result.Add(entry);
			result.Sort(scope (a, b) => a.mIdx <=> b.mIdx);
		}

		/// Chooses the entries. True if there is a perfect match, which the mask is set for.
		bool ChooseEntries(List<TreeEntry> entries, Span<int32> mask, int part, out int vf)
		{
			let count = mValues.Length;
			// Keep the order to avoid non-determinism.
			let firstEntries = scope List<TreeEntry>();
			GetSorted(mUsedEntries[0], firstEntries);
			if (mUsedEntries.Count == 1)
			{
				// Try to find the perfect match in another gather node at first.
				for (let entry in firstEntries)
				{
					if (!entry.IsSame(mValues) && !entry.IsSame(mTE.mScalars))
						continue;
					vf = entry.VectorFactor;
					if ((vf != count) && ((vf != mTE.mScalars.Count) || (mTE.mReuseShuffleIndices.Count != count) || !entry.IsSame(mTE.mScalars)))
						break;
					entries.Add(entry);
					if (vf == count)
					{
						for (int i < count)
							mask[part * count + i] = (.)i;
					}
					else
					{
						let common = scope List<int32>();
						mTE.GetCommonMask(common);
						for (int i < common.Count)
							mask[i] = common[i];
					}
					// Clear undef scalars.
					for (int i < count)
					{
						if (mValues[i] is PoisonValue)
							mask[part * count + i] = cPoison;
					}
					return true;
				}
				// No perfect match, just shuffle, so choose the first tree node from the tree.
				entries.Add(firstEntries[0]);
				vf = firstEntries[0].VectorFactor;
				// Update mapping between values and corresponding tree entries.
				for (let value in mUsedValues.Keys)
					mChanged.Add((value, 0));
				ApplyChanges();
				return false;
			}
			// Try to find nodes with the same vector factor.
			let secondEntries = scope List<TreeEntry>();
			GetSorted(mUsedEntries[1], secondEntries);
			for (let second in secondEntries)
			{
				for (let first in firstEntries)
				{
					if (first.VectorFactor == second.VectorFactor)
					{
						entries.Add(first);
						entries.Add(second);
						break;
					}
				}
				if (!entries.IsEmpty)
					break;
			}
			// No 2 source vectors with the same vector factor - just choose 2 with max index.
			if (entries.IsEmpty)
			{
				entries.Add(firstEntries.Back);
				entries.Add(secondEntries[0]);
			}
			vf = Math.Max(entries[0].VectorFactor, entries[1].VectorFactor);
			// Update mapping between values and corresponding tree entries.
			for (let value in mUsedValues.Keys)
			{
				for (let entry in entries)
				{
					if (entry.mScalars.Contains(value))
					{
						mChanged.Add((value, @entry.Index));
						break;
					}
				}
			}
			ApplyChanges();
			return false;
		}

		List<(Value value, int index)> mChanged = new .() ~ delete _;

		void ApplyChanges()
		{
			for (let (value, index) in mChanged)
				mUsedValues[value] = index;
		}

		/// Checks if the 2 PHIs are compatible in terms of high possibility to be vectorized.
		bool AreCompatiblePHIs(PHINode phi, PHINode other)
		{
			// Check that all incoming values are compatible/from same parent (if they are instructions). The incoming values are compatible if they all
			// are constants, or instruction with the same/alternate opcodes from the same basic block.
			for (int i < phi.NumIncoming)
			{
				let incoming = phi.GetIncomingValue(i), otherIncoming = other.GetIncomingValue(i);
				if (IsConstant(incoming) && IsConstant(otherIncoming))
					continue;
				if (!mR.GetSameOpcode(scope Value[](incoming, otherIncoming)).IsValid || (((Instruction)incoming).mParent != ((Instruction)otherIncoming).mParent))
					return false;
			}
			return true;
		}

		/// Check if the value can be ignored during analysis for shuffled gathers. We suppose it is better to ignore instruction, which do not form
		/// splats, are not vectorized/not extractelements (these instructions will be handled by extractelements processing) or may form vector node in
		/// future.
		bool MightBeIgnored(Value value) => (value is Instruction) && !mIsSplatOrUndefs && !mR.IsVectorized(value) && !IsVectorLikeInstWithConstOps(value) &&
			!mR.AreAllUsersVectorized((Instruction)value, mR.mUserIgnoreList) && IsSimple((Instruction)value);

		/// Check that the neighbor instruction may form a full vector node with the current instruction. It is possible, if they have same/alternate
		/// opcode and same parent basic block.
		bool NeighborMightBeIgnored(Value value, int index)
		{
			let other = mValues[index];
			let isInSameEntry = mUsedValues.TryGetValue(other, let known) && (known == mUsedValues[value]);
			if ((value == other) || !MightBeIgnored(other) || isInSameEntry || !mR.GetSameOpcode(scope Value[](value, other)).IsValid ||
				(((Instruction)value).mParent != ((Instruction)other).mParent))
				return false;
			return !(other is PHINode) || AreCompatiblePHIs((PHINode)value, (PHINode)other);
		}

		InstructionCost ShuffleCost(Span<int32> mask, Span<TreeEntry> entries, IRType type)
		{
			if ((entries.Length == 1) && (entries[0].mInterleaveFactor > 0) &&
				IsDeInterleaveMaskOfFactor(mask, entries[0].mInterleaveFactor))
				return TargetTransformInfo.cFree;
			return mR.ShuffleCost((entries.Length > 1) ? .PermuteTwoSrc : .PermuteSingleSrc, type, mask, .RecipThroughput);
		}

		/// The cost if the elements of one entry are shuffled and the others inserted.
		InstructionCost CostWithEntry(List<int32> subMask, TreeEntry entry, bool isSecond, int vf, IRType type, IRType maskType)
		{
			let scalarType = mValues[0].mType;
			let mask = scope List<int32>();
			var demanded = APInt.AllOnes(subMask.Count);
			bool isIdentity = true;
			for (int i < subMask.Count)
			{
				var index = subMask[i];
				if (isSecond ? ((index < vf) && (index >= 0)) : (index >= vf))
					index = cPoison;
				else
				{
					demanded.ClearBit(i);
					if (index != cPoison)
					{
						if (isSecond)
							index -= (.)vf;
						isIdentity &= i == index;
					}
				}
				mask.Add(index);
			}
			InstructionCost cost = 0;
			if (!isIdentity)
				cost = ShuffleCost(mask, scope TreeEntry[](entry), type);
			return cost + mR.ScalarizationOverhead(scalarType, maskType, demanded, true, false, .RecipThroughput);
		}

		/// Do the cost estimation if shuffle beneficial than buildvector. Drops one of the entries if that is better.
		bool IsShuffleProfitable(List<TreeEntry> entries, Span<int32> mask, int vf)
		{
			let count = mValues.Length;
			let scalarType = mValues[0].mType;
			let subMask = scope List<int32>();
			Assign(subMask, mask);
			var minElement = subMask[0], maxElement = subMask[0];
			for (let index in subMask)
			{
				if (index == cPoison)
					continue;
				if ((minElement == cPoison) || (minElement % vf > index % vf))
					minElement = index;
				if ((maxElement == cPoison) || (maxElement % vf < index % vf))
					maxElement = index;
			}
			var newVF = Math.Max(count, mR.GetFullVectorNumberOfElements(scalarType, maxElement % vf - minElement % vf + 1));
			if (newVF < vf)
			{
				for (var index in ref subMask)
				{
					if (index != cPoison)
						index = (.)((index % vf - ((minElement % vf) / newVF) * newVF) % newVF + ((index >= vf) ? newVF : 0));
				}
			}
			else
				newVF = vf;
			let type = GetWidenedType(scalarType, newVF), maskType = GetWidenedType(scalarType, subMask.Count);
			var shuffleCost = ShuffleCost(subMask, entries, type);
			let firstCost = ((entries.Count == 1) || !entries[0].IsGather) ? shuffleCost : CostWithEntry(subMask, entries[0], false, newVF, type, maskType);
			let secondCost = ((entries.Count == 1) || !entries[1].IsGather) ? shuffleCost : CostWithEntry(subMask, entries[1], true, newVF, type, maskType);
			var demanded = APInt.AllOnes(subMask.Count);
			for (int i < subMask.Count)
			{
				if (subMask[i] == cPoison)
					demanded.ClearBit(i);
			}
			let buildVectorCost = mR.ScalarizationOverhead(scalarType, maskType, demanded, true, false, .RecipThroughput);
			TreeEntry best = null;
			if (firstCost < shuffleCost)
			{
				for (var index in ref mask)
				{
					if (index >= vf)
						index = cPoison;
				}
				best = entries[0];
				shuffleCost = firstCost;
			}
			if (secondCost < shuffleCost)
			{
				for (var index in ref mask)
					index = (index < vf) ? cPoison : index - (.)vf;
				best = entries[1];
				shuffleCost = secondCost;
			}
			if (buildVectorCost < shuffleCost)
				return false;
			if (best != null)
			{
				entries.Clear();
				entries.Add(best);
			}
			return true;
		}

		public ShuffleKind? Find(Span<int32> mask, List<TreeEntry> entries, int part, bool forOrder)
		{
			entries.Clear();
			if (mTE.mIdx == 0)
				return null;
			// TODO: currently checking only for Scalars in the tree entry, need to count reused elements too for better cost estimation.
			mUser = GetUserEntry(mTE);
			if (!mUser.IsValid)
				return null;
			mInsertPoint = mR.GetLastInstructionInBundle(mUser.mUserTE);
			// Main node of PHI entries keeps the correct order of operands/incoming blocks.
			if (let phi = PhiOf(mUser.mUserTE))
			{
				mInsertBlock = phi.GetIncomingBlock(mUser.mEdgeIdx);
				mInsertPoint = mInsertBlock.Terminator;
			}
			else
				mInsertBlock = mInsertPoint.mParent;
			if (!mR.mDominators.IsReachable(mInsertBlock))
				return null;
			FindSources(forOrder);
			if (mUsedEntries.IsEmpty)
				return null;
			let count = mValues.Length;
			int vf;
			if (ChooseEntries(entries, mask, part, out vf))
				return .PermuteSingleSrc;
			mIsSplatOrUndefs = IsSplat(mValues) || All(mValues, => IsUndef);
			// Build a shuffle mask for better cost estimation and vector emission.
			let used = scope bool[2];
			let lanes = scope List<(int entry, int lane)>();
			for (int i < count)
			{
				let value = mValues[i];
				if (!mUsedValues.TryGetValue(value, let index))
					continue;
				// Do not try to shuffle scalars, if they are constants, or instructions that can be vectorized as a result of the following vector build
				// vectorization.
				if (IsConstant(value) || (MightBeIgnored(value) && (((i > 0) && NeighborMightBeIgnored(value, i - 1)) ||
					((i != count - 1) && NeighborMightBeIgnored(value, i + 1)))))
					continue;
				lanes.Add((index, i));
				used[index] = true;
			}
			// Select entries, which can be used for final shuffle, and fix the entry numbers, which are used when calculating final shuffle mask as the
			// vector offset.
			if (!used[0])
			{
				for (var lane in ref lanes)
					lane.entry = 0;
			}
			if ((entries.Count == 2) && !used[1])
				entries.RemoveAt(1);
			if (!used[0])
				entries.RemoveAt(0);
			if ((lanes.Count == entries.Count) &&
				!SameValues(mValues, ((Span<Value>)mTE.mScalars).Slice(part * count, Math.Min(count, mTE.mScalars.Count))))
			{
				// We may have here 1 or 2 entries only. If the number of scalars is equal to the number of entries, no need to do the analysis, it is not
				// very profitable. Since the values are not the same as the scalars, it means we already have some shuffles before. Cut off not profitable
				// case.
				entries.Clear();
				return null;
			}
			// Build the final mask, check for the identity shuffle, if possible.
			bool isIdentity = entries.Count == 1;
			for (let (index, lane) in lanes)
			{
				let position = part * count + lane;
				let source = entries[index];
				mask[position] = (.)(index * vf + (forOrder ? source.mScalars.IndexOf(mValues[lane]) : source.FindLaneForValue(mValues[lane])));
				isIdentity &= mask[position] == lane;
			}
			if (forOrder || isIdentity || entries.IsEmpty)
			{
				if ((entries.Count == 1) && (isIdentity || (lanes.Count > 1) || (count <= 2)))
					return .PermuteSingleSrc;
				if ((entries.Count == 2) && ((lanes.Count > 2) || (count <= 2)))
					return .PermuteTwoSrc;
			}
			else if (!mValues[0].mType.IsVector && ((lanes.Count > entries.Count) || (count <= 2)) &&
				IsShuffleProfitable(entries, mask.Slice(part * count, count), vf))
				return (entries.Count > 1) ? .PermuteTwoSrc : .PermuteSingleSrc;
			entries.Clear();
			// Clear the corresponding mask elements.
			for (int i < count)
				mask[part * count + i] = cPoison;
			return null;
		}
	}

	/// The mask takes every factor-th element.
	static bool IsDeInterleaveMaskOfFactor(Span<int32> mask, int factor)
	{
		for (int start < factor)
		{
			bool isMatch = true;
			for (int i < mask.Length)
				isMatch &= (mask[i] == cPoison) || (mask[i] == start + i * factor);
			if (isMatch)
				return true;
		}
		return false;
	}

	/// Checks if the gathered values can be represented as shuffles of tree entries. For each register, the entries are those to be shuffled, and
	/// the result has the kind of shuffle, if any. Empty if there is none at all.
	void IsGatherShuffledEntry(TreeEntry entry, List<Value> values, List<int32> mask, List<List<TreeEntry>> entries, int numParts,
		List<ShuffleKind?> result, bool forOrder = false)
	{
		result.Clear();
		ClearAndDeleteItems!(entries);
		// No need to check for the topmost gather node.
		if (entry == mTree[0])
		{
			bool hasVectorNode = false;
			for (let other in mTree)
				hasVectorNode |= (other != entry) && !other.IsGather;
			if (!mGatheredLoadsEntriesFirst.HasValue || !hasVectorNode)
				return;
		}
		// FIXME: Gathering for non-power-of-2 (non whole registers) nodes not implemented yet.
		if (HasNonWholeRegisterOrNonPowerOf2Vec(entry))
			return;
		FillMask(mask, values.Count);
		let user = entry.mUserTreeIndex;
		if (user.IsValid && user.mUserTE.IsGather && (user.mEdgeIdx == cPartEdge) && ((entry.mIdx == 0) || entry.HasOpcode(.ExtractElement) ||
			IsSplat(entry.mScalars) || (entry.HasState && (GetSameValuesTreeEntry(entry.MainOp, entry.mScalars) != null))))
			return;
		let sliceSize = GetPartNumElems(values.Count, numParts);
		bool isAny = false;
		for (int part < numParts)
		{
			let slice = ((Span<Value>)values).Slice(part * sliceSize, GetNumElems(values.Count, sliceSize, part));
			let subEntries = new List<TreeEntry>();
			entries.Add(subEntries);
			let kind = scope GatherShuffleFinder(this, entry, slice).Find(mask, subEntries, part, forOrder);
			if (!kind.HasValue)
				subEntries.Clear();
			result.Add(kind);
			isAny |= kind.HasValue;
			if ((subEntries.Count == 1) && (kind.Value == .PermuteSingleSrc) && (subEntries[0].VectorFactor == values.Count) &&
				(subEntries[0].IsSame(entry.mScalars) || subEntries[0].IsSame(values)))
			{
				let same = subEntries[0];
				ClearAndDeleteItems!(entries);
				result.Clear();
				Iota(mask, values.Count);
				// Clear undef scalars.
				for (int i < values.Count)
				{
					if (values[i] is PoisonValue)
						mask[i] = cPoison;
				}
				entries.Add(new .() { same });
				result.Add(.PermuteSingleSrc);
				return;
			}
		}
		if (!isAny)
		{
			ClearAndDeleteItems!(entries);
			result.Clear();
		}
	}

	/// The cost to create a vector that contains these values.
	InstructionCost GetGatherCost(List<Value> values, bool isForPoisonSource, IRType scalarType)
	{
		let vf = values.Count;
		let type = GetWidenedType(scalarType, vf);
		let kind = TargetCostKind.RecipThroughput;
		// Find the cost of inserting/extracting values from the vector. Check if the same elements are inserted several times and count them as
		// shuffle candidates.
		var demanded = APInt.Zero(vf);
		InstructionCost cost = 0;
		let constantMask = scope List<int32>();
		Iota(constantMask, vf);
		bool isAnyConstant = false;
		for (int i < vf)
		{
			let value = values[i];
			if (value is UndefValue)
				continue;
			// No need to shuffle duplicates for constants.
			if (IsConstant(value))
			{
				isAnyConstant = true;
				if (!isForPoisonSource)
					constantMask[i] = (.)(i + vf);
				continue;
			}
			demanded.SetBit(i);
			if (value.mType != scalarType)
				cost += mTarget.GetCastInstrCost(.Trunc, scalarType, value.mType, .None, kind);
		}
		// FIXME: add a cost for constant vector materialization.
		// 1. Shuffle input source vector and constant vector.
		if (!isForPoisonSource && isAnyConstant)
			cost += ShuffleCost(.PermuteTwoSrc, type, constantMask);
		// 2. Insert unique non-constants.
		if (!demanded.IsZero)
			cost += ScalarizationOverhead(scalarType, type, demanded, true, false, kind, isForPoisonSource && !isAnyConstant);
		return cost;
	}

	/// The bundle of the entry, which is null if it has none.
	ScheduleBundle FindScheduleBundle(TreeEntry entry, BasicBlock block)
	{
		if (entry.IsGather)
			return null;
		if (!mBlocksSchedules.TryGetValue(block, let schedule))
			return null;
		for (let value in entry.mScalars)
		{
			let inst = value as Instruction;
			if ((inst == null) || (inst is PHINode) || (!entry.IsCopyableElement(inst) && DoesNotNeedToBeScheduled(inst)))
				continue;
			for (let bundle in schedule.GetScheduleBundles(inst))
			{
				if (bundle.mTE == entry)
					return bundle;
			}
		}
		return null;
	}

	/// The first or the last one of the instructions of the entry.
	Instruction FindEndInstruction(TreeEntry entry, Instruction front, bool isLast)
	{
		var found = front;
		for (let value in entry.mScalars)
		{
			let inst = value as Instruction;
			if ((inst == null) || entry.IsCopyableElement(inst))
				continue;
			if (found.mParent == inst.mParent)
			{
				if ((found != inst) && (found.ComesBefore(inst) == isLast))
					found = inst;
				continue;
			}
			if (!mDominators.IsReachable(found.mParent))
			{
				found = inst;
				continue;
			}
			if (!mDominators.IsReachable(inst.mParent))
				continue;
			let a = mDominators.GetNode(found.mParent).mDFSIn, b = mDominators.GetNode(inst.mParent).mDFSIn;
			if (isLast ? (a < b) : (a > b))
				found = inst;
		}
		return found;
	}

	/// A node that is not scheduled is emitted after its last instruction, and not in front of the first one.
	bool IsEmittedAfterLast(TreeEntry entry, Opcode opcode)
	{
		if (opcode == .GetElementPtr)
		{
			for (let value in entry.mScalars)
			{
				if ((value is Instruction) && !(value is GetElementPtrInst))
					return true;
			}
		}
		for (let value in entry.mScalars)
		{
			if (!(value is PoisonValue) && !((entry.mIdx == 0) && IsOpcode(value, .InsertElement)) && !entry.IsCopyableElement(value) &&
				(IsVectorLikeInstWithConstOps(value) || !IsUsedOutsideBlock(value)))
				return false;
		}
		if (!entry.mDoesNotNeedToSchedule)
			return true;
		bool isAnyGathered = false;
		for (let value in entry.mScalars)
		{
			if (!(value is Instruction) || entry.IsCopyableElement(value))
				continue;
			if (!AreAllOperandsNonInsts(value))
				return true;
			isAnyGathered |= mMustGather.Contains(value);
		}
		return !isAnyGathered;
	}

	/// The instruction in the bundle, behind (or at) which the vector code is emitted.
	public Instruction GetLastInstructionInBundle(TreeEntry entry)
	{
		if (mEntryToLastInstruction.TryGetValue(entry, let known))
			return (Instruction)known.Value;
		let result = ComputeLastInstructionInBundle(entry);
		mEntryToLastInstruction[entry] = new .(result);
		return result;
	}

	Instruction ComputeLastInstructionInBundle(TreeEntry entry)
	{
		// Get the basic block this bundle is in. All instructions in the bundle should be in this block (except for extractelement-like instructions
		// with constant indices or gathered loads or copyables).
		let front = entry.HasState ? entry.MainOp : FirstInstruction(entry.mScalars);
		let opcode = entry.HasState ? entry.Opcode : front.mOpcode;
		if (entry.mState == .SplitVectorize)
		{
			var result = FindEndInstruction(entry, front, true);
			let entries = scope List<TreeEntry>();
			entries.AddRange(GetTreeEntries(result));
			for (let other in entries)
			{
				let inst = (other.VectorizedValue as Instruction) ?? GetLastInstructionInBundle(other);
				if ((result.mParent == inst.mParent) && (result != inst) && result.ComesBefore(inst))
					result = inst;
			}
			return result;
		}
		// Set insertpoint for gathered loads to the very first load.
		if (mGatheredLoadsEntriesFirst.HasValue && (entry.mIdx >= mGatheredLoadsEntriesFirst.Value) && !entry.IsGather && (opcode == .Load))
			return FindEndInstruction(entry, front, false);
		// Set the insert point to the beginning of the basic block if the entry should not be scheduled.
		let bundle = FindScheduleBundle(entry, front.mParent);
		if (!entry.IsGather && (bundle == null))
			return FindEndInstruction(entry, front, IsEmittedAfterLast(entry, opcode));
		// Find the last instruction. The common case should be that the block has been scheduled, and it is the end of the bundle.
		if (bundle != null)
			return bundle.mBundle.Back.mInst;
		// This can be the case if BuildTreeRec aborts for various reasons (e.g., the maximum recursion depth is reached, the maximum region size is
		// reached, etc.).
		return FindEndInstruction(entry, front, true);
	}
}
