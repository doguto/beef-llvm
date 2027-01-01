// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::reorderTopToBottom, reorderBottomToTop, buildExternalUses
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

/// A priority queue of tree entries: the one with the last user first. The comparison depends on both entries, and the algorithms are those of
/// libstdc++, which decide on the order of equal ones.
class TreeEntryQueue
{
	List<BoUpSLP.TreeEntry> mItems = new .() ~ delete _;

	static bool IsLess(BoUpSLP.TreeEntry a, BoUpSLP.TreeEntry b) => (a.mUserTreeIndex.IsValid && b.mUserTreeIndex.IsValid) ?
		a.mUserTreeIndex.mUserTE.mIdx < b.mUserTreeIndex.mUserTE.mIdx : a.mIdx < b.mIdx;

	public bool IsEmpty => mItems.IsEmpty;
	public BoUpSLP.TreeEntry Top => mItems[0];

	void Lift(int start, BoUpSLP.TreeEntry entry)
	{
		int hole = start;
		while ((hole > 0) && IsLess(mItems[(hole - 1) / 2], entry))
		{
			mItems[hole] = mItems[(hole - 1) / 2];
			hole = (hole - 1) / 2;
		}
		mItems[hole] = entry;
	}

	public void Push(BoUpSLP.TreeEntry entry)
	{
		mItems.Add(entry);
		Lift(mItems.Count - 1, entry);
	}

	public void Pop()
	{
		let last = mItems.PopBack();
		let count = mItems.Count;
		if (count == 0)
			return;
		int hole = 0, child = 0;
		while (child < (count - 1) / 2)
		{
			child = 2 * (child + 1);
			if (IsLess(mItems[child], mItems[child - 1]))
				child--;
			mItems[hole] = mItems[child];
			hole = child;
		}
		if ((count % 2 == 0) && (child == (count - 2) / 2))
		{
			child = 2 * (child + 1);
			mItems[hole] = mItems[child - 1];
			hole = child - 1;
		}
		Lift(hole, last);
	}
}

/// Counts how often orders are used, in the order of their first use.
class OrderUses
{
	public List<List<int32>> mOrders = new .() ~ DeleteContainerAndItems!(_);
	public List<int> mCounts = new .() ~ delete _;

	public int Add(Span<int32> order, int count)
	{
		for (int i < mOrders.Count)
		{
			if (SameMask(mOrders[i], order))
			{
				mCounts[i] += count;
				return i;
			}
		}
		let list = new List<int32>();
		Assign(list, order);
		mOrders.Add(list);
		mCounts.Add(count);
		return mOrders.Count - 1;
	}
}

extension BoUpSLP
{
	/// Checks if the given mask is a "clustered" mask with the same clusters of the size, which are not identity submasks.
	static bool IsRepeatedNonIdentityClusteredMask(Span<int32> mask, int size)
	{
		let first = mask.Slice(0, size);
		if (ShuffleVectorInst.IsIdentityMask(first, size))
			return false;
		for (int start = size; start < mask.Length; start += size)
		{
			if (!SameMask(mask.Slice(start, size), first))
				return false;
		}
		return true;
	}

	/// Reorders the reuse mask, and the scalars of gathers with clustered reuses.
	void ReorderNodeWithReuses(TreeEntry entry, Span<int32> mask)
	{
		let reuses = entry.mReuseShuffleIndices;
		ReorderReuses(reuses, mask);
		let size = entry.mScalars.Count;
		// For vectorized and non-clustered reused no need to do anything else.
		if (!entry.IsGather || !IsOneUseSingleSourceMask(reuses, size) || !IsRepeatedNonIdentityClusteredMask(reuses, size))
			return;
		let newMask = scope List<int32>(), newOrder = scope List<int32>();
		InversePermutation(entry.mReorderIndices, newMask);
		AddMask(newMask, reuses);
		// Clear reorder since it is going to be applied to the new mask.
		entry.mReorderIndices.Clear();
		// Try to improve gathered nodes with clustered reuses, if possible.
		Assign(newOrder, ((Span<int32>)newMask).Slice(0, size));
		InversePermutation(newOrder, newMask);
		ReorderScalars(entry.mScalars, newMask);
		// Fill the reuses mask with the identity submasks.
		for (int i < reuses.Count)
			reuses[i] = (.)(i % size);
	}

	static void CombineOrders(List<int32> order, Span<int32> secondary)
	{
		let size = order.Count;
		let used = scope BitVector(size);
		for (let index in order)
		{
			if (index != size)
				used.Add(index);
		}
		for (int i < size)
		{
			let index = secondary.IsEmpty ? i : secondary[i];
			if ((index != size) && (order[i] == size) && !used[index])
				order[i] = (.)index;
		}
	}

	static bool IsConstantOrPhi(Value value) => (value is Constant) || (value is PHINode);
	static bool IsBinaryOpOrPhi(Value value) => (value is PHINode) || (((value as Instruction)?.IsBinaryOp) ?? false);
	static bool IsPhiOrGEP(Value value) => (value is PHINode) || (value is GetElementPtrInst) ||
		((value is ConstantExpr) && (((ConstantExpr)value).mOpcode == .GetElementPtr));

	/// Checks if the tree is not one of those that gain nothing by reordering.
	public bool IsProfitableToReorder()
	{
		if (mOptions.mDisableTreeReorder)
			return false;
		let tinyVF = 2, tinyTree = 10, phiOpsLimit = 12, gatherLoadsLimit = 2;
		if (mTree.Count <= tinyTree)
			return true;
		let root = mTree[0];
		if (!root.HasState || root.IsGather || !root.mReorderIndices.IsEmpty || !((root.Opcode == .Store) || (root.Opcode == .PHI) ||
			((root.VectorFactor <= tinyVF) && ((root.Opcode == .PtrToInt) || (root.Opcode == .ICmp)))))
			return true;
		let isTiny = root.mScalars.Count == tinyVF;
		// Check if the tree has only single store and single (unordered) load node, other nodes are phis or geps/binops, combined with phis,
		// and/or single gather load node
		if ((root.Opcode == .PHI) && isTiny && (root.NumOperands > phiOpsLimit))
			return false;
		// Single node, which require reorder - skip.
		if (root.Opcode == .Store)
		{
			int numReorderedSplits = 0, numUnordered = 0;
			for (let entry in mTree)
			{
				let user = entry.mUserTreeIndex.mUserTE;
				if ((entry.mState == .SplitVectorize) && !entry.mReorderIndices.IsEmpty && (user != null) && (user.mState == .Vectorize) &&
					IsCommutative(user.MainOp))
					numReorderedSplits++;
				let isUnordered = entry.IsGather ?
					(entry.mReorderIndices.IsEmpty && (!entry.HasState || entry.IsAltShuffle || (entry.Opcode == .Load) || (entry.Opcode == .ZExt) ||
					(entry.Opcode == .SExt))) :
					(entry.mReorderIndices.IsEmpty || ((user != null) && (user.mState == .Vectorize) && !user.mReuseShuffleIndices.IsEmpty));
				if (!isUnordered)
					continue;
				bool hasVectorized = false;
				if ((root.VectorFactor <= tinyVF) && entry.IsGather)
				{
					for (let value in entry.mScalars)
						hasVectorized |= !IsConstant(value) && IsVectorized(value);
				}
				if (!hasVectorized)
					numUnordered++;
			}
			if ((numReorderedSplits <= 1) && (numUnordered >= mTree.Count - numReorderedSplits))
				return false;
		}
		bool hasPhis = false, hasLoad = true;
		int numGatherLoads = 0;
		for (int i = 1; i < mTree.Count; i++)
		{
			let entry = mTree[i];
			if (entry.mState == .SplitVectorize)
				continue;
			if (!entry.HasState)
			{
				if (All(entry.mScalars, => IsConstantOrPhi) || All(entry.mScalars, => IsBinaryOpOrPhi) || (isTiny && Any(entry.mScalars, => IsPhiOrGEP)))
					continue;
				return true;
			}
			if ((entry.Opcode == .Load) && entry.mReorderIndices.IsEmpty)
			{
				if (!entry.IsGather)
				{
					hasLoad = false;
					continue;
				}
				if (hasLoad)
					return true;
				if (++numGatherLoads >= gatherLoadsLimit)
					return true;
			}
			if ((entry.Opcode == .GetElementPtr) || entry.Opcode.IsBinaryOp)
				continue;
			if ((entry.Opcode != .PHI) && (!entry.HasCopyableElements || (CountOf(entry.mScalars, => IsPhi) < entry.mScalars.Count / 2)))
				return true;
			if (isTiny && (entry.NumOperands > phiOpsLimit))
				return false;
			hasPhis = true;
		}
		return !hasPhis;
	}

	/// The nodes whose reordering is only a matter of their reorder indices.
	static bool IsVectorizedNode(TreeEntry entry) => (entry.mState == .Vectorize) || (entry.mState == .CompressVectorize) || (entry.mState == .SplitVectorize);

	/// Stores actually store the mask, not the order, need to invert.
	static void InvertOrder(Span<int32> order, List<int32> result)
	{
		InversePermutation(order, result);
		for (var index in ref result)
		{
			if (index == cPoison)
				index = (.)order.Length;
		}
		FixupOrderingIndices(result);
	}

	static void GetMaskOrder(Span<int32> order, List<int32> mask)
	{
		mask.Clear();
		for (let index in order)
			mask.Add((index < order.Length) ? index : cPoison);
	}

	/// Chooses the most used order, and returns false if that is the natural one.
	static bool ChooseBestOrder(OrderUses uses, int vf, bool preferUnfilled, List<int32> result)
	{
		int identityCount = 0, filledIdentityCount = 0;
		let identity = scope List<int32>();
		FillMask(identity, vf, (.)vf);
		for (let order in uses.mOrders)
		{
			if (!order.IsEmpty && !IsIdentityOrder(order))
				continue;
			if (!order.IsEmpty)
				filledIdentityCount += uses.mCounts[@order.Index];
			identityCount += uses.mCounts[@order.Index];
			CombineOrders(identity, order);
		}
		var best = identity;
		int count = identityCount;
		for (let order in uses.mOrders)
		{
			// Prefer identity order. But, if filled identity found (non-empty order) with same number of uses, as the new candidate order, we can
			// choose this candidate order.
			let orderCount = uses.mCounts[@order.Index];
			if ((count < orderCount) || (preferUnfilled && (count == identityCount) && (identityCount == filledIdentityCount) && (count == orderCount) &&
				!best.IsEmpty && IsIdentityOrder(best)))
			{
				CombineOrders(order, best);
				best = order;
				count = orderCount;
			}
			else
				CombineOrders(best, order);
		}
		if (IsIdentityOrder(best))
			return false;
		FixupOrderingIndices(best);
		Assign(result, best);
		return true;
	}

	static TreeEntry SplitUser(TreeEntry entry)
	{
		let user = entry.mUserTreeIndex.mUserTE;
		return ((user != null) && (user.mState == .SplitVectorize)) ? user : null;
	}

	/// Reorders the nodes of the graph so that the most used order of the nodes with a vectorization factor becomes the natural one.
	public void ReorderTopToBottom()
	{
		// Maps VF to the graph nodes.
		let entriesByVF = scope Dictionary<int, SetVector<TreeEntry>>();
		defer { for (let set in entriesByVF.Values) delete set; }
		void AddOrdered(TreeEntry entry)
		{
			if (!entriesByVF.TryGetValue(entry.VectorFactor, var set))
				entriesByVF[entry.VectorFactor] = set = new .();
			set.Add(entry);
		}
		// ExtractElement gather nodes which can be vectorized and need to handle their ordering. Phi nodes can have preferred ordering based on
		// their result users. AltShuffles can also have a preferred ordering that leads to fewer instructions, e.g., the addsub instruction in x86.
		let gathersToOrders = scope Dictionary<TreeEntry, List<int32>>(), phisToOrders = scope Dictionary<TreeEntry, List<int32>>();
		defer { for (let list in gathersToOrders.Values) delete list; for (let list in phisToOrders.Values) delete list; }
		let altShuffles = scope HashSet<TreeEntry>();
		// Maps a TreeEntry to the reorder indices of external users.
		let externalUsers = scope Dictionary<TreeEntry, List<List<int32>>>();
		defer { for (let list in externalUsers.Values) DeleteContainerAndItems!(list); }
		let root = mTree[0];
		let ignoreReorder = (mUserIgnoreList == null) && root.HasState && ((root.Opcode == .InsertElement) || (root.Opcode == .Store));
		// Find all reorderable nodes with the given VF. Currently the are vectorized stores,loads,extracts + some gathering of extracts.
		EntryLoop: for (let entry in mTree)
		{
			// Look for external users that will probably be vectorized.
			let externalOrders = new List<List<int32>>();
			FindExternalStoreUsersReorderIndices(entry, externalOrders);
			if (!externalOrders.IsEmpty)
			{
				AddOrdered(entry);
				externalUsers[entry] = externalOrders;
			}
			else
				delete externalOrders;
			// Patterns like [fadd,fsub] can be combined into a single instruction in x86. Reordering them into [fsub,fadd] blocks this pattern. So we
			// need to take into account their order when looking for the most used order.
			if (entry.HasState && entry.IsAltShuffle && (entry.mState != .SplitVectorize))
			{
				let type = entry.mScalars[0].mType;
				let opcodeMask = scope BitVector(entry.mScalars.Count * GetNumElements(type));
				GetAltInstrMask(entry.mScalars, type, entry.AltOpcode, opcodeMask);
				// If this pattern is supported by the target then we consider the order.
				if (mTarget.IsLegalAltInstr(GetWidenedType(type, entry.mScalars.Count), entry.Opcode, entry.AltOpcode, opcodeMask))
				{
					AddOrdered(entry);
					altShuffles.Add(entry);
				}
				// TODO: Check the reverse order too.
			}
			let order = scope List<int32>();
			if (!GetReorderingData(entry, true, ignoreReorder, order))
				continue;
			// Do not include ordering for nodes used in the alt opcode vectorization, better to reorder them during bottom-to-top stage. If follow the
			// order here, it causes reordering of the whole graph though actually it is profitable just to reorder the subgraph that starts from the
			// alternate opcode vectorization node. Such nodes already end-up with the shuffle instruction and it is just enough to change this shuffle
			// rather than rotate the scalars for the whole graph.
			var user = entry;
			for (int count < mOptions.mRecursionMaxDepth)
			{
				if (!user.mUserTreeIndex.IsValid)
					break;
				user = user.mUserTreeIndex.mUserTE;
				if ((user.mState == .Vectorize) && user.IsAltShuffle && (user.mIdx != 0))
					continue EntryLoop;
			}
			AddOrdered(entry);
			if (!IsVectorizedNode(entry) || !entry.mReuseShuffleIndices.IsEmpty)
				Assign(gathersToOrders[entry] = new .(), order);
			if ((entry.mState == .Vectorize) && (entry.Opcode == .PHI))
				Assign(phisToOrders[entry] = new .(), order);
		}
		// Reorder the graph nodes according to their vectorization factor.
		for (int vf = root.VectorFactor; !entriesByVF.IsEmpty && (vf > 1); vf -= 2 - (vf & 1))
		{
			SetVector<TreeEntry> entries = null;
			if (entriesByVF.GetAndRemove(vf) case .Ok(let pair))
				entries = pair.value;
			if (entries == null)
				continue;
			defer delete entries;
			// All operands are reordered and used only in this node - propagate the most used order to the user node.
			let uses = scope OrderUses();
			for (let entry in entries)
			{
				// No need to reorder this nodes, still need to extend and to use shuffle, just need to merge reordering shuffle and the reuse shuffle.
				if (!entry.mReuseShuffleIndices.IsEmpty && !gathersToOrders.ContainsKey(entry) && (entry.mState != .SplitVectorize))
					continue;
				// Count number of orders uses.
				List<int32> order = null;
				if ((entry.IsGather || !entry.mReuseShuffleIndices.IsEmpty) && gathersToOrders.TryGetValue(entry, let gatherOrder))
					order = gatherOrder;
				else if (altShuffles.Contains(entry))
					order = scope:: .();
				else if ((entry.mState == .Vectorize) && phisToOrders.TryGetValue(entry, let phiOrder))
					order = phiOrder;
				else
					order = entry.mReorderIndices;
				// First consider the order of the external scalar users.
				if (externalUsers.TryGetValue(entry, let externalOrders))
				{
					// If the vector factor != number of scalars - use natural order, it is an attempt to reorder node with reused scalars but with external
					// uses.
					if (entry.VectorFactor != entry.mScalars.Count)
						uses.Add(default, externalOrders.Count);
					else
					{
						for (let externalOrder in externalOrders)
							uses.Add(externalOrder, 1);
					}
					// No other useful reorder data in this entry.
					if (order.IsEmpty)
						continue;
				}
				if ((entry.mState == .Vectorize) && (entry.Opcode == .Store) && !order.IsEmpty)
				{
					let inverted = scope List<int32>();
					InvertOrder(order, inverted);
					uses.Add(inverted, 1);
				}
				else
					uses.Add(order, 1);
			}
			let best = scope List<int32>();
			if (uses.mOrders.IsEmpty || !ChooseBestOrder(uses, vf, true, best))
				continue;
			let mask = scope List<int32>(), maskOrder = scope List<int32>();
			InversePermutation(best, mask);
			GetMaskOrder(best, maskOrder);
			// Do an actual reordering, if profitable.
			for (let entry in mTree)
				ReorderEntry(entry, vf, mask, maskOrder);
		}
	}

	void ReorderEntry(TreeEntry entry, int vf, List<int32> mask, List<int32> maskOrder)
	{
		let user = entry.mUserTreeIndex.mUserTE;
		// Just do the reordering for the nodes with the given VF.
		if (entry.mScalars.Count != vf)
		{
			if (entry.mReuseShuffleIndices.Count != vf)
				return;
			// Need to reorder the reuses masks of the operands with smaller VF to be able to find the match between the graph nodes and scalar operands
			// of the given node during vectorization/cost estimation. Shufflevector does not do ReorderOperands (and it should not because only a
			// limited set of patterns is supported), and its operands have to stay.
			if (mOptions.mReVec && (user != null) && user.HasOpcode(.ShuffleVector))
				return;
			// Update ordering of the operands with the smaller VF than the given one.
			ReorderNodeWithReuses(entry, mask);
			// Update orders in user split vectorize nodes.
			SplitUser(entry)?.ReorderSplitNode(entry.mUserTreeIndex.mEdgeIdx, mask, maskOrder);
			return;
		}
		bool hasOwnOrder = (entry.mState == .SplitVectorize) && entry.mReuseShuffleIndices.IsEmpty;
		if ((entry.mState == .Vectorize) || (entry.mState == .CompressVectorize))
		{
			switch (entry.Opcode)
			{
			case .ExtractElement, .ExtractValue, .Load, .Store, .InsertElement: hasOwnOrder = true;
			case .ShuffleVector: hasOwnOrder = mOptions.mReVec;
			default:
			}
		}
		if (hasOwnOrder)
		{
			// Build correct orders for extract{element,value}, loads, stores and alternate (split) nodes.
			ReorderOrder(entry.mReorderIndices, mask);
			if ((entry.Opcode == .InsertElement) || (entry.Opcode == .Store))
				entry.ReorderOperands(mask);
		}
		else
		{
			// Reorder the node and its operands.
			entry.ReorderOperands(mask);
			ReorderScalars(entry.mScalars, mask);
		}
		if (!entry.mReuseShuffleIndices.IsEmpty)
		{
			// Apply reversed order to keep the original ordering of the reused elements to avoid extra reorder indices shuffling.
			let order = scope List<int32>(), reuses = scope List<int32>();
			ReorderOrder(order, maskOrder);
			InversePermutation(order, reuses);
			AddMask(reuses, entry.mReuseShuffleIndices);
			Assign(entry.mReuseShuffleIndices, reuses);
		}
		else
		{
			// Update orders in user split vectorize nodes.
			SplitUser(entry)?.ReorderSplitNode(entry.mUserTreeIndex.mEdgeIdx, mask, maskOrder);
		}
	}

	/// Builds the list of reorderable operands on the edges of the user, which allow reordering of the operands. Also collects the gathers.
	void BuildReorderableOperands(TreeEntry user, List<(int edge, TreeEntry entry)> edges, HashSet<TreeEntry> reorderableGathers, List<TreeEntry> gatherOps)
	{
		OperandLoop: for (int i < user.NumOperands)
		{
			for (let edge in edges)
			{
				if ((edge.edge == i) && IsVectorizedNode(edge.entry))
					continue OperandLoop;
			}
			// Do not request operands, if they do not exist.
			if (user.HasState)
			{
				switch (user.Opcode)
				{
				case .ExtractElement, .ExtractValue:
					continue OperandLoop;
				case .InsertElement:
					if (i == 0)
						continue OperandLoop;
				case .Store:
					if ((user.mState == .Vectorize) && (i == 1))
						continue OperandLoop;
				case .Load:
					if ((user.mState == .Vectorize) || (user.mState == .CompressVectorize))
						continue OperandLoop;
				default:
				}
			}
			let entry = GetOperandEntry(user, i);
			if (!entry.IsGather)
			{
				// Add the node to the list of the ordered nodes with the identity order.
				edges.Add((i, entry));
				// Add ScatterVectorize nodes to the list of operands, where just reordering of the scalars is required. Similar to the gathers, so simply
				// add to the list of gathered ops. If there are reused scalars, process this node as a regular vectorize node, just reorder reuses mask.
				if ((entry.mState == .ScatterVectorize) && entry.mReuseShuffleIndices.IsEmpty && entry.mReorderIndices.IsEmpty)
					gatherOps.Add(entry);
			}
			else if (reorderableGathers.Contains(entry))
				gatherOps.Add(entry);
		}
	}

	/// The users of other nodes with the same scalars.
	void GetSameNodesUsers(Value root, TreeEntry entry, SetVector<TreeEntry> users)
	{
		void Check(TreeEntry other)
		{
			if ((other != entry) && other.mUserTreeIndex.IsValid && (other.VectorFactor == entry.VectorFactor) &&
				(other.mScalars.Count == entry.mScalars.Count) && ((other.mReorderIndices.IsEmpty && entry.IsSame(other.mScalars)) ||
				(entry.mReorderIndices.IsEmpty && other.IsSame(entry.mScalars))))
				users.Add(other.mUserTreeIndex.mUserTE);
		}
		if (mValueToGatherNodes.TryGetValue(root, let gathers))
		{
			for (let other in gathers)
				Check(other);
		}
		for (let other in GetTreeEntries(root))
			Check(other);
	}

	/// The entries of the operands that are not scalar arguments of a call.
	void GetVectorOperandEntries(TreeEntry entry, List<TreeEntry> operands)
	{
		var id = IntrinsicID.None;
		int count = entry.NumOperands;
		if (let call = entry.MainOp as CallBase)
		{
			id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			if (entry.mState != .SplitVectorize)
				count = call.mNumArgs;
		}
		for (int i < count)
		{
			if ((id == .None) || !VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
				operands.Add(GetOperandEntry(entry, i));
		}
	}

	bool NodeShouldBeReorderedWithOperands(TreeEntry entry)
	{
		for (var operand in GetVectorOperandEntries(entry, .. scope .()))
		{
			if (operand.IsGather && operand.HasState)
				operand = GetSameValuesTreeEntry(operand.MainOp, operand.mScalars) ?? operand;
			if (operand.mReorderIndices.IsEmpty && operand.mReuseShuffleIndices.IsEmpty)
				return false;
		}
		return true;
	}

	/// Update orders in user split vectorize nodes.
	void ReorderSplitUser(TreeEntry user, bool ignoreReorder)
	{
		for (let (index, lane) in user.mCombinedEntriesWithIndices)
		{
			let entry = mTree[index];
			let order = scope List<int32>();
			Assign(order, entry.mReorderIndices);
			if (order.IsEmpty || !entry.mReuseShuffleIndices.IsEmpty)
			{
				if (!entry.IsGather && entry.mReuseShuffleIndices.IsEmpty)
					continue;
				if (!GetReorderingData(entry, false, ignoreReorder, order) || order.IsEmpty || IsIdentityOrder(order))
					continue;
			}
			FixupOrderingIndices(order);
			let mask = scope List<int32>(), maskOrder = scope List<int32>();
			InversePermutation(order, mask);
			GetMaskOrder(order, maskOrder);
			user.ReorderSplitNode((lane != 0) ? 1 : 0, mask, maskOrder);
			// Clear ordering of the operand.
			if (!entry.mReorderIndices.IsEmpty)
				entry.mReorderIndices.Clear();
			else if (!entry.mReuseShuffleIndices.IsEmpty)
				ReorderReuses(entry.mReuseShuffleIndices, mask);
			else
				ReorderScalars(entry.mScalars, mask);
		}
	}

	static bool IsNotProfitableAltCodeNode(TreeEntry entry) =>
		entry.IsAltShuffle && (!entry.mReuseShuffleIndices.IsEmpty || (entry.VectorFactor == 2) || entry.mReorderIndices.IsEmpty);

	/// Reorders operands so that the most used order of the operands of a node moves to the node itself.
	public void ReorderBottomToTop(bool ignoreReorder = false)
	{
		var ignoreReorder;
		let queue = scope TreeEntryQueue();
		let gathersToOrders = scope HashSet<TreeEntry>();
		// Find all reorderable leaf nodes with the given VF. Currently the are vectorized loads,extracts without alternate operands + some
		// gathering of extracts.
		let nonVectorized = scope HashSet<TreeEntry>();
		for (let entry in mTree)
		{
			if (!IsVectorizedNode(entry))
				nonVectorized.Add(entry);
			if (GetReorderingData(entry, false, ignoreReorder, scope .()))
			{
				queue.Push(entry);
				if (!IsVectorizedNode(entry) || !entry.mReuseShuffleIndices.IsEmpty)
					gathersToOrders.Add(entry);
			}
		}
		// 1. Propagate order to the graph nodes, which use only reordered nodes. I.e., if the node has operands, that are reordered, try to make at
		// least one operand order in the natural order and reorder others + reorder the user node itself.
		let visited = scope HashSet<TreeEntry>(), revisitedOps = scope HashSet<TreeEntry>();
		while (!queue.IsEmpty)
		{
			// 1. Filter out only reordered nodes.
			let orderedOps = scope List<TreeEntry>();
			orderedOps.Add(queue.Top);
			let commonUser = queue.Top.mUserTreeIndex.mUserTE;
			queue.Pop();
			while (!queue.IsEmpty && (commonUser != null) && (queue.Top.mUserTreeIndex.mUserTE == commonUser))
			{
				orderedOps.Add(queue.Top);
				queue.Pop();
			}
			let operands = scope List<(int edge, TreeEntry entry)>();
			for (let entry in orderedOps)
			{
				if (!(IsVectorizedNode(entry) || (entry.IsGather && gathersToOrders.Contains(entry))) || !entry.mUserTreeIndex.IsValid ||
					!entry.mReuseShuffleIndices.IsEmpty || !visited.Add(entry))
					continue;
				operands.Add((entry.mUserTreeIndex.mEdgeIdx, entry));
			}
			if (operands.IsEmpty)
				continue;
			let user = commonUser;
			if (user.mState == .SplitVectorize)
			{
				ReorderSplitUser(user, ignoreReorder);
				// Insert user node to the list to try to sink reordering deeper in the graph.
				if (user.mReuseShuffleIndices.IsEmpty && !user.mReorderIndices.IsEmpty)
					queue.Push(user);
				continue;
			}
			// Check that operands are used only in the User node.
			let gatherOps = scope List<TreeEntry>();
			BuildReorderableOperands(user, operands, nonVectorized, gatherOps);
			// All operands are reordered and used only in this node - propagate the most used order to the user node.
			let uses = scope OrderUses();
			CountOperandOrders(user, operands, gathersToOrders, revisitedOps, visited, queue, ignoreReorder, uses);
			let best = scope List<int32>();
			if (uses.mOrders.IsEmpty || !ChooseBestOrder(uses, operands[0].entry.VectorFactor, false, best))
			{
				for (let operand in operands)
					visited.Add(operand.entry);
				continue;
			}
			// Erase operands from OrderedEntries list and adjust their orders.
			let mask = scope List<int32>(), maskOrder = scope List<int32>();
			InversePermutation(best, mask);
			GetMaskOrder(best, maskOrder);
			let visitedOps = scope HashSet<TreeEntry>();
			for (let (edge, entry) in operands)
			{
				if (!visitedOps.Add(entry))
					continue;
				if (entry.mReuseShuffleIndices.Count == best.Count)
				{
					ReorderNodeWithReuses(entry, mask);
					continue;
				}
				// Gathers are processed separately.
				if (!IsVectorizedNode(entry) && ((entry.mState != .ScatterVectorize) || entry.mReorderIndices.IsEmpty))
					continue;
				ReorderOrder(entry.mReorderIndices, mask);
				if (ignoreReorder && (entry == mTree[0]))
					ignoreReorder = false;
			}
			// For gathers just need to reorder its scalars.
			for (let gather in gatherOps)
			{
				if (!gather.mReuseShuffleIndices.IsEmpty)
				{
					// Just reorder reuses indices.
					ReorderReuses(gather.mReuseShuffleIndices, mask);
					continue;
				}
				ReorderScalars(gather.mScalars, mask);
				visited.Add(gather);
			}
			// Reorder operands of the user node and set the ordering for the user node itself.
			let opcode = user.Opcode;
			if ((user.mState != .Vectorize) || ((opcode != .ExtractElement) && (opcode != .ExtractValue) && (opcode != .Load)) ||
				IsNotProfitableAltCodeNode(user))
				user.ReorderOperands(mask);
			if (((opcode != .InsertElement) && (opcode != .Store)) || IsNotProfitableAltCodeNode(user) || (user.mState == .CompressVectorize))
			{
				ReorderScalars(user.mScalars, mask);
				ReorderOrder(user.mReorderIndices, maskOrder, true);
				// Insert user node to the list to try to sink reordering deeper in the graph.
				if (user.mReuseShuffleIndices.IsEmpty && !user.mReorderIndices.IsEmpty && !IsNotProfitableAltCodeNode(user))
					queue.Push(user);
			}
			else
				ReorderOrder(user.mReorderIndices, mask);
		}
		// If the reordering is unnecessary, just remove the reorder.
		if (ignoreReorder && !mTree[0].mReorderIndices.IsEmpty && mTree[0].mReuseShuffleIndices.IsEmpty)
			mTree[0].mReorderIndices.Clear();
	}

	/// Counts the orders of the operands of the user.
	void CountOperandOrders(TreeEntry user, List<(int edge, TreeEntry entry)> operands, HashSet<TreeEntry> gathersToOrders, HashSet<TreeEntry> revisitedOps,
		HashSet<TreeEntry> visited, TreeEntryQueue queue, bool ignoreReorder, OrderUses uses)
	{
		bool AllowsReordering(TreeEntry entry)
		{
			if (!entry.mReorderIndices.IsEmpty || !entry.mReuseShuffleIndices.IsEmpty || ((entry.mState == .Vectorize) && entry.IsAltShuffle) ||
				(ignoreReorder && (entry.mIdx == 0)))
				return true;
			if (!entry.IsGather)
				return false;
			if (!gathersToOrders.Contains(entry))
				return true;
			let order = scope List<int32>();
			return !GetReorderingData(entry, false, ignoreReorder, order) || !order.IsEmpty;
		}
		// Do the analysis for each tree entry only once, otherwise the order of the same node my be considered several times, though might be not
		// profitable.
		let visitedOps = scope HashSet<TreeEntry>(), visitedUsers = scope HashSet<TreeEntry>();
		OperandLoop: for (let (edge, entry) in operands)
		{
			if (!visitedOps.Add(entry) || (!entry.mReuseShuffleIndices.IsEmpty && !gathersToOrders.Contains(entry)))
				continue;
			let order = scope List<int32>();
			if (entry.IsGather || !entry.mReuseShuffleIndices.IsEmpty)
			{
				// The order is partially ordered, skip it in favor of fully non-ordered orders.
				if (!GetReorderingData(entry, false, ignoreReorder, order))
					continue;
			}
			else
				Assign(order, entry.mReorderIndices);
			if (order.Count == 1)
				continue;
			// Check that the reordering does not increase number of shuffles, i.e. same-values-nodes has same parents or their parents has same
			// parents.
			if (!order.IsEmpty && !IsIdentityOrder(order))
			{
				Value root = entry.HasState ? entry.MainOp : null;
				for (let value in entry.mScalars)
				{
					if (root != null)
						break;
					if (!IsConstant(value))
						root = value;
				}
				let users = scope SetVector<TreeEntry>();
				GetSameNodesUsers(root, entry, users);
				for (let other in users)
				{
					if (!revisitedOps.Add(other))
						continue OperandLoop;
					let otherUser = other.mUserTreeIndex.mUserTE;
					if ((other != user) && other.mReorderIndices.IsEmpty && other.mReuseShuffleIndices.IsEmpty && ((otherUser == null) || (otherUser != user)) &&
						(user.mUserTreeIndex.mUserTE != other) && !(ignoreReorder && (otherUser != null) && (otherUser.mIdx == 0)) &&
						!NodeShouldBeReorderedWithOperands(other))
						continue OperandLoop;
				}
				for (let other in users)
				{
					for (let operand in GetVectorOperandEntries(other, .. scope .()))
					{
						visited.Remove(operand);
						queue.Push(operand);
					}
				}
			}
			int numOps = 0;
			for (let operand in operands)
			{
				if (operand.entry == entry)
					numOps++;
			}
			if ((entry.mState == .Vectorize) && (entry.Opcode == .Store) && !order.IsEmpty)
			{
				let inverted = scope List<int32>();
				InvertOrder(order, inverted);
				uses.Add(inverted, numOps);
			}
			else
				uses.Add(order, numOps);
			let natural = uses.Add(default, 0);
			if (!entry.mUserTreeIndex.IsValid)
				continue;
			let entryUser = entry.mUserTreeIndex.mUserTE;
			// May reorder user node if it requires reordering, has reused scalars, is an alternate op vectorize node or its op nodes require
			// reordering.
			if (!visitedUsers.Add(entryUser) || AllowsReordering(entryUser))
				continue;
			// Check if users allow reordering. Currently look up just 1 level of operands to avoid increase of the compile time. Profitable to reorder
			// if definitely more operands allow reordering rather than those with natural order.
			int numAllowed = 0;
			for (let operand in operands)
			{
				if (AllowsReordering(operand.entry) && (operand.entry.mUserTreeIndex.mUserTE == entryUser))
					numAllowed++;
			}
			if (numAllowed <= operands.Count / 2)
				uses.mCounts[natural]++;
		}
	}

	// External users

	/// The instruction that stands for the node where operands stay scalar.
	static Instruction GetRootEntryInstruction(TreeEntry entry) => entry.mScalars[0] as Instruction;

	bool IsRemovedNode(TreeEntry entry) => mDeletedNodes.Contains(entry) || mTransformedToGatherNodes.ContainsKey(entry);

	/// Builds external uses of the vectorized scalars, i.e. the list of vectorized scalars to be extracted, their lanes and their scalar users.
	/// The set holds additional values that are used by reductions.
	public void BuildExternalUses(HashSet<Value> externallyUsedValues = null)
	{
		// As upstream, whose map may have an entry for a value that was looked up.
		let numVectorScalars = mScalarToTreeEntries.Count + 1;
		let scalarToUses = scope Dictionary<Value, int>();
		// Collect the values that we need to extract from the tree.
		for (let entry in mTree)
		{
			// No need to handle users of gathered values.
			if (entry.IsGather || (entry.mState == .SplitVectorize) || IsRemovedNode(entry))
				continue;
			for (let scalar in entry.mScalars)
			{
				if (!(scalar is Instruction) || entry.IsCopyableElement(scalar))
					continue;
				// All uses must be replaced already? No need to do it again.
				int known = -1;
				if (scalarToUses.TryGetValue(scalar, let index))
					known = index;
				if ((known >= 0) && (mExternalUses[known].mUser == null))
					continue;
				let hasManyUses = scalar.HasNUsesOrMore(numVectorScalars);
				// Check if the scalar is externally used as an extra arg.
				if (hasManyUses || ((externallyUsedValues != null) && externallyUsedValues.Contains(scalar)))
				{
					scalarToUses.TryAdd(scalar, mExternalUses.Count);
					mExternalUses.Add(.(scalar, null, entry, entry.FindLaneForValue(scalar)));
					if (hasManyUses)
						mExternalUsesWithNonUsers.Add(scalar);
					continue;
				}
				AddExternalUses(entry, scalar, known, scalarToUses);
			}
		}
	}

	void AddExternalUses(TreeEntry entry, Value scalar, int known, Dictionary<Value, int> scalarToUses)
	{
		var known;
		for (let use in scalar.Uses)
		{
			var user = use.mUser;
			let inst = user as Instruction;
			// Ignore users in the user ignore list.
			if ((inst == null) || IsDeleted(inst) || ((mUserIgnoreList != null) && mUserIgnoreList.Contains(inst)))
				continue;
			// Skip in-tree scalars that become vectors
			let useEntries = GetTreeEntries(user);
			bool isInTree = false;
			for (let useEntry in useEntries)
				isInTree |= !IsRemovedNode(useEntry);
			if (isInTree)
			{
				// Some in-tree scalars will remain as scalar in vectorized instructions. If that is the case, the one in FoundLane will be used.
				bool staysScalar = (scalar.mType.ScalarType.IsPointer && ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))) || (inst.mOpcode == .Call);
				if (staysScalar)
				{
					staysScalar = false;
					for (let useEntry in useEntries)
						staysScalar |= !IsRemovedNode(useEntry) && (useEntry.mState != .ScatterVectorize) &&
							DoesInTreeUserNeedToExtract(scalar, GetRootEntryInstruction(useEntry));
				}
				if (!staysScalar)
					continue;
				user = null;
				if (known >= 0)
				{
					mExternalUses[known].mUser = null;
					break;
				}
			}
			if (scalar.HasNUsesOrMore(cUsesLimit))
				user = null;
			if (!scalarToUses.TryGetValue(scalar, out known))
				scalarToUses[scalar] = known = mExternalUses.Count;
			mExternalUses.Add(.(scalar, user, entry, entry.FindLaneForValue(scalar)));
			mExternalUsesWithNonUsers.Add(scalar);
			if (user == null)
				break;
		}
	}

	/// Iterates over the entry and collects stores that use its scalars, by pointer object.
	void CollectUserStores(TreeEntry entry, List<List<MemoryInst>> result)
	{
		// Upstream goes through a hash map of pointers here; the order only matters for orders that are used equally often.
		let keys = scope List<(BasicBlock block, IRType type, Value pointer)>();
		for (let value in entry.mScalars)
		{
			let lane = @value.Index;
			// Don't iterate over the users of constant data.
			if (!(value is Instruction))
				continue;
			// To save compilation time we don't visit if we have too many users.
			if (value.HasNUsesOrMore(cUsesLimit))
				break;
			// Collect stores per pointer object.
			for (let use in value.Uses)
			{
				// Test whether we can handle the store.
				if (!IsOpcode(use.mUser, .Store))
					continue;
				let store = (MemoryInst)use.mUser;
				let type = store.GetOperand(0).mType;
				// Skip entry if already
				if (!store.IsSimple || !IsValidElementType(type) || IsVectorized(store))
					continue;
				let object = ValueTracking.GetUnderlyingObject(store.Pointer, mOptions.mRecursionMaxDepth);
				int index = 0;
				while ((index < keys.Count) && !((keys[index].block == store.mParent) && (keys[index].type == type) && (keys[index].pointer == object)))
					index++;
				if (index == keys.Count)
				{
					keys.Add((store.mParent, type, object));
					result.Add(new .());
				}
				// For now just keep one store per pointer object per lane.
				// TODO: Extend this to support multiple stores per pointer per lane
				let stores = result[index];
				if (stores.Count > lane)
					continue;
				// If we failed to compare the pointers just abandon this store.
				if (!stores.IsEmpty && !PointersDiff(type, store.Pointer, stores[0].Pointer, true).HasValue)
					continue;
				stores.Add(store);
			}
		}
	}

	/// Checks if the stores can form a vector. If so it returns true and also updates the order.
	bool CanFormVector(List<MemoryInst> stores, List<int32> order)
	{
		// To avoid comparing pointers while sorting we create a list of pairs {offset from first, index} and sort this instead.
		let offsets = scope List<(int offset, int32 index)>();
		let type = stores[0].GetOperand(0).mType;
		for (let store in stores)
			offsets.Add(((@store.Index == 0) ? 0 : PointersDiff(type, stores[0].Pointer, store.Pointer, true).Value, (.)@store.Index));
		UnstableSort.Sort(offsets, scope (a, b) => a.offset <=> b.offset);
		// Check if the stores are consecutive by checking if their difference is 1.
		for (int i = 1; i < offsets.Count; i++)
		{
			if (offsets[i].offset != offsets[i - 1].offset + 1)
				return false;
		}
		// Calculate the shuffle indices according to their offset against the sorted list.
		FillMask(order, stores.Count, 0);
		bool isIdentity = true;
		for (int i < offsets.Count)
		{
			order[offsets[i].index] = (.)i;
			isIdentity &= offsets[i].index == i;
		}
		// Identity order (e.g., {0,1,2,3}) is modeled as an empty one.
		if (isIdentity)
			order.Clear();
		return true;
	}

	/// Returns the orders of external store users of the entry, in which these can form vectors.
	void FindExternalStoreUsersReorderIndices(TreeEntry entry, List<List<int32>> result)
	{
		let stores = scope List<List<MemoryInst>>();
		defer { ClearAndDeleteItems!(stores); }
		CollectUserStores(entry, stores);
		for (let list in stores)
		{
			// If we have fewer stores than lanes, then we can't form a vector.
			if (list.Count != entry.mScalars.Count)
				continue;
			let order = new List<int32>();
			if (CanFormVector(list, order))
				result.Add(order);
			else
				delete order;
		}
	}
}
