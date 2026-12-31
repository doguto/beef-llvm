// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the combination of addressing modes in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

/// Keeps a set of PHINodes in the order of their insertion.
class PhiNodeSet
{
	List<PHINode> mNodes = new .() ~ delete _;
	/// Positions in the list. An element that has been removed stays in the list.
	Dictionary<PHINode, int> mPositions = new .() ~ delete _;
	/// Everything in front of this one has been removed.
	int mFirst = 0;

	public int Count => mPositions.Count;
	public bool IsEmpty => mPositions.IsEmpty;
	public bool Contains(PHINode phi) => mPositions.ContainsKey(phi);

	public bool Add(PHINode phi)
	{
		if (!mPositions.TryAdd(phi, mNodes.Count))
			return false;
		mNodes.Add(phi);
		return true;
	}

	public bool Remove(PHINode phi) => mPositions.Remove(phi);

	public void Clear()
	{
		mNodes.Clear();
		mPositions.Clear();
		mFirst = 0;
	}

	bool IsValid(int position) => mPositions.TryGetValue(mNodes[position], let found) && (found == position);

	/// The first one. There must be one.
	public PHINode Front
	{
		get
		{
			while (!IsValid(mFirst))
				mFirst++;
			return mNodes[mFirst];
		}
	}

	public void CopyTo(List<PHINode> list)
	{
		for (int i = mFirst; i < mNodes.Count; i++)
		{
			if (IsValid(i))
				list.Add(mNodes[i]);
		}
	}
}

/// Keep track of simplification of Phi nodes.
/// Accept the set of all phi nodes and erase phi node from this set
/// if it is simplified.
class SimplificationTracker
{
	Dictionary<Value, Value> mStorage = new .() ~ delete _;
	/// Tracks newly created Phi nodes. The elements are iterated by insertion order.
	public PhiNodeSet mAllPhiNodes = new .() ~ delete _;
	/// Tracks newly created Select nodes.
	HashSet<Instruction> mAllSelectNodes = new .() ~ delete _;

	public Value Get(Value value)
	{
		var value;
		while (mStorage.TryGetValue(value, let next))
			value = next;
		return value;
	}

	public void ReplacePhi(PHINode from, PHINode to)
	{
		var from;
		var to;
		var oldReplacement = Get(from);
		while (oldReplacement != from)
		{
			from = to;
			to = (PHINode)oldReplacement;
			oldReplacement = Get(from);
		}
		mStorage.TryAdd(from, to);
		from.ReplaceAllUsesWith(to);
		mAllPhiNodes.Remove(from);
		from.EraseFromParent();
	}

	public void InsertNewPhi(PHINode phi) => mAllPhiNodes.Add(phi);
	public void InsertNewSelect(Instruction select) => mAllSelectNodes.Add(select);

	public void DestroyNewNodes(IRType commonType)
	{
		// For safe erasing, replace the uses with dummy value first.
		let dummy = PoisonValue.Get(commonType);
		for (let phi in mAllPhiNodes.CopyTo(.. scope .()))
		{
			phi.ReplaceAllUsesWith(dummy);
			phi.EraseFromParent();
		}
		mAllPhiNodes.Clear();
		for (let select in mAllSelectNodes)
		{
			select.ReplaceAllUsesWith(dummy);
			select.EraseFromParent();
		}
		mAllSelectNodes.Clear();
	}
}

/// A helper class for combining addressing modes.
class AddressingModeCombiner
{
	struct PHIPair : IHashable, this(PHINode mFirst, PHINode mSecond)
	{
		public int GetHashCode() => HashCode.Mix((int)Internal.UnsafeCastToPtr(mFirst), (int)Internal.UnsafeCastToPtr(mSecond));
	}

	/// The addressing modes we've collected.
	List<SinkAddrMode> mAddrModes = new .() ~ delete _;
	/// The field in which the AddrModes differ, when we have more than one.
	SinkAddrMode.Field mDifferentField = .None;
	/// Are the AddrModes that we have all just equal to their original values?
	bool mAllAddrModesTrivial = true;
	/// Common Type for all different fields in addressing modes.
	IRType mCommonType;
	DataLayout mDL;
	/// Original Address.
	Value mOriginal;
	/// Common value among addresses
	Value mCommonValue;

	public this(DataLayout layout, Value originalValue)
	{
		mDL = layout;
		mOriginal = originalValue;
	}

	/// A common value that we inserted and nobody uses goes away.
	public ~this()
	{
		if ((mCommonValue != null) && !mCommonValue.HasUses)
		{
			if (let inst = mCommonValue as Instruction)
				inst.EraseFromParent();
		}
	}

	/// Get the combined AddrMode
	public SinkAddrMode AddrMode => mAddrModes[0];

	/// Add a new AddrMode if it's compatible with the AddrModes we already
	/// have.
	/// \return True iff we succeeded in doing so.
	public bool AddNewAddrMode(SinkAddrMode newAddrMode)
	{
		// Take note of if we have any non-trivial AddrModes, as we need to detect
		// when all AddrModes are trivial as then we would introduce a phi or select
		// which just duplicates what's already there.
		mAllAddrModesTrivial = mAllAddrModesTrivial && newAddrMode.IsTrivial;
		// If this is the first addrmode then everything is fine.
		if (mAddrModes.IsEmpty)
		{
			mAddrModes.Add(newAddrMode);
			return true;
		}
		// Figure out how different this is from the other address modes, which we
		// can do just by comparing against the first one given that we only care
		// about the cumulative difference.
		let thisDifferentField = mAddrModes[0].Compare(newAddrMode);
		if (mDifferentField == .None)
			mDifferentField = thisDifferentField;
		else if (mDifferentField != thisDifferentField)
			mDifferentField = .Multiple;
		// If NewAddrMode differs in more than one dimension we cannot handle it.
		var canHandle = mDifferentField != .Multiple;
		// If Scale Field is different then we reject.
		canHandle = canHandle && (mDifferentField != .Scale);
		// We also must reject the case when base offset is different and
		// scale reg is not null, we cannot handle this case due to merge of
		// different offsets will be used as ScaleReg.
		canHandle = canHandle && ((mDifferentField != .BaseOffs) || (newAddrMode.mScaledReg == null));
		// We also must reject the case when GV is different and BaseReg installed
		// due to we want to use base reg as a merge of GV values.
		canHandle = canHandle && ((mDifferentField != .BaseGV) || !newAddrMode.mHasBaseReg);
		// Even if NewAddMode is the same we still need to collect it due to
		// original value is different. And later we will need all original values
		// as anchors during finding the common Phi node.
		if (canHandle)
			mAddrModes.Add(newAddrMode);
		else
			mAddrModes.Clear();
		return canHandle;
	}

	/// Combine the addressing modes we've collected into a single
	/// addressing mode.
	/// \return True iff we successfully combined them or we only had one so
	/// didn't need to combine them anyway.
	public bool CombineAddrModes()
	{
		// If we have no AddrModes then they can't be combined.
		if (mAddrModes.Count == 0)
			return false;
		// A single AddrMode can trivially be combined.
		if ((mAddrModes.Count == 1) || (mDifferentField == .None))
			return true;
		// If the AddrModes we collected are all just equal to the value they are
		// derived from then combining them wouldn't do anything useful.
		if (mAllAddrModesTrivial)
			return false;
		// Scales that differ cannot get here.
		// Build a map between <original value, basic block where we saw it> to
		// value of base register.
		// Bail out if there is no common type.
		let map = scope Dictionary<Value, Value>();
		if (!InitializeMap(map))
			return false;
		mCommonValue = FindCommon(map);
		if (mCommonValue != null)
			mAddrModes[0].SetCombinedField(mDifferentField, mCommonValue, mAddrModes);
		return mCommonValue != null;
	}

	/// Initialize Map with anchor values. For address seen
	/// we set the value of different field saw in this address.
	/// At the same time we find a common type for different field we will
	/// use to create new Phi/Select nodes. Keep it in CommonType field.
	/// Return false if there is no common type found.
	bool InitializeMap(Dictionary<Value, Value> map)
	{
		// Keep track of keys where the value is null. We will need to replace it
		// with constant null when we know the common type.
		let nullValue = scope List<Value>();
		let intPtrTy = mDL.GetIntPtrType(mAddrModes[0].mOriginalValue.mType);
		for (let am in mAddrModes)
		{
			let dv = am.GetFieldAsValue(mDifferentField, intPtrTy);
			if (dv != null)
			{
				let type = dv.mType;
				if ((mCommonType != null) && (mCommonType != type))
					return false;
				mCommonType = type;
				map[am.mOriginalValue] = dv;
			}
			else
				nullValue.Add(am.mOriginalValue);
		}
		for (let v in nullValue)
			map[v] = Constant.NullValue(mCommonType);
		return true;
	}

	/// We have mapping between value A and other value B where B was a field in
	/// addressing mode represented by A. Also we have an original value C
	/// representing an address we start with. Traversing from C through phi and
	/// selects we ended up with A's in a map. This utility function tries to find
	/// a value V which is a field in addressing mode C and traversing through phi
	/// nodes and selects we will end up in corresponded values B in a map.
	/// The utility will create a new Phi/Selects if needed.
	/// The simple example looks as follows:
	/// BB1:
	///   p1 = b1 + 40
	///   br cond BB2, BB3
	/// BB2:
	///   p2 = b2 + 40
	///   br BB3
	/// BB3:
	///   p = phi [p1, BB1], [p2, BB2]
	///   v = load p
	/// Map is
	///   p1 -> b1
	///   p2 -> b2
	/// Request is
	///   p -> ?
	/// The function tries to find or build phi [b1, BB1], [b2, BB2] in BB3.
	Value FindCommon(Dictionary<Value, Value> map)
	{
		// Tracks the simplification of newly created phi nodes. The reason we use
		// this mapping is because we will add new created Phi nodes in AddrToBase.
		// Simplification of Phi nodes is recursive, so some Phi node may
		// be simplified after we added it to AddrToBase. In reality this
		// simplification is possible only if original phi/selects were not
		// simplified yet.
		// Using this mapping we can find the current value in AddrToBase.
		let st = scope SimplificationTracker();
		// First step, DFS to create PHI nodes for all intermediate blocks.
		// Also fill traverse order for the second step.
		let traverseOrder = scope List<Value>();
		InsertPlaceholders(map, traverseOrder, st);
		// Second Step, fill new nodes by merged values and simplify if possible.
		FillPlaceholders(map, traverseOrder, st);
		// Now we'd like to match New Phi nodes to existed ones.
		if (!MatchPhiSet(st))
		{
			st.DestroyNewNodes(mCommonType);
			return null;
		}
		return st.Get(map[mOriginal]);
	}

	/// Try to match PHI node to Candidate.
	/// Matcher tracks the matched Phi nodes.
	bool MatchPhiNode(PHINode phi, PHINode candidate, SetVector<PHIPair> matcher, PhiNodeSet phiNodesToMatch)
	{
		let workList = scope List<PHIPair>();
		matcher.Add(.(phi, candidate));
		let matchedPHIs = scope HashSet<PHINode>();
		matchedPHIs.Add(phi);
		workList.Add(.(phi, candidate));
		let visited = scope HashSet<PHIPair>();
		while (!workList.IsEmpty)
		{
			let item = workList.PopBack();
			if (!visited.Add(item))
				continue;
			// We iterate over all incoming values to Phi to compare them.
			// If values are different and both of them Phi and the first one is a
			// Phi we added (subject to match) and both of them is in the same basic
			// block then we can match our pair if values match. So we state that
			// these values match and add it to work list to verify that.
			for (let b in item.mFirst.IncomingBlocks)
			{
				let firstValue = item.mFirst.GetValueFor(b);
				let secondValue = item.mSecond.GetValueFor(b);
				if (firstValue == secondValue)
					continue;
				let firstPhi = firstValue as PHINode;
				let secondPhi = secondValue as PHINode;
				// One of them is not Phi or
				// The first one is not Phi node from the set we'd like to match or
				// Phi nodes from different basic blocks then
				// we will not be able to match.
				if ((firstPhi == null) || (secondPhi == null) || !phiNodesToMatch.Contains(firstPhi) || (firstPhi.mParent != secondPhi.mParent))
					return false;
				// If we already matched them then continue.
				if (matcher.Contains(.(firstPhi, secondPhi)))
					continue;
				// So the values are different and does not match. So we need them to
				// match. (But we register no more than one match per PHI node, so that
				// we won't later try to replace them twice.)
				if (matchedPHIs.Add(firstPhi))
					matcher.Add(.(firstPhi, secondPhi));
				// But me must check it.
				workList.Add(.(firstPhi, secondPhi));
			}
		}
		return true;
	}

	/// For the given set of PHI nodes (in the SimplificationTracker) try
	/// to find their equivalents.
	/// Returns false if this matching fails.
	bool MatchPhiSet(SimplificationTracker st)
	{
		// Matched and PhiNodesToMatch iterate their elements in a deterministic
		// order, so the replacements (ReplacePhi) are also done in a deterministic
		// order.
		let matched = scope SetVector<PHIPair>();
		let willNotMatch = scope HashSet<PHINode>();
		let phiNodesToMatch = st.mAllPhiNodes;
		while (!phiNodesToMatch.IsEmpty)
		{
			let phi = phiNodesToMatch.Front;
			// Add us, if no Phi nodes in the basic block we do not match.
			willNotMatch.Clear();
			willNotMatch.Add(phi);
			// Traverse all Phis until we found equivalent or fail to do that.
			var isMatched = false;
			for (let p in phi.mParent.Phis)
			{
				// Skip new Phi nodes.
				if (phiNodesToMatch.Contains(p))
					continue;
				isMatched = MatchPhiNode(phi, p, matched, phiNodesToMatch);
				if (isMatched)
					break;
				// If it does not match, collect all Phi nodes from matcher.
				// if we end up with no match, them all these Phi nodes will not match
				// later.
								matched.Clear();
			}
			if (isMatched)
			{
				// Replace all matched values and erase them.
				for (let mv in matched)
					st.ReplacePhi(mv.mFirst, mv.mSecond);
				matched.Clear();
				continue;
			}
			// We are not allowed to create new nodes, so bail out.
			return false;
		}
		return true;
	}

	/// Fill the placeholders with values from predecessors and simplify them.
	void FillPlaceholders(Dictionary<Value, Value> map, List<Value> traverseOrder, SimplificationTracker st)
	{
		while (!traverseOrder.IsEmpty)
		{
			let current = traverseOrder.PopBack();
			let v = map[current];
			let select = AsSelectInst(v);
			if (select != null)
			{
				// CurrentValue also must be Select.
				let currentSelect = (Instruction)current;
				let trueValue = currentSelect.GetOperand(1);
				select.SetOperand(1, st.Get(map[trueValue]));
				let falseValue = currentSelect.GetOperand(2);
				select.SetOperand(2, st.Get(map[falseValue]));
			}
			else
			{
				// Must be a Phi node then.
				let phi = (PHINode)v;
				// Fill the Phi node with values from predecessors.
				for (let b in phi.mParent.GetPredecessors(.. scope .()))
				{
					let pv = ((PHINode)current).GetValueFor(b);
					phi.AddIncoming(st.Get(map[pv]), b);
				}
			}
		}
	}

	/// Starting from original value recursively iterates over def-use chain up to
	/// known ending values represented in a map. For each traversed phi/select
	/// inserts a placeholder Phi or Select.
	/// Reports all new created Phi/Select nodes by adding them to set.
	/// Also reports and order in what values have been traversed.
	void InsertPlaceholders(Dictionary<Value, Value> map, List<Value> traverseOrder, SimplificationTracker st)
	{
		let worklist = scope List<Value>();
		let dummy = PoisonValue.Get(mCommonType);
		worklist.Add(mOriginal);
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			// if it is already visited or it is an ending value then skip it.
			if (map.ContainsKey(current))
				continue;
			traverseOrder.Add(current);
			// CurrentValue must be a Phi node or select. All others must be covered
			// by anchors.
			let currentSelect = AsSelectInst(current);
			if (currentSelect != null)
			{
				// Is it OK to get metadata from OrigSelect?!
				// Create a Select placeholder with dummy value.
				let select = Instruction.CreateSelect(currentSelect.GetOperand(0), dummy, dummy, currentSelect.Name, currentSelect, currentSelect);
				map[current] = select;
				st.InsertNewSelect(select);
				// We are interested in True and False values.
				worklist.Add(currentSelect.GetOperand(1));
				worklist.Add(currentSelect.GetOperand(2));
			}
			else
			{
				// It must be a Phi node then.
				let currentPhi = (PHINode)current;
				let phi = PHINode.Create(mCommonType);
				phi.InsertBefore(currentPhi);
				phi.SetName("sunk_phi");
				map[current] = phi;
				st.InsertNewPhi(phi);
				for (let value in currentPhi.IncomingValues)
					worklist.Add(value);
			}
		}
	}
}
