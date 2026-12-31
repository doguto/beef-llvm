// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of HoistSpillHelper in llvm/lib/CodeGen/InlineSpiller.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Replaces several stores of the same value to the same slot by fewer ones that are executed less often.
class SpillHoister : ILiveRangeEditOwner
{
	typealias Node = DomTreeNode<MachineBasicBlock>;

	/// The stores of one value.
	class Spills
	{
		public int mSlot;
		public VNInfo mValue;
		public List<MachineInstr> mStores = new .() ~ delete _;
	}

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	TargetInstrInfo mInstrInfo;
	LiveIntervals mIntervals;
	LiveStacks mStacks;
	MachineDominatorTree mDominators;
	VirtRegMap mMap;
	MachineBlockFrequencyInfo mFrequencies;
	InsertPointAnalysis mPoints ~ delete _;
	/// The interval of the register from before splitting, by slot. The register itself may lose its interval.
	Dictionary<int, LiveInterval> mOriginals = new .() ~ DeleteDictionaryAndValues!(_);
	List<Spills> mSpills = new .() ~ DeleteContainerAndItems!(_);
	/// Each value belongs to one slot.
	Dictionary<VNInfo, Spills> mSpillsOfValue = new .() ~ delete _;
	/// All registers that were split from the same one.
	Dictionary<Register, List<Register>> mSiblings = new .() ~ DeleteDictionaryAndValues!(_);

	public this(MachineFunction func, LiveIntervals intervals, LiveStacks stacks, MachineDominatorTree dominators,
		MachineBlockFrequencyInfo frequencies, VirtRegMap map)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mIntervals = intervals;
		mStacks = stacks;
		mDominators = dominators;
		mFrequencies = frequencies;
		mMap = map;
		mPoints = new .(intervals);
	}

	public void Add(MachineInstr store, int slot, Register original)
	{
		if (!mOriginals.TryGetValue(slot, var interval))
		{
			let source = mIntervals[original];
			interval = new LiveInterval(source.mRegister);
			interval.Assign(source, mIntervals.mAlloc);
			mOriginals[slot] = interval;
		}
		let value = interval.GetValue(mIntervals.mIndexes[store].GetRegSlot());
		if (!mSpillsOfValue.TryGetValue(value, var spills))
		{
			spills = new .() { mSlot = slot, mValue = value };
			mSpills.Add(spills);
			mSpillsOfValue[value] = spills;
		}
		if (!spills.mStores.Contains(store))
			spills.mStores.Add(store);
	}

	/// Forgets a store that is about to go away.
	public void Remove(MachineInstr store, int slot)
	{
		if (!mOriginals.TryGetValue(slot, let interval))
			return;
		let value = interval.GetValue(mIntervals.mIndexes[store].GetRegSlot());
		if (!mSpillsOfValue.TryGetValue(value, let spills))
			return;
		let index = spills.mStores.IndexOf(store);
		// The order after this is that of upstream's small sets.
		if (index >= 0)
			spills.mStores.RemoveAtFast(index);
	}

	/// The register that has the value at the end of a block, or none.
	Register GetLiveRegister(LiveInterval original, VNInfo value, MachineBasicBlock block)
	{
		let index = mPoints.GetLast(original, block);
		// The value is defined after the last place for a store.
		if (index < value.mDef)
			return .None;
		if (mSiblings.TryGetValue(original.mRegister, let siblings))
		{
			for (let sibling in siblings)
			{
				if (mIntervals[sibling].GetValue(index) != null)
					return sibling;
			}
		}
		return .None;
	}

	/// Collects stores that others in front of them make unnecessary, and finds the first one in each block.
	void FindRedundant(List<MachineInstr> stores, List<MachineInstr> toRemove, Dictionary<Node, MachineInstr> first)
	{
		for (let store in stores)
		{
			let node = mDominators.GetNode(store.mParent);
			if (!first.TryAdd(node, ?, var known))
			{
				let isLater = mIntervals.mIndexes[store] > mIntervals.mIndexes[*known];
				toRemove.Add(isLater ? store : *known);
				if (!isLater)
					*known = store;
			}
			else
				*known = store;
		}
		for (let store in toRemove)
			stores.RemoveAtFast(stores.IndexOf(store));
	}

	/// Finds the nodes between the definition and the stores from top to bottom.
	void GetOrder(MachineBasicBlock root, List<MachineInstr> stores, List<Node> order, List<MachineInstr> toRemove, Dictionary<Node, Register> kept,
		Dictionary<Node, MachineInstr> first)
	{
		let nodes = scope HashSet<Node>();
		let path = scope List<Node>();
		let end = mDominators.GetNode(root).mIDom;
		for (let store in stores)
		{
			let storeNode = mDominators.GetNode(store.mParent);
			bool isDominated = false;
			for (var node = storeNode; node != end; node = node.mIDom)
			{
				if ((node != storeNode) && first.ContainsKey(node))
				{
					isDominated = true;
					break;
				}
				if (nodes.Contains(node))
					break;
				path.Add(node);
			}
			if (isDominated)
				toRemove.Add(first[storeNode]);
			else
			{
				kept[storeNode] = .None;
				for (let node in path)
					nodes.Add(node);
			}
			path.Clear();
		}
		order.Add(mDominators.GetNode(root));
		for (int i = 0; i < order.Count; i++)
		{
			for (let child in order[i].mChildren)
			{
				if (nodes.Contains(child))
					order.Add(child);
			}
		}
	}

	/// The stores below a node, and how often they are executed.
	class SubTree
	{
		public List<Node> mNodes = new .() ~ delete _;
		public BlockFrequency mCost;
	}

	/// Finds the stores of a value to remove, and the blocks at whose ends new ones are needed.
	void Hoist(LiveInterval original, Spills spills, List<MachineInstr> toRemove, List<(MachineBasicBlock mBlock, Register mRegister)> toInsert)
	{
		let first = scope Dictionary<Node, MachineInstr>();
		let kept = scope Dictionary<Node, Register>();
		let order = scope List<Node>();
		FindRedundant(spills.mStores, toRemove, first);
		GetOrder(mIntervals.mIndexes.GetBlock(spills.mValue.mDef), spills.mStores, order, toRemove, kept, first);
		let subTrees = scope Dictionary<Node, SubTree>();
		defer
		{
			for (let subTree in subTrees.Values)
				delete subTree;
		}
		// From bottom to top. Each node gets what is best for the stores below it.
		for (int i = order.Count - 1; i >= 0; i--)
		{
			let node = order[i];
			let frequency = mFrequencies[node.mBlock];
			let subTree = new SubTree();
			subTrees[node] = subTree;
			if (kept.ContainsKey(node))
			{
				subTree.mNodes.Add(node);
				subTree.mCost = frequency;
				continue;
			}
			for (let child in node.mChildren)
			{
				if (!(subTrees.GetAndRemove(child) case .Ok(let entry)))
					continue;
				subTree.mCost += entry.value.mCost;
				subTree.mNodes.AddRange(entry.value.mNodes);
				delete entry.value;
			}
			if (subTree.mNodes.IsEmpty)
				continue;
			let register = GetLiveRegister(original, spills.mValue, node.mBlock);
			if (!register.IsValid)
				continue;
			// One store in place of several makes the code smaller, so it may cost a little more.
			let margin = (subTree.mNodes.Count > 1) ? BranchProbability.Get(9, 10) : BranchProbability.One;
			if (subTree.mCost <= frequency * margin)
				continue;
			for (let below in subTree.mNodes)
			{
				// This may be one that was not there before.
				if (!kept[below].IsValid)
					toRemove.Add(first[below]);
				kept.Remove(below);
			}
			kept[node] = register;
			subTree.mNodes.Clear();
			subTree.mNodes.Add(node);
			subTree.mCost = frequency;
		}
		for (let node in order)
		{
			if (kept.TryGetValue(node, let register) && register.IsValid)
				toInsert.Add((node.mBlock, register));
		}
	}

	public void HoistAll()
	{
		let newRegisters = scope List<Register>();
		let edit = scope LiveRangeEdit(null, newRegisters, mFunc, mIntervals, mMap, this);
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			let original = mMap.GetSplitFrom(register);
			if (mRegInfo.HasNoDefs(register) || !original.IsValid)
				continue;
			if (!mSiblings.TryGetValue(original, var siblings))
				mSiblings[original] = siblings = new .();
			siblings.Add(register);
		}
		let toRemove = scope List<MachineInstr>();
		let toInsert = scope List<(MachineBasicBlock mBlock, Register mRegister)>();
		for (let spills in mSpills)
		{
			if (spills.mStores.IsEmpty)
				continue;
			let original = mOriginals[spills.mSlot];
			toRemove.Clear();
			toInsert.Clear();
			Hoist(original, spills, toRemove, toInsert);
			// The slot may be in use in more places now.
			let slotInterval = mStacks[spills.mSlot];
			if (!toInsert.IsEmpty || !toRemove.IsEmpty)
				slotInterval.MergeValue(original, spills.mValue, slotInterval.mValues[0]);
			for (let (block, register) in toInsert)
			{
				let before = mPoints.GetLastInstr(original, block);
				let previous = block.GetPrevious(before);
				mInstrInfo.StoreRegToStackSlot(block, before, register, false, spills.mSlot, mRegInfo.GetClass(register), .None);
				mIntervals.InsertRange(block, previous, before);
			}
			for (let store in toRemove)
			{
				store.mDesc = mInstrInfo.Get(TargetOpcode.KILL);
				for (int i = store.NumOperands - 1; i >= 0; i--)
				{
					let operand = ref store[i];
					if (operand.IsReg && operand.IsImplicit && operand.IsDef && !operand.IsDead)
						store.RemoveOperand(i);
				}
			}
			edit.EliminateDeadDefs(toRemove);
		}
	}

	void ILiveRangeEditOwner.WillErase(MachineInstr inst)
	{
	}
	bool ILiveRangeEditOwner.CanEraseRegister(Register register) => true;
	void ILiveRangeEditOwner.WillShrink(Register register)
	{
	}
	void ILiveRangeEditOwner.DidClone(Register register, Register original)
	{
		if (mMap.HasPhysical(original))
			mMap.Assign(register, mMap.GetPhysical(original));
		else
			mMap.AssignStackSlot(register, mMap.GetStackSlot(original));
		mMap.CopyShape(register, original);
	}
}
