// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LexicalScopes.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// A scope or variable with the location it was inlined at, or null.
struct InlinedEntity : IHashable
{
	public MDNode mNode;
	public MDNode mInlinedAt;

	public this(MDNode node, MDNode inlinedAt)
	{
		mNode = node;
		mInlinedAt = inlinedAt;
	}

	public int GetHashCode() => (int)mNode.mId &* 31 &+ ((mInlinedAt != null) ? (int)mInlinedAt.mId : 0);
	public static bool operator==(Self a, Self b) => (a.mNode == b.mNode) && (a.mInlinedAt == b.mInlinedAt);
}

/// A subprogram or block, with the instructions that belong to it.
class LexicalScope
{
	public struct InsnRange
	{
		public MachineInstr mFirst;
		public MachineInstr mLast;

		public this(MachineInstr first, MachineInstr last)
		{
			mFirst = first;
			mLast = last;
		}
	}

	public readonly LexicalScope mParent;
	/// Never a DILexicalBlockFile.
	public readonly MDNode mNode;
	/// Null if the scope is not inlined.
	public readonly MDNode mInlinedAt;
	/// Whether this stands for all inlined copies.
	public readonly bool mIsAbstract;
	public List<LexicalScope> mChildren = new .() ~ delete _;
	public List<InsnRange> mRanges = new .() ~ delete _;
	MachineInstr mFirst;
	MachineInstr mLast;
	// The nesting of scopes
	public int mDFSIn;
	public int mDFSOut;

	public this(LexicalScope parent, MDNode node, MDNode inlinedAt, bool isAbstract)
	{
		mParent = parent;
		mNode = node;
		mInlinedAt = inlinedAt;
		mIsAbstract = isAbstract;
		if (parent != null)
			parent.mChildren.Add(this);
	}

	public void OpenRange(MachineInstr inst)
	{
		for (var current = this; current != null; current = current.mParent)
		{
			if (current.mFirst == null)
				current.mFirst = inst;
		}
	}

	public void ExtendRange(MachineInstr inst)
	{
		for (var current = this; current != null; current = current.mParent)
			current.mLast = inst;
	}

	/// Ends the ranges of this scope and of those around it that do not contain next.
	public void CloseRange(LexicalScope next = null)
	{
		for (var current = this; current != null; current = current.mParent)
		{
			if ((current != this) && (next != null) && current.Dominates(next))
				return;
			current.mRanges.Add(.(current.mFirst, current.mLast));
			current.mFirst = null;
			current.mLast = null;
		}
	}

	public bool Dominates(LexicalScope other) => (other == this) || ((mDFSIn < other.mDFSIn) && (mDFSOut > other.mDFSOut));
}

/// The scopes of a function, found by the locations of its instructions.
class LexicalScopes
{
	MachineFunction mFunc;
	Dictionary<MDNode, IRFunction> mFunctions = new .() ~ delete _;
	List<LexicalScope> mAll = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<MDNode, LexicalScope> mRegular = new .() ~ delete _;
	Dictionary<InlinedEntity, LexicalScope> mInlined = new .() ~ delete _;
	Dictionary<MDNode, LexicalScope> mAbstract = new .() ~ delete _;
	/// Those of subprograms.
	public List<LexicalScope> mAbstractScopes = new .() ~ delete _;
	/// Null if the function has none.
	public LexicalScope mFunctionScope;
	Dictionary<MDNode, HashSet<MachineBasicBlock>> mDominatedBlocks = new .() ~ DeleteDictionaryAndValues!(_);

	static bool IsSkipped(MDNode unit) => unit.GetUInt("emissionKind") == 0;

	public bool IsEmpty => mFunctionScope == null;

	public void Initialize(Module module)
	{
		mFunctions.Clear();
		Reset();
		for (let func in module.mFunctions)
		{
			let subprogram = func.Subprogram;
			if ((subprogram != null) && ((subprogram.GetNode("unit") == null) || !IsSkipped(subprogram.GetNode("unit"))))
				mFunctions[subprogram] = func;
		}
	}

	public void Reset()
	{
		mFunc = null;
		mFunctionScope = null;
		mRegular.Clear();
		mInlined.Clear();
		mAbstract.Clear();
		mAbstractScopes.Clear();
		ClearAndDeleteItems!(mAll);
		for (let blocks in mDominatedBlocks.Values)
			delete blocks;
		mDominatedBlocks.Clear();
	}

	public void ScanFunction(MachineFunction func)
	{
		Reset();
		if (IsSkipped(func.mSource.Subprogram.GetNode("unit")))
			return;
		mFunc = func;
		let ranges = scope List<LexicalScope.InsnRange>();
		let scopes = scope List<LexicalScope>();
		ExtractScopes(ranges, scopes);
		if (mFunctionScope == null)
			return;
		NumberScopes();
		LexicalScope previous = null;
		for (let range in ranges)
		{
			let current = scopes[@range.Index];
			if ((previous != null) && !previous.Dominates(current))
				previous.CloseRange(current);
			current.OpenRange(range.mFirst);
			current.ExtendRange(range.mLast);
			previous = current;
		}
		if (previous != null)
			previous.CloseRange();
	}

	/// Finds the ranges of instructions with one location, and their scopes.
	void ExtractScopes(List<LexicalScope.InsnRange> ranges, List<LexicalScope> scopes)
	{
		for (let block in mFunc.Blocks)
		{
			MachineInstr first = null;
			MachineInstr previous = null;
			MDNode location = null;
			for (let inst in block.Instructions)
			{
				if (inst.IsMetaInstruction)
					continue;
				if ((inst.mDebugLoc != null) && (inst.mDebugLoc != location))
				{
					if (first != null)
					{
						ranges.Add(.(first, previous));
						scopes.Add(GetOrCreateScope(location));
					}
					first = inst;
					location = inst.mDebugLoc;
				}
				previous = inst;
			}
			if (first != null)
			{
				ranges.Add(.(first, previous));
				scopes.Add(GetOrCreateScope(location));
			}
		}
	}

	LexicalScope Create(LexicalScope parent, MDNode node, MDNode inlinedAt, bool isAbstract)
	{
		let result = new LexicalScope(parent, node, inlinedAt, isAbstract);
		mAll.Add(result);
		return result;
	}

	LexicalScope GetOrCreateScope(MDNode location) => GetOrCreateScope(location.ScopeNode, location.GetNode("inlinedAt"));

	LexicalScope GetOrCreateScope(MDNode node, MDNode inlinedAt)
	{
		if (inlinedAt == null)
			return GetOrCreateRegularScope(node);
		// What comes from a unit without debug information belongs to the caller.
		if (IsSkipped(node.Subprogram.GetNode("unit")))
			return GetOrCreateScope(inlinedAt);
		GetOrCreateAbstractScope(node);
		return GetOrCreateInlinedScope(node, inlinedAt);
	}

	LexicalScope GetOrCreateRegularScope(MDNode scopeNode)
	{
		let node = scopeNode.NonLexicalBlockFileScope;
		if (mRegular.TryGetValue(node, let known))
			return known;
		let parent = node.Is("DILexicalBlock") ? GetOrCreateRegularScope(node.ScopeNode) : null;
		let result = Create(parent, node, null, false);
		mRegular[node] = result;
		if (parent == null)
		{
			if (mFunctionScope != null)
				Runtime.FatalError(scope $"function {mFunc.mSource.mName} has locations of more than one subprogram");
			mFunctionScope = result;
		}
		return result;
	}

	LexicalScope GetOrCreateInlinedScope(MDNode scopeNode, MDNode inlinedAt)
	{
		let node = scopeNode.NonLexicalBlockFileScope;
		let key = InlinedEntity(node, inlinedAt);
		if (mInlined.TryGetValue(key, let known))
			return known;
		let parent = node.Is("DILexicalBlock") ? GetOrCreateInlinedScope(node.ScopeNode, inlinedAt) : GetOrCreateScope(inlinedAt);
		let result = Create(parent, node, inlinedAt, false);
		mInlined[key] = result;
		return result;
	}

	public LexicalScope GetOrCreateAbstractScope(MDNode scopeNode)
	{
		let node = scopeNode.NonLexicalBlockFileScope;
		if (mAbstract.TryGetValue(node, let known))
			return known;
		let parent = node.Is("DILexicalBlock") ? GetOrCreateAbstractScope(node.ScopeNode) : null;
		let result = Create(parent, node, null, true);
		mAbstract[node] = result;
		if (node.Is("DISubprogram"))
			mAbstractScopes.Add(result);
		return result;
	}

	void NumberScopes()
	{
		let stack = scope List<(LexicalScope mScope, int mNext)>();
		stack.Add((mFunctionScope, 0));
		int counter = 0;
		while (!stack.IsEmpty)
		{
			let (current, next) = stack.Back;
			if (next < current.mChildren.Count)
			{
				stack[stack.Count - 1].mNext++;
				let child = current.mChildren[next];
				child.mDFSIn = ++counter;
				stack.Add((child, 0));
			}
			else
			{
				stack.PopBack();
				current.mDFSOut = ++counter;
			}
		}
	}

	/// The scope of a location, or null if no instruction has it.
	public LexicalScope FindScope(MDNode location)
	{
		let node = location.ScopeNode?.NonLexicalBlockFileScope;
		if (node == null)
			return null;
		let inlinedAt = location.GetNode("inlinedAt");
		return (inlinedAt != null) ? FindInlinedScope(node, inlinedAt) : FindRegularScope(node);
	}

	public LexicalScope FindRegularScope(MDNode node) => mRegular.TryGetValue(node, let result) ? result : null;
	public LexicalScope FindAbstractScope(MDNode node) => mAbstract.TryGetValue(node, let result) ? result : null;
	public LexicalScope FindInlinedScope(MDNode node, MDNode inlinedAt) => mInlined.TryGetValue(.(node, inlinedAt), let result) ? result : null;
	/// The function that a subprogram describes, or null.
	public IRFunction GetFunction(MDNode subprogram) => mFunctions.TryGetValue(subprogram, let func) ? func : null;

	/// The blocks with instructions in the scope of a location.
	public void GetBlocks(MDNode location, HashSet<MachineBasicBlock> blocks)
	{
		blocks.Clear();
		let current = GetOrCreateScope(location);
		if (current == mFunctionScope)
		{
			for (let block in mFunc.Blocks)
				blocks.Add(block);
			return;
		}
		for (let range in current.mRanges)
		{
			// The blocks between, in the order of the function
			bool isInside = false;
			for (let block in mFunc.Blocks)
			{
				isInside |= block == range.mFirst.mParent;
				if (isInside)
					blocks.Add(block);
				if (block == range.mLast.mParent)
					break;
			}
		}
	}

	/// Whether the scope of a location has instructions in the block.
	public bool Dominates(MDNode location, MachineBasicBlock block)
	{
		if (GetOrCreateScope(location) == mFunctionScope)
			return true;
		if (!mDominatedBlocks.TryGetValue(location, var blocks))
		{
			blocks = new .();
			GetBlocks(location, blocks);
			mDominatedBlocks[location] = blocks;
		}
		return blocks.Contains(block);
	}
}
