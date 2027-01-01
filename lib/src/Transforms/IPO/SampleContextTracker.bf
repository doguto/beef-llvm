// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SampleContextTracker.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.ProfileData;

namespace BeefLLVM.Transforms.IPO;

/// A function that was called, or inlined, at a place in the function above
class ContextTrieNode
{
	/// By a hash of the place and the name
	public SortedMap<uint64, ContextTrieNode> mChildren = new .() ~ delete _;
	public ContextTrieNode mParent;
	public FunctionId mFunc;
	/// Null if the profile does not have this context itself
	public FunctionSamples mSamples;
	public LineLocation mCallsite;

	public ~this()
	{
		for (let child in mChildren)
			delete child.value;
	}

	static uint64 GetHash(LineLocation callsite, FunctionId func) => SampleContextFrame(func, callsite).Hash;

	/// The child with the most samples if there is no name
	public ContextTrieNode GetChild(LineLocation callsite, FunctionId func)
	{
		if (!func.IsEmpty)
			return mChildren.Get(GetHash(callsite, func));
		ContextTrieNode hottest = null;
		uint64 max = 0;
		for (let child in mChildren)
		{
			let node = child.value;
			if ((node.mCallsite == callsite) && (node.mSamples != null) && (node.mSamples.mTotalSamples > max))
			{
				hottest = node;
				max = node.mSamples.mTotalSamples;
			}
		}
		return hottest;
	}

	public ContextTrieNode GetOrCreateChild(LineLocation callsite, FunctionId func)
	{
		if (mChildren.TryAdd(GetHash(callsite, func), let child))
			*child = new .() { mParent = this, mFunc = func, mCallsite = callsite };
		return *child;
	}

	/// Takes over a node that was unlinked from its parent.
	public void Adopt(ContextTrieNode node, LineLocation callsite)
	{
		if (!mChildren.TryAdd(GetHash(callsite, node.mFunc), let child))
			Runtime.FatalError("two contexts of a profile have the same hash");
		*child = node;
		node.mParent = this;
		node.mCallsite = callsite;
	}

	/// The node is not deleted.
	public void Unlink(ContextTrieNode child) { mChildren.Remove(GetHash(child.mCallsite, child.mFunc)); }
}

/// The contexts of a profile as a tree. Contexts of calls that were not inlined are merged into those of the functions alone.
class SampleContextTracker
{
	public ContextTrieNode mRoot = new .() ~ delete _;
	Dictionary<FunctionSamples, ContextTrieNode> mNodes = new .() ~ delete _;
	/// Every context of a function, by the hash of the name
	Dictionary<uint64, List<FunctionSamples>> mContexts = new .() ~ DeleteDictionaryAndValues!(_);

	public this(SampleProfileMap profiles)
	{
		for (let entry in profiles)
		{
			var node = mRoot;
			var callsite = LineLocation(0, 0);
			for (let frame in entry.value.mContext.mFrames)
			{
				node = node.GetOrCreateChild(callsite, frame.mFunc);
				callsite = frame.mLocation;
			}
			node.mSamples = entry.value;
		}
		let queue = scope List<ContextTrieNode>() { mRoot };
		for (int i = 0; i < queue.Count; i++)
		{
			let node = queue[i];
			if (node.mSamples != null)
			{
				node.mSamples.mContext.mState |= .Raw;
				mNodes[node.mSamples] = node;
				if (mContexts.TryAdd(node.mFunc.Hash, ?, let contexts))
					*contexts = new .();
				(*contexts).Add(node.mSamples);
			}
			for (let child in node.mChildren)
				queue.Add(child.value);
		}
	}

	public ContextTrieNode GetNode(FunctionSamples samples) => mNodes.TryGetValue(samples, let node) ? node : null;

	static ContextTrieNode GetTopLevel(ContextTrieNode root, FunctionId func) => root.GetChild(.(0, 0), func);

	ContextTrieNode GetNode(MDNode location)
	{
		let stack = scope List<(LineLocation callsite, FunctionId func)>();
		var previous = location;
		for (var site = location.GetNode("inlinedAt"); site != null; site = site.GetNode("inlinedAt"))
		{
			stack.Add((FunctionSamples.GetCallsite(site), FunctionSamples.GetRepresentation(PseudoProbe.GetFunctionName(previous))));
			previous = site;
		}
		stack.Add((.(0, 0), FunctionSamples.GetRepresentation(PseudoProbe.GetFunctionName(previous))));
		var node = mRoot;
		for (int i = stack.Count - 1; (i >= 0) && (node != null); i--)
			node = node.GetChild(stack[i].callsite, stack[i].func);
		return node;
	}

	/// Those of the function that a call is known to call, or the hottest ones for an empty name
	public FunctionSamples GetCalleeSamples(CallBase call, StringView calleeName)
	{
		let location = call.DebugLoc;
		if (location == null)
			return null;
		let name = FunctionSamples.GetRepresentation(FunctionSamples.GetCanonicalName(calleeName));
		return GetNode(location)?.GetChild(FunctionSamples.GetCallsite(location), name)?.mSamples;
	}

	public void GetIndirectCalleeSamples(MDNode location, List<FunctionSamples> result)
	{
		let caller = GetNode(location);
		if (caller == null)
			return;
		let callsite = FunctionSamples.GetCallsite(location);
		for (let child in caller.mChildren)
		{
			if ((child.value.mCallsite == callsite) && (child.value.mSamples != null))
				result.Add(child.value.mSamples);
		}
	}

	/// Those of the function, inlined or not, that the location is in
	public FunctionSamples GetSamples(MDNode location)
	{
		let node = GetNode(location);
		if (node == null)
			return null;
		if ((node.mSamples != null) && (node.mParent != mRoot))
			node.mSamples.mContext.mState |= .Inlined;
		return node.mSamples;
	}

	/// Those outside of other functions, with all contexts that were not inlined. Upstream does this once callers are done.
	public FunctionSamples GetBaseSamples(IRFunction func)
	{
		let name = FunctionSamples.GetRepresentation(FunctionSamples.GetCanonicalName(func));
		var node = GetTopLevel(mRoot, name);
		if (mContexts.TryGetValue(name.Hash, let contexts))
		{
			for (let samples in contexts)
			{
				if (samples.mContext.HasState(.Inlined) || samples.mContext.HasState(.Merged))
					continue;
				let from = mNodes[samples];
				if (from != node)
					node = Promote(from, mRoot, true);
			}
		}
		return node?.mSamples;
	}

	public void MarkInlined(FunctionSamples samples) { samples.mContext.mState |= .Inlined; }

	/// Merges a tree into that of the same function below another parent.
	ContextTrieNode Promote(ContextTrieNode from, ContextTrieNode parent, bool isTop)
	{
		let callsite = (parent == mRoot) ? LineLocation(0, 0) : from.mCallsite;
		let target = parent.GetChild(callsite, from.mFunc);
		if (isTop)
			from.mParent.Unlink(from);
		if (target == null)
		{
			parent.Adopt(from, callsite);
			let queue = scope List<ContextTrieNode>() { from };
			for (int i = 0; i < queue.Count; i++)
			{
				if (queue[i].mSamples != null)
					queue[i].mSamples.mContext.mState |= .Synthetic;
				for (let child in queue[i].mChildren)
					queue.Add(child.value);
			}
			return from;
		}
		let samples = from.mSamples;
		if ((samples != null) && (target.mSamples != null))
		{
			target.mSamples.Merge(samples);
			target.mSamples.mContext.mState |= .Synthetic;
			samples.mContext.mState |= .Merged;
			if (samples.mContext.HasAttribute(.ShouldBeInlined))
				target.mSamples.mContext.mAttributes |= .ShouldBeInlined;
		}
		else if (samples != null)
		{
			target.mSamples = samples;
			mNodes[samples] = target;
			samples.mContext.mState |= .Synthetic;
		}
		let children = scope List<ContextTrieNode>();
		for (let child in from.mChildren)
			children.Add(child.value);
		from.mChildren.Clear();
		for (let child in children)
			Promote(child, target, false);
		delete from;
		return target;
	}
}
