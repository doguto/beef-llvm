// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/SuffixTree.cpp and SuffixTreeNode.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;

namespace BeefLLVM.Support;

/// All suffixes of a list of numbers, to find what it contains several times. Made in linear time with Ukkonen's algorithm.
class SuffixTree
{
	class Node
	{
		public bool mIsLeaf;
		/// The part of the numbers between the parent and this. The end of leaves is that of all numbers so far.
		public int mStart, mEnd;
		/// From the root to the end of this.
		public int mLength;
		/// The leaves below this, as a range of mLeaves.
		public int mFirstLeaf, mLastLeaf;
		/// For leaves: where the suffix starts.
		public int mSuffix;
		/// Of inner nodes: the one for the same numbers without the first.
		public Node mLink;
		public DenseUIntMap<Node> mChildren ~ delete _;
	}

	public struct Substring
	{
		public int mLength;
		/// Where it starts.
		public Span<int> mStarts;
	}

	readonly List<uint32> mNumbers;
	readonly bool mUsesDescendants;
	readonly List<Node> mNodes = new .() ~ DeleteContainerAndItems!(_);
	List<Node> mLeaves = new .() ~ delete _;
	Node mRoot;
	int mLeafEnd = -1;

	// Where the next number is added: a node, and the edge for the number at an index with how many numbers of it are done.
	Node mActive;
	int mActiveIndex, mActiveLength;

	/// numbers must stay and end with one that occurs nowhere else. With usesDescendants, substrings are also found where longer ones are repeated.
	public this(List<uint32> numbers, bool usesDescendants)
	{
		mNumbers = numbers;
		mUsesDescendants = usesDescendants;
		mRoot = AddNode(null, 0, -1, 0);
		mActive = mRoot;
		int count = 0;
		for (int end < numbers.Count)
		{
			mLeafEnd = end;
			count = Extend(end, count + 1);
		}
		SetSuffixes();
		if (usesDescendants)
			SetLeaves();
	}

	Node AddNode(Node parent, int start, int end, uint32 edge, bool isLeaf = false)
	{
		let node = new Node() { mStart = start, mEnd = end, mIsLeaf = isLeaf, mLink = mRoot };
		if (!isLeaf)
			node.mChildren = new .();
		mNodes.Add(node);
		if (parent != null)
			parent.mChildren.Set(edge, node);
		return node;
	}

	int GetCount(Node node) => (node == mRoot) ? 0 : (node.mIsLeaf ? mLeafEnd : node.mEnd) - node.mStart + 1;

	/// Adds the number at the end to the suffixes. count is how many suffixes still need changes. Returns how many need them later.
	int Extend(int end, int suffixes)
	{
		var count = suffixes;
		Node needsLink = null;
		while (count > 0)
		{
			if (mActiveLength == 0)
				mActiveIndex = end;
			let first = mNumbers[mActiveIndex];
			if (!mActive.mChildren.TryGetValue(first, let next))
			{
				AddNode(mActive, end, 0, first, true);
				if (needsLink != null)
					needsLink.mLink = mActive;
				needsLink = null;
			}
			else
			{
				let length = GetCount(next);
				if (mActiveLength >= length)
				{
					mActiveIndex += length;
					mActiveLength -= length;
					mActive = next;
					continue;
				}
				let last = mNumbers[end];
				if (mNumbers[next.mStart + mActiveLength] == last)
				{
					// The suffix is there already.
					if ((needsLink != null) && (mActive != mRoot))
						needsLink.mLink = mActive;
					mActiveLength++;
					break;
				}
				let split = AddNode(mActive, next.mStart, next.mStart + mActiveLength - 1, first);
				AddNode(split, end, 0, last, true);
				next.mStart += mActiveLength;
				split.mChildren.Set(mNumbers[next.mStart], next);
				if (needsLink != null)
					needsLink.mLink = split;
				needsLink = split;
			}
			count--;
			if (mActive != mRoot)
				mActive = mActive.mLink;
			else if (mActiveLength > 0)
			{
				mActiveLength--;
				mActiveIndex = end - count + 1;
			}
		}
		return count;
	}

	void SetSuffixes()
	{
		let stack = scope List<Node>();
		let children = scope List<Node>();
		stack.Add(mRoot);
		while (!stack.IsEmpty)
		{
			let node = stack.PopBack();
			if (node.mIsLeaf)
			{
				node.mSuffix = mNumbers.Count - node.mLength;
				continue;
			}
			children.Clear();
			node.mChildren.GetValues(children);
			for (let child in children)
			{
				child.mLength = node.mLength + GetCount(child);
				stack.Add(child);
			}
		}
	}

	/// The last child comes first.
	void SetLeaves()
	{
		let stack = scope List<(Node mNode, bool mIsDone)>();
		let children = scope List<Node>();
		stack.Add((mRoot, false));
		while (!stack.IsEmpty)
		{
			let (node, isDone) = stack.PopBack();
			if (isDone)
			{
				node.mLastLeaf = mLeaves.Count - 1;
				continue;
			}
			node.mFirstLeaf = mLeaves.Count;
			if (node.mIsLeaf)
			{
				node.mLastLeaf = mLeaves.Count;
				mLeaves.Add(node);
				continue;
			}
			stack.Add((node, true));
			children.Clear();
			node.mChildren.GetValues(children);
			for (let child in children)
				stack.Add((child, false));
		}
	}

	/// Calls the delegate for everything that occurs at least twice and has at least two numbers.
	public void VisitRepeated(delegate void(Substring substring) visit)
	{
		let stack = scope List<Node>();
		let children = scope List<Node>();
		let starts = scope List<int>();
		stack.Add(mRoot);
		while (!stack.IsEmpty)
		{
			let node = stack.PopBack();
			children.Clear();
			node.mChildren.GetValues(children);
			for (let child in children)
			{
				if (!child.mIsLeaf)
					stack.Add(child);
			}
			if ((node.mLength < 2) || (node == mRoot))
				continue;
			starts.Clear();
			if (mUsesDescendants)
			{
				for (int i = node.mFirstLeaf; i <= node.mLastLeaf; i++)
					starts.Add(mLeaves[i].mSuffix);
			}
			else
			{
				for (let child in children)
				{
					if (child.mIsLeaf)
						starts.Add(child.mSuffix);
				}
			}
			if (starts.Count >= 2)
				visit(.() { mLength = node.mLength, mStarts = starts });
		}
	}
}
