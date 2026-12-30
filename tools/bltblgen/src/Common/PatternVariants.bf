// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the variant generation of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Finds the trees that mean the same as the source of a pattern, because an operation is commutative or associative.
class PatternVariants
{
	CodeGenDAGPatterns mPatterns;
	/// The names that a pattern uses more than once.
	HashSet<StringView> mRepeatedNames = new .() ~ delete _;

	public this(CodeGenDAGPatterns patterns)
	{
		mPatterns = patterns;
	}

	void FindRepeatedNames(TreePatternNode node, HashSet<StringView> names)
	{
		if (node.IsLeaf)
		{
			if (!node.mName.IsEmpty && (node.mValue is DefInit) && !names.Add(node.mName))
				mRepeatedNames.Add(node.mName);
			return;
		}
		for (let child in node.mChildren)
			FindRepeatedNames(child, names);
	}

	/// Adds copies of a node with all combinations of children.
	void Combine(TreePatternNode node, List<List<TreePatternNode>> childVariants, List<TreePatternNode> variants)
	{
		for (let list in childVariants)
		{
			if (list.IsEmpty)
				return;
		}
		combinations: for (let children in TreePatternNode.Combinations(childVariants))
		{
			let variant = node.WithChildren(mPatterns, children);
			if (!variant.CanMatch(mPatterns))
				continue;
			for (let other in variants)
			{
				if (variant.IsIsomorphicTo(other, mRepeatedNames))
					continue combinations;
			}
			variants.Add(variant);
		}
	}

	void Combine(TreePatternNode node, List<TreePatternNode> left, List<TreePatternNode> right, List<TreePatternNode> variants)
	{
		let children = scope List<List<TreePatternNode>>();
		children.Add(left);
		children.Add(right);
		Combine(node, children, variants);
	}

	/// Collects the operands of a tree of the same associative operation.
	void GatherOperands(TreePatternNode node, List<TreePatternNode> operands)
	{
		if (!node.mName.IsEmpty || !node.mPredicates.IsEmpty || (node.mTransform != null))
		{
			operands.Add(node);
			return;
		}
		for (let child in node.mChildren)
		{
			if (child.IsLeaf || (child.mOperator != node.mOperator))
				operands.Add(child);
			else
				GatherOperands(child, operands);
		}
	}

	/// Adds all orders of three operands.
	void Reassociate(TreePatternNode node, List<TreePatternNode> operands, List<TreePatternNode> variants)
	{
		let children = scope List<TreePatternNode>[3];
		for (int i < 3)
		{
			children[i] = scope:: .();
			Generate(operands[i], children[i]);
		}
		// The pairs, and the operand that is left.
		let pairs = scope List<(int left, int right, int other)>() { (0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0) };
		let pairVariants = scope List<List<TreePatternNode>>();
		for (let pair in pairs)
		{
			let list = scope:: List<TreePatternNode>();
			Combine(node, children[pair.left], children[pair.right], list);
			pairVariants.Add(list);
		}
		for (let pair in pairs)
			Combine(node, pairVariants[@pair.Index], children[pair.other], variants);
		for (let pair in pairs)
			Combine(node, children[pair.other], pairVariants[@pair.Index], variants);
	}

	/// Adds a tree and its variants.
	void Generate(TreePatternNode node, List<TreePatternNode> variants)
	{
		if (node.IsLeaf || node.mOperator.IsSubClassOf("ComplexPattern"))
		{
			variants.Add(node);
			return;
		}
		let properties = mPatterns.GetNodeInfo(node.mOperator).mProperties;
		if (properties.Has(.Associative))
		{
			// More operands would have too many variants.
			let operands = GatherOperands(node, .. scope .());
			if (operands.Count == 3)
			{
				Reassociate(node, operands, variants);
				return;
			}
		}

		let childVariants = scope List<List<TreePatternNode>>();
		defer { ClearAndDeleteItems!(childVariants); }
		for (let child in node.mChildren)
		{
			let list = new List<TreePatternNode>();
			childVariants.Add(list);
			Generate(child, list);
		}
		Combine(node, childVariants, variants);

		let isIntrinsic = node.IsCommutativeIntrinsic(mPatterns);
		if (!properties.Has(.Commutative) && !isIntrinsic)
			return;
		// The first operand of an intrinsic is its number. Registers stay where they are.
		let first = isIntrinsic ? 1 : 0;
		for (int i = first; i < first + 2; i++)
		{
			if (node.mChildren[i].LeafDef?.IsSubClassOf("Register") ?? false)
				return;
		}
		Swap!(childVariants[first], childVariants[first + 1]);
		Combine(node, childVariants, variants);
	}

	/// Adds the variants of all patterns that no other pattern has.
	public void AddAll()
	{
		let patterns = mPatterns.mPatterns;
		let byPredicates = scope Dictionary<ListInit, List<PatternToMatch>>();
		defer
		{
			for (let list in byPredicates.Values)
				delete list;
		}
		void Register(PatternToMatch pattern)
		{
			if (byPredicates.TryAdd(pattern.mPredicates, let key, let list))
				*list = new .();
			(*list).Add(pattern);
		}
		for (let pattern in patterns)
			Register(pattern);
		let count = patterns.Count;
		for (int i < count)
		{
			let pattern = patterns[i];
			mRepeatedNames.Clear();
			FindRepeatedNames(pattern.mSource, scope .());
			let variants = Generate(pattern.mSource, .. scope .());
			if (variants.Count == 1)
				continue;
			variants: for (let variant in variants)
			{
				for (let other in byPredicates[pattern.mPredicates])
				{
					if (variant.IsIsomorphicTo(other.mSource, mRepeatedNames))
						continue variants;
				}
				let copy = new PatternToMatch(pattern, variant, pattern.mResult, mPatterns.NewId(), "");
				patterns.Add(copy);
				Register(copy);
			}
		}
	}
}
