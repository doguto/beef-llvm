// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TreePattern of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The trees of a pattern, an instruction or a pattern fragment.
class TreePattern
{
	public CodeGenDAGPatterns mPatterns;
	/// The record that the pattern comes from.
	public Record mRecord;
	/// More than one for fragments with alternatives.
	public List<TreePatternNode> mTrees = new .() ~ delete _;
	/// The arguments of a fragment.
	public List<StringView> mArguments = new .() ~ delete _;
	/// Whether the pattern is to be matched, and not to be emitted.
	bool mIsInput;
	/// Whether an error has been reported. The types are not of interest any more then.
	public bool mHasError;
	/// Whether it is an error if no type is left for a value.
	public bool mIsValidating = true;
	Dictionary<StringView, List<TreePatternNode>> mNamedNodes = new .() ~ DeleteDictionaryAndValues!(_);
	/// The complex pattern and the operand number that each name is used for.
	Dictionary<StringView, (Record def, int operand)> mComplexOperands = new .() ~ delete _;
	TreePredicateFn mPredicate ~ delete _;

	this(CodeGenDAGPatterns patterns, Record rec, bool isInput)
	{
		mPatterns = patterns;
		mRecord = rec;
		mIsInput = isInput;
	}

	public this(CodeGenDAGPatterns patterns, Record rec, ListInit trees, bool isInput) : this(patterns, rec, isInput)
	{
		for (let tree in trees.Elements)
			mTrees.Add(Parse(tree, ""));
	}

	/// With isRootless, the operator is of no interest and only the arguments are read.
	public this(CodeGenDAGPatterns patterns, Record rec, DagInit tree, bool isInput, bool isRootless = false) : this(patterns, rec, isInput)
	{
		if (!isRootless)
		{
			mTrees.Add(Parse(tree, ""));
			return;
		}
		let children = scope List<TreePatternNode>();
		ParseArguments(tree, children);
		mTrees.Add(new:(patterns.mAlloc) .(patterns, null, children, 1));
	}

	public this(CodeGenDAGPatterns patterns, Record rec, TreePatternNode tree, bool isInput) : this(patterns, rec, isInput)
	{
		mTrees.Add(tree);
	}

	/// The condition of a fragment.
	public TreePredicateFn Predicate => mPredicate ?? (mPredicate = new .(this));

	/// The nodes with each name.
	public Dictionary<StringView, List<TreePatternNode>> NamedNodes
	{
		get
		{
			void Add(TreePatternNode node)
			{
				if (!node.mName.IsEmpty)
				{
					if (mNamedNodes.TryAdd(node.mName, let key, let nodes))
						*nodes = new .();
					(*nodes).Add(node);
				}
				for (let child in node.mChildren)
					Add(child);
			}
			if (mNamedNodes.IsEmpty)
			{
				for (let tree in mTrees)
					Add(tree);
			}
			return mNamedNodes;
		}
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.Append(mRecord.Name);
		if (!mArguments.IsEmpty)
		{
			strBuffer.Append('(');
			strBuffer.Join(", ", mArguments.GetEnumerator());
			strBuffer.Append(')');
		}
		strBuffer.Append(": ");
		if (mTrees.Count > 1)
			strBuffer.Append("[\n");
		for (let tree in mTrees)
		{
			strBuffer.Append('\t');
			tree?.ToString(mPatterns.mTypes, strBuffer);
			strBuffer.Append('\n');
		}
		if (mTrees.Count > 1)
			strBuffer.Append("]\n");
	}

	/// Prints the pattern to the error output.
	public void Dump() => Console.Error.Write(ToString(.. scope .()));

	/// Reports an error, unless there was one already.
	public void Error(StringView message)
	{
		if (mHasError)
			return;
		Dump();
		mRecord.mRecords.mDiag.Error(mRecord.mLocs, scope $"In {mRecord.Name}: {message}");
		mHasError = true;
	}

	void ParseArguments(DagInit dag, List<TreePatternNode> nodes)
	{
		for (int i < dag.Count)
			nodes.Add(Parse(dag.Args[i], OperandList.NameOf(dag, i)));
	}

	/// Reads a cast, whose only argument is the node to cast.
	TreePatternNode ParseCastOperand(DagInit dag, StringView name)
	{
		if (dag.Count != 1)
			Error("Type cast only takes one operand!");
		if (!name.IsEmpty)
			Error("Type cast should not have a name!");
		return Parse(dag.Args[0], OperandList.NameOf(dag, 0));
	}

	TreePatternNode NewLeaf(Init value, StringView name = "")
	{
		let node = new:(mPatterns.mAlloc) TreePatternNode(mPatterns, value);
		node.mName = name;
		return node;
	}

	/// The nodes that a result pattern can have.
	static bool IsOutputNode(StringView name)
	{
		switch (name)
		{
		case "imm", "timm", "fpimm", "tglobaltlsaddr", "tconstpool", "tjumptable", "tframeindex", "texternalsym", "tblockaddress",
			"tglobaladdr", "bb", "vt", "mcsym":
			return true;
		default:
			return false;
		}
	}

	TreePatternNode Parse(Init value, StringView name)
	{
		let records = mRecord.mRecords;
		if (let defValue = value as DefInit)
		{
			let def = defValue.mDef;
			// 'imm' is short for '(imm)'.
			if (def.IsSubClassOf("SDNode") || def.IsSubClassOf("PatFrags"))
				return Parse(DagInit.Get(value, null, default, default), name);
			if ((def.Name == "node") && !name.IsEmpty)
				mArguments.Add(name);
			return NewLeaf(value, name);
		}
		if (value is UnsetInit)
		{
			if (name.IsEmpty)
				Error("'?' argument requires a name to match with operand list");
			mArguments.Add(name);
			return NewLeaf(value, name);
		}
		if ((value is IntInit) || (value is BitInit))
		{
			if (!name.IsEmpty)
				Error("Constant int or bit argument should not have a name!");
			return NewLeaf(value.ToIntInit());
		}
		if (value is BitsInit)
		{
			let number = value.ToIntInit();
			if (number == null)
			{
				Error("Bits value must be constants!");
				mPatterns.mRecords.mDiag.Fatal(mRecord.mLocs, scope $"cannot use '{value}' in a pattern");
			}
			return Parse(number, name);
		}

		let dag = value as DagInit;
		if (dag == null)
		{
			Error("Pattern has unexpected init kind!");
			records.mDiag.Fatal(mRecord.mLocs, scope $"cannot use '{value}' in a pattern");
		}
		if (let casts = dag.Operator as ListInit)
		{
			// The types of all results of the node.
			let node = ParseCastOperand(dag, name);
			if (casts.Elements.IsEmpty || (casts.Elements.Length != node.mTypes.Length))
				Error("Invalid number of type casts!");
			for (int i < Math.Min(casts.Elements.Length, node.mTypes.Length))
				node.UpdateType(i, mPatterns.GetTypes(mPatterns.GetValueType(((DefInit)casts.Elements[i]).mDef)), this);
			return node;
		}
		let opValue = dag.Operator as DefInit;
		if (opValue == null)
		{
			Error("Pattern has unexpected operator type!");
			records.mDiag.Fatal(mRecord.mLocs, scope $"cannot use '{value}' in a pattern");
		}
		var op = opValue.mDef;
		if (op.IsSubClassOf("ValueType"))
		{
			let node = ParseCastOperand(dag, name);
			if (node.mTypes.Length != 1)
				Error("ValueType cast can only have one type!");
			if (!node.mTypes.IsEmpty)
				node.UpdateType(0, mPatterns.GetTypes(mPatterns.GetValueType(op)), this);
			return node;
		}

		let isNode = op.IsSubClassOf("SDNode"), isIntrinsic = op.IsSubClassOf("Intrinsic"), isComplex = op.IsSubClassOf("ComplexPattern");
		let isOutputOnly = op.IsSubClassOf("Instruction") || op.IsSubClassOf("SDNodeXForm");
		if (!op.IsSubClassOf("PatFrags") && !isNode && !isOutputOnly && !isIntrinsic && !isComplex && (op.Name != "set"))
			Error(scope $"Unrecognized node '{op.Name}'!");
		if (mIsInput)
		{
			if (isOutputOnly)
				Error(scope $"Cannot use '{op.Name}' in an input pattern!");
		}
		else if (isIntrinsic || (isNode && !IsOutputNode(op.Name)))
			Error(scope $"Cannot use '{op.Name}' in an output pattern!");

		let children = scope List<TreePatternNode>();
		if (isIntrinsic)
			children.Add(null);
		ParseArguments(dag, children);
		let resultCount = TreePatternNode.GetResultCount(op, mPatterns);
		if (isIntrinsic)
		{
			// Intrinsics become one of three nodes with the number of the intrinsic as the first operand.
			let intrinsic = mPatterns.GetIntrinsic(op);
			children[0] = NewLeaf(records.GetInt(mPatterns.GetIntrinsicNumber(op)));
			if (intrinsic.mReturnTypes.IsEmpty)
				op = mPatterns.mIntrinsicVoidNode;
			else if (intrinsic.mMemory.MayRead || intrinsic.mMemory.MayWrite || intrinsic.mHasSideEffects)
				op = mPatterns.mIntrinsicWithChainNode;
			else
				op = mPatterns.mIntrinsicWithoutChainNode;
		}
		if (isComplex)
		{
			for (let child in children)
			{
				if (child.mName.IsEmpty)
					Error("All arguments to a ComplexPattern must be named");
				if (!mComplexOperands.TryAdd(child.mName, (op, @child.Index)) && (mComplexOperands[child.mName] != (op, @child.Index)))
					Error("All ComplexPattern operands must appear consistently: in the same order in just one ComplexPattern instance.");
			}
		}
		let node = new:(mPatterns.mAlloc) TreePatternNode(mPatterns, op, children, resultCount);
		node.mName = (dag.OperatorName != null) ? dag.OperatorName.mValue : name;
		return node;
	}

	/// Replaces the fragments in the trees. This can make more trees out of one.
	public void InlineFragments()
	{
		let trees = scope List<TreePatternNode>();
		trees.AddRange(mTrees);
		mTrees.Clear();
		for (let tree in trees)
			tree.InlineFragments(this, mTrees);
	}

	/// Removes bitconverts from a type to itself. Whether there were any.
	bool Simplify(ref TreePatternNode node)
	{
		if (node.IsLeaf)
			return false;
		if ((node.mOperator?.Name == "bitconvert") && !node.mTypes[0].IsEmpty && node.mTypes[0].IsConcrete(false) &&
			node.mTypes[0].IsEquivalentTo(node.mChildren[0].mTypes[0]) && node.mName.IsEmpty)
		{
			if (!node.mPredicates.IsEmpty)
				mRecord.mRecords.mDiag.Fatal(scope $"{node.ToString(mPatterns.mTypes, .. scope .())}\n trivial bitconvert node should not have predicate calls\n");
			node = node.mChildren[0];
			Simplify(ref node);
			return true;
		}
		bool changed = false;
		for (var child in ref node.mChildren)
			changed |= Simplify(ref child);
		return changed;
	}

	/// Finds out as much as possible about the types. Nodes also get the types of the nodes with the same name in namedNodes.
	/// Whether at most one type is left everywhere.
	public bool InferTypes(Dictionary<StringView, List<TreePatternNode>> namedNodes = null)
	{
		let ownNodes = NamedNodes;
		bool changed = true;
		while (changed)
		{
			changed = false;
			for (var tree in ref mTrees)
			{
				changed |= tree.ApplyTypeConstraints(this, false);
				changed |= Simplify(ref tree);
			}
			for (let entry in ownNodes)
			{
				if (namedNodes != null)
				{
					if (!namedNodes.TryGetValue(entry.key, let inputs))
					{
						Error(scope $"Node '{entry.key}' in output pattern but not input pattern");
						return true;
					}
					for (let node in entry.value)
					{
						// The result can be a register of another type.
						if ((node == mTrees[0]) && node.IsLeaf)
						{
							let def = node.LeafDef;
							if ((def != null) && (def.IsSubClassOf("RegisterClass") || def.IsSubClassOf("RegisterOperand")))
								continue;
						}
						changed |= node.UpdateType(0, inputs[0].mTypes[0], this);
					}
				}
				// All nodes with the same name have the same type.
				for (int i = 1; i < entry.value.Count; i++)
				{
					let first = entry.value[i - 1], second = entry.value[i];
					changed |= first.UpdateType(0, second.mTypes[0], this);
					changed |= second.UpdateType(0, first.mTypes[0], this);
				}
			}
		}
		for (let tree in mTrees)
		{
			if (tree.HasUnresolvedType)
				return false;
		}
		return true;
	}
}
