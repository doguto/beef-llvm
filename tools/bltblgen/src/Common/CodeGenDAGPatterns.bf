// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenDAGPatterns of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The operands and the pattern of an instruction.
class DAGInstruction
{
	public List<Record> mResults = new .() ~ delete _;
	public List<Record> mOperands = new .() ~ delete _;
	/// The physical registers that the pattern sets.
	public List<Record> mImplicitResults = new .() ~ delete _;
	/// Null for instructions without a pattern.
	public TreePatternNode mSource;
	public TreePatternNode mResult;
}

/// All patterns of a target for instruction selection, with their types.
class CodeGenDAGPatterns
{
	public RecordKeeper mRecords;
	public CodeGenTarget mTarget;
	public ValueTypes mTypes;
	/// Owns the trees.
	public BumpAllocator mAlloc = new .() ~ delete _;
	public TypeInfer mInfer ~ delete _;
	public CodeGenIntrinsicTable mIntrinsics ~ delete _;
	/// iPTR, and cPTR in the modes that have capabilities.
	public TypeSetByHwMode mLegalPointers;
	public List<PatternToMatch> mPatterns = new .() ~ DeleteContainerAndItems!(_);
	public Record mIntrinsicVoidNode;
	public Record mIntrinsicWithChainNode;
	public Record mIntrinsicWithoutChainNode;

	Dictionary<Record, int> mIntrinsicNumbers = new .() ~ delete _;
	Dictionary<Record, SDNodeInfo> mNodes = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Record, ComplexPattern> mComplexPatterns = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Record, TreePattern> mFragments = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Record, List<TreePatternNode>> mDefaultOperands = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<Record, DAGInstruction> mInstructions = new .() ~ DeleteDictionaryAndValues!(_);
	int mScopeCount;
	int mNextId;

	// The types that go with records.
	Dictionary<Record, ValueTypeByHwMode> mValueTypes = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<ValueTypeByHwMode, TypeSetByHwMode> mTypeSets = new .() ~ delete _;
	Dictionary<int32, TypeSetByHwMode> mSingleTypeSets = new .() ~ delete _;
	Dictionary<Record, TypeSetByHwMode> mRegisterTypeSets = new .() ~ delete _;

	public this(CodeGenTarget target)
	{
		mTarget = target;
		mRecords = target.mRecords;
		mTypes = target.mValueTypes;
		// Nodes own nothing.
		mAlloc.DestructorHandling = .Ignore;
		mInfer = new .(mTypes);
		mIntrinsics = new .(mRecords);
		for (let intrinsic in mIntrinsics.mIntrinsics)
			mIntrinsicNumbers.Add(intrinsic.mDef, @intrinsic.Index + 1);
		mNextId = mRecords.RecordCount;

		FindLegalTypes();
		ReadNodes();
		ReadFragments(false);
		ReadDefaultOperands();
		ReadInstructions();
		ReadFragments(true);
		ReadPatterns();
		scope PatternVariants(this).AddAll();
		ExpandModes();
		InstAnalyzer.InferFlags(this);
		InstAnalyzer.VerifyFlags(this);
	}

	// Memory for the trees

	public Span<T> Allocate<T>(int count)
	{
		if (count == 0)
			return default;
		return .(new:mAlloc T[count]*, count);
	}

	public Span<T> Copy<T>(Span<T> items)
	{
		let copy = Allocate<T>(items.Length);
		items.CopyTo(copy);
		return copy;
	}

	public Span<T> Append<T>(Span<T> items, T item)
	{
		let copy = Allocate<T>(items.Length + 1);
		items.CopyTo(copy);
		copy[items.Length] = item;
		return copy;
	}

	public StringView CopyText(StringView text)
	{
		let copy = Copy(Span<char8>(text.Ptr, text.Length));
		return .(copy.Ptr, copy.Length);
	}

	/// A number for a use of a fragment, from 1 on.
	public int AllocateScope() => ++mScopeCount;
	/// A number behind those of all records.
	public int NewId() => mNextId++;

	// The parts by their records

	public SDNodeInfo GetNodeInfo(Record def)
	{
		if (!mNodes.TryGetValue(def, let info))
			mRecords.mDiag.Fatal(def.mLocs, scope $"Unknown node '{def.Name}'!");
		return info;
	}

	/// The node that a record with a name describes.
	public SDNodeInfo GetNodeInfo(StringView name)
	{
		let def = mRecords.GetDef(name);
		if ((def == null) || !def.IsSubClassOf("SDNode"))
			mRecords.mDiag.Fatal(scope $"Error getting SDNode '{name}'!");
		return GetNodeInfo(def);
	}

	public ComplexPattern GetComplexPattern(Record def) => mComplexPatterns[def];
	public CodeGenIntrinsic GetIntrinsic(Record def) => mIntrinsics.mIntrinsics[mIntrinsicNumbers[def] - 1];
	/// The number of an intrinsic in patterns, from 1 on.
	public int GetIntrinsicNumber(Record def) => mIntrinsicNumbers[def];
	public bool IsIntrinsicNode(Record op) => (op == mIntrinsicVoidNode) || (op == mIntrinsicWithChainNode) || (op == mIntrinsicWithoutChainNode);
	public DAGInstruction GetInstruction(Record def) => mInstructions[def];
	public TreePattern GetFragmentIfRead(Record def) => mFragments.TryGetValue(def, let fragment) ? fragment : null;

	/// Some fragment, for functions that need one in case of errors.
	public TreePattern AnyFragment
	{
		get
		{
			for (let fragment in mFragments.Values)
				return fragment;
			mRecords.mDiag.Fatal("No PatFrags defined!");
		}
	}

	public TreePattern GetFragment(Record def)
	{
		let fragment = GetFragmentIfRead(def);
		if (fragment == null)
			mRecords.mDiag.Fatal(def.mLocs, scope $"Invalid pattern fragment request for '{def.Name}'!");
		return fragment;
	}

	/// The values for the parts of an operand that patterns can leave out.
	public List<TreePatternNode> GetDefaultOperand(Record operand) => mDefaultOperands[operand];
	public bool HasDefault(Record operand) => operand.IsSubClassOf("OperandWithDefaultOps") && !mDefaultOperands[operand].IsEmpty;

	/// The function code of an SDNodeXForm is empty if it does nothing.
	static bool IsTransforming(Record transform) => !transform.GetString("XFormFunction").IsEmpty;

	// Types

	public ValueTypeByHwMode GetValueType(Record def)
	{
		if (mValueTypes.TryAdd(def, let key, let type))
			*type = new .(def, mTarget.mModes, mTypes);
		return *type;
	}

	public TypeSetByHwMode GetTypes(ValueTypeByHwMode type)
	{
		if (!mTypeSets.TryGetValue(type, var types))
		{
			let set = scope TypeSetByHwMode();
			set.SetTo(type);
			types = mInfer.mPool.Get(set);
			mTypeSets.Add(type, types);
		}
		return types;
	}

	public TypeSetByHwMode GetTypes(int32 type)
	{
		if (!mSingleTypeSets.TryGetValue(type, var types))
		{
			let set = scope TypeSetByHwMode();
			set.SetTo(type);
			types = mInfer.mPool.Get(set);
			mSingleTypeSets.Add(type, types);
		}
		return types;
	}

	/// The types of a register, which are those of all its classes.
	public TypeSetByHwMode GetRegisterTypes(Record def)
	{
		if (!mRegisterTypeSets.TryGetValue(def, var types))
		{
			let set = scope TypeSetByHwMode();
			set.SetTo(mTarget.GetRegisterTypes(def, .. scope .()));
			types = mInfer.mPool.Get(set);
			mRegisterTypeSets.Add(def, types);
		}
		return types;
	}

	/// The types of a register class, or of the classes for each mode.
	public TypeSetByHwMode GetRegClassTypes(Record def, TreePattern pattern)
	{
		if (mRegisterTypeSets.TryGetValue(def, let found))
			return found;
		let set = scope TypeSetByHwMode();
		if (!def.IsSubClassOf("RegClassByHwMode"))
			set.SetTo(mTarget.RegBank.GetRegClass(def).mTypes);
		else
		{
			let modes = scope HashSet<int>();
			for (let item in mTarget.mModes.GetSelect(def))
			{
				let cls = mTarget.RegBank.GetRegClass(item.object);
				let modeName = (item.mode == 0) ? "DefaultMode" : mTarget.mModes.GetName(item.mode);
				if (!modes.Add(item.mode))
					mRecords.mDiag.Fatal(def.mLocs, scope $"duplicate RegisterClass entry for HwMode {modeName}: {cls.mName}");
				let place = set.GetOrCreate(item.mode);
				for (let type in cls.mTypes)
				{
					if (!type.HasMode(item.mode) && !type.HasDefault)
					{
						mRecords.mDiag.Error(def.mLocs, scope $"Could not resolve VT for Mode {modeName}");
						mRecords.mDiag.FatalNote(pattern.mRecord.mLocs, "pattern instantiated here");
					}
					place.Set(type[item.mode]);
				}
			}
		}
		let types = mInfer.mPool.Get(set);
		mRegisterTypeSets.Add(def, types);
		return types;
	}

	void FindLegalTypes()
	{
		let all = scope List<ValueTypeByHwMode>();
		for (let cls in mTarget.RegBank.mRegClasses)
			all.AddRange(cls.mTypes);
		all.Sort(scope (a, b) => a.CompareTo(b));
		let legal = scope TypeSetByHwMode();
		legal.SetTo(all);
		mInfer.SetLegalTypes(legal);

		TypeSet GetPointers(TypeSet types)
		{
			var pointers = TypeSet(mTypes.mPointer);
			if (!(types & mTypes.mCapabilities).IsEmpty)
				pointers.Set(mTypes.mCapabilityPointer);
			return pointers;
		}
		// Modes with the same pointers as the default mode don't need their own checks.
		let pointers = scope TypeSetByHwMode();
		for (let item in legal.mItems)
		{
			let types = GetPointers(item.value);
			if ((item.mode == 0) || (!(types == GetPointers(legal[0]))))
				*pointers.GetOrCreate(item.mode) = types;
		}
		mLegalPointers = mInfer.mPool.Get(pointers);
	}

	void ReadNodes()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("SDNode"))
			mNodes.Add(def, new .(def, this));
		mIntrinsicVoidNode = GetNodeInfo("intrinsic_void").mDef;
		mIntrinsicWithChainNode = GetNodeInfo("intrinsic_w_chain").mDef;
		mIntrinsicWithoutChainNode = GetNodeInfo("intrinsic_wo_chain").mDef;
		for (let def in mRecords.GetAllDerivedDefinitions("ComplexPattern"))
			mComplexPatterns.Add(def, new .(def));
	}

	/// Reads the fragments for sources or for results. Those that other fragments use are inlined.
	void ReadFragments(bool isResult)
	{
		let fragments = scope List<TreePattern>();
		for (let def in mRecords.GetAllDerivedDefinitions("PatFrags"))
		{
			if (def.IsSubClassOf("OutPatFrag") != isResult)
				continue;
			let fragment = new TreePattern(this, def, def.GetList("Fragments"), !isResult);
			mFragments.Add(def, fragment);
			fragments.Add(fragment);
			ReadFragmentOperands(fragment);
			let transform = def.GetDef("OperandTransform");
			if (IsTransforming(transform))
			{
				for (let tree in fragment.mTrees)
					tree.mTransform = transform;
			}
		}
		for (let fragment in fragments)
		{
			fragment.InlineFragments();
			// It is no error if the types are incomplete, or impossible for this target.
			fragment.mIsValidating = false;
			fragment.InferTypes();
			fragment.mIsValidating = true;
			fragment.mHasError = false;
		}
	}

	/// Puts the arguments of a fragment into the order of its operand list.
	void ReadFragmentOperands(TreePattern fragment)
	{
		let names = scope HashSet<StringView>();
		for (let name in fragment.mArguments)
			names.Add(name);
		if (names.Contains(""))
			fragment.Error("Cannot have unnamed 'node' values in pattern fragment!");
		let operands = fragment.mRecord.GetDag("Operands");
		let op = (operands.Operator as DefInit)?.mDef.Name ?? "";
		if ((op != "ops") && (op != "outs") && (op != "ins"))
			fragment.Error("Operands list should start with '(ops ... '!");
		fragment.mArguments.Clear();
		for (int i < operands.Count)
		{
			if ((operands.Args[i] as DefInit)?.mDef.Name != "node")
				fragment.Error("Operands list should all be 'node' values.");
			let name = OperandList.NameOf(operands, i);
			if (operands.ArgNames[i] == null)
				fragment.Error("Operands list should have names for each operand!");
			if (!names.Remove(name))
				fragment.Error(scope $"'{name}' does not occur in pattern or was multiply specified!");
			fragment.mArguments.Add(name);
		}
		for (let name in names)
		{
			fragment.Error(scope $"Operands list does not contain an entry for operand '{name}'!");
			break;
		}
	}

	void ReadDefaultOperands()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("OperandWithDefaultOps"))
		{
			let pattern = scope TreePattern(this, def, def.GetDag("DefaultOps"), false, true);
			let nodes = new List<TreePatternNode>();
			mDefaultOperands.Add(def, nodes);
			for (let node in pattern.mTrees[0].mChildren)
			{
				while (node.ApplyTypeConstraints(pattern, false)) {}
				if (node.HasUnresolvedType)
					mRecords.mDiag.Fatal(scope $"Value #{@def.Index} of OperandWithDefaultOps '{def.Name}' doesn't have a concrete type!");
				nodes.Add(node);
			}
		}
	}

	// Inputs and outputs of patterns

	/// The named values that a pattern uses and sets.
	class PatternValues
	{
		public Dictionary<StringView, TreePatternNode> mInputs = new .() ~ delete _;
		/// The values that are set, in their order. The nodes are null after they have been matched with an operand.
		public List<(StringView name, TreePatternNode node)> mResults = new .() ~ delete _;
		/// The registers that are set.
		public List<Record> mImplicitResults = new .() ~ delete _;

		public int FindResult(StringView name)
		{
			for (int i < mResults.Count)
			{
				if (mResults[i].name == name)
					return i;
			}
			return -1;
		}
	}

	/// Adds a node to the inputs if it is one.
	static bool AddInput(TreePattern pattern, TreePatternNode node, PatternValues values)
	{
		let def = node.IsLeaf ? node.LeafDef : node.mOperator;
		if (node.mName.IsEmpty)
		{
			if (node.IsLeaf && (def != null) && (def.IsSubClassOf("RegisterClass") || def.IsSubClassOf("RegisterOperand")))
				pattern.Error(scope $"Input {def.Name} must be named!");
			return false;
		}
		if (def == null)
		{
			pattern.Error(scope $"Input ${node.mName} must be an identifier!");
			return false;
		}
		if (def.Name == "srcvalue")
			return false;
		if (values.mInputs.TryAdd(node.mName, node))
			return true;
		// The same value again.
		let other = values.mInputs[node.mName];
		if (def != (other.IsLeaf ? other.LeafDef : other.mOperator))
			pattern.Error(scope $"All ${node.mName} inputs must agree with each other");
		other.UpdateType(0, node.mTypes[0], pattern);
		node.UpdateType(0, other.mTypes[0], pattern);
		if (!other.HasSameTypes(node))
			pattern.Error(scope $"All ${node.mName} inputs must agree with each other");
		return true;
	}

	/// The tree with its fragments inlined and as many types as possible.
	TreePatternNode Resolve(TreePattern pattern, TreePatternNode node, bool isInput)
	{
		let resolved = scope TreePattern(this, pattern.mRecord, node, isInput);
		resolved.InlineFragments();
		resolved.InferTypes();
		if (resolved.mTrees.Count != 1)
			mRecords.mDiag.Fatal(pattern.mRecord.mLocs, scope $"In {pattern.mRecord.Name}: ${node.mName} doesn't have exactly one pattern!");
		return resolved.mTrees[0];
	}

	void FindValues(TreePattern pattern, TreePatternNode tree, PatternValues values)
	{
		let node = tree.mName.IsEmpty ? tree : Resolve(pattern, tree, true);
		if (node.IsLeaf || (node.mOperator.Name != "set"))
		{
			for (let child in node.mChildren)
			{
				if (child.mTypes.IsEmpty)
					pattern.Error("Cannot have void nodes inside of patterns!");
				FindValues(pattern, child, values);
			}
			if (!AddInput(pattern, node, values) && (node.mTransform != null))
				pattern.Error("Cannot specify a transform function for a non-input value!");
			return;
		}

		if (node.mChildren.IsEmpty)
			mRecords.mDiag.Fatal(pattern.mRecord.mLocs, scope $"In {pattern.mRecord.Name}: set requires operands!");
		if (node.mTransform != null)
			pattern.Error("Cannot specify a transform function on a set node!");
		for (int i < node.mChildren.Length - 1)
		{
			let dest = Resolve(pattern, node.mChildren[i], false);
			let def = dest.LeafDef;
			if (def == null)
				pattern.Error("set destination should be a register!");
			else if (def.IsSubClassOf("RegisterClassLike") || def.IsSubClassOf("ValueType") || def.IsSubClassOf("RegisterOperand"))
			{
				if (dest.mName.IsEmpty)
					pattern.Error("set destination must have a name!");
				if (values.FindResult(dest.mName) >= 0)
					pattern.Error(scope $"cannot set '{dest.mName}' multiple times");
				else
					values.mResults.Add((dest.mName, dest));
			}
			else if (def.IsSubClassOf("Register"))
				values.mImplicitResults.Add(def);
			else
				pattern.Error("set destination should be a register!");
		}
		FindValues(pattern, node.mChildren[node.mChildren.Length - 1], values);
	}

	// Instructions

	/// Whether a pattern uses null_frag, which stands for no pattern.
	static bool HasNullFragment(DagInit dag)
	{
		let op = dag.Operator as DefInit;
		if (op == null)
			return false;
		if (op.mDef.Name == "null_frag")
			return true;
		for (let arg in dag.Args)
		{
			if ((arg as DefInit)?.mDef.Name == "null_frag")
				return true;
			if ((arg is DagInit) && HasNullFragment((DagInit)arg))
				return true;
		}
		return false;
	}

	static bool HasPattern(ListInit pattern)
	{
		if ((pattern == null) || pattern.Elements.IsEmpty)
			return false;
		for (let dag in pattern.Elements)
		{
			if (HasNullFragment((DagInit)dag))
				return false;
		}
		return true;
	}

	void ReadInstructions()
	{
		let instructions = scope List<Record>();
		instructions.AddRange(mRecords.GetAllDerivedDefinitions("Instruction"));
		for (let def in instructions)
		{
			let list = def.GetValueInit("Pattern") as ListInit;
			let instruction = mTarget.GetInstruction(def);
			let result = new DAGInstruction();
			if (HasPattern(list))
				ReadInstructionPattern(instruction, list, result);
			else
			{
				for (let operand in instruction.mOperands.mItems)
					((@operand.Index < instruction.mOperands.mDefCount) ? result.mResults : result.mOperands).Add(operand.mDef);
			}
			mInstructions.Add(def, result);
		}

		instructions.Sort(scope (a, b) => a.mId <=> b.mId);
		for (let def in instructions)
		{
			let instruction = mInstructions[def];
			if (instruction.mSource == null)
				continue;
			let source = scope TreePattern(this, def, instruction.mSource, true);
			let result = scope TreePattern(this, def, instruction.mResult, false);
			AddPattern(def, source, result, instruction.mImplicitResults, false);
		}
	}

	/// Whether the leaf for an operand fits its declaration.
	static bool IsMatching(OperandInfo operand, Record leaf)
	{
		return (operand.mDef == leaf) || leaf.IsSubClassOf("ValueType") || leaf.IsSubClassOf("ComplexPattern");
	}

	void ReadInstructionPattern(CodeGenInstruction instruction, ListInit list, DAGInstruction result)
	{
		let def = instruction.mDef;
		let pattern = scope TreePattern(this, def, list, true);
		let values = scope PatternValues();
		for (let tree in pattern.mTrees)
		{
			if (!tree.mTypes.IsEmpty)
			{
				let types = scope String();
				for (let type in tree.mTypes)
				{
					types.Append((@type.Index > 0) ? ", " : "");
					type.AppendTo(types, mTypes);
				}
				pattern.Error(scope $"Top-level forms in instruction pattern should have void types, has types {types}");
			}
			FindValues(pattern, tree, values);
		}

		let operands = instruction.mOperands;
		let resultCount = values.mResults.Count;
		let resultNodes = scope List<TreePatternNode>();
		let resultIndices = scope List<int32>();
		for (int i < resultCount)
		{
			if (i == operands.Count)
			{
				for (let value in values.mResults)
				{
					if (value.node != null)
						pattern.Error(scope $"'{value.name}' set but does not appear in operand list!");
				}
				return;
			}
			let operand = operands[i];
			let index = values.FindResult(operand.mName);
			let node = (index >= 0) ? values.mResults[index].node : null;
			if (node == null)
			{
				pattern.Error(scope $"Operand ${operand.mName} does not exist in operand list!");
				return;
			}
			if (!IsMatching(operand, node.LeafDef))
				pattern.Error(scope $"Operand ${operand.mName} class mismatch!");
			resultNodes.Add(node);
			resultIndices.Add((.)index);
			result.mResults.Add(operand.mDef);
			values.mResults[index].node = null;
		}

		let children = scope List<TreePatternNode>();
		for (int i = resultCount; i < operands.Count; i++)
		{
			let operand = operands[i];
			if (!values.mInputs.TryGetValue(operand.mName, let input))
			{
				// Default values are always used then.
				if (!HasDefault(operand.mDef))
					pattern.Error(scope $"Operand ${operand.mName} does not appear in the instruction pattern");
				continue;
			}
			values.mInputs.Remove(operand.mName);
			let leaf = input.LeafDef;
			if ((leaf != null) && !IsMatching(operand, leaf))
			{
				pattern.Error(scope $"Operand ${operand.mName}'s register class disagrees between the operand and pattern");
				continue;
			}
			result.mOperands.Add(operand.mDef);
			let node = input.Clone(this);
			node.mPredicates = default;
			if (node.mTransform == null)
			{
				children.Add(node);
				continue;
			}
			let transform = node.mTransform;
			node.mTransform = null;
			children.Add(new:mAlloc TreePatternNode(this, transform, scope TreePatternNode[](node), node.mTypes.Length));
		}
		if (!values.mInputs.IsEmpty)
		{
			let names = scope List<StringView>(values.mInputs.Keys);
			names.Sort(scope (a, b) => StringView.Compare(a, b, false));
			pattern.Error(scope $"Input operand ${names[0]} occurs in pattern but not in operands list!");
		}

		let resultNode = new:mAlloc TreePatternNode(this, def, children, TreePatternNode.GetResultCount(def, this));
		for (int i < resultCount)
		{
			resultNode.mTypes[i] = resultNodes[i].mTypes[0];
			resultNode.mResultIndices[i] = resultIndices[i];
		}
		// The other trees only tell about registers that are set.
		let first = pattern.mTrees[0];
		result.mSource = (!first.IsLeaf && (first.mOperator.Name == "set")) ? first.mChildren[first.mChildren.Length - 1].Clone(this) : first;
		result.mResult = resultNode;
		result.mImplicitResults.AddRange(values.mImplicitResults);
	}

	// Patterns

	void ReadPatterns()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("Pattern"))
		{
			let tree = def.GetDag("PatternToMatch");
			if (HasNullFragment(tree))
				continue;
			let source = scope TreePattern(this, def, tree, true);
			let instructions = def.GetList("ResultInstrs");
			if (instructions.Elements.IsEmpty)
				continue;
			let result = scope TreePattern(this, def, instructions, false);
			if (result.mTrees.Count != 1)
				result.Error("Cannot handle instructions producing instructions with temporaries yet!");
			let values = scope PatternValues();
			FindValues(source, source.mTrees[0], values);
			AddPattern(def, source, result, values.mImplicitResults, def.GetBit("GISelShouldIgnore"));
		}
	}

	/// Chooses a type for one result of an instruction that has several.
	bool ForceResultType(TreePattern pattern, TreePatternNode node)
	{
		if (node.IsLeaf)
			return false;
		for (let child in node.mChildren)
		{
			if (ForceResultType(pattern, child))
				return true;
		}
		if (!node.mOperator.IsSubClassOf("Instruction"))
			return false;
		for (var type in ref node.mTypes)
		{
			if (!type.IsEmpty && !type.IsConcrete(false) && mInfer.ForceArbitrary(pattern, ref type))
				return true;
		}
		return false;
	}

	/// Makes nodes of their own out of the transformations.
	TreePatternNode PromoteTransforms(TreePatternNode node)
	{
		if (let transform = node.mTransform)
		{
			node.mTransform = null;
			return new:mAlloc .(this, transform, scope TreePatternNode[](PromoteTransforms(node)), node.mTypes.Length);
		}
		for (var child in ref node.mChildren)
			child = PromoteTransforms(child);
		return node;
	}

	void AddPattern(Record def, TreePattern source, TreePattern result, List<Record> implicitResults, bool isIgnoredByGISel)
	{
		source.InlineFragments();
		result.InlineFragments();
		if (result.mTrees.Count != 1)
		{
			result.Error("Cannot use multi-alternative fragments in result pattern!");
			return;
		}

		bool isSourceInferred, isResultInferred, isChanging;
		repeat
		{
			isSourceInferred = source.InferTypes(source.NamedNodes);
			isResultInferred = result.InferTypes(source.NamedNodes);
			isChanging = false;
			let resultTree = result.mTrees[0];
			for (let tree in source.mTrees)
			{
				for (int i < Math.Min(resultTree.mTypes.Length, tree.mTypes.Length))
				{
					isChanging |= tree.UpdateType(i, resultTree.mTypes[i], result);
					isChanging |= resultTree.UpdateType(i, tree.mTypes[i], result);
				}
			}
			// The type between two instructions in the result may not matter.
			if (!isChanging && isSourceInferred && !isResultInferred)
				isChanging = ForceResultType(result, resultTree);
		}
		while (isChanging);
		if (!isSourceInferred)
			source.Error("Could not infer all types in pattern!");
		if (!isResultInferred)
		{
			source.Dump();
			result.Error("Could not infer all types in pattern result!");
		}

		let final = scope TreePattern(this, result.mRecord, PromoteTransforms(result.mTrees[0]), false);
		final.InferTypes();
		// Types can be impossible for this target. The pattern never matches then.
		if (!final.mTrees[0].IsPossible)
			return;
		for (let tree in source.mTrees)
		{
			if (tree.IsPossible)
				AddPattern(source, new .(def, def.GetList("Predicates"), tree, final.mTrees[0], implicitResults, def.GetInt("AddedComplexity"), def.mId, isIgnoredByGISel));
		}
	}

	/// Counts the uses of the names in a tree. The same names have to have the same types.
	static void CountNames(TreePattern pattern, TreePatternNode node, Dictionary<StringView, (TreePatternNode node, int count)> names)
	{
		if (!node.mName.IsEmpty)
		{
			if (!names.TryAdd(node.mName, let key, let value))
			{
				value.count++;
				if (!value.node.HasSameTypes(node))
					pattern.Error(scope $"repetition of value: ${node.mName} where different uses have different types!");
			}
			else
				*value = (node, 1);
		}
		for (let child in node.mChildren)
			CountNames(pattern, child, names);
	}

	/// Adds a pattern if it is sound.
	void AddPattern(TreePattern source, PatternToMatch pattern)
	{
		if (!pattern.mSource.CanMatch(this))
		{
			mRecords.mDiag.Warning(source.mRecord.mLocs, "Pattern can never match: Immediate value must be on the RHS of commutative operators!");
			delete pattern;
			return;
		}
		let complex = pattern.mSource.GetComplexPattern(this);
		if ((complex != null) && complex.mRootNodes.IsEmpty)
			source.Error("ComplexPattern at root must specify list of opcodes it could match");

		let sourceNames = scope Dictionary<StringView, (TreePatternNode node, int count)>(), resultNames = scope Dictionary<StringView, (TreePatternNode node, int count)>();
		CountNames(source, pattern.mSource, sourceNames);
		CountNames(source, pattern.mResult, resultNames);
		/// The first name that is missing on the other side.
		StringView FindMissing(Dictionary<StringView, (TreePatternNode node, int count)> names, Dictionary<StringView, (TreePatternNode node, int count)> others, bool isRepeatable)
		{
			StringView missing = "";
			for (let entry in names)
			{
				if (others.ContainsKey(entry.key) || (isRepeatable && (entry.value.count > 1)))
					continue;
				if (missing.IsEmpty || (StringView.Compare(entry.key, missing, false) < 0))
					missing = entry.key;
			}
			return missing;
		}
		let unknown = FindMissing(resultNames, sourceNames, false);
		if (!unknown.IsEmpty)
			source.Error(scope $"Pattern has input without matching name in output: ${unknown}");
		let unused = FindMissing(sourceNames, resultNames, true);
		if (!unused.IsEmpty)
			source.Error(scope $"Pattern has dead named input: ${unused}");
		mPatterns.Add(pattern);
	}

	/// Makes a pattern for each hardware mode out of those with types that depend on it.
	void ExpandModes()
	{
		if (mTarget.mModes.Count == 1)
			return;
		let patterns = scope List<PatternToMatch>();
		patterns.AddRange(mPatterns);
		mPatterns.Clear();
		void CollectModes(TreePatternNode node, HashSet<int> modes)
		{
			for (let type in node.mTypes)
			{
				for (let item in type.mItems)
					modes.Add(item.mode);
			}
			for (let child in node.mChildren)
				CollectModes(child, modes);
		}
		void Add(PatternToMatch pattern, int mode, StringView check)
		{
			let source = pattern.mSource.Clone(this), result = pattern.mResult.Clone(this);
			if (source.SelectMode(mode, mInfer) && result.SelectMode(mode, mInfer))
				mPatterns.Add(new .(pattern, source, result, NewId(), check));
		}
		for (let pattern in patterns)
		{
			let modes = scope HashSet<int>();
			if (pattern.mSource.HasTypeByHwMode)
				CollectModes(pattern.mSource, modes);
			if (pattern.mResult.HasTypeByHwMode)
				CollectModes(pattern.mResult, modes);
			if (modes.IsEmpty)
			{
				mPatterns.Add(pattern);
				continue;
			}
			// The default mode is that none of the other modes of the pattern applies.
			let defaultCheck = scope String();
			for (int mode = 1; mode < mTarget.mModes.Count; mode++)
			{
				if (!modes.Contains(mode))
					continue;
				let check = scope String();
				SubtargetFeatureInfo.EmitPredicateCheck(check, mTarget.mModes.mModes[mode - 1].GetListOfDefs("Predicates", .. scope .()));
				Add(pattern, mode, check);
				defaultCheck.AppendF($"{defaultCheck.IsEmpty ? "" : " && "}!({check})");
			}
			if (modes.Contains(0))
				Add(pattern, 0, defaultCheck);
			delete pattern;
		}
	}
}
