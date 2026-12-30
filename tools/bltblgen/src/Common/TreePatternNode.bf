// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TreePatternNode of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A predicate on a node.
struct TreePredicateCall : this(TreePredicateFn mFunction, int mScope)
{
	public static bool operator==(Self a, Self b) => (a.mFunction == b.mFunction) && (a.mScope == b.mScope);
}

/// The name that a node has as an operand of a predicate. The scope tells apart the uses of fragments.
struct ScopedName : this(int mScope, StringView mName);

/// A node of a pattern. Nodes live as long as the patterns of the target and can be shared between trees.
class TreePatternNode
{
	/// The types that each result can still have.
	public Span<TypeSetByHwMode> mTypes;
	/// The index of each result in the results of the pattern.
	public Span<int32> mResultIndices;
	/// The operator of an inner node.
	public Record mOperator;
	/// The value of a leaf.
	public Init mValue;
	/// The name given with ':$foo', or empty.
	public StringView mName;
	public Span<ScopedName> mPredicateNames;
	public Span<TreePredicateCall> mPredicates;
	/// The SDNodeXForm to apply to the node before it is used in the result, or null.
	public Record mTransform;
	public Span<TreePatternNode> mChildren;
	/// The GISelFlags record of the fragment that the node comes from, or null.
	public Record mGISelFlags;

	this(CodeGenDAGPatterns patterns, int resultCount)
	{
		mTypes = patterns.Allocate<TypeSetByHwMode>(resultCount);
		mResultIndices = patterns.Allocate<int32>(resultCount);
		for (int i < resultCount)
		{
			mTypes[i] = patterns.mInfer.mPool.mUnknown;
			mResultIndices[i] = (.)i;
		}
	}

	public this(CodeGenDAGPatterns patterns, Record op, Span<TreePatternNode> children, int resultCount) : this(patterns, resultCount)
	{
		mOperator = op;
		mChildren = patterns.Copy(children);
	}

	public this(CodeGenDAGPatterns patterns, Init value) : this(patterns, 1)
	{
		mValue = value;
	}

	/// A copy with other children.
	this(CodeGenDAGPatterns patterns, TreePatternNode other, Span<TreePatternNode> children)
	{
		mTypes = patterns.Copy(other.mTypes);
		mResultIndices = patterns.Copy(other.mResultIndices);
		mOperator = other.mOperator;
		mValue = other.mValue;
		mName = other.mName;
		mPredicateNames = other.mPredicateNames;
		mPredicates = other.mPredicates;
		mTransform = other.mTransform;
		mGISelFlags = other.mGISelFlags;
		mChildren = patterns.Copy(children);
	}

	public TreePatternNode WithChildren(CodeGenDAGPatterns patterns, Span<TreePatternNode> children) => new:(patterns.mAlloc) .(patterns, this, children);

	/// Copies the whole tree. The results of the copies are in order again.
	public TreePatternNode Clone(CodeGenDAGPatterns patterns)
	{
		let children = scope TreePatternNode[mChildren.Length];
		for (int i < children.Count)
			children[i] = mChildren[i].Clone(patterns);
		let copy = WithChildren(patterns, children);
		for (int i < copy.mResultIndices.Length)
			copy.mResultIndices[i] = (.)i;
		return copy;
	}

	public bool IsLeaf => mValue != null;
	/// The record that is the value of a leaf, or null.
	public Record LeafDef => (mValue as DefInit)?.mDef;

	public void AddPredicateName(CodeGenDAGPatterns patterns, ScopedName name) => mPredicateNames = patterns.Append(mPredicateNames, name);
	public void AddPredicate(CodeGenDAGPatterns patterns, TreePredicateCall call) => mPredicates = patterns.Append(mPredicates, call);

	public bool HasSamePredicates(TreePatternNode other)
	{
		if (mPredicates.Length != other.mPredicates.Length)
			return false;
		for (int i < mPredicates.Length)
		{
			if (mPredicates[i] != other.mPredicates[i])
				return false;
		}
		return true;
	}

	public bool HasSameTypes(TreePatternNode other)
	{
		if (mTypes.Length != other.mTypes.Length)
			return false;
		for (int i < mTypes.Length)
		{
			if (!mTypes[i].IsEquivalentTo(other.mTypes[i]))
				return false;
		}
		return true;
	}

	/// The number of results that a node with an operator has.
	public static int GetResultCount(Record op, CodeGenDAGPatterns patterns)
	{
		if (op.Name == "set")
			return 0;
		if (op.IsSubClassOf("Intrinsic"))
			return patterns.GetIntrinsic(op).mReturnTypes.Count;
		if (op.IsSubClassOf("SDNode"))
			return patterns.GetNodeInfo(op).mResultCount;
		if (op.IsSubClassOf("PatFrags"))
		{
			int count = 0;
			if (let fragment = patterns.GetFragmentIfRead(op))
			{
				for (let tree in fragment.mTrees)
					count = Math.Max(count, tree.mTypes.Length);
				return count;
			}
			// Fragments can refer to later ones.
			for (let fragment in op.GetList("Fragments").Elements)
			{
				let def = ((fragment as DagInit)?.Operator as DefInit)?.mDef;
				if (def == null)
					op.mRecords.mDiag.Fatal(op.mLocs, "Invalid Fragment");
				count = Math.Max(count, GetResultCount(def, patterns));
			}
			return count;
		}
		if (op.IsSubClassOf("Instruction"))
		{
			let instruction = patterns.mTarget.GetInstruction(op);
			int count = instruction.mOperands.mDefCount;
			for (int i < instruction.mOperands.mDefCount)
			{
				if (patterns.HasDefault(instruction.mOperands[i].mDef))
					count--;
			}
			// An implicit result counts if its type is known.
			if (patterns.mTarget.GetImplicitDefType(instruction) != patterns.mTypes.mOther)
				count++;
			return count;
		}
		if (op.IsSubClassOf("SDNodeXForm") || op.IsSubClassOf("ValueType") || op.IsSubClassOf("ComplexPattern"))
			return 1;
		op.mRecords.mDiag.Fatal(op.mLocs, scope $"Unhandled node '{op.Name}' in GetNumNodeResults");
	}

	public StringView ToString(ValueTypes types, String strBuffer)
	{
		if (IsLeaf)
			mValue.ToString(strBuffer);
		else
		{
			strBuffer.Append('(');
			if (mOperator != null)
				strBuffer.Append(mOperator.Name);
		}
		for (let type in mTypes)
		{
			strBuffer.Append(':');
			type.AppendTo(strBuffer, types);
		}
		if (!IsLeaf)
		{
			for (let child in mChildren)
			{
				strBuffer.Append((@child.Index == 0) ? " " : ", ");
				child.ToString(types, strBuffer);
			}
			strBuffer.Append(')');
		}
		for (let predicate in mPredicates)
		{
			strBuffer.Append("<<P:");
			if (predicate.mScope != 0)
				strBuffer.AppendF($"{predicate.mScope}:");
			predicate.mFunction.AppendName(strBuffer);
			strBuffer.Append(">>");
		}
		if (mTransform != null)
			strBuffer.AppendF($"<<X:{mTransform.Name}>>");
		if (!mName.IsEmpty)
			strBuffer.AppendF($":${mName}");
		for (let name in mPredicateNames)
			strBuffer.AppendF($":$pred:{name.mScope}:{name.mName}");
		return strBuffer;
	}

	/// Whether two trees are the same except for names. The names that are used several times have to match, though.
	public bool IsIsomorphicTo(TreePatternNode other, HashSet<StringView> repeatedNames)
	{
		if (this === other)
			return true;
		if ((IsLeaf != other.IsLeaf) || (mOperator != other.mOperator) || (mChildren.Length != other.mChildren.Length))
			return false;
		if ((mTransform != other.mTransform) || !HasSameTypes(other) || !HasSamePredicates(other))
			return false;
		if (IsLeaf)
		{
			if (mValue != other.mValue)
				return false;
			return !(mValue is DefInit) || (mName == other.mName) || !repeatedNames.Contains(mName);
		}
		for (int i < mChildren.Length)
		{
			if (!mChildren[i].IsIsomorphicTo(other.mChildren[i], repeatedNames))
				return false;
		}
		return true;
	}

	/// Replaces the formal arguments in the tree by their values.
	void SubstituteArguments(Dictionary<StringView, TreePatternNode> arguments)
	{
		for (var child in ref mChildren)
		{
			if (!child.IsLeaf)
				child.SubstituteArguments(arguments);
			else if ((child.mValue is UnsetInit) || (child.LeafDef?.Name == "node"))
			{
				if (!arguments.TryGetValue(child.mName, let argument))
					Runtime.FatalError(scope $"Couldn't find formal argument '{child.mName}'!");
				child = argument;
			}
		}
	}

	/// Adds the trees that result from replacing all fragments in this one by their alternatives.
	public void InlineFragments(TreePattern pattern, List<TreePatternNode> trees)
	{
		if (pattern.mHasError)
			return;
		if (mChildren.IsEmpty && (IsLeaf || !mOperator.IsSubClassOf("PatFrags")))
		{
			trees.Add(this);
			return;
		}
		let patterns = pattern.mPatterns;
		if ((mOperator == null) || !mOperator.IsSubClassOf("PatFrags"))
		{
			let alternatives = scope List<List<TreePatternNode>>();
			defer { ClearAndDeleteItems!(alternatives); }
			for (let child in mChildren)
			{
				let list = new List<TreePatternNode>();
				alternatives.Add(list);
				child.InlineFragments(pattern, list);
				if (list.IsEmpty)
					return;
			}
			for (let children in Combinations(alternatives))
				trees.Add(WithChildren(patterns, children));
			return;
		}

		let fragment = patterns.GetFragment(mOperator);
		if (fragment.mArguments.Count != mChildren.Length)
		{
			pattern.Error(scope $"'{mOperator.Name}' fragment requires {fragment.mArguments.Count} operands!");
			return;
		}
		let predicate = fragment.Predicate;
		let predicateScope = predicate.mUsesOperands ? patterns.AllocateScope() : 0;
		let arguments = scope Dictionary<StringView, TreePatternNode>();
		for (var child in mChildren)
		{
			let name = fragment.mArguments[@child.Index];
			if (predicateScope != 0)
			{
				child = child.Clone(patterns);
				child.AddPredicateName(patterns, .(predicateScope, name));
			}
			arguments[name] = child;
		}
		for (let alternative in fragment.mTrees)
		{
			let tree = alternative.Clone(patterns);
			if (!predicate.mIsAlwaysTrue)
				tree.AddPredicate(patterns, .(predicate, predicateScope));
			if (!arguments.IsEmpty)
				tree.SubstituteArguments(arguments);
			// The alternative can have fewer results than the fragment.
			tree.mName = mName;
			for (int i < tree.mTypes.Length)
				tree.UpdateType(i, mTypes[i], pattern);
			if (mOperator.IsSubClassOf("GISelFlags"))
				tree.mGISelFlags = mOperator;
			for (let call in mPredicates)
				tree.AddPredicate(patterns, call);
			// The arguments can have fragments, too.
			tree.InlineFragments(pattern, trees);
		}
	}

	/// All ways to choose a node from each list. The last choice changes first.
	public struct Combinations : IEnumerable<Span<TreePatternNode>>, IEnumerator<Span<TreePatternNode>>, IDisposable
	{
		List<List<TreePatternNode>> mAlternatives;
		int[] mIndices;
		TreePatternNode[] mNodes;
		bool mIsDone;

		public this(List<List<TreePatternNode>> alternatives)
		{
			mAlternatives = alternatives;
			mIndices = new int[alternatives.Count];
			mNodes = new TreePatternNode[alternatives.Count];
			mIsDone = false;
		}

		public void Dispose()
		{
			delete mIndices;
			delete mNodes;
		}

		public Self GetEnumerator() => this;

		public Result<Span<TreePatternNode>> GetNext() mut
		{
			if (mIsDone)
				return .Err;
			for (int i < mNodes.Count)
				mNodes[i] = mAlternatives[i][mIndices[i]];
			int position = mIndices.Count - 1;
			while ((position >= 0) && (++mIndices[position] == mAlternatives[position].Count))
				mIndices[position--] = 0;
			mIsDone = position < 0;
			return .Ok(mNodes);
		}
	}

	/// Narrows down the types of a result to those of a set from the pool. Whether anything has changed.
	public bool UpdateType(int result, TypeSetByHwMode types, TreePattern pattern)
	{
		let infer = pattern.mPatterns.mInfer;
		return infer.Merge(pattern, ref mTypes[result], infer.Expand(pattern, types));
	}

	public bool UpdateType(int result, int32 type, TreePattern pattern) => UpdateType(result, pattern.mPatterns.GetTypes(type), pattern);

	/// Narrows down the types of a result to those of an operand of an instruction.
	bool UpdateTypeFromOperand(int result, Record operand, TreePattern pattern)
	{
		if (operand.IsSubClassOf("unknown_class"))
			return false;
		let patterns = pattern.mPatterns;
		if (operand.IsSubClassOf("Operand"))
			return UpdateType(result, patterns.GetTypes(patterns.GetValueType(operand.GetDef("Type"))), pattern);
		let cls = CodeGenTarget.AsRegClassLike(operand);
		if (cls == null)
			operand.mRecords.mDiag.Fatal(operand.mLocs, scope $"Unknown operand type '{operand.Name}'");
		return UpdateType(result, patterns.GetRegClassTypes(cls, pattern), pattern);
	}

	public bool HasUnresolvedType
	{
		get
		{
			for (let type in mTypes)
			{
				if (!type.IsConcrete(true))
					return true;
			}
			for (let child in mChildren)
			{
				if (child.HasUnresolvedType)
					return true;
			}
			return false;
		}
	}

	/// Whether some type depends on the hardware mode.
	public bool HasTypeByHwMode
	{
		get
		{
			for (let type in mTypes)
			{
				if (!type.IsSimple)
					return true;
			}
			for (let child in mChildren)
			{
				if (child.HasTypeByHwMode)
					return true;
			}
			return false;
		}
	}

	/// Whether each result has a type in some mode.
	public bool IsPossible
	{
		get
		{
			for (let type in mTypes)
			{
				if (!type.IsPossible)
					return false;
			}
			for (let child in mChildren)
			{
				if (!child.IsPossible)
					return false;
			}
			return true;
		}
	}

	/// Leaves only the types of one mode. False if some result has none there.
	public bool SelectMode(int mode, TypeInfer infer)
	{
		for (var type in ref mTypes)
		{
			let simple = scope TypeSetByHwMode();
			simple.CopyFrom(type);
			simple.MakeSimple(mode);
			type = infer.mPool.Get(simple);
			if (type.mItems[0].value.IsEmpty)
				return false;
		}
		for (let child in mChildren)
		{
			if (!child.SelectMode(mode, infer))
				return false;
		}
		return true;
	}

	/// The types that the record of a leaf implies. Nothing is known about registers if isIgnoringRegisters is set.
	static TypeSetByHwMode GetImplicitTypes(Record def, bool isIgnoringRegisters, bool isUnnamed, TreePattern pattern)
	{
		let patterns = pattern.mPatterns;
		let types = patterns.mTypes;
		let unknown = patterns.mInfer.mPool.mUnknown;
		if (def.IsSubClassOf("RegisterOperand"))
			return isIgnoringRegisters ? unknown : patterns.GetRegClassTypes(def.GetDef("RegClass"), pattern);
		if (def.IsSubClassOf("RegisterClass"))
		{
			// Without a name it is the number of the class, as for COPY_TO_REGCLASS.
			if (isUnnamed)
				return patterns.GetTypes(types.GetNumber("i32"));
			return isIgnoringRegisters ? unknown : patterns.GetRegClassTypes(def, pattern);
		}
		if (def.IsSubClassOf("RegClassByHwMode"))
			return isIgnoringRegisters ? unknown : patterns.GetRegClassTypes(def, pattern);
		if (def.IsSubClassOf("PatFrags"))
			return unknown;
		if (def.IsSubClassOf("Register"))
			return isIgnoringRegisters ? unknown : patterns.GetRegisterTypes(def);
		if (def.IsSubClassOf("SubRegIndex"))
			return patterns.GetTypes(types.GetNumber("i32"));
		if (def.IsSubClassOf("ValueType"))
		{
			// Without a name it is the type itself, as for sext_inreg.
			if (isUnnamed)
				return patterns.GetTypes(types.mOther);
			return isIgnoringRegisters ? unknown : patterns.GetTypes(patterns.GetValueType(def));
		}
		if (def.IsSubClassOf("CondCode"))
			return patterns.GetTypes(types.mOther);
		if (def.IsSubClassOf("ComplexPattern"))
			return isIgnoringRegisters ? unknown : patterns.GetTypes(patterns.GetValueType(patterns.GetComplexPattern(def).mType));
		switch (def.Name)
		{
		case "node", "srcvalue", "zero_reg", "immAllOnesV", "immAllZerosV", "undef_tied_input":
			return unknown;
		default:
		}
		if (def.IsSubClassOf("Operand"))
			return patterns.GetTypes(patterns.GetValueType(def.GetDef("Type")));
		pattern.Error(scope $"Unknown node flavor used in pattern: {def.Name}");
		return patterns.GetTypes(types.mOther);
	}

	/// The intrinsic that the node calls, or null.
	public CodeGenIntrinsic GetIntrinsic(CodeGenDAGPatterns patterns)
	{
		if ((mOperator == null) || !patterns.IsIntrinsicNode(mOperator))
			return null;
		return patterns.mIntrinsics.mIntrinsics[(int)((IntInit)mChildren[0].mValue).mValue - 1];
	}

	/// The complex pattern of the node or leaf, or null.
	public ComplexPattern GetComplexPattern(CodeGenDAGPatterns patterns)
	{
		let def = IsLeaf ? LeafDef : mOperator;
		return ((def != null) && def.IsSubClassOf("ComplexPattern")) ? patterns.GetComplexPattern(def) : null;
	}

	/// The number of operands of a machine instruction that the node stands for.
	public int GetMachineOperandCount(CodeGenDAGPatterns patterns)
	{
		if (let complex = GetComplexPattern(patterns))
			return complex.mOperandCount;
		let def = LeafDef;
		if ((def != null) && def.IsSubClassOf("Operand"))
			return Math.Max(def.GetDag("MIOperandInfo").Count, 1);
		return 1;
	}

	/// Whether the node itself has a property.
	public bool HasProperty(SDNodeProperties property, CodeGenDAGPatterns patterns)
	{
		if (IsLeaf)
			return GetComplexPattern(patterns)?.mProperties.Has(property) ?? false;
		// The different nodes for intrinsics tell whether there is a chain.
		if (property != .HasChain)
		{
			if (let intrinsic = GetIntrinsic(patterns))
				return intrinsic.mProperties.Has(property);
		}
		return mOperator.IsSubClassOf("SDPatternOperator") && patterns.GetNodeInfo(mOperator).mProperties.Has(property);
	}

	/// Whether a node of the tree has a property.
	public bool TreeHasProperty(SDNodeProperties property, CodeGenDAGPatterns patterns)
	{
		if (HasProperty(property, patterns))
			return true;
		for (let child in mChildren)
		{
			if (child.TreeHasProperty(property, patterns))
				return true;
		}
		return false;
	}

	public bool IsCommutativeIntrinsic(CodeGenDAGPatterns patterns) => GetIntrinsic(patterns)?.mIsCommutative ?? false;

	bool IsOfClass(StringView cls) => (IsLeaf ? LeafDef : mOperator)?.IsSubClassOf(cls) ?? false;

	/// Applies all constraints on the types in the tree once. Whether anything has changed.
	public bool ApplyTypeConstraints(TreePattern pattern, bool isIgnoringRegisters)
	{
		if (pattern.mHasError)
			return false;
		if (IsLeaf)
			return ApplyLeafConstraints(pattern, isIgnoringRegisters);
		let patterns = pattern.mPatterns;
		if (let intrinsic = GetIntrinsic(patterns))
			return ApplyIntrinsicConstraints(intrinsic, pattern, isIgnoringRegisters);
		if (mOperator.IsSubClassOf("SDNode"))
		{
			let info = patterns.GetNodeInfo(mOperator);
			if ((info.mOperandCount >= 0) && (mChildren.Length != info.mOperandCount))
			{
				pattern.Error(scope $"{mOperator.Name} node requires exactly {info.mOperandCount} operands!");
				return false;
			}
			bool changed = ApplyChildConstraints(pattern, isIgnoringRegisters);
			changed |= info.ApplyConstraints(this, pattern);
			return changed;
		}
		if (mOperator.IsSubClassOf("Instruction"))
			return ApplyInstructionConstraints(pattern, isIgnoringRegisters);
		if (mOperator.IsSubClassOf("ComplexPattern"))
		{
			bool changed = false;
			if (!isIgnoringRegisters)
			{
				// Targets use untyped complex patterns with casts around them.
				let type = patterns.GetValueType(patterns.GetComplexPattern(mOperator).mType);
				if (!type.IsSimple || (type.mItems[0].value != patterns.mTypes.mUntyped))
					changed |= UpdateType(0, patterns.GetTypes(type), pattern);
			}
			return ApplyChildConstraints(pattern, isIgnoringRegisters) | changed;
		}
		if (!mOperator.IsSubClassOf("SDNodeXForm"))
		{
			pattern.Error(scope $"unknown node type '{mOperator.Name}' in input pattern");
			return false;
		}
		if (mChildren.Length != 1)
		{
			pattern.Error(scope $"Node transform '{mOperator.Name}' requires one operand!");
			return false;
		}
		return mChildren[0].ApplyTypeConstraints(pattern, isIgnoringRegisters);
	}

	bool ApplyChildConstraints(TreePattern pattern, bool isIgnoringRegisters)
	{
		bool changed = false;
		for (let child in mChildren)
			changed |= child.ApplyTypeConstraints(pattern, isIgnoringRegisters);
		return changed;
	}

	bool ApplyLeafConstraints(TreePattern pattern, bool isIgnoringRegisters)
	{
		bool changed = false;
		if (let def = LeafDef)
		{
			for (int i < mTypes.Length)
				changed |= UpdateType(i, GetImplicitTypes(def, isIgnoringRegisters, mName.IsEmpty, pattern), pattern);
			return changed;
		}
		let number = mValue as IntInit;
		if (number == null)
			return false;
		let types = pattern.mPatterns.mTypes;
		changed = pattern.mPatterns.mInfer.EnforceInteger(pattern, ref mTypes[0]);
		if (!mTypes[0].IsConcrete(false))
			return changed;
		for (let item in mTypes[0].mItems)
		{
			let type = item.value.First;
			if (type == types.mPointer)
				continue;
			let size = types.GetSize(type), value = number.mValue;
			if (!BeefLLVM.Support.MathExtras.IsIntN(size, value) && !BeefLLVM.Support.MathExtras.IsUIntN(size, (.)value))
			{
				pattern.Error(scope $"Integer value '{value}' is out of range for type 'MVT::{types.GetName(type)}'!");
				break;
			}
		}
		return changed;
	}

	bool ApplyIntrinsicConstraints(CodeGenIntrinsic intrinsic, TreePattern pattern, bool isIgnoringRegisters)
	{
		let types = pattern.mPatterns.mTypes;
		bool changed = false;
		for (let type in intrinsic.mReturnTypes)
			changed |= UpdateType(@type.Index, types.GetNumber(type.GetDef("VT")), pattern);
		if (mChildren.Length != intrinsic.mParameterTypes.Count + 1)
		{
			pattern.Error(scope $"Intrinsic '{intrinsic.mName}' expects {intrinsic.mParameterTypes.Count} operands, not {mChildren.Length - 1} operands!");
			return false;
		}
		// The first operand is the number of the intrinsic.
		changed |= mChildren[0].UpdateType(0, types.mPointer, pattern);
		for (let type in intrinsic.mParameterTypes)
		{
			let child = mChildren[@type.Index + 1];
			changed |= child.ApplyTypeConstraints(pattern, isIgnoringRegisters);
			changed |= child.UpdateType(0, types.GetNumber(type.GetDef("VT")), pattern);
		}
		return changed;
	}

	/// Checks the operands of REG_SEQUENCE: a register class and then pairs of a register and an index.
	bool CheckRegSequence(TreePattern pattern)
	{
		if (mChildren.Length < 3)
			pattern.Error("REG_SEQUENCE requires at least 3 operands!");
		else if (mChildren.Length % 2 == 0)
			pattern.Error("REG_SEQUENCE requires an odd number of operands!");
		else if (!mChildren[0].IsOfClass("RegisterClass"))
			pattern.Error("REG_SEQUENCE requires a RegisterClass for first operand!");
		else
		{
			for (int i = 2; i < mChildren.Length; i += 2)
			{
				if (!mChildren[i].IsOfClass("SubRegIndex"))
				{
					pattern.Error(scope $"REG_SEQUENCE requires a SubRegIndex for operand {i}!");
					return false;
				}
			}
			return true;
		}
		return false;
	}

	bool ApplyInstructionConstraints(TreePattern pattern, bool isIgnoringRegisters)
	{
		let patterns = pattern.mPatterns;
		let dagInstruction = patterns.GetInstruction(mOperator);
		let instruction = patterns.mTarget.GetInstruction(mOperator);
		let operands = instruction.mOperands;
		bool changed = false;
		let resultCount = Math.Min(operands.mDefCount, dagInstruction.mResults.Count);
		for (int i < resultCount)
			changed |= UpdateTypeFromOperand(i, dagInstruction.mResults[i], pattern);
		// Only the first implicit result can be used.
		if (!instruction.mImplicitDefs.IsEmpty)
		{
			let type = patterns.mTarget.GetImplicitDefType(instruction);
			if (type != patterns.mTypes.mOther)
				changed |= UpdateType(resultCount, type, pattern);
		}
		if (mOperator.Name == "INSERT_SUBREG")
		{
			changed |= UpdateType(0, mChildren[0].mTypes[0], pattern);
			changed |= mChildren[0].UpdateType(0, mTypes[0], pattern);
		}
		else if ((mOperator.Name == "REG_SEQUENCE") && !CheckRegSequence(pattern))
			return false;

		// The pattern can only give values for the operands with defaults at the end.
		let first = dagInstruction.mResults.Count;
		int overridable = operands.Count;
		while ((overridable > first) && patterns.HasDefault(operands[overridable - 1].mDef))
			overridable--;

		int childNumber = 0;
		TreePatternNode NextChild()
		{
			if (childNumber < mChildren.Length)
				return mChildren[childNumber++];
			pattern.Error(scope $"Instruction '{mOperator.Name}' expects more than the provided {mChildren.Length} operands!");
			return null;
		}
		for (int i = first; i < operands.Count; i++)
		{
			let operand = operands[i].mDef;
			if (patterns.HasDefault(operand) && ((i < overridable) || (childNumber >= mChildren.Length)))
				continue;
			var child = NextChild();
			if (child == null)
				return false;
			// Several nodes can provide the parts of one operand.
			if (operand.IsSubClassOf("Operand"))
			{
				let parts = operand.GetDag("MIOperandInfo");
				if ((parts.Count > 0) && (child.GetMachineOperandCount(patterns) < parts.Count))
				{
					for (int j < parts.Count)
					{
						if (j > 0)
						{
							child = NextChild();
							if (child == null)
								return false;
						}
						changed |= child.UpdateTypeFromOperand(0, ((DefInit)parts.Args[j]).mDef, pattern);
					}
					continue;
				}
			}
			changed |= child.UpdateTypeFromOperand(0, operand, pattern);
		}
		if (!operands.mIsVariadic && (childNumber != mChildren.Length))
		{
			pattern.Error(scope $"Instruction '{mOperator.Name}' was provided {mChildren.Length} operands but expected only {childNumber}!");
			return false;
		}
		return ApplyChildConstraints(pattern, isIgnoringRegisters) | changed;
	}

	public bool IsAllOnesOrZeros
	{
		get
		{
			let def = LeafDef;
			return (def != null) && ((def.Name == "immAllOnesV") || (def.Name == "immAllZerosV"));
		}
	}

	/// Whether the value only appears as the last operand of a commutative operation.
	bool IsOnlyLastOperand => (IsLeaf ? (mValue is IntInit) : (mOperator.Name == "imm")) || IsAllOnesOrZeros;

	/// Whether the DAG can have such a tree. Constants are always the last operand of commutative operations.
	public bool CanMatch(CodeGenDAGPatterns patterns)
	{
		if (IsLeaf)
			return true;
		for (let child in mChildren)
		{
			if (!child.CanMatch(patterns))
				return false;
		}
		if (mOperator.IsSubClassOf("Intrinsic") || mOperator.IsSubClassOf("ComplexPattern"))
			return true;
		let isIntrinsic = IsCommutativeIntrinsic(patterns);
		if ((patterns.GetNodeInfo(mOperator).mProperties.Has(.Commutative) || isIntrinsic) && !mChildren[mChildren.Length - 1].IsOnlyLastOperand)
		{
			for (int i = isIntrinsic ? 1 : 0; i < mChildren.Length - 1; i++)
			{
				if (mChildren[i].IsOnlyLastOperand)
					return false;
			}
		}
		return true;
	}

	/// Adds the instructions in the tree.
	public void GetInstructions(List<Record> instructions)
	{
		if (IsLeaf)
			return;
		if (mOperator.IsSubClassOf("Instruction"))
			instructions.Add(mOperator);
		for (let child in mChildren)
			child.GetInstructions(instructions);
	}
}
