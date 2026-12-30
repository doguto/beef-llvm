// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/GlobalISelEmitter.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the instruction selector for generic machine instructions. It is made from the patterns for SelectionDAG.
class GlobalISelEmitter : MatchTableExecutorEmitter
{
	/// Tells why patterns are left out.
	public static bool sWarnsOnSkippedPatterns;
	/// Makes the selector tell which rules it uses.
	public static bool sInstrumentsCoverage;
	/// A file that tells which rules tests have used, or empty.
	public static StringView sCoverageFile;
	public static bool sOptimizesTable = true;

	String mClassName = new .() ~ delete _;
	CodeGenDAGPatterns mPatterns ~ delete _;
	List<Record> mFragments = new .() ~ delete _;
	/// The GINodeEquiv, GIComplexPatternEquiv and GISDNodeXFormEquiv records by what they replace.
	Dictionary<Record, Record> mNodes = new .() ~ delete _;
	Dictionary<Record, Record> mComplexPatterns = new .() ~ delete _;
	Dictionary<Record, Record> mTransforms = new .() ~ delete _;
	/// The operands that the C++ code of a fragment reads: how many are still to be found, and their places by name.
	int mMissingNamedOperands;
	Dictionary<StringView, int> mNamedOperands = new .() ~ delete _;
	/// Why the current pattern can't be used.
	String mReason = new .() ~ delete _;
	/// The rules that tests have used, or null.
	HashSet<uint64> mCoveredRules ~ delete _;

	ValueTypes Types => mPatterns.mTypes;
	CodeGenRegBank RegBank => mTarget.RegBank;
	BumpAllocator Alloc => mContext.mAlloc;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mPatterns = new .(mTarget);
		mContext = new .(mTarget);
		mClassName.AppendF($"{mTarget.Name}InstructionSelector");
	}

	public ~this()
	{
		delete mTarget;
	}

	protected override StringView ClassName => mClassName;

	/// Keeps why a pattern can't be used.
	bool Fail(StringView reason)
	{
		mReason.Set(reason);
		return false;
	}

	StringView Print(TreePatternNode node, String strBuffer) => node.ToString(Types, strBuffer);

	// Why patterns are not used

	/// A value of a field of a fragment and how it is explained.
	struct Property : this(StringView mField, bool mValue, StringView mText);

	void ExplainPredicates(TreePatternNode node, String text)
	{
		let loadsAndStores = Property[?](
			.("IsUnindexed", true, " unindexed"), .("IsNonExtLoad", true, " non-extload"), .("IsAnyExtLoad", true, " extload"),
			.("IsSignExtLoad", true, " sextload"), .("IsZeroExtLoad", true, " zextload"), .("IsTruncStore", false, " non-truncstore"), .("IsTruncStore", true, " truncstore"));
		let orderings = Property[?](
			.("IsAtomicOrderingMonotonic", true, " monotonic"), .("IsAtomicOrderingAcquire", true, " acquire"), .("IsAtomicOrderingRelease", true, " release"),
			.("IsAtomicOrderingAcquireRelease", true, " acq_rel"), .("IsAtomicOrderingSequentiallyConsistent", true, " seq_cst"),
			.("IsAtomicOrderingAcquireOrStronger", true, " >=acquire"), .("IsAtomicOrderingAcquireOrStronger", false, " <acquire"),
			.("IsAtomicOrderingReleaseOrStronger", true, " >=release"), .("IsAtomicOrderingReleaseOrStronger", false, " <release"));

		for (let call in node.mPredicates)
		{
			let predicate = call.mFunction;
			if (@call.Index > 0)
				text.Append(", ");
			text.Append(predicate.Def.Name);
			if (predicate.mIsAlwaysTrue)
				text.Append(" always-true");
			if (!predicate.ImmediateCode.IsEmpty)
				text.Append(" immediate");
			for (let item in loadsAndStores)
			{
				if (predicate.Has(item.mField, item.mValue))
					text.Append(item.mText);
			}
			if (predicate.MemoryType != null)
				text.AppendF($" MemVT={predicate.MemoryType.Name}");
			if (predicate.ScalarMemoryType != null)
				text.AppendF($" ScalarVT(MemVT)={predicate.ScalarMemoryType.Name}");
			if (predicate.AddressSpaces != null)
			{
				text.Append(" AddressSpaces=[");
				var separator = "";
				for (let value in predicate.AddressSpaces.Elements)
				{
					if (let number = value as IntInit)
					{
						text.AppendF($"{separator}{number.mValue}");
						separator = ", ";
					}
				}
				text.Append("]");
			}
			if (predicate.MinAlignment > 0)
				text.AppendF($" MinAlign={predicate.MinAlignment}");
			for (let item in orderings)
			{
				if (predicate.Has(item.mField, item.mValue))
					text.Append(item.mText);
			}
		}
	}

	static void ExplainOperator(Record op, String text)
	{
		if (op.IsSubClassOf("SDNode"))
			text.AppendF($" ({op.GetString("Opcode")})");
		else if (op.IsSubClassOf("Intrinsic"))
			text.AppendF($" (Operator is an Intrinsic, {op.Name})");
		else if (op.IsSubClassOf("ComplexPattern"))
			text.AppendF($" (Operator is an unmapped ComplexPattern, {op.Name})");
		else if (op.IsSubClassOf("SDNodeXForm"))
			text.AppendF($" (Operator is an unmapped SDNodeXForm, {op.Name})");
		else
			text.AppendF($" (Operator {op.Name} not understood)");
	}

	static bool IsAtomicWithOrdering(TreePredicateFn predicate)
	{
		return predicate.Has("IsAtomicOrderingMonotonic") || predicate.Has("IsAtomicOrderingAcquire") || predicate.Has("IsAtomicOrderingRelease")
			|| predicate.Has("IsAtomicOrderingAcquireRelease") || predicate.Has("IsAtomicOrderingSequentiallyConsistent")
			|| !predicate.Def.IsUnset("IsAtomicOrderingAcquireOrStronger") || !predicate.Def.IsUnset("IsAtomicOrderingReleaseOrStronger");
	}

	static bool IsSupported(TreePredicateFn predicate)
	{
		if (predicate.mIsAlwaysTrue || !predicate.ImmediateCode.IsEmpty || predicate.Has("HasNoUse") || predicate.Has("HasOneUse"))
			return true;
		if (predicate.Has("IsNonExtLoad") || predicate.Has("IsAnyExtLoad") || predicate.Has("IsSignExtLoad") || predicate.Has("IsZeroExtLoad"))
			return true;
		if (predicate.Has("IsTruncStore", false) || predicate.Has("IsTruncStore"))
			return true;
		let isLoadOrStore = predicate.Has("IsLoad") || predicate.Has("IsStore");
		let isAtomic = predicate.Has("IsAtomic");
		if ((isLoadOrStore || isAtomic) && (predicate.MemoryType != null))
			return true;
		if (isLoadOrStore && predicate.Has("IsUnindexed"))
			return true;
		if (isLoadOrStore || isAtomic)
		{
			if ((predicate.AddressSpaces != null) && (predicate.AddressSpaces.Count > 0))
				return true;
			if (predicate.MinAlignment > 0)
				return true;
		}
		return (isAtomic && IsAtomicWithOrdering(predicate)) || predicate.HasGISelCode;
	}

	/// Whether all predicates of the root of a pattern are supported.
	bool CheckRoot(TreePatternNode node, StringView name)
	{
		for (let call in node.mPredicates)
		{
			if (!IsSupported(call.mFunction))
				return Fail(scope $"{name} pattern root isn't a trivial operator (Has a predicate ({ExplainPredicates(node, .. scope .())}), first-failing:{call.mFunction.Def.Name})");
		}
		return true;
	}

	// Instructions to match

	void ReadEquivalents()
	{
		for (let rec in mRecords.GetAllDerivedDefinitions("GINodeEquiv"))
			mNodes[rec.GetDef("Node")] = rec;
		for (let rec in mRecords.GetAllDerivedDefinitions("GIComplexPatternEquiv"))
			mComplexPatterns[rec.GetDef("SelDAGEquivalent")] = rec;
		for (let rec in mRecords.GetAllDerivedDefinitions("GISDNodeXFormEquiv"))
			mTransforms[rec.GetDef("SelDAGEquivalent")] = rec;
	}

	CodeGenInstruction GetInstruction(StringView name) => mTarget.GetInstruction(mRecords.GetDef(name));

	/// Chooses the generic instruction for a node.
	CodeGenInstruction GetEquivalent(Record equivalent, TreePatternNode node)
	{
		StringView field = "I";
		if (!node.mChildren.IsEmpty && !equivalent.IsUnset("IfFloatingPoint") && node.mChildren[0].mTypes[0].IsSingleType && Types.mFloats[node.mChildren[0].mTypes[0].SingleType])
			field = "IfFloatingPoint";
		else if (!equivalent.IsUnset("IfConvergent") && node.GetIntrinsic(mPatterns).mIsConvergent)
			field = "IfConvergent";
		else
		{
			for (let call in node.mPredicates)
			{
				let predicate = call.mFunction;
				if (!predicate.Has("IsLoad") && !predicate.Has("IsAtomic"))
					continue;
				if (!equivalent.IsUnset("IfSignExtend") && predicate.Has("IsSignExtLoad"))
				{
					field = "IfSignExtend";
					break;
				}
				if (!equivalent.IsUnset("IfZeroExtend") && predicate.Has("IsZeroExtLoad"))
				{
					field = "IfZeroExtend";
					break;
				}
			}
		}
		return mTarget.GetInstruction(equivalent.GetDef(field));
	}

	/// Adds a check for the bytes in memory.
	bool AddMemorySize(TreePredicateFn predicate, InstructionMatcher matcher)
	{
		let type = LLTCodeGen.FromValueType(Types, Types.GetNumber(predicate.MemoryType));
		if (!type.IsValid)
			return Fail("MemVT could not be converted to LLT");
		// Types like i1 are rounded up.
		matcher.AddMemorySize((type.TotalSize + 7) / 8);
		return true;
	}

	/// Adds checks for a predicate that needs no C++ code. Tells whether that is possible.
	bool AddBuiltinPredicates(Record equivalent, TreePredicateFn predicate, InstructionMatcher matcher, out bool wasAdded)
	{
		wasAdded = true;
		let isLoad = predicate.Has("IsLoad"), isStore = predicate.Has("IsStore"), isAtomic = predicate.Has("IsAtomic");
		if (isLoad || isStore || isAtomic)
		{
			if (predicate.AddressSpaces != null)
			{
				let spaces = scope List<int>();
				for (let value in predicate.AddressSpaces.Elements)
				{
					let number = value as IntInit;
					if (number == null)
						return Fail("Address space is not an integer");
					spaces.Add((.)number.mValue);
				}
				if (!spaces.IsEmpty)
				{
					matcher.AddMemoryAddressSpace(spaces);
					return true;
				}
			}
			if (predicate.MinAlignment > 0)
			{
				matcher.AddMemoryAlignment((.)predicate.MinAlignment);
				return true;
			}
		}

		// G_LOAD stands for loads that don't extend and for those that extend with any bits.
		if (isLoad || isAtomic)
		{
			if (predicate.Has("IsNonExtLoad"))
			{
				matcher.AddMemoryVsLLTSize(false);
				return true;
			}
			if (predicate.Has("IsAnyExtLoad"))
			{
				matcher.AddMemoryVsLLTSize(true);
				return true;
			}
		}
		if (isStore)
		{
			if (predicate.Has("IsTruncStore"))
			{
				if (predicate.MemoryType != null)
					return AddMemorySize(predicate, matcher);
				matcher.AddMemoryVsLLTSize(true);
				return true;
			}
			if (predicate.Has("IsTruncStore", false))
				matcher.AddMemoryVsLLTSize(false);
		}

		// The opcode already tells these.
		if (!equivalent.IsUnset("IfSignExtend") && predicate.Has("IsSignExtLoad"))
			return true;
		if (!equivalent.IsUnset("IfZeroExtend") && predicate.Has("IsZeroExtLoad"))
			return true;
		if (predicate.Has("IsTruncStore", false))
			return true;

		if ((isLoad || isStore || isAtomic) && (predicate.MemoryType != null))
			return AddMemorySize(predicate, matcher);
		// G_LOAD and G_STORE are never indexed.
		if ((isLoad || isStore) && predicate.Has("IsUnindexed"))
			return true;

		if (isAtomic)
		{
			for (let ordering in StringView[?]("Monotonic", "Acquire", "Release", "AcquireRelease", "SequentiallyConsistent"))
			{
				if (predicate.Has(scope $"IsAtomicOrdering{ordering}"))
				{
					matcher.AddAtomicOrdering(ordering);
					return true;
				}
			}
		}
		for (let ordering in StringView[?]("Acquire", "Release"))
		{
			let field = scope $"IsAtomicOrdering{ordering}OrStronger";
			if (predicate.Def.IsUnset(field))
				continue;
			matcher.AddAtomicOrdering(ordering, predicate.Has(field) ? .OrStronger : .WeakerThan);
			return true;
		}
		wasAdded = false;
		return true;
	}

	/// Keeps the name of an operand that is only unique in a fragment.
	StringView GetScopedName(int scopeNumber, StringView name) => mPatterns.CopyText(scope $"pred:{scopeNumber}:{name}");

	/// Fills the matcher for the node of a pattern.
	bool ImportMatcher(RuleMatcher rule, InstructionMatcher matcher, TreePatternNode node, ref int rendererCount)
	{
		let old = rule.SetFlags(node.mGISelFlags);
		defer { rule.mIgnoresCopies = old; }

		Record equivalent = null;
		CodeGenInstruction instruction = null;
		if (node.IsLeaf)
		{
			if (!(node.mValue is IntInit))
				return Fail("Unable to deduce gMIR opcode to handle Src (which is a leaf)");
			matcher.AddOpcode(GetInstruction("G_CONSTANT"));
		}
		else
		{
			if (!mNodes.TryGetValue(node.mOperator, out equivalent))
				return Fail(scope $"Pattern operator lacks an equivalent Instruction{ExplainOperator(node.mOperator, .. scope .())}");
			instruction = GetEquivalent(equivalent, node);
			matcher.AddOpcode(instruction);
			// Atomic loads and stores have no opcodes of their own.
			if (equivalent.GetBit("CheckMMOIsNonAtomic"))
				matcher.AddAtomicOrdering("NotAtomic");
			else if (equivalent.GetBit("CheckMMOIsAtomic"))
				matcher.AddAtomicOrdering("Unordered", .OrStronger);
		}

		// Results only have names if they are those of the root, whose names are set later.
		int index = 0;
		for (let types in node.mTypes)
		{
			let isPointer = (instruction != null) && instruction.HasOperandProperty("OutOperandList", index, "IsPointer");
			if (matcher.AddOperand(index++, "", rendererCount).AddTypeCheck(types, isPointer, Types) case .Err(let error))
				return Fail(scope $"{error} for result of Src pattern operator");
		}

		for (let call in node.mPredicates)
		{
			let predicate = call.mFunction;
			if (predicate.mIsAlwaysTrue)
				continue;
			if (!predicate.ImmediateCode.IsEmpty)
			{
				matcher.AddImmediatePredicate(predicate);
				continue;
			}
			if (!AddBuiltinPredicates(equivalent, predicate, matcher, var wasAdded))
				return false;
			if (predicate.Has("HasNoUse"))
			{
				matcher.AddNoUse();
				wasAdded = true;
			}
			if (predicate.Has("HasOneUse"))
			{
				matcher.AddOneUse();
				wasAdded = true;
			}
			if (predicate.HasGISelCode)
			{
				if (predicate.mUsesOperands)
				{
					let arguments = predicate.mFragment.mArguments;
					mMissingNamedOperands = arguments.Count;
					for (let name in arguments)
						mNamedOperands[GetScopedName(call.mScope, name)] = @name.Index;
				}
				matcher.AddGenericPredicate(predicate);
				continue;
			}
			if (!wasAdded)
				return Fail(scope $"Src pattern child has predicate ({ExplainPredicates(node, .. scope .())})");
		}

		if (node.IsLeaf)
		{
			matcher.AddOperand(index++, node.mName, rendererCount).AddInteger(((IntInit)node.mValue).mValue, true);
			return true;
		}

		let name = instruction.Name;
		if ((name == "G_CONSTANT") || (name == "G_FCONSTANT") || (name == "G_FRAME_INDEX"))
		{
			// The operand is only there to get the number of operands right.
			matcher.AddOperand(index++, "", rendererCount);
			return true;
		}

		// Comparisons have their predicate first, not last.
		var childCount = node.mChildren.Length;
		let isFloatCompare = name == "G_FCMP";
		if ((isFloatCompare || (name == "G_ICMP")) && node.mChildren[childCount - 1].IsLeaf)
		{
			let child = node.mChildren[childCount - 1];
			let condition = child.LeafDef;
			if ((condition == null) || !condition.IsSubClassOf("CondCode"))
				return Fail("Unable to handle CondCode");
			let op = matcher.AddOperand(index++, child.mName, rendererCount);
			let predicate = condition.GetString(isFloatCompare ? "FCmpPredicate" : "ICmpPredicate");
			if (!predicate.IsEmpty)
			{
				op.AddComparePredicate(predicate);
				childCount--;
			}
		}

		let isIntrinsic = (name == "G_INTRINSIC") || (name == "G_INTRINSIC_W_SIDE_EFFECTS") || (name == "G_INTRINSIC_CONVERGENT") || (name == "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS");
		let intrinsic = node.GetIntrinsic(mPatterns);
		if (isIntrinsic && (intrinsic == null))
			return Fail("Expected IntInit containing intrinsic ID)");
		for (int i < childCount)
		{
			// An integer can be a register with a constant or the operand itself.
			var isImmediate = instruction.HasOperandProperty("InOperandList", i, "IsImmediate");
			// Patterns may use integers instead of pointers.
			var isPointer = instruction.HasOperandProperty("InOperandList", i, "IsPointer");
			if (isIntrinsic)
			{
				if (i == 0)
				{
					matcher.AddOperand(index++, node.mChildren[0].mName, rendererCount).AddIntrinsic(intrinsic);
					continue;
				}
				isPointer |= intrinsic.IsPointerParameter(i - 1);
				isImmediate |= intrinsic.IsImmediateParameter(i - 1);
			}
			if (!ImportChild(rule, matcher, node.mChildren[i], isPointer, isImmediate, index++, ref rendererCount))
				return false;
		}
		return true;
	}

	bool ImportComplexPattern(OperandMatcher op, Record def, ref int rendererCount)
	{
		if (!mComplexPatterns.TryGetValue(def, let equivalent))
			return Fail(scope $"SelectionDAG ComplexPattern ({def.Name}) not mapped to GlobalISel");
		op.AddComplexPattern(equivalent);
		rendererCount++;
		return true;
	}

	/// Adds the checks for an operand of a pattern.
	bool ImportChild(RuleMatcher rule, InstructionMatcher matcher, TreePatternNode child, bool isPointer, bool isImmediate, int index, ref int rendererCount)
	{
		let def = child.LeafDef;
		var name = child.mName;
		let isComplex = !child.IsLeaf && child.mOperator.IsSubClassOf("ComplexPattern");
		if (isComplex)
		{
			// Complex patterns with the same operands are the same operand.
			let text = scope String(child.mOperator.Name);
			for (let subOperand in child.mChildren)
				text.AppendF($":{subOperand.mName}");
			name = mPatterns.CopyText(text);
		}
		let isPhysReg = child.mName.IsEmpty && (def != null) && def.IsSubClassOf("Register");
		let op = isPhysReg ? matcher.AddPhysRegInput(def, index, rendererCount) : matcher.AddOperand(index, name, rendererCount);
		if (op.IsSameAsAnother)
			return true;
		if (child.mTypes.Length != 1)
			return Fail("Src pattern child has multiple results");

		// These have no type that could be checked.
		if (!child.IsLeaf)
		{
			if (child.mOperator.Name == "bb")
			{
				op.AddBasicBlock();
				return true;
			}
			if (child.mOperator.Name == "timm")
			{
				op.AddImmediate();
				for (let call in child.mPredicates)
				{
					if (!call.mFunction.ImmediateCode.IsEmpty)
						op.AddImmediatePredicate(call.mFunction);
				}
				return true;
			}
		}
		else if ((def != null) && def.IsSubClassOf("ValueType") && child.mName.IsEmpty)
		{
			// The type of (sext_inreg GPR:$foo, i8) is an operand with the number of bits.
			op.AddInteger(Types.GetScalarSize(Types.GetNumber(def)), true);
			return true;
		}
		if (!isImmediate && (op.AddTypeCheck(child.mTypes[0], isPointer, Types) case .Err(let error)))
			return Fail(scope $"{error} for Src operand ({Print(child, .. scope .())})");

		if ((mMissingNamedOperands > 0) && !child.mPredicateNames.IsEmpty)
		{
			let scopedName = GetScopedName(child.mPredicateNames[0].mScope, child.mPredicateNames[0].mName);
			op.AddRecordNamed(mNamedOperands.TryGetValue(scopedName, let place) ? place : 0, scopedName);
			mMissingNamedOperands--;
		}

		if (isComplex)
		{
			let renderer = rendererCount;
			if (!ImportComplexPattern(op, child.mOperator, ref rendererCount))
				return false;
			for (let subOperand in child.mChildren)
			{
				if (!subOperand.mName.IsEmpty && !rule.DefineComplexSubOperand(subOperand.mName, child.mOperator, renderer, @subOperand.Index, name, mReason))
					return false;
			}
			return true;
		}
		if (!child.IsLeaf)
		{
			let nested = op.AddInstruction(child.mName);
			if (nested == null)
				return Fail("Nested instruction cannot be the same as another operand");
			return ImportMatcher(rule, nested, child, ref rendererCount);
		}

		if (!child.mPredicates.IsEmpty)
		{
			for (let call in child.mPredicates)
			{
				if (!call.mFunction.HasGISelLeafCode)
					return Fail("Src pattern child has unsupported predicate");
				op.AddLeafPredicate(call.mFunction);
			}
			return true;
		}
		if (let number = child.mValue as IntInit)
		{
			op.AddInteger(number.mValue, isImmediate);
			return true;
		}
		if (def == null)
			return Fail("Src pattern child is an unsupported kind");
		if (def.IsSubClassOf("RegisterClassLike") || def.IsSubClassOf("RegisterOperand"))
		{
			op.AddRegisterBank(RegBank.GetRegClass(GetRegClassDef(def, true)));
			return true;
		}
		if (def.IsSubClassOf("Register"))
		{
			let type = child.mTypes[0].ToValueType(Types);
			defer delete type;
			let regClass = RegBank.GetMinimalPhysRegClass(def, type);
			if (regClass == null)
				return Fail("Could not determine physical register class of pattern source");
			op.AddRegisterBank(regClass);
			return true;
		}
		if (def.IsSubClassOf("ValueType"))
			return true;
		if (def.IsSubClassOf("ComplexPattern"))
			return ImportComplexPattern(op, def, ref rendererCount);
		if (def.IsSubClassOf("ImmLeaf"))
			return Fail("Src pattern child def is an unsupported tablegen class (ImmLeaf)");
		if (def.Name == "srcvalue")
			return true;
		let isAllOnes = def.Name == "immAllOnesV";
		if (isAllOnes || (def.Name == "immAllZerosV"))
		{
			let vector = op.AddInstruction(child.mName, false);
			vector.AddOpcode(GetInstruction("G_BUILD_VECTOR"), GetInstruction("G_BUILD_VECTOR_TRUNC"));
			if (vector.AddOperand(0, "", rendererCount).AddTypeCheck(child.mTypes[0], false, Types) case .Err(let reason))
				return Fail(scope $"{reason} for result of Src pattern operator");
			vector.AddVectorSplat(isAllOnes);
			return true;
		}
		return Fail("Src pattern child def is an unsupported tablegen class");
	}

	// Register classes

	/// The register class that a leaf stands for, or null. If the class depends on the hardware mode, it is that of the first mode if this is wanted, else null.
	Record GetRegClassDef(Record leaf, bool assumesFirstMode = false)
	{
		let def = (leaf == null) ? null : CodeGenTarget.AsRegClassLike(leaf);
		if ((def == null) || def.IsSubClassOf("RegisterClass"))
			return def;
		if (assumesFirstMode && def.IsSubClassOf("RegClassByHwMode"))
		{
			let modes = mTarget.mModes.GetSelect(def);
			return modes.IsEmpty ? null : modes[0].object;
		}
		return null;
	}

	CodeGenRegisterClass GetRegClassOfLeaf(TreePatternNode node)
	{
		let def = GetRegClassDef(node.LeafDef);
		return (def == null) ? null : RegBank.GetRegClass(def);
	}

	/// Finds the class that the result of a node of the new instructions has, or null.
	CodeGenRegisterClass InferRegClass(TreePatternNode node)
	{
		if (node.IsLeaf)
			return GetRegClassOfLeaf(node);
		return (!node.mTypes.IsEmpty && node.mOperator.IsSubClassOf("Instruction")) ? InferResultRegClass(node, 0) : null;
	}

	CodeGenRegisterClass InferResultRegClass(TreePatternNode node, int result)
	{
		let instruction = mTarget.GetInstruction(node.mOperator);
		switch (instruction.Name)
		{
		case "REG_SEQUENCE": return node.mChildren[0].IsLeaf ? GetRegClassOfLeaf(node.mChildren[0]) : null;
		case "COPY_TO_REGCLASS": return node.mChildren[1].IsLeaf ? GetRegClassOfLeaf(node.mChildren[1]) : null;
		case "INSERT_SUBREG": return InferSuperRegClass(node.mTypes[0], node.mChildren[0], node.mChildren[2]);
		case "SUBREG_TO_REG": return InferSuperRegClass(node.mTypes[0], node.mChildren[2]);
		case "EXTRACT_SUBREG":
			let superClass = InferRegClass(node.mChildren[0]);
			let index = GetSubRegIndex(node.mChildren[1]);
			if ((superClass == null) || (index == null))
				return null;
			return superClass.GetMatchingSubClassWithSubRegs(RegBank, index, ?, let subClass) ? subClass : null;
		}

		var def = instruction.mOperands[result].mDef;
		if (def.IsSubClassOf("RegisterOperand"))
			def = def.GetDef("RegClass");
		else if (!def.IsSubClassOf("RegClassByHwMode") && !def.IsSubClassOf("RegisterClass"))
			return null;
		if (def.IsSubClassOf("RegClassByHwMode"))
		{
			// The classes of all modes are assumed to have the same bank.
			let modes = mTarget.mModes.GetSelect(def);
			if (modes.IsEmpty)
				return null;
			def = modes[0].object;
		}
		return RegBank.GetRegClass(def);
	}

	/// Finds a class for a type that has a subregister.
	CodeGenRegisterClass InferSuperRegClass(TypeSetByHwMode types, TreePatternNode indexNode)
	{
		if (!types.IsConcrete(false))
			return null;
		let index = GetSubRegIndex(indexNode);
		if (index == null)
			return null;
		let type = types.ToValueType(Types);
		defer delete type;
		return RegBank.GetSuperRegForSubReg(type, index, true);
	}

	CodeGenRegisterClass InferSuperRegClass(TypeSetByHwMode types, TreePatternNode superRegNode, TreePatternNode indexNode) => InferRegClass(superRegNode) ?? InferSuperRegClass(types, indexNode);

	CodeGenSubRegIndex GetSubRegIndex(TreePatternNode node) => (node.LeafDef == null) ? null : RegBank.GetSubRegIndex(node.LeafDef);

	// New instructions

	/// The type of the first result of an instruction.
	bool GetResultType(TreePatternNode node, out LLTCodeGen type)
	{
		type = .();
		if (mTarget.GetInstruction(node.mOperator).mOperands.mDefCount == 0)
			return Fail("Dst pattern child needs a def");
		if (node.mTypes.IsEmpty)
			return Fail("Dst pattern child has no result");
		if (node.mTypes[0].IsSingleType)
			type = LLTCodeGen.FromValueType(Types, node.mTypes[0].SingleType);
		return type.IsValid || Fail("Dst operand has an unsupported type");
	}

	/// Adds an operand of a new instruction. New actions are inserted before a place, which can change.
	bool ImportRenderer(RuleMatcher rule, BuildMIAction build, TreePatternNode node, ref MatchAction place)
	{
		if (!node.mName.IsEmpty)
			return ImportNamedRenderer(rule, build, node);
		if (node.IsLeaf)
			return ImportLeafRenderer(rule, build, node, place);
		if (node.mOperator.IsSubClassOf("SDNodeXForm"))
		{
			let transform = node.mOperator;
			if (!mTransforms.TryGetValue(transform, let equivalent))
				return Fail(scope $"SDNodeXForm {transform.Name} does not have GISel equivalent");
			// Target constants have no instruction, only an operand.
			build.Add(new:Alloc CustomRenderer(equivalent, node.mChildren[0].mName, transform.GetDef("Opcode").Name == "timm"));
			return true;
		}
		if (!node.mOperator.IsSubClassOf("Instruction"))
			return Fail(scope $"unrecognized node {Print(node, .. scope .())}");

		if (!GetResultType(node, let type))
			return false;
		let temporary = rule.AllocateTemporary();
		rule.InsertAction(place, new:Alloc MakeTempRegisterAction(.(type), temporary, mContext.mTypes));
		build.Add(new:Alloc TempRegRenderer(temporary));
		return ImportNestedInstruction(rule, node, temporary, ref place);
	}

	bool ImportNamedRenderer(RuleMatcher rule, BuildMIAction build, TreePatternNode node)
	{
		let name = node.mName;
		if (rule.TryGetComplexSubOperand(name, let subOperand))
		{
			build.Add(new:Alloc ComplexPatternRenderer(name, subOperand.mRenderer, subOperand.mIndex));
			return true;
		}
		if (!node.IsLeaf)
		{
			switch (node.mOperator.Name)
			{
			case "imm", "fpimm": build.Add(new:Alloc CopyConstantRenderer(name, node.mOperator.Name == "fpimm"));
			case "bb", "timm", "tframeindex": build.Add(new:Alloc CopyRenderer(name));
			default: return Fail(scope $"node has unsupported operator {Print(node, .. scope .())}");
			}
			return true;
		}
		if (let def = node.LeafDef)
		{
			if (node.mTypes.Length != 1)
				return Fail(scope $"node does not have one result {Print(node, .. scope .())}");
			if (def.IsSubClassOf("ComplexPattern"))
			{
				if (!mComplexPatterns.ContainsKey(def))
					return Fail(scope $"ComplexPattern {def.Name} does not have GISel equivalent");
				build.Add(new:Alloc ComplexPatternRenderer(name, rule.GetOperand(name).mFirstRenderer));
				return true;
			}
			if (def.IsSubClassOf("RegisterOperand") && !def.IsUnset("GIZeroRegister"))
			{
				build.Add(new:Alloc CopyOrAddZeroRegRenderer(name, def.GetDef("GIZeroRegister")));
				return true;
			}
			if (def.IsSubClassOf("RegisterClassLike") || def.IsSubClassOf("RegisterOperand") || def.IsSubClassOf("ValueType"))
			{
				build.Add(new:Alloc CopyRenderer(name));
				return true;
			}
		}
		if (!rule.HasOperand(name))
			return Fail(scope $"could not find node ${name} in the source DAG");
		if (node.mValue is UnsetInit)
		{
			build.Add(new:Alloc CopyRenderer(name));
			return true;
		}
		return Fail(scope $"unsupported node {Print(node, .. scope .())}");
	}

	bool ImportLeafRenderer(RuleMatcher rule, BuildMIAction build, TreePatternNode node, MatchAction place)
	{
		if (let number = node.mValue as IntInit)
		{
			build.Add(new:Alloc ImmediateRenderer(number.mValue));
			return true;
		}
		if (let def = node.LeafDef)
		{
			if (def.IsSubClassOf("Register") || (def.Name == "zero_reg"))
			{
				build.Add(new:Alloc AddRegisterRenderer(def));
				return true;
			}
			if (def.Name == "undef_tied_input")
			{
				let type = node.mTypes[0].IsSingleType ? LLTCodeGen.FromValueType(Types, node.mTypes[0].SingleType) : LLTCodeGen();
				if (!type.IsValid)
					return Fail("unsupported type");
				let temporary = rule.AllocateTemporary();
				rule.InsertAction(place, new:Alloc MakeTempRegisterAction(.(type), temporary, mContext.mTypes));
				let undefined = rule.InsertAction(place, new:Alloc BuildMIAction(rule.AllocateResult(), GetInstruction("IMPLICIT_DEF")));
				undefined.Add(new:Alloc TempRegRenderer(temporary, true));
				build.Add(new:Alloc TempRegRenderer(temporary));
				return true;
			}
			if (def.IsSubClassOf("SubRegIndex"))
			{
				build.Add(new:Alloc ImmediateRenderer(RegBank.GetSubRegIndex(def).mEnumValue));
				return true;
			}
		}
		return Fail(scope $"unrecognized node {Print(node, .. scope .())}");
	}

	/// Inserts the action that builds an instruction.
	bool CreateInstruction(RuleMatcher rule, TreePatternNode node, MatchAction place, out BuildMIAction build)
	{
		build = null;
		let op = node.mOperator;
		if (!op.IsSubClassOf("Instruction"))
			return Fail(op.IsSubClassOf("ValueType") ? "Pattern operator isn't an instruction (it's a ValueType)" : "Pattern operator isn't an instruction");
		// These are copies to a certain class or from a subregister.
		let isCopy = (op.Name == "COPY_TO_REGCLASS") || (op.Name == "EXTRACT_SUBREG");
		build = rule.InsertAction(place, new:Alloc BuildMIAction(rule.AllocateResult(), isCopy ? GetInstruction("COPY") : mTarget.GetInstruction(op)));
		return true;
	}

	/// Adds the actions for the instruction that replaces the root.
	bool ImportRootInstruction(RuleMatcher rule, TreePatternNode node, out BuildMIAction build)
	{
		if (!CreateInstruction(rule, node, null, out build))
			return false;
		MatchAction place = build;
		for (let item in rule.mPhysRegOperands)
		{
			let copy = rule.InsertAction(place, new:Alloc BuildMIAction(rule.AllocateResult(), GetInstruction("COPY")));
			copy.Add(new:Alloc AddRegisterRenderer(item.reg, true));
			copy.Add(new:Alloc CopyPhysRegRenderer(item.reg));
			place = copy;
		}
		var definitionPlace = place;
		return ImportDefinitions(rule, build, node, true, ref definitionPlace) && ImportUses(rule, build, node, ref place);
	}

	/// Adds the actions for an instruction whose result is a new register.
	bool ImportNestedInstruction(RuleMatcher rule, TreePatternNode node, int temporary, ref MatchAction place)
	{
		if (!CreateInstruction(rule, node, place, let build))
			return false;
		build.Add(new:Alloc TempRegRenderer(temporary, true));
		var inner = rule.ActionBefore(build);
		if (!ImportDefinitions(rule, build, node, false, ref inner) || !ImportUses(rule, build, node, ref inner))
			return false;
		if (!ConstrainOperands(rule, build.mNumber, node, place))
			return false;
		place = inner;
		return true;
	}

	/// Adds the results of an instruction. The first one of a nested instruction is there already.
	bool ImportDefinitions(RuleMatcher rule, BuildMIAction build, TreePatternNode node, bool isRoot, ref MatchAction place)
	{
		let instruction = build.mOpcode;
		for (int i = isRoot ? 0 : 1; i < instruction.mOperands.mDefCount; i++)
		{
			let info = instruction.mOperands[i];
			let name = GetResultName(info.mName, .. scope .());
			if (isRoot && rule.HasOperand(name))
			{
				build.Add(new:Alloc CopyRenderer(rule.GetOperand(name).mName));
				continue;
			}
			// An unused result may be an optional physical register.
			if (info.mDef.IsSubClassOf("OptionalDefOperand"))
			{
				for (let value in mPatterns.GetDefaultOperand(info.mDef))
				{
					if (!value.IsLeaf)
						return Fail("optional def is not a leaf");
					let reg = value.LeafDef;
					if (reg == null)
						return Fail("optional def is not a record");
					if (!reg.IsSubClassOf("Register") && (reg.Name != "zero_reg"))
						return Fail("optional def is not a register");
					build.Add(new:Alloc AddRegisterRenderer(reg, true, true));
				}
				continue;
			}
			// Other unused results get a register that nothing reads.
			if (!node.mTypes[i].IsSingleType)
				return Fail("unsupported typeset");
			let type = LLTCodeGen.FromValueType(Types, node.mTypes[i].SingleType);
			if (!type.IsValid)
				return Fail("unsupported type");
			let temporary = rule.AllocateTemporary();
			place = rule.InsertAction(place, new:Alloc MakeTempRegisterAction(.(type), temporary, mContext.mTypes));
			build.Add(new:Alloc TempRegRenderer(temporary, true, null, true));
		}
		for (let reg in instruction.mImplicitDefs)
			build.SetDeadImplicitDef(reg);
		return true;
	}

	/// Adds the operands that an instruction reads.
	bool ImportUses(RuleMatcher rule, BuildMIAction build, TreePatternNode node, ref MatchAction place)
	{
		let instruction = build.mOpcode;
		let original = mTarget.GetInstruction(node.mOperator);
		if (original.Name == "EXTRACT_SUBREG")
			return ImportSubRegCopy(rule, build, node, ref place);
		var expected = node.mChildren.Length;
		if (original.Name == "REG_SEQUENCE")
		{
			if (!node.mChildren[0].IsLeaf)
				return Fail("REG_SEQUENCE child #0 is not a leaf");
			if (GetRegClassDef(node.mChildren[0].LeafDef) == null)
				return Fail("REG_SEQUENCE child #0 could not be coerced to a register class");
			if (expected % 2 == 0)
				return Fail("Malformed REG_SEQUENCE");
			for (int i = 1; i < expected; i += 2)
			{
				let index = GetSubRegIndex(node.mChildren[i + 1]);
				if (index == null)
					continue;
				if (!ImportRenderer(rule, build, node.mChildren[i], ref place))
					return false;
				build.Add(new:Alloc SubRegIndexRenderer(index));
			}
			return true;
		}

		var useCount = original.mOperands.Count - original.mOperands.mDefCount;
		if (original.Name == "COPY_TO_REGCLASS")
		{
			// The class is no operand of the copy.
			useCount--;
			expected--;
		}
		// Patterns can only give values for operands with defaults that come after all others.
		let operands = instruction.mOperands;
		var firstOverridable = operands.Count;
		while ((firstOverridable > original.mOperands.mDefCount) && mPatterns.HasDefault(operands[firstOverridable - 1].mDef))
			firstOverridable--;
		int child = 0, defaultCount = 0;
		for (int i < useCount)
		{
			let index = operands.mDefCount + i;
			let def = operands[index].mDef;
			if (mPatterns.HasDefault(def) && ((index < firstOverridable) || (child >= node.mChildren.Length)))
			{
				for (let value in mPatterns.GetDefaultOperand(def))
				{
					if (!ImportRenderer(rule, build, value, ref place))
						return false;
				}
				defaultCount++;
				continue;
			}
			if (!ImportRenderer(rule, build, node.mChildren[child++], ref place))
				return false;
		}
		if (defaultCount + expected != useCount)
			return Fail(scope $"Expected {useCount} used operands but found {expected} explicit ones and {defaultCount} default ones");
		return true;
	}

	/// Adds the operand of a copy that stands for EXTRACT_SUBREG.
	bool ImportSubRegCopy(RuleMatcher rule, BuildMIAction build, TreePatternNode node, ref MatchAction place)
	{
		if (!node.mChildren[1].IsLeaf)
			return Fail("EXTRACT_SUBREG child #1 is not a leaf");
		let index = GetSubRegIndex(node.mChildren[1]);
		if (index == null)
			return Fail("EXTRACT_SUBREG child #1 is not a subreg index");
		let value = node.mChildren[0];
		if (!value.IsLeaf)
		{
			// The instruction comes first, then the copy.
			if (!GetResultType(value, let type))
				return false;
			let temporary = rule.AllocateTemporary();
			rule.InsertAction(place, new:Alloc MakeTempRegisterAction(.(type), temporary, mContext.mTypes));
			var inner = place;
			if (!ImportNestedInstruction(rule, value, temporary, ref inner))
				return false;
			build.Add(new:Alloc TempRegRenderer(temporary, false, index));
			return true;
		}

		let def = GetRegClassDef(value.LeafDef);
		if (def == null)
			return Fail("EXTRACT_SUBREG child #0 could not be coerced to a register class");
		let regClass = RegBank.GetRegClass(def);
		if (regClass.GetMatchingSubClassWithSubRegs(RegBank, index, let superClass, ?) && (superClass != regClass))
			return Fail("EXTRACT_SUBREG requires an additional COPY");
		if (rule.TryGetComplexSubOperand(value.mName, let subOperand))
			build.Add(new:Alloc ComplexPatternRenderer(value.mName, subOperand.mRenderer, subOperand.mIndex, index));
		else
			build.Add(new:Alloc CopySubRegRenderer(value.mName, index));
		return true;
	}

	/// Restricts the registers of a new instruction to classes.
	bool ConstrainOperands(RuleMatcher rule, int number, TreePatternNode node, MatchAction place)
	{
		void Constrain(int operand, CodeGenRegisterClass cls) => rule.InsertAction(place, new:Alloc ConstrainToRegClassAction(number, operand, cls));

		switch (node.mOperator.Name)
		{
		case "COPY_TO_REGCLASS":
			let def = GetRegClassDef(node.mChildren[1].LeafDef);
			if (def == null)
				return Fail("COPY_TO_REGCLASS operand #1 isn't a register class");
			Constrain(0, RegBank.GetRegClass(def));
		case "EXTRACT_SUBREG":
			let source = InferRegClass(node.mChildren[0]);
			if (source == null)
				return Fail("Cannot infer register class from EXTRACT_SUBREG operand #0");
			let index = GetSubRegIndex(node.mChildren[1]);
			if (index == null)
				return Fail("EXTRACT_SUBREG child #1 is not a subreg index");
			if (!source.GetMatchingSubClassWithSubRegs(RegBank, index, let matching, let part))
				return Fail("subreg index is incompatible with inferred reg class");
			Constrain(0, part);
			Constrain(1, matching);
		case "INSERT_SUBREG":
			let subClass = InferRegClass(node.mChildren[1]);
			if (subClass == null)
				return Fail("Cannot infer register class from INSERT_SUBREG operand #1");
			let superClass = InferSuperRegClass(node.mTypes[0], node.mChildren[0], node.mChildren[2]);
			if (superClass == null)
				return Fail("Cannot infer register class for INSERT_SUBREG operand #0");
			Constrain(0, superClass);
			Constrain(1, superClass);
			Constrain(2, subClass);
		case "SUBREG_TO_REG":
			let subClass = InferRegClass(node.mChildren[1]);
			if (subClass == null)
				return Fail("Cannot infer register class from SUBREG_TO_REG child #1");
			let superClass = InferSuperRegClass(node.mTypes[0], node.mChildren[2]);
			if (superClass == null)
				return Fail("Cannot infer register class for SUBREG_TO_REG operand #0");
			Constrain(0, superClass);
			Constrain(2, subClass);
		case "REG_SEQUENCE":
			let superClass = InferRegClass(node.mChildren[0]);
			Constrain(0, superClass);
			for (int i = 1; i < node.mChildren.Length; i += 2)
			{
				let index = GetSubRegIndex(node.mChildren[i + 1]);
				if (index == null)
					return Fail("REG_SEQUENCE child is not a subreg index");
				if (!superClass.GetMatchingSubClassWithSubRegs(RegBank, index, ?, let subClass))
					mRecords.mDiag.Fatal(rule.mLocs, scope $"No registers of the class {superClass.mName} have the subregister {index.mName}");
				Constrain(i, subClass);
			}
		default:
			rule.InsertAction(place, new:Alloc ConstrainToDefinitionAction(number));
		}
		return true;
	}

	// Rules

	/// Appends the name of a result of the root, which differs from all names in patterns.
	static void GetResultName(StringView name, String strBuffer) => strBuffer.AppendF($"DstI[{name}]");

	/// Makes a rule from a pattern. Returns null if the pattern isn't supported.
	RuleMatcher ImportPattern(PatternToMatch pattern)
	{
		let score = pattern.GetComplexity(mPatterns);
		let rule = new:Alloc RuleMatcher(mContext, pattern.mRecord.mLocs);
		rule.mScore = score;
		rule.mActions.Add(new:Alloc DebugCommentAction(scope $"{Print(pattern.mSource, .. scope .())}  =>  {Print(pattern.mResult, .. scope .())}"));
		return ImportPattern(pattern, rule) ? rule : null;
	}

	bool ImportPattern(PatternToMatch pattern, RuleMatcher rule)
	{
		for (let predicate in pattern.GetPredicates(.. scope .()))
		{
			if (predicate.GetString("CondString").IsEmpty)
				continue;
			DeclareFeature(predicate);
			rule.mFeatures.Add(predicate);
		}
		if (!pattern.mModeCheck.IsEmpty)
			rule.mHwMode = DeclareHwMode(pattern.mModeCheck);

		let source = pattern.mSource, result = pattern.mResult;
		if (!CheckRoot(result, "Dst") || !CheckRoot(source, "Src"))
			return false;
		let root = new:Alloc InstructionMatcher(rule, source.mName);
		rule.SetFlags(pattern.mRecord);
		int rendererCount = 0;
		if (!ImportMatcher(rule, root, source, ref rendererCount))
			return false;

		if (result.IsLeaf)
		{
			let def = GetRegClassDef(result.LeafDef);
			if (def == null)
				return Fail("Dst pattern root isn't a known leaf");
			// The result is replaced by a copy of an operand.
			let regClass = RegBank.GetRegClass(def);
			let copy = GetInstruction("COPY");
			let op = root.GetOperand(0);
			op.mName = copy.mOperands[0].mName;
			rule.DefineOperand(op.mName, op);
			op.AddRegisterBank(regClass);
			let build = new:Alloc BuildMIAction(rule.AllocateResult(), copy);
			rule.mActions.Add(build);
			build.Add(new:Alloc CopyRenderer(op.mName));
			build.Add(new:Alloc CopyRenderer(result.mName));
			rule.mActions.Add(new:Alloc ConstrainToRegClassAction(0, 0, regClass));
			rule.mActions.Add(new:Alloc EraseInstAction(0));
			return true;
		}

		if (!result.mOperator.IsSubClassOf("Instruction"))
			return Fail("Pattern operator isn't an instruction");
		let instruction = mTarget.GetInstruction(result.mOperator);
		// Implicit results count, too, as patterns may have them.
		let explicitCount = instruction.mOperands.mDefCount, resultCount = explicitCount + instruction.mImplicitDefs.Count, sourceCount = source.mTypes.Length;
		if (resultCount < sourceCount)
		{
			if (resultCount != 0)
				return Fail(scope $"Src pattern result has more defs than dst MI ({sourceCount} def(s) vs {resultCount} def(s))");
			bool isUnused = false;
			for (let predicate in root.mPredicates)
				isUnused |= predicate.mKind == .NoUse;
			if (!isUnused)
				return Fail(scope $"Src pattern result has {sourceCount} def(s) without the HasNoUse predicate set to true but Dst MI has no def");
		}

		// The results must have the banks of the new instruction.
		for (int i < Math.Min(explicitCount, sourceCount))
		{
			let op = root.GetOperand(i);
			op.mName = mPatterns.CopyText(GetResultName(instruction.mOperands[i].mName, .. scope .()));
			rule.DefineOperand(op.mName, op);
			let regClass = InferResultRegClass(result, i);
			if (regClass == null)
				return Fail(scope $"Could not infer register class for result #{i} from pattern {Print(result, .. scope .())}");
			op.AddRegisterBank(regClass);
		}

		if (!ImportRootInstruction(rule, result, let build))
			return false;
		if (!pattern.mResultRegisters.IsEmpty)
			return Fail("Pattern defines a physical register");
		build.ChooseInstructionToMutate(rule);
		if (!ConstrainOperands(rule, build.mNumber, result, null))
			return false;
		rule.mActions.Add(new:Alloc EraseInstAction(0));
		return true;
	}

	bool HasBFloat(TreePatternNode node, int bfloat)
	{
		for (let types in node.mTypes)
		{
			if (!types.IsSingleType)
				continue;
			let type = types.SingleType;
			if ((Types.mVectors[type] ? Types.GetElementType(type) : type) == bfloat)
				return true;
		}
		for (let child in node.mChildren)
		{
			if (HasBFloat(child, bfloat))
				return true;
		}
		return false;
	}

	/// Reads which rules tests have used.
	bool ReadCoverage(List<uint8> data)
	{
		int position = 0;
		while (position < data.Count)
		{
			let start = position;
			while ((position < data.Count) && (data[position] != 0))
				position++;
			let name = StringView((char8*)data.Ptr + start, position - start);
			position++;
			// The numbers of the rules follow.
			if (position >= data.Count)
				return false;
			while (position < data.Count)
			{
				if (data.Count - position < 8)
					return false;
				uint64 number = 0;
				for (int i < 8)
					number |= (uint64)data[position + i] << (i * 8);
				position += 8;
				if (number == uint64.MaxValue)
					break;
				if (name == mTarget.Name)
					mCoveredRules.Add(number);
			}
		}
		return true;
	}

	public void Run(String os)
	{
		if (!sCoverageFile.IsEmpty)
		{
			mCoveredRules = new .();
			let data = scope List<uint8>();
			StringView warning = "";
			if (File.ReadAll(sCoverageFile, data) case .Err)
				warning = "Missing rule coverage data";
			else if (!ReadCoverage(data))
				warning = "Ignoring invalid or missing rule coverage data";
			if (!warning.IsEmpty)
			{
				mRecords.mDiag.Warning(warning);
				DeleteAndNullify!(mCoveredRules);
			}
		}
		ReadEquivalents();
		mFragments.AddRange(mRecords.GetAllDerivedDefinitions("PatFrags"));
		TableGenBackend.AppendSourceFileHeader(os, scope $"Global Instruction Selector for the {mTarget.Name} target");

		let bfloat = Types.GetNumber("bf16");
		for (let pattern in mPatterns.mPatterns)
		{
			// Half and bfloat are the same type for this selector.
			if (pattern.mIsIgnoredByGISel || HasBFloat(pattern.mSource, bfloat))
				continue;
			let rule = ImportPattern(pattern);
			if (rule == null)
			{
				if (sWarnsOnSkippedPatterns)
					mRecords.mDiag.Warning(pattern.mRecord.mLocs, scope $"Skipped pattern: {mReason}");
				continue;
			}
			if ((mCoveredRules != null) && !mCoveredRules.Contains((.)rule.mNumber))
				mRecords.mDiag.Warning(pattern.mRecord.mLocs, "Pattern is not covered by a test");
			mRules.Add(rule);
		}

		let complexMatchers = scope List<Record>(mRecords.GetAllDerivedDefinitions("GIComplexOperandMatcher").GetEnumerator());
		complexMatchers.Sort(scope (a, b) => StringView.Compare(a.Name, b.Name, false));
		let renderers = scope List<StringView>();
		for (let rec in mRecords.GetAllDerivedDefinitions("GICustomOperandRenderer"))
		{
			let func = rec.GetString("RendererFn");
			if (!renderers.Contains(func))
				renderers.Add(func);
		}
		renderers.Sort(scope (a, b) => StringView.Compare(a, b, false));

		StableSort.Sort(mRules, scope (a, b) =>
			{
				if (a.mScore != b.mScore)
					return b.mScore <=> a.mScore;
				return a.IsMoreImportantThan(b) ? -1 : b.IsMoreImportantThan(a) ? 1 : 0;
			});
		int temporaryCount = 0;
		for (let rule in mRules)
			temporaryCount = Math.Max(temporaryCount, rule.RendererCount);
		let table = scope MatchTable(sInstrumentsCoverage, false);
		BuildTable(table, sOptimizesTable);

		EmitPredicateBitset(os, "GET_GLOBALISEL_PREDICATE_BITSET");
		EmitTemporariesDeclaration(os, "GET_GLOBALISEL_TEMPORARIES_DECL");
		EmitTemporariesInit(os, temporaryCount, "GET_GLOBALISEL_TEMPORARIES_INIT");
		EmitImplementation(os, table, complexMatchers, renderers, "GET_GLOBALISEL_IMPL");
		EmitPredicatesDeclaration(os, "GET_GLOBALISEL_PREDICATES_DECL");
		EmitPredicatesInit(os, "GET_GLOBALISEL_PREDICATES_INIT");
	}

	// Parts of the class

	protected override void EmitAdditionalImplementation(String os)
	{
		os.AppendF($"bool {mClassName}::selectImpl(MachineInstr &I, CodeGenCoverage &CoverageInfo) const {{\n");
		os.Append("""
			  const PredicateBitset AvailableFeatures = getAvailableFeatures();
			  MachineIRBuilder B(I);
			  State.MIs.clear();
			  State.MIs.push_back(&I);

			  if (executeMatchTable(*this, State, ExecInfo, B, getMatchTable(), TII, MF->getRegInfo(), TRI, RBI, AvailableFeatures, &CoverageInfo)) {
			    return true;
			  }

			  return false;
			}


			""");
	}

	void EmitFragmentPredicates(String os, StringView field, StringView identifier, StringView type, StringView name, StringView arguments, StringView declarations, delegate bool(Record) filter)
	{
		let predicates = scope List<CodePredicate>();
		for (let fragment in mFragments)
		{
			if (filter(fragment))
				predicates.Add(.(fragment.Name, fragment.GetString(field)));
		}
		EmitPredicateFunction(os, identifier, type, name, arguments, declarations, predicates, "PatFrag predicates.");
	}

	protected override void EmitMIPredicates(String os)
	{
		EmitFragmentPredicates(os, "GISelPredicateCode", "MI", "const MachineInstr &", "MI", ", const MatcherState &State",
			"""
			  const MachineFunction &MF = *MI.getParent()->getParent();
			  const MachineRegisterInfo &MRI = MF.getRegInfo();
			  const auto &Operands = State.RecordedOperands;
			  (void)Operands;
			  (void)MRI;
			""", scope (fragment) => !fragment.GetString("GISelPredicateCode").IsEmpty);
	}

	protected override void EmitLeafPredicates(String os)
	{
		EmitFragmentPredicates(os, "GISelLeafPredicateCode", "MO", "const MachineOperand &", "MO", ", const MatcherState &State",
			"""
			  const auto &Operands = State.RecordedOperands;
			  Register Reg = MO.getReg();
			  (void)Operands;
			  (void)Reg;
			""", scope (fragment) => (fragment.GetValue("GISelLeafPredicateCode") != null) && !fragment.IsUnset("GISelLeafPredicateCode") && !fragment.GetString("GISelLeafPredicateCode").IsEmpty);
	}

	protected override void EmitImmediatePredicates(String os, StringView identifier, StringView type)
	{
		EmitFragmentPredicates(os, "ImmediateCode", identifier, type, "Imm", "", "", scope (fragment) =>
			{
				if (fragment.GetString("ImmediateCode").IsEmpty)
					return false;
				let isFloat = !fragment.IsUnset("IsAPFloat") && fragment.GetBit("IsAPFloat");
				let isInteger = fragment.GetBit("IsAPInt");
				return (identifier == "APFloat") ? isFloat : (identifier == "APInt") ? isInteger : (!isFloat && !isInteger);
			});
	}

	protected override void EmitSimplePredicates(String os)
	{
		os.AppendF($"bool {mClassName}::testSimplePredicate(unsigned) const {{\n    llvm_unreachable(\"{mClassName} does not support simple predicates!\");\n  return false;\n}}\n");
	}

	protected override void EmitCustomActions(String os)
	{
		os.AppendF($"bool {mClassName}::runCustomAction(unsigned, const MatcherState&, NewMIVector &) const {{\n    llvm_unreachable(\"{mClassName} does not support custom C++ actions!\");\n}}\n");
	}
}
