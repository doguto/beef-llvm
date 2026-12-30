// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DAGISelMatcherGen.cpp
using System;
using System.Collections;
using BeefLLVM;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Turns a pattern into matchers that check for its source and create its result.
class MatcherGen
{
	PatternToMatch mPattern;
	CodeGenDAGPatterns mPatterns;
	ValueTypes mTypes;
	/// The source without its types. What inference doesn't find out about them has to be checked.
	TreePatternNode mUntyped;
	/// The numbers of the recorded values for names. The names that predicates use have a scope, other ones have 0.
	List<(ScopedName name, int32 slot)> mSlots = new .() ~ delete _;
	/// The first values for the names of operands of complex patterns, which can be used several times without being the same.
	Dictionary<StringView, int32> mComplexSlots = new .() ~ delete _;
	int32 mNextSlot;
	List<int32> mChains = new .() ~ delete _;
	List<(TreePatternNode node, int32 slot)> mComplexPatterns = new .() ~ delete _;
	List<(Record reg, int32 slot)> mPhysRegInputs = new .() ~ delete _;
	Matcher mFirst;
	Matcher mLast;

	this(PatternToMatch pattern, CodeGenDAGPatterns patterns)
	{
		mPattern = pattern;
		mPatterns = patterns;
		mTypes = patterns.mTypes;
		mUntyped = pattern.mSource.Clone(patterns);
		RemoveTypes(mUntyped);
		InferTypes();
	}

	/// Creates the matchers for a pattern. Null if there is no such variant.
	public static Matcher Convert(PatternToMatch pattern, int variant, CodeGenDAGPatterns patterns)
	{
		let gen = scope MatcherGen(pattern, patterns);
		if (!gen.EmitMatch(variant))
			return null;
		gen.EmitResult();
		return gen.mFirst;
	}

	void RemoveTypes(TreePatternNode node)
	{
		for (int i < node.mTypes.Length)
			node.mTypes[i] = mPatterns.mInfer.mPool.mUnknown;
		for (let child in node.mChildren)
			RemoveTypes(child);
	}

	void InferTypes()
	{
		// It is only for errors, which there can't be any more.
		let pattern = mPatterns.AnyFragment;
		while (mUntyped.ApplyTypeConstraints(pattern, true))
		{
		}
	}

	Matcher Add(Matcher.Kind kind)
	{
		let matcher = new:(mPatterns.mAlloc) Matcher(kind);
		if (mLast != null)
			mLast.mNext = matcher;
		else
			mFirst = matcher;
		mLast = matcher;
		return matcher;
	}

	Matcher AddRecord(StringView what)
	{
		let matcher = Add(.RecordNode);
		matcher.mComment = mPatterns.CopyText(what);
		matcher.mResult = mNextSlot;
		return matcher;
	}

	void AddCheckOpcode(SDNodeInfo info)
	{
		let matcher = Add(.CheckOpcode);
		matcher.mObject = info;
		matcher.mText = info.mEnumName;
	}

	/// Appends the text of a tree to an error message and ends the program.
	[NoReturn]
	void Fail(StringView message, TreePatternNode node) =>
		mPatterns.mRecords.mDiag.Fatal(scope $"{message}{node.ToString(mTypes, .. scope .())}");

	// Matching the source

	void MatchLeaf(TreePatternNode node)
	{
		let isRoot = node == mPattern.mSource;
		if (let number = node.mValue as IntInit)
		{
			// The check for the opcode is redundant, but lets the pattern take part in the switch over the opcodes.
			if (isRoot)
				AddCheckOpcode(mPatterns.GetNodeInfo("imm"));
			Add(.CheckInteger).mValue = number.mValue;
			return;
		}
		if (node.mValue is UnsetInit)
			return;
		let def = node.LeafDef;
		if (def == null)
			Fail("Unknown leaf kind: ", node);

		if (def.IsSubClassOf("ValueType"))
		{
			// With a name, this is any value of the type.
			if (node.mName.IsEmpty)
				Add(.CheckValueType).mType = mTypes.GetNumber(def);
		}
		else if (def.IsSubClassOf("RegisterClassLike") || def.IsSubClassOf("RegisterOperand") || def.IsSubClassOf("SubRegIndex") || (def.Name == "srcvalue"))
		{
			// These always match.
		}
		else if (def.IsSubClassOf("Register"))
		{
			AddRecord(scope $"physreg input {def.Name}");
			mPhysRegInputs.Add((def, mNextSlot++));
		}
		else if (def.IsSubClassOf("CondCode"))
			Add(.CheckCondCode).mText = def.Name;
		else if (def.IsSubClassOf("ComplexPattern"))
		{
			if (node.mName.IsEmpty)
				Fail("We expect complex pattern uses to have names: ", node);
			// They are checked after everything else.
			mComplexPatterns.Add((node, FindSlot(.(0, node.mName))));
		}
		else if (node.IsAllOnesOrZeros)
		{
			if (isRoot)
				AddCheckOpcode(mPatterns.GetNodeInfo(mTypes.mScalableVectors[node.mTypes[0].SingleType] ? "splat_vector" : "build_vector"));
			Add((def.Name == "immAllOnesV") ? .CheckImmAllOnesV : .CheckImmAllZerosV);
		}
		else
			Fail("Unknown leaf kind: ", node);
	}

	void MatchChild(int32 index, TreePatternNode node, TreePatternNode untyped)
	{
		Add(.MoveChild).mIndex = index;
		MatchNode(node, untyped);
		Add(.MoveParent);
	}

	void MatchOperator(TreePatternNode node, TreePatternNode untyped)
	{
		let op = node.mOperator;
		if (op.IsSubClassOf("ComplexPattern"))
		{
			// The same pattern with operands of the same names is the same value.
			let name = scope String(op.Name);
			for (let child in node.mChildren)
				name.AppendF($":{child.mName}");
			if (RecordOnce(ScopedName[?](.(0, mPatterns.CopyText(name)))))
				mComplexPatterns.Add((node, mNextSlot - 1));
			return;
		}

		let info = mPatterns.GetNodeInfo(op);
		let isRoot = node == mPattern.mSource;
		// Optimizations drop bits of a mask that don't matter, so masks need a special check.
		if (((op.Name == "and") || (op.Name == "or")) && node.mPredicates.IsEmpty && node.mChildren[1].mPredicates.IsEmpty)
		{
			let mask = node.mChildren[1].mValue as IntInit;
			if ((mask != null) && (MathExtras.PopCount((uint32)mask.mValue) != 1))
			{
				if (isRoot)
					AddCheckOpcode(info);
				Add((op.Name == "and") ? .CheckAndImm : .CheckOrImm).mValue = mask.mValue;
				MatchChild(0, node.mChildren[0], untyped.mChildren[0]);
				return;
			}
		}

		AddCheckOpcode(info);
		if (node.HasProperty(.MemOperand, mPatterns))
			Add(.RecordMemRef);
		int32 index = 0;
		if (node.HasProperty(.HasChain, mPatterns))
		{
			AddRecord(scope $"'{op.Name}' chained node");
			mChains.Add(mNextSlot++);
			// The chain is the first operand.
			index = 1;
			if (!isRoot && NeedsFoldingCheck(node))
				Add(.CheckFoldableChainNode);
		}
		if (!isRoot && node.HasProperty(.OutGlue, mPatterns))
			AddRecord(scope $"'{op.Name}' glue output node");
		if (node.HasProperty(.OptInGlue, mPatterns) || node.HasProperty(.InGlue, mPatterns))
			Add(.CaptureGlueInput);
		for (let child in node.mChildren)
			MatchChild(index++, child, untyped.mChildren[@child.Index]);
	}

	/// Whether merging a node with a chain into the root could make a cycle, which has to be checked in the DAG.
	bool NeedsFoldingCheck(TreePatternNode node)
	{
		let root = mPattern.mSource;
		bool isChildOfRoot = false;
		for (let child in root.mChildren)
			isChildOfRoot |= child == node;
		if (!isChildOfRoot || mPatterns.IsIntrinsicNode(root.mOperator))
			return true;
		let info = mPatterns.GetNodeInfo(root.mOperator);
		return (info.mOperandCount > 1) || info.mProperties.Has(.HasChain | .InGlue | .OptInGlue);
	}

	/// The number of the recorded value for a name, or -1.
	int32 FindSlot(ScopedName name)
	{
		for (let item in mSlots)
		{
			if ((item.name.mScope == name.mScope) && (item.name.mName == name.mName))
				return item.slot;
		}
		return -1;
	}

	/// Records the current node at the first use of its names, and later checks that it is the same. Whether it is the first use.
	bool RecordOnce(Span<ScopedName> names)
	{
		int32 slot = -1;
		for (let name in names)
		{
			if (slot < 0)
				slot = FindSlot(name);
		}
		let isNew = slot < 0;
		if (isNew)
		{
			let what = scope String();
			for (let name in names)
			{
				what.Append((@name.Index == 0) ? "$" : ",$");
				if (name.mScope != 0)
					what.AppendF($"pred:{name.mScope}:");
				what.Append(name.mName);
			}
			AddRecord(what);
			slot = mNextSlot++;
		}
		else
			Add(.CheckSame).mSlot = slot;
		for (let name in names)
		{
			if (FindSlot(name) < 0)
				mSlots.Add((name, slot));
		}
		return isNew;
	}

	void MatchNode(TreePatternNode node, TreePatternNode untyped)
	{
		// The types that inference doesn't know yet need a check, from which others may follow.
		let checkedResults = scope List<int32>();
		for (int32 i = 0; i < untyped.mTypes.Length; i++)
		{
			if (untyped.mTypes[i].IsEquivalentTo(node.mTypes[i]))
				continue;
			untyped.mTypes[i] = node.mTypes[i];
			InferTypes();
			checkedResults.Add(i);
		}

		let names = scope List<ScopedName>();
		if (!node.mName.IsEmpty)
			names.Add(.(0, node.mName));
		names.AddRange(node.mPredicateNames);
		if (!names.IsEmpty && !RecordOnce(names))
			return;

		if (node.IsLeaf)
			MatchLeaf(node);
		else
			MatchOperator(node, untyped);

		for (let call in node.mPredicates)
		{
			let slots = scope List<int32>();
			if (call.mFunction.mUsesOperands)
			{
				for (let argument in call.mFunction.mFragment.mArguments)
					slots.Add(FindSlot(.(call.mScope, argument)));
			}
			let matcher = Add(.CheckPredicate);
			matcher.mObject = call.mFunction;
			matcher.mSlots = mPatterns.Copy<int32>(slots);
		}
		for (let result in checkedResults)
		{
			let matcher = Add(.CheckType);
			matcher.mIndex = result;
			matcher.mType = node.mTypes[result].SingleType;
		}
	}

	/// Creates the matchers for the source. Only complex patterns at the root have several variants, one for each opcode that they can match.
	bool EmitMatch(int variant)
	{
		let source = mPattern.mSource;
		if (let complex = source.GetComplexPattern(mPatterns))
		{
			if (variant >= complex.mRootNodes.Count)
				return false;
			AddCheckOpcode(mPatterns.GetNodeInfo(complex.mRootNodes[variant]));
		}
		else if (variant > 0)
			return false;
		MatchNode(source, mUntyped);

		let condition = mPattern.AppendPredicateCheck(.. scope .());
		if (!condition.IsEmpty)
			Add(.CheckPatternPredicate).mText = mPatterns.CopyText(condition);

		// These are expensive, so they come last.
		for (let item in mComplexPatterns)
		{
			let node = item.node;
			if (node.IsLeaf)
				mComplexSlots[node.mName] = mNextSlot;
			else
			{
				int32 slot = mNextSlot;
				for (let child in node.mChildren)
				{
					mComplexSlots[child.mName] = slot;
					slot += (.)child.GetMachineOperandCount(mPatterns);
				}
			}
			let complex = node.GetComplexPattern(mPatterns);
			let matcher = Add(.CheckComplexPat);
			matcher.mObject = complex;
			matcher.mSlot = item.slot;
			matcher.mComment = node.mName;
			matcher.mResult = mNextSlot;
			mNextSlot += (.)complex.mOperandCount;
			// The chain comes after the operands.
			if (complex.mProperties.Has(.HasChain))
				mChains.Add(mNextSlot++);
		}
		return true;
	}

	// Creating the result

	void EmitNamed(TreePatternNode node, List<int32> results)
	{
		let count = node.GetMachineOperandCount(mPatterns);
		if (!mComplexSlots.TryGetValue(node.mName, var slot))
		{
			slot = FindSlot(.(0, node.mName));
			if (slot < 0)
				Fail("Variable referenced but not defined: ", node);
			// Constants become target constants, which are not selected again for other users.
			if (!node.IsLeaf && ((node.mOperator.Name == "imm") || (node.mOperator.Name == "fpimm")))
			{
				let matcher = Add(.EmitConvertToTarget);
				matcher.mSlot = slot;
				AddResult(matcher, results);
				return;
			}
		}
		for (int i < count)
			results.Add(slot + (.)i);
	}

	/// Lets a matcher record one value.
	void AddResult(Matcher matcher, List<int32> results)
	{
		matcher.mResult = mNextSlot;
		results.Add(mNextSlot++);
	}

	void EmitNumber(StringView text, int64 value, int32 type, List<int32> results)
	{
		let matcher = Add(.EmitInteger);
		matcher.mText = text;
		matcher.mValue = value;
		matcher.mType = type;
		AddResult(matcher, results);
	}

	void EmitLeaf(TreePatternNode node, List<int32> results)
	{
		if (let number = node.mValue as IntInit)
		{
			let type = node.mTypes[0].SingleType;
			let size = mTypes.GetSize(type);
			int64 value = number.mValue;
			if ((size > 0) && (size < 64))
				value = (value << (64 - size)) >> (64 - size);
			EmitNumber("", value, type, results);
			return;
		}
		if (var def = node.LeafDef)
		{
			let bank = mPatterns.mTarget.RegBank;
			if (def.IsSubClassOf("Register") || (def.Name == "zero_reg"))
			{
				let matcher = Add(.EmitRegister);
				matcher.mObject = def.IsSubClassOf("Register") ? bank.GetReg(def) : null;
				matcher.mType = node.mTypes[0].SingleType;
				AddResult(matcher, results);
				return;
			}
			if (def.Name == "undef_tied_input")
			{
				let matcher = Add(.EmitNode);
				matcher.mObject = mPatterns.mTarget.GetInstruction(mPatterns.mRecords.GetDef("IMPLICIT_DEF"));
				matcher.mTypes = mPatterns.Copy(Span<int32>(scope int32[](node.mTypes[0].SingleType)));
				AddResult(matcher, results);
				return;
			}
			let int32Type = mTypes.GetNumber("i32");
			// These are for the instructions that work with subregisters.
			if (def.IsSubClassOf("RegisterOperand"))
				def = def.GetDef("RegClass");
			if (def.IsSubClassOf("RegisterClass"))
			{
				let cls = bank.GetRegClass(def);
				let name = cls.AppendQualifiedName(.. scope .());
				name.Append("RegClassID");
				EmitNumber(mPatterns.CopyText(name), cls.mEnumValue, int32Type, results);
				return;
			}
			if (def.IsSubClassOf("SubRegIndex"))
			{
				EmitNumber(mPatterns.CopyText(CodeGenTarget.AppendQualifiedName(.. scope .(), def)), bank.GetSubRegIndex(def).mEnumValue, int32Type, results);
				return;
			}
		}
		Fail("unhandled leaf node: ", node);
	}

	bool AccessesMemory(Record def)
	{
		let instruction = mPatterns.mTarget.GetInstruction(def);
		return (instruction.mMayLoad ?? false) || (instruction.mMayStore ?? false);
	}

	/// The number of instructions in a result that may load or store.
	int CountMemoryAccesses(TreePatternNode node)
	{
		if (node.IsLeaf || !node.mOperator.IsSubClassOf("Instruction"))
			return 0;
		int count = AccessesMemory(node.mOperator) ? 1 : 0;
		for (let child in node.mChildren)
			count += CountMemoryAccesses(child);
		return count;
	}

	/// The type of the first class with a register.
	int32 GetRegisterType(Record def)
	{
		let bank = mPatterns.mTarget.RegBank;
		let reg = bank.GetReg(def);
		for (let cls in bank.mRegClasses)
		{
			if (cls.Contains(reg))
				return cls.mTypes[0].mItems[0].value;
		}
		return mTypes.mOther;
	}

	/// Adds the registers that the pattern sets, except for the one that is already known from the instruction.
	void GetPhysRegResults(CodeGenInstruction instruction, List<Record> registers)
	{
		Record known = null;
		if ((instruction != null) && (mPatterns.mTarget.GetImplicitDefType(instruction) != mTypes.mOther))
			known = instruction.mImplicitDefs[0];
		for (let reg in mPattern.mResultRegisters)
		{
			if (reg.IsSubClassOf("Register") && (reg != known))
				registers.Add(reg);
		}
	}

	void EmitOperands(TreePatternNode node, CodeGenInstruction instruction, List<int32> slots)
	{
		let resultCount = mPatterns.GetInstruction(node.mOperator).mResults.Count;
		let operands = instruction.mOperands;
		// The pattern can only give values for the default operands behind the last one that has no default.
		int overridable = operands.Count;
		while ((overridable > resultCount) && mPatterns.HasDefault(operands[overridable - 1].mDef))
			overridable--;

		int child = 0;
		for (int i = resultCount; i < operands.Count; i++)
		{
			let def = operands[i].mDef;
			if (mPatterns.HasDefault(def) && ((i < overridable) || (child >= node.mChildren.Length)))
			{
				for (let value in mPatterns.GetDefaultOperand(def))
					EmitOperand(value, slots);
				continue;
			}
			// Several children can make up the operand, but one of them can also stand for several parts.
			int partCount = 1;
			if (def.IsSubClassOf("Operand"))
				partCount = Math.Max(def.GetDag("MIOperandInfo").Count, 1);
			let end = slots.Count + partCount;
			while (slots.Count < end)
			{
				if (child >= node.mChildren.Length)
					Fail("Too few operands: ", node);
				let value = node.mChildren[child++];
				let start = slots.Count;
				EmitOperand(value, slots);
				// Only the first result of an instruction is used.
				if (!value.IsLeaf && value.mOperator.IsSubClassOf("Instruction"))
					slots.RemoveRange(start + 1, slots.Count - start - 1);
			}
		}
		if (operands.mIsVariadic)
		{
			for (; child < node.mChildren.Length; child++)
				EmitOperand(node.mChildren[child], slots);
		}
	}

	void EmitInstruction(TreePatternNode node, List<int32> results)
	{
		let instruction = mPatterns.mTarget.GetInstruction(node.mOperator);
		let source = mPattern.mSource;
		let isRoot = node == mPattern.mResult;
		Matcher.NodeFlags flags = .None;
		if (isRoot)
		{
			if (source.TreeHasProperty(.OptInGlue, mPatterns) || source.TreeHasProperty(.InGlue, mPatterns))
				flags |= .HasInGlue;
			if (source.TreeHasProperty(.OutGlue, mPatterns))
				flags |= .HasOutGlue;
		}

		let slots = scope List<int32>();
		EmitOperands(node, instruction, slots);

		if (isRoot && !mPhysRegInputs.IsEmpty)
		{
			for (let input in mPhysRegInputs)
			{
				let matcher = Add(.EmitCopyToReg);
				matcher.mSlot = input.slot;
				matcher.mObject = mPatterns.mTarget.RegBank.GetReg(input.reg);
			}
			// The copies are glued to the instruction.
			flags |= .HasInGlue;
		}

		let types = scope List<int32>();
		for (let type in node.mTypes)
			types.Add(type.SingleType);
		if (isRoot)
		{
			for (let reg in GetPhysRegResults(instruction, .. scope .()))
				types.Add(GetRegisterType(reg));
		}

		if (source.TreeHasProperty(.MemOperand, mPatterns))
		{
			// If just one instruction accesses memory, it gets the memory operands, or else the root does.
			let count = CountMemoryAccesses(mPattern.mResult);
			let isAccess = AccessesMemory(node.mOperator);
			if ((isAccess && (count == 1)) || (isRoot && (isAccess || (count != 1))))
				flags |= .HasMemRefs;
		}
		if (source.TreeHasProperty(.HasChain, mPatterns))
		{
			let def = instruction.mDef;
			if ((instruction.mIsChainInferred ? instruction.mHasChain : isRoot) || def.GetBit("hasCtrlDep") || AccessesMemory(def) ||
				def.GetBit("canFoldAsLoad") || (instruction.mHasSideEffects ?? false))
				flags |= .HasChain;
		}

		let matcher = Add(.EmitNode);
		matcher.mObject = instruction;
		matcher.mTypes = mPatterns.Copy<int32>(types);
		matcher.mSlots = mPatterns.Copy<int32>(slots);
		matcher.mFlags = flags;
		// The operands of a variadic node that the pattern doesn't mention go to the instruction.
		if (isRoot && source.HasProperty(.Variadic, mPatterns))
			matcher.mFixedOperandCount = (.)source.mChildren.Length;
		matcher.mResult = mNextSlot;
		for (let type in types)
		{
			if ((type == mTypes.mOther) || (type == mTypes.mGlue))
				break;
			results.Add(mNextSlot++);
		}
	}

	/// Creates a value for an operand, and adds the numbers of the values it consists of.
	void EmitOperand(TreePatternNode node, List<int32> results)
	{
		if (!node.mName.IsEmpty)
			EmitNamed(node, results);
		else if (node.IsLeaf)
			EmitLeaf(node, results);
		else if (node.mOperator.IsSubClassOf("Instruction"))
			EmitInstruction(node, results);
		else if (node.mOperator.IsSubClassOf("SDNodeXForm"))
		{
			let slots = scope List<int32>();
			EmitOperand(node.mChildren[0], slots);
			let matcher = Add(.EmitNodeXForm);
			matcher.mSlot = slots[0];
			matcher.mObject = node.mOperator;
			AddResult(matcher, results);
		}
		else
		{
			Console.Error.Write(scope $"Unknown result node to emit code for: {node.ToString(mTypes, .. scope .())}\n");
			mPatterns.mRecords.mDiag.Fatal("Unknown node in result pattern!");
		}
	}

	void EmitResult()
	{
		if (!mChains.IsEmpty)
			Add(.EmitMergeInputChains).mSlots = mPatterns.Copy<int32>(mChains);

		let result = mPattern.mResult;
		let slots = scope List<int32>();
		EmitOperand(result, slots);

		// The instruction can have more results than the source needs.
		CodeGenInstruction instruction = null;
		if (!result.IsLeaf && result.mOperator.IsSubClassOf("Instruction"))
			instruction = mPatterns.mTarget.GetInstruction(result.mOperator);
		let count = mPattern.mSource.mTypes.Length + GetPhysRegResults(instruction, .. scope .()).Count;
		let results = scope List<int32>();
		for (int i < count)
		{
			let index = (i < result.mResultIndices.Length) ? result.mResultIndices[i] : i;
			// Some patterns of AMDGPU match a node with a result that their instruction doesn't have. Upstream fills in the first recorded value.
			results.Add((index < slots.Count) ? slots[index] : 0);
		}
		let matcher = Add(.CompleteMatch);
		matcher.mSlots = mPatterns.Copy<int32>(results);
		matcher.mPattern = mPattern;
	}
}
