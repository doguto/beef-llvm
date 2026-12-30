// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/FastISelEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes an instruction selector that only knows patterns with a single node but is fast.
class FastISelEmitter
{
	const int cMaxOperands = 2;

	/// The kinds of the operands of a pattern: a register, a floating-point constant, or an integer constant.
	struct Signature
	{
		public const uint8 cRegister = 0;
		public const uint8 cFloat = 1;
		/// Followed by the constants that have to fulfill a predicate, whose number is added.
		public const uint8 cImmediate = 2;

		public int mCount;
		public uint8[cMaxOperands] mKinds;

		public static int operator<=>(Self a, Self b)
		{
			for (int i < Math.Min(a.mCount, b.mCount))
			{
				if (a.mKinds[i] != b.mKinds[i])
					return a.mKinds[i] <=> b.mKinds[i];
			}
			return a.mCount <=> b.mCount;
		}

		public bool HasPredicates
		{
			get
			{
				for (int i < mCount)
				{
					if (mKinds[i] > cImmediate)
						return true;
				}
				return false;
			}
		}

		public Self WithoutPredicates
		{
			get
			{
				var result = this;
				for (int i < mCount)
					result.mKinds[i] = Math.Min(result.mKinds[i], cImmediate);
				return result;
			}
		}
	}

	/// An instruction and the node for which it can be used.
	class Pattern
	{
		public Signature mSignature;
		/// The enumerator of the node.
		public StringView mOpcode;
		public int32 mType;
		public int32 mResultType;
		public int mComplexity;
		public StringView mInstruction;
		public CodeGenRegisterClass mClass;
		/// The index of a subregister if the pattern extracts one, else empty.
		public String mSubReg = new .() ~ delete _;
		/// The physical register that the instruction takes each operand from, or empty.
		public List<String> mPhysRegs = new .() ~ DeleteContainerAndItems!(_);
		public String mPredicate = new .() ~ delete _;

		public bool IsSameFunction(Pattern other) =>
			(mType == other.mType) && (mResultType == other.mResultType) && (mOpcode == other.mOpcode) && ((mSignature <=> other.mSignature) == 0);
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	CodeGenDAGPatterns mPatterns ~ delete _;
	List<Pattern> mSimplePatterns = new .() ~ DeleteContainerAndItems!(_);
	/// The predicates for integer constants. They are numbered from one on.
	List<TreePredicateFn> mPredicates = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mPatterns = new .(mTarget);
		let known = scope HashSet<String>();
		defer { ClearAndDeleteItems!(known); }
		for (let pattern in mPatterns.mPatterns)
		{
			let simple = new Pattern();
			if (!ReadPattern(pattern, simple))
			{
				delete simple;
				continue;
			}
			mSimplePatterns.Add(simple);
			let key = new $"{simple.mType} {simple.mResultType} {simple.mOpcode} ";
			AppendSuffix(key, simple.mSignature);
			key.AppendF($" {simple.mPredicate}");
			if (!known.Add(key))
				records.mDiag.Fatal(pattern.mRecord, "Duplicate predicate in FastISel table!");
		}
		// Among equally complex patterns, the last one is tried first.
		for (int i < mSimplePatterns.Count / 2)
			Swap!(mSimplePatterns[i], mSimplePatterns[mSimplePatterns.Count - 1 - i]);
		StableSort.Sort(mSimplePatterns, scope (a, b) => {
			if (!a.IsSameFunction(b))
				return Compare(a, b);
			return b.mComplexity <=> a.mComplexity;
		});
	}

	int GetPredicateNumber(TreePredicateFn predicate)
	{
		for (let known in mPredicates)
		{
			if (known.mFragment == predicate.mFragment)
				return @known.Index + 1;
		}
		mPredicates.Add(predicate);
		return mPredicates.Count;
	}

	/// Finds the kinds of the operands of a node. False if there are others.
	bool ReadOperands(TreePatternNode node, int32 type, CodeGenRegisterClass resultClass, List<int> kinds)
	{
		if (node.mOperator.Name == "imm")
		{
			kinds.Add(Signature.cImmediate);
			return true;
		}
		if (node.mOperator.Name == "fpimm")
		{
			kinds.Add(Signature.cFloat);
			return true;
		}

		CodeGenRegisterClass common = null;
		for (let child in node.mChildren)
		{
			if (!child.IsLeaf && (child.mOperator.Name == "imm"))
			{
				int number = 0;
				if (!child.mPredicates.IsEmpty)
				{
					let predicate = child.mPredicates[0].mFunction;
					if ((child.mPredicates.Length > 1) || predicate.ImmediateCode.IsEmpty || predicate.mUsesOperands ||
						predicate.Def.GetBit("FastIselShouldIgnore"))
						return false;
					number = GetPredicateNumber(predicate);
				}
				kinds.Add(Signature.cImmediate + number);
				continue;
			}
			if (!child.mPredicates.IsEmpty || (child.mTypes.Length != 1))
				return false;
			if (!child.IsLeaf)
			{
				if (child.mOperator.Name != "fpimm")
					return false;
				kinds.Add(Signature.cFloat);
				continue;
			}

			// All operands have the same type, and their classes are the first one or subclasses of it.
			var def = child.LeafDef;
			if ((child.mTypes[0].SingleType != type) || (def == null))
				return false;
			CodeGenRegisterClass cls = null;
			if (def.IsSubClassOf("RegisterOperand"))
				def = def.GetDef("RegClass");
			if (def.IsSubClassOf("RegisterClass"))
				cls = mTarget.RegBank.GetRegClass(def);
			else if (def.IsSubClassOf("Register"))
				cls = mTarget.RegBank.GetRegClassForRegister(def);
			else if (def.IsSubClassOf("ValueType"))
				cls = resultClass;
			if (cls == null)
				return false;
			if (common == null)
				common = cls;
			else if ((common != cls) && !common.HasSubClass(cls))
				return false;
			kinds.Add(Signature.cRegister);
		}
		return true;
	}

	/// Finds the physical registers among the operands. False if the operands of the instruction are not those of the node, in the same order.
	bool ReadPhysRegs(TreePatternNode node, TreePatternNode result, List<String> physRegs)
	{
		if ((node.mOperator.Name == "imm") || (node.mOperator.Name == "fpimm"))
		{
			physRegs.Add(new .());
			return true;
		}
		int position = 0;
		for (let child in node.mChildren)
		{
			let physReg = new String();
			physRegs.Add(physReg);
			let def = child.LeafDef;
			if ((def != null) && def.IsSubClassOf("Register"))
			{
				physReg.AppendF($"{def.GetString("Namespace")}::{def.Name}");
				continue;
			}
			if ((position >= result.mChildren.Length) || (result.mChildren[position].mName != child.mName))
				return false;
			position++;
		}
		return (result.mOperator.Name == "EXTRACT_SUBREG") || (position >= result.mChildren.Length);
	}

	/// Reads a pattern. False if it is not simple enough.
	bool ReadPattern(PatternToMatch pattern, Pattern simple)
	{
		let result = pattern.mResult, node = pattern.mSource;
		if (result.IsLeaf || !result.mOperator.IsSubClassOf("Instruction"))
			return false;
		let instruction = mTarget.GetInstruction(result.mOperator);
		if (instruction.mOperands.mItems.IsEmpty || instruction.mDef.GetBit("FastISelShouldIgnore"))
			return false;
		for (let child in result.mChildren)
		{
			if (!child.IsLeaf && child.mOperator.IsSubClassOf("Instruction"))
				return false;
		}

		if (instruction.Name != "EXTRACT_SUBREG")
		{
			var def = instruction.mOperands[0].mDef;
			if (def.IsSubClassOf("RegisterOperand"))
				def = def.GetDef("RegClass");
			if (!def.IsSubClassOf("RegisterClass"))
				return false;
			simple.mClass = mTarget.RegBank.GetRegClass(def);
		}
		else
		{
			let index = result.mChildren[1];
			if (!index.IsLeaf)
				return false;
			if (index.LeafDef != null)
				CodeGenTarget.AppendQualifiedName(simple.mSubReg, index.LeafDef);
			else
				index.mValue.ToString(simple.mSubReg);
		}

		if (node.IsLeaf || (node.mTypes.Length > 1))
			return false;
		simple.mOpcode = mPatterns.GetNodeInfo(node.mOperator).mEnumName;
		simple.mResultType = node.mTypes.IsEmpty ? mPatterns.mTypes.mVoid : node.mTypes[0].SingleType;
		simple.mType = node.mChildren.IsEmpty ? simple.mResultType : node.mChildren[0].mTypes[0].SingleType;
		if (!node.mPredicates.IsEmpty)
			return false;
		let kinds = scope List<int>();
		if (!ReadOperands(node, simple.mType, simple.mClass, kinds) || !ReadPhysRegs(node, result, simple.mPhysRegs) || (kinds.Count > cMaxOperands))
			return false;
		if ((kinds.Count == 2) && ((kinds[0] != Signature.cRegister) || (kinds[1] == Signature.cFloat)))
			return false;
		simple.mSignature.mCount = kinds.Count;
		for (let kind in kinds)
		{
			if (kind > uint8.MaxValue)
				mRecords.mDiag.Fatal(pattern.mRecord, "too many integer predicates");
			simple.mSignature.mKinds[@kind.Index] = (.)kind;
		}
		pattern.AppendPredicateCheck(simple.mPredicate);
		simple.mInstruction = instruction.Name;
		simple.mComplexity = pattern.GetComplexity(mPatterns);
		return true;
	}

	static int Compare(Pattern a, Pattern b)
	{
		var order = a.mSignature <=> b.mSignature;
		if (order == 0)
			order = StringView.Compare(a.mOpcode, b.mOpcode, false);
		if (order == 0)
			order = a.mType <=> b.mType;
		return (order != 0) ? order : (a.mResultType <=> b.mResultType);
	}

	/// Appends the letters of a signature's kinds, except for those of operands in physical registers.
	void AppendSuffix(String strBuffer, Signature signature, List<String> physRegs = null, bool hasPredicates = true)
	{
		for (int i < signature.mCount)
		{
			if ((physRegs != null) && !physRegs[i].IsEmpty)
				continue;
			let kind = signature.mKinds[i];
			strBuffer.Append((kind == Signature.cRegister) ? 'r' : ((kind == Signature.cFloat) ? 'f' : 'i'));
			if (hasPredicates && (kind > Signature.cImmediate))
			{
				strBuffer.Append('_');
				GetPredicate(kind).AppendName(strBuffer);
			}
		}
	}

	TreePredicateFn GetPredicate(uint8 kind) => mPredicates[kind - Signature.cImmediate - 1];

	static void AppendParameters(String strBuffer, Signature signature)
	{
		for (int i < signature.mCount)
		{
			let kind = signature.mKinds[i];
			strBuffer.Append((i == 0) ? "" : ", ", (kind == Signature.cRegister) ? "Register Op" : ((kind == Signature.cFloat) ? "const ConstantFP *f" : "uint64_t imm"));
			i.ToString(strBuffer);
		}
	}

	static void AppendArguments(String strBuffer, Signature signature, List<String> physRegs = null)
	{
		bool isFirst = true;
		for (int i < signature.mCount)
		{
			if ((physRegs != null) && !physRegs[i].IsEmpty)
				continue;
			let kind = signature.mKinds[i];
			strBuffer.Append(isFirst ? "" : ", ", (kind == Signature.cRegister) ? "Op" : ((kind == Signature.cFloat) ? "f" : "imm"));
			i.ToString(strBuffer);
			isFirst = false;
		}
	}

	/// Writes the body of the function that creates the instruction for one node and type.
	void EmitInstructions(String os, Span<Pattern> patterns, StringView resultType)
	{
		let target = mTarget.InstructionNamespace;
		bool hasUnconditional = false;
		for (let pattern in patterns)
		{
			let isConditional = !pattern.mPredicate.IsEmpty;
			if (isConditional)
			{
				if (hasUnconditional)
					mRecords.mDiag.Fatal(scope $"Multiple instructions match and one with no predicate came before one with a predicate!  name:{pattern.mInstruction}  predicate: {pattern.mPredicate}");
				os.AppendF($"  if ({pattern.mPredicate}) {{\n  ");
			}
			else
				hasUnconditional = true;
			for (let physReg in pattern.mPhysRegs)
			{
				if (!physReg.IsEmpty)
					os.AppendF($"  BuildMI(*FuncInfo.MBB, FuncInfo.InsertPt, MIMD, TII.get(TargetOpcode::COPY), {physReg}).addReg(Op{@physReg.Index});\n");
			}
			os.Append("  return fastEmitInst_");
			if (pattern.mSubReg.IsEmpty)
			{
				AppendSuffix(os, pattern.mSignature, pattern.mPhysRegs, false);
				os.AppendF($"({target}::{pattern.mInstruction}, &{target}::{pattern.mClass.mName}RegClass");
				if (pattern.mSignature.mCount > 0)
					os.Append(", ");
				AppendArguments(os, pattern.mSignature, pattern.mPhysRegs);
				os.Append(");\n");
			}
			else
				os.AppendF($"extractsubreg({resultType}, Op0, {pattern.mSubReg});\n");
			if (isConditional)
				os.Append("  }\n");
		}
		if (!hasUnconditional)
			os.Append("  return Register();\n");
		os.Append("}\n\n");
	}

	/// The length of the run at the start for which a condition holds.
	static int CountWhile(Span<Pattern> patterns, delegate bool(Pattern) condition)
	{
		int count = 0;
		while ((count < patterns.Length) && condition(patterns[count]))
			count++;
		return count;
	}

	/// Writes the functions for a signature, a node and the type of its operand.
	void EmitType(String os, Span<Pattern> patterns, StringView opcode, StringView suffix)
	{
		let signature = patterns[0].mSignature;
		let types = mPatterns.mTypes;
		let name = scope $"fastEmit_{opcode}_MVT_{types.GetName(patterns[0].mType)}_";
		let parameters = AppendParameters(.. scope .(), signature);
		let separator = parameters.IsEmpty ? "" : ", ";
		if (patterns[0].mResultType == patterns[patterns.Length - 1].mResultType)
		{
			os.AppendF($"Register {name}{suffix}(MVT RetVT{separator}{parameters}) {{\n");
			os.AppendF($"  if (RetVT.SimpleTy != MVT::{types.GetName(patterns[0].mResultType)})\n    return Register();\n");
			EmitInstructions(os, patterns, "RetVT");
			return;
		}

		let cases = scope String();
		int start = 0;
		while (start < patterns.Length)
		{
			let resultType = patterns[start].mResultType;
			let count = CountWhile(patterns.Slice(start), scope (pattern) => pattern.mResultType == resultType);
			let typeName = types.GetName(resultType);
			os.AppendF($"Register {name}MVT_{typeName}_{suffix}({parameters}) {{\n");
			EmitInstructions(os, patterns.Slice(start, count), scope $"MVT::{typeName}");
			cases.AppendF($"  case MVT::{typeName}: return {name}MVT_{typeName}_{suffix}({AppendArguments(.. scope .(), signature)});\n");
			start += count;
		}
		os.AppendF($"Register {name}{suffix}(MVT RetVT{separator}{parameters}) {{\nswitch (RetVT.SimpleTy) {{\n{cases}");
		os.Append("  default: return Register();\n}\n}\n\n");
	}

	/// Writes the functions for a signature and a node.
	void EmitOpcode(String os, Span<Pattern> patterns, StringView opcode, StringView suffix)
	{
		os.AppendF($"// FastEmit functions for {patterns[0].mOpcode}.\n\n");
		let signature = patterns[0].mSignature;
		let separator = (signature.mCount == 0) ? "" : ", ";
		let cases = scope String();
		int start = 0;
		while (start < patterns.Length)
		{
			let type = patterns[start].mType;
			let count = CountWhile(patterns.Slice(start), scope (pattern) => pattern.mType == type);
			EmitType(os, patterns.Slice(start, count), opcode, suffix);
			let typeName = mPatterns.mTypes.GetName(type);
			cases.AppendF($"  case MVT::{typeName}: return fastEmit_{opcode}_MVT_{typeName}_{suffix}(RetVT{separator}{AppendArguments(.. scope .(), signature)});\n");
			start += count;
		}
		os.AppendF($"Register fastEmit_{opcode}_{suffix}(MVT VT, MVT RetVT{separator}{AppendParameters(.. scope .(), signature)}) {{\n");
		os.AppendF($"  switch (VT.SimpleTy) {{\n{cases}  default: return Register();\n  }}\n}}\n\n");
	}

	/// Writes the functions for a signature.
	void EmitSignature(String os, Span<Pattern> patterns)
	{
		let signature = patterns[0].mSignature;
		let suffix = AppendSuffix(.. scope .(), signature);
		let separator = (signature.mCount == 0) ? "" : ", ";
		let arguments = AppendArguments(.. scope .(), signature);
		let cases = scope String();
		int start = 0;
		while (start < patterns.Length)
		{
			let opcode = patterns[start].mOpcode;
			let count = CountWhile(patterns.Slice(start), scope (pattern) => pattern.mOpcode == opcode);
			let name = opcode.ToString(.. scope .());
			let colons = name.IndexOf("::");
			if (colons >= 0)
				name.Replace(colons, 2, "_");
			EmitOpcode(os, patterns.Slice(start, count), name, suffix);
			cases.AppendF($"  case {opcode}: return fastEmit_{name}_{suffix}(VT, RetVT{separator}{arguments});\n");
			start += count;
		}

		os.AppendF($"// Top-level FastEmit function.\n\nRegister fastEmit_{suffix}(MVT VT, MVT RetVT, unsigned Opcode{separator}");
		AppendParameters(os, signature);
		os.AppendF($") {signature.HasPredicates ? "" : "override "}{{\n");
		// Constants that fulfill a predicate allow better instructions.
		if (!signature.HasPredicates)
			EmitConstrainedForms(os, signature);
		os.AppendF($"  switch (Opcode) {{\n{cases}  default: return Register();\n  }}\n}}\n\n");
	}

	/// Writes calls of the functions for signatures that differ from this one by their predicates.
	void EmitConstrainedForms(String os, Signature signature)
	{
		int start = 0;
		while (start < mSimplePatterns.Count)
		{
			let other = mSimplePatterns[start].mSignature;
			start++;
			while ((start < mSimplePatterns.Count) && ((mSimplePatterns[start].mSignature <=> other) == 0))
				start++;
			if (!other.HasPredicates || ((other.WithoutPredicates <=> signature) != 0))
				continue;
			os.Append("  if (");
			bool isFirst = true;
			for (int i < other.mCount)
			{
				if (other.mKinds[i] <= Signature.cImmediate)
					continue;
				let predicate = GetPredicate(other.mKinds[i]);
				let type = predicate.mFragment.mTrees[0].mTypes[0].SingleType;
				os.AppendF($"{isFirst ? "" : " &&\n        "}VT == MVT::{mPatterns.mTypes.GetName(type)} && ");
				predicate.AppendName(os);
				os.AppendF($"(imm{i})");
				isFirst = false;
			}
			os.Append(")\n    if (Register Reg = fastEmit_");
			AppendSuffix(os, other);
			os.AppendF($"(VT, RetVT, Opcode, {AppendArguments(.. scope .(), other)}))\n      return Reg;\n\n");
		}
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, scope $"\"Fast\" Instruction Selector for the {mTarget.Name} target");
		if (!mPredicates.IsEmpty)
		{
			os.Append("\n// FastEmit Immediate Predicate functions.\n");
			for (let predicate in mPredicates)
				os.AppendF($"static bool {predicate.AppendName(.. scope .())}(int64_t Imm) {{\n{predicate.ImmediateCode}\n}}\n");
			os.Append("\n\n");
		}
		Span<Pattern> patterns = mSimplePatterns;
		int start = 0;
		while (start < patterns.Length)
		{
			let signature = patterns[start].mSignature;
			let count = CountWhile(patterns.Slice(start), scope (pattern) => (pattern.mSignature <=> signature) == 0);
			EmitSignature(os, patterns.Slice(start, count));
			start += count;
		}
	}
}
