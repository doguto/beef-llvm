// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/GlobalISelMatchTableExecutorEmitter.h and GlobalISelMatchTableExecutorEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes a class that interprets a match table.
abstract class MatchTableExecutorEmitter
{
	/// C++ code for a predicate.
	protected struct CodePredicate : this(StringView mName, StringView mCode);

	protected RecordKeeper mRecords;
	protected CodeGenTarget mTarget;
	protected MatchTableContext mContext ~ delete _;
	protected List<RuleMatcher> mRules = new .() ~ delete _;
	/// The predicates that the rules need, in the order of their bits.
	protected List<Record> mFeatures = new .() ~ delete _;
	/// The conditions of hardware modes, in the order of their bits.
	protected List<String> mHwModes = new .() ~ DeleteContainerAndItems!(_);

	/// The name of the class.
	protected abstract StringView ClassName { get; }

	protected void DeclareFeature(Record predicate)
	{
		if (!mFeatures.Contains(predicate))
			mFeatures.Add(predicate);
	}

	/// Returns the number of a condition of a hardware mode.
	protected int DeclareHwMode(StringView condition)
	{
		for (let known in mHwModes)
		{
			if (known == condition)
				return @known.Index;
		}
		mHwModes.Add(new .(condition));
		return mHwModes.Count - 1;
	}

	/// Joins checks that rules have in common, then writes all rules into the table.
	protected void BuildTable(MatchTable table, bool optimizes)
	{
		let matchers = scope List<TableMatcher>();
		if (optimizes)
		{
			// Rules with the same opcode and number of operands are put together.
			let order = scope Dictionary<StringView, int>();
			for (let rule in mRules)
				order.TryAdd(rule.Root.OpcodeMatcher.mOpcode.Name, order.Count);
			let sorted = scope List<RuleMatcher>(mRules.GetEnumerator());
			StableSort.Sort(sorted, scope (a, b) =>
				{
					let result = order[a.Root.OpcodeMatcher.mOpcode.Name] <=> order[b.Root.OpcodeMatcher.mOpcode.Name];
					return (result != 0) ? result : (a.Root.mOperands.Count <=> b.Root.mOperands.Count);
				});
			for (let rule in sorted)
			{
				rule.Optimize();
				matchers.Add(rule);
			}
			TableMatcher.Group<GroupMatcher>(matchers, mContext.mAlloc);
			for (let matcher in matchers)
				matcher.Optimize();
			TableMatcher.Group<SwitchMatcher>(matchers, mContext.mAlloc);
		}
		else
		{
			for (let rule in mRules)
				matchers.Add(rule);
		}
		for (let matcher in matchers)
			matcher.Emit(table);
		table.Opcode("GIM_Reject").End();
	}

	protected virtual void EmitAdditionalImplementation(String os)
	{
	}

	protected virtual void EmitAdditionalTemporariesInit(String os)
	{
	}

	protected abstract void EmitMIPredicates(String os);
	protected abstract void EmitLeafPredicates(String os);
	protected abstract void EmitImmediatePredicates(String os, StringView identifier, StringView type);
	protected abstract void EmitSimplePredicates(String os);
	protected abstract void EmitCustomActions(String os);

	/// Appends an enumeration of predicates and the function that evaluates them.
	protected void EmitPredicateFunction(String os, StringView identifier, StringView type, StringView name, StringView arguments, StringView declarations, Span<CodePredicate> predicates, StringView comment)
	{
		if (!comment.IsEmpty)
			os.AppendF($"// {comment}\n");
		if (!predicates.IsEmpty)
		{
			os.Append("enum {\n");
			for (let predicate in predicates)
				os.AppendF($"  GICXXPred_{identifier}_Predicate_{predicate.mName}{(@predicate.Index == 0) ? " = GICXXPred_Invalid + 1" : ""},\n");
			os.Append("};\n");
		}
		os.AppendF($"bool {ClassName}::test{name}Predicate_{identifier}(unsigned PredicateID, {type} {name}{arguments}) const {{\n{declarations}");
		if (!declarations.IsEmpty)
			os.Append('\n');
		if (!predicates.IsEmpty)
		{
			os.Append("  switch (PredicateID) {\n");
			for (let predicate in predicates)
			{
				let code = scope String(predicate.mCode);
				code.Replace("\n", "\n    ");
				os.AppendF($"  case GICXXPred_{identifier}_Predicate_{predicate.mName}: {{\n    {code}\n");
				if (!(scope String(code))..TrimStart().StartsWith("return"))
					os.AppendF($"    llvm_unreachable(\"{predicate.mName} should have returned\");\n");
				os.Append("  }\n");
			}
			os.Append("  }\n");
		}
		os.Append("  llvm_unreachable(\"Unknown predicate\");\n  return false;\n}\n");
	}

	/// Appends the function that computes bits of the features.
	void EmitComputeFeatures(String os, StringView name, StringView argument, List<Record> sorted, bool perFunction)
	{
		os.AppendF($"PredicateBitset {ClassName}::\n{name}(const {mTarget.Name}Subtarget *Subtarget{argument}) const {{\n  PredicateBitset Features{{}};\n");
		for (let feature in sorted)
		{
			if (feature.GetBit("RecomputePerFunction") == perFunction)
				os.AppendF($"  if ({feature.GetString("CondString")})\n    Features.set(Feature_{feature.Name}Bit);\n");
		}
		if (!perFunction)
		{
			for (let mode in SortedHwModes(.. scope .()))
				os.AppendF($"  if ({mHwModes[mode]})\n    Features.set(Feature_HwMode{mode}Bit);\n");
		}
		os.Append("  return Features;\n}\n\n");
	}

	void SortedHwModes(List<int> modes)
	{
		for (int i < mHwModes.Count)
			modes.Add(i);
		modes.Sort(scope (a, b) => StringView.Compare(mHwModes[a], mHwModes[b], false));
	}

	void EmitFeatures(String os)
	{
		let sorted = scope List<Record>(mFeatures.GetEnumerator());
		sorted.Sort(scope (a, b) => a.mId <=> b.mId);
		os.Append("// Bits for subtarget features that participate in instruction matching.\n");
		os.AppendF($"enum SubtargetFeatureBits : {CodeGenTypes.GetMinimalType((uint64)(mFeatures.Count + mHwModes.Count))} {{\n");
		for (let feature in sorted)
			os.AppendF($"  Feature_{feature.Name}Bit = {mFeatures.IndexOf(feature)},\n");
		for (let mode in SortedHwModes(.. scope .()))
			os.AppendF($"  Feature_HwMode{mode}Bit = {mode + mFeatures.Count},\n");
		os.Append("};\n\n");

		EmitComputeFeatures(os, "computeAvailableModuleFeatures", "", sorted, false);
		os.AppendF($"void {ClassName}::setupGeneratedPerFunctionState(MachineFunction &MF) {{\n");
		os.AppendF($"  AvailableFunctionFeatures = computeAvailableFunctionFeatures((const {mTarget.Name}Subtarget *)&MF.getSubtarget(), &MF);\n}}\n");
		EmitComputeFeatures(os, "computeAvailableFunctionFeatures", ", const MachineFunction *MF", sorted, true);

		// The sets of features that rules need
		let rules = scope List<RuleMatcher>();
		for (let rule in mRules)
		{
			if (!rule.mFeatures.IsEmpty || (rule.mHwMode >= 0))
				rules.Add(rule);
		}
		int Compare(RuleMatcher a, RuleMatcher b)
		{
			if (a.mFeatures.Count != b.mFeatures.Count)
				return a.mFeatures.Count <=> b.mFeatures.Count;
			for (int i < a.mFeatures.Count)
			{
				let order = StringView.Compare(a.mFeatures[i].Name, b.mFeatures[i].Name, false);
				if (order != 0)
					return order;
			}
			return a.mHwMode <=> b.mHwMode;
		}
		rules.Sort(scope => Compare);
		for (int i = rules.Count - 1; i > 0; i--)
		{
			if (Compare(rules[i], rules[i - 1]) == 0)
				rules.RemoveAt(i);
		}
		os.Append("// Feature bitsets.\nenum {\n  GIFBS_Invalid,\n");
		for (let rule in rules)
			os.AppendF($"  {RuleMatcher.AppendFeatureSetName(rule.mFeatures, rule.mHwMode, .. scope .())},\n");
		os.Append("};\nconstexpr static PredicateBitset FeatureBitsets[] {\n  {}, // GIFBS_Invalid\n");
		for (let rule in rules)
		{
			os.Append("  {");
			for (let feature in rule.mFeatures)
				os.AppendF($"Feature_{feature.Name}Bit, ");
			if (rule.mHwMode >= 0)
				os.AppendF($"Feature_HwMode{rule.mHwMode}Bit, ");
			os.Append("},\n");
		}
		os.Append("};\n\n");
	}

	void EmitTypes(String os)
	{
		os.Append("// LLT Objects.\nenum {\n");
		for (let type in mContext.mTypes.mTypes)
			os.AppendF($"  {type.AppendEnumerator(.. scope .())},\n");
		os.AppendF($"}};\nconst static size_t NumTypeObjects = {mContext.mTypes.mTypes.Count};\nconst static LLT TypeObjects[] = {{\n");
		for (let type in mContext.mTypes.mTypes)
			os.AppendF($"  {type.AppendConstructor(.. scope .())},\n");
		os.Append("};\n\n");
	}

	void EmitComplexPredicates(String os, List<Record> matchers)
	{
		os.Append("// ComplexPattern predicates.\nenum {\n  GICP_Invalid,\n");
		for (let matcher in matchers)
			os.AppendF($"  GICP_{matcher.Name},\n");
		os.AppendF($"}};\n// See constructor for table contents\n\n{ClassName}::ComplexMatcherMemFn\n{ClassName}::ComplexPredicateFns[] = {{\n  nullptr, // GICP_Invalid\n");
		for (let matcher in matchers)
			os.AppendF($"  &{ClassName}::{matcher.GetString("MatcherFn")}, // {matcher.Name}\n");
		os.Append("};\n\n");
	}

	void EmitCustomRenderers(String os, List<StringView> functions)
	{
		os.Append("// Custom renderers.\nenum {\n  GICR_Invalid,\n");
		for (let func in functions)
			os.AppendF($"  GICR_{func},\n");
		os.AppendF($"}};\n{ClassName}::CustomRendererFn\n{ClassName}::CustomRenderers[] = {{\n  nullptr, // GICR_Invalid\n");
		for (let func in functions)
			os.AppendF($"  &{ClassName}::{func},\n");
		os.Append("};\n\n");
	}

	/// Appends the functions of the class and the table.
	protected void EmitImplementation(String os, MatchTable table, List<Record> complexMatchers, List<StringView> customRenderers, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\n");
		EmitTypes(os);
		EmitFeatures(os);
		EmitComplexPredicates(os, complexMatchers);
		EmitMIPredicates(os);
		EmitLeafPredicates(os);
		EmitImmediatePredicates(os, "I64", "int64_t");
		EmitImmediatePredicates(os, "APFloat", "const APFloat &");
		EmitImmediatePredicates(os, "APInt", "const APInt &");
		EmitSimplePredicates(os);
		EmitCustomRenderers(os, customRenderers);
		EmitAdditionalImplementation(os);
		EmitCustomActions(os);

		MatchTable.EmitMacros(os);
		os.AppendF($"const uint8_t *{ClassName}::getMatchTable() const {{\n");
		table.EmitDeclaration(os);
		os.Append("  return MatchTable0;\n}\n");
		MatchTable.EmitMacrosEnd(os);
		os.AppendF($"\n#endif // ifdef {macro}\n\n");
	}

	protected void EmitPredicateBitset(String os, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\nconst unsigned MAX_SUBTARGET_PREDICATES = {mFeatures.Count + mHwModes.Count};\n");
		os.AppendF($"using PredicateBitset = llvm::Bitset<MAX_SUBTARGET_PREDICATES>;\n#endif // ifdef {macro}\n\n");
	}

	protected void EmitTemporariesDeclaration(String os, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\n  mutable MatcherState State;\n");
		os.AppendF($"  typedef ComplexRendererFns({ClassName}::*ComplexMatcherMemFn)(MachineOperand &) const;\n");
		os.AppendF($"  typedef void({ClassName}::*CustomRendererFn)(MachineInstrBuilder &, const MachineInstr &, int) const;\n");
		os.Append("  const ExecInfoTy<PredicateBitset, ComplexMatcherMemFn, CustomRendererFn> ExecInfo;\n");
		os.AppendF($"  static {ClassName}::ComplexMatcherMemFn ComplexPredicateFns[];\n  static {ClassName}::CustomRendererFn CustomRenderers[];\n");
		os.Append("""
			  bool testImmPredicate_I64(unsigned PredicateID, int64_t Imm) const override;
			  bool testImmPredicate_APInt(unsigned PredicateID, const APInt &Imm) const override;
			  bool testImmPredicate_APFloat(unsigned PredicateID, const APFloat &Imm) const override;
			  const uint8_t *getMatchTable() const override;
			  bool testMIPredicate_MI(unsigned PredicateID, const MachineInstr &MI, const MatcherState &State) const override;
			  bool testMOPredicate_MO(unsigned PredicateID, const MachineOperand &MO, const MatcherState &State) const override;
			  bool testSimplePredicate(unsigned PredicateID) const override;
			  bool runCustomAction(unsigned FnID, const MatcherState &State, NewMIVector &OutMIs) const override;

			""");
		os.AppendF($"#endif // ifdef {macro}\n\n");
	}

	protected void EmitTemporariesInit(String os, int count, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\n, State({count}),\nExecInfo(TypeObjects, NumTypeObjects, FeatureBitsets, ComplexPredicateFns, CustomRenderers)\n#endif // ifdef {macro}\n\n");
		EmitAdditionalTemporariesInit(os);
	}

	protected void EmitPredicatesDeclaration(String os, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\n");
		os.Append("""
			PredicateBitset AvailableModuleFeatures;
			mutable PredicateBitset AvailableFunctionFeatures;
			PredicateBitset getAvailableFeatures() const {
			  return AvailableModuleFeatures | AvailableFunctionFeatures;
			}

			""");
		os.AppendF($"PredicateBitset\ncomputeAvailableModuleFeatures(const {mTarget.Name}Subtarget *Subtarget) const;\n");
		os.AppendF($"PredicateBitset\ncomputeAvailableFunctionFeatures(const {mTarget.Name}Subtarget *Subtarget,\n                                 const MachineFunction *MF) const;\n");
		os.AppendF($"void setupGeneratedPerFunctionState(MachineFunction &MF) override;\n#endif // ifdef {macro}\n");
	}

	protected void EmitPredicatesInit(String os, StringView macro)
	{
		os.AppendF($"#ifdef {macro}\nAvailableModuleFeatures(computeAvailableModuleFeatures(&STI)),\nAvailableFunctionFeatures()\n#endif // ifdef {macro}\n");
	}
}
