// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp (GICombinerEmitter)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes combiners, which replace generic machine instructions by better ones.
class GlobalISelCombinerEmitter : MatchTableExecutorEmitter
{
	/// The names of the combiners to write, separated by commas.
	public static StringView sCombiners;
	/// Prints the rules instead of the combiners.
	public static bool sStopsAfterParse;

	CombinerContext mCombiner ~ delete _;
	/// The record of the current combiner.
	Record mDef;
	/// The names of its rules. Their positions are the numbers by which rules are disabled.
	List<StringView> mRuleNames = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mContext = new .(mTarget);
		mCombiner = new .(mTarget, mContext.mAlloc);
		// This numbers the opcodes, by which rules are put into jump tables.
		let _ = mTarget.Instructions;
	}

	public ~this()
	{
		delete mTarget;
	}

	protected override StringView ClassName => mDef.GetString("Classname");

	public void Run(String os)
	{
		if (sCombiners.IsEmpty)
			mRecords.mDiag.Fatal("No combiners selected with -combiners");
		for (let name in sCombiners.Split(','))
		{
			mDef = mRecords.GetDef(name);
			if (mDef == null)
				mRecords.mDiag.Fatal(scope $"Could not find {name}");
			mRules.Clear();
			mFeatures.Clear();
			mRuleNames.Clear();
			Emit(os);
		}
	}

	/// Reads the rules in a list, which may have groups of rules, too.
	void GatherRules(Record list)
	{
		for (let def in list.GetListOfDefs("Rules", .. scope .()))
		{
			if (!def.IsUnset("Rules"))
			{
				GatherRules(def);
				continue;
			}
			if (mRuleNames.Contains(def.Name))
			{
				mRecords.mDiag.Warning(def.mLocs, scope $"skipping rule '{def.Name}' because it has already been processed");
				continue;
			}
			mRuleNames.Add(def.Name);
			let rule = scope CombineRule(mCombiner, mContext, def, mRuleNames.Count - 1);
			if (!rule.Parse())
				continue;
			if (sStopsAfterParse)
				// At once, as an error in a later rule ends the run.
				Console.Write(rule.Print(.. scope .()));
			else
				rule.Emit(mRules, scope => DeclareFeature);
		}
	}

	void Emit(String os)
	{
		GatherRules(mDef);
		if (mRecords.mDiag.mErrorCount > 0)
			mRecords.mDiag.Fatal(mDef.mLocs, "Failed to parse one or more rules");
		if (sStopsAfterParse)
			return;

		int temporaryCount = 0;
		for (let rule in mRules)
			temporaryCount = Math.Max(temporaryCount, rule.RendererCount);
		StableSort.Sort(mRules, scope (a, b) => a.IsMoreImportantThan(b) ? -1 : b.IsMoreImportantThan(a) ? 1 : 0);
		let table = scope MatchTable(false, true);
		BuildTable(table, true);

		TableGenBackend.AppendSourceFileHeader(os, scope $"{ClassName} Combiner Match Table");
		os.Append("""
			#ifdef GET_GICOMBINER_DEPS
			#include "llvm/ADT/SparseBitVector.h"
			namespace llvm {
			extern cl::OptionCategory GICombinerOptionCategory;
			} // end namespace llvm
			#endif // ifdef GET_GICOMBINER_DEPS

			#ifdef GET_GICOMBINER_TYPES

			""");
		EmitRuleConfig(os);
		os.Append("#endif // ifdef GET_GICOMBINER_TYPES\n\n");
		EmitPredicateBitset(os, "GET_GICOMBINER_TYPES");
		EmitPredicatesDeclaration(os, "GET_GICOMBINER_CLASS_MEMBERS");
		EmitTemporariesDeclaration(os, "GET_GICOMBINER_CLASS_MEMBERS");
		// An array without elements isn't possible in C++.
		let types = mContext.mTypes.mTypes;
		let hasNoTypes = types.IsEmpty;
		if (hasNoTypes)
			types.Add(.Scalar(1));
		EmitImplementation(os, table, scope .(), scope .(), "GET_GICOMBINER_IMPL");
		if (hasNoTypes)
			types.Clear();
		EmitPredicatesInit(os, "GET_GICOMBINER_CONSTRUCTOR_INITS");
		EmitTemporariesInit(os, temporaryCount, "GET_GICOMBINER_CONSTRUCTOR_INITS");
	}

	/// Appends the class that tells which rules are enabled, and its options.
	void EmitRuleConfig(String os)
	{
		let cls = scope $"{ClassName}RuleConfig";
		let name = mDef.Name;
		os.AppendF($"struct {cls} {{\n");
		os.Append("""
			  SparseBitVector<> DisabledRules;

			  bool isRuleEnabled(unsigned RuleID) const;
			  bool parseCommandLineOption();
			  bool setRuleEnabled(StringRef RuleIdentifier);
			  bool setRuleDisabled(StringRef RuleIdentifier);
			};

			static std::optional<uint64_t> getRuleIdxForIdentifier(StringRef RuleIdentifier) {
			  uint64_t I;
			  // getAtInteger(...) returns false on success
			  bool Parsed = !RuleIdentifier.getAsInteger(0, I);
			  if (Parsed)
			    return I;

			#ifndef NDEBUG

			""");
		let matcher = scope StringMatcher("RuleIdentifier");
		for (let rule in mRuleNames)
			matcher.Add(rule, scope $"return {@rule.Index};\n");
		matcher.Emit(os, mRecords.mDiag);
		os.Append("""
			#endif // ifndef NDEBUG

			  return std::nullopt;
			}
			static std::optional<std::pair<uint64_t, uint64_t>> getRuleRangeForIdentifier(StringRef RuleIdentifier) {
			  std::pair<StringRef, StringRef> RangePair = RuleIdentifier.split('-');
			  if (!RangePair.second.empty()) {
			    const auto First = getRuleIdxForIdentifier(RangePair.first);
			    const auto Last = getRuleIdxForIdentifier(RangePair.second);
			    if (!First || !Last)
			      return std::nullopt;
			    if (First >= Last)
			      report_fatal_error("Beginning of range should be before end of range");
			    return {{*First, *Last + 1}};
			  }
			  if (RangePair.first == "*") {

			""");
		os.AppendF($"    return {{{{0, {mRuleNames.Count}}}}};\n");
		os.Append("""
			  }
			  const auto I = getRuleIdxForIdentifier(RangePair.first);
			  if (!I)
			    return std::nullopt;
			  return {{*I, *I + 1}};
			}


			""");
		for (let isEnabled in bool[?](true, false))
		{
			os.AppendF($"bool {cls}::setRule{isEnabled ? "Enabled" : "Disabled"}(StringRef RuleIdentifier) {{\n");
			os.Append("""
				  auto MaybeRange = getRuleRangeForIdentifier(RuleIdentifier);
				  if (!MaybeRange)
				    return false;
				  for (auto I = MaybeRange->first; I < MaybeRange->second; ++I)

				""");
			os.AppendF($"    DisabledRules.{isEnabled ? "reset" : "set"}(I);\n  return true;\n}}\n\n");
		}

		let template = """
			static std::vector<std::string> <name>Option;
			static cl::list<std::string> <name>DisableOption(
			    "<lower>-disable-rule",
			    cl::desc("Disable one or more combiner rules temporarily in the <name> pass"),
			    cl::CommaSeparated,
			    cl::Hidden,
			    cl::cat(GICombinerOptionCategory),
			    cl::callback([](const std::string &Str) {
			      <name>Option.push_back(Str);
			    }));
			static cl::list<std::string> <name>OnlyEnableOption(
			    "<lower>-only-enable-rule",
			    cl::desc("Disable all rules in the <name> pass then re-enable the specified ones"),
			    cl::Hidden,
			    cl::cat(GICombinerOptionCategory),
			    cl::callback([](const std::string &CommaSeparatedArg) {
			      StringRef Str = CommaSeparatedArg;
			      <name>Option.push_back("*");
			      do {
			        auto X = Str.split(",");
			        <name>Option.push_back(("!" + X.first).str());
			        Str = X.second;
			      } while (!Str.empty());
			    }));


			bool <class>::isRuleEnabled(unsigned RuleID) const {
			    return  !DisabledRules.test(RuleID);
			}
			bool <class>::parseCommandLineOption() {
			  for (StringRef Identifier : <name>Option) {
			    bool Enabled = Identifier.consume_front("!");
			    if (Enabled && !setRuleEnabled(Identifier))
			      return false;
			    if (!Enabled && !setRuleDisabled(Identifier))
			      return false;
			  }
			  return true;
			}


			""";
		let text = scope String(template);
		text.Replace("<name>", name);
		text.Replace("<lower>", scope String(name)..ToLower());
		text.Replace("<class>", cls);
		os.Append(text);
	}

	protected override void EmitAdditionalImplementation(String os)
	{
		os.AppendF($"bool {ClassName}::{mDef.GetString("CombineAllMethodName")}(MachineInstr &I) const {{\n");
		os.Append("""
			  const TargetSubtargetInfo &ST = MF.getSubtarget();
			  const PredicateBitset AvailableFeatures = getAvailableFeatures();
			  B.setInstrAndDebugLoc(I);
			  State.MIs.clear();
			  State.MIs.push_back(&I);
			  if (executeMatchTable(*this, State, ExecInfo, B, getMatchTable(), *ST.getInstrInfo(), MRI, *MRI.getTargetRegisterInfo(), *ST.getRegBankInfo(), AvailableFeatures, /*CoverageInfo*/ nullptr)) {
			    return true;
			  }

			  return false;
			}


			""");
	}

	protected override void EmitMIPredicates(String os)
	{
		let predicates = scope List<CodePredicate>();
		for (let code in mCombiner.mMatchCode.Codes)
			predicates.Add(.(scope:: String()..Append(CodePool.AppendName(@code.Index, .. scope .())), code));
		EmitPredicateFunction(os, "MI", "const MachineInstr &", "MI", ", const MatcherState &State", "", predicates, "");
	}

	protected override void EmitLeafPredicates(String os) => EmitPredicateFunction(os, "MO", "const MachineOperand &", "MO", ", const MatcherState &State", "", default, "");
	protected override void EmitImmediatePredicates(String os, StringView identifier, StringView type) => EmitPredicateFunction(os, identifier, type, "Imm", "", "", default, "");

	protected override void EmitSimplePredicates(String os)
	{
		if (!mRuleNames.IsEmpty)
		{
			os.Append("enum {\n");
			for (int i < mRuleNames.Count)
				os.AppendF($"  {CombineRule.AppendEnabledPredicateName(i, .. scope .())}{(i == 0) ? " = GICXXPred_Invalid + 1" : ""},\n");
			os.Append("};\n\n");
		}
		os.AppendF($"bool {ClassName}::testSimplePredicate(unsigned Predicate) const {{\n    return RuleConfig.isRuleEnabled(Predicate - GICXXPred_Invalid - 1);\n}}\n");
	}

	protected override void EmitCustomActions(String os)
	{
		let codes = mCombiner.mActionCode.Codes;
		if (!codes.IsEmpty)
		{
			os.Append("enum {\n");
			for (int i < codes.Count)
				os.AppendF($"  {CombineRule.cActionPrefix}{CodePool.AppendName(i, .. scope .())}{(i == 0) ? " = GICXXCustomAction_Invalid + 1" : ""},\n");
			os.Append("};\n");
		}
		os.AppendF($"bool {ClassName}::runCustomAction(unsigned ApplyID, const MatcherState &State, NewMIVector &OutMIs) const {{\n  Helper.getBuilder().setInstrAndDebugLoc(*State.MIs[0]);\n");
		if (!codes.IsEmpty)
		{
			os.Append("  switch(ApplyID) {\n");
			for (let code in codes)
			{
				let text = scope String(code)..Replace("\n", "\n    ");
				os.AppendF($"  case {CombineRule.cActionPrefix}{CodePool.AppendName(@code.Index, .. scope .())}:{{\n    {text}\n    return true;\n  }}\n");
			}
			os.Append("  }\n");
		}
		os.Append("  llvm_unreachable(\"Unknown Apply Action\");\n}\n");
	}
}
