// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp (CombineRuleBuilder)
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Turns a GICombineRule into one or more rules of a match table.
class CombineRule
{
	/// Data that the match code hands to the apply code.
	struct MatchData : this(StringView mSymbol, StringView mType);

	/// Which alternative of each fragment is used.
	typealias Alternatives = List<(Pattern pattern, int number)>;

	/// The patterns of a list in the order of the source.
	typealias PatternList = List<Pattern>;

	/// The fragment whose patterns are emitted.
	class FragmentScope
	{
		public PatFragPattern mUse;
		public OperandTable mDefs;
		/// Arguments and the parameters that tell what they stand for once the patterns are emitted.
		public List<(StringView argument, StringView parameter)> mImports = new .() ~ delete _;
	}

	const String cMatchDataClass = "GIDefMatchData";
	public const String cPredicatePrefix = "GICXXPred_MI_Predicate_";
	public const String cActionPrefix = "GICXXCustomAction_";

	/// Writes the alternatives in front of C++ predicates.
	public static bool sCommentsPredicates;

	CombinerContext mContext;
	MatchTableContext mTable;
	Record mDef;
	int mNumber;
	PatternParser mParser ~ delete _;
	/// The number for the next operand.
	int mOperandCount;
	StringView mRootName;
	PatternList mMatchPatterns = new .() ~ delete _;
	PatternList mApplyPatterns = new .() ~ delete _;
	OperandTable mMatchOperands = new .() ~ delete _;
	OperandTable mApplyOperands = new .() ~ delete _;
	Pattern mMatchRoot;
	List<InstructionPattern> mApplyRoots = new .() ~ delete _;
	List<MatchData> mMatchData = new .() ~ delete _;
	List<Alternatives> mPermutations = new .() ~ DeleteContainerAndItems!(_);
	CodeExpansions mExpansions = new .() ~ delete _;

	// Of the rule that is emitted
	RuleMatcher mRule;
	Alternatives mAlternatives;
	List<Pattern> mSeen = new .() ~ delete _;
	/// The numbers of the new registers.
	Dictionary<StringView, int> mTemporaries = new .() ~ delete _;

	public this(CombinerContext context, MatchTableContext table, Record def, int number)
	{
		mContext = context;
		mTable = table;
		mDef = def;
		mNumber = number;
		mParser = new .(context, def.mLocs);
	}

	BumpAllocator Alloc => mTable.mAlloc;

	bool Fail(StringView message)
	{
		mContext.Diag.Error(mDef.mLocs, message);
		return false;
	}

	void Note(StringView message) => mContext.Diag.Note(mDef.mLocs, message);

	static Pattern Find(PatternList patterns, StringView name)
	{
		for (let pattern in patterns)
		{
			if (pattern.mName == name)
				return pattern;
		}
		return null;
	}

	// Parsing

	bool ParseDefs()
	{
		let defs = mDef.GetDag("Defs");
		if (defs.GetOperatorDef(mDef.mLocs).Name != "defs")
			return Fail("Expected defs operator");
		int rootCount = 0;
		for (int i < defs.Count)
		{
			let arg = defs.Args[i];
			let name = OperandList.NameOf(defs, i);
			if (CombinerContext.IsDef(arg, "root"))
			{
				if (rootCount++ == 0)
					mRootName = name;
			}
			else if (let data = CombinerContext.GetDefOfClass(arg, cMatchDataClass))
				mMatchData.Add(.(name, data.GetString("Type")));
			else if (CombinerContext.GetDefOfClass(arg, "GIDefKind") != null)
				return Fail("This GIDefKind not implemented in tablegen");
			else if (CombinerContext.GetDefOfClass(arg, "GIDefKindWithArgs") != null)
				return Fail("This GIDefKindWithArgs not implemented in tablegen");
			else
				return Fail("Expected a subclass of GIDefKind or a sub-dag whose operator is of type GIDefKindWithArgs");
		}
		return (rootCount == 1) || Fail("Combine rules must have exactly one root");
	}

	bool AddApply(Pattern pattern)
	{
		if (Find(mApplyPatterns, pattern.mName) != null)
			return Fail(scope $"'{pattern.mName}' apply pattern defined more than once!");
		if (pattern is AnyOpcodePattern)
			return Fail(scope $"'{pattern.mName}': wip_match_opcode is not supported in apply patterns");
		if (pattern is PatFragPattern)
			return Fail(scope $"'{pattern.mName}': using {CombinePatFrag.cClass} is not supported in apply patterns");
		if (let code = pattern as CodePattern)
			code.mIsApply = true;
		mApplyPatterns.Add(pattern);
		return true;
	}

	bool AddMatch(Pattern pattern)
	{
		if (Find(mMatchPatterns, pattern.mName) != null)
			return Fail(scope $"'{pattern.mName}' match pattern defined more than once!");
		if (let builtin = pattern as BuiltinPattern)
			return Fail(scope $"'{builtin.InstructionName}' cannot be used in a 'match' pattern");
		mMatchPatterns.Add(pattern);
		return true;
	}

	/// Reads and checks the record.
	public bool Parse()
	{
		if (!ParseDefs())
			return false;
		let first = mDef.GetDag("Action0"), second = mDef.GetDag("Action1");
		let firstName = first.GetOperatorDef(mDef.mLocs).Name, secondName = second.GetOperatorDef(mDef.mLocs).Name;
		if ((firstName == "match") && (secondName == "apply"))
		{
			if (!mParser.ParseList(first, scope => AddMatch, "match", scope $"{mDef.Name}_match") ||
				!mParser.ParseList(second, scope => AddApply, "apply", scope $"{mDef.Name}_apply"))
				return false;
		}
		else if ((firstName == "combine") && (secondName == "empty_action"))
		{
			// Everything matches except the C++ code.
			if (!mParser.ParseList(first, scope (pattern) => (pattern is CodePattern) ? AddApply(pattern) : AddMatch(pattern), "combine", scope $"{mDef.Name}_combine"))
				return false;
			if (mMatchPatterns.IsEmpty || mApplyPatterns.IsEmpty)
				return Fail("'combine' action needs at least one pattern to match, and C++ code to apply");
		}
		else
			return Fail("expected both a 'match' and 'apply' action in combine rule, or a single 'combine' action");
		return BuildOperandTable(mMatchPatterns, mMatchOperands, "match") && BuildOperandTable(mApplyPatterns, mApplyOperands, "apply") &&
			CheckTypes() && FindRoots() && Check() && BuildPermutations();
	}

	bool BuildOperandTable(PatternList patterns, OperandTable table, StringView kind)
	{
		for (let pattern in patterns)
		{
			let instruction = pattern as InstructionPattern;
			if ((instruction != null) && !table.Add(instruction, let redefined))
				return Fail(scope $"Operand '{redefined}' is defined multiple times in the '{kind}' patterns");
		}
		return true;
	}

	bool CheckTypes()
	{
		let checker = scope CombineRuleTypeChecker(mDef, mMatchOperands);
		for (let pattern in mMatchPatterns)
		{
			let instruction = pattern as InstructionPattern;
			if ((instruction != null) && !checker.CheckMatch(instruction))
				return false;
		}
		for (let pattern in mApplyPatterns)
		{
			let instruction = pattern as InstructionPattern;
			if ((instruction != null) && !checker.CheckApply(instruction))
				return false;
		}
		checker.PropagateAndInferTypes();

		for (let pattern in mMatchPatterns)
		{
			let instruction = pattern as InstructionPattern;
			if (instruction == null)
				continue;
			bool hasTypeOf = false;
			for (let op in instruction.mOperands)
			{
				if (!op.mType.IsTypeOf)
					continue;
				Fail(scope $"{PatternType.cTypeOfClass} is not supported in 'match' patterns");
				Note(scope $"operand {@op.Index} of '{instruction.mName}' has type '{op.mType}'");
				hasTypeOf = true;
			}
			if (hasTypeOf)
				return false;
		}
		return true;
	}

	bool HasOnlyApplyCode
	{
		get
		{
			for (let pattern in mApplyPatterns)
			{
				if (!(pattern is CodePattern))
					return false;
			}
			return true;
		}
	}

	bool HasEraseRoot
	{
		get
		{
			for (let pattern in mApplyPatterns)
			{
				let builtin = pattern as BuiltinPattern;
				if ((builtin != null) && (builtin.mBuiltin == .EraseRoot))
					return true;
			}
			return false;
		}
	}

	bool FindRoots()
	{
		// The root is the name of a pattern or of an operand that one defines.
		mMatchRoot = Find(mMatchPatterns, mRootName);
		if (mMatchRoot == null)
		{
			if (!mMatchOperands.Contains(mRootName))
				return Fail(scope $"Cannot find root '{mRootName}' in match patterns!");
			mMatchRoot = mMatchOperands.GetDef(mRootName);
			if (mMatchRoot == null)
				return Fail(scope $"Cannot use live-in operand '{mRootName}' as match pattern root!");
		}
		if (HasOnlyApplyCode || HasEraseRoot)
			return true;
		let root = mMatchRoot as InstructionPattern;
		if (root == null)
			return true;

		let named = Find(mApplyPatterns, mRootName);
		if (root.DefCount == 0)
		{
			if (named == null)
				return Fail(scope $"Cannot find root '{mRootName}' in apply patterns!");
			let applyRoot = named as InstructionPattern;
			if (applyRoot == null)
				return Fail(scope $"apply pattern root '{mRootName}' must be an instruction pattern");
			mApplyRoots.Add(applyRoot);
			return true;
		}
		// All results of the root must be defined again.
		for (let op in root.NeededDefs)
		{
			let def = mApplyOperands.GetDef(op.mName);
			if (def == null)
				return Fail(scope $"'{op.mName}' must be redefined in the 'apply' pattern");
			if (!mApplyRoots.Contains(def))
				mApplyRoots.Add(def);
		}
		if ((named != null) && !mApplyRoots.Contains(named as InstructionPattern))
			return Fail(scope $"apply pattern '{mRootName}' is supposed to be a root but it does not redefine any of the defs of the match root");
		return true;
	}

	bool CheckVariadicOperands(InstructionPattern pattern, bool isMatch)
	{
		bool hasVariadic = false;
		for (let op in pattern.mOperands)
		{
			if (!op.mType.IsVariadicPack)
				continue;
			hasVariadic = true;
			if (isMatch && (@op.Index != pattern.mOperands.Count - 1))
				return Fail(scope $"'{pattern.InstructionName}': {PatternType.cVariadicClass} can only be used on the last operand");
			if (op.mIsDef)
				return Fail(scope $"'{pattern.InstructionName}': {PatternType.cVariadicClass} cannot be used on defs");
		}
		if (hasVariadic && !pattern.IsVariadic)
			return Fail(scope $"cannot use a {PatternType.cVariadicClass} operand on non-variadic instruction '{pattern.InstructionName}'");
		return true;
	}

	bool CheckBuiltin(BuiltinPattern pattern)
	{
		let name = pattern.InstructionName;
		switch (pattern.mBuiltin)
		{
		case .EraseRoot:
			if (mApplyPatterns.Count > 1)
				return Fail(scope $"{name} must be the only 'apply' pattern");
			let root = mMatchRoot as CodeGenInstructionPattern;
			if (root == null)
				return Fail(scope $"{name} can only be used if the root is a CodeGenInstruction or Intrinsic");
			if (root.DefCount != 0)
			{
				Fail(scope $"{name} can only be used if on roots that do not have any output operand");
				Note(scope $"'{root.InstructionName}' has {root.DefCount} output operands");
				return false;
			}
		case .ReplaceReg:
			let old = pattern.mOperands[0].mName;
			let def = mMatchOperands.GetDef(old);
			if (def == null)
				return Fail(scope $"{name} cannot find a matched pattern that defines '{old}'");
			if (def != mMatchRoot)
				return Fail(scope $"{name} cannot replace '{old}': this builtin can only replace a register defined by the match root");
		}
		return true;
	}

	bool Check()
	{
		bool hasOpcodePattern = false;
		for (let pattern in mMatchPatterns)
		{
			if (let code = pattern as CodePattern)
			{
				if (!code.mCode.Contains("return "))
					mContext.Diag.Warning(mDef.mLocs, "'match' C++ code does not seem to return!");
			}
			else if (let instruction = pattern as InstructionPattern)
			{
				if (!CheckVariadicOperands(instruction, true))
					return false;
				let flags = (instruction as CodeGenInstructionPattern)?.mFlags;
				if ((flags != null) && !flags.mCopied.IsEmpty)
				{
					Fail("'match' patterns cannot refer to flags from other instructions");
					Note(scope $"MIFlags in '{pattern.mName}' refer to: {(scope String())..Join(", ", flags.mCopied.GetEnumerator())}");
					return false;
				}
			}
			else if (hasOpcodePattern)
				return Fail("wip_opcode_match can only be present once");
			else
				hasOpcodePattern = true;
		}

		for (let pattern in mApplyPatterns)
		{
			if ((pattern is CodePattern) != (mApplyPatterns[0] is CodePattern))
				return Fail("'apply' patterns cannot mix C++ code with other types of patterns");
			let instruction = pattern as InstructionPattern;
			if (instruction == null)
				continue;
			if (!CheckVariadicOperands(instruction, false))
				return false;
			if (hasOpcodePattern)
				return Fail("cannot use wip_match_opcode in combination with apply instruction patterns!");
			if (let flags = (instruction as CodeGenInstructionPattern)?.mFlags)
			{
				for (let name in flags.mCopied)
				{
					let source = Find(mMatchPatterns, name);
					if (source == null)
						return Fail(scope $"unknown instruction '${name}' referenced in MIFlags of '{pattern.mName}'");
					if (!(source is CodeGenInstructionPattern))
						return Fail(scope $"'${name}' does not refer to a CodeGenInstruction in MIFlags of '{pattern.mName}'");
				}
			}
			let builtin = pattern as BuiltinPattern;
			if ((builtin != null) && !CheckBuiltin(builtin))
				return false;
		}
		if (!HasOnlyApplyCode && !mMatchData.IsEmpty)
			return Fail(scope $"{cMatchDataClass} can only be used if 'apply' in entirely written in C++");
		return true;
	}

	/// Combines all alternatives of all fragments.
	bool BuildPermutations()
	{
		mPermutations.Add(new .());
		for (let pattern in mMatchPatterns)
		{
			let fragment = pattern as PatFragPattern;
			if (fragment == null)
				continue;
			let old = scope List<Alternatives>(mPermutations.GetEnumerator());
			mPermutations.Clear();
			for (let permutation in old)
			{
				for (int i < fragment.mFragment.mAlternatives.Count)
				{
					let extended = new Alternatives(permutation.GetEnumerator());
					extended.Add((pattern, i));
					mPermutations.Add(extended);
				}
				delete permutation;
			}
		}
		let max = mDef.GetInt("MaxPermutations");
		if ((max > 0) && (mPermutations.Count > max))
			return Fail(scope $"cannot emit rule '{mDef.Name}'; {mPermutations.Count} permutations would be emitted, but the max is {max}");
		if (mPermutations.IsEmpty)
			mPermutations.Add(new .());
		return true;
	}

	static void Print(Alternatives alternatives, String os)
	{
		let texts = scope List<String>();
		for (let item in alternatives)
			texts.Add(scope:: $"{item.pattern.mName}[{item.number}]");
		texts.Sort(scope (a, b) => StringView.Compare(a, b, false));
		os.Append('[');
		for (let text in texts)
			os.AppendF($"{(@text.Index > 0) ? ", " : ""}{text}");
		os.Append(']');
	}

	void PrintPatterns(String os, StringView name, PatternList patterns)
	{
		os.AppendF($"  ({name} ");
		if (patterns.IsEmpty)
		{
			os.Append("<empty>)\n");
			return;
		}
		os.Append('\n');
		for (let pattern in patterns)
		{
			os.Append("    ");
			if (pattern == mMatchRoot)
				os.Append("<match_root>");
			let instruction = pattern as InstructionPattern;
			if ((instruction != null) && mApplyRoots.Contains(instruction))
				os.Append("<apply_root>");
			os.AppendF($"{pattern.mName}:");
			pattern.Print(os, false);
			os.Append('\n');
		}
		os.Append("  )\n");
	}

	public void Print(String os)
	{
		os.AppendF($"(CombineRule name:{mDef.Name} id:{mNumber} root:{mRootName}\n");
		if (!mMatchData.IsEmpty)
		{
			os.Append("  (MatchDatas\n");
			for (let data in mMatchData)
				os.AppendF($"    (MatchDataDef symbol:{data.mSymbol} type:{data.mType})\n");
			os.Append("  )\n");
		}
		if (!mParser.mSeenFragments.IsEmpty)
		{
			os.Append("  (PatFrags\n");
			for (let fragment in mParser.mSeenFragments)
			{
				fragment.Print(os, "    ");
				os.Append('\n');
			}
			os.Append("  )\n");
		}
		PrintPatterns(os, "MatchPats", mMatchPatterns);
		PrintPatterns(os, "ApplyPats", mApplyPatterns);
		mMatchOperands.Print(os, "MatchPats", "  ");
		mApplyOperands.Print(os, "ApplyPats", "  ");
		if (mPermutations.Count > 1)
		{
			os.Append("  (PermutationsToEmit\n");
			for (let permutation in mPermutations)
			{
				os.Append("    ");
				Print(permutation, os);
				os.Append(",\n");
			}
			os.Append("  )\n");
		}
		os.Append(")\n");
	}

	// Rules

	/// Adds the rules for the table to a list. The predicates they need are handed to a function.
	public bool Emit(List<RuleMatcher> rules, delegate void(Record) declareFeature)
	{
		for (let permutation in mPermutations)
		{
			mAlternatives = permutation;
			if (let opcodes = mMatchRoot as AnyOpcodePattern)
			{
				for (let opcode in opcodes.mInstructions)
				{
					BeginRule(rules, declareFeature, scope $"; wip_match_opcode '{opcode.Name}'");
					let root = new:Alloc InstructionMatcher(mRule, opcodes.mName);
					Declare(opcodes.mName, root);
					root.AddOpcode(opcode);
					mSeen.Add(opcodes);
					if (!EmitRemainingPatterns(true))
						return false;
				}
			}
			else if (let root = mMatchRoot as InstructionPattern)
			{
				BeginRule(rules, declareFeature, "");
				let matcher = new:Alloc InstructionMatcher(mRule, root.mName);
				Declare(root.mName, matcher);
				if (let instruction = root as CodeGenInstructionPattern)
				{
					if (!EmitInstruction(instruction, matcher, mExpansions, mSeen, null))
						return false;
				}
				else
				{
					let fragment = (PatFragPattern)root;
					if (fragment.mFragment.RootCount != 1)
						return Fail(scope $"cannot use '{fragment.InstructionName} as match root");
					if (!EmitFragment(fragment, matcher))
						return false;
				}
				if (!EmitRemainingPatterns(false))
					return false;
			}
			else
				return Fail("C++ code cannot be the root of a rule!");
		}
		return true;
	}

	void BeginRule(List<RuleMatcher> rules, delegate void(Record) declareFeature, StringView comment)
	{
		mSeen.Clear();
		mTemporaries.Clear();
		mRule = new:Alloc RuleMatcher(mTable, mDef.mLocs);
		rules.Add(mRule);
		AddFeatures(declareFeature);
		mRule.mIgnoresCopies = true;
		mRule.mSimplePredicates.Add(AppendEnabledPredicateName(mNumber, .. scope .()).Intern());
		let text = scope $"Combiner Rule #{mNumber}: {mDef.Name}";
		if (!mAlternatives.IsEmpty)
		{
			text.Append(" @ ");
			Print(mAlternatives, text);
		}
		text.Append(comment);
		mRule.mActions.Add(new:Alloc DebugCommentAction(text));
	}

	public static void AppendEnabledPredicateName(int number, String strBuffer) => strBuffer.AppendF($"GICXXPred_Simple_IsRule{number}Enabled");

	void AddFeatures(delegate void(Record) declareFeature)
	{
		if (mDef.GetValue("Predicates") == null)
			return;
		for (let element in ((ListInit)mDef.GetValueInit("Predicates")).Elements)
		{
			let predicate = (element as DefInit)?.mDef;
			if (predicate == null)
				continue;
			if (!predicate.IsSubClassOf("Predicate"))
			{
				mContext.Diag.Error(predicate.mLocs, "Unknown 'Predicate' Type");
				return;
			}
			if (predicate.GetString("CondString").IsEmpty)
				continue;
			declareFeature(predicate);
			mRule.mFeatures.Add(predicate);
		}
	}

	void Declare(StringView name, InstructionMatcher matcher, CodeExpansions expansions = null) => (expansions ?? mExpansions).Declare(name, scope $"State.MIs[{matcher.mNumber}]");

	static void Declare(StringView name, OperandMatcher op, CodeExpansions expansions)
	{
		let instruction = op.mInstruction.mNumber;
		expansions.Declare(name, op.mIsVariadic ? scope $"getRemainingOperands(*State.MIs[{instruction}], {op.mIndex})" : scope $"State.MIs[{instruction}]->getOperand({op.mIndex})");
	}

	/// Adds a check with C++ code. It belongs to the root, so that it comes last.
	void AddPredicate(CodePattern pattern, CodeExpansions expansions)
	{
		let code = scope String();
		if (sCommentsPredicates)
		{
			code.Append("// Pattern Alternatives: ");
			Print(mAlternatives, code);
			code.Append('\n');
		}
		expansions.Expand(pattern.mCode, mContext.Diag, mDef.mLocs, code);
		mRule.Root.AddGenericPredicate(scope String(cPredicatePrefix)..Append(CodePool.AppendName(mContext.mMatchCode.Add(code), .. scope .())));
	}

	/// Emits what is not connected with the root, then the apply patterns.
	bool EmitRemainingPatterns(bool hasOpcodePattern)
	{
		let hasCustomAction = HasOnlyApplyCode;
		let codes = scope List<CodePattern>();
		for (let pattern in mMatchPatterns)
		{
			if (mSeen.Contains(pattern))
				continue;
			switch (pattern.mKind)
			{
			case .AnyOpcode:
				return Fail(hasOpcodePattern ? "wip_match_opcode can only be present once!" : "wip_match_opcode can not be used with instruction patterns!");
			case .Fragment:
				if (!EmitFragment((PatFragPattern)pattern, null))
					return false;
			case .Builtin:
				return Fail("No known match builtins");
			case .Instruction:
				((InstructionPattern)pattern).ReportUnreachable(mDef.mLocs);
				return false;
			case .Code:
				// Such code may use the match data, so it goes into the function of the action.
				if (hasCustomAction)
					codes.Add((CodePattern)pattern);
				else
					AddPredicate((CodePattern)pattern, mExpansions);
			}
		}
		if (!hasCustomAction)
			return EmitApplyPatterns();
		EmitCustomAction(codes);
		return true;
	}

	/// Emits a use of a fragment. Without a matcher, it isn't connected with the root.
	bool EmitFragment(PatFragPattern pattern, InstructionMatcher matcher)
	{
		if (mSeen.Contains(pattern))
			return true;
		mSeen.Add(pattern);
		let fragment = pattern.mFragment;
		if ((matcher == null) && (fragment.mOutCount != 0))
		{
			pattern.ReportUnreachable(mDef.mLocs);
			return false;
		}
		let expansions = scope CodeExpansions();
		if (!fragment.DeclareArguments(pattern, mExpansions, expansions, mDef.mLocs))
			return false;

		int number = 0;
		for (let item in mAlternatives)
		{
			if (item.pattern == pattern)
				number = item.number;
		}
		let alternative = fragment.mAlternatives[number];
		let fragmentScope = scope FragmentScope() { mUse = pattern, mDefs = alternative.mOperands };
		let seen = scope List<Pattern>();
		for (int i < fragment.mOutCount)
		{
			if (fragment.mParameters[i].mKind != .Root)
				continue;
			let def = alternative.mOperands.GetDef(fragment.mParameters[i].mName);
			if (!EmitInstruction((CodeGenInstructionPattern)def, matcher, expansions, seen, fragmentScope))
				return false;
		}
		for (let part in alternative.mPatterns)
		{
			if (seen.Contains(part))
				continue;
			if (let code = part as CodePattern)
				AddPredicate(code, expansions);
			else
			{
				((InstructionPattern)part).ReportUnreachable(fragment.mDef.mLocs);
				return false;
			}
		}
		for (let item in fragmentScope.mImports)
		{
			expansions.TryGet(item.parameter, let expansion);
			mExpansions.Declare(item.argument, expansion);
		}
		return true;
	}

	/// Replaces an operand in a fragment by the argument for it.
	InstructionOperand MapOperand(FragmentScope fragmentScope, InstructionOperand op)
	{
		if ((fragmentScope == null) || !op.IsNamed)
			return op;
		let use = fragmentScope.mUse;
		let index = use.mFragment.IndexOf(op.mName);
		if (index < 0)
		{
			// This is an operand of the fragment alone.
			var renamed = op;
			renamed.mName = scope $"{use.mName}.{op.mName}".Intern();
			return renamed;
		}
		let argument = use.mOperands[index];
		if (argument.IsNamed)
			fragmentScope.mImports.Add((argument.mName, op.mName));
		if (!argument.mType.IsNone && !op.mType.IsNone && !(argument.mType == op.mType))
		{
			mContext.Diag.Warning(mDef.mLocs, scope $"impossible type constraints: operand {index} of '{use.mName}' has type '{argument.mType}', but '{use.InstructionName}' constrains it to '{op.mType}'");
			if (argument.IsNamed)
				Note(scope $"operand {index} of '{use.mName}' is '{argument.mName}'");
			Note(scope $"argument {index} of '{use.InstructionName}' is '{op.mName}'");
		}
		return argument;
	}

	LLTCodeGen GetLLT(PatternType type)
	{
		let result = LLTCodeGen.FromValueType(mTable.mTarget.mValueTypes, mTable.mTarget.mValueTypes.GetNumber(type.mDef));
		if (!result.IsValid)
			mContext.Diag.Fatal(mDef.mLocs, scope $"the type '{type}' has no LLT");
		return result;
	}

	static bool HasTypeCheck(OperandMatcher op)
	{
		for (let predicate in op.mPredicates)
		{
			if (predicate.mKind == .LLT)
				return true;
		}
		return false;
	}

	/// Adds the checks for an instruction and those that define its operands.
	bool EmitInstruction(CodeGenInstructionPattern pattern, InstructionMatcher matcher, CodeExpansions expansions, List<Pattern> seen, FragmentScope fragmentScope)
	{
		if (seen.Contains(pattern))
			return true;
		seen.Add(pattern);
		matcher.AddOpcode(pattern.mInstruction);
		Declare(pattern.mName, matcher, expansions);
		if (pattern.IsIntrinsic)
			matcher.AddOperand(pattern.DefCount, "$intrinsic_id", mOperandCount++).AddIntrinsic(pattern.mIntrinsic);
		if (let flags = pattern.mFlags)
		{
			if (!flags.mSet.IsEmpty)
				matcher.AddFlags(flags.mSet, false);
			if (!flags.mUnset.IsEmpty)
				matcher.AddFlags(flags.mUnset, true);
		}

		for (let original in pattern.mOperands)
		{
			let index = @original.Index;
			let op = MapOperand(fragmentScope, original);
			let type = op.mType;
			// The number of the intrinsic is the first operand after the results.
			let realIndex = (pattern.IsIntrinsic && !original.mIsDef) ? index + 1 : index;
			if (type.IsVariadicPack && mRule.HasOperand(op.mName))
			{
				Fail(scope $"each instance of a {PatternType.cVariadicClass} operand must have a unique name within the match patterns");
				Note(scope $"'{op.mName}' is used multiple times");
				return false;
			}
			let operandMatcher = matcher.AddOperand(realIndex, op.mName, mOperandCount++, type.IsVariadicPack);
			if (op.IsNamed)
				Declare(original.mName, operandMatcher, expansions);
			if (type.IsVariadicPack)
			{
				matcher.AddOperandCount(realIndex + type.mMin, .AtLeast);
				if (type.mMax != 0)
					matcher.AddOperandCount(realIndex + type.mMax, .AtMost);
				break;
			}
			if (op.mHasValue)
			{
				let name = pattern.InstructionName;
				operandMatcher.AddInteger(op.mValue, ((name == "G_CONSTANT") || (name == "G_FCONSTANT")) && (index == 1));
			}
			// The type of an operand is only checked where it is seen first.
			if (!type.IsNone && (!op.IsNamed || !HasTypeCheck(mRule.GetOperand(op.mName))))
				operandMatcher.AddType(GetLLT(type));

			if (original.mIsDef || !original.IsNamed)
				continue;
			let def = ((fragmentScope != null) ? fragmentScope.mDefs : mMatchOperands).GetDef(original.mName);
			if (def == null)
				continue;
			if (original.mHasValue)
			{
				Fail(scope $"'{op.mName}' is a named immediate, it cannot be defined by another instruction");
				Note(scope $"'{op.mName}' is defined by '{def.mName}'");
				return false;
			}
			let nested = operandMatcher.AddInstruction(def.mName);
			if (nested == null)
				return Fail(scope $"Nested instruction '{def.mName}' cannot be the same as another operand '{original.mName}'");
			if (let instruction = def as CodeGenInstructionPattern)
			{
				if (!EmitInstruction(instruction, nested, expansions, seen, fragmentScope))
					return false;
			}
			else if (!EmitFragment((PatFragPattern)def, nested))
				return false;
		}
		return true;
	}

	// Actions

	/// Puts all C++ code into the function for a custom action.
	void EmitCustomAction(List<CodePattern> codes)
	{
		let code = scope String();
		for (let data in mMatchData)
		{
			mExpansions.Declare(data.mSymbol, scope $"GIMatchData_{data.mSymbol}");
			code.AppendF($"{data.mType} GIMatchData_{data.mSymbol};\n");
		}
		if (!codes.IsEmpty)
			code.Append("// Match Patterns\n");
		for (let pattern in codes)
		{
			code.Append("if(![&](){");
			mExpansions.Expand(pattern.mCode, mContext.Diag, mDef.mLocs, code);
			code.Append("}()) {\n  return false;\n}\n");
		}
		code.Append("// Apply Patterns\n");
		for (let pattern in mApplyPatterns)
		{
			if (@pattern.Index > 0)
				code.Append('\n');
			mExpansions.Expand(((CodePattern)pattern).mCode, mContext.Diag, mDef.mLocs, code);
		}
		mRule.mCustomAction = scope String(cActionPrefix)..Append(CodePool.AppendName(mContext.mActionCode.Add(code), .. scope .())).Intern();
	}

	bool EmitApplyPatterns()
	{
		let seen = scope List<Pattern>();
		for (let root in mApplyRoots)
		{
			if (!EmitApplyInstruction(root, seen))
				return false;
		}
		for (let pattern in mApplyPatterns)
		{
			if (seen.Contains(pattern))
				continue;
			if (let builtin = pattern as BuiltinPattern)
			{
				if (!EmitApplyInstruction(builtin, seen))
					return false;
				continue;
			}
			((InstructionPattern)pattern).ReportUnreachable(mDef.mLocs);
			return false;
		}
		mRule.mActions.Add(new:Alloc EraseInstAction(mRule.GetInstruction(mMatchRoot.mName).mNumber));
		return true;
	}

	bool GetType(PatternType type, out LLTCodeGenOrTempType result)
	{
		result = default;
		if (type.IsLLT)
		{
			result = .(GetLLT(type));
			return true;
		}
		if (type.IsVariadicPack)
			mContext.Diag.Fatal(mDef.mLocs, scope $"the type '{type}' can't be used for a new register");
		let op = mRule.GetOperand(type.mOperand);
		if (op.mIsVariadic)
			return Fail(scope $"type '{type}' is ill-formed: '{op.mName}' is a variadic pack operand");
		result = .(op.GetTemporaryType());
		return true;
	}

	bool EmitApplyInstruction(InstructionPattern pattern, List<Pattern> seen)
	{
		if (seen.Contains(pattern))
			return true;
		seen.Add(pattern);
		// The instructions that define the operands come first.
		for (let op in pattern.mOperands)
		{
			if (op.mIsDef || !op.IsNamed)
				continue;
			if (let def = mApplyOperands.GetDef(op.mName))
			{
				if (!EmitApplyInstruction(def, seen))
					return false;
			}
			else if (!op.mHasValue && !mMatchOperands.Contains(op.mName))
				return Fail(scope $"invalid output operand '{op.mName}': operand is not a live-in of the match pattern, and it has no definition");
		}
		if (let builtin = pattern as BuiltinPattern)
			return EmitBuiltin(builtin);

		let instruction = (CodeGenInstructionPattern)pattern;
		let build = new:Alloc BuildMIAction(mRule.AllocateResult(), instruction.mInstruction);
		mRule.mActions.Add(build);
		bool needsIntrinsic = instruction.IsIntrinsic;
		for (let op in pattern.mOperands)
		{
			if (needsIntrinsic && !op.mIsDef)
			{
				build.Add(new:Alloc IntrinsicIDRenderer(instruction.mIntrinsic));
				needsIntrinsic = false;
			}
			if (op.IsNamedImmediate)
			{
				Fail(scope $"invalid output operand '{op.mName}': output immediates cannot be named");
				Note(scope $"while emitting pattern '{pattern.mName}' ({pattern.InstructionName})");
				return false;
			}
			if (op.mHasValue)
			{
				if (!EmitImmediate(build, instruction, op))
					return false;
			}
			else if (!op.mIsDef)
			{
				if (mTemporaries.TryGetValue(op.mName, let temporary))
					build.Add(new:Alloc TempRegRenderer(temporary));
				else
					build.Add(new:Alloc CopyRenderer(op.mName));
			}
			else if (!EmitResult(build, op))
				return false;
		}
		if (needsIntrinsic)
			build.Add(new:Alloc IntrinsicIDRenderer(instruction.mIntrinsic));
		if (let flags = instruction.mFlags)
		{
			for (let name in flags.mCopied)
				build.mCopiedFlags.Add(mRule.GetInstruction(name));
			build.mSetFlags.AddRange(flags.mSet);
			build.mUnsetFlags.AddRange(flags.mUnset);
		}
		mExpansions.Redeclare(pattern.mName, scope $"OutMIs[{build.mNumber}]");
		return true;
	}

	/// Adds a result to a new instruction: that of the root, or a new register.
	bool EmitResult(BuildMIAction build, InstructionOperand op)
	{
		let name = op.mName;
		if (mMatchOperands.Contains(name))
		{
			let def = mMatchOperands.GetDef(name);
			if (def == null)
				return Fail(scope $"Cannot define live-in operand '{name}' in the 'apply' pattern");
			if (def != mMatchRoot)
				return Fail(scope $"redefining an instruction other than the root is not supported (operand '{name}')");
			build.Add(new:Alloc CopyRenderer(name));
			return true;
		}
		if (!mTemporaries.TryGetValue(name, var temporary))
		{
			temporary = mRule.AllocateTemporary();
			mTemporaries.Add(name, temporary);
			if (op.mType.IsNone)
				return Fail(scope $"def of a new register '{name}' in the apply patterns must have a type");
			mExpansions.Declare(name, scope $"State.TempRegisters[{temporary}]");
			if (!GetType(op.mType, let type))
				return false;
			// Registers are made first, so that they exist for all instructions.
			mRule.mActions.Insert(0, new:Alloc MakeTempRegisterAction(type, temporary, mTable.mTypes));
		}
		build.Add(new:Alloc TempRegRenderer(temporary, true));
		return true;
	}

	/// Adds an immediate. One with a type becomes a G_CONSTANT, unless that is what is built.
	bool EmitImmediate(BuildMIAction build, CodeGenInstructionPattern pattern, InstructionOperand op)
	{
		let isConstant = pattern.InstructionName == "G_CONSTANT";
		if (op.mType.IsNone)
		{
			if (isConstant)
			{
				Fail("'G_CONSTANT' immediate must be typed!");
				Note(scope $"while emitting pattern '{pattern.mName}' ({pattern.InstructionName})");
				return false;
			}
			build.Add(new:Alloc ImmediateRenderer(op.mValue));
			return true;
		}
		if (!GetType(op.mType, let type))
			return false;
		if (isConstant)
		{
			build.Add(new:Alloc ImmediateRenderer(op.mValue, type, mTable.mTypes));
			return true;
		}
		let temporary = mRule.AllocateTemporary();
		mRule.mActions.Insert(0, new:Alloc MakeTempRegisterAction(type, temporary, mTable.mTypes));
		mRule.mActions.Insert(1, new:Alloc BuildConstantAction(temporary, op.mValue));
		build.Add(new:Alloc TempRegRenderer(temporary));
		return true;
	}

	bool EmitBuiltin(BuiltinPattern pattern)
	{
		if (pattern.mBuiltin == .EraseRoot)
		{
			mRule.mActions.Add(new:Alloc EraseInstAction(0));
			return true;
		}
		let old = pattern.mOperands[0].mName, name = pattern.mOperands[1].mName;
		if (!mApplyOperands.Contains(name) && !mMatchOperands.Contains(name))
			return Fail(scope $"cannot emit '{pattern.InstructionName}' builtin: unknown operand '{old}'");
		let oldOperand = mRule.GetOperand(old);
		let instruction = oldOperand.mInstruction.mNumber;
		if (mTemporaries.TryGetValue(name, let temporary))
			mRule.mActions.Add(new:Alloc ReplaceRegAction(instruction, oldOperand.mIndex, temporary));
		else
		{
			let newOperand = mRule.GetOperand(name);
			mRule.mActions.Add(new:Alloc ReplaceRegAction(instruction, oldOperand.mIndex, newOperand.mInstruction.mNumber, newOperand.mIndex));
		}
		return true;
	}
}
