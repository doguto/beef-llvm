// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/Patterns.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The type of an operand in a pattern of a combine rule.
struct PatternType
{
	public enum Kind
	{
		case None, ValueType, TypeOf, VariadicPack;
	}

	public const String cSpecialClass = "GISpecialType";
	public const String cTypeOfClass = "GITypeOf";
	public const String cVariadicClass = "GIVariadic";

	public Kind mKind;
	/// The ValueType record.
	public Record mDef;
	/// The operand whose type this is, without the $.
	public StringView mOperand;
	/// How many operands a variadic pack may have. There is no maximum if that is 0.
	public int mMin, mMax;

	public bool IsNone => mKind == .None;
	public bool IsLLT => mKind == .ValueType;
	public bool IsTypeOf => mKind == .TypeOf;
	public bool IsVariadicPack => mKind == .VariadicPack;
	public bool IsSpecial => IsTypeOf || IsVariadicPack;

	public static Self TypeOf(StringView name) => .() { mKind = .TypeOf, mOperand = name };

	/// Reads a type. The context begins the message if it is wrong.
	public static bool TryGet(Span<SMLoc> locs, Record def, StringView context, out Self type)
	{
		type = default;
		let diag = def.mRecords.mDiag;
		if (def.IsSubClassOf("ValueType"))
		{
			type.mKind = .ValueType;
			type.mDef = def;
			return true;
		}
		if (def.IsSubClassOf(cTypeOfClass))
		{
			let name = def.GetString("OpName");
			if (!name.StartsWith('$'))
			{
				diag.Error(locs, scope $"{context}: invalid operand name format '{name}' in {cTypeOfClass}: expected '$' followed by an operand name");
				return false;
			}
			type = TypeOf(name.Substring(1));
			return true;
		}
		if (def.IsSubClassOf(cVariadicClass))
		{
			let min = def.GetInt("MinArgs");
			let max = def.GetInt("MaxArgs");
			if (min == 0)
			{
				diag.Error(locs, scope $"{context}: minimum number of arguments must be greater than zero in {cVariadicClass}");
				return false;
			}
			if ((max <= min) && (max != 0))
			{
				diag.Error(locs, scope $"{context}: maximum number of arguments ({max}) must be zero, or greater than the minimum number of arguments ({min}) in {cVariadicClass}");
				return false;
			}
			type.mKind = .VariadicPack;
			type.mMin = min;
			type.mMax = max;
			return true;
		}
		diag.Error(locs, scope $"{context}: unknown type '{def.Name}'");
		return false;
	}

	public static bool operator==(Self a, Self b)
	{
		if (a.mKind != b.mKind)
			return false;
		switch (a.mKind)
		{
		case .None: return true;
		case .ValueType: return a.mDef == b.mDef;
		case .TypeOf: return a.mOperand == b.mOperand;
		case .VariadicPack: return (a.mMin == b.mMin) && (a.mMax == b.mMax);
		}
	}

	public override void ToString(String strBuffer)
	{
		switch (mKind)
		{
		case .None:
		case .ValueType: strBuffer.Append(mDef.Name);
		case .TypeOf: strBuffer.AppendF($"{cTypeOfClass}<${mOperand}>");
		case .VariadicPack: strBuffer.AppendF($"{cVariadicClass}<{mMin},{mMax}>");
		}
	}
}

/// A part of a match, apply or pattern list.
abstract class Pattern
{
	public enum Kind
	{
		case AnyOpcode, Code, Instruction, Fragment, Builtin;
	}

	public readonly Kind mKind;
	public readonly StringView mName;

	public this(Kind kind, StringView name)
	{
		mKind = kind;
		mName = name;
	}

	StringView KindName
	{
		get
		{
			switch (mKind)
			{
			case .AnyOpcode: return "AnyOpcodePattern";
			case .Code: return "CXXPattern";
			case .Instruction: return "CodeGenInstructionPattern";
			case .Fragment: return "PatFragPattern";
			case .Builtin: return "BuiltinPattern";
			}
		}
	}

	protected abstract void PrintContent(String os);

	public void Print(String os, bool printsName = true)
	{
		os.AppendF($"({KindName} ");
		if (printsName)
			os.AppendF($"name:{mName} ");
		PrintContent(os);
		os.Append(')');
	}
}

/// Matches one of several opcodes without a look at the operands (wip_match_opcode).
class AnyOpcodePattern : Pattern
{
	public List<CodeGenInstruction> mInstructions = new .() ~ delete _;

	public this(StringView name) : base(.AnyOpcode, name)
	{
	}

	protected override void PrintContent(String os)
	{
		os.Append('[');
		for (let instruction in mInstructions)
			os.AppendF($"{(@instruction.Index > 0) ? ", " : ""}{instruction.Name}");
		os.Append(']');
	}
}

/// C++ code in which operands and instructions are written as ${name}.
class CodePattern : Pattern
{
	/// The code without white space around it.
	public readonly StringView mCode;
	public bool mIsApply;

	public this(StringView code, StringView name) : base(.Code, name)
	{
		var code;
		code.Trim();
		mCode = code;
	}

	protected override void PrintContent(String os)
	{
		os.Append(mIsApply ? "apply" : "match", " code:\"");
		StringExtras.AppendEscaped(os, mCode);
		os.Append('"');
	}
}

/// An operand of an instruction in a pattern. It has a value, a name, or both, and may have a type.
struct InstructionOperand
{
	public bool mHasValue;
	public bool mIsDef;
	public int64 mValue;
	public StringView mName;
	public PatternType mType;

	public this(StringView name, PatternType type)
	{
		this = default;
		mName = name;
		mType = type;
	}

	public this(int64 value, StringView name, PatternType type)
	{
		this = default;
		mHasValue = true;
		mValue = value;
		mName = name;
		mType = type;
	}

	public bool IsNamed => !mName.IsEmpty;
	public bool IsNamedImmediate => mHasValue && IsNamed;

	public void Describe(String strBuffer)
	{
		if (!mHasValue)
		{
			strBuffer.AppendF($"MachineOperand ${mName}");
			return;
		}
		strBuffer.AppendF($"imm {mValue}");
		if (IsNamed)
			strBuffer.AppendF($":${mName}");
	}

	public void Print(String os)
	{
		if (mIsDef)
			os.Append("<def>");
		if (!mType.IsNone && mHasValue)
			os.AppendF($"({mType} {mValue})");
		else if (!mType.IsNone)
			mType.ToString(os);
		else if (mHasValue)
			mValue.ToString(os);
		if (IsNamed)
			os.AppendF($"{(!mType.IsNone || mHasValue) ? ":" : ""}${mName}");
	}
}

/// A pattern with a list of operands.
abstract class InstructionPattern : Pattern
{
	public List<InstructionOperand> mOperands = new .() ~ delete _;
	protected readonly Diagnostics mDiag;

	public this(Kind kind, Diagnostics diag, StringView name) : base(kind, name)
	{
		mDiag = diag;
	}

	public abstract StringView InstructionName { get; }
	public abstract int OperandCount { get; }
	public abstract int DefCount { get; }
	public virtual bool IsVariadic => false;
	public bool HasAllDefs => mOperands.Count >= DefCount;

	/// The operands that the apply patterns have to define again if this is the root of the match.
	public virtual Span<InstructionOperand> NeededDefs => .(mOperands.Ptr, DefCount);

	/// Reports operands with special types. Returns whether there are any.
	public bool ReportSpecialTypes(Span<SMLoc> locs, StringView message)
	{
		bool hasAny = false;
		for (let op in mOperands)
		{
			if (!op.mType.IsSpecial)
				continue;
			mDiag.Error(locs, message);
			mDiag.Note(locs, scope $"operand {@op.Index} of '{mName}' has type '{op.mType}'");
			hasAny = true;
		}
		return hasAny;
	}

	public void ReportUnreachable(Span<SMLoc> locs) => mDiag.Error(locs, scope $"pattern '{mName}' ('{InstructionName}') is unreachable from the pattern root!");

	/// Checks the operands and finds out which are results.
	public virtual bool Check(Span<SMLoc> locs)
	{
		let expected = OperandCount;
		if (IsVariadic ? (mOperands.Count < expected) : (mOperands.Count != expected))
		{
			mDiag.Error(locs, scope $"'{InstructionName}' expected {IsVariadic ? "at least " : ""}{expected} operands, got {mOperands.Count}");
			return false;
		}
		let defCount = DefCount;
		for (int i < mOperands.Count)
			mOperands[i].mIsDef = i < defCount;
		return true;
	}

	protected virtual void PrintExtras(String os)
	{
	}

	protected override void PrintContent(String os)
	{
		os.AppendF($"{InstructionName} operands:[");
		for (let op in mOperands)
		{
			if (@op.Index > 0)
				os.Append(", ");
			op.Print(os);
		}
		os.Append(']');
		PrintExtras(os);
	}
}

/// The flags of an instruction that a pattern checks or sets.
class MIFlagsInfo
{
	public List<StringView> mSet = new .() ~ delete _;
	public List<StringView> mUnset = new .() ~ delete _;
	/// The instructions that flags are copied from.
	public List<StringView> mCopied = new .() ~ delete _;

	public static void Add(List<StringView> list, StringView flag)
	{
		if (!list.Contains(flag))
			list.Add(flag);
	}

	public void Print(String os)
	{
		void PrintList(StringView name, List<StringView> list)
		{
			if (list.IsEmpty)
				return;
			os.AppendF($" ({name} ");
			os.Join(", ", list.GetEnumerator());
			os.Append(')');
		}
		os.Append(" (MIFlags");
		PrintList("set", mSet);
		PrintList("unset", mUnset);
		PrintList("copy", mCopied);
		os.Append(')');
	}
}

/// An instruction, or an intrinsic, which is an instruction with one more operand that isn't in the pattern.
class CodeGenInstructionPattern : InstructionPattern
{
	public readonly CodeGenInstruction mInstruction;
	/// The intrinsic, or null.
	public readonly CodeGenIntrinsic mIntrinsic;
	/// The flags, or null.
	public MIFlagsInfo mFlags ~ delete _;

	public this(CodeGenInstruction instruction, CodeGenIntrinsic intrinsic, StringView name) : base(.Instruction, instruction.mDef.mRecords.mDiag, name)
	{
		mInstruction = instruction;
		mIntrinsic = intrinsic;
	}

	public bool IsIntrinsic => mIntrinsic != null;
	public override StringView InstructionName => mInstruction.Name;
	public override bool IsVariadic => !IsIntrinsic && mInstruction.mOperands.mIsVariadic;

	public bool HasVariadicDefs
	{
		get
		{
			if (!IsVariadic)
				return false;
			if (mInstruction.mDef.GetBit("variadicOpsAreDefs"))
				return true;
			let results = mInstruction.mDef.GetDag("OutOperandList");
			if (results.Count == 0)
				return false;
			let last = results.Args[results.Count - 1] as DefInit;
			return (last != null) && (last.mDef.Name == "variable_ops");
		}
	}

	public override int DefCount
	{
		get
		{
			if (IsIntrinsic)
				return mIntrinsic.mReturnTypes.Count;
			let defCount = mInstruction.mOperands.mDefCount;
			if (!HasVariadicDefs)
				return defCount;
			// Like upstream, this gives a huge number if operands are missing.
			return (.)Math.Max((uint32)defCount, (uint32)(mOperands.Count - (mInstruction.mOperands.Count - defCount)));
		}
	}

	public override int OperandCount
	{
		get
		{
			if (IsIntrinsic)
				return mIntrinsic.mReturnTypes.Count + mIntrinsic.mParameterTypes.Count;
			let count = mInstruction.mOperands.Count;
			return IsVariadic ? Math.Max(count, mOperands.Count) : count;
		}
	}

	protected override void PrintExtras(String os)
	{
		if (IsIntrinsic)
			os.AppendF($" intrinsic(@{mIntrinsic.mName})");
		mFlags?.Print(os);
	}
}

/// Tells for each operand of a list of patterns which pattern defines it.
class OperandTable
{
	Dictionary<StringView, InstructionPattern> mDefs = new .() ~ delete _;

	/// Adds the operands of a pattern. Returns false if one is defined a second time.
	public bool Add(InstructionPattern pattern, out StringView redefined)
	{
		redefined = "";
		for (let op in pattern.mOperands)
		{
			if (!op.IsNamed)
				continue;
			if (mDefs.TryAdd(op.mName, ?, var def))
				*def = null;
			if (!op.mIsDef)
				continue;
			if (*def != null)
			{
				redefined = op.mName;
				return false;
			}
			*def = pattern;
		}
		return true;
	}

	/// Whether an operand is used at all.
	public bool Contains(StringView name) => mDefs.ContainsKey(name);

	/// The pattern that defines an operand, or null.
	public InstructionPattern GetDef(StringView name) => mDefs.TryGetValue(name, let def) ? def : null;

	public void Print(String os, StringView name, StringView indent)
	{
		os.AppendF($"{indent}(OperandTable {name} ");
		if (mDefs.IsEmpty)
		{
			os.Append("<empty>)\n");
			return;
		}
		os.Append('\n');
		let keys = scope List<StringView>(mDefs.Keys);
		keys.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let key in keys)
		{
			let def = GetDef(key);
			os.AppendF($"{indent}  {key} -> {(def != null) ? def.mName : "<live-in>"}\n");
		}
		os.AppendF($"{indent})\n");
	}
}

/// Checks that the types of operands with the same name agree, and copies the types to all of them.
class OperandTypeChecker
{
	/// The type of an operand and the first pattern that tells it.
	struct TypeInfo : this(PatternType mType, StringView mPattern);

	protected readonly Span<SMLoc> mLocs;
	protected readonly Diagnostics mDiag;
	Dictionary<StringView, TypeInfo> mTypes = new .() ~ delete _;
	List<InstructionPattern> mPatterns = new .() ~ delete _;

	public this(Diagnostics diag, Span<SMLoc> locs)
	{
		mDiag = diag;
		mLocs = locs;
	}

	/// Whether a pattern may refer to the type of another operand.
	protected virtual bool CheckTypeOf(PatternType type) => true;

	/// Checks a pattern and keeps it for the propagation of types.
	public bool Check(InstructionPattern pattern)
	{
		mPatterns.Add(pattern);
		for (let op in pattern.mOperands)
		{
			let type = op.mType;
			if (type.IsNone)
				continue;
			if (type.IsTypeOf && !CheckTypeOf(type))
				return false;
			if (!op.IsNamed || mTypes.TryAdd(op.mName, .(type, pattern.mName)))
				continue;
			let known = mTypes[op.mName];
			if (known.mType == type)
				continue;
			mDiag.Error(mLocs, scope $"conflicting types for operand '{op.mName}': '{known.mType}' vs '{type}'");
			mDiag.Note(mLocs, scope $"'{op.mName}' seen with type '{type}' in '{pattern.mName}'");
			mDiag.Note(mLocs, scope $"'{op.mName}' seen with type '{known.mType}' in '{known.mPattern}'");
			return false;
		}
		return true;
	}

	/// Gives all operands with the same name the same type.
	public void PropagateTypes()
	{
		for (let pattern in mPatterns)
		{
			for (int i < pattern.mOperands.Count)
			{
				if (mTypes.TryGetValue(pattern.mOperands[i].mName, let info) && pattern.mOperands[i].IsNamed)
					pattern.mOperands[i].mType = info.mType;
			}
		}
	}
}

/// A GICombinePatFrag: one or more alternative lists of patterns with parameters.
class CombinePatFrag
{
	public const String cClass = "GICombinePatFrag";

	public enum ParameterKind
	{
		case Root, MachineOperand, Immediate;

		public StringView Name
		{
			get
			{
				switch (this)
				{
				case .Root: return "root";
				case .MachineOperand: return "machine_operand";
				case .Immediate: return "imm";
				}
			}
		}
	}

	public struct Parameter : this(StringView mName, ParameterKind mKind);

	public class Alternative
	{
		public OperandTable mOperands = new .() ~ delete _;
		public List<Pattern> mPatterns = new .() ~ delete _;
	}

	public readonly Record mDef;
	public int mOutCount;
	/// The parameters, those for results first.
	public List<Parameter> mParameters = new .() ~ delete _;
	public List<Alternative> mAlternatives = new .() ~ DeleteContainerAndItems!(_);

	public this(Record def)
	{
		mDef = def;
	}

	public StringView Name => mDef.Name;
	Span<Parameter> OutParameters => .(mParameters.Ptr, mOutCount);
	Span<Parameter> InParameters => .(mParameters.Ptr + mOutCount, mParameters.Count - mOutCount);

	public int RootCount
	{
		get
		{
			int count = 0;
			for (let parameter in OutParameters)
				count += (parameter.mKind == .Root) ? 1 : 0;
			return count;
		}
	}

	/// The position of a parameter, or -1.
	public int IndexOf(StringView name)
	{
		for (let parameter in mParameters)
		{
			if (parameter.mName == name)
				return @parameter.Index;
		}
		return -1;
	}

	bool Fail(StringView message)
	{
		mDef.mRecords.mDiag.Error(mDef.mLocs, message);
		return false;
	}

	public bool BuildOperandTables()
	{
		for (let alternative in mAlternatives)
		{
			for (let pattern in alternative.mPatterns)
			{
				let instruction = pattern as InstructionPattern;
				if ((instruction != null) && !alternative.mOperands.Add(instruction, let redefined))
					return Fail(scope $"Operand '{redefined}' is defined multiple times in patterns of alternative #{@alternative.Index}");
			}
		}
		return true;
	}

	bool CheckKinds()
	{
		for (let alternative in mAlternatives)
		{
			for (let pattern in alternative.mPatterns)
			{
				switch (pattern.mKind)
				{
				case .AnyOpcode: return Fail(scope $"wip_match_opcode cannot be used in {cClass}");
				case .Builtin: return Fail(scope $"Builtin instructions cannot be used in {cClass}");
				case .Fragment: return Fail(scope $"nested {cClass} are not supported");
				case .Instruction:
					if (((InstructionPattern)pattern).ReportSpecialTypes(mDef.mLocs, scope $"{PatternType.cSpecialClass} is not supported in {cClass}"))
						return false;
				case .Code:
				}
			}
		}
		return true;
	}

	public bool Check()
	{
		if (!CheckKinds())
			return false;
		let seen = scope HashSet<StringView>();
		for (let parameter in InParameters)
		{
			let name = parameter.mName;
			if (seen.Contains(name))
				return Fail(scope $"duplicate parameter '{name}'");
			for (let alternative in mAlternatives)
			{
				if (alternative.mOperands.GetDef(name) != null)
					return Fail(scope $"input parameter '{name}' cannot be redefined!");
			}
			if (parameter.mKind == .Root)
				return Fail(scope $"input parameterr '{name}' cannot be a root!");
			seen.Add(name);
		}
		for (let parameter in OutParameters)
		{
			let name = parameter.mName;
			if (parameter.mKind == .Immediate)
				return Fail(scope $"output parameter '{name}' must be 'root' or 'gi_mo'");
			if (seen.Contains(name))
				return Fail(scope $"duplicate parameter '{name}'");
			for (let alternative in mAlternatives)
			{
				let def = alternative.mOperands.GetDef(name);
				if (def == null)
					return Fail(scope $"output parameter '{name}' must be defined by all alternative patterns in '{Name}'");
				// With more results, there would be more than one root.
				if ((parameter.mKind == .Root) && (def.DefCount != 1))
					return Fail(scope $"all instructions that define root '{name}' in '{Name}' can only have a single output operand");
			}
			seen.Add(name);
		}
		if ((mOutCount != 0) && (RootCount == 0))
			return Fail(scope $"{cClass} must have one root in its 'out' operands");
		if (RootCount > 1)
			return Fail(scope $"{cClass} can only have one root");

		for (let alternative in mAlternatives)
		{
			let checker = scope OperandTypeChecker(mDef.mRecords.mDiag, mDef.mLocs);
			for (let pattern in alternative.mPatterns)
			{
				let instruction = pattern as InstructionPattern;
				if ((instruction != null) && !checker.Check(instruction))
					return false;
			}
			checker.PropagateTypes();
		}
		return true;
	}

	/// Checks that a parameter gets a value in all alternatives if the argument has none before.
	bool CheckUnbound(StringView parameter, StringView argument, Span<SMLoc> locs)
	{
		let diag = mDef.mRecords.mDiag;
		for (let alternative in mAlternatives)
		{
			if (alternative.mOperands.Contains(parameter))
				continue;
			diag.Error(locs, scope $"operand '{argument}' (for parameter '{parameter}' of '{Name}') cannot be unbound");
			diag.Note(locs, scope $"one or more alternatives of '{Name}' do not bind '{parameter}' to an instruction operand; either use a bound operand or ensure '{Name}' binds '{parameter}' in all alternatives");
			return false;
		}
		return true;
	}

	/// Declares the parameters for the C++ code of this with the arguments of a use.
	public bool DeclareArguments(PatFragPattern use, CodeExpansions outer, CodeExpansions inner, Span<SMLoc> locs)
	{
		for (let op in use.mOperands)
		{
			let parameter = mParameters[@op.Index].mName;
			if (!op.IsNamed)
				inner.Declare(parameter, op.mValue.ToString(.. scope .()));
			else if (outer.TryGet(op.mName, let expansion))
				inner.Declare(parameter, expansion);
			else if (!CheckUnbound(parameter, op.mName, locs))
				return false;
		}
		return true;
	}

	static void PrintParameters(String os, Span<Parameter> parameters)
	{
		os.Append('[');
		for (int i < parameters.Length)
			os.AppendF($"{(i > 0) ? ", " : ""}{parameters[i].mName}:{parameters[i].mKind.Name}");
		os.Append(']');
	}

	public void Print(String os, StringView indent)
	{
		os.AppendF($"{indent}(PatFrag name:{Name}\n");
		if (!InParameters.IsEmpty)
		{
			os.AppendF($"{indent}  (ins ");
			PrintParameters(os, InParameters);
			os.Append(")\n");
		}
		if (!OutParameters.IsEmpty)
		{
			os.AppendF($"{indent}  (outs ");
			PrintParameters(os, OutParameters);
			os.Append(")\n");
		}
		os.AppendF($"{indent}  (alternatives [\n");
		for (let alternative in mAlternatives)
		{
			os.AppendF($"{indent}    [\n");
			for (let pattern in alternative.mPatterns)
			{
				os.AppendF($"{indent}      ");
				pattern.Print(os);
				os.Append(",\n");
			}
			os.AppendF($"{indent}    ],\n");
		}
		os.AppendF($"{indent}  ])\n{indent})");
	}
}

/// A use of a GICombinePatFrag.
class PatFragPattern : InstructionPattern
{
	public readonly CombinePatFrag mFragment;

	public this(CombinePatFrag fragment, StringView name) : base(.Fragment, fragment.mDef.mRecords.mDiag, name)
	{
		mFragment = fragment;
	}

	public override StringView InstructionName => mFragment.Name;
	public override int DefCount => mFragment.mOutCount;
	public override int OperandCount => mFragment.mParameters.Count;

	/// Only the root has to be defined again.
	public override Span<InstructionOperand> NeededDefs
	{
		get
		{
			for (int i < mFragment.mOutCount)
			{
				if (mFragment.mParameters[i].mKind == .Root)
					return .(mOperands.Ptr + i, 1);
			}
			Runtime.FatalError("root not found!");
		}
	}

	public override bool Check(Span<SMLoc> locs)
	{
		if (!base.Check(locs))
			return false;
		for (let op in mOperands)
		{
			let index = @op.Index;
			let isImmediate = mFragment.mParameters[index].mKind == .Immediate;
			if (isImmediate ? !op.mHasValue : (!op.IsNamed || op.mHasValue))
			{
				mDiag.Error(locs, scope $"expected operand {index} of '{InstructionName}' to be {isImmediate ? "an immediate" : "a MachineOperand"}; got {op.Describe(.. scope .())}");
				return false;
			}
			if (isImmediate && op.IsNamed)
			{
				mDiag.Error(locs, scope $"operand {index} of '{InstructionName}' cannot be a named immediate");
				return false;
			}
		}
		return true;
	}
}

/// An action of the combiner that is written like an instruction.
class BuiltinPattern : InstructionPattern
{
	public const String cClass = "GIBuiltinInst";

	public enum Builtin
	{
		case ReplaceReg, EraseRoot;
	}

	public readonly Builtin mBuiltin;

	public this(Record def, StringView name) : base(.Builtin, def.mRecords.mDiag, name)
	{
		switch (def.Name)
		{
		case "GIReplaceReg": mBuiltin = .ReplaceReg;
		case "GIEraseRoot": mBuiltin = .EraseRoot;
		default: mDiag.Fatal(def.mLocs, scope $"Unimplemented {cClass} def '{def.Name}'");
		}
	}

	public override StringView InstructionName => (mBuiltin == .ReplaceReg) ? "GIReplaceReg" : "GIEraseRoot";
	public override int OperandCount => (mBuiltin == .ReplaceReg) ? 2 : 0;
	public override int DefCount => (mBuiltin == .ReplaceReg) ? 1 : 0;

	public override bool Check(Span<SMLoc> locs)
	{
		if (!base.Check(locs))
			return false;
		for (let op in mOperands)
		{
			if (op.IsNamed && !op.mHasValue)
				continue;
			mDiag.Error(locs, scope $"expected operand {@op.Index} of '{InstructionName}' to be a name");
			return false;
		}
		return true;
	}
}
