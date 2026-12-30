// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/PatternParser.cpp and CombinerUtils.h
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// What all rules of a run share.
class CombinerContext
{
	public CodeGenTarget mTarget;
	public BumpAllocator mAlloc;
	/// The fragments that were parsed. The value is null if that failed.
	public Dictionary<Record, CombinePatFrag> mFragments = new .() ~ delete _;
	/// The C++ code of match patterns and of custom actions.
	public CodePool mMatchCode = new .() ~ delete _;
	public CodePool mActionCode = new .() ~ delete _;
	CodeGenIntrinsicTable mIntrinsicTable ~ delete _;
	Dictionary<Record, CodeGenIntrinsic> mIntrinsics = new .() ~ delete _;

	public this(CodeGenTarget target, BumpAllocator alloc)
	{
		mTarget = target;
		mAlloc = alloc;
	}

	public RecordKeeper Records => mTarget.mRecords;
	public Diagnostics Diag => mTarget.mRecords.mDiag;

	public CodeGenIntrinsic GetIntrinsic(Record def)
	{
		if (mIntrinsicTable == null)
		{
			mIntrinsicTable = new .(Records);
			for (let intrinsic in mIntrinsicTable.mIntrinsics)
				mIntrinsics.Add(intrinsic.mDef, intrinsic);
		}
		return mIntrinsics[def];
	}

	public static bool IsDef(Init init, StringView name)
	{
		let def = init as DefInit;
		return (def != null) && (def.mDef.Name == name);
	}

	/// The record that a value refers to if it is of a class, or null.
	public static Record GetDefOfClass(Init init, StringView cls)
	{
		let def = init as DefInit;
		return ((def != null) && def.mDef.IsSubClassOf(cls)) ? def.mDef : null;
	}

	/// A value if it is a dag with arguments and a certain operator, or null.
	public static DagInit GetDagWithOperator(Init init, StringView name)
	{
		let dag = init as DagInit;
		return ((dag != null) && (dag.Count > 0) && IsDef(dag.Operator, name)) ? dag : null;
	}

	/// The operator of a dag if it is of a class, or null.
	public static Record GetOperatorOfClass(Init init, StringView cls)
	{
		let dag = init as DagInit;
		return (dag != null) ? GetDefOfClass(dag.Operator, cls) : null;
	}
}

/// Reads lists of patterns such as (match (G_FADD $x, $y, $z), (G_FNEG $y, $z)).
class PatternParser
{
	const String cFlagClass = "MIFlagEnum";

	CombinerContext mContext;
	/// Where errors are reported.
	Span<SMLoc> mLocs;
	/// The fragments that the patterns use.
	public List<CombinePatFrag> mSeenFragments = new .() ~ delete _;

	public this(CombinerContext context, Span<SMLoc> locs)
	{
		mContext = context;
		mLocs = locs;
	}

	BumpAllocator Alloc => mContext.mAlloc;

	bool Fail(StringView message)
	{
		mContext.Diag.Error(mLocs, message);
		return false;
	}

	/// Parses a list and hands each pattern to a function, which may refuse it.
	public bool ParseList(DagInit list, delegate bool(Pattern) add, StringView op, StringView prefix)
	{
		if (list.GetOperatorDef(mLocs).Name != op)
			return Fail(scope $"Expected {op} operator");
		if (list.Count == 0)
			return Fail(scope $"{op} pattern list is empty");
		for (int i < list.Count)
		{
			let arg = list.Args[i];
			let name = ((list.ArgNames[i] != null) ? scope String(list.ArgNames[i].mValue) : scope $"__{prefix}_{i}").Intern();
			Pattern pattern = ParseInstruction(arg, name);
			if (pattern == null)
				pattern = ParseOpcodes(arg, name);
			if (pattern == null)
			{
				if (let code = arg as StringInit)
					pattern = new:Alloc CodePattern(code.mValue, name);
			}
			if (pattern == null)
				return Fail(scope $"Failed to parse pattern: '{arg}'");
			if (!add(pattern))
				return false;
		}
		return true;
	}

	CodeGenInstruction GetInstructionFor(CodeGenIntrinsic intrinsic)
	{
		let name = intrinsic.mIsConvergent ? (intrinsic.mHasSideEffects ? "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS" : "G_INTRINSIC_CONVERGENT") :
			(intrinsic.mHasSideEffects ? "G_INTRINSIC_W_SIDE_EFFECTS" : "G_INTRINSIC");
		return mContext.mTarget.GetInstruction(mContext.Records.GetDef(name));
	}

	/// Returns null if the value isn't an instruction, or after an error.
	InstructionPattern ParseInstruction(Init arg, StringView name)
	{
		InstructionPattern pattern;
		if (let def = CombinerContext.GetOperatorOfClass(arg, "Instruction"))
			pattern = new:Alloc CodeGenInstructionPattern(mContext.mTarget.GetInstruction(def), null, name);
		else if (let intrinsicDef = CombinerContext.GetOperatorOfClass(arg, "Intrinsic"))
		{
			let intrinsic = mContext.GetIntrinsic(intrinsicDef);
			pattern = new:Alloc CodeGenInstructionPattern(GetInstructionFor(intrinsic), intrinsic, name);
		}
		else if (let fragmentDef = CombinerContext.GetOperatorOfClass(arg, CombinePatFrag.cClass))
		{
			let fragment = ParseFragment(fragmentDef);
			if (fragment == null)
				return null;
			pattern = new:Alloc PatFragPattern(fragment, name);
		}
		else if (let builtin = CombinerContext.GetOperatorOfClass(arg, BuiltinPattern.cClass))
			pattern = new:Alloc BuiltinPattern(builtin, name);
		else
			return null;

		let dag = (DagInit)arg;
		for (int i < dag.Count)
		{
			let flags = CombinerContext.GetDagWithOperator(dag.Args[i], "MIFlags");
			if (!((flags != null) ? ParseFlags(pattern, flags) : ParseOperand(pattern, dag.Args[i], dag.ArgNames[i])))
				return null;
		}
		return pattern.Check(mLocs) ? pattern : null;
	}

	AnyOpcodePattern ParseOpcodes(Init arg, StringView name)
	{
		let dag = CombinerContext.GetDagWithOperator(arg, "wip_match_opcode");
		if (dag == null)
			return null;
		let pattern = new:Alloc AnyOpcodePattern(name);
		for (let opcode in dag.Args)
		{
			let def = CombinerContext.GetDefOfClass(opcode, "Instruction");
			if (def == null)
			{
				Fail("Arguments to wip_match_opcode must be instructions");
				return null;
			}
			pattern.mInstructions.Add(mContext.mTarget.GetInstruction(def));
		}
		return pattern;
	}

	bool ParseOperand(InstructionPattern pattern, Init value, StringInit nameInit)
	{
		let name = nameInit?.mValue ?? "";
		bool FailToParse()
		{
			Fail(scope $"cannot parse operand '{value.AppendUnquoted(.. scope .())}' ");
			if (nameInit != null)
				mContext.Diag.Note(mLocs, scope $"operand name is '{nameInit.mValue}'");
			return false;
		}

		// An immediate without a type, such as 0
		if (let integer = value as IntInit)
		{
			pattern.mOperands.Add(.(integer.mValue, name, default));
			return true;
		}
		// An immediate with a type, such as (i32 0)
		if (let dag = value as DagInit)
		{
			if (dag.Count != 1)
				return FailToParse();
			if (!PatternType.TryGet(mLocs, dag.GetOperatorDef(mLocs), scope $"cannot parse immediate '{dag.AppendUnquoted(.. scope .())}'", let immediateType))
				return false;
			if (!pattern.HasAllDefs)
				return Fail(scope $"out operand of '{pattern.InstructionName}' cannot be an immediate");
			let immediate = dag.Args[0] as IntInit;
			if (immediate == null)
				return FailToParse();
			pattern.mOperands.Add(.(immediate.mValue, name, immediateType));
			return true;
		}
		// An operand with a type
		if (let def = value as DefInit)
		{
			if (nameInit == null)
				return Fail(scope $"expected an operand name after '{value}'");
			if (!PatternType.TryGet(mLocs, def.mDef, "cannot parse operand type", let type))
				return false;
			pattern.mOperands.Add(.(name, type));
			return true;
		}
		// An operand without a type
		if ((value is UnsetInit) && (nameInit != null))
		{
			pattern.mOperands.Add(.(name, default));
			return true;
		}
		return FailToParse();
	}

	bool ParseFlags(InstructionPattern pattern, DagInit dag)
	{
		let instruction = pattern as CodeGenInstructionPattern;
		if (instruction == null)
			return Fail("matching/writing MIFlags is only allowed on CodeGenInstruction patterns");
		if (instruction.mFlags != null)
			return Fail("MIFlags can only be present once on an instruction");
		instruction.mFlags = new .();

		bool AddFlag(List<StringView> list, Record def)
		{
			if (!def.IsSubClassOf(cFlagClass))
				return Fail(scope $"'{def.Name}' is not a subclass of '{cFlagClass}'");
			MIFlagsInfo.Add(list, def.GetString("EnumName"));
			return true;
		}

		for (int i < dag.Count)
		{
			let arg = dag.Args[i];
			// (MIFlags FmNoNans)
			if (let def = arg as DefInit)
			{
				if (!AddFlag(instruction.mFlags.mSet, def.mDef))
					return false;
			}
			// (MIFlags (not FmNoNans))
			else if (let not = CombinerContext.GetDagWithOperator(arg, "not"))
			{
				for (let notArg in not.Args)
				{
					let notDef = notArg as DefInit;
					if (notDef == null)
						return Fail(scope $"cannot parse '{notArg.AppendUnquoted(.. scope .())}': expected a '{cFlagClass}'");
					if (!AddFlag(instruction.mFlags.mUnset, notDef.mDef))
						return false;
				}
			}
			// (MIFlags $mi)
			else if ((arg is UnsetInit) && (dag.ArgNames[i] != null))
				MIFlagsInfo.Add(instruction.mFlags.mCopied, dag.ArgNames[i].mValue);
		}
		return true;
	}

	bool ParseParameters(DagInit list, List<CombinePatFrag.Parameter> parameters)
	{
		for (int i < list.Count)
		{
			let type = list.Args[i];
			if (list.ArgNames[i] == null)
				return Fail("all operands must be named'");
			let name = list.ArgNames[i].mValue;
			CombinePatFrag.ParameterKind kind;
			if (CombinerContext.IsDef(type, "gi_imm"))
				kind = .Immediate;
			else if (CombinerContext.IsDef(type, "root"))
				kind = .Root;
			else if ((type is UnsetInit) || CombinerContext.IsDef(type, "gi_mo"))
				kind = .MachineOperand;
			else
				return Fail(scope $"'{name}' operand type was expected to be 'root', 'gi_imm' or 'gi_mo'");
			parameters.Add(.(name, kind));
		}
		return true;
	}

	CombinePatFrag ParseNewFragment(Record def)
	{
		CombinePatFrag FailInDef(StringView message)
		{
			mContext.Diag.Error(def.mLocs, message);
			return null;
		}
		let ins = def.GetDag("InOperands");
		if (ins.GetOperatorDef(def.mLocs).Name != "ins")
			return FailInDef(scope $"expected 'ins' operator for {CombinePatFrag.cClass} in operands list");
		let outs = def.GetDag("OutOperands");
		if (outs.GetOperatorDef(def.mLocs).Name != "outs")
			return FailInDef(scope $"expected 'outs' operator for {CombinePatFrag.cClass} out operands list");

		let fragment = new:Alloc CombinePatFrag(def);
		if (!ParseParameters(outs, fragment.mParameters))
			return null;
		fragment.mOutCount = fragment.mParameters.Count;
		if (!ParseParameters(ins, fragment.mParameters))
			return null;

		for (let element in ((ListInit)def.GetValueInit("Alternatives")).Elements)
		{
			let list = element as DagInit;
			if (list == null)
				return FailInDef("expected dag init for PatFrag pattern alternative");
			let alternative = new CombinePatFrag.Alternative();
			fragment.mAlternatives.Add(alternative);
			let outerLocs = mLocs;
			mLocs = def.mLocs;
			let isParsed = ParseList(list, scope (pattern) =>
				{
					alternative.mPatterns.Add(pattern);
					return true;
				}, "pattern", scope $"{def.Name}_alt{fragment.mAlternatives.Count - 1}_pattern");
			mLocs = outerLocs;
			if (!isParsed)
				return null;
		}
		return (fragment.BuildOperandTables() && fragment.Check()) ? fragment : null;
	}

	/// Returns null after an error, which is only reported the first time.
	CombinePatFrag ParseFragment(Record def)
	{
		if (!mContext.mFragments.TryGetValue(def, var fragment))
		{
			fragment = ParseNewFragment(def);
			mContext.mFragments[def] = fragment;
			if (fragment == null)
				mContext.Diag.Error(def.mLocs, scope $"Could not parse {CombinePatFrag.cClass} '{def.Name}'");
		}
		if ((fragment != null) && !mSeenFragments.Contains(fragment))
			mSeenFragments.Add(fragment);
		return fragment;
	}
}
