// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/InstrDocsEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes a description of all instructions of a target in reStructuredText.
class InstrDocsEmitter
{
	CodeGenTarget mTarget ~ delete _;
	/// Infers flags of the instructions from their patterns.
	CodeGenDAGPatterns mPatterns ~ delete _;
	List<Record> mVariants = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mTarget = new .(records);
		mPatterns = new .(mTarget);
		mTarget.GetAsmParserVariants(mVariants);
	}

	static void AppendEscaped(String os, StringView str)
	{
		for (let c in str.RawChars)
		{
			switch (c)
			{
			case '\n': os.Append("\\n");
			case '\t': os.Append("\\t");
			case '_': os.Append("\\_");
			default: os.Append(c);
			}
		}
	}

	/// Appends a list of names, unless it is empty.
	static void EmitList(String os, StringView title, Span<StringView> names)
	{
		if (names.IsEmpty)
			return;
		os.AppendF($"{title}: ");
		for (let name in names)
			os.AppendF($"{(@name.Index > 0) ? ", " : ""}``{name}``");
		os.Append("\n\n");
	}

	static void EmitRecords(String os, StringView title, List<Record> defs)
	{
		let names = scope List<StringView>();
		for (let def in defs)
			names.Add(def.Name);
		EmitList(os, title, names);
	}

	static void EmitFlags(String os, CodeGenInstruction instruction)
	{
		let flags = scope List<StringView>();
		for (let flag in StringView[?]("isReturn", "isEHScopeReturn", "isBranch", "isIndirectBranch", "isCompare", "isMoveImm", "isBitcast", "isSelect",
			"isBarrier", "isCall", "isAdd", "isTrap", "canFoldAsLoad", "mayLoad", "mayStore", "isPredicable", "isConvertibleToThreeAddress",
			"isCommutable", "isTerminator", "isReMaterializable", "hasDelaySlot", "usesCustomInserter", "hasPostISelHook", "hasCtrlDep",
			"isNotDuplicable", "hasSideEffects", "isAsCheapAsAMove", "hasExtraSrcRegAllocReq", "hasExtraDefRegAllocReq", "isCodeGenOnly",
			"isPseudo", "isRegSequence", "isExtractSubreg", "isInsertSubreg", "isConvergent", "hasNoSchedulingInfo", "variadicOpsAreDefs",
			"isAuthenticated"))
		{
			bool isSet;
			switch (flag)
			{
			// These may be inferred.
			case "mayLoad": isSet = instruction.mMayLoad ?? false;
			case "mayStore": isSet = instruction.mMayStore ?? false;
			case "hasSideEffects": isSet = instruction.mHasSideEffects ?? false;
			case "isBitcast": isSet = instruction.mIsBitcast || instruction.mDef.GetBit(flag);
			case "isPredicable": isSet = instruction.mIsPredicable;
			default: isSet = instruction.mDef.GetBit(flag);
			}
			if (isSet)
				flags.Add(flag);
		}
		EmitList(os, "Flags", flags);
	}

	static void EmitOperands(String os, CodeGenInstruction instruction)
	{
		for (let op in instruction.mOperands.mItems)
		{
			let kind = (@op.Index < instruction.mOperands.mDefCount) ? "DEF" : "USE";
			if (op.mMIOperandCount <= 1)
			{
				os.AppendF($"* {kind} ``{op.mDef.Name}:${op.mName}``\n\n");
				continue;
			}
			for (int i < op.mMIOperandCount)
			{
				let name = OperandList.NameOf(op.mMIOperandInfo, i);
				os.AppendF($"* {kind} ``{op.mDef.Name}/{((DefInit)op.mMIOperandInfo.Args[i]).mDef.Name}:${op.mName}.{name}");
				if (name.IsEmpty)
					os.AppendF($"anon{i}");
				os.Append("``\n\n");
			}
		}
	}

	public void Run(String os)
	{
		let title = scope $"{mTarget.Name} Instructions";
		os.Append('-', title.Length);
		os.AppendF($"\n{title}\n");
		os.Append('-', title.Length);
		os.Append("\n\n");

		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			if (instruction.mNamespace == "TargetOpcode")
				continue;
			let name = AppendEscaped(.. scope .(), def.Name);
			os.AppendF($"{name}\n");
			os.Append('=', name.Length);
			os.Append("\n\n");

			if (!instruction.mAsmString.IsEmpty)
			{
				for (let variant in mVariants)
				{
					os.Append("Assembly string");
					if (mVariants.Count != 1)
						os.AppendF($" ({variant.GetString("Name")})");
					let text = CodeGenInstruction.FlattenAsmStringVariants(instruction.mAsmString, @variant.Index, .. scope .());
					os.Append(": ``");
					AppendEscaped(os, StringView(text)..Trim(' '));
					os.Append("``\n\n");
				}
			}
			EmitFlags(os, instruction);
			EmitOperands(os, instruction);
			let constraints = def.GetString("Constraints");
			if (!constraints.IsEmpty)
				os.AppendF($"Constraints: ``{constraints}``\n\n");
			EmitRecords(os, "Implicit defs", instruction.mImplicitDefs);
			EmitRecords(os, "Implicit uses", instruction.mImplicitUses);
			EmitRecords(os, "Predicates", def.GetListOfDefs("Predicates", .. scope .()));
		}
	}
}
