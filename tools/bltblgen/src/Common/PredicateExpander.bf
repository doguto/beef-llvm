// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/PredicateExpander.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Turns the MCInstPredicate records of a target into C++ conditions on MI.
class PredicateExpander
{
	/// Whether MI is a reference and not a pointer.
	public bool mIsByRef = true;
	/// Whether MI is a MCInst and not a MachineInstr.
	public bool mIsForMC;
	/// In steps of two spaces.
	public int mIndent;
	public StringView mTargetName;
	/// Whether to write the opposite of the predicate.
	public bool mIsNegated;

	public this(StringView targetName, int indent = 1)
	{
		mTargetName = targetName;
		mIndent = indent;
	}

	public void AppendIndent(String os) => os.Append(' ', 2 * Math.Max(mIndent, 0));

	protected StringView Access => mIsByRef ? "." : "->";
	StringView Not => mIsNegated ? "!" : "";
	StringView EqualTo => mIsNegated ? "!=" : "==";

	/// Appends a property of an operand, passed through a function if a name is given.
	void AppendOperand(String os, Record rec, StringView property, StringView field = "OpIndex")
	{
		let hasMapper = field == "OpIndex" && (rec.GetValue("FunctionMapper") != null) && !rec.GetString("FunctionMapper").IsEmpty;
		if (hasMapper)
			os.AppendF($"{rec.GetString("FunctionMapper")}(");
		os.AppendF($"MI{Access}getOperand({rec.GetInt(field)}).{property}");
		if (hasMapper)
			os.Append(')');
	}

	void AppendOpcodeCheck(String os, List<Record> opcodes)
	{
		if (opcodes.Count == 1)
		{
			os.AppendF($"( MI{Access}getOpcode() {EqualTo} {opcodes[0].GetString("Namespace")}::{opcodes[0].Name} )");
			return;
		}
		os.AppendF($"{Not}llvm::is_contained({{");
		for (let opcode in opcodes)
			os.AppendF($"{(@opcode.Index == 0) ? "" : ", "}{opcode.GetString("Namespace")}::{opcode.Name}");
		os.AppendF($"}}, MI{Access}getOpcode())");
	}

	void ExpandSequence(String os, List<Record> predicates, StringView op)
	{
		if (predicates.Count == 1)
		{
			Expand(os, predicates[0]);
			return;
		}
		os.AppendF($"{Not}(");
		mIndent++;
		let wasNegated = mIsNegated;
		mIsNegated = false;
		for (let predicate in predicates)
		{
			os.Append('\n');
			AppendIndent(os);
			if (@predicate.Index > 0)
				os.Append(op);
			Expand(os, predicate);
		}
		mIndent--;
		os.Append('\n');
		AppendIndent(os);
		os.Append(')');
		mIsNegated = wasNegated;
	}

	/// Appends the condition for a predicate. The caller has done the indentation.
	public void Expand(String os, Record rec)
	{
		bool Is(StringView className) => rec.IsSubClassOf(className);
		void AppendConstant(bool value) => os.Append(value ? "true" : "false");

		if (Is("MCTrue"))
			AppendConstant(!mIsNegated);
		else if (Is("MCFalse"))
			AppendConstant(mIsNegated);
		else if (Is("CheckNot"))
		{
			mIsNegated = !mIsNegated;
			Expand(os, rec.GetDef("Pred"));
			mIsNegated = !mIsNegated;
		}
		else if (Is("CheckIsRegOperand") || Is("CheckIsImmOperand") || Is("CheckIsVRegOperand"))
		{
			os.Append(Not);
			AppendOperand(os, rec, Is("CheckIsRegOperand") ? "isReg() " : Is("CheckIsImmOperand") ? "isImm() " : "getReg().isVirtual()");
		}
		else if (Is("CheckRegOperand"))
		{
			AppendOperand(os, rec, "getReg()");
			let reg = rec.GetDef("Reg");
			let nameSpace = reg.GetString("Namespace");
			os.AppendF($" {EqualTo} {nameSpace}{nameSpace.IsEmpty ? "" : "::"}{reg.Name}");
		}
		else if (Is("CheckRegOperandSimple"))
		{
			os.Append(Not);
			AppendOperand(os, rec, "getReg()");
		}
		else if (Is("CheckInvalidRegOperand"))
		{
			os.Append(mIsNegated ? "" : "!");
			AppendOperand(os, rec, "getReg().isValid()");
		}
		else if (Is("CheckImmOperand"))
		{
			AppendOperand(os, rec, "getImm()");
			os.AppendF($" {EqualTo} {rec.GetInt("ImmVal")}");
		}
		else if (Is("CheckImmOperand_s"))
		{
			let value = rec.GetString("ImmVal");
			// Upstream goes on after this too.
			if (value.IsEmpty)
			{
				os.Append(Not);
				AppendOperand(os, rec, "getImm()");
			}
			AppendOperand(os, rec, "getImm()");
			os.AppendF($" {EqualTo} {value}");
		}
		else if (Is("CheckImmOperandLT"))
		{
			AppendOperand(os, rec, "getImm()");
			os.AppendF($" {mIsNegated ? ">=" : "<"} {rec.GetInt("ImmVal")}");
		}
		else if (Is("CheckImmOperandGT"))
		{
			AppendOperand(os, rec, "getImm()");
			os.AppendF($" {mIsNegated ? "<=" : ">"} {rec.GetInt("ImmVal")}");
		}
		else if (Is("CheckImmOperandSimple"))
		{
			os.Append(Not);
			AppendOperand(os, rec, "getImm()");
		}
		else if (Is("CheckSameRegOperand"))
		{
			AppendOperand(os, rec, "getReg()", "FirstIndex");
			os.AppendF($" {EqualTo} ");
			AppendOperand(os, rec, "getReg()", "SecondIndex");
		}
		else if (Is("CheckNumOperands"))
			os.AppendF($"MI{Access}getNumOperands() {EqualTo} {rec.GetInt("NumOps")}");
		else if (Is("CheckPseudo") && mIsForMC)
			AppendConstant(false);
		else if (Is("CheckPseudo") || Is("CheckOpcode"))
			AppendOpcodeCheck(os, rec.GetListOfDefs("ValidOpcodes", .. scope .()));
		else if (Is("CheckAll"))
			ExpandSequence(os, rec.GetListOfDefs("Predicates", .. scope .()), "&& ");
		else if (Is("CheckAny"))
			ExpandSequence(os, rec.GetListOfDefs("Predicates", .. scope .()), "|| ");
		else if (Is("CheckFunctionPredicate"))
			os.AppendF($"{rec.GetString(mIsForMC ? "MCInstFnName" : "MachineInstrFnName")}{mIsByRef ? "(MI)" : "(*MI)"}");
		else if (Is("CheckFunctionPredicateWithTII"))
		{
			if (mIsForMC)
				os.AppendF($"{rec.GetString("MCInstFnName")}{mIsByRef ? "(MI" : "(*MI"}, MCII)");
			else
			{
				let pointer = rec.GetString("TIIPtrName");
				os.AppendF($"{pointer.IsEmpty ? "TII" : pointer}->{rec.GetString("MachineInstrFnName")}{mIsByRef ? "(MI)" : "(*MI)"}");
			}
		}
		else if (Is("CheckNonPortable"))
		{
			if (mIsForMC)
				AppendConstant(false);
			else
				os.AppendF($"({rec.GetString("CodeBlock")})");
		}
		else if (Is("TIIPredicate"))
			os.AppendF($"{Not}{mTargetName}{mIsForMC ? "_MC::" : "InstrInfo::"}{rec.GetString("FunctionName")}{mIsByRef ? "(MI)" : "(*MI)"}");
		else
			rec.mRecords.mDiag.Fatal(rec, scope $"'{rec.Name}' is no MCInstPredicate with known rules");
	}

	/// Appends the C++ code for a MCStatement. The caller has done the indentation.
	public void ExpandStatement(String os, Record rec)
	{
		if (rec.IsSubClassOf("MCReturnStatement"))
		{
			os.Append("return ");
			Expand(os, rec.GetDef("Pred"));
			os.Append(';');
			return;
		}
		if (!rec.IsSubClassOf("MCOpcodeSwitchStatement"))
			rec.mRecords.mDiag.Fatal(rec, scope $"'{rec.Name}' is no MCStatement with known rules");
		os.AppendF($"switch(MI{Access}getOpcode()) {{\n");
		for (let entry in rec.GetListOfDefs("Cases", .. scope .()))
		{
			for (let opcode in entry.GetListOfDefs("Opcodes", .. scope .()))
			{
				AppendIndent(os);
				os.AppendF($"case {opcode.GetString("Namespace")}::{opcode.Name}:\n");
			}
			mIndent++;
			AppendIndent(os);
			ExpandStatement(os, entry.GetDef("CaseStmt"));
			mIndent--;
			os.Append('\n');
		}
		AppendIndent(os);
		os.Append("default:\n");
		// The indentation is not taken back, as in upstream.
		mIndent++;
		AppendIndent(os);
		ExpandStatement(os, rec.GetDef("DefaultCase"));
		os.Append('\n');
		AppendIndent(os);
		os.Append("} // end of switch-stmt");
	}
}

/// Writes the member functions for STIPredicate records.
class STIPredicateExpander : PredicateExpander
{
	public StringView mClassPrefix;
	/// Whether to write definitions and not only declarations.
	public bool mWritesDefinitions;

	public this(StringView targetName, int indent = 1) : base(targetName, indent)
	{
	}

	void AppendLine(String os, StringView text)
	{
		AppendIndent(os);
		os.Append(text);
		os.Append('\n');
	}

	public void Expand(String os, STIPredicateFunction fn)
	{
		let declaration = fn.mDeclaration;
		if (mIsForMC && !declaration.GetBit("ExpandForMC"))
			return;
		let name = declaration.GetString("Name");
		let updatesMask = declaration.GetBit("UpdatesOpcodeMask");
		AppendIndent(os);
		os.AppendF($"bool {mWritesDefinitions ? mClassPrefix : ""}{mWritesDefinitions ? "::" : ""}{name}(const {mIsForMC ? "MCInst" : "MachineInstr"} {mIsByRef ? "&" : "*"}MI");
		os.AppendF($"{updatesMask ? ", APInt &Mask" : ""}{mIsForMC ? ", unsigned ProcessorID" : ""}) const ");
		if (!mWritesDefinitions)
		{
			os.AppendF($"{declaration.GetBit("OverridesBaseClassMember") ? "override" : ""};\n");
			return;
		}
		os.Append("{\n");

		mIndent++;
		for (let other in declaration.GetListOfDefs("Delegates", .. scope .()))
		{
			AppendLine(os, scope $"if ({other.GetString("Name")}(MI{updatesMask ? ", Mask" : ""}{mIsForMC ? ", ProcessorID" : ""}))");
			AppendLine(os, "  return true;\n");
		}
		if (!mIsForMC)
			AppendLine(os, "unsigned ProcessorID = getSchedModel().getProcessorID();");

		AppendLine(os, scope $"switch(MI{Access}getOpcode()) {{");
		AppendLine(os, "default:");
		AppendIndent(os);
		os.Append("  break;");
		for (let group in fn.mGroups)
		{
			for (let opcode in group.mOpcodes)
			{
				os.Append('\n');
				AppendIndent(os);
				os.AppendF($"case {mTargetName}::{opcode.Name}:");
			}
			os.Append('\n');
			mIndent++;
			for (let predicate in group.mPredicates)
				ExpandPredicate(os, predicate, updatesMask);
			AppendLine(os, "break;");
			mIndent--;
		}
		AppendLine(os, "}");

		os.Append('\n');
		AppendIndent(os);
		os.Append("return ");
		Expand(os, declaration.GetDef("DefaultReturnValue"));
		os.Append(";\n");
		mIndent--;
		AppendLine(os, scope $"}} // {mClassPrefix}::{name}\n");
	}

	void ExpandPredicate(String os, STIPredicateFunction.PredicateInfo info, bool updatesMask)
	{
		AppendIndent(os);
		os.Append("if (");
		for (let processor in info.mProcessors)
			os.AppendF($"{(@processor.Index == 0) ? "" : " || "}ProcessorID == {processor}");
		os.Append(") {\n");
		mIndent++;
		if (updatesMask)
		{
			if (info.mOperandMask == 0)
				AppendLine(os, "Mask.clearAllBits();");
			else // The highest operand is the sign of the number.
				AppendLine(os, scope $"Mask = {(int64)(info.mOperandMask << (64 - info.mMaskBits)) >> (64 - info.mMaskBits)};");
		}
		AppendIndent(os);
		os.Append("return ");
		Expand(os, info.mPredicate);
		os.Append(";\n");
		mIndent--;
		AppendLine(os, "}");
	}
}
