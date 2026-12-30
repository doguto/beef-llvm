// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/PseudoLoweringEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the function that turns pseudo instructions with a PseudoInstExpansion into real ones.
class PseudoLoweringEmitter
{
	/// Where an operand of the real instruction comes from.
	enum Source
	{
		case None;
		/// An operand of the pseudo instruction.
		case Operand(int number);
		case Immediate(int64 value);
		case Register(Record def);
	}

	class Expansion
	{
		public CodeGenInstruction mPseudo ~ delete _;
		public CodeGenInstruction mReal ~ delete _;
		/// By the number of the operand in the machine instruction.
		public List<Source> mSources = new .() ~ delete _;
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	List<Expansion> mExpansions = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		for (let def in records.GetAllDerivedDefinitions("PseudoInstExpansion"))
		{
			if (def.IsSubClassOf("Instruction"))
				mExpansions.Add(ReadExpansion(def));
		}
	}

	[NoReturn]
	void Fail(Record pseudo, StringView message) => mRecords.mDiag.Fatal(pseudo, scope $"In pseudo instruction '{pseudo.Name}', {message}");

	/// Finds out where an operand of the real instruction comes from.
	void ReadOperand(Expansion expansion, int first, int count, DagInit dag, int position, Record operandDef)
	{
		let pseudo = expansion.mPseudo;
		let arg = dag.Args[position];
		if (let init = arg as DefInit)
		{
			let def = init.mDef;
			if (def.IsSubClassOf("Register") || (def.Name == "zero_reg"))
			{
				expansion.mSources[first] = .Register(def);
				return;
			}
			if (def != operandDef)
				Fail(pseudo.mDef, scope $"operand type '{def.Name}' does not match expansion operand type '{operandDef.Name}'");
			let name = OperandList.NameOf(dag, position);
			let index = pseudo.mOperands.Find(name);
			if (index < 0)
				Fail(pseudo.mDef, scope $"output operand '{name}' has no matching source operand");
			let operand = pseudo.mOperands[index];
			if (count != operand.mMIOperandCount)
				Fail(pseudo.mDef, scope $"output operand '{operandDef.Name}' has a different number of sub operands than source operand '{operand.mDef.Name}'");
			for (int i < count)
				expansion.mSources[first + i] = .Operand(operand.mFirstMIOperand + i);
			return;
		}
		if (let number = arg as IntInit)
			expansion.mSources[first] = .Immediate(number.mValue);
		else if ((arg is BitsInit) && (((BitsInit)arg).ToInt() case .Ok(let value)))
			expansion.mSources[first] = .Immediate(value);
		else
			Fail(pseudo.mDef, scope $"the argument '{arg}' is not supported");
	}

	Expansion ReadExpansion(Record def)
	{
		let dag = def.GetDag("ResultInst");
		let op = dag.Operator as DefInit;
		if (op == null)
			Fail(def, "result operator is not a record");
		let name = op.mDef.Name;
		if (!op.mDef.IsSubClassOf("Instruction"))
			Fail(def, scope $"result operator '{name}' is not an instruction");
		let expansion = new Expansion();
		let real = expansion.mReal = new .(op.mDef);
		if (real.mIsCodeGenOnly || real.mIsPseudo)
			Fail(def, scope $"result operator '{name}' cannot be a pseudo instruction");
		if (real.mOperands.Count != dag.Count)
			Fail(def, scope $"result operator '{name}' has the wrong number of operands");
		expansion.mPseudo = new .(def);
		for (let operand in real.mOperands.mItems)
		{
			for (int i < operand.mMIOperandCount)
				expansion.mSources.Add(.None);
		}

		for (let operand in real.mOperands.mItems)
		{
			let first = operand.mFirstMIOperand;
			let parts = dag.Args[@operand.Index] as DagInit;
			if (parts == null)
			{
				ReadOperand(expansion, first, operand.mMIOperandCount, dag, @operand.Index, operand.mDef);
				continue;
			}
			if ((operand.mMIOperandInfo == null) || (operand.mMIOperandInfo.Count == 0))
				Fail(def, scope $"operand '{operand.mDef.Name}' does not have suboperands");
			if (operand.mMIOperandCount != parts.Count)
				Fail(def, scope $"'{parts}' has wrong number of operands for operand type '{operand.mDef.Name}'");
			for (int i < parts.Count)
				ReadOperand(expansion, first + i, 1, parts, i, ((DefInit)operand.mMIOperandInfo.Args[i]).mDef);
		}
		return expansion;
	}

	void EmitExpansion(String os, Expansion expansion)
	{
		let pseudo = expansion.mPseudo, real = expansion.mReal;
		os.AppendF($"  case {pseudo.mNamespace}::{pseudo.Name}: {{\n    MCOperand MCOp;\n");
		os.AppendF($"    Inst.setOpcode({real.mNamespace}::{real.Name});\n");
		for (let operand in real.mOperands.mItems)
		{
			os.AppendF($"    // Operand: {operand.mName}\n");
			for (int i < operand.mMIOperandCount)
			{
				switch (expansion.mSources[operand.mFirstMIOperand + i])
				{
				case .Operand(let number):
					os.AppendF($"    lowerOperand(MI->getOperand({number}), MCOp);\n    Inst.addOperand(MCOp);\n");
				case .Immediate(let value):
					os.AppendF($"    Inst.addOperand(MCOperand::createImm({(uint64)value}));\n");
				case .Register(let def):
					os.Append("    Inst.addOperand(MCOperand::createReg(");
					if (def.Name == "zero_reg")
						os.Append('0');
					else
						os.AppendF($"{def.GetString("Namespace")}::{def.Name}");
					os.Append("));\n");
				case .None:
					Fail(pseudo.mDef, scope $"operand '{operand.mName}' has no value");
				}
			}
		}
		if (real.mOperands.mIsVariadic)
		{
			int count = 0;
			for (let operand in pseudo.mOperands.mItems)
				count += operand.mMIOperandCount;
			os.AppendF($"    // variable_ops\n    for (unsigned i = {count}, e = MI->getNumOperands(); i != e; ++i)\n");
			os.Append("      if (lowerOperand(MI->getOperand(i), MCOp))\n        Inst.addOperand(MCOp);\n");
		}
		os.Append("    break;\n  }\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Pseudo-instruction MC lowering Source Fragment");
		os.AppendF($"bool {mTarget.Name}AsmPrinter::\nlowerPseudoInstExpansion(const MachineInstr *MI, MCInst &Inst) {{\n");
		if (mExpansions.IsEmpty)
			os.Append("  return false;");
		else
		{
			os.Append("  Inst.clear();\n  switch (MI->getOpcode()) {\n  default: return false;\n");
			for (let expansion in mExpansions)
				EmitExpansion(os, expansion);
			os.Append("  }\n  return true;");
		}
		os.Append("\n}\n\n");
	}
}
