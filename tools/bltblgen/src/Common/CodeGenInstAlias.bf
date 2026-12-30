// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/CodeGenInstAlias.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Another way to write an instruction in assembly.
class CodeGenInstAlias
{
	public enum ResultOperand
	{
		/// An operand of the alias. The record is a register class or an operand.
		case Named(StringView name, Record def);
		case Immediate(int64 value);
		/// A register, null for none.
		case Register(Record reg);

		/// The number of operands of the machine instruction.
		public int MIOperandCount
		{
			get
			{
				if ((this case .Named(?, let def)) && def.IsSubClassOf("Operand"))
					return Math.Max(def.GetDag("MIOperandInfo").Count, 1);
				return 1;
			}
		}
	}

	public Record mDef;
	public StringView mAsmString;
	public DagInit mResult;
	public CodeGenInstruction mInstruction;
	/// The operands for the instruction.
	public List<ResultOperand> mOperands = new .() ~ delete _;
	/// Which operand of the instruction each of them is, and which part, or -1 for the whole.
	public List<OperandPosition> mPositions = new .() ~ delete _;

	public this(Record def, CodeGenTarget target)
	{
		mDef = def;
		mResult = def.GetDag("ResultInst");
		mAsmString = def.GetString("AsmString");
		let diag = def.mRecords.mDiag;
		let op = mResult.Operator as DefInit;
		if ((op == null) || !op.mDef.IsSubClassOf("Instruction"))
			diag.Fatal(def, "result of inst alias should be an instruction");
		mInstruction = target.GetInstruction(op.mDef);

		let defOfName = scope Dictionary<StringView, Record>();
		for (int i < mResult.Count)
		{
			let arg = mResult.Args[i] as DefInit;
			if ((arg == null) || (mResult.ArgNames[i] == null))
				continue;
			let name = OperandList.NameOf(mResult, i);
			if (!defOfName.TryAdd(name, arg.mDef) && (defOfName[name] != arg.mDef))
				diag.Fatal(def, scope $"result value ${name} is both {defOfName[name].Name} and {arg.mDef.Name}!");
		}

		int position = 0;
		for (int number < mInstruction.mOperands.Count)
		{
			let operand = mInstruction.mOperands[number];
			// Tied registers are not written unless they differ in their class.
			let tied = operand.TiedOperand;
			if ((operand.mMIOperandCount == 1) && (tied != -1) && (operand.mDef.Name == mInstruction.mOperands[tied].mDef.Name))
				continue;
			if (position >= mResult.Count)
				diag.Fatal(def, "not enough arguments for instruction!");
			let arg = mResult.Args[position];
			let argName = mResult.ArgNames[position];
			void Add(StringView place, Result<ResultOperand, String> result, int part)
			{
				switch (result)
				{
				case .Ok(let value):
					mOperands.Add(value);
					mPositions.Add(.(number, part));
				case .Err(let error):
					diag.Fatal(def, scope $"in argument #{place}: {error}");
				}
			}
			if (operand.mDef.IsSubClassOf("Operand") && (operand.mMIOperandInfo.Count > 0))
			{
				if (let dag = arg as DagInit)
				{
					let argOp = dag.Operator as DefInit;
					if ((argOp == null) || (argOp.mDef.Name != operand.mDef.Name))
						diag.Fatal(def, scope $"argument #{position} operator must be {operand.mDef.Name}");
					let parts = operand.mMIOperandInfo;
					if (dag.Count != parts.Count)
						diag.Fatal(def, scope $"argument #{position} must have exactly {parts.Count} sub-arguments");
					for (int part < parts.Count)
						Add(scope $"{position}.{part}", MatchSimple(dag.Args[part], dag.ArgNames[part], ((DefInit)parts.Args[part]).mDef, target), part);
				}
				else
					Add(scope $"{position}", MatchComplex(arg, argName), -1);
			}
			else
				Add(scope $"{position}", MatchSimple(arg, argName, operand.mDef, target), -1);
			position++;
		}
		if (position != mResult.Count)
			diag.Fatal(def, "too many operands for instruction!");
	}

	/// An error ends the program, so its text is never deleted.
	static Result<ResultOperand, String> Fail(StringView message) => .Err(new String(message));

	/// Matches an argument with a register class or an operand without parts.
	Result<ResultOperand, String> MatchSimple(Init arg, StringInit argName, Record operand, CodeGenTarget target)
	{
		if (let operandClass = CodeGenTarget.AsRegClassLike(operand))
		{
			if (let argDef = (arg as DefInit)?.mDef)
			{
				if (let argClass = CodeGenTarget.AsRegClassLike(argDef))
				{
					if (argClass.IsSubClassOf("RegisterClass"))
					{
						if (!operandClass.IsSubClassOf("RegisterClass") ||
							!target.RegBank.GetRegClass(operandClass, mDef.mLocs).HasSubClass(target.RegBank.GetRegClass(argClass, mDef.mLocs)))
							return Fail(scope $"argument register class {argClass.Name} is not a subclass of operand register class {operandClass.Name}");
						if (argName == null)
							return Fail("register class argument must have a name");
					}
					return .Ok(.Named(argName.mValue, argDef));
				}
				if (argDef.IsSubClassOf("Register"))
				{
					if (!target.RegBank.GetRegClass(operandClass, mDef.mLocs).Contains(target.RegBank.GetReg(argDef)))
						return Fail(scope $"register argument {argDef.Name} is not a member of operand register class {operandClass.Name}");
					if (argName != null)
						return Fail("register argument must not have a name");
					return .Ok(.Register(argDef));
				}
				if (argDef.Name == "zero_reg")
				{
					if (argName != null)
						return Fail("register argument must not have a name");
					return .Ok(.Register(null));
				}
			}
			return Fail("argument must be a subclass of RegisterClass, RegisterOperand, or zero_reg");
		}
		if (operand.IsSubClassOf("Operand"))
		{
			if (let number = arg.ConvertTo(mDef.mRecords.mIntTy) as IntInit)
			{
				if (argName != null)
					return Fail("integer argument must not have a name");
				return .Ok(.Immediate(number.mValue));
			}
			let argDef = (arg as DefInit)?.mDef;
			if ((argDef != null) && argDef.IsSubClassOf("Operand"))
			{
				if (argName == null)
					return Fail("argument must have a name");
				return .Ok(.Named(argName.mValue, argDef));
			}
		}
		return Fail(scope $"argument must be a subclass of 'Operand' but got {operand.Name} instead");
	}

	/// Matches an argument with an operand that has parts.
	static Result<ResultOperand, String> MatchComplex(Init arg, StringInit argName)
	{
		let argDef = (arg as DefInit)?.mDef;
		if ((argDef == null) || !argDef.IsSubClassOf("Operand"))
			return Fail("argument must be a subclass of Operand");
		if (argName == null)
			return Fail("argument must have a name");
		return .Ok(.Named(argName.mValue, argDef));
	}
}
