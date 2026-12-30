// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/CodeGenInstruction.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// What an instruction demands of the register for an operand.
enum OperandConstraint
{
	case None;
	/// The register is written before all inputs have been read.
	case EarlyClobber;
	/// The register is the same as that of another operand, given by its number in the machine instruction.
	case Tied(int operand);
}

/// The position of an operand and of a part of it.
struct OperandPosition : this(int mOperand, int mPart)
{
	public static int operator<=>(Self a, Self b) => (a.mOperand != b.mOperand) ? (a.mOperand <=> b.mOperand) : (a.mPart <=> b.mPart);
}

/// An operand in the assembly of an instruction. It can stand for several operands of the machine instruction.
class OperandInfo
{
	public Record mDef;
	public StringView mName;
	/// The names of the parts, empty for those without.
	public List<StringView> mPartNames = new .() ~ delete _;
	public StringView mPrinterMethod;
	/// The method that encodes each part, empty for getMachineOpValue.
	public List<StringView> mEncoderMethods = new .() ~ delete _;
	/// A qualified value of MCOI::OperandType.
	public String mOperandType = new .() ~ delete _;
	/// The first operand of the machine instruction.
	public int mFirstMIOperand;
	public int mMIOperandCount;
	/// The parts, or null.
	public DagInit mMIOperandInfo;
	public List<OperandConstraint> mConstraints = new .() ~ delete _;

	/// The number of the operand that this one has to share a register with, or -1.
	public int TiedOperand
	{
		get
		{
			for (let constraint in mConstraints)
			{
				if (constraint case .Tied(let operand))
					return operand;
			}
			return -1;
		}
	}
}

/// The operands of an instruction, outputs first.
class OperandList
{
	public Record mDef;
	public int mDefCount;
	public List<OperandInfo> mItems = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, OperandPosition> mParts = new .() ~ delete _;
	public bool mIsPredicable;
	public bool mHasOptionalDef;
	public bool mIsVariadic;

	public this(Record def)
	{
		mDef = def;
		let diag = def.mRecords.mDiag;
		DagInit GetList(StringView field, StringView kind, StringView op)
		{
			let dag = def.GetDag(field);
			let opDef = dag.Operator as DefInit;
			if (opDef == null)
				diag.Fatal(def, scope $"{def.Name}: invalid {kind} list: use '{op}'");
			if (opDef.mDef.Name != op)
				diag.Fatal(def, scope $"{def.Name}: invalid def name for {kind} list: use '{op}'");
			return dag;
		}
		let outs = GetList("OutOperandList", "output", "outs");
		let ins = GetList("InOperandList", "input", "ins");
		mDefCount = outs.Count;

		int machineOperand = 0;
		let names = scope HashSet<StringView>();
		bool hasVariadicOuts = false;
		for (int i < outs.Count + ins.Count)
		{
			let isOut = i < outs.Count;
			let dag = isOut ? outs : ins;
			let position = isOut ? i : i - outs.Count;
			var arg = dag.Args[position];
			let name = NameOf(dag, position);
			let parts = arg as DagInit;
			if (parts != null)
				arg = parts.Operator;
			let argDef = arg as DefInit;
			if (argDef == null)
				diag.Fatal(def, scope $"Illegal operand for the '{def.Name}' instruction!");

			let rec = argDef.mDef;
			StringView printMethod = "printOperand", encoderMethod = "", type = "OPERAND_UNKNOWN", nameSpace = "MCOI";
			int count = 1;
			DagInit info = null;
			if (rec.IsSubClassOf("RegisterOperand") || rec.IsSubClassOf("Operand"))
			{
				printMethod = rec.GetString("PrintMethod");
				type = rec.GetString("OperandType");
				nameSpace = rec.GetString("OperandNamespace");
				encoderMethod = rec.GetString("EncoderMethod");
				if (!rec.IsSubClassOf("RegisterOperand"))
				{
					info = rec.GetDag("MIOperandInfo");
					let op = info.Operator as DefInit;
					if ((op == null) || (op.mDef.Name != "ops"))
						diag.Fatal(def, scope $"Bad value for MIOperandInfo in operand '{rec.Name}'\n");
					if (info.Count > 0)
						count = info.Count;
					if (rec.IsSubClassOf("PredicateOp"))
						mIsPredicable = true;
					else if (rec.IsSubClassOf("OptionalDefOperand"))
						mHasOptionalDef = true;
				}
			}
			else if (rec.Name == "variable_ops")
			{
				hasVariadicOuts |= isOut;
				mIsVariadic = true;
				continue;
			}
			else if (rec.IsSubClassOf("RegisterClassLike"))
				type = "OPERAND_REGISTER";
			else if (!rec.IsSubClassOf("PointerLikeRegClass") && !rec.IsSubClassOf("unknown_class"))
				diag.Fatal(def, scope $"Unknown operand class '{rec.Name}' in '{def.Name}' instruction!");

			[NoReturn]
			void Fail(StringView message) => diag.Fatal(def, scope $"In instruction '{def.Name}', operand #{i}{message}");
			if (name.IsEmpty)
				Fail(" has no name!");
			if (!names.Add(name))
				Fail(" has the same name as a previous operand!");

			let operand = new OperandInfo();
			operand.mDef = rec;
			operand.mName = name;
			operand.mPrinterMethod = printMethod;
			operand.mOperandType.AppendF($"{nameSpace}::{type}");
			operand.mFirstMIOperand = machineOperand;
			operand.mMIOperandCount = count;
			operand.mMIOperandInfo = info;
			for (int j < count)
			{
				operand.mPartNames.Add("");
				operand.mEncoderMethods.Add("");
				operand.mConstraints.Add(.None);
			}
			if (parts != null)
			{
				if (info == null)
					Fail(scope $" has {parts.Count} sub-arg names, but no sub-operands");
				if (parts.Count != info.Count)
					Fail(scope $" has {parts.Count} sub-arg names, expected {info.Count}");
				for (int j < parts.Count)
				{
					if (!(parts.Args[j] is UnsetInit))
						Fail(scope $" sub-arg #{j} has unexpected operand (expected only $name).");
					let partName = NameOf(parts, j);
					if (partName.IsEmpty)
						Fail(" has no name!");
					if (!names.Add(partName))
						Fail(scope $" sub-arg #{j} has the same name as a previous operand!");
					let partDef = ((DefInit)info.Args[j]).mDef;
					if ((partDef.GetValue("EncoderMethod") != null) && !partDef.IsUnset("EncoderMethod"))
						operand.mEncoderMethods[j] = partDef.GetString("EncoderMethod");
					operand.mPartNames[j] = partName;
					mParts[partName] = .(mItems.Count, j);
				}
			}
			else if (!encoderMethod.IsEmpty)
				operand.mEncoderMethods[0] = encoderMethod;
			mItems.Add(operand);
			machineOperand += count;
		}
		if (hasVariadicOuts)
			mDefCount--;
	}

	/// The name of an argument, empty if it has none.
	public static StringView NameOf(DagInit dag, int position) => dag.ArgNames[position]?.mValue ?? "";

	public int Count => mItems.Count;
	public OperandInfo this[int index] => mItems[index];

	/// The position of an operand, or -1.
	public int Find(StringView name)
	{
		for (let operand in mItems)
		{
			if (operand.mName == name)
				return @operand.Index;
		}
		return -1;
	}

	/// The position of an operand that has to exist.
	public int Get(StringView name)
	{
		let index = Find(name);
		if (index < 0)
			mDef.mRecords.mDiag.Fatal(mDef, scope $"'{mDef.Name}' does not have an operand named '${name}'!");
		return index;
	}

	public bool TryGetPart(StringView name, out OperandPosition position) => mParts.TryGetValue(name, out position);

	/// Finds an operand like $foo or a part of one like $foo.bar.
	public OperandPosition Parse(StringView op, bool allowWhole = true)
	{
		[NoReturn]
		void Fail(StringView message) => mDef.mRecords.mDiag.Fatal(mDef, scope $"{mDef.Name}: {message}");
		if (!op.StartsWith('$'))
			Fail(scope $"Illegal operand name: '{op}'");
		var name = op.Substring(1);
		StringView partName = "";
		let dot = name.IndexOf('.');
		if (dot >= 0)
		{
			partName = name.Substring(dot + 1);
			if (partName.IsEmpty)
				Fail(scope $"illegal empty suboperand name in '{op}'");
			name = name.Substring(0, dot);
		}
		if (TryGetPart(name, let position))
		{
			if (!partName.IsEmpty)
				Fail(scope $"Cannot use dotted suboperand name within suboperand '{name}'");
			return position;
		}
		let index = Get(name);
		if (partName.IsEmpty)
		{
			if ((mItems[index].mMIOperandCount > 1) && !allowWhole)
				Fail(scope $"Illegal to refer to whole operand part of complex operand '{op}'");
			return .(index, 0);
		}
		let part = mItems[index].mMIOperandInfo?.IndexOf(partName) ?? -1;
		if (part < 0)
			Fail(scope $"unknown suboperand name in '{op}'");
		return .(index, part);
	}

	/// The number of the operand in the machine instruction.
	public int Flatten(OperandPosition position) => mItems[position.mOperand].mFirstMIOperand + position.mPart;

	/// The operand for a number in the machine instruction.
	public OperandPosition Unflatten(int number)
	{
		for (int i = 0;; i++)
		{
			if (mItems[i].mFirstMIOperand + mItems[i].mMIOperandCount > number)
				return .(i, number - mItems[i].mFirstMIOperand);
		}
	}

	/// The first position from a start on with, or without, a space or tab. -1 if there is none.
	static int FindSpace(StringView str, int start, bool isSpace = true)
	{
		for (int i = start; i < str.Length; i++)
		{
			if (((str[i] == ' ') || (str[i] == '\t')) == isSpace)
				return i;
		}
		return -1;
	}

	/// Reads "@earlyclobber $a" or "$a = $b".
	void ParseConstraint(StringView str)
	{
		[NoReturn]
		void Fail(StringView message) => mDef.mRecords.mDiag.Fatal(mDef, message);
		void SetConstraint(OperandPosition position, StringView name, OperandConstraint constraint)
		{
			ref OperandConstraint place = ref mItems[position.mOperand].mConstraints[position.mPart];
			if (!(place case .None))
				Fail(scope $"Operand '{name}' of '{mDef.Name}' cannot have multiple constraints!");
			place = constraint;
		}

		let start = FindSpace(str, 0, false);
		var end = FindSpace(str, 0);
		// A space before the constraint ends an empty word, as for upstream.
		StringView word = "";
		if ((start >= 0) && ((end < 0) || (end > start)))
			word = (end < 0) ? str.Substring(start) : str.Substring(start, end - start);
		else if (start >= 0)
			word = str.Substring(start);
		if (word == "@earlyclobber")
		{
			var name = str.Substring(end + 1);
			let nameStart = FindSpace(name, 0, false);
			if (nameStart < 0)
				Fail(scope $"Illegal format for @earlyclobber constraint in '{mDef.Name}': '{str}'");
			name = name.Substring(nameStart);
			SetConstraint(Parse(name, false), name, .EarlyClobber);
			return;
		}

		let equals = str.IndexOf('=');
		if ((equals <= 0) || (FindSpace(str, equals) != equals + 1) || ((str[equals - 1] != ' ') && (str[equals - 1] != '\t')))
			Fail(scope $"Unrecognized constraint '{str}' in '{mDef.Name}'");
		end = (start < 0) ? -1 : FindSpace(str, start);
		if ((end < 0) || (end > equals))
			Fail(scope $"Illegal format for tied-to constraint in '{mDef.Name}': '{str}'");
		let leftName = str.Substring(start, end - start);
		let left = Parse(leftName, false);
		let rightStart = FindSpace(str, equals + 1, false);
		if (rightStart < 0)
			Fail(scope $"Illegal format for tied-to constraint: '{str}'");
		let rightName = str.Substring(rightStart);
		let right = Parse(rightName, false);

		// One has to be an output and the other one an input. The latter gets the constraint.
		let isLeftFirst = (left <=> right) < 0;
		let dest = isLeftFirst ? left : right, source = isLeftFirst ? right : left;
		let destName = isLeftFirst ? leftName : rightName, sourceName = isLeftFirst ? rightName : leftName;
		if (dest.mOperand >= mDefCount)
			Fail(scope $"Input operands '{leftName}' and '{rightName}' of '{mDef.Name}' cannot be tied!");
		if (source.mOperand < mDefCount)
			Fail(scope $"Output operands '{leftName}' and '{rightName}' of '{mDef.Name}' cannot be tied!");
		if (!(mItems[source.mOperand].mConstraints[source.mPart] case .None))
			Fail(scope $"Operand '{sourceName}' of '{mDef.Name}' cannot have multiple constraints!");
		let number = Flatten(dest);
		for (let operand in mItems)
		{
			for (let constraint in operand.mConstraints)
			{
				if ((constraint case .Tied(let other)) && (other == number))
					Fail(scope $"Operand '{destName}' of '{mDef.Name}' cannot have multiple operands tied to it!");
			}
		}
		SetConstraint(source, sourceName, .Tied(number));
	}

	/// Reads a list of constraints with commas between them.
	public void ParseConstraints(StringView str)
	{
		for (let constraint in str.Split(','))
		{
			if (!constraint.IsEmpty)
				ParseConstraint(constraint);
		}
	}
}

/// An instruction. Most of its flags are only in the record.
class CodeGenInstruction
{
	public Record mDef;
	public StringView mNamespace;
	public StringView mAsmString;
	public OperandList mOperands ~ delete _;
	public List<Record> mImplicitDefs = new .() ~ delete _;
	public List<Record> mImplicitUses = new .() ~ delete _;
	public bool mIsPseudo;
	public bool mIsCodeGenOnly;
	public bool mIsPredicable;
	// These can be left to be inferred from the pattern.
	public bool? mMayLoad;
	public bool? mMayStore;
	public bool? mHasSideEffects;
	public bool mIsBitcast;
	public bool mHasChain;
	public bool mIsChainInferred;
	/// The pattern that the flags were inferred from, or null.
	public Record mInferredFrom;
	/// The reason or the feature mask that makes the instruction deprecated, or empty.
	public String mDeprecatedReason = new .() ~ delete _;
	public bool mHasComplexDeprecationPredicate;
	/// The number that the instruction has in the target.
	public int mEnumValue;

	public this(Record def)
	{
		mDef = def;
		mOperands = new .(def);
		mNamespace = def.GetString("Namespace");
		mAsmString = def.GetString("AsmString");
		mIsPseudo = def.GetBit("isPseudo");
		mIsCodeGenOnly = def.GetBit("isCodeGenOnly");
		mIsPredicable = !def.GetBit("isUnpredicable") && (mOperands.mIsPredicable || def.GetBit("isPredicable"));
		mMayLoad = GetFlag("mayLoad");
		mMayStore = GetFlag("mayStore");
		mHasSideEffects = GetFlag("hasSideEffects");
		def.GetListOfDefs("Defs", mImplicitDefs);
		def.GetListOfDefs("Uses", mImplicitUses);
		mOperands.ParseConstraints(def.GetString("Constraints"));
		if (def.GetValue("ComplexDeprecationPredicate") != null)
		{
			mHasComplexDeprecationPredicate = true;
			mDeprecatedReason.Append(def.GetString("ComplexDeprecationPredicate"));
		}
		else if (def.GetValue("DeprecatedFeatureMask") != null)
			def.GetValueInit("DeprecatedFeatureMask").ToString(mDeprecatedReason);
	}

	/// The value of a bit that may be unset.
	bool? GetFlag(StringView field)
	{
		if (mDef.IsUnset(field))
			return null;
		return mDef.GetBit(field);
	}

	public StringView Name => mDef.Name;
	public bool HasUndefinedFlags => !mMayLoad.HasValue || !mMayStore.HasValue || !mHasSideEffects.HasValue;
	/// Whether the encoding is a dag of its parts.
	public bool HasVariableLengthEncoding => (mDef.GetValue("Inst") != null) && (mDef.GetValueInit("Inst") is DagInit);

	public void AppendQualifiedName(String strBuffer) => strBuffer.AppendF($"{mNamespace}::{Name}");

	/// Whether an operand of a generic instruction has a property like IsPointer.
	public bool HasOperandProperty(StringView list, int index, StringView property)
	{
		let dag = mDef.GetDag(list);
		if (index >= dag.Count)
			return false;
		let arg = dag.Args[index] as DefInit;
		return (arg != null) && arg.mDef.IsSubClassOf("TypedOperand") && arg.mDef.GetBit(property);
	}

	/// Appends an assembly string with one of the variants for each {a|b}.
	public static void FlattenAsmStringVariants(StringView str, int variant, String strBuffer)
	{
		var rest = str;
		while (true)
		{
			int start = 0;
			while ((start < rest.Length) && !((rest[start] == '{') && ((start == 0) || ((rest[start - 1] != '$') && (rest[start - 1] != '\\')))))
				start++;
			strBuffer.Append(rest.Substring(0, start));
			if (start == rest.Length)
				return;
			int end = ++start;
			for (int depth = 1; end < rest.Length; end++)
			{
				if ((rest[end] == '}') && (rest[end - 1] != '\\'))
				{
					if (--depth == 0)
						break;
				}
				else if (rest[end] == '{')
					depth++;
			}
			// Missing variants are empty.
			var selection = rest.Substring(start, end - start);
			for (int i < variant)
			{
				let bar = selection.IndexOf('|');
				selection = (bar < 0) ? "" : selection.Substring(bar + 1);
			}
			let bar = selection.IndexOf('|');
			strBuffer.Append((bar < 0) ? selection : selection.Substring(0, bar));
			rest = rest.Substring(Math.Min(end + 1, rest.Length));
		}
	}
}
