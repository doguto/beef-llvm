// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (inline assembly)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// An operand of inline assembly while a place for it is chosen.
class AsmLoweringInfo
{
	public AsmConstraint mConstraint ~ delete _;
	/// The code that was chosen, and what it stands for.
	public StringView mCode;
	public TargetLowering.ConstraintType mConstraintType = .Unknown;
	/// The operand of the call, or null for results and clobbers.
	public Value mValue;
	/// The type of the value in the assembly, .Other if it has none.
	public MVT mType = .Other;
	// For the builder
	public SDValue mCallOperand;
	public RegsForValue mAssignedRegs = new .() ~ delete _;

	public this(AsmConstraint constraint)
	{
		mConstraint = constraint;
	}

	public bool IsOutput => mConstraint.mKind == .Output;
	public bool IsInput => mConstraint.mKind == .Input;
	public bool IsClobber => mConstraint.mKind == .Clobber;
	public bool IsLabel => mConstraint.mKind == .Label;
	public bool IsIndirect => mConstraint.mIsIndirect;
	public bool HasMatchingInput => mConstraint.MatchingInput >= 0;
	public bool IsMatchingInput => !mCode.IsEmpty && mCode[0].IsDigit;
	public int MatchedOperand => int.Parse(mCode).Value;

	/// Whether the operand accesses memory. That goes for the clobber {memory} too, without which such code could be dropped.
	public bool AccessesMemory(TargetLowering lowering)
	{
		if (IsIndirect)
			return true;
		for (let code in mConstraint.Codes)
		{
			if (lowering.GetConstraintType(code) == .Memory)
				return true;
		}
		return false;
	}
}

extension TargetLowering
{
	/// How many registers of a type an operand takes. The type can be wider than what GetRegisterType gives.
	public virtual int GetNumRegistersIn(EVT type, MVT registerVT) => GetNumRegisters(type);

	public enum ConstraintType : uint8
	{
		/// One register.
		case Register, RegisterClass, Memory;
		/// An address in memory that is not accessed.
		case Address, Immediate, Other;
		case Unknown;
	}

	/// How well a constraint fits a value.
	public const int cWeightInvalid = -1;
	public const int cWeightOkay = 0;
	public const int cWeightGood = 1;
	public const int cWeightBetter = 2;
	public const int cWeightBest = 3;
	public const int cWeightSpecificReg = cWeightOkay;
	public const int cWeightRegister = cWeightGood;
	public const int cWeightMemory = cWeightBetter;
	public const int cWeightConstant = cWeightBest;
	public const int cWeightDefault = cWeightOkay;

	/// What a constraint without the punctuation stands for.
	public virtual ConstraintType GetConstraintType(StringView constraint)
	{
		if (constraint.Length == 1)
		{
			switch (constraint[0])
			{
			case 'r': return .RegisterClass;
			case 'm', 'o', 'V': return .Memory;
			case 'p': return .Address;
			case 'n', 'E', 'F': return .Immediate;
			case 'i', 's', 'X', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', '<', '>': return .Other;
			default:
			}
		}
		if ((constraint.Length > 1) && constraint.StartsWith("{") && constraint.EndsWith("}"))
			return (constraint == "{memory}") ? .Memory : .Register;
		return .Unknown;
	}

	/// The number of a memory constraint in the flag of its operands.
	public virtual int GetInlineAsmMemConstraint(StringView constraint)
	{
		switch (constraint)
		{
		case "m", "o", "X", "p": return InlineAsmFlag.FindMemConstraint(constraint);
		default: return 0;
		}
	}

	/// What X, which matches anything, means for a type. Empty if there is nothing better.
	public virtual StringView LowerXConstraint(EVT type) => type.IsInteger ? "r" : (type.IsFloatingPoint ? "f" : "");

	/// The value of an output that is no register, for example a flag. Null if the target has no such output.
	public virtual SDValue LowerAsmOutputForConstraint(ref SDValue chain, ref SDValue glue, SDLoc loc, AsmLoweringInfo info, SelectionDAG dag) => default;

	/// Appends the operand if it is valid for the constraint.
	public virtual void LowerAsmOperandForConstraint(SDValue value, StringView constraint, List<SDValue> ops, SelectionDAG dag)
	{
		var value;
		if (constraint.Length > 1)
			return;
		let letter = constraint[0];
		if ((letter != 'X') && (letter != 'i') && (letter != 'n') && (letter != 's'))
			return;
		// Match global, constant or a sum of these with one global.
		int64 offset = 0;
		while (true)
		{
			if (letter != 's')
			{
				if (let constant = value.mNode as ConstantSDNode)
				{
					// gcc prints these as sign extended.
					let isBool = constant.APIntValue.Width == 1;
					let extended = (isBool && (GetBooleanContents(.i64) != .ZeroOrNegativeOne)) ? (int64)constant.ZExtValue : constant.SExtValue;
					ops.Add(dag.GetTargetConstant((uint64)(offset &+ extended), SDLoc(value.mNode), .i64));
					return;
				}
			}
			if (letter != 'n')
			{
				if (let global = value.mNode as GlobalAddressSDNode)
				{
					ops.Add(dag.GetTargetGlobalAddress(global.mGlobal, SDLoc(value.mNode), value.Type, offset + global.mOffset));
					return;
				}
				if (let block = value.mNode as BlockAddressSDNode)
				{
					ops.Add(dag.GetTargetBlockAddress(block.mAddress, value.Type, offset + block.mOffset, block.mTargetFlags));
					return;
				}
				if (value.mNode is BasicBlockSDNode)
				{
					ops.Add(value);
					return;
				}
			}
			let opcode = value.Opcode;
			if ((opcode != ISD.ADD) && (opcode != ISD.SUB))
				return;
			ConstantSDNode part = null;
			if ((part = value[0].mNode as ConstantSDNode) != null)
				value = value[1];
			else if ((opcode == ISD.ADD) && ((part = value[1].mNode as ConstantSDNode) != null))
				value = value[0];
			else
				return;
			offset &+= (opcode == ISD.ADD) ? part.SExtValue : -part.SExtValue;
		}
	}

	bool IsLegalClass(MCRegisterClass regClass)
	{
		for (let name in regClass.mTypes)
		{
			if (Enum.Parse<MVT>(name) case .Ok(let type))
			{
				if (IsTypeLegal(type))
					return true;
			}
		}
		return false;
	}

	public static bool IsTypeLegalForClass(MCRegisterClass regClass, MVT type)
	{
		for (let name in regClass.mTypes)
		{
			if ((Enum.Parse<MVT>(name) case .Ok(let known)) && (known == type))
				return true;
		}
		return false;
	}

	/// The register and the class for a constraint. Either can be missing.
	public virtual (Register register, MCRegisterClass regClass) GetRegForInlineAsmConstraint(StringView constraint, MVT type)
	{
		if (!constraint.StartsWith("{"))
			return (default, null);
		let name = constraint.Substring(1, constraint.Length - 2);
		(Register register, MCRegisterClass regClass) result = (default, null);
		for (int id < mRegisterInfo.NumRegClasses)
		{
			// 64 bit classes are no use on 32 bit targets.
			let regClass = mRegisterInfo.GetRegClass(id);
			if (!IsLegalClass(regClass))
				continue;
			for (let register in regClass.mRegisters)
			{
				if (!name.Equals(mRegisterInfo.GetName(register), true))
					continue;
				// Prefer a class with the requested type.
				if (IsTypeLegalForClass(regClass, type))
					return (register, regClass);
				if (result.regClass == null)
					result = (register, regClass);
			}
		}
		return result;
	}

	/// Splits the constraint string and finds the operand and type for every part.
	public void ParseConstraints(CallBase call, List<AsmLoweringInfo> infos)
	{
		let layout = call.Module.mDataLayout;
		let constraints = scope List<AsmConstraint>();
		if (AsmConstraint.ParseAll(((InlineAsm)call.Callee).mConstraints, constraints) case .Err)
			CodeGenError.Fatal(scope $"invalid constraints of inline assembly '{((InlineAsm)call.Callee).mConstraints}'");
		int alternatives = 0;
		int argIndex = 0, resultIndex = 0, labelIndex = 0;
		for (let constraint in constraints)
		{
			let info = new AsmLoweringInfo(constraint);
			infos.Add(info);
			if (constraint.mAlternatives.Count > 1)
				alternatives = Math.Max(alternatives, constraint.mAlternatives.Count);
			switch (constraint.mKind)
			{
			case .Output:
				if (info.IsIndirect)
				{
					info.mValue = call.GetOperand(argIndex);
					break;
				}
				let resultType = call.mType.IsStruct ? call.mType.mContained[resultIndex] : call.mType;
				info.mType = GetAsmOperandValueType(layout, resultType, false).Simple;
				resultIndex++;
			case .Input:
				info.mValue = call.GetOperand(argIndex);
			case .Label:
				info.mValue = call.GetSuccessor(1 + labelIndex++);
				continue;
			case .Clobber:
			}
			if (info.mValue == null)
				continue;
			var type = info.mValue.mType;
			if (info.IsIndirect)
				type = call.GetParamType(argIndex, .ElementType);
			// A vector can be wrapped in a struct.
			if (type.IsStruct && (type.mContained.Count == 1))
				type = type.mContained[0];
			if (!type.IsSingleValue && type.IsSized)
			{
				let bits = layout.TypeSizeInBits(type).FixedValue;
				switch (bits)
				{
				case 1, 8, 16, 32, 64, 128: type = call.Context.GetInt((.)bits);
				default:
				}
			}
			let valueType = GetAsmOperandValueType(layout, type, true);
			info.mType = valueType.IsSimple ? valueType.Simple : .Other;
			argIndex++;
		}

		if (alternatives != 0)
		{
			int best = 0, bestWeight = -1;
			for (int alternative < alternatives)
			{
				let weight = GetAlternativeWeight(infos, alternative);
				if (weight > bestWeight)
				{
					bestWeight = weight;
					best = alternative;
				}
			}
			for (let info in infos)
			{
				if (!info.IsClobber && (best < info.mConstraint.mAlternatives.Count))
					info.mConstraint.mAlternative = best;
			}
		}

		for (let info in infos)
		{
			if (!info.HasMatchingInput)
				continue;
			let input = infos[info.mConstraint.MatchingInput];
			if (info.mType == input.mType)
				continue;
			let outputClass = GetRegForInlineAsmConstraint(info.mCode, info.mType).regClass;
			let inputClass = GetRegForInlineAsmConstraint(input.mCode, input.mType).regClass;
			if ((IsIntOrFP(info.mType) != IsIntOrFP(input.mType)) || (outputClass != inputClass))
				CodeGenError.Fatal("Unsupported asm: input constraint with a matching output constraint of incompatible type!");
		}
	}

	static bool IsIntOrFP(MVT type) => EVT(type).IsInteger || EVT(type).IsFloatingPoint;

	EVT GetAsmOperandValueType(DataLayout layout, IRType type, bool allowUnknown) => GetValueType(layout, type, allowUnknown);

	int GetAlternativeWeight(List<AsmLoweringInfo> infos, int alternative)
	{
		int sum = 0;
		for (let info in infos)
		{
			if (info.IsClobber)
				continue;
			// Integers cannot share a register with floating point.
			if (info.HasMatchingInput)
			{
				let input = infos[info.mConstraint.MatchingInput];
				if ((info.mType != input.mType) && ((EVT(info.mType).IsInteger != EVT(input.mType).IsInteger) || (EVT(info.mType).Bits != EVT(input.mType).Bits)))
					return -1;
			}
			// One that has several, but fewer than others, has no codes for the rest.
			let count = info.mConstraint.mAlternatives.Count;
			if ((alternative >= count) && (count > 1))
				return -1;
			let codes = (alternative < count) ? info.mConstraint.mAlternatives[alternative] : info.mConstraint.Codes;
			int best = cWeightInvalid;
			for (let code in codes)
				best = Math.Max(best, GetSingleConstraintMatchWeight(info, code));
			if (best == cWeightInvalid)
				return -1;
			sum += best;
		}
		return sum;
	}

	/// How well a value fits one code.
	public virtual int GetSingleConstraintMatchWeight(AsmLoweringInfo info, StringView constraint)
	{
		if (info.mValue == null)
			return cWeightDefault;
		switch (constraint[0])
		{
		case 'i', 'n': return (info.mValue is ConstantInt) ? cWeightConstant : cWeightInvalid;
		case 's': return (info.mValue is GlobalValue) ? cWeightConstant : cWeightInvalid;
		case 'E', 'F': return (info.mValue is ConstantFP) ? cWeightConstant : cWeightInvalid;
		case '<', '>', 'm', 'o', 'V': return cWeightMemory;
		case 'r', 'g': return info.mValue.mType.IsInteger ? cWeightRegister : cWeightInvalid;
		default: return cWeightDefault;
		}
	}

	/// Immediates are best if they can be emitted. More general places come before special ones.
	static int GetConstraintPriority(ConstraintType type)
	{
		switch (type)
		{
		case .Immediate, .Other: return 4;
		case .Memory, .Address: return 3;
		case .RegisterClass: return 2;
		case .Register: return 1;
		case .Unknown: return 0;
		}
	}

	/// The codes that could be used for an operand, the preferred ones first.
	public void GetConstraintPreferences(AsmLoweringInfo info, List<(StringView code, ConstraintType type)> result)
	{
		for (let code in info.mConstraint.Codes)
		{
			let type = GetConstraintType(code);
			if (info.IsIndirect && (type != .Memory) && (type != .Register) && (type != .RegisterClass))
				continue;
			// Operands that match another are registers.
			if ((type == .Memory) && info.HasMatchingInput)
				continue;
			// Keep the order of equal ones.
			int at = result.Count;
			while ((at > 0) && (GetConstraintPriority(result[at - 1].type) < GetConstraintPriority(type)))
				at--;
			result.Insert(at, (code, type));
		}
	}

	/// Chooses the code for an operand. The value may be null if it is not known yet.
	public void ComputeConstraintToUse(AsmLoweringInfo info, SDValue value, SelectionDAG dag = null)
	{
		let codes = info.mConstraint.Codes;
		if (codes.Count == 1)
		{
			info.mCode = codes[0];
			info.mConstraintType = GetConstraintType(info.mCode);
		}
		else
		{
			let preferences = GetConstraintPreferences(info, .. scope List<(StringView code, ConstraintType type)>());
			if (preferences.IsEmpty)
				return;
			int best = 0;
			for (; (best < preferences.Count) && ((preferences[best].type == .Other) || (preferences[best].type == .Immediate)); best++)
			{
				// Without the value, take them anyway if this is the first call.
				if (!value.IsValid || (dag == null))
					continue;
				let ops = LowerAsmOperandForConstraint(value, preferences[best].code, .. scope List<SDValue>(), dag);
				if (!ops.IsEmpty)
					break;
			}
			if (best == preferences.Count)
				best = 0;
			info.mCode = preferences[best].code;
			info.mConstraintType = preferences[best].type;
		}

		if ((info.mCode != "X") || (info.mValue == null))
			return;
		// Constants are handled elsewhere. For functions, the type here is that of the result, which is no use.
		if ((info.mValue is ConstantInt) || (info.mValue is IRFunction))
			return;
		if ((info.mValue is BasicBlock) || (info.mValue is BlockAddress))
		{
			info.mCode = "i";
			return;
		}
		let replacement = LowerXConstraint(info.mType);
		if (!replacement.IsEmpty)
		{
			info.mCode = replacement;
			info.mConstraintType = GetConstraintType(info.mCode);
		}
	}

	/// Appends the registers that inline assembly names as changed.
	public void GetInlineAsmClobbers(CallBase call, List<MCRegister> registers)
	{
		let infos = scope List<AsmLoweringInfo>();
		defer { ClearAndDeleteItems!(infos); }
		ParseConstraints(call, infos);
		for (let info in infos)
		{
			if (!info.IsClobber)
				continue;
			ComputeConstraintToUse(info, default);
			let register = GetRegForInlineAsmConstraint(info.mCode, info.mType).register;
			if (register.IsValid)
				registers.Add(register.Physical);
		}
	}
}
