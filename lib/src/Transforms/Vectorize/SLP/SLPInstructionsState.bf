// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BinOpSameOpcodeHelper, InstructionsState, getSameOpcode
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

/// Determines whether instructions can use the same opcode. Alternate instructions are supported. In addition, it supports interchangeable
/// instructions: ones that can be converted to another instruction with same semantics. For example, x << 1 is equal to x * 2. x * 1 is
/// equal to x | 0.
struct BinOpSameOpcodeHelper
{
	/// Sets of opcodes. MainOp stands for the opcode of the instruction itself.
	enum Ops : uint16
	{
		None = 0,
		Shl = 1,
		AShr = 2,
		Mul = 4,
		Add = 8,
		Sub = 0x10,
		And = 0x20,
		Or = 0x40,
		Xor = 0x80,
		MainOp = 0x100
	}

	const Ops cAnyOp = .Xor | .Or | .And | .Sub | .Add | .Mul | .AShr | .Shl;

	static Ops OpOf(Opcode opcode)
	{
		switch (opcode)
		{
		case .Shl: return .Shl;
		case .AShr: return .AShr;
		case .Mul: return .Mul;
		case .Add: return .Add;
		case .Sub: return .Sub;
		case .And: return .And;
		case .Or: return .Or;
		case .Xor: return .Xor;
		default: return .None;
		}
	}

	/// The operand that is a ConstantInt, if any, and its position. The right-hand side comes first. The left hand side is only looked at if
	/// the operation is commutative.
	static ConstantInt FindConstantInt(Instruction inst, out int position)
	{
		position = 1;
		if (let right = inst.GetOperand(1) as ConstantInt)
			return right;
		position = 0;
		if ((inst.mOpcode == .Sub) || (inst.mOpcode == .Shl) || (inst.mOpcode == .AShr))
			return null;
		return inst.GetOperand(0) as ConstantInt;
	}

	struct InterchangeableInfo
	{
		public Instruction mInst;
		/// What the instruction can be converted to.
		Ops mMask = .MainOp | cAnyOp;
		/// We cannot create an interchangeable instruction that does not exist in the list. For example, [x + 0, y * 1] can be converted to
		/// [x << 0, y << 0], but << does not exist in the list. In the end, we convert it to [x * 1, y * 1]. This is used to know what
		/// operations have been seen before.
		Ops mSeenBefore = .None;

		public this(Instruction inst)
		{
			mInst = inst;
		}

		/// False allows to find an alternate instruction. Directly setting the mask would destroy its state, preventing us from determining
		/// which instruction it should convert to.
		public bool TrySet(Ops seen, Ops interchangeable) mut
		{
			if ((mMask & interchangeable) == .None)
				return false;
			mSeenBefore |= seen;
			mMask &= interchangeable;
			return true;
		}

		public bool Equal(Opcode opcode) mut => (opcode == mInst.mOpcode) && TrySet(.MainOp, .MainOp);

		public Opcode Opcode
		{
			get
			{
				let candidate = mMask & mSeenBefore;
				if (candidate.HasFlag(.MainOp)) return mInst.mOpcode;
				if (candidate.HasFlag(.Shl)) return .Shl;
				if (candidate.HasFlag(.AShr)) return .AShr;
				if (candidate.HasFlag(.Mul)) return .Mul;
				if (candidate.HasFlag(.Add)) return .Add;
				if (candidate.HasFlag(.Sub)) return .Sub;
				if (candidate.HasFlag(.And)) return .And;
				if (candidate.HasFlag(.Or)) return .Or;
				Runtime.Assert(candidate.HasFlag(.Xor), "no interchangeable instruction");
				return .Xor;
			}
		}

		/// The instruction can be converted to the opcode.
		public bool HasCandidateOpcode(Opcode opcode) => (mMask & mSeenBefore & OpOf(opcode)) != .None;

		public void GetOperands(Instruction to, List<Value> result)
		{
			result.Clear();
			let fromOpcode = mInst.mOpcode, toOpcode = to.mOpcode;
			if (fromOpcode == toOpcode)
			{
				for (let operand in mInst.Operands)
					result.Add(operand);
				return;
			}
			let constant = FindConstantInt(mInst, let position);
			let from = constant.mValue;
			let width = from.Width;
			APInt value;
			switch (fromOpcode)
			{
			case .Shl:
				value = (toOpcode == .Mul) ? APInt.OneBit(width, (int)from.ZExtValue) : (toOpcode == .And) ? APInt.AllOnes(width) : APInt.Zero(width);
			case .Mul:
				value = (toOpcode == .Shl) ? APInt(width, (uint64)(from.ActiveBits - 1)) : (toOpcode == .And) ? APInt.AllOnes(width) : APInt.Zero(width);
			case .Add, .Sub:
				value = from.IsZero ? from : -from;
			case .And:
				value = (toOpcode == .Mul) ? APInt.One(width) : APInt.Zero(width);
			default:
				value = APInt.Zero(width);
			}
			let other = mInst.GetOperand(1 - position);
			let converted = ConstantInt.Get(mInst.GetOperand(position).mType, value);
			// constant + x cannot be -constant - x
			// instead, it should be x - -constant
			if ((position == 1) || (((fromOpcode == .Add) || (fromOpcode == .Or) || (fromOpcode == .Xor)) && (toOpcode == .Sub)))
			{
				result.Add(other);
				result.Add(converted);
			}
			else
			{
				result.Add(converted);
				result.Add(other);
			}
		}
	}

	InterchangeableInfo mMainOp, mAltOp;

	public this(Instruction mainOp, Instruction altOp = null)
	{
		mMainOp = .(mainOp);
		mAltOp = .(altOp);
	}

	bool InitializeAltOp(Instruction inst) mut
	{
		if (mAltOp.mInst != null)
			return true;
		if (!IsValidForAlternation(mMainOp.mInst.mOpcode) || !IsValidForAlternation(inst.mOpcode))
			return false;
		mAltOp.mInst = inst;
		return true;
	}

	public bool Add(Instruction inst) mut
	{
		let opcode = inst.mOpcode;
		// Prefer Shl, AShr, Mul, Add, Sub, And, Or and Xor over MainOp.
		let seen = OpOf(opcode);
		if (seen == .None)
			return mMainOp.Equal(opcode) || (InitializeAltOp(inst) && mAltOp.Equal(opcode));
		Ops interchangeable = seen;
		if (let constant = FindConstantInt(inst, ?))
		{
			let value = constant.mValue;
			switch (opcode)
			{
			case .Shl:
				if (value.ULt(APInt(value.Width, (uint64)value.Width)))
					interchangeable = value.IsZero ? cAnyOp : .Mul | .Shl;
			case .Mul:
				if (value.IsOne)
					interchangeable = cAnyOp;
				else if (value.IsPowerOf2)
					interchangeable = .Mul | .Shl;
			case .Add, .Sub:
				interchangeable = value.IsZero ? cAnyOp : .Sub | .Add;
			case .And:
				if (value.IsAllOnes)
					interchangeable = cAnyOp;
			case .Xor:
				if (value.IsZero)
					interchangeable = .Xor | .Or | .Sub | .Add;
			default:
				if (value.IsZero)
					interchangeable = cAnyOp;
			}
		}
		return mMainOp.TrySet(seen, interchangeable) || (InitializeAltOp(inst) && mAltOp.TrySet(seen, interchangeable));
	}

	public Opcode MainOpcode => mMainOp.Opcode;
	public bool HasCandidateOpcode(Opcode opcode) => mMainOp.HasCandidateOpcode(opcode);
	public bool HasAltOp => mAltOp.mInst != null;
	public Opcode AltOpcode => HasAltOp ? mAltOp.Opcode : MainOpcode;
	public void GetOperands(Instruction to, List<Value> result) => mMainOp.GetOperands(to, result);
}

/// Main data required for vectorization of instructions.
///
/// Main and alternate instruction are primarily determined by GetSameOpcode. Only binary operators, casts and compares support alternate
/// instructions. The vectorized output then comes from a shufflevector of both vector operations, whose cost counts as well. A rare
/// exception is TrySplitNode, where the state is derived from GetMainAltOpsNoStateVL.
struct InstructionsState
{
	public Instruction mMainOp, mAltOp;
	/// Values that are no instructions of the opcode, but can be copied by such: x is x + 0.
	public bool mHasCopyables;

	public this(Instruction mainOp, Instruction altOp, bool hasCopyables = false)
	{
		mMainOp = mainOp;
		mAltOp = altOp;
		mHasCopyables = hasCopyables;
	}

	public static Self Invalid => .(null, null);
	public bool IsValid => (mMainOp != null) && (mAltOp != null);
	public Opcode Opcode => mMainOp.mOpcode;
	public Opcode AltOpcode => mAltOp.mOpcode;
	/// Some of the instructions in the list have alternate opcodes.
	public bool IsAltShuffle => mMainOp != mAltOp;
	public bool AreInstructionsWithCopyableElements => mHasCopyables;

	/// Checks if the instruction matches either the main or alternate opcode, or can be converted to it. Null if not.
	public Instruction GetMatchingMainOpOrAltOp(Instruction inst)
	{
		if (inst.mOpcode == mMainOp.mOpcode)
			return mMainOp;
		// Prefer AltOp instead of interchangeable instruction of MainOp.
		if (inst.mOpcode == mAltOp.mOpcode)
			return mAltOp;
		if (!inst.IsBinaryOp)
			return null;
		var converter = BinOpSameOpcodeHelper(mMainOp);
		if (!converter.Add(inst) || !converter.Add(mMainOp))
			return null;
		if (IsAltShuffle && !converter.HasCandidateOpcode(mMainOp.mOpcode))
		{
			var altConverter = BinOpSameOpcodeHelper(mAltOp);
			if (altConverter.Add(inst) && altConverter.Add(mAltOp) && altConverter.HasCandidateOpcode(mAltOp.mOpcode))
				return mAltOp;
		}
		if (converter.HasAltOp && !IsAltShuffle)
			return null;
		return converter.HasAltOp ? mAltOp : mMainOp;
	}

	static bool IsMulDivLike(Opcode opcode) =>
		(opcode == .Mul) || (opcode == .FMul) || opcode.IsIntDivRem || (opcode == .FDiv) || (opcode == .FRem);
	static bool IsAddSubLike(Opcode opcode) => (opcode == .Add) || (opcode == .Sub) || (opcode == .FAdd) || (opcode == .FSub);

	// Both the main and the alternate instruction are of a kind.
	public bool IsShiftOp => mMainOp.IsShift && mAltOp.IsShift;
	public bool IsBitwiseLogicOp => mMainOp.IsBitwiseLogicOp && mAltOp.IsBitwiseLogicOp;
	public bool IsMulDivLikeOp => IsMulDivLike(Opcode) && IsMulDivLike(AltOpcode);
	public bool IsAddSubLikeOp => IsAddSubLike(Opcode) && IsAddSubLike(AltOpcode);
	public bool IsCmpOp => (mMainOp is CmpInst) && (AltOpcode == Opcode);

	public bool IsCopyableElement(Value value)
	{
		if (!mHasCopyables || IsAltShuffle || (Opcode == .GetElementPtr))
			return false;
		let inst = value as Instruction;
		if (inst == null)
			return !(value is PoisonValue);
		if ((inst.mParent != mMainOp.mParent) && (!IsVectorLikeInstWithConstOps(inst) || !IsVectorLikeInstWithConstOps(mMainOp)))
			return true;
		if (inst.mOpcode == mMainOp.mOpcode)
			return false;
		if (!inst.IsBinaryOp)
			return true;
		var converter = BinOpSameOpcodeHelper(mMainOp);
		return !converter.Add(inst) || !converter.Add(mMainOp) || converter.HasAltOp || !converter.HasCandidateOpcode(Opcode);
	}

	public bool IsNonSchedulable(Value value)
	{
		let inst = value as Instruction;
		if (mHasCopyables)
		{
			// MainOp for copyables always schedulable to correctly identify non-schedulable copyables.
			if (mMainOp == value)
				return false;
			if (IsCopyableElement(value))
			{
				// If the copyable instructions comes after MainOp (non-schedulable, but used in the block) - cannot vectorize it, will possibly
				// generate use before def.
				return (inst == null) || (inst is PHINode) || (inst.mParent != mMainOp.mParent) ||
					(DoesNotNeedToBeScheduled(inst) && !mMainOp.ComesBefore(inst));
			}
		}
		return (inst == null) || (inst is PHINode) || IsVectorLikeInstWithConstOps(inst) || DoesNotNeedToBeScheduled(value);
	}

	/// The operands the instruction has when it takes the opcode of the main or alternate instruction, which is returned.
	public Instruction ConvertTo(Instruction inst, List<Value> operands)
	{
		let selected = GetMatchingMainOpOrAltOp(inst);
		if (inst.IsBinaryOp)
			BinOpSameOpcodeHelper(inst).GetOperands(selected, operands);
		else
		{
			operands.Clear();
			for (let operand in inst.Operands)
				operands.Add(operand);
		}
		return selected;
	}
}

extension SLPBase
{
	static Instruction FindInstructionWithOpcode(Span<Value> values, Opcode opcode)
	{
		for (let value in values)
		{
			if (IsOpcode(value, opcode))
				return (Instruction)value;
		}
		return null;
	}

	/// Compatible instructions or constants, or just some other regular values.
	bool AreCompatibleCmpOps(Value baseOp0, Value baseOp1, Value op0, Value op1) =>
		(IsConstant(baseOp0) && IsConstant(op0)) || (IsConstant(baseOp1) && IsConstant(op1)) ||
		(!(baseOp0 is Instruction) && !(op0 is Instruction) && !(baseOp1 is Instruction) && !(op1 is Instruction)) || (baseOp0 == op0) || (baseOp1 == op1) ||
		GetSameOpcode(scope Value[](baseOp0, op0)).IsValid || GetSameOpcode(scope Value[](baseOp1, op1)).IsValid;

	/// The compare has similar "look" and same predicate as the base, "as is" or with its operands and predicate swapped.
	protected bool IsCmpSameOrSwapped(CmpInst baseCompare, CmpInst compare)
	{
		let basePredicate = baseCompare.mPredicate, predicate = compare.mPredicate;
		let base0 = baseCompare.GetOperand(0), base1 = baseCompare.GetOperand(1), op0 = compare.GetOperand(0), op1 = compare.GetOperand(1);
		return ((basePredicate == predicate) && AreCompatibleCmpOps(base0, base1, op0, op1)) ||
			((basePredicate == predicate.Swapped) && AreCompatibleCmpOps(base0, base1, op1, op0));
	}

	/// Total number of predicates > 2, but if consider swapped predicates compatible only 2, consider swappable predicates as compatible
	/// opcodes, not alternate.
	static bool AreSwappedPredicatesCompatible(Span<Value> values, CmpPredicate basePredicate)
	{
		uint32 unique = 1 << (int)basePredicate, plain = unique;
		for (let value in values)
		{
			let compare = value as CmpInst;
			if (compare == null)
				return false;
			let predicate = (uint32)1 << (int)compare.mPredicate, swapped = (uint32)1 << (int)compare.mPredicate.Swapped;
			plain |= predicate;
			if ((unique & (predicate | swapped)) == 0)
				unique |= predicate;
		}
		return (MathExtras.PopCount(plain) > 2) && (MathExtras.PopCount(unique) == 2);
	}

	/// Analysis of the instructions: the opcode that we suppose the whole list could be vectorized with even if its structure is diverse.
	public InstructionsState GetSameOpcode(Span<Value> values)
	{
		// Make sure these are all Instructions.
		Instruction main = null;
		int count = 0, mainIndex = 0;
		for (let value in values)
		{
			if (let inst = value as Instruction)
			{
				if (main == null)
				{
					main = inst;
					mainIndex = @value.Index;
				}
				count++;
			}
			else if (!(value is PoisonValue))
				return .Invalid;
		}
		if (main == null)
			return .Invalid;
		if (((values.Length > 2) && !(main is PHINode) && (count < values.Length / 2)) || ((values.Length == 2) && (count < 2)))
			return .Invalid;
		let isBinary = main.IsBinaryOp, isCast = main.IsCast;
		let mainCompare = main as CmpInst;
		let opcode = main.mOpcode;
		var alternate = main;
		var altOpcode = opcode;
		var helper = BinOpSameOpcodeHelper(main);
		let arePredicatesCompatible = (mainCompare != null) && AreSwappedPredicatesCompatible(values, mainCompare.mPredicate);
		// Check for one alternate opcode from another BinaryOperator.
		// TODO - generalize to support all operators (types, calls etc.).
		IntrinsicID baseID = .None;
		if (let call = InstCast.AsCallInst(main))
		{
			baseID = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			if (!VectorUtils.IsTriviallyVectorizable(baseID) && !SLPVectorVariants.HasMappings(call))
				return .Invalid;
		}
		let anyPoison = count != values.Length;
		// Check MainOp too to be sure that it matches the requirements for the instructions.
		for (let value in values.Slice(mainIndex))
		{
			let inst = value as Instruction;
			if (inst == null)
				continue;
			let instOpcode = inst.mOpcode;
			// Cannot combine poison and divisions.
			// TODO: do some smart analysis of the CallInsts to exclude divide-like intrinsics/functions only.
			if (anyPoison && (inst.IsIntDivRem || inst.IsFPDivRem || (instOpcode == .Call)))
				return .Invalid;
			if (isBinary && inst.IsBinaryOp)
			{
				if (helper.Add(inst))
					continue;
			}
			else if (isCast && inst.IsCast)
			{
				if (main.GetOperand(0).mType == inst.GetOperand(0).mType)
				{
					if ((instOpcode == opcode) || (instOpcode == altOpcode))
						continue;
					if (opcode == altOpcode)
					{
						altOpcode = instOpcode;
						alternate = inst;
						continue;
					}
				}
			}
			else if ((mainCompare != null) && (inst is CmpInst))
			{
				let compare = (CmpInst)inst;
				if (mainCompare.GetOperand(0).mType == compare.GetOperand(0).mType)
				{
					// Check for compatible operands. If the corresponding operands are not compatible - need to perform alternate vectorization.
					let basePredicate = mainCompare.mPredicate, current = compare.mPredicate, swapped = current.Swapped;
					if (((values.Length == 2) || arePredicatesCompatible) && ((basePredicate == current) || (basePredicate == swapped)))
						continue;
					if (IsCmpSameOrSwapped(mainCompare, compare))
						continue;
					let altCompare = (CmpInst)alternate;
					if (main != alternate)
					{
						if (IsCmpSameOrSwapped(altCompare, compare))
							continue;
					}
					else if (basePredicate != current)
					{
						alternate = inst;
						continue;
					}
					let altPredicate = altCompare.mPredicate;
					if ((basePredicate == current) || (basePredicate == swapped) || (altPredicate == current) || (altPredicate == swapped))
						continue;
				}
			}
			else if (instOpcode == opcode)
			{
				switch (opcode)
				{
				case .GetElementPtr:
					if ((inst.NumOperands != 2) || (inst.GetOperand(0).mType != main.GetOperand(0).mType))
						return .Invalid;
				case .ExtractElement:
					if (!IsVectorLikeInstWithConstOps(inst))
						return .Invalid;
				case .Load:
					if (!inst.IsSimple || !main.IsSimple)
						return .Invalid;
				case .Call:
					let call = (CallBase)inst, baseCall = (CallBase)main;
					if ((call.CalledFunction != baseCall.CalledFunction) || (call.HasOperandBundles && !HaveSameBundles(call, baseCall)))
						return .Invalid;
					let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
					if (id != baseID)
						return .Invalid;
					if ((id == .None) && !SLPVectorVariants.HaveSameMappings(call, baseCall))
						return .Invalid;
				default:
				}
				continue;
			}
			return .Invalid;
		}
		if (isBinary)
		{
			main = FindInstructionWithOpcode(values, helper.MainOpcode);
			alternate = FindInstructionWithOpcode(values, helper.AltOpcode);
		}
		return .(main, alternate);
	}

	/// Compares the inputs of the operand bundles.
	protected static bool HaveSameBundles(CallBase call, CallBase baseCall)
	{
		if (!baseCall.HasOperandBundles)
			return false;
		int Count(CallBase counted) => counted.mBundles.Back.mBegin + counted.mBundles.Back.mCount - counted.mNumArgs;
		if (Count(call) > Count(baseCall))
			return false;
		for (int i < Count(call))
		{
			if (call.GetOperand(call.mNumArgs + i) != baseCall.GetOperand(baseCall.mNumArgs + i))
				return false;
		}
		return true;
	}
}
