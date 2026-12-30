// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/Reassociate.cpp: expression trees and rewrites of single operations
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

extension ReassociatePass
{
	/// An operand of an expression and how many times it occurs.
	struct Leaf : this(Value mValue, uint64 mWeight);

	/// Inserts an instruction in front of before, with the fast-math flags of flagsFrom.
	static Instruction Insert(Instruction inst, Instruction before, Instruction flagsFrom)
	{
		inst.InsertBefore(before);
		if (inst.IsFPMathOperator)
			inst.mFlags = flagsFrom.mFlags & .FastMath;
		return inst;
	}

	static void SetName(Instruction inst, StringView name) => inst.Func.mSymbols.SetName(inst, name);

	static Instruction CreateAdd(Value a, Value b, Instruction before) =>
		Insert(new Instruction(a.mType.IsIntOrIntVector ? .Add : .FAdd, a.mType, a, b), before, before);

	static Instruction CreateMul(Value a, Value b, Instruction before) =>
		Insert(new Instruction(a.mType.IsIntOrIntVector ? .Mul : .FMul, a.mType, a, b), before, before);

	static Instruction CreateNeg(Value value, StringView name, Instruction before, Instruction flagsFrom)
	{
		let inst = value.mType.IsIntOrIntVector ? Instruction.CreateNeg(value) : Instruction.CreateFNeg(value);
		Insert(inst, before, flagsFrom);
		SetName(inst, name);
		return inst;
	}

	/// Lets replacement take over name, users and source location.
	static Instruction TakeOver(Instruction replacement, Instruction from)
	{
		Local.TakeName(replacement, from);
		from.ReplaceAllUsesWith(replacement);
		replacement.DebugLoc = from.DebugLoc;
		return replacement;
	}

	/// -x -> x * -1
	static Instruction LowerNegateToMultiply(Instruction negation)
	{
		let side = negation.IsBinaryOp ? 1 : 0;
		let type = negation.mType;
		let minusOne = type.IsIntOrIntVector ? Constant.AllOnesValue(type) : ConstantFP.Get(type, -1.0);
		let product = CreateMul(negation.GetOperand(side), minusOne, negation);
		// Leaves the operand with one user less.
		negation.SetOperand(side, Constant.NullValue(type));
		return TakeOver(product, negation);
	}

	void RedoBinaryUsers(Instruction inst)
	{
		for (let user in inst.Users)
		{
			let userInst = (Instruction)user;
			if (userInst.IsBinaryOp)
				mRedo.Add(userInst);
		}
	}

	/// Lists the operands of the expression with the given root, each of them once, with the number of occurrences.
	///
	/// The expression consists of all operations of the root's kind whose only uses are inside of it. Operands with
	/// further uses are leaves, as well as everything else. Weights count the paths from the root: for x + a with
	/// a = x + b, x has weight two.
	///
	/// Negations inside of a product become factors of -1. If that happened, the result is true, and the caller has to
	/// rewrite the expression.
	bool Linearize(Instruction root, List<Leaf> result, ref OverflowTracking flags)
	{
		let opcode = root.mOpcode;
		bool changed = false;
		let worklist = scope List<(Instruction mInst, uint64 mWeight)>();
		worklist.Add((root, 1));
		// A value with several uses counts as a leaf until all of them were found inside of the expression.
		let weights = scope Dictionary<Value, uint64>();
		let order = scope List<Value>();
		while (!worklist.IsEmpty)
		{
			let (inst, rootWeight) = worklist.PopBack();
			flags.MergeFlags(inst);
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i);
				var weight = rootWeight;
				if (let inner = AsReassociable(operand, opcode))
				{
					worklist.Add((inner, weight));
					continue;
				}
				if (weights.TryGetValue(operand, let known))
				{
					weight &+= known;
					if (!operand.HasOneUse)
					{
						weights[operand] = weight;
						continue;
					}
					weights.Remove(operand);
				}
				else if (!operand.HasOneUse)
				{
					order.Add(operand);
					weights[operand] = weight;
					continue;
				}
				// Nothing else uses the operand, so it may be changed.
				if (((opcode == .Mul) && Match(operand, m_Neg(m_Value()))) || ((opcode == .FMul) && Match(operand, m_FNeg(m_Value()))))
				{
					if (let negation = operand as Instruction)
					{
						let product = LowerNegateToMultiply(negation);
						worklist.Add((product, weight));
						RedoBinaryUsers(product);
						mRedo.Add(negation);
						changed = true;
						continue;
					}
				}
				order.Add(operand);
				weights[operand] = weight;
			}
		}

		let query = SimplifyQuery(root.DataLayout);
		for (let value in order)
		{
			if (!(weights.GetAndRemove(value) case .Ok(let pair)))
				continue;
			result.Add(.(value, pair.value));
			if (opcode == .Add)
			{
				if (flags.mAllKnownNonNegative && flags.mHasNSW)
					flags.mAllKnownNonNegative = ValueTracking.IsKnownNonNegative(value, query);
			}
			else if (opcode == .Mul)
			{
				// nuw needs factors other than zero, nsw positive ones.
				if (flags.mAllKnownNonZero && (flags.mHasNUW || (flags.mHasNSW && flags.mAllKnownNonNegative)))
				{
					flags.mAllKnownNonZero = ValueTracking.IsKnownNonZero(value, query);
					if (flags.mHasNSW && flags.mAllKnownNonNegative)
						flags.mAllKnownNonNegative = ValueTracking.IsKnownNonNegative(value, query);
				}
			}
		}
		// Weights may wrap to zero, as they do for 2^64 occurrences.
		if (result.IsEmpty)
			result.Add(.(ConstantExpr.BinOpIdentity(opcode, root.mType), 1));
		return changed;
	}

	/// Writes the operands into the expression: the first one goes to the root, the last two to the innermost operation.
	/// Existing operations are used again; what is left of them goes to the redo list.
	void Rewrite(Instruction root, List<Entry> entries, OverflowTracking flags)
	{
		let opcode = root.mOpcode;
		// Operations of the old expression that are free now.
		let spare = scope List<Instruction>();
		// Leaves may look like inner operations once they lose a use.
		let leaves = scope HashSet<Value>();
		for (let entry in entries)
			leaves.Add(entry.mValue);

		Instruction AsInner(Value value)
		{
			let inner = AsReassociable(value, opcode);
			return ((inner != null) && !leaves.Contains(inner)) ? inner : null;
		}

		void SetOperand(Instruction inst, int index, Value value)
		{
			if (let old = AsInner(inst.GetOperand(index)))
				spare.Add(old);
			inst.SetOperand(index, value);
		}

		var inst = root;
		// The innermost and the outermost operation that compute something else than before.
		Instruction innerChanged = null, outerChanged = null;
		for (int i = 0; ; i++)
		{
			if (i + 2 == entries.Count)
			{
				let lhs = entries[i].mValue, rhs = entries[i + 1].mValue;
				let oldLHS = inst.GetOperand(0), oldRHS = inst.GetOperand(1);
				if ((lhs == oldLHS) && (rhs == oldRHS))
					break;
				mChanged = true;
				if ((lhs == oldRHS) && (rhs == oldLHS))
				{
					inst.SwapOperands(0, 1);
					break;
				}
				if (lhs != oldLHS)
					SetOperand(inst, 0, lhs);
				if (rhs != oldRHS)
					SetOperand(inst, 1, rhs);
				innerChanged = inst;
				outerChanged = outerChanged ?? inst;
				break;
			}
			let rhs = entries[i].mValue;
			if (rhs != inst.GetOperand(1))
			{
				if (rhs == inst.GetOperand(0))
					inst.SwapOperands(0, 1);
				else
				{
					SetOperand(inst, 1, rhs);
					innerChanged = inst;
					outerChanged = outerChanged ?? inst;
				}
				mChanged = true;
			}
			// The rest goes into the left operand.
			if (let inner = AsInner(inst.GetOperand(0)))
			{
				inst = inner;
				continue;
			}
			Instruction inner;
			if (spare.IsEmpty)
			{
				let poison = root.Context.GetPoison(root.mType);
				inner = Insert(new Instruction(opcode, root.mType, poison, poison), root, root);
			}
			else
				inner = spare.PopBack();
			inst.SetOperand(0, inner);
			innerChanged = inst;
			outerChanged = outerChanged ?? inst;
			mChanged = true;
			inst = inner;
		}

		// Operations between the changed ones get new flags. All from there to the root move in front of the root, so that
		// the operands are available.
		bool inChangedPart = true;
		for (inst = innerChanged; inst != null; inst = FirstUser(inst))
		{
			if (inChangedPart)
			{
				if (root.IsFPMathOperator)
					inst.mFlags = root.mFlags & .FastMath;
				else
					flags.ApplyFlags(inst);
			}
			if (inst == outerChanged)
				inChangedPart = false;
			if (inst == root)
				break;
			// Only the value of the root is still the one from the source.
			if (inChangedPart)
				Local.ReplaceDbgUsesWithUndef(inst);
			inst.MoveBefore(root);
		}
		for (let left in spare)
			mRedo.Add(left);
	}

	/// Returns -value, computed in front of before. Negations of sums move to the summands, which may cancel out with
	/// other parts of an expression later.
	Value Negate(Value value, Instruction before)
	{
		if (let constant = value as Constant)
		{
			let result = constant.mType.IsFPOrFPVector ? ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, constant, before.DataLayout) : ConstantExpr.Neg(constant);
			if (result != null)
				return result;
		}
		if (let sum = AsReassociable(value, .Add, .FAdd))
		{
			sum.SetOperand(0, Negate(sum.GetOperand(0), before));
			sum.SetOperand(1, Negate(sum.GetOperand(1), before));
			if (sum.mOpcode == .Add)
				sum.mFlags &= ~(.NUW | .NSW);
			// The new negations are in front of before only.
			sum.MoveBefore(before);
			SetName(sum, scope $"{sum.Name}.neg");
			mRedo.Add(sum);
			return sum;
		}
		if (let existing = FindNegation(value, before))
		{
			mRedo.Add(existing);
			return existing;
		}
		let result = CreateNeg(value, scope $"{value.Name}.neg", before, before);
		result.DebugLoc = before.DebugLoc;
		mRedo.Add(result);
		return result;
	}

	/// Looks for a negation of the value and moves it right behind the value's definition, where it is available for before.
	static Instruction FindNegation(Value value, Instruction before)
	{
		for (let user in value.Users)
		{
			let negation = user as Instruction;
			if ((negation == null) || !IsNegation(negation) || (negation.Func != before.Func))
				continue;
			// Undefined lanes of the zero may not spread to other users.
			if (negation.IsBinaryOp && (let zero = negation.GetOperand(0) as Constant) && zero.ContainsUndefOrPoisonElement)
				continue;
			let source = value as Instruction;
			let place = (source != null) ? (Instruction)source.InsertionPointAfterDef : before.Func.mFirst.FirstNonPhi;
			if (place == null)
				continue;
			if (negation.mParent != place.mParent)
				negation.DebugLoc = null;
			negation.MoveBefore(place, false, source != null);
			if (negation.mOpcode == .Sub)
				negation.mFlags &= ~(.NUW | .NSW);
			else
				negation.AndIRFlags(before);
			return negation;
		}
		return null;
	}

	/// The value is made of or, shl, zext and load only. The backend may turn that into one wide load.
	static bool IsLoadCombineCandidate(Instruction root)
	{
		let worklist = scope List<Value>()..Add(root);
		let visited = scope HashSet<Instruction>();
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack() as Instruction;
			if (inst == null)
				return false;
			if (!visited.Add(inst))
				continue;
			switch (inst.mOpcode)
			{
			case .Or: worklist.AppendRange(inst.Operands);
			case .Shl, .ZExt: worklist.Add(inst.GetOperand(0));
			case .Load:
			default: return false;
			}
		}
		return true;
	}

	/// An addition would be next to other arithmetic. Saves time only.
	static bool ShouldConvertOrToAdd(Instruction inst)
	{
		bool IsInteresting(Value value) => (AsReassociable(value, .Add, .Sub) != null) || (AsReassociable(value, .Mul, .Shl) != null);
		return IsInteresting(inst.GetOperand(0)) || IsInteresting(inst.GetOperand(1)) || (inst.HasOneUse && IsInteresting(FirstUser(inst)));
	}

	/// x | y -> x + y for operands without common bits.
	static Instruction ConvertOrToAdd(Instruction inst)
	{
		let sum = CreateAdd(inst.GetOperand(0), inst.GetOperand(1), inst);
		sum.mFlags = .NUW | .NSW;
		return TakeOver(sum, inst);
	}

	/// x - y should become x + -y: an operand or the only user is a sum or difference.
	static bool ShouldBreakUpSubtract(Instruction inst)
	{
		if (IsNegation(inst) || (inst.GetOperand(1) is UndefValue))
			return false;
		bool IsSum(Value value) => (AsReassociable(value, .Add, .FAdd) != null) || (AsReassociable(value, .Sub, .FSub) != null);
		return IsSum(inst.GetOperand(0)) || IsSum(inst.GetOperand(1)) || (inst.HasOneUse && IsSum(FirstUser(inst)));
	}

	Instruction BreakUpSubtract(Instruction inst)
	{
		let negated = Negate(inst.GetOperand(1), inst);
		let sum = CreateAdd(inst.GetOperand(0), negated, inst);
		// Leaves the operands with one user less.
		inst.SetOperand(0, Constant.NullValue(inst.mType));
		inst.SetOperand(1, Constant.NullValue(inst.mType));
		return TakeOver(sum, inst);
	}

	/// x << c -> x * 2^c
	static Instruction ConvertShiftToMul(Instruction inst)
	{
		let type = inst.mType;
		let amount = (ConstantInt)inst.GetOperand(1);
		let factor = ConstantFold.FoldBinary(.Shl, ConstantInt.Get(type, 1), amount);
		let product = CreateMul(inst.GetOperand(0), factor, inst);
		inst.SetOperand(0, inst.Context.GetPoison(type));
		// 2^(width - 1) is a negative number, so nsw alone would mean something else there.
		product.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap);
		product.SetHasNoSignedWrap(inst.HasNoSignedWrap && (inst.HasNoUnsignedWrap || amount.mValue.ULt((uint64)type.ScalarSizeInBits - 1)));
		return TakeOver(product, inst);
	}
}
