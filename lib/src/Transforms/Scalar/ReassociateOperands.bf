// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/Reassociate.cpp: simplification of operand lists
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

extension ReassociatePass
{
	static void SortEntries(List<Entry> entries) => Algorithms.StableSort(entries, scope (a, b) => a.mRank > b.mRank);

	/// Simplifies a sorted list of operands. Returns the value of the whole expression if it is not an expression of the
	/// same kind any more.
	Value OptimizeExpression(Instruction root, List<Entry> entries)
	{
		let opcode = root.mOpcode;
		while (true)
		{
			// Constants have the lowest rank.
			Constant constant = null;
			while (!entries.IsEmpty)
			{
				let last = entries.Back.mValue as Constant;
				if (last == null)
					break;
				let folded = (constant == null) ? last : ConstantFolding.ConstantFoldBinaryOpOperands(opcode, last, constant, root.DataLayout);
				if (folded == null)
					break;
				constant = folded;
				entries.PopBack();
			}
			if (entries.IsEmpty)
				return constant;
			if ((constant != null) && (constant != ConstantExpr.BinOpIdentity(opcode, root.mType)))
			{
				if (constant == ConstantExpr.BinOpAbsorber(opcode, root.mType))
					return constant;
				entries.Add(.(0, constant));
			}
			if (entries.Count == 1)
				return entries[0].mValue;

			let count = entries.Count;
			Value result = null;
			switch (opcode)
			{
			case .And, .Or: result = OptimizeBitwise(opcode, entries);
			case .Xor: result = OptimizeXor(root, entries);
			case .Add, .FAdd: result = OptimizeAdd(root, entries);
			case .Mul, .FMul: result = OptimizeMul(root, entries);
			default:
			}
			if ((result != null) || (entries.Count == count))
				return result;
		}
	}

	/// Looks for a value among the operands with the same rank as the one at index. Returns index if it is not there.
	static int FindOperand(List<Entry> entries, int index, Value value)
	{
		bool IsMatch(int at)
		{
			let candidate = entries[at].mValue;
			if (candidate == value)
				return true;
			let a = candidate as Instruction, b = value as Instruction;
			return (a != null) && (b != null) && a.IsIdenticalTo(b);
		}
		let rank = entries[index].mRank;
		for (int i = index + 1; (i < entries.Count) && (entries[i].mRank == rank); i++)
		{
			if (IsMatch(i))
				return i;
		}
		for (int i = index - 1; (i >= 0) && (entries[i].mRank == rank); i--)
		{
			if (IsMatch(i))
				return i;
		}
		return index;
	}

	static bool IsRepeated(List<Entry> entries, int index) => (index + 1 < entries.Count) && (entries[index + 1].mValue == entries[index].mValue);

	/// x & ~x -> 0, x | ~x -> -1, x & x -> x, x | x -> x, x ^ x -> 0
	static Value OptimizeBitwise(Opcode opcode, List<Entry> entries)
	{
		for (int i = 0; i < entries.Count; i++)
		{
			Value inverted = null;
			if (Match(entries[i].mValue, m_Not(m_Value(ref inverted))) && (FindOperand(entries, i, inverted) != i))
			{
				if (opcode == .And)
					return Constant.NullValue(inverted.mType);
				if (opcode == .Or)
					return Constant.AllOnesValue(inverted.mType);
			}
			// Equal operands are neighbours, as the list is sorted.
			if (!IsRepeated(entries, i))
				continue;
			if (opcode != .Xor)
				entries.RemoveAt(i);
			else if (entries.Count == 2)
				return Constant.NullValue(entries[0].mValue.mType);
			else
				entries.RemoveRange(i, 2);
			i--;
		}
		return null;
	}

	// Exclusive or

	/// An operand other than a constant: x | c or x & c. Everything else counts as x | 0.
	class XorOperand
	{
		/// Null once the operand is gone.
		public Value mValue;
		public Value mSymbol;
		public APInt mConstant;
		public uint32 mRank;
		public bool mIsOr;

		public void Set(Value value)
		{
			mValue = value;
			mSymbol = value;
			mIsOr = true;
			mConstant = .(value.mType.ScalarSizeInBits, 0);
			let inst = value as Instruction;
			if ((inst == null) || ((inst.mOpcode != .Or) && (inst.mOpcode != .And)))
				return;
			for (int side = 1; side >= 0; side--)
			{
				// A constant on the left comes first, in the rare case that both are constant.
				if (!Match(inst.GetOperand(1 - side), m_APInt(ref mConstant)))
					continue;
				mSymbol = inst.GetOperand(side);
				mIsOr = inst.mOpcode == .Or;
				return;
			}
		}

		public void Clear()
		{
			mValue = null;
			mSymbol = null;
		}
	}

	/// Returns null for zero.
	static Value CreateAnd(Instruction before, Value value, APInt mask)
	{
		if (mask.IsZero)
			return null;
		if (mask.IsAllOnes)
			return value;
		let inst = Instruction.CreateBinary(.And, value, ConstantInt.Get(value.mType, mask));
		inst.InsertBefore(before);
		SetName(inst, "and.ra");
		inst.DebugLoc = before.DebugLoc;
		return inst;
	}

	void RedoOperand(XorOperand operand)
	{
		if (let inst = operand.mValue as Instruction)
			mRedo.Add(inst);
	}

	/// (x | c) ^ c -> x & ~c
	bool CombineXor(Instruction before, XorOperand operand, ref APInt constant, out Value result)
	{
		result = null;
		if (!operand.mIsOr || operand.mConstant.IsZero || !operand.mValue.HasOneUse || (operand.mConstant != constant))
			return false;
		result = CreateAnd(before, operand.mSymbol, ~operand.mConstant);
		constant ^= operand.mConstant;
		RedoOperand(operand);
		return true;
	}

	/// Combines two operands with the same x. A result of null means zero.
	bool CombineXor(Instruction before, XorOperand operandA, XorOperand operandB, ref APInt constant, out Value result)
	{
		result = null;
		if (operandA.mSymbol != operandB.mSymbol)
			return false;
		let swap = !operandA.mIsOr && operandB.mIsOr;
		let first = swap ? operandB : operandA, second = swap ? operandA : operandB;
		// With x | a = (x & ~a) ^ a everything becomes (x & mask) ^ rest.
		var mask = first.mConstant ^ second.mConstant;
		var rest = APInt(mask.Width, 0);
		if (first.mIsOr != second.mIsOr)
		{
			mask = ~mask;
			rest = first.mConstant;
		}
		else if (first.mIsOr)
			rest = mask;
		// The code may not grow. The combination of two masks never does.
		if (first.mIsOr && !mask.IsZero && !mask.IsAllOnes)
		{
			let dead = 1 + (first.mValue.HasOneUse ? 1 : 0) + (second.mValue.HasOneUse ? 1 : 0);
			if ((constant.IsZero ? 2 : 1) > dead)
				return false;
		}
		result = CreateAnd(before, first.mSymbol, mask);
		constant ^= rest;
		RedoOperand(first);
		RedoOperand(second);
		return true;
	}

	Value OptimizeXor(Instruction root, List<Entry> entries)
	{
		if (let value = OptimizeBitwise(.Xor, entries))
			return value;
		if (entries.Count == 1)
			return null;
		let type = entries[0].mValue.mType;
		var constant = APInt(type.ScalarSizeInBits, 0);
		let operands = scope List<XorOperand>();
		for (let entry in entries)
		{
			var number = APInt();
			if (Match(entry.mValue, m_APInt(ref number)))
			{
				constant ^= number;
				continue;
			}
			let operand = scope:: XorOperand();
			operand.Set(entry.mValue);
			operand.mRank = GetRank(operand.mSymbol);
			operands.Add(operand);
		}
		// Brings operands with the same x together, those that are available early first.
		let sorted = scope List<XorOperand>()..AddRange(operands);
		Algorithms.StableSort(sorted, scope (a, b) => a.mRank < b.mRank);

		XorOperand previous = null;
		bool changed = false;
		for (let current in sorted)
		{
			if (!constant.IsZero && CombineXor(root, current, ref constant, let value))
			{
				changed = true;
				if (value == null)
				{
					current.Clear();
					continue;
				}
				current.Set(value);
			}
			if ((previous == null) || (current.mSymbol != previous.mSymbol))
			{
				previous = current;
				continue;
			}
			if (CombineXor(root, current, previous, ref constant, let combined))
			{
				previous.Clear();
				changed = true;
				if (combined != null)
				{
					current.Set(combined);
					previous = current;
				}
				else
				{
					current.Clear();
					previous = null;
				}
			}
		}
		if (!changed)
			return null;
		entries.Clear();
		for (let operand in operands)
		{
			if (operand.mValue != null)
				entries.Add(MakeEntry(operand.mValue));
		}
		if (!constant.IsZero)
			entries.Add(.(0, ConstantInt.Get(type, constant)));
		if (entries.IsEmpty)
			return Constant.NullValue(type);
		return (entries.Count == 1) ? entries[0].mValue : null;
	}

	// Addition

	Value OptimizeAdd(Instruction root, List<Entry> entries)
	{
		for (int i = 0; i < entries.Count; i++)
		{
			let value = entries[i].mValue;
			if (IsRepeated(entries, i))
			{
				// x + x + x -> x * 3
				int end = i;
				while ((end < entries.Count) && (entries[end].mValue == value))
					end++;
				let type = value.mType;
				let factor = type.IsIntOrIntVector ? ConstantInt.Get(type, (uint64)(end - i)) : ConstantFP.Get(type, (double)(end - i));
				entries.RemoveRange(i, end - i);
				let product = CreateMul(value, factor, root);
				SetName(product, "factor");
				product.DebugLoc = root.DebugLoc;
				// The value may be a product itself.
				mRedo.Add(product);
				if (entries.IsEmpty)
					return product;
				entries.Insert(0, MakeEntry(product));
				i--;
				continue;
			}

			// x + -x -> 0, x + ~x -> -1
			Value opposite = null;
			let isNegation = Match(value, m_Neg(m_Value(ref opposite))) || Match(value, m_FNeg(m_Value(ref opposite)));
			let isNot = !isNegation && Match(value, m_Not(m_Value(ref opposite)));
			if (!isNegation && !isNot)
				continue;
			let found = FindOperand(entries, i, opposite);
			if (found == i)
				continue;
			let sum = isNot ? Constant.AllOnesValue(opposite.mType) : Constant.NullValue(opposite.mType);
			if (entries.Count == 2)
				return sum;
			entries.RemoveAt(Math.Max(i, found));
			entries.RemoveAt(Math.Min(i, found));
			// Goes on with the operand that took the place of this one.
			i -= (found < i) ? 2 : 1;
			if (isNot)
				entries.Add(.(0, sum));
		}
		return FactorSum(root, entries);
	}
	/// Lists the factors of nested products without further uses.
	static void FindFactors(Value value, List<Value> factors)
	{
		if (let product = AsReassociable(value, .Mul, .FMul))
		{
			FindFactors(product.GetOperand(1), factors);
			FindFactors(product.GetOperand(0), factors);
		}
		else
			factors.Add(value);
	}

	/// The positive counterpart of a negative constant, or null.
	static Value GetPositive(Value value)
	{
		if (let number = value as ConstantInt)
			return (number.mValue.IsNegative && !number.mValue.IsSignedMin) ? ConstantInt.Get(value.Context, -number.mValue) : null;
		if (let number = value as ConstantFP)
			return number.mValue.IsNegative ? ConstantFP.Get(value.mType, -number.mValue) : null;
		return null;
	}

	/// Finds the factor that most of the summands have.
	static Value FindCommonFactor(List<Entry> entries, out int occurrences)
	{
		occurrences = 0;
		Value best = null;
		let counts = scope Dictionary<Value, int>();
		let factors = scope List<Value>();
		let seen = scope HashSet<Value>();
		for (let entry in entries)
		{
			if (AsReassociable(entry.mValue, .Mul, .FMul) == null)
				continue;
			factors.Clear();
			FindFactors(entry.mValue, factors);
			seen.Clear();
			for (let listed in factors)
			{
				// A negative constant counts as its opposite, too, as the sign can move elsewhere.
				var factor = listed;
				while ((factor != null) && seen.Add(factor))
				{
					let count = counts.GetValueOrDefault(factor) + 1;
					counts[factor] = count;
					if (count > occurrences)
					{
						occurrences = count;
						best = factor;
					}
					factor = GetPositive(factor);
				}
			}
		}
		return best;
	}

	/// a * b + a * c + d -> a * (b + c) + d
	Value FactorSum(Instruction root, List<Entry> entries)
	{
		let factor = FindCommonFactor(entries, let occurrences);
		if (occurrences <= 1)
			return null;
		// Holds uses of the factor while products lose it. Otherwise it might become part of an expression on the way.
		let holder = new Instruction(.Add, factor.mType, factor, factor);
		let rests = scope List<Value>();
		for (int i = 0; i < entries.Count; i++)
		{
			let product = entries[i].mValue;
			if (AsReassociable(product, .Mul, .FMul) == null)
				continue;
			let rest = RemoveFactor(product, factor, root.DebugLoc);
			if (rest == null)
				continue;
			// The product may be there several times.
			for (int j = entries.Count - 1; j >= i; j--)
			{
				if (entries[j].mValue == product)
				{
					rests.Add(rest);
					entries.RemoveAt(j);
				}
			}
			i--;
		}
		holder.DropAllReferences();
		delete holder;

		var sum = rests[0];
		for (int i = 1; i < rests.Count; i++)
		{
			let inst = CreateAdd(sum, rests[i], root);
			SetName(inst, "reass.add");
			inst.DebugLoc = root.DebugLoc;
			sum = inst;
		}
		// There may be more to factor out of the sum.
		if (let inst = sum as Instruction)
			mRedo.Add(inst);
		let result = CreateMul(sum, factor, root);
		SetName(result, "reass.mul");
		result.DebugLoc = root.DebugLoc;
		mRedo.Add(result);
		if (entries.IsEmpty)
			return result;
		entries.Insert(0, MakeEntry(result));
		return null;
	}

	/// Divides a product by one of its factors or the negated factor. Returns null if it has no such factor.
	Value RemoveFactor(Value value, Value factor, MDNode location)
	{
		let product = AsReassociable(value, .Mul, .FMul);
		if (product == null)
			return null;
		let leaves = scope List<Leaf>();
		var flags = OverflowTracking();
		mChanged |= Linearize(product, leaves, ref flags);
		let factors = scope List<Entry>();
		for (let leaf in leaves)
		{
			let entry = MakeEntry(leaf.mValue);
			for (uint64 i = 0; i < leaf.mWeight; i++)
				factors.Add(entry);
		}

		bool isFound = false, isNegated = false;
		for (let entry in factors)
		{
			isFound = entry.mValue == factor;
			if (!isFound)
			{
				let number = factor as ConstantInt, other = entry.mValue as ConstantInt;
				let fpNumber = factor as ConstantFP, fpOther = entry.mValue as ConstantFP;
				isNegated = ((number != null) && (other != null) && (number.mValue == -other.mValue)) ||
					((fpNumber != null) && (fpOther != null) && (fpNumber.mValue == -fpOther.mValue));
			}
			if (isFound || isNegated)
			{
				factors.RemoveAt(@entry.Index);
				break;
			}
		}
		if (!isFound && !isNegated)
		{
			// The operands may have been changed.
			Rewrite(product, factors, flags);
			return null;
		}

		let next = product.mNext;
		var result = factors[0].mValue;
		if (factors.Count == 1)
			mRedo.Add(product);
		else
		{
			Rewrite(product, factors, flags);
			result = product;
		}
		if (isNegated)
		{
			let negation = CreateNeg(result, "neg", next, product);
			negation.DebugLoc = location;
			result = negation;
		}
		return result;
	}

	// Multiplication

	struct Power : this(Value mBase, int mExponent);

	/// Turns chains of multiplications with repeated factors into fewer ones, which use intermediate results again.
	Value OptimizeMul(Instruction root, List<Entry> entries)
	{
		let powers = scope List<Power>();
		if ((entries.Count < 4) || !CollectPowers(entries, powers))
			return null;
		let builder = scope FoldingBuilder(root);
		let result = BuildPowers(builder, root.mOpcode, root.mFlags & .FastMath, powers);
		if (entries.IsEmpty)
			return result;
		let entry = MakeEntry(result);
		int index = 0;
		while ((index < entries.Count) && (entries[index].mRank > entry.mRank))
			index++;
		entries.Insert(index, entry);
		return null;
	}

	/// Takes even numbers of equal operands out of the list, highest number first. Fails when there are too few, as the
	/// result has to have fewer operations.
	static bool CollectPowers(List<Entry> entries, List<Power> powers)
	{
		int CountRun(int start)
		{
			int end = start + 1;
			while ((end < entries.Count) && (entries[end].mValue == entries[start].mValue))
				end++;
			return end - start;
		}
		int sum = 0;
		for (int i = 0; i < entries.Count;)
		{
			let count = CountRun(i);
			if (count > 1)
				sum += count;
			i += count;
		}
		if (sum < 4)
			return false;
		for (int i = 0; i < entries.Count;)
		{
			let count = CountRun(i);
			let even = count & ~1;
			if (even > 0)
			{
				powers.Add(.(entries[i].mValue, even));
				entries.RemoveRange(i, even);
			}
			i += count - even;
		}
		Algorithms.StableSort(powers, scope (a, b) => a.mExponent > b.mExponent);
		return true;
	}

	static Value MultiplyAll(FoldingBuilder builder, Opcode opcode, InstFlags flags, List<Value> values)
	{
		var product = values.PopBack();
		while (!values.IsEmpty)
			product = builder.Binary(opcode, product, values.PopBack(), default, flags);
		return product;
	}

	/// Computes the product of powers with falling exponents.
	Value BuildPowers(FoldingBuilder builder, Opcode opcode, InstFlags flags, List<Power> powers)
	{
		// Bases with the same exponent are multiplied first.
		let merged = scope List<Power>();
		let values = scope List<Value>();
		for (int i = 0; i < powers.Count;)
		{
			let exponent = powers[i].mExponent;
			let start = i;
			while ((i < powers.Count) && (powers[i].mExponent == exponent))
				values.Add(powers[i++].mBase);
			if ((i - start == 1) || (exponent == 0))
			{
				merged.Add(.(powers[start].mBase, exponent));
				values.Clear();
				continue;
			}
			let product = MultiplyAll(builder, opcode, flags, values);
			if (let inst = product as Instruction)
				mRedo.Add(inst);
			merged.Add(.(product, exponent));
		}
		// x^(2n + 1) = x * (x^n)^2, for all of them at the same time.
		for (var power in ref merged)
		{
			if (power.mExponent % 2 == 1)
				values.Add(power.mBase);
			power.mExponent /= 2;
		}
		if (merged[0].mExponent > 0)
		{
			let root = BuildPowers(builder, opcode, flags, merged);
			values.Add(root);
			values.Add(root);
		}
		return MultiplyAll(builder, opcode, flags, values);
	}
}
