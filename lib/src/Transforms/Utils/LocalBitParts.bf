// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of recognizeBSwapOrBitReverseIdiom in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Finds out where each bit of a value comes from.
class BitPartCollector
{
	const int cMaxDepth = 48;
	public const int8 cUnset = -1;

	public class Part
	{
		/// All bits come from this value, or are zero.
		public Value mProvider;
		/// For each bit its number in the provider. At most 128 bits.
		public int8[] mBits ~ delete _;

		public this(Value provider, int width)
		{
			mProvider = provider;
			mBits = new int8[width];
			for (var bit in ref mBits)
				bit = cUnset;
		}
	}

	bool mBSwaps, mBitReversals;
	bool mFoundRoot;
	/// Null for values that do not fit.
	Dictionary<Value, Part> mParts = new .() ~ DeleteDictionaryAndValues!(_);

	public this(bool bswaps, bool bitReversals)
	{
		mBSwaps = bswaps;
		mBitReversals = bitReversals;
	}

	public Part Collect(Value value, int depth = 0)
	{
		if (mParts.TryGetValue(value, let known))
			return known;
		// Values met again on the way do not fit.
		mParts[value] = null;
		let part = Compute(value, depth);
		mParts[value] = part;
		return part;
	}

	Part Compute(Value value, int depth)
	{
		let width = value.mType.ScalarSizeInBits;
		if ((width > 128) || (depth == cMaxDepth))
			return null;
		Value x = null, y = null;
		APInt c = default;
		if (value is Instruction)
		{
			if (Match(value, m_Or(m_Value(ref x), m_Value(ref y))))
			{
				let a = Collect(x, depth + 1);
				if (a?.mProvider == null)
					return null;
				let b = Collect(y, depth + 1);
				if (b?.mProvider != a.mProvider)
					return null;
				for (int i < width)
				{
					if ((a.mBits[i] != cUnset) && (b.mBits[i] != cUnset) && (a.mBits[i] != b.mBits[i]))
						return null;
				}
				let result = new Part(a.mProvider, width);
				for (int i < width)
					result.mBits[i] = (a.mBits[i] == cUnset) ? b.mBits[i] : a.mBits[i];
				return result;
			}
			if (Match(value, m_LogicalShift(m_Value(ref x), m_APInt(ref c))))
			{
				if (c.UGe((uint64)width))
					return null;
				let amount = (int)c.ZExtValue;
				if (!mBitReversals && (amount % 8 != 0))
					return null;
				let a = Collect(x, depth + 1);
				if (a == null)
					return null;
				let result = new Part(a.mProvider, width);
				let isLeft = ((Instruction)value).mOpcode == .Shl;
				for (int i < width - amount)
					result.mBits[isLeft ? i + amount : i] = a.mBits[isLeft ? i : i + amount];
				return result;
			}
			if (Match(value, m_And(m_Value(ref x), m_APInt(ref c))))
			{
				if (!mBitReversals && (c.PopCount() % 8 != 0))
					return null;
				let a = Collect(x, depth + 1);
				if (a == null)
					return null;
				let result = new Part(a.mProvider, width);
				for (int i < width)
				{
					if (c[i])
						result.mBits[i] = a.mBits[i];
				}
				return result;
			}
			if (Match(value, m_ZExt(m_Value(ref x))) || Match(value, m_Trunc(m_Value(ref x))))
			{
				let a = Collect(x, depth + 1);
				if (a == null)
					return null;
				let result = new Part(a.mProvider, width);
				for (int i < Math.Min(width, a.mBits.Count))
					result.mBits[i] = a.mBits[i];
				return result;
			}
			if (Match(value, m_BitReverse(m_Value(ref x))))
			{
				let a = Collect(x, depth + 1);
				if (a == null)
					return null;
				let result = new Part(a.mProvider, width);
				for (int i < width)
					result.mBits[width - 1 - i] = a.mBits[i];
				return result;
			}
			if (Match(value, m_BSwap(m_Value(ref x))))
			{
				let a = Collect(x, depth + 1);
				if (a == null)
					return null;
				let result = new Part(a.mProvider, width);
				for (int i < width)
					result.mBits[width - 8 - (i & ~7) + (i & 7)] = a.mBits[i];
				return result;
			}
			let isLeft = Match(value, m_FShl(m_Value(ref x), m_Value(ref y), m_APInt(ref c)));
			if (isLeft || Match(value, m_FShr(m_Value(ref x), m_Value(ref y), m_APInt(ref c))))
			{
				var amount = (int)c.URem((uint64)width);
				if (!isLeft)
					amount = width - amount;
				if (!mBitReversals && (amount % 8 != 0))
					return null;
				let a = Collect(x, depth + 1);
				if (a?.mProvider == null)
					return null;
				let b = Collect(y, depth + 1);
				if (b?.mProvider != a.mProvider)
					return null;
				let result = new Part(a.mProvider, width);
				for (int i < width)
					result.mBits[i] = (i >= amount) ? a.mBits[i - amount] : b.mBits[i + width - amount];
				return result;
			}
		}
		// Anything else is the provider. A second one cannot be merged with the first.
		if (mFoundRoot)
			return null;
		mFoundRoot = true;
		let result = new Part(value, width);
		for (int i < width)
			result.mBits[i] = (.)i;
		return result;
	}
}

extension Local
{
	/// Recognizes byte swaps and bit reversals made of shifts and masks. The new instructions stand in front of inst, and the
	/// last one has the same value.
	public static bool RecognizeBSwapOrBitReverseIdiom(Instruction inst, bool matchBSwaps, bool matchBitReversals, List<Instruction> inserted)
	{
		if (!Match(inst, m_Or(m_Value(), m_Value())) && !Match(inst, m_FShl(m_Value(), m_Value(), m_Value())) &&
			!Match(inst, m_FShr(m_Value(), m_Value(), m_Value())) && !Match(inst, m_BSwap(m_Value())))
			return false;
		if (!matchBSwaps && !matchBitReversals)
			return false;
		let type = inst.mType, context = inst.Context;
		if (!type.IsIntOrIntVector || (type.ScalarSizeInBits == 1) || (type.ScalarSizeInBits > 128))
			return false;
		let collector = scope BitPartCollector(matchBSwaps, matchBitReversals);
		let part = collector.Collect(inst);
		if (part == null)
			return false;

		// Upper bits that are zero allow a narrower operation.
		let bits = part.mBits;
		int width = bits.Count;
		while ((width > 0) && (bits[width - 1] == BitPartCollector.cUnset))
			width--;
		if (width == 0)
			return false;
		let demandedType = type.WithScalarType(context.GetInt(width));
		var mask = APInt.AllOnes(width);
		bool isBSwap = matchBSwaps && (width % 16 == 0), isBitReverse = matchBitReversals;
		for (int i = 0; (i < width) && (isBSwap || isBitReverse); i++)
		{
			let from = (int)bits[i];
			if (from == BitPartCollector.cUnset)
			{
				mask.ClearBit(i);
				continue;
			}
			isBSwap &= (from % 8 == i % 8) && (from / 8 == width / 8 - i / 8 - 1);
			isBitReverse &= from == width - i - 1;
		}
		if (!isBSwap && !isBitReverse)
			return false;

		Value Insert(Instruction created, StringView name)
		{
			created.InsertBefore(inst);
			inst.Func.mSymbols.SetName(created, name);
			inserted.Add(created);
			return created;
		}
		Value Resize(Value value, IRType to, StringView name)
		{
			let from = value.mType.ScalarSizeInBits, size = to.ScalarSizeInBits;
			return Insert(new Instruction((from == size) ? .BitCast : (from > size) ? .Trunc : .ZExt, to, value), name);
		}
		var provider = part.mProvider;
		if (demandedType != provider.mType)
			provider = Resize(provider, demandedType, "trunc");
		let func = Intrinsic.Get(isBSwap ? "llvm.bswap" : "llvm.bitreverse").Declare(inst.Module, demandedType);
		var result = Insert(new CallBase(.Call, func.mValueType, func, scope Value[](provider)), "rev");
		if (!mask.IsAllOnes)
			result = Insert(new Instruction(.And, demandedType, result, ConstantInt.Get(demandedType, mask)), "mask");
		if (type != demandedType)
			Resize(result, type, "zext");
		return true;
	}
}
