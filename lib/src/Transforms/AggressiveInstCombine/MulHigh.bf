// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/AggressiveInstCombine/AggressiveInstCombine.cpp (foldMulHigh)
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.AggressiveInstCombine;

/// Match high part of long multiplication.
///
/// Considering a multiply made up of high and low parts, we can split the multiply into:
///  x * y == (xh*T + xl) * (yh*T + yl)
/// where xh == x>>32 and xl == x & 0xffffffff. T = 2^32.
/// This expands to
///  xh*yh*T*T + xh*yl*T + xl*yh*T + xl*yl
/// which can be drawn as
/// [  xh*yh  ]
///      [  xh*yl  ]
///      [  xl*yh  ]
///           [  xl*yl  ]
/// We are looking for the "high" half, which is xh*yh + xh*yl>>32 + xl*yh>>32 + some carrys. The carry makes this difficult and there are multiple
/// ways of representing it. The ones we attempt to support here are:
///  Carry:  xh*yh + carry + lowsum
///          carry = lowsum < xh*yl ? 0x1000000 : 0
///          lowsum = xh*yl + xl*yh + (xl*yl>>32)
///  Ladder: xh*yh + c2>>32 + c3>>32
///          c2 = xh*yl + (xl*yl>>32); c3 = c2&0xffffffff + xl*yh
///       or c2 = (xl*yh&0xffffffff) + xh*yl + (xl*yl>>32); c3 = xl*yh
///  Carry4: xh*yh + carry + crosssum>>32 + (xl*yl + crosssum&0xffffffff) >> 32
///          crosssum = xh*yl + xl*yh
///          carry = crosssum < xh*yl ? 0x1000000 : 0
///  Ladder4: xh*yh + (xl*yh)>>32 + (xh*yl)>>32 + low>>32;
///          low = (xl*yl)>>32 + (xl*yh)&0xffffffff + (xh*yl)&0xffffffff
class MulHighMatcher
{
	Instruction mInst;
	uint64 mHalf;
	APInt mLowMask;

	public this(Instruction inst) { mInst = inst; }

	bool Create(Value x, Value y)
	{
		let builder = scope FoldingBuilder(mInst);
		let type = mInst.mType, context = mInst.Context;
		let width = type.ScalarSizeInBits;
		var wide = context.GetInt(width * 2);
		if (type.IsVector)
			wide = type.WithNewType(wide);
		let wideX = builder.CreateZExt(x, wide);
		let wideY = builder.CreateZExt(y, wide);
		let product = builder.CreateMul(wideX, wideY, "", true);
		let high = builder.CreateLShr(product, (uint64)width);
		let result = builder.CreateTrunc(high, type, "", true);
		if (let inst = result as Instruction)
			inst.TakeName(mInst);
		mInst.ReplaceAllUsesWith(result);
		return true;
	}

	/// xl * yl
	bool IsLowLow(Value value, Value x, Value y) =>
		Match(value, m_c_Mul(m_And(m_Specific(x), m_SpecificInt(mLowMask)), m_And(m_Specific(y), m_SpecificInt(mLowMask))));

	/// xh * yl
	bool IsHighLow(Value value, Value x, Value y) =>
		Match(value, m_c_Mul(m_LShr(m_Specific(x), m_SpecificInt(mHalf)), m_And(m_Specific(y), m_SpecificInt(mLowMask))));

	bool IsCarry(Instruction carry, ref Value sum, ref Value product) =>
		Match(carry, m_OneUse(m_Select(m_OneUse(m_SpecificICmp(CmpPredicate.IULT, m_Value(ref sum), m_Value(ref product))),
			m_SpecificInt(APInt.OneBit(mLowMask.Width, (.)mHalf)), m_Zero())));

	bool FoldCarry(Value left, Value right, Instruction first, Instruction second)
	{
		var x = left, y = right;
		// Looking for LowSum >> 32 and carry (select)
		var carry = first, b = second;
		if (carry.mOpcode != .Select)
			Swap!(carry, b);
		// Carry = LowSum < XhYl ? 0x100000000 : 0
		Value lowSum = null, xhyl = null;
		if (!IsCarry(carry, ref lowSum, ref xhyl))
			return false;
		// XhYl can be Xh*Yl or Xl*Yh
		if (!IsHighLow(xhyl, x, y))
		{
			if (!IsHighLow(xhyl, y, x))
				return false;
			Swap!(x, y);
		}
		if (xhyl.HasNUsesOrMore(3))
			return false;
		// B = LowSum >> 32
		if (!Match(b, m_OneUse(m_LShr(m_Specific(lowSum), m_SpecificInt(mHalf)))) || lowSum.HasNUsesOrMore(3))
			return false;
		// LowSum = XhYl + XlYh + XlYl>>32
		Value xlyh = null, xlyl = null;
		if (!Match(lowSum, m_c_Add(m_Specific(xhyl), m_OneUse(m_c_Add(m_OneUse(m_Value(ref xlyh)), m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)))))) &&
			!Match(lowSum, m_c_Add(m_OneUse(m_Value(ref xlyh)), m_OneUse(m_c_Add(m_Specific(xhyl), m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)))))) &&
			!Match(lowSum, m_c_Add(m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)), m_OneUse(m_c_Add(m_Specific(xhyl), m_OneUse(m_Value(ref xlyh)))))))
			return false;
		// Check XlYl and XlYh
		return IsLowLow(xlyl, x, y) && IsHighLow(xlyh, y, x) && Create(x, y);
	}

	bool FoldLadder(Value x, Value y, Instruction a, Instruction b)
	{
		// xh*yh + c2>>32 + c3>>32
		//   c2 = xh*yl + (xl*yl>>32); c3 = c2&0xffffffff + xl*yh
		//   or c2 = (xl*yh&0xffffffff) + xh*yl + (xl*yl>>32); c3 = xh*yl
		Value xlyh = null, xhyl = null, xlyl = null, c2 = null, c3 = null;
		// Strip off the two expected shifts.
		if (!Match(a, m_LShr(m_Value(ref c2), m_SpecificInt(mHalf))) || !Match(b, m_LShr(m_Value(ref c3), m_SpecificInt(mHalf))))
			return false;
		if (Match(c3, m_c_Add(m_Add(m_Value(), m_Value()), m_Value())))
			Swap!(c2, c3);
		// Try to match c2 = (xl*yh&0xffffffff) + xh*yl + (xl*yl>>32)
		if (Match(c2, m_c_Add(m_c_Add(m_And(m_Specific(c3), m_SpecificInt(mLowMask)), m_Value(ref xlyh)), m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)))) ||
			Match(c2, m_c_Add(m_c_Add(m_And(m_Specific(c3), m_SpecificInt(mLowMask)), m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf))), m_Value(ref xlyh))) ||
			Match(c2, m_c_Add(m_c_Add(m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)), m_Value(ref xlyh)), m_And(m_Specific(c3), m_SpecificInt(mLowMask)))))
			xhyl = c3;
		else
		{
			// Match c3 = c2&0xffffffff + xl*yh
			if (!Match(c3, m_c_Add(m_And(m_Specific(c2), m_SpecificInt(mLowMask)), m_Value(ref xlyh))))
				Swap!(c2, c3);
			if (!Match(c3, m_c_Add(m_OneUse(m_And(m_Specific(c2), m_SpecificInt(mLowMask))), m_Value(ref xlyh))) || !c3.HasOneUse || c2.HasNUsesOrMore(3))
				return false;
			// Match c2 = xh*yl + (xl*yl >> 32)
			if (!Match(c2, m_c_Add(m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)), m_Value(ref xhyl))))
				return false;
		}
		// Match XhYl and XlYh - they can appear either way around.
		if (!IsHighLow(xlyh, y, x))
			Swap!(xlyh, xhyl);
		return IsHighLow(xlyh, y, x) && IsHighLow(xhyl, x, y) && IsLowLow(xlyl, x, y) && Create(x, y);
	}

	bool FoldLadder4(Value x, Value y, Instruction first, Instruction second, Instruction third)
	{
		///  Ladder4: xh*yh + (xl*yh)>>32 + (xh+yl)>>32 + low>>32;
		///           low = (xl*yl)>>32 + (xl*yh)&0xffffffff + (xh*yl)&0xffffffff
		// Find A = Low >> 32 and B/C = XhYl>>32, XlYh>>32.
		var a = first, b = second, c = third;
		bool IsShiftedSum(Value value) => Match(value, m_LShr(m_Add(m_Value(), m_Value()), m_SpecificInt(mHalf)));
		if (!IsShiftedSum(a))
			Swap!(a, b);
		if (!IsShiftedSum(a))
			Swap!(a, c);
		Value low = null;
		if (!Match(a, m_LShr(m_OneUse(m_Value(ref low)), m_SpecificInt(mHalf))))
			return false;
		// Match B == XhYl>>32 and C == XlYh>>32
		Value xhyl = null, xlyh = null;
		if (!Match(b, m_LShr(m_Value(ref xhyl), m_SpecificInt(mHalf))) || !Match(c, m_LShr(m_Value(ref xlyh), m_SpecificInt(mHalf))))
			return false;
		if (!IsHighLow(xhyl, x, y))
			Swap!(xhyl, xlyh);
		if (!IsHighLow(xhyl, x, y) || xhyl.HasNUsesOrMore(3) || !IsHighLow(xlyh, y, x) || xlyh.HasNUsesOrMore(3))
			return false;
		// Match Low as XlYl>>32 + XhYl&0xffffffff + XlYh&0xffffffff
		Value xlyl = null;
		let high = m_OneUse(m_And(m_Specific(xhyl), m_SpecificInt(mLowMask)));
		let cross = m_OneUse(m_And(m_Specific(xlyh), m_SpecificInt(mLowMask)));
		let shifted = m_OneUse(m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf)));
		if (!Match(low, m_c_Add(m_OneUse(m_c_Add(high, cross)), shifted)) && !Match(low, m_c_Add(m_OneUse(m_c_Add(high, shifted)), cross)) &&
			!Match(low, m_c_Add(m_OneUse(m_c_Add(cross, shifted)), high)))
			return false;
		return IsLowLow(xlyl, x, y) && Create(x, y);
	}

	bool FoldCarry4(Value left, Value right, Instruction first, Instruction second, Instruction third)
	{
		//  xh*yh + carry + crosssum>>32 + (xl*yl + crosssum&0xffffffff) >> 32
		//  crosssum = xh*yl+xl*yh
		//  carry = crosssum < xh*yl ? 0x1000000 : 0
		var x = left, y = right;
		var carry = first, b = second, c = third;
		if (carry.mOpcode != .Select)
			Swap!(carry, b);
		if (carry.mOpcode != .Select)
			Swap!(carry, c);
		// Carry = CrossSum < XhYl ? 0x100000000 : 0
		Value crossSum = null, xhyl = null;
		if (!IsCarry(carry, ref crossSum, ref xhyl))
			return false;
		if (!Match(b, m_LShr(m_Specific(crossSum), m_SpecificInt(mHalf))))
			Swap!(b, c);
		if (!Match(b, m_LShr(m_Specific(crossSum), m_SpecificInt(mHalf))))
			return false;
		Value xlyl = null, lowSum = null;
		if (!Match(c, m_LShr(m_Value(ref lowSum), m_SpecificInt(mHalf))) ||
			!Match(lowSum, m_c_Add(m_OneUse(m_LShr(m_Value(ref xlyl), m_SpecificInt(mHalf))), m_OneUse(m_And(m_Specific(crossSum), m_SpecificInt(mLowMask))))) ||
			lowSum.HasNUsesOrMore(3))
			return false;
		if (!IsLowLow(xlyl, x, y))
			return false;
		if (!IsHighLow(xhyl, x, y))
			Swap!(x, y);
		if (!IsHighLow(xhyl, x, y))
			return false;
		// CrossSum = XhYl + XlYh
		Value xlyh = null;
		if (!Match(crossSum, m_c_Add(m_Specific(xhyl), m_OneUse(m_Value(ref xlyh)))) || !IsHighLow(xlyh, y, x) || crossSum.HasNUsesOrMore(4) ||
			xhyl.HasNUsesOrMore(3))
			return false;
		return Create(x, y);
	}

	public bool Fold()
	{
		let type = mInst.mType;
		if ((mInst.mOpcode != .Add) || !type.IsIntOrIntVector)
			return false;
		let width = type.ScalarSizeInBits;
		if (width % 2 != 0)
			return false;
		mHalf = (.)(width / 2);
		mLowMask = APInt.LowBitsSet(width, width / 2);
		// X and Y are the two inputs, A, B and C are other parts of the pattern (crosssum>>32, carry, etc).
		Value x = null, y = null;
		Instruction a = null, b = null, c = null;
		let high = m_OneUse(m_Mul(m_LShr(m_Value(ref x), m_SpecificInt(mHalf)), m_LShr(m_Value(ref y), m_SpecificInt(mHalf))));
		if ((Match(mInst, m_c_Add(high, m_OneUse(m_Add(m_Instruction(ref a), m_Instruction(ref b))))) ||
			Match(mInst, m_c_Add(m_Instruction(ref a), m_OneUse(m_c_Add(high, m_Instruction(ref b)))))) && a.HasOneUse && b.HasOneUse)
		{
			if (FoldCarry(x, y, a, b) || FoldLadder(x, y, a, b))
				return true;
		}
		if ((Match(mInst, m_c_Add(high, m_OneUse(m_c_Add(m_Instruction(ref a), m_OneUse(m_Add(m_Instruction(ref b), m_Instruction(ref c))))))) ||
			Match(mInst, m_c_Add(m_Instruction(ref a), m_OneUse(m_c_Add(high, m_OneUse(m_Add(m_Instruction(ref b), m_Instruction(ref c))))))) ||
			Match(mInst, m_c_Add(m_Instruction(ref a), m_OneUse(m_c_Add(m_Instruction(ref b), m_OneUse(m_c_Add(high, m_Instruction(ref c))))))) ||
			Match(mInst, m_c_Add(m_OneUse(m_c_Add(high, m_Instruction(ref a))), m_OneUse(m_Add(m_Instruction(ref b), m_Instruction(ref c)))))) &&
			a.HasOneUse && b.HasOneUse && c.HasOneUse)
			return FoldCarry4(x, y, a, b, c) || FoldLadder4(x, y, a, b, c);
		return false;
	}
}
