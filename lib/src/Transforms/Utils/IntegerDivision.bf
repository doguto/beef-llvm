// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/IntegerDivision.cpp
using System;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Replaces divisions and remainders of integers by code that computes them bit by bit.
static class IntegerDivision
{
	/// Replaces an instruction and frees it.
	static void Replace(Instruction inst, Value value)
	{
		inst.ReplaceAllUsesWith(value);
		inst.EraseFromParent();
	}

	/// Of a division that is not one of vectors.
	public static void ExpandDivision(Instruction source)
	{
		var division = source;
		let builder = scope FoldingBuilder(division);
		if (division.mOpcode == .SDiv)
		{
			let shift = builder.mContext.GetInt(division.mType, (uint64)division.mType.BitWidth - 1);
			let dividend = builder.CreateFreeze(division.GetOperand(0));
			let divisor = builder.CreateFreeze(division.GetOperand(1));
			let dividendSign = builder.CreateAShr(dividend, shift);
			let divisorSign = builder.CreateAShr(divisor, shift);
			let absDividend = builder.CreateSub(builder.CreateXor(dividendSign, dividend), dividendSign);
			let absDivisor = builder.CreateSub(builder.CreateXor(divisorSign, divisor), divisorSign);
			let sign = builder.CreateXor(divisorSign, dividendSign);
			let quotient = builder.CreateUDiv(absDividend, absDivisor);
			Replace(division, builder.CreateSub(builder.CreateXor(quotient, sign), sign));
			division = quotient as Instruction;
			if (division == null)
				return;
			builder.SetInsertPoint(division);
		}
		Replace(division, GenerateUnsignedDivision(division.GetOperand(0), division.GetOperand(1), builder));
	}

	/// Of a remainder that is not one of vectors.
	public static void ExpandRemainder(Instruction source)
	{
		var remainder = source;
		let builder = scope FoldingBuilder(remainder);
		if (remainder.mOpcode == .SRem)
		{
			let shift = builder.mContext.GetInt(remainder.mType, (uint64)remainder.mType.BitWidth - 1);
			let dividend = builder.CreateFreeze(remainder.GetOperand(0));
			let divisor = builder.CreateFreeze(remainder.GetOperand(1));
			let dividendSign = builder.CreateAShr(dividend, shift);
			let divisorSign = builder.CreateAShr(divisor, shift);
			let dividendXor = builder.CreateXor(dividend, dividendSign);
			let divisorXor = builder.CreateXor(divisor, divisorSign);
			let absDividend = builder.CreateSub(dividendXor, dividendSign);
			let absDivisor = builder.CreateSub(divisorXor, divisorSign);
			let result = builder.CreateURem(absDividend, absDivisor);
			Replace(remainder, builder.CreateSub(builder.CreateXor(result, dividendSign), dividendSign));
			remainder = result as Instruction;
			if (remainder == null)
				return;
			builder.SetInsertPoint(remainder);
		}
		let dividend = builder.CreateFreeze(remainder.GetOperand(0));
		let divisor = builder.CreateFreeze(remainder.GetOperand(1));
		let quotient = builder.CreateUDiv(dividend, divisor);
		Replace(remainder, builder.CreateSub(dividend, builder.CreateMul(divisor, quotient)));
		if (let division = quotient as Instruction)
			ExpandDivision(division);
	}

	/// Long division, as __udivsi3 of compiler-rt does it. Leaves the builder behind the phi node with the result.
	static Value GenerateUnsignedDivision(Value dividendIn, Value divisorIn, FoldingBuilder builder)
	{
		let context = builder.mContext;
		let type = dividendIn.mType;
		let zero = context.GetInt(type, 0);
		let one = context.GetInt(type, 1);
		let minusOne = Constant.AllOnesValue(type);
		let highestBit = context.GetInt(type, (uint64)type.BitWidth - 1);

		let special = builder.mBlock;
		let func = special.mFunc;
		func.mSymbols.SetName(special, scope $"{special.Name}_udiv-special-cases");
		let end = BasicBlockUtils.SplitBasicBlock(builder.mBefore, "udiv-end");
		BasicBlock Add(StringView name)
		{
			let block = new BasicBlock(context);
			func.Insert(block, end);
			func.mSymbols.SetName(block, name);
			return block;
		}
		let loopExit = Add("udiv-loop-exit");
		let doWhile = Add("udiv-do-while");
		let preheader = Add("udiv-preheader");
		let first = Add("udiv-bb1");
		special.Terminator.EraseFromParent();

		// The result is 0 or the dividend if one of them is 0, if the divisor has more digits, or if the quotient needs all bits.
		builder.SetInsertPoint(special);
		let divisor = builder.CreateFreeze(divisorIn);
		let dividend = builder.CreateFreeze(dividendIn);
		let isDivisorZero = builder.CreateICmpEQ(divisor, zero);
		let isDividendZero = builder.CreateICmpEQ(dividend, zero);
		let isZero = builder.CreateOr(isDivisorZero, isDividendZero);
		Value CountZeros(Value value) => builder.CreateIntrinsic(.Ctlz, scope IRType[](type), scope Value[](value, context.GetBool(true)));
		let divisorZeros = CountZeros(divisor);
		let dividendZeros = CountZeros(dividend);
		let digits = builder.CreateSub(divisorZeros, dividendZeros);
		let isLess = builder.CreateICmpUGT(digits, highestBit);
		let returnsZero = builder.CreateLogicalOr(isZero, isLess);
		let returnsDividend = builder.CreateICmpEQ(digits, highestBit);
		let early = builder.CreateSelect(returnsZero, zero, dividend);
		builder.CreateCondBr(builder.CreateLogicalOr(returnsZero, returnsDividend), end, first);

		builder.SetInsertPoint(first);
		let steps = builder.CreateAdd(digits, one);
		let quotientStart = builder.CreateShl(dividend, builder.CreateSub(highestBit, digits));
		builder.CreateCondBr(builder.CreateICmpEQ(steps, zero), loopExit, preheader);

		builder.SetInsertPoint(preheader);
		let remainderStart = builder.CreateLShr(dividend, steps);
		let divisorMinusOne = builder.CreateAdd(divisor, minusOne);
		builder.CreateBr(doWhile);

		builder.SetInsertPoint(doWhile);
		let carryIn = builder.CreatePHI(type, 2);
		let stepsIn = builder.CreatePHI(type, 2);
		let remainderIn = builder.CreatePHI(type, 2);
		let quotientIn = builder.CreatePHI(type, 2);
		let shiftedRemainder = builder.CreateShl(remainderIn, one);
		let nextDigit = builder.CreateLShr(quotientIn, highestBit);
		let withDigit = builder.CreateOr(shiftedRemainder, nextDigit);
		let shiftedQuotient = builder.CreateShl(quotientIn, one);
		let quotient = builder.CreateOr(carryIn, shiftedQuotient);
		// All ones if the divisor fits, else 0.
		let mask = builder.CreateAShr(builder.CreateSub(divisorMinusOne, withDigit), highestBit);
		let carry = builder.CreateAnd(mask, one);
		let remainder = builder.CreateSub(withDigit, builder.CreateAnd(mask, divisor));
		let stepsLeft = builder.CreateAdd(stepsIn, minusOne);
		builder.CreateCondBr(builder.CreateICmpEQ(stepsLeft, zero), loopExit, doWhile);

		builder.SetInsertPoint(loopExit);
		let carryOut = builder.CreatePHI(type, 2);
		let quotientOut = builder.CreatePHI(type, 2);
		let whole = builder.CreateOr(carryOut, builder.CreateShl(quotientOut, one));
		builder.CreateBr(end);

		builder.SetInsertPoint(end, end.mFirst, true);
		let result = builder.CreatePHI(type, 2);
		carryIn..AddIncoming(zero, preheader).AddIncoming(carry, doWhile);
		stepsIn..AddIncoming(steps, preheader).AddIncoming(stepsLeft, doWhile);
		remainderIn..AddIncoming(remainderStart, preheader).AddIncoming(remainder, doWhile);
		quotientIn..AddIncoming(quotientStart, preheader).AddIncoming(quotient, doWhile);
		carryOut..AddIncoming(zero, first).AddIncoming(carry, doWhile);
		quotientOut..AddIncoming(quotientStart, first).AddIncoming(quotient, doWhile);
		result..AddIncoming(whole, loopExit).AddIncoming(early, special);
		return result;
	}
}
