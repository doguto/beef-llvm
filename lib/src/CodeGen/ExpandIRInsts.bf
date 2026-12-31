// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExpandIRInsts.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Replaces conversions between floating point and integers, divisions and remainders if the integers are too wide for the code generator. Vectors are
/// split into their elements.
static class ExpandIRInsts
{
	public static bool Run(IRFunction func, TargetLowering lowering)
	{
		for (let type in MVT[?](.f16, .f32, .f64))
		{
			if (lowering.GetOperationAction(ISD.FREM, EVT(type)) == .Expand)
				CodeGenError.Fatal("the expansion of 'frem' before instruction selection");
		}
		let work = scope List<Instruction>();
		for (let block in func.Blocks)
		{
			Instruction next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.mNext;
				if (!IsTooWide(inst, lowering))
					continue;
				if (inst.GetOperand(0).mType.IsVector)
					Scalarize(inst, work);
				else
					work.Add(inst);
			}
		}
		if (work.IsEmpty)
			return false;
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			switch (inst.mOpcode)
			{
			case .FPToUI, .FPToSI: ExpandFPToInt(inst);
			case .UIToFP, .SIToFP: ExpandIntToFP(inst);
			case .UDiv, .SDiv: IntegerDivision.ExpandDivision(inst);
			default: IntegerDivision.ExpandRemainder(inst);
			}
		}
		return true;
	}

	static bool IsTooWide(Instruction inst, TargetLowering lowering)
	{
		let type = inst.mType;
		if (type.IsScalableVector)
			return false;
		switch (inst.mOpcode)
		{
		case .FPToUI, .FPToSI: return type.ScalarType.BitWidth > lowering.mMaxLargeFPConvertBitWidth;
		case .UIToFP, .SIToFP: return inst.GetOperand(0).mType.ScalarType.BitWidth > lowering.mMaxLargeFPConvertBitWidth;
		case .UDiv, .SDiv, .URem, .SRem:
			if (type.ScalarType.BitWidth <= lowering.mMaxDivRemBitWidth)
				return false;
			// The code generator knows better ways for powers of two.
			let divisor = inst.GetOperand(1) as ConstantInt;
			if (divisor == null)
				return true;
			let isSigned = (inst.mOpcode == .SDiv) || (inst.mOpcode == .SRem);
			return !((isSigned && divisor.mValue.IsNegative) ? -divisor.mValue : divisor.mValue).IsPowerOf2;
		default: return false;
		}
	}

	static void Scalarize(Instruction inst, List<Instruction> work)
	{
		let builder = scope FoldingBuilder(inst);
		Value result = builder.mContext.GetPoison(inst.mType);
		for (uint64 i < inst.mType.NumElements)
		{
			let element = builder.CreateExtractElement(inst.GetOperand(0), i);
			let value = inst.IsCast ? builder.CreateCast(inst.mOpcode, element, inst.mType.ScalarType) :
				builder.CreateBinOp(inst.mOpcode, element, builder.CreateExtractElement(inst.GetOperand(1), i));
			result = builder.CreateInsertElement(result, value, i);
			if (let scalar = value as Instruction)
			{
				scalar.CopyIRFlags(inst);
				work.Add(scalar);
			}
		}
		inst.ReplaceAllUsesWith(result);
		inst.EraseFromParent();
	}

	/// The blocks of an expansion: the code before the instruction, then the added ones, then the code behind.
	static BasicBlock Split(FoldingBuilder builder, StringView entrySuffix, StringView endName, Span<StringView> names, Span<BasicBlock> added)
	{
		let entry = builder.mBlock;
		let func = entry.mFunc;
		func.mSymbols.SetName(entry, scope $"{entry.Name}{entrySuffix}");
		let end = BasicBlockUtils.SplitBasicBlock(builder.mBefore, endName);
		for (int i < names.Length)
		{
			let block = new BasicBlock(builder.mContext);
			func.Insert(block, end);
			func.mSymbols.SetName(block, names[i]);
			added[i] = block;
		}
		entry.Terminator.EraseFromParent();
		return end;
	}

	/// Works like the code of compiler-rt for this.
	static void ExpandFPToInt(Instruction inst)
	{
		let builder = scope FoldingBuilder(inst);
		let context = builder.mContext;
		var source = inst.GetOperand(0);
		let type = inst.mType;
		// All values of half fit into 32 bits.
		if (source.mType.mKind == .Half)
		{
			let small = builder.CreateCast(inst.mOpcode, source, context.GetInt(32));
			inst.ReplaceAllUsesWith((inst.mOpcode == .FPToUI) ? builder.CreateZExt(small, type) : builder.CreateSExt(small, type));
			inst.EraseFromParent();
			return;
		}
		if (source.mType.mKind == .PPCFP128)
			CodeGenError.Fatal("a conversion of ppc_fp128 to a wide integer");
		let isX87 = source.mType.mKind == .X86FP80;
		let bits = type.BitWidth;
		let mantissaBits = isX87 ? 112 : source.mType.FPMantissaWidth - 1;
		let floatBits = isX87 ? 128 : (int)source.mType.PrimitiveSizeInBits;
		let exponentBits = floatBits - mantissaBits - 1;
		let bias = (1 << (exponentBits - 1)) - 1;
		Constant Number(int64 value) => ConstantInt.Get(type, APInt((.)bits, (uint64)value, true));
		let implicitBit = builder.CreateShl(Number(1), Number(mantissaBits));
		let mantissaMask = builder.CreateSub(implicitBit, Number(1));
		let minusOne = Number(-1);
		let smallest = builder.CreateShl(Number(1), Number(bits - 1));

		let entry = builder.mBlock;
		let blocks = scope BasicBlock[5];
		let end = Split(builder, "fp-to-i-entry", "fp-to-i-cleanup",
			StringView[?]("fp-to-i-if-end", "fp-to-i-if-then5", "fp-to-i-if-end9", "fp-to-i-if-then12", "fp-to-i-if-else"), blocks);
		let (notSmall, tooLarge, fits, shiftsRight, shiftsLeft) = (blocks[0], blocks[1], blocks[2], blocks[3], blocks[4]);

		builder.SetInsertPoint(entry);
		if (isX87)
			source = builder.CreateFPExt(source, context.FP128Type);
		let floatInt = context.GetInt((.)floatBits);
		let raw = builder.CreateBitCast(source, floatInt);
		let wide = builder.CreateZExt(raw, type);
		let isPositive = builder.CreateICmpSGT(raw, Constant.AllOnesValue(floatInt));
		let sign = builder.CreateSelect(isPositive, Number(1), Number(-1));
		let exponent = builder.CreateAnd(builder.CreateLShr(wide, Number(mantissaBits)), Number((1 << exponentBits) - 1));
		let mantissa = builder.CreateOr(builder.CreateAnd(wide, mantissaMask), implicitBit);
		builder.CreateCondBr(builder.CreateICmpULT(exponent, Number(bias)), end, notSmall);

		builder.SetInsertPoint(notSmall);
		let overflow = builder.CreateAdd(exponent, Number(-(bias + bits)));
		builder.CreateCondBr(builder.CreateICmpULT(overflow, Number(-bits)), tooLarge, fits);

		builder.SetInsertPoint(tooLarge);
		let largest = builder.CreateXor(minusOne, smallest);
		let limit = builder.CreateSelect(isPositive, largest, smallest);
		builder.CreateBr(end);

		builder.SetInsertPoint(fits);
		builder.CreateCondBr(builder.CreateICmpULT(exponent, Number(bias + mantissaBits)), shiftsRight, shiftsLeft);

		builder.SetInsertPoint(shiftsRight);
		let right = builder.CreateMul(builder.CreateLShr(mantissa, builder.CreateSub(Number(bias + mantissaBits), exponent)), sign);
		builder.CreateBr(end);

		builder.SetInsertPoint(shiftsLeft);
		let left = builder.CreateMul(builder.CreateShl(mantissa, builder.CreateAdd(exponent, Number(-(bias + mantissaBits)))), sign);
		builder.CreateBr(end);

		builder.SetInsertPoint(end, end.mFirst, true);
		let result = builder.CreatePHI(type, 4);
		result.AddIncoming(limit, tooLarge);
		result.AddIncoming(right, shiftsRight);
		result.AddIncoming(left, shiftsLeft);
		result.AddIncoming(Number(0), entry);
		inst.ReplaceAllUsesWith(result);
		inst.EraseFromParent();
	}

	/// Works like the code of compiler-rt for this.
	static void ExpandIntToFP(Instruction inst)
	{
		let builder = scope FoldingBuilder(inst);
		let context = builder.mContext;
		let source = inst.GetOperand(0);
		let type = source.mType;
		let floatType = inst.mType;
		if (floatType.mKind == .PPCFP128)
			CodeGenError.Fatal("a conversion of a wide integer to ppc_fp128");
		let bits = type.BitWidth;
		// x86_fp80 goes through fp128, and the types with 16 bits through float.
		var mantissaBits = floatType.FPMantissaWidth - 1;
		if (mantissaBits == 63)
			mantissaBits = 112;
		else if ((mantissaBits == 10) || (mantissaBits == 7))
			mantissaBits = 23;
		let floatBits = (mantissaBits == 112) ? 128 : (mantissaBits == 52) ? 64 : 32;
		let isQuad = floatBits == 128;
		let isSigned = inst.mOpcode == .SIToFP;
		// Counts have this many bits.
		let countBits = isQuad ? bits : 32;
		let i32 = context.GetInt(32), i64 = context.GetInt(64), i128 = context.GetInt(128);
		let countType = context.GetInt((.)countBits);
		let floatInt = context.GetInt((.)floatBits);
		Constant Get(IRType type, int64 value) => ConstantInt.Get(type, APInt((.)type.BitWidth, (uint64)value, true));
		Constant Number(int64 value) => Get(type, value);
		Constant Count(int64 value) => Get(countType, value);
		let carryBit = builder.CreateShl(Number(1), Number(mantissaBits + 3));

		let entry = builder.mBlock;
		let blocks = scope BasicBlock[8];
		let end = Split(builder, "itofp-entry", "itofp-return", StringView[?]("itofp-if-end", "itofp-if-then4", "itofp-sw-bb", "itofp-sw-default",
			"itofp-sw-epilog", "itofp-if-then20", "itofp-if-else", "itofp-if-end26"), blocks);
		let (notZero, rounds, oneMore, manyMore, epilog, carries, exact, join) =
			(blocks[0], blocks[1], blocks[2], blocks[3], blocks[4], blocks[5], blocks[6], blocks[7]);

		builder.SetInsertPoint(entry);
		builder.CreateCondBr(builder.CreateICmpEQ(source, Number(0)), end, notZero);

		builder.SetInsertPoint(notZero);
		let sign = builder.CreateAShr(source, Number(bits - 1));
		let negated = builder.CreateSub(builder.CreateXor(sign, source), sign);
		let value = isSigned ? negated : source;
		let zeros = builder.CreateIntrinsic(.Ctlz, scope IRType[](type), scope Value[](value, context.GetBool(true)));
		let shortZeros = builder.CreateTrunc(zeros, i32);
		let zeroCount = isQuad ? zeros : shortZeros;
		let digits = builder.CreateSub(Count(bits), zeroCount);
		let exponent = builder.CreateSub(Count(bits - 1), zeroCount);
		builder.CreateCondBr(builder.CreateICmpSGT(digits, Count(mantissaBits + 1)), rounds, exact);

		// Shifts so that two digits more than those of the mantissa are left. The last one is set if any digit that is lost was.
		builder.SetInsertPoint(rounds);
		let choice = builder.CreateSwitch(digits, manyMore);
		choice.AddOperand(Count(mantissaBits + 2));
		choice.AddOperand(oneMore);
		choice.AddOperand(Count(mantissaBits + 3));
		choice.AddOperand(epilog);

		builder.SetInsertPoint(oneMore);
		let doubled = builder.CreateShl(value, Number(1));
		builder.CreateBr(epilog);

		builder.SetInsertPoint(manyMore);
		let lostCount = builder.CreateSub(Count(bits - mantissaBits - 3), zeroCount);
		let wideLostCount = builder.CreateZExt(lostCount, type);
		let kept = builder.CreateLShr(value, isQuad ? lostCount : wideLostCount);
		let maskCount = builder.CreateAdd(zeroCount, Count(mantissaBits + 3));
		let wideMaskCount = builder.CreateZExt(maskCount, type);
		let mask = builder.CreateLShr(Number(-1), isQuad ? maskCount : wideMaskCount);
		let isLost = builder.CreateICmpNE(builder.CreateAnd(mask, value), Number(0));
		let sticky = builder.CreateOr(kept, builder.CreateZExt(isLost, type));
		builder.CreateBr(epilog);

		Value Shift(Value a, int count) => isSigned ? builder.CreateAShr(a, Number(count)) : builder.CreateLShr(a, Number(count));
		builder.SetInsertPoint(epilog);
		let shifted = builder.CreatePHI(type, 3);
		shifted.AddIncoming(sticky, manyMore);
		shifted.AddIncoming(value, rounds);
		shifted.AddIncoming(doubled, oneMore);
		// Rounds to even.
		let low = builder.CreateTrunc(shifted, i32);
		let isOdd = builder.CreateAnd(builder.CreateLShr(low, Get(i32, 2)), Get(i32, 1));
		let withOdd = builder.CreateOr(shifted, builder.CreateZExt(isOdd, type));
		let rounded = builder.CreateAdd(withOdd, Number(1));
		let normal = Shift(rounded, 2);
		let carry = builder.CreateAnd(rounded, carryBit, "a3");
		let noCarry = builder.CreateICmpEQ(carry, Number(0));
		let normalLow = builder.CreateTrunc(normal, floatInt);
		let normalShifted = builder.CreateLShr(normal, Number(32));
		let normalHigh = isQuad ? builder.CreateTrunc(exponent, i64) : builder.CreateTrunc(normalShifted, i32);
		builder.CreateCondBr(noCarry, join, carries);

		builder.SetInsertPoint(carries);
		let halved = Shift(rounded, 3);
		let halvedLow = builder.CreateTrunc(halved, floatInt);
		let halvedShifted = builder.CreateLShr(halved, Number(32));
		let halvedHigh = isQuad ? builder.CreateTrunc(digits, i64) : builder.CreateTrunc(halvedShifted, i32);
		builder.CreateBr(join);

		builder.SetInsertPoint(exact);
		let missing = builder.CreateAdd(zeroCount, Count(-(bits - mantissaBits - 1)));
		let wideMissing = builder.CreateZExt(missing, type);
		let whole = builder.CreateShl(value, isQuad ? missing : wideMissing);
		let wholeLow = builder.CreateTrunc(whole, floatInt);
		let wholeShifted = builder.CreateLShr(whole, Number(32));
		let wholeHigh = isQuad ? builder.CreateTrunc(exponent, i64) : builder.CreateTrunc(wholeShifted, i32);
		builder.CreateBr(join);

		builder.SetInsertPoint(join);
		PHINode Join(IRType type, Value a, Value b, Value c)
		{
			let phi = builder.CreatePHI(type, 3);
			phi.AddIncoming(a, carries);
			phi.AddIncoming(b, epilog);
			phi.AddIncoming(c, exact);
			return phi;
		}
		let resultLow = Join(floatInt, halvedLow, normalLow, wholeLow);
		// The upper half of a double, or the exponent of fp128.
		let resultHigh = (floatBits > 32) ? Join(isQuad ? i64 : i32, halvedHigh, normalHigh, wholeHigh) : null;
		let resultExponent = isQuad ? null : Join(countType, digits, exponent, exponent);
		Value result;
		if (isQuad)
		{
			let signBit = builder.CreateAnd(sign, builder.CreateShl(Number(1), Number(63)), "and29");
			let shift = mantissaBits % 32 + 32;
			let highPart = builder.CreateAdd(builder.CreateShl(resultHigh, Get(i64, shift)), Get(i64, (int64)((((uint64)1 << (62 - shift)) - 1) << shift)));
			let wideHigh = builder.CreateZExt(highPart, i128);
			let high = builder.CreateShl(builder.CreateOr(builder.CreateTrunc(signBit, i128), wideHigh), Get(i128, 64));
			let mantissaMask = builder.CreateSub(builder.CreateShl(Get(i128, 1), Get(i128, mantissaBits)), Get(i128, 1));
			result = builder.CreateOr(high, builder.CreateAnd(resultLow, mantissaMask));
		}
		else
		{
			let signBit = builder.CreateAnd(builder.CreateTrunc(sign, i32), Get(i32, (int64)int32.MinValue));
			let shift = mantissaBits % 32;
			let exponentPart = builder.CreateAdd(builder.CreateShl(resultExponent, Get(i32, shift)), Get(i32, ((1 << (30 - shift)) - 1) << shift));
			let mantissa = builder.CreateAnd((floatBits > 32) ? (Value)resultHigh : resultLow, Get(i32, (1 << shift) - 1));
			let withSign = builder.CreateOr(mantissa, signBit);
			result = builder.CreateOr(isSigned ? withSign : mantissa, exponentPart);
		}
		switch (floatType.mKind)
		{
		case .Double:
			let high = builder.CreateShl(builder.CreateZExt(result, floatInt), Get(i64, 32));
			result = builder.CreateBitCast(builder.CreateOr(high, builder.CreateAnd(resultLow, Get(i64, 0xFFFFFFFF))), floatType);
		case .X86FP80: result = builder.CreateFPTrunc(builder.CreateBitCast(result, context.FP128Type), floatType);
		case .Half, .BFloat: result = builder.CreateFPTrunc(builder.CreateBitCast(result, context.FloatType), floatType);
		default: result = builder.CreateBitCast(result, floatType);
		}
		builder.CreateBr(end);

		builder.SetInsertPoint(end, end.mFirst, true);
		let phi = builder.CreatePHI(floatType, 2);
		phi.AddIncoming(result, join);
		phi.AddIncoming(Constant.NullValue(floatType), entry);
		inst.ReplaceAllUsesWith(phi);
		inst.EraseFromParent();
	}
}
