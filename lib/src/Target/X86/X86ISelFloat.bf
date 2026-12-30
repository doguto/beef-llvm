// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/{X86FastISel,X86ISelLowering}.cpp and llvm/lib/CodeGen/SelectionDAG/{LegalizeDAG,LegalizeFloatTypes}.cpp:
// floating point arithmetic, comparisons and conversions
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86ISel
{
	int CreateSlot(int size = 16) => mFunc.mFrame.CreateObject(size, (.)size);

	/// Pushes a value on the x87 stack.
	void PushX87(Span<Register> value)
	{
		let slot = CreateSlot();
		StoreValue(value, mContext.X86FP80Type, .FromFrame(slot));
		AddAddress(Emit(X86.LD_F80m), .FromFrame(slot));
	}

	Span<Register> PopX87()
	{
		let slot = CreateSlot();
		AddAddress(Emit(X86.ST_FP80m), .FromFrame(slot));
		return LoadValue(mContext.X86FP80Type, .FromFrame(slot));
	}

	Span<Register> FloatNegate(Span<Register> a, IRType type)
	{
		let result = CopySpan(a);
		switch (type.mKind)
		{
		case .Half, .BFloat: result[0] = EmitInt(.Xor, a[0], 0x8000);
		case .Float: result[0] = FromInt(EmitInt(.Xor, ToInt(a[0]), 0x80000000), .F32);
		case .Double: result[0] = FromInt(EmitInt(.Xor, ToInt(a[0]), EmitConstant(int64.MinValue, .I64)), .F64);
		case .X86FP80: result[1] = EmitInt(.Xor, a[1], 0x8000);
		default: result[1] = EmitInt(.Xor, a[1], EmitConstant(int64.MinValue, .I64));
		}
		return result;
	}

	Span<Register> FloatAbs(Span<Register> a, IRType type)
	{
		let result = CopySpan(a);
		switch (type.mKind)
		{
		case .Half, .BFloat: result[0] = EmitInt(.And, a[0], 0x7FFF);
		case .Float: result[0] = FromInt(EmitInt(.And, ToInt(a[0]), 0x7FFFFFFF), .F32);
		case .Double: result[0] = FromInt(EmitInt(.And, ToInt(a[0]), EmitConstant(int64.MaxValue, .I64)), .F64);
		case .X86FP80: result[1] = EmitInt(.And, a[1], 0x7FFF);
		default: result[1] = EmitInt(.And, a[1], EmitConstant(int64.MaxValue, .I64));
		}
		return result;
	}

	/// The sign bit, at its place in the last part of a value.
	Register SignBit(Span<Register> a, IRType type)
	{
		let part = ToInt(a[a.Length - 1]);
		switch (type.mKind)
		{
		case .Half, .BFloat, .X86FP80: return EmitInt(.And, part, 0x8000);
		case .Float: return EmitInt(.And, part, 0x80000000);
		default: return EmitInt(.And, part, EmitConstant(int64.MinValue, .I64));
		}
	}

	Span<Register> FloatCopySign(Span<Register> a, IRType type, Span<Register> sign, IRType signType)
	{
		let converted = (type == signType) ? sign : FloatResize(sign, signType, type);
		let result = FloatAbs(a, type);
		let last = result.Length - 1;
		let kind = KindOf(result[last]);
		result[last] = FromInt(EmitInt(.Or, ToInt(result[last]), SignBit(converted, type)), kind);
		return result;
	}

	static bool IsHalf(IRType type) => (type.mKind == .Half) || (type.mKind == .BFloat);

	Span<Register> FloatBinary(Opcode opcode, Span<Register> a, Span<Register> b, IRType type)
	{
		if (IsHalf(type))
		{
			let single = mContext.FloatType;
			return FloatResize(FloatBinary(opcode, FloatResize(a, type, single), FloatResize(b, type, single), single), single, type);
		}
		if (opcode == .FRem)
			return EmitLibCall(GetMathName("fmod", type, .. scope .()), type, .(type, a), .(type, b));
		int index;
		switch (opcode)
		{
		case .FAdd: index = 0;
		case .FSub: index = 1;
		case .FMul: index = 2;
		default: index = 3;
		}
		switch (type.mKind)
		{
		case .Float:
			const uint16[4] cSingle = .(X86.ADDSSrr, X86.SUBSSrr, X86.MULSSrr, X86.DIVSSrr);
			return Single(EmitTied(cSingle[index], a[0], b[0]));
		case .Double:
			const uint16[4] cDouble = .(X86.ADDSDrr, X86.SUBSDrr, X86.MULSDrr, X86.DIVSDrr);
			return Single(EmitTied(cDouble[index], a[0], b[0]));
		case .X86FP80:
			const uint16[4] cExtended = .(X86.ADD_FPrST0, X86.SUB_FPrST0, X86.MUL_FPrST0, X86.DIV_FPrST0);
			PushX87(a);
			PushX87(b);
			Emit(cExtended[index]).Use((MCRegister)X86.ST1);
			return PopX87();
		default:
			const StringView[4] cQuad = .("__addtf3", "__subtf3", "__multf3", "__divtf3");
			return EmitLibCall(cQuad[index], type, .(type, a), .(type, b));
		}
	}

	/// The name of a function of the C math library for a type.
	void GetMathName(StringView name, IRType type, String result)
	{
		result.Append(name);
		switch (type.mKind)
		{
		case .Float: result.Append('f');
		case .X86FP80: result.Append('l');
		case .FP128: result.Append("f128");
		default:
		}
	}

	Span<Register> EmitMathCall(StringView name, IRType type, params Span<Span<Register>> operands)
	{
		let callType = IsHalf(type) ? mContext.FloatType : type;
		let args = scope ABIArgument[operands.Length];
		for (int i < operands.Length)
			args[i] = .(callType, IsHalf(type) ? FloatResize(operands[i], type, callType) : operands[i]);
		let result = EmitLibCall(GetMathName(name, callType, .. scope .()), callType, params args);
		return IsHalf(type) ? FloatResize(result, callType, type) : result;
	}

	Condition FloatCompare(CmpPredicate predicate, Span<Register> a, Span<Register> b, IRType type)
	{
		if (IsHalf(type))
		{
			let single = mContext.FloatType;
			return FloatCompare(predicate, FloatResize(a, type, single), FloatResize(b, type, single), single);
		}
		if ((predicate == .FFalse) || (predicate == .FTrue))
		{
			Emit(X86.TEST32rr).Use((MCRegister)X86.ESP).Use((MCRegister)X86.ESP);
			return .((predicate == .FTrue) ? X86.COND_NE : X86.COND_E);
		}
		if (type.mKind == .FP128)
			return QuadCompare(predicate, a, b, type);
		var left = a, right = b;
		switch (predicate)
		{
		case .OLT, .OLE, .UGT, .UGE: Swap!(left, right);
		default:
		}
		if (type.mKind == .X86FP80)
		{
			PushX87(right);
			PushX87(left);
			Emit(X86.UCOM_FIPr).Use((MCRegister)X86.ST1);
			Emit(X86.ST_FPrr).Use((MCRegister)X86.ST0);
		}
		else
			Emit((type.mKind == .Float) ? X86.UCOMISSrr : X86.UCOMISDrr).Use(left[0]).Use(right[0]);
		switch (predicate)
		{
		case .OEQ: return .(X86.COND_E, X86.COND_NP, true);
		case .UNE: return .(X86.COND_NE, X86.COND_P, false);
		case .OGT, .OLT: return .(X86.COND_A);
		case .OGE, .OLE: return .(X86.COND_AE);
		case .UGT, .ULT: return .(X86.COND_B);
		case .UGE, .ULE: return .(X86.COND_BE);
		case .ONE: return .(X86.COND_NE);
		case .UEQ: return .(X86.COND_E);
		case .ORD: return .(X86.COND_NP);
		default: return .(X86.COND_P);
		}
	}

	/// Library functions return a number that compares with 0 the way the operands compare. Unordered ones give a
	/// number for which the comparison in the name of the function is false.
	Condition QuadCompare(CmpPredicate predicate, Span<Register> a, Span<Register> b, IRType type)
	{
		Register Call(StringView name) => EmitLibCall(name, mContext.Int32Type, .(type, a), .(type, b))[0];
		Condition Test(StringView name, int condition)
		{
			EmitTest(Call(name));
			return .(condition);
		}
		switch (predicate)
		{
		case .OEQ: return Test("__eqtf2", X86.COND_E);
		case .UNE: return Test("__netf2", X86.COND_NE);
		case .OGT: return Test("__gttf2", X86.COND_G);
		case .OGE: return Test("__getf2", X86.COND_NS);
		case .OLT: return Test("__lttf2", X86.COND_S);
		case .OLE: return Test("__letf2", X86.COND_LE);
		case .UGT: return Test("__letf2", X86.COND_G);
		case .UGE: return Test("__lttf2", X86.COND_NS);
		case .ULT: return Test("__getf2", X86.COND_S);
		case .ULE: return Test("__gttf2", X86.COND_LE);
		case .UNO: return Test("__unordtf2", X86.COND_NE);
		case .ORD: return Test("__unordtf2", X86.COND_E);
		default:
			EmitTest(Call("__unordtf2"));
			let unordered = EmitSetCC(X86.COND_NE);
			EmitTest(Call("__eqtf2"));
			let equal = EmitSetCC(X86.COND_E);
			// Not both are set.
			EmitInt(.Or, unordered, equal);
			return .((predicate == .UEQ) ? X86.COND_NE : X86.COND_E);
		}
	}

	Span<Register> FloatResize(Span<Register> a, IRType from, IRType to)
	{
		if (from == to)
			return a;
		let single = mContext.FloatType;
		if (from.mKind == .BFloat)
		{
			let bits = EmitShift(.Shl, Extend(a[0], .I32, false), 16);
			return FloatResize(Single(FromInt(bits, .F32)), single, to);
		}
		if (from.mKind == .Half)
			return FloatResize(EmitLibCall("__extendhfsf2", single, .(from, a)), single, to);
		if (from.mKind == .X86FP80)
		{
			switch (to.mKind)
			{
			case .Float, .Double:
				PushX87(a);
				let slot = CreateSlot(8);
				AddAddress(Emit((to.mKind == .Float) ? X86.ST_FP32m : X86.ST_FP64m), .FromFrame(slot));
				return LoadValue(to, .FromFrame(slot));
			default:
			}
		}
		else if ((to.mKind == .X86FP80) && (from.mKind != .FP128))
		{
			let slot = CreateSlot(8);
			StoreValue(a, from, .FromFrame(slot));
			AddAddress(Emit((from.mKind == .Float) ? X86.LD_F32m : X86.LD_F64m), .FromFrame(slot));
			return PopX87();
		}
		if ((from.mKind == .Float) && (to.mKind == .Double))
			return Single(EmitUnary(X86.CVTSS2SDrr, .F64, a[0]));
		if ((from.mKind == .Double) && (to.mKind == .Float))
			return Single(EmitUnary(X86.CVTSD2SSrr, .F32, a[0]));
		StringView ModeOf(IRType type)
		{
			switch (type.mKind)
			{
			case .Half: return "hf";
			case .BFloat: return "bf";
			case .Float: return "sf";
			case .Double: return "df";
			case .X86FP80: return "xf";
			default: return "tf";
			}
		}
		let isWider = mLayout.SizeInBits(to) > mLayout.SizeInBits(from);
		return EmitLibCall(scope $"__{isWider ? "extend" : "trunc"}{ModeOf(from)}{ModeOf(to)}2", to, .(from, a));
	}

	Span<Register> IntToFloat(Span<Register> a, int bits, IRType type, bool isSigned)
	{
		if (IsHalf(type))
			return FloatResize(IntToFloat(a, bits, mContext.FloatType, isSigned), mContext.FloatType, type);
		StringView suffix;
		switch (type.mKind)
		{
		case .Float: suffix = "sf";
		case .Double: suffix = "df";
		case .X86FP80: suffix = "xf";
		default: suffix = "tf";
		}
		let prefix = isSigned ? "__float" : "__floatun";
		if (bits > 64)
		{
			if (bits > 128)
			{
				Unsupported(scope $"conversion of i{bits} to {type} is");
				return UndefParts(type);
			}
			let wide = mContext.GetInt(128);
			return EmitLibCall(scope $"{prefix}ti{suffix}", type, .(wide, Resize(a, bits, 128, isSigned)));
		}
		if (type.mKind == .FP128)
		{
			let width = (bits <= 32) ? 32 : 64;
			return EmitLibCall(scope $"{prefix}{(width == 32) ? "si" : "di"}{suffix}", type, .(mContext.GetInt(width), Resize(a, bits, width, isSigned)));
		}
		let isSmall = isSigned ? (bits <= 32) : (bits < 32);
		let value = Extend(Clean(a[0], bits, isSigned), isSmall ? PartKind.I32 : PartKind.I64, isSigned);
		if (type.mKind == .X86FP80)
		{
			let slot = CreateSlot(8);
			StorePart(value, .FromFrame(slot));
			AddAddress(Emit(isSmall ? X86.ILD_F32m : X86.ILD_F64m), .FromFrame(slot));
			if (!isSigned && (bits == 64))
			{
				// The number was read with a sign; add 2^64 if it was negative.
				let zero = EmitConstant(0, .I32), correction = EmitConstant(0x5F800000, .I32);
				EmitTest(value);
				let correctionSlot = CreateSlot(4);
				StorePart(EmitConditionalMove(X86.COND_S, correction, zero), .FromFrame(correctionSlot));
				AddAddress(Emit(X86.LD_F32m), .FromFrame(correctionSlot));
				Emit(X86.ADD_FPrST0).Use((MCRegister)X86.ST1);
			}
			return PopX87();
		}
		let isSingle = type.mKind == .Float;
		let kind = isSingle ? PartKind.F32 : PartKind.F64;
		let opcode = isSmall ? (isSingle ? X86.CVTSI2SSrr : X86.CVTSI2SDrr) : (isSingle ? X86.CVTSI642SSrr : X86.CVTSI642SDrr);
		if (isSigned || (bits < 64))
			return Single(EmitUnary(opcode, kind, value));
		// Halve large numbers, but keep the lowest bit for rounding, and double the result.
		let half = EmitInt(.Or, EmitShift(.Shr, value, 1), EmitInt(.And, value, 1));
		EmitTest(value);
		let converted = EmitUnary(opcode, kind, EmitConditionalMove(X86.COND_S, half, value));
		let doubled = EmitTied(isSingle ? X86.ADDSSrr : X86.ADDSDrr, converted, converted);
		EmitTest(value);
		return Single(EmitConditionalMove(X86.COND_S, doubled, converted));
	}

	Span<Register> FloatToInt(Span<Register> a, IRType type, int bits, bool isSigned)
	{
		if (IsHalf(type))
			return FloatToInt(FloatResize(a, type, mContext.FloatType), mContext.FloatType, bits, isSigned);
		StringView mode;
		switch (type.mKind)
		{
		case .Float: mode = "sf";
		case .Double: mode = "df";
		case .X86FP80: mode = "xf";
		default: mode = "tf";
		}
		let prefix = isSigned ? "__fix" : "__fixuns";
		if ((bits > 64) || (type.mKind == .FP128) || ((type.mKind == .X86FP80) && !isSigned && (bits == 64)))
		{
			if (bits > 128)
			{
				Unsupported(scope $"conversion of {type} to i{bits} is");
				return UndefParts(mContext.GetInt(bits));
			}
			let width = (bits <= 32) ? 32 : ((bits <= 64) ? 64 : 128);
			let suffix = (width == 32) ? "si" : ((width == 64) ? "di" : "ti");
			return Resize(EmitLibCall(scope $"{prefix}{mode}{suffix}", mContext.GetInt(width), .(type, a)), width, bits, false);
		}
		let kind = PartKind.ForBits(bits);
		if (type.mKind == .X86FP80)
		{
			// Truncation needs another rounding mode in the control word.
			PushX87(a);
			let oldControl = CreateSlot(2), newControl = CreateSlot(2), slot = CreateSlot(8);
			AddAddress(Emit(X86.FNSTCW16m), .FromFrame(oldControl));
			StorePart(EmitInt(.Or, LoadPart(.FromFrame(oldControl), .I16), 0xC00), .FromFrame(newControl));
			AddAddress(Emit(X86.FLDCW16m), .FromFrame(newControl));
			AddAddress(Emit(X86.IST_FP64m), .FromFrame(slot));
			AddAddress(Emit(X86.FLDCW16m), .FromFrame(oldControl));
			return Single(Truncate(LoadPart(.FromFrame(slot), .I64), kind));
		}
		let isSingle = type.mKind == .Float;
		let isSmall = isSigned ? (bits <= 32) : (bits < 32);
		if (isSmall)
			return Single(Truncate(EmitUnary(isSingle ? X86.CVTTSS2SIrr : X86.CVTTSD2SIrr, .I32, a[0]), kind));
		let opcode = isSingle ? X86.CVTTSS2SI64rr : X86.CVTTSD2SI64rr;
		let small = EmitUnary(opcode, .I64, a[0]);
		if (isSigned || (bits < 64))
			return Single(Truncate(small, kind));
		// The conversion gives the smallest integer for numbers that are too large; use those minus 2^63 then.
		let limit = isSingle ? EmitConstant(0x5F000000, .F32) : EmitConstant(0x43E0000000000000, .F64);
		let large = EmitUnary(opcode, .I64, EmitTied(isSingle ? X86.SUBSSrr : X86.SUBSDrr, a[0], limit));
		return Single(EmitInt(.Or, small, EmitInt(.And, large, EmitShift(.Sar, small, 63))));
	}

	Span<Register> EmitFloatConstant(APFloat value, IRType type)
	{
		let parts = scope List<Register>();
		AppendConstant(mContext.GetFP(type, value), parts);
		return ToSpan(parts);
	}

	/// fmin and fmax: a number wins over NaN.
	Span<Register> FloatMinMax(Span<Register> a, Span<Register> b, IRType type, bool isMax) => EmitMathCall(isMax ? "fmax" : "fmin", type, a, b);

	/// minimum and maximum: NaN wins, and -0 is less than 0.
	Span<Register> FloatMinimumMaximum(Span<Register> a, Span<Register> b, IRType type, bool isMax)
	{
		// For equal operands, which may be zeros with different signs, the signs decide.
		let result = Allocate(a.Length);
		let combined = Allocate(a.Length);
		for (int i < a.Length)
			combined[i] = FromInt(EmitInt(isMax ? IntOp.And : IntOp.Or, ToInt(a[i]), ToInt(b[i])), KindOf(a[i]));
		let sum = FloatBinary(.FAdd, a, b, type);
		let better = FloatCompare(isMax ? .OGT : .OLT, a, b, type);
		for (int i < a.Length)
			result[i] = EmitSelect(better, a[i], b[i]);
		let equal = FloatCompare(.OEQ, a, b, type);
		for (int i < a.Length)
			result[i] = EmitSelect(equal, combined[i], result[i]);
		let unordered = FloatCompare(.UNO, a, b, type);
		for (int i < a.Length)
			result[i] = EmitSelect(unordered, sum[i], result[i]);
		return result;
	}

	/// Conversion where numbers outside of the range give the nearest integer, and NaN gives 0.
	Span<Register> FloatToIntSaturating(Span<Register> a, IRType type, int bits, bool isSigned)
	{
		if (IsHalf(type))
			return FloatToIntSaturating(FloatResize(a, type, mContext.FloatType), mContext.FloatType, bits, isSigned);
		let kind = type.FloatKind;
		// The first number beyond the range, and the lowest one in it.
		let end = APFloat.FromInt(kind, .OneBit(bits + 2, isSigned ? bits - 1 : bits), true);
		let low = isSigned ? -end : APFloat.Zero(kind);
		let endParts = EmitFloatConstant(end, type), lowParts = EmitFloatConstant(low, type);
		APInt largest = isSigned ? .SignedMax(bits) : .AllOnes(bits), smallest = isSigned ? .SignedMin(bits) : .Zero(bits);
		let max = EmitIntConstant(largest), min = EmitIntConstant(smallest), zero = EmitIntConstant(.Zero(bits));
		let result = CopySpan(FloatToInt(a, type, bits, isSigned));
		let isLow = FloatCompare(.OLT, a, lowParts, type);
		for (int i < result.Length)
			result[i] = EmitSelect(isLow, min[i], result[i]);
		let isHigh = FloatCompare(.OGE, a, endParts, type);
		for (int i < result.Length)
			result[i] = EmitSelect(isHigh, max[i], result[i]);
		let isNaN = FloatCompare(.UNO, a, a, type);
		for (int i < result.Length)
			result[i] = EmitSelect(isNaN, zero[i], result[i]);
		return result;
	}

	Span<Register> EmitIntConstant(APInt value)
	{
		let parts = scope List<Register>();
		AppendConstant(mContext.GetInt(mContext.GetInt(value.Width), value), parts);
		return ToSpan(parts);
	}
}
