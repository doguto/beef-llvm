// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/{SelectionDAGBuilder,TargetLowering,LegalizeDAG}.cpp: calls of intrinsics
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86ISel
{
	/// Functions of the math library with the same name as the intrinsic, apart from a suffix for the type.
	static readonly Dictionary<StringView, StringView> sMathFunctions = new .() {
		("llvm.floor", "floor"), ("llvm.ceil", "ceil"), ("llvm.trunc", "trunc"), ("llvm.rint", "rint"), ("llvm.nearbyint", "nearbyint"),
		("llvm.round", "round"), ("llvm.roundeven", "roundeven"), ("llvm.sin", "sin"), ("llvm.cos", "cos"), ("llvm.tan", "tan"),
		("llvm.asin", "asin"), ("llvm.acos", "acos"), ("llvm.atan", "atan"), ("llvm.atan2", "atan2"), ("llvm.sinh", "sinh"),
		("llvm.cosh", "cosh"), ("llvm.tanh", "tanh"), ("llvm.exp", "exp"), ("llvm.exp2", "exp2"), ("llvm.exp10", "exp10"),
		("llvm.log", "log"), ("llvm.log2", "log2"), ("llvm.log10", "log10"), ("llvm.pow", "pow"), ("llvm.fma", "fma"),
		("llvm.minnum", "fmin"), ("llvm.maxnum", "fmax")
	} ~ delete _;

	Span<Register> SelectIntrinsic(CallBase call)
	{
		let name = call.CalledFunction.mIntrinsic?.mName ?? call.IntrinsicName;
		let type = call.mType;
		Value Operand(int index) => call.GetOperand(index);

		switch (name)
		{
		// Without effect on the code
		case "llvm.lifetime.start", "llvm.lifetime.end", "llvm.assume", "llvm.experimental.noalias.scope.decl", "llvm.donothing", "llvm.sideeffect",
			"llvm.dbg.declare", "llvm.dbg.value", "llvm.dbg.label", "llvm.dbg.assign", "llvm.va_end", "llvm.invariant.end", "llvm.var.annotation",
			"llvm.codeview.annotation", "llvm.pseudoprobe", "llvm.fake.use":
			return .();
		case "llvm.invariant.start": return Single(EmitUndef(.I64));
		case "llvm.expect", "llvm.expect.with.probability", "llvm.launder.invariant.group", "llvm.strip.invariant.group", "llvm.ssa.copy",
			"llvm.annotation", "llvm.ptr.annotation", "llvm.arithmetic.fence": return GetParts(Operand(0));
		case "llvm.is.constant": return Single(EmitConstant(0, .I8));
		case "llvm.objectsize":
			let isMin = ((ConstantInt)Operand(1)).ZExtValue != 0;
			return Single(EmitConstant(isMin ? 0 : -1, GetKinds(type)[0]));
		case "llvm.allow.runtime.check", "llvm.allow.ubsan.check": return Single(EmitConstant(1, .I8));

		// Memory and the stack
		case "llvm.memcpy", "llvm.memcpy.inline", "llvm.memmove", "llvm.memset", "llvm.memset.inline":
			SelectMemoryIntrinsic(call, name);
			return .();
		case "llvm.stacksave":
			let pointer = NewRegister(PartKind.I64);
			AddAddress(Emit(X86.LEA64r).Def(pointer), .FromFrame(X86SimpleTarget.cOutgoingAreaEnd));
			mFunc.mFrame.mHasVariableSizedObjects = true;
			return Single(pointer);
		case "llvm.stackrestore":
			mFunc.mFrame.mHasVariableSizedObjects = true;
			SetStackPointer(GetPart(Operand(0)));
			return .();
		case "llvm.va_start":
			SelectVAStart(call);
			return .();
		case "llvm.va_copy":
			CopySmallMemory(GetSimpleAddress(Operand(0)), GetSimpleAddress(Operand(1)), 24);
			return .();
		case "llvm.returnaddress", "llvm.frameaddress":
			let level = ((ConstantInt)Operand(0)).ZExtValue;
			let isReturn = name == "llvm.returnaddress";
			if (isReturn && (level == 0))
				return Single(LoadPart(.FromFrame(X86SimpleTarget.cIncomingArea, -8), .I64));
			mFunc.mFrame.mIsFrameAddressTaken = true;
			var frame = CopyFromPhysical(X86.RBP, .I64);
			for (uint64 i = 0; i < level; i++)
				frame = LoadPart(.FromRegister(frame), .I64);
			return Single(isReturn ? LoadPart(.FromRegister(frame, 8), .I64) : frame);
		case "llvm.addressofreturnaddress": return Single(EmitAddress(.FromFrame(X86SimpleTarget.cIncomingArea, -8)));
		case "llvm.threadlocal.address": return GetParts(Operand(0));
		case "llvm.thread.pointer":
			X86Address pointer = .();
			pointer.mSegment = X86.FS;
			return Single(LoadPart(pointer, .I64));
		case "llvm.ptrmask": return Single(EmitInt(.And, GetPart(Operand(0)), Resize(GetParts(Operand(1)), Operand(1).mType.BitWidth, 64, false)[0]));
		case "llvm.prefetch":
			const uint16[4] cPrefetch = .(X86.PREFETCHNTA, X86.PREFETCHT2, X86.PREFETCHT1, X86.PREFETCHT0);
			let address = GetAddress(Operand(0));
			AddAddress(Emit(cPrefetch[(int)((ConstantInt)Operand(2)).ZExtValue]), address);
			return .();

		// Control
		case "llvm.eh.typeid.for": return Single(EmitConstant(mFunc.GetTypeID(Operand(0) as GlobalValue), .I32));
		case "llvm.trap", "llvm.ubsantrap":
			Emit(X86.TRAP);
			return .();
		case "llvm.debugtrap":
			Emit(X86.INT3);
			return .();
		case "llvm.readcyclecounter":
			Emit(X86.RDTSC);
			let low = CopyFromPhysical(X86.RAX, .I64), high = CopyFromPhysical(X86.RDX, .I64);
			return Single(EmitInt(.Or, low, EmitShift(.Shl, high, 32)));
		case "llvm.x86.sse2.pause":
			Emit(X86.PAUSE);
			return .();

		case "llvm.vector.reduce.add", "llvm.vector.reduce.mul", "llvm.vector.reduce.and", "llvm.vector.reduce.or", "llvm.vector.reduce.xor",
			"llvm.vector.reduce.smax", "llvm.vector.reduce.smin", "llvm.vector.reduce.umax", "llvm.vector.reduce.umin",
			"llvm.vector.reduce.fadd", "llvm.vector.reduce.fmul", "llvm.vector.reduce.fmax", "llvm.vector.reduce.fmin",
			"llvm.vector.reduce.fmaximum", "llvm.vector.reduce.fminimum":
			return SelectReduction(call, name.Substring("llvm.vector.reduce.".Length));
		}
		return SelectElementwise(call, name);
	}

	void SelectMemoryIntrinsic(CallBase call, StringView name)
	{
		let isSet = name.StartsWith("llvm.memset");
		let size = call.GetOperand(2);
		if ((call.GetOperand(0).mType.AddressSpace != 0) || (!isSet && (call.GetOperand(1).mType.AddressSpace != 0)))
		{
			Unsupported("memory intrinsics in other address spaces are");
			return;
		}
		if (let number = size as ConstantInt)
		{
			let bytes = (int64)number.mValue.LimitedValue(int64.MaxValue);
			if (bytes == 0)
				return;
			if (bytes <= 64)
			{
				if (!isSet)
				{
					CopySmallMemory(GetSimpleAddress(call.GetOperand(0)), GetSimpleAddress(call.GetOperand(1)), bytes);
					return;
				}
				Register pattern;
				if (let value = call.GetOperand(1) as ConstantInt)
					pattern = EmitConstant((int64)(value.ZExtValue * 0x0101010101010101), .I64);
				else
					pattern = EmitMultiply(Extend(GetPart(call.GetOperand(1)), .I64, false), EmitConstant(0x0101010101010101, .I64));
				let address = GetSimpleAddress(call.GetOperand(0));
				for (int64 position = 0; position < bytes;)
				{
					var step = 8;
					while (step > bytes - position)
						step /= 2;
					StorePart(Truncate(pattern, .ForBits(step * 8)), address.Offset(position));
					position += step;
				}
				return;
			}
		}
		let count = Resize(GetParts(size), size.mType.BitWidth, 64, false);
		let dest = GetPart(call.GetOperand(0));
		if (name == "llvm.memcpy.inline")
		{
			EmitRepeatedMove(dest, GetPart(call.GetOperand(1)), count[0]);
			return;
		}
		if (name == "llvm.memset.inline")
		{
			let value = GetPart(call.GetOperand(1));
			CopyTo((MCRegister)X86.RCX, count[0]);
			CopyTo((MCRegister)X86.RDI, dest);
			CopyTo((MCRegister)X86.AL, value);
			Emit(X86.REP_STOSB_64);
			return;
		}
		let pointer = mContext.GetPointer(), int64 = mContext.GetInt(64);
		if (isSet)
		{
			EmitLibCall("memset", pointer, .(pointer, Single(dest)), .(mContext.Int32Type, Single(Extend(GetPart(call.GetOperand(1)), .I32, false))),
				.(int64, count));
		}
		else
			EmitLibCall((name == "llvm.memcpy") ? "memcpy" : "memmove", pointer, .(pointer, Single(dest)), .(pointer, GetParts(call.GetOperand(1))), .(int64, count));
	}

	Span<Register> SelectReduction(CallBase call, StringView operation)
	{
		let isOrdered = (operation == "fadd") || (operation == "fmul");
		let vector = call.GetOperand(isOrdered ? 1 : 0);
		let type = vector.mType.ElementType;
		let parts = GetParts(vector);
		let stride = NumParts(type);
		Span<Register> result = isOrdered ? GetParts(call.GetOperand(0)) : parts.Slice(0, stride);
		for (int i = isOrdered ? 0 : 1; i < parts.Length / stride; i++)
		{
			let element = parts.Slice(i * stride, stride);
			switch (operation)
			{
			case "add": result = IntBinary(.Add, result, element, type.BitWidth);
			case "mul": result = IntBinary(.Mul, result, element, type.BitWidth);
			case "and": result = IntBinary(.And, result, element, type.BitWidth);
			case "or": result = IntBinary(.Or, result, element, type.BitWidth);
			case "xor": result = IntBinary(.Xor, result, element, type.BitWidth);
			case "smax": result = IntMinMax(.ISGT, result, element, type.BitWidth);
			case "smin": result = IntMinMax(.ISLT, result, element, type.BitWidth);
			case "umax": result = IntMinMax(.IUGT, result, element, type.BitWidth);
			case "umin": result = IntMinMax(.IULT, result, element, type.BitWidth);
			case "fadd": result = FloatBinary(.FAdd, result, element, type);
			case "fmul": result = FloatBinary(.FMul, result, element, type);
			case "fmax": result = FloatMinMax(result, element, type, true);
			case "fmin": result = FloatMinMax(result, element, type, false);
			case "fmaximum": result = FloatMinimumMaximum(result, element, type, true);
			default: result = FloatMinimumMaximum(result, element, type, false);
			}
		}
		return result;
	}

	/// Intrinsics that work on each element of vectors by itself.
	Span<Register> SelectElementwise(CallBase call, StringView name)
	{
		// Overflow intrinsics return the elements of the first result, then those of the second one.
		let type = call.mType.IsStruct ? call.mType.mContained[0] : call.mType;
		let source = (call.mNumArgs > 0) ? call.GetOperand(0).mType : type;
		if (type.IsVoid || (call.mNumArgs == 0) || !(type.IsVector || type.IsSingleValue))
			return UnsupportedIntrinsic(call);
		let operands = scope List<Span<Register>>();
		for (int i < call.mNumArgs)
		{
			if (call.GetOperand(i).mType.mKind == .Metadata)
				return UnsupportedIntrinsic(call);
			operands.Add(GetParts(call.GetOperand(i)));
		}
		let count = type.IsVector ? (int)type.NumElements : 1;
		if (source.IsVector && (!type.IsVector || (source.NumElements != type.NumElements)))
			return UnsupportedIntrinsic(call);
		let elements = scope List<Span<Register>>();
		let arguments = scope List<Span<Register>>();
		for (int i < count)
		{
			arguments.Clear();
			for (int j < operands.Count)
			{
				let isVector = call.GetOperand(j).mType.IsVector;
				let stride = operands[j].Length / (isVector ? count : 1);
				arguments.Add(isVector ? operands[j].Slice(i * stride, stride) : operands[j]);
			}
			let element = SelectScalarIntrinsic(call, name, type.ScalarType, source.ScalarType, arguments);
			if (element.IsEmpty)
				return UnsupportedIntrinsic(call);
			elements.Add(element);
		}
		if (count == 1)
			return elements[0];
		let first = NumParts(type.ElementType);
		let result = scope List<Register>();
		for (let element in elements)
			result.AddRange(element.Slice(0, first));
		if (elements[0].Length > first)
		{
			for (let element in elements)
				result.AddRange(element.Slice(first));
		}
		return ToSpan(result);
	}

	Span<Register> UnsupportedIntrinsic(CallBase call)
	{
		Unsupported(scope $"the intrinsic {call.IntrinsicName} is");
		return UndefParts(call.mType);
	}

	Span<Register> SelectScalarIntrinsic(CallBase call, StringView name, IRType type, IRType source, List<Span<Register>> args)
	{
		let a = args[0];
		let bits = type.IsInteger ? type.BitWidth : 0;
		if (sMathFunctions.TryGetValue(name, let mathName))
		{
			if ((source != type) || !type.IsFloatingPoint)
				return .();
			switch (args.Count)
			{
			case 1: return EmitMathCall(mathName, type, a);
			case 2: return EmitMathCall(mathName, type, a, args[1]);
			default: return EmitMathCall(mathName, type, a, args[1], args[2]);
			}
		}
		switch (name)
		{
		case "llvm.umax": return IntMinMax(.IUGT, a, args[1], bits);
		case "llvm.umin": return IntMinMax(.IULT, a, args[1], bits);
		case "llvm.smax": return IntMinMax(.ISGT, a, args[1], bits);
		case "llvm.smin": return IntMinMax(.ISLT, a, args[1], bits);
		case "llvm.abs":
			let negated = IntBinary(.Sub, EmitIntConstant(.Zero(bits)), a, bits);
			return SelectParts(SelectCompare(.ISLT, a, EmitIntConstant(.Zero(bits)), bits), negated, a);
		case "llvm.ucmp", "llvm.scmp":
			let isSigned = name == "llvm.scmp";
			let greater = EmitCondition(SelectCompare(isSigned ? .ISGT : .IUGT, a, args[1], source));
			let less = EmitCondition(SelectCompare(isSigned ? .ISLT : .IULT, a, args[1], source));
			return Resize(Single(EmitInt(.Sub, greater, less)), 8, bits, true);
		case "llvm.ctpop": return CountBits(a, bits);
		case "llvm.ctlz": return CountLeadingZeros(a, bits);
		case "llvm.cttz": return CountTrailingZeros(a, bits);
		case "llvm.bswap": return SwapBytes(a, bits);
		case "llvm.bitreverse": return ReverseBits(a, bits);
		case "llvm.fshl", "llvm.fshr": return FunnelShift(a, args[1], args[2], bits, name == "llvm.fshl");
		case "llvm.uadd.with.overflow", "llvm.sadd.with.overflow", "llvm.usub.with.overflow", "llvm.ssub.with.overflow", "llvm.umul.with.overflow",
			"llvm.smul.with.overflow":
			let isSigned = name[5] == 's';
			let overflow = WithOverflow(name.Substring(6, 3), a, args[1], bits, isSigned, let result);
			let parts = scope List<Register>();
			parts.AddRange(result);
			parts.Add(overflow);
			return ToSpan(parts);
		case "llvm.uadd.sat", "llvm.sadd.sat", "llvm.usub.sat", "llvm.ssub.sat":
			let isSigned = name[5] == 's';
			let operation = name.Substring(6, 3);
			let overflow = WithOverflow(operation, a, args[1], bits, isSigned, let result);
			Span<Register> limit;
			if (!isSigned)
				limit = EmitIntConstant((operation == "add") ? .AllOnes(bits) : .Zero(bits));
			else
				limit = SignedLimit(a, bits);
			Emit(X86.TEST8ri).Use(overflow).Imm(1);
			return SelectParts(.(X86.COND_NE), limit, result);
		case "llvm.ushl.sat", "llvm.sshl.sat":
			let isSigned = name[5] == 's';
			let shifted = IntBinary(.Shl, a, args[1], bits);
			let back = IntBinary(isSigned ? .AShr : .LShr, shifted, args[1], bits);
			let limit = isSigned ? SignedLimit(a, bits) : EmitIntConstant(.AllOnes(bits));
			return SelectParts(SelectCompare(.INE, back, a, bits), limit, shifted);
		case "llvm.fabs": return FloatAbs(a, type);
		case "llvm.copysign": return FloatCopySign(a, type, args[1], source);
		case "llvm.canonicalize":
			return FloatBinary(.FMul, a, EmitFloatConstant(APFloat.FromInt(type.FloatKind, .One(2), false), type), type);
		case "llvm.fmuladd": return FloatBinary(.FAdd, FloatBinary(.FMul, a, args[1], type), args[2], type);
		case "llvm.minimum": return FloatMinimumMaximum(a, args[1], type, false);
		case "llvm.maximum": return FloatMinimumMaximum(a, args[1], type, true);
		case "llvm.minimumnum": return FloatMinMax(a, args[1], type, false);
		case "llvm.maximumnum": return FloatMinMax(a, args[1], type, true);
		case "llvm.sqrt":
			switch (type.mKind)
			{
			case .Float: return Single(EmitUnary(X86.SQRTSSr, .F32, a[0]));
			case .Double: return Single(EmitUnary(X86.SQRTSDr, .F64, a[0]));
			case .X86FP80:
				PushX87(a);
				Emit(X86.SQRT_F);
				return PopX87();
			default: return EmitMathCall("sqrt", type, a);
			}
		case "llvm.powi":
			let exponentType = call.GetOperand(1).mType;
			if (exponentType.IsVector)
				return .();
			let exponent = Resize(args[1], exponentType.BitWidth, 32, true);
			let callType = IsHalf(type) ? mContext.FloatType : type;
			let mode = (callType.mKind == .Float) ? "sf" : ((callType.mKind == .Double) ? "df" : ((callType.mKind == .X86FP80) ? "xf" : "tf"));
			return FloatResize(EmitLibCall(scope $"__powi{mode}2", callType, .(callType, FloatResize(a, type, callType)), .(mContext.Int32Type, exponent)), callType, type);
		case "llvm.ldexp":
			let exponentType = call.GetOperand(1).mType.ScalarType;
			let callType = IsHalf(type) ? mContext.FloatType : type;
			return FloatResize(EmitLibCall(GetMathName("ldexp", callType, .. scope .()), callType, .(callType, FloatResize(a, type, callType)),
				.(mContext.Int32Type, Resize(args[1], exponentType.BitWidth, 32, true))), callType, type);
		case "llvm.lrint", "llvm.llrint", "llvm.lround", "llvm.llround":
			let callType = IsHalf(source) ? mContext.FloatType : source;
			let mathCall = GetMathName(name.Substring(5), callType, .. scope .());
			return Resize(EmitLibCall(mathCall, mContext.GetInt(64), .(callType, FloatResize(a, source, callType))), 64, bits, true);
		case "llvm.fptosi.sat", "llvm.fptoui.sat":
			return FloatToIntSaturating(a, source, bits, name == "llvm.fptosi.sat");
		case "llvm.is.fpclass": return Single(TestFloatClass(a, source, (uint32)((ConstantInt)call.GetOperand(1)).ZExtValue));
		default: return .();
		}
	}

	Span<Register> SelectParts(Condition condition, Span<Register> whenTrue, Span<Register> whenFalse)
	{
		let result = Allocate(whenTrue.Length);
		for (int i < result.Length)
			result[i] = EmitSelect(condition, whenTrue[i], whenFalse[i]);
		return result;
	}

	Span<Register> IntMinMax(CmpPredicate predicate, Span<Register> a, Span<Register> b, int bits) => SelectParts(SelectCompare(predicate, a, b, bits), a, b);

	/// The smallest integer if the sign of a value is set, else the largest one.
	Span<Register> SignedLimit(Span<Register> a, int bits)
	{
		let max = EmitIntConstant(.SignedMax(bits)), min = EmitIntConstant(.SignedMin(bits)), zero = EmitIntConstant(.Zero(bits));
		return SelectParts(SelectCompare(.ISLT, a, zero, bits), min, max);
	}

	/// The last bit of the result says whether the operation overflowed.
	Register WithOverflow(StringView operation, Span<Register> a, Span<Register> b, int bits, bool isSigned, out Span<Register> result)
	{
		if (operation == "mul")
		{
			if (bits == 64)
			{
				EmitWideMultiply(a[0], b[0], let low, let high, isSigned);
				result = Single(low);
				// The upper half must be the extension of the lower one.
				EmitCompare(high, isSigned ? EmitShift(.Sar, low, 63) : EmitConstant(0, .I64));
				return EmitSetCC(X86.COND_NE);
			}
			let wide = (bits <= 32) ? 64 : bits * 2;
			let product = IntBinary(.Mul, Resize(a, bits, wide, isSigned), Resize(b, bits, wide, isSigned), wide);
			result = Resize(product, wide, bits, false);
			return EmitCondition(SelectCompare(.INE, product, Resize(result, bits, wide, isSigned), wide));
		}
		let isAdd = operation == "add";
		let words = a.Length;
		let topBits = bits - (words - 1) * 64;
		let isNative = topBits == KindOf(a[words - 1]).Bits;
		let left = CopySpan(a), right = CopySpan(b);
		if (!isNative)
		{
			left[words - 1] = Clean(a[words - 1], topBits, isSigned);
			right[words - 1] = Clean(b[words - 1], topBits, isSigned);
		}
		result = (words == 1) ? Single(EmitInt(isAdd ? IntOp.Add : IntOp.Sub, left[0], right[0])) : WideBinary(isAdd ? .Add : .Sub, left, right, bits);
		if (isNative)
			return EmitSetCC(isSigned ? X86.COND_O : X86.COND_B);
		// The register has room for the exact result.
		EmitCompare(result[words - 1], Clean(result[words - 1], topBits, isSigned));
		return EmitSetCC(X86.COND_NE);
	}

	// Bits

	Span<Register> CountBits(Span<Register> a, int bits)
	{
		Register total = .(0);
		for (int i < a.Length)
		{
			var x = Extend(Clean(a[i], bits - i * 64, false), .I64, false);
			let mask1 = EmitConstant(0x5555555555555555, .I64), mask2 = EmitConstant(0x3333333333333333, .I64);
			let mask4 = EmitConstant(0x0F0F0F0F0F0F0F0F, .I64), ones = EmitConstant(0x0101010101010101, .I64);
			x = EmitInt(.Sub, x, EmitInt(.And, EmitShift(.Shr, x, 1), mask1));
			x = EmitInt(.Add, EmitInt(.And, x, mask2), EmitInt(.And, EmitShift(.Shr, x, 2), mask2));
			x = EmitInt(.And, EmitInt(.Add, x, EmitShift(.Shr, x, 4)), mask4);
			x = EmitShift(.Shr, EmitMultiply(x, ones), 56);
			total = total.IsValid ? EmitInt(.Add, total, x) : x;
		}
		return Resize(Single(total), 64, bits, false);
	}

	Register EmitBitScan(int opcode, Register source, Register whenZero)
	{
		let register = Copy(whenZero);
		let inst = Emit(opcode).Def(register);
		// The first source, if there is one, is what the register holds before.
		if (inst.mDesc.NumOperands == 3)
			inst.Use(register);
		inst.Use(source);
		return EmitConditionalMove(X86.COND_E, whenZero, register);
	}

	Span<Register> CountLeadingZeros(Span<Register> a, int bits)
	{
		// The position of the highest bit that is set, or -1.
		Register position = EmitConstant(-1, .I64);
		for (int i < a.Length)
		{
			let word = Extend(Clean(a[i], bits - i * 64, false), .I64, false);
			let found = EmitAddress(.FromRegister(EmitBitScan(X86.BSR64rr, word, EmitConstant(0, .I64)), i * 64));
			EmitTest(word);
			position = EmitConditionalMove(X86.COND_NE, found, position);
		}
		return Resize(Single(EmitInt(.Sub, EmitConstant(bits - 1, .I64), position)), 64, bits, false);
	}

	Span<Register> CountTrailingZeros(Span<Register> a, int bits)
	{
		Register position = EmitConstant(bits, .I64);
		for (int i = a.Length - 1; i >= 0; i--)
		{
			let word = Extend(Clean(a[i], bits - i * 64, false), .I64, false);
			let found = EmitAddress(.FromRegister(EmitBitScan(X86.BSF64rr, word, EmitConstant(0, .I64)), i * 64));
			EmitTest(word);
			position = EmitConditionalMove(X86.COND_NE, found, position);
		}
		return Resize(Single(position), 64, bits, false);
	}

	/// Reverses 64-bit words with a function that works on one word, and drops the bits that do not belong to the type.
	Span<Register> ReverseWords(Span<Register> a, int bits, delegate Register(Register) reverse)
	{
		let words = a.Length;
		let reversed = Allocate(words);
		for (int i < words)
			reversed[words - 1 - i] = reverse(AnyExtend(a[i], .I64));
		let excess = words * 64 - bits;
		for (int i < words)
		{
			var word = EmitShift(.Shr, reversed[i], excess);
			if ((excess != 0) && (i + 1 < words))
				word = EmitInt(.Or, word, EmitShift(.Shl, reversed[i + 1], 64 - excess));
			reversed[i] = Truncate(word, KindOf(a[0]));
		}
		return reversed;
	}

	Span<Register> SwapBytes(Span<Register> a, int bits) => ReverseWords(a, bits, scope (word) => EmitTied(X86.BSWAP64r, word));

	Span<Register> ReverseBits(Span<Register> a, int bits)
	{
		return ReverseWords(a, bits, scope (word) =>
			{
				var x = EmitTied(X86.BSWAP64r, word);
				uint64[3] masks = .(0x0F0F0F0F0F0F0F0F, 0x3333333333333333, 0x5555555555555555);
				for (int i < 3)
				{
					let shift = 4 >> i;
					let mask = EmitConstant((.)masks[i], .I64);
					x = EmitInt(.Or, EmitShift(.Shl, EmitInt(.And, x, mask), shift), EmitInt(.And, EmitShift(.Shr, x, shift), mask));
				}
				return x;
			});
	}

	Span<Register> FunnelShift(Span<Register> a, Span<Register> b, Span<Register> amount, int bits, bool isLeft)
	{
		if ((bits == 32) || (bits == 64))
		{
			let isWide = bits == 64;
			let register = Copy(isLeft ? a[0] : b[0]);
			CopyTo((MCRegister)X86.CL, Truncate(amount[0], .I8));
			Emit(isLeft ? (isWide ? X86.SHLD64rrCL : X86.SHLD32rrCL) : (isWide ? X86.SHRD64rrCL : X86.SHRD32rrCL)).Def(register).Use(register).Use(isLeft ? b[0] : a[0]);
			return Single(register);
		}
		// Two shifts whose amounts add up to the width; one bit is shifted apart so that neither reaches the width.
		let width = EmitIntConstant(.(bits, (.)bits));
		let isPowerOf2 = MathExtras.IsPowerOf2((.)bits);
		let last = EmitIntConstant(.(bits, (.)bits - 1));
		let count = isPowerOf2 ? IntBinary(.And, amount, last, bits) : IntBinary(.URem, amount, width, bits);
		let rest = IntBinary(.Sub, last, count, bits);
		let one = EmitIntConstant(.One(bits));
		if (bits == 1)
			return isLeft ? a : b;
		if (isLeft)
			return IntBinary(.Or, IntBinary(.Shl, a, count, bits), IntBinary(.LShr, IntBinary(.LShr, b, one, bits), rest, bits), bits);
		return IntBinary(.Or, IntBinary(.LShr, b, count, bits), IntBinary(.Shl, IntBinary(.Shl, a, one, bits), rest, bits), bits);
	}

	/// Whether a number belongs to one of the classes in a mask, see IRAttribute.cFPClasses for the bits.
	Register TestFloatClass(Span<Register> a, IRType type, uint32 mask)
	{
		let kind = type.FloatKind;
		if (kind.HasExplicitIntegerBit)
		{
			Unsupported("llvm.is.fpclass for x86_fp80 is");
			return EmitUndef(.I8);
		}
		let bits = kind.SizeInBits;
		let value = Allocate(a.Length);
		for (int i < a.Length)
			value[i] = ToInt(a[i]);
		let magnitude = IntBinary(.And, value, EmitIntConstant(.SignedMax(bits)), bits);
		let infinity = APFloat.Infinity(kind).mBits;
		let quiet = APFloat.QuietNaN(kind).mBits;
		let smallestNormal = APInt.OneBit(bits, kind.MantissaBits);
		// low <= magnitude < end, with a sign unless that does not matter.
		var result = EmitConstant(0, .I8);
		void Test(uint32 flag, APInt low, APInt end, int sign)
		{
			if ((mask & flag) == 0)
				return;
			let offset = IntBinary(.Sub, magnitude, EmitIntConstant(low), bits);
			var matches = EmitCondition(SelectCompare(.IULT, offset, EmitIntConstant(end - low), bits));
			if (sign >= 0)
				matches = EmitInt(.And, matches, EmitCondition(SelectCompare((sign == 1) ? .ISLT : .ISGE, value, EmitIntConstant(.Zero(bits)), bits)));
			result = EmitInt(.Or, result, matches);
		}
		let end = APInt.SignedMin(bits);
		Test(1, infinity + .One(bits), quiet, -1);
		Test(2, quiet, end, -1);
		Test(4, infinity, infinity + .One(bits), 1);
		Test(8, smallestNormal, infinity, 1);
		Test(0x10, .One(bits), smallestNormal, 1);
		Test(0x20, .Zero(bits), .One(bits), 1);
		Test(0x40, .Zero(bits), .One(bits), 0);
		Test(0x80, .One(bits), smallestNormal, 0);
		Test(0x100, smallestNormal, infinity, 0);
		Test(0x200, infinity, infinity + .One(bits), 0);
		return result;
	}
}
