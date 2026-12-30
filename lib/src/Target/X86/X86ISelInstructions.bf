// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp and llvm/lib/CodeGen/SelectionDAG/{SelectionDAGBuilder,LegalizeIntegerTypes}.cpp:
// arithmetic on integers, comparisons, conversions between integers, vectors and aggregates
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86ISel
{
	/// The parts of the result. Emits code at the end of the current block, which may change.
	Span<Register> SelectInstruction(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Alloca: return Single(SelectDynamicAlloca((AllocaInst)inst));
		case .Load: return SelectLoad((MemoryInst)inst);
		case .Store:
			SelectStore((MemoryInst)inst);
			return .();
		case .Fence:
			if ((((MemoryInst)inst).mOrdering == .SequentiallyConsistent) && !IsSingleThread((MemoryInst)inst))
				Emit(X86.MFENCE);
			return .();
		case .AtomicRMW: return SelectAtomicRMW((MemoryInst)inst);
		case .AtomicCmpXchg: return SelectCmpXchg((MemoryInst)inst);
		case .ICmp, .FCmp:
			let compare = (CmpInst)inst;
			if (!inst.mType.IsVector)
				return Single(EmitCondition(SelectCompare(compare.mPredicate, inst.GetOperand(0), inst.GetOperand(1))));
			let type = inst.GetOperand(0).mType.ElementType;
			let a = GetParts(inst.GetOperand(0)), b = GetParts(inst.GetOperand(1));
			let stride = NumParts(type);
			let result = Allocate((int)inst.mType.NumElements);
			for (int i < result.Length)
				result[i] = EmitCondition(SelectCompare(compare.mPredicate, a.Slice(i * stride, stride), b.Slice(i * stride, stride), type));
			return result;
		case .Select: return SelectSelect(inst);
		case .Freeze: return GetParts(inst.GetOperand(0));
		case .ExtractValue:
			let extract = (ValueIndexInst)inst;
			let first = GetPartIndex(inst.GetOperand(0).mType, extract.mIndices);
			return GetParts(inst.GetOperand(0)).Slice(first, NumParts(inst.mType));
		case .InsertValue:
			let insert = (ValueIndexInst)inst;
			let position = GetPartIndex(inst.mType, insert.mIndices);
			let result = CopySpan(GetParts(inst.GetOperand(0)));
			let part = GetParts(inst.GetOperand(1));
			for (int i < part.Length)
				result[position + i] = part[i];
			return result;
		case .ExtractElement: return SelectExtractElement(inst);
		case .InsertElement: return SelectInsertElement(inst);
		case .ShuffleVector:
			let shuffle = (ShuffleVectorInst)inst;
			let type = inst.mType.ElementType;
			let stride = NumParts(type);
			let a = GetParts(inst.GetOperand(0)), b = GetParts(inst.GetOperand(1));
			let count = (int)inst.GetOperand(0).mType.NumElements;
			let result = Allocate(shuffle.mMask.Count * stride);
			for (int i < shuffle.mMask.Count)
			{
				let index = shuffle.mMask[i];
				for (int j < stride)
				{
					if (index < 0)
						result[i * stride + j] = EmitUndef(GetKinds(type)[j]);
					else
						result[i * stride + j] = (index < count) ? a[index * stride + j] : b[(index - count) * stride + j];
				}
			}
			return result;
		case .Call: return SelectCall((CallBase)inst);
		case .VAArg: return SelectVAArg(inst);
		default: return SelectOperator(inst, inst.mOpcode, inst.mFlags);
		}
	}

	Span<Register> CopySpan(Span<Register> source)
	{
		let result = Allocate(source.Length);
		for (int i < source.Length)
			result[i] = source[i];
		return result;
	}

	/// The position of an element among the parts of an aggregate.
	int GetPartIndex(IRType aggregate, Span<uint32> indices)
	{
		int position = 0;
		var type = aggregate;
		for (let index in indices)
		{
			if (type.IsStruct)
			{
				for (int i < (int)index)
					position += NumParts(type.mContained[i]);
				type = type.mContained[(int)index];
			}
			else
			{
				type = type.ElementType;
				position += (int)index * NumParts(type);
			}
		}
		return position;
	}

	/// Operations that also exist as constant expressions.
	Span<Register> SelectOperator(User user, Opcode opcode, InstFlags flags)
	{
		if (opcode == .GetElementPtr)
			return SelectGetElementPtr(user);
		if (!opcode.IsBinaryOp && !opcode.IsCast && (opcode != .FNeg))
		{
			if (mError == null)
				Unsupported(scope $"the instruction '{user}' is");
			return .();
		}
		let type = user.mType;
		let sourceType = user.GetOperand(0).mType;
		if (opcode == .BitCast)
			return SelectBitCast(GetParts(user.GetOperand(0)), sourceType, type);
		if (opcode.IsBinaryOp && type.IsInteger && (type.BitWidth <= 64) && GetImmediate(user.GetOperand(1), let immediate))
			return Single(IntBinary(opcode, GetPart(user.GetOperand(0)), immediate, type.BitWidth));
		let a = GetParts(user.GetOperand(0));
		let b = opcode.IsBinaryOp ? GetParts(user.GetOperand(1)) : Span<Register>();
		if (type.IsVector)
		{
			let count = (int)type.NumElements;
			let stride = NumParts(type.ElementType), sourceStride = NumParts(sourceType.ElementType);
			let result = Allocate(count * stride);
			for (int i < count)
			{
				let element = SelectScalar(opcode, flags, type.ElementType, sourceType.ElementType, a.Slice(i * sourceStride, sourceStride),
					opcode.IsBinaryOp ? b.Slice(i * sourceStride, sourceStride) : Span<Register>());
				if (element.Length != stride)
					return .();
				for (int j < stride)
					result[i * stride + j] = element[j];
			}
			return result;
		}
		return SelectScalar(opcode, flags, type, sourceType, a, b);
	}

	Span<Register> SelectScalar(Opcode opcode, InstFlags flags, IRType type, IRType sourceType, Span<Register> a, Span<Register> b)
	{
		if (opcode == .FNeg)
			return FloatNegate(a, type);
		if (opcode.IsFloatBinaryOp)
			return FloatBinary(opcode, a, b, type);
		if (opcode.IsBinaryOp)
			return IntBinary(opcode, a, b, type.BitWidth);
		switch (opcode)
		{
		case .Trunc, .ZExt: return Resize(a, sourceType.BitWidth, type.BitWidth, false);
		case .SExt: return Resize(a, sourceType.BitWidth, type.BitWidth, true);
		case .PtrToInt, .PtrToAddr: return Resize(a, 64, type.BitWidth, false);
		case .IntToPtr: return Resize(a, sourceType.BitWidth, 64, false);
		case .AddrSpaceCast:
			if ((type.AddressSpace > 258) || (sourceType.AddressSpace > 258))
				Unsupported("32-bit pointers are");
			return a;
		case .FPTrunc, .FPExt: return FloatResize(a, sourceType, type);
		case .SIToFP, .UIToFP: return IntToFloat(a, sourceType.BitWidth, type, opcode == .SIToFP);
		case .FPToSI, .FPToUI: return FloatToInt(a, sourceType, type.BitWidth, opcode == .FPToSI);
		default: return .();
		}
	}

	// Integer arithmetic

	Register IntBinary(Opcode opcode, Register a, int64 immediate, int bits)
	{
		let kind = KindOf(a);
		switch (opcode)
		{
		case .Add: return EmitInt(.Add, a, immediate);
		case .Sub: return EmitInt(.Sub, a, immediate);
		case .And: return EmitInt(.And, a, immediate);
		case .Or: return EmitInt(.Or, a, immediate);
		case .Xor: return EmitInt(.Xor, a, immediate);
		case .Shl, .LShr, .AShr:
			let amount = (int)(immediate & ((bits >= 64) ? int64.MaxValue : ((int64)1 << bits) - 1));
			if (amount >= bits)
				return EmitUndef(kind);
			if (opcode == .Shl)
				return EmitShift(.Shl, a, amount);
			return EmitShift((opcode == .LShr) ? ShiftOp.Shr : ShiftOp.Sar, Clean(a, bits, opcode == .AShr), amount);
		case .Mul:
			if ((immediate > 0) && MathExtras.IsPowerOf2((.)immediate))
				return EmitShift(.Shl, a, MathExtras.Log2((.)immediate));
			if (kind < .I32)
				return Truncate(EmitMultiply(AnyExtend(a, .I32), immediate), kind);
			return EmitMultiply(a, immediate);
		case .UDiv, .URem:
			let number = (uint64)immediate & ((bits >= 64) ? uint64.MaxValue : ((uint64)1 << bits) - 1);
			if (MathExtras.IsPowerOf2(number))
			{
				let shift = MathExtras.Log2(number);
				if (opcode == .UDiv)
					return EmitShift(.Shr, Clean(a, bits, false), shift);
				return Clean(a, shift, false);
			}
		default:
		}
		return IntBinary(opcode, Single(a), Single(EmitConstant(immediate, kind)), bits)[0];
	}

	Register EmitMultiply(Register a, int64 immediate)
	{
		let kind = KindOf(a);
		let register = NewRegister(kind);
		Emit((kind == .I32) ? X86.IMUL32rri : X86.IMUL64rri32).Def(register).Use(a).Imm(Normalize(immediate, kind));
		return register;
	}

	Register EmitMultiply(Register a, Register b)
	{
		let kind = KindOf(a);
		if (kind == .I8)
			return Truncate(EmitMultiply(AnyExtend(a, .I32), AnyExtend(b, .I32)), .I8);
		return EmitTied((kind == .I16) ? X86.IMUL16rr : ((kind == .I32) ? X86.IMUL32rr : X86.IMUL64rr), a, b);
	}

	/// All 128 bits of an unsigned product, or of a signed one.
	void EmitWideMultiply(Register a, Register b, out Register low, out Register high, bool isSigned = false)
	{
		CopyTo((MCRegister)X86.RAX, a);
		Emit(isSigned ? X86.IMUL64r : X86.MUL64r).Use(b);
		low = CopyFromPhysical(X86.RAX, .I64);
		high = CopyFromPhysical(X86.RDX, .I64);
	}

	Span<Register> IntBinary(Opcode opcode, Span<Register> a, Span<Register> b, int bits)
	{
		if (bits > 64)
			return WideBinary(opcode, a, b, bits);
		let kind = KindOf(a[0]);
		switch (opcode)
		{
		case .Add: return Single(EmitInt(.Add, a[0], b[0]));
		case .Sub: return Single(EmitInt(.Sub, a[0], b[0]));
		case .And: return Single(EmitInt(.And, a[0], b[0]));
		case .Or: return Single(EmitInt(.Or, a[0], b[0]));
		case .Xor: return Single(EmitInt(.Xor, a[0], b[0]));
		case .Mul: return Single(EmitMultiply(a[0], b[0]));
		case .Shl, .LShr, .AShr:
			let amount = Truncate(Clean(b[0], bits, false), .I8);
			let op = (opcode == .Shl) ? ShiftOp.Shl : ((opcode == .LShr) ? ShiftOp.Shr : ShiftOp.Sar);
			return Single(EmitShift(op, (opcode == .Shl) ? a[0] : Clean(a[0], bits, opcode == .AShr), amount));
		case .UDiv, .SDiv, .URem, .SRem:
			let isSigned = (opcode == .SDiv) || (opcode == .SRem);
			let isRemainder = (opcode == .URem) || (opcode == .SRem);
			let divKind = (kind == .I64) ? PartKind.I64 : PartKind.I32;
			let dividend = Extend(Clean(a[0], bits, isSigned), divKind, isSigned);
			let divisor = Extend(Clean(b[0], bits, isSigned), divKind, isSigned);
			let isWide = divKind == .I64;
			CopyTo((MCRegister)(isWide ? X86.RAX : X86.EAX), dividend);
			if (isSigned)
			{
				Emit(isWide ? X86.CQO : X86.CDQ);
				Emit(isWide ? X86.IDIV64r : X86.IDIV32r).Use(divisor);
			}
			else
			{
				let zero = Emit(X86.MOV32r0).Def((MCRegister)X86.EDX);
				if (isWide)
					zero.ImplicitDef((MCRegister)X86.RDX);
				Emit(isWide ? X86.DIV64r : X86.DIV32r).Use(divisor);
			}
			let result = isRemainder ? (isWide ? X86.RDX : X86.EDX) : (isWide ? X86.RAX : X86.EAX);
			return Single(Truncate(CopyFromPhysical(result, divKind), kind));
		default: return .();
		}
	}

	Span<Register> WideBinary(Opcode opcode, Span<Register> a, Span<Register> b, int bits)
	{
		let words = a.Length;
		let result = Allocate(words);
		switch (opcode)
		{
		case .Add, .Sub:
			for (int i < words)
				result[i] = EmitInt((i == 0) ? ((opcode == .Add) ? IntOp.Add : IntOp.Sub) : ((opcode == .Add) ? IntOp.Adc : IntOp.Sbb), a[i], b[i]);
		case .And, .Or, .Xor:
			for (int i < words)
				result[i] = EmitInt((opcode == .And) ? IntOp.And : ((opcode == .Or) ? IntOp.Or : IntOp.Xor), a[i], b[i]);
		case .Mul:
			for (int i < words)
				result[i] = .(0);
			for (int i < words)
			{
				Register carry = .(0);
				for (int j < words - i)
				{
					let position = i + j;
					Register low;
					Register high = .(0);
					if (position == words - 1)
						low = EmitMultiply(a[j], b[i]);
					else
						EmitWideMultiply(a[j], b[i], out low, out high);
					void Accumulate(Register addend)
					{
						if (!addend.IsValid)
							return;
						low = EmitInt(.Add, low, addend);
						if (high.IsValid)
							high = EmitInt(.Adc, high, 0);
					}
					Accumulate(result[position]);
					Accumulate(carry);
					result[position] = low;
					carry = high;
				}
			}
		case .Shl, .LShr, .AShr:
			let isRight = opcode != .Shl;
			let isSigned = opcode == .AShr;
			let value = CopySpan(a);
			if (isRight)
				value[words - 1] = Clean(a[words - 1], bits - (words - 1) * 64, isSigned);
			let fill = isSigned ? EmitShift(.Sar, value[words - 1], 63) : EmitConstant(0, .I64);
			return WideShift(value, fill, b[0], isRight);
		case .UDiv, .SDiv, .URem, .SRem:
			if (bits > 128)
			{
				Unsupported(scope $"division of i{bits} is");
				return .();
			}
			let isSigned = (opcode == .SDiv) || (opcode == .SRem);
			let type = mContext.GetInt(128);
			let name = (opcode == .UDiv) ? "__udivti3" : ((opcode == .SDiv) ? "__divti3" : ((opcode == .URem) ? "__umodti3" : "__modti3"));
			return EmitLibCall(name, type, .(type, Resize(a, bits, 128, isSigned)), .(type, Resize(b, bits, 128, isSigned)));
		default: return .();
		}
		return result;
	}

	/// Shifts by a number of bits that is known only at run time: whole words with the help of memory, then the rest.
	Span<Register> WideShift(Span<Register> value, Register fill, Register amount, bool isRight)
	{
		let words = value.Length;
		int maxWords = 1;
		while (maxWords < words)
			maxWords *= 2;
		let slot = mFunc.mFrame.CreateObject((words + maxWords) * 8, 8);
		for (int i < words)
			StorePart(value[i], .FromFrame(slot, (isRight ? i : maxWords + i) * 8));
		for (int i < maxWords)
			StorePart(fill, .FromFrame(slot, (isRight ? words + i : i) * 8));
		// The offset stays inside of the object even for amounts that make the result undefined.
		var offset = EmitInt(.And, EmitShift(.Shr, amount, 3), (maxWords - 1) * 8);
		if (!isRight)
			offset = EmitInt(.Sub, EmitConstant(maxWords * 8, .I64), offset);
		X86Address address = .FromFrame(slot);
		address.mIndex = offset;
		let count = Truncate(amount, .I8);
		let result = Allocate(words);
		for (int i < words)
		{
			let near = LoadPart(address.Offset(i * 8), .I64);
			let far = LoadPart(address.Offset((isRight ? i + 1 : i - 1) * 8), .I64);
			let register = Copy(near);
			CopyTo((MCRegister)X86.CL, count);
			Emit(isRight ? X86.SHRD64rrCL : X86.SHLD64rrCL).Def(register).Use(register).Use(far);
			result[i] = register;
		}
		return result;
	}

	// Comparisons

	Register EmitCondition(Condition condition)
	{
		let first = EmitSetCC(condition.mFirst);
		if (condition.mSecond < 0)
			return first;
		let second = EmitSetCC(condition.mSecond);
		return EmitInt(condition.mIsAnd ? IntOp.And : IntOp.Or, first, second);
	}

	Condition SelectCompare(CmpPredicate predicate, Value a, Value b)
	{
		let type = a.mType;
		if (predicate.IsInt && (type.IsPointer || (type.BitWidth <= 64)))
		{
			let bits = type.IsPointer ? 64 : type.BitWidth;
			int64 immediate = 0;
			var isImmediate = GetImmediate(b, out immediate);
			if (isImmediate && !predicate.IsSigned && (bits < 64))
			{
				immediate &= ((int64)1 << bits) - 1;
				isImmediate = MathExtras.IsIntN(32, immediate) || (bits == 32);
			}
			if (isImmediate)
			{
				let register = Clean(GetPart(a), bits, predicate.IsSigned);
				EmitCompare(register, immediate);
				return .(GetIntCondition(predicate));
			}
		}
		let left = GetParts(a);
		return SelectCompare(predicate, left, GetParts(b), type);
	}

	Condition SelectCompare(CmpPredicate predicate, Span<Register> a, Span<Register> b, IRType type)
	{
		if (predicate.IsInt)
			return SelectCompare(predicate, a, b, type.IsPointer ? 64 : type.BitWidth);
		return FloatCompare(predicate, a, b, type);
	}

	static int GetIntCondition(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .IEQ: return X86.COND_E;
		case .INE: return X86.COND_NE;
		case .IUGT: return X86.COND_A;
		case .IUGE: return X86.COND_AE;
		case .IULT: return X86.COND_B;
		case .IULE: return X86.COND_BE;
		case .ISGT: return X86.COND_G;
		case .ISGE: return X86.COND_GE;
		case .ISLT: return X86.COND_L;
		case .ISLE: return X86.COND_LE;
		default: Runtime.FatalError();
		}
	}

	Condition SelectCompare(CmpPredicate predicate, Span<Register> a, Span<Register> b, int bits)
	{
		let words = a.Length;
		let topBits = bits - (words - 1) * 64;
		let isSigned = predicate.IsSigned;
		let topA = Clean(a[words - 1], topBits, isSigned), topB = Clean(b[words - 1], topBits, isSigned);
		if (words == 1)
		{
			EmitCompare(topA, topB);
			return .(GetIntCondition(predicate));
		}
		if (predicate.IsEquality)
		{
			var difference = EmitInt(.Xor, topA, topB);
			for (int i < words - 1)
				difference = EmitInt(.Or, difference, EmitInt(.Xor, a[i], b[i]));
			EmitTest(difference);
			return .(GetIntCondition(predicate));
		}
		// a > b is b < a, and a <= b is not b < a.
		let swap = (predicate == .IUGT) || (predicate == .IULE) || (predicate == .ISGT) || (predicate == .ISLE);
		let isLess = (predicate == .IUGT) || (predicate == .IULT) || (predicate == .ISGT) || (predicate == .ISLT);
		for (int i < words)
		{
			var left = (i == words - 1) ? topA : a[i], right = (i == words - 1) ? topB : b[i];
			if (swap)
				Swap!(left, right);
			if (i == 0)
				EmitCompare(left, right);
			else
				EmitInt(.Sbb, left, right);
		}
		return .(isSigned ? (isLess ? X86.COND_L : X86.COND_GE) : (isLess ? X86.COND_B : X86.COND_AE));
	}

	/// The first value if the condition holds, else the second one. Can be used several times for the same flags.
	Register EmitSelect(Condition condition, Register whenTrue, Register whenFalse)
	{
		if (whenTrue == whenFalse)
			return whenTrue;
		let first = EmitConditionalMove(condition.mFirst, whenTrue, whenFalse);
		if (condition.mSecond < 0)
			return first;
		return condition.mIsAnd ? EmitConditionalMove(condition.mSecond ^ 1, whenFalse, first) : EmitConditionalMove(condition.mSecond, whenTrue, first);
	}

	Span<Register> SelectSelect(Instruction inst)
	{
		let whenTrue = GetParts(inst.GetOperand(1)), whenFalse = GetParts(inst.GetOperand(2));
		let result = Allocate(whenTrue.Length);
		if (inst.GetOperand(0).mType.IsVector)
		{
			let conditions = GetParts(inst.GetOperand(0));
			let stride = result.Length / conditions.Length;
			for (int i < conditions.Length)
			{
				Emit(X86.TEST8ri).Use(conditions[i]).Imm(1);
				for (int j < stride)
					result[i * stride + j] = EmitSelect(.(X86.COND_NE), whenTrue[i * stride + j], whenFalse[i * stride + j]);
			}
			return result;
		}
		let condition = SelectCondition(inst.GetOperand(0), true);
		for (int i < result.Length)
			result[i] = EmitSelect(condition, whenTrue[i], whenFalse[i]);
		return result;
	}

	// Vectors

	/// Puts the elements into memory, each aligned to its size, and returns the address of the one with an index.
	X86Address StoreElements(Span<Register> parts, IRType element, int count, Value index, out int stride)
	{
		let kinds = GetKinds(element);
		stride = 0;
		for (let kind in kinds)
			stride += kind.Size;
		int capacity = 1;
		while (capacity < count)
			capacity *= 2;
		let slot = mFunc.mFrame.CreateObject(stride * capacity, 16);
		for (int i < count)
		{
			for (int j < kinds.Count)
				StorePart(parts[i * kinds.Count + j], .FromFrame(slot, i * stride + j * kinds[0].Size));
		}
		let width = index.mType.BitWidth;
		var position = Extend(Clean(GetParts(index)[0], Math.Min(width, 64), false), .I64, false);
		position = EmitInt(.And, position, capacity - 1);
		X86Address address = .FromFrame(slot);
		if (stride > 8)
			position = EmitShift(.Shl, position, MathExtras.Log2((.)stride));
		else
			address.mScale = stride;
		address.mIndex = position;
		return address;
	}

	Span<Register> SelectExtractElement(Instruction inst)
	{
		let type = inst.GetOperand(0).mType;
		let parts = GetParts(inst.GetOperand(0));
		let kinds = GetKinds(inst.mType);
		let count = (int)type.NumElements;
		if (let index = inst.GetOperand(1) as ConstantInt)
		{
			let position = (int)index.mValue.LimitedValue((.)count);
			if (position < count)
				return parts.Slice(position * kinds.Count, kinds.Count);
		}
		let address = StoreElements(parts, type.ElementType, count, inst.GetOperand(1), ?);
		let result = Allocate(kinds.Count);
		for (int j < kinds.Count)
			result[j] = LoadPart(address.Offset(j * kinds[0].Size), kinds[j]);
		return result;
	}

	Span<Register> SelectInsertElement(Instruction inst)
	{
		let parts = GetParts(inst.GetOperand(0));
		let element = GetParts(inst.GetOperand(1));
		let kinds = GetKinds(inst.mType.ElementType);
		let count = (int)inst.mType.NumElements;
		let result = CopySpan(parts);
		if (let index = inst.GetOperand(2) as ConstantInt)
		{
			let position = (int)index.mValue.LimitedValue((.)count);
			if (position < count)
			{
				for (int j < kinds.Count)
					result[position * kinds.Count + j] = element[j];
				return result;
			}
		}
		let address = StoreElements(parts, inst.mType.ElementType, count, inst.GetOperand(2), let stride);
		for (int j < kinds.Count)
			StorePart(element[j], address.Offset(j * kinds[0].Size));
		for (int i < count)
		{
			for (int j < kinds.Count)
				result[i * kinds.Count + j] = LoadPart(.FromFrame(address.mFrameIndex, i * stride + j * kinds[0].Size), kinds[j]);
		}
		return result;
	}

	Span<Register> SelectBitCast(Span<Register> parts, IRType from, IRType to)
	{
		if (from == to)
			return parts;
		let fromKinds = GetKinds(from), toKinds = GetKinds(to);
		if ((fromKinds.Count == 1) && (toKinds.Count == 1) && (fromKinds[0].AsInt == toKinds[0].AsInt))
		{
			if (fromKinds[0] == toKinds[0])
				return parts;
			return Single(FromInt(ToInt(parts[0]), toKinds[0]));
		}
		let slot = mFunc.mFrame.CreateObject((.)mLayout.AllocSize(from), 16);
		StoreValue(parts, from, .FromFrame(slot));
		return LoadValue(to, .FromFrame(slot));
	}

	// Pointer arithmetic

	Span<Register> SelectGetElementPtr(User user)
	{
		let sourceType = (user is GetElementPtrInst) ? ((GetElementPtrInst)user).mSourceType : ((ConstantExpr)user).mSourceType;
		if (!user.mType.IsVector && FoldAddress(user, 0, let folded))
			return Single(EmitAddress(folded));
		let count = user.mType.IsVector ? (int)user.mType.NumElements : 1;
		let result = Allocate(count);
		Register ElementOf(Value value, int element) => GetParts(value)[value.mType.IsVector ? element : 0];
		for (int element < count)
		{
			var pointer = ElementOf(user.GetOperand(0), element);
			int64 offset = 0;
			var type = sourceType;
			for (int i = 1; i < user.NumOperands; i++)
			{
				let index = user.GetOperand(i);
				var constant = index as Constant;
				if ((constant != null) && constant.mType.IsVector)
					constant = constant.GetElement(element) ?? constant.SplatValue;
				if ((i > 1) && type.IsStruct)
				{
					let field = (int)((ConstantInt)constant).ZExtValue;
					offset += (.)mLayout.GetStructLayout(type).mOffsets[field];
					type = type.mContained[field];
					continue;
				}
				uint64 stride;
				if (i == 1)
					stride = mLayout.AllocSize(type);
				else
				{
					stride = AsmPrinter.GetElementStride(type, mLayout);
					type = type.ElementType;
				}
				if (let number = constant as ConstantInt)
				{
					offset &+= number.mValue.SExtOrTrunc(64).SExtValue &* (int64)stride;
					continue;
				}
				if (stride == 0)
					continue;
				let bits = index.mType.ScalarType.BitWidth;
				let wide = (bits >= 64) ? ElementOf(index, element) : Extend(Clean(ElementOf(index, element), bits, true), .I64, true);
				X86Address address = .FromRegister(pointer);
				if ((stride == 1) || (stride == 2) || (stride == 4) || (stride == 8))
				{
					address.mIndex = wide;
					address.mScale = (.)stride;
				}
				else if (MathExtras.IsPowerOf2(stride))
					address.mIndex = EmitShift(.Shl, wide, MathExtras.Log2(stride));
				else if (MathExtras.IsIntN(32, (.)stride))
					address.mIndex = EmitMultiply(wide, (.)stride);
				else
					address.mIndex = EmitMultiply(wide, EmitConstant((.)stride, .I64));
				pointer = EmitAddress(address);
			}
			if (offset != 0)
			{
				if (MathExtras.IsIntN(32, offset))
					pointer = EmitAddress(.FromRegister(pointer, offset));
				else
					pointer = EmitInt(.Add, pointer, EmitConstant(offset, .I64));
			}
			result[element] = pointer;
		}
		return result;
	}
}
