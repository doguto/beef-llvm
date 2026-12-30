// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp, llvm/lib/CodeGen/SelectionDAG/LegalizeDAG.cpp and llvm/lib/CodeGen/AtomicExpandPass.cpp:
// loads, stores, atomic operations and allocas
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86ISel
{
	Register LoadPart(X86Address address, PartKind kind)
	{
		const uint16[6] cLoad = .(X86.MOV8rm, X86.MOV16rm, X86.MOV32rm, X86.MOV64rm, X86.MOVSSrm_alt, X86.MOVSDrm_alt);
		let register = NewRegister(kind);
		AddAddress(Emit(cLoad[(int)kind]).Def(register), address);
		return register;
	}

	void StorePart(Register part, X86Address address)
	{
		const uint16[6] cStore = .(X86.MOV8mr, X86.MOV16mr, X86.MOV32mr, X86.MOV64mr, X86.MOVSSmr, X86.MOVSDmr);
		AddAddress(Emit(cStore[(int)KindOf(part)]), address).Use(part);
	}

	/// Loads size bytes, at most 8, as an integer.
	Register LoadBytes(X86Address address, int size, PartKind kind)
	{
		if (MathExtras.IsPowerOf2((.)size))
			return Extend(LoadPart(address, .ForBits(size * 8)), kind, false);
		Register result = .(0);
		int position = 0;
		while (position < size)
		{
			var step = 4;
			while (step > size - position)
				step /= 2;
			let piece = EmitShift(.Shl, Extend(LoadPart(address.Offset(position), .ForBits(step * 8)), kind, false), position * 8);
			result = result.IsValid ? EmitInt(.Or, result, piece) : piece;
			position += step;
		}
		return result;
	}

	void StoreBytes(Register value, X86Address address, int size)
	{
		int position = 0;
		while (position < size)
		{
			var step = 8;
			while (step > size - position)
				step /= 2;
			StorePart(Truncate(EmitShift(.Shr, value, position * 8), .ForBits(step * 8)), address.Offset(position));
			position += step;
		}
	}

	void LoadInt(int bits, X86Address address, List<Register> parts)
	{
		let size = (bits + 7) / 8;
		for (int position = 0; position < size; position += 8)
			parts.Add(LoadBytes(address.Offset(position), Math.Min(size - position, 8), .ForBits((bits > 64) ? 64 : bits)));
	}

	/// Unused bits of the last byte become zero.
	void StoreInt(Span<Register> parts, int bits, X86Address address)
	{
		let size = (bits + 7) / 8;
		for (int i < parts.Length)
		{
			var part = parts[i];
			if ((i == parts.Length - 1) && ((bits & 7) != 0))
				part = Clean(part, bits - i * 64, false);
			StoreBytes(part, address.Offset(i * 8), Math.Min(size - i * 8, 8));
		}
	}

	void LoadValue(IRType type, X86Address address, List<Register> parts)
	{
		switch (type.mKind)
		{
		case .Integer: LoadInt(type.BitWidth, address, parts);
		case .X86FP80:
			parts.Add(LoadPart(address, .I64));
			parts.Add(Extend(LoadPart(address.Offset(8), .I16), .I64, false));
		case .FP128:
			parts.Add(LoadPart(address, .I64));
			parts.Add(LoadPart(address.Offset(8), .I64));
		case .Struct:
			let layout = mLayout.GetStructLayout(type);
			for (int i < type.mContained.Count)
				LoadValue(type.mContained[i], address.Offset((.)layout.mOffsets[i]), parts);
		case .Array:
			let stride = (int64)mLayout.AllocSize(type.ElementType);
			for (int i < (int)type.NumElements)
				LoadValue(type.ElementType, address.Offset(i * stride), parts);
		case .FixedVector:
			let element = type.ElementType;
			let width = BitsOf(element);
			let count = (int)type.NumElements;
			if ((width & 7) == 0)
			{
				for (int i < count)
					LoadValue(element, address.Offset(i * width / 8), parts);
				break;
			}
			// The elements are packed without gaps.
			let packed = scope List<Register>();
			LoadInt(width * count, address, packed);
			for (int i < count)
				ExtractBits(packed, width * count, i * width, width, parts);
		default:
			for (let kind in GetKinds(type))
				parts.Add(LoadPart(address, kind));
		}
	}

	/// Appends an integer that starts at some bit of a wider one.
	void ExtractBits(Span<Register> source, int bits, int first, int width, List<Register> parts)
	{
		if (width > 64)
		{
			Unsupported(scope $"vectors of i{width} are");
			return;
		}
		let word = first / 64, shift = first % 64;
		var part = EmitShift(.Shr, source[word], shift);
		if ((shift + width > 64) && (word + 1 < source.Length))
			part = EmitInt(.Or, part, EmitShift(.Shl, source[word + 1], 64 - shift));
		let kind = PartKind.ForBits(width);
		parts.Add((KindOf(part) < kind) ? AnyExtend(part, kind) : Truncate(part, kind));
	}

	Span<Register> LoadValue(IRType type, X86Address address)
	{
		let parts = scope List<Register>();
		LoadValue(type, address, parts);
		return ToSpan(parts);
	}

	void StoreValue(Span<Register> parts, IRType type, X86Address address)
	{
		switch (type.mKind)
		{
		case .Integer: StoreInt(parts, type.BitWidth, address);
		case .X86FP80:
			StorePart(parts[0], address);
			StorePart(Truncate(parts[1], .I16), address.Offset(8));
		case .FP128:
			StorePart(parts[0], address);
			StorePart(parts[1], address.Offset(8));
		case .Struct:
			let layout = mLayout.GetStructLayout(type);
			int position = 0;
			for (int i < type.mContained.Count)
			{
				let count = NumParts(type.mContained[i]);
				StoreValue(parts.Slice(position, count), type.mContained[i], address.Offset((.)layout.mOffsets[i]));
				position += count;
			}
		case .Array, .FixedVector:
			let element = type.ElementType;
			let count = (int)type.NumElements;
			let partCount = NumParts(element);
			if (type.IsVector && ((BitsOf(element) & 7) != 0))
			{
				StoreInt(PackBits(parts, BitsOf(element)), BitsOf(element) * count, address);
				break;
			}
			let stride = type.IsVector ? BitsOf(element) / 8 : (int64)mLayout.AllocSize(element);
			for (int i < count)
				StoreValue(parts.Slice(i * partCount, partCount), element, address.Offset(i * stride));
		default:
			for (let part in parts)
				StorePart(part, address);
		}
	}

	/// One integer with the bits of several ones, the first in the lowest bits.
	Span<Register> PackBits(Span<Register> elements, int width)
	{
		let bits = width * elements.Length;
		if (width > 64)
		{
			Unsupported(scope $"vectors of i{width} are");
			return .();
		}
		let kind = PartKind.ForBits(bits);
		let result = Allocate(Math.Max((bits + 63) / 64, 1));
		void Merge(int word, Register part)
		{
			if (word < result.Length)
				result[word] = result[word].IsValid ? EmitInt(.Or, result[word], part) : part;
		}
		for (int i < elements.Length)
		{
			let first = i * width;
			let element = Extend(Clean(elements[i], width, false), kind, false);
			Merge(first / 64, EmitShift(.Shl, element, first % 64));
			if (first % 64 + width > 64)
				Merge(first / 64 + 1, EmitShift(.Shr, element, 64 - first % 64));
		}
		return result;
	}

	Span<Register> SelectLoad(MemoryInst inst)
	{
		if (inst.IsAtomic && !IsNativeAtomic(inst.mType))
		{
			if ((mLayout.SizeInBits(inst.mType) == 128) && !HasFeature("cx16"))
			{
				let type = mContext.GetInt(128);
				let result = EmitLibCall("__atomic_load_16", type, .(mContext.GetPointer(), Single(GetPart(inst.Pointer))),
					.(mContext.Int32Type, Single(EmitConstant(GetCOrdering(inst.mOrdering), .I32))));
				return SelectBitCast(result, type, inst.mType);
			}
			Unsupported(scope $"atomic loads of {inst.mType} are");
			return .();
		}
		let address = GetAddress(inst.Pointer);
		let last = mBlock.mLast;
		let result = LoadValue(inst.mType, address);
		if (inst.mFlags.HasFlag(.Volatile))
		{
			for (var load = (last != null) ? last.mNext : mBlock.mFirst; load != null; load = load.mNext)
				load.mIsVolatile = load.mDesc.MayLoad;
		}
		return result;
	}

	void SelectStore(MemoryInst inst)
	{
		let value = inst.GetOperand(0);
		let type = value.mType;
		if (inst.IsAtomic)
		{
			if (!IsNativeAtomic(type))
			{
				if ((mLayout.SizeInBits(type) == 128) && !HasFeature("cx16"))
				{
					let int128 = mContext.GetInt(128);
					EmitLibCall("__atomic_store_16", mContext.VoidType, .(mContext.GetPointer(), Single(GetPart(inst.Pointer))),
						.(int128, SelectBitCast(GetParts(value), type, int128)), .(mContext.Int32Type, Single(EmitConstant(GetCOrdering(inst.mOrdering), .I32))));
					return;
				}
				Unsupported(scope $"atomic stores of {type} are");
				return;
			}
			if ((inst.mOrdering == .SequentiallyConsistent) && !IsSingleThread(inst))
			{
				EmitExchange(ToInt(GetPart(value)), GetAddress(inst.Pointer));
				return;
			}
		}
		if (GetImmediate(value, let immediate) && (type.IsPointer || MathExtras.IsPowerOf2((.)type.BitWidth) && (type.BitWidth >= 8)))
		{
			const uint16[4] cStore = .(X86.MOV8mi, X86.MOV16mi, X86.MOV32mi, X86.MOV64mi32);
			let kind = GetKinds(type)[0];
			let address = GetAddress(inst.Pointer);
			AddAddress(Emit(cStore[(int)kind]), address).Imm(Normalize(immediate, kind));
			return;
		}
		let parts = GetParts(value);
		StoreValue(parts, type, GetAddress(inst.Pointer));
	}

	/// The value of a memory order in the C ABI of atomic library functions.
	static int GetCOrdering(AtomicOrdering ordering)
	{
		switch (ordering)
		{
		case .Acquire: return 2;
		case .Release: return 3;
		case .AcquireRelease: return 4;
		case .SequentiallyConsistent: return 5;
		default: return 0;
		}
	}

	bool IsNativeAtomic(IRType type)
	{
		let size = mLayout.SizeInBits(type);
		return !type.IsVector && ((size == 8) || (size == 16) || (size == 32) || (size == 64));
	}

	static bool IsSingleThread(MemoryInst inst) => (inst.mSyncScope != null) && (inst.mSyncScope == "singlethread");

	/// Whether the function may use an extension of the processor.
	bool HasFeature(StringView name)
	{
		let attribute = (mSource.mAttributes.mFn != null) ? mSource.mAttributes.mFn.Get("target-features") : null;
		if (attribute == null)
			return false;
		bool result = false;
		for (let feature in attribute.mString.Split(','))
		{
			if ((feature.Length > 1) && (feature.Substring(1) == name))
				result = feature[0] == '+';
		}
		return result;
	}

	// Atomic operations

	Register EmitExchange(Register value, X86Address address)
	{
		const uint16[4] cExchange = .(X86.XCHG8rm, X86.XCHG16rm, X86.XCHG32rm, X86.XCHG64rm);
		let register = Copy(value);
		AddAddress(Emit(cExchange[(int)KindOf(value)]).Def(register).Use(register), address);
		return register;
	}

	/// The value in memory before the operation; the flags say whether it was the expected one.
	Register EmitCompareExchange(Register expected, Register replacement, X86Address address)
	{
		const uint16[4] cExchange = .(X86.LCMPXCHG8, X86.LCMPXCHG16, X86.LCMPXCHG32, X86.LCMPXCHG64);
		let accumulator = GetAccumulator(KindOf(expected));
		CopyTo(accumulator, expected);
		AddAddress(Emit(cExchange[(int)KindOf(expected)]), address).Use(replacement);
		return CopyFromPhysical(accumulator, KindOf(expected));
	}

	static MCRegister GetAccumulator(PartKind kind)
	{
		switch (kind)
		{
		case .I8: return X86.AL;
		case .I16: return X86.AX;
		case .I32: return X86.EAX;
		default: return X86.RAX;
		}
	}

	/// The address in a form that needs only one register, for instructions that use many.
	X86Address GetSimpleAddress(Value pointer)
	{
		var address = GetAddress(pointer);
		if (address.mSegment == 0)
			return .FromRegister(EmitAddress(address));
		return address;
	}

	Span<Register> SelectCmpXchg(MemoryInst inst)
	{
		let type = inst.GetOperand(1).mType;
		if (!IsNativeAtomic(type))
		{
			if ((mLayout.SizeInBits(type) == 128) && !HasFeature("cx16"))
			{
				let slot = mFunc.mFrame.CreateObject(16, 16);
				StoreValue(GetParts(inst.GetOperand(1)), type, .FromFrame(slot));
				let pointerType = mContext.GetPointer();
				let int128 = mContext.GetInt(128);
				let success = EmitLibCall("__atomic_compare_exchange_16", mContext.Int8Type, .(pointerType, Single(GetPart(inst.Pointer))),
					.(pointerType, Single(EmitAddress(.FromFrame(slot)))), .(int128, SelectBitCast(GetParts(inst.GetOperand(2)), type, int128)),
					.(mContext.Int32Type, Single(EmitConstant(GetCOrdering(inst.mOrdering), .I32))),
					.(mContext.Int32Type, Single(EmitConstant(GetCOrdering(inst.mFailureOrdering), .I32))));
				let parts = scope List<Register>();
				LoadValue(type, .FromFrame(slot), parts);
				parts.Add(success[0]);
				return ToSpan(parts);
			}
			Unsupported(scope $"cmpxchg of {type} is");
			return .();
		}
		let expected = GetPart(inst.GetOperand(1)), replacement = GetPart(inst.GetOperand(2));
		let old = EmitCompareExchange(expected, replacement, GetSimpleAddress(inst.Pointer));
		return Pair(old, EmitSetCC(X86.COND_E));
	}

	Span<Register> SelectAtomicRMW(MemoryInst inst)
	{
		let type = inst.mType;
		if (!IsNativeAtomic(type))
		{
			Unsupported(scope $"atomicrmw of {type} is");
			return .();
		}
		let operation = inst.mOperation;
		let kind = GetKinds(type)[0];
		let operand = GetPart(inst.GetOperand(1));
		let address = GetSimpleAddress(inst.Pointer);
		switch (operation)
		{
		case .Xchg: return Single(FromInt(EmitExchange(ToInt(operand), address), kind));
		case .Add, .Sub:
			const uint16[4] cAdd = .(X86.LXADD8, X86.LXADD16, X86.LXADD32, X86.LXADD64);
			let register = (operation == .Add) ? Copy(operand) : EmitTied(cNegate[(int)kind], operand);
			AddAddress(Emit(cAdd[(int)kind]).Def(register).Use(register), address);
			return Single(register);
		default:
		}

		// Compute the new value and try to store it until nobody interferes.
		let old = Copy(ToInt(LoadPart(address, kind)));
		let start = mBlock;
		let loop = StartBlock();
		AddEdge(start, loop);
		let current = FromInt(old, kind);
		let updated = SelectRMWOperation(operation, current, operand, type);
		if (!updated.IsValid)
		{
			Unsupported(scope $"atomicrmw {operation.Name} is");
			return .();
		}
		let actual = EmitCompareExchange(old, ToInt(updated), address);
		CopyTo(old, actual);
		EmitBranch(X86.COND_NE, loop);
		let last = mBlock;
		AddEdge(last, StartBlock());
		return Single(FromInt(actual, kind));
	}

	const uint16[4] cNegate = .(X86.NEG8r, X86.NEG16r, X86.NEG32r, X86.NEG64r);
	const uint16[4] cNot = .(X86.NOT8r, X86.NOT16r, X86.NOT32r, X86.NOT64r);

	Register EmitMinMax(CmpPredicate predicate, Register a, Register b)
	{
		EmitCompare(a, b);
		return EmitConditionalMove(GetIntCondition(predicate), a, b);
	}

	Register SelectRMWOperation(RMWOperation operation, Register a, Register b, IRType type)
	{
		switch (operation)
		{
		case .And: return EmitInt(.And, a, b);
		case .Or: return EmitInt(.Or, a, b);
		case .Xor: return EmitInt(.Xor, a, b);
		case .Nand: return EmitTied(cNot[(int)KindOf(a)], EmitInt(.And, a, b));
		case .Max: return EmitMinMax(.ISGT, a, b);
		case .Min: return EmitMinMax(.ISLT, a, b);
		case .UMax: return EmitMinMax(.IUGT, a, b);
		case .UMin: return EmitMinMax(.IULT, a, b);
		case .FAdd: return FloatBinary(.FAdd, Single(a), Single(b), type)[0];
		case .FSub: return FloatBinary(.FSub, Single(a), Single(b), type)[0];
		case .FMax: return FloatMinMax(Single(a), Single(b), type, true)[0];
		case .FMin: return FloatMinMax(Single(a), Single(b), type, false)[0];
		case .UIncWrap:
			// a >= b ? 0 : a + 1
			let next = EmitInt(.Add, a, 1);
			let zero = EmitConstant(0, KindOf(a));
			EmitCompare(a, b);
			return EmitConditionalMove(X86.COND_AE, zero, next);
		case .UDecWrap:
			// a == 0 || a > b ? b : a - 1
			let previous = EmitInt(.Sub, a, 1);
			EmitCompare(a, b);
			let result = EmitConditionalMove(X86.COND_A, b, previous);
			EmitTest(a);
			return EmitConditionalMove(X86.COND_E, b, result);
		case .USubCond:
			let difference = EmitInt(.Sub, a, b);
			EmitCompare(a, b);
			return EmitConditionalMove(X86.COND_AE, difference, a);
		case .USubSat:
			let difference = EmitInt(.Sub, a, b);
			let zero = EmitConstant(0, KindOf(a));
			EmitCompare(a, b);
			return EmitConditionalMove(X86.COND_AE, difference, zero);
		default: return .(0);
		}
	}

	// Stack memory

	/// Lowers the stack pointer. The area for the arguments of calls stays at its end.
	Register SelectDynamicAlloca(AllocaInst inst)
	{
		if (inst.mInAlloca)
		{
			Unsupported("inalloca is");
			return .(0);
		}
		if (!inst.mAllocatedType.IsSized || inst.mAllocatedType.IsScalableVector)
		{
			Unsupported(scope $"alloca of {inst.mAllocatedType} is");
			return .(0);
		}
		let elementSize = (int64)mLayout.AllocSize(inst.mAllocatedType);
		let alignment = (int64)Math.Max(inst.mAlign, 16);
		if (let count = inst.GetOperand(0) as ConstantInt)
		{
			let size = elementSize * (int64)count.mValue.LimitedValue(int32.MaxValue);
			if ((inst.mParent == mSource.mFirst) && (size < int32.MaxValue / 2) && (alignment <= 1 << 20))
			{
				// A larger object contains one with the right alignment.
				let slot = mFunc.mFrame.CreateObject(size + alignment, 16);
				let address = EmitAddress(.FromFrame(slot, alignment - 1));
				return EmitInt(.And, address, -alignment);
			}
		}
		mFunc.mFrame.mHasVariableSizedObjects = true;
		let bits = inst.GetOperand(0).mType.BitWidth;
		var size = Resize(GetParts(inst.GetOperand(0)), bits, 64, false)[0];
		if (elementSize != 1)
			size = MathExtras.IsIntN(32, elementSize) ? EmitMultiply(size, elementSize) : EmitMultiply(size, EmitConstant(elementSize, .I64));
		let end = NewRegister(PartKind.I64);
		AddAddress(Emit(X86.LEA64r).Def(end), .FromFrame(X86SimpleTarget.cOutgoingAreaEnd));
		let start = EmitInt(.And, EmitInt(.Sub, end, size), -alignment);
		SetStackPointer(start);
		return start;
	}

	/// Moves the stack pointer so that the area for arguments ends at an address.
	void SetStackPointer(Register end)
	{
		let distance = NewRegister(PartKind.I64);
		AddAddress(Emit(X86.LEA64r).Def(distance), .FromFrame(X86SimpleTarget.cOutgoingAreaEnd));
		let areaSize = EmitInt(.Sub, distance, CopyFromPhysical(X86.RSP, .I64));
		CopyTo((MCRegister)X86.RSP, EmitInt(.Sub, end, areaSize));
	}
}
