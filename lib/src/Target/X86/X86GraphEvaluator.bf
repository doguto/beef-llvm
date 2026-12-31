// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Computes the values of small selection graphs, for tests of the port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// Interprets the graph of a block, both generic nodes and those of X86. What a node leaves undefined gets random bits, so a graph that depends on
/// them gives a wrong result sooner or later. The meaning of the nodes comes from the manuals of the instructions, not from the lowering under test.
class X86GraphEvaluator
{
	const int cMemorySize = 16384;
	const int cFirstConstant = 8192;
	const int cFirstFrameObject = 4096;

	readonly SelectionDAG mDAG;
	readonly Random mRandom;
	BumpAllocator mAlloc = new .() ~ delete _;
	Dictionary<SDNode, Span<uint8>> mValues = new .() ~ delete _;
	Dictionary<Constant, int> mConstants = new .() ~ delete _;
	/// The values of registers.
	public Dictionary<int, Span<uint8>> mRegisters = new .() ~ delete _;
	public uint8[] mMemory = new .[cMemorySize] ~ delete _;
	int mNextConstant = cFirstConstant;
	/// Says what the evaluator does not know.
	public String mError = new .() ~ delete _;

	public this(SelectionDAG dag, Random random)
	{
		mDAG = dag;
		mRandom = random;
		for (var item in ref mMemory)
			item = RandomByte;
	}

	uint8 RandomByte => (.)mRandom.Next(256);

	/// A vector of i1 has a byte for each element.
	public static int SizeOf(MVT type) => (type.ScalarBits == 1) ? Math.Max(type.Count, 1) : ((type.Bits + 7) / 8);

	public Span<uint8> Random(MVT type)
	{
		let size = SizeOf(type);
		let result = Span<uint8>(new:mAlloc uint8[size]*, size);
		for (var item in ref result)
			item = (type.ScalarBits == 1) ? (RandomByte & 1) : RandomByte;
		return result;
	}

	public Span<uint8> Zero(MVT type)
	{
		let result = Random(type);
		for (var item in ref result)
			item = 0;
		return result;
	}

	public static uint64 Get(Span<uint8> value, int bits, int index)
	{
		if (bits == 1)
			return value[index] & 1;
		uint64 result = 0;
		for (int i < bits / 8)
			result |= (uint64)value[index * (bits / 8) + i] << (8 * i);
		return result;
	}

	public static void Set(Span<uint8> value, int bits, int index, uint64 number)
	{
		if (bits == 1)
		{
			value[index] = (.)(number & 1);
			return;
		}
		for (int i < bits / 8)
			value[index * (bits / 8) + i] = (.)((number >> (8 * i)) & 0xFF);
	}

	static uint64 Low(uint64 value, int bits) => (bits >= 64) ? value : (value & ((1UL << bits) - 1));
	static int64 Signed(uint64 value, int bits) => ((int64)(value << (64 - bits))) >> (64 - bits);

	public Span<uint8> Evaluate(SDValue value)
	{
		if (mValues.TryGetValue(value.mNode, let known))
			return known;
		Span<uint8> result = default;
		if (value.mResNo != 0)
		{
			// Only chains are second results here.
			Evaluate(.(value.mNode, 0));
			return default;
		}
		let type = value.SimpleType;
		if (type == MVT.Other)
		{
			mValues[value.mNode] = default;
			EvaluateChain(value.mNode);
			return default;
		}
		result = Compute(value, type);
		mValues[value.mNode] = result;
		return result;
	}

	void EvaluateChain(SDNode node)
	{
		switch (node.mOpcode)
		{
		case ISD.EntryToken:
		case ISD.TokenFactor:
			for (let op in node.Operands)
				Evaluate(op);
		case ISD.STORE:
			let store = (StoreSDNode)node;
			Evaluate(store.Chain);
			let bytes = Evaluate(store.Val);
			let address = Address(store.BasePtr);
			let memoryVT = store.mMemoryVT.Simple;
			if (store.Val.SimpleType.ScalarBits == 1)
			{
				Fail(node);
				return;
			}
			if (store.IsTruncatingStore && memoryVT.IsVector)
			{
				for (int i < memoryVT.Count)
					Set(.(&mMemory[address], SizeOf(memoryVT)), memoryVT.ScalarBits, i, Get(bytes, store.Val.SimpleType.ScalarBits, i));
				return;
			}
			for (int i < SizeOf(memoryVT))
				mMemory[address + i] = bytes[i];
		default: Fail(node);
		}
	}

	void Fail(SDNode node)
	{
		if (mError.IsEmpty)
			scope SelectionDAGDumper(mDAG, mError).Node(node);
	}

	int Address(SDValue pointer)
	{
		let address = (int)Get(Evaluate(pointer), 64, 0);
		if ((uint)address < cMemorySize - 64)
			return address;
		if (mError.IsEmpty)
			mError.Append("an address outside of the memory");
		return 0;
	}

	void WriteConstant(Constant value, int address)
	{
		if (let number = value as ConstantInt)
		{
			for (int i < number.mValue.Width / 8)
				mMemory[address + i] = (.)number.mValue.Extract(8, i * 8).ZExtValue;
		}
		else if (let number = value as ConstantFP)
		{
			for (int i < number.mValue.mBits.Width / 8)
				mMemory[address + i] = (.)number.mValue.mBits.Extract(8, i * 8).ZExtValue;
		}
		else if (value is UndefValue)
		{
			for (int i < (int)value.mType.PrimitiveSizeInBits / 8)
				mMemory[address + i] = RandomByte;
		}
		else if (value is ConstantAggregateZero)
		{
			for (int i < (int)value.mType.PrimitiveSizeInBits / 8)
				mMemory[address + i] = 0;
		}
		else
		{
			let size = (int)value.mType.ElementType.PrimitiveSizeInBits / 8;
			for (int i < (int)value.mType.PrimitiveSizeInBits / 8 / size)
				WriteConstant(value.GetAggregateElement(i), address + i * size);
		}
	}

	Span<uint8> Load(SDValue pointer, int size) => .(&mMemory[Address(pointer)], size);

	static bool Compare(CondCode condition, uint64 a, uint64 b, int bits)
	{
		switch (condition)
		{
		case .SETEQ: return a == b;
		case .SETNE: return a != b;
		case .SETUGT: return a > b;
		case .SETUGE: return a >= b;
		case .SETULT: return a < b;
		case .SETULE: return a <= b;
		case .SETGT: return Signed(a, bits) > Signed(b, bits);
		case .SETGE: return Signed(a, bits) >= Signed(b, bits);
		case .SETLT: return Signed(a, bits) < Signed(b, bits);
		case .SETLE: return Signed(a, bits) <= Signed(b, bits);
		default: Runtime.FatalError("condition of floating-point numbers");
		}
	}

	static uint64 Saturate(int64 value, int bits, bool isSigned)
	{
		let low = isSigned ? -(1L << (bits - 1)) : 0;
		let high = isSigned ? ((1L << (bits - 1)) - 1) : ((1L << bits) - 1);
		return Low((uint64)Math.Clamp(value, low, high), bits);
	}

	static uint64 Shift(int32 opcode, uint64 value, uint64 amount, int bits)
	{
		switch (opcode)
		{
		case X86ISD.VSHLI, X86ISD.VSHL, X86ISD.VSHLV, ISD.SHL: return (amount >= (uint64)bits) ? 0 : Low(value << (int)amount, bits);
		case X86ISD.VSRLI, X86ISD.VSRL, X86ISD.VSRLV, ISD.SRL: return (amount >= (uint64)bits) ? 0 : (value >> (int)amount);
		default: return Low((uint64)(Signed(value, bits) >> (int)Math.Min(amount, (uint64)bits - 1)), bits);
		}
	}

	enum Operation
	{
		case Add, Subtract, Multiply;
	}

	/// All NaNs are alike.
	static uint64 Arithmetic(uint64 a, uint64 b, int bits, Operation operation)
	{
		if (bits == 32)
		{
			let x = BitConverter.Convert<uint32, float>((.)a);
			let y = BitConverter.Convert<uint32, float>((.)b);
			let result = (operation == .Add) ? (x + y) : (operation == .Subtract) ? (x - y) : (x * y);
			return result.IsNaN ? 0x7FC00000 : BitConverter.Convert<float, uint32>(result);
		}
		Runtime.Assert(bits == 64, "only float and double");
		let x = BitConverter.Convert<uint64, double>(a);
		let y = BitConverter.Convert<uint64, double>(b);
		let result = (operation == .Add) ? (x + y) : (operation == .Subtract) ? (x - y) : (x * y);
		return result.IsNaN ? 0x7FF8000000000000 : BitConverter.Convert<double, uint64>(result);
	}

	Span<uint8> Compute(SDValue value, MVT type)
	{
		let node = value.mNode;
		let result = Random(type);
		let bits = type.ScalarBits;
		let count = Math.Max(type.Count, 1);
		// What lies in a lane of 128 bits.
		let laneCount = Math.Max(type.Bits / 128, 1);
		let inLane = count / laneCount;
		Span<uint8> Operand(int index) => Evaluate(node[index]);
		uint64 Element(int operand, int index) => Get(Evaluate(node[operand]), node[operand].SimpleType.ScalarBits, index);
		int Immediate(int index) => (int)node.GetConstantOperand(index);
		int OperandCount(int index) => Math.Max(node[index].SimpleType.Count, 1);
		void Put(int index, uint64 number) => Set(result, bits, index, number);

		switch (node.mOpcode)
		{
		case ISD.UNDEF, ISD.POISON:
		case ISD.CopyFromReg:
			let register = (int)((RegisterSDNode)node[1].mNode).mRegister.mID;
			if (mRegisters.TryGetValue(register, let known))
				return known;
			Fail(node);
		case ISD.Constant, ISD.TargetConstant:
			for (int i < count)
				Put(i, ((ConstantSDNode)node).APIntValue.ZExtValue);
		case ISD.ConstantFP, ISD.TargetConstantFP:
			for (int i < count)
				Put(i, ((ConstantFPSDNode)node).APFValue.mBits.ZExtValue);
		case ISD.FrameIndex, ISD.TargetFrameIndex: Put(0, (.)(cFirstFrameObject + ((FrameIndexSDNode)node).mIndex * 256));
		case ISD.ConstantPool, ISD.TargetConstantPool:
			let entry = (ConstantPoolSDNode)node;
			if (!mConstants.TryGetValue(entry.mValue, var address))
			{
				address = mNextConstant;
				mNextConstant += 64;
				mConstants[entry.mValue] = address;
				WriteConstant(entry.mValue, address);
			}
			Put(0, (.)(address + entry.mOffset));
		case X86ISD.Wrapper, X86ISD.WrapperRIP: return Operand(0);
		case ISD.LOAD:
			let load = (LoadSDNode)node;
			Evaluate(load.Chain);
			let memoryVT = load.mMemoryVT.Simple;
			let bytes = Load(load.BasePtr, SizeOf(memoryVT));
			for (int i < count)
			{
				let number = Get(bytes, memoryVT.ScalarBits, i);
				if (load.ExtensionType == .SExtLoad)
					Put(i, (uint64)Signed(number, memoryVT.ScalarBits));
				else if (load.ExtensionType == .ExtLoad)
					Set(result, memoryVT.ScalarBits, i * (bits / memoryVT.ScalarBits), number);
				else
					Put(i, number);
			}
		case ISD.FREEZE:
			Operand(0).CopyTo(result);
		case ISD.BUILD_VECTOR:
			for (int i < count)
				Put(i, Element(i, 0));
		case ISD.SCALAR_TO_VECTOR: Put(0, Element(0, 0));
		case ISD.BITCAST:
			let source = Operand(0);
			let sourceBits = node[0].SimpleType.ScalarBits;
			if ((bits == 1) || (sourceBits == 1))
			{
				for (int i < type.Bits)
				{
					let bit = (sourceBits == 1) ? source[i] : (uint8)((source[i / 8] >> (i % 8)) & 1);
					if (bits == 1)
						result[i] = bit;
					else
						result[i / 8] = (.)((result[i / 8] & ~(1 << (i % 8))) | ((int)bit << (i % 8)));
				}
			}
			else
				source.CopyTo(result);
		case ISD.VECTOR_SHUFFLE:
			let mask = ((ShuffleVectorSDNode)node).Mask;
			for (int i < count)
			{
				if (mask[i] >= 0)
					Put(i, Element(mask[i] / count, mask[i] % count));
			}
		case ISD.CONCAT_VECTORS:
			for (int i < count)
				Put(i, Element(i / OperandCount(0), i % OperandCount(0)));
		case ISD.INSERT_SUBVECTOR:
			for (int i < count)
				Put(i, Element(0, i));
			for (int i < OperandCount(1))
				Put(Immediate(2) + i, Element(1, i));
		case ISD.EXTRACT_SUBVECTOR:
			for (int i < count)
				Put(i, Element(0, Immediate(1) + i));
		case ISD.INSERT_VECTOR_ELT:
			for (int i < count)
				Put(i, ((uint64)i == Element(2, 0)) ? Element(1, 0) : Element(0, i));
		case ISD.EXTRACT_VECTOR_ELT:
			// The rest of a wider result is undefined.
			let index = Element(1, 0);
			if (index < (uint64)OperandCount(0))
				Set(result, node[0].SimpleType.ScalarBits, 0, Element(0, (int)index));
		case ISD.TokenFactor:
		case ISD.AND, ISD.OR, ISD.XOR, ISD.ADD, ISD.SUB, ISD.MUL, ISD.UMIN, ISD.UMAX, ISD.SMIN, ISD.SMAX, X86ISD.ANDNP, X86ISD.PCMPEQ, X86ISD.PCMPGT,
			X86ISD.PMULUDQ, ISD.MULHU, ISD.MULHS, X86ISD.FAND, X86ISD.FOR, X86ISD.FXOR, X86ISD.FANDN, ISD.PTRADD, X86ISD.KADD:
			for (int i < count)
			{
				let a = Element(0, i);
				let b = Element(1, i);
				uint64 number = 0;
				switch (node.mOpcode)
				{
				case ISD.AND, X86ISD.FAND: number = a & b;
				case ISD.OR, X86ISD.FOR: number = a | b;
				case ISD.XOR, X86ISD.FXOR: number = a ^ b;
				case X86ISD.ANDNP, X86ISD.FANDN: number = ~a & b;
				case ISD.ADD, ISD.PTRADD: number = a &+ b;
				case ISD.SUB: number = a &- b;
				case ISD.MUL: number = a &* b;
				case ISD.UMIN: number = Math.Min(a, b);
				case ISD.UMAX: number = Math.Max(a, b);
				case ISD.SMIN: number = (.)Math.Min(Signed(a, bits), Signed(b, bits));
				case ISD.SMAX: number = (.)Math.Max(Signed(a, bits), Signed(b, bits));
				case X86ISD.PCMPEQ: number = (a == b) ? uint64.MaxValue : 0;
				case X86ISD.PCMPGT: number = (Signed(a, bits) > Signed(b, bits)) ? uint64.MaxValue : 0;
				case X86ISD.PMULUDQ: number = (a & 0xFFFFFFFF) &* (b & 0xFFFFFFFF);
				case ISD.MULHU:
					if (bits > 32)
						Fail(node);
					number = (a &* b) >> bits;
				case ISD.MULHS:
					if (bits > 32)
						Fail(node);
					number = (.)((Signed(a, bits) * Signed(b, bits)) >> bits);
				default: Fail(node);
				}
				Put(i, number);
			}
		case ISD.SHL, ISD.SRL, ISD.SRA, X86ISD.VSHLV, X86ISD.VSRLV, X86ISD.VSRAV:
			for (int i < count)
			{
				let amount = Element(1, i);
				// Too large amounts give anything for the generic nodes.
				if (!((node.mOpcode < ISD.BUILTIN_OP_END) && (amount >= (uint64)bits)))
					Put(i, Shift(node.mOpcode, Element(0, i), amount, bits));
			}
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI, X86ISD.VSHL, X86ISD.VSRL, X86ISD.VSRA:
			let isImmediate = (node.mOpcode == X86ISD.VSHLI) || (node.mOpcode == X86ISD.VSRLI) || (node.mOpcode == X86ISD.VSRAI);
			for (int i < count)
				Put(i, Shift(node.mOpcode, Element(0, i), isImmediate ? (.)Immediate(1) : Get(Operand(1), 64, 0), bits));
		case X86ISD.VPSHL, X86ISD.VPSHA:
			for (int i < count)
			{
				let amount = Signed(Element(1, i) & 0xFF, 8);
				let opcode = (amount >= 0) ? ISD.SHL : (node.mOpcode == X86ISD.VPSHL) ? ISD.SRL : ISD.SRA;
				Put(i, Shift(opcode, Element(0, i), (.)Math.Abs(amount), bits));
			}
		case ISD.ROTL, ISD.ROTR, X86ISD.VROTLI, X86ISD.VROTRI:
			for (int i < count)
			{
				let isImmediate = (node.mOpcode == X86ISD.VROTLI) || (node.mOpcode == X86ISD.VROTRI);
				var amount = (int)((isImmediate ? (uint64)Immediate(1) : Element(1, i)) % (uint64)bits);
				if ((node.mOpcode == ISD.ROTR) || (node.mOpcode == X86ISD.VROTRI))
					amount = (bits - amount) % bits;
				let a = Element(0, i);
				Put(i, (amount == 0) ? a : ((a << amount) | (a >> (bits - amount))));
			}
		case X86ISD.VSHLD, X86ISD.VSHRD, ISD.FSHL, ISD.FSHR:
			for (int i < count)
			{
				let isLeft = (node.mOpcode == X86ISD.VSHLD) || (node.mOpcode == ISD.FSHL);
				let amount = (int)(Element(2, node[2].SimpleType.IsVector ? i : 0) % (uint64)bits);
				// ISD.FSHR has the high half first, VSHRD the low one.
				let isSwapped = node.mOpcode == X86ISD.VSHRD;
				let high = Element(isSwapped ? 1 : 0, i);
				let low = Element(isSwapped ? 0 : 1, i);
				let left = isLeft ? amount : (bits - amount);
				Put(i, (left == 0) ? high : (left == bits) ? low : ((high << left) | (low >> (bits - left))));
			}
		case ISD.VSELECT, ISD.SELECT:
			let conditionBits = node[0].SimpleType.ScalarBits;
			for (int i < count)
				Put(i, Element(((Element(0, node[0].SimpleType.IsVector ? i : 0) >> (conditionBits - 1)) != 0) ? 1 : 2, i));
		case X86ISD.BLENDV:
			for (int i < count)
				Put(i, Element(((Element(0, i) >> (bits - 1)) != 0) ? 1 : 2, i));
		case ISD.SETCC:
			if (node[0].SimpleType.IsFloatingPoint)
			{
				Fail(node);
				return result;
			}
			for (int i < count)
				Put(i, Compare(((CondCodeSDNode)node[2].mNode).mCondition, Element(0, i), Element(1, i), node[0].SimpleType.ScalarBits) ? uint64.MaxValue : 0);
		case ISD.TRUNCATE, ISD.ZERO_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG:
			for (int i < count)
				Put(i, Element(0, i));
		case ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_VECTOR_INREG:
			for (int i < count)
				Put(i, (uint64)Signed(Element(0, i), node[0].SimpleType.ScalarBits));
		case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG:
			let sourceBits = node[0].SimpleType.ScalarBits;
			for (int i < count)
				Put(i, (Get(result, bits, i) & ~Low(uint64.MaxValue, sourceBits)) | Element(0, i));
		case ISD.FADD, ISD.FSUB, ISD.FMUL, X86ISD.ADDSUB:
			for (int i < count)
			{
				let isAddition = (node.mOpcode == ISD.FADD) || ((node.mOpcode == X86ISD.ADDSUB) && ((i & 1) != 0));
				Put(i, Arithmetic(Element(0, i), Element(1, i), bits, (node.mOpcode == ISD.FMUL) ? .Multiply : isAddition ? .Add : .Subtract));
			}
		case X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB:
			for (int i < count)
			{
				let at = i % inLane;
				let operand = (at >= inLane / 2) ? 1 : 0;
				let from = i - at + 2 * (at % (inLane / 2));
				let a = Element(operand, from);
				let b = Element(operand, from + 1);
				switch (node.mOpcode)
				{
				case X86ISD.HADD: Put(i, a &+ b);
				case X86ISD.HSUB: Put(i, a &- b);
				default: Put(i, Arithmetic(a, b, bits, (node.mOpcode == X86ISD.FHADD) ? .Add : .Subtract));
				}
			}
		case ISD.FP_TO_SINT:
			if ((bits != 32) || (node[0].SimpleType.ScalarBits != 32))
				Fail(node);
			for (int i < count)
			{
				// What does not fit becomes the smallest integer, as in cvttps2dq. Shifts by 31 rely on that.
				let number = BitConverter.Convert<uint32, float>((.)Element(0, i));
				Put(i, ((number >= -2147483648.0f) && (number < 2147483648.0f)) ? (uint64)(int64)number : 0x80000000);
			}
		case X86ISD.VTRUNC:
			for (int i < count)
				Put(i, (i < OperandCount(0)) ? Element(0, i) : 0);
		case X86ISD.PSHUFD, X86ISD.PSHUFLW, X86ISD.PSHUFHW:
			let start = (node.mOpcode == X86ISD.PSHUFHW) ? 4 : 0;
			for (int i < count)
			{
				let at = i % inLane;
				let isMoved = (at >= start) && (at < start + 4);
				Put(i, Element(0, isMoved ? (i - at + start + ((Immediate(1) >> (2 * (at - start))) & 3)) : i));
			}
		case X86ISD.VPERMILPI:
			for (int i < count)
			{
				let at = i % inLane;
				Put(i, Element(0, i - at + ((bits == 32) ? ((Immediate(1) >> (2 * at)) & 3) : ((Immediate(1) >> i) & 1))));
			}
		case X86ISD.VPERMILPV:
			for (int i < count)
				Put(i, Element(0, i - (i % inLane) + (int)((bits == 32) ? (Element(1, i) & 3) : ((Element(1, i) >> 1) & 1))));
		case X86ISD.VPERMIL2:
			for (int i < count)
			{
				let selector = (int)Element(2, i);
				let isZero = ((Immediate(3) & 2) != 0) && (((selector >> 3) & 1) != (Immediate(3) & 1));
				let from = (bits == 32) ? (selector & 3) : ((selector >> 1) & 1);
				Put(i, isZero ? 0 : Element((selector >> 2) & 1, i - (i % inLane) + from));
			}
		case X86ISD.VPPERM:
			for (int i < count)
			{
				let selector = (int)Element(2, i);
				// The other operations on the byte are not used here, but an undefined selector may ask for them.
				if (((selector >> 5) == 0) || ((selector >> 5) == 4))
					Put(i, ((selector >> 5) == 4) ? 0 : Element((selector >> 4) & 1, selector & 15));
			}
		case X86ISD.SHUFP:
			for (int i < count)
			{
				let at = i % inLane;
				let from = (bits == 32) ? ((Immediate(2) >> (2 * at)) & 3) : ((Immediate(2) >> i) & 1);
				Put(i, Element((at >= inLane / 2) ? 1 : 0, i - at + from));
			}
		case X86ISD.BLENDI:
			for (int i < count)
				Put(i, Element((Immediate(2) >> (i % 8)) & 1, i));
		case X86ISD.UNPCKL, X86ISD.UNPCKH:
			for (int i < count)
			{
				let at = i % inLane;
				Put(i, Element(at & 1, i - at + (at / 2) + ((node.mOpcode == X86ISD.UNPCKH) ? (inLane / 2) : 0)));
			}
		case X86ISD.PALIGNR:
			for (int i < count)
			{
				let from = (i % 16) + Immediate(2);
				Put(i, (from >= 32) ? 0 : Element((from >= 16) ? 0 : 1, i - (i % 16) + (from % 16)));
			}
		case X86ISD.VALIGN:
			for (int i < count)
			{
				let from = i + (Immediate(2) % count);
				Put(i, Element((from >= count) ? 0 : 1, from % count));
			}
		case X86ISD.VSHLDQ, X86ISD.VSRLDQ:
			for (int i < count)
			{
				let from = (i % 16) + ((node.mOpcode == X86ISD.VSHLDQ) ? -Immediate(1) : Immediate(1));
				Put(i, ((uint)from < 16) ? Element(0, i - (i % 16) + from) : 0);
			}
		case X86ISD.INSERTPS:
			for (int i < 4)
			{
				if (((Immediate(2) >> i) & 1) != 0)
					Put(i, 0);
				else
					Put(i, (i == ((Immediate(2) >> 4) & 3)) ? Element(1, (Immediate(2) >> 6) & 3) : Element(0, i));
			}
		case X86ISD.MOVSS, X86ISD.MOVSD, X86ISD.MOVSH:
			for (int i < count)
				Put(i, Element((i == 0) ? 1 : 0, i));
		case X86ISD.MOVLHPS:
			for (int i < count)
				Put(i, (i < count / 2) ? Element(0, i) : Element(1, i - count / 2));
		case X86ISD.MOVHLPS:
			for (int i < count)
				Put(i, (i < count / 2) ? Element(1, i + count / 2) : Element(0, i));
		case X86ISD.MOVDDUP, X86ISD.MOVSLDUP:
			for (int i < count)
				Put(i, Element(0, i & ~1));
		case X86ISD.MOVSHDUP:
			for (int i < count)
				Put(i, Element(0, i | 1));
		case X86ISD.PSHUFB:
			for (int i < count)
				Put(i, ((Element(1, i) & 0x80) != 0) ? 0 : Element(0, i - (i % 16) + (int)(Element(1, i) & 15)));
		case X86ISD.PACKSS, X86ISD.PACKUS:
			let sourceBits = node[0].SimpleType.ScalarBits;
			for (int i < count)
			{
				let at = i % inLane;
				let from = (i - at) / 2 + (at % (inLane / 2));
				Put(i, Saturate(Signed(Element((at >= inLane / 2) ? 1 : 0, from), sourceBits), bits, node.mOpcode == X86ISD.PACKSS));
			}
		case X86ISD.PEXTRB, X86ISD.PEXTRW: Put(0, Element(0, Immediate(1)));
		case X86ISD.PINSRB, X86ISD.PINSRW:
			for (int i < count)
				Put(i, (i == Immediate(2)) ? Element(1, 0) : Element(0, i));
		case X86ISD.VPERM2X128:
			for (int i < count)
			{
				let control = (Immediate(2) >> ((i >= count / 2) ? 4 : 0)) & 15;
				let from = ((control & 1) * count / 2) + (i % (count / 2));
				Put(i, ((control & 8) != 0) ? 0 : Element((control >> 1) & 1, from));
			}
		case X86ISD.SHUF128:
			for (int i < count)
			{
				let lane = i / inLane;
				let fromLane = (laneCount == 4) ? ((Immediate(2) >> (2 * lane)) & 3) : ((Immediate(2) >> lane) & 1);
				Put(i, Element((lane >= laneCount / 2) ? 1 : 0, fromLane * inLane + (i % inLane)));
			}
		case X86ISD.VPERMI:
			for (int i < count)
				Put(i, Element(0, (i & ~3) + ((Immediate(1) >> (2 * (i & 3))) & 3)));
		case X86ISD.VPERMV:
			for (int i < count)
				Put(i, Element(1, (int)Element(0, i) & (count - 1)));
		case X86ISD.VPERMV3:
			for (int i < count)
			{
				let from = (int)Element(1, i) & (2 * count - 1);
				Put(i, Element((from >= count) ? 2 : 0, from % count));
			}
		case X86ISD.VBROADCAST:
			for (int i < count)
				Put(i, Element(0, 0));
		case X86ISD.VBROADCAST_LOAD, X86ISD.SUBV_BROADCAST_LOAD, X86ISD.VZEXT_LOAD:
			let memory = (MemSDNode)node;
			Evaluate(memory.Chain);
			let size = SizeOf(memory.mMemoryVT.Simple);
			let bytes = Load(memory.BasePtr, size);
			for (int i < result.Length)
				result[i] = ((node.mOpcode == X86ISD.VZEXT_LOAD) && (i >= size)) ? 0 : bytes[i % size];
		case X86ISD.VZEXT_MOVL:
			for (int i < count)
				Put(i, (i == 0) ? Element(0, 0) : 0);
		case X86ISD.EXPAND:
			int next = 0;
			for (int i < count)
				Put(i, (Element(2, i) != 0) ? Element(0, next++) : Element(1, i));
		case X86ISD.COMPRESS, ISD.VECTOR_COMPRESS:
			// The generic node has the mask before the other vector.
			let maskIndex = (node.mOpcode == X86ISD.COMPRESS) ? 2 : 1;
			int next = 0;
			for (int i < count)
			{
				if (Element(maskIndex, i) != 0)
					Put(next++, Element(0, i));
			}
			for (int i = next; i < count; i++)
				Put(i, Element(3 - maskIndex, i));
		case X86ISD.EXTRQI:
			let length = ((Immediate(1) & 63) == 0) ? 64 : (Immediate(1) & 63);
			Set(result, 64, 0, Low(Get(Operand(0), 64, 0) >> (Immediate(2) & 63), length));
		case X86ISD.INSERTQI:
			let length = ((Immediate(2) & 63) == 0) ? 64 : (Immediate(2) & 63);
			let index = Immediate(3) & 63;
			let field = Low(uint64.MaxValue, length) << index;
			Set(result, 64, 0, (Get(Operand(0), 64, 0) & ~field) | ((Get(Operand(1), 64, 0) << index) & field));
		case X86ISD.KSHIFTL, X86ISD.KSHIFTR:
			for (int i < count)
			{
				let from = i + ((node.mOpcode == X86ISD.KSHIFTL) ? -Immediate(1) : Immediate(1));
				Put(i, ((uint)from < (uint)count) ? Element(0, from) : 0);
			}
		case X86ISD.VPMADDWD:
			for (int i < count)
			{
				let sum = Signed(Element(0, 2 * i), 16) * Signed(Element(1, 2 * i), 16) + Signed(Element(0, 2 * i + 1), 16) * Signed(Element(1, 2 * i + 1), 16);
				Put(i, (uint64)sum);
			}
		case X86ISD.VPMADDUBSW:
			for (int i < count)
			{
				let sum = (int64)Element(0, 2 * i) * Signed(Element(1, 2 * i), 8) + (int64)Element(0, 2 * i + 1) * Signed(Element(1, 2 * i + 1), 8);
				Put(i, Saturate(sum, 16, true));
			}
		case X86ISD.GF2P8AFFINEQB:
			for (int i < count)
			{
				let matrix = Get(Operand(1), 64, i / 8);
				uint64 number = 0;
				for (int bit < 8)
				{
					let row = (matrix >> (8 * (7 - bit))) & Element(0, i);
					number |= (uint64)(APInt(64, row).PopCount() & 1) << bit;
				}
				Put(i, number ^ (uint64)(Immediate(2) & 0xFF));
			}
		default: Fail(node);
		}
		return result;
	}
}
