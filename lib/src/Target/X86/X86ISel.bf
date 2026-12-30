// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp and parts of X86ISelLowering.cpp.
// Unlike upstream's selectors this one handles every type itself, by splitting values into parts that fit registers.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// What a register of a value holds.
///
/// Integers up to 64 bits have one part, wider ones a part per 64 bits, the lowest first. Bits beyond the width of a
/// type are arbitrary. half and bfloat are kept in 16-bit registers, x86_fp80 and fp128 in two 64-bit registers.
/// Vectors, arrays and structs have the parts of their elements.
enum PartKind : uint8
{
	case I8, I16, I32, I64, F32, F64;

	public int Size
	{
		get
		{
			switch (this)
			{
			case .I8: return 1;
			case .I16: return 2;
			case .I32, .F32: return 4;
			case .I64, .F64: return 8;
			}
		}
	}

	public int Bits => Size * 8;
	public bool IsFloat => this >= .F32;
	/// The integer of the same size.
	public PartKind AsInt => (this == .F32) ? PartKind.I32 : ((this == .F64) ? PartKind.I64 : this);

	public uint16 RegClass
	{
		get
		{
			switch (this)
			{
			case .I8: return X86RegClass.GR8;
			case .I16: return X86RegClass.GR16;
			case .I32: return X86RegClass.GR32;
			case .I64: return X86RegClass.GR64;
			case .F32: return X86RegClass.FR32;
			case .F64: return X86RegClass.FR64;
			}
		}
	}

	public static PartKind ForBits(int bits) => (bits <= 8) ? PartKind.I8 : ((bits <= 16) ? PartKind.I16 : ((bits <= 32) ? PartKind.I32 : PartKind.I64));
}

/// base + index * scale + displacement, where the base may also be an object of the frame, and the displacement may
/// contain the address of a global.
struct X86Address
{
	public const int cNoFrame = int.MinValue;

	public Register mBase;
	/// cNoFrame if the base is a register.
	public int mFrameIndex = cNoFrame;
	public Register mIndex;
	public int mScale = 1;
	public int64 mDisp;
	/// A GlobalValue, a String or null.
	public Object mSymbol;
	public uint16 mFlags;
	public MCRegister mSegment;

	public this()
	{
		this = default;
		mFrameIndex = cNoFrame;
		mScale = 1;
	}

	public static X86Address FromRegister(Register register, int64 offset = 0)
	{
		X86Address address = .();
		address.mBase = register;
		address.mDisp = offset;
		return address;
	}

	public static X86Address FromFrame(int index, int64 offset = 0)
	{
		X86Address address = .();
		address.mFrameIndex = index;
		address.mDisp = offset;
		return address;
	}

	public X86Address Offset(int64 offset)
	{
		X86Address address = this;
		address.mDisp += offset;
		return address;
	}

	public bool IsRIPRelative => mBase == X86.RIP;
}

enum IntOp
{
	case Add, Or, Adc, Sbb, And, Sub, Xor, Cmp;

	const uint16[8][4] cRegister = .(
		.(X86.ADD8rr, X86.ADD16rr, X86.ADD32rr, X86.ADD64rr), .(X86.OR8rr, X86.OR16rr, X86.OR32rr, X86.OR64rr),
		.(X86.ADC8rr, X86.ADC16rr, X86.ADC32rr, X86.ADC64rr), .(X86.SBB8rr, X86.SBB16rr, X86.SBB32rr, X86.SBB64rr),
		.(X86.AND8rr, X86.AND16rr, X86.AND32rr, X86.AND64rr), .(X86.SUB8rr, X86.SUB16rr, X86.SUB32rr, X86.SUB64rr),
		.(X86.XOR8rr, X86.XOR16rr, X86.XOR32rr, X86.XOR64rr), .(X86.CMP8rr, X86.CMP16rr, X86.CMP32rr, X86.CMP64rr));
	const uint16[8][4] cImmediate = .(
		.(X86.ADD8ri, X86.ADD16ri, X86.ADD32ri, X86.ADD64ri32), .(X86.OR8ri, X86.OR16ri, X86.OR32ri, X86.OR64ri32),
		.(X86.ADC8ri, X86.ADC16ri, X86.ADC32ri, X86.ADC64ri32), .(X86.SBB8ri, X86.SBB16ri, X86.SBB32ri, X86.SBB64ri32),
		.(X86.AND8ri, X86.AND16ri, X86.AND32ri, X86.AND64ri32), .(X86.SUB8ri, X86.SUB16ri, X86.SUB32ri, X86.SUB64ri32),
		.(X86.XOR8ri, X86.XOR16ri, X86.XOR32ri, X86.XOR64ri32), .(X86.CMP8ri, X86.CMP16ri, X86.CMP32ri, X86.CMP64ri32));
	const uint16[8][4] cShortImmediate = .(
		.(X86.ADD8ri, X86.ADD16ri8, X86.ADD32ri8, X86.ADD64ri8), .(X86.OR8ri, X86.OR16ri8, X86.OR32ri8, X86.OR64ri8),
		.(X86.ADC8ri, X86.ADC16ri8, X86.ADC32ri8, X86.ADC64ri8), .(X86.SBB8ri, X86.SBB16ri8, X86.SBB32ri8, X86.SBB64ri8),
		.(X86.AND8ri, X86.AND16ri8, X86.AND32ri8, X86.AND64ri8), .(X86.SUB8ri, X86.SUB16ri8, X86.SUB32ri8, X86.SUB64ri8),
		.(X86.XOR8ri, X86.XOR16ri8, X86.XOR32ri8, X86.XOR64ri8), .(X86.CMP8ri, X86.CMP16ri8, X86.CMP32ri8, X86.CMP64ri8));

	public int WithRegister(PartKind kind) => cRegister[(int)this][(int)kind];
	public int WithImmediate(PartKind kind, int64 value) =>
		MathExtras.IsIntN(8, value) ? cShortImmediate[(int)this][(int)kind] : cImmediate[(int)this][(int)kind];
}

enum ShiftOp
{
	case Shl, Shr, Sar, Rol, Ror;

	const uint16[5][4] cByCL = .(.(X86.SHL8rCL, X86.SHL16rCL, X86.SHL32rCL, X86.SHL64rCL), .(X86.SHR8rCL, X86.SHR16rCL, X86.SHR32rCL, X86.SHR64rCL),
		.(X86.SAR8rCL, X86.SAR16rCL, X86.SAR32rCL, X86.SAR64rCL), .(X86.ROL8rCL, X86.ROL16rCL, X86.ROL32rCL, X86.ROL64rCL),
		.(X86.ROR8rCL, X86.ROR16rCL, X86.ROR32rCL, X86.ROR64rCL));
	const uint16[5][4] cByImmediate = .(.(X86.SHL8ri, X86.SHL16ri, X86.SHL32ri, X86.SHL64ri), .(X86.SHR8ri, X86.SHR16ri, X86.SHR32ri, X86.SHR64ri),
		.(X86.SAR8ri, X86.SAR16ri, X86.SAR32ri, X86.SAR64ri), .(X86.ROL8ri, X86.ROL16ri, X86.ROL32ri, X86.ROL64ri),
		.(X86.ROR8ri, X86.ROR16ri, X86.ROR32ri, X86.ROR64ri));

	public int WithCL(PartKind kind) => cByCL[(int)this][(int)kind];
	public int WithImmediate(PartKind kind) => cByImmediate[(int)this][(int)kind];
}

/// Translates a function to machine code with virtual registers.
class X86ISel
{
	readonly MachineFunction mFunc;
	readonly IRFunction mSource;
	readonly DataLayout mLayout;
	readonly Context mContext;
	readonly AsmPrinter mPrinter;
	readonly MCRegisterInfo mRegisterInfo;
	/// Where instructions are added.
	MachineBasicBlock mBlock;
	Dictionary<BasicBlock, MachineBasicBlock> mBlocks = new .() ~ delete _;
	/// Parts of the values that were computed so far. The registers live in mFunc.mAlloc.
	Dictionary<Value, Span<Register>> mValues = new .() ~ delete _;
	/// Where predecessors put the values of a phi.
	Dictionary<PHINode, Span<Register>> mIncoming = new .() ~ delete _;
	/// Frame objects of allocas with a fixed size.
	Dictionary<Value, int> mStaticAllocas = new .() ~ delete _;
	Dictionary<IRType, List<PartKind>> mKinds = new .() ~ DeleteDictionaryAndValues!(_);
	/// Address for a return value that does not fit into registers.
	Register mReturnAddress;
	/// The first error, if the function contains something that is not supported yet.
	String mError ~ delete _;

	this(MachineFunction func, Module module, AsmPrinter printer)
	{
		mFunc = func;
		mSource = func.mSource;
		mLayout = module.mDataLayout;
		mContext = module.mContext;
		mPrinter = printer;
		mRegisterInfo = func.mRegisterInfo;
	}

	public static Result<void> Run(MachineFunction func, Module module, AsmPrinter printer, String error)
	{
		let selector = scope X86ISel(func, module, printer);
		selector.SelectFunction();
		if (selector.mError == null)
			return .Ok;
		error.Append(selector.mError);
		return .Err;
	}

	/// Stands for a value that could not be computed, so that the caller can go on until it notices the error.
	Span<Register> UndefParts(IRType type)
	{
		if (type.IsVoid)
			return .();
		let kinds = GetKinds(type);
		let parts = Allocate(kinds.Count);
		for (int i < parts.Length)
			parts[i] = EmitUndef(kinds[i]);
		return parts;
	}

	void Unsupported(StringView what)
	{
		if (mError == null)
			mError = new $"in function {mSource.Name}: {what} not supported yet";
	}

	// Registers and types

	Register NewRegister(PartKind kind) => mFunc.CreateVirtual(mRegisterInfo.GetRegClass(kind.RegClass));
	Register NewRegister(uint16 regClass) => mFunc.CreateVirtual(mRegisterInfo.GetRegClass(regClass));

	PartKind KindOf(Register register)
	{
		switch (mFunc.GetClass(register).mID)
		{
		case X86RegClass.GR8: return .I8;
		case X86RegClass.GR16: return .I16;
		case X86RegClass.GR32: return .I32;
		case X86RegClass.GR64: return .I64;
		case X86RegClass.FR32: return .F32;
		case X86RegClass.FR64: return .F64;
		default: Runtime.FatalError("not a part");
		}
	}

	Span<Register> Allocate(int count)
	{
		if (count == 0)
			return .();
		return .(new:(mFunc.mAlloc) Register[count]*, count);
	}

	/// The kinds of all parts of a type.
	List<PartKind> GetKinds(IRType type)
	{
		if (mKinds.TryGetValue(type, let known))
			return known;
		let kinds = new List<PartKind>();
		AppendKinds(type, kinds);
		mKinds[type] = kinds;
		return kinds;
	}

	void AppendKinds(IRType type, List<PartKind> kinds)
	{
		switch (type.mKind)
		{
		case .Void, .Label, .Metadata, .Token:
		case .Integer:
			if (type.BitWidth <= 64)
				kinds.Add(.ForBits(type.BitWidth));
			else
			{
				for (int i < (type.BitWidth + 63) / 64)
					kinds.Add(.I64);
			}
		case .Pointer: kinds.Add(.I64);
		case .Half, .BFloat: kinds.Add(.I16);
		case .Float: kinds.Add(.F32);
		case .Double: kinds.Add(.F64);
		case .X86FP80, .FP128:
			kinds.Add(.I64);
			kinds.Add(.I64);
		case .Struct:
			for (let element in type.mContained)
				AppendKinds(element, kinds);
		case .Array, .FixedVector:
			if (type.NumElements > 65536)
			{
				Unsupported("values with more than 65536 elements are");
				return;
			}
			for (int i < (int)type.NumElements)
				AppendKinds(type.ElementType, kinds);
		default:
			Unsupported(scope $"values of type {type} are");
		}
	}

	int NumParts(IRType type) => GetKinds(type).Count;

	/// The number of bits of a scalar.
	int BitsOf(IRType type) => (int)mLayout.SizeInBits(type);

	// Emission

	MachineInstr Emit(int opcode) => mFunc.Build(mBlock, null, opcode);

	/// An instruction whose only definition is the first operand.
	Register EmitDef(int opcode, PartKind kind, out MachineInstr inst)
	{
		let register = NewRegister(kind);
		inst = Emit(opcode).Def(register);
		return register;
	}

	Register Copy(Register source)
	{
		let register = mFunc.CreateVirtual(mFunc.GetClass(source));
		Emit(X86.COPY).Def(register).Use(source);
		return register;
	}

	void CopyTo(Register dest, Register source) => Emit(X86.COPY).Def(dest).Use(source);

	Register CopyFromPhysical(MCRegister source, PartKind kind)
	{
		let register = NewRegister(kind);
		Emit(X86.COPY).Def(register).Use(source);
		return register;
	}

	/// The low part of an integer register.
	Register Truncate(Register source, PartKind kind)
	{
		if (KindOf(source) == kind)
			return source;
		let register = NewRegister(kind);
		Emit(X86.COPY).Def(register).Use(source, (kind == .I8) ? X86.sub_8bit : ((kind == .I16) ? X86.sub_16bit : X86.sub_32bit));
		return register;
	}

	/// An instruction with the same register as first source and destination.
	Register EmitTied(int opcode, Register a, Register b)
	{
		let register = Copy(a);
		Emit(opcode).Def(register).Use(register).Use(b);
		return register;
	}

	Register EmitTied(int opcode, Register a)
	{
		let register = Copy(a);
		Emit(opcode).Def(register).Use(register);
		return register;
	}

	Register EmitTiedImm(int opcode, Register a, int64 value)
	{
		let register = Copy(a);
		Emit(opcode).Def(register).Use(register).Imm(value);
		return register;
	}

	Register EmitUnary(int opcode, PartKind kind, Register source)
	{
		let register = NewRegister(kind);
		Emit(opcode).Def(register).Use(source);
		return register;
	}

	Register EmitInt(IntOp op, Register a, Register b) => EmitTied(op.WithRegister(KindOf(a)), a, b);

	/// The immediate must fit into 32 bits with sign, or into the width of the register.
	Register EmitInt(IntOp op, Register a, int64 value)
	{
		let kind = KindOf(a);
		let normalized = Normalize(value, kind);
		return EmitTiedImm(op.WithImmediate(kind, normalized), a, normalized);
	}

	/// Sign extends an immediate from the width of a register.
	static int64 Normalize(int64 value, PartKind kind)
	{
		switch (kind)
		{
		case .I8: return (int8)(value & 0xFF);
		case .I16: return (int16)(value & 0xFFFF);
		case .I32: return (int32)(value & 0xFFFFFFFF);
		default: return value;
		}
	}

	void EmitCompare(Register a, Register b) => Emit(IntOp.Cmp.WithRegister(KindOf(a))).Use(a).Use(b);

	void EmitCompare(Register a, int64 value)
	{
		let kind = KindOf(a);
		let normalized = Normalize(value, kind);
		if (normalized == 0)
			EmitTest(a);
		else
			Emit(IntOp.Cmp.WithImmediate(kind, normalized)).Use(a).Imm(normalized);
	}

	void EmitTest(Register a)
	{
		const uint16[4] cTest = .(X86.TEST8rr, X86.TEST16rr, X86.TEST32rr, X86.TEST64rr);
		Emit(cTest[(int)KindOf(a)]).Use(a).Use(a);
	}

	Register EmitShift(ShiftOp op, Register a, int amount)
	{
		if (amount == 0)
			return a;
		return EmitTiedImm(op.WithImmediate(KindOf(a)), a, amount);
	}

	/// The amount is an 8-bit register, and only its low 5 or 6 bits count.
	Register EmitShift(ShiftOp op, Register a, Register amount)
	{
		let register = Copy(a);
		CopyTo((MCRegister)X86.CL, amount);
		Emit(op.WithCL(KindOf(a))).Def(register).Use(register);
		return register;
	}

	Register EmitSetCC(int condition)
	{
		let register = NewRegister(PartKind.I8);
		Emit(X86.SETCCr).Def(register).Imm(condition);
		return register;
	}

	/// whenTrue if the condition holds, else whenFalse. Works for all kinds and does not change the flags.
	Register EmitConditionalMove(int condition, Register whenTrue, Register whenFalse)
	{
		let kind = KindOf(whenTrue);
		if (kind.IsFloat)
			return FromInt(EmitConditionalMove(condition, ToInt(whenTrue), ToInt(whenFalse)), kind);
		if (kind < .I32)
			return Truncate(EmitConditionalMove(condition, AnyExtend(whenTrue, .I32), AnyExtend(whenFalse, .I32)), kind);
		let register = Copy(whenFalse);
		Emit((kind == .I32) ? X86.CMOV32rr : X86.CMOV64rr).Def(register).Use(register).Use(whenTrue).Imm(condition);
		return register;
	}

	/// Moves a floating point part to an integer register.
	Register ToInt(Register source)
	{
		switch (KindOf(source))
		{
		case .F32: return EmitUnary(X86.MOVSS2DIrr, .I32, source);
		case .F64: return EmitUnary(X86.MOVSDto64rr, .I64, source);
		default: return source;
		}
	}

	Register FromInt(Register source, PartKind kind)
	{
		switch (kind)
		{
		case .F32: return EmitUnary(X86.MOVDI2SSrr, .F32, source);
		case .F64: return EmitUnary(X86.MOV64toSDrr, .F64, source);
		default: return source;
		}
	}

	// Constants

	/// Must not be used where the flags are needed.
	Register EmitConstant(int64 value, PartKind kind)
	{
		if (kind.IsFloat)
			return FromInt(EmitConstant(value, kind.AsInt), kind);
		let normalized = Normalize(value, kind);
		if ((normalized == 0) && (kind != .I64))
		{
			let zero = NewRegister(PartKind.I32);
			Emit(X86.MOV32r0).Def(zero);
			return Truncate(zero, kind);
		}
		let register = NewRegister(kind);
		switch (kind)
		{
		case .I8: Emit(X86.MOV8ri).Def(register).Imm(normalized);
		case .I16: Emit(X86.MOV16ri).Def(register).Imm(normalized);
		case .I32: Emit(X86.MOV32ri).Def(register).Imm(normalized);
		default:
			if (MathExtras.IsUIntN(32, (.)normalized))
				DefineLow32(Emit(X86.MOV32ri), register).Imm(normalized);
			else if (MathExtras.IsIntN(32, normalized))
				Emit(X86.MOV64ri32).Def(register).Imm(normalized);
			else
				Emit(X86.MOV64ri).Def(register).Imm(normalized);
		}
		return register;
	}

	/// Lets a 32-bit instruction define a 64-bit register; the upper half becomes zero.
	static MachineInstr DefineLow32(MachineInstr inst, Register register) =>
		inst.Def(register, .Define, X86.sub_32bit);

	Register EmitUndef(PartKind kind)
	{
		let register = NewRegister(kind);
		Emit(X86.IMPLICIT_DEF).Def(register);
		return register;
	}

	void AppendConstant(Constant constant, List<Register> parts)
	{
		let type = constant.mType;
		if (constant is UndefValue)
		{
			for (let kind in GetKinds(type))
				parts.Add(EmitUndef(kind));
			return;
		}
		if (constant.IsNullValue)
		{
			for (let kind in GetKinds(type))
				parts.Add(EmitConstant(0, kind));
			return;
		}
		void AppendBits(APInt bits)
		{
			let kinds = GetKinds(type);
			for (int i < kinds.Count)
				parts.Add(EmitConstant((i < bits.WordCount) ? (int64)bits.GetWord(i) : 0, kinds[i]));
		}
		if (let number = constant as ConstantInt)
		{
			AppendBits(number.mValue);
			return;
		}
		if (let number = constant as ConstantFP)
		{
			AppendBits(number.mValue.mBits);
			return;
		}
		if ((constant is ConstantAggregate) || (constant is ConstantString) || (constant is ConstantSplat) || (constant is ConstantAggregateZero))
		{
			let count = type.IsStruct ? type.mContained.Count : (int)type.NumElements;
			for (int i < count)
			{
				let element = (constant is ConstantSplat) ? ((ConstantSplat)constant).Element : constant.GetElement(i);
				AppendConstant(element, parts);
			}
			return;
		}
		if (constant is GlobalValue)
		{
			parts.Add(EmitAddress(GetAddress(constant)));
			return;
		}
		if (let wrapper = constant as GlobalWrapper)
		{
			parts.Add(EmitAddress(GetAddress(wrapper.GetOperand(0))));
			return;
		}
		if (let address = constant as BlockAddress)
		{
			let register = NewRegister(PartKind.I64);
			Emit(X86.LEA64r).Def(register).Use((MCRegister)X86.RIP).Imm(1).Use(.(0)).Add(.Symbol(mPrinter.GetBlockAddressSymbol(address.Block))).Use(.(0));
			parts.Add(register);
			return;
		}
		if (let expr = constant as ConstantExpr)
		{
			let result = SelectOperator(expr, expr.mOpcode, expr.mFlags);
			if (!result.IsEmpty)
			{
				parts.AddRange(result);
				return;
			}
		}
		Unsupported(scope $"the constant {constant} is");
		for (let kind in GetKinds(type))
			parts.Add(EmitUndef(kind));
	}

	/// The registers of a value. Constants are created anew each time, so this may change the flags.
	Span<Register> GetParts(Value value)
	{
		if (mValues.TryGetValue(value, let known))
			return known;
		if (let constant = value as Constant)
		{
			let parts = scope List<Register>();
			AppendConstant(constant, parts);
			let result = Allocate(parts.Count);
			for (int i < parts.Count)
				result[i] = parts[i];
			return result;
		}
		if (mStaticAllocas.TryGetValue(value, let frameIndex))
		{
			let result = Allocate(1);
			result[0] = EmitAddress(.FromFrame(frameIndex));
			return result;
		}
		// Only undefined values and errors get here, for example uses in blocks that cannot be reached.
		if (mError == null)
			Unsupported(scope $"the value {value} is");
		let kinds = GetKinds(value.mType);
		let result = Allocate(kinds.Count);
		for (int i < kinds.Count)
			result[i] = EmitUndef(kinds[i]);
		return result;
	}

	Register GetPart(Value value) => GetParts(value)[0];

	Span<Register> Single(Register register)
	{
		let result = Allocate(1);
		result[0] = register;
		return result;
	}

	Span<Register> Pair(Register first, Register second)
	{
		let result = Allocate(2);
		result[0] = first;
		result[1] = second;
		return result;
	}

	/// The bits of a constant scalar with up to 64 bits, as an immediate operand.
	bool GetImmediate(Value value, out int64 immediate)
	{
		immediate = 0;
		if (let number = value as ConstantInt)
		{
			if (number.mValue.Width > 64)
				return false;
			immediate = number.SExtValue;
			return MathExtras.IsIntN(32, immediate);
		}
		return value is ConstantPointerNull;
	}

	// Integers of any width

	/// Makes the bits of a part above a width zero, or copies of the highest bit below it.
	Register Clean(Register part, int bits, bool isSigned)
	{
		let kind = KindOf(part);
		if (bits >= kind.Bits)
			return part;
		if (isSigned)
			return EmitShift(.Sar, EmitShift(.Shl, part, kind.Bits - bits), kind.Bits - bits);
		if (kind != .I64)
			return EmitInt(.And, part, ((int64)1 << bits) - 1);
		if (bits > 32)
			return EmitShift(.Shr, EmitShift(.Shl, part, 64 - bits), 64 - bits);
		var low = Truncate(part, .I32);
		if (bits < 32)
			low = EmitInt(.And, low, ((int64)1 << bits) - 1);
		return ZeroExtend32(low);
	}

	Register ZeroExtend32(Register source)
	{
		let register = NewRegister(PartKind.I64);
		DefineLow32(Emit(X86.MOV32rr), register).Use(source);
		return register;
	}

	/// Widens a part all of whose bits count.
	Register Extend(Register source, PartKind kind, bool isSigned)
	{
		let from = KindOf(source);
		if (from >= kind)
			return Truncate(source, kind);
		if (kind == .I16)
			return Truncate(Extend(source, .I32, isSigned), .I16);
		if (isSigned)
		{
			if (kind == .I32)
				return EmitUnary((from == .I8) ? X86.MOVSX32rr8 : X86.MOVSX32rr16, .I32, source);
			return EmitUnary((from == .I8) ? X86.MOVSX64rr8 : ((from == .I16) ? X86.MOVSX64rr16 : X86.MOVSX64rr32), .I64, source);
		}
		if (from == .I32)
			return ZeroExtend32(source);
		let opcode = (from == .I8) ? X86.MOVZX32rr8 : X86.MOVZX32rr16;
		if (kind == .I32)
			return EmitUnary(opcode, .I32, source);
		let register = NewRegister(PartKind.I64);
		DefineLow32(Emit(opcode), register).Use(source);
		return register;
	}

	/// Widens a part; the new bits do not matter.
	Register AnyExtend(Register source, PartKind kind) => Extend(source, kind, false);

	/// Converts an integer to another width.
	void ResizeInt(Span<Register> source, int bits, int newBits, bool isSigned, List<Register> parts)
	{
		if (newBits <= 64)
		{
			let kind = PartKind.ForBits(newBits);
			if (newBits <= bits)
				parts.Add(Truncate(source[0], kind));
			else
				parts.Add(Extend(Clean(source[0], bits, isSigned), kind, isSigned));
			return;
		}
		let words = (newBits + 63) / 64;
		let sourceWords = Math.Max((bits + 63) / 64, 1);
		for (int i < Math.Min(words, sourceWords))
		{
			var part = source[i];
			if ((i == sourceWords - 1) && (newBits > bits))
				part = Extend(Clean(part, bits - i * 64, isSigned), .I64, isSigned);
			parts.Add(part);
		}
		if (words > sourceWords)
		{
			let fill = isSigned ? EmitShift(.Sar, parts.Back, 63) : EmitConstant(0, .I64);
			while (parts.Count < words)
				parts.Add(fill);
		}
	}

	Span<Register> Resize(Span<Register> source, int bits, int newBits, bool isSigned)
	{
		let parts = scope List<Register>();
		ResizeInt(source, bits, newBits, isSigned, parts);
		return ToSpan(parts);
	}

	Span<Register> ToSpan(List<Register> parts)
	{
		let result = Allocate(parts.Count);
		for (int i < parts.Count)
			result[i] = parts[i];
		return result;
	}

	// Addresses

	static void AddEdge(MachineBasicBlock from, MachineBasicBlock to)
	{
		if (!from.IsSuccessor(to))
			from.AddSuccessor(to);
	}

	MachineInstr AddAddress(MachineInstr inst, X86Address address)
	{
		if (address.mFrameIndex != X86Address.cNoFrame)
			inst.Add(.Frame(address.mFrameIndex));
		else
			inst.Use(address.mBase);
		inst.Imm(address.mScale).Use(address.mIndex);
		if (let global = address.mSymbol as GlobalValue)
			inst.Add(.Global(global, address.mDisp, address.mFlags));
		else if (let name = address.mSymbol as String)
			inst.Add(.External(name, address.mFlags, address.mDisp));
		else
			inst.Imm(address.mDisp);
		return inst.Use(Register(address.mSegment));
	}

	/// The address as a value.
	Register EmitAddress(X86Address address)
	{
		if ((address.mFrameIndex == X86Address.cNoFrame) && (address.mSymbol == null) && !address.mIndex.IsValid)
		{
			if (!address.mBase.IsValid)
				return EmitConstant(address.mDisp, .I64);
			if (address.mDisp == 0)
				return address.mBase;
		}
		let register = NewRegister(PartKind.I64);
		X86Address plain = address;
		plain.mSegment = 0;
		AddAddress(Emit(X86.LEA64r).Def(register), plain);
		return register;
	}

	bool IsDSOLocal(GlobalValue global) => global.mDSOLocal || global.ImpliesDSOLocal;

	X86Address GetGlobalAddress(GlobalValue global)
	{
		X86Address address = .();
		address.mBase = (MCRegister)X86.RIP;
		address.mSymbol = global;
		var threadLocal = global.mThreadLocal;
		if (let alias = global as GlobalIndirect)
		{
			if (let target = alias.Target as GlobalValue)
				threadLocal = target.mThreadLocal;
		}
		if (threadLocal != .None)
		{
			// Executables know the offset of their own variables; others are found through the global offset table.
			X86Address pointer = .();
			pointer.mSegment = X86.FS;
			let threadPointer = NewRegister(PartKind.I64);
			AddAddress(Emit(X86.MOV64rm).Def(threadPointer), pointer);
			if (IsDSOLocal(global) || (threadLocal == .LocalExec))
			{
				address.mBase = threadPointer;
				address.mFlags = X86.S_TPOFF;
				return address;
			}
			address.mFlags = X86.S_GOTTPOFF;
			let offset = NewRegister(PartKind.I64);
			AddAddress(Emit(X86.MOV64rm).Def(offset), address);
			X86Address sum = .FromRegister(threadPointer);
			sum.mIndex = offset;
			return sum;
		}
		if (IsDSOLocal(global))
			return address;
		address.mFlags = X86.S_GOTPCREL;
		let register = NewRegister(PartKind.I64);
		AddAddress(Emit(X86.MOV64rm).Def(register), address);
		return .FromRegister(register);
	}

	/// The address a pointer stands for, folded as far as one memory operand allows.
	X86Address GetAddress(Value pointer)
	{
		var address = GetPlainAddress(pointer);
		switch (pointer.mType.AddressSpace)
		{
		case 0:
		case 256: address.mSegment = X86.GS;
		case 257: address.mSegment = X86.FS;
		case 258: address.mSegment = X86.SS;
		default: Unsupported(scope $"address space {pointer.mType.AddressSpace} is");
		}
		return address;
	}

	X86Address GetPlainAddress(Value pointer)
	{
		if (FoldAddress(pointer, 0, let address))
			return address;
		return .FromRegister(GetPart(pointer));
	}

	/// Fails if the pointer is neither an object nor at a constant distance from one that is close enough.
	bool FoldAddress(Value pointer, int depth, out X86Address address)
	{
		address = default;
		if (mStaticAllocas.TryGetValue(pointer, let frameIndex))
		{
			address = .FromFrame(frameIndex);
			return true;
		}
		if (let global = pointer as GlobalValue)
		{
			address = GetGlobalAddress(global);
			return true;
		}
		let user = pointer as User;
		let isGEP = (pointer is GetElementPtrInst) || (((pointer as ConstantExpr) != null) && (((ConstantExpr)pointer).mOpcode == .GetElementPtr));
		if (!isGEP || !user.mType.IsPointer)
			return false;
		if (!AsmPrinter.GetConstantOffset(user, mLayout, let offset))
			return false;
		const int64 cLimit = 1 << 30;
		if ((offset <= -cLimit) || (offset >= cLimit))
			return false;
		let source = user.GetOperand(0);
		if ((depth == 8) || !FoldAddress(source, depth + 1, out address))
			address = .FromRegister(GetPart(source));
		address = address.Offset(offset);
		// Symbols must stay near the code.
		if (address.mSymbol != null)
			return (address.mDisp >= 0) && (address.mDisp < 1 << 24);
		return (address.mDisp > -cLimit) && (address.mDisp < cLimit);
	}

	// Functions

	void SelectFunction()
	{
		let order = scope List<BasicBlock>();
		GraphUtils.GetReversePostOrder(mSource.mFirst, order);
		let reachable = scope HashSet<BasicBlock>();
		for (let block in order)
			reachable.Add(block);
		for (let block in mSource.Blocks)
		{
			if (reachable.Contains(block))
				mBlocks[block] = mFunc.AddBlock(block);
		}
		// Keep the order of the source, but start with the entry.
		mBlock = mBlocks[mSource.mFirst];
		if (!mSource.mAttributes.HasFn(.Naked))
		{
			CreateStaticAllocas();
			SelectArguments();
		}
		for (let block in order)
		{
			mBlock = mBlocks[block];
			SelectBlock(block);
			if (mError != null)
				return;
		}
	}

	void CreateStaticAllocas()
	{
		for (let inst in mSource.mFirst.Instructions)
		{
			let alloca = inst as AllocaInst;
			if (alloca == null)
				continue;
			let count = alloca.GetOperand(0) as ConstantInt;
			if ((count == null) || alloca.mInAlloca || (alloca.mAlign > 16) || !alloca.mAllocatedType.IsSized || alloca.mAllocatedType.IsScalableVector)
				continue;
			let size = mLayout.AllocSize(alloca.mAllocatedType) * count.mValue.LimitedValue(int32.MaxValue);
			if (size >= int32.MaxValue)
				continue;
			mStaticAllocas[alloca] = mFunc.mFrame.CreateObject((.)size, Math.Max(alloca.mAlign, 1), false, alloca);
		}
	}

	Span<Register> GetIncoming(PHINode phi)
	{
		if (mIncoming.TryGetValue(phi, let known))
			return known;
		let kinds = GetKinds(phi.mType);
		let registers = Allocate(kinds.Count);
		for (int i < kinds.Count)
			registers[i] = NewRegister(kinds[i]);
		mIncoming[phi] = registers;
		return registers;
	}

	/// Puts the values for the phis of a successor where the successor expects them.
	void CopyToSuccessor(BasicBlock from, BasicBlock successor)
	{
		for (let inst in successor.Instructions)
		{
			let phi = inst as PHINode;
			if (phi == null)
				break;
			let value = phi.GetValueFor(from);
			if (value is UndefValue)
			{
				for (let register in GetIncoming(phi))
					Emit(X86.IMPLICIT_DEF).Def(register);
				continue;
			}
			let source = GetParts(value);
			let dest = GetIncoming(phi);
			for (int i < dest.Length)
				CopyTo(dest[i], source[i]);
		}
	}

	void SelectBlock(BasicBlock block)
	{
		if (let pad = GetLandingPadInst(block))
			SelectLandingPad(pad);
		for (let inst in block.Instructions)
		{
			let phi = inst as PHINode;
			if (phi == null)
				break;
			let incoming = GetIncoming(phi);
			let registers = Allocate(incoming.Length);
			for (int i < incoming.Length)
				registers[i] = Copy(incoming[i]);
			mValues[phi] = registers;
		}
		for (let inst in block.Instructions)
		{
			if ((inst is PHINode) || (inst is LandingPadInst))
				continue;
			if (inst.IsTerminator)
			{
				// Values that calls define reach the successors only behind the call, see SelectInvoke.
				if (!(inst is CallBase))
				{
					let successors = scope HashSet<BasicBlock>();
					for (int i < inst.NumSuccessors)
					{
						if (successors.Add(inst.GetSuccessor(i)))
							CopyToSuccessor(block, inst.GetSuccessor(i));
					}
				}
				SelectTerminator(inst);
				return;
			}
			if (mStaticAllocas.ContainsKey(inst))
				continue;
			let result = SelectInstruction(inst);
			if (mError != null)
				return;
			if (NumParts(inst.mType) != result.Length)
			{
				Unsupported(scope $"the instruction '{inst}' is");
				return;
			}
			mValues[inst] = result;
		}
	}

	void BranchTo(BasicBlock block)
	{
		let target = mBlocks[block];
		Emit(X86.JMP_1).Add(.Block(target));
		AddEdge(mBlock, target);
	}

	void EmitBranch(int condition, MachineBasicBlock target)
	{
		Emit(X86.JCC_1).Add(.Block(target)).Imm(condition);
		AddEdge(mBlock, target);
	}

	/// Continues in a new block behind the current one, without connecting them.
	MachineBasicBlock StartBlock(MachineBasicBlock after = null)
	{
		mBlock = mFunc.AddBlock(null, after ?? mBlock);
		return mBlock;
	}

	/// The condition of a branch or select, tested. Reads all operands before it sets the flags.
	Condition SelectCondition(Value value, bool isFoldable)
	{
		if (isFoldable)
		{
			if (let compare = value as CmpInst)
			{
				if (!compare.GetOperand(0).mType.IsVector)
					return SelectCompare(compare.mPredicate, compare.GetOperand(0), compare.GetOperand(1));
			}
		}
		let part = GetPart(value);
		Emit(X86.TEST8ri).Use(part).Imm(1);
		return .(X86.COND_NE);
	}

	void SelectTerminator(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Ret: SelectReturn(inst);
		case .Unreachable:
			if (mBlock.mLast == null)
				Emit(X86.TRAP);
		case .Br:
			if (inst.NumOperands == 1)
			{
				BranchTo(inst.GetSuccessor(0));
				return;
			}
			if (inst.GetSuccessor(0) == inst.GetSuccessor(1))
			{
				BranchTo(inst.GetSuccessor(0));
				return;
			}
			let whenTrue = mBlocks[inst.GetSuccessor(0)];
			let whenFalse = mBlocks[inst.GetSuccessor(1)];
			let condition = SelectCondition(inst.GetOperand(0), true);
			if (condition.mSecond < 0)
				EmitBranch(condition.mFirst, whenTrue);
			else if (condition.mIsAnd)
			{
				EmitBranch(condition.mFirst ^ 1, whenFalse);
				EmitBranch(condition.mSecond ^ 1, whenFalse);
				BranchTo(inst.GetSuccessor(0));
				return;
			}
			else
			{
				EmitBranch(condition.mFirst, whenTrue);
				EmitBranch(condition.mSecond, whenTrue);
			}
			BranchTo(inst.GetSuccessor(1));
		case .Switch: SelectSwitch(inst);
		case .IndirectBr:
			let target = GetPart(inst.GetOperand(0));
			Emit(X86.JMP64r).Use(target);
			for (int i < inst.NumSuccessors)
				AddEdge(mBlock, mBlocks[inst.GetSuccessor(i)]);
		case .Invoke: SelectInvoke((CallBase)inst);
		case .CallBr: SelectCallBr((CallBase)inst);
		case .Resume: EmitLibCall("_Unwind_Resume", mContext.VoidType, .(mContext.GetPointer(), Single(GetParts(inst.GetOperand(0))[0])));
		default: Unsupported(scope $"the instruction '{inst}' is");
		}
	}

	void SelectSwitch(Instruction inst)
	{
		let type = inst.GetOperand(0).mType;
		let bits = type.BitWidth;
		let numCases = (inst.NumOperands - 2) / 2;
		if (bits > 64)
		{
			let parts = GetParts(inst.GetOperand(0));
			for (int i < numCases)
			{
				let condition = SelectCompare(.IEQ, parts, GetParts(inst.GetOperand(2 + i * 2)), bits);
				EmitBranch(condition.mFirst, mBlocks[(BasicBlock)inst.GetOperand(3 + i * 2)]);
			}
			BranchTo((BasicBlock)inst.GetOperand(1));
			return;
		}
		let value = Clean(GetPart(inst.GetOperand(0)), bits, false);
		let defaultBlock = mBlocks[(BasicBlock)inst.GetOperand(1)];

		// Dense switches use a table.
		uint64 low = uint64.MaxValue, high = 0;
		for (int i < numCases)
		{
			let number = ((ConstantInt)inst.GetOperand(2 + i * 2)).ZExtValue;
			low = Math.Min(low, number);
			high = Math.Max(high, number);
		}
		if ((numCases >= 4) && (high - low < (uint64)numCases * 10) && (high - low < 1 << 20))
		{
			let wide = Extend(value, .I64, false);
			var index = wide;
			if (low != 0)
				index = MathExtras.IsIntN(32, (.)low) ? EmitInt(.Sub, wide, (int64)low) : EmitInt(.Sub, wide, EmitConstant((.)low, .I64));
			EmitCompare(index, (.)(high - low));
			EmitBranch((high == low) ? X86.COND_NE : X86.COND_A, defaultBlock);
			let table = new List<MachineBasicBlock>();
			for (uint64 i = 0; i <= high - low; i++)
				table.Add(defaultBlock);
			for (int i < numCases)
				table[(.)(((ConstantInt)inst.GetOperand(2 + i * 2)).ZExtValue - low)] = mBlocks[(BasicBlock)inst.GetOperand(3 + i * 2)];
			let tableIndex = mFunc.GetOrCreateJumpTables(.LabelDifference32).Add(table);
			let tableAddress = NewRegister(PartKind.I64);
			Emit(X86.LEA64r).Def(tableAddress).Use((MCRegister)X86.RIP).Imm(1).Use(.(0)).Add(.JumpTable(tableIndex)).Use(.(0));
			let offset = NewRegister(PartKind.I64);
			Emit(X86.MOVSX64rm32).Def(offset).Use(tableAddress).Imm(4).Use(index).Imm(0).Use(.(0));
			let target = EmitInt(.Add, offset, tableAddress);
			Emit(X86.JMP64r).Use(target);
			for (let block in table)
				AddEdge(mBlock, block);
			return;
		}
		// The registers for large values have to be set up before the first branch.
		for (int i < numCases)
		{
			let number = Normalize(((ConstantInt)inst.GetOperand(2 + i * 2)).mValue.ZExt(64).SExtValue, KindOf(value));
			if (MathExtras.IsIntN(32, number))
				EmitCompare(value, number);
			else
				EmitCompare(value, EmitConstant(number, .I64));
			EmitBranch(X86.COND_E, mBlocks[(BasicBlock)inst.GetOperand(3 + i * 2)]);
		}
		BranchTo((BasicBlock)inst.GetOperand(1));
	}
}

/// Flags to test: one, or two of which one or both have to hold.
struct Condition
{
	public int mFirst;
	/// -1 if one is enough.
	public int mSecond = -1;
	public bool mIsAnd;

	public this(int first)
	{
		mFirst = first;
		mSecond = -1;
		mIsAnd = false;
	}

	public this(int first, int second, bool isAnd)
	{
		mFirst = first;
		mSecond = second;
		mIsAnd = isAnd;
	}
}
