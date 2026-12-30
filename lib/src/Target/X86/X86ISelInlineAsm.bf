// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for inline assembly of llvm/lib/CodeGen/SelectionDAG/{SelectionDAGBuilder,TargetLowering}.cpp
// and llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86ISel
{
	enum ConstraintKind
	{
		Unknown,
		/// One certain register.
		Register,
		RegisterClass,
		Memory,
		Address,
		/// Only an integer.
		Immediate,
		/// Constants, symbols and flags.
		Other
	}

	/// An operand of the assembly while it is selected.
	class AsmOperand
	{
		public AsmConstraint mConstraint;
		public StringView mCode;
		public ConstraintKind mKind;
		/// The argument of the call, if there is one.
		public Value mValue;
		public BasicBlock mLabel;
		/// The type of the value in the operand, not of its address.
		public IRType mType;
		/// The type for choosing registers: aggregates count as integers. null for clobbers.
		public IRType mRegisterType;
		/// The registers in the assembly.
		public List<Register> mRegisters = new .() ~ delete _;
		public X86Address mAddress;
		/// For immediates.
		public MachineOperand mOperand;
		public int mCondition = -1;
	}

	void AsmError(StringView message)
	{
		if (mError == null)
			mError = new $"in function {mSource.Name}: {message}";
	}

	static ConstraintKind GetConstraintKind(StringView code)
	{
		if (code.Length == 1)
		{
			switch (code[0])
			{
			case 'R', 'q', 'Q', 'f', 't', 'u', 'y', 'x', 'v', 'l', 'k', 'r': return .RegisterClass;
			case 'a', 'b', 'c', 'd', 'S', 'D', 'A': return .Register;
			case 'I', 'J', 'K', 'N', 'G', 'L', 'M', 'n', 'E', 'F': return .Immediate;
			case 'C', 'e', 'Z', 'i', 's', 'X', 'O', 'P', '<', '>': return .Other;
			case 'm', 'o', 'V': return .Memory;
			case 'p': return .Address;
			default: return .Unknown;
			}
		}
		switch (code)
		{
		case "Ws": return .Other;
		case "Yz": return .Register;
		case "Yi", "Ym", "Yk", "Yt", "Y2", "jr", "jR": return .RegisterClass;
		case "{memory}": return .Memory;
		}
		if (GetFlagCondition(code) >= 0)
			return .Other;
		return (code.StartsWith('{') && code.EndsWith('}')) ? .Register : .Unknown;
	}

	/// The condition for an output like "=@ccz", or -1.
	static int GetFlagCondition(StringView code)
	{
		if (!code.StartsWith("{@cc") || !code.EndsWith('}'))
			return -1;
		switch (code.Substring(4, code.Length - 5))
		{
		case "a", "nbe": return X86.COND_A;
		case "ae", "nb", "nc": return X86.COND_AE;
		case "b", "c", "nae": return X86.COND_B;
		case "be", "na": return X86.COND_BE;
		case "e", "z": return X86.COND_E;
		case "g", "nle": return X86.COND_G;
		case "ge", "nl": return X86.COND_GE;
		case "l", "nge": return X86.COND_L;
		case "le", "ng": return X86.COND_LE;
		case "ne", "nz": return X86.COND_NE;
		case "no": return X86.COND_NO;
		case "np": return X86.COND_NP;
		case "ns": return X86.COND_NS;
		case "o": return X86.COND_O;
		case "p": return X86.COND_P;
		case "s": return X86.COND_S;
		default: return -1;
		}
	}

	// Choosing a constraint

	/// How well a value fits, from -1 for not at all. For constraints with several alternatives.
	int GetMatchWeight(AsmOperand operand, StringView code)
	{
		const int cInvalid = -1;
		const int cDefault = 0;
		const int cSpecificReg = 1;
		const int cRegister = 1;
		const int cMemory = 2;
		const int cConstant = 3;
		let value = operand.mValue;
		if (value == null)
			return cDefault;
		let type = value.mType;
		let number = value as ConstantInt;
		int Constant(bool fits) => fits ? cConstant : cInvalid;
		bool IsIn(uint64 limit) => (number != null) && (number.mValue.Width <= 64) && (number.ZExtValue <= limit);
		bool IsSignedIn(int bits) => (number != null) && (number.mValue.Width <= 64) && MathExtras.IsIntN(bits, number.SExtValue);
		switch (code[0])
		{
		case 'i', 'n': return Constant(number != null);
		case 's': return Constant(value is GlobalValue);
		case 'E', 'F', 'G', 'C': return Constant(value is ConstantFP);
		case 'm', 'o', 'V', '<', '>': return cMemory;
		case 'r', 'g': return type.IsInteger ? cRegister : cInvalid;
		case 'R', 'q', 'Q', 'a', 'b', 'c', 'd', 'S', 'D', 'A', 'j': return type.IsInteger ? cSpecificReg : cInvalid;
		case 'f', 't', 'u': return type.IsFloatingPoint ? cSpecificReg : cInvalid;
		case 'x', 'v': return (type.IsVector && (BitsOf(type) >= 128)) ? cRegister : cInvalid;
		case 'y', 'k', 'Y': return cInvalid;
		case 'I': return Constant(IsIn(31));
		case 'J': return Constant(IsIn(63));
		case 'K': return Constant(IsSignedIn(8));
		case 'L': return Constant((number != null) && (IsIn(0xFFFF) && ((number.ZExtValue == 0xFF) || (number.ZExtValue == 0xFFFF))));
		case 'M': return Constant(IsIn(3));
		case 'N': return Constant(IsIn(0xFF));
		case 'e': return Constant(IsSignedIn(32));
		case 'Z': return Constant(IsIn(0xFFFFFFFF));
		default: return cDefault;
		}
	}

	void ChooseAlternative(List<AsmOperand> operands)
	{
		int count = 1;
		for (let operand in operands)
			count = Math.Max(count, operand.mConstraint.mAlternatives.Count);
		if (count == 1)
			return;
		int best = 0, bestWeight = -1;
		for (int i < count)
		{
			int sum = 0;
			for (let operand in operands)
			{
				let constraint = operand.mConstraint;
				if ((constraint.mKind == .Clobber) || (constraint.mKind == .Label))
					continue;
				int weight = -1;
				for (let code in constraint.mAlternatives[Math.Min(i, constraint.mAlternatives.Count - 1)])
					weight = Math.Max(weight, GetMatchWeight(operand, code));
				if (weight < 0)
				{
					sum = -1;
					break;
				}
				sum += weight;
			}
			if (sum > bestWeight)
			{
				bestWeight = sum;
				best = i;
			}
		}
		for (let operand in operands)
		{
			if (best < operand.mConstraint.mAlternatives.Count)
				operand.mConstraint.mAlternative = best;
		}
	}

	/// Of several codes takes an immediate if the value is one, then memory, then registers.
	void ChooseConstraint(AsmOperand operand)
	{
		let codes = operand.mConstraint.Codes;
		operand.mCode = codes[0];
		operand.mKind = GetConstraintKind(operand.mCode);
		if (codes.Count > 1)
		{
			int Priority(ConstraintKind kind)
			{
				switch (kind)
				{
				case .Immediate, .Other: return 4;
				case .Memory, .Address: return 3;
				case .RegisterClass: return 2;
				case .Register: return 1;
				case .Unknown: return 0;
				}
			}
			int best = -1;
			for (let code in codes)
			{
				let kind = GetConstraintKind(code);
				if (operand.mConstraint.mIsIndirect && (kind != .Memory) && (kind != .Register) && (kind != .RegisterClass))
					continue;
				if ((kind == .Memory) && (operand.mConstraint.MatchingInput >= 0))
					continue;
				var priority = Priority(kind);
				if ((priority == 4) && ((operand.mValue == null) || !GetAsmImmediate(code, operand.mValue, ?)))
					priority = -1;
				if (priority > best)
				{
					best = priority;
					operand.mCode = code;
					operand.mKind = kind;
				}
			}
		}
		if ((operand.mCode == "X") && (operand.mValue != null) && !GetAsmImmediate("X", operand.mValue, ?))
		{
			let type = operand.mRegisterType;
			operand.mCode = type.IsFloatingPoint ? "x" : (type.IsInteger || type.IsPointer) ? "r" : "X";
			operand.mKind = GetConstraintKind(operand.mCode);
		}
	}

	/// A constant that is known when linking: an integer, or a symbol with an offset.
	bool GetSymbolicConstant(Value value, out Constant symbol, out int64 offset)
	{
		symbol = null;
		offset = 0;
		var current = value;
		// The width of integers made from addresses.
		int width = 64;
		while (current != null)
		{
			if (let number = current as ConstantInt)
			{
				if (number.mValue.Width > 64)
					return false;
				offset += (number.mValue.Width == 1) ? (int64)number.ZExtValue : number.SExtValue;
				if (width < 64)
					offset = offset << (64 - width) >> (64 - width);
				return true;
			}
			if (current is ConstantPointerNull)
			{
				if (width < 64)
					offset = offset << (64 - width) >> (64 - width);
				return true;
			}
			if ((current is GlobalValue) || (current is BlockAddress))
			{
				symbol = (Constant)current;
				return width == 64;
			}
			let expr = current as User;
			Opcode opcode;
			if (let constantExpr = current as ConstantExpr)
				opcode = constantExpr.mOpcode;
			else if (let inst = current as Instruction)
				opcode = inst.mOpcode;
			else
				return false;
			if (expr.NumOperands == 0)
				return false;
			let first = expr.GetOperand(0);
			switch (opcode)
			{
			case .GetElementPtr:
				if (!AsmPrinter.GetConstantOffset(expr, mLayout, let distance))
					return false;
				offset += distance;
				current = first;
			case .PtrToInt, .IntToPtr, .PtrToAddr, .BitCast, .AddrSpaceCast:
				if (expr.mType.IsVector || first.mType.IsVector)
					return false;
				width = Math.Min(width, BitsOf(expr.mType));
				current = first;
			case .Add, .Sub:
				let number = expr.GetOperand(1) as ConstantInt;
				if (number == null)
					return false;
				offset += (opcode == .Add) ? number.SExtValue : -number.SExtValue;
				current = first;
			default: return false;
			}
		}
		return false;
	}

	/// The operand for a constraint that takes constants. Fails if the value does not fit.
	bool GetAsmImmediate(StringView code, Value value, out MachineOperand operand)
	{
		operand = .Imm(0);
		if (!GetSymbolicConstant(value, let symbol, let offset))
			return false;
		if (symbol != null)
		{
			if ((code != "i") && (code != "s") && (code != "X") && (code != "Ws"))
				return false;
			if (let address = symbol as BlockAddress)
			{
				let label = mPrinter.GetBlockAddressSymbol(address.Block);
				mPrinter.mContext.RegisterInlineAsmLabel(label);
				operand = .Symbol(label);
				operand.Offset = offset;
				return true;
			}
			let global = (GlobalValue)symbol;
			// The address of others comes from the global offset table.
			if ((code == "i") && !IsDSOLocal(global))
				return false;
			operand = .Global(global, offset);
			return true;
		}
		let bits = value.mType.IsInteger ? value.mType.BitWidth : 64;
		let unsigned = (bits < 64) ? (uint64)offset & (((uint64)1 << bits) - 1) : (uint64)offset;
		bool fits;
		int64 result = (.)unsigned;
		switch (code[0])
		{
		case 'I': fits = unsigned <= 31;
		case 'J': fits = unsigned <= 63;
		case 'K': fits = MathExtras.IsIntN(8, offset);
		case 'L':
			fits = (unsigned == 0xFF) || (unsigned == 0xFFFF) || (unsigned == 0xFFFFFFFF);
			result = offset;
		case 'M': fits = unsigned <= 3;
		case 'N': fits = unsigned <= 255;
		case 'O': fits = unsigned <= 127;
		case 'e':
			fits = MathExtras.IsIntN(32, offset);
			result = offset;
		case 'Z': fits = unsigned <= 0xFFFFFFFF;
		case 'i', 'n', 'X':
			fits = true;
			result = offset;
		default: fits = false;
		}
		operand = .Imm(result);
		return fits;
	}

	// Registers

	static MCRegister FindRegister(StringView name)
	{
		let registerInfo = X86MCTargetDesc.RegisterInfo;
		for (int i = 1; i < registerInfo.NumRegisters; i++)
		{
			let register = (MCRegister)i;
			if (registerInfo.GetAsmName(register).Equals(name, true) &&
				((X86SimpleTarget.GetGR64(register) != 0) || (X86SimpleTarget.GetVectorIndex(register) >= 0) || X86SimpleTarget.IsMaskReg(register)))
				return register;
		}
		return 0;
	}

	bool HasAVX => HasFeature("avx") || HasFeature("avx2") || HasFeature("avx512f");

	/// The class for a vector register, or -1 if there is none for the type.
	int GetVectorClass(IRType type)
	{
		let bits = BitsOf(type);
		if (!type.IsVector && !type.IsInteger && !type.IsPointer && (type.mKind != .Float) && (type.mKind != .Double) && (type.mKind != .FP128))
			return -1;
		switch (bits)
		{
		case 32: return type.IsVector ? -1 : (int)X86RegClass.FR32;
		case 64: return type.IsVector ? -1 : (int)X86RegClass.FR64;
		case 128: return (int)X86RegClass.VR128;
		case 256: return HasAVX ? (int)X86RegClass.VR256 : -1;
		case 512: return HasFeature("avx512f") ? (int)X86RegClass.VR512_0_15 : -1;
		default: return -1;
		}
	}

	int GetMaskClass(IRType type)
	{
		if (!HasFeature("avx512f"))
			return -1;
		switch (BitsOf(type))
		{
		case 1: return (int)X86RegClass.VK1;
		case 8: return (int)X86RegClass.VK8;
		case 16: return (int)X86RegClass.VK16;
		case 32: return HasFeature("avx512bw") ? (int)X86RegClass.VK32 : -1;
		case 64: return HasFeature("avx512bw") ? (int)X86RegClass.VK64 : -1;
		default: return -1;
		}
	}

	/// Classes for 8, 16, 32 and 64 bits.
	int GetIntegerClass(IRType type, uint16[4] classes)
	{
		if (type.IsVector || (type.mKind == .X86FP80))
			return -1;
		let bits = BitsOf(type);
		if (type.IsInteger && (bits <= 8) && ((bits == 1) || (bits == 8)))
			return (int)classes[0];
		if (type.IsInteger && (bits == 16))
			return (int)classes[1];
		if (bits == 32)
			return (int)classes[2];
		return (int)classes[3];
	}

	/// Finds the registers for an operand. Leaves the list empty if there are none.
	void AssignRegisters(AsmOperand operand)
	{
		let type = operand.mRegisterType;
		let code = operand.mCode;
		const uint16[4] cAll = .(X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64);
		const uint16[4] cLegacy = .(X86RegClass.GR8_NOREX, X86RegClass.GR16_NOREX, X86RegClass.GR32_NOREX, X86RegClass.GR64_NOREX);
		const uint16[4] cABCD = .(X86RegClass.GR8_ABCD_L, X86RegClass.GR16_ABCD, X86RegClass.GR32_ABCD, X86RegClass.GR64_ABCD);
		if (GetFlagCondition(code) >= 0)
		{
			operand.mCondition = GetFlagCondition(code);
			return;
		}
		if (code.StartsWith('{'))
		{
			AssignPhysicalRegister(operand, code.Substring(1, code.Length - 2));
			return;
		}
		int regClass = -1;
		switch (code)
		{
		case "A":
			operand.mRegisters.Add((MCRegister)X86.RAX);
			if (BitsOf(type) > 64)
				operand.mRegisters.Add((MCRegister)X86.RDX);
			return;
		case "Yz":
			let size = GetVectorClass(type);
			if (size >= 0)
				operand.mRegisters.Add(X86SimpleTarget.GetVectorRegister(0, Math.Max(BitsOf(type), 128)));
			return;
		case "q", "r", "l", "jr", "jR": regClass = GetIntegerClass(type, cAll);
		case "R": regClass = GetIntegerClass(type, cLegacy);
		case "Q": regClass = GetIntegerClass(type, cABCD);
		case "x", "v", "Yi", "Yt", "Y2": regClass = GetVectorClass(type);
		case "k", "Yk": regClass = GetMaskClass(type);
		case "f", "t", "u", "y", "Ym": Unsupported("x87 and MMX registers in inline assembly are");
		}
		if (regClass < 0)
			return;
		let count = (X86SimpleTarget.GetGR64(mRegisterInfo.GetRegClass(regClass).mRegisters[0]) != 0) ? Math.Max((BitsOf(type) + 63) / 64, 1) : 1;
		for (int i < count)
			operand.mRegisters.Add(NewRegister((uint16)regClass));
	}

	void AssignPhysicalRegister(AsmOperand operand, StringView name)
	{
		let register = FindRegister(name);
		let type = operand.mRegisterType;
		if (operand.mConstraint.mKind == .Clobber)
		{
			if (name.Equals("flags", true))
				operand.mRegisters.Add((MCRegister)X86.EFLAGS);
			// Nothing is kept in the others, which are those of the x87 and special ones.
			else if (register != 0)
				operand.mRegisters.Add(register);
			return;
		}
		if (register == 0)
		{
			if (name.StartsWith("st", .OrdinalIgnoreCase) || name.StartsWith("mm", .OrdinalIgnoreCase))
				Unsupported("x87 and MMX registers in inline assembly are");
			return;
		}
		let bits = BitsOf(type);
		if (X86.IsHighByteReg(register))
		{
			Unsupported(scope $"the register {name} as an operand of inline assembly is");
			return;
		}
		let whole = X86SimpleTarget.GetGR64(register);
		if (whole != 0)
		{
			switch (bits)
			{
			case 1, 8: operand.mRegisters.Add(mRegisterInfo.GetSubReg(whole, X86.sub_8bit));
			case 16: operand.mRegisters.Add(mRegisterInfo.GetSubReg(whole, X86.sub_16bit));
			case 32: operand.mRegisters.Add(mRegisterInfo.GetSubReg(whole, X86.sub_32bit));
			case 64: operand.mRegisters.Add(whole);
			}
			return;
		}
		if (X86SimpleTarget.IsMaskReg(register))
		{
			if (GetMaskClass(type) >= 0)
				operand.mRegisters.Add(register);
			return;
		}
		let index = X86SimpleTarget.GetVectorIndex(register);
		if (GetVectorClass(type) < 0)
			return;
		if (index >= 16)
		{
			if (HasFeature("avx512f"))
				Unsupported(scope $"the register {name} as an operand of inline assembly is");
			return;
		}
		operand.mRegisters.Add(X86SimpleTarget.GetVectorRegister(index, Math.Max(bits, 128)));
	}

	/// The class for copies from and to a register that holds a value of a type.
	MCRegisterClass GetClassFor(Register register, IRType type)
	{
		if (register.IsVirtual)
			return mFunc.GetClass(register);
		let physical = register.Physical;
		if (X86SimpleTarget.IsMaskReg(physical))
			return mRegisterInfo.GetRegClass(GetMaskClass(type));
		if (X86SimpleTarget.GetVectorIndex(physical) >= 0)
			return mRegisterInfo.GetRegClass(GetVectorClass(type));
		const uint16[4] cAll = .(X86RegClass.GR8, X86RegClass.GR16, X86RegClass.GR32, X86RegClass.GR64);
		for (let regClass in cAll)
		{
			if (mRegisterInfo.GetRegClass(regClass).Contains(physical))
				return mRegisterInfo.GetRegClass(regClass);
		}
		Runtime.FatalError("not a register for operands");
	}

	/// How a register looks to the rest of the selector, if it can hold a single part.
	static bool GetPartKind(MCRegisterClass regClass, out PartKind kind)
	{
		let sample = regClass.mRegisters[0];
		kind = .I64;
		if (X86SimpleTarget.IsMaskReg(sample))
			return false;
		if (X86SimpleTarget.GetVectorIndex(sample) >= 0)
		{
			kind = (regClass.mSpillSize == 32) ? .F32 : .F64;
			return regClass.mSpillSize <= 64;
		}
		kind = .ForBits(regClass.mSpillSize);
		return true;
	}

	/// The value in registers that the operand's registers can be copied from.
	Span<Register> PrepareAsmInput(Span<Register> parts, IRType type, List<Register> registers, IRType registerType)
	{
		let result = Allocate(registers.Count);
		let regClass = GetClassFor(registers[0], registerType);
		let isPart = GetPartKind(regClass, let kind);
		if (isPart && (parts.Length == 1) && (registers.Count == 1))
		{
			let bits = AnyExtend(ToInt(parts[0]), kind.AsInt);
			result[0] = FromInt(bits, kind);
			return result;
		}
		let isWide = (type.IsInteger || (type.mKind == .FP128)) && (parts.Length == registers.Count);
		if (isPart && isWide)
		{
			for (int i < parts.Length)
				result[i] = parts[i];
			return result;
		}
		let slot = CreateSlot(Math.Max(64, (int)mLayout.AllocSize(type)));
		StoreValue(parts, type, .FromFrame(slot));
		for (int i < registers.Count)
		{
			X86SimpleTarget.GetMemoryOpcodes(regClass, let load, ?);
			result[i] = mFunc.CreateVirtual(regClass);
			AddAddress(Emit(load).Def(result[i]), .FromFrame(slot, i * 8));
		}
		return result;
	}

	/// The value of an output from copies of its registers.
	Span<Register> FinishAsmOutput(Span<Register> registers, IRType type)
	{
		let kinds = GetKinds(type);
		let regClass = mFunc.GetClass(registers[0]);
		let isPart = GetPartKind(regClass, let kind);
		if (isPart && (kinds.Count == 1) && (registers.Length == 1) && (kinds[0].Size <= kind.Size))
		{
			let bits = Truncate(ToInt(CopyTo(kind, registers[0])), kinds[0].AsInt);
			return Single(FromInt(bits, kinds[0]));
		}
		if (isPart && (type.IsInteger || (type.mKind == .FP128)) && (kinds.Count == registers.Length))
			return registers;
		let slot = CreateSlot(Math.Max(64, (int)mLayout.AllocSize(type)));
		for (int i < registers.Length)
		{
			X86SimpleTarget.GetMemoryOpcodes(regClass, ?, let store);
			AddAddress(Emit(store), .FromFrame(slot, i * 8)).Use(registers[i]);
		}
		return LoadValue(type, .FromFrame(slot));
	}

	/// The same value in the usual class for its size.
	Register CopyTo(PartKind kind, Register source)
	{
		let register = NewRegister(kind);
		CopyTo(register, source);
		return register;
	}

	// The instruction

	Span<Register> SelectInlineAsm(CallBase call)
	{
		let parts = SelectAssembly(call, false);
		return (mError == null) ? parts : UndefParts(call.mType);
	}

	/// The assembly may jump to the other successors.
	void SelectCallBr(CallBase call)
	{
		let block = call.mParent;
		let visited = scope HashSet<BasicBlock>();
		for (int i = 1; i < call.NumSuccessors; i++)
		{
			if (visited.Add(call.GetSuccessor(i)))
				CopyToSuccessor(block, call.GetSuccessor(i));
		}
		if (!(call.Callee is InlineAsm))
		{
			Unsupported("callbr with an intrinsic is");
			return;
		}
		mValues[call] = SelectAssembly(call, true);
		if (mError != null)
			return;
		CopyToSuccessor(block, call.GetSuccessor(0));
		BranchTo(call.GetSuccessor(0));
	}

	/// The integer that an aggregate of the size of one stands for, or the type itself.
	IRType GetAsmRegisterType(IRType type)
	{
		var type;
		if (type.IsStruct && (type.mContained.Count == 1))
			type = type.mContained[0];
		if (!type.IsAggregate || !type.IsSized)
			return type;
		let bits = BitsOf(type);
		if ((bits == 1) || (bits == 8) || (bits == 16) || (bits == 32) || (bits == 64) || (bits == 128))
			return mContext.GetInt(bits);
		return type;
	}

	/// Whether the text in front of an operand is a call or a jump.
	static bool IsBranchTarget(StringView source, int operand)
	{
		let number = scope String();
		operand.ToString(number);
		for (var line in source.Split('\n', ';'))
		{
			var position = -1;
			while ((position = line.IndexOf('$', position + 1)) >= 0)
			{
				var rest = line.Substring(position + 1);
				if (rest.StartsWith('{'))
					rest.RemoveFromStart(1);
				if (!rest.StartsWith(number) || ((rest.Length > number.Length) && rest[number.Length].IsDigit))
					continue;
				line.Trim();
				int end = 0;
				while ((end < line.Length) && !line[end].IsWhiteSpace)
					end++;
				let name = line.Substring(0, end);
				return name.Equals("call", true) || name.Equals("jmp", true);
			}
		}
		return false;
	}

	Span<Register> SelectAssembly(CallBase call, bool isBranch)
	{
		let source = (InlineAsm)call.Callee;
		if (source.mIntelDialect)
		{
			Unsupported("inline assembly with Intel syntax is");
			return .();
		}
		if ((call.mOpcode == .Invoke) && source.mCanThrow)
		{
			Unsupported("inline assembly that throws exceptions is");
			return .();
		}
		if (source.mAlignStack)
			mFunc.mFrame.mHasCalls = true;
		let constraints = scope List<AsmConstraint>();
		defer { ClearAndDeleteItems!(constraints); }
		if (AsmConstraint.ParseAll(source.mConstraints, constraints) case .Err)
		{
			AsmError(scope $"failed to parse the constraints '{source.mConstraints}' of inline assembly");
			return .();
		}

		// What each constraint stands for.
		let operands = scope List<AsmOperand>();
		defer { ClearAndDeleteItems!(operands); }
		int numOutputs = 0;
		for (let constraint in constraints)
			numOutputs += ((constraint.mKind == .Output) && !constraint.mIsIndirect) ? 1 : 0;
		int argument = 0, result = 0, label = 1;
		for (let constraint in constraints)
		{
			let operand = new AsmOperand();
			operands.Add(operand);
			operand.mConstraint = constraint;
			if (constraint.mKind == .Clobber)
				continue;
			if (constraint.mKind == .Label)
			{
				operand.mLabel = call.GetSuccessor(label++);
				continue;
			}
			if ((constraint.mKind == .Output) && !constraint.mIsIndirect)
				operand.mType = (numOutputs > 1) ? call.mType.mContained[result++] : call.mType;
			else
			{
				operand.mValue = call.GetOperand(argument);
				operand.mType = constraint.mIsIndirect ? call.mAttributes.GetParam(argument)?.Get(.ElementType)?.mType : operand.mValue.mType;
				argument++;
				if (operand.mType == null)
				{
					AsmError("an indirect operand of inline assembly has no element type");
					return .();
				}
			}
			operand.mRegisterType = GetAsmRegisterType(operand.mType);
		}
		ChooseAlternative(operands);

		// Compute everything the assembly needs before any fixed register gets its value.
		let inputs = scope List<(Register dest, Register source)>();
		for (let operand in operands)
		{
			let constraint = operand.mConstraint;
			if (constraint.mKind == .Label)
				continue;
			if (constraint.Codes.IsEmpty)
			{
				AsmError(scope $"unknown asm constraint in '{source.mConstraints}'");
				return .();
			}
			if ((constraint.mKind == .Input) && (constraint.MatchedOutput >= 0))
			{
				let output = operands[constraint.MatchedOutput];
				operand.mCode = output.mCode;
				operand.mKind = output.mKind;
				if (output.mKind == .Memory)
				{
					operand.mAddress = output.mAddress;
					continue;
				}
				if (output.mRegisters.IsEmpty || constraint.mIsIndirect)
				{
					Unsupported("tying this operand of inline assembly is");
					return .();
				}
				operand.mRegisters.AddRange(output.mRegisters);
				let values = PrepareAsmInput(GetParts(operand.mValue), operand.mType, operand.mRegisters, output.mRegisterType);
				for (int i < values.Length)
					inputs.Add((operand.mRegisters[i], values[i]));
				continue;
			}
			ChooseConstraint(operand);
			if (constraint.mIsIndirect && (operand.mCode == "X"))
				operand.mKind = .Memory;
			let func = operand.mValue as IRFunction;
			if ((constraint.mKind != .Clobber) && constraint.mIsIndirect && (func != null) && IsBranchTarget(source.mAsm, @operand.Index))
			{
				operand.mKind = .Other;
				operand.mOperand = .Global(func, 0, IsDSOLocal(func) ? 0 : X86.S_PLT);
				continue;
			}
			switch (operand.mKind)
			{
			case .Unknown:
				AsmError(scope $"unknown asm constraint '{operand.mCode}'");
			case .Register, .RegisterClass:
				AssignRegisters(operand);
				if (constraint.mKind == .Clobber)
					break;
				if (operand.mRegisters.IsEmpty)
				{
					AsmError(scope $"couldn't allocate {(constraint.mKind == .Output) ? "output register" : "input reg"} for constraint '{operand.mCode}'");
					break;
				}
				if (constraint.mKind == .Output)
				{
					if (constraint.mIsIndirect)
						operand.mAddress = GetAddress(operand.mValue);
					break;
				}
				if (constraint.mIsIndirect)
				{
					AsmError(scope $"Don't know how to handle indirect register inputs yet for constraint '{operand.mCode}'");
					break;
				}
				let values = PrepareAsmInput(GetParts(operand.mValue), operand.mType, operand.mRegisters, operand.mRegisterType);
				for (int i < values.Length)
					inputs.Add((operand.mRegisters[i], values[i]));
			case .Memory:
				if (constraint.mKind == .Clobber)
					break;
				if (constraint.mIsIndirect)
				{
					operand.mAddress = GetAddress(operand.mValue);
					break;
				}
				if (constraint.mKind == .Output)
				{
					Unsupported("a memory output of inline assembly without an address is");
					break;
				}
				let slot = CreateSlot(Math.Max(16, (int)mLayout.AllocSize(operand.mType)));
				StoreValue(GetParts(operand.mValue), operand.mType, .FromFrame(slot));
				operand.mAddress = .FromFrame(slot);
			case .Address:
				operand.mKind = .Memory;
				operand.mAddress = GetAddress(operand.mValue);
			case .Immediate, .Other:
				if (constraint.mKind == .Clobber)
					break;
				if (constraint.mKind == .Output)
				{
					AssignRegisters(operand);
					if (operand.mCondition < 0)
						AsmError(scope $"couldn't allocate output register for constraint '{operand.mCode}'");
					else if (!operand.mType.IsInteger || (BitsOf(operand.mType) < 8))
						AsmError("Glue output operand is of invalid type");
					else if (constraint.mIsIndirect)
						operand.mAddress = GetAddress(operand.mValue);
					break;
				}
				if (GetAsmImmediate(operand.mCode, operand.mValue, out operand.mOperand))
					break;
				if ((operand.mKind == .Immediate) && (operand.mValue is ConstantInt))
					AsmError(scope $"value out of range for constraint '{operand.mCode}'");
				else if (operand.mKind == .Immediate)
					AsmError(scope $"constraint '{operand.mCode}' expects an integer constant expression");
				else
					AsmError(scope $"invalid operand for inline asm constraint '{operand.mCode}'");
			}
			if (mError != null)
				return .();
		}
		// Without effects it only matters if somebody uses the results.
		if (!isBranch && !source.mSideEffect && !call.mType.IsVoid && !call.HasUses)
		{
			bool usesMemory = false;
			for (let operand in operands)
				usesMemory |= (operand.mKind == .Memory) || operand.mConstraint.mIsIndirect;
			if (!usesMemory)
				return UndefParts(call.mType);
		}
		for (let input in inputs)
			CopyTo(input.dest, input.source);

		let inst = Emit(isBranch ? X86.INLINEASM_BR : X86.INLINEASM);
		inst.mIsVolatile = true;
		inst.Add(.Asm(source));
		bool definesFlags = false;
		for (let operand in operands)
		{
			let constraint = operand.mConstraint;
			if (constraint.mKind == .Clobber)
			{
				for (let register in operand.mRegisters)
					inst.Def(register, .ImplicitDefine | .EarlyClobber);
				continue;
			}
			if (constraint.mKind == .Label)
			{
				inst.Imm(AsmOperandInfo(.Immediate, 1).Encoded);
				inst.Add(.Block(mBlocks[operand.mLabel]));
				continue;
			}
			switch (operand.mKind)
			{
			case .Memory:
				inst.Imm(AsmOperandInfo(.Memory, X86.AddrNumOperands).Encoded);
				AddAddress(inst, operand.mAddress);
			case .Immediate, .Other:
				if (operand.mCondition >= 0)
				{
					// Takes a number, but cannot be printed.
					inst.Imm(AsmOperandInfo(.Register, 0).Encoded);
					definesFlags = true;
					continue;
				}
				inst.Imm(AsmOperandInfo(.Immediate, 1).Encoded);
				inst.Add(operand.mOperand);
			default:
				inst.Imm(AsmOperandInfo(.Register, operand.mRegisters.Count).Encoded);
				for (let register in operand.mRegisters)
				{
					MachineOperand machineOperand = (constraint.mKind == .Output) ? .Def(register) : .Use(register);
					machineOperand.IsEarlyClobber = constraint.mIsEarlyClobber;
					inst.Add(machineOperand);
				}
			}
		}
		// Behind the numbered operands.
		if (definesFlags)
			inst.ImplicitDef((MCRegister)X86.EFLAGS);
		if (isBranch)
		{
			let start = mBlock;
			for (let operand in operands)
			{
				if (operand.mLabel != null)
					AddEdge(start, mBlocks[operand.mLabel]);
			}
			let next = StartBlock();
			AddEdge(start, next);
		}

		// First save the registers, then the flags, and only then compute.
		let outputs = scope List<Span<Register>>();
		for (let operand in operands)
		{
			let saved = Allocate((operand.mConstraint.mKind == .Output) ? operand.mRegisters.Count : 0);
			outputs.Add(saved);
			for (int i < saved.Length)
			{
				saved[i] = mFunc.CreateVirtual(GetClassFor(operand.mRegisters[i], operand.mRegisterType));
				CopyTo(saved[i], operand.mRegisters[i]);
			}
		}
		for (let operand in operands)
		{
			if (operand.mCondition >= 0)
				outputs[@operand.Index] = Single(EmitSetCC(operand.mCondition));
		}
		let results = scope List<Register>();
		for (let operand in operands)
		{
			let saved = outputs[@operand.Index];
			if (saved.IsEmpty)
				continue;
			let parts = (operand.mCondition >= 0) ? Resize(saved, 8, BitsOf(operand.mType), false) : FinishAsmOutput(saved, operand.mType);
			if (operand.mConstraint.mIsIndirect)
				StoreValue(parts, operand.mType, operand.mAddress);
			else
			{
				for (let part in parts)
					results.Add(part);
			}
		}
		return ToSpan(results);
	}
}
