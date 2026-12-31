// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.Target;

namespace bllc;

/// Computes nodes that only need their operands and memory.
static class GraphEvaluator
{
	static int Count(EVT type) => type.IsVector ? type.Count : 1;

	public static bool Compare(APInt* slots, GraphNode.Input a, GraphNode.Input b, int lane, CondCode condition)
	{
		let lhs = slots[a.mSlot + lane];
		let rhs = slots[b.mSlot + lane];
		if (a.mType.IsFloatingPoint)
		{
			let kind = a.mType.FloatKind;
			// The conditions are sets of results: equal, greater, less, unordered.
			let bits = (int)condition;
			switch (APFloat(kind, lhs).Compare(.(kind, rhs)))
			{
			case .Equal: return (bits & 1) != 0;
			case .Greater: return (bits & 2) != 0;
			case .Less: return (bits & 4) != 0;
			case .Unordered: return (bits & 8) != 0;
			}
		}
		switch (condition)
		{
		case .SETEQ, .SETUEQ: return lhs == rhs;
		case .SETNE, .SETUNE: return lhs != rhs;
		case .SETLT: return lhs.SLt(rhs);
		case .SETLE: return lhs.SLe(rhs);
		case .SETGT: return lhs.SGt(rhs);
		case .SETGE: return lhs.SGe(rhs);
		case .SETULT: return lhs.ULt(rhs);
		case .SETULE: return lhs.ULe(rhs);
		case .SETUGT: return lhs.UGt(rhs);
		case .SETUGE: return lhs.UGe(rhs);
		case .SETTRUE, .SETTRUE2: return true;
		case .SETFALSE, .SETFALSE2: return false;
		default: Runtime.FatalError("wrong condition for integers");
		}
	}

	static int Address(APInt* slots, GraphNode node, int index) => (int)slots[node.mInputs[index].mSlot].ZExtValue;

	static APInt Extend(APInt value, int width, LoadExtType kind) => (kind == .SExtLoad) ? value.SExtOrTrunc(width) : value.ZExtOrTrunc(width);

	/// An element of a load, whose type in memory may be smaller.
	static APInt Load(uint8* memory, int lane, EVT memoryVT, EVT type, LoadExtType kind)
	{
		let value = GraphInterpreter.ReadBits(memory, lane * memoryVT.ScalarBits, memoryVT.ScalarBits);
		if (type.IsFloatingPoint && (memoryVT.ScalarBits != type.ScalarBits))
			return APFloat(memoryVT.FloatKind, value).Convert(type.FloatKind).mBits;
		return Extend(value, type.ScalarBits, kind);
	}

	static APInt Stored(APInt value, EVT type, EVT memoryVT)
	{
		if (type.IsFloatingPoint && (memoryVT.ScalarBits != type.ScalarBits))
			return APFloat(type.FloatKind, value).Convert(memoryVT.FloatKind).mBits;
		return value.ZExtOrTrunc(memoryVT.ScalarBits);
	}

	static APInt Shift(int32 opcode, APInt value, APInt amount)
	{
		// More than the width gives poison, which may be anything.
		if ((amount.ActiveBits > 32) || ((int)amount.ZExtValue >= value.Width))
			return .Zero(value.Width);
		let bits = (int)amount.ZExtValue;
		return (opcode == ISD.SHL) ? value.Shl(bits) : ((opcode == ISD.SRL) ? value.LShr(bits) : value.AShr(bits));
	}

	static APInt Binary(int32 opcode, APInt a, APInt b, ref bool isKnown)
	{
		switch (opcode)
		{
		case ISD.ADD, ISD.PTRADD: return a + ((a.Width == b.Width) ? b : b.SExtOrTrunc(a.Width));
		case ISD.SUB: return a - b;
		case ISD.MUL: return a * b;
		case ISD.UDIV: return a.UDiv(b);
		case ISD.UREM: return a.URem(b);
		case ISD.SDIV: return a.SDiv(b);
		case ISD.SREM: return a.SRem(b);
		case ISD.AND: return a & b;
		case ISD.OR: return a | b;
		case ISD.XOR: return a ^ b;
		case ISD.SHL, ISD.SRL, ISD.SRA: return Shift(opcode, a, b);
		case ISD.ROTL: return a.RotL((int)b.URem(.(b.Width, (uint64)a.Width)).ZExtValue);
		case ISD.ROTR: return a.RotR((int)b.URem(.(b.Width, (uint64)a.Width)).ZExtValue);
		case ISD.SMIN: return .SMin(a, b);
		case ISD.SMAX: return .SMax(a, b);
		case ISD.UMIN: return .UMin(a, b);
		case ISD.UMAX: return .UMax(a, b);
		case ISD.SADDSAT: return a.SAddSat(b);
		case ISD.UADDSAT: return a.UAddSat(b);
		case ISD.SSUBSAT: return a.SSubSat(b);
		case ISD.USUBSAT: return a.USubSat(b);
		case ISD.SSHLSAT: return a.SShlSat(b);
		case ISD.USHLSAT: return a.UShlSat(b);
		case ISD.MULHS: return APIntOps.MulHS(a, b);
		case ISD.MULHU: return APIntOps.MulHU(a, b);
		case ISD.ABDS: return APIntOps.Abds(a, b);
		case ISD.ABDU: return APIntOps.Abdu(a, b);
		case ISD.AVGFLOORS: return APIntOps.AvgFloorS(a, b);
		case ISD.AVGFLOORU: return APIntOps.AvgFloorU(a, b);
		case ISD.AVGCEILS: return APIntOps.AvgCeilS(a, b);
		case ISD.AVGCEILU: return APIntOps.AvgCeilU(a, b);
		default:
			isKnown = false;
			return a;
		}
	}

	/// What the processor makes when there was none before is negative.
	static APInt WithNaN(APFloat result, bool hadNaN) => (result.IsNaN && !hadNaN) ? APFloat.QuietNaN(result.mKind, true).mBits : result.mBits;

	static APFloat BinaryFloat(int32 opcode, APFloat a, APFloat b, ref bool isKnown)
	{
		switch (opcode)
		{
		case ISD.FADD: return a.Add(b);
		case ISD.FSUB: return a.Sub(b);
		case ISD.FMUL: return a.Mul(b);
		case ISD.FDIV: return a.Div(b);
		case ISD.FREM: return a.Rem(b);
		case ISD.FMINNUM: return APFloat.MinNum(a, b);
		case ISD.FMAXNUM: return APFloat.MaxNum(a, b);
		case ISD.FMINIMUM: return APFloat.Minimum(a, b);
		case ISD.FMAXIMUM: return APFloat.Maximum(a, b);
		case ISD.FMINIMUMNUM: return APFloat.MinimumNum(a, b);
		case ISD.FMAXIMUMNUM: return APFloat.MaximumNum(a, b);
		default:
			isKnown = false;
			return a;
		}
	}

	static APInt Unary(int32 opcode, APInt a, ref bool isKnown)
	{
		let width = a.Width;
		switch (opcode)
		{
		case ISD.CTPOP: return .(width, (uint64)a.PopCount());
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF: return .(width, (uint64)a.CountLeadingZeros());
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF: return .(width, (uint64)a.CountTrailingZeros());
		case ISD.BSWAP: return a.ByteSwap();
		case ISD.BITREVERSE: return a.ReverseBits();
		case ISD.ABS: return a.Abs();
		default:
			isKnown = false;
			return a;
		}
	}

	static APFloat UnaryFloat(int32 opcode, APFloat a, ref bool isKnown)
	{
		switch (opcode)
		{
		case ISD.FNEG: return -a;
		case ISD.FABS: return a.Abs();
		case ISD.FSQRT: return a.Sqrt();
		case ISD.FCEIL: return a.RoundToIntegral(.TowardPositive);
		case ISD.FFLOOR: return a.RoundToIntegral(.TowardNegative);
		case ISD.FTRUNC: return a.RoundToIntegral(.TowardZero);
		case ISD.FRINT, ISD.FNEARBYINT, ISD.FROUNDEVEN: return a.RoundToIntegral(.NearestTiesToEven);
		case ISD.FROUND: return a.RoundToIntegral(.NearestTiesToAway);
		case ISD.FCANONICALIZE: return a.IsNaN ? a.Quieted() : a;
		default:
			isKnown = false;
			return a;
		}
	}

	static APInt ToInteger(APFloat value, int width, bool isSigned)
	{
		if (value.ToInt(width, isSigned) case .Ok(let result))
			return result;
		return .SignedMin(width);
	}

	static APInt ToIntegerSaturated(APFloat value, int width, bool isSigned)
	{
		if (value.IsNaN)
			return .Zero(width);
		if (value.ToInt(width, isSigned) case .Ok(let result))
			return result;
		if (value.IsNegative)
			return isSigned ? .SignedMin(width) : .Zero(width);
		return isSigned ? .SignedMax(width) : .AllOnes(width);
	}

	/// Returns false for nodes that it does not know.
	public static bool Run(APInt* slots, GraphNode node)
	{
		if (node.mResults.IsEmpty)
			return false;
		let type = node.Type;
		let opcode = node.mOpcode;
		if (opcode < 0)
			return false;
		let hasValue = node.mResults[0].mSlot >= 0;
		let count = hasValue ? Count(type) : 0;
		let width = hasValue ? type.ScalarBits : 0;
		APInt* result = hasValue ? &slots[node.mResults[0].mSlot] : null;
		APInt* In(int index) => &slots[node.mInputs[index].mSlot];

		switch (opcode)
		{
		case ISD.Constant, ISD.TargetConstant, ISD.ConstantFP, ISD.TargetConstantFP:
			result[0] = node.mConstant;
		case ISD.UNDEF, ISD.POISON:
			for (int i < count)
				result[i] = .Zero(width);
		case ISD.SIGN_EXTEND, ISD.ANY_EXTEND, ISD.ZERO_EXTEND, ISD.TRUNCATE:
			for (int i < count)
			{
				let value = In(0)[i];
				if (opcode == ISD.SIGN_EXTEND)
					result[i] = value.SExt(width);
				else
				{
					result[i] = value.ZExtOrTrunc(width);
					// Nobody may use the upper bits.
					if (opcode == ISD.ANY_EXTEND)
						result[i] = result[i] | .BitsSetFrom(width, value.Width);
				}
			}
		case ISD.SIGN_EXTEND_INREG:
			let small = node.mInputs[1].mNode.mMemoryVT.ScalarBits;
			for (int i < count)
				result[i] = In(0)[i].Trunc(small).SExt(width);
		case ISD.AssertSext, ISD.AssertZext:
			// This checks the promise.
			let small = node.mInputs[1].mNode.mMemoryVT.ScalarBits;
			for (int i < count)
			{
				result[i] = In(0)[i];
				let extended = (opcode == ISD.AssertSext) ? result[i].Trunc(small).SExt(width) : result[i].Trunc(small).ZExt(width);
				if (result[i] != extended)
				{
					Console.Error.WriteLine(scope $"bllc: interpreter: a value {result[i]} of type {type} does not have the bits that {ISD.GetName(opcode)} to {small} bits promises");
					Environment.Exit(1);
				}
			}
		case ISD.FREEZE, ISD.AssertAlign, ISD.MERGE_VALUES, ISD.AssertNoFPClass, ISD.ADDRSPACECAST:
			for (int j < node.mResults.Count)
			{
				if (node.mResults[j].mSlot < 0)
					continue;
				for (int i < Count(node.mResults[j].mType))
					slots[node.mResults[j].mSlot + i] = In(j)[i];
			}
		case ISD.BITCAST:
			let from = node.mInputs[0].mType;
			let memory = scope uint8[(type.Bits + 7) / 8 + 8]*;
			GraphInterpreter.WriteElements(memory, In(0), Count(from), from.ScalarBits);
			for (int i < count)
				result[i] = GraphInterpreter.ReadBits(memory, i * width, width);
		case ISD.BUILD_PAIR:
			result[0] = In(1)[0].Concat(In(0)[0]);
		case ISD.EXTRACT_ELEMENT:
			result[0] = In(0)[0].Extract(width, (int)In(1)[0].ZExtValue * width);
		case ISD.FP_EXTEND, ISD.FP_ROUND:
			for (int i < count)
				result[i] = APFloat(node.mInputs[0].mType.FloatKind, In(0)[i]).Convert(type.FloatKind).mBits;
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			for (int i < count)
				result[i] = APFloat.FromInt(type.FloatKind, In(0)[i], opcode == ISD.SINT_TO_FP).mBits;
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			for (int i < count)
				result[i] = ToInteger(.(node.mInputs[0].mType.FloatKind, In(0)[i]), width, opcode == ISD.FP_TO_SINT);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			let isSigned = opcode == ISD.FP_TO_SINT_SAT;
			let small = node.mInputs[1].mNode.mMemoryVT.ScalarBits;
			for (int i < count)
			{
				let value = ToIntegerSaturated(.(node.mInputs[0].mType.FloatKind, In(0)[i]), small, isSigned);
				result[i] = isSigned ? value.SExtOrTrunc(width) : value.ZExtOrTrunc(width);
			}
		case ISD.LRINT, ISD.LLRINT, ISD.LROUND, ISD.LLROUND:
			let mode = ((opcode == ISD.LROUND) || (opcode == ISD.LLROUND)) ? RoundingMode.NearestTiesToAway : RoundingMode.NearestTiesToEven;
			for (int i < count)
				result[i] = ToInteger(APFloat(node.mInputs[0].mType.FloatKind, In(0)[i]).RoundToIntegral(mode), width, true);
		case ISD.FCOPYSIGN:
			for (int i < count)
				result[i] = In(0)[i].WithBit(width - 1, In(1)[i].IsNegative);
		case ISD.FMA, ISD.FMAD, ISD.FMULADD:
			let kind = type.FloatKind;
			for (int i < count)
			{
				let a = APFloat(kind, In(0)[i]);
				let b = APFloat(kind, In(1)[i]);
				let c = APFloat(kind, In(2)[i]);
				result[i] = WithNaN((opcode == ISD.FMA) ? a.FusedMulAdd(b, c) : a.Mul(b).Add(c), a.IsNaN || b.IsNaN || c.IsNaN);
			}
		case ISD.FSHL, ISD.FSHR:
			for (int i < count)
			{
				let amount = (int)In(2)[i].URem(.(In(2)[i].Width, (uint64)width)).ZExtValue;
				let pair = In(0)[i].Concat(In(1)[i]);
				result[i] = pair.Extract(width, (opcode == ISD.FSHL) ? width - amount : amount);
			}
		case ISD.SADDO, ISD.UADDO, ISD.SSUBO, ISD.USUBO, ISD.SMULO, ISD.UMULO:
			for (int i < count)
			{
				bool overflow;
				let a = In(0)[i];
				let b = In(1)[i];
				APInt value;
				switch (opcode)
				{
				case ISD.SADDO: value = a.SAddOv(b, out overflow);
				case ISD.UADDO: value = a.UAddOv(b, out overflow);
				case ISD.SSUBO: value = a.SSubOv(b, out overflow);
				case ISD.USUBO: value = a.USubOv(b, out overflow);
				case ISD.SMULO: value = a.SMulOv(b, out overflow);
				default: value = a.UMulOv(b, out overflow);
				}
				result[i] = value;
				slots[node.mResults[1].mSlot + i] = .(node.mResults[1].mType.ScalarBits, overflow ? 1 : 0);
			}
		case ISD.SDIVREM, ISD.UDIVREM:
			let remainder = &slots[node.mResults[1].mSlot];
			for (int i < count)
			{
				let a = In(0)[i];
				let b = In(1)[i];
				result[i] = (opcode == ISD.SDIVREM) ? a.SDiv(b) : a.UDiv(b);
				remainder[i] = (opcode == ISD.SDIVREM) ? a.SRem(b) : a.URem(b);
			}
		case ISD.SMUL_LOHI, ISD.UMUL_LOHI:
			let high = &slots[node.mResults[1].mSlot];
			for (int i < count)
			{
				let a = In(0)[i];
				let b = In(1)[i];
				result[i] = a * b;
				high[i] = (opcode == ISD.SMUL_LOHI) ? APIntOps.MulHS(a, b) : APIntOps.MulHU(a, b);
			}
		case ISD.SMULFIX, ISD.UMULFIX:
			let scale = (int)In(2)[0].ZExtValue;
			for (int i < count)
			{
				let a = In(0)[i];
				let b = In(1)[i];
				let product = (opcode == ISD.SMULFIX) ? a.SExt(width * 2) * b.SExt(width * 2) : a.ZExt(width * 2) * b.ZExt(width * 2);
				result[i] = product.Extract(width, scale);
			}
		case ISD.SCMP, ISD.UCMP:
			for (int i < count)
			{
				let order = (opcode == ISD.SCMP) ? In(0)[i].SCompare(In(1)[i]) : In(0)[i].UCompare(In(1)[i]);
				result[i] = (order == 0) ? .Zero(width) : ((order < 0) ? .AllOnes(width) : .One(width));
			}
		case ISD.SETCC:
			// True has all bits in vectors on x86.
			let isTrue = type.IsVector ? APInt.AllOnes(width) : APInt.One(width);
			for (int i < count)
				result[i] = Compare(slots, node.mInputs[0], node.mInputs[1], i, node.mInputs[2].mNode.mCondition) ? isTrue : .Zero(width);
		case ISD.SELECT:
			let chosen = In(In(0)[0][0] ? 1 : 2);
			for (int i < count)
				result[i] = chosen[i];
		case ISD.VSELECT:
			for (int i < count)
				result[i] = In(In(0)[i][0] ? 1 : 2)[i];
		case ISD.SELECT_CC:
			let chosen = In(Compare(slots, node.mInputs[0], node.mInputs[1], 0, node.mInputs[4].mNode.mCondition) ? 2 : 3);
			for (int i < count)
				result[i] = chosen[i];
		case ISD.IS_FPCLASS:
			let test = (int)In(1)[0].ZExtValue;
			for (int i < count)
				result[i] = .(width, ((test & ClassOf(.(node.mInputs[0].mType.FloatKind, In(0)[i]))) != 0) ? 1 : 0);

		// Vectors
		case ISD.BUILD_VECTOR:
			for (int i < count)
				result[i] = In(i)[0].ZExtOrTrunc(width);
		case ISD.SPLAT_VECTOR:
			for (int i < count)
				result[i] = In(0)[0].ZExtOrTrunc(width);
		case ISD.SCALAR_TO_VECTOR:
			for (int i < count)
				result[i] = (i == 0) ? In(0)[0].ZExtOrTrunc(width) : .Zero(width);
		case ISD.CONCAT_VECTORS:
			let part = Count(node.mInputs[0].mType);
			for (int i < count)
				result[i] = In(i / part)[i % part];
		case ISD.EXTRACT_SUBVECTOR:
			let first = (int)In(1)[0].ZExtValue;
			for (int i < count)
				result[i] = In(0)[first + i];
		case ISD.INSERT_SUBVECTOR:
			let first = (int)In(2)[0].ZExtValue;
			let part = Count(node.mInputs[1].mType);
			for (int i < count)
				result[i] = ((i >= first) && (i < first + part)) ? In(1)[i - first] : In(0)[i];
		case ISD.EXTRACT_VECTOR_ELT:
			let index = In(1)[0].LimitedValue();
			result[0] = (index < (.)Count(node.mInputs[0].mType)) ? In(0)[(int)index].ZExtOrTrunc(width) : .Zero(width);
		case ISD.INSERT_VECTOR_ELT:
			let index = In(2)[0].LimitedValue();
			for (int i < count)
				result[i] = ((uint64)i == index) ? In(1)[0].ZExtOrTrunc(width) : In(0)[i];
		case ISD.VECTOR_SHUFFLE:
			for (int i < count)
			{
				let from = node.mMask[i];
				result[i] = (from < 0) ? .Zero(width) : ((from < count) ? In(0)[from] : In(1)[from - count]);
			}
		case ISD.VECTOR_REVERSE:
			for (int i < count)
				result[i] = In(0)[count - 1 - i];
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN,
			ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN:
			int32 step;
			switch (opcode)
			{
			case ISD.VECREDUCE_ADD: step = ISD.ADD;
			case ISD.VECREDUCE_MUL: step = ISD.MUL;
			case ISD.VECREDUCE_AND: step = ISD.AND;
			case ISD.VECREDUCE_OR: step = ISD.OR;
			case ISD.VECREDUCE_XOR: step = ISD.XOR;
			case ISD.VECREDUCE_SMAX: step = ISD.SMAX;
			case ISD.VECREDUCE_SMIN: step = ISD.SMIN;
			case ISD.VECREDUCE_UMAX: step = ISD.UMAX;
			default: step = ISD.UMIN;
			}
			var total = In(0)[0];
			bool isKnown = true;
			for (int i = 1; i < Count(node.mInputs[0].mType); i++)
				total = Binary(step, total, In(0)[i], ref isKnown);
			result[0] = total.ZExtOrTrunc(width);
		case X86ISD.MOVMSK:
			let signs = node.mInputs[0].mType;
			var mask = APInt.Zero(width);
			for (int i < Count(signs))
			{
				if (In(0)[i][signs.ScalarBits - 1])
					mask = mask | APInt(width, 1UL << i);
			}
			result[0] = mask;
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI:
			// Shifts by a constant. Unlike those of ISD they allow any distance.
			let isArithmetic = node.mOpcode == X86ISD.VSRAI;
			let distance = (int)Math.Min(In(1)[0].ZExtValue, (uint64)(isArithmetic ? width - 1 : width));
			for (int i < count)
			{
				let value = In(0)[i];
				if (isArithmetic)
					result[i] = value.AShr(distance);
				else if (distance == width)
					result[i] = APInt.Zero(width);
				else
					result[i] = (node.mOpcode == X86ISD.VSHLI) ? value.Shl(distance) : value.LShr(distance);
			}

		// Memory
		case ISD.LOAD, ISD.ATOMIC_LOAD:
			let memory = (uint8*)(void*)Address(slots, node, 1);
			for (int i < count)
				result[i] = Load(memory, i, node.mMemoryVT, type, node.mExtension);
		case ISD.STORE, ISD.ATOMIC_STORE:
			let value = node.mInputs[1];
			let memory = (uint8*)(void*)Address(slots, node, 2);
			let lanes = Count(value.mType);
			let stored = scope APInt[lanes]*;
			for (int i < lanes)
				stored[i] = Stored(In(1)[i], value.mType, node.mMemoryVT);
			GraphInterpreter.WriteElements(memory, stored, lanes, node.mMemoryVT.ScalarBits);
			// Bits of whole bytes above the value are zero, as they are for types like i100.
			for (int offset = (lanes * node.mMemoryVT.ScalarBits + 7) / 8; offset < (int)node.mMemoryVT.StoreSize; offset++)
				memory[offset] = 0;
		case ISD.MLOAD:
			let memory = (uint8*)(void*)Address(slots, node, 1);
			for (int i < count)
				result[i] = In(3)[i][0] ? Load(memory, i, node.mMemoryVT, type, node.mExtension) : In(4)[i];
		case ISD.MSTORE:
			let memory = (uint8*)(void*)Address(slots, node, 2);
			let value = node.mInputs[1].mType;
			for (int i < Count(value))
			{
				if (In(4)[i][0])
				{
					var stored = Stored(In(1)[i], value, node.mMemoryVT);
					GraphInterpreter.WriteElements(memory + i * node.mMemoryVT.ScalarBits / 8, &stored, 1, node.mMemoryVT.ScalarBits);
				}
			}
		case ISD.ATOMIC_CMP_SWAP, ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS:
			let memory = (uint8*)(void*)Address(slots, node, 1);
			let old = Load(memory, 0, node.mMemoryVT, node.mMemoryVT, .NonExtLoad);
			let bits = node.mMemoryVT.ScalarBits;
			let isEqual = old == In(2)[0].ZExtOrTrunc(bits);
			if (isEqual)
				GraphInterpreter.WriteElements(memory, In(3), 1, bits);
			result[0] = old.ZExtOrTrunc(width);
			if (opcode == ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS)
				slots[node.mResults[1].mSlot] = .(node.mResults[1].mType.ScalarBits, isEqual ? 1 : 0);
		case ISD.ATOMIC_SWAP, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND,
			ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX:
			let memory = (uint8*)(void*)Address(slots, node, 1);
			let old = Load(memory, 0, node.mMemoryVT, node.mMemoryVT, .NonExtLoad);
			let operand = In(2)[0].ZExtOrTrunc(node.mMemoryVT.ScalarBits);
			APInt updated;
			switch (opcode)
			{
			case ISD.ATOMIC_SWAP: updated = operand;
			case ISD.ATOMIC_LOAD_ADD: updated = old + operand;
			case ISD.ATOMIC_LOAD_SUB: updated = old - operand;
			case ISD.ATOMIC_LOAD_AND: updated = old & operand;
			case ISD.ATOMIC_LOAD_OR: updated = old | operand;
			case ISD.ATOMIC_LOAD_XOR: updated = old ^ operand;
			case ISD.ATOMIC_LOAD_NAND: updated = ~(old & operand);
			case ISD.ATOMIC_LOAD_MIN: updated = .SMin(old, operand);
			case ISD.ATOMIC_LOAD_MAX: updated = .SMax(old, operand);
			case ISD.ATOMIC_LOAD_UMIN: updated = .UMin(old, operand);
			default: updated = .UMax(old, operand);
			}
			GraphInterpreter.WriteElements(memory, &updated, 1, updated.Width);
			result[0] = old.ZExtOrTrunc(width);
		default:
			if (!hasValue || node.mInputs.IsEmpty || (node.mInputs[0].mSlot < 0))
				return false;
			bool isKnown = true;
			for (int i < count)
			{
				if (node.mInputs.Count >= 2)
				{
					if (node.mInputs[1].mSlot < 0)
						return false;
					if (type.IsFloatingPoint)
					{
						let a = APFloat(type.FloatKind, In(0)[i]);
						let b = APFloat(type.FloatKind, In(1)[i]);
						result[i] = WithNaN(BinaryFloat(opcode, a, b, ref isKnown), a.IsNaN || b.IsNaN);
					}
					else
						result[i] = Binary(opcode, In(0)[i], In(1)[i], ref isKnown);
				}
				else if (type.IsFloatingPoint)
				{
					let a = APFloat(type.FloatKind, In(0)[i]);
					result[i] = WithNaN(UnaryFloat(opcode, a, ref isKnown), a.IsNaN);
				}
				else
					result[i] = Unary(opcode, In(0)[i], ref isKnown);
				if (!isKnown)
					return false;
			}
		}
		return true;
	}

	/// A bit of FPClassTest.
	static int ClassOf(APFloat value)
	{
		if (value.IsNaN)
			return value.IsSignaling ? 1 : 2;
		int distance = 3;
		if (value.IsInfinity)
			distance = 0;
		else if (value.IsZero)
			distance = 3;
		else
			distance = value.IsDenormal ? 2 : 1;
		return value.IsNegative ? (4 << distance) : (0x200 >> distance);
	}
}
