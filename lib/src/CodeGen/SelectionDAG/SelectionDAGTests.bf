// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of nothing: random graphs, whose folded nodes and analyses are checked against values that are computed on the side
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.Target;

namespace BeefLLVM.CodeGen;

class SelectionDAGTests
{
	class TestMachine : TargetMachine
	{
	}

	class TestLowering : TargetLowering
	{
		public this(TargetMachine machine) : base(machine, X86MCTargetDesc.RegisterInfo, false)
		{
		}
	}

	/// How often the leaves of a graph get other values.
	const int cSamples = 12;

	/// What a value is for each sample, element by element.
	class Sampled
	{
		public SDValue mValue;
		public List<APInt> mElements = new .() ~ delete _;

		public int Count => mElements.Count / cSamples;
		public APInt Get(int sample, int element) => mElements[sample * Count + element];
	}

	readonly SelectionDAG mDAG;
	readonly Random mRandom;
	readonly List<Sampled> mValues = new .() ~ DeleteContainerAndItems!(_);
	readonly List<Sampled> mLeaves = new .() ~ delete _;

	this(SelectionDAG dag, Random random)
	{
		mDAG = dag;
		mRandom = random;
	}

	static int CountOf(EVT type) => type.IsVector ? type.Count : 1;

	Sampled Add(SDValue value)
	{
		let result = new Sampled();
		result.mValue = value;
		mValues.Add(result);
		return result;
	}

	APInt RandomBits(int width)
	{
		// Values at the limits are more interesting.
		switch (mRandom.Next(5))
		{
		case 0: return APInt(width, (uint64)mRandom.Next(4)).ZExtOrTrunc(width);
		case 1: return APInt.AllOnes(width).Shl(mRandom.Next(width));
		case 2: return APInt.SignedMin(width).LShr(mRandom.Next(width));
		default: return APInt(64, (uint64)mRandom.Next(int32.MaxValue) &* 0x9E3779B97F4A7C15UL).LShr(17).ZExtOrTrunc(width);
		}
	}

	void AddLeaf(EVT type)
	{
		let result = Add(mDAG.GetCopyFromReg(mDAG.EntryNode, .(), Register((uint32)(mLeaves.Count + 1)), type));
		for (int i < cSamples * CountOf(type))
			result.mElements.Add(RandomBits(type.ScalarBits));
		mLeaves.Add(result);
	}

	Sampled AddConstant(EVT type, bool isSplat)
	{
		let elements = scope List<SDValue>();
		let bits = scope List<APInt>();
		for (int i < CountOf(type))
		{
			bits.Add((isSplat && (i > 0)) ? bits[0] : RandomBits(type.ScalarBits));
			elements.Add(mDAG.GetConstant(bits[i], .(), type.Scalar));
		}
		let result = Add(type.IsVector ? mDAG.GetBuildVector(type, .(), elements) : elements[0]);
		for (int sample < cSamples)
			result.mElements.AddRange(bits);
		return result;
	}

	Sampled Pick(EVT type)
	{
		let fitting = scope List<Sampled>();
		for (let value in mValues)
		{
			if (value.mValue.Type == type)
				fitting.Add(value);
		}
		if (fitting.IsEmpty || (mRandom.Next(4) == 0))
			return AddConstant(type, mRandom.Next(2) == 0);
		// The newest ones more often, for deep graphs.
		return fitting[fitting.Count - 1 - Math.Min(mRandom.Next(fitting.Count), mRandom.Next(fitting.Count))];
	}

	static APInt Unary(int32 opcode, APInt a)
	{
		switch (opcode)
		{
		case ISD.ABS: return a.IsNegative ? -a : a;
		case ISD.CTPOP: return APInt(32, (uint64)a.PopCount()).ZExtOrTrunc(a.Width);
		case ISD.CTLZ: return APInt(32, (uint64)a.CountLeadingZeros()).ZExtOrTrunc(a.Width);
		case ISD.CTTZ: return APInt(32, (uint64)a.CountTrailingZeros()).ZExtOrTrunc(a.Width);
		case ISD.BITREVERSE: return a.ReverseBits();
		case ISD.BSWAP: return a.ByteSwap();
		case ISD.FREEZE: return a;
		default: Runtime.FatalError(scope $"no unary operation: {opcode}");
		}
	}

	static APInt Convert(int32 opcode, APInt a, int width) => (opcode == ISD.SIGN_EXTEND) ? a.SExt(width) : ((opcode == ISD.TRUNCATE) ? a.Trunc(width) : a.ZExt(width));

	static bool Compare(CondCode condition, APInt a, APInt b)
	{
		switch (condition)
		{
		case .SETEQ: return a == b;
		case .SETNE: return a != b;
		case .SETULT: return a.ULt(b);
		case .SETULE: return !b.ULt(a);
		case .SETUGT: return b.ULt(a);
		case .SETUGE: return !a.ULt(b);
		case .SETLT: return a.SLt(b);
		case .SETLE: return !b.SLt(a);
		case .SETGT: return b.SLt(a);
		case .SETGE: return !a.SLt(b);
		default: Runtime.FatalError(scope $"no comparison of integers: {condition}");
		}
	}

	const CondCode[?] cConditions = .(.SETEQ, .SETNE, .SETULT, .SETULE, .SETUGT, .SETUGE, .SETLT, .SETLE, .SETGT, .SETGE);
	const int32[?] cBinary = .(ISD.ADD, ISD.SUB, ISD.MUL, ISD.AND, ISD.OR, ISD.XOR, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT,
		ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU, ISD.ABDS, ISD.ABDU, ISD.MULHS, ISD.MULHU);
	const int32[?] cShifts = .(ISD.SHL, ISD.SRL, ISD.SRA, ISD.ROTL, ISD.ROTR);
	const int32[?] cDivisions = .(ISD.UDIV, ISD.UREM, ISD.SDIV, ISD.SREM);
	const int32[?] cUnary = .(ISD.ABS, ISD.CTPOP, ISD.CTLZ, ISD.CTTZ, ISD.BITREVERSE, ISD.BSWAP, ISD.FREEZE);

	Sampled AddBinary(int32 opcode, Sampled a, Sampled b)
	{
		let result = Add(mDAG.GetNode(opcode, .(), a.mValue.Type, a.mValue, b.mValue));
		for (int i < a.mElements.Count)
			result.mElements.Add(SelectionDAG.[Friend]FoldValue(opcode, a.mElements[i], b.mElements[i]).Value);
		return result;
	}

	Sampled AddSplat(EVT type, uint64 value)
	{
		let result = Add(mDAG.GetConstant(value, .(), type));
		for (int i < cSamples * CountOf(type))
			result.mElements.Add(APInt(type.ScalarBits, value));
		return result;
	}

	/// One more operation on values that exist.
	void Grow(EVT type)
	{
		let width = type.ScalarBits;
		let count = CountOf(type);
		EVT OfWidth(int newWidth) => type.IsVector ? EVT.Vector(EVT.Integer(newWidth), count) : EVT.Integer(newWidth);
		switch (mRandom.Next(12))
		{
		case 0, 1, 2:
			AddBinary(cBinary[mRandom.Next(cBinary.Count)], Pick(type), Pick(type));
		case 3:
			// Amounts that are too large are undefined.
			let value = Pick(type);
			AddBinary(cShifts[mRandom.Next(cShifts.Count)], value, AddBinary(ISD.AND, Pick(type), AddSplat(type, (uint64)width - 1)));
		case 4:
			let opcode = cDivisions[mRandom.Next(cDivisions.Count)];
			var divisor = Pick(type);
			// -1 could overflow.
			if ((opcode == ISD.SDIV) || (opcode == ISD.SREM))
				divisor = AddBinary(ISD.AND, divisor, AddSplat(type, 15));
			AddBinary(opcode, Pick(type), AddBinary(ISD.OR, divisor, AddSplat(type, 1)));
		case 5:
			let opcode = cUnary[mRandom.Next(cUnary.Count)];
			if ((opcode == ISD.BSWAP) && (width == 8))
				return;
			let a = Pick(type);
			let result = Add(mDAG.GetNode(opcode, .(), type, a.mValue));
			for (let element in a.mElements)
				result.mElements.Add(Unary(opcode, element));
		case 6:
			if (width == 8)
				return;
			let opcode = (mRandom.Next(2) == 0) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			let a = Pick(OfWidth(width / 2));
			let result = Add(mDAG.GetNode(opcode, .(), type, a.mValue));
			for (let element in a.mElements)
				result.mElements.Add(Convert(opcode, element, width));
		case 7:
			if (width == 32)
				return;
			let a = Pick(OfWidth(width * 2));
			let result = Add(mDAG.GetNode(ISD.TRUNCATE, .(), type, a.mValue));
			for (let element in a.mElements)
				result.mElements.Add(element.Trunc(width));
		case 8, 9:
			let condition = cConditions[mRandom.Next(cConditions.Count)];
			let a = Pick(type);
			let b = Pick(type);
			let ifTrue = Pick(type);
			let ifFalse = Pick(type);
			let compared = Add(mDAG.GetSetCC(.(), OfWidth(1), a.mValue, b.mValue, condition));
			let result = Add(mDAG.GetSelect(.(), type, compared.mValue, ifTrue.mValue, ifFalse.mValue));
			for (int i < a.mElements.Count)
			{
				let isTrue = Compare(condition, a.mElements[i], b.mElements[i]);
				compared.mElements.Add(APInt(1, isTrue ? 1 : 0));
				result.mElements.Add((isTrue ? ifTrue : ifFalse).mElements[i]);
			}
		case 10:
			if (!type.IsVector)
			{
				let vector = Pick(EVT.Vector(type, 4));
				let index = mRandom.Next(4);
				let result = Add(mDAG.GetExtractVectorElt(.(), type, vector.mValue, index));
				for (int sample < cSamples)
					result.mElements.Add(vector.Get(sample, index));
				return;
			}
			let a = Pick(type);
			let b = Pick(type);
			int32[] mask = scope .[count];
			for (var index in ref mask)
				index = (int32)mRandom.Next(count * 2);
			let result = Add(mDAG.GetVectorShuffle(type, .(), a.mValue, b.mValue, mask));
			for (int sample < cSamples)
			{
				for (let index in mask)
					result.mElements.Add((index < count) ? a.Get(sample, index) : b.Get(sample, index - count));
			}
		default:
			if (!type.IsVector)
				return;
			if (mRandom.Next(2) == 0)
			{
				let a = Pick(type);
				let element = Pick(type.Scalar);
				let index = mRandom.Next(count);
				let result = Add(mDAG.GetInsertVectorElt(.(), a.mValue, element.mValue, index));
				for (int sample < cSamples)
				{
					for (int i < count)
						result.mElements.Add((i == index) ? element.Get(sample, 0) : a.Get(sample, i));
				}
				return;
			}
			let parts = scope List<Sampled>();
			let values = scope List<SDValue>();
			for (int i < count)
			{
				parts.Add(Pick(type.Scalar));
				values.Add(parts[i].mValue);
			}
			let result = Add(mDAG.GetBuildVector(type, .(), values));
			for (int sample < cSamples)
			{
				for (let part in parts)
					result.mElements.Add(part.Get(sample, 0));
			}
		}
	}

	/// The value of a node by its operands, as they are after folding.
	void Evaluate(SDValue value, int sample, List<APInt> results, Dictionary<SDNode, List<APInt>> known)
	{
		if (known.TryGetValue(value.mNode, let earlier))
		{
			results.AddRange(earlier);
			return;
		}
		let operands = scope List<List<APInt>>();
		defer { ClearAndDeleteItems!(operands); }
		if (value.Opcode != ISD.CopyFromReg)
		{
			for (let operand in value.mNode.Operands)
			{
				let list = new List<APInt>();
				operands.Add(list);
				if (operand.Opcode != ISD.CONDCODE)
					Evaluate(operand, sample, list, known);
			}
		}
		let type = value.Type;
		let width = type.ScalarBits;
		let count = CountOf(type);
		for (int i < count)
		{
			switch (value.Opcode)
			{
			case ISD.CopyFromReg:
				let register = ((RegisterSDNode)value[1].mNode).mRegister;
				results.Add(mLeaves[(int)register.mID - 1].Get(sample, i));
			case ISD.UNDEF, ISD.POISON:
				// The operand of a shuffle that takes nothing from it. Another value each time, so that a use shows.
				results.Add(RandomBits(width));
			case ISD.Constant:
				results.Add(((ConstantSDNode)value.mNode).APIntValue);
			case ISD.BUILD_VECTOR:
				results.Add(operands[i][0].ZExtOrTrunc(width));
			case ISD.EXTRACT_VECTOR_ELT:
				results.Add(operands[0][(int)operands[1][0].ZExtValue].ZExtOrTrunc(width));
			case ISD.INSERT_VECTOR_ELT:
				results.Add((i == (int)operands[2][0].ZExtValue) ? operands[1][0].ZExtOrTrunc(width) : operands[0][i]);
			case ISD.VECTOR_SHUFFLE:
				let index = ((ShuffleVectorSDNode)value.mNode).Mask[i];
				// Undefined elements were asked for by nobody here.
				if (index < 0)
					Runtime.FatalError("undefined element in a shuffle");
				results.Add((index < count) ? operands[0][index] : operands[1][index - count]);
			case ISD.SETCC:
				results.Add(APInt(width, Compare(((CondCodeSDNode)value[2].mNode).mCondition, operands[0][i], operands[1][i]) ? 1 : 0));
			case ISD.SELECT:
				results.Add(operands[operands[0][0].IsZero ? 2 : 1][i]);
			case ISD.VSELECT:
				results.Add(operands[operands[0][i].IsZero ? 2 : 1][i]);
			case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.TRUNCATE:
				results.Add(Convert(value.Opcode, operands[0][i], width));
			case ISD.ABS, ISD.CTPOP, ISD.CTLZ, ISD.CTTZ, ISD.BITREVERSE, ISD.BSWAP, ISD.FREEZE:
				results.Add(Unary(value.Opcode, operands[0][i]));
			default:
				if (operands.Count != 2)
					Runtime.FatalError(scope $"no operation for opcode {value.Opcode}");
				results.Add(SelectionDAG.[Friend]FoldValue(value.Opcode, operands[0][i], operands[1][i]).Value);
			}
		}
		known[value.mNode] = new List<APInt>(results.GetEnumerator());
	}

	void Check(int seed)
	{
		void Fail(Sampled value, StringView what)
		{
			Runtime.FatalError(scope $"seed {seed}: {what} of opcode {value.mValue.Opcode}, value {mValues.IndexOf(value)}");
		}
		for (int sample < cSamples)
		{
			let known = scope Dictionary<SDNode, List<APInt>>();
			for (let value in mValues)
			{
				let results = scope:: List<APInt>();
				Evaluate(value.mValue, sample, results, known);
				for (int i < value.Count)
				{
					if (results[i] != value.Get(sample, i))
						Fail(value, scope:: $"folding gives {results[i]} for {value.Get(sample, i)}");
				}
			}
			for (let list in known.Values)
				delete list;
		}
		for (let value in mValues)
		{
			let count = value.Count;
			for (int element = -1; element < count; element++)
			{
				let demanded = (element < 0) ? APInt.AllOnes(count) : APInt.OneBit(count, element);
				let bits = mDAG.ComputeKnownBits(value.mValue, demanded);
				let signBits = mDAG.ComputeNumSignBits(value.mValue, demanded);
				let isPower = (element < 0) && mDAG.IsKnownToBeAPowerOfTwo(value.mValue);
				let isNonZero = (element < 0) && mDAG.IsKnownNeverZero(value.mValue);
				APInt undefs = .Zero(count);
				let isSplat = mDAG.IsSplatValue(value.mValue, demanded, ref undefs);
				for (int sample < cSamples)
				{
					for (int i < count)
					{
						if (!demanded[i])
							continue;
						let actual = value.Get(sample, i);
						if (actual.Intersects(bits.mZero) || !bits.mOne.IsSubsetOf(actual))
							Fail(value, "wrong known bits");
						if (actual.NumSignBits < signBits)
							Fail(value, "too many sign bits");
						if (isPower && !actual.IsPowerOf2)
							Fail(value, "not a power of two");
						if (isNonZero && actual.IsZero)
							Fail(value, "zero");
						if (isSplat && (element < 0) && (actual != value.Get(sample, 0)))
							Fail(value, "not a splat");
					}
				}
			}
		}
		// Pairs, for overflow and common bits.
		for (int attempt < 20)
		{
			let a = mValues[mRandom.Next(mValues.Count)];
			let b = Pick(a.mValue.Type);
			let noCommon = mDAG.HaveNoCommonBitsSet(a.mValue, b.mValue);
			let unsignedAdd = mDAG.WillNotOverflowAdd(false, a.mValue, b.mValue);
			let signedAdd = mDAG.WillNotOverflowAdd(true, a.mValue, b.mValue);
			let unsignedSub = mDAG.WillNotOverflowSub(false, a.mValue, b.mValue);
			let signedSub = mDAG.WillNotOverflowSub(true, a.mValue, b.mValue);
			for (int i < a.mElements.Count)
			{
				let x = a.mElements[i];
				let y = b.mElements[i];
				if (noCommon && x.Intersects(y))
					Fail(a, "common bits");
				if (unsignedAdd && (x.UAddSat(y) != x + y))
					Fail(a, "unsigned overflow of an addition");
				if (signedAdd && (x.SAddSat(y) != x + y))
					Fail(a, "signed overflow of an addition");
				if (unsignedSub && (x.USubSat(y) != x - y))
					Fail(a, "unsigned overflow of a subtraction");
				if (signedSub && (x.SSubSat(y) != x - y))
					Fail(a, "signed overflow of a subtraction");
			}
		}
	}

	[Test]
	static void TestRandomGraphs()
	{
		let context = scope Context();
		let module = new Module(context, "test");
		module.mDataLayout.Parse(X86TargetMachine.cDataLayout, scope .()).Get();
		let source = module.AddFunction("f", context.GetFunction(context.VoidType, .()));
		let asmInfo = scope X86ELFMCAsmInfo();
		let mcContext = scope MCContext(asmInfo, X86MCTargetDesc.RegisterInfo);
		let subtarget = scope X86CodeGenSubtarget(scope X86Subtarget(source, null));
		let func = scope MachineFunction(source, mcContext, subtarget);
		let machine = scope TestMachine();
		let lowering = scope TestLowering(machine);
		let targetInfo = scope SelectionDAGTargetInfo();
		let dag = scope SelectionDAG(func, lowering, targetInfo, .Default);
		for (int seed < 1200)
		{
			dag.Clear();
			let test = scope SelectionDAGTests(dag, scope Random((int32)seed));
			EVT[?] types = .(MVT.i8, MVT.i16, MVT.i32, MVT.v4i8, MVT.v4i16, MVT.v4i32);
			for (let type in types)
				test.AddLeaf(type);
			for (int i < 25)
				test.Grow(types[test.mRandom.Next(types.Count)]);
			test.Check(seed);
		}
	}
}
