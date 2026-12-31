// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Random tests of the port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Builds small random graphs about vectors, makes them legal for X86 and checks that they still compute the same.
class X86LoweringFuzz
{
	public enum Kind
	{
		case Shuffle, BuildVector, Element, Select, Shift, Subvector, MaskShuffle, Horizontal, Permute, Parts;
	}

	class Machine : TargetMachine
	{
	}

	/// Takes operations whose lowering is not ported as legal ones.
	class Lowering : X86TargetLowering
	{
		public this(X86Subtarget features) : base(features)
		{
		}

		// A shift by an amount of another type cannot be selected.
		public override MVT GetScalarShiftAmountTy(DataLayout layout, EVT type) => .i8;

		public override SDValue LowerOperation(SDValue op, SelectionDAG dag)
		{
			switch (op.Opcode)
			{
			case ISD.BUILD_VECTOR, ISD.CONCAT_VECTORS, ISD.VECTOR_SHUFFLE, ISD.VECTOR_COMPRESS, ISD.VSELECT, ISD.EXTRACT_VECTOR_ELT, ISD.INSERT_VECTOR_ELT,
				ISD.INSERT_SUBVECTOR, ISD.EXTRACT_SUBVECTOR, ISD.SCALAR_TO_VECTOR, ISD.SHL, ISD.SRL, ISD.SRA, ISD.ConstantPool:
				return base.LowerOperation(op, dag);
			default: return op;
			}
		}
	}

	public static StringView[?] sFeatures = .("", "+sse3", "+ssse3", "+sse4a", "+sse4.1", "+avx", "+xop", "+avx2", "+avx2,+fast-variable-perlane-shuffle,+fast-variable-crosslane-shuffle",
		"+avx512f", "+avx512f,+avx512vl", "+avx512f,+avx512bw", "+avx512f,+avx512bw,+avx512vl,+avx512dq", "+avx512f,+avx512bw,+avx512vl,+avx512dq,+avx512vbmi,+avx512vbmi2",
		"+avx512fp16,+avx512vl", "+avx2,+gfni", "+avx512f,+avx512bw,+avx512vl,+gfni");
	const int cPointer = 128;

	readonly Random mRandom;
	readonly SelectionDAG mDAG;
	readonly MachineFunction mFunc;
	SDValue mChain;
	List<(int number, MVT type)> mRegisters = new .() ~ delete _;

	this(Random random, SelectionDAG dag, MachineFunction func)
	{
		mRandom = random;
		mDAG = dag;
		mFunc = func;
		mChain = dag.EntryNode;
	}

	bool Chance(int percent) => mRandom.Next(100) < percent;
	T Pick<T>(params Span<T> items) => items[mRandom.Next(items.Length)];

	SDValue Register(MVT type)
	{
		let register = mFunc.mRegInfo.CreateVirtual(mDAG.mTLI.GetRegClassFor(type));
		mRegisters.Add((register.mID, type));
		let copy = mDAG.GetCopyFromReg(mDAG.EntryNode, .(), register, type);
		return copy;
	}

	SDValue Load(MVT type, SDValue pointer, int offset)
	{
		let address = mDAG.GetNode(ISD.ADD, .(), MVT.i64, pointer, mDAG.GetConstant((uint64)offset, .(), MVT.i64));
		return mDAG.GetLoad(type, .(), mDAG.EntryNode, address, .(), Pick<uint64>(1, 4, 16, 64));
	}

	MVT RandomType(X86Subtarget features, bool only128 = false)
	{
		let sizes = scope List<int>()..Add(128);
		if (!only128)
		{
			if (features.HasAVX)
				sizes.Add(256);
			if (features.HasAVX512)
				sizes.Add(512);
		}
		let size = sizes[mRandom.Next(sizes.Count)];
		var element = Pick(MVT.i8, MVT.i8, MVT.i16, MVT.i16, MVT.i32, MVT.i64, MVT.f32, MVT.f64);
		if (features.HasFP16 && Chance(20))
			element = .f16;
		return .Vector(element, size / element.Bits);
	}

	/// Masks of the forms that the lowering looks for, or without any order.
	void RandomMask(int count, List<int32> mask)
	{
		mask.Clear();
		for (int i < count)
			mask.Add((.)i);
		for (int step < mRandom.Next(1, 4))
		{
			let old = scope List<int32>()..AddRange(mask);
			let unit = 1 << mRandom.Next(BitCount(count));
			let lane = Math.Min(count, unit << mRandom.Next(1, 4));
			let half = Math.Max(lane / 2, 1);
			let amount = mRandom.Next(count);
			let other = Pick(0, count);
			int32[16] pattern = ?;
			for (var item in ref pattern)
				item = (.)mRandom.Next(1 << 16);
			let form = mRandom.Next(16);
			for (int i < count)
			{
				let laneStart = i - (i % lane);
				int from = i;
				switch (form)
				{
				case 0: from = laneStart + ((i % lane) + amount) % lane;
				case 1: from = laneStart + (i % lane) / 2 + (((i & 1) != 0) ? other : 0);
				case 2: from = laneStart + half + (i % lane) / 2 + (((i & 1) != 0) ? other : 0);
				case 3: from = ((pattern[(i / unit) % 16] & 1) != 0) ? (i + count) : i;
				case 4: from = laneStart + pattern[(i % lane) % 16] % lane + (((pattern[(i % lane) % 16] >> 8) & 1) * other);
				case 5: from = (pattern[(i / unit) % 16] % (2 * count / unit)) * unit + (i % unit);
				case 6: from = (i + amount < count) ? (i + amount) : (i + amount - count + other);
				case 7: from = laneStart + (((i % lane) + amount < lane) ? ((i % lane) + amount) : ((i % lane) + (amount % lane) - lane + other + lane) % (2 * count));
				case 8: from = i / 2 * 2 + (((i & 1) != 0) ? other : 0);
				case 9: from = (i * 2 < count) ? (2 * i) : (2 * i - count + other);
				case 10: from = i % unit;
				case 11: from = mRandom.Next(2 * count);
				case 12: from = mRandom.Next(count);
				case 13: from = (i == amount) ? mRandom.Next(2 * count) : i;
				case 14: from = (i % (2 * unit) == 0) ? (i / (2 * unit)) : (i + other);
				default: from = count - 1 - i;
				}
				from %= 2 * count;
				let source = old[from % count];
				mask[i] = (.)((from >= count) ? ((source < 0) ? source : ((source + count) % (2 * count))) : source);
			}
		}
		let undefs = Pick(0, 0, 10, 30, 60);
		for (var item in ref mask)
		{
			if (Chance(undefs))
				item = -1;
		}
	}

	static int BitCount(int count)
	{
		int result = 0;
		while ((1 << result) < count)
			result++;
		return result;
	}

	SDValue Zero(MVT type) => type.IsFloatingPoint ? mDAG.GetConstantFP(0.0, .(), type) : mDAG.GetConstant(0, .(), type);

	/// An operand of a shuffle.
	SDValue Input(MVT type)
	{
		if (Chance(75))
			return Register(type);
		if (Chance(50))
			return Zero(type);
		if (Chance(30))
			return Load(type, Pointer, 0);
		if (Chance(50) && (type.ScalarBits != 16))
			return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, .(), type, Scalar(type.Scalar));
		return BuildVector(type);
	}

	SDValue mPointer;
	SDValue Pointer
	{
		get
		{
			if (!mPointer.IsValid)
				mPointer = Register(.i64);
			return mPointer;
		}
	}

	/// A register that may stand for an element.
	SDValue Scalar(MVT type) => Register(type);

	SDValue Shuffle(MVT type)
	{
		let mask = scope List<int32>();
		RandomMask(type.Count, mask);
		let first = Input(type);
		return mDAG.GetVectorShuffle(type, .(), first, Chance(20) ? first : Chance(20) ? mDAG.GetUndef(type) : Input(type), mask);
	}

	SDValue BuildVector(MVT type)
	{
		let count = type.Count;
		let elements = scope List<SDValue>();
		// How likely each source of an element is.
		int[8] chances = ?;
		for (var chance in ref chances)
			chance = Chance(40) ? mRandom.Next(1, 100) : 0;
		int total = 0;
		for (let chance in chances)
			total += chance;
		let elementType = type.Scalar;
		let vector = Register(type);
		let known = scope List<SDValue>();
		let splat = Scalar(elementType);
		let start = mRandom.Next(count);
		for (int i < count)
		{
			var choice = (total == 0) ? 1 : mRandom.Next(total);
			int source = 0;
			while ((source < 7) && (choice >= chances[source]))
				choice -= chances[source++];
			switch (source)
			{
			case 0: elements.Add(mDAG.GetUndef(elementType));
			case 1: elements.Add(Zero(elementType));
			case 2:
				if (elementType.IsFloatingPoint)
					elements.Add(mDAG.GetConstantFP((double)mRandom.Next(4), .(), elementType));
				else
					elements.Add(mDAG.GetConstant((uint64)mRandom.Next(1 << mRandom.Next(1, 8)), .(), elementType));
			case 3: elements.Add(splat);
			case 4:
				elements.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, .(), elementType, vector, mDAG.GetVectorIdxConstant((.)(Chance(70) ? i : mRandom.Next(count)), .())));
			case 5:
				if ((elementType.Bits >= 32))
					elements.Add(Load(elementType, Pointer, ((start + i) % count) * elementType.Bits / 8));
				else
					elements.Add(splat);
			case 6:
				if (known.IsEmpty || Chance(50))
					known.Add(Scalar(elementType));
				elements.Add(known[mRandom.Next(known.Count)]);
			default:
				elements.Add((i > 0) ? elements[mRandom.Next(i)] : splat);
			}
		}
		return mDAG.GetBuildVector(type, .(), elements);
	}

	SDValue Element(MVT type)
	{
		let elementType = type.Scalar;
		let vector = Input(type);
		var index = mDAG.GetVectorIdxConstant((.)mRandom.Next(type.Count), .());
		if (Chance(30))
		{
			index = Register(.i64);
			index = mDAG.GetNode(ISD.AND, .(), MVT.i64, index, mDAG.GetConstant((.)type.Count - 1, .(), MVT.i64));
		}
		if (Chance(50))
			return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, .(), elementType, vector, index);
		return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, .(), type, vector, Chance(30) ? Zero(elementType) : Scalar(elementType), index);
	}

	/// Elements with all bits set or none, only from instructions of SSE2.
	SDValue Compare(MVT type)
	{
		if (type.Bits > 128)
			return mDAG.GetNode(ISD.CONCAT_VECTORS, .(), type, Compare(type.HalfCount), Compare(type.HalfCount));
		if (type.ScalarBits < 64)
			return mDAG.GetNode(X86ISD.PCMPGT, .(), type, Register(type), Register(type));
		let compared = Compare(.v4i32);
		return mDAG.GetBitcast(type, mDAG.GetVectorShuffle(.v4i32, .(), compared, mDAG.GetUndef(MVT.v4i32), scope int32[](0, 0, 2, 2)));
	}

	SDValue Select(MVT type, X86Subtarget features)
	{
		SDValue condition;
		let integers = type.ChangeTypeToInteger();
		if (Chance(50))
		{
			let elements = scope List<SDValue>();
			let operandType = integers.Scalar;
			for (int i < type.Count)
				elements.Add(Chance(10) ? mDAG.GetUndef(operandType) : mDAG.GetConstant(Chance(50) ? 0 : (uint64.MaxValue >> (64 - operandType.Bits)), .(), operandType));
			condition = mDAG.GetBuildVector(integers, .(), elements);
		}
		else
			condition = Compare(integers);
		return mDAG.GetNode(ISD.VSELECT, .(), type, condition, Input(type), Input(type));
	}

	SDValue Shift(MVT vectorType)
	{
		let type = vectorType.ChangeTypeToInteger();
		let bits = type.ScalarBits;
		let opcode = Pick(ISD.SHL, ISD.SRL, ISD.SRA);
		let operandType = type.Scalar;
		SDValue amount;
		if (Chance(30))
		{
			amount = mDAG.GetNode(ISD.AND, .(), type, Register(type), mDAG.GetConstant((.)bits - 1, .(), type));
			if (Chance(50))
			{
				let mask = scope List<int32>()..Resize(type.Count, 0);
				amount = mDAG.GetVectorShuffle(type, .(), amount, mDAG.GetUndef(type), mask);
			}
		}
		else
		{
			let elements = scope List<SDValue>();
			int[2] numbers = .(mRandom.Next(bits), mRandom.Next(bits));
			let form = mRandom.Next(4);
			for (int i < type.Count)
			{
				let number = (form == 0) ? numbers[0] : (form == 1) ? numbers[(i * 2 < type.Count) ? 0 : 1] : (form == 2) ? numbers[mRandom.Next(2)] : mRandom.Next(bits);
				elements.Add(Chance(5) ? mDAG.GetUndef(operandType) : mDAG.GetConstant((.)number, .(), operandType));
			}
			amount = mDAG.GetBuildVector(type, .(), elements);
		}
		return mDAG.GetNode(opcode, .(), type, Chance(90) ? Register(type) : Input(type), amount);
	}

	SDValue Subvector(MVT type)
	{
		if (type.Bits == 128)
			return Shuffle(type);
		let part = ((type.Bits == 512) && Chance(50)) ? type.HalfCount.HalfCount : type.HalfCount;
		let parts = type.Count / part.Count;
		switch (mRandom.Next(3))
		{
		case 0:
			let elements = scope List<SDValue>();
			for (int i < parts)
				elements.Add(Chance(20) ? mDAG.GetUndef(part) : ((i > 0) && Chance(30)) ? elements[0] : Input(part));
			return mDAG.GetNode(ISD.CONCAT_VECTORS, .(), type, elements);
		case 1:
			return mDAG.GetNode(ISD.INSERT_SUBVECTOR, .(), type, Chance(30) ? Zero(type) : Input(type), Input(part), mDAG.GetVectorIdxConstant((.)(mRandom.Next(parts) * part.Count), .()));
		default:
			return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, .(), part, Input(type), mDAG.GetVectorIdxConstant((.)(mRandom.Next(parts) * part.Count), .()));
		}
	}

	SDValue Extract(SDValue vector, int index) =>
		mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, .(), vector.Type.Scalar, vector, mDAG.GetVectorIdxConstant((.)index, .()));

	/// Elements that are sums of neighbours, as horizontal operations give them, or of pairs that are added and subtracted by turns.
	SDValue Horizontal(X86Subtarget features)
	{
		var type = Pick(MVT.v4f32, MVT.v2f64, MVT.v4i32, MVT.v8i16);
		if (features.HasAVX && Chance(60))
			type = type.DoubleCount;
		let element = type.Scalar;
		let first = Register(type);
		let second = Chance(20) ? first : Register(type);
		let isByTurns = Chance(30) && element.IsFloatingPoint;
		let addition = element.IsFloatingPoint ? ISD.FADD : ISD.ADD;
		let subtraction = element.IsFloatingPoint ? ISD.FSUB : ISD.SUB;
		let opcode = Pick(addition, subtraction);
		let undefs = Pick(0, 0, 20, 50);
		let inLane = 128 / element.Bits;
		// Whether all elements of a source come before those of the next, or by lanes.
		let isByLanes = Chance(70);
		let elements = scope List<SDValue>();
		for (int i < type.Count)
		{
			if (Chance(undefs))
			{
				elements.Add(mDAG.GetUndef(element));
				continue;
			}
			if (isByTurns)
			{
				elements.Add(mDAG.GetNode(((i & 1) != 0) ? addition : subtraction, .(), element, Extract(first, i), Extract(second, i)));
				continue;
			}
			let group = isByLanes ? inLane : type.Count;
			let at = i % group;
			let source = (at >= group / 2) ? second : first;
			let from = i - at + 2 * (at % (group / 2));
			let isSwapped = (opcode == addition) && Chance(20);
			elements.Add(mDAG.GetNode(Chance(2) ? subtraction : opcode, .(), element, Extract(source, isSwapped ? (from + 1) : from),
				Extract(source, isSwapped ? from : (from + 1))));
		}
		return mDAG.GetBuildVector(type, .(), elements);
	}

	/// Elements picked by the elements of another vector.
	SDValue Permute(MVT type)
	{
		let integers = type.ChangeTypeToInteger();
		let element = integers.Scalar;
		let source = Register(type);
		let indices = mDAG.GetNode(ISD.AND, .(), integers, Register(integers), mDAG.GetConstant((.)type.Count - 1, .(), integers));
		let elements = scope List<SDValue>();
		for (int i < type.Count)
		{
			var index = Extract(indices, i);
			if (element.Bits < 64)
				index = mDAG.GetNode(ISD.ZERO_EXTEND, .(), MVT.i64, index);
			elements.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, .(), type.Scalar, source, index));
		}
		return mDAG.GetBuildVector(type, .(), elements);
	}

	/// The same operation on all parts of a vector, which may become one on all of it.
	SDValue Parts(MVT type, X86Subtarget features, int depth)
	{
		if (type.Bits == 128)
			return Shuffle(type);
		let part = (type.Bits == 512) && Chance(50) ? type.HalfCount.HalfCount : type.HalfCount;
		let bits = type.ScalarBits;
		let hasIntegers = (part.Bits == 128) || features.HasAVX2;
		let isLegal512 = !((type.Bits == 512) && (bits < 32) && !features.HasBWI);
		let form = mRandom.Next(14);
		let immediate = mRandom.Next(256);
		let mask = scope List<int32>();
		RandomMask(part.Count, mask);
		let shared = Input(part);
		let elements = scope List<SDValue>();
		SDValue Immediate(int value) => mDAG.GetTargetConstant((.)value, .(), MVT.i8);
		for (int i < type.Count / part.Count)
		{
			let a = Chance(20) ? shared : Input(part);
			let b = Chance(20) ? shared : Input(part);
			SDValue result = default;
			if (hasIntegers && isLegal512)
			{
				switch (form)
				{
				case 0 when type == .Vector(.i32, type.Count): result = mDAG.GetNode(X86ISD.PSHUFD, .(), part, a, Immediate(immediate));
				case 1 when bits == 16 && !type.IsFloatingPoint: result = mDAG.GetNode(Chance(50) ? X86ISD.PSHUFLW : X86ISD.PSHUFHW, .(), part, a, Immediate(immediate));
				case 2 when bits == 8 && features.HasSSSE3: result = mDAG.GetNode(X86ISD.PSHUFB, .(), part, a, b);
				case 3 when bits > 8 && !type.IsFloatingPoint: result = mDAG.GetNode(X86ISD.VSHLI, .(), part, a, Immediate(immediate % bits));
				case 4 when bits > 8 && !type.IsFloatingPoint: result = mDAG.GetNode(X86ISD.VSRLI, .(), part, a, Immediate(immediate % bits));
				case 5 when bits == 8 && features.HasSSSE3: result = mDAG.GetNode(X86ISD.PALIGNR, .(), part, a, b, Immediate(immediate % 16));
				case 6 when bits < 32 && !type.IsFloatingPoint:
					let wide = MVT.Vector(.Integer(bits * 2), part.Count / 2);
					result = mDAG.GetNode(X86ISD.PACKSS, .(), part, mDAG.GetBitcast(wide, a), mDAG.GetBitcast(wide, b));
				case 7 when !type.IsFloatingPoint: result = mDAG.GetNode(ISD.ADD, .(), part, a, b);
				case 8 when !type.IsFloatingPoint: result = mDAG.GetNode(X86ISD.ANDNP, .(), part, a, b);
				default:
				}
			}
			if (!result.IsValid && (form == 9) && (bits >= 32) && type.IsFloatingPoint)
				result = mDAG.GetNode(X86ISD.SHUFP, .(), part, a, b, Immediate((bits == 32) ? immediate : (immediate & ((1 << part.Count) - 1))));
			if (!result.IsValid && (form == 10) && (bits >= 32) && type.IsFloatingPoint && features.HasAVX)
				result = mDAG.GetNode(X86ISD.VPERMILPI, .(), part, a, Immediate((bits == 32) ? immediate : (immediate & ((1 << part.Count) - 1))));
			if (!result.IsValid && (form == 11) && (bits >= 32) && type.IsFloatingPoint)
				result = mDAG.GetNode(ISD.FADD, .(), part, a, b);
			if (!result.IsValid && (form == 12))
				result = mDAG.GetNode(ISD.VSELECT, .(), part, Compare(part.ChangeTypeToInteger()), a, b);
			if (!result.IsValid)
				result = mDAG.GetVectorShuffle(part, .(), a, b, mask);
			elements.Add(result);
		}
		return mDAG.GetNode(ISD.CONCAT_VECTORS, .(), type, elements);
	}

	/// Shuffles of the bits of mask registers, or elements picked by them.
	SDValue MaskShuffle(X86Subtarget features)
	{
		if (Chance(20))
		{
			let vectorType = RandomType(features);
			if ((vectorType.ScalarBits >= 32) || features.HasVBMI2)
			{
				let isGiven = Chance(50) && (vectorType != .v2f64) && (vectorType != .v2i64);
				return mDAG.GetNode(ISD.VECTOR_COMPRESS, .(), vectorType, Register(vectorType), Register(.Vector(.i1, vectorType.Count)),
					isGiven ? Register(vectorType) : mDAG.GetUndef(vectorType));
			}
		}
		let count = features.HasBWI ? Pick(8, 16, 32, 64) : Pick(8, 16);
		let type = MVT.Vector(.i1, count);
		SDValue Bits() => Chance(20) ? Zero(type) : Register(type);
		let mask = scope List<int32>();
		RandomMask(count, mask);
		let first = Bits();
		let second = Chance(30) ? mDAG.GetUndef(type) : Bits();
		return mDAG.GetVectorShuffle(type, .(), first, second, mask);
	}

	SDValue Build(Kind kind, X86Subtarget features)
	{
		if ((kind == .MaskShuffle) && features.HasAVX512)
			return MaskShuffle(features);
		let type = RandomType(features);
		switch (kind)
		{
		case .Shuffle, .MaskShuffle: return Shuffle(type);
		case .BuildVector: return BuildVector(type);
		case .Element: return Element(type);
		case .Select: return Select((type.Bits == 512) ? .v4i32 : type, features);
		case .Shift: return Shift(type);
		case .Subvector: return Subvector(type);
		case .Horizontal: return Horizontal(features);
		case .Permute: return Permute(type);
		case .Parts: return Parts(type, features, 1);
		}
	}

	/// One random graph. Problems go to report; graphs says to write all graphs there, too.
	/// The machine instructions for the graph go to instructions if it is given. Upstream combines graphs before it selects, so this can fail.
	public static bool Run(Kind kind, StringView featureText, int seed, String report, bool graphs = false, String instructions = null)
	{
		let context = scope Context();
		let module = new Module(context, "test");
		module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		module.mDataLayout.Parse(X86TargetMachine.cDataLayout, scope .()).Get();
		let source = module.AddFunction("f", context.GetFunction(context.VoidType, .()));
		if (!featureText.IsEmpty)
			source.AddFnAttr("target-features", featureText);
		let mcContext = scope MCContext(scope X86ELFMCAsmInfo(), X86MCTargetDesc.RegisterInfo);
		let machine = scope Machine();
		machine.mTriple.Set(module.mTargetTriple);
		let features = scope X86Subtarget(source, null, machine);
		let func = scope MachineFunction(source, mcContext, scope X86CodeGenSubtarget(features));
		let dag = scope SelectionDAG(func, scope Lowering(features), scope SelectionDAGTargetInfo(), .Default);
		// Random starts alike for numbers that are close.
		var mixed = (uint64)seed &* 0x9E3779B97F4A7C15;
		mixed = (mixed ^ (mixed >> 29)) &* 0xBF58476D1CE4E5B9;
		let random = scope Random((int32)((mixed >> 33) & 0x7FFFFFFF));
		let fuzz = scope X86LoweringFuzz(random, dag, func);

		let value = fuzz.Build(kind, features);
		var type = value.SimpleType;
		let output = func.mRegInfo.CreateVirtual(dag.mTLI.GetRegClassFor(type));
		dag.SetRoot(dag.GetCopyToReg(fuzz.mChain, .(), output, value));
		let before = scope String();
		scope SelectionDAGDumper(dag, before).Run();
		if (graphs)
		{
			report.AppendF("{} '{}' {}:\n{}\n", kind, featureText, seed, before);
			Console.Error.WriteLine(report);
			report.Clear();
		}

		// The same inputs for all evaluations.
		let inputs = scope X86GraphEvaluator(dag, random);
		for (let (register, registerType) in fuzz.mRegisters)
		{
			let bytes = inputs.Random(registerType);
			if ((registerType == .i64) && fuzz.mPointer.IsValid && (register == ((RegisterSDNode)fuzz.mPointer.mNode[1].mNode).mRegister.mID))
				X86GraphEvaluator.Set(bytes, 64, 0, cPointer);
			inputs.mRegisters[register] = bytes;
		}
		String error = scope .();
		Span<uint8> Evaluate(X86GraphEvaluator evaluator)
		{
			for (let entry in inputs.mRegisters)
				evaluator.mRegisters[entry.key] = entry.value;
			for (int i < 1024)
				evaluator.mMemory[i] = inputs.mMemory[i];
			let result = evaluator.Evaluate(dag.Root[2]);
			if (error.IsEmpty)
				error.Append(evaluator.mError);
			return result;
		}
		const int cEvaluations = 24;
		List<uint8>[cEvaluations] expected = ?;
		for (var bytes in ref expected)
			bytes = scope:: List<uint8>()..AddRange(Evaluate(scope X86GraphEvaluator(dag, random)));

		dag.LegalizeTypes();
		dag.LegalizeVectors();
		dag.LegalizeTypes();
		dag.Legalize();
		dag.RemoveDeadNodes();
		let after = scope String();
		scope SelectionDAGDumper(dag, after).Run();
		if (graphs)
			Console.Error.WriteLine(scope $"becomes\n{after}");
		var isRight = true;
		int defined = 0;
		for (int run < 2)
		{
			let actual = Evaluate(scope:: X86GraphEvaluator(dag, random));
			if (!error.IsEmpty)
				break;
			for (int i < expected[0].Count)
			{
				var isDefined = true;
				for (int k = 1; k < cEvaluations; k++)
					isDefined &= expected[k][i] == expected[0][i];
				if (isDefined)
					defined++;
				if (isDefined && (actual[i] != expected[0][i]))
				{
					if (isRight)
						error.AppendF("byte {} is wrong", i);
					isRight = false;
				}
			}
		}
		if (graphs)
			Console.Error.WriteLine(scope $"{defined / 2} of {expected[0].Count} bytes are defined");
		if (!error.IsEmpty)
		{
			report.AppendF("{} '{}' {}: {}\n{}\nbecame\n{}\n", kind, featureText, seed, error, before, after);
			return false;
		}

		if (instructions == null)
			return true;
		let selector = scope X86DAGToDAGISel(machine, .Default);
		selector.SetFunction(func, dag);
		selector.DoInstructionSelection();
		dag.AssignTopologicalOrder();
		for (var node = dag.FirstNode; node != null; node = node.mNextNode)
		{
			if (node.IsMachineOpcode)
				instructions.AppendF("{}{}", instructions.IsEmpty ? "" : " ", func.mInstrInfo.GetName(node.MachineOpcode));
		}
		return true;
	}

	/// Many graphs of all kinds. Returns how many went wrong.
	public static int RunAll(int first, int count, String report)
	{
		int failures = 0;
		for (int seed = first; seed < first + count; seed++)
		{
			for (int kind <= (int)Kind.MaskShuffle)
			{
				for (let features in sFeatures)
				{
					if (!Run((.)kind, features, seed, report))
						failures++;
				}
			}
		}
		return failures;
	}
}
