// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the costs of intrinsics in llvm/include/llvm/CodeGen/BasicTTIImpl.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension BasicTTIImpl
{
	const OperandValueInfo cUniformConstant = .(.UniformConstant, .None);

	public override InstructionCost GetIntrinsicInstrCost(StringView name, IRType type, Span<Value> operands, CallBase call, TargetCostKind kind)
	{
		let types = scope List<IRType>();
		for (let operand in operands)
			types.Add(operand.mType);
		return GetIntrinsicCost(scope .(name, type, types, call?.mFlags ?? .None) { mArguments = operands, mCall = call }, kind);
	}

	public override InstructionCost GetIntrinsicTypeCost(IntrinsicID id, IRType type, Span<IRType> arguments, TargetCostKind kind) =>
		GetIntrinsicCost(scope .(Intrinsic.Get(id).mName, type, arguments), kind);

	protected virtual InstructionCost GetIntrinsicCost(IntrinsicCostInfo info, TargetCostKind kind) => GetBasicIntrinsicCost(info, kind);

	/// The types of the vectors that a call gives: one, those in a struct, or none.
	static void GetResultVectors(IRType type, List<IRType> vectors)
	{
		if (type.IsVector)
			vectors.Add(type);
		else if (type.IsStruct && !type.mContained.IsEmpty)
		{
			for (let part in type.mContained)
			{
				if (!part.IsVector || (part.NumElements != type.mContained[0].NumElements))
				{
					vectors.Clear();
					return;
				}
				vectors.Add(part);
			}
		}
	}

	protected InstructionCost GetBasicIntrinsicCost(IntrinsicCostInfo info, TargetCostKind kind)
	{
		let name = info.mName;
		let type = info.mType;
		let arguments = info.mArguments;
		let isFree = base.GetIntrinsicInstrCost(name, type, arguments, info.mCall, kind) == 0;
		if (isFree)
			return 0;
		if (name.StartsWith("llvm.x86."))
			return cBasic;
		if (name.StartsWith("llvm.vp.") || name.StartsWith("llvm.experimental.vp."))
			return Unsupported(scope $"{name} on {type}");
		if (info.IsTypeBased)
			return GetTypeBasedIntrinsicCost(info, kind);

		let call = info.mCall;
		bool IsVariable(int index) => !(arguments[index] is Constant);
		uint64 AlignOf(int index) => call?.GetParamAlign(index) ?? 1;
		int IndexIn(int index) => (int)((ConstantInt)arguments[index]).ZExtValue;
		switch (name)
		{
		case "llvm.powi":
			if (let exponent = arguments[1] as ConstantInt)
			{
				if (Lowering.IsBeneficialToExpandPowI(exponent.mValue.SExtValue, call.Func.HasOptSize))
				{
					let magnitude = exponent.mValue.Abs();
					var cost = (magnitude.ActiveBits + magnitude.PopCount() - 2) * GetArithmeticInstrCost(.FMul, type, kind);
					if (exponent.mValue.IsNegative)
						cost += GetArithmeticInstrCost(.FDiv, type, kind);
					return cost;
				}
			}
		case "llvm.cttz":
			if (!type.IsVector && Lowering.IsCheapToSpeculateCttz(type))
				return cBasic;
		case "llvm.ctlz":
			if (!type.IsVector && Lowering.IsCheapToSpeculateCtlz(type))
				return cBasic;
		case "llvm.memcpy": return cExpensive;
		case "llvm.masked.scatter":
			return GetMemIntrinsicCost(name, info.mTypes[0], arguments[1], IsVariable(2), AlignOf(1), 0, kind);
		case "llvm.masked.gather":
			return GetMemIntrinsicCost(name, type, arguments[0], IsVariable(1), AlignOf(0), 0, kind);
		case "llvm.masked.compressstore":
			return GetMemIntrinsicCost(name, info.mTypes[0], null, IsVariable(2), AlignOf(1), 0, kind);
		case "llvm.masked.expandload":
			return GetMemIntrinsicCost(name, type, null, IsVariable(1), AlignOf(0), 0, kind);
		case "llvm.stepvector": return cBasic;
		case "llvm.vector.extract":
			if (type.IsScalableVector)
				return 1;
			return GetShuffleCost(.ExtractSubvector, type, info.mTypes[0], default, kind, IndexIn(1), type);
		case "llvm.vector.insert":
			if (info.mTypes[1].IsScalableVector)
				return 1;
			return GetShuffleCost(.InsertSubvector, type, info.mTypes[0], default, kind, IndexIn(2), info.mTypes[1]);
		case "llvm.vector.splice.left", "llvm.vector.splice.right":
			let index = IndexIn(2);
			return GetShuffleCost(.Splice, type, info.mTypes[0], default, kind, (name == "llvm.vector.splice.left") ? index : -index, type);
		case "llvm.vector.reduce.add", "llvm.vector.reduce.mul", "llvm.vector.reduce.and", "llvm.vector.reduce.or", "llvm.vector.reduce.xor",
			"llvm.vector.reduce.smax", "llvm.vector.reduce.smin", "llvm.vector.reduce.fmax", "llvm.vector.reduce.fmin",
			"llvm.vector.reduce.fmaximum", "llvm.vector.reduce.fminimum", "llvm.vector.reduce.umax", "llvm.vector.reduce.umin",
			"llvm.vector.reduce.fadd", "llvm.vector.reduce.fmul", "llvm.get.active.lane.mask", "llvm.experimental.vector.match",
			"llvm.experimental.vector.histogram.add", "llvm.experimental.vector.histogram.uadd.sat", "llvm.experimental.vector.histogram.umax",
			"llvm.experimental.vector.histogram.umin":
			return GetTypeBasedIntrinsicCost(info, kind);
		case "llvm.fshl", "llvm.fshr":
			let amount = GetOperandInfo(arguments[2]);
			var cost = GetArithmeticInstrCost(.Or, type, kind) + GetArithmeticInstrCost(.Sub, type, kind) +
				GetArithmeticInstrCost(.Shl, type, kind, GetOperandInfo(arguments[0]), amount.WithoutProperties) +
				GetArithmeticInstrCost(.LShr, type, kind, GetOperandInfo(arguments[1]), amount.WithoutProperties);
			if (!amount.IsConstant)
				cost += GetArithmeticInstrCost(MathExtras.IsPowerOf2((uint64)type.ScalarSizeInBits) ? .And : .URem, type, kind, amount, cUniformConstant);
			if (arguments[0] != arguments[1])
				cost += SelectOnComparison(type, .IEQ, kind);
			return cost;
		case "llvm.experimental.cttz.elts":
			return CttzElementsCost(info, kind);
		case "llvm.loop.dependence.war.mask", "llvm.loop.dependence.raw.mask":
			return Unsupported(scope $"{name} on {type}");
		}

		// Assumes that it is done element by element.
		let vectors = scope List<IRType>();
		GetResultVectors(type, vectors);
		InstructionCost? scalarization = null;
		if (!vectors.IsEmpty && !vectors[0].IsScalableVector)
		{
			InstructionCost sum = 0;
			for (let vector in vectors)
				sum += ScalarizationOverhead(vector, true, false, kind);
			let types = scope List<IRType>();
			FilterOperands(arguments, info.mTypes, types);
			scalarization = sum + OperandsScalarizationOverhead(types, kind);
		}
		// Only the types count from here.
		return GetTypeBasedIntrinsicCost(scope .(name, type, info.mTypes, info.mFlags) { mCall = call, mScalarizationCost = scalarization }, kind);
	}

	/// To compare values of a type and to select them by that.
	InstructionCost SelectOnComparison(IRType type, CmpPredicate predicate, TargetCostKind kind)
	{
		let condition = type.WithNewBitWidth(1);
		return GetCmpSelInstrCost(.ICmp, type, condition, predicate, kind) + GetCmpSelInstrCost(.Select, type, condition, predicate, kind);
	}

	InstructionCost CttzElementsCost(IntrinsicCostInfo info, TargetCostKind kind)
	{
		let from = info.mTypes[0];
		if (from.IsScalableVector)
			return .Invalid;
		if (!Lowering.ShouldExpandCttzElements(TypeOf(from)))
			return GetLegalizationCost(info.mType).cost;
		// As instruction selection expands it.
		let isZeroPoison = !((ConstantInt)info.mArguments[1]).mValue.IsZero;
		let width = Lowering.GetBitWidthForCttzElements(info.mType, CountOf(from), false, isZeroPoison, .(APInt(64, 1)));
		let element = from.mContext.GetInt(width);
		let steps = FixedVector(element, CountOf(from));
		return cBasic + GetArithmeticInstrCost(.Sub, steps, kind) + GetCastInstrCost(.SExt, steps, from, .None, kind) +
			GetArithmeticInstrCost(.And, steps, kind) +
			GetTypeBasedIntrinsicCost(scope .("llvm.vector.reduce.umax", element, scope IRType[](steps), info.mFlags), kind) +
			GetArithmeticInstrCost(.Sub, element, kind);
	}

	/// The node of instruction selection, or 0.
	static int32 IntrinsicToISD(StringView name)
	{
		switch (name)
		{
		case "llvm.sqrt": return ISD.FSQRT;
		case "llvm.sin": return ISD.FSIN;
		case "llvm.cos": return ISD.FCOS;
		case "llvm.sincos": return ISD.FSINCOS;
		case "llvm.sincospi": return ISD.FSINCOSPI;
		case "llvm.modf": return ISD.FMODF;
		case "llvm.tan": return ISD.FTAN;
		case "llvm.asin": return ISD.FASIN;
		case "llvm.acos": return ISD.FACOS;
		case "llvm.atan": return ISD.FATAN;
		case "llvm.atan2": return ISD.FATAN2;
		case "llvm.sinh": return ISD.FSINH;
		case "llvm.cosh": return ISD.FCOSH;
		case "llvm.tanh": return ISD.FTANH;
		case "llvm.exp": return ISD.FEXP;
		case "llvm.exp2": return ISD.FEXP2;
		case "llvm.exp10": return ISD.FEXP10;
		case "llvm.log": return ISD.FLOG;
		case "llvm.log10": return ISD.FLOG10;
		case "llvm.log2": return ISD.FLOG2;
		case "llvm.ldexp": return ISD.FLDEXP;
		case "llvm.fabs": return ISD.FABS;
		case "llvm.canonicalize": return ISD.FCANONICALIZE;
		case "llvm.minnum": return ISD.FMINNUM;
		case "llvm.maxnum": return ISD.FMAXNUM;
		case "llvm.minimum": return ISD.FMINIMUM;
		case "llvm.maximum": return ISD.FMAXIMUM;
		case "llvm.minimumnum": return ISD.FMINIMUMNUM;
		case "llvm.maximumnum": return ISD.FMAXIMUMNUM;
		case "llvm.copysign": return ISD.FCOPYSIGN;
		case "llvm.floor": return ISD.FFLOOR;
		case "llvm.ceil": return ISD.FCEIL;
		case "llvm.trunc": return ISD.FTRUNC;
		case "llvm.nearbyint": return ISD.FNEARBYINT;
		case "llvm.rint": return ISD.FRINT;
		case "llvm.lrint": return ISD.LRINT;
		case "llvm.llrint": return ISD.LLRINT;
		case "llvm.round": return ISD.FROUND;
		case "llvm.roundeven": return ISD.FROUNDEVEN;
		case "llvm.lround": return ISD.LROUND;
		case "llvm.llround": return ISD.LLROUND;
		case "llvm.pow": return ISD.FPOW;
		case "llvm.fma", "llvm.fmuladd": return ISD.FMA;
		case "llvm.experimental.constrained.fmuladd": return ISD.STRICT_FMA;
		case "llvm.abs": return ISD.ABS;
		case "llvm.fshl": return ISD.FSHL;
		case "llvm.fshr": return ISD.FSHR;
		case "llvm.smax": return ISD.SMAX;
		case "llvm.smin": return ISD.SMIN;
		case "llvm.umax": return ISD.UMAX;
		case "llvm.umin": return ISD.UMIN;
		case "llvm.sadd.sat": return ISD.SADDSAT;
		case "llvm.ssub.sat": return ISD.SSUBSAT;
		case "llvm.uadd.sat": return ISD.UADDSAT;
		case "llvm.usub.sat": return ISD.USUBSAT;
		case "llvm.smul.fix": return ISD.SMULFIX;
		case "llvm.umul.fix": return ISD.UMULFIX;
		case "llvm.sadd.with.overflow": return ISD.SADDO;
		case "llvm.ssub.with.overflow": return ISD.SSUBO;
		case "llvm.uadd.with.overflow": return ISD.UADDO;
		case "llvm.usub.with.overflow": return ISD.USUBO;
		case "llvm.smul.with.overflow": return ISD.SMULO;
		case "llvm.umul.with.overflow": return ISD.UMULO;
		case "llvm.fptosi.sat": return ISD.FP_TO_SINT_SAT;
		case "llvm.fptoui.sat": return ISD.FP_TO_UINT_SAT;
		case "llvm.ctpop": return ISD.CTPOP;
		case "llvm.ctlz": return ISD.CTLZ;
		case "llvm.cttz": return ISD.CTTZ;
		case "llvm.bswap": return ISD.BSWAP;
		case "llvm.bitreverse": return ISD.BITREVERSE;
		case "llvm.ucmp": return ISD.UCMP;
		case "llvm.scmp": return ISD.SCMP;
		default: return 0;
		}
	}

	static StringView MinMaxOfReduction(StringView name)
	{
		switch (name)
		{
		case "llvm.vector.reduce.smax": return "llvm.smax";
		case "llvm.vector.reduce.smin": return "llvm.smin";
		case "llvm.vector.reduce.umax": return "llvm.umax";
		case "llvm.vector.reduce.umin": return "llvm.umin";
		case "llvm.vector.reduce.fmax": return "llvm.maxnum";
		case "llvm.vector.reduce.fmin": return "llvm.minnum";
		case "llvm.vector.reduce.fmaximum": return "llvm.maximum";
		default: return "llvm.minimum";
		}
	}

	/// Whether one of the types is a scalable vector.
	static bool HasScalable(Span<IRType> types)
	{
		for (let type in types)
		{
			if (type.IsScalableVector)
				return true;
		}
		return false;
	}

	/// The cost of the intrinsic for each element, and to take vectors apart and put them together.
	InstructionCost ScalarizedCost(IntrinsicCostInfo info, TargetCostKind kind, bool isBuiltin)
	{
		let vectors = scope List<IRType>();
		if (isBuiltin || info.mType.IsVector)
			GetResultVectors(info.mType, vectors);
		if (HasScalable(vectors) || HasScalable(info.mTypes))
			return .Invalid;
		let types = scope List<IRType>();
		var overhead = info.mScalarizationCost ?? 0;
		int calls = 1;
		var scalarType = info.mType;
		for (let vector in vectors)
		{
			if (!info.mScalarizationCost.HasValue)
				overhead += ScalarizationOverhead(vector, true, false, kind);
			calls = Math.Max(calls, CountOf(vector));
		}
		if (info.mType.IsVector)
			scalarType = info.mType.ElementType;
		else if (!vectors.IsEmpty)
		{
			let parts = scope List<IRType>();
			for (let vector in vectors)
				parts.Add(vector.ElementType);
			scalarType = info.mType.mContext.GetStruct(parts);
		}
		for (let type in info.mTypes)
		{
			if (type.IsVector)
			{
				if (!info.mScalarizationCost.HasValue)
					overhead += ScalarizationOverhead(type, false, true, kind);
				calls = Math.Max(calls, CountOf(type));
			}
			types.Add(type.IsVector ? type.ElementType : type);
		}
		if ((calls == 1) && !isBuiltin)
			return 1;
		return calls * GetIntrinsicCost(scope .(info.mName, scalarType, types, info.mFlags), kind) + overhead;
	}

	InstructionCost GetTypeBasedIntrinsicCost(IntrinsicCostInfo info, TargetCostKind kind)
	{
		let name = info.mName;
		let type = info.mType;
		let types = info.mTypes;
		let context = type.mContext;
		InstructionCost Arithmetic(Opcode opcode, IRType type) => GetArithmeticInstrCost(opcode, type, kind);
		InstructionCost Compare(IRType type, CmpPredicate? predicate) => GetCmpSelInstrCost(.ICmp, type, type.WithNewBitWidth(1), predicate, kind);
		InstructionCost Select(IRType type, CmpPredicate? predicate) => GetCmpSelInstrCost(.Select, type, type.WithNewBitWidth(1), predicate, kind);

		switch (name)
		{
		case "llvm.lifetime.start", "llvm.lifetime.end", "llvm.sideeffect", "llvm.pseudoprobe", "llvm.arithmetic.fence":
			return 0;
		case "llvm.masked.store": return GetMemIntrinsicCost(name, types[0], null, false, mLayout.ABIAlign(types[0]), 0, kind);
		case "llvm.masked.load": return GetMemIntrinsicCost(name, type, null, false, mLayout.ABIAlign(type), 0, kind);
		case "llvm.vector.reduce.add": return GetArithmeticReductionCost(.Add, types[0], kind);
		case "llvm.vector.reduce.mul": return GetArithmeticReductionCost(.Mul, types[0], kind);
		case "llvm.vector.reduce.and": return GetArithmeticReductionCost(.And, types[0], kind);
		case "llvm.vector.reduce.or": return GetArithmeticReductionCost(.Or, types[0], kind);
		case "llvm.vector.reduce.xor": return GetArithmeticReductionCost(.Xor, types[0], kind);
		case "llvm.vector.reduce.fadd": return GetArithmeticReductionCost(.FAdd, types[1], kind, info.mFlags);
		case "llvm.vector.reduce.fmul": return GetArithmeticReductionCost(.FMul, types[1], kind, info.mFlags);
		case "llvm.vector.reduce.smax", "llvm.vector.reduce.smin", "llvm.vector.reduce.umax", "llvm.vector.reduce.umin", "llvm.vector.reduce.fmax",
			"llvm.vector.reduce.fmin", "llvm.vector.reduce.fmaximum", "llvm.vector.reduce.fminimum":
			if (types[0].IsScalableVector)
				return .Invalid;
			return GetMinMaxReductionCost(MinMaxOfReduction(name), types[0], info.mFlags, kind);
		case "llvm.vector.reverse": return GetShuffleCost(.Reverse, type, types[0], default, kind, 0, type);
		case "llvm.experimental.vector.match":
			let searched = types[0];
			if (searched.IsScalableVector)
				return .Invalid;
			let count = CountOf(types[1]);
			if (!Lowering.ShouldExpandVectorMatch(TypeOf(searched), count))
				return GetLegalizationCost(type).cost;
			let one = GetVectorInstrCost(.ExtractElement, types[1], kind, 1) + GetVectorInstrCost(.InsertElement, searched, kind, 0) +
				GetShuffleCost(.Broadcast, searched, searched, default, kind, 0, null) + GetCmpSelInstrCost(.ICmp, searched, type, .IEQ, kind) +
				Arithmetic(.Or, type);
			return one * count + Arithmetic(.And, type);
		case "llvm.experimental.vector.histogram.add", "llvm.experimental.vector.histogram.uadd.sat", "llvm.experimental.vector.histogram.umax",
			"llvm.experimental.vector.histogram.umin":
			if (types[0].IsScalableVector)
				return .Invalid;
			let element = types[1];
			let alignment = mLayout.ABIAlign(element);
			var update = GetVectorInstrCost(.ExtractElement, types[0], kind, 1) + GetMemoryOpCost(.Load, element, alignment, 0, kind) +
				GetMemoryOpCost(.Store, element, alignment, 0, kind);
			switch (name)
			{
			case "llvm.experimental.vector.histogram.add": update += Arithmetic(.Add, element);
			case "llvm.experimental.vector.histogram.uadd.sat": update += GetIntrinsicCost(scope .("llvm.uadd.sat", element, scope IRType[](element)), kind);
			case "llvm.experimental.vector.histogram.umax": update += GetIntrinsicCost(scope .("llvm.umax", element, scope IRType[](element)), kind);
			default: update += GetIntrinsicCost(scope .("llvm.umin", element, scope IRType[](element)), kind);
			}
			return update * CountOf(types[0]);
		case "llvm.get.active.lane.mask":
			if (type.IsScalableVector)
				return .Invalid;
			if (!Lowering.ShouldExpandGetActiveLaneMask(TypeOf(type), TypeOf(types[0])))
				return GetLegalizationCost(type).cost;
			let indices = FixedVector(types[0], CountOf(type));
			return GetTypeBasedIntrinsicCost(scope .("llvm.uadd.sat", indices, default, info.mFlags), kind) +
				GetCmpSelInstrCost(.ICmp, indices, type, .IULT, kind);
		case "llvm.experimental.memset.pattern": return cBasic * 4;
		}

		let op = IntrinsicToISD(name);
		if (op == 0)
			return ScalarizedCost(info, kind, false);
		if (type.IsScalableVector || HasScalable(types))
			return .Invalid;

		let lowering = Lowering;
		let (count, legal) = GetLegalizationCost(type.IsStruct ? type.mContained[0] : type);
		if (lowering.IsOperationLegalOrPromote(op, legal))
		{
			if ((name == "llvm.fabs") && legal.IsFloatingPoint && lowering.IsFAbsFree(legal))
				return 0;
			// Types in several registers have some overhead.
			return (count > 1) ? count * 2 : count;
		}
		if (lowering.IsOperationCustom(op, legal))
			return count * 2;

		switch (name)
		{
		case "llvm.fmuladd": return Arithmetic(.FMul, type) + Arithmetic(.FAdd, type);
		case "llvm.experimental.constrained.fmuladd":
			return GetIntrinsicCost(scope .("llvm.experimental.constrained.fmul", type, types), kind) +
				GetIntrinsicCost(scope .("llvm.experimental.constrained.fadd", type, types), kind);
		case "llvm.smin", "llvm.smax": return SelectOnComparison(type, .ISGT, kind);
		case "llvm.umin", "llvm.umax": return SelectOnComparison(type, .IUGT, kind);
		case "llvm.sadd.with.overflow", "llvm.ssub.with.overflow":
			let sum = type.mContained[0], overflow = type.mContained[1];
			return Arithmetic((name == "llvm.sadd.with.overflow") ? .Add : .Sub, sum) +
				2 * GetCmpSelInstrCost(.ICmp, sum, overflow, .ISGT, kind) + Arithmetic(.Xor, overflow);
		case "llvm.uadd.with.overflow", "llvm.usub.with.overflow":
			let sum = type.mContained[0], overflow = type.mContained[1];
			let isAdd = name == "llvm.uadd.with.overflow";
			return Arithmetic(isAdd ? .Add : .Sub, sum) + GetCmpSelInstrCost(.ICmp, sum, overflow, isAdd ? .IULT : .IUGT, kind);
		case "llvm.smul.with.overflow", "llvm.umul.with.overflow":
			let product = type.mContained[0], overflow = type.mContained[1];
			let wide = product.ExtendedType;
			let isSigned = name == "llvm.smul.with.overflow";
			var cost = 2 * GetCastInstrCost(isSigned ? .SExt : .ZExt, wide, product, .None, kind) + Arithmetic(.Mul, wide) +
				2 * GetCastInstrCost(.Trunc, product, wide, .None, kind) + GetArithmeticInstrCost(.LShr, wide, kind, default, cUniformConstant);
			if (isSigned)
				cost += GetArithmeticInstrCost(.AShr, product, kind, default, cUniformConstant);
			return cost + GetCmpSelInstrCost(.ICmp, product, overflow, .INE, kind);
		case "llvm.sadd.sat", "llvm.ssub.sat", "llvm.uadd.sat", "llvm.usub.sat":
			let isSigned = name.StartsWith("llvm.s");
			let withOverflow = scope String(name.Substring(0, name.Length - 4))..Append(".with.overflow");
			let result = context.GetStruct(scope IRType[](type, type.WithNewBitWidth(1)));
			let cost = GetIntrinsicCost(scope .(withOverflow, result, scope IRType[](type, type), info.mFlags) { mScalarizationCost = info.mScalarizationCost }, kind);
			return isSigned ? cost + Compare(type, .ISGT) + 2 * Select(type, .ISGT) : cost + Select(type, null);
		case "llvm.smul.fix", "llvm.umul.fix":
			let wide = type.ExtendedType;
			return 2 * GetCastInstrCost((name == "llvm.smul.fix") ? .SExt : .ZExt, wide, type, .None, kind) + Arithmetic(.Mul, wide) +
				2 * GetCastInstrCost(.Trunc, type, wide, .None, kind) + GetArithmeticInstrCost(.LShr, type, kind, default, cUniformConstant) +
				GetArithmeticInstrCost(.Shl, type, kind, default, cUniformConstant) + Arithmetic(.Or, type);
		case "llvm.abs": return SelectOnComparison(type, .ISGT, kind) + GetArithmeticInstrCost(.Sub, type, kind, cUniformConstant);
		case "llvm.fshl", "llvm.fshr":
			return Arithmetic(.Or, type) + Arithmetic(.Sub, type) + Arithmetic(.Shl, type) + Arithmetic(.LShr, type) +
				GetArithmeticInstrCost(MathExtras.IsPowerOf2((uint64)type.ScalarSizeInBits) ? .And : .URem, type, kind, default, cUniformConstant) +
				SelectOnComparison(type, .IEQ, kind);
		case "llvm.fptosi.sat", "llvm.fptoui.sat":
			if (types.IsEmpty)
				break;
			let from = types[0];
			let isSigned = name == "llvm.fptosi.sat";
			var cost = GetIntrinsicCost(scope .("llvm.minnum", from, scope IRType[](from, from)), kind) +
				GetIntrinsicCost(scope .("llvm.maxnum", from, scope IRType[](from, from)), kind) +
				GetCastInstrCost(isSigned ? .FPToSI : .FPToUI, type, from, .None, kind);
			if (isSigned)
				cost += GetCmpSelInstrCost(.FCmp, from, type.WithNewBitWidth(1), .UNO, kind) + Select(type, .UNO);
			return cost;
		case "llvm.ucmp", "llvm.scmp":
			let compared = types[0];
			let condition = type.WithNewBitWidth(1);
			let isSigned = name == "llvm.scmp";
			let cost = GetCmpSelInstrCost(.ICmp, compared, condition, isSigned ? .ISGT : .IUGT, kind) +
				GetCmpSelInstrCost(.ICmp, compared, condition, isSigned ? .ISLT : .IULT, kind);
			if (lowering.PreferSelectsOverBooleanArithmetic(TypeOf(compared)))
				return cost + 2 * Select(type, null);
			return cost + 2 * GetCastInstrCost(.ZExt, type, condition, .None, kind) + Arithmetic(.Sub, type);
		case "llvm.maximumnum", "llvm.minimumnum":
			if (lowering.IsOperationLegal((name == "llvm.maximumnum") ? ISD.FMAXNUM_IEEE : ISD.FMINNUM_IEEE, legal))
				return count + GetIntrinsicCost(scope .("llvm.canonicalize", type, scope IRType[](types[0])), kind) * 2;
		}

		let vectors = scope List<IRType>();
		GetResultVectors(type, vectors);
		if (!vectors.IsEmpty)
			return ScalarizedCost(info, kind, true);
		// This becomes a call of the library.
		return (name == "llvm.ctpop") ? (InstructionCost)cExpensive : ((kind == .CodeSize) ? 1 : 10);
	}
}
