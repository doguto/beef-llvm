// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (expandIS_FPCLASS) and llvm/lib/CodeGen/CodeGenCommonISel.cpp (invertFPClassTestIfSimpler)
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// The opposite test if it is simpler, or None.
	static FPClassTest InvertFPClassTestIfSimpler(FPClassTest test, bool useFCmp)
	{
		FPClassTest inverted = .All & ~test;
		switch (inverted)
		{
		case .NaN, .SNaN, .QNaN, .Inf, .PosInf, .NegInf, .Normal, .PosNormal, .NegNormal, .Subnormal, .PosSubnormal, .NegSubnormal, .Zero, .PosZero, .NegZero, .Finite,
			.PosFinite, .NegFinite, .Zero | .NaN, .Subnormal | .Zero, .Subnormal | .Zero | .NaN:
			return inverted;
		// The comparison can check for NaN too. With integers this takes more instructions.
		case .Inf | .NaN, .PosInf | .NaN, .NegInf | .NaN: return useFCmp ? inverted : .None;
		default: return .None;
		}
	}

	/// Whether a comparison with zero does the test: true with an ordered one, false with an unordered one.
	static bool? IsFCmpEqualZero(FPClassTest test, FloatKind kind, MachineFunction func)
	{
		let ordered = test & ~.NaN, nan = test & .NaN;
		if ((nan != .None) && (nan != .NaN))
			return null;
		let mode = func.mSource.GetDenormalMode(kind);
		if (((ordered == .Zero) && (mode.mInput == .IEEE)) || ((ordered == (.Zero | .Subnormal)) && mode.InputsAreZero))
			return nan == .None;
		return null;
	}

	/// Computes llvm.is.fpclass with comparisons, of floating-point values if exceptions do not matter and else of integers.
	public SDValue ExpandISFPClass(EVT resultVT, SDValue value, FPClassTest originalTest, SDNodeFlags flags, SDLoc loc, SelectionDAG dag)
	{
		let type = value.Type;
		var test = originalTest;
		// Some of these arise after simplification.
		if (test == .None)
			return dag.GetBoolConstant(false, loc, resultVT, type);
		if (test == .All)
			return dag.GetBoolConstant(true, loc, resultVT, type);
		if (type == MVT.ppcf128)
			CodeGenError.Fatal("llvm.is.fpclass of ppc_fp128");
		let scalarVT = type.Scalar;
		let kind = scalarVT.FloatKind;
		let isF80 = scalarVT == MVT.f80;

		if (flags.Has(.NoFPExcept) && IsOperationLegalOrCustom(ISD.SETCC, scalarVT))
		{
			let scalar = scalarVT.Simple;
			var mask = test;
			bool isInverted = false;
			let opposite = InvertFPClassTestIfSimpler(mask, true);
			if (opposite != .None)
			{
				mask = opposite;
				isInverted = true;
			}
			CondCode orderedEqual = isInverted ? .SETUNE : .SETOEQ, unorderedEqual = isInverted ? .SETONE : .SETUEQ;
			// Without NaN, unless only one kind of NaN is asked for.
			let ordered = ((mask & .NaN) == .NaN) ? (mask & ~.NaN) : mask;
			let isOrdered = mask == ordered;

			if (let isOrderedZero = IsFCmpEqualZero(mask, kind, dag.mMF))
			{
				let condition = isOrderedZero ? orderedEqual : unorderedEqual;
				if (IsCondCodeLegalOrCustom(condition, scalar))
					return dag.GetSetCC(loc, resultVT, value, dag.GetConstantFP(0.0, loc, type), condition);
			}
			if ((mask == .NaN) && IsCondCodeLegalOrCustom(isInverted ? .SETO : .SETUO, scalar))
				return dag.GetSetCC(loc, resultVT, value, value, isInverted ? .SETO : .SETUO);
			let infinityCondition = (mask == .Inf) ? orderedEqual : unorderedEqual;
			if (((mask == .Inf) || (mask == (.Inf | .NaN))) && IsCondCodeLegalOrCustom(infinityCondition, scalar) && IsOperationLegalOrCustom(ISD.FABS, scalarVT) &&
				(IsOperationLegal(ISD.ConstantFP, scalarVT) || (type.IsVector && IsOperationLegalOrCustom(ISD.BUILD_VECTOR, type))))
			{
				let magnitude = dag.GetNode(ISD.FABS, loc, type, value);
				return dag.GetSetCC(loc, resultVT, magnitude, dag.GetConstantFP(APFloat.Infinity(kind), loc, type), infinityCondition);
			}
			let equal = isOrdered ? orderedEqual : unorderedEqual;
			if (((ordered == .PosInf) || (ordered == .NegInf)) && IsCondCodeLegalOrCustom(equal, type.Simple))
				return dag.GetSetCC(loc, resultVT, value, dag.GetConstantFP(APFloat.Infinity(kind, ordered == .NegInf), loc, type), equal);
			if ((ordered == (.Subnormal | .Zero)) && !isOrdered)
			{
				// issubnormal(x) || iszero(x) || isnan(x) --> !(fabs(x) >= smallest normal)
				CondCode condition = isInverted ? .SETOGE : .SETULT;
				if (IsCondCodeLegalOrCustom(condition, scalar))
				{
					let magnitude = dag.GetNode(ISD.FABS, loc, type, value);
					return dag.GetSetCC(loc, resultVT, magnitude, dag.GetConstantFP(APFloat.SmallestNormalized(kind), loc, type), condition);
				}
			}
			if (mask == .Normal)
			{
				CondCode finite = isInverted ? .SETUGE : .SETOLT, normal = isInverted ? .SETOLT : .SETUGE;
				if (IsCondCodeLegalOrCustom(finite, scalar) && IsCondCodeLegalOrCustom(normal, scalar) && IsFAbsFree(type))
				{
					let infinity = dag.GetConstantFP(APFloat.Infinity(kind), loc, type);
					let smallest = dag.GetConstantFP(APFloat.SmallestNormalized(kind), loc, type);
					let magnitude = dag.GetNode(ISD.FABS, loc, type, value);
					let isFinite = dag.GetSetCC(loc, resultVT, magnitude, infinity, finite);
					let isNormal = dag.GetSetCC(loc, resultVT, magnitude, smallest, normal);
					return dag.GetNode(isInverted ? ISD.OR : ISD.AND, loc, resultVT, isFinite, isNormal);
				}
			}
		}

		// Some checks may be done as inverted ones.
		bool isInverted = false;
		let opposite = InvertFPClassTestIfSimpler(test, false);
		if (opposite != .None)
		{
			test = opposite;
			isInverted = true;
		}

		// With integers: the sign, and an exponent between that of zeros and that of infinities.
		let bits = scalarVT.Bits;
		let integerVT = type.IsVector ? EVT.Vector(EVT.Integer(bits), type.Count, type.IsScalableVector) : EVT.Integer(bits);
		let asInteger = dag.GetBitcast(integerVT, value);
		let signBit = APInt.SignedMin(bits);
		let valueMask = APInt.SignedMax(bits);
		let infinity = APFloat.Infinity(kind).mBits;
		// x86_fp80 has the integer bit in the value.
		const int cIntegerBit = 63;
		let exponentMask = isF80 ? infinity.WithBit(cIntegerBit, false) : infinity;
		let mantissa = APFloat.Largest(kind).mBits & ~infinity;
		let quietBit = APInt(bits, 0).WithBit(mantissa.ActiveBits - 1, true);

		let valueMaskNode = dag.GetConstant(valueMask, loc, integerVT);
		let signBitNode = dag.GetConstant(signBit, loc, integerVT);
		let exponentMaskNode = dag.GetConstant(exponentMask, loc, integerVT);
		let zero = dag.GetConstant(0, loc, integerVT);
		let infinityNode = dag.GetConstant(infinity, loc, integerVT);
		let inversionMask = dag.GetConstant(APInt.AllOnes(resultVT.ScalarBits), loc, resultVT);

		SDValue result = .();
		void Append(SDValue part)
		{
			if (part.IsValid)
				result = result.IsValid ? dag.GetNode(ISD.OR, loc, resultVT, result, part) : part;
		}
		SDValue integerBitIsSet = .();
		SDValue GetIntegerBitIsSet()
		{
			if (!integerBitIsSet.IsValid)
			{
				let mask = dag.GetConstant(APInt(bits, 0).WithBit(cIntegerBit, true), loc, integerVT);
				integerBitIsSet = dag.GetSetCC(loc, resultVT, dag.GetNode(ISD.AND, loc, integerVT, asInteger, mask), zero, .SETNE);
			}
			return integerBitIsSet;
		}

		let magnitude = dag.GetNode(ISD.AND, loc, integerVT, asInteger, valueMaskNode);
		let sign = dag.GetSetCC(loc, resultVT, asInteger, zero, .SETLT);
		SDValue Negative(SDValue part) => dag.GetNode(ISD.AND, loc, resultVT, part, sign);

		// Pseudo values make this wrong for x86_fp80.
		if (!isF80)
		{
			let finite = test & .Finite;
			if (finite == .Finite)
			{
				Append(dag.GetSetCC(loc, resultVT, magnitude, exponentMaskNode, .SETLT));
				test &= ~.Finite;
			}
			else if (finite == .PosFinite)
			{
				// Unsigned, so that negative values are larger.
				Append(dag.GetSetCC(loc, resultVT, asInteger, exponentMaskNode, .SETULT));
				test &= ~.PosFinite;
			}
			else if (finite == .NegFinite)
			{
				Append(Negative(dag.GetSetCC(loc, resultVT, magnitude, exponentMaskNode, .SETLT)));
				test &= ~.NegFinite;
			}
		}

		if ((test & (.Zero | .Subnormal)) == (.Zero | .Subnormal))
		{
			let exponent = dag.GetNode(ISD.AND, loc, integerVT, asInteger, exponentMaskNode);
			Append(dag.GetSetCC(loc, resultVT, exponent, zero, .SETEQ));
			test &= ~(.Zero | .Subnormal);
		}

		let zeros = test & .Zero;
		if (zeros == .PosZero)
			Append(dag.GetSetCC(loc, resultVT, asInteger, zero, .SETEQ));
		else if (zeros == .Zero)
			Append(dag.GetSetCC(loc, resultVT, magnitude, zero, .SETEQ));
		else if (zeros != .None)
			Append(dag.GetSetCC(loc, resultVT, asInteger, signBitNode, .SETEQ));

		let subnormals = test & .Subnormal;
		if (subnormals != .None)
		{
			// issubnormal(V) ==> unsigned(abs(V) - 1) < (all mantissa bits set)
			let checkedValue = (subnormals == .PosSubnormal) ? asInteger : magnitude;
			let mantissaNode = dag.GetConstant(mantissa, loc, integerVT);
			let less = dag.GetNode(ISD.SUB, loc, integerVT, checkedValue, dag.GetConstant(1, loc, integerVT));
			let part = dag.GetSetCC(loc, resultVT, less, mantissaNode, .SETULT);
			Append((subnormals == .NegSubnormal) ? Negative(part) : part);
		}

		let infinities = test & .Inf;
		if (infinities == .PosInf)
			Append(dag.GetSetCC(loc, resultVT, asInteger, infinityNode, .SETEQ));
		else if (infinities == .Inf)
			Append(dag.GetSetCC(loc, resultVT, magnitude, infinityNode, .SETEQ));
		else if (infinities != .None)
			Append(dag.GetSetCC(loc, resultVT, asInteger, dag.GetConstant(APFloat.Infinity(kind, true).mBits, loc, integerVT), .SETEQ));

		let nans = test & .NaN;
		if (nans != .None)
		{
			let quiet = dag.GetConstant(infinity | quietBit, loc, integerVT);
			if (nans == .NaN)
			{
				var part = dag.GetSetCC(loc, resultVT, magnitude, infinityNode, .SETGT);
				if (isF80)
				{
					// Values that no operation makes count as NaN: those whose integer bit does not fit the exponent.
					let exponent = dag.GetNode(ISD.AND, loc, integerVT, magnitude, exponentMaskNode);
					let exponentIsZero = dag.GetSetCC(loc, resultVT, exponent, zero, .SETEQ);
					let isPseudo = dag.GetSetCC(loc, resultVT, GetIntegerBitIsSet(), exponentIsZero, .SETEQ);
					part = dag.GetNode(ISD.OR, loc, resultVT, part, isPseudo);
				}
				Append(part);
			}
			else if (nans == .QNaN)
				Append(dag.GetSetCC(loc, resultVT, magnitude, quiet, .SETGE));
			else
			{
				let isNaN = dag.GetSetCC(loc, resultVT, magnitude, infinityNode, .SETGT);
				let isNotQuiet = dag.GetSetCC(loc, resultVT, magnitude, quiet, .SETLT);
				Append(dag.GetNode(ISD.AND, loc, resultVT, isNaN, isNotQuiet));
			}
		}

		let normals = test & .Normal;
		if (normals != .None)
		{
			// isnormal(V) ==> (0 < exp < max_exp) ==> (unsigned(exp-1) < (max_exp-1))
			let lowest = exponentMask & ~exponentMask.Shl(1);
			let less = dag.GetNode(ISD.SUB, loc, integerVT, magnitude, dag.GetConstant(lowest, loc, integerVT));
			var part = dag.GetSetCC(loc, resultVT, less, dag.GetConstant(exponentMask - lowest, loc, integerVT), .SETULT);
			if (normals == .NegNormal)
				part = Negative(part);
			else if (normals == .PosNormal)
				part = dag.GetNode(ISD.AND, loc, resultVT, part, dag.GetNode(ISD.XOR, loc, resultVT, sign, inversionMask));
			if (isF80)
				part = dag.GetNode(ISD.AND, loc, resultVT, part, GetIntegerBitIsSet());
			Append(part);
		}

		if (!result.IsValid)
			return dag.GetConstant(isInverted ? 1 : 0, loc, resultVT);
		return isInverted ? dag.GetNode(ISD.XOR, loc, resultVT, result, inversionMask) : result;
	}
}
