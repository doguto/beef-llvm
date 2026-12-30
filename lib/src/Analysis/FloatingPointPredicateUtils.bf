// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/GenericFloatingPointPredicateUtils.h and llvm/lib/Analysis/FloatingPointPredicateUtils.cpp
using System;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

extension ValueTracking
{
	/// The tested value (null when nothing is known), its classes if the compare is true, and if it is false.
	public typealias ImpliedClass = (Value, FPClassTest, FPClassTest);

	static APFloat? MatchConstantFloat(Value value)
	{
		APFloat result = default;
		if (!Match(value, m_APFloatAllowPoison(ref result)))
			return null;
		return result;
	}

	/// Return the return value for fcmpImpliesClass for a compare that produces
	/// an exact class test.
	public static ImpliedClass ExactClass(Value v, FPClassTest m)
	{
		return (v, m, ~m);
	}

	/// Returns a pair of values, which if passed to llvm.is.fpclass, returns the
	/// same result as an fcmp with the given operands.
	public static (Value, FPClassTest) FcmpToClassTest(CmpPredicate pred, IRFunction func, Value lhs, Value rhs, bool lookThroughSrc = true)
	{
		let constRHS = MatchConstantFloat(rhs);
		if (constRHS == null)
			return (null, FPClassTest.All);

		return FcmpToClassTest(pred, func, lhs, constRHS.Value, lookThroughSrc);
	}

	public static (Value, FPClassTest) FcmpToClassTest(CmpPredicate pred, IRFunction func, Value lhs, APFloat constRHS, bool lookThroughSrc = true)
	{

		let (src, classIfTrue, classIfFalse) = FcmpImpliesClass(pred, func, lhs, constRHS, lookThroughSrc);

		if ((src != null) && (classIfTrue == ~classIfFalse))
			return (src, classIfTrue);

		return (null, FPClassTest.All);
	}

	/// Compute the possible floating-point classes that \p LHS could be based on
	/// fcmp \Pred \p LHS, \p RHS.
	///
	/// \returns { TestedValue, ClassesIfTrue, ClassesIfFalse }
	///
	/// If the compare returns an exact class test, ClassesIfTrue == /// ~ClassesIfFalse
	///
	/// This is a less exact version of fcmpToClassTest (e.g. fcmpToClassTest will
	/// only succeed for a test of x > 0 implies positive, but not x > 1).
	///
	/// If \p LookThroughSrc is true, consider the input value when computing the
	/// mask. This may look through sign bit operations.
	///
	/// If \p LookThroughSrc is false, ignore the source value (i.e. the first
	/// pair element will always be LHS.
	///
	public static ImpliedClass FcmpImpliesClass(CmpPredicate pred, IRFunction func, Value lhs, FPClassTest rhsClass, bool lookThroughSrc = true)
	{
		var rhsClass;
		Debug.Assert(rhsClass != FPClassTest.None);
		Value src = lhs;

		if (pred == .FTrue)
			return ExactClass(src, FPClassTest.All);

		if (pred == .FFalse)
			return ExactClass(src, FPClassTest.None);

		FPClassTest origClass = rhsClass;

		bool isNegativeRHS = ((rhsClass & FPClassTest.Negative) == rhsClass);
		bool isPositiveRHS = ((rhsClass & FPClassTest.Positive) == rhsClass);
		bool isNaN = ((rhsClass & ~FPClassTest.NaN) == FPClassTest.None);

		if (isNaN)
		{
			// fcmp o__ x, nan -> false
			// fcmp u__ x, nan -> true
			return ExactClass(src, pred.IsOrdered ? FPClassTest.None : FPClassTest.All);
		}

		// fcmp ord x, zero|normal|subnormal|inf -> ~FPClassTest.NaN
		if (pred == .ORD)
			return ExactClass(src, ~FPClassTest.NaN);

		// fcmp uno x, zero|normal|subnormal|inf -> FPClassTest.NaN
		if (pred == .UNO)
			return ExactClass(src, FPClassTest.NaN);

		bool isFabs = lookThroughSrc && Match(lhs, m_FAbs(m_Value(ref src)));
		if (isFabs)
			rhsClass = FPClasses.InverseFabs(rhsClass);

		bool isZero = ((origClass & FPClassTest.Zero) == origClass);
		if (isZero)
		{
			Debug.Assert(pred != .ORD && pred != .UNO);
			// Compares with FPClassTest.None are only exactly equal to FPClassTest.Zero if input
			// denormals are not flushed.
			// TODO: Handle DAZ by expanding masks to cover subnormal cases.
			if (func.GetDenormalMode(lhs.mType.ScalarType.FloatKind).mInput != .IEEE)
				return (null, FPClassTest.All, FPClassTest.All);

			ImpliedClass ExactClassOf(FPClassTest mask)
			{
				var mask;
				if (isFabs)
					mask = FPClasses.InverseFabs(mask);
				return ExactClass(src, mask);
			}

			switch (pred)
			{
			case .OEQ: // Match x == 0.0
				return ExactClass(src, FPClassTest.Zero);
			case .UEQ: // Match isnan(x) || (x == 0.0)
				return ExactClass(src, FPClassTest.Zero | FPClassTest.NaN);
			case .UNE: // Match (x != 0.0)
				return ExactClass(src, ~FPClassTest.Zero);
			case .ONE: // Match !isnan(x) && x != 0.0
				return ExactClass(src, ~FPClassTest.NaN & ~FPClassTest.Zero);
			case .ORD:
				// Canonical form of ord/uno is with a zero. We could also handle
				// non-canonical other non-NaN constants or LHS == RHS.
				return ExactClass(src, ~FPClassTest.NaN);
			case .UNO:
				return ExactClass(src, FPClassTest.NaN);
			case .OGT: // x > 0
				return ExactClassOf(FPClassTest.PosSubnormal | FPClassTest.PosNormal | FPClassTest.PosInf);
			case .UGT: // isnan(x) || x > 0
				return ExactClassOf(FPClassTest.PosSubnormal | FPClassTest.PosNormal | FPClassTest.PosInf | FPClassTest.NaN);
			case .OGE: // x >= 0
				return ExactClassOf(FPClassTest.Positive | FPClassTest.NegZero);
			case .UGE: // isnan(x) || x >= 0
				return ExactClassOf(FPClassTest.Positive | FPClassTest.NegZero | FPClassTest.NaN);
			case .OLT: // x < 0
				return ExactClassOf(FPClassTest.NegSubnormal | FPClassTest.NegNormal | FPClassTest.NegInf);
			case .ULT: // isnan(x) || x < 0
				return ExactClassOf(FPClassTest.NegSubnormal | FPClassTest.NegNormal | FPClassTest.NegInf | FPClassTest.NaN);
			case .OLE: // x <= 0
				return ExactClassOf(FPClassTest.Negative | FPClassTest.PosZero);
			case .ULE: // isnan(x) || x <= 0
				return ExactClassOf(FPClassTest.Negative | FPClassTest.PosZero | FPClassTest.NaN);
			default:
				Runtime.FatalError("all compare types are handled");
			}
		}

		bool isDenormalRHS = ((origClass & FPClassTest.Subnormal) == origClass);

		bool isInf = ((origClass & FPClassTest.Inf) == origClass);
		if (isInf)
		{
			FPClassTest mask = FPClassTest.All;

			switch (pred)
			{
			case .OEQ, .UNE:
				{
				// Match __builtin_isinf patterns
				//
				//   fcmp oeq x, +inf -> is_fpclass x, FPClassTest.PosInf
				//   fcmp oeq fabs(x), +inf -> is_fpclass x, FPClassTest.Inf
				//   fcmp oeq x, -inf -> is_fpclass x, FPClassTest.NegInf
				//   fcmp oeq fabs(x), -inf -> is_fpclass x, 0 -> false
				//
				//   fcmp une x, +inf -> is_fpclass x, ~FPClassTest.PosInf
				//   fcmp une fabs(x), +inf -> is_fpclass x, ~FPClassTest.Inf
				//   fcmp une x, -inf -> is_fpclass x, ~FPClassTest.NegInf
				//   fcmp une fabs(x), -inf -> is_fpclass x, FPClassTest.All -> true
				if (isNegativeRHS)
				{
					mask = FPClassTest.NegInf;
					if (isFabs)
						mask = FPClassTest.None;
				}
				else
				{
					mask = FPClassTest.PosInf;
					if (isFabs)
						mask |= FPClassTest.NegInf;
				}
							}
			case .ONE, .UEQ:
				{
				// Match __builtin_isinf patterns
				//   fcmp one x, -inf -> is_fpclass x, FPClassTest.NegInf
				//   fcmp one fabs(x), -inf -> is_fpclass x, ~FPClassTest.NegInf & ~FPClassTest.NaN
				//   fcmp one x, +inf -> is_fpclass x, ~FPClassTest.NegInf & ~FPClassTest.NaN
				//   fcmp one fabs(x), +inf -> is_fpclass x, ~FPClassTest.Inf & FPClassTest.NaN
				//
				//   fcmp ueq x, +inf -> is_fpclass x, FPClassTest.PosInf|FPClassTest.NaN
				//   fcmp ueq (fabs x), +inf -> is_fpclass x, FPClassTest.Inf|FPClassTest.NaN
				//   fcmp ueq x, -inf -> is_fpclass x, FPClassTest.NegInf|FPClassTest.NaN
				//   fcmp ueq fabs(x), -inf -> is_fpclass x, FPClassTest.NaN
				if (isNegativeRHS)
				{
					mask = ~FPClassTest.NegInf & ~FPClassTest.NaN;
					if (isFabs)
						mask = ~FPClassTest.NaN;
				}
				else
				{
					mask = ~FPClassTest.PosInf & ~FPClassTest.NaN;
					if (isFabs)
						mask &= ~FPClassTest.NegInf;
				}

							}
			case .OLT, .UGE:
				{
				if (isNegativeRHS)
				{
					// No value is ordered and less than negative infinity.
					// All values are unordered with or at least negative infinity.
					// fcmp olt x, -inf -> false
					// fcmp uge x, -inf -> true
					mask = FPClassTest.None;
					break;
				}

				// fcmp olt fabs(x), +inf -> FPClassTest.Finite
				// fcmp uge fabs(x), +inf -> ~FPClassTest.Finite
				// fcmp olt x, +inf -> FPClassTest.Finite|FPClassTest.NegInf
				// fcmp uge x, +inf -> ~(FPClassTest.Finite|FPClassTest.NegInf)
				mask = FPClassTest.Finite;
				if (!isFabs)
					mask |= FPClassTest.NegInf;
							}
			case .OGE, .ULT:
				{
				if (isNegativeRHS)
				{
					// fcmp oge x, -inf -> ~FPClassTest.NaN
					// fcmp oge fabs(x), -inf -> ~FPClassTest.NaN
					// fcmp ult x, -inf -> FPClassTest.NaN
					// fcmp ult fabs(x), -inf -> FPClassTest.NaN
					mask = ~FPClassTest.NaN;
					break;
				}

				// fcmp oge fabs(x), +inf -> FPClassTest.Inf
				// fcmp oge x, +inf -> FPClassTest.PosInf
				// fcmp ult fabs(x), +inf -> ~FPClassTest.Inf
				// fcmp ult x, +inf -> ~FPClassTest.PosInf
				mask = FPClassTest.PosInf;
				if (isFabs)
					mask |= FPClassTest.NegInf;
							}
			case .OGT, .ULE:
				{
				if (isNegativeRHS)
				{
					// fcmp ogt x, -inf -> fcmp one x, -inf
					// fcmp ogt fabs(x), -inf -> fcmp ord x, x
					// fcmp ule x, -inf -> fcmp ueq x, -inf
					// fcmp ule fabs(x), -inf -> fcmp uno x, x
					mask = isFabs ? ~FPClassTest.NaN : ~(FPClassTest.NegInf | FPClassTest.NaN);
					break;
				}

				// No value is ordered and greater than infinity.
				mask = FPClassTest.None;
							}
			case .OLE, .UGT:
				{
				if (isNegativeRHS)
				{
					mask = isFabs ? FPClassTest.None : FPClassTest.NegInf;
					break;
				}

				// fcmp ole x, +inf -> fcmp ord x, x
				// fcmp ole fabs(x), +inf -> fcmp ord x, x
				// fcmp ole x, -inf -> fcmp oeq x, -inf
				// fcmp ole fabs(x), -inf -> false
				mask = ~FPClassTest.NaN;
							}
			default:
				Runtime.FatalError("all compare types are handled");
			}

			// Invert the comparison for the unordered cases.
			if (pred.IsUnordered)
				mask = ~mask;

			return ExactClass(src, mask);
		}

		if (pred == .OEQ)
			return (src, rhsClass, FPClassTest.All);

		if (pred == .UEQ)
		{
			FPClassTest class_ = rhsClass | FPClassTest.NaN;
			return (src, class_, ~FPClassTest.NaN);
		}

		if (pred == .ONE)
			return (src, ~FPClassTest.NaN, rhsClass | FPClassTest.NaN);

		if (pred == .UNE)
			return (src, FPClassTest.All, rhsClass);

		
		if (isNegativeRHS)
		{
			// TODO: Handle fneg(fabs)
			if (isFabs)
			{
				// fabs(x) o> -k -> fcmp ord x, x
				// fabs(x) u> -k -> true
				// fabs(x) o< -k -> false
				// fabs(x) u< -k -> fcmp uno x, x
				switch (pred)
				{
				case .OGT, .OGE:
					return (src, ~FPClassTest.NaN, FPClassTest.NaN);
				case .UGT, .UGE:
					return (src, FPClassTest.All, FPClassTest.None);
				case .OLT, .OLE:
					return (src, FPClassTest.None, FPClassTest.All);
				case .ULT, .ULE:
					return (src, FPClassTest.NaN, ~FPClassTest.NaN);
				default:
					break;
				}

				return (null, FPClassTest.All, FPClassTest.All);
			}

			FPClassTest classesLE = FPClassTest.NegInf | FPClassTest.NegNormal;
			FPClassTest classesGE = FPClassTest.Positive | FPClassTest.NegZero | FPClassTest.NegSubnormal;

			if (isDenormalRHS)
				classesLE |= FPClassTest.NegSubnormal;
			else
				classesGE |= FPClassTest.NegNormal;

			switch (pred)
			{
			case .OGT, .OGE:
				return (src, classesGE, ~classesGE | rhsClass);
			case .UGT, .UGE:
				return (src, classesGE | FPClassTest.NaN, ~(classesGE | FPClassTest.NaN) | rhsClass);
			case .OLT, .OLE:
				return (src, classesLE, ~classesLE | rhsClass);
			case .ULT, .ULE:
				return (src, classesLE | FPClassTest.NaN, ~(classesLE | FPClassTest.NaN) | rhsClass);
			default:
				break;
			}
		}
		else if (isPositiveRHS)
		{
			FPClassTest classesGE = FPClassTest.PosNormal | FPClassTest.PosInf;
			FPClassTest classesLE = FPClassTest.Negative | FPClassTest.PosZero | FPClassTest.PosSubnormal;
			if (isDenormalRHS)
				classesGE |= FPClassTest.PosSubnormal;
			else
				classesLE |= FPClassTest.PosNormal;

			if (isFabs)
			{
				classesGE = FPClasses.InverseFabs(classesGE);
				classesLE = FPClasses.InverseFabs(classesLE);
			}

			switch (pred)
			{
			case .OGT, .OGE:
				return (src, classesGE, ~classesGE | rhsClass);
			case .UGT, .UGE:
				return (src, classesGE | FPClassTest.NaN, ~(classesGE | FPClassTest.NaN) | rhsClass);
			case .OLT, .OLE:
				return (src, classesLE, ~classesLE | rhsClass);
			case .ULT, .ULE:
				return (src, classesLE | FPClassTest.NaN, ~(classesLE | FPClassTest.NaN) | rhsClass);
			default:
				break;
			}
		}

		return (null, FPClassTest.All, FPClassTest.All);
	}

	public static ImpliedClass FcmpImpliesClass(CmpPredicate pred, IRFunction func, Value lhs, APFloat constRHS, bool lookThroughSrc = true)
	{
		// We can refine checks against smallest normal / largest denormal to an
		// exact class test.
		if (!constRHS.IsNegative && constRHS.IsSmallestNormalized)
		{
			Value src = lhs;
			bool isFabs = lookThroughSrc && Match(lhs, m_FAbs(m_Value(ref src)));

			FPClassTest mask = default;
			// Match pattern that's used in __builtin_isnormal.
			switch (pred)
			{
			case .OLT, .UGE:
				{
				// fcmp olt x, smallest_normal ->
				// FPClassTest.NegInf|FPClassTest.NegNormal|FPClassTest.Subnormal|FPClassTest.Zero fcmp olt fabs(x),
				// smallest_normal -> FPClassTest.Subnormal|FPClassTest.Zero fcmp uge x, smallest_normal ->
				// FPClassTest.NaN|FPClassTest.PosNormal|FPClassTest.PosInf fcmp uge fabs(x), smallest_normal ->
				// ~(FPClassTest.Subnormal|FPClassTest.Zero)
				mask = FPClassTest.Zero | FPClassTest.Subnormal;
				if (!isFabs)
					mask |= FPClassTest.NegNormal | FPClassTest.NegInf;

							}
			case .OGE, .ULT:
				{
				// fcmp oge x, smallest_normal -> FPClassTest.PosNormal | FPClassTest.PosInf
				// fcmp oge fabs(x), smallest_normal -> FPClassTest.Inf | FPClassTest.Normal
				// fcmp ult x, smallest_normal -> ~(FPClassTest.PosNormal | FPClassTest.PosInf)
				// fcmp ult fabs(x), smallest_normal -> ~(FPClassTest.Inf | FPClassTest.Normal)
				mask = FPClassTest.PosInf | FPClassTest.PosNormal;
				if (isFabs)
					mask |= FPClassTest.NegInf | FPClassTest.NegNormal;
							}
			default:
				return FcmpImpliesClass(pred, func, lhs, FPClasses.Classify(constRHS), lookThroughSrc);
			}

			// Invert the comparison for the unordered cases.
			if (pred.IsUnordered)
				mask = ~mask;

			return ExactClass(src, mask);
		}

		return FcmpImpliesClass(pred, func, lhs, FPClasses.Classify(constRHS), lookThroughSrc);
	}

	public static ImpliedClass FcmpImpliesClass(CmpPredicate pred, IRFunction func, Value lhs, Value rhs, bool lookThroughSrc = true)
	{
		let constRHS = MatchConstantFloat(rhs);
		if (constRHS == null)
			return (null, FPClassTest.All, FPClassTest.All);

		// TODO: Just call computeKnownFPClass for RHS to handle non-constants.
		return FcmpImpliesClass(pred, func, lhs, constRHS.Value, lookThroughSrc);
	}
}
