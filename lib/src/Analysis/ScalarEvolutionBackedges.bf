// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (how often loops run)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

extension ScalarEvolution
{
	static int GetConstantTripCount(SCEVConstant exitCount)
	{
		if (exitCount == null)
			return 0;

		let exitConst = exitCount.mValue;

		// Guard against huge trip counts.
		if (exitConst.mValue.ActiveBits > 32)
			return 0;

		// In case of integer overflow, this returns 0, which is correct.
		return (int)((uint32)exitConst.ZExtValue &+ 1);
	}

	/// Push PHI nodes in the header of the given loop onto the given Worklist.
	static void PushLoopPHIs(Loop l, List<Instruction> worklist, HashSet<Instruction> visited)
	{
		let header = l.Header;

		// Push all Loop-header PHIs onto the Worklist stack.
		for (var pn in header.Phis)
		{
			if (visited.Add(pn))
				worklist.Add(pn);
		}
	}

	public static ConstantInt EvaluateConstantChrecAtConstant(SCEVAddRecExpr addRec, ConstantInt c, ScalarEvolution se)
	{
		let inVal = se.GetConstant(c);
		let val = addRec.EvaluateAtIteration(inVal, se);
		return ((SCEVConstant)val).mValue;
	}

	/// Return true if we can constant fold an instruction of the specified type,
	/// assuming that all operands were constants.
	static bool CanConstantFold(Instruction inst)
	{
		if (IsBinaryOperator(inst) || (inst is CmpInst) || IsSelectInst(inst) || IsCastInst(inst) || (inst is GetElementPtrInst) ||
			IsLoadInst(inst) || IsExtractValueInst(inst))
			return true;

		if (let ci = AsCallInst(inst))
		{
			if (let f = ci.CalledFunction)
				return ConstantFolding.CanConstantFoldCallTo(ci, f);
		}
		return false;
	}

	/// Determine whether this instruction can constant evolve within this loop
	/// assuming its operands can all constant evolve.
	static bool CanConstantEvolve(Instruction inst, Loop l)
	{
		// An instruction outside of the loop can't be derived from a loop PHI.
		if (!l.Contains(inst.mParent))
			return false;

		if (inst is PHINode)
		{
			// We don't currently keep track of the control flow needed to evaluate
			// PHIs, so we cannot handle PHIs inside of loops.
			return l.Header == inst.mParent;
		}

		// If we won't be able to constant fold this expression even if the operands
		// are constants, bail early.
		return CanConstantFold(inst);
	}

	/// getConstantEvolvingPHIOperands - Implement getConstantEvolvingPHI by
	/// recursing through each instruction operand until reaching a loop header phi.
	static PHINode GetConstantEvolvingPHIOperands(Instruction useInst, Loop l, Dictionary<Instruction, PHINode> phiMap, int depth)
	{
		if (depth > cMaxConstantEvolvingDepth)
			return null;

		// Otherwise, we can evaluate this instruction if all of its operands are
		// constant or derived from a PHI node themselves.
		PHINode phi = null;
		for (let op in useInst.Operands)
		{
			if (op is Constant)
				continue;

			let opInst = op as Instruction;
			if (opInst == null || !CanConstantEvolve(opInst, l))
				return null;

			var p = opInst as PHINode;
			if (p == null)
			{
				// If this operand is already visited, reuse the prior result.
				// We may have P != PHI if this is the deepest point at which the
				// inconsistent paths meet.
				p = phiMap.GetValueOrDefault(opInst);
			}
			if (p == null)
			{
				// Recurse and memoize the results, whether a phi is found or not.
				// This recursive call invalidates pointers into PHIMap.
				p = GetConstantEvolvingPHIOperands(opInst, l, phiMap, depth + 1);
				phiMap[opInst] = p;
			}
			if (p == null)
				return null;
			// Not evolving from PHI
			if (phi != null && phi != p)
				return null;
			// Evolving from multiple different PHIs.
			phi = p;
		}
		// This is a expression evolving from a constant PHI!
		return phi;
	}

	/// getConstantEvolvingPHI - Given an LLVM value and a loop, return a PHI node
	/// in the loop that V is derived from.  We allow arbitrary operations along the
	/// way, but the operands of an operation must either be constants or a value
	/// derived from a constant PHI.  If this expression does not fit with these
	/// constraints, return null.
	static PHINode GetConstantEvolvingPHI(Value v, Loop l)
	{
		let inst = v as Instruction;
		if (inst == null || !CanConstantEvolve(inst, l))
			return null;

		if (let pn = inst as PHINode)
			return pn;

		// Record non-constant instructions contained by the loop.
		let phiMap = scope Dictionary<Instruction, PHINode>();
		return GetConstantEvolvingPHIOperands(inst, l, phiMap, 0);
	}

	/// EvaluateExpression - Given an expression that passes the
	/// getConstantEvolvingPHI predicate, evaluate its value assuming the PHI node
	/// in the loop has the value PHIVal.  If we can't fold this expression for some
	/// reason, return null.
	static Constant EvaluateExpression(Value v, Loop l, Dictionary<Instruction, Constant> vals, DataLayout dl, TargetLibraryInfo tli)
	{
		// Convenient constant check, but redundant for recursive calls.
		if (let c = v as Constant)
			return c;
		let inst = v as Instruction;
		if (inst == null)
			return null;

		if (let c = vals.GetValueOrDefault(inst))
			return c;

		// An instruction inside the loop depends on a value outside the loop that we
		// weren't given a mapping for, or a value such as a call inside the loop.
		if (!CanConstantEvolve(inst, l))
			return null;

		// An unmapped PHI can be due to a branch or another loop inside this loop,
		// or due to this not being the initial iteration through a loop where we
		// couldn't compute the evolution of this particular PHI last time.
		if (inst is PHINode)
			return null;

		let operands = scope List<Constant>(inst.NumOperands);

		for (int i = 0, int e = inst.NumOperands; i != e; i++)
		{
			let operand = inst.GetOperand(i) as Instruction;
			if (operand == null)
			{
				let constant = inst.GetOperand(i) as Constant;
				if (constant == null)
					return null;
				operands.Add(constant);
				continue;
			}
			let c = EvaluateExpression(operand, l, vals, dl, tli);
			vals[operand] = c;
			if (c == null)
				return null;
			operands.Add(c);
		}

		return ConstantFolding.ConstantFoldInstOperands(inst, operands, dl, tli, false);
	}

	// If every incoming value to PN except the one for BB is a specific Constant,
	// return that, else return nullptr.
	static Constant GetOtherIncomingValue(PHINode pn, BasicBlock bb)
	{
		Constant incomingVal = null;

		for (int i = 0, int e = pn.NumIncoming; i != e; i++)
		{
			if (pn.GetIncomingBlock(i) == bb)
				continue;

			let currentVal = pn.GetIncomingValue(i) as Constant;
			if (currentVal == null)
				return null;

			if (incomingVal != currentVal)
			{
				if (incomingVal != null)
					return null;
				incomingVal = currentVal;
			}
		}

		return incomingVal;
	}

	/// This builds up a Constant using the ConstantExpr interface.  That way, we
	/// will return Constants for objects which aren't represented by a
	/// SCEVConstant, because SCEVConstant is restricted to ConstantInt.
	/// Returns NULL if the SCEV isn't representable as a Constant.
	static Constant BuildConstantFromSCEV(SCEV v)
	{
		switch (v.mKind)
		{
		case .CouldNotCompute, .AddRec, .VScale:
			return null;
		case .Constant:
			return ((SCEVConstant)v).mValue;
		case .Unknown:
			return ((SCEVUnknown)v).mValue as Constant;
		case .PtrToInt:
			let p2I = (SCEVPtrToIntExpr)v;
			if (let castOp = BuildConstantFromSCEV(p2I.mOperands[0]))
				return ConstantExpr.PtrToInt(castOp, p2I.mType);

			return null;
		case .Truncate:
			let st = (SCEVTruncateExpr)v;
			if (let castOp = BuildConstantFromSCEV(st.mOperands[0]))
				return ConstantExpr.Trunc(castOp, st.mType);
			return null;
		case .Add:
			let sa = (SCEVAddExpr)v;
			Constant c = null;
			for (let op in sa.mOperands)
			{
				let opC = BuildConstantFromSCEV(op);
				if (opC == null)
					return null;
				if (c == null)
				{
					c = opC;
					continue;
				}
				if (opC.mType.IsPointer)
				{
					// The offsets have been converted to bytes.  We can add bytes using
					// an i8 GEP.
					c = ConstantExpr.GetElementPtr(c.Context.Int8Type, opC, c);
				}
				else
					c = ConstantExpr.Add(c, opC);
			}
			return c;
		case .Mul, .SignExtend, .ZeroExtend, .UDiv, .SMax, .UMax, .SMin, .UMin, .SequentialUMin:
			return null;
		default:
		}
		Runtime.FatalError("Unknown SCEV kind!");
	}

	/// Finds the minimum unsigned root of the following equation:
	///
	///     A * X = B (mod N)
	///
	/// where N = 2^BW and BW is the common bit width of A and B. The signedness of
	/// A and B isn't important.
	///
	/// If the equation does not have a solution, SCEVCouldNotCompute is returned.
	static SCEV SolveLinEquationWithOverflow(APInt a, SCEV b, List<SCEVPredicate> predicates, ScalarEvolution se, Loop l)
	{
		int bw = a.Width;

		// 1. D = gcd(A, N)
		//
		// The gcd of A and N may have only one prime factor: 2. The number of
		// trailing zeros in A is its multiplicity
		int mult2 = a.CountTrailingZeros();

		// D = 2^Mult2
		// 2. Check if B is divisible by D.
		//
		// B is divisible by D if and only if the multiplicity of prime factor 2 for B
		// is not less than multiplicity of this prime factor for D.
		int minTZ = se.GetMinTrailingZeros(b);
		// Try again with the terminator of the loop predecessor for context-specific
		// result, if MinTZ s too small.
		if (minTZ < mult2 && l.Predecessor != null)
			minTZ = se.GetMinTrailingZeros(b, l.Predecessor.Terminator);
		if (minTZ < mult2)
		{
			// Check if we can prove there's no remainder using URem.
			let uRem = se.GetURemExpr(b, se.GetConstant(APInt.OneBit(bw, mult2)));
			let zero = se.GetZero(b.mType);
			if (!se.IsKnownPredicate(.IEQ, uRem, zero))
			{
				// Try to add a predicate ensuring B is a multiple of 1 << Mult2.
				if (predicates == null)
					return se.CouldNotCompute;

				// Avoid adding a predicate that is known to be false.
				if (se.IsKnownPredicate(.INE, uRem, zero))
					return se.CouldNotCompute;
				predicates.Add(se.GetEqualPredicate(uRem, zero));
			}
		}

		// 3. Compute I: the multiplicative inverse of (A / D) in arithmetic
		// modulo (N / D).
		//
		// If D == 1, (N / D) == N == 2^BW, so we need one extra bit to represent
		// (N / D) in general. The inverse itself always fits into BW bits, though,
		// so we immediately truncate it.
		let ad = a.LShr(mult2).Trunc(bw - mult2);
		// AD = A / D
		let inst = ad.MultiplicativeInverse().ZExt(bw);

		// 4. Compute the minimum unsigned root of the equation:
		// I * (B / D) mod (N / D)
		// To simplify the computation, we factor out the divide by D:
		// (I * B mod N) / D
		let d = se.GetConstant(APInt.OneBit(bw, mult2));
		return se.GetUDivExactExpr(se.GetMulExpr(b, se.GetConstant(inst)), d);
	}

	/// For a given quadratic addrec, generate coefficients of the corresponding
	/// quadratic equation, multiplied by a common value to ensure that they are
	/// integers.
	/// The returned value is a tuple { A, B, C, M, BitWidth }, where
	/// Ax^2 + Bx + C is the quadratic function, M is the value that A, B and C
	/// were multiplied by, and BitWidth is the bit width of the original addrec
	/// coefficients.
	/// This function returns std::nullopt if the addrec coefficients are not
	/// compile- time constants.
	static (APInt a, APInt b, APInt c, APInt m, int bitWidth)? GetQuadraticEquation(SCEVAddRecExpr addRec)
	{
		let lc = addRec.mOperands[0] as SCEVConstant;
		let mc = addRec.mOperands[1] as SCEVConstant;
		let nc = addRec.mOperands[2] as SCEVConstant;

		// We currently can only solve this if the coefficients are constants.
		if (lc == null || mc == null || nc == null)
			return null;

		var l = lc.mValue.mValue;
		var m = mc.mValue.mValue;
		var n = nc.mValue.mValue;

		int bitWidth = lc.mValue.mValue.Width;
		int newWidth = bitWidth + 1;
		// The sign-extension (as opposed to a zero-extension) here matches the
		// extension used in SolveQuadraticEquationWrap (with the same motivation).
		n = n.SExt(newWidth);
		m = m.SExt(newWidth);
		l = l.SExt(newWidth);

		// The increments are M, M+N, M+2N, ..., so the accumulated values are
		//   L+M, (L+M)+(M+N), (L+M)+(M+N)+(M+2N), ..., that is,
		//   L+M, L+2M+N, L+3M+3N, ...
		// After n iterations the accumulated value Acc is L + nM + n(n-1)/2 N.
		//
		// The equation Acc = 0 is then
		//   L + nM + n(n-1)/2 N = 0,  or  2L + 2M n + n(n-1) N = 0.
		// In a quadratic form it becomes:
		//   N n^2 + (2M-N) n + 2L = 0.
		let two = APInt(newWidth, 2);
		return (n, two * m - n, two * l, two, bitWidth);
	}

	/// Helper function to compare optional APInts:
	/// (a) if X and Y both exist, return min(X, Y),
	/// (b) if neither X nor Y exist, return std::nullopt,
	/// (c) if exactly one of X and Y exists, return that value.
	static APInt? MinOptional(APInt? x, APInt? y)
	{
		if (x.HasValue && y.HasValue)
		{
			int w = Math.Max(x.Value.Width, y.Value.Width);
			let xw = x.Value.SExt(w);
			let yw = y.Value.SExt(w);
			return xw.SLt(yw) ? x.Value : y.Value;
		}
		if (!x.HasValue && !y.HasValue)
			return null;
		return x.HasValue ? x.Value : y.Value;
	}

	/// Helper function to truncate an optional APInt to a given BitWidth.
	/// When solving addrec-related equations, it is preferable to return a value
	/// that has the same bit width as the original addrec's coefficients. If the
	/// solution fits in the original bit width, truncate it (except for i1).
	/// Returning a value of a different bit width may inhibit some optimizations.
	///
	/// In general, a solution to a quadratic equation generated from an addrec
	/// may require BW+1 bits, where BW is the bit width of the addrec's
	/// coefficients. The reason is that the coefficients of the quadratic
	/// equation are BW+1 bits wide (to avoid truncation when converting from
	/// the addrec to the equation).
	static APInt? TruncIfPossible(APInt? x, int bitWidth)
	{
		if (!x.HasValue)
			return null;
		int w = x.Value.Width;
		if (bitWidth > 1 && bitWidth < w && x.Value.IsIntN(bitWidth))
			return x.Value.Trunc(bitWidth);
		return x;
	}

	/// Let c(n) be the value of the quadratic chrec {L,+,M,+,N} after n
	/// iterations. The values L, M, N are assumed to be signed, and they
	/// should all have the same bit widths.
	/// Find the least n >= 0 such that c(n) = 0 in the arithmetic modulo 2^BW,
	/// where BW is the bit width of the addrec's coefficients.
	/// If the calculated value is a BW-bit integer (for BW > 1), it will be
	/// returned as such, otherwise the bit width of the returned value may
	/// be greater than BW.
	///
	/// This function returns std::nullopt if
	/// (a) the addrec coefficients are not constant, or
	/// (b) SolveQuadraticEquationWrap was unable to find a solution. For cases
	///     like x^2 = 5, no integer solutions exist, in other cases an integer
	///     solution may exist, but SolveQuadraticEquationWrap may fail to find it.
	static APInt? SolveQuadraticAddRecExact(SCEVAddRecExpr addRec, ScalarEvolution se)
	{
		let t = GetQuadraticEquation(addRec);
		if (!t.HasValue)
			return null;

		let (a, b, c, ?, bitWidth) = t.Value;
		APInt? x = APInt.SolveQuadraticEquationWrap(a, b, c, bitWidth + 1);
		if (!x.HasValue)
			return null;

		let cx = ConstantInt.Get(se.Context, x.Value);
		let v = EvaluateConstantChrecAtConstant(addRec, cx, se);
		if (!v.mValue.IsZero)
			return null;

		return TruncIfPossible(x, bitWidth);
	}

	/// Let c(n) be the value of the quadratic chrec {0,+,M,+,N} after n
	/// iterations. The values M, N are assumed to be signed, and they
	/// should all have the same bit widths.
	/// Find the least n such that c(n) does not belong to the given range,
	/// while c(n-1) does.
	///
	/// This function returns std::nullopt if
	/// (a) the addrec coefficients are not constant, or
	/// (b) SolveQuadraticEquationWrap was unable to find a solution for the
	///     bounds of the range.
	public static APInt? SolveQuadraticAddRecRange(SCEVAddRecExpr addRec, ConstantRange range, ScalarEvolution se)
	{
		// This case is handled in getNumIterationsInRange. Here we can assume that
		// we start in the range.

		let t = GetQuadraticEquation(addRec);
		if (!t.HasValue)
			return null;
		let (a, b, ?, m, bitWidth) = t.Value;

		// Be careful about the return value: there can be two reasons for not
		// returning an actual number. First, if no solutions to the equations
		// were found, and second, if the solutions don't leave the given range.
		// The first case means that the actual solution is "unknown", the second
		// means that it's known, but not valid. If the solution is unknown, we
		// cannot make any conclusions.
		// Return a pair: the optional solution and a flag indicating if the
		// solution was found.
		(APInt?, bool) SolveForBoundary(APInt bound)
		{
			var bound;
			// Solve for signed overflow and unsigned overflow, pick the lower
			// solution.
			bound *= m;

			// The quadratic equation multiplier.
			APInt? so = null;
			if (bitWidth > 1)
				so = APInt.SolveQuadraticEquationWrap(a, b, -bound, bitWidth);
			APInt? uo = APInt.SolveQuadraticEquationWrap(a, b, -bound, bitWidth + 1);

			bool LeavesRange(APInt x)
			{
				let c0 = ConstantInt.Get(se.Context, x);
				let v0 = EvaluateConstantChrecAtConstant(addRec, c0, se);
				if (range.Contains(v0.mValue))
					return false;
				// X should be at least 1, so X-1 is non-negative.
				let c1 = ConstantInt.Get(se.Context, x - APInt(x.Width, 1));
				let v1 = EvaluateConstantChrecAtConstant(addRec, c1, se);
				if (range.Contains(v1.mValue))
					return true;
				return false;
			}

			// If SolveQuadraticEquationWrap returns std::nullopt, it means that there
			// can be a solution, but the function failed to find it. We cannot treat it
			// as "no solution".
			if (!so.HasValue || !uo.HasValue)
				return (null, false);

			// Check the smaller value first to see if it leaves the range.
			// At this point, both SO and UO must have values.
			APInt? min = MinOptional(so, uo);
			if (LeavesRange(min.Value))
				return (min, true);
			APInt? max = (min.Value == so.Value) ? uo : so;
			if (LeavesRange(max.Value))
				return (max, true);

			// Solutions were found, but were eliminated, hence the "true".
			return (null, true);
		}

		// Lower bound is inclusive, subtract 1 to represent the exiting value.
		let lower = range.Lower.SExt(a.Width) - APInt(range.Lower.SExt(a.Width).Width, 1);
		let upper = range.Upper.SExt(a.Width);
		let sl = SolveForBoundary(lower);
		let su = SolveForBoundary(upper);
		// If any of the solutions was unknown, no meaninigful conclusions can
		// be made.
		if (!sl.1 || !su.1)
			return null;

		// Claim: The correct solution is not some value between Min and Max.
		//
		// Justification: Assuming that Min and Max are different values, one of
		// them is when the first signed overflow happens, the other is when the
		// first unsigned overflow happens. Crossing the range boundary is only
		// possible via an overflow (treating 0 as a special case of it, modeling
		// an overflow as crossing k*2^W for some k).
		//
		// The interesting case here is when Min was eliminated as an invalid
		// solution, but Max was not. The argument is that if there was another
		// overflow between Min and Max, it would also have been eliminated if
		// it was considered.
		//
		// For a given boundary, it is possible to have two overflows of the same
		// type (signed/unsigned) without having the other type in between: this
		// can happen when the vertex of the parabola is between the iterations
		// corresponding to the overflows. This is only possible when the two
		// overflows cross k*2^W for the same k. In such case, if the second one
		// left the range (and was the first one to do so), the first overflow
		// would have to enter the range, which would mean that either we had left
		// the range before or that we started outside of it. Both of these cases
		// are contradictions.
		//
		// Claim: In the case where SolveForBoundary returns std::nullopt, the correct
		// solution is not some value between the Max for this boundary and the
		// Min of the other boundary.
		//
		// Justification: Assume that we had such Max_A and Min_B corresponding
		// to range boundaries A and B and such that Max_A < Min_B. If there was
		// a solution between Max_A and Min_B, it would have to be caused by an
		// overflow corresponding to either A or B. It cannot correspond to B,
		// since Min_B is the first occurrence of such an overflow. If it
		// corresponded to A, it would have to be either a signed or an unsigned
		// overflow that is larger than both eliminated overflows for A. But
		// between the eliminated overflows and this overflow, the values would
		// cover the entire value space, thus crossing the other boundary, which
		// is a contradiction.
		return TruncIfPossible(MinOptional(sl.0, su.0), bitWidth);
	}

	/// SCEV structural equivalence is usually sufficient for testing whether two
	/// expressions are equal, however for the purposes of looking for a condition
	/// guarding a loop, it can be useful to be a little more general, since a
	/// front-end may have replicated the controlling expression.
	static bool HasSameValue(SCEV a, SCEV b)
	{
		// Quick check to see if they are the same SCEV.
		if (a == b)
			return true;

		bool ComputesEqualValues(Instruction a, Instruction b)
		{
			// Not all instructions that are "identical" compute the same value.  For
			// instance, two distinct alloca instructions allocating the same type are
			// identical and do not read memory; but compute distinct values.
			return a.IsIdenticalTo(b) && (IsBinaryOperator(a) || (a is GetElementPtrInst));
		}

		// Otherwise, if they're both SCEVUnknown, it's possible that they hold
		// two different instructions with the same value. Check for this case.
		if (let au = a as SCEVUnknown)
		{
			if (let bu = b as SCEVUnknown)
			{
				if (let ai = au.mValue as Instruction)
				{
					if (let bi = bu.mValue as Instruction)
					{
						if (ComputesEqualValues(ai, bi))
							return true;
					}
				}
			}
		}

		// Otherwise assume they may have a different value.
		return false;
	}

	//
	public SCEV GetTripCountFromExitCount(SCEV exitCount)
	{
		if (exitCount is SCEVCouldNotCompute)
			return CouldNotCompute;

		let exitCountType = exitCount.mType;
		let evalTy = exitCountType.mContext.GetInt(1 + exitCountType.ScalarSizeInBits);
		return GetTripCountFromExitCount(exitCount, evalTy, null);
	}

	/// Convert from an "exit count" (i.e. "backedge taken count") to a "trip
	/// count".  A "trip count" is the number of times the header of the loop
	/// will execute if an exit is taken after the specified number of backedges
	/// have been taken.  (e.g. TripCount = ExitCount + 1).  Note that the
	/// expression can overflow if ExitCount = UINT_MAX.  If EvalTy is not wide
	/// enough to hold the result without overflow, result unsigned wraps with
	/// 2s-complement semantics.  ex: EC = 255 (i8), TC = 0 (i8)
	public SCEV GetTripCountFromExitCount(SCEV exitCount, IRType evalTy, Loop l)
	{
		if (exitCount is SCEVCouldNotCompute)
			return CouldNotCompute;

		int exitCountSize = (int)GetTypeSizeInBits(exitCount.mType);
		int evalSize = (int)((uint64)evalTy.PrimitiveSizeInBits);

		bool CanAddOneWithoutOverflow()
		{
			let exitCountRange = GetRangeRef(exitCount, .Unsigned);
			if (!exitCountRange.Contains(APInt.AllOnes(exitCountSize)))
				return true;

			return l != null && IsLoopEntryGuardedByCond(l, .INE, exitCount, GetMinusOne(exitCount.mType));
		}

		// If we need to zero extend the backedge count, check if we can add one to
		// it prior to zero extending without overflow. Provided this is safe, it
		// allows better simplification of the +1.
		if (evalSize > exitCountSize && CanAddOneWithoutOverflow())
			return GetZeroExtendExpr(GetAddExpr(exitCount, GetOne(exitCount.mType)), evalTy);

		// Get the total trip count from the count by adding 1.  This may wrap.
		return GetAddExpr(GetTruncateOrZeroExtend(exitCount, evalTy), GetOne(evalTy));
	}

	/// Returns the exact trip count of the loop if we can compute it, and
	/// the result is a small constant.  '0' is used to represent an unknown
	/// or non-constant trip count.  Note that a trip count is simply one more
	/// than the backedge taken count for the loop.
	public int GetSmallConstantTripCount(Loop l)
	{
		let exitCount = GetBackedgeTakenCount(l, .Exact) as SCEVConstant;
		return GetConstantTripCount(exitCount);
	}

	/// Return the exact trip count for this loop if we exit through ExitingBlock.
	/// '0' is used to represent an unknown or non-constant trip count.  Note
	/// that a trip count is simply one more than the backedge taken count for
	/// the same exit.
	/// This "trip count" assumes that control exits via ExitingBlock. More
	/// precisely, it is the number of times that control will reach ExitingBlock
	/// before taking the branch. For loops with multiple exits, it may not be
	/// the number times that the loop header executes if the loop exits
	/// prematurely via another branch.
	public int GetSmallConstantTripCount(Loop l, BasicBlock exitingBlock)
	{
		let exitCount = GetExitCount(l, exitingBlock) as SCEVConstant;
		return GetConstantTripCount(exitCount);
	}

	/// Returns the upper bound of the loop trip count as a normal unsigned
	/// value.
	/// Returns 0 if the trip count is unknown, not constant or requires
	/// SCEV predicates and \p Predicates is nullptr.
	public int GetSmallConstantMaxTripCount(Loop l, List<SCEVPredicate> predicates = null)
	{
		let maxExitCount = (predicates != null) ? GetPredicatedConstantMaxBackedgeTakenCount(l, predicates) : GetConstantMaxBackedgeTakenCount(l);
		return GetConstantTripCount(maxExitCount as SCEVConstant);
	}

	/// Returns the largest constant divisor of the trip count of the
	/// loop.  Will return 1 if no trip count could be computed, or if a
	/// divisor could not be found.
	public int GetSmallConstantTripMultiple(Loop l)
	{
		let exitingBlocks = scope List<BasicBlock>();
		l.GetExitingBlocks(exitingBlocks);

		int res = 0;
		for (let exitingBB in exitingBlocks)
		{
			int multiple = GetSmallConstantTripMultiple(l, exitingBB);
			res = (res == 0) ? multiple : (int)APInt(64, (uint64)res).GreatestCommonDivisor(APInt(64, (uint64)multiple)).ZExtValue;
		}
		return Math.Max(res, 1);
	}

	/// Returns the largest constant divisor of the trip count as a normal
	/// unsigned value, if possible. This means that the actual trip count is
	/// always a multiple of the returned value. Returns 1 if the trip count is
	/// unknown or not guaranteed to be the multiple of a constant., Will also
	/// return 1 if the trip count is very large (>= 2^32).
	/// Note that the argument is an exit count for loop L, NOT a trip count.
	public int GetSmallConstantTripMultiple(Loop l, SCEV exitCount)
	{
		if (exitCount is SCEVCouldNotCompute)
			return 1;

		// Get the trip count
		let tcExpr = GetTripCountFromExitCount(ApplyLoopGuards(exitCount, l));

		let multiple = GetNonZeroConstantMultiple(tcExpr);
		// If a trip multiple is huge (>=2^32), the trip count is still divisible by
		// the greatest power of 2 divisor less than 2^32.
		return (multiple.ActiveBits > 32) ? 1 << Math.Min(31, multiple.CountTrailingZeros()) : (int)multiple.ZExtValue;
	}

	/// Returns the largest constant divisor of the trip count of this loop as a
	/// normal unsigned value, if possible. This means that the actual trip count is
	/// always a multiple of the returned value (don't forget the trip count could
	/// very well be zero as well!).
	///
	/// Returns 1 if the trip count is unknown or not guaranteed to be the
	/// multiple of a constant (which is also the case if the trip count is simply
	/// constant, use getSmallConstantTripCount for that case), Will also return 1
	/// if the trip count is very large (>= 2^32).
	///
	/// As explained in the comments for getSmallConstantTripCount, this assumes
	/// that control exits the loop via ExitingBlock.
	public int GetSmallConstantTripMultiple(Loop l, BasicBlock exitingBlock)
	{
		let exitCount = GetExitCount(l, exitingBlock);
		return GetSmallConstantTripMultiple(l, exitCount);
	}

	/// Return the number of times the backedge executes before the given exit
	/// would be taken; if not exactly computable, return SCEVCouldNotCompute.
	/// For a single exit loop, this value is equivelent to the result of
	/// getBackedgeTakenCount.  The loop is guaranteed to exit (via *some* exit)
	/// before the backedge is executed (ExitCount + 1) times.  Note that there
	/// is no guarantee about *which* exit is taken on the exiting iteration.
	public SCEV GetExitCount(Loop l, BasicBlock exitingBlock, ExitCountKind kind = .Exact)
	{
		switch (kind)
		{
		case .Exact:
			return GetBackedgeTakenInfo(l).GetExact(exitingBlock, this);
		case .SymbolicMaximum:
			return GetBackedgeTakenInfo(l).GetSymbolicMax(exitingBlock, this);
		case .ConstantMaximum:
			return GetBackedgeTakenInfo(l).GetConstantMax(exitingBlock, this);
		default:
		}
		Runtime.FatalError("Invalid ExitCountKind!");
	}

	/// Same as above except this uses the predicated backedge taken info and
	/// may require predicates.
	public SCEV GetPredicatedExitCount(Loop l, BasicBlock exitingBlock, List<SCEVPredicate> predicates, ExitCountKind kind = .Exact)
	{
		switch (kind)
		{
		case .Exact:
			return GetPredicatedBackedgeTakenInfo(l).GetExact(exitingBlock, this, predicates);
		case .SymbolicMaximum:
			return GetPredicatedBackedgeTakenInfo(l).GetSymbolicMax(exitingBlock, this, predicates);
		case .ConstantMaximum:
			return GetPredicatedBackedgeTakenInfo(l).GetConstantMax(exitingBlock, this, predicates);
		default:
		}
		Runtime.FatalError("Invalid ExitCountKind!");
	}

	/// Similar to getBackedgeTakenCount, except it will add a set of
	/// SCEV predicates to Predicates that are required to be true in order for
	/// the answer to be correct. Predicates can be checked with run-time
	/// checks and can be used to perform loop versioning.
	public SCEV GetPredicatedBackedgeTakenCount(Loop l, List<SCEVPredicate> preds)
	{
		return GetPredicatedBackedgeTakenInfo(l).GetExact(l, this, preds);
	}

	/// If the specified loop has a predictable backedge-taken count, return it,
	/// otherwise return a SCEVCouldNotCompute object. The backedge-taken count is
	/// the number of times the loop header will be branched to from within the
	/// loop, assuming there are no abnormal exists like exception throws. This is
	/// one less than the trip count of the loop, since it doesn't count the first
	/// iteration, when the header is branched to from outside the loop.
	///
	/// Note that it is not valid to call this method on a loop without a
	/// loop-invariant backedge-taken count (see
	/// hasLoopInvariantBackedgeTakenCount).
	public SCEV GetBackedgeTakenCount(Loop l, ExitCountKind kind = .Exact)
	{
		switch (kind)
		{
		case .Exact:
			return GetBackedgeTakenInfo(l).GetExact(l, this);
		case .ConstantMaximum:
			return GetBackedgeTakenInfo(l).GetConstantMax(this);
		case .SymbolicMaximum:
			return GetBackedgeTakenInfo(l).GetSymbolicMax(l, this);
		default:
		}
		Runtime.FatalError("Invalid ExitCountKind!");
	}

	/// Similar to getSymbolicMaxBackedgeTakenCount, except it will add a set of
	/// SCEV predicates to Predicates that are required to be true in order for
	/// the answer to be correct. Predicates can be checked with run-time
	/// checks and can be used to perform loop versioning.
	public SCEV GetPredicatedSymbolicMaxBackedgeTakenCount(Loop l, List<SCEVPredicate> preds)
	{
		return GetPredicatedBackedgeTakenInfo(l).GetSymbolicMax(l, this, preds);
	}

	/// Similar to getConstantMaxBackedgeTakenCount, except it will add a set of
	/// SCEV predicates to Predicates that are required to be true in order for
	/// the answer to be correct. Predicates can be checked with run-time
	/// checks and can be used to perform loop versioning.
	public SCEV GetPredicatedConstantMaxBackedgeTakenCount(Loop l, List<SCEVPredicate> preds)
	{
		return GetPredicatedBackedgeTakenInfo(l).GetConstantMax(this, preds);
	}

	/// Return true if the backedge taken count is either the value returned by
	/// getConstantMaxBackedgeTakenCount or zero.
	public bool IsBackedgeTakenCountMaxOrZero(Loop l)
	{
		return GetBackedgeTakenInfo(l).IsConstantMaxOrZero;
	}

	/// Similar to getBackedgeTakenInfo, but will add predicates as required
	/// with the purpose of returning complete information.
	public BackedgeTakenInfo GetPredicatedBackedgeTakenInfo(Loop l)
	{
		let bti = GetBackedgeTakenInfo(l);
		if (bti.HasFullInfo)
			return bti;

		if (!mPredicatedBackedgeTakenCounts.TryAdd(l, ?, let entry))
			return *entry;
		*entry = new:mAlloc BackedgeTakenInfo();

		let result = ComputeBackedgeTakenCount(l, true);

		mPredicatedBackedgeTakenCounts[l] = result;
		return result;
	}

	/// Return the BackedgeTakenInfo for the given loop, lazily computing new
	/// values if the loop hasn't been analyzed yet. The returned result is
	/// guaranteed not to be predicated.
	public BackedgeTakenInfo GetBackedgeTakenInfo(Loop l)
	{
		// Initially insert an invalid entry for this loop. If the insertion
		// succeeds, proceed to actually compute a backedge-taken count and
		// update the value. The temporary CouldNotCompute value tells SCEV
		// code elsewhere that it shouldn't attempt to request a new
		// backedge-taken count, which could result in infinite recursion.
		if (!mBackedgeTakenCounts.TryAdd(l, ?, let entry))
			return *entry;
		*entry = new:mAlloc BackedgeTakenInfo();

		// computeBackedgeTakenCount may allocate memory for its result. Inserting it
		// into the BackedgeTakenCounts map transfers ownership. Otherwise, the result
		// must be cleared in this scope.
		let result = ComputeBackedgeTakenCount(l);

		// Now that we know more about the trip count for this loop, forget any
		// existing SCEV values for PHI nodes in this loop since they are only
		// conservative estimates made without the benefit of trip count
		// information. This invalidation is not necessary for correctness, and is
		// only done to produce more precise results.
		if (result.HasAnyInfo)
		{
			// Invalidate any expression using an addrec in this loop.
			let toForget = scope List<SCEV>();
			if (mLoopUsers.TryGetValue(l, let users))
			{
				for (let user in users)
					toForget.Add(user);
			}
			ForgetMemoizedResults(toForget);

			// Invalidate constant-evolved loop header phis.
			for (var pn in l.Header.Phis)
				mConstantEvolutionLoopExitValue.Remove(pn);
		}

		// Re-lookup the insert position, since the call to
		// computeBackedgeTakenCount above could result in a
		// recusive call to getBackedgeTakenInfo (on a different
		// loop), which would invalidate the iterator computed
		// earlier.
		mBackedgeTakenCounts[l] = result;
		return result;
	}

	/// Compute the number of times the backedge of the specified loop will execute.
	public BackedgeTakenInfo ComputeBackedgeTakenCount(Loop l, bool allowPredicates = false)
	{
		let exitingBlocks = scope List<BasicBlock>();
		l.GetExitingBlocks(exitingBlocks);

		let exitCounts = scope List<ExitNotTakenInfo>();
		bool couldComputeBECount = true;
		let latch = l.Latch;
		// may be NULL.
		SCEV mustExitMaxBECount = null;
		SCEV mayExitMaxBECount = null;
		bool mustExitMaxOrZero = false;
		bool isOnlyExit = exitingBlocks.Count == 1;

		// Compute the ExitLimit for each loop exit. Use this to populate ExitCounts
		// and compute maxBECount.
		// Do a union of all the predicates here.
		for (var exitBB in exitingBlocks)
		{
			// We canonicalize untaken exits to br (constant), ignore them so that
			// proving an exit untaken doesn't negatively impact our ability to reason
			// about the loop as whole.
			if (let bi = AsBranchInst(exitBB.Terminator))
			{
				if (let ci = bi.GetOperand(0) as ConstantInt)
				{
					bool exitIfTrue = !l.Contains(bi.GetSuccessor(0));
					if (exitIfTrue == ci.mValue.IsZero)
						continue;
				}
			}

			var el = ComputeExitLimit(l, exitBB, isOnlyExit, allowPredicates);

			// 1. For each exit that can be computed, add an entry to ExitCounts.
			// CouldComputeBECount is true only if all exits can be computed.
			if (el.mExactNotTaken == CouldNotCompute)
				couldComputeBECount = false;
			// Remember exit count if either exact or symbolic is known. Because
			// Exact always implies symbolic, only check symbolic.
			if (el.mSymbolicMaxNotTaken != CouldNotCompute)
				{
				ExitNotTakenInfo info;
				info.mExitingBlock = exitBB;
				info.mLimit = el;
				exitCounts.Add(info);
			}

			// 2. Derive the loop's MaxBECount from each exit's max number of
			// non-exiting iterations. Partition the loop exits into two kinds:
			// LoopMustExits and LoopMayExits.
			//
			// If the exit dominates the loop latch, it is a LoopMustExit otherwise it
			// is a LoopMayExit.  If any computable LoopMustExit is found, then
			// MaxBECount is the minimum EL.ConstantMaxNotTaken of computable
			// LoopMustExits. Otherwise, MaxBECount is conservatively the maximum
			// EL.ConstantMaxNotTaken, where CouldNotCompute is considered greater than
			// any
			// computable EL.ConstantMaxNotTaken.
			if (el.mConstantMaxNotTaken != CouldNotCompute && latch != null && mTree.Dominates(exitBB, latch))
			{
				if (mustExitMaxBECount == null)
				{
					mustExitMaxBECount = el.mConstantMaxNotTaken;
					mustExitMaxOrZero = el.mMaxOrZero;
				}
				else
					mustExitMaxBECount = GetUMinFromMismatchedTypes(mustExitMaxBECount, el.mConstantMaxNotTaken);
			}
			else if (mayExitMaxBECount != CouldNotCompute)
			{
				if (mayExitMaxBECount == null || el.mConstantMaxNotTaken == CouldNotCompute)
					mayExitMaxBECount = el.mConstantMaxNotTaken;
				else
					mayExitMaxBECount = GetUMaxFromMismatchedTypes(mayExitMaxBECount, el.mConstantMaxNotTaken);
			}
		}
		let maxBECount = (mustExitMaxBECount != null) ? mustExitMaxBECount : (mayExitMaxBECount != null) ? mayExitMaxBECount : CouldNotCompute;
		// The loop backedge will be taken the maximum or zero times if there's
		// a single exit that must be taken the maximum or zero times.
		bool maxOrZero = mustExitMaxOrZero && exitingBlocks.Count == 1;

		// Remember which SCEVs are used in exit limits for invalidation purposes.
		// We only care about non-constant SCEVs here, so we can ignore
		// EL.ConstantMaxNotTaken
		// and MaxBECount, which must be SCEVConstant.
		void AddUser(SCEV count)
		{
			if (count is SCEVConstant)
				return;
			let users = GetList(mBECountUsers, count);
			if (!users.Contains((l, allowPredicates)))
				users.Add((l, allowPredicates));
		}
		for (let pair in exitCounts)
		{
			AddUser(pair.mLimit.mExactNotTaken);
			AddUser(pair.mLimit.mSymbolicMaxNotTaken);
		}
		return MakeBackedgeTakenInfo(exitCounts, couldComputeBECount, maxBECount, maxOrZero);
	}

	/// Compute the number of times the backedge of the specified loop will
	/// execute if it exits via the specified block. If AllowPredicates is set,
	/// this call will try to use a minimal set of SCEV predicates in order to
	/// return an exact answer.
	public ExitLimit ComputeExitLimit(Loop l, BasicBlock exitingBlock, bool isOnlyExit, bool allowPredicates = false)
	{
		// If our exiting block does not dominate the latch, then its connection with
		// loop's exit limit may be far from trivial.
		let latch = l.Latch;
		if (latch == null || !mTree.Dominates(exitingBlock, latch))
			return CouldNotCompute;

		let term = exitingBlock.Terminator;
		if (let bi = AsBranchInst(term))
		{
			bool exitIfTrue = !l.Contains(bi.GetSuccessor(0));
			// Proceed to the next level to examine the exit condition expression.
			return ComputeExitLimitFromCond(l, bi.GetOperand(0), exitIfTrue, isOnlyExit, allowPredicates);
		}

		if (let si = AsSwitchInst(term))
		{
			// For switch, make sure that there is a single exit from the loop.
			BasicBlock exit = null;
			for (let sbb in exitingBlock.GetSuccessors(.. scope .()))
			{
				if (!l.Contains(sbb))
				{
					if (exit != null)
					{
						// Multiple exit successors.
						return CouldNotCompute;
					}
					exit = sbb;
				}
			}
			return ComputeExitLimitFromSingleExitSwitch(l, si, exit, isOnlyExit);
		}

		return CouldNotCompute;
	}

	/// Compute the number of times the backedge of the specified loop will
	/// execute if its exit condition were a conditional branch of ExitCond.
	///
	/// \p ControlsOnlyExit is true if ExitCond directly controls the only exit
	/// branch. In this case, we can assume that the loop exits only if the
	/// condition is true and can infer that failing to meet the condition prior
	/// to integer wraparound results in undefined behavior.
	///
	/// If \p AllowPredicates is set, this call will try to use a minimal set of
	/// SCEV predicates in order to return an exact answer.
	public ExitLimit ComputeExitLimitFromCond(Loop l, Value exitCond, bool exitIfTrue, bool controlsOnlyExit, bool allowPredicates = false)
	{
		let cache = scope ExitLimitCache();
		return ComputeExitLimitFromCondCached(cache, l, exitCond, exitIfTrue, controlsOnlyExit, allowPredicates);
	}

	public ExitLimit ComputeExitLimitFromCondCached(ExitLimitCache cache, Loop l, Value exitCond, bool exitIfTrue, bool controlsOnlyExit,
		bool allowPredicates)
	{
		if (cache.TryGetValue(.(exitCond, controlsOnlyExit), let known))
			return known;

		let el = ComputeExitLimitFromCondImpl(cache, l, exitCond, exitIfTrue, controlsOnlyExit, allowPredicates);
		cache[.(exitCond, controlsOnlyExit)] = el;
		return el;
	}

	public ExitLimit ComputeExitLimitFromCondImpl(ExitLimitCache cache, Loop l, Value exitCond, bool exitIfTrue, bool controlsOnlyExit,
		bool allowPredicates)
	{
		// Handle BinOp conditions (And, Or).
		if (let limitFromBinOp = ComputeExitLimitFromCondFromBinOp(cache, l, exitCond, exitIfTrue, controlsOnlyExit, allowPredicates))
			return limitFromBinOp;

		// With an icmp, it may be feasible to compute an exact backedge-taken count.
		// Proceed to the next level to examine the icmp.
		if (let exitCondICmp = AsICmpInst(exitCond))
		{
			let el = ComputeExitLimitFromICmp(l, exitCondICmp, exitIfTrue, controlsOnlyExit);
			if (el.HasFullInfo || !allowPredicates)
				return el;

			// Try again, but use SCEV predicates this time.
			return ComputeExitLimitFromICmp(l, exitCondICmp, exitIfTrue, controlsOnlyExit, true);
		}

		// Check for a constant condition. These are normally stripped out by
		// SimplifyCFG, but ScalarEvolution may be used by a pass which wishes to
		// preserve the CFG and is temporarily leaving constant conditions
		// in place.
		if (let ci = exitCond as ConstantInt)
		{
			if (exitIfTrue == ci.mValue.IsZero)
			{
				// The backedge is always taken.
				return CouldNotCompute;
			}
			// The backedge is never taken.
			return GetZero(ci.mType);
		}

		// If we're exiting based on the overflow flag of an x.with.overflow intrinsic
		// with a constant step, we can form an equivalent icmp predicate and figure
		// out how many iterations will be taken before we exit.
		CallBase wo = null;
		APInt c = default;
		if (Match(exitCond, m_ExtractValue(m_WithOverflowInst(ref wo))) && Match(wo.GetOperand(1), m_APInt(ref c)))
		{
			let nwr = ConstantRange.MakeExactNoWrapRegion(wo.IntrinsicBinaryOp, c, wo.IntrinsicNoWrapKind);
			CmpPredicate pred = default;
			APInt newRHSC = default;
			APInt offset = default;
			nwr.GetEquivalentICmp(ref pred, ref newRHSC, ref offset);
			if (!exitIfTrue)
				pred = pred.Inverse;
			var lhs = GetSCEV(wo.GetOperand(0));
			if (!offset.IsValue(0))
				lhs = GetAddExpr(lhs, GetConstant(offset));
			let el = ComputeExitLimitFromICmp(l, SameSignPredicate(pred), lhs, GetConstant(newRHSC), controlsOnlyExit, allowPredicates);
			if (el.HasAnyInfo)
				return el;
		}

		// If it's not an integer or pointer comparison then compute it the hard way.
		return ComputeExitCountExhaustively(l, exitCond, exitIfTrue);
	}

	public ExitLimit? ComputeExitLimitFromCondFromBinOp(ExitLimitCache cache, Loop l, Value exitCond, bool exitIfTrue, bool controlsOnlyExit,
		bool allowPredicates)
	{
		// Check if the controlling expression for this loop is an And or Or.
		Value op0 = null;
		Value op1 = null;
		bool isAnd = false;
		if (Match(exitCond, m_LogicalAnd(m_Value(ref op0), m_Value(ref op1))))
			isAnd = true;
		else if (Match(exitCond, m_LogicalOr(m_Value(ref op0), m_Value(ref op1))))
			isAnd = false;
		else
			return null;

		// EitherMayExit is true in these two cases:
		//   br (and Op0 Op1), loop, exit
		//   br (or  Op0 Op1), exit, loop
		bool eitherMayExit = isAnd != exitIfTrue;
		let el0 = ComputeExitLimitFromCondCached(cache, l, op0, exitIfTrue, controlsOnlyExit && !eitherMayExit, allowPredicates);
		let el1 = ComputeExitLimitFromCondCached(cache, l, op1, exitIfTrue, controlsOnlyExit && !eitherMayExit, allowPredicates);

		// Be robust against unsimplified IR for the form "op i1 X, NeutralElement"
		let neutralElement = ConstantInt.Get(exitCond.mType, isAnd ? 1 : 0);
		if (op1 is ConstantInt)
			return (op1 == neutralElement) ? el0 : el1;
		if (op0 is ConstantInt)
			return (op0 == neutralElement) ? el1 : el0;

		var beCount = CouldNotCompute;
		var constantMaxBECount = CouldNotCompute;
		var symbolicMaxBECount = CouldNotCompute;
		if (eitherMayExit)
		{
			bool useSequentialUMin = !IsBinaryOperator(exitCond);
			// Both conditions must be same for the loop to continue executing.
			// Choose the less conservative count.
			if (el0.mExactNotTaken != CouldNotCompute && el1.mExactNotTaken != CouldNotCompute)
				beCount = GetUMinFromMismatchedTypes(el0.mExactNotTaken, el1.mExactNotTaken, useSequentialUMin);
			if (el0.mConstantMaxNotTaken == CouldNotCompute)
				constantMaxBECount = el1.mConstantMaxNotTaken;
			else if (el1.mConstantMaxNotTaken == CouldNotCompute)
				constantMaxBECount = el0.mConstantMaxNotTaken;
			else
				constantMaxBECount = GetUMinFromMismatchedTypes(el0.mConstantMaxNotTaken, el1.mConstantMaxNotTaken);
			if (el0.mSymbolicMaxNotTaken == CouldNotCompute)
				symbolicMaxBECount = el1.mSymbolicMaxNotTaken;
			else if (el1.mSymbolicMaxNotTaken == CouldNotCompute)
				symbolicMaxBECount = el0.mSymbolicMaxNotTaken;
			else
				symbolicMaxBECount = GetUMinFromMismatchedTypes(el0.mSymbolicMaxNotTaken, el1.mSymbolicMaxNotTaken, useSequentialUMin);
		}
		else
		{
			// Both conditions must be same at the same time for the loop to exit.
			// For now, be conservative.
			if (el0.mExactNotTaken == el1.mExactNotTaken)
				beCount = el0.mExactNotTaken;
		}

		// There are cases (e.g. PR26207) where computeExitLimitFromCond is able
		// to be more aggressive when computing BECount than when computing
		// ConstantMaxBECount.  In these cases it is possible for EL0.ExactNotTaken
		// and
		// EL1.ExactNotTaken to match, but for EL0.ConstantMaxNotTaken and
		// EL1.ConstantMaxNotTaken to not.
		if ((constantMaxBECount is SCEVCouldNotCompute) && !(beCount is SCEVCouldNotCompute))
			constantMaxBECount = GetConstant(GetUnsignedRangeMax(beCount));
		if (symbolicMaxBECount is SCEVCouldNotCompute)
			symbolicMaxBECount = (beCount is SCEVCouldNotCompute) ? constantMaxBECount : beCount;
		return MakeExitLimit(beCount, constantMaxBECount, symbolicMaxBECount, false, el0.mPredicates, el1.mPredicates);
	}

	/// Compute the number of times the backedge of the specified loop will
	/// execute if its exit condition were a conditional branch of the ICmpInst
	/// ExitCond and ExitIfTrue. If AllowPredicates is set, this call will try
	/// to use a minimal set of SCEV predicates in order to return an exact
	/// answer.
	public ExitLimit ComputeExitLimitFromICmp(Loop l, CmpInst exitCond, bool exitIfTrue, bool controlsOnlyExit, bool allowPredicates = false)
	{
		// If the condition was exit on true, convert the condition to exit on false
		SameSignPredicate pred = .();
		if (!exitIfTrue)
			pred = exitCond.CmpPredicate;
		else
			pred = exitCond.CmpPredicate.Inverse;
		CmpPredicate originalPred = pred;

		let lhs = GetSCEV(exitCond.GetOperand(0));
		let rhs = GetSCEV(exitCond.GetOperand(1));

		let el = ComputeExitLimitFromICmp(l, pred, lhs, rhs, controlsOnlyExit, allowPredicates);
		if (el.HasAnyInfo)
			return el;

		let exhaustiveCount = ComputeExitCountExhaustively(l, exitCond, exitIfTrue);

		if (!(exhaustiveCount is SCEVCouldNotCompute))
			return (ExitLimit)exhaustiveCount;

		return ComputeShiftCompareExitLimit(exitCond.GetOperand(0), exitCond.GetOperand(1), l, originalPred);
	}

	/// Variant of previous which takes the components representing an ICmp
	/// as opposed to the ICmpInst itself.  Note that the prior version can
	/// return more precise results in some cases and is preferred when caller
	/// has a materialized ICmp.
	public ExitLimit ComputeExitLimitFromICmp(Loop l, SameSignPredicate pred, SCEV lhs, SCEV rhs, bool controlsOnlyExit, bool allowPredicates = false)
	{
		var pred;
		var lhs;
		var rhs;

		// Try to evaluate any dependencies out of the loop.
		lhs = GetSCEVAtScope(lhs, l);
		rhs = GetSCEVAtScope(rhs, l);

		// At this point, we would like to compute how many iterations of the
		// loop the predicate will return true for these inputs.
		if (IsLoopInvariant(lhs, l) && !IsLoopInvariant(rhs, l))
		{
			// If there is a loop-invariant, force it into the RHS.
			Swap!(lhs, rhs);
			pred = pred.Swapped;
		}

		bool controllingFiniteLoop = controlsOnlyExit && LoopHasNoAbnormalExits(l) && LoopIsFiniteByAssumption(l);
		// Simplify the operands before analyzing them.
		SimplifyICmpOperands(ref pred, ref lhs, ref rhs, 0);

		// If we have a comparison of a chrec against a constant, try to use value
		// ranges to answer this query.
		if (let rhsc = rhs as SCEVConstant)
		{
			if (let addRec = lhs as SCEVAddRecExpr)
			{
				if (addRec.mLoop == l)
				{
					// Form the constant range.
					let compRange = ConstantRange.MakeExactICmpRegion(pred, rhsc.mValue.mValue);

					let ret = addRec.GetNumIterationsInRange(compRange, this);
					if (!(ret is SCEVCouldNotCompute))
						return (ExitLimit)ret;
				}
			}
		}

		// If this loop must exit based on this condition (or execute undefined
		// behaviour), see if we can improve wrap flags.  This is essentially
		// a must execute style proof.
		if (controllingFiniteLoop && IsLoopInvariant(rhs, l))
		{
			// If we can prove the test sequence produced must repeat the same values
			// on self-wrap of the IV, then we can infer that IV doesn't self wrap
			// because if it did, we'd have an infinite (undefined) loop.
			// TODO: We can peel off any functions which are invertible *in L*.  Loop
			// invariant terms are effectively constants for our purposes here.
			var innerLHS = lhs;
			if (let zExt = lhs as SCEVZeroExtendExpr)
				innerLHS = zExt.mOperands[0];
			{
				let ar = innerLHS as SCEVAddRecExpr;
				if (ar != null && !ar.HasFlag(.NW) && ar.mLoop == l && ar.IsAffine &&
					IsKnownToBeAPowerOfTwo(ar.GetStepRecurrence(this), true, true))
				{
					SCEVFlags flags = ar.mFlags;
					flags = ScalarEvolution.SetFlags(flags, .NW);
					let operands = scope List<SCEV>()..AddRange(ar.mOperands);
					flags = StrengthenNoWrapFlags(this, .AddRec, operands, flags);
					SetNoWrapFlags((SCEVAddRecExpr)ar, flags);
				}
			}

			// For a slt/ult condition with a positive step, can we prove nsw/nuw?
			// From no-self-wrap, this follows trivially from the fact that every
			// (un)signed-wrapped, but not self-wrapped value must be LT than the
			// last value before (un)signed wrap.  Since we know that last value
			// didn't exit, nor will any smaller one.
			if (pred == CmpPredicate.ISLT || pred == CmpPredicate.IULT)
			{
				SCEVFlags wrapType = (pred == CmpPredicate.ISLT) ? SCEVFlags.NSW : SCEVFlags.NUW;
				{
					let ar = lhs as SCEVAddRecExpr;
					if (ar != null && ar.mLoop == l && ar.IsAffine && (ar.GetFlags(wrapType) == .AnyWrap) && ar.HasFlag(.NW) &&
						IsKnownPositive(ar.GetStepRecurrence(this)))
					{
						SCEVFlags flags = ar.mFlags;
						flags = ScalarEvolution.SetFlags(flags, wrapType);
						let operands = scope List<SCEV>()..AddRange(ar.mOperands);
						flags = StrengthenNoWrapFlags(this, .AddRec, operands, flags);
						SetNoWrapFlags((SCEVAddRecExpr)ar, flags);
					}
				}
			}
		}

		switch (pred.mPredicate)
		{
		case .INE:
			// while (X != Y)
			// Convert to: while (X-Y != 0)
			if (lhs.mType.IsPointer)
			{
				lhs = GetLosslessPtrToIntExpr(lhs);
				if (lhs is SCEVCouldNotCompute)
					return (ExitLimit)lhs;
			}
			if (rhs.mType.IsPointer)
			{
				rhs = GetLosslessPtrToIntExpr(rhs);
				if (rhs is SCEVCouldNotCompute)
					return (ExitLimit)rhs;
			}
			let el = HowFarToZero(GetMinusSCEV(lhs, rhs), l, controlsOnlyExit, allowPredicates);
			if (el.HasAnyInfo)
				return el;
		case .IEQ:
			// while (X == Y)
			// Convert to: while (X-Y == 0)
			if (lhs.mType.IsPointer)
			{
				lhs = GetLosslessPtrToIntExpr(lhs);
				if (lhs is SCEVCouldNotCompute)
					return (ExitLimit)lhs;
			}
			if (rhs.mType.IsPointer)
			{
				rhs = GetLosslessPtrToIntExpr(rhs);
				if (rhs is SCEVCouldNotCompute)
					return (ExitLimit)rhs;
			}
			let el = HowFarToNonZero(GetMinusSCEV(lhs, rhs), l);
			if (el.HasAnyInfo)
				return el;
		case .ISLE, .IULE:
			// Since the loop is finite, an invariant RHS cannot include the boundary
			// value, otherwise it would loop forever.
			if (!controllingFiniteLoop || !IsLoopInvariant(rhs, l))
			{
				// Otherwise, perform the addition in a wider type, to avoid overflow.
				// If the LHS is an addrec with the appropriate nowrap flag, the
				// extension will be sunk into it and the exit count can be analyzed.
				let oldType = lhs.mType.AsInteger;
				if (oldType == null)
					break;
				// Prefer doubling the bitwidth over adding a single bit to make it more
				// likely that we use a legal type.
				let newType = oldType.mContext.GetInt(oldType.BitWidth * 2);
				if (pred.IsSigned)
				{
					lhs = GetSignExtendExpr(lhs, newType);
					rhs = GetSignExtendExpr(rhs, newType);
				}
				else
				{
					lhs = GetZeroExtendExpr(lhs, newType);
					rhs = GetZeroExtendExpr(rhs, newType);
				}
			}
			rhs = GetAddExpr(GetOne(rhs.mType), rhs);
			fallthrough;
		case .ISLT, .IULT:
			// while (X < Y)
			bool isSigned = pred.IsSigned;
			let el = HowManyLessThans(lhs, rhs, l, isSigned, controlsOnlyExit, allowPredicates);
			if (el.HasAnyInfo)
				return el;
		case .ISGE, .IUGE:
			// Since the loop is finite, an invariant RHS cannot include the boundary
			// value, otherwise it would loop forever.
			if (!controllingFiniteLoop || !IsLoopInvariant(rhs, l))
				break;
			rhs = GetAddExpr(GetMinusOne(rhs.mType), rhs);
			fallthrough;
		case .ISGT, .IUGT:
			// while (X > Y)
			bool isSigned = pred.IsSigned;
			let el = HowManyGreaterThans(lhs, rhs, l, isSigned, controlsOnlyExit, allowPredicates);
			if (el.HasAnyInfo)
				return el;
		default:
			break;
		}

		return CouldNotCompute;
	}

	/// Compute the number of times the backedge of the specified loop will
	/// execute if its exit condition were a switch with a single exiting case
	/// to ExitingBB.
	public ExitLimit ComputeExitLimitFromSingleExitSwitch(Loop l, Instruction switch_, BasicBlock exitingBlock, bool controlsOnlyExit)
	{
		// Give up if the exit is the default dest of a switch.
		if (switch_.SwitchDefault == exitingBlock)
			return CouldNotCompute;

		let lhs = GetSCEVAtScope(switch_.GetOperand(0), l);
		let rhs = GetConstant(switch_.FindCaseDest(exitingBlock));

		// while (X != Y) --> while (X-Y != 0)
		let el = HowFarToZero(GetMinusSCEV(lhs, rhs), l, controlsOnlyExit);
		if (el.HasAnyInfo)
			return el;

		return CouldNotCompute;
	}

	/// Compute the exit limit of a loop that is controlled by a
	/// "(IV >> 1) != 0" type comparison.  We cannot compute the exact trip
	/// count in these cases (since SCEV has no way of expressing them), but we
	/// can still sometimes compute an upper bound.
	///
	/// Return an ExitLimit for a loop whose backedge is guarded by `LHS Pred
	/// RHS`.
	public ExitLimit ComputeShiftCompareExitLimit(Value lhs, Value rhsv, Loop l, CmpPredicate pred)
	{
		var lhs;
		let rhs = rhsv as ConstantInt;
		if (rhs == null)
			return CouldNotCompute;

		let latch = l.Latch;
		if (latch == null)
			return CouldNotCompute;

		let predecessor = l.Predecessor;
		if (predecessor == null)
			return CouldNotCompute;

		// Return true if V is of the form "LHS `shift_op` <positive constant>".
		// Return LHS in OutLHS and shift_opt in OutOpCode.
		bool MatchPositiveShift(Value v, ref Value outLHS, ref Opcode outOpCode)
		{
			ConstantInt shiftAmt = null;
			if (Match(v, m_LShr(m_Value(ref outLHS), m_ConstantInt(ref shiftAmt))))
				outOpCode = .LShr;
			else if (Match(v, m_AShr(m_Value(ref outLHS), m_ConstantInt(ref shiftAmt))))
				outOpCode = .AShr;
			else if (Match(v, m_Shl(m_Value(ref outLHS), m_ConstantInt(ref shiftAmt))))
				outOpCode = .Shl;
			else
				return false;

			return shiftAmt.mValue.IsStrictlyPositive;
		}

		// Recognize a "shift recurrence" either of the form %iv or of %iv.shifted in
		//
		// loop:
		//   %iv = phi i32 [ %iv.shifted, %loop ], [ %val, %preheader ]
		//   %iv.shifted = lshr i32 %iv, <positive constant>
		//
		// Return true on a successful match.  Return the corresponding PHI node (%iv
		// above) in PNOut and the opcode of the shift operation in OpCodeOut.
		bool MatchShiftRecurrence(Value v, ref PHINode pnOut, ref Opcode opCodeOut)
		{
			Opcode? postShiftOpCode = null;

			{
				Opcode opC = default;
				Value v = null;

				// If we encounter a shift instruction, "peel off" the shift operation,
				// and remember that we did so.  Later when we inspect %iv's backedge
				// value, we will make sure that the backedge value uses the same
				// operation.
				//
				// Note: the peeled shift operation does not have to be the same
				// instruction as the one feeding into the PHI's backedge value.  We only
				// really care about it being the same *kind* of shift instruction --
				// that's all that is required for our later inferences to hold.
				if (MatchPositiveShift(lhs, ref v, ref opC))
				{
					postShiftOpCode = opC;
					lhs = v;
				}
			}

			pnOut = lhs as PHINode;
			if (pnOut == null || pnOut.mParent != l.Header)
				return false;

			var beValue = pnOut.GetValueFor(latch);
			Value opLHS = null;

			return MatchPositiveShift(beValue, ref opLHS, ref opCodeOut) && opLHS == pnOut &&
				(!postShiftOpCode.HasValue || postShiftOpCode.Value == opCodeOut);
			// The backedge value for the PHI node must be a shift by a positive
			// amount
			// of the PHI node itself
			// and the kind of shift should be match the kind of shift we peeled
			// off, if any.
		}

		PHINode pn = null;
		Opcode opCode = default;
		if (!MatchShiftRecurrence(lhs, ref pn, ref opCode))
			return CouldNotCompute;

		let dl = this.DataLayout;

		// The key rationale for this optimization is that for some kinds of shift
		// recurrences, the value of the recurrence "stabilizes" to either 0 or -1
		// within a finite number of iterations.  If the condition guarding the
		// backedge (in the sense that the backedge is taken if the condition is true)
		// is false for the value the shift recurrence stabilizes to, then we know
		// that the backedge is taken only a finite number of times.
		Constant stableValue = null;
		switch (opCode)
		{
		case .AShr:
			// {K,ashr,<positive-constant>} stabilizes to signum(K) in at most
			// bitwidth(K) iterations.
			let firstValue = pn.GetValueFor(predecessor);
			let known = ValueTracking.ComputeKnownBits(firstValue, dl, mAssumptions, predecessor.Terminator, mTree);
			let ty = rhs.mType;
			if (known.IsNonNegative)
				stableValue = ConstantInt.Get(ty, 0);
			else if (known.IsNegative)
				stableValue = ConstantInt.Get(ty, APInt.AllOnes(ty.BitWidth));
			else
				return CouldNotCompute;
		case .LShr, .Shl:
			// Both {K,lshr,<positive-constant>} and {K,shl,<positive-constant>}
			// stabilize to 0 in at most bitwidth(K) iterations.
			stableValue = ConstantInt.Get(rhs.mType, 0);
		default:
			Runtime.FatalError("Impossible case!");
		}

		let result = ConstantFolding.ConstantFoldCompareInstOperands(pred, stableValue, rhs, dl, mLibrary);

		if (result.IsZeroValue)
		{
			int bitWidth = (int)GetTypeSizeInBits(rhs.mType);
			let upperBound = GetConstant(GetEffectiveSCEVType(rhs.mType), (uint64)bitWidth);
			return MakeExitLimit(CouldNotCompute, upperBound, upperBound, false);
		}

		return CouldNotCompute;
	}

	/// getConstantEvolutionLoopExitValue - If we know that the specified Phi is
	/// in the header of its containing loop, we know the loop executes a
	/// constant number of times, and the PHI node is just a recurrence
	/// involving constants, fold it.
	public Constant GetConstantEvolutionLoopExitValue(PHINode pn, APInt bEs, Loop l)
	{
		if (mConstantEvolutionLoopExitValue.TryGetValue(pn, let known))
			return known;
		mConstantEvolutionLoopExitValue[pn] = null;

		if (bEs.ActiveBits > 32 || bEs.ZExtValue > (uint64)mMaxBruteForceIterations)
			return null;

		// Not going to evaluate it.
		Constant Remember(Constant result)
		{
			mConstantEvolutionLoopExitValue[pn] = result;
			return result;
		}

		var currentIterVals = new Dictionary<Instruction, Constant>();
		defer { delete currentIterVals; }
		let header = l.Header;

		let latch = l.Latch;
		if (latch == null)
			return null;

		for (var phi in header.Phis)
		{
			if (let startCST = GetOtherIncomingValue(phi, latch))
				currentIterVals[phi] = startCST;
		}
		if (!currentIterVals.ContainsKey(pn))
		{
			return null;
		}

		let beValue = pn.GetValueFor(latch);

		// Execute the loop symbolically to determine the exit value.

		int numIterations = (int)bEs.ZExtValue;
		// must be in range
		int iterationNum = 0;
		let dl = this.DataLayout;
		for (; ; iterationNum++)
		{
			if (iterationNum == numIterations)
			{
				return Remember(currentIterVals[pn]);
			}

			// Got exit value!
			// Compute the value of the PHIs for the next iteration.
			// EvaluateExpression adds non-phi values to the CurrentIterVals map.
			var nextIterVals = new Dictionary<Instruction, Constant>();
			defer { delete nextIterVals; }
			let nextPHI = EvaluateExpression(beValue, l, currentIterVals, dl, mLibrary);
			if (nextPHI == null)
				return null;
			// Couldn't evaluate!
			nextIterVals[pn] = nextPHI;

			bool stoppedEvolving = nextPHI == currentIterVals[pn];

			// Also evaluate the other PHI nodes.  However, we don't get to stop if we
			// cease to be able to evaluate one of them or if they stop evolving,
			// because that doesn't necessarily prevent us from computing PN.
			let phisToCompute = scope List<(PHINode, Constant)>();
			for (let inst in currentIterVals)
			{
				var phi = inst.key as PHINode;
				if (phi == null || phi == pn || phi.mParent != header)
					continue;
				phisToCompute.Add((phi, inst.value));
			}
			// We use two distinct loops because EvaluateExpression may invalidate any
			// iterators into CurrentIterVals.
			for (let inst in phisToCompute)
			{
				let phi = inst.0;
				// Not already computed.
				if (!nextIterVals.TryGetValue(phi, var next) || next == null)
				{
					next = EvaluateExpression(phi.GetValueFor(latch), l, currentIterVals, dl, mLibrary);
					nextIterVals[phi] = next;
				}
				if (next != inst.1)
					stoppedEvolving = false;
			}

			// If all entries in CurrentIterVals == NextIterVals then we can stop
			// iterating, the loop can't continue to change.
			if (stoppedEvolving)
			{
				return Remember(currentIterVals[pn]);
			}

			Swap!(currentIterVals, nextIterVals);
		}
	}

	/// If the loop is known to execute a constant number of times (the
	/// condition evolves only from constants), try to evaluate a few iterations
	/// of the loop until we get the exit condition gets a value of ExitWhen
	/// (true or false).  If we cannot evaluate the exit count of the loop,
	/// return CouldNotCompute.
	public SCEV ComputeExitCountExhaustively(Loop l, Value cond, bool exitWhen)
	{
		let pn = GetConstantEvolvingPHI(cond, l);
		if (pn == null)
			return CouldNotCompute;

		// If the loop is canonicalized, the PHI will have exactly two entries.
		// That's the only form we support here.
		if (pn.NumIncoming != 2)
			return CouldNotCompute;

		var currentIterVals = new Dictionary<Instruction, Constant>();
		defer { delete currentIterVals; }
		let header = l.Header;

		let latch = l.Latch;

		for (var phi in header.Phis)
		{
			if (let startCST = GetOtherIncomingValue(phi, latch))
				currentIterVals[phi] = startCST;
		}
		if (!currentIterVals.ContainsKey(pn))
			return CouldNotCompute;

		// Okay, we find a PHI node that defines the trip count of this loop.  Execute
		// the loop symbolically to determine when the condition gets a value of
		// "ExitWhen".
		int maxIterations = mMaxBruteForceIterations;
		// Limit analysis.
		let dl = this.DataLayout;
		for (int iterationNum = 0; iterationNum != maxIterations; iterationNum++)
		{
			let condVal = EvaluateExpression(cond, l, currentIterVals, dl, mLibrary) as ConstantInt;

			// Couldn't symbolically evaluate.
			if (condVal == null)
				return CouldNotCompute;

			if (condVal.mValue.IsValue((exitWhen ? 1 : 0)))
				return GetConstant(this.Context.Int32Type, (uint64)iterationNum);

			// Update all the PHI nodes for the next iteration.
			var nextIterVals = new Dictionary<Instruction, Constant>();
			defer { delete nextIterVals; }

			// Create a list of which PHIs we need to compute. We want to do this before
			// calling EvaluateExpression on them because that may invalidate iterators
			// into CurrentIterVals.
			let phisToCompute = scope List<PHINode>();
			for (let inst in currentIterVals)
			{
				let phi = inst.key as PHINode;
				if (phi == null || phi.mParent != header)
					continue;
				phisToCompute.Add(phi);
			}
			for (let phi in phisToCompute)
			{
				// The evaluation of another phi may have added it.
				if (!nextIterVals.TryGetValue(phi, let known) || known == null)
					nextIterVals[phi] = EvaluateExpression(phi.GetValueFor(latch), l, currentIterVals, dl, mLibrary);
			}
			Swap!(currentIterVals, nextIterVals);
		}

		// Too many iterations were needed to evaluate.
		return CouldNotCompute;
	}

	/// Return a SCEV expression for the specified value at the specified scope
	/// in the program.  The L value specifies a loop nest to evaluate the
	/// expression at, where null is the top-level or a specified loop is
	/// immediately inside of the loop.
	///
	/// This method can be used to compute the exit value for a variable defined
	/// in a loop by querying what the value will hold in the parent loop.
	///
	/// In the case that a relevant loop exit value cannot be computed, the
	/// original value V is returned.
	public SCEV GetSCEVAtScope(SCEV v, Loop l)
	{
		// Check to see if we've folded this expression at this loop before.
		if (mValuesAtScopes.TryGetValue(v, let known))
		{
			for (let entry in known)
			{
				if (entry.loop == l)
					return entry.value ?? v;
			}
		}
		GetList(mValuesAtScopes, v).Add((l, null));

		// Otherwise compute it.
		let c = ComputeSCEVAtScope(v, l);
		if (mValuesAtScopes.TryGetValue(v, let entries))
		{
			for (int i = entries.Count - 1; i >= 0; i--)
			{
				if (entries[i].loop != l)
					continue;
				entries[i] = (l, c);
				if (!(c is SCEVConstant))
					GetList(mValuesAtScopesUsers, c).Add((l, v));
				break;
			}
		}
		return c;
	}

	/// Return the given SCEV expression with a new set of operands.
	/// This preserves the origial nowrap flags.
	public SCEV GetWithOperands(SCEV s, List<SCEV> newOps)
	{
		switch (s.mKind)
		{
		case .Truncate, .ZeroExtend, .SignExtend, .PtrToInt:
			return GetCastExpr(s.mKind, newOps[0], s.mType);
		case .AddRec:
			let addRec = (SCEVAddRecExpr)s;
			return GetAddRecExpr(newOps, addRec.mLoop, addRec.mFlags);
		case .Add:
			return GetAddExpr(newOps, ((SCEVAddExpr)s).mFlags);
		case .Mul:
			return GetMulExpr(newOps, ((SCEVMulExpr)s).mFlags);
		case .UDiv:
			return GetUDivExpr(newOps[0], newOps[1]);
		case .UMax, .SMax, .UMin, .SMin:
			return GetMinMaxExpr(s.mKind, newOps);
		case .SequentialUMin:
			return GetSequentialMinMaxExpr(s.mKind, newOps);
		case .Constant, .VScale, .Unknown:
			return s;
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}
		Runtime.FatalError("Unknown SCEV kind!");
	}

	/// Implementation code for getSCEVAtScope; called at most once for each
	/// SCEV+Loop pair.
	public SCEV ComputeSCEVAtScope(SCEV v, Loop l)
	{
		switch (v.mKind)
		{
		case .Constant, .VScale:
			return v;
		case .AddRec:
			// If this is a loop recurrence for a loop that does not contain L, then we
			// are dealing with the final value computed by the loop.
			var addRec = (SCEVAddRecExpr)v;
			// First, attempt to evaluate each operand.
			// Avoid performing the look-up in the common case where the specified
			// expression has no loop-variant portions.
			for (int i = 0, int e = addRec.mOperands.Length; i != e; i++)
			{
				let opAtScope = GetSCEVAtScope(addRec.mOperands[i], l);
				if (opAtScope == addRec.mOperands[i])
					continue;

				// Okay, at least one of these operands is loop variant but might be
				// foldable.  Build a new instance of the folded commutative expression.
				let newOps = scope List<SCEV>();
				newOps.Reserve(addRec.mOperands.Length);
				newOps.AddRange(addRec.mOperands.Slice(0, i));
				newOps.Add(opAtScope);
				++i;
				for (; i != e; i++)
					newOps.Add(GetSCEVAtScope(addRec.mOperands[i], l));

				let foldedRec = GetAddRecExpr(newOps, addRec.mLoop, addRec.GetFlags(.NW));
				addRec = foldedRec as SCEVAddRecExpr;
				// The addrec may be folded to a nonrecurrence, for example, if the
				// induction variable is multiplied by zero after constant folding. Go
				// ahead and return the folded value.
				if (addRec == null)
					return foldedRec;
				break;
			}

			// If the scope is outside the addrec's loop, evaluate it by using the
			// loop exit value of the addrec.
			if (!addRec.mLoop.Contains(l))
			{
				// To evaluate this recurrence, we need to know how many times the AddRec
				// loop iterates.  Compute this now.
				let backedgeTakenCount = GetBackedgeTakenCount(addRec.mLoop);
				if (backedgeTakenCount == CouldNotCompute)
					return addRec;

				// Then, evaluate the AddRec.
				return addRec.EvaluateAtIteration(backedgeTakenCount, this);
			}

			return addRec;
		case .Truncate, .ZeroExtend, .SignExtend, .PtrToInt, .Add, .Mul, .UDiv, .UMax, .SMax, .UMin, .SMin, .SequentialUMin:
			let ops = v.mOperands;
			// Avoid performing the look-up in the common case where the specified
			// expression has no loop-variant portions.
			for (int i = 0, int e = ops.Length; i != e; i++)
			{
				var opAtScope = GetSCEVAtScope(ops[i], l);
				if (opAtScope != ops[i])
				{
					// Okay, at least one of these operands is loop variant but might be
					// foldable.  Build a new instance of the folded commutative expression.
					let newOps = scope List<SCEV>();
					newOps.Reserve(ops.Length);
					newOps.AddRange(ops.Slice(0, i));
					newOps.Add(opAtScope);

					++i;
					for (; i != e; i++)
					{
						opAtScope = GetSCEVAtScope(ops[i], l);
						newOps.Add(opAtScope);
					}

					return GetWithOperands(v, newOps);
				}
			}
			// If we got here, all operands are loop invariant.
			return v;
		case .Unknown:
			// If this instruction is evolved from a constant-evolving PHI, compute the
			// exit value from the loop without using SCEVs.
			let su = (SCEVUnknown)v;
			let inst = su.mValue as Instruction;
			if (inst == null)
				return v;

			// This is some other type of SCEVUnknown, just return it.
			if (let pn = inst as PHINode)
			{
				let currLoop = mLI.GetLoop(inst.mParent);
				// Looking for loop exit value.
				if (currLoop != null && currLoop.Parent == l && pn.mParent == currLoop.Header)
				{
					// Okay, there is no closed form solution for the PHI node.  Check
					// to see if the loop that contains it has a known backedge-taken
					// count.  If so, we may be able to force computation of the exit
					// value.
					let backedgeTakenCount = GetBackedgeTakenCount(currLoop);
					// This trivial case can show up in some degenerate cases where
					// the incoming IR has not yet been fully simplified.
					if (backedgeTakenCount.IsZero)
					{
						Value initValue = null;
						bool multipleInitValues = false;
						for (int i = 0; i < pn.NumIncoming; i++)
						{
							if (!currLoop.Contains(pn.GetIncomingBlock(i)))
							{
								if (initValue == null)
									initValue = pn.GetIncomingValue(i);
								else if (initValue != pn.GetIncomingValue(i))
								{
									multipleInitValues = true;
									break;
								}
							}
						}
						if (!multipleInitValues && initValue != null)
							return GetSCEV(initValue);
					}
					// Do we have a loop invariant value flowing around the backedge
					// for a loop which must execute the backedge?
					if (!(backedgeTakenCount is SCEVCouldNotCompute) && IsKnownNonZero(backedgeTakenCount) && pn.NumIncoming == 2)
					{
						int inLoopPred = currLoop.Contains(pn.GetIncomingBlock(0)) ? 0 : 1;
						let backedgeVal = pn.GetIncomingValue(inLoopPred);
						if (currLoop.IsInvariant(backedgeVal))
							return GetSCEV(backedgeVal);
					}
					if (let btcc = backedgeTakenCount as SCEVConstant)
					{
						// Okay, we know how many times the containing loop executes.  If
						// this is a constant evolving PHI node, get the final value at
						// the specified iteration number.
						let rv = GetConstantEvolutionLoopExitValue(pn, btcc.mValue.mValue, currLoop);
						if (rv != null)
							return GetSCEV(rv);
					}
				}
			}

			// Okay, this is an expression that we cannot symbolically evaluate
			// into a SCEV.  Check to see if it's possible to symbolically evaluate
			// the arguments into constants, and if so, try to constant propagate the
			// result.  This is particularly useful for computing loop exit values.
			if (!CanConstantFold(inst))
				return v;

			// This is some other type of SCEVUnknown, just return it.
			let operands = scope List<Constant>();
			operands.Reserve(inst.NumOperands);
			bool madeImprovement = false;
			for (let op in inst.Operands)
			{
				if (let c = op as Constant)
				{
					operands.Add(c);
					continue;
				}

				// If any of the operands is non-constant and if they are
				// non-integer and non-pointer, don't even try to analyze them
				// with scev techniques.
				if (!IsSCEVable(op.mType))
					return v;

				let origV = GetSCEV(op);
				let opV = GetSCEVAtScope(origV, l);
				madeImprovement |= origV != opV;

				let c = BuildConstantFromSCEV(opV);
				if (c == null)
					return v;
				operands.Add(c);
			}

			// Check to see if getSCEVAtScope actually made an improvement.
			if (!madeImprovement)
				return v;

			// This is some other type of SCEVUnknown, just return it.
			Constant c = null;
			let dl = this.DataLayout;
			c = ConstantFolding.ConstantFoldInstOperands(inst, operands, dl, mLibrary, false);
			if (c == null)
				return v;
			return GetSCEV(c);
		case .CouldNotCompute:
			Runtime.FatalError("Attempt to use a SCEVCouldNotCompute object!");
		default:
		}
		Runtime.FatalError("Unknown SCEV type!");
	}

	/// This is a convenience function which does getSCEVAtScope(getSCEV(V), L).
	public SCEV GetSCEVAtScope(Value v, Loop l)
	{
		return GetSCEVAtScope(GetSCEV(v), l);
	}

	/// Return x if \p Val is f(x) where f is a 1-1 function.
	public SCEV StripInjectiveFunctions(SCEV s)
	{
		if (let zExt = s as SCEVZeroExtendExpr)
			return StripInjectiveFunctions(zExt.mOperands[0]);
		if (let sExt = s as SCEVSignExtendExpr)
			return StripInjectiveFunctions(sExt.mOperands[0]);
		return s;
	}

	/// Return the number of times an exit condition comparing the specified
	/// value to zero will execute.  If not computable, return CouldNotCompute.
	/// If AllowPredicates is set, this call will try to use a minimal set of
	/// SCEV predicates in order to return an exact answer.
	public ExitLimit HowFarToZero(SCEV v, Loop l, bool controlsOnlyExit, bool allowPredicates = false)
	{
		// This is only used for loops with a "x != y" exit test. The exit condition
		// is now expressed as a single expression, V = x-y. So the exit test is
		// effectively V != 0.  We know and take advantage of the fact that this
		// expression only being used in a comparison by zero context.
		let predicates = scope List<SCEVPredicate>();
		// If the value is a constant
		if (let c = v as SCEVConstant)
		{
			// If the value is already zero, the branch will execute zero times.
			if (c.mValue.mValue.IsZero)
				return (ExitLimit)c;
			return CouldNotCompute;
			// Otherwise it will loop infinitely.
		}

		var addRec = StripInjectiveFunctions(v) as SCEVAddRecExpr;

		if (addRec == null && allowPredicates)
		{
			// Try to make this an AddRec using runtime tests, in the first X
			// iterations of this loop, where X is the SCEV expression found by the
			// algorithm below.
			addRec = ConvertSCEVToAddRecWithPredicates(v, l, predicates);
		}

		if (addRec == null || addRec.mLoop != l)
			return CouldNotCompute;

		// If this is a quadratic (3-term) AddRec {L,+,M,+,N}, find the roots of
		// the quadratic equation to solve it.
		if (addRec.IsQuadratic && addRec.mType.IsInteger)
		{
			// We can only use this value if the chrec ends up with an exact zero
			// value at this index.  When solving for "X*X != 5", for example, we
			// should not accept a root of 2.
			if (let s = SolveQuadraticAddRecExact(addRec, this))
			{
				let r = (SCEVConstant)GetConstant(s);
				return MakeExitLimit(r, r, r, false, predicates);
			}
			return CouldNotCompute;
		}

		// Otherwise we can only handle this if it is affine.
		if (!addRec.IsAffine)
			return CouldNotCompute;

		// If this is an affine expression, the execution count of this branch is
		// the minimum unsigned root of the following equation:
		//
		//     Start + Step*N = 0 (mod 2^BW)
		//
		// equivalent to:
		//
		//
		// where BW is the common bit width of Start and Step.
		// Get the initial value for the loop.
		let start = GetSCEVAtScope(addRec.mOperands[0], l.Parent);
		let step = GetSCEVAtScope(addRec.mOperands[1], l.Parent);

		if (!IsLoopInvariant(step, l))
			return CouldNotCompute;

		let guards = scope LoopGuards(this);
		LoopGuards.Collect(l, this, guards);
		// Specialize step for this loop so we get context sensitive facts below.
		let stepWLG = ApplyLoopGuards(step, guards);

		// For positive steps (counting up until unsigned overflow):
		//   N = -Start/Step (as unsigned)
		// For negative steps (counting down to zero):
		//   N = Start/-Step
		// First compute the unsigned distance from zero in the direction of Step.
		bool countDown = IsKnownNegative(stepWLG);
		if (!countDown && !IsKnownNonNegative(stepWLG))
			return CouldNotCompute;

		let distance = countDown ? start : GetNegativeSCEV(start);

		// Handle unitary steps, which cannot wraparound.
		// 1*N = -Start; -1*N = Start (mod 2^BW), so:
		//   N = Distance (as unsigned)
		if (step.IsOne || step.IsAllOnesValue)
		{
			var maxBECount = GetUnsignedRangeMax(ApplyLoopGuards(distance, guards));
			maxBECount = APInt.UMin(maxBECount, GetUnsignedRangeMax(distance));

			// When a loop like "for (int i = 0; i != n; ++i) { /* body */ }" is rotated,
			// we end up with a loop whose backedge-taken count is n - 1.  Detect this
			// case, and see if we can improve the bound.
			//
			// Explicitly handling this here is necessary because getUnsignedRange
			// isn't context-sensitive; it doesn't know that we only care about the
			// range inside the loop.
			let zero = GetZero(distance.mType);
			let one = GetOne(distance.mType);
			let distancePlusOne = GetAddExpr(distance, one);
			if (IsLoopEntryGuardedByCond(l, .INE, distancePlusOne, zero))
			{
				// If Distance + 1 doesn't overflow, we can compute the maximum distance
				// as "unsigned_max(Distance + 1) - 1".
				let cr = GetUnsignedRange(distancePlusOne);
				maxBECount = APInt.UMin(maxBECount, cr.UnsignedMax - APInt(cr.UnsignedMax.Width, 1));
			}
			return MakeExitLimit(distance, GetConstant(maxBECount), distance, false, predicates);
		}

		// If the condition controls loop exit (the loop exits only if the expression
		// is true) and the addition is no-wrap we can use unsigned divide to
		// compute the backedge count.  In this case, the step may not divide the
		// distance, but we don't care because if the condition is "missed" the loop
		// will have undefined behavior due to wrapping.
		if (controlsOnlyExit && addRec.HasFlag(.NW) && LoopHasNoAbnormalExits(addRec.mLoop))
		{
			// If the stride is zero and the start is non-zero, the loop must be
			// infinite. In C++, most loops are finite by assumption, in which case the
			// step being zero implies UB must execute if the loop is entered.
			if ((!(LoopIsFiniteByAssumption(l) && IsKnownNonZero(start))) && !IsKnownNonZero(stepWLG))
				return CouldNotCompute;

			let exact = GetUDivExpr(distance, countDown ? GetNegativeSCEV(step) : step);
			var constantMax = CouldNotCompute;
			if (exact != CouldNotCompute)
			{
				let maxInt = GetUnsignedRangeMax(ApplyLoopGuards(exact, guards));
				constantMax = GetConstant(APInt.UMin(maxInt, GetUnsignedRangeMax(exact)));
			}
			let symbolicMax = (exact is SCEVCouldNotCompute) ? constantMax : exact;
			return MakeExitLimit(exact, constantMax, symbolicMax, false, predicates);
		}

		// Solve the general equation.
		let stepC = step as SCEVConstant;
		if (stepC == null || stepC.mValue.mValue.IsZero)
			return CouldNotCompute;
		let e = SolveLinEquationWithOverflow(stepC.mValue.mValue, GetNegativeSCEV(start), allowPredicates ? predicates : null, this, l);

		var m = e;
		if (e != CouldNotCompute)
		{
			let maxWithGuards = GetUnsignedRangeMax(ApplyLoopGuards(e, guards));
			m = GetConstant(APInt.UMin(maxWithGuards, GetUnsignedRangeMax(e)));
		}
		let s = (e is SCEVCouldNotCompute) ? m : e;
		return MakeExitLimit(e, m, s, false, predicates);
	}

	/// Return the number of times an exit condition checking the specified
	/// value for nonzero will execute.  If not computable, return
	/// CouldNotCompute.
	public ExitLimit HowFarToNonZero(SCEV v, Loop l)
	{
		// Loops that look like: while (X == 0) are very strange indeed.  We don't
		// handle them yet except for the trivial case.  This could be expanded in the
		// future as needed.
		// If the value is a constant, check to see if it is known to be non-zero
		// already.  If so, the backedge will execute zero times.
		if (let c = v as SCEVConstant)
		{
			if (!c.mValue.mValue.IsZero)
				return GetZero(c.mType);
			return CouldNotCompute;
			// Otherwise it will loop infinitely.
		}

		// We could implement others, but I really doubt anyone writes loops like
		// this, and if they did, they would already be constant folded.
		return CouldNotCompute;
	}

	/// Return a predecessor of BB (which may not be an immediate predecessor)
	/// which has exactly one successor from which BB is reachable, or null if
	/// no such block is found.
	public (BasicBlock, BasicBlock) GetPredecessorWithUniqueSuccessorForBB(BasicBlock bb)
	{
		var bb;
		// If the block has a unique predecessor, then there is no path from the
		// predecessor to the block that does not go through the direct edge
		// from the predecessor to the block.
		if (var pred = bb.SinglePredecessor)
			return (pred, bb);

		// A loop's header is defined to be a block that dominates the loop.
		// If the header has a unique predecessor outside the loop, it must be
		// a block that has exactly one successor that can reach the loop.
		if (let l = mLI.GetLoop(bb))
			return (l.Predecessor, l.Header);

		return (null, bb);
	}

	/// Verify if an linear IV with positive stride can overflow when in a
	/// less-than comparison, knowing the invariant term of the comparison,
	/// the stride.
	public bool CanIVOverflowOnLT(SCEV rhs, SCEV stride, bool isSigned)
	{
		int bitWidth = (int)GetTypeSizeInBits(rhs.mType);
		let one = GetOne(stride.mType);

		if (isSigned)
		{
			let maxRHS = GetSignedRangeMax(rhs);
			var maxValue = APInt.SignedMax(bitWidth);
			let maxStrideMinusOne = GetSignedRangeMax(GetMinusSCEV(stride, one));

			// SMaxRHS + SMaxStrideMinusOne > SMaxValue => overflow!
			return (maxValue - maxStrideMinusOne).SLt(maxRHS);
		}

		let maxRHS = GetUnsignedRangeMax(rhs);
		var maxValue = APInt.AllOnes(bitWidth);
		let maxStrideMinusOne = GetUnsignedRangeMax(GetMinusSCEV(stride, one));

		// UMaxRHS + UMaxStrideMinusOne > UMaxValue => overflow!
		return (maxValue - maxStrideMinusOne).ULt(maxRHS);
	}

	/// Verify if an linear IV with negative stride can overflow when in a
	/// greater-than comparison, knowing the invariant term of the comparison,
	/// the stride.
	public bool CanIVOverflowOnGT(SCEV rhs, SCEV stride, bool isSigned)
	{
		int bitWidth = (int)GetTypeSizeInBits(rhs.mType);
		let one = GetOne(stride.mType);

		if (isSigned)
		{
			let minRHS = GetSignedRangeMin(rhs);
			var minValue = APInt.SignedMin(bitWidth);
			let maxStrideMinusOne = GetSignedRangeMax(GetMinusSCEV(stride, one));

			// SMinRHS - SMaxStrideMinusOne < SMinValue => overflow!
			return (minValue + maxStrideMinusOne).SGt(minRHS);
		}

		let minRHS = GetUnsignedRangeMin(rhs);
		var minValue = APInt.Zero(bitWidth);
		let maxStrideMinusOne = GetUnsignedRangeMax(GetMinusSCEV(stride, one));

		// UMinRHS - UMaxStrideMinusOne < UMinValue => overflow!
		return (minValue + maxStrideMinusOne).UGt(minRHS);
	}

	/// Compute ceil(N / D). N and D are treated as unsigned values.
	///
	/// Since SCEV doesn't have native ceiling division, this generates a
	/// SCEV expression of the following form:
	///
	/// umin(N, 1) + floor((N - umin(N, 1)) / D)
	///
	/// A denominator of zero or poison is handled the same way as getUDivExpr().
	public SCEV GetUDivCeilSCEV(SCEV n, SCEV d)
	{
		// umin(N, 1) + floor((N - umin(N, 1)) / D)
		// This is equivalent to "1 + floor((N - 1) / D)" for N != 0. The umin
		// expression fixes the case of N=0.
		let minNOne = GetUMinExpr(n, GetOne(n.mType));
		let nMinusOne = GetMinusSCEV(n, minNOne);
		return GetAddExpr(minNOne, GetUDivExpr(nMinusOne, d));
	}

	/// Compute the maximum backedge count based on the range of values
	/// permitted by Start, End, and Stride. This is for loops of the form
	/// {Start, +, Stride} LT End.
	///
	/// Preconditions:
	/// * the induction variable is known to be positive.
	/// * the induction variable is assumed not to overflow (i.e. either it
	///   actually doesn't, or we'd have to immediately execute UB)
	/// We *don't* assert these preconditions so please be careful.
	public SCEV ComputeMaxBECountForLT(SCEV start, SCEV stride, SCEV end, int bitWidth, bool isSigned)
	{
		// The logic in this function assumes we can represent a positive stride.
		// If we can't, the backedge-taken count must be zero.
		if (isSigned && bitWidth == 1)
			return GetZero(stride.mType);

		// This code below only been closely audited for negative strides in the
		// unsigned comparison case, it may be correct for signed comparison, but
		// that needs to be established.
		if (isSigned && IsKnownNegative(stride))
			return CouldNotCompute;

		// Calculate the maximum backedge count based on the range of values
		// permitted by Start, End, and Stride.
		let minStart = isSigned ? GetSignedRangeMin(start) : GetUnsignedRangeMin(start);

		let minStride = isSigned ? GetSignedRangeMin(stride) : GetUnsignedRangeMin(stride);

		// We assume either the stride is positive, or the backedge-taken count
		// is zero. So force StrideForMaxBECount to be at least one.
		let one = APInt(bitWidth, 1);
		let strideForMaxBECount = isSigned ? APInt.SMax(one, minStride) : APInt.UMax(one, minStride);

		let maxValue = isSigned ? APInt.SignedMax(bitWidth) : APInt.AllOnes(bitWidth);
		let limit = maxValue - (strideForMaxBECount - APInt(strideForMaxBECount.Width, 1));

		// Although End can be a MAX expression we estimate MaxEnd considering only
		// the case End = RHS of the loop termination condition. This is safe because
		// in the other case (End - Start) is zero, leading to a zero maximum backedge
		// taken count.
		var maxEnd = isSigned ? APInt.SMin(GetSignedRangeMax(end), limit) : APInt.UMin(GetUnsignedRangeMax(end), limit);

		// MaxBECount = ceil((max(MaxEnd, MinStart) - MinStart) / Stride)
		maxEnd = isSigned ? APInt.SMax(maxEnd, minStart) : APInt.UMax(maxEnd, minStart);

		return GetUDivCeilSCEV(GetConstant(maxEnd - minStart), GetConstant(strideForMaxBECount));
	}

	/// Return the number of times an exit condition containing the specified
	/// less-than comparison will execute.  If not computable, return
	/// CouldNotCompute.
	///
	/// \p isSigned specifies whether the less-than is signed.
	///
	/// \p ControlsOnlyExit is true when the LHS < RHS condition directly controls
	/// the branch (loops exits only if condition is true). In this case, we can
	/// use NoWrapFlags to skip overflow checks.
	///
	/// If \p AllowPredicates is set, this call will try to use a minimal set of
	/// SCEV predicates in order to return an exact answer.
	public ExitLimit HowManyLessThans(SCEV lhs, SCEV rhs, Loop l, bool isSigned, bool controlsOnlyExit, bool allowPredicates = false)
	{
		var rhs;
		let predicates = scope List<SCEVPredicate>();

		var iv = lhs as SCEVAddRecExpr;
		bool predicatedIV = false;
		if (iv == null)
		{
			if (let zExt = lhs as SCEVZeroExtendExpr)
			{
				let ar = zExt.mOperands[0] as SCEVAddRecExpr;
				if (ar != null && ar.mLoop == l && ar.IsAffine)
				{
					bool CanProveNUW()
					{
						// We can use the comparison to infer no-wrap flags only if it fully
						// controls the loop exit.
						if (!controlsOnlyExit)
							return false;

						if (!IsLoopInvariant(rhs, l))
							return false;

						if (!IsKnownNonZero(ar.GetStepRecurrence(this)))
						{
							// We need the sequence defined by AR to strictly increase in the
							// unsigned integer domain for the logic below to hold.
							return false;
						}

						int innerBitWidth = (int)GetTypeSizeInBits(ar.mType);
						int outerBitWidth = (int)GetTypeSizeInBits(rhs.mType);
						// If RHS <=u Limit, then there must exist a value V in the sequence
						// defined by AR (e.g. {Start,+,Step}) such that V >u RHS, and
						// V <=u UINT_MAX.  Thus, we must exit the loop before unsigned
						// overflow occurs.  This limit also implies that a signed comparison
						// (in the wide bitwidth) is equivalent to an unsigned comparison as
						// the high bits on both sides must be zero.
						let strideMax = GetUnsignedRangeMax(ar.GetStepRecurrence(this));
						var limit = APInt.AllOnes(innerBitWidth) - (strideMax - APInt(strideMax.Width, 1));
						limit = limit.ZExt(outerBitWidth);
						return GetUnsignedRangeMax(ApplyLoopGuards(rhs, l)).ULe(limit);
					}
					SCEVFlags flags = ar.mFlags;
					if (!ScalarEvolution.HasFlags(flags, .NUW) && CanProveNUW())
						flags = ScalarEvolution.SetFlags(flags, .NUW);

					SetNoWrapFlags((SCEVAddRecExpr)ar, flags);
					if (ar.HasFlag(.NUW))
					{
						// Emulate what getZeroExtendExpr would have done during construction
						// if we'd been able to infer the fact just above at that time.
						let step = ar.GetStepRecurrence(this);
						let ty = zExt.mType;
						let s = GetAddRecExpr(GetExtendAddRecStart(ar, ty, 0, false), GetZeroExtendExpr(step, ty, 0), l, ar.mFlags);
						iv = s as SCEVAddRecExpr;
					}
				}
			}
		}

		if (iv == null && allowPredicates)
		{
			// Try to make this an AddRec using runtime tests, in the first X
			// iterations of this loop, where X is the SCEV expression found by the
			// algorithm below.
			iv = ConvertSCEVToAddRecWithPredicates(lhs, l, predicates);
			predicatedIV = true;
		}

		// Avoid weird loops
		if (iv == null || iv.mLoop != l || !iv.IsAffine)
			return CouldNotCompute;

		// A precondition of this method is that the condition being analyzed
		// reaches an exiting branch which dominates the latch.  Given that, we can
		// assume that an increment which violates the nowrap specification and
		// produces poison must cause undefined behavior when the resulting poison
		// value is branched upon and thus we can conclude that the backedge is
		// taken no more often than would be required to produce that poison value.
		// Note that a well defined loop can exit on the iteration which violates
		// the nowrap specification if there is another exit (either explicit or
		// implicit/exceptional) which causes the loop to execute before the
		// exiting instruction we're analyzing would trigger UB.
		SCEVFlags wrapType = isSigned ? SCEVFlags.NSW : SCEVFlags.NUW;
		bool noWrap = controlsOnlyExit && (iv.GetFlags(wrapType) != .AnyWrap);
		CmpPredicate cond = isSigned ? CmpPredicate.ISLT : CmpPredicate.IULT;

		var stride = iv.GetStepRecurrence(this);

		bool positiveStride = IsKnownPositive(stride);

		// Avoid negative or zero stride values.
		if (!positiveStride)
		{
			// We can compute the correct backedge taken count for loops with unknown
			// strides if we can prove that the loop is not an infinite loop with side
			// effects. Here's the loop structure we are trying to handle -
			//
			// i = start
			// do {
			//   A[i] = i;
			//   i += s;
			// } while i < end;
			//
			// The backedge taken count for such loops is evaluated as -
			// (max(end, start + stride) - start - 1) /u stride
			//
			// The additional preconditions that we need to check to prove correctness
			// of the above formula is as follows -
			//
			// a) IV is either nuw or nsw depending upon signedness (indicated by the
			//    NoWrap flag).
			// b) the loop is guaranteed to be finite (e.g. is mustprogress and has
			//    no side effects within the loop)
			// c) loop has a single static exit (with no abnormal exits)
			//
			// Precondition a) implies that if the stride is negative, this is a single
			// trip loop. The backedge taken count formula reduces to zero in this case.
			//
			// Precondition b) and c) combine to imply that if rhs is invariant in L,
			// then a zero stride means the backedge can't be taken without executing
			// undefined behavior.
			//
			// The positive stride case is the same as isKnownPositive(Stride) returning
			// true (original behavior of the function).
			//
			if (predicatedIV || !noWrap || !LoopIsFiniteByAssumption(l) || !LoopHasNoAbnormalExits(l))
				return CouldNotCompute;

			if (!IsKnownNonZero(stride))
			{
				// If we have a step of zero, and RHS isn't invariant in L, we don't know
				// if it might eventually be greater than start and if so, on which
				// iteration.  We can't even produce a useful upper bound.
				if (!IsLoopInvariant(rhs, l))
					return CouldNotCompute;

				// We allow a potentially zero stride, but we need to divide by stride
				// below.  Since the loop can't be infinite and this check must control
				// the sole exit, we can infer the exit must be taken on the first
				// iteration (e.g. backedge count = 0) if the stride is zero.  Given that,
				// we know the numerator in the divides below must be zero, so we can
				// pick an arbitrary non-zero value for the denominator (e.g. stride)
				// and produce the right result.
				// FIXME: Handle the case where Stride is poison?
				bool WouldZeroStrideBeUB()
				{
					// Proof by contradiction.  Suppose the stride were zero.  If we can
					// prove that the backedge *is* taken on the first iteration, then since
					// we know this condition controls the sole exit, we must have an
					// infinite loop.  We can't have a (well defined) infinite loop per
					// check just above.
					// Note: The (Start - Stride) term is used to get the start' term from
					// (start' + stride,+,stride). Remember that we only care about the
					// result of this expression when stride == 0 at runtime.
					let startIfZero = GetMinusSCEV(iv.mOperands[0], stride);
					return IsLoopEntryGuardedByCond(l, SameSignPredicate(cond), startIfZero, rhs);
				}
				if (!WouldZeroStrideBeUB())
					stride = GetUMaxExpr(stride, GetOne(stride.mType));
			}
		}
		else if (!noWrap)
		{
			// Avoid proven overflow cases: this will ensure that the backedge taken
			// count will not generate any unsigned overflow.
			if (CanIVOverflowOnLT(rhs, stride, isSigned))
				return CouldNotCompute;
		}

		// On all paths just preceeding, we established the following invariant:
		//   IV can be assumed not to overflow up to and including the exiting
		//   iteration.  We proved this in one of two ways:
		//   1) We can show overflow doesn't occur before the exiting iteration
		//      1a) canIVOverflowOnLT, and b) step of one
		//   2) We can show that if overflow occurs, the loop must execute UB
		//      before any possible exit.
		// Note that we have not yet proved RHS invariant (in general).
		var start = iv.mOperands[0];

		// Preserve pointer-typed Start/RHS to pass to isLoopEntryGuardedByCond.
		// If we convert to integers, isLoopEntryGuardedByCond will miss some cases.
		// Use integer-typed versions for actual computation; we can't subtract
		// pointers in general.
		let origStart = start;
		let origRHS = rhs;
		if (start.mType.IsPointer)
		{
			start = GetLosslessPtrToIntExpr(start);
			if (start is SCEVCouldNotCompute)
				return (ExitLimit)start;
		}
		if (rhs.mType.IsPointer)
		{
			rhs = GetLosslessPtrToIntExpr(rhs);
			if (rhs is SCEVCouldNotCompute)
				return (ExitLimit)rhs;
		}

		SCEV end = null;
		SCEV beCount = null;
		SCEV beCountIfBackedgeTaken = null;
		if (!IsLoopInvariant(rhs, l))
		{
			let rhsAddRec = rhs as SCEVAddRecExpr;
			if (positiveStride && rhsAddRec != null && rhsAddRec.mLoop == l && rhsAddRec.mFlags != 0)
			{
				// The structure of loop we are trying to calculate backedge count of:
				//
				//  left = left_start
				//  right = right_start
				//
				//  while(left < right){
				//    ... do something here ...
				//    left += s1; // stride of left is s1 (s1 > 0)
				//    right += s2; // stride of right is s2 (s2 < 0)
				//  }
				//
				let rhsStart = rhsAddRec.mOperands[0];
				let rhsStride = rhsAddRec.GetStepRecurrence(this);

				// If Stride - RHSStride is positive and does not overflow, we can write
				// backedge count as ->
				//    ceil((End - Start) /u (Stride - RHSStride))
				//    Where, End = max(RHSStart, Start)
				// Check if RHSStride < 0 and Stride - RHSStride will not overflow.
				if (IsKnownNegative(rhsStride) && WillNotOverflow(.Sub, true, stride, rhsStride))
				{
					let denominator = GetMinusSCEV(stride, rhsStride);
					if (IsKnownPositive(denominator))
					{
						end = isSigned ? GetSMaxExpr(rhsStart, start) : GetUMaxExpr(rhsStart, start);

						// We can do this because End >= Start, as End = max(RHSStart, Start)
						let delta = GetMinusSCEV(end, start);

						beCount = GetUDivCeilSCEV(delta, denominator);
						beCountIfBackedgeTaken = GetUDivCeilSCEV(GetMinusSCEV(rhsStart, start), denominator);
					}
				}
			}
			if (beCount == null)
			{
				// If we cannot calculate ExactBECount, we can calculate the MaxBECount,
				// given the start, stride and max value for the end bound of the
				// loop (RHS), and the fact that IV does not overflow (which is
				// checked above).
				let maxBECount = ComputeMaxBECountForLT(start, stride, rhs, (int)GetTypeSizeInBits(lhs.mType), isSigned);
				return MakeExitLimit(CouldNotCompute, maxBECount, maxBECount, false, predicates);
			}
		}
		else
		{
			// We use the expression (max(End,Start)-Start)/Stride to describe the
			// backedge count, as if the backedge is taken at least once
			// max(End,Start) is End and so the result is as above, and if not
			// max(End,Start) is Start so we get a backedge count of zero.
			let origStartMinusStride = GetMinusSCEV(origStart, stride);
			// Can we prove (max(RHS,Start) > Start - Stride?
			if (IsLoopEntryGuardedByCond(l, SameSignPredicate(cond), origStartMinusStride, origStart) &&
				IsLoopEntryGuardedByCond(l, SameSignPredicate(cond), origStartMinusStride, origRHS))
			{
				// In this case, we can use a refined formula for computing backedge
				// taken count.  The general formula remains:
				//   "End-Start /uceiling Stride" where "End = max(RHS,Start)"
				// We want to use the alternate formula:
				//   "((End - 1) - (Start - Stride)) /u Stride"
				// Let's do a quick case analysis to show these are equivalent under
				// our precondition that max(RHS,Start) > Start - Stride.
				// * For RHS <= Start, the backedge-taken count must be zero.
				//   "((End - 1) - (Start - Stride)) /u Stride" reduces to
				//   "((Start - 1) - (Start - Stride)) /u Stride" which simplies to
				//   "Stride - 1 /u Stride" which is indeed zero for all non-zero values
				//     of Stride.  For 0 stride, we've use umin(1,Stride) above,
				//     reducing this to the stride of 1 case.
				// * For RHS >= Start, the backedge count must be "RHS-Start /uceil
				// Stride".
				//   "((End - 1) - (Start - Stride)) /u Stride" reduces to
				//   "((RHS - 1) - (Start - Stride)) /u Stride" reassociates to
				//   "((RHS - (Start - Stride) - 1) /u Stride".
				//   Our preconditions trivially imply no overflow in that form.
				let minusOne = GetMinusOne(stride.mType);
				let numerator = GetMinusSCEV(GetAddExpr(rhs, minusOne), GetMinusSCEV(start, stride));
				beCount = GetUDivExpr(numerator, stride);
			}

			if (beCount == null)
			{
				bool CanProveRHSGreaterThanEqualStart()
				{
					CmpPredicate condGE = isSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE;
					let guardedRHS = ApplyLoopGuards(origRHS, l);
					let guardedStart = ApplyLoopGuards(origStart, l);

					if (IsLoopEntryGuardedByCond(l, SameSignPredicate(condGE), origRHS, origStart) ||
						IsKnownPredicate(SameSignPredicate(condGE), guardedRHS, guardedStart))
						return true;

					// (RHS > Start - 1) implies RHS >= Start.
					// * "RHS >= Start" is trivially equivalent to "RHS > Start - 1" if
					//   "Start - 1" doesn't overflow.
					// * For signed comparison, if Start - 1 does overflow, it's equal
					//   to INT_MAX, and "RHS >s INT_MAX" is trivially false.
					// * For unsigned comparison, if Start - 1 does overflow, it's equal
					//   to UINT_MAX, and "RHS >u UINT_MAX" is trivially false.
					//
					// FIXME: Should isLoopEntryGuardedByCond do this for us?
					CmpPredicate condGT = isSigned ? CmpPredicate.ISGT : CmpPredicate.IUGT;
					let startMinusOne = GetAddExpr(origStart, GetMinusOne(origStart.mType));
					return IsLoopEntryGuardedByCond(l, SameSignPredicate(condGT), origRHS, startMinusOne);
				}

				// If we know that RHS >= Start in the context of loop, then we know
				// that max(RHS, Start) = RHS at this point.
				if (CanProveRHSGreaterThanEqualStart())
					end = rhs;
				else
				{
					// If RHS < Start, the backedge will be taken zero times.  So in
					// general, we can write the backedge-taken count as:
					//
					//     RHS >= Start ? ceil(RHS - Start) / Stride : 0
					//
					// We convert it to the following to make it more convenient for SCEV:
					//
					//     ceil(max(RHS, Start) - Start) / Stride
					end = isSigned ? GetSMaxExpr(rhs, start) : GetUMaxExpr(rhs, start);

					// See what would happen if we assume the backedge is taken. This is
					// used to compute MaxBECount.
					beCountIfBackedgeTaken = GetUDivCeilSCEV(GetMinusSCEV(rhs, start), stride);
				}

				// At this point, we know:
				//
				// 1. If IsSigned, Start <=s End; otherwise, Start <=u End
				// 2. The index variable doesn't overflow.
				//
				// Therefore, we know N exists such that
				// (Start + Stride * N) >= End, and computing "(Start + Stride * N)"
				// doesn't overflow.
				//
				// Using this information, try to prove whether the addition in
				// "(Start - End) + (Stride - 1)" has unsigned overflow.
				let one = GetOne(stride.mType);
				// Suppose Stride is a power of two, and Start/End are unsigned
				// integers.  Let UMAX be the largest representable unsigned
				// integer. By the preconditions of this function, we know
				// "(Start + Stride * N) >= End", and this doesn't overflow.
				// As a formula:
				//
				//   End <= (Start + Stride * N) <= UMAX
				//
				// Subtracting Start from all the terms:
				//
				//   End - Start <= Stride * N <= UMAX - Start
				//
				// Since Start is unsigned, UMAX - Start <= UMAX.  Therefore:
				//
				//   End - Start <= Stride * N <= UMAX
				//
				// Stride * N is a multiple of Stride. Therefore,
				//
				//   End - Start <= Stride * N <= UMAX - (UMAX mod Stride)
				//
				// Since Stride is a power of two, UMAX + 1 is divisible by
				// Stride. Therefore, UMAX mod Stride == Stride - 1.  So we can
				// write:
				//
				//   End - Start <= Stride * N <= UMAX - Stride - 1
				//
				// Dropping the middle term:
				//
				//   End - Start <= UMAX - Stride - 1
				//
				// Adding Stride - 1 to both sides:
				//
				//   (End - Start) + (Stride - 1) <= UMAX
				//
				// In other words, the addition doesn't have unsigned overflow.
				//
				// A similar proof works if we treat Start/End as signed values.
				//
				// If Start is equal to Stride, (End - Start) + (Stride - 1) == End
				// - 1. If !IsSigned, 0 <u Stride == Start <=u End; so 0 <u End - 1
				// <u End. If IsSigned, 0 <s Stride == Start <=s End; so 0 <s End -
				// 1 <s End.
				//
				// If Start is equal to Stride - 1, (End - Start) + Stride - 1 ==
				// End.
				bool mayAddOverflow = !IsKnownToBeAPowerOfTwo(stride) && start != stride && start != GetMinusSCEV(stride, one);

				let delta = GetMinusSCEV(end, start);
				if (!mayAddOverflow)
				{
					// floor((D + (S - 1)) / S)
					// We prefer this formulation if it's legal because it's fewer
					// operations.
					beCount = GetUDivExpr(GetAddExpr(delta, GetMinusSCEV(stride, one)), stride);
				}
				else
					beCount = GetUDivCeilSCEV(delta, stride);
			}
		}

		SCEV constantMaxBECount = null;
		bool maxOrZero = false;
		if (beCount is SCEVConstant)
			constantMaxBECount = beCount;
		else if (beCountIfBackedgeTaken != null && (beCountIfBackedgeTaken is SCEVConstant))
		{
			// If we know exactly how many times the backedge will be taken if it's
			// taken at least once, then the backedge count will either be that or
			// zero.
			constantMaxBECount = beCountIfBackedgeTaken;
			maxOrZero = true;
		}
		else
			constantMaxBECount = ComputeMaxBECountForLT(start, stride, rhs, (int)GetTypeSizeInBits(lhs.mType), isSigned);

		if ((constantMaxBECount is SCEVCouldNotCompute) && !(beCount is SCEVCouldNotCompute))
			constantMaxBECount = GetConstant(GetUnsignedRangeMax(beCount));

		let symbolicMaxBECount = (beCount is SCEVCouldNotCompute) ? constantMaxBECount : beCount;
		return MakeExitLimit(beCount, constantMaxBECount, symbolicMaxBECount, maxOrZero, predicates);
	}

	public ExitLimit HowManyGreaterThans(SCEV lhs, SCEV rhs, Loop l, bool isSigned, bool controlsOnlyExit, bool allowPredicates = false)
	{
		let predicates = scope List<SCEVPredicate>();
		// We handle only IV > Invariant
		if (!IsLoopInvariant(rhs, l))
			return CouldNotCompute;

		var iv = lhs as SCEVAddRecExpr;
		if (iv == null && allowPredicates)
		{
			// Try to make this an AddRec using runtime tests, in the first X
			// iterations of this loop, where X is the SCEV expression found by the
			// algorithm below.
			iv = ConvertSCEVToAddRecWithPredicates(lhs, l, predicates);
		}

		// Avoid weird loops
		if (iv == null || iv.mLoop != l || !iv.IsAffine)
			return CouldNotCompute;

		SCEVFlags wrapType = isSigned ? SCEVFlags.NSW : SCEVFlags.NUW;
		bool noWrap = controlsOnlyExit && (iv.GetFlags(wrapType) != .AnyWrap);
		CmpPredicate cond = isSigned ? CmpPredicate.ISGT : CmpPredicate.IUGT;

		let stride = GetNegativeSCEV(iv.GetStepRecurrence(this));

		// Avoid negative or zero stride values
		if (!IsKnownPositive(stride))
			return CouldNotCompute;

		// Avoid proven overflow cases: this will ensure that the backedge taken count
		// will not generate any unsigned overflow. Relaxed no-overflow conditions
		// exploit NoWrapFlags, allowing to optimize in presence of undefined
		// behaviors like the case of C language.
		if (!stride.IsOne && !noWrap)
		{
			if (CanIVOverflowOnGT(rhs, stride, isSigned))
				return CouldNotCompute;
		}

		var start = iv.mOperands[0];
		var end = rhs;
		if (!IsLoopEntryGuardedByCond(l, SameSignPredicate(cond), GetAddExpr(start, stride), rhs))
		{
			// If we know that Start >= RHS in the context of loop, then we know that
			// min(RHS, Start) = RHS at this point.
			if (IsLoopEntryGuardedByCond(l, SameSignPredicate(isSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE), start, rhs))
				end = rhs;
			else
				end = isSigned ? GetSMinExpr(rhs, start) : GetUMinExpr(rhs, start);
		}

		if (start.mType.IsPointer)
		{
			start = GetLosslessPtrToIntExpr(start);
			if (start is SCEVCouldNotCompute)
				return (ExitLimit)start;
		}
		if (end.mType.IsPointer)
		{
			end = GetLosslessPtrToIntExpr(end);
			if (end is SCEVCouldNotCompute)
				return (ExitLimit)end;
		}

		// Compute ((Start - End) + (Stride - 1)) / Stride.
		// FIXME: This can overflow. Holding off on fixing this for now;
		// howManyGreaterThans will hopefully be gone soon.
		let one = GetOne(stride.mType);
		let beCount = GetUDivExpr(GetAddExpr(GetMinusSCEV(start, end), GetMinusSCEV(stride, one)), stride);

		let maxStart = isSigned ? GetSignedRangeMax(start) : GetUnsignedRangeMax(start);

		let minStride = isSigned ? GetSignedRangeMin(stride) : GetUnsignedRangeMin(stride);

		int bitWidth = (int)GetTypeSizeInBits(lhs.mType);
		let limit = isSigned ? APInt.SignedMin(bitWidth) + (minStride - APInt(minStride.Width, 1)) :
			APInt.Zero(bitWidth) + (minStride - APInt(minStride.Width, 1));

		// Although End can be a MIN expression we estimate MinEnd considering only
		// the case End = RHS. This is safe because in the other case (Start - End)
		// is zero, leading to a zero maximum backedge taken count.
		let minEnd = isSigned ? APInt.SMax(GetSignedRangeMin(rhs), limit) : APInt.UMax(GetUnsignedRangeMin(rhs), limit);

		var constantMaxBECount = (beCount is SCEVConstant) ? beCount : GetUDivCeilSCEV(GetConstant(maxStart - minEnd), GetConstant(minStride));

		if (constantMaxBECount is SCEVCouldNotCompute)
			constantMaxBECount = beCount;
		let symbolicMaxBECount = (beCount is SCEVCouldNotCompute) ? constantMaxBECount : beCount;

		return MakeExitLimit(beCount, constantMaxBECount, symbolicMaxBECount, false, predicates);
	}
}
