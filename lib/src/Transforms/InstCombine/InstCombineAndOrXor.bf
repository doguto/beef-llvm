// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineAndOrXor.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{
	/// This is the complement of getICmpCode, which turns an opcode and two
	/// operands into either a constant true or false, or a brand new ICmp
	/// instruction. The sign is passed in to determine which kind of predicate to
	/// use in the new icmp instruction.
	static Value GetNewICmpValue(int code, bool sign, Value lhs, Value rhs, FoldingBuilder builder)
	{
		CmpPredicate newPred = default;
		if (let torF = CmpInstAnalysis.GetPredForICmpCode(code, sign, lhs.mType, ref newPred))
			return torF;
		return builder.CreateICmp(newPred, lhs, rhs);
	}

	/// This is the complement of getFCmpCode, which turns an opcode and two
	/// operands into either a FCmp instruction, or a true/false constant.
	static Value GetFCmpValue(int code, Value lhs, Value rhs, FoldingBuilder builder, FMFSource fmf)
	{
		CmpPredicate newPred = default;
		if (let torF = CmpInstAnalysis.GetPredForFCmpCode(code, lhs.mType, ref newPred))
			return torF;
		return builder.CreateFCmpFMF(newPred, lhs, rhs, fmf);
	}

	/// Classify (icmp eq (A & B), C) and (icmp ne (A & B), C) as matching patterns
	/// that can be simplified.
	/// One of A and B is considered the mask. The other is the value. This is
	/// described as the "AMask" or "BMask" part of the enum. If the enum contains
	/// only "Mask", then both A and B can be considered masks. If A is the mask,
	/// then it was proven that (A & C) == C. This is trivial if C == A or C == 0.
	/// If both A and C are constants, this proof is also easy.
	/// For the following explanations, we assume that A is the mask.
	///
	/// "AllOnes" declares that the comparison is true only if (A & B) == A or all
	/// bits of A are set in B.
	///   Example: (icmp eq (A & 3), 3) -> AMask_AllOnes
	///
	/// "AllZeros" declares that the comparison is true only if (A & B) == 0 or all
	/// bits of A are cleared in B.
	///   Example: (icmp eq (A & 3), 0) -> Mask_AllZeroes
	///
	/// "Mixed" declares that (A & B) == C and C might or might not contain any
	/// number of one bits and zero bits.
	///   Example: (icmp eq (A & 3), 1) -> AMask_Mixed
	///
	/// "Not" means that in above descriptions "==" should be replaced by "!=".
	///   Example: (icmp ne (A & 3), 3) -> AMask_NotAllOnes
	///
	/// If the mask A contains a single bit, then the following is equivalent:
	///    (icmp eq (A & B), A) equals (icmp ne (A & B), 0)
	///    (icmp ne (A & B), A) equals (icmp eq (A & B), 0)
	static class MaskedICmpType
	{
		public const int AMaskAllOnes = 1;
		public const int AMaskNotAllOnes = 2;
		public const int BMaskAllOnes = 4;
		public const int BMaskNotAllOnes = 8;
		public const int MaskAllZeros = 16;
		public const int MaskNotAllZeros = 32;
		public const int AMaskMixed = 64;
		public const int AMaskNotMixed = 128;
		public const int BMaskMixed = 256;
		public const int BMaskNotMixed = 512;
	}

	/// Return the set of patterns (from MaskedICmpType) that (icmp SCC (A & B), C)
	/// satisfies.
	static int GetMaskedICmpType(Value a, Value b, Value c, CmpPredicate pred)
	{
		APInt constA = default;
		APInt constB = default;
		APInt constC = default;
		Match(a, m_APInt(ref constA));
		Match(b, m_APInt(ref constB));
		Match(c, m_APInt(ref constC));
		bool isEq = pred == .IEQ;
		bool isAPow2 = !constA.IsNone && constA.IsPowerOf2;
		bool isBPow2 = !constB.IsNone && constB.IsPowerOf2;
		int maskVal = 0;
		if (!constC.IsNone && constC.IsZero)
		{
			// if C is zero, then both A and B qualify as mask
			maskVal |= isEq ? (MaskedICmpType.MaskAllZeros | MaskedICmpType.AMaskMixed) | MaskedICmpType.BMaskMixed :
				(MaskedICmpType.MaskNotAllZeros | MaskedICmpType.AMaskNotMixed) | MaskedICmpType.BMaskNotMixed;
			if (isAPow2)
				maskVal |= isEq ? MaskedICmpType.AMaskNotAllOnes | MaskedICmpType.AMaskNotMixed :
					MaskedICmpType.AMaskAllOnes | MaskedICmpType.AMaskMixed;
			if (isBPow2)
				maskVal |= isEq ? MaskedICmpType.BMaskNotAllOnes | MaskedICmpType.BMaskNotMixed :
					MaskedICmpType.BMaskAllOnes | MaskedICmpType.BMaskMixed;
			return maskVal;
		}

		if (a == c)
		{
			maskVal |= isEq ? MaskedICmpType.AMaskAllOnes | MaskedICmpType.AMaskMixed : MaskedICmpType.AMaskNotAllOnes | MaskedICmpType.AMaskNotMixed;
			if (isAPow2)
				maskVal |= isEq ? MaskedICmpType.MaskNotAllZeros | MaskedICmpType.AMaskNotMixed :
					MaskedICmpType.MaskAllZeros | MaskedICmpType.AMaskMixed;
		}
		else if (!constA.IsNone && !constC.IsNone && constC.IsSubsetOf(constA))
			maskVal |= (int)(isEq ? MaskedICmpType.AMaskMixed : MaskedICmpType.AMaskNotMixed);

		if (b == c)
		{
			maskVal |= isEq ? MaskedICmpType.BMaskAllOnes | MaskedICmpType.BMaskMixed : MaskedICmpType.BMaskNotAllOnes | MaskedICmpType.BMaskNotMixed;
			if (isBPow2)
				maskVal |= isEq ? MaskedICmpType.MaskNotAllZeros | MaskedICmpType.BMaskNotMixed :
					MaskedICmpType.MaskAllZeros | MaskedICmpType.BMaskMixed;
		}
		else if (!constB.IsNone && !constC.IsNone && constC.IsSubsetOf(constB))
			maskVal |= (int)(isEq ? MaskedICmpType.BMaskMixed : MaskedICmpType.BMaskNotMixed);

		return maskVal;
	}

	/// Convert an analysis of a masked ICmp into its equivalent if all boolean
	/// operations had the opposite sense. Since each "NotXXX" flag (recording !=)
	/// is adjacent to the corresponding normal flag (recording ==), this just
	/// involves swapping those bits over.
	static int ConjugateICmpMask(int mask)
	{
		int newMask = 0;
		newMask = (mask & ((((MaskedICmpType.AMaskAllOnes | MaskedICmpType.BMaskAllOnes) | MaskedICmpType.MaskAllZeros) |
			MaskedICmpType.AMaskMixed) | MaskedICmpType.BMaskMixed)) << 1;

		newMask |= (mask & ((((MaskedICmpType.AMaskNotAllOnes | MaskedICmpType.BMaskNotAllOnes) | MaskedICmpType.MaskNotAllZeros) |
			MaskedICmpType.AMaskNotMixed) | MaskedICmpType.BMaskNotMixed)) >> 1;

		return newMask;
	}

	// Adapts the external decomposeBitTest for local use.
	static bool DecomposeBitTest(Value cond, ref CmpPredicate pred, ref Value x, ref Value y, ref Value z)
	{
		DecomposedBitTest? res = CmpInstAnalysis.DecomposeBitTest(cond, true, true);
		if (!res.HasValue)
			return false;

		pred = res.Value.mPred;
		x = res.Value.mX;
		y = ConstantInt.Get(x.mType, res.Value.mMask);
		z = ConstantInt.Get(x.mType, res.Value.mC);
		return true;
	}

	/// Handle (icmp(A & B) ==/!= C) &/| (icmp(A & D) ==/!= E).
	/// Return the pattern classes (from MaskedICmpType) for the left hand side and
	/// the right hand side as a pair.
	/// LHS and RHS are the left hand side and the right hand side ICmps and PredL
	/// and PredR are their predicates, respectively.
	static (int, int)? GetMaskedTypeForICmpPair(ref Value a, ref Value b, ref Value c, ref Value d, ref Value e, Value lhs, Value rhs,
		ref CmpPredicate predL, ref CmpPredicate predR)
	{
		// Here comes the tricky part:
		// LHS might be of the form L11 & L12 == X, X == L21 & L22,
		// and L11 & L12 == L21 & L22. The same goes for RHS.
		// Now we must find those components L** and R**, that are equal, so
		// that we can extract the parameters A, B, C, D, and E for the canonical
		// above.
		// Check whether the icmp can be decomposed into a bit test.
		Value l1 = null;
		Value l11 = null;
		Value l12 = null;
		Value l2 = null;
		Value l21 = null;
		Value l22 = null;
		if (DecomposeBitTest(lhs, ref predL, ref l11, ref l12, ref l2))
		{
			l22 = l1 = null;
			l21 = l22;
		}
		else
		{
			let lhscmp = AsICmpInst(lhs);
			if (lhscmp == null)
				return null;

			// Don't allow pointers. Splat vectors are fine.
			if (!lhscmp.GetOperand(0).mType.IsIntOrIntVector)
				return null;

			predL = lhscmp.mPredicate;
			l1 = lhscmp.GetOperand(0);
			l2 = lhscmp.GetOperand(1);
			// Look for ANDs in the LHS icmp.
			if (!Match(l1, m_And(m_Value(ref l11), m_Value(ref l12))))
			{
				// Any icmp can be viewed as being trivially masked; if it allows us to
				// remove one, it's worth it.
				l11 = l1;
				l12 = Constant.AllOnesValue(l1.mType);
			}

			if (!Match(l2, m_And(m_Value(ref l21), m_Value(ref l22))))
			{
				l21 = l2;
				l22 = Constant.AllOnesValue(l2.mType);
			}
		}

		// Bail if LHS was a icmp that can't be decomposed into an equality.
		if (!predL.IsEquality)
			return null;

		Value r11 = null;
		Value r12 = null;
		Value r2 = null;
		if (DecomposeBitTest(rhs, ref predR, ref r11, ref r12, ref r2))
		{
			if ((r11 == l11) || (r11 == l12) || (r11 == l21) || (r11 == l22))
			{
				a = r11;
				d = r12;
			}
			else if ((r12 == l11) || (r12 == l12) || (r12 == l21) || (r12 == l22))
			{
				a = r12;
				d = r11;
			}
			else
				return null;
			e = r2;
		}
		else
		{
			let rhscmp = AsICmpInst(rhs);
			if (rhscmp == null)
				return null;
			// Don't allow pointers. Splat vectors are fine.
			if (!rhscmp.GetOperand(0).mType.IsIntOrIntVector)
				return null;

			predR = rhscmp.mPredicate;

			let r1 = rhscmp.GetOperand(0);
			r2 = rhscmp.GetOperand(1);
			bool ok = false;
			if (!Match(r1, m_And(m_Value(ref r11), m_Value(ref r12))))
			{
				// As before, model no mask as a trivial mask if it'll let us do an
				// optimization.
				r11 = r1;
				r12 = Constant.AllOnesValue(r1.mType);
			}

			if ((r11 == l11) || (r11 == l12) || (r11 == l21) || (r11 == l22))
			{
				a = r11;
				d = r12;
				e = r2;
				ok = true;
			}
			else if ((r12 == l11) || (r12 == l12) || (r12 == l21) || (r12 == l22))
			{
				a = r12;
				d = r11;
				e = r2;
				ok = true;
			}

			// Avoid matching against the -1 value we created for unmasked operand.
			if (ok && Match(a, m_AllOnes()))
				ok = false;

			// Look for ANDs on the right side of the RHS icmp.
			if (!ok)
			{
				if (!Match(r2, m_And(m_Value(ref r11), m_Value(ref r12))))
				{
					r11 = r2;
					r12 = Constant.AllOnesValue(r2.mType);
				}

				if ((r11 == l11) || (r11 == l12) || (r11 == l21) || (r11 == l22))
				{
					a = r11;
					d = r12;
					e = r1;
				}
				else if ((r12 == l11) || (r12 == l12) || (r12 == l21) || (r12 == l22))
				{
					a = r12;
					d = r11;
					e = r1;
				}
				else
					return null;
			}
		}

		// Bail if RHS was a icmp that can't be decomposed into an equality.
		if (!predR.IsEquality)
			return null;

		if (l11 == a)
		{
			b = l12;
			c = l2;
		}
		else if (l12 == a)
		{
			b = l11;
			c = l2;
		}
		else if (l21 == a)
		{
			b = l22;
			c = l1;
		}
		else if (l22 == a)
		{
			b = l21;
			c = l1;
		}

		int leftType = GetMaskedICmpType(a, b, c, predL);
		int rightType = GetMaskedICmpType(a, d, e, predR);
		return (leftType, rightType);
	}

	/// Try to fold (icmp(A & B) ==/!= C) &/| (icmp(A & D) ==/!= E) into a single
	/// (icmp(A & X) ==/!= Y), where the left-hand side is of type Mask_NotAllZeros
	/// and the right hand side is of type BMask_Mixed. For example,
	/// (icmp (A & 12) != 0) & (icmp (A & 15) == 8) -> (icmp (A & 15) == 8).
	/// Also used for logical and/or, must be poison safe.
	static Value FoldLogOpOfMaskedICmpsNotAllZerosBMaskMixed(Value lhs, Value rhs, bool isAnd, Value a, Value b, Value d, Value e,
		CmpPredicate predL, CmpPredicate predR, FoldingBuilder builder)
	{
		// We are given the canonical form:
		//   (icmp ne (A & B), 0) & (icmp eq (A & D), E).
		// where D & E == E.
		//
		// If IsAnd is false, we get it in negated form:
		//   (icmp eq (A & B), 0) | (icmp ne (A & D), E) ->
		//      !((icmp ne (A & B), 0) & (icmp eq (A & D), E)).
		//
		// We currently handle the case of B, C, D, E are constant.
		//
		APInt bCst = default;
		APInt dCst = default;
		APInt origECst = default;
		if (!Match(b, m_APInt(ref bCst)) || !Match(d, m_APInt(ref dCst)) || !Match(e, m_APInt(ref origECst)))
			return null;

		CmpPredicate newCC = isAnd ? CmpPredicate.IEQ : CmpPredicate.INE;

		// Update E to the canonical form when D is a power of two and RHS is
		// canonicalized as,
		// (icmp ne (A & D), 0) -> (icmp eq (A & D), D) or
		// (icmp ne (A & D), D) -> (icmp eq (A & D), 0).
		var eCst = origECst;
		if (predR != newCC)
			eCst ^= dCst;

		// If B or D is zero, skip because if LHS or RHS can be trivially folded by
		// other folding rules and this pattern won't apply any more.
		if (bCst.IsValue(0) || dCst.IsValue(0))
			return null;

		// If B and D don't intersect, ie. (B & D) == 0, try to fold isNaN idiom:
		// (icmp ne (A & FractionBits), 0) & (icmp eq (A & ExpBits), ExpBits)
		// -> isNaN(A)
		// Otherwise, we cannot deduce anything from it.
		if (!bCst.Intersects(dCst))
		{
			Value src = null;
			if ((dCst == eCst) && Match(a, m_ElementWiseBitCast(m_Value(ref src))) && !builder.mBlock.mFunc.HasFnAttribute(.StrictFP))
			{
				let ty = src.mType.ScalarType;
				if (!ty.IsIEEELikeFPTy)
					return null;

				let expBits = APFloat.Infinity(ty.FloatKind).mBits;
				if (eCst != expBits)
					return null;
				var fractionBits = ~expBits;
				fractionBits.ClearSignBit();
				if (bCst != fractionBits)
					return null;

				return builder.CreateFCmp(isAnd ? CmpPredicate.UNO : CmpPredicate.ORD, src, ConstantFP.Zero(src.mType));
			}
			return null;
		}

		// If the following two conditions are met:
		//
		// 1. mask B covers only a single bit that's not covered by mask D, that is,
		// (B & (B ^ D)) is a power of 2 (in other words, B minus the intersection of
		// B and D has only one bit set) and,
		//
		// 2. RHS (and E) indicates that the rest of B's bits are zero (in other
		// words, the intersection of B and D is zero), that is, ((B & D) & E) == 0
		//
		// then that single bit in B must be one and thus the whole expression can be
		// folded to
		//   (A & (B | D)) == (B & (B ^ D)) | E.
		//
		// For example,
		// (icmp ne (A & 12), 0) & (icmp eq (A & 7), 1) -> (icmp eq (A & 15), 9)
		// (icmp ne (A & 15), 0) & (icmp eq (A & 7), 0) -> (icmp eq (A & 15), 8)
		if (((bCst & dCst) & eCst).IsValue(0) && (bCst & (bCst ^ dCst)).IsPowerOf2)
		{
			let borD = bCst | dCst;
			let bandBxorDorE = (bCst & (bCst ^ dCst)) | eCst;
			let newMask = ConstantInt.Get(a.mType, borD);
			let newMaskedValue = ConstantInt.Get(a.mType, bandBxorDorE);
			let newAnd = builder.CreateAnd(a, newMask);
			return builder.CreateICmp(newCC, newAnd, newMaskedValue);
		}

		bool IsSubSetOrEqual(APInt c1, APInt c2)
		{
			return (c1 & c2) == c1;
		}
		bool IsSuperSetOrEqual(APInt c1, APInt c2)
		{
			return (c1 & c2) == c2;
		}

		// In the following, we consider only the cases where B is a superset of D, B
		// is a subset of D, or B == D because otherwise there's at least one bit
		// covered by B but not D, in which case we can't deduce much from it, so
		// no folding (aside from the single must-be-one bit case right above.)
		// For example,
		// (icmp ne (A & 14), 0) & (icmp eq (A & 3), 1) -> no folding.
		if (!IsSubSetOrEqual(bCst, dCst) && !IsSuperSetOrEqual(bCst, dCst))
			return null;

		// At this point, either B is a superset of D, B is a subset of D or B == D.
		// If E is zero, if B is a subset of (or equal to) D, LHS and RHS contradict
		// and the whole expression becomes false (or true if negated), otherwise, no
		// folding.
		// For example,
		// (icmp ne (A & 3), 0) & (icmp eq (A & 7), 0) -> false.
		// (icmp ne (A & 15), 0) & (icmp eq (A & 3), 0) -> no folding.
		if (eCst.IsZero)
		{
			if (IsSubSetOrEqual(bCst, dCst))
				return ConstantInt.Get(lhs.mType, (!isAnd) ? 1 : 0);
			return null;
		}

		// At this point, B, D, E aren't zero and (B & D) == B, (B & D) == D or B ==
		// D. If B is a superset of (or equal to) D, since E is not zero, LHS is
		// subsumed by RHS (RHS implies LHS.) So the whole expression becomes
		// RHS. For example,
		// (icmp ne (A & 255), 0) & (icmp eq (A & 15), 8) -> (icmp eq (A & 15), 8).
		// (icmp ne (A & 15), 0) & (icmp eq (A & 15), 8) -> (icmp eq (A & 15), 8).
		if (IsSuperSetOrEqual(bCst, dCst))
		{
			// We can't guarantee that samesign hold after this fold.
			if (let iCmp = AsICmpInst(rhs))
				iCmp.SetSameSign(false);
			return rhs;
		}
		// Otherwise, B is a subset of D. If B and E have a common bit set,
		// ie. (B & E) != 0, then LHS is subsumed by RHS. For example.
		// (icmp ne (A & 12), 0) & (icmp eq (A & 15), 8) -> (icmp eq (A & 15), 8).
		if (!(bCst & eCst).IsValue(0))
		{
			// We can't guarantee that samesign hold after this fold.
			if (let iCmp = AsICmpInst(rhs))
				iCmp.SetSameSign(false);
			return rhs;
		}
		// Otherwise, LHS and RHS contradict and the whole expression becomes false
		// (or true if negated.) For example,
		// (icmp ne (A & 7), 0) & (icmp eq (A & 15), 8) -> false.
		// (icmp ne (A & 6), 0) & (icmp eq (A & 15), 8) -> false.
		return ConstantInt.Get(lhs.mType, (!isAnd) ? 1 : 0);
	}

	/// Try to fold (icmp(A & B) ==/!= 0) &/| (icmp(A & D) ==/!= E) into a single
	/// (icmp(A & X) ==/!= Y), where the left-hand side and the right hand side
	/// aren't of the common mask pattern type.
	/// Also used for logical and/or, must be poison safe.
	static Value FoldLogOpOfMaskedICmpsAsymmetric(Value lhs, Value rhs, bool isAnd, Value a, Value b, Value c, Value d, Value e, CmpPredicate predL,
		CmpPredicate predR, int lhsMask, int rhsMask, FoldingBuilder builder)
	{
		var lhsMask;
		var rhsMask;
		// Handle Mask_NotAllZeros-BMask_Mixed cases.
		// (icmp ne/eq (A & B), C) &/| (icmp eq/ne (A & D), E), or
		// (icmp eq/ne (A & B), C) &/| (icmp ne/eq (A & D), E)
		//    which gets swapped to
		//    (icmp ne/eq (A & D), E) &/| (icmp eq/ne (A & B), C).
		if (!isAnd)
		{
			lhsMask = ConjugateICmpMask(lhsMask);
			rhsMask = ConjugateICmpMask(rhsMask);
		}
		if (((lhsMask & MaskedICmpType.MaskNotAllZeros) != 0) && ((rhsMask & MaskedICmpType.BMaskMixed) != 0))
		{
			if (let v = FoldLogOpOfMaskedICmpsNotAllZerosBMaskMixed(lhs, rhs, isAnd, a, b, d, e, predL, predR, builder))
				return v;
		}
		else if (((lhsMask & MaskedICmpType.BMaskMixed) != 0) && ((rhsMask & MaskedICmpType.MaskNotAllZeros) != 0))
		{
			if (let v = FoldLogOpOfMaskedICmpsNotAllZerosBMaskMixed(rhs, lhs, isAnd, a, d, b, c, predR, predL, builder))
				return v;
		}
		return null;
	}

	/// Try to fold (icmp(A & B) ==/!= C) &/| (icmp(A & D) ==/!= E)
	/// into a single (icmp(A & X) ==/!= Y).
	static Value FoldLogOpOfMaskedICmps(Value lhs, Value rhs, bool isAnd, bool isLogical, FoldingBuilder builder, SimplifyQuery q)
	{
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		Value e = null;
		CmpPredicate predL = default;
		CmpPredicate predR = default;
		let maskPair = GetMaskedTypeForICmpPair(ref a, ref b, ref c, ref d, ref e, lhs, rhs, ref predL, ref predR);
		if (!maskPair.HasValue)
			return null;
		int lhsMask = maskPair.Value.0;
		int rhsMask = maskPair.Value.1;
		int mask = lhsMask & rhsMask;
		if (mask == 0)
		{
			// Even if the two sides don't share a common pattern, check if folding can
			// still happen.
			if (let v = FoldLogOpOfMaskedICmpsAsymmetric(lhs, rhs, isAnd, a, b, c, d, e, predL, predR, lhsMask, rhsMask, builder))
				return v;
			return null;
		}

		// In full generality:
		//     (icmp (A & B) Op C) | (icmp (A & D) Op E)
		// ==  ![ (icmp (A & B) !Op C) & (icmp (A & D) !Op E) ]
		//
		// If the latter can be converted into (icmp (A & X) Op Y) then the former is
		// equivalent to (icmp (A & X) !Op Y).
		//
		// Therefore, we can pretend for the rest of this function that we're dealing
		// with the conjunction, provided we flip the sense of any comparisons (both
		// input and output).
		// In most cases we're going to produce an EQ for the "&&" case.
		CmpPredicate newCC = isAnd ? CmpPredicate.IEQ : CmpPredicate.INE;
		if (!isAnd)
		{
			// Convert the masking analysis into its equivalent with negated
			// comparisons.
			mask = ConjugateICmpMask(mask);
		}

		if ((mask & MaskedICmpType.MaskAllZeros) != 0)
		{
			// (icmp eq (A & B), 0) & (icmp eq (A & D), 0)
			// -> (icmp eq (A & (B|D)), 0)
			if (isLogical && !IsGuaranteedNotToBeUndefOrPoison(d))
				return null;
			// TODO: Use freeze?
			let newOr = builder.CreateOr(b, d);
			let newAnd = builder.CreateAnd(a, newOr);
			// We can't use C as zero because we might actually handle
			//   (icmp ne (A & B), B) & (icmp ne (A & D), D)
			// with B and D, having a single bit set.
			let zero = Constant.NullValue(a.mType);
			return builder.CreateICmp(newCC, newAnd, zero);
		}
		if ((mask & MaskedICmpType.BMaskAllOnes) != 0)
		{
			// (icmp eq (A & B), B) & (icmp eq (A & D), D)
			// -> (icmp eq (A & (B|D)), (B|D))
			if (isLogical && !IsGuaranteedNotToBeUndefOrPoison(d))
				return null;
			// TODO: Use freeze?
			let newOr = builder.CreateOr(b, d);
			let newAnd = builder.CreateAnd(a, newOr);
			return builder.CreateICmp(newCC, newAnd, newOr);
		}
		if ((mask & MaskedICmpType.AMaskAllOnes) != 0)
		{
			// (icmp eq (A & B), A) & (icmp eq (A & D), A)
			// -> (icmp eq (A & (B&D)), A)
			if (isLogical && !IsGuaranteedNotToBeUndefOrPoison(d))
				return null;
			// TODO: Use freeze?
			let newAnd1 = builder.CreateAnd(b, d);
			let newAnd2 = builder.CreateAnd(a, newAnd1);
			return builder.CreateICmp(newCC, newAnd2, a);
		}

		APInt constB = default;
		APInt constD = default;
		if (Match(b, m_APInt(ref constB)) && Match(d, m_APInt(ref constD)))
		{
			if ((mask & (MaskedICmpType.MaskNotAllZeros | MaskedICmpType.BMaskNotAllOnes)) != 0)
			{
				// (icmp ne (A & B), 0) & (icmp ne (A & D), 0) and
				// (icmp ne (A & B), B) & (icmp ne (A & D), D)
				//     -> (icmp ne (A & B), 0) or (icmp ne (A & D), 0)
				// Only valid if one of the masks is a superset of the other (check "B&D"
				// is the same as either B or D).
				let newMask = constB & constD;
				if (newMask == constB)
					return lhs;
				if (newMask == constD)
				{
					if (isLogical)
					{
						if (let rhsi = rhs as Instruction)
							rhsi.DropPoisonGeneratingFlags();
					}
					return rhs;
				}
			}

			if ((mask & MaskedICmpType.AMaskNotAllOnes) != 0)
			{
				// (icmp ne (A & B), B) & (icmp ne (A & D), D)
				//     -> (icmp ne (A & B), A) or (icmp ne (A & D), A)
				// Only valid if one of the masks is a superset of the other (check "B|D"
				// is the same as either B or D).
				let newMask = constB | constD;
				if (newMask == constB)
					return lhs;
				if (newMask == constD)
					return rhs;
			}

			if ((mask & (MaskedICmpType.BMaskMixed | MaskedICmpType.BMaskNotMixed)) != 0)
			{
				// Mixed:
				// (icmp eq (A & B), C) & (icmp eq (A & D), E)
				// We already know that B & C == C && D & E == E.
				// If we can prove that (B & D) & (C ^ E) == 0, that is, the bits of
				// C and E, which are shared by both the mask B and the mask D, don't
				// contradict, then we can transform to
				// -> (icmp eq (A & (B|D)), (C|E))
				// Currently, we only handle the case of B, C, D, and E being constant.
				// We can't simply use C and E because we might actually handle
				//   (icmp ne (A & B), B) & (icmp eq (A & D), D)
				// with B and D, having a single bit set.
				// NotMixed:
				// (icmp ne (A & B), C) & (icmp ne (A & D), E)
				// -> (icmp ne (A & (B & D)), (C & E))
				// Check the intersection (B & D) for inequality.
				// Assume that (B & D) == B || (B & D) == D, i.e B/D is a subset of D/B
				// and (B & D) & (C ^ E) == 0, bits of C and E, which are shared by both
				// the B and the D, don't contradict. Note that we can assume (~B & C) ==
				// 0 && (~D & E) == 0, previous operation should delete these icmps if it
				// hadn't been met.
				APInt oldConstC = default;
				APInt oldConstE = default;
				if (!Match(c, m_APInt(ref oldConstC)) || !Match(e, m_APInt(ref oldConstE)))
					return null;

				Value FoldBMixed(CmpPredicate predicate, bool isNot)
				{
					let cc = isNot ? predicate.Inverse : predicate;
					let constC = (predL != cc) ? constB ^ oldConstC : oldConstC;
					let constE = (predR != cc) ? constD ^ oldConstE : oldConstE;

					if (!((constB & constD) & (constC ^ constE)).IsZero)
						return isNot ? null : ConstantInt.Get(lhs.mType, (!isAnd) ? 1 : 0);

					if (isNot && !constB.IsSubsetOf(constD) && !constD.IsSubsetOf(constB))
						return null;

					APInt bd = default;
					APInt ce = default;
					if (isNot)
					{
						bd = constB & constD;
						ce = constC & constE;
					}
					else
					{
						bd = constB | constD;
						ce = constC | constE;
					}
					let newAnd = builder.CreateAnd(a, bd);
					let ceVal = ConstantInt.Get(a.mType, ce);
					return builder.CreateICmp(cc, newAnd, ceVal);
				}

				if ((mask & MaskedICmpType.BMaskMixed) != 0)
					return FoldBMixed(newCC, false);
				if ((mask & MaskedICmpType.BMaskNotMixed) != 0)
				{
					// can be else also
					return FoldBMixed(newCC, true);
				}
			}
		}

		// (icmp eq (A & B), 0) | (icmp eq (A & D), 0)
		// -> (icmp ne (A & (B|D)), (B|D))
		// (icmp ne (A & B), 0) & (icmp ne (A & D), 0)
		// -> (icmp eq (A & (B|D)), (B|D))
		// iff B and D is known to be a power of two
		if (((mask & MaskedICmpType.MaskNotAllZeros) != 0) && ValueTracking.IsKnownToBeAPowerOfTwo(b, false, q) &&
			ValueTracking.IsKnownToBeAPowerOfTwo(d, false, q))
		{
			// If this is a logical and/or, then we must prevent propagation of a
			// poison value from the RHS by inserting freeze.
			if (isLogical)
				d = builder.CreateFreeze(d);
			let mask = builder.CreateOr(b, d);
			let masked = builder.CreateAnd(a, mask);
			return builder.CreateICmp(newCC, masked, mask);
		}
		return null;
	}

	// (or (icmp eq X, 0), (icmp eq X, Pow2OrZero))
	//      -> (icmp eq (and X, Pow2OrZero), X)
	// (and (icmp ne X, 0), (icmp ne X, Pow2OrZero))
	//      -> (icmp ne (and X, Pow2OrZero), X)
	static Value FoldAndOrOfICmpsWithPow2AndWithZero(FoldingBuilder builder, CmpInst lhs, CmpInst rhs, bool isAnd, SimplifyQuery q)
	{
		var lhs;
		var rhs;
		var pred = SameSignPredicate(isAnd ? CmpPredicate.INE : CmpPredicate.IEQ);
		// Make sure we have right compares for our op.
		if ((lhs.mPredicate != pred) || (rhs.mPredicate != pred))
			return null;

		// Make it so we can match LHS against the (icmp eq/ne X, 0) just for
		// simplicity.
		if (Match(rhs.GetOperand(1), m_Zero()))
			Swap!(lhs, rhs);

		Value pow2 = null;
		Value op = null;
		// Match the desired pattern:
		// LHS: (icmp eq/ne X, 0)
		// RHS: (icmp eq/ne X, Pow2OrZero)
		// Skip if Pow2OrZero is 1. Either way it gets folded to (icmp ugt X, 1) but
		// this form ends up slightly less canonical.
		// We could potentially be more sophisticated than requiring LHS/RHS
		// be one-use. We don't create additional instructions if only one
		// of them is one-use. So cases where one is one-use and the other
		// is two-use might be profitable.
		if ((!Match(lhs, m_OneUse(m_ICmp(ref pred, m_Value(ref op), m_Zero())))) ||
			(!Match(rhs, m_OneUse(m_c_ICmp(ref pred, m_Specific(op), m_Value(ref pow2))))) || Match(pow2, m_One()) ||
			!ValueTracking.IsKnownToBeAPowerOfTwo(pow2, q.mLayout, true, q.mAssumptions, q.mContext, q.mTree))
			return null;

		let and = builder.CreateAnd(op, pow2);
		return builder.CreateICmp(pred, and, op);
	}

	/// General pattern:
	///   X & Y
	///
	/// Where Y is checking that all the high bits (covered by a mask 4294967168)
	/// are uniform, i.e.  %arg & 4294967168  can be either  4294967168  or  0
	/// Pattern can be one of:
	///   %t = add        i32 %arg,    128
	///   %r = icmp   ult i32 %t,      256
	/// Or
	///   %t0 = shl       i32 %arg,    24
	///   %t1 = ashr      i32 %t0,     24
	///   %r  = icmp  eq  i32 %t1,     %arg
	/// Or
	///   %t0 = trunc     i32 %arg  to i8
	///   %t1 = sext      i8  %t0   to i32
	///   %r  = icmp  eq  i32 %t1,     %arg
	/// This pattern is a signed truncation check.
	///
	/// And X is checking that some bit in that same mask is zero.
	/// I.e. can be one of:
	///   %r = icmp sgt i32   %arg,    -1
	/// Or
	///   %t = and      i32   %arg,    2147483648
	///   %r = icmp eq  i32   %t,      0
	///
	/// Since we are checking that all the bits in that mask are the same,
	/// and a particular bit is zero, what we are really checking is that all the
	/// masked bits are zero.
	/// So this should be transformed to:
	///   %r = icmp ult i32 %arg, 128
	static Value FoldSignedTruncationCheck(CmpInst iCmp0, CmpInst iCmp1, Instruction cxtI, FoldingBuilder builder)
	{
		// Match  icmp ult (add %arg, C01), C1   (C1 == C01 << 1; powers of two)
		bool TryToMatchSignedTruncationCheck(CmpInst iCmp, ref Value x, ref APInt signBitMask)
		{
			APInt i01 = default;
			APInt i1 = default;
			// powers of two; I1 == I01 << 1
			if (!(Match(iCmp, m_SpecificICmp(SameSignPredicate(.IULT), m_Add(m_Value(ref x), m_Power2(ref i01)), m_Power2(ref i1))) && i1.UGt(i01) &&
				(i01.Shl(1) == i1)))
				return false;
			// Which bit is the new sign bit as per the 'signed truncation' pattern?
			signBitMask = i01;
			return true;
		}

		// One icmp needs to be 'signed truncation check'.
		// We need to match this first, else we will mismatch commutative cases.
		Value x1 = null;
		APInt highestBit = default;
		CmpInst otherICmp = null;
		if (TryToMatchSignedTruncationCheck(iCmp1, ref x1, ref highestBit))
			otherICmp = iCmp0;
		else if (TryToMatchSignedTruncationCheck(iCmp0, ref x1, ref highestBit))
			otherICmp = iCmp1;
		else
			return null;

		// Try to match/decompose into:  icmp eq (X & Mask), 0
		bool TryToDecompose(CmpInst iCmp, ref Value x, ref APInt unsetBitsMask)
		{
			let pred = SameSignPredicate(iCmp.mPredicate);
			// Can it be decomposed into  icmp eq (X & Mask), 0  ?
			DecomposedBitTest? res = CmpInstAnalysis.DecomposeBitTestICmp(iCmp.GetOperand(0), iCmp.GetOperand(1), pred, false, false, true);
			if (res.HasValue && (res.Value.mPred == .IEQ))
			{
				x = res.Value.mX;
				unsetBitsMask = res.Value.mMask;
				return true;
			}

			return false;
		}

		// And the other icmp needs to be decomposable into a bit test.
		Value x0 = null;
		APInt unsetBitsMask = default;
		if (!TryToDecompose(otherICmp, ref x0, ref unsetBitsMask))
			return null;

		// Are they working on the same value?
		Value x = null;
		if (x1 == x0)
		{
			// Ok as is.
			x = x1;
		}
		else if (Match(x0, m_Trunc(m_Specific(x1))))
		{
			unsetBitsMask = unsetBitsMask.ZExt(x1.mType.ScalarSizeInBits);
			x = x1;
		}
		else
			return null;

		// So which bits should be uniform as per the 'signed truncation check'?
		// (all the bits starting with (i.e. including) HighestBit)
		let signBitsMask = ~(highestBit - APInt(highestBit.Width, 1));

		// UnsetBitsMask must have some common bits with SignBitsMask,
		if (!unsetBitsMask.Intersects(signBitsMask))
			return null;

		// Does UnsetBitsMask contain any bits outside of SignBitsMask?
		if (!unsetBitsMask.IsSubsetOf(signBitsMask))
		{
			let otherHighestBit = (~unsetBitsMask) + APInt((~unsetBitsMask).Width, 1);
			if (!otherHighestBit.IsPowerOf2)
				return null;
			highestBit = APInt.UMin(highestBit, otherHighestBit);
		}

		// Else, if it does not, then all is ok as-is.
		// %r = icmp ult %X, SignBit
		return builder.CreateICmpULT(x, ConstantInt.Get(x.mType, highestBit), scope $"{cxtI.Name}.simplified");
	}

	/// Fold (icmp eq ctpop(X) 1) | (icmp eq X 0) into (icmp ult ctpop(X) 2) and
	/// fold (icmp ne ctpop(X) 1) & (icmp ne X 0) into (icmp ugt ctpop(X) 1).
	/// Also used for logical and/or, must be poison safe if range attributes are
	/// dropped.
	static Value FoldIsPowerOf2OrZero(CmpInst cmp0, CmpInst cmp1, bool isAnd, FoldingBuilder builder, InstCombiner ic)
	{
		SameSignPredicate pred0 = .();
		SameSignPredicate pred1 = .();
		Value x = null;
		if ((!Match(cmp0, m_ICmp(ref pred0, m_Intrinsic(.Ctpop, m_Value(ref x)), m_SpecificInt(1)))) ||
			(!Match(cmp1, m_ICmp(ref pred1, m_Specific(x), m_ZeroInt()))))
			return null;

		let ctPop = (Instruction)cmp0.GetOperand(0);
		if (isAnd && (pred0 == CmpPredicate.INE) && (pred1 == CmpPredicate.INE))
		{
			// Drop range attributes and re-infer them in the next iteration.
			ctPop.DropPoisonGeneratingAnnotations();
			ic.AddToWorklist(ctPop);
			return builder.CreateICmpUGT(ctPop, ConstantInt.Get(ctPop.mType, 1));
		}
		if (!isAnd && (pred0 == CmpPredicate.IEQ) && (pred1 == CmpPredicate.IEQ))
		{
			// Drop range attributes and re-infer them in the next iteration.
			ctPop.DropPoisonGeneratingAnnotations();
			ic.AddToWorklist(ctPop);
			return builder.CreateICmpULT(ctPop, ConstantInt.Get(ctPop.mType, 2));
		}

		return null;
	}

	/// Reduce a pair of compares that check if a value has exactly 1 bit set.
	/// Also used for logical and/or, must be poison safe if range attributes are
	/// dropped.
	static Value FoldIsPowerOf2(CmpInst cmp0, CmpInst cmp1, bool joinedByAnd, FoldingBuilder builder, InstCombiner ic)
	{
		var cmp0;
		var cmp1;
		// Handle 'and' / 'or' commutation: make the equality check the first operand.
		if (joinedByAnd && (cmp1.mPredicate == .INE))
			Swap!(cmp0, cmp1);
		else if (!joinedByAnd && (cmp1.mPredicate == .IEQ))
			Swap!(cmp0, cmp1);

		// (X != 0) && (ctpop(X) u< 2) --> ctpop(X) == 1
		Value x = null;
		if (joinedByAnd && Match(cmp0, m_SpecificICmp(SameSignPredicate(.INE), m_Value(ref x), m_ZeroInt())) &&
			Match(cmp1, m_SpecificICmp(SameSignPredicate(.IULT), m_Intrinsic(.Ctpop, m_Specific(x)), m_SpecificInt(2))))
		{
			let ctPop = (Instruction)cmp1.GetOperand(0);
			// Drop range attributes and re-infer them in the next iteration.
			ctPop.DropPoisonGeneratingAnnotations();
			ic.AddToWorklist(ctPop);
			return builder.CreateICmpEQ(ctPop, ConstantInt.Get(ctPop.mType, 1));
		}
		// (X == 0) || (ctpop(X) u> 1) --> ctpop(X) != 1
		if (!joinedByAnd && Match(cmp0, m_SpecificICmp(SameSignPredicate(.IEQ), m_Value(ref x), m_ZeroInt())) &&
			Match(cmp1, m_SpecificICmp(SameSignPredicate(.IUGT), m_Intrinsic(.Ctpop, m_Specific(x)), m_SpecificInt(1))))
		{
			let ctPop = (Instruction)cmp1.GetOperand(0);
			// Drop range attributes and re-infer them in the next iteration.
			ctPop.DropPoisonGeneratingAnnotations();
			ic.AddToWorklist(ctPop);
			return builder.CreateICmpNE(ctPop, ConstantInt.Get(ctPop.mType, 1));
		}
		return null;
	}

	/// Try to fold (icmp(A & B) == 0) & (icmp(A & D) != E) into (icmp A u< D) iff
	/// B is a contiguous set of ones starting from the most significant bit
	/// (negative power of 2), D and E are equal, and D is a contiguous set of ones
	/// starting at the most significant zero bit in B. Parameter B supports masking
	/// using undef/poison in either scalar or vector values.
	static Value FoldNegativePower2AndShiftedMask(Value a, Value b, Value d, Value e, CmpPredicate predL, CmpPredicate predR, FoldingBuilder builder)
	{
		if ((predL != .IEQ) || (predR != .INE))
			return null;

		if (!Match(b, m_NegatedPower2()) || !Match(d, m_ShiftedMask()) || !Match(e, m_ShiftedMask()))
			return null;

		// Test scalar arguments for conversion. B has been validated earlier to be a
		// negative power of two and thus is guaranteed to have one or more contiguous
		// ones starting from the MSB followed by zero or more contiguous zeros. D has
		// been validated earlier to be a shifted set of one or more contiguous ones.
		// In order to match, B leading ones and D leading zeros should be equal. The
		// predicate that B be a negative power of 2 prevents the condition of there
		// ever being zero leading ones. Thus 0 == 0 cannot occur. The predicate that
		// D always be a shifted mask prevents the condition of D equaling 0. This
		// prevents matching the condition where B contains the maximum number of
		// leading one bits (-1) and D contains the maximum number of leading zero
		// bits (0).
		bool IsReducible(Value b, Value d, Value e)
		{
			APInt bCst = default;
			APInt dCst = default;
			APInt eCst = default;
			return Match(b, m_APIntAllowPoison(ref bCst)) && Match(d, m_APInt(ref dCst)) && Match(e, m_APInt(ref eCst)) && (dCst == eCst) &&
				((b is PoisonValue) || (bCst.CountLeadingOnes() == dCst.CountLeadingZeros()));
		}

		// Test vector type arguments for conversion.
		if (let bvTy = b.mType.AsVector)
		{
			let bfvTy = bvTy.AsFixedVector;
			let bConst = b as Constant;
			let dConst = d as Constant;
			let eConst = e as Constant;

			if ((bfvTy == null) || (bConst == null) || (dConst == null) || (eConst == null))
				return null;

			for (int i = 0; i != ((int)bfvTy.NumElements); i++)
			{
				let bElt = bConst.GetAggregateElement(i);
				let dElt = dConst.GetAggregateElement(i);
				let eElt = eConst.GetAggregateElement(i);

				if ((bElt == null) || (dElt == null) || (eElt == null))
					return null;
				if (!IsReducible(bElt, dElt, eElt))
					return null;
			}
		}
		else
		{
			// Test scalar type arguments for conversion.
			if (!IsReducible(b, d, e))
				return null;
		}
		return builder.CreateICmp(.IULT, a, d);
	}

	/// Try to fold ((icmp X u< P) & (icmp(X & M) != M)) or ((icmp X s> -1) &
	/// (icmp(X & M) != M)) into (icmp X u< M). Where P is a power of 2, M < P, and
	/// M is a contiguous shifted mask starting at the right most significant zero
	/// bit in P. SGT is supported as when P is the largest representable power of
	/// 2, an earlier optimization converts the expression into (icmp X s> -1).
	/// Parameter P supports masking using undef/poison in either scalar or vector
	/// values.
	static Value FoldPowerOf2AndShiftedMask(CmpInst cmp0, CmpInst cmp1, bool joinedByAnd, FoldingBuilder builder)
	{
		if (!joinedByAnd)
			return null;
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		Value e = null;
		CmpPredicate cmpPred0 = default;
		CmpPredicate cmpPred1 = default;
		// Assuming P is a 2^n, getMaskedTypeForICmpPair will normalize (icmp X u<
		// 2^n) into (icmp (X & ~(2^n-1)) == 0) and (icmp X s> -1) into (icmp (X &
		// SignMask) == 0).
		let maskPair = GetMaskedTypeForICmpPair(ref a, ref b, ref c, ref d, ref e, cmp0, cmp1, ref cmpPred0, ref cmpPred1);
		if (!maskPair.HasValue)
			return null;

		int compareBMask = MaskedICmpType.BMaskNotMixed | MaskedICmpType.BMaskNotAllOnes;
		int cmpMask0 = maskPair.Value.0;
		int cmpMask1 = maskPair.Value.1;
		if (((cmpMask0 & MaskedICmpType.MaskAllZeros) != 0) && (cmpMask1 == compareBMask))
		{
			if (let v = FoldNegativePower2AndShiftedMask(a, b, d, e, cmpPred0, cmpPred1, builder))
				return v;
		}
		else if ((cmpMask0 == compareBMask) && ((cmpMask1 & MaskedICmpType.MaskAllZeros) != 0))
		{
			if (let v = FoldNegativePower2AndShiftedMask(a, d, b, c, cmpPred1, cmpPred0, builder))
				return v;
		}
		return null;
	}

	/// Commuted variants are assumed to be handled by calling this function again
	/// with the parameters swapped.
	static Value FoldUnsignedUnderflowCheck(CmpInst zeroICmp, CmpInst unsignedICmp, bool isAnd, SimplifyQuery q, FoldingBuilder builder)
	{
		Value zeroCmpOp = null;
		SameSignPredicate eqPred = .();
		if ((!Match(zeroICmp, m_ICmp(ref eqPred, m_Value(ref zeroCmpOp), m_Zero()))) || !eqPred.IsEquality)
			return null;

		SameSignPredicate unsignedPred = .();

		Value a = null;
		Value b = null;
		if (Match(unsignedICmp, m_c_ICmp(ref unsignedPred, m_Specific(zeroCmpOp), m_Value(ref a))) &&
			Match(zeroCmpOp, m_c_Add(m_Specific(a), m_Value(ref b))) && (zeroICmp.HasOneUse || unsignedICmp.HasOneUse))
		{
			bool GetKnownNonZeroAndOther(ref Value nonZero, ref Value other)
			{
				if (!ValueTracking.IsKnownNonZero(nonZero, q))
					Swap!(nonZero, other);
				return ValueTracking.IsKnownNonZero(nonZero, q);
			}

			// Given  ZeroCmpOp = (A + B)
			//   ZeroCmpOp <  A && ZeroCmpOp != 0  -->  (0-X) <  Y  iff
			//   ZeroCmpOp >= A || ZeroCmpOp == 0  -->  (0-X) >= Y  iff
			//     with X being the value (A/B) that is known to be non-zero,
			//     and Y being remaining value.
			if ((unsignedPred == CmpPredicate.IULT) && (eqPred == CmpPredicate.INE) && isAnd && GetKnownNonZeroAndOther(ref b, ref a))
				return builder.CreateICmpULT(builder.CreateNeg(b), a);
			if ((unsignedPred == CmpPredicate.IUGE) && (eqPred == CmpPredicate.IEQ) && !isAnd && GetKnownNonZeroAndOther(ref b, ref a))
				return builder.CreateICmpUGE(builder.CreateNeg(b), a);
		}

		return null;
	}

	struct IntPart
	{
		public Value mFrom;
		public int mStartBit;
		public int mNumBits;

		public this(Value from, int startBit, int numBits)
		{
			mFrom = from;
			mStartBit = startBit;
			mNumBits = numBits;
		}
	}

	/// Match an extraction of bits from an integer.
	static IntPart? MatchIntPart(Value v)
	{
		Value x = null;
		if (!Match(v, m_OneUse(m_Trunc(m_Value(ref x)))))
			return null;

		int numOriginalBits = x.mType.ScalarSizeInBits;
		int numExtractedBits = v.mType.ScalarSizeInBits;
		Value y = null;
		APInt shift = default;
		// For a trunc(lshr Y, Shift) pattern, make sure we're only extracting bits
		// from Y, not any shifted-in zeroes.
		if (Match(x, m_OneUse(m_LShr(m_Value(ref y), m_APInt(ref shift)))) && shift.ULe((uint64)(numOriginalBits - numExtractedBits)))
			return .(y, (int)shift.ZExtValue, numExtractedBits);
		return .(x, 0, numExtractedBits);
	}

	/// Materialize an extraction of bits from an integer in IR.
	static Value ExtractIntPart(IntPart p, FoldingBuilder builder)
	{
		var v = p.mFrom;
		if (p.mStartBit != 0)
			v = builder.CreateLShr(v, (uint64)p.mStartBit);
		let truncTy = v.mType.WithNewBitWidth(p.mNumBits);
		if (truncTy != v.mType)
			v = builder.CreateTrunc(v, truncTy);
		return v;
	}

	/// Reduce logic-of-compares with equality to a constant by substituting a
	/// common operand with the constant. Callers are expected to call this with
	/// Cmp0/Cmp1 switched to handle logic op commutativity.
	static Value FoldAndOrOfICmpsWithConstEq(CmpInst cmp0, CmpInst cmp1, bool isAnd, bool isLogical, FoldingBuilder builder, SimplifyQuery q,
		Instruction inst)
	{
		// Match an equality compare with a non-poison constant as Cmp0.
		// Also, give up if the compare can be constant-folded to avoid looping.
		SameSignPredicate pred0 = .();
		Value x = null;
		Constant c = null;
		if ((!Match(cmp0, m_ICmp(ref pred0, m_Value(ref x), m_Constant(ref c)))) || !IsGuaranteedNotToBeUndefOrPoison(c) || (x is Constant))
			return null;
		if ((isAnd && (pred0 != CmpPredicate.IEQ)) || (!isAnd && (pred0 != CmpPredicate.INE)))
			return null;

		// The other compare must include a common operand (X). Canonicalize the
		// common operand as operand 1 (Pred1 is swapped if the common operand was
		// operand 0).
		Value y = null;
		SameSignPredicate pred1 = .();
		if (!Match(cmp1, m_c_ICmp(ref pred1, m_Value(ref y), m_Specific(x))))
			return null;

		// Replace variable with constant value equivalence to remove a variable use:
		// (X == C) && (Y Pred1 X) --> (X == C) && (Y Pred1 C)
		// (X != C) || (Y Pred1 X) --> (X != C) || (Y Pred1 C)
		// Can think of the 'or' substitution with the 'and' bool equivalent:
		// A || B --> A || (!A && B)
		var substituteCmp = InstructionSimplify.SimplifyICmpInst(pred1, y, c, q);
		if (substituteCmp == null)
		{
			// If we need to create a new instruction, require that the old compare can
			// be removed.
			if (!cmp1.HasOneUse)
				return null;
			substituteCmp = builder.CreateICmp(pred1, y, c);
		}
		if (isLogical)
		{
			let mdFrom = (false && IsSelectInst(inst)) ? null : inst;
			return isAnd ? builder.CreateLogicalAnd(cmp0, substituteCmp, "", mdFrom) : builder.CreateLogicalOr(cmp0, substituteCmp, "", mdFrom);
		}
		return builder.CreateBinOp(isAnd ? Opcode.And : Opcode.Or, cmp0, substituteCmp);
	}

	/// Ignore all operations which only change the sign of a value, returning the
	/// underlying magnitude value.
	static Value StripSignOnlyFPOps(Value val)
	{
		var val;
		Match(val, m_FNeg(m_Value(ref val)));
		Match(val, m_FAbs(m_Value(ref val)));
		Match(val, m_CopySign(m_Value(ref val), m_Value()));
		return val;
	}

	/// Matches canonical form of isnan, fcmp ord x, 0
	static bool MatchIsNotNaN(CmpPredicate p, Value lhs, Value rhs)
	{
		return (p == .ORD) && Match(rhs, m_AnyZeroFP());
	}

	/// Matches fcmp u__ x, +/-inf
	static bool MatchUnorderedInfCompare(CmpPredicate p, Value lhs, Value rhs)
	{
		return p.IsUnordered && Match(rhs, m_Inf());
	}

	/// and (fcmp ord x, 0), (fcmp u* x, inf) -> fcmp o* x, inf
	///
	/// Clang emits this pattern for doing an isfinite check in __builtin_isnormal.
	static Value MatchIsFiniteTest(FoldingBuilder builder, CmpInst lhs, CmpInst rhs)
	{
		let lhs0 = lhs.GetOperand(0);
		let lhs1 = lhs.GetOperand(1);
		let rhs0 = rhs.GetOperand(0);
		let rhs1 = rhs.GetOperand(1);
		CmpPredicate predL = lhs.mPredicate;
		CmpPredicate predR = rhs.mPredicate;

		if (!MatchIsNotNaN(predL, lhs0, lhs1) || !MatchUnorderedInfCompare(predR, rhs0, rhs1))
			return null;

		return builder.CreateFCmpFMF(predR.Ordered, rhs0, rhs1, FMFSource.Intersect(lhs, rhs));
	}

	/// Match an fcmp against a special value that performs a test possible by
	/// llvm.is.fpclass.
	static bool MatchIsFPClassLikeFCmp(Value op, ref Value classVal, ref uint64 classMask)
	{
		let fCmp = AsFCmpInst(op);
		if ((fCmp == null) || !fCmp.HasOneUse)
			return false;

		let (value, classes) = ValueTracking.FcmpToClassTest(fCmp.mPredicate, fCmp.mParent.mFunc, fCmp.GetOperand(0), fCmp.GetOperand(1));
		classVal = value;
		classMask = (uint64)(uint32)classes;
		return classVal != null;
	}

	/// This a limited reassociation for a special case (see above) where we are
	/// checking if two values are either both NAN (unordered) or not-NAN (ordered).
	/// This could be handled more generally in '-reassociation', but it seems like
	/// an unlikely pattern for a large number of logic ops and fcmps.
	static Instruction ReassociateFCmps(Instruction bo, FoldingBuilder builder)
	{
		Opcode opcode = bo.mOpcode;

		// There are 4 commuted variants of the pattern. Canonicalize operands of this
		// logic op so an fcmp is operand 0 and a matching logic op is operand 1.
		var op0 = bo.GetOperand(0);
		var op1 = bo.GetOperand(1);
		Value x = null;
		if (Match(op1, m_FCmp(m_Value(), m_AnyZeroFP())))
			Swap!(op0, op1);

		// Match inner binop and the predicate for combining 2 NAN checks into 1.
		Value bo10 = null;
		Value bo11 = null;
		CmpPredicate nanPred = (opcode == .And) ? CmpPredicate.ORD : CmpPredicate.UNO;
		if ((!Match(op0, m_SpecificFCmp(SameSignPredicate(nanPred), m_Value(ref x), m_AnyZeroFP()))) ||
			(!Match(op1, m_BinOp(opcode, m_Value(ref bo10), m_Value(ref bo11)))))
			return null;

		// The inner logic op must have a matching fcmp operand.
		Value y = null;
		if ((!Match(bo10, m_SpecificFCmp(SameSignPredicate(nanPred), m_Value(ref y), m_AnyZeroFP()))) || (x.mType != y.mType))
			Swap!(bo10, bo11);

		if ((!Match(bo10, m_SpecificFCmp(SameSignPredicate(nanPred), m_Value(ref y), m_AnyZeroFP()))) || (x.mType != y.mType))
			return null;

		// and (fcmp ord X, 0), (and (fcmp ord Y, 0), Z) --> and (fcmp ord X, Y), Z
		// or  (fcmp uno X, 0), (or  (fcmp uno Y, 0), Z) --> or  (fcmp uno X, Y), Z
		// Intersect FMF from the 2 source fcmps.
		let newFCmp = builder.CreateFCmpFMF(nanPred, x, y, FMFSource.Intersect(op0, bo10));
		return Instruction.CreateBinary(opcode, newFCmp, bo11);
	}

	/// Match variations of De Morgan's Laws:
	/// (~A & ~B) == (~(A | B))
	/// (~A | ~B) == (~(A & B))
	static Instruction MatchDeMorgansLaws(Instruction inst, InstCombiner ic)
	{
		Opcode opcode = inst.mOpcode;

		// Flip the logic operation.
		Opcode flippedOpcode = (opcode == .And) ? Opcode.Or : Opcode.And;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value a = null;
		Value b = null;
		if (Match(op0, m_OneUse(m_Not(m_Value(ref a)))) && Match(op1, m_OneUse(m_Not(m_Value(ref b)))) && !ic.IsFreeToInvert(a, a.HasOneUse) &&
			!ic.IsFreeToInvert(b, b.HasOneUse))
		{
			let andOr = ic.mBuilder.CreateBinOp(flippedOpcode, a, b, scope $"{inst.Name}.demorgan");
			return Instruction.CreateNot(andOr);
		}

		// The 'not' ops may require reassociation.
		// (A & ~B) & ~C --> A & ~(B | C)
		// (~B & A) & ~C --> A & ~(B | C)
		// (A | ~B) | ~C --> A | ~(B & C)
		// (~B | A) | ~C --> A | ~(B & C)
		Value c = null;
		if (Match(op0, m_OneUse(m_c_BinOp(opcode, m_Value(ref a), m_Not(m_Value(ref b))))) && Match(op1, m_Not(m_Value(ref c))))
		{
			let flippedBO = ic.mBuilder.CreateBinOp(flippedOpcode, b, c);
			return Instruction.CreateBinary(opcode, a, ic.mBuilder.CreateNot(flippedBO));
		}

		return null;
	}

	/// Fold {and,or,xor} (cast X), C.
	static Instruction FoldLogicCastConstant(Instruction logic, Instruction cast, InstCombiner ic)
	{
		let c = logic.GetOperand(1) as Constant;
		if (c == null)
			return null;

		Opcode logicOpc = logic.mOpcode;
		let destTy = logic.mType;
		let srcTy = cast.GetOperand(0).mType;

		// Move the logic operation ahead of a zext or sext if the constant is
		// unchanged in the smaller source type. Performing the logic in a smaller
		// type may provide more information to later folds, and the smaller logic
		// instruction may be cheaper (particularly in the case of vectors).
		Value x = null;
		let dl = ic.DataLayout;
		if (Match(cast, m_OneUse(m_ZExt(m_Value(ref x)))))
		{
			PreservedCastFlags flags = .();
			if (let truncC = ConstantFolding.GetLosslessUnsignedTrunc(c, srcTy, dl, &flags))
			{
				// LogicOpc (zext X), C --> zext (LogicOpc X, C)
				let newOp = ic.mBuilder.CreateBinOp(logicOpc, x, truncC);
				let zExt = Instruction.CreateCast(.ZExt, newOp, destTy);
				zExt.SetNonNeg(flags.mNNeg);
				zExt.AndIRFlags(cast);
				return zExt;
			}
		}

		if (Match(cast, m_OneUse(m_SExtLike(m_Value(ref x)))))
		{
			if (let truncC = ConstantFolding.GetLosslessSignedTrunc(c, srcTy, dl))
			{
				// LogicOpc (sext X), C --> sext (LogicOpc X, C)
				let newOp = ic.mBuilder.CreateBinOp(logicOpc, x, truncC);
				return Instruction.CreateCast(.SExt, newOp, destTy);
			}
		}

		return null;
	}

	static Instruction FoldAndToXor(Instruction inst, FoldingBuilder builder)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value a = null;
		Value b = null;

		// Operand complexity canonicalization guarantees that the 'or' is Op0.
		// (A | B) & ~(A & B) --> A ^ B
		// (A | B) & ~(B & A) --> A ^ B
		if (Match(inst, m_BinOp(m_Or(m_Value(ref a), m_Value(ref b)), m_Not(m_c_And(m_Deferred(ref a), m_Deferred(ref b))))))
			return Instruction.CreateXor(a, b);

		// (A | ~B) & (~A | B) --> ~(A ^ B)
		// (A | ~B) & (B | ~A) --> ~(A ^ B)
		// (~B | A) & (~A | B) --> ~(A ^ B)
		// (~B | A) & (B | ~A) --> ~(A ^ B)
		if (op0.HasOneUse || op1.HasOneUse)
		{
			if (Match(inst, m_BinOp(m_c_Or(m_Value(ref a), m_Not(m_Value(ref b))), m_c_Or(m_Not(m_Deferred(ref a)), m_Deferred(ref b)))))
				return Instruction.CreateNot(builder.CreateXor(a, b));
		}

		return null;
	}

	static Instruction FoldOrToXor(Instruction inst, FoldingBuilder builder)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value a = null;
		Value b = null;

		// Operand complexity canonicalization guarantees that the 'and' is Op0.
		// (A & B) | ~(A | B) --> ~(A ^ B)
		// (A & B) | ~(B | A) --> ~(A ^ B)
		if (op0.HasOneUse || op1.HasOneUse)
		{
			if (Match(op0, m_And(m_Value(ref a), m_Value(ref b))) && Match(op1, m_Not(m_c_Or(m_Specific(a), m_Specific(b)))))
				return Instruction.CreateNot(builder.CreateXor(a, b));
		}

		// Operand complexity canonicalization guarantees that the 'xor' is Op0.
		// (A ^ B) | ~(A | B) --> ~(A & B)
		// (A ^ B) | ~(B | A) --> ~(A & B)
		if (op0.HasOneUse || op1.HasOneUse)
		{
			if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(op1, m_Not(m_c_Or(m_Specific(a), m_Specific(b)))))
				return Instruction.CreateNot(builder.CreateAnd(a, b));
		}

		// (A & ~B) | (~A & B) --> A ^ B
		// (A & ~B) | (B & ~A) --> A ^ B
		// (~B & A) | (~A & B) --> A ^ B
		// (~B & A) | (B & ~A) --> A ^ B
		if (Match(op0, m_c_And(m_Value(ref a), m_Not(m_Value(ref b)))) && Match(op1, m_c_And(m_Not(m_Specific(a)), m_Specific(b))))
			return Instruction.CreateXor(a, b);

		return null;
	}

	/// Return true if a constant shift amount is always less than the specified
	/// bit-width. If not, the shift could create poison in the narrower type.
	static bool CanNarrowShiftAmt(Constant c, int bitWidth)
	{
		var threshold = APInt(c.mType.ScalarSizeInBits, (uint64)bitWidth);
		return Match(c, m_SpecificInt_ICMP(CmpPredicate.IULT, threshold));
	}

	/// Try folding relatively complex patterns for both And and Or operations
	/// with all And and Or swapped.
	static Instruction FoldComplexAndOrPatterns(Instruction inst, FoldingBuilder builder)
	{
		Opcode opcode = inst.mOpcode;

		// Flip the logic operation.
		Opcode flippedOpcode = (opcode == .And) ? Opcode.Or : Opcode.And;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value a = null;
		Value b = null;
		Value c = null;
		Value x = null;
		Value y = null;
		Value dummy = null;

		// Match following expressions:
		// (~(A | B) & C)
		// (~(A & B) | C)
		// Captures X = ~(A | B) or ~(A & B)
		bool MatchNotOrAnd<A, B, C>(Value op, A mA, B mB, C mC, ref Value x, bool countUses) where A : IPattern where B : IPattern where C : IPattern
		{
			if (countUses && !op.HasOneUse)
				return false;

			if (Match(op, m_c_BinOp(flippedOpcode, m_Value(ref x, m_Not(m_c_BinOp(opcode, mA, mB))), mC)))
				return !countUses || x.HasOneUse;

			return false;
		}

		// (~(A | B) & C) | ... --> ...
		// (~(A & B) | C) & ... --> ...
		// TODO: One use checks are conservative. We just need to check that a total
		//       number of multiple used values does not exceed reduction
		//       in operations.
		if (MatchNotOrAnd(op0, m_Value(ref a), m_Value(ref b), m_Value(ref c), ref x, false))
		{
			// (~(A | B) & C) | (~(A | C) & B) --> (B ^ C) & ~A
			// (~(A & B) | C) & (~(A & C) | B) --> ~((B ^ C) & A)
			if (MatchNotOrAnd(op1, m_Specific(a), m_Specific(c), m_Specific(b), ref dummy, true))
			{
				let xor = builder.CreateXor(b, c);
				return (opcode == .Or) ? Instruction.CreateAnd(xor, builder.CreateNot(a)) : Instruction.CreateNot(builder.CreateAnd(xor, a));
			}

			// (~(A | B) & C) | (~(B | C) & A) --> (A ^ C) & ~B
			// (~(A & B) | C) & (~(B & C) | A) --> ~((A ^ C) & B)
			if (MatchNotOrAnd(op1, m_Specific(b), m_Specific(c), m_Specific(a), ref dummy, true))
			{
				let xor = builder.CreateXor(a, c);
				return (opcode == .Or) ? Instruction.CreateAnd(xor, builder.CreateNot(b)) : Instruction.CreateNot(builder.CreateAnd(xor, b));
			}

			// (~(A | B) & C) | ~(A | C) --> ~((B & C) | A)
			// (~(A & B) | C) & ~(A & C) --> ~((B | C) & A)
			if (Match(op1, m_OneUse(m_Not(m_OneUse(m_c_BinOp(opcode, m_Specific(a), m_Specific(c)))))))
				return Instruction.CreateNot(builder.CreateBinOp(opcode, builder.CreateBinOp(flippedOpcode, b, c), a));

			// (~(A | B) & C) | ~(B | C) --> ~((A & C) | B)
			// (~(A & B) | C) & ~(B & C) --> ~((A | C) & B)
			if (Match(op1, m_OneUse(m_Not(m_OneUse(m_c_BinOp(opcode, m_Specific(b), m_Specific(c)))))))
				return Instruction.CreateNot(builder.CreateBinOp(opcode, builder.CreateBinOp(flippedOpcode, a, c), b));

			// (~(A | B) & C) | ~(C | (A ^ B)) --> ~((A | B) & (C | (A ^ B)))
			// Note, the pattern with swapped and/or is not handled because the
			// result is more undefined than a source:
			// (~(A & B) | C) & ~(C & (A ^ B)) --> (A ^ B ^ C) | ~(A | C) is invalid.
			if ((opcode == .Or) && op0.HasOneUse &&
				Match(op1, m_OneUse(m_Not(m_Value(ref y, m_c_BinOp(opcode, m_Specific(c), m_c_Xor(m_Specific(a), m_Specific(b))))))))
			{
				// X = ~(A | B)
				// Y = (C | (A ^ B)
				let or = ((Instruction)x).GetOperand(0);
				return Instruction.CreateNot(builder.CreateAnd(or, y));
			}
		}

		// (~A & B & C) | ... --> ...
		// (~A | B | C) | ... --> ...
		// TODO: One use checks are conservative. We just need to check that a total
		//       number of multiple used values does not exceed reduction
		//       in operations.
		if (Match(op0, m_OneUse(m_c_BinOp(flippedOpcode, m_BinOp(flippedOpcode, m_Value(ref b), m_Value(ref c)),
			m_Value(ref x, m_Not(m_Value(ref a)))))) ||
			Match(op0, m_OneUse(m_c_BinOp(flippedOpcode, m_c_BinOp(flippedOpcode, m_Value(ref c), m_Value(ref x, m_Not(m_Value(ref a)))),
			m_Value(ref b)))))
		{
			// X = ~A
			// (~A & B & C) | ~(A | B | C) --> ~(A | (B ^ C))
			// (~A | B | C) & ~(A & B & C) --> (~A | (B ^ C))
			if (Match(op1, m_OneUse(m_Not(m_c_BinOp(opcode, m_c_BinOp(opcode, m_Specific(a), m_Specific(b)), m_Specific(c))))) ||
				Match(op1, m_OneUse(m_Not(m_c_BinOp(opcode, m_c_BinOp(opcode, m_Specific(b), m_Specific(c)), m_Specific(a))))) ||
				Match(op1, m_OneUse(m_Not(m_c_BinOp(opcode, m_c_BinOp(opcode, m_Specific(a), m_Specific(c)), m_Specific(b))))))
			{
				let xor = builder.CreateXor(b, c);
				return (opcode == .Or) ? Instruction.CreateNot(builder.CreateOr(xor, a)) : Instruction.CreateOr(xor, x);
			}

			// (~A & B & C) | ~(A | B) --> (C | ~B) & ~A
			// (~A | B | C) & ~(A & B) --> (C & ~B) | ~A
			if (Match(op1, m_OneUse(m_Not(m_OneUse(m_c_BinOp(opcode, m_Specific(a), m_Specific(b)))))))
				return Instruction.CreateBinary(flippedOpcode, builder.CreateBinOp(opcode, c, builder.CreateNot(b)), x);

			// (~A & B & C) | ~(A | C) --> (B | ~C) & ~A
			// (~A | B | C) & ~(A & C) --> (B & ~C) | ~A
			if (Match(op1, m_OneUse(m_Not(m_OneUse(m_c_BinOp(opcode, m_Specific(a), m_Specific(c)))))))
				return Instruction.CreateBinary(flippedOpcode, builder.CreateBinOp(opcode, b, builder.CreateNot(c)), x);
		}

		return null;
	}

	/// Try to reassociate a pair of binops so that values with one use only are
	/// part of the same instruction. This may enable folds that are limited with
	/// multi-use restrictions and makes it more likely to match other patterns that
	/// are looking for a common operand.
	static Instruction ReassociateForUses(Instruction bo, FoldingBuilder builder)
	{
		Opcode opcode = bo.mOpcode;
		Value x = null;
		Value y = null;
		Value z = null;
		if (Match(bo, m_c_BinOp(opcode, m_OneUse(m_BinOp(opcode, m_Value(ref x), m_Value(ref y))), m_OneUse(m_Value(ref z)))))
		{
			if ((!(x is Constant)) && (!(y is Constant)) && (!(z is Constant)))
			{
				// (X op Y) op Z --> (Y op Z) op X
				if (!x.HasOneUse)
				{
					let yz = builder.CreateBinOp(opcode, y, z);
					return Instruction.CreateBinary(opcode, yz, x);
				}
				// (X op Y) op Z --> (X op Z) op Y
				if (!y.HasOneUse)
				{
					let xz = builder.CreateBinOp(opcode, x, z);
					return Instruction.CreateBinary(opcode, xz, y);
				}
			}
		}

		return null;
	}

	// Match
	// (X + C2) | C
	// (X + C2) ^ C
	// (X + C2) & C
	// and convert to do the bitwise logic first:
	// (X | C) + C2
	// (X ^ C) + C2
	// (X & C) + C2
	// iff bits affected by logic op are lower than last bit affected by math op
	static Instruction CanonicalizeLogicFirst(Instruction inst, FoldingBuilder builder)
	{
		let ty = inst.mType;
		Opcode opC = inst.mOpcode;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value x = null;
		APInt c = default;
		APInt c2 = default;

		if (!(Match(op0, m_OneUse(m_Add(m_Value(ref x), m_APInt(ref c2)))) && Match(op1, m_APInt(ref c))))
			return null;

		int width = ty.ScalarSizeInBits;
		int lastOneMath = width - c2.CountTrailingZeros();

		switch (opC)
		{
		case .And:
			if (c.CountLeadingOnes() < lastOneMath)
				return null;
		case .Xor, .Or:
			if (c.CountLeadingZeros() < lastOneMath)
				return null;
		default:
			Runtime.FatalError("Unexpected BinaryOp!");
		}

		let newBinOp = builder.CreateBinOp(opC, x, ConstantInt.Get(ty, c));
		return Instruction.CreateWithCopiedFlags(.Add, newBinOp, ConstantInt.Get(ty, c2), op0);
	}

	// Fold and/or/xor with two equal intrinsic IDs:
	// bitwise(fshl (A, B, ShAmt), fshl(C, D, ShAmt))
	// -> fshl(bitwise(A, C), bitwise(B, D), ShAmt)
	// bitwise(fshr (A, B, ShAmt), fshr(C, D, ShAmt))
	// -> fshr(bitwise(A, C), bitwise(B, D), ShAmt)
	// bitwise(bswap(A), bswap(B)) -> bswap(bitwise(A, B))
	// bitwise(bswap(A), C) -> bswap(bitwise(A, bswap(C)))
	// bitwise(bitreverse(A), bitreverse(B)) -> bitreverse(bitwise(A, B))
	// bitwise(bitreverse(A), C) -> bitreverse(bitwise(A, bitreverse(C)))
	static Instruction FoldBitwiseLogicWithIntrinsics(Instruction inst, FoldingBuilder builder)
	{
		if (!inst.GetOperand(0).HasOneUse)
			return null;
		let x = AsIntrinsicInst(inst.GetOperand(0));
		if (x == null)
			return null;

		let y = AsIntrinsicInst(inst.GetOperand(1));
		if ((y != null) && (!y.HasOneUse || (x.IntrinsicID != y.IntrinsicID)))
			return null;

		IntrinsicID iid = x.IntrinsicID;
		APInt rhsc = default;
		// Try to match constant RHS.
		if ((y == null) && ((!((iid == .Bswap) || (iid == .Bitreverse))) || !Match(inst.GetOperand(1), m_APInt(ref rhsc))))
			return null;

		switch (iid)
		{
		case .Fshl, .Fshr:
			if (x.GetOperand(2) != y.GetOperand(2))
				return null;
			let newOp0 = builder.CreateBinOp(inst.mOpcode, x.GetOperand(0), y.GetOperand(0));
			let newOp1 = builder.CreateBinOp(inst.mOpcode, x.GetOperand(1), y.GetOperand(1));
			let f = Intrinsic.Get(iid).Declare(inst.Module, params scope IRType[](inst.mType));
			return CallBase.Create(f, scope Value[](newOp0, newOp1, x.GetOperand(2)));
		case .Bswap, .Bitreverse:
			let newOp0 = builder.CreateBinOp(inst.mOpcode, x.GetOperand(0), (y != null) ? y.GetOperand(0) :
				ConstantInt.Get(inst.mType, (iid == .Bswap) ? rhsc.ByteSwap() : rhsc.ReverseBits()));
			let f = Intrinsic.Get(iid).Declare(inst.Module, params scope IRType[](inst.mType));
			return CallBase.Create(f, scope Value[](newOp0));
		default:
			return null;
		}
	}

	// Try to simplify V by replacing occurrences of Op with RepOp, but only look
	// through bitwise operations. In particular, for X | Y we try to replace Y with
	// 0 inside X and for X & Y we try to replace Y with -1 inside X.
	// Return the simplified result of X if successful, and nullptr otherwise.
	// If SimplifyOnly is true, no new instructions will be created.
	static Value SimplifyAndOrWithOpReplaced(Value v, Value op, Value repOp, bool simplifyOnly, InstCombiner ic, int depth = 0)
	{
		var simplifyOnly;
		if (op == repOp)
			return null;

		if (v == op)
			return repOp;

		let inst = AsBinaryOperator(v);
		if ((inst == null) || !inst.IsBitwiseLogicOp || (depth >= 3))
			return null;

		if (!inst.HasOneUse)
			simplifyOnly = true;

		var newOp0 = SimplifyAndOrWithOpReplaced(inst.GetOperand(0), op, repOp, simplifyOnly, ic, depth + 1);
		var newOp1 = SimplifyAndOrWithOpReplaced(inst.GetOperand(1), op, repOp, simplifyOnly, ic, depth + 1);
		if ((newOp0 == null) && (newOp1 == null))
			return null;

		if (newOp0 == null)
			newOp0 = inst.GetOperand(0);
		if (newOp1 == null)
			newOp1 = inst.GetOperand(1);

		if (let res = InstructionSimplify.SimplifyBinOp(inst.mOpcode, newOp0, newOp1, ic.SimplifyQuery.GetWithInstruction(inst)))
			return res;

		if (simplifyOnly)
			return null;
		return ic.mBuilder.CreateBinOp(inst.mOpcode, newOp0, newOp1);
	}

	/// Match UB-safe variants of the funnel shift intrinsic.
	static Instruction MatchFunnelShift(Instruction or, InstCombiner ic)
	{
		let fShiftArgs = scope List<Value>();
		if (let iid = ic.ConvertOrOfShiftsToFunnelShift(or, fShiftArgs))
		{
			let f = Intrinsic.Get(iid).Declare(or.Module, params scope IRType[](or.mType));
			return CallBase.Create(f, fShiftArgs);
		}

		return null;
	}

	/// Attempt to combine or(zext(x),shl(zext(y),bw/2) concat packing patterns.
	static Value MatchOrConcat(Instruction or, FoldingBuilder builder)
	{
		var op0 = or.GetOperand(0);
		var op1 = or.GetOperand(1);
		let ty = or.mType;

		int width = ty.ScalarSizeInBits;
		if ((width & 1) != 0)
			return null;
		int halfWidth = width / 2;

		// Canonicalize zext (lower half) to LHS.
		if (!IsZExtInst(op0))
			Swap!(op0, op1);

		// Find lower/upper half.
		Value lowerSrc = null;
		Value shlVal = null;
		Value upperSrc = null;
		APInt c = default;
		if ((!Match(op0, m_OneUse(m_ZExt(m_Value(ref lowerSrc))))) || (!Match(op1, m_OneUse(m_Shl(m_Value(ref shlVal), m_APInt(ref c))))) ||
			(!Match(shlVal, m_OneUse(m_ZExt(m_Value(ref upperSrc))))))
			return null;
		if (!c.IsValue((uint64)halfWidth) || (lowerSrc.mType != upperSrc.mType) || (lowerSrc.mType.ScalarSizeInBits != halfWidth))
			return null;

		CallBase ConcatIntrinsicCalls(IntrinsicID id, Value lo, Value hi)
		{
			let newLower = builder.CreateZExt(lo, ty);
			var newUpper = builder.CreateZExt(hi, ty);
			newUpper = builder.CreateShl(newUpper, (uint64)halfWidth);
			let binOp = builder.CreateOr(newLower, newUpper);
			return builder.CreateIntrinsic(id, scope IRType[](ty), scope Value[](binOp));
		}

		// BSWAP: Push the concat down, swapping the lower/upper sources.
		// concat(bswap(x),bswap(y)) -> bswap(concat(x,y))
		Value lowerBSwap = null;
		Value upperBSwap = null;
		if (Match(lowerSrc, m_BSwap(m_Value(ref lowerBSwap))) && Match(upperSrc, m_BSwap(m_Value(ref upperBSwap))))
			return ConcatIntrinsicCalls(IntrinsicID.Bswap, upperBSwap, lowerBSwap);

		// BITREVERSE: Push the concat down, swapping the lower/upper sources.
		// concat(bitreverse(x),bitreverse(y)) -> bitreverse(concat(x,y))
		Value lowerBRev = null;
		Value upperBRev = null;
		if (Match(lowerSrc, m_BitReverse(m_Value(ref lowerBRev))) && Match(upperSrc, m_BitReverse(m_Value(ref upperBRev))))
			return ConcatIntrinsicCalls(IntrinsicID.Bitreverse, upperBRev, lowerBRev);

		// iX ext split: extending or(zext(x),shl(zext(y),bw/2) pattern
		// to consume sext/ashr:
		// or(zext(sext(x)),shl(zext(sext(ashr(x,xbw-1))),bw/2)
		// or(zext(x),shl(zext(ashr(x,xbw-1)),bw/2)
		Value x = null;
		if (Match(lowerSrc, m_SExtOrSelf(m_Value(ref x))) &&
			Match(upperSrc, m_SExtOrSelf(m_AShr(m_Specific(x), m_SpecificInt((uint64)(x.mType.ScalarSizeInBits - 1))))))
			return builder.CreateSExt(x, ty);

		return null;
	}

	/// If all elements of two constant vectors are 0/-1 and inverses, return true.
	static bool AreInverseVectorBitmasks(Constant c1, Constant c2)
	{
		int numElts = (int)c1.mType.NumElements;
		for (int i = 0; i != numElts; i++)
		{
			let eltC1 = c1.GetAggregateElement(i);
			let eltC2 = c2.GetAggregateElement(i);
			if ((eltC1 == null) || (eltC2 == null))
				return false;

			// One element must be all ones, and the other must be all zeros.
			if (!((Match(eltC1, m_Zero()) && Match(eltC2, m_AllOnes())) || (Match(eltC2, m_Zero()) && Match(eltC1, m_AllOnes()))))
				return false;
		}
		return true;
	}

	// (icmp eq X, C) | (icmp ult Other, (X - C)) -> (icmp ule Other, (X - (C + 1)))
	// (icmp ne X, C) & (icmp uge Other, (X - C)) -> (icmp ugt Other, (X - (C + 1)))
	static Value FoldAndOrOfICmpEqConstantAndICmp(CmpInst lhs, CmpInst rhs, bool isAnd, bool isLogical, FoldingBuilder builder)
	{
		var lhs0 = lhs.GetOperand(0);
		let rhs0 = rhs.GetOperand(0);
		let rhs1 = rhs.GetOperand(1);

		CmpPredicate lPred = isAnd ? lhs.mPredicate.Inverse : lhs.mPredicate;
		CmpPredicate rPred = isAnd ? rhs.mPredicate.Inverse : rhs.mPredicate;

		APInt cInt = default;
		if ((lPred != .IEQ) || !Match(lhs.GetOperand(1), m_APIntAllowPoison(ref cInt)) || !lhs0.mType.IsIntOrIntVector ||
			(!(lhs.HasOneUse || rhs.HasOneUse)))
			return null;

		bool MatchRHSOp(Value rhsOp)
		{
			return Match(rhsOp, m_Add(m_Specific(lhs0), m_SpecificIntAllowPoison(-cInt))) || (cInt.IsZero && (rhsOp == lhs0));
		}

		Value other = null;
		if ((rPred == .IULT) && MatchRHSOp(rhs1))
			other = rhs0;
		else if ((rPred == .IUGT) && MatchRHSOp(rhs0))
			other = rhs1;
		else
			return null;

		if (isLogical)
			other = builder.CreateFreeze(other);

		return builder.CreateICmp(isAnd ? CmpPredicate.IULT :
			CmpPredicate.IUGE, builder.CreateSub(lhs0, ConstantInt.Get(lhs0.mType, cInt + APInt(cInt.Width, 1))), other);
	}

	static Value FoldOrOfInversions(Instruction inst, FoldingBuilder builder)
	{
		Value cmp1 = null;
		Value cmp2 = null;
		Value cmp3 = null;
		Value cmp4 = null;
		if ((!Match(inst.GetOperand(0), m_And(m_Value(ref cmp1), m_Value(ref cmp2)))) ||
			(!Match(inst.GetOperand(1), m_And(m_Value(ref cmp3), m_Value(ref cmp4)))))
			return null;

		// Check if any two pairs of the and operations are inversions of each other.
		if (ValueTracking.IsKnownInversion(cmp1, cmp3) && ValueTracking.IsKnownInversion(cmp2, cmp4))
			return builder.CreateXor(cmp1, cmp4);
		if (ValueTracking.IsKnownInversion(cmp1, cmp4) && ValueTracking.IsKnownInversion(cmp2, cmp3))
			return builder.CreateXor(cmp1, cmp3);

		return null;
	}

	/// Match V as "shufflevector -> bitcast" or "extractelement -> zext -> shl"
	/// patterns, which extract vector elements and pack them in the same relative
	/// positions.
	///
	/// Vec is the underlying vector being extracted from.
	/// Mask is a bitmask identifying which packed elements are obtained from the
	/// vector.
	/// VecOffset is the vector element corresponding to index 0 of the
	/// mask.
	static bool MatchSubIntegerPackFromVector(Value v, ref Value vec, ref int64 vecOffset, BitVector mask, DataLayout dl)
	{
		// First try to match extractelement -> zext -> shl
		uint64 vecIdx = 0;
		uint64 shlAmt = 0;
		if (Match(v, m_ShlOrSelf(m_ZExtOrSelf(m_ExtractElt(m_Value(ref vec), m_ConstantInt(ref vecIdx))), ref shlAmt)))
		{
			let vecTy = vec.mType.AsFixedVector;
			if (vecTy == null)
				return false;
			let eltTy = vecTy.ElementType.AsInteger;
			if (eltTy == null)
				return false;

			int eltBitWidth = eltTy.BitWidth;
			int targetBitWidth = v.mType.BitWidth;
			if (((targetBitWidth % eltBitWidth) != 0) || ((shlAmt % ((uint64)eltBitWidth)) != 0))
				return false;
			int targetEltWidth = targetBitWidth / eltBitWidth;
			int shlEltAmt = (int)(shlAmt / ((uint64)eltBitWidth));

			int maskIdx = (!dl.mBigEndian) ? shlEltAmt : (targetEltWidth - shlEltAmt) - 1;

			vecOffset = ((int64)vecIdx) - ((int64)maskIdx);
			mask.Resize(targetEltWidth);
			mask.Set(maskIdx);
			return true;
		}

		// Now try to match a bitcasted subvector.
		Instruction srcVecI = null;
		if (!Match(v, m_BitCast(m_Instruction(ref srcVecI))))
			return false;

		let srcTy = srcVecI.mType.AsFixedVector;
		if (srcTy == null)
			return false;

		mask.Resize((int)srcTy.NumElements);

		// First check for a subvector obtained from a shufflevector.
		if (srcVecI is ShuffleVectorInst)
		{
			Constant constVec = null;
			Span<int32> shuffleMask = default;
			if (!Match(srcVecI, m_Shuffle(m_Value(ref vec), m_Constant(ref constVec), m_Mask(ref shuffleMask))))
				return false;

			let vecTy = vec.mType.AsFixedVector;
			if (vecTy == null)
				return false;

			int numVecElts = (int)vecTy.NumElements;
			bool foundVecOffset = false;
			for (int idx = 0; idx < shuffleMask.Length; idx++)
			{
				if (shuffleMask[idx] == ShuffleVectorInst.cPoison)
					return false;
				int shuffleIdx = shuffleMask[idx];
				if (shuffleIdx >= numVecElts)
				{
					int constIdx = shuffleIdx - numVecElts;
					let constElt = constVec.GetAggregateElement(constIdx) as ConstantInt;
					if ((constElt == null) || !constElt.IsNullValue)
						return false;
					continue;
				}

				if (foundVecOffset)
				{
					if ((vecOffset + idx) != shuffleIdx)
						return false;
				}
				else
				{
					if (shuffleIdx < idx)
						return false;
					vecOffset = shuffleIdx - idx;
					foundVecOffset = true;
				}
				mask.Set(idx);
			}
			return foundVecOffset;
		}

		// Check for a subvector obtained as an (insertelement V, 0, idx)
		uint64 insertIdx = 0;
		if (!Match(srcVecI, m_InsertElt(m_Value(ref vec), m_Zero(), m_ConstantInt(ref insertIdx))))
			return false;

		let vecTy = vec.mType.AsFixedVector;
		if (vecTy == null)
			return false;
		vecOffset = 0;
		bool alreadyInsertedMaskedElt = mask.Test((int)insertIdx);
		mask.SetAll();
		if (!alreadyInsertedMaskedElt)
			mask.Reset((int)insertIdx);
		return true;
	}

	/// Try to fold the join of two scalar integers whose contents are packed
	/// elements of the same vector.
	static Instruction FoldIntegerPackFromVector(Instruction inst, FoldingBuilder builder, DataLayout dl)
	{
		Value lhsVec = null;
		Value rhsVec = null;
		int64 lhsVecOffset = 0;
		int64 rhsVecOffset = 0;
		let mask = scope BitVector();
		if (!MatchSubIntegerPackFromVector(inst.GetOperand(0), ref lhsVec, ref lhsVecOffset, mask, dl))
			return null;
		if (!MatchSubIntegerPackFromVector(inst.GetOperand(1), ref rhsVec, ref rhsVecOffset, mask, dl))
			return null;
		if ((lhsVec != rhsVec) || (lhsVecOffset != rhsVecOffset))
			return null;

		// Convert into shufflevector -> bitcast;
		int zeroVecIdx = (int)lhsVec.mType.NumElements;
		let shuffleMask = scope List<int32>()..AddRepeated(mask.Count, (int32)zeroVecIdx);
		for (int idx < mask.Count)
		{
			if (mask[idx])
				shuffleMask[idx] = (int32)(lhsVecOffset + idx);
		}

		let maskedVec = builder.CreateShuffleVector(lhsVec, Constant.NullValue(lhsVec.mType), shuffleMask, scope $"{inst.Name}.v");
		return Instruction.CreateCast(.BitCast, maskedVec, inst.mType);
	}

	/// Match V as "lshr -> mask -> zext -> shl".
	///
	/// Int is the underlying integer being extracted from.
	/// Mask is a bitmask identifying which bits of the integer are being
	/// extracted. Offset identifies which bit of the result V corresponds to
	/// the least significant bit of Int
	static bool MatchZExtedSubInteger(Value v, ref Value int_, ref APInt mask, ref uint64 offset, ref bool isShlNUW, ref bool isShlNSW)
	{
		Value shlOp0 = null;
		uint64 shlAmt = 0;
		if (!Match(v, m_OneUse(m_Shl(m_Value(ref shlOp0), m_ConstantInt(ref shlAmt)))))
			return false;

		isShlNUW = ((Instruction)v).HasNoUnsignedWrap;
		isShlNSW = ((Instruction)v).HasNoSignedWrap;

		Value zExtOp0 = null;
		if (!Match(shlOp0, m_OneUse(m_ZExt(m_Value(ref zExtOp0)))))
			return false;

		Value maskedOp0 = null;
		APInt shiftedMaskConst = default;
		if (!Match(zExtOp0, m_CombineOr(m_OneUse(m_And(m_Value(ref maskedOp0), m_APInt(ref shiftedMaskConst))), m_Value(ref maskedOp0))))
			return false;

		uint64 lShrAmt = 0;
		if (!Match(maskedOp0, m_CombineOr(m_OneUse(m_LShr(m_Value(ref int_), m_ConstantInt(ref lShrAmt))), m_Value(ref int_))))
			return false;

		if (lShrAmt > shlAmt)
			return false;
		offset = shlAmt - lShrAmt;

		mask = !shiftedMaskConst.IsNone ? shiftedMaskConst.Shl((int)lShrAmt) :
			APInt.BitsSet(int_.mType.ScalarSizeInBits, (int)lShrAmt, int_.mType.ScalarSizeInBits);

		return true;
	}

	/// Try to fold the join of two scalar integers whose bits are unpacked and
	/// zexted from the same source integer.
	static Value FoldIntegerRepackThroughZExt(Value lhs, Value rhs, FoldingBuilder builder)
	{
		Value lhsInt = null;
		Value rhsInt = null;
		APInt lhsMask = default;
		APInt rhsMask = default;
		uint64 lhsOffset = 0;
		uint64 rhsOffset = 0;
		bool isLhsShlNUW = false;
		bool isLhsShlNSW = false;
		bool isRhsShlNUW = false;
		bool isRhsShlNSW = false;
		if (!MatchZExtedSubInteger(lhs, ref lhsInt, ref lhsMask, ref lhsOffset, ref isLhsShlNUW, ref isLhsShlNSW))
			return null;
		if (!MatchZExtedSubInteger(rhs, ref rhsInt, ref rhsMask, ref rhsOffset, ref isRhsShlNUW, ref isRhsShlNSW))
			return null;
		if ((lhsInt != rhsInt) || (lhsOffset != rhsOffset))
			return null;

		let mask = lhsMask | rhsMask;

		let destTy = lhs.mType;
		let res = builder.CreateShl(builder.CreateZExt(builder.CreateAnd(lhsInt, mask, scope $"{lhsInt.Name}.mask"), destTy,
			scope $"{lhsInt.Name}.zext"), ConstantInt.Get(destTy, lhsOffset), "", isLhsShlNUW && isRhsShlNUW, isLhsShlNSW && isRhsShlNSW);
		res.TakeName(lhs);
		return res;
	}

	// A decomposition of ((X & Mask) * Factor). The NUW / NSW bools
	// track these properities for preservation. Note that we can decompose
	// equivalent select form of this expression (e.g. (!(X & Mask) ? 0 : Mask *
	// Factor))
	struct DecomposedBitMaskMul
	{
		public Value mX;
		public APInt mFactor;
		public APInt mMask;
		public bool mNUW;
		public bool mNSW;

		public this(Value x, APInt factor, APInt mask, bool nuw, bool nsw)
		{
			mX = x;
			mFactor = factor;
			mMask = mask;
			mNUW = nuw;
			mNSW = nsw;
		}

		public bool IsCombineableWith(DecomposedBitMaskMul other)
		{
			return (mX == other.mX) && !mMask.Intersects(other.mMask) && (mFactor == other.mFactor);
		}
	}

	static DecomposedBitMaskMul? MatchBitmaskMul(Value v)
	{
		let op = v as Instruction;
		if (op == null)
			return null;

		// Decompose (A & N) * C) into BitMaskMul
		Value original = null;
		APInt mask = default;
		APInt mulConst = default;
		if (Match(op, m_Mul(m_And(m_Value(ref original), m_APInt(ref mask)), m_APInt(ref mulConst))))
		{
			if (mulConst.IsZero || mask.IsZero)
				return null;

			return .(original, mulConst, mask, op.HasNoUnsignedWrap, op.HasNoSignedWrap);
		}

		Value cond = null;
		APInt eqZero = default;
		APInt neZero = default;

		// Decompose ((A & N) ? 0 : N * C) into BitMaskMul
		if (Match(op, m_Select(m_Value(ref cond), m_APInt(ref eqZero), m_APInt(ref neZero))))
		{
			DecomposedBitTest? iCmpDecompose = CmpInstAnalysis.DecomposeBitTest(cond, true, false, true);
			if (!iCmpDecompose.HasValue)
				return null;

			if (iCmpDecompose.Value.mPred == .INE)
				Swap!(eqZero, neZero);

			if (!eqZero.IsZero || neZero.IsZero)
				return null;

			if (!iCmpDecompose.Value.mMask.IsPowerOf2 || iCmpDecompose.Value.mMask.IsZero || (neZero.Width != iCmpDecompose.Value.mMask.Width))
				return null;

			if (!neZero.URem(iCmpDecompose.Value.mMask).IsZero)
				return null;

			return .(iCmpDecompose.Value.mX, neZero.UDiv(iCmpDecompose.Value.mMask), iCmpDecompose.Value.mMask, false, false);
		}

		return null;
	}

	/// (A & N) * C + (A & M) * C -> (A & (N + M)) & C
	/// This also accepts the equivalent select form of (A & N) * C
	/// expressions i.e. !(A & N) ? 0 : N * C)
	static Value FoldBitmaskMul(Value op0, Value op1, FoldingBuilder builder)
	{
		DecomposedBitMaskMul? decomp1 = MatchBitmaskMul(op1);
		if (!decomp1.HasValue)
			return null;

		DecomposedBitMaskMul? decomp0 = MatchBitmaskMul(op0);
		if (!decomp0.HasValue)
			return null;

		if (decomp0.Value.IsCombineableWith(decomp1.Value))
		{
			let newAnd = builder.CreateAnd(decomp0.Value.mX, ConstantInt.Get(decomp0.Value.mX.mType, decomp0.Value.mMask + decomp1.Value.mMask));

			return builder.CreateMul(newAnd, ConstantInt.Get(newAnd.mType, decomp1.Value.mFactor), "", decomp0.Value.mNUW &&
				decomp1.Value.mNUW, decomp0.Value.mNSW && decomp1.Value.mNSW);
		}

		return null;
	}

	/// Fold Res, Overflow = (umul.with.overflow x c1); (or Overflow (ugt Res c2))
	/// --> (ugt x (c2/c1)). This code checks whether a multiplication of two
	/// unsigned numbers (one is a constant) is mathematically greater than a
	/// second constant.
	static Value FoldOrUnsignedUMulOverflowICmp(Instruction inst, FoldingBuilder builder, DataLayout dl)
	{
		Value wov = null;
		Value x = null;
		APInt c1 = default;
		APInt c2 = default;
		if (Match(inst, m_c_Or(m_ExtractValue(m_Value(ref wov, m_Intrinsic(.UmulWithOverflow, m_Value(ref x), m_APInt(ref c1)))),
			m_OneUse(m_SpecificCmp(SameSignPredicate(.IUGT), m_ExtractValue(m_Deferred(ref wov)), m_APInt(ref c2))))) && !c1.IsZero)
		{
			let newC = ConstantInt.Get(x.mType, c2.UDiv(c1));
			return builder.CreateICmp(.IUGT, x, newC);
		}
		return null;
	}

	/// Fold select(X >s 0, 0, -X) | smax(X, 0) --> abs(X)
	///      select(X <s 0, -X, 0) | smax(X, 0) --> abs(X)
	static Value FoldOrOfSelectSmaxToAbs(Instruction inst, FoldingBuilder builder)
	{
		Value x = null;
		Value sel = null;
		if (Match(inst, m_c_Or(m_Value(ref sel), m_OneUse(m_SMax(m_Value(ref x), m_ZeroInt())))))
		{
			var negX = m_Neg(m_Specific(x));
			if (Match(sel, m_Select(m_SpecificICmp(SameSignPredicate(.ISGT), m_Specific(x), m_ZeroInt()), m_ZeroInt(), negX)) ||
				Match(sel, m_Select(m_SpecificICmp(SameSignPredicate(.ISLT), m_Specific(x), m_ZeroInt()), negX, m_ZeroInt())))
				return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, x, builder.mContext.GetBool(false));
		}
		return null;
	}

	/// A ^ B can be specified using other logic ops in a variety of patterns. We
	/// can fold these early and efficiently by morphing an existing instruction.
	static Instruction FoldXorToXor(Instruction inst, FoldingBuilder builder)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value a = null;
		Value b = null;

		// There are 4 commuted variants for each of the basic patterns.
		// (A & B) ^ (A | B) -> A ^ B
		// (A & B) ^ (B | A) -> A ^ B
		// (A | B) ^ (A & B) -> A ^ B
		// (A | B) ^ (B & A) -> A ^ B
		if (Match(inst, m_c_Xor(m_And(m_Value(ref a), m_Value(ref b)), m_c_Or(m_Deferred(ref a), m_Deferred(ref b)))))
			return Instruction.CreateXor(a, b);

		// (A | ~B) ^ (~A | B) -> A ^ B
		// (~B | A) ^ (~A | B) -> A ^ B
		// (~A | B) ^ (A | ~B) -> A ^ B
		// (B | ~A) ^ (A | ~B) -> A ^ B
		if (Match(inst, m_Xor(m_c_Or(m_Value(ref a), m_Not(m_Value(ref b))), m_c_Or(m_Not(m_Deferred(ref a)), m_Deferred(ref b)))))
			return Instruction.CreateXor(a, b);

		// (A & ~B) ^ (~A & B) -> A ^ B
		// (~B & A) ^ (~A & B) -> A ^ B
		// (~A & B) ^ (A & ~B) -> A ^ B
		// (B & ~A) ^ (A & ~B) -> A ^ B
		if (Match(inst, m_Xor(m_c_And(m_Value(ref a), m_Not(m_Value(ref b))), m_c_And(m_Not(m_Deferred(ref a)), m_Deferred(ref b)))))
			return Instruction.CreateXor(a, b);

		// For the remaining cases we need to get rid of one of the operands.
		if (!op0.HasOneUse && !op1.HasOneUse)
			return null;

		// (A | B) ^ ~(A & B) -> ~(A ^ B)
		// (A | B) ^ ~(B & A) -> ~(A ^ B)
		// (A & B) ^ ~(A | B) -> ~(A ^ B)
		// (A & B) ^ ~(B | A) -> ~(A ^ B)
		// Complexity sorting ensures the not will be on the right side.
		if ((Match(op0, m_Or(m_Value(ref a), m_Value(ref b))) && Match(op1, m_Not(m_c_And(m_Specific(a), m_Specific(b))))) ||
			(Match(op0, m_And(m_Value(ref a), m_Value(ref b))) && Match(op1, m_Not(m_c_Or(m_Specific(a), m_Specific(b))))))
			return Instruction.CreateNot(builder.CreateXor(a, b));

		return null;
	}

	/// If we have a masked merge, in the canonical form of:
	/// (assuming that A only has one use.)
	///   |        A  |  |B|
	///   ((x ^ y) & M) ^ y
	///    |  D  |
	/// * If M is inverted:
	///      |  D  |
	///     ((x ^ y) & ~M) ^ y
	///   We can canonicalize by swapping the final xor operand
	///   to eliminate the 'not' of the mask.
	///     ((x ^ y) & M) ^ x
	/// * If M is a constant, and D has one use, we transform to 'and' / 'or' ops
	///   because that shortens the dependency chain and improves analysis:
	///     (x & M) | (y & ~M)
	static Instruction VisitMaskedMerge(Instruction inst, FoldingBuilder builder)
	{
		Value b = null;
		Value x = null;
		Value d = null;
		Value m = null;
		if (!Match(inst, m_c_Xor(m_Value(ref b), m_OneUse(m_c_And(m_Value(ref d, m_c_Xor(m_Deferred(ref b), m_Value(ref x))), m_Value(ref m))))))
			return null;

		Value notM = null;
		if (Match(m, m_Not(m_Value(ref notM))))
		{
			// De-invert the mask and swap the value in B part.
			let newA = builder.CreateAnd(d, notM);
			return Instruction.CreateXor(newA, x);
		}

		Constant c = null;
		if (d.HasOneUse && Match(m, m_Constant(ref c)))
		{
			// Propagating undef is unsafe. Clamp undef elements to -1.
			let eltTy = c.mType.ScalarType;
			c = Constant.ReplaceUndefsWith(c, Constant.AllOnesValue(eltTy));
			// Unfold.
			let lhs = builder.CreateAnd(x, c);
			let notC = builder.CreateNot(c);
			let rhs = builder.CreateAnd(b, notC);
			return Instruction.CreateOr(lhs, rhs);
		}

		return null;
	}

	static Instruction FoldNotXor(Instruction inst, FoldingBuilder builder)
	{
		Value x = null;
		Value y = null;
		// FIXME: one-use check is not needed in general, but currently we are unable
		// to fold 'not' into 'icmp', if that 'icmp' has multiple uses. (D35182)
		if (!Match(inst, m_Not(m_OneUse(m_Xor(m_Value(ref x), m_Value(ref y))))))
			return null;

		bool HasCommonOperand(Value a, Value b, Value c, Value d)
		{
			return (a == c) || (a == d) || (b == c) || (b == d);
		}

		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		// Canonicalize ~((A & B) ^ (A | ?)) -> (A & B) | ~(A | ?)
		// 4 commuted variants
		if (Match(x, m_And(m_Value(ref a), m_Value(ref b))) && Match(y, m_Or(m_Value(ref c), m_Value(ref d))) && HasCommonOperand(a, b, c, d))
		{
			let notY = builder.CreateNot(y);
			return Instruction.CreateOr(x, notY);
		}

		// Canonicalize ~((A | ?) ^ (A & B)) -> (A & B) | ~(A | ?)
		// 4 commuted variants
		if (Match(y, m_And(m_Value(ref a), m_Value(ref b))) && Match(x, m_Or(m_Value(ref c), m_Value(ref d))) && HasCommonOperand(a, b, c, d))
		{
			let notX = builder.CreateNot(x);
			return Instruction.CreateOr(y, notX);
		}

		return null;
	}

	/// Canonicalize a shifty way to code absolute value to the more common pattern
	/// that uses negation and select.
	static Instruction CanonicalizeAbs(Instruction xor, FoldingBuilder builder)
	{
		// There are 4 potential commuted variants. Move the 'ashr' candidate to Op1.
		// We're relying on the fact that we only do this transform when the shift has
		// exactly 2 uses and the add has exactly 1 use (otherwise, we might increase
		// instructions).
		var op0 = xor.GetOperand(0);
		var op1 = xor.GetOperand(1);
		if (op0.HasNUses(2))
			Swap!(op0, op1);

		let ty = xor.mType;
		Value a = null;
		APInt shAmt = default;
		if (Match(op1, m_AShr(m_Value(ref a), m_APInt(ref shAmt))) && op1.HasNUses(2) && shAmt.IsValue((uint64)(ty.ScalarSizeInBits - 1)) &&
			Match(op0, m_OneUse(m_c_Add(m_Specific(a), m_Specific(op1)))))
		{
			// Op1 = ashr i32 A, 31   ; smear the sign bit
			// xor (add A, Op1), Op1  ; add -1 and flip bits if negative
			// --> (A < 0) ? -A : A
			let isNeg = builder.CreateIsNeg(a);
			// Copy the nsw flags from the add to the negate.
			let add = (Instruction)op0;
			let negA = add.HasNoUnsignedWrap ? Constant.NullValue(a.mType) : builder.CreateNeg(a, "", add.HasNoSignedWrap);
			return Instruction.CreateSelect(isNeg, negA, a);
		}
		return null;
	}

	static bool CanFreelyInvert(InstCombiner ic, Value op, Instruction ignoredUser)
	{
		let inst = op as Instruction;
		return (inst != null) && ic.IsFreeToInvert(inst, true) && ic.CanFreelyInvertAllUsersOf(inst, ignoredUser);
	}

	static Value FreelyInvert(InstCombiner ic, Value op, Instruction ignoredUser)
	{
		let inst = (Instruction)op;
		ic.mBuilder.SetInsertPoint(inst.InsertionPointAfterDef);
		let notOp = ic.mBuilder.CreateNot(op, scope $"{op.Name}.not");
		op.ReplaceUsesWithIf(notOp, scope (u) => u.mUser != notOp);
		ic.FreelyInvertAllUsersOf(notOp, ignoredUser);
		return notOp;
	}

	/// Emit a computation of: (V >= Lo && V < Hi) if Inside is true, otherwise
	/// (V < Lo || V >= Hi). This method expects that Lo < Hi. IsSigned indicates
	/// whether to treat V, Lo, and Hi as signed or not.
	public Value InsertRangeTest(Value v, APInt lo, APInt hi, bool isSigned, bool inside)
	{
		let ty = v.mType;

		// V >= Min && V <  Hi --> V <  Hi
		// V <  Min || V >= Hi --> V >= Hi
		CmpPredicate pred = inside ? CmpPredicate.IULT : CmpPredicate.IUGE;
		if (isSigned ? lo.IsSignedMin : lo.IsZero)
		{
			pred = isSigned ? pred.Signed : pred;
			return mBuilder.CreateICmp(pred, v, ConstantInt.Get(ty, hi));
		}

		// V >= Lo && V <  Hi --> V - Lo u<  Hi - Lo
		// V <  Lo || V >= Hi --> V - Lo u>= Hi - Lo
		let vMinusLo = mBuilder.CreateSub(v, ConstantInt.Get(ty, lo), scope $"{v.Name}.off");
		let hiMinusLo = ConstantInt.Get(ty, hi - lo);
		return mBuilder.CreateICmp(pred, vMinusLo, hiMinusLo);
	}

	/// Try to fold a signed range checked with lower bound 0 to an unsigned icmp.
	/// Example: (icmp sge x, 0) & (icmp slt x, n) --> icmp ult x, n
	/// If Inverted is true then the check is for the inverted range, e.g.
	/// (icmp slt x, 0) | (icmp sgt x, n) --> icmp ugt x, n
	public Value SimplifyRangeCheck(CmpInst cmp0, CmpInst cmp1, bool inverted)
	{
		// Check the lower range comparison, e.g. x >= 0
		// InstCombine already ensured that if there is a constant it's on the RHS.
		let rangeStart = cmp0.GetOperand(1) as ConstantInt;
		if (rangeStart == null)
			return null;

		CmpPredicate pred0 = inverted ? cmp0.mPredicate.Inverse : cmp0.mPredicate;

		// Accept x > -1 or x >= 0 (after potentially inverting the predicate).
		if (!(((pred0 == .ISGT) && rangeStart.mValue.IsAllOnes) || ((pred0 == .ISGE) && rangeStart.mValue.IsZero)))
			return null;

		CmpPredicate pred1 = inverted ? cmp1.mPredicate.Inverse : cmp1.mPredicate;

		var input = cmp0.GetOperand(0);
		let cmp1Op0 = cmp1.GetOperand(0);
		let cmp1Op1 = cmp1.GetOperand(1);
		Value rangeEnd = null;
		if (Match(cmp1Op0, m_SExtOrSelf(m_Specific(input))))
		{
			// For the upper range compare we have: icmp x, n
			input = cmp1Op0;
			rangeEnd = cmp1Op1;
		}
		else if (Match(cmp1Op1, m_SExtOrSelf(m_Specific(input))))
		{
			// For the upper range compare we have: icmp n, x
			input = cmp1Op1;
			rangeEnd = cmp1Op0;
			pred1 = pred1.Swapped;
		}
		else
			return null;

		// Check the upper range comparison, e.g. x < n
		CmpPredicate newPred = default;
		switch (pred1)
		{
		case .ISLT:
			newPred = .IULT;
		case .ISLE:
			newPred = .IULE;
		default:
			return null;
		}

		// This simplification is only valid if the upper range is not negative.
		let known = ComputeKnownBits(rangeEnd, cmp1);
		if (!known.IsNonNegative)
			return null;

		if (inverted)
			newPred = newPred.Inverse;

		return mBuilder.CreateICmp(newPred, input, rangeEnd);
	}

	/// (icmp eq X0, Y0) & (icmp eq X1, Y1) -> icmp eq X01, Y01
	/// (icmp ne X0, Y0) | (icmp ne X1, Y1) -> icmp ne X01, Y01
	/// where X0, X1 and Y0, Y1 are adjacent parts extracted from an integer.
	public Value FoldEqOfParts(Value cmp0, Value cmp1, bool isAnd)
	{
		if (!cmp0.HasOneUse || !cmp1.HasOneUse)
			return null;

		CmpPredicate pred = isAnd ? CmpPredicate.IEQ : CmpPredicate.INE;
		IntPart? GetMatchPart(Value cmpV, int opNo)
		{
			Value x = null;
			Value y = null;
			// icmp ne (and x, 1), (and y, 1) <=> trunc (xor x, y) to i1
			// icmp eq (and x, 1), (and y, 1) <=> not (trunc (xor x, y) to i1)
			if ((pred == .INE) ? Match(cmpV, m_Trunc(m_Xor(m_Value(ref x), m_Value(ref y)))) :
				Match(cmpV, m_Not(m_Trunc(m_Xor(m_Value(ref x), m_Value(ref y))))))
				return .((opNo == 0) ? x : y, 0, 1);

			let cmp = AsICmpInst(cmpV);
			if (cmp == null)
				return null;

			if (pred == cmp.mPredicate)
				return MatchIntPart(cmp.GetOperand(opNo));

			APInt c = default;
			// (icmp eq (lshr x, C), (lshr y, C)) gets optimized to:
			// (icmp ult (xor x, y), 1 << C) so also look for that.
			if ((pred == .IEQ) && (cmp.mPredicate == .IULT))
			{
				if (!Match(cmp.GetOperand(1), m_Power2(ref c)) || (!Match(cmp.GetOperand(0), m_Xor(m_Value(), m_Value()))))
					return null;
			}
			else if ((pred == .INE) && (cmp.mPredicate == .IUGT))
			{
				// (icmp ne (lshr x, C), (lshr y, C)) gets optimized to:
				// (icmp ugt (xor x, y), (1 << C) - 1) so also look for that.
				if (!Match(cmp.GetOperand(1), m_LowBitMask(ref c)) || (!Match(cmp.GetOperand(0), m_Xor(m_Value(), m_Value()))))
					return null;
			}
			else
				return null;

			int from = (pred == .INE) ? c.PopCount() : c.CountTrailingZeros();
			let inst = (Instruction)cmp.GetOperand(0);
			return .(inst.GetOperand(opNo), from, c.Width - from);
		}

		IntPart? l0 = GetMatchPart(cmp0, 0);
		IntPart? r0 = GetMatchPart(cmp0, 1);
		IntPart? l1 = GetMatchPart(cmp1, 0);
		IntPart? r1 = GetMatchPart(cmp1, 1);
		if (!l0.HasValue || !r0.HasValue || !l1.HasValue || !r1.HasValue)
			return null;

		// Make sure the LHS/RHS compare a part of the same value, possibly after
		// an operand swap.
		if ((l0.Value.mFrom != l1.Value.mFrom) || (r0.Value.mFrom != r1.Value.mFrom))
		{
			if ((l0.Value.mFrom != r1.Value.mFrom) || (r0.Value.mFrom != l1.Value.mFrom))
				return null;
			Swap!(l1, r1);
		}

		// Make sure the extracted parts are adjacent, canonicalizing to L0/R0 being
		// the low part and L1/R1 being the high part.
		if (((l0.Value.mStartBit + l0.Value.mNumBits) != l1.Value.mStartBit) || ((r0.Value.mStartBit + r0.Value.mNumBits) != r1.Value.mStartBit))
		{
			if (((l1.Value.mStartBit + l1.Value.mNumBits) != l0.Value.mStartBit) || ((r1.Value.mStartBit + r1.Value.mNumBits) != r0.Value.mStartBit))
				return null;
			Swap!(l0, l1);
			Swap!(r0, r1);
		}

		// We can simplify to a comparison of these larger parts of the integers.
		IntPart l = .(l0.Value.mFrom, l0.Value.mStartBit, l0.Value.mNumBits + l1.Value.mNumBits);
		IntPart r = .(r0.Value.mFrom, r0.Value.mStartBit, r0.Value.mNumBits + r1.Value.mNumBits);
		let lValue = ExtractIntPart(l, mBuilder);
		let rValue = ExtractIntPart(r, mBuilder);
		return mBuilder.CreateICmp(pred, lValue, rValue);
	}

	/// Fold (icmp Pred1 V1, C1) & (icmp Pred2 V2, C2)
	/// or   (icmp Pred1 V1, C1) | (icmp Pred2 V2, C2)
	/// into a single comparison using range-based reasoning.
	/// NOTE: This is also used for logical and/or, must be poison-safe!
	public Value FoldAndOrOfICmpsUsingRanges(CmpInst iCmp1, CmpInst iCmp2, bool isAnd)
	{
		// Return (V, CR) for a range check idiom V in CR.
		bool MatchExactRangeCheck(CmpInst iCmp, out Value value, out ConstantRange range)
		{
			value = null;
			range = default;
			APInt c = default;
			if (!Match(iCmp.GetOperand(1), m_APInt(ref c)))
				return false;
			var lhs = iCmp.GetOperand(0);
			let pred = SameSignPredicate(iCmp.mPredicate);
			Value x = null;
			// Match (x & NegPow2) ==/!= C
			APInt mask = default;
			if (pred.IsEquality && Match(lhs, m_OneUse(m_And(m_Value(ref x), m_NegatedPower2(ref mask)))) &&
				(c.CountTrailingZeros() >= mask.CountTrailingZeros()))
			{
				var cr = ConstantRange(c, c - mask);
				if (pred == CmpPredicate.INE)
					cr = cr.Inverse();
				value = x;
				range = cr;
				return true;
			}
			var cr = ConstantRange.MakeExactICmpRegion(pred, c);
			// Match (add X, C1) pred C
			// TODO: investigate whether we should apply the one-use check on m_AddLike.
			APInt c1 = default;
			if (Match(lhs, m_AddLike(m_Value(ref x), m_APInt(ref c1))))
			{
				value = x;
				range = cr.Subtract(c1);
				return true;
			}
			value = lhs;
			range = cr;
			return true;
		}

		if (!MatchExactRangeCheck(iCmp1, let v1, var cr1))
			return null;
		if (!MatchExactRangeCheck(iCmp2, let v2, var cr2))
			return null;
		if (v1 != v2)
			return null;

		// For 'and', we use the De Morgan's Laws to simplify the implementation.
		if (isAnd)
		{
			cr1 = cr1.Inverse();
			cr2 = cr2.Inverse();
		}

		let ty = v1.mType;
		var newV = v1;
		ConstantRange? cr = cr1.ExactUnionWith(cr2);
		if (!cr.HasValue)
		{
			if ((!(iCmp1.HasOneUse && iCmp2.HasOneUse)) || cr1.IsWrappedSet || cr2.IsWrappedSet)
				return null;

			// Check whether we have equal-size ranges that only differ by one bit.
			// In that case we can apply a mask to map one range onto the other.
			let lowerDiff = cr1.Lower ^ cr2.Lower;
			let upperDiff = (cr1.Upper - APInt(cr1.Upper.Width, 1)) ^ (cr2.Upper - APInt(cr2.Upper.Width, 1));
			let cr1Size = cr1.Upper - cr1.Lower;
			if (!lowerDiff.IsPowerOf2 || (lowerDiff != upperDiff) || (cr1Size != (cr2.Upper - cr2.Lower)))
				return null;

			cr = cr1.Lower.ULt(cr2.Lower) ? cr1 : cr2;
			newV = mBuilder.CreateAnd(newV, ConstantInt.Get(ty, ~lowerDiff));
		}

		if (isAnd)
			cr = cr.Value.Inverse();

		CmpPredicate newPred = default;
		APInt newC = default;
		APInt offset = default;
		cr.Value.GetEquivalentICmp(ref newPred, ref newC, ref offset);

		if (!offset.IsValue(0))
			newV = mBuilder.CreateAdd(newV, ConstantInt.Get(ty, offset));
		return mBuilder.CreateICmp(newPred, newV, ConstantInt.Get(ty, newC));
	}

	/// Optimize (fcmp)&(fcmp) or (fcmp)|(fcmp).
	/// NOTE: Unlike most of instcombine, this returns a Value which should
	/// already be inserted into the function.
	public Value FoldLogicOfFCmps(CmpInst lhs, CmpInst rhs, bool isAnd, bool isLogicalSelect = false)
	{
		let lhs0 = lhs.GetOperand(0);
		let lhs1 = lhs.GetOperand(1);
		var rhs0 = rhs.GetOperand(0);
		var rhs1 = rhs.GetOperand(1);
		CmpPredicate predL = lhs.mPredicate;
		CmpPredicate predR = rhs.mPredicate;

		if ((lhs0 == rhs1) && (rhs0 == lhs1))
		{
			// Swap RHS operands to match LHS.
			predR = predR.Swapped;
			Swap!(rhs0, rhs1);
		}

		// Simplify (fcmp cc0 x, y) & (fcmp cc1 x, y).
		// Suppose the relation between x and y is R, where R is one of
		// U(1000), L(0100), G(0010) or E(0001), and CC0 and CC1 are the bitmasks for
		// testing the desired relations.
		//
		// Since (R & CC0) and (R & CC1) are either R or 0, we actually have this:
		//    bool(R & CC0) && bool(R & CC1)
		//  = bool((R & CC0) & (R & CC1))
		//  = bool(R & (CC0 & CC1)) <= by re-association, commutation, and idempotency
		//
		// Since (R & CC0) and (R & CC1) are either R or 0, we actually have this:
		//    bool(R & CC0) || bool(R & CC1)
		//  = bool((R & CC0) | (R & CC1))
		//  = bool(R & (CC0 | CC1)) <= by reversed distribution (contribution? ;)
		if ((lhs0 == rhs0) && (lhs1 == rhs1))
		{
			int fCmpCodeL = CmpInstAnalysis.GetFCmpCode(predL);
			int fCmpCodeR = CmpInstAnalysis.GetFCmpCode(predR);
			int newPred = isAnd ? fCmpCodeL & fCmpCodeR : fCmpCodeL | fCmpCodeR;

			// Intersect the fast math flags.
			// TODO: We can union the fast math flags unless this is a logical select.
			return GetFCmpValue(newPred, lhs0, lhs1, mBuilder, FMFSource.Intersect(lhs, rhs));
		}

		// This transform is not valid for a logical select.
		if (!isLogicalSelect && (((predL == .ORD) && (predR == .ORD) && isAnd) || ((predL == .UNO) && (predR == .UNO) && !isAnd)))
		{
			if (lhs0.mType != rhs0.mType)
				return null;

			// FCmp canonicalization ensures that (fcmp ord/uno X, X) and
			// (fcmp ord/uno X, C) will be transformed to (fcmp X, +0.0).
			if (Match(lhs1, m_PosZeroFP()) && Match(rhs1, m_PosZeroFP()))
			{
				// Ignore the constants because they are obviously not NANs:
				// (fcmp ord x, 0.0) & (fcmp ord y, 0.0)  -> (fcmp ord x, y)
				// (fcmp uno x, 0.0) | (fcmp uno y, 0.0)  -> (fcmp uno x, y)
				return mBuilder.CreateFCmpFMF(predL, lhs0, rhs0, FMFSource.Intersect(lhs, rhs));
			}
		}

		// This transform is not valid for a logical select.
		if (!isLogicalSelect && isAnd && (StripSignOnlyFPOps(lhs0) == StripSignOnlyFPOps(rhs0)))
		{
			// and (fcmp ord x, 0), (fcmp u* x, inf) -> fcmp o* x, inf
			// and (fcmp ord x, 0), (fcmp u* fabs(x), inf) -> fcmp o* x, inf
			if (let left = MatchIsFiniteTest(mBuilder, lhs, rhs))
				return left;
			if (let right = MatchIsFiniteTest(mBuilder, rhs, lhs))
				return right;
		}

		// Turn at least two fcmps with constants into llvm.is.fpclass.
		//
		// If we can represent a combined value test with one class call, we can
		// potentially eliminate 4-6 instructions. If we can represent a test with a
		// single fcmp with fneg and fabs, that's likely a better canonical form.
		if (lhs.HasOneUse && rhs.HasOneUse)
		{
			let (classValRHS, classMaskRHS) = ValueTracking.FcmpToClassTest(predR, rhs.Func, rhs0, rhs1);
			if (classValRHS != null)
			{
				let (classValLHS, classMaskLHS) = ValueTracking.FcmpToClassTest(predL, lhs.Func, lhs0, lhs1);
				if (classValLHS == classValRHS)
				{
					int combinedMask = (int)(isAnd ? classMaskLHS & classMaskRHS : classMaskLHS | classMaskRHS);
					return mBuilder.CreateIntrinsic(IntrinsicID.IsFpclass, scope IRType[](classValLHS.mType),
						scope Value[](classValLHS, mBuilder.GetInt32(combinedMask)));
				}
			}
		}

		// Canonicalize the range check idiom:
		// and (fcmp olt/ole/ult/ule x, C), (fcmp ogt/oge/ugt/uge x, -C)
		// --> fabs(x) olt/ole/ult/ule C
		// or  (fcmp ogt/oge/ugt/uge x, C), (fcmp olt/ole/ult/ule x, -C)
		// --> fabs(x) ogt/oge/ugt/uge C
		// TODO: Generalize to handle a negated variable operand?
		APFloat lhsc = default;
		APFloat rhsc = default;
		if ((lhs0 == rhs0) && lhs.HasOneUse && rhs.HasOneUse && (predL.Swapped == predR) && Match(lhs1, m_APFloatAllowPoison(ref lhsc)) &&
			Match(rhs1, m_APFloatAllowPoison(ref rhsc)) && (lhsc == -rhsc))
		{
			bool IsLessThanOrLessEqual(CmpPredicate pred)
			{
				switch (pred)
				{
				case .OLT, .OLE, .ULT, .ULE:
					return true;
				default:
					return false;
				}
			}
			if (IsLessThanOrLessEqual(isAnd ? predR : predL))
			{
				Swap!(lhsc, rhsc);
				Swap!(predL, predR);
			}
			if (IsLessThanOrLessEqual(isAnd ? predL : predR))
			{
				var newFlag = lhs.FastMathFlags;
				if (!isLogicalSelect)
					newFlag |= rhs.FastMathFlags;

				let fAbs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, lhs0, newFlag);
				return mBuilder.CreateFCmpFMF(predL, fAbs, ConstantFP.Get(lhs0.mType, lhsc), newFlag);
			}
		}

		return null;
	}

	/// or (is_fpclass x, mask0), (is_fpclass x, mask1)
	///     -> is_fpclass x, (mask0 | mask1)
	/// and (is_fpclass x, mask0), (is_fpclass x, mask1)
	///     -> is_fpclass x, (mask0 & mask1)
	/// xor (is_fpclass x, mask0), (is_fpclass x, mask1)
	///     -> is_fpclass x, (mask0 ^ mask1)
	public Instruction FoldLogicOfIsFPClass(Instruction bo, Value op0, Value op1)
	{
		Value classVal0 = null;
		Value classVal1 = null;
		uint64 classMask0 = 0;
		uint64 classMask1 = 0;

		// Restrict to folding one fcmp into one is.fpclass for now, don't introduce a
		// new class.
		//
		// TODO: Support forming is.fpclass out of 2 separate fcmps when codegen is
		// better.
		bool isLHSClass = Match(op0, m_OneUse(m_Intrinsic(.IsFpclass, m_Value(ref classVal0), m_ConstantInt(ref classMask0))));
		bool isRHSClass = Match(op1, m_OneUse(m_Intrinsic(.IsFpclass, m_Value(ref classVal1), m_ConstantInt(ref classMask1))));
		if (((isLHSClass || MatchIsFPClassLikeFCmp(op0, ref classVal0, ref classMask0)) &&
			(isRHSClass || MatchIsFPClassLikeFCmp(op1, ref classVal1, ref classMask1))) && (classVal0 == classVal1))
		{
			int newClassMask = 0;
			switch (bo.mOpcode)
			{
			case .And:
				newClassMask = (int)(classMask0 & classMask1);
			case .Or:
				newClassMask = (int)(classMask0 | classMask1);
			case .Xor:
				newClassMask = (int)(classMask0 ^ classMask1);
			default:
				Runtime.FatalError("not a binary logic operator");
			}

			if (isLHSClass)
			{
				let ii = (CallBase)op0;
				ii.SetOperand(1, ConstantInt.Get(ii.GetOperand(1).mType, (uint64)newClassMask));
				return ReplaceInstUsesWith(bo, ii);
			}

			if (isRHSClass)
			{
				let ii = (CallBase)op1;
				ii.SetOperand(1, ConstantInt.Get(ii.GetOperand(1).mType, (uint64)newClassMask));
				return ReplaceInstUsesWith(bo, ii);
			}

			let newClass = mBuilder.CreateIntrinsic(IntrinsicID.IsFpclass, scope IRType[](classVal0.mType),
				scope Value[](classVal0, mBuilder.GetInt32(newClassMask)));
			return ReplaceInstUsesWith(bo, newClass);
		}

		return null;
	}

	/// Look for the pattern that conditionally negates a value via math operations:
	///   cond.splat = sext i1 cond
	///   sub = add cond.splat, x
	///   xor = xor sub, cond.splat
	/// and rewrite it to do the same, but via logical operations:
	///   value.neg = sub 0, value
	///   cond = select i1 neg, value.neg, value
	public Instruction CanonicalizeConditionalNegationViaMathToSelect(Instruction inst)
	{
		Value cond = null;
		Value x = null;
		// As per complexity ordering, `xor` is not commutative here.
		if ((!Match(inst, m_c_BinOp(m_OneUse(m_Value()), m_Value()))) || (!Match(inst.GetOperand(1), m_SExt(m_Value(ref cond)))) ||
			!cond.mType.IsIntOrIntVectorOf(1) || (!Match(inst.GetOperand(0), m_c_Add(m_SExt(m_Specific(cond)), m_Value(ref x)))))
			return null;
		return CreateSelectInstWithUnknownProfile(cond, mBuilder.CreateNeg(x, scope $"{x.Name}.neg"), x);
	}

	/// Classify whether a cast is worth optimizing.
	///
	/// This is a helper to decide whether the simplification of
	/// logic(cast(A), cast(B)) to cast(logic(A, B)) should be performed.
	///
	/// \param CI The cast we are interested in.
	///
	/// \return true if this cast actually results in any code being generated and
	/// if it cannot already be eliminated by some other transformation.
	public bool ShouldOptimizeCast(Instruction ci)
	{
		let castSrc = ci.GetOperand(0);

		// Noop casts and casts of constants should be eliminated trivially.
		if ((ci.GetOperand(0).mType == ci.mType) || (castSrc is Constant))
			return false;

		// If this cast is paired with another cast that can be eliminated, we prefer
		// to have it eliminated.
		if (let precedingCI = AsCastInst(castSrc))
		{
			if (IsEliminableCastPair(precedingCI, ci).HasValue)
				return false;
		}

		return true;
	}

	/// Fold {and,or,xor} (cast X), Y.
	public Instruction FoldCastedBitwiseLogic(Instruction inst)
	{
		Opcode logicOpc = inst.mOpcode;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);

		// fold bitwise(A >> BW - 1, zext(icmp))     (BW is the scalar bits of the
		// type of A)
		//   -> bitwise(zext(A < 0), zext(icmp))
		//   -> zext(bitwise(A < 0, icmp))
		Instruction FoldBitwiseICmpZeroWithICmp(Value op0, Value op1)
		{
			Value a = null;
			bool isMatched = Match(op0, m_OneUse(m_LShr(m_Value(ref a), m_SpecificInt((uint64)(op0.mType.ScalarSizeInBits - 1))))) &&
				Match(op1, m_OneUse(m_ZExt(m_ICmp(m_Value(), m_Value()))));

			if (!isMatched)
				return null;

			let iCmpL = mBuilder.CreateICmpSLT(a, Constant.NullValue(a.mType));
			let iCmpR = ((Instruction)op1).GetOperand(0);
			let bitwiseOp = mBuilder.CreateBinOp(logicOpc, iCmpL, iCmpR);

			return Instruction.CreateCast(.ZExt, bitwiseOp, op0.mType);
		}

		if (let ret = FoldBitwiseICmpZeroWithICmp(op0, op1))
			return ret;

		if (let ret = FoldBitwiseICmpZeroWithICmp(op1, op0))
			return ret;

		let cast0 = AsCastInst(op0);
		if (cast0 == null)
			return null;

		// This must be a cast from an integer or integer vector source type to allow
		// transformation of the logic operation to the source type.
		let destTy = inst.mType;
		let srcTy = cast0.GetOperand(0).mType;
		if (!srcTy.IsIntOrIntVector)
			return null;

		if (let ret = FoldLogicCastConstant(inst, cast0, this))
			return ret;

		let cast1 = AsCastInst(op1);
		if (cast1 == null)
			return null;

		// Both operands of the logic operation are casts. The casts must be the
		// same kind for reduction.
		Opcode castOpcode = cast0.mOpcode;
		if (castOpcode != cast1.mOpcode)
			return null;

		// Can't fold it profitably if no one of casts has one use.
		if (!cast0.HasOneUse && !cast1.HasOneUse)
			return null;

		Value x = null;
		Value y = null;
		if (Match(cast0, m_ZExtOrSExt(m_Value(ref x))) && Match(cast1, m_ZExtOrSExt(m_Value(ref y))))
		{
			// Cast the narrower source to the wider source type.
			int xNumBits = x.mType.ScalarSizeInBits;
			int yNumBits = y.mType.ScalarSizeInBits;
			if (xNumBits != yNumBits)
			{
				// Cast the narrower source to the wider source type only if both of casts
				// have one use to avoid creating an extra instruction.
				if (!cast0.HasOneUse || !cast1.HasOneUse)
					return null;

				// If the source types do not match, but the casts are matching extends,
				// we can still narrow the logic op.
				if (xNumBits < yNumBits)
					x = mBuilder.CreateCast(castOpcode, x, y.mType);
				else if (yNumBits < xNumBits)
					y = mBuilder.CreateCast(castOpcode, y, x.mType);
			}

			// Do the logic op in the intermediate width, then widen more.
			let narrowLogic = mBuilder.CreateBinOp(logicOpc, x, y, inst.Name);
			let disjoint = AsPossiblyDisjointInst(inst);
			let newDisjoint = AsPossiblyDisjointInst(narrowLogic);
			if ((disjoint != null) && (newDisjoint != null))
				newDisjoint.SetIsDisjoint(disjoint.IsDisjoint);
			return Instruction.CreateCast(castOpcode, narrowLogic, destTy);
		}

		// If the src type of casts are different, give up for other cast opcodes.
		if (srcTy != cast1.GetOperand(0).mType)
			return null;

		let cast0Src = cast0.GetOperand(0);
		let cast1Src = cast1.GetOperand(0);

		// fold logic(cast(A), cast(B)) -> cast(logic(A, B))
		if (ShouldOptimizeCast(cast0) && ShouldOptimizeCast(cast1))
		{
			let newOp = mBuilder.CreateBinOp(logicOpc, cast0Src, cast1Src, inst.Name);
			return Instruction.CreateCast(castOpcode, newOp, destTy);
		}

		return null;
	}

	/// Try to use narrower ops (sink zext ops) for an 'and' with binop operand and
	/// a common zext operand: and (binop (zext X), C), (zext X).
	public Instruction NarrowMaskedBinOp(Instruction and)
	{
		// This transform could also apply to {or, and, xor}, but there are better
		// folds for those cases, so we don't expect those patterns here. AShr is not
		// handled because it should always be transformed to LShr in this sequence.
		// The subtract transform is different because it has a constant on the left.
		// Add/mul commute the constant to RHS; sub with constant RHS becomes add.
		let op0 = and.GetOperand(0);
		var op1 = and.GetOperand(1);
		Constant c = null;
		if ((!Match(op0, m_OneUse(m_Add(m_Specific(op1), m_Constant(ref c))))) &&
			(!Match(op0, m_OneUse(m_Mul(m_Specific(op1), m_Constant(ref c))))) &&
			(!Match(op0, m_OneUse(m_LShr(m_Specific(op1), m_Constant(ref c))))) &&
			(!Match(op0, m_OneUse(m_Shl(m_Specific(op1), m_Constant(ref c))))) && (!Match(op0, m_OneUse(m_Sub(m_Constant(ref c), m_Specific(op1))))))
			return null;

		Value x = null;
		if ((!Match(op1, m_ZExt(m_Value(ref x)))) || op1.HasNUsesOrMore(3))
			return null;

		let ty = and.mType;
		if (!ty.IsVector && !ShouldChangeType(ty, x.mType))
			return null;

		// If we're narrowing a shift, the shift amount must be safe (less than the
		// width) in the narrower type. If the shift amount is greater, instsimplify
		// usually handles that case, but we can't guarantee/assert it.
		Opcode opc = ((Instruction)op0).mOpcode;
		if ((opc == .LShr) || (opc == .Shl))
		{
			if (!CanNarrowShiftAmt(c, x.mType.ScalarSizeInBits))
				return null;
		}

		// and (sub C, (zext X)), (zext X) --> zext (and (sub C', X), X)
		// and (binop (zext X), C), (zext X) --> zext (and (binop X, C'), X)
		let newC = ConstantExpr.Trunc(c, x.mType);
		let newBO = (opc == .Sub) ? mBuilder.CreateBinOp(opc, newC, x) : mBuilder.CreateBinOp(opc, x, newC);
		return Instruction.CreateCast(.ZExt, mBuilder.CreateAnd(newBO, x), ty);
	}

	// binop(shift(ShiftedC1, ShAmt), shift(ShiftedC2, add(ShAmt, AddC))) ->
	// shift(binop(ShiftedC1, shift(ShiftedC2, AddC)), ShAmt)
	// where both shifts are the same and AddC is a valid shift amount.
	public Instruction FoldBinOpOfDisplacedShifts(Instruction inst)
	{
		Value shAmt = null;
		Constant shiftedC1 = null;
		Constant shiftedC2 = null;
		Constant addC = null;
		let ty = inst.mType;
		int bitWidth = ty.ScalarSizeInBits;
		if (!Match(inst, m_c_BinOp(m_Shift(m_ImmConstant(ref shiftedC1), m_Value(ref shAmt)),
			m_Shift(m_ImmConstant(ref shiftedC2), m_AddLike(m_Deferred(ref shAmt), m_ImmConstant(ref addC))))))
			return null;

		// Make sure the add constant is a valid shift amount.
		if (!Match(addC, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(bitWidth, (uint64)bitWidth))))
			return null;

		// Avoid constant expressions.
		let op0Inst = inst.GetOperand(0) as Instruction;
		let op1Inst = inst.GetOperand(1) as Instruction;
		if ((op0Inst == null) || (op1Inst == null))
			return null;

		// Both shifts must be the same.
		Opcode shiftOp = (Opcode)op0Inst.mOpcode;
		if (shiftOp != op1Inst.mOpcode)
			return null;

		// For adds, only left shifts are supported.
		if ((inst.mOpcode == .Add) && (shiftOp != .Shl))
			return null;

		let newC = mBuilder.CreateBinOp(inst.mOpcode, shiftedC1, mBuilder.CreateBinOp(shiftOp, shiftedC2, addC));
		return Instruction.CreateBinary(shiftOp, newC, shAmt);
	}

	/// Reassociate and/or expressions to see if we can fold the inner and/or ops.
	/// TODO: Make this recursive; it's a little tricky because an arbitrary
	/// number of and/or instructions might have to be created.
	public Value ReassociateBooleanAndOr(Value lhs, Value x, Value y, Instruction inst, bool isAnd, bool rhsIsLogical)
	{
		Opcode opcode = isAnd ? Opcode.And : Opcode.Or;
		// LHS bop (X lop Y) --> (LHS bop X) lop Y
		// LHS bop (X bop Y) --> (LHS bop X) bop Y
		if (let res = FoldBooleanAndOr(lhs, x, inst, isAnd, false))
			return rhsIsLogical ? mBuilder.CreateLogicalOp(opcode, res, y) : mBuilder.CreateBinOp(opcode, res, y);
		// LHS bop (X bop Y) --> X bop (LHS bop Y)
		// LHS bop (X lop Y) --> X lop (LHS bop Y)
		if (let res = FoldBooleanAndOr(lhs, y, inst, isAnd, false))
			return rhsIsLogical ? mBuilder.CreateLogicalOp(opcode, x, res) : mBuilder.CreateBinOp(opcode, x, res);
		return null;
	}

	// FIXME: We use commutative matchers (m_c_*) for some, but not all, matches
	// here. We should standardize that construct where it is needed or choose some
	// other way to ensure that commutated variants of patterns are not missed.
	public Instruction VisitAnd(Instruction inst)
	{
		let ty = inst.mType;

		if (let v = InstructionSimplify.SimplifyAndInst(inst.GetOperand(0), inst.GetOperand(1), mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		// See if we can simplify any instructions used by the instruction whose sole
		// purpose is to compute bits we don't care about.
		if (SimplifyDemandedInstructionBits(inst))
			return inst;

		// Do this before using distributive laws to catch simple and/or/not patterns.
		if (let xor = FoldAndToXor(inst, mBuilder))
			return xor;

		if (let x = FoldComplexAndOrPatterns(inst, mBuilder))
			return x;

		// (A|B)&(A|C) -> A|(B&C) etc
		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		if (let r = FoldBinOpShiftWithShift(inst))
			return r;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);

		Value x = null;
		Value y = null;
		APInt c = default;
		if ((Match(op0, m_OneUse(m_LogicalShift(m_One(), m_Value(ref x)))) ||
			(Match(op0, m_OneUse(m_Shl(m_APInt(ref c), m_Value(ref x)))) && c[0])) && Match(op1, m_One()))
		{
			// (1 >> X) & 1 --> zext(X == 0)
			// (C << X) & 1 --> zext(X == 0), when C is odd
			let isZero = mBuilder.CreateICmpEQ(x, ConstantInt.Get(ty, 0));
			return Instruction.CreateCast(.ZExt, isZero, ty);
		}

		// (-(X & 1)) & Y --> (X & 1) == 0 ? 0 : Y
		Value neg = null;
		if (Match(inst, m_c_And(m_Value(ref neg, m_OneUse(m_Neg(m_And(m_Value(), m_One())))), m_Value(ref y))))
		{
			let cmp = mBuilder.CreateIsNull(neg);
			return CreateSelectInstWithUnknownProfile(cmp, Constant.NullValue(ty), y);
		}

		// Canonicalize:
		// (X +/- Y) & Y --> ~X & Y when Y is a power of 2.
		if (Match(inst, m_c_And(m_Value(ref y),
			m_OneUse(m_CombineOr(m_c_Add(m_Value(ref x), m_Deferred(ref y)), m_Sub(m_Value(ref x), m_Deferred(ref y)))))) &&
			IsKnownToBeAPowerOfTwo(y, true, inst))
			return Instruction.CreateAnd(mBuilder.CreateNot(x), y);

		if (Match(op1, m_APInt(ref c)))
		{
			APInt xorC = default;
			if (Match(op0, m_OneUse(m_Xor(m_Value(ref x), m_APInt(ref xorC)))))
			{
				// (X ^ C1) & C2 --> (X & C2) ^ (C1&C2)
				let newC = ConstantInt.Get(ty, c & xorC);
				let and = mBuilder.CreateAnd(x, op1);
				and.TakeName(op0);
				return Instruction.CreateXor(and, newC);
			}

			APInt orC = default;
			if (Match(op0, m_OneUse(m_Or(m_Value(ref x), m_APInt(ref orC)))))
			{
				// (X | C1) & C2 --> (X & C2^(C1&C2)) | (C1&C2)
				// NOTE: This reduces the number of bits set in the & mask, which
				// can expose opportunities for store narrowing for scalars.
				// NOTE: SimplifyDemandedBits should have already removed bits from C1
				// that aren't set in C2. Meaning we can replace (C1&C2) with C1 in
				// above, but this feels safer.
				let together = c & orC;
				let and = mBuilder.CreateAnd(x, ConstantInt.Get(ty, together ^ c));
				and.TakeName(op0);
				return Instruction.CreateOr(and, ConstantInt.Get(ty, together));
			}

			int width = ty.ScalarSizeInBits;
			APInt shiftC = default;
			if (Match(op0, m_OneUse(m_SExt(m_AShr(m_Value(ref x), m_APInt(ref shiftC))))) && shiftC.ULt((uint64)width))
			{
				if (c == APInt.LowBitsSet(width, (int)(((uint64)width) - shiftC.ZExtValue)))
				{
					// We are clearing high bits that were potentially set by sext+ashr:
					// and (sext (ashr X, ShiftC)), C --> lshr (sext X), ShiftC
					let sext = mBuilder.CreateSExt(x, ty);
					let shAmtC = ConstantInt.Get(ty, shiftC.ZExt(width));
					return Instruction.CreateLShr(sext, shAmtC);
				}
			}

			// If this 'and' clears the sign-bits added by ashr, replace with lshr:
			// and (ashr X, ShiftC), C --> lshr X, ShiftC
			if (Match(op0, m_AShr(m_Value(ref x), m_APInt(ref shiftC))) && shiftC.ULt((uint64)width) &&
				c.IsMaskOf((int)(((uint64)width) - shiftC.ZExtValue)))
				return Instruction.CreateLShr(x, ConstantInt.Get(ty, shiftC));

			APInt addC = default;
			if (Match(op0, m_Add(m_Value(ref x), m_APInt(ref addC))))
			{
				// If we are masking the result of the add down to exactly one bit and
				// the constant we are adding has no bits set below that bit, then the
				// add is flipping a single bit. Example:
				// (X + 4) & 4 --> (X & 4) ^ 4
				if (op0.HasOneUse && c.IsPowerOf2 && (addC & (c - APInt(c.Width, 1))).IsValue(0))
				{
					let newAnd = mBuilder.CreateAnd(x, op1);
					return Instruction.CreateXor(newAnd, op1);
				}
			}

			// ((C1 OP zext(X)) & C2) -> zext((C1 OP X) & C2) if C2 fits in the
			// bitwidth of X and OP behaves well when given trunc(C1) and X.
			bool IsNarrowableBinOpcode(Instruction b)
			{
				switch (b.mOpcode)
				{
				case .Xor, .Or, .Mul, .Add, .Sub:
					return true;
				default:
					return false;
				}
			}
			Instruction bo = null;
			if (Match(op0, m_OneUse(m_BinOp(ref bo))) && IsNarrowableBinOpcode(bo))
			{
				Opcode bOpcode = bo.mOpcode;
				Value x = null;
				APInt c1 = default;
				// TODO: The one-use restrictions could be relaxed a little if the AND
				// is going to be removed.
				// Try to narrow the 'and' and a binop with constant operand:
				// and (bo (zext X), C1), C --> zext (and (bo X, TruncC1), TruncC)
				if (Match(bo, m_c_BinOp(m_OneUse(m_ZExt(m_Value(ref x))), m_APInt(ref c1))) && c.IsIntN(x.mType.ScalarSizeInBits))
				{
					int xWidth = x.mType.ScalarSizeInBits;
					let truncC1 = ConstantInt.Get(x.mType, c1.Trunc(xWidth));
					let binOp = IsZExtInst(bo.GetOperand(0)) ? mBuilder.CreateBinOp(bOpcode, x, truncC1) : mBuilder.CreateBinOp(bOpcode, truncC1, x);
					let truncC = ConstantInt.Get(x.mType, c.Trunc(xWidth));
					let and = mBuilder.CreateAnd(binOp, truncC);
					return Instruction.CreateCast(.ZExt, and, ty);
				}

				// Similar to above: if the mask matches the zext input width, then the
				// 'and' can be eliminated, so we can truncate the other variable op:
				// and (bo (zext X), Y), C --> zext (bo X, (trunc Y))
				if ((bo.GetOperand(0) is Instruction) && Match(bo.GetOperand(0), m_OneUse(m_ZExt(m_Value(ref x)))) &&
					c.IsMaskOf(x.mType.ScalarSizeInBits))
				{
					y = bo.GetOperand(1);
					let trY = mBuilder.CreateTrunc(y, x.mType, scope $"{y.Name}.tr");
					let newBO = mBuilder.CreateBinOp(bOpcode, x, trY, scope $"{bo.Name}.narrow");
					return Instruction.CreateCast(.ZExt, newBO, ty);
				}
				// and (bo Y, (zext X)), C --> zext (bo (trunc Y), X)
				if ((bo.GetOperand(1) is Instruction) && Match(bo.GetOperand(1), m_OneUse(m_ZExt(m_Value(ref x)))) &&
					c.IsMaskOf(x.mType.ScalarSizeInBits))
				{
					y = bo.GetOperand(0);
					let trY = mBuilder.CreateTrunc(y, x.mType, scope $"{y.Name}.tr");
					let newBO = mBuilder.CreateBinOp(bOpcode, trY, x, scope $"{bo.Name}.narrow");
					return Instruction.CreateCast(.ZExt, newBO, ty);
				}
			}

			// This is intentionally placed after the narrowing transforms for
			// efficiency (transform directly to the narrow logic op if possible).
			// If the mask is only needed on one incoming arm, push the 'and' op up.
			if (Match(op0, m_OneUse(m_Xor(m_Value(ref x), m_Value(ref y)))) || Match(op0, m_OneUse(m_Or(m_Value(ref x), m_Value(ref y)))))
			{
				let notAndMask = ~c;
				Opcode binOp = ((Instruction)op0).mOpcode;
				if (MaskedValueIsZero(x, notAndMask, inst))
				{
					// Not masking anything out for the LHS, move mask to RHS.
					// and ({x}or X, Y), C --> {x}or X, (and Y, C)
					let newRHS = mBuilder.CreateAnd(y, op1, scope $"{y.Name}.masked");
					return Instruction.CreateBinary(binOp, x, newRHS);
				}
				if ((!(y is Constant)) && MaskedValueIsZero(y, notAndMask, inst))
				{
					// Not masking anything out for the RHS, move mask to LHS.
					// and ({x}or X, Y), C --> {x}or (and X, C), Y
					let newLHS = mBuilder.CreateAnd(x, op1, scope $"{x.Name}.masked");
					return Instruction.CreateBinary(binOp, newLHS, y);
				}
			}

			// When the mask is a power-of-2 constant and op0 is a shifted-power-of-2
			// constant, test if the shift amount equals the offset bit index:
			// (ShiftC << X) & C --> X == (log2(C) - log2(ShiftC)) ? C : 0
			// (ShiftC >> X) & C --> X == (log2(ShiftC) - log2(C)) ? C : 0
			if (c.IsPowerOf2 && Match(op0, m_OneUse(m_LogicalShift(m_Power2(ref shiftC), m_Value(ref x)))))
			{
				int log2ShiftC = shiftC.ExactLogBase2();
				int log2C = c.ExactLogBase2();
				bool isShiftLeft = ((Instruction)op0).mOpcode == .Shl;
				int bitNum = isShiftLeft ? log2C - log2ShiftC : log2ShiftC - log2C;
				let cmp = mBuilder.CreateICmpEQ(x, ConstantInt.Get(ty, (uint64)bitNum));
				return CreateSelectInstWithUnknownProfile(cmp, ConstantInt.Get(ty, c), Constant.NullValue(ty));
			}

			Constant c1 = null;
			Constant c2 = null;
			let c3 = c;
			Value x = null;
			if (c3.IsPowerOf2)
			{
				let log2C3 = ConstantInt.Get(ty, (uint64)c3.CountTrailingZeros());
				if (Match(op0, m_OneUse(m_LShr(m_Shl(m_ImmConstant(ref c1), m_Value(ref x)), m_ImmConstant(ref c2)))) && Match(c1, m_Power2()))
				{
					let log2C1 = ConstantExpr.ExactLogBase2(c1);
					let lshrC = ConstantExpr.Add(c2, log2C3);
					let knownLShrc = ComputeKnownBits(lshrC, null);
					if (knownLShrc.MaxValue.ULt((uint64)width))
					{
						// iff C1,C3 is pow2 and C2 + cttz(C3) < BitWidth:
						// ((C1 << X) >> C2) & C3 -> X == (cttz(C3)+C2-cttz(C1)) ? C3 : 0
						let cmpC = ConstantExpr.Sub(lshrC, log2C1);
						let cmp = mBuilder.CreateICmpEQ(x, cmpC);
						return CreateSelectInstWithUnknownProfile(cmp, ConstantInt.Get(ty, c3), Constant.NullValue(ty));
					}
				}

				if (Match(op0, m_OneUse(m_Shl(m_LShr(m_ImmConstant(ref c1), m_Value(ref x)), m_ImmConstant(ref c2)))) && Match(c1, m_Power2()))
				{
					let log2C1 = ConstantExpr.ExactLogBase2(c1);
					let cmp = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.IULT, log2C3, c2, mLayout);
					if ((cmp != null) && cmp.IsZeroValue)
					{
						// iff C1,C3 is pow2 and Log2(C3) >= C2:
						// ((C1 >> X) << C2) & C3 -> X == (cttz(C1)+C2-cttz(C3)) ? C3 : 0
						let shlC = ConstantExpr.Add(c2, log2C1);
						let cmpC = ConstantExpr.Sub(shlC, log2C3);
						let cmp = mBuilder.CreateICmpEQ(x, cmpC);
						return CreateSelectInstWithUnknownProfile(cmp, ConstantInt.Get(ty, c3), Constant.NullValue(ty));
					}
				}
			}
		}

		// If we are clearing the sign bit of a floating-point value, convert this to
		// fabs, then cast back to integer.
		//
		// This is a generous interpretation for noimplicitfloat, this is not a true
		// floating-point operation.
		//
		// Assumes any IEEE-represented type has the sign bit in the high bit.
		// TODO: Unify with APInt matcher. This version allows undef unlike m_APInt
		Value castOp = null;
		if (Match(op0, m_ElementWiseBitCast(m_Value(ref castOp))) && Match(op1, m_MaxSignedValue()) &&
			!mBuilder.mBlock.mFunc.HasFnAttribute(.NoImplicitFloat))
		{
			let eltTy = castOp.mType.ScalarType;
			if (eltTy.IsFloatingPoint)
			{
				let fAbs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, castOp);
				return Instruction.CreateCast(.BitCast, fAbs, inst.mType);
			}
		}

		// and(shl(zext(X), Y), SignMask) -> and(sext(X), SignMask)
		// where Y is a valid shift amount.
		if (Match(inst, m_And(m_OneUse(m_Shl(m_ZExt(m_Value(ref x)), m_Value(ref y))), m_SignMask())) &&
			Match(y, m_SpecificInt_ICMP(CmpPredicate.IEQ, APInt(ty.ScalarSizeInBits, (uint64)(ty.ScalarSizeInBits - x.mType.ScalarSizeInBits)))))
		{
			let sExt = mBuilder.CreateSExt(x, ty, scope $"{x.Name}.signext");
			return Instruction.CreateAnd(sExt, op1);
		}

		if (let z = NarrowMaskedBinOp(inst))
			return z;

		if (inst.mType.IsIntOrIntVectorOf(1))
		{
			if (let si0 = AsSelectInst(op0))
			{
				if (let r = FoldAndOrOfSelectUsingImpliedCond(op1, si0, true))
					return r;
			}
			if (let si1 = AsSelectInst(op1))
			{
				if (let r = FoldAndOrOfSelectUsingImpliedCond(op0, si1, true))
					return r;
			}
		}

		if (let foldedLogic = FoldBinOpIntoSelectOrPhi(inst))
			return foldedLogic;

		if (let deMorgan = MatchDeMorgansLaws(inst, this))
			return deMorgan;

		{
			Value a = null;
			Value b = null;
			Value c = null;
			// A & ~(A ^ B) --> A & B
			if (Match(op1, m_Not(m_c_Xor(m_Specific(op0), m_Value(ref b)))))
				return Instruction.CreateAnd(op0, b);
			// ~(A ^ B) & A --> A & B
			if (Match(op0, m_Not(m_c_Xor(m_Specific(op1), m_Value(ref b)))))
				return Instruction.CreateAnd(op1, b);

			// (A ^ B) & ((B ^ C) ^ A) -> (A ^ B) & ~C
			if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(op1, m_Xor(m_Xor(m_Specific(b), m_Value(ref c)), m_Specific(a))))
			{
				let notC = op1.HasOneUse ? mBuilder.CreateNot(c) : GetFreelyInverted(c, c.HasOneUse, mBuilder);
				if (notC != null)
					return Instruction.CreateAnd(op0, notC);
			}

			// ((A ^ C) ^ B) & (B ^ A) -> (B ^ A) & ~C
			if (Match(op0, m_Xor(m_Xor(m_Value(ref a), m_Value(ref c)), m_Value(ref b))) && Match(op1, m_Xor(m_Specific(b), m_Specific(a))))
			{
				let notC = op0.HasOneUse ? mBuilder.CreateNot(c) : GetFreelyInverted(c, c.HasOneUse, mBuilder);
				if (notC != null)
					return Instruction.CreateAnd(op1, mBuilder.CreateNot(c));
			}

			// (A | B) & (~A ^ B) -> A & B
			// (A | B) & (B ^ ~A) -> A & B
			// (B | A) & (~A ^ B) -> A & B
			// (B | A) & (B ^ ~A) -> A & B
			if (Match(op1, m_c_Xor(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(op0, m_c_Or(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(a, b);

			// (~A ^ B) & (A | B) -> A & B
			// (~A ^ B) & (B | A) -> A & B
			// (B ^ ~A) & (A | B) -> A & B
			// (B ^ ~A) & (B | A) -> A & B
			if (Match(op0, m_c_Xor(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(op1, m_c_Or(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(a, b);

			// (~A | B) & (A ^ B) -> ~A & B
			// (~A | B) & (B ^ A) -> ~A & B
			// (B | ~A) & (A ^ B) -> ~A & B
			// (B | ~A) & (B ^ A) -> ~A & B
			if (Match(op0, m_c_Or(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(op1, m_c_Xor(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(mBuilder.CreateNot(a), b);

			// (A ^ B) & (~A | B) -> ~A & B
			// (B ^ A) & (~A | B) -> ~A & B
			// (A ^ B) & (B | ~A) -> ~A & B
			// (B ^ A) & (B | ~A) -> ~A & B
			if (Match(op1, m_c_Or(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(op0, m_c_Xor(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(mBuilder.CreateNot(a), b);
		}

		if (let res = FoldBooleanAndOr(op0, op1, inst, true, false))
			return ReplaceInstUsesWith(inst, res);

		if (Match(op1, m_OneUse(m_LogicalAnd(m_Value(ref x), m_Value(ref y)))))
		{
			bool isLogical = IsSelectInst(op1);
			if (let v = ReassociateBooleanAndOr(op0, x, y, inst, true, isLogical))
				return ReplaceInstUsesWith(inst, v);
		}
		if (Match(op0, m_OneUse(m_LogicalAnd(m_Value(ref x), m_Value(ref y)))))
		{
			bool isLogical = IsSelectInst(op0);
			if (let v = ReassociateBooleanAndOr(op1, x, y, inst, true, isLogical))
				return ReplaceInstUsesWith(inst, v);
		}

		if (let foldedFCmps = ReassociateFCmps(inst, mBuilder))
			return foldedFCmps;

		if (let castedAnd = FoldCastedBitwiseLogic(inst))
			return castedAnd;

		if (let sel = FoldBinopOfSextBoolToSelect(inst))
			return sel;

		// and(sext(A), B) / and(B, sext(A)) --> A ? B : 0, where A is i1 or <N x i1>.
		// TODO: Move this into foldBinopOfSextBoolToSelect as a more generalized fold
		//       with binop identity constant. But creating a select with non-constant
		//       arm may not be reversible due to poison semantics. Is that a good
		//       canonicalization?
		Value a = null;
		Value b = null;
		if (Match(inst, m_c_And(m_SExt(m_Value(ref a)), m_Value(ref b))) && a.mType.IsIntOrIntVectorOf(1))
			return CreateSelectInstWithUnknownProfile(a, b, Constant.NullValue(ty));

		// Similarly, a 'not' of the bool translates to a swap of the select arms:
		// ~sext(A) & B / B & ~sext(A) --> A ? 0 : B
		if (Match(inst, m_c_And(m_Not(m_SExt(m_Value(ref a))), m_Value(ref b))) && a.mType.IsIntOrIntVectorOf(1))
			return CreateSelectInstWithUnknownProfile(a, Constant.NullValue(ty), b);

		// and(zext(A), B) -> A ? (B & 1) : 0
		if (Match(inst, m_c_And(m_OneUse(m_ZExt(m_Value(ref a))), m_Value(ref b))) && a.mType.IsIntOrIntVectorOf(1))
			return CreateSelectInstWithUnknownProfile(a, mBuilder.CreateAnd(b, ConstantInt.Get(ty, 1)), Constant.NullValue(ty));

		// (-1 + A) & B --> A ? 0 : B where A is 0/1.
		if (Match(inst, m_c_And(m_OneUse(m_Add(m_ZExtOrSelf(m_Value(ref a)), m_AllOnes())), m_Value(ref b))))
		{
			if (a.mType.IsIntOrIntVectorOf(1))
				return CreateSelectInstWithUnknownProfile(a, Constant.NullValue(ty), b);
			if (ComputeKnownBits(a, inst).CountMaxActiveBits <= 1)
				return CreateSelectInstWithUnknownProfile(mBuilder.CreateICmpEQ(a, Constant.NullValue(a.mType)), b, Constant.NullValue(ty));
		}

		// (iN X s>> (N-1)) & Y --> (X s< 0) ? Y : 0 -- with optional sext
		if (Match(inst, m_c_And(m_OneUse(m_SExtOrSelf(m_AShr(m_Value(ref x), m_APIntAllowPoison(ref c)))), m_Value(ref y))) &&
			c.IsValue((uint64)(x.mType.ScalarSizeInBits - 1)))
		{
			let isNeg = mBuilder.CreateIsNeg(x, "isneg");
			return CreateSelectInstWithUnknownProfile(isNeg, y, Constant.NullValue(ty));
		}
		// If there's a 'not' of the shifted value, swap the select operands:
		// ~(iN X s>> (N-1)) & Y --> (X s< 0) ? 0 : Y -- with optional sext
		if (Match(inst, m_c_And(m_OneUse(m_SExtOrSelf(m_Not(m_AShr(m_Value(ref x), m_APIntAllowPoison(ref c))))), m_Value(ref y))) &&
			c.IsValue((uint64)(x.mType.ScalarSizeInBits - 1)))
		{
			let isNeg = mBuilder.CreateIsNeg(x, "isneg");
			return CreateSelectInstWithUnknownProfile(isNeg, Constant.NullValue(ty), y);
		}

		// (~x) & y  -->  ~(x | (~y))  iff that gets rid of inversions
		if (SinkNotIntoOtherHandOfLogicalOp(inst))
			return inst;

		// An and recurrence w/loop invariant step is equivelent to (and start, step)
		PHINode pn = null;
		Value start = null;
		Value step = null;
		if (MatchSimpleRecurrence(inst, ref pn, ref start, ref step) && mTree.Dominates(step, pn))
			return ReplaceInstUsesWith(inst, mBuilder.CreateAnd(start, step));

		if (let r = ReassociateForUses(inst, mBuilder))
			return r;

		if (let canonicalized = CanonicalizeLogicFirst(inst, mBuilder))
			return canonicalized;

		if (let folded = FoldLogicOfIsFPClass(inst, op0, op1))
			return folded;

		if (let res = FoldBinOpOfDisplacedShifts(inst))
			return res;

		if (let res = FoldBitwiseLogicWithIntrinsics(inst, mBuilder))
			return res;

		if (let v = SimplifyAndOrWithOpReplaced(op0, op1, Constant.AllOnesValue(ty), false, this))
			return Instruction.CreateAnd(v, op1);
		if (let v = SimplifyAndOrWithOpReplaced(op1, op0, Constant.AllOnesValue(ty), false, this))
			return Instruction.CreateAnd(op0, v);

		return null;
	}

	/// Given an initial instruction, check to see if it is the root of a
	/// bswap/bitreverse idiom. If so, return the equivalent bswap/bitreverse
	/// intrinsic.
	public Instruction MatchBSwapOrBitReverse(Instruction inst, bool matchBSwaps, bool matchBitReversals)
	{
		let insts = scope List<Instruction>();
		if (!Local.RecognizeBSwapOrBitReverseIdiom(inst, matchBSwaps, matchBitReversals, insts))
			return null;
		let lastInst = insts.PopBack();
		lastInst.RemoveFromParent();

		for (let inst2 in insts)
		{
			inst2.DebugLoc = inst.DebugLoc;
			mWorklist.Push(inst2);
		}
		return lastInst;
	}

	public IntrinsicID? ConvertOrOfShiftsToFunnelShift(Instruction or, List<Value> fShiftArgs)
	{
		// TODO: Can we reduce the code duplication between this and the related
		// rotate matching code under visitSelect and visitTrunc?

		int width = or.mType.ScalarSizeInBits;

		Instruction or0 = null;
		Instruction or1 = null;
		if (!Match(or.GetOperand(0), m_Instruction(ref or0)) || !Match(or.GetOperand(1), m_Instruction(ref or1)))
			return null;

		bool isFshl = true;
		// Sub on LSHR.

		// First, find an or'd pair of opposite shifts:
		// or (lshr ShVal0, ShAmt0), (shl ShVal1, ShAmt1)
		if (IsBinaryOperator(or0) && IsBinaryOperator(or1))
		{
			Value shVal0 = null;
			Value shVal1 = null;
			Value shAmt0 = null;
			Value shAmt1 = null;
			if ((!Match(or0, m_OneUse(m_LogicalShift(m_Value(ref shVal0), m_Value(ref shAmt0))))) ||
				(!Match(or1, m_OneUse(m_LogicalShift(m_Value(ref shVal1), m_Value(ref shAmt1))))) || (or0.mOpcode == or1.mOpcode))
				return null;

			// Canonicalize to or(shl(ShVal0, ShAmt0), lshr(ShVal1, ShAmt1)).
			if (or0.mOpcode == .LShr)
			{
				Swap!(or0, or1);
				Swap!(shVal0, shVal1);
				Swap!(shAmt0, shAmt1);
			}

			// Match the shift amount operands for a funnel shift pattern. This always
			// matches a subtraction on the R operand.
			Value MatchShiftAmount(Value l, Value r, int width)
			{
				// Check for constant shift amounts that sum to the bitwidth.
				APInt li = default;
				APInt ri = default;
				if (Match(l, m_APIntAllowPoison(ref li)) && Match(r, m_APIntAllowPoison(ref ri)))
				{
					if (li.ULt((uint64)width) && ri.ULt((uint64)width) && (li + ri).IsValue((uint64)width))
						return ConstantInt.Get(l.mType, li);
				}

				Constant lc = null;
				Constant rc = null;
				if (Match(l, m_Constant(ref lc)) && Match(r, m_Constant(ref rc)) &&
					Match(l, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(width, (uint64)width))) &&
					Match(r, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(width, (uint64)width))) &&
					Match(ConstantExpr.Add(lc, rc), m_SpecificIntAllowPoison((uint64)width)))
					return Constant.MergeUndefsWith(lc, rc);

				// (shl ShVal, X) | (lshr ShVal, (Width - x)) iff X < Width.
				// We limit this to X < Width in case the backend re-expands the
				// intrinsic, and has to reintroduce a shift modulo operation (InstCombine
				// might remove it after this fold). This still doesn't guarantee that the
				// final codegen will match this original pattern.
				if (Match(r, m_OneUse(m_Sub(m_SpecificInt((uint64)width), m_Specific(l)))))
				{
					let knownL = ComputeKnownBits(l, or);
					return knownL.MaxValue.ULt((uint64)width) ? l : null;
				}

				// For non-constant cases, the following patterns currently only work for
				// rotation patterns.
				// TODO: Add general funnel-shift compatible patterns.
				if (shVal0 != shVal1)
					return null;

				// For non-constant cases we don't support non-pow2 shift masks.
				// TODO: Is it worth matching urem as well?
				if (!MathExtras.IsPowerOf2((uint64)width))
					return null;

				// The shift amount may be masked with negation:
				// (shl ShVal, (X & (Width - 1))) | (lshr ShVal, ((-X) & (Width - 1)))
				Value x = null;
				int mask = width - 1;
				if (Match(l, m_And(m_Value(ref x), m_SpecificInt((uint64)mask))) &&
					Match(r, m_And(m_Neg(m_Specific(x)), m_SpecificInt((uint64)mask))))
					return x;

				// (shl ShVal, X) | (lshr ShVal, ((-X) & (Width - 1)))
				if (Match(r, m_And(m_Neg(m_Specific(l)), m_SpecificInt((uint64)mask))))
					return l;

				// Similar to above, but the shift amount may be extended after masking,
				// so return the extended value as the parameter for the intrinsic.
				if (Match(l, m_ZExt(m_And(m_Value(ref x), m_SpecificInt((uint64)mask)))) &&
					Match(r, m_And(m_Neg(m_ZExt(m_And(m_Specific(x), m_SpecificInt((uint64)mask)))), m_SpecificInt((uint64)mask))))
					return l;

				if (Match(l, m_ZExt(m_And(m_Value(ref x), m_SpecificInt((uint64)mask)))) &&
					Match(r, m_ZExt(m_And(m_Neg(m_Specific(x)), m_SpecificInt((uint64)mask)))))
					return l;

				return null;
			}

			var shAmt = MatchShiftAmount(shAmt0, shAmt1, width);
			if (shAmt == null)
			{
				shAmt = MatchShiftAmount(shAmt1, shAmt0, width);
				isFshl = false;
				// Sub on SHL.
			}
			if (shAmt == null)
				return null;

			fShiftArgs.AddRange(scope Value[](shVal0, shVal1, shAmt));
		}
		else if (IsZExtInst(or0) || IsZExtInst(or1))
		{
			// If there are two 'or' instructions concat variables in opposite order:
			//
			// Slot1 and Slot2 are all zero bits.
			// | Slot1 | Low | Slot2 | High |
			// LowHigh = or (shl (zext Low), ZextLowShlAmt), (zext High)
			// | Slot2 | High | Slot1 | Low |
			// HighLow = or (shl (zext High), ZextHighShlAmt), (zext Low)
			//
			// the latter 'or' can be safely convert to
			// -> HighLow = fshl LowHigh, LowHigh, ZextHighShlAmt
			// if ZextLowShlAmt + ZextHighShlAmt == Width.
			if (!IsZExtInst(or1))
				Swap!(or0, or1);

			Value high = null;
			Value zextHigh = null;
			Value low = null;
			APInt zextHighShlAmt = default;
			if (!Match(or0, m_OneUse(m_Shl(m_Value(ref zextHigh), m_APInt(ref zextHighShlAmt)))))
				return null;

			if ((!Match(or1, m_ZExt(m_Value(ref low)))) || (!Match(zextHigh, m_ZExt(m_Value(ref high)))))
				return null;

			int highSize = high.mType.ScalarSizeInBits;
			int lowSize = low.mType.ScalarSizeInBits;
			// Make sure High does not overlap with Low and most significant bits of
			// High aren't shifted out.
			if (zextHighShlAmt.ULt((uint64)lowSize) || zextHighShlAmt.UGt((uint64)(width - highSize)))
				return null;

			for (let u in zextHigh.Users)
			{
				Value x = null;
				Value y = null;
				if (!Match(u, m_Or(m_Value(ref x), m_Value(ref y))))
					continue;

				if (!IsZExtInst(y))
					Swap!(x, y);

				APInt zextLowShlAmt = default;
				if ((!Match(x, m_Shl(m_Specific(or1), m_APInt(ref zextLowShlAmt)))) || !Match(y, m_Specific(zextHigh)) || !mTree.Dominates(u, or))
					continue;

				// HighLow is good concat. If sum of two shifts amount equals to Width,
				// LowHigh must also be a good concat.
				if (!(zextLowShlAmt + zextHighShlAmt).IsValue((uint64)width))
					continue;

				// Low must not overlap with High and most significant bits of Low must
				// not be shifted out.

				// We cannot reuse the result if it may produce poison.
				// Drop poison generating flags in the expression tree.
				// Or
				((Instruction)u).DropPoisonGeneratingFlags();
				// Shl
				((Instruction)x).DropPoisonGeneratingFlags();

				fShiftArgs.AddRange(scope Value[](u, u, ConstantInt.Get(or0.mType, zextHighShlAmt)));
				break;
			}
		}

		if (fShiftArgs.IsEmpty)
			return null;

		IntrinsicID iid = (isFshl ? IntrinsicID.Fshl : IntrinsicID.Fshr);
		return iid;
	}

	/// We have an expression of the form (A & C) | (B & D). If A is a scalar or
	/// vector composed of all-zeros or all-ones values and is the bitwise 'not' of
	/// B, it can be used as the condition operand of a select instruction.
	/// We will detect (A & C) | ~(B | D) when the flag ABIsTheSame enabled.
	public Value GetSelectCondition(Value a, Value b, bool abIsTheSame)
	{
		var a;
		// We may have peeked through bitcasts in the caller.
		// Exit immediately if we don't have (vector) integer types.
		let ty = a.mType;
		if (!ty.IsIntOrIntVector || !b.mType.IsIntOrIntVector)
			return null;

		// If A is the 'not' operand of B and has enough signbits, we have our answer.
		if (abIsTheSame ? a == b : Match(b, m_Not(m_Specific(a))))
		{
			// If these are scalars or vectors of i1, A can be used directly.
			if (ty.IsIntOrIntVectorOf(1))
				return a;

			// If we look through a vector bitcast, the caller will bitcast the operands
			// to match the condition's number of bits (N x i1).
			// To make this poison-safe, disallow bitcast from wide element to narrow
			// element. That could allow poison in lanes where it was not present in the
			// original code.
			a = InstCombiner.PeekThroughBitcast(a);
			if (a.mType.IsIntOrIntVector)
			{
				int numSignBits = ComputeNumSignBits(a);
				if ((numSignBits == a.mType.ScalarSizeInBits) && (numSignBits <= ty.ScalarSizeInBits))
					return mBuilder.CreateTrunc(a, CmpInst.ResultType(a.mType));
			}
			return null;
		}

		// TODO: add support for sext and constant case
		if (abIsTheSame)
			return null;

		// If both operands are constants, see if the constants are inverse bitmasks.
		Constant aConst = null;
		Constant bConst = null;
		if (Match(a, m_Constant(ref aConst)) && Match(b, m_Constant(ref bConst)))
		{
			if ((aConst == ConstantExpr.Not(bConst)) && (ComputeNumSignBits(a) == ty.ScalarSizeInBits))
				return mBuilder.CreateZExtOrTrunc(a, CmpInst.ResultType(ty));
		}

		// Look for more complex patterns. The 'not' op may be hidden behind various
		// casts. Look through sexts and bitcasts to find the booleans.
		Value cond = null;
		Value notB = null;
		if (Match(a, m_SExt(m_Value(ref cond))) && cond.mType.IsIntOrIntVectorOf(1))
		{
			// A = sext i1 Cond; B = sext (not (i1 Cond))
			if (Match(b, m_SExt(m_Not(m_Specific(cond)))))
				return cond;

			// A = sext i1 Cond; B = not ({bitcast} (sext (i1 Cond)))
			// TODO: The one-use checks are unnecessary or misplaced. If the caller
			//       checked for uses on logic ops/casts, that should be enough to
			//       make this transform worthwhile.
			if (Match(b, m_OneUse(m_Not(m_Value(ref notB)))))
			{
				notB = InstCombiner.PeekThroughBitcast(notB, true);
				if (Match(notB, m_SExt(m_Specific(cond))))
					return cond;
			}
		}

		// All scalar (and most vector) possibilities should be handled now.
		// Try more matches that only apply to non-splat constant vectors.
		if (!ty.IsVector)
			return null;

		// If both operands are xor'd with constants using the same sexted boolean
		// operand, see if the constants are inverse bitmasks.
		// TODO: Use ConstantExpr::getNot()?
		if (Match(a, m_Xor(m_SExt(m_Value(ref cond)), m_Constant(ref aConst))) &&
			Match(b, m_Xor(m_SExt(m_Specific(cond)), m_Constant(ref bConst))) && cond.mType.IsIntOrIntVectorOf(1) &&
			AreInverseVectorBitmasks(aConst, bConst))
		{
			aConst = ConstantExpr.Trunc(aConst, CmpInst.ResultType(ty));
			return mBuilder.CreateXor(cond, aConst);
		}
		return null;
	}

	/// We have an expression of the form (A & B) | (C & D). Try to simplify this
	/// to "A' ? B : D", where A' is a boolean or vector of booleans.
	/// When InvertFalseVal is set to true, we try to match the pattern
	/// where we have peeked through a 'not' op and A and C are the same:
	/// (A & B) | ~(A | D) --> (A & B) | (~A & ~D) --> A' ? B : ~D
	public Value MatchSelectFromAndOr(Value a, Value b, Value c, Value d, bool invertFalseVal = false)
	{
		var a;
		var c;
		var d;
		// The potential condition of the select may be bitcasted. In that case, look
		// through its bitcast and the corresponding bitcast of the 'not' condition.
		let origType = a.mType;
		a = InstCombiner.PeekThroughBitcast(a, true);
		c = InstCombiner.PeekThroughBitcast(c, true);
		if (let cond = GetSelectCondition(a, c, invertFalseVal))
		{
			// ((bc Cond) & B) | ((bc ~Cond) & D) --> bc (select Cond, (bc B), (bc D))
			// If this is a vector, we may need to cast to match the condition's length.
			// The bitcasts will either all exist or all not exist. The builder will
			// not create unnecessary casts if the types already match.
			var selTy = a.mType;
			if (let vecTy = cond.mType.AsVector)
			{
				// For a fixed or scalable vector get N from <{vscale x} N x iM>
				int elts = vecTy.ElementCount;
				// For a fixed or scalable vector, get the size in bits of N x iM; for a
				// scalar this is just M.
				int selEltSize = (int)((uint64)selTy.PrimitiveSizeInBits);
				let eltTy = mBuilder.mContext.GetInt(selEltSize / elts);
				selTy = IRType.Vector(eltTy, vecTy.ElementCount);
			}
			let bitcastB = mBuilder.CreateBitCast(b, selTy);
			if (invertFalseVal)
				d = mBuilder.CreateNot(d);
			let bitcastD = mBuilder.CreateBitCast(d, selTy);
			let select = mBuilder.CreateSelect(cond, bitcastB, bitcastD);
			return mBuilder.CreateBitCast(select, origType);
		}

		return null;
	}

	/// Fold (icmp)&(icmp) or (icmp)|(icmp) if possible.
	/// If IsLogical is true, then the and/or is in select form and the transform
	/// must be poison-safe.
	public Value FoldAndOrOfICmps(CmpInst lhs, CmpInst rhs, Instruction inst, bool isAnd, bool isLogical = false)
	{
		let q = mSQ.GetWithInstruction(inst);

		CmpPredicate predL = lhs.mPredicate;
		CmpPredicate predR = rhs.mPredicate;
		var lhs0 = lhs.GetOperand(0);
		let rhs0 = rhs.GetOperand(0);
		var lhs1 = lhs.GetOperand(1);
		let rhs1 = rhs.GetOperand(1);

		APInt lhsc = default;
		APInt rhsc = default;
		Match(lhs1, m_APInt(ref lhsc));
		Match(rhs1, m_APInt(ref rhsc));

		// (icmp1 A, B) | (icmp2 A, B) --> (icmp3 A, B)
		// (icmp1 A, B) & (icmp2 A, B) --> (icmp3 A, B)
		if (CmpInstAnalysis.PredicatesFoldable(predL, predR))
		{
			if ((lhs0 == rhs1) && (lhs1 == rhs0))
			{
				predL = predL.Swapped;
				Swap!(lhs0, lhs1);
			}
			if ((lhs0 == rhs0) && (lhs1 == rhs1))
			{
				int code = isAnd ? CmpInstAnalysis.GetICmpCode(predL) & CmpInstAnalysis.GetICmpCode(predR) : CmpInstAnalysis.GetICmpCode(predL) | CmpInstAnalysis.GetICmpCode(predR);
				bool isSigned = lhs.mPredicate.IsSigned || rhs.mPredicate.IsSigned;
				return GetNewICmpValue(code, isSigned, lhs0, lhs1, mBuilder);
			}
		}

		if (let v = FoldAndOrOfICmpEqConstantAndICmp(lhs, rhs, isAnd, isLogical, mBuilder))
			return v;
		// We can treat logical like bitwise here, because both operands are used on
		// the LHS, and as such poison from both will propagate.
		if (let v = FoldAndOrOfICmpEqConstantAndICmp(rhs, lhs, isAnd, false, mBuilder))
			return v;

		if (let v = FoldAndOrOfICmpsWithConstEq(lhs, rhs, isAnd, isLogical, mBuilder, q, inst))
			return v;
		// We can convert this case to bitwise and, because both operands are used
		// on the LHS, and as such poison from both will propagate.
		if (let v = FoldAndOrOfICmpsWithConstEq(rhs, lhs, isAnd, false, mBuilder, q, inst))
		{
			// If RHS is still used, we should drop samesign flag.
			if (isLogical && rhs.HasSameSign && (!!rhs.HasUses))
			{
				rhs.SetSameSign(false);
				AddToWorklist(rhs);
			}
			return v;
		}

		if (let v = FoldIsPowerOf2OrZero(lhs, rhs, isAnd, mBuilder, this))
			return v;
		if (let v = FoldIsPowerOf2OrZero(rhs, lhs, isAnd, mBuilder, this))
			return v;

		// TODO: One of these directions is fine with logical and/or, the other could
		// be supported by inserting freeze.
		if (!isLogical)
		{
			// E.g. (icmp slt x, 0) | (icmp sgt x, n) --> icmp ugt x, n
			// E.g. (icmp sge x, 0) & (icmp slt x, n) --> icmp ult x, n
			if (let v = SimplifyRangeCheck(lhs, rhs, !isAnd))
				return v;

			// E.g. (icmp sgt x, n) | (icmp slt x, 0) --> icmp ugt x, n
			// E.g. (icmp slt x, n) & (icmp sge x, 0) --> icmp ult x, n
			if (let v = SimplifyRangeCheck(rhs, lhs, !isAnd))
				return v;
		}

		// TODO: Add conjugated or fold, check whether it is safe for logical and/or.
		if (isAnd && !isLogical)
		{
			if (let v = FoldSignedTruncationCheck(lhs, rhs, inst, mBuilder))
				return v;
		}

		if (let v = FoldIsPowerOf2(lhs, rhs, isAnd, mBuilder, this))
			return v;

		if (let v = FoldPowerOf2AndShiftedMask(lhs, rhs, isAnd, mBuilder))
			return v;

		// TODO: Verify whether this is safe for logical and/or.
		if (!isLogical)
		{
			if (let x = FoldUnsignedUnderflowCheck(lhs, rhs, isAnd, q, mBuilder))
				return x;
			if (let x = FoldUnsignedUnderflowCheck(rhs, lhs, isAnd, q, mBuilder))
				return x;
		}

		// (icmp ne A, 0) | (icmp ne B, 0) --> (icmp ne (A|B), 0)
		// (icmp eq A, 0) & (icmp eq B, 0) --> (icmp eq (A|B), 0)
		// TODO: Remove this and below when foldLogOpOfMaskedICmps can handle undefs.
		if ((predL == (isAnd ? CmpPredicate.IEQ : CmpPredicate.INE)) && (predL == predR) && Match(lhs1, m_ZeroInt()) && Match(rhs1, m_ZeroInt()) &&
			(lhs0.mType == rhs0.mType) && (!isLogical || IsGuaranteedNotToBePoison(rhs0)))
		{
			let newOr = mBuilder.CreateOr(lhs0, rhs0);
			return mBuilder.CreateICmp(predL, newOr, Constant.NullValue(newOr.mType));
		}

		// (icmp ne A, -1) | (icmp ne B, -1) --> (icmp ne (A&B), -1)
		// (icmp eq A, -1) & (icmp eq B, -1) --> (icmp eq (A&B), -1)
		if ((predL == (isAnd ? CmpPredicate.IEQ : CmpPredicate.INE)) && (predL == predR) && Match(lhs1, m_AllOnes()) && Match(rhs1, m_AllOnes()) &&
			(lhs0.mType == rhs0.mType) && (!isLogical || IsGuaranteedNotToBePoison(rhs0)))
		{
			let newAnd = mBuilder.CreateAnd(lhs0, rhs0);
			return mBuilder.CreateICmp(predL, newAnd, Constant.AllOnesValue(lhs0.mType));
		}

		if (!isLogical)
		{
			if (let v = FoldAndOrOfICmpsWithPow2AndWithZero(mBuilder, lhs, rhs, isAnd, q))
				return v;
		}

		// This only handles icmp of constants: (icmp1 A, C1) | (icmp2 B, C2).
		if (lhsc.IsNone || rhsc.IsNone)
			return null;

		// (trunc x) == C1 & (and x, CA) == C2 -> (and x, CA|CMAX) == C1|C2
		// (trunc x) != C1 | (and x, CA) != C2 -> (and x, CA|CMAX) != C1|C2
		// where CMAX is the all ones value for the truncated type,
		// iff the lower bits of C2 and CA are zero.
		if ((predL == (isAnd ? CmpPredicate.IEQ : CmpPredicate.INE)) && (predL == predR) && lhs.HasOneUse && rhs.HasOneUse)
		{
			Value v = null;
			APInt andC = default;
			APInt smallC = default;
			APInt bigC = default;

			// (trunc x) == C1 & (and x, CA) == C2
			// (and x, CA) == C2 & (trunc x) == C1
			if (Match(rhs0, m_Trunc(m_Value(ref v))) && Match(lhs0, m_And(m_Specific(v), m_APInt(ref andC))))
			{
				smallC = rhsc;
				bigC = lhsc;
			}
			else if (Match(lhs0, m_Trunc(m_Value(ref v))) && Match(rhs0, m_And(m_Specific(v), m_APInt(ref andC))))
			{
				smallC = lhsc;
				bigC = rhsc;
			}

			if (!smallC.IsNone && !bigC.IsNone)
			{
				int bigBitSize = bigC.Width;
				int smallBitSize = smallC.Width;

				// Check that the low bits are zero.
				let low = APInt.LowBitsSet(bigBitSize, smallBitSize);
				if ((low & andC).IsZero && (low & bigC).IsZero)
				{
					let newAnd = mBuilder.CreateAnd(v, low | andC);
					let n = smallC.ZExt(bigBitSize) | bigC;
					let newVal = ConstantInt.Get(newAnd.mType, n);
					return mBuilder.CreateICmp(predL, newAnd, newVal);
				}
			}
		}

		// Match naive pattern (and its inverted form) for checking if two values
		// share same sign. An example of the pattern:
		// (icmp slt (X & Y), 0) | (icmp sgt (X | Y), -1) -> (icmp sgt (X ^ Y), -1)
		// Inverted form (example):
		// (icmp slt (X | Y), 0) & (icmp sgt (X & Y), -1) -> (icmp slt (X ^ Y), 0)
		bool trueIfSignedL = false;
		bool trueIfSignedR = false;
		if (IsSignBitCheck(predL, lhsc, ref trueIfSignedL) && IsSignBitCheck(predR, rhsc, ref trueIfSignedR) && (rhs.HasOneUse || lhs.HasOneUse))
		{
			Value x = null;
			Value y = null;
			if (isAnd)
			{
				if ((trueIfSignedL && !trueIfSignedR && Match(lhs0, m_Or(m_Value(ref x), m_Value(ref y))) &&
					Match(rhs0, m_c_And(m_Specific(x), m_Specific(y)))) ||
					(!trueIfSignedL && trueIfSignedR && Match(lhs0, m_And(m_Value(ref x), m_Value(ref y))) &&
					Match(rhs0, m_c_Or(m_Specific(x), m_Specific(y)))))
				{
					let newXor = mBuilder.CreateXor(x, y);
					return mBuilder.CreateIsNeg(newXor);
				}
			}
			else
			{
				if ((trueIfSignedL && !trueIfSignedR && Match(lhs0, m_And(m_Value(ref x), m_Value(ref y))) &&
					Match(rhs0, m_c_Or(m_Specific(x), m_Specific(y)))) ||
					(!trueIfSignedL && trueIfSignedR && Match(lhs0, m_Or(m_Value(ref x), m_Value(ref y))) &&
					Match(rhs0, m_c_And(m_Specific(x), m_Specific(y)))))
				{
					let newXor = mBuilder.CreateXor(x, y);
					return mBuilder.CreateIsNotNeg(newXor);
				}
			}
		}

		// (X & ExpMask) != 0 && (X & ExpMask) != ExpMask -> isnormal(X)
		// (X & ExpMask) == 0 || (X & ExpMask) == ExpMask -> !isnormal(X)
		Value x = null;
		APInt maskC = default;
		if ((lhs0 == rhs0) && (predL == predR) && (predL == (isAnd ? CmpPredicate.INE : CmpPredicate.IEQ)) &&
			!inst.Func.HasFnAttribute(.NoImplicitFloat) && lhs.HasOneUse && rhs.HasOneUse &&
			Match(lhs0, m_And(m_ElementWiseBitCast(m_Value(ref x)), m_APInt(ref maskC))) && x.mType.ScalarType.IsIEEELikeFPTy &&
			(APFloat(x.mType.ScalarType.FloatKind, maskC).IsInfinity && !APFloat(x.mType.ScalarType.FloatKind, maskC).IsNegative) &&
			((lhsc.IsZero && (rhsc == maskC)) || (rhsc.IsZero && (lhsc == maskC))))
			return mBuilder.CreateIsFPClass(x, isAnd ? .Normal : (~FPClassTest.Normal) & .All);

		return FoldAndOrOfICmpsUsingRanges(lhs, rhs, isAnd);
	}

	/// If IsLogical is true, then the and/or is in select form and the transform
	/// must be poison-safe.
	public Value FoldBooleanAndOr(Value lhs, Value rhs, Instruction inst, bool isAnd, bool isLogical)
	{
		if (!lhs.mType.IsIntOrIntVectorOf(1))
			return null;

		// handle (roughly):
		// (icmp ne (A & B), C) | (icmp ne (A & D), E)
		// (icmp eq (A & B), C) & (icmp eq (A & D), E)
		if (let v = FoldLogOpOfMaskedICmps(lhs, rhs, isAnd, isLogical, mBuilder, mSQ.GetWithInstruction(inst)))
			return v;

		if (let lhsCmp = AsICmpInst(lhs))
		{
			if (let rhsCmp = AsICmpInst(rhs))
			{
				if (let res = FoldAndOrOfICmps(lhsCmp, rhsCmp, inst, isAnd, isLogical))
					return res;
			}
		}

		if (let lhsCmp = AsFCmpInst(lhs))
		{
			if (let rhsCmp = AsFCmpInst(rhs))
			{
				if (let res = FoldLogicOfFCmps(lhsCmp, rhsCmp, isAnd, isLogical))
					return res;
			}
		}

		if (let res = FoldEqOfParts(lhs, rhs, isAnd))
			return res;

		return null;
	}

	public Value FoldDisjointOr(Value lhs, Value rhs)
	{
		if (let res = FoldBitmaskMul(lhs, rhs, mBuilder))
			return res;
		if (let res = FoldIntegerRepackThroughZExt(lhs, rhs, mBuilder))
			return res;

		return null;
	}

	public Value ReassociateDisjointOr(Value lhs, Value rhs)
	{
		Value x = null;
		Value y = null;
		if (Match(rhs, m_OneUse(m_DisjointOr(m_Value(ref x), m_Value(ref y)))))
		{
			if (let res = FoldDisjointOr(lhs, x))
				return mBuilder.CreateOr(res, y, "", true);
			if (let res = FoldDisjointOr(lhs, y))
				return mBuilder.CreateOr(res, x, "", true);
		}

		if (Match(lhs, m_OneUse(m_DisjointOr(m_Value(ref x), m_Value(ref y)))))
		{
			if (let res = FoldDisjointOr(x, rhs))
				return mBuilder.CreateOr(res, y, "", true);
			if (let res = FoldDisjointOr(y, rhs))
				return mBuilder.CreateOr(res, x, "", true);
		}

		return null;
	}

	// FIXME: We use commutative matchers (m_c_*) for some, but not all, matches
	// here. We should standardize that construct where it is needed or choose some
	// other way to ensure that commutated variants of patterns are not missed.
	public Instruction VisitOr(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyOrInst(inst.GetOperand(0), inst.GetOperand(1), mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		// See if we can simplify any instructions used by the instruction whose sole
		// purpose is to compute bits we don't care about.
		if (SimplifyDemandedInstructionBits(inst))
			return inst;

		// Do this before using distributive laws to catch simple and/or/not patterns.
		if (let xor = FoldOrToXor(inst, mBuilder))
			return xor;

		if (let x = FoldComplexAndOrPatterns(inst, mBuilder))
			return x;

		if (let x = FoldIntegerPackFromVector(inst, mBuilder, mLayout))
			return x;

		// (A & B) | (C & D) -> A ^ D where A == ~C && B == ~D
		// (A & B) | (C & D) -> A ^ C where A == ~D && B == ~C
		if (let v = FoldOrOfInversions(inst, mBuilder))
			return ReplaceInstUsesWith(inst, v);

		// (A&B)|(A&C) -> A&(B|C) etc
		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		let ty = inst.mType;
		if (ty.IsIntOrIntVectorOf(1))
		{
			if (let si0 = AsSelectInst(op0))
			{
				if (let r = FoldAndOrOfSelectUsingImpliedCond(op1, si0, false))
					return r;
			}
			if (let si1 = AsSelectInst(op1))
			{
				if (let r = FoldAndOrOfSelectUsingImpliedCond(op0, si1, false))
					return r;
			}
		}

		if (let foldedLogic = FoldBinOpIntoSelectOrPhi(inst))
			return foldedLogic;

		if (let foldedLogic = FoldBinOpSelectBinOp(inst))
			return foldedLogic;

		if (let bitOp = MatchBSwapOrBitReverse(inst, true, true))
			return bitOp;

		if (let funnel = MatchFunnelShift(inst, this))
			return funnel;

		if (let concat = MatchOrConcat(inst, mBuilder))
			return ReplaceInstUsesWith(inst, concat);

		if (let r = FoldBinOpShiftWithShift(inst))
			return r;

		if (let r = TryFoldInstWithCtpopWithNot(inst))
			return r;

		if (inst.IsDisjoint)
		{
			if (let r = FoldAddLikeCommutative(inst.GetOperand(0), inst.GetOperand(1), true, true))
				return r;
			if (let r = FoldAddLikeCommutative(inst.GetOperand(1), inst.GetOperand(0), true, true))
				return r;

			if (let res = FoldDisjointOr(inst.GetOperand(0), inst.GetOperand(1)))
				return ReplaceInstUsesWith(inst, res);

			if (let res = ReassociateDisjointOr(inst.GetOperand(0), inst.GetOperand(1)))
				return ReplaceInstUsesWith(inst, res);
		}

		Value x = null;
		Value y = null;
		APInt cv = default;
		if (Match(inst, m_c_Or(m_OneUse(m_Xor(m_Value(ref x), m_APInt(ref cv))), m_Value(ref y))) && !cv.IsAllOnes &&
			MaskedValueIsZero(y, cv, inst))
		{
			// (X ^ C) | Y -> (X | Y) ^ C iff Y & C == 0
			// The check for a 'not' op is for efficiency (if Y is known zero --> ~X).
			let or = mBuilder.CreateOr(x, y);
			return Instruction.CreateXor(or, ConstantInt.Get(ty, cv));
		}

		// If the operands have no common bits set:
		// or (mul X, Y), X --> add (mul X, Y), X --> mul X, (Y + 1)
		if (Match(inst, m_c_DisjointOr(m_OneUse(m_Mul(m_Value(ref x), m_Value(ref y))), m_Deferred(ref x))))
		{
			let incrementY = mBuilder.CreateAdd(y, ConstantInt.Get(ty, 1));
			return Instruction.CreateMul(x, incrementY);
		}

		// (A & C) | (B & D)
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		if (Match(op0, m_And(m_Value(ref a), m_Value(ref c))) && Match(op1, m_And(m_Value(ref b), m_Value(ref d))))
		{
			// (A & C0) | (B & C1)
			APInt c0 = default;
			APInt c1 = default;
			if (Match(c, m_APInt(ref c0)) && Match(d, m_APInt(ref c1)))
			{
				Value x = null;
				if (c0 == (~c1))
				{
					// ((X | B) & MaskC) | (B & ~MaskC) -> (X & MaskC) | B
					if (Match(a, m_c_Or(m_Value(ref x), m_Specific(b))))
						return Instruction.CreateOr(mBuilder.CreateAnd(x, c0), b);
					// (A & MaskC) | ((X | A) & ~MaskC) -> (X & ~MaskC) | A
					if (Match(b, m_c_Or(m_Specific(a), m_Value(ref x))))
						return Instruction.CreateOr(mBuilder.CreateAnd(x, c1), a);

					// ((X ^ B) & MaskC) | (B & ~MaskC) -> (X & MaskC) ^ B
					if (Match(a, m_c_Xor(m_Value(ref x), m_Specific(b))))
						return Instruction.CreateXor(mBuilder.CreateAnd(x, c0), b);
					// (A & MaskC) | ((X ^ A) & ~MaskC) -> (X & ~MaskC) ^ A
					if (Match(b, m_c_Xor(m_Specific(a), m_Value(ref x))))
						return Instruction.CreateXor(mBuilder.CreateAnd(x, c1), a);
				}

				if ((c0 & c1).IsZero)
				{
					// ((X | B) & C0) | (B & C1) --> (X | B) & (C0 | C1)
					// iff (C0 & C1) == 0 and (X & ~C0) == 0
					if (Match(a, m_c_Or(m_Value(ref x), m_Specific(b))) && MaskedValueIsZero(x, ~c0, inst))
					{
						let c01 = ConstantInt.Get(ty, c0 | c1);
						return Instruction.CreateAnd(a, c01);
					}
					// (A & C0) | ((X | A) & C1) --> (X | A) & (C0 | C1)
					// iff (C0 & C1) == 0 and (X & ~C1) == 0
					if (Match(b, m_c_Or(m_Value(ref x), m_Specific(a))) && MaskedValueIsZero(x, ~c1, inst))
					{
						let c01 = ConstantInt.Get(ty, c0 | c1);
						return Instruction.CreateAnd(b, c01);
					}
					// ((X | C2) & C0) | ((X | C3) & C1) --> (X | C2 | C3) & (C0 | C1)
					// iff (C0 & C1) == 0 and (C2 & ~C0) == 0 and (C3 & ~C1) == 0.
					APInt c2 = default;
					APInt c3 = default;
					if (Match(a, m_Or(m_Value(ref x), m_APInt(ref c2))) && Match(b, m_Or(m_Specific(x), m_APInt(ref c3))) && (c2 & (~c0)).IsZero &&
						(c3 & (~c1)).IsZero)
					{
						let or = mBuilder.CreateOr(x, c2 | c3, "bitfield");
						let c01 = ConstantInt.Get(ty, c0 | c1);
						return Instruction.CreateAnd(or, c01);
					}
				}
			}

			// Don't try to form a select if it's unlikely that we'll get rid of at
			// least one of the operands. A select is generally more expensive than the
			// 'or' that it is replacing.
			if (op0.HasOneUse || op1.HasOneUse)
			{
				// (Cond & C) | (~Cond & D) -> Cond ? C : D, and commuted variants.
				if (let v = MatchSelectFromAndOr(a, c, b, d))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(a, c, d, b))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(c, a, b, d))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(c, a, d, b))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(b, d, a, c))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(b, d, c, a))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(d, b, a, c))
					return ReplaceInstUsesWith(inst, v);
				if (let v = MatchSelectFromAndOr(d, b, c, a))
					return ReplaceInstUsesWith(inst, v);
			}
		}

		if (Match(op0, m_And(m_Value(ref a), m_Value(ref c))) && Match(op1, m_Not(m_Or(m_Value(ref b), m_Value(ref d)))) &&
			(op0.HasOneUse || op1.HasOneUse))
		{
			// (Cond & C) | ~(Cond | D) -> Cond ? C : ~D
			if (let v = MatchSelectFromAndOr(a, c, b, d, true))
				return ReplaceInstUsesWith(inst, v);
			if (let v = MatchSelectFromAndOr(a, c, d, b, true))
				return ReplaceInstUsesWith(inst, v);
			if (let v = MatchSelectFromAndOr(c, a, b, d, true))
				return ReplaceInstUsesWith(inst, v);
			if (let v = MatchSelectFromAndOr(c, a, d, b, true))
				return ReplaceInstUsesWith(inst, v);
		}

		// (A ^ B) | ((B ^ C) ^ A) -> (A ^ B) | C
		if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))))
		{
			if (Match(op1, m_c_Xor(m_c_Xor(m_Specific(b), m_Value(ref c)), m_Specific(a))) ||
				Match(op1, m_c_Xor(m_c_Xor(m_Specific(a), m_Value(ref c)), m_Specific(b))))
				return Instruction.CreateOr(op0, c);
		}

		// ((B ^ C) ^ A) | (A ^ B) -> (A ^ B) | C
		if (Match(op1, m_Xor(m_Value(ref a), m_Value(ref b))))
		{
			if (Match(op0, m_c_Xor(m_c_Xor(m_Specific(b), m_Value(ref c)), m_Specific(a))) ||
				Match(op0, m_c_Xor(m_c_Xor(m_Specific(a), m_Value(ref c)), m_Specific(b))))
				return Instruction.CreateOr(op1, c);
		}

		if (let deMorgan = MatchDeMorgansLaws(inst, this))
			return deMorgan;

		// Canonicalize xor to the RHS.
		bool swappedForXor = false;
		if (Match(op0, m_Xor(m_Value(), m_Value())))
		{
			Swap!(op0, op1);
			swappedForXor = true;
		}

		if (Match(op1, m_Xor(m_Value(ref a), m_Value(ref b))))
		{
			// (A | ?) | (A ^ B) --> (A | ?) | B
			// (B | ?) | (A ^ B) --> (B | ?) | A
			if (Match(op0, m_c_Or(m_Specific(a), m_Value())))
				return Instruction.CreateOr(op0, b);
			if (Match(op0, m_c_Or(m_Specific(b), m_Value())))
				return Instruction.CreateOr(op0, a);

			// (A & B) | (A ^ B) --> A | B
			// (B & A) | (A ^ B) --> A | B
			if (Match(op0, m_c_And(m_Specific(a), m_Specific(b))))
				return Instruction.CreateOr(a, b);

			// ~A | (A ^ B) --> ~(A & B)
			// ~B | (A ^ B) --> ~(A & B)
			// The swap above should always make Op0 the 'not'.
			if ((op0.HasOneUse || op1.HasOneUse) && (Match(op0, m_Not(m_Specific(a))) || Match(op0, m_Not(m_Specific(b)))))
				return Instruction.CreateNot(mBuilder.CreateAnd(a, b));

			// Same as above, but peek through an 'and' to the common operand:
			// ~(A & ?) | (A ^ B) --> ~((A & ?) & B)
			// ~(B & ?) | (A ^ B) --> ~((B & ?) & A)
			Instruction and = null;
			if ((op0.HasOneUse || op1.HasOneUse) && Match(op0, m_Not(m_Instruction(ref and, m_c_And(m_Specific(a), m_Value())))))
				return Instruction.CreateNot(mBuilder.CreateAnd(and, b));
			if ((op0.HasOneUse || op1.HasOneUse) && Match(op0, m_Not(m_Instruction(ref and, m_c_And(m_Specific(b), m_Value())))))
				return Instruction.CreateNot(mBuilder.CreateAnd(and, a));

			// (~A | C) | (A ^ B) --> ~(A & B) | C
			// (~B | C) | (A ^ B) --> ~(A & B) | C
			if (op0.HasOneUse && op1.HasOneUse &&
				(Match(op0, m_c_Or(m_Not(m_Specific(a)), m_Value(ref c))) || Match(op0, m_c_Or(m_Not(m_Specific(b)), m_Value(ref c)))))
			{
				let nand = mBuilder.CreateNot(mBuilder.CreateAnd(a, b), "nand");
				return Instruction.CreateOr(nand, c);
			}
		}

		if (swappedForXor)
			Swap!(op0, op1);

		if (let res = FoldBooleanAndOr(op0, op1, inst, false, false))
			return ReplaceInstUsesWith(inst, res);

		if (Match(op1, m_OneUse(m_LogicalOr(m_Value(ref x), m_Value(ref y)))))
		{
			bool isLogical = IsSelectInst(op1);
			if (let v = ReassociateBooleanAndOr(op0, x, y, inst, false, isLogical))
				return ReplaceInstUsesWith(inst, v);
		}
		if (Match(op0, m_OneUse(m_LogicalOr(m_Value(ref x), m_Value(ref y)))))
		{
			bool isLogical = IsSelectInst(op0);
			if (let v = ReassociateBooleanAndOr(op1, x, y, inst, false, isLogical))
				return ReplaceInstUsesWith(inst, v);
		}

		if (let foldedFCmps = ReassociateFCmps(inst, mBuilder))
			return foldedFCmps;

		if (let castedOr = FoldCastedBitwiseLogic(inst))
			return castedOr;

		if (let sel = FoldBinopOfSextBoolToSelect(inst))
			return sel;

		// or(sext(A), B) / or(B, sext(A)) --> A ? -1 : B, where A is i1 or <N x i1>.
		// TODO: Move this into foldBinopOfSextBoolToSelect as a more generalized fold
		//       with binop identity constant. But creating a select with non-constant
		//       arm may not be reversible due to poison semantics. Is that a good
		//       canonicalization?
		if (Match(inst, m_c_Or(m_OneUse(m_SExt(m_Value(ref a))), m_Value(ref b))) && a.mType.IsIntOrIntVectorOf(1))
			return CreateSelectInstWithUnknownProfile(a, Constant.AllOnesValue(ty), b);

		// Note: If we've gotten to the point of visiting the outer OR, then the
		// inner one couldn't be simplified.  If it was a constant, then it won't
		// be simplified by a later pass either, so we try swapping the inner/outer
		// ORs in the hopes that we'll be able to simplify it this way.
		// (X|C) | V --> (X|V) | C
		// Pass the disjoint flag in the following two patterns:
		// 1. or-disjoint (or-disjoint X, C), V -->
		//    or-disjoint (or-disjoint X, V), C
		//
		// 2. or-disjoint (or X, C), V -->
		//    or (or-disjoint X, V), C
		ConstantInt ci = null;
		if (op0.HasOneUse && !Match(op1, m_ConstantInt()) && Match(op0, m_Or(m_Value(ref a), m_ConstantInt(ref ci))))
		{
			bool isDisjointOuter = inst.IsDisjoint;
			bool isDisjointInner = ((Instruction)op0).IsDisjoint;
			let inner = mBuilder.CreateOr(a, op1);
			((Instruction)inner).SetIsDisjoint(isDisjointOuter);
			inner.TakeName(op0);
			return (isDisjointOuter && isDisjointInner) ? Instruction.CreateDisjointOr(inner, ci) : Instruction.CreateOr(inner, ci);
		}

		{
			// Change (or (bool?A:B),(bool?C:D)) --> (bool?(or A,C):(or B,D))
			// Since this OR statement hasn't been optimized further yet, we hope
			// that this transformation will allow the new ORs to be optimized.
			Value x = null;
			Value y = null;
			if (op0.HasOneUse && op1.HasOneUse && Match(op0, m_Select(m_Value(ref x), m_Value(ref a), m_Value(ref b))) &&
				Match(op1, m_Select(m_Value(ref y), m_Value(ref c), m_Value(ref d))) && (x == y))
			{
				let orTrue = mBuilder.CreateOr(a, c);
				let orFalse = mBuilder.CreateOr(b, d);
				return Instruction.CreateSelect(x, orTrue, orFalse);
			}
		}

		{
			// or(ashr(subNSW(Y, X), ScalarSizeInBits(Y) - 1), X)  --> X s> Y ? -1 : X.
			Value x = null;
			Value y = null;
			if (Match(inst, m_c_Or(m_OneUse(m_AShr(m_NSWSub(m_Value(ref y), m_Value(ref x)), m_SpecificInt((uint64)(ty.ScalarSizeInBits - 1)))),
				m_Deferred(ref x))))
			{
				let newICmpInst = mBuilder.CreateICmpSGT(x, y);
				let allOnes = Constant.AllOnesValue(ty);
				return CreateSelectInstWithUnknownProfile(newICmpInst, allOnes, x);
			}
		}

		{
			// ((A & B) ^ A) | ((A & B) ^ B) -> A ^ B
			// (A ^ (A & B)) | (B ^ (A & B)) -> A ^ B
			// ((A & B) ^ B) | ((A & B) ^ A) -> A ^ B
			// (B ^ (A & B)) | (A ^ (A & B)) -> A ^ B
			Instruction TryXorOpt(Value lhs, Value rhs)
			{
				if (Match(lhs, m_c_Xor(m_And(m_Value(ref a), m_Value(ref b)), m_Deferred(ref a))) &&
					Match(rhs, m_c_Xor(m_And(m_Specific(a), m_Specific(b)), m_Specific(b))))
					return Instruction.CreateXor(a, b);
				return null;
			}

			if (let result = TryXorOpt(op0, op1))
				return result;
			if (let result = TryXorOpt(op1, op0))
				return result;
		}

		if (let v = CanonicalizeCondSignextOfHighBitExtractToSignextHighBitExtract(inst))
			return v;

		SameSignPredicate pred = .();
		Value mul = null;
		Value ov = null;
		Value mulIsNotZero = null;
		Value uMulWithOv = null;
		// Check if the OR weakens the overflow condition for umul.with.overflow by
		// treating any non-zero result as overflow. In that case, we overflow if both
		// umul.with.overflow operands are != 0, as in that case the result can only
		// be 0, iff the multiplication overflows.
		if (Match(inst, m_c_Or(m_Value(ref ov, m_ExtractValue(m_Value(ref uMulWithOv))),
			m_Value(ref mulIsNotZero,
			m_SpecificICmp(SameSignPredicate(.INE), m_Value(ref mul, m_ExtractValue(m_Deferred(ref uMulWithOv))), m_ZeroInt())))) &&
			(ov.HasOneUse || (mulIsNotZero.HasOneUse && mul.HasOneUse)))
		{
			Value a = null;
			Value b = null;
			if (Match(uMulWithOv, m_Intrinsic(.UmulWithOverflow, m_Value(ref a), m_Value(ref b))))
			{
				let notNullA = mBuilder.CreateIsNotNull(a);
				let notNullB = mBuilder.CreateIsNotNull(b);
				return Instruction.CreateAnd(notNullA, notNullB);
			}
		}

		// Res, Overflow = xxx_with_overflow X, C1
		// Try to canonicalize the pattern "Overflow | icmp pred Res, C2" into
		// "Overflow | icmp pred X, C2 +/- C1".
		CallBase wo = null;
		Value wov = null;
		APInt c1 = default;
		APInt c2 = default;
		if (Match(inst, m_c_Or(m_Value(ref ov, m_ExtractValue(m_Value(ref wov, m_WithOverflowInst(ref wo)))),
			m_OneUse(m_ICmp(ref pred, m_ExtractValue(m_Deferred(ref wov)), m_APInt(ref c2))))) &&
			((wo.IntrinsicBinaryOp == .Add) || (wo.IntrinsicBinaryOp == .Sub)) && (pred.IsEquality || (wo.IsSignedIntrinsic == pred.IsSigned)) &&
			Match(wo.GetOperand(1), m_APInt(ref c1)))
		{
			bool overflow = false;
			let newC = (wo.IntrinsicBinaryOp == .Add) ? (pred.IsSigned ? c2.SSubOv(c1, out overflow) : c2.USubOv(c1, out overflow)) : pred.IsSigned ?
				c2.SAddOv(c1, out overflow) : c2.UAddOv(c1, out overflow);
			if (!overflow || pred.IsEquality)
			{
				let newCmp = mBuilder.CreateICmp(pred, wo.GetOperand(0), ConstantInt.Get(wo.GetOperand(0).mType, newC));
				return Instruction.CreateOr(ov, newCmp);
			}
		}

		// Try to fold the pattern "Overflow | icmp pred Res, C2" into a single
		// comparison instruction for umul.with.overflow.
		if (let r = FoldOrUnsignedUMulOverflowICmp(inst, mBuilder, mLayout))
			return ReplaceInstUsesWith(inst, r);

		// (~x) | y  -->  ~(x & (~y))  iff that gets rid of inversions
		if (SinkNotIntoOtherHandOfLogicalOp(inst))
			return inst;

		// Improve "get low bit mask up to and including bit X" pattern:
		//   (1 << X) | ((1 << X) + -1)  -->  -1 l>> (bitwidth(x) - 1 - X)
		if (Match(inst, m_c_Or(m_Add(m_Shl(m_One(), m_Value(ref x)), m_AllOnes()), m_Shl(m_One(), m_Deferred(ref x)))) &&
			Match(inst, m_c_Or(m_OneUse(m_Value()), m_Value())))
		{
			let sub = mBuilder.CreateSub(ConstantInt.Get(ty, (uint64)(ty.ScalarSizeInBits - 1)), x);
			return Instruction.CreateLShr(Constant.AllOnesValue(ty), sub);
		}

		// An or recurrence w/loop invariant step is equivelent to (or start, step)
		PHINode pn = null;
		Value start = null;
		Value step = null;
		if (MatchSimpleRecurrence(inst, ref pn, ref start, ref step) && mTree.Dominates(step, pn))
			return ReplaceInstUsesWith(inst, mBuilder.CreateOr(start, step));

		// (A & B) | (C | D) or (C | D) | (A & B)
		// Can be combined if C or D is of type (A/B & X)
		if (Match(inst, m_c_Or(m_OneUse(m_And(m_Value(ref a), m_Value(ref b))), m_OneUse(m_Or(m_Value(ref c), m_Value(ref d))))))
		{
			// (A & B) | (C | ?) -> C | (? | (A & B))
			// (A & B) | (C | ?) -> C | (? | (A & B))
			// (A & B) | (C | ?) -> C | (? | (A & B))
			// (A & B) | (C | ?) -> C | (? | (A & B))
			// (C | ?) | (A & B) -> C | (? | (A & B))
			// (C | ?) | (A & B) -> C | (? | (A & B))
			// (C | ?) | (A & B) -> C | (? | (A & B))
			// (C | ?) | (A & B) -> C | (? | (A & B))
			if (Match(d, m_OneUse(m_c_And(m_Specific(a), m_Value()))) || Match(d, m_OneUse(m_c_And(m_Specific(b), m_Value()))))
				return Instruction.CreateOr(c, mBuilder.CreateOr(d, mBuilder.CreateAnd(a, b)));
			// (A & B) | (? | D) -> (? | (A & B)) | D
			// (A & B) | (? | D) -> (? | (A & B)) | D
			// (A & B) | (? | D) -> (? | (A & B)) | D
			// (A & B) | (? | D) -> (? | (A & B)) | D
			// (? | D) | (A & B) -> (? | (A & B)) | D
			// (? | D) | (A & B) -> (? | (A & B)) | D
			// (? | D) | (A & B) -> (? | (A & B)) | D
			// (? | D) | (A & B) -> (? | (A & B)) | D
			if (Match(c, m_OneUse(m_c_And(m_Specific(a), m_Value()))) || Match(c, m_OneUse(m_c_And(m_Specific(b), m_Value()))))
				return Instruction.CreateOr(mBuilder.CreateOr(c, mBuilder.CreateAnd(a, b)), d);
		}

		if (let r = ReassociateForUses(inst, mBuilder))
			return r;

		if (let canonicalized = CanonicalizeLogicFirst(inst, mBuilder))
			return canonicalized;

		if (let folded = FoldLogicOfIsFPClass(inst, op0, op1))
			return folded;

		if (let res = FoldBinOpOfDisplacedShifts(inst))
			return res;

		// If we are setting the sign bit of a floating-point value, convert
		// this to fneg(fabs), then cast back to integer.
		//
		// If the result isn't immediately cast back to a float, this will increase
		// the number of instructions. This is still probably a better canonical form
		// as it enables FP value tracking.
		//
		// Assumes any IEEE-represented type has the sign bit in the high bit.
		//
		// This is generous interpretation of noimplicitfloat, this is not a true
		// floating-point operation.
		Value castOp = null;
		if (Match(op0, m_ElementWiseBitCast(m_Value(ref castOp))) && Match(op1, m_SignMask()) &&
			!mBuilder.mBlock.mFunc.HasFnAttribute(.NoImplicitFloat))
		{
			let eltTy = castOp.mType.ScalarType;
			if (eltTy.IsFloatingPoint)
			{
				let fAbs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, castOp);
				let fNegFAbs = mBuilder.CreateFNeg(fAbs);
				return Instruction.CreateCast(.BitCast, fNegFAbs, inst.mType);
			}
		}

		// (X & C1) | C2 -> X & (C1 | C2) iff (X & C2) == C2
		if (Match(op0, m_OneUse(m_And(m_Value(ref x), m_APInt(ref c1)))) && Match(op1, m_APInt(ref c2)))
		{
			let knownX = ComputeKnownBits(x, inst);
			if ((knownX.mOne & c2) == c2)
				return Instruction.CreateAnd(x, ConstantInt.Get(ty, c1 | c2));
		}

		if (let res = FoldBitwiseLogicWithIntrinsics(inst, mBuilder))
			return res;

		if (let v = SimplifyAndOrWithOpReplaced(op0, op1, Constant.NullValue(ty), false, this))
			return Instruction.CreateOr(v, op1);
		if (let v = SimplifyAndOrWithOpReplaced(op1, op0, Constant.NullValue(ty), false, this))
			return Instruction.CreateOr(op0, v);

		if (inst.IsDisjoint)
		{
			if (let v = SimplifyAddWithRemainder(inst))
				return ReplaceInstUsesWith(inst, v);
		}

		if (let res = FoldOrOfSelectSmaxToAbs(inst, mBuilder))
			return ReplaceInstUsesWith(inst, res);

		return null;
	}

	public Value FoldXorOfICmps(CmpInst lhs, CmpInst rhs, Instruction inst)
	{
		CmpPredicate predL = lhs.mPredicate;
		CmpPredicate predR = rhs.mPredicate;
		var lhs0 = lhs.GetOperand(0);
		var lhs1 = lhs.GetOperand(1);
		let rhs0 = rhs.GetOperand(0);
		let rhs1 = rhs.GetOperand(1);

		if (CmpInstAnalysis.PredicatesFoldable(predL, predR))
		{
			if ((lhs0 == rhs1) && (lhs1 == rhs0))
			{
				Swap!(lhs0, lhs1);
				predL = predL.Swapped;
			}
			if ((lhs0 == rhs0) && (lhs1 == rhs1))
			{
				// (icmp1 A, B) ^ (icmp2 A, B) --> (icmp3 A, B)
				int code = CmpInstAnalysis.GetICmpCode(predL) ^ CmpInstAnalysis.GetICmpCode(predR);
				bool isSigned = lhs.mPredicate.IsSigned || rhs.mPredicate.IsSigned;
				return GetNewICmpValue(code, isSigned, lhs0, lhs1, mBuilder);
			}
		}

		APInt lc = default;
		APInt rc = default;
		if (Match(lhs1, m_APInt(ref lc)) && Match(rhs1, m_APInt(ref rc)) && (lhs0.mType == rhs0.mType) && lhs0.mType.IsIntOrIntVector)
		{
			// Convert xor of signbit tests to signbit test of xor'd values:
			// (X > -1) ^ (Y > -1) --> (X ^ Y) < 0
			// (X <  0) ^ (Y <  0) --> (X ^ Y) < 0
			// (X > -1) ^ (Y <  0) --> (X ^ Y) > -1
			// (X <  0) ^ (Y > -1) --> (X ^ Y) > -1
			bool trueIfSignedL = false;
			bool trueIfSignedR = false;
			if ((lhs.HasOneUse || rhs.HasOneUse) && IsSignBitCheck(predL, lc, ref trueIfSignedL) && IsSignBitCheck(predR, rc, ref trueIfSignedR))
			{
				let xorLR = mBuilder.CreateXor(lhs0, rhs0);
				return (trueIfSignedL == trueIfSignedR) ? mBuilder.CreateIsNeg(xorLR) : mBuilder.CreateIsNotNeg(xorLR);
			}

			// Fold (icmp pred1 X, C1) ^ (icmp pred2 X, C2)
			// into a single comparison using range-based reasoning.
			if (lhs0 == rhs0)
			{
				let cr1 = ConstantRange.MakeExactICmpRegion(predL, lc);
				let cr2 = ConstantRange.MakeExactICmpRegion(predR, rc);
				ConstantRange? crUnion = cr1.ExactUnionWith(cr2);
				ConstantRange? crIntersect = cr1.ExactIntersectWith(cr2);
				if (crUnion.HasValue && crIntersect.HasValue)
				{
					if (let cr = crUnion.Value.ExactIntersectWith(crIntersect.Value.Inverse()))
					{
						if (cr.IsFullSet)
							return ConstantInt.True(inst.mType);
						if (cr.IsEmptySet)
							return ConstantInt.False(inst.mType);

						CmpPredicate newPred = default;
						APInt newC = default;
						APInt offset = default;
						cr.GetEquivalentICmp(ref newPred, ref newC, ref offset);

						if ((offset.IsZero && (lhs.HasOneUse || rhs.HasOneUse)) || (lhs.HasOneUse && rhs.HasOneUse))
						{
							var newV = lhs0;
							let ty = lhs0.mType;
							if (!offset.IsZero)
								newV = mBuilder.CreateAdd(newV, ConstantInt.Get(ty, offset));
							return mBuilder.CreateICmp(newPred, newV, ConstantInt.Get(ty, newC));
						}
					}
				}
			}

			// Fold (icmp eq/ne (X & Pow2), 0) ^ (icmp eq/ne (Y & Pow2), 0) into
			// (icmp eq/ne ((X ^ Y) & Pow2), 0)
			Value x = null;
			Value y = null;
			Value pow2 = null;
			if (predL.IsEquality && predR.IsEquality && lc.IsZero && rc.IsZero && lhs.HasOneUse && rhs.HasOneUse &&
				Match(lhs0, m_And(m_Value(ref x), m_Value(ref pow2))) && Match(rhs0, m_And(m_Value(ref y), m_Specific(pow2))) &&
				IsKnownToBeAPowerOfTwo(pow2, true, inst))
			{
				let xor = mBuilder.CreateXor(x, y);
				let and = mBuilder.CreateAnd(xor, pow2);
				return mBuilder.CreateICmp((predL == predR) ? CmpPredicate.INE : CmpPredicate.IEQ, and, Constant.NullValue(xor.mType));
			}
		}

		// Instead of trying to imitate the folds for and/or, decompose this 'xor'
		// into those logic ops. That is, try to turn this into an and-of-icmps
		// because we have many folds for that pattern.
		//
		// This is based on a truth table definition of xor:
		// X ^ Y --> (X | Y) & !(X & Y)
		if (let orICmp = InstructionSimplify.SimplifyBinOp(.Or, lhs, rhs, mSQ))
		{
			// TODO: If OrICmp is true, then the definition of xor simplifies to !(X&Y).
			// TODO: If OrICmp is false, the whole thing is false (InstSimplify?).
			if (let andICmp = InstructionSimplify.SimplifyBinOp(.And, lhs, rhs, mSQ))
			{
				// TODO: Independently handle cases where the 'and' side is a constant.
				CmpInst x = null;
				CmpInst y = null;
				if ((orICmp == lhs) && (andICmp == rhs))
				{
					// (LHS | RHS) & !(LHS & RHS) --> LHS & !RHS  --> X & !Y
					x = lhs;
					y = rhs;
				}
				if ((orICmp == rhs) && (andICmp == lhs))
				{
					// !(LHS & RHS) & (LHS | RHS) --> !LHS & RHS  --> !Y & X
					x = rhs;
					y = lhs;
				}
				if ((x != null) && (y != null) && (y.HasOneUse || CanFreelyInvertAllUsersOf(y, inst)))
				{
					// Invert the predicate of 'Y', thus inverting its output.
					y.mPredicate = y.mPredicate.Inverse;
					// So, are there other uses of Y?
					if (!y.HasOneUse)
					{
						// We need to adapt other uses of Y though. Get a value that matches
						// the original value of Y before inversion. While this increases
						// immediate instruction count, we have just ensured that all the
						// users are freely-invertible, so that 'not' *will* get folded away.
						let guard = scope InsertPointGuard(mBuilder);
						// Set insertion point to right after the Y.
						mBuilder.SetInsertPoint(y.mParent, y.mNext);
						let notY = mBuilder.CreateNot(y, scope $"{y.Name}.not");
						// Replace all uses of Y (excluding the one in NotY!) with NotY.
						mWorklist.PushUsersToWorkList(y);
						y.ReplaceUsesWithIf(notY, scope (u) => u.mUser != notY);
					}
					// All done.
					return mBuilder.CreateAnd(lhs, rhs);
				}
			}
		}

		return null;
	}

	// Transform
	//   z = ~(x &/| y)
	// into:
	//   z = ((~x) |/& (~y))
	// iff both x and y are free to invert and all uses of z can be freely updated.
	public bool SinkNotIntoLogicalOp(Instruction inst)
	{
		Value op0 = null;
		Value op1 = null;
		if (!Match(inst, m_LogicalOp(m_Value(ref op0), m_Value(ref op1))))
			return false;

		// If this logic op has not been simplified yet, just bail out and let that
		// happen first. Otherwise, the code below may wrongly invert.
		if (op0 == op1)
			return false;

		// If one of the operands is a user of the other,
		// freelyInvert->freelyInvertAllUsersOf will change the operands of I, which
		// may cause miscompilation.
		if (Match(op0, m_Not(m_Specific(op1))) || Match(op1, m_Not(m_Specific(op0))))
			return false;

		Opcode newOpc = Match(inst, m_LogicalAnd()) ? Opcode.Or : Opcode.And;
		bool isBinaryOp = IsBinaryOperator(inst);

		// Can our users be adapted?
		if (!CanFreelyInvertAllUsersOf(inst, null))
			return false;

		// And can the operands be adapted?
		if (!CanFreelyInvert(this, op0, inst) || !CanFreelyInvert(this, op1, inst))
			return false;

		op0 = FreelyInvert(this, op0, inst);
		op1 = FreelyInvert(this, op1, inst);

		mBuilder.SetInsertPoint(inst.InsertionPointAfterDef);
		Value newLogicOp = null;
		if (isBinaryOp)
			newLogicOp = mBuilder.CreateBinOp(newOpc, op0, op1, scope $"{inst.Name}.not");
		else
			newLogicOp = mBuilder.CreateLogicalOp(newOpc, op0, op1, scope $"{inst.Name}.not");

		ReplaceInstUsesWith(inst, newLogicOp);
		// We can not just create an outer `not`, it will most likely be immediately
		// folded back, reconstructing our initial pattern, and causing an
		// infinite combine loop, so immediately manually fold it away.
		FreelyInvertAllUsersOf(newLogicOp);
		return true;
	}

	// Transform
	//   z = (~x) &/| y
	// into:
	//   z = ~(x |/& (~y))
	// iff y is free to invert and all uses of z can be freely updated.
	public bool SinkNotIntoOtherHandOfLogicalOp(Instruction inst)
	{
		Value op0 = null;
		Value op1 = null;
		if (!Match(inst, m_LogicalOp(m_Value(ref op0), m_Value(ref op1))))
			return false;
		Opcode newOpc = Match(inst, m_LogicalAnd()) ? Opcode.Or : Opcode.And;
		bool isBinaryOp = IsBinaryOperator(inst);

		Value notOp0 = null;
		Value notOp1 = null;
		Value* opToInvert = null;
		if (Match(op0, m_Not(m_Value(ref notOp0))) && CanFreelyInvert(this, op1, inst))
		{
			op0 = notOp0;
			opToInvert = &op1;
		}
		else if (Match(op1, m_Not(m_Value(ref notOp1))) && CanFreelyInvert(this, op0, inst))
		{
			op1 = notOp1;
			opToInvert = &op0;
		}
		else
			return false;

		// And can our users be adapted?
		if (!CanFreelyInvertAllUsersOf(inst, null))
			return false;

		*opToInvert = FreelyInvert(this, *opToInvert, inst);

		mBuilder.SetInsertPoint(inst.InsertionPointAfterDef);
		Value newBinOp = null;
		if (isBinaryOp)
			newBinOp = mBuilder.CreateBinOp(newOpc, op0, op1, scope $"{inst.Name}.not");
		else
			newBinOp = mBuilder.CreateLogicalOp(newOpc, op0, op1, scope $"{inst.Name}.not");
		ReplaceInstUsesWith(inst, newBinOp);
		// We can not just create an outer `not`, it will most likely be immediately
		// folded back, reconstructing our initial pattern, and causing an
		// infinite combine loop, so immediately manually fold it away.
		FreelyInvertAllUsersOf(newBinOp);
		return true;
	}

	public Instruction FoldNot(Instruction inst)
	{
		Value notOp = null;
		if (!Match(inst, m_Not(m_Value(ref notOp))))
			return null;

		// Apply DeMorgan's Law for 'nand' / 'nor' logic with an inverted operand.
		// We must eliminate the and/or (one-use) for these transforms to not increase
		// the instruction count.
		//
		// ~(~X & Y) --> (X | ~Y)
		// ~(Y & ~X) --> (X | ~Y)
		//
		// Note: The logical matches do not check for the commuted patterns because
		//       those are handled via SimplifySelectsFeedingBinaryOp().
		let ty = inst.mType;
		Value x = null;
		Value y = null;
		if (Match(notOp, m_OneUse(m_c_And(m_Not(m_Value(ref x)), m_Value(ref y)))))
		{
			let notY = mBuilder.CreateNot(y, scope $"{y.Name}.not");
			return Instruction.CreateOr(x, notY);
		}
		if (Match(notOp, m_OneUse(m_LogicalAnd(m_Not(m_Value(ref x)), m_Value(ref y)))))
		{
			let notY = mBuilder.CreateNot(y, scope $"{y.Name}.not");
			return Instruction.CreateSelect(x, ConstantInt.True(ty), notY);
		}

		// ~(~X | Y) --> (X & ~Y)
		// ~(Y | ~X) --> (X & ~Y)
		if (Match(notOp, m_OneUse(m_c_Or(m_Not(m_Value(ref x)), m_Value(ref y)))))
		{
			let notY = mBuilder.CreateNot(y, scope $"{y.Name}.not");
			return Instruction.CreateAnd(x, notY);
		}
		if (Match(notOp, m_OneUse(m_LogicalOr(m_Not(m_Value(ref x)), m_Value(ref y)))))
		{
			let notY = mBuilder.CreateNot(y, scope $"{y.Name}.not");
			return Instruction.CreateSelect(x, notY, ConstantInt.False(ty));
		}

		// Is this a 'not' (~) fed by a binary operator?
		Instruction notVal = null;
		if (Match(notOp, m_BinOp(ref notVal)))
		{
			// ~((-X) | Y) --> (X - 1) & (~Y)
			if (Match(notVal, m_OneUse(m_c_Or(m_OneUse(m_Neg(m_Value(ref x))), m_Value(ref y)))))
			{
				let decX = mBuilder.CreateAdd(x, Constant.AllOnesValue(ty));
				let notY = mBuilder.CreateNot(y);
				return Instruction.CreateAnd(decX, notY);
			}

			// ~(~X >>s Y) --> (X >>s Y)
			if (Match(notVal, m_AShr(m_Not(m_Value(ref x)), m_Value(ref y))))
				return Instruction.CreateAShr(x, y);

			// Treat lshr with non-negative operand as ashr.
			// ~(~X >>u Y) --> (X >>s Y) iff X is known negative
			if (Match(notVal, m_LShr(m_Not(m_Value(ref x)), m_Value(ref y))) && IsKnownNegative(x, mSQ.GetWithInstruction(notVal)))
				return Instruction.CreateAShr(x, y);

			// Bit-hack form of a signbit test for iN type:
			// ~(X >>s (N - 1)) --> sext i1 (X > -1) to iN
			int fullShift = ty.ScalarSizeInBits - 1;
			if (Match(notVal, m_OneUse(m_AShr(m_Value(ref x), m_SpecificInt((uint64)fullShift)))))
			{
				let isNotNeg = mBuilder.CreateIsNotNeg(x, "isnotneg");
				return Instruction.CreateCast(.SExt, isNotNeg, ty);
			}

			// If we are inverting a right-shifted constant, we may be able to eliminate
			// the 'not' by inverting the constant and using the opposite shift type.
			// Canonicalization rules ensure that only a negative constant uses 'ashr',
			// but we must check that in case that transform has not fired yet.
			// ~(C >>s Y) --> ~C >>u Y (when inverting the replicated sign bits)
			Constant c = null;
			if (Match(notVal, m_AShr(m_Constant(ref c), m_Value(ref y))) && Match(c, m_Negative()))
				return Instruction.CreateLShr(ConstantExpr.Not(c), y);

			// ~(C >>u Y) --> ~C >>s Y (when inverting the replicated sign bits)
			if (Match(notVal, m_LShr(m_Constant(ref c), m_Value(ref y))) && Match(c, m_NonNegative()))
				return Instruction.CreateAShr(ConstantExpr.Not(c), y);

			// ~(X + C) --> ~C - X
			if (Match(notVal, m_Add(m_Value(ref x), m_ImmConstant(ref c))))
				return Instruction.CreateSub(ConstantExpr.Not(c), x);

			// ~(X - Y) --> ~X + Y
			// FIXME: is it really beneficial to sink the `not` here?
			if (Match(notVal, m_Sub(m_Value(ref x), m_Value(ref y))))
			{
				if ((x is Constant) || notVal.HasOneUse)
					return Instruction.CreateAdd(mBuilder.CreateNot(x), y);
			}

			// ~(~X + Y) --> X - Y
			if (Match(notVal, m_c_Add(m_Not(m_Value(ref x)), m_Value(ref y))))
				return Instruction.CreateWithCopiedFlags(.Sub, x, y, notVal);
		}

		// not (cmp A, B) = !cmp A, B
		SameSignPredicate pred = .();
		if (Match(notOp, m_Cmp(ref pred, m_Value(), m_Value())) && (notOp.HasOneUse || CanFreelyInvertAllUsersOf((Instruction)notOp, null)))
		{
			((CmpInst)notOp).mPredicate = pred.Inverse;
			FreelyInvertAllUsersOf(notOp);
			return inst;
		}

		// not (bitcast (cmp A, B) --> bitcast (!cmp A, B)
		if (Match(notOp, m_OneUse(m_BitCast(m_Value(ref x)))) && Match(x, m_OneUse(m_Cmp(ref pred, m_Value(), m_Value()))))
		{
			((CmpInst)x).mPredicate = pred.Inverse;
			return Instruction.CreateCast(.BitCast, x, ty);
		}

		// Move a 'not' ahead of casts of a bool to enable logic reduction:
		// not (bitcast (sext i1 X)) --> bitcast (sext (not i1 X))
		if (Match(notOp, m_OneUse(m_BitCast(m_OneUse(m_SExt(m_Value(ref x)))))) && x.mType.IsIntOrIntVectorOf(1))
		{
			let sextTy = ((User)notOp).GetOperand(0).mType;
			let notX = mBuilder.CreateNot(x);
			let sext = mBuilder.CreateSExt(notX, sextTy);
			return Instruction.CreateCast(.BitCast, sext, ty);
		}

		if (let notOpI = notOp as Instruction)
		{
			if (SinkNotIntoLogicalOp(notOpI))
				return inst;
		}

		// Eliminate a bitwise 'not' op of 'not' min/max by inverting the min/max:
		// ~min(~X, ~Y) --> max(X, Y)
		// ~max(~X, Y) --> min(X, ~Y)
		let ii = AsIntrinsicInst(notOp);
		if ((ii != null) && ii.HasOneUse)
		{
			if (Match(notOp, m_c_MaxOrMin(m_Not(m_Value(ref x)), m_Value(ref y))))
			{
				IntrinsicID invID = ii.IntrinsicID.InverseMinMax;
				let notY = mBuilder.CreateNot(y);
				let invMaxMin = mBuilder.CreateBinaryIntrinsic(invID, x, notY);
				return ReplaceInstUsesWith(inst, invMaxMin);
			}

			if (ii.IntrinsicID == .IsFpclass)
			{
				let classMask = (ConstantInt)ii.GetOperand(1);
				ii.SetOperand(1, ConstantInt.Get(classMask.mType, (~classMask.ZExtValue) & (uint64)(uint32)FPClassTest.All));
				return ReplaceInstUsesWith(inst, ii);
			}
		}

		if (notOp.HasOneUse)
		{
			// Pull 'not' into operands of select if both operands are one-use compares
			// or one is one-use compare and the other one is a constant.
			// Inverting the predicates eliminates the 'not' operation.
			// Example:
			//   not (select ?, (cmp TPred, ?, ?), (cmp FPred, ?, ?) -->
			//     select ?, (cmp InvTPred, ?, ?), (cmp InvFPred, ?, ?)
			//   not (select ?, (cmp TPred, ?, ?), true -->
			//     select ?, (cmp InvTPred, ?, ?), false
			if (let sel = AsSelectInst(notOp))
			{
				let tv = sel.GetOperand(1);
				let fv = sel.GetOperand(2);
				let cmpT = tv as CmpInst;
				let cmpF = fv as CmpInst;
				bool invertibleT = ((cmpT != null) && cmpT.HasOneUse) || (tv is Constant);
				bool invertibleF = ((cmpF != null) && cmpF.HasOneUse) || (fv is Constant);
				if (invertibleT && invertibleF)
				{
					if (cmpT != null)
						cmpT.mPredicate = cmpT.mPredicate.Inverse;
					else
						sel.SetOperand(1, ConstantExpr.Not((Constant)tv));
					if (cmpF != null)
						cmpF.mPredicate = cmpF.mPredicate.Inverse;
					else
						sel.SetOperand(2, ConstantExpr.Not((Constant)fv));
					return ReplaceInstUsesWith(inst, sel);
				}
			}
		}

		if (let newXor = FoldNotXor(inst, mBuilder))
			return newXor;

		// TODO: Could handle multi-use better by checking if all uses of NotOp (other
		// than I) can be inverted.
		if (let r = GetFreelyInverted(notOp, notOp.HasOneUse, mBuilder))
			return ReplaceInstUsesWith(inst, r);

		return null;
	}

	// FIXME: We use commutative matchers (m_c_*) for some, but not all, matches
	// here. We should standardize that construct where it is needed or choose some
	// other way to ensure that commutated variants of patterns are not missed.
	public Instruction VisitXor(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyXorInst(inst.GetOperand(0), inst.GetOperand(1), mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		if (let newXor = FoldXorToXor(inst, mBuilder))
			return newXor;

		// (A&B)^(A&C) -> A&(B^C) etc
		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		// See if we can simplify any instructions used by the instruction whose sole
		// purpose is to compute bits we don't care about.
		if (SimplifyDemandedInstructionBits(inst))
			return inst;

		if (let r = FoldNot(inst))
			return r;

		if (let r = FoldBinOpShiftWithShift(inst))
			return r;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value x = null;
		Value y = null;
		Value m = null;

		// (X | Y) ^ M -> (X ^ M) ^ Y
		// (X | Y) ^ M -> (Y ^ M) ^ X
		if (Match(inst, m_c_Xor(m_OneUse(m_DisjointOr(m_Value(ref x), m_Value(ref y))), m_Value(ref m))))
		{
			if (let xorAC = InstructionSimplify.SimplifyXorInst(x, m, mSQ.GetWithInstruction(inst)))
				return Instruction.CreateXor(xorAC, y);

			if (let xorBC = InstructionSimplify.SimplifyXorInst(y, m, mSQ.GetWithInstruction(inst)))
				return Instruction.CreateXor(xorBC, x);
		}

		// Fold (X & M) ^ (Y & ~M) -> (X & M) | (Y & ~M)
		// This it a special case in haveNoCommonBitsSet, but the computeKnownBits
		// calls in there are unnecessary as SimplifyDemandedInstructionBits should
		// have already taken care of those cases.
		if (Match(inst, m_c_Xor(m_c_And(m_Not(m_Value(ref m)), m_Value()), m_c_And(m_Deferred(ref m), m_Value()))))
		{
			if (IsGuaranteedNotToBeUndef(m))
				return Instruction.CreateDisjointOr(op0, op1);
			else
				return Instruction.CreateOr(op0, op1);
		}

		if (let xor = VisitMaskedMerge(inst, mBuilder))
			return xor;

		Constant c1 = null;
		if (Match(op1, m_Constant(ref c1)))
		{
			Constant c2 = null;

			if (Match(op0, m_OneUse(m_Or(m_Value(ref x), m_ImmConstant(ref c2)))) && Match(c1, m_ImmConstant()))
			{
				// (X | C2) ^ C1 --> (X & ~C2) ^ (C1^C2)
				c2 = Constant.ReplaceUndefsWith(c2, Constant.AllOnesValue(c2.mType.ScalarType));
				let and = mBuilder.CreateAnd(x, Constant.MergeUndefsWith(ConstantExpr.Not(c2), c1));
				return Instruction.CreateXor(and, Constant.MergeUndefsWith(ConstantExpr.Xor(c1, c2), c1));
			}

			// Use DeMorgan and reassociation to eliminate a 'not' op.
			if (Match(op0, m_OneUse(m_Or(m_Not(m_Value(ref x)), m_Constant(ref c2)))))
			{
				// (~X | C2) ^ C1 --> ((X & ~C2) ^ -1) ^ C1 --> (X & ~C2) ^ ~C1
				let and = mBuilder.CreateAnd(x, ConstantExpr.Not(c2));
				return Instruction.CreateXor(and, ConstantExpr.Not(c1));
			}
			if (Match(op0, m_OneUse(m_And(m_Not(m_Value(ref x)), m_Constant(ref c2)))))
			{
				// (~X & C2) ^ C1 --> ((X | ~C2) ^ -1) ^ C1 --> (X | ~C2) ^ ~C1
				let or = mBuilder.CreateOr(x, ConstantExpr.Not(c2));
				return Instruction.CreateXor(or, ConstantExpr.Not(c1));
			}

			// Convert xor ([trunc] (ashr X, BW-1)), C =>
			//   select(X >s -1, C, ~C)
			// The ashr creates "AllZeroOrAllOne's", which then optionally inverses the
			// constant depending on whether this input is less than 0.
			APInt ca = default;
			if (Match(op0, m_OneUse(m_TruncOrSelf(m_AShr(m_Value(ref x), m_APIntAllowPoison(ref ca))))) &&
				ca.IsValue((uint64)(x.mType.ScalarSizeInBits - 1)) && !Match(c1, m_AllOnes()))
			{
				let isNotNeg = mBuilder.CreateIsNotNeg(x);
				return CreateSelectInstWithUnknownProfile(isNotNeg, op1, mBuilder.CreateNot(op1));
			}
		}

		let ty = inst.mType;
		{
			APInt rhsc = default;
			if (Match(op1, m_APInt(ref rhsc)))
			{
				Value x = null;
				APInt c = default;
				// (C - X) ^ signmaskC --> (C + signmaskC) - X
				if (rhsc.IsSignedMin && Match(op0, m_Sub(m_APInt(ref c), m_Value(ref x))))
					return Instruction.CreateSub(ConstantInt.Get(ty, c + rhsc), x);

				// (X + C) ^ signmaskC --> X + (C + signmaskC)
				if (rhsc.IsSignedMin && Match(op0, m_Add(m_Value(ref x), m_APInt(ref c))))
					return Instruction.CreateAdd(x, ConstantInt.Get(ty, c + rhsc));

				// (X | C) ^ RHSC --> X ^ (C ^ RHSC) iff X & C == 0
				if (Match(op0, m_Or(m_Value(ref x), m_APInt(ref c))) && MaskedValueIsZero(x, c, inst))
					return Instruction.CreateXor(x, ConstantInt.Get(ty, c ^ rhsc));

				// When X is a power-of-two or zero and zero input is poison:
				// ctlz(i32 X) ^ 31 --> cttz(X)
				// cttz(i32 X) ^ 31 --> ctlz(X)
				let ii = AsIntrinsicInst(op0);
				if ((ii != null) && ii.HasOneUse && rhsc.IsValue((uint64)(ty.ScalarSizeInBits - 1)))
				{
					IntrinsicID iid = ii.IntrinsicID;
					if (((iid == .Ctlz) || (iid == .Cttz)) && Match(ii.GetOperand(1), m_One()) && IsKnownToBeAPowerOfTwo(ii.GetOperand(0), true))
					{
						iid = (iid == .Ctlz) ? .Cttz : .Ctlz;
						let f = Intrinsic.Get(iid).Declare(ii.Module, params scope IRType[](ty));
						return CallBase.Create(f, scope Value[](ii.GetOperand(0), mBuilder.mContext.GetBool(true)));
					}
				}

				// If RHSC is inverting the remaining bits of shifted X,
				// canonicalize to a 'not' before the shift to help SCEV and codegen:
				// (X << C) ^ RHSC --> ~X << C
				if (Match(op0, m_OneUse(m_Shl(m_Value(ref x), m_APInt(ref c)))) && (rhsc == APInt.AllOnes(ty.ScalarSizeInBits).Shl(c)))
				{
					let notX = mBuilder.CreateNot(x);
					return Instruction.CreateShl(notX, ConstantInt.Get(ty, c));
				}
				// (X >>u C) ^ RHSC --> ~X >>u C
				if (Match(op0, m_OneUse(m_LShr(m_Value(ref x), m_APInt(ref c)))) && (rhsc == APInt.AllOnes(ty.ScalarSizeInBits).LShr(c)))
				{
					let notX = mBuilder.CreateNot(x);
					return Instruction.CreateLShr(notX, ConstantInt.Get(ty, c));
				}
				// TODO: We could handle 'ashr' here as well. That would be matching
				//       a 'not' op and moving it before the shift. Doing that requires
				//       preventing the inverse fold in canShiftBinOpWithConstantRHS().
			}

			// If we are XORing the sign bit of a floating-point value, convert
			// this to fneg, then cast back to integer.
			//
			// This is generous interpretation of noimplicitfloat, this is not a true
			// floating-point operation.
			//
			// Assumes any IEEE-represented type has the sign bit in the high bit.
			// TODO: Unify with APInt matcher. This version allows undef unlike m_APInt
			Value castOp = null;
			if (Match(op0, m_ElementWiseBitCast(m_Value(ref castOp))) && Match(op1, m_SignMask()) &&
				!mBuilder.mBlock.mFunc.HasFnAttribute(.NoImplicitFloat))
			{
				let eltTy = castOp.mType.ScalarType;
				if (eltTy.IsFloatingPoint)
				{
					let fNeg = mBuilder.CreateFNeg(castOp);
					return Instruction.CreateCast(.BitCast, fNeg, inst.mType);
				}
			}
		}

		{
			// FIXME: This should not be limited to scalar (pull into APInt match above).
			Value x = null;
			ConstantInt c1 = null;
			ConstantInt c2 = null;
			ConstantInt c3 = null;
			// ((X^C1) >> C2) ^ C3 -> (X>>C2) ^ ((C1>>C2)^C3)
			if (Match(op1, m_ConstantInt(ref c3)) && Match(op0, m_LShr(m_Xor(m_Value(ref x), m_ConstantInt(ref c1)), m_ConstantInt(ref c2))) &&
				op0.HasOneUse)
			{
				// fold (C1 >> C2) ^ C3
				var foldConst = c1.mValue.LShr(c2.mValue);
				foldConst ^= c3.mValue;
				// Prepare the two operands.
				let opnd0 = mBuilder.CreateLShr(x, c2);
				opnd0.TakeName(op0);
				return Instruction.CreateXor(opnd0, ConstantInt.Get(ty, foldConst));
			}
		}

		if (let foldedLogic = FoldBinOpIntoSelectOrPhi(inst))
			return foldedLogic;

		if (let foldedLogic = FoldBinOpSelectBinOp(inst))
			return foldedLogic;

		// Y ^ (X | Y) --> X & ~Y
		// Y ^ (Y | X) --> X & ~Y
		if (Match(op1, m_OneUse(m_c_Or(m_Value(ref x), m_Specific(op0)))))
			return Instruction.CreateAnd(x, mBuilder.CreateNot(op0));
		// (X | Y) ^ Y --> X & ~Y
		// (Y | X) ^ Y --> X & ~Y
		if (Match(op0, m_OneUse(m_c_Or(m_Value(ref x), m_Specific(op1)))))
			return Instruction.CreateAnd(x, mBuilder.CreateNot(op1));

		// Y ^ (X & Y) --> ~X & Y
		// Y ^ (Y & X) --> ~X & Y
		if (Match(op1, m_OneUse(m_c_And(m_Value(ref x), m_Specific(op0)))))
			return Instruction.CreateAnd(op0, mBuilder.CreateNot(x));
		// (X & Y) ^ Y --> ~X & Y
		// (Y & X) ^ Y --> ~X & Y
		// Canonical form is (X & C) ^ C; don't touch that.
		// TODO: A 'not' op is better for analysis and codegen, but demanded bits must
		//       be fixed to prefer that (otherwise we get infinite looping).
		if (!Match(op1, m_Constant()) && Match(op0, m_OneUse(m_c_And(m_Value(ref x), m_Specific(op1)))))
			return Instruction.CreateAnd(op1, mBuilder.CreateNot(x));

		Value a = null;
		Value b = null;
		Value c = null;
		// (A ^ B) ^ (A | C) --> (~A & C) ^ B -- There are 4 commuted variants.
		if (Match(inst, m_c_Xor(m_OneUse(m_Xor(m_Value(ref a), m_Value(ref b))), m_OneUse(m_c_Or(m_Deferred(ref a), m_Value(ref c))))))
			return Instruction.CreateXor(mBuilder.CreateAnd(mBuilder.CreateNot(a), c), b);

		// (A ^ B) ^ (B | C) --> (~B & C) ^ A -- There are 4 commuted variants.
		if (Match(inst, m_c_Xor(m_OneUse(m_Xor(m_Value(ref a), m_Value(ref b))), m_OneUse(m_c_Or(m_Deferred(ref b), m_Value(ref c))))))
			return Instruction.CreateXor(mBuilder.CreateAnd(mBuilder.CreateNot(b), c), a);

		// (A & B) ^ (A ^ B) -> (A | B)
		if (Match(op0, m_And(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_Xor(m_Specific(a), m_Specific(b))))
			return Instruction.CreateOr(a, b);
		// (A ^ B) ^ (A & B) -> (A | B)
		if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_And(m_Specific(a), m_Specific(b))))
			return Instruction.CreateOr(a, b);

		// (A & ~B) ^ ~A -> ~(A & B)
		// (~B & A) ^ ~A -> ~(A & B)
		if (Match(op0, m_c_And(m_Value(ref a), m_Not(m_Value(ref b)))) && Match(op1, m_Not(m_Specific(a))))
			return Instruction.CreateNot(mBuilder.CreateAnd(a, b));

		// (~A & B) ^ A --> A | B -- There are 4 commuted variants.
		if (Match(inst, m_c_Xor(m_c_And(m_Not(m_Value(ref a)), m_Value(ref b)), m_Deferred(ref a))))
			return Instruction.CreateOr(a, b);

		// (~A | B) ^ A --> ~(A & B)
		if (Match(op0, m_OneUse(m_c_Or(m_Not(m_Specific(op1)), m_Value(ref b)))))
			return Instruction.CreateNot(mBuilder.CreateAnd(op1, b));

		// A ^ (~A | B) --> ~(A & B)
		if (Match(op1, m_OneUse(m_c_Or(m_Not(m_Specific(op0)), m_Value(ref b)))))
			return Instruction.CreateNot(mBuilder.CreateAnd(op0, b));

		// (A | B) ^ (A | C) --> (B ^ C) & ~A -- There are 4 commuted variants.
		// TODO: Loosen one-use restriction if common operand is a constant.
		Value d = null;
		if (Match(op0, m_OneUse(m_Or(m_Value(ref a), m_Value(ref b)))) && Match(op1, m_OneUse(m_Or(m_Value(ref c), m_Value(ref d)))))
		{
			if ((b == c) || (b == d))
				Swap!(a, b);
			if (a == c)
				Swap!(c, d);
			if (a == d)
			{
				let notA = mBuilder.CreateNot(a);
				return Instruction.CreateAnd(mBuilder.CreateXor(b, c), notA);
			}
		}

		// (A & B) ^ (A | C) --> A ? ~B : C -- There are 4 commuted variants.
		if (inst.mType.IsIntOrIntVectorOf(1) &&
			Match(inst, m_c_Xor(m_OneUse(m_LogicalAnd(m_Value(ref a), m_Value(ref b))), m_OneUse(m_LogicalOr(m_Value(ref c), m_Value(ref d))))))
		{
			bool needFreeze = IsSelectInst(op0) && IsSelectInst(op1) && (b == d);
			if ((b == c) || (b == d))
				Swap!(a, b);
			if (a == c)
				Swap!(c, d);
			if (a == d)
			{
				if (needFreeze)
					a = mBuilder.CreateFreeze(a);
				let notB = mBuilder.CreateNot(b);
				return Instruction.CreateSelect(a, notB, c);
			}
		}

		if (let lhs = AsICmpInst(inst.GetOperand(0)))
		{
			if (let rhs = AsICmpInst(inst.GetOperand(1)))
			{
				if (let v = FoldXorOfICmps(lhs, rhs, inst))
					return ReplaceInstUsesWith(inst, v);
			}
		}

		if (let castedXor = FoldCastedBitwiseLogic(inst))
			return castedXor;

		if (let abs = CanonicalizeAbs(inst, mBuilder))
			return abs;

		// Otherwise, if all else failed, try to hoist the xor-by-constant:
		//   (X ^ C) ^ Y --> (X ^ Y) ^ C
		// Just like we do in other places, we completely avoid the fold
		// for constantexprs, at least to avoid endless combine loop.
		if (Match(inst, m_c_Xor(m_OneUse(m_Xor(m_Value(ref x, m_Unless(m_ConstantExpr())), m_ImmConstant(ref c1))), m_Value(ref y))))
			return Instruction.CreateXor(mBuilder.CreateXor(x, y), c1);

		if (let r = ReassociateForUses(inst, mBuilder))
			return r;

		if (let canonicalized = CanonicalizeLogicFirst(inst, mBuilder))
			return canonicalized;

		if (let folded = FoldLogicOfIsFPClass(inst, op0, op1))
			return folded;

		if (let folded = CanonicalizeConditionalNegationViaMathToSelect(inst))
			return folded;

		if (let res = FoldBinOpOfDisplacedShifts(inst))
			return res;

		if (let res = FoldBitwiseLogicWithIntrinsics(inst, mBuilder))
			return res;

		return null;
	}
}
