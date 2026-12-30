// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/InstructionSimplify.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.ConstantFolding;
using static BeefLLVM.Analysis.OverflowInstAnalysis;
using static BeefLLVM.IR.FPEnv;
namespace BeefLLVM.Analysis;

static class InstructionSimplify
{
	typealias Replacement = (Value, Value);

	const int cRecursionLimit = 3;

	/// For a boolean type or a vector of boolean type, return false or a vector
	/// with every element false.
	static Constant GetFalse(IRType ty)
	{
		return ConstantInt.False(ty);
	}

	/// For a boolean type or a vector of boolean type, return true or a vector
	/// with every element true.
	static Constant GetTrue(IRType ty)
	{
		return ConstantInt.True(ty);
	}

	/// isSameCompare - Is V equivalent to the comparison "LHS Pred RHS"?
	static bool IsSameCompare(Value v, SameSignPredicate pred, Value lhs, Value rhs)
	{
		let cmp = v as CmpInst;
		if (cmp == null)
			return false;
		CmpPredicate cPred = cmp.mPredicate;
		let clhs = cmp.GetOperand(0);
		let crhs = cmp.GetOperand(1);
		if ((cPred == pred) && (clhs == lhs) && (crhs == rhs))
			return true;
		return (cPred == pred.Swapped) && (clhs == rhs) && (crhs == lhs);
	}

	/// Simplify comparison with true or false branch of select:
	///  %sel = select i1 %cond, i32 %tv, i32 %fv
	///  %cmp = icmp sle i32 %sel, %rhs
	/// Compose new comparison by substituting %sel with either %tv or %fv
	/// and see if it simplifies.
	static Value SimplifyCmpSelCase(SameSignPredicate pred, Value lhs, Value rhs, Value cond, SimplifyQuery q, int maxRecurse, Constant trueOrFalse)
	{
		let simplifiedCmp = SimplifyCmpInst(pred, lhs, rhs, q, maxRecurse);
		if (simplifiedCmp == cond)
		{
			// %cmp simplified to the select condition (%cond).
			return trueOrFalse;
		}
		else if ((simplifiedCmp == null) && IsSameCompare(cond, pred, lhs, rhs))
		{
			// It didn't simplify. However, if composed comparison is equivalent
			// to the select condition (%cond) then we can replace it.
			return trueOrFalse;
		}
		return simplifiedCmp;
	}

	/// Simplify comparison with true branch of select
	static Value SimplifyCmpSelTrueCase(SameSignPredicate pred, Value lhs, Value rhs, Value cond, SimplifyQuery q, int maxRecurse)
	{
		return SimplifyCmpSelCase(pred, lhs, rhs, cond, q, maxRecurse, GetTrue(cond.mType));
	}

	/// Simplify comparison with false branch of select
	static Value SimplifyCmpSelFalseCase(SameSignPredicate pred, Value lhs, Value rhs, Value cond, SimplifyQuery q, int maxRecurse)
	{
		return SimplifyCmpSelCase(pred, lhs, rhs, cond, q, maxRecurse, GetFalse(cond.mType));
	}

	/// We know comparison with both branches of select can be simplified, but they
	/// are not equal. This routine handles some logical simplifications.
	static Value HandleOtherCmpSelSimplifications(Value tCmp, Value fCmp, Value cond, SimplifyQuery q, int maxRecurse)
	{
		// If the false value simplified to false, then the result of the compare
		// is equal to "Cond && TCmp".  This also catches the case when the false
		// value simplified to false and the true value to true, returning "Cond".
		// Folding select to and/or isn't poison-safe in general; impliesPoison
		// checks whether folding it does not convert a well-defined value into
		// poison.
		if (Match(fCmp, m_Zero()) && ImpliesPoison(tCmp, cond))
		{
			if (let v = SimplifyAndInst(cond, tCmp, q, maxRecurse))
				return v;
		}
		// If the true value simplified to true, then the result of the compare
		// is equal to "Cond || FCmp".
		if (Match(tCmp, m_One()) && ImpliesPoison(fCmp, cond))
		{
			if (let v = SimplifyOrInst(cond, fCmp, q, maxRecurse))
				return v;
		}
		// Finally, if the false value simplified to true and the true value to
		// false, then the result of the compare is equal to "!Cond".
		if (Match(fCmp, m_One()) && Match(tCmp, m_Zero()))
		{
			if (let v = SimplifyXorInst(cond, Constant.AllOnesValue(cond.mType), q, maxRecurse))
				return v;
		}
		return null;
	}

	/// Does the given value dominate the specified phi node?
	static bool ValueDominatesPHI(Value v, PHINode p, DominatorTree dt)
	{
		var inst = v as Instruction;
		if (inst == null)
		{
			// Arguments and constants dominate all instructions.
			return true;
		}

		// If we have a DominatorTree then do a precise test.
		if (dt != null)
			return dt.Dominates(inst, p);

		// Otherwise, if the instruction is in the entry block and is not an invoke,
		// then it obviously dominates all phi nodes.
		if (inst.mParent.IsEntry && (!IsInvokeInst(inst)) && (!IsCallBrInst(inst)))
			return true;

		return false;
	}

	/// Try to simplify a binary operator of form "V op OtherOp" where V is
	/// "(B0 opex B1)" by distributing 'op' across 'opex' as
	/// "(B0 op OtherOp) opex (B1 op OtherOp)".
	static Value ExpandBinOp(Opcode opcode, Value v, Value otherOp, Opcode opcodeToExpand, SimplifyQuery q, int maxRecurse)
	{
		let b = AsBinaryOperator(v);
		if ((b == null) || (b.mOpcode != opcodeToExpand))
			return null;
		let b0 = b.GetOperand(0);
		let b1 = b.GetOperand(1);
		let l = SimplifyBinOp(opcode, b0, otherOp, q.WithoutUndef, maxRecurse);
		if (l == null)
			return null;
		let r = SimplifyBinOp(opcode, b1, otherOp, q.WithoutUndef, maxRecurse);
		if (r == null)
			return null;

		// Does the expanded pair of binops simplify to the existing binop?
		if (((l == b0) && (r == b1)) || (opcodeToExpand.IsCommutative && (l == b1) && (r == b0)))
			return b;

		// Otherwise, return "L op' R" if it simplifies.
		let s = SimplifyBinOp(opcodeToExpand, l, r, q, maxRecurse);
		if (s == null)
			return null;

		return s;
	}

	/// Try to simplify binops of form "A op (B op' C)" or the commuted variant by
	/// distributing op over op'.
	static Value ExpandCommutativeBinOp(Opcode opcode, Value l, Value r, Opcode opcodeToExpand, SimplifyQuery q, int maxRecurse)
	{
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		if (let v = ExpandBinOp(opcode, l, r, opcodeToExpand, q, maxRecurse))
			return v;
		if (let v = ExpandBinOp(opcode, r, l, opcodeToExpand, q, maxRecurse))
			return v;
		return null;
	}

	/// Generic simplifications for associative binary operations.
	/// Returns the simpler value, or null if none was found.
	static Value SimplifyAssociativeBinOp(Opcode opcode, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var maxRecurse;

		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		let op0 = AsBinaryOperator(lhs);
		let op1 = AsBinaryOperator(rhs);

		// Transform: "(A op B) op C" ==> "A op (B op C)" if it simplifies completely.
		if ((op0 != null) && (op0.mOpcode == opcode))
		{
			let a = op0.GetOperand(0);
			let b = op0.GetOperand(1);
			let c = rhs;

			// Does "B op C" simplify?
			if (let v = SimplifyBinOp(opcode, b, c, q, maxRecurse))
			{
				// It does!  Return "A op V" if it simplifies or is already available.
				// If V equals B then "A op V" is just the LHS.
				if (v == b)
					return lhs;
				// Otherwise return "A op V" if it simplifies.
				if (let w = SimplifyBinOp(opcode, a, v, q, maxRecurse))
					return w;
			}
		}

		// Transform: "A op (B op C)" ==> "(A op B) op C" if it simplifies completely.
		if ((op1 != null) && (op1.mOpcode == opcode))
		{
			let a = lhs;
			let b = op1.GetOperand(0);
			let c = op1.GetOperand(1);

			// Does "A op B" simplify?
			if (let v = SimplifyBinOp(opcode, a, b, q, maxRecurse))
			{
				// It does!  Return "V op C" if it simplifies or is already available.
				// If V equals B then "V op C" is just the RHS.
				if (v == b)
					return rhs;
				// Otherwise return "V op C" if it simplifies.
				if (let w = SimplifyBinOp(opcode, v, c, q, maxRecurse))
					return w;
			}
		}

		// The remaining transforms require commutativity as well as associativity.
		if (!opcode.IsCommutative)
			return null;

		// Transform: "(A op B) op C" ==> "(C op A) op B" if it simplifies completely.
		if ((op0 != null) && (op0.mOpcode == opcode))
		{
			let a = op0.GetOperand(0);
			let b = op0.GetOperand(1);
			let c = rhs;

			// Does "C op A" simplify?
			if (let v = SimplifyBinOp(opcode, c, a, q, maxRecurse))
			{
				// It does!  Return "V op B" if it simplifies or is already available.
				// If V equals A then "V op B" is just the LHS.
				if (v == a)
					return lhs;
				// Otherwise return "V op B" if it simplifies.
				if (let w = SimplifyBinOp(opcode, v, b, q, maxRecurse))
					return w;
			}
		}

		// Transform: "A op (B op C)" ==> "B op (C op A)" if it simplifies completely.
		if ((op1 != null) && (op1.mOpcode == opcode))
		{
			let a = lhs;
			let b = op1.GetOperand(0);
			let c = op1.GetOperand(1);

			// Does "C op A" simplify?
			if (let v = SimplifyBinOp(opcode, c, a, q, maxRecurse))
			{
				// It does!  Return "B op V" if it simplifies or is already available.
				// If V equals C then "B op V" is just the RHS.
				if (v == c)
					return rhs;
				// Otherwise return "B op V" if it simplifies.
				if (let w = SimplifyBinOp(opcode, b, v, q, maxRecurse))
					return w;
			}
		}

		return null;
	}

	/// In the case of a binary operation with a select instruction as an operand,
	/// try to simplify the binop by seeing whether evaluating it on both branches
	/// of the select results in the same value. Returns the common value if so,
	/// otherwise returns null.
	static Value ThreadBinOpOverSelect(Opcode opcode, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		Instruction si = null;
		if (IsSelectInst(lhs))
			si = (Instruction)lhs;
		else
			si = (Instruction)rhs;

		// Evaluate the BinOp on the true and false branches of the select.
		Value tv = null;
		Value fv = null;
		if (si == lhs)
		{
			tv = SimplifyBinOp(opcode, si.GetOperand(1), rhs, q, maxRecurse);
			fv = SimplifyBinOp(opcode, si.GetOperand(2), rhs, q, maxRecurse);
		}
		else
		{
			tv = SimplifyBinOp(opcode, lhs, si.GetOperand(1), q, maxRecurse);
			fv = SimplifyBinOp(opcode, lhs, si.GetOperand(2), q, maxRecurse);
		}

		// If they simplified to the same value, then return the common value.
		// If they both failed to simplify then return null.
		if (tv == fv)
			return tv;

		// If one branch simplified to undef, return the other one.
		if ((tv != null) && q.IsUndefValue(tv))
			return fv;
		if ((fv != null) && q.IsUndefValue(fv))
			return tv;

		// If applying the operation did not change the true and false select values,
		// then the result of the binop is the select itself.
		if ((tv == si.GetOperand(1)) && (fv == si.GetOperand(2)))
			return si;

		// If one branch simplified and the other did not, and the simplified
		// value is equal to the unsimplified one, return the simplified value.
		// For example, select (cond, X, X & Z) & Z -> X & Z.
		if (((fv != null) && (tv == null)) || ((tv != null) && (fv == null)))
		{
			// Check that the simplified value has the form "X op Y" where "op" is the
			// same as the original operation.
			let simplified = ((fv != null) ? fv : tv) as Instruction;
			if ((simplified != null) && (simplified.mOpcode == opcode) && (!simplified.HasPoisonGeneratingFlags))
			{
				// The value that didn't simplify is "UnsimplifiedLHS op UnsimplifiedRHS".
				// We already know that "op" is the same as for the simplified value.  See
				// if the operands match too.  If so, return the simplified value.
				let unsimplifiedBranch = (fv != null) ? si.GetOperand(1) : si.GetOperand(2);
				let unsimplifiedLHS = (si == lhs) ? unsimplifiedBranch : lhs;
				let unsimplifiedRHS = (si == lhs) ? rhs : unsimplifiedBranch;
				if ((simplified.GetOperand(0) == unsimplifiedLHS) && (simplified.GetOperand(1) == unsimplifiedRHS))
					return simplified;
				if (simplified.IsCommutative && (simplified.GetOperand(1) == unsimplifiedLHS) && (simplified.GetOperand(0) == unsimplifiedRHS))
					return simplified;
			}
		}

		return null;
	}

	/// In the case of a comparison with a select instruction, try to simplify the
	/// comparison by seeing whether both branches of the select result in the same
	/// value. Returns the common value if so, otherwise returns null.
	/// For example, if we have:
	///  %tmp = select i1 %cmp, i32 1, i32 2
	///  %cmp1 = icmp sle i32 %tmp, 3
	/// We can simplify %cmp1 to true, because both branches of select are
	/// less than 3. We compose new comparison by substituting %tmp with both
	/// branches of select and see if it can be simplified.
	static Value ThreadCmpOverSelect(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		var lhs;
		var rhs;
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		// Make sure the select is on the LHS.
		if (!IsSelectInst(lhs))
		{
			Swap!(lhs, rhs);
			pred = SameSignPredicate(pred.Swapped);
		}
		var si = (Instruction)lhs;
		let cond = si.GetOperand(0);
		let tv = si.GetOperand(1);
		let fv = si.GetOperand(2);

		// Now that we have "cmp select(Cond, TV, FV), RHS", analyse it.
		// Does "cmp TV, RHS" simplify?
		let tCmp = SimplifyCmpSelTrueCase(pred, tv, rhs, cond, q, maxRecurse);
		if (tCmp == null)
			return null;

		// Does "cmp FV, RHS" simplify?
		let fCmp = SimplifyCmpSelFalseCase(pred, fv, rhs, cond, q, maxRecurse);
		if (fCmp == null)
			return null;

		// If both sides simplified to the same value, then use it as the result of
		// the original comparison.
		if (tCmp == fCmp)
			return tCmp;

		// The remaining cases only make sense if the select condition has the same
		// type as the result of the comparison, so bail out if this is not so.
		if (cond.mType.IsVector == rhs.mType.IsVector)
			return HandleOtherCmpSelSimplifications(tCmp, fCmp, cond, q, maxRecurse);

		return null;
	}

	/// In the case of a binary operation with an operand that is a PHI instruction,
	/// try to simplify the binop by seeing whether evaluating it on the incoming
	/// phi values yields the same result for every value. If so returns the common
	/// value, otherwise returns null.
	static Value ThreadBinOpOverPHI(Opcode opcode, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		PHINode pi = null;
		if (lhs is PHINode)
		{
			pi = (PHINode)lhs;
			// Bail out if RHS and the phi may be mutually interdependent due to a loop.
			if (!ValueDominatesPHI(rhs, pi, q.mTree))
				return null;
		}
		else
		{
			pi = (PHINode)rhs;
			// Bail out if LHS and the phi may be mutually interdependent due to a loop.
			if (!ValueDominatesPHI(lhs, pi, q.mTree))
				return null;
		}

		// Evaluate the BinOp on the incoming phi values.
		Value commonValue = null;
		for (let incoming in pi.IncomingUses)
		{
			// If the incoming value is the phi node itself, it can safely be skipped.
			if (incoming.mValue == pi)
				continue;
			let inTI = pi.GetIncomingBlock(incoming).Terminator;
			let v = (pi == lhs) ? SimplifyBinOp(opcode, incoming.mValue, rhs, q.GetWithInstruction(inTI), maxRecurse) :
				SimplifyBinOp(opcode, lhs, incoming.mValue, q.GetWithInstruction(inTI), maxRecurse);
			// If the operation failed to simplify, or simplified to a different value
			// to previously, then give up.
			if ((v == null) || ((commonValue != null) && (v != commonValue)))
				return null;
			commonValue = v;
		}

		return commonValue;
	}

	/// In the case of a comparison with a PHI instruction, try to simplify the
	/// comparison by seeing whether comparing with all of the incoming phi values
	/// yields the same result every time. If so returns the common result,
	/// otherwise returns null.
	static Value ThreadCmpOverPHI(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		var lhs;
		var rhs;
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return null;

		// Make sure the phi is on the LHS.
		if (!(lhs is PHINode))
		{
			Swap!(lhs, rhs);
			pred = SameSignPredicate(pred.Swapped);
		}
		let pi = (PHINode)lhs;

		// Bail out if RHS and the phi may be mutually interdependent due to a loop.
		if (!ValueDominatesPHI(rhs, pi, q.mTree))
			return null;

		// Evaluate the BinOp on the incoming phi values.
		Value commonValue = null;
		for (int u = 0, int e = pi.NumIncoming; u < e; u++)
		{
			let incoming = pi.GetIncomingValue(u);
			let inTI = pi.GetIncomingBlock(u).Terminator;
			// If the incoming value is the phi node itself, it can safely be skipped.
			if (incoming == pi)
				continue;
			// Change the context instruction to the "edge" that flows into the phi.
			// This is important because that is where incoming is actually "evaluated"
			// even though it is used later somewhere else.
			let v = SimplifyCmpInst(pred, incoming, rhs, q.GetWithInstruction(inTI), maxRecurse);
			// If the operation failed to simplify, or simplified to a different value
			// to previously, then give up.
			if ((v == null) || ((commonValue != null) && (v != commonValue)))
				return null;
			commonValue = v;
		}

		return commonValue;
	}

	static Constant FoldOrCommuteConstant(Opcode opcode, ref Value op0, ref Value op1, SimplifyQuery q)
	{
		if (let clhs = op0 as Constant)
		{
			if (let crhs = op1 as Constant)
			{
				switch (opcode)
				{
				case .FAdd, .FSub, .FMul, .FDiv, .FRem:
					if (q.mContext != null)
						return ConstantFolding.ConstantFoldFPInstOperands(opcode, clhs, crhs, q.mLayout, q.mContext);
					fallthrough;
				default:
					break;
				}
				return ConstantFolding.ConstantFoldBinaryOpOperands(opcode, clhs, crhs, q.mLayout);
			}

			// Canonicalize the constant to the RHS if this is a commutative operation.
			if (opcode.IsCommutative)
				Swap!(op0, op1);
		}
		return null;
	}

	/// Given operands for an Add, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyAddInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.Add, ref op0, ref op1, q))
			return c;

		// X + poison -> poison
		if (op1 is PoisonValue)
			return op1;

		// X + undef -> undef
		if (q.IsUndefValue(op1))
			return op1;

		// X + 0 -> X
		if (Match(op1, m_Zero()))
			return op0;

		// If two operands are negative, return 0.
		if (IsKnownNegation(op0, op1))
			return Constant.NullValue(op0.mType);

		// X + (Y - X) -> Y
		// (Y - X) + X -> Y
		// Eg: X + -X -> 0
		Value y = null;
		if (Match(op1, m_Sub(m_Value(ref y), m_Specific(op0))) || Match(op0, m_Sub(m_Value(ref y), m_Specific(op1))))
			return y;

		// X + ~X -> -1   since   ~X = -X-1
		let ty = op0.mType;
		if (Match(op0, m_Not(m_Specific(op1))) || Match(op1, m_Not(m_Specific(op0))))
			return Constant.AllOnesValue(ty);

		// add nsw/nuw (xor Y, signmask), signmask --> Y
		// The no-wrapping add guarantees that the top bit will be set by the add.
		// Therefore, the xor must be clearing the already set sign bit of Y.
		if ((isNSW || isNUW) && Match(op1, m_SignMask()) && Match(op0, m_Xor(m_Value(ref y), m_SignMask())))
			return y;

		// add nuw %x, -1  ->  -1, because %x can only be 0.
		if (isNUW && Match(op1, m_AllOnes()))
			return op1;

		// Which is -1.
		// i1 add -> xor.
		if ((maxRecurse != 0) && op0.mType.IsIntOrIntVectorOf(1))
		{
			if (let v = SimplifyXorInst(op0, op1, q, maxRecurse - 1))
				return v;
		}

		// Try some generic simplifications for associative operations.
		if (let v = SimplifyAssociativeBinOp(.Add, op0, op1, q, maxRecurse))
			return v;

		// Threading Add over selects and phi nodes is pointless, so don't bother.
		// Threading over the select in "A + select(cond, B, C)" means evaluating
		// "A+B" and "A+C" and seeing if they are equal; but they are equal if and
		// only if B and C are equal.  If B and C are equal then (since we assume
		// that operands have already been simplified) "select(cond, B, C)" should
		// have been simplified to the common value of B and C already.  Analysing
		// "A+B" and "A+C" thus gains nothing, but costs compile time.  Similarly
		// for threading over phi nodes.
		return null;
	}

	/// Given operands for an Add, fold the result or return null.
	public static Value SimplifyAddInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery query)
	{
		return SimplifyAddInst(op0, op1, isNSW, isNUW, query, cRecursionLimit);
	}

	/// Compute the base pointer and cumulative constant offsets for V.
	///
	/// This strips all constant offsets off of V, leaving it the base pointer, and
	/// accumulates the total constant offset applied in the returned constant.
	/// It returns zero if there are no constant offsets applied.
	///
	/// This is very similar to stripAndAccumulateConstantOffsets(), except it
	/// normalizes the offset bitwidth to the stripped pointer type, not the
	/// original pointer type.
	static APInt StripAndComputeConstantOffsets(DataLayout dl, ref Value v)
	{
		var offset = APInt.Zero(dl.IndexBits(v.mType.AddressSpace));
		v = v.StripAndAccumulateConstantOffsets(dl, ref offset, true);
		// As that strip may trace through `addrspacecast`, need to sext or trunc
		// the offset calculated.
		return offset.SExtOrTrunc(dl.IndexBits(v.mType.AddressSpace));
	}

	/// Compute the constant difference between two pointer values.
	/// If the difference is not a constant, returns zero.
	static Constant ComputePointerDifference(DataLayout dl, Value lhs, Value rhs)
	{
		var lhs;
		var rhs;
		let lhsOffset = StripAndComputeConstantOffsets(dl, ref lhs);
		let rhsOffset = StripAndComputeConstantOffsets(dl, ref rhs);

		// If LHS and RHS are not related via constant offsets to the same base
		// value, there is nothing we can do here.
		if (lhs != rhs)
			return null;

		// Otherwise, the difference of LHS - RHS can be computed as:
		//    LHS - RHS
		//  = (LHSOffset + Base) - (RHSOffset + Base)
		//  = LHSOffset - RHSOffset
		Constant res = ConstantInt.Get(lhs.Context, lhsOffset - rhsOffset);
		if (let vecTy = lhs.mType.AsVector)
			res = ConstantAggregate.Splat(vecTy.ElementCount, res);
		return res;
	}

	/// Test if there is a dominating equivalence condition for the
	/// two operands. If there is, try to reduce the binary operation
	/// between the two operands.
	/// Example: Op0 - Op1 --> 0 when Op0 == Op1
	static Value SimplifyByDomEq(Opcode opcode, Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		// Recursive run it can not get any benefit
		if (maxRecurse != cRecursionLimit)
			return null;

		bool? imp = IsImpliedByDomCondition(SameSignPredicate(.IEQ), op0, op1, q.mContext, q.mLayout);
		if (imp.HasValue && imp.Value)
		{
			let ty = op0.mType;
			switch (opcode)
			{
			case .Sub, .Xor, .URem, .SRem:
				return Constant.NullValue(ty);
			case .SDiv, .UDiv:
				return ConstantInt.Get(ty, 1);
			case .And, .Or:
				// Could be either one - choose Op1 since that's more likely a constant.
				return op1;
			default:
				break;
			}
		}
		return null;
	}

	/// Given operands for a Sub, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifySubInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.Sub, ref op0, ref op1, q))
			return c;

		// X - poison -> poison
		// poison - X -> poison
		if ((op0 is PoisonValue) || (op1 is PoisonValue))
			return PoisonValue.Get(op0.mType);

		// X - undef -> undef
		// undef - X -> undef
		if (q.IsUndefValue(op0) || q.IsUndefValue(op1))
			return UndefValue.Get(op0.mType);

		// X - 0 -> X
		if (Match(op1, m_Zero()))
			return op0;

		// X - X -> 0
		if (op0 == op1)
			return Constant.NullValue(op0.mType);

		// Is this a negation?
		if (Match(op0, m_Zero()))
		{
			// 0 - X -> 0 if the sub is NUW.
			if (isNUW)
				return Constant.NullValue(op0.mType);

			let known = ComputeKnownBits(op1, q);
			if (known.mZero.IsSignedMax)
			{
				// Op1 is either 0 or the minimum signed value. If the sub is NSW, then
				// Op1 must be 0 because negating the minimum signed value is undefined.
				if (isNSW)
					return Constant.NullValue(op0.mType);

				// 0 - X -> X if X is 0 or the minimum signed value.
				return op1;
			}
		}

		// (X + Y) - Z -> X + (Y - Z) or Y + (X - Z) if everything simplifies.
		// For example, (X + Y) - Y -> X; (Y + X) - Y -> X
		Value x = null;
		Value y = null;
		var z = op1;
		if ((maxRecurse != 0) && Match(op0, m_Add(m_Value(ref x), m_Value(ref y))))
		{
			// (X + Y) - Z
			// See if "V === Y - Z" simplifies.
			if (let v = SimplifyBinOp(.Sub, y, z, q, maxRecurse - 1))
			{
				// It does!  Now see if "X + V" simplifies.
				if (let w = SimplifyBinOp(.Add, x, v, q, maxRecurse - 1))
				{
					// It does, we successfully reassociated!
					return w;
				}
			}
			// See if "V === X - Z" simplifies.
			if (let v = SimplifyBinOp(.Sub, x, z, q, maxRecurse - 1))
			{
				// It does!  Now see if "Y + V" simplifies.
				if (let w = SimplifyBinOp(.Add, y, v, q, maxRecurse - 1))
				{
					// It does, we successfully reassociated!
					return w;
				}
			}
		}

		// X - (Y + Z) -> (X - Y) - Z or (X - Z) - Y if everything simplifies.
		// For example, X - (X + 1) -> -1
		x = op0;
		if ((maxRecurse != 0) && Match(op1, m_Add(m_Value(ref y), m_Value(ref z))))
		{
			// X - (Y + Z)
			// See if "V === X - Y" simplifies.
			if (let v = SimplifyBinOp(.Sub, x, y, q, maxRecurse - 1))
			{
				// It does!  Now see if "V - Z" simplifies.
				if (let w = SimplifyBinOp(.Sub, v, z, q, maxRecurse - 1))
				{
					// It does, we successfully reassociated!
					return w;
				}
			}
			// See if "V === X - Z" simplifies.
			if (let v = SimplifyBinOp(.Sub, x, z, q, maxRecurse - 1))
			{
				// It does!  Now see if "V - Y" simplifies.
				if (let w = SimplifyBinOp(.Sub, v, y, q, maxRecurse - 1))
				{
					// It does, we successfully reassociated!
					return w;
				}
			}
		}

		// Z - (X - Y) -> (Z - X) + Y if everything simplifies.
		// For example, X - (X - Y) -> Y.
		z = op0;
		if ((maxRecurse != 0) && Match(op1, m_Sub(m_Value(ref x), m_Value(ref y))))
		{
			// Z - (X - Y)
			// See if "V === Z - X" simplifies.
			if (let v = SimplifyBinOp(.Sub, z, x, q, maxRecurse - 1))
			{
				// It does!  Now see if "V + Y" simplifies.
				if (let w = SimplifyBinOp(.Add, v, y, q, maxRecurse - 1))
				{
					// It does, we successfully reassociated!
					return w;
				}
			}
		}

		// trunc(X) - trunc(Y) -> trunc(X - Y) if everything simplifies.
		if ((maxRecurse != 0) && Match(op0, m_Trunc(m_Value(ref x))) && Match(op1, m_Trunc(m_Value(ref y))))
		{
			if (x.mType == y.mType)
			{
				// See if "V === X - Y" simplifies.
				if (let v = SimplifyBinOp(.Sub, x, y, q, maxRecurse - 1))
				{
					// It does!  Now see if "trunc V" simplifies.
					if (let w = SimplifyCastInst(.Trunc, v, op0.mType, q, maxRecurse - 1))
					{
						// It does, return the simplified "trunc V".
						return w;
					}
				}
			}
		}

		// Variations on GEP(base, I, ...) - GEP(base, i, ...) -> GEP(null, I-i, ...).
		if (Match(op0, m_PtrToIntOrAddr(m_Value(ref x))) && Match(op1, m_PtrToIntOrAddr(m_Value(ref y))))
		{
			if (let result = ComputePointerDifference(q.mLayout, x, y))
				return ConstantFolding.ConstantFoldIntegerCast(result, op0.mType, true, q.mLayout);
		}

		// i1 sub -> xor.
		if ((maxRecurse != 0) && op0.mType.IsIntOrIntVectorOf(1))
		{
			if (let v = SimplifyXorInst(op0, op1, q, maxRecurse - 1))
				return v;
		}

		// Threading Sub over selects and phi nodes is pointless, so don't bother.
		// Threading over the select in "A - select(cond, B, C)" means evaluating
		// "A-B" and "A-C" and seeing if they are equal; but they are equal if and
		// only if B and C are equal.  If B and C are equal then (since we assume
		// that operands have already been simplified) "select(cond, B, C)" should
		// have been simplified to the common value of B and C already.  Analysing
		// "A-B" and "A-C" thus gains nothing, but costs compile time.  Similarly
		// for threading over phi nodes.
		if (let v = SimplifyByDomEq(.Sub, op0, op1, q, maxRecurse))
			return v;

		// (sub nuw C_Mask, (xor X, C_Mask)) -> X
		if (isNUW)
		{
			Value x = null;
			if (Match(op1, m_Xor(m_Value(ref x), m_Specific(op0))) && Match(op0, m_LowBitMask()))
				return x;
		}

		return null;
	}

	/// Given operands for a Sub, fold the result or return null.
	public static Value SimplifySubInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q)
	{
		return SimplifySubInst(op0, op1, isNSW, isNUW, q, cRecursionLimit);
	}

	/// Given operands for a Mul, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyMulInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.Mul, ref op0, ref op1, q))
			return c;

		// X * poison -> poison
		if (op1 is PoisonValue)
			return op1;

		// X * undef -> 0
		// X * 0 -> 0
		if (q.IsUndefValue(op1) || Match(op1, m_Zero()))
			return Constant.NullValue(op0.mType);

		// X * 1 -> X
		if (Match(op1, m_One()))
			return op0;

		// (X / Y) * Y -> X if the division is exact.
		Value x = null;
		if (q.mFlagQuery.mUseInstrInfo &&
			(Match(op0, m_Exact(m_IDiv(m_Value(ref x), m_Specific(op1)))) || Match(op1, m_Exact(m_IDiv(m_Value(ref x), m_Specific(op0))))))
		{
			// (X / Y) * Y
			// Y * (X / Y)
			return x;
		}

		if (op0.mType.IsIntOrIntVectorOf(1))
		{
			// mul i1 nsw is a special-case because -1 * -1 is poison (+1 is not
			// representable). All other cases reduce to 0, so just return 0.
			if (isNSW)
				return Constant.NullValue(op0.mType);

			// Treat "mul i1" as "and i1".
			if (maxRecurse != 0)
			{
				if (let v = SimplifyAndInst(op0, op1, q, maxRecurse - 1))
					return v;
			}
		}

		// Try some generic simplifications for associative operations.
		if (let v = SimplifyAssociativeBinOp(.Mul, op0, op1, q, maxRecurse))
			return v;

		// Mul distributes over Add. Try some generic simplifications based on this.
		if (let v = ExpandCommutativeBinOp(.Mul, op0, op1, .Add, q, maxRecurse))
			return v;

		// If the operation is with the result of a select instruction, check whether
		// operating on either branch of the select always yields the same value.
		if (IsSelectInst(op0) || IsSelectInst(op1))
		{
			if (let v = ThreadBinOpOverSelect(.Mul, op0, op1, q, maxRecurse))
				return v;
		}

		// If the operation is with the result of a phi instruction, check whether
		// operating on all incoming values of the phi always yields the same value.
		if ((op0 is PHINode) || (op1 is PHINode))
		{
			if (let v = ThreadBinOpOverPHI(.Mul, op0, op1, q, maxRecurse))
				return v;
		}

		return null;
	}

	/// Given operands for a Mul, fold the result or return null.
	public static Value SimplifyMulInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q)
	{
		return SimplifyMulInst(op0, op1, isNSW, isNUW, q, cRecursionLimit);
	}

	/// Given a predicate and two operands, return true if the comparison is true.
	/// This is a helper for div/rem simplification where we return some other value
	/// when we can prove a relationship between the operands.
	static bool IsICmpTrue(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		let v = SimplifyICmpInst(pred, lhs, rhs, q, maxRecurse);
		let c = v as Constant;
		return (c != null) && c.IsAllOnesValue;
	}

	/// Return true if we can simplify X / Y to 0. Remainder can adapt that answer
	/// to simplify X % Y to X.
	static bool IsDivZero(Value x, Value y, SimplifyQuery q, int maxRecurse, bool isSigned)
	{
		var y;
		var maxRecurse;
		// Recursion is always used, so bail out at once if we already hit the limit.
		if (maxRecurse-- == 0)
			return false;

		if (isSigned)
		{
			// (X srem Y) sdiv Y --> 0
			if (Match(x, m_SRem(m_Value(), m_Specific(y))))
				return true;

			// |X| / |Y| --> 0
			//
			// We require that 1 operand is a simple constant. That could be extended to
			// 2 variables if we computed the sign bit for each.
			//
			// Make sure that a constant is not the minimum signed value because taking
			// the abs() of that is undefined.
			let ty = x.mType;
			APInt c = default;
			if (Match(x, m_APInt(ref c)) && (!c.IsSignedMin))
			{
				// Is the variable divisor magnitude always greater than the constant
				// dividend magnitude?
				// |Y| > |C| --> Y < -abs(C) or Y > abs(C)
				let posDividendC = ConstantInt.Get(ty, c.Abs());
				let negDividendC = ConstantInt.Get(ty, -c.Abs());
				if (IsICmpTrue(SameSignPredicate(.ISLT), y, negDividendC, q, maxRecurse) ||
					IsICmpTrue(SameSignPredicate(.ISGT), y, posDividendC, q, maxRecurse))
					return true;
			}
			if (Match(y, m_APInt(ref c)))
			{
				// Special-case: we can't take the abs() of a minimum signed value. If
				// that's the divisor, then all we have to do is prove that the dividend
				// is also not the minimum signed value.
				if (c.IsSignedMin)
					return IsICmpTrue(SameSignPredicate(.INE), x, y, q, maxRecurse);

				// Is the variable dividend magnitude always less than the constant
				// divisor magnitude?
				// |X| < |C| --> X > -abs(C) and X < abs(C)
				let posDivisorC = ConstantInt.Get(ty, c.Abs());
				let negDivisorC = ConstantInt.Get(ty, -c.Abs());
				if (IsICmpTrue(SameSignPredicate(.ISGT), x, negDivisorC, q, maxRecurse) &&
					IsICmpTrue(SameSignPredicate(.ISLT), x, posDivisorC, q, maxRecurse))
					return true;
			}
			return false;
		}

		// IsSigned == false.
		// Is the unsigned dividend known to be less than a constant divisor?
		// TODO: Convert this (and above) to range analysis
		//      ("computeConstantRangeIncludingKnownBits")?
		APInt c = default;
		if (Match(y, m_APInt(ref c)) && ComputeKnownBits(x, q).MaxValue.ULt(c))
			return true;

		// Try again for any divisor:
		// Is the dividend unsigned less than the divisor?
		return IsICmpTrue(SameSignPredicate(.IULT), x, y, q, maxRecurse);
	}

	/// Check for common or similar folds of integer division or integer remainder.
	/// This applies to all 4 opcodes (sdiv/udiv/srem/urem).
	static Value SimplifyDivRem(Opcode opcode, Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op1;
		bool isDiv = (opcode == .SDiv) || (opcode == .UDiv);
		bool isSigned = (opcode == .SDiv) || (opcode == .SRem);

		let ty = op0.mType;

		// X / undef -> poison
		// X % undef -> poison
		if (q.IsUndefValue(op1) || (op1 is PoisonValue))
			return PoisonValue.Get(ty);

		// X / 0 -> poison
		// X % 0 -> poison
		// We don't need to preserve faults!
		if (Match(op1, m_Zero()))
			return PoisonValue.Get(ty);

		// poison / X -> poison
		// poison % X -> poison
		if (op0 is PoisonValue)
			return op0;

		// undef / X -> 0
		// undef % X -> 0
		if (q.IsUndefValue(op0))
			return Constant.NullValue(ty);

		// 0 / X -> 0
		// 0 % X -> 0
		if (Match(op0, m_Zero()))
			return Constant.NullValue(op0.mType);

		// X / X -> 1
		// X % X -> 0
		if (op0 == op1)
			return isDiv ? ConstantInt.Get(ty, 1) : Constant.NullValue(ty);

		let known = ComputeKnownBits(op1, q);
		// X / 0 -> poison
		// X % 0 -> poison
		// If the divisor is known to be zero, just return poison. This can happen in
		// some cases where its provable indirectly the denominator is zero but it's
		// not trivially simplifiable (i.e known zero through a phi node).
		if (known.IsZero)
			return PoisonValue.Get(ty);

		// X / 1 -> X
		// X % 1 -> 0
		// If the divisor can only be zero or one, we can't have division-by-zero
		// or remainder-by-zero, so assume the divisor is 1.
		//   e.g. 1, zext (i8 X), sdiv X (Y and 1)
		if (known.CountMinLeadingZeros == (known.BitWidth - 1))
			return isDiv ? op0 : Constant.NullValue(ty);

		// If X * Y does not overflow, then:
		//   X * Y / Y -> X
		//   X * Y % Y -> 0
		Value x = null;
		if (Match(op0, m_c_Mul(m_Value(ref x), m_Specific(op1))))
		{
			let mul = (User)op0;
			// The multiplication can't overflow if it is defined not to, or if
			// X == A / Y for some A.
			if ((isSigned && q.mFlagQuery.HasNoSignedWrap(mul)) || ((!isSigned) && q.mFlagQuery.HasNoUnsignedWrap(mul)) ||
				(isSigned && Match(x, m_SDiv(m_Value(), m_Specific(op1)))) || ((!isSigned) && Match(x, m_UDiv(m_Value(), m_Specific(op1)))))
				return isDiv ? x : Constant.NullValue(op0.mType);
		}

		if (IsDivZero(op0, op1, q, maxRecurse, isSigned))
			return isDiv ? Constant.NullValue(op0.mType) : op0;

		if (let v = SimplifyByDomEq(opcode, op0, op1, q, maxRecurse))
			return v;

		// If the operation is with the result of a select instruction, check whether
		// operating on either branch of the select always yields the same value.
		if (IsSelectInst(op0) || IsSelectInst(op1))
		{
			if (let v = ThreadBinOpOverSelect(opcode, op0, op1, q, maxRecurse))
				return v;
		}

		// If the operation is with the result of a phi instruction, check whether
		// operating on all incoming values of the phi always yields the same value.
		if ((op0 is PHINode) || (op1 is PHINode))
		{
			if (let v = ThreadBinOpOverPHI(opcode, op0, op1, q, maxRecurse))
				return v;
		}

		return null;
	}

	/// These are simplifications common to SDiv and UDiv.
	static Value SimplifyDiv(Opcode opcode, Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(opcode, ref op0, ref op1, q))
			return c;

		if (let v = SimplifyDivRem(opcode, op0, op1, q, maxRecurse))
			return v;

		APInt divC = default;
		if (isExact && Match(op1, m_APInt(ref divC)))
		{
			// If this is an exact divide by a constant, then the dividend (Op0) must
			// have at least as many trailing zeros as the divisor to divide evenly. If
			// it has less trailing zeros, then the result must be poison.
			if (divC.CountTrailingZeros() != 0)
			{
				let knownOp0 = ComputeKnownBits(op0, q);
				if (knownOp0.CountMaxTrailingZeros < divC.CountTrailingZeros())
					return PoisonValue.Get(op0.mType);
			}

			// udiv exact (mul nsw X, C), C --> X
			// sdiv exact (mul nuw X, C), C --> X
			// where C is not a power of 2.
			Value x = null;
			if ((!divC.IsPowerOf2) &&
				((opcode == .UDiv) ? Match(op0, m_NSWMul(m_Value(ref x), m_Specific(op1))) : Match(op0, m_NUWMul(m_Value(ref x), m_Specific(op1)))))
				return x;
		}

		return null;
	}

	/// These are simplifications common to SRem and URem.
	static Value SimplifyRem(Opcode opcode, Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(opcode, ref op0, ref op1, q))
			return c;

		if (let v = SimplifyDivRem(opcode, op0, op1, q, maxRecurse))
			return v;

		// (X << Y) % X -> 0
		if (q.mFlagQuery.mUseInstrInfo)
		{
			if (((opcode == .SRem) && Match(op0, m_NSWShl(m_Specific(op1), m_Value()))) ||
				((opcode == .URem) && Match(op0, m_NUWShl(m_Specific(op1), m_Value()))))
				return Constant.NullValue(op0.mType);

			APInt c0 = default;
			if (Match(op1, m_APInt(ref c0)))
			{
				// (srem (mul nsw X, C1), C0) -> 0 if C1 s% C0 == 0
				// (urem (mul nuw X, C1), C0) -> 0 if C1 u% C0 == 0
				if ((opcode == .SRem) ? Match(op0, m_NSWMul(m_Value(), m_CheckedInt(scope (c) => c.SRem(c0).IsZero))) :
					Match(op0, m_NUWMul(m_Value(), m_CheckedInt(scope (c) => c.URem(c0).IsZero))))
					return Constant.NullValue(op0.mType);
			}
		}
		return null;
	}

	/// Given operands for an SDiv, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifySDivInst(Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		// If two operands are negated and no signed overflow, return -1.
		if (IsKnownNegation(op0, op1, true))
			return Constant.AllOnesValue(op0.mType);

		return SimplifyDiv(.SDiv, op0, op1, isExact, q, maxRecurse);
	}

	/// Given operands for an SDiv, fold the result or return null.
	public static Value SimplifySDivInst(Value op0, Value op1, bool isExact, SimplifyQuery q)
	{
		return SimplifySDivInst(op0, op1, isExact, q, cRecursionLimit);
	}

	/// Given operands for a UDiv, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyUDivInst(Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		return SimplifyDiv(.UDiv, op0, op1, isExact, q, maxRecurse);
	}

	/// Given operands for a UDiv, fold the result or return null.
	public static Value SimplifyUDivInst(Value op0, Value op1, bool isExact, SimplifyQuery q)
	{
		return SimplifyUDivInst(op0, op1, isExact, q, cRecursionLimit);
	}

	/// Given operands for an SRem, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifySRemInst(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		// If the divisor is 0, the result is undefined, so assume the divisor is -1.
		// srem Op0, (sext i1 X) --> srem Op0, -1 --> 0
		Value x = null;
		if (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			return Constant.NullValue(op0.mType);

		// If the two operands are negated, return 0.
		if (IsKnownNegation(op0, op1))
			return Constant.NullValue(op0.mType);

		return SimplifyRem(.SRem, op0, op1, q, maxRecurse);
	}

	/// Given operands for an SRem, fold the result or return null.
	public static Value SimplifySRemInst(Value op0, Value op1, SimplifyQuery q)
	{
		return SimplifySRemInst(op0, op1, q, cRecursionLimit);
	}

	/// Given operands for a URem, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyURemInst(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		return SimplifyRem(.URem, op0, op1, q, maxRecurse);
	}

	/// Given operands for a URem, fold the result or return null.
	public static Value SimplifyURemInst(Value op0, Value op1, SimplifyQuery q)
	{
		return SimplifyURemInst(op0, op1, q, cRecursionLimit);
	}

	/// Returns true if a shift by Amount always yields poison.
	static bool IsPoisonShift(Value amount, SimplifyQuery q)
	{
		let c = amount as Constant;
		if (c == null)
			return false;

		// X shift by undef -> poison because it may shift by the bitwidth.
		if (q.IsUndefValue(c))
			return true;

		// Shifting by the bitwidth or more is poison. This covers scalars and
		// fixed/scalable vectors with splat constants.
		APInt amountC = default;
		if (Match(c, m_APInt(ref amountC)) && amountC.UGe((uint64)amountC.Width))
			return true;

		// Try harder for fixed-length vectors:
		// If all lanes of a vector shift are poison, the whole shift is poison.
		if (IsConstantVector(c) || IsConstantDataVector(c))
		{
			for (int i = 0, int end = (int)c.mType.NumElements; i != end; i++)
			{
				if (!IsPoisonShift(c.GetAggregateElement(i), q))
					return false;
			}
			return true;
		}

		return false;
	}

	/// Given operands for an Shl, LShr or AShr, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyShift(Opcode opcode, Value op0, Value op1, bool isNSW, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(opcode, ref op0, ref op1, q))
			return c;

		// poison shift by X -> poison
		if (op0 is PoisonValue)
			return op0;

		// 0 shift by X -> 0
		if (Match(op0, m_Zero()))
			return Constant.NullValue(op0.mType);

		// X shift by 0 -> X
		// Shift-by-sign-extended bool must be shift-by-0 because shift-by-all-ones
		// would be poison.
		Value x = null;
		if (Match(op1, m_Zero()) || (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1)))
			return op0;

		// Fold undefined shifts.
		if (IsPoisonShift(op1, q))
			return PoisonValue.Get(op0.mType);

		// If the operation is with the result of a select instruction, check whether
		// operating on either branch of the select always yields the same value.
		if (IsSelectInst(op0) || IsSelectInst(op1))
		{
			if (let v = ThreadBinOpOverSelect(opcode, op0, op1, q, maxRecurse))
				return v;
		}

		// If the operation is with the result of a phi instruction, check whether
		// operating on all incoming values of the phi always yields the same value.
		if ((op0 is PHINode) || (op1 is PHINode))
		{
			if (let v = ThreadBinOpOverPHI(opcode, op0, op1, q, maxRecurse))
				return v;
		}

		// If any bits in the shift amount make that value greater than or equal to
		// the number of bits in the type, the shift is undefined.
		let knownAmt = ComputeKnownBits(op1, q);
		if (knownAmt.MinValue.UGe((uint64)knownAmt.BitWidth))
			return PoisonValue.Get(op0.mType);

		// If all valid bits in the shift amount are known zero, the first operand is
		// unchanged.
		int numValidShiftBits = MathExtras.Log2Ceil((uint64)(knownAmt.BitWidth));
		if (knownAmt.CountMinTrailingZeros >= numValidShiftBits)
			return op0;

		// Check for nsw shl leading to a poison value.
		if (isNSW)
		{
			let knownVal = ComputeKnownBits(op0, q);
			var knownShl = KnownBits.Shl(knownVal, knownAmt);

			if (knownVal.mZero.IsNegative)
				knownShl.mZero.SetSignBit();
			if (knownVal.mOne.IsNegative)
				knownShl.mOne.SetSignBit();

			if (knownShl.HasConflict)
				return PoisonValue.Get(op0.mType);
		}

		return null;
	}

	/// Given operands for an LShr or AShr, see if we can fold the result.  If not,
	/// this returns null.
	static Value SimplifyRightShift(Opcode opcode, Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		if (let v = SimplifyShift(opcode, op0, op1, false, q, maxRecurse))
			return v;

		// X >> X -> 0
		if (op0 == op1)
			return Constant.NullValue(op0.mType);

		// undef >> X -> 0
		// undef >> X -> undef (if it's exact)
		if (q.IsUndefValue(op0))
			return isExact ? op0 : Constant.NullValue(op0.mType);

		// The low bit cannot be shifted out of an exact shift if it is set.
		// TODO: Generalize by counting trailing zeros (see fold for exact division).
		if (isExact)
		{
			let op0Known = ComputeKnownBits(op0, q);
			if (op0Known.mOne[0])
				return op0;
		}

		return null;
	}

	/// Given operands for an Shl, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyShlInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q, int maxRecurse)
	{
		var op1;
		if (let v = SimplifyShift(.Shl, op0, op1, isNSW, q, maxRecurse))
			return v;

		let ty = op0.mType;
		// undef << X -> 0
		// undef << X -> undef if (if it's NSW/NUW)
		if (q.IsUndefValue(op0))
			return (isNSW || isNUW) ? op0 : Constant.NullValue(ty);

		// (X >> A) << A -> X
		Value x = null;
		if (q.mFlagQuery.mUseInstrInfo && Match(op0, m_Exact(m_Shr(m_Value(ref x), m_Specific(op1)))))
			return x;

		// shl nuw i8 C, %x  ->  C  iff C has sign bit set.
		if (isNUW && Match(op0, m_Negative()))
			return op0;

		// NOTE: could use computeKnownBits() / LazyValueInfo,
		// but the cost-benefit analysis suggests it isn't worth it.
		// "nuw" guarantees that only zeros are shifted out, and "nsw" guarantees
		// that the sign-bit does not change, so the only input that does not
		// produce poison is 0, and "0 << (bitwidth-1) --> 0".
		if (isNSW && isNUW && Match(op1, m_SpecificInt((uint64)(ty.ScalarSizeInBits - 1))))
			return Constant.NullValue(ty);

		return null;
	}

	/// Given operands for a Shl, fold the result or return null.
	public static Value SimplifyShlInst(Value op0, Value op1, bool isNSW, bool isNUW, SimplifyQuery q)
	{
		return SimplifyShlInst(op0, op1, isNSW, isNUW, q, cRecursionLimit);
	}

	/// Given operands for an LShr, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyLShrInst(Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		var op1;
		if (let v = SimplifyRightShift(.LShr, op0, op1, isExact, q, maxRecurse))
			return v;

		// (X << A) >> A -> X
		Value x = null;
		if (q.mFlagQuery.mUseInstrInfo && Match(op0, m_NUWShl(m_Value(ref x), m_Specific(op1))))
			return x;

		// ((X << A) | Y) >> A -> X  if effective width of Y is not larger than A.
		// We can return X as we do in the above case since OR alters no bits in X.
		// SimplifyDemandedBits in InstCombine can do more general optimization for
		// bit manipulation. This pattern aims to provide opportunities for other
		// optimizers by supporting a simple but common case in InstSimplify.
		Value y = null;
		APInt shRAmt = default;
		APInt shLAmt = default;
		if (q.mFlagQuery.mUseInstrInfo && Match(op1, m_APInt(ref shRAmt)) &&
			Match(op0, m_c_Or(m_NUWShl(m_Value(ref x), m_APInt(ref shLAmt)), m_Value(ref y))) && (shRAmt == shLAmt))
		{
			let yKnown = ComputeKnownBits(y, q);
			int effWidthY = yKnown.CountMaxActiveBits;
			if (shRAmt.UGe((uint64)effWidthY))
				return x;
		}

		return null;
	}

	/// Given operands for a LShr, fold the result or return null.
	public static Value SimplifyLShrInst(Value op0, Value op1, bool isExact, SimplifyQuery q)
	{
		return SimplifyLShrInst(op0, op1, isExact, q, cRecursionLimit);
	}

	/// Given operands for an AShr, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyAShrInst(Value op0, Value op1, bool isExact, SimplifyQuery q, int maxRecurse)
	{
		var op1;
		if (let v = SimplifyRightShift(.AShr, op0, op1, isExact, q, maxRecurse))
			return v;

		// -1 >>a X --> -1
		// (-1 << X) a>> X --> -1
		// We could return the original -1 constant to preserve poison elements.
		if (Match(op0, m_AllOnes()) || Match(op0, m_Shl(m_AllOnes(), m_Specific(op1))))
			return Constant.AllOnesValue(op0.mType);

		// (X << A) >> A -> X
		Value x = null;
		if (q.mFlagQuery.mUseInstrInfo && Match(op0, m_NSWShl(m_Value(ref x), m_Specific(op1))))
			return x;

		// Arithmetic shifting an all-sign-bit value is a no-op.
		int numSignBits = ComputeNumSignBits(op0, q.mLayout, q.mAssumptions, q.mContext, q.mTree);
		if (numSignBits == op0.mType.ScalarSizeInBits)
			return op0;

		return null;
	}

	/// Given operands for a AShr, fold the result or return nulll.
	public static Value SimplifyAShrInst(Value op0, Value op1, bool isExact, SimplifyQuery q)
	{
		return SimplifyAShrInst(op0, op1, isExact, q, cRecursionLimit);
	}

	/// Commuted variants are assumed to be handled by calling this function again
	/// with the parameters swapped.
	static Value SimplifyUnsignedRangeCheck(CmpInst zeroICmp, CmpInst unsignedICmp, bool isAnd, SimplifyQuery q)
	{
		Value x = null;
		Value y = null;

		SameSignPredicate eqPred = .();
		if ((!Match(zeroICmp, m_ICmp(ref eqPred, m_Value(ref y), m_Zero()))) || (!eqPred.IsEquality))
			return null;

		SameSignPredicate unsignedPred = .();

		Value a = null;
		Value b = null;
		// Y = (A - B);
		if (Match(y, m_Sub(m_Value(ref a), m_Value(ref b))))
		{
			if (Match(unsignedICmp, m_c_ICmp(ref unsignedPred, m_Specific(a), m_Specific(b))) && unsignedPred.IsUnsigned)
			{
				// A >=/<= B || (A - B) != 0  <-->  true
				if (((unsignedPred == CmpPredicate.IUGE) || (unsignedPred == CmpPredicate.IULE)) && (eqPred == CmpPredicate.INE) && (!isAnd))
					return ConstantInt.True(unsignedICmp.mType);
				// A </> B && (A - B) == 0  <-->  false
				if (((unsignedPred == CmpPredicate.IULT) || (unsignedPred == CmpPredicate.IUGT)) && (eqPred == CmpPredicate.IEQ) && isAnd)
					return ConstantInt.False(unsignedICmp.mType);

				// A </> B && (A - B) != 0  <-->  A </> B
				// A </> B || (A - B) != 0  <-->  (A - B) != 0
				if ((eqPred == CmpPredicate.INE) && ((unsignedPred == CmpPredicate.IULT) || (unsignedPred == CmpPredicate.IUGT)))
					return isAnd ? unsignedICmp : zeroICmp;

				// A <=/>= B && (A - B) == 0  <-->  (A - B) == 0
				// A <=/>= B || (A - B) == 0  <-->  A <=/>= B
				if ((eqPred == CmpPredicate.IEQ) && ((unsignedPred == CmpPredicate.IULE) || (unsignedPred == CmpPredicate.IUGE)))
					return isAnd ? zeroICmp : unsignedICmp;
			}

			// Given  Y = (A - B)
			//   Y >= A && Y != 0  --> Y >= A  iff B != 0
			//   Y <  A || Y == 0  --> Y <  A  iff B != 0
			if (Match(unsignedICmp, m_c_ICmp(ref unsignedPred, m_Specific(y), m_Specific(a))))
			{
				if ((unsignedPred == CmpPredicate.IUGE) && isAnd && (eqPred == CmpPredicate.INE) && IsKnownNonZero(b, q))
					return unsignedICmp;
				if ((unsignedPred == CmpPredicate.IULT) && (!isAnd) && (eqPred == CmpPredicate.IEQ) && IsKnownNonZero(b, q))
					return unsignedICmp;
			}
		}

		if (Match(unsignedICmp, m_ICmp(ref unsignedPred, m_Value(ref x), m_Specific(y))) && unsignedPred.IsUnsigned)
		{
		}
		else if (Match(unsignedICmp, m_ICmp(ref unsignedPred, m_Specific(y), m_Value(ref x))) && unsignedPred.IsUnsigned)
			unsignedPred = SameSignPredicate(unsignedPred.Swapped);
		else
			return null;

		// X > Y && Y == 0  -->  Y == 0  iff X != 0
		// X > Y || Y == 0  -->  X > Y   iff X != 0
		if ((unsignedPred == CmpPredicate.IUGT) && (eqPred == CmpPredicate.IEQ) && IsKnownNonZero(x, q))
			return isAnd ? zeroICmp : unsignedICmp;

		// X <= Y && Y != 0  -->  X <= Y  iff X != 0
		// X <= Y || Y != 0  -->  Y != 0  iff X != 0
		if ((unsignedPred == CmpPredicate.IULE) && (eqPred == CmpPredicate.INE) && IsKnownNonZero(x, q))
			return isAnd ? unsignedICmp : zeroICmp;

		// The transforms below here are expected to be handled more generally with
		// simplifyAndOrOfICmpsWithLimitConst() or in InstCombine's
		// foldAndOrOfICmpsWithConstEq(). If we are looking to trim optimizer overlap,
		// these are candidates for removal.
		// X < Y && Y != 0  -->  X < Y
		// X < Y || Y != 0  -->  Y != 0
		if ((unsignedPred == CmpPredicate.IULT) && (eqPred == CmpPredicate.INE))
			return isAnd ? unsignedICmp : zeroICmp;

		// X >= Y && Y == 0  -->  Y == 0
		// X >= Y || Y == 0  -->  X >= Y
		if ((unsignedPred == CmpPredicate.IUGE) && (eqPred == CmpPredicate.IEQ))
			return isAnd ? zeroICmp : unsignedICmp;

		// X < Y && Y == 0  -->  false
		if ((unsignedPred == CmpPredicate.IULT) && (eqPred == CmpPredicate.IEQ) && isAnd)
			return GetFalse(unsignedICmp.mType);

		// X >= Y || Y != 0  -->  true
		if ((unsignedPred == CmpPredicate.IUGE) && (eqPred == CmpPredicate.INE) && (!isAnd))
			return GetTrue(unsignedICmp.mType);

		return null;
	}

	/// Test if a pair of compares with a shared operand and 2 constants has an
	/// empty set intersection, full set union, or if one compare is a superset of
	/// the other.
	static Value SimplifyAndOrOfICmpsWithConstants(CmpInst cmp0, CmpInst cmp1, bool isAnd)
	{
		// Look for this pattern: {and/or} (icmp X, C0), (icmp X, C1)).
		if (cmp0.GetOperand(0) != cmp1.GetOperand(0))
			return null;

		APInt c0 = default;
		APInt c1 = default;
		if ((!Match(cmp0.GetOperand(1), m_APInt(ref c0))) || (!Match(cmp1.GetOperand(1), m_APInt(ref c1))))
			return null;

		let range0 = ConstantRange.MakeExactICmpRegion(cmp0.mPredicate, c0);
		let range1 = ConstantRange.MakeExactICmpRegion(cmp1.mPredicate, c1);

		// For and-of-compares, check if the intersection is empty:
		// (icmp X, C0) && (icmp X, C1) --> empty set --> false
		if (isAnd && range0.IntersectWith(range1).IsEmptySet)
			return GetFalse(cmp0.mType);

		// For or-of-compares, check if the union is full:
		// (icmp X, C0) || (icmp X, C1) --> full set --> true
		if ((!isAnd) && range0.UnionWith(range1).IsFullSet)
			return GetTrue(cmp0.mType);

		// Is one range a superset of the other?
		// If this is and-of-compares, take the smaller set:
		// (icmp sgt X, 4) && (icmp sgt X, 42) --> icmp sgt X, 42
		// If this is or-of-compares, take the larger set:
		// (icmp sgt X, 4) || (icmp sgt X, 42) --> icmp sgt X, 4
		if (range0.Contains(range1))
			return isAnd ? cmp1 : cmp0;
		if (range1.Contains(range0))
			return isAnd ? cmp0 : cmp1;

		return null;
	}

	static Value SimplifyAndOfICmpsWithAdd(CmpInst op0, CmpInst op1, InstrInfoQuery iiq)
	{
		// (icmp (add V, C0), C1) & (icmp V, C0)
		SameSignPredicate pred0 = .();
		SameSignPredicate pred1 = .();
		APInt c0 = default;
		APInt c1 = default;
		Value v = null;
		if (!Match(op0, m_ICmp(ref pred0, m_Add(m_Value(ref v), m_APInt(ref c0)), m_APInt(ref c1))))
			return null;

		if (!Match(op1, m_ICmp(ref pred1, m_Specific(v), m_Value())))
			return null;

		let addInst = (User)op0.GetOperand(0);
		if (addInst.GetOperand(1) != op1.GetOperand(1))
			return null;

		let iTy = op0.mType;
		bool isNSW = iiq.HasNoSignedWrap(addInst);
		bool isNUW = iiq.HasNoUnsignedWrap(addInst);

		let delta = c1 - c0;
		if (c0.IsStrictlyPositive)
		{
			if (delta.IsValue(2))
			{
				if ((pred0 == CmpPredicate.IULT) && (pred1 == CmpPredicate.ISGT))
					return GetFalse(iTy);
				if ((pred0 == CmpPredicate.ISLT) && (pred1 == CmpPredicate.ISGT) && isNSW)
					return GetFalse(iTy);
			}
			if (delta.IsValue(1))
			{
				if ((pred0 == CmpPredicate.IULE) && (pred1 == CmpPredicate.ISGT))
					return GetFalse(iTy);
				if ((pred0 == CmpPredicate.ISLE) && (pred1 == CmpPredicate.ISGT) && isNSW)
					return GetFalse(iTy);
			}
		}
		if ((!c0.IsZero) && isNUW)
		{
			if (delta.IsValue(2))
			{
				if ((pred0 == CmpPredicate.IULT) && (pred1 == CmpPredicate.IUGT))
					return GetFalse(iTy);
			}
			if (delta.IsValue(1))
			{
				if ((pred0 == CmpPredicate.IULE) && (pred1 == CmpPredicate.IUGT))
					return GetFalse(iTy);
			}
		}

		return null;
	}

	/// Try to simplify and/or of icmp with ctpop intrinsic.
	static Value SimplifyAndOrOfICmpsWithCtpop(CmpInst cmp0, CmpInst cmp1, bool isAnd)
	{
		SameSignPredicate pred0 = .();
		SameSignPredicate pred1 = .();
		Value x = null;
		APInt c = default;
		if ((!Match(cmp0, m_ICmp(ref pred0, m_Intrinsic(.Ctpop, m_Value(ref x)), m_APInt(ref c)))) ||
			(!Match(cmp1, m_ICmp(ref pred1, m_Specific(x), m_ZeroInt()))) || c.IsZero)
			return null;

		// (ctpop(X) == C) || (X != 0) --> X != 0 where C > 0
		if ((!isAnd) && (pred0 == CmpPredicate.IEQ) && (pred1 == CmpPredicate.INE))
			return cmp1;
		// (ctpop(X) != C) && (X == 0) --> X == 0 where C > 0
		if (isAnd && (pred0 == CmpPredicate.INE) && (pred1 == CmpPredicate.IEQ))
			return cmp1;

		return null;
	}

	static Value SimplifyAndOfICmps(CmpInst op0, CmpInst op1, SimplifyQuery q)
	{
		if (let x = SimplifyUnsignedRangeCheck(op0, op1, true, q))
			return x;
		if (let x = SimplifyUnsignedRangeCheck(op1, op0, true, q))
			return x;

		if (let x = SimplifyAndOrOfICmpsWithConstants(op0, op1, true))
			return x;

		if (let x = SimplifyAndOrOfICmpsWithCtpop(op0, op1, true))
			return x;
		if (let x = SimplifyAndOrOfICmpsWithCtpop(op1, op0, true))
			return x;

		if (let x = SimplifyAndOfICmpsWithAdd(op0, op1, q.mFlagQuery))
			return x;
		if (let x = SimplifyAndOfICmpsWithAdd(op1, op0, q.mFlagQuery))
			return x;

		return null;
	}

	static Value SimplifyOrOfICmpsWithAdd(CmpInst op0, CmpInst op1, InstrInfoQuery iiq)
	{
		// (icmp (add V, C0), C1) | (icmp V, C0)
		SameSignPredicate pred0 = .();
		SameSignPredicate pred1 = .();
		APInt c0 = default;
		APInt c1 = default;
		Value v = null;
		if (!Match(op0, m_ICmp(ref pred0, m_Add(m_Value(ref v), m_APInt(ref c0)), m_APInt(ref c1))))
			return null;

		if (!Match(op1, m_ICmp(ref pred1, m_Specific(v), m_Value())))
			return null;

		let addInst = (Instruction)op0.GetOperand(0);
		if (addInst.GetOperand(1) != op1.GetOperand(1))
			return null;

		let iTy = op0.mType;
		bool isNSW = iiq.HasNoSignedWrap(addInst);
		bool isNUW = iiq.HasNoUnsignedWrap(addInst);

		let delta = c1 - c0;
		if (c0.IsStrictlyPositive)
		{
			if (delta.IsValue(2))
			{
				if ((pred0 == CmpPredicate.IUGE) && (pred1 == CmpPredicate.ISLE))
					return GetTrue(iTy);
				if ((pred0 == CmpPredicate.ISGE) && (pred1 == CmpPredicate.ISLE) && isNSW)
					return GetTrue(iTy);
			}
			if (delta.IsValue(1))
			{
				if ((pred0 == CmpPredicate.IUGT) && (pred1 == CmpPredicate.ISLE))
					return GetTrue(iTy);
				if ((pred0 == CmpPredicate.ISGT) && (pred1 == CmpPredicate.ISLE) && isNSW)
					return GetTrue(iTy);
			}
		}
		if ((!c0.IsZero) && isNUW)
		{
			if (delta.IsValue(2))
			{
				if ((pred0 == CmpPredicate.IUGE) && (pred1 == CmpPredicate.IULE))
					return GetTrue(iTy);
			}
			if (delta.IsValue(1))
			{
				if ((pred0 == CmpPredicate.IUGT) && (pred1 == CmpPredicate.IULE))
					return GetTrue(iTy);
			}
		}

		return null;
	}

	static Value SimplifyOrOfICmps(CmpInst op0, CmpInst op1, SimplifyQuery q)
	{
		if (let x = SimplifyUnsignedRangeCheck(op0, op1, false, q))
			return x;
		if (let x = SimplifyUnsignedRangeCheck(op1, op0, false, q))
			return x;

		if (let x = SimplifyAndOrOfICmpsWithConstants(op0, op1, false))
			return x;

		if (let x = SimplifyAndOrOfICmpsWithCtpop(op0, op1, false))
			return x;
		if (let x = SimplifyAndOrOfICmpsWithCtpop(op1, op0, false))
			return x;

		if (let x = SimplifyOrOfICmpsWithAdd(op0, op1, q.mFlagQuery))
			return x;
		if (let x = SimplifyOrOfICmpsWithAdd(op1, op0, q.mFlagQuery))
			return x;

		return null;
	}

	/// Test if a pair of compares with a shared operand and 2 constants has an
	/// empty set intersection, full set union, or if one compare is a superset of
	/// the other.
	static Value SimplifyAndOrOfFCmpsWithConstants(CmpInst cmp0, CmpInst cmp1, bool isAnd)
	{
		// Look for this pattern: {and/or} (fcmp X, C0), (fcmp X, C1)).
		if (cmp0.GetOperand(0) != cmp1.GetOperand(0))
			return null;

		APFloat c0 = default;
		APFloat c1 = default;
		if ((!Match(cmp0.GetOperand(1), m_APFloat(ref c0))) || (!Match(cmp1.GetOperand(1), m_APFloat(ref c1))))
			return null;

		ConstantFPRange? range0 = ConstantFPRange.MakeExactFCmpRegion(isAnd ? cmp0.mPredicate : cmp0.mPredicate.Inverse, c0);
		ConstantFPRange? range1 = ConstantFPRange.MakeExactFCmpRegion(isAnd ? cmp1.mPredicate : cmp1.mPredicate.Inverse, c1);

		if ((!range0.HasValue) || (!range1.HasValue))
			return null;

		// For and-of-compares, check if the intersection is empty:
		// (fcmp X, C0) && (fcmp X, C1) --> empty set --> false
		if (range0.Value.IntersectWith(range1.Value).IsEmptySet)
			return ConstantInt.Bool(cmp0.mType, !isAnd);

		// Is one range a superset of the other?
		// If this is and-of-compares, take the smaller set:
		// (fcmp ogt X, 4) && (fcmp ogt X, 42) --> fcmp ogt X, 42
		// If this is or-of-compares, take the larger set:
		// (fcmp ogt X, 4) || (fcmp ogt X, 42) --> fcmp ogt X, 4
		if (range0.Value.Contains(range1.Value))
			return cmp1;
		if (range1.Value.Contains(range0.Value))
			return cmp0;

		return null;
	}

	static Value SimplifyAndOrOfFCmps(SimplifyQuery q, CmpInst lhs, CmpInst rhs, bool isAnd)
	{
		var lhs0 = lhs.GetOperand(0);
		let lhs1 = lhs.GetOperand(1);
		var rhs0 = rhs.GetOperand(0);
		let rhs1 = rhs.GetOperand(1);
		if (lhs0.mType != rhs0.mType)
			return null;

		CmpPredicate predL = lhs.mPredicate;
		CmpPredicate predR = rhs.mPredicate;
		let absOrSelfLHS0 = m_CombineOr(m_Specific(lhs0), m_FAbs(m_Specific(lhs0)));
		if (((predL == .ORD) || (predL == .UNO)) && ((predR.IsOrdered && isAnd) || (predR.IsUnordered && (!isAnd))))
		{
			// (fcmp ord X, 0) & (fcmp o** X/abs(X), Y) --> fcmp o** X/abs(X), Y
			// (fcmp uno X, 0) & (fcmp o** X/abs(X), Y) --> false
			// (fcmp uno X, 0) | (fcmp u** X/abs(X), Y) --> fcmp u** X/abs(X), Y
			// (fcmp ord X, 0) | (fcmp u** X/abs(X), Y) --> true
			if ((Match(rhs0, absOrSelfLHS0) || Match(rhs1, absOrSelfLHS0)) && Match(lhs1, m_PosZeroFP()))
				return (predL.IsOrdered == predR.IsOrdered) ? (Value)rhs : ConstantInt.Bool(lhs.mType, !isAnd);
		}

		let absOrSelfRHS0 = m_CombineOr(m_Specific(rhs0), m_FAbs(m_Specific(rhs0)));
		if (((predR == .ORD) || (predR == .UNO)) && ((predL.IsOrdered && isAnd) || (predL.IsUnordered && (!isAnd))))
		{
			// (fcmp o** X/abs(X), Y) & (fcmp ord X, 0) --> fcmp o** X/abs(X), Y
			// (fcmp o** X/abs(X), Y) & (fcmp uno X, 0) --> false
			// (fcmp u** X/abs(X), Y) | (fcmp uno X, 0) --> fcmp u** X/abs(X), Y
			// (fcmp u** X/abs(X), Y) | (fcmp ord X, 0) --> true
			if ((Match(lhs0, absOrSelfRHS0) || Match(lhs1, absOrSelfRHS0)) && Match(rhs1, m_PosZeroFP()))
				return (predL.IsOrdered == predR.IsOrdered) ? (Value)lhs : ConstantInt.Bool(lhs.mType, !isAnd);
		}

		if (let v = SimplifyAndOrOfFCmpsWithConstants(lhs, rhs, isAnd))
			return v;

		return null;
	}

	static Value SimplifyAndOrOfCmps(SimplifyQuery q, Value op0, Value op1, bool isAnd)
	{
		var op0;
		var op1;
		// Look through casts of the 'and' operands to find compares.
		let cast0 = AsCastInst(op0);
		let cast1 = AsCastInst(op1);
		if ((cast0 != null) && (cast1 != null) && (cast0.mOpcode == cast1.mOpcode) && (cast0.GetOperand(0).mType == cast1.GetOperand(0).mType))
		{
			op0 = cast0.GetOperand(0);
			op1 = cast1.GetOperand(0);
		}

		Value v = null;
		let iCmp0 = AsICmpInst(op0);
		let iCmp1 = AsICmpInst(op1);
		if ((iCmp0 != null) && (iCmp1 != null))
			v = isAnd ? SimplifyAndOfICmps(iCmp0, iCmp1, q) : SimplifyOrOfICmps(iCmp0, iCmp1, q);

		let fCmp0 = AsFCmpInst(op0);
		let fCmp1 = AsFCmpInst(op1);
		if ((fCmp0 != null) && (fCmp1 != null))
			v = SimplifyAndOrOfFCmps(q, fCmp0, fCmp1, isAnd);

		if (v == null)
			return null;
		if (cast0 == null)
			return v;

		// If we looked through casts, we can only handle a constant simplification
		// because we are not allowed to create a cast instruction here.
		if (let c = v as Constant)
			return ConstantFolding.ConstantFoldCastOperand(cast0.mOpcode, c, cast0.mType, q.mLayout);

		return null;
	}

	static Value SimplifyAndOrWithICmpEq(Opcode opcode, Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		SameSignPredicate pred = .();
		Value a = null;
		Value b = null;
		if ((!Match(op0, m_ICmp(ref pred, m_Value(ref a), m_Value(ref b)))) || (!pred.IsEquality))
			return null;

		Value Simplify(Value res)
		{
			let absorber = ConstantExpr.BinOpAbsorber(opcode, res.mType);

			// and (icmp eq a, b), x implies (a==b) inside x.
			// or (icmp ne a, b), x implies (a==b) inside x.
			// If x simplifies to true/false, we can simplify the and/or.
			if (pred == ((opcode == .And) ? CmpPredicate.IEQ : CmpPredicate.INE))
			{
				if (res == absorber)
					return absorber;
				if (res == ConstantExpr.BinOpIdentity(opcode, res.mType))
					return op0;
				return null;
			}

			// If we have and (icmp ne a, b), x and for a==b we can simplify x to false,
			// then we can drop the icmp, as x will already be false in the case where
			// the icmp is false. Similar for or and true.
			if (res == absorber)
				return op1;
			return null;
		}

		// In the final case (Res == Absorber with inverted predicate), it is safe to
		// refine poison during simplification, but not undef. For simplicity always
		// disable undef-based folds here.
		if (let res = SimplifyWithOpReplaced(op1, a, b, q.WithoutUndef, true, null, maxRecurse))
			return Simplify(res);
		if (let res = SimplifyWithOpReplaced(op1, b, a, q.WithoutUndef, true, null, maxRecurse))
			return Simplify(res);

		return null;
	}

	/// Given a bitwise logic op, check if the operands are add/sub with a common
	/// source value and inverted constant (identity: C - X -> ~(X + ~C)).
	static Value SimplifyLogicOfAddSub(Value op0, Value op1, Opcode opcode)
	{
		Value x = null;
		Constant c1 = null;
		Constant c2 = null;
		if ((Match(op0, m_Add(m_Value(ref x), m_Constant(ref c1))) && Match(op1, m_Sub(m_Constant(ref c2), m_Specific(x)))) ||
			(Match(op1, m_Add(m_Value(ref x), m_Constant(ref c1))) && Match(op0, m_Sub(m_Constant(ref c2), m_Specific(x)))))
		{
			if (ConstantExpr.Not(c1) == c2)
			{
				// (X + C) & (~C - X) --> (X + C) & ~(X + C) --> 0
				// (X + C) | (~C - X) --> (X + C) | ~(X + C) --> -1
				// (X + C) ^ (~C - X) --> (X + C) ^ ~(X + C) --> -1
				let ty = op0.mType;
				return (opcode == .And) ? Constant.NullValue(ty) : Constant.AllOnesValue(ty);
			}
		}
		return null;
	}

	// Commutative patterns for and that will be tried with both operand orders.
	static Value SimplifyAndCommutative(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op1;
		// ~A & A =  0
		if (Match(op0, m_Not(m_Specific(op1))))
			return Constant.NullValue(op0.mType);

		// (A | ?) & A = A
		if (Match(op0, m_c_Or(m_Specific(op1), m_Value())))
			return op1;

		// (X | ~Y) & (X | Y) --> X
		Value x = null;
		Value y = null;
		if (Match(op0, m_c_Or(m_Value(ref x), m_Not(m_Value(ref y)))) && Match(op1, m_c_Or(m_Specific(x), m_Specific(y))))
			return x;

		// If we have a multiplication overflow check that is being 'and'ed with a
		// check that one of the multipliers is not zero, we can omit the 'and', and
		// only keep the overflow check.
		if (IsCheckForZeroAndMulWithOverflow(op0, op1, true))
			return op1;

		// -A & A = A if A is a power of two or zero.
		if (Match(op0, m_Neg(m_Specific(op1))) && IsKnownToBeAPowerOfTwo(op1, q.mLayout, true, q.mAssumptions, q.mContext, q.mTree))
			return op1;

		// This is a similar pattern used for checking if a value is a power-of-2:
		// (A - 1) & A --> 0 (if A is a power-of-2 or 0)
		if (Match(op0, m_Add(m_Specific(op1), m_AllOnes())) && IsKnownToBeAPowerOfTwo(op1, q.mLayout, true, q.mAssumptions, q.mContext, q.mTree))
			return Constant.NullValue(op1.mType);

		// (x << N) & ((x << M) - 1) --> 0, where x is known to be a power of 2 and
		// M <= N.
		APInt shift1 = default;
		APInt shift2 = default;
		if (Match(op0, m_Shl(m_Value(ref x), m_APInt(ref shift1))) && Match(op1, m_Add(m_Shl(m_Specific(x), m_APInt(ref shift2)), m_AllOnes())) &&
			IsKnownToBeAPowerOfTwo(x, q.mLayout, true, q.mAssumptions, q.mContext) && shift1.UGe(shift2))
			return Constant.NullValue(op0.mType);

		if (let v = SimplifyAndOrWithICmpEq(.And, op0, op1, q, maxRecurse))
			return v;

		return null;
	}

	/// Given operands for an And, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyAndInst(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.And, ref op0, ref op1, q))
			return c;

		// X & poison -> poison
		if (op1 is PoisonValue)
			return op1;

		// X & undef -> 0
		if (q.IsUndefValue(op1))
			return Constant.NullValue(op0.mType);

		// X & X = X
		if (op0 == op1)
			return op0;

		// X & 0 = 0
		if (Match(op1, m_Zero()))
			return Constant.NullValue(op0.mType);

		// X & -1 = X
		if (Match(op1, m_AllOnes()))
			return op0;

		if (let res = SimplifyAndCommutative(op0, op1, q, maxRecurse))
			return res;
		if (let res = SimplifyAndCommutative(op1, op0, q, maxRecurse))
			return res;

		if (let v = SimplifyLogicOfAddSub(op0, op1, .And))
			return v;

		// A mask that only clears known zeros of a shifted value is a no-op.
		APInt mask = default;
		APInt shAmt = default;
		Value x = null;
		Value y = null;
		if (Match(op1, m_APInt(ref mask)))
		{
			// If all bits in the inverted and shifted mask are clear:
			// and (shl X, ShAmt), Mask --> shl X, ShAmt
			if (Match(op0, m_Shl(m_Value(ref x), m_APInt(ref shAmt))) && (~mask).LShr(shAmt).IsZero)
				return op0;

			// If all bits in the inverted and shifted mask are clear:
			// and (lshr X, ShAmt), Mask --> lshr X, ShAmt
			if (Match(op0, m_LShr(m_Value(ref x), m_APInt(ref shAmt))) && (~mask).Shl(shAmt).IsZero)
				return op0;
		}

		// and 2^x-1, 2^C --> 0 where x <= C.
		APInt powerC = default;
		Value shift = null;
		if (Match(op1, m_Power2(ref powerC)) && Match(op0, m_Add(m_Value(ref shift), m_AllOnes())) &&
			IsKnownToBeAPowerOfTwo(shift, q.mLayout, false, q.mAssumptions, q.mContext, q.mTree))
		{
			let known = ComputeKnownBits(shift, q);
			// Use getActiveBits() to make use of the additional power of two knowledge
			if (powerC.ActiveBits >= known.MaxValue.ActiveBits)
				return Constant.NullValue(op1.mType);
		}

		if (let v = SimplifyAndOrOfCmps(q, op0, op1, true))
			return v;

		// Try some generic simplifications for associative operations.
		if (let v = SimplifyAssociativeBinOp(.And, op0, op1, q, maxRecurse))
			return v;

		// And distributes over Or.  Try some generic simplifications based on this.
		if (let v = ExpandCommutativeBinOp(.And, op0, op1, .Or, q, maxRecurse))
			return v;

		// And distributes over Xor.  Try some generic simplifications based on this.
		if (let v = ExpandCommutativeBinOp(.And, op0, op1, .Xor, q, maxRecurse))
			return v;

		if (IsSelectInst(op0) || IsSelectInst(op1))
		{
			if (op0.mType.IsIntOrIntVectorOf(1))
			{
				// A & (A && B) -> A && B
				if (Match(op1, m_Select(m_Specific(op0), m_Value(), m_Zero())))
					return op1;
				else if (Match(op0, m_Select(m_Specific(op1), m_Value(), m_Zero())))
					return op0;
			}
			// If the operation is with the result of a select instruction, check
			// whether operating on either branch of the select always yields the same
			// value.
			if (let v = ThreadBinOpOverSelect(.And, op0, op1, q, maxRecurse))
				return v;
		}

		// If the operation is with the result of a phi instruction, check whether
		// operating on all incoming values of the phi always yields the same value.
		if ((op0 is PHINode) || (op1 is PHINode))
		{
			if (let v = ThreadBinOpOverPHI(.And, op0, op1, q, maxRecurse))
				return v;
		}

		// Assuming the effective width of Y is not larger than A, i.e. all bits
		// from X and Y are disjoint in (X << A) | Y,
		// if the mask of this AND op covers all bits of X or Y, while it covers
		// no bits from the other, we can bypass this AND op. E.g.,
		// ((X << A) | Y) & Mask -> Y,
		//     if Mask = ((1 << effective_width_of(Y)) - 1)
		// ((X << A) | Y) & Mask -> X << A,
		//     if Mask = ((1 << effective_width_of(X)) - 1) << A
		// SimplifyDemandedBits in InstCombine can optimize the general case.
		// This pattern aims to help other passes for a common case.
		Value xShifted = null;
		if (q.mFlagQuery.mUseInstrInfo && Match(op1, m_APInt(ref mask)) &&
			Match(op0, m_c_Or(m_CombineAnd(m_NUWShl(m_Value(ref x), m_APInt(ref shAmt)), m_Value(ref xShifted)), m_Value(ref y))))
		{
			int width = op0.mType.ScalarSizeInBits;
			int shftCnt = (int)shAmt.LimitedValue((uint64)width);
			let yKnown = ComputeKnownBits(y, q);
			int effWidthY = yKnown.CountMaxActiveBits;
			if (effWidthY <= shftCnt)
			{
				let xKnown = ComputeKnownBits(x, q);
				int effWidthX = xKnown.CountMaxActiveBits;
				let effBitsY = APInt.LowBitsSet(width, effWidthY);
				let effBitsX = APInt.LowBitsSet(width, effWidthX).Shl(shftCnt);
				// If the mask is extracting all bits from X or Y as is, we can skip
				// this AND op.
				if (effBitsY.IsSubsetOf(mask) && (!effBitsX.Intersects(mask)))
					return y;
				if (effBitsX.IsSubsetOf(mask) && (!effBitsY.Intersects(mask)))
					return xShifted;
			}
		}

		// ((X | Y) ^ X ) & ((X | Y) ^ Y) --> 0
		// ((X | Y) ^ Y ) & ((X | Y) ^ X) --> 0
		Instruction or = null;
		if (Match(op0, m_c_Xor(m_Value(ref x), m_CombineAnd(m_BinOp(ref or), m_c_Or(m_Deferred(ref x), m_Value(ref y))))) &&
			Match(op1, m_c_Xor(m_Specific(or), m_Specific(y))))
			return Constant.NullValue(op0.mType);

		APInt c1 = default;
		Value a = null;
		// (A ^ C) & (A ^ ~C) -> 0
		if (Match(op0, m_Xor(m_Value(ref a), m_APInt(ref c1))) && Match(op1, m_Xor(m_Specific(a), m_SpecificInt(~c1))))
			return Constant.NullValue(op0.mType);

		if (op0.mType.IsIntOrIntVectorOf(1))
		{
			if (let implied = IsImpliedCondition(op0, op1, q.mLayout))
			{
				// If Op0 is true implies Op1 is true, then Op0 is a subset of Op1.
				if (implied == true)
					return op0;
				// If Op0 is true implies Op1 is false, then they are not true together.
				if (implied == false)
					return ConstantInt.False(op0.mType);
			}
			if (let implied = IsImpliedCondition(op1, op0, q.mLayout))
			{
				// If Op1 is true implies Op0 is true, then Op1 is a subset of Op0.
				if (implied)
					return op1;
				// If Op1 is true implies Op0 is false, then they are not true together.
				if (!implied)
					return ConstantInt.False(op1.mType);
			}
		}

		if (let v = SimplifyByDomEq(.And, op0, op1, q, maxRecurse))
			return v;

		return null;
	}

	/// Given operands for an And, fold the result or return null.
	public static Value SimplifyAndInst(Value op0, Value op1, SimplifyQuery q)
	{
		return SimplifyAndInst(op0, op1, q, cRecursionLimit);
	}

	// TODO: Many of these folds could use LogicalAnd/LogicalOr.
	static Value SimplifyOrLogic(Value x, Value y)
	{
		var x;
		let ty = x.mType;

		// X | ~X --> -1
		if (Match(y, m_Not(m_Specific(x))))
			return Constant.AllOnesValue(ty);

		// X | ~(X & ?) = -1
		if (Match(y, m_Not(m_c_And(m_Specific(x), m_Value()))))
			return Constant.AllOnesValue(ty);

		// X | (X & ?) --> X
		if (Match(y, m_c_And(m_Specific(x), m_Value())))
			return x;

		Value a = null;
		Value b = null;

		// (A ^ B) | (A | B) --> A | B
		// (A ^ B) | (B | A) --> B | A
		if (Match(x, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(y, m_c_Or(m_Specific(a), m_Specific(b))))
			return y;

		// ~(A ^ B) | (A | B) --> -1
		// ~(A ^ B) | (B | A) --> -1
		if (Match(x, m_Not(m_Xor(m_Value(ref a), m_Value(ref b)))) && Match(y, m_c_Or(m_Specific(a), m_Specific(b))))
			return Constant.AllOnesValue(ty);

		// (A & ~B) | (A ^ B) --> A ^ B
		// (~B & A) | (A ^ B) --> A ^ B
		// (A & ~B) | (B ^ A) --> B ^ A
		// (~B & A) | (B ^ A) --> B ^ A
		if (Match(x, m_c_And(m_Value(ref a), m_Not(m_Value(ref b)))) && Match(y, m_c_Xor(m_Specific(a), m_Specific(b))))
			return y;

		// (~A ^ B) | (A & B) --> ~A ^ B
		// (B ^ ~A) | (A & B) --> B ^ ~A
		// (~A ^ B) | (B & A) --> ~A ^ B
		// (B ^ ~A) | (B & A) --> B ^ ~A
		if (Match(x, m_c_Xor(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(y, m_c_And(m_Specific(a), m_Specific(b))))
			return x;

		// (~A | B) | (A ^ B) --> -1
		// (~A | B) | (B ^ A) --> -1
		// (B | ~A) | (A ^ B) --> -1
		// (B | ~A) | (B ^ A) --> -1
		if (Match(x, m_c_Or(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(y, m_c_Xor(m_Specific(a), m_Specific(b))))
			return Constant.AllOnesValue(ty);

		// (~A & B) | ~(A | B) --> ~A
		// (~A & B) | ~(B | A) --> ~A
		// (B & ~A) | ~(A | B) --> ~A
		// (B & ~A) | ~(B | A) --> ~A
		Value notA = null;
		if (Match(x, m_c_And(m_CombineAnd(m_Value(ref notA), m_Not(m_Value(ref a))), m_Value(ref b))) &&
			Match(y, m_Not(m_c_Or(m_Specific(a), m_Specific(b)))))
			return notA;
		// The same is true of Logical And
		// TODO: This could share the logic of the version above if there was a
		// version of LogicalAnd that allowed more than just i1 types.
		if (Match(x, m_c_LogicalAnd(m_CombineAnd(m_Value(ref notA), m_Not(m_Value(ref a))), m_Value(ref b))) &&
			Match(y, m_Not(m_c_LogicalOr(m_Specific(a), m_Specific(b)))))
			return notA;

		// ~(A ^ B) | (A & B) --> ~(A ^ B)
		// ~(A ^ B) | (B & A) --> ~(A ^ B)
		Value notAB = null;
		if (Match(x, m_CombineAnd(m_Not(m_Xor(m_Value(ref a), m_Value(ref b))), m_Value(ref notAB))) &&
			Match(y, m_c_And(m_Specific(a), m_Specific(b))))
			return notAB;

		// ~(A & B) | (A ^ B) --> ~(A & B)
		// ~(A & B) | (B ^ A) --> ~(A & B)
		if (Match(x, m_CombineAnd(m_Not(m_And(m_Value(ref a), m_Value(ref b))), m_Value(ref notAB))) &&
			Match(y, m_c_Xor(m_Specific(a), m_Specific(b))))
			return notAB;

		return null;
	}

	/// Given operands for an Or, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyOrInst(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.Or, ref op0, ref op1, q))
			return c;

		// X | poison -> poison
		if (op1 is PoisonValue)
			return op1;

		// X | undef -> -1
		// X | -1 = -1
		// Do not return Op1 because it may contain undef elements if it's a vector.
		if (q.IsUndefValue(op1) || Match(op1, m_AllOnes()))
			return Constant.AllOnesValue(op0.mType);

		// X | X = X
		// X | 0 = X
		if ((op0 == op1) || Match(op1, m_Zero()))
			return op0;

		if (let r = SimplifyOrLogic(op0, op1))
			return r;
		if (let r = SimplifyOrLogic(op1, op0))
			return r;

		if (let v = SimplifyLogicOfAddSub(op0, op1, .Or))
			return v;

		// Rotated -1 is still -1:
		// (-1 << X) | (-1 >> (C - X)) --> -1
		// (-1 >> X) | (-1 << (C - X)) --> -1
		// ...with C <= bitwidth (and commuted variants).
		Value x = null;
		Value y = null;
		if ((Match(op0, m_Shl(m_AllOnes(), m_Value(ref x))) && Match(op1, m_LShr(m_AllOnes(), m_Value(ref y)))) ||
			(Match(op1, m_Shl(m_AllOnes(), m_Value(ref x))) && Match(op0, m_LShr(m_AllOnes(), m_Value(ref y)))))
		{
			APInt c = default;
			if ((Match(x, m_Sub(m_APInt(ref c), m_Specific(y))) || Match(y, m_Sub(m_APInt(ref c), m_Specific(x)))) &&
				c.ULe((uint64)x.mType.ScalarSizeInBits))
				return Constant.AllOnesValue(x.mType);
		}

		// A funnel shift (rotate) can be decomposed into simpler shifts. See if we
		// are mixing in another shift that is redundant with the funnel shift.
		// (fshl X, ?, Y) | (shl X, Y) --> fshl X, ?, Y
		// (shl X, Y) | (fshl X, ?, Y) --> fshl X, ?, Y
		if (Match(op0, m_Intrinsic(.Fshl, m_Value(ref x), m_Value(), m_Value(ref y))) && Match(op1, m_Shl(m_Specific(x), m_Specific(y))))
			return op0;
		if (Match(op1, m_Intrinsic(.Fshl, m_Value(ref x), m_Value(), m_Value(ref y))) && Match(op0, m_Shl(m_Specific(x), m_Specific(y))))
			return op1;

		// (fshr ?, X, Y) | (lshr X, Y) --> fshr ?, X, Y
		// (lshr X, Y) | (fshr ?, X, Y) --> fshr ?, X, Y
		if (Match(op0, m_Intrinsic(.Fshr, m_Value(), m_Value(ref x), m_Value(ref y))) && Match(op1, m_LShr(m_Specific(x), m_Specific(y))))
			return op0;
		if (Match(op1, m_Intrinsic(.Fshr, m_Value(), m_Value(ref x), m_Value(ref y))) && Match(op0, m_LShr(m_Specific(x), m_Specific(y))))
			return op1;

		if (let v = SimplifyAndOrWithICmpEq(.Or, op0, op1, q, maxRecurse))
			return v;
		if (let v = SimplifyAndOrWithICmpEq(.Or, op1, op0, q, maxRecurse))
			return v;

		if (let v = SimplifyAndOrOfCmps(q, op0, op1, false))
			return v;

		// If we have a multiplication overflow check that is being 'and'ed with a
		// check that one of the multipliers is not zero, we can omit the 'and', and
		// only keep the overflow check.
		if (IsCheckForZeroAndMulWithOverflow(op0, op1, false))
			return op1;
		if (IsCheckForZeroAndMulWithOverflow(op1, op0, false))
			return op0;

		// Try some generic simplifications for associative operations.
		if (let v = SimplifyAssociativeBinOp(.Or, op0, op1, q, maxRecurse))
			return v;

		// Or distributes over And.  Try some generic simplifications based on this.
		if (let v = ExpandCommutativeBinOp(.Or, op0, op1, .And, q, maxRecurse))
			return v;

		if (IsSelectInst(op0) || IsSelectInst(op1))
		{
			if (op0.mType.IsIntOrIntVectorOf(1))
			{
				// A | (A || B) -> A || B
				if (Match(op1, m_Select(m_Specific(op0), m_One(), m_Value())))
					return op1;
				else if (Match(op0, m_Select(m_Specific(op1), m_One(), m_Value())))
					return op0;
			}
			// If the operation is with the result of a select instruction, check
			// whether operating on either branch of the select always yields the same
			// value.
			if (let v = ThreadBinOpOverSelect(.Or, op0, op1, q, maxRecurse))
				return v;
		}

		// (A & C1)|(B & C2)
		Value a = null;
		Value b = null;
		APInt c1 = default;
		APInt c2 = default;
		if (Match(op0, m_And(m_Value(ref a), m_APInt(ref c1))) && Match(op1, m_And(m_Value(ref b), m_APInt(ref c2))))
		{
			if (c1 == (~c2))
			{
				// (A & C1)|(B & C2)
				// If we have: ((V + N) & C1) | (V & C2)
				// .. and C2 = ~C1 and C2 is 0+1+ and (N & C2) == 0
				// replace with V+N.
				Value n = null;
				if (c2.IsMask && Match(a, m_c_Add(m_Specific(b), m_Value(ref n))))
				{
					// C2 == 0+1+
					// Add commutes, try both ways.
					if (MaskedValueIsZero(n, c2, q))
						return a;
				}
				// Or commutes, try both ways.
				if (c1.IsMask && Match(b, m_c_Add(m_Specific(a), m_Value(ref n))))
				{
					// Add commutes, try both ways.
					if (MaskedValueIsZero(n, c1, q))
						return b;
				}
			}
		}

		// If the operation is with the result of a phi instruction, check whether
		// operating on all incoming values of the phi always yields the same value.
		if ((op0 is PHINode) || (op1 is PHINode))
		{
			if (let v = ThreadBinOpOverPHI(.Or, op0, op1, q, maxRecurse))
				return v;
		}

		// (A ^ C) | (A ^ ~C) -> -1, i.e. all bits set to one.
		if (Match(op0, m_Xor(m_Value(ref a), m_APInt(ref c1))) && Match(op1, m_Xor(m_Specific(a), m_SpecificInt(~c1))))
			return Constant.AllOnesValue(op0.mType);

		if (op0.mType.IsIntOrIntVectorOf(1))
		{
			if (let implied = IsImpliedCondition(op0, op1, q.mLayout, false))
			{
				// If Op0 is false implies Op1 is false, then Op1 is a subset of Op0.
				if (implied == false)
					return op0;
				// If Op0 is false implies Op1 is true, then at least one is always true.
				if (implied == true)
					return ConstantInt.True(op0.mType);
			}
			if (let implied = IsImpliedCondition(op1, op0, q.mLayout, false))
			{
				// If Op1 is false implies Op0 is false, then Op0 is a subset of Op1.
				if (implied == false)
					return op1;
				// If Op1 is false implies Op0 is true, then at least one is always true.
				if (implied == true)
					return ConstantInt.True(op1.mType);
			}
		}

		if (let v = SimplifyByDomEq(.Or, op0, op1, q, maxRecurse))
			return v;

		return null;
	}

	/// Given operands for an Or, fold the result or return null.
	public static Value SimplifyOrInst(Value op0, Value op1, SimplifyQuery q)
	{
		return SimplifyOrInst(op0, op1, q, cRecursionLimit);
	}

	/// Given operands for a Xor, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyXorInst(Value op0, Value op1, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		if (let c = FoldOrCommuteConstant(.Xor, ref op0, ref op1, q))
			return c;

		// X ^ poison -> poison
		if (op1 is PoisonValue)
			return op1;

		// A ^ undef -> undef
		if (q.IsUndefValue(op1))
			return op1;

		// A ^ 0 = A
		if (Match(op1, m_Zero()))
			return op0;

		// A ^ A = 0
		if (op0 == op1)
			return Constant.NullValue(op0.mType);

		// A ^ ~A  =  ~A ^ A  =  -1
		if (Match(op0, m_Not(m_Specific(op1))) || Match(op1, m_Not(m_Specific(op0))))
			return Constant.AllOnesValue(op0.mType);

		Value FoldAndOrNot(Value x, Value y)
		{
			Value a = null;
			Value b = null;
			// (~A & B) ^ (A | B) --> A -- There are 8 commuted variants.
			if (Match(x, m_c_And(m_Not(m_Value(ref a)), m_Value(ref b))) && Match(y, m_c_Or(m_Specific(a), m_Specific(b))))
				return a;

			// (~A | B) ^ (A & B) --> ~A -- There are 8 commuted variants.
			// The 'not' op must contain a complete -1 operand (no undef elements for
			// vector) for the transform to be safe.
			Value notA = null;
			if (Match(x, m_c_Or(m_CombineAnd(m_Not(m_Value(ref a)), m_Value(ref notA)), m_Value(ref b))) &&
				Match(y, m_c_And(m_Specific(a), m_Specific(b))))
				return notA;

			return null;
		}
		if (let r = FoldAndOrNot(op0, op1))
			return r;
		if (let r = FoldAndOrNot(op1, op0))
			return r;

		if (let v = SimplifyLogicOfAddSub(op0, op1, .Xor))
			return v;

		// Try some generic simplifications for associative operations.
		if (let v = SimplifyAssociativeBinOp(.Xor, op0, op1, q, maxRecurse))
			return v;

		// Threading Xor over selects and phi nodes is pointless, so don't bother.
		// Threading over the select in "A ^ select(cond, B, C)" means evaluating
		// "A^B" and "A^C" and seeing if they are equal; but they are equal if and
		// only if B and C are equal.  If B and C are equal then (since we assume
		// that operands have already been simplified) "select(cond, B, C)" should
		// have been simplified to the common value of B and C already.  Analysing
		// "A^B" and "A^C" thus gains nothing, but costs compile time.  Similarly
		// for threading over phi nodes.
		if (let v = SimplifyByDomEq(.Xor, op0, op1, q, maxRecurse))
			return v;

		{
			// (xor (sub nuw C_Mask, X), C_Mask) -> X
			Value x = null;
			if (Match(op0, m_NUWSub(m_Specific(op1), m_Value(ref x))) && Match(op1, m_LowBitMask()))
				return x;
		}

		return null;
	}

	/// Given operands for an Xor, fold the result or return null.
	public static Value SimplifyXorInst(Value op0, Value op1, SimplifyQuery q)
	{
		return SimplifyXorInst(op0, op1, q, cRecursionLimit);
	}

	static IRType GetCompareTy(Value op)
	{
		return CmpInst.ResultType(op.mType);
	}

	/// Rummage around inside V looking for something equivalent to the comparison
	/// "LHS Pred RHS". Return such a value if found, otherwise return null.
	/// Helper function for analyzing max/min idioms.
	static Value ExtractEquivalentCondition(Value v, SameSignPredicate pred, Value lhs, Value rhs)
	{
		var si = AsSelectInst(v);
		if (si == null)
			return null;
		let cmp = si.GetOperand(0) as CmpInst;
		if (cmp == null)
			return null;
		let cmpLHS = cmp.GetOperand(0);
		let cmpRHS = cmp.GetOperand(1);
		if ((pred == cmp.mPredicate) && (lhs == cmpLHS) && (rhs == cmpRHS))
			return cmp;
		if ((pred == cmp.mPredicate.Swapped) && (lhs == cmpRHS) && (rhs == cmpLHS))
			return cmp;
		return null;
	}

	/// Return true if the underlying object (storage) must be disjoint from
	/// storage returned by any noalias return call.
	static bool IsAllocDisjoint(Value v)
	{
		// For allocas, we consider only static ones (dynamic
		// allocas might be transformed into calls to malloc not simultaneously
		// live with the compared-to allocation). For globals, we exclude symbols
		// that might be resolve lazily to symbols in another dynamically-loaded
		// library (and, thus, could be malloc'ed by the implementation).
		if (let ai = v as AllocaInst)
			return ai.IsStatic;
		if (let gv = v as GlobalValue)
			return (gv.mLinkage.IsLocal || gv.HasHiddenVisibility || gv.HasProtectedVisibility || (gv.mUnnamedAddr == .Global)) &&
				(!(gv.mThreadLocal != .None));
		if (let a = v as Argument)
			return a.HasByValAttr;
		return false;
	}

	/// Return true if V1 and V2 are each the base of some distict storage region
	/// [V, object_size(V)] which do not overlap.  Note that zero sized regions
	/// *are* possible, and that zero sized regions do not overlap with any other.
	static bool HaveNonOverlappingStorage(Value v1, Value v2)
	{
		// Global variables always exist, so they always exist during the lifetime
		// of each other and all allocas.  Global variables themselves usually have
		// non-overlapping storage, but since their addresses are constants, the
		// case involving two globals does not reach here and is instead handled in
		// constant folding.
		//
		// Two different allocas usually have different addresses...
		//
		// However, if there's an @llvm.stackrestore dynamically in between two
		// allocas, they may have the same address. It's tempting to reduce the
		// scope of the problem by only looking at *static* allocas here. That would
		// cover the majority of allocas while significantly reducing the likelihood
		// of having an @llvm.stackrestore pop up in the middle. However, it's not
		// actually impossible for an @llvm.stackrestore to pop up in the middle of
		// an entry block. Also, if we have a block that's not attached to a
		// function, we can't tell if it's "static" under the current definition.
		// Theoretically, this problem could be fixed by creating a new kind of
		// instruction kind specifically for static allocas. Such a new instruction
		// could be required to be at the top of the entry block, thus preventing it
		// from being subject to a @llvm.stackrestore. Instcombine could even
		// convert regular allocas into these special allocas. It'd be nifty.
		// However, until then, this problem remains open.
		//
		// So, we'll assume that two non-empty allocas have different addresses
		// for now.
		bool IsByValArg(Value v)
		{
			let a = v as Argument;
			return (a != null) && a.HasByValAttr;
		}

		// Byval args are backed by store which does not overlap with each other,
		// allocas, or globals.
		if (IsByValArg(v1))
			return (v2 is AllocaInst) || (v2 is GlobalVariable) || IsByValArg(v2);
		if (IsByValArg(v2))
			return (v1 is AllocaInst) || (v1 is GlobalVariable) || IsByValArg(v1);

		return (v1 is AllocaInst) && ((v2 is AllocaInst) || (v2 is GlobalVariable));
	}

	/// Ignores comparisons with a pointer loaded from a global variable: as long as the pointer does not escape, its value cannot be
	/// guessed and stored there.
	class CustomCaptureTracker : CaptureTracker
	{
		public bool mCaptured;

		public override void TooManyUses() { mCaptured = true; }
		public override Action Captured(Use* use, UseCaptureInfo info)
		{
			if (let compare = use.mUser as CmpInst)
			{
				let load = AsLoadInst(compare.GetOperand(1 - use.OperandIndex));
				if ((load != null) && (load.Pointer is GlobalVariable))
					return .Continue;
			}
			mCaptured = true;
			return .Stop;
		}
	}

	// A significant optimization not implemented here is assuming that alloca
	// addresses are not equal to incoming argument values. They don't *alias*,
	// as we say, but that doesn't mean they aren't equal, so we take a
	// conservative approach.
	//
	// This is inspired in part by C++11 5.10p1:
	//   "Two pointers of the same type compare equal if and only if they are both
	//    null, both point to the same function, or both represent the same
	//    address."
	//
	// This is pretty permissive.
	//
	// It's also partly due to C11 6.5.9p6:
	//   "Two pointers compare equal if and only if both are null pointers, both are
	//    pointers to the same object (including a pointer to an object and a
	//    subobject at its beginning) or function, both are pointers to one past the
	//    last element of the same array object, or one is a pointer to one past the
	//    end of one array object and the other is a pointer to the start of a
	//    different array object that happens to immediately follow the first array
	//    object in the address space.)
	//
	// C11's version is more restrictive, however there's no reason why an argument
	// couldn't be a one-past-the-end value for a stack object in the caller and be
	// equal to the beginning of a stack object in the callee.
	//
	// If the C and C++ standards are ever made sufficiently restrictive in this
	// area, it may be possible to update LLVM's semantics accordingly and reinstate
	// this optimization.
	static Constant ComputePointerICmp(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q)
	{
		var pred;
		var lhs;
		var rhs;
		let dl = q.mLayout;
		let tli = q.mLibrary;

		// We fold equality and unsigned predicates on pointer comparisons, but forbid
		// signed predicates since a GEP with inbounds could cross the sign boundary.
		if (pred.IsSigned)
			return null;

		// We have to switch to a signed predicate to handle negative indices from
		// the base pointer.
		pred = SameSignPredicate(pred.Signed);

		// Strip off any constant offsets so that we can reason about them.
		// It's tempting to use getUnderlyingObject or even just stripInBoundsOffsets
		// here and compare base addresses like AliasAnalysis does, however there are
		// numerous hazards. AliasAnalysis and its utilities rely on special rules
		// governing loads and stores which don't apply to icmps. Also, AliasAnalysis
		// doesn't need to guarantee pointer inequality when it says NoAlias.
		// Even if an non-inbounds GEP occurs along the path we can still optimize
		// equality comparisons concerning the result.
		bool allowNonInbounds = pred.IsEquality;
		int indexSize = dl.IndexBits(lhs.mType.AddressSpace);
		var lhsOffset = APInt(indexSize, 0);
		var rhsOffset = APInt(indexSize, 0);
		lhs = lhs.StripAndAccumulateConstantOffsets(dl, ref lhsOffset, allowNonInbounds);
		rhs = rhs.StripAndAccumulateConstantOffsets(dl, ref rhsOffset, allowNonInbounds);

		// If LHS and RHS are related via constant offsets to the same base
		// value, we can replace it with an icmp which just compares the offsets.
		if (lhs == rhs)
			return ConstantInt.Get(GetCompareTy(lhs), CmpInst.Compare(lhsOffset, rhsOffset, pred) ? 1 : 0);

		// Various optimizations for (in)equality comparisons.
		if (pred.IsEquality)
		{
			// Different non-empty allocations that exist at the same time have
			// different addresses (if the program can tell). If the offsets are
			// within the bounds of their allocations (and not one-past-the-end!
			// so we can't use inbounds!), and their allocations aren't the same,
			// the pointers are not equal.
			if (HaveNonOverlappingStorage(lhs, rhs))
			{
				uint64 lhsSize = 0;
				uint64 rhsSize = 0;
				let f = (lhs as Instruction)?.Func ?? (lhs as Argument)?.mFunc;
				let nullIsUnknown = (f != null) ? IRFunction.IsNullPointerDefined(f) : true;
				if (MemoryBuiltins.GetObjectSize(lhs, dl, tli, nullIsUnknown, false, out lhsSize, true) && (lhsSize != 0) && MemoryBuiltins.GetObjectSize(rhs, dl, tli, nullIsUnknown, false, out rhsSize, true) &&
					(rhsSize != 0))
				{
					let dist = lhsOffset - rhsOffset;
					if ((!dist.IsNegative) ? dist.ULt(lhsSize) : (-dist).ULt(rhsSize))
						return ConstantInt.Get(GetCompareTy(lhs), (!pred.IsTrueWhenEqual) ? 1 : 0);
				}
			}

			// If one side of the equality comparison must come from a noalias call
			// (meaning a system memory allocation function), and the other side must
			// come from a pointer that cannot overlap with dynamically-allocated
			// memory within the lifetime of the current function (allocas, byval
			// arguments, globals), then determine the comparison result here.
			let lhsuObjs = scope List<Value>();
			let rhsuObjs = scope List<Value>();
			GetUnderlyingObjects(lhs, lhsuObjs);
			GetUnderlyingObjects(rhs, rhsuObjs);

			// Is one set of underlying objects all noalias calls, and the other all things which must be disjoint from
			// noalias calls? We assume that indexing from such disjoint storage into the heap is undefined, and thus offsets
			// can be safely ignored.
			bool AreDisjoint(List<Value> calls, List<Value> others) => AllOf(calls, scope (object) => AAResults.IsNoAliasCall(object)) &&
				AllOf(others, scope (object) => IsAllocDisjoint(object));
			if (AreDisjoint(lhsuObjs, rhsuObjs) || AreDisjoint(rhsuObjs, lhsuObjs))
				return ConstantInt.Get(GetCompareTy(lhs), (!pred.IsTrueWhenEqual) ? 1 : 0);

			// Fold comparisons for non-escaping pointer even if the allocation call
			// cannot be elided. We cannot fold malloc comparison to null. Also, the
			// dynamic allocation call could be either of the operands.  Note that
			// the other operand can not be based on the alloc - if it were, then
			// the cmp itself would be a capture.
			Value mi = null;
			if (MemoryBuiltins.IsAllocLike(lhs, tli) && IsKnownNonZero(rhs, q))
				mi = lhs;
			else if (MemoryBuiltins.IsAllocLike(rhs, tli) && IsKnownNonZero(lhs, q))
				mi = rhs;
			if (mi != null)
			{
				// FIXME: This is incorrect, see PR54002. While we can assume that the
				// allocation is at an address that makes the comparison false, this
				// requires that *all* comparisons to that address be false, which
				// InstSimplify cannot guarantee.
				let tracker = scope CustomCaptureTracker();
				CaptureTracking.Track(mi, tracker);
				if (!tracker.mCaptured)
					return ConstantInt.Get(GetCompareTy(lhs), pred.IsFalseWhenEqual ? 1 : 0);
			}
		}

		// Otherwise, fail.
		return null;
	}

	/// Fold an icmp when its operands have i1 scalar type.
	static Value SimplifyICmpOfBools(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q)
	{
		let iTy = GetCompareTy(lhs);
		// The return type.
		let opTy = lhs.mType;
		// The operand type.
		if (!opTy.IsIntOrIntVectorOf(1))
			return null;

		// A boolean compared to true/false can be reduced in 14 out of the 20
		// (10 predicates * 2 constants) possible combinations. The other
		// 6 cases require a 'not' of the LHS.
		Value ExtractNotLHS(Value v)
		{
			Value x = null;
			if (Match(v, m_Not(m_Value(ref x))))
				return x;
			return null;
		}

		if (Match(rhs, m_Zero()))
		{
			switch (pred.mPredicate)
			{
			case .INE, .IUGT, .ISLT:
				// X !=  0 -> X
				// X >u  0 -> X
				// X <s  0 -> X
				return lhs;
			case .IEQ, .IULE, .ISGE:
				// not(X) ==  0 -> X != 0 -> X
				// not(X) <=u 0 -> X >u 0 -> X
				// not(X) >=s 0 -> X <s 0 -> X
				if (let x = ExtractNotLHS(lhs))
					return x;
			case .IULT, .ISGT:
				// X <u  0 -> false
				// X >s  0 -> false
				return GetFalse(iTy);
			case .IUGE, .ISLE:
				// X >=u 0 -> true
				// X <=s 0 -> true
				return GetTrue(iTy);
			default:
				break;
			}
		}
		else if (Match(rhs, m_One()))
		{
			switch (pred.mPredicate)
			{
			case .IEQ, .IUGE, .ISLE:
				// X ==   1 -> X
				// X >=u  1 -> X
				// X <=s -1 -> X
				return lhs;
			case .INE, .IULT, .ISGT:
				// not(X) !=  1 -> X ==   1 -> X
				// not(X) <=u 1 -> X >=u  1 -> X
				// not(X) >s  1 -> X <=s -1 -> X
				if (let x = ExtractNotLHS(lhs))
					return x;
			case .IUGT, .ISLT:
				// X >u   1 -> false
				// X <s  -1 -> false
				return GetFalse(iTy);
			case .IULE, .ISGE:
				// X <=u  1 -> true
				// X >=s -1 -> true
				return GetTrue(iTy);
			default:
				break;
			}
		}

		switch (pred.mPredicate)
		{
		case .IUGE:
			if (IsImpliedCondition(rhs, lhs, q.mLayout).GetValueOrDefault(false))
				return GetTrue(iTy);
		case .ISGE:
			// For signed comparison, the values for an i1 are 0 and -1
			// respectively. This maps into a truth table of:
			// LHS | RHS | LHS >=s RHS   | LHS implies RHS
			//  0  |  0  |  1 (0 >= 0)   |  1
			//  0  |  1  |  1 (0 >= -1)  |  1
			//  1  |  0  |  0 (-1 >= 0)  |  0
			//  1  |  1  |  1 (-1 >= -1) |  1
			if (IsImpliedCondition(lhs, rhs, q.mLayout).GetValueOrDefault(false))
				return GetTrue(iTy);
		case .IULE:
			if (IsImpliedCondition(lhs, rhs, q.mLayout).GetValueOrDefault(false))
				return GetTrue(iTy);
		case .ISLE:
			// SLE follows the same logic as SGE with the LHS and RHS swapped.
			if (IsImpliedCondition(rhs, lhs, q.mLayout).GetValueOrDefault(false))
				return GetTrue(iTy);
		default:
			break;
		}

		return null;
	}

	/// Try hard to fold icmp with zero RHS because this is a common case.
	static Value SimplifyICmpWithZero(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q)
	{
		if (!Match(rhs, m_Zero()))
			return null;

		let iTy = GetCompareTy(lhs);
		// The return type.
		switch (pred.mPredicate)
		{
		case .IULT:
			return GetFalse(iTy);
		case .IUGE:
			return GetTrue(iTy);
		case .IEQ, .IULE:
			if (IsKnownNonZero(lhs, q))
				return GetFalse(iTy);
		case .INE, .IUGT:
			if (IsKnownNonZero(lhs, q))
				return GetTrue(iTy);
		case .ISLT:
			let lhsKnown = ComputeKnownBits(lhs, q);
			if (lhsKnown.IsNegative)
				return GetTrue(iTy);
			if (lhsKnown.IsNonNegative)
				return GetFalse(iTy);
		case .ISLE:
			let lhsKnown = ComputeKnownBits(lhs, q);
			if (lhsKnown.IsNegative)
				return GetTrue(iTy);
			if (lhsKnown.IsNonNegative && IsKnownNonZero(lhs, q))
				return GetFalse(iTy);
		case .ISGE:
			let lhsKnown = ComputeKnownBits(lhs, q);
			if (lhsKnown.IsNegative)
				return GetFalse(iTy);
			if (lhsKnown.IsNonNegative)
				return GetTrue(iTy);
		case .ISGT:
			let lhsKnown = ComputeKnownBits(lhs, q);
			if (lhsKnown.IsNegative)
				return GetFalse(iTy);
			if (lhsKnown.IsNonNegative && IsKnownNonZero(lhs, q))
				return GetTrue(iTy);
		default:
			Runtime.FatalError("Unknown ICmp predicate!");
		}

		return null;
	}

	static Value SimplifyICmpWithConstant(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q)
	{
		let iTy = GetCompareTy(rhs);

		// The return type.
		Value x = null;
		APInt c = default;
		if (!Match(rhs, m_APIntAllowPoison(ref c)))
			return null;

		// Sign-bit checks can be optimized to true/false after unsigned
		// floating-point casts:
		// icmp slt (bitcast (uitofp X)),  0 --> false
		// icmp sgt (bitcast (uitofp X)), -1 --> true
		if (Match(lhs, m_ElementWiseBitCast(m_UIToFP(m_Value(ref x)))))
		{
			bool trueIfSigned = false;
			if (IsSignBitCheck(pred, c, ref trueIfSigned))
				return ConstantInt.Bool(iTy, !trueIfSigned);
		}

		// Rule out tautological comparisons (eg., ult 0 or uge 0).
		let rhsCR = ConstantRange.MakeExactICmpRegion(pred, c);
		if (rhsCR.IsEmptySet)
			return ConstantInt.False(iTy);
		if (rhsCR.IsFullSet)
			return ConstantInt.True(iTy);

		let lhsCR = ComputeConstantRange(lhs, pred.IsSigned, q.mFlagQuery.mUseInstrInfo);
		if (!lhsCR.IsFullSet)
		{
			if (rhsCR.Contains(lhsCR))
				return ConstantInt.True(iTy);
			if (rhsCR.Inverse().Contains(lhsCR))
				return ConstantInt.False(iTy);
		}

		// (mul nuw/nsw X, MulC) != C --> true  (if C is not a multiple of MulC)
		// (mul nuw/nsw X, MulC) == C --> false (if C is not a multiple of MulC)
		APInt mulC = default;
		if (q.mFlagQuery.mUseInstrInfo && pred.IsEquality &&
			((Match(lhs, m_NUWMul(m_Value(), m_APIntAllowPoison(ref mulC))) && (!mulC.IsValue(0)) && (!c.URem(mulC).IsValue(0))) ||
			(Match(lhs, m_NSWMul(m_Value(), m_APIntAllowPoison(ref mulC))) && (!mulC.IsValue(0)) && (!c.SRem(mulC).IsValue(0)))))
			return ConstantInt.Get(iTy, (pred == CmpPredicate.INE) ? 1 : 0);

		if ((pred == CmpPredicate.IUGE) && c.IsOne && IsKnownNonZero(lhs, q))
			return ConstantInt.True(iTy);

		return null;
	}

	enum MonotonicType
	{
		GreaterEq,
		LowerEq
	}

	/// Get values V_i such that V uge V_i (GreaterEq) or V ule V_i (LowerEq).
	static void GetUnsignedMonotonicValues(HashSet<Value> res, Value v, MonotonicType type, SimplifyQuery q, int depth = 0)
	{
		var depth;
		if (!res.Add(v))
			return;

		// Can be increased if useful.
		if (++depth > 1)
			return;

		let inst = v as Instruction;
		if (inst == null)
			return;

		Value x = null;
		Value y = null;
		if (type == .GreaterEq)
		{
			if (Match(inst, m_Or(m_Value(ref x), m_Value(ref y))) || Match(inst, m_Intrinsic(.UaddSat, m_Value(ref x), m_Value(ref y))))
			{
				GetUnsignedMonotonicValues(res, x, type, q, depth);
				GetUnsignedMonotonicValues(res, y, type, q, depth);
			}
			// X * Y >= X --> true
			if (Match(inst, m_NUWMul(m_Value(ref x), m_Value(ref y))))
			{
				if (IsKnownNonZero(x, q))
					GetUnsignedMonotonicValues(res, y, type, q, depth);
				if (IsKnownNonZero(y, q))
					GetUnsignedMonotonicValues(res, x, type, q, depth);
			}
		}
		else
		{
			switch (inst.mOpcode)
			{
			case .And:
				GetUnsignedMonotonicValues(res, inst.GetOperand(0), type, q, depth);
				GetUnsignedMonotonicValues(res, inst.GetOperand(1), type, q, depth);
			case .URem, .UDiv, .LShr:
				GetUnsignedMonotonicValues(res, inst.GetOperand(0), type, q, depth);
			case .Call:
				if (Match(inst, m_Intrinsic(.UsubSat, m_Value(ref x))))
					GetUnsignedMonotonicValues(res, x, type, q, depth);
			default:
				break;
			}
		}
	}

	static Value SimplifyICmpUsingMonotonicValues(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q)
	{
		if ((pred != CmpPredicate.IUGE) && (pred != CmpPredicate.IULT))
			return null;

		// We have LHS uge GreaterValues and LowerValues uge RHS. If any of the
		// GreaterValues and LowerValues are the same, it follows that LHS uge RHS.
		let greaterValues = scope HashSet<Value>();
		let lowerValues = scope HashSet<Value>();
		GetUnsignedMonotonicValues(greaterValues, lhs, .GreaterEq, q);
		GetUnsignedMonotonicValues(lowerValues, rhs, .LowerEq, q);
		for (let gv in greaterValues)
		{
			if (lowerValues.Contains(gv))
				return ConstantInt.Bool(GetCompareTy(lhs), pred == CmpPredicate.IUGE);
		}
		return null;
	}

	static Value SimplifyICmpWithBinOpOnLHS(SameSignPredicate pred, Instruction lbo, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var rhs;
		let iTy = GetCompareTy(rhs);

		// The return type.
		Value y = null;
		// icmp pred (or X, Y), X
		if (Match(lbo, m_c_Or(m_Value(ref y), m_Specific(rhs))))
		{
			if ((pred == CmpPredicate.ISLT) || (pred == CmpPredicate.ISGE))
			{
				let rhsKnown = ComputeKnownBits(rhs, q);
				let yKnown = ComputeKnownBits(y, q);
				if (rhsKnown.IsNonNegative && yKnown.IsNegative)
					return (pred == CmpPredicate.ISLT) ? GetTrue(iTy) : GetFalse(iTy);
				if (rhsKnown.IsNegative || yKnown.IsNonNegative)
					return (pred == CmpPredicate.ISLT) ? GetFalse(iTy) : GetTrue(iTy);
			}
		}

		// icmp pred (urem X, Y), Y
		if (Match(lbo, m_URem(m_Value(), m_Specific(rhs))))
		{
			switch (pred.mPredicate)
			{
			case .ISGT, .ISGE:
				let known = ComputeKnownBits(rhs, q);
				if (!known.IsNonNegative)
					break;
				fallthrough;
			case .IEQ, .IUGT, .IUGE:
				return GetFalse(iTy);
			case .ISLT, .ISLE:
				let known = ComputeKnownBits(rhs, q);
				if (!known.IsNonNegative)
					break;
				fallthrough;
			case .INE, .IULT, .IULE:
				return GetTrue(iTy);
			default:
				break;
			}
		}

		// If x is nonzero:
		// x >>u C <u  x --> true  for C != 0.
		// x >>u C !=  x --> true  for C != 0.
		// x >>u C >=u x --> false for C != 0.
		// x >>u C ==  x --> false for C != 0.
		// x udiv C <u  x --> true  for C != 1.
		// x udiv C !=  x --> true  for C != 1.
		// x udiv C >=u x --> false for C != 1.
		// x udiv C ==  x --> false for C != 1.
		// TODO: allow non-constant shift amount/divisor
		APInt c = default;
		if ((Match(lbo, m_LShr(m_Specific(rhs), m_APInt(ref c))) && (!c.IsValue(0))) ||
			(Match(lbo, m_UDiv(m_Specific(rhs), m_APInt(ref c))) && (!c.IsValue(1))))
		{
			if (IsKnownNonZero(rhs, q))
			{
				switch (pred.mPredicate)
				{
				case .IEQ, .IUGE, .IUGT:
					return GetFalse(iTy);
				case .INE, .IULT, .IULE:
					return GetTrue(iTy);
				default:
					break;
				}
			}
		}

		// (x*C1)/C2 <= x for C1 <= C2.
		// This holds even if the multiplication overflows: Assume that x != 0 and
		// arithmetic is modulo M. For overflow to occur we must have C1 >= M/x and
		// thus C2 >= M/x. It follows that (x*C1)/C2 <= (M-1)/C2 <= ((M-1)*x)/M < x.
		//
		// Additionally, either the multiplication and division might be represented
		// as shifts:
		// (x*C1)>>C2 <= x for C1 < 2**C2.
		// (x<<C1)/C2 <= x for 2**C1 < C2.
		APInt c1 = default;
		APInt c2 = default;
		if ((Match(lbo, m_UDiv(m_Mul(m_Specific(rhs), m_APInt(ref c1)), m_APInt(ref c2))) && c1.ULe(c2)) ||
			(Match(lbo, m_LShr(m_Mul(m_Specific(rhs), m_APInt(ref c1)), m_APInt(ref c2))) && c1.ULe(APInt(c2.Width, 1).Shl(c2))) ||
			(Match(lbo, m_UDiv(m_Shl(m_Specific(rhs), m_APInt(ref c1)), m_APInt(ref c2))) && APInt(c1.Width, 1).Shl(c1).ULe(c2)))
		{
			if (pred == CmpPredicate.IUGT)
				return GetFalse(iTy);
			if (pred == CmpPredicate.IULE)
				return GetTrue(iTy);
		}

		// (sub C, X) == X, C is odd  --> false
		// (sub C, X) != X, C is odd  --> true
		if (Match(lbo, m_Sub(m_APIntAllowPoison(ref c), m_Specific(rhs))) && c[0] && pred.IsEquality)
			return (pred == CmpPredicate.IEQ) ? GetFalse(iTy) : GetTrue(iTy);

		return null;
	}

	// If only one of the icmp's operands has NSW flags, try to prove that:
	//
	//   icmp slt/sgt/sle/sge (x + C1), (x +nsw C2)
	//
	// is equivalent to:
	//
	//   icmp slt/sgt/sle/sge C1, C2
	//
	// which is true if x + C2 has the NSW flags set and:
	// *) C1 <= C2 && C1 >= 0, or
	// *) C2 <= C1 && C1 <= 0.
	//
	static bool TrySimplifyICmpWithAdds(SameSignPredicate pred, Value lhs, Value rhs, InstrInfoQuery iiq)
	{
		var lhs;
		var rhs;
		// TODO: support other predicates.
		if ((!pred.IsSigned) || (!iiq.mUseInstrInfo))
			return false;

		// Canonicalize nsw add as RHS.
		if (!Match(rhs, m_NSWAdd(m_Value(), m_Value())))
			Swap!(lhs, rhs);
		if (!Match(rhs, m_NSWAdd(m_Value(), m_Value())))
			return false;

		Value x = null;
		APInt c1 = default;
		APInt c2 = default;
		if ((!Match(lhs, m_Add(m_Value(ref x), m_APInt(ref c1)))) || (!Match(rhs, m_Add(m_Specific(x), m_APInt(ref c2)))))
			return false;

		return (c1.SLe(c2) && (!c1.IsNegative)) || (c2.SLe(c1) && (!c1.IsStrictlyPositive));
	}

	/// TODO: A large part of this logic is duplicated in InstCombine's
	/// foldICmpBinOp(). We should be able to share that and avoid the code
	/// duplication.
	static Value SimplifyICmpWithBinOp(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		let lbo = AsBinaryOperator(lhs);
		let rbo = AsBinaryOperator(rhs);
		if ((maxRecurse != 0) && ((lbo != null) || (rbo != null)))
		{
			// Analyze the case when either LHS or RHS is an add instruction.
			Value a = null;
			Value b = null;
			Value c = null;
			Value d = null;
			// LHS = A + B (or A and B are null); RHS = C + D (or C and D are null).
			bool noLHSWrapProblem = false;
			bool noRHSWrapProblem = false;
			if ((lbo != null) && (lbo.mOpcode == .Add))
			{
				a = lbo.GetOperand(0);
				b = lbo.GetOperand(1);
				noLHSWrapProblem = pred.IsEquality || (pred.IsUnsigned && q.mFlagQuery.HasNoUnsignedWrap((User)lbo)) ||
					(pred.IsSigned && q.mFlagQuery.HasNoSignedWrap((User)lbo));
			}
			if ((rbo != null) && (rbo.mOpcode == .Add))
			{
				c = rbo.GetOperand(0);
				d = rbo.GetOperand(1);
				noRHSWrapProblem = pred.IsEquality || (pred.IsUnsigned && q.mFlagQuery.HasNoUnsignedWrap((User)rbo)) ||
					(pred.IsSigned && q.mFlagQuery.HasNoSignedWrap((User)rbo));
			}

			// icmp (X+Y), X -> icmp Y, 0 for equalities or if there is no overflow.
			if (((a == rhs) || (b == rhs)) && noLHSWrapProblem)
			{
				if (let v = SimplifyICmpInst(pred, (a == rhs) ? b : a, Constant.NullValue(rhs.mType), q, maxRecurse - 1))
					return v;
			}

			// icmp X, (X+Y) -> icmp 0, Y for equalities or if there is no overflow.
			if (((c == lhs) || (d == lhs)) && noRHSWrapProblem)
			{
				if (let v = SimplifyICmpInst(pred, Constant.NullValue(lhs.mType), (c == lhs) ? d : c, q, maxRecurse - 1))
					return v;
			}

			// icmp (X+Y), (X+Z) -> icmp Y,Z for equalities or if there is no overflow.
			bool canSimplify = (noLHSWrapProblem && noRHSWrapProblem) || TrySimplifyICmpWithAdds(pred, lhs, rhs, q.mFlagQuery);
			if ((a != null) && (c != null) && ((a == c) || (a == d) || (b == c) || (b == d)) && canSimplify)
			{
				// Determine Y and Z in the form icmp (X+Y), (X+Z).
				Value y = null;
				Value z = null;
				if (a == c)
				{
					// C + B == C + D  ->  B == D
					y = b;
					z = d;
				}
				else if (a == d)
				{
					// D + B == C + D  ->  B == C
					y = b;
					z = c;
				}
				else if (b == c)
				{
					// A + C == C + D  ->  A == D
					y = a;
					z = d;
				}
				else
				{
					// A + D == C + D  ->  A == C
					y = a;
					z = c;
				}
				if (let v = SimplifyICmpInst(pred, y, z, q, maxRecurse - 1))
					return v;
			}
		}

		if (lbo != null)
		{
			if (let v = SimplifyICmpWithBinOpOnLHS(pred, lbo, rhs, q, maxRecurse))
				return v;
		}

		if (rbo != null)
		{
			if (let v = SimplifyICmpWithBinOpOnLHS(SameSignPredicate(pred.Swapped), rbo, lhs, q, maxRecurse))
				return v;
		}

		// 0 - (zext X) pred C
		if ((!pred.IsUnsigned) && Match(lhs, m_Neg(m_ZExt(m_Value()))))
		{
			APInt c = default;
			if (Match(rhs, m_APInt(ref c)))
			{
				if (c.IsStrictlyPositive)
				{
					if ((pred == CmpPredicate.ISLT) || (pred == CmpPredicate.INE))
						return ConstantInt.True(GetCompareTy(rhs));
					if ((pred == CmpPredicate.ISGE) || (pred == CmpPredicate.IEQ))
						return ConstantInt.False(GetCompareTy(rhs));
				}
				if (!c.IsNegative)
				{
					if (pred == CmpPredicate.ISLE)
						return ConstantInt.True(GetCompareTy(rhs));
					if (pred == CmpPredicate.ISGT)
						return ConstantInt.False(GetCompareTy(rhs));
				}
			}
		}

		//   If C2 is a power-of-2 and C is not:
		//   (C2 << X) == C --> false
		//   (C2 << X) != C --> true
		APInt c = default;
		if (Match(lhs, m_Shl(m_Power2(), m_Value())) && Match(rhs, m_APIntAllowPoison(ref c)) && (!c.IsPowerOf2))
		{
			// C2 << X can equal zero in some circumstances.
			// This simplification might be unsafe if C is zero.
			//
			// We know it is safe if:
			// - The shift is nsw. We can't shift out the one bit.
			// - The shift is nuw. We can't shift out the one bit.
			// - C2 is one.
			// - C isn't zero.
			if (q.mFlagQuery.HasNoSignedWrap((User)lbo) || q.mFlagQuery.HasNoUnsignedWrap((User)lbo) || Match(lhs, m_Shl(m_One(), m_Value())) ||
				(!c.IsZero))
			{
				if (pred == CmpPredicate.IEQ)
					return ConstantInt.False(GetCompareTy(rhs));
				if (pred == CmpPredicate.INE)
					return ConstantInt.True(GetCompareTy(rhs));
			}
		}

		// If C is a power-of-2:
		// (C << X)  >u 0x8000 --> false
		// (C << X) <=u 0x8000 --> true
		if (Match(lhs, m_Shl(m_Power2(), m_Value())) && Match(rhs, m_SignMask()))
		{
			if (pred == CmpPredicate.IUGT)
				return ConstantInt.False(GetCompareTy(rhs));
			if (pred == CmpPredicate.IULE)
				return ConstantInt.True(GetCompareTy(rhs));
		}

		if ((maxRecurse == 0) || (lbo == null) || (rbo == null) || (lbo.mOpcode != rbo.mOpcode))
			return null;

		if (lbo.GetOperand(0) == rbo.GetOperand(0))
		{
			switch (lbo.mOpcode)
			{
			case .Shl:
				bool nuw = q.mFlagQuery.HasNoUnsignedWrap(lbo) && q.mFlagQuery.HasNoUnsignedWrap(rbo);
				bool nsw = q.mFlagQuery.HasNoSignedWrap(lbo) && q.mFlagQuery.HasNoSignedWrap(rbo);
				if ((!nuw) || (pred.IsSigned && (!nsw)) || (!IsKnownNonZero(lbo.GetOperand(0), q)))
					break;
				if (let v = SimplifyICmpInst(pred, lbo.GetOperand(1), rbo.GetOperand(1), q, maxRecurse - 1))
					return v;
			// If C1 & C2 == C1, A = X and/or C1, B = X and/or C2:
			// icmp ule A, B -> true
			// icmp ugt A, B -> false
			// icmp sle A, B -> true (C1 and C2 are the same sign)
			// icmp sgt A, B -> false (C1 and C2 are the same sign)
			case .And, .Or:
				APInt c1 = default;
				APInt c2 = default;
				if ((!pred.IsEquality) && Match(lbo.GetOperand(1), m_APInt(ref c1)) && Match(rbo.GetOperand(1), m_APInt(ref c2)))
				{
					if (!c1.IsSubsetOf(c2))
					{
						Swap!(c1, c2);
						pred = SameSignPredicate(pred.Swapped);
					}
					if (c1.IsSubsetOf(c2))
					{
						if (pred == CmpPredicate.IULE)
							return ConstantInt.True(GetCompareTy(lhs));
						if (pred == CmpPredicate.IUGT)
							return ConstantInt.False(GetCompareTy(lhs));
						if ((!c1.IsNegative) == (!c2.IsNegative))
						{
							if (pred == CmpPredicate.ISLE)
								return ConstantInt.True(GetCompareTy(lhs));
							if (pred == CmpPredicate.ISGT)
								return ConstantInt.False(GetCompareTy(lhs));
						}
					}
				}
			default:
				break;
			}
		}

		if (lbo.GetOperand(1) == rbo.GetOperand(1))
		{
			switch (lbo.mOpcode)
			{
			case .UDiv, .LShr:
				if (pred.IsSigned || (!q.mFlagQuery.IsExact(lbo)) || (!q.mFlagQuery.IsExact(rbo)))
					break;
				if (let v = SimplifyICmpInst(pred, lbo.GetOperand(0), rbo.GetOperand(0), q, maxRecurse - 1))
					return v;
			case .SDiv:
				if ((!pred.IsEquality) || (!q.mFlagQuery.IsExact(lbo)) || (!q.mFlagQuery.IsExact(rbo)))
					break;
				if (let v = SimplifyICmpInst(pred, lbo.GetOperand(0), rbo.GetOperand(0), q, maxRecurse - 1))
					return v;
			case .AShr:
				if ((!q.mFlagQuery.IsExact(lbo)) || (!q.mFlagQuery.IsExact(rbo)))
					break;
				if (let v = SimplifyICmpInst(pred, lbo.GetOperand(0), rbo.GetOperand(0), q, maxRecurse - 1))
					return v;
			case .Shl:
				bool nuw = q.mFlagQuery.HasNoUnsignedWrap(lbo) && q.mFlagQuery.HasNoUnsignedWrap(rbo);
				bool nsw = q.mFlagQuery.HasNoSignedWrap(lbo) && q.mFlagQuery.HasNoSignedWrap(rbo);
				if ((!nuw) && (!nsw))
					break;
				if ((!nsw) && pred.IsSigned)
					break;
				if (let v = SimplifyICmpInst(pred, lbo.GetOperand(0), rbo.GetOperand(0), q, maxRecurse - 1))
					return v;
			default:
				break;
			}
		}
		return null;
	}

	/// simplify integer comparisons where at least one operand of the compare
	/// matches an integer min/max idiom.
	static Value SimplifyICmpWithMinMax(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		var lhs;
		var rhs;
		let iTy = GetCompareTy(lhs);
		// The return type.
		Value a = null;
		Value b = null;
		CmpPredicate p = .FFalse;
		CmpPredicate eqP = default;

		// Chosen so that "A == max/min(A,B)" iff "A EqP B".
		// Signed variants on "max(a,b)>=a -> true".
		if (Match(lhs, m_SMax(m_Value(ref a), m_Value(ref b))) && ((a == rhs) || (b == rhs)))
		{
			if (a != rhs)
				Swap!(a, b);
			// smax(A, B) pred A.
			eqP = .ISGE;
			// "A == smax(A, B)" iff "A sge B".
			// We analyze this as smax(A, B) pred A.
			p = pred;
		}
		else if (Match(rhs, m_SMax(m_Value(ref a), m_Value(ref b))) && ((a == lhs) || (b == lhs)))
		{
			if (a != lhs)
				Swap!(a, b);
			// A pred smax(A, B).
			eqP = .ISGE;
			// "A == smax(A, B)" iff "A sge B".
			// We analyze this as smax(A, B) swapped-pred A.
			p = pred.Swapped;
		}
		else if (Match(lhs, m_SMin(m_Value(ref a), m_Value(ref b))) && ((a == rhs) || (b == rhs)))
		{
			if (a != rhs)
				Swap!(a, b);
			// smin(A, B) pred A.
			eqP = .ISLE;
			// "A == smin(A, B)" iff "A sle B".
			// We analyze this as smax(-A, -B) swapped-pred -A.
			// Note that we do not need to actually form -A or -B thanks to EqP.
			p = pred.Swapped;
		}
		else if (Match(rhs, m_SMin(m_Value(ref a), m_Value(ref b))) && ((a == lhs) || (b == lhs)))
		{
			if (a != lhs)
				Swap!(a, b);
			// A pred smin(A, B).
			eqP = .ISLE;
			// "A == smin(A, B)" iff "A sle B".
			// We analyze this as smax(-A, -B) pred -A.
			// Note that we do not need to actually form -A or -B thanks to EqP.
			p = pred;
		}
		if (p != .FFalse)
		{
			// Cases correspond to "max(A, B) p A".
			switch (p)
			{
			case .IEQ, .ISLE:
				// Equivalent to "A EqP B".  This may be the same as the condition tested
				// in the max/min; if so, we can just return that.
				if (let v = ExtractEquivalentCondition(lhs, SameSignPredicate(eqP), a, b))
					return v;
				if (let v = ExtractEquivalentCondition(rhs, SameSignPredicate(eqP), a, b))
					return v;
				// Otherwise, see if "A EqP B" simplifies.
				if (maxRecurse != 0)
				{
					if (let v = SimplifyICmpInst(SameSignPredicate(eqP), a, b, q, maxRecurse - 1))
						return v;
				}
			case .INE, .ISGT:
				CmpPredicate invEqP = eqP.Inverse;
				// Equivalent to "A InvEqP B".  This may be the same as the condition
				// tested in the max/min; if so, we can just return that.
				if (let v = ExtractEquivalentCondition(lhs, SameSignPredicate(invEqP), a, b))
					return v;
				if (let v = ExtractEquivalentCondition(rhs, SameSignPredicate(invEqP), a, b))
					return v;
				// Otherwise, see if "A InvEqP B" simplifies.
				if (maxRecurse != 0)
				{
					if (let v = SimplifyICmpInst(SameSignPredicate(invEqP), a, b, q, maxRecurse - 1))
						return v;
				}
			case .ISGE:
				// Always true.
				return GetTrue(iTy);
			case .ISLT:
				// Always false.
				return GetFalse(iTy);
			default:
				break;
			}
		}

		// Unsigned variants on "max(a,b)>=a -> true".
		p = .FFalse;
		if (Match(lhs, m_UMax(m_Value(ref a), m_Value(ref b))) && ((a == rhs) || (b == rhs)))
		{
			if (a != rhs)
				Swap!(a, b);
			// umax(A, B) pred A.
			eqP = .IUGE;
			// "A == umax(A, B)" iff "A uge B".
			// We analyze this as umax(A, B) pred A.
			p = pred;
		}
		else if (Match(rhs, m_UMax(m_Value(ref a), m_Value(ref b))) && ((a == lhs) || (b == lhs)))
		{
			if (a != lhs)
				Swap!(a, b);
			// A pred umax(A, B).
			eqP = .IUGE;
			// "A == umax(A, B)" iff "A uge B".
			// We analyze this as umax(A, B) swapped-pred A.
			p = pred.Swapped;
		}
		else if (Match(lhs, m_UMin(m_Value(ref a), m_Value(ref b))) && ((a == rhs) || (b == rhs)))
		{
			if (a != rhs)
				Swap!(a, b);
			// umin(A, B) pred A.
			eqP = .IULE;
			// "A == umin(A, B)" iff "A ule B".
			// We analyze this as umax(-A, -B) swapped-pred -A.
			// Note that we do not need to actually form -A or -B thanks to EqP.
			p = pred.Swapped;
		}
		else if (Match(rhs, m_UMin(m_Value(ref a), m_Value(ref b))) && ((a == lhs) || (b == lhs)))
		{
			if (a != lhs)
				Swap!(a, b);
			// A pred umin(A, B).
			eqP = .IULE;
			// "A == umin(A, B)" iff "A ule B".
			// We analyze this as umax(-A, -B) pred -A.
			// Note that we do not need to actually form -A or -B thanks to EqP.
			p = pred;
		}
		if (p != .FFalse)
		{
			// Cases correspond to "max(A, B) p A".
			switch (p)
			{
			case .IEQ, .IULE:
				// Equivalent to "A EqP B".  This may be the same as the condition tested
				// in the max/min; if so, we can just return that.
				if (let v = ExtractEquivalentCondition(lhs, SameSignPredicate(eqP), a, b))
					return v;
				if (let v = ExtractEquivalentCondition(rhs, SameSignPredicate(eqP), a, b))
					return v;
				// Otherwise, see if "A EqP B" simplifies.
				if (maxRecurse != 0)
				{
					if (let v = SimplifyICmpInst(SameSignPredicate(eqP), a, b, q, maxRecurse - 1))
						return v;
				}
			case .INE, .IUGT:
				CmpPredicate invEqP = eqP.Inverse;
				// Equivalent to "A InvEqP B".  This may be the same as the condition
				// tested in the max/min; if so, we can just return that.
				if (let v = ExtractEquivalentCondition(lhs, SameSignPredicate(invEqP), a, b))
					return v;
				if (let v = ExtractEquivalentCondition(rhs, SameSignPredicate(invEqP), a, b))
					return v;
				// Otherwise, see if "A InvEqP B" simplifies.
				if (maxRecurse != 0)
				{
					if (let v = SimplifyICmpInst(SameSignPredicate(invEqP), a, b, q, maxRecurse - 1))
						return v;
				}
			case .IUGE:
				return GetTrue(iTy);
			case .IULT:
				return GetFalse(iTy);
			default:
				break;
			}
		}

		// Comparing 1 each of min/max with a common operand?
		// Canonicalize min operand to RHS.
		if (Match(lhs, m_UMin(m_Value(), m_Value())) || Match(lhs, m_SMin(m_Value(), m_Value())))
		{
			Swap!(lhs, rhs);
			pred = SameSignPredicate(pred.Swapped);
		}

		Value c = null;
		Value d = null;
		if (Match(lhs, m_SMax(m_Value(ref a), m_Value(ref b))) && Match(rhs, m_SMin(m_Value(ref c), m_Value(ref d))) &&
			((a == c) || (a == d) || (b == c) || (b == d)))
		{
			// smax(A, B) >=s smin(A, D) --> true
			if (pred == CmpPredicate.ISGE)
				return GetTrue(iTy);
			// smax(A, B) <s smin(A, D) --> false
			if (pred == CmpPredicate.ISLT)
				return GetFalse(iTy);
		}
		else if (Match(lhs, m_UMax(m_Value(ref a), m_Value(ref b))) && Match(rhs, m_UMin(m_Value(ref c), m_Value(ref d))) &&
			((a == c) || (a == d) || (b == c) || (b == d)))
		{
			// umax(A, B) >=u umin(A, D) --> true
			if (pred == CmpPredicate.IUGE)
				return GetTrue(iTy);
			// umax(A, B) <u umin(A, D) --> false
			if (pred == CmpPredicate.IULT)
				return GetFalse(iTy);
		}

		return null;
	}

	static Value SimplifyICmpWithDominatingAssume(SameSignPredicate predicate, Value lhs, Value rhs, SimplifyQuery q)
	{
		var q;
		// Gracefully handle instructions that have not been inserted yet.
		if ((q.mAssumptions == null) || (q.mContext == null))
			return null;

		for (let assumeBaseOp in Value[2](lhs, rhs))
		{
			for (let element in q.mAssumptions.AssumptionsFor(assumeBaseOp))
			{
				let assume = element.mAssume;
				if (assume == null)
					continue;

				if (let imp = IsImpliedCondition(assume.GetOperand(0), predicate, lhs, rhs, q.mLayout))
				{
					if (IsValidAssumeForContext(assume, q.mContext, q.mTree))
						return ConstantInt.Get(GetCompareTy(lhs), imp ? 1 : 0);
				}
			}
		}

		return null;
	}

	static Value SimplifyICmpWithIntrinsicOnLHS(SameSignPredicate pred, Value lhs, Value rhs)
	{
		let ii = AsIntrinsicInst(lhs);
		if (ii == null)
			return null;

		switch (ii.IntrinsicID)
		{
		case .UaddSat:
			// uadd.sat(X, Y) uge X + Y
			if (Match(rhs, m_c_Add(m_Specific(ii.GetOperand(0)), m_Specific(ii.GetOperand(1)))))
			{
				if (pred == CmpPredicate.IUGE)
					return ConstantInt.True(GetCompareTy(ii));
				if (pred == CmpPredicate.IULT)
					return ConstantInt.False(GetCompareTy(ii));
			}
			return null;
		case .UsubSat:
			// usub.sat(X, Y) ule X - Y
			if (Match(rhs, m_Sub(m_Specific(ii.GetOperand(0)), m_Specific(ii.GetOperand(1)))))
			{
				if (pred == CmpPredicate.IULE)
					return ConstantInt.True(GetCompareTy(ii));
				if (pred == CmpPredicate.IUGT)
					return ConstantInt.False(GetCompareTy(ii));
			}
			return null;
		default:
			return null;
		}
	}

	/// Helper method to get range from metadata or attribute.
	static ConstantRange? GetRange(Value v, InstrInfoQuery iiq)
	{
		if (let inst = v as Instruction)
		{
			if (let md = iiq.GetMetadata(inst, (int)MDKind.Range))
				return ConstantRange.GetConstantRangeFromMetadata(md);
		}

		if (let a = v as Argument)
			return a.Range;
		else if (let cb = v as CallBase)
			return cb.Range;

		return null;
	}

	/// Given operands for an ICmpInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyICmpInst(SameSignPredicate pred, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		var lhs;
		var rhs;

		if (let clhs = lhs as Constant)
		{
			if (let crhs = rhs as Constant)
				return ConstantFolding.ConstantFoldCompareInstOperands(pred, clhs, crhs, q.mLayout, q.mLibrary);

			// If we have a constant, make sure it is on the RHS.
			Swap!(lhs, rhs);
			pred = SameSignPredicate(pred.Swapped);
		}

		let iTy = GetCompareTy(lhs);

		// The return type.
		// icmp poison, X -> poison
		if (rhs is PoisonValue)
			return PoisonValue.Get(iTy);

		// For EQ and NE, we can always pick a value for the undef to make the
		// predicate pass or fail, so we can return undef.
		// Matches behavior in llvm::ConstantFoldCompareInstruction.
		if (q.IsUndefValue(rhs) && pred.IsEquality)
			return UndefValue.Get(iTy);

		// icmp X, X -> true/false
		// icmp X, undef -> true/false because undef could be X.
		if ((lhs == rhs) || q.IsUndefValue(rhs))
			return ConstantInt.Get(iTy, pred.IsTrueWhenEqual ? 1 : 0);

		if (let v = SimplifyICmpOfBools(pred, lhs, rhs, q))
			return v;

		// TODO: Sink/common this with other potentially expensive calls that use
		//       ValueTracking? See comment below for isKnownNonEqual().
		if (let v = SimplifyICmpWithZero(pred, lhs, rhs, q))
			return v;

		if (let v = SimplifyICmpWithConstant(pred, lhs, rhs, q))
			return v;

		// If both operands have range metadata, use the metadata
		// to simplify the comparison.
		if (let rhsCr = GetRange(rhs, q.mFlagQuery))
		{
			if (let lhsCr = GetRange(lhs, q.mFlagQuery))
			{
				if (lhsCr.Icmp(pred, rhsCr))
					return ConstantInt.True(iTy);

				if (lhsCr.Icmp(pred.Inverse, rhsCr))
					return ConstantInt.False(iTy);
			}
		}

		// Compare of cast, for example (zext X) != 0 -> X != 0
		if (IsCastInst(lhs) && ((rhs is Constant) || IsCastInst(rhs)))
		{
			let li = (Instruction)lhs;
			let srcOp = li.GetOperand(0);
			let srcTy = srcOp.mType;
			let dstTy = li.mType;

			// Turn icmp (ptrtoint/ptrtoaddr x), (ptrtoint/ptrtoaddr/constant) into a
			// compare of the input if the integer type is the same size as the
			// pointer address type (icmp only compares the address of the pointer).
			if ((maxRecurse != 0) && (IsPtrToIntInst(li) || IsPtrToAddrInst(li)) && (q.mLayout.GetAddressType(srcTy) == dstTy))
			{
				if (let rhsc = rhs as Constant)
				{
					// Transfer the cast to the constant.
					if (let v = SimplifyICmpInst(pred, srcOp, ConstantExpr.IntToPtr(rhsc, srcTy), q, maxRecurse - 1))
						return v;
				}
				else if ((IsPtrToIntInst(rhs) || IsPtrToAddrInst(rhs)))
				{
					let ri = (Instruction)rhs;
					if (ri.GetOperand(0).mType == srcTy)
					{
						// Compare without the cast.
						if (let v = SimplifyICmpInst(pred, srcOp, ri.GetOperand(0), q, maxRecurse - 1))
							return v;
					}
				}
			}

			if (IsZExtInst(lhs))
			{
				// Turn icmp (zext X), (zext Y) into a compare of X and Y if they have the
				// same type.
				if (let ri = AsZExtInst(rhs))
				{
					if ((maxRecurse != 0) && (srcTy == ri.GetOperand(0).mType))
					{
						// Compare X and Y.  Note that signed predicates become unsigned.
						if (let v = SimplifyICmpInst(SameSignPredicate(pred.Unsigned), srcOp, ri.GetOperand(0), q, maxRecurse - 1))
							return v;
					}
				}
				else if (let ri = AsSExtInst(rhs))
				{
					// Fold (zext X) ule (sext X), (zext X) sge (sext X) to true.
					if (srcOp == ri.GetOperand(0))
					{
						if ((pred == CmpPredicate.IULE) || (pred == CmpPredicate.ISGE))
							return ConstantInt.True(iTy);
						if ((pred == CmpPredicate.IUGT) || (pred == CmpPredicate.ISLT))
							return ConstantInt.False(iTy);
					}
				}
				else if (Match(rhs, m_ImmConstant()))
				{
					// Turn icmp (zext X), Cst into a compare of X and Cst if Cst is extended
					// too.  If not, then try to deduce the result of the comparison.
					let c = rhs as Constant;

					// Compute the constant that would happen if we truncated to SrcTy then
					// reextended to DstTy.
					let trunc = ConstantFolding.ConstantFoldCastOperand(.Trunc, c, srcTy, q.mLayout);
					let rExt = ConstantFolding.ConstantFoldCastOperand(.ZExt, trunc, dstTy, q.mLayout);
					let anyEq = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.IEQ, rExt, c, q.mLayout);

					// If the re-extended constant didn't change any of the elements then
					// this is effectively also a case of comparing two zero-extended
					// values.
					if (anyEq.IsAllOnesValue && (maxRecurse != 0))
					{
						if (let v = SimplifyICmpInst(SameSignPredicate(pred.Unsigned), srcOp, trunc, q, maxRecurse - 1))
							return v;
					}

					// Otherwise the upper bits of LHS are zero while RHS has a non-zero bit
					// there.  Use this to work out the result of the comparison.
					if (anyEq.IsNullValue)
					{
						switch (pred.mPredicate)
						{
						// LHS <u RHS.
						case .IEQ, .IUGT, .IUGE:
							return Constant.NullValue(iTy);
						case .INE, .IULT, .IULE:
							return Constant.AllOnesValue(iTy);
						// LHS is non-negative.  If RHS is negative then LHS >s LHS.  If RHS
						// is non-negative then LHS <s RHS.
						case .ISGT, .ISGE:
							return ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISLT, c, Constant.NullValue(c.mType), q.mLayout);
						case .ISLT, .ISLE:
							return ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISGE, c, Constant.NullValue(c.mType), q.mLayout);
						default:
							Runtime.FatalError("Unknown ICmp predicate!");
						}
					}
				}
			}

			if (IsSExtInst(lhs))
			{
				// Turn icmp (sext X), (sext Y) into a compare of X and Y if they have the
				// same type.
				if (let ri = AsSExtInst(rhs))
				{
					if ((maxRecurse != 0) && (srcTy == ri.GetOperand(0).mType))
					{
						// Compare X and Y.  Note that the predicate does not change.
						if (let v = SimplifyICmpInst(pred, srcOp, ri.GetOperand(0), q, maxRecurse - 1))
							return v;
					}
				}
				else if (let ri = AsZExtInst(rhs))
				{
					// Fold (sext X) uge (zext X), (sext X) sle (zext X) to true.
					if (srcOp == ri.GetOperand(0))
					{
						if ((pred == CmpPredicate.IUGE) || (pred == CmpPredicate.ISLE))
							return ConstantInt.True(iTy);
						if ((pred == CmpPredicate.IULT) || (pred == CmpPredicate.ISGT))
							return ConstantInt.False(iTy);
					}
				}
				else if (Match(rhs, m_ImmConstant()))
				{
					// Turn icmp (sext X), Cst into a compare of X and Cst if Cst is extended
					// too.  If not, then try to deduce the result of the comparison.
					let c = (Constant)rhs;

					// Compute the constant that would happen if we truncated to SrcTy then
					// reextended to DstTy.
					let trunc = ConstantFolding.ConstantFoldCastOperand(.Trunc, c, srcTy, q.mLayout);
					let rExt = ConstantFolding.ConstantFoldCastOperand(.SExt, trunc, dstTy, q.mLayout);
					let anyEq = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.IEQ, rExt, c, q.mLayout);

					// If the re-extended constant didn't change then this is effectively
					// also a case of comparing two sign-extended values.
					if (anyEq.IsAllOnesValue && (maxRecurse != 0))
					{
						if (let v = SimplifyICmpInst(pred, srcOp, trunc, q, maxRecurse - 1))
							return v;
					}

					// Otherwise the upper bits of LHS are all equal, while RHS has varying
					// bits there.  Use this to work out the result of the comparison.
					if (anyEq.IsNullValue)
					{
						switch (pred.mPredicate)
						{
						case .IEQ:
							return Constant.NullValue(iTy);
						case .INE:
							return Constant.AllOnesValue(iTy);
						// If RHS is non-negative then LHS <s RHS.  If RHS is negative then
						// LHS >s RHS.
						case .ISGT, .ISGE:
							return ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISLT, c, Constant.NullValue(c.mType), q.mLayout);
						case .ISLT, .ISLE:
							return ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISGE, c, Constant.NullValue(c.mType), q.mLayout);
						// If LHS is non-negative then LHS <u RHS.  If LHS is negative then
						// LHS >u RHS.
						case .IUGT, .IUGE:
							// Comparison is true iff the LHS <s 0.
							if (maxRecurse != 0)
							{
								if (let v = SimplifyICmpInst(SameSignPredicate(.ISLT), srcOp, Constant.NullValue(srcTy), q, maxRecurse - 1))
									return v;
							}
						case .IULT, .IULE:
							// Comparison is true iff the LHS >=s 0.
							if (maxRecurse != 0)
							{
								if (let v = SimplifyICmpInst(SameSignPredicate(.ISGE), srcOp, Constant.NullValue(srcTy), q, maxRecurse - 1))
									return v;
							}
						default:
							Runtime.FatalError("Unknown ICmp predicate!");
						}
					}
				}
			}
		}

		// icmp eq|ne X, Y -> false|true if X != Y
		// This is potentially expensive, and we have already computedKnownBits for
		// compares with 0 above here, so only try this for a non-zero compare.
		if (pred.IsEquality && (!Match(rhs, m_Zero())) && IsKnownNonEqual(lhs, rhs, q))
			return (pred == CmpPredicate.INE) ? GetTrue(iTy) : GetFalse(iTy);

		if (let v = SimplifyICmpWithBinOp(pred, lhs, rhs, q, maxRecurse))
			return v;

		if (let v = SimplifyICmpWithMinMax(pred, lhs, rhs, q, maxRecurse))
			return v;

		if (let v = SimplifyICmpWithIntrinsicOnLHS(pred, lhs, rhs))
			return v;
		if (let v = SimplifyICmpWithIntrinsicOnLHS(SameSignPredicate(pred.Swapped), rhs, lhs))
			return v;

		if (let v = SimplifyICmpUsingMonotonicValues(pred, lhs, rhs, q))
			return v;
		if (let v = SimplifyICmpUsingMonotonicValues(SameSignPredicate(pred.Swapped), rhs, lhs, q))
			return v;

		if (let v = SimplifyICmpWithDominatingAssume(pred, lhs, rhs, q))
			return v;

		if (let res = IsImpliedByDomCondition(pred, lhs, rhs, q.mContext, q.mLayout))
			return ConstantInt.Bool(iTy, res);

		// Simplify comparisons of related pointers using a powerful, recursive
		// GEP-walk when we have target data available..
		if (lhs.mType.IsPointer)
		{
			if (let c = ComputePointerICmp(pred, lhs, rhs, q))
				return c;
		}

		// If the comparison is with the result of a select instruction, check whether
		// comparing with either branch of the select always yields the same value.
		if (IsSelectInst(lhs) || IsSelectInst(rhs))
		{
			if (let v = ThreadCmpOverSelect(pred, lhs, rhs, q, maxRecurse))
				return v;
		}

		// If the comparison is with the result of a phi instruction, check whether
		// doing the compare with each incoming phi value yields a common result.
		if ((lhs is PHINode) || (rhs is PHINode))
		{
			if (let v = ThreadCmpOverPHI(pred, lhs, rhs, q, maxRecurse))
				return v;
		}

		return null;
	}

	/// Given operands for an ICmpInst, fold the result or return null.
	public static Value SimplifyICmpInst(SameSignPredicate predicate, Value lhs, Value rhs, SimplifyQuery q)
	{
		return SimplifyICmpInst(predicate, lhs, rhs, q, cRecursionLimit);
	}

	/// Given operands for an FCmpInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyFCmpInst(SameSignPredicate pred, Value lhs, Value rhs, FastMathFlags fmf, SimplifyQuery q, int maxRecurse)
	{
		var pred;
		var lhs;
		var rhs;

		if (let clhs = lhs as Constant)
		{
			if (let crhs = rhs as Constant)
				return ConstantFolding.ConstantFoldCompareInstOperands(pred, clhs, crhs, q.mLayout, q.mLibrary, q.mContext);

			// If we have a constant, make sure it is on the RHS.
			Swap!(lhs, rhs);
			pred = SameSignPredicate(pred.Swapped);
		}

		// Fold trivial predicates.
		let retTy = GetCompareTy(lhs);
		if (pred == CmpPredicate.FFalse)
			return GetFalse(retTy);
		if (pred == CmpPredicate.FTrue)
			return GetTrue(retTy);

		// fcmp pred x, poison and  fcmp pred poison, x
		// fold to poison
		if ((lhs is PoisonValue) || (rhs is PoisonValue))
			return PoisonValue.Get(retTy);

		// fcmp pred x, undef  and  fcmp pred undef, x
		// fold to true if unordered, false if ordered
		if (q.IsUndefValue(lhs) || q.IsUndefValue(rhs))
		{
			// Choosing NaN for the undef will always make unordered comparison succeed
			// and ordered comparison fail.
			return ConstantInt.Get(retTy, pred.IsUnordered ? 1 : 0);
		}

		// fcmp x,x -> true/false.  Not all compares are foldable.
		if (lhs == rhs)
		{
			if (pred.IsTrueWhenEqual)
				return GetTrue(retTy);
			if (pred.IsFalseWhenEqual)
				return GetFalse(retTy);
		}

		// Fold (un)ordered comparison if we can determine there are no NaNs.
		//
		// This catches the 2 variable input case, constants are handled below as a
		// class-like compare.
		if ((pred == CmpPredicate.ORD) || (pred == CmpPredicate.UNO))
		{
			let rhsClass = ComputeKnownFPClass(rhs, .All, q);
			let lhsClass = ComputeKnownFPClass(lhs, .All, q);

			if (fmf.NoNaNs || (rhsClass.IsKnownNeverNaN && lhsClass.IsKnownNeverNaN))
				return ConstantInt.Get(retTy, (pred == CmpPredicate.ORD) ? 1 : 0);

			if (rhsClass.IsKnownAlwaysNaN || lhsClass.IsKnownAlwaysNaN)
				return ConstantInt.Get(retTy, (pred == CmpPredicate.UNO) ? 1 : 0);
		}

		if (let res = IsImpliedByDomCondition(pred, lhs, rhs, q.mContext, q.mLayout))
			return ConstantInt.Bool(retTy, res);

		APFloat c = default;
		Match(rhs, m_APFloatAllowPoison(ref c));
		KnownFPClass? fullKnownClassLHS = null;

		// Lazily compute the possible classes for LHS. Avoid computing it twice if
		// RHS is a 0.
		KnownFPClass ComputeLHSClass(FPClassTest interestedFlags)
		{
			if (fullKnownClassLHS.HasValue)
				return fullKnownClassLHS.Value;
			return ComputeKnownFPClass(lhs, fmf, interestedFlags, q);
		}

		if ((c.mBits.Width != 0) && (q.mContext != null))
		{
			// Fold out compares that express a class test.
			//
			// FIXME: Should be able to perform folds without context
			// instruction. Always pass in the context function?
			let parentF = q.mContext.Func;
			let (classVal, classTest) = ValueTracking.FcmpToClassTest(pred, parentF, lhs, c);
			if (classVal != null)
			{
				fullKnownClassLHS = ComputeLHSClass(.All);
				if ((fullKnownClassLHS.Value.mKnownFPClasses & classTest) == .None)
					return GetFalse(retTy);
				if ((fullKnownClassLHS.Value.mKnownFPClasses & (~classTest)) == .None)
					return GetTrue(retTy);
			}
		}

		// Handle fcmp with constant RHS.
		if (c.mBits.Width != 0)
		{
			// TODO: If we always required a context function, we wouldn't need to
			// special case nans.
			if (c.IsNaN)
				return ConstantInt.Get(retTy, pred.IsUnordered ? 1 : 0);

			// TODO: Need version fcmpToClassTest which returns implied class when the
			// compare isn't a complete class test. e.g. > 1.0 implies fcPositive, but
			// isn't implementable as a class call.
			if (c.IsNegative && (!(c.IsZero && c.IsNegative)))
			{
				FPClassTest interested = .NegInf | .NegNormal | .NegSubnormal;

				// TODO: We can catch more cases by using a range check rather than
				//       relying on CannotBeOrderedLessThanZero.
				switch (pred.mPredicate)
				{
				case .UGE, .UGT, .UNE:
					let knownClass = ComputeLHSClass(interested);

					// (X >= 0) implies (X > C) when (C < 0)
					if (knownClass.CannotBeOrderedLessThanZero)
						return GetTrue(retTy);
				case .OEQ, .OLE, .OLT:
					let knownClass = ComputeLHSClass(interested);

					// (X >= 0) implies !(X < C) when (C < 0)
					if (knownClass.CannotBeOrderedLessThanZero)
						return GetFalse(retTy);
				default:
					break;
				}
			}
			// Check comparison of [minnum/maxnum with constant] with other constant.
			APFloat c2 = default;
			if ((Match(lhs, m_Intrinsic(.Minnum, m_Value(), m_APFloat(ref c2))) && (c2 < c)) ||
				(Match(lhs, m_Intrinsic(.Maxnum, m_Value(), m_APFloat(ref c2))) && (c2 > c)))
			{
				bool isMaxNum = ((CallBase)lhs).IntrinsicID == .Maxnum;
				// The ordered relationship and minnum/maxnum guarantee that we do not
				// have NaN constants, so ordered/unordered preds are handled the same.
				switch (pred.mPredicate)
				{
				case .OEQ, .UEQ:
					// minnum(X, LesserC)  == C --> false
					// maxnum(X, GreaterC) == C --> false
					return GetFalse(retTy);
				case .ONE, .UNE:
					// minnum(X, LesserC)  != C --> true
					// maxnum(X, GreaterC) != C --> true
					return GetTrue(retTy);
				case .OGE, .UGE, .OGT, .UGT:
					// minnum(X, LesserC)  >= C --> false
					// minnum(X, LesserC)  >  C --> false
					// maxnum(X, GreaterC) >= C --> true
					// maxnum(X, GreaterC) >  C --> true
					return ConstantInt.Get(retTy, isMaxNum ? 1 : 0);
				case .OLE, .ULE, .OLT, .ULT:
					// minnum(X, LesserC)  <= C --> true
					// minnum(X, LesserC)  <  C --> true
					// maxnum(X, GreaterC) <= C --> false
					// maxnum(X, GreaterC) <  C --> false
					return ConstantInt.Get(retTy, (!isMaxNum) ? 1 : 0);
				default:
					// TRUE/FALSE/ORD/UNO should be handled before this.
					Runtime.FatalError("Unexpected fcmp predicate");
				}
			}
		}

		// TODO: Could fold this with above if there were a matcher which returned all
		// classes in a non-splat vector.
		if (Match(rhs, m_AnyZeroFP()))
		{
			switch (pred.mPredicate)
			{
			case .OGE, .ULT:
				FPClassTest interested = .NegInf | .NegNormal | .NegSubnormal;
				if (!fmf.NoNaNs)
					interested |= FPClassTest.NaN;

				let known = ComputeLHSClass(interested);

				// Positive or zero X >= 0.0 --> true
				// Positive or zero X <  0.0 --> false
				if ((fmf.NoNaNs || known.IsKnownNeverNaN) && known.CannotBeOrderedLessThanZero)
					return (pred == CmpPredicate.OGE) ? GetTrue(retTy) : GetFalse(retTy);
			case .UGE, .OLT:
				FPClassTest interested = .NegInf | .NegNormal | .NegSubnormal;
				let known = ComputeLHSClass(interested);

				// Positive or zero or nan X >= 0.0 --> true
				// Positive or zero or nan X <  0.0 --> false
				if (known.CannotBeOrderedLessThanZero)
					return (pred == CmpPredicate.UGE) ? GetTrue(retTy) : GetFalse(retTy);
			default:
				break;
			}
		}

		// If the comparison is with the result of a select instruction, check whether
		// comparing with either branch of the select always yields the same value.
		if (IsSelectInst(lhs) || IsSelectInst(rhs))
		{
			if (let v = ThreadCmpOverSelect(pred, lhs, rhs, q, maxRecurse))
				return v;
		}

		// If the comparison is with the result of a phi instruction, check whether
		// doing the compare with each incoming phi value yields a common result.
		if ((lhs is PHINode) || (rhs is PHINode))
		{
			if (let v = ThreadCmpOverPHI(pred, lhs, rhs, q, maxRecurse))
				return v;
		}

		return null;
	}

	/// Given operands for an FCmpInst, fold the result or return null.
	public static Value SimplifyFCmpInst(SameSignPredicate predicate, Value lhs, Value rhs, FastMathFlags fmf, SimplifyQuery q)
	{
		return SimplifyFCmpInst(predicate, lhs, rhs, fmf, q, cRecursionLimit);
	}

	static Value SimplifyWithOpsReplaced(Value v, Span<Replacement> ops, SimplifyQuery q, bool allowRefinement, List<Instruction> dropFlags,
		int maxRecurse)
	{
		var ops;
		var maxRecurse;
		for (let opAndRepOp in ops)
		{
			// We cannot replace a constant, and shouldn't even try.
			if (opAndRepOp.0 is Constant)
				return null;

			// Trivial replacement.
			if (v == opAndRepOp.0)
				return opAndRepOp.1;
		}

		if (maxRecurse-- == 0)
			return null;

		var inst = v as Instruction;
		if (inst == null)
			return null;

		// The arguments of a phi node might refer to a value from a previous
		// cycle iteration.
		if (inst is PHINode)
			return null;

		// Don't fold away llvm.is.constant checks based on assumptions.
		if (Match(inst, m_Intrinsic(.IsConstant)))
			return null;

		// Don't simplify freeze.
		if (IsFreezeInst(inst))
			return null;

		for (let opAndRepOp in ops)
		{
			// For vector types, the simplification must hold per-lane, so forbid
			// potentially cross-lane operations like shufflevector.
			if (opAndRepOp.0.mType.IsVector && (!IsNotCrossLaneOperation(inst)))
				return null;
		}

		// Replace Op with RepOp in instruction operands.
		let newOps = scope List<Value>();
		bool anyReplaced = false;
		for (let instOp in inst.Operands)
		{
			if (let newInstOp = SimplifyWithOpsReplaced(instOp, ops, q, allowRefinement, dropFlags, maxRecurse))
			{
				newOps.Add(newInstOp);
				anyReplaced = instOp != newInstOp;
			}
			else
				newOps.Add(instOp);

			// Bail out if any operand is undef and SimplifyQuery disables undef
			// simplification. Constant folding currently doesn't respect this option.
			if ((newOps.Back is UndefValue) && (!q.mCanUseUndef))
				return null;
		}

		if (!anyReplaced)
			return null;

		if (!allowRefinement)
		{
			// General InstSimplify functions may refine the result, e.g. by returning
			// a constant for a potentially poison value. To avoid this, implement only
			// a few non-refining but profitable transforms here.
			if (let bo = AsBinaryOperator(inst))
			{
				Opcode opcode = bo.mOpcode;
				// id op x -> x, x op id -> x
				// Exclude floats, because x op id may produce a different NaN value.
				if (!bo.mType.IsFPOrFPVector)
				{
					if (newOps[0] == ConstantExpr.BinOpIdentity(opcode, inst.mType))
						return newOps[1];
					if (newOps[1] == ConstantExpr.BinOpIdentity(opcode, inst.mType, true))
						return newOps[0];
				}

				// x & x -> x, x | x -> x
				if (((opcode == .And) || (opcode == .Or)) && (newOps[0] == newOps[1]))
				{
					// or disjoint x, x results in poison.
					if (let pdi = AsPossiblyDisjointInst(bo))
					{
						if (pdi.IsDisjoint)
						{
							if (dropFlags == null)
								return null;
							dropFlags.Add(bo);
						}
					}
					return newOps[0];
				}

				// x - x -> 0, x ^ x -> 0. This is non-refining, because x is non-poison
				// by assumption and this case never wraps, so nowrap flags can be
				// ignored.
				if (((opcode == .Sub) || (opcode == .Xor)) && (newOps[0] == newOps[1]) && AnyOf(ops, scope (rep) => newOps[0] == rep.1))
					return Constant.NullValue(inst.mType);

				// If we are substituting an absorber constant into a binop and extra
				// poison can't leak if we remove the select -- because both operands of
				// the binop are based on the same value -- then it may be safe to replace
				// the value with the absorber constant. Examples:
				// (Op == 0) ? 0 : (Op & -Op)            --> Op & -Op
				// (Op == 0) ? 0 : (Op * (binop Op, C))  --> Op * (binop Op, C)
				// (Op == -1) ? -1 : (Op | (binop C, Op) --> Op | (binop C, Op)
				let absorber = ConstantExpr.BinOpAbsorber(opcode, inst.mType);
				if (((newOps[0] == absorber) || (newOps[1] == absorber)) && AnyOf(ops, scope (rep) => ImpliesPoison(bo, rep.0)))
					return absorber;
			}

			if (let ii = AsIntrinsicInst(inst))
			{
				// `x == y ? 0 : ucmp(x, y)` where under the replacement y -> x,
				// `ucmp(x, x)` becomes `0`.
				if (((ii.IntrinsicID == .Scmp) || (ii.IntrinsicID == .Ucmp)) && (newOps[0] == newOps[1]))
				{
					if (ii.HasPoisonGeneratingAnnotations)
					{
						if (dropFlags == null)
							return null;

						dropFlags.Add(ii);
					}

					return ConstantInt.Get(inst.mType, 0);
				}
			}

			if (inst is GetElementPtrInst)
			{
				// getelementptr x, 0 -> x.
				// This never returns poison, even if inbounds is set.
				if ((newOps.Count == 2) && Match(newOps[1], m_Zero()))
					return newOps[0];
			}
		}
		else
		{
			// The simplification queries below may return the original value. Consider:
			//   %div = udiv i32 %arg, %arg2
			//   %mul = mul nsw i32 %div, %arg2
			//   %cmp = icmp eq i32 %mul, %arg
			//   %sel = select i1 %cmp, i32 %div, i32 undef
			// Replacing %arg by %mul, %div becomes "udiv i32 %mul, %arg2", which
			// simplifies back to %arg. This can only happen because %mul does not
			// dominate %div. To ensure a consistent return value contract, we make sure
			// that this case returns nullptr as well.
			Value PreventSelfSimplify(Value simplified)
			{
				return (simplified != v) ? simplified : null;
			}

			return PreventSelfSimplify(SimplifyInstructionWithOperands(inst, newOps, q, maxRecurse));
		}

		// If all operands are constant after substituting Op for RepOp then we can
		// constant fold the instruction.
		let constOps = scope List<Constant>();
		for (let newOp in newOps)
		{
			if (let constOp = newOp as Constant)
				constOps.Add(constOp);
			else
				return null;
		}

		// Consider:
		//   %cmp = icmp eq i32 %x, 2147483647
		//   %add = add nsw i32 %x, 1
		//   %sel = select i1 %cmp, i32 -2147483648, i32 %add
		//
		// We can't replace %sel with %add unless we strip away the flags (which
		// will be done in InstCombine).
		// TODO: This may be unsound, because it only catches some forms of
		// refinement.
		if (!allowRefinement)
		{
			if (CanCreatePoison((User)inst, dropFlags == null))
			{
				// abs cannot create poison if the value is known to never be int_min.
				{
					let ii = AsIntrinsicInst(inst);
					if ((ii != null) && (ii.IntrinsicID == .Abs))
					{
						if (!constOps[0].IsNotMinSignedValue)
							return null;
					}
					else
						return null;
				}
			}
			let res = ConstantFolding.ConstantFoldInstOperands(inst, constOps, q.mLayout, q.mLibrary, false);
			if ((dropFlags != null) && (res != null) && inst.HasPoisonGeneratingAnnotations)
				dropFlags.Add(inst);
			return res;
		}

		return ConstantFolding.ConstantFoldInstOperands(inst, constOps, q.mLayout, q.mLibrary, false);
	}

	static Value SimplifyWithOpReplaced(Value v, Value op, Value repOp, SimplifyQuery q, bool allowRefinement, List<Instruction> dropFlags,
		int maxRecurse)
	{
		return SimplifyWithOpsReplaced(v, scope Replacement[]((op, repOp)), q, allowRefinement, dropFlags, maxRecurse);
	}

	/// See if V simplifies when its operand Op is replaced with RepOp. If not,
	/// return null.
	/// AllowRefinement specifies whether the simplification can be a refinement
	/// (e.g. 0 instead of poison), or whether it needs to be strictly identical.
	/// Op and RepOp can be assumed to not be poison when determining refinement.
	///
	/// If DropFlags is passed, then the replacement result is only valid if
	/// poison-generating flags/metadata on those instructions are dropped. This
	/// is only useful in conjunction with AllowRefinement=false.
	public static Value SimplifyWithOpReplaced(Value v, Value op, Value repOp, SimplifyQuery q, bool allowRefinement,
		List<Instruction> dropFlags = null)
	{
		// If refinement is disabled, also disable undef simplifications (which are
		// always refinements) in SimplifyQuery.
		if (!allowRefinement)
			return SimplifyWithOpReplaced(v, op, repOp, q.WithoutUndef, allowRefinement, dropFlags, cRecursionLimit);
		return SimplifyWithOpReplaced(v, op, repOp, q, allowRefinement, dropFlags, cRecursionLimit);
	}

	/// Try to simplify a select instruction when its condition operand is an
	/// integer comparison where one operand of the compare is a constant.
	static Value SimplifySelectBitTest(Value trueVal, Value falseVal, Value x, APInt y, bool trueWhenUnset)
	{
		var x;
		APInt c = default;

		// (X & Y) == 0 ? X & ~Y : X  --> X
		// (X & Y) != 0 ? X & ~Y : X  --> X & ~Y
		if ((falseVal == x) && Match(trueVal, m_And(m_Specific(x), m_APInt(ref c))) && (y == (~c)))
			return trueWhenUnset ? falseVal : trueVal;

		// (X & Y) == 0 ? X : X & ~Y  --> X & ~Y
		// (X & Y) != 0 ? X : X & ~Y  --> X
		if ((trueVal == x) && Match(falseVal, m_And(m_Specific(x), m_APInt(ref c))) && (y == (~c)))
			return trueWhenUnset ? falseVal : trueVal;

		if (y.IsPowerOf2)
		{
			// (X & Y) == 0 ? X | Y : X  --> X | Y
			// (X & Y) != 0 ? X | Y : X  --> X
			if ((falseVal == x) && Match(trueVal, m_Or(m_Specific(x), m_APInt(ref c))) && (y == c))
			{
				// We can't return the or if it has the disjoint flag.
				if (trueWhenUnset && ((Instruction)trueVal).IsDisjoint)
					return null;
				return trueWhenUnset ? trueVal : falseVal;
			}

			// (X & Y) == 0 ? X : X | Y  --> X
			// (X & Y) != 0 ? X : X | Y  --> X | Y
			if ((trueVal == x) && Match(falseVal, m_Or(m_Specific(x), m_APInt(ref c))) && (y == c))
			{
				// We can't return the or if it has the disjoint flag.
				if ((!trueWhenUnset) && ((Instruction)falseVal).IsDisjoint)
					return null;
				return trueWhenUnset ? trueVal : falseVal;
			}
		}

		return null;
	}

	static Value SimplifyCmpSelOfMaxMin(Value cmpLHS, Value cmpRHS, SameSignPredicate pred, Value tVal, Value fVal)
	{
		var cmpLHS;
		var cmpRHS;
		var pred;
		var tVal;
		var fVal;
		// Canonicalize common cmp+sel operand as CmpLHS.
		if ((cmpRHS == tVal) || (cmpRHS == fVal))
		{
			Swap!(cmpLHS, cmpRHS);
			pred = SameSignPredicate(pred.Swapped);
		}

		// Canonicalize common cmp+sel operand as TVal.
		if (cmpLHS == fVal)
		{
			Swap!(tVal, fVal);
			pred = SameSignPredicate(pred.Inverse);
		}

		// A vector select may be shuffling together elements that are equivalent
		// based on the max/min/select relationship.
		var x = cmpLHS;
		var y = cmpRHS;
		bool peekedThroughSelectShuffle = false;
		let shuf = fVal as ShuffleVectorInst;
		if ((shuf != null) && shuf.IsSelect)
		{
			if (shuf.GetOperand(0) == y)
				fVal = shuf.GetOperand(1);
			else if (shuf.GetOperand(1) == y)
				fVal = shuf.GetOperand(0);
			else
				return null;
			peekedThroughSelectShuffle = true;
		}

		// (X pred Y) ? X : max/min(X, Y)
		let mmi = AsMinMaxIntrinsic(fVal);
		if ((mmi == null) || (tVal != x) || (!Match(fVal, m_c_MaxOrMin(m_Specific(x), m_Specific(y)))))
			return null;

		// (X >  Y) ? X : max(X, Y) --> max(X, Y)
		// (X >= Y) ? X : max(X, Y) --> max(X, Y)
		// (X <  Y) ? X : min(X, Y) --> min(X, Y)
		// (X <= Y) ? X : min(X, Y) --> min(X, Y)
		//
		// The equivalence allows a vector select (shuffle) of max/min and Y. Ex:
		// (X > Y) ? X : (Z ? max(X, Y) : Y)
		// If Z is true, this reduces as above, and if Z is false:
		// (X > Y) ? X : Y --> max(X, Y)
		CmpPredicate mmPred = mmi.MinMaxPredicate;
		if (mmPred == pred.Strict)
			return mmi;

		// Other transforms are not valid with a shuffle.
		if (peekedThroughSelectShuffle)
			return null;

		// (X == Y) ? X : max/min(X, Y) --> max/min(X, Y)
		if (pred == CmpPredicate.IEQ)
			return mmi;

		// (X != Y) ? X : max/min(X, Y) --> X
		if (pred == CmpPredicate.INE)
			return x;

		// (X <  Y) ? X : max(X, Y) --> X
		// (X <= Y) ? X : max(X, Y) --> X
		// (X >  Y) ? X : min(X, Y) --> X
		// (X >= Y) ? X : min(X, Y) --> X
		CmpPredicate invPred = pred.Inverse;
		if (mmPred == invPred.Strict)
			return x;

		return null;
	}

	/// An alternative way to test if a bit is set or not.
	/// uses e.g. sgt/slt or trunc instead of eq/ne.
	static Value SimplifySelectWithBitTest(Value condVal, Value trueVal, Value falseVal)
	{
		if (let res = CmpInstAnalysis.DecomposeBitTest(condVal))
			return SimplifySelectBitTest(trueVal, falseVal, res.mX, res.mMask, res.mPred == .IEQ);

		return null;
	}

	/// Try to simplify a select instruction when its condition operand is an
	/// integer equality or floating-point equivalence comparison.
	static Value SimplifySelectWithEquivalence(Span<Replacement> replacements, Value trueVal, Value falseVal, SimplifyQuery q, int maxRecurse)
	{
		var simplifiedFalseVal = SimplifyWithOpsReplaced(falseVal, replacements, q.WithoutUndef, false, null, maxRecurse);
		if (simplifiedFalseVal == null)
			simplifiedFalseVal = falseVal;

		var simplifiedTrueVal = SimplifyWithOpsReplaced(trueVal, replacements, q, true, null, maxRecurse);
		if (simplifiedTrueVal == null)
			simplifiedTrueVal = trueVal;

		if (simplifiedFalseVal == simplifiedTrueVal)
			return falseVal;

		return null;
	}

	/// Try to simplify a select instruction when its condition operand is an
	/// integer comparison.
	static Value SimplifySelectWithICmpCond(Value condVal, Value trueVal, Value falseVal, SimplifyQuery q, int maxRecurse)
	{
		var trueVal;
		var falseVal;
		SameSignPredicate pred = .();
		Value cmpLHS = null;
		Value cmpRHS = null;
		if (!Match(condVal, m_ICmp(ref pred, m_Value(ref cmpLHS), m_Value(ref cmpRHS))))
			return null;

		if (let v = SimplifyCmpSelOfMaxMin(cmpLHS, cmpRHS, pred, trueVal, falseVal))
			return v;

		// Canonicalize ne to eq predicate.
		if (pred == CmpPredicate.INE)
		{
			pred = SameSignPredicate(.IEQ);
			Swap!(trueVal, falseVal);
		}

		// Check for integer min/max with a limit constant:
		// X > MIN_INT ? X : MIN_INT --> X
		// X < MAX_INT ? X : MAX_INT --> X
		if (trueVal.mType.IsIntOrIntVector)
		{
			Value x = null;
			Value y = null;
			SelectPatternFlavor spf = MatchDecomposedSelectPattern((CmpInst)condVal, trueVal, falseVal, ref x, ref y).mFlavor;
			if (SelectPatternResult.IsMinOrMax(spf) && (pred == GetMinMaxPred(spf)))
			{
				var limitC = GetMinMaxLimit(GetInverseMinMaxFlavor(spf), x.mType.ScalarSizeInBits);
				if (Match(y, m_SpecificInt(limitC)))
					return x;
			}
		}

		if ((pred == CmpPredicate.IEQ) && Match(cmpRHS, m_Zero()))
		{
			Value x = null;
			APInt y = default;
			if (Match(cmpLHS, m_And(m_Value(ref x), m_APInt(ref y))))
			{
				if (let v = SimplifySelectBitTest(trueVal, falseVal, x, y, true))
					return v;
			}

			// Test for a bogus zero-shift-guard-op around funnel-shift or rotate.
			Value shAmt = null;
			let isFsh = m_CombineOr(m_FShl(m_Value(ref x), m_Value(), m_Value(ref shAmt)), m_FShr(m_Value(), m_Value(ref x), m_Value(ref shAmt)));
			// (ShAmt == 0) ? fshl(X, *, ShAmt) : X --> X
			// (ShAmt == 0) ? fshr(*, X, ShAmt) : X --> X
			if (Match(trueVal, isFsh) && (falseVal == x) && (cmpLHS == shAmt))
				return x;

			// Test for a zero-shift-guard-op around rotates. These are used to
			// avoid UB from oversized shifts in raw IR rotate patterns, but the
			// intrinsics do not have that problem.
			// We do not allow this transform for the general funnel shift case because
			// that would not preserve the poison safety of the original code.
			let isRotate = m_CombineOr(m_FShl(m_Value(ref x), m_Deferred(ref x), m_Value(ref shAmt)),
				m_FShr(m_Value(ref x), m_Deferred(ref x), m_Value(ref shAmt)));
			// (ShAmt == 0) ? X : fshl(X, X, ShAmt) --> fshl(X, X, ShAmt)
			// (ShAmt == 0) ? X : fshr(X, X, ShAmt) --> fshr(X, X, ShAmt)
			if (Match(falseVal, isRotate) && (trueVal == x) && (cmpLHS == shAmt) && (pred == CmpPredicate.IEQ))
				return falseVal;

			// X == 0 ? abs(X) : -abs(X) --> -abs(X)
			// X == 0 ? -abs(X) : abs(X) --> abs(X)
			if (Match(trueVal, m_Intrinsic(.Abs, m_Specific(cmpLHS))) && Match(falseVal, m_Neg(m_Intrinsic(.Abs, m_Specific(cmpLHS)))))
				return falseVal;
			if (Match(trueVal, m_Neg(m_Intrinsic(.Abs, m_Specific(cmpLHS)))) && Match(falseVal, m_Intrinsic(.Abs, m_Specific(cmpLHS))))
				return falseVal;
		}

		// If we have a scalar equality comparison, then we know the value in one of
		// the arms of the select. See if substituting this value into the arm and
		// simplifying the result yields the same value as the other arm.
		if (pred == CmpPredicate.IEQ)
		{
			if (cmpLHS.mType.IsIntOrIntVector || Loads.CanReplacePointersIfEqual(cmpLHS, cmpRHS, q.mLayout))
			{
				if (let v = SimplifySelectWithEquivalence(scope Replacement[]((cmpLHS, cmpRHS)), trueVal, falseVal, q, maxRecurse))
					return v;
			}
			if (cmpLHS.mType.IsIntOrIntVector || Loads.CanReplacePointersIfEqual(cmpRHS, cmpLHS, q.mLayout))
			{
				if (let v = SimplifySelectWithEquivalence(scope Replacement[]((cmpRHS, cmpLHS)), trueVal, falseVal, q, maxRecurse))
					return v;
			}

			Value x = null;
			Value y = null;
			// select((X | Y) == 0 ?  X : 0) --> 0 (commuted 2 ways)
			if (Match(cmpLHS, m_Or(m_Value(ref x), m_Value(ref y))) && Match(cmpRHS, m_Zero()))
			{
				// (X | Y) == 0 implies X == 0 and Y == 0.
				if (let v = SimplifySelectWithEquivalence(scope Replacement[]((x, cmpRHS), (y, cmpRHS)), trueVal, falseVal, q, maxRecurse))
					return v;
			}

			// select((X & Y) == -1 ?  X : -1) --> -1 (commuted 2 ways)
			if (Match(cmpLHS, m_And(m_Value(ref x), m_Value(ref y))) && Match(cmpRHS, m_AllOnes()))
			{
				// (X & Y) == -1 implies X == -1 and Y == -1.
				if (let v = SimplifySelectWithEquivalence(scope Replacement[]((x, cmpRHS), (y, cmpRHS)), trueVal, falseVal, q, maxRecurse))
					return v;
			}
		}

		return null;
	}

	/// Try to simplify a select instruction when its condition operand is a
	/// floating-point comparison.
	static Value SimplifySelectWithFCmp(Value cond, Value t, Value f, SimplifyQuery q, int maxRecurse)
	{
		var t;
		var f;
		SameSignPredicate pred = .();
		Value cmpLHS = null;
		Value cmpRHS = null;
		if (!Match(cond, m_FCmp(ref pred, m_Value(ref cmpLHS), m_Value(ref cmpRHS))))
			return null;
		let inst = (CmpInst)cond;

		bool isEquiv = inst.IsEquivalence();
		if (inst.IsEquivalence(true))
		{
			Swap!(t, f);
			pred = SameSignPredicate(pred.Inverse);
			isEquiv = true;
		}

		// This transforms is safe if at least one operand is known to not be zero.
		// Otherwise, the select can change the sign of a zero operand.
		if (isEquiv)
		{
			if (let v = SimplifySelectWithEquivalence(scope Replacement[]((cmpLHS, cmpRHS)), t, f, q, maxRecurse))
				return v;
			if (let v = SimplifySelectWithEquivalence(scope Replacement[]((cmpRHS, cmpLHS)), t, f, q, maxRecurse))
				return v;
		}

		// Canonicalize CmpLHS to be T, and CmpRHS to be F, if they're swapped.
		if ((cmpLHS == f) && (cmpRHS == t))
			Swap!(cmpLHS, cmpRHS);

		if ((cmpLHS != t) || (cmpRHS != f))
			return null;

		// This transform is also safe if we do not have (do not care about) -0.0.
		if ((q.mContext != null) && IsFPMathOperator(q.mContext) && q.mContext.HasNoSignedZeros)
		{
			// (T == F) ? T : F --> F
			if (pred == CmpPredicate.OEQ)
				return f;

			// (T != F) ? T : F --> T
			if (pred == CmpPredicate.UNE)
				return t;
		}

		return null;
	}

	/// Look for the following pattern and simplify %to_fold to %identicalPhi.
	/// Here %phi, %to_fold and %phi.next perform the same functionality as
	/// %identicalPhi and hence the select instruction %to_fold can be folded
	/// into %identicalPhi.
	///
	/// BB1:
	///   %identicalPhi = phi [ X, %BB0 ], [ %identicalPhi.next, %BB1 ]
	///   %phi = phi [ X, %BB0 ], [ %phi.next, %BB1 ]
	///   ...
	///   %identicalPhi.next = select %cmp, %val, %identicalPhi
	///                      (or select %cmp, %identicalPhi, %val)
	///   %to_fold = select %cmp2, %identicalPhi, %phi
	///   %phi.next = select %cmp, %val, %to_fold
	///             (or select %cmp, %to_fold, %val)
	///
	/// Prove that %phi and %identicalPhi are the same by induction:
	///
	/// Base case: Both %phi and %identicalPhi are equal on entry to the loop.
	/// Inductive case:
	/// Suppose %phi and %identicalPhi are equal at iteration i.
	/// We look at their values at iteration i+1 which are %phi.next and
	/// %identicalPhi.next. They would have become different only when %cmp is
	/// false and the corresponding values %to_fold and %identicalPhi differ
	/// (similar reason for the other "or" case in the bracket).
	///
	/// The only condition when %to_fold and %identicalPh could differ is when %cmp2
	/// is false and %to_fold is %phi, which contradicts our inductive hypothesis
	/// that %phi and %identicalPhi are equal. Thus %phi and %identicalPhi are
	/// always equal at iteration i+1.
	public static bool IsSelectWithIdenticalPHI(PHINode pn, PHINode identicalPN)
	{
		var pn;
		var identicalPN;
		if (pn.mParent != identicalPN.mParent)
			return false;
		if (pn.NumIncoming != 2)
			return false;

		// Check that only the backedge incoming value is different.
		int diffVals = 0;
		BasicBlock diffValBB = null;
		for (int i = 0; i < 2; i++)
		{
			let predBB = pn.GetIncomingBlock(i);
			if (pn.GetIncomingValue(i) != identicalPN.GetValueFor(predBB))
			{
				diffVals++;
				diffValBB = predBB;
			}
		}
		if (diffVals != 1)
			return false;
		// Now check that the backedge incoming values are two select
		// instructions with the same condition. Either their true
		// values are the same, or their false values are the same.
		var si = AsSelectInst(pn.GetValueFor(diffValBB));
		var identicalSI = AsSelectInst(identicalPN.GetValueFor(diffValBB));
		if ((si == null) || (identicalSI == null))
			return false;
		if (si.GetOperand(0) != identicalSI.GetOperand(0))
			return false;

		Instruction siOtherVal = null;
		Value identicalSIOtherVal = null;
		if (si.GetOperand(1) == identicalSI.GetOperand(1))
		{
			siOtherVal = AsSelectInst(si.GetOperand(2));
			identicalSIOtherVal = identicalSI.GetOperand(2);
		}
		else if (si.GetOperand(2) == identicalSI.GetOperand(2))
		{
			siOtherVal = AsSelectInst(si.GetOperand(1));
			identicalSIOtherVal = identicalSI.GetOperand(1);
		}
		else
			return false;

		// Now check that the other values in select, i.e., %to_fold and
		// %identicalPhi, are essentially the same value.
		if ((siOtherVal == null) || (identicalSIOtherVal != identicalPN))
			return false;
		if ((!((siOtherVal.GetOperand(1) == identicalPN) && (siOtherVal.GetOperand(2) == pn))) &&
			(!((siOtherVal.GetOperand(1) == pn) && (siOtherVal.GetOperand(2) == identicalPN))))
			return false;
		return true;
	}

	/// Given operands for a SelectInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifySelectInst(Value cond, Value trueVal, Value falseVal, SimplifyQuery q, int maxRecurse)
	{
		var cond;
		var trueVal;
		var falseVal;
		if (let condC = cond as Constant)
		{
			if (let trueC = trueVal as Constant)
			{
				if (let falseC = falseVal as Constant)
				{
					if (let c = ConstantFold.FoldSelect(condC, trueC, falseC))
						return c;
				}
			}

			// select poison, X, Y -> poison
			if (condC is PoisonValue)
				return PoisonValue.Get(trueVal.mType);

			// select undef, X, Y -> X or Y
			if (q.IsUndefValue(condC))
				return (falseVal is Constant) ? falseVal : trueVal;

			// select true,  X, Y --> X
			// select false, X, Y --> Y
			// For vectors, allow undef/poison elements in the condition to match the
			// defined elements, so we can eliminate the select.
			if (Match(condC, m_One()))
				return trueVal;
			if (Match(condC, m_Zero()))
				return falseVal;
		}

		if (cond.mType == trueVal.mType)
		{
			// select i1 Cond, i1 true, i1 false --> i1 Cond
			if (Match(trueVal, m_One()) && Match(falseVal, m_ZeroInt()))
				return cond;

			// (X && Y) ? X : Y --> Y (commuted 2 ways)
			if (Match(cond, m_c_LogicalAnd(m_Specific(trueVal), m_Specific(falseVal))))
				return falseVal;

			// (X || Y) ? X : Y --> X (commuted 2 ways)
			if (Match(cond, m_c_LogicalOr(m_Specific(trueVal), m_Specific(falseVal))))
				return trueVal;

			// (X || Y) ? false : X --> false (commuted 2 ways)
			if (Match(cond, m_c_LogicalOr(m_Specific(falseVal), m_Value())) && Match(trueVal, m_ZeroInt()))
				return ConstantInt.False(cond.mType);

			// Match patterns that end in logical-and.
			if (Match(falseVal, m_ZeroInt()))
			{
				// !(X || Y) && X --> false (commuted 2 ways)
				if (Match(cond, m_Not(m_c_LogicalOr(m_Specific(trueVal), m_Value()))))
					return ConstantInt.False(cond.mType);
				// X && !(X || Y) --> false (commuted 2 ways)
				if (Match(trueVal, m_Not(m_c_LogicalOr(m_Specific(cond), m_Value()))))
					return ConstantInt.False(cond.mType);

				// (X || Y) && Y --> Y (commuted 2 ways)
				if (Match(cond, m_c_LogicalOr(m_Specific(trueVal), m_Value())))
					return trueVal;
				// Y && (X || Y) --> Y (commuted 2 ways)
				if (Match(trueVal, m_c_LogicalOr(m_Specific(cond), m_Value())))
					return cond;

				// (X || Y) && (X || !Y) --> X (commuted 8 ways)
				Value x = null;
				Value y = null;
				if (Match(cond, m_c_LogicalOr(m_Value(ref x), m_Not(m_Value(ref y)))) && Match(trueVal, m_c_LogicalOr(m_Specific(x), m_Specific(y))))
					return x;
				if (Match(trueVal, m_c_LogicalOr(m_Value(ref x), m_Not(m_Value(ref y)))) && Match(cond, m_c_LogicalOr(m_Specific(x), m_Specific(y))))
					return x;
			}

			// Match patterns that end in logical-or.
			if (Match(trueVal, m_One()))
			{
				// !(X && Y) || X --> true (commuted 2 ways)
				if (Match(cond, m_Not(m_c_LogicalAnd(m_Specific(falseVal), m_Value()))))
					return ConstantInt.True(cond.mType);
				// X || !(X && Y) --> true (commuted 2 ways)
				if (Match(falseVal, m_Not(m_c_LogicalAnd(m_Specific(cond), m_Value()))))
					return ConstantInt.True(cond.mType);

				// (X && Y) || Y --> Y (commuted 2 ways)
				if (Match(cond, m_c_LogicalAnd(m_Specific(falseVal), m_Value())))
					return falseVal;
				// Y || (X && Y) --> Y (commuted 2 ways)
				if (Match(falseVal, m_c_LogicalAnd(m_Specific(cond), m_Value())))
					return cond;
			}
		}

		// select ?, X, X -> X
		if (trueVal == falseVal)
			return trueVal;

		if (cond == trueVal)
		{
			// select i1 X, i1 X, i1 false --> X (logical-and)
			if (Match(falseVal, m_ZeroInt()))
				return cond;
			// select i1 X, i1 X, i1 true --> true
			if (Match(falseVal, m_One()))
				return ConstantInt.True(cond.mType);
		}
		if (cond == falseVal)
		{
			// select i1 X, i1 true, i1 X --> X (logical-or)
			if (Match(trueVal, m_One()))
				return cond;
			// select i1 X, i1 false, i1 X --> false
			if (Match(trueVal, m_ZeroInt()))
				return ConstantInt.False(cond.mType);
		}

		// If the true or false value is poison, we can fold to the other value.
		// If the true or false value is undef, we can fold to the other value as
		// long as the other value isn't poison.
		// select ?, poison, X -> X
		// select ?, undef,  X -> X
		if ((trueVal is PoisonValue) || (q.IsUndefValue(trueVal) && ImpliesPoison(falseVal, cond)))
			return falseVal;
		// select ?, X, poison -> X
		// select ?, X, undef  -> X
		if ((falseVal is PoisonValue) || (q.IsUndefValue(falseVal) && ImpliesPoison(trueVal, cond)))
			return trueVal;

		// Deal with partial undef vector constants: select ?, VecC, VecC' --> VecC''
		Constant trueC = null;
		Constant falseC = null;
		if (trueVal.mType.IsFixedVector && Match(trueVal, m_Constant(ref trueC)) && Match(falseVal, m_Constant(ref falseC)))
		{
			int numElts = (int)trueC.mType.NumElements;
			let newC = scope List<Constant>();
			for (int i = 0; i != numElts; i++)
			{
				// Bail out on incomplete vector constants.
				let tEltC = trueC.GetAggregateElement(i);
				let fEltC = falseC.GetAggregateElement(i);
				if ((tEltC == null) || (fEltC == null))
					break;

				// If the elements match (undef or not), that value is the result. If only
				// one element is undef, choose the defined element as the safe result.
				if (tEltC == fEltC)
					newC.Add(tEltC);
				else if ((tEltC is PoisonValue) || (q.IsUndefValue(tEltC) && IsGuaranteedNotToBePoison(fEltC)))
					newC.Add(fEltC);
				else if ((fEltC is PoisonValue) || (q.IsUndefValue(fEltC) && IsGuaranteedNotToBePoison(tEltC)))
					newC.Add(tEltC);
				else
					break;
			}
			if (newC.Count == numElts)
				return ConstantAggregate.Get(newC);
		}

		if (let v = SimplifySelectWithICmpCond(cond, trueVal, falseVal, q, maxRecurse))
			return v;

		if (let v = SimplifySelectWithBitTest(cond, trueVal, falseVal))
			return v;

		if (let v = SimplifySelectWithFCmp(cond, trueVal, falseVal, q, maxRecurse))
			return v;

		bool? imp = IsImpliedByDomCondition(cond, q.mContext, q.mLayout);
		if (imp.HasValue)
			return imp.Value ? trueVal : falseVal;
		// Look for same PHIs in the true and false values.
		if (let truePHI = trueVal as PHINode)
		{
			if (let falsePHI = falseVal as PHINode)
			{
				if (IsSelectWithIdenticalPHI(truePHI, falsePHI))
					return falseVal;
				if (IsSelectWithIdenticalPHI(falsePHI, truePHI))
					return trueVal;
			}
		}
		return null;
	}

	/// Given operands for a SelectInst, fold the result or return null.
	public static Value SimplifySelectInst(Value cond, Value trueVal, Value falseVal, SimplifyQuery q)
	{
		return SimplifySelectInst(cond, trueVal, falseVal, q, cRecursionLimit);
	}

	/// A getelementptr over constants for source types that constant expressions do not take.
	static Constant FoldUnsupportedGEP(Constant pointer, IRType type, Span<Value> indices)
	{
		if (indices.IsEmpty)
			return pointer;
		if (pointer is PoisonValue)
			return PoisonValue.Get(type);
		if (pointer is UndefValue)
			return UndefValue.Get(type);
		if (!AllOf(indices, scope (index) => ((Constant)index).IsNullValue || (index is UndefValue)))
			return null;
		return (type.IsVector && !pointer.mType.IsVector) ? pointer.Context.GetSplat(type, pointer) : pointer;
	}

	/// Given operands for an GetElementPtrInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyGEPInst(IRType srcTy, Value ptr, Span<Value> indices, GEPNoWrapFlags nw, SimplifyQuery q, int unused)
	{
		var ptr;
		var indices;
		// The type of the GEP pointer operand.
		int as_ = ptr.mType.ScalarType.AddressSpace;

		// getelementptr P -> P.
		if (indices.IsEmpty)
			return ptr;

		// Compute the (pointer) type returned by the GEP instruction.
		let lastType = GetElementPtrInst.GetTypeAtIndices(srcTy, indices);
		var gepTy = ptr.mType;
		if (!gepTy.IsVector)
		{
			for (let op in indices)
			{
				// If one of the operands is a vector, the result type is a vector of
				// pointers. All vector operands must have the same number of elements.
				if (let vt = op.mType.AsVector)
				{
					gepTy = IRType.Vector(gepTy, vt.ElementCount);
					break;
				}
			}
		}

		// All-zero GEP is a no-op, unless it performs a vector splat.
		if ((ptr.mType == gepTy) && AllOf(indices, scope (value) => Match(value, m_Zero())))
			return ptr;

		// getelementptr poison, idx -> poison
		// getelementptr baseptr, poison -> poison
		if ((ptr is PoisonValue) || AnyOf(indices, scope (value) => value is PoisonValue))
			return PoisonValue.Get(gepTy);

		// getelementptr undef, idx -> undef
		if (q.IsUndefValue(ptr))
			return UndefValue.Get(gepTy);

		bool isScalableVec = srcTy.IsScalable || AnyOf(indices, scope (v) => v.mType.IsScalableVector);

		if (indices.Length == 1)
		{
			let ty = srcTy;
			if ((!isScalableVec) && ty.IsSized)
			{
				Value p = null;
				uint64 c = 0;
				uint64 tyAllocSize = q.mLayout.TypeAllocSize(ty);
				// getelementptr P, N -> P if P points to a type of zero size.
				if ((tyAllocSize == 0) && (ptr.mType == gepTy))
					return ptr;

				// The following transforms are only safe if the ptrtoint cast
				// doesn't truncate the address of the pointers. The non-address bits
				// must be the same, as the underlying objects are the same.
				if (indices[0].mType.ScalarSizeInBits >= q.mLayout.IndexBits(as_))
				{
					bool CanSimplify()
					{
						return (p.mType == gepTy) && (GetUnderlyingObject(p) == GetUnderlyingObject(ptr));
					}
					// getelementptr V, (sub P, V) -> P if P points to a type of size 1.
					if ((tyAllocSize == 1) && Match(indices[0], m_Sub(m_PtrToIntOrAddr(m_Value(ref p)), m_PtrToIntOrAddr(m_Specific(ptr)))) &&
						CanSimplify())
						return p;

					// getelementptr V, (ashr (sub P, V), C) -> P if P points to a type of
					// size 1 << C.
					if (Match(indices[0],
						m_AShr(m_Sub(m_PtrToIntOrAddr(m_Value(ref p)), m_PtrToIntOrAddr(m_Specific(ptr))), m_ConstantInt(ref c))) &&
						(tyAllocSize == (1 << ((int)c))) && CanSimplify())
						return p;

					// getelementptr V, (sdiv (sub P, V), C) -> P if P points to a type of
					// size C.
					if (Match(indices[0],
						m_SDiv(m_Sub(m_PtrToIntOrAddr(m_Value(ref p)), m_PtrToIntOrAddr(m_Specific(ptr))), m_SpecificInt(tyAllocSize))) &&
						CanSimplify())
						return p;
				}
			}
		}

		if ((!isScalableVec) && (q.mLayout.TypeAllocSize(lastType) == 1) && AllOf(indices.DropBack(1), scope (value) => Match(value, m_Zero())))
		{
			int idxWidth = q.mLayout.IndexBits(ptr.mType.AddressSpace);
			if (q.mLayout.TypeSizeInBits(indices.Back.mType) == idxWidth)
			{
				var basePtrOffset = APInt(idxWidth, 0);
				var strippedBasePtr = ptr.StripAndAccumulateConstantOffsets(q.mLayout, ref basePtrOffset, false);

				// Avoid creating inttoptr of zero here: While LLVMs treatment of
				// inttoptr is generally conservative, this particular case is folded to
				// a null pointer, which will have incorrect provenance.
				// gep (gep V, C), (sub 0, V) -> C
				if (Match(indices.Back, m_Neg(m_PtrToInt(m_Specific(strippedBasePtr)))) && (!basePtrOffset.IsZero))
				{
					let ci = ConstantInt.Get(gepTy.mContext, basePtrOffset);
					return ConstantExpr.IntToPtr(ci, gepTy);
				}
				// gep (gep V, C), (xor V, -1) -> C-1
				if (Match(indices.Back, m_Xor(m_PtrToInt(m_Specific(strippedBasePtr)), m_AllOnes())) && (!basePtrOffset.IsOne))
				{
					let ci = ConstantInt.Get(gepTy.mContext, basePtrOffset - APInt(basePtrOffset.Width, 1));
					return ConstantExpr.IntToPtr(ci, gepTy);
				}
			}
		}

		// Check to see if this is constant foldable.
		if ((!(ptr is Constant)) || (!AllOf(indices, scope (value) => value is Constant)))
			return null;

		if (!ConstantExpr.IsSupportedGetElementPtr(srcTy))
			return FoldUnsupportedGEP((Constant)ptr, gepTy, indices);

		let constants = scope List<Constant>();
		for (let index in indices)
			constants.Add((Constant)index);
		let ce = ConstantExpr.GetElementPtr(srcTy, (Constant)ptr, constants, nw);
		return ConstantFolding.ConstantFoldConstant(ce, q.mLayout);
	}

	/// Given operands for a GetElementPtrInst, fold the result or return null.
	public static Value SimplifyGEPInst(IRType srcTy, Value ptr, Span<Value> indices, GEPNoWrapFlags nw, SimplifyQuery q)
	{
		return SimplifyGEPInst(srcTy, ptr, indices, nw, q, cRecursionLimit);
	}

	/// Given operands for an InsertValueInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyInsertValueInst(Value agg, Value val, Span<uint32> idxs, SimplifyQuery q, int unused)
	{
		if (let cAgg = agg as Constant)
		{
			if (let cVal = val as Constant)
				return ConstantFold.FoldInsertValue(cAgg, cVal, idxs);
		}

		// insertvalue x, poison, n -> x
		// insertvalue x, undef, n -> x if x cannot be poison
		if ((val is PoisonValue) || (q.IsUndefValue(val) && IsGuaranteedNotToBePoison(agg)))
			return agg;

		// insertvalue x, (extractvalue y, n), n
		if (var ev = AsExtractValueInst(val))
		{
			if ((ev.GetOperand(0).mType == agg.mType) && ((Span<uint32>)ev.mIndices).SequenceEqual(idxs))
			{
				// insertvalue poison, (extractvalue y, n), n -> y
				// insertvalue undef, (extractvalue y, n), n -> y if y cannot be poison
				if ((agg is PoisonValue) || (q.IsUndefValue(agg) && IsGuaranteedNotToBePoison(ev.GetOperand(0))))
					return ev.GetOperand(0);

				// insertvalue y, (extractvalue y, n), n -> y
				if (agg == ev.GetOperand(0))
					return agg;
			}
		}

		return null;
	}

	/// Given operands for an InsertValueInst, fold the result or return null.
	public static Value SimplifyInsertValueInst(Value agg, Value val, Span<uint32> idxs, SimplifyQuery q)
	{
		return SimplifyInsertValueInst(agg, val, idxs, q, cRecursionLimit);
	}

	/// Given operands for an InsertElement, fold the result or return null.
	public static Value SimplifyInsertElementInst(Value vec, Value val, Value idx, SimplifyQuery q)
	{
		var vec;
		var idx;
		// Try to constant fold.
		let vecC = vec as Constant;
		let valC = val as Constant;
		let idxC = idx as Constant;
		if ((vecC != null) && (valC != null) && (idxC != null))
			return ConstantExpr.InsertElement(vecC, valC, idxC);

		// For fixed-length vector, fold into poison if index is out of bounds.
		if (let ci = idx as ConstantInt)
		{
			if (vec.mType.IsFixedVector && ci.Uge((uint64)((int)vec.mType.NumElements)))
				return PoisonValue.Get(vec.mType);
		}

		// If index is undef, it might be out of bounds (see above case)
		if (q.IsUndefValue(idx))
			return PoisonValue.Get(vec.mType);

		// If the scalar is poison, or it is undef and there is no risk of
		// propagating poison from the vector value, simplify to the vector value.
		if ((val is PoisonValue) || (q.IsUndefValue(val) && IsGuaranteedNotToBePoison(vec)))
			return vec;

		// Inserting the splatted value into a constant splat does nothing.
		if ((vecC != null) && (valC != null) && (vecC.GetSplatValue() == valC))
			return vec;

		// If we are extracting a value from a vector, then inserting it into the same
		// place, that's the input vector:
		// insertelt Vec, (extractelt Vec, Idx), Idx --> Vec
		if (Match(val, m_ExtractElt(m_Specific(vec), m_Specific(idx))))
			return vec;

		return null;
	}

	/// Given operands for an ExtractValueInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyExtractValueInst(Value agg, Span<uint32> idxs, SimplifyQuery unused, int unused)
	{
		if (let cAgg = agg as Constant)
			return ConstantFold.FoldExtractValue(cAgg, idxs);

		// extractvalue x, (insertvalue y, elt, n), n -> elt
		int numIdxs = idxs.Length;
		for (var ivi = AsInsertValueInst(agg); ivi != null; ivi = AsInsertValueInst(ivi.GetOperand(0)))
		{
			let insertValueIdxs = ivi.mIndices;
			int numInsertValueIdxs = insertValueIdxs.Length;
			int numCommonIdxs = Math.Min(numInsertValueIdxs, numIdxs);
			if (((Span<uint32>)insertValueIdxs).Slice(0, numCommonIdxs).SequenceEqual(idxs.Slice(0, numCommonIdxs)))
			{
				if (numIdxs == numInsertValueIdxs)
					return ivi.GetOperand(1);
				break;
			}
		}

		// Simplify umul_with_overflow where one operand is 1.
		Value v = null;
		if ((idxs.Length == 1) &&
			(Match(agg, m_Intrinsic(.UmulWithOverflow, m_Value(ref v), m_One())) ||
			Match(agg, m_Intrinsic(.UmulWithOverflow, m_One(), m_Value(ref v)))))
		{
			if (idxs[0] == 0)
				return v;
			return GetFalse(CmpInst.ResultType(v.mType));
		}

		return null;
	}

	/// Given operands for an ExtractValueInst, fold the result or return null.
	public static Value SimplifyExtractValueInst(Value agg, Span<uint32> idxs, SimplifyQuery q)
	{
		return SimplifyExtractValueInst(agg, idxs, q, cRecursionLimit);
	}

	/// Given operands for an ExtractElementInst, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyExtractElementInst(Value vec, Value idx, SimplifyQuery q, int unused)
	{
		let vecVTy = vec.mType;
		if (let cVec = vec as Constant)
		{
			if (let cIdx = idx as Constant)
				return ConstantExpr.ExtractElement(cVec, cIdx);

			if (q.IsUndefValue(vec))
				return UndefValue.Get(vecVTy.ElementType);
		}

		// An undef extract index can be arbitrarily chosen to be an out-of-range
		// index value, which would result in the instruction being poison.
		if (q.IsUndefValue(idx))
			return PoisonValue.Get(vecVTy.ElementType);

		// If extracting a specified index from the vector, see if we can recursively
		// find a previously computed scalar that was inserted into the vector.
		if (let idxC = idx as ConstantInt)
		{
			// For fixed-length vector, fold into undef if index is out of bounds.
			int minNumElts = vecVTy.ElementCount;
			if (vecVTy.IsFixedVector && idxC.mValue.UGe((uint64)minNumElts))
				return PoisonValue.Get(vecVTy.ElementType);
			// Handle case where an element is extracted from a splat.
			if (idxC.mValue.ULt((uint64)minNumElts))
			{
				if (let splat = GetSplatValue(vec))
					return splat;
			}
			if (let elt = FindScalarElement(vec, (int)idxC.ZExtValue))
				return elt;
		}
		else
		{
			// extractelt x, (insertelt y, elt, n), n -> elt
			// If the possibly-variable indices are trivially known to be equal
			// (because they are the same operand) then use the value that was
			// inserted directly.
			let ie = AsInsertElementInst(vec);
			if ((ie != null) && (ie.GetOperand(2) == idx))
				return ie.GetOperand(1);

			// The index is not relevant if our vector is a splat.
			if (let splat = GetSplatValue(vec))
				return splat;
		}
		return null;
	}

	/// Given operands for an ExtractElementInst, fold the result or return null.
	public static Value SimplifyExtractElementInst(Value vec, Value idx, SimplifyQuery q)
	{
		return SimplifyExtractElementInst(vec, idx, q, cRecursionLimit);
	}

	/// See if we can fold the given phi. If not, returns null.
	static Value SimplifyPHINode(PHINode pn, Span<Value> incomingValues, SimplifyQuery q)
	{
		// WARNING: no matter how worthwhile it may seem, we can not perform PHI CSE
		//          here, because the PHI we may succeed simplifying to was not
		//          def-reachable from the original PHI!
		// If all of the PHI's incoming values are the same then replace the PHI node
		// with the common value.
		Value commonValue = null;
		bool hasPoisonInput = false;
		bool hasUndefInput = false;
		for (let incoming in incomingValues)
		{
			// If the incoming value is the phi node itself, it can safely be skipped.
			if (incoming == pn)
				continue;
			if (incoming is PoisonValue)
			{
				hasPoisonInput = true;
				continue;
			}
			if (q.IsUndefValue(incoming))
			{
				// Remember that we saw an undef value, but otherwise ignore them.
				hasUndefInput = true;
				continue;
			}
			if ((commonValue != null) && (incoming != commonValue))
				return null;
			// Not the same, bail out.
			commonValue = incoming;
		}

		// If CommonValue is null then all of the incoming values were either undef,
		// poison or equal to the phi node itself.
		if (commonValue == null)
			return hasUndefInput ? UndefValue.Get(pn.mType) : PoisonValue.Get(pn.mType);

		if (hasPoisonInput || hasUndefInput)
		{
			// If we have a PHI node like phi(X, undef, X), where X is defined by some
			// instruction, we cannot return X as the result of the PHI node unless it
			// dominates the PHI block.
			if (!ValueDominatesPHI(commonValue, pn, q.mTree))
				return null;

			// Make sure we do not replace an undef value with poison.
			if (hasUndefInput && (!IsGuaranteedNotToBePoison(commonValue, q.mAssumptions, q.mContext, q.mTree)))
				return null;
			return commonValue;
		}

		return commonValue;
	}

	static Value SimplifyCastInst(Opcode castOpc, Value op, IRType ty, SimplifyQuery q, int maxRecurse)
	{
		var q;
		if (let c = op as Constant)
			return ConstantFolding.ConstantFoldCastOperand(castOpc, c, ty, q.mLayout);

		if (let ci = AsCastInst(op))
		{
			let src = ci.GetOperand(0);
			let srcTy = src.mType;
			let midTy = ci.mType;
			let dstTy = ty;
			if (src.mType == ty)
			{
				Opcode firstOp = ci.mOpcode;
				Opcode secondOp = (Opcode)castOpc;
				if (ConstantFold.CombineCasts(firstOp, secondOp, srcTy, midTy, dstTy, let combined, q.mLayout) && (combined == .BitCast))
					return src;
			}
		}

		// bitcast x -> x
		if (castOpc == .BitCast)
		{
			if (op.mType == ty)
				return op;
		}

		// ptrtoint (ptradd (Ptr, X - ptrtoint(Ptr))) -> X
		Value ptr = null;
		Value x = null;
		if (((castOpc == .PtrToInt) || (castOpc == .PtrToAddr)) &&
			Match(op, m_PtrAdd(m_Value(ref ptr), m_Sub(m_Value(ref x), m_PtrToIntOrAddr(m_Deferred(ref ptr))))) && (x.mType == ty) &&
			(ty == q.mLayout.GetIndexType(ptr.mType)))
			return x;

		return null;
	}

	/// Given operands for a CastInst, fold the result or return null.
	public static Value SimplifyCastInst(Opcode castOpc, Value op, IRType ty, SimplifyQuery q)
	{
		return SimplifyCastInst(castOpc, op, ty, q, cRecursionLimit);
	}

	/// For the given destination element of a shuffle, peek through shuffles to
	/// match a root vector source operand that contains that element in the same
	/// vector lane (ie, the same mask index), so we can eliminate the shuffle(s).
	static Value FoldIdentityShuffles(int destElt, Value op0, Value op1, int maskVal, Value rootVec, int maxRecurse)
	{
		var rootVec;
		var maxRecurse;
		if (maxRecurse-- == 0)
			return null;

		// Bail out if any mask value is undefined. That kind of shuffle may be
		// simplified further based on demanded bits or other folds.
		if (maskVal == (-1))
			return null;

		// The mask value chooses which source operand we need to look at next.
		int inVecNumElts = (int)op0.mType.NumElements;
		int rootElt = maskVal;
		var sourceOp = op0;
		if (maskVal >= inVecNumElts)
		{
			rootElt = maskVal - inVecNumElts;
			sourceOp = op1;
		}

		// If the source operand is a shuffle itself, look through it to find the
		// matching root vector.
		if (let sourceShuf = sourceOp as ShuffleVectorInst)
			return FoldIdentityShuffles(destElt, sourceShuf.GetOperand(0), sourceShuf.GetOperand(1), sourceShuf.mMask[rootElt], rootVec, maxRecurse);

		// The source operand is not a shuffle. Initialize the root vector value for
		// this shuffle if that has not been done yet.
		if (rootVec == null)
			rootVec = sourceOp;

		// Give up as soon as a source operand does not match the existing root value.
		if (rootVec != sourceOp)
			return null;

		// The element must be coming from the same lane in the source vector
		// (although it may have crossed lanes in intermediate shuffles).
		if (rootElt != destElt)
			return null;

		return rootVec;
	}

	static Value SimplifyShuffleVectorInst(Value op0, Value op1, Span<int32> mask, IRType retTy, SimplifyQuery q, int maxRecurse)
	{
		var op0;
		var op1;
		var mask;
		if (AllOf(mask, scope (elem) => elem == ShuffleVectorInst.cPoison))
			return PoisonValue.Get(retTy);

		let inVecTy = op0.mType;
		int maskNumElts = mask.Length;
		let inVecEltCount = inVecTy.ElementCount;

		bool scalable = inVecEltCount.IsScalable;

		let indices = scope List<int32>()..AddRange(mask);

		// Canonicalization: If mask does not select elements from an input vector,
		// replace that input vector with poison.
		if (!scalable)
		{
			bool maskSelects0 = false;
			bool maskSelects1 = false;
			int inVecNumElts = inVecEltCount;
			for (int i = 0; i != maskNumElts; i++)
			{
				if (indices[i] == (-1))
					continue;
				if (((int)indices[i]) < inVecNumElts)
					maskSelects0 = true;
				else
					maskSelects1 = true;
			}
			if (!maskSelects0)
				op0 = PoisonValue.Get(inVecTy);
			if (!maskSelects1)
				op1 = PoisonValue.Get(inVecTy);
		}

		let op0Const = op0 as Constant;
		let op1Const = op1 as Constant;

		// If all operands are constant, constant fold the shuffle. This
		// transformation depends on the value of the mask which is not known at
		// compile time for scalable vectors
		if ((op0Const != null) && (op1Const != null))
			return ConstantExpr.ShuffleVector(op0Const, op1Const, mask);

		// Canonicalization: if only one input vector is constant, it shall be the
		// second one. This transformation depends on the value of the mask which
		// is not known at compile time for scalable vectors
		if ((!scalable) && (op0Const != null) && (op1Const == null))
		{
			Swap!(op0, op1);
			ShuffleVectorInst.CommuteMask(indices, inVecEltCount);
		}

		// A splat of an inserted scalar constant becomes a vector constant:
		// shuf (inselt ?, C, IndexC), undef, <IndexC, IndexC...> --> <C, C...>
		// NOTE: We may have commuted above, so analyze the updated Indices, not the
		//       original mask constant.
		// NOTE: This transformation depends on the value of the mask which is not
		// known at compile time for scalable vectors
		Constant c = null;
		ConstantInt indexC = null;
		if ((!scalable) && Match(op0, m_InsertElt(m_Value(), m_Constant(ref c), m_ConstantInt(ref indexC))))
		{
			// Match a splat shuffle mask of the insert index allowing undef elements.
			int insertIndex = (int)indexC.ZExtValue;
			if (AllOf(indices, scope (maskElt) => (maskElt == insertIndex) || (maskElt == (-1))))
			{
				// Shuffle mask poisons become poison constant result elements.
				let vecC = scope List<Constant>()..AddRepeated(maskNumElts, c);
				for (int i = 0; i != maskNumElts; i++)
				{
					if (indices[i] == (-1))
						vecC[i] = PoisonValue.Get(c.mType);
				}
				return ConstantAggregate.Get(vecC);
			}
		}

		// A shuffle of a splat is always the splat itself. Legal if the shuffle's
		// value type is same as the input vectors' type.
		if (let opShuf = op0 as ShuffleVectorInst)
		{
			if (q.IsUndefValue(op1) && (retTy == inVecTy) && AllEqual(opShuf.mMask))
				return op0;
		}

		// All remaining transformation depend on the value of the mask, which is
		// not known at compile time for scalable vectors.
		if (scalable)
			return null;

		// Don't fold a shuffle with undef mask elements. This may get folded in a
		// better way using demanded bits or other analysis.
		// TODO: Should we allow this?
		if (IsContained(indices, -1))
			return null;

		// Check if every element of this shuffle can be mapped back to the
		// corresponding element of a single root vector. If so, we don't need this
		// shuffle. This handles simple identity shuffles as well as chains of
		// shuffles that may widen/narrow and/or move elements across lanes and back.
		Value rootVec = null;
		for (int i = 0; i != maskNumElts; i++)
		{
			// Note that recursion is limited for each vector element, so if any element
			// exceeds the limit, this will fail to simplify.
			rootVec = FoldIdentityShuffles(i, op0, op1, indices[i], rootVec, maxRecurse);

			// We can't replace a widening/narrowing shuffle with one of its operands.
			if ((rootVec == null) || (rootVec.mType != retTy))
				return null;
		}
		return rootVec;
	}

	/// Given operands for a ShuffleVectorInst, fold the result or return null.
	public static Value SimplifyShuffleVectorInst(Value op0, Value op1, Span<int32> mask, IRType retTy, SimplifyQuery q)
	{
		return SimplifyShuffleVectorInst(op0, op1, mask, retTy, q, cRecursionLimit);
	}

	static Constant FoldConstant(Opcode opcode, ref Value op, SimplifyQuery q)
	{
		if (let c = op as Constant)
			return ConstantFolding.ConstantFoldUnaryOpOperand(opcode, c, q.mLayout);
		return null;
	}

	/// Given the operand for an FNeg, see if we can fold the result.  If not, this
	/// returns null.
	static Value SimplifyFNegInst(Value op, FastMathFlags fmf, SimplifyQuery q, int maxRecurse)
	{
		var op;
		if (let c = FoldConstant(.FNeg, ref op, q))
			return c;

		Value x = null;
		// fneg (fneg X) ==> X
		if (Match(op, m_FNeg(m_Value(ref x))))
			return x;

		return null;
	}

	/// Given operand for an FNeg, fold the result or return null.
	public static Value SimplifyFNegInst(Value op, FastMathFlags fmf, SimplifyQuery q)
	{
		return SimplifyFNegInst(op, fmf, q, cRecursionLimit);
	}

	/// Try to propagate existing NaN values when possible. If not, replace the
	/// constant or elements in the constant with a canonical NaN.
	static Constant PropagateNaN(Constant in_)
	{
		var in_;
		let ty = in_.mType;
		if (let vecTy = ty.AsFixedVector)
		{
			int numElts = (int)vecTy.NumElements;
			let newC = scope List<Constant>()..AddRepeated(numElts, default);
			for (int i = 0; i != numElts; i++)
			{
				let eltC = in_.GetAggregateElement(i);
				// Poison elements propagate. NaN propagates except signaling is quieted.
				// Replace unknown or undef elements with canonical NaN.
				if ((eltC != null) && (eltC is PoisonValue))
					newC[i] = eltC;
				else if ((eltC != null) && eltC.IsNaN)
					newC[i] = ConstantFP.Get(eltC.mType, ((ConstantFP)eltC).mValue.MakeQuiet());
				else
					newC[i] = ConstantFP.NaN(vecTy.ElementType);
			}
			return ConstantAggregate.Get(newC);
		}

		// If it is not a fixed vector, but not a simple NaN either, return a
		// canonical NaN.
		if (!in_.IsNaN)
			return ConstantFP.NaN(ty);

		// If we known this is a NaN, and it's scalable vector, we must have a splat
		// on our hands. Grab that before splatting a QNaN constant.
		if (ty.IsScalableVector)
		{
			let splat = in_.GetSplatValue();
			in_ = splat;
		}

		// Propagate an existing QNaN constant. If it is an SNaN, make it quiet, but
		// preserve the sign/payload.
		return ConstantFP.Get(ty, ((ConstantFP)in_).mValue.MakeQuiet());
	}

	/// Perform folds that are common to any floating-point operation. This implies
	/// transforms based on poison/undef/NaN because the operation itself makes no
	/// difference to the result.
	static Constant SimplifyFPOp(Span<Value> ops, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior, RoundingMode rounding)
	{
		var ops;
		// Poison is independent of anything else. It always propagates from an
		// operand to a math result.
		if (AnyOf(ops, scope (value) => value is PoisonValue))
			return PoisonValue.Get(ops[0].mType);

		for (let v in ops)
		{
			bool isNan = Match(v, m_NaN());
			bool isInf = Match(v, m_Inf());
			bool isUndef = q.IsUndefValue(v);

			// If this operation has 'nnan' or 'ninf' and at least 1 disallowed operand
			// (an undef operand can be chosen to be Nan/Inf), then the result of
			// this operation is poison.
			if (fmf.NoNaNs && (isNan || isUndef))
				return PoisonValue.Get(v.mType);
			if (fmf.NoInfs && (isInf || isUndef))
				return PoisonValue.Get(v.mType);

			if (IsDefaultFPEnvironment(exBehavior, rounding))
			{
				// Undef does not propagate because undef means that all bits can take on
				// any value. If this is undef * NaN for example, then the result values
				// (at least the exponent bits) are limited. Assume the undef is a
				// canonical NaN and propagate that.
				if (isUndef)
					return ConstantFP.NaN(v.mType);
				if (isNan)
					return PropagateNaN((Constant)v);
			}
			else if (exBehavior != .Strict)
			{
				if (isNan)
					return PropagateNaN((Constant)v);
			}
		}
		return null;
	}

	/// Given operands for an FAdd, see if we can fold the result.  If not, this
	/// returns null.
	static Value SimplifyFAddInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int maxRecurse, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		var op0;
		var op1;
		if (IsDefaultFPEnvironment(exBehavior, rounding))
		{
			if (let c = FoldOrCommuteConstant(.FAdd, ref op0, ref op1, q))
				return c;
		}

		if (let c = SimplifyFPOp(scope Value[](op0, op1), fmf, q, exBehavior, rounding))
			return c;

		// fadd X, -0 ==> X
		// With strict/constrained FP, we have these possible edge cases that do
		// not simplify to Op0:
		// fadd SNaN, -0.0 --> QNaN
		// fadd +0.0, -0.0 --> -0.0 (but only with round toward negative)
		if (CanIgnoreSNaN(exBehavior, fmf) && ((!CanRoundingModeBe(rounding, .TowardNegative)) || fmf.NoSignedZeros))
		{
			if (Match(op1, m_NegZeroFP()))
				return op0;
		}

		// fadd X, 0 ==> X, when we know X is not -0
		if (CanIgnoreSNaN(exBehavior, fmf))
		{
			if (Match(op1, m_PosZeroFP()) && (fmf.NoSignedZeros || CannotBeNegativeZero(op0, q)))
				return op0;
		}

		if (!IsDefaultFPEnvironment(exBehavior, rounding))
			return null;

		if (fmf.NoNaNs)
		{
			// With nnan: X + {+/-}Inf --> {+/-}Inf
			if (Match(op1, m_Inf()))
				return op1;

			// With nnan: -X + X --> 0.0 (and commuted variant)
			// We don't have to explicitly exclude infinities (ninf): INF + -INF == NaN.
			// Negative zeros are allowed because we always end up with positive zero:
			// X = -0.0: (-0.0 - (-0.0)) + (-0.0) == ( 0.0) + (-0.0) == 0.0
			// X = -0.0: ( 0.0 - (-0.0)) + (-0.0) == ( 0.0) + (-0.0) == 0.0
			// X =  0.0: (-0.0 - ( 0.0)) + ( 0.0) == (-0.0) + ( 0.0) == 0.0
			// X =  0.0: ( 0.0 - ( 0.0)) + ( 0.0) == ( 0.0) + ( 0.0) == 0.0
			if (Match(op0, m_FSub(m_AnyZeroFP(), m_Specific(op1))) || Match(op1, m_FSub(m_AnyZeroFP(), m_Specific(op0))))
				return ConstantFP.Zero(op0.mType);

			if (Match(op0, m_FNeg(m_Specific(op1))) || Match(op1, m_FNeg(m_Specific(op0))))
				return ConstantFP.Zero(op0.mType);
		}

		// (X - Y) + Y --> X
		// Y + (X - Y) --> X
		Value x = null;
		if (fmf.NoSignedZeros && fmf.AllowReassoc &&
			(Match(op0, m_FSub(m_Value(ref x), m_Specific(op1))) || Match(op1, m_FSub(m_Value(ref x), m_Specific(op0)))))
			return x;

		return null;
	}

	/// Given operands for an FSub, see if we can fold the result.  If not, this
	/// returns null.
	static Value SimplifyFSubInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int maxRecurse, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		var op0;
		var op1;
		if (IsDefaultFPEnvironment(exBehavior, rounding))
		{
			if (let c = FoldOrCommuteConstant(.FSub, ref op0, ref op1, q))
				return c;
		}

		if (let c = SimplifyFPOp(scope Value[](op0, op1), fmf, q, exBehavior, rounding))
			return c;

		// fsub X, +0 ==> X
		if (CanIgnoreSNaN(exBehavior, fmf) && ((!CanRoundingModeBe(rounding, .TowardNegative)) || fmf.NoSignedZeros))
		{
			if (Match(op1, m_PosZeroFP()))
				return op0;
		}

		// fsub X, -0 ==> X, when we know X is not -0
		if (CanIgnoreSNaN(exBehavior, fmf))
		{
			if (Match(op1, m_NegZeroFP()) && (fmf.NoSignedZeros || CannotBeNegativeZero(op0, q)))
				return op0;
		}

		// fsub -0.0, (fsub -0.0, X) ==> X
		// fsub -0.0, (fneg X) ==> X
		Value x = null;
		if (CanIgnoreSNaN(exBehavior, fmf))
		{
			if (Match(op0, m_NegZeroFP()) && Match(op1, m_FNeg(m_Value(ref x))))
				return x;
		}

		// fsub 0.0, (fsub 0.0, X) ==> X if signed zeros are ignored.
		// fsub 0.0, (fneg X) ==> X if signed zeros are ignored.
		if (CanIgnoreSNaN(exBehavior, fmf))
		{
			if (fmf.NoSignedZeros && Match(op0, m_AnyZeroFP()) &&
				(Match(op1, m_FSub(m_AnyZeroFP(), m_Value(ref x))) || Match(op1, m_FNeg(m_Value(ref x)))))
				return x;
		}

		if (!IsDefaultFPEnvironment(exBehavior, rounding))
			return null;

		if (fmf.NoNaNs)
		{
			// fsub nnan x, x ==> 0.0
			if (op0 == op1)
				return Constant.NullValue(op0.mType);

			// With nnan: {+/-}Inf - X --> {+/-}Inf
			if (Match(op0, m_Inf()))
				return op0;

			// With nnan: X - {+/-}Inf --> {-/+}Inf
			if (Match(op1, m_Inf()))
				return FoldConstant(.FNeg, ref op1, q);
		}

		// Y - (Y - X) --> X
		// (X + Y) - Y --> X
		if (fmf.NoSignedZeros && fmf.AllowReassoc &&
			(Match(op1, m_FSub(m_Specific(op0), m_Value(ref x))) || Match(op0, m_c_FAdd(m_Specific(op1), m_Value(ref x)))))
			return x;

		return null;
	}

	static Value SimplifyFMAFMul(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int maxRecurse, ExceptionBehavior exBehavior,
		RoundingMode rounding)
	{
		var op0;
		var op1;
		if (let c = SimplifyFPOp(scope Value[](op0, op1), fmf, q, exBehavior, rounding))
			return c;

		if (!IsDefaultFPEnvironment(exBehavior, rounding))
			return null;

		// Canonicalize special constants as operand 1.
		if (Match(op0, m_FPOne()) || Match(op0, m_AnyZeroFP()))
			Swap!(op0, op1);

		// X * 1.0 --> X
		if (Match(op1, m_FPOne()))
			return op0;

		if (Match(op1, m_AnyZeroFP()))
		{
			// X * 0.0 --> 0.0 (with nnan and nsz)
			if (fmf.NoNaNs && fmf.NoSignedZeros)
				return ConstantFP.Zero(op0.mType);

			let known = ComputeKnownFPClass(op0, fmf, FPClassTest.Inf | FPClassTest.NaN, q);
			if (known.IsKnownNever(FPClassTest.Inf | FPClassTest.NaN))
			{
				// if nsz is set, return 0.0
				if (fmf.NoSignedZeros)
					return ConstantFP.Zero(op0.mType);
				// +normal number * (-)0.0 --> (-)0.0
				if (known.mSignBit == false)
					return op1;
				// -normal number * (-)0.0 --> -(-)0.0
				if (known.mSignBit == true)
					return FoldConstant(.FNeg, ref op1, q);
			}
		}

		// sqrt(X) * sqrt(X) --> X, if we can:
		// 1. Remove the intermediate rounding (reassociate).
		// 2. Ignore non-zero negative numbers because sqrt would produce NAN.
		// 3. Ignore -0.0 because sqrt(-0.0) == -0.0, but -0.0 * -0.0 == 0.0.
		Value x = null;
		if ((op0 == op1) && Match(op0, m_Sqrt(m_Value(ref x))) && fmf.AllowReassoc && fmf.NoNaNs && fmf.NoSignedZeros)
			return x;

		return null;
	}

	/// Given the operands for an FMul, see if we can fold the result
	static Value SimplifyFMulInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int maxRecurse, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		var op0;
		var op1;
		if (IsDefaultFPEnvironment(exBehavior, rounding))
		{
			if (let c = FoldOrCommuteConstant(.FMul, ref op0, ref op1, q))
				return c;
		}

		// Now apply simplifications that do not require rounding.
		return SimplifyFMAFMul(op0, op1, fmf, q, maxRecurse, exBehavior, rounding);
	}

	/// Given operands for an FAdd, fold the result or return null.
	public static Value SimplifyFAddInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFAddInst(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	/// Given operands for an FSub, fold the result or return null.
	public static Value SimplifyFSubInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFSubInst(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	/// Given operands for an FMul, fold the result or return null.
	public static Value SimplifyFMulInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFMulInst(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	/// Given operands for the multiplication of a FMA, fold the result or return
	/// null. In contrast to simplifyFMulInst, this function will not perform
	/// simplifications whose unrounded results differ when rounded to the argument
	/// type.
	public static Value SimplifyFMAFMul(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFMAFMul(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	static Value SimplifyFDivInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int unused, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		var op0;
		var op1;
		if (IsDefaultFPEnvironment(exBehavior, rounding))
		{
			if (let c = FoldOrCommuteConstant(.FDiv, ref op0, ref op1, q))
				return c;
		}

		if (let c = SimplifyFPOp(scope Value[](op0, op1), fmf, q, exBehavior, rounding))
			return c;

		if (!IsDefaultFPEnvironment(exBehavior, rounding))
			return null;

		// X / 1.0 -> X
		if (Match(op1, m_FPOne()))
			return op0;

		// 0 / X -> 0
		// Requires that NaNs are off (X could be zero) and signed zeroes are
		// ignored (X could be positive or negative, so the output sign is unknown).
		if (fmf.NoNaNs && fmf.NoSignedZeros && Match(op0, m_AnyZeroFP()))
			return ConstantFP.Zero(op0.mType);

		if (fmf.NoNaNs)
		{
			// X / X -> 1.0 is legal when NaNs are ignored.
			// We can ignore infinities because INF/INF is NaN.
			if (op0 == op1)
				return ConstantFP.Get(op0.mType, 1.0);

			// (X * Y) / Y --> X if we can reassociate to the above form.
			Value x = null;
			if (fmf.AllowReassoc && Match(op0, m_c_FMul(m_Value(ref x), m_Specific(op1))))
				return x;

			// -X /  X -> -1.0 and
			//  X / -X -> -1.0 are legal when NaNs are ignored.
			// We can ignore signed zeros because +-0.0/+-0.0 is NaN and ignored.
			if (Match(op0, m_FNegNSZ(m_Specific(op1))) || Match(op1, m_FNegNSZ(m_Specific(op0))))
				return ConstantFP.Get(op0.mType, -1.0);

			// nnan ninf X / [-]0.0 -> poison
			if (fmf.NoInfs && Match(op1, m_AnyZeroFP()))
				return PoisonValue.Get(op1.mType);
		}

		return null;
	}

	/// Given operands for an FDiv, fold the result or return null.
	public static Value SimplifyFDivInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFDivInst(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	static Value SimplifyFRemInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, int unused, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		var op0;
		var op1;
		if (IsDefaultFPEnvironment(exBehavior, rounding))
		{
			if (let c = FoldOrCommuteConstant(.FRem, ref op0, ref op1, q))
				return c;
		}

		if (let c = SimplifyFPOp(scope Value[](op0, op1), fmf, q, exBehavior, rounding))
			return c;

		if (!IsDefaultFPEnvironment(exBehavior, rounding))
			return null;

		// Unlike fdiv, the result of frem always matches the sign of the dividend.
		// The constant match may include undef elements in a vector, so return a full
		// zero constant as the result.
		if (fmf.NoNaNs)
		{
			// +0 % X -> 0
			if (Match(op0, m_PosZeroFP()))
				return ConstantFP.Zero(op0.mType);
			// -0 % X -> -0
			if (Match(op0, m_NegZeroFP()))
				return ConstantFP.NegativeZero(op0.mType);
		}

		return null;
	}

	/// Given operands for an FRem, fold the result or return null.
	public static Value SimplifyFRemInst(Value op0, Value op1, FastMathFlags fmf, SimplifyQuery q, ExceptionBehavior exBehavior = .Ignore,
		RoundingMode rounding = .NearestTiesToEven)
	{
		return SimplifyFRemInst(op0, op1, fmf, q, cRecursionLimit, exBehavior, rounding);
	}

	/// Given the operand for a UnaryOperator, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyUnOp(Opcode opcode, Value op, SimplifyQuery q, int maxRecurse)
	{
		switch (opcode)
		{
		case .FNeg:
			return SimplifyFNegInst(op, FastMathFlags(), q, maxRecurse);
		default:
			Runtime.FatalError("Unexpected opcode");
		}
	}

	/// Given the operand for a UnaryOperator, see if we can fold the result.
	/// If not, this returns null.
	/// Try to use FastMathFlags when folding the result.
	static Value SimplifyFPUnOp(Opcode opcode, Value op, FastMathFlags fmf, SimplifyQuery q, int maxRecurse)
	{
		switch (opcode)
		{
		case .FNeg:
			return SimplifyFNegInst(op, fmf, q, maxRecurse);
		default:
			return SimplifyUnOp(opcode, op, q, maxRecurse);
		}
	}

	/// Given operand for a UnaryOperator, fold the result or return null.
	public static Value SimplifyUnOp(Opcode opcode, Value op, SimplifyQuery q)
	{
		return SimplifyUnOp(opcode, op, q, cRecursionLimit);
	}

	/// Given operand for a UnaryOperator, fold the result or return null.
	/// Try to use FastMathFlags when folding the result.
	public static Value SimplifyUnOp(Opcode opcode, Value op, FastMathFlags fmf, SimplifyQuery q)
	{
		return SimplifyFPUnOp(opcode, op, fmf, q, cRecursionLimit);
	}

	/// Given operands for a BinaryOperator, see if we can fold the result.
	/// If not, this returns null.
	static Value SimplifyBinOp(Opcode opcode, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		switch (opcode)
		{
		case .Add:
			return SimplifyAddInst(lhs, rhs, false, false, q, maxRecurse);
		case .Sub:
			return SimplifySubInst(lhs, rhs, false, false, q, maxRecurse);
		case .Mul:
			return SimplifyMulInst(lhs, rhs, false, false, q, maxRecurse);
		case .SDiv:
			return SimplifySDivInst(lhs, rhs, false, q, maxRecurse);
		case .UDiv:
			return SimplifyUDivInst(lhs, rhs, false, q, maxRecurse);
		case .SRem:
			return SimplifySRemInst(lhs, rhs, q, maxRecurse);
		case .URem:
			return SimplifyURemInst(lhs, rhs, q, maxRecurse);
		case .Shl:
			return SimplifyShlInst(lhs, rhs, false, false, q, maxRecurse);
		case .LShr:
			return SimplifyLShrInst(lhs, rhs, false, q, maxRecurse);
		case .AShr:
			return SimplifyAShrInst(lhs, rhs, false, q, maxRecurse);
		case .And:
			return SimplifyAndInst(lhs, rhs, q, maxRecurse);
		case .Or:
			return SimplifyOrInst(lhs, rhs, q, maxRecurse);
		case .Xor:
			return SimplifyXorInst(lhs, rhs, q, maxRecurse);
		case .FAdd:
			return SimplifyFAddInst(lhs, rhs, FastMathFlags(), q, maxRecurse);
		case .FSub:
			return SimplifyFSubInst(lhs, rhs, FastMathFlags(), q, maxRecurse);
		case .FMul:
			return SimplifyFMulInst(lhs, rhs, FastMathFlags(), q, maxRecurse);
		case .FDiv:
			return SimplifyFDivInst(lhs, rhs, FastMathFlags(), q, maxRecurse);
		case .FRem:
			return SimplifyFRemInst(lhs, rhs, FastMathFlags(), q, maxRecurse);
		default:
			Runtime.FatalError("Unexpected opcode");
		}
	}

	/// Given operands for a BinaryOperator, see if we can fold the result.
	/// If not, this returns null.
	/// Try to use FastMathFlags when folding the result.
	static Value SimplifyBinOp(Opcode opcode, Value lhs, Value rhs, FastMathFlags fmf, SimplifyQuery q, int maxRecurse)
	{
		switch (opcode)
		{
		case .FAdd:
			return SimplifyFAddInst(lhs, rhs, fmf, q, maxRecurse);
		case .FSub:
			return SimplifyFSubInst(lhs, rhs, fmf, q, maxRecurse);
		case .FMul:
			return SimplifyFMulInst(lhs, rhs, fmf, q, maxRecurse);
		case .FDiv:
			return SimplifyFDivInst(lhs, rhs, fmf, q, maxRecurse);
		default:
			return SimplifyBinOp(opcode, lhs, rhs, q, maxRecurse);
		}
	}

	/// Given operands for a BinaryOperator, fold the result or return null.
	public static Value SimplifyBinOp(Opcode opcode, Value lhs, Value rhs, SimplifyQuery q)
	{
		return SimplifyBinOp(opcode, lhs, rhs, q, cRecursionLimit);
	}

	/// Given operands for a BinaryOperator, fold the result or return null.
	/// Try to use FastMathFlags when folding the result.
	public static Value SimplifyBinOp(Opcode opcode, Value lhs, Value rhs, FastMathFlags fmf, SimplifyQuery q)
	{
		return SimplifyBinOp(opcode, lhs, rhs, fmf, q, cRecursionLimit);
	}

	/// Given operands for a CmpInst, see if we can fold the result.
	static Value SimplifyCmpInst(SameSignPredicate predicate, Value lhs, Value rhs, SimplifyQuery q, int maxRecurse)
	{
		if (predicate.IsInt)
			return SimplifyICmpInst(predicate, lhs, rhs, q, maxRecurse);
		return SimplifyFCmpInst(predicate, lhs, rhs, FastMathFlags(), q, maxRecurse);
	}

	/// Given operands for a CmpInst, fold the result or return null.
	public static Value SimplifyCmpInst(SameSignPredicate predicate, Value lhs, Value rhs, SimplifyQuery q)
	{
		return SimplifyCmpInst(predicate, lhs, rhs, q, cRecursionLimit);
	}

	static bool IsIdempotent(IntrinsicID id)
	{
		switch (id)
		{
		// Unary idempotent: f(f(x)) = f(x)
		case .Fabs, .Floor, .Ceil, .Trunc, .Rint, .Nearbyint, .Round, .Roundeven, .Canonicalize, .ArithmeticFence:
			return true;
		default:
			return false;
		}
	}

	/// Return true if the intrinsic rounds a floating-point value to an integral
	/// floating-point value (not an integer type).
	static bool RemovesFPFraction(IntrinsicID id)
	{
		switch (id)
		{
		case .Floor, .Ceil, .Trunc, .Rint, .Nearbyint, .Round, .Roundeven:
			return true;
		default:
			return false;
		}
	}

	static Value SimplifyRelativeLoad(Constant ptr, Constant offset, DataLayout dl)
	{
		GlobalValue ptrSym = null;
		APInt ptrOffset = default;
		if (!ConstantFolding.IsConstantOffsetFromGlobal(ptr, ref ptrSym, ref ptrOffset, dl))
			return null;

		let int32Ty = ptr.Context.Int32Type;

		let offsetConstInt = offset as ConstantInt;
		if ((offsetConstInt == null) || (offsetConstInt.mValue.Width > 64))
			return null;

		var offsetInt = offsetConstInt.mValue.SExtOrTrunc(dl.IndexBits(ptr.mType.AddressSpace));
		if ((offsetInt.ZExtValue & 3) != 0)
			return null;

		let loaded = ConstantFolding.ConstantFoldLoadFromConstPtr(ptr, int32Ty, offsetInt, dl);
		if (loaded == null)
			return null;

		var loadedCE = loaded as ConstantExpr;
		if (loadedCE == null)
			return null;

		if (loadedCE.mOpcode == .Trunc)
		{
			loadedCE = loadedCE.GetOperand(0) as ConstantExpr;
			if (loadedCE == null)
				return null;
		}

		if (loadedCE.mOpcode != .Sub)
			return null;

		let loadedLHS = loadedCE.GetOperand(0) as ConstantExpr;
		if ((loadedLHS == null) || (loadedLHS.mOpcode != .PtrToInt))
			return null;
		let loadedLHSPtr = loadedLHS.GetOperand(0);

		let loadedRHS = loadedCE.GetOperand(1);
		GlobalValue loadedRHSSym = null;
		APInt loadedRHSOffset = default;
		if ((!ConstantFolding.IsConstantOffsetFromGlobal(loadedRHS, ref loadedRHSSym, ref loadedRHSOffset, dl)) || (ptrSym != loadedRHSSym) ||
			(ptrOffset != loadedRHSOffset))
			return null;

		return loadedLHSPtr;
	}

	// TODO: Need to pass in FastMathFlags
	static Value SimplifyLdexp(Value op0, Value op1, SimplifyQuery q, bool isStrict)
	{
		// ldexp(poison, x) -> poison
		// ldexp(x, poison) -> poison
		if ((op0 is PoisonValue) || (op1 is PoisonValue))
			return op0;

		// ldexp(undef, x) -> nan
		if (q.IsUndefValue(op0))
			return ConstantFP.NaN(op0.mType);

		if (!isStrict)
		{
			// TODO: Could insert a canonicalize for strict
			// ldexp(x, undef) -> x
			if (q.IsUndefValue(op1))
				return op0;
		}

		APFloat c = default;
		Match(op0, m_APFloat(ref c));

		// These cases should be safe, even with strictfp.
		// ldexp(0.0, x) -> 0.0
		// ldexp(-0.0, x) -> -0.0
		// ldexp(inf, x) -> inf
		// ldexp(-inf, x) -> -inf
		if ((c.mBits.Width != 0) && (c.IsZero || c.IsInfinity))
			return op0;

		// These are canonicalization dropping, could do it if we knew how we could
		// ignore denormal flushes and target handling of nan payload bits.
		if (isStrict)
			return null;

		// TODO: Could quiet this with strictfp if the exception mode isn't strict.
		if ((c.mBits.Width != 0) && c.IsNaN)
			return ConstantFP.Get(op0.mType, c.MakeQuiet());

		// ldexp(x, 0) -> x
		// TODO: Could fold this if we know the exception mode isn't
		// strict, we know the denormal mode and other target modes.
		if (Match(op1, m_ZeroInt()))
			return op0;

		return null;
	}

	static Value SimplifyUnaryIntrinsic(IRFunction f, Value op0, SimplifyQuery q, CallBase call)
	{
		// Idempotent functions return the same result when called repeatedly.
		IntrinsicID iid = f.IntrinsicID;
		if (IsIdempotent(iid))
		{
			if (let ii = AsIntrinsicInst(op0))
			{
				if (ii.IntrinsicID == iid)
					return ii;
			}
		}

		if (RemovesFPFraction(iid))
		{
			// Converting from int or calling a rounding function always results in a
			// finite integral number or infinity. For those inputs, rounding functions
			// always return the same value, so the (2nd) rounding is eliminated. Ex:
			// floor (sitofp x) -> sitofp x
			// round (ceil x) -> ceil x
			let ii = AsIntrinsicInst(op0);
			if (((ii != null) && RemovesFPFraction(ii.IntrinsicID)) || Match(op0, m_SIToFP(m_Value())) || Match(op0, m_UIToFP(m_Value())))
				return op0;
		}

		Value x = null;
		switch (iid)
		{
		case .Fabs:
			if (ComputeKnownFPSignBit(op0, q) == false)
				return op0;
		case .Bswap:
			// bswap(bswap(x)) -> x
			if (Match(op0, m_BSwap(m_Value(ref x))))
				return x;
		case .Bitreverse:
			// bitreverse(bitreverse(x)) -> x
			if (Match(op0, m_BitReverse(m_Value(ref x))))
				return x;
		case .Ctpop:
			// ctpop(X) -> 1 iff X is non-zero power of 2.
			if (IsKnownToBeAPowerOfTwo(op0, q.mLayout, false, q.mAssumptions, q.mContext, q.mTree))
				return ConstantInt.Get(op0.mType, 1);
			// If everything but the lowest bit is zero, that bit is the pop-count. Ex:
			// ctpop(and X, 1) --> and X, 1
			int bitWidth = op0.mType.ScalarSizeInBits;
			if (MaskedValueIsZero(op0, APInt.HighBitsSet(bitWidth, bitWidth - 1), q))
				return op0;
		case .Exp:
			// exp(log(x)) -> x
			if (call.HasAllowReassoc && Match(op0, m_Intrinsic(.Log, m_Value(ref x))))
				return x;
		case .Exp2:
			// exp2(log2(x)) -> x
			if (call.HasAllowReassoc && Match(op0, m_Intrinsic(.Log2, m_Value(ref x))))
				return x;
		case .Exp10:
			// exp10(log10(x)) -> x
			if (call.HasAllowReassoc && Match(op0, m_Intrinsic(.Log10, m_Value(ref x))))
				return x;
		case .Log:
			// log(exp(x)) -> x
			if (call.HasAllowReassoc && Match(op0, m_Intrinsic(.Exp, m_Value(ref x))))
				return x;
		case .Log2:
			// log2(exp2(x)) -> x
			if (call.HasAllowReassoc &&
				(Match(op0, m_Intrinsic(.Exp2, m_Value(ref x))) || Match(op0, m_Intrinsic(.Pow, m_SpecificFP(2.0), m_Value(ref x)))))
				return x;
		case .Log10:
			// log10(pow(10.0, x)) -> x
			// log10(exp10(x)) -> x
			if (call.HasAllowReassoc &&
				(Match(op0, m_Intrinsic(.Exp10, m_Value(ref x))) || Match(op0, m_Intrinsic(.Pow, m_SpecificFP(10.0), m_Value(ref x)))))
				return x;
		case .VectorReverse:
			// vector.reverse(vector.reverse(x)) -> x
			if (Match(op0, m_VecReverse(m_Value(ref x))))
				return x;
			// vector.reverse(splat(X)) -> splat(X)
			if (IsSplatValue(op0))
				return op0;
		default:
			break;
		}

		return null;
	}

	/// Given a min/max intrinsic, see if it can be removed based on having an
	/// operand that is another min/max intrinsic with shared operand(s). The caller
	/// is expected to swap the operand arguments to handle commutation.
	static Value FoldMinMaxSharedOp(IntrinsicID iid, Value op0, Value op1)
	{
		Value x = null;
		Value y = null;
		if (!Match(op0, m_MaxOrMin(m_Value(ref x), m_Value(ref y))))
			return null;

		let mm0 = AsIntrinsicInst(op0);
		if (mm0 == null)
			return null;
		IntrinsicID iid0 = mm0.IntrinsicID;

		if ((op1 == x) || (op1 == y) || Match(op1, m_c_MaxOrMin(m_Specific(x), m_Specific(y))))
		{
			// max (max X, Y), X --> max X, Y
			if (iid0 == iid)
				return mm0;
			// max (min X, Y), X --> X
			if (iid0 == iid.InverseMinMax)
				return op1;
		}
		return null;
	}

	/// Given a min/max intrinsic, see if it can be removed based on having an
	/// operand that is another min/max intrinsic with shared operand(s). The caller
	/// is expected to swap the operand arguments to handle commutation.
	static Value FoldMinimumMaximumSharedOp(IntrinsicID iid, Value op0, Value op1)
	{
		bool IsMinimumMaximumIntrinsic(IntrinsicID id)
		{
			switch (id)
			{
			case .Maxnum, .Minnum, .Maximum, .Minimum, .Maximumnum, .Minimumnum:
				return true;
			default:
				return false;
			}
		}

		let m0 = AsIntrinsicInst(op0);
		// If Op0 is not the same intrinsic as IID, do not process.
		// This is a difference with integer min/max handling. We do not process the
		// case like max(min(X,Y),min(X,Y)) => min(X,Y). But it can be handled by GVN.
		if ((m0 == null) || (m0.IntrinsicID != iid))
			return null;
		let x0 = m0.GetOperand(0);
		let y0 = m0.GetOperand(1);
		// Simple case, m(m(X,Y), X) => m(X, Y)
		//              m(m(X,Y), Y) => m(X, Y)
		// For minimum/maximum, X is NaN => m(NaN, Y) == NaN and m(NaN, NaN) == NaN.
		// For minimum/maximum, Y is NaN => m(X, NaN) == NaN  and m(NaN, NaN) == NaN.
		// For minnum/maxnum, X is NaN => m(NaN, Y) == Y and m(Y, Y) == Y.
		// For minnum/maxnum, Y is NaN => m(X, NaN) == X and m(X, NaN) == X.
		if ((x0 == op1) || (y0 == op1))
			return m0;

		let m1 = AsIntrinsicInst(op1);
		if ((m1 == null) || (!IsMinimumMaximumIntrinsic(m1.IntrinsicID)))
			return null;
		let x1 = m1.GetOperand(0);
		let y1 = m1.GetOperand(1);
		IntrinsicID iid1 = m1.IntrinsicID;
		// we have a case m(m(X,Y),m'(X,Y)) taking into account m' is commutative.
		// if m' is m or inversion of m => m(m(X,Y),m'(X,Y)) == m(X,Y).
		// For minimum/maximum, X is NaN => m(NaN,Y) == m'(NaN, Y) == NaN.
		// For minimum/maximum, Y is NaN => m(X,NaN) == m'(X, NaN) == NaN.
		// For minnum/maxnum, X is NaN => m(NaN,Y) == m'(NaN, Y) == Y.
		// For minnum/maxnum, Y is NaN => m(X,NaN) == m'(X, NaN) == X.
		if (((x0 == x1) && (y0 == y1)) || ((x0 == y1) && (y0 == x1)))
		{
			if ((iid1 == iid) || (iid1.InverseMinMax == iid))
				return m0;
		}

		return null;
	}

	enum MinMaxOptResult
	{
		CannotOptimize = 0,
		UseNewConstVal = 1,
		UseOtherVal = 2,
		// For undef/poison, we can choose to either propgate undef/poison or
		// use the LHS value depending on what will allow more optimization.
		UseEither = 3
	}

	// Get the optimized value for a min/max instruction with a single constant
	// input (either undef or scalar constantFP). The result may indicate to
	// use the non-const LHS value, use a new constant value instead (with NaNs
	// quieted), or to choose either option in the case of undef/poison.
	static MinMaxOptResult OptimizeConstMinMax(Constant rhsConst, IntrinsicID iid, CallBase call, Constant* outNewConstVal)
	{
		bool propagateNaN = (iid == .Minimum) || (iid == .Maximum);
		bool returnsOtherForAllNaNs = (iid == .Minimumnum) || (iid == .Maximumnum);
		bool isMin = (iid == .Minimum) || (iid == .Minnum) || (iid == .Minimumnum);

		// min/max(x, poison) -> either x or poison
		if (rhsConst is UndefValue)
		{
			*outNewConstVal = (Constant)rhsConst;
			return .UseEither;
		}

		let cfp = rhsConst as ConstantFP;
		if (cfp == null)
			return .CannotOptimize;
		let capf = cfp.mValue;

		// minnum(x, qnan) -> x
		// maxnum(x, qnan) -> x
		// minimum(X, nan) -> qnan
		// maximum(X, nan) -> qnan
		// minimumnum(X, nan) -> x
		// maximumnum(X, nan) -> x
		if (capf.IsNaN)
		{
			if (propagateNaN)
			{
				*outNewConstVal = ConstantFP.Get(cfp.mType, capf.MakeQuiet());
				return .UseNewConstVal;
			}
			else if (returnsOtherForAllNaNs || (!capf.IsSignaling))
				return .UseOtherVal;
			return .CannotOptimize;
		}

		if (capf.IsInfinity || ((call != null) && call.HasNoInfs && capf.IsLargest))
		{
			// minimum(X, -inf) -> -inf if nnan
			// maximum(X, +inf) -> +inf if nnan
			// minimumnum(X, -inf) -> -inf
			// maximumnum(X, +inf) -> +inf
			if ((capf.IsNegative == isMin) && (returnsOtherForAllNaNs || ((call != null) && call.HasNoNaNs)))
			{
				*outNewConstVal = (Constant)rhsConst;
				return .UseNewConstVal;
			}

			// minnum(X, +inf) -> X if nnan
			// maxnum(X, -inf) -> X if nnan
			// minimum(X, +inf) -> X (ignoring quieting of sNaNs)
			// maximum(X, -inf) -> X (ignoring quieting of sNaNs)
			// minimumnum(X, +inf) -> X if nnan
			// maximumnum(X, -inf) -> X if nnan
			if ((capf.IsNegative != isMin) && (propagateNaN || ((call != null) && call.HasNoNaNs)))
				return .UseOtherVal;
		}
		return .CannotOptimize;
	}

	static Value SimplifySVEIntReduction(IntrinsicID iid, IRType returnType, Value op0, Value op1)
	{
		let c0 = op0 as Constant;
		let c1 = op1 as Constant;
		int width = (int)((uint64)returnType.PrimitiveSizeInBits);

		// All false predicate or reduction of neutral values ==> neutral result.
		switch (iid)
		{
		case .Aarch64SveEorv, .Aarch64SveOrv, .Aarch64SveSaddv, .Aarch64SveUaddv, .Aarch64SveUmaxv:
			if (((c0 != null) && c0.IsNullValue) || ((c1 != null) && c1.IsNullValue))
				return ConstantInt.Get(returnType, 0);
		case .Aarch64SveAndv, .Aarch64SveUminv:
			if (((c0 != null) && c0.IsNullValue) || ((c1 != null) && c1.IsAllOnesValue))
				return ConstantInt.Get(returnType, APInt.AllOnes(width));
		case .Aarch64SveSmaxv:
			if (((c0 != null) && c0.IsNullValue) || ((c1 != null) && c1.IsMinSignedValue))
				return ConstantInt.Get(returnType, APInt.SignedMin(width));
		case .Aarch64SveSminv:
			if (((c0 != null) && c0.IsNullValue) || ((c1 != null) && c1.IsMaxSignedValue))
				return ConstantInt.Get(returnType, APInt.SignedMax(width));
		default:
		}

		switch (iid)
		{
		case .Aarch64SveAndv, .Aarch64SveOrv, .Aarch64SveSmaxv, .Aarch64SveSminv, .Aarch64SveUmaxv, .Aarch64SveUminv:
			// sve_reduce_##(all, splat(X)) ==> X
			if ((c0 != null) && c0.IsAllOnesValue)
			{
				if (let splatVal = GetSplatValue(op1))
					return splatVal;
			}
		case .Aarch64SveEorv:
			// sve_reduce_xor(all, splat(X)) ==> 0
			if ((c0 != null) && c0.IsAllOnesValue)
				return ConstantInt.Get(returnType, 0);
		default:
		}

		return null;
	}

	/// Given operands for a BinaryIntrinsic, fold the result or return null.
	public static Value SimplifyBinaryIntrinsic(IntrinsicID iid, IRType returnType, Value op0, Value op1, SimplifyQuery q, CallBase call)
	{
		var op0;
		var op1;
		int bitWidth = returnType.ScalarSizeInBits;
		switch (iid)
		{
		case .GetActiveLaneMask:
			if (Match(op1, m_Zero()))
				return ConstantInt.False(returnType);

			let f = call.Func;
			let scalableTy = returnType.AsScalableVector;
			let attr = f.GetFnAttribute(.VScaleRange);
			if ((scalableTy != null) && (attr != null))
			{
				int? vScaleMax = attr.VScaleRangeMax;
				if (!vScaleMax.HasValue)
					break;
				uint64 maxPossibleMaskElements = ((uint64)scalableTy.MinNumElements) * ((uint64)vScaleMax.Value);

				APInt op1Val = default;
				if (Match(op0, m_Zero()) && Match(op1, m_APInt(ref op1Val)) && op1Val.UGe(maxPossibleMaskElements))
					return Constant.AllOnesValue(returnType);
			}
		case .Abs:
			// abs(abs(x)) -> abs(x). We don't need to worry about the nsw arg here.
			// It is always ok to pick the earlier abs. We'll just lose nsw if its only
			// on the outer abs.
			if (Match(op0, m_Intrinsic(.Abs, m_Value(), m_Value())))
				return op0;
		case .Cttz:
			Value x = null;
			if (Match(op0, m_Shl(m_One(), m_Value(ref x))))
				return x;
		case .Ctlz:
			Value x = null;
			if (Match(op0, m_LShr(m_Negative(), m_Value(ref x))))
				return x;
			if (Match(op0, m_AShr(m_Negative(), m_Value())))
				return Constant.NullValue(returnType);
		case .Ptrmask:
			// NOTE: We can't apply this simplifications based on the value of Op1
			// because we need to preserve provenance.
			if (q.IsUndefValue(op0) || Match(op0, m_Zero()))
				return Constant.NullValue(op0.mType);

			// If index-width (mask size) is less than pointer-size then mask is
			// 1-extended.
			if (Match(op1, m_PtrToIntOrAddr(m_Specific(op0))))
				return op0;

			// NOTE: We may have attributes associated with the return value of the
			// llvm.ptrmask intrinsic that will be lost when we just return the
			// operand. We should try to preserve them.
			if (Match(op1, m_AllOnes()) || q.IsUndefValue(op1))
				return op0;

			Constant c = null;
			if (Match(op1, m_ImmConstant(ref c)))
			{
				let ptrKnown = ComputeKnownBits(op0, q);
				// See if we only masking off bits we know are already zero due to
				// alignment.
				let irrelevantPtrBits = ptrKnown.mZero.ZExtOrTrunc(c.mType.ScalarSizeInBits);
				c = ConstantFolding.ConstantFoldBinaryOpOperands(.Or, c, ConstantInt.Get(c.mType, irrelevantPtrBits), q.mLayout);
				if ((c != null) && c.IsAllOnesValue)
					return op0;
			}
		case .Smax, .Smin, .Umax, .Umin:
			// If the arguments are the same, this is a no-op.
			if (op0 == op1)
				return op0;

			// Canonicalize immediate constant operand as Op1.
			if (Match(op0, m_ImmConstant()))
				Swap!(op0, op1);

			// Assume undef is the limit value.
			if (q.IsUndefValue(op1))
				return ConstantInt.Get(returnType, iid.GetSaturationPoint(bitWidth));

			APInt c = default;
			if (Match(op1, m_APIntAllowPoison(ref c)))
			{
				// Clamp to limit value. For example:
				// umax(i8 %x, i8 255) --> 255
				if (c == iid.GetSaturationPoint(bitWidth))
					return ConstantInt.Get(returnType, c);

				// If the constant op is the opposite of the limit value, the other must
				// be larger/smaller or equal. For example:
				// umin(i8 %x, i8 255) --> %x
				if (c == iid.InverseMinMax.GetSaturationPoint(bitWidth))
					return op0;

				// Remove nested call if constant operands allow it. Example:
				// max (max X, 7), 5 -> max X, 7
				let minMax0 = AsIntrinsicInst(op0);
				if ((minMax0 != null) && (minMax0.IntrinsicID == iid))
				{
					// TODO: loosen undef/splat restrictions for vector constants.
					let m00 = minMax0.GetOperand(0);
					let m01 = minMax0.GetOperand(1);
					APInt innerC = default;
					if ((Match(m00, m_APInt(ref innerC)) || Match(m01, m_APInt(ref innerC))) &&
						CmpInst.Compare(innerC, c, iid.MinMaxPredicate.NonStrict))
						return op0;
				}
			}

			if (let v = FoldMinMaxSharedOp(iid, op0, op1))
				return v;
			if (let v = FoldMinMaxSharedOp(iid, op1, op0))
				return v;

			CmpPredicate pred = iid.MinMaxPredicate.NonStrict;
			if (IsICmpTrue(SameSignPredicate(pred), op0, op1, q.WithoutUndef, cRecursionLimit))
				return op0;
			if (IsICmpTrue(SameSignPredicate(pred), op1, op0, q.WithoutUndef, cRecursionLimit))
				return op1;
		case .Scmp, .Ucmp:
			// Fold to a constant if the relationship between operands can be
			// established with certainty
			if (IsICmpTrue(SameSignPredicate(.IEQ), op0, op1, q, cRecursionLimit))
				return Constant.NullValue(returnType);

			CmpPredicate predGT = (iid == .Scmp) ? CmpPredicate.ISGT : CmpPredicate.IUGT;
			if (IsICmpTrue(SameSignPredicate(predGT), op0, op1, q, cRecursionLimit))
				return ConstantInt.Get(returnType, 1);

			CmpPredicate predLT = (iid == .Scmp) ? CmpPredicate.ISLT : CmpPredicate.IULT;
			if (IsICmpTrue(SameSignPredicate(predLT), op0, op1, q, cRecursionLimit))
				return ConstantInt.GetSigned(returnType, -1);
		case .UsubWithOverflow, .SsubWithOverflow:
			// X - X -> { 0, false }
			// X - undef -> { 0, false }
			// undef - X -> { 0, false }
			if ((op0 == op1) || q.IsUndefValue(op0) || q.IsUndefValue(op1))
				return Constant.NullValue(returnType);
		case .UaddWithOverflow, .SaddWithOverflow:
			// X + undef -> { -1, false }
			// undef + x -> { -1, false }
			if (q.IsUndefValue(op0) || q.IsUndefValue(op1))
				return ConstantAggregate.Get(returnType, Constant.AllOnesValue(returnType.mContained[0]), Constant.NullValue(returnType.mContained[1]));
		case .UmulWithOverflow, .SmulWithOverflow:
			// 0 * X -> { 0, false }
			// X * 0 -> { 0, false }
			if (Match(op0, m_Zero()) || Match(op1, m_Zero()))
				return Constant.NullValue(returnType);
			// undef * X -> { 0, false }
			// X * undef -> { 0, false }
			if (q.IsUndefValue(op0) || q.IsUndefValue(op1))
				return Constant.NullValue(returnType);
		case .UaddSat:
			// sat(MAX + X) -> MAX
			// sat(X + MAX) -> MAX
			if (Match(op0, m_AllOnes()) || Match(op1, m_AllOnes()))
				return Constant.AllOnesValue(returnType);
			fallthrough;
		case .SaddSat:
			// sat(X + undef) -> -1
			// sat(undef + X) -> -1
			// For unsigned: Assume undef is MAX, thus we saturate to MAX (-1).
			// For signed: Assume undef is ~X, in which case X + ~X = -1.
			if (q.IsUndefValue(op0) || q.IsUndefValue(op1))
				return Constant.AllOnesValue(returnType);

			// X + 0 -> X
			if (Match(op1, m_Zero()))
				return op0;
			// 0 + X -> X
			if (Match(op0, m_Zero()))
				return op1;
		case .UsubSat:
			// sat(0 - X) -> 0, sat(X - MAX) -> 0
			if (Match(op0, m_Zero()) || Match(op1, m_AllOnes()))
				return Constant.NullValue(returnType);
			fallthrough;
		case .SsubSat:
			// X - X -> 0, X - undef -> 0, undef - X -> 0
			if ((op0 == op1) || q.IsUndefValue(op0) || q.IsUndefValue(op1))
				return Constant.NullValue(returnType);
			// X - 0 -> X
			if (Match(op1, m_Zero()))
				return op0;
		case .LoadRelative:
			if (let c0 = op0 as Constant)
			{
				if (let c1 = op1 as Constant)
					return SimplifyRelativeLoad(c0, c1, q.mLayout);
			}
		case .Powi:
			if (let power = op1 as ConstantInt)
			{
				// powi(x, 0) -> 1.0
				if (power.mValue.IsZero)
					return ConstantFP.Get(op0.mType, 1.0);
				// powi(x, 1) -> x
				if (power.mValue.IsOne)
					return op0;
			}
		case .Ldexp:
			return SimplifyLdexp(op0, op1, q, false);
		case .Copysign:
			// copysign X, X --> X
			if (op0 == op1)
				return op0;
			// copysign -X, X --> X
			// copysign X, -X --> -X
			if (Match(op0, m_FNeg(m_Specific(op1))) || Match(op1, m_FNeg(m_Specific(op0))))
				return op1;
		case .IsFpclass:
			let mask = (FPClassTest)((ConstantInt)op1).ZExtValue;
			// If all tests are made, it doesn't matter what the value is.
			if ((mask & FPClassTest.All) == .All)
				return ConstantInt.Get(returnType, true ? 1 : 0);
			if ((mask & FPClassTest.All) == .None)
				return ConstantInt.Get(returnType, false ? 1 : 0);
			if (q.IsUndefValue(op0))
				return UndefValue.Get(returnType);
		case .Maxnum, .Minnum, .Maximum, .Minimum, .Maximumnum, .Minimumnum:

			// In some cases here, we deviate from exact IEEE-754 semantics to enable
			// optimizations (as allowed by the LLVM IR spec) by returning one of the
			// arguments unmodified instead of inserting an llvm.canonicalize to
			// transform input sNaNs into qNaNs,
			// If the arguments are the same, this is a no-op (ignoring NaN quieting)
			if (op0 == op1)
				return op0;

			// Canonicalize constant operand as Op1.
			if (op0 is Constant)
				Swap!(op0, op1);

			if (let c = op1 as Constant)
			{
				MinMaxOptResult optResult = .CannotOptimize;
				Constant newConst = null;

				if (let vTy = c.mType.AsVector)
				{
					let elemCount = vTy.ElementCount;

					if (let splatVal = c.GetSplatValue())
					{
						// Handle splat vectors (including scalable vectors)
						optResult = OptimizeConstMinMax(splatVal, iid, call, &newConst);
						if (optResult == .UseNewConstVal)
							newConst = ConstantAggregate.Splat(elemCount, newConst);
					}
					else if (elemCount.IsFixed)
					{
						// Storage to build up new const return value (with NaNs quieted)
						let newC = scope List<Constant>()..AddRepeated(elemCount, default);

						// Check elementwise whether we can optimize to either a constant
						// value or return the LHS value. We cannot mix and match LHS +
						// constant elements, as this would require inserting a new
						// VectorShuffle instruction, which is not allowed in simplifyBinOp.
						optResult = .UseEither;
						for (int i = 0; i != elemCount; i++)
						{
							let elt = c.GetAggregateElement(i);
							if (elt == null)
							{
								optResult = .CannotOptimize;
								break;
							}
							MinMaxOptResult elemResult = OptimizeConstMinMax(elt, iid, call, &newConst);
							if ((elemResult == .CannotOptimize) ||
								((elemResult != optResult) && (optResult != .UseEither) && (elemResult != .UseEither)))
							{
								optResult = .CannotOptimize;
								break;
							}
							newC[i] = newConst;
							if (elemResult != .UseEither)
								optResult = elemResult;
						}
						if (optResult == .UseNewConstVal)
							newConst = ConstantAggregate.Get(newC);
					}
				}
				else
				{
					// Handle scalar inputs
					optResult = OptimizeConstMinMax(c, iid, call, &newConst);
				}

				if ((optResult == .UseOtherVal) || (optResult == .UseEither))
					return op0;
				else if (optResult == .UseNewConstVal)
				{
					// Return the other arg (ignoring NaN quieting)
					return newConst;
				}
			}

			// Min/max of the same operation with common operand:
			// m(m(X, Y)), X --> m(X, Y) (4 commuted variants)
			if (let v = FoldMinimumMaximumSharedOp(iid, op0, op1))
				return v;
			if (let v = FoldMinimumMaximumSharedOp(iid, op1, op0))
				return v;
		case .VectorExtract:
			// (extract_vector (insert_vector _, X, 0), 0) -> X
			int idxN = (int)((ConstantInt)op1).ZExtValue;
			Value x = null;
			if (Match(op0, m_Intrinsic(.VectorInsert, m_Value(), m_Value(ref x), m_Zero())) && (idxN == 0) && (x.mType == returnType))
				return x;
		case .Aarch64SveAndv, .Aarch64SveEorv, .Aarch64SveOrv, .Aarch64SveSaddv, .Aarch64SveSmaxv, .Aarch64SveSminv, .Aarch64SveUaddv,
			.Aarch64SveUmaxv, .Aarch64SveUminv:
			return SimplifySVEIntReduction(iid, returnType, op0, op1);
		default:
			break;
		}

		return null;
	}

	static Value SimplifyIntrinsic(CallBase call, Value callee, Span<Value> args, SimplifyQuery q)
	{
		var call;
		var args;
		// Operand bundles should not be in Args.
		int numOperands = args.Length;
		let f = (IRFunction)callee;
		IntrinsicID iid = f.IntrinsicID;

		if ((iid != .None) && IntrinsicPropagatesPoison(iid) && AnyOf(args, scope (value) => value is PoisonValue))
			return PoisonValue.Get(f.ReturnType);
		// Most of the intrinsics with no operands have some kind of side effect.
		// Don't simplify.
		if (numOperands == 0)
		{
			switch (iid)
			{
			case .Vscale:
				let retTy = f.ReturnType;
				let cr = GetVScaleRange(call.Func, 64);
				if (let c = cr.SingleElement)
					return ConstantInt.Get(retTy, c.ZExtValue);
				return null;
			default:
				return null;
			}
		}

		if (numOperands == 1)
			return SimplifyUnaryIntrinsic(f, args[0], q, call);

		if (numOperands == 2)
			return SimplifyBinaryIntrinsic(iid, f.ReturnType, args[0], args[1], q, call);

		// Handle intrinsics with 3 or more arguments.
		switch (iid)
		{
		case .MaskedLoad, .MaskedGather:
			let maskArg = args[1];
			let passthruArg = args[2];
			// If the mask is all zeros or undef, the "passthru" argument is the result.
			if (MaskIsAllZeroOrUndef(maskArg))
				return passthruArg;
			return null;
		case .Fshl, .Fshr:
			let op0 = args[0];
			let op1 = args[1];
			let shAmtArg = args[2];

			// If both operands are undef, the result is undef.
			if (q.IsUndefValue(op0) && q.IsUndefValue(op1))
				return UndefValue.Get(f.ReturnType);

			// If shift amount is undef, assume it is zero.
			if (q.IsUndefValue(shAmtArg))
				return args[(iid == .Fshl) ? 0 : 1];

			APInt shAmtC = default;
			if (Match(shAmtArg, m_APInt(ref shAmtC)))
			{
				// If there's effectively no shift, return the 1st arg or 2nd arg.
				let bitWidth = APInt(shAmtC.Width, (uint64)shAmtC.Width);
				if (shAmtC.URem(bitWidth).IsZero)
					return args[(iid == .Fshl) ? 0 : 1];
			}

			// Rotating zero by anything is zero.
			if (Match(op0, m_Zero()) && Match(op1, m_Zero()))
				return Constant.NullValue(f.ReturnType);

			// Rotating -1 by anything is -1.
			if (Match(op0, m_AllOnes()) && Match(op1, m_AllOnes()))
				return Constant.AllOnesValue(f.ReturnType);

			return null;
		case .ExperimentalConstrainedFma:
			let fpi = (CallBase)call;
			if (let v = SimplifyFPOp(args, FastMathFlags(), q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value))
				return v;
			return null;
		case .Fma, .Fmuladd:
			if (let v = SimplifyFPOp(args, FastMathFlags(), q, .Ignore, .NearestTiesToEven))
				return v;
			return null;
		case .SmulFix, .SmulFixSat:
			var op0 = args[0];
			var op1 = args[1];
			let op2 = args[2];
			let returnType = f.ReturnType;

			// Canonicalize constant operand as Op1 (ConstantFolding handles the case
			// when both Op0 and Op1 are constant so we do not care about that special
			// case here).
			if (op0 is Constant)
				Swap!(op0, op1);

			// X * 0 -> 0
			if (Match(op1, m_Zero()))
				return Constant.NullValue(returnType);

			// X * undef -> 0
			if (q.IsUndefValue(op1))
				return Constant.NullValue(returnType);

			// X * (1 << Scale) -> X
			var scaledOne = APInt.OneBit(returnType.ScalarSizeInBits, (int)((ConstantInt)op2).ZExtValue);
			if ((!scaledOne.IsNegative) && Match(op1, m_SpecificInt(scaledOne)))
				return op0;

			return null;
		case .VectorInsert:
			let vec = args[0];
			let subVec = args[1];
			let idx = args[2];
			let returnType = f.ReturnType;

			// (insert_vector Y, (extract_vector X, 0), 0) -> X
			// where: Y is X, or Y is undef
			int idxN = (int)((ConstantInt)idx).ZExtValue;
			Value x = null;
			if (Match(subVec, m_Intrinsic(.VectorExtract, m_Value(ref x), m_Zero())) && (q.IsUndefValue(vec) || (vec == x)) && (idxN == 0) &&
				(x.mType == returnType))
				return x;

			return null;
		case .ExperimentalConstrainedFadd:
			let fpi = (CallBase)call;
			return SimplifyFAddInst(args[0], args[1], fpi.FastMathFlags, q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value);
		case .ExperimentalConstrainedFsub:
			let fpi = (CallBase)call;
			return SimplifyFSubInst(args[0], args[1], fpi.FastMathFlags, q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value);
		case .ExperimentalConstrainedFmul:
			let fpi = (CallBase)call;
			return SimplifyFMulInst(args[0], args[1], fpi.FastMathFlags, q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value);
		case .ExperimentalConstrainedFdiv:
			let fpi = (CallBase)call;
			return SimplifyFDivInst(args[0], args[1], fpi.FastMathFlags, q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value);
		case .ExperimentalConstrainedFrem:
			let fpi = (CallBase)call;
			return SimplifyFRemInst(args[0], args[1], fpi.FastMathFlags, q, fpi.ExceptionBehavior.Value, fpi.RoundingMode.Value);
		case .ExperimentalConstrainedLdexp:
			return SimplifyLdexp(args[0], args[1], q, true);
		case .ExperimentalGcRelocate:
			let gcr = (CallBase)call;
			let derivedPtr = gcr.DerivedPtr;
			let basePtr = gcr.BasePtr;

			// Undef is undef, even after relocation.
			if ((derivedPtr is UndefValue) || (basePtr is UndefValue))
				return UndefValue.Get(gcr.mType);

			if (let pt = gcr.mType.AsPointer)
			{
				// For now, the assumption is that the relocation of null will be null
				// for most any collector. If this ever changes, a corresponding hook
				// should be added to GCStrategy and this code should check it first.
				if (derivedPtr is ConstantPointerNull)
				{
					// Use null-pointer of gc_relocate's type to replace it.
					return ConstantPointerNull.Get(pt);
				}
			}
			return null;
		case .ExperimentalVpReverse:
			let vec = call.GetOperand(0);
			var evl = call.GetOperand(2);

			Value x = null;
			// vp.reverse(vp.reverse(X)) == X (mask doesn't matter)
			if (Match(vec, m_Intrinsic(.ExperimentalVpReverse, m_Value(ref x), m_Value(), m_Specific(evl))))
				return x;

			// vp.reverse(splat(X)) -> splat(X) (regardless of mask and EVL)
			if (IsSplatValue(vec))
				return vec;
			return null;
		default:
			return null;
		}
	}

	static Value TryConstantFoldCall(CallBase call, Value callee, Span<Value> args, SimplifyQuery q)
	{
		let f = callee as IRFunction;
		if ((f == null) || (!ConstantFolding.CanConstantFoldCallTo(call, f)))
			return null;

		let constantArgs = scope List<Constant>();
		constantArgs.Reserve(args.Length);
		for (let arg in args)
		{
			let c = arg as Constant;
			if (c == null)
			{
				if (arg is MetadataAsValue)
					continue;
				return null;
			}
			constantArgs.Add(c);
		}

		return ConstantFolding.ConstantFoldCall(call, f, constantArgs, q.mLibrary);
	}

	/// Given a callsite, callee, and arguments, fold the result or return null.
	public static Value SimplifyCall(CallBase call, Value callee, Span<Value> args, SimplifyQuery q)
	{
		// Args should not contain operand bundle operands.

		// musttail calls can only be simplified if they are also DCEd.
		// As we can't guarantee this here, don't simplify them.
		if (call.IsMustTailCall)
			return null;

		// call undef -> poison
		// call null -> poison
		if ((callee is UndefValue) || (callee is ConstantPointerNull))
			return PoisonValue.Get(call.mType);

		if (let v = TryConstantFoldCall(call, callee, args, q))
			return v;

		let f = callee as IRFunction;
		if ((f != null) && f.IsIntrinsic)
		{
			if (let ret = SimplifyIntrinsic(call, callee, args, q))
				return ret;
		}

		return null;
	}

	/// Given a constrained FP intrinsic call, tries to compute its simplified
	/// version. Returns a simplified result or null.
	///
	/// This function provides an additional contract: it guarantees that if
	/// simplification succeeds that the intrinsic is side effect free. As a result,
	/// successful simplification can be used to delete the intrinsic not just
	/// replace its result.
	public static Value SimplifyConstrainedFPCall(CallBase call, SimplifyQuery q)
	{
		var call;
		let args = scope List<Value>()..AddRange(call.Args);
		if (let v = TryConstantFoldCall(call, call.Callee, args, q))
			return v;
		if (let ret = SimplifyIntrinsic(call, call.Callee, args, q))
			return ret;
		return null;
	}

	/// Given operands for a Freeze, see if we can fold the result.
	public static Value SimplifyFreezeInst(Value op0, SimplifyQuery q)
	{
		// Use a utility function defined in ValueTracking.
		if (IsGuaranteedNotToBeUndefOrPoison(op0, q.mAssumptions, q.mContext, q.mTree))
			return op0;
		// We have room for improvement.
		return null;
	}

	/// Given a load instruction and its pointer operand, fold the result or return
	/// null.
	public static Value SimplifyLoadInst(MemoryInst li, Value ptrOp, SimplifyQuery q)
	{
		var ptrOp;
		if (li.IsVolatile)
			return null;

		if (let ptrOpC = ptrOp as Constant)
			return ConstantFolding.ConstantFoldLoadFromConstPtr(ptrOpC, li.mType, q.mLayout);

		// We can only fold the load if it is from a constant global with definitive
		// initializer. Skip expensive logic if this is not the case.
		var gv = GetUnderlyingObject(ptrOp) as GlobalVariable;
		if ((gv == null) || (!gv.mIsConstant) || (!gv.HasDefinitiveInitializer))
			return null;

		// If GlobalVariable's initializer is uniform, then return the constant
		// regardless of its offset.
		if (let c = ConstantFolding.ConstantFoldLoadFromUniformValue(gv.Initializer, li.mType, q.mLayout))
			return c;

		// Try to convert operand into a constant by stripping offsets while looking
		// through invariant.group intrinsics.
		var offset = APInt(q.mLayout.IndexBits(ptrOp.mType.AddressSpace), 0);
		ptrOp = ptrOp.StripAndAccumulateConstantOffsets(q.mLayout, ref offset, true, true);
		if (ptrOp == gv)
		{
			// Index size may have changed due to address space casts.
			offset = offset.SExtOrTrunc(q.mLayout.IndexBits(ptrOp.mType.AddressSpace));
			return ConstantFolding.ConstantFoldLoadFromConstPtr(gv, li.mType, offset, q.mLayout);
		}

		return null;
	}

	/// See if we can compute a simplified version of this instruction.
	/// If not, this returns null.
	static Value SimplifyInstructionWithOperands(Instruction inst, Span<Value> newOps, SimplifyQuery sq, int maxRecurse)
	{
		var newOps;

		let q = (sq.mContext != null) ? sq : sq.GetWithInstruction(inst);

		switch (inst.mOpcode)
		{
		case .FNeg:
			return SimplifyFNegInst(newOps[0], inst.FastMathFlags, q, maxRecurse);
		case .FAdd:
			return SimplifyFAddInst(newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .Add:
			return SimplifyAddInst(newOps[0], newOps[1], q.mFlagQuery.HasNoSignedWrap(inst), q.mFlagQuery.HasNoUnsignedWrap(inst), q, maxRecurse);
		case .FSub:
			return SimplifyFSubInst(newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .Sub:
			return SimplifySubInst(newOps[0], newOps[1], q.mFlagQuery.HasNoSignedWrap(inst), q.mFlagQuery.HasNoUnsignedWrap(inst), q, maxRecurse);
		case .FMul:
			return SimplifyFMulInst(newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .Mul:
			return SimplifyMulInst(newOps[0], newOps[1], q.mFlagQuery.HasNoSignedWrap(inst), q.mFlagQuery.HasNoUnsignedWrap(inst), q, maxRecurse);
		case .SDiv:
			return SimplifySDivInst(newOps[0], newOps[1], q.mFlagQuery.IsExact(inst), q, maxRecurse);
		case .UDiv:
			return SimplifyUDivInst(newOps[0], newOps[1], q.mFlagQuery.IsExact(inst), q, maxRecurse);
		case .FDiv:
			return SimplifyFDivInst(newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .SRem:
			return SimplifySRemInst(newOps[0], newOps[1], q, maxRecurse);
		case .URem:
			return SimplifyURemInst(newOps[0], newOps[1], q, maxRecurse);
		case .FRem:
			return SimplifyFRemInst(newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .Shl:
			return SimplifyShlInst(newOps[0], newOps[1], q.mFlagQuery.HasNoSignedWrap(inst), q.mFlagQuery.HasNoUnsignedWrap(inst), q, maxRecurse);
		case .LShr:
			return SimplifyLShrInst(newOps[0], newOps[1], q.mFlagQuery.IsExact(inst), q, maxRecurse);
		case .AShr:
			return SimplifyAShrInst(newOps[0], newOps[1], q.mFlagQuery.IsExact(inst), q, maxRecurse);
		case .And:
			return SimplifyAndInst(newOps[0], newOps[1], q, maxRecurse);
		case .Or:
			return SimplifyOrInst(newOps[0], newOps[1], q, maxRecurse);
		case .Xor:
			return SimplifyXorInst(newOps[0], newOps[1], q, maxRecurse);
		case .ICmp:
			return SimplifyICmpInst(((CmpInst)inst).CmpPredicate, newOps[0], newOps[1], q, maxRecurse);
		case .FCmp:
			return SimplifyFCmpInst(SameSignPredicate(((CmpInst)inst).mPredicate), newOps[0], newOps[1], inst.FastMathFlags, q, maxRecurse);
		case .Select:
			return SimplifySelectInst(newOps[0], newOps[1], newOps[2], q, maxRecurse);
		case .GetElementPtr:
			let gepi = (GetElementPtrInst)inst;
			return SimplifyGEPInst(gepi.GEPSourceType, newOps[0], newOps.Slice(1), gepi.GEPFlags, q, maxRecurse);
		case .InsertValue:
			let iv = (ValueIndexInst)inst;
			return SimplifyInsertValueInst(newOps[0], newOps[1], iv.mIndices, q, maxRecurse);
		case .InsertElement:
			return SimplifyInsertElementInst(newOps[0], newOps[1], newOps[2], q);
		case .ExtractValue:
			let evi = (ValueIndexInst)inst;
			return SimplifyExtractValueInst(newOps[0], evi.mIndices, q, maxRecurse);
		case .ExtractElement:
			return SimplifyExtractElementInst(newOps[0], newOps[1], q, maxRecurse);
		case .ShuffleVector:
			let svi = (ShuffleVectorInst)inst;
			return SimplifyShuffleVectorInst(newOps[0], newOps[1], svi.mMask, svi.mType, q, maxRecurse);
		case .PHI:
			// Values and blocks alternate in the operands.
			let incoming = scope List<Value>();
			for (int i = 0; i < newOps.Length; i += 2)
				incoming.Add(newOps[i]);
			return SimplifyPHINode((PHINode)inst, incoming, q);
		case .Call:
			return SimplifyCall((CallBase)inst, newOps.Back, newOps.DropBack(1 + ((CallBase)inst).NumTotalBundleOperands), q);
		case .Freeze:
			return SimplifyFreezeInst(newOps[0], q);
		case .Trunc, .ZExt, .SExt, .FPToUI, .FPToSI, .UIToFP, .SIToFP, .FPTrunc, .FPExt, .PtrToInt, .PtrToAddr, .IntToPtr, .BitCast, .AddrSpaceCast:
			return SimplifyCastInst(inst.mOpcode, newOps[0], inst.mType, q, maxRecurse);
		case .Alloca:
			// No simplifications for Alloca and it can't be constant folded.
			return null;
		case .Load:
			return SimplifyLoadInst((MemoryInst)inst, newOps[0], q);
		default:
			if (AllOf(newOps, scope (v) => v is Constant))
			{
				let newConstOps = scope List<Constant>();
				for (let op in newOps)
					newConstOps.Add((Constant)op);
				return ConstantFolding.ConstantFoldInstOperands(inst, newConstOps, q.mLayout, q.mLibrary);
			}
			return null;
		}
	}

	/// Like \p simplifyInstruction but the operands of \p I are replaced with
	/// \p NewOps. Returns a simplified value, or null if none was found.
	public static Value SimplifyInstructionWithOperands(Instruction inst, Span<Value> newOps, SimplifyQuery sq)
	{
		return SimplifyInstructionWithOperands(inst, newOps, sq, cRecursionLimit);
	}

	/// See if we can compute a simplified version of this instruction. If not,
	/// return null.
	public static Value Simplify(Instruction inst, SimplifyQuery sq)
	{
		var inst;
		let ops = scope List<Value>()..AddRange(inst.Operands);
		let result = SimplifyInstructionWithOperands(inst, ops, sq, cRecursionLimit);

		// If called on unreachable code, the instruction may simplify to itself.
		// Make life easier for users by detecting that case here, and returning a
		// safe value instead.
		return (result == inst) ? PoisonValue.Get(inst.mType) : result;
	}

	/// Implementation of recursive simplification through an instruction's
	/// uses.
	///
	/// This is the common implementation of the recursive simplification routines.
	/// If we have a pre-simplified value in 'SimpleV', that is forcibly used to
	/// replace the instruction 'I'. Otherwise, we simply add 'I' to the list of
	/// instructions to process and attempt to simplify it using
	/// InstructionSimplify. Recursively visited users which could not be
	/// simplified themselves are to the optional UnsimplifiedUsers set for
	/// further processing by the caller.
	///
	/// This routine returns 'true' only when *it* simplifies something. The passed
	/// in simplified value does not count toward this.
	static bool ReplaceAndRecursivelySimplifyImpl(Instruction inst, Value simpleV, TargetLibraryInfo tli, DominatorTree dt, AssumptionCache ac,
		SetVector<Instruction> unsimplifiedUsers = null)
	{
		var inst;
		var simpleV;
		bool simplified = false;
		let worklist = scope SetVector<Instruction>();
		let dl = inst.DataLayout;

		// If we have an explicit value to collapse to, do that round of the
		// simplification loop by hand initially.
		if (simpleV != null)
		{
			for (let u in inst.Users)
			{
				if (u != inst)
					worklist.Add((Instruction)u);
			}

			// Replace the instruction with its simplified value.
			inst.ReplaceAllUsesWith(simpleV);

			if ((!inst.IsEHPad) && (!inst.IsTerminator) && (!inst.MayHaveSideEffects))
				inst.EraseFromParent();
		}
		else
			worklist.Add(inst);

		// Note that we must test the size on each iteration, the worklist can grow.
		for (int idx = 0; idx != worklist.Count; idx++)
		{
			inst = worklist[idx];

			// See if this instruction simplifies.
			simpleV = Simplify(inst, SimplifyQuery(dl, tli, dt, ac));
			if (simpleV == null)
			{
				if (unsimplifiedUsers != null)
					unsimplifiedUsers.Add(inst);
				continue;
			}

			simplified = true;

			// Stash away all the uses of the old instruction so we can check them for
			// recursive simplifications after a RAUW. This is cheaper than checking all
			// uses of To on the recursive step in most cases.
			for (let u in inst.Users)
				worklist.Add((Instruction)u);

			// Replace the instruction with its simplified value.
			inst.ReplaceAllUsesWith(simpleV);

			if ((!inst.IsEHPad) && (!inst.IsTerminator) && (!inst.MayHaveSideEffects))
				inst.EraseFromParent();
		}
		return simplified;
	}

	/// Replace all uses of 'I' with 'SimpleV' and simplify the uses recursively.
	///
	/// This first performs a normal RAUW of I with SimpleV. It then recursively
	/// attempts to simplify those users updated by the operation. The 'I'
	/// instruction must not be equal to the simplified value 'SimpleV'.
	/// If UnsimplifiedUsers is provided, instructions that could not be simplified
	/// are added to it.
	///
	/// The function returns true if any simplifications were performed.
	public static bool ReplaceAndRecursivelySimplify(Instruction inst, Value simpleV, TargetLibraryInfo tli = null, DominatorTree dt = null,
		AssumptionCache ac = null, SetVector<Instruction> unsimplifiedUsers = null)
	{
		return ReplaceAndRecursivelySimplifyImpl(inst, simpleV, tli, dt, ac, unsimplifiedUsers);
	}

	/// A query with all analyses of the function that are at hand.
	public static SimplifyQuery GetBestSimplifyQuery(AnalysisManager analyses, IRFunction func) =>
		SimplifyQuery(func.DataLayout, analyses.GetCached<TargetLibraryInfo>(func), analyses.GetCached<DominatorTree>(func),
			analyses.GetCached<AssumptionCache>(func));
}
