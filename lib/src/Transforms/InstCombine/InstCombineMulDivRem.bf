// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineMulDivRem.cpp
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
	/// The specific integer value is used in a context where it is known to be
	/// non-zero.  If this allows us to simplify the computation, do so and return
	/// the new operand, otherwise return null.
	static Value SimplifyValueKnownNonZero(Value v, InstCombiner ic, Instruction cxtI)
	{
		// If V has multiple uses, then we would have to do more analysis to determine
		// if this is safe.  For example, the use could be in dynamically unreached
		// code.
		if (!v.HasOneUse)
			return null;

		bool madeChange = false;

		// ((1 << A) >>u B) --> (1 << (A-B))
		// Because V cannot be zero, we know that B is less than A.
		Value a = null;
		Value b = null;
		Value one = null;
		if (Match(v, m_LShr(m_OneUse(m_Shl(m_Value(ref one), m_Value(ref a))), m_Value(ref b))) && Match(one, m_One()))
		{
			a = ic.mBuilder.CreateSub(a, b);
			return ic.mBuilder.CreateShl(one, a);
		}

		// (PowerOfTwo >>u B) --> isExact since shifting out the result would make it
		// inexact.  Similarly for <<.
		let inst = AsBinaryOperator(v);
		if ((inst != null) && inst.IsLogicalShift && ic.IsKnownToBeAPowerOfTwo(inst.GetOperand(0), false, cxtI))
		{
			{
				// We know that this is an exact/nuw shift and that the input is a
				// non-zero context as well.
				let guard = scope InsertPointGuard(ic.mBuilder);
				ic.mBuilder.SetInsertPoint(inst);
				if (let v2 = SimplifyValueKnownNonZero(inst.GetOperand(0), ic, cxtI))
				{
					ic.ReplaceOperand(inst, 0, v2);
					madeChange = true;
				}
			}

			if ((inst.mOpcode == .LShr) && !inst.IsExact)
			{
				inst.SetIsExact();
				madeChange = true;
			}

			if ((inst.mOpcode == .Shl) && !inst.HasNoUnsignedWrap)
			{
				inst.SetHasNoUnsignedWrap();
				madeChange = true;
			}
		}

		// TODO: Lots more we could do here:
		//    If V is a phi node, we can call this on each of its operands.
		//    "select cond, X, 0" can simplify to "X".
		return madeChange ? v : null;
	}

	// TODO: This is a specific form of a much more general pattern.
	//       We could detect a select with any binop identity constant, or we
	//       could use SimplifyBinOp to see if either arm of the select reduces.
	//       But that needs to be done carefully and/or while removing potential
	//       reverse canonicalizations as in InstCombiner::foldSelectIntoOp().
	static Value FoldMulSelectToNegate(Instruction inst, FoldingBuilder builder)
	{
		Value cond = null;
		Value otherOp = null;

		// mul (select Cond, 1, -1), OtherOp --> select Cond, OtherOp, -OtherOp
		// mul OtherOp, (select Cond, 1, -1) --> select Cond, OtherOp, -OtherOp
		if (Match(inst, m_c_Mul(m_OneUse(m_Select(m_Value(ref cond), m_One(), m_AllOnes())), m_Value(ref otherOp))))
		{
			bool hasAnyNoWrap = inst.HasNoSignedWrap || inst.HasNoUnsignedWrap;
			let neg = builder.CreateNeg(otherOp, "", hasAnyNoWrap);
			return builder.CreateSelect(cond, otherOp, neg);
		}
		// mul (select Cond, -1, 1), OtherOp --> select Cond, -OtherOp, OtherOp
		// mul OtherOp, (select Cond, -1, 1) --> select Cond, -OtherOp, OtherOp
		if (Match(inst, m_c_Mul(m_OneUse(m_Select(m_Value(ref cond), m_AllOnes(), m_One())), m_Value(ref otherOp))))
		{
			bool hasAnyNoWrap = inst.HasNoSignedWrap || inst.HasNoUnsignedWrap;
			let neg = builder.CreateNeg(otherOp, "", hasAnyNoWrap);
			return builder.CreateSelect(cond, neg, otherOp);
		}

		// fmul (select Cond, 1.0, -1.0), OtherOp --> select Cond, OtherOp, -OtherOp
		// fmul OtherOp, (select Cond, 1.0, -1.0) --> select Cond, OtherOp, -OtherOp
		if (Match(inst, m_c_FMul(m_OneUse(m_Select(m_Value(ref cond), m_SpecificFP(1.0), m_SpecificFP(-1.0))), m_Value(ref otherOp))))
			return builder.CreateSelectFMF(cond, otherOp, builder.CreateFNegFMF(otherOp, inst), inst);

		// fmul (select Cond, -1.0, 1.0), OtherOp --> select Cond, -OtherOp, OtherOp
		// fmul OtherOp, (select Cond, -1.0, 1.0) --> select Cond, -OtherOp, OtherOp
		if (Match(inst, m_c_FMul(m_OneUse(m_Select(m_Value(ref cond), m_SpecificFP(-1.0), m_SpecificFP(1.0))), m_Value(ref otherOp))))
			return builder.CreateSelectFMF(cond, builder.CreateFNegFMF(otherOp, inst), otherOp, inst);

		return null;
	}

	/// Reduce integer multiplication patterns that contain a (+/-1 << Z) factor.
	/// Callers are expected to call this twice to handle commuted patterns.
	static Value FoldMulShl1(Instruction mul, bool commuteOperands, FoldingBuilder builder)
	{
		var x = mul.GetOperand(0);
		var y = mul.GetOperand(1);
		if (commuteOperands)
			Swap!(x, y);

		bool hasNSW = mul.HasNoSignedWrap;
		bool hasNUW = mul.HasNoUnsignedWrap;

		// X * (1 << Z) --> X << Z
		Value z = null;
		if (Match(y, m_Shl(m_One(), m_Value(ref z))))
		{
			bool propagateNSW = hasNSW && ((User)y).HasNoSignedWrap;
			return builder.CreateShl(x, z, mul.Name, hasNUW, propagateNSW);
		}

		// Similar to above, but an increment of the shifted value becomes an add:
		// X * ((1 << Z) + 1) --> (X * (1 << Z)) + X --> (X << Z) + X
		// This increases uses of X, so it may require a freeze, but that is still
		// expected to be an improvement because it removes the multiply.
		Instruction shift = null;
		if (Match(y, m_OneUse(m_Add(m_BinOp(ref shift), m_One()))) && Match(shift, m_OneUse(m_Shl(m_One(), m_Value(ref z)))))
		{
			bool propagateNSW = hasNSW && shift.HasNoSignedWrap;
			var frX = x;
			if (!IsGuaranteedNotToBeUndef(x))
				frX = builder.CreateFreeze(x, scope $"{x.Name}.fr");
			let shl = builder.CreateShl(frX, z, "mulshl", hasNUW, propagateNSW);
			return builder.CreateAdd(shl, frX, mul.Name, hasNUW, propagateNSW);
		}

		// Similar to above, but a decrement of the shifted value is disguised as
		// 'not' and becomes a sub:
		// X * (~(-1 << Z)) --> X * ((1 << Z) - 1) --> (X << Z) - X
		// This increases uses of X, so it may require a freeze, but that is still
		// expected to be an improvement because it removes the multiply.
		if (Match(y, m_OneUse(m_Not(m_OneUse(m_Shl(m_AllOnes(), m_Value(ref z)))))))
		{
			var frX = x;
			if (!IsGuaranteedNotToBeUndef(x))
				frX = builder.CreateFreeze(x, scope $"{x.Name}.fr");
			let shl = builder.CreateShl(frX, z, "mulshl");
			return builder.CreateSub(shl, frX, mul.Name);
		}

		return null;
	}

	// If we have the following pattern,
	// X = 1.0/sqrt(a)
	// R1 = X * X
	// R2 = a/sqrt(a)
	// then this method collects all the instructions that match R1 and R2.
	static bool GetFSqrtDivOptPattern(Instruction div, SetVector<Instruction> r1, SetVector<Instruction> r2)
	{
		Value a = null;
		if (Match(div, m_FDiv(m_FPOne(), m_Sqrt(m_Value(ref a)))) || Match(div, m_FDiv(m_SpecificFP(-1.0), m_Sqrt(m_Value(ref a)))))
		{
			for (let u in div.Users)
			{
				let inst = (Instruction)u;
				if (Match(inst, m_FMul(m_Specific(div), m_Specific(div))))
					r1.Add(inst);
			}

			let ci = (CallBase)div.GetOperand(1);
			for (let u in ci.Users)
			{
				let inst = (Instruction)u;
				if (Match(inst, m_FDiv(m_Specific(a), m_Sqrt(m_Specific(a)))))
					r2.Add(inst);
			}
		}
		return !r1.IsEmpty && !r2.IsEmpty;
	}

	// Check legality for transforming
	// x = 1.0/sqrt(a)
	// r1 = x * x;
	// r2 = a/sqrt(a);
	//
	// TO
	//
	// r1 = 1/a
	// r2 = sqrt(a)
	// x = r1 * r2
	// This transform works only when 'a' is known positive.
	static bool IsFSqrtDivToFMulLegal(Instruction x, SetVector<Instruction> r1, SetVector<Instruction> r2)
	{
		// Check if the required pattern for the transformation exists.
		if (!GetFSqrtDivOptPattern(x, r1, r2))
			return false;

		let bBx = x.mParent;
		let bBr1 = r1[0].mParent;
		let bBr2 = r2[0].mParent;

		let fSqrt = (CallBase)x.GetOperand(1);
		if (!fSqrt.HasAllowReassoc || !fSqrt.HasNoNaNs || !fSqrt.HasNoSignedZeros || !fSqrt.HasNoInfs)
			return false;

		// We change x = 1/sqrt(a) to x = sqrt(a) * 1/a . This change isn't allowed
		// by recip fp as it is strictly meant to transform ops of type a/b to
		// a * 1/b. So, this can be considered as algebraic rewrite and reassoc flag
		// has been used(rather abused)in the past for algebraic rewrites.
		if (!x.HasAllowReassoc || !x.HasAllowReciprocal || !x.HasNoInfs)
			return false;

		// Check the constraints on X, R1 and R2 combined.
		// fdiv instruction and one of the multiplications must reside in the same
		// block. If not, the optimized code may execute more ops than before and
		// this may hamper the performance.
		if ((bBx != bBr1) && (bBx != bBr2))
			return false;

		// Check the constraints on instructions in R1.
		if (AnyOf(r1.mItems, scope [&] (inst) =>
			{
				// When you have multiple instructions residing in R1 and R2
				// respectively, it's difficult to generate combinations of (R1,R2) and
				// then check if we have the required pattern. So, for now, just be
				// conservative.
				return (inst.mParent != bBr1) || !inst.HasAllowReassoc;
			}))
			return false;

		// Check the constraints on instructions in R2.
		return AllOf(r2.mItems, scope [&] (inst) =>
			{
				// When you have multiple instructions residing in R1 and R2
				// respectively, it's difficult to generate combination of (R1,R2) and
				// then check if we have the required pattern. So, for now, just be
				// conservative.
				return (inst.mParent == bBr2) && inst.HasAllowReassoc;
			});
	}

	/// True if the multiply can not be expressed in an int this size.
	static bool MultiplyOverflows(APInt c1, APInt c2, ref APInt product, bool isSigned)
	{
		bool overflow = false;
		product = isSigned ? c1.SMulOv(c2, out overflow) : c1.UMulOv(c2, out overflow);
		return overflow;
	}

	/// True if C1 is a multiple of C2. Quotient contains C1/C2.
	static bool IsMultiple(APInt c1, APInt c2, ref APInt quotient, bool isSigned)
	{
		// Bail if we will divide by zero.
		if (c2.IsZero)
			return false;

		// Bail if we would divide INT_MIN by -1.
		if (isSigned && c1.IsSignedMin && c2.IsAllOnes)
			return false;

		var remainder = APInt(c1.Width, 0, isSigned);
		if (isSigned)
			APInt.SDivRem(c1, c2, out quotient, out remainder);
		else
			APInt.UDivRem(c1, c2, out quotient, out remainder);

		return remainder.IsZero;
	}

	static Value FoldIDivShl(Instruction inst, FoldingBuilder builder)
	{
		bool isSigned = inst.mOpcode == .SDiv;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = inst.mType;

		Value x = null;
		Value y = null;
		Value z = null;

		// With appropriate no-wrap constraints, remove a common factor in the
		// dividend and divisor that is disguised as a left-shifted value.
		if (Match(op1, m_Shl(m_Value(ref x), m_Value(ref z))) && Match(op0, m_c_Mul(m_Specific(x), m_Value(ref y))))
		{
			// Both operands must have the matching no-wrap for this kind of division.
			let mul = (User)op0;
			let shl = (User)op1;
			bool hasNUW = mul.HasNoUnsignedWrap && shl.HasNoUnsignedWrap;
			bool hasNSW = mul.HasNoSignedWrap && shl.HasNoSignedWrap;

			// (X * Y) u/ (X << Z) --> Y u>> Z
			if (!isSigned && hasNUW)
				return builder.CreateLShr(y, z, "", inst.IsExact);

			// (X * Y) s/ (X << Z) --> Y s/ (1 << Z)
			if (isSigned && hasNSW && (op0.HasOneUse || op1.HasOneUse))
			{
				let shl = builder.CreateShl(ConstantInt.Get(ty, 1), z);
				return builder.CreateSDiv(y, shl, "", inst.IsExact);
			}
		}

		// With appropriate no-wrap constraints, remove a common factor in the
		// dividend and divisor that is disguised as a left-shift amount.
		if (Match(op0, m_Shl(m_Value(ref x), m_Value(ref z))) && Match(op1, m_Shl(m_Value(ref y), m_Specific(z))))
		{
			let shl0 = (User)op0;
			let shl1 = (User)op1;

			// For unsigned div, we need 'nuw' on both shifts or
			// 'nsw' on both shifts + 'nuw' on the dividend.
			// (X << Z) / (Y << Z) --> X / Y
			if (!isSigned && ((shl0.HasNoUnsignedWrap && shl1.HasNoUnsignedWrap) ||
				(shl0.HasNoUnsignedWrap && shl0.HasNoSignedWrap && shl1.HasNoSignedWrap)))
				return builder.CreateUDiv(x, y, "", inst.IsExact);

			// For signed div, we need 'nsw' on both shifts + 'nuw' on the divisor.
			// (X << Z) / (Y << Z) --> X / Y
			if (isSigned && shl0.HasNoSignedWrap && shl1.HasNoSignedWrap && shl1.HasNoUnsignedWrap)
				return builder.CreateSDiv(x, y, "", inst.IsExact);
		}

		// If X << Y and X << Z does not overflow, then:
		// (X << Y) / (X << Z) -> (1 << Y) / (1 << Z) -> 1 << Y >> Z
		if (Match(op0, m_Shl(m_Value(ref x), m_Value(ref y))) && Match(op1, m_Shl(m_Specific(x), m_Value(ref z))))
		{
			let shl0 = (User)op0;
			let shl1 = (User)op1;

			if (isSigned ? shl0.HasNoSignedWrap && shl1.HasNoSignedWrap : shl0.HasNoUnsignedWrap && shl1.HasNoUnsignedWrap)
			{
				let one = ConstantInt.Get(x.mType, 1);
				// Only preserve the nsw flag if dividend has nsw
				// or divisor has nsw and operator is sdiv.
				let dividend = builder.CreateShl(one, y, "shl.dividend", true, isSigned ? shl0.HasNoUnsignedWrap ||
					shl1.HasNoUnsignedWrap : shl0.HasNoSignedWrap);
				return builder.CreateLShr(dividend, z, "", inst.IsExact);
			}
		}

		return null;
	}

	/// If we have zero-extended operands of an unsigned div or rem, we may be able
	/// to narrow the operation (sink the zext below the math).
	static Instruction NarrowUDivURem(Instruction inst, InstCombiner ic)
	{
		Opcode opcode = inst.mOpcode;
		let n = inst.GetOperand(0);
		let d = inst.GetOperand(1);
		let ty = inst.mType;
		Value x = null;
		Value y = null;
		if (Match(n, m_ZExt(m_Value(ref x))) && Match(d, m_ZExt(m_Value(ref y))) && (x.mType == y.mType) && (n.HasOneUse || d.HasOneUse))
		{
			// udiv (zext X), (zext Y) --> zext (udiv X, Y)
			// urem (zext X), (zext Y) --> zext (urem X, Y)
			let narrowOp = ic.mBuilder.CreateBinOp(opcode, x, y);
			return Instruction.CreateCast(.ZExt, narrowOp, ty);
		}

		Constant c = null;
		let dl = ic.DataLayout;
		if ((n is Instruction) && Match(n, m_OneUse(m_ZExt(m_Value(ref x)))) && Match(d, m_Constant(ref c)))
		{
			// If the constant is the same in the smaller type, use the narrow version.
			let truncC = ConstantFolding.GetLosslessUnsignedTrunc(c, x.mType, dl);
			if (truncC == null)
				return null;

			// udiv (zext X), C --> zext (udiv X, C')
			// urem (zext X), C --> zext (urem X, C')
			return Instruction.CreateCast(.ZExt, ic.mBuilder.CreateBinOp(opcode, x, truncC), ty);
		}
		if ((d is Instruction) && Match(d, m_OneUse(m_ZExt(m_Value(ref x)))) && Match(n, m_Constant(ref c)))
		{
			// If the constant is the same in the smaller type, use the narrow version.
			let truncC = ConstantFolding.GetLosslessUnsignedTrunc(c, x.mType, dl);
			if (truncC == null)
				return null;

			// udiv C, (zext X) --> zext (udiv C', X)
			// urem C, (zext X) --> zext (urem C', X)
			return Instruction.CreateCast(.ZExt, ic.mBuilder.CreateBinOp(opcode, truncC, x), ty);
		}

		return null;
	}

	/// Remove negation and try to reassociate constant math.
	static Instruction FoldFDivConstantDividend(Instruction inst)
	{
		Constant c = null;
		if (!Match(inst.GetOperand(0), m_Constant(ref c)))
			return null;

		// C / -X --> -C / X
		Value x = null;
		let dl = inst.DataLayout;
		if (Match(inst.GetOperand(1), m_FNeg(m_Value(ref x))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
				return Instruction.CreateFDivFMF(negC, x, inst);
		}

		if (!inst.HasAllowReassoc || !inst.HasAllowReciprocal)
			return null;

		// Try to reassociate C / X expressions where X includes another constant.
		Constant c2 = null;
		Constant newC = null;
		if (Match(inst.GetOperand(1), m_FMul(m_Value(ref x), m_Constant(ref c2))))
		{
			// C / (X * C2) --> (C / C2) / X
			newC = ConstantFolding.ConstantFoldBinaryOpOperands(.FDiv, c, c2, dl);
		}
		else if (Match(inst.GetOperand(1), m_FDiv(m_Value(ref x), m_Constant(ref c2))))
		{
			// C / (X / C2) --> (C * C2) / X
			newC = ConstantFolding.ConstantFoldBinaryOpOperands(.FMul, c, c2, dl);
		}
		// Disallow denormal constants because we don't know what would happen
		// on all targets.
		// TODO: Use Intrinsic::canonicalize or let function attributes tell us that
		// denorms are flushed?
		if ((newC == null) || !newC.IsNormalFP)
			return null;

		return Instruction.CreateFDivFMF(newC, x, inst);
	}

	/// Negate the exponent of pow/exp to fold division-by-pow() into multiply.
	static Instruction FoldFDivPowDivisor(Instruction inst, FoldingBuilder builder)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ii = AsIntrinsicInst(op1);
		if ((ii == null) || !ii.HasOneUse || !inst.HasAllowReassoc || !inst.HasAllowReciprocal)
			return null;

		// Z / pow(X, Y) --> Z * pow(X, -Y)
		// Z / exp{2}(Y) --> Z * exp{2}(-Y)
		// In the general case, this creates an extra instruction, but fmul allows
		// for better canonicalization and optimization than fdiv.
		IntrinsicID iid = ii.IntrinsicID;
		let args = scope List<Value>();
		switch (iid)
		{
		case .Pow:
			args.Add(ii.GetOperand(0));
			args.Add(builder.CreateFNegFMF(ii.GetOperand(1), inst));
		case .Powi:
			// Require 'ninf' assuming that makes powi(X, -INT_MIN) acceptable.
			// That is, X ** (huge negative number) is 0.0, ~1.0, or INF and so
			// dividing by that is INF, ~1.0, or 0.0. Code that uses powi allows
			// non-standard results, so this corner case should be acceptable if the
			// code rules out INF values.
			if (!inst.HasNoInfs)
				return null;
			args.Add(ii.GetOperand(0));
			args.Add(builder.CreateNeg(ii.GetOperand(1)));
						let pow = builder.CreateIntrinsic(iid, scope IRType[](inst.mType, ii.GetOperand(1).mType), args, inst);
			return Instruction.CreateFMulFMF(op0, pow, inst);
		case .Exp, .Exp2:
			args.Add(builder.CreateFNegFMF(ii.GetOperand(0), inst));
		default:
			return null;
		}
		let pow = builder.CreateIntrinsic(iid, scope IRType[](inst.mType), args, inst);
		return Instruction.CreateFMulFMF(op0, pow, inst);
	}

	/// Convert div to mul if we have an sqrt divisor iff sqrt's operand is a fdiv
	/// instruction.
	static Instruction FoldFDivSqrtDivisor(Instruction inst, FoldingBuilder builder)
	{
		// X / sqrt(Y / Z) -->  X * sqrt(Z / Y)
		if (!inst.HasAllowReassoc || !inst.HasAllowReciprocal)
			return null;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ii = AsIntrinsicInst(op1);
		if ((ii == null) || (ii.IntrinsicID != .Sqrt) || !ii.HasOneUse || !ii.HasAllowReassoc || !ii.HasAllowReciprocal)
			return null;

		Value y = null;
		Value z = null;
		let divOp = ii.GetOperand(0) as Instruction;
		if (divOp == null)
			return null;
		if (!Match(divOp, m_FDiv(m_Value(ref y), m_Value(ref z))))
			return null;
		if (!divOp.HasAllowReassoc || !inst.HasAllowReciprocal || !divOp.HasOneUse)
			return null;
		let swapDiv = builder.CreateFDivFMF(z, y, divOp);
		let newSqrt = builder.CreateUnaryIntrinsic(ii.IntrinsicID, swapDiv, ii);
		return Instruction.CreateFMulFMF(op0, newSqrt, inst);
	}

	// Change
	// X = 1/sqrt(a)
	// R1 = X * X
	// R2 = a * X
	//
	// TO
	//
	// FDiv = 1/a
	// FSqrt = sqrt(a)
	// FMul = FDiv * FSqrt
	// Replace Uses Of R1 With FDiv
	// Replace Uses Of R2 With FSqrt
	// Replace Uses Of X With FMul
	static Instruction ConvertFSqrtDivIntoFMul(CallBase ci, Instruction x, SetVector<Instruction> r1, SetVector<Instruction> r2, FoldingBuilder b,
		InstCombiner ic)
	{
		b.SetInsertPoint(x);

		// Have an instruction that is representative of all of instructions in R1 and
		// get the most common fpmath metadata and fast-math flags on it.
		let sqrtOp = ci.GetOperand(0);
		let fDiv = (Instruction)b.CreateFDiv(ConstantFP.Get(x.mType, 1.0), sqrtOp);
		var r1FPMathMDNode = r1[0].GetMetadata((int)MDKind.FPMath);
		var r1FMF = r1[0].FastMathFlags;
		// Common FMF
		for (let inst in r1)
		{
			r1FPMathMDNode = MDNode.MostGenericFPMath(r1FPMathMDNode, inst.GetMetadata((int)MDKind.FPMath));
			r1FMF &= inst.FastMathFlags;
			ic.ReplaceInstUsesWith(inst, fDiv);
			ic.EraseInstFromFunction(inst);
		}
		fDiv.SetMetadata((int)MDKind.FPMath, r1FPMathMDNode);
		fDiv.CopyFastMathFlags(r1FMF);

		// Have a single sqrt call instruction that is representative of all of
		// instructions in R2 and get the most common fpmath metadata and fast-math
		// flags on it.
		let fSqrt = (CallBase)ci.Clone();
		fSqrt.InsertBefore(ci);
		var r2FPMathMDNode = r2[0].GetMetadata((int)MDKind.FPMath);
		var r2FMF = r2[0].FastMathFlags;
		// Common FMF
		for (let inst in r2)
		{
			r2FPMathMDNode = MDNode.MostGenericFPMath(r2FPMathMDNode, inst.GetMetadata((int)MDKind.FPMath));
			r2FMF &= inst.FastMathFlags;
			ic.ReplaceInstUsesWith(inst, fSqrt);
			ic.EraseInstFromFunction(inst);
		}
		fSqrt.SetMetadata((int)MDKind.FPMath, r2FPMathMDNode);
		fSqrt.CopyFastMathFlags(r2FMF);

		Instruction fMul = null;
		// If X = -1/sqrt(a) initially,then FMul = -(FDiv * FSqrt)
		if (Match(x, m_FDiv(m_SpecificFP(-1.0), m_Specific(ci))))
		{
			let mul = b.CreateFMul(fDiv, fSqrt);
			fMul = (Instruction)b.CreateFNeg(mul);
		}
		else
			fMul = (Instruction)b.CreateFMul(fDiv, fSqrt);
		fMul.CopyMetadata(x);
		fMul.CopyFastMathFlags(FastMathFlags.IntersectRewrite(r1FMF, r2FMF) | FastMathFlags.UnionValue(r1FMF, r2FMF));
		return ic.ReplaceInstUsesWith(x, fMul);
	}

	// Variety of transform for:
	//  (urem/srem (mul X, Y), (mul X, Z))
	//  (urem/srem (shl X, Y), (shl X, Z))
	//  (urem/srem (shl Y, X), (shl Z, X))
	// NB: The shift cases are really just extensions of the mul case. We treat
	// shift as Val * (1 << Amt).
	static Instruction SimplifyIRemMulShl(Instruction inst, InstCombiner ic)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value x = null;
		APInt y = default;
		APInt z = default;
		bool shiftByX = false;

		// If V is not nullptr, it will be matched using m_Specific.
		bool MatchShiftOrMulXC(Value op, ref Value v, ref APInt c, ref bool preserveNSW)
		{
			APInt tmp = default;
			if (((v == null) && Match(op, m_Mul(m_Value(ref v), m_APInt(ref tmp)))) ||
				((v != null) && Match(op, m_Mul(m_Specific(v), m_APInt(ref tmp)))))
				c = tmp;
			else if (((v == null) && Match(op, m_Shl(m_Value(ref v), m_APInt(ref tmp)))) ||
				((v != null) && Match(op, m_Shl(m_Specific(v), m_APInt(ref tmp)))))
			{
				c = APInt(tmp.Width, 1).Shl(tmp);
				// We cannot preserve NSW when shifting by BW - 1.
				preserveNSW = tmp.ULt((uint64)(tmp.Width - 1));
			}
			if (!tmp.IsNone)
				return true;

			// Reset `V` so we don't start with specific value on next match attempt.
			v = null;
			return false;
		}

		bool MatchShiftCX(Value op, ref APInt c, ref Value v)
		{
			APInt tmp = default;
			if (((v == null) && Match(op, m_Shl(m_APInt(ref tmp), m_Value(ref v)))) ||
				((v != null) && Match(op, m_Shl(m_APInt(ref tmp), m_Specific(v)))))
			{
				c = tmp;
				return true;
			}

			// Reset `V` so we don't start with specific value on next match attempt.
			v = null;
			return false;
		}

		bool op0PreserveNSW = true;
		bool op1PreserveNSW = true;
		if (MatchShiftOrMulXC(op0, ref x, ref y, ref op0PreserveNSW) && MatchShiftOrMulXC(op1, ref x, ref z, ref op1PreserveNSW))
		{
			// pass
		}
		else if (MatchShiftCX(op0, ref y, ref x) && MatchShiftCX(op1, ref z, ref x))
			shiftByX = true;
		else
			return null;

		bool isSRem = inst.mOpcode == .SRem;

		let bo0 = (User)op0;
		// TODO: We may be able to deduce more about nsw/nuw of BO0/BO1 based on Y >=
		// Z or Z >= Y.
		bool bo0HasNSW = op0PreserveNSW && bo0.HasNoSignedWrap;
		bool bo0HasNUW = bo0.HasNoUnsignedWrap;
		bool bo0NoWrap = isSRem ? bo0HasNSW : bo0HasNUW;

		let remYZ = isSRem ? y.SRem(z) : y.URem(z);
		// (rem (mul nuw/nsw X, Y), (mul X, Z))
		//      if (rem Y, Z) == 0
		//          -> 0
		if (remYZ.IsZero && bo0NoWrap)
			return ic.ReplaceInstUsesWith(inst, Constant.NullValue(inst.mType));

		// Helper function to emit either (RemSimplificationC << X) or
		// (RemSimplificationC * X) depending on whether we matched Op0/Op1 as
		// (shl V, X) or (mul V, X) respectively.
		Instruction CreateMulOrShift(APInt remSimplificationC)
		{
			let remSimplification = ConstantInt.Get(inst.mType, remSimplificationC);
			return shiftByX ? Instruction.CreateShl(remSimplification, x) : Instruction.CreateMul(x, remSimplification);
		}

		let bo1 = (User)op1;
		bool bo1HasNSW = op1PreserveNSW && bo1.HasNoSignedWrap;
		bool bo1HasNUW = bo1.HasNoUnsignedWrap;
		bool bo1NoWrap = isSRem ? bo1HasNSW : bo1HasNUW;
		// (rem (mul X, Y), (mul nuw/nsw X, Z))
		//      if (rem Y, Z) == Y
		//          -> (mul nuw/nsw X, Y)
		if ((remYZ == y) && bo1NoWrap)
		{
			let bo = CreateMulOrShift(y);
			// Copy any overflow flags from Op0.
			bo.SetHasNoSignedWrap(isSRem || bo0HasNSW);
			bo.SetHasNoUnsignedWrap(!isSRem || bo0HasNUW);
			return bo;
		}

		// (rem (mul nuw/nsw X, Y), (mul {nsw} X, Z))
		//      if Y >= Z
		//          -> (mul {nuw} nsw X, (rem Y, Z))
		if (y.UGe(z) && (isSRem ? bo0HasNSW && bo1HasNSW : bo0HasNUW))
		{
			let bo = CreateMulOrShift(remYZ);
			bo.SetHasNoSignedWrap();
			bo.SetHasNoUnsignedWrap(bo0HasNUW);
			return bo;
		}

		return null;
	}

	public Instruction VisitMul(Instruction inst)
	{
		var inst;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		if (let v = InstructionSimplify.SimplifyMulInst(op0, op1, inst.HasNoSignedWrap, inst.HasNoUnsignedWrap, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		let ty = inst.mType;
		int bitWidth = ty.ScalarSizeInBits;
		bool hasNSW = inst.HasNoSignedWrap;
		bool hasNUW = inst.HasNoUnsignedWrap;

		// X * -1 --> 0 - X
		if (Match(op1, m_AllOnes()))
			return hasNSW ? Instruction.CreateNSWNeg(op0) : Instruction.CreateNeg(op0);

		{
			// Also allow combining multiply instructions on vectors.
			Value newOp = null;
			Constant c1 = null;
			Constant c2 = null;
			APInt iVal = default;
			if (Match(inst, m_Mul(m_Shl(m_Value(ref newOp), m_ImmConstant(ref c2)), m_ImmConstant(ref c1))) && Match(c1, m_APInt(ref iVal)))
			{
				// ((X << C2)*C1) == (X * (C1 << C2))
				let shl = ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, c1, c2, mLayout);
				let mul = (Instruction)inst.GetOperand(0);
				let bo = Instruction.CreateMul(newOp, shl);
				if (hasNUW && mul.HasNoUnsignedWrap)
					bo.SetHasNoUnsignedWrap();
				if (hasNSW && mul.HasNoSignedWrap && shl.IsNotMinSignedValue)
					bo.SetHasNoSignedWrap();
				return bo;
			}

			if (Match(inst, m_Mul(m_Value(ref newOp), m_Constant(ref c1))))
			{
				// Replace X*(2^C) with X << C, where C is either a scalar or a vector.
				if (let newCst = ConstantExpr.ExactLogBase2(c1))
				{
					let shl = Instruction.CreateShl(newOp, newCst);

					if (hasNUW)
						shl.SetHasNoUnsignedWrap();
					if (hasNSW)
					{
						APInt v = default;
						if (Match(newCst, m_APInt(ref v)) && !v.IsValue((uint64)(v.Width - 1)))
							shl.SetHasNoSignedWrap();
					}

					return shl;
				}
			}
		}

		{
			// mul (shr exact X, N), (2^N + 1) -> add (X, shr exact (X, N))
			Value newOp = null;
			APInt shiftC = default;
			APInt mulAP = default;
			if ((bitWidth > 2) && Match(inst, m_Mul(m_Exact(m_Shr(m_Value(ref newOp), m_APInt(ref shiftC))), m_APInt(ref mulAP))) &&
				(mulAP - APInt(mulAP.Width, 1)).IsPowerOf2 && shiftC.IsValue((uint64)mulAP.LogBase2))
			{
				var binOp = op0;
				let opBO = (Instruction)op0;

				// mul nuw (ashr exact X, N) -> add nuw (X, lshr exact (X, N))
				if (hasNUW && (opBO.mOpcode == .AShr) && opBO.HasOneUse)
					binOp = mBuilder.CreateLShr(newOp, ConstantInt.Get(ty, shiftC), "", true);

				let newAdd = Instruction.CreateAdd(newOp, binOp);
				if (hasNSW && (hasNUW || (opBO.mOpcode == .LShr) || (shiftC.ZExtValue < ((uint64)(bitWidth - 1)))))
					newAdd.SetHasNoSignedWrap(true);

				newAdd.SetHasNoUnsignedWrap(hasNUW);
				return newAdd;
			}
		}

		if (op0.HasOneUse && Match(op1, m_NegatedPower2()))
		{
			// Interpret  X * (-1<<C)  as  (-X) * (1<<C)  and try to sink the negation.
			// The "* (1<<C)" thus becomes a potential shifting opportunity.
			if (let negOp0 = Negator.Negate(true, hasNSW, op0, this))
			{
				let op1C = (Constant)op1;
				return ReplaceInstUsesWith(inst, mBuilder.CreateMul(negOp0, ConstantExpr.Neg(op1C), "", false, hasNSW && op1C.IsNotMinSignedValue));
			}

			// Try to convert multiply of extended operand to narrow negate and shift
			// for better analysis.
			// This is valid if the shift amount (trailing zeros in the multiplier
			// constant) clears more high bits than the bitwidth difference between
			// source and destination types:
			// ({z/s}ext X) * (-1<<C) --> (zext (-X)) << C
			APInt negPow2C = default;
			Value x = null;
			if (Match(op0, m_ZExtOrSExt(m_Value(ref x))) && Match(op1, m_APIntAllowPoison(ref negPow2C)))
			{
				int srcWidth = x.mType.ScalarSizeInBits;
				int shiftAmt = negPow2C.CountTrailingZeros();
				if (shiftAmt >= (bitWidth - srcWidth))
				{
					let n = mBuilder.CreateNeg(x, scope $"{x.Name}.neg");
					let z = mBuilder.CreateZExt(n, ty, scope $"{n.Name}.z");
					return Instruction.CreateShl(z, ConstantInt.Get(ty, (uint64)shiftAmt));
				}
			}
		}

		if (let foldedMul = FoldBinOpIntoSelectOrPhi(inst))
			return foldedMul;

		if (let foldedLogic = FoldBinOpSelectBinOp(inst))
			return foldedLogic;

		if (let foldedMul = FoldMulSelectToNegate(inst, mBuilder))
			return ReplaceInstUsesWith(inst, foldedMul);

		// Simplify mul instructions with a constant RHS.
		Constant mulC = null;
		if (Match(op1, m_ImmConstant(ref mulC)))
		{
			// Canonicalize (X+C1)*MulC -> X*MulC+C1*MulC.
			// Canonicalize (X|C1)*MulC -> X*MulC+C1*MulC.
			Value x = null;
			Constant c1 = null;
			if (Match(op0, m_OneUse(m_AddLike(m_Value(ref x), m_ImmConstant(ref c1)))))
			{
				// C1*MulC simplifies to a tidier constant.
				let newC = mBuilder.CreateMul(c1, mulC);
				let bOp0 = (Instruction)op0;
				bool op0NUW = (bOp0.mOpcode == .Or) || bOp0.HasNoUnsignedWrap;
				let newMul = mBuilder.CreateMul(x, mulC);
				let bo = Instruction.CreateAdd(newMul, newC);
				if (hasNUW && op0NUW)
				{
					// If NewMulBO is constant we also can set BO to nuw.
					if (let newMulBO = AsBinaryOperator(newMul))
						newMulBO.SetHasNoUnsignedWrap();
					bo.SetHasNoUnsignedWrap();
				}
				return bo;
			}
		}

		// abs(X) * abs(X) -> X * X
		Value x = null;
		if ((op0 == op1) && Match(op0, m_Intrinsic(.Abs, m_Value(ref x))))
			return Instruction.CreateMul(x, x);

		{
			Value y = null;
			// abs(X) * abs(Y) -> abs(X * Y)
			if (inst.HasNoSignedWrap && Match(op0, m_OneUse(m_Intrinsic(.Abs, m_Value(ref x), m_One()))) &&
				Match(op1, m_OneUse(m_Intrinsic(.Abs, m_Value(ref y), m_One()))))
				return ReplaceInstUsesWith(inst,
					mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, mBuilder.CreateNSWMul(x, y), mBuilder.mContext.GetBool(true)));
		}

		// -X * C --> X * -C
		Value y = null;
		Constant op1C = null;
		if (Match(op0, m_Neg(m_Value(ref x))) && Match(op1, m_Constant(ref op1C)))
			return Instruction.CreateMul(x, ConstantExpr.Neg(op1C));

		// -X * -Y --> X * Y
		if (Match(op0, m_Neg(m_Value(ref x))) && Match(op1, m_Neg(m_Value(ref y))))
		{
			let newMul = Instruction.CreateMul(x, y);
			if (hasNSW && ((User)op0).HasNoSignedWrap && ((User)op1).HasNoSignedWrap)
				newMul.SetHasNoSignedWrap();
			return newMul;
		}

		// -X * Y --> -(X * Y)
		// X * -Y --> -(X * Y)
		if (Match(inst, m_c_Mul(m_OneUse(m_Neg(m_Value(ref x))), m_Value(ref y))))
			return Instruction.CreateNeg(mBuilder.CreateMul(x, y));

		// (-X * Y) * -X --> (X * Y) * X
		// (-X << Y) * -X --> (X << Y) * X
		if (Match(op1, m_Neg(m_Value(ref x))))
		{
			if (let negOp0 = Negator.Negate(false, false, op0, this))
				return Instruction.CreateMul(negOp0, x);
		}

		if (op0.HasOneUse)
		{
			// (mul (div exact X, C0), C1)
			//    -> (div exact X, C0 / C1)
			// iff C0 % C1 == 0 and X / (C0 / C1) doesn't create UB.
			APInt c1 = default;
			bool UDivCheck(APInt c)
			{
				return c.URem(c1).IsZero;
			}
			bool SDivCheck(APInt c)
			{
				APInt quot = default;
				APInt rem = default;
				APInt.SDivRem(c, c1, out quot, out rem);
				return rem.IsZero && !quot.IsAllOnes;
			}
			if (Match(op1, m_APInt(ref c1)) &&
				(Match(op0, m_Exact(m_UDiv(m_Value(ref x), m_CheckedInt(scope => UDivCheck)))) ||
				Match(op0, m_Exact(m_SDiv(m_Value(ref x), m_CheckedInt(scope => SDivCheck))))))
			{
				Opcode bOpc = ((Instruction)op0).mOpcode;
				return Instruction.CreateExact(bOpc, x, mBuilder.CreateBinOp(bOpc, ((Instruction)op0).GetOperand(1), op1));
			}
		}

		{
			// (X / Y) *  Y = X - (X % Y)
			// (X / Y) * -Y = (X % Y) - X
			var y = op1;
			var div = AsBinaryOperator(op0);
			if ((div == null) || ((div.mOpcode != .UDiv) && (div.mOpcode != .SDiv)))
			{
				y = op0;
				div = AsBinaryOperator(op1);
			}
			let neg = Dyn_castNegVal(y);
			if ((div != null) && div.HasOneUse && ((div.GetOperand(1) == y) || (div.GetOperand(1) == neg)) &&
				((div.mOpcode == .UDiv) || (div.mOpcode == .SDiv)))
			{
				let x = div.GetOperand(0);
				let divOp1 = div.GetOperand(1);

				// If the division is exact, X % Y is zero, so we end up with X or -X.
				if (div.IsExact)
				{
					if (divOp1 == y)
						return ReplaceInstUsesWith(inst, x);
					return Instruction.CreateNeg(x);
				}

				Opcode remOpc = (div.mOpcode == .UDiv) ? Opcode.URem : Opcode.SRem;
				// X must be frozen because we are increasing its number of uses.
				var xFreeze = x;
				if (!IsGuaranteedNotToBeUndef(x))
					xFreeze = mBuilder.CreateFreeze(x, scope $"{x.Name}.fr");
				let rem = mBuilder.CreateBinOp(remOpc, xFreeze, divOp1);
				if (divOp1 == y)
					return Instruction.CreateSub(xFreeze, rem);
				return Instruction.CreateSub(rem, xFreeze);
			}
		}

		// Fold the following two scenarios:
		//   1) i1 mul -> i1 and.
		//   2) X * Y --> X & Y, iff X, Y can be only {0,1}.
		// Note: We could use known bits to generalize this and related patterns with
		// shifts/truncs
		if (ty.IsIntOrIntVectorOf(1) || (Match(op0, m_And(m_Value(), m_One())) && Match(op1, m_And(m_Value(), m_One()))))
			return Instruction.CreateAnd(op0, op1);

		if (let r = FoldMulShl1(inst, false, mBuilder))
			return ReplaceInstUsesWith(inst, r);
		if (let r = FoldMulShl1(inst, true, mBuilder))
			return ReplaceInstUsesWith(inst, r);

		// (zext bool X) * (zext bool Y) --> zext (and X, Y)
		// (sext bool X) * (sext bool Y) --> zext (and X, Y)
		// Note: -1 * -1 == 1 * 1 == 1 (if the extends match, the result is the same)
		if (((Match(op0, m_ZExt(m_Value(ref x))) && Match(op1, m_ZExt(m_Value(ref y)))) ||
			(Match(op0, m_SExt(m_Value(ref x))) && Match(op1, m_SExt(m_Value(ref y))))) && x.mType.IsIntOrIntVectorOf(1) && (x.mType == y.mType) &&
			(op0.HasOneUse || op1.HasOneUse || (x == y)))
		{
			let and = mBuilder.CreateAnd(x, y, "mulbool");
			return Instruction.CreateCast(.ZExt, and, ty);
		}
		// (sext bool X) * (zext bool Y) --> sext (and X, Y)
		// (zext bool X) * (sext bool Y) --> sext (and X, Y)
		// Note: -1 * 1 == 1 * -1  == -1
		if (((Match(op0, m_SExt(m_Value(ref x))) && Match(op1, m_ZExt(m_Value(ref y)))) ||
			(Match(op0, m_ZExt(m_Value(ref x))) && Match(op1, m_SExt(m_Value(ref y))))) && x.mType.IsIntOrIntVectorOf(1) && (x.mType == y.mType) &&
			(op0.HasOneUse || op1.HasOneUse))
		{
			let and = mBuilder.CreateAnd(x, y, "mulbool");
			return Instruction.CreateCast(.SExt, and, ty);
		}

		// (zext bool X) * Y --> X ? Y : 0
		// Y * (zext bool X) --> X ? Y : 0
		if (Match(op0, m_ZExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			return Instruction.CreateSelect(x, op1, Constant.NullValue(ty));
		if (Match(op1, m_ZExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			return Instruction.CreateSelect(x, op0, Constant.NullValue(ty));

		// mul (sext X), Y -> select X, -Y, 0
		// mul Y, (sext X) -> select X, -Y, 0
		if (Match(inst, m_c_Mul(m_OneUse(m_SExt(m_Value(ref x))), m_Value(ref y))) && x.mType.IsIntOrIntVectorOf(1))
			return Instruction.CreateSelect(x, mBuilder.CreateNeg(y, "", inst.HasNoSignedWrap), Constant.NullValue(op0.mType));

		Constant immC = null;
		if (Match(op1, m_ImmConstant(ref immC)))
		{
			// (sext bool X) * C --> X ? -C : 0
			if (Match(op0, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				let negC = ConstantExpr.Neg(immC);
				return Instruction.CreateSelect(x, negC, Constant.NullValue(ty));
			}

			// (ashr i32 X, 31) * C --> (X < 0) ? -C : 0
			APInt c = default;
			if (Match(op0, m_OneUse(m_AShr(m_Value(ref x), m_APInt(ref c)))) && c.IsValue((uint64)(c.Width - 1)))
			{
				let negC = ConstantExpr.Neg(immC);
				let isNeg = mBuilder.CreateIsNeg(x, "isneg");
				return Instruction.CreateSelect(isNeg, negC, Constant.NullValue(ty));
			}
		}

		// (lshr X, 31) * Y --> (X < 0) ? Y : 0
		// TODO: We are not checking one-use because the elimination of the multiply
		//       is better for analysis?
		APInt c = default;
		if (Match(inst, m_c_BinOp(m_LShr(m_Value(ref x), m_APInt(ref c)), m_Value(ref y))) && c.IsValue((uint64)(c.Width - 1)))
		{
			let isNeg = mBuilder.CreateIsNeg(x, "isneg");
			return Instruction.CreateSelect(isNeg, y, Constant.NullValue(ty));
		}

		// (and X, 1) * Y --> (trunc X) ? Y : 0
		if (Match(inst, m_c_BinOp(m_OneUse(m_And(m_Value(ref x), m_One())), m_Value(ref y))))
		{
			let tr = mBuilder.CreateTrunc(x, CmpInst.ResultType(ty));
			return Instruction.CreateSelect(tr, y, Constant.NullValue(ty));
		}

		// ((ashr X, 31) | 1) * X --> abs(X)
		// X * ((ashr X, 31) | 1) --> abs(X)
		if (Match(inst, m_c_BinOp(m_Or(m_AShr(m_Value(ref x), m_SpecificIntAllowPoison((uint64)(bitWidth - 1))), m_One()), m_Deferred(ref x))))
		{
			let abs = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, x, ConstantInt.Bool(inst.Context, hasNSW));
			abs.TakeName(inst);
			return ReplaceInstUsesWith(inst, abs);
		}

		if (let ext = NarrowMathIfNoOverflow(inst))
			return ext;

		if (let res = FoldBinOpOfSelectAndCastOfSelectCondition(inst))
			return res;

		// (mul Op0 Op1):
		//    if Log2(Op0) folds away ->
		//        (shl Op1, Log2(Op0))
		//    if Log2(Op1) folds away ->
		//        (shl Op0, Log2(Op1))
		if (let res = TryGetLog2(op0, false))
		{
			let shl = Instruction.CreateShl(op1, res);
			// We can only propegate nuw flag.
			shl.SetHasNoUnsignedWrap(hasNUW);
			return shl;
		}
		if (let res = TryGetLog2(op1, false))
		{
			let shl = Instruction.CreateShl(op0, res);
			// We can only propegate nuw flag.
			shl.SetHasNoUnsignedWrap(hasNUW);
			return shl;
		}

		bool changed = false;
		if (!hasNSW && WillNotOverflowSignedMul(op0, op1, inst))
		{
			changed = true;
			inst.SetHasNoSignedWrap(true);
		}

		if (!hasNUW && WillNotOverflowUnsignedMul(op0, op1, inst, inst.HasNoSignedWrap))
		{
			changed = true;
			inst.SetHasNoUnsignedWrap(true);
		}

		return changed ? inst : null;
	}

	public Instruction FoldFPSignBitOps(Instruction inst)
	{
		Opcode opcode = inst.mOpcode;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value x = null;
		Value y = null;

		// -X * -Y --> X * Y
		// -X / -Y --> X / Y
		if (Match(op0, m_FNeg(m_Value(ref x))) && Match(op1, m_FNeg(m_Value(ref y))))
			return Instruction.CreateWithCopiedFlags(opcode, x, y, inst);

		// fabs(X) * fabs(X) -> X * X
		// fabs(X) / fabs(X) -> X / X
		if ((op0 == op1) && Match(op0, m_FAbs(m_Value(ref x))))
			return Instruction.CreateWithCopiedFlags(opcode, x, x, inst);

		// fabs(X) * fabs(Y) --> fabs(X * Y)
		// fabs(X) / fabs(Y) --> fabs(X / Y)
		if (Match(op0, m_FAbs(m_Value(ref x))) && Match(op1, m_FAbs(m_Value(ref y))) && (op0.HasOneUse || op1.HasOneUse))
		{
			let xy = mBuilder.CreateBinOpFMF(opcode, x, y, inst);
			let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, xy, inst, inst.Name);
			return ReplaceInstUsesWith(inst, fabs);
		}

		return null;
	}

	public Instruction FoldPowiReassoc(Instruction inst)
	{
		Instruction CreatePowiExpr(Instruction inst, InstCombiner ic, Value x, Value y, Value z)
		{
			let builder = ic.mBuilder;
			let yz = builder.CreateAdd(y, z);
			let newPow = builder.CreateIntrinsic(IntrinsicID.Powi, scope IRType[](x.mType, yz.mType), scope Value[](x, yz), inst);

			return newPow;
		}

		Value x = null;
		Value y = null;
		Value z = null;
		Opcode opcode = inst.mOpcode;

		// powi(X, Y) * X --> powi(X, Y+1)
		// X * powi(X, Y) --> powi(X, Y+1)
		if (Match(inst, m_c_FMul(m_OneUse(m_AllowReassoc(m_Intrinsic(.Powi, m_Value(ref x), m_Value(ref y)))), m_Deferred(ref x))))
		{
			let one = ConstantInt.Get(y.mType, 1);
			if (WillNotOverflowSignedAdd(y, one, inst))
			{
				let newPow = CreatePowiExpr(inst, this, x, y, one);
				return ReplaceInstUsesWith(inst, newPow);
			}
		}

		// powi(x, y) * powi(x, z) -> powi(x, y + z)
		let op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		if ((opcode == .FMul) && inst.IsOnlyUserOfAnyOperand && Match(op0, m_AllowReassoc(m_Intrinsic(.Powi, m_Value(ref x), m_Value(ref y)))) &&
			Match(op1, m_AllowReassoc(m_Intrinsic(.Powi, m_Specific(x), m_Value(ref z)))) && (y.mType == z.mType))
		{
			let newPow = CreatePowiExpr(inst, this, x, y, z);
			return ReplaceInstUsesWith(inst, newPow);
		}

		if ((opcode == .FDiv) && inst.HasAllowReassoc && inst.HasNoNaNs)
		{
			// powi(X, Y) / X --> powi(X, Y-1)
			// This is legal when (Y - 1) can't wraparound, in which case reassoc and
			// nnan are required.
			// TODO: Multi-use may be also better off creating Powi(x,y-1)
			if (Match(op0, m_OneUse(m_AllowReassoc(m_Intrinsic(.Powi, m_Specific(op1), m_Value(ref y))))) &&
				WillNotOverflowSignedSub(y, ConstantInt.Get(y.mType, 1), inst))
			{
				let negOne = Constant.AllOnesValue(y.mType);
				let newPow = CreatePowiExpr(inst, this, op1, y, negOne);
				return ReplaceInstUsesWith(inst, newPow);
			}

			// powi(X, Y) / (X * Z) --> powi(X, Y-1) / Z
			// This is legal when (Y - 1) can't wraparound, in which case reassoc and
			// nnan are required.
			// TODO: Multi-use may be also better off creating Powi(x,y-1)
			if (Match(op0, m_OneUse(m_AllowReassoc(m_Intrinsic(.Powi, m_Value(ref x), m_Value(ref y))))) &&
				Match(op1, m_AllowReassoc(m_c_FMul(m_Specific(x), m_Value(ref z)))) && WillNotOverflowSignedSub(y, ConstantInt.Get(y.mType, 1), inst))
			{
				let negOne = Constant.AllOnesValue(y.mType);
				let newPow = CreatePowiExpr(inst, this, x, y, negOne);
				return Instruction.CreateFDivFMF(newPow, z, inst);
			}
		}

		return null;
	}

	public Instruction FoldFMulReassoc(Instruction inst)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value x = null;
		Value y = null;
		Constant c = null;
		Instruction op0BinOp = null;

		// Reassociate constant RHS with another constant to form constant
		// expression.
		if (Match(op1, m_Constant(ref c)) && c.IsFiniteNonZeroFP && Match(op0, m_AllowReassoc(m_BinOp(ref op0BinOp))))
		{
			// Everything in this scope folds I with Op0, intersecting their FMF.
			let fmf = inst.FastMathFlags & op0BinOp.FastMathFlags;
			Constant c1 = null;
			if (Match(op0, m_OneUse(m_FDiv(m_Constant(ref c1), m_Value(ref x)))))
			{
				// (C1 / X) * C --> (C * C1) / X
				let cc1 = ConstantFolding.ConstantFoldBinaryOpOperands(.FMul, c, c1, mLayout);
				if ((cc1 != null) && cc1.IsNormalFP)
					return Instruction.CreateFDivFMF(cc1, x, fmf);
			}
			if (Match(op0, m_FDiv(m_Value(ref x), m_Constant(ref c1))))
			{
				// FIXME: This seems like it should also be checking for arcp
				// (X / C1) * C --> X * (C / C1)
				let cDivC1 = ConstantFolding.ConstantFoldBinaryOpOperands(.FDiv, c, c1, mLayout);
				if ((cDivC1 != null) && cDivC1.IsNormalFP)
					return Instruction.CreateFMulFMF(x, cDivC1, fmf);

				// If the constant was a denormal, try reassociating differently.
				// (X / C1) * C --> X / (C1 / C)
				let c1DivC = ConstantFolding.ConstantFoldBinaryOpOperands(.FDiv, c1, c, mLayout);
				if ((c1DivC != null) && op0.HasOneUse && c1DivC.IsNormalFP)
					return Instruction.CreateFDivFMF(x, c1DivC, fmf);
			}

			// We do not need to match 'fadd C, X' and 'fsub X, C' because they are
			// canonicalized to 'fadd X, C'. Distributing the multiply may allow
			// further folds and (X * C) + C2 is 'fma'.
			if (Match(op0, m_OneUse(m_FAdd(m_Value(ref x), m_Constant(ref c1)))))
			{
				// (X + C1) * C --> (X * C) + (C * C1)
				if (let cc1 = ConstantFolding.ConstantFoldBinaryOpOperands(.FMul, c, c1, mLayout))
				{
					let xc = mBuilder.CreateFMulFMF(x, c, fmf);
					return Instruction.CreateFAddFMF(xc, cc1, fmf);
				}
			}
			if (Match(op0, m_OneUse(m_FSub(m_Constant(ref c1), m_Value(ref x)))))
			{
				// (C1 - X) * C --> (C * C1) - (X * C)
				if (let cc1 = ConstantFolding.ConstantFoldBinaryOpOperands(.FMul, c, c1, mLayout))
				{
					let xc = mBuilder.CreateFMulFMF(x, c, fmf);
					return Instruction.CreateFSubFMF(cc1, xc, fmf);
				}
			}
		}

		Value z = null;
		if (Match(inst, m_c_FMul(m_AllowReassoc(m_OneUse(m_FDiv(m_Value(ref x), m_Value(ref y)))), m_Value(ref z))))
		{
			let divOp = (Instruction)((z == op0) ? op1 : op0);
			let fmf = inst.FastMathFlags & divOp.FastMathFlags;
			if (fmf.AllowReassoc)
			{
				// Sink division: (X / Y) * Z --> (X * Z) / Y
				let newFMul = mBuilder.CreateFMulFMF(x, z, fmf);
				return Instruction.CreateFDivFMF(newFMul, y, fmf);
			}
		}

		// sqrt(X) * sqrt(Y) -> sqrt(X * Y)
		// nnan disallows the possibility of returning a number if both operands are
		// negative (in that case, we should return NaN).
		if (inst.HasNoNaNs && Match(op0, m_OneUse(m_Sqrt(m_Value(ref x)))) && Match(op1, m_OneUse(m_Sqrt(m_Value(ref y)))))
		{
			let xy = mBuilder.CreateFMulFMF(x, y, inst);
			let sqrt = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Sqrt, xy, inst);
			return ReplaceInstUsesWith(inst, sqrt);
		}

		// The following transforms are done irrespective of the number of uses
		// for the expression "1.0/sqrt(X)".
		//  1) 1.0/sqrt(X) * X -> X/sqrt(X)
		//  2) X * 1.0/sqrt(X) -> X/sqrt(X)
		// We always expect the backend to reduce X/sqrt(X) to sqrt(X), if it
		// has the necessary (reassoc) fast-math-flags.
		if (inst.HasNoSignedZeros && Match(op0, m_FDiv(m_SpecificFP(1.0), m_Value(ref y))) && Match(y, m_Sqrt(m_Value(ref x))) && (op1 == x))
			return Instruction.CreateFDivFMF(x, y, inst);
		if (inst.HasNoSignedZeros && Match(op1, m_FDiv(m_SpecificFP(1.0), m_Value(ref y))) && Match(y, m_Sqrt(m_Value(ref x))) && (op0 == x))
			return Instruction.CreateFDivFMF(x, y, inst);

		// Like the similar transform in instsimplify, this requires 'nsz' because
		// sqrt(-0.0) = -0.0, and -0.0 * -0.0 does not simplify to -0.0.
		if (inst.HasNoNaNs && inst.HasNoSignedZeros && (op0 == op1) && op0.HasNUses(2))
		{
			// Peek through fdiv to find squaring of square root:
			// (X / sqrt(Y)) * (X / sqrt(Y)) --> (X * X) / Y
			if (Match(op0, m_FDiv(m_Value(ref x), m_Sqrt(m_Value(ref y)))))
			{
				let xx = mBuilder.CreateFMulFMF(x, x, inst);
				return Instruction.CreateFDivFMF(xx, y, inst);
			}
			// (sqrt(Y) / X) * (sqrt(Y) / X) --> Y / (X * X)
			if (Match(op0, m_FDiv(m_Sqrt(m_Value(ref y)), m_Value(ref x))))
			{
				let xx = mBuilder.CreateFMulFMF(x, x, inst);
				return Instruction.CreateFDivFMF(y, xx, inst);
			}
		}

		// pow(X, Y) * X --> pow(X, Y+1)
		// X * pow(X, Y) --> pow(X, Y+1)
		if (Match(inst, m_c_FMul(m_OneUse(m_Intrinsic(.Pow, m_Value(ref x), m_Value(ref y))), m_Deferred(ref x))))
		{
			let y1 = mBuilder.CreateFAddFMF(y, ConstantFP.Get(inst.mType, 1.0), inst);
			let pow = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Pow, x, y1, inst);
			return ReplaceInstUsesWith(inst, pow);
		}

		if (let foldedPowi = FoldPowiReassoc(inst))
			return foldedPowi;

		if (inst.IsOnlyUserOfAnyOperand)
		{
			// pow(X, Y) * pow(X, Z) -> pow(X, Y + Z)
			if (Match(op0, m_Intrinsic(.Pow, m_Value(ref x), m_Value(ref y))) && Match(op1, m_Intrinsic(.Pow, m_Specific(x), m_Value(ref z))))
			{
				let yz = mBuilder.CreateFAddFMF(y, z, inst);
				let newPow = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Pow, x, yz, inst);
				return ReplaceInstUsesWith(inst, newPow);
			}
			// pow(X, Y) * pow(Z, Y) -> pow(X * Z, Y)
			if (Match(op0, m_Intrinsic(.Pow, m_Value(ref x), m_Value(ref y))) && Match(op1, m_Intrinsic(.Pow, m_Value(ref z), m_Specific(y))))
			{
				let xz = mBuilder.CreateFMulFMF(x, z, inst);
				let newPow = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Pow, xz, y, inst);
				return ReplaceInstUsesWith(inst, newPow);
			}

			// exp(X) * exp(Y) -> exp(X + Y)
			if (Match(op0, m_Intrinsic(.Exp, m_Value(ref x))) && Match(op1, m_Intrinsic(.Exp, m_Value(ref y))))
			{
				let xy = mBuilder.CreateFAddFMF(x, y, inst);
				let exp = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Exp, xy, inst);
				return ReplaceInstUsesWith(inst, exp);
			}

			// exp2(X) * exp2(Y) -> exp2(X + Y)
			if (Match(op0, m_Intrinsic(.Exp2, m_Value(ref x))) && Match(op1, m_Intrinsic(.Exp2, m_Value(ref y))))
			{
				let xy = mBuilder.CreateFAddFMF(x, y, inst);
				let exp2 = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Exp2, xy, inst);
				return ReplaceInstUsesWith(inst, exp2);
			}
		}

		// (X*Y) * X => (X*X) * Y where Y != X
		//  The purpose is two-fold:
		//   1) to form a power expression (of X).
		//   2) potentially shorten the critical path: After transformation, the
		//  latency of the instruction Y is amortized by the expression of X*X,
		//  and therefore Y is in a "less critical" position compared to what it
		//  was before the transformation.
		if (Match(op0, m_OneUse(m_c_FMul(m_Specific(op1), m_Value(ref y)))) && (op1 != y))
		{
			let xx = mBuilder.CreateFMulFMF(op1, op1, inst);
			return Instruction.CreateFMulFMF(xx, y, inst);
		}
		if (Match(op1, m_OneUse(m_c_FMul(m_Specific(op0), m_Value(ref y)))) && (op0 != y))
		{
			let xx = mBuilder.CreateFMulFMF(op0, op0, inst);
			return Instruction.CreateFMulFMF(xx, y, inst);
		}

		return null;
	}

	public Instruction VisitFMul(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyFMulInst(inst.GetOperand(0), inst.GetOperand(1), inst.FastMathFlags, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		if (let foldedMul = FoldBinOpIntoSelectOrPhi(inst))
			return foldedMul;

		if (let foldedMul = FoldMulSelectToNegate(inst, mBuilder))
			return ReplaceInstUsesWith(inst, foldedMul);

		if (let r = FoldFPSignBitOps(inst))
			return r;

		if (let r = FoldFBinOpOfIntCasts(inst))
			return r;

		// X * -1.0 --> -X
		var op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		if (Match(op1, m_SpecificFP(-1.0)))
			return Instruction.CreateFNegFMF(op0, inst);

		// With no-nans/no-infs:
		// X * 0.0 --> copysign(0.0, X)
		// X * -0.0 --> copysign(0.0, -X)
		APFloat fpc = default;
		if (Match(op1, m_APFloatAllowPoison(ref fpc)) && fpc.IsZero &&
			((inst.HasNoInfs && IsKnownNeverNaN(op0, mSQ.GetWithInstruction(inst))) || IsKnownNeverNaN(inst, mSQ.GetWithInstruction(inst))))
		{
			if (fpc.IsNegative)
				op0 = mBuilder.CreateFNegFMF(op0, inst);
			let copySign = mBuilder.CreateIntrinsic(IntrinsicID.Copysign, scope IRType[](inst.mType), scope Value[](op1, op0), inst);
			return ReplaceInstUsesWith(inst, copySign);
		}

		// -X * C --> X * -C
		Value x = null;
		Value y = null;
		Constant c = null;
		if (Match(op0, m_FNeg(m_Value(ref x))) && Match(op1, m_Constant(ref c)))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, mLayout))
				return Instruction.CreateFMulFMF(x, negC, inst);
		}

		if (inst.HasNoNaNs && inst.HasNoSignedZeros)
		{
			// (uitofp bool X) * Y --> X ? Y : 0
			// Y * (uitofp bool X) --> X ? Y : 0
			// Note INF * 0 is NaN.
			if (Match(op0, m_UIToFP(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				let si = Instruction.CreateSelect(x, op1, ConstantFP.Get(inst.mType, 0.0));
				si.CopyFastMathFlags(inst.FastMathFlags);
				return si;
			}
			if (Match(op1, m_UIToFP(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				let si = Instruction.CreateSelect(x, op0, ConstantFP.Get(inst.mType, 0.0));
				si.CopyFastMathFlags(inst.FastMathFlags);
				return si;
			}
		}

		// (select A, B, C) * (select A, D, E) --> select A, (B*D), (C*E)
		if (let v = SimplifySelectsFeedingBinaryOp(inst, op0, op1))
			return ReplaceInstUsesWith(inst, v);

		if (inst.HasAllowReassoc)
		{
			if (let foldedMul = FoldFMulReassoc(inst))
				return foldedMul;
		}

		// log2(X * 0.5) * Y = log2(X) * Y - Y
		if (inst.IsFast)
		{
			CallBase log2 = null;
			if (Match(op0, m_OneUse(m_Intrinsic(.Log2, m_OneUse(m_FMul(m_Value(ref x), m_SpecificFP(0.5)))))))
			{
				log2 = (CallBase)op0;
				y = op1;
			}
			if (Match(op1, m_OneUse(m_Intrinsic(.Log2, m_OneUse(m_FMul(m_Value(ref x), m_SpecificFP(0.5)))))))
			{
				log2 = (CallBase)op1;
				y = op0;
			}
			if (log2 != null)
			{
				let log2 = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Log2, x, inst);
				let logXTimesY = mBuilder.CreateFMulFMF(log2, y, inst);
				return Instruction.CreateFSubFMF(logXTimesY, y, inst);
			}
		}

		// Simplify FMUL recurrences starting with 0.0 to 0.0 if nnan and nsz are set.
		// Given a phi node with entry value as 0 and it used in fmul operation,
		// we can replace fmul with 0 safely and eleminate loop operation.
		PHINode pn = null;
		Value start = null;
		Value step = null;
		if (MatchSimpleRecurrence(inst, ref pn, ref start, ref step) && inst.HasNoNaNs && inst.HasNoSignedZeros && Match(start, m_Zero()))
			return ReplaceInstUsesWith(inst, start);

		// minimum(X, Y) * maximum(X, Y) => X * Y.
		if (Match(inst, m_c_FMul(m_Intrinsic(.Maximum, m_Value(ref x), m_Value(ref y)), m_c_Intrinsic(.Minimum, m_Deferred(ref x), m_Deferred(ref y)))))
		{
			let result = Instruction.CreateFMulFMF(x, y, inst);
			// We cannot preserve ninf if nnan flag is not set.
			// If X is NaN and Y is Inf then in original program we had NaN * NaN,
			// while in optimized version NaN * Inf and this is a poison with ninf flag.
			if (!result.HasNoNaNs)
				result.SetHasNoInfs(false);
			return result;
		}

		// tan(X) * cos(X) -> sin(X)
		if (inst.HasAllowContract &&
			Match(inst, m_c_FMul(m_OneUse(m_Intrinsic(.Tan, m_Value(ref x))), m_OneUse(m_Intrinsic(.Cos, m_Deferred(ref x))))))
		{
			let sin = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Sin, x, inst);
			if (let metadata = inst.GetMetadata((int)MDKind.FPMath))
				sin.SetMetadata((int)MDKind.FPMath, metadata);
			return ReplaceInstUsesWith(inst, sin);
		}

		return null;
	}

	/// Fold a divide or remainder with a select instruction divisor when one of the
	/// select operands is zero. In that case, we can use the other select operand
	/// because div/rem by zero is undefined.
	public bool SimplifyDivRemOfSelectWithZeroOp(Instruction inst)
	{
		var si = AsSelectInst(inst.GetOperand(1));
		if (si == null)
			return false;

		int nonNullOperand = 0;
		if (Match(si.GetOperand(1), m_Zero()))
		{
			// div/rem X, (Cond ? 0 : Y) -> div/rem X, Y
			nonNullOperand = 2;
		}
		else if (Match(si.GetOperand(2), m_Zero()))
		{
			// div/rem X, (Cond ? Y : 0) -> div/rem X, Y
			nonNullOperand = 1;
		}
		else
			return false;

		// Change the div/rem to use 'Y' instead of the select.
		ReplaceOperand(inst, 1, si.GetOperand(nonNullOperand));

		// Okay, we know we replace the operand of the div/rem with 'Y' with no
		// problem.  However, the select, or the condition of the select may have
		// multiple uses.  Based on our knowledge that the operand must be non-zero,
		// propagate the known value for the select into other uses of it, and
		// propagate a known value of the condition into its other users.
		// If the select and condition only have a single use, don't bother with this,
		// early exit.
		var selectCond = si.GetOperand(0);
		if (!si.HasUses && selectCond.HasOneUse)
			return true;

		// Scan the current block backward, looking for other uses of SI.
		var bbi = inst;
		let bbFront = inst.mParent.mFirst;
		let condTy = selectCond.mType;
		while (bbi != bbFront)
		{
			bbi = bbi.mPrev;
			// If we found an instruction that we can't assume will return, so
			// information from below it cannot be propagated above it.
			if (!IsGuaranteedToTransferExecutionToSuccessor(bbi))
				break;

			// Replace uses of the select or its condition with the known values.
			for (var op in bbi.OperandUses)
			{
				if (op.mValue == si)
				{
					ReplaceUse(op, si.GetOperand(nonNullOperand));
					mWorklist.Push(bbi);
				}
				else if (op.mValue == selectCond)
				{
					ReplaceUse(op, (nonNullOperand == 1) ? ConstantInt.True(condTy) : ConstantInt.False(condTy));
					mWorklist.Push(bbi);
				}
			}

			// If we past the instruction, quit looking for it.
			if (bbi == si)
				si = null;
			if (bbi == selectCond)
				selectCond = null;

			// If we ran out of things to eliminate, break out of the loop.
			if ((selectCond == null) && (si == null))
				break;
		}
		return true;
	}

	/// Common integer divide/remainder transforms
	public Instruction CommonIDivRemTransforms(Instruction inst)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);

		// If any element of a constant divisor fixed width vector is zero or undef
		// the behavior is undefined and we can fold the whole op to poison.
		let op1C = op1 as Constant;
		let ty = inst.mType;
		let vTy = ty.AsFixedVector;
		if ((op1C != null) && (vTy != null))
		{
			int numElts = (int)vTy.NumElements;
			for (int i = 0; i != numElts; i++)
			{
				let elt = op1C.GetAggregateElement(i);
				if ((elt != null) && (elt.IsNullValue || (elt is UndefValue)))
					return ReplaceInstUsesWith(inst, PoisonValue.Get(ty));
			}
		}

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		// The RHS is known non-zero.
		if (let v = SimplifyValueKnownNonZero(inst.GetOperand(1), this, inst))
			return ReplaceOperand(inst, 1, v);

		// Handle cases involving: div/rem X, (select Cond, Y, Z)
		if (SimplifyDivRemOfSelectWithZeroOp(inst))
			return inst;

		// If the divisor is a select-of-constants, try to constant fold all div ops:
		// C div/rem (select Cond, TrueC, FalseC) --> select Cond, (C div/rem TrueC),
		// (C div/rem FalseC)
		// TODO: Adapt simplifyDivRemOfSelectWithZeroOp to allow this and other folds.
		if (Match(op0, m_ImmConstant()) && Match(op1, m_Select(m_Value(), m_ImmConstant(), m_ImmConstant())))
		{
			if (let r = FoldOpIntoSelect(inst, (Instruction)op1, true))
				return r;
		}

		return null;
	}

	/// This function implements the transforms common to both integer division
	/// instructions (udiv and sdiv). It is called by the visitors to those integer
	/// division instructions.
	/// Common integer divide transforms
	public Instruction CommonIDivTransforms(Instruction inst)
	{
		if (let res = CommonIDivRemTransforms(inst))
			return res;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		bool isSigned = inst.mOpcode == .SDiv;
		let ty = inst.mType;

		APInt c2 = default;
		if (Match(op1, m_APInt(ref c2)))
		{
			Value x = null;
			APInt c1 = default;

			// (X / C1) / C2  -> X / (C1*C2)
			if ((isSigned && Match(op0, m_SDiv(m_Value(ref x), m_APInt(ref c1)))) ||
				(!isSigned && Match(op0, m_UDiv(m_Value(ref x), m_APInt(ref c1)))))
			{
				var product = APInt(c1.Width, 0, isSigned);
				if (!MultiplyOverflows(c1, c2, ref product, isSigned))
					return Instruction.CreateBinary(inst.mOpcode, x, ConstantInt.Get(ty, product));
			}

			var quotient = APInt(c2.Width, 0, isSigned);
			if ((isSigned && Match(op0, m_NSWMul(m_Value(ref x), m_APInt(ref c1)))) ||
				(!isSigned && Match(op0, m_NUWMul(m_Value(ref x), m_APInt(ref c1)))))
			{
				// (X * C1) / C2 -> X / (C2 / C1) if C2 is a multiple of C1.
				if (IsMultiple(c2, c1, ref quotient, isSigned))
				{
					let newDiv = Instruction.CreateBinary(inst.mOpcode, x, ConstantInt.Get(ty, quotient));
					newDiv.SetIsExact(inst.IsExact);
					return newDiv;
				}

				// (X * C1) / C2 -> X * (C1 / C2) if C1 is a multiple of C2.
				if (IsMultiple(c1, c2, ref quotient, isSigned))
				{
					let mul = Instruction.CreateBinary(.Mul, x, ConstantInt.Get(ty, quotient));
					let obo = (User)op0;
					mul.SetHasNoUnsignedWrap(!isSigned && obo.HasNoUnsignedWrap);
					mul.SetHasNoSignedWrap(obo.HasNoSignedWrap);
					return mul;
				}
			}

			if ((isSigned && Match(op0, m_NSWShl(m_Value(ref x), m_APInt(ref c1))) && c1.ULt((uint64)(c1.Width - 1))) ||
				(!isSigned && Match(op0, m_NUWShl(m_Value(ref x), m_APInt(ref c1))) && c1.ULt((uint64)c1.Width)))
			{
				let c1Shifted = APInt.OneBit(c1.Width, (int)c1.ZExtValue);

				// (X << C1) / C2 -> X / (C2 >> C1) if C2 is a multiple of 1 << C1.
				if (IsMultiple(c2, c1Shifted, ref quotient, isSigned))
				{
					let bo = Instruction.CreateBinary(inst.mOpcode, x, ConstantInt.Get(ty, quotient));
					bo.SetIsExact(inst.IsExact);
					return bo;
				}

				// (X << C1) / C2 -> X * ((1 << C1) / C2) if 1 << C1 is a multiple of C2.
				if (IsMultiple(c1Shifted, c2, ref quotient, isSigned))
				{
					let mul = Instruction.CreateBinary(.Mul, x, ConstantInt.Get(ty, quotient));
					let obo = (User)op0;
					mul.SetHasNoUnsignedWrap(!isSigned && obo.HasNoUnsignedWrap);
					mul.SetHasNoSignedWrap(obo.HasNoSignedWrap);
					return mul;
				}
			}

			// Distribute div over add to eliminate a matching div/mul pair:
			// ((X * C2) + C1) / C2 --> X + C1/C2
			// We need a multiple of the divisor for a signed add constant, but
			// unsigned is fine with any constant pair.
			if (isSigned && Match(op0, m_NSWAddLike(m_NSWMul(m_Value(ref x), m_SpecificInt(c2)), m_APInt(ref c1))) &&
				IsMultiple(c1, c2, ref quotient, isSigned))
				return Instruction.CreateNSWAdd(x, ConstantInt.Get(ty, quotient));
			if (!isSigned && Match(op0, m_NUWAddLike(m_NUWMul(m_Value(ref x), m_SpecificInt(c2)), m_APInt(ref c1))))
				return Instruction.CreateNUWAdd(x, ConstantInt.Get(ty, c1.UDiv(c2)));

			if (!c2.IsZero)
			{
				// avoid X udiv 0
				if (let foldedDiv = FoldBinOpIntoSelectOrPhi(inst))
					return foldedDiv;
			}
		}

		if (Match(op0, m_One()))
		{
			if (isSigned)
			{
				// 1 / 0 --> undef ; 1 / 1 --> 1 ; 1 / -1 --> -1 ; 1 / anything else --> 0
				// (Op1 + 1) u< 3 ? Op1 : 0
				// Op1 must be frozen because we are increasing its number of uses.
				var f1 = op1;
				if (!IsGuaranteedNotToBeUndef(op1))
					f1 = mBuilder.CreateFreeze(op1, scope $"{op1.Name}.fr");
				let inc = mBuilder.CreateAdd(f1, op0);
				let cmp = mBuilder.CreateICmpULT(inc, ConstantInt.Get(ty, 3));
				return Instruction.CreateSelect(cmp, f1, ConstantInt.Get(ty, 0));
			}
			else
			{
				// If Op1 is 0 then it's undefined behaviour. If Op1 is 1 then the
				// result is one, otherwise it's zero.
				return Instruction.CreateCast(.ZExt, mBuilder.CreateICmpEQ(op1, op0), ty);
			}
		}

		// See if we can fold away this div instruction.
		if (SimplifyDemandedInstructionBits(inst))
			return inst;

		// (X - (X rem Y)) / Y -> X / Y; usually originates as ((X / Y) * Y) / Y
		Value x = null;
		Value z = null;
		if (Match(op0, m_Sub(m_Value(ref x), m_Value(ref z))))
		{
			// (X - Z) / Y; Y = Op1
			if ((isSigned && Match(z, m_SRem(m_Specific(x), m_Specific(op1)))) || (!isSigned && Match(z, m_URem(m_Specific(x), m_Specific(op1)))))
				return Instruction.CreateBinary(inst.mOpcode, x, op1);
		}

		// (X << Y) / X -> 1 << Y
		Value y = null;
		if (isSigned && Match(op0, m_NSWShl(m_Specific(op1), m_Value(ref y))))
			return Instruction.CreateNSWShl(ConstantInt.Get(ty, 1), y);
		if (!isSigned && Match(op0, m_NUWShl(m_Specific(op1), m_Value(ref y))))
			return Instruction.CreateNUWShl(ConstantInt.Get(ty, 1), y);

		// X / (X * Y) -> 1 / Y if the multiplication does not overflow.
		if (Match(op1, m_c_Mul(m_Specific(op0), m_Value(ref y))))
		{
			bool hasNSW = ((User)op1).HasNoSignedWrap;
			bool hasNUW = ((User)op1).HasNoUnsignedWrap;
			if ((isSigned && hasNSW) || (!isSigned && hasNUW))
			{
				ReplaceOperand(inst, 0, ConstantInt.Get(ty, 1));
				ReplaceOperand(inst, 1, y);
				return inst;
			}
		}

		// (X << Z) / (X * Y) -> (1 << Z) / Y
		// TODO: Handle sdiv.
		if (!isSigned && op1.HasOneUse && Match(op0, m_NUWShl(m_Value(ref x), m_Value(ref z))) &&
			Match(op1, m_c_Mul(m_Specific(x), m_Value(ref y))))
		{
			if (((User)op1).HasNoUnsignedWrap)
			{
				let newDiv = Instruction.CreateUDiv(mBuilder.CreateShl(ConstantInt.Get(ty, 1), z, "", true), y);
				newDiv.SetIsExact(inst.IsExact);
				return newDiv;
			}
		}

		if (let r = FoldIDivShl(inst, mBuilder))
			return ReplaceInstUsesWith(inst, r);

		// With the appropriate no-wrap constraint, remove a multiply by the divisor
		// after peeking through another divide:
		// ((Op1 * X) / Y) / Op1 --> X / Y
		if (Match(op0, m_BinOp(inst.mOpcode, m_c_Mul(m_Specific(op1), m_Value(ref x)), m_Value(ref y))))
		{
			let innerDiv = (User)op0;
			let mul = (User)innerDiv.GetOperand(0);
			Instruction newDiv = null;
			if (!isSigned && mul.HasNoUnsignedWrap)
				newDiv = Instruction.CreateUDiv(x, y);
			else if (isSigned && mul.HasNoSignedWrap)
				newDiv = Instruction.CreateSDiv(x, y);

			// Exact propagates only if both of the original divides are exact.
			if (newDiv != null)
			{
				newDiv.SetIsExact(inst.IsExact && innerDiv.IsExact);
				return newDiv;
			}
		}

		// (X * Y) / (X * Z) --> Y / Z (and commuted variants)
		if (Match(op0, m_Mul(m_Value(ref x), m_Value(ref y))))
		{
			bool ob0HasNSW = ((User)op0).HasNoSignedWrap;
			bool ob0HasNUW = ((User)op0).HasNoUnsignedWrap;

			Instruction CreateDivOrNull(Value a, Value b)
			{
				bool ob1HasNSW = ((User)op1).HasNoSignedWrap;
				bool ob1HasNUW = ((User)op1).HasNoUnsignedWrap;
				APInt c1 = default;
				APInt c2 = default;
				if (isSigned && ob0HasNSW)
				{
					if (ob1HasNSW && Match(b, m_APInt(ref c1)) && !c1.IsAllOnes)
						return Instruction.CreateSDiv(a, b);
				}
				if (!isSigned && ob0HasNUW)
				{
					if (ob1HasNUW)
						return Instruction.CreateUDiv(a, b);
					if (Match(a, m_APInt(ref c1)) && Match(b, m_APInt(ref c2)) && c2.ULe(c1))
						return Instruction.CreateUDiv(a, b);
				}
				return null;
			}

			if (Match(op1, m_c_Mul(m_Specific(x), m_Value(ref z))))
			{
				if (let val = CreateDivOrNull(y, z))
					return val;
			}
			if (Match(op1, m_c_Mul(m_Specific(y), m_Value(ref z))))
			{
				if (let val = CreateDivOrNull(x, z))
					return val;
			}
		}
		return null;
	}

	/// Take the exact integer log2 of the value. If DoFold is true, create the
	/// actual instructions, otherwise return a non-null dummy value. Return
	/// nullptr on failure. Note, if DoFold is true the caller must ensure that
	/// takeLog2 will succeed, otherwise it may create stray instructions.
	public Value TakeLog2(Value op, int depth, bool assumeNonZero, bool doFold)
	{
		var depth;
		Value IfFold(delegate Value() fn)
		{
			if (!doFold)
				return op;
			return fn();
		}

		// FIXME: assert that Op1 isn't/doesn't contain undef.
		// log2(2^C) -> C
		if (Match(op, m_Power2()))
		{
			return IfFold(scope [&] () =>
				{
					let c = ConstantExpr.ExactLogBase2((Constant)op);
					if (c == null)
						Runtime.FatalError("Failed to constant fold udiv -> logbase2");
					return c;
				});
		}

		// The remaining tests are all recursive, so bail out if we hit the limit.
		if (depth++ == cMaxAnalysisRecursionDepth)
			return null;

		// log2(zext X) -> zext log2(X)
		// FIXME: Require one use?
		Value x = null;
		Value y = null;
		if (Match(op, m_ZExt(m_Value(ref x))))
		{
			if (let logX = TakeLog2(x, depth, assumeNonZero, doFold))
				return IfFold(scope () => mBuilder.CreateZExt(logX, op.mType));
		}

		// log2(trunc x) -> trunc log2(X)
		// FIXME: Require one use?
		if (Match(op, m_Trunc(m_Value(ref x))))
		{
			let ti = (Instruction)op;
			if (assumeNonZero || ti.HasNoUnsignedWrap)
			{
				if (let logX = TakeLog2(x, depth, assumeNonZero, doFold))
					return IfFold(scope () => mBuilder.CreateTrunc(logX, op.mType, "", ti.HasNoUnsignedWrap));
			}
		}

		// log2(X << Y) -> log2(X) + Y
		// FIXME: Require one use unless X is 1?
		if (Match(op, m_Shl(m_Value(ref x), m_Value(ref y))))
		{
			let bo = (User)op;
			// nuw will be set if the `shl` is trivially non-zero.
			if (assumeNonZero || bo.HasNoUnsignedWrap || bo.HasNoSignedWrap)
			{
				if (let logX = TakeLog2(x, depth, assumeNonZero, doFold))
					return IfFold(scope () => mBuilder.CreateAdd(logX, y));
			}
		}

		// log2(X >>u Y) -> log2(X) - Y
		// FIXME: Require one use?
		if (Match(op, m_LShr(m_Value(ref x), m_Value(ref y))))
		{
			let peo = (User)op;
			if (assumeNonZero || peo.IsExact)
			{
				if (let logX = TakeLog2(x, depth, assumeNonZero, doFold))
					return IfFold(scope () => mBuilder.CreateSub(logX, y));
			}
		}

		// log2(X & Y) -> either log2(X) or log2(Y)
		// This requires `AssumeNonZero` as `X & Y` may be zero when X != Y.
		if (assumeNonZero && Match(op, m_And(m_Value(ref x), m_Value(ref y))))
		{
			if (let logX = TakeLog2(x, depth, assumeNonZero, doFold))
				return IfFold(scope () => logX);
			if (let logY = TakeLog2(y, depth, assumeNonZero, doFold))
				return IfFold(scope () => logY);
		}

		// log2(Cond ? X : Y) -> Cond ? log2(X) : log2(Y)
		// FIXME: Require one use?
		if (let si = AsSelectInst(op))
		{
			if (let logX = TakeLog2(si.GetOperand(1), depth, assumeNonZero, doFold))
			{
				if (let logY = TakeLog2(si.GetOperand(2), depth, assumeNonZero, doFold))
					return IfFold(scope () => mBuilder.CreateSelect(si.GetOperand(0), logX, logY));
			}
		}

		// log2(umin(X, Y)) -> umin(log2(X), log2(Y))
		// log2(umax(X, Y)) -> umax(log2(X), log2(Y))
		let minMax = AsMinMaxIntrinsic(op);
		if ((minMax != null) && minMax.HasOneUse && !minMax.IsSignedIntrinsic)
		{
			// Use AssumeNonZero as false here. Otherwise we can hit case where
			// log2(umax(X, Y)) != umax(log2(X), log2(Y)) (because overflow).
			if (let logX = TakeLog2(minMax.GetOperand(0), depth, false, doFold))
			{
				if (let logY = TakeLog2(minMax.GetOperand(1), depth, false, doFold))
					return IfFold(scope () => mBuilder.CreateBinaryIntrinsic(minMax.IntrinsicID, logX, logY));
			}
		}

		return null;
	}

	public Instruction VisitUDiv(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyUDivInst(inst.GetOperand(0), inst.GetOperand(1), inst.IsExact, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		// Handle the integer div common cases
		if (let common = CommonIDivTransforms(inst))
			return common;

		let op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value x = null;
		APInt c1 = default;
		APInt c2 = default;
		if (Match(op0, m_LShr(m_Value(ref x), m_APInt(ref c1))) && Match(op1, m_APInt(ref c2)))
		{
			// (X lshr C1) udiv C2 --> X udiv (C2 << C1)
			bool overflow = false;
			let c2ShlC1 = c2.UShlOv(c1, out overflow);
			if (!overflow)
			{
				bool isExact = inst.IsExact && Match(op0, m_Exact(m_Value()));
				let bo = Instruction.CreateUDiv(x, ConstantInt.Get(x.mType, c2ShlC1));
				if (isExact)
					bo.SetIsExact();
				return bo;
			}
		}

		// Op0 / C where C is large (negative) --> zext (Op0 >= C)
		// TODO: Could use isKnownNegative() to handle non-constant values.
		let ty = inst.mType;
		if (Match(op1, m_Negative()))
		{
			let cmp = mBuilder.CreateICmpUGE(op0, op1);
			return Instruction.CreateZExtOrBitCast(cmp, ty);
		}
		// Op0 / (sext i1 X) --> zext (Op0 == -1) (if X is 0, the div is undefined)
		if (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
		{
			let cmp = mBuilder.CreateICmpEQ(op0, Constant.AllOnesValue(ty));
			return Instruction.CreateZExtOrBitCast(cmp, ty);
		}

		if (let narrowDiv = NarrowUDivURem(inst, this))
			return narrowDiv;

		Value a = null;
		Value b = null;

		// Look through a right-shift to find the common factor:
		// ((Op1 *nuw A) >> B) / Op1 --> A >> B
		if (Match(op0, m_LShr(m_NUWMul(m_Specific(op1), m_Value(ref a)), m_Value(ref b))) ||
			Match(op0, m_LShr(m_NUWMul(m_Value(ref a), m_Specific(op1)), m_Value(ref b))))
		{
			let lshr = Instruction.CreateLShr(a, b);
			if (inst.IsExact && ((User)op0).IsExact)
				lshr.SetIsExact();
			return lshr;
		}

		Value GetShiftableDenom(Value denom)
		{
			// Op0 udiv Op1 -> Op0 lshr log2(Op1), if log2() folds away.
			if (let log2 = TryGetLog2(op1, true))
				return log2;

			// Op0 udiv Op1 -> Op0 lshr cttz(Op1), if Op1 is a power of 2.
			if (IsKnownToBeAPowerOfTwo(denom, true, inst))
			{
				// This will increase instruction count but it's okay
				// since bitwise operations are substantially faster than
				// division.
				return mBuilder.CreateBinaryIntrinsic(IntrinsicID.Cttz, denom, mBuilder.mContext.GetBool(true));
			}

			return null;
		}

		if (let res = GetShiftableDenom(op1))
			return ReplaceInstUsesWith(inst, mBuilder.CreateLShr(op0, res, inst.Name, inst.IsExact));

		return null;
	}

	public Instruction VisitSDiv(Instruction inst)
	{
		var inst;
		if (let v = InstructionSimplify.SimplifySDivInst(inst.GetOperand(0), inst.GetOperand(1), inst.IsExact, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		// Handle the integer div common cases
		if (let common = CommonIDivTransforms(inst))
			return common;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = inst.mType;
		Value x = null;
		// sdiv Op0, -1 --> -Op0
		// sdiv Op0, (sext i1 X) --> -Op0 (because if X is 0, the op is undefined)
		if (Match(op1, m_AllOnes()) || (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1)))
			return Instruction.CreateNSWNeg(op0);

		// X / INT_MIN --> X == INT_MIN
		if (Match(op1, m_SignMask()))
			return Instruction.CreateCast(.ZExt, mBuilder.CreateICmpEQ(op0, op1), ty);

		if (inst.IsExact)
		{
			// sdiv exact X, 1<<C --> ashr exact X, C   iff  1<<C  is non-negative
			if (Match(op1, m_Power2()) && Match(op1, m_NonNegative()))
			{
				let c = ConstantExpr.ExactLogBase2((Constant)op1);
				return Instruction.CreateExactAShr(op0, c);
			}

			// sdiv exact X, (1<<ShAmt) --> ashr exact X, ShAmt (if shl is non-negative)
			Value shAmt = null;
			if (Match(op1, m_NSWShl(m_One(), m_Value(ref shAmt))))
				return Instruction.CreateExactAShr(op0, shAmt);

			// sdiv exact X, -1<<C --> -(ashr exact X, C)
			if (Match(op1, m_NegatedPower2()))
			{
				let negPow2C = ConstantExpr.Neg((Constant)op1);
				let c = ConstantExpr.ExactLogBase2(negPow2C);
				let ashr = mBuilder.CreateAShr(op0, c, scope $"{inst.Name}.neg", true);
				return Instruction.CreateNSWNeg(ashr);
			}
		}

		APInt op1C = default;
		if (Match(op1, m_APInt(ref op1C)))
		{
			// If the dividend is sign-extended and the constant divisor is small enough
			// to fit in the source type, shrink the division to the narrower type:
			// (sext X) sdiv C --> sext (X sdiv C)
			Value op0Src = null;
			if (Match(op0, m_OneUse(m_SExt(m_Value(ref op0Src)))) && (op0Src.mType.ScalarSizeInBits >= op1C.SignificantBits))
			{
				// In the general case, we need to make sure that the dividend is not the
				// minimum signed value because dividing that by -1 is UB. But here, we
				// know that the -1 divisor case is already handled above.
				let narrowDivisor = ConstantExpr.Trunc((Constant)op1, op0Src.mType);
				let narrowOp = mBuilder.CreateSDiv(op0Src, narrowDivisor);
				return Instruction.CreateCast(.SExt, narrowOp, ty);
			}

			// -X / C --> X / -C (if the negation doesn't overflow).
			// TODO: This could be enhanced to handle arbitrary vector constants by
			//       checking if all elements are not the min-signed-val.
			if (!op1C.IsSignedMin && Match(op0, m_NSWNeg(m_Value(ref x))))
			{
				let negC = ConstantInt.Get(ty, -op1C);
				let bo = Instruction.CreateSDiv(x, negC);
				bo.SetIsExact(inst.IsExact);
				return bo;
			}
		}

		// -X / Y --> -(X / Y)
		Value y = null;
		if (Match(inst, m_SDiv(m_OneUse(m_NSWNeg(m_Value(ref x))), m_Value(ref y))))
			return Instruction.CreateNSWNeg(mBuilder.CreateSDiv(x, y, inst.Name, inst.IsExact));

		// abs(X) / X --> X > -1 ? 1 : -1
		// X / abs(X) --> X > -1 ? 1 : -1
		if (Match(inst, m_c_BinOp(m_OneUse(m_Intrinsic(.Abs, m_Value(ref x), m_One())), m_Deferred(ref x))))
		{
			let cond = mBuilder.CreateIsNotNeg(x);
			return Instruction.CreateSelect(cond, ConstantInt.Get(ty, 1), Constant.AllOnesValue(ty));
		}

		let knownDividend = ComputeKnownBits(op0, inst);
		if (!inst.IsExact && (Match(op1, m_Power2(ref op1C)) || Match(op1, m_NegatedPower2(ref op1C))) &&
			(knownDividend.CountMinTrailingZeros >= op1C.CountTrailingZeros()))
		{
			inst.SetIsExact();
			return inst;
		}

		if (knownDividend.IsNonNegative)
		{
			// If both operands are unsigned, turn this into a udiv.
			if (IsKnownNonNegative(op1, mSQ.GetWithInstruction(inst)))
			{
				let bo = Instruction.CreateUDiv(op0, op1, inst.Name);
				bo.SetIsExact(inst.IsExact);
				return bo;
			}

			if (Match(op1, m_NegatedPower2()))
			{
				// X sdiv (-(1 << C)) -> -(X sdiv (1 << C)) ->
				//                    -> -(X udiv (1 << C)) -> -(X u>> C)
				let cNegLog2 = ConstantExpr.ExactLogBase2(ConstantExpr.Neg((Constant)op1));
				let shr = mBuilder.CreateLShr(op0, cNegLog2, inst.Name, inst.IsExact);
				return Instruction.CreateNeg(shr);
			}

			if (IsKnownToBeAPowerOfTwo(op1, true, inst))
			{
				// X sdiv (1 << Y) -> X udiv (1 << Y) ( -> X u>> Y)
				// Safe because the only negative value (1 << Y) can take on is
				// INT_MIN, and X sdiv INT_MIN == X udiv INT_MIN == 0 if X doesn't have
				// the sign bit set.
				let bo = Instruction.CreateUDiv(op0, op1, inst.Name);
				bo.SetIsExact(inst.IsExact);
				return bo;
			}
		}

		// -X / X --> X == INT_MIN ? 1 : -1
		if (ValueTracking.IsKnownNegation(op0, op1))
		{
			let minVal = APInt.SignedMin(ty.ScalarSizeInBits);
			let cond = mBuilder.CreateICmpEQ(op0, ConstantInt.Get(ty, minVal));
			return Instruction.CreateSelect(cond, ConstantInt.Get(ty, 1), Constant.AllOnesValue(ty));
		}
		return null;
	}

	/// Remove negation and try to convert division into multiplication.
	public Instruction FoldFDivConstantDivisor(Instruction inst)
	{
		Constant c = null;
		if (!Match(inst.GetOperand(1), m_Constant(ref c)))
			return null;

		// -X / C --> X / -C
		Value x = null;
		let dl = inst.DataLayout;
		if (Match(inst.GetOperand(0), m_FNeg(m_Value(ref x))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
				return Instruction.CreateFDivFMF(x, negC, inst);
		}

		// nnan X / +0.0 -> copysign(inf, X)
		// nnan nsz X / -0.0 -> copysign(inf, X)
		if (inst.HasNoNaNs && (Match(inst.GetOperand(1), m_PosZeroFP()) || (inst.HasNoSignedZeros && Match(inst.GetOperand(1), m_AnyZeroFP()))))
		{
			let b = scope FoldingBuilder(inst);
			let copySign = b.CreateIntrinsic(IntrinsicID.Copysign, scope IRType[](c.mType),
				scope Value[](ConstantFP.Infinity(inst.mType), inst.GetOperand(0)), inst);
			copySign.TakeName(inst);
			return ReplaceInstUsesWith(inst, copySign);
		}

		// If the constant divisor has an exact inverse, this is always safe. If not,
		// then we can still create a reciprocal if fast-math-flags allow it and the
		// constant is a regular number (not zero, infinite, or denormal).
		if (!(c.HasExactInverseFP || (inst.HasAllowReciprocal && c.IsNormalFP)))
			return null;

		// Disallow denormal constants because we don't know what would happen
		// on all targets.
		// TODO: Use Intrinsic::canonicalize or let function attributes tell us that
		// denorms are flushed?
		let recipC = ConstantFolding.ConstantFoldBinaryOpOperands(.FDiv, ConstantFP.Get(inst.mType, 1.0), c, dl);
		if ((recipC == null) || !recipC.IsNormalFP)
			return null;

		// X / C --> X * (1 / C)
		return Instruction.CreateFMulFMF(inst.GetOperand(0), recipC, inst);
	}

	public Instruction VisitFDiv(Instruction inst)
	{
		let m = inst.Module;

		if (let v = InstructionSimplify.SimplifyFDivInst(inst.GetOperand(0), inst.GetOperand(1), inst.FastMathFlags, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		if (let r = FoldFDivConstantDivisor(inst))
			return r;

		if (let r = FoldFDivConstantDividend(inst))
			return r;

		if (let r = FoldFPSignBitOps(inst))
			return r;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);

		// Convert
		// x = 1.0/sqrt(a)
		// r1 = x * x;
		// r2 = a/sqrt(a);
		//
		// TO
		//
		// r1 = 1/a
		// r2 = sqrt(a)
		// x = r1 * r2
		let r1 = scope SetVector<Instruction>();
		let r2 = scope SetVector<Instruction>();
		if (IsFSqrtDivToFMulLegal(inst, r1, r2))
		{
			let ci = (CallBase)inst.GetOperand(1);
			if (let d = ConvertFSqrtDivIntoFMul(ci, inst, r1, r2, mBuilder, this))
				return d;
		}

		if (op0 is Constant)
		{
			if (let si = AsSelectInst(op1))
			{
				if (let r = FoldOpIntoSelect(inst, si))
					return r;
			}
		}

		if (op1 is Constant)
		{
			if (let si = AsSelectInst(op0))
			{
				if (let r = FoldOpIntoSelect(inst, si))
					return r;
			}
		}

		if (inst.HasAllowReassoc && inst.HasAllowReciprocal)
		{
			Value x = null;
			Value y = null;
			if (Match(op0, m_OneUse(m_FDiv(m_Value(ref x), m_Value(ref y)))) && ((!(y is Constant)) || (!(op1 is Constant))))
			{
				// (X / Y) / Z => X / (Y * Z)
				let yz = mBuilder.CreateFMulFMF(y, op1, inst);
				return Instruction.CreateFDivFMF(x, yz, inst);
			}
			if (Match(op1, m_OneUse(m_FDiv(m_Value(ref x), m_Value(ref y)))) && ((!(y is Constant)) || (!(op0 is Constant))))
			{
				// Z / (X / Y) => (Y * Z) / X
				let yz = mBuilder.CreateFMulFMF(y, op0, inst);
				return Instruction.CreateFDivFMF(yz, x, inst);
			}
			// Z / (1.0 / Y) => (Y * Z)
			//
			// This is a special case of Z / (X / Y) => (Y * Z) / X, with X = 1.0. The
			// m_OneUse check is avoided because even in the case of the multiple uses
			// for 1.0/Y, the number of instructions remain the same and a division is
			// replaced by a multiplication.
			if (Match(op1, m_FDiv(m_SpecificFP(1.0), m_Value(ref y))))
				return Instruction.CreateFMulFMF(y, op0, inst);
		}

		if (inst.HasAllowReassoc && op0.HasOneUse && op1.HasOneUse)
		{
			// sin(X) / cos(X) -> tan(X)
			// cos(X) / sin(X) -> 1/tan(X) (cotangent)
			Value x = null;
			bool isTan = Match(op0, m_Intrinsic(.Sin, m_Value(ref x))) && Match(op1, m_Intrinsic(.Cos, m_Specific(x)));
			bool isCot = !isTan && Match(op0, m_Intrinsic(.Cos, m_Value(ref x))) && Match(op1, m_Intrinsic(.Sin, m_Specific(x)));

			if ((isTan || isCot) && BuildLibCalls.HasFloatFn(mFunc.mModule, mLibrary, inst.mType, .Tan, .Tanf, .Tanl))
			{
				let b = scope FoldingBuilder(inst);
				b.mFastMath = inst.FastMathFlags.mFlags;
				let attrs = ((CallBase)op0).CalledFunction.mAttributes;
				var res = BuildLibCalls.EmitUnaryFloatFnCall(x, mLibrary, .Tan, .Tanf, .Tanl, b, attrs);
				if (isCot)
					res = b.CreateFDiv(ConstantFP.Get(inst.mType, 1.0), res);
				return ReplaceInstUsesWith(inst, res);
			}
		}

		// X / (X * Y) --> 1.0 / Y
		// Reassociate to (X / X -> 1.0) is legal when NaNs are not allowed.
		// We can ignore the possibility that X is infinity because INF/INF is NaN.
		Value x = null;
		Value y = null;
		if (inst.HasNoNaNs && inst.HasAllowReassoc && Match(op1, m_c_FMul(m_Specific(op0), m_Value(ref y))))
		{
			ReplaceOperand(inst, 0, ConstantFP.Get(inst.mType, 1.0));
			ReplaceOperand(inst, 1, y);
			return inst;
		}

		// X / fabs(X) -> copysign(1.0, X)
		// fabs(X) / X -> copysign(1.0, X)
		if (inst.HasNoNaNs && inst.HasNoInfs &&
			(Match(inst, m_FDiv(m_Value(ref x), m_FAbs(m_Deferred(ref x)))) || Match(inst, m_FDiv(m_FAbs(m_Value(ref x)), m_Deferred(ref x)))))
		{
			let v = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Copysign, ConstantFP.Get(inst.mType, 1.0), x, inst);
			return ReplaceInstUsesWith(inst, v);
		}

		if (let mul = FoldFDivPowDivisor(inst, mBuilder))
			return mul;

		if (let mul = FoldFDivSqrtDivisor(inst, mBuilder))
			return mul;

		// pow(X, Y) / X --> pow(X, Y-1)
		if (inst.HasAllowReassoc && Match(op0, m_OneUse(m_Intrinsic(.Pow, m_Specific(op1), m_Value(ref y)))))
		{
			let y1 = mBuilder.CreateFAddFMF(y, ConstantFP.Get(inst.mType, -1.0), inst);
			let pow = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Pow, op1, y1, inst);
			return ReplaceInstUsesWith(inst, pow);
		}

		if (let foldedPowi = FoldPowiReassoc(inst))
			return foldedPowi;

		return null;
	}

	/// This function implements the transforms common to both integer remainder
	/// instructions (urem and srem). It is called by the visitors to those integer
	/// remainder instructions.
	/// Common integer remainder transforms
	public Instruction CommonIRemTransforms(Instruction inst)
	{
		if (let res = CommonIDivRemTransforms(inst))
			return res;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);

		if (op1 is Constant)
		{
			if (let op0I = op0 as Instruction)
			{
				if (let si = AsSelectInst(op0I))
				{
					if (let r = FoldOpIntoSelect(inst, si))
						return r;
				}
				else if (let pn = op0I as PHINode)
				{
					APInt op1Int = default;
					if (Match(op1, m_APInt(ref op1Int)) && !op1Int.IsZero && ((inst.mOpcode == .URem) || !op1Int.IsSignedMin))
					{
						// foldOpIntoPhi will speculate instructions to the end of the PHI's
						// predecessor blocks, so do this only if we know the srem or urem
						// will not fault.
						if (let nv = FoldOpIntoPhi(inst, pn))
							return nv;
					}
				}

				// See if we can fold away this rem instruction.
				if (SimplifyDemandedInstructionBits(inst))
					return inst;
			}
		}

		if (let r = SimplifyIRemMulShl(inst, this))
			return r;

		return null;
	}

	public Instruction VisitURem(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyURemInst(inst.GetOperand(0), inst.GetOperand(1), mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let common = CommonIRemTransforms(inst))
			return common;

		if (let narrowRem = NarrowUDivURem(inst, this))
			return narrowRem;

		// X urem Y -> X and Y-1, where Y is a power of 2,
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = inst.mType;
		if (IsKnownToBeAPowerOfTwo(op1, true, inst))
		{
			// This may increase instruction count, we don't enforce that Y is a
			// constant.
			let n1 = Constant.AllOnesValue(ty);
			let add = mBuilder.CreateAdd(op1, n1);
			return Instruction.CreateAnd(op0, add);
		}

		// 1 urem X -> zext(X != 1)
		if (Match(op0, m_One()))
		{
			let cmp = mBuilder.CreateICmpNE(op1, ConstantInt.Get(ty, 1));
			return Instruction.CreateZExtOrBitCast(cmp, ty);
		}

		// Op0 urem C -> Op0 < C ? Op0 : Op0 - C, where C >= signbit.
		// Op0 must be frozen because we are increasing its number of uses.
		if (Match(op1, m_Negative()))
		{
			var f0 = op0;
			if (!IsGuaranteedNotToBeUndef(op0))
				f0 = mBuilder.CreateFreeze(op0, scope $"{op0.Name}.fr");
			let cmp = mBuilder.CreateICmpULT(f0, op1);
			let sub = mBuilder.CreateSub(f0, op1);
			return Instruction.CreateSelect(cmp, f0, sub);
		}

		// If the divisor is a sext of a boolean, then the divisor must be max
		// unsigned value (-1). Therefore, the remainder is Op0 unless Op0 is also
		// max unsigned value. In that case, the remainder is 0:
		// urem Op0, (sext i1 X) --> (Op0 == -1) ? 0 : Op0
		Value x = null;
		if (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
		{
			var frozenOp0 = op0;
			if (!IsGuaranteedNotToBeUndef(op0))
				frozenOp0 = mBuilder.CreateFreeze(op0, scope $"{op0.Name}.frozen");
			let cmp = mBuilder.CreateICmpEQ(frozenOp0, Constant.AllOnesValue(ty));
			return Instruction.CreateSelect(cmp, Constant.NullValue(ty), frozenOp0);
		}

		// For "(X + 1) % Op1" and if (X u< Op1) => (X + 1) == Op1 ? 0 : X + 1 .
		if (Match(op0, m_Add(m_Value(ref x), m_One())))
		{
			let val = InstructionSimplify.SimplifyICmpInst(SameSignPredicate(.IULT), x, op1, mSQ.GetWithInstruction(inst));
			if ((val != null) && Match(val, m_One()))
			{
				var frozenOp0 = op0;
				if (!IsGuaranteedNotToBeUndef(op0))
					frozenOp0 = mBuilder.CreateFreeze(op0, scope $"{op0.Name}.frozen");
				let cmp = mBuilder.CreateICmpEQ(frozenOp0, op1);
				return Instruction.CreateSelect(cmp, Constant.NullValue(ty), frozenOp0);
			}
		}

		return null;
	}

	public Instruction VisitSRem(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifySRemInst(inst.GetOperand(0), inst.GetOperand(1), mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		// Handle the integer rem common cases
		if (let common = CommonIRemTransforms(inst))
			return common;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		{
			APInt y = default;
			// X % -Y -> X % Y
			if (Match(op1, m_Negative(ref y)) && !y.IsSignedMin)
				return ReplaceOperand(inst, 1, ConstantInt.Get(inst.mType, -y));
		}

		// -X srem Y --> -(X srem Y)
		Value x = null;
		Value y = null;
		if (Match(inst, m_SRem(m_OneUse(m_NSWNeg(m_Value(ref x))), m_Value(ref y))))
			return Instruction.CreateNSWNeg(mBuilder.CreateSRem(x, y));

		// If the sign bits of both operands are zero (i.e. we can prove they are
		// unsigned inputs), turn this into a urem.
		let mask = APInt.SignedMin(inst.mType.ScalarSizeInBits);
		if (MaskedValueIsZero(op1, mask, inst) && MaskedValueIsZero(op0, mask, inst))
		{
			// X srem Y -> X urem Y, iff X and Y don't have sign bit set
			return Instruction.CreateURem(op0, op1, inst.Name);
		}

		// If it's a constant vector, flip any negative values positive.
		if (IsConstantVector(op1) || IsConstantDataVector(op1))
		{
			let c = (Constant)op1;
			int vWidth = (int)c.mType.NumElements;

			bool hasNegative = false;
			bool hasMissing = false;
			for (int i = 0; i != vWidth; i++)
			{
				let elt = c.GetAggregateElement(i);
				if (elt == null)
				{
					hasMissing = true;
					break;
				}

				if (let rhs = elt as ConstantInt)
				{
					if (rhs.mValue.IsNegative)
						hasNegative = true;
				}
			}

			if (hasNegative && !hasMissing)
			{
				let elts = scope List<Constant>()..AddRepeated(vWidth, default);
				for (int i = 0; i != vWidth; i++)
				{
					elts[i] = c.GetAggregateElement(i);
					// Handle undef, etc.
					if (let rhs = elts[i] as ConstantInt)
					{
						if (rhs.mValue.IsNegative)
							elts[i] = (ConstantInt)ConstantExpr.Neg(rhs);
					}
				}

				let newRHSV = ConstantAggregate.Get(elts);
				if (newRHSV != c)
				{
					// Don't loop on -MININT
					return ReplaceOperand(inst, 1, newRHSV);
				}
			}
		}

		return null;
	}

	public Instruction VisitFRem(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyFRemInst(inst.GetOperand(0), inst.GetOperand(1), inst.FastMathFlags, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		return null;
	}
}
