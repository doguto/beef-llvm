// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineSelect.cpp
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
	/// Replace a select operand based on an equality comparison with the identity
	/// constant of a binop.
	static Instruction FoldSelectBinOpIdentity(Instruction sel, TargetLibraryInfo tli, InstCombiner ic)
	{
		// The select condition must be an equality compare with a constant operand.
		Value x = null;
		Constant c = null;
		SameSignPredicate pred = .();
		if (!Match(sel.GetOperand(0), m_Cmp(ref pred, m_Value(ref x), m_Constant(ref c))))
			return null;

		bool isEq = false;
		if (pred.IsEquality)
			isEq = pred == CmpPredicate.IEQ;
		else if (pred == CmpPredicate.OEQ)
			isEq = true;
		else if (pred == CmpPredicate.UNE)
			isEq = false;
		else
			return null;

		// A select operand must be a binop.
		Instruction bo = null;
		if (!Match(sel.GetOperand(isEq ? 1 : 2), m_BinOp(ref bo)))
			return null;

		// The compare constant must be the identity constant for that binop.
		// If this a floating-point compare with 0.0, any zero constant will do.
		let ty = bo.mType;
		let idC = ConstantExpr.BinOpIdentity(bo.mOpcode, ty, true);
		if (idC != c)
		{
			if ((idC == null) || (!!pred.IsInt))
				return null;
			if (!Match(idC, m_AnyZeroFP()) || !Match(c, m_AnyZeroFP()))
				return null;
		}

		// Last, match the compare variable operand with a binop operand.
		Value y = null;
		if (bo.IsCommutative)
		{
			if (!Match(bo, m_c_BinOp(m_Value(ref y), m_Specific(x))))
				return null;
		}
		else
		{
			if (!Match(bo, m_BinOp(m_Value(ref y), m_Specific(x))))
				return null;
		}

		// +0.0 compares equal to -0.0, and so it does not behave as required for this
		// transform. Bail out if we can not exclude that possibility.
		if (let fpo = AsFPMathOperator(bo))
		{
			if (!fpo.HasNoSignedZeros && !ValueTracking.CannotBeNegativeZero(y, ic.SimplifyQuery.GetWithInstruction(sel)))
				return null;
		}

		// BO = binop Y, X
		// S = { select (cmp eq X, C), BO, ? } or { select (cmp ne X, C), ?, BO }
		// =>
		// S = { select (cmp eq X, C),  Y, ? } or { select (cmp ne X, C), ?,  Y }
		return ic.ReplaceOperand(sel, isEq ? 1 : 2, y);
	}

	/// This folds:
	///  select (icmp eq (and X, C1)), TC, FC
	///    iff C1 is a power 2 and the difference between TC and FC is a power-of-2.
	/// To something like:
	///  (shr (and (X, C1)), (log2(C1) - log2(TC-FC))) + FC
	/// Or:
	///  (shl (and (X, C1)), (log2(TC-FC) - log2(C1))) + FC
	/// With some variations depending if FC is larger than TC, or the shift
	/// isn't needed, or the bit widths don't match.
	static Value FoldSelectICmpAnd(Instruction sel, Value condVal, Value trueVal, Value falseVal, Value v, APInt andMask, bool createAnd,
		FoldingBuilder builder)
	{
		var v;
		APInt selTC = default;
		APInt selFC = default;
		if (!Match(trueVal, m_APInt(ref selTC)) || !Match(falseVal, m_APInt(ref selFC)))
			return null;

		let selType = sel.mType;
		// In general, when both constants are non-zero, we would need an offset to
		// replace the select. This would require more instructions than we started
		// with. But there's one special-case that we handle here because it can
		// simplify/reduce the instructions.
		let tc = selTC;
		let fc = selFC;
		if (!tc.IsZero && !fc.IsZero)
		{
			if (tc.Width != andMask.Width)
				return null;
			// If we have to create an 'and', then we must kill the cmp to not
			// increase the instruction count.
			if (createAnd && !condVal.HasOneUse)
				return null;

			// (V & AndMaskC) == 0 ? TC : FC --> TC | (V & AndMaskC)
			// (V & AndMaskC) == 0 ? TC : FC --> TC ^ (V & AndMaskC)
			// (V & AndMaskC) == 0 ? TC : FC --> TC + (V & AndMaskC)
			// (V & AndMaskC) == 0 ? TC : FC --> TC - (V & AndMaskC)
			let tcc = ConstantInt.Get(selType, tc);
			let fcc = ConstantInt.Get(selType, fc);
			let maskC = ConstantInt.Get(selType, andMask);
			for (let opc in Opcode[?](Opcode.Or, Opcode.Xor, Opcode.Add, Opcode.Sub))
			{
				if (ConstantFolding.ConstantFoldBinaryOpOperands(opc, tcc, maskC, sel.DataLayout) == fcc)
				{
					if (createAnd)
						v = builder.CreateAnd(v, maskC);
					return builder.CreateBinOp(opc, tcc, v);
				}
			}

			return null;
		}

		// Make sure one of the select arms is a power-of-2.
		if (!tc.IsPowerOf2 && !fc.IsPowerOf2)
			return null;

		// Determine which shift is needed to transform result of the 'and' into the
		// desired result.
		let valC = (!tc.IsZero) ? tc : fc;
		int valZeros = valC.LogBase2;
		int andZeros = andMask.LogBase2;
		bool shouldNotVal = !tc.IsZero;
		bool needShift = valZeros != andZeros;
		bool needZExtTrunc = selType.ScalarSizeInBits != v.mType.ScalarSizeInBits;

		// If we would need to create an 'and' + 'shift' + 'xor' + cast to replace
		// a 'select' + 'icmp', then this transformation would result in more
		// instructions and potentially interfere with other folding.
		if (((((createAnd ? 1 : 0) + (shouldNotVal ? 1 : 0)) + (needShift ? 1 : 0)) + (needZExtTrunc ? 1 : 0)) > (1 + (condVal.HasOneUse ? 1 : 0)))
			return null;

		// Insert the 'and' instruction on the input to the truncate.
		if (createAnd)
			v = builder.CreateAnd(v, ConstantInt.Get(v.mType, andMask));

		// If types don't match, we can still convert the select by introducing a zext
		// or a trunc of the 'and'.
		if (valZeros > andZeros)
		{
			v = builder.CreateZExtOrTrunc(v, selType);
			v = builder.CreateShl(v, (uint64)(valZeros - andZeros));
		}
		else if (valZeros < andZeros)
		{
			v = builder.CreateLShr(v, (uint64)(andZeros - valZeros));
			v = builder.CreateZExtOrTrunc(v, selType);
		}
		else
			v = builder.CreateZExtOrTrunc(v, selType);

		// Okay, now we know that everything is set up, we just don't know whether we
		// have a icmp_ne or icmp_eq and whether the true or false val is the zero.
		if (shouldNotVal)
			v = builder.CreateXor(v, valC);

		return v;
	}

	/// We want to turn code that looks like this:
	///   %C = or %A, %B
	///   %D = select %cond, %C, %A
	/// into:
	///   %C = select %cond, %B, 0
	///   %D = or %A, %C
	///
	/// Assuming that the specified instruction is an operand to the select, return
	/// a bitmask indicating which operands of this instruction are foldable if they
	/// equal the other incoming value of the select.
	static int GetSelectFoldableOperands(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Add, .FAdd, .Mul, .FMul, .And, .Or, .Xor:
			return 3;
		// Can fold through either operand.
		case .Sub, .FSub, .FDiv, .Shl, .LShr, .AShr:
			// Can only fold on the amount subtracted.
			// Can only fold on the divisor amount.
			// Can only fold on the shift amount.
			return 1;
		default:
			return 0;
		// Cannot fold
		}
	}

	static bool IsSelect01(APInt c1I, APInt c2I)
	{
		if (!c1I.IsZero && !c2I.IsZero)
		{
			// One side must be zero.
			return false;
		}
		return c1I.IsOne || c1I.IsAllOnes || c2I.IsOne || c2I.IsAllOnes;
	}

	/// Try to fold a select to a min/max intrinsic. Many cases are already handled
	/// by matchDecomposedSelectPattern but here we handle the cases where more
	/// extensive modification of the IR is required.
	static Value FoldSelectICmpMinMax(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder, SimplifyQuery sq)
	{
		var cmpLHS = cmp.GetOperand(0);
		var cmpRHS = cmp.GetOperand(1);
		CmpPredicate pred = cmp.mPredicate;

		// (X > Y) ? X : (Y - 1) ==> MIN(X, Y - 1)
		// (X < Y) ? X : (Y + 1) ==> MAX(X, Y + 1)
		// This transformation is valid when overflow corresponding to the sign of
		// the comparison is poison and we must drop the non-matching overflow flag.
		if (cmpRHS == tVal)
		{
			Swap!(cmpLHS, cmpRHS);
			pred = pred.Swapped;
		}

		// TODO: consider handling 'or disjoint' as well, though these would need to
		// be converted to 'add' instructions.
		if (!((cmpLHS == tVal) && (fVal is Instruction)))
			return null;

		if ((pred == .ISGT) && Match(fVal, m_NSWAdd(m_Specific(cmpRHS), m_One())))
		{
			((Instruction)fVal).SetHasNoUnsignedWrap(false);
			return builder.CreateBinaryIntrinsic(IntrinsicID.Smax, tVal, fVal);
		}

		if ((pred == .ISLT) && Match(fVal, m_NSWAdd(m_Specific(cmpRHS), m_AllOnes())))
		{
			((Instruction)fVal).SetHasNoUnsignedWrap(false);
			return builder.CreateBinaryIntrinsic(IntrinsicID.Smin, tVal, fVal);
		}

		if ((pred == .IUGT) && Match(fVal, m_NUWAdd(m_Specific(cmpRHS), m_One())))
		{
			((Instruction)fVal).SetHasNoSignedWrap(false);
			return builder.CreateBinaryIntrinsic(IntrinsicID.Umax, tVal, fVal);
		}

		// Note: We must use isKnownNonZero here because "sub nuw %x, 1" will be
		// canonicalized to "add %x, -1" discarding the nuw flag.
		if ((pred == .IULT) && Match(fVal, m_Add(m_Specific(cmpRHS), m_AllOnes())) && ValueTracking.IsKnownNonZero(cmpRHS, sq))
		{
			((Instruction)fVal).SetHasNoSignedWrap(false);
			((Instruction)fVal).SetHasNoUnsignedWrap(false);
			return builder.CreateBinaryIntrinsic(IntrinsicID.Umin, tVal, fVal);
		}

		return null;
	}

	/// We want to turn:
	///   (select (icmp eq (and X, Y), 0), (and (lshr X, Z), 1), 1)
	/// into:
	///   zext (icmp ne i32 (and X, (or Y, (shl 1, Z))), 0)
	/// Note:
	///   Z may be 0 if lshr is missing.
	/// Worst-case scenario is that we will replace 5 instructions with 5 different
	/// instructions, but we got rid of select.
	static Instruction FoldSelectICmpAndAnd(IRType selType, CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		if (!(cmp.HasOneUse && cmp.GetOperand(0).HasOneUse && (cmp.mPredicate == .IEQ) && Match(cmp.GetOperand(1), m_Zero()) && Match(fVal, m_One())))
			return null;

		// The TrueVal has general form of:  and %B, 1
		Value b = null;
		if (!Match(tVal, m_OneUse(m_And(m_Value(ref b), m_One()))))
			return null;

		// Where %B may be optionally shifted:  lshr %X, %Z.
		Value x = null;
		Value z = null;
		bool hasShift = Match(b, m_OneUse(m_LShr(m_Value(ref x), m_Value(ref z))));

		// The shift must be valid.
		// TODO: This restricts the fold to constant shift amounts. Is there a way to
		//       handle variable shifts safely? PR47012
		if (hasShift && (!Match(z, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(selType.ScalarSizeInBits, (uint64)selType.ScalarSizeInBits)))))
			return null;

		if (!hasShift)
			x = b;

		Value y = null;
		if (!Match(cmp.GetOperand(0), m_c_And(m_Specific(x), m_Value(ref y))))
			return null;

		// ((X & Y) == 0) ? ((X >> Z) & 1) : 1 --> (X & (Y | (1 << Z))) != 0
		// ((X & Y) == 0) ? (X & 1) : 1 --> (X & (Y | 1)) != 0
		let one = ConstantInt.Get(selType, 1);
		let maskB = hasShift ? builder.CreateShl(one, z) : one;
		let fullMask = builder.CreateOr(y, maskB);
		let maskedX = builder.CreateAnd(x, fullMask);
		let iCmpNeZero = builder.CreateIsNotNull(maskedX);
		return Instruction.CreateCast(.ZExt, iCmpNeZero, selType);
	}

	/// We want to turn:
	///   (select (icmp eq (and X, C1), 0), 0, (shl [nsw/nuw] X, C2));
	///   iff C1 is a mask and the number of its leading zeros is equal to C2
	/// into:
	///   shl X, C2
	static Value FoldSelectICmpAndZeroShl(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		var tVal;
		var fVal;
		SameSignPredicate pred = .();
		Value andVal = null;
		if (!Match(cmp, m_ICmp(ref pred, m_Value(ref andVal), m_Zero())))
			return null;

		if (pred == CmpPredicate.INE)
		{
			pred = SameSignPredicate(.IEQ);
			Swap!(tVal, fVal);
		}

		Value x = null;
		APInt c2 = default;
		APInt c1 = default;
		if ((pred != CmpPredicate.IEQ) || (!Match(andVal, m_And(m_Value(ref x), m_APInt(ref c1)))) || !Match(tVal, m_Zero()) ||
			(!Match(fVal, m_Shl(m_Specific(x), m_APInt(ref c2)))))
			return null;

		if (!c1.IsMask || (c1.CountLeadingZeros() != ((int)c2.ZExtValue)))
			return null;

		let fi = fVal as Instruction;
		if (fi == null)
			return null;

		fi.SetHasNoSignedWrap(false);
		fi.SetHasNoUnsignedWrap(false);
		return fVal;
	}

	/// We want to turn:
	///   (select (icmp sgt x, C), lshr (X, Y), ashr (X, Y)); iff C s>= -1
	///   (select (icmp slt x, C), ashr (X, Y), lshr (X, Y)); iff C s>= 0
	/// into:
	///   ashr (X, Y)
	static Value FoldSelectICmpLshrAshr(CmpInst ic, Value trueVal, Value falseVal, FoldingBuilder builder)
	{
		var trueVal;
		var falseVal;
		CmpPredicate pred = ic.mPredicate;
		let cmpLHS = ic.GetOperand(0);
		let cmpRHS = ic.GetOperand(1);
		if (!cmpRHS.mType.IsIntOrIntVector)
			return null;

		Value x = null;
		Value y = null;
		int bitwidth = cmpRHS.mType.ScalarSizeInBits;
		if (((pred != .ISGT) || (!Match(cmpRHS, m_SpecificInt_ICMP(CmpPredicate.ISGE, APInt.AllOnes(bitwidth))))) &&
			((pred != .ISLT) || (!Match(cmpRHS, m_SpecificInt_ICMP(CmpPredicate.ISGE, APInt.Zero(bitwidth))))))
			return null;

		// Canonicalize so that ashr is in FalseVal.
		if (pred == .ISLT)
			Swap!(trueVal, falseVal);

		if (Match(trueVal, m_LShr(m_Value(ref x), m_Value(ref y))) && Match(falseVal, m_AShr(m_Specific(x), m_Specific(y))) &&
			Match(cmpLHS, m_Specific(x)))
		{
			let ashr = (Instruction)falseVal;
			// if lshr is not exact and ashr is, this new ashr must not be exact.
			bool isExact = ashr.IsExact && ((Instruction)trueVal).IsExact;
			return builder.CreateAShr(x, y, ic.Name, isExact);
		}

		return null;
	}

	/// We want to turn:
	///   (select (icmp eq (and X, C1), 0), Y, (BinOp Y, C2))
	/// into:
	///   IF C2 u>= C1
	///     (BinOp Y, (shl (and X, C1), C3))
	///   ELSE
	///     (BinOp Y, (lshr (and X, C1), C3))
	/// iff:
	///   0 on the RHS is the identity value (i.e add, xor, shl, etc...)
	///   C1 and C2 are both powers of 2
	/// where:
	///   IF C2 u>= C1
	///     C3 = Log(C2) - Log(C1)
	///   ELSE
	///     C3 = Log(C1) - Log(C2)
	///
	/// This transform handles cases where:
	/// 1. The icmp predicate is inverted
	/// 2. The select operands are reversed
	/// 3. The magnitude of C2 and C1 are flipped
	static Value FoldSelectICmpAndBinOp(Value condVal, Value trueVal, Value falseVal, Value v, APInt andMask, bool createAnd, FoldingBuilder builder)
	{
		var v;
		// Only handle integer compares.
		if (!trueVal.mType.IsIntOrIntVector)
			return null;

		int c1Log = andMask.LogBase2;
		Value y = null;
		Instruction binOp = null;
		APInt c2 = default;
		bool needXor = false;
		if (Match(falseVal, m_BinOp(m_Specific(trueVal), m_Power2(ref c2))))
		{
			y = trueVal;
			binOp = (Instruction)falseVal;
			needXor = false;
		}
		else if (Match(trueVal, m_BinOp(m_Specific(falseVal), m_Power2(ref c2))))
		{
			y = falseVal;
			binOp = (Instruction)trueVal;
			needXor = true;
		}
		else
			return null;

		// Check that 0 on RHS is identity value for this binop.
		let identityC = ConstantExpr.BinOpIdentity(binOp.mOpcode, binOp.mType, true);
		if ((identityC == null) || !identityC.IsNullValue)
			return null;

		int c2Log = c2.LogBase2;

		bool needShift = c1Log != c2Log;
		bool needZExtTrunc = y.mType.ScalarSizeInBits != v.mType.ScalarSizeInBits;

		// Make sure we don't create more instructions than we save.
		if (((((needShift ? 1 : 0) + (needXor ? 1 : 0)) + (needZExtTrunc ? 1 : 0)) + (createAnd ? 1 : 0)) > ((condVal.HasOneUse ? 1 : 0) + (binOp.HasOneUse ? 1 : 0)))
			return null;

		if (createAnd)
		{
			// Insert the AND instruction on the input to the truncate.
			v = builder.CreateAnd(v, ConstantInt.Get(v.mType, andMask));
		}

		if (c2Log > c1Log)
		{
			v = builder.CreateZExtOrTrunc(v, y.mType);
			v = builder.CreateShl(v, (uint64)(c2Log - c1Log));
		}
		else if (c1Log > c2Log)
		{
			v = builder.CreateLShr(v, (uint64)(c1Log - c2Log));
			v = builder.CreateZExtOrTrunc(v, y.mType);
		}
		else
			v = builder.CreateZExtOrTrunc(v, y.mType);

		if (needXor)
			v = builder.CreateXor(v, c2);

		let res = builder.CreateBinOp(binOp.mOpcode, y, v);
		if (let bo = AsBinaryOperator(res))
			bo.CopyIRFlags(binOp);
		return res;
	}

	/// Canonicalize a set or clear of a masked set of constant bits to
	/// select-of-constants form.
	static Instruction FoldSetClearBits(Instruction sel, FoldingBuilder builder)
	{
		let cond = sel.GetOperand(0);
		let t = sel.GetOperand(1);
		let f = sel.GetOperand(2);
		let ty = sel.mType;
		Value x = null;
		APInt notC = default;
		APInt c = default;

		// Cond ? (X & ~C) : (X | C) --> (X & ~C) | (Cond ? 0 : C)
		if (Match(t, m_And(m_Value(ref x), m_APInt(ref notC))) && Match(f, m_OneUse(m_Or(m_Specific(x), m_APInt(ref c)))) && (notC == (~c)))
		{
			let zero = Constant.NullValue(ty);
			let orC = ConstantInt.Get(ty, c);
			let newSel = builder.CreateSelect(cond, zero, orC, "masksel", sel);
			return Instruction.CreateOr(t, newSel);
		}

		// Cond ? (X | C) : (X & ~C) --> (X & ~C) | (Cond ? C : 0)
		if (Match(f, m_And(m_Value(ref x), m_APInt(ref notC))) && Match(t, m_OneUse(m_Or(m_Specific(x), m_APInt(ref c)))) && (notC == (~c)))
		{
			let zero = Constant.NullValue(ty);
			let orC = ConstantInt.Get(ty, c);
			let newSel = builder.CreateSelect(cond, orC, zero, "masksel", sel);
			return Instruction.CreateOr(f, newSel);
		}

		return null;
	}

	//   select (x == 0), 0, x * y --> freeze(y) * x
	//   select (y == 0), 0, x * y --> freeze(x) * y
	//   select (x == 0), undef, x * y --> freeze(y) * x
	//   select (x == undef), 0, x * y --> freeze(y) * x
	// Usage of mul instead of 0 will make the result more poisonous,
	// so the operand that was not checked in the condition should be frozen.
	// The latter folding is applied only when a constant compared with x is
	// is a vector consisting of 0 and undefs. If a constant compared with x
	// is a scalar undefined value or undefined vector then an expression
	// should be already folded into a constant.
	//
	// This also holds all operations such that Op(0) == 0
	// e.g. Shl, Umin, etc
	static Instruction FoldSelectZeroOrFixedOp(Instruction si, InstCombiner ic)
	{
		let condVal = si.GetOperand(0);
		var trueVal = si.GetOperand(1);
		var falseVal = si.GetOperand(2);
		Value x = null;
		Value y = null;
		SameSignPredicate predicate = .();

		// Assuming that constant compared with zero is not undef (but it may be
		// a vector with some undef elements). Otherwise (when a constant is undef)
		// the select expression should be already simplified.
		if ((!Match(condVal, m_ICmp(ref predicate, m_Value(ref x), m_Zero()))) || !predicate.IsEquality)
			return null;

		if (predicate == CmpPredicate.INE)
			Swap!(trueVal, falseVal);

		// Check that TrueVal is a constant instead of matching it with m_Zero()
		// to handle the case when it is a scalar undef value or a vector containing
		// non-zero elements that are masked by undef elements in the compare
		// constant.
		let trueValC = trueVal as Constant;
		if ((trueValC == null) || (!(falseVal is Instruction)))
			return null;

		bool freezeY = false;
		if (Match(falseVal, m_c_Mul(m_Specific(x), m_Value(ref y))) || Match(falseVal, m_c_And(m_Specific(x), m_Value(ref y))) ||
			Match(falseVal, m_FShl(m_Specific(x), m_Specific(x), m_Value(ref y))) ||
			Match(falseVal, m_FShr(m_Specific(x), m_Specific(x), m_Value(ref y))) || Match(falseVal, m_c_Intrinsic(.Umin, m_Specific(x), m_Value(ref y))))
			freezeY = true;
		else if (Match(falseVal, m_IDiv(m_Specific(x), m_Value(ref y))) || Match(falseVal, m_IRem(m_Specific(x), m_Value(ref y))))
			freezeY = false;
		else
			return null;

		let zeroC = (Constant)((Instruction)condVal).GetOperand(1);
		let mergedC = Constant.MergeUndefsWith(trueValC, zeroC);
		// If X is compared with 0 then TrueVal could be either zero or undef.
		// m_Zero match vectors containing some undef elements, but for scalars
		// m_Undef should be used explicitly.
		if (!Match(mergedC, m_Zero()) && !Match(mergedC, m_Undef()))
			return null;

		let falseValI = (Instruction)falseVal;
		if (freezeY)
		{
			let frY = ic.InsertNewInstBefore(Instruction.CreateFreeze(y, scope $"{y.Name}.fr"), falseValI);
			ic.ReplaceOperand(falseValI, (falseValI.GetOperand(0) == y) ? 0 : (falseValI.GetOperand(1) == y) ? 1 : 2, frY);
		}
		return ic.ReplaceInstUsesWith(si, falseValI);
	}

	/// Transform patterns such as (a > b) ? a - b : 0 into usub.sat(a, b).
	/// There are 8 commuted/swapped variants of this pattern.
	static Value CanonicalizeSaturatedSubtract(CmpInst ici, Value trueVal, Value falseVal, FoldingBuilder builder)
	{
		var trueVal;
		var falseVal;
		CmpPredicate pred = ici.mPredicate;
		var a = ici.GetOperand(0);
		var b = ici.GetOperand(1);

		// (b > a) ? 0 : a - b -> (b <= a) ? a - b : 0
		// (a == 0) ? 0 : a - 1 -> (a != 0) ? a - 1 : 0
		if (Match(trueVal, m_Zero()))
		{
			pred = pred.Inverse;
			Swap!(trueVal, falseVal);
		}

		if (!Match(falseVal, m_Zero()))
			return null;

		// ugt 0 is canonicalized to ne 0 and requires special handling
		// (a != 0) ? a + -1 : 0 -> usub.sat(a, 1)
		if (pred == .INE)
		{
			if (Match(b, m_Zero()) && Match(trueVal, m_Add(m_Specific(a), m_AllOnes())))
				return builder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, a, ConstantInt.Get(a.mType, 1));
			return null;
		}

		if (!pred.IsUnsigned)
			return null;

		if ((pred == .IULE) || (pred == .IULT))
		{
			// (b < a) ? a - b : 0 -> (a > b) ? a - b : 0
			Swap!(a, b);
			pred = pred.Swapped;
		}

		// Ensure the sub is of the form:
		//  (a > b) ? a - b : 0 -> usub.sat(a, b)
		//  (a > b) ? b - a : 0 -> -usub.sat(a, b)
		// Checking for both a-b and a+(-b) as a constant.
		bool isNegative = false;
		APInt c = default;
		if (Match(trueVal, m_Sub(m_Specific(b), m_Specific(a))) ||
			(Match(a, m_APInt(ref c)) && Match(trueVal, m_Add(m_Specific(b), m_SpecificInt(-c)))))
			isNegative = true;
		else if ((!Match(trueVal, m_Sub(m_Specific(a), m_Specific(b)))) &&
			(!(Match(b, m_APInt(ref c)) && Match(trueVal, m_Add(m_Specific(a), m_SpecificInt(-c))))))
			return null;

		// If we are adding a negate and the sub and icmp are used anywhere else, we
		// would end up with more instructions.
		if (isNegative && !trueVal.HasOneUse && !ici.HasOneUse)
			return null;

		// (a > b) ? a - b : 0 -> usub.sat(a, b)
		// (a > b) ? b - a : 0 -> -usub.sat(a, b)
		var result = builder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, a, b);
		if (isNegative)
			result = builder.CreateNeg(result);
		return result;
	}

	static Value CanonicalizeSaturatedAddUnsigned(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		var tVal;
		var fVal;

		// Match unsigned saturated add with constant.
		var cmp0 = cmp.GetOperand(0);
		var cmp1 = cmp.GetOperand(1);
		CmpPredicate pred = cmp.mPredicate;
		Value x = null;
		APInt c = default;

		// Match unsigned saturated add of 2 variables with an unnecessary 'not'.
		// There are 8 commuted variants.
		// Canonicalize -1 (saturated result) to true value of the select.
		if (Match(fVal, m_AllOnes()))
		{
			Swap!(tVal, fVal);
			pred = pred.Inverse;
		}
		if (!Match(tVal, m_AllOnes()))
			return null;

		// uge -1 is canonicalized to eq -1 and requires special handling
		// (a == -1) ? -1 : a + 1 -> uadd.sat(a, 1)
		if (pred == .IEQ)
		{
			if (Match(fVal, m_Add(m_Specific(cmp0), m_One())) && Match(cmp1, m_AllOnes()))
				return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, cmp0, ConstantInt.Get(cmp0.mType, 1));
			return null;
		}

		if (((pred == .IUGE) || (pred == .IUGT)) && Match(fVal, m_Add(m_Specific(cmp0), m_APIntAllowPoison(ref c))) &&
			Match(cmp1, m_SpecificIntAllowPoison(~c)))
		{
			// (X u> ~C) ? -1 : (X + C) --> uadd.sat(X, C)
			// (X u>= ~C)? -1 : (X + C) --> uadd.sat(X, C)
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, cmp0, ConstantInt.Get(cmp0.mType, c));
		}

		// Negative one does not work here because X u> -1 ? -1, X + -1 is not a
		// saturated add.
		if ((pred == .IUGT) && Match(fVal, m_Add(m_Specific(cmp0), m_APIntAllowPoison(ref c))) &&
			Match(cmp1, m_SpecificIntAllowPoison((~c) - APInt((~c).Width, 1))) && !c.IsAllOnes)
		{
			// (X u> ~C - 1) ? -1 : (X + C) --> uadd.sat(X, C)
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, cmp0, ConstantInt.Get(cmp0.mType, c));
		}

		// Zero does not work here because X u>= 0 ? -1 : X -> is always -1, which is
		// not a saturated add.
		if ((pred == .IUGE) && Match(fVal, m_Add(m_Specific(cmp0), m_APIntAllowPoison(ref c))) && Match(cmp1, m_SpecificIntAllowPoison(-c)) &&
			!c.IsZero)
		{
			// (X u >= -C) ? -1 : (X + C) --> uadd.sat(X, C)
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, cmp0, ConstantInt.Get(cmp0.mType, c));
		}

		// Canonicalize predicate to less-than or less-or-equal-than.
		if ((pred == .IUGT) || (pred == .IUGE))
		{
			Swap!(cmp0, cmp1);
			pred = pred.Swapped;
		}
		if ((pred != .IULT) && (pred != .IULE))
			return null;

		// Match unsigned saturated add of 2 variables with an unnecessary 'not'.
		// Strictness of the comparison is irrelevant.
		Value y = null;
		if (Match(cmp0, m_Not(m_Value(ref x))) && Match(fVal, m_c_Add(m_Specific(x), m_Value(ref y))) && (y == cmp1))
		{
			// (~X u< Y) ? -1 : (X + Y) --> uadd.sat(X, Y)
			// (~X u< Y) ? -1 : (Y + X) --> uadd.sat(X, Y)
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, x, y);
		}
		// The 'not' op may be included in the sum but not the compare.
		// Strictness of the comparison is irrelevant.
		x = cmp0;
		y = cmp1;
		if (Match(fVal, m_c_Add(m_NotForbidPoison(m_Specific(x)), m_Specific(y))))
		{
			// (X u< Y) ? -1 : (~X + Y) --> uadd.sat(~X, Y)
			// (X u< Y) ? -1 : (Y + ~X) --> uadd.sat(Y, ~X)
			let bo = (Instruction)fVal;
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, bo.GetOperand(0), bo.GetOperand(1));
		}
		// The overflow may be detected via the add wrapping round.
		// This is only valid for strict comparison!
		if ((pred == .IULT) && Match(cmp0, m_c_Add(m_Specific(cmp1), m_Value(ref y))) && Match(fVal, m_c_Add(m_Specific(cmp1), m_Specific(y))))
		{
			// ((X + Y) u< X) ? -1 : (X + Y) --> uadd.sat(X, Y)
			// ((X + Y) u< Y) ? -1 : (X + Y) --> uadd.sat(X, Y)
			return builder.CreateBinaryIntrinsic(IntrinsicID.UaddSat, cmp1, y);
		}

		return null;
	}

	static Value CanonicalizeSaturatedAddSigned(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		var tVal;
		var fVal;
		// Match saturated add with constant.
		var cmp0 = cmp.GetOperand(0);
		var cmp1 = cmp.GetOperand(1);
		CmpPredicate pred = cmp.mPredicate;
		Value x = null;
		APInt c = default;

		// Canonicalize INT_MAX to true value of the select.
		if (Match(fVal, m_MaxSignedValue()))
		{
			Swap!(tVal, fVal);
			pred = pred.Inverse;
		}

		if (!Match(tVal, m_MaxSignedValue()))
			return null;

		// sge maximum signed value is canonicalized to eq maximum signed value and
		// requires special handling (a == INT_MAX) ? INT_MAX : a + 1 -> sadd.sat(a,
		// 1)
		if (pred == .IEQ)
		{
			if (Match(fVal, m_Add(m_Specific(cmp0), m_One())) && (cmp1 == tVal))
				return builder.CreateBinaryIntrinsic(IntrinsicID.SaddSat, cmp0, ConstantInt.Get(cmp0.mType, 1));
			return null;
		}

		// (X > Y) ? INT_MAX : (X + C) --> sadd.sat(X, C)
		// (X >= Y) ? INT_MAX : (X + C) --> sadd.sat(X, C)
		// where Y is INT_MAX - C or INT_MAX - C - 1, and C > 0
		if (((pred == .ISGT) || (pred == .ISGE)) && (cmp1 is Constant) && Match(fVal, m_Add(m_Specific(cmp0), m_StrictlyPositive(ref c))))
		{
			let intMax = APInt.SignedMax(cmp1.mType.ScalarSizeInBits);

			// For SGE, try to flip to SGT to normalize the comparison constant.
			if (pred == .ISGE)
			{
				if (let flipped = GetFlippedStrictnessPredicateAndConstant(SameSignPredicate(pred), (Constant)cmp1))
				{
					pred = flipped.0;
					cmp1 = flipped.1;
				}
			}

			// Check the pattern: X > INT_MAX - C or X > INT_MAX - C - 1
			if ((pred == .ISGT) &&
				(Match(cmp1, m_SpecificIntAllowPoison(intMax - c)) ||
				Match(cmp1, m_SpecificIntAllowPoison((intMax - c) - APInt((intMax - c).Width, 1)))))
				return builder.CreateBinaryIntrinsic(IntrinsicID.SaddSat, cmp0, ConstantInt.Get(cmp0.mType, c));
		}

		// Canonicalize predicate to less-than or less-or-equal-than.
		if ((pred == .ISGT) || (pred == .ISGE))
		{
			Swap!(cmp0, cmp1);
			pred = pred.Swapped;
		}

		if ((pred != .ISLT) && (pred != .ISLE))
			return null;

		if (Match(cmp0, m_NSWSub(m_MaxSignedValue(), m_Value(ref x))) && Match(fVal, m_c_Add(m_Specific(x), m_Specific(cmp1))))
		{
			// (INT_MAX - X s< Y) ? INT_MAX : (X + Y) --> sadd.sat(X, Y)
			// (INT_MAX - X s< Y) ? INT_MAX : (Y + X) --> sadd.sat(X, Y)
			return builder.CreateBinaryIntrinsic(IntrinsicID.SaddSat, x, cmp1);
		}

		return null;
	}

	static Value CanonicalizeSaturatedAdd(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		if (!cmp.HasOneUse)
			return null;

		if (let v = CanonicalizeSaturatedAddUnsigned(cmp, tVal, fVal, builder))
			return v;

		if (let v = CanonicalizeSaturatedAddSigned(cmp, tVal, fVal, builder))
			return v;

		return null;
	}

	/// Try to match patterns with select and subtract as absolute difference.
	static Value FoldAbsDiff(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		var ti = tVal as Instruction;
		var fi = fVal as Instruction;
		if ((ti == null) || (fi == null))
			return null;

		// Normalize predicate to gt/lt rather than ge/le.
		CmpPredicate pred = cmp.mPredicate.Strict;
		var a = cmp.GetOperand(0);
		var b = cmp.GetOperand(1);

		// Normalize "A - B" as the true value of the select.
		if (Match(fi, m_Sub(m_Specific(a), m_Specific(b))))
		{
			Swap!(fi, ti);
			pred = pred.Swapped;
		}

		// With any pair of no-wrap subtracts:
		// (A > B) ? (A - B) : (B - A) --> abs(A - B)
		if ((pred == .ISGT) && Match(ti, m_Sub(m_Specific(a), m_Specific(b))) && Match(fi, m_Sub(m_Specific(b), m_Specific(a))) &&
			(ti.HasNoSignedWrap || ti.HasNoUnsignedWrap) && (fi.HasNoSignedWrap || fi.HasNoUnsignedWrap))
		{
			// The remaining subtract is not "nuw" any more.
			// If there's one use of the subtract (no other use than the use we are
			// about to replace), then we know that the sub is "nsw" in this context
			// even if it was only "nuw" before. If there's another use, then we can't
			// add "nsw" to the existing instruction because it may not be safe in the
			// other user's context.
			ti.SetHasNoUnsignedWrap(false);
			if (!ti.HasNoSignedWrap)
				ti.SetHasNoSignedWrap(ti.HasOneUse);
			return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, ti, builder.mContext.GetBool(true));
		}

		// Match: (A > B) ? (A - B) : (0 - (A - B)) --> abs(A - B)
		if ((pred == .ISGT) && Match(ti, m_NSWSub(m_Specific(a), m_Specific(b))) && Match(fi, m_Neg(m_Specific(ti))))
			return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, ti, builder.mContext.GetBool(false));

		// Match: (A < B) ? (0 - (A - B)) : (A - B) --> abs(A - B)
		if ((pred == .ISLT) && Match(fi, m_NSWSub(m_Specific(a), m_Specific(b))) && Match(ti, m_Neg(m_Specific(fi))))
			return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, fi, builder.mContext.GetBool(false));

		// Match: (A > B) ? (0 - (B - A)) : (B - A) --> abs(B - A)
		if ((pred == .ISGT) && Match(fi, m_NSWSub(m_Specific(b), m_Specific(a))) && Match(ti, m_Neg(m_Specific(fi))))
			return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, fi, builder.mContext.GetBool(false));

		// Match: (A < B) ? (B - A) : (0 - (B - A)) --> abs(B - A)
		if ((pred == .ISLT) && Match(ti, m_NSWSub(m_Specific(b), m_Specific(a))) && Match(fi, m_Neg(m_Specific(ti))))
			return builder.CreateBinaryIntrinsic(IntrinsicID.Abs, ti, builder.mContext.GetBool(false));

		return null;
	}

	/// Fold the following code sequence:
	/// ode
	///   int a = ctlz(x & -x);
	//    x ? 31 - a : a;
	//    // or
	//    x ? 31 - a : 32;
	/// ode
	///
	/// into:
	///   cttz(x)
	static Instruction FoldSelectCtlzToCttz(CmpInst ici, Value trueVal, Value falseVal, FoldingBuilder builder)
	{
		var trueVal;
		var falseVal;
		int bitWidth = trueVal.mType.ScalarSizeInBits;
		if (!ici.mPredicate.IsEquality || !Match(ici.GetOperand(1), m_Zero()))
			return null;

		if (ici.mPredicate == .INE)
			Swap!(trueVal, falseVal);

		Value ctlz = null;
		if (!Match(falseVal, m_Xor(m_Value(ref ctlz), m_SpecificInt((uint64)(bitWidth - 1)))))
			return null;

		if (!Match(ctlz, m_Intrinsic(.Ctlz)))
			return null;

		if ((trueVal != ctlz) && (!Match(trueVal, m_SpecificInt((uint64)bitWidth))))
			return null;

		var x = ici.GetOperand(0);
		let ii = (CallBase)ctlz;
		if (!Match(ii.GetOperand(0), m_c_And(m_Specific(x), m_Neg(m_Specific(x)))))
			return null;

		let f = Intrinsic.Get(IntrinsicID.Cttz).Declare(ii.Module, params scope IRType[](ii.mType));
		return CallBase.Create(f, scope Value[](x, ii.GetOperand(1)));
	}

	/// Attempt to fold a cttz/ctlz followed by a icmp plus select into a single
	/// call to cttz/ctlz with flag 'is_zero_poison' cleared.
	///
	/// For example, we can fold the following code sequence:
	/// ode
	///   %0 = tail call i32 @llvm.cttz.i32(i32 %x, i1 true)
	///   %1 = icmp ne i32 %x, 0
	///   %2 = select i1 %1, i32 %0, i32 32
	/// ode
	///
	/// into:
	///   %0 = tail call i32 @llvm.cttz.i32(i32 %x, i1 false)
	static Value FoldSelectCttzCtlz(CmpInst ici, Value trueVal, Value falseVal, InstCombiner ic)
	{
		CmpPredicate pred = ici.mPredicate;
		var cmpLHS = ici.GetOperand(0);
		var cmpRHS = ici.GetOperand(1);

		// Check if the select condition compares a value for equality.
		if (!ici.mPredicate.IsEquality)
			return null;

		var selectArg = falseVal;
		var valueOnZero = trueVal;
		if (pred == .INE)
			Swap!(selectArg, valueOnZero);

		// Skip zero extend/truncate.
		Value count = null;
		if ((!Match(selectArg, m_ZExt(m_Value(ref count)))) && (!Match(selectArg, m_Trunc(m_Value(ref count)))))
			count = selectArg;

		// Check that 'Count' is a call to intrinsic cttz/ctlz. Also check that the
		// input to the cttz/ctlz is used as LHS for the compare instruction.
		Value x = null;
		if ((!Match(count, m_Intrinsic(.Cttz, m_Value(ref x)))) && (!Match(count, m_Intrinsic(.Ctlz, m_Value(ref x)))))
			return null;

		// (X == 0) ? BitWidth : ctz(X)
		// (X == -1) ? BitWidth : ctz(~X)
		// (X == Y) ? BitWidth : ctz(X ^ Y)
		if (((x != cmpLHS) || !Match(cmpRHS, m_Zero())) && ((!Match(x, m_Not(m_Specific(cmpLHS)))) || !Match(cmpRHS, m_AllOnes())) &&
			(!Match(x, m_c_Xor(m_Specific(cmpLHS), m_Specific(cmpRHS)))))
			return null;

		let ii = (CallBase)count;

		// Check if the value propagated on zero is a constant number equal to the
		// sizeof in bits of 'Count'.
		int sizeOfInBits = count.mType.ScalarSizeInBits;
		if (Match(valueOnZero, m_SpecificInt((uint64)sizeOfInBits)))
		{
			// Explicitly clear the 'is_zero_poison' flag. It's always valid to go from
			// true to false on this flag, so we can replace it for all users.
			ii.SetOperand(1, ConstantInt.False(ii.Context));
			// A range annotation on the intrinsic may no longer be valid.
			ii.DropPoisonGeneratingAnnotations();
			ic.AddToWorklist(ii);
			return selectArg;
		}

		// The ValueOnZero is not the bitwidth. But if the cttz/ctlz (and optional
		// zext/trunc) have one use (ending at the select), the cttz/ctlz result will
		// not be used if the input is zero. Relax to 'zero is poison' for that case.
		if (ii.HasOneUse && selectArg.HasOneUse && !Match(ii.GetOperand(1), m_One()))
		{
			ii.SetOperand(1, ConstantInt.True(ii.Context));
			// noundef attribute on the intrinsic may no longer be valid.
			ii.DropUBImplyingMetadata();
			ic.AddToWorklist(ii);
		}

		return null;
	}

	static Value CanonicalizeSPF(CmpInst cmp, Value trueVal, Value falseVal, InstCombiner ic)
	{
		Value lhs = null;
		Value rhs = null;
		// TODO: What to do with pointer min/max patterns?
		if (!trueVal.mType.IsIntOrIntVector)
			return null;

		SelectPatternFlavor spf = MatchDecomposedSelectPattern(cmp, trueVal, falseVal, ref lhs, ref rhs).mFlavor;
		if ((spf == .Abs) || (spf == .NAbs))
		{
			if (!cmp.HasOneUse && !rhs.HasOneUse)
				return null;

			// TODO: Relax this restriction.
			// Note that NSW flag can only be propagated for normal, non-negated abs!
			bool intMinIsPoison = (spf == .Abs) && Match(rhs, m_NSWNeg(m_Specific(lhs)));
			let intMinIsPoisonC = ConstantInt.Get(cmp.Context.Int1Type, intMinIsPoison ? 1 : 0);
			let abs = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, lhs, intMinIsPoisonC);

			if (spf == .NAbs)
				return ic.mBuilder.CreateNeg(abs);
			// Always without NSW flag!
			return abs;
		}

		if (SelectPatternResult.IsMinOrMax(spf))
		{
			IntrinsicID intrinsicID = GetMinMaxIntrinsic(spf);
			return ic.mBuilder.CreateBinaryIntrinsic(intrinsicID, lhs, rhs);
		}

		return null;
	}

	// See if this is a pattern like:
	//   %old_cmp1 = icmp slt i32 %x, C2
	//   %old_replacement = select i1 %old_cmp1, i32 %target_low, i32 %target_high
	//   %old_x_offseted = add i32 %x, C1
	//   %old_cmp0 = icmp ult i32 %old_x_offseted, C0
	//   %r = select i1 %old_cmp0, i32 %x, i32 %old_replacement
	// This can be rewritten as more canonical pattern:
	//   %new_cmp1 = icmp slt i32 %x, -C1
	//   %new_cmp2 = icmp sge i32 %x, C0-C1
	//   %new_clamped_low = select i1 %new_cmp1, i32 %target_low, i32 %x
	//   %r = select i1 %new_cmp2, i32 %target_high, i32 %new_clamped_low
	// Iff -C1 s<= C2 s<= C0-C1
	// Also ULT predicate can also be UGT iff C0 != -1 (+invert result)
	//      SLT predicate can also be SGT iff C2 != INT_MAX (+invert res.)
	static Value CanonicalizeClampLike(Instruction sel0, CmpInst cmp0, FoldingBuilder builder, InstCombiner ic)
	{
		var x = sel0.GetOperand(1);
		var sel1 = sel0.GetOperand(2);

		// First match the condition of the outermost select.
		// Said condition must be one-use.
		if (!cmp0.HasOneUse)
			return null;
		CmpPredicate pred0 = cmp0.mPredicate;
		let cmp00 = cmp0.GetOperand(0);
		Constant c0 = null;
		if (!Match(cmp0.GetOperand(1), m_CombineAnd(m_AnyIntegralConstant(), m_Constant(ref c0))))
			return null;

		if (!IsSelectInst(sel1))
		{
			pred0 = pred0.Inverse;
			Swap!(x, sel1);
		}

		// Canonicalize Cmp0 into ult or uge.
		// FIXME: we shouldn't care about lanes that are 'undef' in the end?
		switch (pred0)
		{
		case .IULT, .IUGE:
			// Although icmp ult %x, 0 is an unusual thing to try and should generally
			// have been simplified, it does not verify with undef inputs so ensure we
			// are not in a strange state.
			if (!Match(c0, m_SpecificInt_ICMP(CmpPredicate.INE, APInt.Zero(c0.mType.ScalarSizeInBits))))
				return null;
		// Great!
		case .IULE, .IUGT:
			// We want to canonicalize it to 'ult' or 'uge', so we'll need to increment
			// C0, which again means it must not have any all-ones elements.
			if (!Match(c0, m_SpecificInt_ICMP(CmpPredicate.INE, APInt.AllOnes(c0.mType.ScalarSizeInBits))))
				return null;
			// Can't do, have all-ones element[s].
			pred0 = pred0.FlippedStrictness;
			c0 = InstCombiner.AddOne(c0);
		default:
			return null;
		// Unknown predicate.
		}

		// Now that we've canonicalized the ICmp, we know the X we expect;
		// the select in other hand should be one-use.
		if (!sel1.HasOneUse)
			return null;

		// If the types do not match, look through any truncs to the underlying
		// instruction.
		if ((cmp00.mType != x.mType) && x.HasOneUse)
			Match(x, m_TruncOrSelf(m_Value(ref x)));

		// We now can finish matching the condition of the outermost select:
		// it should either be the X itself, or an addition of some constant to X.
		Constant c1 = null;
		if (cmp00 == x)
			c1 = Constant.NullValue(x.mType);
		else if (!Match(cmp00, m_Add(m_Specific(x), m_CombineAnd(m_AnyIntegralConstant(), m_Constant(ref c1)))))
			return null;

		Value cmp1 = null;
		SameSignPredicate pred1 = .();
		Constant c2 = null;
		Value replacementLow = null;
		Value replacementHigh = null;
		if ((!Match(sel1, m_Select(m_Value(ref cmp1), m_Value(ref replacementLow), m_Value(ref replacementHigh)))) ||
			(!Match(cmp1, m_ICmp(ref pred1, m_Specific(x), m_CombineAnd(m_AnyIntegralConstant(), m_Constant(ref c2))))))
			return null;

		if (!cmp1.HasOneUse && ((cmp00 == x) || !cmp00.HasOneUse))
			return null;

		// Not enough one-use instructions for the fold.
		// FIXME: this restriction could be relaxed if Cmp1 can be reused as one of
		//        two comparisons we'll need to build.
		// Canonicalize Cmp1 into the form we expect.
		// FIXME: we shouldn't care about lanes that are 'undef' in the end?
		switch (pred1.mPredicate)
		{
		case .ISLT:
			break;
		case .ISLE:
			// We'd have to increment C2 by one, and for that it must not have signed
			// max element, but then it would have been canonicalized to 'slt' before
			// we get here. So we can't do anything useful with 'sle'.
			return null;
		case .ISGT:
			// We want to canonicalize it to 'slt', so we'll need to increment C2,
			// which again means it must not have any signed max elements.
			if (!Match(c2, m_SpecificInt_ICMP(CmpPredicate.INE, APInt.SignedMax(c2.mType.ScalarSizeInBits))))
				return null;
			// Can't do, have signed max element[s].
			c2 = InstCombiner.AddOne(c2);
			fallthrough;
		case .ISGE:
			// Also non-canonical, but here we don't need to change C2,
			// so we don't have any restrictions on C2, so we can just handle it.
			pred1 = SameSignPredicate(.ISLT);
			Swap!(replacementLow, replacementHigh);
		default:
			return null;
		// Unknown predicate.
		}

		// The thresholds of this clamp-like pattern.
		var thresholdLowIncl = ConstantExpr.Neg(c1);
		var thresholdHighExcl = ConstantExpr.Sub(c0, c1);

		if (pred0 == .IUGE)
			Swap!(thresholdLowIncl, thresholdHighExcl);

		// The fold has a precondition 1: C2 s>= ThresholdLow
		let precond1 = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISGE, c2, thresholdLowIncl, ic.DataLayout);
		if ((precond1 == null) || !Match(precond1, m_One()))
			return null;
		// The fold has a precondition 2: C2 s<= ThresholdHigh
		let precond2 = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.ISLE, c2, thresholdHighExcl, ic.DataLayout);
		if ((precond2 == null) || !Match(precond2, m_One()))
			return null;

		// If we are matching from a truncated input, we need to sext the
		// ReplacementLow and ReplacementHigh values. Only do the transform if they
		// are free to extend due to being constants.
		if (x.mType != sel0.mType)
		{
			Constant lowC = null;
			Constant highC = null;
			if (!Match(replacementLow, m_ImmConstant(ref lowC)) || !Match(replacementHigh, m_ImmConstant(ref highC)))
				return null;
			let dl = sel0.DataLayout;
			replacementLow = ConstantFolding.ConstantFoldCastOperand(.SExt, lowC, x.mType, dl);
			replacementHigh = ConstantFolding.ConstantFoldCastOperand(.SExt, highC, x.mType, dl);
		}

		// All good, finally emit the new pattern.
		let shouldReplaceLow = builder.CreateICmpSLT(x, thresholdLowIncl);
		let shouldReplaceHigh = builder.CreateICmpSGE(x, thresholdHighExcl);
		let maybeReplacedLow = builder.CreateSelect(shouldReplaceLow, replacementLow, x);

		// Create the final select. If we looked through a truncate above, we will
		// need to retruncate the result.
		let maybeReplacedHigh = builder.CreateSelect(shouldReplaceHigh, replacementHigh, maybeReplacedLow);
		return builder.CreateTrunc(maybeReplacedHigh, sel0.mType);
	}

	// If we have
	//  %cmp = icmp [canonical predicate] i32 %x, C0
	//  %r = select i1 %cmp, i32 %y, i32 C1
	// Where C0 != C1 and %x may be different from %y, see if the constant that we
	// will have if we flip the strictness of the predicate (i.e. without changing
	// the result) is identical to the C1 in select. If it matches we can change
	// original comparison to one with swapped predicate, reuse the constant,
	// and swap the hands of select.
	static Instruction TryToReuseConstantFromSelectInComparison(Instruction sel, CmpInst cmp, InstCombiner ic)
	{
		SameSignPredicate pred = .();
		Value x = null;
		Constant c0 = null;
		if (!Match(cmp, m_OneUse(m_ICmp(ref pred, m_Value(ref x), m_CombineAnd(m_AnyIntegralConstant(), m_Constant(ref c0))))))
			return null;

		// If comparison predicate is non-relational, we won't be able to do anything.
		if (pred.IsEquality)
			return null;

		// If comparison predicate is non-canonical, then we certainly won't be able
		// to make it canonical; canonicalizeCmpWithConstant() already tried.
		if (!InstCombiner.IsCanonicalPredicate(pred))
			return null;

		// If the [input] type of comparison and select type are different, lets abort
		// for now. We could try to compare constants with trunc/[zs]ext though.
		if (c0.mType != sel.mType)
			return null;

		// ULT with 'add' of a constant is canonical. See foldICmpAddConstant().
		// FIXME: Are there more magic icmp predicate+constant pairs we must avoid?
		//        Or should we just abandon this transform entirely?
		if ((pred == CmpPredicate.IULT) && Match(x, m_Add(m_Value(), m_Constant())))
			return null;

		Value selVal0 = null;
		Value selVal1 = null;
		// We do not care which one is from where.
		Match(sel, m_Select(m_Value(), m_Value(ref selVal0), m_Value(ref selVal1)));
		// At least one of these values we are selecting between must be a constant
		// else we'll never succeed.
		if (!Match(selVal0, m_AnyIntegralConstant()) && !Match(selVal1, m_AnyIntegralConstant()))
			return null;

		// Does this constant C match any of the `select` values?
		bool MatchesSelectValue(Constant c)
		{
			return c.IsElementWiseEqual(selVal0) || c.IsElementWiseEqual(selVal1);
		}

		// If C0 *already* matches true/false value of select, we are done.
		if (MatchesSelectValue(c0))
			return null;

		// Check the constant we'd have with flipped-strictness predicate.
		let flippedStrictness = GetFlippedStrictnessPredicateAndConstant(pred, c0);
		if (!flippedStrictness.HasValue)
			return null;

		// If said constant doesn't match either, then there is no hope,
		if (!MatchesSelectValue(flippedStrictness.Value.1))
			return null;

		// It matched! Lets insert the new comparison just before select.
		let guard = scope InsertPointGuard(ic.mBuilder);
		ic.mBuilder.SetInsertPoint(sel);

		pred = SameSignPredicate(pred.Swapped);
		// Yes, swapped.
		let newCmp = ic.mBuilder.CreateICmp(pred, x, flippedStrictness.Value.1, scope $"{cmp.Name}.inv");
		ic.ReplaceOperand(sel, 0, newCmp);
		sel.SwapOperands(1, 2);
		sel.SwapProfMetadata();

		return sel;
	}

	static Instruction FoldSelectZeroOrOnes(CmpInst cmp, Value tVal, Value fVal, FoldingBuilder builder)
	{
		if (!cmp.HasOneUse)
			return null;

		APInt cmpC = default;
		if (!Match(cmp.GetOperand(1), m_APIntAllowPoison(ref cmpC)))
			return null;

		// (X u< 2) ? -X : -1 --> sext (X != 0)
		var x = cmp.GetOperand(0);
		if ((cmp.mPredicate == .IULT) && cmpC.IsValue(2) && Match(tVal, m_Neg(m_Specific(x))) && Match(fVal, m_AllOnes()))
			return Instruction.CreateCast(.SExt, builder.CreateIsNotNull(x), tVal.mType);

		// (X u> 1) ? -1 : -X --> sext (X != 0)
		if ((cmp.mPredicate == .IUGT) && cmpC.IsValue(1) && Match(fVal, m_Neg(m_Specific(x))) && Match(tVal, m_AllOnes()))
			return Instruction.CreateCast(.SExt, builder.CreateIsNotNull(x), tVal.mType);

		return null;
	}

	static Value FoldSelectInstWithICmpConst(Instruction si, CmpInst ici, FoldingBuilder builder)
	{
		APInt cmpC = default;
		Value v = null;
		SameSignPredicate pred = .();
		if (!Match(ici, m_ICmp(ref pred, m_Value(ref v), m_APInt(ref cmpC))))
			return null;

		// Match clamp away from min/max value as a max/min operation.
		let tVal = si.GetOperand(1);
		let fVal = si.GetOperand(2);
		if ((pred == CmpPredicate.IEQ) && (v == fVal))
		{
			// (V == UMIN) ? UMIN+1 : V --> umax(V, UMIN+1)
			if (cmpC.IsZero && Match(tVal, m_SpecificInt(cmpC + APInt(cmpC.Width, 1))))
				return builder.CreateBinaryIntrinsic(IntrinsicID.Umax, v, tVal);
			// (V == UMAX) ? UMAX-1 : V --> umin(V, UMAX-1)
			if (cmpC.IsAllOnes && Match(tVal, m_SpecificInt(cmpC - APInt(cmpC.Width, 1))))
				return builder.CreateBinaryIntrinsic(IntrinsicID.Umin, v, tVal);
			// (V == SMIN) ? SMIN+1 : V --> smax(V, SMIN+1)
			if (cmpC.IsSignedMin && Match(tVal, m_SpecificInt(cmpC + APInt(cmpC.Width, 1))))
				return builder.CreateBinaryIntrinsic(IntrinsicID.Smax, v, tVal);
			// (V == SMAX) ? SMAX-1 : V --> smin(V, SMAX-1)
			if (cmpC.IsSignedMax && Match(tVal, m_SpecificInt(cmpC - APInt(cmpC.Width, 1))))
				return builder.CreateBinaryIntrinsic(IntrinsicID.Smin, v, tVal);
		}

		// Fold icmp(X) ? f(X) : C to f(X) when f(X) is guaranteed to be equal to C
		// for all X in the exact range of the inverse predicate.
		Instruction op = null;
		APInt c = default;
		CmpPredicate cPred = default;
		if (Match(si, m_Select(m_Specific(ici), m_APInt(ref c), m_Instruction(ref op))))
			cPred = ici.mPredicate;
		else if (Match(si, m_Select(m_Specific(ici), m_Instruction(ref op), m_APInt(ref c))))
			cPred = ici.mPredicate.Inverse;
		else
			return null;

		let invDomCR = ConstantRange.MakeExactICmpRegion(cPred, cmpC);
		APInt opC = default;
		if (Match(op, m_BinOp(m_Specific(v), m_APInt(ref opC))))
		{
			let r = invDomCR.BinaryOp((Opcode)op.mOpcode, ConstantRange(opC));
			if (r == ConstantRange(c))
			{
				op.DropPoisonGeneratingFlags();
				return op;
			}
		}
		{
			let mmi = AsMinMaxIntrinsic(op);
			if ((mmi != null) && (mmi.GetOperand(0) == v) && Match(mmi.GetOperand(1), m_APInt(ref opC)))
			{
				let r = ConstantRange.Intrinsic(mmi.IntrinsicID, scope ConstantRange[](invDomCR, ConstantRange(opC)));
				if (r == ConstantRange(c))
				{
					mmi.DropPoisonGeneratingAnnotations();
					return mmi;
				}
			}
		}

		return null;
	}

	/// `A == MIN_INT ? B != MIN_INT : A < B` --> `A < B`
	/// `A == MAX_INT ? B != MAX_INT : A > B` --> `A > B`
	static Instruction FoldSelectWithExtremeEqCond(Value cmpLHS, Value cmpRHS, Value trueVal, Value falseVal)
	{
		let ty = cmpLHS.mType;

		if (ty.IsPtrOrPtrVector)
			return null;

		SameSignPredicate pred = .();
		Value b = null;

		if (!Match(falseVal, m_c_ICmp(ref pred, m_Specific(cmpLHS), m_Value(ref b))))
			return null;

		Value tValRHS = null;
		if (!Match(trueVal, m_SpecificICmp(SameSignPredicate(.INE), m_Specific(b), m_Value(ref tValRHS))))
			return null;

		APInt c = default;
		int bitWidth = ty.ScalarSizeInBits;

		if (pred.IsLT)
			c = pred.IsSigned ? APInt.SignedMin(bitWidth) : APInt.Zero(bitWidth);
		else if (pred.IsGT)
			c = pred.IsSigned ? APInt.SignedMax(bitWidth) : APInt.AllOnes(bitWidth);
		else
			return null;

		if (!Match(cmpRHS, m_SpecificInt(c)) || !Match(tValRHS, m_SpecificInt(c)))
			return null;

		return CmpInst.Create(pred, cmpLHS, b);
	}

	static Instruction FoldSelectICmpEq(Instruction si, CmpInst ici, InstCombiner ic)
	{
		CmpPredicate pred = ici.mPredicate;
		if (!pred.IsEquality)
			return null;

		var trueVal = si.GetOperand(1);
		var falseVal = si.GetOperand(2);
		let cmpLHS = ici.GetOperand(0);
		let cmpRHS = ici.GetOperand(1);

		if (pred == .INE)
			Swap!(trueVal, falseVal);

		if (let res = FoldSelectWithExtremeEqCond(cmpLHS, cmpRHS, trueVal, falseVal))
			return res;

		return null;
	}

	/// Folds:
	///   %a_sub = call @llvm.usub.sat(x, IntConst1)
	///   %b_sub = call @llvm.usub.sat(y, IntConst2)
	///   %or = or %a_sub, %b_sub
	///   %cmp = icmp eq %or, 0
	///   %sel = select %cmp, 0, MostSignificantBit
	/// into:
	///   %a_sub' = usub.sat(x, IntConst1 - MostSignificantBit)
	///   %b_sub' = usub.sat(y, IntConst2 - MostSignificantBit)
	///   %or = or %a_sub', %b_sub'
	///   %and = and %or, MostSignificantBit
	/// Likewise, for vector arguments as well.
	static Instruction FoldICmpUSubSatWithAndForMostSignificantBitCmp(Instruction si, CmpInst ici, FoldingBuilder builder)
	{
		if (!si.HasOneUse || !ici.HasOneUse)
			return null;
		SameSignPredicate pred = .();
		Value a = null;
		Value b = null;
		APInt constant1 = default;
		APInt constant2 = default;
		if (!Match(si.GetOperand(0),
			m_ICmp(ref pred, m_OneUse(m_Or(m_OneUse(m_Intrinsic(.UsubSat, m_Value(ref a), m_APInt(ref constant1))),
			m_OneUse(m_Intrinsic(.UsubSat, m_Value(ref b), m_APInt(ref constant2))))), m_Zero())))
			return null;

		let trueVal = si.GetOperand(1);
		let falseVal = si.GetOperand(2);
		if ((!((pred == CmpPredicate.IEQ) && (Match(trueVal, m_Zero()) && Match(falseVal, m_SignMask())))) ||
			((pred == CmpPredicate.INE) && (Match(trueVal, m_SignMask()) && Match(falseVal, m_Zero()))))
			return null;

		let ty = a.mType;
		int bw = constant1.Width;
		let mostSignificantBit = APInt.SignedMin(bw);

		// Anything over MSB is negative
		if (!constant1.IsNegative || !constant2.IsNegative)
			return null;

		let adjAP1 = (constant1 - mostSignificantBit) + APInt((constant1 - mostSignificantBit).Width, 1);
		let adjAP2 = (constant2 - mostSignificantBit) + APInt((constant2 - mostSignificantBit).Width, 1);

		let adj1 = ConstantInt.Get(ty, adjAP1);
		let adj2 = ConstantInt.Get(ty, adjAP2);

		let newA = builder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, a, adj1);
		let newB = builder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, b, adj2);
		let or = builder.CreateOr(newA, newB);
		let msbConst = ConstantInt.Get(ty, mostSignificantBit);
		return Instruction.CreateAnd(or, msbConst);
	}

	/// Turn select C, (X + Y), (X - Y) --> (X + (select C, Y, (-Y))).
	/// This is even legal for FP.
	static Instruction FoldAddSubSelect(Instruction si, FoldingBuilder builder)
	{
		let condVal = si.GetOperand(0);
		let trueVal = si.GetOperand(1);
		let falseVal = si.GetOperand(2);
		let ti = trueVal as Instruction;
		let fi = falseVal as Instruction;
		if ((ti == null) || (fi == null) || !ti.HasOneUse || !fi.HasOneUse)
			return null;

		Instruction addOp = null;
		Instruction subOp = null;
		if (((ti.mOpcode == .Sub) && (fi.mOpcode == .Add)) || ((ti.mOpcode == .FSub) && (fi.mOpcode == .FAdd)))
		{
			addOp = fi;
			subOp = ti;
		}
		else if (((fi.mOpcode == .Sub) && (ti.mOpcode == .Add)) || ((fi.mOpcode == .FSub) && (ti.mOpcode == .FAdd)))
		{
			addOp = ti;
			subOp = fi;
		}

		if (addOp != null)
		{
			Value otherAddOp = null;
			if (subOp.GetOperand(0) == addOp.GetOperand(0))
				otherAddOp = addOp.GetOperand(1);
			else if (subOp.GetOperand(0) == addOp.GetOperand(1))
				otherAddOp = addOp.GetOperand(0);

			if (otherAddOp != null)
			{
				// So at this point we know we have (Y -> OtherAddOp):
				//        select C, (add X, Y), (sub X, Z)
				Value negVal = null;
				// Compute -Z
				if (si.mType.IsFPOrFPVector)
				{
					negVal = builder.CreateFNeg(subOp.GetOperand(1));
					if (let negInst = negVal as Instruction)
					{
						var flags = addOp.FastMathFlags;
						flags &= subOp.FastMathFlags;
						negInst.SetFastMathFlags(flags);
					}
				}
				else
					negVal = builder.CreateNeg(subOp.GetOperand(1));

				var newTrueOp = otherAddOp;
				var newFalseOp = negVal;
				if (addOp != ti)
					Swap!(newTrueOp, newFalseOp);
				let newSel = builder.CreateSelect(condVal, newTrueOp, newFalseOp, scope $"{si.Name}.p", si);

				if (si.mType.IsFPOrFPVector)
				{
					let ri = Instruction.CreateFAdd(subOp.GetOperand(0), newSel);

					var flags = addOp.FastMathFlags;
					flags &= subOp.FastMathFlags;
					ri.SetFastMathFlags(flags);
					return ri;
				}
				else
					return Instruction.CreateAdd(subOp.GetOperand(0), newSel);
			}
		}
		return null;
	}

	/// Turn X + Y overflows ? -1 : X + Y -> uadd_sat X, Y
	/// And X - Y overflows ? 0 : X - Y -> usub_sat X, Y
	/// Along with a number of patterns similar to:
	/// X + Y overflows ? (X < 0 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
	/// X - Y overflows ? (X > 0 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
	static Instruction FoldOverflowingAddSubSelect(Instruction si, FoldingBuilder builder)
	{
		let condVal = si.GetOperand(0);
		let trueVal = si.GetOperand(1);
		let falseVal = si.GetOperand(2);

		CallBase ii = null;
		if ((!Match(condVal, m_ExtractValue(m_WithOverflowInst(ref ii)))) || (!Match(falseVal, m_ExtractValue(m_Specific(ii)))))
			return null;

		let x = ii.GetOperand(0);
		let y = ii.GetOperand(1);

		bool IsSignedSaturateLimit(Value limit, bool isAdd)
		{
			let ty = limit.mType;

			SameSignPredicate pred = .();
			Value trueVal = null;
			Value falseVal = null;
			Value op = null;
			APInt c = default;
			if (!Match(limit, m_Select(m_ICmp(ref pred, m_Value(ref op), m_APInt(ref c)), m_Value(ref trueVal), m_Value(ref falseVal))))
				return false;

			bool IsZeroOrOne(APInt c)
			{
				return c.IsZero || c.IsOne;
			}
			bool IsMinMax(Value min, Value max)
			{
				var minVal = APInt.SignedMin(ty.ScalarSizeInBits);
				var maxVal = APInt.SignedMax(ty.ScalarSizeInBits);
				return Match(min, m_SpecificInt(minVal)) && Match(max, m_SpecificInt(maxVal));
			}

			if ((op != x) && (op != y))
				return false;

			if (isAdd)
			{
				// X + Y overflows ? (X <s 0 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (X <s 1 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (Y <s 0 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (Y <s 1 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
				if ((pred == CmpPredicate.ISLT) && IsZeroOrOne(c) && IsMinMax(trueVal, falseVal))
					return true;
				// X + Y overflows ? (X >s 0 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (X >s -1 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (Y >s 0 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
				// X + Y overflows ? (Y >s -1 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
				if ((pred == CmpPredicate.ISGT) && IsZeroOrOne(c + APInt(c.Width, 1)) && IsMinMax(falseVal, trueVal))
					return true;
			}
			else
			{
				// X - Y overflows ? (X <s 0 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
				// X - Y overflows ? (X <s -1 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
				if ((op == x) && (pred == CmpPredicate.ISLT) && IsZeroOrOne(c + APInt(c.Width, 1)) && IsMinMax(trueVal, falseVal))
					return true;
				// X - Y overflows ? (X >s -1 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
				// X - Y overflows ? (X >s -2 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
				if ((op == x) && (pred == CmpPredicate.ISGT) && IsZeroOrOne(c + APInt(c.Width, 2)) && IsMinMax(falseVal, trueVal))
					return true;
				// X - Y overflows ? (Y <s 0 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
				// X - Y overflows ? (Y <s 1 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
				if ((op == y) && (pred == CmpPredicate.ISLT) && IsZeroOrOne(c) && IsMinMax(falseVal, trueVal))
					return true;
				// X - Y overflows ? (Y >s 0 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
				// X - Y overflows ? (Y >s -1 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
				if ((op == y) && (pred == CmpPredicate.ISGT) && IsZeroOrOne(c + APInt(c.Width, 1)) && IsMinMax(trueVal, falseVal))
					return true;
			}

			return false;
		}

		IntrinsicID newIntrinsicID = 0;
		if ((ii.IntrinsicID == .UaddWithOverflow) && Match(trueVal, m_AllOnes()))
		{
			// X + Y overflows ? -1 : X + Y -> uadd_sat X, Y
			newIntrinsicID = IntrinsicID.UaddSat;
		}
		else if ((ii.IntrinsicID == .UsubWithOverflow) && Match(trueVal, m_Zero()))
		{
			// X - Y overflows ? 0 : X - Y -> usub_sat X, Y
			newIntrinsicID = IntrinsicID.UsubSat;
		}
		else if ((ii.IntrinsicID == .SaddWithOverflow) && IsSignedSaturateLimit(trueVal, true))
		{
			// X + Y overflows ? (X <s 0 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (X <s 1 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (X >s 0 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (X >s -1 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (Y <s 0 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (Y <s 1 ? INTMIN : INTMAX) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (Y >s 0 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
			// X + Y overflows ? (Y >s -1 ? INTMAX : INTMIN) : X + Y --> sadd_sat X, Y
			newIntrinsicID = IntrinsicID.SaddSat;
		}
		else if ((ii.IntrinsicID == .SsubWithOverflow) && IsSignedSaturateLimit(trueVal, false))
		{
			// X - Y overflows ? (X <s 0 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (X <s -1 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (X >s -1 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (X >s -2 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (Y <s 0 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (Y <s 1 ? INTMAX : INTMIN) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (Y >s 0 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
			// X - Y overflows ? (Y >s -1 ? INTMIN : INTMAX) : X - Y --> ssub_sat X, Y
			newIntrinsicID = IntrinsicID.SsubSat;
		}
		else
			return null;

		let f = Intrinsic.Get(newIntrinsicID).Declare(si.Module, params scope IRType[](si.mType));
		return CallBase.Create(f, scope Value[](x, y));
	}

	/// Try to transform a vector select with a constant condition vector into a
	/// shuffle for easier combining with other shuffles and insert/extract.
	static Instruction CanonicalizeSelectToShuffle(Instruction si)
	{
		let condVal = si.GetOperand(0);
		Constant condC = null;
		let condValTy = condVal.mType.AsFixedVector;
		if ((condValTy == null) || !Match(condVal, m_Constant(ref condC)))
			return null;

		int numElts = (int)condValTy.NumElements;
		let mask = scope List<int32>();
		mask.Reserve(numElts);
		for (int i = 0; i != numElts; i++)
		{
			let elt = condC.GetAggregateElement(i);
			if (elt == null)
				return null;

			if (elt.IsOneValue)
			{
				// If the select condition element is true, choose from the 1st vector.
				mask.Add((int32)i);
			}
			else if (elt.IsNullValue)
			{
				// If the select condition element is false, choose from the 2nd vector.
				mask.Add((int32)(i + numElts));
			}
			else if (elt is UndefValue)
			{
				// Undef in a select condition (choose one of the operands) does not mean
				// the same thing as undef in a shuffle mask (any value is acceptable), so
				// give up.
				return null;
			}
			else
			{
				// Bail out on a constant expression.
				return null;
			}
		}

		return ShuffleVectorInst.Create(si.GetOperand(1), si.GetOperand(2), mask);
	}

	/// If we have a select of vectors with a scalar condition, try to convert that
	/// to a vector select by splatting the condition. A splat may get folded with
	/// other operations in IR and having all operands of a select be vector types
	/// is likely better for vector codegen.
	static Instruction CanonicalizeScalarSelectOfVecs(Instruction sel, InstCombiner ic)
	{
		let ty = sel.mType.AsVector;
		if (ty == null)
			return null;

		// We can replace a single-use extract with constant index.
		let cond = sel.GetOperand(0);
		if (!Match(cond, m_OneUse(m_ExtractElt(m_Value(), m_ConstantInt()))))
			return null;

		// select (extelt V, Index), T, F --> select (splat V, Index), T, F
		// Splatting the extracted condition reduces code (we could directly create a
		// splat shuffle of the source vector to eliminate the intermediate step).
		return ic.ReplaceOperand(sel, 0, ic.mBuilder.CreateVectorSplat(ty.ElementCount, cond));
	}

	/// Reuse bitcasted operands between a compare and select:
	/// select (cmp (bitcast C), (bitcast D)), (bitcast' C), (bitcast' D) -->
	/// bitcast (select (cmp (bitcast C), (bitcast D)), (bitcast C), (bitcast D))
	static Instruction FoldSelectCmpBitcasts(Instruction sel, FoldingBuilder builder)
	{
		let cond = sel.GetOperand(0);
		let tVal = sel.GetOperand(1);
		let fVal = sel.GetOperand(2);

		SameSignPredicate pred = .();
		Value a = null;
		Value b = null;
		if (!Match(cond, m_Cmp(ref pred, m_Value(ref a), m_Value(ref b))))
			return null;

		// The select condition is a compare instruction. If the select's true/false
		// values are already the same as the compare operands, there's nothing to do.
		if ((tVal == a) || (tVal == b) || (fVal == a) || (fVal == b))
			return null;

		Value c = null;
		Value d = null;
		if ((!Match(a, m_BitCast(m_Value(ref c)))) || (!Match(b, m_BitCast(m_Value(ref d)))))
			return null;

		// select (cmp (bitcast C), (bitcast D)), (bitcast TSrc), (bitcast FSrc)
		Value tSrc = null;
		Value fSrc = null;
		if ((!Match(tVal, m_BitCast(m_Value(ref tSrc)))) || (!Match(fVal, m_BitCast(m_Value(ref fSrc)))))
			return null;

		// If the select true/false values are *different bitcasts* of the same source
		// operands, make the select operands the same as the compare operands and
		// cast the result. This is the canonical select form for min/max.
		Value newSel = null;
		if ((tSrc == c) && (fSrc == d))
		{
			// select (cmp (bitcast C), (bitcast D)), (bitcast' C), (bitcast' D) -->
			// bitcast (select (cmp A, B), A, B)
			newSel = builder.CreateSelect(cond, a, b, "", sel);
		}
		else if ((tSrc == d) && (fSrc == c))
		{
			// select (cmp (bitcast C), (bitcast D)), (bitcast' D), (bitcast' C) -->
			// bitcast (select (cmp A, B), B, A)
			newSel = builder.CreateSelect(cond, b, a, "", sel);
		}
		else
			return null;
		return Instruction.CreateCast(.BitCast, newSel, sel.mType);
	}

	/// Try to eliminate select instructions that test the returned flag of cmpxchg
	/// instructions.
	///
	/// If a select instruction tests the returned flag of a cmpxchg instruction and
	/// selects between the returned value of the cmpxchg instruction its compare
	/// operand, the result of the select will always be equal to its false value.
	/// For example:
	///
	///   %cmpxchg = cmpxchg ptr %ptr, i64 %compare, i64 %new_value seq_cst seq_cst
	///   %val = extractvalue { i64, i1 } %cmpxchg, 0
	///   %success = extractvalue { i64, i1 } %cmpxchg, 1
	///   %sel = select i1 %success, i64 %compare, i64 %val
	///   ret i64 %sel
	///
	/// The returned value of the cmpxchg instruction (%val) is the original value
	/// located at %ptr prior to any update. If the cmpxchg operation succeeds, %val
	/// must have been equal to %compare. Thus, the result of the select is always
	/// equal to %val, and the code can be simplified to:
	///
	///   %cmpxchg = cmpxchg ptr %ptr, i64 %compare, i64 %new_value seq_cst seq_cst
	///   %val = extractvalue { i64, i1 } %cmpxchg, 0
	///   ret i64 %val
	///
	static Value FoldSelectCmpXchg(Instruction si)
	{
		// A helper that determines if V is an extractvalue instruction whose
		// aggregate operand is a cmpxchg instruction and whose single index is equal
		// to I. If such conditions are true, the helper returns the cmpxchg
		// instruction; otherwise, a nullptr is returned.
		MemoryInst IsExtractFromCmpXchg(Value v, int i)
		{
			let extract = AsExtractValueInst(v);
			if (extract == null)
				return null;
			if (extract.mIndices[0] != i)
				return null;
			return AsAtomicCmpXchgInst(extract.GetOperand(0));
		}

		// If the select has a single user, and this user is a select instruction that
		// we can simplify, skip the cmpxchg simplification for now.
		if (si.HasOneUse)
		{
			if (let select = AsSelectInst(si.UserBack))
			{
				if (select.GetOperand(0) == si.GetOperand(0))
				{
					if ((select.GetOperand(2) == si.GetOperand(1)) || (select.GetOperand(1) == si.GetOperand(2)))
						return null;
				}
			}
		}

		// Ensure the select condition is the returned flag of a cmpxchg instruction.
		let cmpXchg = IsExtractFromCmpXchg(si.GetOperand(0), 1);
		if (cmpXchg == null)
			return null;

		// Check the true value case: The true value of the select is the returned
		// value of the same cmpxchg used by the condition, and the false value is the
		// cmpxchg instruction's compare operand.
		if (let x = IsExtractFromCmpXchg(si.GetOperand(1), 0))
		{
			if ((x == cmpXchg) && (x.GetOperand(1) == si.GetOperand(2)))
				return si.GetOperand(2);
		}

		// Check the false value case: The false value of the select is the returned
		// value of the same cmpxchg used by the condition, and the true value is the
		// cmpxchg instruction's compare operand.
		if (let x = IsExtractFromCmpXchg(si.GetOperand(2), 0))
		{
			if ((x == cmpXchg) && (x.GetOperand(1) == si.GetOperand(1)))
				return si.GetOperand(2);
		}

		return null;
	}

	/// Try to reduce a funnel/rotate pattern that includes a compare and select
	/// into a funnel shift intrinsic. Example:
	/// rotl32(a, b) --> (b == 0 ? a : ((a >> (32 - b)) | (a << b)))
	///              --> call llvm.fshl.i32(a, a, b)
	/// fshl32(a, b, c) --> (c == 0 ? a : ((b >> (32 - c)) | (a << c)))
	///                 --> call llvm.fshl.i32(a, b, c)
	/// fshr32(a, b, c) --> (c == 0 ? b : ((a >> (32 - c)) | (b << c)))
	///                 --> call llvm.fshr.i32(a, b, c)
	static Instruction FoldSelectFunnelShift(Instruction sel, FoldingBuilder builder)
	{
		// This must be a power-of-2 type for a bitmasking transform to be valid.
		int width = sel.mType.ScalarSizeInBits;
		if (!MathExtras.IsPowerOf2((uint64)width))
			return null;

		Instruction or0 = null;
		Instruction or1 = null;
		if (!Match(sel.GetOperand(2), m_OneUse(m_Or(m_BinOp(ref or0), m_BinOp(ref or1)))))
			return null;

		Value sv0 = null;
		Value sv1 = null;
		Value sa0 = null;
		Value sa1 = null;
		if ((!Match(or0, m_OneUse(m_LogicalShift(m_Value(ref sv0), m_ZExtOrSelf(m_Value(ref sa0)))))) ||
			(!Match(or1, m_OneUse(m_LogicalShift(m_Value(ref sv1), m_ZExtOrSelf(m_Value(ref sa1)))))) || (or0.mOpcode == or1.mOpcode))
			return null;

		// Canonicalize to or(shl(SV0, SA0), lshr(SV1, SA1)).
		if (or0.mOpcode == .LShr)
		{
			Swap!(or0, or1);
			Swap!(sv0, sv1);
			Swap!(sa0, sa1);
		}

		// Check the shift amounts to see if they are an opposite pair.
		Value shAmt = null;
		if (Match(sa1, m_OneUse(m_Sub(m_SpecificInt((uint64)width), m_Specific(sa0)))))
			shAmt = sa0;
		else if (Match(sa0, m_OneUse(m_Sub(m_SpecificInt((uint64)width), m_Specific(sa1)))))
			shAmt = sa1;
		else
			return null;

		// We should now have this pattern:
		// select ?, TVal, (or (shl SV0, SA0), (lshr SV1, SA1))
		// The false value of the select must be a funnel-shift of the true value:
		// IsFShl -> TVal must be SV0 else TVal must be SV1.
		bool isFshl = shAmt == sa0;
		let tVal = sel.GetOperand(1);
		if ((isFshl && (tVal != sv0)) || (!isFshl && (tVal != sv1)))
			return null;

		// Finally, see if the select is filtering out a shift-by-zero.
		let cond = sel.GetOperand(0);
		if (!Match(cond, m_OneUse(m_SpecificICmp(SameSignPredicate(.IEQ), m_Specific(shAmt), m_ZeroInt()))))
			return null;

		// If this is not a rotate then the select was blocking poison from the
		// 'shift-by-zero' non-TVal, but a funnel shift won't - so freeze it.
		if (sv0 != sv1)
		{
			if (isFshl && !IsGuaranteedNotToBePoison(sv1))
				sv1 = builder.CreateFreeze(sv1);
			else if (!isFshl && !IsGuaranteedNotToBePoison(sv0))
				sv0 = builder.CreateFreeze(sv0);
		}

		// This is a funnel/rotate that avoids shift-by-bitwidth UB in a suboptimal way.
		// Convert to funnel shift intrinsic.
		IntrinsicID iid = (isFshl ? IntrinsicID.Fshl : IntrinsicID.Fshr);
		let f = Intrinsic.Get(iid).Declare(sel.Module, params scope IRType[](sel.mType));
		shAmt = builder.CreateZExt(shAmt, sel.mType);
		return CallBase.Create(f, scope Value[](sv0, sv1, shAmt));
	}

	static Instruction FoldSelectToCopysign(Instruction sel, FoldingBuilder builder)
	{
		let cond = sel.GetOperand(0);
		let tVal = sel.GetOperand(1);
		let fVal = sel.GetOperand(2);
		let selType = sel.mType;

		// Match select ?, TC, FC where the constants are equal but negated.
		// TODO: Generalize to handle a negated variable operand?
		APFloat tc = default;
		APFloat fc = default;
		if (!Match(tVal, m_APFloatAllowPoison(ref tc)) || !Match(fVal, m_APFloatAllowPoison(ref fc)) || (!(tc.Abs() == fc.Abs())))
			return null;

		Value x = null;
		APInt c = default;
		bool isTrueIfSignSet = false;
		SameSignPredicate pred = .();
		if ((!Match(cond, m_OneUse(m_ICmp(ref pred, m_ElementWiseBitCast(m_Value(ref x)), m_APInt(ref c))))) ||
			!IsSignBitCheck(pred, c, ref isTrueIfSignSet) || (x.mType != selType))
			return null;

		// If needed, negate the value that will be the sign argument of the copysign:
		// (bitcast X) <  0 ? -TC :  TC --> copysign(TC,  X)
		// (bitcast X) <  0 ?  TC : -TC --> copysign(TC, -X)
		// (bitcast X) >= 0 ? -TC :  TC --> copysign(TC, -X)
		// (bitcast X) >= 0 ?  TC : -TC --> copysign(TC,  X)
		// Note: FMF from the select can not be propagated to the new instructions.
		if (isTrueIfSignSet != tc.IsNegative)
			x = builder.CreateFNeg(x);

		// Canonicalize the magnitude argument as the positive constant since we do
		// not care about its sign.
		let magArg = ConstantFP.Get(selType, tc.Abs());
		let f = Intrinsic.Get(IntrinsicID.Copysign).Declare(sel.Module, params scope IRType[](sel.mType));
		return CallBase.Create(f, scope Value[](magArg, x));
	}

	static Instruction FoldSelectToPhiImpl(Instruction sel, BasicBlock bb, DominatorTree dt, FoldingBuilder builder)
	{
		// Find the block's immediate dominator that ends with a conditional branch
		// that matches select's condition (maybe inverted).
		let iDomNode = dt.GetNode(bb)?.mIDom;
		if (iDomNode == null)
			return null;
		let iDom = iDomNode.mBlock;

		var cond = sel.GetOperand(0);
		Value ifTrue = null;
		Value ifFalse = null;
		BasicBlock trueSucc = null;
		BasicBlock falseSucc = null;
		if (Match(iDom.Terminator, m_Br(m_Specific(cond), m_BasicBlock(ref trueSucc), m_BasicBlock(ref falseSucc))))
		{
			ifTrue = sel.GetOperand(1);
			ifFalse = sel.GetOperand(2);
		}
		else if (Match(iDom.Terminator, m_Br(m_Not(m_Specific(cond)), m_BasicBlock(ref trueSucc), m_BasicBlock(ref falseSucc))))
		{
			ifTrue = sel.GetOperand(2);
			ifFalse = sel.GetOperand(1);
		}
		else
			return null;

		// Make sure the branches are actually different.
		if (trueSucc == falseSucc)
			return null;

		// We want to replace select %cond, %a, %b with a phi that takes value %a
		// for all incoming edges that are dominated by condition `%cond == true`,
		// and value %b for edges dominated by condition `%cond == false`. If %a
		// or %b are also phis from the same basic block, we can go further and take
		// their incoming values from the corresponding blocks.
		let trueEdge = BasicBlockEdge(iDom, trueSucc);
		let falseEdge = BasicBlockEdge(iDom, falseSucc);
		let inputs = scope Dictionary<BasicBlock, Value>();
		let preds = bb.GetPredecessors(.. scope .());
		for (let pred in preds)
		{
			// Check implication.
			let incoming = BasicBlockEdge(pred, bb);
			if (dt.Dominates(trueEdge, incoming))
				inputs[pred] = ifTrue.DoPHITranslation(bb, pred);
			else if (dt.Dominates(falseEdge, incoming))
				inputs[pred] = ifFalse.DoPHITranslation(bb, pred);
			else
				return null;
			// Check availability.
			if (let insn = inputs[pred] as Instruction)
			{
				if (!dt.Dominates(insn, pred.Terminator))
					return null;
			}
		}

		builder.SetInsertPoint(bb, bb.Begin);
		let pn = builder.CreatePHI(sel.mType, inputs.Count);
		for (let pred in preds)
			pn.AddIncoming(inputs[pred], pred);
		pn.TakeName(sel);
		return pn;
	}

	static Instruction FoldSelectToPhi(Instruction sel, DominatorTree dt, FoldingBuilder builder)
	{
		// Try to replace this select with Phi in one of these blocks.
		let candidateBlocks = scope SetVector<BasicBlock>();
		candidateBlocks.Add(sel.mParent);
		for (let v in sel.Operands)
		{
			if (let inst = v as Instruction)
				candidateBlocks.Add(inst.mParent);
		}

		for (let bb in candidateBlocks)
		{
			if (let pn = FoldSelectToPhiImpl(sel, bb, dt, builder))
				return pn;
		}
		return null;
	}

	/// Tries to reduce a pattern that arises when calculating the remainder of the
	/// Euclidean division. When the divisor is a power of two and is guaranteed not
	/// to be negative, a signed remainder can be folded with a bitwise and.
	///
	/// (x % n) < 0 ? (x % n) + n : (x % n)
	///    -> x & (n - 1)
	static Instruction FoldSelectWithSRem(Instruction si, InstCombiner ic, FoldingBuilder builder)
	{
		let condVal = si.GetOperand(0);
		var trueVal = si.GetOperand(1);
		var falseVal = si.GetOperand(2);

		SameSignPredicate pred = .();
		Value op = null;
		Value remRes = null;
		Value remainder = null;
		APInt c = default;
		bool trueIfSigned = false;

		if (!(Match(condVal, m_ICmp(ref pred, m_Value(ref remRes), m_APInt(ref c))) && IsSignBitCheck(pred, c, ref trueIfSigned)))
			return null;

		// If the sign bit is not set, we have a SGE/SGT comparison, and the operands
		// of the select are inverted.
		if (!trueIfSigned)
			Swap!(trueVal, falseVal);

		Instruction FoldToBitwiseAnd(Value remainder)
		{
			let add = builder.CreateAdd(remainder, Constant.AllOnesValue(remRes.mType));
			return Instruction.CreateAnd(op, add);
		}

		// Match the general case:
		// %rem = srem i32 %x, %n
		// %cnd = icmp slt i32 %rem, 0
		// %add = add i32 %rem, %n
		// %sel = select i1 %cnd, i32 %add, i32 %rem
		if (Match(trueVal, m_c_Add(m_Specific(remRes), m_Value(ref remainder))) && Match(remRes, m_SRem(m_Value(ref op), m_Specific(remainder))) &&
			ic.IsKnownToBeAPowerOfTwo(remainder, true) && (falseVal == remRes))
			return FoldToBitwiseAnd(remainder);

		// Match the case where the one arm has been replaced by constant 1:
		// %rem = srem i32 %n, 2
		// %cnd = icmp slt i32 %rem, 0
		// %sel = select i1 %cnd, i32 1, i32 %rem
		if (Match(trueVal, m_One()) && Match(remRes, m_SRem(m_Value(ref op), m_SpecificInt(2))) && (falseVal == remRes))
			return FoldToBitwiseAnd(ConstantInt.Get(remRes.mType, 2));

		return null;
	}

	/// Given that CondVal is known to be CondIsTrue, try to simplify SI.
	static Value SimplifyNestedSelectsUsingImpliedCond(Instruction si, Value condVal, bool condIsTrue, DataLayout dl)
	{
		let innerCondVal = si.GetOperand(0);
		let innerTrueVal = si.GetOperand(1);
		let innerFalseVal = si.GetOperand(2);
		if (let implied = IsImpliedCondition(condVal, innerCondVal, dl, condIsTrue))
			return implied ? innerTrueVal : innerFalseVal;
		return null;
	}

	// Canonicalize select with fcmp to fabs(). -0.0 makes this tricky. We need
	// fast-math-flags (nsz) or fsub with +0.0 (not fneg) for this to work.
	static Instruction FoldSelectWithFCmpToFabs(Instruction si, InstCombiner ic)
	{
		var si;
		let condVal = si.GetOperand(0);

		bool changedFMF = false;
		for (let swap in bool[?](false, true))
		{
			var trueVal = si.GetOperand(1);
			var x = si.GetOperand(2);
			SameSignPredicate pred = .();

			if (swap)
				Swap!(trueVal, x);

			if (!Match(condVal, m_FCmp(ref pred, m_Specific(x), m_AnyZeroFP())))
				continue;

			// fold (X <= +/-0.0) ? (0.0 - X) : X to fabs(X), when 'Swap' is false
			// fold (X >  +/-0.0) ? X : (0.0 - X) to fabs(X), when 'Swap' is true
			// Note: We require "nnan" for this fold because fcmp ignores the signbit
			//       of NAN, but IEEE-754 specifies the signbit of NAN values with
			//       fneg/fabs operations.
			if (Match(trueVal, m_FSub(m_PosZeroFP(), m_Specific(x))) &&
				(((User)condVal).HasNoNaNs || si.HasNoNaNs || (si.HasOneUse && CanIgnoreSignBitOfNaN(si.mUseList)) ||
				IsKnownNeverNaN(x, ic.SimplifyQuery.GetWithInstruction((Instruction)condVal))))
			{
				if (!swap && ((pred == CmpPredicate.OLE) || (pred == CmpPredicate.ULE)))
				{
					let fabs = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, si);
					return ic.ReplaceInstUsesWith(si, fabs);
				}
				if (swap && ((pred == CmpPredicate.OGT) || (pred == CmpPredicate.UGT)))
				{
					let fabs = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, si);
					return ic.ReplaceInstUsesWith(si, fabs);
				}
			}

			if (!Match(trueVal, m_FNeg(m_Specific(x))))
				return null;

			// Forward-propagate nnan and ninf from the fcmp to the select.
			// If all inputs are not those values, then the select is not either.
			// Note: nsz is defined differently, so it may not be correct to propagate.
			let fmf = ((User)condVal).FastMathFlags;
			if (fmf.NoNaNs && !si.HasNoNaNs)
			{
				si.SetHasNoNaNs(true);
				changedFMF = true;
			}
			if (fmf.NoInfs && !si.HasNoInfs)
			{
				si.SetHasNoInfs(true);
				changedFMF = true;
			}
			// Forward-propagate nnan from the fneg to the select.
			// The nnan flag can be propagated iff fneg is selected when X is NaN.
			if (!si.HasNoNaNs && ((User)trueVal).HasNoNaNs && (swap ? pred.IsOrdered : pred.IsUnordered))
			{
				si.SetHasNoNaNs(true);
				changedFMF = true;
			}

			// With nsz, when 'Swap' is false:
			// fold (X < +/-0.0) ? -X : X or (X <= +/-0.0) ? -X : X to fabs(X)
			// fold (X > +/-0.0) ? -X : X or (X >= +/-0.0) ? -X : X to -fabs(x)
			// when 'Swap' is true:
			// fold (X > +/-0.0) ? X : -X or (X >= +/-0.0) ? X : -X to fabs(X)
			// fold (X < +/-0.0) ? X : -X or (X <= +/-0.0) ? X : -X to -fabs(X)
			//
			// Note: We require "nnan" for this fold because fcmp ignores the signbit
			//       of NAN, but IEEE-754 specifies the signbit of NAN values with
			//       fneg/fabs operations.
			if (!si.HasNoSignedZeros && (!si.HasOneUse || !CanIgnoreSignBitOfZero(si.mUseList)))
				return null;
			if (!si.HasNoNaNs && (!si.HasOneUse || !CanIgnoreSignBitOfNaN(si.mUseList)))
				return null;

			if (swap)
				pred = SameSignPredicate(pred.Swapped);

			bool isLTOrLE = (pred == CmpPredicate.OLT) || (pred == CmpPredicate.OLE) || (pred == CmpPredicate.ULT) || (pred == CmpPredicate.ULE);
			bool isGTOrGE = (pred == CmpPredicate.OGT) || (pred == CmpPredicate.OGE) || (pred == CmpPredicate.UGT) || (pred == CmpPredicate.UGE);

			if (isLTOrLE)
			{
				let fabs = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, si);
				return ic.ReplaceInstUsesWith(si, fabs);
			}
			if (isGTOrGE)
			{
				let fabs = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, si);
				let newFNeg = Instruction.CreateFNeg(fabs);
				newFNeg.SetFastMathFlags(si.FastMathFlags);
				return newFNeg;
			}
		}

		// Match select with (icmp slt (bitcast X to int), 0)
		//                or (icmp sgt (bitcast X to int), -1)
		for (let swap in bool[?](false, true))
		{
			var trueVal = si.GetOperand(1);
			var x = si.GetOperand(2);

			if (swap)
				Swap!(trueVal, x);

			SameSignPredicate pred = .();
			APInt c = default;
			bool trueIfSigned = false;
			if ((!Match(condVal, m_ICmp(ref pred, m_ElementWiseBitCast(m_Specific(x)), m_APInt(ref c)))) ||
				!IsSignBitCheck(pred, c, ref trueIfSigned))
				continue;
			if (!Match(trueVal, m_FNeg(m_Specific(x))))
				return null;
			if ((swap == trueIfSigned) && !condVal.HasOneUse && !trueVal.HasOneUse)
				return null;

			// Fold (IsNeg ? -X : X) or (!IsNeg ? X : -X) to fabs(X)
			// Fold (IsNeg ? X : -X) or (!IsNeg ? -X : X) to -fabs(X)
			let fabs = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, si);
			if (swap != trueIfSigned)
				return ic.ReplaceInstUsesWith(si, fabs);
			return Instruction.CreateFNegFMF(fabs, si);
		}

		return changedFMF ? si : null;
	}

	// Match the following IR pattern:
	//   %x.lowbits = and i8 %x, %lowbitmask
	//   %x.lowbits.are.zero = icmp eq i8 %x.lowbits, 0
	//   %x.biased = add i8 %x, %bias
	//   %x.biased.highbits = and i8 %x.biased, %highbitmask
	//   %x.roundedup = select i1 %x.lowbits.are.zero, i8 %x, i8 %x.biased.highbits
	// Define:
	//   %alignment = add i8 %lowbitmask, 1
	// Iff 1. an %alignment is a power-of-two (aka, %lowbitmask is a low bit mask)
	// and 2. %bias is equal to either %lowbitmask or %alignment,
	// and 3. %highbitmask is equal to ~%lowbitmask (aka, to -%alignment)
	// then this pattern can be transformed into:
	//   %x.offset = add i8 %x, %lowbitmask
	//   %x.roundedup = and i8 %x.offset, %highbitmask
	static Value FoldRoundUpIntegerWithPow2Alignment(Instruction si, FoldingBuilder builder)
	{
		let cond = si.GetOperand(0);
		var x = si.GetOperand(1);
		var xBiasedHighBits = si.GetOperand(2);

		SameSignPredicate pred = .();
		Value xLowBits = null;
		if ((!Match(cond, m_ICmp(ref pred, m_Value(ref xLowBits), m_ZeroInt()))) || !pred.IsEquality)
			return null;

		if (pred == CmpPredicate.INE)
			Swap!(x, xBiasedHighBits);

		// FIXME: we could support non non-splats here.
		APInt lowBitMaskCst = default;
		if (!Match(xLowBits, m_And(m_Specific(x), m_APIntAllowPoison(ref lowBitMaskCst))))
			return null;

		// Match even if the AND and ADD are swapped.
		APInt biasCst = default;
		APInt highBitMaskCst = default;
		if ((!Match(xBiasedHighBits, m_And(m_Add(m_Specific(x), m_APIntAllowPoison(ref biasCst)), m_APIntAllowPoison(ref highBitMaskCst)))) &&
			(!Match(xBiasedHighBits, m_Add(m_And(m_Specific(x), m_APIntAllowPoison(ref highBitMaskCst)), m_APIntAllowPoison(ref biasCst)))))
			return null;

		if (!lowBitMaskCst.IsMask)
			return null;

		let invertedLowBitMaskCst = ~lowBitMaskCst;
		if (invertedLowBitMaskCst != highBitMaskCst)
			return null;

		let alignmentCst = lowBitMaskCst + APInt(lowBitMaskCst.Width, 1);

		if ((biasCst != alignmentCst) && (biasCst != lowBitMaskCst))
			return null;

		if (!xBiasedHighBits.HasOneUse)
		{
			// We can't directly return XBiasedHighBits if it is more poisonous.
			if ((biasCst == lowBitMaskCst) && ImpliesPoison(xBiasedHighBits, x))
				return xBiasedHighBits;
			return null;
		}

		// FIXME: could we preserve undef's here?
		let ty = x.mType;
		let xOffset = builder.CreateAdd(x, ConstantInt.Get(ty, lowBitMaskCst), scope $"{x.Name}.biased");
		let r = builder.CreateAnd(xOffset, ConstantInt.Get(ty, highBitMaskCst));
		r.TakeName(si);
		return r;
	}

	struct DecomposedSelect
	{
		public Value mCond = null;
		public Value mTrueVal = null;
		public Value mFalseVal = null;
	}

	// namespace
	/// Folds patterns like:
	///   select c2 (select c1 a b) (select c1 b a)
	/// into:
	///   select (xor c1 c2) b a
	static Instruction FoldSelectOfSymmetricSelect(Instruction outerSelVal, FoldingBuilder builder)
	{
		Value outerCond = null;
		Value innerCond = null;
		Value innerTrueVal = null;
		Value innerFalseVal = null;
		if (!Match(outerSelVal,
			m_Select(m_Value(ref outerCond), m_OneUse(m_Select(m_Value(ref innerCond), m_Value(ref innerTrueVal), m_Value(ref innerFalseVal))),
			m_OneUse(m_Select(m_Deferred(ref innerCond), m_Deferred(ref innerFalseVal), m_Deferred(ref innerTrueVal))))))
			return null;

		if (outerCond.mType != innerCond.mType)
			return null;

		let xor = builder.CreateXor(innerCond, outerCond);
		return Instruction.CreateSelect(xor, innerFalseVal, innerTrueVal);
	}

	/// Look for patterns like
	///   %outer.cond = select i1 %inner.cond, i1 %alt.cond, i1 false
	///   %inner.sel = select i1 %inner.cond, i8 %inner.sel.t, i8 %inner.sel.f
	///   %outer.sel = select i1 %outer.cond, i8 %outer.sel.t, i8 %inner.sel
	/// and rewrite it as
	///   %inner.sel = select i1 %cond.alternative, i8 %sel.outer.t, i8 %sel.inner.t
	///   %sel.outer = select i1 %cond.inner, i8 %inner.sel, i8 %sel.inner.f
	static Instruction FoldNestedSelects(Instruction outerSelVal, FoldingBuilder builder)
	{
		// We must start with a `select`.
		DecomposedSelect outerSel = .();
		Match(outerSelVal, m_Select(m_Value(ref outerSel.mCond), m_Value(ref outerSel.mTrueVal), m_Value(ref outerSel.mFalseVal)));

		// Canonicalize inversion of the outermost `select`'s condition.
		if (Match(outerSel.mCond, m_Not(m_Value(ref outerSel.mCond))))
			Swap!(outerSel.mTrueVal, outerSel.mFalseVal);

		// The condition of the outermost select must be an `and`/`or`.
		if (!Match(outerSel.mCond, m_c_LogicalOp(m_Value(), m_Value())))
			return null;

		// Depending on the logical op, inner select might be in different hand.
		bool isAndVariant = Match(outerSel.mCond, m_LogicalAnd());
		let innerSelVal = isAndVariant ? outerSel.mFalseVal : outerSel.mTrueVal;

		// Profitability check - avoid increasing instruction count.
		if (!outerSelVal.GetOperand(0).HasOneUse && !innerSelVal.HasOneUse)
			return null;

		// The appropriate hand of the outermost `select` must be a select itself.
		DecomposedSelect innerSel = .();
		if (!Match(innerSelVal, m_Select(m_Value(ref innerSel.mCond), m_Value(ref innerSel.mTrueVal), m_Value(ref innerSel.mFalseVal))))
			return null;

		// Canonicalize inversion of the innermost `select`'s condition.
		if (Match(innerSel.mCond, m_Not(m_Value(ref innerSel.mCond))))
			Swap!(innerSel.mTrueVal, innerSel.mFalseVal);

		Value altCond = null;
		bool MatchOuterCond<T>(T innerCond) where T : IPattern
		{
			// An unsimplified select condition can match both LogicalAnd and LogicalOr
			// (select true, true, false). Since below we assume that LogicalAnd implies
			// InnerSel match the FVal and vice versa for LogicalOr, we can't match the
			// alternative pattern here.
			return isAndVariant ? Match(outerSel.mCond, m_c_LogicalAnd(innerCond, m_Value(ref altCond))) :
				Match(outerSel.mCond, m_c_LogicalOr(innerCond, m_Value(ref altCond)));
		}

		// Finally, match the condition that was driving the outermost `select`,
		// it should be a logical operation between the condition that was driving
		// the innermost `select` (after accounting for the possible inversions
		// of the condition), and some other condition.
		if (MatchOuterCond(m_Specific(innerSel.mCond)))
		{
			// Done!
		}
		else
		{
			Value notInnerCond = null;
			if (MatchOuterCond(m_CombineAnd(m_Not(m_Specific(innerSel.mCond)), m_Value(ref notInnerCond))))
			{
				// Done!
				Swap!(innerSel.mTrueVal, innerSel.mFalseVal);
				innerSel.mCond = notInnerCond;
			}
			else
			{
				// Not the pattern we were looking for.
				return null;
			}
		}

		let selInner = builder.CreateSelect(altCond, isAndVariant ? outerSel.mTrueVal : innerSel.mFalseVal, isAndVariant ? innerSel.mTrueVal :
			outerSel.mFalseVal);
		selInner.TakeName(innerSelVal);
		return Instruction.CreateSelect(innerSel.mCond, isAndVariant ? selInner : innerSel.mTrueVal, (!isAndVariant) ? selInner : innerSel.mFalseVal);
	}

	/// Return true if V is poison or Expected given that ValAssumedPoison is
	/// already poison. For example, if ValAssumedPoison is `icmp samesign X, 10`
	/// and V is `icmp ne X, 5`, impliesPoisonOrCond returns true.
	static bool ImpliesPoisonOrCond(Value valAssumedPoison, Value v, bool expected)
	{
		if (ImpliesPoison(valAssumedPoison, v))
			return true;

		// Handle the case that ValAssumedPoison is `icmp samesign pred X, C1` and V
		// is `icmp pred X, C2`, where C1 is well-defined.
		if (let iCmp = AsICmpInst(valAssumedPoison))
		{
			var lhs = iCmp.GetOperand(0);
			APInt rhsc1 = default;
			APInt rhsc2 = default;
			SameSignPredicate pred = .();
			if (iCmp.HasSameSign && Match(iCmp.GetOperand(1), m_APIntForbidPoison(ref rhsc1)) &&
				Match(v, m_ICmp(ref pred, m_Specific(lhs), m_APIntAllowPoison(ref rhsc2))))
			{
				int bitWidth = rhsc1.Width;
				let crx = (!rhsc1.IsNegative) ? ConstantRange(APInt.SignedMin(bitWidth), APInt.Zero(bitWidth)) :
					ConstantRange(APInt.Zero(bitWidth), APInt.SignedMin(bitWidth));
				return crx.Icmp(expected ? pred : pred.Inverse, ConstantRange(rhsc2));
			}
		}

		return false;
	}

	// Return true if we can safely remove the select instruction for std::bit_ceil
	// pattern.
	static bool IsSafeToRemoveBitCeilSelect(CmpPredicate pred, Value cond0, APInt cond1, Value ctlzOp, int bitWidth, ref bool shouldDropNoWrap)
	{
		// The challenge in recognizing std::bit_ceil(X) is that the operand is used
		// for the CTLZ proper and select condition, each possibly with some
		// operation like add and sub.
		//
		// Our aim is to make sure that -ctlz & (BitWidth - 1) == 0 even when the
		// select instruction would select 1, which allows us to get rid of the select
		// instruction.
		//
		// To see if we can do so, we do some symbolic execution with ConstantRange.
		// Specifically, we compute the range of values that Cond0 could take when
		// Cond == false.  Then we successively transform the range until we obtain
		// the range of values that CtlzOp could take.
		//
		// Conceptually, we follow the def-use chain backward from Cond0 while
		// transforming the range for Cond0 until we meet the common ancestor of Cond0
		// and CtlzOp.  Then we follow the def-use chain forward until we obtain the
		// range for CtlzOp.  That said, we only follow at most one ancestor from
		// Cond0.  Likewise, we only follow at most one ancestor from CtrlOp.
		var cr = ConstantRange.MakeExactICmpRegion(pred.Inverse, cond1);

		shouldDropNoWrap = false;

		// Match the operation that's used to compute CtlzOp from CommonAncestor.  If
		// CtlzOp == CommonAncestor, return true as no operation is needed.  If a
		// match is found, execute the operation on CR, update CR, and return true.
		// Otherwise, return false.
		bool MatchForward(Value commonAncestor)
		{
			APInt c = default;
			if (ctlzOp == commonAncestor)
				return true;
			if (Match(ctlzOp, m_Add(m_Specific(commonAncestor), m_APInt(ref c))))
			{
				shouldDropNoWrap = true;
				cr = cr.Add(ConstantRange(c));
				return true;
			}
			if (Match(ctlzOp, m_Sub(m_APInt(ref c), m_Specific(commonAncestor))))
			{
				shouldDropNoWrap = true;
				cr = ConstantRange(c).Sub(cr);
				return true;
			}
			if (Match(ctlzOp, m_Not(m_Specific(commonAncestor))))
			{
				cr = cr.BinaryNot();
				return true;
			}
			return false;
		}

		APInt c = default;
		Value commonAncestor = null;
		if (MatchForward(cond0))
		{
			// Cond0 is either CtlzOp or CtlzOp's parent.  CR has been updated.
		}
		else if (Match(cond0, m_Add(m_Value(ref commonAncestor), m_APInt(ref c))))
		{
			cr = cr.Sub(ConstantRange(c));
			if (!MatchForward(commonAncestor))
				return false;
			// Cond0's parent is either CtlzOp or CtlzOp's parent.  CR has been updated.
		}
		else
			return false;

		// Return true if all the values in the range are either 0 or negative (if
		// treated as signed).  We do so by evaluating:
		//
		//   CR - 1 u>= (1 << BitWidth) - 1.
		let intMax = APInt.SignedMin(bitWidth) - APInt(APInt.SignedMin(bitWidth).Width, 1);
		cr = cr.Sub(ConstantRange(APInt(bitWidth, 1)));
		return cr.Icmp(.IUGE, ConstantRange(intMax));
	}

	// Transform the std::bit_ceil(X) pattern like:
	//
	//   %dec = add i32 %x, -1
	//   %ctlz = tail call i32 @llvm.ctlz.i32(i32 %dec, i1 false)
	//   %sub = sub i32 32, %ctlz
	//   %shl = shl i32 1, %sub
	//   %ugt = icmp ugt i32 %x, 1
	//   %sel = select i1 %ugt, i32 %shl, i32 1
	//
	// into:
	//
	//   %dec = add i32 %x, -1
	//   %ctlz = tail call i32 @llvm.ctlz.i32(i32 %dec, i1 false)
	//   %neg = sub i32 0, %ctlz
	//   %masked = and i32 %ctlz, 31
	//   %shl = shl i32 1, %sub
	//
	// Note that the select is optimized away while the shift count is masked with
	// 31.  We handle some variations of the input operand like std::bit_ceil(X +
	// 1).
	static Instruction FoldBitCeil(Instruction si, FoldingBuilder builder, InstCombiner ic)
	{
		let selType = si.mType;
		int bitWidth = selType.ScalarSizeInBits;
		if (!MathExtras.IsPowerOf2((uint64)bitWidth))
			return null;

		var falseVal = si.GetOperand(2);
		var trueVal = si.GetOperand(1);
		SameSignPredicate pred = .();
		APInt cond1 = default;
		Value cond0 = null;
		Value ctlz = null;
		Value ctlzOp = null;
		if (!Match(si.GetOperand(0), m_ICmp(ref pred, m_Value(ref cond0), m_APInt(ref cond1))))
			return null;

		if (Match(trueVal, m_One()))
		{
			Swap!(falseVal, trueVal);
			pred = SameSignPredicate(pred.Inverse);
		}

		bool shouldDropNoWrap = false;

		if (!Match(falseVal, m_One()) ||
			(!Match(trueVal, m_OneUse(m_Shl(m_One(), m_OneUse(m_Sub(m_SpecificInt((uint64)bitWidth), m_Value(ref ctlz))))))) ||
			(!Match(ctlz, m_Intrinsic(.Ctlz, m_Value(ref ctlzOp), m_Value()))) ||
			!IsSafeToRemoveBitCeilSelect(pred, cond0, cond1, ctlzOp, bitWidth, ref shouldDropNoWrap))
			return null;

		if (shouldDropNoWrap)
		{
			((Instruction)ctlzOp).SetHasNoUnsignedWrap(false);
			((Instruction)ctlzOp).SetHasNoSignedWrap(false);
		}

		// Build 1 << (-CTLZ & (BitWidth-1)).  The negation likely corresponds to a
		// single hardware instruction as opposed to BitWidth - CTLZ, where BitWidth
		// is an integer constant.  Masking with BitWidth-1 comes free on some
		// hardware as part of the shift instruction.
		// Drop range attributes and re-infer them in the next iteration.
		((Instruction)ctlz).DropPoisonGeneratingAnnotations();
		// Set is_zero_poison to false and re-infer them in the next iteration.
		((Instruction)ctlz).SetOperand(1, builder.mContext.GetBool(false));
		ic.AddToWorklist((Instruction)ctlz);
		let neg = builder.CreateNeg(ctlz);
		let masked = builder.CreateAnd(neg, ConstantInt.Get(selType, (uint64)(bitWidth - 1)));
		return Instruction.CreateBinary(.Shl, ConstantInt.Get(selType, 1), masked);
	}

	static bool MatchFMulByZeroIfResultEqZero(InstCombiner ic, Value cmp0, Value cmp1, Value trueVal, Value falseVal, Instruction ctxI,
		bool selectIsNSZ)
	{
		Value mulRHS = null;
		if (Match(cmp1, m_PosZeroFP()) && Match(trueVal, m_c_FMul(m_Specific(cmp0), m_Value(ref mulRHS))))
		{
			var fmf = ((User)trueVal).FastMathFlags;
			// nsz must be on the select, it must be ignored on the multiply. We
			// need nnan and ninf on the multiply for the other value.
			fmf.NoSignedZeros = selectIsNSZ;
			return ic.FmulByZeroIsZero(mulRHS, fmf, ctxI);
		}

		return false;
	}

	/// Check whether the KnownBits of a select arm may be affected by the
	/// select condition.
	static bool HasAffectedValue(Value v, HashSet<Value> affected, int depth)
	{
		var depth;
		if (depth == cMaxAnalysisRecursionDepth)
			return false;

		// Ignore the case where the select arm itself is affected. These cases
		// are handled more efficiently by other optimizations.
		if ((depth != 0) && affected.Contains(v))
			return true;

		if (let inst = v as Instruction)
		{
			if (inst is PHINode)
			{
				if (depth == (cMaxAnalysisRecursionDepth - 1))
					return false;
				depth = cMaxAnalysisRecursionDepth - 2;
			}
			return AnyOf(inst.Operands, scope (op) => op.mType.IsIntOrIntVector && HasAffectedValue(op, affected, depth + 1));
		}

		return false;
	}

	// This transformation enables the possibility of transforming fcmp + sel into
	// a fmaxnum/fminnum intrinsic.
	static Value FoldSelectIntoAddConstant(Instruction si, FoldingBuilder builder)
	{
		// Do this transformation only when select instruction gives NaN and NSZ
		// guarantee.
		let sifOp = AsFPMathOperator(si);
		if ((sifOp == null) || !sifOp.HasNoSignedZeros || !sifOp.HasNoNaNs)
			return null;

		Value TryFoldIntoAddConstant(CmpPredicate pred, Value x, Value z, Instruction fAdd, Constant c, bool swapped)
		{
			// Only these relational predicates can be transformed into maxnum/minnum
			// intrinsic.
			if ((!!pred.IsEquality) || !Match(z, m_AnyZeroFP()))
				return null;

			if (!Match(fAdd, m_FAdd(m_Specific(x), m_Specific(c))))
				return null;

			let newSelect = builder.CreateSelect(si.GetOperand(0), swapped ? z : x, swapped ? x : z, "", si);
			newSelect.TakeName(si);

			let newFAdd = builder.CreateFAdd(newSelect, c);
			newFAdd.TakeName(fAdd);

			// Propagate FastMath flags
			let selectFMF = si.FastMathFlags;
			let fAddFMF = fAdd.FastMathFlags;
			let newFMF = FastMathFlags.IntersectRewrite(selectFMF, fAddFMF) | FastMathFlags.UnionValue(selectFMF, fAddFMF);
			((Instruction)newFAdd).SetFastMathFlags(newFMF);
			((Instruction)newSelect).SetFastMathFlags(newFMF);

			return newFAdd;
		}

		// select((fcmp Pred, X, 0), (fadd X, C), C)
		//      => fadd((select (fcmp Pred, X, 0), X, 0), C)
		//
		// Pred := OGT, OGE, OLT, OLE, UGT, UGE, ULT, and ULE
		Instruction fAdd = null;
		Constant c = null;
		Value x = null;
		Value z = null;
		SameSignPredicate pred = .();

		// Note: OneUse check for `Cmp` is necessary because it makes sure that other
		// InstCombine folds don't undo this transformation and cause an infinite
		// loop. Furthermore, it could also increase the operation count.
		if (Match(si, m_Select(m_OneUse(m_FCmp(ref pred, m_Value(ref x), m_Value(ref z))), m_OneUse(m_Instruction(ref fAdd)), m_Constant(ref c))))
			return TryFoldIntoAddConstant(pred, x, z, fAdd, c, false);

		if (Match(si, m_Select(m_OneUse(m_FCmp(ref pred, m_Value(ref x), m_Value(ref z))), m_Constant(ref c), m_OneUse(m_Instruction(ref fAdd)))))
			return TryFoldIntoAddConstant(pred, x, z, fAdd, c, true);

		return null;
	}

	static Value FoldSelectBitTest(Instruction sel, Value condVal, Value trueVal, Value falseVal, FoldingBuilder builder, SimplifyQuery sq)
	{
		var trueVal;
		var falseVal;
		// If this is a vector select, we need a vector compare.
		let selType = sel.mType;
		if (selType.IsVector != condVal.mType.IsVector)
			return null;

		Value v = null;
		APInt andMask = default;
		bool createAnd = false;
		SameSignPredicate pred = .();
		Value cmpLHS = null;
		Value cmpRHS = null;

		if (Match(condVal, m_ICmp(ref pred, m_Value(ref cmpLHS), m_Value(ref cmpRHS))))
		{
			if (pred.IsEquality)
			{
				if (!Match(cmpRHS, m_Zero()))
					return null;

				v = cmpLHS;
				APInt andRHS = default;
				if (!Match(cmpLHS, m_And(m_Value(), m_Power2(ref andRHS))))
					return null;

				andMask = andRHS;
			}
			else if (let res = CmpInstAnalysis.DecomposeBitTestICmp(cmpLHS, cmpRHS, pred))
			{
				andMask = res.mMask;
				v = res.mX;
				let known = ValueTracking.ComputeKnownBits(v, sq.GetWithInstruction(sel));
				andMask &= known.MaxValue;
				if (!andMask.IsPowerOf2)
					return null;

				pred = SameSignPredicate(res.mPred);
				createAnd = true;
			}
			else
				return null;
		}
		else if (let trunc = AsTruncInst(condVal))
		{
			v = trunc.GetOperand(0);
			andMask = APInt(v.mType.ScalarSizeInBits, 1);
			pred = SameSignPredicate(.INE);
			createAnd = !trunc.HasNoUnsignedWrap;
		}
		else
			return null;

		if (pred == CmpPredicate.INE)
			Swap!(trueVal, falseVal);

		if (let x = FoldSelectICmpAnd(sel, condVal, trueVal, falseVal, v, andMask, createAnd, builder))
			return x;

		if (let x = FoldSelectICmpAndBinOp(condVal, trueVal, falseVal, v, andMask, createAnd, builder))
			return x;

		return null;
	}

	/// We have (select c, TI, FI), and we know that TI and FI have the same opcode.
	public Instruction FoldSelectOpOp(Instruction si, Instruction ti, Instruction fi)
	{
		// Don't break up min/max patterns. The hasOneUse checks below prevent that
		// for most cases, but vector min/max with bitcasts can be transformed. If the
		// one-use restrictions are eased for other patterns, we still don't want to
		// obfuscate min/max.
		if (Match(si, m_SMin(m_Value(), m_Value())) || Match(si, m_SMax(m_Value(), m_Value())) || Match(si, m_UMin(m_Value(), m_Value())) ||
			Match(si, m_UMax(m_Value(), m_Value())))
			return null;

		// If this is a cast from the same type, merge.
		var cond = si.GetOperand(0);
		let condTy = cond.mType;
		if ((ti.NumOperands == 1) && ti.IsCast)
		{
			let fiOpndTy = fi.GetOperand(0).mType;
			if (ti.GetOperand(0).mType != fiOpndTy)
				return null;

			// The select condition may be a vector. We may only change the operand
			// type if the vector width remains the same (and matches the condition).
			if (let condVTy = condTy.AsVector)
			{
				if (!fiOpndTy.IsVector || (condVTy.ElementCount != fiOpndTy.ElementCount))
					return null;

				// TODO: If the backend knew how to deal with casts better, we could
				// remove this limitation. For now, there's too much potential to create
				// worse codegen by promoting the select ahead of size-altering casts
				// (PR28160).
				//
				// Note that ValueTracking's matchSelectPattern() looks through casts
				// without checking 'hasOneUse' when it matches min/max patterns, so this
				// transform may end up happening anyway.
				if ((ti.mOpcode != .BitCast) && (!ti.HasOneUse || !fi.HasOneUse))
					return null;
			}
			else if (!ti.HasOneUse || !fi.HasOneUse)
			{
				// TODO: The one-use restrictions for a scalar select could be eased if
				// the fold of a select in visitLoadInst() was enhanced to match a pattern
				// that includes a cast.
				return null;
			}

			// Fold this by inserting a select from the input values.
			let newSI = mBuilder.CreateSelect(cond, ti.GetOperand(0), fi.GetOperand(0), scope $"{si.Name}.v", si);
			return Instruction.CreateCast((Opcode)ti.mOpcode, newSI, ti.mType);
		}

		Value otherOpT = null;
		Value otherOpF = null;
		bool matchIsOpZero = false;
		Value GetCommonOp(Instruction ti, Instruction fi, bool commute, bool swapped)
		{
			if (!swapped)
			{
				if (ti.GetOperand(0) == fi.GetOperand(0))
				{
					otherOpT = ti.GetOperand(1);
					otherOpF = fi.GetOperand(1);
					matchIsOpZero = true;
					return ti.GetOperand(0);
				}
				else if (ti.GetOperand(1) == fi.GetOperand(1))
				{
					otherOpT = ti.GetOperand(0);
					otherOpF = fi.GetOperand(0);
					matchIsOpZero = false;
					return ti.GetOperand(1);
				}
			}

			if (!commute && !swapped)
				return null;

			// If we are allowing commute or swap of operands, then
			// allow a cross-operand match. In that case, MatchIsOpZero
			// means that TI's operand 0 (FI's operand 1) is the common op.
			if (ti.GetOperand(0) == fi.GetOperand(1))
			{
				otherOpT = ti.GetOperand(1);
				otherOpF = fi.GetOperand(0);
				matchIsOpZero = true;
				return ti.GetOperand(0);
			}
			else if (ti.GetOperand(1) == fi.GetOperand(0))
			{
				otherOpT = ti.GetOperand(0);
				otherOpF = fi.GetOperand(1);
				matchIsOpZero = false;
				return ti.GetOperand(1);
			}
			return null;
		}

		if (ti.HasOneUse || fi.HasOneUse)
		{
			// Cond ? -X : -Y --> -(Cond ? X : Y)
			Value x = null;
			Value y = null;
			if (Match(ti, m_FNeg(m_Value(ref x))) && Match(fi, m_FNeg(m_Value(ref y))))
			{
				// Intersect FMF from the fneg instructions and union those with the
				// select.
				var fmf = ti.FastMathFlags;
				fmf &= fi.FastMathFlags;
				fmf |= si.FastMathFlags;
				let newSel = mBuilder.CreateSelect(cond, x, y, scope $"{si.Name}.v", si);
				if (let newSelI = newSel as Instruction)
					newSelI.SetFastMathFlags(fmf);
				let newFNeg = Instruction.CreateFNeg(newSel);
				newFNeg.SetFastMathFlags(fmf);
				return newFNeg;
			}

			// Min/max intrinsic with a common operand can have the common operand
			// pulled after the select. This is the same transform as below for binops,
			// but specialized for intrinsic matching and without the restrictive uses
			// clause.
			let tii = AsIntrinsicInst(ti);
			let fii = AsIntrinsicInst(fi);
			if ((tii != null) && (fii != null) && (tii.IntrinsicID == fii.IntrinsicID))
			{
				if (Match(tii, m_MaxOrMin(m_Value(), m_Value())))
				{
					if (let matchOp = GetCommonOp(ti, fi, true, false))
					{
						let newSel = mBuilder.CreateSelect(cond, otherOpT, otherOpF, "minmaxop", si);
						return CallBase.Create(tii.CalledFunction, scope Value[](newSel, matchOp));
					}
				}

				// select c, (ldexp v, e0), (ldexp v, e1) -> ldexp v, (select c, e0, e1)
				// select c, (ldexp v0, e), (ldexp v1, e) -> ldexp (select c, v0, v1), e
				//
				// select c, (ldexp v0, e0), (ldexp v1, e1) ->
				//     ldexp (select c, v0, v1), (select c, e0, e1)
				if (tii.IntrinsicID == .Ldexp)
				{
					let ldexpVal0 = tii.GetOperand(0);
					let ldexpExp0 = tii.GetOperand(1);
					let ldexpVal1 = fii.GetOperand(0);
					let ldexpExp1 = fii.GetOperand(1);
					if (ldexpExp0.mType == ldexpExp1.mType)
					{
						let selectFPOp = (User)si;
						var fmf = ((User)tii).FastMathFlags;
						fmf &= ((User)fii).FastMathFlags;
						fmf |= selectFPOp.FastMathFlags;

						let selectVal = mBuilder.CreateSelect(cond, ldexpVal0, ldexpVal1);
						let selectExp = mBuilder.CreateSelect(cond, ldexpExp0, ldexpExp1);

						let newLdexp = mBuilder.CreateIntrinsic(tii.mType, IntrinsicID.Ldexp, scope Value[](selectVal, selectExp));
						newLdexp.SetFastMathFlags(fmf);
						return ReplaceInstUsesWith(si, newLdexp);
					}
				}
			}

			CmpInst CreateCmpSel(SameSignPredicate? p, bool swapped)
			{
				if (!p.HasValue)
					return null;
				let matchOp = GetCommonOp(ti, fi, p.Value.IsEquality, !p.Value.IsEquality && swapped);
				if (matchOp == null)
					return null;
				let newSel = mBuilder.CreateSelect(cond, otherOpT, otherOpF, scope $"{si.Name}.v", si);
				return CmpInst.Create(matchIsOpZero ? p.Value : p.Value.Swapped, matchOp, newSel);
			}

			// icmp with a common operand also can have the common operand
			// pulled after the select.
			SameSignPredicate tPred = .();
			SameSignPredicate fPred = .();
			if (Match(ti, m_ICmp(ref tPred, m_Value(), m_Value())) && Match(fi, m_ICmp(ref fPred, m_Value(), m_Value())))
			{
				if (let r = CreateCmpSel(SameSignPredicate.Matching(tPred, fPred), false))
					return r;
				if (let r = CreateCmpSel(SameSignPredicate.Matching(tPred, fPred.Swapped), true))
					return r;
			}
		}

		// Only handle binary operators (including two-operand getelementptr) with
		// one-use here. As with the cast case above, it may be possible to relax the
		// one-use constraint, but that needs be examined carefully since it may not
		// reduce the total number of instructions.
		if ((ti.NumOperands != 2) || (fi.NumOperands != 2) || !ti.IsSameOperationAs(fi) ||
			(!IsBinaryOperator(ti) && (!(ti is GetElementPtrInst))) || !ti.HasOneUse || !fi.HasOneUse)
			return null;

		// Figure out if the operations have any operands in common.
		let matchOp = GetCommonOp(ti, fi, ti.IsCommutative, false);
		if (matchOp == null)
			return null;

		// If the select condition is a vector, the operands of the original select's
		// operands also must be vectors. This may not be the case for getelementptr
		// for example.
		if (condTy.IsVector && (!otherOpT.mType.IsVector || !otherOpF.mType.IsVector))
			return null;

		// If we are sinking div/rem after a select, we may need to freeze the
		// condition because div/rem may induce immediate UB with a poison operand.
		// For example, the following transform is not safe if Cond can ever be poison
		// because we can replace poison with zero and then we have div-by-zero that
		// didn't exist in the original code:
		// Cond ? x/y : x/z --> x / (Cond ? y : z)
		let bo = AsBinaryOperator(ti);
		if ((bo != null) && bo.IsIntDivRem && !IsGuaranteedNotToBePoison(cond))
		{
			// A udiv/urem with a common divisor is safe because UB can only occur with
			// div-by-zero, and that would be present in the original code.
			if ((bo.mOpcode == .SDiv) || (bo.mOpcode == .SRem) || matchIsOpZero)
				cond = mBuilder.CreateFreeze(cond);
		}

		// If we reach here, they do have operations in common.
		let newSI = mBuilder.CreateSelect(cond, otherOpT, otherOpF, scope $"{si.Name}.v", si);
		let op0 = matchIsOpZero ? matchOp : newSI;
		let op1 = matchIsOpZero ? newSI : matchOp;
		if (let bo = AsBinaryOperator(ti))
		{
			let newBO = Instruction.CreateBinary(bo.mOpcode, op0, op1);
			newBO.CopyIRFlags(ti);
			newBO.AndIRFlags(fi);
			return newBO;
		}
		if (let tgep = ti as GetElementPtrInst)
		{
			let fgep = (GetElementPtrInst)fi;
			let elementType = tgep.GEPSourceType;
			return GetElementPtrInst.Create(elementType, op0, scope Value[](op1), tgep.GEPFlags & fgep.GEPFlags);
		}
		Runtime.FatalError("Expected BinaryOperator or GEP");
		return null;
	}

	/// Try to fold the select into one of the operands to allow further
	/// optimization.
	public Instruction FoldSelectIntoOp(Instruction si, Value trueVal, Value falseVal)
	{
		// See the comment above getSelectFoldableOperands for a description of the
		// transformation we are doing here.
		Instruction TryFoldSelectIntoOp(Instruction si, Value trueVal, Value falseVal, bool swapped)
		{
			let tvi = AsBinaryOperator(trueVal);
			if ((tvi == null) || !tvi.HasOneUse || (falseVal is Constant))
				return null;

			int sfo = GetSelectFoldableOperands(tvi);
			int opToFold = 0;
			if (((sfo & 1) != 0) && (falseVal == tvi.GetOperand(0)))
				opToFold = 1;
			else if (((sfo & 2) != 0) && (falseVal == tvi.GetOperand(1)))
				opToFold = 2;

			if (opToFold == 0)
				return null;

			FastMathFlags fmf = .();
			if (let fpo = AsFPMathOperator(si))
				fmf = fpo.FastMathFlags;
			let c = ConstantExpr.BinOpIdentity(tvi.mOpcode, tvi.mType, true, fmf.NoSignedZeros);
			let oOp = tvi.GetOperand(2 - opToFold);
			// Avoid creating select between 2 constants unless it's selecting
			// between 0, 1 and -1.
			APInt oOpC = default;
			bool oOpIsAPInt = Match(oOp, m_APInt(ref oOpC));
			if ((oOp is Constant) && (!oOpIsAPInt || !IsSelect01(c.UniqueInteger, oOpC)))
				return null;

			// If the false value is a NaN then we have that the floating point math
			// operation in the transformed code may not preserve the exact NaN
			// bit-pattern -- e.g. `fadd sNaN, 0.0 -> qNaN`.
			// This makes the transformation incorrect since the original program would
			// have preserved the exact NaN bit-pattern.
			// Avoid the folding if the false value might be a NaN.
			if (IsFPMathOperator(si) && (!ComputeKnownFPClass(falseVal, fmf, .NaN, si).IsKnownNeverNaN))
				return null;

			let newSel = mBuilder.CreateSelect(si.GetOperand(0), swapped ? c : oOp, swapped ? oOp : c, "", si);
			if (IsFPMathOperator(si))
			{
				var newSelFMF = fmf;
				// We cannot propagate ninf from the original select, because OOp may be
				// inf and the flag only guarantees that FalseVal (op OOp) is never
				// infinity.
				// Examples: -inf + +inf = NaN, -inf - -inf = NaN, 0 * inf = NaN
				// Specifically, if the original select has both ninf and nnan, we can
				// safely propagate the flag.
				// Note: This property holds for fadd, fsub, and fmul, but does not
				// hold for fdiv (e.g. A / Inf == 0.0).
				bool canInferFiniteOperandsFromResult = (tvi.mOpcode == .FAdd) || (tvi.mOpcode == .FSub) || (tvi.mOpcode == .FMul);
				newSelFMF.NoInfs = tvi.HasNoInfs || (canInferFiniteOperandsFromResult && newSelFMF.NoInfs && newSelFMF.NoNaNs);
				((Instruction)newSel).SetFastMathFlags(newSelFMF);
			}
			newSel.TakeName(tvi);
			let bo = Instruction.CreateBinary(tvi.mOpcode, falseVal, newSel);
			bo.CopyIRFlags(tvi);
			if (IsFPMathOperator(si))
			{
				// Merge poison generating flags from the select.
				bo.SetHasNoNaNs(bo.HasNoNaNs && fmf.NoNaNs);
				bo.SetHasNoInfs(bo.HasNoInfs && fmf.NoInfs);
				// Merge no-signed-zeros flag from the select.
				// Otherwise we may produce zeros with different sign.
				bo.SetHasNoSignedZeros(bo.HasNoSignedZeros && fmf.NoSignedZeros);
			}
			return bo;
		}

		if (let r = TryFoldSelectIntoOp(si, trueVal, falseVal, false))
			return r;

		if (let r = TryFoldSelectIntoOp(si, falseVal, trueVal, true))
			return r;

		return null;
	}

	public bool ReplaceInInstruction(Value v, Value old, Value new_, int depth = 0)
	{
		// Conservatively limit replacement to two instructions upwards.
		if (depth == 2)
			return false;

		let inst = v as Instruction;
		if ((inst == null) || !inst.HasOneUse || !IsSafeToSpeculativelyExecuteWithVariableReplaced(inst))
			return false;

		// Forbid potentially lane-crossing instructions.
		if (old.mType.IsVector && !IsNotCrossLaneOperation(inst))
			return false;

		bool changed = false;
		for (var u in inst.OperandUses)
		{
			if (u.mValue == old)
			{
				ReplaceUse(u, new_);
				mWorklist.Add(inst);
				changed = true;
			}
			else
				changed |= ReplaceInInstruction(u.mValue, old, new_, depth + 1);
		}
		return changed;
	}

	/// If we have a select with an equality comparison, then we know the value in
	/// one of the arms of the select. See if substituting this value into an arm
	/// and simplifying the result yields the same value as the other arm.
	///
	/// To make this transform safe, we must drop poison-generating flags
	/// (nsw, etc) if we simplified to a binop because the select may be guarding
	/// that poison from propagating. If the existing binop already had no
	/// poison-generating flags, then this transform can be done by instsimplify.
	///
	/// Consider:
	///   %cmp = icmp eq i32 %x, 2147483647
	///   %add = add nsw i32 %x, 1
	///   %sel = select i1 %cmp, i32 -2147483648, i32 %add
	///
	/// We can't replace %sel with %add unless we strip away the flags.
	/// TODO: Wrapping flags could be preserved in some cases with better analysis.
	public Instruction FoldSelectValueEquivalence(Instruction sel, CmpInst cmp)
	{
		// Canonicalize the pattern to an equivalence on the predicate by swapping the
		// select operands.
		var trueVal = sel.GetOperand(1);
		var falseVal = sel.GetOperand(2);
		bool swapped = false;
		if (cmp.IsEquivalence(true))
		{
			Swap!(trueVal, falseVal);
			swapped = true;
		}
		else if (!cmp.IsEquivalence())
			return null;

		let cmpLHS = cmp.GetOperand(0);
		let cmpRHS = cmp.GetOperand(1);
		Instruction ReplaceOldOpWithNewOp(Value oldOp, Value newOp)
		{
			// In X == Y ? f(X) : Z, try to evaluate f(Y) and replace the operand.
			// Take care to avoid replacing X == Y ? X : Z with X == Y ? Y : Z, as that
			// would lead to an infinite replacement cycle.
			// If we will be able to evaluate f(Y) to a constant, we can allow undef,
			// otherwise Y cannot be undef as we might pick different values for undef
			// in the cmp and in f(Y).
			if ((trueVal == oldOp) && ((oldOp is Constant) || (!(newOp is Constant))))
				return null;

			if (let v = InstructionSimplify.SimplifyWithOpReplaced(trueVal, oldOp, newOp, mSQ, true))
			{
				// Need some guarantees about the new simplified op to ensure we don't inf
				// loop.
				// If we simplify to a constant, replace if we aren't creating new undef.
				if (Match(v, m_ImmConstant()) && IsGuaranteedNotToBeUndef(v, mSQ.mAssumptions, sel, mTree))
					return ReplaceOperand(sel, swapped ? 2 : 1, v);

				// If NewOp is a constant and OldOp is not replace iff NewOp doesn't
				// contain and undef elements.
				// Make sure that V is always simpler than TrueVal, otherwise we might
				// end up in an infinite loop.
				if (Match(newOp, m_ImmConstant()) || ((trueVal is Instruction) && IsContained(((Instruction)trueVal).Operands, v)))
				{
					if (IsGuaranteedNotToBeUndef(newOp, mSQ.mAssumptions, sel, mTree))
						return ReplaceOperand(sel, swapped ? 2 : 1, v);
					return null;
				}
			}

			// Even if TrueVal does not simplify, we can directly replace a use of
			// CmpLHS with CmpRHS, as long as the instruction is not used anywhere
			// else and is safe to speculatively execute (we may end up executing it
			// with different operands, which should not cause side-effects or trigger
			// undefined behavior). Only do this if CmpRHS is a constant, as
			// profitability is not clear for other cases.
			if ((oldOp == cmpLHS) && Match(newOp, m_ImmConstant()) && !Match(oldOp, m_Constant()) &&
				IsGuaranteedNotToBeUndef(newOp, mSQ.mAssumptions, sel, mTree))
			{
				if (ReplaceInInstruction(trueVal, oldOp, newOp))
					return sel;
			}
			return null;
		}

		bool canReplaceCmpLHSWithRHS = Loads.CanReplacePointersIfEqual(cmpLHS, cmpRHS, mLayout);
		if (canReplaceCmpLHSWithRHS)
		{
			if (let r = ReplaceOldOpWithNewOp(cmpLHS, cmpRHS))
				return r;
		}
		bool canReplaceCmpRHSWithLHS = Loads.CanReplacePointersIfEqual(cmpRHS, cmpLHS, mLayout);
		if (canReplaceCmpRHSWithLHS)
		{
			if (let r = ReplaceOldOpWithNewOp(cmpRHS, cmpLHS))
				return r;
		}

		let falseInst = falseVal as Instruction;
		if (falseInst == null)
			return null;

		// InstSimplify already performed this fold if it was possible subject to
		// current poison-generating flags. Check whether dropping poison-generating
		// flags enables the transform.
		// Try each equivalence substitution possibility.
		// We have an 'EQ' comparison, so the select's false value will propagate.
		// Example:
		// (X == 42) ? 43 : (X + 1) --> (X == 42) ? (X + 1) : (X + 1) --> X + 1
		let dropFlags = scope List<Instruction>();
		if ((canReplaceCmpLHSWithRHS && (InstructionSimplify.SimplifyWithOpReplaced(falseVal, cmpLHS, cmpRHS, mSQ, false, dropFlags) == trueVal)) ||
			(canReplaceCmpRHSWithLHS && (InstructionSimplify.SimplifyWithOpReplaced(falseVal, cmpRHS, cmpLHS, mSQ, false, dropFlags) == trueVal)))
		{
			for (let inst in dropFlags)
			{
				inst.DropPoisonGeneratingAnnotations();
				mWorklist.Add(inst);
			}

			return ReplaceInstUsesWith(sel, falseVal);
		}

		return null;
	}

	/// Fold the following code sequence:
	/// ode
	///   %XeqZ = icmp eq i64 %X, %Z
	///   %YeqZ = icmp eq i64 %Y, %Z
	///   %XeqY = icmp eq i64 %X, %Y
	///   %not.YeqZ = xor i1 %YeqZ, true
	///   %and = select i1 %not.YeqZ, i1 %XeqY, i1 false
	///   %equal = select i1 %XeqZ, i1 %YeqZ, i1 %and
	/// ode
	///
	/// into:
	///   %equal = icmp eq i64 %X, %Y
	public Instruction FoldSelectEqualityTest(Instruction sel)
	{
		Value x = null;
		Value y = null;
		Value z = null;
		Value xeqY = null;
		let xeqZ = sel.GetOperand(0);
		var yeqZ = sel.GetOperand(1);

		if (!Match(xeqZ, m_SpecificICmp(SameSignPredicate(.IEQ), m_Value(ref x), m_Value(ref z))))
			return null;

		if (!Match(yeqZ, m_c_SpecificICmp(SameSignPredicate(.IEQ), m_Value(ref y), m_Specific(z))))
			Swap!(x, z);

		if (!Match(yeqZ, m_c_SpecificICmp(SameSignPredicate(.IEQ), m_Value(ref y), m_Specific(z))))
			return null;

		if (!Match(sel.GetOperand(2), m_c_LogicalAnd(m_Not(m_Specific(yeqZ)), m_Value(ref xeqY))))
			return null;

		if (!Match(xeqY, m_c_SpecificICmp(SameSignPredicate(.IEQ), m_Specific(x), m_Specific(y))))
			return null;

		((CmpInst)xeqY).SetSameSign(false);
		return ReplaceInstUsesWith(sel, xeqY);
	}

	/// Fold `X Pred C1 ? X BOp C2 : C1 BOp C2` to `min/max(X, C1) BOp C2`.
	/// This allows for better canonicalization.
	public Value FoldSelectWithConstOpToBinOp(CmpInst cmp, Value trueVal, Value falseVal)
	{
		var trueVal;
		var falseVal;
		Constant c1 = null;
		Constant c2 = null;
		Constant c3 = null;
		Value x = null;
		SameSignPredicate predicate = .();

		if (!Match(cmp, m_ICmp(ref predicate, m_Value(ref x), m_Constant(ref c1))))
			return null;

		if (!!predicate.IsEquality)
			return null;

		if (Match(trueVal, m_Constant()))
		{
			Swap!(falseVal, trueVal);
			predicate = SameSignPredicate(predicate.Inverse);
		}

		if (!Match(falseVal, m_Constant(ref c3)) || !trueVal.HasOneUse)
			return null;

		bool isIntrinsic = false;
		Opcode opcode = default;
		IntrinsicID intrinsic = .None;
		if (let bOp = AsBinaryOperator(trueVal))
		{
			opcode = bOp.mOpcode;
			isIntrinsic = false;

			// This fold causes some regressions and is primarily intended for
			// add and sub. So we early exit for div and rem to minimize the
			// regressions.
			if (opcode.IsIntDivRem)
				return null;

			if (!Match(bOp, m_BinOp(m_Specific(x), m_Constant(ref c2))))
				return null;
		}
		else if (let ii = AsIntrinsicInst(trueVal))
		{
			if (!Match(ii, m_MaxOrMin(m_Specific(x), m_Constant(ref c2))))
				return null;
			intrinsic = ii.IntrinsicID;
			isIntrinsic = true;
		}
		else
			return null;

		Value rhs = null;
		SelectPatternFlavor spf = default;
		let dl = cmp.DataLayout;
		let flipped = GetFlippedStrictnessPredicateAndConstant(predicate, c1);

		Constant FoldBinaryOpOrIntrinsic(Constant lhs, Constant rhs)
		{
			return isIntrinsic ? ConstantFolding.ConstantFoldBinaryIntrinsic(intrinsic, lhs, rhs, lhs.mType, null) :
				ConstantFolding.ConstantFoldBinaryOpOperands(opcode, lhs, rhs, dl);
		}

		if (c3 == FoldBinaryOpOrIntrinsic(c1, c2))
		{
			spf = GetSelectPattern(predicate).mFlavor;
			rhs = c1;
		}
		else if (flipped.HasValue && (c3 == FoldBinaryOpOrIntrinsic(flipped.Value.1, c2)))
		{
			spf = GetSelectPattern(flipped.Value.0).mFlavor;
			rhs = flipped.Value.1;
		}
		else
			return null;

		IntrinsicID minMaxID = GetMinMaxIntrinsic(spf);
		let minMax = mBuilder.CreateBinaryIntrinsic(minMaxID, x, rhs);
		if (isIntrinsic)
			return mBuilder.CreateBinaryIntrinsic(intrinsic, minMax, c2);

		Opcode binOpc = (Opcode)opcode;
		let binOp = mBuilder.CreateBinOp(binOpc, minMax, c2);

		// If we can attach no-wrap flags to the new instruction, do so if the
		// old instruction had them and C1 BinOp C2 does not overflow.
		if (let binOpInst = binOp as Instruction)
		{
			if ((binOpc == .Add) || (binOpc == .Sub) || (binOpc == .Mul))
			{
				let oldBinOp = (Instruction)trueVal;
				if (oldBinOp.HasNoSignedWrap && WillNotOverflow(binOpc, rhs, c2, binOpInst, true))
					binOpInst.SetHasNoSignedWrap();
				if (oldBinOp.HasNoUnsignedWrap && WillNotOverflow(binOpc, rhs, c2, binOpInst, false))
					binOpInst.SetHasNoUnsignedWrap();
			}
		}
		return binOp;
	}

	/// Visit a SelectInst that has an ICmpInst as its first operand.
	public Instruction FoldSelectInstWithICmp(Instruction si, CmpInst ici)
	{
		if (let v = CanonicalizeSPF(ici, si.GetOperand(1), si.GetOperand(2), this))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectInstWithICmpConst(si, ici, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = CanonicalizeClampLike(si, ici, mBuilder, this))
			return ReplaceInstUsesWith(si, v);

		if (let newSel = TryToReuseConstantFromSelectInComparison(si, ici, this))
			return newSel;
		if (let folded = FoldICmpUSubSatWithAndForMostSignificantBitCmp(si, ici, mBuilder))
			return folded;

		// NOTE: if we wanted to, this is where to detect integer MIN/MAX
		bool changed = false;
		let trueVal = si.GetOperand(1);
		let falseVal = si.GetOperand(2);
		CmpPredicate pred = ici.mPredicate;
		let cmpLHS = ici.GetOperand(0);
		let cmpRHS = ici.GetOperand(1);

		if (let newSel = FoldSelectICmpEq(si, ici, this))
			return newSel;

		// Canonicalize a signbit condition to use zero constant by swapping:
		// (CmpLHS > -1) ? TV : FV --> (CmpLHS < 0) ? FV : TV
		// To avoid conflicts (infinite loops) with other canonicalizations, this is
		// not applied with any constant select arm.
		if ((pred == .ISGT) && Match(cmpRHS, m_AllOnes()) && !Match(trueVal, m_Constant()) && !Match(falseVal, m_Constant()) && ici.HasOneUse)
		{
			let guard = scope InsertPointGuard(mBuilder);
			mBuilder.SetInsertPoint(si);
			let isNeg = mBuilder.CreateIsNeg(cmpLHS, ici.Name);
			ReplaceOperand(si, 0, isNeg);
			si.SwapOperands(1, 2);
			si.SwapProfMetadata();
			return si;
		}

		if (let v = FoldSelectICmpMinMax(ici, trueVal, falseVal, mBuilder, mSQ))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectICmpAndAnd(si.mType, ici, trueVal, falseVal, mBuilder))
			return v;

		if (let v = FoldSelectICmpAndZeroShl(ici, trueVal, falseVal, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectCtlzToCttz(ici, trueVal, falseVal, mBuilder))
			return v;

		if (let v = FoldSelectZeroOrOnes(ici, trueVal, falseVal, mBuilder))
			return v;

		if (let v = FoldSelectICmpLshrAshr(ici, trueVal, falseVal, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectCttzCtlz(ici, trueVal, falseVal, this))
			return ReplaceInstUsesWith(si, v);

		if (let v = CanonicalizeSaturatedSubtract(ici, trueVal, falseVal, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = CanonicalizeSaturatedAdd(ici, trueVal, falseVal, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldAbsDiff(ici, trueVal, falseVal, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectWithConstOpToBinOp(ici, trueVal, falseVal))
			return ReplaceInstUsesWith(si, v);

		return changed ? si : null;
	}

	/// We have an SPF (e.g. a min or max) of an SPF of the form:
	///   SPF2(SPF1(A, B), C)
	public Instruction FoldSPFofSPF(Instruction inner, SelectPatternFlavor spf1, Value a, Value b, Instruction outer, SelectPatternFlavor spf2,
		Value c)
	{
		if (outer.mType != inner.mType)
			return null;

		if ((c == a) || (c == b))
		{
			// MAX(MAX(A, B), B) -> MAX(A, B)
			// MIN(MIN(a, b), a) -> MIN(a, b)
			// TODO: This could be done in instsimplify.
			if ((spf1 == spf2) && SelectPatternResult.IsMinOrMax(spf1))
				return ReplaceInstUsesWith(outer, inner);
		}

		return null;
	}

	public Instruction FoldSelectExtConst(Instruction sel)
	{
		Constant c = null;
		if (!Match(sel.GetOperand(1), m_Constant(ref c)) && !Match(sel.GetOperand(2), m_Constant(ref c)))
			return null;

		Instruction extInst = null;
		if (!Match(sel.GetOperand(1), m_Instruction(ref extInst)) && !Match(sel.GetOperand(2), m_Instruction(ref extInst)))
			return null;

		Opcode extOpcode = extInst.mOpcode;
		if ((extOpcode != .ZExt) && (extOpcode != .SExt))
			return null;

		// If we are extending from a boolean type or if we can create a select that
		// has the same size operands as its condition, try to narrow the select.
		var x = extInst.GetOperand(0);
		let smallType = x.mType;
		let cond = sel.GetOperand(0);
		let cmp = cond as CmpInst;
		if (!smallType.IsIntOrIntVectorOf(1) && ((cmp == null) || (cmp.GetOperand(0).mType != smallType)))
			return null;

		// If the constant is the same after truncation to the smaller type and
		// extension to the original type, we can narrow the select.
		let selType = sel.mType;
		let truncC = ConstantFolding.GetLosslessInvCast(c, smallType, extOpcode, mLayout);
		if ((truncC != null) && extInst.HasOneUse)
		{
			var truncCVal = (Value)truncC;
			if (extInst == sel.GetOperand(2))
				Swap!(x, truncCVal);

			// select Cond, (ext X), C --> ext(select Cond, X, C')
			// select Cond, C, (ext X) --> ext(select Cond, C', X)
			let newSel = mBuilder.CreateSelect(cond, x, truncCVal, "narrow", sel);
			return Instruction.CreateCast((Opcode)extOpcode, newSel, selType);
		}

		return null;
	}

	public Instruction FoldVectorSelect(Instruction sel)
	{
		if (!sel.mType.IsVector)
			return null;

		let cond = sel.GetOperand(0);
		let tVal = sel.GetOperand(1);
		let fVal = sel.GetOperand(2);
		Value c = null;
		Value x = null;
		Value y = null;

		if (Match(cond, m_VecReverse(m_Value(ref c))))
		{
			CallBase CreateSelReverse(Value c, Value x, Value y)
			{
				let v = mBuilder.CreateSelect(c, x, y, sel.Name, sel);
				if (let inst = v as Instruction)
					inst.CopyIRFlags(sel);
				let m = sel.Module;
				let f = Intrinsic.Get(IntrinsicID.VectorReverse).Declare(m, params scope IRType[](v.mType));
				return CallBase.Create(f, scope Value[](v));
			}

			if (Match(tVal, m_VecReverse(m_Value(ref x))))
			{
				// select rev(C), rev(X), rev(Y) --> rev(select C, X, Y)
				if (Match(fVal, m_VecReverse(m_Value(ref y))) && (cond.HasOneUse || tVal.HasOneUse || fVal.HasOneUse))
					return CreateSelReverse(c, x, y);

				// select rev(C), rev(X), FValSplat --> rev(select C, X, FValSplat)
				if ((cond.HasOneUse || tVal.HasOneUse) && IsSplatValue(fVal))
					return CreateSelReverse(c, x, fVal);
			}
			else if (IsSplatValue(tVal) && Match(fVal, m_VecReverse(m_Value(ref y))) && (cond.HasOneUse || fVal.HasOneUse))
			{
				// select rev(C), TValSplat, rev(Y) --> rev(select C, TValSplat, Y)
				return CreateSelReverse(c, tVal, y);
			}
		}

		let vecTy = sel.mType.AsFixedVector;
		if (vecTy == null)
			return null;

		int numElts = (int)vecTy.NumElements;
		var poisonElts = APInt(numElts, 0);
		let allOnesEltMask = APInt.AllOnes(numElts);
		if (let v = SimplifyDemandedVectorElts(sel, allOnesEltMask, ref poisonElts))
		{
			if (v != sel)
				return ReplaceInstUsesWith(sel, v);
			return sel;
		}

		// A select of a "select shuffle" with a common operand can be rearranged
		// to select followed by "select shuffle". Because of poison, this only works
		// in the case of a shuffle with no undefined mask elements.
		Span<int32> mask = default;
		if (Match(tVal, m_OneUse(m_Shuffle(m_Value(ref x), m_Value(ref y), m_Mask(ref mask)))) && !IsContained(mask, ShuffleVectorInst.cPoison) &&
			((ShuffleVectorInst)tVal).IsSelect)
		{
			if (x == fVal)
			{
				// select Cond, (shuf_sel X, Y), X --> shuf_sel X, (select Cond, Y, X)
				let newSel = mBuilder.CreateSelect(cond, y, x, "sel", sel);
				return ShuffleVectorInst.Create(x, newSel, mask);
			}
			if (y == fVal)
			{
				// select Cond, (shuf_sel X, Y), Y --> shuf_sel (select Cond, X, Y), Y
				let newSel = mBuilder.CreateSelect(cond, x, y, "sel", sel);
				return ShuffleVectorInst.Create(newSel, y, mask);
			}
		}
		if (Match(fVal, m_OneUse(m_Shuffle(m_Value(ref x), m_Value(ref y), m_Mask(ref mask)))) && !IsContained(mask, ShuffleVectorInst.cPoison) &&
			((ShuffleVectorInst)fVal).IsSelect)
		{
			if (x == tVal)
			{
				// select Cond, X, (shuf_sel X, Y) --> shuf_sel X, (select Cond, X, Y)
				let newSel = mBuilder.CreateSelect(cond, x, y, "sel", sel);
				return ShuffleVectorInst.Create(x, newSel, mask);
			}
			if (y == tVal)
			{
				// select Cond, Y, (shuf_sel X, Y) --> shuf_sel (select Cond, Y, X), Y
				let newSel = mBuilder.CreateSelect(cond, y, x, "sel", sel);
				return ShuffleVectorInst.Create(newSel, y, mask);
			}
		}

		return null;
	}

	public Instruction FoldAndOrOfSelectUsingImpliedCond(Value op, Instruction si, bool isAnd)
	{
		if (si.GetOperand(0).mType != op.mType)
			return null;
		if (let v = SimplifyNestedSelectsUsingImpliedCond(si, op, isAnd, mLayout))
			return CreateSelectInstWithUnknownProfile(op, isAnd ? v : ConstantInt.True(op.mType), isAnd ? ConstantInt.False(op.mType) : v);
		return null;
	}

	public Instruction FoldSelectOfBools(Instruction si)
	{
		let condVal = si.GetOperand(0);
		var trueVal = si.GetOperand(1);
		var falseVal = si.GetOperand(2);
		let selType = si.mType;

		// Avoid potential infinite loops by checking for non-constant condition.
		// TODO: Can we assert instead by improving canonicalizeSelectToShuffle()?
		//       Scalar select must have simplified?
		if (!selType.IsIntOrIntVectorOf(1) || (condVal is Constant) || (trueVal.mType != condVal.mType))
			return null;

		var one = ConstantInt.True(selType);
		var zero = ConstantInt.False(selType);
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;

		// Folding select to and/or i1 isn't poison safe in general. impliesPoison
		// checks whether folding it does not convert a well-defined value into
		// poison.
		if (Match(trueVal, m_One()))
		{
			if (ImpliesPoisonOrCond(falseVal, condVal, false))
			{
				// Change: A = select B, true, C --> A = or B, C
				return Instruction.CreateOr(condVal, falseVal);
			}

			if (Match(condVal, m_OneUse(m_Select(m_Value(ref a), m_One(), m_Value(ref b)))) && ImpliesPoisonOrCond(falseVal, b, false))
			{
				// (A || B) || C --> A || (B | C)
				return ReplaceInstUsesWith(si,
					mBuilder.CreateLogicalOr(a, mBuilder.CreateOr(b, falseVal), "", (Instruction)condVal));
			}

			// (A && B) || (C && B) --> (A || C) && B
			if (Match(condVal, m_LogicalAnd(m_Value(ref a), m_Value(ref b))) && Match(falseVal, m_LogicalAnd(m_Value(ref c), m_Value(ref d))) &&
				(condVal.HasOneUse || falseVal.HasOneUse))
			{
				bool condLogicAnd = IsSelectInst(condVal);
				bool falseLogicAnd = IsSelectInst(falseVal);
				Instruction AndFactorization(Value shared, Value innerCond, Value innerVal, bool selFirst)
				{
					Value innerSel = mBuilder.CreateSelect(innerCond, one, innerVal);
					Value common = shared;
					if (selFirst)
						Swap!(common, innerSel);
					if (falseLogicAnd || (condLogicAnd && (common == a)))
						return Instruction.CreateSelect(common, innerSel, zero);
					else
						return Instruction.CreateAnd(common, innerSel);
				}

				if (a == c)
					return AndFactorization(a, b, d, false);
				if (a == d)
					return AndFactorization(a, b, c, false);
				if (b == c)
					return AndFactorization(b, a, d, false);
				if (b == d)
					return AndFactorization(b, a, c, condLogicAnd && falseLogicAnd);
			}
		}

		if (Match(falseVal, m_Zero()))
		{
			if (ImpliesPoisonOrCond(trueVal, condVal, true))
			{
				// Change: A = select B, C, false --> A = and B, C
				return Instruction.CreateAnd(condVal, trueVal);
			}

			if (Match(condVal, m_OneUse(m_Select(m_Value(ref a), m_Value(ref b), m_Zero()))) && ImpliesPoisonOrCond(trueVal, b, true))
			{
				// (A && B) && C --> A && (B & C)
				return ReplaceInstUsesWith(si,
					mBuilder.CreateLogicalAnd(a, mBuilder.CreateAnd(b, trueVal), "", (Instruction)condVal));
			}

			// (A || B) && (C || B) --> (A && C) || B
			if (Match(condVal, m_LogicalOr(m_Value(ref a), m_Value(ref b))) && Match(trueVal, m_LogicalOr(m_Value(ref c), m_Value(ref d))) &&
				(condVal.HasOneUse || trueVal.HasOneUse))
			{
				bool condLogicOr = IsSelectInst(condVal);
				bool trueLogicOr = IsSelectInst(trueVal);
				Instruction OrFactorization(Value shared, Value innerCond, Value innerVal, bool selFirst)
				{
					Value innerSel = mBuilder.CreateSelect(innerCond, innerVal, zero);
					Value common = shared;
					if (selFirst)
						Swap!(common, innerSel);
					if (trueLogicOr || (condLogicOr && (common == a)))
						return Instruction.CreateSelect(common, one, innerSel);
					else
						return Instruction.CreateOr(common, innerSel);
				}

				if (a == c)
					return OrFactorization(a, b, d, false);
				if (a == d)
					return OrFactorization(a, b, c, false);
				if (b == c)
					return OrFactorization(b, a, d, false);
				if (b == d)
					return OrFactorization(b, a, c, condLogicOr && trueLogicOr);
			}
		}

		// We match the "full" 0 or 1 constant here to avoid a potential infinite
		// loop with vectors that may have undefined/poison elements.
		// select a, false, b -> select !a, b, false
		if (Match(trueVal, m_Specific(zero)))
		{
			let notCond = mBuilder.CreateNot(condVal, scope $"not.{condVal.Name}");
			let mdFrom = si;
			let newSI = Instruction.CreateSelect(notCond, falseVal, zero, "", null, mdFrom);
			newSI.SwapProfMetadata();
			return newSI;
		}
		// select a, b, true -> select !a, true, b
		if (Match(falseVal, m_Specific(one)))
		{
			let notCond = mBuilder.CreateNot(condVal, scope $"not.{condVal.Name}");
			let mdFrom = si;
			let newSI = Instruction.CreateSelect(notCond, one, trueVal, "", null, mdFrom);
			newSI.SwapProfMetadata();
			return newSI;
		}

		// DeMorgan in select form: !a && !b --> !(a || b)
		// select !a, !b, false --> not (select a, true, b)
		if (Match(si, m_LogicalAnd(m_Not(m_Value(ref a)), m_Not(m_Value(ref b)))) && (condVal.HasOneUse || trueVal.HasOneUse) &&
			!Match(a, m_ConstantExpr()) && !Match(b, m_ConstantExpr()))
		{
			let mdFrom = si;
			let newSI = (Instruction)mBuilder.CreateSelect(a, one, b, "", mdFrom);
			newSI.SwapProfMetadata();
			return Instruction.CreateNot(newSI);
		}

		// DeMorgan in select form: !a || !b --> !(a && b)
		// select !a, true, !b --> not (select a, b, false)
		if (Match(si, m_LogicalOr(m_Not(m_Value(ref a)), m_Not(m_Value(ref b)))) && (condVal.HasOneUse || falseVal.HasOneUse) &&
			!Match(a, m_ConstantExpr()) && !Match(b, m_ConstantExpr()))
		{
			let mdFrom = si;
			let newSI = (Instruction)mBuilder.CreateSelect(a, b, zero, "", mdFrom);
			newSI.SwapProfMetadata();
			return Instruction.CreateNot(newSI);
		}

		// select (select a, true, b), true, b -> select a, true, b
		if (Match(condVal, m_Select(m_Value(ref a), m_One(), m_Value(ref b))) && Match(trueVal, m_One()) && Match(falseVal, m_Specific(b)))
			return ReplaceOperand(si, 0, a);
		// select (select a, b, false), b, false -> select a, b, false
		if (Match(condVal, m_Select(m_Value(ref a), m_Value(ref b), m_Zero())) && Match(trueVal, m_Specific(b)) && Match(falseVal, m_Zero()))
			return ReplaceOperand(si, 0, a);

		// ~(A & B) & (A | B) --> A ^ B
		if (Match(si, m_c_LogicalAnd(m_Not(m_LogicalAnd(m_Value(ref a), m_Value(ref b))), m_c_LogicalOr(m_Deferred(ref a), m_Deferred(ref b)))))
			return Instruction.CreateXor(a, b);

		// select (~a | c), a, b -> select a, (select c, true, b), false
		if (Match(condVal, m_OneUse(m_c_Or(m_Not(m_Specific(trueVal)), m_Value(ref c)))))
		{
			let orV = mBuilder.CreateSelect(c, one, falseVal);
			return Instruction.CreateSelect(trueVal, orV, zero);
		}
		// select (c & b), a, b -> select b, (select ~c, true, a), false
		if (Match(condVal, m_OneUse(m_c_And(m_Value(ref c), m_Specific(falseVal)))))
		{
			if (let notC = GetFreelyInverted(c, c.HasOneUse, mBuilder))
			{
				let orV = mBuilder.CreateSelect(notC, one, trueVal);
				return Instruction.CreateSelect(falseVal, orV, zero);
			}
		}
		// select (a | c), a, b -> select a, true, (select ~c, b, false)
		if (Match(condVal, m_OneUse(m_c_Or(m_Specific(trueVal), m_Value(ref c)))))
		{
			if (let notC = GetFreelyInverted(c, c.HasOneUse, mBuilder))
			{
				let andV = mBuilder.CreateSelect(notC, falseVal, zero);
				return Instruction.CreateSelect(trueVal, one, andV);
			}
		}
		// select (c & ~b), a, b -> select b, true, (select c, a, false)
		if (Match(condVal, m_OneUse(m_c_And(m_Value(ref c), m_Not(m_Specific(falseVal))))))
		{
			let andV = mBuilder.CreateSelect(c, trueVal, zero);
			return Instruction.CreateSelect(falseVal, one, andV);
		}

		if (Match(falseVal, m_Zero()) || Match(trueVal, m_One()))
		{
			Use* y = null;
			bool isAnd = Match(falseVal, m_Zero()) ? true : false;
			let op1 = isAnd ? trueVal : falseVal;
			if (OverflowInstAnalysis.IsCheckForZeroAndMulWithOverflow(condVal, op1, isAnd, ref y))
			{
				let fi = Instruction.CreateFreeze(y.mValue, scope $"{y.mValue.Name}.fr");
				InsertNewInstBefore(fi, ((Instruction)y.mUser));
				ReplaceUse(y, fi);
				return ReplaceInstUsesWith(si, op1);
			}

			if (let v = FoldBooleanAndOr(condVal, op1, si, isAnd, true))
				return ReplaceInstUsesWith(si, v);
		}

		// select (a || b), c, false -> select a, c, false
		// select c, (a || b), false -> select c, a, false
		//   if c implies that b is false.
		if (Match(condVal, m_LogicalOr(m_Value(ref a), m_Value(ref b))) && Match(falseVal, m_Zero()))
		{
			bool? res = IsImpliedCondition(trueVal, b, mLayout);
			if (res.HasValue && (res.Value == false))
				return ReplaceOperand(si, 0, a);
		}
		if (Match(trueVal, m_LogicalOr(m_Value(ref a), m_Value(ref b))) && Match(falseVal, m_Zero()))
		{
			bool? res = IsImpliedCondition(condVal, b, mLayout);
			if (res.HasValue && (res.Value == false))
				return ReplaceOperand(si, 1, a);
		}
		// select c, true, (a && b)  -> select c, true, a
		// select (a && b), true, c  -> select a, true, c
		//   if c = false implies that b = true
		if (Match(trueVal, m_One()) && Match(falseVal, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
		{
			bool? res = IsImpliedCondition(condVal, b, mLayout, false);
			if (res.HasValue && (res.Value == true))
				return ReplaceOperand(si, 2, a);
		}
		if (Match(condVal, m_LogicalAnd(m_Value(ref a), m_Value(ref b))) && Match(trueVal, m_One()))
		{
			bool? res = IsImpliedCondition(falseVal, b, mLayout, false);
			if (res.HasValue && (res.Value == true))
				return ReplaceOperand(si, 0, a);
		}

		if (Match(trueVal, m_One()))
		{
			Value c = null;

			// (C && A) || (!C && B) --> sel C, A, B
			// (A && C) || (!C && B) --> sel C, A, B
			// (C && A) || (B && !C) --> sel C, A, B
			// (A && C) || (B && !C) --> sel C, A, B (may require freeze)
			if (Match(falseVal, m_c_LogicalAnd(m_Not(m_Value(ref c)), m_Value(ref b))) &&
				Match(condVal, m_c_LogicalAnd(m_Specific(c), m_Value(ref a))))
			{
				let selCond = AsSelectInst(condVal);
				let selFVal = AsSelectInst(falseVal);
				bool mayNeedFreeze = (selCond != null) && (selFVal != null) && Match(selFVal.GetOperand(1), m_Not(m_Specific(selCond.GetOperand(1))));
				if (mayNeedFreeze)
					c = mBuilder.CreateFreeze(c);
				Value c2 = null;
				Value a2 = null;
				Value b2 = null;
				if (Match(condVal, m_LogicalAnd(m_Specific(c), m_Value(ref a2))) && (selCond != null))
					return Instruction.CreateSelect(c, a, b, "", null, selCond);
				else if (Match(falseVal, m_LogicalAnd(m_Not(m_Value(ref c2)), m_Value(ref b2))) && (selFVal != null))
				{
					let newSI = Instruction.CreateSelect(c, a, b, "", null, selFVal);
					newSI.SwapProfMetadata();
					return newSI;
				}
				else
					return CreateSelectInstWithUnknownProfile(c, a, b);
			}

			// (!C && A) || (C && B) --> sel C, B, A
			// (A && !C) || (C && B) --> sel C, B, A
			// (!C && A) || (B && C) --> sel C, B, A
			// (A && !C) || (B && C) --> sel C, B, A (may require freeze)
			if (Match(condVal, m_c_LogicalAnd(m_Not(m_Value(ref c)), m_Value(ref a))) &&
				Match(falseVal, m_c_LogicalAnd(m_Specific(c), m_Value(ref b))))
			{
				let selCond = AsSelectInst(condVal);
				let selFVal = AsSelectInst(falseVal);
				bool mayNeedFreeze = (selCond != null) && (selFVal != null) && Match(selCond.GetOperand(1), m_Not(m_Specific(selFVal.GetOperand(1))));
				if (mayNeedFreeze)
					c = mBuilder.CreateFreeze(c);
				Value c2 = null;
				Value a2 = null;
				Value b2 = null;
				if (Match(condVal, m_LogicalAnd(m_Not(m_Value(ref c2)), m_Value(ref a2))) && (selCond != null))
				{
					let newSI = Instruction.CreateSelect(c, b, a, "", null, selCond);
					newSI.SwapProfMetadata();
					return newSI;
				}
				else if (Match(falseVal, m_LogicalAnd(m_Specific(c), m_Value(ref b2))) && (selFVal != null))
					return Instruction.CreateSelect(c, b, a, "", null, selFVal);
				else
					return CreateSelectInstWithUnknownProfile(c, b, a);
			}
		}

		return null;
	}

	// This function tries to fold the following operations:
	//   (x < y) ? -1 : zext(x != y)
	//   (x < y) ? -1 : zext(x > y)
	//   (x > y) ? 1 : sext(x != y)
	//   (x > y) ? 1 : sext(x < y)
	//   (x == y) ? 0 : (x > y ? 1 : -1)
	//   (x == y) ? 0 : (x < y ? -1 : 1)
	//   Special case: x == C ? 0 : (x > C - 1 ? 1 : -1)
	//   Special case: x == C ? 0 : (x < C + 1 ? -1 : 1)
	// Into ucmp/scmp(x, y), where signedness is determined by the signedness
	// of the comparison in the original sequence.
	public Instruction FoldSelectToCmp(Instruction si)
	{
		var tv = si.GetOperand(1);
		var fv = si.GetOperand(2);

		SameSignPredicate pred = .();
		Value lhs = null;
		Value rhs = null;
		if (!Match(si.GetOperand(0), m_ICmp(ref pred, m_Value(ref lhs), m_Value(ref rhs))))
			return null;

		if (!lhs.mType.IsIntOrIntVector)
			return null;

		// If there is no -1, 0 or 1 at TV, then invert the select statement and try
		// to canonicalize to one of the forms above
		if (!(tv is Constant))
		{
			if (!(fv is Constant))
				return null;
			pred = pred.Inverse;
			Swap!(tv, fv);
		}

		if (pred.IsNonStrict)
		{
			if (let c = rhs as Constant)
			{
				let flippedPredAndConst = GetFlippedStrictnessPredicateAndConstant(pred, c);
				if (!flippedPredAndConst.HasValue)
					return null;
				pred = flippedPredAndConst.Value.0;
				rhs = flippedPredAndConst.Value.1;
			}
			else
				return null;
		}

		// Try to swap operands and the predicate. We need to be careful when doing
		// so because two of the patterns have opposite predicates, so use the
		// constant inside select to determine if swapping operands would be
		// beneficial to us.
		if ((pred.IsGT && Match(tv, m_AllOnes())) || (pred.IsLT && Match(tv, m_One())))
		{
			pred = SameSignPredicate(pred.Swapped);
			Swap!(lhs, rhs);
		}
		bool isSigned = pred.IsSigned;

		bool replace = false;
		SameSignPredicate extendedCmpPredicate = .();
		// (x < y) ? -1 : zext(x != y)
		// (x < y) ? -1 : zext(x > y)
		if (pred.IsLT && Match(tv, m_AllOnes()) && Match(fv, m_ZExt(m_c_ICmp(ref extendedCmpPredicate, m_Specific(lhs), m_Specific(rhs)))) &&
			((extendedCmpPredicate == CmpPredicate.INE) || (extendedCmpPredicate.Swapped == pred)))
			replace = true;

		// (x > y) ? 1 : sext(x != y)
		// (x > y) ? 1 : sext(x < y)
		if (pred.IsGT && Match(tv, m_One()) && Match(fv, m_SExt(m_c_ICmp(ref extendedCmpPredicate, m_Specific(lhs), m_Specific(rhs)))) &&
			((extendedCmpPredicate == CmpPredicate.INE) || (extendedCmpPredicate.Swapped == pred)))
			replace = true;

		// (x == y) ? 0 : (x > y ? 1 : -1)
		SameSignPredicate falseBranchSelectPredicate = .();
		APInt innerTV = default;
		APInt innerFV = default;
		if ((pred == CmpPredicate.IEQ) && Match(tv, m_Zero()) &&
			Match(fv, m_Select(m_c_ICmp(ref falseBranchSelectPredicate, m_Specific(lhs), m_Specific(rhs)), m_APInt(ref innerTV),
			m_APInt(ref innerFV))))
		{
			if (!falseBranchSelectPredicate.IsGT)
			{
				falseBranchSelectPredicate = SameSignPredicate(falseBranchSelectPredicate.Swapped);
				Swap!(lhs, rhs);
			}

			if (!innerTV.IsOne)
			{
				Swap!(innerTV, innerFV);
				Swap!(lhs, rhs);
			}

			if (falseBranchSelectPredicate.IsGT && innerTV.IsOne && innerFV.IsAllOnes)
			{
				isSigned = falseBranchSelectPredicate.IsSigned;
				replace = true;
			}
		}

		// Special cases with constants: x == C ? 0 : (x > C-1 ? 1 : -1)
		if ((pred == CmpPredicate.IEQ) && Match(tv, m_Zero()))
		{
			APInt c = default;
			if (Match(rhs, m_APInt(ref c)))
			{
				SameSignPredicate innerPred = .();
				Value innerRHS = null;
				APInt innerTV = default;
				APInt innerFV = default;
				if (Match(fv, m_Select(m_ICmp(ref innerPred, m_Specific(lhs), m_Value(ref innerRHS)), m_APInt(ref innerTV), m_APInt(ref innerFV))))
				{
					// x == C ? 0 : (x > C-1 ? 1 : -1)
					if (innerPred.IsGT && innerTV.IsOne && innerFV.IsAllOnes)
					{
						isSigned = innerPred.IsSigned;
						bool canSubOne = isSigned ? !c.IsSignedMin : !c.IsZero;
						if (canSubOne)
						{
							var cminus1 = c - APInt(c.Width, 1);
							if (Match(innerRHS, m_SpecificInt(cminus1)))
								replace = true;
						}
					}

					// x == C ? 0 : (x < C+1 ? -1 : 1)
					if (innerPred.IsLT && innerTV.IsAllOnes && innerFV.IsOne)
					{
						isSigned = innerPred.IsSigned;
						bool canAddOne = isSigned ? !c.IsSignedMax : !c.IsAllOnes;
						if (canAddOne)
						{
							var cplus1 = c + APInt(c.Width, 1);
							if (Match(innerRHS, m_SpecificInt(cplus1)))
								replace = true;
						}
					}
				}
			}
		}

		IntrinsicID iid = (isSigned ? IntrinsicID.Scmp : IntrinsicID.Ucmp);
		if (replace)
			return ReplaceInstUsesWith(si, mBuilder.CreateIntrinsic(si.mType, iid, scope Value[](lhs, rhs)));
		return null;
	}

	/// Check if fmul \p MulVal, +0.0 will yield +0.0 (or signed zero is
	/// ignorable).
	public bool FmulByZeroIsZero(Value mulVal, FastMathFlags fmf, Instruction ctxI)
	{
		let known = ComputeKnownFPClass(mulVal, fmf, .Negative, ctxI);

		return known.IsKnownNeverNaN && known.IsKnownNeverInfinity && (fmf.NoSignedZeros || known.SignBitIsZeroOrNaN());
	}

	public Instruction VisitSelectInst(Instruction si)
	{
		var condVal = si.GetOperand(0);
		var trueVal = si.GetOperand(1);
		var falseVal = si.GetOperand(2);
		let selType = si.mType;

		if (let v = InstructionSimplify.SimplifySelectInst(condVal, trueVal, falseVal, mSQ.GetWithInstruction(si)))
			return ReplaceInstUsesWith(si, v);

		if (let inst = CanonicalizeSelectToShuffle(si))
			return inst;

		if (let inst = CanonicalizeScalarSelectOfVecs(si, this))
			return inst;

		// If the type of select is not an integer type or if the condition and
		// the selection type are not both scalar nor both vector types, there is no
		// point in attempting to match these patterns.
		let condType = condVal.mType;
		if ((!(condVal is Constant)) && selType.IsIntOrIntVector && (condType.IsVector == selType.IsVector))
		{
			if (let s = InstructionSimplify.SimplifyWithOpReplaced(trueVal, condVal, ConstantInt.True(condType), mSQ, true))
				return ReplaceOperand(si, 1, s);

			if (let s = InstructionSimplify.SimplifyWithOpReplaced(falseVal, condVal, ConstantInt.False(condType), mSQ, true))
				return ReplaceOperand(si, 2, s);

			if (ReplaceInInstruction(trueVal, condVal, ConstantInt.True(condType)) ||
				ReplaceInInstruction(falseVal, condVal, ConstantInt.False(condType)))
				return si;
		}

		if (let r = FoldSelectOfBools(si))
			return r;

		// Selecting between two integer or vector splat integer constants?
		//
		// Note that we don't handle a scalar select of vectors:
		// select i1 %c, <2 x i8> <1, 1>, <2 x i8> <0, 0>
		// because that may need 3 instructions to splat the condition value:
		// extend, insertelement, shufflevector.
		//
		// Do not handle i1 TrueVal and FalseVal otherwise would result in
		// zext/sext i1 to i1.
		if (selType.IsIntOrIntVector && !selType.IsIntOrIntVectorOf(1) && (condVal.mType.IsVector == selType.IsVector))
		{
			// select C, 1, 0 -> zext C to int
			if (Match(trueVal, m_One()) && Match(falseVal, m_Zero()))
				return Instruction.CreateCast(.ZExt, condVal, selType);

			// select C, -1, 0 -> sext C to int
			if (Match(trueVal, m_AllOnes()) && Match(falseVal, m_Zero()))
				return Instruction.CreateCast(.SExt, condVal, selType);

			// select C, 0, 1 -> zext !C to int
			if (Match(trueVal, m_Zero()) && Match(falseVal, m_One()))
			{
				let notCond = mBuilder.CreateNot(condVal, scope $"not.{condVal.Name}");
				return Instruction.CreateCast(.ZExt, notCond, selType);
			}

			// select C, 0, -1 -> sext !C to int
			if (Match(trueVal, m_Zero()) && Match(falseVal, m_AllOnes()))
			{
				let notCond = mBuilder.CreateNot(condVal, scope $"not.{condVal.Name}");
				return Instruction.CreateCast(.SExt, notCond, selType);
			}
		}

		let sifpOp = AsFPMathOperator(si);

		if (let fCmp = AsFCmpInst(condVal))
		{
			CmpPredicate pred = fCmp.mPredicate;
			let cmp0 = fCmp.GetOperand(0);
			let cmp1 = fCmp.GetOperand(1);
			// Are we selecting a value based on a comparison of the two values?
			if (((cmp0 == trueVal) && (cmp1 == falseVal)) || ((cmp0 == falseVal) && (cmp1 == trueVal)))
			{
				// Canonicalize to use ordered comparisons by swapping the select
				// operands.
				//
				// e.g.
				// (X ugt Y) ? X : Y -> (X ole Y) ? Y : X
				if (fCmp.HasOneUse && pred.IsUnordered)
				{
					CmpPredicate invPred = fCmp.mPredicate.Inverse;
					let newCond = mBuilder.CreateFCmpFMF(invPred, cmp0, cmp1, fCmp, scope $"{fCmp.Name}.inv");
					// Propagate ninf/nnan from fcmp to select.
					var fmf = si.FastMathFlags;
					if (fCmp.HasNoNaNs)
						fmf.NoNaNs = true;
					if (fCmp.HasNoInfs)
						fmf.NoInfs = true;
					let newSel = mBuilder.CreateSelectFMF(newCond, falseVal, trueVal, fmf);
					return ReplaceInstUsesWith(si, newSel);
				}
			}

			if (sifpOp != null)
			{
				// Fold out scale-if-equals-zero pattern.
				//
				// This pattern appears in code with denormal range checks after it's
				// assumed denormals are treated as zero. This drops a canonicalization.
				// TODO: Could relax the signed zero logic. We just need to know the sign
				// of the result matches (fmul x, y has the same sign as x).
				//
				// TODO: Handle always-canonicalizing variant that selects some value or 1
				// scaling factor in the fmul visitor.
				// TODO: Handle ldexp too
				Value matchCmp0 = null;
				Value matchCmp1 = null;

				// (select (fcmp [ou]eq x, 0.0), (fmul x, K), x => x
				// (select (fcmp [ou]ne x, 0.0), x, (fmul x, K) => x
				if ((pred == .OEQ) || (pred == .UEQ))
				{
					matchCmp0 = falseVal;
					matchCmp1 = trueVal;
				}
				else if ((pred == .ONE) || (pred == .UNE))
				{
					matchCmp0 = trueVal;
					matchCmp1 = falseVal;
				}

				if ((cmp0 == matchCmp0) && MatchFMulByZeroIfResultEqZero(this, cmp0, cmp1, matchCmp1, matchCmp0, si, sifpOp.HasNoSignedZeros))
					return ReplaceInstUsesWith(si, cmp0);
			}
		}

		if (sifpOp != null)
		{
			// TODO: Try to forward-propagate FMF from select arms to the select.
			let fCmp = AsFCmpInst(condVal);

			// Canonicalize select of FP values where NaN and -0.0 are not valid as
			// minnum/maxnum intrinsics.
			if (sifpOp.HasNoNaNs && (sifpOp.HasNoSignedZeros || (sifpOp.HasOneUse && CanIgnoreSignBitOfZero(sifpOp.mUseList))))
			{
				Value x = null;
				Value y = null;
				if (Match(si, m_OrdOrUnordFMax(m_Value(ref x), m_Value(ref y))))
				{
					let binIntr = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Maxnum, x, y, si);
					if (let binIntrInst = binIntr as Instruction)
					{
						binIntrInst.SetHasNoNaNs(fCmp.HasNoNaNs);
						binIntrInst.SetHasNoInfs(fCmp.HasNoInfs);
					}
					return ReplaceInstUsesWith(si, binIntr);
				}

				if (Match(si, m_OrdOrUnordFMin(m_Value(ref x), m_Value(ref y))))
				{
					let binIntr = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Minnum, x, y, si);
					if (let binIntrInst = binIntr as Instruction)
					{
						binIntrInst.SetHasNoNaNs(fCmp.HasNoNaNs);
						binIntrInst.SetHasNoInfs(fCmp.HasNoInfs);
					}
					return ReplaceInstUsesWith(si, binIntr);
				}
			}
		}

		// Fold selecting to fabs.
		if (let fabs = FoldSelectWithFCmpToFabs(si, this))
			return fabs;

		// See if we are selecting two values based on a comparison of the two values.
		if (let ci = condVal as CmpInst)
		{
			if (let newSel = FoldSelectValueEquivalence(si, ci))
				return newSel;
		}

		if (let ici = AsICmpInst(condVal))
		{
			if (let result = FoldSelectInstWithICmp(si, ici))
				return result;
		}

		if (let v = FoldSelectBitTest(si, condVal, trueVal, falseVal, mBuilder, mSQ))
			return ReplaceInstUsesWith(si, v);

		if (let add = FoldAddSubSelect(si, mBuilder))
			return add;
		if (let add = FoldOverflowingAddSubSelect(si, mBuilder))
			return add;
		if (let or = FoldSetClearBits(si, mBuilder))
			return or;
		if (let mul = FoldSelectZeroOrFixedOp(si, this))
			return mul;

		// Turn (select C, (op X, Y), (op X, Z)) -> (op X, (select C, Y, Z))
		let ti = trueVal as Instruction;
		let fi = falseVal as Instruction;
		if ((ti != null) && (fi != null) && (ti.mOpcode == fi.mOpcode))
		{
			if (let iv = FoldSelectOpOp(si, ti, fi))
				return iv;
		}

		if (let inst = FoldSelectExtConst(si))
			return inst;

		if (let inst = FoldSelectWithSRem(si, this, mBuilder))
			return inst;

		// Fold (select C, (gep Ptr, Idx), Ptr) -> (gep Ptr, (select C, Idx, 0))
		// Fold (select C, Ptr, (gep Ptr, Idx)) -> (gep Ptr, (select C, 0, Idx))
		GetElementPtrInst SelectGepWithBase(GetElementPtrInst gep, Value baseValue, bool swap)
		{
			let ptr = gep.GetOperand(0);
			if ((gep.NumOperands != 2) || (gep.GetOperand(0) != baseValue) || !gep.HasOneUse)
				return null;
			let idx = gep.GetOperand(1);
			if (condVal.mType.IsVector && !idx.mType.IsVector)
				return null;
			let elementType = gep.GEPSourceType;
			var newT = idx;
			Value newF = Constant.NullValue(idx.mType);
			if (swap)
				Swap!(newT, newF);
			let newSI = mBuilder.CreateSelect(condVal, newT, newF, scope $"{si.Name}.idx", si);
			return GetElementPtrInst.Create(elementType, ptr, scope Value[](newSI), gep.GEPFlags);
		}
		if (let trueGep = trueVal as GetElementPtrInst)
		{
			if (let newGep = SelectGepWithBase(trueGep, falseVal, false))
				return newGep;
		}
		if (let falseGep = falseVal as GetElementPtrInst)
		{
			if (let newGep = SelectGepWithBase(falseGep, trueVal, true))
				return newGep;
		}

		// See if we can fold the select into one of our operands.
		if (selType.IsIntOrIntVector || selType.IsFPOrFPVector)
		{
			if (let foldI = FoldSelectIntoOp(si, trueVal, falseVal))
				return foldI;

			Value lhs = null;
			Value rhs = null;
			Opcode castOp = default;
			let spr = ValueTracking.MatchSelectPattern(si, ref lhs, ref rhs, &castOp);
			SelectPatternFlavor spf = spr.mFlavor;
			if (spf != 0)
			{
				Value lhs2 = null;
				Value rhs2 = null;
				{
					SelectPatternFlavor spf2 = ValueTracking.MatchSelectPattern(lhs, ref lhs2, ref rhs2).mFlavor;
					if (spf2 != 0)
					{
						if (let r = FoldSPFofSPF((Instruction)lhs, spf2, lhs2, rhs2, si, spf, rhs))
							return r;
					}
				}
				{
					SelectPatternFlavor spf2 = ValueTracking.MatchSelectPattern(rhs, ref lhs2, ref rhs2).mFlavor;
					if (spf2 != 0)
					{
						if (let r = FoldSPFofSPF((Instruction)rhs, spf2, lhs2, rhs2, si, spf, lhs))
							return r;
					}
				}
			}

			if (SelectPatternResult.IsMinOrMax(spf))
			{
				// Canonicalize so that
				// - type casts are outside select patterns.
				// - float clamp is transformed to min/max pattern
				bool isCastNeeded = lhs.mType != selType;
				let cmpLHS = ((CmpInst)condVal).GetOperand(0);
				let cmpRHS = ((CmpInst)condVal).GetOperand(1);
				if (isCastNeeded || (lhs.mType.IsFPOrFPVector && (((cmpLHS != lhs) && (cmpLHS != rhs)) || ((cmpRHS != lhs) && (cmpRHS != rhs)))))
				{
					CmpPredicate minMaxPred = GetMinMaxPred(spf, spr.mOrdered);

					Value cmp = null;
					if (minMaxPred.IsInt)
						cmp = mBuilder.CreateICmp(minMaxPred, lhs, rhs);
					else
						cmp = mBuilder.CreateFCmpFMF(minMaxPred, lhs, rhs, (Instruction)si.GetOperand(0));

					let newSI = mBuilder.CreateSelect(cmp, lhs, rhs, si.Name, si);
					if (!isCastNeeded)
						return ReplaceInstUsesWith(si, newSI);

					let newCast = mBuilder.CreateCast(castOp, newSI, selType);
					return ReplaceInstUsesWith(si, newCast);
				}
			}
		}

		// See if we can fold the select into a phi node if the condition is a select.
		if (let pn = si.GetOperand(0) as PHINode)
		{
			if (let nv = FoldOpIntoPhi(si, pn))
				return nv;
		}

		if (let trueSI = AsSelectInst(trueVal))
		{
			if (trueSI.GetOperand(0).mType == condVal.mType)
			{
				// Fold nested selects if the inner condition can be implied by the outer
				// condition.
				if (let v = SimplifyNestedSelectsUsingImpliedCond(trueSI, condVal, true, mLayout))
					return ReplaceOperand(si, 1, v);

				// select(C0, select(C1, a, b), b) -> select(C0&C1, a, b)
				// We choose this as normal form to enable folding on the And and
				// shortening paths for the values (this helps getUnderlyingObjects() for
				// example).
				if ((trueSI.GetOperand(2) == falseVal) && trueSI.HasOneUse)
				{
					let and = mBuilder.CreateLogicalAnd(condVal, trueSI.GetOperand(0));
					ReplaceOperand(si, 0, and);
					ReplaceOperand(si, 1, trueSI.GetOperand(1));
					return si;
				}
			}
		}
		if (let falseSI = AsSelectInst(falseVal))
		{
			if (falseSI.GetOperand(0).mType == condVal.mType)
			{
				// Fold nested selects if the inner condition can be implied by the outer
				// condition.
				if (let v = SimplifyNestedSelectsUsingImpliedCond(falseSI, condVal, false, mLayout))
					return ReplaceOperand(si, 2, v);

				// select(C0, a, select(C1, a, b)) -> select(C0|C1, a, b)
				if ((falseSI.GetOperand(1) == trueVal) && falseSI.HasOneUse)
				{
					let or = mBuilder.CreateLogicalOr(condVal, falseSI.GetOperand(0));
					ReplaceOperand(si, 0, or);
					ReplaceOperand(si, 2, falseSI.GetOperand(2));
					return si;
				}
			}
		}

		// Try to simplify a binop sandwiched between 2 selects with the same
		// condition. This is not valid for div/rem because the select might be
		// preventing a division-by-zero.
		// TODO: A div/rem restriction is conservative; use something like
		//       isSafeToSpeculativelyExecute().
		// select(C, binop(select(C, X, Y), W), Z) -> select(C, binop(X, W), Z)
		Instruction trueBO = null;
		if (Match(trueVal, m_OneUse(m_BinOp(ref trueBO))) && !trueBO.IsIntDivRem)
		{
			if (let trueBOSI = AsSelectInst(trueBO.GetOperand(0)))
			{
				if (trueBOSI.GetOperand(0) == condVal)
				{
					ReplaceOperand(trueBO, 0, trueBOSI.GetOperand(1));
					mWorklist.Push(trueBO);
					return si;
				}
			}
			if (let trueBOSI = AsSelectInst(trueBO.GetOperand(1)))
			{
				if (trueBOSI.GetOperand(0) == condVal)
				{
					ReplaceOperand(trueBO, 1, trueBOSI.GetOperand(1));
					mWorklist.Push(trueBO);
					return si;
				}
			}
		}

		// select(C, Z, binop(select(C, X, Y), W)) -> select(C, Z, binop(Y, W))
		Instruction falseBO = null;
		if (Match(falseVal, m_OneUse(m_BinOp(ref falseBO))) && !falseBO.IsIntDivRem)
		{
			if (let falseBOSI = AsSelectInst(falseBO.GetOperand(0)))
			{
				if (falseBOSI.GetOperand(0) == condVal)
				{
					ReplaceOperand(falseBO, 0, falseBOSI.GetOperand(2));
					mWorklist.Push(falseBO);
					return si;
				}
			}
			if (let falseBOSI = AsSelectInst(falseBO.GetOperand(1)))
			{
				if (falseBOSI.GetOperand(0) == condVal)
				{
					ReplaceOperand(falseBO, 1, falseBOSI.GetOperand(2));
					mWorklist.Push(falseBO);
					return si;
				}
			}
		}

		Value notCond = null;
		if (Match(condVal, m_Not(m_Value(ref notCond))) && !InstCombiner.ShouldAvoidAbsorbingNotIntoSelect(si))
		{
			ReplaceOperand(si, 0, notCond);
			si.SwapOperands(1, 2);
			si.SwapProfMetadata();
			return si;
		}

		if (let inst = FoldVectorSelect(si))
			return inst;

		// If we can compute the condition, there's no need for a select.
		// Like the above fold, we are attempting to reduce compile-time cost by
		// putting this fold here with limitations rather than in InstSimplify.
		// The motivation for this call into value tracking is to take advantage of
		// the assumption cache, so make sure that is populated.
		if (!condVal.mType.IsVector && !mAssumptions.IsEmpty)
		{
			var known = KnownBits(1);
			ComputeKnownBits(condVal, ref known, si);
			if (known.mOne.IsOne)
				return ReplaceInstUsesWith(si, trueVal);
			if (known.mZero.IsOne)
				return ReplaceInstUsesWith(si, falseVal);
		}

		if (let bitCastSel = FoldSelectCmpBitcasts(si, mBuilder))
			return bitCastSel;

		// Simplify selects that test the returned flag of cmpxchg instructions.
		if (let v = FoldSelectCmpXchg(si))
			return ReplaceInstUsesWith(si, v);

		if (let select = FoldSelectBinOpIdentity(si, mLibrary, this))
			return select;

		if (let funnel = FoldSelectFunnelShift(si, mBuilder))
			return funnel;

		if (let copysign = FoldSelectToCopysign(si, mBuilder))
			return copysign;

		if (let pn = FoldSelectToPhi(si, mTree, mBuilder))
			return ReplaceInstUsesWith(si, pn);

		if (let v = FoldRoundUpIntegerWithPow2Alignment(si, mBuilder))
			return ReplaceInstUsesWith(si, v);

		if (let v = FoldSelectIntoAddConstant(si, mBuilder))
			return ReplaceInstUsesWith(si, v);

		// select(mask, mload(ptr,mask,0), 0) -> mload(ptr,mask,0)
		// Load inst is intentionally not checked for hasOneUse()
		if (Match(falseVal, m_Zero()) &&
			(Match(trueVal, m_MaskedLoad(m_Value(), m_Specific(condVal), m_CombineOr(m_Undef(), m_Zero()))) ||
			Match(trueVal, m_MaskedGather(m_Value(), m_Specific(condVal), m_CombineOr(m_Undef(), m_Zero())))))
		{
			let maskedInst = (CallBase)trueVal;
			if (maskedInst.GetOperand(2) is UndefValue)
				maskedInst.SetOperand(2, falseVal);
			return ReplaceInstUsesWith(si, maskedInst);
		}

		Value mask = null;
		if (Match(trueVal, m_Zero()) &&
			(Match(falseVal, m_MaskedLoad(m_Value(), m_Value(ref mask), m_CombineOr(m_Undef(), m_Zero()))) ||
			Match(falseVal, m_MaskedGather(m_Value(), m_Value(ref mask), m_CombineOr(m_Undef(), m_Zero())))) && (condVal.mType == mask.mType))
		{
			// We can remove the select by ensuring the load zeros all lanes the
			// select would have.  We determine this by proving there is no overlap
			// between the load and select masks.
			// (i.e (load_mask & select_mask) == 0 == no overlap)
			bool canMergeSelectIntoLoad = false;
			if (let v = InstructionSimplify.SimplifyAndInst(condVal, mask, mSQ.GetWithInstruction(si)))
				canMergeSelectIntoLoad = Match(v, m_Zero());

			if (canMergeSelectIntoLoad)
			{
				let maskedInst = (CallBase)falseVal;
				if (maskedInst.GetOperand(2) is UndefValue)
					maskedInst.SetOperand(2, trueVal);
				return ReplaceInstUsesWith(si, maskedInst);
			}
		}

		if (let inst = FoldSelectOfSymmetricSelect(si, mBuilder))
			return inst;

		if (let inst = FoldNestedSelects(si, mBuilder))
			return inst;

		// Match logical variants of the pattern,
		// and transform them iff that gets rid of inversions.
		//   (~x) | y  -->  ~(x & (~y))
		//   (~x) & y  -->  ~(x | (~y))
		if (SinkNotIntoOtherHandOfLogicalOp(si))
			return si;

		if (let inst = FoldBitCeil(si, mBuilder, this))
			return inst;

		if (let inst = FoldSelectToCmp(si))
			return inst;

		if (let inst = FoldSelectEqualityTest(si))
			return inst;

		// Fold:
		// (select A && B, T, F) -> (select A, (select B, T, F), F)
		// (select A || B, T, F) -> (select A, T, (select B, T, F))
		// if (select B, T, F) is foldable.
		// TODO: preserve FMF flags
		Instruction FoldSelectWithAndOrCond(bool isAnd, Value a, Value b)
		{
			if (let v = InstructionSimplify.SimplifySelectInst(b, trueVal, falseVal, mSQ.GetWithInstruction(si)))
			{
				let newTrueVal = isAnd ? v : trueVal;
				let newFalseVal = isAnd ? falseVal : v;

				// If the True and False values don't change, then preserve the branch
				// metadata of the original select as the net effect of this change is to
				// simplify the conditional.
				Instruction mdFrom = null;
				if ((newTrueVal == trueVal) && (newFalseVal == falseVal))
					mdFrom = si;
				return Instruction.CreateSelect(a, newTrueVal, newFalseVal, "", null, mdFrom);
			}

			// Is (select B, T, F) a SPF?
			if (condVal.HasOneUse && selType.IsIntOrIntVector)
			{
				if (let cmp = AsICmpInst(b))
				{
					if (let v = CanonicalizeSPF(cmp, trueVal, falseVal, this))
						return Instruction.CreateSelect(a, isAnd ? v : trueVal, isAnd ? falseVal : v);
				}
			}

			return null;
		}

		Value lhs = null;
		Value rhs = null;
		if (Match(condVal, m_And(m_Value(ref lhs), m_Value(ref rhs))))
		{
			if (let inst = FoldSelectWithAndOrCond(true, lhs, rhs))
				return inst;
			if (let inst = FoldSelectWithAndOrCond(true, rhs, lhs))
				return inst;
		}
		else if (Match(condVal, m_Or(m_Value(ref lhs), m_Value(ref rhs))))
		{
			if (let inst = FoldSelectWithAndOrCond(false, lhs, rhs))
				return inst;
			if (let inst = FoldSelectWithAndOrCond(false, rhs, lhs))
				return inst;
		}
		else
		{
			// We cannot swap the operands of logical and/or.
			// TODO: Can we swap the operands by inserting a freeze?
			if (Match(condVal, m_LogicalAnd(m_Value(ref lhs), m_Value(ref rhs))))
			{
				if (let inst = FoldSelectWithAndOrCond(true, lhs, rhs))
					return inst;
			}
			else if (Match(condVal, m_LogicalOr(m_Value(ref lhs), m_Value(ref rhs))))
			{
				if (let inst = FoldSelectWithAndOrCond(false, lhs, rhs))
					return inst;
			}
		}

		// select Cond, !X, X -> xor Cond, X
		if ((condVal.mType == si.mType) && ValueTracking.IsKnownInversion(falseVal, trueVal))
			return Instruction.CreateXor(condVal, falseVal);

		// For vectors, this transform is only safe if the simplification does not
		// look through any lane-crossing operations. For now, limit to scalars only.
		if (selType.IsInteger && ((!(trueVal is Constant)) || (!(falseVal is Constant))))
		{
			// Try to simplify select arms based on KnownBits implied by the condition.
			let cc = scope CondContext(condVal);
			FindValuesAffectedByCondition(condVal, false, scope [&] (v) =>
				{
					cc.mAffectedValues.Add(v);
				});
			let q = mSQ.GetWithInstruction(si).GetWithCondContext(cc);
			if (!cc.mAffectedValues.IsEmpty)
			{
				if ((!(trueVal is Constant)) && HasAffectedValue(trueVal, cc.mAffectedValues, 0))
				{
					let known = ValueTracking.ComputeKnownBits(trueVal, q);
					if (known.IsConstant)
						return ReplaceOperand(si, 1, ConstantInt.Get(selType, known.Constant));
				}

				cc.mInvert = true;
				if ((!(falseVal is Constant)) && HasAffectedValue(falseVal, cc.mAffectedValues, 0))
				{
					let known = ValueTracking.ComputeKnownBits(falseVal, q);
					if (known.IsConstant)
						return ReplaceOperand(si, 2, ConstantInt.Get(selType, known.Constant));
				}
			}
		}

		// select (trunc nuw X to i1), X, Y --> select (trunc nuw X to i1), 1, Y
		// select (trunc nuw X to i1), Y, X --> select (trunc nuw X to i1), Y, 0
		// select (trunc nsw X to i1), X, Y --> select (trunc nsw X to i1), -1, Y
		// select (trunc nsw X to i1), Y, X --> select (trunc nsw X to i1), Y, 0
		Value trunc = null;
		if (Match(condVal, m_NUWTrunc(m_Value(ref trunc))) && (!(trunc is Constant)))
		{
			if (trueVal == trunc)
				return ReplaceOperand(si, 1, ConstantInt.Get(trueVal.mType, 1));
			if (falseVal == trunc)
				return ReplaceOperand(si, 2, ConstantInt.Get(falseVal.mType, 0));
		}
		if (Match(condVal, m_NSWTrunc(m_Value(ref trunc))) && (!(trunc is Constant)))
		{
			if (trueVal == trunc)
				return ReplaceOperand(si, 1, Constant.AllOnesValue(trueVal.mType));
			if (falseVal == trunc)
				return ReplaceOperand(si, 2, ConstantInt.Get(falseVal.mType, 0));
		}

		Value maskedLoadPtr = null;
		if (Match(trueVal, m_OneUse(m_MaskedLoad(m_Value(ref maskedLoadPtr), m_Specific(condVal), m_Value()))))
			return ReplaceInstUsesWith(si,
				mBuilder.CreateMaskedLoad(trueVal.mType, maskedLoadPtr, Math.Max(((CallBase)trueVal).GetParamAlign(0), 1), condVal, falseVal));

		// Canonicalize sign function ashr pattern: select (icmp slt X, 1), ashr X,
		// bitwidth-1, 1 -> scmp(X, 0)
		// Also handles: select (icmp sgt X, 0), 1, ashr X, bitwidth-1 -> scmp(X, 0)
		int bitWidth = si.mType.ScalarSizeInBits;
		SameSignPredicate pred = .();
		Value cmpLHS = null;
		Value cmpRHS = null;

		// Canonicalize sign function ashr patterns:
		// select (icmp slt X, 1), ashr X, bitwidth-1, 1 -> scmp(X, 0)
		// select (icmp sgt X, 0), 1, ashr X, bitwidth-1 -> scmp(X, 0)
		if (Match(si, m_Select(m_ICmp(ref pred, m_Value(ref cmpLHS), m_Value(ref cmpRHS)), m_Value(ref trueVal), m_Value(ref falseVal))) &&
			(((pred == CmpPredicate.ISLT) && Match(cmpRHS, m_One()) &&
			Match(trueVal, m_AShr(m_Specific(cmpLHS), m_SpecificInt((uint64)(bitWidth - 1)))) && Match(falseVal, m_One())) ||
			((pred == CmpPredicate.ISGT) && Match(cmpRHS, m_Zero()) && Match(trueVal, m_One()) &&
			Match(falseVal, m_AShr(m_Specific(cmpLHS), m_SpecificInt((uint64)(bitWidth - 1)))))))
		{
			let scmp = Intrinsic.Get(IntrinsicID.Scmp).Declare(si.Module, params scope IRType[](si.mType, si.mType));
			return CallBase.Create(scmp, scope Value[](cmpLHS, ConstantInt.Get(si.mType, 0)));
		}

		return null;
	}
}
