// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineAddSub.cpp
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
	/// Coefficient of a floating-point addend. That of an individual addend is mostly 1 or -1, which is kept as an integer.
	struct FAddendCoef
	{
		bool mIsFP;
		int mInt;
		APFloat mFP;

		public this()
		{
			mIsFP = false;
			mInt = 0;
			mFP = default;
		}

		public void Set(int value) mut
		{
			mIsFP = false;
			mInt = value;
		}

		public void Set(APFloat value) mut
		{
			mIsFP = true;
			mFP = value;
		}

		public bool IsZero => mIsFP ? mFP.IsZero : (mInt == 0);
		public bool IsOne => !mIsFP && (mInt == 1);
		public bool IsTwo => !mIsFP && (mInt == 2);
		public bool IsMinusOne => !mIsFP && (mInt == -1);
		public bool IsMinusTwo => !mIsFP && (mInt == -2);

		APFloat As(FloatKind kind) => mIsFP ? mFP : APFloat.FromInt(kind, APInt(64, (uint64)mInt), true);

		public void Add(FAddendCoef other) mut
		{
			if (!mIsFP && !other.mIsFP)
				mInt += other.mInt;
			else
			{
				let kind = mIsFP ? mFP.mKind : other.mFP.mKind;
				Set(As(kind).Add(other.As(kind)));
			}
		}

		public void Multiply(FAddendCoef other) mut
		{
			if (other.IsOne)
				return;
			if (other.IsMinusOne)
				Negate();
			else if (!mIsFP && !other.mIsFP)
				mInt *= other.mInt;
			else
			{
				let kind = mIsFP ? mFP.mKind : other.mFP.mKind;
				Set(As(kind).Mul(other.As(kind)));
			}
		}

		public void Negate() mut
		{
			if (mIsFP)
				mFP = -mFP;
			else
				mInt = -mInt;
		}

		public Value GetValue(IRType type) => mIsFP ? ConstantFP.Get(type, mFP) : ConstantFP.Get(type, (double)mInt);
	}

	/// FAddend is used to represent floating-point addend. An addend is
	/// represented as <C, V>, where the V is a symbolic value, and C is a
	/// constant coefficient. A constant addend is represented as <C, 0>.
	struct FAddend
	{
		public this()
		{
			mVal = null;
			mCoeff = .();
		}

		public void Add(FAddend other) mut => mCoeff.Add(other.mCoeff);

		public Value SymVal => mVal;

		public FAddendCoef Coef => mCoeff;

		public bool IsConstant => mVal == null;

		public bool IsZero => mCoeff.IsZero;

		public void Set(int coefficient, Value v) mut
		{
			mCoeff.Set(coefficient);
			mVal = v;
		}

		public void Set(APFloat coefficient, Value v) mut
		{
			mCoeff.Set(coefficient);
			mVal = v;
		}

		public void Set(ConstantFP coefficient, Value v) mut
		{
			mCoeff.Set(coefficient.mValue);
			mVal = v;
		}

		public void Negate() mut
		{
			mCoeff.Negate();
		}

		public void Scale(FAddendCoef scaleAmt) mut
		{
			mCoeff.Multiply(scaleAmt);
		}
		// This addend has the value of "Coeff * Val".
		public Value mVal;
		public FAddendCoef mCoeff;

		// The definition of <Val>     Addends
		// =========================================
		//  A + B                     <1, A>, <1,B>
		//  A - B                     <1, A>, <1,B>
		//  0 - B                     <-1, B>
		//  C * A,                    <C, A>
		//  A + C                     <1, A> <C, NULL>
		//  0 +/- 0                   <0, NULL> (corner case)
		//
		// Legend: A and B are not constant, C is constant
		public static int DrillValueDownOneStep(Value val, ref FAddend addend0, ref FAddend addend1)
		{
			let inst = val as Instruction;
			if (inst == null)
				return 0;

			Opcode opcode = inst.mOpcode;

			if ((opcode == .FAdd) || (opcode == .FSub))
			{
				var opnd0 = inst.GetOperand(0);
				var opnd1 = inst.GetOperand(1);
				let c0 = opnd0 as ConstantFP;
				let c1 = opnd1 as ConstantFP;
				if ((c0 != null) && c0.mValue.IsZero)
					opnd0 = null;

				if ((c1 != null) && c1.mValue.IsZero)
					opnd1 = null;

				if (opnd0 != null)
				{
					if (c0 == null)
						addend0.Set(1, opnd0);
					else
						addend0.Set(c0, null);
				}

				if (opnd1 != null)
				{
					let addend = (opnd0 != null) ? &addend1 : &addend0;
					if (c1 == null)
						addend.Set(1, opnd1);
					else
						addend.Set(c1, null);
					if (opcode == .FSub)
						addend.Negate();
				}

				if ((opnd0 != null) || (opnd1 != null))
					return ((opnd0 != null) && (opnd1 != null)) ? 2 : 1;

				// Both operands are zero. Weird!
				addend0.Set(APFloat.Zero(c0.mValue.mKind), null);
				return 1;
			}

			if (inst.mOpcode == .FMul)
			{
				let v0 = inst.GetOperand(0);
				let v1 = inst.GetOperand(1);
				if (let c = v0 as ConstantFP)
				{
					addend0.Set(c, v1);
					return 1;
				}

				if (let c = v1 as ConstantFP)
				{
					addend0.Set(c, v0);
					return 1;
				}
			}

			return 0;
		}

		// Try to break *this* addend into two addends. e.g. Suppose this addend is
		// <2.3, V>, and V = X + Y, by calling this function, we obtain two addends,
		// i.e. <2.3, X> and <2.3, Y>.
		public int DrillAddendDownOneStep(ref FAddend addend0, ref FAddend addend1)
		{
			if (IsConstant)
				return 0;

			int breakNum = FAddend.DrillValueDownOneStep(mVal, ref addend0, ref addend1);
			if ((breakNum == 0) || mCoeff.IsOne)
				return breakNum;

			addend0.Scale(mCoeff);

			if (breakNum == 2)
				addend1.Scale(mCoeff);

			return breakNum;
		}
	}

	/// FAddCombine is the class for optimizing an unsafe fadd/fsub along
	/// with its neighboring at most two instructions.
	///
	class FAddCombine
	{
		public this(FoldingBuilder b)
		{
			mBuilder = b;
		}

		FoldingBuilder mBuilder;
		public Instruction mInstr = null;

		public Value Simplify(Instruction inst)
		{
			// Currently we are not able to handle vector type.
			if (inst.mType.IsVector)
				return null;

			// Save the instruction before calling other member-functions.
			mInstr = inst;

			FAddend opnd0 = .();
			FAddend opnd1 = .();
			FAddend opnd00 = .();
			FAddend opnd01 = .();
			FAddend opnd10 = .();
			FAddend opnd11 = .();

			int opndNum = FAddend.DrillValueDownOneStep(inst, ref opnd0, ref opnd1);

			// Step 1: Expand the 1st addend into Opnd0_0 and Opnd0_1.
			int opnd0ExpNum = 0;
			int opnd1ExpNum = 0;

			if (!opnd0.IsConstant)
				opnd0ExpNum = opnd0.DrillAddendDownOneStep(ref opnd00, ref opnd01);

			// Step 2: Expand the 2nd addend into Opnd1_0 and Opnd1_1.
			if ((opndNum == 2) && !opnd1.IsConstant)
				opnd1ExpNum = opnd1.DrillAddendDownOneStep(ref opnd10, ref opnd11);

			// Step 3: Try to optimize Opnd0_0 + Opnd0_1 + Opnd1_0 + Opnd1_1
			if ((opnd0ExpNum != 0) && (opnd1ExpNum != 0))
			{
				let allOpnds = scope List<FAddend*>();
				allOpnds.Add(&opnd00);
				allOpnds.Add(&opnd10);
				if (opnd0ExpNum == 2)
					allOpnds.Add(&opnd01);
				if (opnd1ExpNum == 2)
					allOpnds.Add(&opnd11);

				// Compute instruction quota. We should save at least one instruction.
				int instQuota = 0;

				let v0 = inst.GetOperand(0);
				let v1 = inst.GetOperand(1);
				instQuota = (((!(v0 is Constant)) && v0.HasOneUse) && ((!(v1 is Constant)) && v1.HasOneUse)) ? 2 : 1;

				if (let r = SimplifyFAdd(allOpnds, instQuota))
					return r;
			}

			if (opndNum != 2)
			{
				// The input instruction is : "I=0.0 +/- V". If the "V" were able to be
				// splitted into two addends, say "V = X - Y", the instruction would have
				// been optimized into "I = Y - X" in the previous steps.
				//
				let ce = opnd0.Coef;
				return ce.IsOne ? opnd0.SymVal : null;
			}

			// step 4: Try to optimize Opnd0 + Opnd1_0 [+ Opnd1_1]
			if (opnd1ExpNum != 0)
			{
				let allOpnds = scope List<FAddend*>();
				allOpnds.Add(&opnd0);
				allOpnds.Add(&opnd10);
				if (opnd1ExpNum == 2)
					allOpnds.Add(&opnd11);

				if (let r = SimplifyFAdd(allOpnds, 1))
					return r;
			}

			// step 5: Try to optimize Opnd1 + Opnd0_0 [+ Opnd0_1]
			if (opnd0ExpNum != 0)
			{
				let allOpnds = scope List<FAddend*>();
				allOpnds.Add(&opnd1);
				allOpnds.Add(&opnd00);
				if (opnd0ExpNum == 2)
					allOpnds.Add(&opnd01);

				if (let r = SimplifyFAdd(allOpnds, 1))
					return r;
			}

			return null;
		}

		public Value SimplifyFAdd(List<FAddend*> addends, int instrQuota)
		{
			int addendNum = addends.Count;

			// For saving intermediate results;
			int nextTmpIdx = 0;
			FAddend[3] tmpResult = .(.(), .(), .());

			// Simplified addends are placed <SimpVect>.
			let simpVect = scope List<FAddend*>();

			// The outer loop works on one symbolic-value at a time. Suppose the input
			// addends are : <a1, x>, <b1, y>, <a2, x>, <c1, z>, <b2, y>, ...
			// The symbolic-values will be processed in this order: x, y, z.
			for (int symIdx = 0; symIdx < addendNum; symIdx++)
			{
				let thisAddend = addends[symIdx];
				if (thisAddend == null)
				{
					// This addend was processed before.
					continue;
				}

				let val = thisAddend.SymVal;

				// If the resulting expr has constant-addend, this constant-addend is
				// desirable to reside at the top of the resulting expression tree. Placing
				// constant close to super-expr(s) will potentially reveal some
				// optimization opportunities in super-expr(s). Here we do not implement
				// this logic intentionally and rely on SimplifyAssociativeOrCommutative
				// call later.
				int startIdx = simpVect.Count;
				simpVect.Add(thisAddend);

				// The inner loop collects addends sharing same symbolic-value, and these
				// addends will be later on folded into a single addend. Following above
				// example, if the symbolic value "y" is being processed, the inner loop
				// will collect two addends "<b1,y>" and "<b2,Y>". These two addends will
				// be later on folded into "<b1+b2, y>".
				for (int sameSymIdx = symIdx + 1; sameSymIdx < addendNum; sameSymIdx++)
				{
					let t = addends[sameSymIdx];
					if ((t != null) && (t.SymVal == val))
					{
						// Set null such that next iteration of the outer loop will not process
						// this addend again.
						addends[sameSymIdx] = null;
						simpVect.Add(t);
					}
				}

				// If multiple addends share same symbolic value, fold them together.
				if ((startIdx + 1) != simpVect.Count)
				{
					let r = &tmpResult[nextTmpIdx++];
					*r = *simpVect[startIdx];
					for (int idx = startIdx + 1; idx < simpVect.Count; idx++)
						r.Add(*simpVect[idx]);

					// Pop all addends being folded and push the resulting folded addend.
					simpVect.Resize(startIdx);
					if (!r.IsZero)
						simpVect.Add(r);
				}
			}

			Value result = null;
			if (!simpVect.IsEmpty)
				result = CreateNaryFAdd(simpVect, instrQuota);
			else
			{
				// The addition is folded to 0.0.
				result = ConstantFP.Get(mInstr.mType, 0.0);
			}

			return result;
		}

		public Value CreateNaryFAdd(List<FAddend*> opnds, int instrQuota)
		{
			// Step 1: Check if the # of instructions needed exceeds the quota.
			int instrNeeded = CalcInstrNumber(opnds);
			if (instrNeeded > instrQuota)
				return null;

			// step 2: Emit the N-ary addition.
			// Note that at most three instructions are involved in Fadd-InstCombine: the
			// addition in question, and at most two neighboring instructions.
			// The resulting optimized addition should have at least one less instruction
			// than the original addition expression tree. This implies that the resulting
			// N-ary addition has at most two instructions, and we don't need to worry
			// about tree-height when constructing the N-ary addition.
			Value lastVal = null;
			bool lastValNeedNeg = false;

			// Iterate the addends, creating fadd/fsub using adjacent two addends.
			for (let opnd in opnds)
			{
				bool needNeg = false;
				let v = CreateAddendVal(*opnd, ref needNeg);
				if (lastVal == null)
				{
					lastVal = v;
					lastValNeedNeg = needNeg;
					continue;
				}

				if (lastValNeedNeg == needNeg)
				{
					lastVal = CreateFAdd(lastVal, v);
					continue;
				}

				if (lastValNeedNeg)
					lastVal = CreateFSub(v, lastVal);
				else
					lastVal = CreateFSub(lastVal, v);

				lastValNeedNeg = false;
			}

			if (lastValNeedNeg)
				lastVal = CreateFNeg(lastVal);

			return lastVal;
		}

		public Value CreateFSub(Value opnd0, Value opnd1)
		{
			let v = mBuilder.CreateFSub(opnd0, opnd1);
			if (let inst = v as Instruction)
				CreateInstPostProc(inst);
			return v;
		}

		public Value CreateFNeg(Value v)
		{
			let newV = mBuilder.CreateFNeg(v);
			if (let inst = newV as Instruction)
				CreateInstPostProc(inst);
			// fneg's don't receive instruction numbers.
			return newV;
		}

		public Value CreateFAdd(Value opnd0, Value opnd1)
		{
			let v = mBuilder.CreateFAdd(opnd0, opnd1);
			if (let inst = v as Instruction)
				CreateInstPostProc(inst);
			return v;
		}

		public Value CreateFMul(Value opnd0, Value opnd1)
		{
			let v = mBuilder.CreateFMul(opnd0, opnd1);
			if (let inst = v as Instruction)
				CreateInstPostProc(inst);
			return v;
		}

		public void CreateInstPostProc(Instruction newInstr)
		{
			newInstr.DebugLoc = mInstr.DebugLoc;

			// Propagate fast-math flags
			newInstr.SetFastMathFlags(mInstr.FastMathFlags);
		}

		// Return the number of instruction needed to emit the N-ary addition.
		// NOTE: Keep this function in sync with createAddendVal().
		public int CalcInstrNumber(List<FAddend*> opnds)
		{
			int opndNum = opnds.Count;
			int instrNeeded = opndNum - 1;

			// Adjust the number of instructions needed to emit the N-ary add.
			for (let opnd in opnds)
			{
				if (opnd.IsConstant)
					continue;

				// The constant check above is really for a few special constant
				// coefficients.
				if (opnd.SymVal is UndefValue)
					continue;

				let ce = opnd.Coef;
				// Let the addend be "c * x". If "c == +/-1", the value of the addend
				// is immediately available; otherwise, it needs exactly one instruction
				// to evaluate the value.
				if (!ce.IsMinusOne && !ce.IsOne)
					instrNeeded++;
			}
			return instrNeeded;
		}

		// Input Addend        Value           NeedNeg(output)
		// ================================================================
		// Constant C          C               false
		// <+/-1, V>           V               coefficient is -1
		// <2/-2, V>          "fadd V, V"      coefficient is -2
		// <C, V>             "fmul V, C"      false
		//
		// NOTE: Keep this function in sync with FAddCombine::calcInstrNumber.
		public Value CreateAddendVal(FAddend opnd, ref bool needNeg)
		{
			let coeff = opnd.Coef;

			if (opnd.IsConstant)
			{
				needNeg = false;
				return coeff.GetValue(mInstr.mType);
			}

			let opndVal = opnd.SymVal;

			if (coeff.IsMinusOne || coeff.IsOne)
			{
				needNeg = coeff.IsMinusOne;
				return opndVal;
			}

			if (coeff.IsTwo || coeff.IsMinusTwo)
			{
				needNeg = coeff.IsMinusTwo;
				return CreateFAdd(opndVal, opndVal);
			}

			needNeg = false;
			return CreateFMul(opndVal, coeff.GetValue(mInstr.mType));
		}
	}

	// Checks if any operand is negative and we can convert add to sub.
	// This function checks for following negative patterns
	//   ADD(XOR(OR(Z, NOT(C)), C)), 1) == NEG(AND(Z, C))
	//   ADD(XOR(AND(Z, C), C), 1) == NEG(OR(Z, ~C))
	//   XOR(AND(Z, C), (C + 1)) == NEG(OR(Z, ~C)) if C is even
	static Value CheckForNegativeOperand(Instruction inst, FoldingBuilder builder)
	{
		var lhs = inst.GetOperand(0);
		var rhs = inst.GetOperand(1);

		// This function creates 2 instructions to replace ADD, we need at least one
		// of LHS or RHS to have one use to ensure benefit in transform.
		if (!lhs.HasOneUse && !rhs.HasOneUse)
			return null;

		Value x = null;
		Value y = null;
		Value z = null;
		APInt c1 = default;
		APInt c2 = default;

		// if ONE is on other side, swap
		if (Match(rhs, m_Add(m_Value(ref x), m_One())))
			Swap!(lhs, rhs);

		if (Match(lhs, m_Add(m_Value(ref x), m_One())))
		{
			// if XOR on other side, swap
			if (Match(rhs, m_Xor(m_Value(ref y), m_APInt(ref c1))))
				Swap!(x, rhs);

			if (Match(x, m_Xor(m_Value(ref y), m_APInt(ref c1))))
			{
				// X = XOR(Y, C1), Y = OR(Z, C2), C2 = NOT(C1) ==> X == NOT(AND(Z, C1))
				// ADD(ADD(X, 1), RHS) == ADD(X, ADD(RHS, 1)) == SUB(RHS, AND(Z, C1))
				if (Match(y, m_Or(m_Value(ref z), m_APInt(ref c2))) && (c2 == (~c1)))
				{
					let newAnd = builder.CreateAnd(z, c1);
					return builder.CreateSub(rhs, newAnd, "sub");
				}
				else if (Match(y, m_And(m_Value(ref z), m_APInt(ref c2))) && (c1 == c2))
				{
					// X = XOR(Y, C1), Y = AND(Z, C2), C2 == C1 ==> X == NOT(OR(Z, ~C1))
					// ADD(ADD(X, 1), RHS) == ADD(X, ADD(RHS, 1)) == SUB(RHS, OR(Z, ~C1))
					let newOr = builder.CreateOr(z, ~c1);
					return builder.CreateSub(rhs, newOr, "sub");
				}
			}
		}

		// Restore LHS and RHS
		lhs = inst.GetOperand(0);
		rhs = inst.GetOperand(1);

		// if XOR is on other side, swap
		if (Match(rhs, m_Xor(m_Value(ref y), m_APInt(ref c1))))
			Swap!(lhs, rhs);

		// C2 is ODD
		// LHS = XOR(Y, C1), Y = AND(Z, C2), C1 == (C2 + 1) => LHS == NEG(OR(Z, ~C2))
		// ADD(LHS, RHS) == SUB(RHS, OR(Z, ~C2))
		if (Match(lhs, m_Xor(m_Value(ref y), m_APInt(ref c1))))
		{
			if (c1.CountTrailingZeros() == 0)
			{
				if (Match(y, m_And(m_Value(ref z), m_APInt(ref c2))) && (c1 == (c2 + APInt(c2.Width, 1))))
				{
					let newOr = builder.CreateOr(z, ~c2);
					return builder.CreateSub(rhs, newOr, "sub");
				}
			}
		}
		return null;
	}

	/// Wrapping flags may allow combining constants separated by an extend.
	static Instruction FoldNoWrapAdd(Instruction add, FoldingBuilder builder)
	{
		let op0 = add.GetOperand(0);
		let op1 = add.GetOperand(1);
		let ty = add.mType;
		Constant op1C = null;
		if (!Match(op1, m_Constant(ref op1C)))
			return null;

		// Try this match first because it results in an add in the narrow type.
		// (zext (X +nuw C2)) + C1 --> zext (X + (C2 + trunc(C1)))
		Value x = null;
		APInt c1 = default;
		APInt c2 = default;
		if (Match(op1, m_APInt(ref c1)) && Match(op0, m_ZExt(m_NUWAddLike(m_Value(ref x), m_APInt(ref c2)))) && c1.IsNegative &&
			c1.SGe(-c2.SExt(c1.Width)))
		{
			let newC = c2 + c1.Trunc(c2.Width);
			// If the smaller add will fold to zero, we don't need to check one use.
			if (newC.IsZero)
				return Instruction.CreateCast(.ZExt, x, ty);
			// Otherwise only do this if the existing zero extend will be removed.
			if (op0.HasOneUse)
				return Instruction.CreateCast(.ZExt, builder.CreateNUWAdd(x, ConstantInt.Get(x.mType, newC)), ty);
		}

		// More general combining of constants in the wide type.
		// (sext (X +nsw NarrowC)) + C --> (sext X) + (sext(NarrowC) + C)
		// or (zext nneg (X +nsw NarrowC)) + C --> (sext X) + (sext(NarrowC) + C)
		Constant narrowC = null;
		if (Match(op0, m_OneUse(m_SExtLike(m_NSWAddLike(m_Value(ref x), m_Constant(ref narrowC))))))
		{
			let wideC = builder.CreateSExt(narrowC, ty);
			let newC = builder.CreateAdd(wideC, op1C);
			let wideX = builder.CreateSExt(x, ty);
			return Instruction.CreateAdd(wideX, newC);
		}
		// (zext (X +nuw NarrowC)) + C --> (zext X) + (zext(NarrowC) + C)
		if (Match(op0, m_OneUse(m_ZExt(m_NUWAddLike(m_Value(ref x), m_Constant(ref narrowC))))))
		{
			let wideC = builder.CreateZExt(narrowC, ty);
			let newC = builder.CreateAdd(wideC, op1C);
			let wideX = builder.CreateZExt(x, ty);
			return Instruction.CreateAdd(wideX, newC);
		}
		return null;
	}

	// match variations of a^2 + 2*a*b + b^2
	//
	// to reuse the code between the FP and Int versions, the instruction OpCodes
	//  and constant types have been turned into template parameters.
	//
	// Mul2Rhs: The constant to perform the multiplicative equivalent of X*2 with;
	//  should be `m_SpecificFP(2.0)` for FP and `m_SpecificInt(1)` for Int
	//  (we're matching `X<<1` instead of `X*2` for Int)
	/// Matches a^2 + 2ab + b^2 in its variants.
	static bool MatchesSquareSum<T>(Instruction inst, bool isFP, T m2RHS, ref Value a, ref Value b) where T : IPattern
	{
		let mulOp = isFP ? Opcode.FMul : Opcode.Mul;
		let addOp = isFP ? Opcode.FAdd : Opcode.Add;
		let mul2Op = isFP ? Opcode.FMul : Opcode.Shl;

		// (a * a) + (((a * 2) + b) * b)
		if (Match(inst, m_c_BinOp(addOp, m_OneUse(m_BinOp(mulOp, m_Value(ref a), m_Deferred(ref a))),
			m_OneUse(m_c_BinOp(mulOp, m_c_BinOp(addOp, m_BinOp(mul2Op, m_Deferred(ref a), m2RHS), m_Value(ref b)), m_Deferred(ref b))))))
			return true;

		// ((a * b) * 2)  or ((a * 2) * b)
		// +
		// (a * a + b * b) or (b * b + a * a)
		return Match(inst, m_c_BinOp(addOp,
			m_CombineOr(m_OneUse(m_BinOp(mul2Op, m_BinOp(mulOp, m_Value(ref a), m_Value(ref b)), m2RHS)),
				m_OneUse(m_c_BinOp(mulOp, m_BinOp(mul2Op, m_Value(ref a), m2RHS), m_Value(ref b)))),
			m_OneUse(m_c_BinOp(addOp, m_BinOp(mulOp, m_Deferred(ref a), m_Deferred(ref a)), m_BinOp(mulOp, m_Deferred(ref b), m_Deferred(ref b))))));
	}

	// Matches multiplication expression Op * C where C is a constant. Returns the
	// constant value in C and the other operand in Op. Returns true if such a
	// match is found.
	static bool MatchMul(Value e, ref Value op, ref APInt c)
	{
		APInt ai = default;
		if (Match(e, m_Mul(m_Value(ref op), m_APInt(ref ai))))
		{
			c = ai;
			return true;
		}
		if (Match(e, m_Shl(m_Value(ref op), m_APInt(ref ai))))
		{
			c = APInt(ai.Width, 1);
			c = c.Shl(ai);
			return true;
		}
		return false;
	}

	// Matches remainder expression Op % C where C is a constant. Returns the
	// constant value in C and the other operand in Op. Returns the signedness of
	// the remainder operation in IsSigned. Returns true if such a match is
	// found.
	static bool MatchRem(Value e, ref Value op, ref APInt c, ref bool isSigned)
	{
		APInt ai = default;
		isSigned = false;
		if (Match(e, m_SRem(m_Value(ref op), m_APInt(ref ai))))
		{
			isSigned = true;
			c = ai;
			return true;
		}
		if (Match(e, m_URem(m_Value(ref op), m_APInt(ref ai))))
		{
			c = ai;
			return true;
		}
		if (Match(e, m_And(m_Value(ref op), m_APInt(ref ai))) && (ai + APInt(ai.Width, 1)).IsPowerOf2)
		{
			c = ai + APInt(ai.Width, 1);
			return true;
		}
		return false;
	}

	// Matches division expression Op / C with the given signedness as indicated
	// by IsSigned, where C is a constant. Returns the constant value in C and the
	// other operand in Op. Returns true if such a match is found.
	static bool MatchDiv(Value e, ref Value op, ref APInt c, bool isSigned)
	{
		APInt ai = default;
		if (isSigned && Match(e, m_SDiv(m_Value(ref op), m_APInt(ref ai))))
		{
			c = ai;
			return true;
		}
		if (!isSigned)
		{
			if (Match(e, m_UDiv(m_Value(ref op), m_APInt(ref ai))))
			{
				c = ai;
				return true;
			}
			if (Match(e, m_LShr(m_Value(ref op), m_APInt(ref ai))))
			{
				c = APInt(ai.Width, 1);
				c = c.Shl(ai);
				return true;
			}
		}
		return false;
	}

	// Returns whether C0 * C1 with the given signedness overflows.
	static bool MulWillOverflow(ref APInt c0, ref APInt c1, bool isSigned)
	{
		bool overflow = false;
		if (isSigned)
			c0.SMulOv(c1, out overflow);
		else
			c0.UMulOv(c1, out overflow);
		return overflow;
	}

	/// Fold
	///   (1 << NBits) - 1
	/// Into:
	///   ~(-(1 << NBits))
	/// Because a 'not' is better for bit-tracking analysis and other transforms
	/// than an 'add'. The new shl is always nsw, and is nuw if old `and` was.
	static Instruction CanonicalizeLowbitMask(Instruction inst, FoldingBuilder builder)
	{
		Value nBits = null;
		if (!Match(inst, m_Add(m_OneUse(m_Shl(m_One(), m_Value(ref nBits))), m_AllOnes())))
			return null;

		let minusOne = Constant.AllOnesValue(nBits.mType);
		let notMask = builder.CreateShl(minusOne, nBits, "notmask");
		// Be wary of constant folding.
		if (let bOp = AsBinaryOperator(notMask))
		{
			// Always NSW. But NUW propagates from `add`.
			bOp.SetHasNoSignedWrap();
			bOp.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap);
		}

		return Instruction.CreateNot(notMask, inst.Name);
	}

	static Instruction FoldToUnsignedSaturatedAdd(Instruction inst)
	{
		let ty = inst.mType;
		IRFunction GetUAddSat()
		{
			return Intrinsic.Get(IntrinsicID.UaddSat).Declare(inst.Module, params scope IRType[](ty));
		}

		// add (umin X, ~Y), Y --> uaddsat X, Y
		Value x = null;
		Value y = null;
		if (Match(inst, m_c_Add(m_c_UMin(m_Value(ref x), m_Not(m_Value(ref y))), m_Deferred(ref y))))
			return CallBase.Create(GetUAddSat(), scope Value[](x, y));

		// add (umin X, ~C), C --> uaddsat X, C
		APInt c = default;
		APInt notC = default;
		if (Match(inst, m_Add(m_UMin(m_Value(ref x), m_APInt(ref notC)), m_APInt(ref c))) && (c == (~notC)))
			return CallBase.Create(GetUAddSat(), scope Value[](x, ConstantInt.Get(ty, c)));

		return null;
	}

	// Transform:
	//  (add A, (shl (neg B), Y))
	//      -> (sub A, (shl B, Y))
	static Instruction CombineAddSubWithShlAddSub(FoldingBuilder builder, Instruction inst)
	{
		Value a = null;
		Value b = null;
		Value cnt = null;
		if (Match(inst, m_c_Add(m_OneUse(m_Shl(m_OneUse(m_Neg(m_Value(ref b))), m_Value(ref cnt))), m_Value(ref a))))
		{
			let newShl = builder.CreateShl(b, cnt);
			return Instruction.CreateSub(a, newShl);
		}
		return null;
	}

	/// Try to reduce signed division by power-of-2 to an arithmetic shift right.
	static Instruction FoldAddToAshr(Instruction add)
	{
		// Division must be by power-of-2, but not the minimum signed value.
		Value x = null;
		APInt divC = default;
		if ((!Match(add.GetOperand(0), m_SDiv(m_Value(ref x), m_Power2(ref divC)))) || divC.IsNegative)
			return null;

		// Rounding is done by adding -1 if the dividend (X) is negative and has any
		// low bits set. It recognizes two canonical patterns:
		// 1. For an 'ugt' cmp with the signed minimum value (SMIN), the
		//    pattern is: sext (icmp ugt (X & (DivC - 1)), SMIN).
		// 2. For an 'eq' cmp, the pattern's: sext (icmp eq X & (SMIN + 1), SMIN + 1).
		// Note that, by the time we end up here, if possible, ugt has been
		// canonicalized into eq.
		APInt maskC = default;
		APInt maskCCmp = default;
		SameSignPredicate pred = .();
		if (!Match(add.GetOperand(1), m_SExt(m_ICmp(ref pred, m_And(m_Specific(x), m_APInt(ref maskC)), m_APInt(ref maskCCmp)))))
			return null;

		if (((pred != CmpPredicate.IUGT) || !maskCCmp.IsSignedMin) && ((pred != CmpPredicate.IEQ) || (maskCCmp != maskC)))
			return null;

		let sMin = APInt.SignedMin(add.mType.ScalarSizeInBits);
		bool isMaskValid = (pred == CmpPredicate.IUGT) ? maskC == (sMin | (divC - APInt(divC.Width, 1))) : divC.IsValue(2) &&
			(maskC == (sMin + APInt(sMin.Width, 1)));
		if (!isMaskValid)
			return null;

		// (X / DivC) + sext ((X & (SMin | (DivC - 1)) >u SMin) --> X >>s log2(DivC)
		return Instruction.CreateAShr(x, ConstantInt.Get(add.mType, (uint64)divC.ExactLogBase2()));
	}

	/// This is a specialization of a more general transform from
	/// foldUsingDistributiveLaws. If that code can be made to work optimally
	/// for multi-use cases or propagating nsw/nuw, then we would not need this.
	static Instruction FactorizeMathWithShlOps(Instruction inst, FoldingBuilder builder)
	{
		// TODO: Also handle mul by doubling the shift amount?
		let op0 = AsBinaryOperator(inst.GetOperand(0));
		let op1 = AsBinaryOperator(inst.GetOperand(1));
		if ((op0 == null) || (op1 == null) || (!(op0.HasOneUse || op1.HasOneUse)))
			return null;

		Value x = null;
		Value y = null;
		Value shAmt = null;
		if ((!Match(op0, m_Shl(m_Value(ref x), m_Value(ref shAmt)))) || (!Match(op1, m_Shl(m_Value(ref y), m_Specific(shAmt)))))
			return null;

		// No-wrap propagates only when all ops have no-wrap.
		bool hasNSW = inst.HasNoSignedWrap && op0.HasNoSignedWrap && op1.HasNoSignedWrap;
		bool hasNUW = inst.HasNoUnsignedWrap && op0.HasNoUnsignedWrap && op1.HasNoUnsignedWrap;

		// add/sub (X << ShAmt), (Y << ShAmt) --> (add/sub X, Y) << ShAmt
		let newMath = builder.CreateBinOp(inst.mOpcode, x, y);
		if (let newI = AsBinaryOperator(newMath))
		{
			newI.SetHasNoSignedWrap(hasNSW);
			newI.SetHasNoUnsignedWrap(hasNUW);
		}
		let newShl = Instruction.CreateShl(newMath, shAmt);
		newShl.SetHasNoSignedWrap(hasNSW);
		newShl.SetHasNoUnsignedWrap(hasNUW);
		return newShl;
	}

	/// Reduce a sequence of masked half-width multiplies to a single multiply.
	/// ((XLow * YHigh) + (YLow * XHigh)) << HalfBits) + (XLow * YLow) --> X * Y
	static Instruction FoldBoxMultiply(Instruction inst)
	{
		int bitWidth = inst.mType.ScalarSizeInBits;
		// Skip the odd bitwidth types.
		if ((bitWidth & 0x1) != 0)
			return null;

		int halfBits = bitWidth >> 1;
		var halfMask = APInt.AllOnes(halfBits);

		// ResLo = (CrossSum << HalfBits) + (YLo * XLo)
		Value xLo = null;
		Value yLo = null;
		Value crossSum = null;
		// Require one-use on the multiply to avoid increasing the number of
		// multiplications.
		if (!Match(inst, m_c_Add(m_Shl(m_Value(ref crossSum), m_SpecificInt((uint64)halfBits)), m_OneUse(m_Mul(m_Value(ref yLo), m_Value(ref xLo))))))
			return null;

		// XLo = X & HalfMask
		// YLo = Y & HalfMask
		// TODO: Refactor with SimplifyDemandedBits or KnownBits known leading zeros
		// to enhance robustness
		Value x = null;
		Value y = null;
		if ((!Match(xLo, m_And(m_Value(ref x), m_SpecificInt(halfMask)))) || (!Match(yLo, m_And(m_Value(ref y), m_SpecificInt(halfMask)))))
			return null;

		// CrossSum = (X' * (Y >> Halfbits)) + (Y' * (X >> HalfBits))
		// X' can be either X or XLo in the pattern (and the same for Y')
		if (Match(crossSum, m_c_Add(m_c_Mul(m_LShr(m_Specific(y), m_SpecificInt((uint64)halfBits)), m_CombineOr(m_Specific(x), m_Specific(xLo))),
			m_c_Mul(m_LShr(m_Specific(x), m_SpecificInt((uint64)halfBits)), m_CombineOr(m_Specific(y), m_Specific(yLo))))))
			return Instruction.CreateMul(x, y);

		return null;
	}

	/// Eliminate an op from a linear interpolation (lerp) pattern.
	static Instruction FactorizeLerp(Instruction inst, FoldingBuilder builder)
	{
		Value x = null;
		Value y = null;
		Value z = null;
		if (!Match(inst, m_c_FAdd(m_OneUse(m_c_FMul(m_Value(ref y), m_OneUse(m_FSub(m_FPOne(), m_Value(ref z))))),
			m_OneUse(m_c_FMul(m_Value(ref x), m_Deferred(ref z))))))
			return null;

		// (Y * (1.0 - Z)) + (X * Z) --> Y + Z * (X - Y) [8 commuted variants]
		let xy = builder.CreateFSubFMF(x, y, inst);
		let mulZ = builder.CreateFMulFMF(z, xy, inst);
		return Instruction.CreateFAddFMF(y, mulZ, inst);
	}

	/// Factor a common operand out of fadd/fsub of fmul/fdiv.
	static Instruction FactorizeFAddFSub(Instruction inst, FoldingBuilder builder)
	{
		if (let lerp = FactorizeLerp(inst, builder))
			return lerp;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		if (!op0.HasOneUse || !op1.HasOneUse)
			return null;

		Value x = null;
		Value y = null;
		Value z = null;
		bool isFMul = false;
		if ((Match(op0, m_FMul(m_Value(ref x), m_Value(ref z))) && Match(op1, m_c_FMul(m_Value(ref y), m_Specific(z)))) ||
			(Match(op0, m_FMul(m_Value(ref z), m_Value(ref x))) && Match(op1, m_c_FMul(m_Value(ref y), m_Specific(z)))))
			isFMul = true;
		else if (Match(op0, m_FDiv(m_Value(ref x), m_Value(ref z))) && Match(op1, m_FDiv(m_Value(ref y), m_Specific(z))))
			isFMul = false;
		else
			return null;

		// (X * Z) + (Y * Z) --> (X + Y) * Z
		// (X * Z) - (Y * Z) --> (X - Y) * Z
		// (X / Z) + (Y / Z) --> (X + Y) / Z
		// (X / Z) - (Y / Z) --> (X - Y) / Z
		bool isFAdd = inst.mOpcode == .FAdd;
		let xy = isFAdd ? builder.CreateFAddFMF(x, y, inst) : builder.CreateFSubFMF(x, y, inst);

		// Bail out if we just created a denormal constant.
		// TODO: This is copied from a previous implementation. Is it necessary?
		APFloat c = default;
		if (Match(xy, m_APFloat(ref c)) && !c.IsNormal)
			return null;

		return isFMul ? Instruction.CreateFMulFMF(xy, z, inst) : Instruction.CreateFDivFMF(xy, z, inst);
	}

	static Instruction FoldSubOfMinMax(Instruction inst, FoldingBuilder builder)
	{
		var op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = inst.mType;
		let minMax = AsMinMaxIntrinsic(op1);
		if (minMax == null)
			return null;

		// sub(add(X,Y), s/umin(X,Y)) --> s/umax(X,Y)
		// sub(add(X,Y), s/umax(X,Y)) --> s/umin(X,Y)
		var x = minMax.GetOperand(0);
		var y = minMax.GetOperand(1);
		if (Match(op0, m_c_Add(m_Specific(x), m_Specific(y))) && (op0.HasOneUse || op1.HasOneUse))
		{
			IntrinsicID invID = minMax.IntrinsicID.InverseMinMax;
			let f = Intrinsic.Get(invID).Declare(inst.Module, params scope IRType[](ty));
			return CallBase.Create(f, scope Value[](x, y));
		}

		// sub(add(X,Y),umin(Y,Z)) --> add(X,usub.sat(Y,Z))
		// sub(add(X,Z),umin(Y,Z)) --> add(X,usub.sat(Z,Y))
		Value z = null;
		if (Match(op1, m_OneUse(m_UMin(m_Value(ref y), m_Value(ref z)))))
		{
			if (Match(op0, m_OneUse(m_c_Add(m_Specific(y), m_Value(ref x)))))
			{
				let uSub = builder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](y, z));
				return Instruction.CreateAdd(x, uSub);
			}
			if (Match(op0, m_OneUse(m_c_Add(m_Specific(z), m_Value(ref x)))))
			{
				let uSub = builder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](z, y));
				return Instruction.CreateAdd(x, uSub);
			}
		}

		// sub Op0, smin((sub nsw Op0, Z), 0) --> smax Op0, Z
		// sub Op0, smax((sub nsw Op0, Z), 0) --> smin Op0, Z
		if (minMax.IsSignedIntrinsic && Match(y, m_ZeroInt()) && Match(x, m_NSWSub(m_Specific(op0), m_Value(ref z))))
		{
			IntrinsicID invID = minMax.IntrinsicID.InverseMinMax;
			let f = Intrinsic.Get(invID).Declare(inst.Module, params scope IRType[](ty));
			return CallBase.Create(f, scope Value[](op0, z));
		}

		return null;
	}

	/// This eliminates floating-point negation in either 'fneg(X)' or
	/// 'fsub(-0.0, X)' form by combining into a constant operand.
	static Instruction FoldFNegIntoConstant(Instruction inst, DataLayout dl)
	{
		// This is limited with one-use because fneg is assumed better for
		// reassociation and cheaper in codegen than fmul/fdiv.
		// TODO: Should the m_OneUse restriction be removed?
		Instruction fNegOp = null;
		if (!Match(inst, m_FNeg(m_OneUse(m_Instruction(ref fNegOp)))))
			return null;

		Value x = null;
		Constant c = null;

		// Fold negation into constant operand.
		// -(X * C) --> X * (-C)
		if (Match(fNegOp, m_FMul(m_Value(ref x), m_Constant(ref c))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
			{
				let fNegF = inst.FastMathFlags;
				let opF = fNegOp.FastMathFlags;
				var fmf = FastMathFlags.UnionValue(fNegF, opF) | FastMathFlags.IntersectRewrite(fNegF, opF);
				fmf.NoInfs = fNegF.NoInfs && opF.NoInfs;
				return Instruction.CreateFMulFMF(x, negC, fmf);
			}
		}
		// -(X / C) --> X / (-C)
		if (Match(fNegOp, m_FDiv(m_Value(ref x), m_Constant(ref c))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
				return Instruction.CreateFDivFMF(x, negC, inst);
		}
		// -(C / X) --> (-C) / X
		if (Match(fNegOp, m_FDiv(m_Constant(ref c), m_Value(ref x))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
			{
				let fDiv = Instruction.CreateFDivFMF(negC, x, inst);

				// Intersect 'nsz' and 'ninf' because those special value exceptions may
				// not apply to the fdiv. Everything else propagates from the fneg.
				// TODO: We could propagate nsz/ninf from fdiv alone?
				let fmf = inst.FastMathFlags;
				let opFMF = fNegOp.FastMathFlags;
				fDiv.SetHasNoSignedZeros(fmf.NoSignedZeros && opFMF.NoSignedZeros);
				fDiv.SetHasNoInfs(fmf.NoInfs && opFMF.NoInfs);
				return fDiv;
			}
		}
		// With NSZ [ counter-example with -0.0: -(-0.0 + 0.0) != 0.0 + -0.0 ]:
		// -(X + C) --> -X + -C --> -C - X
		if (inst.HasNoSignedZeros && Match(fNegOp, m_FAdd(m_Value(ref x), m_Constant(ref c))))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, dl))
				return Instruction.CreateFSubFMF(negC, x, inst);
		}

		return null;
	}

	public Instruction FoldAddWithConstant(Instruction add)
	{
		let op0 = add.GetOperand(0);
		let op1 = add.GetOperand(1);
		let ty = add.mType;
		Constant op1C = null;
		if (!Match(op1, m_ImmConstant(ref op1C)))
			return null;

		if (let nv = FoldBinOpIntoSelectOrPhi(add))
			return nv;

		if (let foldedLogic = FoldBinOpSelectBinOp(add))
			return foldedLogic;

		Value x = null;
		Constant op00C = null;

		// add (sub C1, X), C2 --> sub (add C1, C2), X
		if (Match(op0, m_Sub(m_Constant(ref op00C), m_Value(ref x))))
			return Instruction.CreateSub(ConstantExpr.Add(op00C, op1C), x);

		Value y = null;

		// add (sub X, Y), -1 --> add (not Y), X
		if (Match(op0, m_OneUse(m_Sub(m_Value(ref x), m_Value(ref y)))) && Match(op1, m_AllOnes()))
			return Instruction.CreateAdd(mBuilder.CreateNot(y), x);

		// zext(bool) + C -> bool ? C + 1 : C
		if (Match(op0, m_ZExt(m_Value(ref x))) && (x.mType.ScalarSizeInBits == 1))
			return CreateSelectInstWithUnknownProfile(x, InstCombiner.AddOne(op1C), op1);
		// sext(bool) + C -> bool ? C - 1 : C
		if (Match(op0, m_SExt(m_Value(ref x))) && (x.mType.ScalarSizeInBits == 1))
			return CreateSelectInstWithUnknownProfile(x, InstCombiner.SubOne(op1C), op1);

		// ~X + C --> (C-1) - X
		if (Match(op0, m_Not(m_Value(ref x))))
		{
			// ~X + C has NSW and (C-1) won't oveflow => (C-1)-X can have NSW
			let cOne = ConstantInt.Get(op1C.mType, 1);
			bool willNotSOV = WillNotOverflowSignedSub(op1C, cOne, add);
			let res = Instruction.CreateSub(ConstantExpr.Sub(op1C, cOne), x);
			res.SetHasNoSignedWrap(add.HasNoSignedWrap && willNotSOV);
			return res;
		}

		// (iN X s>> (N - 1)) + 1 --> zext (X > -1)
		APInt c = default;
		int bitWidth = ty.ScalarSizeInBits;
		if (Match(op0, m_OneUse(m_AShr(m_Value(ref x), m_SpecificIntAllowPoison((uint64)(bitWidth - 1))))) && Match(op1, m_One()))
			return Instruction.CreateCast(.ZExt, mBuilder.CreateIsNotNeg(x, "isnotneg"), ty);

		if (!Match(op1, m_APInt(ref c)))
			return null;

		// (X | Op01C) + Op1C --> X + (Op01C + Op1C) iff the `or` is actually an `add`
		Constant op01C = null;
		if (Match(op0, m_DisjointOr(m_Value(ref x), m_ImmConstant(ref op01C))))
		{
			let newAdd = Instruction.CreateAdd(x, ConstantExpr.Add(op01C, op1C));
			newAdd.SetHasNoSignedWrap(add.HasNoSignedWrap && WillNotOverflowSignedAdd(op01C, op1C, add));
			newAdd.SetHasNoUnsignedWrap(add.HasNoUnsignedWrap);
			return newAdd;
		}

		// (X | C2) + C --> (X | C2) ^ C2 iff (C2 == -C)
		APInt c2 = default;
		if (Match(op0, m_Or(m_Value(), m_APInt(ref c2))) && (c2 == (-c)))
			return Instruction.CreateXor(op0, ConstantInt.Get(add.mType, c2));

		if (c.IsSignedMin)
		{
			// If wrapping is not allowed, then the addition must set the sign bit:
			// X + (signmask) --> X | signmask
			if (add.HasNoSignedWrap || add.HasNoUnsignedWrap)
				return Instruction.CreateOr(op0, op1);

			// If wrapping is allowed, then the addition flips the sign bit of LHS:
			// X + (signmask) --> X ^ signmask
			return Instruction.CreateXor(op0, op1);
		}

		// Is this add the last step in a convoluted sext?
		// add(zext(xor i16 X, -32768), -32768) --> sext X
		if (Match(op0, m_ZExt(m_Xor(m_Value(ref x), m_APInt(ref c2)))) && c2.IsSignedMin && (c2.SExt(ty.ScalarSizeInBits) == c))
			return Instruction.CreateCast(.SExt, x, ty);

		if (Match(op0, m_Xor(m_Value(ref x), m_APInt(ref c2))))
		{
			// (X ^ signmask) + C --> (X + (signmask ^ C))
			if (c2.IsSignedMin)
				return Instruction.CreateAdd(x, ConstantInt.Get(ty, c2 ^ c));

			// If X has no high-bits set above an xor mask:
			// add (xor X, LowMaskC), C --> sub (LowMaskC + C), X
			if (c2.IsMask)
			{
				let lhsKnown = ComputeKnownBits(x, add);
				if ((c2 | lhsKnown.mZero).IsAllOnes)
					return Instruction.CreateSub(ConstantInt.Get(ty, c2 + c), x);
			}

			// Look for a math+logic pattern that corresponds to sext-in-register of a
			// value with cleared high bits. Convert that into a pair of shifts:
			// add (xor X, 0x80), 0xF..F80 --> (X << ShAmtC) >>s ShAmtC
			// add (xor X, 0xF..F80), 0x80 --> (X << ShAmtC) >>s ShAmtC
			if (op0.HasOneUse && (c2 == (-c)))
			{
				int bitWidth = ty.ScalarSizeInBits;
				int shAmt = 0;
				if (c.IsPowerOf2)
					shAmt = (bitWidth - c.LogBase2) - 1;
				else if (c2.IsPowerOf2)
					shAmt = (bitWidth - c2.LogBase2) - 1;
				if ((shAmt != 0) && MaskedValueIsZero(x, APInt.HighBitsSet(bitWidth, shAmt), add))
				{
					let shAmtC = ConstantInt.Get(ty, (uint64)shAmt);
					let newShl = mBuilder.CreateShl(x, shAmtC, "sext");
					return Instruction.CreateAShr(newShl, shAmtC);
				}
			}
		}

		if (c.IsOne && op0.HasOneUse)
		{
			// add (sext i1 X), 1 --> zext (not X)
			// TODO: The smallest IR representation is (select X, 0, 1), and that would
			// not require the one-use check. But we need to remove a transform in
			// visitSelect and make sure that IR value tracking for select is equal or
			// better than for these ops.
			if (Match(op0, m_SExt(m_Value(ref x))) && (x.mType.ScalarSizeInBits == 1))
				return Instruction.CreateCast(.ZExt, mBuilder.CreateNot(x), ty);

			// Shifts and add used to flip and mask off the low bit:
			// add (ashr (shl i32 X, 31), 31), 1 --> and (not X), 1
			APInt c3 = default;
			if (Match(op0, m_AShr(m_Shl(m_Value(ref x), m_APInt(ref c2)), m_APInt(ref c3))) && (c2 == c3) &&
				c2.IsValue((uint64)(ty.ScalarSizeInBits - 1)))
			{
				let notX = mBuilder.CreateNot(x);
				return Instruction.CreateAnd(notX, ConstantInt.Get(ty, 1));
			}
		}

		// umax(X, C) + -C --> usub.sat(X, C)
		if (Match(op0, m_OneUse(m_UMax(m_Value(ref x), m_SpecificInt(-c)))))
			return ReplaceInstUsesWith(add, mBuilder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, x, ConstantInt.Get(add.mType, -c)));

		// Fold (add (zext (add X, -1)), 1) -> (zext X) if X is non-zero.
		// TODO: There's a general form for any constant on the outer add.
		if (c.IsOne)
		{
			if (Match(op0, m_ZExt(m_Add(m_Value(ref x), m_AllOnes()))))
			{
				let q = mSQ.GetWithInstruction(add);
				if (ValueTracking.IsKnownNonZero(x, q))
					return Instruction.CreateCast(.ZExt, x, ty);
			}
		}

		return null;
	}

	// Fold integer variations of a^2 + 2*a*b + b^2 -> (a + b)^2
	public Instruction FoldSquareSumInt(Instruction inst)
	{
		Value a = null;
		Value b = null;
		if (MatchesSquareSum(inst, false, m_SpecificInt(1), ref a, ref b))
		{
			let ab = mBuilder.CreateAdd(a, b);
			return Instruction.CreateMul(ab, ab);
		}
		return null;
	}

	// Fold floating point variations of a^2 + 2*a*b + b^2 -> (a + b)^2
	// Requires `nsz` and `reassoc`.
	public Instruction FoldSquareSumFP(Instruction inst)
	{
		Value a = null;
		Value b = null;
		if (MatchesSquareSum(inst, true, m_SpecificFP(2.0), ref a, ref b))
		{
			let ab = mBuilder.CreateFAddFMF(a, b, inst);
			return Instruction.CreateFMulFMF(ab, ab, inst);
		}
		return null;
	}

	// Simplifies X % C0 + (( X / C0 ) % C1) * C0 to X % (C0 * C1), where (C0 * C1)
	// does not overflow.
	// Simplifies (X / C0) * C1 + (X % C0) * C2 to
	// (X / C0) * (C1 - C2 * C0) + X * C2
	public Value SimplifyAddWithRemainder(Instruction inst)
	{
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		Value x = null;
		Value mulOpV = null;
		APInt c0 = default;
		APInt mulOpC = default;
		bool isSigned = false;
		// Match I = X % C0 + MulOpV * C0
		if (((MatchRem(lhs, ref x, ref c0, ref isSigned) && MatchMul(rhs, ref mulOpV, ref mulOpC)) ||
			(MatchRem(rhs, ref x, ref c0, ref isSigned) && MatchMul(lhs, ref mulOpV, ref mulOpC))) && (c0 == mulOpC))
		{
			Value remOpV = null;
			APInt c1 = default;
			bool rem2IsSigned = false;
			// Match MulOpC = RemOpV % C1
			if (MatchRem(mulOpV, ref remOpV, ref c1, ref rem2IsSigned) && (isSigned == rem2IsSigned))
			{
				Value divOpV = null;
				APInt divOpC = default;
				// Match RemOpV = X / C0
				if (MatchDiv(remOpV, ref divOpV, ref divOpC, isSigned) && (x == divOpV) && (c0 == divOpC) &&
					!MulWillOverflow(ref c0, ref c1, isSigned))
				{
					let newDivisor = ConstantInt.Get(x.mType, c0 * c1);
					return isSigned ? mBuilder.CreateSRem(x, newDivisor, "srem") : mBuilder.CreateURem(x, newDivisor, "urem");
				}
			}
		}

		// Match I = (X / C0) * C1 + (X % C0) * C2
		Value div = null;
		Value rem = null;
		APInt c1 = default;
		APInt c2 = default;
		if (!lhs.HasOneUse || !MatchMul(lhs, ref div, ref c1))
		{
			div = lhs;
			c1 = APInt(inst.mType.ScalarSizeInBits, 1);
		}
		if (!rhs.HasOneUse || !MatchMul(rhs, ref rem, ref c2))
		{
			rem = rhs;
			c2 = APInt(inst.mType.ScalarSizeInBits, 1);
		}
		if (Match(div, m_IRem(m_Value(), m_Value())))
		{
			Swap!(div, rem);
			Swap!(c1, c2);
		}
		Value divOpV = null;
		APInt divOpC = default;
		if (MatchRem(rem, ref x, ref c0, ref isSigned) && MatchDiv(div, ref divOpV, ref divOpC, isSigned) && (x == divOpV) && (c0 == divOpC) &&
			(!(c1.IsOne && !isSigned && divOpC.IsPowerOf2 && !divOpC.IsValue(2))))
		{
			// Avoid unprofitable replacement of and with mul.
			let newC = c1 - (c2 * c0);
			if (!newC.IsZero && !rem.HasOneUse)
				return null;
			if (!IsGuaranteedNotToBeUndef(x, mAssumptions, inst, mTree))
				return null;
			let mulXC2 = mBuilder.CreateMul(x, ConstantInt.Get(x.mType, c2));
			if (newC.IsZero)
				return mulXC2;
			return mBuilder.CreateAdd(mBuilder.CreateMul(div, ConstantInt.Get(x.mType, newC)), mulXC2);
		}

		return null;
	}

	/// Common transforms for add / disjoint or
	public Instruction FoldAddLikeCommutative(Value lhs, Value rhs, bool nsw, bool nuw)
	{
		Value a = null;
		Value b = null;
		Value c = null;
		if (Match(lhs, m_Sub(m_Value(ref a), m_Value(ref b))) && Match(rhs, m_Sub(m_Value(ref c), m_Specific(a))))
		{
			let r = Instruction.CreateSub(c, b);
			bool nswOut = nsw && Match(lhs, m_NSWSub(m_Value(), m_Value())) && Match(rhs, m_NSWSub(m_Value(), m_Value()));

			bool nuwOut = Match(lhs, m_NUWSub(m_Value(), m_Value())) && Match(rhs, m_NUWSub(m_Value(), m_Value()));
			r.SetHasNoSignedWrap(nswOut);
			r.SetHasNoUnsignedWrap(nuwOut);
			return r;
		}

		// ((X s/ C1) << C2) + X => X s% -C1 where -C1 is 1 << C2
		APInt c1 = default;
		APInt c2 = default;
		if (Match(lhs, m_Shl(m_SDiv(m_Specific(rhs), m_APInt(ref c1)), m_APInt(ref c2))))
		{
			let one = APInt(c2.Width, 1);
			let minusC1 = -c1;
			if (minusC1 == one.Shl(c2))
			{
				let newRHS = ConstantInt.Get(rhs.mType, minusC1);
				return Instruction.CreateSRem(rhs, newRHS);
			}
		}

		return null;
	}

	public Instruction CanonicalizeCondSignextOfHighBitExtractToSignextHighBitExtract(Instruction inst)
	{
		// We have a subtraction/addition between a (potentially truncated) *logical*
		// right-shift of X and a "select".
		Value x = null;
		Value select = null;
		Instruction lowBitsToSkip = null;
		Instruction extract = null;
		if (!Match(inst, m_c_BinOp(m_TruncOrSelf(m_Instruction(ref extract, m_LShr(m_Value(ref x), m_Instruction(ref lowBitsToSkip)))),
			m_Value(ref select))))
			return null;

		// `add`/`or` is commutative; but for `sub`, "select" *must* be on RHS.
		if ((inst.mOpcode == .Sub) && (inst.GetOperand(1) != select))
			return null;

		let xTy = x.mType;
		bool hadTrunc = inst.mType != xTy;

		// If there was a truncation of extracted value, then we'll need to produce
		// one extra instruction, so we need to ensure one instruction will go away.
		if (hadTrunc && (!Match(inst, m_c_BinOp(m_OneUse(m_Value()), m_Value()))))
			return null;

		// Extraction should extract high NBits bits, with shift amount calculated as:
		//   low bits to skip = shift bitwidth - high bits to extract
		// The shift amount itself may be extended, and we need to look past zero-ext
		// when matching NBits, that will matter for matching later.
		Value nBits = null;
		if (!Match(lowBitsToSkip, m_ZExtOrSelf(m_Sub(m_SpecificInt((uint64)xTy.ScalarSizeInBits), m_ZExtOrSelf(m_Value(ref nBits))))))
			return null;

		// Sign-extending value can be zero-extended if we `sub`tract it,
		// or sign-extended otherwise.
		void SkipExtInMagic(ref Value v)
		{
			if (inst.mOpcode == .Sub)
				Match(v, m_ZExtOrSelf(m_Value(ref v)));
			else
				Match(v, m_SExtOrSelf(m_Value(ref v)));
		}

		// Now, finally validate the sign-extending magic.
		// `select` itself may be appropriately extended, look past that.
		SkipExtInMagic(ref select);

		SameSignPredicate pred = .();
		APInt thr = default;
		Value signExtendingValue = null;
		Value zero = null;
		bool shouldSignext = false;
		// It must be a select between two values we will later establish to be a
		// sign-extending value and a zero constant. The condition guarding the
		// sign-extension must be based on a sign bit of the same X we had in `lshr`.
		if ((!Match(select, m_Select(m_ICmp(ref pred, m_Specific(x), m_APInt(ref thr)), m_Value(ref signExtendingValue), m_Value(ref zero)))) ||
			!IsSignBitCheck(pred, thr, ref shouldSignext))
			return null;

		// icmp-select pair is commutative.
		if (!shouldSignext)
			Swap!(signExtendingValue, zero);

		// If we should not perform sign-extension then we must add/or/subtract zero.
		if (!Match(zero, m_Zero()))
			return null;
		// Otherwise, it should be some constant, left-shifted by the same NBits we
		// had in `lshr`. Said left-shift can also be appropriately extended.
		// Again, we must look past zero-ext when looking for NBits.
		SkipExtInMagic(ref signExtendingValue);
		Constant signExtendingValueBaseConstant = null;
		if (!Match(signExtendingValue, m_Shl(m_Constant(ref signExtendingValueBaseConstant), m_ZExtOrSelf(m_Specific(nBits)))))
			return null;
		// If we `sub`, then the constant should be one, else it should be all-ones.
		if ((inst.mOpcode == .Sub) ? !Match(signExtendingValueBaseConstant, m_One()) : !Match(signExtendingValueBaseConstant, m_AllOnes()))
			return null;

		let newAShr = Instruction.CreateAShr(x, lowBitsToSkip, scope $"{extract.Name}.sext");
		newAShr.CopyIRFlags(extract);
		// Preserve `exact`-ness.
		if (!hadTrunc)
			return newAShr;

		mBuilder.Insert(newAShr);
		return Instruction.CreateTruncOrBitCast(newAShr, inst.mType);
	}

	public Instruction VisitAdd(Instruction inst)
	{
		var inst;
		if (let v = InstructionSimplify.SimplifyAddInst(inst.GetOperand(0), inst.GetOperand(1), inst.HasNoSignedWrap, inst.HasNoUnsignedWrap,
			mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		// (A*B)+(A*C) -> A*(B+C) etc
		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		if (let r = FoldBoxMultiply(inst))
			return r;

		if (let r = FactorizeMathWithShlOps(inst, mBuilder))
			return r;

		if (let x = FoldAddWithConstant(inst))
			return x;

		if (let x = FoldNoWrapAdd(inst, mBuilder))
			return x;

		if (let r = FoldBinOpShiftWithShift(inst))
			return r;

		if (let r = CombineAddSubWithShlAddSub(mBuilder, inst))
			return r;

		var lhs = inst.GetOperand(0);
		var rhs = inst.GetOperand(1);
		if (let r = FoldAddLikeCommutative(lhs, rhs, inst.HasNoSignedWrap, inst.HasNoUnsignedWrap))
			return r;
		if (let r = FoldAddLikeCommutative(rhs, lhs, inst.HasNoSignedWrap, inst.HasNoUnsignedWrap))
			return r;
		let ty = inst.mType;
		if (ty.IsIntOrIntVectorOf(1))
			return Instruction.CreateXor(lhs, rhs);

		// X + X --> X << 1
		if (lhs == rhs)
		{
			let shl = Instruction.CreateShl(lhs, ConstantInt.Get(ty, 1));
			shl.SetHasNoSignedWrap(inst.HasNoSignedWrap);
			shl.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap);
			return shl;
		}

		Value a = null;
		Value b = null;
		if (Match(lhs, m_Neg(m_Value(ref a))))
		{
			// -A + -B --> -(A + B)
			if (Match(rhs, m_Neg(m_Value(ref b))))
				return Instruction.CreateNeg(mBuilder.CreateAdd(a, b));

			// -A + B --> B - A
			let sub = Instruction.CreateSub(rhs, a);
			let ob0 = (User)lhs;
			sub.SetHasNoSignedWrap(inst.HasNoSignedWrap && ob0.HasNoSignedWrap);

			return sub;
		}

		// A + -B  -->  A - B
		if (Match(rhs, m_Neg(m_Value(ref b))))
		{
			let sub = Instruction.CreateSub(lhs, b);
			let obo = (User)rhs;
			sub.SetHasNoSignedWrap(inst.HasNoSignedWrap && obo.HasNoSignedWrap);
			return sub;
		}

		if (let v = CheckForNegativeOperand(inst, mBuilder))
			return ReplaceInstUsesWith(inst, v);

		// (A + 1) + ~B --> A - B
		// ~B + (A + 1) --> A - B
		// (~B + A) + 1 --> A - B
		// (A + ~B) + 1 --> A - B
		if (Match(inst, m_c_BinOp(m_Add(m_Value(ref a), m_One()), m_Not(m_Value(ref b)))) ||
			Match(inst, m_BinOp(m_c_Add(m_Not(m_Value(ref b)), m_Value(ref a)), m_One())))
			return Instruction.CreateSub(a, b);

		// (A + RHS) + RHS --> A + (RHS << 1)
		if (Match(lhs, m_OneUse(m_c_Add(m_Value(ref a), m_Specific(rhs)))))
			return Instruction.CreateAdd(a, mBuilder.CreateShl(rhs, 1, "reass.add"));

		// LHS + (A + LHS) --> A + (LHS << 1)
		if (Match(rhs, m_OneUse(m_c_Add(m_Value(ref a), m_Specific(lhs)))))
			return Instruction.CreateAdd(a, mBuilder.CreateShl(lhs, 1, "reass.add"));

		{
			// (A + C1) + (C2 - B) --> (A - B) + (C1 + C2)
			Constant c1 = null;
			Constant c2 = null;
			if (Match(inst, m_c_Add(m_Add(m_Value(ref a), m_ImmConstant(ref c1)), m_Sub(m_ImmConstant(ref c2), m_Value(ref b)))) &&
				(lhs.HasOneUse || rhs.HasOneUse))
			{
				let sub = mBuilder.CreateSub(a, b);
				return Instruction.CreateAdd(sub, ConstantExpr.Add(c1, c2));
			}

			// Canonicalize a constant sub operand as an add operand for better folding:
			// (C1 - A) + B --> (B - A) + C1
			if (Match(inst, m_c_Add(m_OneUse(m_Sub(m_ImmConstant(ref c1), m_Value(ref a))), m_Value(ref b))))
			{
				let sub = mBuilder.CreateSub(b, a, "reass.sub");
				return Instruction.CreateAdd(sub, c1);
			}
		}

		// X % C0 + (( X / C0 ) % C1) * C0 => X % (C0 * C1)
		if (let v = SimplifyAddWithRemainder(inst))
			return ReplaceInstUsesWith(inst, v);

		APInt c1 = default;
		// (A & 2^C1) + A => A & (2^C1 - 1) iff bit C1 in A is a sign bit
		if (Match(inst, m_c_Add(m_And(m_Value(ref a), m_APInt(ref c1)), m_Deferred(ref a))) && c1.IsPowerOf2 &&
			(ComputeNumSignBits(a) > c1.CountLeadingZeros()))
		{
			let newMask = ConstantInt.Get(rhs.mType, c1 - APInt(c1.Width, 1));
			return Instruction.CreateAnd(a, newMask);
		}

		// ZExt (B - A) + ZExt(A) --> ZExt(B)
		if ((Match(rhs, m_ZExt(m_Value(ref a))) && Match(lhs, m_ZExt(m_NUWSub(m_Value(ref b), m_Specific(a))))) ||
			(Match(lhs, m_ZExt(m_Value(ref a))) && Match(rhs, m_ZExt(m_NUWSub(m_Value(ref b), m_Specific(a))))))
			return Instruction.CreateCast(.ZExt, b, lhs.mType);

		// zext(A) + sext(A) --> 0 if A is i1
		if (Match(inst, m_c_BinOp(m_ZExt(m_Value(ref a)), m_SExt(m_Deferred(ref a)))) && a.mType.IsIntOrIntVectorOf(1))
			return ReplaceInstUsesWith(inst, Constant.NullValue(inst.mType));

		// sext(A < B) + zext(A > B) => ucmp/scmp(A, B)
		SameSignPredicate ltPred = .();
		SameSignPredicate gtPred = .();
		if (Match(inst, m_c_Add(m_SExt(m_c_ICmp(ref ltPred, m_Value(ref a), m_Value(ref b))),
			m_ZExt(m_c_ICmp(ref gtPred, m_Deferred(ref a), m_Deferred(ref b))))) && a.mType.IsIntOrIntVector)
		{
			if (ltPred.IsGT)
			{
				Swap!(ltPred, gtPred);
				Swap!(a, b);
			}

			if (ltPred.IsLT && gtPred.IsGT && (ltPred.IsSigned == gtPred.IsSigned))
				return ReplaceInstUsesWith(inst,
					mBuilder.CreateIntrinsic(ty, (ltPred.IsSigned ? IntrinsicID.Scmp : IntrinsicID.Ucmp), scope Value[](a, b)));
		}

		// A+B --> A|B iff A and B have no bits set in common.
		let lhsCache = lhs;
		let rhsCache = rhs;
		if (HaveNoCommonBitsSet(lhsCache, rhsCache, mSQ.GetWithInstruction(inst)))
			return Instruction.CreateDisjointOr(lhs, rhs);

		if (let ext = NarrowMathIfNoOverflow(inst))
			return ext;

		// (add (xor A, B) (and A, B)) --> (or A, B)
		// (add (and A, B) (xor A, B)) --> (or A, B)
		if (Match(inst, m_c_BinOp(m_Xor(m_Value(ref a), m_Value(ref b)), m_c_And(m_Deferred(ref a), m_Deferred(ref b)))))
			return Instruction.CreateOr(a, b);

		// (add (or A, B) (and A, B)) --> (add A, B)
		// (add (and A, B) (or A, B)) --> (add A, B)
		if (Match(inst, m_c_BinOp(m_Or(m_Value(ref a), m_Value(ref b)), m_c_And(m_Deferred(ref a), m_Deferred(ref b)))))
		{
			// Replacing operands in-place to preserve nuw/nsw flags.
			ReplaceOperand(inst, 0, a);
			ReplaceOperand(inst, 1, b);
			return inst;
		}

		// (add A (or A, -A)) --> (and (add A, -1) A)
		// (add A (or -A, A)) --> (and (add A, -1) A)
		// (add (or A, -A) A) --> (and (add A, -1) A)
		// (add (or -A, A) A) --> (and (add A, -1) A)
		if (Match(inst, m_c_BinOp(m_Value(ref a), m_OneUse(m_c_Or(m_Neg(m_Deferred(ref a)), m_Deferred(ref a))))))
		{
			let add = mBuilder.CreateAdd(a, Constant.AllOnesValue(a.mType), "", inst.HasNoUnsignedWrap, inst.HasNoSignedWrap);
			return Instruction.CreateAnd(add, a);
		}

		// Canonicalize ((A & -A) - 1) --> ((A - 1) & ~A)
		// Forms all commutable operations, and simplifies ctpop -> cttz folds.
		if (Match(inst, m_Add(m_OneUse(m_c_And(m_Value(ref a), m_OneUse(m_Neg(m_Deferred(ref a))))), m_AllOnes())))
		{
			let allOnes = Constant.AllOnesValue(rhs.mType);
			let dec = mBuilder.CreateAdd(a, allOnes);
			let not_ = mBuilder.CreateXor(a, allOnes);
			return Instruction.CreateAnd(dec, not_);
		}

		// Disguised reassociation/factorization:
		// ~(A * C1) + A
		// ((A * -C1) - 1) + A
		// ((A * -C1) + A) - 1
		// (A * (1 - C1)) - 1
		if (Match(inst, m_c_Add(m_OneUse(m_Not(m_OneUse(m_Mul(m_Value(ref a), m_APInt(ref c1))))), m_Deferred(ref a))))
		{
			let ty = inst.mType;
			let newMulC = ConstantInt.Get(ty, 1 - c1);
			let newMul = mBuilder.CreateMul(a, newMulC);
			return Instruction.CreateAdd(newMul, Constant.AllOnesValue(ty));
		}

		// (A * -2**C) + B --> B - (A << C)
		APInt negPow2C = default;
		if (Match(inst, m_c_Add(m_OneUse(m_Mul(m_Value(ref a), m_NegatedPower2(ref negPow2C))), m_Value(ref b))))
		{
			let shiftAmtC = ConstantInt.Get(ty, (uint64)negPow2C.CountTrailingZeros());
			let shl = mBuilder.CreateShl(a, shiftAmtC);
			return Instruction.CreateSub(b, shl);
		}

		// Canonicalize signum variant that ends in add:
		// (A s>> (BW - 1)) + (zext (A s> 0)) --> (A s>> (BW - 1)) | (zext (A != 0))
		uint64 bitWidth = (uint64)ty.ScalarSizeInBits;
		if (Match(lhs, m_AShr(m_Value(ref a), m_SpecificIntAllowPoison(bitWidth - 1))) &&
			Match(rhs, m_OneUse(m_ZExt(m_OneUse(m_SpecificICmp(SameSignPredicate(.ISGT), m_Specific(a), m_ZeroInt()))))))
		{
			let notZero = mBuilder.CreateIsNotNull(a, "isnotnull");
			let zext = mBuilder.CreateZExt(notZero, ty, "isnotnull.zext");
			return Instruction.CreateOr(lhs, zext);
		}

		{
			Value cond = null;
			Value ext = null;
			Constant c = null;
			// (add X, (sext/zext (icmp eq X, C)))
			//    -> (select (icmp eq X, C), (add C, (sext/zext 1)), X)
			var condMatcher = m_Value(ref cond, m_SpecificICmp(SameSignPredicate(.IEQ), m_Deferred(ref a), m_ImmConstant(ref c)));

			if (Match(inst, m_c_Add(m_Value(ref a), m_Value(ref ext, m_ZExtOrSExt(condMatcher)))) && ext.HasOneUse)
			{
				let add = IsZExtInst(ext) ? InstCombiner.AddOne(c) : InstCombiner.SubOne(c);
				return ReplaceInstUsesWith(inst, mBuilder.CreateSelect(cond, add, a));
			}
		}

		// (add (add A, 1), (sext (icmp ne A, 0))) => call umax(A, 1)
		if (Match(lhs, m_Add(m_Value(ref a), m_One())) &&
			Match(rhs, m_OneUse(m_SExt(m_OneUse(m_SpecificICmp(SameSignPredicate(.INE), m_Specific(a), m_ZeroInt()))))))
		{
			let oneConst = ConstantInt.Get(a.mType, 1);
			let uMax = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Umax, a, oneConst);
			return ReplaceInstUsesWith(inst, uMax);
		}

		if (let ashr = FoldAddToAshr(inst))
			return ashr;

		{
			// Ceiling division by power-of-2:
			// (X >> log2(N)) + zext(X & (N-1) != 0) --> (X + (N-1)) >> log2(N)
			// This is valid when adding (N-1) to X doesn't overflow.
			Value x = null;
			APInt shiftAmt = default;
			APInt mask = default;
			SameSignPredicate pred = .();

			// Match: (X >> C) + zext((X & Mask) != 0)
			// or:    zext((X & Mask) != 0) + (X >> C)
			if (Match(inst, m_c_Add(m_OneUse(m_LShr(m_Value(ref x), m_APInt(ref shiftAmt))),
				m_ZExt(m_SpecificICmp(SameSignPredicate(.INE), m_And(m_Deferred(ref x), m_LowBitMask(ref mask)), m_ZeroInt())))) &&
				shiftAmt.IsValue((uint64)mask.PopCount()))
			{
				// Check if X + Mask doesn't overflow
				let maskC = ConstantInt.Get(x.mType, mask);
				if (WillNotOverflowUnsignedAdd(x, maskC, inst))
				{
					// (X + Mask) >> ShiftAmt
					let add = mBuilder.CreateNUWAdd(x, maskC);
					return Instruction.CreateLShr(add, ConstantInt.Get(x.mType, shiftAmt));
				}
			}
		}

		{
			// (~X) + (~Y) --> -2 - (X + Y)
			// To ensure we can save instructions we need to ensure that we consume both
			// LHS/RHS (i.e they have a `not`).
			bool consumesLHS = false;
			bool consumesRHS = false;
			if (IsFreeToInvert(lhs, lhs.HasOneUse, ref consumesLHS) && consumesLHS && IsFreeToInvert(rhs, rhs.HasOneUse, ref consumesRHS) &&
				consumesRHS)
			{
				let notLHS = GetFreelyInverted(lhs, lhs.HasOneUse, mBuilder);
				let notRHS = GetFreelyInverted(rhs, rhs.HasOneUse, mBuilder);
				let lhsPlusRHS = mBuilder.CreateAdd(notLHS, notRHS);
				return Instruction.CreateSub(ConstantInt.GetSigned(rhs.mType, -2), lhsPlusRHS);
			}
		}

		if (let r = TryFoldInstWithCtpopWithNot(inst))
			return r;

		// TODO(jingyue): Consider willNotOverflowSignedAdd and
		// willNotOverflowUnsignedAdd to reduce the number of invocations of
		// computeKnownBits.
		bool changed = false;
		if (!inst.HasNoSignedWrap && WillNotOverflowSignedAdd(lhsCache, rhsCache, inst))
		{
			changed = true;
			inst.SetHasNoSignedWrap(true);
		}
		if (!inst.HasNoUnsignedWrap && WillNotOverflowUnsignedAdd(lhsCache, rhsCache, inst))
		{
			changed = true;
			inst.SetHasNoUnsignedWrap(true);
		}

		if (let v = CanonicalizeLowbitMask(inst, mBuilder))
			return v;

		if (let v = CanonicalizeCondSignextOfHighBitExtractToSignextHighBitExtract(inst))
			return v;

		if (let satAdd = FoldToUnsignedSaturatedAdd(inst))
			return satAdd;

		// usub.sat(A, B) + B => umax(A, B)
		if (Match(inst, m_c_BinOp(m_OneUse(m_Intrinsic(.UsubSat, m_Value(ref a), m_Value(ref b))), m_Deferred(ref b))))
			return ReplaceInstUsesWith(inst, mBuilder.CreateIntrinsic(IntrinsicID.Umax, scope IRType[](inst.mType), scope Value[](a, b)));

		// ctpop(A) + ctpop(B) => ctpop(A | B) if A and B have no bits set in common.
		if (Match(lhs, m_OneUse(m_Intrinsic(.Ctpop, m_Value(ref a)))) && Match(rhs, m_OneUse(m_Intrinsic(.Ctpop, m_Value(ref b)))) &&
			HaveNoCommonBitsSet(a, b, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst,
				mBuilder.CreateIntrinsic(IntrinsicID.Ctpop, scope IRType[](inst.mType), scope Value[](mBuilder.CreateOr(a, b))));

		// Fold the log2_ceil idiom:
		// zext(ctpop(A) >u/!= 1) + (ctlz(A, true) ^ (BW - 1))
		// -->
		// BW - ctlz(A - 1, false)
		APInt xorC = default;
		SameSignPredicate pred = .();
		if (Match(inst, m_c_Add(m_ZExt(m_ICmp(ref pred, m_Intrinsic(.Ctpop, m_Value(ref a)), m_One())),
			m_OneUse(m_ZExtOrSelf(m_OneUse(m_Xor(m_OneUse(m_TruncOrSelf(m_OneUse(m_Intrinsic(.Ctlz, m_Deferred(ref a), m_One())))),
			m_APInt(ref xorC))))))) && ((pred == CmpPredicate.IUGT) || (pred == CmpPredicate.INE)) &&
			xorC.IsValue((uint64)(a.mType.ScalarSizeInBits - 1)))
		{
			let sub = mBuilder.CreateAdd(a, Constant.AllOnesValue(a.mType));
			let ctlz = mBuilder.CreateIntrinsic(IntrinsicID.Ctlz, scope IRType[](a.mType), scope Value[](sub, mBuilder.mContext.GetBool(false)));
			let ret = mBuilder.CreateSub(ConstantInt.Get(a.mType, (uint64)a.mType.ScalarSizeInBits), ctlz, "", true, true);
			return ReplaceInstUsesWith(inst, mBuilder.CreateZExtOrTrunc(ret, inst.mType));
		}

		if (let res = FoldSquareSumInt(inst))
			return res;

		if (let res = FoldBinOpOfDisplacedShifts(inst))
			return res;

		if (let res = FoldBinOpOfSelectAndCastOfSelectCondition(inst))
			return res;

		// Re-enqueue users of the induction variable of add recurrence if we infer
		// new nuw/nsw flags.
		if (changed)
		{
			PHINode phi2 = null;
			Value start = null;
			Value step = null;
			if (MatchSimpleRecurrence(inst, ref phi2, ref start, ref step))
				mWorklist.PushUsersToWorkList(phi2);
		}

		return changed ? inst : null;
	}

	public Instruction VisitFAdd(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyFAddInst(inst.GetOperand(0), inst.GetOperand(1), inst.FastMathFlags, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (SimplifyAssociativeOrCommutative(inst))
			return inst;

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		if (let foldedFAdd = FoldBinOpIntoSelectOrPhi(inst))
			return foldedFAdd;

		// B = fadd A, 0.0
		// Z = Op B
		// can be transformed into
		// Z = Op A
		// Where Op is such that we can ignore sign of 0 in fadd
		Value a = null;
		if (Match(inst, m_OneUse(m_FAdd(m_Value(ref a), m_AnyZeroFP()))) && CanIgnoreSignBitOfZero(inst.mUseList))
			return ReplaceInstUsesWith(inst, a);

		// (-X) + Y --> Y - X
		Value x = null;
		Value y = null;
		if (Match(inst, m_c_FAdd(m_FNeg(m_Value(ref x)), m_Value(ref y))))
			return Instruction.CreateFSubFMF(y, x, inst);

		// Similar to above, but look through fmul/fdiv for the negated term.
		// (-X * Y) + Z --> Z - (X * Y) [4 commuted variants]
		Value z = null;
		if (Match(inst, m_c_FAdd(m_OneUse(m_c_FMul(m_FNeg(m_Value(ref x)), m_Value(ref y))), m_Value(ref z))))
		{
			let xy = mBuilder.CreateFMulFMF(x, y, inst);
			return Instruction.CreateFSubFMF(z, xy, inst);
		}
		// (-X / Y) + Z --> Z - (X / Y) [2 commuted variants]
		// (X / -Y) + Z --> Z - (X / Y) [2 commuted variants]
		if (Match(inst, m_c_FAdd(m_OneUse(m_FDiv(m_FNeg(m_Value(ref x)), m_Value(ref y))), m_Value(ref z))) ||
			Match(inst, m_c_FAdd(m_OneUse(m_FDiv(m_Value(ref x), m_FNeg(m_Value(ref y)))), m_Value(ref z))))
		{
			let xy = mBuilder.CreateFDivFMF(x, y, inst);
			return Instruction.CreateFSubFMF(z, xy, inst);
		}

		// Check for (fadd double (sitofp x), y), see if we can merge this into an
		// integer add followed by a promotion.
		if (let r = FoldFBinOpOfIntCasts(inst))
			return r;

		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		// Handle specials cases for FAdd with selects feeding the operation
		if (let v = SimplifySelectsFeedingBinaryOp(inst, lhs, rhs))
			return ReplaceInstUsesWith(inst, v);

		if (inst.HasAllowReassoc && inst.HasNoSignedZeros)
		{
			if (let f = FactorizeFAddFSub(inst, mBuilder))
				return f;

			if (let f = FoldSquareSumFP(inst))
				return f;

			// Try to fold fadd into start value of reduction intrinsic.
			if (Match(inst, m_c_FAdd(m_OneUse(m_Intrinsic(.VectorReduceFadd, m_AnyZeroFP(), m_Value(ref x))), m_Value(ref y))))
			{
				// fadd (rdx 0.0, X), Y --> rdx Y, X
				return ReplaceInstUsesWith(inst,
					mBuilder.CreateIntrinsic(IntrinsicID.VectorReduceFadd, scope IRType[](x.mType), scope Value[](y, x), inst));
			}
			APFloat startC = default;
			APFloat c = default;
			if (Match(lhs, m_OneUse(m_Intrinsic(.VectorReduceFadd, m_APFloat(ref startC), m_Value(ref x)))) && Match(rhs, m_APFloat(ref c)))
			{
				// fadd (rdx StartC, X), C --> rdx (C + StartC), X
				let newStartC = ConstantFP.Get(inst.mType, c + startC);
				return ReplaceInstUsesWith(inst,
					mBuilder.CreateIntrinsic(IntrinsicID.VectorReduceFadd, scope IRType[](x.mType), scope Value[](newStartC, x), inst));
			}

			// (X * MulC) + X --> X * (MulC + 1.0)
			Constant mulC = null;
			if (Match(inst, m_c_FAdd(m_FMul(m_Value(ref x), m_ImmConstant(ref mulC)), m_Deferred(ref x))))
			{
				if (let newMulC = ConstantFolding.ConstantFoldBinaryOpOperands(.FAdd, mulC, ConstantFP.Get(inst.mType, 1.0), mLayout))
					return Instruction.CreateFMulFMF(x, newMulC, inst);
			}

			// (-X - Y) + (X + Z) --> Z - Y
			if (Match(inst, m_c_FAdd(m_FSub(m_FNeg(m_Value(ref x)), m_Value(ref y)), m_c_FAdd(m_Deferred(ref x), m_Value(ref z)))))
				return Instruction.CreateFSubFMF(z, y, inst);

			if (let v = (scope FAddCombine(mBuilder)).Simplify(inst))
				return ReplaceInstUsesWith(inst, v);
		}

		// minumum(X, Y) + maximum(X, Y) => X + Y.
		if (Match(inst, m_c_FAdd(m_Intrinsic(.Maximum, m_Value(ref x), m_Value(ref y)), m_c_Intrinsic(.Minimum, m_Deferred(ref x), m_Deferred(ref y)))))
		{
			let result = Instruction.CreateFAddFMF(x, y, inst);
			// We cannot preserve ninf if nnan flag is not set.
			// If X is NaN and Y is Inf then in original program we had NaN + NaN,
			// while in optimized version NaN + Inf and this is a poison with ninf flag.
			if (!result.HasNoNaNs)
				result.SetHasNoInfs(false);
			return result;
		}

		return null;
	}

	/// Optimize pointer differences into the same array into a size.  Consider:
	///  &A[10] - &A[0]: we should compile this to "10".  LHS/RHS are the pointer
	/// operands to the ptrtoint instructions for the LHS/RHS of the subtract.
	public Value OptimizePointerDifference(Value lhs, Value rhs, IRType ty, bool isNUW)
	{
		let baseValue = scope CommonPointerBase(lhs, rhs);
		if ((baseValue.mPtr == null) || baseValue.IsExpensive)
			return null;

		// To avoid duplicating the offset arithmetic, rewrite the GEP to use the
		// computed offset.
		// TODO: We should probably do this even if there is only one GEP.
		bool rewriteGEPs = !baseValue.mLHSGEPs.IsEmpty && !baseValue.mRHSGEPs.IsEmpty;

		let idxTy = mLayout.GetIndexType(lhs.mType);
		var result = EmitGEPOffsets(baseValue.mLHSGEPs, baseValue.mLHSNW, idxTy, rewriteGEPs);
		let offset2 = EmitGEPOffsets(baseValue.mRHSGEPs, baseValue.mRHSNW, idxTy, rewriteGEPs);

		// If this is a single inbounds GEP and the original sub was nuw,
		// then the final multiplication is also nuw.
		if (let inst = AsOverflowingBinaryOperator(result))
		{
			if (isNUW && Match(offset2, m_Zero()) && baseValue.mLHSNW.IsInBounds && (!inst.HasUses || inst.HasOneUse) && inst.HasNoSignedWrap &&
				!inst.HasNoUnsignedWrap && (((inst.AnyOpcode == .Mul) && Match(inst.GetOperand(1), m_NonNegative())) || (inst.AnyOpcode == .Shl)))
				((Instruction)inst).SetHasNoUnsignedWrap();
		}

		// If we have a 2nd GEP of the same base pointer, subtract the offsets.
		// If both GEPs are inbounds, then the subtract does not have signed overflow.
		// If both GEPs are nuw and the original sub is nuw, the new sub is also nuw.
		if (!Match(offset2, m_Zero()))
			result = mBuilder.CreateSub(result, offset2, "gepdiff", isNUW && baseValue.mLHSNW.HasNoUnsignedWrap &&
				baseValue.mRHSNW.HasNoUnsignedWrap, baseValue.mLHSNW.IsInBounds && baseValue.mRHSNW.IsInBounds);

		return mBuilder.CreateIntCast(result, ty, true);
	}

	public Instruction VisitSub(Instruction inst)
	{
		var inst;
		if (let v = InstructionSimplify.SimplifySubInst(inst.GetOperand(0), inst.GetOperand(1), inst.HasNoSignedWrap, inst.HasNoUnsignedWrap,
			mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);

		// If this is a 'B = x-(-A)', change to B = x+A.
		// We deal with this without involving Negator to preserve NSW flag.
		if (let v = Dyn_castNegVal(op1))
		{
			let res = Instruction.CreateAdd(op0, v);

			if (let bo = AsBinaryOperator(op1))
			{
				if (bo.HasNoSignedWrap && inst.HasNoSignedWrap)
					res.SetHasNoSignedWrap(true);
			}
			else
			{
				if (((Constant)op1).IsNotMinSignedValue && inst.HasNoSignedWrap)
					res.SetHasNoSignedWrap(true);
			}

			return res;
		}

		// Try this before Negator to preserve NSW flag.
		if (let r = FactorizeMathWithShlOps(inst, mBuilder))
			return r;

		Constant c = null;
		if (Match(op0, m_ImmConstant(ref c)))
		{
			Value x = null;
			Constant c2 = null;

			// C-(X+C2) --> (C-C2)-X
			if (Match(op1, m_Add(m_Value(ref x), m_ImmConstant(ref c2))))
			{
				// C-C2 never overflow, and C-(X+C2), (X+C2) has NSW/NUW
				// => (C-C2)-X can have NSW/NUW
				bool willNotSOV = WillNotOverflowSignedSub(c, c2, inst);
				let res = Instruction.CreateSub(ConstantExpr.Sub(c, c2), x);
				let obo1 = (User)op1;
				res.SetHasNoSignedWrap(inst.HasNoSignedWrap && obo1.HasNoSignedWrap && willNotSOV);
				res.SetHasNoUnsignedWrap(inst.HasNoUnsignedWrap && obo1.HasNoUnsignedWrap);
				return res;
			}
		}

		Instruction TryToNarrowDeduceFlags()
		{
			if (let ext = NarrowMathIfNoOverflow(inst))
				return ext;

			bool changed = false;
			if (!inst.HasNoSignedWrap && WillNotOverflowSignedSub(op0, op1, inst))
			{
				changed = true;
				inst.SetHasNoSignedWrap(true);
			}
			if (!inst.HasNoUnsignedWrap && WillNotOverflowUnsignedSub(op0, op1, inst))
			{
				changed = true;
				inst.SetHasNoUnsignedWrap(true);
			}

			return changed ? inst : null;
		}

		// First, let's try to interpret `sub a, b` as `add a, (sub 0, b)`,
		// and let's try to sink `(sub 0, b)` into `b` itself. But only if this isn't
		// a pure negation used by a select that looks like abs/nabs.
		bool isNegation = Match(op0, m_ZeroInt());
		if (!isNegation || NoneOf(inst.Users, scope (value) => Match(value, m_c_Select(m_Specific(op1), m_Specific(inst)))))
		{
			if (let negOp1 = Negator.Negate(isNegation, isNegation && inst.HasNoSignedWrap, op1, this))
				return Instruction.CreateAdd(negOp1, op0);
		}
		if (isNegation)
			return TryToNarrowDeduceFlags();

		// Should have been handled in Negator!
		// (A*B)-(A*C) -> A*(B-C) etc
		if (let v = FoldUsingDistributiveLaws(inst))
			return ReplaceInstUsesWith(inst, v);

		if (inst.mType.IsIntOrIntVectorOf(1))
			return Instruction.CreateXor(op0, op1);

		// Replace (-1 - A) with (~A).
		if (Match(op0, m_AllOnes()))
			return Instruction.CreateNot(op1);

		// (X + -1) - Y --> ~Y + X
		Value x = null;
		Value y = null;
		if (Match(op0, m_OneUse(m_Add(m_Value(ref x), m_AllOnes()))))
			return Instruction.CreateAdd(mBuilder.CreateNot(op1), x);

		// if (C1 & C2) == C2 then (X & C1) - (X & C2) -> X & (C1 ^ C2)
		Constant c1 = null;
		Constant c2 = null;
		if (Match(op0, m_And(m_Value(ref x), m_ImmConstant(ref c1))) && Match(op1, m_And(m_Specific(x), m_ImmConstant(ref c2))))
		{
			let andC = ConstantFold.FoldBinary(.And, c1, c2);
			if (c2.IsElementWiseEqual(andC))
				return Instruction.CreateAnd(x, ConstantFold.FoldBinary(.Xor, c1, c2));
		}

		// Reassociate sub/add sequences to create more add instructions and
		// reduce dependency chains:
		// ((X - Y) + Z) - Op1 --> (X + Z) - (Y + Op1)
		Value z = null;
		if (Match(op0, m_OneUse(m_c_Add(m_OneUse(m_Sub(m_Value(ref x), m_Value(ref y))), m_Value(ref z)))))
		{
			let xz = mBuilder.CreateAdd(x, z);
			let yw = mBuilder.CreateAdd(y, op1);
			return Instruction.CreateSub(xz, yw);
		}

		// ((X - Y) - Op1)  -->  X - (Y + Op1)
		if (Match(op0, m_OneUse(m_Sub(m_Value(ref x), m_Value(ref y)))))
		{
			let lhsSub = (User)op0;
			bool hasNUW = inst.HasNoUnsignedWrap && lhsSub.HasNoUnsignedWrap;
			bool hasNSW = hasNUW && inst.HasNoSignedWrap && lhsSub.HasNoSignedWrap;
			let add = mBuilder.CreateAdd(y, op1, "", hasNUW, hasNSW);
			let sub = Instruction.CreateSub(x, add);
			sub.SetHasNoUnsignedWrap(hasNUW);
			sub.SetHasNoSignedWrap(hasNSW);
			return sub;
		}

		{
			// (X + Z) - (Y + Z) --> (X - Y)
			// This is done in other passes, but we want to be able to consume this
			// pattern in InstCombine so we can generate it without creating infinite
			// loops.
			if (Match(op0, m_Add(m_Value(ref x), m_Value(ref z))) && Match(op1, m_c_Add(m_Value(ref y), m_Specific(z))))
				return Instruction.CreateSub(x, y);

			// (X + C0) - (Y + C1) --> (X - Y) + (C0 - C1)
			Constant cx = null;
			Constant cy = null;
			if (Match(op0, m_OneUse(m_Add(m_Value(ref x), m_ImmConstant(ref cx)))) &&
				Match(op1, m_OneUse(m_Add(m_Value(ref y), m_ImmConstant(ref cy)))))
			{
				let opsSub = mBuilder.CreateSub(x, y);
				let constsSub = ConstantExpr.Sub(cx, cy);
				return Instruction.CreateAdd(opsSub, constsSub);
			}
		}

		{
			Value w = null;
			Value z = null;
			if (Match(op0, m_AddLike(m_Value(ref w), m_Value(ref x))) && Match(op1, m_AddLike(m_Value(ref y), m_Value(ref z))))
			{
				Instruction r = null;
				if (w == y)
					r = Instruction.CreateSub(x, z);
				else if (w == z)
					r = Instruction.CreateSub(x, y);
				else if (x == y)
					r = Instruction.CreateSub(w, z);
				else if (x == z)
					r = Instruction.CreateSub(w, y);
				if (r != null)
				{
					bool nsw = inst.HasNoSignedWrap && Match(op0, m_NSWAddLike(m_Value(), m_Value())) &&
						Match(op1, m_NSWAddLike(m_Value(), m_Value()));

					bool nuw = inst.HasNoUnsignedWrap && Match(op1, m_NUWAddLike(m_Value(), m_Value()));
					r.SetHasNoSignedWrap(nsw);
					r.SetHasNoUnsignedWrap(nuw);
					return r;
				}
			}
		}

		{
			// (~X) - (~Y) --> Y - X
			// Need to ensure we can consume at least one of the `not` instructions,
			// otherwise this can inf loop.
			bool consumesOp0 = false;
			bool consumesOp1 = false;
			if (IsFreeToInvert(op0, op0.HasOneUse, ref consumesOp0) && IsFreeToInvert(op1, op1.HasOneUse, ref consumesOp1) &&
				(consumesOp0 || consumesOp1))
			{
				let notOp0 = GetFreelyInverted(op0, op0.HasOneUse, mBuilder);
				let notOp1 = GetFreelyInverted(op1, op1.HasOneUse, mBuilder);
				return Instruction.CreateSub(notOp1, notOp0);
			}
		}

		Value v0 = null;
		Value v1 = null;
		if (Match(op0, m_OneUse(m_Intrinsic(.VectorReduceAdd, m_Value(ref v0)))) && Match(op1, m_OneUse(m_Intrinsic(.VectorReduceAdd, m_Value(ref v1)))) && (v0.mType == v1.mType))
		{
			// Difference of sums is sum of differences:
			// add_rdx(V0) - add_rdx(V1) --> add_rdx(V0 - V1)
			let sub = mBuilder.CreateSub(v0, v1);
			let rdx = mBuilder.CreateIntrinsic(IntrinsicID.VectorReduceAdd, scope IRType[](sub.mType), scope Value[](sub));
			return ReplaceInstUsesWith(inst, rdx);
		}

		if (let c = op0 as Constant)
		{
			Value x = null;
			if (Match(op1, m_ZExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				// C - (zext bool) --> bool ? C - 1 : C
				return Instruction.CreateSelect(x, InstCombiner.SubOne(c), c);
			}
			if (Match(op1, m_SExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				// C - (sext bool) --> bool ? C + 1 : C
				return Instruction.CreateSelect(x, InstCombiner.AddOne(c), c);
			}

			// C - ~X == X + (1+C)
			if (Match(op1, m_Not(m_Value(ref x))))
				return Instruction.CreateAdd(x, InstCombiner.AddOne(c));

			// Try to fold constant sub into select arguments.
			if (let si = AsSelectInst(op1))
			{
				if (let r = FoldOpIntoSelect(inst, si))
					return r;
			}

			// Try to fold constant sub into PHI values.
			if (let pn = op1 as PHINode)
			{
				if (let r = FoldOpIntoPhi(inst, pn))
					return r;
			}

			Constant c2 = null;

			// C-(C2-X) --> X+(C-C2)
			if (Match(op1, m_Sub(m_ImmConstant(ref c2), m_Value(ref x))))
				return Instruction.CreateAdd(x, ConstantExpr.Sub(c, c2));
		}

		APInt op0C = default;
		if (Match(op0, m_APInt(ref op0C)))
		{
			if (op0C.IsMask)
			{
				// Turn this into a xor if LHS is 2^n-1 and the remaining bits are known
				// zero. We don't use information from dominating conditions so this
				// transform is easier to reverse if necessary.
				let rhsKnown = ValueTracking.ComputeKnownBits(op1, mSQ.GetWithInstruction(inst).WithoutDomCondCache);
				if ((op0C | rhsKnown.mZero).IsAllOnes)
					return Instruction.CreateXor(op1, op0);
			}

			// C - ((C3 -nuw X) & C2) --> (C - (C2 & C3)) + (X & C2) when:
			// (C3 - ((C2 & C3) - 1)) is pow2
			// ((C2 + C3) & ((C2 & C3) - 1)) == ((C2 & C3) - 1)
			// C2 is negative pow2 || sub nuw
			APInt c2 = default;
			APInt c3 = default;
			Instruction innerSub = null;
			if (Match(op1, m_OneUse(m_And(m_BinOp(ref innerSub), m_APInt(ref c2)))) && Match(innerSub, m_Sub(m_APInt(ref c3), m_Value(ref x))) &&
				(innerSub.HasNoUnsignedWrap || c2.IsNegatedPowerOf2))
			{
				let c2AndC3 = c2 & c3;
				let c2AndC3Minus1 = c2AndC3 - APInt(c2AndC3.Width, 1);
				let c2AddC3 = c2 + c3;
				if ((c3 - c2AndC3Minus1).IsPowerOf2 && c2AndC3Minus1.IsSubsetOf(c2AddC3))
				{
					let and = mBuilder.CreateAnd(x, ConstantInt.Get(inst.mType, c2));
					return Instruction.CreateAdd(and, ConstantInt.Get(inst.mType, op0C - c2AndC3));
				}
			}
		}

		{
			Value y = null;
			// X-(X+Y) == -Y    X-(Y+X) == -Y
			if (Match(op1, m_c_Add(m_Specific(op0), m_Value(ref y))))
				return Instruction.CreateNeg(y);

			// (X-Y)-X == -Y
			if (Match(op0, m_Sub(m_Specific(op1), m_Value(ref y))))
				return Instruction.CreateNeg(y);
		}

		{
			// (sub (or A, B) (and A, B)) --> (xor A, B)
			Value a = null;
			Value b = null;
			if (Match(op1, m_And(m_Value(ref a), m_Value(ref b))) && Match(op0, m_c_Or(m_Specific(a), m_Specific(b))))
				return Instruction.CreateXor(a, b);
		}

		{
			// (sub (add A, B) (or A, B)) --> (and A, B)
			Value a = null;
			Value b = null;
			if (Match(op0, m_Add(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_Or(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(a, b);
		}

		{
			// (sub (add A, B) (and A, B)) --> (or A, B)
			Value a = null;
			Value b = null;
			if (Match(op0, m_Add(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_And(m_Specific(a), m_Specific(b))))
				return Instruction.CreateOr(a, b);
		}

		{
			// (sub (and A, B) (or A, B)) --> neg (xor A, B)
			Value a = null;
			Value b = null;
			if (Match(op0, m_And(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_Or(m_Specific(a), m_Specific(b))) &&
				(op0.HasOneUse || op1.HasOneUse))
				return Instruction.CreateNeg(mBuilder.CreateXor(a, b));
		}

		{
			// (sub (or A, B), (xor A, B)) --> (and A, B)
			Value a = null;
			Value b = null;
			if (Match(op1, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(op0, m_c_Or(m_Specific(a), m_Specific(b))))
				return Instruction.CreateAnd(a, b);
		}

		{
			// (sub (xor A, B) (or A, B)) --> neg (and A, B)
			Value a = null;
			Value b = null;
			if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))) && Match(op1, m_c_Or(m_Specific(a), m_Specific(b))) &&
				(op0.HasOneUse || op1.HasOneUse))
				return Instruction.CreateNeg(mBuilder.CreateAnd(a, b));
		}

		{
			Value y = null;
			// ((X | Y) - X) --> (~X & Y)
			if (Match(op0, m_OneUse(m_c_Or(m_Value(ref y), m_Specific(op1)))))
				return Instruction.CreateAnd(y, mBuilder.CreateNot(op1, scope $"{op1.Name}.not"));
		}

		{
			// (sub (and Op1, (neg X)), Op1) --> neg (and Op1, (add X, -1))
			Value x = null;
			if (Match(op0, m_OneUse(m_c_And(m_Specific(op1), m_OneUse(m_Neg(m_Value(ref x)))))))
				return Instruction.CreateNeg(mBuilder.CreateAnd(op1, mBuilder.CreateAdd(x, Constant.AllOnesValue(inst.mType))));
		}

		{
			// (sub (and Op1, C), Op1) --> neg (and Op1, ~C)
			Constant c = null;
			if (Match(op0, m_OneUse(m_And(m_Specific(op1), m_Constant(ref c)))))
				return Instruction.CreateNeg(mBuilder.CreateAnd(op1, mBuilder.CreateNot(c)));
		}

		{
			// (sub (xor X, (sext C)), (sext C)) => (select C, (neg X), X)
			// (sub (sext C), (xor X, (sext C))) => (select C, X, (neg X))
			Value c = null;
			Value x = null;
			bool MSubXorCmp(Value lhs, Value rhs)
			{
				return Match(lhs, m_OneUse(m_c_Xor(m_Value(ref x), m_Specific(rhs)))) && Match(rhs, m_SExt(m_Value(ref c))) &&
					(c.mType.ScalarSizeInBits == 1);
			}
			if (MSubXorCmp(op0, op1))
				return Instruction.CreateSelect(c, mBuilder.CreateNeg(x), x);
			if (MSubXorCmp(op1, op0))
				return Instruction.CreateSelect(c, x, mBuilder.CreateNeg(x));
		}

		if (let r = TryFoldInstWithCtpopWithNot(inst))
			return r;

		if (let r = FoldSubOfMinMax(inst, mBuilder))
			return r;

		{
			// If we have a subtraction between some value and a select between
			// said value and something else, sink subtraction into select hands, i.e.:
			//   sub (select %Cond, %TrueVal, %FalseVal), %Op1
			//     ->
			//   select %Cond, (sub %TrueVal, %Op1), (sub %FalseVal, %Op1)
			//  or
			//   sub %Op0, (select %Cond, %TrueVal, %FalseVal)
			//     ->
			//   select %Cond, (sub %Op0, %TrueVal), (sub %Op0, %FalseVal)
			// This will result in select between new subtraction and 0.
			Instruction SinkSubIntoSelect(Value select, Value otherHandOfSub, bool selectIsLHS)
			{
				Value cond = null;
				Value trueVal = null;
				Value falseVal = null;
				if (!Match(select, m_OneUse(m_Select(m_Value(ref cond), m_Value(ref trueVal), m_Value(ref falseVal)))))
					return null;
				if ((otherHandOfSub != trueVal) && (otherHandOfSub != falseVal))
					return null;
				// While it is really tempting to just create two subtractions and let
				// InstCombine fold one of those to 0, it isn't possible to do so
				// because of worklist visitation order. So ugly it is.
				bool otherHandOfSubIsTrueVal = otherHandOfSub == trueVal;
				let otherHandOfSelect = otherHandOfSubIsTrueVal ? falseVal : trueVal;
				let newSub = selectIsLHS ? mBuilder.CreateSub(otherHandOfSelect, op1) : mBuilder.CreateSub(op0, otherHandOfSelect);
				let zero = Constant.NullValue(inst.mType);
				let newSel = Instruction.CreateSelect(cond, otherHandOfSubIsTrueVal ? zero : newSub, otherHandOfSubIsTrueVal ? newSub : zero);
				// Preserve prof metadata if any.
				newSel.CopyMetadata((Instruction)select);
				return newSel;
			}
			if (let newSel = SinkSubIntoSelect(op0, op1, true))
				return newSel;
			if (let newSel = SinkSubIntoSelect(op1, op0, false))
				return newSel;
		}

		// (X - (X & Y))   -->   (X & ~Y)
		if (Match(op1, m_c_And(m_Specific(op0), m_Value(ref y))) && (op1.HasOneUse || (y is Constant)))
			return Instruction.CreateAnd(op0, mBuilder.CreateNot(y, scope $"{y.Name}.not"));

		// ~X - Min/Max(~X, Y) -> ~Min/Max(X, ~Y) - X
		// ~X - Min/Max(Y, ~X) -> ~Min/Max(X, ~Y) - X
		// Min/Max(~X, Y) - ~X -> X - ~Min/Max(X, ~Y)
		// Min/Max(Y, ~X) - ~X -> X - ~Min/Max(X, ~Y)
		// As long as Y is freely invertible, this will be neutral or a win.
		// Note: We don't generate the inverse max/min, just create the 'not' of
		// it and let other folds do the rest.
		if (Match(op0, m_Not(m_Value(ref x))) && Match(op1, m_c_MaxOrMin(m_Specific(op0), m_Value(ref y))) && !op0.HasNUsesOrMore(3) &&
			IsFreeToInvert(y, y.HasOneUse))
		{
			let not_ = mBuilder.CreateNot(op1);
			return Instruction.CreateSub(not_, x);
		}
		if (Match(op1, m_Not(m_Value(ref x))) && Match(op0, m_c_MaxOrMin(m_Specific(op1), m_Value(ref y))) && !op1.HasNUsesOrMore(3) &&
			IsFreeToInvert(y, y.HasOneUse))
		{
			let not_ = mBuilder.CreateNot(op0);
			return Instruction.CreateSub(x, not_);
		}

		// min(X+1, Y) - min(X, Y) --> zext X < Y
		// Replacing a sub and at least one min with an icmp
		// and a zext is a potential improvement.
		if (Match(op0, m_c_SMin(m_NSWAddLike(m_Value(ref x), m_One()), m_Value(ref y))) && Match(op1, m_c_SMin(m_Specific(x), m_Specific(y))) &&
			(inst.mType.ScalarSizeInBits != 1) && (op0.HasOneUse || op1.HasOneUse))
		{
			let cond = mBuilder.CreateICmpSLT(x, y);
			return Instruction.CreateCast(.ZExt, cond, inst.mType);
		}
		if (Match(op0, m_c_UMin(m_NUWAddLike(m_Value(ref x), m_One()), m_Value(ref y))) && Match(op1, m_c_UMin(m_Specific(x), m_Specific(y))) &&
			(inst.mType.ScalarSizeInBits != 1) && (op0.HasOneUse || op1.HasOneUse))
		{
			let cond = mBuilder.CreateICmpULT(x, y);
			return Instruction.CreateCast(.ZExt, cond, inst.mType);
		}

		// Optimize pointer differences into the same array into a size.  Consider:
		//  &A[10] - &A[0]: we should compile this to "10".
		Value lhsOp = null;
		Value rhsOp = null;
		if (Match(op0, m_PtrToIntOrAddr(m_Value(ref lhsOp))) && Match(op1, m_PtrToIntOrAddr(m_Value(ref rhsOp))))
		{
			if (let res = OptimizePointerDifference(lhsOp, rhsOp, inst.mType, inst.HasNoUnsignedWrap))
				return ReplaceInstUsesWith(inst, res);
		}

		// trunc(p)-trunc(q) -> trunc(p-q)
		if (Match(op0, m_Trunc(m_PtrToIntOrAddr(m_Value(ref lhsOp)))) && Match(op1, m_Trunc(m_PtrToIntOrAddr(m_Value(ref rhsOp)))))
		{
			if (let res = OptimizePointerDifference(lhsOp, rhsOp, inst.mType, false))
				return ReplaceInstUsesWith(inst, res);
		}

		bool MatchSubOfZExtOfPtrToIntOrAddr()
		{
			if (Match(op0, m_ZExt(m_PtrToIntSameSize(mLayout, m_Value(ref lhsOp)))) &&
				Match(op1, m_ZExt(m_PtrToIntSameSize(mLayout, m_Value(ref rhsOp)))))
				return true;
			if (Match(op0, m_ZExt(m_PtrToAddr(m_Value(ref lhsOp)))) && Match(op1, m_ZExt(m_PtrToAddr(m_Value(ref rhsOp)))))
				return true;
			// Special case for non-canonical ptrtoint in constant expression,
			// where the zext has been folded into the ptrtoint.
			if (Match(op0, m_ZExt(m_PtrToIntSameSize(mLayout, m_Value(ref lhsOp)))) && Match(op1, m_PtrToInt(m_Value(ref rhsOp))))
				return true;
			return false;
		}
		if (MatchSubOfZExtOfPtrToIntOrAddr())
		{
			if (let gep = AsGEPOperator(lhsOp))
			{
				if (gep.GetOperand(0) == rhsOp)
				{
					if (gep.HasNoUnsignedWrap || gep.GEPFlags.HasNoUnsignedSignedWrap)
					{
						let offset = EmitGEPOffset(gep);
						let res = gep.HasNoUnsignedWrap ? mBuilder.CreateZExt(offset, inst.mType, "", gep.GEPFlags.HasNoUnsignedSignedWrap) :
							mBuilder.CreateSExt(offset, inst.mType);
						return ReplaceInstUsesWith(inst, res);
					}
				}
			}
		}

		// Canonicalize a shifty way to code absolute value to the common pattern.
		// There are 2 potential commuted variants.
		// We're relying on the fact that we only do this transform when the shift has
		// exactly 2 uses and the xor has exactly 1 use (otherwise, we might increase
		// instructions).
		Value a = null;
		APInt shAmt = default;
		let ty = inst.mType;
		int bitWidth = ty.ScalarSizeInBits;
		if (Match(op1, m_AShr(m_Value(ref a), m_APInt(ref shAmt))) && op1.HasNUses(2) && shAmt.IsValue((uint64)(bitWidth - 1)) &&
			Match(op0, m_OneUse(m_c_Xor(m_Specific(a), m_Specific(op1)))))
		{
			// B = ashr i32 A, 31 ; smear the sign bit
			// sub (xor A, B), B  ; flip bits if negative and subtract -1 (add 1)
			// --> (A < 0) ? -A : A
			let isNeg = mBuilder.CreateIsNeg(a);
			// Copy the nsw flags from the sub to the negate.
			let negA = inst.HasNoUnsignedWrap ? Constant.NullValue(a.mType) : mBuilder.CreateNeg(a, "", inst.HasNoSignedWrap);
			return Instruction.CreateSelect(isNeg, negA, a);
		}

		// If we are subtracting a low-bit masked subset of some value from an add
		// of that same value with no low bits changed, that is clearing some low bits
		// of the sum:
		// sub (X + AddC), (X & AndC) --> and (X + AddC), ~AndC
		APInt addC = default;
		APInt andC = default;
		if (Match(op0, m_Add(m_Value(ref x), m_APInt(ref addC))) && Match(op1, m_And(m_Specific(x), m_APInt(ref andC))))
		{
			int cttz = addC.CountTrailingZeros();
			let highMask = APInt.HighBitsSet(bitWidth, bitWidth - cttz);
			if ((highMask & andC).IsZero)
				return Instruction.CreateAnd(op0, ConstantInt.Get(ty, ~andC));
		}

		if (let v = CanonicalizeCondSignextOfHighBitExtractToSignextHighBitExtract(inst))
			return v;

		// X - usub.sat(X, Y) => umin(X, Y)
		if (Match(op1, m_OneUse(m_Intrinsic(.UsubSat, m_Specific(op0), m_Value(ref y)))))
			return ReplaceInstUsesWith(inst, mBuilder.CreateIntrinsic(IntrinsicID.Umin, scope IRType[](inst.mType), scope Value[](op0, y)));

		// umax(X, Op1) - Op1 --> usub.sat(X, Op1)
		// TODO: The one-use restriction is not strictly necessary, but it may
		//       require improving other pattern matching and/or codegen.
		if (Match(op0, m_OneUse(m_c_UMax(m_Value(ref x), m_Specific(op1)))))
			return ReplaceInstUsesWith(inst, mBuilder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](x, op1)));

		// Op0 - umin(X, Op0) --> usub.sat(Op0, X)
		if (Match(op1, m_OneUse(m_c_UMin(m_Value(ref x), m_Specific(op0)))))
			return ReplaceInstUsesWith(inst, mBuilder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](op0, x)));

		// Op0 - umax(X, Op0) --> 0 - usub.sat(X, Op0)
		if (Match(op1, m_OneUse(m_c_UMax(m_Value(ref x), m_Specific(op0)))))
		{
			let uSub = mBuilder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](x, op0));
			return Instruction.CreateNeg(uSub);
		}

		// umin(X, Op1) - Op1 --> 0 - usub.sat(Op1, X)
		if (Match(op0, m_OneUse(m_c_UMin(m_Value(ref x), m_Specific(op1)))))
		{
			let uSub = mBuilder.CreateIntrinsic(IntrinsicID.UsubSat, scope IRType[](ty), scope Value[](op1, x));
			return Instruction.CreateNeg(uSub);
		}

		// C - ctpop(X) => ctpop(~X) if C is bitwidth
		if (Match(op0, m_SpecificInt((uint64)bitWidth)) && Match(op1, m_OneUse(m_Intrinsic(.Ctpop, m_Value(ref x)))))
			return ReplaceInstUsesWith(inst,
				mBuilder.CreateIntrinsic(IntrinsicID.Ctpop, scope IRType[](inst.mType), scope Value[](mBuilder.CreateNot(x))));

		// Reduce multiplies for difference-of-squares by factoring:
		// (X * X) - (Y * Y) --> (X + Y) * (X - Y)
		if (Match(op0, m_OneUse(m_Mul(m_Value(ref x), m_Deferred(ref x)))) && Match(op1, m_OneUse(m_Mul(m_Value(ref y), m_Deferred(ref y)))))
		{
			let obo0 = (User)op0;
			let obo1 = (User)op1;
			bool propagateNSW = inst.HasNoSignedWrap && obo0.HasNoSignedWrap && obo1.HasNoSignedWrap && (bitWidth > 2);
			bool propagateNUW = inst.HasNoUnsignedWrap && obo0.HasNoUnsignedWrap && obo1.HasNoUnsignedWrap && (bitWidth > 1);
			let add = mBuilder.CreateAdd(x, y, "add", propagateNUW, propagateNSW);
			let sub = mBuilder.CreateSub(x, y, "sub", propagateNUW, propagateNSW);
			let mul = mBuilder.CreateMul(add, sub, "", propagateNUW, propagateNSW);
			return ReplaceInstUsesWith(inst, mul);
		}

		// max(X,Y) nsw/nuw - min(X,Y) --> abs(X nsw - Y)
		if (Match(op0, m_OneUse(m_c_SMax(m_Value(ref x), m_Value(ref y)))) && Match(op1, m_OneUse(m_c_SMin(m_Specific(x), m_Specific(y)))))
		{
			if (inst.HasNoUnsignedWrap || inst.HasNoSignedWrap)
			{
				let sub = mBuilder.CreateSub(x, y, "sub", false, true);
				let call = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, sub, mBuilder.mContext.GetBool(true));
				return ReplaceInstUsesWith(inst, call);
			}
		}

		if (let res = FoldBinOpOfSelectAndCastOfSelectCondition(inst))
			return res;

		// (sub (sext (add nsw (X, Y)), sext (X))) --> (sext (Y))
		if (Match(op1, m_SExtLike(m_Value(ref x))) && Match(op0, m_SExtLike(m_c_NSWAdd(m_Specific(x), m_Value(ref y)))))
		{
			let sExtY = mBuilder.CreateSExt(y, inst.mType);
			return ReplaceInstUsesWith(inst, sExtY);
		}

		{
			// (sub[ nsw] (sext (add nsw (X, Y)), sext (add nsw (X, Z)))) -->
			// --> (sub[ nsw] (sext (Y), sext (Z)))
			Value z = null;
			Value add0 = null;
			Value add1 = null;
			if (Match(op0, m_SExtLike(m_Value(ref add0))) && Match(op1, m_SExtLike(m_Value(ref add1))) &&
				((Match(add0, m_NSWAdd(m_Value(ref x), m_Value(ref y))) && Match(add1, m_c_NSWAdd(m_Specific(x), m_Value(ref z)))) ||
				(Match(add0, m_NSWAdd(m_Value(ref y), m_Value(ref x))) && Match(add1, m_c_NSWAdd(m_Specific(x), m_Value(ref z))))))
			{
				int numOfNewInstrs = 0;
				// Non-constant Y, Z require new SExt.
				numOfNewInstrs += (!(y is Constant)) ? 1 : 0;
				numOfNewInstrs += (!(z is Constant)) ? 1 : 0;
				// Check if we can trade some of the old instructions for the new ones.
				int numOfDeadInstrs = 0;
				if (op0.HasOneUse)
				{
					// If Op0 (sext) has multiple uses, then we keep it
					// and the add that it uses, otherwise, we can remove
					// the sext and probably the add (depending on the number of its uses).
					++numOfDeadInstrs;
					numOfDeadInstrs += add0.HasOneUse ? 1 : 0;
				}
				if (op1.HasOneUse)
				{
					++numOfDeadInstrs;
					numOfDeadInstrs += add1.HasOneUse ? 1 : 0;
				}
				if (numOfDeadInstrs >= numOfNewInstrs)
				{
					let sExtY = mBuilder.CreateSExt(y, inst.mType);
					let sExtZ = mBuilder.CreateSExt(z, inst.mType);
					let sub = mBuilder.CreateSub(sExtY, sExtZ, "", false, inst.HasNoSignedWrap);
					return ReplaceInstUsesWith(inst, sub);
				}
			}
		}

		return TryToNarrowDeduceFlags();
	}

	public Instruction HoistFNegAboveFMulFDiv(Value fNegOp, Instruction fmfSource)
	{
		Value x = null;
		Value y = null;
		if (Match(fNegOp, m_FMul(m_Value(ref x), m_Value(ref y))))
		{
			// Push into RHS which is more likely to simplify (const or another fneg).
			// FIXME: It would be better to invert the transform.
			return (Instruction)mBuilder.CreateFMulFMF(x, mBuilder.CreateFNegFMF(y, fmfSource), fmfSource);
		}

		if (Match(fNegOp, m_FDiv(m_Value(ref x), m_Value(ref y))))
			return (Instruction)mBuilder.CreateFDivFMF(mBuilder.CreateFNegFMF(x, fmfSource), y, fmfSource);

		if (let ii = AsIntrinsicInst(fNegOp))
		{
			// Make sure to preserve flags and metadata on the call.
			if (ii.IntrinsicID == .Ldexp)
			{
				let fmf = fmfSource.FastMathFlags | ii.FastMathFlags;
				let new_ = mBuilder.CreateCall(ii.CalledFunction, scope Value[](mBuilder.CreateFNegFMF(ii.GetOperand(0), fmf), ii.GetOperand(1)));
				new_.SetFastMathFlags(fmf);
				new_.CopyMetadata(ii);
				return new_;
			}
		}

		return null;
	}

	public Instruction VisitFNeg(Instruction inst)
	{
		let op = inst.GetOperand(0);

		if (let v = InstructionSimplify.SimplifyFNegInst(op, inst.FastMathFlags, SimplifyQuery.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldFNegIntoConstant(inst, mLayout))
			return x;

		Value x = null;
		Value y = null;

		// If we can ignore the sign of zeros: -(X - Y) --> (Y - X)
		if (inst.HasNoSignedZeros && Match(op, m_OneUse(m_FSub(m_Value(ref x), m_Value(ref y)))))
			return Instruction.CreateFSubFMF(y, x, inst);

		Value oneUse = null;
		if (!Match(op, m_OneUse(m_Value(ref oneUse))))
			return null;

		if (let r = HoistFNegAboveFMulFDiv(oneUse, inst))
			return ReplaceInstUsesWith(inst, r);

		// Try to eliminate fneg if at least 1 arm of the select is negated.
		Value cond = null;
		if (Match(oneUse, m_Select(m_Value(ref cond), m_Value(ref x), m_Value(ref y))))
		{
			// Unlike most transforms, this one is not safe to propagate nsz unless
			// it is present on the original select. We union the flags from the select
			// and fneg and then remove nsz if needed.
			void PropagateSelectFMF(Instruction s, bool commonOperand)
			{
				s.CopyFastMathFlags(inst);
				if (let oldSel = AsSelectInst(op))
				{
					let fmf = inst.FastMathFlags | oldSel.FastMathFlags;
					s.SetFastMathFlags(fmf);
					if (!oldSel.HasNoSignedZeros && !commonOperand && !IsGuaranteedNotToBeUndefOrPoison(oldSel.GetOperand(0)))
						s.SetHasNoSignedZeros(false);
				}
			}
			// -(Cond ? -P : Y) --> Cond ? P : -Y
			Value p = null;
			if (Match(x, m_FNeg(m_Value(ref p))))
			{
				let negY = mBuilder.CreateFNegFMF(y, inst, scope $"{y.Name}.neg");
				let newSel = Instruction.CreateSelect(cond, p, negY);
				PropagateSelectFMF(newSel, p == y);
				return newSel;
			}
			// -(Cond ? X : -P) --> Cond ? -X : P
			if (Match(y, m_FNeg(m_Value(ref p))))
			{
				let negX = mBuilder.CreateFNegFMF(x, inst, scope $"{x.Name}.neg");
				let newSel = Instruction.CreateSelect(cond, negX, p);
				PropagateSelectFMF(newSel, p == x);
				return newSel;
			}

			// -(Cond ? X : C) --> Cond ? -X : -C
			// -(Cond ? C : Y) --> Cond ? -C : -Y
			if (Match(x, m_ImmConstant()) || Match(y, m_ImmConstant()))
			{
				let negX = mBuilder.CreateFNegFMF(x, inst, scope $"{x.Name}.neg");
				let negY = mBuilder.CreateFNegFMF(y, inst, scope $"{y.Name}.neg");
				let newSel = Instruction.CreateSelect(cond, negX, negY);
				PropagateSelectFMF(newSel, true);
				return newSel;
			}
		}

		// fneg (copysign x, y) -> copysign x, (fneg y)
		if (Match(oneUse, m_CopySign(m_Value(ref x), m_Value(ref y))))
		{
			// The source copysign has an additional value input, so we can't propagate
			// flags the copysign doesn't also have.
			var fmf = inst.FastMathFlags;
			fmf &= ((User)oneUse).FastMathFlags;
			let negY = mBuilder.CreateFNegFMF(y, fmf);
			let newCopySign = mBuilder.CreateCopySign(x, negY, fmf);
			return ReplaceInstUsesWith(inst, newCopySign);
		}

		// fneg (shuffle x, Mask) --> shuffle (fneg x), Mask
		Span<int32> mask = default;
		if (Match(oneUse, m_Shuffle(m_Value(ref x), m_Poison(), m_Mask(ref mask))))
			return ShuffleVectorInst.Create(mBuilder.CreateFNegFMF(x, inst), mask);

		// fneg (reverse x) --> reverse (fneg x)
		if (Match(oneUse, m_VecReverse(m_Value(ref x))))
		{
			let reverse = mBuilder.CreateVectorReverse(mBuilder.CreateFNegFMF(x, inst));
			return ReplaceInstUsesWith(inst, reverse);
		}

		return null;
	}

	public Instruction VisitFSub(Instruction inst)
	{
		if (let v = InstructionSimplify.SimplifyFSubInst(inst.GetOperand(0), inst.GetOperand(1), inst.FastMathFlags,
			SimplifyQuery.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		if (let x = FoldVectorBinop(inst))
			return x;

		if (let phi = FoldBinopWithPhiOperands(inst))
			return phi;

		// Subtraction from -0.0 is the canonical form of fneg.
		// fsub -0.0, X ==> fneg X
		// fsub nsz 0.0, X ==> fneg nsz X
		//
		// FIXME This matcher does not respect FTZ or DAZ yet:
		// fsub -0.0, Denorm ==> +-0
		// fneg Denorm ==> -Denorm
		Value op = null;
		if (Match(inst, m_FNeg(m_Value(ref op))))
			return Instruction.CreateFNegFMF(op, inst);

		if (let x = FoldFNegIntoConstant(inst, mLayout))
			return x;

		if (let r = FoldFBinOpOfIntCasts(inst))
			return r;

		Value x = null;
		Value y = null;
		Constant c = null;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		// If Op0 is not -0.0 or we can ignore -0.0: Z - (X - Y) --> Z + (Y - X)
		// Canonicalize to fadd to make analysis easier.
		// This can also help codegen because fadd is commutative.
		// Note that if this fsub was really an fneg, the fadd with -0.0 will get
		// killed later. We still limit that particular transform with 'hasOneUse'
		// because an fneg is assumed better/cheaper than a generic fsub.
		if (inst.HasNoSignedZeros || ValueTracking.CannotBeNegativeZero(op0, SimplifyQuery.GetWithInstruction(inst)))
		{
			if (Match(op1, m_OneUse(m_FSub(m_Value(ref x), m_Value(ref y)))))
			{
				let newSub = mBuilder.CreateFSubFMF(y, x, inst);
				return Instruction.CreateFAddFMF(op0, newSub, inst);
			}
		}

		// (-X) - Op1 --> -(X + Op1)
		if (inst.HasNoSignedZeros && (!(op0 is ConstantExpr)) && Match(op0, m_OneUse(m_FNeg(m_Value(ref x)))))
		{
			let fAdd = mBuilder.CreateFAddFMF(x, op1, inst);
			return Instruction.CreateFNegFMF(fAdd, inst);
		}

		if (op0 is Constant)
		{
			if (let si = AsSelectInst(op1))
			{
				if (let nv = FoldOpIntoSelect(inst, si))
					return nv;
			}
		}

		// X - C --> X + (-C)
		// But don't transform constant expressions because there's an inverse fold
		// for X + (-Y) --> X - Y.
		if (Match(op1, m_ImmConstant(ref c)))
		{
			if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, mLayout))
				return Instruction.CreateFAddFMF(op0, negC, inst);
		}

		// X - (-Y) --> X + Y
		if (Match(op1, m_FNeg(m_Value(ref y))))
			return Instruction.CreateFAddFMF(op0, y, inst);

		// Similar to above, but look through a cast of the negated value:
		// X - (fptrunc(-Y)) --> X + fptrunc(Y)
		let ty = inst.mType;
		if (Match(op1, m_OneUse(m_FPTrunc(m_FNeg(m_Value(ref y))))))
			return Instruction.CreateFAddFMF(op0, mBuilder.CreateFPTrunc(y, ty), inst);

		// X - (fpext(-Y)) --> X + fpext(Y)
		if (Match(op1, m_OneUse(m_FPExt(m_FNeg(m_Value(ref y))))))
			return Instruction.CreateFAddFMF(op0, mBuilder.CreateFPExt(y, ty), inst);

		// Similar to above, but look through fmul/fdiv of the negated value:
		// Op0 - (-X * Y) --> Op0 + (X * Y)
		// Op0 - (Y * -X) --> Op0 + (X * Y)
		if (Match(op1, m_OneUse(m_c_FMul(m_FNeg(m_Value(ref x)), m_Value(ref y)))))
		{
			let fMul = mBuilder.CreateFMulFMF(x, y, inst);
			return Instruction.CreateFAddFMF(op0, fMul, inst);
		}
		// Op0 - (-X / Y) --> Op0 + (X / Y)
		// Op0 - (X / -Y) --> Op0 + (X / Y)
		if (Match(op1, m_OneUse(m_FDiv(m_FNeg(m_Value(ref x)), m_Value(ref y)))) ||
			Match(op1, m_OneUse(m_FDiv(m_Value(ref x), m_FNeg(m_Value(ref y))))))
		{
			let fDiv = mBuilder.CreateFDivFMF(x, y, inst);
			return Instruction.CreateFAddFMF(op0, fDiv, inst);
		}

		// Handle special cases for FSub with selects feeding the operation
		if (let v = SimplifySelectsFeedingBinaryOp(inst, op0, op1))
			return ReplaceInstUsesWith(inst, v);

		if (inst.HasAllowReassoc && inst.HasNoSignedZeros)
		{
			// (Y - X) - Y --> -X
			if (Match(op0, m_FSub(m_Specific(op1), m_Value(ref x))))
				return Instruction.CreateFNegFMF(x, inst);

			// Y - (X + Y) --> -X
			// Y - (Y + X) --> -X
			if (Match(op1, m_c_FAdd(m_Specific(op0), m_Value(ref x))))
				return Instruction.CreateFNegFMF(x, inst);

			// (X * C) - X --> X * (C - 1.0)
			if (Match(op0, m_FMul(m_Specific(op1), m_Constant(ref c))))
			{
				if (let cSubOne = ConstantFolding.ConstantFoldBinaryOpOperands(.FSub, c, ConstantFP.Get(ty, 1.0), mLayout))
					return Instruction.CreateFMulFMF(op1, cSubOne, inst);
			}
			// X - (X * C) --> X * (1.0 - C)
			if (Match(op1, m_FMul(m_Specific(op0), m_Constant(ref c))))
			{
				if (let oneSubC = ConstantFolding.ConstantFoldBinaryOpOperands(.FSub, ConstantFP.Get(ty, 1.0), c, mLayout))
					return Instruction.CreateFMulFMF(op0, oneSubC, inst);
			}

			// Reassociate fsub/fadd sequences to create more fadd instructions and
			// reduce dependency chains:
			// ((X - Y) + Z) - Op1 --> (X + Z) - (Y + Op1)
			Value z = null;
			if (Match(op0, m_OneUse(m_c_FAdd(m_OneUse(m_FSub(m_Value(ref x), m_Value(ref y))), m_Value(ref z)))))
			{
				let xz = mBuilder.CreateFAddFMF(x, z, inst);
				let yw = mBuilder.CreateFAddFMF(y, op1, inst);
				return Instruction.CreateFSubFMF(xz, yw, inst);
			}

			Value a0 = null;
			Value a1 = null;
			Value v0 = null;
			Value v1 = null;
			if (Match(op0, m_OneUse(m_Intrinsic(.VectorReduceFadd, m_Value(ref a0), m_Value(ref v0)))) && Match(op1, m_OneUse(m_Intrinsic(.VectorReduceFadd, m_Value(ref a1), m_Value(ref v1)))) && (v0.mType == v1.mType))
			{
				// Difference of sums is sum of differences:
				// add_rdx(A0, V0) - add_rdx(A1, V1) --> add_rdx(A0, V0 - V1) - A1
				let sub = mBuilder.CreateFSubFMF(v0, v1, inst);
				let rdx = mBuilder.CreateIntrinsic(IntrinsicID.VectorReduceFadd, scope IRType[](sub.mType), scope Value[](a0, sub), inst);
				return Instruction.CreateFSubFMF(rdx, a1, inst);
			}

			if (let f = FactorizeFAddFSub(inst, mBuilder))
				return f;

			// TODO: This performs reassociative folds for FP ops. Some fraction of the
			// functionality has been subsumed by simple pattern matching here and in
			// InstSimplify. We should let a dedicated reassociation pass handle more
			// complex pattern matching and remove this from InstCombine.
			if (let v = (scope FAddCombine(mBuilder)).Simplify(inst))
				return ReplaceInstUsesWith(inst, v);

			// (X - Y) - Op1 --> X - (Y + Op1)
			if (Match(op0, m_OneUse(m_FSub(m_Value(ref x), m_Value(ref y)))))
			{
				let fAdd = mBuilder.CreateFAddFMF(y, op1, inst);
				return Instruction.CreateFSubFMF(x, fAdd, inst);
			}
		}

		return null;
	}
}

extension CommonPointerBase
{
	public this(Value lhs, Value rhs)
	{
		var lhs;
		var rhs;
		if (lhs.mType != rhs.mType)
			return;

		// Collect all base pointers of LHS.
		let ptrs = scope HashSet<Value>();
		var ptr = lhs;
		while (true)
		{
			ptrs.Add(ptr);
			if (let gep = AsGEPOperator(ptr))
				ptr = gep.GetOperand(0);
			else
				break;
		}

		// Find common base and collect RHS GEPs.
		bool first = true;
		while (true)
		{
			if (ptrs.Contains(rhs))
			{
				mPtr = rhs;
				break;
			}

			if (let gep = AsGEPOperator(rhs))
			{
				mRHSGEPs.Add(gep);
				if (first)
				{
					first = false;
					mRHSNW = gep.GEPFlags;
				}
				else
					mRHSNW = mRHSNW.IntersectForOffsetAdd(gep.GEPFlags);
				rhs = gep.GetOperand(0);
			}
			else
			{
				// No common base.
				return;
			}
		}

		// Collect LHS GEPs.
		first = true;
		while (true)
		{
			if (lhs == mPtr)
				break;

			let gep = (User)lhs;
			mLHSGEPs.Add(gep);
			if (first)
			{
				first = false;
				mLHSNW = gep.GEPFlags;
			}
			else
				mLHSNW = mLHSNW.IntersectForOffsetAdd(gep.GEPFlags);
			lhs = gep.GetOperand(0);
		}
	}

	/// Whether expanding the GEP chains is expensive.
	public bool IsExpensive
	{
		get
		{
			int numGEPs = 0;
			void ProcessGEPs(List<User> geps)
			{
				bool seenMultiUse = false;
				for (let gep in geps)
				{
					// Only count multi-use GEPs, excluding the first one. For the first one,
					// we will directly reuse the offset. For one-use GEPs, their offset will
					// be folded into a multi-use GEP.
					if (!gep.HasOneUse)
					{
						if (seenMultiUse)
							++numGEPs;
						seenMultiUse = true;
					}
				}
			}
			ProcessGEPs(mLHSGEPs);
			ProcessGEPs(mRHSGEPs);
			return numGEPs > 2;
		}
	}
}
