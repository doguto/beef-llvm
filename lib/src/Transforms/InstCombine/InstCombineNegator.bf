// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineNegator.cpp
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

/// Sinks negations towards the leaves of an expression when that makes them go away.
class Negator
{
	/// Instructions created so far, operands in front of their users.
	List<Instruction> mNewInstructions = new .() ~ delete _;
	FoldingBuilder mBuilder ~ delete _;
	DominatorTree mTree;
	/// The negation as a whole is `sub 0, x`.
	bool mIsTrulyNegation;
	/// Null for values that cannot be negated or are being worked on.
	Dictionary<Value, Value> mNegationsCache = new .() ~ delete _;

	public this(Context context, DataLayout layout, DominatorTree tree, bool isTrulyNegation)
	{
		mBuilder = new TargetBuilder(context, layout);
		mBuilder.mOnInsert = new (inst) => mNewInstructions.Add(inst);
		mTree = tree;
		mIsTrulyNegation = isTrulyNegation;
	}

	// Due to the InstCombine's worklist management, there are no guarantees that
	// each instruction we'll encounter has been visited by InstCombine already.
	// In particular, most importantly for us, that means we have to canonicalize
	// constants to RHS ourselves, since that is helpful sometimes.
	public Value[2] GetSortedOperandsOfBinOp(Instruction inst)
	{
		Value[2] ops = .(inst.GetOperand(0), inst.GetOperand(1));
		if (inst.IsCommutative && (InstCombiner.GetComplexity(inst.GetOperand(0)) < InstCombiner.GetComplexity(inst.GetOperand(1))))
			Swap!(ops[0], ops[1]);
		return ops;
	}

	// FIXME: can this be reworked into a worklist-based algorithm while preserving
	// the depth-first, early bailout traversal?
	public Value VisitImpl(Value v, bool isNSW, int depth)
	{
		var isNSW;
		// -(undef) -> undef.
		if (Match(v, m_Undef()))
			return v;

		// In i1, negation can simply be ignored.
		if (v.mType.IsIntOrIntVectorOf(1))
			return v;

		Value x = null;

		// -(-(X)) -> X.
		if (Match(v, m_Neg(m_Value(ref x))))
			return x;

		// Integral constants can be freely negated.
		if (Match(v, m_AnyIntegralConstant()))
			return ConstantExpr.Neg((Constant)v, false);

		// If we have a non-instruction, then give up.
		if (!(v is Instruction))
			return null;

		// If we have started with a true negation (i.e. `sub 0, %y`), then if we've
		// got instruction that does not require recursive reasoning, we can still
		// negate it even if it has other uses, without increasing instruction count.
		if (!v.HasOneUse && !mIsTrulyNegation)
			return null;

		let inst = (Instruction)v;
		int bitWidth = inst.mType.ScalarSizeInBits;

		// We must preserve the insertion point and debug info that is set in the
		// builder at the time this function is called.
		let guard = scope InsertPointGuard(mBuilder);
		// And since we are trying to negate instruction I, that tells us about the
		// insertion point and the debug info that we need to keep.
		mBuilder.SetInsertPoint(inst);

		// In some cases we can give the answer without further recursion.
		switch (inst.mOpcode)
		{
		case .Add:
			let ops = GetSortedOperandsOfBinOp(inst);
			// `inc` is always negatible.
			if (Match(ops[1], m_One()))
				return mBuilder.CreateNot(ops[0], scope $"{inst.Name}.neg");
		case .Xor:
			// `not` is always negatible.
			if (Match(inst, m_Not(m_Value(ref x))))
				return mBuilder.CreateAdd(x, ConstantInt.Get(x.mType, 1), scope $"{inst.Name}.neg");
		case .AShr, .LShr:
			// Right-shift sign bit smear is negatible.
			APInt op1Val = default;
			if (Match(inst.GetOperand(1), m_APInt(ref op1Val)) && op1Val.IsValue((uint64)(bitWidth - 1)))
			{
				let bo = (inst.mOpcode == .AShr) ? mBuilder.CreateLShr(inst.GetOperand(0), inst.GetOperand(1)) :
					mBuilder.CreateAShr(inst.GetOperand(0), inst.GetOperand(1));
				if (let newInstr = bo as Instruction)
				{
					newInstr.CopyIRFlags(inst);
					newInstr.SetName(scope $"{inst.Name}.neg");
				}
				return bo;
			}
		// While we could negate exact arithmetic shift:
		//   ashr exact %x, C  -->   sdiv exact i8 %x, -1<<C
		// iff C != 0 and C u< bitwidth(%x), we don't want to,
		// because division is *THAT* much worse than a shift.
		case .SExt, .ZExt:
			// `*ext` of i1 is always negatible
			if (inst.GetOperand(0).mType.IsIntOrIntVectorOf(1))
				return (inst.mOpcode == .SExt) ? mBuilder.CreateZExt(inst.GetOperand(0), inst.mType, scope $"{inst.Name}.neg") :
					mBuilder.CreateSExt(inst.GetOperand(0), inst.mType, scope $"{inst.Name}.neg");
		case .Select:
			// If both arms of the select are constants, we don't need to recurse.
			// Therefore, this transform is not limited by uses.
			let sel = inst;
			Constant trueC = null;
			Constant falseC = null;
			if (Match(sel.GetOperand(1), m_ImmConstant(ref trueC)) && Match(sel.GetOperand(2), m_ImmConstant(ref falseC)))
			{
				let negTrueC = ConstantExpr.Neg(trueC);
				let negFalseC = ConstantExpr.Neg(falseC);
				return mBuilder.CreateSelect(sel.GetOperand(0), negTrueC, negFalseC, scope $"{inst.Name}.neg", inst);
			}
		case .Call:
			{
				let ci = AsCmpIntrinsic(inst);
				if ((ci != null) && ci.HasOneUse)
					return mBuilder.CreateIntrinsic(ci.mType, ci.IntrinsicID, scope Value[](ci.RHS, ci.LHS));
			}
		default:
			break;
		// Other instructions require recursive reasoning.
		}

		if ((inst.mOpcode == .Sub) && (inst.HasOneUse || Match(inst.GetOperand(0), m_ImmConstant())))
		{
			// `sub` is always negatible.
			// However, only do this either if the old `sub` doesn't stick around, or
			// it was subtracting from a constant. Otherwise, this isn't profitable.
			return mBuilder.CreateSub(inst.GetOperand(1), inst.GetOperand(0), scope $"{inst.Name}.neg", false, isNSW && inst.HasNoSignedWrap);
		}

		// Some other cases, while still don't require recursion,
		// are restricted to the one-use case.
		if (!v.HasOneUse)
			return null;

		switch (inst.mOpcode)
		{
		case .ZExt:
			// Negation of zext of signbit is signbit splat:
			// 0 - (zext (i8 X u>> 7) to iN) --> sext (i8 X s>> 7) to iN
			let srcOp = inst.GetOperand(0);
			int srcWidth = srcOp.mType.ScalarSizeInBits;
			var fullShift = APInt(srcWidth, (uint64)(srcWidth - 1));
			if (mIsTrulyNegation && Match(srcOp, m_LShr(m_Value(ref x), m_SpecificIntAllowPoison(fullShift))))
			{
				let ashr = mBuilder.CreateAShr(x, fullShift);
				return mBuilder.CreateSExt(ashr, inst.mType);
			}
		case .And:
			Constant shAmt = null;
			// sub(y,and(lshr(x,C),1)) --> add(ashr(shl(x,(BW-1)-C),BW-1),y)
			if (Match(inst, m_And(m_OneUse(m_TruncOrSelf(m_LShr(m_Value(ref x), m_ImmConstant(ref shAmt)))), m_One())))
			{
				int bw = x.mType.ScalarSizeInBits;
				let bwMinusOne = ConstantInt.Get(x.mType, (uint64)(bw - 1));
				var r = mBuilder.CreateShl(x, mBuilder.CreateSub(bwMinusOne, shAmt));
				r = mBuilder.CreateAShr(r, bwMinusOne);
				return mBuilder.CreateTruncOrBitCast(r, inst.mType);
			}
		case .SDiv:
			// `sdiv` is negatible if divisor is not undef/INT_MIN/1.
			// While this is normally not behind a use-check,
			// let's consider division to be special since it's costly.
			if (let op1C = inst.GetOperand(1) as Constant)
			{
				if (!op1C.ContainsUndefOrPoisonElement && op1C.IsNotMinSignedValue && op1C.IsNotOneValue)
				{
					let bo = mBuilder.CreateSDiv(inst.GetOperand(0), ConstantExpr.Neg(op1C), scope $"{inst.Name}.neg");
					if (let newInstr = bo as Instruction)
						newInstr.SetIsExact(inst.IsExact);
					return bo;
				}
			}
		default:
		}


		switch (inst.mOpcode)
		{
		case .Freeze:
			// `freeze` is negatible if its operand is negatible.
			let negOp = Negate(inst.GetOperand(0), isNSW, depth + 1);
			if (negOp == null)
			{
				// Early return.
				return null;
			}
			return mBuilder.CreateFreeze(negOp, scope $"{inst.Name}.neg");
		case .PHI:
			// `phi` is negatible if all the incoming values are negatible.
			let phi = (PHINode)inst;
			let negatedIncomingValues = scope List<Value>();
			for (let use in phi.IncomingUses)
			{
				// Don't negate indvars to avoid infinite loops.
				if (mTree.Dominates(phi.mParent, use))
					return null;
				let negated = Negate(use.mValue, isNSW, depth + 1);
				if (negated == null)
					return null;
				negatedIncomingValues.Add(negated);
			}
			// All incoming values are indeed negatible. Create negated PHI node.
			let negatedPHI = mBuilder.CreatePHI(phi.mType, 0, scope $"{phi.Name}.neg");
			for (int i < phi.NumIncoming)
				negatedPHI.AddIncoming(negatedIncomingValues[i], phi.GetIncomingBlock(i));
			return negatedPHI;
		case .Select:
			if (ValueTracking.IsKnownNegation(inst.GetOperand(1), inst.GetOperand(2), false, false))
			{
				// Of one hand of select is known to be negation of another hand,
				// just swap the hands around.
				let newSelect = inst.Clone();
				// Just swap the operands of the select.
				newSelect.SwapOperands(1, 2);
				// Don't swap prof metadata, we didn't change the branch behavior.
				newSelect.SetName(scope $"{inst.Name}.neg");
				// Poison-generating flags should be dropped
				var tv = newSelect.GetOperand(1);
				var fv = newSelect.GetOperand(2);
				if (Match(tv, m_Neg(m_Specific(fv))))
					((Instruction)tv).DropPoisonGeneratingFlags();
				else if (Match(fv, m_Neg(m_Specific(tv))))
					((Instruction)fv).DropPoisonGeneratingFlags();
				else
				{
					((Instruction)tv).DropPoisonGeneratingFlags();
					((Instruction)fv).DropPoisonGeneratingFlags();
				}
				mBuilder.Insert(newSelect);
				return newSelect;
			}
			// `select` is negatible if both hands of `select` are negatible.
			let negOp1 = Negate(inst.GetOperand(1), isNSW, depth + 1);
			if (negOp1 == null)
			{
				// Early return.
				return null;
			}
			let negOp2 = Negate(inst.GetOperand(2), isNSW, depth + 1);
			if (negOp2 == null)
				return null;
			// Do preserve the metadata!
			return mBuilder.CreateSelect(inst.GetOperand(0), negOp1, negOp2, scope $"{inst.Name}.neg", inst);
		case .ShuffleVector:
			// `shufflevector` is negatible if both operands are negatible.
			let shuf = (ShuffleVectorInst)inst;
			let negOp0 = Negate(inst.GetOperand(0), isNSW, depth + 1);
			if (negOp0 == null)
			{
				// Early return.
				return null;
			}
			let negOp1 = Negate(inst.GetOperand(1), isNSW, depth + 1);
			if (negOp1 == null)
				return null;
			return mBuilder.CreateShuffleVector(negOp0, negOp1, shuf.mMask, scope $"{inst.Name}.neg");
		case .ExtractElement:
			// `extractelement` is negatible if source operand is negatible.
			let eei = inst;
			let negVector = Negate(eei.GetOperand(0), isNSW, depth + 1);
			if (negVector == null)
			{
				// Early return.
				return null;
			}
			return mBuilder.CreateExtractElement(negVector, eei.GetOperand(1), scope $"{inst.Name}.neg");
		case .InsertElement:
			// `insertelement` is negatible if both the source vector and
			// element-to-be-inserted are negatible.
			let iei = inst;
			let negVector = Negate(iei.GetOperand(0), isNSW, depth + 1);
			if (negVector == null)
			{
				// Early return.
				return null;
			}
			let negNewElt = Negate(iei.GetOperand(1), isNSW, depth + 1);
			if (negNewElt == null)
			{
				// Early return.
				return null;
			}
			return mBuilder.CreateInsertElement(negVector, negNewElt, iei.GetOperand(2), scope $"{inst.Name}.neg");
		case .Trunc:
			// `trunc` is negatible if its operand is negatible.
			let negOp = Negate(inst.GetOperand(0), false, depth + 1);
			if (negOp == null)
			{
				// Early return.
				return null;
			}
			return mBuilder.CreateTrunc(negOp, inst.mType, scope $"{inst.Name}.neg");
		case .Shl:
			// `shl` is negatible if the first operand is negatible.
			isNSW &= inst.HasNoSignedWrap;
			if (let negOp0 = Negate(inst.GetOperand(0), isNSW, depth + 1))
				return mBuilder.CreateShl(negOp0, inst.GetOperand(1), scope $"{inst.Name}.neg", false, isNSW);
			// Otherwise, `shl %x, C` can be interpreted as `mul %x, 1<<C`.
			Constant op1C = null;
			if (!Match(inst.GetOperand(1), m_ImmConstant(ref op1C)) || !mIsTrulyNegation)
				return null;
			return mBuilder.CreateMul(inst.GetOperand(0), mBuilder.CreateShl(Constant.AllOnesValue(op1C.mType), op1C), scope $"{inst.Name}.neg",
				false, isNSW);
		case .Or:
			if (!inst.IsDisjoint)
				return null;
			// Don't know how to handle `or` in general.
			let ops = GetSortedOperandsOfBinOp(inst);
			// `or`/`add` are interchangeable when operands have no common bits set.
			// `inc` is always negatible.
			if (Match(ops[1], m_One()))
				return mBuilder.CreateNot(ops[0], scope $"{inst.Name}.neg");
			// Else, just defer to Instruction::Add handling.
			fallthrough;
		case .Add:
			// `add` is negatible if both of its operands are negatible.
			let negatedOps = scope List<Value>();
			let nonNegatedOps = scope List<Value>();
			for (var op in inst.Operands)
			{
				// Can we sink the negation into this operand?
				if (var negOp = Negate(op, false, depth + 1))
				{
					negatedOps.Add(negOp);
					// Successfully negated operand!
					continue;
				}
				// Failed to sink negation into this operand. IFF we started from negation
				// and we manage to sink negation into one operand, we can still do this.
				if (!mIsTrulyNegation)
					return null;
				nonNegatedOps.Add(op);
				// Just record which operand that was.
			}
			// Did we manage to sink negation into both of the operands?
			if (negatedOps.Count == 2)
			{
				// Then we get to keep the `add`!
				return mBuilder.CreateAdd(negatedOps[0], negatedOps[1], scope $"{inst.Name}.neg");
			}
			// Completely failed to sink negation?
			if (nonNegatedOps.Count == 2)
				return null;
			// 0-(a+b) --> (-a)-b
			return mBuilder.CreateSub(negatedOps[0], nonNegatedOps[0], scope $"{inst.Name}.neg");
		case .Xor:
			let ops = GetSortedOperandsOfBinOp(inst);
			// `xor` is negatible if one of its operands is invertible.
			// FIXME: InstCombineInverter? But how to connect Inverter and Negator?
			if (let c = ops[1] as Constant)
			{
				if (mIsTrulyNegation)
				{
					let xor = mBuilder.CreateXor(ops[0], ConstantExpr.Not(c));
					return mBuilder.CreateAdd(xor, ConstantInt.Get(xor.mType, 1), scope $"{inst.Name}.neg");
				}
			}
			return null;
		case .Mul:
			let ops = GetSortedOperandsOfBinOp(inst);
			// `mul` is negatible if one of its operands is negatible.
			Value negatedOp = null;
			Value otherOp = null;
			// First try the second operand, in case it's a constant it will be best to
			// just invert it instead of sinking the `neg` deeper.
			if (let negOp1 = Negate(ops[1], false, depth + 1))
			{
				negatedOp = negOp1;
				otherOp = ops[0];
			}
			else if (let negOp0 = Negate(ops[0], false, depth + 1))
			{
				negatedOp = negOp0;
				otherOp = ops[1];
			}
			else
			{
				// Can't negate either of them.
				return null;
			}
			return mBuilder.CreateMul(negatedOp, otherOp, scope $"{inst.Name}.neg", false, isNSW && inst.HasNoSignedWrap);
		default:
			return null;
		// Don't know, likely not negatible for free.
		}

		Runtime.FatalError("Can't get here. We always return from switch.");
	}

	public Value Negate(Value v, bool isNSW, int depth)
	{

		// Did we already try to negate this value?
		if (mNegationsCache.TryGetValue(v, let cached))
			return cached;

		// We did not find a cached result for negation of V. While there,
		// let's temporairly cache a placeholder value, with the idea that if later
		// during negation we fetch it from cache, we'll know we're in a cycle.
		mNegationsCache[v] = null;

		// No luck. Try negating it for real.
		let negatedV = VisitImpl(v, isNSW, depth);
		// And cache the (real) result for the future.
		mNegationsCache[v] = negatedV;

		return negatedV;
	}

	/// Recurse depth-first and attempt to sink the negation.
	/// FIXME: use worklist?
	Value Run(Value root, bool isNSW)
	{
		let negated = Negate(root, isNSW, 0);
		if (negated == null)
		{
			// We must cleanup newly-inserted instructions, to avoid any potential
			// endless combine looping.
			for (int i = mNewInstructions.Count - 1; i >= 0; i--)
				mNewInstructions[i].EraseFromParent();
			return null;
		}
		return negated;
	}

	/// Attempt to negate \p Root. Retuns nullptr if negation can't be performed,
	/// otherwise returns negated value.
	public static Value Negate(bool lhsIsZero, bool isNSW, Value root, InstCombiner ic)
	{

				let n = scope Negator(root.Context, ic.DataLayout, ic.DominatorTree, lhsIsZero);
		let negated = n.Run(root, isNSW);
		if (negated == null)
			return null;

		// The new instructions are in place already. We must add them to the InstCombine's worklist (in a proper order!) so it can
		// attempt to combine them. They are in def-use order, so nothing fancy, just add them in order.
		for (let inst in n.mNewInstructions)
			ic.mWorklist.Add(inst);
		return negated;
	}

}
