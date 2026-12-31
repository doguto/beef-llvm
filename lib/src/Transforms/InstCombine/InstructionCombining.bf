// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstructionCombining.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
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
	/// Instructions with more users are not sunk.
	const int cMaxSinkNumUsers = 32;

	// Return true, if No Signed Wrap should be maintained for I.
	// The No Signed Wrap flag can be kept if the operation "B (I.getOpcode) C",
	// where both B and C should be ConstantInts, results in a constant that does
	// not overflow. This function only handles the Add/Sub/Mul opcodes. For
	// all other opcodes, the function conservatively returns false.
	static bool MaintainNoSignedWrap(Instruction inst, Value b, Value c)
	{
		let obo = AsOverflowingBinaryOperator(inst);
		if ((obo == null) || !obo.HasNoSignedWrap)
			return false;

		APInt bVal = default;
		APInt cVal = default;
		if (!Match(b, m_APInt(ref bVal)) || !Match(c, m_APInt(ref cVal)))
			return false;

		// We reason about Add/Sub/Mul Only.
		bool overflow = false;
		switch (inst.mOpcode)
		{
		case .Add:
			bVal.SAddOv(cVal, out overflow);
		case .Sub:
			bVal.SSubOv(cVal, out overflow);
		case .Mul:
			bVal.SMulOv(cVal, out overflow);
		default:
			// Conservatively return false for other opcodes.
			return false;
		}
		return !overflow;
	}

	static bool HasNoUnsignedWrap(Instruction inst)
	{
		let obo = AsOverflowingBinaryOperator(inst);
		return (obo != null) && obo.HasNoUnsignedWrap;
	}

	static bool HasNoSignedWrap(Instruction inst)
	{
		let obo = AsOverflowingBinaryOperator(inst);
		return (obo != null) && obo.HasNoSignedWrap;
	}

	/// Conservatively clears subclassOptionalData after a reassociation or
	/// commutation. We preserve fast-math flags when applicable as they can be
	/// preserved.
	static void ClearSubclassDataAfterReassociation(Instruction inst)
	{
		var inst;
		let fpmo = AsFPMathOperator(inst);
		if (fpmo == null)
		{
			inst.mFlags = .None;
			return;
		}

		let fmf = inst.FastMathFlags;
		inst.mFlags = .None;
		inst.SetFastMathFlags(fmf);
	}

	/// Combine constant operands of associative operations either before or after a
	/// cast to eliminate one of the associative operations:
	/// (op (cast (op X, C2)), C1) --> (cast (op X, op (C1, C2)))
	/// (op (cast (op X, C2)), C1) --> (op (cast X), op (C1, C2))
	static bool SimplifyAssocCastAssoc(Instruction binOp1, InstCombiner ic)
	{
		let cast = AsCastInst(binOp1.GetOperand(0));
		if ((cast == null) || !cast.HasOneUse)
			return false;

		// TODO: Enhance logic for other casts and remove this check.
		Opcode castOpcode = cast.mOpcode;
		if (castOpcode != .ZExt)
			return false;

		// TODO: Enhance logic for other BinOps and remove this check.
		if (!binOp1.IsBitwiseLogicOp)
			return false;

		Opcode assocOpcode = binOp1.mOpcode;
		let binOp2 = AsBinaryOperator(cast.GetOperand(0));
		if ((binOp2 == null) || !binOp2.HasOneUse || (binOp2.mOpcode != assocOpcode))
			return false;

		Constant c1 = null;
		Constant c2 = null;
		if (!Match(binOp1.GetOperand(1), m_Constant(ref c1)) || !Match(binOp2.GetOperand(1), m_Constant(ref c2)))
			return false;

		// TODO: This assumes a zext cast.
		// Eg, if it was a trunc, we'd cast C1 to the source type because casting C2
		// to the destination type might lose bits.
		// Fold the constants together in the destination type:
		// (op (cast (op X, C2)), C1) --> (op (cast X), FoldedC)
		let dl = ic.DataLayout;
		let destTy = c1.mType;
		let castC2 = ConstantFolding.ConstantFoldCastOperand(castOpcode, c2, destTy, dl);
		if (castC2 == null)
			return false;
		let foldedC = ConstantFolding.ConstantFoldBinaryOpOperands(assocOpcode, c1, castC2, dl);
		if (foldedC == null)
			return false;

		ic.ReplaceOperand(cast, 0, binOp2.GetOperand(0));
		ic.ReplaceOperand(binOp1, 1, foldedC);
		binOp1.DropPoisonGeneratingFlags();
		cast.DropPoisonGeneratingFlags();
		return true;
	}

	/// Return whether "X LOp (Y ROp Z)" is always equal to
	/// "(X LOp Y) ROp (X LOp Z)".
	static bool LeftDistributesOverRight(Opcode lOp, Opcode rOp)
	{
		// X & (Y | Z) <--> (X & Y) | (X & Z)
		// X & (Y ^ Z) <--> (X & Y) ^ (X & Z)
		if (lOp == .And)
			return (rOp == .Or) || (rOp == .Xor);

		// X | (Y & Z) <--> (X | Y) & (X | Z)
		if (lOp == .Or)
			return rOp == .And;

		// X * (Y + Z) <--> (X * Y) + (X * Z)
		// X * (Y - Z) <--> (X * Y) - (X * Z)
		if (lOp == .Mul)
			return (rOp == .Add) || (rOp == .Sub);

		return false;
	}

	/// Return whether "(X LOp Y) ROp Z" is always equal to
	/// "(X ROp Z) LOp (Y ROp Z)".
	static bool RightDistributesOverLeft(Opcode lOp, Opcode rOp)
	{
		if (rOp.IsCommutative)
			return LeftDistributesOverRight(rOp, lOp);

		// (X {&|^} Y) >> Z <--> (X >> Z) {&|^} (Y >> Z) for all shifts.
		return lOp.IsBitwiseLogicOp && rOp.IsShift;
		// TODO: It would be nice to handle division, aka "(X + Y)/Z = X/Z + Y/Z",
		// but this requires knowing that the addition does not overflow and other
		// such subtleties.
	}

	/// This function returns identity value for given opcode, which can be used to
	/// factor patterns like (X * 2) + X ==> (X * 2) + (X * 1) ==> X * (2 + 1).
	static Value GetIdentityValue(Opcode opcode, Value v)
	{
		if (v is Constant)
			return null;

		return ConstantExpr.BinOpIdentity(opcode, v.mType);
	}

	/// This function predicates factorization using distributive laws. By default,
	/// it just returns the 'Op' inputs. But for special-cases like
	/// 'add(shl(X, 5), ...)', this function will have TopOpcode == Instruction::Add
	/// and Op = shl(X, 5). The 'shl' is treated as the more general 'mul X, 32' to
	/// allow more factorization opportunities.
	static Opcode GetBinOpsForFactorization(Opcode topOpcode, Instruction op, ref Value lhs, ref Value rhs, Instruction otherOp)
	{
		lhs = op.GetOperand(0);
		rhs = op.GetOperand(1);
		if ((topOpcode == .Add) || (topOpcode == .Sub))
		{
			Constant c = null;
			if (Match(op, m_Shl(m_Value(), m_ImmConstant(ref c))))
			{
				// X << C --> X * (1 << C)
				rhs = ConstantFold.FoldBinary(.Shl, ConstantInt.Get(op.mType, 1), c);
				return .Mul;
			}
			// TODO: We can add other conversions e.g. shr => div etc.
		}
		if (topOpcode.IsBitwiseLogicOp)
		{
			if ((otherOp != null) && (otherOp.mOpcode == .AShr) && Match(op, m_LShr(m_NonNegative(), m_Value())))
			{
				// lshr nneg C, X --> ashr nneg C, X
				return .AShr;
			}
		}
		return op.mOpcode;
	}

	/// This tries to simplify binary operations by factorizing out common terms
	/// (e. g. "(A*B)+(A*C)" -> "A*(B+C)").
	static Value TryFactorization(Instruction inst, SimplifyQuery sq, FoldingBuilder builder, Opcode innerOpcode, Value a, Value b, Value c, Value d)
	{
		var c;
		var d;

		Value v = null;
		Value retVal = null;
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		Opcode topLevelOpcode = inst.mOpcode;

		// Does "X op' Y" always equal "Y op' X"?
		bool innerCommutative = innerOpcode.IsCommutative;

		// Does "X op' (Y op Z)" always equal "(X op' Y) op (X op' Z)"?
		if (LeftDistributesOverRight(innerOpcode, topLevelOpcode))
		{
			// Does the instruction have the form "(A op' B) op (A op' D)" or, in the
			// commutative case, "(A op' B) op (C op' A)"?
			if ((a == c) || (innerCommutative && (a == d)))
			{
				if (a != c)
					Swap!(c, d);
				// Consider forming "A op' (B op D)".
				// If "B op D" simplifies then it can be formed with no cost.
				v = InstructionSimplify.SimplifyBinOp(topLevelOpcode, b, d, sq.GetWithInstruction(inst));

				// If "B op D" doesn't simplify then only go on if one of the existing
				// operations "A op' B" and "C op' D" will be zapped as no longer used.
				if ((v == null) && (lhs.HasOneUse || rhs.HasOneUse))
					v = builder.CreateBinOp(topLevelOpcode, b, d, rhs.Name);
				if (v != null)
					retVal = builder.CreateBinOp(innerOpcode, a, v);
			}
		}

		// Does "(X op Y) op' Z" always equal "(X op' Z) op (Y op' Z)"?
		if ((retVal == null) && RightDistributesOverLeft(topLevelOpcode, innerOpcode))
		{
			// Does the instruction have the form "(A op' B) op (C op' B)" or, in the
			// commutative case, "(A op' B) op (B op' D)"?
			if ((b == d) || (innerCommutative && (b == c)))
			{
				if (b != d)
					Swap!(c, d);
				// Consider forming "(A op C) op' B".
				// If "A op C" simplifies then it can be formed with no cost.
				v = InstructionSimplify.SimplifyBinOp(topLevelOpcode, a, c, sq.GetWithInstruction(inst));

				// If "A op C" doesn't simplify then only go on if one of the existing
				// operations "A op' B" and "C op' D" will be zapped as no longer used.
				if ((v == null) && (lhs.HasOneUse || rhs.HasOneUse))
					v = builder.CreateBinOp(topLevelOpcode, a, c, lhs.Name);
				if (v != null)
					retVal = builder.CreateBinOp(innerOpcode, v, b);
			}
		}

		if (retVal == null)
			return null;

		retVal.TakeName(inst);

		// Try to add no-overflow flags to the final value.
		if (IsBinaryOperator(retVal))
		{
			bool hasNSW = false;
			bool hasNUW = false;
			if (IsOverflowingBinaryOperator(inst))
			{
				hasNSW = inst.HasNoSignedWrap;
				hasNUW = inst.HasNoUnsignedWrap;
			}
			if (let lobo = AsOverflowingBinaryOperator(lhs))
			{
				hasNSW &= lobo.HasNoSignedWrap;
				hasNUW &= lobo.HasNoUnsignedWrap;
			}

			if (let robo = AsOverflowingBinaryOperator(rhs))
			{
				hasNSW &= robo.HasNoSignedWrap;
				hasNUW &= robo.HasNoUnsignedWrap;
			}

			if ((topLevelOpcode == .Add) && (innerOpcode == .Mul))
			{
				// We can propagate 'nsw' if we know that
				//  %Y = mul nsw i16 %X, C
				//  %Z = add nsw i16 %Y, %X
				// =>
				//  %Z = mul nsw i16 %X, C+1
				//
				// iff C+1 isn't INT_MIN
				APInt cInt = default;
				if (Match(v, m_APInt(ref cInt)) && !cInt.IsSignedMin)
					((Instruction)retVal).SetHasNoSignedWrap(hasNSW);

				// nuw can be propagated with any constant or nuw value.
				((Instruction)retVal).SetHasNoUnsignedWrap(hasNUW);
			}
		}
		return retVal;
	}

	static (Value, Value)? MatchSymmetricPhiNodesPair(PHINode lhs, PHINode rhs)
	{
		if (lhs.mParent != rhs.mParent)
			return null;

		if (lhs.NumIncoming < 2)
			return null;

		if (lhs.NumIncoming != rhs.NumIncoming)
			return null;
		for (int i < lhs.NumIncoming)
		{
			if (lhs.GetIncomingBlock(i) != rhs.GetIncomingBlock(i))
				return null;
		}

		var l0 = lhs.GetIncomingValue(0);
		var r0 = rhs.GetIncomingValue(0);

		for (int i = 1, int end = lhs.NumIncoming; i != end; i++)
		{
			let l1 = lhs.GetIncomingValue(i);
			let r1 = rhs.GetIncomingValue(i);

			if (((l0 == l1) && (r0 == r1)) || ((l0 == r1) && (r0 == l1)))
				continue;

			return null;
		}

		return (l0, r0);
	}

	static Value SimplifyOperationIntoSelectOperand(Instruction inst, Instruction si, bool isTrueArm)
	{
		let ops = scope List<Value>();
		for (var op in inst.Operands)
		{
			Value v = null;
			if (op == si)
				v = isTrueArm ? si.GetOperand(1) : si.GetOperand(2);
			else if (Match(si.GetOperand(0),
				m_SpecificICmp(SameSignPredicate(isTrueArm ? CmpPredicate.IEQ : CmpPredicate.INE), m_Specific(op), m_Value(ref v))) &&
				IsGuaranteedNotToBeUndefOrPoison(v))
			{
				// Pass
			}
			else if (Match(op, m_ZExt(m_Specific(si.GetOperand(0)))))
				v = isTrueArm ? ConstantInt.Get(op.mType, 1) : Constant.NullValue(op.mType);
			else
				v = op;
			ops.Add(v);
		}

		return InstructionSimplify.SimplifyInstructionWithOperands(inst, ops, SimplifyQuery(inst.DataLayout));
	}

	static Value FoldOperationIntoSelectOperand(Instruction inst, Instruction si, Value newOp, InstCombiner ic)
	{
		let clone = inst.Clone();
		clone.ReplaceUsesOfWith(si, newOp);
		clone.DropUBImplyingMetadata();
		ic.InsertNewInstBefore(clone, inst);
		return clone;
	}

	static Value SimplifyInstructionWithPHI(Instruction inst, PHINode pn, Value inValue, BasicBlock inBB, DataLayout dl, SimplifyQuery sq)
	{
		// NB: It is a precondition of this transform that the operands be
		// phi translatable!
		let ops = scope List<Value>();
		for (let op in inst.Operands)
		{
			if (op == pn)
				ops.Add(inValue);
			else
				ops.Add(op.DoPHITranslation(pn.mParent, inBB));
		}

		// Don't consider the simplification successful if we get back a constant
		// expression. That's just an instruction in hiding.
		// Also reject the case where we simplify back to the phi node. We wouldn't
		// be able to remove it in that case.
		let newVal = InstructionSimplify.SimplifyInstructionWithOperands(inst, ops, sq.GetWithInstruction(inBB.Terminator));
		if ((newVal != null) && (newVal != pn) && !Match(newVal, m_ConstantExpr()))
			return newVal;

		// Check if incoming PHI value can be replaced with constant
		// based on implied condition.
		let terminatorBI = AsBranchInst(inBB.Terminator);
		let iCmp = AsICmpInst(inst);
		if ((terminatorBI != null) && terminatorBI.IsConditional && (terminatorBI.GetSuccessor(0) != terminatorBI.GetSuccessor(1)) && (iCmp != null))
		{
			bool lhsIsTrue = terminatorBI.GetSuccessor(0) == pn.mParent;
			bool? impliedCond = IsImpliedCondition(terminatorBI.GetOperand(0), iCmp.CmpPredicate, ops[0], ops[1], dl, lhsIsTrue);
			if (impliedCond.HasValue)
				return ConstantInt.Bool(inst.mType, impliedCond.Value);
		}

		return null;
	}

	static bool ShouldMergeGEPs(User gep, User src)
	{
		// If this GEP has only 0 indices, it is the same pointer as
		// Src. If Src is not a trivial GEP too, don't combine
		// the indices.
		if (gep.HasAllZeroIndices && !src.HasAllZeroIndices && !src.HasOneUse)
			return false;
		return true;
	}

	// Get the result of `Vector Op Splat` (or Splat Op Vector if SplatLHS).
	static Constant ConstantFoldBinOpWithSplat(Opcode opcode, Constant vector, Constant splat, bool splatLHS, DataLayout dl)
	{
		let ec = vector.mType.ElementCount;
		var lhs = ConstantAggregate.Splat(ec, splat);
		var rhs = vector;
		if (!splatLHS)
			Swap!(lhs, rhs);
		return ConstantFolding.ConstantFoldBinaryOpOperands(opcode, lhs, rhs, dl);
	}

	/// Determine nowrap flags for (gep (gep p, x), y) to (gep p, (x + y))
	/// transform.
	static GEPNoWrapFlags GetMergedGEPNoWrapFlags(User gep1, User gep2)
	{
		return gep1.GEPFlags.IntersectForOffsetAdd(gep2.GEPFlags);
	}

	/// Thread a GEP operation with constant indices through the constant true/false
	/// arms of a select.
	static Instruction FoldSelectGEP(GetElementPtrInst gep, FoldingBuilder builder)
	{
		if (!gep.HasAllConstantIndices)
			return null;

		Instruction sel = null;
		Value cond = null;
		Constant trueC = null;
		Constant falseC = null;
		if (!Match(gep.GetOperand(0), m_Instruction(ref sel)) ||
			(!Match(sel, m_Select(m_Value(ref cond), m_Constant(ref trueC), m_Constant(ref falseC)))))
			return null;

		// gep (select Cond, TrueC, FalseC), IndexC --> select Cond, TrueC', FalseC'
		// Propagate 'inbounds' and metadata from existing instructions.
		// Note: using IRBuilder to create the constants for efficiency.
		let indexC = scope List<Value>()..AddRange(gep.Indices);
		let nw = gep.GEPFlags;
		let ty = gep.GEPSourceType;
		let newTrueC = builder.CreateGEP(ty, trueC, indexC, "", nw);
		let newFalseC = builder.CreateGEP(ty, falseC, indexC, "", nw);
		return Instruction.CreateSelect(cond, newTrueC, newFalseC, "", null, sel);
	}

	// Canonicalization:
	// gep T, (gep i8, base, C1), (Index + C2) into
	// gep T, (gep i8, base, C1 + C2 * sizeof(T)), Index
	static Instruction CanonicalizeGEPOfConstGEPI8(GetElementPtrInst gep, User src, InstCombiner ic)
	{
		if ((gep.NumOperands - 1) != 1)
			return null;
		let dl = ic.DataLayout;
		Value baseValue = null;
		APInt c1 = default;
		if (!Match(src, m_PtrAdd(m_Value(ref baseValue), m_APInt(ref c1))))
			return null;
		Value varIndex = null;
		APInt c2 = default;
		let ptrTy = src.mType.ScalarType;
		int indexSizeInBits = dl.IndexBits(ptrTy.AddressSpace);
		if (!Match(gep.GetOperand(1), m_AddLike(m_Value(ref varIndex), m_APInt(ref c2))))
			return null;
		if ((c1.Width != indexSizeInBits) || (c2.Width != indexSizeInBits))
			return null;
		let baseType = gep.GEPSourceType;
		if (baseType.IsScalableVector)
			return null;
		let typeSize = APInt(indexSizeInBits, dl.TypeAllocSize(baseType));
		let newOffset = (typeSize * c2) + c1;
		if (newOffset.IsZero || (src.HasOneUse && gep.GetOperand(1).HasOneUse))
		{
			var flags = GEPNoWrapFlags.None();
			if (gep.HasNoUnsignedWrap && ((User)src).HasNoUnsignedWrap && Match(gep.GetOperand(1), m_NUWAddLike(m_Value(), m_Value())))
			{
				flags |= GEPNoWrapFlags.NoUnsignedWrap();
				if (gep.IsInBounds && ((User)src).IsInBounds)
					flags |= GEPNoWrapFlags.InBounds();
			}

			let gepConst = ic.mBuilder.CreatePtrAdd(baseValue, ConstantInt.Get(ic.mBuilder.mContext, newOffset), "", flags);
			return GetElementPtrInst.Create(baseType, gepConst, scope Value[](varIndex), flags);
		}

		return null;
	}

	/// Combine constant offsets separated by variable offsets.
	/// ptradd (ptradd (ptradd p, C1), x), C2 -> ptradd (ptradd p, x), C1+C2
	static Instruction CombineConstantOffsets(GetElementPtrInst gep, InstCombiner ic)
	{
		if (!gep.HasAllConstantIndices)
			return null;

		var nw = GEPNoWrapFlags.All();
		let skipped = scope List<GetElementPtrInst>();
		var innerGEP = gep.GetOperand(0) as GetElementPtrInst;
		while (true)
		{
			if (innerGEP == null)
				return null;

			nw = nw.IntersectForReassociate(innerGEP.GEPFlags);
			if (innerGEP.HasAllConstantIndices)
				break;

			if (!innerGEP.HasOneUse)
				return null;

			skipped.Add(innerGEP);
			innerGEP = innerGEP.GetOperand(0) as GetElementPtrInst;
		}

		// The two constant offset GEPs are directly adjacent: Let normal offset
		// merging handle it.
		if (skipped.IsEmpty)
			return null;

		// FIXME: This one-use check is not strictly necessary. Consider relaxing it
		// if profitable.
		if (!innerGEP.HasOneUse)
			return null;

		// Don't bother with vector splats.
		let ty = gep.mType;
		if (innerGEP.mType != ty)
			return null;

		let dl = ic.DataLayout;
		var offset = APInt(dl.IndexBits(ty.AddressSpace), 0);
		if (!gep.AccumulateConstantOffset(dl, ref offset) || !innerGEP.AccumulateConstantOffset(dl, ref offset))
			return null;

		ic.ReplaceOperand(skipped.Back, 0, innerGEP.GetOperand(0));
		for (let skippedGEP in skipped)
			skippedGEP.SetNoWrapFlags(nw);

		return ic.ReplaceInstUsesWith(gep,
			ic.mBuilder.CreatePtrAdd(skipped.Front, ConstantInt.Get(ic.mBuilder.mContext, offset), "", nw.IntersectForOffsetAdd(gep.GEPFlags)));
	}

	/// Return true if we should canonicalize the gep to an i8 ptradd.
	static bool ShouldCanonicalizeGEPToPtrAdd(GetElementPtrInst gep)
	{
		let ptrOp = gep.GetOperand(0);
		let gepEltType = gep.GEPSourceType;
		if (gepEltType.IsIntegerOf(8))
			return false;

		// Canonicalize scalable GEPs to an explicit offset using the llvm.vscale
		// intrinsic. This has better support in BasicAA.
		if (gepEltType.IsScalable)
			return true;

		// gep i32 p, mul(O, C) -> gep i8, p, mul(O, C*4) to fold the two multiplies
		// together.
		if (((gep.NumOperands - 1) == 1) &&
			Match(gep.GetOperand(1), m_OneUse(m_CombineOr(m_Mul(m_Value(), m_ConstantInt()), m_Shl(m_Value(), m_ConstantInt())))))
			return true;

		// gep (gep %p, C1), %x, C2 is expanded so the two constants can
		// possibly be merged together.
		let ptrOpGep = AsGEPOperator(ptrOp);
		return (ptrOpGep != null) && ptrOpGep.HasAllConstantIndices && AnyOf(gep.Indices, scope [&] (v) =>
			{
				APInt c = default;
				return Match(v, m_APInt(ref c)) && !c.IsZero;
			});
	}

	static Instruction FoldGEPOfPhi(GetElementPtrInst gep, PHINode pn, FoldingBuilder builder)
	{
		let op1 = pn.GetIncomingValue(0) as GetElementPtrInst;
		if (op1 == null)
			return null;

		// Don't fold a GEP into itself through a PHI node. This can only happen
		// through the back-edge of a loop. Folding a GEP into itself means that
		// the value of the previous iteration needs to be stored in the meantime,
		// thus requiring an additional register variable to be live, but not
		// actually achieving anything (the GEP still needs to be executed once per
		// loop iteration).
		if (op1 == gep)
			return null;
		var nw = op1.GEPFlags;

		int di = -1;

		for (int i = 1; i < pn.NumIncoming; i++)
		{
			let op2 = pn.GetIncomingValue(i) as GetElementPtrInst;
			if ((op2 == null) || (op1.NumOperands != op2.NumOperands) || (op1.GEPSourceType != op2.GEPSourceType))
				return null;

			// As for Op1 above, don't try to fold a GEP into itself.
			if (op2 == gep)
				return null;

			// Keep track of the type as we walk the GEP.
			IRType curTy = null;

			for (int j = 0, int f = op1.NumOperands; j != f; j++)
			{
				if (op1.GetOperand(j).mType != op2.GetOperand(j).mType)
					return null;

				if (op1.GetOperand(j) != op2.GetOperand(j))
				{
					if (di == (-1))
					{
						// We have not seen any differences yet in the GEPs feeding the
						// PHI yet, so we record this one if it is allowed to be a
						// variable.
						// The first two arguments can vary for any GEP, the rest have to be
						// static for struct slots
						if (j > 1)
						{
							if (curTy.IsStruct)
								return null;
						}

						di = j;
					}
					else
					{
						// The GEP is different by more than one input. While this could be
						// extended to support GEPs that vary by more than one variable it
						// doesn't make sense since it greatly increases the complexity and
						// would result in an R+R+R addressing mode which no backend
						// directly supports and would need to be broken into several
						// simpler instructions anyway.
						return null;
					}
				}

				// Sink down a layer of the type for the next iteration.
				if (j > 0)
				{
					if (j == 1)
						curTy = op1.GEPSourceType;
					else
						curTy = GetElementPtrInst.GetTypeAtIndices(curTy, scope Value[](null, op1.GetOperand(j)));
				}
			}

			nw &= op2.GEPFlags;
		}

		// If not all GEPs are identical we'll have to create a new PHI node.
		// Check that the old PHI node has only one use so that it will get
		// removed.
		if ((di != (-1)) && !pn.HasOneUse)
			return null;

		let newGEP = (GetElementPtrInst)op1.Clone();
		newGEP.SetNoWrapFlags(nw);

		if (di == (-1))
		{
			// All the GEPs feeding the PHI are identical. Clone one down into our
			// BB so that it can be merged with the current GEP.
		}
		else
		{
			// All the GEPs feeding the PHI differ at a single offset. Clone a GEP
			// into the current block so it can be merged, and create a new PHI to
			// set that index.
			PHINode newPN = null;
			{
				let guard = scope InsertPointGuard(builder);
				builder.SetInsertPoint(pn);
				newPN = builder.CreatePHI(op1.GetOperand(di).mType, pn.NumIncoming);
			}

			for (int i < pn.NumIncoming)
				newPN.AddIncoming(((User)pn.GetIncomingValue(i)).GetOperand(di), pn.GetIncomingBlock(i));

			newGEP.SetOperand(di, newPN);
		}

		let point = gep.mParent.FirstInsertionPt;
		InsertNamed(newGEP, gep.mParent, point.mInst, point.mAtHead);
		return newGEP;
	}

	static bool IsNeverEqualToUnescapedAlloc(Value v, TargetLibraryInfo tli, Instruction ai)
	{
		if (v is ConstantPointerNull)
			return true;
		if (let li = AsLoadInst(v))
			return li.Pointer is GlobalVariable;
		// Two distinct allocations will never be equal.
		return MemoryBuiltins.IsAllocLike(v, tli) && (v != ai);
	}

	/// Given a call CB which uses an address UsedV, return true if we can prove the
	/// call's only possible effect is storing to V.
	static bool IsRemovableWrite(CallBase cb, Value usedV, TargetLibraryInfo tli)
	{
		if (cb.HasUses)
		{
			// TODO: add recursion if returned attribute is present
			return false;
		}

		if (cb.IsTerminator)
		{
			// TODO: remove implementation restriction
			return false;
		}

		if (!cb.WillReturn || !cb.DoesNotThrow)
			return false;

		// If the only possible side effect of the call is writing to the alloca,
		// and the result isn't used, we can safely remove any reads implied by the
		// call including those which might read the alloca itself.
		MemoryLocation? dest = MemoryLocation.GetForWrites(cb, tli);
		return dest.HasValue && (dest.Value.mPtr == usedV);
	}

	static ModRefInfo? IsAllocSiteRemovable(Instruction ai, List<Instruction> users, TargetLibraryInfo tli, bool knowInit)
	{
		let worklist = scope List<Instruction>();
		StringView family = (ai is CallBase) ? MemoryBuiltins.GetFamily((CallBase)ai, tli) : default;
		worklist.Add(ai);
		ModRefInfo access = knowInit ? ModRefInfo.NoModRef : ModRefInfo.Mod;

		repeat
		{
			let pi = worklist.PopBack();
			for (let u in pi.Users)
			{
				var inst = (Instruction)u;
				switch (inst.mOpcode)
				{
				// Give up the moment we see something we can't handle.
				case .AddrSpaceCast, .BitCast, .GetElementPtr:
					users.Add(inst);
					worklist.Add(inst);
					continue;
				case .ICmp:
					let ici = (CmpInst)inst;
					// We can fold eq/ne comparisons with null to false/true, respectively.
					// We also fold comparisons in some conditions provided the alloc has
					// not escaped (see isNeverEqualToUnescapedAlloc).
					if (!ici.mPredicate.IsEquality)
						return null;
					int otherIndex = (ici.GetOperand(0) == pi) ? 1 : 0;
					if (!IsNeverEqualToUnescapedAlloc(ici.GetOperand(otherIndex), tli, ai))
						return null;

					// Do not fold compares to aligned_alloc calls, as they may have to
					// return null in case the required alignment cannot be satisfied,
					// unless we can prove that both alignment and size are valid.
					bool AlignmentAndSizeKnownValid(CallBase cb)
					{
						// Check if alignment and size of a call to aligned_alloc is valid,
						// that is alignment is a power-of-2 and the size is a multiple of the
						// alignment.
						APInt alignment = default;
						APInt size = default;
						return Match(cb.GetOperand(0), m_APInt(ref alignment)) && Match(cb.GetOperand(1), m_APInt(ref size)) &&
							alignment.IsPowerOf2 && size.URem(alignment).IsZero;
					}
					let cb = ai as CallBase;
					LibFunc theLibFunc = default;
					if ((cb != null) && tli.GetLibFunc(cb.CalledFunction, out theLibFunc) && tli.Has(theLibFunc) && (theLibFunc == .AlignedAlloc) &&
						!AlignmentAndSizeKnownValid(cb))
						return null;
					users.Add(inst);
					continue;
				case .Call:
					// Ignore no-op and store intrinsics.
					if (let ii = AsIntrinsicInst(inst))
					{
						switch (ii.IntrinsicID)
						{
						case .Memmove, .Memcpy, .Memset:
							let mi = (CallBase)ii;
							if (mi.IsVolatileMemIntrinsic)
								return null;
							// Note: this could also be ModRef, but we can still interpret that
							// as just Mod in that case.
							ModRefInfo newAccess = (mi.GetOperand(0) == pi) ? ModRefInfo.Mod : ModRefInfo.Ref;
							if ((access & (~newAccess)) != .NoModRef)
								return null;
							access |= newAccess;
							fallthrough;
						case .Assume, .InvariantStart, .InvariantEnd, .LifetimeStart, .LifetimeEnd, .Objectsize:
							users.Add(inst);
							continue;
						case .LaunderInvariantGroup, .StripInvariantGroup:
							users.Add(inst);
							worklist.Add(inst);
							continue;
						default:
							return null;
						}
					}

					if (!family.IsEmpty && (MemoryBuiltins.GetFreedOperand((CallBase)inst, tli) == pi) &&
						(MemoryBuiltins.GetFamily((CallBase)inst, tli) == family))
					{
						users.Add(inst);
						continue;
					}

					if (!family.IsEmpty && (MemoryBuiltins.GetReallocatedOperand((CallBase)inst) == pi) &&
						(MemoryBuiltins.GetFamily((CallBase)inst, tli) == family))
					{
						users.Add(inst);
						worklist.Add(inst);
						continue;
					}

					if (!access.IsRef && IsRemovableWrite((CallBase)inst, pi, tli))
					{
						access |= ModRefInfo.Mod;
						users.Add(inst);
						continue;
					}

					return null;
				case .Store:
					let si = (MemoryInst)inst;
					if (si.IsVolatile || (si.Pointer != pi))
						return null;
					if (access.IsRef)
						return null;
					access |= ModRefInfo.Mod;
					users.Add(inst);
					continue;
				case .Load:
					let li = (MemoryInst)inst;
					if (li.IsVolatile || (li.Pointer != pi))
						return null;
					if (access.IsMod)
						return null;
					access |= ModRefInfo.Ref;
					users.Add(inst);
					continue;
				default:
					return null;
				}
			}
		}
		while (!worklist.IsEmpty);

		return access;
	}

	/// Move the call to free before a NULL test.
	///
	/// Check if this free is accessed after its argument has been test
	/// against NULL (property 0).
	/// If yes, it is legal to move this call in its predecessor block.
	///
	/// The move is performed only if the block containing the call to free
	/// will be removed, i.e.:
	/// 1. it has only one predecessor P, and P has two successors
	/// 2. it contains the call, noops, and an unconditional branch
	/// 3. its successor is the same as its predecessor's successor
	///
	/// The profitability is out-of concern here and this function should
	/// be called only if the caller knows this transformation would be
	/// profitable (e.g., for code size).
	static Instruction TryToMoveFreeBeforeNullTest(CallBase fi, DataLayout dl)
	{
		let op = fi.GetOperand(0);
		let freeInstrBB = fi.mParent;
		let predBB = freeInstrBB.SinglePredecessor;

		// Validate part of constraint #1: Only one predecessor
		// FIXME: We can extend the number of predecessor, but in that case, we
		//        would duplicate the call to free in each predecessor and it may
		//        not be profitable even for code size.
		if (predBB == null)
			return null;

		// Validate constraint #2: Does this block contains only the call to
		//                         free, noops, and an unconditional branch?
		BasicBlock succBB = null;
		let freeInstrBBTerminator = freeInstrBB.Terminator;
		if (!Match(freeInstrBBTerminator, m_UnconditionalBr(ref succBB)))
			return null;

		// If there are only 2 instructions in the block, at this point,
		// this is the call to free and unconditional.
		// If there are more than 2 instructions, check that they are noops
		// i.e., they won't hurt the performance of the generated code.
		if ((freeInstrBB.mFirst != fi) || (fi.mNext != freeInstrBBTerminator))
		{
			for (let inst in freeInstrBB.Instructions)
			{
				if (inst.IsDebugOrPseudoInst || (inst == fi) || (inst == freeInstrBBTerminator))
					continue;
				let cast = AsCastInst(inst);
				if ((cast == null) || !cast.IsNoopCast(dl))
					return null;
			}
		}
		// Validate the rest of constraint #1 by matching on the pred branch.
		let ti = predBB.Terminator;
		BasicBlock trueBB = null;
		BasicBlock falseBB = null;
		SameSignPredicate pred = .();
		if (!Match(ti, m_Br(m_ICmp(ref pred, m_CombineOr(m_Specific(op), m_Specific(op.StripPointerCasts())), m_Zero()), ref trueBB, ref falseBB)))
			return null;
		if ((pred != CmpPredicate.IEQ) && (pred != CmpPredicate.INE))
			return null;

		// Validate constraint #3: Ensure the null case just falls through.
		if (succBB != ((pred == CmpPredicate.IEQ) ? trueBB : falseBB))
			return null;

		// At this point, we know that everything in FreeInstrBB can be moved
		// before TI.
		while (freeInstrBB.mFirst != freeInstrBBTerminator)
			freeInstrBB.mFirst.MoveBefore(ti, true);

		// Now that we've moved the call to free before the NULL check, we have to
		// remove any attributes on its parameter that imply it's non-null, because
		// those attributes might have only been valid because of the NULL check, and
		// we can get miscompiles if we keep them. This is conservative if non-null is
		// also implied by something other than the NULL check, but it's guaranteed to
		// be correct, and the conservativeness won't matter in practice, since the
		// attributes are irrelevant for the call to free itself and the pointer
		// shouldn't be used after the call.
		let attrs = scope AttrBuilder();
		attrs.AddAll(fi.mAttributes.GetParam(0));
		attrs.Remove(.NonNull);
		if (let dereferenceable = attrs.Get(.Dereferenceable))
		{
			let bytes = dereferenceable.mInt;
			attrs.Remove(.Dereferenceable);
			attrs.Add(new .(.DereferenceableOrNull, bytes));
		}
		fi.mAttributes.SetParam(0, attrs.Build(fi.Context));

		return fi;
	}

	// Replaces (switch (select cond, X, C)/(select cond, C, X)) with (switch X) if
	// we can prove that both (switch C) and (switch X) go to the default when cond
	// is false/true.
	static Value SimplifySwitchOnSelectUsingRanges(Instruction si, Instruction select, bool isTrueArm)
	{
		int cstOpIdx = isTrueArm ? 1 : 2;
		let c = select.GetOperand(cstOpIdx) as ConstantInt;
		if (c == null)
			return null;

		let cstBB = GetSwitchDestination(si, c);
		if (cstBB != si.SwitchDefault)
			return null;
		var x = select.GetOperand(3 - cstOpIdx);
		SameSignPredicate pred = .();
		APInt rhsc = default;
		if (!Match(select.GetOperand(0), m_ICmp(ref pred, m_Specific(x), m_APInt(ref rhsc))))
			return null;
		if (isTrueArm)
			pred = SameSignPredicate(pred.Inverse);

		// See whether we can replace the select with X
		let cr = ConstantRange.MakeExactICmpRegion(pred, rhsc);
		for (int i < si.NumCases)
		{
			if (!cr.Contains(si.GetCaseValue(i).mValue))
				return null;
		}

		return x;
	}

	/// The block that a switch goes to for a value.
	static BasicBlock GetSwitchDestination(Instruction si, ConstantInt value)
	{
		let index = si.FindCaseValue(value);
		return (index < 0) ? si.SwitchDefault : si.GetCaseBlock(index);
	}

	static Value FoldFrexpOfSelect(ValueIndexInst ev, CallBase frexpCall, Instruction selectInst, FoldingBuilder builder)
	{
		// Helper to fold frexp of select to select of frexp.
		if (!selectInst.HasOneUse || !frexpCall.HasOneUse)
			return null;
		let cond = selectInst.GetOperand(0);
		let trueVal = selectInst.GetOperand(1);
		let falseVal = selectInst.GetOperand(2);

		APFloat constVal = default;
		Value varOp = null;
		bool constIsTrue = false;

		if (Match(trueVal, m_APFloat(ref constVal)))
		{
			varOp = falseVal;
			constIsTrue = true;
		}
		else if (Match(falseVal, m_APFloat(ref constVal)))
		{
			varOp = trueVal;
			constIsTrue = false;
		}
		else
			return null;

		builder.SetInsertPoint(ev);

		let newFrexp = builder.CreateCall(frexpCall.CalledFunction, scope Value[](varOp), "frexp");
		newFrexp.CopyIRFlags(frexpCall);

		let newEV = builder.CreateExtractValue(newFrexp, 0, "mantissa");

		let mantissa = constVal.Frexp(?);

		let constantMantissa = ConstantFP.Get(trueVal.mType, mantissa);

		let newSel = builder.CreateSelectFMF(cond, constIsTrue ? constantMantissa : newEV, constIsTrue ? newEV :
			constantMantissa, selectInst, "select.frexp");
		return newSel;
	}

	/// Return 'true' if the given typeinfo will match anything.
	static bool IsCatchAll(EHPersonality personality, Value typeInfo)
	{
		switch (personality)
		{
		case .GNU_C, .GNU_C_SjLj, .Rust:
			// The GCC C EH and Rust personality only exists to support cleanups, so
			// it's not clear what the semantics of catch clauses are.
			return false;
		case .Unknown:
			return false;
		case .GNU_Ada:
			// While __gnat_all_others_value will match any Ada exception, it doesn't
			// match foreign exceptions (or didn't, before gcc-4.7).
			return false;
		case .GNU_CXX, .GNU_CXX_SjLj, .GNU_ObjC, .MSVC_X86SEH, .MSVC_TableSEH, .MSVC_CXX, .CoreCLR, .Wasm_CXX, .XL_CXX, .ZOS_CXX:
			return ((Constant)typeInfo).IsNullValue;
		}
	}

	static bool ShorterFilter(Value lhs, Value rhs)
	{
		return lhs.mType.NumElements < rhs.mType.NumElements;
	}

	// Check if any direct or bitcast user of this value is a shuffle instruction.
	static bool IsUsedWithinShuffleVector(Value v)
	{
		for (let u in v.Users)
		{
			if (u is ShuffleVectorInst)
				return true;
			else if (Match(u, m_BitCast(m_Specific(v))) && IsUsedWithinShuffleVector(u))
				return true;
		}
		return false;
	}

	/// Check for case where the call writes to an otherwise dead alloca.  This
	/// shows up for unused out-params in idiomatic C/C++ code.   Note that this
	/// helper *only* analyzes the write; doesn't check any other legality aspect.
	static bool SoleWriteToDeadLocal(Instruction inst, TargetLibraryInfo tli)
	{
		let cb = inst as CallBase;
		if (cb == null)
		{
			// TODO: handle e.g. store to alloca here - only worth doing if we extend
			// to allow reload along used path as described below.  Otherwise, this
			// is simply a store to a dead allocation which will be removed.
			return false;
		}
		MemoryLocation? dest = MemoryLocation.GetForWrites(cb, tli);
		if (!dest.HasValue)
			return false;
		let ai = GetUnderlyingObject(dest.Value.mPtr) as AllocaInst;
		if (ai == null)
		{
			// TODO: allow malloc?
			return false;
		}
		// TODO: allow memory access dominated by move point?  Note that since AI
		// could have a reference to itself captured by the call, we would need to
		// account for cycles in doing so.
		let allocaUsers = scope List<User>();
		let visited = scope HashSet<User>();
		void PushUsers(Instruction inst)
		{
			for (let u in inst.Users)
			{
				if (visited.Add(u))
					allocaUsers.Add(u);
			}
		}
		PushUsers(ai);
		while (!allocaUsers.IsEmpty)
		{
			let userI = (Instruction)allocaUsers.PopBack();
			if ((userI is GetElementPtrInst) || IsAddrSpaceCastInst(userI))
			{
				PushUsers(userI);
				continue;
			}
			if (userI == cb)
				continue;
			// TODO: support lifetime.start/end here
			return false;
		}
		return true;
	}

	// Track the scopes used by !alias.scope and !noalias. In a function, a
	// @llvm.experimental.noalias.scope.decl is only useful if that scope is used
	// by both sets. If not, the declaration of the scope can be safely omitted.
	// The MDNode of the scope can be omitted as well for the instructions that are
	// part of this function. We do not do that at this point, as this might become
	// too time consuming to do.
	class AliasScopeTracker
	{
		HashSet<MDNode> mUsedAliasScopesAndLists = new .() ~ delete _;
		HashSet<MDNode> mUsedNoAliasScopesAndLists = new .() ~ delete _;

		public void Analyse(Instruction inst)
		{
			// This seems to be faster than checking 'mayReadOrWriteMemory()'.
			if (!inst.HasMetadataOtherThanDebugLoc)
				return;

			Track(inst.GetMetadata((int)MDKind.AliasScope), mUsedAliasScopesAndLists);
			Track(inst.GetMetadata((int)MDKind.NoAlias), mUsedNoAliasScopesAndLists);
		}

		static void Track(MDNode scopeList, HashSet<MDNode> container)
		{
			if ((scopeList == null) || !container.Add(scopeList))
				return;
			for (let operand in scopeList.mOperands)
			{
				if (let mdScope = operand as MDNode)
					container.Add(mdScope);
			}
		}

		public bool IsNoAliasScopeDeclDead(Instruction inst)
		{
			let decl = inst as CallBase;
			if ((decl == null) || (decl.IntrinsicID != .ExperimentalNoaliasScopeDecl))
				return false;

			let mdsl = (MDNode)((MetadataAsValue)decl.GetOperand(0)).mMetadata;
			let mdOperand = mdsl.mOperands[0];
			if (let md = mdOperand as MDNode)
				return !mUsedAliasScopesAndLists.Contains(md) || !mUsedNoAliasScopesAndLists.Contains(md);

			// Not an MDNode ? throw away.
			return true;
		}
	}

	/// Combines until nothing changes or the iterations are used up. order is the reverse post order of the blocks.
	public static bool CombineFunction(IRFunction func, AAResults aa, AssumptionCache assumptions, TargetLibraryInfo library, DominatorTree tree,
		int maxIterations, bool verifyFixpoint)
	{
		let verify = verifyFixpoint && !func.HasFnAttribute("instcombine-no-verify-fixpoint");
		let worklist = scope InstructionWorklist();
		let builder = scope TargetBuilder(func.Context, func.DataLayout);

		let order = scope List<BasicBlock>();
		GraphUtils.GetReversePostOrder(func.mFirst, order);

		// Lower dbg.declare intrinsics otherwise their value may be clobbered
		// by instcombiner.
		bool madeIRChange = LocalDebugInfo.LowerDbgDeclare(func);

		// Iterate while there is work to do.
		int iteration = 0;
		while (true)
		{
			if ((iteration >= maxIterations) && !verify)
				break;
			++iteration;

			let combiner = scope InstCombiner(worklist, builder, func, aa, assumptions, library, tree, order);
			// The builder adds what it creates to the worklist.
			delete builder.mOnInsert;
			builder.mOnInsert = new => combiner.OnInsert;
			bool changed = combiner.PrepareWorklist(func);
			changed |= combiner.Run();
			if (!changed)
				break;

			madeIRChange = true;
			if (iteration > maxIterations)
			{
				Runtime.FatalError(scope $"Instruction Combining on {func.Name} did not reach a fixpoint after {maxIterations} iterations. Use 'instcombine<no-verify-fixpoint>' or function attribute 'instcombine-no-verify-fixpoint' to suppress this error.");
			}
		}
		return madeIRChange;
	}

	/// The !annotation of the instruction that is being combined.
	MDNode mAnnotation;

	void OnInsert(Instruction inst)
	{
		if (mAnnotation != null)
			inst.SetMetadata((.)MDKind.Annotation, mAnnotation);
		mWorklist.Add(inst);
		if (let call = inst as CallBase)
		{
			if (call.IntrinsicID == .Assume)
				mAssumptions.Register(call);
		}
	}

	/// Whether pointers can be cast between the address spaces is up to the target. None of those supported here has such casts.
	public bool IsValidAddrSpaceCast(int fromAS, int toAS) => false;

	/// Return nonnull value if V is free to invert under the condition of
	/// WillInvertAllUses.
	/// If Builder is nonnull, it will return a simplified ~V.
	/// If Builder is null, it will return an arbitrary nonnull value (not
	/// dereferenceable).
	/// If the inversion will consume instructions, `DoesConsume` will be set to
	/// true. Otherwise it will be false.
	public Value GetFreelyInvertedImpl(Value v, bool willInvertAllUses, FoldingBuilder builder, ref bool doesConsume, int depth)
	{
		var depth;
		// Any value that is not v.
		let nonNull = v.Context.GetPoison(v.mType);
		// ~(~(X)) -> X.
		Value a = null;
		Value b = null;
		if (Match(v, m_Not(m_Value(ref a))))
		{
			doesConsume = true;
			return a;
		}

		Constant c = null;
		// Constants can be considered to be not'ed values.
		if (Match(v, m_ImmConstant(ref c)))
			return ConstantExpr.Not(c);

		if (depth++ >= cMaxAnalysisRecursionDepth)
			return null;

		// The rest of the cases require that we invert all uses so don't bother
		// doing the analysis if we know we can't use the result.
		if (!willInvertAllUses)
			return null;

		// Compares can be inverted if all of their uses are being modified to use
		// the ~V.
		if (let inst = v as CmpInst)
		{
			if (builder != null)
				return builder.CreateCmp(inst.mPredicate.Inverse, inst.GetOperand(0), inst.GetOperand(1));
			return nonNull;
		}

		// If `V` is of the form `A + B` then `-1 - V` can be folded into
		// `(-1 - B) - A` if we are willing to invert all of the uses.
		if (Match(v, m_Add(m_Value(ref a), m_Value(ref b))))
		{
			if (let bv = GetFreelyInvertedImpl(b, b.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateSub(bv, a) : nonNull;
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateSub(av, b) : nonNull;
			return null;
		}

		// If `V` is of the form `A ^ ~B` then `~(A ^ ~B)` can be folded
		// into `A ^ B` if we are willing to invert all of the uses.
		if (Match(v, m_Xor(m_Value(ref a), m_Value(ref b))))
		{
			if (let bv = GetFreelyInvertedImpl(b, b.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateXor(a, bv) : nonNull;
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateXor(av, b) : nonNull;
			return null;
		}

		// If `V` is of the form `B - A` then `-1 - V` can be folded into
		// `A + (-1 - B)` if we are willing to invert all of the uses.
		if (Match(v, m_Sub(m_Value(ref a), m_Value(ref b))))
		{
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateAdd(av, b) : nonNull;
			return null;
		}

		// If `V` is of the form `(~A) s>> B` then `~((~A) s>> B)` can be folded
		// into `A s>> B` if we are willing to invert all of the uses.
		if (Match(v, m_AShr(m_Value(ref a), m_Value(ref b))))
		{
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateAShr(av, b) : nonNull;
			return null;
		}

		Value cond = null;
		// LogicOps are special in that we canonicalize them at the cost of an
		// instruction.
		bool isSelect = Match(v, m_Select(m_Value(ref cond), m_Value(ref a), m_Value(ref b))) &&
			(!InstCombiner.ShouldAvoidAbsorbingNotIntoSelect((Instruction)v));
		// Selects/min/max with invertible operands are freely invertible
		if (isSelect || Match(v, m_MaxOrMin(m_Value(ref a), m_Value(ref b))))
		{
			bool localDoesConsume = doesConsume;
			if (GetFreelyInvertedImpl(b, b.HasOneUse, null, ref localDoesConsume, depth) == null)
				return null;
			if (let notA = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref localDoesConsume, depth))
			{
				doesConsume = localDoesConsume;
				if (builder != null)
				{
					let notB = GetFreelyInvertedImpl(b, b.HasOneUse, builder, ref doesConsume, depth);
					if (let ii = AsIntrinsicInst(v))
						return builder.CreateBinaryIntrinsic(ii.IntrinsicID.InverseMinMax, notA, notB);
					return builder.CreateSelect(cond, notA, notB);
				}
				return nonNull;
			}
		}

		if (let pn = v as PHINode)
		{
			bool localDoesConsume = doesConsume;
			let incomingValues = scope List<(Value, BasicBlock)>();
			for (int i < pn.NumIncoming)
			{
				let newIncomingVal = GetFreelyInvertedImpl(pn.GetIncomingValue(i), false, null, ref localDoesConsume, cMaxAnalysisRecursionDepth - 1);
				if (newIncomingVal == null)
					return null;
				// Make sure that we can safely erase the original PHI node.
				if (newIncomingVal == v)
					return null;
				if (builder != null)
					incomingValues.Add((newIncomingVal, pn.GetIncomingBlock(i)));
			}

			doesConsume = localDoesConsume;
			if (builder != null)
			{
				let guard = scope InsertPointGuard(builder);
				builder.SetInsertPoint(pn);
				let newPN = builder.CreatePHI(pn.mType, pn.NumIncoming);
				for (let (val, pred) in incomingValues)
					newPN.AddIncoming(val, pred);
				return newPN;
			}
			return nonNull;
		}

		if (Match(v, m_SExtLike(m_Value(ref a))))
		{
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateSExt(av, v.mType) : nonNull;
			return null;
		}

		if (Match(v, m_Trunc(m_Value(ref a))))
		{
			if (let av = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref doesConsume, depth))
				return (builder != null) ? builder.CreateTrunc(av, v.mType) : nonNull;
			return null;
		}

		// De Morgan's Laws:
		// (~(A | B)) -> (~A & ~B)
		// (~(A & B)) -> (~A | ~B)
		Value TryInvertAndOrUsingDeMorgan(Opcode opcode, bool isLogical, Value a, Value b)
		{
			bool localDoesConsume = doesConsume;
			if (GetFreelyInvertedImpl(b, b.HasOneUse, null, ref localDoesConsume, depth) == null)
				return null;
			if (let notA = GetFreelyInvertedImpl(a, a.HasOneUse, builder, ref localDoesConsume, depth))
			{
				let notB = GetFreelyInvertedImpl(b, b.HasOneUse, builder, ref localDoesConsume, depth);
				doesConsume = localDoesConsume;
				if (isLogical)
					return (builder != null) ? builder.CreateLogicalOp(opcode, notA, notB) : nonNull;
				return (builder != null) ? builder.CreateBinOp(opcode, notA, notB) : nonNull;
			}

			return null;
		}

		if (Match(v, m_Or(m_Value(ref a), m_Value(ref b))))
			return TryInvertAndOrUsingDeMorgan(.And, false, a, b);

		if (Match(v, m_And(m_Value(ref a), m_Value(ref b))))
			return TryInvertAndOrUsingDeMorgan(.Or, false, a, b);

		if (Match(v, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
			return TryInvertAndOrUsingDeMorgan(.And, true, a, b);

		if (Match(v, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			return TryInvertAndOrUsingDeMorgan(.Or, true, a, b);

		return null;
	}

	public void ComputeBackEdges()
	{
		// Collect backedges.
		let visited = scope HashSet<BasicBlock>();
		for (var bb in mOrder)
		{
			visited.Add(bb);
			for (let succ in bb.GetSuccessors(.. scope .()))
			{
				if (visited.Contains(succ))
					mBackEdges.Add(BasicBlockEdge(bb, succ));
			}
		}
		mComputedBackEdges = true;
	}

	public Value EmitGEPOffset(User gep, bool rewriteGEP = false)
	{
		if (!rewriteGEP)
			return GEPOffsets.Emit(mBuilder, mLayout, gep);

		let guard = scope InsertPointGuard(mBuilder);
		let inst = gep as Instruction;
		if (inst != null)
			mBuilder.SetInsertPoint(inst);

		let offset = GEPOffsets.Emit(mBuilder, mLayout, gep);
		// Rewrite non-trivial GEPs to avoid duplicating the offset arithmetic.
		if ((inst != null) && !gep.HasAllConstantIndices && !gep.GEPSourceType.IsIntegerOf(8))
		{
			ReplaceInstUsesWith(inst, mBuilder.CreateGEP(mBuilder.mContext.Int8Type, gep.GetOperand(0), scope Value[](offset), "", gep.GEPFlags));
			EraseInstFromFunction(inst);
		}
		return offset;
	}

	/// Emit sum of multiple GEP offsets. The GEPs are processed in reverse
	/// order.
	public Value EmitGEPOffsets(Span<User> gePs, GEPNoWrapFlags nw, IRType idxTy, bool rewriteGEPs)
	{
		Value Add(Value sum, Value offset)
		{
			if (sum != null)
				return mBuilder.CreateAdd(sum, offset, "", nw.HasNoUnsignedWrap, nw.IsInBounds);
			else
				return offset;
		}

		Value sum = null;
		Value oneUseSum = null;
		Value oneUseBase = null;
		var oneUseFlags = GEPNoWrapFlags.All();
		for (int i = gePs.Length - 1; i >= 0; i--)
		{
			let gep = gePs[i];
			Value offset = null;
			{
				// Expand the offset at the point of the previous GEP to enable rewriting.
				// However, use the original insertion point for calculating Sum.
				let guard = scope InsertPointGuard(mBuilder);
				let inst = gep as Instruction;
				if (rewriteGEPs && (inst != null))
					mBuilder.SetInsertPoint(inst);

				offset = GEPOffsets.Emit(mBuilder, mLayout, gep);
				if (offset.mType != idxTy)
					offset = mBuilder.CreateVectorSplat(idxTy.ElementCount, offset);
				if (gep.HasOneUse)
				{
					// Offsets of one-use GEPs will be merged into the next multi-use GEP.
					oneUseSum = Add(oneUseSum, offset);
					oneUseFlags = oneUseFlags.IntersectForOffsetAdd(gep.GEPFlags);
					if (oneUseBase == null)
						oneUseBase = gep.GetOperand(0);
					continue;
				}

				if (oneUseSum != null)
					offset = Add(oneUseSum, offset);

				// Rewrite the GEP to reuse the computed offset. This also includes
				// offsets from preceding one-use GEPs.
				if (rewriteGEPs && (inst != null) && (!(gep.GEPSourceType.IsIntegerOf(8) && (gep.GetOperand(1) == offset))))
				{
					ReplaceInstUsesWith(inst,
						mBuilder.CreatePtrAdd((oneUseBase != null) ? oneUseBase :
						gep.GetOperand(0), offset, "", oneUseFlags.IntersectForOffsetAdd(gep.GEPFlags)));
					EraseInstFromFunction(inst);
				}
			}

			sum = Add(sum, offset);
			oneUseBase = null;
			oneUseSum = oneUseBase;
			oneUseFlags = GEPNoWrapFlags.All();
		}
		if (oneUseSum != null)
			sum = Add(sum, oneUseSum);
		if (sum == null)
			return Constant.NullValue(idxTy);
		return sum;
	}

	/// Legal integers and common types are considered desirable. This is used to
	/// avoid creating instructions with types that may not be supported well by the
	/// the backend.
	/// NOTE: This treats i8, i16 and i32 specially because they are common
	///       types in frontend languages.
	public bool IsDesirableIntType(int bitWidth)
	{
		switch (bitWidth)
		{
		case 8, 16, 32:
			return true;
		default:
			return mLayout.IsLegalInteger(bitWidth);
		}
	}

	/// Return true if it is desirable to convert an integer computation from a
	/// given bit width to a new bit width.
	/// We don't want to convert from a legal or desirable type (like i8) to an
	/// illegal type or from a smaller to a larger illegal type. A width of '1'
	/// is always treated as a desirable type because i1 is a fundamental type in
	/// IR, and there are many specialized optimizations for i1 types.
	/// Common/desirable widths are equally treated as legal to convert to, in
	/// order to open up more combining opportunities.
	public bool ShouldChangeType(int fromWidth, int toWidth)
	{
		bool fromLegal = (fromWidth == 1) || mLayout.IsLegalInteger(fromWidth);
		bool toLegal = (toWidth == 1) || mLayout.IsLegalInteger(toWidth);

		// Convert to desirable widths even if they are not legal types.
		// Only shrink types, to prevent infinite loops.
		if ((toWidth < fromWidth) && IsDesirableIntType(toWidth))
			return true;

		// If this is a legal or desiable integer from type, and the result would be
		// an illegal type, don't do the transformation.
		if ((fromLegal || IsDesirableIntType(fromWidth)) && !toLegal)
			return false;

		// Otherwise, if both are illegal, do not increase the size of the result. We
		// do allow things like i160 -> i64, but not i64 -> i160.
		if (!fromLegal && !toLegal && (toWidth > fromWidth))
			return false;

		return true;
	}

	/// Return true if it is desirable to convert a computation from 'From' to 'To'.
	/// We don't want to convert from a legal to an illegal type or from a smaller
	/// to a larger illegal type. i1 is always treated as a legal type because it is
	/// a fundamental type in IR, and there are many specialized optimizations for
	/// i1 types.
	public bool ShouldChangeType(IRType from, IRType to)
	{
		// TODO: This could be extended to allow vectors. Datalayout changes might be
		// needed to properly support that.
		if (!from.IsInteger || !to.IsInteger)
			return false;

		int fromWidth = (int)((uint64)from.PrimitiveSizeInBits);
		int toWidth = (int)((uint64)to.PrimitiveSizeInBits);
		return ShouldChangeType(fromWidth, toWidth);
	}

	// Simplifies IntToPtr/PtrToInt RoundTrip Cast.
	// inttoptr ( ptrtoint (x) ) --> x
	public Value SimplifyIntToPtrRoundTripCast(Value val)
	{
		let intToPtr = AsIntToPtrInst(val);
		if ((intToPtr != null) && (mLayout.TypeSizeInBits(intToPtr.mType) == mLayout.TypeSizeInBits(intToPtr.GetOperand(0).mType)))
		{
			let ptrToInt = AsPtrToIntInst(intToPtr.GetOperand(0));
			let castTy = intToPtr.mType;
			if ((ptrToInt != null) && (castTy.AddressSpace == ptrToInt.GetOperand(0).mType.AddressSpace) &&
				(mLayout.TypeSizeInBits(ptrToInt.GetOperand(0).mType) == mLayout.TypeSizeInBits(ptrToInt.mType)))
				return ptrToInt.GetOperand(0);
		}
		return null;
	}

	/// This performs a few simplifications for operators that are associative or
	/// commutative:
	///
	///  Commutative operators:
	///
	///  1. Order operands such that they are listed from right (least complex) to
	///     left (most complex).  This puts constants before unary operators before
	///     binary operators.
	///
	///  Associative operators:
	///
	///  2. Transform: "(A op B) op C" ==> "A op (B op C)" if "B op C" simplifies.
	///  3. Transform: "A op (B op C)" ==> "(A op B) op C" if "A op B" simplifies.
	///
	///  Associative and commutative operators:
	///
	///  4. Transform: "(A op B) op C" ==> "(C op A) op B" if "C op A" simplifies.
	///  5. Transform: "A op (B op C)" ==> "B op (C op A)" if "C op A" simplifies.
	///  6. Transform: "(A op C1) op (B op C2)" ==> "(A op B) op (C1 op C2)"
	///     if C1 and C2 are constants.
	public bool SimplifyAssociativeOrCommutative(Instruction inst)
	{
		var inst;
		Opcode opcode = inst.mOpcode;
		bool changed = false;

		repeat
		{
			// Order operands such that they are listed from right (least complex) to
			// left (most complex).  This puts constants before unary operators before
			// binary operators.
			if (inst.IsCommutative && (GetComplexity(inst.GetOperand(0)) < GetComplexity(inst.GetOperand(1))))
			{
				inst.SwapOperands(0, 1);
				changed = true;
			}

			if (inst.IsCommutative)
			{
				if (let pair = MatchSymmetricPair(inst.GetOperand(0), inst.GetOperand(1)))
				{
					ReplaceOperand(inst, 0, pair.0);
					ReplaceOperand(inst, 1, pair.1);
					changed = true;
				}
			}

			let op0 = AsBinaryOperator(inst.GetOperand(0));
			let op1 = AsBinaryOperator(inst.GetOperand(1));

			if (inst.IsAssociative)
			{
				// Transform: "(A op B) op C" ==> "A op (B op C)" if "B op C" simplifies.
				if ((op0 != null) && (op0.mOpcode == opcode))
				{
					let a = op0.GetOperand(0);
					let b = op0.GetOperand(1);
					let c = inst.GetOperand(1);

					// Does "B op C" simplify?
					if (let v = InstructionSimplify.SimplifyBinOp(opcode, b, c, mSQ.GetWithInstruction(inst)))
					{
						// It simplifies to V.  Form "A op V".
						ReplaceOperand(inst, 0, a);
						ReplaceOperand(inst, 1, v);
						bool isNUW = HasNoUnsignedWrap(inst) && HasNoUnsignedWrap(op0);
						bool isNSW = MaintainNoSignedWrap(inst, b, c) && HasNoSignedWrap(op0);

						// Conservatively clear all optional flags since they may not be
						// preserved by the reassociation. Reset nsw/nuw based on the above
						// analysis.
						ClearSubclassDataAfterReassociation(inst);

						// Note: this is only valid because SimplifyBinOp doesn't look at
						// the operands to Op0.
						if (isNUW)
							inst.SetHasNoUnsignedWrap(true);

						if (isNSW)
							inst.SetHasNoSignedWrap(true);

						changed = true;
						continue;
					}
				}

				// Transform: "A op (B op C)" ==> "(A op B) op C" if "A op B" simplifies.
				if ((op1 != null) && (op1.mOpcode == opcode))
				{
					let a = inst.GetOperand(0);
					let b = op1.GetOperand(0);
					let c = op1.GetOperand(1);

					// Does "A op B" simplify?
					if (let v = InstructionSimplify.SimplifyBinOp(opcode, a, b, mSQ.GetWithInstruction(inst)))
					{
						// It simplifies to V.  Form "V op C".
						ReplaceOperand(inst, 0, v);
						ReplaceOperand(inst, 1, c);
						// Conservatively clear the optional flags, since they may not be
						// preserved by the reassociation.
						ClearSubclassDataAfterReassociation(inst);
						changed = true;
						continue;
					}
				}
			}

			if (inst.IsAssociative && inst.IsCommutative)
			{
				if (SimplifyAssocCastAssoc(inst, this))
				{
					changed = true;
					continue;
				}

				// Transform: "(A op B) op C" ==> "(C op A) op B" if "C op A" simplifies.
				if ((op0 != null) && (op0.mOpcode == opcode))
				{
					let a = op0.GetOperand(0);
					let b = op0.GetOperand(1);
					let c = inst.GetOperand(1);

					// Does "C op A" simplify?
					if (let v = InstructionSimplify.SimplifyBinOp(opcode, c, a, mSQ.GetWithInstruction(inst)))
					{
						// It simplifies to V.  Form "V op B".
						ReplaceOperand(inst, 0, v);
						ReplaceOperand(inst, 1, b);
						// Conservatively clear the optional flags, since they may not be
						// preserved by the reassociation.
						ClearSubclassDataAfterReassociation(inst);
						changed = true;
						continue;
					}
				}

				// Transform: "A op (B op C)" ==> "B op (C op A)" if "C op A" simplifies.
				if ((op1 != null) && (op1.mOpcode == opcode))
				{
					let a = inst.GetOperand(0);
					let b = op1.GetOperand(0);
					let c = op1.GetOperand(1);

					// Does "C op A" simplify?
					if (let v = InstructionSimplify.SimplifyBinOp(opcode, c, a, mSQ.GetWithInstruction(inst)))
					{
						// It simplifies to V.  Form "B op V".
						ReplaceOperand(inst, 0, b);
						ReplaceOperand(inst, 1, v);
						// Conservatively clear the optional flags, since they may not be
						// preserved by the reassociation.
						ClearSubclassDataAfterReassociation(inst);
						changed = true;
						continue;
					}
				}

				// Transform: "(A op C1) op (B op C2)" ==> "(A op B) op (C1 op C2)"
				// if C1 and C2 are constants.
				Value a = null;
				Value b = null;
				Constant c1 = null;
				Constant c2 = null;
				Constant cRes = null;
				if ((op0 != null) && (op1 != null) && (op0.mOpcode == opcode) && (op1.mOpcode == opcode) &&
					Match(op0, m_OneUse(m_BinOp(m_Value(ref a), m_Constant(ref c1)))) &&
					Match(op1, m_OneUse(m_BinOp(m_Value(ref b), m_Constant(ref c2)))) &&
					((cRes = ConstantFolding.ConstantFoldBinaryOpOperands(opcode, c1, c2, mLayout)) != null))
				{
					bool isNUW = HasNoUnsignedWrap(inst) && HasNoUnsignedWrap(op0) && HasNoUnsignedWrap(op1);
					let newBO = (isNUW && (opcode == .Add)) ? Instruction.CreateNUW(opcode, a, b) : Instruction.CreateBinary(opcode, a, b);

					if (IsFPMathOperator(newBO))
					{
						let flags = (inst.FastMathFlags & op0.FastMathFlags) & op1.FastMathFlags;
						newBO.SetFastMathFlags(flags);
					}
					InsertNewInstWith(newBO, inst);
					newBO.TakeName(op1);
					ReplaceOperand(inst, 0, newBO);
					ReplaceOperand(inst, 1, cRes);
					// Conservatively clear the optional flags, since they may not be
					// preserved by the reassociation.
					ClearSubclassDataAfterReassociation(inst);
					if (isNUW)
						inst.SetHasNoUnsignedWrap(true);

					changed = true;
					continue;
				}
			}

			// No further simplifications.
			return changed;
		}
		while (true);
	}

	// If `I` has one Const operand and the other matches `(ctpop (not x))`,
	// replace `(ctpop (not x))` with `(sub nuw nsw BitWidth(x), (ctpop x))`.
	// This is only useful is the new subtract can fold so we only handle the
	// following cases:
	//    1) (add/sub/disjoint_or C, (ctpop (not x))
	//        -> (add/sub/disjoint_or C', (ctpop x))
	//    1) (cmp pred C, (ctpop (not x))
	//        -> (cmp pred C', (ctpop x))
	public Instruction TryFoldInstWithCtpopWithNot(Instruction inst)
	{
		Opcode opc = inst.mOpcode;
		int constIdx = 1;
		switch (opc)
		{
		// (ctpop (not x)) <-> (sub nuw nsw BitWidth(x) - (ctpop x))
		// We can fold the BitWidth(x) with add/sub/icmp as long the other operand
		// is constant.
		case .Sub:
			constIdx = 0;
		case .ICmp:
			// Signed predicates aren't correct in some edge cases like for i2 types, as
			// well since (ctpop x) is known [0, log2(BitWidth(x))] almost all signed
			// comparisons against it are simplfied to unsigned.
			if (((CmpInst)inst).mPredicate.IsSigned)
				return null;
		case .Or:
			if (!Match(inst, m_DisjointOr(m_Value(), m_Value())))
				return null;
			fallthrough;
		case .Add:
			break;
		default:
			return null;
		}

		Value op = null;
		// Find ctpop.
		if (!Match(inst.GetOperand(1 - constIdx), m_OneUse(m_Intrinsic(.Ctpop, m_Value(ref op)))))
			return null;

		Constant c = null;
		// Check other operand is ImmConstant.
		if (!Match(inst.GetOperand(constIdx), m_ImmConstant(ref c)))
			return null;

		let ty = op.mType;
		let bitWidthC = ConstantInt.Get(ty, (uint64)ty.ScalarSizeInBits);
		// Need extra check for icmp. Note if this check is true, it generally means
		// the icmp will simplify to true/false.
		if ((opc == .ICmp) && (!((CmpInst)inst).mPredicate.IsEquality))
		{
			let cmp = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.IUGT, c, bitWidthC, mLayout);
			if ((cmp == null) || !cmp.IsZeroValue)
				return null;
		}

		// Check we can invert `(not x)` for free.
		bool consumes = false;
		if (!IsFreeToInvert(op, op.HasOneUse, ref consumes) || !consumes)
			return null;
		let notOp = GetFreelyInverted(op, op.HasOneUse, mBuilder);

		let ctpopOfNotOp = mBuilder.CreateIntrinsic(ty, IntrinsicID.Ctpop, scope Value[](notOp));

		Value r = null;

		// Do the transformation here to avoid potentially introducing an infinite
		// loop.
		switch (opc)
		{
		case .Sub:
			r = mBuilder.CreateAdd(ctpopOfNotOp, ConstantExpr.Sub(c, bitWidthC));
		case .Or, .Add:
			r = mBuilder.CreateSub(ConstantExpr.Add(c, bitWidthC), ctpopOfNotOp);
		case .ICmp:
			r = mBuilder.CreateICmp(((CmpInst)inst).mPredicate.Swapped, ctpopOfNotOp, ConstantExpr.Sub(bitWidthC, c));
		default:
			Runtime.FatalError("Unhandled Opcode");
		}
		return ReplaceInstUsesWith(inst, r);
	}

	// (Binop1 (Binop2 (logic_shift X, C), C1), (logic_shift Y, C))
	//   IFF
	//    1) the logic_shifts match
	//    2) either both binops are binops and one is `and` or
	//       BinOp1 is `and`
	//       (logic_shift (inv_logic_shift C1, C), C) == C1 or
	//
	//    -> (logic_shift (Binop1 (Binop2 X, inv_logic_shift(C1, C)), Y), C)
	//
	// (Binop1 (Binop2 (logic_shift X, Amt), Mask), (logic_shift Y, Amt))
	//   IFF
	//    1) the logic_shifts match
	//    2) BinOp1 == BinOp2 (if BinOp ==  `add`, then also requires `shl`).
	//
	//    -> (BinOp (logic_shift (BinOp X, Y)), Mask)
	//
	// (Binop1 (Binop2 (arithmetic_shift X, Amt), Mask), (arithmetic_shift Y, Amt))
	//   IFF
	//   1) Binop1 is bitwise logical operator `and`, `or` or `xor`
	//   2) Binop2 is `not`
	//
	//   -> (arithmetic_shift Binop1((not X), Y), Amt)
	public Instruction FoldBinOpShiftWithShift(Instruction inst)
	{
		let dl = inst.DataLayout;
		bool IsValidBinOpc(Opcode opc)
		{
			switch (opc)
			{
			case .And, .Or, .Xor, .Add:
				// Skip Sub as we only match constant masks which will canonicalize to use
				// add.
				return true;
			default:
				return false;
			}
		}

		// Check if we can distribute binop arbitrarily. `add` + `lshr` has extra
		// constraints.
		bool IsCompletelyDistributable(Opcode binOpc1, Opcode binOpc2, Opcode shOpc)
		{
			return ((binOpc1 != .Add) && (binOpc2 != .Add)) || (shOpc == .Shl);
		}

		Opcode GetInvShift(Opcode shOpc)
		{
			return (shOpc == .LShr) ? Opcode.Shl : Opcode.LShr;
		}

		bool CanDistributeBinops(Opcode binOpc1, Opcode binOpc2, Opcode shOpc, Constant cMask, Constant cShift)
		{
			// If the BinOp1 is `and` we don't need to check the mask.
			if (binOpc1 == .And)
				return true;

			// For all other possible transfers we need complete distributable
			// binop/shift (anything but `add` + `lshr`).
			if (!IsCompletelyDistributable(binOpc1, binOpc2, shOpc))
				return false;

			// If BinOp2 is `and`, any mask works (this only really helps for non-splat
			// vecs, otherwise the mask will be simplified and the following check will
			// handle it).
			if (binOpc2 == .And)
				return true;

			// Otherwise, need mask that meets the below requirement.
			// (logic_shift (inv_logic_shift Mask, ShAmt), ShAmt) == Mask
			let maskInvShift = ConstantFolding.ConstantFoldBinaryOpOperands(GetInvShift(shOpc), cMask, cShift, dl);
			return ConstantFolding.ConstantFoldBinaryOpOperands(shOpc, maskInvShift, cShift, dl) == cMask;
		}

		Instruction MatchBinOp(int shOpnum)
		{
			Constant cMask = null;
			Constant cShift = null;
			Value x = null;
			Value y = null;
			Value shiftedX = null;
			Value mask = null;
			Value shift = null;
			if (!Match(inst.GetOperand(shOpnum), m_OneUse(m_Shift(m_Value(ref y), m_Value(ref shift)))))
				return null;
			if (!Match(inst.GetOperand(1 - shOpnum),
				m_c_BinOp(m_CombineAnd(m_OneUse(m_Shift(m_Value(ref x), m_Specific(shift))), m_Value(ref shiftedX)), m_Value(ref mask))))
				return null;
			// Make sure we are matching instruction shifts and not ConstantExpr
			let iy = inst.GetOperand(shOpnum) as Instruction;
			let ix = shiftedX as Instruction;
			if ((iy == null) || (ix == null))
				return null;

			// LHS and RHS need same shift opcode
			Opcode shOpc = iy.mOpcode;
			if (shOpc != ix.mOpcode)
				return null;

			// Make sure binop is real instruction and not ConstantExpr
			let bo2 = inst.GetOperand(1 - shOpnum) as Instruction;
			if (bo2 == null)
				return null;

			Opcode binOpc = bo2.mOpcode;
			// Make sure we have valid binops.
			if (!IsValidBinOpc(inst.mOpcode) || !IsValidBinOpc(binOpc))
				return null;

			if (shOpc == .AShr)
			{
				if (inst.mOpcode.IsBitwiseLogicOp && (binOpc == .Xor) && Match(mask, m_AllOnes()))
				{
					let notX = mBuilder.CreateNot(x);
					let newBinOp = mBuilder.CreateBinOp(inst.mOpcode, y, notX);
					return Instruction.CreateBinary((Opcode)shOpc, newBinOp, shift);
				}

				return null;
			}

			// If BinOp1 == BinOp2 and it's bitwise or shl with add, then just
			// distribute to drop the shift irrelevant of constants.
			if ((binOpc == inst.mOpcode) && IsCompletelyDistributable(inst.mOpcode, binOpc, shOpc))
			{
				let newBinOp2 = mBuilder.CreateBinOp(inst.mOpcode, x, y);
				let newBinOp1 = mBuilder.CreateBinOp((Opcode)shOpc, newBinOp2, shift);
				return Instruction.CreateBinary(inst.mOpcode, newBinOp1, mask);
			}

			// Otherwise we can only distribute by constant shifting the mask, so
			// ensure we have constants.
			if (!Match(shift, m_ImmConstant(ref cShift)))
				return null;
			if (!Match(mask, m_ImmConstant(ref cMask)))
				return null;

			// Check if we can distribute the binops.
			if (!CanDistributeBinops(inst.mOpcode, binOpc, shOpc, cMask, cShift))
				return null;

			let newCMask = ConstantFolding.ConstantFoldBinaryOpOperands(GetInvShift(shOpc), cMask, cShift, dl);
			let newBinOp2 = mBuilder.CreateBinOp((Opcode)binOpc, x, newCMask);
			let newBinOp1 = mBuilder.CreateBinOp(inst.mOpcode, y, newBinOp2);
			return Instruction.CreateBinary((Opcode)shOpc, newBinOp1, cShift);
		}

		if (let r = MatchBinOp(0))
			return r;
		return MatchBinOp(1);
	}

	// (Binop (zext C), (select C, T, F))
	//    -> (select C, (binop 1, T), (binop 0, F))
	//
	// (Binop (sext C), (select C, T, F))
	//    -> (select C, (binop -1, T), (binop 0, F))
	//
	// Attempt to simplify binary operations into a select with folded args, when
	// one operand of the binop is a select instruction and the other operand is a
	// zext/sext extension, whose value is the select condition.
	public Instruction FoldBinOpOfSelectAndCastOfSelectCondition(Instruction inst)
	{
		// TODO: this simplification may be extended to any speculatable instruction,
		// not just binops, and would possibly be handled better in FoldOpIntoSelect.
		Opcode opc = inst.mOpcode;
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		Value a = null;
		Value condVal = null;
		Value trueVal = null;
		Value falseVal = null;
		Value castOp = null;

		bool MatchSelectAndCast(Value castOp, Value selectOp)
		{
			return Match(castOp, m_ZExtOrSExt(m_Value(ref a))) && (a.mType.ScalarSizeInBits == 1) &&
				Match(selectOp, m_Select(m_Value(ref condVal), m_Value(ref trueVal), m_Value(ref falseVal)));
		}

		// Make sure one side of the binop is a select instruction, and the other is a
		// zero/sign extension operating on a i1.
		if (MatchSelectAndCast(lhs, rhs))
			castOp = lhs;
		else if (MatchSelectAndCast(rhs, lhs))
			castOp = rhs;
		else
			return null;

		Value NewFoldedConst(bool isTrueArm, Value v)
		{
			bool isCastOpRHS = castOp == rhs;
			bool isZExt = IsZExtInst(castOp);
			Constant c = null;

			if (isTrueArm)
				c = Constant.NullValue(v.mType);
			else if (isZExt)
			{
				int bitWidth = v.mType.ScalarSizeInBits;
				c = Constant.IntegerValue(v.mType, APInt(bitWidth, 1));
			}
			else
				c = Constant.AllOnesValue(v.mType);

			return isCastOpRHS ? mBuilder.CreateBinOp(opc, v, c) : mBuilder.CreateBinOp(opc, c, v);
		}

		// If the value used in the zext/sext is the select condition, or the negated
		// of the select condition, the binop can be simplified.
		if (condVal == a)
		{
			let newTrueVal = NewFoldedConst(false, trueVal);
			return Instruction.CreateSelect(condVal, newTrueVal, NewFoldedConst(true, falseVal));
		}

		if (Match(a, m_Not(m_Specific(condVal))))
		{
			let newTrueVal = NewFoldedConst(true, trueVal);
			return Instruction.CreateSelect(condVal, newTrueVal, NewFoldedConst(false, falseVal));
		}

		return null;
	}

	/// This tries to simplify binary operations by factorizing out common terms
	/// (e. g. "(A*B)+(A*C)" -> "A*(B+C)").
	public Value TryFactorizationFolds(Instruction inst)
	{
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		let op0 = AsBinaryOperator(lhs);
		let op1 = AsBinaryOperator(rhs);
		Opcode topLevelOpcode = inst.mOpcode;
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		Opcode lhsOpcode = default;
		Opcode rhsOpcode = default;

		if (op0 != null)
			lhsOpcode = GetBinOpsForFactorization(topLevelOpcode, op0, ref a, ref b, op1);
		if (op1 != null)
			rhsOpcode = GetBinOpsForFactorization(topLevelOpcode, op1, ref c, ref d, op0);

		// The instruction has the form "(A op' B) op (C op' D)".  Try to factorize
		// a common term.
		if ((op0 != null) && (op1 != null) && (lhsOpcode == rhsOpcode))
		{
			if (let v = TryFactorization(inst, mSQ, mBuilder, lhsOpcode, a, b, c, d))
				return v;
		}

		// The instruction has the form "(A op' B) op (C)".  Try to factorize common
		// term.
		if (op0 != null)
		{
			if (let ident = GetIdentityValue(lhsOpcode, rhs))
			{
				if (let v = TryFactorization(inst, mSQ, mBuilder, lhsOpcode, a, b, rhs, ident))
					return v;
			}
		}

		// The instruction has the form "(B) op (C op' D)".  Try to factorize common
		// term.
		if (op1 != null)
		{
			if (let ident = GetIdentityValue(rhsOpcode, lhs))
			{
				if (let v = TryFactorization(inst, mSQ, mBuilder, rhsOpcode, lhs, ident, c, d))
					return v;
			}
		}

		return null;
	}

	/// This tries to simplify binary operations which some other binary operation
	/// distributes over either by factorizing out common terms
	/// (eg "(A*B)+(A*C)" -> "A*(B+C)") or expanding out if this results in
	/// simplifications (eg: "A & (B | C) -> (A&B) | (A&C)" if this is a win).
	/// Returns the simplified value, or null if it didn't simplify.
	public Value FoldUsingDistributiveLaws(Instruction inst)
	{
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		let op0 = AsBinaryOperator(lhs);
		let op1 = AsBinaryOperator(rhs);
		Opcode topLevelOpcode = inst.mOpcode;

		// Factorization.
		if (let r = TryFactorizationFolds(inst))
			return r;

		// Expansion.
		if ((op0 != null) && RightDistributesOverLeft(op0.mOpcode, topLevelOpcode))
		{
			// The instruction has the form "(A op' B) op C".  See if expanding it out
			// to "(A op C) op' (B op C)" results in simplifications.
			let a = op0.GetOperand(0);
			let b = op0.GetOperand(1);
			var c = rhs;
			Opcode innerOpcode = op0.mOpcode;

			// op'
			// Disable the use of undef because it's not safe to distribute undef.
			let sqDistributive = mSQ.GetWithInstruction(inst).WithoutUndef;
			let l = InstructionSimplify.SimplifyBinOp(topLevelOpcode, a, c, sqDistributive);
			let r = InstructionSimplify.SimplifyBinOp(topLevelOpcode, b, c, sqDistributive);

			// Do "A op C" and "B op C" both simplify?
			if ((l != null) && (r != null))
			{
				// They do! Return "L op' R".
				c = mBuilder.CreateBinOp(innerOpcode, l, r);
				c.TakeName(inst);
				return c;
			}

			// Does "A op C" simplify to the identity value for the inner opcode?
			if ((l != null) && (l == ConstantExpr.BinOpIdentity(innerOpcode, l.mType)))
			{
				// They do! Return "B op C".
				c = mBuilder.CreateBinOp(topLevelOpcode, b, c);
				c.TakeName(inst);
				return c;
			}

			// Does "B op C" simplify to the identity value for the inner opcode?
			if ((r != null) && (r == ConstantExpr.BinOpIdentity(innerOpcode, r.mType)))
			{
				// They do! Return "A op C".
				c = mBuilder.CreateBinOp(topLevelOpcode, a, c);
				c.TakeName(inst);
				return c;
			}
		}

		if ((op1 != null) && LeftDistributesOverRight(topLevelOpcode, op1.mOpcode))
		{
			// The instruction has the form "A op (B op' C)".  See if expanding it out
			// to "(A op B) op' (A op C)" results in simplifications.
			var a = lhs;
			let b = op1.GetOperand(0);
			let c = op1.GetOperand(1);
			Opcode innerOpcode = op1.mOpcode;

			// op'
			// Disable the use of undef because it's not safe to distribute undef.
			let sqDistributive = mSQ.GetWithInstruction(inst).WithoutUndef;
			let l = InstructionSimplify.SimplifyBinOp(topLevelOpcode, a, b, sqDistributive);
			let r = InstructionSimplify.SimplifyBinOp(topLevelOpcode, a, c, sqDistributive);

			// Do "A op B" and "A op C" both simplify?
			if ((l != null) && (r != null))
			{
				// They do! Return "L op' R".
				a = mBuilder.CreateBinOp(innerOpcode, l, r);
				a.TakeName(inst);
				return a;
			}

			// Does "A op B" simplify to the identity value for the inner opcode?
			if ((l != null) && (l == ConstantExpr.BinOpIdentity(innerOpcode, l.mType)))
			{
				// They do! Return "A op C".
				a = mBuilder.CreateBinOp(topLevelOpcode, a, c);
				a.TakeName(inst);
				return a;
			}

			// Does "A op C" simplify to the identity value for the inner opcode?
			if ((r != null) && (r == ConstantExpr.BinOpIdentity(innerOpcode, r.mType)))
			{
				// They do! Return "A op B".
				a = mBuilder.CreateBinOp(topLevelOpcode, a, b);
				a.TakeName(inst);
				return a;
			}
		}

		return SimplifySelectsFeedingBinaryOp(inst, lhs, rhs);
	}

	public (Value, Value)? MatchSymmetricPair(Value lhs, Value rhs)
	{
		let lhsInst = lhs as Instruction;
		let rhsInst = rhs as Instruction;
		if ((lhsInst == null) || (rhsInst == null) || (lhsInst.mOpcode != rhsInst.mOpcode))
			return null;
		switch (lhsInst.mOpcode)
		{
		case .PHI:
			return MatchSymmetricPhiNodesPair((PHINode)lhs, (PHINode)rhs);
		case .Select:
			let cond = lhsInst.GetOperand(0);
			var trueVal = lhsInst.GetOperand(1);
			var falseVal = lhsInst.GetOperand(2);
			if ((cond == rhsInst.GetOperand(0)) && (trueVal == rhsInst.GetOperand(2)) && (falseVal == rhsInst.GetOperand(1)))
				return (trueVal, falseVal);
			return null;
		case .Call:
			// Match min(a, b) and max(a, b)
			let lhsMinMax = AsMinMaxIntrinsic(lhsInst);
			let rhsMinMax = AsMinMaxIntrinsic(rhsInst);
			if ((lhsMinMax != null) && (rhsMinMax != null) && (lhsMinMax.MinMaxPredicate == rhsMinMax.MinMaxPredicate.Swapped) &&
				(((lhsMinMax.GetOperand(0) == rhsMinMax.GetOperand(0)) && (lhsMinMax.GetOperand(1) == rhsMinMax.GetOperand(1))) ||
				((lhsMinMax.GetOperand(0) == rhsMinMax.GetOperand(1)) && (lhsMinMax.GetOperand(1) == rhsMinMax.GetOperand(0)))))
				return (lhsMinMax.GetOperand(0), lhsMinMax.GetOperand(1));
			return null;
		default:
			return null;
		}
	}

	public Value SimplifySelectsFeedingBinaryOp(Instruction inst, Value lhs, Value rhs)
	{
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		Value e = null;
		Value f = null;
		bool lhsIsSelect = Match(lhs, m_Select(m_Value(ref a), m_Value(ref b), m_Value(ref c)));
		bool rhsIsSelect = Match(rhs, m_Select(m_Value(ref d), m_Value(ref e), m_Value(ref f)));
		if (!lhsIsSelect && !rhsIsSelect)
			return null;

		let si = (Instruction)(lhsIsSelect ? lhs : rhs);

		FastMathFlags fmf = .();
		let guard = scope FastMathFlagGuard(mBuilder);
		if (let fpOp = AsFPMathOperator(inst))
		{
			fmf = fpOp.FastMathFlags;
			mBuilder.mFastMath = fmf.mFlags;
		}

		Opcode opcode = inst.mOpcode;
		let q = mSQ.GetWithInstruction(inst);

		Value cond = null;
		Value true_ = null;
		Value false_ = null;

		// Special-case for add/negate combination. Replace the zero in the negation
		// with the trailing add operand:
		// (Cond ? TVal : -N) + Z --> Cond ? True : (Z - N)
		// (Cond ? -N : FVal) + Z --> Cond ? (Z - N) : False
		Value FoldAddNegate(Value tVal, Value fVal, Value z)
		{
			// We need an 'add' and exactly 1 arm of the select to have been simplified.
			if ((opcode != .Add) || ((true_ == null) && (false_ == null)) || ((true_ != null) && (false_ != null)))
				return null;
			Value n = null;
			if ((true_ != null) && Match(fVal, m_Neg(m_Value(ref n))))
			{
				let sub = mBuilder.CreateSub(z, n);
				return mBuilder.CreateSelect(cond, true_, sub, inst.Name, si);
			}
			if ((false_ != null) && Match(tVal, m_Neg(m_Value(ref n))))
			{
				let sub = mBuilder.CreateSub(z, n);
				return mBuilder.CreateSelect(cond, sub, false_, inst.Name, si);
			}
			return null;
		}

		if (lhsIsSelect && rhsIsSelect && (a == d))
		{
			// (A ? B : C) op (A ? E : F) -> A ? (B op E) : (C op F)
			cond = a;
			true_ = InstructionSimplify.SimplifyBinOp(opcode, b, e, fmf, q);
			false_ = InstructionSimplify.SimplifyBinOp(opcode, c, f, fmf, q);

			if (lhs.HasOneUse && rhs.HasOneUse)
			{
				if ((false_ != null) && (true_ == null))
					true_ = mBuilder.CreateBinOp(opcode, b, e);
				else if ((true_ != null) && (false_ == null))
					false_ = mBuilder.CreateBinOp(opcode, c, f);
			}
		}
		else if (lhsIsSelect && lhs.HasOneUse)
		{
			// (A ? B : C) op Y -> A ? (B op Y) : (C op Y)
			cond = a;
			true_ = InstructionSimplify.SimplifyBinOp(opcode, b, rhs, fmf, q);
			false_ = InstructionSimplify.SimplifyBinOp(opcode, c, rhs, fmf, q);
			if (let newSel = FoldAddNegate(b, c, rhs))
				return newSel;
		}
		else if (rhsIsSelect && rhs.HasOneUse)
		{
			// X op (D ? E : F) -> D ? (X op E) : (X op F)
			cond = d;
			true_ = InstructionSimplify.SimplifyBinOp(opcode, lhs, e, fmf, q);
			false_ = InstructionSimplify.SimplifyBinOp(opcode, lhs, f, fmf, q);
			if (let newSel = FoldAddNegate(e, f, lhs))
				return newSel;
		}

		if ((true_ == null) || (false_ == null))
			return null;

		let newSI = mBuilder.CreateSelect(cond, true_, false_, inst.Name, si);
		newSI.TakeName(inst);
		return newSI;
	}

	/// Freely adapt every user of V as-if V was changed to !V.
	/// WARNING: only if canFreelyInvertAllUsersOf() said this can be done.
	public void FreelyInvertAllUsersOf(Value inst, Value ignoredUser = null)
	{
		for (let u in inst.Users)
		{
			if (u == ignoredUser)
				continue;
			// Don't consider this user.
			switch (((Instruction)u).mOpcode)
			{
			case .Select:
				let si = (Instruction)u;
				si.SwapOperands(1, 2);
				si.SwapProfMetadata();
			case .Br:
				let bi = (Instruction)u;
				bi.SwapSuccessors();
				// swaps prof metadata too
			case .Xor:
				ReplaceInstUsesWith((Instruction)u, inst);
				// Add to worklist for DCE.
				AddToWorklist((Instruction)u);
			default:
				Runtime.FatalError("Got unexpected user - out of sync with ");
			}
		}

		// Update pre-existing debug value uses.
		let records = scope List<DbgRecord>();
		DebugInfo.FindUsers(inst, records);
		let not = scope List<uint64>();
		not.Add(DIExpr.cNot);
		for (let record in records)
		{
			if (record.IsDeclare)
				continue;
			let values = record.GetLocationValues(.. scope .());
			for (int i < values.Count)
			{
				if (values[i] == inst)
					record.SetArg(record.IsAssign ? 2 : 2, DIExpr.AppendOpsToArg(record.Expression, not, (.)i, false));
			}
		}
	}

	/// Given a 'sub' instruction, return the RHS of the instruction if the LHS is a
	/// constant zero (which is the 'negate' form).
	public Value Dyn_castNegVal(Value v)
	{
		Value negV = null;
		if (Match(v, m_Neg(m_Value(ref negV))))
			return negV;

		// Constants can be considered to be negated values if they can be folded.
		if (let c = v as ConstantInt)
			return ConstantExpr.Neg(c);

		if (let c = AsConstantDataVector(v))
		{
			if (c.mType.ElementType.IsInteger)
				return ConstantExpr.Neg(c);
		}

		if (let cv = AsConstantVector(v))
		{
			for (int i = 0, int e = cv.NumOperands; i != e; i++)
			{
				let elt = cv.GetAggregateElement(i);
				if (elt == null)
					return null;

				if (elt is UndefValue)
					continue;

				if (!(elt is ConstantInt))
					return null;
			}
			return ConstantExpr.Neg(cv);
		}

		// Negate integer vector splats.
		if (let cv = v as Constant)
		{
			if (cv.mType.IsVector && cv.mType.ScalarType.IsInteger && (cv.GetSplatValue() != null))
				return ConstantExpr.Neg(cv);
		}

		return null;
	}

	// Try to fold:
	//    1) (fp_binop ({s|u}itofp x), ({s|u}itofp y))
	//        -> ({s|u}itofp (int_binop x, y))
	//    2) (fp_binop ({s|u}itofp x), FpC)
	//        -> ({s|u}itofp (int_binop x, (fpto{s|u}i FpC)))
	//
	// Assuming the sign of the cast for x/y is `OpsFromSigned`.
	public Instruction FoldFBinOpOfIntCastsFromSign(Instruction bo, bool opsFromSigned, Value[2] ints, Constant op1FpC)
	{
		var intOps = ints;
		let fpTy = bo.mType;
		let intTy = intOps[0].mType;

		int intSz = intTy.ScalarSizeInBits;
		// This is the maximum number of inuse bits by the integer where the int -> fp
		// casts are exact.
		int maxRepresentableBits = fpTy.ScalarType.FloatKind.Precision;

		// Preserve known number of leading bits. This can allow us to trivial nsw/nuw
		// checks later on.
		int[2] numUsedLeadingBits = .(intSz, intSz);

		bool IsNonZero(int opNo)
		{
			return ValueTracking.IsKnownNonZero(intOps[opNo], mSQ);
		}

		bool IsNonNeg(int opNo)
		{
			return ValueTracking.ComputeKnownBits(intOps[opNo], mSQ).IsNonNegative;
		}

		// Check if we know for certain that ({s|u}itofp op) is exact.
		bool IsValidPromotion(int opNo, ref int[2] numUsedLeadingBits)
		{
			// Can we treat this operand as the desired sign?
			if ((opsFromSigned != IsSIToFPInst(bo.GetOperand(opNo))) && !IsNonNeg(opNo))
				return false;

			// If fp precision >= bitwidth(op) then its exact.
			// NB: This is slightly conservative for `sitofp`. For signed conversion, we
			// can handle `MaxRepresentableBits == IntSz - 1` as the sign bit will be
			// handled specially. We can't, however, increase the bound arbitrarily for
			// `sitofp` as for larger sizes, it won't sign extend.
			if (maxRepresentableBits < intSz)
			{
				// Otherwise if its signed cast check that fp precisions >= bitwidth(op) -
				// numSignBits(op).
				if (opsFromSigned)
					numUsedLeadingBits[opNo] = intSz - ComputeNumSignBits(intOps[opNo]);
				else
				{
					// Finally for unsigned check that fp precision >= bitwidth(op) -
					// numLeadingZeros(op).
					numUsedLeadingBits[opNo] = intSz - ValueTracking.ComputeKnownBits(intOps[opNo], mSQ).CountMinLeadingZeros;
				}
			}

			// NB: We could also check if op is known to be a power of 2 or zero (which
			// will always be representable). Its unlikely, however, that is we are
			// unable to bound op in any way we will be able to pass the overflow checks
			// later on.
			if (maxRepresentableBits < numUsedLeadingBits[opNo])
				return false;
			// Signed + Mul also requires that op is non-zero to avoid -0 cases.
			return !opsFromSigned || (bo.mOpcode != .FMul) || IsNonZero(opNo);
		}

		// If we have a constant rhs, see if we can losslessly convert it to an int.
		if (op1FpC != null)
		{
			// Signed + Mul req non-zero
			if (opsFromSigned && (bo.mOpcode == .FMul) && !Match(op1FpC, m_NonZeroFP()))
				return null;

			let op1IntC = ConstantFolding.ConstantFoldCastOperand(opsFromSigned ? Opcode.FPToSI : Opcode.FPToUI, op1FpC, intTy, mLayout);
			if (op1IntC == null)
				return null;
			if (ConstantFolding.ConstantFoldCastOperand(opsFromSigned ? Opcode.SIToFP : Opcode.UIToFP, op1IntC, fpTy, mLayout) != op1FpC)
				return null;

			// First try to keep sign of cast the same.
			intOps[1] = op1IntC;
		}

		// Ensure lhs/rhs integer types match.
		if (intTy != intOps[1].mType)
			return null;

		if (op1FpC == null)
		{
			if (!IsValidPromotion(1, ref numUsedLeadingBits))
				return null;
		}
		if (!IsValidPromotion(0, ref numUsedLeadingBits))
			return null;

		// Final we check if the integer version of the binop will not overflow.
		Opcode intOpc = default;
		// Because of the precision check, we can often rule out overflows.
		bool needsOverflowCheck = true;
		// Try to conservatively rule out overflow based on the already done precision
		// checks.
		int overflowMaxOutputBits = opsFromSigned ? 2 : 1;
		int overflowMaxCurBits = Math.Max(numUsedLeadingBits[0], numUsedLeadingBits[1]);
		bool outputSigned = opsFromSigned;
		switch (bo.mOpcode)
		{
		case .FAdd:
			intOpc = .Add;
			overflowMaxOutputBits += overflowMaxCurBits;
		case .FSub:
			intOpc = .Sub;
			overflowMaxOutputBits += overflowMaxCurBits;
		case .FMul:
			intOpc = .Mul;
			overflowMaxOutputBits += overflowMaxCurBits * 2;
		default:
			Runtime.FatalError("Unsupported binop");
		}
		// The precision check may have already ruled out overflow.
		if (overflowMaxOutputBits < intSz)
		{
			needsOverflowCheck = false;
			// We can bound unsigned overflow from sub to in range signed value (this is
			// what allows us to avoid the overflow check for sub).
			if (intOpc == .Sub)
				outputSigned = true;
		}

		// Precision check did not rule out overflow, so need to check.
		if (needsOverflowCheck && !WillNotOverflow(intOpc, intOps[0], intOps[1], bo, outputSigned))
			return null;

		let intBinOp = mBuilder.CreateBinOp(intOpc, intOps[0], intOps[1]);
		if (let intBO = AsBinaryOperator(intBinOp))
		{
			intBO.SetHasNoSignedWrap(outputSigned);
			intBO.SetHasNoUnsignedWrap(!outputSigned);
		}
		if (outputSigned)
			return Instruction.CreateCast(.SIToFP, intBinOp, fpTy);
		return Instruction.CreateCast(.UIToFP, intBinOp, fpTy);
	}

	// Try to fold:
	//    1) (fp_binop ({s|u}itofp x), ({s|u}itofp y))
	//        -> ({s|u}itofp (int_binop x, y))
	//    2) (fp_binop ({s|u}itofp x), FpC)
	//        -> ({s|u}itofp (int_binop x, (fpto{s|u}i FpC)))
	public Instruction FoldFBinOpOfIntCasts(Instruction bo)
	{
		// Don't perform the fold on vectors, as the integer operation may be much
		// more expensive than the float operation in that case.
		if (bo.mType.IsVector)
			return null;

		Value[2] intOps = default;
		Constant op1FpC = null;
		// Check for:
		//    1) (binop ({s|u}itofp x), ({s|u}itofp y))
		//    2) (binop ({s|u}itofp x), FpC)
		if ((!Match(bo.GetOperand(0), m_SIToFP(m_Value(ref intOps[0])))) && (!Match(bo.GetOperand(0), m_UIToFP(m_Value(ref intOps[0])))))
			return null;

		if (!Match(bo.GetOperand(1), m_Constant(ref op1FpC)) && (!Match(bo.GetOperand(1), m_SIToFP(m_Value(ref intOps[1])))) &&
			(!Match(bo.GetOperand(1), m_UIToFP(m_Value(ref intOps[1])))))
			return null;

		// Try treating x/y as coming from both `uitofp` and `sitofp`. There are
		// different constraints depending on the sign of the cast.
		// NB: `(uitofp nneg X)` == `(sitofp nneg X)`.
		if (let r = FoldFBinOpOfIntCastsFromSign(bo, false, intOps, op1FpC))
			return r;
		return FoldFBinOpOfIntCastsFromSign(bo, true, intOps, op1FpC);
	}

	/// A binop with a constant operand and a sign-extended boolean operand may be
	/// converted into a select of constants by applying the binary operation to
	/// the constant with the two possible values of the extended boolean (0 or -1).
	public Instruction FoldBinopOfSextBoolToSelect(Instruction bo)
	{
		// TODO: Handle non-commutative binop (constant is operand 0).
		// TODO: Handle zext.
		// TODO: Peek through 'not' of cast.
		let bo0 = bo.GetOperand(0);
		let bo1 = bo.GetOperand(1);
		Value x = null;
		Constant c = null;
		if ((!Match(bo0, m_SExt(m_Value(ref x)))) || !Match(bo1, m_ImmConstant(ref c)) || !x.mType.IsIntOrIntVectorOf(1))
			return null;

		// bo (sext i1 X), C --> select X, (bo -1, C), (bo 0, C)
		let ones = Constant.AllOnesValue(bo.mType);
		let zero = Constant.NullValue(bo.mType);
		let tVal = mBuilder.CreateBinOp(bo.mOpcode, ones, c);
		let fVal = mBuilder.CreateBinOp(bo.mOpcode, zero, c);
		return CreateSelectInstWithUnknownProfile(x, tVal, fVal);
	}

	/// Given an instruction with a select as one operand and a constant as the
	/// other operand, try to fold the binary operator into the select arguments.
	/// This also works for Cast instructions, which obviously do not have a
	/// second operand.
	public Instruction FoldOpIntoSelect(Instruction op, Instruction si, bool foldWithMultiUse = false, bool simplifyBothArms = false)
	{
		// Don't modify shared select instructions unless set FoldWithMultiUse
		if (!si.HasOneUser && !foldWithMultiUse)
			return null;

		let tv = si.GetOperand(1);
		let fv = si.GetOperand(2);

		// Bool selects with constant operands can be folded to logical ops.
		if (si.mType.IsIntOrIntVectorOf(1))
			return null;

		// Avoid breaking min/max reduction pattern,
		// which is necessary for vectorization later.
		if (IsMinMaxIntrinsic(op))
		{
			for (let intrinOp in op.Operands)
			{
				if (let pn = intrinOp as PHINode)
				{
					for (let phiOp in pn.Operands)
					{
						if (phiOp == op)
							return null;
					}
				}
			}
		}

		// Test if a FCmpInst instruction is used exclusively by a select as
		// part of a minimum or maximum operation. If so, refrain from doing
		// any other folding. This helps out other analyses which understand
		// non-obfuscated minimum and maximum idioms. And in this case, at
		// least one of the comparison operands has at least one user besides
		// the compare (the select), which would often largely negate the
		// benefit of folding anyway.
		if (let ci = AsFCmpInst(si.GetOperand(0)))
		{
			if (ci.HasOneUse)
			{
				let op0 = ci.GetOperand(0);
				let op1 = ci.GetOperand(1);
				if ((((tv == op0) && (fv == op1)) || ((fv == op0) && (tv == op1))) && !ci.IsCommutative)
					return null;
			}
		}

		// Make sure that one of the select arms folds successfully.
		var newTV = SimplifyOperationIntoSelectOperand(op, si, true);
		var newFV = SimplifyOperationIntoSelectOperand(op, si, false);
		if ((newTV == null) && (newFV == null))
			return null;

		if (simplifyBothArms && (!((newTV != null) && (newFV != null))))
			return null;

		// Create an instruction for the arm that did not fold.
		if (newTV == null)
			newTV = FoldOperationIntoSelectOperand(op, si, tv, this);
		if (newFV == null)
			newFV = FoldOperationIntoSelectOperand(op, si, fv, this);
		return Instruction.CreateSelect(si.GetOperand(0), newTV, newFV, "", null, si);
	}

	/// In some cases it is beneficial to fold a select into a binary operator.
	/// For example:
	///   %1 = or %in, 4
	///   %2 = select %cond, %1, %in
	///   %3 = or %2, 1
	/// =>
	///   %1 = select i1 %cond, 5, 1
	///   %2 = or %1, %in
	public Instruction FoldBinOpSelectBinOp(Instruction op)
	{
		let si = AsSelectInst(op.GetOperand(0));

		Constant imm = null;
		if ((si == null) || !Match(op.GetOperand(1), m_ImmConstant(ref imm)) || !op.HasOneUse || !si.HasOneUse)
			return null;

		var tv = si.GetOperand(1);
		var fv = si.GetOperand(2);
		Value input = null;
		Value newTV = null;
		Value newFV = null;
		Constant const2 = null;

		if (tv.HasOneUse && Match(tv, m_BinOp(op.mOpcode, m_Specific(fv), m_ImmConstant(ref const2))))
		{
			newTV = ConstantFold.FoldBinary(op.mOpcode, imm, const2);
			newFV = imm;
			input = fv;
		}
		else if (fv.HasOneUse && Match(fv, m_BinOp(op.mOpcode, m_Specific(tv), m_ImmConstant(ref const2))))
		{
			newTV = imm;
			newFV = ConstantFold.FoldBinary(op.mOpcode, imm, const2);
			input = tv;
		}
		else
			return null;

		if ((newTV == null) || (newFV == null))
			return null;

		let newSI = mBuilder.CreateSelect(si.GetOperand(0), newTV, newFV);
		return Instruction.CreateBinary(op.mOpcode, newSI, input);
	}

	/// Given a binary operator, cast instruction, or select which has a PHI node
	/// as operand #0, see if we can fold the instruction into the PHI (which is
	/// only possible if all operands to the PHI are constants).
	public Instruction FoldOpIntoPhi(Instruction inst, PHINode pn, bool allowMultipleUses = false)
	{
		var inst;
		int numPHIValues = pn.NumIncoming;
		if (numPHIValues == 0)
			return null;

		// We normally only transform phis with a single use.  However, if a PHI has
		// multiple uses and they are all the same operation, we can fold *all* of the
		// uses into the PHI.
		bool oneUse = pn.HasOneUse;
		bool identicalUsers = false;
		if (!allowMultipleUses && !oneUse)
		{
			// Walk the use list for the instruction, comparing them to I.
			for (let u in pn.Users)
			{
				let ui = (Instruction)u;
				if ((ui != inst) && !inst.IsIdenticalTo(ui))
					return null;
			}
			// Otherwise, we can replace *all* users with the new PHI we form.
			identicalUsers = true;
		}

		// Check that all operands are phi-translatable.
		for (let op in inst.Operands)
		{
			if (op == pn)
				continue;

			// Non-instructions never require phi-translation.
			let inst = op as Instruction;
			if (inst == null)
				continue;

			// Phi-translate can handle phi nodes in the same block.
			if (inst is PHINode)
			{
				if (inst.mParent == pn.mParent)
					continue;
			}

			// Operand dominates the block, no phi-translation necessary.
			if (mTree.Dominates(inst, pn.mParent))
				continue;

			// Not phi-translatable, bail out.
			return null;
		}

		// Check to see whether the instruction can be folded into each phi operand.
		// If there is one operand that does not fold, remember the BB it is in.
		let newPhiValues = scope List<Value>();
		let opsToMoveUseToIncomingBB = scope List<int>();
		bool seenNonSimplifiedInVal = false;
		for (int i = 0; i != numPHIValues; i++)
		{
			let inVal = pn.GetIncomingValue(i);
			let inBB = pn.GetIncomingBlock(i);

			if (let newVal = SimplifyInstructionWithPHI(inst, pn, inVal, inBB, mLayout, mSQ))
			{
				newPhiValues.Add(newVal);
				continue;
			}

			// Handle some cases that can't be fully simplified, but where we know that
			// the two instructions will fold into one.
			bool WillFold()
			{
				if (!inVal.HasOneUser)
					return false;

				// icmp of ucmp/scmp with constant will fold to icmp.
				APInt ignored = default;
				if (IsCmpIntrinsic(inVal) && Match(inst, m_ICmp(m_Specific(pn), m_APInt(ref ignored))))
					return true;

				// icmp eq zext(bool), 0 will fold to !bool.
				if (IsZExtInst(inVal) && ((Instruction)inVal).GetOperand(0).mType.IsIntOrIntVectorOf(1) &&
					Match(inst, m_SpecificICmp(SameSignPredicate(.IEQ), m_Specific(pn), m_Zero())))
					return true;

				return false;
			}

			if (WillFold())
			{
				opsToMoveUseToIncomingBB.Add(i);
				newPhiValues.Add(null);
				continue;
			}

			if (!oneUse && !identicalUsers)
				return null;

			if (seenNonSimplifiedInVal)
				return null;
			// More than one non-simplified value.
			seenNonSimplifiedInVal = true;

			// If there is exactly one non-simplified value, we can insert a copy of the
			// operation in that block.  However, if this is a critical edge, we would
			// be inserting the computation on some other paths (e.g. inside a loop).
			// Only do this if the pred block is unconditionally branching into the phi
			// block. Also, make sure that the pred block is not dead code.
			let bi = AsBranchInst(inBB.Terminator);
			if ((bi == null) || !bi.IsUnconditional || !mTree.IsReachable(inBB))
				return null;

			newPhiValues.Add(null);
			opsToMoveUseToIncomingBB.Add(i);

			// Do not push the operation across a loop backedge. This could result in
			// an infinite combine loop, and is generally non-profitable (especially
			// if the operation was originally outside the loop).
			if (IsBackEdge(inBB, pn.mParent))
				return null;
		}

		// Clone the instruction that uses the phi node and move it into the incoming
		// BB because we know that the next iteration of InstCombine will simplify it.
		let clones = scope Dictionary<BasicBlock, Instruction>();
		for (let opIndex in opsToMoveUseToIncomingBB)
		{
			let op = pn.GetIncomingValue(opIndex);
			var opBB = pn.GetIncomingBlock(opIndex);

			if (!clones.TryGetValue(opBB, var clone))
			{
				clone = inst.Clone();
				for (int j < clone.NumOperands)
				{
					let operand = clone.GetOperand(j);
					clone.SetOperand(j, (operand == pn) ? op : operand.DoPHITranslation(pn.mParent, opBB));
				}
				clone = InsertNewInstBefore(clone, opBB.Terminator);
				clones[opBB] = clone;
				// We may have speculated the instruction.
				clone.DropUBImplyingMetadata();
			}

			newPhiValues[opIndex] = clone;
		}

		// Okay, we can do the transformation: create the new PHI node.
		let newPN = PHINode.Create(inst.mType);
		InsertNewInstBefore(newPN, pn);
		newPN.TakeName(pn);
		newPN.DebugLoc = pn.DebugLoc;

		for (int i = 0; i != numPHIValues; i++)
			newPN.AddIncoming(newPhiValues[i], pn.GetIncomingBlock(i));

		if (identicalUsers)
		{
			// Collect and deduplicate users up-front to avoid iterator invalidation.
			let toReplace = scope SetVector<Instruction>();
			for (let u in pn.Users)
			{
				let user = (Instruction)u;
				if (user == inst)
					continue;
				toReplace.Add(user);
			}
			for (let inst in toReplace)
			{
				ReplaceInstUsesWith(inst, newPN);
				EraseInstFromFunction(inst);
			}
			oneUse = true;
		}

		if (oneUse)
			Local.ReplaceAllDbgUsesWith(pn, newPN, pn, mTree);
		return ReplaceInstUsesWith(inst, newPN);
	}

	/// Try to fold binary operators whose operands are simple interleaved
	/// recurrences to a single recurrence. This is a common pattern in reduction
	/// operations.
	/// Example:
	///   %phi1 = phi [init1, %BB1], [%op1, %BB2]
	///   %phi2 = phi [init2, %BB1], [%op2, %BB2]
	///   %op1 = binop %phi1, constant1
	///   %op2 = binop %phi2, constant2
	///   %rdx = binop %op1, %op2
	/// -->
	///   %phi_combined = phi [init_combined, %BB1], [%op_combined, %BB2]
	///   %rdx_combined = binop %phi_combined, constant_combined
	public Instruction FoldBinopWithRecurrence(Instruction bo)
	{
		if (!bo.IsAssociative)
			return null;

		// Find the interleaved binary ops.
		Opcode opc = bo.mOpcode;
		let bo0 = AsBinaryOperator(bo.GetOperand(0));
		let bo1 = AsBinaryOperator(bo.GetOperand(1));
		if ((bo0 == null) || (bo1 == null) || !bo0.HasNUses(2) || !bo1.HasNUses(2) || (bo0.mOpcode != opc) || (bo1.mOpcode != opc) ||
			!bo0.IsAssociative || !bo1.IsAssociative || (bo0.mParent != bo1.mParent))
			return null;

		// Find the matching phis, forming the recurrences.
		PHINode pn0 = null;
		PHINode pn1 = null;
		Value start0 = null;
		Value step0 = null;
		Value start1 = null;
		Value step1 = null;
		if (!MatchSimpleRecurrence(bo0, ref pn0, ref start0, ref step0) || !pn0.HasOneUse ||
			!MatchSimpleRecurrence(bo1, ref pn1, ref start1, ref step1) || !pn1.HasOneUse || (pn0.mParent != pn1.mParent))
			return null;

		// Convert the start and step values to constants.
		let init0 = start0 as Constant;
		let init1 = start1 as Constant;
		let c0 = step0 as Constant;
		let c1 = step1 as Constant;
		if ((init0 == null) || (init1 == null) || (c0 == null) || (c1 == null))
			return null;

		// Fold the recurrence constants.
		let init = ConstantFold.FoldBinary(opc, init0, init1);
		let c = ConstantFold.FoldBinary(opc, c0, c1);
		if ((init == null) || (c == null))
			return null;

		// Create the reduced PHI.
		let newPN = PHINode.Create(pn0.mType, "reduced.phi");

		// Create the new binary op.
		let newBO = Instruction.CreateBinary(opc, newPN, c);
		if ((opc == .FAdd) || (opc == .FMul))
		{
			// Intersect FMF flags for FADD and FMUL.
			let intersect = (bo0.FastMathFlags & bo1.FastMathFlags) & bo.FastMathFlags;
			newBO.SetFastMathFlags(intersect);
		}
		else
		{
			OverflowTracking flags = .();
			flags.mAllKnownNonNegative = false;
			flags.mAllKnownNonZero = false;
			flags.MergeFlags(bo0);
			flags.MergeFlags(bo1);
			flags.MergeFlags(bo);
			flags.ApplyFlags(newBO);
		}
		newBO.TakeName(bo);

		for (int i = 0, int end = pn0.NumIncoming; i != end; i++)
		{
			let v = pn0.GetIncomingValue(i);
			let bb = pn0.GetIncomingBlock(i);
			if (v == init0)
				newPN.AddIncoming(init, bb);
			else if (v == bo0)
				newPN.AddIncoming(newBO, bb);
			else
				Runtime.FatalError("Unexpected incoming value!");
		}

		// Insert the new recurrence and remove the old (dead) ones.
		InsertNewInstWith(newPN, pn0);
		InsertNewInstWith(newBO, bo0);

		EraseInstFromFunction(ReplaceInstUsesWith(bo0, PoisonValue.Get(bo0.mType)));
		EraseInstFromFunction(ReplaceInstUsesWith(bo1, PoisonValue.Get(bo1.mType)));
		EraseInstFromFunction(pn0);
		EraseInstFromFunction(pn1);

		return ReplaceInstUsesWith(bo, newBO);
	}

	/// For a binary operator with 2 phi operands, try to hoist the binary
	/// operation before the phi. This can result in fewer instructions in
	/// patterns where at least one set of phi operands simplifies.
	/// Example:
	/// BB3: binop (phi [X, BB1], [C1, BB2]), (phi [Y, BB1], [C2, BB2])
	/// -->
	/// BB1: BO = binop X, Y
	/// BB3: phi [BO, BB1], [(binop C1, C2), BB2]
	public Instruction FoldBinopWithPhiOperands(Instruction bo)
	{
		// Attempt to fold binary operators whose operands are simple recurrences.
		if (let newBO = FoldBinopWithRecurrence(bo))
			return newBO;

		// TODO: This should be similar to the incoming values check in foldOpIntoPhi:
		//       we are guarding against replicating the binop in >1 predecessor.
		//       This could miss matching a phi with 2 constant incoming values.
		let phi0 = bo.GetOperand(0) as PHINode;
		let phi1 = bo.GetOperand(1) as PHINode;
		if ((phi0 == null) || (phi1 == null) || !phi0.HasOneUse || !phi1.HasOneUse || (phi0.NumOperands != phi1.NumOperands))
			return null;

		// TODO: Remove the restriction for binop being in the same block as the phis.
		if ((bo.mParent != phi0.mParent) || (bo.mParent != phi1.mParent))
			return null;

		// Fold if there is at least one specific constant value in phi0 or phi1's
		// incoming values that comes from the same block and this specific constant
		// value can be used to do optimization for specific binary operator.
		// For example:
		// %phi0 = phi i32 [0, %bb0], [%i, %bb1]
		// %phi1 = phi i32 [%j, %bb0], [0, %bb1]
		// %add = add i32 %phi0, %phi1
		// ==>
		// %add = phi i32 [%j, %bb0], [%i, %bb1]
		let c = ConstantExpr.BinOpIdentity(bo.mOpcode, bo.mType, false);
		if (c != null)
		{
			let newIncomingValues = scope List<Value>();
			bool canFold = phi0.NumIncoming == phi1.NumIncoming;
			for (int i = 0; canFold && (i < phi0.NumIncoming); i++)
			{
				let value0 = phi0.GetIncomingValue(i), value1 = phi1.GetIncomingValue(i);
				if ((phi0.GetIncomingBlock(i) != phi1.GetIncomingBlock(i)) || ((value0 != c) && (value1 != c)))
					canFold = false;
				newIncomingValues.Add((value0 == c) ? value1 : value0);
			}

			if (canFold)
			{
				let newPhi = PHINode.Create(phi0.mType);
				for (int i < phi0.NumIncoming)
					newPhi.AddIncoming(newIncomingValues[i], phi0.GetIncomingBlock(i));
				return newPhi;
			}
		}

		if ((phi0.NumIncoming != 2) || (phi1.NumIncoming != 2))
			return null;

		// Match a pair of incoming constants for one of the predecessor blocks.
		BasicBlock constBB = null;
		BasicBlock otherBB = null;
		Constant c0 = null;
		Constant c1 = null;
		if (Match(phi0.GetIncomingValue(0), m_ImmConstant(ref c0)))
		{
			constBB = phi0.GetIncomingBlock(0);
			otherBB = phi0.GetIncomingBlock(1);
		}
		else if (Match(phi0.GetIncomingValue(1), m_ImmConstant(ref c0)))
		{
			constBB = phi0.GetIncomingBlock(1);
			otherBB = phi0.GetIncomingBlock(0);
		}
		else
			return null;
		if (!Match(phi1.GetValueFor(constBB), m_ImmConstant(ref c1)))
			return null;

		// The block that we are hoisting to must reach here unconditionally.
		// Otherwise, we could be speculatively executing an expensive or
		// non-speculative op.
		let predBlockBranch = AsBranchInst(otherBB.Terminator);
		if ((predBlockBranch == null) || predBlockBranch.IsConditional || !mTree.IsReachable(otherBB))
			return null;

		// TODO: This check could be tightened to only apply to binops (div/rem) that
		//       are not safe to speculatively execute. But that could allow hoisting
		//       potentially expensive instructions (fdiv for example).
		for (var bbIter = bo.mParent.mFirst; bbIter != bo; bbIter = bbIter.mNext)
		{
			if (!IsGuaranteedToTransferExecutionToSuccessor(bbIter))
				return null;
		}

		// Fold constants for the predecessor block with constant incoming values.
		let newC = ConstantFolding.ConstantFoldBinaryOpOperands(bo.mOpcode, c0, c1, mLayout);
		if (newC == null)
			return null;

		// Make a new binop in the predecessor block with the non-constant incoming
		// values.
		mBuilder.SetInsertPoint(predBlockBranch);
		let newBO = mBuilder.CreateBinOp(bo.mOpcode, phi0.GetValueFor(otherBB), phi1.GetValueFor(otherBB));
		if (let notFoldedNewBO = AsBinaryOperator(newBO))
			notFoldedNewBO.CopyIRFlags(bo);

		// Replace the binop with a phi of the new values. The old phis are dead.
		let newPhi = PHINode.Create(bo.mType);
		newPhi.AddIncoming(newBO, otherBB);
		newPhi.AddIncoming(newC, constBB);
		return newPhi;
	}

	/// This is a convenience wrapper function for the above two functions.
	public Instruction FoldBinOpIntoSelectOrPhi(Instruction inst)
	{
		bool isOtherParamConst = inst.GetOperand(1) is Constant;

		if (let sel = AsSelectInst(inst.GetOperand(0)))
		{
			if (let newSel = FoldOpIntoSelect(inst, sel, false, !isOtherParamConst))
				return newSel;
		}
		else if (let pn = inst.GetOperand(0) as PHINode)
		{
			if (let newPhi = FoldOpIntoPhi(inst, pn))
				return newPhi;
		}
		return null;
	}

	/// Find a constant NewC that has property:
	///   shuffle(NewC, ShMask) = C
	/// Returns nullptr if such a constant does not exist e.g. ShMask=<0,0> C=<1,2>
	///
	/// A 1-to-1 mapping is not required. Example:
	/// ShMask = <1,1,2,2> and C = <5,5,6,6> --> NewC = <poison,5,6,poison>
	public Constant UnshuffleConstant(Span<int32> shMask, Constant c, IRType newCTy)
	{
		if (newCTy.IsScalableVector)
		{
			let splat = c.GetSplatValue();
			if (splat == null)
				return null;
			return ConstantAggregate.Splat(newCTy.ElementCount, splat);
		}

		if (((int)newCTy.NumElements) > ((int)c.mType.NumElements))
			return null;

		int newCNumElts = (int)newCTy.NumElements;
		let poisonScalar = PoisonValue.Get(c.mType.ScalarType);
		let newVecC = scope List<Constant>()..AddRepeated(newCNumElts, poisonScalar);
		int numElts = (int)c.mType.NumElements;
		for (int i = 0; i < numElts; i++)
		{
			let cElt = c.GetAggregateElement(i);
			if (shMask[i] >= 0)
			{
				let newCElt = newVecC[shMask[i]];
				// Bail out if:
				// 1. The constant vector contains a constant expression.
				// 2. The shuffle needs an element of the constant vector that can't
				//    be mapped to a new constant vector.
				// 3. This is a widening shuffle that copies elements of V1 into the
				//    extended elements (extending with poison is allowed).
				if ((cElt == null) || ((!(newCElt is PoisonValue)) && (newCElt != cElt)) || (i >= newCNumElts))
					return null;
				newVecC[shMask[i]] = cElt;
			}
		}
		return ConstantAggregate.Get(newVecC);
	}

	/// Canonicalize the position of binops relative to shufflevector.
	public Instruction FoldVectorBinop(Instruction inst)
	{
		if (!inst.mType.IsVector)
			return null;

		Opcode opcode = inst.mOpcode;
		var lhs = inst.GetOperand(0);
		var rhs = inst.GetOperand(1);

		Instruction FoldConstantsThroughSubVectorInsertSplat(Value maybeSubVector, Value maybeSplat, bool splatLHS)
		{
			Value idx = null;
			Constant splat = null;
			Constant subVector = null;
			Constant dest = null;
			if ((!Match(maybeSplat, m_ConstantSplat(m_Constant(ref splat)))) ||
				(!Match(maybeSubVector, m_VectorInsert(m_Constant(ref dest), m_Constant(ref subVector), m_Value(ref idx)))))
				return null;
			subVector = ConstantFoldBinOpWithSplat(opcode, subVector, splat, splatLHS, mLayout);
			dest = ConstantFoldBinOpWithSplat(opcode, dest, splat, splatLHS, mLayout);
			if ((subVector == null) || (dest == null))
				return null;
			let insertVector = mBuilder.CreateInsertVector(dest.mType, dest, subVector, ((ConstantInt)idx).ZExtValue);
			return ReplaceInstUsesWith(inst, insertVector);
		}

		// If one operand is a constant splat and the other operand is a
		// `vector.insert` where both the destination and subvector are constant,
		// apply the operation to both the destination and subvector, returning a new
		// constant `vector.insert`. This helps constant folding for scalable vectors.
		if (let folded = FoldConstantsThroughSubVectorInsertSplat(lhs, rhs, false))
			return folded;
		if (let folded = FoldConstantsThroughSubVectorInsertSplat(rhs, lhs, true))
			return folded;

		// If both operands of the binop are vector concatenations, then perform the
		// narrow binop on each pair of the source operands followed by concatenation
		// of the results.
		Value l0 = null;
		Value l1 = null;
		Value r0 = null;
		Value r1 = null;
		Span<int32> mask = default;
		if (Match(lhs, m_Shuffle(m_Value(ref l0), m_Value(ref l1), m_Mask(ref mask))) &&
			Match(rhs, m_Shuffle(m_Value(ref r0), m_Value(ref r1), m_SpecificMask(mask))) && lhs.HasOneUse && rhs.HasOneUse &&
			((ShuffleVectorInst)lhs).IsConcat && ((ShuffleVectorInst)rhs).IsConcat)
		{
			// This transform does not have the speculative execution constraint as
			// below because the shuffle is a concatenation. The new binops are
			// operating on exactly the same elements as the existing binop.
			// TODO: We could ease the mask requirement to allow different undef lanes,
			//       but that requires an analysis of the binop-with-undef output value.
			let newBO0 = mBuilder.CreateBinOp(opcode, l0, r0);
			if (let bo = AsBinaryOperator(newBO0))
				bo.CopyIRFlags(inst);
			let newBO1 = mBuilder.CreateBinOp(opcode, l1, r1);
			if (let bo = AsBinaryOperator(newBO1))
				bo.CopyIRFlags(inst);
			return ShuffleVectorInst.Create(newBO0, newBO1, mask);
		}

		CallBase CreateBinOpReverse(Value x, Value y)
		{
			let v = mBuilder.CreateBinOp(opcode, x, y, inst.Name);
			if (let bo = AsBinaryOperator(v))
				bo.CopyIRFlags(inst);
			let m = inst.Module;
			let f = Intrinsic.Get(IntrinsicID.VectorReverse).Declare(m, params scope IRType[](v.mType));
			return CallBase.Create(f, scope Value[](v));
		}

		// NOTE: Reverse shuffles don't require the speculative execution protection
		// below because they don't affect which lanes take part in the computation.
		Value v1 = null;
		Value v2 = null;
		if (Match(lhs, m_VecReverse(m_Value(ref v1))))
		{
			// Op(rev(V1), rev(V2)) -> rev(Op(V1, V2))
			if (Match(rhs, m_VecReverse(m_Value(ref v2))) && (lhs.HasOneUse || rhs.HasOneUse || ((lhs == rhs) && lhs.HasNUses(2))))
				return CreateBinOpReverse(v1, v2);

			// Op(rev(V1), RHSSplat)) -> rev(Op(V1, RHSSplat))
			if (lhs.HasOneUse && IsSplatValue(rhs))
				return CreateBinOpReverse(v1, rhs);
		}
		else if (IsSplatValue(lhs) && Match(rhs, m_OneUse(m_VecReverse(m_Value(ref v2)))))
		{
			// Op(LHSSplat, rev(V2)) -> rev(Op(LHSSplat, V2))
			return CreateBinOpReverse(lhs, v2);
		}

		CallBase CreateBinOpVPReverse(Value x, Value y, Value evl)
		{
			let v = mBuilder.CreateBinOp(opcode, x, y, inst.Name);
			if (let bo = AsBinaryOperator(v))
				bo.CopyIRFlags(inst);

			let ec = v.mType.ElementCount;
			let allTrueMask = mBuilder.CreateVectorSplat(ec, mBuilder.mContext.GetBool(true));
			let m = inst.Module;
			let f = Intrinsic.Get(IntrinsicID.ExperimentalVpReverse).Declare(m, params scope IRType[](v.mType));
			return CallBase.Create(f, scope Value[](v, allTrueMask, evl));
		}

		Value evl = null;
		if (Match(lhs, m_Intrinsic(.ExperimentalVpReverse, m_Value(ref v1), m_AllOnes(), m_Value(ref evl))))
		{
			// Op(rev(V1), rev(V2)) -> rev(Op(V1, V2))
			if (Match(rhs, m_Intrinsic(.ExperimentalVpReverse, m_Value(ref v2), m_AllOnes(), m_Specific(evl))) &&
				(lhs.HasOneUse || rhs.HasOneUse || ((lhs == rhs) && lhs.HasNUses(2))))
				return CreateBinOpVPReverse(v1, v2, evl);

			// Op(rev(V1), RHSSplat)) -> rev(Op(V1, RHSSplat))
			if (lhs.HasOneUse && IsSplatValue(rhs))
				return CreateBinOpVPReverse(v1, rhs, evl);
		}
		else if (IsSplatValue(lhs) && Match(rhs, m_Intrinsic(.ExperimentalVpReverse, m_Value(ref v2), m_AllOnes(), m_Value(ref evl))))
		{
			// Op(LHSSplat, rev(V2)) -> rev(Op(LHSSplat, V2))
			return CreateBinOpVPReverse(lhs, v2, evl);
		}

		// It may not be safe to reorder shuffles and things like div, urem, etc.
		// because we may trap when executing those ops on unknown vector elements.
		// See PR20059.
		if (!IsSafeToSpeculativelyExecuteWithVariableReplaced(inst))
			return null;

		ShuffleVectorInst CreateBinOpShuffle(Value x, Value y, Span<int32> m)
		{
			let xy = mBuilder.CreateBinOp(opcode, x, y);
			if (let bo = AsBinaryOperator(xy))
				bo.CopyIRFlags(inst);
			return ShuffleVectorInst.Create(xy, m);
		}

		// If both arguments of the binary operation are shuffles that use the same
		// mask and shuffle within a single vector, move the shuffle after the binop.
		if (Match(lhs, m_Shuffle(m_Value(ref v1), m_Poison(), m_Mask(ref mask))) &&
			Match(rhs, m_Shuffle(m_Value(ref v2), m_Poison(), m_SpecificMask(mask))) && (v1.mType == v2.mType) &&
			(lhs.HasOneUse || rhs.HasOneUse || (lhs == rhs)))
		{
			// Op(shuffle(V1, Mask), shuffle(V2, Mask)) -> shuffle(Op(V1, V2), Mask)
			return CreateBinOpShuffle(v1, v2, mask);
		}

		// If both arguments of a commutative binop are select-shuffles that use the
		// same mask with commuted operands, the shuffles are unnecessary.
		if (inst.IsCommutative && Match(lhs, m_Shuffle(m_Value(ref v1), m_Value(ref v2), m_Mask(ref mask))) &&
			Match(rhs, m_Shuffle(m_Specific(v2), m_Specific(v1), m_SpecificMask(mask))))
		{
			let lShuf = (ShuffleVectorInst)lhs;
			let rShuf = (ShuffleVectorInst)rhs;
			// TODO: Allow shuffles that contain undefs in the mask?
			//       That is legal, but it reduces undef knowledge.
			// TODO: Allow arbitrary shuffles by shuffling after binop?
			//       That might be legal, but we have to deal with poison.
			if (lShuf.IsSelect && !IsContained(lShuf.mMask, ShuffleVectorInst.cPoison) && rShuf.IsSelect && !IsContained(rShuf.mMask, ShuffleVectorInst.cPoison))
			{
				// Example:
				// LHS = shuffle V1, V2, <0, 5, 6, 3>
				// RHS = shuffle V2, V1, <0, 5, 6, 3>
				// LHS + RHS --> (V10+V20, V21+V11, V22+V12, V13+V23) --> V1 + V2
				let newBO = Instruction.CreateBinary(opcode, v1, v2);
				newBO.CopyIRFlags(inst);
				return newBO;
			}
		}

		// If one argument is a shuffle within one vector and the other is a constant,
		// try moving the shuffle after the binary operation. This canonicalization
		// intends to move shuffles closer to other shuffles and binops closer to
		// other binops, so they can be folded. It may also enable demanded elements
		// transforms.
		Constant c = null;
		if (Match(inst, m_c_BinOp(m_OneUse(m_Shuffle(m_Value(ref v1), m_Poison(), m_Mask(ref mask))), m_ImmConstant(ref c))))
		{
			bool constOp1 = rhs is Constant;
			if (var newC = UnshuffleConstant(mask, c, v1.mType))
			{
				// For fixed vectors, lanes of NewC not used by the shuffle will be poison
				// which will cause UB for div/rem. Mask them with a safe constant.
				if (v1.mType.IsFixedVector && inst.IsIntDivRem)
					newC = GetSafeVectorConstantForBinop(opcode, newC, constOp1);

				// Op(shuffle(V1, Mask), C) -> shuffle(Op(V1, NewC), Mask)
				// Op(C, shuffle(V1, Mask)) -> shuffle(Op(NewC, V1), Mask)
				let newLHS = constOp1 ? v1 : newC;
				let newRHS = constOp1 ? newC : v1;
				return CreateBinOpShuffle(newLHS, newRHS, mask);
			}
		}

		// Try to reassociate to sink a splat shuffle after a binary operation.
		if (inst.IsAssociative && inst.IsCommutative)
		{
			// Canonicalize shuffle operand as LHS.
			if (rhs is ShuffleVectorInst)
				Swap!(lhs, rhs);

			Value x = null;
			Span<int32> maskC = default;
			int splatIndex = 0;
			Value y = null;
			Value otherOp = null;
			if ((!Match(lhs, m_OneUse(m_Shuffle(m_Value(ref x), m_Undef(), m_Mask(ref maskC))))) ||
				!Match(maskC, m_SplatOrPoisonMask(ref splatIndex)) || (x.mType != inst.mType) ||
				(!Match(rhs, m_OneUse(m_BinOp(opcode, m_Value(ref y), m_Value(ref otherOp))))))
				return null;

			// FIXME: This may not be safe if the analysis allows undef elements. By
			//        moving 'Y' before the splat shuffle, we are implicitly assuming
			//        that it is not undef/poison at the splat index.
			if (IsSplatValue(otherOp, splatIndex))
				Swap!(y, otherOp);
			else if (!IsSplatValue(y, splatIndex))
				return null;

			// X and Y are splatted values, so perform the binary operation on those
			// values followed by a splat followed by the 2nd binary operation:
			// bo (splat X), (bo Y, OtherOp) --> bo (splat (bo X, Y)), OtherOp
			let newBO = mBuilder.CreateBinOp(opcode, x, y);
			let newMask = scope List<int32>()..AddRepeated(maskC.Length, (int32)splatIndex);
			let newSplat = mBuilder.CreateShuffleVector(newBO, newMask);
			let r = Instruction.CreateBinary(opcode, newSplat, otherOp);

			// Intersect FMF on both new binops. Other (poison-generating) flags are
			// dropped to be safe.
			if (IsFPMathOperator(r))
			{
				r.CopyFastMathFlags(inst);
				r.AndIRFlags(rhs);
			}
			if (let newInstBO = AsBinaryOperator(newBO))
				newInstBO.CopyIRFlags(r);
			return r;
		}

		return null;
	}

	/// Try to narrow the width of a binop if at least 1 operand is an extend of
	/// of a value. This requires a potentially expensive known bits check to make
	/// sure the narrow op does not overflow.
	public Instruction NarrowMathIfNoOverflow(Instruction bo)
	{
		// We need at least one extended operand.
		var op0 = bo.GetOperand(0);
		var op1 = bo.GetOperand(1);

		// If this is a sub, we swap the operands since we always want an extension
		// on the RHS. The LHS can be an extension or a constant.
		if (bo.mOpcode == .Sub)
			Swap!(op0, op1);

		Value x = null;
		bool isSext = Match(op0, m_SExt(m_Value(ref x)));
		if (!isSext && (!Match(op0, m_ZExt(m_Value(ref x)))))
			return null;

		// If both operands are the same extension from the same source type and we
		// can eliminate at least one (hasOneUse), this might work.
		Opcode castOpc = isSext ? Opcode.SExt : Opcode.ZExt;
		Value y = null;
		if (!(Match(op1, m_ZExtOrSExt(m_Value(ref y))) && (x.mType == y.mType) && (((User)op1).AnyOpcode == castOpc) &&
			(op0.HasOneUse || op1.HasOneUse)))
		{
			// If that did not match, see if we have a suitable constant operand.
			// Truncating and extending must produce the same constant.
			Constant wideC = null;
			if (!op0.HasOneUse || !Match(op1, m_Constant(ref wideC)))
				return null;
			let narrowC = ConstantFolding.GetLosslessInvCast(wideC, x.mType, castOpc, mLayout);
			if (narrowC == null)
				return null;
			y = narrowC;
		}

		// Swap back now that we found our operands.
		if (bo.mOpcode == .Sub)
			Swap!(x, y);

		// Both operands have narrow versions. Last step: the math must not overflow
		// in the narrow width.
		if (!WillNotOverflow(bo.mOpcode, x, y, bo, isSext))
			return null;

		// bo (ext X), (ext Y) --> ext (bo X, Y)
		// bo (ext X), C       --> ext (bo X, C')
		let narrowBO = mBuilder.CreateBinOp(bo.mOpcode, x, y, "narrow");
		if (let newBinOp = AsBinaryOperator(narrowBO))
		{
			if (isSext)
				newBinOp.SetHasNoSignedWrap();
			else
				newBinOp.SetHasNoUnsignedWrap();
		}
		return Instruction.CreateCast(castOpc, narrowBO, bo.mType);
	}

	public Instruction VisitGEPOfGEP(GetElementPtrInst gep, User src)
	{
		// Combine Indices - If the source pointer to this getelementptr instruction
		// is a getelementptr instruction with matching element type, combine the
		// indices of the two getelementptr instructions into a single instruction.
		if (!ShouldMergeGEPs((User)gep, src))
			return null;

		if (let inst = CanonicalizeGEPOfConstGEPI8(gep, src, this))
			return inst;

		if (let inst = CombineConstantOffsets(gep, this))
			return inst;

		if (GetElementPtrInst.GetIndexedType(src.GEPSourceType, scope List<Value>(src.Operands)) != gep.GEPSourceType)
			return null;

		// Find out whether the last index in the source GEP is a sequential idx.
		bool endsWithSequential = false;
		var step = GepTypeBegin(src);
		for (int i = 1; i < src.NumOperands; i++)
		{
			endsWithSequential = !step.IsStruct;
			step.Next();
		}
		if (!endsWithSequential)
			return null;

		// Replace: gep (gep %P, long B), long A, ...
		// With:    T = long A+B; gep %P, T, ...
		let so1 = src.GetOperand(src.NumOperands - 1);
		let go1 = gep.GetOperand(1);

		// If they aren't the same type, then the input hasn't been processed
		// by the loop above yet (which canonicalizes sequential index types to
		// intptr_t).  Just avoid transforming this until the input has been
		// normalized.
		if (so1.mType != go1.mType)
			return null;

		let sum = InstructionSimplify.SimplifyAddInst(go1, so1, false, false, mSQ.GetWithInstruction(gep));
		// Only do the combine when we are sure the cost after the
		// merge is never more than that before the merge.
		if (sum == null)
			return null;

		let indices = scope List<Value>();
		for (int i = 1; i < src.NumOperands - 1; i++)
			indices.Add(src.GetOperand(i));
		indices.Add(sum);
		for (int i = 2; i < gep.NumOperands; i++)
			indices.Add(gep.GetOperand(i));

		// Don't create GEPs with more than one non-zero index.
		int numNonZeroIndices = 0;
		for (let index in indices)
		{
			let c = index as Constant;
			if ((c == null) || !c.IsNullValue)
				numNonZeroIndices++;
		}
		if (numNonZeroIndices > 1)
			return null;

		return ReplaceInstUsesWith(gep,
			mBuilder.CreateGEP(src.GEPSourceType, src.GetOperand(0), indices, "", GetMergedGEPNoWrapFlags(src, (User)gep)));
	}

	public Instruction VisitGetElementPtrInst(GetElementPtrInst gep)
	{
		var gep;
		let ptrOp = gep.GetOperand(0);
		let indices = scope List<Value>()..AddRange(gep.Indices);
		let gepType = gep.mType;
		let gepEltType = gep.GEPSourceType;
		if (let v = InstructionSimplify.SimplifyGEPInst(gepEltType, ptrOp, indices, gep.GEPFlags, mSQ.GetWithInstruction(gep)))
			return ReplaceInstUsesWith(gep, v);

		// For vector geps, use the generic demanded vector support.
		// Skip if GEP return type is scalable. The number of elements is unknown at
		// compile-time.
		if (let gepfvTy = gepType.AsFixedVector)
		{
			int vWidth = (int)gepfvTy.NumElements;
			var poisonElts = APInt(vWidth, 0);
			let allOnesEltMask = APInt.AllOnes(vWidth);
			if (let v = SimplifyDemandedVectorElts(gep, allOnesEltMask, ref poisonElts))
			{
				if (v != gep)
					return ReplaceInstUsesWith(gep, v);
				return gep;
			}
		}

		// Eliminate unneeded casts for indices, and replace indices which displace
		// by multiples of a zero size type with zero.
		bool madeChange = false;

		// Index width may not be the same width as pointer width.
		// Data layout chooses the right type based on supported integer types.
		let newScalarIndexTy = mLayout.GetIndexType(ptrOp.mType.ScalarType);

		var gti = GepTypeBegin(gep);
		for (int i = 1; i < gep.NumOperands; i++)
		{
			defer { gti.Next(); }
			let index = gep.GetOperand(i);
			// Skip indices into struct types.
			if (gti.IsStruct)
				continue;

			let indexTy = index.mType;
			let newIndexType = indexTy.IsVector ? IRType.Vector(newScalarIndexTy, indexTy.ElementCount) : newScalarIndexTy;

			// If the element type has zero size then any index over it is equivalent
			// to an index of zero, so replace it with zero if it is not zero already.
			let eltTy = gti.IndexedType;
			if (eltTy.IsSized && mLayout.TypeAllocSize(eltTy).IsZero)
			{
				if (!(index is Constant) || !Match(index, m_Zero()))
				{
					gep.SetOperand(i, Constant.NullValue(newIndexType));
					madeChange = true;
				}
			}

			if (indexTy != newIndexType)
			{
				// If we are using a wider index than needed for this platform, shrink
				// it to what we need.  If narrower, sign-extend it to what we need.
				// This explicit cast can make subsequent optimizations more obvious.
				if (indexTy.ScalarSizeInBits < newIndexType.ScalarSizeInBits)
				{
					if (gep.HasNoUnsignedWrap && gep.GEPFlags.HasNoUnsignedSignedWrap)
						gep.SetOperand(i, mBuilder.CreateZExt(gep.GetOperand(i), newIndexType, "", true));
					else
						gep.SetOperand(i, mBuilder.CreateSExt(gep.GetOperand(i), newIndexType));
				}
				else
					gep.SetOperand(i, mBuilder.CreateTrunc(gep.GetOperand(i), newIndexType, "", gep.HasNoUnsignedWrap, gep.GEPFlags.HasNoUnsignedSignedWrap));
				madeChange = true;
			}
		}
		if (madeChange)
			return gep;

		// Canonicalize constant GEPs to i8 type.
		if (!gepEltType.IsIntegerOf(8) && gep.HasAllConstantIndices)
		{
			var offset = APInt(mLayout.IndexBits(gepType.AddressSpace), 0);
			if (gep.AccumulateConstantOffset(mLayout, ref offset))
				return ReplaceInstUsesWith(gep, mBuilder.CreatePtrAdd(ptrOp, ConstantInt.Get(mBuilder.mContext, offset), "", gep.GEPFlags));
		}

		if (ShouldCanonicalizeGEPToPtrAdd(gep))
		{
			let offset = EmitGEPOffset((User)gep);
			let newGEP = mBuilder.CreatePtrAdd(ptrOp, offset, "", gep.GEPFlags);
			return ReplaceInstUsesWith(gep, newGEP);
		}

		// Strip trailing zero indices.
		let lastIdx = indices.Back as Constant;
		if ((lastIdx != null) && lastIdx.IsNullValue && !lastIdx.mType.IsVector)
			return ReplaceInstUsesWith(gep, mBuilder.CreateGEP(gep.GEPSourceType, ptrOp, indices.GetRange(0, indices.Count - 1), "", gep.GEPFlags));

		// Strip leading zero indices.
		let firstIdx = indices.Front as Constant;
		if ((firstIdx != null) && firstIdx.IsNullValue && !firstIdx.mType.IsVector)
		{
			var second = GepTypeBegin(gep);
			second.Next();
			if (!second.IsStruct)
				return ReplaceInstUsesWith(gep,
					mBuilder.CreateGEP(second.IndexedType, gep.GetOperand(0), indices.GetRange(1), "", gep.GEPFlags));
		}

		// Scalarize vector operands; prefer splat-of-gep.as canonical form.
		// Note that this looses information about undef lanes; we run it after
		// demanded bits to partially mitigate that loss.
		if (gepType.IsVector && AnyOf(gep.Operands, scope (op) => op.mType.IsVector && (GetSplatValue(op) != null)))
		{
			let newOps = scope List<Value>();
			for (let op in gep.Operands)
			{
				if (op.mType.IsVector)
				{
					if (let scalar = GetSplatValue(op))
					{
						newOps.Add(scalar);
						continue;
					}
				}
				newOps.Add(op);
			}

			var res = mBuilder.CreateGEP(gep.GEPSourceType, newOps[0], newOps.GetRange(1), gep.Name, gep.GEPFlags);
			if (!res.mType.IsVector)
			{
				let ec = gepType.ElementCount;
				res = mBuilder.CreateVectorSplat(ec, res);
			}
			return ReplaceInstUsesWith(gep, res);
		}

		bool seenNonZeroIndex = false;
		for (int idxNum < indices.Count)
		{
			let c = indices[idxNum] as Constant;
			if ((c != null) && c.IsNullValue)
				continue;

			if (!seenNonZeroIndex)
			{
				seenNonZeroIndex = true;
				continue;
			}

			// GEP has multiple non-zero indices: Split it.
			let frontIndices = indices.GetRange(0, idxNum);
			let frontGEP = mBuilder.CreateGEP(gepEltType, ptrOp, frontIndices, scope $"{gep.Name}.split", gep.GEPFlags);

			let backIndices = scope List<Value>();
			backIndices.Add(Constant.NullValue(newScalarIndexTy));
			backIndices.AddRange(indices.GetRange(idxNum));
			return GetElementPtrInst.Create(GetElementPtrInst.GetTypeAtIndices(gepEltType, frontIndices), frontGEP, backIndices, gep.GEPFlags);
		}

		// Check to see if the inputs to the PHI node are getelementptr instructions.
		if (let pn = ptrOp as PHINode)
		{
			if (let newPtrOp = FoldGEPOfPhi(gep, pn, mBuilder))
				return ReplaceOperand(gep, 0, newPtrOp);
		}

		if (let src = AsGEPOperator(ptrOp))
		{
			if (let inst = VisitGEPOfGEP(gep, src))
				return inst;
		}

		if ((gep.NumOperands - 1) == 1)
		{
			int as_ = gep.mType.AddressSpace;
			if (gep.GetOperand(1).mType.ScalarSizeInBits == mLayout.IndexBits(as_))
			{
				uint64 tyAllocSize = mLayout.AllocSize(gepEltType);

				if (tyAllocSize == 1)
				{
					// Canonicalize (gep i8* X, (ptrtoint Y)-(ptrtoint X)) to (bitcast Y),
					// but only if the result pointer is only used as if it were an integer.
					// (The case where the underlying object is the same is handled by
					// InstSimplify.)
					var x = gep.GetOperand(0);
					Value y = null;
					if (Match(gep.GetOperand(1), m_Sub(m_PtrToIntOrAddr(m_Value(ref y)), m_PtrToIntOrAddr(m_Specific(x)))) && (gepType == y.mType))
					{
						bool hasNonAddressBits = mLayout.IndexBits(as_) != mLayout.PointerBits(as_);
						bool changed = false;
						gep.ReplaceUsesWithIf(y, scope [&] (u) =>
							{
								bool shouldReplace = (IsPtrToAddrInst(u.mUser) || IsICmpInst(u.mUser)) ||
									(!hasNonAddressBits && IsPtrToIntInst(u.mUser));
								changed |= shouldReplace;
								return shouldReplace;
							});
						return changed ? gep : null;
					}
				}
				else if (let exactIns = AsPossiblyExactOperator(gep.GetOperand(1)))
				{
					// Canonicalize (gep T* X, V / sizeof(T)) to (gep i8* X, V)
					Value v = null;
					if (exactIns.IsExact)
					{
						if ((MathExtras.IsPowerOf2(tyAllocSize) &&
							Match(gep.GetOperand(1), m_Shr(m_Value(ref v), m_SpecificInt((uint64)MathExtras.CountTrailingZeros(tyAllocSize))))) ||
							Match(gep.GetOperand(1), m_IDiv(m_Value(ref v), m_SpecificInt(tyAllocSize))))
							return GetElementPtrInst.Create(mBuilder.mContext.Int8Type, gep.GetOperand(0), scope Value[](v), gep.GEPFlags);
					}
					if (exactIns.IsExact && exactIns.HasOneUse)
					{
						// Try to canonicalize non-i8 element type to i8 if the index is an
						// exact instruction. If the index is an exact instruction (div/shr)
						// with a constant RHS, we can fold the non-i8 element scale into the
						// div/shr (similiar to the mul case, just inverted).
						APInt c = default;
						APInt? newC = null;
						if (MathExtras.IsPowerOf2(tyAllocSize) && Match(exactIns, m_Shr(m_Value(ref v), m_APInt(ref c))) &&
							c.UGe((uint64)MathExtras.CountTrailingZeros(tyAllocSize)))
							newC = c - APInt(c.Width, (uint64)MathExtras.CountTrailingZeros(tyAllocSize));
						else if (Match(exactIns, m_UDiv(m_Value(ref v), m_APInt(ref c))))
						{
							let size = APInt(c.Width, tyAllocSize);
							if (c.URem(size).IsZero)
								newC = c.UDiv(size);
						}
						else if (Match(exactIns, m_SDiv(m_Value(ref v), m_APInt(ref c))))
						{
							let size = APInt(c.Width, tyAllocSize);
							let quot = c.SDiv(size);
							// For sdiv we need to make sure we arent creating INT_MIN / -1.
							if (!quot.IsAllOnes && c.SRem(size).IsZero)
								newC = quot;
						}

						if (newC.HasValue)
						{
							let newOp = mBuilder.CreateBinOp(((User)exactIns).OperatorOpcode.Value, v, ConstantInt.Get(v.mType, newC.Value));
							((Instruction)newOp).SetIsExact();
							return GetElementPtrInst.Create(mBuilder.mContext.Int8Type, gep.GetOperand(0), scope Value[](newOp), gep.GEPFlags);
						}
					}
				}
			}
		}
		// We do not handle pointer-vector geps here.
		if (gepType.IsVector)
			return null;

		if (!gep.IsInBounds)
		{
			int idxWidth = mLayout.IndexBits(ptrOp.mType.AddressSpace);
			var basePtrOffset = APInt(idxWidth, 0);
			let underlyingPtrOp = ptrOp.StripAndAccumulateConstantOffsets(mLayout, ref basePtrOffset, false);
			uint64 derefBytes = underlyingPtrOp.GetDereferenceableBytes(mLayout, let canBeNull);
			if (!canBeNull && (derefBytes != 0))
			{
				if (gep.AccumulateConstantOffset(mLayout, ref basePtrOffset) && !basePtrOffset.IsNegative)
				{
					let allocSize = APInt(idxWidth, derefBytes);
					if (basePtrOffset.ULe(allocSize))
						return GetElementPtrInst.CreateInBounds(gep.GEPSourceType, ptrOp, indices, gep.Name);
				}
			}
		}

		// nusw + nneg -> nuw
		if (gep.GEPFlags.HasNoUnsignedSignedWrap && !gep.HasNoUnsignedWrap &&
			AllOf(gep.Indices, scope (idx) => IsKnownNonNegative(idx, mSQ.GetWithInstruction(gep))))
		{
			gep.SetNoWrapFlags(gep.GEPFlags | GEPNoWrapFlags.NoUnsignedWrap());
			return gep;
		}

		// These rewrites are trying to preserve inbounds/nuw attributes. So we want
		// to do this after having tried to derive "nuw" above.
		if ((gep.NumOperands - 1) == 1)
		{
			// Given (gep p, x+y) we want to determine the common nowrap flags for both
			// geps if transforming into (gep (gep p, x), y).
			GEPNoWrapFlags GetPreservedNoWrapFlags(bool addIsNUW)
			{
				// We can preserve both "inbounds nuw", "nusw nuw" and "nuw" if we know
				// that x + y does not have unsigned wrap.
				if (gep.HasNoUnsignedWrap && addIsNUW)
					return gep.GEPFlags;
				return GEPNoWrapFlags.None();
			}

			// Try to replace ADD + GEP with GEP + GEP.
			Value idx1 = null;
			Value idx2 = null;
			if (Match(gep.GetOperand(1), m_OneUse(m_AddLike(m_Value(ref idx1), m_Value(ref idx2)))))
			{
				//   %idx = add i64 %idx1, %idx2
				//   %gep = getelementptr i32, ptr %ptr, i64 %idx
				// as:
				//   %newptr = getelementptr i32, ptr %ptr, i64 %idx1
				//   %newgep = getelementptr i32, ptr %newptr, i64 %idx2
				bool nuw = Match(gep.GetOperand(1), m_NUWAddLike(m_Value(), m_Value()));
				let nwFlags = GetPreservedNoWrapFlags(nuw);
				let newPtr = mBuilder.CreateGEP(gep.GEPSourceType, gep.GetOperand(0), scope Value[](idx1), "", nwFlags);
				return ReplaceInstUsesWith(gep, mBuilder.CreateGEP(gep.GEPSourceType, newPtr, scope Value[](idx2), "", nwFlags));
			}
			ConstantInt c = null;
			if (Match(gep.GetOperand(1), m_OneUse(m_SExtLike(m_OneUse(m_NSWAddLike(m_Value(ref idx1), m_ConstantInt(ref c)))))))
			{
				// %add = add nsw i32 %idx1, idx2
				// %sidx = sext i32 %add to i64
				// %gep = getelementptr i32, ptr %ptr, i64 %sidx
				// as:
				// %newptr = getelementptr i32, ptr %ptr, i32 %idx1
				// %newgep = getelementptr i32, ptr %newptr, i32 idx2
				bool nuw = Match(gep.GetOperand(1), m_NNegZExt(m_NUWAddLike(m_Value(), m_Value())));
				let nwFlags = GetPreservedNoWrapFlags(nuw);
				let newPtr = mBuilder.CreateGEP(gep.GEPSourceType, gep.GetOperand(0),
					scope Value[](mBuilder.CreateSExt(idx1, gep.GetOperand(1).mType)), "", nwFlags);
				return ReplaceInstUsesWith(gep,
					mBuilder.CreateGEP(gep.GEPSourceType, newPtr, scope Value[](mBuilder.CreateSExt(c, gep.GetOperand(1).mType)), "", nwFlags));
			}
		}

		if (let r = FoldSelectGEP(gep, mBuilder))
			return r;

		return null;
	}

	public Instruction VisitAllocSite(Instruction mi)
	{
		// If we have a malloc call which is only used in any amount of comparisons to
		// null and free calls, delete the calls and replace the comparisons with true
		// or false as appropriate.
		// This is based on the principle that we can substitute our own allocation
		// function (which will never return null) rather than knowledge of the
		// specific function being called. In some sense this can change the permitted
		// outputs of a program (when we convert a malloc to an alloca, the fact that
		// the allocation is now on the stack is potentially visible, for example),
		// but we believe in a permissible manner.
		let users = scope List<Instruction>();

		// If we are removing an alloca with a dbg.declare, insert dbg.value calls
		// before each store.
		let dvRs = scope List<DbgRecord>();
		if (mi is AllocaInst)
			DebugInfo.FindUsers(mi, dvRs);

		// Determine what getInitialValueOfAllocation would return without actually
		// allocating the result.
		bool knowInitUndef = false;
		bool knowInitZero = false;
		let init = MemoryBuiltins.GetInitialValue(mi, mLibrary, mi.Context.Int8Type);
		if (init != null)
		{
			if (init is UndefValue)
				knowInitUndef = true;
			else if (init.IsNullValue)
				knowInitZero = true;
		}
		// The various sanitizers don't actually return undef memory, but rather
		// memory initialized with special forms of runtime poison
		let f = mi.Func;
		if (f.HasFnAttribute(.SanitizeMemory) || f.HasFnAttribute(.SanitizeAddress))
			knowInitUndef = false;

		ModRefInfo? removable = IsAllocSiteRemovable(mi, users, mLibrary, knowInitZero | knowInitUndef);
		if (removable.HasValue)
		{
			// An instruction is listed once per use.
			let erased = scope HashSet<Instruction>();
			for (let inst in users)
			{
				// Lowering all @llvm.objectsize and MTI calls first because they may use
				// a bitcast/GEP of the alloca we are removing.
				if (erased.Contains(inst))
					continue;

				if (let ii = AsIntrinsicInst(inst))
				{
					if (ii.IntrinsicID == .Objectsize)
					{
						let insertedInstructions = scope List<Instruction>();
						let result = MemoryBuiltins.LowerObjectSizeCall(ii, mLayout, mLibrary, mAA, true, insertedInstructions);
						for (let inserted in insertedInstructions)
							mWorklist.Add(inserted);
						ReplaceInstUsesWith(inst, result);
						EraseInstFromFunction(inst);
						erased.Add(inst);
						// Skip examining in the next loop.
						continue;
					}
					if (let mti = AsMemTransferInst(inst))
					{
						if (knowInitZero && removable.Value.IsRef)
						{
							let guard = scope InsertPointGuard(mBuilder);
							mBuilder.SetInsertPoint(mti);
							let m = mBuilder.CreateMemSet(mti.GetOperand(0), ConstantInt.Get(mi.Context.Int8Type, 0), mti.GetOperand(2),
								mti.DestAlign);
							m.CopyMetadata(mti);
						}
					}
				}
			}
			for (let inst in users)
			{
				if (!erased.Add(inst))
					continue;

				if (let c = AsICmpInst(inst))
					ReplaceInstUsesWith(c, ConstantInt.Get(c.Context.Int1Type, c.mPredicate.IsFalseWhenEqual ? 1 : 0));
				else if (let si = AsStoreInst(inst))
				{
					for (let dvr in dvRs)
					{
						if (dvr.IsDeclare)
							DebugInfo.ConvertDeclare(dvr, si);
					}
				}
				else
				{
					// Casts, GEP, or anything else: we're about to delete this instruction,
					// so it can not have any valid uses.
					Constant replace = null;
					if (IsLoadInst(inst))
						replace = knowInitUndef ? UndefValue.Get(inst.mType) : Constant.NullValue(inst.mType);
					else
						replace = PoisonValue.Get(inst.mType);
					ReplaceInstUsesWith(inst, replace);
				}
				EraseInstFromFunction(inst);
			}

			if (let ii = AsInvokeInst(mi))
			{
				// Replace invoke with a NOP intrinsic to maintain the original CFG
				let nop = Intrinsic.Get(.Donothing).Declare(ii.Module);
				let newII = new CallBase(.Invoke, nop.mValueType, nop, default);
				newII.AddDestinations(ii.GetSuccessor(0), ii.GetSuccessor(1));
				ii.mParent.Insert(newII, null);
				newII.DebugLoc = ii.DebugLoc;
			}

			// Remove debug intrinsics which describe the value contained within the
			// alloca. In addition to removing dbg.{declare,addr} which simply point to
			// the alloca, remove dbg.value(<alloca>, ..., DW_OP_deref)'s as well, e.g.:
			//
			// ```
			//   define void @foo(i32 %0) {
			//     %a = alloca i32                              ; Deleted.
			//     store i32 %0, i32* %a
			//     dbg.value(i32 %0, "arg0")                    ; Not deleted.
			//     dbg.value(i32* %a, "arg0", DW_OP_deref)      ; Deleted.
			//     call void @trivially_inlinable_no_op(i32* %a)
			//     ret void
			//  }
			// ```
			//
			// This may not be required if we stop describing the contents of allocas
			// using dbg.value(<alloca>, ..., DW_OP_deref), but we currently do this in
			// the LowerDbgDeclare utility.
			//
			// If there is a dead store to `%a` in @trivially_inlinable_no_op, the
			// "arg0" dbg.value may be stale after the call. However, failing to remove
			// the DW_OP_deref dbg.value causes large gaps in location coverage.
			//
			// FIXME: the Assignment Tracking project has now likely made this
			// redundant (and it's sometimes harmful).
			for (let dvr in dvRs)
			{
				if (dvr.IsDeclare || DIExpr.StartsWithDeref(dvr.Expression))
					dvr.EraseFromParent();
			}

			return EraseInstFromFunction(mi);
		}
		return null;
	}

	public Instruction VisitFree(CallBase fi, Value op)
	{
		// free undef -> unreachable.
		if (op is UndefValue)
		{
			// Leave a marker since we can't modify the CFG here.
			CreateNonTerminatorUnreachable(fi);
			return EraseInstFromFunction(fi);
		}

		// If we have 'free null' delete the instruction.  This can happen in stl code
		// when lots of inlining happens.
		if (op is ConstantPointerNull)
			return EraseInstFromFunction(fi);

		// If we had free(realloc(...)) with no intervening uses, then eliminate the
		// realloc() entirely.
		let ci = AsCallInst(op);
		if ((ci != null) && ci.HasOneUse)
		{
			if (let reallocatedOp = MemoryBuiltins.GetReallocatedOperand(ci))
				return EraseInstFromFunction(ReplaceInstUsesWith(ci, reallocatedOp));
		}

		// If we optimize for code size, try to move the call to free before the null
		// test so that simplify cfg can remove the empty block and dead code
		// elimination the branch. I.e., helps to turn something like:
		// if (foo) free(foo);
		// into
		// free(foo);
		//
		// Note that we can only do this for 'free' and not for any flavor of
		// 'operator delete'; there is no 'operator delete' symbol for which we are
		// permitted to invent a call, even if we're passing in a null pointer.
		if (mMinimizeSize)
		{
			LibFunc func = default;
			if (mLibrary.GetLibFunc(fi, out func) && mLibrary.Has(func) && (func == .Free))
			{
				if (let inst = TryToMoveFreeBeforeNullTest(fi, mLayout))
					return inst;
			}
		}

		return null;
	}

	public Instruction VisitReturnInst(Instruction ri)
	{
		let retVal = (ri.NumOperands > 0) ? ri.GetOperand(0) : null;
		if (retVal == null)
			return null;

		let f = ri.Func;
		let retTy = retVal.mType;
		if (retTy.IsPointer)
		{
			bool hasDereferenceable = (f.mAttributes.mRet?.Get(.Dereferenceable)?.mInt ?? 0) > 0;
			if (f.HasRetAttribute(.NonNull) || (hasDereferenceable && !IRFunction.IsNullPointerDefined(f, retTy.AddressSpace)))
			{
				if (let v = SimplifyNonNullOperand(retVal, hasDereferenceable))
					return ReplaceOperand(ri, 0, v);
			}
		}

		if (!retTy.IsSupportedFloatingPoint)
			return null;

		FPClassTest returnClass = f.RetNoFPClass;
		if (returnClass == .None)
			return null;

		var knownClass = KnownFPClass();
		if (SimplifyDemandedFPClass(ri, 0, ~returnClass, ref knownClass))
			return ri;

		return null;
	}

	// WARNING: keep in sync with SimplifyCFGOpt::simplifyUnreachable()!
	public bool RemoveInstructionsBeforeUnreachable(Instruction inst)
	{
		// Try to remove the previous instruction if it must lead to unreachable.
		// This includes instructions like stores and "llvm.assume" that may not get
		// removed by simple dead code elimination.
		bool changed = false;
		while (true)
		{
			let prev = inst.mPrev;
			if (prev == null)
				break;
			// While we theoretically can erase EH, that would result in a block that
			// used to start with an EH no longer starting with EH, which is invalid.
			// To make it valid, we'd need to fixup predecessors to no longer refer to
			// this block, but that changes CFG, which is not allowed in InstCombine.
			if (prev.IsEHPad)
				break;

			// Can not drop any more instructions. We're done here.
			if (!IsGuaranteedToTransferExecutionToSuccessor(prev))
				break;

			// Can not drop any more instructions. We're done here.
			// Otherwise, this instruction can be freely erased,
			// even if it is not side-effect free.
			// A value may still have uses before we process it here (for example, in
			// another unreachable block), so convert those to poison.
			ReplaceInstUsesWith(prev, PoisonValue.Get(prev.mType));
			EraseInstFromFunction(prev);
			changed = true;
		}
		return changed;
	}

	public Instruction VisitUnreachableInst(Instruction inst)
	{
		RemoveInstructionsBeforeUnreachable(inst);
		return null;
	}

	public Instruction VisitUnconditionalBranchInst(Instruction bi)
	{
		// If this store is the second-to-last instruction in the basic block
		// (excluding debug info) and if the block ends with
		// an unconditional branch, try to move the store to the successor block.
		var last = bi.mPrev;
		while ((last != null) && last.IsDebugOrPseudoInst)
			last = last.mPrev;
		if (let si = AsStoreInst(last))
		{
			if (MergeStoreIntoSuccessor(si))
				return bi;
		}

		return null;
	}

	public void AddDeadEdge(BasicBlock from, BasicBlock to, List<BasicBlock> worklist)
	{
		if (!mDeadEdges.Add(BasicBlockEdge(from, to)))
			return;

		// Replace phi node operands in successor with poison.
		for (var pn in to.Phis)
		{
			for (var u in pn.IncomingUses)
			{
				if ((pn.GetIncomingBlock(u) == from) && (!(u.mValue is PoisonValue)))
				{
					ReplaceUse(u, PoisonValue.Get(pn.mType));
					AddToWorklist(pn);
					mMadeIRChange = true;
				}
			}
		}

		worklist.Add(to);
	}

	// Under the assumption that I is unreachable, remove it and following
	// instructions. Changes are reported directly to MadeIRChange.
	public void HandleUnreachableFrom(Instruction inst, List<BasicBlock> worklist)
	{
		let bb = inst.mParent;
		// The last one is inst itself, unless that is the terminator.
		var next = (inst == bb.Terminator) ? null : bb.Terminator.mPrev;
		while (next != null)
		{
			let inst2 = next;
			next = (inst2 == inst) ? null : inst2.mPrev;
			if (inst2.HasUses && !inst2.mType.IsToken)
			{
				ReplaceInstUsesWith(inst2, PoisonValue.Get(inst2.mType));
				mMadeIRChange = true;
			}
			if (inst2.IsEHPad || inst2.mType.IsToken)
				continue;
			// RemoveDIs: erase debug-info on this instruction manually.
			inst2.DropDbgRecords();
			EraseInstFromFunction(inst2);
			mMadeIRChange = true;
		}

		let terminator = bb.Terminator;
		terminator.DropDbgRecords();
		for (int i < terminator.NumOperands)
		{
			let op = terminator.GetOperand(i) as Instruction;
			if ((op == null) || op.mType.IsToken)
				continue;
			terminator.SetOperand(i, PoisonValue.Get(op.mType));
			mMadeIRChange = true;
			AddToWorklist(op);
		}

		// Handle potentially dead successors.
		for (let succ in bb.GetSuccessors(.. scope .()))
			AddDeadEdge(bb, succ, worklist);
	}

	public void HandlePotentiallyDeadBlocks(List<BasicBlock> worklist)
	{
		while (!worklist.IsEmpty)
		{
			var bb = worklist.PopBack();
			bool isDead = true;
			for (let pred in bb.GetPredecessors(.. scope .()))
				isDead &= mDeadEdges.Contains(BasicBlockEdge(pred, bb)) || mTree.Dominates(bb, pred);
			if (!isDead)
				continue;

			HandleUnreachableFrom(bb.mFirst, worklist);
		}
	}

	public void HandlePotentiallyDeadSuccessors(BasicBlock bb, BasicBlock liveSucc)
	{
		let worklist = scope List<BasicBlock>();
		for (let succ in bb.GetSuccessors(.. scope .()))
		{
			// The live successor isn't dead.
			if (succ == liveSucc)
				continue;

			AddDeadEdge(bb, succ, worklist);
		}

		HandlePotentiallyDeadBlocks(worklist);
	}

	public Instruction VisitBranchInst(Instruction bi)
	{
		if (bi.IsUnconditional)
			return VisitUnconditionalBranchInst(bi);

		// Change br (not X), label True, label False to: br X, label False, True
		let cond = bi.GetOperand(0);
		Value x = null;
		if (Match(cond, m_Not(m_Value(ref x))) && (!(x is Constant)))
		{
			// Swap Destinations and condition...
			bi.SwapSuccessors();
			return ReplaceOperand(bi, 0, x);
		}

		// Canonicalize logical-and-with-invert as logical-or-with-invert.
		// This is done by inverting the condition and swapping successors:
		// br (X && !Y), T, F --> br !(X && !Y), F, T --> br (!X || Y), F, T
		Value y = null;
		if (IsSelectInst(cond) && Match(cond, m_OneUse(m_LogicalAnd(m_Value(ref x), m_OneUse(m_Not(m_Value(ref y)))))))
		{
			let notX = mBuilder.CreateNot(x, scope $"not.{x.Name}");
			let or = mBuilder.CreateLogicalOr(notX, y);
			bi.SwapSuccessors();
			return ReplaceOperand(bi, 0, or);
		}

		// If the condition is irrelevant, remove the use so that other
		// transforms on the condition become more effective.
		if ((!(cond is ConstantInt)) && (bi.GetSuccessor(0) == bi.GetSuccessor(1)))
			return ReplaceOperand(bi, 0, ConstantInt.False(cond.mType));

		// Canonicalize, for example, fcmp_one -> fcmp_oeq.
		SameSignPredicate pred = .();
		if (Match(cond, m_OneUse(m_FCmp(ref pred, m_Value(), m_Value()))) && !InstCombiner.IsCanonicalPredicate(pred))
		{
			// Swap destinations and condition.
			let cmp = (CmpInst)cond;
			cmp.mPredicate = pred.Inverse;
			bi.SwapSuccessors();
			mWorklist.Push(cmp);
			return bi;
		}

		if (cond is UndefValue)
		{
			HandlePotentiallyDeadSuccessors(bi.mParent, null);
			return null;
		}
		if (let ci = cond as ConstantInt)
		{
			HandlePotentiallyDeadSuccessors(bi.mParent, bi.GetSuccessor((ci.ZExtValue == 0) ? 1 : 0));
			return null;
		}

		// Replace all dominated uses of the condition with true/false
		// Ignore constant expressions to avoid iterating over uses on other
		// functions.
		if ((!(cond is Constant)) && (bi.GetSuccessor(0) != bi.GetSuccessor(1)))
		{
			for (var u in cond.Uses)
			{
				let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
				if (mTree.Dominates(edge0, u))
				{
					ReplaceUse(u, ConstantInt.True(cond.mType));
					AddToWorklist((Instruction)u.mUser);
					continue;
				}
				let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
				if (mTree.Dominates(edge1, u))
				{
					ReplaceUse(u, ConstantInt.False(cond.mType));
					AddToWorklist((Instruction)u.mUser);
				}
			}
		}

		mDomConditions.RegisterBranch(bi);
		return null;
	}

	static void SetCaseValue(Instruction si, int index, APInt value)
	{
		si.SetOperand(index * 2 + 2, ConstantInt.Get(si.Context, value));
	}

	static bool AllCases(Instruction si, delegate bool(APInt) condition)
	{
		for (int i < si.NumCases)
		{
			if (!condition(si.GetCaseValue(i).mValue))
				return false;
		}
		return true;
	}

	public Instruction VisitSwitchInst(Instruction si)
	{
		let cond = si.GetOperand(0);
		Value op0 = null;
		APInt condOpC = default;

		// Attempt to invert and simplify the switch condition.
		// Change 'switch (X+C) case Case:' into 'switch (X) case Case-C'.
		let isAdd = Match(cond, m_Add(m_Value(ref op0), m_APInt(ref condOpC)));
		// Change 'switch (C-X) case Case:' into 'switch (X) case C-Case'.
		let isSub = !isAdd && Match(cond, m_Sub(m_APInt(ref condOpC), m_Value(ref op0)));
		// Change 'switch (X^C) case Case:' into 'switch (X) case Case^C'.
		// Prevent creation of large case values by excluding extremes.
		if (isAdd || isSub ||
			(Match(cond, m_Xor(m_Value(ref op0), m_APInt(ref condOpC))) && !condOpC.IsSignedMin && !condOpC.IsSignedMax))
		{
			for (int i < si.NumCases)
			{
				let value = si.GetCaseValue(i).mValue;
				SetCaseValue(si, i, isAdd ? value - condOpC : isSub ? condOpC - value : value ^ condOpC);
			}
			return ReplaceOperand(si, 0, op0);
		}

		uint64 shiftAmt = 0;
		if (Match(cond, m_Shl(m_Value(ref op0), m_ConstantInt(ref shiftAmt))) && (shiftAmt < ((uint64)op0.mType.ScalarSizeInBits)) &&
			AllCases(si, scope [&] (value) => value.CountTrailingZeros() >= (int)shiftAmt))
		{
			// Change 'switch (X << 2) case 4:' into 'switch (X) case 1:'.
			let shl = (User)cond;
			if (shl.HasNoUnsignedWrap || shl.HasNoSignedWrap || shl.HasOneUse)
			{
				var newCond = op0;
				if (!shl.HasNoUnsignedWrap && !shl.HasNoSignedWrap)
				{
					// If the shift may wrap, we need to mask off the shifted bits.
					int bitWidth = op0.mType.ScalarSizeInBits;
					newCond = mBuilder.CreateAnd(op0, APInt.LowBitsSet(bitWidth, (int)(((uint64)bitWidth) - shiftAmt)));
				}
				for (int i < si.NumCases)
				{
					let caseVal = si.GetCaseValue(i).mValue;
					let shiftedCase = shl.HasNoSignedWrap ? caseVal.AShr((int)shiftAmt) : caseVal.LShr((int)shiftAmt);
					SetCaseValue(si, i, shiftedCase);
				}
				return ReplaceOperand(si, 0, newCond);
			}
		}

		// Fold switch(zext/sext(X)) into switch(X) if possible.
		if (Match(cond, m_ZExtOrSExt(m_Value(ref op0))))
		{
			bool isZExt = IsZExtInst(cond);
			let srcTy = op0.mType;
			int newWidth = srcTy.ScalarSizeInBits;

			if (AllCases(si, scope [&] (value) => isZExt ? value.IsIntN(newWidth) : value.IsSignedIntN(newWidth)))
			{
				for (int i < si.NumCases)
					SetCaseValue(si, i, si.GetCaseValue(i).mValue.Trunc(newWidth));
				return ReplaceOperand(si, 0, op0);
			}
		}

		// Fold switch(select cond, X, Y) into switch(X/Y) if possible
		if (let select = AsSelectInst(cond))
		{
			if (let v = SimplifySwitchOnSelectUsingRanges(si, select, true))
				return ReplaceOperand(si, 0, v);
			if (let v = SimplifySwitchOnSelectUsingRanges(si, select, false))
				return ReplaceOperand(si, 0, v);
		}

		let known = ComputeKnownBits(cond, si);
		int leadingKnownZeros = known.CountMinLeadingZeros;
		int leadingKnownOnes = known.CountMinLeadingOnes;

		// Compute the number of leading bits we can ignore.
		// TODO: A better way to determine this would use ComputeNumSignBits().
		for (int i < si.NumCases)
		{
			let value = si.GetCaseValue(i).mValue;
			leadingKnownZeros = Math.Min(leadingKnownZeros, value.CountLeadingZeros());
			leadingKnownOnes = Math.Min(leadingKnownOnes, value.CountLeadingOnes());
		}

		int newWidth = known.BitWidth - Math.Max(leadingKnownZeros, leadingKnownOnes);

		// Shrink the condition operand if the new type is smaller than the old type.
		// But do not shrink to a non-standard type, because backend can't generate
		// good code for that yet.
		// TODO: We can make it aggressive again after fixing PR39569.
		if ((newWidth > 0) && (newWidth < known.BitWidth) && ShouldChangeType(known.BitWidth, newWidth))
		{
			let ty = si.Context.GetInt(newWidth);
			mBuilder.SetInsertPoint(si);
			let newCond = mBuilder.CreateTrunc(cond, ty, "trunc");

			for (int i < si.NumCases)
				SetCaseValue(si, i, si.GetCaseValue(i).mValue.Trunc(newWidth));
			return ReplaceOperand(si, 0, newCond);
		}

		if (cond is UndefValue)
		{
			HandlePotentiallyDeadSuccessors(si.mParent, null);
			return null;
		}
		if (let ci = cond as ConstantInt)
		{
			HandlePotentiallyDeadSuccessors(si.mParent, GetSwitchDestination(si, ci));
			return null;
		}

		return null;
	}

	public Instruction FoldExtractOfOverflowIntrinsic(ValueIndexInst ev)
	{
		let wo = AsWithOverflowInst(ev.GetOperand(0));
		if (wo == null)
			return null;

		IntrinsicID ovID = wo.IntrinsicID;
		APInt c = default;
		if (Match(wo.GetOperand(1), m_APIntAllowPoison(ref c)))
		{
			if ((ev.mIndices[0] == 0) && ((ovID == .SmulWithOverflow) || (ovID == .UmulWithOverflow)))
			{
				// extractvalue (any_mul_with_overflow X, -1), 0 --> -X
				if (c.IsAllOnes)
					return Instruction.CreateNeg(wo.GetOperand(0));
				// extractvalue (any_mul_with_overflow X, 2^n), 0 --> X << n
				if (c.IsPowerOf2)
					return Instruction.CreateShl(wo.GetOperand(0), ConstantInt.Get(wo.GetOperand(0).mType, (uint64)c.LogBase2));
			}
		}

		// We're extracting from an overflow intrinsic. See if we're the only user.
		// That allows us to simplify multiple result intrinsics to simpler things
		// that just get one value.
		if (!wo.HasOneUse)
			return null;

		// Check if we're grabbing only the result of a 'with overflow' intrinsic
		// and replace it with a traditional binary instruction.
		if (ev.mIndices[0] == 0)
		{
			Opcode binOp = wo.IntrinsicBinaryOp;
			let lhs = wo.GetOperand(0);
			let rhs = wo.GetOperand(1);
			// Replace the old instruction's uses with poison.
			ReplaceInstUsesWith(wo, PoisonValue.Get(wo.mType));
			EraseInstFromFunction(wo);
			return Instruction.CreateBinary(binOp, lhs, rhs);
		}

		// (usub LHS, RHS) overflows when LHS is unsigned-less-than RHS.
		if (ovID == .UsubWithOverflow)
			return CmpInst.Create(.IULT, wo.GetOperand(0), wo.GetOperand(1));

		// smul with i1 types overflows when both sides are set: -1 * -1 == +1, but
		// +1 is not possible because we assume signed values.
		if ((ovID == .SmulWithOverflow) && wo.GetOperand(0).mType.IsIntOrIntVectorOf(1))
			return Instruction.CreateAnd(wo.GetOperand(0), wo.GetOperand(1));

		// extractvalue (umul_with_overflow X, X), 1 -> X u> 2^(N/2)-1
		if ((ovID == .UmulWithOverflow) && (wo.GetOperand(0) == wo.GetOperand(1)))
		{
			int bitWidth = wo.GetOperand(0).mType.ScalarSizeInBits;
			// Only handle even bitwidths for performance reasons.
			if ((bitWidth % 2) == 0)
				return CmpInst.Create(.IUGT, wo.GetOperand(0), ConstantInt.Get(wo.GetOperand(0).mType, APInt.LowBitsSet(bitWidth, bitWidth / 2)));
		}

		// If only the overflow result is used, and the right hand side is a
		// constant (or constant splat), we can remove the intrinsic by directly
		// checking for overflow.
		if (!c.IsNone)
		{
			// Compute the no-wrap range for LHS given RHS=C, then construct an
			// equivalent icmp, potentially using an offset.
			let nwr = ConstantRange.MakeExactNoWrapRegion(wo.IntrinsicBinaryOp, c, wo.IntrinsicNoWrapKind);

			CmpPredicate pred = default;
			APInt newRHSC = default;
			APInt offset = default;
			nwr.GetEquivalentICmp(ref pred, ref newRHSC, ref offset);
			let opTy = wo.GetOperand(1).mType;
			var newLHS = wo.GetOperand(0);
			if (!offset.IsZero)
				newLHS = mBuilder.CreateAdd(newLHS, ConstantInt.Get(opTy, offset));
			return CmpInst.Create(pred.Inverse, newLHS, ConstantInt.Get(opTy, newRHSC));
		}

		return null;
	}

	public Instruction VisitExtractValueInst(ValueIndexInst ev)
	{
		let agg = ev.GetOperand(0);

		if (ev.mIndices.IsEmpty)
			return ReplaceInstUsesWith(ev, agg);

		if (let v = InstructionSimplify.SimplifyExtractValueInst(agg, ev.mIndices, mSQ.GetWithInstruction(ev)))
			return ReplaceInstUsesWith(ev, v);

		Value cond = null;
		Value trueVal = null;
		Value falseVal = null;
		if (Match(ev, m_ExtractValue(m_Intrinsic(.Frexp, m_Select(m_Value(ref cond), m_Value(ref trueVal), m_Value(ref falseVal))))))
		{
			let selInst = (Instruction)((CallBase)agg).GetOperand(0);
			if (let result = FoldFrexpOfSelect(ev, (CallBase)agg, selInst, mBuilder))
				return ReplaceInstUsesWith(ev, result);
		}
		if (let iv = AsInsertValueInst(agg))
		{
			// We're extracting from an insertvalue instruction, compare the indices
			let ext = ev.mIndices, ins = iv.mIndices;
			int common = 0;
			for (; (common < ext.Count) && (common < ins.Count); common++)
			{
				if (ins[common] != ext[common])
				{
					// The insert and extract both reference distinctly different elements.
					// This means the extract is not influenced by the insert, and we can
					// replace the aggregate operand of the extract with the aggregate
					// operand of the insert. i.e., replace
					// %I = insertvalue { i32, { i32 } } %A, { i32 } { i32 42 }, 1
					// %E = extractvalue { i32, { i32 } } %I, 0
					// with
					// %E = extractvalue { i32, { i32 } } %A, 0
					return ValueIndexInst.CreateExtract(iv.GetOperand(0), ext);
				}
			}
			if ((common == ext.Count) && (common == ins.Count))
			{
				// Both iterators are at the end: Index lists are identical. Replace
				// %B = insertvalue { i32, { i32 } } %A, i32 42, 1, 0
				// %C = extractvalue { i32, { i32 } } %B, 1, 0
				// with "i32 42"
				return ReplaceInstUsesWith(ev, iv.GetOperand(1));
			}
			if (common == ext.Count)
			{
				// The extract list is a prefix of the insert list. i.e. replace
				// %I = insertvalue { i32, { i32 } } %A, i32 42, 1, 0
				// %E = extractvalue { i32, { i32 } } %I, 1
				// with
				// %X = extractvalue { i32, { i32 } } %A, 1
				// %E = insertvalue { i32 } %X, i32 42, 0
				// by switching the order of the insert and extract (though the
				// insertvalue should be left in, since it may have other uses).
				let newEV = mBuilder.CreateExtractValue(iv.GetOperand(0), ext);
				return ValueIndexInst.CreateInsert(newEV, iv.GetOperand(1), ins.GetRange(common));
			}
			if (common == ins.Count)
			{
				// The insert list is a prefix of the extract list
				// We can simply remove the common indices from the extract and make it
				// operate on the inserted value instead of the insertvalue result.
				// i.e., replace
				// %I = insertvalue { i32, { i32 } } %A, { i32 } { i32 42 }, 1
				// %E = extractvalue { i32, { i32 } } %I, 1, 0
				// with
				// %E extractvalue { i32 } { i32 42 }, 0
				return ValueIndexInst.CreateExtract(iv.GetOperand(1), ext.GetRange(common));
			}
		}

		if (let r = FoldExtractOfOverflowIntrinsic(ev))
			return r;

		if (let l = AsLoadInst(agg))
		{
			// Bail out if the aggregate contains scalable vector type
			{
				let sTy = agg.mType.AsStruct;
				if ((sTy != null) && sTy.IsScalable)
					return null;
			}

			// If the (non-volatile) load only has one use, we can rewrite this to a
			// load from a GEP. This reduces the size of the load. If a load is used
			// only by extractvalue instructions then this either must have been
			// optimized before, or it is a struct with padding, in which case we
			// don't want to do the transformation as it loses padding knowledge.
			if (l.IsSimple && l.HasOneUse)
			{
				// extractvalue has integer indices, getelementptr has Value*s. Convert.
				let indices = scope List<Value>();
				// Prefix an i32 0 since we need the first element.
				indices.Add(mBuilder.GetInt32(0));
				for (let idx in ev.mIndices)
					indices.Add(mBuilder.GetInt32(idx));

				// We need to insert these at the location of the old load, not at that of
				// the extractvalue.
				mBuilder.SetInsertPoint(l);
				let gep = mBuilder.CreateInBoundsGEP(l.mType, l.Pointer, indices);
				let nl = mBuilder.CreateLoad(ev.mType, gep);
				// Whatever aliasing information we had for the orignal load must also
				// hold for the smaller load, so propagate the annotations.
				AAMDNodes(l).ApplyTo(nl);
				// Returning the load directly will cause the main loop to insert it in
				// the wrong spot, so use replaceInstUsesWith().
				return ReplaceInstUsesWith(ev, nl);
			}
		}

		if (let pn = agg as PHINode)
		{
			if (let res = FoldOpIntoPhi(ev, pn))
				return res;
		}

		// Canonicalize extract (select Cond, TV, FV)
		// -> select cond, (extract TV), (extract FV)
		if (let si = AsSelectInst(agg))
		{
			if (let r = FoldOpIntoSelect(ev, si, true))
				return r;
		}

		// We could simplify extracts from other values. Note that nested extracts may
		// already be simplified implicitly by the above: extract (extract (insert) )
		// will be translated into extract ( insert ( extract ) ) first and then just
		// the value inserted, if appropriate. Similarly for extracts from single-use
		// loads: extract (extract (load)) will be translated to extract (load (gep))
		// and if again single-use then via load (gep (gep)) to load (gep).
		// However, double extracts from e.g. function arguments or return values
		// aren't handled yet.
		return null;
	}

	public Instruction VisitLandingPadInst(LandingPadInst li)
	{
		// The logic here should be correct for any real-world personality function.
		// However if that turns out not to be true, the offending logic can always
		// be conditioned on the personality function, like the catch-all logic is.
		EHPersonality personality = EHPersonality.Classify(li.mParent.mFunc.Personality);

		// Simplify the list of clauses, eg by removing repeated catch clauses
		// (these are often created by inlining).
		bool makeNewInstruction = false;
		// If true, recreate using the following:
		let newClauses = scope List<Constant>();
		// - Clauses for the new instruction;
		bool cleanupFlag = li.mCleanup;

		// - The new instruction is a cleanup.
		let alreadyCaught = scope HashSet<Value>();
		// Typeinfos known caught already.
		for (int i = 0, int e = li.NumOperands; i != e; i++)
		{
			bool isLastClause = (i + 1) == e;
			if (!li.GetOperand(i).mType.IsArray)
			{
				// A catch clause.
				let catchClause = (Constant)li.GetOperand(i);
				let typeInfo = catchClause.StripPointerCasts();

				// If we already saw this clause, there is no point in having a second
				// copy of it.
				if (alreadyCaught.Add(typeInfo))
				{
					// This catch clause was not already seen.
					newClauses.Add(catchClause);
				}
				else
				{
					// Repeated catch clause - drop the redundant copy.
					makeNewInstruction = true;
				}

				// If this is a catch-all then there is no point in keeping any following
				// clauses or marking the landingpad as having a cleanup.
				if (IsCatchAll(personality, typeInfo))
				{
					if (!isLastClause)
						makeNewInstruction = true;
					cleanupFlag = false;
					break;
				}
			}
			else
			{
				// A filter clause.  If any of the filter elements were already caught
				// then they can be dropped from the filter.  It is tempting to try to
				// exploit the filter further by saying that any typeinfo that does not
				// occur in the filter can't be caught later (and thus can be dropped).
				// However this would be wrong, since typeinfos can match without being
				// equal (for example if one represents a C++ class, and the other some
				// class derived from it).
				var filterClause = (Constant)li.GetOperand(i);
				var filterType = filterClause.mType;
				int numTypeInfos = (int)filterType.NumElements;

				// An empty filter catches everything, so there is no point in keeping any
				// following clauses or marking the landingpad as having a cleanup.  By
				// dealing with this case here the following code is made a bit simpler.
				if (numTypeInfos == 0)
				{
					newClauses.Add(filterClause);
					if (!isLastClause)
						makeNewInstruction = true;
					cleanupFlag = false;
					break;
				}

				bool makeNewFilter = false;
				// If true, make a new filter.
				let newFilterElts = scope List<Constant>();
				// New elements.
				if (filterClause is ConstantAggregateZero)
				{
					// Not an empty filter - it contains at least one null typeinfo.
					let typeInfo = Constant.NullValue(filterType.ElementType);
					// If this typeinfo is a catch-all then the filter can never match.
					if (IsCatchAll(personality, typeInfo))
					{
						// Throw the filter away.
						makeNewInstruction = true;
						continue;
					}

					// There is no point in having multiple copies of this typeinfo, so
					// discard all but the first copy if there is more than one.
					newFilterElts.Add(typeInfo);
					if (numTypeInfos > 1)
						makeNewFilter = true;
				}
				else
				{
					let filter = (ConstantAggregate)filterClause;
					let seenInFilter = scope HashSet<Value>();
					// For uniquing the elements.
					newFilterElts.Reserve(numTypeInfos);

					// Remove any filter elements that were already caught or that already
					// occurred in the filter.  While there, see if any of the elements are
					// catch-alls.  If so, the filter can be discarded.
					bool sawCatchAll = false;
					for (int j = 0; j != numTypeInfos; j++)
					{
						let elt = filter.GetOperand(j);
						let typeInfo = elt.StripPointerCasts();
						if (IsCatchAll(personality, typeInfo))
						{
							// This element is a catch-all.  Bail out, noting this fact.
							sawCatchAll = true;
							break;
						}

						// Even if we've seen a type in a catch clause, we don't want to
						// remove it from the filter.  An unexpected type handler may be
						// set up for a call site which throws an exception of the same
						// type caught.  In order for the exception thrown by the unexpected
						// handler to propagate correctly, the filter must be correctly
						// described for the call site.
						//
						// Example:
						//
						// void unexpected() { throw 1;}
						// void foo() throw (int) {
						//   std::set_unexpected(unexpected);
						//   try {
						//     throw 2.0;
						//   } catch (int i) {}
						// }
						// There is no point in having multiple copies of the same typeinfo in
						// a filter, so only add it if we didn't already.
						if (seenInFilter.Add(typeInfo))
							newFilterElts.Add((Constant)elt);
					}
					// A filter containing a catch-all cannot match anything by definition.
					if (sawCatchAll)
					{
						// Throw the filter away.
						makeNewInstruction = true;
						continue;
					}

					// If we dropped something from the filter, make a new one.
					if (newFilterElts.Count < numTypeInfos)
						makeNewFilter = true;
				}
				if (makeNewFilter)
				{
					filterType = filterType.ElementType.mContext.GetArray(filterType.ElementType, (uint64)newFilterElts.Count);
					filterClause = ConstantAggregate.Get(filterType, params newFilterElts);
					makeNewInstruction = true;
				}

				newClauses.Add(filterClause);

				// If the new filter is empty then it will catch everything so there is
				// no point in keeping any following clauses or marking the landingpad
				// as having a cleanup.  The case of the original filter being empty was
				// already handled above.
				if (makeNewFilter && (newFilterElts.Count == 0))
				{
					cleanupFlag = false;
					break;
				}
			}
		}

		// If several filters occur in a row then reorder them so that the shortest
		// filters come first (those with the smallest number of elements).  This is
		// advantageous because shorter filters are more likely to match, speeding up
		// unwinding, but mostly because it increases the effectiveness of the other
		// filter optimizations below.
		for (int i = 0, int e = newClauses.Count; (i + 1) < e; )
		{
			int j = 0;
			// Find the maximal 'j' s.t. the range [i, j) consists entirely of filters.
			for (j = i; j != e; j++)
			{
				if (!newClauses[j].mType.IsArray)
					break;
			}

			// Check whether the filters are already sorted by length.  We need to know
			// if sorting them is actually going to do anything so that we only make a
			// new landingpad instruction if it does.
			for (int k = i; (k + 1) < j; k++)
			{
				if (ShorterFilter(newClauses[k + 1], newClauses[k]))
				{
					// Not sorted, so sort the filters now.  Doing an unstable sort would be
					// correct too but reordering filters pointlessly might confuse users.
					for (int a = i + 1; a < j; a++)
					{
						for (int b = a; (b > i) && ShorterFilter(newClauses[b], newClauses[b - 1]); b--)
							Swap!(newClauses[b], newClauses[b - 1]);
					}
					makeNewInstruction = true;
					break;
				}
			}

			// Look for the next batch of filters.
			i = j + 1;
		}

		// If typeinfos matched if and only if equal, then the elements of a filter L
		// that occurs later than a filter F could be replaced by the intersection of
		// the elements of F and L.  In reality two typeinfos can match without being
		// equal (for example if one represents a C++ class, and the other some class
		// derived from it) so it would be wrong to perform this transform in general.
		// However the transform is correct and useful if F is a subset of L.  In that
		// case L can be replaced by F, and thus removed altogether since repeating a
		// filter is pointless.  So here we look at all pairs of filters F and L where
		// L follows F in the list of clauses, and remove L if every element of F is
		// an element of L.  This can occur when inlining C++ functions with exception
		// specifications.
		for (int i = 0; (i + 1) < newClauses.Count; i++)
		{
			// Examine each filter in turn.
			let filter = newClauses[i];
			let fTy = filter.mType.AsArray;
			if (fTy == null)
			{
				// Not a filter - skip it.
				continue;
			}
			int fElts = (int)fTy.NumElements;
			// Examine each filter following this one.  Doing this backwards means that
			// we don't have to worry about filters disappearing under us when removed.
			for (int j = newClauses.Count - 1; j != i; j--)
			{
				let lFilter = newClauses[j];
				let lTy = lFilter.mType.AsArray;
				if (lTy == null)
				{
					// Not a filter - skip it.
					continue;
				}
				// If Filter is a subset of LFilter, i.e. every element of Filter is also
				// an element of LFilter, then discard LFilter.
				// If Filter is empty then it is a subset of LFilter.
				if (fElts == 0)
				{
					// Discard LFilter.
					newClauses.RemoveAt(j);
					makeNewInstruction = true;
					// Move on to the next filter.
					continue;
				}
				int lElts = (int)lTy.NumElements;
				// If Filter is longer than LFilter then it cannot be a subset of it.
				if (fElts > lElts)
				{
					// Move on to the next filter.
					continue;
				}
				// At this point we know that LFilter has at least one element.
				if (lFilter is ConstantAggregateZero)
				{
					// LFilter only contains zeros.
					// Filter is a subset of LFilter iff Filter contains only zeros (as we
					// already know that Filter is not longer than LFilter).
					if (filter is ConstantAggregateZero)
					{
						// Discard LFilter.
						newClauses.RemoveAt(j);
						makeNewInstruction = true;
					}
					// Move on to the next filter.
					continue;
				}
				let lArray = (ConstantAggregate)lFilter;
				if (filter is ConstantAggregateZero)
				{
					// Filter only contains zeros.
					// Since Filter is non-empty and contains only zeros, it is a subset of
					// LFilter iff LFilter contains a zero.
					for (int l = 0; l != lElts; l++)
					{
						if (((Constant)lArray.GetOperand(l)).IsNullValue)
						{
							// LFilter contains a zero - discard it.
							newClauses.RemoveAt(j);
							makeNewInstruction = true;
							break;
						}
					}
					// Move on to the next filter.
					continue;
				}
				// At this point we know that both filters are ConstantArrays.  Loop over
				// operands to see whether every element of Filter is also an element of
				// LFilter.  Since filters tend to be short this is probably faster than
				// using a method that scales nicely.
				let fArray = (ConstantAggregate)filter;
				bool allFound = true;
				for (int f = 0; f != fElts; f++)
				{
					let fTypeInfo = fArray.GetOperand(f).StripPointerCasts();
					allFound = false;
					for (int l = 0; l != lElts; l++)
					{
						let lTypeInfo = lArray.GetOperand(l).StripPointerCasts();
						if (lTypeInfo == fTypeInfo)
						{
							allFound = true;
							break;
						}
					}
					if (!allFound)
						break;
				}
				if (allFound)
				{
					// Discard LFilter.
					newClauses.RemoveAt(j);
					makeNewInstruction = true;
				}
				// Move on to the next filter.
			}
		}

		// If we changed any of the clauses, replace the old landingpad instruction
		// with a new one.
		if (makeNewInstruction)
		{
			let nli = new LandingPadInst(li.mType);
			for (let c in newClauses)
				nli.AddOperand(c);
			// A landing pad with no clauses must have the cleanup flag set.  It is
			// theoretically possible, though highly unlikely, that we eliminated all
			// clauses.  If so, force the cleanup flag to true.
			if (newClauses.IsEmpty)
				cleanupFlag = true;
			nli.mCleanup = cleanupFlag;
			return nli;
		}

		// Even if none of the clauses changed, we may nonetheless have understood
		// that the cleanup flag is pointless.  Clear it if so.
		if (li.mCleanup != cleanupFlag)
		{
			li.mCleanup = cleanupFlag;
			return li;
		}

		return null;
	}

	public Value PushFreezeToPreventPoisonFromPropagating(Instruction origFI)
	{
		// Try to push freeze through instructions that propagate but don't produce
		// poison as far as possible.  If an operand of freeze follows three
		// conditions 1) one-use, 2) does not produce poison, and 3) has all but one
		// guaranteed-non-poison operands then push the freeze through to the one
		// operand that is not guaranteed non-poison.  The actual transform is as
		// follows.
		//   Op1 = ...                        ; Op1 can be posion
		//   Op0 = Inst(Op1, NonPoisonOps...) ; Op0 has only one use and only have
		//                                    ; single guaranteed-non-poison operands
		//   ... = Freeze(Op0)
		// =>
		//   Op1 = ...
		//   Op1.fr = Freeze(Op1)
		//   ... = Inst(Op1.fr, NonPoisonOps...)
		let origOp = origFI.GetOperand(0);
		let origOpInst = origOp as Instruction;

		// While we could change the other users of OrigOp to use freeze(OrigOp), that
		// potentially reduces their optimization potential, so let's only do this iff
		// the OrigOp is only used by the freeze.
		if ((origOpInst == null) || !origOpInst.HasOneUse || (origOp is PHINode))
			return null;

		// We can't push the freeze through an instruction which can itself create
		// poison.  If the only source of new poison is flags, we can simply
		// strip them (since we know the only use is the freeze and nothing can
		// benefit from them.)
		if (CanCreateUndefOrPoison((User)origOp, false))
			return null;

		// If operand is guaranteed not to be poison, there is no need to add freeze
		// to the operand. So we first find the operand that is not guaranteed to be
		// poison.
		Value maybePoisonOperand = null;
		for (let v in origOpInst.Operands)
		{
			if ((v is MetadataAsValue) || IsGuaranteedNotToBeUndefOrPoison(v) || ((maybePoisonOperand != null) && (maybePoisonOperand == v)))
			{
				// Treat identical operands as a single operand.
				continue;
			}
			if (maybePoisonOperand == null)
				maybePoisonOperand = v;
			else
				return null;
		}

		origOpInst.DropPoisonGeneratingAnnotations();

		// If all operands are guaranteed to be non-poison, we can drop freeze.
		if (maybePoisonOperand == null)
			return origOp;

		mBuilder.SetInsertPoint(origOpInst);
		let frozenMaybePoisonOperand = mBuilder.CreateFreeze(maybePoisonOperand, scope $"{maybePoisonOperand.Name}.fr");

		origOpInst.ReplaceUsesOfWith(maybePoisonOperand, frozenMaybePoisonOperand);
		return origOp;
	}

	public Instruction FoldFreezeIntoRecurrence(Instruction fi, PHINode pn)
	{
		// Detect whether this is a recurrence with a start value and some number of
		// backedge values. We'll check whether we can push the freeze through the
		// backedge values (possibly dropping poison flags along the way) until we
		// reach the phi again. In that case, we can move the freeze to the start
		// value.
		Use* startU = null;
		let worklist = scope List<Value>();
		for (var u in pn.IncomingUses)
		{
			if (mTree.Dominates(pn.mParent, pn.GetIncomingBlock(u)))
			{
				// Add backedge value to worklist.
				worklist.Add(u.mValue);
				continue;
			}

			// Don't bother handling multiple start values.
			if (startU != null)
				return null;
			startU = u;
		}

		if ((startU == null) || worklist.IsEmpty)
			return null;

		// Not a recurrence.
		let startV = startU.mValue;
		let startBB = pn.GetIncomingBlock(startU);
		bool startNeedsFreeze = !IsGuaranteedNotToBeUndefOrPoison(startV);
		// We can't insert freeze if the start value is the result of the
		// terminator (e.g. an invoke).
		if (startNeedsFreeze && (startBB.Terminator == startV))
			return null;

		let visited = scope HashSet<Value>();
		let dropFlags = scope List<Instruction>();
		while (!worklist.IsEmpty)
		{
			let v = worklist.PopBack();
			if (!visited.Add(v))
				continue;

			if (visited.Count > 32)
				return null;

			// Limit the total number of values we inspect.
			// Assume that PN is non-poison, because it will be after the transform.
			if ((v == pn) || IsGuaranteedNotToBeUndefOrPoison(v))
				continue;

			let inst = v as Instruction;
			if ((inst == null) || CanCreateUndefOrPoison((User)inst, false))
				return null;

			dropFlags.Add(inst);
			if (let phi = inst as PHINode)
				worklist.AddRange(phi.IncomingValues);
			else
				worklist.AddRange(inst.Operands);
		}

		for (let inst in dropFlags)
			inst.DropPoisonGeneratingAnnotations();

		if (startNeedsFreeze)
		{
			mBuilder.SetInsertPoint(startBB.Terminator);
			let frozenStartV = mBuilder.CreateFreeze(startV, scope $"{startV.Name}.fr");
			ReplaceUse(startU, frozenStartV);
		}
		return ReplaceInstUsesWith(fi, pn);
	}

	public bool FreezeOtherUses(Instruction fi)
	{
		let op = fi.GetOperand(0);

		if ((op is Constant) || op.HasOneUse)
			return false;

		// Move the freeze directly after the definition of its operand, so that
		// it dominates the maximum number of uses. Note that it may not dominate
		// *all* uses if the operand is an invoke/callbr and the use is in a phi on
		// the normal/default destination. This is why the domination check in the
		// replacement below is still necessary.
		Instruction moveBefore;
		if (op is Argument)
		{
			moveBefore = fi.Func.mFirst.FirstNonPHI;
			while (moveBefore.IsDebugOrPseudoInst || (moveBefore as AllocaInst)?.IsStatic == true)
				moveBefore = moveBefore.mNext;
		}
		else
			moveBefore = ((Instruction)op).InsertionPointAfterDef.mInst;
		if (moveBefore == null)
			return false;

		bool changed = false;
		if (fi != moveBefore)
		{
			fi.MoveTo(moveBefore.mParent, moveBefore, false, false);
			changed = true;
		}

		op.ReplaceUsesWithIf(fi, scope [&] (u) =>
			{
				bool dominates = mTree.Dominates(fi, u);
				changed |= dominates;
				return dominates;
			});

		return changed;
	}

	public Instruction VisitFreeze(Instruction inst)
	{
		let op0 = inst.GetOperand(0);

		if (let v = InstructionSimplify.SimplifyFreezeInst(op0, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		// freeze (phi const, x) --> phi const, (freeze x)
		if (let pn = op0 as PHINode)
		{
			if (let nv = FoldOpIntoPhi(inst, pn))
				return nv;
			if (let nv = FoldFreezeIntoRecurrence(inst, pn))
				return nv;
		}

		if (let ni = PushFreezeToPreventPoisonFromPropagating(inst))
			return ReplaceInstUsesWith(inst, ni);

		// If I is freeze(undef), check its uses and fold it to a fixed constant.
		// - or: pick -1
		// - select's condition: if the true value is constant, choose it by making
		//                       the condition true.
		// - phi: pick the common constant across operands
		// - default: pick 0
		//
		// Note that this transform is intentionally done here rather than
		// via an analysis in InstSimplify or at individual user sites. That is
		// because we must produce the same value for all uses of the freeze -
		// it's the reason "freeze" exists!
		//
		// TODO: This could use getBinopAbsorber() / getBinopIdentity() to avoid
		//       duplicating logic for binops at least.
		Value GetUndefReplacement(IRType ty)
		{
			Value PickCommonConstantFromPHI(PHINode pn)
			{
				// phi(freeze(undef), C, C). Choose C for freeze so the PHI can be
				// removed.
				Constant bestValue = null;
				for (let v in pn.IncomingValues)
				{
					if (Match(v, m_Freeze(m_Undef())))
						continue;

					let c = v as Constant;
					if (c == null)
						return null;

					if (!IsGuaranteedNotToBeUndefOrPoison(c))
						return null;

					if ((bestValue != null) && (bestValue != c))
						return null;

					bestValue = c;
				}
				return bestValue;
			}

			let nullValue = Constant.NullValue(ty);
			Value bestValue = null;
			for (let u in inst.Users)
			{
				Value v = nullValue;
				if (Match(u, m_Or(m_Value(), m_Value())))
					v = Constant.AllOnesValue(ty);
				else if (Match(u, m_Select(m_Specific(inst), m_Constant(), m_Value())))
					v = ConstantInt.True(ty);
				else if (Match(u, m_c_Select(m_Specific(inst), m_Value(ref v))))
				{
					if ((v == inst) || !IsGuaranteedNotToBeUndefOrPoison(v, mAssumptions, inst, mTree))
						v = nullValue;
				}
				else if (let phi = u as PHINode)
				{
					if (let maybeV = PickCommonConstantFromPHI(phi))
						v = maybeV;
				}

				if (bestValue == null)
					bestValue = v;
				else if (bestValue != v)
					bestValue = nullValue;
			}
			return bestValue;
		}

		if (Match(op0, m_Undef()))
		{
			// Don't fold freeze(undef/poison) if it's used as a vector operand in
			// a shuffle. This may improve codegen for shuffles that allow
			// unspecified inputs.
			if (IsUsedWithinShuffleVector(inst))
				return null;
			return ReplaceInstUsesWith(inst, GetUndefReplacement(inst.mType));
		}

		Constant GetFreezeVectorReplacement(Constant c)
		{
			let ty = c.mType;
			let vTy = ty.AsFixedVector;
			if (vTy == null)
				return null;
			int numElts = (int)vTy.NumElements;
			var bestValue = Constant.NullValue(vTy.ScalarType);
			for (int i = 0; i != numElts; i++)
			{
				let eltC = c.GetAggregateElement(i);
				if ((eltC != null) && !Match(eltC, m_Undef()))
				{
					bestValue = eltC;
					break;
				}
			}
			return Constant.ReplaceUndefsWith(c, bestValue);
		}

		Constant c = null;
		if (Match(op0, m_Constant(ref c)) && c.ContainsUndefOrPoisonElement && !c.ContainsConstantExpression)
		{
			if (let repl = GetFreezeVectorReplacement(c))
				return ReplaceInstUsesWith(inst, repl);
		}

		// Replace uses of Op with freeze(Op).
		if (FreezeOtherUses(inst))
			return inst;

		return null;
	}

	/// Try to move the specified instruction from its current block into the
	/// beginning of DestBlock, which can only happen if it's safe to move the
	/// instruction past all of the instructions between it and the end of its
	/// block.
	public bool TryToSinkInstruction(Instruction inst, BasicBlock destBlock)
	{
		let srcBlock = inst.mParent;

		// Cannot move control-flow-involving, volatile loads, vaarg, etc.
		if ((inst is PHINode) || inst.IsEHPad || inst.MayThrow || !inst.WillReturn || inst.IsTerminator)
			return false;

		// Do not sink static or dynamic alloca instructions. Static allocas must
		// remain in the entry block, and dynamic allocas must not be sunk in between
		// a stacksave / stackrestore pair, which would incorrectly shorten its
		// lifetime.
		if (inst is AllocaInst)
			return false;

		// Do not sink into catchswitch blocks.
		if (destBlock.Terminator is CatchSwitchInst)
			return false;

		// Do not sink convergent call instructions.
		if (let ci = AsCallInst(inst))
		{
			if (ci.IsConvergent)
				return false;
		}

		// Unless we can prove that the memory write isn't visibile except on the
		// path we're sinking to, we must bail.
		if (inst.MayWriteMemory)
		{
			if (!SoleWriteToDeadLocal(inst, mLibrary))
				return false;
		}

		// We can only sink load instructions if there is nothing between the load and
		// the end of block that could change the value.
		if (inst.MayReadMemory && !inst.HasMetadataOf((int)MDKind.InvariantLoad))
		{
			// We don't want to do any sophisticated alias analysis, so we only check
			// the instructions after I in I's parent block if we try to sink to its
			// successor block.
			if (destBlock.UniquePredecessor != inst.mParent)
				return false;
			for (var scan = inst.mNext; scan != null; scan = scan.mNext)
			{
				if (scan.MayWriteMemory)
					return false;
			}
		}

		let dropped = scope List<Use*>();
		for (let use in inst.Uses)
		{
			let user = use.mUser as CallBase;
			if ((user != null) && user.IsDroppable && (user.mParent != destBlock))
			{
				mWorklist.Add(user);
				dropped.Add(use);
			}
		}
		for (let use in dropped)
			((CallBase)use.mUser).DropUse(use);

		// FIXME: We could remove droppable uses that are not dominated by
		// the new position.
		let insertPos = destBlock.FirstInsertionPt;
		inst.MoveTo(destBlock, insertPos.mInst, false, insertPos.mAtHead);

		// Also sink all related debug uses from the source basic block. Otherwise we
		// get debug use before the def. Attempt to salvage debug uses first, to
		// maximise the range variables have location for. If we cannot salvage, then
		// mark the location undef: we know it was supposed to receive a new location
		// here, but that computation has been sunk.
		let records = scope List<DbgRecord>();
		DebugInfo.FindUsers(inst, records);
		if (!records.IsEmpty)
			SinkDbgRecords(inst, insertPos, srcBlock, destBlock, records);

		// PS: there are numerous flaws with this behaviour, not least that right now
		// assignments can be re-ordered past other assignments to the same variable
		// if they use different Values. Creating more undef assignements can never be
		// undone. And salvaging all users outside of this block can un-necessarily
		// alter the lifetime of the live-value that the variable refers to.
		// Some of these things can be resolved by tolerating debug use-before-defs in
		// LLVM-IR, however it depends on the instruction-referencing CodeGen backend
		// being used for more architectures.
		return true;
	}

	void SinkDbgRecords(Instruction inst, Instruction insertPos, BasicBlock srcBlock, BasicBlock destBlock, List<DbgRecord> records)
	{
		// For all debug values in the destination block, the sunk instruction
		// will still be available, so they do not need to be dropped.
		let toSalvage = scope List<DbgRecord>();
		// Those in the source block are going to be sunk, starting with the last one.
		let toSink = scope List<DbgRecord>();
		for (let record in records)
		{
			let block = record.mInst.mParent;
			if (block == destBlock)
				continue;
			toSalvage.Add(record);
			if (block != srcBlock)
				continue;
			// A partial order: records of the same instruction stay as they are.
			var position = toSink.Count;
			while ((position > 0) && toSink[position - 1].mInst.ComesBefore(record.mInst))
				position--;
			toSink.Insert(position, record);
		}

		let clones = scope List<DbgRecord>();
		let sunkVariables = scope HashSet<DebugVariable>();
		for (let record in toSink)
		{
			if (record.IsDeclare)
				continue;
			// If there are assignments to the same variable attached to the same
			// instruction, the last one counts.
			let variable = DebugVariable(record, true);
			if (!IsLastOfVariable(record, variable, toSink))
				continue;
			if (!sunkVariables.Add(variable) || record.IsAssign)
				continue;
			clones.Add(new DbgRecord(record.mKind, params record.mArgs));
		}

		// Perform salvaging without the clones, then sink the clones.
		if (clones.IsEmpty)
			return;
		Local.SalvageDebugInfo(inst, toSalvage);

		// The clones are in reverse order of original appearance, which inserting each at the head restores.
		for (let clone in clones)
			insertPos.AddDbgRecord(clone, true);
	}

	/// Of the records on the same instruction that are about the variable, this is the last. Only matters if several of them are sunk.
	static bool IsLastOfVariable(DbgRecord record, DebugVariable variable, List<DbgRecord> toSink)
	{
		int count = 0;
		for (let other in toSink)
		{
			if ((other.mInst == record.mInst) && (DebugVariable(other, true) == variable))
				count++;
		}
		if (count < 2)
			return true;
		let all = record.mInst.mDbgRecords;
		for (int i = all.Count - 1; i >= 0; i--)
		{
			if (!all[i].IsLabel && (DebugVariable(all[i], true) == variable))
				return all[i] == record;
		}
		return false;
	}

	// See if we can trivially sink this instruction to its user if we can
	// prove that the successor is not executed more frequently than our block.
	// Return the UserBlock if successful.
	BasicBlock GetOptionalSinkBlockForInst(Instruction inst)
	{
		let bb = inst.mParent;
		BasicBlock userParent = null;
		int numUsers = 0;

		for (let u in inst.Uses)
		{
			let user = u.mUser;
			let ii = user as CallBase;
			if ((ii != null) && ii.IsDroppable)
			{
				// Do not sink if there are dereferenceable assumes that would be
				// removed.
				if ((ii.IntrinsicID != .Assume) || (!ii.GetOperandBundle("dereferenceable").HasValue))
					continue;
			}

			if (numUsers > cMaxSinkNumUsers)
				return null;

			let userInst = (Instruction)user;
			// Special handling for Phi nodes - get the block the use occurs in.
			var userBB = userInst.mParent;
			if (let pn = userInst as PHINode)
				userBB = pn.GetIncomingBlock(u);
			// Bail out if we have uses in different blocks. We don't do any
			// sophisticated analysis (i.e finding NearestCommonDominator of these
			// use blocks).
			if ((userParent != null) && (userParent != userBB))
				return null;
			userParent = userBB;

			// Make sure these checks are done only once, naturally we do the checks
			// the first time we get the userparent, this will save compile time.
			if (numUsers == 0)
			{
				// Try sinking to another block. If that block is unreachable, then do
				// not bother. SimplifyCFG should handle it.
				if ((userParent == bb) || !mTree.IsReachable(userParent))
					return null;

				let term = userParent.Terminator;
				// See if the user is one of our successors that has only one
				// predecessor, so that we don't have to split the critical edge.
				// Another option where we can sink is a block that ends with a
				// terminator that does not pass control to other block (such as
				// return or unreachable or resume). In this case:
				//   - I dominates the User (by SSA form);
				//   - the User will be executed at most once.
				// So sinking I down to User is always profitable or neutral.
				if ((userParent.UniquePredecessor != bb) && (term.NumSuccessors != 0))
					return null;
			}

			numUsers++;
		}

		// No user or only has droppable users.
		if (userParent == null)
			return null;

		return userParent;
	}

	/// Run the combiner over the entire worklist until it is empty.
	///
	/// \returns true if the IR is changed.
	public bool Run()
	{
		while (!mWorklist.IsEmpty)
		{
			// Walk deferred instructions in reverse order, and push them to the
			// worklist, which means they'll end up popped from the worklist in-order.
			while (true)
			{
				let inst = mWorklist.PopDeferred();
				if (inst == null)
					break;
				// Check to see if we can DCE the instruction. We do this already here to
				// reduce the number of uses and thus allow other folds to trigger.
				// Note that eraseInstFromFunction() may push additional instructions on
				// the deferred worklist, so this will DCE whole instruction chains.
				if (Local.IsTriviallyDead(inst, mLibrary))
				{
					EraseInstFromFunction(inst);
					continue;
				}

				mWorklist.Push(inst);
			}

			let inst = mWorklist.RemoveOne();
			if (inst == null)
				continue;

			// skip null values.
			// Check to see if we can DCE the instruction.
			if (Local.IsTriviallyDead(inst, mLibrary))
			{
				EraseInstFromFunction(inst);
				continue;
			}

			if (let userParent = GetOptionalSinkBlockForInst(inst))
			{
				// Okay, the CFG is simple enough, try to sink this instruction.
				if (TryToSinkInstruction(inst, userParent))
				{
					mMadeIRChange = true;
					// We'll add uses of the sunk instruction below, but since
					// sinking can expose opportunities for it's *operands* add
					// them to the worklist
					for (let operand in inst.Operands)
					{
						if (let opI = operand as Instruction)
							mWorklist.Push(opI);
					}
				}
			}

			// Now that we have an instruction, try combining it to simplify it.
			mBuilder.SetInsertPoint(inst);
			mAnnotation = inst.GetMetadata((.)MDKind.Annotation);

			if (let result = Visit(inst))
			{
				// Should we replace the old instruction with a new one?
				if (result != inst)
				{
					// We copy the old instruction's DebugLoc to the new instruction, unless
					// InstCombine already assigned a DebugLoc to it, in which case we
					// should trust the more specifically selected DebugLoc.
					if (result.DebugLoc == null)
						result.DebugLoc = inst.DebugLoc;
					// We also copy annotation metadata to the new instruction.
					result.CopyMetadata(inst, .Annotation);
					// Everything uses the new instruction now.
					inst.ReplaceAllUsesWith(result);

					// Move the name to the new instruction first.
					result.TakeName(inst);

					// Insert the new instruction into the basic block...
					let instParent = inst.mParent;
					var insertPos = InsertPt(inst);

					// Are we replace a PHI with something that isn't a PHI, or vice versa?
					if ((result is PHINode) != (inst is PHINode))
					{
						// We need to fix up the insertion point.
						if (inst is PHINode)
						{
							// PHI -> Non-PHI
							insertPos = instParent.FirstInsertionPt;
						}
						else
						{
							// Non-PHI -> PHI
							insertPos = .(instParent.FirstNonPHI);
						}
					}

					InsertNamed(result, instParent, insertPos.mInst, insertPos.mAtHead);

					// Push the new instruction and any users onto the worklist.
					mWorklist.PushUsersToWorkList(result);
					mWorklist.Push(result);

					EraseInstFromFunction(inst);
				}
				else
				{
					// If the instruction was modified, it's possible that it is now dead.
					// if so, remove it.
					if (Local.IsTriviallyDead(inst, mLibrary))
						EraseInstFromFunction(inst);
					else
					{
						mWorklist.PushUsersToWorkList(inst);
						mWorklist.Push(inst);
					}
				}
				mMadeIRChange = true;
			}
		}

		mWorklist.Zap();
		return mMadeIRChange;
	}

	/// Marks the other edges as dead.
	void HandleOnlyLiveSuccessor(BasicBlock bb, BasicBlock liveSucc)
	{
		for (let succ in bb.GetSuccessors(.. scope .()))
		{
			if ((succ != liveSucc) && mDeadEdges.Add(BasicBlockEdge(bb, succ)))
			{
				for (let pn in succ.Phis)
				{
					for (var u in pn.IncomingUses)
					{
						if ((pn.GetIncomingBlock(u) == bb) && (!(u.mValue is PoisonValue)))
						{
							u.Set(PoisonValue.Get(pn.mType));
							mMadeIRChange = true;
						}
					}
				}
			}
		}
	}

	/// Populate the IC worklist from a function, by walking it in reverse
	/// post-order and adding all reachable code to the worklist.
	///
	/// This has a couple of tricks to make the code faster and more powerful.  In
	/// particular, we constant fold and DCE instructions as we go, to avoid adding
	/// them to the worklist (this significantly speeds up instcombine on code where
	/// many instructions are dead or constant).  Additionally, if we find a branch
	/// whose condition is a known constant, we only visit the reachable successors.
	public bool PrepareWorklist(IRFunction f)
	{
		bool madeIRChange = false;
		let liveBlocks = scope HashSet<BasicBlock>();
		let instrsForInstructionWorklist = scope List<Instruction>();
		let foldedConstants = scope Dictionary<Constant, Constant>();
		let seenAliasScopes = scope AliasScopeTracker();

		for (var bb in mOrder)
		{
			bool isDead = !bb.IsEntry;
			for (let pred in bb.GetPredecessors(.. scope .()))
				isDead &= mDeadEdges.Contains(BasicBlockEdge(pred, bb)) || mTree.Dominates(bb, pred);
			if (isDead)
			{
				HandleOnlyLiveSuccessor(bb, null);
				continue;
			}
			liveBlocks.Add(bb);

			var next = bb.mFirst;
			while (next != null)
			{
				let inst = next;
				next = inst.mNext;
				// ConstantProp instruction if trivially constant.
				if (inst.HasUses && ((inst.NumOperands == 0) || (inst.GetOperand(0) is Constant)))
				{
					if (let c = ConstantFolding.ConstantFoldInstruction(inst, mLayout, mLibrary))
					{
						inst.ReplaceAllUsesWith(c);
						if (Local.IsTriviallyDead(inst, mLibrary))
							inst.EraseFromParent();
						madeIRChange = true;
						continue;
					}
				}

				// See if we can constant fold its operands.
				for (int i < inst.NumOperands)
				{
					let c = inst.GetOperand(i) as Constant;
					if ((c == null) || (!(c is ConstantExpr) && !(c.mType.IsVector && (c is ConstantAggregate))))
						continue;

					if (!foldedConstants.TryGetValue(c, var foldRes))
					{
						foldRes = ConstantFolding.ConstantFoldConstant(c, mLayout, mLibrary);
						foldedConstants[c] = foldRes;
					}

					if (foldRes != c)
					{
						inst.SetOperand(i, foldRes);
						madeIRChange = true;
					}
				}

				// Skip processing debug and pseudo intrinsics in InstCombine. Processing
				// these call instructions consumes non-trivial amount of time and
				// provides no value for the optimization.
				if (!inst.IsDebugOrPseudoInst)
				{
					instrsForInstructionWorklist.Add(inst);
					seenAliasScopes.Analyse(inst);
				}
			}

			// If this is a branch or switch on a constant, mark only the single
			// live successor. Otherwise assume all successors are live.
			let ti = bb.Terminator;
			{
				let bi = AsBranchInst(ti);
				if ((bi != null) && bi.IsConditional)
				{
					if (bi.GetOperand(0) is UndefValue)
					{
						// Branch on undef is UB.
						HandleOnlyLiveSuccessor(bb, null);
						continue;
					}
					if (let cond = bi.GetOperand(0) as ConstantInt)
					{
						bool condVal = cond.ZExtValue != 0;
						HandleOnlyLiveSuccessor(bb, bi.GetSuccessor((!condVal) ? 1 : 0));
						continue;
					}
				}
				else if (let si = AsSwitchInst(ti))
				{
					if (si.GetOperand(0) is UndefValue)
					{
						// Switch on undef is UB.
						HandleOnlyLiveSuccessor(bb, null);
						continue;
					}
					if (let cond = si.GetOperand(0) as ConstantInt)
					{
						HandleOnlyLiveSuccessor(bb, GetSwitchDestination(si, cond));
						continue;
					}
				}
			}
		}

		// Remove instructions inside unreachable blocks. This prevents the
		// instcombine code from having to deal with some bad special cases, and
		// reduces use counts of instructions.
		for (let bb in f.Blocks)
		{
			if (liveBlocks.Contains(bb))
				continue;

			madeIRChange |= Local.RemoveAllNonTerminatorAndEHPadInstructions(bb) != 0;
		}

		// Once we've found all of the instructions to add to instcombine's worklist,
		// add them in reverse order.  This way instcombine will visit from the top
		// of the function down.  This jives well with the way that it adds all uses
		// of instructions to the worklist after doing a transformation, thus avoiding
		// some N^2 behavior in pathological cases.
		for (int i = instrsForInstructionWorklist.Count - 1; i >= 0; i--)
		{
			let inst = instrsForInstructionWorklist[i];
			// DCE instruction if trivially dead. As we iterate in reverse program
			// order here, we will clean up whole chains of dead instructions.
			if (Local.IsTriviallyDead(inst, mLibrary) || seenAliasScopes.IsNoAliasScopeDeclDead(inst))
			{
				Local.SalvageDebugInfo(inst);
				inst.EraseFromParent();
				madeIRChange = true;
				continue;
			}

			mWorklist.Push(inst);
		}

		return madeIRChange;
	}
}

/// Combines instructions to fewer or simpler ones, without changing the control flow.
class InstCombinePass : FunctionPass
{
	int mMaxIterations;
	bool mVerifyFixpoint;

	public this(int maxIterations, bool verifyFixpoint)
	{
		mMaxIterations = maxIterations;
		mVerifyFixpoint = verifyFixpoint;
	}

	/// The options are those between the brackets in a pipeline. Null when one is not known.
	public static Self Create(StringView options)
	{
		int maxIterations = 1;
		// The default when a pipeline names the pass.
		bool verifyFixpoint = true;
		for (let option in options.Split(';', .RemoveEmptyEntries))
		{
			switch (option)
			{
			case "verify-fixpoint": verifyFixpoint = true;
			case "no-verify-fixpoint": verifyFixpoint = false;
			default:
				if (!option.StartsWith("max-iterations=") || !(int.Parse(option.Substring("max-iterations=".Length)) case .Ok(out maxIterations)))
					return null;
			}
		}
		return new .(maxIterations, verifyFixpoint);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let runs = analyses.Get<LastRunTracking>(func);
		if ((analyses.GetOption("disable-last-run-tracking", 0) == 0) && !analyses.HasFlag("disable-last-run-tracking") && runs.ShouldSkip(typeof(InstCombinePass)))
			return .All();
		let changed = InstCombiner.CombineFunction(func, analyses.Get<AAResults>(func), analyses.Get<AssumptionCache>(func),
			analyses.Get<TargetLibraryInfo>(func), analyses.Get<DominatorTree>(func), mMaxIterations, mVerifyFixpoint);
		runs.Update(typeof(InstCombinePass), changed);
		return changed ? PreservedAnalyses.CFG().Preserve<LastRunTracking>() : .All();
	}
}
