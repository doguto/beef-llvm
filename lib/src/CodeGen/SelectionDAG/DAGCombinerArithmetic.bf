// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	/// Try to fold a pointer arithmetic node.
	/// This needs to be done separately from normal addition, because pointer
	/// addition is not commutative.
	SDValue VisitPTRADD(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let ptrVT = n0.Type;
		let intVT = n1.Type;
		SDLoc loc = n;
		// This is already ensured by an assert in SelectionDAG::getNode(). Several
		// combines here depend on this assumption.
		// fold (ptradd x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		// fold (ptradd 0, x) -> x
		if ((ptrVT == intVT) && SDPattern.IsNullConstant(n0))
			return n1;
		if ((n0.Opcode == ISD.PTRADD) && !ReassociationCanBreakAddressingModePattern(ISD.PTRADD, loc, n, n0, n1))
		{
			let x = n0[0];
			let y = n0[1];
			let z = n1;
			let n0OneUse = n0.HasOneUse;
			let yIsConstant = mDAG.IsConstantIntBuildVectorOrConstantInt(y);
			let zIsConstant = mDAG.IsConstantIntBuildVectorOrConstantInt(z);
			// (ptradd (ptradd x, y), z) -> (ptradd x, (add y, z)) if:
			//   * y is a constant and (ptradd x, y) has one use; or
			//   * y and z are both constants.
			if ((yIsConstant && n0OneUse) || (yIsConstant && zIsConstant))
			{
				// If both additions in the original were NUW, the new ones are as well.
				let flags = (n.mFlags & n0.mNode.mFlags) & SDNodeFlags.NoUnsignedWrap;
				let add = mDAG.GetNode(ISD.ADD, loc, intVT, SDValue[?](y, z), flags);
				AddToWorklist(add.mNode);
				// We can't set InBounds even if both original ptradds were InBounds and
				// NUW: SDAG usually represents pointers as integers, therefore, the
				// matched pattern behaves as if it had implicit casts:
				//   (ptradd inbounds (inttoptr (ptrtoint (ptradd inbounds x, y))), z)
				// The outer inbounds ptradd might therefore rely on a provenance that x
				// does not have.
				return mDAG.GetMemBasePlusOffset(x, add, loc, flags);
			}
		}
		// The following combines can turn in-bounds pointer arithmetic out of bounds.
		// That is problematic for settings like AArch64's CPA, which checks that
		// intermediate results of pointer arithmetic remain in bounds. The target
		// therefore needs to opt-in to enable them.
		if (!mTLI.CanTransformPtrArithOutOfBounds(mDAG.mMF.mSource, ptrVT))
			return default;
		if ((n0.Opcode == ISD.PTRADD) && (n1.mNode is ConstantSDNode))
		{
			// Fold (ptradd (ptradd GA, v), c) -> (ptradd (ptradd GA, c) v) with
			// global address GA and constant c, such that c can be folded into GA.
			// TODO: Support constant vector splats.
			var gaValue = n0[0];
			if (let ga = gaValue.mNode as GlobalAddressSDNode)
			{
				let tli = mDAG.mTLI;
				if (!mLegalOperations && tli.IsOffsetFoldingLegal(ga))
				{
					// If both additions in the original were NUW, reassociation preserves
					// that.
					let flags = (n.mFlags & n0.mNode.mFlags) & SDNodeFlags.NoUnsignedWrap;
					// We can't set InBounds even if both original ptradds were InBounds and
					// NUW: SDAG usually represents pointers as integers, therefore, the
					// matched pattern behaves as if it had implicit casts:
					//   (ptradd inbounds (inttoptr (ptrtoint (ptradd inbounds GA, v))), c)
					// The outer inbounds ptradd might therefore rely on a provenance that
					// GA does not have.
					let inner = mDAG.GetMemBasePlusOffset(gaValue, n1, loc, flags);
					AddToWorklist(inner.mNode);
					return mDAG.GetMemBasePlusOffset(inner, n0[1], loc, flags);
				}
			}
		}
		if ((n1.Opcode == ISD.ADD) && n1.HasOneUse)
		{
			// (ptradd x, (add y, z)) -> (ptradd (ptradd x, y), z) if z is a constant,
			//    y is not, and (add y, z) is used only once.
			// (ptradd x, (add y, z)) -> (ptradd (ptradd x, z), y) if y is a constant,
			//    z is not, and (add y, z) is used only once.
			// The goal is to move constant offsets to the outermost ptradd, to create
			// more opportunities to fold offsets into memory instructions.
			// Together with the another combine above, this also implements
			//   (ptradd (ptradd x, y), z) -> (ptradd (ptradd x, z), y)).
			let x = n0;
			var y = n1[0];
			var z = n1[1];
			let yIsConstant = mDAG.IsConstantIntBuildVectorOrConstantInt(y);
			let zIsConstant = mDAG.IsConstantIntBuildVectorOrConstantInt(z);
			// If both additions in the original were NUW, reassociation preserves that.
			let commonFlags = n.mFlags & n1.mNode.mFlags;
			var reassocFlags = commonFlags & SDNodeFlags.NoUnsignedWrap;
			if (commonFlags.Has(.NoUnsignedWrap))
			{
				// If both operations are NUW and the PTRADD is inbounds, the offests are
				// both non-negative, so the reassociated PTRADDs are also inbounds.
				reassocFlags |= (n.mFlags & SDNodeFlags.InBounds);
			}
			if (zIsConstant != yIsConstant)
			{
				if (yIsConstant)
					Swap!(y, z);
				let inner = mDAG.GetMemBasePlusOffset(x, y, loc, reassocFlags);
				AddToWorklist(inner.mNode);
				return mDAG.GetMemBasePlusOffset(inner, z, loc, reassocFlags);
			}
		}
		// Transform (ptradd a, b) -> (or disjoint a, b) if it is equivalent and if
		// that transformation can't block an offset folding at any use of the ptradd.
		// This should be done late, after legalization, so that it doesn't block
		// other ptradd combines that could enable more offset folding.
		if (mLegalOperations && mDAG.HaveNoCommonBitsSet(n0, n1))
		{
			let transformCannotBreakAddrMode = Algorithms.NoneOf(n.Users, scope (user) => CanFoldInAddressingMode(n, user, mDAG, mTLI));
			if (transformCannotBreakAddrMode)
				return mDAG.GetNode(ISD.OR, loc, ptrVT, n0, n1, SDNodeFlags.Disjoint);
		}
		return default;
	}

	/// Try to fold a 'not' shifted sign-bit with add/sub with constant operand into
	/// a shift and add with a different constant.
	SDValue FoldAddSubOfSignBit(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		// We need a constant operand for the add/sub, and the other operand is a
		// logical shift right: add (srl), C or sub C, (srl).
		let isAdd = n.mOpcode == ISD.ADD;
		let constantOp = isAdd ? n[1] : n[0];
		let shiftOp = isAdd ? n[0] : n[1];
		if (!dag.IsConstantIntBuildVectorOrConstantInt(constantOp) || (shiftOp.Opcode != ISD.SRL))
			return default;
		// The shift must be of a 'not' value.
		let not = shiftOp[0];
		if (!not.HasOneUse || !SDPattern.IsBitwiseNot(not))
			return default;
		// The shift must be moving the sign bit to the least-significant-bit.
		let type = shiftOp.Type;
		let shAmt = shiftOp[1];
		let shAmtC = SDPattern.IsConstOrConstSplat(shAmt);
		if ((shAmtC == null) || (shAmtC.APIntValue != (uint64)(type.ScalarBits - 1)))
			return default;
		// Eliminate the 'not' by adjusting the shift and add/sub constant:
		// add (srl (not X), 31), C --> add (sra X, 31), (C + 1)
		// sub C, (srl (not X), 31) --> add (srl X, 31), (C - 1)
		let newC = dag.FoldConstantArithmetic(isAdd ? ISD.ADD : ISD.SUB, loc, type, SDValue[?](constantOp, dag.GetConstant(1, loc, type)));
		if (newC.IsValid)
		{
			let newShift = dag.GetNode(isAdd ? ISD.SRA : ISD.SRL, loc, type, not[0], shAmt);
			return dag.GetNode(ISD.ADD, loc, type, newShift, newC);
		}
		return default;
	}

	bool AreBitwiseNotOfEachother(SDValue op0, SDValue op1) => (SDPattern.IsBitwiseNot(op0) && (op0[0] == op1)) || (SDPattern.IsBitwiseNot(op1) &&
		(op1[0] == op0));

	/// Try to fold a node that behaves like an ADD (note that N isn't necessarily
	/// an ISD::ADD here, it could for example be an ISD::OR if we know that there
	/// are no common bits set in the operands).
	SDValue VisitADDLike(SDNode n)
	{
		let n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		SDLoc loc = n;
		// fold (add x, undef) -> undef
		if (n0.IsUndef)
			return n0;
		if (n1.IsUndef)
			return n1;
		// fold (add c1, c2) -> c1+c2
		let c = mDAG.FoldConstantArithmetic(ISD.ADD, loc, type, scope SDValue[](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(ISD.ADD, loc, type, n1, n0);
		if (AreBitwiseNotOfEachother(n0, n1))
			return mDAG.GetConstant(APInt.AllOnes(type.ScalarBits), loc, type);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (add x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
		}
		// fold (add x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		if (n0.Opcode == ISD.SUB)
		{
			let n00 = n0[0];
			let n01 = n0[1];
			// fold ((A-c1)+c2) -> (A+(c2-c1))
			let sub = mDAG.FoldConstantArithmetic(ISD.SUB, loc, type, SDValue[?](n1, n01));
			if (sub.IsValid)
				return mDAG.GetNode(ISD.ADD, loc, type, n0[0], sub);
			// fold ((c1-A)+c2) -> (c1+c2)-A
			let add = mDAG.FoldConstantArithmetic(ISD.ADD, loc, type, SDValue[?](n1, n00));
			if (add.IsValid)
				return mDAG.GetNode(ISD.SUB, loc, type, add, n0[1]);
		}
		// add (sext i1 X), 1 -> zext (not i1 X)
		// We don't transform this pattern:
		//   add (zext i1 X), -1 -> sext (not i1 X)
		// because most (?) targets generate better code for the zext form.
		if ((n0.Opcode == ISD.SIGN_EXTEND) && n0.HasOneUse && SDPattern.IsOneOrOneSplat(n1))
		{
			let x = n0[0];
			if ((!mLegalOperations || (mTLI.IsOperationLegal(ISD.XOR, x.Type) && mTLI.IsOperationLegal(ISD.ZERO_EXTEND, type))) && (x.ScalarBits == 1))
			{
				let not = mDAG.GetNot(loc, x, x.Type);
				return mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, not);
			}
		}
		// Fold (add (or x, c0), c1) -> (add x, (c0 + c1))
		// iff (or x, c0) is equivalent to (add x, c0).
		// Fold (add (xor x, c0), c1) -> (add x, (c0 + c1))
		// iff (xor x, c0) is equivalent to (add x, c0).
		if (mDAG.IsADDLike(n0))
		{
			let n01 = n0[1];
			let add = mDAG.FoldConstantArithmetic(ISD.ADD, loc, type, SDValue[?](n1, n01));
			if (add.IsValid)
				return mDAG.GetNode(ISD.ADD, loc, type, n0[0], add);
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// reassociate add
		if (!ReassociationCanBreakAddressingModePattern(ISD.ADD, loc, n, n0, n1))
		{
			let radd = ReassociateOps(ISD.ADD, loc, n0, n1, n.mFlags);
			if (radd.IsValid)
				return radd;
			// Reassociate (add (or x, c), y) -> (add add(x, y), c)) if (or x, c) is
			// equivalent to (add x, c).
			// Reassociate (add (xor x, c), y) -> (add add(x, y), c)) if (xor x, c) is
			// equivalent to (add x, c).
			// Do this optimization only when adding c does not introduce instructions
			// for adding carries.
			SDValue ReassociateAddOr(SDValue n0, SDValue n1)
			{
				if (mDAG.IsADDLike(n0) && n0.HasOneUse && IsConstantOrConstantVector(n0[1], true))
				{
					// If N0's type does not split or is a sign mask, it does not introduce
					// add carry.
					let tyActn = mTLI.GetTypeAction(n0.Type);
					let noAddCarry = (tyActn == .Legal) || (tyActn == .PromoteInteger) || SDPattern.IsMinSignedConstant(n0[1]);
					if (noAddCarry)
						return mDAG.GetNode(ISD.ADD, loc, type, mDAG.GetNode(ISD.ADD, loc, type, n1, n0[0]), n0[1]);
				}
				return default;
			}
			let add = ReassociateAddOr(n0, n1);
			if (add.IsValid)
				return add;
			let add = ReassociateAddOr(n1, n0);
			if (add.IsValid)
				return add;
			// Fold add(vecreduce(x), vecreduce(y)) -> vecreduce(add(x, y))
			let sd = ReassociateReduction(ISD.VECREDUCE_ADD, ISD.ADD, loc, type, n0, n1);
			if (sd.IsValid)
				return sd;
		}
		SDValue a = default;
		SDValue b = default;
		SDValue c = default;
		SDValue d = default;
		// fold ((0-A) + B) -> B-A
		if (SDMatch(n0, m_Neg(m_Value(ref a))))
			return mDAG.GetNode(ISD.SUB, loc, type, n1, a);
		// fold (A + (0-B)) -> A-B
		if (SDMatch(n1, m_Neg(m_Value(ref b))))
			return mDAG.GetNode(ISD.SUB, loc, type, n0, b);
		// fold (A+(B-A)) -> B
		if (SDMatch(n1, m_Sub(m_Value(ref b), m_Specific(n0))))
			return b;
		// fold ((B-A)+A) -> B
		if (SDMatch(n0, m_Sub(m_Value(ref b), m_Specific(n1))))
			return b;
		// fold ((A-B)+(C-A)) -> (C-B)
		if (SDMatch(n0, m_Sub(m_Value(ref a), m_Value(ref b))) && SDMatch(n1, m_Sub(m_Value(ref c), m_Specific(a))))
			return mDAG.GetNode(ISD.SUB, loc, type, c, b);
		// fold ((A-B)+(B-C)) -> (A-C)
		if (SDMatch(n0, m_Sub(m_Value(ref a), m_Value(ref b))) && SDMatch(n1, m_Sub(m_Specific(b), m_Value(ref c))))
			return mDAG.GetNode(ISD.SUB, loc, type, a, c);
		// fold (A+(B-(A+C))) to (B-C)
		// fold (A+(B-(C+A))) to (B-C)
		if (SDMatch(n1, m_Sub(m_Value(ref b), m_Add(m_Specific(n0), m_Value(ref c)))))
			return mDAG.GetNode(ISD.SUB, loc, type, b, c);
		// fold (A+((B-A)+or-C)) to (B+or-C)
		if (SDMatch(n1, m_AnyOf(m_Add(m_Sub(m_Value(ref b), m_Specific(n0)), m_Value(ref c)), m_Sub(m_Sub(m_Value(ref b), m_Specific(n0)), m_Value(ref c)))))
			return mDAG.GetNode(n1.Opcode, loc, type, b, c);
		// fold (A-B)+(C-D) to (A+C)-(B+D) when A or C is constant
		if (SDMatch(n0, m_OneUse(m_Sub(m_Value(ref a), m_Value(ref b)))) && SDMatch(n1, m_OneUse(m_Sub(m_Value(ref c), m_Value(ref d)))) &&
			(IsConstantOrConstantVector(a) || IsConstantOrConstantVector(c)))
			return mDAG.GetNode(ISD.SUB, loc, type, mDAG.GetNode(ISD.ADD, n0, type, a, c), mDAG.GetNode(ISD.ADD, n1, type, b, d));
		// fold (add (umax X, C), -C) --> (usubsat X, C)
		if ((n0.Opcode == ISD.UMAX) && HasOperation(ISD.USUBSAT, type))
		{
			bool MatchUSUBSAT(ConstantSDNode max, ConstantSDNode op) => ((max == null) && (op == null)) || ((max != null) && (op != null) &&
				(max.APIntValue == -op.APIntValue));
			if (SDPattern.MatchBinaryPredicate(n0[1], n1, scope => MatchUSUBSAT, true))
				return mDAG.GetNode(ISD.USUBSAT, loc, type, n0[0], n0[1]);
		}
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		if (SDPattern.IsOneOrOneSplat(n1))
		{
			// fold (add (xor a, -1), 1) -> (sub 0, a)
			if (SDPattern.IsBitwiseNot(n0))
				return mDAG.GetNode(ISD.SUB, loc, type, mDAG.GetConstant(0, loc, type), n0[0]);
			// fold (add (add (xor a, -1), b), 1) -> (sub b, a)
			if (n0.Opcode == ISD.ADD)
			{
				SDValue a = default;
				SDValue xor = default;
				if (SDPattern.IsBitwiseNot(n0[0]))
				{
					a = n0[1];
					xor = n0[0];
				}
				else if (SDPattern.IsBitwiseNot(n0[1]))
				{
					a = n0[0];
					xor = n0[1];
				}
				if (xor.IsValid)
					return mDAG.GetNode(ISD.SUB, loc, type, a, xor[0]);
			}
			// Look for:
			//   add (add x, y), 1
			// And if the target does not like this form then turn into:
			//   sub y, (xor x, -1)
			if (!mTLI.PreferIncOfAddToSubOfNot(type) && (n0.Opcode == ISD.ADD) && n0.HasOneUse &&
				((mLevel >= CombineLevel.AfterLegalizeDAG) || (!n.mFlags.Has(.NoUnsignedWrap) && !n.mFlags.Has(.NoSignedWrap))))
			{
				let not = mDAG.GetNot(loc, n0[0], type);
				return mDAG.GetNode(ISD.SUB, loc, type, n0[1], not);
			}
		}
		// (x - y) + -1  ->  add (xor y, -1), x
		if ((n0.Opcode == ISD.SUB) && n0.HasOneUse && SDPattern.IsAllOnesOrAllOnesSplat(n1, true))
		{
			let not = mDAG.GetNot(loc, n0[1], type);
			return mDAG.GetNode(ISD.ADD, loc, type, not, n0[0]);
		}
		// Fold add(mul(add(A, CA), CM), CB) -> add(mul(A, CM), CM*CA+CB).
		// This can help if the inner add has multiple uses.
		APInt cm = default;
		APInt ca = default;
		if (let cb = n1.mNode as ConstantSDNode)
		{
			if (type.ScalarBits <= 64)
			{
				if (SDMatch(n0, m_OneUse(m_Mul(m_Add(m_Value(ref a), m_ConstInt(ref ca)), m_ConstInt(ref cm)))) &&
					mTLI.IsLegalAddImmediate((ca * cm + cb.APIntValue).SExtValue))
				{
					SDNodeFlags flags = default;
					// If all the inputs are nuw, the outputs can be nuw. If all the input
					// are _also_ nsw the outputs can be too.
					if (n.mFlags.Has(.NoUnsignedWrap) && n0.mNode.mFlags.Has(.NoUnsignedWrap) && n0[0].mNode.mFlags.Has(.NoUnsignedWrap))
					{
						flags |= SDNodeFlags.NoUnsignedWrap;
						if (n.mFlags.Has(.NoSignedWrap) && n0.mNode.mFlags.Has(.NoSignedWrap) && n0[0].mNode.mFlags.Has(.NoSignedWrap))
							flags |= SDNodeFlags.NoSignedWrap;
					}
					let mul = mDAG.GetNode(ISD.MUL, n1, type, a, mDAG.GetConstant(cm, loc, type), flags);
					return mDAG.GetNode(ISD.ADD, loc, type, mul, mDAG.GetConstant(ca * cm + cb.APIntValue, loc, type), flags);
				}
				// Also look in case there is an intermediate add.
				if (SDMatch(n0, m_OneUse(m_Add(m_OneUse(m_Mul(m_Add(m_Value(ref a), m_ConstInt(ref ca)), m_ConstInt(ref cm))), m_Value(ref b)))) &&
					mTLI.IsLegalAddImmediate((ca * cm + cb.APIntValue).SExtValue))
				{
					SDNodeFlags flags = default;
					// If all the inputs are nuw, the outputs can be nuw. If all the input
					// are _also_ nsw the outputs can be too.
					let oMul = (n0[0] == b) ? n0[1] : n0[0];
					if (n.mFlags.Has(.NoUnsignedWrap) && n0.mNode.mFlags.Has(.NoUnsignedWrap) && oMul.mNode.mFlags.Has(.NoUnsignedWrap) &&
						oMul[0].mNode.mFlags.Has(.NoUnsignedWrap))
					{
						flags |= SDNodeFlags.NoUnsignedWrap;
						if (n.mFlags.Has(.NoSignedWrap) && n0.mNode.mFlags.Has(.NoSignedWrap) && oMul.mNode.mFlags.Has(.NoSignedWrap) &&
							oMul[0].mNode.mFlags.Has(.NoSignedWrap))
							flags |= SDNodeFlags.NoSignedWrap;
					}
					let mul = mDAG.GetNode(ISD.MUL, n1, type, a, mDAG.GetConstant(cm, loc, type), flags);
					let add = mDAG.GetNode(ISD.ADD, n1, type, mul, b, flags);
					return mDAG.GetNode(ISD.ADD, loc, type, add, mDAG.GetConstant(ca * cm + cb.APIntValue, loc, type), flags);
				}
			}
		}
		let combined = VisitADDLikeCommutative(n0, n1, n);
		if (combined.IsValid)
			return combined;
		let combined = VisitADDLikeCommutative(n1, n0, n);
		if (combined.IsValid)
			return combined;
		return default;
	}

	/// Attempt to form avgfloor(A, B) from (A & B) + ((A ^ B) >> 1)
	/// Attempt to form avgfloor(A, B) from ((A >> 1) + (B >> 1)) + (A & B & 1)
	SDValue FoldAddToAvg(SDNode n, SDLoc loc)
	{
		let n0 = n[0];
		let type = n0.Type;
		SDValue a = default;
		SDValue b = default;
		if ((!mLegalOperations || HasOperation(ISD.AVGFLOORU, type)) &&
			(SDMatch(n, m_Add(m_And(m_Value(ref a), m_Value(ref b)), m_Srl(m_Xor(m_Deferred(ref a), m_Deferred(ref b)), m_One()))) ||
			SDMatch(n, m_ReassociatableAdd(m_ReassociatableAnd(m_Value(ref a), m_Value(ref b), m_One()), m_Srl(m_Deferred(ref a), m_One()),
			m_Srl(m_Deferred(ref b), m_One())))))
			return mDAG.GetNode(ISD.AVGFLOORU, loc, type, a, b);
		if ((!mLegalOperations || HasOperation(ISD.AVGFLOORS, type)) &&
			(SDMatch(n, m_Add(m_And(m_Value(ref a), m_Value(ref b)), m_Sra(m_Xor(m_Deferred(ref a), m_Deferred(ref b)), m_One()))) ||
			SDMatch(n, m_ReassociatableAdd(m_ReassociatableAnd(m_Value(ref a), m_Value(ref b), m_One()), m_Sra(m_Deferred(ref a), m_One()),
			m_Sra(m_Deferred(ref b), m_One())))))
			return mDAG.GetNode(ISD.AVGFLOORS, loc, type, a, b);
		return default;
	}

	SDValue VisitADD(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		SDLoc loc = n;
		let combined = VisitADDLike(n);
		if (combined.IsValid)
			return combined;
		let v = FoldAddSubBoolOfMaskedVal(n, loc, mDAG);
		if (v.IsValid)
			return v;
		let v = FoldAddSubOfSignBit(n, loc, mDAG);
		if (v.IsValid)
			return v;
		let v = MatchRotate(n0, n1, n, true);
		if (v.IsValid)
			return v;
		// Try to match AVGFLOOR fixedwidth pattern
		let v = FoldAddToAvg(n, loc);
		if (v.IsValid)
			return v;
		// fold (a+b) -> (a|b) iff a and b share no bits.
		if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.OR, type)) && mDAG.HaveNoCommonBitsSet(n0, n1))
			return mDAG.GetNode(ISD.OR, loc, type, n0, n1, SDNodeFlags.Disjoint);
		// Fold (add (vscale * C0), (vscale * C1)) to (vscale * (C0 + C1)).
		if ((n0.Opcode == ISD.VSCALE) && (n1.Opcode == ISD.VSCALE))
		{
			let c0 = n0.mNode.GetConstantOperandAPInt(0);
			let c1 = n1.mNode.GetConstantOperandAPInt(0);
			return mDAG.GetVScale(loc, type, c0 + c1);
		}
		// fold a+vscale(c1)+vscale(c2) -> a+vscale(c1+c2)
		if ((n0.Opcode == ISD.ADD) && (n0[1].Opcode == ISD.VSCALE) && (n1.Opcode == ISD.VSCALE))
		{
			let vs0 = n0[1].mNode.GetConstantOperandAPInt(0);
			let vs1 = n1.mNode.GetConstantOperandAPInt(0);
			let vs = mDAG.GetVScale(loc, type, vs0 + vs1);
			return mDAG.GetNode(ISD.ADD, loc, type, n0[0], vs);
		}
		// Fold (add step_vector(c1), step_vector(c2)  to step_vector(c1+c2))
		if ((n0.Opcode == ISD.STEP_VECTOR) && (n1.Opcode == ISD.STEP_VECTOR))
		{
			let c0 = n0.mNode.GetConstantOperandAPInt(0);
			let c1 = n1.mNode.GetConstantOperandAPInt(0);
			let newStep = c0 + c1;
			return mDAG.GetStepVector(loc, type, newStep);
		}
		// Fold a + step_vector(c1) + step_vector(c2) to a + step_vector(c1+c2)
		if ((n0.Opcode == ISD.ADD) && (n0[1].Opcode == ISD.STEP_VECTOR) && (n1.Opcode == ISD.STEP_VECTOR))
		{
			let sv0 = n0[1].mNode.GetConstantOperandAPInt(0);
			let sv1 = n1.mNode.GetConstantOperandAPInt(0);
			let newStep = sv0 + sv1;
			let sv = mDAG.GetStepVector(loc, type, newStep);
			return mDAG.GetNode(ISD.ADD, loc, type, n0[0], sv);
		}
		return default;
	}

	SDValue VisitADDSAT(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		let isSigned = opcode == ISD.SADDSAT;
		SDLoc loc = n;
		// fold (add_sat x, undef) -> -1
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetAllOnesConstant(loc, type);
		// fold (add_sat c1, c2) -> c3
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, scope SDValue[](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(opcode, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (add_sat x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
		}
		// fold (add_sat x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		// If it cannot overflow, transform into an add.
		if (mDAG.WillNotOverflowAdd(isSigned, n0, n1))
			return mDAG.GetNode(ISD.ADD, loc, type, n0, n1);
		return default;
	}

	SDValue GetAsCarry(TargetLowering tli, SDValue v, bool forceCarryReconstruction = false)
	{
		var v;
		var masked = false;
		// First, peel away TRUNCATE/ZERO_EXTEND/AND nodes due to legalization.
		while (true)
		{
			if (forceCarryReconstruction && (v.Type == MVT.i1))
				return v;
			if ((v.Opcode == ISD.TRUNCATE) || (v.Opcode == ISD.ZERO_EXTEND))
			{
				v = v[0];
				continue;
			}
			if ((v.Opcode == ISD.AND) && SDPattern.IsOneConstant(v[1]))
			{
				if (forceCarryReconstruction)
					return v;
				masked = true;
				v = v[0];
				continue;
			}
			break;
		}
		// If this is not a carry, return.
		if (v.mResNo != 1)
			return default;
		if ((v.Opcode != ISD.UADDO_CARRY) && (v.Opcode != ISD.USUBO_CARRY) && (v.Opcode != ISD.UADDO) && (v.Opcode != ISD.USUBO))
			return default;
		let type = v.mNode.GetType(0);
		if (!tli.IsOperationLegalOrCustom(v.Opcode, type))
			return default;
		// If the result is masked, then no matter what kind of bool it is we can
		// return. If it isn't, then we need to make sure the bool type is either 0 or
		// 1 and not other values.
		if (masked || (tli.GetBooleanContents(v.Type) == BooleanContent.ZeroOrOne))
			return v;
		return default;
	}

	/// Given the operands of an add/sub operation, see if the 2nd operand is a
	/// masked 0/1 whose source operand is actually known to be 0/-1. If so, invert
	/// the opcode and bypass the mask operation.
	SDValue FoldAddSubMasked1(bool isAdd, SDValue n0, SDValue n1, SelectionDAG dag, SDLoc loc)
	{
		var n1;
		if (n1.Opcode == ISD.ZERO_EXTEND)
			n1 = n1[0];
		if ((n1.Opcode != ISD.AND) || !SDPattern.IsOneOrOneSplat(n1.mNode[1]))
			return default;
		let type = n0.Type;
		var n10 = n1[0];
		if ((n10.Type != type) && (n10.Opcode == ISD.TRUNCATE))
			n10 = n10[0];
		if (n10.Type != type)
			return default;
		if (dag.ComputeNumSignBits(n10) != type.ScalarBits)
			return default;
		// add N0, (and (AssertSext X, i1), 1) --> sub N0, X
		// sub N0, (and (AssertSext X, i1), 1) --> add N0, X
		return dag.GetNode(isAdd ? ISD.SUB : ISD.ADD, loc, type, n0, n10);
	}

	/// Helper for doing combines based on N0 and N1 being added to each other.
	SDValue VisitADDLikeCommutative(SDValue n0, SDValue n1, SDNode locReference)
	{
		let type = n0.Type;
		SDLoc loc = locReference;
		// fold (add x, shl(0 - y, n)) -> sub(x, shl(y, n))
		SDValue y = default;
		SDValue n = default;
		if (SDMatch(n1, m_Shl(m_Neg(m_Value(ref y)), m_Value(ref n))))
			return mDAG.GetNode(ISD.SUB, loc, type, n0, mDAG.GetNode(ISD.SHL, loc, type, y, n));
		let v = FoldAddSubMasked1(true, n0, n1, mDAG, loc);
		if (v.IsValid)
			return v;
		// Look for:
		//   add (add x, 1), y
		// And if the target does not like this form then turn into:
		//   sub y, (xor x, -1)
		if (!mTLI.PreferIncOfAddToSubOfNot(type) && (n0.Opcode == ISD.ADD) && n0.HasOneUse && SDPattern.IsOneOrOneSplat(n0[1]) &&
			((mLevel >= CombineLevel.AfterLegalizeDAG) || (!n0.mNode.mFlags.Has(.NoUnsignedWrap) && !n0.mNode.mFlags.Has(.NoSignedWrap))))
		{
			let not = mDAG.GetNot(loc, n0[0], type);
			return mDAG.GetNode(ISD.SUB, loc, type, n1, not);
		}
		if ((n0.Opcode == ISD.SUB) && n0.HasOneUse)
		{
			// Hoist one-use subtraction by non-opaque constant:
			//   (x - C) + y  ->  (x + y) - C
			// This is necessary because SUB(X,C) -> ADD(X,-C) doesn't work for vectors.
			if (IsConstantOrConstantVector(n0[1], true))
			{
				let add = mDAG.GetNode(ISD.ADD, loc, type, n0[0], n1);
				return mDAG.GetNode(ISD.SUB, loc, type, add, n0[1]);
			}
			// Hoist one-use subtraction from non-opaque constant:
			//   (C - x) + y  ->  (y - x) + C
			if (IsConstantOrConstantVector(n0[0], true))
			{
				let sub = mDAG.GetNode(ISD.SUB, loc, type, n1, n0[1]);
				return mDAG.GetNode(ISD.ADD, loc, type, sub, n0[0]);
			}
		}
		// add (mul x, C), x -> mul x, C+1
		if ((n0.Opcode == ISD.MUL) && (n0[0] == n1) && IsConstantOrConstantVector(n0[1], true) && n0.HasOneUse)
		{
			let newC = mDAG.GetNode(ISD.ADD, loc, type, n0[1], mDAG.GetConstant(1, loc, type));
			return mDAG.GetNode(ISD.MUL, loc, type, n0[0], newC);
		}
		// If the target's bool is represented as 0/1, prefer to make this 'sub 0/1'
		// rather than 'add 0/-1' (the zext should get folded).
		// add (sext i1 Y), X --> sub X, (zext i1 Y)
		if ((n0.Opcode == ISD.SIGN_EXTEND) && (n0[0].ScalarBits == 1) && (mTLI.GetBooleanContents(type) == BooleanContent.ZeroOrOne))
		{
			let zExt = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, n0[0]);
			return mDAG.GetNode(ISD.SUB, loc, type, n1, zExt);
		}
		// add X, (sextinreg Y i1) -> sub X, (and Y 1)
		if (n1.Opcode == ISD.SIGN_EXTEND_INREG)
		{
			let tn = (VTSDNode)n1[1].mNode;
			if (tn.mVT == MVT.i1)
			{
				let zExt = mDAG.GetNode(ISD.AND, loc, type, n1[0], mDAG.GetConstant(1, loc, type));
				return mDAG.GetNode(ISD.SUB, loc, type, n0, zExt);
			}
		}
		// (add X, (uaddo_carry Y, 0, Carry)) -> (uaddo_carry X, Y, Carry)
		if ((n1.Opcode == ISD.UADDO_CARRY) && SDPattern.IsNullConstant(n1[1]) && (n1.mResNo == 0))
			return mDAG.GetNode(ISD.UADDO_CARRY, loc, n1.mNode.mTypes, n0, n1[0], n1[2]);
		// (add X, Carry) -> (uaddo_carry X, 0, Carry)
		if (mTLI.IsOperationLegalOrCustom(ISD.UADDO_CARRY, type))
		{
			let carry = GetAsCarry(mTLI, n1);
			if (carry.IsValid)
				return mDAG.GetNode(ISD.UADDO_CARRY, loc, mDAG.GetVTList(type, carry.Type), n0, mDAG.GetConstant(0, loc, type), carry);
		}
		return default;
	}

	SDValue VisitADDC(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		SDLoc loc = n;
		// If the flag result is dead, turn this into an ADD.
		if (!n.HasAnyUseOfValue(1))
			return CombineTo(n, mDAG.GetNode(ISD.ADD, loc, type, n0, n1), mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		// canonicalize constant to RHS.
		let n0c = n0.mNode as ConstantSDNode;
		let n1c = n1.mNode as ConstantSDNode;
		if ((n0c != null) && (n1c == null))
			return mDAG.GetNode(ISD.ADDC, loc, n.mTypes, n1, n0);
		// fold (addc x, 0) -> x + no carry out
		if (SDPattern.IsNullConstant(n1))
			return CombineTo(n, n0, mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		// If it cannot overflow, transform into an add.
		if (mDAG.ComputeOverflowForUnsignedAdd(n0, n1) == SelectionDAG.OverflowKind.Never)
			return CombineTo(n, mDAG.GetNode(ISD.ADD, loc, type, n0, n1), mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		return default;
	}

	/// Flips a boolean if it is cheaper to compute. If the Force parameters is set,
	/// then the flip also occurs if computing the inverse is the same cost.
	/// This function returns an empty SDValue in case it cannot flip the boolean
	/// without increasing the cost of the computation. If you want to flip a boolean
	/// no matter what, use DAG.getLogicalNOT.
	SDValue ExtractBooleanFlip(SDValue v, SelectionDAG dag, TargetLowering tli, bool force)
	{
		if (force && (v.mNode is ConstantSDNode))
			return dag.GetLogicalNOT(v, v, v.Type);
		if (v.Opcode != ISD.XOR)
			return default;
		if (dag.IsBoolConstant(v[1]) == true)
			return v[0];
		if (force && (SDPattern.IsConstOrConstSplat(v[1], false) != null))
			return dag.GetLogicalNOT(v, v, v.Type);
		return default;
	}

	SDValue VisitADDO(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		let isSigned = ISD.SADDO == n.mOpcode;
		let carryVT = n.GetType(1);
		SDLoc loc = n;
		// If the flag result is dead, turn this into an ADD.
		if (!n.HasAnyUseOfValue(1))
			return CombineTo(n, mDAG.GetNode(ISD.ADD, loc, type, n0, n1), mDAG.GetUndef(carryVT));
		// canonicalize constant to RHS.
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(n.mOpcode, loc, n.mTypes, n1, n0);
		// fold (addo x, 0) -> x + no carry out
		if (SDPattern.IsNullOrNullSplat(n1))
			return CombineTo(n, n0, mDAG.GetConstant(0, loc, carryVT));
		// If it cannot overflow, transform into an add.
		if (mDAG.WillNotOverflowAdd(isSigned, n0, n1))
			return CombineTo(n, mDAG.GetNode(ISD.ADD, loc, type, n0, n1), mDAG.GetConstant(0, loc, carryVT));
		if (isSigned)
		{
			// fold (saddo (xor a, -1), 1) -> (ssub 0, a).
			if (SDPattern.IsBitwiseNot(n0) && SDPattern.IsOneOrOneSplat(n1))
				return mDAG.GetNode(ISD.SSUBO, loc, n.mTypes, mDAG.GetConstant(0, loc, type), n0[0]);
		}
		else
		{
			// fold (uaddo (xor a, -1), 1) -> (usub 0, a) and flip carry.
			if (SDPattern.IsBitwiseNot(n0) && SDPattern.IsOneOrOneSplat(n1))
			{
				let sub = mDAG.GetNode(ISD.USUBO, loc, n.mTypes, mDAG.GetConstant(0, loc, type), n0[0]);
				return CombineTo(n, sub, mDAG.GetLogicalNOT(loc, sub.GetValue(1), sub.mNode.GetType(1)));
			}
			let combined = VisitUADDOLike(n0, n1, n);
			if (combined.IsValid)
				return combined;
			let combined = VisitUADDOLike(n1, n0, n);
			if (combined.IsValid)
				return combined;
		}
		return default;
	}

	SDValue VisitUADDOLike(SDValue n0, SDValue n1, SDNode n)
	{
		let type = n0.Type;
		if (type.IsVector)
			return default;
		// (uaddo X, (uaddo_carry Y, 0, Carry)) -> (uaddo_carry X, Y, Carry)
		// If Y + 1 cannot overflow.
		if ((n1.Opcode == ISD.UADDO_CARRY) && SDPattern.IsNullConstant(n1[1]))
		{
			let y = n1[0];
			let one = mDAG.GetConstant(1, n, y.Type);
			if (mDAG.ComputeOverflowForUnsignedAdd(y, one) == SelectionDAG.OverflowKind.Never)
				return mDAG.GetNode(ISD.UADDO_CARRY, n, n.mTypes, n0, y, n1[2]);
		}
		// (uaddo X, Carry) -> (uaddo_carry X, 0, Carry)
		if (mTLI.IsOperationLegalOrCustom(ISD.UADDO_CARRY, type))
		{
			let carry = GetAsCarry(mTLI, n1);
			if (carry.IsValid)
				return mDAG.GetNode(ISD.UADDO_CARRY, n, n.mTypes, n0, mDAG.GetConstant(0, n, type), carry);
		}
		return default;
	}

	SDValue VisitADDE(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let carryIn = n[2];
		// canonicalize constant to RHS
		let n0c = n0.mNode as ConstantSDNode;
		let n1c = n1.mNode as ConstantSDNode;
		if ((n0c != null) && (n1c == null))
			return mDAG.GetNode(ISD.ADDE, n, n.mTypes, n1, n0, carryIn);
		// fold (adde x, y, false) -> (addc x, y)
		if (carryIn.Opcode == ISD.CARRY_FALSE)
			return mDAG.GetNode(ISD.ADDC, n, n.mTypes, n0, n1);
		return default;
	}

	SDValue VisitUADDOCARRY(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let carryIn = n[2];
		SDLoc loc = n;
		// canonicalize constant to RHS
		let n0c = n0.mNode as ConstantSDNode;
		let n1c = n1.mNode as ConstantSDNode;
		if ((n0c != null) && (n1c == null))
			return mDAG.GetNode(ISD.UADDO_CARRY, loc, n.mTypes, n1, n0, carryIn);
		// fold (uaddo_carry x, y, false) -> (uaddo x, y)
		if (SDPattern.IsNullConstant(carryIn))
		{
			if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.UADDO, n.GetType(0)))
				return mDAG.GetNode(ISD.UADDO, loc, n.mTypes, n0, n1);
		}
		// fold (uaddo_carry 0, 0, X) -> (and (ext/trunc X), 1) and no carry.
		if (SDPattern.IsNullConstant(n0) && SDPattern.IsNullConstant(n1))
		{
			let type = n0.Type;
			let carryVT = carryIn.Type;
			let carryExt = mDAG.GetBoolExtOrTrunc(carryIn, loc, type, carryVT);
			AddToWorklist(carryExt.mNode);
			return CombineTo(n, mDAG.GetNode(ISD.AND, loc, type, carryExt, mDAG.GetConstant(1, loc, type)), mDAG.GetConstant(0, loc, carryVT));
		}
		let combined = VisitUADDOCARRYLike(n0, n1, carryIn, n);
		if (combined.IsValid)
			return combined;
		let combined = VisitUADDOCARRYLike(n1, n0, carryIn, n);
		if (combined.IsValid)
			return combined;
		// We want to avoid useless duplication.
		// TODO: This is done automatically for binary operations. As UADDO_CARRY is
		// not a binary operation, this is not really possible to leverage this
		// existing mechanism for it. However, if more operations require the same
		// deduplication logic, then it may be worth generalize.
		SDValue[?] ops = .(n1, n0, carryIn);
		let cseNode = mDAG.GetNodeIfExists(ISD.UADDO_CARRY, n.mTypes, ops, n.mFlags);
		if (cseNode != null)
			return SDValue(cseNode, 0);
		return default;
	}

	/// If we are facing some sort of diamond carry propagation pattern try to
	/// break it up to generate something like:
	/// (uaddo_carry X, 0, (uaddo_carry A, B, Z):Carry)
	/// The end result is usually an increase in operation required, but because the
	/// carry is now linearized, other transforms can kick in and optimize the DAG.
	/// Patterns typically look something like
	/// (uaddo A, B)
	/// /          \
	/// Carry         Sum
	/// |             \
	/// | (uaddo_carry *, 0, Z)
	/// |       /
	/// \   Carry
	/// |   /
	/// (uaddo_carry X, *, *)
	/// But numerous variation exist. Our goal is to identify A, B, X and Z and
	/// produce a combine with a single path for carry propagation.
	SDValue CombineUADDOCARRYDiamond(DAGCombiner combiner, SelectionDAG dag, SDValue x, SDValue carry0, SDValue carry1, SDNode n)
	{
		if ((carry1.mResNo != 1) || (carry0.mResNo != 1))
			return default;
		if (carry1.Opcode != ISD.UADDO)
			return default;
		SDValue z = default;
		// First look for a suitable Z. It will present itself in the form of
		// (uaddo_carry Y, 0, Z) or its equivalent (uaddo Y, 1) for Z=true
		if ((carry0.Opcode == ISD.UADDO_CARRY) && SDPattern.IsNullConstant(carry0[1]))
			z = carry0[2];
		else if ((carry0.Opcode == ISD.UADDO) && SDPattern.IsOneConstant(carry0[1]))
		{
			let type = carry0.mNode.GetType(1);
			z = dag.GetConstant(1, carry0[1], type);
		}
		else
		{
			// We couldn't find a suitable Z.
			return default;
		}
		SDValue CancelDiamond(SDValue a, SDValue b)
		{
			SDLoc loc = n;
			let newY = dag.GetNode(ISD.UADDO_CARRY, loc, carry0.mNode.mTypes, a, b, z);
			combiner.AddToWorklist(newY.mNode);
			return dag.GetNode(ISD.UADDO_CARRY, loc, n.mTypes, x, dag.GetConstant(0, loc, x.Type), newY.GetValue(1));
		}
		// (uaddo A, B)
		// |
		// Sum
		// |
		// (uaddo_carry *, 0, Z)
		if (carry0[0] == carry1.GetValue(0))
			return CancelDiamond(carry1[0], carry1[1]);
		// (uaddo_carry A, 0, Z)
		// |
		// Sum
		// |
		// (uaddo *, B)
		if (carry1[0] == carry0.GetValue(0))
			return CancelDiamond(carry0[0], carry1[1]);
		if (carry1[1] == carry0.GetValue(0))
			return CancelDiamond(carry1[0], carry0[0]);
		return default;
	}

	/// If we are facing some sort of diamond carry/borrow in/out pattern try to
	/// match patterns like:
	///          (uaddo A, B)            CarryIn
	///            |  \                     |
	///            |   \                    |
	///    PartialSum   PartialCarryOutX   /
	///            |        |             /
	///            |    ____|____________/
	///            |   /    |
	///     (uaddo *, *)    \________
	///       |  \                   \
	///       |   \                   |
	///       |    PartialCarryOutY   |
	///       |        \              |
	///       |         \            /
	///   AddCarrySum    |    ______/
	///                  |   /
	///   CarryOut = (or *, *)
	/// And generate UADDO_CARRY (or USUBO_CARRY) with two result values:
	///    {AddCarrySum, CarryOut} = (uaddo_carry A, B, CarryIn)
	/// Our goal is to identify A, B, and CarryIn and produce UADDO_CARRY/USUBO_CARRY
	/// with a single path for carry/borrow out propagation.
	SDValue CombineCarryDiamond(SelectionDAG dag, TargetLowering tli, SDValue n0, SDValue n1, SDNode n)
	{
		var carry0 = GetAsCarry(tli, n0);
		if (!carry0.IsValid)
			return default;
		var carry1 = GetAsCarry(tli, n1);
		if (!carry1.IsValid)
			return default;
		int32 opcode = carry0.Opcode;
		if (opcode != carry1.Opcode)
			return default;
		if ((opcode != ISD.UADDO) && (opcode != ISD.USUBO))
			return default;
		// Guarantee identical type of CarryOut
		let carryOutType = n.GetType(0);
		if ((carryOutType != carry0.GetValue(1).Type) || (carryOutType != carry1.GetValue(1).Type))
			return default;
		// Canonicalize the add/sub of A and B (the top node in the above ASCII art)
		// as Carry0 and the add/sub of the carry in as Carry1 (the middle node).
		if (carry1.mNode.IsOperandOf(carry0.mNode))
			Swap!(carry0, carry1);
		// Check if nodes are connected in expected way.
		if ((carry1[0] != carry0.GetValue(0)) && (carry1[1] != carry0.GetValue(0)))
			return default;
		// The carry in value must be on the righthand side for subtraction.
		int carryInOperandNum = (carry1[0] == carry0.GetValue(0)) ? 1 : 0;
		if ((opcode == ISD.USUBO) && (carryInOperandNum != 1))
			return default;
		var carryIn = carry1[carryInOperandNum];
		int32 newOp = (opcode == ISD.UADDO) ? ISD.UADDO_CARRY : ISD.USUBO_CARRY;
		if (!tli.IsOperationLegalOrCustom(newOp, carry0.GetValue(0).Type))
			return default;
		// Verify that the carry/borrow in is plausibly a carry/borrow bit.
		carryIn = GetAsCarry(tli, carryIn, true);
		if (!carryIn.IsValid)
			return default;
		SDLoc loc = n;
		carryIn = dag.GetBoolExtOrTrunc(carryIn, loc, carry1.mNode.GetType(1), carry1.mNode.GetType(0));
		let merged = dag.GetNode(newOp, loc, carry1.mNode.mTypes, carry0[0], carry0[1], carryIn);
		// Please note that because we have proven that the result of the UADDO/USUBO
		// of A and B feeds into the UADDO/USUBO that does the carry/borrow in, we can
		// therefore prove that if the first UADDO/USUBO overflows, the second
		// UADDO/USUBO cannot. For example consider 8-bit numbers where 0xFF is the
		// maximum value.
		//   0xFF + 0xFF == 0xFE with carry but 0xFE + 1 does not carry
		//   0x00 - 0xFF == 1 with a carry/borrow but 1 - 1 == 0 (no carry/borrow)
		// This is important because it means that OR and XOR can be used to merge
		// carry flags; and that AND can return a constant zero.
		// TODO: match other operations that can merge flags (ADD, etc)
		dag.ReplaceAllUsesOfValueWith(carry1.GetValue(0), merged.GetValue(0));
		if (n.mOpcode == ISD.AND)
			return dag.GetConstant(0, loc, carryOutType);
		return merged.GetValue(1);
	}

	SDValue VisitUADDOCARRYLike(SDValue n0, SDValue n1, SDValue carryIn, SDNode n)
	{
		// fold (uaddo_carry (xor a, -1), b, c) -> (usubo_carry b, a, !c) and flip
		// carry.
		if (SDPattern.IsBitwiseNot(n0))
		{
			let notC = ExtractBooleanFlip(carryIn, mDAG, mTLI, true);
			if (notC.IsValid)
			{
				SDLoc loc = n;
				let sub = mDAG.GetNode(ISD.USUBO_CARRY, loc, n.mTypes, n1, n0[0], notC);
				return CombineTo(n, sub, mDAG.GetLogicalNOT(loc, sub.GetValue(1), sub.mNode.GetType(1)));
			}
		}
		// Iff the flag result is dead:
		// (uaddo_carry (add|uaddo X, Y), 0, Carry) -> (uaddo_carry X, Y, Carry)
		// Don't do this if the Carry comes from the uaddo. It won't remove the uaddo
		// or the dependency between the instructions.
		if (((n0.Opcode == ISD.ADD) || ((n0.Opcode == ISD.UADDO) && (n0.mResNo == 0) && (n0.GetValue(1) != carryIn))) && SDPattern.IsNullConstant(n1) &&
			!n.HasAnyUseOfValue(1))
			return mDAG.GetNode(ISD.UADDO_CARRY, n, n.mTypes, n0[0], n0[1], carryIn);
		// When one of the uaddo_carry argument is itself a carry, we may be facing
		// a diamond carry propagation. In which case we try to transform the DAG
		// to ensure linear carry propagation if that is possible.
		let y = GetAsCarry(mTLI, n1);
		if (y.IsValid)
		{
			// Because both are carries, Y and Z can be swapped.
			let r = CombineUADDOCARRYDiamond(this, mDAG, n0, y, carryIn, n);
			if (r.IsValid)
				return r;
			let r = CombineUADDOCARRYDiamond(this, mDAG, n0, carryIn, y, n);
			if (r.IsValid)
				return r;
		}
		return default;
	}

	SDValue VisitSADDOCARRYLike(SDValue n0, SDValue n1, SDValue carryIn, SDNode n)
	{
		// fold (saddo_carry (xor a, -1), b, c) -> (ssubo_carry b, a, !c)
		if (SDPattern.IsBitwiseNot(n0))
		{
			let notC = ExtractBooleanFlip(carryIn, mDAG, mTLI, true);
			if (notC.IsValid)
				return mDAG.GetNode(ISD.SSUBO_CARRY, n, n.mTypes, n1, n0[0], notC);
		}
		return default;
	}

	SDValue VisitSADDOCARRY(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let carryIn = n[2];
		SDLoc loc = n;
		// canonicalize constant to RHS
		let n0c = n0.mNode as ConstantSDNode;
		let n1c = n1.mNode as ConstantSDNode;
		if ((n0c != null) && (n1c == null))
			return mDAG.GetNode(ISD.SADDO_CARRY, loc, n.mTypes, n1, n0, carryIn);
		// fold (saddo_carry x, y, false) -> (saddo x, y)
		if (SDPattern.IsNullConstant(carryIn))
		{
			if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.SADDO, n.GetType(0)))
				return mDAG.GetNode(ISD.SADDO, loc, n.mTypes, n0, n1);
		}
		let combined = VisitSADDOCARRYLike(n0, n1, carryIn, n);
		if (combined.IsValid)
			return combined;
		let combined = VisitSADDOCARRYLike(n1, n0, carryIn, n);
		if (combined.IsValid)
			return combined;
		return default;
	}

	/// Attempt to create a USUBSAT(LHS, RHS) node with DstVT, performing a
	/// clamp/truncation if necessary.
	SDValue GetTruncatedUSUBSAT(EVT dstVT, EVT srcVT, SDValue lhs, SDValue rhs, SelectionDAG dag, SDLoc loc)
	{
		var lhs;
		var rhs;
		if (dstVT == srcVT)
			return dag.GetNode(ISD.USUBSAT, loc, dstVT, lhs, rhs);
		// If the LHS is zero-extended then we can perform the USUBSAT as DstVT by
		// clamping RHS.
		let upperBits = APInt.BitsSetFrom(srcVT.ScalarBits, dstVT.ScalarBits);
		if (!dag.MaskedValueIsZero(lhs, upperBits))
			return default;
		let satLimit = dag.GetConstant(APInt.LowBitsSet(srcVT.ScalarBits, dstVT.ScalarBits), loc, srcVT);
		rhs = dag.GetNode(ISD.UMIN, loc, srcVT, rhs, satLimit);
		rhs = dag.GetNode(ISD.TRUNCATE, loc, dstVT, rhs);
		lhs = dag.GetNode(ISD.TRUNCATE, loc, dstVT, lhs);
		return dag.GetNode(ISD.USUBSAT, loc, dstVT, lhs, rhs);
	}

	/// Try to find umax(a,b) - b or a - umin(a,b) patterns that may be converted to
	/// usubsat(a,b), optionally as a truncated type.
	SDValue FoldSubToUSubSat(EVT dstVT, SDNode n, SDLoc loc)
	{
		if ((n.mOpcode != ISD.SUB) || !(!mLegalOperations || HasOperation(ISD.USUBSAT, dstVT)))
			return default;
		let subVT = n.GetType(0);
		let op0 = n[0];
		let op1 = n[1];
		// Try to find umax(a,b) - b or a - umin(a,b) patterns
		// they may be converted to usubsat(a,b).
		if ((op0.Opcode == ISD.UMAX) && op0.HasOneUse)
		{
			let maxLHS = op0[0];
			let maxRHS = op0[1];
			if (maxLHS == op1)
				return GetTruncatedUSUBSAT(dstVT, subVT, maxRHS, op1, mDAG, loc);
			if (maxRHS == op1)
				return GetTruncatedUSUBSAT(dstVT, subVT, maxLHS, op1, mDAG, loc);
		}
		if ((op1.Opcode == ISD.UMIN) && op1.HasOneUse)
		{
			let minLHS = op1[0];
			let minRHS = op1[1];
			if (minLHS == op0)
				return GetTruncatedUSUBSAT(dstVT, subVT, op0, minRHS, mDAG, loc);
			if (minRHS == op0)
				return GetTruncatedUSUBSAT(dstVT, subVT, op0, minLHS, mDAG, loc);
		}
		// sub(a,trunc(umin(zext(a),b))) -> usubsat(a,trunc(umin(b,SatLimit)))
		if ((op1.Opcode == ISD.TRUNCATE) && (op1[0].Opcode == ISD.UMIN) && op1[0].HasOneUse)
		{
			let minLHS = op1[0][0];
			let minRHS = op1[0][1];
			if ((minLHS.Opcode == ISD.ZERO_EXTEND) && (minLHS[0] == op0))
				return GetTruncatedUSUBSAT(dstVT, minLHS.Type, minLHS, minRHS, mDAG, loc);
			if ((minRHS.Opcode == ISD.ZERO_EXTEND) && (minRHS[0] == op0))
				return GetTruncatedUSUBSAT(dstVT, minLHS.Type, minRHS, minLHS, mDAG, loc);
		}
		return default;
	}

	/// Refinement of DAG/Type Legalisation (promotion) when CTLZ is used for
	/// counting leading ones. Broadly, it replaces the substraction with a left
	/// shift.
	/// * DAG Legalisation Pattern:
	///     (sub (ctlz (zeroextend (not Src)))
	///          BitWidthDiff)
	///       if BitWidthDiff == BitWidth(Node) - BitWidth(Src)
	///       -->
	///     (ctlz_zero_undef (not (shl (anyextend Src)
	///                                BitWidthDiff)))
	/// * Type Legalisation Pattern:
	///     (sub (ctlz (and (xor Src XorMask)
	///                     AndMask))
	///          BitWidthDiff)
	///       if AndMask has only trailing ones
	///       and MaskBitWidth(AndMask) == BitWidth(Node) - BitWidthDiff
	///       and XorMask has more trailing ones than AndMask
	///       -->
	///     (ctlz_zero_undef (not (shl Src BitWidthDiff)))
	SDValue FoldSubCtlzNot(SDNode n, SelectionDAG dag, bool isVP = false)
	{
		SDLoc loc = n;
		let n0 = n[0];
		let type = n0.Type;
		int bitWidth = type.ScalarBits;
		let matcher = MatchContext(mDAG, n, isVP);
		APInt andMask = default;
		APInt xorMask = default;
		APInt bitWidthDiff = default;
		SDValue ctlzOp = default;
		SDValue src = default;
		if (!SDContextMatch(SDValue(n, 0), matcher, m_Sub(m_Ctlz(m_Value(ref ctlzOp)), m_ConstInt(ref bitWidthDiff))))
			return default;
		if (SDContextMatch(ctlzOp, matcher, m_ZExt(m_Not(m_Value(ref src)))))
		{
			// DAG Legalisation Pattern:
			// (sub (ctlz (zero_extend (not Op)) BitWidthDiff))
			if (bitWidthDiff != (uint64)(bitWidth - src.Type.ScalarBits))
				return default;
			src = dag.GetNode(ISD.ANY_EXTEND, loc, type, src);
		}
		else if (SDContextMatch(ctlzOp, matcher, m_And(m_Xor(m_Value(ref src), m_ConstInt(ref xorMask)), m_ConstInt(ref andMask))))
		{
			// Type Legalisation Pattern:
			// (sub (ctlz (and (xor Op XorMask) AndMask)) BitWidthDiff)
			if (bitWidthDiff.ZExtValue >= (uint64)bitWidth)
				return default;
			int andMaskWidth = (int)((uint64)bitWidth - bitWidthDiff.ZExtValue);
			if (!(andMask.IsMaskOf(andMaskWidth) && (xorMask.CountTrailingOnes() >= andMaskWidth)))
				return default;
		}
		else
			return default;
		let shiftConst = dag.GetShiftAmountConstant(bitWidthDiff, type, loc);
		let lShift = matcher.GetNode(ISD.SHL, loc, type, src, shiftConst);
		let not = matcher.GetNode(ISD.XOR, loc, type, lShift, dag.GetAllOnesConstant(loc, type));
		return matcher.GetNode(ISD.CTLZ_ZERO_UNDEF, loc, type, not);
	}

	/// Fold sub(x, mul(divrem(x,y)[0], y)) to divrem(x, y)[1]
	SDValue FoldRemainderIdiom(SDNode n, SelectionDAG dag, SDLoc loc)
	{
		let sub0 = n[0];
		let sub1 = n[1];
		SDValue CheckAndFoldMulCase(SDValue divRem, SDValue maybeY)
		{
			if (((divRem.Opcode == ISD.SDIVREM) || (divRem.Opcode == ISD.UDIVREM)) && (divRem.mResNo == 0) && (divRem[0] == sub0) && (divRem[1] == maybeY))
				return SDValue(divRem.mNode, 1);
			return default;
		}
		if (sub1.Opcode == ISD.MUL)
		{
			// (sub x, (mul divrem(x,y)[0], y))
			let mul0 = sub1[0];
			let mul1 = sub1[1];
			let res = CheckAndFoldMulCase(mul0, mul1);
			if (res.IsValid)
				return res;
			let res = CheckAndFoldMulCase(mul1, mul0);
			if (res.IsValid)
				return res;
		}
		else if (sub1.Opcode == ISD.SHL)
		{
			// Handle (sub x, (shl divrem(x,y)[0], C)) where y = 1 << C
			let shl0 = sub1[0];
			let shl1 = sub1[1];
			// Check if Shl0 is divrem(x, Y)[0]
			if (((shl0.Opcode == ISD.SDIVREM) || (shl0.Opcode == ISD.UDIVREM)) && (shl0.mResNo == 0) && (shl0[0] == sub0))
			{
				let divisor = shl0[1];
				let divC = SDPattern.IsConstOrConstSplat(divisor);
				let shC = SDPattern.IsConstOrConstSplat(shl1);
				if ((divC == null) || (shC == null))
					return default;
				if (divC.APIntValue.IsPowerOf2 && (((uint64)divC.APIntValue.LogBase2) == shC.APIntValue))
					return SDValue(shl0.mNode, 1);
			}
		}
		return default;
	}

	/// Since it may not be valid to emit a fold to zero for vector initializers
	/// check if we can before folding.
	SDValue TryFoldToZero(SDLoc loc, TargetLowering tli, EVT type, SelectionDAG dag, bool legalOperations)
	{
		if (!type.IsVector)
			return dag.GetConstant(0, loc, type);
		if (!legalOperations || tli.IsOperationLegal(ISD.BUILD_VECTOR, type))
			return dag.GetConstant(0, loc, type);
		return default;
	}

	SDValue VisitSUB(SDNode n)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		int bitWidth = type.ScalarBits;
		SDLoc loc = n;
		let v = FoldSubCtlzNot(n, mDAG);
		if (v.IsValid)
			return v;
		// fold (sub x, x) -> 0
		if (n0 == n1)
			return TryFoldToZero(loc, mTLI, type, mDAG, mLegalOperations);
		// fold (sub c1, c2) -> c3
		let c = mDAG.FoldConstantArithmetic(ISD.SUB, loc, type, scope SDValue[](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (sub x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
		}
		// (sub x, ([v]select (ult x, y), 0, y)) -> (umin x, (sub x, y))
		// (sub x, ([v]select (uge x, y), y, 0)) -> (umin x, (sub x, y))
		if (n1.HasOneUse && HasUMin(type))
		{
			SDValue y = default;
			let ms0 = m_Specific(n0);
			let mvy = m_Value(ref y);
			let mz = m_Zero();
			let mcc1 = m_SpecificCondCode(CondCode.SETULT);
			let mcc2 = m_SpecificCondCode(CondCode.SETUGE);
			if (SDMatch(n1, m_SelectCCLike(ms0, mvy, mz, m_Deferred(ref y), mcc1)) || SDMatch(n1, m_SelectCCLike(ms0, mvy, m_Deferred(ref y), mz, mcc2)) ||
				SDMatch(n1, m_VSelect(m_SetCC(ms0, mvy, mcc1), mz, m_Deferred(ref y))) || SDMatch(n1, m_VSelect(m_SetCC(ms0, mvy, mcc2), m_Deferred(ref y), mz)))
				return mDAG.GetNode(ISD.UMIN, loc, type, n0, mDAG.GetNode(ISD.SUB, loc, type, n0, y));
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// fold (sub x, c) -> (add x, -c)
		let n1c = GetAsNonOpaqueConstant(n1);
		if (n1c != null)
			return mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetConstant(-n1c.APIntValue, loc, type));
		if (SDPattern.IsNullOrNullSplat(n0))
		{
			// Right-shifting everything out but the sign bit followed by negation is
			// the same as flipping arithmetic/logical shift type without the negation:
			// -(X >>u 31) -> (X >>s 31)
			// -(X >>s 31) -> (X >>u 31)
			if ((n1.mNode.mOpcode == ISD.SRA) || (n1.mNode.mOpcode == ISD.SRL))
			{
				let shiftAmt = SDPattern.IsConstOrConstSplat(n1[1]);
				if ((shiftAmt != null) && (shiftAmt.APIntValue == ((uint64)(bitWidth - 1))))
				{
					int32 newSh = (n1.mNode.mOpcode == ISD.SRA) ? ISD.SRL : ISD.SRA;
					if (!mLegalOperations || mTLI.IsOperationLegal(newSh, type))
						return mDAG.GetNode(newSh, loc, type, n1[0], n1[1]);
				}
			}
			// 0 - X --> 0 if the sub is NUW.
			if (n.mFlags.Has(.NoUnsignedWrap))
				return n0;
			if (mDAG.MaskedValueIsZero(n1, ~APInt.SignedMin(bitWidth)))
			{
				// N1 is either 0 or the minimum signed value. If the sub is NSW, then
				// N1 must be 0 because negating the minimum signed value is undefined.
				if (n.mFlags.Has(.NoSignedWrap))
					return n0;
				// 0 - X --> X if X is 0 or the minimum signed value.
				return n1;
			}
			// Convert 0 - abs(x).
			if ((n1.Opcode == ISD.ABS) && n1.HasOneUse && !mTLI.IsOperationLegalOrCustom(ISD.ABS, type))
			{
				let result = mTLI.ExpandABS(n1.mNode, mDAG, true);
				if (result.IsValid)
					return result;
			}
			// Similar to the previous rule, but this time targeting an expanded abs.
			// (sub 0, (max X, (sub 0, X))) --> (min X, (sub 0, X))
			// as well as
			// (sub 0, (min X, (sub 0, X))) --> (max X, (sub 0, X))
			// Note that these two are applicable to both signed and unsigned min/max.
			SDValue x = default;
			SDValue s0 = default;
			let negPat = m_AllOf(m_Neg(m_Deferred(ref x)), m_Value(ref s0));
			if (SDMatch(n1, m_OneUse(m_AnyOf(m_SMax(m_Value(ref x), negPat), m_UMax(m_Value(ref x), negPat), m_SMin(m_Value(ref x), negPat), m_UMin(m_Value(ref x),
				negPat)))))
			{
				int32 newOpc = SDPattern.GetInverseMinMaxOpcode(n1.mNode.mOpcode);
				if (HasOperation(newOpc, type))
					return mDAG.GetNode(newOpc, loc, type, x, s0);
			}
			// Fold neg(splat(neg(x)) -> splat(x)
			if (type.IsVector)
			{
				let n1s = mDAG.GetSplatValue(n1, true);
				if (n1s.IsValid && (n1s.Opcode == ISD.SUB) && SDPattern.IsNullConstant(n1s[0]))
					return mDAG.GetSplat(type, loc, n1s[1]);
			}
			// sub 0, (and x, 1)  -->  SIGN_EXTEND_INREG x, i1
			if ((n1.Opcode == ISD.AND) && n1.HasOneUse && SDPattern.IsOneOrOneSplat(n1.mNode[1]))
			{
				let extVT = type.ChangeElementType(MVT.i1);
				if (mTLI.GetOperationAction(ISD.SIGN_EXTEND_INREG, extVT) == .Legal)
					return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, n1.mNode[0], mDAG.GetValueType(extVT));
			}
		}
		// Canonicalize (sub -1, x) -> ~x, i.e. (xor x, -1)
		if (SDPattern.IsAllOnesOrAllOnesSplat(n0))
			return mDAG.GetNode(ISD.XOR, loc, type, n1, n0);
		// fold (A - (0-B)) -> A+B
		if ((n1.Opcode == ISD.SUB) && SDPattern.IsNullOrNullSplat(n1[0]))
			return mDAG.GetNode(ISD.ADD, loc, type, n0, n1[1]);
		// fold A-(A-B) -> B
		if ((n1.Opcode == ISD.SUB) && (n0 == n1[0]))
			return n1[1];
		// fold (A+B)-A -> B
		if ((n0.Opcode == ISD.ADD) && (n0[0] == n1))
			return n0[1];
		// fold (A+B)-B -> A
		if ((n0.Opcode == ISD.ADD) && (n0[1] == n1))
			return n0[0];
		// fold (A+C1)-C2 -> A+(C1-C2)
		if (n0.Opcode == ISD.ADD)
		{
			let n01 = n0[1];
			let newC = mDAG.FoldConstantArithmetic(ISD.SUB, loc, type, SDValue[?](n01, n1));
			if (newC.IsValid)
				return mDAG.GetNode(ISD.ADD, loc, type, n0[0], newC);
		}
		// fold C2-(A+C1) -> (C2-C1)-A
		if (n1.Opcode == ISD.ADD)
		{
			let n11 = n1[1];
			let newC = mDAG.FoldConstantArithmetic(ISD.SUB, loc, type, SDValue[?](n0, n11));
			if (newC.IsValid)
				return mDAG.GetNode(ISD.SUB, loc, type, newC, n1[0]);
		}
		// fold (A-C1)-C2 -> A-(C1+C2)
		if (n0.Opcode == ISD.SUB)
		{
			let n01 = n0[1];
			let newC = mDAG.FoldConstantArithmetic(ISD.ADD, loc, type, SDValue[?](n01, n1));
			if (newC.IsValid)
				return mDAG.GetNode(ISD.SUB, loc, type, n0[0], newC);
		}
		// fold (c1-A)-c2 -> (c1-c2)-A
		if (n0.Opcode == ISD.SUB)
		{
			let n00 = n0[0];
			let newC = mDAG.FoldConstantArithmetic(ISD.SUB, loc, type, SDValue[?](n00, n1));
			if (newC.IsValid)
				return mDAG.GetNode(ISD.SUB, loc, type, newC, n0[1]);
		}
		SDValue a = default;
		SDValue b = default;
		SDValue c = default;
		// fold ((A+(B+C))-B) -> A+C
		if (SDMatch(n0, m_Add(m_Value(ref a), m_Add(m_Specific(n1), m_Value(ref c)))))
			return mDAG.GetNode(ISD.ADD, loc, type, a, c);
		// fold ((A+(B-C))-B) -> A-C
		if (SDMatch(n0, m_Add(m_Value(ref a), m_Sub(m_Specific(n1), m_Value(ref c)))))
			return mDAG.GetNode(ISD.SUB, loc, type, a, c);
		// fold ((A-(B-C))-C) -> A-B
		if (SDMatch(n0, m_Sub(m_Value(ref a), m_Sub(m_Value(ref b), m_Specific(n1)))))
			return mDAG.GetNode(ISD.SUB, loc, type, a, b);
		// fold (A-(B-C)) -> A+(C-B)
		if (SDMatch(n1, m_OneUse(m_Sub(m_Value(ref b), m_Value(ref c)))))
			return mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetNode(ISD.SUB, loc, type, c, b));
		// A - (A & B)  ->  A & (~B)
		if (SDMatch(n1, m_And(m_Specific(n0), m_Value(ref b))) && (n1.HasOneUse || IsConstantOrConstantVector(b, true)))
			return mDAG.GetNode(ISD.AND, loc, type, n0, mDAG.GetNot(loc, b, type));
		// fold (A - (-B * C)) -> (A + (B * C))
		if (SDMatch(n1, m_OneUse(m_Mul(m_Neg(m_Value(ref b)), m_Value(ref c)))))
			return mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetNode(ISD.MUL, loc, type, b, c));
		// If either operand of a sub is undef, the result is undef
		if (n0.IsUndef)
			return n0;
		if (n1.IsUndef)
			return n1;
		let v = FoldAddSubBoolOfMaskedVal(n, loc, mDAG);
		if (v.IsValid)
			return v;
		let v = FoldAddSubOfSignBit(n, loc, mDAG);
		if (v.IsValid)
			return v;
		// Try to match AVGCEIL fixedwidth pattern
		let v = FoldSubToAvg(n, loc);
		if (v.IsValid)
			return v;
		let v = FoldAddSubMasked1(false, n0, n1, mDAG, loc);
		if (v.IsValid)
			return v;
		let v = FoldSubToUSubSat(type, n, loc);
		if (v.IsValid)
			return v;
		let v = FoldRemainderIdiom(n, mDAG, loc);
		if (v.IsValid)
			return v;
		// (A - B) - 1  ->  add (xor B, -1), A
		if (SDMatch(n, m_Sub(m_OneUse(m_Sub(m_Value(ref a), m_Value(ref b))), m_One(true))))
			return mDAG.GetNode(ISD.ADD, loc, type, a, mDAG.GetNot(loc, b, type));
		// Look for:
		//   sub y, (xor x, -1)
		// And if the target does not like this form then turn into:
		//   add (add x, y), 1
		if (mTLI.PreferIncOfAddToSubOfNot(type) && n1.HasOneUse && SDPattern.IsBitwiseNot(n1))
		{
			let add = mDAG.GetNode(ISD.ADD, loc, type, n0, n1[0]);
			return mDAG.GetNode(ISD.ADD, loc, type, add, mDAG.GetConstant(1, loc, type));
		}
		// Hoist one-use addition by non-opaque constant:
		//   (x + C) - y  ->  (x - y) + C
		if (!ReassociationCanBreakAddressingModePattern(ISD.SUB, loc, n, n0, n1) && (n0.Opcode == ISD.ADD) && n0.HasOneUse &&
			IsConstantOrConstantVector(n0[1], true))
		{
			let sub = mDAG.GetNode(ISD.SUB, loc, type, n0[0], n1);
			return mDAG.GetNode(ISD.ADD, loc, type, sub, n0[1]);
		}
		// y - (x + C)  ->  (y - x) - C
		if ((n1.Opcode == ISD.ADD) && n1.HasOneUse && IsConstantOrConstantVector(n1[1], true))
		{
			let sub = mDAG.GetNode(ISD.SUB, loc, type, n0, n1[0]);
			return mDAG.GetNode(ISD.SUB, loc, type, sub, n1[1]);
		}
		// (x - C) - y  ->  (x - y) - C
		// This is necessary because SUB(X,C) -> ADD(X,-C) doesn't work for vectors.
		if ((n0.Opcode == ISD.SUB) && n0.HasOneUse && IsConstantOrConstantVector(n0[1], true))
		{
			let sub = mDAG.GetNode(ISD.SUB, loc, type, n0[0], n1);
			return mDAG.GetNode(ISD.SUB, loc, type, sub, n0[1]);
		}
		// (C - x) - y  ->  C - (x + y)
		if ((n0.Opcode == ISD.SUB) && n0.HasOneUse && IsConstantOrConstantVector(n0[0], true))
		{
			let add = mDAG.GetNode(ISD.ADD, loc, type, n0[1], n1);
			return mDAG.GetNode(ISD.SUB, loc, type, n0[0], add);
		}
		// If the target's bool is represented as 0/-1, prefer to make this 'add 0/-1'
		// rather than 'sub 0/1' (the sext should get folded).
		// sub X, (zext i1 Y) --> add X, (sext i1 Y)
		if ((n1.Opcode == ISD.ZERO_EXTEND) && (n1[0].ScalarBits == 1) && (mTLI.GetBooleanContents(type) == BooleanContent.ZeroOrNegativeOne))
		{
			let sExt = mDAG.GetNode(ISD.SIGN_EXTEND, loc, type, n1[0]);
			return mDAG.GetNode(ISD.ADD, loc, type, n0, sExt);
		}
		// fold B = sra (A, size(A)-1); sub (xor (A, B), B) -> (abs A)
		if ((!mLegalOperations || HasOperation(ISD.ABS, type)) && SDMatch(n1, m_Sra(m_Value(ref a), m_SpecificInt((uint64)(bitWidth - 1)))) &&
			SDMatch(n0, m_Xor(m_Specific(a), m_Specific(n1))))
			return mDAG.GetNode(ISD.ABS, loc, type, a);
		// If the relocation model supports it, consider symbol offsets.
		if (let ga = n0.mNode as GlobalAddressSDNode)
		{
			if (!mLegalOperations && mTLI.IsOffsetFoldingLegal(ga))
			{
				// fold (sub Sym+c1, Sym+c2) -> c1-c2
				if (let gb = n1.mNode as GlobalAddressSDNode)
				{
					if (ga.mGlobal == gb.mGlobal)
						return mDAG.GetConstant(((uint64)ga.mOffset) - (uint64)gb.mOffset, loc, type);
				}
			}
		}
		// sub X, (sextinreg Y i1) -> add X, (and Y 1)
		if (n1.Opcode == ISD.SIGN_EXTEND_INREG)
		{
			let tn = (VTSDNode)n1[1].mNode;
			if (tn.mVT == MVT.i1)
			{
				let zExt = mDAG.GetNode(ISD.AND, loc, type, n1[0], mDAG.GetConstant(1, loc, type));
				return mDAG.GetNode(ISD.ADD, loc, type, n0, zExt);
			}
		}
		// canonicalize (sub X, (vscale * C)) to (add X, (vscale * -C))
		if ((n1.Opcode == ISD.VSCALE) && n1.HasOneUse)
		{
			let intVal = n1.GetConstantOperandAPInt(0);
			return mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetVScale(loc, type, -intVal));
		}
		// canonicalize (sub X, step_vector(C)) to (add X, step_vector(-C))
		if ((n1.Opcode == ISD.STEP_VECTOR) && n1.HasOneUse)
		{
			let newStep = -n1.GetConstantOperandAPInt(0);
			return mDAG.GetNode(ISD.ADD, loc, type, n0, mDAG.GetStepVector(loc, type, newStep));
		}
		// Prefer an add for more folding potential and possibly better codegen:
		// sub N0, (lshr N10, width-1) --> add N0, (ashr N10, width-1)
		if (!mLegalOperations && (n1.Opcode == ISD.SRL) && n1.HasOneUse)
		{
			let shAmt = n1[1];
			let shAmtC = SDPattern.IsConstOrConstSplat(shAmt);
			if ((shAmtC != null) && (shAmtC.APIntValue == ((uint64)(bitWidth - 1))))
			{
				let sra = mDAG.GetNode(ISD.SRA, loc, type, n1[0], shAmt);
				return mDAG.GetNode(ISD.ADD, loc, type, n0, sra);
			}
		}
		// As with the previous fold, prefer add for more folding potential.
		// Subtracting SMIN/0 is the same as adding SMIN/0:
		// N0 - (X << BW-1) --> N0 + (X << BW-1)
		if (n1.Opcode == ISD.SHL)
		{
			let shlC = SDPattern.IsConstOrConstSplat(n1[1]);
			if ((shlC != null) && (shlC.APIntValue == ((uint64)(bitWidth - 1))))
				return mDAG.GetNode(ISD.ADD, loc, type, n1, n0);
		}
		// (sub (usubo_carry X, 0, Carry), Y) -> (usubo_carry X, Y, Carry)
		if ((n0.Opcode == ISD.USUBO_CARRY) && SDPattern.IsNullConstant(n0[1]) && (n0.mResNo == 0) && n0.HasOneUse)
			return mDAG.GetNode(ISD.USUBO_CARRY, loc, n0.mNode.mTypes, n0[0], n1, n0[2]);
		if (mTLI.IsOperationLegalOrCustom(ISD.UADDO_CARRY, type))
		{
			// (sub Carry, X)  ->  (uaddo_carry (sub 0, X), 0, Carry)
			let carry = GetAsCarry(mTLI, n0);
			if (carry.IsValid)
			{
				let x = n1;
				let zero = mDAG.GetConstant(0, loc, type);
				let negX = mDAG.GetNode(ISD.SUB, loc, type, zero, x);
				return mDAG.GetNode(ISD.UADDO_CARRY, loc, mDAG.GetVTList(type, carry.Type), negX, zero, carry);
			}
		}
		// If there's no chance of borrowing from adjacent bits, then sub is xor:
		// sub C0, X --> xor X, C0
		let c0 = SDPattern.IsConstOrConstSplat(n0);
		if (c0 != null)
		{
			if (!c0.IsOpaque)
			{
				let c0Val = c0.APIntValue;
				let maybeOnes = ~mDAG.ComputeKnownBits(n1).mZero;
				if ((c0Val - maybeOnes) == (c0Val ^ maybeOnes))
					return mDAG.GetNode(ISD.XOR, loc, type, n1, n0);
			}
		}
		// smax(a,b) - smin(a,b) --> abds(a,b)
		if ((!mLegalOperations || HasOperation(ISD.ABDS, type)) && SDMatch(n0, m_SMaxLike(m_Value(ref a), m_Value(ref b))) &&
			SDMatch(n1, m_SMinLike(m_Specific(a), m_Specific(b))))
			return mDAG.GetNode(ISD.ABDS, loc, type, a, b);
		// smin(a,b) - smax(a,b) --> neg(abds(a,b))
		if (HasOperation(ISD.ABDS, type) && SDMatch(n0, m_SMinLike(m_Value(ref a), m_Value(ref b))) && SDMatch(n1, m_SMaxLike(m_Specific(a), m_Specific(b))))
			return mDAG.GetNegative(mDAG.GetNode(ISD.ABDS, loc, type, a, b), loc, type);
		// umax(a,b) - umin(a,b) --> abdu(a,b)
		if ((!mLegalOperations || HasOperation(ISD.ABDU, type)) && SDMatch(n0, m_UMaxLike(m_Value(ref a), m_Value(ref b))) &&
			SDMatch(n1, m_UMinLike(m_Specific(a), m_Specific(b))))
			return mDAG.GetNode(ISD.ABDU, loc, type, a, b);
		// umin(a,b) - umax(a,b) --> neg(abdu(a,b))
		if (HasOperation(ISD.ABDU, type) && SDMatch(n0, m_UMinLike(m_Value(ref a), m_Value(ref b))) && SDMatch(n1, m_UMaxLike(m_Specific(a), m_Specific(b))))
			return mDAG.GetNegative(mDAG.GetNode(ISD.ABDU, loc, type, a, b), loc, type);
		return default;
	}

	SDValue VisitSUBSAT(SDNode n)
	{
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		let isSigned = opcode == ISD.SSUBSAT;
		SDLoc loc = n;
		// fold (sub_sat x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (sub_sat x, x) -> 0
		if (n0 == n1)
			return mDAG.GetConstant(0, loc, type);
		// fold (sub_sat c1, c2) -> c3
		let c = mDAG.FoldConstantArithmetic(opcode, loc, type, scope SDValue[](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
			// fold (sub_sat x, 0) -> x, vector edition
			if (SDPattern.IsConstantSplatVectorAllZeros(n1.mNode))
				return n0;
		}
		// fold (sub_sat x, 0) -> x
		if (SDPattern.IsNullConstant(n1))
			return n0;
		// If it cannot overflow, transform into an sub.
		if (mDAG.WillNotOverflowSub(isSigned, n0, n1))
			return mDAG.GetNode(ISD.SUB, loc, type, n0, n1);
		return default;
	}

	SDValue VisitSUBC(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		SDLoc loc = n;
		// If the flag result is dead, turn this into an SUB.
		if (!n.HasAnyUseOfValue(1))
			return CombineTo(n, mDAG.GetNode(ISD.SUB, loc, type, n0, n1), mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		// fold (subc x, x) -> 0 + no borrow
		if (n0 == n1)
			return CombineTo(n, mDAG.GetConstant(0, loc, type), mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		// fold (subc x, 0) -> x + no borrow
		if (SDPattern.IsNullConstant(n1))
			return CombineTo(n, n0, mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		// Canonicalize (sub -1, x) -> ~x, i.e. (xor x, -1) + no borrow
		if (SDPattern.IsAllOnesConstant(n0))
			return CombineTo(n, mDAG.GetNode(ISD.XOR, loc, type, n1, n0), mDAG.GetNode(ISD.CARRY_FALSE, loc, MVT.Glue));
		return default;
	}

	SDValue VisitSUBO(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n0.Type;
		let isSigned = ISD.SSUBO == n.mOpcode;
		let carryVT = n.GetType(1);
		SDLoc loc = n;
		// If the flag result is dead, turn this into an SUB.
		if (!n.HasAnyUseOfValue(1))
			return CombineTo(n, mDAG.GetNode(ISD.SUB, loc, type, n0, n1), mDAG.GetUndef(carryVT));
		// fold (subo x, x) -> 0 + no borrow
		if (n0 == n1)
			return CombineTo(n, mDAG.GetConstant(0, loc, type), mDAG.GetConstant(0, loc, carryVT));
		// fold (subox, c) -> (addo x, -c)
		let n1c = GetAsNonOpaqueConstant(n1);
		if (n1c != null)
		{
			if (isSigned && !n1c.IsMinSignedValue)
				return mDAG.GetNode(ISD.SADDO, loc, n.mTypes, n0, mDAG.GetConstant(-n1c.APIntValue, loc, type));
		}
		// fold (subo x, 0) -> x + no borrow
		if (SDPattern.IsNullOrNullSplat(n1))
			return CombineTo(n, n0, mDAG.GetConstant(0, loc, carryVT));
		// If it cannot overflow, transform into an sub.
		if (mDAG.WillNotOverflowSub(isSigned, n0, n1))
			return CombineTo(n, mDAG.GetNode(ISD.SUB, loc, type, n0, n1), mDAG.GetConstant(0, loc, carryVT));
		// Canonicalize (usubo -1, x) -> ~x, i.e. (xor x, -1) + no borrow
		if (!isSigned && SDPattern.IsAllOnesOrAllOnesSplat(n0))
			return CombineTo(n, mDAG.GetNode(ISD.XOR, loc, type, n1, n0), mDAG.GetConstant(0, loc, carryVT));
		return default;
	}

	SDValue VisitSUBE(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let carryIn = n[2];
		// fold (sube x, y, false) -> (subc x, y)
		if (carryIn.Opcode == ISD.CARRY_FALSE)
			return mDAG.GetNode(ISD.SUBC, n, n.mTypes, n0, n1);
		return default;
	}

	SDValue VisitUSUBOCARRY(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let carryIn = n[2];
		// fold (usubo_carry x, y, false) -> (usubo x, y)
		if (SDPattern.IsNullConstant(carryIn))
		{
			if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.USUBO, n.GetType(0)))
				return mDAG.GetNode(ISD.USUBO, n, n.mTypes, n0, n1);
		}
		return default;
	}

	SDValue VisitSSUBOCARRY(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let carryIn = n[2];
		// fold (ssubo_carry x, y, false) -> (ssubo x, y)
		if (SDPattern.IsNullConstant(carryIn))
		{
			if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.SSUBO, n.GetType(0)))
				return mDAG.GetNode(ISD.SSUBO, n, n.mTypes, n0, n1);
		}
		return default;
	}

	/// Notice that "mulfix" can be any of SMULFIX, SMULFIXSAT, UMULFIX and
	/// UMULFIXSAT here.
	SDValue VisitMULFIX(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let scale = n[2];
		let type = n0.Type;
		// fold (mulfix x, undef, scale) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, n, type);
		// Canonicalize constant to RHS (vector doesn't have to splat)
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return mDAG.GetNode(n.mOpcode, n, type, n1, n0, scale);
		// fold (mulfix x, 0, scale) -> 0
		if (SDPattern.IsNullConstant(n1))
			return mDAG.GetConstant(0, n, type);
		return default;
	}

	SDValue VisitMUL(SDNode n, bool isVP = false)
	{
		let n0 = n[0];
		var n1 = n[1];
		let type = n0.Type;
		int bitWidth = type.ScalarBits;
		SDLoc loc = n;
		let useVP = isVP;
		let matcher = MatchContext(mDAG, n, isVP);
		// fold (mul x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return mDAG.GetConstant(0, loc, type);
		// fold (mul c1, c2) -> c1*c2
		let c = mDAG.FoldConstantArithmetic(ISD.MUL, loc, type, scope SDValue[](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS (vector doesn't have to splat)
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n0) && !mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			return matcher.GetNode(ISD.MUL, loc, type, n1, n0);
		var n1IsConst = false;
		var n1IsOpaqueConst = false;
		APInt constValue1 = default;
		// fold vector ops
		if (type.IsVector)
		{
			// TODO: Change this to use SimplifyVBinOp when it supports VP op.
			if (!useVP)
			{
				let foldedVOp = SimplifyVBinOp(n, loc);
				if (foldedVOp.IsValid)
					return foldedVOp;
			}
			n1IsConst = SDPattern.IsConstantSplatVector(n1.mNode, out constValue1);
		}
		else
		{
			n1IsConst = n1.mNode is ConstantSDNode;
			if (n1IsConst)
			{
				constValue1 = n1.mNode.AsAPIntValue;
				n1IsOpaqueConst = ((ConstantSDNode)n1.mNode).IsOpaque;
			}
		}
		// fold (mul x, 0) -> 0
		if (n1IsConst && constValue1.IsZero)
			return n1;
		// fold (mul x, 1) -> x
		if (n1IsConst && constValue1.IsOne)
			return n0;
		if (!useVP)
		{
			let newSel = FoldBinOpIntoSelect(n);
			if (newSel.IsValid)
				return newSel;
		}
		// fold (mul x, -1) -> 0-x
		if (n1IsConst && constValue1.IsAllOnes)
			return matcher.GetNode(ISD.SUB, loc, type, mDAG.GetConstant(0, loc, type), n0);
		// fold (mul x, (1 << c)) -> x << c
		if (IsConstantOrConstantVector(n1, true) && (!type.IsVector || (mLevel <= CombineLevel.AfterLegalizeVectorOps)))
		{
			let logBase2 = BuildLogBase2(n1, loc);
			if (logBase2.IsValid)
			{
				let shiftVT = GetShiftAmountTy(n0.Type);
				let trunc = mDAG.GetZExtOrTrunc(logBase2, loc, shiftVT);
				SDNodeFlags flags = default;
				flags = flags.With(.NoUnsignedWrap, n.mFlags.Has(.NoUnsignedWrap));
				// TODO: Preserve setNoSignedWrap if LogBase2 isn't BitWidth - 1.
				return matcher.GetNode(ISD.SHL, loc, type, n0, trunc, flags);
			}
		}
		// fold (mul x, -(1 << c)) -> -(x << c) or (-x) << c
		if (n1IsConst && !n1IsOpaqueConst && constValue1.IsNegatedPowerOf2)
		{
			let log2Val = (-constValue1).LogBase2;
			// FIXME: If the input is something that is easily negated (e.g. a
			// single-use add), we should put the negate there.
			return matcher.GetNode(ISD.SUB, loc, type, mDAG.GetConstant(0, loc, type), matcher.GetNode(ISD.SHL, loc, type, n0,
				mDAG.GetShiftAmountConstant((uint64)log2Val, type, loc)));
		}
		// Attempt to reuse an existing umul_lohi/smul_lohi node, but only if the
		// hi result is in use in case we hit this mid-legalization.
		if (!useVP)
		{
			for (let loHiOpc in int32[?](ISD.UMUL_LOHI, ISD.SMUL_LOHI))
			{
				if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(loHiOpc, type))
				{
					let loHiVT = mDAG.GetVTList(type, type);
					// TODO: Can we match commutable operands with getNodeIfExists?
					let loHi = mDAG.GetNodeIfExists(loHiOpc, loHiVT, scope SDValue[](n0, n1));
					if (loHi != null)
					{
						if (loHi.HasAnyUseOfValue(1))
							return SDValue(loHi, 0);
					}
					let loHi = mDAG.GetNodeIfExists(loHiOpc, loHiVT, scope SDValue[](n1, n0));
					if (loHi != null)
					{
						if (loHi.HasAnyUseOfValue(1))
							return SDValue(loHi, 0);
					}
				}
			}
		}
		// Try to transform:
		// (1) multiply-by-(power-of-2 +/- 1) into shift and add/sub.
		// mul x, (2^N + 1) --> add (shl x, N), x
		// mul x, (2^N - 1) --> sub (shl x, N), x
		// Examples: x * 33 --> (x << 5) + x
		//           x * 15 --> (x << 4) - x
		//           x * -33 --> -((x << 5) + x)
		//           x * -15 --> -((x << 4) - x) ; this reduces --> x - (x << 4)
		// (2) multiply-by-(power-of-2 +/- power-of-2) into shifts and add/sub.
		// mul x, (2^N + 2^M) --> (add (shl x, N), (shl x, M))
		// mul x, (2^N - 2^M) --> (sub (shl x, N), (shl x, M))
		// Examples: x * 0x8800 --> (x << 15) + (x << 11)
		//           x * 0xf800 --> (x << 16) - (x << 11)
		//           x * -0x8800 --> -((x << 15) + (x << 11))
		//           x * -0xf800 --> -((x << 16) - (x << 11)) ; (x << 11) - (x << 16)
		if (!useVP && n1IsConst && mTLI.DecomposeMulByConstant(mDAG.mContext, type, n1))
		{
			// TODO: We could handle more general decomposition of any constant by
			//       having the target set a limit on number of ops and making a
			//       callback to determine that sequence (similar to sqrt expansion).
			int32 mathOp = ISD.DELETED_NODE;
			var mulC = constValue1.Abs();
			// The constant `2` should be treated as (2^0 + 1).
			int tZeros = (mulC == 2) ? 0 : mulC.CountTrailingZeros();
			mulC.LshrInPlace(tZeros);
			if ((mulC - 1).IsPowerOf2)
				mathOp = ISD.ADD;
			else if ((mulC + 1).IsPowerOf2)
				mathOp = ISD.SUB;
			if (mathOp != ISD.DELETED_NODE)
			{
				var shAmt = (mathOp == ISD.ADD) ? (mulC - 1).LogBase2 : (mulC + 1).LogBase2;
				shAmt += tZeros;
				let shl = mDAG.GetNode(ISD.SHL, loc, type, n0, mDAG.GetConstant((uint64)shAmt, loc, type));
				var r = (tZeros != 0) ? mDAG.GetNode(mathOp, loc, type, shl, mDAG.GetNode(ISD.SHL, loc, type, n0, mDAG.GetConstant((uint64)tZeros, loc, type))) :
					mDAG.GetNode(mathOp, loc, type, shl, n0);
				if (constValue1.IsNegative)
					r = mDAG.GetNegative(r, loc, type);
				return r;
			}
		}
		// (mul (shl X, c1), c2) -> (mul X, c2 << c1)
		if (SDContextMatch(n0, matcher, m_Opc(ISD.SHL)))
		{
			let n01 = n0[1];
			let c3 = mDAG.FoldConstantArithmetic(ISD.SHL, loc, type, SDValue[?](n1, n01));
			if (c3.IsValid)
				return mDAG.GetNode(ISD.MUL, loc, type, n0[0], c3);
		}
		// Change (mul (shl X, C), Y) -> (shl (mul X, Y), C) when the shift has one
		// use.
		{
			SDValue sh = default;
			SDValue y = default;
			// Check for both (mul (shl X, C), Y)  and  (mul Y, (shl X, C)).
			if (SDContextMatch(n0, matcher, m_OneUse(m_Opc(ISD.SHL))) && IsConstantOrConstantVector(n0[1]))
			{
				sh = n0;
				y = n1;
			}
			else if (SDContextMatch(n1, matcher, m_OneUse(m_Opc(ISD.SHL))) && IsConstantOrConstantVector(n1[1]))
			{
				sh = n1;
				y = n0;
			}
			if (sh.mNode != null)
			{
				let mul = matcher.GetNode(ISD.MUL, loc, type, sh[0], y);
				return matcher.GetNode(ISD.SHL, loc, type, mul, sh[1]);
			}
		}
		// fold (mul (add x, c1), c2) -> (add (mul x, c2), c1*c2)
		if (SDContextMatch(n0, matcher, m_Opc(ISD.ADD)) && IsConstantOrConstantVector(n1) && IsConstantOrConstantVector(n0[1]) &&
			IsMulAddWithConstProfitable(n, n0, n1))
			return matcher.GetNode(ISD.ADD, loc, type, matcher.GetNode(ISD.MUL, n0, type, n0[0], n1), matcher.GetNode(ISD.MUL, n1, type, n0[1], n1));
		// Fold (mul (vscale * C0), C1) to (vscale * (C0 * C1)).
		let nc1 = SDPattern.IsConstOrConstSplat(n1);
		if (!useVP && (n0.Opcode == ISD.VSCALE) && (nc1 != null))
		{
			let c0 = n0.GetConstantOperandAPInt(0);
			let c1 = nc1.APIntValue;
			return mDAG.GetVScale(loc, type, c0 * c1);
		}
		// Fold (mul step_vector(C0), C1) to (step_vector(C0 * C1)).
		APInt mulVal = default;
		if (!useVP && (n0.Opcode == ISD.STEP_VECTOR) && SDPattern.IsConstantSplatVector(n1.mNode, out mulVal))
		{
			let c0 = n0.GetConstantOperandAPInt(0);
			let newStep = c0 * mulVal;
			return mDAG.GetStepVector(loc, type, newStep);
		}
		// Fold Y = sra (X, size(X)-1); mul (or (Y, 1), X) -> (abs X)
		SDValue x = default;
		if (!useVP && (!mLegalOperations || HasOperation(ISD.ABS, type)) &&
			SDContextMatch(SDValue(n, 0), matcher, m_Mul(m_Or(m_Sra(m_Value(ref x), m_SpecificInt((uint64)(bitWidth - 1))), m_One()), m_Deferred(ref x))))
			return matcher.GetNode(ISD.ABS, loc, type, x);
		// Fold ((mul x, 0/undef) -> 0,
		//       (mul x, 1) -> x) -> x)
		// -> and(x, mask)
		// We can replace vectors with '0' and '1' factors with a clearing mask.
		if (type.IsFixedLengthVector)
		{
			let numElts = type.Count;
			let clearMask = scope List<bool>();
			clearMask.Reserve(numElts);
			bool IsClearMask(ConstantSDNode v)
			{
				if ((v == null) || v.IsZero)
				{
					clearMask.Add(true);
					return true;
				}
				clearMask.Add(false);
				return v.IsOne;
			}
			if ((!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.AND, type)) && SDPattern.MatchUnaryPredicate(n1, scope => IsClearMask, true))
			{
				let legalSVT = n1[0].Type;
				let zero = mDAG.GetConstant(0, loc, legalSVT);
				let allOnes = mDAG.GetAllOnesConstant(loc, legalSVT);
				let mask = scope List<SDValue>()..Resize(numElts, allOnes);
				for (int i = 0; i != numElts; i++)
				{
					if (clearMask[i])
						mask[i] = zero;
				}
				return mDAG.GetNode(ISD.AND, loc, type, n0, mDAG.GetBuildVector(type, loc, mask));
			}
		}
		// reassociate mul
		// TODO: Change reassociateOps to support vp ops.
		if (!useVP)
		{
			let rmul = ReassociateOps(ISD.MUL, loc, n0, n1, n.mFlags);
			if (rmul.IsValid)
				return rmul;
		}
		// Fold mul(vecreduce(x), vecreduce(y)) -> vecreduce(mul(x, y))
		// TODO: Change reassociateReduction to support vp ops.
		if (!useVP)
		{
			let sd = ReassociateReduction(ISD.VECREDUCE_MUL, ISD.MUL, loc, type, n0, n1);
			if (sd.IsValid)
				return sd;
		}
		// Simplify the operands using demanded-bits information.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}
}
