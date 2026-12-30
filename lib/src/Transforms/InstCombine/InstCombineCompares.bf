// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineCompares.cpp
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
	/// Compute Result = In1+In2, returning true if the result overflowed for this
	/// type.
	static bool AddWithOverflow(ref APInt result, APInt in1, APInt in2, bool isSigned = false)
	{
		bool overflow = false;
		if (isSigned)
			result = in1.SAddOv(in2, out overflow);
		else
			result = in1.UAddOv(in2, out overflow);

		return overflow;
	}

	/// Compute Result = In1-In2, returning true if the result overflowed for this
	/// type.
	static bool SubWithOverflow(ref APInt result, APInt in1, APInt in2, bool isSigned = false)
	{
		bool overflow = false;
		if (isSigned)
			result = in1.SSubOv(in2, out overflow);
		else
			result = in1.USubOv(in2, out overflow);

		return overflow;
	}

	/// Given an icmp instruction, return true if any use of this comparison is a
	/// branch on sign bit comparison.
	static bool HasBranchUse(CmpInst inst)
	{
		for (let u in inst.Users)
		{
			if (IsBranchInst(u))
				return true;
		}
		return false;
	}

	/// Returns true if the exploded icmp can be expressed as a signed comparison
	/// to zero and updates the predicate accordingly.
	/// The signedness of the comparison is preserved.
	/// TODO: Refactor with decomposeBitTestICmp()?
	static bool IsSignTest(ref CmpPredicate pred, APInt c)
	{
		if (!pred.IsSigned)
			return false;

		if (c.IsZero)
			return !pred.IsEquality;

		if (c.IsOne)
		{
			if (pred == .ISLT)
			{
				pred = .ISLE;
				return true;
			}
		}
		else if (c.IsAllOnes)
		{
			if (pred == .ISGT)
			{
				pred = .ISGE;
				return true;
			}
		}

		return false;
	}

	/// Returns true if we can rewrite Start as a GEP with pointer Base
	/// and some integer offset. The nodes that need to be re-written
	/// for this transformation will be added to Explored.
	static bool CanRewriteGEPAsOffset(Value start, Value baseValue, ref GEPNoWrapFlags nw, DataLayout dl, SetVector<Value> explored)
	{
		let workList = scope List<Value>()..AddRepeated(1, start);
		explored.Add(baseValue);

		// The following traversal gives us an order which can be used
		// when doing the final transformation. Since in the final
		// transformation we create the PHI replacement instructions first,
		// we don't have to get them in any particular order.
		//
		// However, for other instructions we will have to traverse the
		// operands of an instruction first, which means that we have to
		// do a post-order traversal.
		while (!workList.IsEmpty)
		{
			let phIs = scope SetVector<PHINode>();

			while (!workList.IsEmpty)
			{
				if (explored.Count >= 100)
					return false;

				let v = workList.Back;

				if (explored.Contains(v))
				{
					workList.PopBack();
					continue;
				}

				if ((!(v is GetElementPtrInst)) && (!(v is PHINode)))
				{
					// We've found some value that we can't explore which is different from
					// the base. Therefore we can't do this transformation.
					return false;
				}

				if (let gep = AsGEPOperator(v))
				{
					// Only allow inbounds GEPs with at most one variable offset.
					int numVariable = 0;
					for (let index in gep.Indices)
						numVariable += (index is ConstantInt) ? 0 : 1;
					if (!gep.IsInBounds || (numVariable > 1))
						return false;

					nw = nw.IntersectForOffsetAdd(gep.GEPFlags);
					if (!explored.Contains(gep.GetOperand(0)))
						workList.Add(gep.GetOperand(0));
				}

				if (workList.Back == v)
				{
					workList.PopBack();
					// We've finished visiting this node, mark it as such.
					explored.Add(v);
				}

				if (let pn = v as PHINode)
				{
					// We cannot transform PHIs on unsplittable basic blocks.
					if (pn.mParent.Terminator is CatchSwitchInst)
						return false;
					explored.Add(pn);
					phIs.Add(pn);
				}
			}

			// Explore the PHI nodes further.
			for (let pn in phIs)
			{
				for (let op in pn.IncomingValues)
				{
					if (!explored.Contains(op))
						workList.Add(op);
				}
			}
		}

		// Upstream looks here for PHI users of the transformed instructions in the same
		// block, but its test casts the used value and not the user. So it rejects
		// nothing, and there is nothing to do.
		return true;
	}

	// Sets the appropriate insert point on Builder where we can add
	// a replacement Instruction for V (if that is possible).
	static void SetInsertionPoint(FoldingBuilder builder, Value v, bool before = true)
	{
		if (let phi = v as PHINode)
		{
			let parent = phi.mParent;
			builder.SetInsertPoint(parent, parent.FirstInsertionPt);
			return;
		}
		if (var inst = v as Instruction)
		{
			if (!before)
				inst = inst.mNext;
			builder.SetInsertPoint(inst);
			return;
		}
		if (let a = v as Argument)
		{
			// Set the insertion point in the entry block.
			var entry = a.mFunc.mFirst;
			builder.SetInsertPoint(entry, entry.FirstInsertionPt);
			return;
		}
		// Otherwise, this is a constant and we don't need to set a new
		// insertion point.
	}

	/// Returns a re-written value of Start as an indexed GEP using Base as a
	/// pointer.
	static Value RewriteGEPAsOffset(Value start, Value baseValue, GEPNoWrapFlags nw, DataLayout dl, SetVector<Value> explored, InstCombiner ic)
	{
		// Perform all the substitutions. This is a bit tricky because we can
		// have cycles in our use-def chains.
		// 1. Create the PHI nodes without any incoming values.
		// 2. Create all the other values.
		// 3. Add the edges for the PHI nodes.
		// 4. Emit GEPs to get the original pointers.
		// 5. Remove the original instructions.
		let indexType = baseValue.Context.GetInt(dl.IndexBits(start.mType.AddressSpace));

		let newInsts = scope Dictionary<Value, Value>();
		newInsts[baseValue] = Constant.NullValue(indexType);

		// Create the new PHI nodes, without adding any incoming values.
		for (let val in explored)
		{
			if (val == baseValue)
				continue;
			// Create empty phi nodes. This avoids cyclic dependencies when creating
			// the remaining instructions.
			if (let phi = val as PHINode)
				{
				let newPhi = PHINode.Create(indexType, scope $"{phi.Name}.idx");
				InsertNamed(newPhi, phi.mParent, phi);
				newInsts[phi] = newPhi;
			}
		}
		var builder = scope FoldingBuilder(baseValue.Context);

		// Create all the other instructions.
		for (let val in explored)
		{
			if (newInsts.ContainsKey(val))
				continue;

			if (let gep = AsGEPOperator(val))
			{
				SetInsertionPoint(builder, gep);
				let op = newInsts[gep.GetOperand(0)];
				let offsetV = GEPOffsets.Emit(builder, dl, gep);
				if ((op is ConstantInt) && ((ConstantInt)op).mValue.IsZero)
					newInsts[gep] = offsetV;
				else
					newInsts[gep] = builder.CreateAdd(op, offsetV, scope $"{gep.GetOperand(0).Name}.add", nw.HasNoUnsignedWrap,
						nw.HasNoUnsignedSignedWrap);
				continue;
			}
			if (val is PHINode)
				continue;

			Runtime.FatalError("Unexpected instruction type");
		}

		// Add the incoming values to the PHI nodes.
		for (let val in explored)
		{
			if (val == baseValue)
				continue;
			// All the instructions have been created, we can now add edges to the
			// phi nodes.
			if (let phi = val as PHINode)
			{
				let newPhi = (PHINode)newInsts[phi];
				for (int i = 0, int end = phi.NumIncoming; i < end; i++)
				{
					var newIncoming = phi.GetIncomingValue(i);

					if (newInsts.TryGetValue(newIncoming, let rewritten))
						newIncoming = rewritten;

					newPhi.AddIncoming(newIncoming, phi.GetIncomingBlock(i));
				}
			}
		}

		for (let val in explored)
		{
			if (val == baseValue)
				continue;

			SetInsertionPoint(builder, val, false);
			// Create GEP for external users.
			let newVal = builder.CreateGEP(builder.mContext.Int8Type, baseValue, scope Value[](newInsts[val]), scope $"{val.Name}.ptr", nw);
			ic.ReplaceInstUsesWith((Instruction)val, newVal);
			// Add old instruction to worklist for DCE. We don't directly remove it
			// here because the original compare is one of the users.
			ic.AddToWorklist((Instruction)val);
		}

		return newInsts[start];
	}

	/// Converts (CMP GEPLHS, RHS) if this change would make RHS a constant.
	/// We can look through PHIs, GEPs and casts in order to determine a common base
	/// between GEPLHS and RHS.
	static Instruction TransformToIndexedCompare(User geplhs, Value rhs, SameSignPredicate cond, DataLayout dl, InstCombiner ic)
	{
		// FIXME: Support vector of pointers.
		if (geplhs.mType.IsVector)
			return null;

		if (!geplhs.HasAllConstantIndices)
			return null;

		var offset = APInt(dl.IndexBits(geplhs.mType.AddressSpace), 0);
		let ptrBase = geplhs.StripAndAccumulateConstantOffsets(dl, ref offset, false);

		// Bail if we looked through addrspacecast.
		if (ptrBase.mType != geplhs.mType)
			return null;

		// The set of nodes that will take part in this transformation.
		let nodes = scope SetVector<Value>();
		var nw = geplhs.GEPFlags;
		if (!CanRewriteGEPAsOffset(rhs, ptrBase, ref nw, dl, nodes))
			return null;

		// We know we can re-write this as
		//  ((gep Ptr, OFFSET1) cmp (gep Ptr, OFFSET2)
		// Since we've only looked through inbouds GEPs we know that we
		// can't have overflow on either side. We can therefore re-write
		// this as:
		//   OFFSET1 cmp OFFSET2
		let newRHS = RewriteGEPAsOffset(rhs, ptrBase, nw, dl, nodes, ic);

		// RewriteGEPAsOffset has replaced RHS and all of its uses with a re-written
		// GEP having PtrBase as the pointer base, and has returned in NewRHS the
		// offset. Since Index is the offset of LHS to the base pointer, we will now
		// compare the offsets instead of comparing the pointers.
		return CmpInst.Create(cond.Signed, ConstantInt.Get(ic.mBuilder.mContext, offset), newRHS);
	}

	/// The caller has matched a pattern of the form:
	///   I = icmp ugt (add (add A, B), CI2), CI1
	/// If this is of the form:
	///   sum = a + b
	///   if (sum+128 >u 255)
	/// Then replace it with llvm.sadd.with.overflow.i8.
	///
	static Instruction ProcessUGTADDCSTADD(CmpInst inst, Value a, Value b, ConstantInt ci2, ConstantInt ci1, InstCombiner ic)
	{
		// The transformation we're trying to do here is to transform this into an
		// llvm.sadd.with.overflow.  To do this, we have to replace the original add
		// with a narrower add, and discard the add-with-constant that is part of the
		// range check (if we can't eliminate it, this isn't profitable).
		// In order to eliminate the add-with-constant, the compare can be its only
		// use.
		let addWithCst = (Instruction)inst.GetOperand(0);
		if (!addWithCst.HasOneUse)
			return null;

		// If CI2 is 2^7, 2^15, 2^31, then it might be an sadd.with.overflow.
		if (!ci2.mValue.IsPowerOf2)
			return null;
		int newWidth = ci2.mValue.CountTrailingZeros();
		if ((newWidth != 7) && (newWidth != 15) && (newWidth != 31))
			return null;

		// The width of the new add formed is 1 more than the bias.
		++newWidth;

		// Check to see that CI1 is an all-ones value with NewWidth bits.
		if ((ci1.mValue.Width == newWidth) || (ci1.mValue != APInt.LowBitsSet(ci1.mValue.Width, newWidth)))
			return null;

		// This is only really a signed overflow check if the inputs have been
		// sign-extended; check for that condition. For example, if CI2 is 2^31 and
		// the operands of the add are 64 bits wide, we need at least 33 sign bits.
		if ((ic.ComputeMaxSignificantBits(a, inst) > newWidth) || (ic.ComputeMaxSignificantBits(b, inst) > newWidth))
			return null;

		// In order to replace the original add with a narrower
		// llvm.sadd.with.overflow, the only uses allowed are the add-with-constant
		// and truncates that discard the high bits of the add.  Verify that this is
		// the case.
		let origAdd = (Instruction)addWithCst.GetOperand(0);
		for (let u in origAdd.Users)
		{
			if (u == addWithCst)
				continue;

			// Only accept truncates for now.  We would really like a nice recursive
			// predicate like SimplifyDemandedBits, but which goes downwards the use-def
			// chain to see which bits of a value are actually demanded.  If the
			// original add had another add which was then immediately truncated, we
			// could still do the transformation.
			let ti = AsTruncInst(u);
			if ((ti == null) || (ti.mType.ScalarSizeInBits > (int)newWidth))
				return null;
		}

		// If the pattern matches, truncate the inputs to the narrower type and
		// use the sadd_with_overflow intrinsic to efficiently compute both the
		// result and the overflow bit.
		let newType = origAdd.Context.GetInt(newWidth);
		let f = Intrinsic.Get(IntrinsicID.SaddWithOverflow).Declare(inst.Module, params scope IRType[](newType));

		let builder = ic.mBuilder;

		// Put the new code above the original add, in case there are any uses of the
		// add between the add and the compare.
		builder.SetInsertPoint(origAdd);

		let truncA = builder.CreateTrunc(a, newType, scope $"{a.Name}.trunc");
		let truncB = builder.CreateTrunc(b, newType, scope $"{b.Name}.trunc");
		let call = builder.CreateCall(f, scope Value[](truncA, truncB), "sadd");
		let add = builder.CreateExtractValue(call, 0, "sadd.result");
		let zExt = builder.CreateZExt(add, origAdd.mType);

		// The inner add was the result of the narrow add, zero extended to the
		// wider type.  Replace it with the result computed by the intrinsic.
		ic.ReplaceInstUsesWith(origAdd, zExt);
		ic.EraseInstFromFunction(origAdd);

		// The original icmp gets replaced with the overflow value.
		return ValueIndexInst.CreateExtract(call, 1, "sadd.overflow");
	}

	/// Fold icmp eq/ne (or (xor/sub (X1, X2), xor/sub (X3, X4))), 0.
	static Value FoldICmpOrXorSubChain(CmpInst cmp, Instruction or, FoldingBuilder builder)
	{
		// Are we using xors or subs to bitwise check for a pair or pairs of
		// (in)equalities? Convert to a shorter form that has more potential to be
		// folded even further.
		// ((X1 ^/- X2) || (X3 ^/- X4)) == 0 --> (X1 == X2) && (X3 == X4)
		// ((X1 ^/- X2) || (X3 ^/- X4)) != 0 --> (X1 != X2) || (X3 != X4)
		// ((X1 ^/- X2) || (X3 ^/- X4) || (X5 ^/- X6)) == 0 -->
		// (X1 == X2) && (X3 == X4) && (X5 == X6)
		// ((X1 ^/- X2) || (X3 ^/- X4) || (X5 ^/- X6)) != 0 -->
		// (X1 != X2) || (X3 != X4) || (X5 != X6)
		let cmpValues = scope List<(Value, Value)>();
		let workList = scope List<Value>()..AddRepeated(1, or);

		while (!workList.IsEmpty)
		{
			void MatchOrOperatorArgument(Value orOperatorArgument)
			{
				Value lhs = null;
				Value rhs = null;

				if (Match(orOperatorArgument, m_OneUse(m_Xor(m_Value(ref lhs), m_Value(ref rhs)))))
				{
					cmpValues.Add((lhs, rhs));
					return;
				}

				if (Match(orOperatorArgument, m_OneUse(m_Sub(m_Value(ref lhs), m_Value(ref rhs)))))
				{
					cmpValues.Add((lhs, rhs));
					return;
				}

				workList.Add(orOperatorArgument);
			}

			let currentValue = workList.PopBack();
			Value orOperatorLhs = null;
			Value orOperatorRhs = null;

			if (!Match(currentValue, m_Or(m_Value(ref orOperatorLhs), m_Value(ref orOperatorRhs))))
				return null;

			MatchOrOperatorArgument(orOperatorRhs);
			MatchOrOperatorArgument(orOperatorLhs);
		}

		CmpPredicate pred = cmp.mPredicate;
		Opcode bOpc = (pred == .IEQ) ? Opcode.And : Opcode.Or;
		var lhsCmp = builder.CreateICmp(pred, cmpValues.Back.0, cmpValues.Back.1);

		for (int i = cmpValues.Count - 2; i >= 0; i--)
		{
			let it = cmpValues[i];
			let rhsCmp = builder.CreateICmp(pred, it.0, it.1);
			lhsCmp = builder.CreateBinOp(bOpc, lhsCmp, rhsCmp);
		}

		return lhsCmp;
	}

	/// Fold icmp (shl nuw C2, Y), C.
	static Instruction FoldICmpShlLHSC(CmpInst cmp, Instruction shl, APInt c)
	{
		Value y = null;
		APInt c2 = default;
		if (!Match(shl, m_NUWShl(m_APInt(ref c2), m_Value(ref y))))
			return null;

		let shiftType = shl.mType;
		int typeBits = c.Width;
		CmpPredicate pred = cmp.mPredicate;
		if (cmp.mPredicate.IsUnsigned)
		{
			if (c2.IsZero || c2.UGt(c))
				return null;
			APInt div = default;
			APInt rem = default;
			APInt.UDivRem(c, c2, out div, out rem);
			bool cIsPowerOf2 = rem.IsZero && div.IsPowerOf2;

			// (1 << Y) pred C -> Y pred Log2(C)
			if (!cIsPowerOf2)
			{
				// (1 << Y) <  30 -> Y <= 4
				// (1 << Y) <= 30 -> Y <= 4
				// (1 << Y) >= 30 -> Y >  4
				// (1 << Y) >  30 -> Y >  4
				if (pred == .IULT)
					pred = .IULE;
				else if (pred == .IUGE)
					pred = .IUGT;
			}

			int cLog2 = div.LogBase2;
			return CmpInst.Create(pred, y, ConstantInt.Get(shiftType, (uint64)cLog2));
		}
		else if (cmp.mPredicate.IsSigned && c2.IsOne)
		{
			let bitWidthMinusOne = ConstantInt.Get(shiftType, (uint64)(typeBits - 1));
			// (1 << Y) >  0 -> Y != 31
			// (1 << Y) >  C -> Y != 31 if C is negative.
			if ((pred == .ISGT) && c.SLe(0))
				return CmpInst.Create(.INE, y, bitWidthMinusOne);

			// (1 << Y) <  0 -> Y == 31
			// (1 << Y) <  1 -> Y == 31
			// (1 << Y) <  C -> Y == 31 if C is negative and not signed min.
			// Exclude signed min by subtracting 1 and lower the upper bound to 0.
			if ((pred == .ISLT) && (c - APInt(c.Width, 1)).SLe(0))
				return CmpInst.Create(.IEQ, y, bitWidthMinusOne);
		}

		return null;
	}

	/// Bit (op0 * 2 + op1) of the table is the result for these operands.
	static Value CreateLogicFromTable(int table, Value op0, Value op1, FoldingBuilder builder, bool hasOneUse)
	{
		Constant FoldConstant(bool val)
		{
			var res = val ? builder.mContext.GetBool(true) : builder.mContext.GetBool(false);
			if (op0.mType.IsVector)
				res = ConstantAggregate.Splat(op0.mType.ElementCount, res);
			return res;
		}

		switch (table)
		{
		case 0:
			// 0 0 0 0
			return FoldConstant(false);
		case 1:
			// 0 0 0 1
			return hasOneUse ? builder.CreateNot(builder.CreateOr(op0, op1)) : null;
		case 2:
			// 0 0 1 0
			return hasOneUse ? builder.CreateAnd(builder.CreateNot(op0), op1) : null;
		case 3:
			// 0 0 1 1
			return builder.CreateNot(op0);
		case 4:
			// 0 1 0 0
			return hasOneUse ? builder.CreateAnd(op0, builder.CreateNot(op1)) : null;
		case 5:
			// 0 1 0 1
			return builder.CreateNot(op1);
		case 6:
			// 0 1 1 0
			return builder.CreateXor(op0, op1);
		case 7:
			// 0 1 1 1
			return hasOneUse ? builder.CreateNot(builder.CreateAnd(op0, op1)) : null;
		case 8:
			// 1 0 0 0
			return builder.CreateAnd(op0, op1);
		case 9:
			// 1 0 0 1
			return hasOneUse ? builder.CreateNot(builder.CreateXor(op0, op1)) : null;
		case 10:
			// 1 0 1 0
			return op1;
		case 11:
			// 1 0 1 1
			return hasOneUse ? builder.CreateOr(builder.CreateNot(op0), op1) : null;
		case 12:
			// 1 1 0 0
			return op0;
		case 13:
			// 1 1 0 1
			return hasOneUse ? builder.CreateOr(op0, builder.CreateNot(op1)) : null;
		case 14:
			// 1 1 1 0
			return builder.CreateOr(op0, op1);
		case 15:
			// 1 1 1 1
			return FoldConstant(true);
		default:
			Runtime.FatalError("Invalid Operation");
		}
		return null;
	}

	static Instruction FoldCtpopPow2Test(CmpInst inst, CallBase ctpopLhs, APInt cRhs, FoldingBuilder builder, SimplifyQuery q)
	{
		if (!ctpopLhs.HasOneUse)
			return null;

		// Power of 2 test:
		//    isPow2OrZero : ctpop(X) u< 2
		//    isPow2       : ctpop(X) == 1
		//    NotPow2OrZero: ctpop(X) u> 1
		//    NotPow2      : ctpop(X) != 1
		// If we know any bit of X can be folded to:
		//    IsPow2       : X & (~Bit) == 0
		//    NotPow2      : X & (~Bit) != 0
		CmpPredicate pred = inst.mPredicate;
		if (((inst.mPredicate.IsEquality || (pred == .IUGT)) && cRhs.IsValue(1)) || ((pred == .IULT) && cRhs.IsValue(2)))
		{
			let op = ctpopLhs.GetOperand(0);
			let opKnown = ValueTracking.ComputeKnownBits(op, q.mLayout, q.mAssumptions, q.mContext, q.mTree);
			// No need to check for count > 1, that should be already constant folded.
			if (opKnown.CountMinPopulation == 1)
			{
				let and = builder.CreateAnd(op, Constant.IntegerValue(op.mType, ~opKnown.mOne));
				return CmpInst.Create(((pred == .IEQ) || (pred == .IULT)) ? CmpPredicate.IEQ : CmpPredicate.INE, and, Constant.NullValue(op.mType));
			}
		}

		return null;
	}

	/// Fold an icmp with LLVM intrinsics
	static Instruction FoldICmpIntrinsicWithIntrinsic(CmpInst cmp, FoldingBuilder builder)
	{
		CmpPredicate pred = cmp.mPredicate;
		let op0 = cmp.GetOperand(0);
		let op1 = cmp.GetOperand(1);
		let iiOp0 = AsIntrinsicInst(op0);
		let iiOp1 = AsIntrinsicInst(op1);
		if ((iiOp0 == null) || (iiOp1 == null) || (iiOp0.IntrinsicID != iiOp1.IntrinsicID))
			return null;

		switch (iiOp0.IntrinsicID)
		{
		case .Bswap, .Bitreverse:
			// If both operands are byte-swapped or bit-reversed, just compare the
			// original values.
			return CmpInst.Create(pred, iiOp0.GetOperand(0), iiOp1.GetOperand(0));
		case .Fshl, .Fshr:
			// If both operands are rotated by same amount, just compare the
			// original values.
			if (iiOp0.GetOperand(0) != iiOp0.GetOperand(1))
				break;
			if (iiOp1.GetOperand(0) != iiOp1.GetOperand(1))
				break;
			if (iiOp0.GetOperand(2) == iiOp1.GetOperand(2))
				return CmpInst.Create(pred, iiOp0.GetOperand(0), iiOp1.GetOperand(0));

			// rotate(X, AmtX) == rotate(Y, AmtY)
			//  -> rotate(X, AmtX - AmtY) == Y
			// Do this if either both rotates have one use or if only one has one use
			// and AmtX/AmtY are constants.
			int oneUses = (iiOp0.HasOneUse ? 1 : 0) + (iiOp1.HasOneUse ? 1 : 0);
			if ((oneUses == 2) || ((oneUses == 1) && Match(iiOp0.GetOperand(2), m_ImmConstant()) && Match(iiOp1.GetOperand(2), m_ImmConstant())))
			{
				let subAmt = builder.CreateSub(iiOp0.GetOperand(2), iiOp1.GetOperand(2));
				let combinedRotate = builder.CreateIntrinsic(op0.mType, iiOp0.IntrinsicID,
					scope Value[](iiOp0.GetOperand(0), iiOp0.GetOperand(0), subAmt));
				return CmpInst.Create(pred, iiOp1.GetOperand(0), combinedRotate);
			}
		default:
			break;
		}

		return null;
	}

	static Instruction FoldICmpUSubSatOrUAddSatWithConstant(SameSignPredicate pred, CallBase ii, APInt c, FoldingBuilder builder)
	{
		// This transform may end up producing more than one instruction for the
		// intrinsic, so limit it to one user of the intrinsic.
		if (!ii.HasOneUse)
			return null;

		// Let Y        = [add/sub]_sat(X, C) pred C2
		//     SatVal   = The saturating value for the operation
		//     WillWrap = Whether or not the operation will underflow / overflow
		// => Y = (WillWrap ? SatVal : (X binop C)) pred C2
		// => Y = WillWrap ? (SatVal pred C2) : ((X binop C) pred C2)
		//
		// When (SatVal pred C2) is true, then
		//    Y = WillWrap ? true : ((X binop C) pred C2)
		// => Y = WillWrap || ((X binop C) pred C2)
		// else
		//    Y =  WillWrap ? false : ((X binop C) pred C2)
		// => Y = !WillWrap ?  ((X binop C) pred C2) : false
		// => Y = !WillWrap && ((X binop C) pred C2)
		let op0 = ii.GetOperand(0);
		let op1 = ii.GetOperand(1);

		APInt cOp1 = default;
		// This transform only works when the intrinsic has an integral constant or
		// splat vector as the second operand.
		if (!Match(op1, m_APInt(ref cOp1)))
			return null;

		APInt satVal = default;
		switch (ii.IntrinsicID)
		{
		case .UaddSat:
			satVal = APInt.AllOnes(c.Width);
		case .UsubSat:
			satVal = APInt.Zero(c.Width);
		default:
			Runtime.FatalError("This function only works with usub_sat and uadd_sat for now!");
		}

		// Check (SatVal pred C2)
		bool satValCheck = CmpInst.Compare(satVal, c, pred);

		// !WillWrap.
		var c1 = ConstantRange.MakeExactNoWrapRegion(ii.IntrinsicBinaryOp, cOp1, ii.IntrinsicNoWrapKind);

		// WillWrap.
		if (satValCheck)
			c1 = c1.Inverse();

		var c2 = ConstantRange.MakeExactICmpRegion(pred, c);
		if (ii.IntrinsicBinaryOp == .Add)
			c2 = c2.Sub(ConstantRange(cOp1));
		else
			c2 = c2.Add(ConstantRange(cOp1));

		Opcode combiningOp = satValCheck ? Opcode.Or : Opcode.And;

		ConstantRange? combination = null;
		if (combiningOp == .Or)
			combination = c1.ExactUnionWith(c2);
		else
			combination = c1.ExactIntersectWith(c2);

		if (!combination.HasValue)
			return null;

		CmpPredicate equivPred = default;
		APInt equivInt = default;
		APInt equivOffset = default;

		combination.Value.GetEquivalentICmp(ref equivPred, ref equivInt, ref equivOffset);

		return CmpInst.Create(equivPred, builder.CreateAdd(op0, ConstantInt.Get(op1.mType, equivOffset)), ConstantInt.Get(op1.mType, equivInt));
	}

	static Instruction FoldICmpOfCmpIntrinsicWithConstant(SameSignPredicate pred, CallBase inst, APInt c, FoldingBuilder builder)
	{
		CmpPredicate? newPredicate = null;
		switch (pred.mPredicate)
		{
		case .IEQ, .INE:
			if (c.IsZero)
				newPredicate = pred;
			else if (c.IsOne)
				newPredicate = (pred == CmpPredicate.IEQ) ? CmpPredicate.IUGT : CmpPredicate.IULE;
			else if (c.IsAllOnes)
				newPredicate = (pred == CmpPredicate.IEQ) ? CmpPredicate.IULT : CmpPredicate.IUGE;
		case .ISGT:
			if (c.IsAllOnes)
				newPredicate = .IUGE;
			else if (c.IsZero)
				newPredicate = .IUGT;
		case .ISLT:
			if (c.IsZero)
				newPredicate = .IULT;
			else if (c.IsOne)
				newPredicate = .IULE;
		case .IULT:
			if (c.UGt(1))
				newPredicate = .IUGE;
		case .IUGT:
			if (!c.IsZero && !c.IsAllOnes)
				newPredicate = .IULT;
		default:
			break;
		}

		if (!newPredicate.HasValue)
			return null;

		if (inst.IntrinsicID == .Scmp)
			newPredicate = newPredicate.Value.Signed;
		let lhs = inst.GetOperand(0);
		let rhs = inst.GetOperand(1);
		return CmpInst.Create(newPredicate.Value, lhs, rhs);
	}

	// Returns whether V is a Mask ((X + 1) & X == 0) or ~Mask (-Pow2OrZero)
	static bool IsMaskOrZero(Value v, bool not_, SimplifyQuery q, int depth = 0)
	{
		var depth;
		if (not_ ? Match(v, m_NegatedPower2OrZero()) : Match(v, m_LowBitMaskOrZero()))
			return true;
		if (v.mType.ScalarSizeInBits == 1)
			return true;
		if (depth++ >= cMaxAnalysisRecursionDepth)
			return false;
		Value x = null;
		let inst = v as Instruction;
		if (inst == null)
			return false;
		switch (inst.mOpcode)
		{
		case .ZExt:
			// ZExt(Mask) is a Mask.
			return !not_ && IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .SExt:
			// SExt(Mask) is a Mask.
			// SExt(~Mask) is a ~Mask.
			return IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .And, .Or:
			// Mask0 | Mask1 is a Mask.
			// Mask0 & Mask1 is a Mask.
			// ~Mask0 | ~Mask1 is a ~Mask.
			// ~Mask0 & ~Mask1 is a ~Mask.
			return IsMaskOrZero(inst.GetOperand(1), not_, q, depth) && IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .Xor:
			if (Match(v, m_Not(m_Value(ref x))))
				return IsMaskOrZero(x, !not_, q, depth);

			// (X ^ -X) is a ~Mask
			if (not_)
				return Match(v, m_c_Xor(m_Value(ref x), m_Neg(m_Deferred(ref x))));
			else
			{
				// (X ^ (X - 1)) is a Mask
				return Match(v, m_c_Xor(m_Value(ref x), m_Add(m_Deferred(ref x), m_AllOnes())));
			}
		case .Select:
			// c ? Mask0 : Mask1 is a Mask.
			return IsMaskOrZero(inst.GetOperand(1), not_, q, depth) && IsMaskOrZero(inst.GetOperand(2), not_, q, depth);
		case .Shl:
			// (~Mask) << X is a ~Mask.
			return not_ && IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .LShr:
			// Mask >> X is a Mask.
			return !not_ && IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .AShr:
			// Mask s>> X is a Mask.
			// ~Mask s>> X is a ~Mask.
			return IsMaskOrZero(inst.GetOperand(0), not_, q, depth);
		case .Add:
			// Pow2 - 1 is a Mask.
			if (!not_ && Match(inst.GetOperand(1), m_AllOnes()))
				return ValueTracking.IsKnownToBeAPowerOfTwo(inst.GetOperand(0), q.mLayout, true, q.mAssumptions, q.mContext, q.mTree, depth != 0);
		case .Sub:
			// -Pow2 is a ~Mask.
			if (not_ && Match(inst.GetOperand(0), m_Zero()))
				return ValueTracking.IsKnownToBeAPowerOfTwo(inst.GetOperand(1), q.mLayout, true, q.mAssumptions, q.mContext, q.mTree, depth != 0);
		case .Call:
			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				// min/max(Mask0, Mask1) is a Mask.
				// min/max(~Mask0, ~Mask1) is a ~Mask.
				case .Umax, .Smax, .Umin, .Smin:
					return IsMaskOrZero(ii.GetOperand(1), not_, q, depth) && IsMaskOrZero(ii.GetOperand(0), not_, q, depth);
				// In the context of masks, bitreverse(Mask) == ~Mask
				case .Bitreverse:
					return IsMaskOrZero(ii.GetOperand(0), !not_, q, depth);
				default:
					break;
				}
			}
		default:
			break;
		}
		return false;
	}

	/// Some comparisons can be simplified.
	/// In this case, we are looking for comparisons that look like
	/// a check for a lossy truncation.
	/// Folds:
	///   icmp SrcPred (x & Mask), x    to    icmp DstPred x, Mask
	///   icmp SrcPred (x & ~Mask), ~Mask    to    icmp DstPred x, ~Mask
	///   icmp eq/ne (x & ~Mask), 0     to    icmp DstPred x, Mask
	///   icmp eq/ne (~x | Mask), -1     to    icmp DstPred x, Mask
	/// Where Mask is some pattern that produces all-ones in low bits:
	///    (-1 >> y)
	///    ((-1 << y) >> y)     <- non-canonical, has extra uses
	///   ~(-1 << y)
	///    ((1 << y) + (-1))    <- non-canonical, has extra uses
	/// The Mask can be a constant, too.
	/// For some predicates, the operands are commutative.
	/// For others, x can only be on a specific side.
	static Value FoldICmpWithLowBitMaskedVal(SameSignPredicate pred, Value op0, Value op1, SimplifyQuery q, InstCombiner ic)
	{
		CmpPredicate dstPred = default;
		switch (pred.mPredicate)
		{
		case .IEQ:
			//  x & Mask == x
			//  x & ~Mask == 0
			//  ~x | Mask == -1
			//    ->    x u<= Mask
			//  x & ~Mask == ~Mask
			//    ->    ~Mask u<= x
			dstPred = .IULE;
		case .INE:
			//  x & Mask != x
			//  x & ~Mask != 0
			//  ~x | Mask != -1
			//    ->    x u> Mask
			//  x & ~Mask != ~Mask
			//    ->    ~Mask u> x
			dstPred = .IUGT;
		case .IULT:
			//  x & Mask u< x
			//    -> x u> Mask
			//  x & ~Mask u< ~Mask
			//    -> ~Mask u> x
			dstPred = .IUGT;
		case .IUGE:
			//  x & Mask u>= x
			//    -> x u<= Mask
			//  x & ~Mask u>= ~Mask
			//    -> ~Mask u<= x
			dstPred = .IULE;
		case .ISLT:
			//  x & Mask s< x [iff Mask s>= 0]
			//    -> x s> Mask
			//  x & ~Mask s< ~Mask [iff ~Mask != 0]
			//    -> ~Mask s> x
			dstPred = .ISGT;
		case .ISGE:
			//  x & Mask s>= x [iff Mask s>= 0]
			//    -> x s<= Mask
			//  x & ~Mask s>= ~Mask [iff ~Mask != 0]
			//    -> ~Mask s<= x
			dstPred = .ISLE;
		default:
			// We don't support sgt,sle
			// ult/ugt are simplified to true/false respectively.
			return null;
		}

		Value x = null;
		Value m = null;
		// Put search code in lambda for early positive returns.
		bool IsLowBitMask()
		{
			if (Match(op0, m_c_And(m_Specific(op1), m_Value(ref m))))
			{
				x = op1;
				// Look for: x & Mask pred x
				if (IsMaskOrZero(m, false, q))
					return !pred.IsSigned || (Match(m, m_NonNegative()) || IsKnownNonNegative(m, q));

				// Look for: x & ~Mask pred ~Mask
				if (IsMaskOrZero(x, true, q))
					return !pred.IsSigned || ValueTracking.IsKnownNonZero(x, q);
				return false;
			}
			if (pred.IsEquality && Match(op1, m_AllOnes()) && Match(op0, m_OneUse(m_Or(m_Value(ref x), m_Value(ref m)))))
			{
				bool Check()
				{
					// Look for: ~x | Mask == -1
					if (IsMaskOrZero(m, false, q))
					{
						if (let notX = ic.GetFreelyInverted(x, x.HasOneUse, ic.mBuilder))
						{
							x = notX;
							return true;
						}
					}
					return false;
				}
				if (Check())
					return true;
				Swap!(x, m);
				return Check();
			}
			if (pred.IsEquality && Match(op1, m_Zero()) && Match(op0, m_OneUse(m_And(m_Value(ref x), m_Value(ref m)))))
			{
				bool Check()
				{
					// Look for: x & ~Mask == 0
					if (IsMaskOrZero(m, true, q))
					{
						if (let notM = ic.GetFreelyInverted(m, m.HasOneUse, ic.mBuilder))
						{
							m = notM;
							return true;
						}
					}
					return false;
				}
				if (Check())
					return true;
				Swap!(x, m);
				return Check();
			}
			return false;
		}

		if (!IsLowBitMask())
			return null;

		return ic.mBuilder.CreateICmp(dstPred, x, m);
	}

	/// Some comparisons can be simplified.
	/// In this case, we are looking for comparisons that look like
	/// a check for a lossy signed truncation.
	/// Folds:   (MaskedBits is a constant.)
	///   ((%x << MaskedBits) a>> MaskedBits) SrcPred %x
	/// Into:
	///   (add %x, (1 << (KeptBits-1))) DstPred (1 << KeptBits)
	/// Where  KeptBits = bitwidth(%x) - MaskedBits
	static Value FoldICmpWithTruncSignExtendedVal(CmpInst inst, FoldingBuilder builder)
	{
		SameSignPredicate srcPred = .();
		Value x = null;
		APInt c0 = default;
		APInt c1 = default;
		// FIXME: non-splats, potentially with undef.
		// We are ok with 'shl' having multiple uses, but 'ashr' must be one-use.
		if (!Match(inst, m_c_ICmp(ref srcPred, m_OneUse(m_AShr(m_Shl(m_Value(ref x), m_APInt(ref c0)), m_APInt(ref c1))), m_Deferred(ref x))))
			return null;

		// Potential handling of non-splats: for each element:
		//  * if both are undef, replace with constant 0.
		//    Because (1<<0) is OK and is 1, and ((1<<0)>>1) is also OK and is 0.
		//  * if both are not undef, and are different, bailout.
		//  * else, only one is undef, then pick the non-undef one.
		// The shift amount must be equal.
		if (c0 != c1)
			return null;
		let maskedBits = c0;

		CmpPredicate dstPred = default;
		switch (srcPred.mPredicate)
		{
		case .IEQ:
			// ((%x << MaskedBits) a>> MaskedBits) == %x
			//   =>
			// (add %x, (1 << (KeptBits-1))) u< (1 << KeptBits)
			dstPred = .IULT;
		case .INE:
			// ((%x << MaskedBits) a>> MaskedBits) != %x
			//   =>
			// (add %x, (1 << (KeptBits-1))) u>= (1 << KeptBits)
			dstPred = .IUGE;
		// FIXME: are more folds possible?
		default:
			return null;
		}

		let xType = x.mType;
		int xBitWidth = xType.ScalarSizeInBits;
		let bitWidth = APInt(xBitWidth, (uint64)xBitWidth);

		// KeptBits = bitwidth(%x) - MaskedBits
		let keptBits = bitWidth - maskedBits;
		// ICmpCst = (1 << KeptBits)
		let iCmpCst = APInt(xBitWidth, 1).Shl(keptBits);
		// AddCst = (1 << (KeptBits-1))
		let addCst = iCmpCst.LShr(1);

		// T0 = add %x, AddCst
		let t0 = builder.CreateAdd(x, ConstantInt.Get(xType, addCst));
		// T1 = T0 DstPred ICmpCst
		let t1 = builder.CreateICmp(dstPred, t0, ConstantInt.Get(xType, iCmpCst));

		return t1;
	}

	// Given pattern:
	//   icmp eq/ne (and ((x shift Q), (y oppositeshift K))), 0
	// we should move shifts to the same hand of 'and', i.e. rewrite as
	//   icmp eq/ne (and (x shift (Q+K)), y), 0  iff (Q+K) u< bitwidth(x)
	// We are only interested in opposite logical shifts here.
	// One of the shifts can be truncated.
	// If we can, we want to end up creating 'lshr' shift.
	static Value FoldShiftIntoShiftInAnotherHandOfAndInICmp(CmpInst inst, SimplifyQuery sq, FoldingBuilder builder)
	{
		if (!inst.mPredicate.IsEquality || !Match(inst.GetOperand(1), m_Zero()) || (!inst.GetOperand(0).HasOneUse))
			return null;

		var mAnyLogicalShift = m_LogicalShift(m_Value(), m_Value());

		// Look for an 'and' of two logical shifts, one of which may be truncated.
		// We use m_TruncOrSelf() on the RHS to correctly handle commutative case.
		Instruction xShift = null;
		Instruction maybeTruncation = null;
		Instruction yShift = null;
		if (!Match(inst.GetOperand(0),
			m_c_And(m_CombineAnd(mAnyLogicalShift, m_Instruction(ref xShift)),
			m_CombineAnd(m_TruncOrSelf(m_CombineAnd(mAnyLogicalShift, m_Instruction(ref yShift))), m_Instruction(ref maybeTruncation)))))
			return null;

		// We potentially looked past 'trunc', but only when matching YShift,
		// therefore YShift must have the widest type.
		let widestShift = yShift;
		// Therefore XShift must have the shallowest type.
		// Or they both have identical types if there was no truncation.
		let narrowestShift = xShift;

		let widestTy = widestShift.mType;
		let narrowestTy = narrowestShift.mType;
		bool hadTrunc = widestTy != inst.GetOperand(0).mType;

		// If YShift is a 'lshr', swap the shifts around.
		if (Match(yShift, m_LShr(m_Value(), m_Value())))
			Swap!(xShift, yShift);

		// The shifts must be in opposite directions.
		Opcode xShiftOpcode = xShift.mOpcode;
		if (xShiftOpcode == yShift.mOpcode)
			return null;

		// Do not care about same-direction shifts here.
		Value x = null;
		Value xShAmt = null;
		Value y = null;
		Value yShAmt = null;
		Match(xShift, m_BinOp(m_Value(ref x), m_ZExtOrSelf(m_Value(ref xShAmt))));
		Match(yShift, m_BinOp(m_Value(ref y), m_ZExtOrSelf(m_Value(ref yShAmt))));

		// If one of the values being shifted is a constant, then we will end with
		// and+icmp, and [zext+]shift instrs will be constant-folded. If they are not,
		// however, we will need to ensure that we won't increase instruction count.
		if ((!(x is Constant)) && (!(y is Constant)))
		{
			// At least one of the hands of the 'and' should be one-use shift.
			if (!Match(inst.GetOperand(0), m_c_And(m_OneUse(mAnyLogicalShift), m_Value())))
				return null;
			if (hadTrunc)
			{
				// Due to the 'trunc', we will need to widen X. For that either the old
				// 'trunc' or the shift amt in the non-truncated shift should be one-use.
				if (!maybeTruncation.HasOneUse && (!narrowestShift.GetOperand(1).HasOneUse))
					return null;
			}
		}

		// We have two shift amounts from two different shifts. The types of those
		// shift amounts may not match. If that's the case let's bailout now.
		if (xShAmt.mType != yShAmt.mType)
			return null;

		// As input, we have the following pattern:
		//   icmp eq/ne (and ((x shift Q), (y oppositeshift K))), 0
		// We want to rewrite that as:
		//   icmp eq/ne (and (x shift (Q+K)), y), 0  iff (Q+K) u< bitwidth(x)
		// While we know that originally (Q+K) would not overflow
		// (because  2 * (N-1) u<= iN -1), we have looked past extensions of
		// shift amounts. so it may now overflow in smaller bitwidth.
		// To ensure that does not happen, we need to ensure that the total maximal
		// shift amount is still representable in that smaller bit width.
		int maximalPossibleTotalShiftAmount = (widestTy.ScalarSizeInBits - 1) + (narrowestTy.ScalarSizeInBits - 1);
		let maximalRepresentableShiftAmount = APInt.AllOnes(xShAmt.mType.ScalarSizeInBits);
		if (maximalRepresentableShiftAmount.ULt((uint64)maximalPossibleTotalShiftAmount))
			return null;

		// Can we fold (XShAmt+YShAmt) ?
		var newShAmt = InstructionSimplify.SimplifyAddInst(xShAmt, yShAmt, false, false, sq.GetWithInstruction(inst)) as Constant;
		if (newShAmt == null)
			return null;
		if (newShAmt.mType != widestTy)
		{
			newShAmt = ConstantFolding.ConstantFoldCastOperand(.ZExt, newShAmt, widestTy, sq.mLayout);
			if (newShAmt == null)
				return null;
		}
		int widestBitWidth = widestTy.ScalarSizeInBits;

		// Is the new shift amount smaller than the bit width?
		// FIXME: could also rely on ConstantRange.
		if (!Match(newShAmt, m_SpecificInt_ICMP(CmpPredicate.IULT, APInt(widestBitWidth, (uint64)widestBitWidth))))
			return null;

		// An extra legality check is needed if we had trunc-of-lshr.
		if (hadTrunc && Match(widestShift, m_LShr(m_Value(), m_Value())))
		{
			bool CanFold()
			{
				// It isn't obvious whether it's worth it to analyze non-constants here.
				// Also, let's basically give up on non-splat cases, pessimizing vectors.
				// If *any* of these preconditions matches we can perform the fold.
				let newShAmtSplat = newShAmt.mType.IsVector ? newShAmt.GetSplatValue() : newShAmt;
				// If it's edge-case shift (by 0 or by WidestBitWidth-1) we can fold.
				if ((newShAmtSplat != null) && (newShAmtSplat.IsNullValue || newShAmtSplat.UniqueInteger.IsValue((uint64)(widestBitWidth - 1))))
					return true;
				// We consider *min* leading zeros so a single outlier
				// blocks the transform as opposed to allowing it.
				if (let c = narrowestShift.GetOperand(0) as Constant)
				{
					let known = ValueTracking.ComputeKnownBits(c, sq.mLayout);
					int minLeadZero = known.CountMinLeadingZeros;
					// If the value being shifted has at most lowest bit set we can fold.
					int maxActiveBits = known.BitWidth - minLeadZero;
					if (maxActiveBits <= 1)
						return true;
					// Precondition:  NewShAmt u<= countLeadingZeros(C)
					if ((newShAmtSplat != null) && newShAmtSplat.UniqueInteger.ULe((uint64)minLeadZero))
						return true;
				}
				if (let c = widestShift.GetOperand(0) as Constant)
				{
					let known = ValueTracking.ComputeKnownBits(c, sq.mLayout);
					int minLeadZero = known.CountMinLeadingZeros;
					// If the value being shifted has at most lowest bit set we can fold.
					int maxActiveBits = known.BitWidth - minLeadZero;
					if (maxActiveBits <= 1)
						return true;
					// Precondition:  ((WidestBitWidth-1)-NewShAmt) u<= countLeadingZeros(C)
					if (newShAmtSplat != null)
					{
						let adjNewShAmt = (widestBitWidth - 1) - newShAmtSplat.UniqueInteger;
						if (adjNewShAmt.ULe((uint64)minLeadZero))
							return true;
					}
				}
				return false;
				// Can't tell if it's ok.
			}
			if (!CanFold())
				return null;
		}

		// All good, we can do this fold.
		x = builder.CreateZExt(x, widestTy);
		y = builder.CreateZExt(y, widestTy);
		// The shift is the same that was for X.
		let t0 = (xShiftOpcode == .LShr) ? builder.CreateLShr(x, newShAmt) : builder.CreateShl(x, newShAmt);
		let t1 = builder.CreateAnd(t0, y);
		return builder.CreateICmp(inst.mPredicate, t1, Constant.NullValue(widestTy));
	}

	static Instruction FoldICmpXNegX(CmpInst inst, FoldingBuilder builder)
	{
		SameSignPredicate pred = .();
		Value x = null;
		if (Match(inst, m_c_ICmp(ref pred, m_NSWNeg(m_Value(ref x)), m_Deferred(ref x))))
		{
			if (pred.IsSigned)
				pred = SameSignPredicate(pred.Swapped);
			else if (pred.IsUnsigned)
				pred = SameSignPredicate(pred.Signed);

			// else for equality-comparisons just keep the predicate.
			return CmpInst.Create(pred, x, Constant.NullValue(x.mType), inst.Name);
		}

		// A value is not equal to its negation unless that value is 0 or
		// MinSignedValue, ie: a != -a --> (a & MaxSignedVal) != 0
		if (Match(inst, m_c_ICmp(ref pred, m_OneUse(m_Neg(m_Value(ref x))), m_Deferred(ref x))) && pred.IsEquality)
		{
			let ty = x.mType;
			int bitWidth = ty.ScalarSizeInBits;
			let maxSignedVal = ConstantInt.Get(ty, APInt.SignedMax(bitWidth));
			let and = builder.CreateAnd(x, maxSignedVal);
			let zero = Constant.NullValue(ty);
			return CmpInst.Create(pred, and, zero);
		}

		return null;
	}

	static Instruction FoldICmpAndXX(CmpInst inst, SimplifyQuery q, InstCombiner ic)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value a = null;
		// Normalize and operand as operand 0.
		CmpPredicate pred = inst.mPredicate;
		if (Match(op1, m_c_And(m_Specific(op0), m_Value())))
		{
			Swap!(op0, op1);
			pred = pred.Swapped;
		}

		if (!Match(op0, m_c_And(m_Specific(op1), m_Value(ref a))))
			return null;

		// (icmp (X & Y) u< X --> (X & Y) != X
		if (pred == .IULT)
			return CmpInst.Create(.INE, op0, op1);

		// (icmp (X & Y) u>= X --> (X & Y) == X
		if (pred == .IUGE)
			return CmpInst.Create(.IEQ, op0, op1);

		if (pred.IsEquality && op0.HasOneUse)
		{
			// icmp (X & Y) eq/ne Y --> (X | ~Y) eq/ne -1 if Y is freely invertible and
			// Y is non-constant. If Y is constant the `X & C == C` form is preferable
			// so don't do this fold.
			if (!Match(op1, m_ImmConstant()))
			{
				if (let notOp1 = ic.GetFreelyInverted(op1, !op1.HasNUsesOrMore(3), ic.mBuilder))
					return CmpInst.Create(pred, ic.mBuilder.CreateOr(a, notOp1), Constant.AllOnesValue(op1.mType));
			}
			// icmp (X & Y) eq/ne Y --> (~X & Y) eq/ne 0 if X  is freely invertible.
			if (let notA = ic.GetFreelyInverted(a, a.HasOneUse, ic.mBuilder))
				return CmpInst.Create(pred, ic.mBuilder.CreateAnd(op1, notA), Constant.NullValue(op1.mType));
		}

		if (!pred.IsSigned)
			return null;

		let knownY = ic.ComputeKnownBits(a, inst);
		// (X & NegY) spred X --> (X & NegY) upred X
		if (knownY.IsNegative)
			return CmpInst.Create(pred.Unsigned, op0, op1);

		if ((pred != .ISLE) && (pred != .ISGT))
			return null;

		if (knownY.IsNonNegative)
		{
			// (X & PosY) s<= X --> X s>= 0
			// (X & PosY) s> X --> X s< 0
			return CmpInst.Create(pred.Swapped, op1, Constant.NullValue(op1.mType));
		}

		if (IsKnownNegative(op1, ic.SimplifyQuery.GetWithInstruction(inst)))
		{
			// (NegX & Y) s<= NegX --> Y s< 0
			// (NegX & Y) s> NegX --> Y s>= 0
			return CmpInst.Create(pred.FlippedStrictness, a, Constant.NullValue(a.mType));
		}

		return null;
	}

	static Instruction FoldICmpOrXX(CmpInst inst, SimplifyQuery q, InstCombiner ic)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value a = null;

		// Normalize or operand as operand 0.
		CmpPredicate pred = inst.mPredicate;
		if (Match(op1, m_c_Or(m_Specific(op0), m_Value(ref a))))
		{
			Swap!(op0, op1);
			pred = pred.Swapped;
		}
		else if (!Match(op0, m_c_Or(m_Specific(op1), m_Value(ref a))))
			return null;

		// icmp (X | Y) u<= X --> (X | Y) == X
		if (pred == .IULE)
			return CmpInst.Create(.IEQ, op0, op1);

		// icmp (X | Y) u> X --> (X | Y) != X
		if (pred == .IUGT)
			return CmpInst.Create(.INE, op0, op1);

		if (pred.IsEquality && op0.HasOneUse)
		{
			// icmp (X | Y) eq/ne Y --> (X & ~Y) eq/ne 0 if Y is freely invertible
			if (let notOp1 = ic.GetFreelyInverted(op1, (!(op1 is Constant)) && !op1.HasNUsesOrMore(3), ic.mBuilder))
				return CmpInst.Create(pred, ic.mBuilder.CreateAnd(a, notOp1), Constant.NullValue(op1.mType));
			// icmp (X | Y) eq/ne Y --> (~X | Y) eq/ne -1 if X  is freely invertible.
			if (let notA = ic.GetFreelyInverted(a, a.HasOneUse, ic.mBuilder))
				return CmpInst.Create(pred, ic.mBuilder.CreateOr(op1, notA), Constant.AllOnesValue(op1.mType));
		}
		return null;
	}

	static Instruction FoldICmpXorXX(CmpInst inst, SimplifyQuery q, InstCombiner ic)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		Value a = null;
		// Normalize xor operand as operand 0.
		CmpPredicate pred = inst.mPredicate;
		if (Match(op1, m_c_Xor(m_Specific(op0), m_Value())))
		{
			Swap!(op0, op1);
			pred = pred.Swapped;
		}
		if (!Match(op0, m_c_Xor(m_Specific(op1), m_Value(ref a))))
			return null;

		// icmp (X ^ Y_NonZero) u>= X --> icmp (X ^ Y_NonZero) u> X
		// icmp (X ^ Y_NonZero) u<= X --> icmp (X ^ Y_NonZero) u< X
		// icmp (X ^ Y_NonZero) s>= X --> icmp (X ^ Y_NonZero) s> X
		// icmp (X ^ Y_NonZero) s<= X --> icmp (X ^ Y_NonZero) s< X
		CmpPredicate predOut = pred.Strict;
		if ((predOut != pred) && ValueTracking.IsKnownNonZero(a, q))
			return CmpInst.Create(predOut, op0, op1);

		// These transform work when A is negative.
		// X s< X^A, X s<= X^A, X u> X^A, X u>= X^A  --> X s< 0
		// X s> X^A, X s>= X^A, X u< X^A, X u<= X^A  --> X s>= 0
		if (Match(a, m_Negative()))
		{
			CmpPredicate newPred = default;
			switch (pred.Strict)
			{
			case .ISLT, .IUGT:
				newPred = .ISLT;
			case .ISGT, .IULT:
				newPred = .ISGE;
			default:
				return null;
			}
			return CmpInst.Create(newPred, op0, Constant.NullValue(op0.mType));
		}

		return null;
	}

	/// Return true if X is a multiple of C.
	/// TODO: Handle non-power-of-2 factors.
	static bool IsMultipleOf(Value x, APInt c, SimplifyQuery q)
	{
		if (c.IsOne)
			return true;

		if (!c.IsPowerOf2)
			return false;

		return ValueTracking.MaskedValueIsZero(x, c - APInt(c.Width, 1), q);
	}

	// Canonicalize checking for a power-of-2-or-zero value:
	static Instruction FoldICmpPow2Test(CmpInst inst, FoldingBuilder builder)
	{
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		CmpPredicate pred = inst.mPredicate;
		Value a = null;
		bool checkIs = false;
		if (inst.mPredicate.IsEquality)
		{
			// (A & (A-1)) == 0 --> ctpop(A) < 2 (two commuted variants)
			// ((A-1) & A) != 0 --> ctpop(A) > 1 (two commuted variants)
			if ((!Match(op0, m_OneUse(m_c_And(m_Add(m_Value(ref a), m_AllOnes()), m_Deferred(ref a))))) || !Match(op1, m_ZeroInt()))
				a = null;

			// (A & -A) == A --> ctpop(A) < 2 (four commuted variants)
			// (-A & A) != A --> ctpop(A) > 1 (four commuted variants)
			if (Match(op0, m_OneUse(m_c_And(m_Neg(m_Specific(op1)), m_Specific(op1)))))
				a = op1;
			else if (Match(op1, m_OneUse(m_c_And(m_Neg(m_Specific(op0)), m_Specific(op0)))))
				a = op0;

			checkIs = pred == .IEQ;
		}
		else if (pred.IsUnsigned)
		{
			// (A ^ (A-1)) u>= A --> ctpop(A) < 2 (two commuted variants)
			// ((A-1) ^ A) u< A --> ctpop(A) > 1 (two commuted variants)
			if (((pred == .IUGE) || (pred == .IULT)) && Match(op0, m_OneUse(m_c_Xor(m_Add(m_Specific(op1), m_AllOnes()), m_Specific(op1)))))
			{
				a = op1;
				checkIs = pred == .IUGE;
			}
			else if (((pred == .IUGT) || (pred == .IULE)) && Match(op1, m_OneUse(m_c_Xor(m_Add(m_Specific(op0), m_AllOnes()), m_Specific(op0)))))
			{
				a = op0;
				checkIs = pred == .IULE;
			}
		}

		if (a != null)
		{
			let ty = a.mType;
			let ctPop = builder.CreateUnaryIntrinsic(IntrinsicID.Ctpop, a);
			return checkIs ? CmpInst.Create(.IULT, ctPop, ConstantInt.Get(ty, 2)) : CmpInst.Create(.IUGT, ctPop, ConstantInt.Get(ty, 1));
		}

		return null;
	}

	/// Find all possible pairs (BinOp, RHS) that BinOp V, RHS can be simplified.
	static void CollectOffsetOp(Value v, List<(Opcode, Value)> offsets, bool allowRecursion)
	{
		let inst = v as Instruction;
		if ((inst == null) || !inst.HasOneUse)
			return;

		switch (inst.mOpcode)
		{
		case .Add:
			offsets.Add((.Sub, inst.GetOperand(1)));
			offsets.Add((.Sub, inst.GetOperand(0)));
		case .Sub:
			offsets.Add((.Add, inst.GetOperand(1)));
		case .Xor:
			offsets.Add((.Xor, inst.GetOperand(1)));
			offsets.Add((.Xor, inst.GetOperand(0)));
		case .Shl:
			if (inst.HasNoSignedWrap)
				offsets.Add((.AShr, inst.GetOperand(1)));
			if (inst.HasNoUnsignedWrap)
				offsets.Add((.LShr, inst.GetOperand(1)));
		case .Select:
			if (allowRecursion)
			{
				CollectOffsetOp(inst.GetOperand(1), offsets, false);
				CollectOffsetOp(inst.GetOperand(2), offsets, false);
			}
		default:
			break;
		}
	}

	enum OffsetKind
	{
		Invalid,
		Value,
		Select
	}

	struct OffsetResult
	{
		public OffsetKind mKind;
		public Value mV0;
		public Value mV1;
		public Value mV2;

		public this(OffsetKind kind, Value v0, Value v1, Value v2)
		{
			mKind = kind;
			mV0 = v0;
			mV1 = v1;
			mV2 = v2;
		}

		public static OffsetResult Invalid()
		{
			return .(OffsetKind.Invalid, null, null, null);
		}

		public static OffsetResult Value(Value v)
		{
			return .(OffsetKind.Value, v, null, null);
		}

		public static OffsetResult Select(Value cond, Value trueV, Value falseV)
		{
			return .(OffsetKind.Select, cond, trueV, falseV);
		}

		public bool IsValid => mKind != .Invalid;

		public Value Materialize(FoldingBuilder builder)
		{
			switch (mKind)
			{
			case .Invalid:
				Runtime.FatalError("Invalid offset result");
			case .Value:
				return mV0;
			case .Select:
				return builder.CreateSelect(mV0, mV1, mV2);
			default:
			}
			Runtime.FatalError("Unknown OffsetKind enum");
		}
	}

	/// The result of a comparison, when the known bits give it.
	static bool? CompareKnownBits(KnownBits lhs, KnownBits rhs, CmpPredicate pred)
	{
		switch (pred)
		{
		case .IEQ: return KnownBits.Eq(lhs, rhs);
		case .INE: return KnownBits.Ne(lhs, rhs);
		case .IUGE: return KnownBits.Uge(lhs, rhs);
		case .IUGT: return KnownBits.Ugt(lhs, rhs);
		case .IULE: return KnownBits.Ule(lhs, rhs);
		case .IULT: return KnownBits.Ult(lhs, rhs);
		case .ISGE: return KnownBits.Sge(lhs, rhs);
		case .ISGT: return KnownBits.Sgt(lhs, rhs);
		case .ISLE: return KnownBits.Sle(lhs, rhs);
		case .ISLT: return KnownBits.Slt(lhs, rhs);
		default: Runtime.FatalError("Unexpected non-integer predicate.");
		}
	}

	/// Offset both sides of an equality icmp to see if we can save some
	/// instructions: icmp eq/ne X, Y -> icmp eq/ne X op Z, Y op Z.
	/// Note: This operation should not introduce poison.
	static Instruction FoldICmpEqualityWithOffset(CmpInst inst, FoldingBuilder builder, SimplifyQuery sq)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		if (!op0.mType.IsIntOrIntVector)
			return null;

		let offsetOps = scope List<(Opcode, Value)>();
		CollectOffsetOp(op0, offsetOps, true);
		CollectOffsetOp(op1, offsetOps, true);

		Value ApplyOffsetImpl(Value v, Opcode binOpc, Value rhs)
		{
			switch (binOpc)
			{
			// V = shl nsw X, RHS => X = ashr V, RHS
			case .AShr:
				APInt cv = default;
				APInt crhs = default;
				if ((!(Match(v, m_APInt(ref cv)) && Match(rhs, m_APInt(ref crhs)) && (cv.AShr(crhs).Shl(crhs) == cv))) &&
					(!Match(v, m_NSWShl(m_Value(), m_Specific(rhs)))))
					return null;
			// V = shl nuw X, RHS => X = lshr V, RHS
			case .LShr:
				APInt cv = default;
				APInt crhs = default;
				if ((!(Match(v, m_APInt(ref cv)) && Match(rhs, m_APInt(ref crhs)) && (cv.LShr(crhs).Shl(crhs) == cv))) &&
					(!Match(v, m_NUWShl(m_Value(), m_Specific(rhs)))))
					return null;
			default:
				break;
			}

			let simplified = InstructionSimplify.SimplifyBinOp(binOpc, v, rhs, sq);
			if (simplified == null)
				return null;
			// Reject constant expressions as they don't simplify things.
			if ((simplified is Constant) && !Match(simplified, m_ImmConstant()))
				return null;
			// Check if the transformation introduces poison.
			return ImpliesPoison(rhs, v) ? simplified : null;
		}

		OffsetResult ApplyOffset(Value v, Opcode binOpc, Value rhs)
		{
			if (let sel = AsSelectInst(v))
			{
				if (!sel.HasOneUse)
					return OffsetResult.Invalid();
				let trueVal = ApplyOffsetImpl(sel.GetOperand(1), binOpc, rhs);
				if (trueVal == null)
					return OffsetResult.Invalid();
				let falseVal = ApplyOffsetImpl(sel.GetOperand(2), binOpc, rhs);
				if (falseVal == null)
					return OffsetResult.Invalid();
				return OffsetResult.Select(sel.GetOperand(0), trueVal, falseVal);
			}
			if (let simplified = ApplyOffsetImpl(v, binOpc, rhs))
				return OffsetResult.Value(simplified);
			return OffsetResult.Invalid();
		}

		for (let (binOpc, rhs) in offsetOps)
		{
			let op0Result = ApplyOffset(op0, binOpc, rhs);
			if (!op0Result.IsValid)
				continue;
			let op1Result = ApplyOffset(op1, binOpc, rhs);
			if (!op1Result.IsValid)
				continue;

			let newLHS = op0Result.Materialize(builder);
			let newRHS = op1Result.Materialize(builder);
			return CmpInst.Create(inst.mPredicate, newLHS, newRHS);
		}

		return null;
	}

	static bool IsNeutralValue(Opcode binaryOp, Value rhs, bool isSigned)
	{
		switch (binaryOp)
		{
		case .Add, .Sub:
			return Match(rhs, m_Zero());
		case .Mul:
			return (!(rhs.mType.IsIntOrIntVectorOf(1) && isSigned)) && Match(rhs, m_One());
		default:
			Runtime.FatalError("Unsupported binary op");
		}
	}

	/// Recognize and process idiom involving test for multiplication
	/// overflow.
	///
	/// The caller has matched a pattern of the form:
	///   I = cmp u (mul(zext A, zext B), V
	/// The function checks if this is a test for overflow and if so replaces
	/// multiplication with call to 'mul.with.overflow' intrinsic.
	///
	/// aram I Compare instruction.
	/// aram MulVal Result of 'mult' instruction.  It is one of the arguments of
	///               the compare instruction.  Must be of integer type.
	/// aram OtherVal The other argument of compare instruction.
	/// Instruction which must replace the compare instruction, NULL if no
	///          replacement required.
	static Instruction ProcessUMulZExtIdiom(CmpInst inst, Value mulVal, APInt otherVal, InstCombiner ic)
	{
		// Don't bother doing this transformation for pointers, don't do it for
		// vectors.
		if (!mulVal.mType.IsInteger)
			return null;

		let mulInstr = mulVal as Instruction;
		if (mulInstr == null)
			return null;

		let lhs = (Instruction)mulInstr.GetOperand(0);
		let rhs = (Instruction)mulInstr.GetOperand(1);
		let a = lhs.GetOperand(0);
		let b = rhs.GetOperand(0);

		// Calculate type and width of the result produced by mul.with.overflow.
		let tyA = a.mType;
		let tyB = b.mType;
		int widthA = (int)((uint64)tyA.PrimitiveSizeInBits);
		int widthB = (int)((uint64)tyB.PrimitiveSizeInBits);
		int mulWidth = 0;
		IRType mulType = null;
		if (widthB > widthA)
		{
			mulWidth = widthB;
			mulType = tyB;
		}
		else
		{
			mulWidth = widthA;
			mulType = tyA;
		}

		// In order to replace the original mul with a narrower mul.with.overflow,
		// all uses must ignore upper bits of the product.  The number of used low
		// bits must be not greater than the width of mul.with.overflow.
		if (mulVal.HasNUsesOrMore(2))
		{
			for (let u in mulVal.Users)
			{
				if (u == inst)
					continue;
				if (let ti = AsTruncInst(u))
				{
					// Check if truncation ignores bits above MulWidth.
					int truncWidth = (int)((uint64)ti.mType.PrimitiveSizeInBits);
					if (truncWidth > mulWidth)
						return null;
				}
				else if (let bo = AsBinaryOperator(u))
				{
					// Check if AND ignores bits above MulWidth.
					if (bo.mOpcode != .And)
						return null;
					if (let ci = bo.GetOperand(1) as ConstantInt)
					{
						let cVal = ci.mValue;
						if ((cVal.Width - cVal.CountLeadingZeros()) > mulWidth)
							return null;
					}
					else
					{
						// In this case we could have the operand of the binary operation
						// being defined in another block, and performing the replacement
						// could break the dominance relation.
						return null;
					}
				}
				else
				{
					// Other uses prohibit this transformation.
					return null;
				}
			}
		}

		// Recognize patterns
		switch (inst.mPredicate)
		{
		case .IUGT:
			// Recognize pattern:
			//   mulval = mul(zext A, zext B)
			//   cmp ugt mulval, max
			var maxVal = APInt.AllOnes(mulWidth);
			maxVal = maxVal.ZExt(otherVal.Width);
			if (maxVal == otherVal)
				break;
			// Recognized
			return null;
		case .IULT:
			// Recognize pattern:
			//   mulval = mul(zext A, zext B)
			//   cmp ule mulval, max + 1
			let maxVal = APInt.OneBit(otherVal.Width, mulWidth);
			if (maxVal == otherVal)
				break;
			// Recognized
			return null;
		default:
			return null;
		}

		let builder = ic.mBuilder;
		builder.SetInsertPoint(mulInstr);

		// Replace: mul(zext A, zext B) --> mul.with.overflow(A, B)
		var mulA = a;
		var mulB = b;
		if (widthA < mulWidth)
			mulA = builder.CreateZExt(a, mulType);
		if (widthB < mulWidth)
			mulB = builder.CreateZExt(b, mulType);
		let call = builder.CreateIntrinsic(IntrinsicID.UmulWithOverflow, scope IRType[](mulType), scope Value[](mulA, mulB), null, "umul");
		ic.AddToWorklist(mulInstr);

		// If there are uses of mul result other than the comparison, we know that
		// they are truncation or binary AND. Change them to use result of
		// mul.with.overflow and adjust properly mask/size.
		if (mulVal.HasNUsesOrMore(2))
		{
			let mul = builder.CreateExtractValue(call, 0, "umul.value");
			for (let u in mulVal.Users)
			{
				if (u == inst)
					continue;
				if (let ti = AsTruncInst(u))
				{
					if (ti.mType.ScalarSizeInBits == (int)mulWidth)
						ic.ReplaceInstUsesWith(ti, mul);
					else
						ti.SetOperand(0, mul);
				}
				else if (let bo = AsBinaryOperator(u))
				{
					// Replace (mul & mask) --> zext (mul.with.overflow & short_mask)
					let ci = (ConstantInt)bo.GetOperand(1);
					let shortMask = ci.mValue.Trunc(mulWidth);
					let shortAnd = builder.CreateAnd(mul, shortMask);
					let zext = builder.CreateZExt(shortAnd, bo.mType);
					ic.ReplaceInstUsesWith(bo, zext);
				}
				else
					Runtime.FatalError("Unexpected Binary operation");
				ic.AddToWorklist((Instruction)u);
			}
		}

		// The original icmp gets replaced with the overflow value, maybe inverted
		// depending on predicate.
		if (inst.mPredicate == .IULT)
		{
			let res = builder.CreateExtractValue(call, 1);
			return Instruction.CreateNot(res);
		}

		return ValueIndexInst.CreateExtract(call, 1);
	}

	/// When performing a comparison against a constant, it is possible that not all
	/// the bits in the LHS are demanded. This helper method computes the mask that
	/// IS demanded.
	static APInt GetDemandedBitsLHSMask(CmpInst inst, int bitWidth)
	{
		APInt rhs = default;
		if (!Match(inst.GetOperand(1), m_APInt(ref rhs)))
			return APInt.AllOnes(bitWidth);

		// If this is a normal comparison, it demands all bits. If it is a sign bit
		// comparison, it only demands the sign bit.
		bool unusedBit = false;
		if (IsSignBitCheck(inst.mPredicate, rhs, ref unusedBit))
			return APInt.SignedMin(bitWidth);

		switch (inst.mPredicate)
		{
		// For a UGT comparison, we don't care about any bits that
		// correspond to the trailing ones of the comparand.  The value of these
		// bits doesn't impact the outcome of the comparison, because any value
		// greater than the RHS must differ in a bit higher than these due to carry.
		case .IUGT:
			return APInt.BitsSet(bitWidth, rhs.CountTrailingOnes(), bitWidth);
		// Similarly, for a ULT comparison, we don't care about the trailing zeros.
		// Any value less than the RHS must differ in a higher bit because of carries.
		case .IULT:
			return APInt.BitsSet(bitWidth, rhs.CountTrailingZeros(), bitWidth);
		default:
			return APInt.AllOnes(bitWidth);
		}
	}

	/// Return true when the instruction sequence within a block is select-cmp-br.
	static bool IsChainSelectCmpBranch(Instruction si)
	{
		let bb = si.mParent;
		if (bb == null)
			return false;
		let bi = AsBranchInst(bb.Terminator);
		if ((bi == null) || (bi.NumSuccessors != 2))
			return false;
		let ic = AsICmpInst(bi.GetOperand(0));
		if ((ic == null) || ((ic.GetOperand(0) != si) && (ic.GetOperand(1) != si)))
			return false;
		return true;
	}

	/// If we have an icmp le or icmp ge instruction with a constant operand, turn
	/// it into the appropriate icmp lt or icmp gt instruction. This transform
	/// allows them to be folded in visitICmpInst.
	static CmpInst CanonicalizeCmpWithConstant(CmpInst inst)
	{
		CmpPredicate pred = inst.mPredicate;
		if (pred.IsEquality || !pred.IsInt || InstCombiner.IsCanonicalPredicate(SameSignPredicate(pred)))
			return null;

		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let op1C = op1 as Constant;
		if (op1C == null)
			return null;

		let flippedStrictness = GetFlippedStrictnessPredicateAndConstant(SameSignPredicate(pred), op1C);
		if (!flippedStrictness.HasValue)
			return null;

		return CmpInst.Create(flippedStrictness.Value.0, op0, flippedStrictness.Value.1);
	}

	/// Integer compare with boolean values can always be turned into bitwise ops.
	static Instruction CanonicalizeICmpBool(CmpInst inst, FoldingBuilder builder)
	{
		var a = inst.GetOperand(0);
		var b = inst.GetOperand(1);

		// A boolean compared to true/false can be simplified to Op0/true/false in
		// 14 out of the 20 (10 predicates * 2 constants) possible combinations.
		// Cases not handled by InstSimplify are always 'not' of Op0.
		if (Match(b, m_Zero()))
		{
			switch (inst.mPredicate)
			{
			case .IEQ, .IULE, .ISGE:
				// A ==   0 -> !A
				// A <=u  0 -> !A
				// A >=s  0 -> !A
				return Instruction.CreateNot(a);
			default:
				Runtime.FatalError("ICmp i1 X, C not simplified as expected.");
			}
		}
		else if (Match(b, m_One()))
		{
			switch (inst.mPredicate)
			{
			case .INE, .IULT, .ISGT:
				// A !=  1 -> !A
				// A <u  1 -> !A
				// A >s -1 -> !A
				return Instruction.CreateNot(a);
			default:
				Runtime.FatalError("ICmp i1 X, C not simplified as expected.");
			}
		}

		switch (inst.mPredicate)
		{
		case .IEQ:
			// icmp eq i1 A, B -> ~(A ^ B)
			return Instruction.CreateNot(builder.CreateXor(a, b));
		case .INE:
			// icmp ne i1 A, B -> A ^ B
			return Instruction.CreateXor(a, b);
		case .IUGT:
			// icmp ugt -> icmp ult
			Swap!(a, b);
			fallthrough;
		case .IULT:
			// icmp ult i1 A, B -> ~A & B
			return Instruction.CreateAnd(builder.CreateNot(a), b);
		case .ISGT:
			// icmp sgt -> icmp slt
			Swap!(a, b);
			fallthrough;
		case .ISLT:
			// icmp slt i1 A, B -> A & ~B
			return Instruction.CreateAnd(builder.CreateNot(b), a);
		case .IUGE:
			// icmp uge -> icmp ule
			Swap!(a, b);
			fallthrough;
		case .IULE:
			// icmp ule i1 A, B -> ~A | B
			return Instruction.CreateOr(builder.CreateNot(a), b);
		case .ISGE:
			// icmp sge -> icmp sle
			Swap!(a, b);
			fallthrough;
		case .ISLE:
			// icmp sle i1 A, B -> A | ~B
			return Instruction.CreateOr(builder.CreateNot(b), a);
		default:
			Runtime.FatalError("Invalid icmp instruction!");
		}
	}

	// Transform pattern like:
	//   (1 << Y) u<= X  or  ~(-1 << Y) u<  X  or  ((1 << Y)+(-1)) u<  X
	//   (1 << Y) u>  X  or  ~(-1 << Y) u>= X  or  ((1 << Y)+(-1)) u>= X
	// Into:
	//   (X l>> Y) != 0
	//   (X l>> Y) == 0
	static Instruction FoldICmpWithHighBitMask(CmpInst cmp, FoldingBuilder builder)
	{
		SameSignPredicate pred = .();
		SameSignPredicate newPred = .();
		Value x = null;
		Value y = null;
		if (Match(cmp, m_c_ICmp(ref pred, m_OneUse(m_Shl(m_One(), m_Value(ref y))), m_Value(ref x))))
		{
			switch (pred.mPredicate)
			{
			case .IULE:
				newPred = SameSignPredicate(.INE);
			case .IUGT:
				newPred = SameSignPredicate(.IEQ);
			default:
				return null;
			}
		}
		else if (Match(cmp, m_c_ICmp(ref pred,
			m_OneUse(m_CombineOr(m_Not(m_Shl(m_AllOnes(), m_Value(ref y))), m_Add(m_Shl(m_One(), m_Value(ref y)), m_AllOnes()))), m_Value(ref x))))
		{
			// The variant with 'add' is not canonical, (the variant with 'not' is)
			// we only get it because it has extra uses, and can't be canonicalized,
			switch (pred.mPredicate)
			{
			case .IULT:
				newPred = SameSignPredicate(.INE);
			case .IUGE:
				newPred = SameSignPredicate(.IEQ);
			default:
				return null;
			}
		}
		else
			return null;

		let newX = builder.CreateLShr(x, y, scope $"{x.Name}.highbits");
		let zero = Constant.NullValue(newX.mType);
		return CmpInst.Create(newPred, newX, zero);
	}

	static Instruction FoldVectorCmp(CmpInst cmp, FoldingBuilder builder)
	{
		CmpPredicate pred = cmp.mPredicate;
		let lhs = cmp.GetOperand(0);
		let rhs = cmp.GetOperand(1);
		Value v1 = null;
		Value v2 = null;

		CallBase CreateCmpReverse(CmpPredicate pred, Value x, Value y)
		{
			let v = builder.CreateCmp(pred, x, y, cmp.Name);
			if (let inst = v as Instruction)
				inst.CopyIRFlags(cmp);
			let m = cmp.Module;
			let f = Intrinsic.Get(IntrinsicID.VectorReverse).Declare(m, params scope IRType[](v.mType));
			return CallBase.Create(f, scope Value[](v));
		}

		if (Match(lhs, m_VecReverse(m_Value(ref v1))))
		{
			// cmp Pred, rev(V1), rev(V2) --> rev(cmp Pred, V1, V2)
			if (Match(rhs, m_VecReverse(m_Value(ref v2))) && (lhs.HasOneUse || rhs.HasOneUse))
				return CreateCmpReverse(pred, v1, v2);

			// cmp Pred, rev(V1), RHSSplat --> rev(cmp Pred, V1, RHSSplat)
			if (lhs.HasOneUse && IsSplatValue(rhs))
				return CreateCmpReverse(pred, v1, rhs);
		}
		else if (IsSplatValue(lhs) && Match(rhs, m_OneUse(m_VecReverse(m_Value(ref v2)))))
		{
			// cmp Pred, LHSSplat, rev(V2) --> rev(cmp Pred, LHSSplat, V2)
			return CreateCmpReverse(pred, lhs, v2);
		}

		Span<int32> m = default;
		if (!Match(lhs, m_Shuffle(m_Value(ref v1), m_Undef(), m_Mask(ref m))))
			return null;

		// If both arguments of the cmp are shuffles that use the same mask and
		// shuffle within a single vector, move the shuffle after the cmp:
		// cmp (shuffle V1, M), (shuffle V2, M) --> shuffle (cmp V1, V2), M
		let v1Ty = v1.mType;
		if (Match(rhs, m_Shuffle(m_Value(ref v2), m_Undef(), m_SpecificMask(m))) && (v1Ty == v2.mType) && (lhs.HasOneUse || rhs.HasOneUse))
		{
			let newCmp = builder.CreateCmp(pred, v1, v2);
			return ShuffleVectorInst.Create(newCmp, m);
		}

		// Try to canonicalize compare with splatted operand and splat constant.
		// TODO: We could generalize this for more than splats. See/use the code in
		//       InstCombiner::foldVectorBinop().
		Constant c = null;
		if (!lhs.HasOneUse || !Match(rhs, m_Constant(ref c)))
			return null;

		// Length-changing splats are ok, so adjust the constants as needed:
		// cmp (shuffle V1, M), C --> shuffle (cmp V1, C'), M
		let scalarC = c.GetSplatValue(true);
		int maskSplatIndex = 0;
		if ((scalarC != null) && Match(m, m_SplatOrPoisonMask(ref maskSplatIndex)))
		{
			// We allow poison in matching, but this transform removes it for safety.
			// Demanded elements analysis should be able to recover some/all of that.
			c = ConstantAggregate.Splat(v1Ty.ElementCount, scalarC);
			let newM = scope List<int32>()..AddRepeated(m.Length, (int32)maskSplatIndex);
			let newCmp = builder.CreateCmp(pred, v1, c);
			return ShuffleVectorInst.Create(newCmp, newM);
		}

		return null;
	}

	// extract(uadd.with.overflow(A, B), 0) ult A
	//  -> extract(uadd.with.overflow(A, B), 1)
	static Instruction FoldICmpOfUAddOv(CmpInst inst)
	{
		CmpPredicate pred = inst.mPredicate;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);

		Value uAddOv = null;
		Value a = null;
		Value b = null;
		let uAddOvResultPat = m_ExtractValue(m_Intrinsic(.UaddWithOverflow, m_Value(ref a), m_Value(ref b)));
		if (Match(op0, uAddOvResultPat) &&
			(((pred == .IULT) && ((op1 == a) || (op1 == b))) ||
			((pred == .IEQ) && Match(op1, m_ZeroInt()) && (Match(a, m_One()) || Match(b, m_One()))) ||
			((pred == .INE) && Match(op1, m_AllOnes()) && (Match(a, m_AllOnes()) || Match(b, m_AllOnes())))))
		{
			// extract(uadd.with.overflow(A, B), 0) < A
			// extract(uadd.with.overflow(A, 1), 0) == 0
			// extract(uadd.with.overflow(A, -1), 0) != -1
			uAddOv = ((ValueIndexInst)op0).GetOperand(0);
		}
		else if (Match(op1, uAddOvResultPat) && (pred == .IUGT) && ((op0 == a) || (op0 == b)))
		{
			// A > extract(uadd.with.overflow(A, B), 0)
			uAddOv = ((ValueIndexInst)op1).GetOperand(0);
		}
		else
			return null;

		return ValueIndexInst.CreateExtract(uAddOv, 1);
	}

	static Instruction FoldICmpInvariantGroup(CmpInst inst)
	{
		if ((!inst.GetOperand(0).mType.IsPointer) || IRFunction.IsNullPointerDefined(inst.mParent.mFunc, inst.GetOperand(0).mType.AddressSpace))
			return null;
		Instruction op = null;
		if (Match(inst.GetOperand(0), m_Instruction(ref op)) && Match(inst.GetOperand(1), m_Zero()) && (op is CallBase) && ((CallBase)op).IsLaunderOrStripInvariantGroup)
			return CmpInst.Create(inst.mPredicate, op.GetOperand(0), inst.GetOperand(1));
		return null;
	}

	/// This function folds patterns produced by lowering of reduce idioms, such as
	/// llvm.vector.reduce.and which are lowered into instruction chains. This code
	/// attempts to generate fewer number of scalar comparisons instead of vector
	/// comparisons when possible.
	static Instruction FoldReductionIdiom(CmpInst inst, FoldingBuilder builder, DataLayout dl)
	{
		if (inst.mType.IsVector)
			return null;
		SameSignPredicate outerPred = .();
		SameSignPredicate innerPred = .();
		Value lhs = null;
		Value rhs = null;

		// Match lowering of @llvm.vector.reduce.and. Turn
		//   %vec_ne = icmp ne <8 x i8> %lhs, %rhs
		//   %scalar_ne = bitcast <8 x i1> %vec_ne to i8
		//   %res = icmp <pred> i8 %scalar_ne, 0
		//
		// into
		//
		//   %lhs.scalar = bitcast <8 x i8> %lhs to i64
		//   %rhs.scalar = bitcast <8 x i8> %rhs to i64
		//   %res = icmp <pred> i64 %lhs.scalar, %rhs.scalar
		//
		// for <pred> in {ne, eq}.
		if (!Match(inst, m_ICmp(ref outerPred, m_OneUse(m_BitCast(m_OneUse(m_ICmp(ref innerPred, m_Value(ref lhs), m_Value(ref rhs))))), m_Zero())))
			return null;
		let lhsTy = lhs.mType.AsFixedVector;
		if ((lhsTy == null) || !lhsTy.ElementType.IsInteger)
			return null;
		int numBits = ((int)lhsTy.NumElements) * lhsTy.ElementType.BitWidth;
		// TODO: Relax this to "not wider than max legal integer type"?
		if (!dl.IsLegalInteger(numBits))
			return null;

		if (outerPred.IsEquality && (innerPred == CmpPredicate.INE))
		{
			let scalarTy = builder.mContext.GetInt(numBits);
			lhs = builder.CreateBitCast(lhs, scalarTy, scope $"{lhs.Name}.scalar");
			rhs = builder.CreateBitCast(rhs, scalarTy, scope $"{rhs.Name}.scalar");
			return CmpInst.Create(outerPred, lhs, rhs, inst.Name);
		}

		return null;
	}

	/// Fold (C / X) < 0.0 --> X < 0.0 if possible. Swap predicate if necessary.
	static Instruction FoldFCmpReciprocalAndZero(CmpInst inst, Instruction lhsi, Constant rhsc)
	{
		// When C is not 0.0 and infinities are not allowed:
		// (C / X) < 0.0 is a sign-bit test of X
		// (C / X) < 0.0 --> X < 0.0 (if C is positive)
		// (C / X) < 0.0 --> X > 0.0 (if C is negative, swap the predicate)
		//
		// Proof:
		// Multiply (C / X) < 0.0 by X * X / C.
		// - X is non zero, if it is the flag 'ninf' is violated.
		// - C defines the sign of X * X * C. Thus it also defines whether to swap
		//   the predicate. C is also non zero by definition.
		//
		// Thus X * X / C is non zero and the transformation is valid. [qed]
		CmpPredicate pred = inst.mPredicate;

		// Check that predicates are valid.
		if ((pred != .OGT) && (pred != .OLT) && (pred != .OGE) && (pred != .OLE))
			return null;

		// Check that RHS operand is zero.
		if (!Match(rhsc, m_AnyZeroFP()))
			return null;

		// Check fastmath flags ('ninf').
		if (!lhsi.HasNoInfs || !inst.HasNoInfs)
			return null;

		// Check the properties of the dividend. It must not be zero to avoid a
		// division by zero (see Proof).
		APFloat c = default;
		if (!Match(lhsi.GetOperand(0), m_APFloat(ref c)))
			return null;

		if (c.IsZero)
			return null;

		// Get swapped predicate if necessary.
		if (c.IsNegative)
			pred = inst.mPredicate.Swapped;

		return CmpInst.CreateWithCopiedFlags(pred, lhsi.GetOperand(1), rhsc, inst);
	}

	// Transform 'fptrunc(x) cmp C' to 'x cmp ext(C)' if possible.
	// Patterns include:
	//    fptrunc(x) <  C  -->  x <  ext(C)
	//    fptrunc(x) <= C  -->  x <= ext(C)
	//    fptrunc(x) >  C  -->  x >  ext(C)
	//    fptrunc(x) >= C  -->  x >= ext(C)
	// where 'ext(C)' is the extension of 'C' to the type of 'x' with a small bias
	// due to precision loss.
	static Instruction FoldFCmpFpTrunc(CmpInst inst, Instruction fpTrunc, Constant c)
	{
		CmpPredicate pred = inst.mPredicate;
		bool roundDown = false;

		if ((pred == .OGE) || (pred == .UGE) || (pred == .OLT) || (pred == .ULT))
			roundDown = true;
		else if ((pred == .OGT) || (pred == .UGT) || (pred == .OLE) || (pred == .ULE))
			roundDown = false;
		else
			return null;

		APFloat cValue = default;
		if (!Match(c, m_APFloat(ref cValue)))
			return null;

		if (cValue.IsNaN || cValue.IsInfinity)
			return null;

		APFloat ConvertFltSema(APFloat src, FloatKind sema)
		{
			return src.Convert(sema);
		}

		APFloat NextValue(APFloat value_, bool roundDown)
		{
			var nextValue = value_;
			nextValue = nextValue.Next(roundDown);
			return nextValue;
		}

		let nextCValue = NextValue(cValue, roundDown);

		let destType = fpTrunc.GetOperand(0).mType;
		let destFltSema = destType.ScalarType.FloatKind;

		let extCValue = ConvertFltSema(cValue, destFltSema);
		var extNextCValue = ConvertFltSema(nextCValue, destFltSema);

		// When 'NextCValue' is infinity, use an imaged 'NextCValue' that equals
		// 'CValue + bias' to avoid the infinity after conversion. The bias is
		// estimated as 'CValue - PrevCValue', where 'PrevCValue' is the previous
		// value of 'CValue'.
		if (nextCValue.IsInfinity)
		{
			let prevCValue = NextValue(cValue, !roundDown);
			let bias = ConvertFltSema(cValue - prevCValue, destFltSema);

			extNextCValue = extCValue + bias;
		}

		var extMidValue = (extCValue + extNextCValue).Scalbn(-1);

		let srcFltSema = c.mType.ScalarType.FloatKind;

		// 'MidValue' might be rounded to 'NextCValue'. Correct it here.
		let midValue = ConvertFltSema(extMidValue, srcFltSema);
		if (midValue != cValue)
			extMidValue = extMidValue.Next(!roundDown);

		// Check whether 'ExtMidValue' is a valid result since the assumption on
		// imaged 'NextCValue' might not hold for new float types.
		// ppc_fp128 can't pass here when converting from max float because of
		// APFloat implementation.
		if (nextCValue.IsInfinity)
		{
			// ExtMidValue --- narrowed ---> Finite
			if (ConvertFltSema(extMidValue, srcFltSema).IsInfinity)
				return null;

			// NextExtMidValue --- narrowed ---> Infinity
			let nextExtMidValue = NextValue(extMidValue, roundDown);
			if (ConvertFltSema(nextExtMidValue, srcFltSema).IsFinite)
				return null;
		}

		return CmpInst.CreateWithCopiedFlags(pred, fpTrunc.GetOperand(0), ConstantFP.Get(destType, extMidValue), inst);
	}

	/// Optimize fabs(X) compared with zero.
	static Instruction FoldFabsWithFcmpZero(CmpInst inst, InstCombiner ic)
	{
		Value x = null;
		if (!Match(inst.GetOperand(0), m_FAbs(m_Value(ref x))))
			return null;

		APFloat c = default;
		if (!Match(inst.GetOperand(1), m_APFloat(ref c)))
			return null;

		if (!(c.IsZero && !c.IsNegative))
		{
			if (!c.IsSmallestNormalized)
				return null;

			let f = inst.Func;
			let mode = f.GetDenormalMode(c.mKind);
			if ((mode.mInput == .PreserveSign) || (mode.mInput == .PositiveZero))
			{
				CmpInst ReplaceFCmp(CmpInst inst, CmpPredicate p, Value x)
				{
					let zero = ConstantFP.Zero(x.mType);
					return CmpInst.CreateWithCopiedFlags(p, x, zero, inst);
				}

				switch (inst.mPredicate)
				{
				case .OLT:
					// fcmp olt fabs(x), smallest_normalized_number -> fcmp oeq x, 0.0
					return ReplaceFCmp(inst, .OEQ, x);
				case .UGE:
					// fcmp uge fabs(x), smallest_normalized_number -> fcmp une x, 0.0
					return ReplaceFCmp(inst, .UNE, x);
				case .OGE:
					// fcmp oge fabs(x), smallest_normalized_number -> fcmp one x, 0.0
					return ReplaceFCmp(inst, .ONE, x);
				case .ULT:
					// fcmp ult fabs(x), smallest_normalized_number -> fcmp ueq x, 0.0
					return ReplaceFCmp(inst, .UEQ, x);
				default:
					break;
				}
			}

			return null;
		}

		Instruction ReplacePredAndOp0(CmpInst inst, CmpPredicate p, Value x)
		{
			inst.mPredicate = p;
			return ic.ReplaceOperand(inst, 0, x);
		}

		switch (inst.mPredicate)
		{
		case .UGE, .OLT:
			// fabs(X) >= 0.0 --> true
			// fabs(X) <  0.0 --> false
			Runtime.FatalError("fcmp should have simplified");
		case .OGT:
			// fabs(X) > 0.0 --> X != 0.0
			return ReplacePredAndOp0(inst, .ONE, x);
		case .UGT:
			// fabs(X) u> 0.0 --> X u!= 0.0
			return ReplacePredAndOp0(inst, .UNE, x);
		case .OLE:
			// fabs(X) <= 0.0 --> X == 0.0
			return ReplacePredAndOp0(inst, .OEQ, x);
		case .ULE:
			// fabs(X) u<= 0.0 --> X u== 0.0
			return ReplacePredAndOp0(inst, .UEQ, x);
		case .OGE:
			// fabs(X) >= 0.0 --> !isnan(X)
			return ReplacePredAndOp0(inst, .ORD, x);
		case .ULT:
			// fabs(X) u< 0.0 --> isnan(X)
			return ReplacePredAndOp0(inst, .UNO, x);
		case .OEQ, .UEQ, .ONE, .UNE, .ORD, .UNO:
			// Look through the fabs() because it doesn't change anything but the sign.
			// fabs(X) == 0.0 --> X == 0.0,
			// fabs(X) != 0.0 --> X != 0.0
			// isnan(fabs(X)) --> isnan(X)
			// !isnan(fabs(X) --> !isnan(X)
			return ReplacePredAndOp0(inst, inst.mPredicate, x);
		default:
			return null;
		}
	}

	/// Optimize sqrt(X) compared with zero.
	static Instruction FoldSqrtWithFcmpZero(CmpInst inst, InstCombiner ic)
	{
		Value x = null;
		if (!Match(inst.GetOperand(0), m_Sqrt(m_Value(ref x))))
			return null;

		if (!Match(inst.GetOperand(1), m_PosZeroFP()))
			return null;

		Instruction ReplacePredAndOp0(CmpPredicate p)
		{
			inst.mPredicate = p;
			return ic.ReplaceOperand(inst, 0, x);
		}

		// Clear ninf flag if sqrt doesn't have it.
		if (!((Instruction)inst.GetOperand(0)).HasNoInfs)
			inst.SetHasNoInfs(false);

		switch (inst.mPredicate)
		{
		case .OLT, .UGE:
			// sqrt(X) < 0.0 --> false
			// sqrt(X) u>= 0.0 --> true
			Runtime.FatalError("fcmp should have simplified");
		case .ULT, .ULE, .OGT, .OGE, .OEQ, .UNE:
			// sqrt(X) u< 0.0 --> X u< 0.0
			// sqrt(X) u<= 0.0 --> X u<= 0.0
			// sqrt(X) > 0.0 --> X > 0.0
			// sqrt(X) >= 0.0 --> X >= 0.0
			// sqrt(X) == 0.0 --> X == 0.0
			// sqrt(X) u!= 0.0 --> X u!= 0.0
			return ic.ReplaceOperand(inst, 0, x);
		case .OLE:
			// sqrt(X) <= 0.0 --> X == 0.0
			return ReplacePredAndOp0(.OEQ);
		case .UGT:
			// sqrt(X) u> 0.0 --> X u!= 0.0
			return ReplacePredAndOp0(.UNE);
		case .UEQ:
			// sqrt(X) u== 0.0 --> X u<= 0.0
			return ReplacePredAndOp0(.ULE);
		case .ONE:
			// sqrt(X) != 0.0 --> X > 0.0
			return ReplacePredAndOp0(.OGT);
		case .ORD:
			// !isnan(sqrt(X)) --> X >= 0.0
			return ReplacePredAndOp0(.OGE);
		case .UNO:
			// isnan(sqrt(X)) --> X u< 0.0
			return ReplacePredAndOp0(.ULT);
		default:
			Runtime.FatalError("Unexpected predicate!");
		}
	}

	static Instruction FoldFCmpFNegCommonOp(CmpInst inst)
	{
		CmpPredicate pred = inst.mPredicate;
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);

		// Canonicalize fneg as Op1.
		if (Match(op0, m_FNeg(m_Value())) && (!Match(op1, m_FNeg(m_Value()))))
		{
			Swap!(op0, op1);
			pred = inst.mPredicate.Swapped;
		}

		if (!Match(op1, m_FNeg(m_Specific(op0))))
			return null;

		// Replace the negated operand with 0.0:
		// fcmp Pred Op0, -Op0 --> fcmp Pred Op0, 0.0
		let zero = ConstantFP.Zero(op0.mType);
		return CmpInst.CreateWithCopiedFlags(pred, op0, zero, inst);
	}

	static Instruction FoldFCmpFSubIntoFCmp(CmpInst inst, Instruction lhsi, Constant rhsc, InstCombiner ci)
	{
		var inst;
		CmpPredicate pred = inst.mPredicate;
		let x = lhsi.GetOperand(0);
		let y = lhsi.GetOperand(1);
		switch (pred)
		{
		case .UGT, .ULT, .UNE, .OEQ, .OGE, .OLE:
			// The optimization is not valid if X and Y are infinities of the same
			// sign, i.e. the inf - inf = nan case. If the fsub has the ninf or nnan
			// flag then we can assume we do not have that case. Otherwise we might be
			// able to prove that either X or Y is not infinity.
			if (!lhsi.HasNoNaNs && !lhsi.HasNoInfs && !IsKnownNeverInfinity(y, ci.SimplifyQuery.GetWithInstruction(inst)) &&
				!IsKnownNeverInfinity(x, ci.SimplifyQuery.GetWithInstruction(inst)))
				break;

			fallthrough;
		case .OGT, .OLT, .ONE, .UEQ, .UGE, .ULE:
			// fcmp pred (x - y), 0 --> fcmp pred x, y
			if (Match(rhsc, m_AnyZeroFP()) && (inst.Func.GetDenormalMode(lhsi.mType.ScalarType.FloatKind) == DenormalMode.IEEE()))
			{
				ci.ReplaceOperand(inst, 0, x);
				ci.ReplaceOperand(inst, 1, y);
				inst.SetHasNoInfs(lhsi.HasNoInfs);
				if (lhsi.HasNoNaNs)
					inst.SetHasNoNaNs(true);
				return inst;
			}
		default:
			break;
		}

		return null;
	}

	static Instruction FoldFCmpWithFloorAndCeil(CmpInst inst, InstCombiner ic)
	{
		var lhs = inst.GetOperand(0);
		var rhs = inst.GetOperand(1);
		let opType = lhs.mType;
		CmpPredicate pred = inst.mPredicate;

		bool floorX = Match(lhs, m_Intrinsic(.Floor, m_Specific(rhs)));
		bool ceilX = Match(lhs, m_Intrinsic(.Ceil, m_Specific(rhs)));

		if (!floorX && !ceilX)
		{
			if ((floorX = Match(rhs, m_Intrinsic(.Floor, m_Specific(lhs)))) || (ceilX = Match(rhs, m_Intrinsic(.Ceil, m_Specific(lhs)))))
			{
				Swap!(lhs, rhs);
				pred = inst.mPredicate.Swapped;
			}
		}

		switch (pred)
		{
		case .OLE:
			// fcmp ole floor(x), x => fcmp ord x, 0
			if (floorX)
				return CmpInst.CreateWithCopiedFlags(.ORD, rhs, ConstantFP.Zero(opType), inst);
		case .OGT:
			// fcmp ogt floor(x), x => false
			if (floorX)
				return ic.ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
		case .OGE:
			// fcmp oge ceil(x), x => fcmp ord x, 0
			if (ceilX)
				return CmpInst.CreateWithCopiedFlags(.ORD, rhs, ConstantFP.Zero(opType), inst);
		case .OLT:
			// fcmp olt ceil(x), x => false
			if (ceilX)
				return ic.ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
		case .ULE:
			// fcmp ule floor(x), x => true
			if (floorX)
				return ic.ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
		case .UGT:
			// fcmp ugt floor(x), x => fcmp uno x, 0
			if (floorX)
				return CmpInst.CreateWithCopiedFlags(.UNO, rhs, ConstantFP.Zero(opType), inst);
		case .UGE:
			// fcmp uge ceil(x), x => true
			if (ceilX)
				return ic.ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
		case .ULT:
			// fcmp ult ceil(x), x => fcmp uno x, 0
			if (ceilX)
				return CmpInst.CreateWithCopiedFlags(.UNO, rhs, ConstantFP.Zero(opType), inst);
		default:
			break;
		}

		return null;
	}

	/// Returns true if a select that implements a min/max is redundant and
	/// select result can be replaced with its non-constant operand, e.g.,
	///   select ( (si/ui-to-fp A) <= C ), C, (si/ui-to-fp A)
	/// where C is the FP constant equal to the minimum integer value
	/// representable by A.
	static bool IsMinMaxCmpSelectEliminable(SelectPatternFlavor flavor, Value a, Value b)
	{
		APFloat apf = default;
		if (!Match(b, m_APFloat(ref apf)))
			return false;

		let inst = a as Instruction;
		if ((inst == null) || (!((inst.mOpcode == .SIToFP) || (inst.mOpcode == .UIToFP))))
			return false;

		bool isUnsigned = inst.mOpcode == .UIToFP;
		int bitWidth = inst.GetOperand(0).mType.ScalarSizeInBits;
		let intBoundary = (flavor == .FMaxNum) ? (isUnsigned ? APInt.Zero(bitWidth) : APInt.SignedMin(bitWidth)) :
			(isUnsigned ? APInt.AllOnes(bitWidth) : APInt.SignedMax(bitWidth));
		let convertedInt = apf.ConvertToInteger(bitWidth, isUnsigned, .TowardZero, let isExact);
		return isExact && (convertedInt == intBoundary);
	}

	/// This is called when we see this pattern:
	///   cmp pred (load (gep GV, ...)), cmpcst
	/// where GV is a global variable with a constant initializer. Try to simplify
	/// this into some simple computation that does not need the load. For example
	/// we can optimize "icmp eq (load (gep "foo", 0, i)), 0" into "icmp eq i, 3".
	///
	/// If AndCst is non-null, then the loaded value is masked with that constant
	/// before doing the comparison. This handles cases like "A[i]&4 == 0".
	public Instruction FoldCmpLoadFromIndexedGlobal(MemoryInst li, GetElementPtrInst gep, CmpInst ici, ConstantInt andCst = null)
	{
		let gv = GetUnderlyingObject(gep) as GlobalVariable;
		if (li.IsVolatile || (gv == null) || !gv.mIsConstant || !gv.HasDefinitiveInitializer)
			return null;

		let eltTy = li.mType;
		let eltSize = mLayout.TypeStoreSize(eltTy);
		if (eltSize.IsScalable)
			return null;

		let expr = Loads.DecomposeLinearExpression(mLayout, gep);
		if ((expr.mIndex == null) || (expr.mBasePtr != gv) || (expr.mOffset.Width > 64))
			return null;

		let init = gv.Initializer;
		let globalSize = mLayout.TypeAllocSize(init.mType);

		var idx = expr.mIndex;
		let stride = expr.mScale;
		let constOffset = expr.mOffset;

		// Allow an additional context offset, but only within the stride.
		if (!constOffset.ULt(stride))
			return null;

		// Don't handle overlapping loads for now.
		if (!stride.UGe(eltSize))
			return null;

		// Don't blow up on huge arrays.
		uint64 arrayElementCount = (globalSize - constOffset.ZExtValue + stride.ZExtValue - 1) / stride.ZExtValue;
		if (arrayElementCount > mMaxArraySizeForCombine)
			return null;

		const int cOverdefined = -3;
		const int cUndefined = -2;

		// Variables for our state machines.
		// FirstTrueElement/SecondTrueElement - Used to emit a comparison of the form
		// "i == 47 | i == 87", where 47 is the first index the condition is true for,
		// and 87 is the second (and last) index.  FirstTrueElement is -2 when
		// undefined, otherwise set to the first true element.  SecondTrueElement is
		// -2 when undefined, -3 when overdefined and >= 0 when that index is true.
		int firstTrueElement = cUndefined;
		int secondTrueElement = cUndefined;

		// FirstFalseElement/SecondFalseElement - Used to emit a comparison of the
		// form "i != 47 & i != 87".  Same state transitions as for true elements.
		int firstFalseElement = cUndefined;
		int secondFalseElement = cUndefined;

		// TrueRangeEnd/FalseRangeEnd - In conjunction with First*Element, these
		// define a state machine that triggers for ranges of values that the index
		// is true or false for.  This triggers on things like "abbbbc"[i] == 'b'.
		// This is -2 when undefined, -3 when overdefined, and otherwise the last
		// index in the range (inclusive).  We use -2 for undefined here because we
		// use relative comparisons and don't want 0-1 to match -1.
		int trueRangeEnd = cUndefined;
		int falseRangeEnd = cUndefined;

		// MagicBitvector - This is a magic bitvector where we set a bit if the
		// comparison is true for element 'i'.  If there are 64 elements or less in
		// the array, this will fully represent all the comparison results.
		uint64 magicBitvector = 0;

		// Scan the array and see if one of our patterns matches.
		let compareRHS = (Constant)ici.GetOperand(1);
		var offset = constOffset;
		for (int i = 0; i < (int)arrayElementCount; i++)
		{
			defer { offset += stride; }
			var elt = ConstantFolding.ConstantFoldLoadFromConst(init, eltTy, offset, mLayout);
			if (elt == null)
				return null;

			// If the element is masked, handle it.
			if (andCst != null)
			{
				elt = ConstantFolding.ConstantFoldBinaryOpOperands(.And, elt, andCst, mLayout);
				if (elt == null)
					return null;
			}

			// Find out if the comparison would be true or false for the i'th element.
			let c = ConstantFolding.ConstantFoldCompareInstOperands(ici.mPredicate, elt, compareRHS, mLayout, mLibrary);
			if (c == null)
				return null;

			// If the result is undef for this element, ignore it.
			if (c is UndefValue)
			{
				// Extend range state machines to cover this element in case there is an
				// undef in the middle of the range.
				if (trueRangeEnd == (((int)i) - 1))
					trueRangeEnd = i;
				if (falseRangeEnd == (((int)i) - 1))
					falseRangeEnd = i;
				continue;
			}

			// If we can't compute the result for any of the elements, we have to give
			// up evaluating the entire conditional.
			if (!(c is ConstantInt))
				return null;

			// Otherwise, we know if the comparison is true or false for this element,
			// update our state machines.
			bool isTrueForElt = !((ConstantInt)c).mValue.IsZero;

			// State machine for single/double/range index comparison.
			if (isTrueForElt)
			{
				// Update the TrueElement state machine.
				if (firstTrueElement == cUndefined)
				{
					trueRangeEnd = i;
					firstTrueElement = trueRangeEnd;
				}
				else
				{
					// First true element.
					// Update double-compare state machine.
					if (secondTrueElement == cUndefined)
						secondTrueElement = i;
					else
						secondTrueElement = cOverdefined;

					// Update range state machine.
					if (trueRangeEnd == (((int)i) - 1))
						trueRangeEnd = i;
					else
						trueRangeEnd = cOverdefined;
				}
			}
			else
			{
				// Update the FalseElement state machine.
				if (firstFalseElement == cUndefined)
				{
					falseRangeEnd = i;
					firstFalseElement = falseRangeEnd;
				}
				else
				{
					// First false element.
					// Update double-compare state machine.
					if (secondFalseElement == cUndefined)
						secondFalseElement = i;
					else
						secondFalseElement = cOverdefined;

					// Update range state machine.
					if (falseRangeEnd == (((int)i) - 1))
						falseRangeEnd = i;
					else
						falseRangeEnd = cOverdefined;
				}
			}

			// If this element is in range, update our magic bitvector.
			if ((i < 64) && isTrueForElt)
				magicBitvector |= (uint64)(1 << i);

			// If all of our states become overdefined, bail out early.  Since the
			// predicate is expensive, only check it every 8 elements.  This is only
			// really useful for really huge arrays.
			if (((i & 8) == 0) && (i >= 64) &&
				(secondTrueElement == cOverdefined) &&
				(secondFalseElement == cOverdefined) &&
				(trueRangeEnd == cOverdefined) &&
				(falseRangeEnd == cOverdefined))
				return null;
		}

		// Now that we've scanned the entire array, emit our new comparison(s).  We
		// order the state machines in complexity of the generated code.
		// If inbounds keyword is not present, Idx * Stride can overflow.
		// Let's assume that Stride is 2 and the wanted value is at offset 0.
		// Then, there are two possible values for Idx to match offset 0:
		// 0x00..00, 0x80..00.
		// Emitting 'icmp eq Idx, 0' isn't correct in this case because the
		// comparison is false if Idx was 0x80..00.
		// We need to erase the highest countTrailingZeros(ElementSize) bits of Idx.
		Value MaskIdx(Value index)
		{
			var idx = index;
			if (!expr.mFlags.IsInBounds && (stride.CountTrailingZeros() != 0))
			{
				Value mask = Constant.AllOnesValue(idx.mType);
				mask = mBuilder.CreateLShr(mask, (uint64)stride.CountTrailingZeros());
				idx = mBuilder.CreateAnd(idx, mask);
			}
			return idx;
		}

		// If the comparison is only true for one or two elements, emit direct
		// comparisons.
		if (secondTrueElement != cOverdefined)
		{
			idx = MaskIdx(idx);
			// None true -> false.
			if (firstTrueElement == cUndefined)
				return ReplaceInstUsesWith(ici, mBuilder.mContext.GetBool(false));

			let firstTrueIdx = ConstantInt.Get(idx.mType, (uint64)firstTrueElement);

			// True for one element -> 'i == 47'.
			if (secondTrueElement == cUndefined)
				return CmpInst.Create(.IEQ, idx, firstTrueIdx);

			// True for two elements -> 'i == 47 | i == 72'.
			let c1 = mBuilder.CreateICmpEQ(idx, firstTrueIdx);
			let secondTrueIdx = ConstantInt.Get(idx.mType, (uint64)secondTrueElement);
			let c2 = mBuilder.CreateICmpEQ(idx, secondTrueIdx);
			return Instruction.CreateOr(c1, c2);
		}

		// If the comparison is only false for one or two elements, emit direct
		// comparisons.
		if (secondFalseElement != cOverdefined)
		{
			idx = MaskIdx(idx);
			// None false -> true.
			if (firstFalseElement == cUndefined)
				return ReplaceInstUsesWith(ici, mBuilder.mContext.GetBool(true));

			let firstFalseIdx = ConstantInt.Get(idx.mType, (uint64)firstFalseElement);

			// False for one element -> 'i != 47'.
			if (secondFalseElement == cUndefined)
				return CmpInst.Create(.INE, idx, firstFalseIdx);

			// False for two elements -> 'i != 47 & i != 72'.
			let c1 = mBuilder.CreateICmpNE(idx, firstFalseIdx);
			let secondFalseIdx = ConstantInt.Get(idx.mType, (uint64)secondFalseElement);
			let c2 = mBuilder.CreateICmpNE(idx, secondFalseIdx);
			return Instruction.CreateAnd(c1, c2);
		}

		// If the comparison can be replaced with a range comparison for the elements
		// where it is true, emit the range check.
		if (trueRangeEnd != cOverdefined)
		{
			idx = MaskIdx(idx);

			// Generate (i-FirstTrue) <u (TrueRangeEnd-FirstTrue+1).
			if (firstTrueElement != 0)
			{
				let offs = ConstantInt.GetSigned(idx.mType, -firstTrueElement);
				idx = mBuilder.CreateAdd(idx, offs);
			}

			let end = ConstantInt.Get(idx.mType, (uint64)((trueRangeEnd - firstTrueElement) + 1));
			return CmpInst.Create(.IULT, idx, end);
		}

		// False range check.
		if (falseRangeEnd != cOverdefined)
		{
			idx = MaskIdx(idx);
			// Generate (i-FirstFalse) >u (FalseRangeEnd-FirstFalse).
			if (firstFalseElement != 0)
			{
				let offs = ConstantInt.GetSigned(idx.mType, -firstFalseElement);
				idx = mBuilder.CreateAdd(idx, offs);
			}

			let end = ConstantInt.Get(idx.mType, (uint64)(falseRangeEnd - firstFalseElement));
			return CmpInst.Create(.IUGT, idx, end);
		}

		{
			// If a magic bitvector captures the entire comparison state
			// of this load, replace it with computation that does:
			//   ((magic_cst >> i) & 1) != 0
			IRType ty = null;

			// Look for an appropriate type:
			// - The type of Idx if the magic fits
			// - The smallest fitting legal type
			if (arrayElementCount <= ((uint64)idx.mType.BitWidth))
				ty = idx.mType;
			else
				ty = mLayout.GetSmallestLegalIntType(init.Context, (int)arrayElementCount);

			if (ty != null)
			{
				idx = MaskIdx(idx);
				var v = mBuilder.CreateIntCast(idx, ty, false);
				v = mBuilder.CreateLShr(ConstantInt.Get(ty, magicBitvector), v);
				v = mBuilder.CreateAnd(ConstantInt.Get(ty, 1), v);
				return CmpInst.Create(.INE, v, ConstantInt.Get(ty, 0));
			}
		}

		return null;
	}

	/// Fold comparisons between a GEP instruction and something else. At this point
	/// we know that the GEP is on the LHS of the comparison.
	public Instruction FoldGEPICmp(User geplhs, Value rhs, SameSignPredicate cond, Instruction inst)
	{
		var rhs;
		// Don't transform signed compares of GEPs into index compares. Even if the
		// GEP is inbounds, the final add of the base pointer can have signed overflow
		// and would change the result of the icmp.
		// e.g. "&foo[0] <s &foo[1]" can't be folded to "true" because "foo" could be
		// the maximum signed value for the pointer type.
		if (cond.IsSigned)
			return null;

		// Look through bitcasts and addrspacecasts. We do not however want to remove
		// 0 GEPs.
		if (!(rhs is GetElementPtrInst))
			rhs = rhs.StripPointerCasts();

		bool CanFold(GEPNoWrapFlags nw)
		{
			if (cond.IsEquality)
				return true;

			// Unsigned predicates can be folded if the GEPs have *any* nowrap flags.
			return nw != GEPNoWrapFlags.None();
		}

		CmpInst NewICmp(GEPNoWrapFlags nw, Value op1, Value op2)
		{
			if (!nw.HasNoUnsignedWrap)
			{
				// Convert signed to unsigned comparison.
				return CmpInst.Create(cond.Signed, op1, op2);
			}

			let inst = CmpInst.Create(cond, op1, op2);
			inst.SetSameSign(nw.HasNoUnsignedSignedWrap);
			return inst;
		}

		let baseValue = scope CommonPointerBase(geplhs, rhs);
		if ((baseValue.mPtr == rhs) && CanFold(baseValue.mLHSNW) && !baseValue.IsExpensive)
		{
			// ((gep Ptr, OFFSET) cmp Ptr)   ---> (OFFSET cmp 0).
			let idxTy = mLayout.GetIndexType(geplhs.mType);
			let offset = EmitGEPOffsets(baseValue.mLHSGEPs, baseValue.mLHSNW, idxTy, true);
			return NewICmp(baseValue.mLHSNW, offset, Constant.NullValue(offset.mType));
		}

		if (geplhs.IsInBounds && cond.IsEquality && (rhs is Constant) && ((Constant)rhs).IsNullValue &&
			!IRFunction.IsNullPointerDefined(inst.Func, rhs.mType.AddressSpace))
		{
			// For most address spaces, an allocation can't be placed at null, but null
			// itself is treated as a 0 size allocation in the in bounds rules.  Thus,
			// the only valid inbounds address derived from null, is null itself.
			// Thus, we have four cases to consider:
			// 1) Base == nullptr, Offset == 0 -> inbounds, null
			// 2) Base == nullptr, Offset != 0 -> poison as the result is out of bounds
			// 3) Base != nullptr, Offset == (-base) -> poison (crossing allocations)
			// 4) Base != nullptr, Offset != (-base) -> nonnull (and possibly poison)
			//
			// (Note if we're indexing a type of size 0, that simply collapses into one
			//  of the buckets above.)
			//
			// In general, we're allowed to make values less poison (i.e. remove
			//   sources of full UB), so in this case, we just select between the two
			//   non-poison cases (1 and 4 above).
			//
			// For vectors, we apply the same reasoning on a per-lane basis.
			var baseValue = geplhs.GetOperand(0);
			if (geplhs.mType.IsVector && baseValue.mType.IsPointer)
			{
				let ec = geplhs.mType.ElementCount;
				baseValue = mBuilder.CreateVectorSplat(ec, baseValue);
			}
			return CmpInst.Create(cond, baseValue, ConstantExpr.PointerBitCastOrAddrSpaceCast((Constant)rhs, baseValue.mType));
		}
		else if (let geprhs = AsGEPOperator(rhs))
		{
			let nw = geplhs.GEPFlags & geprhs.GEPFlags;

			// If the base pointers are different, but the indices are the same, just
			// compare the base pointer.
			if (geplhs.GetOperand(0) != geprhs.GetOperand(0))
			{
				bool indicesTheSame = (geplhs.NumOperands == geprhs.NumOperands) && (geplhs.GetOperand(0).mType == geprhs.GetOperand(0).mType) &&
					(geplhs.GEPSourceType == geprhs.GEPSourceType);
				if (indicesTheSame)
				{
					for (int i = 1, int e = geplhs.NumOperands; i != e; i++)
					{
						if (geplhs.GetOperand(i) != geprhs.GetOperand(i))
						{
							indicesTheSame = false;
							break;
						}
					}
				}

				// If all indices are the same, just compare the base pointers.
				let baseType = geplhs.GetOperand(0).mType;
				if (indicesTheSame && (CmpInst.ResultType(baseType) == inst.mType) && CanFold(nw))
					return CmpInst.Create(cond, geplhs.GetOperand(0), geprhs.GetOperand(0));

				// If we're comparing GEPs with two base pointers that only differ in type
				// and both GEPs have only constant indices or just one use, then fold
				// the compare with the adjusted indices.
				// FIXME: Support vector of pointers.
				if (geplhs.IsInBounds && geprhs.IsInBounds && (geplhs.HasAllConstantIndices || geplhs.HasOneUse) &&
					(geprhs.HasAllConstantIndices || geprhs.HasOneUse) &&
					(geplhs.GetOperand(0).StripPointerCasts() == geprhs.GetOperand(0).StripPointerCasts()) && !geplhs.mType.IsVector)
				{
					var lOffset = EmitGEPOffset(geplhs);
					var rOffset = EmitGEPOffset(geprhs);

					// If we looked through an addrspacecast between different sized address
					// spaces, the LHS and RHS pointers are different sized
					// integers. Truncate to the smaller one.
					let lhsIndexTy = lOffset.mType;
					let rhsIndexTy = rOffset.mType;
					if (lhsIndexTy != rhsIndexTy)
					{
						if (((uint64)lhsIndexTy.PrimitiveSizeInBits) < ((uint64)rhsIndexTy.PrimitiveSizeInBits))
							rOffset = mBuilder.CreateTrunc(rOffset, lhsIndexTy);
						else
							lOffset = mBuilder.CreateTrunc(lOffset, rhsIndexTy);
					}

					let cmp = mBuilder.CreateICmp(cond.Signed, lOffset, rOffset);
					return ReplaceInstUsesWith(inst, cmp);
				}
			}

			if ((geplhs.GetOperand(0) == geprhs.GetOperand(0)) && (geplhs.NumOperands == geprhs.NumOperands) &&
				(geplhs.GEPSourceType == geprhs.GEPSourceType))
			{
				// If the GEPs only differ by one index, compare it.
				int numDifferences = 0;
				// Keep track of # differences.
				int diffOperand = 0;
				// The operand that differs.
				for (int i = 1, int e = geprhs.NumOperands; i != e; i++)
				{
					if (geplhs.GetOperand(i) != geprhs.GetOperand(i))
					{
						let lhsType = geplhs.GetOperand(i).mType;
						let rhsType = geprhs.GetOperand(i).mType;
						// FIXME: Better support for vector of pointers.
						if ((((uint64)lhsType.PrimitiveSizeInBits) != ((uint64)rhsType.PrimitiveSizeInBits)) ||
							(geplhs.mType.IsVector && (!lhsType.IsVector || !rhsType.IsVector)))
						{
							// Irreconcilable differences.
							numDifferences = 2;
							break;
						}

						if (numDifferences++ != 0)
							break;
						diffOperand = i;
					}
				}

				if (numDifferences == 0)
				{
					// SAME GEP?
					return ReplaceInstUsesWith(inst, ConstantInt.Get(inst.mType, cond.IsTrueWhenEqual ? 1 : 0));
				}
				else if ((numDifferences == 1) && (nw != GEPNoWrapFlags.None()))
				{
					// No comparison is needed here.
					// If two GEPs only differ by an index, compare them.
					// Note that nowrap flags are always needed when comparing two indices.
					let lhsv = geplhs.GetOperand(diffOperand);
					let rhsv = geprhs.GetOperand(diffOperand);
					return NewICmp(nw, lhsv, rhsv);
				}
			}

			if ((baseValue.mPtr != null) && CanFold(baseValue.mLHSNW & baseValue.mRHSNW) && !baseValue.IsExpensive)
			{
				// ((gep Ptr, OFFSET1) cmp (gep Ptr, OFFSET2)  --->  (OFFSET1 cmp OFFSET2)
				let idxTy = mLayout.GetIndexType(geplhs.mType);
				let l = EmitGEPOffsets(baseValue.mLHSGEPs, baseValue.mLHSNW, idxTy, true);
				let r = EmitGEPOffsets(baseValue.mRHSGEPs, baseValue.mRHSNW, idxTy, true);
				return NewICmp(baseValue.mLHSNW & baseValue.mRHSNW, l, r);
			}
		}

		// Try convert this to an indexed compare by looking through PHIs/casts as a
		// last resort.
		return TransformToIndexedCompare(geplhs, rhs, cond, mLayout, this);
	}

	/// Collects the equality comparisons of an alloca, which do not count as captures.
	class CmpCaptureTracker : CaptureTracker
	{
		public Value mAlloca;
		public bool mCaptured;
		public SetVector<Instruction> mICmps = new .() ~ delete _;
		/// Which operands of a comparison are based on the alloca, as a bit mask.
		public Dictionary<Instruction, int> mOperands = new .() ~ delete _;

		public override void TooManyUses() { mCaptured = true; }

		public override Action Captured(Use* use, UseCaptureInfo info)
		{
			// We need to check that U is based *only* on the alloca, and doesn't
			// have other contributions from a select/phi operand.
			// TODO: We could check whether getUnderlyingObjects() reduces to one
			// object, which would allow looking through phi nodes.
			let user = use.mUser as Instruction;
			if ((user != null) && (user.mOpcode == .ICmp) && ((CmpInst)user).mPredicate.IsEquality && (GetUnderlyingObject(use.mValue) == mAlloca))
			{
				mICmps.Add(user);
				mOperands.TryGetValue(user, var mask);
				mOperands[user] = mask | (1 << use.OperandIndex);
				return .Continue;
			}

			mCaptured = true;
			return .Stop;
		}
	}

	public bool FoldAllocaCmp(AllocaInst alloca)
	{
		// It would be tempting to fold away comparisons between allocas and any
		// pointer not based on that alloca (e.g. an argument). However, even
		// though such pointers cannot alias, they can still compare equal.
		//
		// But LLVM doesn't specify where allocas get their memory, so if the alloca
		// doesn't escape we can argue that it's impossible to guess its value, and we
		// can therefore act as if any such guesses are wrong.
		//
		// However, we need to ensure that this folding is consistent: We can't fold
		// one comparison to false, and then leave a different comparison against the
		// same value alone (as it might evaluate to true at runtime, leading to a
		// contradiction). As such, this code ensures that all comparisons are folded
		// at the same time, and there are no other escapes.

		// The value of the map is a bit mask of which icmp operands the alloca is
		// used in.
		// TODO(captures): Use UseCaptureInfo.
		// We need to check that U is based *only* on the alloca, and doesn't
		// have other contributions from a select/phi operand.
		// TODO: We could check whether getUnderlyingObjects() reduces to one
		// object, which would allow looking through phi nodes.
		// Collect equality icmps of the alloca, and don't treat them as
		// captures.
		var tracker = scope CmpCaptureTracker()
		{
			mAlloca = alloca
		};
		CaptureTracking.Track(alloca, tracker);
		if (tracker.mCaptured)
			return false;

		bool changed = false;
		for (let user in tracker.mICmps)
		{
			let iCmp = (CmpInst)user;
			switch (tracker.mOperands[iCmp])
			{
			case 1, 2:
				// The alloca is only used in one icmp operand. Assume that the
				// equality is false.
				let res = ConstantInt.Get(iCmp.mType, (iCmp.mPredicate == .INE) ? 1 : 0);
				ReplaceInstUsesWith(iCmp, res);
				EraseInstFromFunction(iCmp);
				changed = true;
			case 3:
				break;
			// Both icmp operands are based on the alloca, so this is comparing
			// pointer offsets, without leaking any information about the address
			// of the alloca. Ignore such comparisons.
			default:
				Runtime.FatalError("Cannot happen");
			}
		}

		return changed;
	}

	/// Fold "icmp pred (X+C), X".
	public Instruction FoldICmpAddOpConst(Value x, APInt c, SameSignPredicate pred)
	{
		// From this point on, we know that (X+C <= X) --> (X+C < X) because C != 0,
		// so the values can never be equal.  Similarly for all other "or equals"
		// operators.

		// (X+1) <u X        --> X >u (MAXUINT-1)        --> X == 255
		// (X+2) <u X        --> X >u (MAXUINT-2)        --> X > 253
		// (X+MAXUINT) <u X  --> X >u (MAXUINT-MAXUINT)  --> X != 0
		if ((pred == CmpPredicate.IULT) || (pred == CmpPredicate.IULE))
		{
			let r = ConstantInt.Get(x.mType, APInt.AllOnes(c.Width) - c);
			return CmpInst.Create(.IUGT, x, r);
		}

		// (X+1) >u X        --> X <u (0-1)        --> X != 255
		// (X+2) >u X        --> X <u (0-2)        --> X <u 254
		// (X+MAXUINT) >u X  --> X <u (0-MAXUINT)  --> X <u 1  --> X == 0
		if ((pred == CmpPredicate.IUGT) || (pred == CmpPredicate.IUGE))
			return CmpInst.Create(.IULT, x, ConstantInt.Get(x.mType, -c));

		let sMax = APInt.SignedMax(c.Width);

		// (X+ 1) <s X       --> X >s (MAXSINT-1)          --> X == 127
		// (X+ 2) <s X       --> X >s (MAXSINT-2)          --> X >s 125
		// (X+MAXSINT) <s X  --> X >s (MAXSINT-MAXSINT)    --> X >s 0
		// (X+MINSINT) <s X  --> X >s (MAXSINT-MINSINT)    --> X >s -1
		// (X+ -2) <s X      --> X >s (MAXSINT- -2)        --> X >s 126
		// (X+ -1) <s X      --> X >s (MAXSINT- -1)        --> X != 127
		if ((pred == CmpPredicate.ISLT) || (pred == CmpPredicate.ISLE))
			return CmpInst.Create(.ISGT, x, ConstantInt.Get(x.mType, sMax - c));

		// (X+ 1) >s X       --> X <s (MAXSINT-(1-1))       --> X != 127
		// (X+ 2) >s X       --> X <s (MAXSINT-(2-1))       --> X <s 126
		// (X+MAXSINT) >s X  --> X <s (MAXSINT-(MAXSINT-1)) --> X <s 1
		// (X+MINSINT) >s X  --> X <s (MAXSINT-(MINSINT-1)) --> X <s -2
		// (X+ -2) >s X      --> X <s (MAXSINT-(-2-1))      --> X <s -126
		// (X+ -1) >s X      --> X <s (MAXSINT-(-1-1))      --> X == -128
		return CmpInst.Create(.ISLT, x, ConstantInt.Get(x.mType, sMax - (c - APInt(c.Width, 1))));
	}

	/// Handle "(icmp eq/ne (ashr/lshr AP2, A), AP1)" ->
	/// (icmp eq/ne A, Log2(AP2/AP1)) ->
	/// (icmp eq/ne A, Log2(AP2) - Log2(AP1)).
	public Instruction FoldICmpShrConstConst(CmpInst inst, Value a, APInt ap1, APInt ap2)
	{
		CmpInst GetICmp(CmpPredicate pred, Value lhs, Value rhs)
		{
			return CmpInst.Create((inst.mPredicate == CmpPredicate.INE) ? pred.Inverse : pred, lhs, rhs);
		}

		// Don't bother doing any work for cases which InstSimplify handles.
		if (ap2.IsZero)
			return null;

		bool isAShr = IsAShrOperator(inst.GetOperand(0));
		if (isAShr)
		{
			if (ap2.IsAllOnes)
				return null;
			if (ap2.IsNegative != ap1.IsNegative)
				return null;
			if (ap2.SGt(ap1))
				return null;
		}

		if (ap1.IsZero)
		{
			// 'A' must be large enough to shift out the highest set bit.
			return GetICmp(CmpPredicate.IUGT, a, ConstantInt.Get(a.mType, (uint64)ap2.LogBase2));
		}

		if (ap1 == ap2)
			return GetICmp(CmpPredicate.IEQ, a, Constant.NullValue(a.mType));

		int shift = 0;
		if (isAShr && ap1.IsNegative)
			shift = ap1.CountLeadingOnes() - ap2.CountLeadingOnes();
		else
			shift = ap1.CountLeadingZeros() - ap2.CountLeadingZeros();

		if (shift > 0)
		{
			if (isAShr && (ap1 == ap2.AShr(shift)))
			{
				// There are multiple solutions if we are comparing against -1 and the LHS
				// of the ashr is not a power of two.
				if (ap1.IsAllOnes && !ap2.IsPowerOf2)
					return GetICmp(CmpPredicate.IUGE, a, ConstantInt.Get(a.mType, (uint64)shift));
				return GetICmp(CmpPredicate.IEQ, a, ConstantInt.Get(a.mType, (uint64)shift));
			}
			else if (ap1 == ap2.LShr(shift))
				return GetICmp(CmpPredicate.IEQ, a, ConstantInt.Get(a.mType, (uint64)shift));
		}

		// Shifting const2 will never be equal to const1.
		// FIXME: This should always be handled by InstSimplify?
		let torF = ConstantInt.Get(inst.mType, (inst.mPredicate == CmpPredicate.INE) ? 1 : 0);
		return ReplaceInstUsesWith(inst, torF);
	}

	/// Handle "(icmp eq/ne (shl AP2, A), AP1)" ->
	/// (icmp eq/ne A, TrailingZeros(AP1) - TrailingZeros(AP2)).
	public Instruction FoldICmpShlConstConst(CmpInst inst, Value a, APInt ap1, APInt ap2)
	{
		CmpInst GetICmp(CmpPredicate pred, Value lhs, Value rhs)
		{
			return CmpInst.Create((inst.mPredicate == CmpPredicate.INE) ? pred.Inverse : pred, lhs, rhs);
		}

		// Don't bother doing any work for cases which InstSimplify handles.
		if (ap2.IsZero)
			return null;

		int ap2TrailingZeros = ap2.CountTrailingZeros();

		if (ap1.IsZero && (ap2TrailingZeros != 0))
			return GetICmp(CmpPredicate.IUGE, a, ConstantInt.Get(a.mType, (uint64)(ap2.Width - ap2TrailingZeros)));

		if (ap1 == ap2)
			return GetICmp(CmpPredicate.IEQ, a, Constant.NullValue(a.mType));

		// Get the distance between the lowest bits that are set.
		int shift = ap1.CountTrailingZeros() - ap2TrailingZeros;

		if ((shift > 0) && (ap2.Shl(shift) == ap1))
			return GetICmp(CmpPredicate.IEQ, a, ConstantInt.Get(a.mType, (uint64)shift));

		// Shifting const2 will never be equal to const1.
		// FIXME: This should always be handled by InstSimplify?
		let torF = ConstantInt.Get(inst.mType, (inst.mPredicate == CmpPredicate.INE) ? 1 : 0);
		return ReplaceInstUsesWith(inst, torF);
	}

	/// If we have:
	///   icmp eq/ne (urem/srem %x, %y), 0
	/// iff %y is a power-of-two, we can replace this with a bit test:
	///   icmp eq/ne (and %x, (add %y, -1)), 0
	public Instruction FoldIRemByPowerOfTwoToBitTest(CmpInst inst)
	{
		// This fold is only valid for equality predicates.
		if (!inst.mPredicate.IsEquality)
			return null;
		SameSignPredicate pred = .();
		Value x = null;
		Value y = null;
		Value zero = null;
		if (!Match(inst, m_ICmp(ref pred, m_OneUse(m_IRem(m_Value(ref x), m_Value(ref y))), m_CombineAnd(m_Zero(), m_Value(ref zero)))))
			return null;
		if (!IsKnownToBeAPowerOfTwo(y, true, inst))
			return null;
		// This may increase instruction count, we don't enforce that Y is a constant.
		let mask = mBuilder.CreateAdd(y, Constant.AllOnesValue(y.mType));
		let masked = mBuilder.CreateAnd(x, mask);
		return CmpInst.Create(pred, masked, zero);
	}

	/// Fold equality-comparison between zero and any (maybe truncated) right-shift
	/// by one-less-than-bitwidth into a sign test on the original value.
	public Instruction FoldSignBitTest(CmpInst inst)
	{
		Instruction val = null;
		SameSignPredicate pred = .();
		if (!inst.mPredicate.IsEquality || (!Match(inst, m_ICmp(ref pred, m_Instruction(ref val), m_Zero()))))
			return null;

		Value x = null;
		IRType xTy = null;

		Constant c = null;
		if (Match(val, m_TruncOrSelf(m_Shr(m_Value(ref x), m_Constant(ref c)))))
		{
			xTy = x.mType;
			int xBitWidth = xTy.ScalarSizeInBits;
			if (!Match(c, m_SpecificInt_ICMP(CmpPredicate.IEQ, APInt(xBitWidth, (uint64)(xBitWidth - 1)))))
				return null;
		}
		else if (IsBinaryOperator(val) && ((x = ReassociateShiftAmtsOfTwoSameDirectionShifts(val, mSQ.GetWithInstruction(val), true)) != null))
			xTy = x.mType;
		else
			return null;

		return CmpInst.Create((pred == CmpPredicate.IEQ) ? CmpPredicate.ISGE : CmpPredicate.ISLT, x, Constant.NullValue(xTy));
	}

	// Handle  icmp pred X, 0
	public Instruction FoldICmpWithZero(CmpInst cmp)
	{
		CmpPredicate pred = cmp.mPredicate;
		if (!Match(cmp.GetOperand(1), m_Zero()))
			return null;

		// (icmp sgt smin(PosA, B) 0) -> (icmp sgt B 0)
		if (pred == .ISGT)
		{
			Value a = null;
			Value b = null;
			if (Match(cmp.GetOperand(0), m_SMin(m_Value(ref a), m_Value(ref b))))
			{
				if (IsKnownPositive(a, mSQ.GetWithInstruction(cmp)))
					return CmpInst.Create(pred, b, cmp.GetOperand(1));
				if (IsKnownPositive(b, mSQ.GetWithInstruction(cmp)))
					return CmpInst.Create(pred, a, cmp.GetOperand(1));
			}
		}

		if (let new_ = FoldIRemByPowerOfTwoToBitTest(cmp))
			return new_;

		// Given:
		//   icmp eq/ne (urem %x, %y), 0
		// Iff %x has 0 or 1 bits set, and %y has at least 2 bits set, omit 'urem':
		//   icmp eq/ne %x, 0
		Value x = null;
		Value y = null;
		if (Match(cmp.GetOperand(0), m_URem(m_Value(ref x), m_Value(ref y))) && pred.IsEquality)
		{
			let xKnown = ComputeKnownBits(x, cmp);
			let yKnown = ComputeKnownBits(y, cmp);
			if ((xKnown.CountMaxPopulation == 1) && (yKnown.CountMinPopulation >= 2))
				return CmpInst.Create(pred, x, cmp.GetOperand(1));
		}

		// (icmp eq/ne (mul X Y)) -> (icmp eq/ne X/Y) if we know about whether X/Y are
		// odd/non-zero/there is no overflow.
		if (Match(cmp.GetOperand(0), m_Mul(m_Value(ref x), m_Value(ref y))) && pred.IsEquality)
		{
			let xKnown = ComputeKnownBits(x, cmp);
			// if X % 2 != 0
			//    (icmp eq/ne Y)
			if (xKnown.CountMaxTrailingZeros == 0)
				return CmpInst.Create(pred, y, cmp.GetOperand(1));

			let yKnown = ComputeKnownBits(y, cmp);
			// if Y % 2 != 0
			//    (icmp eq/ne X)
			if (yKnown.CountMaxTrailingZeros == 0)
				return CmpInst.Create(pred, x, cmp.GetOperand(1));

			let bo0 = (User)cmp.GetOperand(0);
			if (bo0.HasNoUnsignedWrap || bo0.HasNoSignedWrap)
			{
				let q = mSQ.GetWithInstruction(cmp);

				// `isKnownNonZero` does more analysis than just `!KnownBits.One.isZero()`
				// but to avoid unnecessary work, first just if this is an obvious case.
				// if X non-zero and NoOverflow(X * Y)
				//    (icmp eq/ne Y)
				if (!xKnown.mOne.IsZero || ValueTracking.IsKnownNonZero(x, q))
					return CmpInst.Create(pred, y, cmp.GetOperand(1));

				// if Y non-zero and NoOverflow(X * Y)
				//    (icmp eq/ne X)
				if (!yKnown.mOne.IsZero || ValueTracking.IsKnownNonZero(y, q))
					return CmpInst.Create(pred, x, cmp.GetOperand(1));
			}
			// Note, we are skipping cases:
			//      if Y % 2 != 0 AND X % 2 != 0
			//          (false/true)
			//      if X non-zero and Y non-zero and NoOverflow(X * Y)
			//          (false/true)
			// Those can be simplified later as we would have already replaced the (icmp
			// eq/ne (mul X, Y)) with (icmp eq/ne X/Y) and if X/Y is known non-zero that
			// will fold to a constant elsewhere.
		}

		// (icmp eq/ne f(X), 0) -> (icmp eq/ne X, 0)
		// where f(X) == 0 if and only if X == 0
		if (pred.IsEquality)
		{
			if (let stripped = StripNullTest(cmp.GetOperand(0)))
				return CmpInst.Create(pred, stripped, Constant.NullValue(stripped.mType));
		}

		return null;
	}

	/// Fold icmp eq (num + mask) & ~mask, num
	///      to
	///      icmp eq (and num, mask), 0
	/// Where mask is a low bit mask.
	public Instruction FoldIsMultipleOfAPowerOfTwo(CmpInst cmp)
	{
		Value num = null;
		SameSignPredicate pred = .();
		APInt mask = default;
		APInt neg = default;

		if (!Match(cmp, m_c_ICmp(ref pred, m_Value(ref num),
			m_OneUse(m_c_And(m_OneUse(m_c_Add(m_Deferred(ref num), m_LowBitMask(ref mask))), m_APInt(ref neg))))))
			return null;

		if (neg != (~mask))
			return null;

		if (!pred.IsEquality)
			return null;

		// Create new icmp eq (num & mask), 0
		let newAnd = mBuilder.CreateAnd(num, mask);
		let zero = Constant.NullValue(num.mType);

		return CmpInst.Create(pred, newAnd, zero);
	}

	/// Fold icmp Pred X, C.
	/// TODO: This code structure does not make sense. The saturating add fold
	/// should be moved to some other helper and extended as noted below (it is also
	/// possible that code has been made unnecessary - do we canonicalize IR to
	/// overflow/saturating intrinsics or not?).
	public Instruction FoldICmpWithConstant(CmpInst cmp)
	{
		// Match the following pattern, which is a common idiom when writing
		// overflow-safe integer arithmetic functions. The source performs an addition
		// in wider type and explicitly checks for overflow using comparisons against
		// INT_MIN and INT_MAX. Simplify by using the sadd_with_overflow intrinsic.
		//
		// TODO: This could probably be generalized to handle other overflow-safe
		// operations if we worked out the formulas to compute the appropriate magic
		// constants.
		//
		// sum = a + b
		// if (sum+128 >u 255)  ...  -> llvm.sadd.with.overflow.i8
		CmpPredicate pred = cmp.mPredicate;
		let op0 = cmp.GetOperand(0);
		let op1 = cmp.GetOperand(1);
		Value a = null;
		Value b = null;
		ConstantInt ci = null;
		ConstantInt ci2 = null;
		// I = icmp ugt (add (add A, B), CI2), CI
		if ((pred == .IUGT) && Match(op1, m_ConstantInt(ref ci)) && Match(op0, m_Add(m_Add(m_Value(ref a), m_Value(ref b)), m_ConstantInt(ref ci2))))
		{
			if (let res = ProcessUGTADDCSTADD(cmp, a, b, ci2, ci, this))
				return res;
		}

		// icmp(phi(C1, C2, ...), C) -> phi(icmp(C1, C), icmp(C2, C), ...).
		let c = op1 as Constant;
		if (c == null)
			return null;

		if (let phi = op0 as PHINode)
		{
			if (AllOf(phi.IncomingValues, scope (value) => value is Constant))
			{
				let ops = scope List<Constant>();
				for (let v in phi.IncomingValues)
				{
					let res = ConstantFolding.ConstantFoldCompareInstOperands(pred, (Constant)v, c, mLayout);
					if (res == null)
						return null;
					ops.Add(res);
				}
				mBuilder.SetInsertPoint(phi);
				let newPhi = mBuilder.CreatePHI(cmp.mType, phi.NumIncoming);
				for (int i < ops.Count)
					newPhi.AddIncoming(ops[i], phi.GetIncomingBlock(i));
				return ReplaceInstUsesWith(cmp, newPhi);
			}
		}

		if (let r = TryFoldInstWithCtpopWithNot(cmp))
			return r;

		return null;
	}

	/// Canonicalize icmp instructions based on dominating conditions.
	public Instruction FoldICmpWithDominatingICmp(CmpInst cmp)
	{
		// We already checked simple implication in InstSimplify, only handle complex
		// cases here.
		var x = cmp.GetOperand(0);
		let y = cmp.GetOperand(1);
		APInt c = default;
		if (!Match(y, m_APInt(ref c)))
			return null;

		CmpPredicate pred = cmp.mPredicate;
		let cr = ConstantRange.MakeExactICmpRegion(pred, c);

		Instruction HandleDomCond(CmpPredicate domPred, APInt domC)
		{
			// We have 2 compares of a variable with constants. Calculate the constant
			// ranges of those compares to see if we can transform the 2nd compare:
			// DomBB:
			//   DomCond = icmp DomPred X, DomC
			//   br DomCond, CmpBB, FalseBB
			// CmpBB:
			//   Cmp = icmp Pred X, C
			let dominatingCR = ConstantRange.MakeExactICmpRegion(domPred, domC);
			let intersection = dominatingCR.IntersectWith(cr);
			let difference = dominatingCR.Difference(cr);
			if (intersection.IsEmptySet)
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(false));
			if (difference.IsEmptySet)
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(true));

			// Canonicalizing a sign bit comparison that gets used in a branch,
			// pessimizes codegen by generating branch on zero instruction instead
			// of a test and branch. So we avoid canonicalizing in such situations
			// because test and branch instruction has better branch displacement
			// than compare and branch instruction.
			bool unusedBit = false;
			bool isSignBit = IsSignBitCheck(pred, c, ref unusedBit);
			if (cmp.mPredicate.IsEquality || (isSignBit && HasBranchUse(cmp)))
				return null;

			// Avoid an infinite loop with min/max canonicalization.
			// TODO: This will be unnecessary if we canonicalize to min/max intrinsics.
			if (cmp.HasOneUse && Match(cmp.UserBack, m_MaxOrMin(m_Value(), m_Value())))
				return null;

			if (let eqC = intersection.SingleElement)
				return CmpInst.Create(.IEQ, x, ConstantInt.Get(mBuilder.mContext, eqC));
			if (let neC = difference.SingleElement)
				return CmpInst.Create(.INE, x, ConstantInt.Get(mBuilder.mContext, neC));
			return null;
		}

		for (let bi in mDomConditions.ConditionsFor(x))
		{
			SameSignPredicate domPred = .();
			APInt domC = default;
			if (!Match(bi.GetOperand(0), m_ICmp(ref domPred, m_Specific(x), m_APInt(ref domC))))
				continue;

			let edge0 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(0));
			if (mTree.Dominates(edge0, cmp.mParent))
			{
				if (let v = HandleDomCond(domPred, domC))
					return v;
			}
			else
			{
				let edge1 = BasicBlockEdge(bi.mParent, bi.GetSuccessor(1));
				if (mTree.Dominates(edge1, cmp.mParent))
				{
					if (let v = HandleDomCond(domPred.Inverse, domC))
						return v;
				}
			}
		}

		return null;
	}

	/// Fold icmp (trunc X), C.
	public Instruction FoldICmpTruncConstant(CmpInst cmp, Instruction trunc, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		let x = trunc.GetOperand(0);
		let srcTy = x.mType;
		int dstBits = trunc.mType.ScalarSizeInBits;
		int srcBits = srcTy.ScalarSizeInBits;

		// Match (icmp pred (trunc nuw/nsw X), C)
		// Which we can convert to (icmp pred X, (sext/zext C))
		if (ShouldChangeType(trunc.mType, srcTy))
		{
			if (trunc.HasNoSignedWrap)
				return CmpInst.Create(pred, x, ConstantInt.Get(srcTy, c.SExt(srcBits)));
			if (!cmp.mPredicate.IsSigned && trunc.HasNoUnsignedWrap)
				return CmpInst.Create(pred, x, ConstantInt.Get(srcTy, c.ZExt(srcBits)));
		}

		if (c.IsOne && (c.Width > 1))
		{
			// icmp slt trunc(signum(V)) 1 --> icmp slt V, 1
			Value v = null;
			if ((pred == .ISLT) && Match(x, m_Signum(m_Value(ref v))))
				return CmpInst.Create(.ISLT, v, ConstantInt.Get(v.mType, 1));
		}

		// TODO: Handle non-equality predicates.
		Value y = null;
		APInt pow2 = default;
		if (cmp.mPredicate.IsEquality && Match(x, m_Shl(m_Power2(ref pow2), m_Value(ref y))) && (dstBits > pow2.LogBase2))
		{
			// (trunc (Pow2 << Y) to iN) == 0 --> Y u>= N - log2(Pow2)
			// (trunc (Pow2 << Y) to iN) != 0 --> Y u<  N - log2(Pow2)
			// iff N > log2(Pow2)
			if (c.IsZero)
			{
				CmpPredicate newPred = (pred == CmpPredicate.IEQ) ? CmpPredicate.IUGE : CmpPredicate.IULT;
				return CmpInst.Create(newPred, y, ConstantInt.Get(srcTy, (uint64)(dstBits - pow2.LogBase2)));
			}
			// (trunc (Pow2 << Y) to iN) == 2**C --> Y == C - log2(Pow2)
			// (trunc (Pow2 << Y) to iN) != 2**C --> Y != C - log2(Pow2)
			if (c.IsPowerOf2)
				return CmpInst.Create(pred, y, ConstantInt.Get(srcTy, (uint64)(c.LogBase2 - pow2.LogBase2)));
		}

		if (cmp.mPredicate.IsEquality && (trunc.HasOneUse || trunc.HasNoUnsignedWrap))
		{
			// Canonicalize to a mask and wider compare if the wide type is suitable:
			// (trunc X to i8) == C --> (X & 0xff) == (zext C)
			if (!srcTy.IsVector && ShouldChangeType(dstBits, srcBits))
			{
				let mask = ConstantInt.Get(srcTy, APInt.LowBitsSet(srcBits, dstBits));
				let and = trunc.HasNoUnsignedWrap ? x : mBuilder.CreateAnd(x, mask);
				let wideC = ConstantInt.Get(srcTy, c.ZExt(srcBits));
				return CmpInst.Create(pred, and, wideC);
			}

			// Simplify icmp eq (trunc x to i8), 42 -> icmp eq x, 42|highbits if all
			// of the high bits truncated out of x are known.
			let known = ComputeKnownBits(x, cmp);

			// If all the high bits are known, we can do this xform.
			if ((known.mZero | known.mOne).CountLeadingOnes() >= (srcBits - dstBits))
			{
				// Pull in the high bits from known-ones set.
				var newRHS = c.ZExt(srcBits);
				newRHS |= known.mOne & APInt.HighBitsSet(srcBits, srcBits - dstBits);
				return CmpInst.Create(pred, x, ConstantInt.Get(srcTy, newRHS));
			}
		}

		// Look through truncated right-shift of the sign-bit for a sign-bit check:
		// trunc iN (ShOp >> ShAmtC) to i[N - ShAmtC] < 0  --> ShOp <  0
		// trunc iN (ShOp >> ShAmtC) to i[N - ShAmtC] > -1 --> ShOp > -1
		Value shOp = null;
		uint64 shAmt = 0;
		bool trueIfSigned = false;
		if (IsSignBitCheck(pred, c, ref trueIfSigned) && Match(x, m_Shr(m_Value(ref shOp), m_ConstantInt(ref shAmt))) &&
			(((uint64)dstBits) == (((uint64)srcBits) - shAmt)))
			return trueIfSigned ? CmpInst.Create(.ISLT, shOp, Constant.NullValue(srcTy)) : CmpInst.Create(.ISGT, shOp, Constant.AllOnesValue(srcTy));

		return null;
	}

	/// Fold icmp (trunc nuw/nsw X), (trunc nuw/nsw Y).
	/// Fold icmp (trunc nuw/nsw X), (zext/sext Y).
	public Instruction FoldICmpTruncWithTruncOrExt(CmpInst cmp, SimplifyQuery q)
	{
		Value x = null;
		Value y = null;
		SameSignPredicate pred = .();
		bool yIsSExt = false;
		// Try to match icmp (trunc X), (trunc Y)
		if (Match(cmp, m_ICmp(ref pred, m_Trunc(m_Value(ref x)), m_Trunc(m_Value(ref y)))))
		{
			let noWrapFlags = ((Instruction)cmp.GetOperand(0)).NoWrapKind & ((Instruction)cmp.GetOperand(1)).NoWrapKind;
			if (cmp.mPredicate.IsSigned)
			{
				// For signed comparisons, both truncs must be nsw.
				if ((noWrapFlags & InstFlags.NSW) == 0)
					return null;
			}
			else
			{
				// For unsigned and equality comparisons, either both must be nuw or
				// both must be nsw, we don't care which.
				if (noWrapFlags == 0)
					return null;
			}

			if ((x.mType != y.mType) && ((!cmp.GetOperand(0).HasOneUse) || (!cmp.GetOperand(1).HasOneUse)))
				return null;
			if (!IsDesirableIntType(x.mType.ScalarSizeInBits) && IsDesirableIntType(y.mType.ScalarSizeInBits))
			{
				Swap!(x, y);
				pred = SameSignPredicate(pred.Swapped);
			}
			yIsSExt = (noWrapFlags & InstFlags.NUW) == 0;
		}
		else if (!cmp.mPredicate.IsSigned && Match(cmp, m_c_ICmp(ref pred, m_NUWTrunc(m_Value(ref x)), m_OneUse(m_ZExt(m_Value(ref y))))))
		{
			// Try to match icmp (trunc nuw X), (zext Y)
			// Can fold trunc nuw + zext for unsigned and equality predicates.
		}
		else if (Match(cmp, m_c_ICmp(ref pred, m_NSWTrunc(m_Value(ref x)), m_OneUse(m_ZExtOrSExt(m_Value(ref y))))))
		{
			// Try to match icmp (trunc nsw X), (sext Y)
			// Can fold trunc nsw + zext/sext for all predicates.
			yIsSExt = IsSExtInst(cmp.GetOperand(0)) || IsSExtInst(cmp.GetOperand(1));
		}
		else
			return null;

		let truncTy = cmp.GetOperand(0).mType;
		int truncBits = truncTy.ScalarSizeInBits;

		// If this transform will end up changing from desirable types -> undesirable
		// types skip it.
		if (IsDesirableIntType(truncBits) && !IsDesirableIntType(x.mType.ScalarSizeInBits))
			return null;

		let newY = mBuilder.CreateIntCast(y, x.mType, yIsSExt);
		return CmpInst.Create(pred, x, newY);
	}

	/// Fold icmp (xor X, Y), C.
	public Instruction FoldICmpXorConstant(CmpInst cmp, Instruction xor, APInt c)
	{
		if (let inst = FoldICmpXorShiftConst(cmp, xor, c))
			return inst;

		let x = xor.GetOperand(0);
		let y = xor.GetOperand(1);
		APInt xorC = default;
		if (!Match(y, m_APInt(ref xorC)))
			return null;

		// If this is a comparison that tests the signbit (X < 0) or (x > -1),
		// fold the xor.
		CmpPredicate pred = cmp.mPredicate;
		bool trueIfSigned = false;
		if (IsSignBitCheck(cmp.mPredicate, c, ref trueIfSigned))
		{
			// If the sign bit of the XorCst is not set, there is no change to
			// the operation, just stop using the Xor.
			if (!xorC.IsNegative)
				return ReplaceOperand(cmp, 0, x);

			// Emit the opposite comparison.
			if (trueIfSigned)
				return CmpInst.Create(.ISGT, x, Constant.AllOnesValue(x.mType));
			else
				return CmpInst.Create(.ISLT, x, Constant.NullValue(x.mType));
		}

		if (xor.HasOneUse)
		{
			// (icmp u/s (xor X SignMask), C) -> (icmp s/u X, (xor C SignMask))
			if (!cmp.mPredicate.IsEquality && xorC.IsSignedMin)
			{
				pred = cmp.mPredicate.FlippedSignedness;
				return CmpInst.Create(pred, x, ConstantInt.Get(x.mType, c ^ xorC));
			}

			// (icmp u/s (xor X ~SignMask), C) -> (icmp s/u X, (xor C ~SignMask))
			if (!cmp.mPredicate.IsEquality && xorC.IsSignedMax)
			{
				pred = cmp.mPredicate.FlippedSignedness;
				pred = pred.Swapped;
				return CmpInst.Create(pred, x, ConstantInt.Get(x.mType, c ^ xorC));
			}
		}

		// Mask constant magic can eliminate an 'xor' with unsigned compares.
		if (pred == .IUGT)
		{
			// (xor X, ~C) >u C --> X <u ~C (when C+1 is a power of 2)
			if ((xorC == (~c)) && (c + APInt(c.Width, 1)).IsPowerOf2)
				return CmpInst.Create(.IULT, x, y);
			// (xor X, C) >u C --> X >u C (when C+1 is a power of 2)
			if ((xorC == c) && (c + APInt(c.Width, 1)).IsPowerOf2)
				return CmpInst.Create(.IUGT, x, y);
		}
		if (pred == .IULT)
		{
			// (xor X, -C) <u C --> X >u ~C (when C is a power of 2)
			if ((xorC == (-c)) && c.IsPowerOf2)
				return CmpInst.Create(.IUGT, x, ConstantInt.Get(x.mType, ~c));
			// (xor X, C) <u C --> X >u ~C (when -C is a power of 2)
			if ((xorC == c) && (-c).IsPowerOf2)
				return CmpInst.Create(.IUGT, x, ConstantInt.Get(x.mType, ~c));
		}
		return null;
	}

	/// For power-of-2 C:
	/// ((X s>> ShiftC) ^ X) u< C --> (X + C) u< (C << 1)
	/// ((X s>> ShiftC) ^ X) u> (C - 1) --> (X + C) u> ((C << 1) - 1)
	public Instruction FoldICmpXorShiftConst(CmpInst cmp, Instruction xor, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		APInt powerOf2 = default;
		if (pred == .IULT)
			powerOf2 = c;
		else if ((pred == .IUGT) && !c.IsAllOnes)
			powerOf2 = c + APInt(c.Width, 1);
		else
			return null;
		if (!powerOf2.IsPowerOf2)
			return null;
		Value x = null;
		APInt shiftC = default;
		if (!Match(xor, m_OneUse(m_c_Xor(m_Value(ref x), m_AShr(m_Deferred(ref x), m_APInt(ref shiftC))))))
			return null;
		uint64 shift = shiftC.LimitedValue();
		let xType = x.mType;
		if ((shift == 0) || powerOf2.IsSignedMin)
			return null;
		let add = mBuilder.CreateAdd(x, ConstantInt.Get(xType, powerOf2));
		let bound = (pred == .IULT) ? powerOf2.Shl(1) : powerOf2.Shl(1) - APInt(powerOf2.Shl(1).Width, 1);
		return CmpInst.Create(pred, add, ConstantInt.Get(xType, bound));
	}

	/// Fold icmp (and (sh X, Y), C2), C1.
	public Instruction FoldICmpAndShift(CmpInst cmp, Instruction and, APInt c1, APInt c2)
	{
		let shift = AsBinaryOperator(and.GetOperand(0));
		if ((shift == null) || !shift.IsShift)
			return null;

		// If this is: (X >> C3) & C2 != C1 (where any shift and any compare could
		// exist), turn it into (X & (C2 << C3)) != (C1 << C3). This happens a LOT in
		// code produced by the clang front-end, for bitfield access.
		// This seemingly simple opportunity to fold away a shift turns out to be
		// rather complicated. See PR17827 for details.
		Opcode shiftOpcode = shift.mOpcode;
		bool isShl = shiftOpcode == .Shl;
		APInt c3 = default;
		if (Match(shift.GetOperand(1), m_APInt(ref c3)))
		{
			APInt newAndCst = default;
			APInt newCmpCst = default;
			bool anyCmpCstBitsShiftedOut = false;
			if (shiftOpcode == .Shl)
			{
				// For a left shift, we can fold if the comparison is not signed. We can
				// also fold a signed comparison if the mask value and comparison value
				// are not negative. These constraints may not be obvious, but we can
				// prove that they are correct using an SMT solver.
				if (cmp.mPredicate.IsSigned && (c2.IsNegative || c1.IsNegative))
					return null;

				newCmpCst = c1.LShr(c3);
				newAndCst = c2.LShr(c3);
				anyCmpCstBitsShiftedOut = newCmpCst.Shl(c3) != c1;
			}
			else if (shiftOpcode == .LShr)
			{
				// For a logical right shift, we can fold if the comparison is not signed.
				// We can also fold a signed comparison if the shifted mask value and the
				// shifted comparison value are not negative. These constraints may not be
				// obvious, but we can prove that they are correct using an SMT solver.
				newCmpCst = c1.Shl(c3);
				newAndCst = c2.Shl(c3);
				anyCmpCstBitsShiftedOut = newCmpCst.LShr(c3) != c1;
				if (cmp.mPredicate.IsSigned && (newAndCst.IsNegative || newCmpCst.IsNegative))
					return null;
			}
			else
			{
				// For an arithmetic shift, check that both constants don't use (in a
				// signed sense) the top bits being shifted out.
				newCmpCst = c1.Shl(c3);
				newAndCst = c2.Shl(c3);
				anyCmpCstBitsShiftedOut = newCmpCst.AShr(c3) != c1;
				if (newAndCst.AShr(c3) != c2)
					return null;
			}

			if (anyCmpCstBitsShiftedOut)
			{
				// If we shifted bits out, the fold is not going to work out. As a
				// special case, check to see if this means that the result is always
				// true or false now.
				if (cmp.mPredicate == .IEQ)
					return ReplaceInstUsesWith(cmp, ConstantInt.False(cmp.mType));
				if (cmp.mPredicate == .INE)
					return ReplaceInstUsesWith(cmp, ConstantInt.True(cmp.mType));
			}
			else
			{
				let newAnd = mBuilder.CreateAnd(shift.GetOperand(0), ConstantInt.Get(and.mType, newAndCst));
				return CmpInst.Create(cmp.mPredicate, newAnd, ConstantInt.Get(and.mType, newCmpCst));
			}
		}

		// Turn ((X >> Y) & C2) == 0  into  (X & (C2 << Y)) == 0.  The latter is
		// preferable because it allows the C2 << Y expression to be hoisted out of a
		// loop if Y is invariant and X is not.
		if (shift.HasOneUse && c1.IsZero && cmp.mPredicate.IsEquality && !shift.IsArithmeticShift &&
			((!isShl && c2.IsOne) || (!(shift.GetOperand(0) is Constant))))
		{
			// Compute C2 << Y.
			let newShift = isShl ? mBuilder.CreateLShr(and.GetOperand(1), shift.GetOperand(1)) :
				mBuilder.CreateShl(and.GetOperand(1), shift.GetOperand(1));

			// Compute X & (C2 << Y).
			let newAnd = mBuilder.CreateAnd(shift.GetOperand(0), newShift);
			return CmpInst.Create(cmp.mPredicate, newAnd, cmp.GetOperand(1));
		}

		return null;
	}

	/// Fold icmp (and X, C2), C1.
	public Instruction FoldICmpAndConstConst(CmpInst cmp, Instruction and, APInt c1)
	{
		bool isICMPNE = cmp.mPredicate == .INE;

		// For vectors: icmp ne (and X, 1), 0 --> trunc X to N x i1
		// TODO: We canonicalize to the longer form for scalars because we have
		// better analysis/folds for icmp, and codegen may be better with icmp.
		if (isICMPNE && cmp.mType.IsVector && c1.IsZero && Match(and.GetOperand(1), m_One()))
			return Instruction.CreateCast(.Trunc, and.GetOperand(0), cmp.mType);

		APInt c2 = default;
		Value x = null;
		if (!Match(and, m_And(m_Value(ref x), m_APInt(ref c2))))
			return null;

		// (and X, highmask) s> [0, ~highmask] --> X s> ~highmask
		if ((cmp.mPredicate == .ISGT) && c1.ULe(~c2) && c2.IsNegatedPowerOf2)
			return CmpInst.Create(.ISGT, x, ConstantInt.Get(x.mType, ~c2));
		// (and X, highmask) s< [1, -highmask] --> X s< -highmask
		if ((cmp.mPredicate == .ISLT) && !c1.IsSignedMin && (c1 - APInt(c1.Width, 1)).ULe(~c2) && c2.IsNegatedPowerOf2 && !c2.IsSignedMin)
			return CmpInst.Create(.ISLT, x, ConstantInt.Get(x.mType, -c2));

		// Don't perform the following transforms if the AND has multiple uses
		if (!and.HasOneUse)
			return null;

		if (cmp.mPredicate.IsEquality && c1.IsZero)
		{
			// Restrict this fold to single-use 'and' (PR10267).
			// Replace (and X, (1 << size(X)-1) != 0) with X s< 0
			if (c2.IsSignedMin)
			{
				let zero = Constant.NullValue(x.mType);
				CmpPredicate newPred = isICMPNE ? CmpPredicate.ISLT : CmpPredicate.ISGE;
				return CmpInst.Create(newPred, x, zero);
			}

			var newC2 = c2;
			let know = ComputeKnownBits(and.GetOperand(0), and);
			// Set high zeros of C2 to allow matching negated power-of-2.
			newC2 = c2 | APInt.HighBitsSet(c2.Width, know.CountMinLeadingZeros);

			// Restrict this fold only for single-use 'and' (PR10267).
			// ((%x & C) == 0) --> %x u< (-C)  iff (-C) is power of two.
			if (newC2.IsNegatedPowerOf2)
			{
				let negBOC = ConstantInt.Get(and.mType, -newC2);
				CmpPredicate newPred = isICMPNE ? CmpPredicate.IUGE : CmpPredicate.IULT;
				return CmpInst.Create(newPred, x, negBOC);
			}
		}

		// If the LHS is an 'and' of a truncate and we can widen the and/compare to
		// the input width without changing the value produced, eliminate the cast:
		//
		// icmp (and (trunc W), C2), C1 -> icmp (and W, C2'), C1'
		//
		// We can do this transformation if the constants do not have their sign bits
		// set or if it is an equality comparison. Extending a relational comparison
		// when we're checking the sign bit would not work.
		Value w = null;
		if (Match(and.GetOperand(0), m_OneUse(m_Trunc(m_Value(ref w)))) && (cmp.mPredicate.IsEquality || (!c1.IsNegative && !c2.IsNegative)))
		{
			// TODO: Is this a good transform for vectors? Wider types may reduce
			// throughput. Should this transform be limited (even for scalars) by using
			// shouldChangeType()?
			if (!cmp.mType.IsVector)
			{
				let wideType = w.mType;
				int wideScalarBits = wideType.ScalarSizeInBits;
				let zextC1 = ConstantInt.Get(wideType, c1.ZExt(wideScalarBits));
				let zextC2 = ConstantInt.Get(wideType, c2.ZExt(wideScalarBits));
				let newAnd = mBuilder.CreateAnd(w, zextC2, and.Name);
				return CmpInst.Create(cmp.mPredicate, newAnd, zextC1);
			}
		}

		if (let inst = FoldICmpAndShift(cmp, and, c1, c2))
			return inst;

		// (icmp pred (and (or (lshr A, B), A), 1), 0) -->
		// (icmp pred (and A, (or (shl 1, B), 1), 0))
		//
		// iff pred isn't signed
		if (!cmp.mPredicate.IsSigned && c1.IsZero && and.GetOperand(0).HasOneUse && Match(and.GetOperand(1), m_One()))
		{
			let one = (Constant)and.GetOperand(1);
			let or = and.GetOperand(0);
			Value a = null;
			Value b = null;
			Value lShr = null;
			if (Match(or, m_Or(m_Value(ref lShr), m_Value(ref a))) && Match(lShr, m_LShr(m_Specific(a), m_Value(ref b))))
			{
				int usesRemoved = 0;
				if (and.HasOneUse)
					++usesRemoved;
				if (or.HasOneUse)
					++usesRemoved;
				if (lShr.HasOneUse)
					++usesRemoved;

				// Compute A & ((1 << B) | 1)
				int requireUsesRemoved = Match(b, m_ImmConstant()) ? 1 : 3;
				if (usesRemoved >= requireUsesRemoved)
				{
					let newOr = mBuilder.CreateOr(mBuilder.CreateShl(one, b, lShr.Name, true), one, or.Name);
					let newAnd = mBuilder.CreateAnd(a, newOr, and.Name);
					return CmpInst.Create(cmp.mPredicate, newAnd, cmp.GetOperand(1));
				}
			}
		}

		// (icmp eq (and (bitcast X to int), ExponentMask), ExponentMask) -->
		// llvm.is.fpclass(X, fcInf|fcNan)
		// (icmp ne (and (bitcast X to int), ExponentMask), ExponentMask) -->
		// llvm.is.fpclass(X, ~(fcInf|fcNan))
		// (icmp eq (and (bitcast X to int), ExponentMask), 0) -->
		// llvm.is.fpclass(X, fcSubnormal|fcZero)
		// (icmp ne (and (bitcast X to int), ExponentMask), 0) -->
		// llvm.is.fpclass(X, ~(fcSubnormal|fcZero))
		Value v = null;
		if (!cmp.mParent.mFunc.HasFnAttribute(.NoImplicitFloat) && cmp.mPredicate.IsEquality &&
			Match(x, m_OneUse(m_ElementWiseBitCast(m_Value(ref v)))))
		{
			let fpType = v.mType.ScalarType;
			if (fpType.IsIEEELikeFPTy && (c1.IsZero || (c1 == c2)))
			{
				let exponentMask = APFloat.Infinity(fpType.FloatKind).mBits;
				if (c2 == exponentMask)
				{
					FPClassTest mask = c1.IsZero ? FPClassTest.Zero | FPClassTest.Subnormal : FPClassTest.NaN | FPClassTest.Inf;
					if (isICMPNE)
						mask = (~mask) & FPClassTest.All;
					return ReplaceInstUsesWith(cmp, mBuilder.CreateIsFPClass(v, mask));
				}
			}
		}

		return null;
	}

	/// Fold icmp (and X, Y), C.
	public Instruction FoldICmpAndConstant(CmpInst cmp, Instruction and, APInt c)
	{
		if (let inst = FoldICmpAndConstConst(cmp, and, c))
			return inst;

		CmpPredicate pred = cmp.mPredicate;
		bool trueIfNeg = false;
		if (IsSignBitCheck(pred, c, ref trueIfNeg))
		{
			// ((X - 1) & ~X) <  0 --> X == 0
			// ((X - 1) & ~X) >= 0 --> X != 0
			Value x = null;
			if (Match(and.GetOperand(0), m_Add(m_Value(ref x), m_AllOnes())) && Match(and.GetOperand(1), m_Not(m_Specific(x))))
			{
				CmpPredicate newPred = trueIfNeg ? CmpPredicate.IEQ : CmpPredicate.INE;
				return CmpInst.Create(newPred, x, Constant.NullValue(x.mType));
			}
			// (X & -X) <  0 --> X == MinSignedC
			// (X & -X) > -1 --> X != MinSignedC
			if (Match(and, m_c_And(m_Neg(m_Value(ref x)), m_Deferred(ref x))))
			{
				let minSignedC = ConstantInt.Get(x.mType, APInt.SignedMin(x.mType.ScalarSizeInBits));
				CmpPredicate newPred = trueIfNeg ? CmpPredicate.IEQ : CmpPredicate.INE;
				return CmpInst.Create(newPred, x, minSignedC);
			}
		}

		// TODO: These all require that Y is constant too, so refactor with the above.
		// Try to optimize things like "A[i] & 42 == 0" to index computations.
		var x = and.GetOperand(0);
		var y = and.GetOperand(1);
		if (let c2 = y as ConstantInt)
		{
			if (let li = AsLoadInst(x))
			{
				if (let gep = li.GetOperand(0) as GetElementPtrInst)
				{
					if (let res = FoldCmpLoadFromIndexedGlobal(li, gep, cmp, c2))
						return res;
				}
			}
		}

		if (!cmp.mPredicate.IsEquality)
			return null;

		// X & -C == -C -> X >  u ~C
		// X & -C != -C -> X <= u ~C
		//   iff C is a power of 2
		if ((cmp.GetOperand(1) == y) && c.IsNegatedPowerOf2)
		{
			CmpPredicate newPred = (pred == .IEQ) ? CmpPredicate.IUGT : CmpPredicate.IULE;
			return CmpInst.Create(newPred, x, InstCombiner.SubOne((Constant)cmp.GetOperand(1)));
		}

		// ((zext i1 X) & Y) == 0 --> !((trunc Y) & X)
		// ((zext i1 X) & Y) != 0 -->  ((trunc Y) & X)
		// ((zext i1 X) & Y) == 1 -->  ((trunc Y) & X)
		// ((zext i1 X) & Y) != 1 --> !((trunc Y) & X)
		if (Match(and, m_OneUse(m_c_And(m_OneUse(m_ZExt(m_Value(ref x))), m_Value(ref y)))) && x.mType.IsIntOrIntVectorOf(1) && (c.IsZero || c.IsOne))
		{
			let truncY = mBuilder.CreateTrunc(y, x.mType);
			if (c.IsZero != (pred == .INE))
			{
				let and = mBuilder.CreateAnd(truncY, x);
				return Instruction.CreateNot(and);
			}
			return Instruction.CreateAnd(truncY, x);
		}

		// (icmp eq/ne (and (shl -1, X), Y), 0)
		//    -> (icmp eq/ne (lshr Y, X), 0)
		// We could technically handle any C == 0 or (C < 0 && isOdd(C)) but it seems
		// highly unlikely the non-zero case will ever show up in code.
		if (c.IsZero && Match(and, m_OneUse(m_c_And(m_OneUse(m_Shl(m_AllOnes(), m_Value(ref x))), m_Value(ref y)))))
		{
			let lShr = mBuilder.CreateLShr(y, x);
			return CmpInst.Create(pred, lShr, Constant.NullValue(lShr.mType));
		}

		{
			// (icmp eq/ne (and (add A, Addend), Msk), C)
			//    -> (icmp eq/ne (and A, Msk), (and (sub C, Addend), Msk))
			Value a = null;
			APInt addend = default;
			APInt msk = default;
			if (Match(and, m_And(m_OneUse(m_Add(m_Value(ref a), m_APInt(ref addend))), m_LowBitMask(ref msk))) && c.ULe(msk))
			{
				let newComperand = (c - addend) & msk;
				let maskA = mBuilder.CreateAnd(a, ConstantInt.Get(a.mType, msk));
				return CmpInst.Create(pred, maskA, ConstantInt.Get(maskA.mType, newComperand));
			}
		}

		return null;
	}

	/// Fold icmp (or X, Y), C.
	public Instruction FoldICmpOrConstant(CmpInst cmp, Instruction or, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		if (c.IsOne)
		{
			// icmp slt signum(V) 1 --> icmp slt V, 1
			Value v = null;
			if ((pred == .ISLT) && Match(or, m_Signum(m_Value(ref v))))
				return CmpInst.Create(.ISLT, v, ConstantInt.Get(v.mType, 1));
		}

		let orOp0 = or.GetOperand(0);
		let orOp1 = or.GetOperand(1);

		// (icmp eq/ne (or disjoint x, C0), C1)
		//    -> (icmp eq/ne x, C0^C1)
		if (cmp.mPredicate.IsEquality && Match(orOp1, m_ImmConstant()) && or.IsDisjoint)
		{
			let newC = mBuilder.CreateXor(orOp1, ConstantInt.Get(orOp1.mType, c));
			return CmpInst.Create(pred, orOp0, newC);
		}

		APInt maskC = default;
		if (Match(orOp1, m_APInt(ref maskC)) && cmp.mPredicate.IsEquality)
		{
			if ((maskC == c) && (c + APInt(c.Width, 1)).IsPowerOf2)
			{
				// X | C == C --> X <=u C
				// X | C != C --> X  >u C
				//   iff C+1 is a power of 2 (C is a bitmask of the low bits)
				pred = (pred == .IEQ) ? CmpPredicate.IULE : CmpPredicate.IUGT;
				return CmpInst.Create(pred, orOp0, orOp1);
			}

			// More general: canonicalize 'equality with set bits mask' to
			// 'equality with clear bits mask'.
			// (X | MaskC) == C --> (X & ~MaskC) == C ^ MaskC
			// (X | MaskC) != C --> (X & ~MaskC) != C ^ MaskC
			if (or.HasOneUse)
			{
				let and = mBuilder.CreateAnd(orOp0, ~maskC);
				let newC = ConstantInt.Get(or.mType, c ^ maskC);
				return CmpInst.Create(pred, and, newC);
			}
		}

		// (X | (X-1)) s<  0 --> X s< 1
		// (X | (X-1)) s> -1 --> X s> 0
		Value x = null;
		bool trueIfSigned = false;
		if (IsSignBitCheck(pred, c, ref trueIfSigned) && Match(or, m_c_Or(m_Add(m_Value(ref x), m_AllOnes()), m_Deferred(ref x))))
		{
			CmpPredicate newPred = trueIfSigned ? CmpPredicate.ISLT : CmpPredicate.ISGT;
			let newC = ConstantInt.Get(x.mType, (uint64)(trueIfSigned ? 1 : 0));
			return CmpInst.Create(newPred, x, newC);
		}

		APInt orC = default;
		// icmp(X | OrC, C) --> icmp(X, 0)
		if (!c.IsNegative && Match(or, m_Or(m_Value(ref x), m_APInt(ref orC))))
		{
			switch (pred)
			{
			// X | OrC s< C --> X s< 0 iff OrC s>= C s>= 0
			case .ISLT, .ISGE:
				// X | OrC s>= C --> X s>= 0 iff OrC s>= C s>= 0
				if (orC.SGe(c))
					return CmpInst.Create(pred, x, Constant.NullValue(x.mType));
			// X | OrC s<= C --> X s< 0 iff OrC s> C s>= 0
			case .ISLE, .ISGT:
				// X | OrC s> C --> X s>= 0 iff OrC s> C s>= 0
				if (orC.SGt(c))
					return CmpInst.Create(pred.FlippedStrictness, x, Constant.NullValue(x.mType));
			default:
				break;
			}
		}

		if (!cmp.mPredicate.IsEquality || !c.IsZero || !or.HasOneUse)
			return null;

		Value p = null;
		Value q = null;
		if (Match(or, m_Or(m_PtrToInt(m_Value(ref p)), m_PtrToInt(m_Value(ref q)))))
		{
			// Simplify icmp eq (or (ptrtoint P), (ptrtoint Q)), 0
			// -> and (icmp eq P, null), (icmp eq Q, null).
			let cmpP = mBuilder.CreateICmp(pred, p, Constant.NullValue(p.mType));
			let cmpQ = mBuilder.CreateICmp(pred, q, Constant.NullValue(q.mType));
			Opcode bOpc = (pred == .IEQ) ? Opcode.And : Opcode.Or;
			return Instruction.CreateBinary(bOpc, cmpP, cmpQ);
		}

		if (let v = FoldICmpOrXorSubChain(cmp, or, mBuilder))
			return ReplaceInstUsesWith(cmp, v);

		return null;
	}

	/// Fold icmp (mul X, Y), C.
	public Instruction FoldICmpMulConstant(CmpInst cmp, Instruction mul, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		let mulTy = mul.mType;
		let x = mul.GetOperand(0);

		// If there's no overflow:
		// X * X == 0 --> X == 0
		// X * X != 0 --> X != 0
		if (cmp.mPredicate.IsEquality && c.IsZero && (x == mul.GetOperand(1)) && (mul.HasNoUnsignedWrap || mul.HasNoSignedWrap))
			return CmpInst.Create(pred, x, Constant.NullValue(mulTy));

		APInt mulC = default;
		if (!Match(mul.GetOperand(1), m_APInt(ref mulC)))
			return null;

		// If this is a test of the sign bit and the multiply is sign-preserving with
		// a constant operand, use the multiply LHS operand instead:
		// (X * +MulC) < 0 --> X < 0
		// (X * -MulC) < 0 --> X > 0
		if (IsSignTest(ref pred, c) && mul.HasNoSignedWrap)
		{
			if (mulC.IsNegative)
				pred = pred.Swapped;
			return CmpInst.Create(pred, x, Constant.NullValue(mulTy));
		}

		if (mulC.IsZero)
			return null;

		// If the multiply does not wrap or the constant is odd, try to divide the
		// compare constant by the multiplication factor.
		if (cmp.mPredicate.IsEquality)
		{
			// (mul nsw X, MulC) eq/ne C --> X eq/ne C /s MulC
			if (mul.HasNoSignedWrap && c.SRem(mulC).IsZero)
			{
				let newC = ConstantInt.Get(mulTy, c.SDiv(mulC));
				return CmpInst.Create(pred, x, newC);
			}

			// C % MulC == 0 is weaker than we could use if MulC is odd because it
			// correct to transform if MulC * N == C including overflow. I.e with i8
			// (icmp eq (mul X, 5), 101) -> (icmp eq X, 225) but since 101 % 5 != 0, we
			// miss that case.
			if (c.URem(mulC).IsZero)
			{
				// (mul nuw X, MulC) eq/ne C --> X eq/ne C /u MulC
				// (mul X, OddC) eq/ne N * C --> X eq/ne N
				if (mulC[0] || mul.HasNoUnsignedWrap)
				{
					let newC = ConstantInt.Get(mulTy, c.UDiv(mulC));
					return CmpInst.Create(pred, x, newC);
				}
			}
		}

		// With a matching no-overflow guarantee, fold the constants:
		// (X * MulC) < C --> X < (C / MulC)
		// (X * MulC) > C --> X > (C / MulC)
		// TODO: Assert that Pred is not equal to SGE, SLE, UGE, ULE?
		Constant newC = null;
		if (mul.HasNoSignedWrap && pred.IsSigned)
		{
			// MININT / -1 --> overflow.
			if (c.IsSignedMin && mulC.IsAllOnes)
				return null;
			if (mulC.IsNegative)
				pred = pred.Swapped;

			if ((pred == .ISLT) || (pred == .ISGE))
				newC = ConstantInt.Get(mulTy, APInt.RoundingSDiv(c, mulC, .Up));
			else
				newC = ConstantInt.Get(mulTy, APInt.RoundingSDiv(c, mulC, .Down));
		}
		else if (mul.HasNoUnsignedWrap && pred.IsUnsigned)
		{
			if ((pred == .IULT) || (pred == .IUGE))
				newC = ConstantInt.Get(mulTy, APInt.RoundingUDiv(c, mulC, .Up));
			else
				newC = ConstantInt.Get(mulTy, APInt.RoundingUDiv(c, mulC, .Down));
		}

		return (newC != null) ? CmpInst.Create(pred, x, newC) : null;
	}

	/// Fold icmp (shl X, Y), C.
	public Instruction FoldICmpShlConstant(CmpInst cmp, Instruction shl, APInt c)
	{
		APInt shiftVal = default;
		if (cmp.mPredicate.IsEquality && Match(shl.GetOperand(0), m_APInt(ref shiftVal)))
			return FoldICmpShlConstConst(cmp, shl.GetOperand(1), c, shiftVal);

		CmpPredicate pred = cmp.mPredicate;
		// (icmp pred (shl nuw&nsw X, Y), Csle0)
		//      -> (icmp pred X, Csle0)
		//
		// The idea is the nuw/nsw essentially freeze the sign bit for the shift op
		// so X's must be what is used.
		if (c.SLe(0) && shl.HasNoUnsignedWrap && shl.HasNoSignedWrap)
			return CmpInst.Create(pred, shl.GetOperand(0), cmp.GetOperand(1));

		// (icmp eq/ne (shl nuw|nsw X, Y), 0)
		//      -> (icmp eq/ne X, 0)
		if (pred.IsEquality && c.IsZero && (shl.HasNoUnsignedWrap || shl.HasNoSignedWrap))
			return CmpInst.Create(pred, shl.GetOperand(0), cmp.GetOperand(1));

		// (icmp slt (shl nsw X, Y), 0/1)
		//      -> (icmp slt X, 0/1)
		// (icmp sgt (shl nsw X, Y), 0/-1)
		//      -> (icmp sgt X, 0/-1)
		//
		// NB: sge/sle with a constant will canonicalize to sgt/slt.
		if (shl.HasNoSignedWrap && ((pred == .ISGT) || (pred == .ISLT)))
		{
			if (c.IsZero || ((pred == .ISGT) ? c.IsAllOnes : c.IsOne))
				return CmpInst.Create(pred, shl.GetOperand(0), cmp.GetOperand(1));
		}

		APInt shiftAmt = default;
		if (!Match(shl.GetOperand(1), m_APInt(ref shiftAmt)))
			return FoldICmpShlLHSC(cmp, shl, c);

		// Check that the shift amount is in range. If not, don't perform undefined
		// shifts. When the shift is visited, it will be simplified.
		int typeBits = c.Width;
		if (shiftAmt.UGe((uint64)typeBits))
			return null;

		let x = shl.GetOperand(0);
		let shType = shl.mType;

		// NSW guarantees that we are only shifting out sign bits from the high bits,
		// so we can ASHR the compare constant without needing a mask and eliminate
		// the shift.
		if (shl.HasNoSignedWrap)
		{
			if (pred == .ISGT)
			{
				// icmp Pred (shl nsw X, ShiftAmt), C --> icmp Pred X, (C >>s ShiftAmt)
				let shiftedC = c.AShr(shiftAmt);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
			if (((pred == .IEQ) || (pred == .INE)) && (c.AShr(shiftAmt).Shl(shiftAmt) == c))
			{
				let shiftedC = c.AShr(shiftAmt);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
			if (pred == .ISLT)
			{
				// SLE is the same as above, but SLE is canonicalized to SLT, so convert:
				// (X << S) <=s C is equiv to X <=s (C >> S) for all C
				// (X << S) <s (C + 1) is equiv to X <s (C >> S) + 1 if C <s SMAX
				// (X << S) <s C is equiv to X <s ((C - 1) >> S) + 1 if C >s SMIN
				let shiftedC = (c - APInt(c.Width, 1)).AShr(shiftAmt) + APInt((c - APInt(c.Width, 1)).AShr(shiftAmt).Width, 1);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
		}

		// NUW guarantees that we are only shifting out zero bits from the high bits,
		// so we can LSHR the compare constant without needing a mask and eliminate
		// the shift.
		if (shl.HasNoUnsignedWrap)
		{
			if (pred == .IUGT)
			{
				// icmp Pred (shl nuw X, ShiftAmt), C --> icmp Pred X, (C >>u ShiftAmt)
				let shiftedC = c.LShr(shiftAmt);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
			if (((pred == .IEQ) || (pred == .INE)) && (c.LShr(shiftAmt).Shl(shiftAmt) == c))
			{
				let shiftedC = c.LShr(shiftAmt);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
			if (pred == .IULT)
			{
				// ULE is the same as above, but ULE is canonicalized to ULT, so convert:
				// (X << S) <=u C is equiv to X <=u (C >> S) for all C
				// (X << S) <u (C + 1) is equiv to X <u (C >> S) + 1 if C <u ~0u
				// (X << S) <u C is equiv to X <u ((C - 1) >> S) + 1 if C >u 0
				let shiftedC = (c - APInt(c.Width, 1)).LShr(shiftAmt) + APInt((c - APInt(c.Width, 1)).LShr(shiftAmt).Width, 1);
				return CmpInst.Create(pred, x, ConstantInt.Get(shType, shiftedC));
			}
		}

		if (cmp.mPredicate.IsEquality && shl.HasOneUse)
		{
			// Strength-reduce the shift into an 'and'.
			let mask = ConstantInt.Get(shType, APInt.LowBitsSet(typeBits, (int)(((uint64)typeBits) - shiftAmt.ZExtValue)));
			let and = mBuilder.CreateAnd(x, mask, scope $"{shl.Name}.mask");
			let lShrC = ConstantInt.Get(shType, c.LShr(shiftAmt));
			return CmpInst.Create(pred, and, lShrC);
		}

		// Otherwise, if this is a comparison of the sign bit, simplify to and/test.
		bool trueIfSigned = false;
		if (shl.HasOneUse && IsSignBitCheck(pred, c, ref trueIfSigned))
		{
			// (X << 31) <s 0  --> (X & 1) != 0
			let mask = ConstantInt.Get(shType, APInt.OneBit(typeBits, (int)((((uint64)typeBits) - shiftAmt.ZExtValue) - 1)));
			let and = mBuilder.CreateAnd(x, mask, scope $"{shl.Name}.mask");
			return CmpInst.Create(trueIfSigned ? CmpPredicate.INE : CmpPredicate.IEQ, and, Constant.NullValue(shType));
		}

		// Simplify 'shl' inequality test into 'and' equality test.
		if (cmp.mPredicate.IsUnsigned && shl.HasOneUse)
		{
			// (X l<< C2) u<=/u> C1 iff C1+1 is power of two -> X & (~C1 l>> C2) ==/!= 0
			if ((c + APInt(c.Width, 1)).IsPowerOf2 && ((pred == .IULE) || (pred == .IUGT)))
			{
				let and = mBuilder.CreateAnd(x, (~c).LShr((int)shiftAmt.ZExtValue));
				return CmpInst.Create((pred == .IULE) ? CmpPredicate.IEQ : CmpPredicate.INE, and, Constant.NullValue(shType));
			}
			// (X l<< C2) u</u>= C1 iff C1 is power of two -> X & (-C1 l>> C2) ==/!= 0
			if (c.IsPowerOf2 && ((pred == .IULT) || (pred == .IUGE)))
			{
				let and = mBuilder.CreateAnd(x, (~(c - APInt(c.Width, 1))).LShr((int)shiftAmt.ZExtValue));
				return CmpInst.Create((pred == .IULT) ? CmpPredicate.IEQ : CmpPredicate.INE, and, Constant.NullValue(shType));
			}
		}

		// Transform (icmp pred iM (shl iM %v, N), C)
		// -> (icmp pred i(M-N) (trunc %v iM to i(M-N)), (trunc (C>>N))
		// Transform the shl to a trunc if (trunc (C>>N)) has no loss and M-N.
		// This enables us to get rid of the shift in favor of a trunc that may be
		// free on the target. It has the additional benefit of comparing to a
		// smaller constant that may be more target-friendly.
		int amt = (int)shiftAmt.LimitedValue((uint64)(typeBits - 1));
		if (shl.HasOneUse && (amt != 0) && ShouldChangeType(shType.ScalarSizeInBits, typeBits - amt))
		{
			CmpPredicate cmpPred = pred;
			var rhsc = c;

			if ((rhsc.CountTrailingZeros() < amt) && cmpPred.IsStrict)
			{
				// Try the flipped strictness predicate.
				// e.g.:
				// icmp ult i64 (shl X, 32), 8589934593 ->
				// icmp ule i64 (shl X, 32), 8589934592 ->
				// icmp ule i32 (trunc X, i32), 2 ->
				// icmp ult i32 (trunc X, i32), 3
				if (let flippedStrictness = GetFlippedStrictnessPredicateAndConstant(SameSignPredicate(pred), ConstantInt.Get(shType.mContext, c)))
				{
					cmpPred = flippedStrictness.0;
					rhsc = ((ConstantInt)flippedStrictness.1).mValue;
				}
			}

			if (rhsc.CountTrailingZeros() >= amt)
			{
				let truncTy = shType.WithNewBitWidth(typeBits - amt);
				let newC = ConstantInt.Get(truncTy, rhsc.AShr(shiftAmt).Trunc(typeBits - amt));
				return CmpInst.Create(cmpPred, mBuilder.CreateTrunc(x, truncTy, "", false, shl.HasNoSignedWrap), newC);
			}
		}

		return null;
	}

	/// Fold icmp ({al}shr X, Y), C.
	public Instruction FoldICmpShrConstant(CmpInst cmp, Instruction shr, APInt c)
	{
		// An exact shr only shifts out zero bits, so:
		// icmp eq/ne (shr X, Y), 0 --> icmp eq/ne X, 0
		let x = shr.GetOperand(0);
		CmpPredicate pred = cmp.mPredicate;
		if (cmp.mPredicate.IsEquality && shr.IsExact && c.IsZero)
			return CmpInst.Create(pred, x, cmp.GetOperand(1));

		bool isAShr = shr.mOpcode == .AShr;
		APInt shiftValC = default;
		if (Match(x, m_APInt(ref shiftValC)))
		{
			if (cmp.mPredicate.IsEquality)
				return FoldICmpShrConstConst(cmp, shr.GetOperand(1), c, shiftValC);

			// (ShiftValC >> Y) >s -1 --> Y != 0 with ShiftValC < 0
			// (ShiftValC >> Y) <s  0 --> Y == 0 with ShiftValC < 0
			bool trueIfSigned = false;
			if (!isAShr && shiftValC.IsNegative && IsSignBitCheck(pred, c, ref trueIfSigned))
				return CmpInst.Create(trueIfSigned ? CmpPredicate.IEQ : CmpPredicate.INE, shr.GetOperand(1), Constant.NullValue(x.mType));

			// If the shifted constant is a power-of-2, test the shift amount directly:
			// (ShiftValC >> Y) >u C --> X <u (LZ(C) - LZ(ShiftValC))
			// (ShiftValC >> Y) <u C --> X >=u (LZ(C-1) - LZ(ShiftValC))
			if (!isAShr && shiftValC.IsPowerOf2 && ((pred == .IUGT) || (pred == .IULT)))
			{
				bool isUGT = pred == .IUGT;

				int cmpLZ = isUGT ? c.CountLeadingZeros() : (c - APInt(c.Width, 1)).CountLeadingZeros();
				int shiftLZ = shiftValC.CountLeadingZeros();
				let newC = ConstantInt.Get(shr.mType, (uint64)(cmpLZ - shiftLZ));
				CmpPredicate newPred = isUGT ? CmpPredicate.IULT : CmpPredicate.IUGE;
				return CmpInst.Create(newPred, shr.GetOperand(1), newC);
			}
		}

		APInt shiftAmtC = default;
		if (!Match(shr.GetOperand(1), m_APInt(ref shiftAmtC)))
			return null;

		// Check that the shift amount is in range. If not, don't perform undefined
		// shifts. When the shift is visited it will be simplified.
		int typeBits = c.Width;
		int shAmtVal = (int)shiftAmtC.LimitedValue((uint64)typeBits);
		if ((shAmtVal >= typeBits) || (shAmtVal == 0))
			return null;

		bool isExact = shr.IsExact;
		let shrTy = shr.mType;
		// TODO: If we could guarantee that InstSimplify would handle all of the
		// constant-value-based preconditions in the folds below, then we could assert
		// those conditions rather than checking them. This is difficult because of
		// undef/poison (PR34838).
		if (isAShr && shr.HasOneUse)
		{
			if (isExact && ((pred == .ISLT) || (pred == .IULT)) && (c - APInt(c.Width, 1)).IsPowerOf2 && (c.CountLeadingZeros() > shAmtVal))
			{
				// When C - 1 is a power of two and the transform can be legally
				// performed, prefer this form so the produced constant is close to a
				// power of two.
				// icmp slt/ult (ashr exact X, ShAmtC), C
				// --> icmp slt/ult X, (C - 1) << ShAmtC) + 1
				let shiftedC = (c - APInt(c.Width, 1)).Shl(shAmtVal) + APInt((c - APInt(c.Width, 1)).Shl(shAmtVal).Width, 1);
				return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}
			if (isExact || (pred == .ISLT) || (pred == .IULT))
			{
				// When ShAmtC can be shifted losslessly:
				// icmp PRED (ashr exact X, ShAmtC), C --> icmp PRED X, (C << ShAmtC)
				// icmp slt/ult (ashr X, ShAmtC), C --> icmp slt/ult X, (C << ShAmtC)
				let shiftedC = c.Shl(shAmtVal);
				if (shiftedC.AShr(shAmtVal) == c)
					return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}
			if (pred == .ISGT)
			{
				// icmp sgt (ashr X, ShAmtC), C --> icmp sgt X, ((C + 1) << ShAmtC) - 1
				let shiftedC = (c + APInt(c.Width, 1)).Shl(shAmtVal) - APInt((c + APInt(c.Width, 1)).Shl(shAmtVal).Width, 1);
				if (!c.IsSignedMax && (!(c + APInt(c.Width, 1)).Shl(shAmtVal).IsSignedMin) &&
					((shiftedC + APInt(shiftedC.Width, 1)).AShr(shAmtVal) == (c + APInt(c.Width, 1))))
					return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}
			if (pred == .IUGT)
			{
				// icmp ugt (ashr X, ShAmtC), C --> icmp ugt X, ((C + 1) << ShAmtC) - 1
				// 'C + 1 << ShAmtC' can overflow as a signed number, so the 2nd
				// clause accounts for that pattern.
				let shiftedC = (c + APInt(c.Width, 1)).Shl(shAmtVal) - APInt((c + APInt(c.Width, 1)).Shl(shAmtVal).Width, 1);
				if (((shiftedC + APInt(shiftedC.Width, 1)).AShr(shAmtVal) == (c + APInt(c.Width, 1))) ||
					(c + APInt(c.Width, 1)).Shl(shAmtVal).IsSignedMin)
					return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}

			// If the compare constant has significant bits above the lowest sign-bit,
			// then convert an unsigned cmp to a test of the sign-bit:
			// (ashr X, ShiftC) u> C --> X s< 0
			// (ashr X, ShiftC) u< C --> X s> -1
			if ((c.Width > 2) && (c.NumSignBits <= shAmtVal))
			{
				if (pred == .IUGT)
					return CmpInst.Create(.ISLT, x, Constant.NullValue(shrTy));
				if (pred == .IULT)
					return CmpInst.Create(.ISGT, x, Constant.AllOnesValue(shrTy));
			}
		}
		else if (!isAShr)
		{
			if ((pred == .IULT) || ((pred == .IUGT) && isExact))
			{
				// icmp ult (lshr X, ShAmtC), C --> icmp ult X, (C << ShAmtC)
				// icmp ugt (lshr exact X, ShAmtC), C --> icmp ugt X, (C << ShAmtC)
				let shiftedC = c.Shl(shAmtVal);
				if (shiftedC.LShr(shAmtVal) == c)
					return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}
			if (pred == .IUGT)
			{
				// icmp ugt (lshr X, ShAmtC), C --> icmp ugt X, ((C + 1) << ShAmtC) - 1
				let shiftedC = (c + APInt(c.Width, 1)).Shl(shAmtVal) - APInt((c + APInt(c.Width, 1)).Shl(shAmtVal).Width, 1);
				if ((shiftedC + APInt(shiftedC.Width, 1)).LShr(shAmtVal) == (c + APInt(c.Width, 1)))
					return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, shiftedC));
			}
		}

		if (!cmp.mPredicate.IsEquality)
			return null;

		// Handle equality comparisons of shift-by-constant.
		// If the comparison constant changes with the shift, the comparison cannot
		// succeed (bits of the comparison constant cannot match the shifted value).
		// This should be known by InstSimplify and already be folded to true/false.

		// If the bits shifted out are known zero, compare the unshifted value:
		//  (X & 4) >> 1 == 2  --> (X & 4) == 4.
		if (shr.IsExact)
			return CmpInst.Create(pred, x, ConstantInt.Get(shrTy, c.Shl(shAmtVal)));

		if (shr.HasOneUse)
		{
			// Canonicalize the shift into an 'and':
			// icmp eq/ne (shr X, ShAmt), C --> icmp eq/ne (and X, HiMask), (C << ShAmt)
			let val = APInt.HighBitsSet(typeBits, typeBits - shAmtVal);
			let mask = ConstantInt.Get(shrTy, val);
			let and = mBuilder.CreateAnd(x, mask, scope $"{shr.Name}.mask");
			return CmpInst.Create(pred, and, ConstantInt.Get(shrTy, c.Shl(shAmtVal)));
		}

		return null;
	}

	public Instruction FoldICmpSRemConstant(CmpInst cmp, Instruction sRem, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		if ((pred == .IUGT) || (pred == .IULT))
		{
			// Canonicalize unsigned predicates to signed:
			// (X s% DivisorC) u> C -> (X s% DivisorC) s< 0
			//   iff (C s< 0 ? ~C : C) u>= abs(DivisorC)-1
			// (X s% DivisorC) u< C+1 -> (X s% DivisorC) s> -1
			//   iff (C+1 s< 0 ? ~C : C) u>= abs(DivisorC)-1
			APInt divisorC = default;
			if (!Match(sRem.GetOperand(1), m_APInt(ref divisorC)))
				return null;
			if (divisorC.IsZero)
				return null;

			var normalizedC = c;
			if (pred == .IULT)
				normalizedC -= APInt.One(normalizedC.Width);
			if (c.IsNegative)
				normalizedC.FlipAllBits();
			if (!normalizedC.UGe(divisorC.Abs() - APInt(divisorC.Abs().Width, 1)))
				return null;

			let ty = sRem.mType;
			if (pred == .IUGT)
				return CmpInst.Create(.ISLT, sRem, Constant.NullValue(ty));
			return CmpInst.Create(.ISGT, sRem, Constant.AllOnesValue(ty));
		}
		// Match an 'is positive' or 'is negative' comparison of remainder by a
		// constant power-of-2 value:
		// (X % pow2C) sgt/slt 0
		if ((pred != .ISGT) && (pred != .ISLT) && (pred != .IEQ) && (pred != .INE))
			return null;

		// TODO: The one-use check is standard because we do not typically want to
		//       create longer instruction sequences, but this might be a special-case
		//       because srem is not good for analysis or codegen.
		if (!sRem.HasOneUse)
			return null;

		APInt divisorC = default;
		if (!Match(sRem.GetOperand(1), m_Power2(ref divisorC)))
			return null;

		// For cmp_sgt/cmp_slt only zero valued C is handled.
		// For cmp_eq/cmp_ne only positive valued C is handled.
		if ((((pred == .ISGT) || (pred == .ISLT)) && !c.IsZero) || (((pred == .IEQ) || (pred == .INE)) && !c.IsStrictlyPositive))
			return null;

		// Mask off the sign bit and the modulo bits (low-bits).
		let ty = sRem.mType;
		let signMask = APInt.SignedMin(ty.ScalarSizeInBits);
		let maskC = ConstantInt.Get(ty, signMask | (divisorC - APInt(divisorC.Width, 1)));
		let and = mBuilder.CreateAnd(sRem.GetOperand(0), maskC);

		if ((pred == .IEQ) || (pred == .INE))
			return CmpInst.Create(pred, and, ConstantInt.Get(ty, c));

		// For 'is positive?' check that the sign-bit is clear and at least 1 masked
		// bit is set. Example:
		// (i8 X % 32) s> 0 --> (X & 159) s> 0
		if (pred == .ISGT)
			return CmpInst.Create(.ISGT, and, Constant.NullValue(ty));

		// For 'is negative?' check that the sign-bit is set and at least 1 masked
		// bit is set. Example:
		// (i16 X % 4) s< 0 --> (X & 32771) u> 32768
		return CmpInst.Create(.IUGT, and, ConstantInt.Get(ty, signMask));
	}

	/// Fold icmp (udiv X, Y), C.
	public Instruction FoldICmpUDivConstant(CmpInst cmp, Instruction uDiv, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		let x = uDiv.GetOperand(0);
		let y = uDiv.GetOperand(1);
		let ty = uDiv.mType;

		APInt c2 = default;
		if (!Match(x, m_APInt(ref c2)))
			return null;

		// (icmp ugt (udiv C2, Y), C) -> (icmp ule Y, C2/(C+1))
		if (pred == .IUGT)
			return CmpInst.Create(.IULE, y, ConstantInt.Get(ty, c2.UDiv(c + APInt(c.Width, 1))));

		// (icmp ult (udiv C2, Y), C) -> (icmp ugt Y, C2/C)
		if (pred == .IULT)
			return CmpInst.Create(.IUGT, y, ConstantInt.Get(ty, c2.UDiv(c)));

		return null;
	}

	/// Fold icmp ({su}div X, Y), C.
	public Instruction FoldICmpDivConstant(CmpInst cmp, Instruction div, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		let x = div.GetOperand(0);
		let y = div.GetOperand(1);
		let ty = div.mType;
		bool divIsSigned = div.mOpcode == .SDiv;

		// If unsigned division and the compare constant is bigger than
		// UMAX/2 (negative), there's only one pair of values that satisfies an
		// equality check, so eliminate the division:
		// (X u/ Y) == C --> (X == C) && (Y == 1)
		// (X u/ Y) != C --> (X != C) || (Y != 1)
		// Similarly, if signed division and the compare constant is exactly SMIN:
		// (X s/ Y) == SMIN --> (X == SMIN) && (Y == 1)
		// (X s/ Y) != SMIN --> (X != SMIN) || (Y != 1)
		if (cmp.mPredicate.IsEquality && div.HasOneUse && c.IsNegative && (!divIsSigned || c.IsSignedMin))
		{
			let xBig = mBuilder.CreateICmp(pred, x, ConstantInt.Get(ty, c));
			let yOne = mBuilder.CreateICmp(pred, y, ConstantInt.Get(ty, 1));
			Opcode logic = (pred == .IEQ) ? Opcode.And : Opcode.Or;
			return Instruction.CreateBinary(logic, xBig, yOne);
		}

		// Fold: icmp pred ([us]div X, C2), C -> range test
		// Fold this div into the comparison, producing a range check.
		// Determine, based on the divide type, what the range is being
		// checked.  If there is an overflow on the low or high side, remember
		// it, otherwise compute the range [low, hi) bounding the new value.
		// See: InsertRangeTest above for the kinds of replacements possible.
		APInt c2 = default;
		if (!Match(y, m_APInt(ref c2)))
			return null;

		// FIXME: If the operand types don't match the type of the divide
		// then don't attempt this transform. The code below doesn't have the
		// logic to deal with a signed divide and an unsigned compare (and
		// vice versa). This is because (x /s C2) <s C  produces different
		// results than (x /s C2) <u C or (x /u C2) <s C or even
		// (x /u C2) <u C.  Simply casting the operands and result won't
		// work. :(  The if statement below tests that condition and bails
		// if it finds it.
		if (!cmp.mPredicate.IsEquality && (divIsSigned != cmp.mPredicate.IsSigned))
			return null;

		// The ProdOV computation fails on divide by 0 and divide by -1. Cases with
		// INT_MIN will also fail if the divisor is 1. Although folds of all these
		// division-by-constant cases should be present, we can not assert that they
		// have happened before we reach this icmp instruction.
		if (c2.IsZero || c2.IsOne || (divIsSigned && c2.IsAllOnes))
			return null;

		// Compute Prod = C * C2. We are essentially solving an equation of
		// form X / C2 = C. We solve for X by multiplying C2 and C.
		// By solving for X, we can turn this into a range check instead of computing
		// a divide.
		let prod = c * c2;

		// Determine if the product overflows by seeing if the product is not equal to
		// the divide. Make sure we do the same kind of divide as in the LHS
		// instruction that we're folding.
		bool prodOV = (divIsSigned ? prod.SDiv(c2) : prod.UDiv(c2)) != c;

		// If the division is known to be exact, then there is no remainder from the
		// divide, so the covered range size is unit, otherwise it is the divisor.
		var rangeSize = div.IsExact ? APInt(c2.Width, 1) : c2;

		// Figure out the interval that is being checked.  For example, a comparison
		// like "X /u 5 == 0" is really checking that X is in the interval [0, 5).
		// Compute this interval based on the constants involved and the signedness of
		// the compare/divide.  This computes a half-open interval, keeping track of
		// whether either value in the interval overflows.  After analysis each
		// overflow variable is set to 0 if it's corresponding bound variable is valid
		// -1 if overflowed off the bottom end, or +1 if overflowed off the top end.
		int loOverflow = 0;
		int hiOverflow = 0;
		APInt loBound = default;
		APInt hiBound = default;

		if (!divIsSigned)
		{
			// udiv
			// e.g. X/5 op 3  --> [15, 20)
			loBound = prod;
			loOverflow = prodOV ? 1 : 0;
			hiOverflow = loOverflow;
			if (hiOverflow == 0)
			{
				// If this is not an exact divide, then many values in the range collapse
				// to the same result value.
				hiOverflow = AddWithOverflow(ref hiBound, loBound, rangeSize, false) ? 1 : 0;
			}
		}
		else if (c2.IsStrictlyPositive)
		{
			// Divisor is > 0.
			if (c.IsZero)
			{
				// (X / pos) op 0
				// Can't overflow.  e.g.  X/2 op 0 --> [-1, 2)
				loBound = -(rangeSize - APInt(rangeSize.Width, 1));
				hiBound = rangeSize;
			}
			else if (c.IsStrictlyPositive)
			{
				// (X / pos) op pos
				loBound = prod;
				// e.g.   X/5 op 3 --> [15, 20)
				loOverflow = prodOV ? 1 : 0;
				hiOverflow = loOverflow;
				if (hiOverflow == 0)
					hiOverflow = AddWithOverflow(ref hiBound, prod, rangeSize, true) ? 1 : 0;
			}
			else
			{
				// (X / pos) op neg
				// e.g. X/5 op -3  --> [-15-4, -15+1) --> [-19, -14)
				hiBound = prod + APInt(prod.Width, 1);
				hiOverflow = prodOV ? -1 : 0;
				loOverflow = hiOverflow;
				if (loOverflow == 0)
				{
					let divNeg = -rangeSize;
					loOverflow = AddWithOverflow(ref loBound, hiBound, divNeg, true) ? -1 : 0;
				}
			}
		}
		else if (c2.IsNegative)
		{
			// Divisor is < 0.
			if (div.IsExact)
				rangeSize.Negate();
			if (c.IsZero)
			{
				// (X / neg) op 0
				// e.g. X/-5 op 0  --> [-4, 5)
				loBound = rangeSize + APInt(rangeSize.Width, 1);
				hiBound = -rangeSize;
				if (hiBound == c2)
				{
					// -INTMIN = INTMIN
					hiOverflow = 1;
					// [INTMIN+1, overflow)
					hiBound = APInt();
					// e.g. X/INTMIN = 0 --> X > INTMIN
				}
			}
			else if (c.IsStrictlyPositive)
			{
				// (X / neg) op pos
				// e.g. X/-5 op 3  --> [-19, -14)
				hiBound = prod + APInt(prod.Width, 1);
				loOverflow = prodOV ? -1 : 0;
				hiOverflow = loOverflow;
				if (loOverflow == 0)
					loOverflow = AddWithOverflow(ref loBound, hiBound, rangeSize, true) ? -1 : 0;
			}
			else
			{
				// (X / neg) op neg
				loBound = prod;
				// e.g. X/-5 op -3  --> [15, 20)
				hiOverflow = prodOV ? 1 : 0;
				loOverflow = hiOverflow;
				if (hiOverflow == 0)
					hiOverflow = SubWithOverflow(ref hiBound, prod, rangeSize, true) ? 1 : 0;
			}

			// Dividing by a negative swaps the condition.  LT <-> GT
			pred = pred.Swapped;
		}

		switch (pred)
		{
		case .IEQ:
			if ((loOverflow != 0) && (hiOverflow != 0))
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(false));
			if (hiOverflow != 0)
				return CmpInst.Create(divIsSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE, x, ConstantInt.Get(ty, loBound));
			if (loOverflow != 0)
				return CmpInst.Create(divIsSigned ? CmpPredicate.ISLT : CmpPredicate.IULT, x, ConstantInt.Get(ty, hiBound));
			return ReplaceInstUsesWith(cmp, InsertRangeTest(x, loBound, hiBound, divIsSigned, true));
		case .INE:
			if ((loOverflow != 0) && (hiOverflow != 0))
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(true));
			if (hiOverflow != 0)
				return CmpInst.Create(divIsSigned ? CmpPredicate.ISLT : CmpPredicate.IULT, x, ConstantInt.Get(ty, loBound));
			if (loOverflow != 0)
				return CmpInst.Create(divIsSigned ? CmpPredicate.ISGE : CmpPredicate.IUGE, x, ConstantInt.Get(ty, hiBound));
			return ReplaceInstUsesWith(cmp, InsertRangeTest(x, loBound, hiBound, divIsSigned, false));
		case .IULT, .ISLT:
			if (loOverflow == +1)
			{
				// Low bound is greater than input range.
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(true));
			}
			if (loOverflow == (-1))
			{
				// Low bound is less than input range.
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(false));
			}
			return CmpInst.Create(pred, x, ConstantInt.Get(ty, loBound));
		case .IUGT, .ISGT:
			if (hiOverflow == +1)
			{
				// High bound greater than input range.
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(false));
			}
			if (hiOverflow == (-1))
			{
				// High bound less than input range.
				return ReplaceInstUsesWith(cmp, mBuilder.mContext.GetBool(true));
			}
			if (pred == .IUGT)
				return CmpInst.Create(.IUGE, x, ConstantInt.Get(ty, hiBound));
			return CmpInst.Create(.ISGE, x, ConstantInt.Get(ty, hiBound));
		default:
			Runtime.FatalError("Unhandled icmp predicate!");
		}

		return null;
	}

	/// Fold icmp (sub X, Y), C.
	public Instruction FoldICmpSubConstant(CmpInst cmp, Instruction sub, APInt c)
	{
		let x = sub.GetOperand(0);
		let y = sub.GetOperand(1);
		CmpPredicate pred = cmp.mPredicate;
		let ty = sub.mType;

		// (SubC - Y) == C) --> Y == (SubC - C)
		// (SubC - Y) != C) --> Y != (SubC - C)
		Constant subC = null;
		if (cmp.mPredicate.IsEquality && Match(x, m_ImmConstant(ref subC)))
			return CmpInst.Create(pred, y, ConstantExpr.Sub(subC, ConstantInt.Get(ty, c)));

		// (icmp P (sub nuw|nsw C2, Y), C) -> (icmp swap(P) Y, C2-C)
		APInt c2 = default;
		APInt subResult = default;
		CmpPredicate swappedPred = cmp.mPredicate.Swapped;
		bool hasNSW = sub.HasNoSignedWrap;
		bool hasNUW = sub.HasNoUnsignedWrap;
		if (Match(x, m_APInt(ref c2)) && ((cmp.mPredicate.IsUnsigned && hasNUW) || (cmp.mPredicate.IsSigned && hasNSW)) &&
			!SubWithOverflow(ref subResult, c2, c, cmp.mPredicate.IsSigned))
			return CmpInst.Create(swappedPred, y, ConstantInt.Get(ty, subResult));

		// X - Y == 0 --> X == Y.
		// X - Y != 0 --> X != Y.
		// TODO: We allow this with multiple uses as long as the other uses are not
		//       in phis. The phi use check is guarding against a codegen regression
		//       for a loop test. If the backend could undo this (and possibly
		//       subsequent transforms), we would not need this hack.
		if (cmp.mPredicate.IsEquality && c.IsZero && NoneOf(sub.Users, scope (u) => u is PHINode))
			return CmpInst.Create(pred, x, y);

		// The following transforms are only worth it if the only user of the subtract
		// is the icmp.
		// TODO: This is an artificial restriction for all of the transforms below
		//       that only need a single replacement icmp. Can these use the phi test
		//       like the transform above here?
		if (!sub.HasOneUse)
			return null;

		if (sub.HasNoSignedWrap)
		{
			// (icmp sgt (sub nsw X, Y), -1) -> (icmp sge X, Y)
			if ((pred == .ISGT) && c.IsAllOnes)
				return CmpInst.Create(.ISGE, x, y);

			// (icmp sgt (sub nsw X, Y), 0) -> (icmp sgt X, Y)
			if ((pred == .ISGT) && c.IsZero)
				return CmpInst.Create(.ISGT, x, y);

			// (icmp slt (sub nsw X, Y), 0) -> (icmp slt X, Y)
			if ((pred == .ISLT) && c.IsZero)
				return CmpInst.Create(.ISLT, x, y);

			// (icmp slt (sub nsw X, Y), 1) -> (icmp sle X, Y)
			if ((pred == .ISLT) && c.IsOne)
				return CmpInst.Create(.ISLE, x, y);
		}

		if (!Match(x, m_APInt(ref c2)))
			return null;

		// C2 - Y <u C -> (Y | (C - 1)) == C2
		//   iff (C2 & (C - 1)) == C - 1 and C is a power of 2
		if ((pred == .IULT) && c.IsPowerOf2 && ((c2 & (c - APInt(c.Width, 1))) == (c - APInt(c.Width, 1))))
			return CmpInst.Create(.IEQ, mBuilder.CreateOr(y, c - APInt(c.Width, 1)), x);

		// C2 - Y >u C -> (Y | C) != C2
		//   iff C2 & C == C and C + 1 is a power of 2
		if ((pred == .IUGT) && (c + APInt(c.Width, 1)).IsPowerOf2 && ((c2 & c) == c))
			return CmpInst.Create(.INE, mBuilder.CreateOr(y, c), x);

		// We have handled special cases that reduce.
		// Canonicalize any remaining sub to add as:
		// (C2 - Y) > C --> (Y + ~C2) < ~C
		let add = mBuilder.CreateAdd(y, ConstantInt.Get(ty, ~c2), "notsub", hasNUW, hasNSW);
		return CmpInst.Create(swappedPred, add, ConstantInt.Get(ty, ~c));
	}

	public Instruction FoldICmpBinOpWithConstantViaTruthTable(CmpInst cmp, Instruction bo, APInt c)
	{
		Value a = null;
		Value b = null;
		Constant c1 = null;
		Constant c2 = null;
		Constant c3 = null;
		Constant c4 = null;
		if ((!Match(bo.GetOperand(0), m_Select(m_Value(ref a), m_Constant(ref c1), m_Constant(ref c2)))) ||
			(!Match(bo.GetOperand(1), m_Select(m_Value(ref b), m_Constant(ref c3), m_Constant(ref c4)))) || (cmp.mType != a.mType) ||
			(cmp.mType != b.mType))
			return null;

		int table = 0;
		bool? ComputeTable(bool first, bool second)
		{
			let l = first ? c1 : c2;
			let r = second ? c3 : c4;
			if (let res = ConstantFolding.ConstantFoldBinaryOpOperands(bo.mOpcode, l, r, mLayout))
			{
				let val = res.mType.IsVector ? res.GetSplatValue() : res;
				if (let ci = val as ConstantInt)
					return CmpInst.Compare(ci.mValue, c, cmp.mPredicate);
			}
			return null;
		}

		for (int i = 0; i < 4; i++)
		{
			bool first = ((i >> 1) & 1) != 0;
			bool second = (i & 1) != 0;
			if (let res = ComputeTable(first, second))
				table |= res ? (1 << i) : 0;
			else
				return null;
		}

		// Synthesize optimal logic.
		if (let cond = CreateLogicFromTable(table, a, b, mBuilder, bo.HasOneUse))
			return ReplaceInstUsesWith(cmp, cond);
		return null;
	}

	/// Fold icmp (add X, Y), C.
	public Instruction FoldICmpAddConstant(CmpInst cmp, Instruction add, APInt c)
	{
		let y = add.GetOperand(1);
		let x = add.GetOperand(0);

		Value op0 = null;
		Value op1 = null;
		Instruction ext0 = null;
		Instruction ext1 = null;
		let pred = cmp.CmpPredicate;
		if (Match(add, m_Add(m_CombineAnd(m_Instruction(ref ext0), m_ZExtOrSExt(m_Value(ref op0))),
			m_CombineAnd(m_Instruction(ref ext1), m_ZExtOrSExt(m_Value(ref op1))))) && op0.mType.IsIntOrIntVectorOf(1) &&
			op1.mType.IsIntOrIntVectorOf(1))
		{
			int bw = c.Width;
			int table = 0;
			bool ComputeTable(bool op0Val, bool op1Val)
			{
				var res = APInt(bw, 0);
				if (op0Val)
					res += APInt(bw, (uint64)(IsZExtInst(ext0) ? 1 : -1), true);
				if (op1Val)
					res += APInt(bw, (uint64)(IsZExtInst(ext1) ? 1 : -1), true);
				return CmpInst.Compare(res, c, pred);
			}

			table |= ComputeTable(false, false) ? (1 << 0) : 0;
			table |= ComputeTable(false, true) ? (1 << 1) : 0;
			table |= ComputeTable(true, false) ? (1 << 2) : 0;
			table |= ComputeTable(true, true) ? (1 << 3) : 0;
			if (let cond = CreateLogicFromTable(table, op0, op1, mBuilder, add.HasOneUse))
				return ReplaceInstUsesWith(cmp, cond);
		}
		APInt c2 = default;
		if (cmp.mPredicate.IsEquality || !Match(y, m_APInt(ref c2)))
			return null;

		// Fold icmp pred (add X, C2), C.
		let ty = add.mType;

		// If the add does not wrap, we can always adjust the compare by subtracting
		// the constants. Equality comparisons are handled elsewhere. SGE/SLE/UGE/ULE
		// have been canonicalized to SGT/SLT/UGT/ULT.
		if (add.HasNoUnsignedWrap && ((pred == CmpPredicate.IUGT) || (pred == CmpPredicate.IULT)))
		{
			bool overflow = false;
			let newC = c.USubOv(c2, out overflow);
			// If there is overflow, the result must be true or false.
			if (!overflow)
			{
				// icmp Pred (add nsw X, C2), C --> icmp Pred X, (C - C2)
				return CmpInst.Create(pred, x, ConstantInt.Get(ty, newC));
			}
		}

		CmpPredicate chosenPred = pred.PreferredSignedPredicate;

		if (add.HasNoSignedWrap && ((chosenPred == .ISGT) || (chosenPred == .ISLT)))
		{
			bool overflow = false;
			let newC = c.SSubOv(c2, out overflow);
			if (!overflow)
			{
				// icmp samesign ugt/ult (add nsw X, C2), C
				//   -> icmp sgt/slt X, (C - C2)
				return CmpInst.Create(chosenPred, x, ConstantInt.Get(ty, newC));
			}
		}

		if (pred.IsUnsigned && add.HasNoSignedWrap && !c.IsNegative && (!(c - c2).IsNegative) &&
			ValueTracking.ComputeConstantRange(x, true).Add(ConstantRange(c2)).IsAllNonNegative)
			return CmpInst.Create(pred.Signed, x, ConstantInt.Get(ty, c - c2));

		let cr = ConstantRange.MakeExactICmpRegion(pred, c).Subtract(c2);
		let upper = cr.Upper;
		let lower = cr.Lower;
		if (cmp.mPredicate.IsSigned)
		{
			if (lower.IsSignedMin)
				return CmpInst.Create(.ISLT, x, ConstantInt.Get(ty, upper));
			if (upper.IsSignedMin)
				return CmpInst.Create(.ISGE, x, ConstantInt.Get(ty, lower));
		}
		else
		{
			if (lower.IsZero)
				return CmpInst.Create(.IULT, x, ConstantInt.Get(ty, upper));
			if (upper.IsZero)
				return CmpInst.Create(.IUGE, x, ConstantInt.Get(ty, lower));
		}

		// This set of folds is intentionally placed after folds that use no-wrapping
		// flags because those folds are likely better for later analysis/codegen.
		let sMax = APInt.SignedMax(ty.ScalarSizeInBits);
		let sMin = APInt.SignedMin(ty.ScalarSizeInBits);

		// Fold compare with offset to opposite sign compare if it eliminates offset:
		// (X + C2) >u C --> X <s -C2 (if C == C2 + SMAX)
		if ((pred == CmpPredicate.IUGT) && (c == (c2 + sMax)))
			return CmpInst.Create(.ISLT, x, ConstantInt.Get(ty, -c2));

		// (X + C2) <u C --> X >s ~C2 (if C == C2 + SMIN)
		if ((pred == CmpPredicate.IULT) && (c == (c2 + sMin)))
			return CmpInst.Create(.ISGT, x, ConstantInt.Get(ty, ~c2));

		// (X + C2) >s C --> X <u (SMAX - C) (if C == C2 - 1)
		if ((pred == CmpPredicate.ISGT) && (c == (c2 - APInt(c2.Width, 1))))
			return CmpInst.Create(.IULT, x, ConstantInt.Get(ty, sMax - c));

		// (X + C2) <s C --> X >u (C ^ SMAX) (if C == C2)
		if ((pred == CmpPredicate.ISLT) && (c == c2))
			return CmpInst.Create(.IUGT, x, ConstantInt.Get(ty, c ^ sMax));

		// (X + -1) <u C --> X <=u C (if X is never null)
		if ((pred == CmpPredicate.IULT) && c2.IsAllOnes)
		{
			let q = mSQ.GetWithInstruction(cmp);
			if (ValueTracking.IsKnownNonZero(x, q))
				return CmpInst.Create(.IULE, x, ConstantInt.Get(ty, c));
		}

		if (!add.HasOneUse)
			return null;

		// X+C <u C2 -> (X & -C2) == C
		//   iff C & (C2-1) == 0
		//       C2 is a power of 2
		if ((pred == CmpPredicate.IULT) && c.IsPowerOf2 && (c2 & (c - APInt(c.Width, 1))).IsValue(0))
			return CmpInst.Create(.IEQ, mBuilder.CreateAnd(x, -c), ConstantExpr.Neg((Constant)y));

		// X+C2 <u C -> (X & C) == 2C
		//   iff C == -(C2)
		//       C2 is a power of 2
		if ((pred == CmpPredicate.IULT) && c2.IsPowerOf2 && (c == (-c2)))
			return CmpInst.Create(.INE, mBuilder.CreateAnd(x, c), ConstantInt.Get(ty, c * APInt(c.Width, 2)));

		// X+C >u C2 -> (X & ~C2) != C
		//   iff C & C2 == 0
		//       C2+1 is a power of 2
		if ((pred == CmpPredicate.IUGT) && (c + APInt(c.Width, 1)).IsPowerOf2 && (c2 & c).IsValue(0))
			return CmpInst.Create(.INE, mBuilder.CreateAnd(x, ~c), ConstantExpr.Neg((Constant)y));

		// The range test idiom can use either ult or ugt. Arbitrarily canonicalize
		// to the ult form.
		// X+C2 >u C -> X+(C2-C-1) <u ~C
		if (pred == CmpPredicate.IUGT)
			return CmpInst.Create(.IULT, mBuilder.CreateAdd(x, ConstantInt.Get(ty, (c2 - c) - APInt((c2 - c).Width, 1))), ConstantInt.Get(ty, ~c));

		// zext(V) + C2 pred C -> V + C3 pred' C4
		Value v = null;
		if (Match(x, m_ZExt(m_Value(ref v))))
		{
			let newCmpTy = v.mType;
			int newCmpBW = newCmpTy.ScalarSizeInBits;
			if (ShouldChangeType(ty, newCmpTy))
			{
				let srcCR = cr.Truncate(newCmpBW, InstFlags.NUW);
				CmpPredicate equivPred = default;
				APInt equivInt = default;
				APInt equivOffset = default;

				srcCR.GetEquivalentICmp(ref equivPred, ref equivInt, ref equivOffset);
				return CmpInst.Create(equivPred, equivOffset.IsZero ? v :
					mBuilder.CreateAdd(v, ConstantInt.Get(newCmpTy, equivOffset)), ConstantInt.Get(newCmpTy, equivInt));
			}
		}

		return null;
	}

	/// Match a select chain which produces one of three values based on whether
	/// the LHS is less than, equal to, or greater than RHS respectively.
	/// Return true if we matched a three way compare idiom. The LHS, RHS, Less,
	/// Equal and Greater values are saved in the matching process and returned to
	/// the caller.
	public bool MatchThreeWayIntCompare(Instruction si, ref Value lhs, ref Value rhs, ref ConstantInt less, ref ConstantInt equal,
		ref ConstantInt greater)
	{
		// TODO: Generalize this to work with other comparison idioms or ensure
		// they get canonicalized into this form.
		// select i1 (a == b),
		//        i32 Equal,
		//        i32 (select i1 (a < b), i32 Less, i32 Greater)
		// where Equal, Less and Greater are placeholders for any three constants.
		SameSignPredicate predA = .();
		if ((!Match(si.GetOperand(0), m_ICmp(ref predA, m_Value(ref lhs), m_Value(ref rhs)))) || !predA.IsEquality)
			return false;
		var equalVal = si.GetOperand(1);
		var unequalVal = si.GetOperand(2);
		// We still can get non-canonical predicate here, so canonicalize.
		if (predA == CmpPredicate.INE)
			Swap!(equalVal, unequalVal);
		if (!Match(equalVal, m_ConstantInt(ref equal)))
			return false;
		SameSignPredicate predB = .();
		Value lhs2 = null;
		Value rhs2 = null;
		if (!Match(unequalVal,
			m_Select(m_ICmp(ref predB, m_Value(ref lhs2), m_Value(ref rhs2)), m_ConstantInt(ref less), m_ConstantInt(ref greater))))
			return false;
		// We can get predicate mismatch here, so canonicalize if possible:
		// First, ensure that 'LHS' match.
		if (lhs2 != lhs)
		{
			// x sgt y <--> y slt x
			Swap!(lhs2, rhs2);
			predB = SameSignPredicate(predB.Swapped);
		}
		if (lhs2 != lhs)
			return false;
		// We also need to canonicalize 'RHS'.
		if ((predB == CmpPredicate.ISGT) && (rhs2 is Constant))
		{
			// x sgt C-1  <-->  x sge C  <-->  not(x slt C)
			let flippedStrictness = GetFlippedStrictnessPredicateAndConstant(predB, (Constant)rhs2);
			if (!flippedStrictness.HasValue)
				return false;
			rhs2 = flippedStrictness.Value.1;
			// And kind-of perform the result swap.
			Swap!(less, greater);
			predB = SameSignPredicate(.ISLT);
		}
		return (predB == CmpPredicate.ISLT) && (rhs == rhs2);
	}

	public Instruction FoldICmpSelectConstant(CmpInst cmp, Instruction select, ConstantInt c)
	{
		// If we're testing a constant value against the result of a three way
		// comparison, the result can be expressed directly in terms of the
		// original values being compared.  Note: We could possibly be more
		// aggressive here and remove the hasOneUse test. The original select is
		// really likely to simplify or sink when we remove a test of the result.
		Value origLHS = null;
		Value origRHS = null;
		ConstantInt c1LessThan = null;
		ConstantInt c2Equal = null;
		ConstantInt c3GreaterThan = null;
		if (cmp.HasOneUse && MatchThreeWayIntCompare(select, ref origLHS, ref origRHS, ref c1LessThan, ref c2Equal, ref c3GreaterThan))
		{
			bool trueWhenLessThan = CmpInst.Compare(c1LessThan.mValue, c.mValue, cmp.mPredicate);
			bool trueWhenEqual = CmpInst.Compare(c2Equal.mValue, c.mValue, cmp.mPredicate);
			bool trueWhenGreaterThan = CmpInst.Compare(c3GreaterThan.mValue, c.mValue, cmp.mPredicate);

			// This generates the new instruction that will replace the original Cmp
			// Instruction. Instead of enumerating the various combinations when
			// TrueWhenLessThan, TrueWhenEqual and TrueWhenGreaterThan are true versus
			// false, we rely on chaining of ORs and future passes of InstCombine to
			// simplify the OR further (i.e. a s< b || a == b becomes a s<= b).
			// When none of the three constants satisfy the predicate for the RHS (C),
			// the entire original Cmp can be simplified to a false.
			Value cond = mBuilder.mContext.GetBool(false);
			if (trueWhenLessThan)
				cond = mBuilder.CreateOr(cond, mBuilder.CreateICmp(.ISLT, origLHS, origRHS));
			if (trueWhenEqual)
				cond = mBuilder.CreateOr(cond, mBuilder.CreateICmp(.IEQ, origLHS, origRHS));
			if (trueWhenGreaterThan)
				cond = mBuilder.CreateOr(cond, mBuilder.CreateICmp(.ISGT, origLHS, origRHS));

			return ReplaceInstUsesWith(cmp, cond);
		}
		return null;
	}

	public Instruction FoldICmpBitCast(CmpInst cmp)
	{
		let bitcast = AsBitCastInst(cmp.GetOperand(0));
		if (bitcast == null)
			return null;

		CmpPredicate pred = cmp.mPredicate;
		let op1 = cmp.GetOperand(1);
		let bcSrcOp = bitcast.GetOperand(0);
		let srcType = bitcast.GetOperand(0).mType;
		let dstType = bitcast.mType;

		// Make sure the bitcast doesn't change between scalar and vector and
		// doesn't change the number of vector elements.
		if ((srcType.IsVector == dstType.IsVector) && (srcType.ScalarSizeInBits == dstType.ScalarSizeInBits))
		{
			// Zero-equality and sign-bit checks are preserved through sitofp + bitcast.
			Value x = null;
			if (Match(bcSrcOp, m_SIToFP(m_Value(ref x))))
			{
				// icmp  eq (bitcast (sitofp X)), 0 --> icmp  eq X, 0
				// icmp  ne (bitcast (sitofp X)), 0 --> icmp  ne X, 0
				// icmp slt (bitcast (sitofp X)), 0 --> icmp slt X, 0
				// icmp sgt (bitcast (sitofp X)), 0 --> icmp sgt X, 0
				if (((pred == .IEQ) || (pred == .ISLT) || (pred == .INE) || (pred == .ISGT)) && Match(op1, m_Zero()))
					return CmpInst.Create(pred, x, Constant.NullValue(x.mType));

				// icmp slt (bitcast (sitofp X)), 1 --> icmp slt X, 1
				if ((pred == .ISLT) && Match(op1, m_One()))
					return CmpInst.Create(pred, x, ConstantInt.Get(x.mType, 1));

				// icmp sgt (bitcast (sitofp X)), -1 --> icmp sgt X, -1
				if ((pred == .ISGT) && Match(op1, m_AllOnes()))
					return CmpInst.Create(pred, x, Constant.AllOnesValue(x.mType));
			}

			// Zero-equality checks are preserved through unsigned floating-point casts:
			// icmp eq (bitcast (uitofp X)), 0 --> icmp eq X, 0
			// icmp ne (bitcast (uitofp X)), 0 --> icmp ne X, 0
			if (Match(bcSrcOp, m_UIToFP(m_Value(ref x))))
			{
				if (cmp.mPredicate.IsEquality && Match(op1, m_Zero()))
					return CmpInst.Create(pred, x, Constant.NullValue(x.mType));
			}

			APInt c = default;
			bool trueIfSigned = false;
			if (Match(op1, m_APInt(ref c)) && bitcast.HasOneUse)
			{
				// If this is a sign-bit test of a bitcast of a casted FP value, eliminate
				// the FP extend/truncate because that cast does not change the sign-bit.
				// This is true for all standard IEEE-754 types and the X86 80-bit type.
				// The sign-bit is always the most significant bit in those types.
				if (IsSignBitCheck(pred, c, ref trueIfSigned) &&
					(Match(bcSrcOp, m_FPExt(m_Value(ref x))) || Match(bcSrcOp, m_FPTrunc(m_Value(ref x)))))
				{
					// (bitcast (fpext/fptrunc X)) to iX) < 0 --> (bitcast X to iY) < 0
					// (bitcast (fpext/fptrunc X)) to iX) > -1 --> (bitcast X to iY) > -1
					let xType = x.mType;

					// We can't currently handle Power style floating point operations here.
					if (!((xType.mKind == .PPCFP128) || (srcType.mKind == .PPCFP128)))
					{
						var newType = mBuilder.mContext.GetInt(xType.ScalarSizeInBits);
						if (let xvTy = xType.AsVector)
							newType = IRType.Vector(newType, xvTy.ElementCount);
						let newBitcast = mBuilder.CreateBitCast(x, newType);
						if (trueIfSigned)
							return CmpInst.Create(.ISLT, newBitcast, Constant.NullValue(newType));
						else
							return CmpInst.Create(.ISGT, newBitcast, Constant.AllOnesValue(newType));
					}
				}

				// icmp eq/ne (bitcast X to int), special fp -> llvm.is.fpclass(X, class)
				let fpType = srcType.ScalarType;
				if (!cmp.mParent.mFunc.HasFnAttribute(.NoImplicitFloat) && cmp.mPredicate.IsEquality && fpType.IsIEEELikeFPTy)
				{
					FPClassTest mask = FPClasses.Classify(APFloat(fpType.FloatKind, c));
					if ((mask & (FPClassTest.Inf | FPClassTest.Zero)) != 0)
					{
						if (pred == .INE)
							mask = (~mask) & FPClassTest.All;
						return ReplaceInstUsesWith(cmp, mBuilder.CreateIsFPClass(bcSrcOp, mask));
					}
				}
			}
		}

		APInt c = default;
		if (!Match(cmp.GetOperand(1), m_APInt(ref c)) || !dstType.IsInteger || !srcType.IsIntOrIntVector)
			return null;

		// If this is checking if all elements of a vector compare are set or not,
		// invert the casted vector equality compare and test if all compare
		// elements are clear or not. Compare against zero is generally easier for
		// analysis and codegen.
		// icmp eq/ne (bitcast (not X) to iN), -1 --> icmp eq/ne (bitcast X to iN), 0
		// Example: are all elements equal? --> are zero elements not equal?
		// TODO: Try harder to reduce compare of 2 freely invertible operands?
		if (cmp.mPredicate.IsEquality && c.IsAllOnes && bitcast.HasOneUse)
		{
			if (let notBCSrcOp = GetFreelyInverted(bcSrcOp, bcSrcOp.HasOneUse, mBuilder))
			{
				let cast = mBuilder.CreateBitCast(notBCSrcOp, dstType);
				return CmpInst.Create(pred, cast, Constant.NullValue(dstType));
			}
		}

		// If this is checking if all elements of an extended vector are clear or not,
		// compare in a narrow type to eliminate the extend:
		// icmp eq/ne (bitcast (ext X) to iN), 0 --> icmp eq/ne (bitcast X to iM), 0
		Value x = null;
		if (cmp.mPredicate.IsEquality && c.IsZero && bitcast.HasOneUse && Match(bcSrcOp, m_ZExtOrSExt(m_Value(ref x))))
		{
			if (let vecTy = x.mType.AsFixedVector)
			{
				let newType = mBuilder.mContext.GetInt((int)((uint64)vecTy.PrimitiveSizeInBits));
				let newCast = mBuilder.CreateBitCast(x, newType);
				return CmpInst.Create(pred, newCast, Constant.NullValue(newType));
			}
		}

		// Folding: icmp <pred> iN X, C
		//  where X = bitcast <M x iK> (shufflevector <M x iK> %vec, undef, SC)) to iN
		//    and C is a splat of a K-bit pattern
		//    and SC is a constant vector = <C', C', C', ..., C'>
		// Into:
		//   %E = extractelement <M x iK> %vec, i32 C'
		//   icmp <pred> iK %E, trunc(C)
		Value vec = null;
		Span<int32> mask = default;
		if (Match(bcSrcOp, m_Shuffle(m_Value(ref vec), m_Undef(), m_Mask(ref mask))))
		{
			// Check whether every element of Mask is the same constant
			if (AllEqual(mask))
			{
				let vecTy = srcType;
				let eltTy = vecTy.ElementType;
				if (c.IsSplat(eltTy.BitWidth))
				{
					// Fold the icmp based on the value of C
					// If C is M copies of an iK sized bit pattern,
					// then:
					//   =>  %E = extractelement <N x iK> %vec, i32 Elem
					//       icmp <pred> iK %SplatVal, <pattern>
					let elem = mBuilder.GetInt32(mask[0]);
					let extract = mBuilder.CreateExtractElement(vec, elem);
					let newC = ConstantInt.Get(eltTy, c.Trunc(eltTy.BitWidth));
					return CmpInst.Create(pred, extract, newC);
				}
			}
		}
		return null;
	}

	/// Try to fold integer comparisons with a constant operand: icmp Pred X, C
	/// where X is some kind of instruction.
	public Instruction FoldICmpInstWithConstant(CmpInst cmp)
	{
		APInt c = default;

		if (Match(cmp.GetOperand(1), m_APInt(ref c)))
		{
			if (let bo = AsBinaryOperator(cmp.GetOperand(0)))
			{
				if (let inst = FoldICmpBinOpWithConstant(cmp, bo, c))
					return inst;
			}

			if (let si = AsSelectInst(cmp.GetOperand(0)))
			{
				// For now, we only support constant integers while folding the
				// ICMP(SELECT)) pattern. We can extend this to support vector of integers
				// similar to the cases handled by binary ops above.
				if (let constRHS = cmp.GetOperand(1) as ConstantInt)
				{
					if (let inst = FoldICmpSelectConstant(cmp, si, constRHS))
						return inst;
				}
			}

			if (let ti = AsTruncInst(cmp.GetOperand(0)))
			{
				if (let inst = FoldICmpTruncConstant(cmp, ti, c))
					return inst;
			}

			if (let ii = AsIntrinsicInst(cmp.GetOperand(0)))
			{
				if (let inst = FoldICmpIntrinsicWithConstant(cmp, ii, c))
					return inst;
			}

			// (extractval ([s/u]subo X, Y), 0) == 0 --> X == Y
			// (extractval ([s/u]subo X, Y), 0) != 0 --> X != Y
			// TODO: This checks one-use, but that is not strictly necessary.
			let cmp0 = cmp.GetOperand(0);
			Value x = null;
			Value y = null;
			if (c.IsZero && cmp.mPredicate.IsEquality && cmp0.HasOneUse &&
				(Match(cmp0, m_ExtractValue(m_Intrinsic(.SsubWithOverflow, m_Value(ref x), m_Value(ref y)))) ||
				Match(cmp0, m_ExtractValue(m_Intrinsic(.UsubWithOverflow, m_Value(ref x), m_Value(ref y))))))
				return CmpInst.Create(cmp.mPredicate, x, y);
		}

		if (Match(cmp.GetOperand(1), m_APIntAllowPoison(ref c)))
			return FoldICmpInstWithConstantAllowPoison(cmp, c);

		return null;
	}

	/// Fold an icmp equality instruction with binary operator LHS and constant RHS:
	/// icmp eq/ne BO, C.
	public Instruction FoldICmpBinOpEqualityWithConstant(CmpInst cmp, Instruction bo, APInt c)
	{
		var cmp;
		// TODO: Some of these folds could work with arbitrary constants, but this
		// function is limited to scalar and vector splat constants.
		if (!cmp.mPredicate.IsEquality)
			return null;

		CmpPredicate pred = cmp.mPredicate;
		bool isICMPNE = pred == .INE;
		let rhs = (Constant)cmp.GetOperand(1);
		let bOp0 = bo.GetOperand(0);
		let bOp1 = bo.GetOperand(1);

		switch (bo.mOpcode)
		{
		case .SRem:
			// If we have a signed (X % (2^c)) == 0, turn it into an unsigned one.
			if (c.IsZero && bo.HasOneUse)
			{
				APInt boc = default;
				if (Match(bOp1, m_APInt(ref boc)) && boc.SGt(1) && boc.IsPowerOf2)
				{
					let newRem = mBuilder.CreateURem(bOp0, bOp1, bo.Name);
					return CmpInst.Create(pred, newRem, Constant.NullValue(bo.mType));
				}
			}
		case .Add:
			// (A + C2) == C --> A == (C - C2)
			// (A + C2) != C --> A != (C - C2)
			// TODO: Remove the one-use limitation? See discussion in D58633.
			if (let c2 = bOp1 as Constant)
			{
				if (bo.HasOneUse)
					return CmpInst.Create(pred, bOp0, ConstantExpr.Sub(rhs, c2));
			}
			else if (c.IsZero)
			{
				// Replace ((add A, B) != 0) with (A != -B) if A or B is
				// efficiently invertible, or if the add has just this one use.
				if (let negVal = Dyn_castNegVal(bOp1))
					return CmpInst.Create(pred, bOp0, negVal);
				if (let negVal = Dyn_castNegVal(bOp0))
					return CmpInst.Create(pred, negVal, bOp1);
				if (bo.HasOneUse)
				{
					// (add nuw A, B) != 0 -> (or A, B) != 0
					if (Match(bo, m_NUWAdd(m_Value(), m_Value())))
					{
						let or = mBuilder.CreateOr(bOp0, bOp1);
						return CmpInst.Create(pred, or, Constant.NullValue(bo.mType));
					}
					let neg = mBuilder.CreateNeg(bOp1);
					neg.TakeName(bo);
					return CmpInst.Create(pred, bOp0, neg);
				}
			}
		case .Xor:
			if (let boc = bOp1 as Constant)
			{
				// For the xor case, we can xor two constants together, eliminating
				// the explicit xor.
				return CmpInst.Create(pred, bOp0, ConstantExpr.Xor(rhs, boc));
			}
			else if (c.IsZero)
			{
				// Replace ((xor A, B) != 0) with (A != B)
				return CmpInst.Create(pred, bOp0, bOp1);
			}
		case .Or:
			APInt boc = default;
			if (Match(bOp1, m_APInt(ref boc)) && bo.HasOneUse && rhs.IsAllOnesValue)
			{
				// Comparing if all bits outside of a constant mask are set?
				// Replace (X | C) == -1 with (X & ~C) == ~C.
				// This removes the -1 constant.
				let notBOC = ConstantExpr.Not((Constant)bOp1);
				let and = mBuilder.CreateAnd(bOp0, notBOC);
				return CmpInst.Create(pred, and, notBOC);
			}
			// (icmp eq (or (select cond, 0, NonZero), Other), 0)
			//  -> (and cond, (icmp eq Other, 0))
			// (icmp ne (or (select cond, NonZero, 0), Other), 0)
			//  -> (or cond, (icmp ne Other, 0))
			Value cond = null;
			Value tv = null;
			Value fv = null;
			Value other = null;
			Value sel = null;
			if (c.IsZero && Match(bo,
				m_OneUse(m_c_Or(m_CombineAnd(m_Value(ref sel), m_Select(m_Value(ref cond), m_Value(ref tv), m_Value(ref fv))),
				m_Value(ref other)))) && (cond.mType == cmp.mType))
			{
				let q = mSQ.GetWithInstruction(cmp);
				// Easy case is if eq/ne matches whether 0 is trueval/falseval.
				if ((pred == .IEQ) ? Match(tv, m_Zero()) && ValueTracking.IsKnownNonZero(fv, q) : Match(fv, m_Zero()) &&
					ValueTracking.IsKnownNonZero(tv, q))
				{
					let cmp = mBuilder.CreateICmp(pred, other, Constant.NullValue(other.mType));
					return Instruction.CreateBinary((pred == .IEQ) ? Opcode.And : Opcode.Or, cmp, cond);
				}
				// Harder case is if eq/ne matches whether 0 is falseval/trueval. In this
				// case we need to invert the select condition so we need to be careful to
				// avoid creating extra instructions.
				// (icmp ne (or (select cond, 0, NonZero), Other), 0)
				//  -> (or (not cond), (icmp ne Other, 0))
				// (icmp eq (or (select cond, NonZero, 0), Other), 0)
				//  -> (and (not cond), (icmp eq Other, 0))
				//
				// Only do this if the inner select has one use, in which case we are
				// replacing `select` with `(not cond)`. Otherwise, we will create more
				// uses. NB: Trying to freely invert cond doesn't make sense here, as if
				// cond was freely invertable, the select arms would have been inverted.
				if (sel.HasOneUse && ((pred == .IEQ) ? Match(fv, m_Zero()) && ValueTracking.IsKnownNonZero(tv, q) : Match(tv, m_Zero()) &&
					ValueTracking.IsKnownNonZero(fv, q)))
				{
					let notCond = mBuilder.CreateNot(cond);
					let cmp = mBuilder.CreateICmp(pred, other, Constant.NullValue(other.mType));
					return Instruction.CreateBinary((pred == .IEQ) ? Opcode.And : Opcode.Or, cmp, notCond);
				}
			}
		case .UDiv, .SDiv:
			if (bo.IsExact)
			{
				// div exact X, Y eq/ne 0 -> X eq/ne 0
				// div exact X, Y eq/ne 1 -> X eq/ne Y
				// div exact X, Y eq/ne C ->
				//    if Y * C never-overflow && OneUse:
				//      -> Y * C eq/ne X
				if (c.IsZero)
					return CmpInst.Create(pred, bOp0, Constant.NullValue(bo.mType));
				else if (c.IsOne)
					return CmpInst.Create(pred, bOp0, bOp1);
				else if (bo.HasOneUse)
				{
					OverflowResult or2 = ComputeOverflow(.Mul, bo.mOpcode == .SDiv, bOp1, cmp.GetOperand(1), bo);
					if (or2 == .NeverOverflows)
					{
						let yc = mBuilder.CreateMul(bOp1, ConstantInt.Get(bo.mType, c));
						return CmpInst.Create(pred, yc, bOp0);
					}
				}
			}
			if ((bo.mOpcode == .UDiv) && c.IsZero)
			{
				// (icmp eq/ne (udiv A, B), 0) -> (icmp ugt/ule i32 B, A)
				CmpPredicate newPred = isICMPNE ? CmpPredicate.IULE : CmpPredicate.IUGT;
				return CmpInst.Create(newPred, bOp1, bOp0);
			}
		default:
			break;
		}
		return null;
	}

	/// Fold an equality icmp with LLVM intrinsic and constant operand.
	public Instruction FoldICmpEqIntrinsicWithConstant(CmpInst cmp, CallBase ii, APInt c)
	{
		let ty = ii.mType;
		int bitWidth = c.Width;
		CmpPredicate pred = cmp.mPredicate;

		switch (ii.IntrinsicID)
		{
		case .Abs:
			// abs(A) == 0  ->  A == 0
			// abs(A) == INT_MIN  ->  A == INT_MIN
			if (c.IsZero || c.IsSignedMin)
				return CmpInst.Create(pred, ii.GetOperand(0), ConstantInt.Get(ty, c));
		case .Bswap:
			// bswap(A) == C  ->  A == bswap(C)
			return CmpInst.Create(pred, ii.GetOperand(0), ConstantInt.Get(ty, c.ByteSwap()));
		case .Bitreverse:
			// bitreverse(A) == C  ->  A == bitreverse(C)
			return CmpInst.Create(pred, ii.GetOperand(0), ConstantInt.Get(ty, c.ReverseBits()));
		case .Ctlz, .Cttz:
			// ctz(A) == bitwidth(A)  ->  A == 0 and likewise for !=
			if (c.IsValue((uint64)bitWidth))
				return CmpInst.Create(pred, ii.GetOperand(0), Constant.NullValue(ty));

			// ctz(A) == C -> A & Mask1 == Mask2, where Mask2 only has bit C set
			// and Mask1 has bits 0..C+1 set. Similar for ctl, but for high bits.
			// Limit to one use to ensure we don't increase instruction count.
			int num = (int)c.LimitedValue((uint64)bitWidth);
			if ((num != bitWidth) && ii.HasOneUse)
			{
				bool isTrailing = ii.IntrinsicID == .Cttz;
				let mask1 = isTrailing ? APInt.LowBitsSet(bitWidth, num + 1) : APInt.HighBitsSet(bitWidth, num + 1);
				let mask2 = isTrailing ? APInt.OneBit(bitWidth, num) : APInt.OneBit(bitWidth, (bitWidth - num) - 1);
				return CmpInst.Create(pred, mBuilder.CreateAnd(ii.GetOperand(0), mask1), ConstantInt.Get(ty, mask2));
			}
		case .Ctpop:
			// popcount(A) == 0  ->  A == 0 and likewise for !=
			// popcount(A) == bitwidth(A)  ->  A == -1 and likewise for !=
			bool isZero = c.IsZero;
			if (isZero || c.IsValue((uint64)bitWidth))
				return CmpInst.Create(pred, ii.GetOperand(0), isZero ? Constant.NullValue(ty) : Constant.AllOnesValue(ty));
		case .Fshl, .Fshr:
			if (ii.GetOperand(0) == ii.GetOperand(1))
			{
				APInt rotAmtC = default;
				// ror(X, RotAmtC) == C --> X == rol(C, RotAmtC)
				// rol(X, RotAmtC) == C --> X == ror(C, RotAmtC)
				if (Match(ii.GetOperand(2), m_APInt(ref rotAmtC)))
				{
					let rotate = (int)rotAmtC.URem(APInt(rotAmtC.Width, (uint64)rotAmtC.Width)).ZExtValue;
					return CmpInst.Create(pred, ii.GetOperand(0), (ii.IntrinsicID == .Fshl) ? ConstantInt.Get(ty, c.RotR(rotate)) :
						ConstantInt.Get(ty, c.RotL(rotate)));
				}
			}
		case .Umax, .UaddSat:
			// uadd.sat(a, b) == 0  ->  (a | b) == 0
			// umax(a, b) == 0  ->  (a | b) == 0
			if (c.IsZero && ii.HasOneUse)
			{
				let or = mBuilder.CreateOr(ii.GetOperand(0), ii.GetOperand(1));
				return CmpInst.Create(pred, or, Constant.NullValue(ty));
			}
		case .SsubSat:
			// ssub.sat(a, b) == 0 -> a == b
			//
			// Note this doesn't work for ssub.sat.i1 because ssub.sat.i1 0, -1 = 0
			// (because 1 saturates to 0).  Just skip the optimization for i1.
			if (c.IsZero && (ii.mType.ScalarSizeInBits > 1))
				return CmpInst.Create(pred, ii.GetOperand(0), ii.GetOperand(1));
		case .UsubSat:
			// usub.sat(a, b) == 0  ->  a <= b
			if (c.IsZero)
			{
				CmpPredicate newPred = (pred == .IEQ) ? CmpPredicate.IULE : CmpPredicate.IUGT;
				return CmpInst.Create(newPred, ii.GetOperand(0), ii.GetOperand(1));
			}
		default:
			break;
		}

		return null;
	}

	/// Try to fold integer comparisons with a constant operand: icmp Pred X, C
	/// where X is some kind of instruction and C is AllowPoison.
	/// TODO: Move more folds which allow poison to this function.
	public Instruction FoldICmpInstWithConstantAllowPoison(CmpInst cmp, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;
		if (let ii = AsIntrinsicInst(cmp.GetOperand(0)))
		{
			switch (ii.IntrinsicID)
			{
			case .Fshl, .Fshr:
				if (cmp.mPredicate.IsEquality && (ii.GetOperand(0) == ii.GetOperand(1)))
				{
					// (rot X, ?) == 0/-1 --> X == 0/-1
					if (c.IsZero || c.IsAllOnes)
						return CmpInst.Create(pred, ii.GetOperand(0), cmp.GetOperand(1));
				}
			default:
				break;
			}
		}

		return null;
	}

	/// Fold an icmp with BinaryOp and constant operand: icmp Pred BO, C.
	public Instruction FoldICmpBinOpWithConstant(CmpInst cmp, Instruction bo, APInt c)
	{
		switch (bo.mOpcode)
		{
		case .Xor:
			if (let inst = FoldICmpXorConstant(cmp, bo, c))
				return inst;
		case .And:
			if (let inst = FoldICmpAndConstant(cmp, bo, c))
				return inst;
		case .Or:
			if (let inst = FoldICmpOrConstant(cmp, bo, c))
				return inst;
		case .Mul:
			if (let inst = FoldICmpMulConstant(cmp, bo, c))
				return inst;
		case .Shl:
			if (let inst = FoldICmpShlConstant(cmp, bo, c))
				return inst;
		case .LShr, .AShr:
			if (let inst = FoldICmpShrConstant(cmp, bo, c))
				return inst;
		case .SRem:
			if (let inst = FoldICmpSRemConstant(cmp, bo, c))
				return inst;
		case .UDiv:
			if (let inst = FoldICmpUDivConstant(cmp, bo, c))
				return inst;
			fallthrough;
		case .SDiv:
			if (let inst = FoldICmpDivConstant(cmp, bo, c))
				return inst;
		case .Sub:
			if (let inst = FoldICmpSubConstant(cmp, bo, c))
				return inst;
		case .Add:
			if (let inst = FoldICmpAddConstant(cmp, bo, c))
				return inst;
		default:
			break;
		}

		// TODO: These folds could be refactored to be part of the above calls.
		if (let inst = FoldICmpBinOpEqualityWithConstant(cmp, bo, c))
			return inst;

		// Fall back to handling `icmp pred (select A ? C1 : C2) binop (select B ? C3
		// : C4), C5` pattern, by computing a truth table of the four constant
		// variants.
		return FoldICmpBinOpWithConstantViaTruthTable(cmp, bo, c);
	}

	/// Fold an icmp with LLVM intrinsic and constant operand: icmp Pred II, C.
	public Instruction FoldICmpIntrinsicWithConstant(CmpInst cmp, CallBase ii, APInt c)
	{
		CmpPredicate pred = cmp.mPredicate;

		// Handle folds that apply for any kind of icmp.
		switch (ii.IntrinsicID)
		{
		case .UaddSat, .UsubSat:
			if (let folded = FoldICmpUSubSatOrUAddSatWithConstant(SameSignPredicate(pred), (CallBase)ii, c, mBuilder))
				return folded;
		case .Ctpop:
			let q = mSQ.GetWithInstruction(cmp);
			if (let r = FoldCtpopPow2Test(cmp, ii, c, mBuilder, q))
				return r;
		case .Scmp, .Ucmp:
			if (let folded = FoldICmpOfCmpIntrinsicWithConstant(SameSignPredicate(pred), ii, c, mBuilder))
				return folded;
		default:
			break;
		}

		if (cmp.mPredicate.IsEquality)
			return FoldICmpEqIntrinsicWithConstant(cmp, ii, c);

		let ty = ii.mType;
		int bitWidth = c.Width;
		switch (ii.IntrinsicID)
		{
		case .Ctpop:
			// (ctpop X > BitWidth - 1) --> X == -1
			let x = ii.GetOperand(0);
			if (c.IsValue((uint64)(bitWidth - 1)) && (pred == .IUGT))
				return CmpInst.Create(.IEQ, x, Constant.AllOnesValue(ty));
			// (ctpop X < BitWidth) --> X != -1
			if (c.IsValue((uint64)bitWidth) && (pred == .IULT))
				return CmpInst.Create(.INE, x, Constant.AllOnesValue(ty));
		case .Ctlz:
			// ctlz(0bXXXXXXXX) > 3 -> 0bXXXXXXXX < 0b00010000
			if ((pred == .IUGT) && c.ULt((uint64)bitWidth))
			{
				int num = (int)c.LimitedValue();
				let limit = APInt.OneBit(bitWidth, (bitWidth - num) - 1);
				return CmpInst.Create(.IULT, ii.GetOperand(0), ConstantInt.Get(ty, limit));
			}

			// ctlz(0bXXXXXXXX) < 3 -> 0bXXXXXXXX > 0b00011111
			if ((pred == .IULT) && c.UGe(1) && c.ULe((uint64)bitWidth))
			{
				int num = (int)c.LimitedValue();
				let limit = APInt.LowBitsSet(bitWidth, bitWidth - num);
				return CmpInst.Create(.IUGT, ii.GetOperand(0), ConstantInt.Get(ty, limit));
			}
		case .Cttz:
			// Limit to one use to ensure we don't increase instruction count.
			if (!ii.HasOneUse)
				return null;

			// cttz(0bXXXXXXXX) > 3 -> 0bXXXXXXXX & 0b00001111 == 0
			if ((pred == .IUGT) && c.ULt((uint64)bitWidth))
			{
				let mask = APInt.LowBitsSet(bitWidth, (int)(c.LimitedValue() + 1));
				return CmpInst.Create(.IEQ, mBuilder.CreateAnd(ii.GetOperand(0), mask), Constant.NullValue(ty));
			}

			// cttz(0bXXXXXXXX) < 3 -> 0bXXXXXXXX & 0b00000111 != 0
			if ((pred == .IULT) && c.UGe(1) && c.ULe((uint64)bitWidth))
			{
				let mask = APInt.LowBitsSet(bitWidth, (int)c.LimitedValue());
				return CmpInst.Create(.INE, mBuilder.CreateAnd(ii.GetOperand(0), mask), Constant.NullValue(ty));
			}
		case .SsubSat:
			// ssub.sat(a, b) spred 0 -> a spred b
			//
			// Note this doesn't work for ssub.sat.i1 because ssub.sat.i1 0, -1 = 0
			// (because 1 saturates to 0).  Just skip the optimization for i1.
			if (pred.IsSigned && (c.Width > 1))
			{
				if (c.IsZero)
					return CmpInst.Create(pred, ii.GetOperand(0), ii.GetOperand(1));
				// X s<= 0 is cannonicalized to X s< 1
				if ((pred == .ISLT) && c.IsOne)
					return CmpInst.Create(.ISLE, ii.GetOperand(0), ii.GetOperand(1));
				// X s>= 0 is cannonicalized to X s> -1
				if ((pred == .ISGT) && c.IsAllOnes)
					return CmpInst.Create(.ISGE, ii.GetOperand(0), ii.GetOperand(1));
			}
		default:
			break;
		}

		return null;
	}

	/// Handle icmp with constant (but not simple integer constant) RHS.
	public Instruction FoldICmpInstWithConstantNotInt(CmpInst inst)
	{
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let rhsc = op1 as Constant;
		let lhsi = op0 as Instruction;
		if ((rhsc == null) || (lhsi == null))
			return null;

		switch (lhsi.mOpcode)
		{
		case .IntToPtr:
			// icmp pred inttoptr(X), null -> icmp pred X, 0
			if (rhsc.IsNullValue && (mLayout.GetIntPtrType(rhsc.mType) == lhsi.GetOperand(0).mType))
				return CmpInst.Create(inst.mPredicate, lhsi.GetOperand(0), Constant.NullValue(lhsi.GetOperand(0).mType));
		case .Load:
			// Try to optimize things like "A[i] > 4" to index computations.
			if (let gep = lhsi.GetOperand(0) as GetElementPtrInst)
			{
				if (let res = FoldCmpLoadFromIndexedGlobal((MemoryInst)lhsi, gep, inst))
					return res;
			}
		default:
		}

		return null;
	}

	public Instruction FoldSelectICmp(SameSignPredicate pred, Instruction si, Value rhs, CmpInst inst)
	{
		// Try to fold the comparison into the select arms, which will cause the
		// select to be converted into a logical and/or.
		Value SimplifyOp(Value op, bool selectCondIsTrue)
		{
			if (let res = InstructionSimplify.SimplifyICmpInst(pred, op, rhs, mSQ))
				return res;
			if (let impl = IsImpliedCondition(si.GetOperand(0), pred, op, rhs, mLayout, selectCondIsTrue))
				return ConstantInt.Get(inst.mType, impl ? 1 : 0);
			return null;
		}

		ConstantInt ci = null;
		var op1 = SimplifyOp(si.GetOperand(1), true);
		if (op1 != null)
			ci = op1 as ConstantInt;

		var op2 = SimplifyOp(si.GetOperand(2), false);
		if (op2 != null)
			ci = op2 as ConstantInt;

		bool Simplifies(Value op, int idx)
		{
			// A comparison of ucmp/scmp with a constant will fold into an icmp.
			APInt dummy = default;
			return (op != null) || (IsCmpIntrinsic(si.GetOperand(idx)) && si.GetOperand(idx).HasOneUse && Match(rhs, m_APInt(ref dummy)));
		}

		// We only want to perform this transformation if it will not lead to
		// additional code. This is true if either both sides of the select
		// fold to a constant (in which case the icmp is replaced with a select
		// which will usually simplify) or this is the only user of the
		// select (in which case we are trading a select+icmp for a simpler
		// select+icmp) or all uses of the select can be replaced based on
		// dominance information ("Global cases").
		bool transform = false;
		if ((op1 != null) && (op2 != null))
			transform = true;
		else if (Simplifies(op1, 1) || Simplifies(op2, 2))
		{
			// Local case
			if (si.HasOneUse)
				transform = true;
			else if ((ci != null) && !ci.mValue.IsZero)
			{
				// Global cases
				// When Op1 is constant try replacing select with second operand.
				// Otherwise Op2 is constant and try replacing select with first
				// operand.
				transform = ReplacedSelectWithOperand(si, inst, (op1 != null) ? 2 : 1);
			}
		}
		if (transform)
		{
			if (op1 == null)
				op1 = mBuilder.CreateICmp(pred, si.GetOperand(1), rhs, inst.Name);
			if (op2 == null)
				op2 = mBuilder.CreateICmp(pred, si.GetOperand(2), rhs, inst.Name);
			return Instruction.CreateSelect(si.GetOperand(0), op1, op2);
		}

		return null;
	}

	/// Fold
	///   (-1 u/ x) u< y
	///   ((x * y) ?/ x) != y
	/// to
	///   @llvm.?mul.with.overflow(x, y) plus extraction of overflow bit
	/// Note that the comparison is commutative, while inverted (u>=, ==) predicate
	/// will mean that we are looking for the opposite answer.
	public Value FoldMultiplicationOverflowCheck(CmpInst inst)
	{
		SameSignPredicate pred = .();
		Value x = null;
		Value y = null;
		Instruction mul = null;
		Instruction div = null;
		bool needNegation = false;
		// Look for: (-1 u/ x) u</u>= y
		if (!inst.mPredicate.IsEquality &&
			Match(inst, m_c_ICmp(ref pred, m_CombineAnd(m_OneUse(m_UDiv(m_AllOnes(), m_Value(ref x))), m_Instruction(ref div)), m_Value(ref y))))
		{
			mul = null;

			// Are we checking that overflow does not happen, or does happen?
			switch (pred.mPredicate)
			{
			case .IULT:
				needNegation = false;
			// OK
			case .IUGE:
				needNegation = true;
			// OK
			default:
				return null;
			// Wrong predicate.
			}
		}
		else if (inst.mPredicate.IsEquality &&
			Match(inst, m_c_ICmp(ref pred, m_Value(ref y),
			m_CombineAnd(m_OneUse(m_IDiv(m_CombineAnd(m_c_Mul(m_Deferred(ref y), m_Value(ref x)), m_Instruction(ref mul)), m_Deferred(ref x))),
			m_Instruction(ref div)))))
		{
			// Look for: ((x * y) / x) !=/== y
			needNegation = pred == CmpPredicate.IEQ;
		}
		else
			return null;

		let guard = scope InsertPointGuard(mBuilder);
		// If the pattern included (x * y), we'll want to insert new instructions
		// right before that original multiplication so that we can replace it.
		bool mulHadOtherUses = (mul != null) && !mul.HasOneUse;
		if (mulHadOtherUses)
			mBuilder.SetInsertPoint(mul);

		let call = mBuilder.CreateIntrinsic((div.mOpcode == .UDiv) ? IntrinsicID.UmulWithOverflow : IntrinsicID.SmulWithOverflow,
			scope IRType[](x.mType), scope Value[](x, y), null, "mul");

		// If the multiplication was used elsewhere, to ensure that we don't leave
		// "duplicate" instructions, replace uses of that original multiplication
		// with the multiplication result from the with.overflow intrinsic.
		if (mulHadOtherUses)
			ReplaceInstUsesWith(mul, mBuilder.CreateExtractValue(call, 0, "mul.val"));

		var res = mBuilder.CreateExtractValue(call, 1, "mul.ov");
		if (needNegation)
		{
			// This technically increases instruction count.
			res = mBuilder.CreateNot(res, "mul.not.ov");
		}

		// If we replaced the mul, erase it. Do this after all uses of Builder,
		// as the mul is used as insertion point.
		if (mulHadOtherUses)
			EraseInstFromFunction(mul);

		return res;
	}

	/// Try to fold icmp (binop), X or icmp X, (binop).
	/// TODO: A large part of this logic is duplicated in InstSimplify's
	/// simplifyICmpWithBinOp(). We should be able to share that and avoid the code
	/// duplication.
	public Instruction FoldICmpBinOp(CmpInst inst, SimplifyQuery sq)
	{
		let q = sq.GetWithInstruction(inst);
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);

		// Special logic for binary operators.
		let bo0 = AsBinaryOperator(op0);
		let bo1 = AsBinaryOperator(op1);
		if ((bo0 == null) && (bo1 == null))
			return null;

		if (let newICmp = FoldICmpXNegX(inst, mBuilder))
			return newICmp;

		CmpPredicate pred = inst.mPredicate;
		Value x = null;

		// Convert add-with-unsigned-overflow comparisons into a 'not' with compare.
		// (Op1 + X) u</u>= Op1 --> ~Op1 u</u>= X
		if (Match(op0, m_OneUse(m_c_Add(m_Specific(op1), m_Value(ref x)))) && ((pred == .IULT) || (pred == .IUGE)))
			return CmpInst.Create(pred, mBuilder.CreateNot(op1), x);
		// Op0 u>/u<= (Op0 + X) --> X u>/u<= ~Op0
		if (Match(op1, m_OneUse(m_c_Add(m_Specific(op0), m_Value(ref x)))) && ((pred == .IUGT) || (pred == .IULE)))
			return CmpInst.Create(pred, x, mBuilder.CreateNot(op0));

		{
			// (Op1 + X) + C u</u>= Op1 --> ~C - X u</u>= Op1
			Constant c = null;
			if (Match(op0, m_OneUse(m_Add(m_c_Add(m_Specific(op1), m_Value(ref x)), m_ImmConstant(ref c)))) && ((pred == .IULT) || (pred == .IUGE)))
			{
				let c2 = ConstantExpr.Not(c);
				return CmpInst.Create(pred, mBuilder.CreateSub(c2, x), op1);
			}
			// Op0 u>/u<= (Op0 + X) + C --> Op0 u>/u<= ~C - X
			if (Match(op1, m_OneUse(m_Add(m_c_Add(m_Specific(op0), m_Value(ref x)), m_ImmConstant(ref c)))) && ((pred == .IUGT) || (pred == .IULE)))
			{
				let c2 = ConstantExpr.Not(c);
				return CmpInst.Create(pred, op0, mBuilder.CreateSub(c2, x));
			}
		}

		// (icmp eq/ne (X, -P2), INT_MIN)
		//	-> (icmp slt/sge X, INT_MIN + P2)
		if (pred.IsEquality && (bo0 != null) && Match(inst.GetOperand(1), m_SignMask()) && Match(bo0, m_And(m_Value(), m_NegatedPower2OrZero())))
		{
			// Will Constant fold.
			let newC = mBuilder.CreateSub(inst.GetOperand(1), bo0.GetOperand(1));
			return CmpInst.Create((pred == .IEQ) ? CmpPredicate.ISLT : CmpPredicate.ISGE, bo0.GetOperand(0), newC);
		}

		{
			// Similar to above: an unsigned overflow comparison may use offset + mask:
			// ((Op1 + C) & C) u<  Op1 --> Op1 != 0
			// ((Op1 + C) & C) u>= Op1 --> Op1 == 0
			// Op0 u>  ((Op0 + C) & C) --> Op0 != 0
			// Op0 u<= ((Op0 + C) & C) --> Op0 == 0
			Instruction bo = null;
			APInt c = default;
			if (((pred == .IULT) || (pred == .IUGE)) && Match(op0, m_And(m_BinOp(ref bo), m_LowBitMask(ref c))) &&
				Match(bo, m_Add(m_Specific(op1), m_SpecificIntAllowPoison(c))))
			{
				CmpPredicate newPred = (pred == .IULT) ? CmpPredicate.INE : CmpPredicate.IEQ;
				let zero = Constant.NullValue(op1.mType);
				return CmpInst.Create(newPred, op1, zero);
			}

			if (((pred == .IUGT) || (pred == .IULE)) && Match(op1, m_And(m_BinOp(ref bo), m_LowBitMask(ref c))) &&
				Match(bo, m_Add(m_Specific(op0), m_SpecificIntAllowPoison(c))))
			{
				CmpPredicate newPred = (pred == .IUGT) ? CmpPredicate.INE : CmpPredicate.IEQ;
				let zero = Constant.NullValue(op1.mType);
				return CmpInst.Create(newPred, op0, zero);
			}
		}

		bool noOp0WrapProblem = false;
		bool noOp1WrapProblem = false;
		bool op0HasNUW = false;
		bool op1HasNUW = false;
		bool op0HasNSW = false;
		bool op1HasNSW = false;
		// Analyze the case when either Op0 or Op1 is an add instruction.
		// Op0 = A + B (or A and B are null); Op1 = C + D (or C and D are null).
		bool HasNoWrapProblem(Instruction bo, CmpPredicate pred, ref bool hasNSW, ref bool hasNUW)
		{
			if (IsOverflowingBinaryOperator(bo))
			{
				hasNUW = bo.HasNoUnsignedWrap;
				hasNSW = bo.HasNoSignedWrap;
				return pred.IsEquality || (pred.IsUnsigned && hasNUW) || (pred.IsSigned && hasNSW);
			}
			else if (bo.mOpcode == .Or)
			{
				hasNUW = true;
				hasNSW = true;
				return true;
			}
			else
				return false;
		}
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;

		if (bo0 != null)
		{
			Match(bo0, m_AddLike(m_Value(ref a), m_Value(ref b)));
			noOp0WrapProblem = HasNoWrapProblem(bo0, pred, ref op0HasNSW, ref op0HasNUW);
		}
		if (bo1 != null)
		{
			Match(bo1, m_AddLike(m_Value(ref c), m_Value(ref d)));
			noOp1WrapProblem = HasNoWrapProblem(bo1, pred, ref op1HasNSW, ref op1HasNUW);
		}

		// icmp (A+B), A -> icmp B, 0 for equalities or if there is no overflow.
		// icmp (A+B), B -> icmp A, 0 for equalities or if there is no overflow.
		if (((a == op1) || (b == op1)) && noOp0WrapProblem)
			return CmpInst.Create(pred, (a == op1) ? b : a, Constant.NullValue(op1.mType));

		// icmp C, (C+D) -> icmp 0, D for equalities or if there is no overflow.
		// icmp D, (C+D) -> icmp 0, C for equalities or if there is no overflow.
		if (((c == op0) || (d == op0)) && noOp1WrapProblem)
			return CmpInst.Create(pred, Constant.NullValue(op0.mType), (c == op0) ? d : c);

		// icmp (A+B), (A+D) -> icmp B, D for equalities or if there is no overflow.
		if ((a != null) && (c != null) && ((a == c) || (a == d) || (b == c) || (b == d)) && noOp0WrapProblem && noOp1WrapProblem)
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
			return CmpInst.Create(pred, y, z);
		}

		if (!pred.IsEquality)
		{
			// Return if both X and Y is divisible by Z/-Z.
			// TODO: Generalize to check if (X - Y) is divisible by Z/-Z.
			bool ShareCommonDivisor(Value x, Value y, Value z, bool isNegative)
			{
				APInt offsetC = default;
				if (!Match(z, m_APInt(ref offsetC)))
					return false;

				// Fast path for Z == 1/-1.
				if (isNegative ? offsetC.IsAllOnes : offsetC.IsOne)
					return true;

				var c = offsetC;
				if (isNegative)
					c.Negate();
				// Note: -INT_MIN is also negative.
				if (!c.IsStrictlyPositive)
					return false;

				return IsMultipleOf(x, c, q) && IsMultipleOf(y, c, q);
			}

			// TODO: The subtraction-related identities shown below also hold, but
			// canonicalization from (X -nuw 1) to (X + -1) means that the combinations
			// wouldn't happen even if they were implemented.
			//
			// icmp ult (A - 1), Op1 -> icmp ule A, Op1
			// icmp uge (A - 1), Op1 -> icmp ugt A, Op1
			// icmp ugt Op0, (C - 1) -> icmp uge Op0, C
			// icmp ule Op0, (C - 1) -> icmp ult Op0, C
			// icmp slt (A + -1), Op1 -> icmp sle A, Op1
			// icmp sge (A + -1), Op1 -> icmp sgt A, Op1
			// icmp sle (A + 1), Op1 -> icmp slt A, Op1
			// icmp sgt (A + 1), Op1 -> icmp sge A, Op1
			// icmp ule (A + 1), Op0 -> icmp ult A, Op1
			// icmp ugt (A + 1), Op0 -> icmp uge A, Op1
			if ((a != null) && noOp0WrapProblem && ShareCommonDivisor(a, op1, b, pred.IsLT || pred.IsGE))
				return CmpInst.Create(pred.FlippedStrictness, a, op1);

			// icmp sgt Op0, (C + -1) -> icmp sge Op0, C
			// icmp sle Op0, (C + -1) -> icmp slt Op0, C
			// icmp sge Op0, (C + 1) -> icmp sgt Op0, C
			// icmp slt Op0, (C + 1) -> icmp sle Op0, C
			// icmp uge Op0, (C + 1) -> icmp ugt Op0, C
			// icmp ult Op0, (C + 1) -> icmp ule Op0, C
			if ((c != null) && noOp1WrapProblem && ShareCommonDivisor(op0, c, d, pred.IsGT || pred.IsLE))
				return CmpInst.Create(pred.FlippedStrictness, op0, c);
		}

		// if C1 has greater magnitude than C2:
		//  icmp (A + C1), (C + C2) -> icmp (A + C3), C
		//  s.t. C3 = C1 - C2
		//
		// if C2 has greater magnitude than C1:
		//  icmp (A + C1), (C + C2) -> icmp A, (C + C3)
		//  s.t. C3 = C2 - C1
		if ((a != null) && (c != null) && noOp0WrapProblem && noOp1WrapProblem && (bo0.HasOneUse || bo1.HasOneUse) && !inst.mPredicate.IsUnsigned)
		{
			APInt ap1 = default;
			APInt ap2 = default;
			// TODO: Support non-uniform vectors.
			// TODO: Allow poison passthrough if B or D's element is poison.
			if (Match(b, m_APIntAllowPoison(ref ap1)) && Match(d, m_APIntAllowPoison(ref ap2)) && (ap1.IsNegative == ap2.IsNegative))
			{
				let ap1Abs = ap1.Abs();
				let ap2Abs = ap2.Abs();
				if (ap1Abs.UGe(ap2Abs))
				{
					let diff = ap1 - ap2;
					let c3 = Constant.IntegerValue(bo0.mType, diff);
					let newAdd = mBuilder.CreateAdd(a, c3, "", op0HasNUW && diff.ULe(ap1), op0HasNSW);
					return CmpInst.Create(pred, newAdd, c);
				}
				else
				{
					let diff = ap2 - ap1;
					let c3 = Constant.IntegerValue(bo0.mType, diff);
					let newAdd = mBuilder.CreateAdd(c, c3, "", op1HasNUW && diff.ULe(ap2), op1HasNSW);
					return CmpInst.Create(pred, a, newAdd);
				}
			}
			Constant cst1 = null;
			Constant cst2 = null;
			if (Match(b, m_ImmConstant(ref cst1)) && Match(d, m_ImmConstant(ref cst2)) && pred.IsEquality)
			{
				let diff = ConstantExpr.Sub(cst2, cst1);
				let newAdd = mBuilder.CreateAdd(c, diff);
				return CmpInst.Create(pred, a, newAdd);
			}
		}

		// Analyze the case when either Op0 or Op1 is a sub instruction.
		// Op0 = A - B (or A and B are null); Op1 = C - D (or C and D are null).
		a = null;
		b = null;
		c = null;
		d = null;
		if ((bo0 != null) && (bo0.mOpcode == .Sub))
		{
			a = bo0.GetOperand(0);
			b = bo0.GetOperand(1);
		}
		if ((bo1 != null) && (bo1.mOpcode == .Sub))
		{
			c = bo1.GetOperand(0);
			d = bo1.GetOperand(1);
		}

		// icmp (A-B), A -> icmp 0, B for equalities or if there is no overflow.
		if ((a == op1) && noOp0WrapProblem)
			return CmpInst.Create(pred, Constant.NullValue(op1.mType), b);
		// icmp C, (C-D) -> icmp D, 0 for equalities or if there is no overflow.
		if ((c == op0) && noOp1WrapProblem)
			return CmpInst.Create(pred, d, Constant.NullValue(op0.mType));

		// Convert sub-with-unsigned-overflow comparisons into a comparison of args.
		// (A - B) u>/u<= A --> B u>/u<= A
		if ((a == op1) && ((pred == .IUGT) || (pred == .IULE)))
			return CmpInst.Create(pred, b, a);
		// C u</u>= (C - D) --> C u</u>= D
		if ((c == op0) && ((pred == .IULT) || (pred == .IUGE)))
			return CmpInst.Create(pred, c, d);
		// (A - B) u>=/u< A --> B u>/u<= A  iff B != 0
		if ((a == op1) && ((pred == .IUGE) || (pred == .IULT)) && ValueTracking.IsKnownNonZero(b, q))
			return CmpInst.Create(pred.FlippedStrictness, b, a);
		// C u<=/u> (C - D) --> C u</u>= D  iff B != 0
		if ((c == op0) && ((pred == .IULE) || (pred == .IUGT)) && ValueTracking.IsKnownNonZero(d, q))
			return CmpInst.Create(pred.FlippedStrictness, c, d);

		// icmp (A-B), (C-B) -> icmp A, C for equalities or if there is no overflow.
		if ((b != null) && (d != null) && (b == d) && noOp0WrapProblem && noOp1WrapProblem)
			return CmpInst.Create(pred, a, c);

		// icmp (A-B), (A-D) -> icmp D, B for equalities or if there is no overflow.
		if ((a != null) && (c != null) && (a == c) && noOp0WrapProblem && noOp1WrapProblem)
			return CmpInst.Create(pred, d, b);

		// icmp (0-X) < cst --> x > -cst
		if (noOp0WrapProblem && pred.IsSigned)
		{
			Value x = null;
			if (Match(bo0, m_Neg(m_Value(ref x))))
			{
				if (let rhsc = op1 as Constant)
				{
					if (rhsc.IsNotMinSignedValue)
						return CmpInst.Create(inst.mPredicate.Swapped, x, ConstantExpr.Neg(rhsc));
				}
			}
		}

		if (let r = FoldICmpXorXX(inst, q, this))
			return r;
		if (let r = FoldICmpOrXX(inst, q, this))
			return r;

		{
			// Try to remove shared multiplier from comparison:
			// X * Z pred Y * Z
			Value x = null;
			Value y = null;
			Value z = null;
			if ((Match(op0, m_Mul(m_Value(ref x), m_Value(ref z))) && Match(op1, m_c_Mul(m_Specific(z), m_Value(ref y)))) ||
				(Match(op0, m_Mul(m_Value(ref z), m_Value(ref x))) && Match(op1, m_c_Mul(m_Specific(z), m_Value(ref y)))))
			{
				if (pred.IsSigned)
				{
					if (op0HasNSW && op1HasNSW)
					{
						let zKnown = ComputeKnownBits(z, inst);
						if (zKnown.IsStrictlyPositive)
							return CmpInst.Create(pred, x, y);
						if (zKnown.IsNegative)
							return CmpInst.Create(pred.Swapped, x, y);
						let lessThan = InstructionSimplify.SimplifyICmpInst(SameSignPredicate(.ISLT), x, y, sq.GetWithInstruction(inst));
						if ((lessThan != null) && Match(lessThan, m_One()))
							return CmpInst.Create(pred.Swapped, z, Constant.NullValue(z.mType));
						let greaterThan = InstructionSimplify.SimplifyICmpInst(SameSignPredicate(.ISGT), x, y, sq.GetWithInstruction(inst));
						if ((greaterThan != null) && Match(greaterThan, m_One()))
							return CmpInst.Create(pred, z, Constant.NullValue(z.mType));
					}
				}
				else
				{
					bool nonZero = false;
					if (pred.IsEquality)
					{
						// If X != Y, fold (X *nw Z) eq/ne (Y *nw Z) -> Z eq/ne 0
						if (((op0HasNSW && op1HasNSW) || (op0HasNUW && op1HasNUW)) && IsKnownNonEqual(x, y, sq))
							return CmpInst.Create(pred, z, Constant.NullValue(z.mType));

						let zKnown = ComputeKnownBits(z, inst);
						// if Z % 2 != 0
						//    X * Z eq/ne Y * Z -> X eq/ne Y
						if (zKnown.CountMaxTrailingZeros == 0)
							return CmpInst.Create(pred, x, y);
						nonZero = !zKnown.mOne.IsZero || ValueTracking.IsKnownNonZero(z, q);
						// if Z != 0 and nsw(X * Z) and nsw(Y * Z)
						//    X * Z eq/ne Y * Z -> X eq/ne Y
						if (nonZero && (bo0 != null) && (bo1 != null) && op0HasNSW && op1HasNSW)
							return CmpInst.Create(pred, x, y);
					}
					else
						nonZero = ValueTracking.IsKnownNonZero(z, q);

					// If Z != 0 and nuw(X * Z) and nuw(Y * Z)
					//    X * Z u{lt/le/gt/ge}/eq/ne Y * Z -> X u{lt/le/gt/ge}/eq/ne Y
					if (nonZero && (bo0 != null) && (bo1 != null) && op0HasNUW && op1HasNUW)
						return CmpInst.Create(pred, x, y);
				}
			}
		}

		Instruction sRem = null;
		// icmp (srem X, Y), Y
		if ((bo0 != null) && (bo0.mOpcode == .SRem) && (op1 == bo0.GetOperand(1)))
			sRem = bo0;
		else if ((bo1 != null) && (bo1.mOpcode == .SRem) && (op0 == bo1.GetOperand(1)))
		{
			// icmp Y, (srem X, Y)
			sRem = bo1;
		}
		if (sRem != null)
		{
			// We don't check hasOneUse to avoid increasing register pressure because
			// the value we use is the same value this instruction was already using.
			switch ((sRem == bo0) ? pred.Swapped : pred)
			{
			case .IEQ:
				return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
			case .INE:
				return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
			case .ISGT, .ISGE:
				return CmpInst.Create(.ISGT, sRem.GetOperand(1), Constant.AllOnesValue(sRem.mType));
			case .ISLT, .ISLE:
				return CmpInst.Create(.ISLT, sRem.GetOperand(1), Constant.NullValue(sRem.mType));
			default:
				break;
			}
		}

		if ((bo0 != null) && (bo1 != null) && (bo0.mOpcode == bo1.mOpcode) && (bo0.HasOneUse || bo1.HasOneUse) &&
			(bo0.GetOperand(1) == bo1.GetOperand(1)))
		{
			switch (bo0.mOpcode)
			{
			case .Add, .Sub, .Xor:
				if (inst.mPredicate.IsEquality)
				{
					// a+x icmp eq/ne b+x --> a icmp b
					return CmpInst.Create(pred, bo0.GetOperand(0), bo1.GetOperand(0));
				}

				APInt c = default;
				if (Match(bo0.GetOperand(1), m_APInt(ref c)))
				{
					// icmp u/s (a ^ signmask), (b ^ signmask) --> icmp s/u a, b
					if (c.IsSignedMin)
					{
						CmpPredicate newPred = inst.mPredicate.FlippedSignedness;
						return CmpInst.Create(newPred, bo0.GetOperand(0), bo1.GetOperand(0));
					}

					// icmp u/s (a ^ maxsignval), (b ^ maxsignval) --> icmp s/u' a, b
					if ((bo0.mOpcode == .Xor) && c.IsSignedMax)
					{
						CmpPredicate newPred = inst.mPredicate.FlippedSignedness;
						newPred = newPred.Swapped;
						return CmpInst.Create(newPred, bo0.GetOperand(0), bo1.GetOperand(0));
					}
				}
			case .Mul:
				if (!inst.mPredicate.IsEquality)
					break;

				APInt c = default;
				if (Match(bo0.GetOperand(1), m_APInt(ref c)) && !c.IsZero && !c.IsOne)
				{
					// icmp eq/ne (X * C), (Y * C) --> icmp (X & Mask), (Y & Mask)
					// Mask = -1 >> count-trailing-zeros(C).
					{
						int tZs = c.CountTrailingZeros();
						if (tZs != 0)
						{
							let mask = ConstantInt.Get(bo0.mType, APInt.LowBitsSet(c.Width, c.Width - tZs));
							let and1 = mBuilder.CreateAnd(bo0.GetOperand(0), mask);
							let and2 = mBuilder.CreateAnd(bo1.GetOperand(0), mask);
							return CmpInst.Create(pred, and1, and2);
						}
					}
				}
			case .UDiv, .LShr:
				if (inst.mPredicate.IsSigned || !bo0.IsExact || !bo1.IsExact)
					break;
				return CmpInst.Create(pred, bo0.GetOperand(0), bo1.GetOperand(0));
			case .SDiv:
				if ((!(inst.mPredicate.IsEquality || Match(bo0.GetOperand(1), m_NonNegative()))) || !bo0.IsExact || !bo1.IsExact)
					break;
				return CmpInst.Create(pred, bo0.GetOperand(0), bo1.GetOperand(0));
			case .AShr:
				if (!bo0.IsExact || !bo1.IsExact)
					break;
				return CmpInst.Create(pred, bo0.GetOperand(0), bo1.GetOperand(0));
			case .Shl:
				bool nuw = op0HasNUW && op1HasNUW;
				bool nsw = op0HasNSW && op1HasNSW;
				if (!nuw && !nsw)
					break;
				if (!nsw && inst.mPredicate.IsSigned)
					break;
				return CmpInst.Create(pred, bo0.GetOperand(0), bo1.GetOperand(0));
			default:
				break;
			}
		}

		if (bo0 != null)
		{
			// Transform  A & (L - 1) `ult` L --> L != 0
			var lSubOne = m_Add(m_Specific(op1), m_AllOnes());
			let bitwiseAnd = m_c_And(m_Value(), lSubOne);

			if (Match(bo0, bitwiseAnd) && (pred == .IULT))
			{
				let zero = Constant.NullValue(bo0.mType);
				return CmpInst.Create(.INE, op1, zero);
			}
		}

		// For unsigned predicates / eq / ne:
		// icmp pred (x << 1), x --> icmp getSignedPredicate(pred) x, 0
		// icmp pred x, (x << 1) --> icmp getSignedPredicate(pred) 0, x
		if (!pred.IsSigned)
		{
			if (Match(op0, m_Shl(m_Specific(op1), m_One())))
				return CmpInst.Create(pred.Signed, op1, Constant.NullValue(op1.mType));
			else if (Match(op1, m_Shl(m_Specific(op0), m_One())))
				return CmpInst.Create(pred.Signed, Constant.NullValue(op0.mType), op0);
		}

		if (let v = FoldMultiplicationOverflowCheck(inst))
			return ReplaceInstUsesWith(inst, v);

		if (let r = FoldICmpAndXX(inst, q, this))
			return r;

		if (let v = FoldICmpWithTruncSignExtendedVal(inst, mBuilder))
			return ReplaceInstUsesWith(inst, v);

		if (let v = FoldShiftIntoShiftInAnotherHandOfAndInICmp(inst, sq, mBuilder))
			return ReplaceInstUsesWith(inst, v);

		return null;
	}

	/// Fold icmp Pred min|max(X, Y), Z.
	public Instruction FoldICmpWithMinMax(Instruction inst, CallBase minMax, Value z, SameSignPredicate pred)
	{
		var pred;
		var x = minMax.GetOperand(0);
		var y = minMax.GetOperand(1);
		if (pred.IsSigned && !minMax.IsSignedIntrinsic)
			return null;
		if (pred.IsUnsigned && minMax.IsSignedIntrinsic)
		{
			// Revert the transform signed pred -> unsigned pred
			// TODO: We can flip the signedness of predicate if both operands of icmp
			// are negative.
			if (IsKnownNonNegative(z, mSQ.GetWithInstruction(inst)) && IsKnownNonNegative(minMax, mSQ.GetWithInstruction(inst)))
				pred = SameSignPredicate(pred.FlippedSignedness);
			else
				return null;
		}
		let q = mSQ.GetWithInstruction(inst);
		bool? IsCondKnownTrue(Value val)
		{
			if (val == null)
				return null;
			if (Match(val, m_One()))
				return true;
			if (Match(val, m_Zero()))
				return false;
			return null;
		}
		// Remove samesign here since it is illegal to keep it when we speculatively
		// execute comparisons. For example, `icmp samesign ult umax(X, -46), -32`
		// cannot be decomposed into `(icmp samesign ult X, -46) or (icmp samesign ult
		// -46, -32)`. `X` is allowed to be non-negative here.
		pred = SameSignPredicate(pred.DropSameSign());
		bool? cmpXZ = IsCondKnownTrue(InstructionSimplify.SimplifyICmpInst(pred, x, z, q));
		bool? cmpYZ = IsCondKnownTrue(InstructionSimplify.SimplifyICmpInst(pred, y, z, q));
		if (!cmpXZ.HasValue && !cmpYZ.HasValue)
			return null;
		if (!cmpXZ.HasValue)
		{
			Swap!(x, y);
			Swap!(cmpXZ, cmpYZ);
		}

		Instruction FoldIntoCmpYZ()
		{
			if (cmpYZ.HasValue)
				return ReplaceInstUsesWith(inst, ConstantInt.Bool(inst.mType, cmpYZ.Value));
			return CmpInst.Create(pred, y, z);
		}

		switch (pred.mPredicate)
		{
		case .IEQ, .INE:
			// If X == Z:
			//     Expr       Result
			// min(X, Y) == Z X <= Y
			// max(X, Y) == Z X >= Y
			// min(X, Y) != Z X > Y
			// max(X, Y) != Z X < Y
			if ((pred == CmpPredicate.IEQ) == cmpXZ.Value)
			{
				CmpPredicate newPred = minMax.MinMaxPredicate.NonStrict;
				if (pred == CmpPredicate.INE)
					newPred = newPred.Inverse;
				return CmpInst.Create(newPred, x, y);
			}
			// Otherwise (X != Z):
			CmpPredicate newPred = minMax.MinMaxPredicate;
			bool? minMaxCmpXZ = IsCondKnownTrue(InstructionSimplify.SimplifyICmpInst(SameSignPredicate(newPred), x, z, q));
			if (!minMaxCmpXZ.HasValue)
			{
				Swap!(x, y);
				Swap!(cmpXZ, cmpYZ);
				// Re-check pre-condition X != Z
				if (!cmpXZ.HasValue || ((pred == CmpPredicate.IEQ) == cmpXZ.Value))
					break;
				minMaxCmpXZ = IsCondKnownTrue(InstructionSimplify.SimplifyICmpInst(SameSignPredicate(newPred), x, z, q));
			}
			if (!minMaxCmpXZ.HasValue)
				break;
			if (minMaxCmpXZ.Value)
			{
				//    Expr         Fact    Result
				// min(X, Y) == Z  X < Z   false
				// max(X, Y) == Z  X > Z   false
				// min(X, Y) != Z  X < Z    true
				// max(X, Y) != Z  X > Z    true
				return ReplaceInstUsesWith(inst, ConstantInt.Bool(inst.mType, pred == CmpPredicate.INE));
			}
			else
			{
				//    Expr         Fact    Result
				// min(X, Y) == Z  X > Z   Y == Z
				// max(X, Y) == Z  X < Z   Y == Z
				// min(X, Y) != Z  X > Z   Y != Z
				// max(X, Y) != Z  X < Z   Y != Z
				return FoldIntoCmpYZ();
			}
		case .ISLT, .IULT, .ISLE, .IULE, .ISGT, .IUGT, .ISGE, .IUGE:
			bool isSame = minMax.MinMaxPredicate == pred.Strict;
			if (cmpXZ.Value)
			{
				if (isSame)
				{
					//      Expr        Fact    Result
					// min(X, Y) < Z    X < Z   true
					// min(X, Y) <= Z   X <= Z  true
					// max(X, Y) > Z    X > Z   true
					// max(X, Y) >= Z   X >= Z  true
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				}
				else
				{
					//      Expr        Fact    Result
					// max(X, Y) < Z    X < Z   Y < Z
					// max(X, Y) <= Z   X <= Z  Y <= Z
					// min(X, Y) > Z    X > Z   Y > Z
					// min(X, Y) >= Z   X >= Z  Y >= Z
					return FoldIntoCmpYZ();
				}
			}
			else
			{
				if (isSame)
				{
					//      Expr        Fact    Result
					// min(X, Y) < Z    X >= Z  Y < Z
					// min(X, Y) <= Z   X > Z   Y <= Z
					// max(X, Y) > Z    X <= Z  Y > Z
					// max(X, Y) >= Z   X < Z   Y >= Z
					return FoldIntoCmpYZ();
				}
				else
				{
					//      Expr        Fact    Result
					// max(X, Y) < Z    X >= Z  false
					// max(X, Y) <= Z   X > Z   false
					// min(X, Y) > Z    X <= Z  false
					// min(X, Y) >= Z   X < Z   false
					return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
				}
			}
		default:
			break;
		}

		return null;
	}

	/// Match and fold patterns like:
	///   icmp eq/ne X, min(max(X, Lo), Hi)
	/// which represents a range check and can be repsented as a ConstantRange.
	///
	/// For icmp eq, build ConstantRange [Lo, Hi + 1) and convert to:
	///   (X - Lo) u< (Hi + 1 - Lo)
	/// For icmp ne, build ConstantRange [Hi + 1, Lo) and convert to:
	///   (X - (Hi + 1)) u< (Lo - (Hi + 1))
	public Instruction FoldICmpWithClamp(CmpInst inst, Value x, CallBase min)
	{
		var x;
		if (!inst.mPredicate.IsEquality || !min.HasOneUse || !min.IntrinsicID.IsMin)
			return null;

		APInt lo = default;
		APInt hi = default;
		if (min.IsSignedIntrinsic)
		{
			if ((!Match(min.GetOperand(0), m_OneUse(m_SMax(m_Specific(x), m_APInt(ref lo))))) || !Match(min.GetOperand(1), m_APInt(ref hi)) ||
				!lo.SLt(hi))
				return null;
		}
		else
		{
			if ((!Match(min.GetOperand(0), m_OneUse(m_UMax(m_Specific(x), m_APInt(ref lo))))) || !Match(min.GetOperand(1), m_APInt(ref hi)) ||
				!lo.ULt(hi))
				return null;
		}

		let cr = ConstantRange.GetNonEmpty(lo, hi + APInt(hi.Width, 1));
		CmpPredicate pred = default;
		APInt c = default;
		APInt offset = default;
		if (inst.mPredicate == .IEQ)
			cr.GetEquivalentICmp(ref pred, ref c, ref offset);
		else
			cr.Inverse().GetEquivalentICmp(ref pred, ref c, ref offset);

		if (!offset.IsZero)
			x = mBuilder.CreateAdd(x, ConstantInt.Get(x.mType, offset));

		return ReplaceInstUsesWith(inst, mBuilder.CreateICmp(pred, x, ConstantInt.Get(x.mType, c)));
	}

	public Instruction FoldICmpEquality(CmpInst inst)
	{
		if (!inst.mPredicate.IsEquality)
			return null;

		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		CmpPredicate pred = inst.mPredicate;
		Value a = null;
		Value b = null;
		Value c = null;
		Value d = null;
		if (Match(op0, m_Xor(m_Value(ref a), m_Value(ref b))))
		{
			if ((a == op1) || (b == op1))
			{
				// (A^B) == A  ->  B == 0
				let otherVal = (a == op1) ? b : a;
				return CmpInst.Create(pred, otherVal, Constant.NullValue(a.mType));
			}

			if (Match(op1, m_Xor(m_Value(ref c), m_Value(ref d))))
			{
				// A^c1 == C^c2 --> A == C^(c1^c2)
				ConstantInt c1 = null;
				ConstantInt c2 = null;
				if (Match(b, m_ConstantInt(ref c1)) && Match(d, m_ConstantInt(ref c2)) && op1.HasOneUse)
				{
					let nc = ConstantInt.Get(mBuilder.mContext, c1.mValue ^ c2.mValue);
					let xor = mBuilder.CreateXor(c, nc);
					return CmpInst.Create(pred, a, xor);
				}

				// A^B == A^D -> B == D
				if (a == c)
					return CmpInst.Create(pred, b, d);
				if (a == d)
					return CmpInst.Create(pred, b, c);
				if (b == c)
					return CmpInst.Create(pred, a, d);
				if (b == d)
					return CmpInst.Create(pred, a, c);
			}
		}

		if (Match(op1, m_Xor(m_Value(ref a), m_Value(ref b))) && ((a == op0) || (b == op0)))
		{
			// A == (A^B)  ->  B == 0
			let otherVal = (a == op0) ? b : a;
			return CmpInst.Create(pred, otherVal, Constant.NullValue(a.mType));
		}

		// (X&Z) == (Y&Z) -> (X^Y) & Z == 0
		if (Match(op0, m_And(m_Value(ref a), m_Value(ref b))) && Match(op1, m_And(m_Value(ref c), m_Value(ref d))))
		{
			Value x = null;
			Value y = null;
			Value z = null;

			if (a == c)
			{
				x = b;
				y = d;
				z = a;
			}
			else if (a == d)
			{
				x = b;
				y = c;
				z = a;
			}
			else if (b == c)
			{
				x = a;
				y = d;
				z = b;
			}
			else if (b == d)
			{
				x = a;
				y = c;
				z = b;
			}

			if (x != null)
			{
				// If X^Y is a negative power of two, then `icmp eq/ne (Z & NegP2), 0`
				// will fold to `icmp ult/uge Z, -NegP2` incurringb no additional
				// instructions.
				APInt c0 = default;
				APInt c1 = default;
				bool xorIsNegP2 = Match(x, m_APInt(ref c0)) && Match(y, m_APInt(ref c1)) && (c0 ^ c1).IsNegatedPowerOf2;

				// If either Op0/Op1 are both one use or X^Y will constant fold and one of
				// Op0/Op1 are one use, proceed. In those cases we are instruction neutral
				// but `icmp eq/ne A, 0` is easier to analyze than `icmp eq/ne A, B`.
				int useCnt = ((op0.HasOneUse ? 1 : 0) + (op1.HasOneUse ? 1 : 0)) + (Match(x, m_ImmConstant()) && Match(y, m_ImmConstant()) ? 1 : 0);
				if (xorIsNegP2 || (useCnt >= 2))
				{
					// Build (X^Y) & Z
					op1 = mBuilder.CreateXor(x, y);
					op1 = mBuilder.CreateAnd(op1, z);
					return CmpInst.Create(pred, op1, Constant.NullValue(op1.mType));
				}
			}
		}

		{
			// Similar to above, but specialized for constant because invert is needed:
			// (X | C) == (Y | C) --> (X ^ Y) & ~C == 0
			Value x = null;
			Value y = null;
			Constant c = null;
			if (Match(op0, m_OneUse(m_Or(m_Value(ref x), m_Constant(ref c)))) && Match(op1, m_OneUse(m_Or(m_Value(ref y), m_Specific(c)))))
			{
				let xor = mBuilder.CreateXor(x, y);
				let and = mBuilder.CreateAnd(xor, ConstantExpr.Not(c));
				return CmpInst.Create(pred, and, Constant.NullValue(and.mType));
			}
		}

		if (Match(op1, m_ZExt(m_Value(ref a))) && (op0.HasOneUse || op1.HasOneUse))
		{
			// (B & (Pow2C-1)) == zext A --> A == trunc B
			// (B & (Pow2C-1)) != zext A --> A != trunc B
			APInt maskC = default;
			if (Match(op0, m_And(m_Value(ref b), m_LowBitMask(ref maskC))) && (maskC.CountTrailingOnes() == a.mType.ScalarSizeInBits))
				return CmpInst.Create(pred, a, mBuilder.CreateTrunc(b, a.mType));
		}

		// (A >> C) == (B >> C) --> (A^B) u< (1 << C)
		// For lshr and ashr pairs.
		APInt ap1 = default;
		APInt ap2 = default;
		if ((Match(op0, m_OneUse(m_LShr(m_Value(ref a), m_APIntAllowPoison(ref ap1)))) &&
			Match(op1, m_OneUse(m_LShr(m_Value(ref b), m_APIntAllowPoison(ref ap2))))) ||
			(Match(op0, m_OneUse(m_AShr(m_Value(ref a), m_APIntAllowPoison(ref ap1)))) &&
			Match(op1, m_OneUse(m_AShr(m_Value(ref b), m_APIntAllowPoison(ref ap2))))))
		{
			if (ap1 != ap2)
				return null;
			int typeBits = ap1.Width;
			int shAmt = (int)ap1.LimitedValue((uint64)typeBits);
			if ((shAmt < typeBits) && (shAmt != 0))
			{
				CmpPredicate newPred = (pred == .INE) ? CmpPredicate.IUGE : CmpPredicate.IULT;
				let xor = mBuilder.CreateXor(a, b, scope $"{inst.Name}.unshifted");
				let cmpVal = APInt.OneBit(typeBits, shAmt);
				return CmpInst.Create(newPred, xor, ConstantInt.Get(a.mType, cmpVal));
			}
		}

		// (A << C) == (B << C) --> ((A^B) & (~0U >> C)) == 0
		ConstantInt cst1 = null;
		if (Match(op0, m_OneUse(m_Shl(m_Value(ref a), m_ConstantInt(ref cst1)))) && Match(op1, m_OneUse(m_Shl(m_Value(ref b), m_Specific(cst1)))))
		{
			int typeBits = cst1.mValue.Width;
			int shAmt = (int)cst1.mValue.LimitedValue((uint64)typeBits);
			if ((shAmt < typeBits) && (shAmt != 0))
			{
				let xor = mBuilder.CreateXor(a, b, scope $"{inst.Name}.unshifted");
				let andVal = APInt.LowBitsSet(typeBits, typeBits - shAmt);
				let and = mBuilder.CreateAnd(xor, ConstantInt.Get(mBuilder.mContext, andVal), scope $"{inst.Name}.mask");
				return CmpInst.Create(pred, and, Constant.NullValue(cst1.mType));
			}
		}

		// Transform "icmp eq (trunc (lshr(X, cst1)), cst" to
		// "icmp (and X, mask), cst"
		uint64 shAmt = 0;
		if (op0.HasOneUse && Match(op0, m_Trunc(m_OneUse(m_LShr(m_Value(ref a), m_ConstantInt(ref shAmt))))) &&
			Match(op1, m_ConstantInt(ref cst1)) && !a.HasOneUse)
		{
			// Only do this when A has multiple uses.  This is most important to do
			// when it exposes other optimizations.
			int aSize = (int)((uint64)a.mType.PrimitiveSizeInBits);

			if (shAmt < ((uint64)aSize))
			{
				var maskV = APInt.LowBitsSet(aSize, (int)((uint64)op0.mType.PrimitiveSizeInBits));
				maskV = maskV.Shl((int)shAmt);

				var cmpV = cst1.mValue.ZExt(aSize);
				cmpV = cmpV.Shl((int)shAmt);

				let mask = mBuilder.CreateAnd(a, ConstantInt.Get(mBuilder.mContext, maskV));
				return CmpInst.Create(pred, mask, ConstantInt.Get(mBuilder.mContext, cmpV));
			}
		}

		if (let iCmp = FoldICmpIntrinsicWithIntrinsic(inst, mBuilder))
			return iCmp;

		// Match icmp eq (trunc (lshr A, BW), (ashr (trunc A), BW-1)), which checks
		// the top BW/2 + 1 bits are all the same. Create "A >=s INT_MIN && A <=s
		// INT_MAX", which we generate as "icmp ult (add A, 2^(BW-1)), 2^BW" to skip a
		// few steps of instcombine.
		int bitWidth = op0.mType.ScalarSizeInBits;
		if (Match(op0, m_AShr(m_Trunc(m_Value(ref a)), m_SpecificInt((uint64)(bitWidth - 1)))) &&
			Match(op1, m_Trunc(m_LShr(m_Specific(a), m_SpecificInt((uint64)bitWidth)))) && (a.mType.ScalarSizeInBits == (bitWidth * 2)) &&
			(inst.GetOperand(0).HasOneUse || inst.GetOperand(1).HasOneUse))
		{
			let c = APInt.OneBit(bitWidth * 2, bitWidth - 1);
			let add = mBuilder.CreateAdd(a, ConstantInt.Get(a.mType, c));
			return CmpInst.Create((pred == .IEQ) ? CmpPredicate.IULT : CmpPredicate.IUGE, add, ConstantInt.Get(a.mType, c.Shl(1)));
		}

		// Canonicalize:
		// Assume B_Pow2 != 0
		// 1. A & B_Pow2 != B_Pow2 -> A & B_Pow2 == 0
		// 2. A & B_Pow2 == B_Pow2 -> A & B_Pow2 != 0
		if (Match(op0, m_c_And(m_Specific(op1), m_Value())) && IsKnownToBeAPowerOfTwo(op1, false, inst))
			return CmpInst.Create(pred.Inverse, op0, Constant.NullValue(op0.mType));

		if (Match(op1, m_c_And(m_Specific(op0), m_Value())) && IsKnownToBeAPowerOfTwo(op0, false, inst))
			return CmpInst.Create(pred.Inverse, op1, Constant.NullValue(op1.mType));

		// Canonicalize:
		// icmp eq/ne X, OneUse(rotate-right(X))
		//    -> icmp eq/ne X, rotate-left(X)
		// We generally try to convert rotate-right -> rotate-left, this just
		// canonicalizes another case.
		if (Match(inst, m_c_ICmp(m_Value(ref a), m_OneUse(m_Intrinsic(.Fshr, m_Deferred(ref a), m_Deferred(ref a), m_Value(ref b))))))
			return CmpInst.Create(pred, a, mBuilder.CreateIntrinsic(op0.mType, IntrinsicID.Fshl, scope Value[](a, a, b)));

		// Canonicalize:
		// icmp eq/ne OneUse(A ^ Cst), B --> icmp eq/ne (A ^ B), Cst
		Constant cst = null;
		if (Match(inst, m_c_ICmp(m_OneUse(m_Xor(m_Value(ref a), m_ImmConstant(ref cst))), m_CombineAnd(m_Value(ref b), m_Unless(m_ImmConstant())))))
			return CmpInst.Create(pred, mBuilder.CreateXor(a, b), cst);

		{
			// (icmp eq/ne (and (add/sub/xor X, P2), P2), P2)
			var mMatcher = m_CombineOr(m_CombineOr(m_c_Add(m_Value(ref b), m_Deferred(ref a)), m_c_Xor(m_Value(ref b), m_Deferred(ref a))),
				m_Sub(m_Value(ref b), m_Deferred(ref a)));
			bool? isZero = null;
			if (Match(inst, m_c_ICmp(m_OneUse(m_c_And(m_Value(ref a), mMatcher)), m_Deferred(ref a))))
				isZero = false;
			else if (Match(inst, m_ICmp(m_OneUse(m_c_And(m_Value(ref a), mMatcher)), m_Zero())))
			{
				// (icmp eq/ne (and (add/sub/xor X, P2), P2), 0)
				isZero = true;
			}

			if (isZero.HasValue && IsKnownToBeAPowerOfTwo(a, true, inst))
			{
				// (icmp eq/ne (and (add/sub/xor X, P2), P2), P2)
				//    -> (icmp eq/ne (and X, P2), 0)
				// (icmp eq/ne (and (add/sub/xor X, P2), P2), 0)
				//    -> (icmp eq/ne (and X, P2), P2)
				return CmpInst.Create(pred, mBuilder.CreateAnd(b, a), isZero.Value ? a : Constant.NullValue(a.mType));
			}
		}

		if (let res = FoldICmpEqualityWithOffset(inst, mBuilder, SimplifyQuery.GetWithInstruction(inst)))
			return res;

		return null;
	}

	public Instruction FoldICmpWithTrunc(CmpInst iCmp)
	{
		CmpPredicate pred = iCmp.mPredicate;
		let op0 = iCmp.GetOperand(0);
		let op1 = iCmp.GetOperand(1);

		// Try to canonicalize trunc + compare-to-constant into a mask + cmp.
		// The trunc masks high bits while the compare may effectively mask low bits.
		Value x = null;
		APInt c = default;
		if ((!Match(op0, m_OneUse(m_Trunc(m_Value(ref x))))) || !Match(op1, m_APInt(ref c)))
			return null;

		// This matches patterns corresponding to tests of the signbit as well as:
		// (trunc X) pred C2 --> (X & Mask) == C
		if (let res = CmpInstAnalysis.DecomposeBitTestICmp(op0, op1, pred, true, true))
		{
			let and = mBuilder.CreateAnd(res.mX, res.mMask);
			let c = ConstantInt.Get(res.mX.mType, res.mC);
			return CmpInst.Create(res.mPred, and, c);
		}

		int srcBits = x.mType.ScalarSizeInBits;
		if (let ii = AsIntrinsicInst(x))
		{
			if ((ii.IntrinsicID == .Cttz) || (ii.IntrinsicID == .Ctlz))
			{
				int maxRet = srcBits;
				// If the "is_zero_poison" argument is set, then we know at least
				// one bit is set in the input, so the result is always at least one
				// less than the full bitwidth of that input.
				if (Match(ii.GetOperand(1), m_One()))
					maxRet--;

				// Make sure the destination is wide enough to hold the largest output of
				// the intrinsic.
				if ((MathExtras.Log2((uint64)(maxRet)) + 1) <= op0.mType.ScalarSizeInBits)
				{
					if (let inst = FoldICmpIntrinsicWithConstant(iCmp, ii, c.ZExt(srcBits)))
						return inst;
				}
			}
		}

		return null;
	}

	public Instruction FoldICmpWithZextOrSext(CmpInst iCmp)
	{
		let castOp0 = (Instruction)iCmp.GetOperand(0);
		Value x = null;
		if (!Match(castOp0, m_ZExtOrSExt(m_Value(ref x))))
			return null;

		bool isSignedExt = castOp0.mOpcode == .SExt;
		bool isSignedCmp = iCmp.mPredicate.IsSigned;

		// icmp Pred (ext X), (ext Y)
		Value y = null;
		if (Match(iCmp.GetOperand(1), m_ZExtOrSExt(m_Value(ref y))))
		{
			bool isZext0 = IsZExtInst(iCmp.GetOperand(0));
			bool isZext1 = IsZExtInst(iCmp.GetOperand(1));

			if (isZext0 != isZext1)
			{
				// If X and Y and both i1
				// (icmp eq/ne (zext X) (sext Y))
				//      eq -> (icmp eq (or X, Y), 0)
				//      ne -> (icmp ne (or X, Y), 0)
				if (iCmp.mPredicate.IsEquality && x.mType.IsIntOrIntVectorOf(1) && y.mType.IsIntOrIntVectorOf(1))
					return CmpInst.Create(iCmp.mPredicate, mBuilder.CreateOr(x, y), Constant.NullValue(x.mType));

				// If we have mismatched casts and zext has the nneg flag, we can
				//  treat the "zext nneg" as "sext". Otherwise, we cannot fold and quit.
				let nonNegInst0 = AsPossiblyNonNegInst(iCmp.GetOperand(0));
				let nonNegInst1 = AsPossiblyNonNegInst(iCmp.GetOperand(1));

				bool isNonNeg0 = (nonNegInst0 != null) && nonNegInst0.HasNonNeg;
				bool isNonNeg1 = (nonNegInst1 != null) && nonNegInst1.HasNonNeg;

				if ((isZext0 && isNonNeg0) || (isZext1 && isNonNeg1))
					isSignedExt = true;
				else
					return null;
			}

			// Not an extension from the same type?
			let xTy = x.mType;
			let yTy = y.mType;
			if (xTy != yTy)
			{
				// One of the casts must have one use because we are creating a new cast.
				if ((!iCmp.GetOperand(0).HasOneUse) && (!iCmp.GetOperand(1).HasOneUse))
					return null;
				// Extend the narrower operand to the type of the wider operand.
				Opcode castOpcode = isSignedExt ? Opcode.SExt : Opcode.ZExt;
				if (xTy.ScalarSizeInBits < yTy.ScalarSizeInBits)
					x = mBuilder.CreateCast(castOpcode, x, yTy);
				else if (yTy.ScalarSizeInBits < xTy.ScalarSizeInBits)
					y = mBuilder.CreateCast(castOpcode, y, xTy);
				else
					return null;
			}

			// (zext X) == (zext Y) --> X == Y
			// (sext X) == (sext Y) --> X == Y
			if (iCmp.mPredicate.IsEquality)
				return CmpInst.Create(iCmp.mPredicate, x, y);

			// A signed comparison of sign extended values simplifies into a
			// signed comparison.
			if (isSignedCmp && isSignedExt)
				return CmpInst.Create(iCmp.mPredicate, x, y);

			// The other three cases all fold into an unsigned comparison.
			return CmpInst.Create(iCmp.mPredicate.Unsigned, x, y);
		}

		// Below here, we are only folding a compare with constant.
		let c = iCmp.GetOperand(1) as Constant;
		if (c == null)
			return null;

		// If a lossless truncate is possible...
		let srcTy = castOp0.GetOperand(0).mType;
		let res = ConstantFolding.GetLosslessInvCast(c, srcTy, castOp0.mOpcode, mLayout);
		if (res != null)
		{
			if (iCmp.mPredicate.IsEquality)
				return CmpInst.Create(iCmp.mPredicate, x, res);

			// A signed comparison of sign extended values simplifies into a
			// signed comparison.
			if (isSignedExt && isSignedCmp)
				return CmpInst.Create(iCmp.mPredicate, x, res);

			// The other three cases all fold into an unsigned comparison.
			return CmpInst.Create(iCmp.mPredicate.Unsigned, x, res);
		}

		// The re-extended constant changed, partly changed (in the case of a vector),
		// or could not be determined to be equal (in the case of a constant
		// expression), so the constant cannot be represented in the shorter type.
		// All the cases that fold to true or false will have already been handled
		// by simplifyICmpInst, so only deal with the tricky case.
		if (isSignedCmp || !isSignedExt || (!(c is ConstantInt)))
			return null;

		// Is source op positive?
		// icmp ult (sext X), C --> icmp sgt X, -1
		if (iCmp.mPredicate == .IULT)
			return CmpInst.Create(.ISGT, x, Constant.AllOnesValue(srcTy));

		// Is source op negative?
		// icmp ugt (sext X), C --> icmp slt X, 0
		return CmpInst.Create(.ISLT, x, Constant.NullValue(srcTy));
	}

	/// Handle icmp (cast x), (cast or constant).
	public Instruction FoldICmpWithCastOp(CmpInst iCmp)
	{
		// If any operand of ICmp is a inttoptr roundtrip cast then remove it as
		// icmp compares only pointer's value.
		// icmp (inttoptr (ptrtoint p1)), p2 --> icmp p1, p2.
		let simplifiedOp0 = SimplifyIntToPtrRoundTripCast(iCmp.GetOperand(0));
		let simplifiedOp1 = SimplifyIntToPtrRoundTripCast(iCmp.GetOperand(1));
		if ((simplifiedOp0 != null) || (simplifiedOp1 != null))
			return CmpInst.Create(iCmp.mPredicate, (simplifiedOp0 != null) ? simplifiedOp0 : iCmp.GetOperand(0), (simplifiedOp1 != null) ?
				simplifiedOp1 : iCmp.GetOperand(1));

		let castOp0 = AsCastInst(iCmp.GetOperand(0));
		if (castOp0 == null)
			return null;
		if ((!(iCmp.GetOperand(1) is Constant)) && !IsCastInst(iCmp.GetOperand(1)))
			return null;

		let op0Src = castOp0.GetOperand(0);
		let srcTy = castOp0.GetOperand(0).mType;
		let destTy = castOp0.mType;

		// Turn icmp (ptrtoint x), (ptrtoint/c) into a compare of the input if the
		// integer type is the same size as the pointer type.
		bool CompatibleSizes(IRType ptrType, IRType intType)
		{
			var ptrTy = ptrType, intTy = intType;
			if (ptrTy.IsVector)
			{
				ptrTy = ptrTy.ElementType;
				intTy = intTy.ElementType;
			}
			return mLayout.PointerBits(ptrTy.AddressSpace) == intTy.BitWidth;
		}
		if ((castOp0.mOpcode == .PtrToInt) && CompatibleSizes(srcTy, destTy))
		{
			Value newOp1 = null;
			if (let ptrToIntOp1 = AsPtrToIntOperator(iCmp.GetOperand(1)))
			{
				let ptrSrc = ptrToIntOp1.GetOperand(0);
				if (ptrSrc.mType == op0Src.mType)
					newOp1 = ptrToIntOp1.GetOperand(0);
			}
			else if (let rhsc = iCmp.GetOperand(1) as Constant)
				newOp1 = ConstantExpr.IntToPtr(rhsc, srcTy);

			if (newOp1 != null)
				return CmpInst.Create(iCmp.mPredicate, op0Src, newOp1);
		}

		// Do the same in the other direction for icmp (inttoptr x), (inttoptr/c).
		if ((castOp0.mOpcode == .IntToPtr) && CompatibleSizes(destTy, srcTy))
		{
			Value newOp1 = null;
			if (let intToPtrOp1 = AsIntToPtrInst(iCmp.GetOperand(1)))
			{
				let intSrc = intToPtrOp1.GetOperand(0);
				if (intSrc.mType == op0Src.mType)
					newOp1 = intToPtrOp1.GetOperand(0);
			}
			else if (let rhsc = iCmp.GetOperand(1) as Constant)
				newOp1 = ConstantFolding.ConstantFoldConstant(ConstantExpr.PtrToInt(rhsc, srcTy), mLayout);

			if (newOp1 != null)
				return CmpInst.Create(iCmp.mPredicate, op0Src, newOp1);
		}

		if (let r = FoldICmpWithTrunc(iCmp))
			return r;

		return FoldICmpWithZextOrSext(iCmp);
	}

	public OverflowResult ComputeOverflow(Opcode binaryOp, bool isSigned, Value lhs, Value rhs, Instruction cxtI)
	{
		switch (binaryOp)
		{
		case .Add:
			if (isSigned)
				return ComputeOverflowForSignedAdd(lhs, rhs, cxtI);
			else
				return ComputeOverflowForUnsignedAdd(lhs, rhs, cxtI);
		case .Sub:
			if (isSigned)
				return ComputeOverflowForSignedSub(lhs, rhs, cxtI);
			else
				return ComputeOverflowForUnsignedSub(lhs, rhs, cxtI);
		case .Mul:
			if (isSigned)
				return ComputeOverflowForSignedMul(lhs, rhs, cxtI);
			else
				return ComputeOverflowForUnsignedMul(lhs, rhs, cxtI);
		default:
			Runtime.FatalError("Unsupported binary op");
		}
	}

	/// Try to optimize a sequence of instructions checking if an operation
	/// on LHS and RHS overflows.
	///
	/// If this overflow check is done via one of the overflow check intrinsics,
	/// then CtxI has to be the call instruction calling that intrinsic.  If this
	/// overflow check is done by arithmetic followed by a compare, then CtxI has
	/// to be the arithmetic instruction.
	///
	/// If a simplification is possible, stores the simplified result of the
	/// operation in OperationResult and result of the overflow check in
	/// OverflowResult, and return true.  If no simplification is possible,
	/// returns false.
	public bool OptimizeOverflowCheck(Opcode binaryOp, bool isSigned, Value lhs, Value rhs, Instruction origI, ref Value result,
		ref Constant overflow)
	{
		var lhs;
		var rhs;
		if (origI.IsCommutative && (lhs is Constant) && (!(rhs is Constant)))
			Swap!(lhs, rhs);

		// If the overflow check was an add followed by a compare, the insertion point
		// may be pointing to the compare.  We want to insert the new instructions
		// before the add in case there are uses of the add between the add and the
		// compare.
		mBuilder.SetInsertPoint(origI);

		var overflowTy = lhs.Context.Int1Type;
		if (let lhsTy = lhs.mType.AsVector)
			overflowTy = IRType.Vector(overflowTy, lhsTy.ElementCount);

		if (IsNeutralValue(binaryOp, rhs, isSigned))
		{
			result = lhs;
			overflow = ConstantInt.False(overflowTy);
			return true;
		}

		switch (ComputeOverflow(binaryOp, isSigned, lhs, rhs, origI))
		{
		case .MayOverflow:
			return false;
		case .AlwaysOverflowsLow, .AlwaysOverflowsHigh:
			result = mBuilder.CreateBinOp(binaryOp, lhs, rhs);
			result.TakeName(origI);
			overflow = ConstantInt.True(overflowTy);
			return true;
		case .NeverOverflows:
			result = mBuilder.CreateBinOp(binaryOp, lhs, rhs);
			result.TakeName(origI);
			overflow = ConstantInt.False(overflowTy);
			if (let inst = result as Instruction)
			{
				if (isSigned)
					inst.SetHasNoSignedWrap();
				else
					inst.SetHasNoUnsignedWrap();
			}
			return true;
		default:
		}

		Runtime.FatalError("Unexpected overflow result");
	}

	/// Check that one use is in the same block as the definition and all
	/// other uses are in blocks dominated by a given block.
	///
	/// aram DI Definition
	/// aram UI Use
	/// aram DB Block that must dominate all uses of DI outside
	///           the parent block
	/// true when UI is the only use of DI in the parent block
	/// and all other uses of DI are in blocks dominated by DB.
	///
	public bool DominatesAllUses(Instruction di, Instruction ui, BasicBlock db)
	{
		// Ignore incomplete definitions.
		if (di.mParent == null)
			return false;
		// DI and UI must be in the same block.
		if (di.mParent != ui.mParent)
			return false;
		// Protect from self-referencing blocks.
		if (di.mParent == db)
			return false;
		for (let u in di.Users)
		{
			let usr = (Instruction)u;
			if ((usr != ui) && !mTree.Dominates(db, usr.mParent))
				return false;
		}
		return true;
	}

	/// True when a select result is replaced by one of its operands
	/// in select-icmp sequence. This will eventually result in the elimination
	/// of the select.
	///
	/// aram SI    Select instruction
	/// aram Icmp  Compare instruction
	/// aram SIOpd Operand that replaces the select
	///
	/// Notes:
	/// - The replacement is global and requires dominator information
	/// - The caller is responsible for the actual replacement
	///
	/// Example:
	///
	/// entry:
	///  %4 = select i1 %3, %C* %0, %C* null
	///  %5 = icmp eq %C* %4, null
	///  br i1 %5, label %9, label %7
	///  ...
	///  ; <label>:7                                       ; preds = %entry
	///  %8 = getelementptr inbounds %C* %4, i64 0, i32 0
	///  ...
	///
	/// can be transformed to
	///
	///  %5 = icmp eq %C* %0, null
	///  %6 = select i1 %3, i1 %5, i1 true
	///  br i1 %6, label %9, label %7
	///  ...
	///  ; <label>:7                                       ; preds = %entry
	///  %8 = getelementptr inbounds %C* %0, i64 0, i32 0  // replace by %0!
	///
	/// Similar when the first operand of the select is a constant or/and
	/// the compare is for not equal rather than equal.
	///
	/// NOTE: The function is only called when the select and compare constants
	/// are equal, the optimization can work only for EQ predicates. This is not a
	/// major restriction since a NE compare should be 'normalized' to an equal
	/// compare, which usually happens in the combiner and test case
	/// select-cmp-br.ll checks for it.
	public bool ReplacedSelectWithOperand(Instruction si, CmpInst icmp, int siOpd)
	{
		if (IsChainSelectCmpBranch(si) && (icmp.mPredicate == .IEQ))
		{
			let succ = si.mParent.Terminator.GetSuccessor(1);
			// The check for the single predecessor is not the best that can be
			// done. But it protects efficiently against cases like when SI's
			// home block has two successors, Succ and Succ1, and Succ1 predecessor
			// of Succ. Then SI can't be replaced by SIOpd because the use that gets
			// replaced can be reached on either path. So the uniqueness check
			// guarantees that the path all uses of SI (outside SI's parent) are on
			// is disjoint from all other paths out of SI. But that information
			// is more expensive to compute, and the trade-off here is in favor
			// of compile-time. It should also be noticed that we check for a single
			// predecessor and not only uniqueness. This to handle the situation when
			// Succ and Succ1 points to the same basic block.
			if ((succ.SinglePredecessor != null) && DominatesAllUses(si, icmp, succ))
			{
				let block = si.mParent;
				Local.ReplaceUsesWithIf(si, si.GetOperand(siOpd), scope (use) => !(use.mUser is Instruction) || (((Instruction)use.mUser).mParent != block));
				return true;
			}
		}
		return false;
	}

	/// Try to fold the comparison based on range information we can get by checking
	/// whether bits are known to be zero or one in the inputs.
	public Instruction FoldICmpUsingKnownBits(CmpInst inst)
	{
		var inst;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		let ty = op0.mType;
		CmpPredicate pred = inst.mPredicate;

		// Get scalar or pointer size.
		int bitWidth = ty.IsIntOrIntVector ? ty.ScalarSizeInBits : mLayout.PointerBits(ty.ScalarType.AddressSpace);

		if (bitWidth == 0)
			return null;

		var op0Known = KnownBits(bitWidth);
		var op1Known = KnownBits(bitWidth);

		{
			// Don't use dominating conditions when folding icmp using known bits. This
			// may convert signed into unsigned predicates in ways that other passes
			// (especially IndVarSimplify) may not be able to reliably undo.
			let q = mSQ.WithoutDomCondCache.GetWithInstruction(inst);
			if (SimplifyDemandedBits(inst, 0, GetDemandedBitsLHSMask(inst, bitWidth), ref op0Known, q))
				return inst;

			if (SimplifyDemandedBits(inst, 1, APInt.AllOnes(bitWidth), ref op1Known, q))
				return inst;
		}

		if ((!(op0 is Constant)) && op0Known.IsConstant)
			return CmpInst.Create(pred, Constant.IntegerValue(ty, op0Known.Constant), op1);
		if ((!(op1 is Constant)) && op1Known.IsConstant)
			return CmpInst.Create(pred, op0, Constant.IntegerValue(ty, op1Known.Constant));

		if (let res = CompareKnownBits(op0Known, op1Known, pred))
			return ReplaceInstUsesWith(inst, ConstantInt.Bool(inst.mType, res));

		// Given the known and unknown bits, compute a range that the LHS could be
		// in.  Compute the Min, Max and RHS values based on the known bits. For the
		// EQ and NE we use unsigned values.
		var op0Min = APInt(bitWidth, 0);
		var op0Max = APInt(bitWidth, 0);
		var op1Min = APInt(bitWidth, 0);
		var op1Max = APInt(bitWidth, 0);
		if (inst.mPredicate.IsSigned)
		{
			op0Min = op0Known.SignedMinValue;
			op0Max = op0Known.SignedMaxValue;
			op1Min = op1Known.SignedMinValue;
			op1Max = op1Known.SignedMaxValue;
		}
		else
		{
			op0Min = op0Known.MinValue;
			op0Max = op0Known.MaxValue;
			op1Min = op1Known.MinValue;
			op1Max = op1Known.MaxValue;
		}

		// Don't break up a clamp pattern -- (min(max X, Y), Z) -- by replacing a
		// min/max canonical compare with some other compare. That could lead to
		// conflict with select canonicalization and infinite looping.
		// FIXME: This constraint may go away if min/max intrinsics are canonical.
		bool IsMinMaxCmp(Instruction cmp)
		{
			if (!cmp.HasOneUse)
				return false;
			Value a = null;
			Value b = null;
			SelectPatternFlavor spf = ValueTracking.MatchSelectPattern(cmp.UserBack, ref a, ref b).mFlavor;
			if (!SelectPatternResult.IsMinOrMax(spf))
				return false;
			return Match(op0, m_MaxOrMin(m_Value(), m_Value())) || Match(op1, m_MaxOrMin(m_Value(), m_Value()));
		}
		if (!IsMinMaxCmp(inst))
		{
			switch (pred)
			{
			case .IULT:
				if (op1Min == op0Max)
				{
					// A <u B -> A != B if max(A) == min(B)
					return CmpInst.Create(.INE, op0, op1);
				}
				APInt cmpC = default;
				if (Match(op1, m_APInt(ref cmpC)))
				{
					// A <u C -> A == C-1 if min(A)+1 == C
					if (cmpC == (op0Min + APInt(op0Min.Width, 1)))
						return CmpInst.Create(.IEQ, op0, ConstantInt.Get(op1.mType, cmpC - APInt(cmpC.Width, 1)));
					// X <u C --> X == 0, if the number of zero bits in the bottom of X
					// exceeds the log2 of C.
					if (op0Known.CountMinTrailingZeros >= cmpC.CeilLogBase2())
						return CmpInst.Create(.IEQ, op0, Constant.NullValue(op1.mType));
				}
			case .IUGT:
				if (op1Max == op0Min)
				{
					// A >u B -> A != B if min(A) == max(B)
					return CmpInst.Create(.INE, op0, op1);
				}
				APInt cmpC = default;
				if (Match(op1, m_APInt(ref cmpC)))
				{
					// A >u C -> A == C+1 if max(a)-1 == C
					if (cmpC == (op0Max - APInt(op0Max.Width, 1)))
						return CmpInst.Create(.IEQ, op0, ConstantInt.Get(op1.mType, cmpC + APInt(cmpC.Width, 1)));
					// X >u C --> X != 0, if the number of zero bits in the bottom of X
					// exceeds the log2 of C.
					if (op0Known.CountMinTrailingZeros >= cmpC.ActiveBits)
						return CmpInst.Create(.INE, op0, Constant.NullValue(op1.mType));
				}
			case .ISLT:
				if (op1Min == op0Max)
				{
					// A <s B -> A != B if max(A) == min(B)
					return CmpInst.Create(.INE, op0, op1);
				}
				APInt cmpC = default;
				if (Match(op1, m_APInt(ref cmpC)))
				{
					if (cmpC == (op0Min + APInt(op0Min.Width, 1)))
					{
						// A <s C -> A == C-1 if min(A)+1 == C
						return CmpInst.Create(.IEQ, op0, ConstantInt.Get(op1.mType, cmpC - APInt(cmpC.Width, 1)));
					}
				}
			case .ISGT:
				if (op1Max == op0Min)
				{
					// A >s B -> A != B if min(A) == max(B)
					return CmpInst.Create(.INE, op0, op1);
				}
				APInt cmpC = default;
				if (Match(op1, m_APInt(ref cmpC)))
				{
					if (cmpC == (op0Max - APInt(op0Max.Width, 1)))
					{
						// A >s C -> A == C+1 if max(A)-1 == C
						return CmpInst.Create(.IEQ, op0, ConstantInt.Get(op1.mType, cmpC + APInt(cmpC.Width, 1)));
					}
				}
			default:
				break;
			}
		}

		// Based on the range information we know about the LHS, see if we can
		// simplify this comparison.  For example, (x&4) < 8 is always true.
		switch (pred)
		{
		case .IEQ, .INE:
			// If all bits are known zero except for one, then we know at most one bit
			// is set. If the comparison is against zero, then this is a check to see if
			// *that* bit is set.
			let op0KnownZeroInverted = ~op0Known.mZero;
			if (op1Known.IsZero)
			{
				// If the LHS is an AND with the same constant, look through it.
				Value lhs = null;
				APInt lhsc = default;
				if ((!Match(op0, m_And(m_Value(ref lhs), m_APInt(ref lhsc)))) || (lhsc != op0KnownZeroInverted))
					lhs = op0;

				Value x = null;
				APInt c1 = default;
				if (Match(lhs, m_Shl(m_Power2(ref c1), m_Value(ref x))))
				{
					let xTy = x.mType;
					int log2C1 = c1.CountTrailingZeros();
					let c2 = op0KnownZeroInverted;
					let c2Pow2 = (c2 & (~(c1 - APInt(c1.Width, 1)))) + c1;
					if (c2Pow2.IsPowerOf2)
					{
						// iff (C1 is pow2) & ((C2 & ~(C1-1)) + C1) is pow2):
						// ((C1 << X) & C2) == 0 -> X >= (Log2(C2+C1) - Log2(C1))
						// ((C1 << X) & C2) != 0 -> X  < (Log2(C2+C1) - Log2(C1))
						int log2C2 = c2Pow2.CountTrailingZeros();
						let cmpC = ConstantInt.Get(xTy, (uint64)(log2C2 - log2C1));
						CmpPredicate newPred = (pred == .IEQ) ? CmpPredicate.IUGE : CmpPredicate.IULT;
						return CmpInst.Create(newPred, x, cmpC);
					}
				}
			}

			// Op0 eq C_Pow2 -> Op0 ne 0 if Op0 is known to be C_Pow2 or zero.
			if (op1Known.IsConstant && op1Known.Constant.IsPowerOf2 && ((op0Known & op1Known) == op0Known))
				return CmpInst.Create(pred.Inverse, op0, Constant.NullValue(op1.mType));
		case .ISGE:
			if (op1Min == op0Max)
			{
				// A >=s B -> A == B if max(A) == min(B)
				return CmpInst.Create(.IEQ, op0, op1);
			}
		case .ISLE:
			if (op1Max == op0Min)
			{
				// A <=s B -> A == B if min(A) == max(B)
				return CmpInst.Create(.IEQ, op0, op1);
			}
		case .IUGE:
			if (op1Min == op0Max)
			{
				// A >=u B -> A == B if max(A) == min(B)
				return CmpInst.Create(.IEQ, op0, op1);
			}
		case .IULE:
			if (op1Max == op0Min)
			{
				// A <=u B -> A == B if min(A) == max(B)
				return CmpInst.Create(.IEQ, op0, op1);
			}
		default:
			break;
		}

		// Turn a signed comparison into an unsigned one if both operands are known to
		// have the same sign. Set samesign if possible (except for equality
		// predicates).
		if ((inst.mPredicate.IsSigned || (inst.mPredicate.IsUnsigned && !inst.HasSameSign)) &&
			((op0Known.mZero.IsNegative && op1Known.mZero.IsNegative) || (op0Known.mOne.IsNegative && op1Known.mOne.IsNegative)))
		{
			inst.mPredicate = inst.mPredicate.Unsigned;
			inst.SetSameSign();
			return inst;
		}

		return null;
	}

	/// If one operand of an icmp is effectively a bool (value range of {0,1}),
	/// then try to reduce patterns based on that limit.
	public Instruction FoldICmpUsingBoolRange(CmpInst inst)
	{
		Value x = null;
		Value y = null;
		SameSignPredicate pred = .();

		// X must be 0 and bool must be true for "ULT":
		// X <u (zext i1 Y) --> (X == 0) & Y
		if (Match(inst, m_c_ICmp(ref pred, m_Value(ref x), m_OneUse(m_ZExt(m_Value(ref y))))) && y.mType.IsIntOrIntVectorOf(1) &&
			(pred == CmpPredicate.IULT))
			return Instruction.CreateAnd(mBuilder.CreateIsNull(x), y);

		// X must be 0 or bool must be true for "ULE":
		// X <=u (sext i1 Y) --> (X == 0) | Y
		if (Match(inst, m_c_ICmp(ref pred, m_Value(ref x), m_OneUse(m_SExt(m_Value(ref y))))) && y.mType.IsIntOrIntVectorOf(1) &&
			(pred == CmpPredicate.IULE))
			return Instruction.CreateOr(mBuilder.CreateIsNull(x), y);

		// icmp eq/ne X, (zext/sext (icmp eq/ne X, C))
		SameSignPredicate pred1 = .();
		SameSignPredicate pred2 = .();
		APInt c = default;
		Instruction extI = null;
		if (Match(inst, m_c_ICmp(ref pred1, m_Value(ref x),
			m_CombineAnd(m_Instruction(ref extI), m_ZExtOrSExt(m_ICmp(ref pred2, m_Deferred(ref x), m_APInt(ref c)))))) && pred1.IsEquality &&
			pred2.IsEquality)
		{
			bool isSExt = extI.mOpcode == .SExt;
			bool hasOneUse = extI.HasOneUse && extI.GetOperand(0).HasOneUse;
			Instruction CreateRangeCheck()
			{
				let cmpV1 = mBuilder.CreateICmp(pred1, x, Constant.NullValue(x.mType));
				let cmpV2 = mBuilder.CreateICmp(pred1, x, ConstantInt.GetSigned(x.mType, isSExt ? -1 : 1));
				return Instruction.CreateBinary((pred1 == CmpPredicate.IEQ) ? Opcode.Or : Opcode.And, cmpV1, cmpV2);
			}
			if (c.IsZero)
			{
				if (pred2 == CmpPredicate.IEQ)
				{
					// icmp eq X, (zext/sext (icmp eq X, 0)) --> false
					// icmp ne X, (zext/sext (icmp eq X, 0)) --> true
					return ReplaceInstUsesWith(inst, ConstantInt.Bool(inst.mType, pred1 == CmpPredicate.INE));
				}
				else if (!isSExt || hasOneUse)
				{
					// icmp eq X, (zext (icmp ne X, 0)) --> X == 0 || X == 1
					// icmp ne X, (zext (icmp ne X, 0)) --> X != 0 && X != 1
					// icmp eq X, (sext (icmp ne X, 0)) --> X == 0 || X == -1
					// icmp ne X, (sext (icmp ne X, 0)) --> X != 0 && X != -1
					return CreateRangeCheck();
				}
			}
			else if (isSExt ? c.IsAllOnes : c.IsOne)
			{
				if (pred2 == CmpPredicate.INE)
				{
					// icmp eq X, (zext (icmp ne X, 1)) --> false
					// icmp ne X, (zext (icmp ne X, 1)) --> true
					// icmp eq X, (sext (icmp ne X, -1)) --> false
					// icmp ne X, (sext (icmp ne X, -1)) --> true
					return ReplaceInstUsesWith(inst, ConstantInt.Bool(inst.mType, pred1 == CmpPredicate.INE));
				}
				else if (!isSExt || hasOneUse)
				{
					// icmp eq X, (zext (icmp eq X, 1)) --> X == 0 || X == 1
					// icmp ne X, (zext (icmp eq X, 1)) --> X != 0 && X != 1
					// icmp eq X, (sext (icmp eq X, -1)) --> X == 0 || X == -1
					// icmp ne X, (sext (icmp eq X, -1)) --> X != 0 && X == -1
					return CreateRangeCheck();
				}
			}
			else
			{
				// when C != 0 && C != 1:
				//   icmp eq X, (zext (icmp eq X, C)) --> icmp eq X, 0
				//   icmp eq X, (zext (icmp ne X, C)) --> icmp eq X, 1
				//   icmp ne X, (zext (icmp eq X, C)) --> icmp ne X, 0
				//   icmp ne X, (zext (icmp ne X, C)) --> icmp ne X, 1
				// when C != 0 && C != -1:
				//   icmp eq X, (sext (icmp eq X, C)) --> icmp eq X, 0
				//   icmp eq X, (sext (icmp ne X, C)) --> icmp eq X, -1
				//   icmp ne X, (sext (icmp eq X, C)) --> icmp ne X, 0
				//   icmp ne X, (sext (icmp ne X, C)) --> icmp ne X, -1
				return CmpInst.Create(pred1, x, ConstantInt.GetSigned(x.mType, (pred2 == CmpPredicate.INE) ? (isSExt ? -1 : 1) : 0));
			}
		}

		return null;
	}

	/// If we have a comparison with a non-canonical predicate, if we can update
	/// all the users, invert the predicate and adjust all the users.
	public CmpInst CanonicalizeICmpPredicate(CmpInst inst)
	{
		var inst;
		// Is the predicate already canonical?
		CmpPredicate pred = inst.mPredicate;
		if (InstCombiner.IsCanonicalPredicate(SameSignPredicate(pred)))
			return null;

		// Can all users be adjusted to predicate inversion?
		if (!CanFreelyInvertAllUsersOf(inst, null))
			return null;

		// Ok, we can canonicalize comparison!
		// Let's first invert the comparison's predicate.
		inst.mPredicate = pred.Inverse;
		inst.SetName(scope $"{inst.Name}.not");

		// And, adapt users.
		FreelyInvertAllUsersOf(inst);

		return inst;
	}

	// This helper will be called with icmp operands in both orders.
	public Instruction FoldICmpCommutative(SameSignPredicate pred, Value op0, Value op1, CmpInst cxtI)
	{
		// Try to optimize 'icmp GEP, P' or 'icmp P, GEP'.
		if (let gep = AsGEPOperator(op0))
		{
			if (let ni = FoldGEPICmp(gep, op1, pred, cxtI))
				return ni;
		}

		if (let si = AsSelectInst(op0))
		{
			if (let ni = FoldSelectICmp(pred, si, op1, cxtI))
				return ni;
		}

		if (let minMax = AsMinMaxIntrinsic(op0))
		{
			if (let res = FoldICmpWithMinMax(cxtI, minMax, op1, pred))
				return res;

			if (let res = FoldICmpWithClamp(cxtI, op1, minMax))
				return res;
		}

		{
			Value x = null;
			APInt c = default;
			// icmp X+Cst, X
			if (Match(op0, m_Add(m_Value(ref x), m_APInt(ref c))) && (op1 == x))
				return FoldICmpAddOpConst(x, c, pred);
		}

		{
			// abs(X) >=  X --> true
			// abs(X) u<= X --> true
			// abs(X) <   X --> false
			// abs(X) u>  X --> false
			// abs(X) u>= X --> IsIntMinPosion ? `X > -1`: `X u<= INTMIN`
			// abs(X) <=  X --> IsIntMinPosion ? `X > -1`: `X u<= INTMIN`
			// abs(X) ==  X --> IsIntMinPosion ? `X > -1`: `X u<= INTMIN`
			// abs(X) u<  X --> IsIntMinPosion ? `X < 0` : `X >   INTMIN`
			// abs(X) >   X --> IsIntMinPosion ? `X < 0` : `X >   INTMIN`
			// abs(X) !=  X --> IsIntMinPosion ? `X < 0` : `X >   INTMIN`
			Value x = null;
			Constant c = null;
			if (Match(op0, m_Intrinsic(.Abs, m_Value(ref x), m_Constant(ref c))) && Match(op1, m_Specific(x)))
			{
				let nullValue = Constant.NullValue(x.mType);
				let allOnesValue = Constant.AllOnesValue(x.mType);
				let sMin = APInt.SignedMin(x.mType.ScalarSizeInBits);
				bool isIntMinPosion = c.IsAllOnesValue;
				switch (pred.mPredicate)
				{
				case .IULE, .ISGE:
					return ReplaceInstUsesWith(cxtI, ConstantInt.True(cxtI.mType));
				case .IUGT, .ISLT:
					return ReplaceInstUsesWith(cxtI, ConstantInt.False(cxtI.mType));
				case .IUGE, .ISLE, .IEQ:
					return ReplaceInstUsesWith(cxtI, isIntMinPosion ? mBuilder.CreateICmpSGT(x, allOnesValue) :
						mBuilder.CreateICmpULT(x, ConstantInt.Get(x.mType, sMin + APInt(sMin.Width, 1))));
				case .IULT, .ISGT, .INE:
					return ReplaceInstUsesWith(cxtI, isIntMinPosion ? mBuilder.CreateICmpSLT(x, nullValue) :
						mBuilder.CreateICmpUGT(x, ConstantInt.Get(x.mType, sMin)));
				default:
					Runtime.FatalError("Invalid predicate!");
				}
			}
		}

		let q = mSQ.GetWithInstruction(cxtI);
		if (let v = FoldICmpWithLowBitMaskedVal(pred, op0, op1, q, this))
			return ReplaceInstUsesWith(cxtI, v);

		// Folding (X / Y) pred X => X swap(pred) 0 for constant Y other than 0 or 1
		bool CheckUGT1(APInt divisor)
		{
			return divisor.UGt(1);
		}
		{
			if (Match(op0, m_UDiv(m_Specific(op1), m_CheckedInt(scope => CheckUGT1))))
				return CmpInst.Create(pred.Swapped, op1, Constant.NullValue(op1.mType));

			if (!pred.IsUnsigned && Match(op0, m_SDiv(m_Specific(op1), m_CheckedInt(scope => CheckUGT1))))
				return CmpInst.Create(pred.Swapped, op1, Constant.NullValue(op1.mType));
		}

		// Another case of this fold is (X >> Y) pred X => X swap(pred) 0 if Y != 0
		bool CheckNE0(APInt shift)
		{
			return !shift.IsZero;
		}
		{
			if (Match(op0, m_LShr(m_Specific(op1), m_CheckedInt(scope => CheckNE0))))
				return CmpInst.Create(pred.Swapped, op1, Constant.NullValue(op1.mType));

			if (((pred == CmpPredicate.ISLT) || (pred == CmpPredicate.ISGE)) && Match(op0, m_AShr(m_Specific(op1), m_CheckedInt(scope => CheckNE0))))
				return CmpInst.Create(pred.Swapped, op1, Constant.NullValue(op1.mType));
		}

		return null;
	}

	public Instruction VisitICmpInst(CmpInst inst)
	{
		bool changed = false;
		let q = mSQ.GetWithInstruction(inst);
		var op0 = inst.GetOperand(0);
		var op1 = inst.GetOperand(1);
		int op0Cplxity = GetComplexity(op0);
		int op1Cplxity = GetComplexity(op1);

		// Orders the operands of the compare so that they are listed from most
		// complex to least complex.  This puts constants before unary operators,
		// before binary operators.
		if (op0Cplxity < op1Cplxity)
		{
			inst.SwapOperands();
			Swap!(op0, op1);
			changed = true;
		}

		if (let v = InstructionSimplify.SimplifyICmpInst(inst.CmpPredicate, op0, op1, q))
			return ReplaceInstUsesWith(inst, v);

		// Comparing -val or val with non-zero is the same as just comparing val
		// ie, abs(val) != 0 -> val != 0
		if ((inst.mPredicate == .INE) && Match(op1, m_Zero()))
		{
			Value cond = null;
			Value selectTrue = null;
			Value selectFalse = null;
			if (Match(op0, m_Select(m_Value(ref cond), m_Value(ref selectTrue), m_Value(ref selectFalse))))
			{
				if (let v = Dyn_castNegVal(selectTrue))
				{
					if (v == selectFalse)
						return CmpInst.Create(inst.mPredicate, v, op1);
				}
				else if (let v = Dyn_castNegVal(selectFalse))
				{
					if (v == selectTrue)
						return CmpInst.Create(inst.mPredicate, v, op1);
				}
			}
		}

		if (let res = FoldICmpTruncWithTruncOrExt(inst, q))
			return res;

		if (op0.mType.IsIntOrIntVectorOf(1))
		{
			if (let res = CanonicalizeICmpBool(inst, mBuilder))
				return res;
		}

		if (let res = CanonicalizeCmpWithConstant(inst))
			return res;

		if (let res = CanonicalizeICmpPredicate(inst))
			return res;

		if (let res = FoldICmpWithConstant(inst))
			return res;

		if (let res = FoldICmpWithDominatingICmp(inst))
			return res;

		if (let res = FoldICmpUsingBoolRange(inst))
			return res;

		if (let res = FoldICmpUsingKnownBits(inst))
			return res;

		if (let res = FoldIsMultipleOfAPowerOfTwo(inst))
			return res;

		// Test if the ICmpInst instruction is used exclusively by a select as
		// part of a minimum or maximum operation. If so, refrain from doing
		// any other folding. This helps out other analyses which understand
		// non-obfuscated minimum and maximum idioms, such as ScalarEvolution
		// and CodeGen. And in this case, at least one of the comparison
		// operands has at least one user besides the compare (the select),
		// which would often largely negate the benefit of folding anyway.
		//
		// Do the same for the other patterns recognized by matchSelectPattern.
		if (inst.HasOneUse)
		{
			if (let si = AsSelectInst(inst.UserBack))
			{
				Value a = null;
				Value b = null;
				let spr = ValueTracking.MatchSelectPattern(si, ref a, ref b);
				if (spr.mFlavor != .Unknown)
					return null;
			}
		}

		// Do this after checking for min/max to prevent infinite looping.
		if (let res = FoldICmpWithZero(inst))
			return res;

		// FIXME: We only do this after checking for min/max to prevent infinite
		// looping caused by a reverse canonicalization of these patterns for min/max.
		// FIXME: The organization of folds is a mess. These would naturally go into
		// canonicalizeCmpWithConstant(), but we can't move all of the above folds
		// down here after the min/max restriction.
		CmpPredicate pred = inst.mPredicate;
		APInt c = default;
		if (Match(op1, m_APInt(ref c)))
		{
			// For i32: x >u 2147483647 -> x <s 0  -> true if sign bit set
			if ((pred == .IUGT) && c.IsSignedMax)
			{
				let zero = Constant.NullValue(op0.mType);
				return CmpInst.Create(.ISLT, op0, zero);
			}

			// For i32: x <u 2147483648 -> x >s -1  -> true if sign bit clear
			if ((pred == .IULT) && c.IsSignedMin)
			{
				let allOnes = Constant.AllOnesValue(op0.mType);
				return CmpInst.Create(.ISGT, op0, allOnes);
			}
		}

		// The folds in here may rely on wrapping flags and special constants, so
		// they can break up min/max idioms in some cases but not seemingly similar
		// patterns.
		// FIXME: It may be possible to enhance select folding to make this
		//        unnecessary. It may also be moot if we canonicalize to min/max
		//        intrinsics.
		if (let res = FoldICmpBinOp(inst, q))
			return res;

		if (let res = FoldICmpInstWithConstant(inst))
			return res;

		// Try to match comparison as a sign bit test. Intentionally do this after
		// foldICmpInstWithConstant() to potentially let other folds to happen first.
		if (let new_ = FoldSignBitTest(inst))
			return new_;

		if (let pn = op0 as PHINode)
		{
			if (let nv = FoldOpIntoPhi(inst, pn))
				return nv;
		}
		if (let pn = op1 as PHINode)
		{
			if (let nv = FoldOpIntoPhi(inst, pn))
				return nv;
		}

		if (let res = FoldICmpInstWithConstantNotInt(inst))
			return res;

		if (let res = FoldICmpCommutative(inst.CmpPredicate, op0, op1, inst))
			return res;
		if (let res = FoldICmpCommutative(inst.CmpPredicate.Swapped, op1, op0, inst))
			return res;

		if (inst.IsCommutative)
		{
			if (let pair = MatchSymmetricPair(inst.GetOperand(0), inst.GetOperand(1)))
			{
				ReplaceOperand(inst, 0, pair.0);
				ReplaceOperand(inst, 1, pair.1);
				return inst;
			}
		}

		{
			// In case of a comparison with two select instructions having the same
			// condition, check whether one of the resulting branches can be simplified.
			// If so, just compare the other branch and select the appropriate result.
			// For example:
			//   %tmp1 = select i1 %cmp, i32 %y, i32 %x
			//   %tmp2 = select i1 %cmp, i32 %z, i32 %x
			//   %cmp2 = icmp slt i32 %tmp2, %tmp1
			// The icmp will result false for the false value of selects and the result
			// will depend upon the comparison of true values of selects if %cmp is
			// true. Thus, transform this into:
			//   %cmp = icmp slt i32 %y, %z
			//   %sel = select i1 %cond, i1 %cmp, i1 false
			// This handles similar cases to transform.
			Value cond = null;
			Value a = null;
			Value b = null;
			Value c = null;
			Value d = null;
			if (Match(op0, m_Select(m_Value(ref cond), m_Value(ref a), m_Value(ref b))) &&
				Match(op1, m_Select(m_Specific(cond), m_Value(ref c), m_Value(ref d))) && (op0.HasOneUse || op1.HasOneUse))
			{
				// Check whether comparison of TrueValues can be simplified
				if (let res = InstructionSimplify.SimplifyICmpInst(SameSignPredicate(pred), a, c, mSQ))
				{
					let newICMP = mBuilder.CreateICmp(pred, b, d);
					return Instruction.CreateSelect(cond, res, newICMP);
				}
				// Check whether comparison of FalseValues can be simplified
				if (let res = InstructionSimplify.SimplifyICmpInst(SameSignPredicate(pred), b, d, mSQ))
				{
					let newICMP = mBuilder.CreateICmp(pred, a, c);
					return Instruction.CreateSelect(cond, newICMP, res);
				}
			}
		}

		{
			// icmp slt (sub nsw x, y), (add nsw x, y)  -->  icmp sgt y, 0
			// icmp ult (sub nuw x, y), (add nuw x, y)  -->  icmp ugt y, 0
			// icmp eq (sub nsw/nuw x, y), (add nsw/nuw x, y)   -->  icmp eq y, 0
			Value a = null;
			Value b = null;
			SameSignPredicate cmpPred = .();
			if (Match(inst, m_c_ICmp(ref cmpPred, m_Sub(m_Value(ref a), m_Value(ref b)), m_c_Add(m_Deferred(ref a), m_Deferred(ref b)))))
			{
				let i0 = (User)op0;
				let i1 = (User)op1;
				bool i0NUW = i0.HasNoUnsignedWrap;
				bool i1NUW = i1.HasNoUnsignedWrap;
				bool i0NSW = i0.HasNoSignedWrap;
				bool i1NSW = i1.HasNoSignedWrap;
				if ((pred.IsUnsigned && i0NUW && i1NUW) || (pred.IsSigned && i0NSW && i1NSW) ||
					(pred.IsEquality && ((i0NUW || i0NSW) && (i1NUW || i1NSW))))
					return CmpInst.Create(cmpPred.Swapped, b, ConstantInt.Get(op0.mType, 0));
			}
		}

		// Try to optimize equality comparisons against alloca-based pointers.
		if (op0.mType.IsPointer && inst.mPredicate.IsEquality)
		{
			if (let alloca = GetUnderlyingObject(op0) as AllocaInst)
			{
				if (FoldAllocaCmp(alloca))
					return null;
			}
			if (let alloca = GetUnderlyingObject(op1) as AllocaInst)
			{
				if (FoldAllocaCmp(alloca))
					return null;
			}
		}

		if (let res = FoldICmpBitCast(inst))
			return res;

		// TODO: Hoist this above the min/max bailout.
		if (let r = FoldICmpWithCastOp(inst))
			return r;

		{
			Value x = null;
			Value y = null;
			// Transform (X & ~Y) == 0 --> (X & Y) != 0
			// and       (X & ~Y) != 0 --> (X & Y) == 0
			// if A is a power of 2.
			if (Match(op0, m_And(m_Value(ref x), m_Not(m_Value(ref y)))) && Match(op1, m_Zero()) && IsKnownToBeAPowerOfTwo(x, false, inst) &&
				inst.mPredicate.IsEquality)
				return CmpInst.Create(inst.mPredicate.Inverse, mBuilder.CreateAnd(x, y), op1);

			// Op0 pred Op1 -> ~Op1 pred ~Op0, if this allows us to drop an instruction.
			if (op0.mType.IsIntOrIntVector)
			{
				bool consumesOp0 = false;
				bool consumesOp1 = false;
				if (IsFreeToInvert(op0, op0.HasOneUse, ref consumesOp0) && IsFreeToInvert(op1, op1.HasOneUse, ref consumesOp1) &&
					(consumesOp0 || consumesOp1))
				{
					let invOp0 = GetFreelyInverted(op0, op0.HasOneUse, mBuilder);
					let invOp1 = GetFreelyInverted(op1, op1.HasOneUse, mBuilder);
					return CmpInst.Create(inst.mPredicate.Swapped, invOp0, invOp1);
				}
			}

			Instruction addI = null;
			if (Match(inst, m_UAddWithOverflow(m_Value(ref x), m_Value(ref y), m_Instruction(ref addI))) && x.mType.IsInteger)
			{
				Value result = null;
				Constant overflow = null;
				// m_UAddWithOverflow can match patterns that do not include  an explicit
				// "add" instruction, so check the opcode of the matched op.
				if ((addI.mOpcode == .Add) && OptimizeOverflowCheck(.Add, false, x, y, addI, ref result, ref overflow))
				{
					ReplaceInstUsesWith(addI, result);
					EraseInstFromFunction(addI);
					return ReplaceInstUsesWith(inst, overflow);
				}
			}

			// (zext X) * (zext Y)  --> llvm.umul.with.overflow.
			if (Match(op0, m_NUWMul(m_ZExt(m_Value(ref x)), m_ZExt(m_Value(ref y)))) && Match(op1, m_APInt(ref c)))
			{
				if (let r = ProcessUMulZExtIdiom(inst, op0, c, this))
					return r;
			}

			// Signbit test folds
			// Fold (X u>> BitWidth - 1 Pred ZExt(i1))  -->  X s< 0 Pred i1
			// Fold (X s>> BitWidth - 1 Pred SExt(i1))  -->  X s< 0 Pred i1
			Instruction extI = null;
			if ((inst.mPredicate.IsUnsigned || inst.mPredicate.IsEquality) &&
				Match(op1, m_CombineAnd(m_Instruction(ref extI), m_ZExtOrSExt(m_Value(ref y)))) && (y.mType.ScalarSizeInBits == 1) &&
				(op0.HasOneUse || op1.HasOneUse))
			{
				int opWidth = op0.mType.ScalarSizeInBits;
				Instruction shiftI = null;
				if (Match(op0, m_CombineAnd(m_Instruction(ref shiftI), m_Shr(m_Value(ref x), m_SpecificIntAllowPoison((uint64)(opWidth - 1))))))
				{
					Opcode extOpc = extI.mOpcode;
					Opcode shiftOpc = shiftI.mOpcode;
					if (((extOpc == .ZExt) && (shiftOpc == .LShr)) || ((extOpc == .SExt) && (shiftOpc == .AShr)))
					{
						let sltZero = mBuilder.CreateICmpSLT(x, Constant.NullValue(x.mType));
						let cmp = mBuilder.CreateICmp(pred, sltZero, y, inst.Name);
						return ReplaceInstUsesWith(inst, cmp);
					}
				}
			}
		}

		if (let res = FoldICmpEquality(inst))
			return res;

		if (let res = FoldICmpPow2Test(inst, mBuilder))
			return res;

		if (let res = FoldICmpOfUAddOv(inst))
			return res;

		// The 'cmpxchg' instruction returns an aggregate containing the old value and
		// an i1 which indicates whether or not we successfully did the swap.
		//
		// Replace comparisons between the old value and the expected value with the
		// indicator that 'cmpxchg' returns.
		//
		// N.B.  This transform is only valid when the 'cmpxchg' is not permitted to
		// spuriously fail.  In those cases, the old value may equal the expected
		// value but it is possible for the swap to not occur.
		if (inst.mPredicate == .IEQ)
		{
			if (let evi = AsExtractValueInst(op0))
			{
				if (let acxi = AsAtomicCmpXchgInst(evi.GetOperand(0)))
				{
					if ((evi.mIndices[0] == 0) && (acxi.GetOperand(1) == op1) && !acxi.mWeak)
						return ValueIndexInst.CreateExtract(acxi, 1);
				}
			}
		}

		if (let res = FoldICmpWithHighBitMask(inst, mBuilder))
			return res;

		if (inst.mType.IsVector)
		{
			if (let res = FoldVectorCmp(inst, mBuilder))
				return res;
		}

		if (let res = FoldICmpInvariantGroup(inst))
			return res;

		if (let res = FoldReductionIdiom(inst, mBuilder, mLayout))
			return res;

		{
			Value a = null;
			APInt c1 = default;
			APInt c2 = default;
			CmpPredicate pred = inst.mPredicate;
			if (pred.IsEquality)
			{
				// sext(a) & c1 == c2 --> a & c3 == trunc(c2)
				// sext(a) & c1 != c2 --> a & c3 != trunc(c2)
				if (Match(op0, m_And(m_SExt(m_Value(ref a)), m_APInt(ref c1))) && Match(op1, m_APInt(ref c2)))
				{
					let inputTy = a.mType;
					int inputBitWidth = inputTy.ScalarSizeInBits;
					// c2 must be non-negative at the bitwidth of a.
					if (c2.ActiveBits < inputBitWidth)
					{
						var truncC1 = c1.Trunc(inputBitWidth);
						// Check if there are 1s in C1 high bits of size InputBitWidth.
						if (c1.UGe(APInt.OneBit(c1.Width, inputBitWidth)))
							truncC1.SetBit(inputBitWidth - 1);
						let andInst = mBuilder.CreateAnd(a, truncC1);
						return CmpInst.Create(pred, andInst, ConstantInt.Get(inputTy, c2.Trunc(inputBitWidth)));
					}
				}
			}
		}

		return changed ? inst : null;
	}

	/// Fold fcmp ([us]itofp x, cst) if possible.
	public Instruction FoldFCmpIntToFPConst(CmpInst inst, Instruction lhsi, Constant rhsc)
	{
		APFloat rhs = default;
		if (!Match(rhsc, m_APFloat(ref rhs)))
			return null;

		// Get the width of the mantissa.  We don't want to hack on conversions that
		// might lose information from the integer, e.g. "i64 -> float"
		int mantissaWidth = lhsi.mType.FPMantissaWidth;
		if (mantissaWidth == (-1))
			return null;

		// Unknown.
		let intTy = lhsi.GetOperand(0).mType;
		int intWidth = intTy.ScalarSizeInBits;
		bool lhsUnsigned = IsUIToFPInst(lhsi);

		if (inst.mPredicate.IsFPEquality)
		{
			CmpPredicate p = inst.mPredicate;
			rhs.ConvertToInteger(intWidth, lhsUnsigned, .NearestTiesToEven, let isExact);

			// If the floating point constant isn't an integer value, we know if we will
			// ever compare equal / not equal to it.
			if (!isExact)
			{
				// TODO: Can never be -0.0 and other non-representable values
				if (rhs.Compare(rhs.RoundToIntegral(.NearestTiesToEven)) != .Equal)
				{
					if ((p == .OEQ) || (p == .UEQ))
						return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));

					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				}
			}
			// TODO: If the constant is exactly representable, is it always OK to do
			// equality compares as integer?
		}

		// Check to see that the input is converted from an integer type that is small
		// enough that preserves all bits.  TODO: check here for "known" sign bits.
		// This would allow us to handle (fptosi (x >>s 62) to float) if x is i64 f.e.
		// Following test does NOT adjust IntWidth downwards for signed inputs,
		// because the most negative value still requires all the mantissa bits
		// to distinguish it from one less than that value.
		if (((int)intWidth) > mantissaWidth)
		{
			// Conversion would lose accuracy. Check if loss can impact comparison.
			int exp = rhs.Ilogb();
			if (rhs.IsInfinity)
			{
				int maxExponent = APFloat.Largest(rhs.mKind).Ilogb();
				if (maxExponent < (((int)intWidth) - (!lhsUnsigned ? 1 : 0)))
				{
					// Conversion could create infinity.
					return null;
				}
			}
			else
			{
				// Note that if RHS is zero or NaN, then Exp is negative
				// and first condition is trivially false.
				if (rhs.IsFinite && !rhs.IsZero && (mantissaWidth <= exp) && (exp <= (((int)intWidth) - (!lhsUnsigned ? 1 : 0))))
				{
					// Conversion could affect comparison.
					return null;
				}
			}
		}

		// Otherwise, we can potentially simplify the comparison.  We know that it
		// will always come through as an integer value and we know the constant is
		// not a NAN (it would have been previously simplified).

		CmpPredicate pred = default;
		switch (inst.mPredicate)
		{
		case .UEQ, .OEQ:
			pred = .IEQ;
		case .UGT, .OGT:
			pred = lhsUnsigned ? CmpPredicate.IUGT : CmpPredicate.ISGT;
		case .UGE, .OGE:
			pred = lhsUnsigned ? CmpPredicate.IUGE : CmpPredicate.ISGE;
		case .ULT, .OLT:
			pred = lhsUnsigned ? CmpPredicate.IULT : CmpPredicate.ISLT;
		case .ULE, .OLE:
			pred = lhsUnsigned ? CmpPredicate.IULE : CmpPredicate.ISLE;
		case .UNE, .ONE:
			pred = .INE;
		case .ORD:
			return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
		case .UNO:
			return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
		default:
			Runtime.FatalError("Unexpected predicate!");
		}

		// Now we know that the APFloat is a normal number, zero or inf.
		// See if the FP constant is too large for the integer.  For example,
		// comparing an i8 to 300.0.
		if (!lhsUnsigned)
		{
			// If the RHS value is > SignedMax, fold the comparison.  This handles +INF
			// and large values.
			let sMax = APFloat.FromInt(rhs.mKind, APInt.SignedMax(intWidth), true);
			if (sMax < rhs)
			{
				// smax < 13123.0
				if ((pred == .INE) || (pred == .ISLT) || (pred == .ISLE))
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
			}
		}
		else
		{
			// If the RHS value is > UnsignedMax, fold the comparison. This handles
			// +INF and large values.
			let uMax = APFloat.FromInt(rhs.mKind, APInt.AllOnes(intWidth), false);
			if (uMax < rhs)
			{
				// umax < 13123.0
				if ((pred == .INE) || (pred == .IULT) || (pred == .IULE))
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
			}
		}

		if (!lhsUnsigned)
		{
			// See if the RHS value is < SignedMin.
			let sMin = APFloat.FromInt(rhs.mKind, APInt.SignedMin(intWidth), true);
			if (sMin > rhs)
			{
				// smin > 12312.0
				if ((pred == .INE) || (pred == .ISGT) || (pred == .ISGE))
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
			}
		}
		else
		{
			// See if the RHS value is < UnsignedMin.
			let uMin = APFloat.FromInt(rhs.mKind, APInt.Zero(intWidth), false);
			if (uMin > rhs)
			{
				// umin > 12312.0
				if ((pred == .INE) || (pred == .IUGT) || (pred == .IUGE))
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
			}
		}

		// Okay, now we know that the FP constant fits in the range [SMIN, SMAX] or
		// [0, UMAX], but it may still be fractional. Check whether this is the case
		// using the IsExact flag.
		// Don't do this for zero, because -0.0 is not fractional.
		var rhsInt = rhs.ConvertToInteger(intWidth, lhsUnsigned, .TowardZero, let isExact);
		if (!rhs.IsZero)
		{
			if (!isExact)
			{
				// If we had a comparison against a fractional value, we have to adjust
				// the compare predicate and sometimes the value.  RHSC is rounded towards
				// zero at this point.
				switch (pred)
				{
				case .INE:
					// (float)int != 4.4   --> true
					return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				case .IEQ:
					// (float)int == 4.4   --> false
					return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
				case .IULE:
					// (float)int <= 4.4   --> int <= 4
					// (float)int <= -4.4  --> false
					if (rhs.IsNegative)
						return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
				case .ISLE:
					// (float)int <= 4.4   --> int <= 4
					// (float)int <= -4.4  --> int < -4
					if (rhs.IsNegative)
						pred = .ISLT;
				case .IULT:
					// (float)int < -4.4   --> false
					// (float)int < 4.4    --> int <= 4
					if (rhs.IsNegative)
						return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
					pred = .IULE;
				case .ISLT:
					// (float)int < -4.4   --> int < -4
					// (float)int < 4.4    --> int <= 4
					if (!rhs.IsNegative)
						pred = .ISLE;
				case .IUGT:
					// (float)int > 4.4    --> int > 4
					// (float)int > -4.4   --> true
					if (rhs.IsNegative)
						return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
				case .ISGT:
					// (float)int > 4.4    --> int > 4
					// (float)int > -4.4   --> int >= -4
					if (rhs.IsNegative)
						pred = .ISGE;
				case .IUGE:
					// (float)int >= -4.4   --> true
					// (float)int >= 4.4    --> int > 4
					if (rhs.IsNegative)
						return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
					pred = .IUGT;
				case .ISGE:
					// (float)int >= -4.4   --> int >= -4
					// (float)int >= 4.4    --> int > 4
					if (!rhs.IsNegative)
						pred = .ISGT;
				default:
					Runtime.FatalError("Unexpected integer comparison!");
				}
			}
		}

		// Lower this FP comparison into an appropriate integer version of the
		// comparison.
		return CmpInst.Create(pred, lhsi.GetOperand(0), ConstantInt.Get(lhsi.GetOperand(0).mType, rhsInt));
	}

	public Instruction VisitFCmpInst(CmpInst inst)
	{
		var inst;
		bool changed = false;

		// Orders the operands of the compare so that they are listed from most
		// complex to least complex.  This puts constants before unary operators,
		// before binary operators.
		if (GetComplexity(inst.GetOperand(0)) < GetComplexity(inst.GetOperand(1)))
		{
			inst.SwapOperands();
			changed = true;
		}

		CmpPredicate pred = inst.mPredicate;
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		if (let v = InstructionSimplify.SimplifyFCmpInst(SameSignPredicate(pred), op0, op1, inst.FastMathFlags, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		// Simplify 'fcmp pred X, X'
		let opType = op0.mType;
		if (op0 == op1)
		{
			switch (pred)
			{
			case .UNO, .ULT, .UGT, .UNE:
				// True if unordered: isnan(X) | isnan(Y)
				// True if unordered or less than
				// True if unordered or greater than
				// True if unordered or not equal
				// Canonicalize these to be 'fcmp uno %X, 0.0'.
				inst.mPredicate = .UNO;
				inst.SetOperand(1, Constant.NullValue(opType));
				return inst;
			case .ORD, .OEQ, .OGE, .OLE:
				// True if ordered (no nans)
				// True if ordered and equal
				// True if ordered and greater than or equal
				// True if ordered and less than or equal
				// Canonicalize these to be 'fcmp ord %X, 0.0'.
				inst.mPredicate = .ORD;
				inst.SetOperand(1, Constant.NullValue(opType));
				return inst;
			default:
				break;
			}
		}

		if (inst.IsCommutative)
		{
			if (let pair = MatchSymmetricPair(inst.GetOperand(0), inst.GetOperand(1)))
			{
				ReplaceOperand(inst, 0, pair.0);
				ReplaceOperand(inst, 1, pair.1);
				return inst;
			}
		}

		// If we're just checking for a NaN (ORD/UNO) and have a non-NaN operand,
		// then canonicalize the operand to 0.0.
		if ((pred == .ORD) || (pred == .UNO))
		{
			if (!Match(op0, m_PosZeroFP()) && IsKnownNeverNaN(op0, SimplifyQuery.GetWithInstruction(inst)))
				return ReplaceOperand(inst, 0, ConstantFP.Zero(opType));

			if (!Match(op1, m_PosZeroFP()) && IsKnownNeverNaN(op1, SimplifyQuery.GetWithInstruction(inst)))
				return ReplaceOperand(inst, 1, ConstantFP.Zero(opType));
		}

		// fcmp pred (fneg X), (fneg Y) -> fcmp swap(pred) X, Y
		Value x = null;
		Value y = null;
		if (Match(op0, m_FNeg(m_Value(ref x))) && Match(op1, m_FNeg(m_Value(ref y))))
			return CmpInst.CreateWithCopiedFlags(inst.mPredicate.Swapped, x, y, inst);

		if (let r = FoldFCmpFNegCommonOp(inst))
			return r;

		// Test if the FCmpInst instruction is used exclusively by a select as
		// part of a minimum or maximum operation. If so, refrain from doing
		// any other folding. This helps out other analyses which understand
		// non-obfuscated minimum and maximum idioms, such as ScalarEvolution
		// and CodeGen. And in this case, at least one of the comparison
		// operands has at least one user besides the compare (the select),
		// which would often largely negate the benefit of folding anyway.
		if (inst.HasOneUse)
		{
			if (let si = AsSelectInst(inst.UserBack))
			{
				Value a = null;
				Value b = null;
				let spr = ValueTracking.MatchSelectPattern(si, ref a, ref b);
				bool isRedundantMinMaxClamp = ((spr.mFlavor == .FMaxNum) || (spr.mFlavor == .FMinNum)) &&
					IsMinMaxCmpSelectEliminable(spr.mFlavor, a, b);
				if ((spr.mFlavor != .Unknown) && !isRedundantMinMaxClamp)
					return null;
			}
		}

		// The sign of 0.0 is ignored by fcmp, so canonicalize to +0.0:
		// fcmp Pred X, -0.0 --> fcmp Pred X, 0.0
		if (Match(op1, m_AnyZeroFP()) && !Match(op1, m_PosZeroFP()))
			return ReplaceOperand(inst, 1, ConstantFP.Zero(opType));

		// Canonicalize:
		// fcmp olt X, +inf -> fcmp one X, +inf
		// fcmp ole X, +inf -> fcmp ord X, 0
		// fcmp ogt X, +inf -> false
		// fcmp oge X, +inf -> fcmp oeq X, +inf
		// fcmp ult X, +inf -> fcmp une X, +inf
		// fcmp ule X, +inf -> true
		// fcmp ugt X, +inf -> fcmp uno X, 0
		// fcmp uge X, +inf -> fcmp ueq X, +inf
		// fcmp olt X, -inf -> false
		// fcmp ole X, -inf -> fcmp oeq X, -inf
		// fcmp ogt X, -inf -> fcmp one X, -inf
		// fcmp oge X, -inf -> fcmp ord X, 0
		// fcmp ult X, -inf -> fcmp uno X, 0
		// fcmp ule X, -inf -> fcmp ueq X, -inf
		// fcmp ugt X, -inf -> fcmp une X, -inf
		// fcmp uge X, -inf -> true
		APFloat c = default;
		if (Match(op1, m_APFloat(ref c)) && c.IsInfinity)
		{
			switch (c.IsNegative ? pred.Swapped : pred)
			{
			case .ORD, .UNO, .FTrue, .FFalse, .OGT, .ULE:
				Runtime.FatalError("Should be simplified by InstSimplify");
			case .OLT:
				return CmpInst.CreateWithCopiedFlags(.ONE, op0, op1, inst);
			case .OLE:
				return CmpInst.CreateWithCopiedFlags(.ORD, op0, ConstantFP.Zero(opType), inst);
			case .OGE:
				return CmpInst.CreateWithCopiedFlags(.OEQ, op0, op1, inst);
			case .ULT:
				return CmpInst.CreateWithCopiedFlags(.UNE, op0, op1, inst);
			case .UGT:
				return CmpInst.CreateWithCopiedFlags(.UNO, op0, ConstantFP.Zero(opType), inst);
			case .UGE:
				return CmpInst.CreateWithCopiedFlags(.UEQ, op0, op1, inst);
			default:
				break;
			}
		}

		// Ignore signbit of bitcasted int when comparing equality to FP 0.0:
		// fcmp oeq/une (bitcast X), 0.0 --> (and X, SignMaskC) ==/!= 0
		if (Match(op1, m_PosZeroFP()) && Match(op0, m_OneUse(m_ElementWiseBitCast(m_Value(ref x)))))
		{
			CmpPredicate intPred = .FFalse;
			if (pred == .OEQ)
				intPred = .IEQ;
			else if (pred == .UNE)
				intPred = .INE;

			if (intPred != .FFalse)
			{
				let intTy = x.mType;
				let signMask = ~APInt.SignedMin(intTy.ScalarSizeInBits);
				let maskX = mBuilder.CreateAnd(x, ConstantInt.Get(intTy, signMask));
				return CmpInst.Create(intPred, maskX, Constant.NullValue(intTy));
			}
		}

		// Handle fcmp with instruction LHS and constant RHS.
		Instruction lhsi = null;
		Constant rhsc = null;
		if (Match(op0, m_Instruction(ref lhsi)) && Match(op1, m_Constant(ref rhsc)))
		{
			switch (lhsi.mOpcode)
			{
			case .Select:
				// fcmp eq (cond ? x : -x), 0 --> fcmp eq x, 0
				if (pred.IsFPEquality && Match(rhsc, m_AnyZeroFP()) && Match(lhsi, m_c_Select(m_FNeg(m_Value(ref x)), m_Deferred(ref x))))
					return ReplaceOperand(inst, 0, x);
				if (let nv = FoldOpIntoSelect(inst, lhsi))
					return nv;
			case .FSub:
				if (lhsi.HasOneUse)
				{
					if (let nv = FoldFCmpFSubIntoFCmp(inst, lhsi, rhsc, this))
						return nv;
				}
			case .PHI:
				if (let nv = FoldOpIntoPhi(inst, (PHINode)lhsi))
					return nv;
			case .SIToFP, .UIToFP:
				if (let nv = FoldFCmpIntToFPConst(inst, lhsi, rhsc))
					return nv;
			case .FDiv:
				if (let nv = FoldFCmpReciprocalAndZero(inst, lhsi, rhsc))
					return nv;
			case .Load:
				if (let gep = lhsi.GetOperand(0) as GetElementPtrInst)
				{
					if (let res = FoldCmpLoadFromIndexedGlobal((MemoryInst)lhsi, gep, inst))
						return res;
				}
			case .FPTrunc:
				if (let nv = FoldFCmpFpTrunc(inst, lhsi, rhsc))
					return nv;
			default:
			}
		}

		if (let r = FoldFabsWithFcmpZero(inst, this))
			return r;

		if (let r = FoldSqrtWithFcmpZero(inst, this))
			return r;

		if (let r = FoldFCmpWithFloorAndCeil(inst, this))
			return r;

		if (Match(op0, m_FNeg(m_Value(ref x))))
		{
			// fcmp pred (fneg X), C --> fcmp swap(pred) X, -C
			Constant c = null;
			if (Match(op1, m_Constant(ref c)))
			{
				if (let negC = ConstantFolding.ConstantFoldUnaryOpOperand(.FNeg, c, mLayout))
					return CmpInst.CreateWithCopiedFlags(inst.mPredicate.Swapped, x, negC, inst);
			}
		}

		// fcmp (fadd X, 0.0), Y --> fcmp X, Y
		if (Match(op0, m_FAdd(m_Value(ref x), m_AnyZeroFP())))
			return CmpInst.CreateWithCopiedFlags(pred, x, op1, inst);

		// fcmp X, (fadd Y, 0.0) --> fcmp X, Y
		if (Match(op1, m_FAdd(m_Value(ref y), m_AnyZeroFP())))
			return CmpInst.CreateWithCopiedFlags(pred, op0, y, inst);

		if (Match(op0, m_FPExt(m_Value(ref x))))
		{
			// fcmp (fpext X), (fpext Y) -> fcmp X, Y
			if (Match(op1, m_FPExt(m_Value(ref y))) && (x.mType == y.mType))
				return CmpInst.CreateWithCopiedFlags(pred, x, y, inst);

			APFloat c = default;
			if (Match(op1, m_APFloat(ref c)))
			{
				let fpSem = x.mType.ScalarType.FloatKind;
				let truncC = c.Convert(fpSem);
				bool lossy = truncC.Convert(c.mKind) != c;

				if (lossy)
				{
					// X can't possibly equal the higher-precision constant, so reduce any
					// equality comparison.
					// TODO: Other predicates can be handled via getFCmpCode().
					switch (pred)
					{
					case .OEQ:
						// X is ordered and equal to an impossible constant --> false
						return ReplaceInstUsesWith(inst, ConstantInt.False(inst.mType));
					case .ONE:
						// X is ordered and not equal to an impossible constant --> ordered
						return CmpInst.Create(.ORD, x, ConstantFP.Zero(x.mType));
					case .UEQ:
						// X is unordered or equal to an impossible constant --> unordered
						return CmpInst.Create(.UNO, x, ConstantFP.Zero(x.mType));
					case .UNE:
						// X is unordered or not equal to an impossible constant --> true
						return ReplaceInstUsesWith(inst, ConstantInt.True(inst.mType));
					default:
						break;
					}
				}

				// fcmp (fpext X), C -> fcmp X, (fptrunc C) if fptrunc is lossless
				// Avoid lossy conversions and denormals.
				// Zero is a special case that's OK to convert.
				var fabs = truncC;
				fabs = fabs.Abs();
				if (!lossy && (fabs.IsZero || (!(fabs < APFloat.SmallestNormalized(fpSem)))))
				{
					let newC = ConstantFP.Get(x.mType, truncC);
					return CmpInst.CreateWithCopiedFlags(pred, x, newC, inst);
				}
			}
		}

		// Convert a sign-bit test of an FP value into a cast and integer compare.
		// TODO: Simplify if the copysign constant is 0.0 or NaN.
		// TODO: Handle non-zero compare constants.
		// TODO: Handle other predicates.
		if (Match(op0, m_OneUse(m_Intrinsic(.Copysign, m_APFloat(ref c), m_Value(ref x)))) && Match(op1, m_AnyZeroFP()) && !c.IsZero && !c.IsNaN)
		{
			var intType = mBuilder.mContext.GetInt(x.mType.ScalarSizeInBits);
			if (let vecTy = opType.AsVector)
				intType = IRType.Vector(intType, vecTy.ElementCount);

			// copysign(non-zero constant, X) < 0.0 --> (bitcast X) < 0
			if (pred == .OLT)
			{
				let intX = mBuilder.CreateBitCast(x, intType);
				return CmpInst.Create(.ISLT, intX, Constant.NullValue(intType));
			}
		}

		{
			Value canonLHS = null;
			Match(op0, m_Intrinsic(.Canonicalize, m_Value(ref canonLHS)));
			// (canonicalize(x) == x) => (x == x)
			if (canonLHS == op1)
				return CmpInst.CreateWithCopiedFlags(pred, op1, op1, inst);

			Value canonRHS = null;
			Match(op1, m_Intrinsic(.Canonicalize, m_Value(ref canonRHS)));
			// (x == canonicalize(x)) => (x == x)
			if (canonRHS == op0)
				return CmpInst.CreateWithCopiedFlags(pred, op0, op0, inst);

			// (canonicalize(x) == canonicalize(y)) => (x == y)
			if ((canonLHS != null) && (canonRHS != null))
				return CmpInst.CreateWithCopiedFlags(pred, canonLHS, canonRHS, inst);
		}

		if (inst.mType.IsVector)
		{
			if (let res = FoldVectorCmp(inst, mBuilder))
				return res;
		}

		return changed ? inst : null;
	}
}
