// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for casts, comparisons and remainders in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// Sink the specified cast instruction into its user blocks.
	bool SinkCast(Instruction ci)
	{
		let defBB = ci.mParent;
		/// InsertedCasts - Only insert a cast in each block once.
		let insertedCasts = scope Dictionary<BasicBlock, Instruction>();
		var madeChange = false;
		let uses = scope List<Use*>();
		for (let use in ci.Uses)
			uses.Add(use);
		for (let use in uses)
		{
			let user = (Instruction)use.mUser;
			// Figure out which BB this cast is used in.  For PHI's this is the
			// appropriate predecessor block.
			var userBB = user.mParent;
			if (let pn = user as PHINode)
				userBB = pn.GetIncomingBlock(use);
			// The first insertion point of a block containing an EH pad is after the
			// pad.  If the pad is the user, we cannot sink the cast past the pad.
			if (user.IsEHPad)
				continue;
			// If the block selected to receive the cast is an EH pad that does not
			// allow non-PHI instructions before the terminator, we can't sink the
			// cast.
			if (userBB.Terminator.IsEHPad)
				continue;
			// If this user is in the same block as the cast, don't change the cast.
			if (userBB == defBB)
				continue;
			// If we have already inserted a cast into this block, use it.
			if (!insertedCasts.TryGetValue(userBB, var insertedCast))
			{
				let insertPt = userBB.FirstInsertionPoint;
				insertedCast = ci.Clone();
				userBB.Insert(insertedCast, insertPt, true);
				insertedCasts[userBB] = insertedCast;
			}
			// Replace a use of the cast with a use of the new cast.
			use.Set(insertedCast);
			madeChange = true;
		}
		// If we removed all uses, nuke the cast.
		if (!ci.HasUses)
		{
			Local.SalvageDebugInfo(ci);
			ci.EraseFromParent();
			madeChange = true;
		}
		return madeChange;
	}

	/// If the specified cast instruction is a noop copy (e.g. it's casting from
	/// one pointer type to another, i32->i8 on PPC), sink it into user blocks to
	/// reduce the number of virtual registers that must be created and coalesced.
	/// Return true if any changes are made.
	bool OptimizeNoopCopyExpression(Instruction ci)
	{
		// Sink only "cheap" (or nop) address-space casts.  This is a weaker condition
		// than sinking only nop casts, but is helpful on some platforms.
		let asc = AsAddrSpaceCastInst(ci);
		if (asc != null)
		{
			if (!mTLI.IsFreeAddrSpaceCast(asc.GetOperand(0).mType.AddressSpace, asc.mType.AddressSpace))
				return false;
		}
		// If this is a noop copy,
		var srcVT = mTLI.GetValueType(mDL, ci.GetOperand(0).mType);
		var dstVT = mTLI.GetValueType(mDL, ci.mType);
		// This is an fp<->int conversion?
		if (srcVT.IsInteger != dstVT.IsInteger)
			return false;
		// If this is an extension, it will be a zero or sign extension, which
		// isn't a noop.
		if (srcVT.BitsLT(dstVT))
			return false;
		// If these values will be promoted, find out what they will be promoted
		// to.  This helps us consider truncates on PPC as noop copies when they
		// are.
		if (mTLI.GetTypeAction(srcVT) == .PromoteInteger)
			srcVT = mTLI.GetTypeToTransformTo(srcVT);
		if (mTLI.GetTypeAction(dstVT) == .PromoteInteger)
			dstVT = mTLI.GetTypeToTransformTo(dstVT);
		// If, after promotion, these are the same types, this is a noop copy.
		if (srcVT != dstVT)
			return false;
		return SinkCast(ci);
	}

	/// Match a simple increment by constant operation.  Note that if a sub is
	/// matched, the step is negated (as if the step had been canonicalized to
	/// an add, even though we leave the instruction alone.)
	static bool MatchIncrement(Instruction ivInc, ref Instruction lhs, ref Constant step)
	{
		if (Match(ivInc, m_Add(m_Instruction(ref lhs), m_Constant(ref step))) ||
			Match(ivInc, m_ExtractValue(0, m_Intrinsic(.UaddWithOverflow, m_Instruction(ref lhs), m_Constant(ref step)))))
			return true;
		if (Match(ivInc, m_Sub(m_Instruction(ref lhs), m_Constant(ref step))) ||
			Match(ivInc, m_ExtractValue(0, m_Intrinsic(.UsubWithOverflow, m_Instruction(ref lhs), m_Constant(ref step)))))
		{
			step = ConstantExpr.Neg(step);
			return true;
		}
		return false;
	}

	/// If given \p PN is an inductive variable with value IVInc coming from the
	/// backedge, and on each iteration it gets increased by Step, return pair
	/// <IVInc, Step>. Otherwise, return std::nullopt.
	public static (Instruction, Constant)? GetIVIncrement(PHINode pn, LoopInfo li)
	{
		let l = li.GetLoop(pn.mParent);
		if ((l == null) || (l.Header != pn.mParent) || (l.Latch == null))
			return null;
		let ivInc = pn.GetValueFor(l.Latch) as Instruction;
		if ((ivInc == null) || (li.GetLoop(ivInc.mParent) != l))
			return null;
		Instruction lhs = null;
		Constant step = null;
		if (MatchIncrement(ivInc, ref lhs, ref step) && (lhs == pn))
			return (ivInc, step);
		return null;
	}

	public static bool IsIVIncrement(Value v, LoopInfo li)
	{
		let i = v as Instruction;
		if (i == null)
			return false;
		Instruction lhs = null;
		Constant step = null;
		if (!MatchIncrement(i, ref lhs, ref step))
			return false;
		if (let pn = lhs as PHINode)
		{
			let ivInc = GetIVIncrement(pn, li);
			if (ivInc.HasValue)
				return ivInc.Value.0 == i;
		}
		return false;
	}

	bool ReplaceMathCmpWithIntrinsic(Instruction bo, Value arg0, Value arg1, CmpInst cmp, IntrinsicID iid)
	{
		var arg1;
		bool IsReplacableIVIncrement(Instruction bo)
		{
			if (!IsIVIncrement(bo, mLI))
				return false;
			let l = mLI.GetLoop(bo.mParent);
			// Do not risk on moving increment into a child loop.
			if (mLI.GetLoop(cmp.mParent) != l)
				return false;
			// Finally, we need to ensure that the insert point will dominate all
			// existing uses of the increment.
			let dt = GetDT(bo.mParent.mFunc);
			if (dt.Dominates(cmp.mParent, bo.mParent))
				return true;
			// Otherwise, special case the single use in the phi recurrence.
			return bo.HasOneUse && dt.Dominates(cmp.mParent, l.Latch);
		}
		if ((bo.mParent != cmp.mParent) && !IsReplacableIVIncrement(bo))
		{
			// We used to use a dominator tree here to allow multi-block optimization.
			// But that was problematic because:
			// 1. It could cause a perf regression by hoisting the math op into the
			//    critical path.
			// 2. It could cause a perf regression by creating a value that was live
			//    across multiple blocks and increasing register pressure.
			// 3. Use of a dominator tree could cause large compile-time regression.
			//    This is because we recompute the DT on every change in the main CGP
			//    run-loop. The recomputing is probably unnecessary in many cases, so if
			//    that was fixed, using a DT here would be ok.
			// There is one important particular case we still want to handle: if BO is
			// the IV increment. Important properties that make it profitable:
			// - We can speculate IV increment anywhere in the loop (as long as the
			//   indvar Phi is its only user);
			// - Upon computing Cmp, we effectively compute something equivalent to the
			//   IV increment (despite it loops differently in the IR). So moving it up
			//   to the cmp point does not really increase register pressure.
			return false;
		}
		// We allow matching the canonical IR (add X, C) back to (usubo X, -C).
		if ((bo.mOpcode == .Add) && (iid == .UsubWithOverflow))
			arg1 = ConstantExpr.Neg((Constant)arg1);
		// Insert at the first instruction of the pair.
		Instruction insertPt = null;
		for (let iter in cmp.mParent.Instructions)
		{
			// If BO is an XOR, it is not guaranteed that it comes after both inputs to
			// the overflow intrinsic are defined.
			if (((bo.mOpcode != .Xor) && (iter == bo)) || (iter == cmp))
			{
				insertPt = iter;
				break;
			}
		}
		let builder = scope FoldingBuilder(insertPt);
		let mathOV = builder.CreateBinaryIntrinsic(iid, arg0, arg1);
		if (bo.mOpcode != .Xor)
		{
			let math = builder.ExtractValue(mathOV, scope uint32[](0), "math");
			ReplaceAllUses(bo, math);
		}
		let ov = builder.ExtractValue(mathOV, scope uint32[](1), "ov");
		ReplaceAllUses(cmp, ov);
		cmp.EraseFromParent();
		bo.EraseFromParent();
		return true;
	}

	/// Match special-case patterns that check for unsigned add overflow.
	static bool MatchUAddWithOverflowConstantEdgeCases(CmpInst cmp, ref Instruction add)
	{
		// Add = add A, 1; Cmp = icmp eq A,-1 (overflow if A is max val)
		// Add = add A,-1; Cmp = icmp ne A, 0 (overflow if A is non-zero)
		let a = cmp.GetOperand(0);
		var b = cmp.GetOperand(1);
		// We are not expecting non-canonical/degenerate code. Just bail out.
		if (a is Constant)
			return false;
		let pred = cmp.mPredicate;
		if ((pred == .IEQ) && Match(b, m_AllOnes()))
			b = ConstantInt.Get(b.mType, 1);
		else if ((pred == .INE) && Match(b, m_ZeroInt()))
			b = Constant.AllOnesValue(b.mType);
		else
			return false;
		// Check the users of the variable operand of the compare looking for an add
		// with the adjusted constant.
		for (let u in a.Users)
		{
			if (Match(u, m_Add(m_Specific(a), m_Specific(b))))
			{
				add = (Instruction)u;
				return true;
			}
		}
		return false;
	}

	/// Try to combine the compare into a call to the llvm.uadd.with.overflow
	/// intrinsic. Return true if any changes were made.
	bool CombineToUAddWithOverflow(CmpInst cmp, ref ModifyDT modifiedDT)
	{
		var edgeCase = false;
		Value a = null;
		Value b = null;
		Instruction add = null;
		if (!Match(cmp, m_UAddWithOverflow(m_Value(ref a), m_Value(ref b), m_BinOp(ref add))))
		{
			if (!MatchUAddWithOverflowConstantEdgeCases(cmp, ref add))
				return false;
			// Set A and B in case we match matchUAddWithOverflowConstantEdgeCases.
			a = add.GetOperand(0);
			b = add.GetOperand(1);
			edgeCase = true;
		}
		if (!mTLI.ShouldFormOverflowOp(ISD.UADDO, mTLI.GetValueType(mDL, add.mType), add.HasNUsesOrMore(edgeCase ? 1 : 2)))
			return false;
		// We don't want to move around uses of condition values this late, so we
		// check if it is legal to create the call to the intrinsic in the basic
		// block containing the icmp.
		if ((add.mParent != cmp.mParent) && !add.HasOneUse)
			return false;
		if (!ReplaceMathCmpWithIntrinsic(add, a, b, cmp, .UaddWithOverflow))
			return false;
		// Reset callers - do not crash by iterating over a dead instruction.
		modifiedDT = .ModifyInstDT;
		return true;
	}

	bool CombineToUSubWithOverflow(CmpInst cmp, ref ModifyDT modifiedDT)
	{
		// We are not expecting non-canonical/degenerate code. Just bail out.
		var a = cmp.GetOperand(0);
		var b = cmp.GetOperand(1);
		if ((a is Constant) && (b is Constant))
			return false;
		// Convert (A u> B) to (A u< B) to simplify pattern matching.
		var pred = cmp.mPredicate;
		if (pred == .IUGT)
		{
			Swap!(a, b);
			pred = CmpPredicate.IULT;
		}
		// Convert special-case: (A == 0) is the same as (A u< 1).
		if ((pred == .IEQ) && Match(b, m_ZeroInt()))
		{
			b = ConstantInt.Get(b.mType, 1);
			pred = CmpPredicate.IULT;
		}
		// Convert special-case: (A != 0) is the same as (0 u< A).
		if ((pred == .INE) && Match(b, m_ZeroInt()))
		{
			Swap!(a, b);
			pred = CmpPredicate.IULT;
		}
		if (pred != .IULT)
			return false;
		// Walk the users of a variable operand of a compare looking for a subtract or
		// add with that same operand. Also match the 2nd operand of the compare to
		// the add/sub, but that may be a negated constant operand of an add.
		let cmpVariableOperand = (a is Constant) ? b : a;
		Instruction sub = null;
		for (let u in cmpVariableOperand.Users)
		{
			// A - B, A u< B --> usubo(A, B)
			if (Match(u, m_Sub(m_Specific(a), m_Specific(b))))
			{
				sub = (Instruction)u;
				break;
			}
			// A + (-C), A u< C (canonicalized form of (sub A, C))
			APInt cmpC = default;
			APInt addC = default;
			if (Match(u, m_Add(m_Specific(a), m_APInt(ref addC))) && Match(b, m_APInt(ref cmpC)) && (addC == -cmpC))
			{
				sub = (Instruction)u;
				break;
			}
		}
		if (sub == null)
			return false;
		if (!mTLI.ShouldFormOverflowOp(ISD.USUBO, mTLI.GetValueType(mDL, sub.mType), sub.HasNUsesOrMore(1)))
			return false;
		// We don't want to move around uses of condition values this late, so we
		// check if it is legal to create the call to the intrinsic in the basic
		// block containing the icmp.
		if ((sub.mParent != cmp.mParent) && !sub.HasOneUse)
			return false;
		if (!ReplaceMathCmpWithIntrinsic(sub, sub.GetOperand(0), sub.GetOperand(1), cmp, .UsubWithOverflow))
			return false;
		// Reset callers - do not crash by iterating over a dead instruction.
		modifiedDT = .ModifyInstDT;
		return true;
	}

	/// Decanonicalizes icmp+ctpop power-of-two test if ctpop is slow.
	/// The same transformation exists in DAG combiner, but we repeat it here because
	/// DAG builder can break the pattern by moving icmp into a successor block.
	bool UnfoldPowerOf2Test(CmpInst cmp)
	{
		SameSignPredicate pred = default;
		Value x = null;
		APInt c = default;
		// (icmp (ctpop x), c)
		if (!Match(cmp, m_ICmp(ref pred, m_Intrinsic(.Ctpop, m_Value(ref x)), m_APIntAllowPoison(ref c))))
			return false;
		// We're only interested in "is power of 2 [or zero]" patterns.
		let isStrictlyPowerOf2Test = pred.IsEquality && (c == 1);
		let isPowerOf2OrZeroTest = ((pred == .IULT) && (c == 2)) || ((pred == .IUGT) && (c == 1));
		if (!isStrictlyPowerOf2Test && !isPowerOf2OrZeroTest)
			return false;
		// Some targets have better codegen for `ctpop(x) u</u>= 2/1`than for
		// `ctpop(x) ==/!= 1`. If ctpop is fast, only try changing the comparison,
		// and otherwise expand ctpop into a few simple instructions.
		let opTy = x.mType;
		if (mTLI.IsCtpopFast(mTLI.GetValueType(mDL, opTy)))
		{
			// Look for `ctpop(x) ==/!= 1`, where `ctpop(x)` is known to be non-zero.
			if (!isStrictlyPowerOf2Test || !ValueTracking.IsKnownNonZero(cmp.GetOperand(0), SimplifyQuery(mDL)))
				return false;
			// ctpop(x) == 1 -> ctpop(x) u< 2
			// ctpop(x) != 1 -> ctpop(x) u> 1
			if (pred == .IEQ)
			{
				cmp.SetOperand(1, ConstantInt.Get(opTy, 2));
				cmp.mPredicate = CmpPredicate.IULT;
			}
			else
				cmp.mPredicate = CmpPredicate.IUGT;
			return true;
		}
		Value newCmp = null;
		if (isPowerOf2OrZeroTest || (isStrictlyPowerOf2Test && ValueTracking.IsKnownNonZero(cmp.GetOperand(0), SimplifyQuery(mDL))))
		{
			// ctpop(x) u< 2 -> (x & (x - 1)) == 0
			// ctpop(x) u> 1 -> (x & (x - 1)) != 0
			let builder = scope FoldingBuilder(cmp);
			let sub = builder.Binary(.Add, x, Constant.AllOnesValue(opTy));
			let and = builder.Binary(.And, x, sub);
			let newPred = ((pred == .IULT) || (pred == .IEQ)) ? CmpPredicate.IEQ : CmpPredicate.INE;
			newCmp = builder.Compare(newPred, and, Constant.NullValue(opTy));
		}
		else
		{
			// ctpop(x) == 1 -> (x ^ (x - 1)) u> (x - 1)
			// ctpop(x) != 1 -> (x ^ (x - 1)) u<= (x - 1)
			let builder = scope FoldingBuilder(cmp);
			let sub = builder.Binary(.Add, x, Constant.AllOnesValue(opTy));
			let xor = builder.Binary(.Xor, x, sub);
			let newPred = (pred == .IEQ) ? CmpPredicate.IUGT : CmpPredicate.IULE;
			newCmp = builder.Compare(newPred, xor, sub);
		}
		cmp.ReplaceAllUsesWith(newCmp);
		Local.RecursivelyDeleteTriviallyDeadInstructions(cmp);
		return true;
	}

	int LargestLegalIntBits
	{
		get
		{
			int result = 0;
			for (let width in mDL.mLegalIntWidths)
				result = Math.Max(result, width);
			return result;
		}
	}

	/// Sink the given CmpInst into user blocks to reduce the number of virtual
	/// registers that must be created and coalesced. This is a clear win except on
	/// targets with multiple condition code registers (PowerPC), where it might
	/// lose; some adjustment may be wanted there.
	/// Return true if any changes are made.
	bool SinkCmpExpression(CmpInst cmp)
	{
		if (mTLI.HasMultipleConditionRegisters(EVT.Of(cmp.mType)))
			return false;
		// Avoid sinking soft-FP comparisons, since this can move them into a loop.
		if (mTLI.UseSoftFloat && IsFCmpInst(cmp))
			return false;
		bool usedInPhiOrCurrentBlock = false;
		for (let user in cmp.Users)
			usedInPhiOrCurrentBlock |= (user is PHINode) || (((Instruction)user).mParent == cmp.mParent);
		// Avoid sinking larger than legal integer comparisons unless its ONLY used in
		// another BB.
		if (usedInPhiOrCurrentBlock && cmp.GetOperand(0).mType.IsInteger &&
			(cmp.GetOperand(0).mType.ScalarSizeInBits > LargestLegalIntBits))
			return false;
		// Only insert a cmp in each block once.
		let insertedCmps = scope Dictionary<BasicBlock, CmpInst>();
		var madeChange = false;
		let uses = scope List<Use*>();
		for (let use in cmp.Uses)
			uses.Add(use);
		for (let use in uses)
		{
			let user = (Instruction)use.mUser;
			// Don't bother for PHI nodes.
			if (user is PHINode)
				continue;
			// Figure out which BB this cmp is used in.
			let userBB = user.mParent;
			let defBB = cmp.mParent;
			// If this user is in the same block as the cmp, don't change the cmp.
			if (userBB == defBB)
				continue;
			// If we have already inserted a cmp into this block, use it.
			if (!insertedCmps.TryGetValue(userBB, var insertedCmp))
			{
				let insertPt = userBB.FirstInsertionPoint;
				insertedCmp = CmpInst.Create(cmp.mPredicate, cmp.GetOperand(0), cmp.GetOperand(1));
				userBB.Insert(insertedCmp, insertPt, true);
				insertedCmps[userBB] = insertedCmp;
				// Propagate the debug info.
				insertedCmp.DebugLoc = cmp.DebugLoc;
			}
			// Replace a use of the cmp with a use of the new cmp.
			use.Set(insertedCmp);
			madeChange = true;
		}
		// If we removed all uses, nuke the cmp.
		if (!cmp.HasUses)
		{
			cmp.EraseFromParent();
			madeChange = true;
		}
		return madeChange;
	}

	/// For pattern like:
	///   DomCond = icmp sgt/slt CmpOp0, CmpOp1 (might not be in DomBB)
	///   ...
	/// DomBB:
	///   ...
	///   br DomCond, TrueBB, CmpBB
	/// CmpBB: (with DomBB being the single predecessor)
	///   ...
	///   Cmp = icmp eq CmpOp0, CmpOp1
	///   ...
	/// It would use two comparison on targets that lowering of icmp sgt/slt is
	/// different from lowering of icmp eq (PowerPC). This function try to convert
	/// 'Cmp = icmp eq CmpOp0, CmpOp1' to ' Cmp = icmp slt/sgt CmpOp0, CmpOp1'.
	/// After that, DomCond and Cmp can use the same comparison so reduce one
	/// comparison.
	/// Return true if any changes are made.
	bool FoldICmpWithDominatingICmp(CmpInst cmp)
	{
		if (!CodeGenTuning.sEnableEqualToLessThan && mTLI.IsEqualityCmpFoldedWithSignedCmp())
			return false;
		let pred = cmp.mPredicate;
		if (pred != .IEQ)
			return false;
		// If icmp eq has users other than BranchInst and SelectInst, converting it to
		// icmp slt/sgt would introduce more redundant LLVM IR.
		for (let u in cmp.Users)
		{
			if (IsBranchInst(u))
				continue;
			if (IsSelectInst(u) && (((Instruction)u).GetOperand(0) == cmp))
				continue;
			return false;
		}
		// This is a cheap/incomplete check for dominance - just match a single
		// predecessor with a conditional branch.
		let cmpBB = cmp.mParent;
		let domBB = cmpBB.SinglePredecessor;
		if (domBB == null)
			return false;
		// We want to ensure that the only way control gets to the comparison of
		// interest is that a less/greater than comparison on the same operands is
		// false.
		Value domCond = null;
		BasicBlock trueBB = null;
		BasicBlock falseBB = null;
		if (!Match(domBB.Terminator, m_Br(m_Value(ref domCond), ref trueBB, ref falseBB)))
			return false;
		if (cmpBB != falseBB)
			return false;
		let cmpOp0 = cmp.GetOperand(0);
		let cmpOp1 = cmp.GetOperand(1);
		SameSignPredicate domPred = default;
		if (!Match(domCond, m_ICmp(ref domPred, m_Specific(cmpOp0), m_Specific(cmpOp1))))
			return false;
		if ((domPred != .ISGT) && (domPred != .ISLT))
			return false;
		// Convert the equality comparison to the opposite of the dominating
		// comparison and swap the direction for all branch/select users.
		// We have conceptually converted:
		// Res = (a < b) ? <LT_RES> : (a == b) ? <EQ_RES> : <GT_RES>;
		// to
		// Res = (a < b) ? <LT_RES> : (a > b)  ? <GT_RES> : <EQ_RES>;
		// And similarly for branches.
		for (let u in cmp.Users)
		{
			let bi = AsBranchInst(u);
			if (bi != null)
			{
				bi.SwapSuccessors();
				continue;
			}
			let si = AsSelectInst(u);
			if (si != null)
			{
				// Swap operands
				si.SwapOperands(1, 2);
				si.SwapProfMetadata();
				continue;
			}
			Runtime.FatalError("Must be a branch or a select");
		}
		cmp.mPredicate = domPred.Swapped;
		return true;
	}

	/// Many architectures use the same instruction for both subtract and cmp. Try
	/// to swap cmp operands to match subtract operations to allow for CSE.
	static bool SwapICmpOperandsToExposeCSEOpportunities(CmpInst cmp)
	{
		let op0 = cmp.GetOperand(0);
		let op1 = cmp.GetOperand(1);
		if (!(op0.mType.IsInteger) || (op0 is Constant) || (op1 is Constant) || (op0 == op1))
			return false;
		// If a subtract already has the same operands as a compare, swapping would be
		// bad. If a subtract has the same operands as a compare but in reverse order,
		// then swapping is good.
		int goodToSwap = 0;
		int numInspected = 0;
		for (let u in op0.Users)
		{
			// Avoid walking many users.
			if (++numInspected > 128)
				return false;
			if (Match(u, m_Sub(m_Specific(op1), m_Specific(op0))))
				goodToSwap++;
			else if (Match(u, m_Sub(m_Specific(op0), m_Specific(op1))))
				goodToSwap--;
		}
		if (goodToSwap > 0)
		{
			cmp.SwapOperands();
			return true;
		}
		return false;
	}

	bool FoldFCmpToFPClassTest(CmpInst cmp)
	{
		let fCmp = AsFCmpInst(cmp);
		if (fCmp == null)
			return false;
		// Don't fold if the target offers free fabs and the predicate is legal.
		let type = mTLI.GetValueType(mDL, cmp.GetOperand(0).mType);
		if (mTLI.IsFAbsFree(type) && mTLI.IsCondCodeLegal(CodeGenAnalysis.GetFCmpCondCode(fCmp.mPredicate), type.Simple))
			return false;
		// Reverse the canonicalization if it is a FP class test
		bool ShouldReverseTransform(FPClassTest classTest) => (classTest == .Inf) || (classTest == (.Inf | .NaN));
		let (classVal, classTest) = ValueTracking.FcmpToClassTest(fCmp.mPredicate, fCmp.mParent.mFunc, fCmp.GetOperand(0), fCmp.GetOperand(1));
		if (classVal == null)
			return false;
		if (!ShouldReverseTransform(classTest) && !ShouldReverseTransform(~classTest))
			return false;
		let builder = scope FoldingBuilder(cmp);
		let isFPClass = builder.CreateIsFPClass(classVal, classTest);
		cmp.ReplaceAllUsesWith(isFPClass);
		Local.RecursivelyDeleteTriviallyDeadInstructions(cmp);
		return true;
	}

	static bool IsRemOfLoopIncrementWithLoopInvariant(Instruction rem, LoopInfo li, ref Value remAmtOut, ref Value addInstOut, ref Value addOffsetOut,
		ref PHINode loopIncrPNOut)
	{
		Value incr = null;
		Value remAmt = null;
		// NB: If RemAmt is a power of 2 it *should* have been transformed by now.
		if (!Match(rem, m_URem(m_Value(ref incr), m_Value(ref remAmt))))
			return false;
		Value addInst = null;
		Value addOffset = null;
		// Find out loop increment PHI.
		var pn = incr as PHINode;
		if (pn != null)
		{
			addInst = null;
			addOffset = null;
		}
		else
		{
			// Search through a NUW add on top of the loop increment.
			Value v0 = null;
			Value v1 = null;
			if (!Match(incr, m_NUWAdd(m_Value(ref v0), m_Value(ref v1))))
				return false;
			addInst = incr;
			pn = v0 as PHINode;
			if (pn != null)
				addOffset = v1;
			else
			{
				pn = v1 as PHINode;
				addOffset = v0;
			}
		}
		if (pn == null)
			return false;
		// This isn't strictly necessary, what we really need is one increment and any
		// amount of initial values all being the same.
		if (pn.NumIncoming != 2)
			return false;
		// Only trivially analyzable loops.
		let l = li.GetLoop(pn.mParent);
		if ((l == null) || (l.Preheader == null) || (l.Latch == null))
			return false;
		// Req that the remainder is in the loop
		if (!l.Contains(rem.mParent))
			return false;
		// Only works if the remainder amount is a loop invaraint
		if (!l.IsInvariant(remAmt))
			return false;
		// Only works if the AddOffset is a loop invaraint
		if ((addOffset != null) && !l.IsInvariant(addOffset))
			return false;
		// Is the PHI a loop increment?
		let loopIncrInfo = GetIVIncrement(pn, li);
		if (!loopIncrInfo.HasValue)
			return false;
		// We need remainder_amount % increment_amount to be zero. Increment of one
		// satisfies that without any special logic and is overwhelmingly the common
		// case.
		if (!Match(loopIncrInfo.Value.1, m_One()))
			return false;
		// Need the increment to not overflow.
		if (!Match(loopIncrInfo.Value.0, m_c_NUWAdd(m_Specific(pn), m_Value())))
			return false;
		// Set output variables.
		remAmtOut = remAmt;
		loopIncrPNOut = pn;
		addInstOut = addInst;
		addOffsetOut = addOffset;
		return true;
	}

	/// Try to transform:
	/// for(i = Start; i < End; ++i)
	///    Rem = (i nuw+ IncrLoopInvariant) u% RemAmtLoopInvariant;
	/// ->
	/// Rem = (Start nuw+ IncrLoopInvariant) % RemAmtLoopInvariant;
	/// for(i = Start; i < End; ++i, ++rem)
	///    Rem = rem == RemAmtLoopInvariant ? 0 : Rem;
	bool OptimizeURem(Instruction rem)
	{
		Value addOffset = null;
		Value remAmt = null;
		Value addInst = null;
		PHINode loopIncrPN = null;
		if (!IsRemOfLoopIncrementWithLoopInvariant(rem, mLI, ref remAmt, ref addInst, ref addOffset, ref loopIncrPN))
			return false;
		// Only non-constant remainder as the extra IV is probably not profitable
		// in that case.
		// Potential TODO(1): `urem` of a const ends up as `mul` + `shift` + `add`. If
		// we can rule out register pressure and ensure this `urem` is executed each
		// iteration, its probably profitable to handle the const case as well.
		// Potential TODO(2): Should we have a check for how "nested" this remainder
		// operation is? The new code runs every iteration so if the remainder is
		// guarded behind unlikely conditions this might not be worth it.
		if (Match(remAmt, m_ImmConstant()))
			return false;
		let l = mLI.GetLoop(loopIncrPN.mParent);
		var start = loopIncrPN.GetValueFor(l.Preheader);
		// If we have add create initial value for remainder.
		// The logic here is:
		// (urem (add nuw Start, IncrLoopInvariant), RemAmtLoopInvariant
		// Only proceed if the expression simplifies (otherwise we can't fully
		// optimize out the urem).
		if (addInst != null)
		{
			// Without dom-condition/assumption cache we aren't likely to get much out
			// of a context instruction.
			start = InstructionSimplify.SimplifyAddInst(start, addOffset, Match(addInst, m_NSWAdd(m_Value(), m_Value())), true, SimplifyQuery(mDL));
			if (start == null)
				return false;
		}
		// If we can't fully optimize out the `rem`, skip this transform.
		start = InstructionSimplify.SimplifyURemInst(start, remAmt, SimplifyQuery(mDL));
		if (start == null)
			return false;
		// Create new remainder with induction variable.
		let ty = rem.mType;
		let builder = scope FoldingBuilder(rem.Context);
		builder.SetInsertPoint(loopIncrPN);
		let newRem = builder.Phi(ty);
		builder.SetInsertPoint((Instruction)loopIncrPN.GetValueFor(l.Latch));
		// `(add (urem x, y), 1)` is always nuw.
		let remAdd = builder.Binary(.Add, newRem, ConstantInt.Get(ty, 1), default, .NUW);
		let remCmp = builder.Compare(CmpPredicate.IEQ, remAdd, remAmt);
		let remSel = builder.Select(remCmp, Constant.NullValue(ty), remAdd);
		newRem.AddIncoming(start, l.Preheader);
		newRem.AddIncoming(remSel, l.Latch);
		// Insert all touched BBs.
		mFreshBBs.Add(loopIncrPN.mParent);
		mFreshBBs.Add(l.Latch);
		mFreshBBs.Add(rem.mParent);
		if (addInst != null)
			mFreshBBs.Add(((Instruction)addInst).mParent);
		ReplaceAllUses(rem, newRem);
		rem.EraseFromParent();
		if ((addInst != null) && !addInst.HasUses)
			((Instruction)addInst).EraseFromParent();
		return true;
	}

	bool OptimizeCmp(CmpInst cmp, ref ModifyDT modifiedDT)
	{
		if (SinkCmpExpression(cmp))
			return true;
		if (CombineToUAddWithOverflow(cmp, ref modifiedDT))
			return true;
		if (CombineToUSubWithOverflow(cmp, ref modifiedDT))
			return true;
		if (UnfoldPowerOf2Test(cmp))
			return true;
		if (FoldICmpWithDominatingICmp(cmp))
			return true;
		if (SwapICmpOperandsToExposeCSEOpportunities(cmp))
			return true;
		if (FoldFCmpToFPClassTest(cmp))
			return true;
		return false;
	}

	/// Duplicate and sink the given 'and' instruction into user blocks where it is
	/// used in a compare to allow isel to generate better code for targets where
	/// this operation can be combined.
	/// Return true if any changes are made.
	bool SinkAndCmp0Expression(Instruction andI)
	{
		// Double-check that we're not trying to optimize an instruction that was
		// already optimized by some other part of this pass.
		// Nothing to do for single use in same basic block.
		if (andI.HasOneUse && (andI.mParent == ((Instruction)andI.UserBack).mParent))
			return false;
		// Try to avoid cases where sinking/duplicating is likely to increase register
		// pressure.
		if (!(andI.GetOperand(0) is ConstantInt) && !(andI.GetOperand(1) is ConstantInt) && andI.GetOperand(0).HasOneUse && andI.GetOperand(1).HasOneUse)
			return false;
		for (let u in andI.Users)
		{
			let user = (Instruction)u;
			// Only sink 'and' feeding icmp with 0.
			if (!IsICmpInst(user))
				return false;
			let cmpC = user.GetOperand(1) as ConstantInt;
			if ((cmpC == null) || !cmpC.mValue.IsZero)
				return false;
		}
		if (!mTLI.IsMaskAndCmp0FoldingBeneficial(andI))
			return false;
		// Push the 'and' into the same block as the icmp 0.  There should only be
		// one (icmp (and, 0)) in each block, since CSE/GVN should have removed any
		// others, so we don't need to keep track of which BBs we insert into.
		let uses = scope List<Use*>();
		for (let use in andI.Uses)
			uses.Add(use);
		for (let use in uses)
		{
			let user = (Instruction)use.mUser;
			// Keep the 'and' in the same place if the use is already in the same block.
			let insertPt = (user.mParent == andI.mParent) ? andI : user;
			let insertedAnd = new Instruction(.And, andI.mType, andI.GetOperand(0), andI.GetOperand(1));
			insertedAnd.InsertBefore(insertPt);
			// Propagate the debug info.
			insertedAnd.DebugLoc = andI.DebugLoc;
			// Replace a use of the 'and' with a use of the new 'and'.
			use.Set(insertedAnd);
		}
		// We removed all uses, nuke the and.
		andI.EraseFromParent();
		return true;
	}

	/// Turns a branch on "a and b" or "a or b" into two branches, so that each comparison is next to its branch. Selection with a graph does
	/// this itself.
	bool SplitBranchCondition(IRFunction func)
	{
		if (!mTLI.mTM.EnablesFastISel || mTLI.IsJumpExpensive)
			return false;
		static bool IsCondition(Value value) => (value is CmpInst) || Match(value, m_LogicalAnd()) || Match(value, m_LogicalOr());
		bool madeChange = false;
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			let branch = block.Terminator;
			if ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2) || branch.HasMetadataOf((.)MDKind.Unpredictable))
				continue;
			let logic = branch.GetOperand(0) as Instruction;
			var ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
			if ((logic == null) || !logic.HasOneUse || (ifTrue == ifFalse))
				continue;
			Value first = null, second = null;
			let isAnd = Match(logic, m_LogicalAnd(m_Value(ref first), m_Value(ref second)));
			if (!isAnd && !Match(logic, m_LogicalOr(m_Value(ref first), m_Value(ref second))))
				continue;
			if (!first.HasOneUse || !second.HasOneUse || !IsCondition(first) || !IsCondition(second))
				continue;

			let added = new BasicBlock(func.mModule.mContext);
			added.SetName(scope $"{block.Name}.cond.split");
			func.Insert(added, block.mNext);
			if (mIsHugeFunc)
				mFreshBBs.Add(added);
			branch.SetOperand(0, first);
			logic.EraseFromParent();
			branch.SetSuccessor(isAnd ? 0 : 1, added);
			let builder = scope FoldingBuilder(func.mModule.mContext);
			builder.SetInsertPoint(added);
			let branch2 = builder.CreateCondBr(second, ifTrue, ifFalse);
			if (let inst = second as Instruction)
				inst.MoveBefore(branch2);

			// One of the successors now has the new block as its predecessor instead, and the other one has both.
			if (!isAnd)
				Swap!(ifTrue, ifFalse);
			for (let phi in ifTrue.Phis)
			{
				for (int i < phi.NumIncoming)
				{
					if (phi.GetIncomingBlock(i) == block)
						phi.SetIncomingBlock(i, added);
				}
			}
			for (let phi in ifFalse.Phis)
				phi.AddIncoming(phi.GetValueFor(block), added);

			// Upstream computes weights for each branch here, but then gives both the old ones.
			if (ProfData.Extract(branch, let trueWeight, let falseWeight))
			{
				ProfData.Set(branch, scope uint64[](trueWeight, falseWeight), !isAnd && ProfData.HasOrigin(branch.GetMetadata((.)MDKind.Prof)));
				ProfData.Set(branch2, scope uint64[](trueWeight, falseWeight));
			}
			madeChange = true;
		}
		return madeChange;
	}
}
