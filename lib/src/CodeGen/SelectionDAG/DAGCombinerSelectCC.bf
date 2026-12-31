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
	SDValue SimplifySelect(SDLoc loc, SDValue n0, SDValue n1, SDValue n2)
	{
		let scc = SimplifySelectCC(loc, n0[0], n0[1], n1, n2, ((CondCodeSDNode)n0[2].mNode).mCondition);
		// If we got a simplified select_cc node back from SimplifySelectCC, then
		// break it down into a new SETCC node, and a new SELECT node, and then return
		// the SELECT node, since we were called with a SELECT node.
		if (scc.mNode != null)
		{
			// Check to see if we got a select_cc back (to turn into setcc/select).
			// Otherwise, just return whatever node we got back, like fabs.
			if (scc.Opcode == ISD.SELECT_CC)
			{
				let flags = n0.mNode.mFlags;
				let setcc = mDAG.GetNode(ISD.SETCC, n0, n0.Type, scc[0], scc[1], scc[4], flags);
				AddToWorklist(setcc.mNode);
				return mDAG.GetSelect(scc, scc.Type, setcc, scc[2], scc[3], flags);
			}
			return scc;
		}
		return default;
	}

	/// Given a SELECT or a SELECT_CC node, where LHS and RHS are the two values
	/// being selected between, see if we can simplify the select.  Callers of this
	/// should assume that TheSelect is deleted if this returns true.  As such, they
	/// should return the appropriate thing (e.g. the node) back to the top-level of
	/// the DAG combiner loop to avoid it being looked at.
	bool SimplifySelectOps(SDNode theSelect, SDValue lhs, SDValue rhs)
	{
		var lhs;
		var rhs;
		// fold (select (setcc x, [+-]0.0, *lt), NaN, (fsqrt x))
		// The select + setcc is redundant, because fsqrt returns NaN for X < 0.
		let naN = SDPattern.IsConstOrConstSplatFP(lhs);
		if (naN != null)
		{
			if (naN.IsNaN && (rhs.Opcode == ISD.FSQRT))
			{
				// We have: (select (setcc ?, ?, ?), NaN, (fsqrt ?))
				let sqrt = rhs;
				CondCode cc = default;
				SDValue cmpLHS = default;
				ConstantFPSDNode zero = null;
				if (theSelect.mOpcode == ISD.SELECT_CC)
				{
					cc = ((CondCodeSDNode)theSelect[4].mNode).mCondition;
					cmpLHS = theSelect[0];
					zero = SDPattern.IsConstOrConstSplatFP(theSelect[1]);
				}
				else
				{
					// SELECT or VSELECT
					let cmp = theSelect[0];
					if (cmp.Opcode == ISD.SETCC)
					{
						cc = ((CondCodeSDNode)cmp[2].mNode).mCondition;
						cmpLHS = cmp[0];
						zero = SDPattern.IsConstOrConstSplatFP(cmp[1]);
					}
				}
				if ((zero != null) && zero.IsZero && (sqrt[0] == cmpLHS) && ((cc == CondCode.SETOLT) || (cc == CondCode.SETULT) || (cc == CondCode.SETLT)))
				{
					// We have: (select (setcc x, [+-]0.0, *lt), NaN, (fsqrt x))
					CombineTo(theSelect, sqrt);
					return true;
				}
			}
		}
		// Cannot simplify select with vector condition
		if (theSelect[0].Type.IsVector)
			return false;
		// If this is a select from two identical things, try to pull the operation
		// through the select.
		if ((lhs.Opcode != rhs.Opcode) || !lhs.HasOneUse || !rhs.HasOneUse)
			return false;
		// If this is a load and the token chain is identical, replace the select
		// of two loads with a load through a select of the address to load from.
		// This triggers in things like "select bool X, 10.0, 123.0" after the FP
		// constants have been dropped into the constant pool.
		if (lhs.Opcode == ISD.LOAD)
		{
			let lld = (LoadSDNode)lhs.mNode;
			let rld = (LoadSDNode)rhs.mNode;
			// Token chains must be identical.
			if ((lhs[0] != rhs[0]) || !lld.IsSimple || !rld.IsSimple || lld.IsIndexed || rld.IsIndexed || (lld.mMemoryVT != rld.mMemoryVT) ||
				((lld.ExtensionType != rld.ExtensionType) && (lld.ExtensionType != LoadExtType.ExtLoad) &&
				(rld.ExtensionType != LoadExtType.ExtLoad)) || (lld.PointerInfo.mAddressSpace != rld.PointerInfo.mAddressSpace) ||
				(lld.BasePtr.Opcode == ISD.TargetFrameIndex) || (rld.BasePtr.Opcode == ISD.TargetFrameIndex) ||
				!mTLI.IsOperationLegalOrCustom(theSelect.mOpcode, lld.BasePtr.Type))
				return false;
			// The loads must not depend on one another.
			if (lld.IsPredecessorOf(rld) || rld.IsPredecessorOf(lld))
				return false;
			// Check that the select condition doesn't reach either load.  If so,
			// folding this will induce a cycle into the DAG.  If not, this is safe to
			// xform, so create a select of the addresses.
			let visited = scope HashSet<SDNode>();
			let worklist = scope List<SDNode>();
			// Always fail if LLD and RLD are not independent. TheSelect is a
			// predecessor to all Nodes in question so we need not search past it.
			visited.Add(theSelect);
			worklist.Add(lld);
			worklist.Add(rld);
			if (SDNode.HasPredecessorHelper(lld, visited, worklist) || SDNode.HasPredecessorHelper(rld, visited, worklist))
				return false;
			SDValue addr = default;
			if (theSelect.mOpcode == ISD.SELECT)
			{
				// We cannot do this optimization if any pair of {RLD, LLD} is a
				// predecessor to {RLD, LLD, CondNode}. As we've already compared the
				// Loads, we only need to check if CondNode is a successor to one of the
				// loads. We can further avoid this if there's no use of their chain
				// value.
				let condNode = theSelect[0].mNode;
				worklist.Add(condNode);
				if ((lld.HasAnyUseOfValue(1) && SDNode.HasPredecessorHelper(lld, visited, worklist)) || (rld.HasAnyUseOfValue(1) &&
					SDNode.HasPredecessorHelper(rld, visited, worklist)))
					return false;
				addr = mDAG.GetSelect(theSelect, lld.BasePtr.Type, theSelect[0], lld.BasePtr, rld.BasePtr);
			}
			else
			{
				// Otherwise SELECT_CC
				// We cannot do this optimization if any pair of {RLD, LLD} is a
				// predecessor to {RLD, LLD, CondLHS, CondRHS}. As we've already compared
				// the Loads, we only need to check if CondLHS/CondRHS is a successor to
				// one of the loads. We can further avoid this if there's no use of their
				// chain value.
				let condLHS = theSelect[0].mNode;
				let condRHS = theSelect[1].mNode;
				worklist.Add(condLHS);
				worklist.Add(condRHS);
				if ((lld.HasAnyUseOfValue(1) && SDNode.HasPredecessorHelper(lld, visited, worklist)) || (rld.HasAnyUseOfValue(1) &&
					SDNode.HasPredecessorHelper(rld, visited, worklist)))
					return false;
				addr = mDAG.GetNode(ISD.SELECT_CC, theSelect, lld.BasePtr.Type, theSelect[0], theSelect[1], lld.BasePtr, rld.BasePtr, theSelect[4]);
			}
			SDValue load = default;
			// It is safe to replace the two loads if they have different alignments,
			// but the new load must be the minimum (most restrictive) alignment of the
			// inputs.
			let alignment = Math.Min(lld.Align, rld.Align);
			let addrSpace = lld.AddressSpace;
			var mmoFlags = lld.mMMO.mFlags;
			if (!rld.IsInvariant)
				mmoFlags &= ~MachineMemOperand.Flags.Invariant;
			if (!rld.IsDereferenceable)
				mmoFlags &= ~MachineMemOperand.Flags.Dereferenceable;
			if (lld.ExtensionType == LoadExtType.NonExtLoad)
			{
				// FIXME: Discards pointer and AA info.
				load = mDAG.GetLoad(theSelect.GetType(0), theSelect, lld.Chain, addr, MachinePointerInfo.Unknown(addrSpace), alignment, mmoFlags);
			}
			else
			{
				// FIXME: Discards pointer and AA info.
				load = mDAG.GetExtLoad((lld.ExtensionType == LoadExtType.ExtLoad) ?
					rld.ExtensionType : lld.ExtensionType, theSelect, theSelect.GetType(0), lld.Chain, addr, MachinePointerInfo.Unknown(addrSpace), lld.mMemoryVT, alignment,
					mmoFlags);
			}
			// Users of the select now use the result of the load.
			CombineTo(theSelect, load);
			// Users of the old loads now use the new load's chain.  We know the
			// old-load value is dead now.
			CombineTo(lhs.mNode, load.GetValue(0), load.GetValue(1));
			CombineTo(rhs.mNode, load.GetValue(0), load.GetValue(1));
			return true;
		}
		return false;
	}

	/// Try to fold an expression of the form (N0 cond N1) ? N2 : N3 to a shift and
	/// bitwise 'and'.
	SDValue FoldSelectCCToShiftAnd(SDLoc loc, SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc)
	{
		// If this is a select where the false operand is zero and the compare is a
		// check of the sign bit, see if we can perform the "gzip trick":
		// select_cc setlt X, 0, A, 0 -> and (sra X, size(X)-1), A
		// select_cc setgt X, 0, A, 0 -> and (not (sra X, size(X)-1)), A
		let xType = n0.Type;
		let aType = n2.Type;
		if (!SDPattern.IsNullConstant(n3) || !xType.BitsGE(aType))
			return default;
		// If the comparison is testing for a positive value, we have to invert
		// the sign bit mask, so only do that transform if the target has a bitwise
		// 'and not' instruction (the invert is free).
		if ((cc == CondCode.SETGT) && mTLI.HasAndNot(n2))
		{
			// (X > -1) ? A : 0
			// (X >  0) ? X : 0 <-- This is canonical signed max.
			if (!(SDPattern.IsAllOnesConstant(n1) || (SDPattern.IsNullConstant(n1) && (n0 == n2))))
				return default;
		}
		else if (cc == CondCode.SETLT)
		{
			// (X <  0) ? A : 0
			// (X <  1) ? X : 0 <-- This is un-canonicalized signed min.
			if (!(SDPattern.IsNullConstant(n1) || (SDPattern.IsOneConstant(n1) && (n0 == n2))))
				return default;
		}
		else
			return default;
		// and (sra X, size(X)-1), A -> "and (srl X, C2), A" iff A is a single-bit
		// constant.
		var n2c = n2.mNode as ConstantSDNode;
		if ((n2c != null) && ((n2c.APIntValue & (n2c.APIntValue - 1)) == 0))
		{
			int shCt = (xType.Bits - n2c.APIntValue.LogBase2) - 1;
			if (!mTLI.ShouldAvoidTransformToShift(xType, shCt))
			{
				let shiftAmt = mDAG.GetShiftAmountConstant((uint64)shCt, xType, loc);
				var shift = mDAG.GetNode(ISD.SRL, loc, xType, n0, shiftAmt);
				AddToWorklist(shift.mNode);
				if (xType.BitsGT(aType))
				{
					shift = mDAG.GetNode(ISD.TRUNCATE, loc, aType, shift);
					AddToWorklist(shift.mNode);
				}
				if (cc == CondCode.SETGT)
					shift = mDAG.GetNot(loc, shift, aType);
				return mDAG.GetNode(ISD.AND, loc, aType, shift, n2);
			}
		}
		int shCt = xType.Bits - 1;
		if (mTLI.ShouldAvoidTransformToShift(xType, shCt))
			return default;
		let shiftAmt = mDAG.GetShiftAmountConstant((uint64)shCt, xType, loc);
		var shift = mDAG.GetNode(ISD.SRA, loc, xType, n0, shiftAmt);
		AddToWorklist(shift.mNode);
		if (xType.BitsGT(aType))
		{
			shift = mDAG.GetNode(ISD.TRUNCATE, loc, aType, shift);
			AddToWorklist(shift.mNode);
		}
		if (cc == CondCode.SETGT)
			shift = mDAG.GetNot(loc, shift, aType);
		return mDAG.GetNode(ISD.AND, loc, aType, shift, n2);
	}

	/// Fold select(cc, binop(), binop()) -> binop(select(), select()) etc.
	SDValue FoldSelectOfBinops(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		SDLoc loc = n;
		int32 binOpc = n1.Opcode;
		if (!mTLI.IsBinOp(binOpc) || (n2.Opcode != binOpc) || (n1.mResNo != n2.mResNo))
			return default;
		// The use checks are intentionally on SDNode because we may be dealing
		// with opcodes that produce more than one SDValue.
		// TODO: Do we really need to check N0 (the condition operand of the select)?
		//       But removing that clause could cause an infinite loop...
		if (!n0.mNode.HasOneUse || !n1.mNode.HasOneUse || !n2.mNode.HasOneUse)
			return default;
		// Binops may include opcodes that return multiple values, so all values
		// must be created/propagated from the newly created binops below.
		let opVTs = n1.mNode.mTypes;
		// Fold select(cond, binop(x, y), binop(z, y))
		//  --> binop(select(cond, x, z), y)
		if (n1[1] == n2[1])
		{
			let n10 = n1[0];
			let n20 = n2[0];
			let newSel = mDAG.GetSelect(loc, n10.Type, n0, n10, n20);
			let flags = n1.mNode.mFlags & n2.mNode.mFlags;
			let newBinOp = mDAG.GetNode(binOpc, loc, opVTs, SDValue[?](newSel, n1[1]), flags);
			return SDValue(newBinOp.mNode, n1.mResNo);
		}
		// Fold select(cond, binop(x, y), binop(x, z))
		//  --> binop(x, select(cond, y, z))
		if (n1[0] == n2[0])
		{
			let n11 = n1[1];
			let n21 = n2[1];
			// Second op VT might be different (e.g. shift amount type)
			if (n11.Type == n21.Type)
			{
				let newSel = mDAG.GetSelect(loc, n11.Type, n0, n11, n21);
				let flags = n1.mNode.mFlags & n2.mNode.mFlags;
				let newBinOp = mDAG.GetNode(binOpc, loc, opVTs, SDValue[?](n1[0], newSel), flags);
				return SDValue(newBinOp.mNode, n1.mResNo);
			}
		}
		// TODO: Handle isCommutativeBinOp patterns as well?
		return default;
	}

	/// Transform (fneg/fabs (bitconvert x)) to avoid loading constant pool values.
	SDValue FoldSignChangeInBitcast(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		let isFabs = n.mOpcode == ISD.FABS;
		let isFree = isFabs ? mTLI.IsFAbsFree(type) : mTLI.IsFNegFree(type);
		if (isFree || (n0.Opcode != ISD.BITCAST) || !n0.HasOneUse)
			return default;
		var intValue = n0[0];
		let intVT = intValue.Type;
		// The operand to cast should be integer.
		if (!intVT.IsInteger || intVT.IsVector)
			return default;
		// (fneg (bitconvert x)) -> (bitconvert (xor x sign))
		// (fabs (bitconvert x)) -> (bitconvert (and x ~sign))
		APInt signMask = default;
		if (n0.Type.IsVector)
		{
			// For vector, create a sign mask (0x80...) or its inverse (for fabs,
			// 0x7f...) per element and splat it.
			signMask = APInt.SignedMin(n0.ScalarBits);
			if (isFabs)
				signMask = ~signMask;
			signMask = APInt.Splat(intVT.Bits, signMask);
		}
		else
		{
			// For scalar, just use the sign mask (0x80... or the inverse, 0x7f...)
			signMask = APInt.SignedMin(intVT.Bits);
			if (isFabs)
				signMask = ~signMask;
		}
		SDLoc loc = n0;
		intValue = mDAG.GetNode(isFabs ? ISD.AND : ISD.XOR, loc, intVT, intValue, mDAG.GetConstant(signMask, loc, intVT));
		AddToWorklist(intValue.mNode);
		return mDAG.GetBitcast(type, intValue);
	}

	/// Turn "(a cond b) ? 1.0f : 2.0f" into "load (tmp + ((a cond b) ? 0 : 4)"
	/// where "tmp" is a constant pool entry containing an array with 1.0 and 2.0
	/// in it. This may be a win when the constant is not otherwise available
	/// because it replaces two constant pool loads with one.
	SDValue ConvertSelectOfFPConstantsToLoadOffset(SDLoc loc, SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc)
	{
		var n2;
		var n3;
		if (!mTLI.ReduceSelectOfFPConstantLoads(n0.Type))
			return default;
		// If we are before legalize types, we want the other legalization to happen
		// first (for example, to avoid messing with soft float).
		let tv = n2.mNode as ConstantFPSDNode;
		let fv = n3.mNode as ConstantFPSDNode;
		let type = n2.Type;
		if ((tv == null) || (fv == null) || !mTLI.IsTypeLegal(type))
			return default;
		// If a constant can be materialized without loads, this does not make sense.
		if ((mTLI.GetOperationAction(ISD.ConstantFP, type) == .Legal) || mTLI.IsFPImmLegal(tv.APFValue) ||
			mTLI.IsFPImmLegal(fv.APFValue))
			return default;
		// If both constants have multiple uses, then we won't need to do an extra
		// load. The values are likely around in registers for other users.
		if (!tv.HasOneUse && !fv.HasOneUse)
			return default;
		Constant[?] elts = .(fv.mValue, tv.mValue);
		let fpTy = elts[0].mType;
		let td = mDAG.mDataLayout;
		// Create a ConstantArray of the two constants.
		let ca = mDAG.mContext.GetAggregate(mDAG.mContext.GetArray(fpTy, 2), elts);
		var cpIdx = mDAG.GetConstantPool(ca, mTLI.GetPointerTy(mDAG.mDataLayout), td.PreferredAlign(fpTy));
		let alignment = ((ConstantPoolSDNode)cpIdx.mNode).mAlign;
		// Get offsets to the 0 and 1 elements of the array, so we can select between
		// them.
		let zero = mDAG.GetIntPtrConstant(0, loc);
		int eltSize = (int)td.TypeAllocSize(elts[0].mType).mSize;
		let one = mDAG.GetIntPtrConstant((uint64)eltSize, fv);
		let cond = mDAG.GetSetCC(loc, GetSetCCResultType(n0.Type), n0, n1, cc);
		AddToWorklist(cond.mNode);
		let cstOffset = mDAG.GetSelect(loc, zero.Type, cond, one, zero);
		AddToWorklist(cstOffset.mNode);
		cpIdx = mDAG.GetNode(ISD.ADD, loc, cpIdx.Type, cpIdx, cstOffset);
		AddToWorklist(cpIdx.mNode);
		return mDAG.GetLoad(tv.GetType(0), loc, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), alignment);
	}

	/// Simplify an expression of the form (N0 cond N1) ? N2 : N3
	/// where 'cond' is the comparison specified by CC.
	SDValue SimplifySelectCC(SDLoc loc, SDValue n0, SDValue n1, SDValue n2, SDValue n3, CondCode cc, bool notExtCompare = false)
	{
		var cc;
		// (x ? y : y) -> y.
		if (n2 == n3)
			return n2;
		let cmpOpVT = n0.Type;
		let cmpResVT = GetSetCCResultType(cmpOpVT);
		let type = n2.Type;
		let n1c = n1.mNode as ConstantSDNode;
		var n2c = n2.mNode as ConstantSDNode;
		var n3c = n3.mNode as ConstantSDNode;
		// Determine if the condition we're dealing with is constant.
		var scc = mDAG.FoldSetCC(cmpResVT, n0, n1, cc, loc);
		if (scc.IsValid)
		{
			AddToWorklist(scc.mNode);
			if (let sccc = scc.mNode as ConstantSDNode)
			{
				// fold select_cc true, x, y -> x
				// fold select_cc false, x, y -> y
				return !sccc.IsZero ? n2 : n3;
			}
		}
		let v = ConvertSelectOfFPConstantsToLoadOffset(loc, n0, n1, n2, n3, cc);
		if (v.IsValid)
			return v;
		let v = FoldSelectCCToShiftAnd(loc, n0, n1, n2, n3, cc);
		if (v.IsValid)
			return v;
		// fold (select_cc seteq (and x, y), 0, 0, A) -> (and (sra (shl x)) A)
		// where y is has a single bit set.
		// A plaintext description would be, we can turn the SELECT_CC into an AND
		// when the condition can be materialized as an all-ones register.  Any
		// single bit-test can be materialized as an all-ones register with
		// shift-left and shift-right-arith.
		if ((cc == CondCode.SETEQ) && (n0.mNode.mOpcode == ISD.AND) && (n0.mNode.GetType(0) == type) && SDPattern.IsNullConstant(n1) &&
			SDPattern.IsNullConstant(n2))
		{
			let andLHS = n0.mNode[0];
			let constAndRHS = n0.mNode[1].mNode as ConstantSDNode;
			if ((constAndRHS != null) && (constAndRHS.APIntValue.PopCount() == 1))
			{
				// Shift the tested bit over the sign bit.
				let andMask = constAndRHS.APIntValue;
				if (mTLI.ShouldFoldSelectWithSingleBitTest(type, andMask))
				{
					int shCt = andMask.Width - 1;
					let shlAmt = mDAG.GetShiftAmountConstant((uint64)andMask.CountLeadingZeros(), type, andLHS);
					let shl = mDAG.GetNode(ISD.SHL, n0, type, andLHS, shlAmt);
					// Now arithmetic right shift it all the way over, so the result is
					// either all-ones, or zero.
					let shrAmt = mDAG.GetShiftAmountConstant((uint64)shCt, type, shl);
					let shr = mDAG.GetNode(ISD.SRA, n0, type, shl, shrAmt);
					return mDAG.GetNode(ISD.AND, loc, type, shr, n3);
				}
			}
		}
		// fold select C, 16, 0 -> shl C, 4
		let fold = (n2c != null) && SDPattern.IsNullConstant(n3) && n2c.APIntValue.IsPowerOf2;
		let swap = (n3c != null) && SDPattern.IsNullConstant(n2) && n3c.APIntValue.IsPowerOf2;
		if ((fold || swap) && (mTLI.GetBooleanContents(cmpOpVT) == BooleanContent.ZeroOrOne) &&
			(!mLegalOperations || mTLI.IsOperationLegal(ISD.SETCC, cmpOpVT)) && mTLI.ConvertSelectOfConstantsToMath(type))
		{
			if (swap)
			{
				cc = cc.GetInverse(cmpOpVT);
				Swap!(n2c, n3c);
			}
			// If the caller doesn't want us to simplify this into a zext of a compare,
			// don't do it.
			if (notExtCompare && n2c.IsOne)
				return default;
			SDValue temp = default;
			SDValue scc = default;
			// zext (setcc n0, n1)
			if (mLegalTypes)
			{
				scc = mDAG.GetSetCC(loc, cmpResVT, n0, n1, cc);
				temp = mDAG.GetZExtOrTrunc(scc, n2, type);
			}
			else
			{
				scc = mDAG.GetSetCC(n0, MVT.i1, n0, n1, cc);
				temp = mDAG.GetNode(ISD.ZERO_EXTEND, n2, type, scc);
			}
			AddToWorklist(scc.mNode);
			AddToWorklist(temp.mNode);
			if (n2c.IsOne)
				return temp;
			let shCt = n2c.APIntValue.LogBase2;
			if (mTLI.ShouldAvoidTransformToShift(type, shCt))
				return default;
			// shl setcc result by log2 n2c
			return mDAG.GetNode(ISD.SHL, loc, n2.Type, temp, mDAG.GetShiftAmountConstant((uint64)shCt, n2.Type, temp));
		}
		// select_cc seteq X, 0, sizeof(X), ctlz(X) -> ctlz(X)
		// select_cc seteq X, 0, sizeof(X), ctlz_zero_undef(X) -> ctlz(X)
		// select_cc seteq X, 0, sizeof(X), cttz(X) -> cttz(X)
		// select_cc seteq X, 0, sizeof(X), cttz_zero_undef(X) -> cttz(X)
		// select_cc setne X, 0, ctlz(X), sizeof(X) -> ctlz(X)
		// select_cc setne X, 0, ctlz_zero_undef(X), sizeof(X) -> ctlz(X)
		// select_cc setne X, 0, cttz(X), sizeof(X) -> cttz(X)
		// select_cc setne X, 0, cttz_zero_undef(X), sizeof(X) -> cttz(X)
		if ((n1c != null) && n1c.IsZero && ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE)))
		{
			var valueOnZero = n2;
			var count = n3;
			// If the condition is NE instead of E, swap the operands.
			if (cc == CondCode.SETNE)
				Swap!(valueOnZero, count);
			// Check if the value on zero is a constant equal to the bits in the type.
			if (let valueOnZeroC = valueOnZero.mNode as ConstantSDNode)
			{
				if (valueOnZeroC.APIntValue == ((uint64)type.Bits))
				{
					// If the other operand is cttz/cttz_zero_undef of N0, and cttz is
					// legal, combine to just cttz.
					if (((count.Opcode == ISD.CTTZ) || (count.Opcode == ISD.CTTZ_ZERO_UNDEF)) && (n0 == count[0]) &&
						(!mLegalOperations || mTLI.IsOperationLegal(ISD.CTTZ, type)))
						return mDAG.GetNode(ISD.CTTZ, loc, type, n0);
					// If the other operand is ctlz/ctlz_zero_undef of N0, and ctlz is
					// legal, combine to just ctlz.
					if (((count.Opcode == ISD.CTLZ) || (count.Opcode == ISD.CTLZ_ZERO_UNDEF)) && (n0 == count[0]) &&
						(!mLegalOperations || mTLI.IsOperationLegal(ISD.CTLZ, type)))
						return mDAG.GetNode(ISD.CTLZ, loc, type, n0);
				}
			}
		}
		// Fold select_cc setgt X, -1, C, ~C -> xor (ashr X, BW-1), C
		// Fold select_cc setlt X, 0, C, ~C -> xor (ashr X, BW-1), ~C
		if (!notExtCompare && (n1c != null) && (n2c != null) && (n3c != null) && (n2c.APIntValue == ~n3c.APIntValue) && ((n1c.IsAllOnes &&
			(cc == CondCode.SETGT)) || (n1c.IsZero && (cc == CondCode.SETLT))) && !mTLI.ShouldAvoidTransformToShift(type, cmpOpVT.ScalarBits - 1))
		{
			let ashr = mDAG.GetNode(ISD.SRA, loc, cmpOpVT, n0, mDAG.GetShiftAmountConstant((uint64)(cmpOpVT.ScalarBits - 1), cmpOpVT, loc));
			return mDAG.GetNode(ISD.XOR, loc, type, mDAG.GetSExtOrTrunc(ashr, loc, type), mDAG.GetSExtOrTrunc((cc == CondCode.SETLT) ? n3 : n2, loc, type));
		}
		// Fold sign pattern select_cc setgt X, -1, 1, -1 -> or (ashr X, BW-1), 1
		if ((cc == CondCode.SETGT) && (n1c != null) && (n2c != null) && (n3c != null) && n1c.IsAllOnes && n2c.IsOne && n3c.IsAllOnes &&
			!mTLI.ShouldAvoidTransformToShift(cmpOpVT, cmpOpVT.ScalarBits - 1))
		{
			let ashr = mDAG.GetNode(ISD.SRA, loc, cmpOpVT, n0, mDAG.GetShiftAmountConstant((uint64)(cmpOpVT.ScalarBits - 1), cmpOpVT, loc));
			return mDAG.GetNode(ISD.OR, loc, type, mDAG.GetSExtOrTrunc(ashr, loc, type), mDAG.GetConstant(1, loc, type));
		}
		let s = PerformMinMaxFpToSatCombine(n0, n1, n2, n3, cc, mDAG);
		if (s.IsValid)
			return s;
		let s = PerformUMinFpToSatCombine(n0, n1, n2, n3, cc, mDAG);
		if (s.IsValid)
			return s;
		let abd = FoldSelectToABD(n0, n1, n2, n3, cc, loc);
		if (abd.IsValid)
			return abd;
		return default;
	}

	SDValue MatchMergedBFX(SDValue root, SelectionDAG dag, TargetLowering tli)
	{
		// Match a pattern such as:
		//  (X | (X >> C0) | (X >> C1) | ...) & Mask
		// This extracts contiguous parts of X and ORs them together before comparing.
		// We can optimize this so that we directly check (X & SomeMask) instead,
		// eliminating the shifts.
		let type = root.Type;
		// TODO: Support vectors?
		if (!type.IsScalarInteger || (root.Opcode != ISD.AND))
			return default;
		let n0 = root[0];
		var n1 = root[1];
		if ((n0.Opcode != ISD.OR) || !(n1.mNode is ConstantSDNode))
			return default;
		let rootMask = ((ConstantSDNode)n1.mNode).AsAPIntValue;
		SDValue src = default;
		bool IsSrc(SDValue v)
		{
			if (!src.IsValid)
			{
				src = v;
				return true;
			}
			return src == v;
		}
		let worklist = scope List<SDValue>()..Add(n0);
		var partsMask = APInt(type.Bits, 0);
		while (!worklist.IsEmpty)
		{
			let v = worklist.PopBack();
			if (!v.HasOneUse && (src.IsValid && (src != v)))
				return default;
			if (v.Opcode == ISD.OR)
			{
				worklist.Add(v[0]);
				worklist.Add(v[1]);
				continue;
			}
			if (v.Opcode == ISD.SRL)
			{
				let shiftSrc = v[0];
				var shiftAmt = v[1];
				if (!IsSrc(shiftSrc) || !(shiftAmt.mNode is ConstantSDNode))
					return default;
				let shiftAmtVal = ((ConstantSDNode)shiftAmt.mNode).AsZExtValue;
				if (shiftAmtVal > (uint64)rootMask.Width)
					return default;
				partsMask |= (rootMask << ((int)shiftAmtVal));
				continue;
			}
			if (IsSrc(v))
			{
				partsMask |= rootMask;
				continue;
			}
			return default;
		}
		if (!src.IsValid)
			return default;
		SDLoc loc = root;
		return dag.GetNode(ISD.AND, loc, type, SDValue[?](src, dag.GetConstant(partsMask, loc, type)));
	}

	/// This is a stub for TargetLowering::SimplifySetCC.
	SDValue SimplifySetCC(EVT type, SDValue n0, SDValue n1, CondCode cond, SDLoc loc, bool foldBooleans)
	{
		let dagCombineInfo = scope DAGCombinerInfo(mDAG, mLevel, false, this);
		let c = mTLI.SimplifySetCC(type, n0, n1, cond, foldBooleans, dagCombineInfo, loc);
		if (c.IsValid)
			return c;
		if (cond.IsIntEquality && (n0.Opcode == ISD.AND) && SDPattern.IsNullConstant(n1))
		{
			let res = MatchMergedBFX(n0, mDAG, mTLI);
			if (res.IsValid)
				return mDAG.GetSetCC(loc, type, res, n1, cond);
		}
		return default;
	}
}
