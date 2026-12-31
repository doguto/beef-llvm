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
	SDValue VisitBRCOND(SDNode n)
	{
		let chain = n[0];
		let n1 = n[1];
		let n2 = n[2];
		// BRCOND(FREEZE(cond)) is equivalent to BRCOND(cond) (both are
		// nondeterministic jumps).
		if ((n1.mNode.mOpcode == ISD.FREEZE) && n1.HasOneUse)
			return mDAG.GetNode(ISD.BRCOND, n, MVT.Other, chain, n1.mNode[0], n2, n.mFlags);
		// Variant of the previous fold where there is a SETCC in between:
		//   BRCOND(SETCC(FREEZE(X), CONST, Cond))
		// =>
		//   BRCOND(FREEZE(SETCC(X, CONST, Cond)))
		// =>
		//   BRCOND(SETCC(X, CONST, Cond))
		// This is correct if FREEZE(X) has one use and SETCC(FREEZE(X), CONST, Cond)
		// isn't equivalent to true or false.
		// For example, SETCC(FREEZE(X), -128, SETULT) cannot be folded to
		// FREEZE(SETCC(X, -128, SETULT)) because X can be poison.
		if ((n1.mNode.mOpcode == ISD.SETCC) && n1.HasOneUse)
		{
			var s0 = n1.mNode[0];
			var s1 = n1.mNode[1];
			let cond = ((CondCodeSDNode)n1.mNode[2].mNode).mCondition;
			let s0c = s0.mNode as ConstantSDNode;
			let s1c = s1.mNode as ConstantSDNode;
			var updated = false;
			// Is 'X Cond C' always true or false?
			bool IsAlwaysTrueOrFalse(CondCode cond, ConstantSDNode c)
			{
				let falseValue = ((cond == CondCode.SETULT) && c.IsZero) || ((cond == CondCode.SETLT) && c.IsMinSignedValue) || ((cond == CondCode.SETUGT) &&
					c.IsAllOnes) || ((cond == CondCode.SETGT) && c.IsMaxSignedValue);
				let trueValue = ((cond == CondCode.SETULE) && c.IsAllOnes) || ((cond == CondCode.SETLE) && c.IsMaxSignedValue) || ((cond == CondCode.SETUGE) &&
					c.IsZero) || ((cond == CondCode.SETGE) && c.IsMinSignedValue);
				return trueValue || falseValue;
			}
			if ((s0.mNode.mOpcode == ISD.FREEZE) && s0.HasOneUse && (s1c != null))
			{
				if (!IsAlwaysTrueOrFalse(cond, s1c))
				{
					s0 = s0.mNode[0];
					updated = true;
				}
			}
			if ((s1.mNode.mOpcode == ISD.FREEZE) && s1.HasOneUse && (s0c != null))
			{
				if (!IsAlwaysTrueOrFalse(cond.Swapped, s0c))
				{
					s1 = s1.mNode[0];
					updated = true;
				}
			}
			if (updated)
				return mDAG.GetNode(ISD.BRCOND, n, MVT.Other, chain, mDAG.GetSetCC(n1, n1.mNode.GetType(0), s0, s1, cond), n2, n.mFlags);
		}
		// If N is a constant we could fold this into a fallthrough or unconditional
		// branch. However that doesn't happen very often in normal code, because
		// Instcombine/SimplifyCFG should have handled the available opportunities.
		// If we did this folding here, it would be necessary to update the
		// MachineBasicBlock CFG, which is awkward.
		// fold a brcond with a setcc condition into a BR_CC node if BR_CC is legal
		// on the target, also copy fast math flags.
		if ((n1.Opcode == ISD.SETCC) && mTLI.IsOperationLegalOrCustom(ISD.BR_CC, n1[0].Type))
			return mDAG.GetNode(ISD.BR_CC, n, MVT.Other, chain, n1[2], n1[0], n1[1], n2, n1.mNode.mFlags);
		if (n1.HasOneUse)
		{
			// rebuildSetCC calls visitXor which may change the Chain when there is a
			// STRICT_FSETCC/STRICT_FSETCCS involved. Use a handle to track changes.
			let chainHandle = scope HandleSDNode(chain);
			let newN1 = RebuildSetCC(n1);
			if (newN1.IsValid)
				return mDAG.GetNode(ISD.BRCOND, n, MVT.Other, chainHandle.Value, newN1, n2, n.mFlags);
		}
		return default;
	}

	SDValue RebuildSetCC(SDValue n)
	{
		var n;
		if ((n.Opcode == ISD.SRL) || ((n.Opcode == ISD.TRUNCATE) && (n[0].HasOneUse && (n[0].Opcode == ISD.SRL))))
		{
			// Look pass the truncate.
			if (n.Opcode == ISD.TRUNCATE)
				n = n[0];
			// Match this pattern so that we can generate simpler code:
			//   %a = ...
			//   %b = and i32 %a, 2
			//   %c = srl i32 %b, 1
			//   brcond i32 %c ...
			// into
			//   %a = ...
			//   %b = and i32 %a, 2
			//   %c = setcc eq %b, 0
			//   brcond %c ...
			// This applies only when the AND constant value has one bit set and the
			// SRL constant is equal to the log2 of the AND constant. The back-end is
			// smart enough to convert the result into a TEST/JMP sequence.
			let op0 = n[0];
			let op1 = n[1];
			if ((op0.Opcode == ISD.AND) && (op1.Opcode == ISD.Constant))
			{
				let andOp1 = op0[1];
				if (andOp1.Opcode == ISD.Constant)
				{
					let andConst = andOp1.mNode.AsAPIntValue;
					if (andConst.IsPowerOf2 && (op1.mNode.AsAPIntValue == ((uint64)andConst.LogBase2)))
					{
						SDLoc loc = n;
						return mDAG.GetSetCC(loc, GetSetCCResultType(op0.Type), op0, mDAG.GetConstant(0, loc, op0.Type), CondCode.SETNE);
					}
				}
			}
		}
		// Transform (brcond (xor x, y)) -> (brcond (setcc, x, y, ne))
		// Transform (brcond (xor (xor x, y), -1)) -> (brcond (setcc, x, y, eq))
		if (n.Opcode == ISD.XOR)
		{
			// Because we may call this on a speculatively constructed
			// SimplifiedSetCC Node, we need to simplify this node first.
			// Ideally this should be folded into SimplifySetCC and not
			// here. For now, grab a handle to N so we don't lose it from
			// replacements interal to the visit.
			let xorHandle = scope HandleSDNode(n);
			while (n.Opcode == ISD.XOR)
			{
				let tmp = VisitXOR(n.mNode);
				// No simplification done.
				if (tmp.mNode == null)
					break;
				// Returning N is form in-visit replacement that may invalidated
				// N. Grab value from Handle.
				if (tmp.mNode == n.mNode)
					n = xorHandle.Value;
				else
					n = tmp;
			}
			if (n.Opcode != ISD.XOR)
				return n;
			var op0 = n.mNode[0];
			var op1 = n.mNode[1];
			if ((op0.Opcode != ISD.SETCC) && (op1.Opcode != ISD.SETCC))
			{
				var equal = false;
				// (brcond (xor (xor x, y), -1)) -> (brcond (setcc x, y, eq))
				if (SDPattern.IsBitwiseNot(n) && op0.HasOneUse && (op0.Opcode == ISD.XOR) && (op0.Type == MVT.i1))
				{
					n = op0;
					op0 = n.mNode[0];
					op1 = n.mNode[1];
					equal = true;
				}
				var setCCVT = n.Type;
				if (mLegalTypes)
					setCCVT = GetSetCCResultType(setCCVT);
				// Replace the uses of XOR with SETCC. Note, avoid this transformation if
				// it would introduce illegal operations post-legalization as this can
				// result in infinite looping between converting xor->setcc here, and
				// expanding setcc->xor in LegalizeSetCCCondCode if requested.
				let cc = equal ? CondCode.SETEQ : CondCode.SETNE;
				if (!mLegalOperations || mTLI.IsCondCodeLegal(cc, op0.SimpleType))
					return mDAG.GetSetCC(n, setCCVT, op0, op1, cc);
			}
		}
		return default;
	}

	/// Operand List for BR_CC: Chain, CondCC, CondLHS, CondRHS, DestBB.
	SDValue VisitBRCC(SDNode n)
	{
		let cc = (CondCodeSDNode)n[1].mNode;
		let condLHS = n[2];
		let condRHS = n[3];
		// If N is a constant we could fold this into a fallthrough or unconditional
		// branch. However that doesn't happen very often in normal code, because
		// Instcombine/SimplifyCFG should have handled the available opportunities.
		// If we did this folding here, it would be necessary to update the
		// MachineBasicBlock CFG, which is awkward.
		// Use SimplifySetCC to simplify SETCC's.
		let simp = SimplifySetCC(GetSetCCResultType(condLHS.Type), condLHS, condRHS, cc.mCondition, n, false);
		if (simp.mNode != null)
			AddToWorklist(simp.mNode);
		// fold to a simpler setcc
		if ((simp.mNode != null) && (simp.Opcode == ISD.SETCC))
			return mDAG.GetNode(ISD.BR_CC, n, MVT.Other, n[0], simp[2], simp[0], simp[1], n[4]);
		return default;
	}
}
