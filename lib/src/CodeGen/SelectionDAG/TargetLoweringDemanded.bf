// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (simplification by the bits and elements that are needed)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// If the address is not even local to this DSO we will have to load it from
	/// a got and then add the offset.
	/// If the code is position independent we will have to add a base register.
	/// Otherwise we can do it.
	///  Optimization Methods
	/// If the specified instruction has a constant integer operand and there are
	/// bits set in that constant that are not demanded, then clear those bits and
	/// return true.
	public bool ShrinkDemandedConstant(SDValue op, APInt demandedBits, APInt demandedElts, ref TargetLoweringOpt tlo)
	{
		SDLoc loc = op;
		int32 opcode = op.Opcode;
		// Early-out if we've ended up calling an undemanded node, leave this to
		// constant folding.
		if (demandedBits.IsZero || demandedElts.IsZero)
			return false;
		// Do target-specific constant optimization.
		if (TargetShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo))
			return tlo.mNew.mNode != null;
		// FIXME: ISD::SELECT, ISD::SELECT_CC
		switch (opcode)
		{
		case ISD.XOR, ISD.AND, ISD.OR:
			let op1C = op[1].mNode as ConstantSDNode;
			if ((op1C == null) || op1C.IsOpaque)
				return false;
			// If this is a 'not' op, don't touch it because that's a canonical form.
			let c = op1C.APIntValue;
			if ((opcode == ISD.XOR) && demandedBits.IsSubsetOf(c))
				return false;
			if (!c.IsSubsetOf(demandedBits))
			{
				let type = op.Type;
				let newC = tlo.mDAG.GetConstant(demandedBits & c, loc, type);
				let newOp = tlo.mDAG.GetNode(opcode, loc, type, op[0], newC, op.mNode.mFlags);
				return tlo.CombineTo(op, newOp);
			}
		default:
			break;
		}
		return false;
	}

	public bool ShrinkDemandedConstant(SDValue op, APInt demandedBits, ref TargetLoweringOpt tlo)
	{
		let type = op.Type;
		let demandedElts = type.IsVector ? APInt.AllOnes(type.Count) : APInt(1, 1);
		return ShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo);
	}

	/// Convert x+y to (VT)((SmallVT)x+(SmallVT)y) if the casts are free.
	/// This uses isTruncateFree/isZExtFree and ANY_EXTEND for the widening cast,
	/// but it could be generalized for targets with other types of implicit
	/// widening casts.
	public bool ShrinkDemandedOp(SDValue op, int bitWidth, APInt demandedBits, ref TargetLoweringOpt tlo)
	{
		let type = op.Type;
		let dag = tlo.mDAG;
		SDLoc loc = op;
		// Early return, as this function cannot handle vector types.
		if (type.IsVector)
			return false;
		// Don't do this if the node has another user, which may require the
		// full value.
		if (!op.mNode.HasOneUse)
			return false;
		// Search for the smallest integer type with free casts to and from
		// Op's type. For expedience, just check power-of-2 integer types.
		let demandedSize = demandedBits.ActiveBits;
		for (var smallVTBits = MathExtras.PowerOf2Ceil(demandedSize); smallVTBits < bitWidth; smallVTBits = (int)MathExtras.NextPowerOf2((uint64)smallVTBits))
		{
			let smallVT = EVT.Integer(smallVTBits);
			if (IsTruncateFree(op.Type, smallVT) && IsZExtFree(smallVT, type))
			{
				// We found a type with free casts.
				// If the operation has the 'disjoint' flag, then the
				// operands on the new node are also disjoint.
				let flags = op.mNode.mFlags & .Disjoint;
				int32 opcode = op.Opcode;
				if (opcode == ISD.PTRADD)
				{
					// It isn't a ptradd anymore if it doesn't operate on the entire
					// pointer.
					opcode = ISD.ADD;
				}
				let x = dag.GetNode(opcode, loc, smallVT, dag.GetNode(ISD.TRUNCATE, loc, smallVT, op[0]), dag.GetNode(ISD.TRUNCATE, loc, smallVT, op[1]), flags);
				let z = dag.GetNode(ISD.ANY_EXTEND, loc, type, x);
				return tlo.CombineTo(op, z);
			}
		}
		return false;
	}

	public bool SimplifyDemandedBits(SDValue op, APInt demandedBits, DAGCombinerInfo dci)
	{
		let dag = dci.mDAG;
		var tlo = TargetLoweringOpt(dag, !dci.IsBeforeLegalize, !dci.IsBeforeLegalizeOps);
		KnownBits known = default;
		let simplified = SimplifyDemandedBits(op, demandedBits, ref known, ref tlo);
		if (simplified)
		{
			dci.AddToWorklist(op.mNode);
			dci.CommitTargetLoweringOpt(tlo);
		}
		return simplified;
	}

	public bool SimplifyDemandedBits(SDValue op, APInt demandedBits, APInt demandedElts, DAGCombinerInfo dci)
	{
		let dag = dci.mDAG;
		var tlo = TargetLoweringOpt(dag, !dci.IsBeforeLegalize, !dci.IsBeforeLegalizeOps);
		KnownBits known = default;
		let simplified = SimplifyDemandedBits(op, demandedBits, demandedElts, ref known, ref tlo);
		if (simplified)
		{
			dci.AddToWorklist(op.mNode);
			dci.CommitTargetLoweringOpt(tlo);
		}
		return simplified;
	}

	public bool SimplifyDemandedBits(SDValue op, APInt demandedBits, ref KnownBits known, ref TargetLoweringOpt tlo, int depth = 0, bool assumeSingleUse = false)
	{
		let type = op.Type;
		// Since the number of lanes in a scalable vector is unknown at compile time,
		// we track one bit which is implicitly broadcast to all lanes.  This means
		// that all lanes in a scalable vector are considered demanded.
		let demandedElts = type.IsFixedLengthVector ? APInt.AllOnes(type.Count) : APInt(1, 1);
		return SimplifyDemandedBits(op, demandedBits, demandedElts, ref known, ref tlo, depth, assumeSingleUse);
	}

	/// TODO: Under what circumstances can we create nodes? Constant folding?
	public SDValue SimplifyMultipleUseDemandedBits(SDValue op, APInt demandedBits, APInt demandedElts, SelectionDAG dag, int depth = 0)
	{
		var op;
		let type = op.Type;
		// Limit search depth.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		// Ignore UNDEFs.
		if (op.IsUndef)
			return default;
		// Not demanding any bits/elts from Op.
		if ((demandedBits.IsZero) || (demandedElts.IsZero))
			return dag.GetUndef(type);
		let isLE = !dag.mDataLayout.mBigEndian;
		let numElts = demandedElts.Width;
		let bitWidth = demandedBits.Width;
		KnownBits lhsKnown = default;
		KnownBits rhsKnown = default;
		switch (op.Opcode)
		{
		case ISD.BITCAST:
			if (type.IsScalableVector)
				return default;
			let src = SDPattern.PeekThroughBitcasts(op[0]);
			let srcVT = src.Type;
			let dstVT = op.Type;
			if (srcVT == dstVT)
				return src;
			int numSrcEltBits = srcVT.ScalarBits;
			int numDstEltBits = dstVT.ScalarBits;
			if (numSrcEltBits == numDstEltBits)
			{
				let v = SimplifyMultipleUseDemandedBits(src, demandedBits, demandedElts, dag, depth + 1);
				if (v.IsValid)
					return dag.GetBitcast(dstVT, v);
			}
			if (srcVT.IsVector && ((numDstEltBits % numSrcEltBits) == 0))
			{
				int scale = numDstEltBits / numSrcEltBits;
				let numSrcElts = srcVT.Count;
				var demandedSrcBits = APInt.Zero(numSrcEltBits);
				var demandedSrcElts = APInt.Zero(numSrcElts);
				for (int i < scale)
				{
					int eltOffset = isLE ? i : ((scale - 1) - i);
					int bitOffset = eltOffset * numSrcEltBits;
					let sub = demandedBits.Extract(numSrcEltBits, bitOffset);
					if (!sub.IsZero)
					{
						demandedSrcBits |= sub;
						for (int j < numElts)
						{
							if (demandedElts[j])
								demandedSrcElts.SetBit((j * scale) + i);
						}
					}
				}
				let v = SimplifyMultipleUseDemandedBits(src, demandedSrcBits, demandedSrcElts, dag, depth + 1);
				if (v.IsValid)
					return dag.GetBitcast(dstVT, v);
			}
			// TODO - bigendian once we have test coverage.
			if (isLE && ((numSrcEltBits % numDstEltBits) == 0))
			{
				int scale = numSrcEltBits / numDstEltBits;
				int numSrcElts = srcVT.IsVector ? srcVT.Count : 1;
				var demandedSrcBits = APInt.Zero(numSrcEltBits);
				var demandedSrcElts = APInt.Zero(numSrcElts);
				for (int i < numElts)
				{
					if (demandedElts[i])
					{
						int offset = (i % scale) * numDstEltBits;
						demandedSrcBits.InsertBits(demandedBits, offset);
						demandedSrcElts.SetBit(i / scale);
					}
				}
				let v = SimplifyMultipleUseDemandedBits(src, demandedSrcBits, demandedSrcElts, dag, depth + 1);
				if (v.IsValid)
					return dag.GetBitcast(dstVT, v);
			}
		case ISD.AND:
			lhsKnown = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			rhsKnown = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			// If all of the demanded bits are known 1 on one side, return the other.
			// These bits cannot contribute to the result of the 'and' in this
			// context.
			if (demandedBits.IsSubsetOf(lhsKnown.mZero | rhsKnown.mOne))
				return op[0];
			if (demandedBits.IsSubsetOf(rhsKnown.mZero | lhsKnown.mOne))
				return op[1];
		case ISD.OR:
			lhsKnown = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			rhsKnown = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			// If all of the demanded bits are known zero on one side, return the
			// other.  These bits cannot contribute to the result of the 'or' in this
			// context.
			if (demandedBits.IsSubsetOf(lhsKnown.mOne | rhsKnown.mZero))
				return op[0];
			if (demandedBits.IsSubsetOf(rhsKnown.mOne | lhsKnown.mZero))
				return op[1];
		case ISD.XOR:
			lhsKnown = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			rhsKnown = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			// If all of the demanded bits are known zero on one side, return the
			// other.
			if (demandedBits.IsSubsetOf(rhsKnown.mZero))
				return op[0];
			if (demandedBits.IsSubsetOf(lhsKnown.mZero))
				return op[1];
		case ISD.ADD:
			rhsKnown = dag.ComputeKnownBits(op[1], demandedElts, depth + 1);
			if (rhsKnown.IsZero)
				return op[0];
			lhsKnown = dag.ComputeKnownBits(op[0], demandedElts, depth + 1);
			if (lhsKnown.IsZero)
				return op[1];
		case ISD.SHL:
			// If we are only demanding sign bits then we can use the shift source
			// directly.
			let maxSA = dag.GetValidMaximumShiftAmount(op, demandedElts, depth + 1);
			if (maxSA.HasValue)
			{
				let op0 = op[0];
				let shAmt = maxSA.Value;
				let numSignBits = dag.ComputeNumSignBits(op0, demandedElts, depth + 1);
				int upperDemandedBits = bitWidth - demandedBits.CountTrailingZeros();
				if ((numSignBits > shAmt) && ((numSignBits - shAmt) >= upperDemandedBits))
					return op0;
			}
		case ISD.SRL:
			// If we are only demanding sign bits then we can use the shift source
			// directly.
			let maxSA = dag.GetValidMaximumShiftAmount(op, demandedElts, depth + 1);
			if (maxSA.HasValue)
			{
				let op0 = op[0];
				let shAmt = maxSA.Value;
				// Must already be signbits in DemandedBits bounds, and can't demand any
				// shifted in zeroes.
				if (demandedBits.CountLeadingZeros() >= shAmt)
				{
					let numSignBits = dag.ComputeNumSignBits(op0, demandedElts, depth + 1);
					if (demandedBits.CountTrailingZeros() >= (bitWidth - numSignBits))
						return op0;
				}
			}
		case ISD.SETCC:
			let op0 = op[0];
			let op1 = op[1];
			let cc = ((CondCodeSDNode)op[2].mNode).mCondition;
			// If (1) we only need the sign-bit, (2) the setcc operands are the same
			// width as the setcc result, and (3) the result of a setcc conforms to 0 or
			// -1, we may be able to bypass the setcc.
			if (demandedBits.IsSignedMin && (op0.ScalarBits == bitWidth) && (GetBooleanContents(op0.Type) == BooleanContent.ZeroOrNegativeOne))
			{
				// If we're testing X < 0, then this compare isn't needed - just use X!
				// FIXME: We're limiting to integer types here, but this should also work
				// if we don't care about FP signed-zero. The use of SETLT with FP means
				// that we don't care about NaNs.
				if ((cc == CondCode.SETLT) && op1.Type.IsInteger && (SDPattern.IsNullConstant(op1) || SDPattern.IsBuildVectorAllZeros(op1.mNode)))
					return op0;
			}
		case ISD.SIGN_EXTEND_INREG:
			// If none of the extended bits are demanded, eliminate the sextinreg.
			let op0 = op[0];
			let exVT = ((VTSDNode)op[1].mNode).mVT;
			int exBits = exVT.ScalarBits;
			if ((demandedBits.ActiveBits <= exBits) && ShouldRemoveRedundantExtend(op))
				return op0;
			// If the input is already sign extended, just drop the extension.
			let numSignBits = dag.ComputeNumSignBits(op0, demandedElts, depth + 1);
			if (numSignBits >= ((bitWidth - exBits) + 1))
				return op0;
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				return default;
			// If we only want the lowest element and none of extended bits, then we can
			// return the bitcasted source vector.
			let src = op[0];
			let srcVT = src.Type;
			let dstVT = op.Type;
			if (isLE && (demandedElts == 1) && (dstVT.Bits == srcVT.Bits) && (demandedBits.ActiveBits <= srcVT.ScalarBits))
				return dag.GetBitcast(dstVT, src);
		case ISD.INSERT_VECTOR_ELT:
			if (type.IsScalableVector)
				return default;
			// If we don't demand the inserted element, return the base vector.
			let vec = op[0];
			let cIdx = op[2].mNode as ConstantSDNode;
			let vecVT = vec.Type;
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)vecVT.Count) && !(demandedElts[(int)cIdx.ZExtValue]))
				return vec;
		case ISD.INSERT_SUBVECTOR:
			if (type.IsScalableVector)
				return default;
			let vec = op[0];
			let sub = op[1];
			let idx = op.GetConstantOperand(2);
			let numSubElts = sub.Type.Count;
			let demandedSubElts = demandedElts.Extract(numSubElts, (int)idx);
			// If we don't demand the inserted subvector, return the base vector.
			if (demandedSubElts.IsZero)
				return vec;
		case ISD.VECTOR_SHUFFLE:
			let shuffleMask = ((ShuffleVectorSDNode)op.mNode).Mask;
			// If all the demanded elts are from one operand and are inline,
			// then we can use the operand directly.
			var allUndef = true;
			var identityLHS = true;
			var identityRHS = true;
			for (int i < numElts)
			{
				let m = shuffleMask[i];
				if ((m < 0) || !demandedElts[i])
					continue;
				allUndef = false;
				identityLHS &= m == i;
				identityRHS &= (m - numElts) == i;
			}
			if (allUndef)
				return dag.GetUndef(op.Type);
			if (identityLHS)
				return op[0];
			if (identityRHS)
				return op[1];
		default:
			if (type.IsScalableVector)
				return default;
			if (op.Opcode >= ISD.BUILTIN_OP_END)
			{
				let v = SimplifyMultipleUseDemandedBitsForTargetNode(op, demandedBits, demandedElts, dag, depth);
				if (v.IsValid)
					return v;
			}
		}
		return default;
	}

	public SDValue SimplifyMultipleUseDemandedBits(SDValue op, APInt demandedBits, SelectionDAG dag, int depth = 0)
	{
		let type = op.Type;
		// Since the number of lanes in a scalable vector is unknown at compile time,
		// we track one bit which is implicitly broadcast to all lanes.  This means
		// that all lanes in a scalable vector are considered demanded.
		let demandedElts = type.IsFixedLengthVector ? APInt.AllOnes(type.Count) : APInt(1, 1);
		return SimplifyMultipleUseDemandedBits(op, demandedBits, demandedElts, dag, depth);
	}

	public SDValue SimplifyMultipleUseDemandedVectorElts(SDValue op, APInt demandedElts, SelectionDAG dag, int depth = 0)
	{
		let demandedBits = APInt.AllOnes(op.ScalarBits);
		return SimplifyMultipleUseDemandedBits(op, demandedBits, demandedElts, dag, depth);
	}

	/// Attempt to form ext(avgfloor(A, B)) from shr(add(ext(A), ext(B)), 1).
	///      or to form ext(avgceil(A, B)) from shr(add(ext(A), ext(B), 1), 1).
	public static SDValue CombineShiftToAVG(SDValue op, ref TargetLoweringOpt tlo, TargetLowering tli, APInt demandedBits, APInt demandedElts, int depth)
	{
		// Is the right shift using an immediate value of 1?
		let n1c = SDPattern.IsConstOrConstSplat(op[1], demandedElts);
		if ((n1c == null) || !n1c.IsOne)
			return default;
		// We are looking for an avgfloor
		// add(ext, ext)
		// or one of these as a avgceil
		// add(add(ext, ext), 1)
		// add(add(ext, 1), ext)
		// add(ext, add(ext, 1))
		let add = op[0];
		if (add.Opcode != ISD.ADD)
			return default;
		var extOpA = add[0];
		var extOpB = add[1];
		SDValue add2 = default;
		bool MatchOperands(SDValue op1, SDValue op2, SDValue op3, SDValue a)
		{
			ConstantSDNode constOp = null;
			if (((constOp = SDPattern.IsConstOrConstSplat(op2, demandedElts)) != null) && constOp.IsOne)
			{
				extOpA = op1;
				extOpB = op3;
				add2 = a;
				return true;
			}
			if (((constOp = SDPattern.IsConstOrConstSplat(op3, demandedElts)) != null) && constOp.IsOne)
			{
				extOpA = op1;
				extOpB = op2;
				add2 = a;
				return true;
			}
			return false;
		}
		let isCeil = ((extOpA.Opcode == ISD.ADD) && MatchOperands(extOpA[0], extOpA[1], extOpB, extOpA)) || ((extOpB.Opcode == ISD.ADD) &&
			MatchOperands(extOpB[0], extOpB[1], extOpA, extOpB));
		// If the shift is signed (sra):
		//  - Needs >= 2 sign bit for both operands.
		//  - Needs >= 2 zero bits.
		// If the shift is unsigned (srl):
		//  - Needs >= 1 zero bit for both operands.
		//  - Needs 1 demanded bit zero and >= 2 sign bits.
		let dag = tlo.mDAG;
		int32 shiftOpc = op.Opcode;
		var isSigned = false;
		int knownBits = 0;
		let numSignedA = dag.ComputeNumSignBits(extOpA, demandedElts, depth);
		let numSignedB = dag.ComputeNumSignBits(extOpB, demandedElts, depth);
		int numSigned = Math.Min(numSignedA, numSignedB) - 1;
		let numZeroA = dag.ComputeKnownBits(extOpA, demandedElts, depth).CountMinLeadingZeros;
		let numZeroB = dag.ComputeKnownBits(extOpB, demandedElts, depth).CountMinLeadingZeros;
		let numZero = Math.Min(numZeroA, numZeroB);
		switch (shiftOpc)
		{
		case ISD.SRA:
			if ((numZero >= 2) && (numSigned < numZero))
			{
				isSigned = false;
				knownBits = numZero;
				break;
			}
			if (numSigned >= 1)
			{
				isSigned = true;
				knownBits = numSigned;
				break;
			}
			return default;
		case ISD.SRL:
			if ((numZero >= 1) && (numSigned < numZero))
			{
				isSigned = false;
				knownBits = numZero;
				break;
			}
			if ((numSigned >= 1) && demandedBits.IsNegative == false)
			{
				isSigned = true;
				knownBits = numSigned;
				break;
			}
			return default;
		default:
			Runtime.FatalError("Unexpected ShiftOpc in combineShiftToAVG");
		}
		int32 avgOpc = isCeil ? (isSigned ? ISD.AVGCEILS : ISD.AVGCEILU) : (isSigned ? ISD.AVGFLOORS : ISD.AVGFLOORU);
		// Find the smallest power-2 type that is legal for this vector size and
		// operation, given the original type size and the number of known sign/zero
		// bits.
		let type = op.Type;
		let minWidth = Math.Max(type.ScalarBits - knownBits, 8);
		var nvt = EVT.Integer(MathExtras.PowerOf2Ceil(minWidth));
		if (nvt.ScalarBits > type.ScalarBits)
			return default;
		if (type.IsVector)
			nvt = EVT.Vector(nvt, type.Count);
		if (tlo.mLegalTypes && !tli.IsOperationLegal(avgOpc, nvt))
		{
			// If we could not transform, and (both) adds are nuw/nsw, we can use the
			// larger type size to do the transform.
			if (tlo.mLegalOperations && !tli.IsOperationLegal(avgOpc, type))
				return default;
			if (dag.WillNotOverflowAdd(isSigned, add[0], add[1]) && (!add2.IsValid || dag.WillNotOverflowAdd(isSigned, add2[0], add2[1])))
				nvt = type;
			else
				return default;
		}
		// Don't create a AVGFLOOR node with a scalar constant unless its legal as
		// this is likely to stop other folds (reassociation, value tracking etc.)
		if (!isCeil && !tli.IsOperationLegal(avgOpc, nvt) && ((extOpA.mNode is ConstantSDNode) || (extOpB.mNode is ConstantSDNode)))
			return default;
		SDLoc loc = op;
		let resultAVG = dag.GetNode(avgOpc, loc, nvt, dag.GetExtOrTrunc(isSigned, extOpA, loc, nvt), dag.GetExtOrTrunc(isSigned, extOpB, loc, nvt));
		return dag.GetExtOrTrunc(isSigned, resultAVG, loc, type);
	}

	/// Look at Op. At this point, we know that only the OriginalDemandedBits of the
	/// result of Op are ever used downstream. If we can use this information to
	/// simplify Op, create a new simplified DAG node and return true, returning the
	/// original and new nodes in Old and New. Otherwise, analyze the expression and
	/// return a mask of Known bits for the expression (used to simplify the
	/// caller).  The Known bits may only be accurate for those bits in the
	/// OriginalDemandedBits and OriginalDemandedElts.
	public bool SimplifyDemandedBits(SDValue op, APInt originalDemandedBits, APInt originalDemandedElts, ref KnownBits known, ref TargetLoweringOpt tlo, int depth = 0,
		bool assumeSingleUse = false)
	{
		var op;
		let bitWidth = originalDemandedBits.Width;
		// Don't know anything.
		known = KnownBits(bitWidth);
		let type = op.Type;
		let isLE = !tlo.mDAG.mDataLayout.mBigEndian;
		let numElts = originalDemandedElts.Width;
		var demandedBits = originalDemandedBits;
		var demandedElts = originalDemandedElts;
		SDLoc loc = op;
		// Undef operand.
		if (op.IsUndef)
			return false;
		// We can't simplify target constants.
		if (op.Opcode == ISD.TargetConstant)
			return false;
		if (op.Opcode == ISD.Constant)
		{
			// We know all of the bits for a constant!
			known = KnownBits.MakeConstant(op.mNode.AsAPIntValue);
			return false;
		}
		if (op.Opcode == ISD.ConstantFP)
		{
			// We know all of the bits for a floating point constant!
			known = KnownBits.MakeConstant(((ConstantFPSDNode)op.mNode).APFValue.mBits);
			return false;
		}
		// Other users may use these bits.
		var hasMultiUse = false;
		if (!assumeSingleUse && !op.mNode.HasOneUse)
		{
			if (depth >= SelectionDAG.cMaxRecursionDepth)
			{
				// Limit search depth.
				return false;
			}
			// Allow multiple uses, just set the DemandedBits/Elts to all bits.
			demandedBits = APInt.AllOnes(bitWidth);
			demandedElts = APInt.AllOnes(numElts);
			hasMultiUse = true;
		}
		else if ((originalDemandedBits.IsZero) || (originalDemandedElts.IsZero))
		{
			// Not demanding any bits/elts from Op.
			return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
		}
		else if (depth >= SelectionDAG.cMaxRecursionDepth)
		{
			// Limit search depth.
			return false;
		}
		KnownBits known2 = default;
		switch (op.Opcode)
		{
		case ISD.SCALAR_TO_VECTOR:
			if (type.IsScalableVector)
				return false;
			if (!demandedElts[0])
				return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
			KnownBits srcKnown = default;
			let src = op[0];
			int srcBitWidth = src.ScalarBits;
			let srcDemandedBits = demandedBits.ZExt(srcBitWidth);
			if (SimplifyDemandedBits(src, srcDemandedBits, ref srcKnown, ref tlo, depth + 1))
				return true;
			// Upper elements are undef, so only get the knownbits if we just demand
			// the bottom element.
			if (demandedElts == 1)
				known = srcKnown.AnyExtOrTrunc(bitWidth);
		case ISD.BUILD_VECTOR:
			known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
			return false;
		// Don't fall through, will infinitely loop.
		case ISD.SPLAT_VECTOR:
			let scl = op[0];
			let demandedSclBits = demandedBits.ZExtOrTrunc(scl.Bits);
			KnownBits knownScl = default;
			if (SimplifyDemandedBits(scl, demandedSclBits, ref knownScl, ref tlo, depth + 1))
				return true;
			// Implicitly truncate the bits to match the official semantics of
			// SPLAT_VECTOR.
			known = knownScl.Trunc(bitWidth);
		case ISD.LOAD:
			let ld = (LoadSDNode)op.mNode;
			if (GetTargetConstantFromLoad(ld) != null)
			{
				known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
				return false;
				// Don't fall through, will infinitely loop.
			}
			if (SDPattern.IsZExtLoad(op.mNode) && (op.mResNo == 0))
			{
				// If this is a ZEXTLoad and we are looking at the loaded value.
				let memVT = ld.mMemoryVT;
				int memBits = memVT.ScalarBits;
				known.mZero.SetBitsFrom(memBits);
				return false;
				// Don't fall through, will infinitely loop.
			}
		case ISD.INSERT_VECTOR_ELT:
			if (type.IsScalableVector)
				return false;
			let vec = op[0];
			let scl = op[1];
			let cIdx = op[2].mNode as ConstantSDNode;
			let vecVT = vec.Type;
			// If index isn't constant, assume we need all vector elements AND the
			// inserted element.
			var demandedVecElts = demandedElts;
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)vecVT.Count))
			{
				int idx = (int)cIdx.ZExtValue;
				demandedVecElts.ClearBit(idx);
				// Inserted element is not required.
				if (!demandedElts[idx])
					return tlo.CombineTo(op, vec);
			}
			KnownBits knownScl = default;
			int numSclBits = scl.ScalarBits;
			let demandedSclBits = demandedBits.ZExtOrTrunc(numSclBits);
			if (SimplifyDemandedBits(scl, demandedSclBits, ref knownScl, ref tlo, depth + 1))
				return true;
			known = knownScl.AnyExtOrTrunc(bitWidth);
			KnownBits knownVec = default;
			if (SimplifyDemandedBits(vec, demandedBits, demandedVecElts, ref knownVec, ref tlo, depth + 1))
				return true;
			if (!demandedVecElts.IsZero)
				known = known.IntersectWith(knownVec);
			return false;
		case ISD.INSERT_SUBVECTOR:
			if (type.IsScalableVector)
				return false;
			// Demand any elements from the subvector and the remainder from the src its
			// inserted into.
			let src = op[0];
			let sub = op[1];
			let idx = op.GetConstantOperand(2);
			let numSubElts = sub.Type.Count;
			let demandedSubElts = demandedElts.Extract(numSubElts, (int)idx);
			var demandedSrcElts = demandedElts;
			demandedSrcElts.ClearBits((int)idx, (int)(idx + (uint64)numSubElts));
			KnownBits knownSub = default;
			KnownBits knownSrc = default;
			if (SimplifyDemandedBits(sub, demandedBits, demandedSubElts, ref knownSub, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(src, demandedBits, demandedSrcElts, ref knownSrc, ref tlo, depth + 1))
				return true;
			known.SetAllConflict();
			if (!demandedSubElts.IsZero)
				known = known.IntersectWith(knownSub);
			if (!demandedSrcElts.IsZero)
				known = known.IntersectWith(knownSrc);
			// Attempt to avoid multi-use src if we don't need anything from it.
			if (!demandedBits.IsAllOnes || !demandedSubElts.IsAllOnes || !demandedSrcElts.IsAllOnes)
			{
				var newSub = SimplifyMultipleUseDemandedBits(sub, demandedBits, demandedSubElts, tlo.mDAG, depth + 1);
				var newSrc = SimplifyMultipleUseDemandedBits(src, demandedBits, demandedSrcElts, tlo.mDAG, depth + 1);
				if (newSub.IsValid || newSrc.IsValid)
				{
					newSub = newSub.IsValid ? newSub : sub;
					newSrc = newSrc.IsValid ? newSrc : src;
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, newSrc, newSub, op[2]);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.EXTRACT_SUBVECTOR:
			if (type.IsScalableVector)
				return false;
			// Offset the demanded elts by the subvector index.
			let src = op[0];
			if (src.Type.IsScalableVector)
				break;
			let idx = op.GetConstantOperand(1);
			let numSrcElts = src.Type.Count;
			let demandedSrcElts = demandedElts.ZExt(numSrcElts).Shl((int)idx);
			if (SimplifyDemandedBits(src, demandedBits, demandedSrcElts, ref known, ref tlo, depth + 1))
				return true;
			// Attempt to avoid multi-use src if we don't need anything from it.
			if (!demandedBits.IsAllOnes || !demandedSrcElts.IsAllOnes)
			{
				let demandedSrc = SimplifyMultipleUseDemandedBits(src, demandedBits, demandedSrcElts, tlo.mDAG, depth + 1);
				if (demandedSrc.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, demandedSrc, op[1]);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.CONCAT_VECTORS:
			if (type.IsScalableVector)
				return false;
			known.SetAllConflict();
			let subVT = op[0].Type;
			let numSubVecs = op.NumOperands;
			let numSubElts = subVT.Count;
			for (int i < numSubVecs)
			{
				let demandedSubElts = demandedElts.Extract(numSubElts, i * numSubElts);
				if (SimplifyDemandedBits(op[i], demandedBits, demandedSubElts, ref known2, ref tlo, depth + 1))
					return true;
				// Known bits are shared by every demanded subvector element.
				if (!demandedSubElts.IsZero)
					known = known.IntersectWith(known2);
			}
		case ISD.VECTOR_SHUFFLE:
			let shuffleMask = ((ShuffleVectorSDNode)op.mNode).Mask;
			// Collect demanded elements from shuffle operands..
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			if (!VectorUtils.GetShuffleDemandedElts(numElts, shuffleMask, demandedElts, ref demandedLHS, ref demandedRHS))
				break;
			if (!demandedLHS.IsZero || !demandedRHS.IsZero)
			{
				var op0 = op[0];
				var op1 = op[1];
				known.SetAllConflict();
				if (!demandedLHS.IsZero)
				{
					if (SimplifyDemandedBits(op0, demandedBits, demandedLHS, ref known2, ref tlo, depth + 1))
						return true;
					known = known.IntersectWith(known2);
				}
				if (!demandedRHS.IsZero)
				{
					if (SimplifyDemandedBits(op1, demandedBits, demandedRHS, ref known2, ref tlo, depth + 1))
						return true;
					known = known.IntersectWith(known2);
				}
				// Attempt to avoid multi-use ops if we don't need anything from them.
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedBits, demandedLHS, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op1, demandedBits, demandedRHS, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					op0 = demandedOp0.IsValid ? demandedOp0 : op0;
					op1 = demandedOp1.IsValid ? demandedOp1 : op1;
					let newOp = tlo.mDAG.GetVectorShuffle(type, loc, op0, op1, shuffleMask);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.AND:
			var op0 = op[0];
			var op1 = op[1];
			// If the RHS is a constant, check to see if the LHS would be zero without
			// using the bits from the RHS.  Below, we use knowledge about the RHS to
			// simplify the LHS, here we're using information from the LHS to simplify
			// the RHS.
			let rhsc = SDPattern.IsConstOrConstSplat(op1, demandedElts);
			if (rhsc != null)
			{
				// Do not increment Depth here; that can cause an infinite loop.
				let lhsKnown = tlo.mDAG.ComputeKnownBits(op0, demandedElts, depth);
				// If the LHS already has zeros where RHSC does, this 'and' is dead.
				if ((lhsKnown.mZero & demandedBits) == (~rhsc.APIntValue & demandedBits))
					return tlo.CombineTo(op, op0);
				// If any of the set bits in the RHS are known zero on the LHS, shrink
				// the constant.
				if (ShrinkDemandedConstant(op, ~lhsKnown.mZero & demandedBits, demandedElts, ref tlo))
					return true;
				// Bitwise-not (xor X, -1) is a special case: we don't usually shrink its
				// constant, but if this 'and' is only clearing bits that were just set by
				// the xor, then this 'and' can be eliminated by shrinking the mask of
				// the xor. For example, for a 32-bit X:
				// and (xor (srl X, 31), -1), 1 --> xor (srl X, 31), 1
				if (SDPattern.IsBitwiseNot(op0) && op0.HasOneUse && (lhsKnown.mOne == ~rhsc.APIntValue))
				{
					let xor = tlo.mDAG.GetNode(ISD.XOR, loc, type, op0[0], op1);
					return tlo.CombineTo(op, xor);
				}
			}
			// AND(INSERT_SUBVECTOR(C,X,I),M) -> INSERT_SUBVECTOR(AND(C,M),X,I)
			// iff 'C' is Undef/Constant and AND(X,M) == X (for DemandedBits).
			if ((op0.Opcode == ISD.INSERT_SUBVECTOR) && !type.IsScalableVector && (op0[0].IsUndef || SDPattern.IsBuildVectorOfConstants(op0[0].mNode)) &&
				op0.mNode.HasOneUse)
			{
				let numSubElts = op0[1].Type.Count;
				int subIdx = (int)op0.GetConstantOperand(2);
				let demandedSub = APInt.BitsSet(numElts, subIdx, subIdx + numSubElts);
				let knownSubMask = tlo.mDAG.ComputeKnownBits(op1, demandedSub & demandedElts, depth + 1);
				if (demandedBits.IsSubsetOf(knownSubMask.mOne))
				{
					let newAnd = tlo.mDAG.GetNode(ISD.AND, loc, type, op0[0], op1);
					let newInsert = tlo.mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, newAnd, op0[1], op0[2]);
					return tlo.CombineTo(op, newInsert);
				}
			}
			if (SimplifyDemandedBits(op1, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op0, ~known.mZero & demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// If all of the demanded bits are known one on one side, return the other.
			// These bits cannot contribute to the result of the 'and'.
			if (demandedBits.IsSubsetOf(known2.mZero | known.mOne))
				return tlo.CombineTo(op, op0);
			if (demandedBits.IsSubsetOf(known.mZero | known2.mOne))
				return tlo.CombineTo(op, op1);
			// If all of the demanded bits in the inputs are known zeros, return zero.
			if (demandedBits.IsSubsetOf(known.mZero | known2.mZero))
				return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, loc, type));
			// If the RHS is a constant, see if we can simplify it.
			if (ShrinkDemandedConstant(op, ~known2.mZero & demandedBits, demandedElts, ref tlo))
				return true;
			// If the operation can be done in a smaller type, do so.
			if (ShrinkDemandedOp(op, bitWidth, demandedBits, ref tlo))
				return true;
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedBits.IsAllOnes || !demandedElts.IsAllOnes)
			{
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op1, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					op0 = demandedOp0.IsValid ? demandedOp0 : op0;
					op1 = demandedOp1.IsValid ? demandedOp1 : op1;
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, op0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			known &= known2;
		case ISD.OR:
			var op0 = op[0];
			var op1 = op[1];
			if (SimplifyDemandedBits(op1, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
			{
				op.mNode.mFlags &= SDNodeFlags.Disjoint;
				return true;
			}
			if (SimplifyDemandedBits(op0, ~known.mOne & demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
			{
				op.mNode.mFlags &= SDNodeFlags.Disjoint;
				return true;
			}
			// If all of the demanded bits are known zero on one side, return the other.
			// These bits cannot contribute to the result of the 'or'.
			if (demandedBits.IsSubsetOf(known2.mOne | known.mZero))
				return tlo.CombineTo(op, op0);
			if (demandedBits.IsSubsetOf(known.mOne | known2.mZero))
				return tlo.CombineTo(op, op1);
			// If the RHS is a constant, see if we can simplify it.
			if (ShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo))
				return true;
			// If the operation can be done in a smaller type, do so.
			if (ShrinkDemandedOp(op, bitWidth, demandedBits, ref tlo))
				return true;
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedBits.IsAllOnes || !demandedElts.IsAllOnes)
			{
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op1, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					op0 = demandedOp0.IsValid ? demandedOp0 : op0;
					op1 = demandedOp1.IsValid ? demandedOp1 : op1;
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, op0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			// (or (and X, C1), (and (or X, Y), C2)) -> (or (and X, C1|C2), (and Y, C2))
			// TODO: Use SimplifyMultipleUseDemandedBits to peek through masks.
			if ((op0.Opcode == ISD.AND) && (op1.Opcode == ISD.AND) && op0.mNode.HasOneUse && op1.mNode.HasOneUse)
			{
				// Attempt to match all commutations - m_c_Or would've been useful!
				for (int i < 2)
				{
					let x = op[i][0];
					let c1 = op[i][1];
					let alt = op[1 - i][0];
					let c2 = op[1 - i][1];
					if (alt.Opcode == ISD.OR)
					{
						for (int j < 2)
						{
							if (x == alt[j])
							{
								let y = alt[1 - j];
								let c12 = tlo.mDAG.FoldConstantArithmetic(ISD.OR, loc, type, SDValue[?](c1, c2));
								if (c12.IsValid)
								{
									let maskX = tlo.mDAG.GetNode(ISD.AND, loc, type, x, c12);
									let maskY = tlo.mDAG.GetNode(ISD.AND, loc, type, y, c2);
									return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.OR, loc, type, maskX, maskY));
								}
							}
						}
					}
				}
			}
			known |= known2;
		case ISD.XOR:
			var op0 = op[0];
			var op1 = op[1];
			if (SimplifyDemandedBits(op1, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op0, demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// If all of the demanded bits are known zero on one side, return the other.
			// These bits cannot contribute to the result of the 'xor'.
			if (demandedBits.IsSubsetOf(known.mZero))
				return tlo.CombineTo(op, op0);
			if (demandedBits.IsSubsetOf(known2.mZero))
				return tlo.CombineTo(op, op1);
			// If the operation can be done in a smaller type, do so.
			if (ShrinkDemandedOp(op, bitWidth, demandedBits, ref tlo))
				return true;
			// If all of the unknown bits are known to be zero on one side or the other
			// turn this into an *inclusive* or.
			//    e.g. (A & C1)^(B & C2) -> (A & C1)|(B & C2) iff C1&C2 == 0
			if (demandedBits.IsSubsetOf(known.mZero | known2.mZero))
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.OR, loc, type, op0, op1));
			let c = SDPattern.IsConstOrConstSplat(op1, demandedElts);
			if (c != null)
			{
				// If one side is a constant, and all of the set bits in the constant are
				// also known set on the other side, turn this into an AND, as we know
				// the bits will be cleared.
				//    e.g. (X | C1) ^ C2 --> (X | C1) & ~C2 iff (C1&C2) == C2
				// NB: it is okay if more bits are known than are requested
				if (c.APIntValue == known2.mOne)
				{
					let andc = tlo.mDAG.GetConstant(~c.APIntValue & demandedBits, loc, type);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.AND, loc, type, op0, andc));
				}
				// If the RHS is a constant, see if we can change it. Don't alter a -1
				// constant because that's a 'not' op, and that is better for combining
				// and codegen.
				if (!c.IsAllOnes && demandedBits.IsSubsetOf(c.APIntValue))
				{
					// We're flipping all demanded bits. Flip the undemanded bits too.
					let newValue = tlo.mDAG.GetNot(loc, op0, type);
					return tlo.CombineTo(op, newValue);
				}
				int32 op0Opcode = op0.Opcode;
				if (((op0Opcode == ISD.SRL) || (op0Opcode == ISD.SHL)) && op0.HasOneUse)
				{
					let shiftC = SDPattern.IsConstOrConstSplat(op0[1], demandedElts);
					if (shiftC != null)
					{
						// Don't crash on an oversized shift. We can not guarantee that a
						// bogus shift has been simplified to undef.
						if (shiftC.APIntValue.ULt((uint64)bitWidth))
						{
							let shiftAmt = shiftC.ZExtValue;
							var ones = APInt.AllOnes(bitWidth);
							ones = (op0Opcode == ISD.SHL) ? ones.Shl((int)shiftAmt) : ones.LShr((int)shiftAmt);
							if (((demandedBits & c.APIntValue) == (demandedBits & ones)) && IsDesirableToCommuteXorWithShift(op.mNode))
							{
								// If the xor constant is a demanded mask, do a 'not' before the
								// shift:
								// xor (X << ShiftC), XorC --> (not X) << ShiftC
								// xor (X >> ShiftC), XorC --> (not X) >> ShiftC
								let not = tlo.mDAG.GetNot(loc, op0[0], type);
								return tlo.CombineTo(op, tlo.mDAG.GetNode(op0Opcode, loc, type, not, op0[1]));
							}
						}
					}
				}
			}
			// If we can't turn this into a 'not', try to shrink the constant.
			if ((c == null) || !c.IsAllOnes)
			{
				if (ShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo))
					return true;
			}
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedBits.IsAllOnes || !demandedElts.IsAllOnes)
			{
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op1, demandedBits, demandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					op0 = demandedOp0.IsValid ? demandedOp0 : op0;
					op1 = demandedOp1.IsValid ? demandedOp1 : op1;
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, op0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			known ^= known2;
		case ISD.SELECT:
			if (SimplifyDemandedBits(op[2], demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op[1], demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// If the operands are constants, see if we can simplify them.
			if (ShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo))
				return true;
			// Only known if known in both the LHS and RHS.
			known = known.IntersectWith(known2);
		case ISD.VSELECT:
			if (SimplifyDemandedBits(op[2], demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op[1], demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// Only known if known in both the LHS and RHS.
			known = known.IntersectWith(known2);
		case ISD.SELECT_CC:
			if (SimplifyDemandedBits(op[3], demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op[2], demandedBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// If the operands are constants, see if we can simplify them.
			if (ShrinkDemandedConstant(op, demandedBits, demandedElts, ref tlo))
				return true;
			// Only known if known in both the LHS and RHS.
			known = known.IntersectWith(known2);
		case ISD.SETCC:
			let op0 = op[0];
			let op1 = op[1];
			let cc = ((CondCodeSDNode)op[2].mNode).mCondition;
			// If (1) we only need the sign-bit, (2) the setcc operands are the same
			// width as the setcc result, and (3) the result of a setcc conforms to 0 or
			// -1, we may be able to bypass the setcc.
			if (demandedBits.IsSignedMin && (op0.ScalarBits == bitWidth) && (GetBooleanContents(op0.Type) == BooleanContent.ZeroOrNegativeOne))
			{
				// If we're testing X < 0, then this compare isn't needed - just use X!
				// FIXME: We're limiting to integer types here, but this should also work
				// if we don't care about FP signed-zero. The use of SETLT with FP means
				// that we don't care about NaNs.
				if ((cc == CondCode.SETLT) && op1.Type.IsInteger && (SDPattern.IsNullConstant(op1) || SDPattern.IsBuildVectorAllZeros(op1.mNode)))
					return tlo.CombineTo(op, op0);
				// TODO: Should we check for other forms of sign-bit comparisons?
				// Examples: X <= -1, X >= 0
			}
			if ((GetBooleanContents(op0.Type) == BooleanContent.ZeroOrOne) && (bitWidth > 1))
				known.mZero.SetBitsFrom(1);
		case ISD.SHL:
			let op0 = op[0];
			let op1 = op[1];
			let shiftVT = op1.Type;
			let knownSA = tlo.mDAG.GetValidShiftAmount(op, demandedElts, depth + 1);
			if (knownSA.HasValue)
			{
				let shAmt = knownSA.Value;
				if (shAmt == 0)
					return tlo.CombineTo(op, op0);
				// If this is ((X >>u C1) << ShAmt), see if we can simplify this into a
				// single shift.  We can do this if the bottom bits (which are shifted
				// out) are never demanded.
				// TODO - support non-uniform vector amounts.
				if (op0.Opcode == ISD.SRL)
				{
					if (!demandedBits.Intersects(APInt.LowBitsSet(bitWidth, shAmt)))
					{
						let innerSA = tlo.mDAG.GetValidShiftAmount(op0, demandedElts, depth + 2);
						if (innerSA.HasValue)
						{
							let c1 = innerSA.Value;
							int32 opc = ISD.SHL;
							int diff = shAmt - c1;
							if (diff < 0)
							{
								diff = -diff;
								opc = ISD.SRL;
							}
							let newSA = tlo.mDAG.GetConstant((uint64)diff, loc, shiftVT);
							return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, loc, type, op0[0], newSA));
						}
					}
				}
				// Convert (shl (anyext x, c)) to (anyext (shl x, c)) if the high bits
				// are not demanded. This will likely allow the anyext to be folded away.
				// TODO - support non-uniform vector amounts.
				if (op0.Opcode == ISD.ANY_EXTEND)
				{
					let innerOp = op0[0];
					let innerVT = innerOp.Type;
					int innerBits = innerVT.ScalarBits;
					if ((shAmt < innerBits) && (demandedBits.ActiveBits <= innerBits) && IsTypeDesirableForOp(ISD.SHL, innerVT))
					{
						let narrowShl = tlo.mDAG.GetNode(ISD.SHL, loc, innerVT, innerOp, tlo.mDAG.GetShiftAmountConstant((uint64)shAmt, innerVT, loc));
						return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.ANY_EXTEND, loc, type, narrowShl));
					}
					// Repeat the SHL optimization above in cases where an extension
					// intervenes: (shl (anyext (shr x, c1)), c2) to
					// (shl (anyext x), c2-c1).  This requires that the bottom c1 bits
					// aren't demanded (as above) and that the shifted upper c1 bits of
					// x aren't demanded.
					// TODO - support non-uniform vector amounts.
					if ((innerOp.Opcode == ISD.SRL) && op0.HasOneUse && innerOp.HasOneUse)
					{
						let sa2 = tlo.mDAG.GetValidShiftAmount(innerOp, demandedElts, depth + 2);
						if (sa2.HasValue)
						{
							let innerShAmt = sa2.Value;
							if ((innerShAmt < shAmt) && (innerShAmt < innerBits) && (demandedBits.ActiveBits <= ((innerBits - innerShAmt) + shAmt)) &&
								(demandedBits.CountTrailingZeros() >= shAmt))
							{
								let newSA = tlo.mDAG.GetConstant((uint64)(shAmt - innerShAmt), loc, shiftVT);
								let newExt = tlo.mDAG.GetNode(ISD.ANY_EXTEND, loc, type, innerOp[0]);
								return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SHL, loc, type, newExt, newSA));
							}
						}
					}
				}
				let inDemandedMask = demandedBits.LShr(shAmt);
				if (SimplifyDemandedBits(op0, inDemandedMask, demandedElts, ref known, ref tlo, depth + 1))
				{
					// Disable the nsw and nuw flags. We can no longer guarantee that we
					// won't wrap after simplification.
					op.mNode.mFlags &= SDNodeFlags.NoWrap;
					return true;
				}
				known <<= shAmt;
				// low bits known zero.
				known.mZero.SetLowBits(shAmt);
				// Attempt to avoid multi-use ops if we don't need anything from them.
				if (!inDemandedMask.IsAllOnes || !demandedElts.IsAllOnes)
				{
					let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, inDemandedMask, demandedElts, tlo.mDAG, depth + 1);
					if (demandedOp0.IsValid)
					{
						let newOp = tlo.mDAG.GetNode(ISD.SHL, loc, type, demandedOp0, op1);
						return tlo.CombineTo(op, newOp);
					}
				}
				// TODO: Can we merge this fold with the one below?
				// Try shrinking the operation as long as the shift amount will still be
				// in range.
				if ((shAmt < demandedBits.ActiveBits) && !type.IsVector && op.mNode.HasOneUse)
				{
					// Search for the smallest integer type with free casts to and from
					// Op's type. For expedience, just check power-of-2 integer types.
					let demandedSize = demandedBits.ActiveBits;
					for (var smallVTBits = MathExtras.PowerOf2Ceil(demandedSize); smallVTBits < bitWidth; smallVTBits = (int)MathExtras.NextPowerOf2((uint64)smallVTBits))
					{
						let smallVT = EVT.Integer(smallVTBits);
						if (IsNarrowingProfitable(op.mNode, type, smallVT) && IsTypeDesirableForOp(ISD.SHL, smallVT) && IsTruncateFree(type, smallVT) &&
							IsZExtFree(smallVT, type) && (!tlo.mLegalOperations || IsOperationLegal(ISD.SHL, smallVT)))
						{
							// We found a type with free casts.
							let narrowShl = tlo.mDAG.GetNode(ISD.SHL, loc, smallVT, tlo.mDAG.GetNode(ISD.TRUNCATE, loc, smallVT, op[0]),
								tlo.mDAG.GetShiftAmountConstant((uint64)shAmt, smallVT, loc));
							return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.ANY_EXTEND, loc, type, narrowShl));
						}
					}
				}
				// Narrow shift to lower half - similar to ShrinkDemandedOp.
				// (shl i64:x, K) -> (i64 zero_extend (shl (i32 (trunc i64:x)), K))
				// Only do this if we demand the upper half so the knownbits are correct.
				int halfWidth = bitWidth / 2;
				if (((bitWidth % 2) == 0) && !type.IsVector && (shAmt < halfWidth) && (demandedBits.CountLeadingOnes() >= halfWidth))
				{
					let halfVT = EVT.Integer(halfWidth);
					if (IsNarrowingProfitable(op.mNode, type, halfVT) && IsTypeDesirableForOp(ISD.SHL, halfVT) && IsTruncateFree(type, halfVT) &&
						IsZExtFree(halfVT, type) && (!tlo.mLegalOperations || IsOperationLegal(ISD.SHL, halfVT)))
					{
						// If we're demanding the upper bits at all, we must ensure
						// that the upper bits of the shift result are known to be zero,
						// which is equivalent to the narrow shift being NUW.
						let isNUW = known.CountMinLeadingZeros >= halfWidth;
						if (isNUW)
						{
							let isNSW = known.CountMinSignBits > halfWidth;
							SDNodeFlags flags = default;
							flags = flags.With(.NoSignedWrap, isNSW);
							flags = flags.With(.NoUnsignedWrap, isNUW);
							let newOp = tlo.mDAG.GetNode(ISD.TRUNCATE, loc, halfVT, op0);
							let newShiftAmt = tlo.mDAG.GetShiftAmountConstant((uint64)shAmt, halfVT, loc);
							let newShift = tlo.mDAG.GetNode(ISD.SHL, loc, halfVT, newOp, newShiftAmt, flags);
							let newExt = tlo.mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, newShift);
							return tlo.CombineTo(op, newExt);
						}
					}
				}
			}
			else
			{
				// This is a variable shift, so we can't shift the demand mask by a known
				// amount. But if we are not demanding high bits, then we are not
				// demanding those bits from the pre-shifted operand either.
				let ctlz = demandedBits.CountLeadingZeros();
				if (ctlz != 0)
				{
					let demandedFromOp = APInt.LowBitsSet(bitWidth, bitWidth - ctlz);
					if (SimplifyDemandedBits(op0, demandedFromOp, demandedElts, ref known, ref tlo, depth + 1))
					{
						// Disable the nsw and nuw flags. We can no longer guarantee that we
						// won't wrap after simplification.
						op.mNode.mFlags &= SDNodeFlags.NoWrap;
						return true;
					}
					known.ResetAll();
				}
			}
			// If we are only demanding sign bits then we can use the shift source
			// directly.
			let maxSA = tlo.mDAG.GetValidMaximumShiftAmount(op, demandedElts, depth + 1);
			if (maxSA.HasValue)
			{
				let shAmt = maxSA.Value;
				let numSignBits = tlo.mDAG.ComputeNumSignBits(op0, demandedElts, depth + 1);
				int upperDemandedBits = bitWidth - demandedBits.CountTrailingZeros();
				if ((numSignBits > shAmt) && ((numSignBits - shAmt) >= upperDemandedBits))
					return tlo.CombineTo(op, op0);
			}
		case ISD.SRL:
			let op0 = op[0];
			let op1 = op[1];
			let shiftVT = op1.Type;
			let knownSA = tlo.mDAG.GetValidShiftAmount(op, demandedElts, depth + 1);
			if (knownSA.HasValue)
			{
				let shAmt = knownSA.Value;
				if (shAmt == 0)
					return tlo.CombineTo(op, op0);
				// If this is ((X << C1) >>u ShAmt), see if we can simplify this into a
				// single shift.  We can do this if the top bits (which are shifted out)
				// are never demanded.
				// TODO - support non-uniform vector amounts.
				if (op0.Opcode == ISD.SHL)
				{
					if (!demandedBits.Intersects(APInt.HighBitsSet(bitWidth, shAmt)))
					{
						let innerSA = tlo.mDAG.GetValidShiftAmount(op0, demandedElts, depth + 2);
						if (innerSA.HasValue)
						{
							let c1 = innerSA.Value;
							int32 opc = ISD.SRL;
							int diff = shAmt - c1;
							if (diff < 0)
							{
								diff = -diff;
								opc = ISD.SHL;
							}
							let newSA = tlo.mDAG.GetConstant((uint64)diff, loc, shiftVT);
							return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, loc, type, op0[0], newSA));
						}
					}
				}
				// If this is (srl (sra X, C1), ShAmt), see if we can combine this into a
				// single sra. We can do this if the top bits are never demanded.
				if ((op0.Opcode == ISD.SRA) && op0.HasOneUse)
				{
					if (!demandedBits.Intersects(APInt.HighBitsSet(bitWidth, shAmt)))
					{
						let innerSA = tlo.mDAG.GetValidShiftAmount(op0, demandedElts, depth + 2);
						if (innerSA.HasValue)
						{
							let c1 = innerSA.Value;
							// Clamp the combined shift amount if it exceeds the bit width.
							let combined = Math.Min(c1 + shAmt, bitWidth - 1);
							let newSA = tlo.mDAG.GetConstant((uint64)combined, loc, shiftVT);
							return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRA, loc, type, op0[0], newSA));
						}
					}
				}
				var inDemandedMask = demandedBits << shAmt;
				// If the shift is exact, then it does demand the low bits (and knows that
				// they are zero).
				if (op.mNode.mFlags.Has(.Exact))
					inDemandedMask.SetLowBits(shAmt);
				// Narrow shift to lower half - similar to ShrinkDemandedOp.
				// (srl i64:x, K) -> (i64 zero_extend (srl (i32 (trunc i64:x)), K))
				if (((bitWidth % 2) == 0) && !type.IsVector)
				{
					let hiBits = APInt.HighBitsSet(bitWidth, bitWidth / 2);
					let halfVT = EVT.Integer(bitWidth / 2);
					if (IsNarrowingProfitable(op.mNode, type, halfVT) && IsTypeDesirableForOp(ISD.SRL, halfVT) && IsTruncateFree(type, halfVT) &&
						IsZExtFree(halfVT, type) && (!tlo.mLegalOperations || IsOperationLegal(ISD.SRL, halfVT)) &&
						((inDemandedMask.CountLeadingZeros() >= (bitWidth / 2)) || tlo.mDAG.MaskedValueIsZero(op0, hiBits)))
					{
						let newOp = tlo.mDAG.GetNode(ISD.TRUNCATE, loc, halfVT, op0);
						let newShiftAmt = tlo.mDAG.GetShiftAmountConstant((uint64)shAmt, halfVT, loc);
						let newShift = tlo.mDAG.GetNode(ISD.SRL, loc, halfVT, newOp, newShiftAmt);
						return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, newShift));
					}
				}
				// Compute the new bits that are at the top now.
				if (SimplifyDemandedBits(op0, inDemandedMask, demandedElts, ref known, ref tlo, depth + 1))
					return true;
				known >>= shAmt;
				// High bits known zero.
				known.mZero.SetHighBits(shAmt);
				// Attempt to avoid multi-use ops if we don't need anything from them.
				if (!inDemandedMask.IsAllOnes || !demandedElts.IsAllOnes)
				{
					let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, inDemandedMask, demandedElts, tlo.mDAG, depth + 1);
					if (demandedOp0.IsValid)
					{
						let newOp = tlo.mDAG.GetNode(ISD.SRL, loc, type, demandedOp0, op1);
						return tlo.CombineTo(op, newOp);
					}
				}
			}
			else
			{
				// Use generic knownbits computation as it has support for non-uniform
				// shift amounts.
				known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
			}
			// If we are only demanding sign bits then we can use the shift source
			// directly.
			let maxSA = tlo.mDAG.GetValidMaximumShiftAmount(op, demandedElts, depth + 1);
			if (maxSA.HasValue)
			{
				let shAmt = maxSA.Value;
				// Must already be signbits in DemandedBits bounds, and can't demand any
				// shifted in zeroes.
				if (demandedBits.CountLeadingZeros() >= shAmt)
				{
					let numSignBits = tlo.mDAG.ComputeNumSignBits(op0, demandedElts, depth + 1);
					if (demandedBits.CountTrailingZeros() >= (bitWidth - numSignBits))
						return tlo.CombineTo(op, op0);
				}
			}
			// Try to match AVG patterns (after shift simplification).
			let avg = CombineShiftToAVG(op, ref tlo, this, demandedBits, demandedElts, depth + 1);
			if (avg.IsValid)
				return tlo.CombineTo(op, avg);
		case ISD.SRA:
			let op0 = op[0];
			let op1 = op[1];
			let shiftVT = op1.Type;
			// If we only want bits that already match the signbit then we don't need
			// to shift.
			int numHiDemandedBits = bitWidth - demandedBits.CountTrailingZeros();
			if (tlo.mDAG.ComputeNumSignBits(op0, demandedElts, depth + 1) >= numHiDemandedBits)
				return tlo.CombineTo(op, op0);
			// If this is an arithmetic shift right and only the low-bit is set, we can
			// always convert this into a logical shr, even if the shift amount is
			// variable.  The low bit of the shift cannot be an input sign bit unless
			// the shift amount is >= the size of the datatype, which is undefined.
			if (demandedBits.IsOne)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRL, loc, type, op0, op1));
			let knownSA = tlo.mDAG.GetValidShiftAmount(op, demandedElts, depth + 1);
			if (knownSA.HasValue)
			{
				let shAmt = knownSA.Value;
				if (shAmt == 0)
					return tlo.CombineTo(op, op0);
				// fold (sra (shl x, c1), c1) -> sext_inreg for some c1 and target
				// supports sext_inreg.
				if (op0.Opcode == ISD.SHL)
				{
					let innerSA = tlo.mDAG.GetValidShiftAmount(op0, demandedElts, depth + 2);
					if (innerSA.HasValue)
					{
						int lowBits = bitWidth - shAmt;
						let extVT = type.ChangeElementType(EVT.Integer(lowBits));
						if (innerSA.Value == shAmt)
						{
							if (!tlo.mLegalOperations || (GetOperationAction(ISD.SIGN_EXTEND_INREG, extVT) == LegalizeAction.Legal))
								return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, op0[0], tlo.mDAG.GetValueType(extVT)));
							// Even if we can't convert to sext_inreg, we might be able to
							// remove this shift pair if the input is already sign extended.
							let numSignBits = tlo.mDAG.ComputeNumSignBits(op0[0], demandedElts);
							if (numSignBits > shAmt)
								return tlo.CombineTo(op, op0[0]);
						}
					}
				}
				var inDemandedMask = demandedBits << shAmt;
				// If the shift is exact, then it does demand the low bits (and knows that
				// they are zero).
				if (op.mNode.mFlags.Has(.Exact))
					inDemandedMask.SetLowBits(shAmt);
				// If any of the demanded bits are produced by the sign extension, we also
				// demand the input sign bit.
				if (demandedBits.CountLeadingZeros() < shAmt)
					inDemandedMask.SetSignBit();
				if (SimplifyDemandedBits(op0, inDemandedMask, demandedElts, ref known, ref tlo, depth + 1))
					return true;
				known >>= shAmt;
				// If the input sign bit is known to be zero, or if none of the top bits
				// are demanded, turn this into an unsigned shift right.
				if (known.mZero[(bitWidth - shAmt) - 1] || (demandedBits.CountLeadingZeros() >= shAmt))
				{
					SDNodeFlags flags = default;
					flags = flags.With(.Exact, op.mNode.mFlags.Has(.Exact));
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRL, loc, type, op0, op1, flags));
				}
				int log2 = demandedBits.ExactLogBase2;
				if (log2 >= 0)
				{
					// The bit must come from the sign.
					let newSA = tlo.mDAG.GetConstant((uint64)((bitWidth - 1) - log2), loc, shiftVT);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRL, loc, type, op0, newSA));
				}
				if (known.mOne[(bitWidth - shAmt) - 1])
					known.mOne.SetHighBits(shAmt);
				// Attempt to avoid multi-use ops if we don't need anything from them.
				if (!inDemandedMask.IsAllOnes || !demandedElts.IsAllOnes)
				{
					let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, inDemandedMask, demandedElts, tlo.mDAG, depth + 1);
					if (demandedOp0.IsValid)
					{
						let newOp = tlo.mDAG.GetNode(ISD.SRA, loc, type, demandedOp0, op1);
						return tlo.CombineTo(op, newOp);
					}
				}
			}
			// Try to match AVG patterns (after shift simplification).
			let avg = CombineShiftToAVG(op, ref tlo, this, demandedBits, demandedElts, depth + 1);
			if (avg.IsValid)
				return tlo.CombineTo(op, avg);
		case ISD.FSHL, ISD.FSHR:
			let op0 = op[0];
			let op1 = op[1];
			let op2 = op[2];
			let isFSHL = op.Opcode == ISD.FSHL;
			let sa = SDPattern.IsConstOrConstSplat(op2, demandedElts);
			if (sa != null)
			{
				int amt = (int)sa.APIntValue.URem((uint64)bitWidth);
				// For fshl, 0-shift returns the 1st arg.
				// For fshr, 0-shift returns the 2nd arg.
				if (amt == 0)
				{
					if (SimplifyDemandedBits(isFSHL ? op0 : op1, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
						return true;
					break;
				}
				// fshl: (Op0 << Amt) | (Op1 >> (BW - Amt))
				// fshr: (Op0 << (BW - Amt)) | (Op1 >> Amt)
				let demanded0 = demandedBits.LShr(isFSHL ? amt : (bitWidth - amt));
				let demanded1 = demandedBits << (isFSHL ? (bitWidth - amt) : amt);
				if (SimplifyDemandedBits(op0, demanded0, demandedElts, ref known2, ref tlo, depth + 1))
					return true;
				if (SimplifyDemandedBits(op1, demanded1, demandedElts, ref known, ref tlo, depth + 1))
					return true;
				known2 <<= (isFSHL ? amt : (bitWidth - amt));
				known >>= (isFSHL ? (bitWidth - amt) : amt);
				known = known.UnionWith(known2);
				// Attempt to avoid multi-use ops if we don't need anything from them.
				if (!demanded0.IsAllOnes || !demanded1.IsAllOnes || !demandedElts.IsAllOnes)
				{
					var demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demanded0, demandedElts, tlo.mDAG, depth + 1);
					var demandedOp1 = SimplifyMultipleUseDemandedBits(op1, demanded1, demandedElts, tlo.mDAG, depth + 1);
					if (demandedOp0.IsValid || demandedOp1.IsValid)
					{
						demandedOp0 = demandedOp0.IsValid ? demandedOp0 : op0;
						demandedOp1 = demandedOp1.IsValid ? demandedOp1 : op1;
						let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, demandedOp0, demandedOp1, op2);
						return tlo.CombineTo(op, newOp);
					}
				}
			}
			// For pow-2 bitwidths we only demand the bottom modulo amt bits.
			if (MathExtras.IsPowerOf2((uint32)bitWidth))
			{
				let demandedAmtBits = APInt(op2.ScalarBits, (uint64)(bitWidth - 1));
				if (SimplifyDemandedBits(op2, demandedAmtBits, demandedElts, ref known2, ref tlo, depth + 1))
					return true;
			}
		case ISD.ROTL, ISD.ROTR:
			let op0 = op[0];
			var op1 = op[1];
			let isROTL = op.Opcode == ISD.ROTL;
			// If we're rotating an 0/-1 value, then it stays an 0/-1 value.
			if (bitWidth == tlo.mDAG.ComputeNumSignBits(op0, demandedElts, depth + 1))
				return tlo.CombineTo(op, op0);
			let sa = SDPattern.IsConstOrConstSplat(op1, demandedElts);
			if (sa != null)
			{
				int amt = (int)sa.APIntValue.URem((uint64)bitWidth);
				int revAmt = bitWidth - amt;
				// rotl: (Op0 << Amt) | (Op0 >> (BW - Amt))
				// rotr: (Op0 << (BW - Amt)) | (Op0 >> Amt)
				let demanded0 = demandedBits.RotR(isROTL ? amt : revAmt);
				if (SimplifyDemandedBits(op0, demanded0, demandedElts, ref known2, ref tlo, depth + 1))
					return true;
				// rot*(x, 0) --> x
				if (amt == 0)
					return tlo.CombineTo(op, op0);
				// See if we don't demand either half of the rotated bits.
				if ((!tlo.mLegalOperations || IsOperationLegal(ISD.SHL, type)) && (demandedBits.CountTrailingZeros() >= (isROTL ? amt : revAmt)))
				{
					op1 = tlo.mDAG.GetConstant(isROTL ? (uint64)amt : (uint64)revAmt, loc, op1.Type);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SHL, loc, type, op0, op1));
				}
				if ((!tlo.mLegalOperations || IsOperationLegal(ISD.SRL, type)) && (demandedBits.CountLeadingZeros() >= (isROTL ? revAmt : amt)))
				{
					op1 = tlo.mDAG.GetConstant(isROTL ? (uint64)revAmt : (uint64)amt, loc, op1.Type);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRL, loc, type, op0, op1));
				}
			}
			// For pow-2 bitwidths we only demand the bottom modulo amt bits.
			if (MathExtras.IsPowerOf2((uint32)bitWidth))
			{
				let demandedAmtBits = APInt(op1.ScalarBits, (uint64)(bitWidth - 1));
				if (SimplifyDemandedBits(op1, demandedAmtBits, demandedElts, ref known2, ref tlo, depth + 1))
					return true;
			}
		case ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
			int32 opc = op.Opcode;
			let op0 = op[0];
			let op1 = op[1];
			// If we're only demanding signbits, then we can simplify to OR/AND node.
			int32 bitOp = ((opc == ISD.SMIN) || (opc == ISD.UMAX)) ? ISD.OR : ISD.AND;
			let numSignBits = Math.Min(tlo.mDAG.ComputeNumSignBits(op0, demandedElts, depth + 1), tlo.mDAG.ComputeNumSignBits(op1, demandedElts, depth + 1));
			int numDemandedUpperBits = bitWidth - demandedBits.CountTrailingZeros();
			if (numSignBits >= numDemandedUpperBits)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(bitOp, op, type, op0, op1));
			// Check if one arg is always less/greater than (or equal) to the other arg.
			let known0 = tlo.mDAG.ComputeKnownBits(op0, demandedElts, depth + 1);
			let known1 = tlo.mDAG.ComputeKnownBits(op1, demandedElts, depth + 1);
			switch (opc)
			{
			case ISD.SMIN:
				let isSLE = KnownBits.Sle(known0, known1);
				if (isSLE.HasValue)
					return tlo.CombineTo(op, isSLE.Value ? op0 : op1);
				let isSLT = KnownBits.Slt(known0, known1);
				if (isSLT.HasValue)
					return tlo.CombineTo(op, isSLT.Value ? op0 : op1);
				known = KnownBits.SMin(known0, known1);
			case ISD.SMAX:
				let isSGE = KnownBits.Sge(known0, known1);
				if (isSGE.HasValue)
					return tlo.CombineTo(op, isSGE.Value ? op0 : op1);
				let isSGT = KnownBits.Sgt(known0, known1);
				if (isSGT.HasValue)
					return tlo.CombineTo(op, isSGT.Value ? op0 : op1);
				known = KnownBits.SMax(known0, known1);
			case ISD.UMIN:
				let isULE = KnownBits.Ule(known0, known1);
				if (isULE.HasValue)
					return tlo.CombineTo(op, isULE.Value ? op0 : op1);
				let isULT = KnownBits.Ult(known0, known1);
				if (isULT.HasValue)
					return tlo.CombineTo(op, isULT.Value ? op0 : op1);
				known = KnownBits.UMin(known0, known1);
			case ISD.UMAX:
				let isUGE = KnownBits.Uge(known0, known1);
				if (isUGE.HasValue)
					return tlo.CombineTo(op, isUGE.Value ? op0 : op1);
				let isUGT = KnownBits.Ugt(known0, known1);
				if (isUGT.HasValue)
					return tlo.CombineTo(op, isUGT.Value ? op0 : op1);
				known = KnownBits.UMax(known0, known1);
			}
		case ISD.BITREVERSE:
			let src = op[0];
			let demandedSrcBits = demandedBits.ReverseBits();
			if (SimplifyDemandedBits(src, demandedSrcBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			known = known2.ReverseBits();
		case ISD.BSWAP:
			let src = op[0];
			// If the only bits demanded come from one byte of the bswap result,
			// just shift the input byte into position to eliminate the bswap.
			var nlz = demandedBits.CountLeadingZeros();
			var ntz = demandedBits.CountTrailingZeros();
			// Round NTZ down to the next byte.  If we have 11 trailing zeros, then
			// we need all the bits down to bit 8.  Likewise, round NLZ.  If we
			// have 14 leading zeros, round to 8.
			nlz = MathExtras.AlignDown(nlz, 8);
			ntz = MathExtras.AlignDown(ntz, 8);
			// If we need exactly one byte, we can do this transformation.
			if (((bitWidth - nlz) - ntz) == 8)
			{
				// Replace this with either a left or right shift to get the byte into
				// the right place.
				int32 shiftOpcode = (nlz > ntz) ? ISD.SRL : ISD.SHL;
				if (!tlo.mLegalOperations || IsOperationLegal(shiftOpcode, type))
				{
					int shiftAmount = (nlz > ntz) ? (nlz - ntz) : (ntz - nlz);
					let shAmt = tlo.mDAG.GetShiftAmountConstant((uint64)shiftAmount, type, loc);
					let newOp = tlo.mDAG.GetNode(shiftOpcode, loc, type, src, shAmt);
					return tlo.CombineTo(op, newOp);
				}
			}
			let demandedSrcBits = demandedBits.ByteSwap();
			if (SimplifyDemandedBits(src, demandedSrcBits, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			known = known2.ByteSwap();
		case ISD.CTPOP:
			// If only 1 bit is demanded, replace with PARITY as long as we're before
			// op legalization.
			// FIXME: Limit to scalars for now.
			if (demandedBits.IsOne && !tlo.mLegalOperations && !type.IsVector)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.PARITY, loc, type, op[0]));
			known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
		case ISD.SIGN_EXTEND_INREG:
			let op0 = op[0];
			let exVT = ((VTSDNode)op[1].mNode).mVT;
			int exVTBits = exVT.ScalarBits;
			// If we only care about the highest bit, don't bother shifting right.
			if (demandedBits.IsSignedMin)
			{
				let minSignedBits = tlo.mDAG.ComputeMaxSignificantBits(op0, demandedElts, depth + 1);
				let alreadySignExtended = exVTBits >= minSignedBits;
				// However if the input is already sign extended we expect the sign
				// extension to be dropped altogether later and do not simplify.
				if (!alreadySignExtended)
				{
					// Compute the correct shift amount type, which must be getShiftAmountTy
					// for scalar types after legalization.
					let shiftAmt = tlo.mDAG.GetShiftAmountConstant((uint64)(bitWidth - exVTBits), type, loc);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SHL, loc, type, op0, shiftAmt));
				}
			}
			// If none of the extended bits are demanded, eliminate the sextinreg.
			if (demandedBits.ActiveBits <= exVTBits)
				return tlo.CombineTo(op, op0);
			var inputDemandedBits = demandedBits.GetLoBits(exVTBits);
			// Since the sign extended bits are demanded, we know that the sign
			// bit is demanded.
			inputDemandedBits.SetBit(exVTBits - 1);
			if (SimplifyDemandedBits(op0, inputDemandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			// If the sign bit of the input is known set or clear, then we know the
			// top bits of the result.
			// If the input sign bit is known zero, convert this into a zero extension.
			if (known.mZero[exVTBits - 1])
				return tlo.CombineTo(op, tlo.mDAG.GetZeroExtendInReg(op0, loc, exVT));
			let mask = APInt.LowBitsSet(bitWidth, exVTBits);
			if (known.mOne[exVTBits - 1])
			{
				// Input sign bit known set
				known.mOne.SetBitsFrom(exVTBits);
				known.mZero &= mask;
			}
			else
			{
				// Input sign bit unknown
				known.mZero &= mask;
				known.mOne &= mask;
			}
		case ISD.BUILD_PAIR:
			let halfVT = op[0].Type;
			int halfBitWidth = halfVT.ScalarBits;
			let maskLo = demandedBits.GetLoBits(halfBitWidth).Trunc(halfBitWidth);
			let maskHi = demandedBits.GetHiBits(halfBitWidth).Trunc(halfBitWidth);
			KnownBits knownLo = default;
			KnownBits knownHi = default;
			if (SimplifyDemandedBits(op[0], maskLo, ref knownLo, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op[1], maskHi, ref knownHi, ref tlo, depth + 1))
				return true;
			known = knownHi.Concat(knownLo);
		case ISD.ZERO_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				return false;
			fallthrough;
		case ISD.ZERO_EXTEND:
			let src = op[0];
			let srcVT = src.Type;
			int inBits = srcVT.ScalarBits;
			int inElts = srcVT.IsFixedLengthVector ? srcVT.Count : 1;
			let isVecInReg = op.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG;
			// If none of the top bits are demanded, convert this into an any_extend.
			if (demandedBits.ActiveBits <= inBits)
			{
				// If we only need the non-extended bits of the bottom element
				// then we can just bitcast to the result.
				if (isLE && isVecInReg && (demandedElts == 1) && (type.Bits == srcVT.Bits))
					return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, src));
				int32 opc = isVecInReg ? ISD.ANY_EXTEND_VECTOR_INREG : ISD.ANY_EXTEND;
				if (!tlo.mLegalOperations || IsOperationLegal(opc, type))
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, loc, type, src));
			}
			let inDemandedBits = demandedBits.Trunc(inBits);
			let inDemandedElts = demandedElts.ZExt(inElts);
			if (SimplifyDemandedBits(src, inDemandedBits, inDemandedElts, ref known, ref tlo, depth + 1))
			{
				op.mNode.mFlags &= SDNodeFlags.NonNeg;
				return true;
			}
			known = known.ZExt(bitWidth);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			let newSrc = SimplifyMultipleUseDemandedBits(src, inDemandedBits, inDemandedElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(op.Opcode, loc, type, newSrc));
		case ISD.SIGN_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				return false;
			fallthrough;
		case ISD.SIGN_EXTEND:
			let src = op[0];
			let srcVT = src.Type;
			int inBits = srcVT.ScalarBits;
			int inElts = srcVT.IsFixedLengthVector ? srcVT.Count : 1;
			let isVecInReg = op.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG;
			let inDemandedElts = demandedElts.ZExt(inElts);
			var inDemandedBits = demandedBits.Trunc(inBits);
			// Since some of the sign extended bits are demanded, we know that the sign
			// bit is demanded.
			inDemandedBits.SetBit(inBits - 1);
			// If none of the top bits are demanded, convert this into an any_extend.
			if (demandedBits.ActiveBits <= inBits)
			{
				// If we only need the non-extended bits of the bottom element
				// then we can just bitcast to the result.
				if (isLE && isVecInReg && (demandedElts == 1) && (type.Bits == srcVT.Bits))
					return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, src));
				// Don't lose an all signbits 0/-1 splat on targets with 0/-1 booleans.
				if ((GetBooleanContents(type) != BooleanContent.ZeroOrNegativeOne) || (tlo.mDAG.ComputeNumSignBits(src, inDemandedElts, depth + 1) != inBits))
				{
					int32 opc = isVecInReg ? ISD.ANY_EXTEND_VECTOR_INREG : ISD.ANY_EXTEND;
					if (!tlo.mLegalOperations || IsOperationLegal(opc, type))
						return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, loc, type, src));
				}
			}
			if (SimplifyDemandedBits(src, inDemandedBits, inDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			// If the sign bit is known one, the top bits match.
			known = known.SExt(bitWidth);
			// If the sign bit is known zero, convert this to a zero extend.
			if (known.IsNonNegative)
			{
				int32 opc = isVecInReg ? ISD.ZERO_EXTEND_VECTOR_INREG : ISD.ZERO_EXTEND;
				if (!tlo.mLegalOperations || IsOperationLegal(opc, type))
				{
					SDNodeFlags flags = default;
					if (!isVecInReg)
						flags |= (SDNodeFlags.NonNeg);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, loc, type, src, flags));
				}
			}
			// Attempt to avoid multi-use ops if we don't need anything from them.
			let newSrc = SimplifyMultipleUseDemandedBits(src, inDemandedBits, inDemandedElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(op.Opcode, loc, type, newSrc));
		case ISD.ANY_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				return false;
			fallthrough;
		case ISD.ANY_EXTEND:
			let src = op[0];
			let srcVT = src.Type;
			int inBits = srcVT.ScalarBits;
			int inElts = srcVT.IsFixedLengthVector ? srcVT.Count : 1;
			let isVecInReg = op.Opcode == ISD.ANY_EXTEND_VECTOR_INREG;
			// If we only need the bottom element then we can just bitcast.
			// TODO: Handle ANY_EXTEND?
			if (isLE && isVecInReg && (demandedElts == 1) && (type.Bits == srcVT.Bits))
				return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, src));
			let inDemandedBits = demandedBits.Trunc(inBits);
			let inDemandedElts = demandedElts.ZExt(inElts);
			if (SimplifyDemandedBits(src, inDemandedBits, inDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			known = known.AnyExt(bitWidth);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			let newSrc = SimplifyMultipleUseDemandedBits(src, inDemandedBits, inDemandedElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(op.Opcode, loc, type, newSrc));
		case ISD.TRUNCATE:
			let src = op[0];
			// Simplify the input, using demanded bit information, and compute the known
			// zero/one bits live out.
			int operandBitWidth = src.ScalarBits;
			let truncMask = demandedBits.ZExt(operandBitWidth);
			if (SimplifyDemandedBits(src, truncMask, demandedElts, ref known, ref tlo, depth + 1))
			{
				// Disable the nsw and nuw flags. We can no longer guarantee that we
				// won't wrap after simplification.
				op.mNode.mFlags &= SDNodeFlags.NoWrap;
				return true;
			}
			known = known.Trunc(bitWidth);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			let newSrc = SimplifyMultipleUseDemandedBits(src, truncMask, demandedElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.TRUNCATE, loc, type, newSrc));
			// If the input is only used by this truncate, see if we can shrink it based
			// on the known demanded bits.
			switch (src.Opcode)
			{
			case ISD.SRL:
				if (tlo.mLegalTypes && !IsTypeDesirableForOp(ISD.SRL, type))
					break;
				if (src.mNode.HasOneUse)
				{
					if (IsTruncateFree(src.Type, type) && !IsTruncateFree(src.Type, type))
					{
						// If truncate is only free at trunc(srl), do not turn it into
						// srl(trunc). The check is done by first check the truncate is free
						// at Src's opcode(srl), then check the truncate is not done by
						// referencing sub-register. In test, if both trunc(srl) and
						// srl(trunc)'s trunc are free, srl(trunc) performs better. If only
						// trunc(srl)'s trunc is free, trunc(srl) is better.
						break;
					}
					let shAmtC = tlo.mDAG.GetValidShiftAmount(src, demandedElts, depth + 2);
					if (!shAmtC.HasValue || (shAmtC.Value >= bitWidth))
						break;
					let shVal = shAmtC.Value;
					var highBits = APInt.HighBitsSet(operandBitWidth, operandBitWidth - bitWidth);
					highBits.LshrInPlace(shVal);
					highBits = highBits.Trunc(bitWidth);
					if ((highBits & demandedBits).IsZero)
					{
						// None of the shifted in bits are needed.  Add a truncate of the
						// shift input, then shift it.
						let newShAmt = tlo.mDAG.GetShiftAmountConstant((uint64)shVal, type, loc);
						let newTrunc = tlo.mDAG.GetNode(ISD.TRUNCATE, loc, type, src[0]);
						return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SRL, loc, type, newTrunc, newShAmt));
					}
				}
			default:
				break;
			}
		case ISD.AssertZext:
			// AssertZext demands all of the high bits, plus any of the low bits
			// demanded by its users.
			let zvt = ((VTSDNode)op[1].mNode).mVT;
			let inMask = APInt.LowBitsSet(bitWidth, zvt.Bits);
			if (SimplifyDemandedBits(op[0], ~inMask | demandedBits, ref known, ref tlo, depth + 1))
				return true;
			known.mZero |= ~inMask;
			known.mOne &= ~known.mZero;
		case ISD.EXTRACT_VECTOR_ELT:
			let src = op[0];
			var idx = op[1];
			let srcEltCnt = src.Type.Count;
			int eltBitWidth = src.ScalarBits;
			if (false)
				return false;
			// Demand the bits from every vector element without a constant index.
			let numSrcElts = srcEltCnt;
			var demandedSrcElts = APInt.AllOnes(numSrcElts);
			if (let cIdx = idx.mNode as ConstantSDNode)
			{
				if (cIdx.APIntValue.ULt((uint64)numSrcElts))
					demandedSrcElts = APInt.OneBit(numSrcElts, (int)cIdx.ZExtValue);
			}
			// If BitWidth > EltBitWidth the value is anyext:ed. So we do not know
			// anything about the extended bits.
			var demandedSrcBits = demandedBits;
			if (bitWidth > eltBitWidth)
				demandedSrcBits = demandedSrcBits.Trunc(eltBitWidth);
			if (SimplifyDemandedBits(src, demandedSrcBits, demandedSrcElts, ref known2, ref tlo, depth + 1))
				return true;
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedSrcBits.IsAllOnes || !demandedSrcElts.IsAllOnes)
			{
				let demandedSrc = SimplifyMultipleUseDemandedBits(src, demandedSrcBits, demandedSrcElts, tlo.mDAG, depth + 1);
				if (demandedSrc.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, demandedSrc, idx);
					return tlo.CombineTo(op, newOp);
				}
			}
			known = known2;
			if (bitWidth > eltBitWidth)
				known = known.AnyExt(bitWidth);
		case ISD.BITCAST:
			if (type.IsScalableVector)
				return false;
			let src = op[0];
			let srcVT = src.Type;
			int numSrcEltBits = srcVT.ScalarBits;
			// If this is an FP->Int bitcast and if the sign bit is the only
			// thing demanded, turn this into a FGETSIGN.
			if (!tlo.mLegalOperations && !type.IsVector && !srcVT.IsVector && (demandedBits == APInt.SignedMin(op.Bits)) && srcVT.IsFloatingPoint)
			{
				let opVTLegal = IsOperationLegalOrCustom(ISD.FGETSIGN, type);
				let i32Legal = IsOperationLegalOrCustom(ISD.FGETSIGN, MVT.i32);
				if ((opVTLegal || i32Legal) && type.IsSimple && (srcVT != MVT.f16) && (srcVT != MVT.f128))
				{
					// Cannot eliminate/lower SHL for f128 yet.
					let ty = opVTLegal ? type : MVT.i32;
					// Make a FGETSIGN + SHL to move the sign bit into the appropriate
					// place.  We expect the SHL to be eliminated by other optimizations.
					var sign = tlo.mDAG.GetNode(ISD.FGETSIGN, loc, ty, src);
					int opVTSizeInBits = op.Bits;
					if (!opVTLegal && (opVTSizeInBits > 32))
						sign = tlo.mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, sign);
					int shVal = op.Bits - 1;
					let shAmt = tlo.mDAG.GetConstant((uint64)shVal, loc, type);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SHL, loc, type, sign, shAmt));
				}
			}
			// Bitcast from a vector using SimplifyDemanded Bits/VectorElts.
			// Demand the elt/bit if any of the original elts/bits are demanded.
			if (srcVT.IsVector && ((bitWidth % numSrcEltBits) == 0))
			{
				int scale = bitWidth / numSrcEltBits;
				let numSrcElts = srcVT.Count;
				var demandedSrcBits = APInt.Zero(numSrcEltBits);
				var demandedSrcElts = APInt.Zero(numSrcElts);
				for (int i < scale)
				{
					int eltOffset = isLE ? i : ((scale - 1) - i);
					int bitOffset = eltOffset * numSrcEltBits;
					let sub = demandedBits.Extract(numSrcEltBits, bitOffset);
					if (!sub.IsZero)
					{
						demandedSrcBits |= sub;
						for (int j < numElts)
						{
							if (demandedElts[j])
								demandedSrcElts.SetBit((j * scale) + i);
						}
					}
				}
				APInt knownSrcUndef = default;
				APInt knownSrcZero = default;
				if (SimplifyDemandedVectorElts(src, demandedSrcElts, ref knownSrcUndef, ref knownSrcZero, ref tlo, depth + 1))
					return true;
				KnownBits knownSrcBits = default;
				if (SimplifyDemandedBits(src, demandedSrcBits, demandedSrcElts, ref knownSrcBits, ref tlo, depth + 1))
					return true;
			}
			else if (isLE && ((numSrcEltBits % bitWidth) == 0))
			{
				// TODO - bigendian once we have test coverage.
				int scale = numSrcEltBits / bitWidth;
				int numSrcElts = srcVT.IsVector ? srcVT.Count : 1;
				var demandedSrcBits = APInt.Zero(numSrcEltBits);
				var demandedSrcElts = APInt.Zero(numSrcElts);
				for (int i < numElts)
				{
					if (demandedElts[i])
					{
						int offset = (i % scale) * bitWidth;
						demandedSrcBits.InsertBits(demandedBits, offset);
						demandedSrcElts.SetBit(i / scale);
					}
				}
				if (srcVT.IsVector)
				{
					APInt knownSrcUndef = default;
					APInt knownSrcZero = default;
					if (SimplifyDemandedVectorElts(src, demandedSrcElts, ref knownSrcUndef, ref knownSrcZero, ref tlo, depth + 1))
						return true;
				}
				KnownBits knownSrcBits = default;
				if (SimplifyDemandedBits(src, demandedSrcBits, demandedSrcElts, ref knownSrcBits, ref tlo, depth + 1))
					return true;
				// Attempt to avoid multi-use ops if we don't need anything from them.
				if (!demandedSrcBits.IsAllOnes || !demandedSrcElts.IsAllOnes)
				{
					let demandedSrc = SimplifyMultipleUseDemandedBits(src, demandedSrcBits, demandedSrcElts, tlo.mDAG, depth + 1);
					if (demandedSrc.IsValid)
					{
						let newOp = tlo.mDAG.GetBitcast(type, demandedSrc);
						return tlo.CombineTo(op, newOp);
					}
				}
			}
			// If this is a bitcast, let computeKnownBits handle it.  Only do this on a
			// recursive call where Known may be useful to the caller.
			if (depth > 0)
			{
				known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
				return false;
			}
		case ISD.MUL:
			if (demandedBits.IsPowerOf2)
			{
				// The LSB of X*Y is set only if (X & 1) == 1 and (Y & 1) == 1.
				// If we demand exactly one bit N and we have "X * (C' << N)" where C' is
				// odd (has LSB set), then the left-shifted low bit of X is the answer.
				let ctz = demandedBits.CountTrailingZeros();
				let c = SDPattern.IsConstOrConstSplat(op[1], demandedElts);
				if ((c != null) && (c.APIntValue.CountTrailingZeros() == ctz))
				{
					let amtC = tlo.mDAG.GetShiftAmountConstant((uint64)ctz, type, loc);
					let shl = tlo.mDAG.GetNode(ISD.SHL, loc, type, op[0], amtC);
					return tlo.CombineTo(op, shl);
				}
			}
			// For a squared value "X * X", the bottom 2 bits are 0 and X[0] because:
			// X * X is odd iff X is odd.
			// 'Quadratic Reciprocity': X * X -> 0 for bit[1]
			if ((op[0] == op[1]) && demandedBits.ULt(4))
			{
				let one = tlo.mDAG.GetConstant(1, loc, type);
				let and1 = tlo.mDAG.GetNode(ISD.AND, loc, type, op[0], one);
				return tlo.CombineTo(op, and1);
			}
			fallthrough;
		case ISD.PTRADD:
			if (op[0].Type != op[1].Type)
				break;
			// PTRADD behaves like ADD if pointers are represented as integers.
			fallthrough;
		case ISD.ADD, ISD.SUB:
			// Add, Sub, and Mul don't demand any bits in positions beyond that
			// of the highest bit demanded of them.
			var op0 = op[0];
			var op1 = op[1];
			let flags = op.mNode.mFlags;
			let demandedBitsLZ = demandedBits.CountLeadingZeros();
			let loMask = APInt.LowBitsSet(bitWidth, bitWidth - demandedBitsLZ);
			KnownBits knownOp0 = default;
			KnownBits knownOp1 = default;
			APInt GetDemandedBitsLHSMask(APInt demanded, KnownBits knownRHS)
			{
				var demanded;
				if (op.Opcode == ISD.MUL)
					demanded.ClearHighBits(knownRHS.CountMinTrailingZeros);
				return demanded;
			}
			if (SimplifyDemandedBits(op1, loMask, demandedElts, ref knownOp1, ref tlo, depth + 1) ||
				SimplifyDemandedBits(op0, GetDemandedBitsLHSMask(loMask, knownOp1), demandedElts, ref knownOp0, ref tlo, depth + 1) ||
				ShrinkDemandedOp(op, bitWidth, demandedBits, ref tlo))
			{
				// Disable the nsw and nuw flags. We can no longer guarantee that we
				// won't wrap after simplification.
				op.mNode.mFlags &= SDNodeFlags.NoWrap;
				return true;
			}
			// neg x with only low bit demanded is simply x.
			if ((op.Opcode == ISD.SUB) && demandedBits.IsOne && SDPattern.IsNullConstant(op0))
				return tlo.CombineTo(op, op1);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!loMask.IsAllOnes || !demandedElts.IsAllOnes)
			{
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, loMask, demandedElts, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op1, loMask, demandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					op0 = demandedOp0.IsValid ? demandedOp0 : op0;
					op1 = demandedOp1.IsValid ? demandedOp1 : op1;
					let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, op0, op1, flags & ~SDNodeFlags.NoWrap);
					return tlo.CombineTo(op, newOp);
				}
			}
			// If we have a constant operand, we may be able to turn it into -1 if we
			// do not demand the high bits. This can make the constant smaller to
			// encode, allow more general folding, or match specialized instruction
			// patterns (eg, 'blsr' on x86). Don't bother changing 1 to -1 because that
			// is probably not useful (and could be detrimental).
			let c = SDPattern.IsConstOrConstSplat(op1);
			let highMask = APInt.HighBitsSet(bitWidth, demandedBitsLZ);
			if ((c != null) && !c.IsAllOnes && !c.IsOne && (c.APIntValue | highMask).IsAllOnes)
			{
				let neg1 = tlo.mDAG.GetAllOnesConstant(loc, type);
				// Disable the nsw and nuw flags. We can no longer guarantee that we
				// won't wrap after simplification.
				let newOp = tlo.mDAG.GetNode(op.Opcode, loc, type, op0, neg1, flags & ~SDNodeFlags.NoWrap);
				return tlo.CombineTo(op, newOp);
			}
			// Match a multiply with a disguised negated-power-of-2 and convert to a
			// an equivalent shift-left amount.
			// Example: (X * MulC) + Op1 --> Op1 - (X << log2(-MulC))
			int GetShiftLeftAmt(SDValue mul)
			{
				if ((mul.Opcode != ISD.MUL) || !mul.HasOneUse)
					return 0;
				// Don't touch opaque constants. Also, ignore zero and power-of-2
				// multiplies. Those will get folded later.
				let mulC = SDPattern.IsConstOrConstSplat(mul[1]);
				if ((mulC != null) && !mulC.IsOpaque && !mulC.IsZero && !mulC.APIntValue.IsPowerOf2)
				{
					let unmaskedC = mulC.APIntValue | highMask;
					if (unmaskedC.IsNegatedPowerOf2)
						return (-unmaskedC).LogBase2;
				}
				return 0;
			}
			bool FoldMul(int32 nt, SDValue x, SDValue y, int shlAmt)
			{
				let shlAmtC = tlo.mDAG.GetShiftAmountConstant((uint64)shlAmt, type, loc);
				let shl = tlo.mDAG.GetNode(ISD.SHL, loc, type, x, shlAmtC);
				let res = tlo.mDAG.GetNode(nt, loc, type, y, shl);
				return tlo.CombineTo(op, res);
			}
			if (IsOperationLegalOrCustom(ISD.SHL, type))
			{
				if (op.Opcode == ISD.ADD)
				{
					// (X * MulC) + Op1 --> Op1 - (X << log2(-MulC))
					let shAmt = GetShiftLeftAmt(op0);
					if (shAmt != 0)
						return FoldMul(ISD.SUB, op0[0], op1, shAmt);
					// Op0 + (X * MulC) --> Op0 - (X << log2(-MulC))
					let shAmt = GetShiftLeftAmt(op1);
					if (shAmt != 0)
						return FoldMul(ISD.SUB, op1[0], op0, shAmt);
				}
				if (op.Opcode == ISD.SUB)
				{
					// Op0 - (X * MulC) --> Op0 + (X << log2(-MulC))
					let shAmt = GetShiftLeftAmt(op1);
					if (shAmt != 0)
						return FoldMul(ISD.ADD, op1[0], op0, shAmt);
				}
			}
			if (op.Opcode == ISD.MUL)
				known = KnownBits.Mul(knownOp0, knownOp1);
			else
			{
				// Op.getOpcode() is either ISD::ADD, ISD::PTRADD, or ISD::SUB.
				known = KnownBits.ComputeForAddSub(op.Opcode != ISD.SUB, flags.Has(.NoSignedWrap), flags.Has(.NoUnsignedWrap), knownOp0, knownOp1);
			}
		case ISD.FABS:
			let op0 = op[0];
			let signMask = APInt.SignedMin(bitWidth);
			if (!demandedBits.Intersects(signMask))
				return tlo.CombineTo(op, op0);
			if (SimplifyDemandedBits(op0, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (known.IsNonNegative)
				return tlo.CombineTo(op, op0);
			if (known.IsNegative)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.FNEG, loc, type, op0, op.mNode.mFlags));
			known.mZero |= signMask;
			known.mOne &= ~signMask;
		case ISD.FCOPYSIGN:
			let op0 = op[0];
			let op1 = op[1];
			int bitWidth0 = op0.ScalarBits;
			int bitWidth1 = op1.ScalarBits;
			let signMask0 = APInt.SignedMin(bitWidth0);
			let signMask1 = APInt.SignedMin(bitWidth1);
			if (!demandedBits.Intersects(signMask0))
				return tlo.CombineTo(op, op0);
			if (SimplifyDemandedBits(op0, ~signMask0 & demandedBits, demandedElts, ref known, ref tlo, depth + 1) ||
				SimplifyDemandedBits(op1, signMask1, demandedElts, ref known2, ref tlo, depth + 1))
				return true;
			if (known2.IsNonNegative)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.FABS, loc, type, op0, op.mNode.mFlags));
			if (known2.IsNegative)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.FNEG, loc, type, tlo.mDAG.GetNode(ISD.FABS, op0, type, op0)));
			known.mZero &= ~signMask0;
			known.mOne &= ~signMask0;
		case ISD.FNEG:
			let op0 = op[0];
			let signMask = APInt.SignedMin(bitWidth);
			if (!demandedBits.Intersects(signMask))
				return tlo.CombineTo(op, op0);
			if (SimplifyDemandedBits(op0, demandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (!known.IsSignUnknown)
			{
				known.mZero ^= signMask;
				known.mOne ^= signMask;
			}
		default:
			if ((op.Opcode >= ISD.BUILTIN_OP_END) || (op.Opcode == ISD.INTRINSIC_WO_CHAIN))
			{
				// TODO: Probably okay to remove after audit; here to reduce change size
				// in initial enablement patch for scalable vectors
				if (op.Type.IsScalableVector)
					break;
				if (SimplifyDemandedBitsForTargetNode(op, demandedBits, demandedElts, ref known, ref tlo, depth))
					return true;
				break;
			}
			// Just use computeKnownBits to compute output bits.
			known = tlo.mDAG.ComputeKnownBits(op, demandedElts, depth);
		}
		// If we know the value of all of the demanded bits, return this as a
		// constant.
		if (!IsTargetCanonicalConstantNode(op) && demandedBits.IsSubsetOf(known.mZero | known.mOne))
		{
			// Avoid folding to a constant if any OpaqueConstant is involved.
			if (op.mNode.AnyOperand(scope (v) =>
			{
				let c = v.mNode as ConstantSDNode;
				return (c != null) && c.IsOpaque;
			}))
				return false;
			if (type.IsInteger)
				return tlo.CombineTo(op, tlo.mDAG.GetConstant(known.mOne, loc, type));
			if (type.IsFloatingPoint)
				return tlo.CombineTo(op, tlo.mDAG.GetConstantFP(APFloat(type.FloatKind, known.mOne), loc, type));
		}
		// A multi use 'all demanded elts' simplify failed to find any knownbits.
		// Try again just for the original demanded elts.
		// Ensure we do this AFTER constant folding above.
		if (hasMultiUse && known.IsUnknown && !originalDemandedElts.IsAllOnes)
			known = tlo.mDAG.ComputeKnownBits(op, originalDemandedElts, depth);
		return false;
	}

	public bool SimplifyDemandedVectorElts(SDValue op, APInt demandedElts, DAGCombinerInfo dci)
	{
		let dag = dci.mDAG;
		var tlo = TargetLoweringOpt(dag, !dci.IsBeforeLegalize, !dci.IsBeforeLegalizeOps);
		APInt knownUndef = default;
		APInt knownZero = default;
		let simplified = SimplifyDemandedVectorElts(op, demandedElts, ref knownUndef, ref knownZero, ref tlo);
		if (simplified)
		{
			dci.AddToWorklist(op.mNode);
			dci.CommitTargetLoweringOpt(tlo);
		}
		return simplified;
	}

	/// Given a vector binary operation and known undefined elements for each input
	/// operand, compute whether each element of the output is undefined.
	public static APInt GetKnownUndefForVectorBinop(SDValue bo, SelectionDAG dag, APInt undefOp0, APInt undefOp1)
	{
		let type = bo.Type;
		let eltVT = type.Scalar;
		int numElts = type.IsFixedLengthVector ? type.Count : 1;
		SDValue GetUndefOrConstantElt(SDValue v, int index, APInt undefVals)
		{
			var v;
			if (undefVals[index])
				return dag.GetUndef(eltVT);
			if (let bv = v.mNode as BuildVectorSDNode)
			{
				// Try hard to make sure that the getNode() call is not creating temporary
				// nodes. Ignore opaque integers because they do not constant fold.
				var elt = bv[index];
				let c = elt.mNode as ConstantSDNode;
				if ((elt.mNode is ConstantFPSDNode) || elt.IsUndef || ((c != null) && !c.IsOpaque))
					return elt;
			}
			return default;
		}
		var knownUndef = APInt.Zero(numElts);
		for (int i < numElts)
		{
			// If both inputs for this element are either constant or undef and match
			// the element type, compute the constant/undef result for this element of
			// the vector.
			// TODO: Ideally we would use FoldConstantArithmetic() here, but that does
			// not handle FP constants. The code within getNode() should be refactored
			// to avoid the danger of creating a bogus temporary node here.
			let c0 = GetUndefOrConstantElt(bo[0], i, undefOp0);
			let c1 = GetUndefOrConstantElt(bo[1], i, undefOp1);
			if (c0.IsValid && c1.IsValid && (c0.Type == eltVT) && (c1.Type == eltVT))
			{
				if (dag.GetNode(bo.Opcode, bo, eltVT, c0, c1).IsUndef)
					knownUndef.SetBit(i);
			}
		}
		return knownUndef;
	}

	public bool SimplifyDemandedVectorElts(SDValue op, APInt originalDemandedElts, ref APInt knownUndef, ref APInt knownZero, ref TargetLoweringOpt tlo, int depth = 0,
		bool assumeSingleUse = false)
	{
		var op;
		let type = op.Type;
		int32 opcode = op.Opcode;
		var demandedElts = originalDemandedElts;
		let numElts = demandedElts.Width;
		knownUndef = knownZero = APInt.Zero(numElts);
		if (!ShouldSimplifyDemandedVectorElts(op, ref tlo))
			return false;
		// TODO: For now we assume we know nothing about scalable vectors.
		if (type.IsScalableVector)
			return false;
		// Undef operand.
		if (op.IsUndef)
		{
			knownUndef.SetAllBits();
			return false;
		}
		// If Op has other users, assume that all elements are needed.
		if (!assumeSingleUse && !op.mNode.HasOneUse)
			demandedElts.SetAllBits();
		// Not demanding any elements from Op.
		if (demandedElts.IsZero)
		{
			knownUndef.SetAllBits();
			return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
		}
		// Limit search depth.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return false;
		SDLoc loc = op;
		int eltSizeInBits = type.ScalarBits;
		let isLE = !tlo.mDAG.mDataLayout.mBigEndian;
		// Helper for demanding the specified elements and all the bits of both binary
		// operands.
		bool SimplifyDemandedVectorEltsBinOp(SDValue op0, SDValue op1)
		{
			let newOp0 = SimplifyMultipleUseDemandedVectorElts(op0, demandedElts, tlo.mDAG, depth + 1);
			let newOp1 = SimplifyMultipleUseDemandedVectorElts(op1, demandedElts, tlo.mDAG, depth + 1);
			if (newOp0.IsValid || newOp1.IsValid)
			{
				let newOp = tlo.mDAG.GetNode(opcode, op, type, newOp0.IsValid ? newOp0 : op0, newOp1.IsValid ? newOp1 : op1, op.mNode.mFlags);
				return tlo.CombineTo(op, newOp);
			}
			return false;
		}
		switch (opcode)
		{
		case ISD.SCALAR_TO_VECTOR:
			if (!demandedElts[0])
			{
				knownUndef.SetAllBits();
				return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
			}
			knownUndef.SetHighBits(numElts - 1);
		case ISD.BITCAST:
			let src = op[0];
			let srcVT = src.Type;
			if (!srcVT.IsVector)
			{
				// TODO - bigendian once we have test coverage.
				if (isLE)
				{
					var demandedSrcBits = APInt.Zero(srcVT.Bits);
					int eltSize = type.ScalarBits;
					for (int i < numElts)
					{
						if (demandedElts[i])
						{
							int offset = i * eltSize;
							demandedSrcBits.SetBits(offset, offset + eltSize);
						}
					}
					KnownBits known = default;
					if (SimplifyDemandedBits(src, demandedSrcBits, ref known, ref tlo, depth + 1))
						return true;
				}
				break;
			}
			// Fast handling of 'identity' bitcasts.
			let numSrcElts = srcVT.Count;
			if (numSrcElts == numElts)
				return SimplifyDemandedVectorElts(src, demandedElts, ref knownUndef, ref knownZero, ref tlo, depth + 1);
			APInt srcDemandedElts = default;
			APInt srcZero = default;
			APInt srcUndef = default;
			// Bitcast from 'large element' src vector to 'small element' vector, we
			// must demand a source element if any DemandedElt maps to it.
			if ((numElts % numSrcElts) == 0)
			{
				int scale = numElts / numSrcElts;
				srcDemandedElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
				if (SimplifyDemandedVectorElts(src, srcDemandedElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
					return true;
				// Try calling SimplifyDemandedBits, converting demanded elts to the bits
				// of the large element.
				// TODO - bigendian once we have test coverage.
				if (isLE)
				{
					int srcEltSizeInBits = srcVT.ScalarBits;
					var srcDemandedBits = APInt.Zero(srcEltSizeInBits);
					for (int i < numElts)
					{
						if (demandedElts[i])
						{
							int ofs = (i % scale) * eltSizeInBits;
							srcDemandedBits.SetBits(ofs, ofs + eltSizeInBits);
						}
					}
					KnownBits known = default;
					if (SimplifyDemandedBits(src, srcDemandedBits, srcDemandedElts, ref known, ref tlo, depth + 1))
						return true;
					// The bitcast has split each wide element into a number of
					// narrow subelements. We have just computed the Known bits
					// for wide elements. See if element splitting results in
					// some subelements being zero. Only for demanded elements!
					for (int subElt < scale)
					{
						if (!(known.mZero.Extract(eltSizeInBits, subElt * eltSizeInBits).IsAllOnes))
							continue;
						for (int srcElt < numSrcElts)
						{
							int elt = (scale * srcElt) + subElt;
							if (demandedElts[elt])
								knownZero.SetBit(elt);
						}
					}
				}
				// If the src element is zero/undef then all the output elements will be -
				// only demanded elements are guaranteed to be correct.
				for (int i < numSrcElts)
				{
					if (srcDemandedElts[i])
					{
						if (srcZero[i])
							knownZero.SetBits(i * scale, (i + 1) * scale);
						if (srcUndef[i])
							knownUndef.SetBits(i * scale, (i + 1) * scale);
					}
				}
			}
			// Bitcast from 'small element' src vector to 'large element' vector, we
			// demand all smaller source elements covered by the larger demanded element
			// of this vector.
			if ((numSrcElts % numElts) == 0)
			{
				int scale = numSrcElts / numElts;
				srcDemandedElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
				if (SimplifyDemandedVectorElts(src, srcDemandedElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
					return true;
				// If all the src elements covering an output element are zero/undef, then
				// the output element will be as well, assuming it was demanded.
				for (int i < numElts)
				{
					if (demandedElts[i])
					{
						if (srcZero.Extract(scale, i * scale).IsAllOnes)
							knownZero.SetBit(i);
						if (srcUndef.Extract(scale, i * scale).IsAllOnes)
							knownUndef.SetBit(i);
					}
				}
			}
		case ISD.FREEZE:
			let n0 = op[0];
			if (tlo.mDAG.IsGuaranteedNotToBeUndefOrPoison(n0, demandedElts, false, depth + 1))
				return tlo.CombineTo(op, n0);
			// TODO: Replace this with the general fold from DAGCombiner::visitFREEZE
			// freeze(op(x, ...)) -> op(freeze(x), ...).
			if ((n0.Opcode == ISD.SCALAR_TO_VECTOR) && (demandedElts == 1))
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, tlo.mDAG.GetFreeze(n0[0])));
		case ISD.BUILD_VECTOR:
			// Check all elements and simplify any unused elements with UNDEF.
			if (!demandedElts.IsAllOnes)
			{
				// Don't simplify BROADCASTS.
				if (op.mNode.AnyOperand(scope (elt) => op[0] != elt))
				{
					let ops = scope List<SDValue>(op.mNode.Operands);
					var updated = false;
					for (int i < numElts)
					{
						if (!demandedElts[i] && !(ops[i].IsUndef))
						{
							ops[i] = tlo.mDAG.GetUndef(ops[0].Type);
							knownUndef.SetBit(i);
							updated = true;
						}
					}
					if (updated)
						return tlo.CombineTo(op, tlo.mDAG.GetBuildVector(type, loc, ops));
				}
			}
			for (int i < numElts)
			{
				let srcOp = op[i];
				if (srcOp.IsUndef)
					knownUndef.SetBit(i);
				else if ((eltSizeInBits == srcOp.ScalarBits) && (SDPattern.IsNullConstant(srcOp) || SDPattern.IsNullFPConstant(srcOp)))
					knownZero.SetBit(i);
			}
		case ISD.CONCAT_VECTORS:
			let subVT = op[0].Type;
			let numSubVecs = op.NumOperands;
			let numSubElts = subVT.Count;
			for (int i < numSubVecs)
			{
				let subOp = op[i];
				let subElts = demandedElts.Extract(numSubElts, i * numSubElts);
				APInt subUndef = default;
				APInt subZero = default;
				if (SimplifyDemandedVectorElts(subOp, subElts, ref subUndef, ref subZero, ref tlo, depth + 1))
					return true;
				knownUndef.InsertBits(subUndef, i * numSubElts);
				knownZero.InsertBits(subZero, i * numSubElts);
			}
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedElts.IsAllOnes)
			{
				var foundNewSub = false;
				let demandedSubOps = scope List<SDValue>();
				for (int i < numSubVecs)
				{
					let subOp = op[i];
					let subElts = demandedElts.Extract(numSubElts, i * numSubElts);
					let newSubOp = SimplifyMultipleUseDemandedVectorElts(subOp, subElts, tlo.mDAG, depth + 1);
					demandedSubOps.Add(newSubOp.IsValid ? newSubOp : subOp);
					foundNewSub = newSubOp.IsValid ? true : foundNewSub;
				}
				if (foundNewSub)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, demandedSubOps);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.INSERT_SUBVECTOR:
			// Demand any elements from the subvector and the remainder from the src it
			// is inserted into.
			let src = op[0];
			let sub = op[1];
			let idx = op.GetConstantOperand(2);
			let numSubElts = sub.Type.Count;
			let demandedSubElts = demandedElts.Extract(numSubElts, (int)idx);
			var demandedSrcElts = demandedElts;
			demandedSrcElts.ClearBits((int)idx, (int)(idx + (uint64)numSubElts));
			// If none of the sub operand elements are demanded, bypass the insert.
			if (demandedSubElts.IsZero)
				return tlo.CombineTo(op, src);
			APInt subUndef = default;
			APInt subZero = default;
			if (SimplifyDemandedVectorElts(sub, demandedSubElts, ref subUndef, ref subZero, ref tlo, depth + 1))
				return true;
			// If none of the src operand elements are demanded, replace it with undef.
			if (demandedSrcElts.IsZero && !src.IsUndef)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, tlo.mDAG.GetUndef(type), sub, op[2]));
			if (SimplifyDemandedVectorElts(src, demandedSrcElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			knownUndef.InsertBits(subUndef, (int)idx);
			knownZero.InsertBits(subZero, (int)idx);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedSrcElts.IsAllOnes || !demandedSubElts.IsAllOnes)
			{
				var newSrc = SimplifyMultipleUseDemandedVectorElts(src, demandedSrcElts, tlo.mDAG, depth + 1);
				var newSub = SimplifyMultipleUseDemandedVectorElts(sub, demandedSubElts, tlo.mDAG, depth + 1);
				if (newSrc.IsValid || newSub.IsValid)
				{
					newSrc = newSrc.IsValid ? newSrc : src;
					newSub = newSub.IsValid ? newSub : sub;
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, newSrc, newSub, op[2]);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.EXTRACT_SUBVECTOR:
			// Offset the demanded elts by the subvector index.
			let src = op[0];
			if (src.Type.IsScalableVector)
				break;
			let idx = op.GetConstantOperand(1);
			let numSrcElts = src.Type.Count;
			let demandedSrcElts = demandedElts.ZExt(numSrcElts).Shl((int)idx);
			APInt srcUndef = default;
			APInt srcZero = default;
			if (SimplifyDemandedVectorElts(src, demandedSrcElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
			knownUndef = srcUndef.Extract(numElts, (int)idx);
			knownZero = srcZero.Extract(numElts, (int)idx);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedElts.IsAllOnes)
			{
				let newSrc = SimplifyMultipleUseDemandedVectorElts(src, demandedSrcElts, tlo.mDAG, depth + 1);
				if (newSrc.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, newSrc, op[1]);
					return tlo.CombineTo(op, newOp);
				}
			}
		case ISD.INSERT_VECTOR_ELT:
			let vec = op[0];
			let scl = op[1];
			let cIdx = op[2].mNode as ConstantSDNode;
			// For a legal, constant insertion index, if we don't need this insertion
			// then strip it, else remove it from the demanded elts.
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)numElts))
			{
				int idx = (int)cIdx.ZExtValue;
				if (!demandedElts[idx])
					return tlo.CombineTo(op, vec);
				var demandedVecElts = demandedElts;
				demandedVecElts.ClearBit(idx);
				if (SimplifyDemandedVectorElts(vec, demandedVecElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
					return true;
				knownUndef.SetBitVal(idx, scl.IsUndef);
				knownZero.SetBitVal(idx, SDPattern.IsNullConstant(scl) || SDPattern.IsNullFPConstant(scl));
				break;
			}
			APInt vecUndef = default;
			APInt vecZero = default;
			if (SimplifyDemandedVectorElts(vec, demandedElts, ref vecUndef, ref vecZero, ref tlo, depth + 1))
				return true;
			// Without knowing the insertion index we can't set KnownUndef/KnownZero.
		case ISD.VSELECT:
			let sel = op[0];
			let lhs = op[1];
			let rhs = op[2];
			// Try to transform the select condition based on the current demanded
			// elements.
			APInt undefSel = default;
			APInt zeroSel = default;
			if (SimplifyDemandedVectorElts(sel, demandedElts, ref undefSel, ref zeroSel, ref tlo, depth + 1))
				return true;
			// See if we can simplify either vselect operand.
			let demandedLHS = demandedElts;
			let demandedRHS = demandedElts;
			APInt undefLHS = default;
			APInt zeroLHS = default;
			APInt undefRHS = default;
			APInt zeroRHS = default;
			if (SimplifyDemandedVectorElts(lhs, demandedLHS, ref undefLHS, ref zeroLHS, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, demandedRHS, ref undefRHS, ref zeroRHS, ref tlo, depth + 1))
				return true;
			knownUndef = undefLHS & undefRHS;
			knownZero = zeroLHS & zeroRHS;
			// If we know that the selected element is always zero, we don't need the
			// select value element.
			let demandedSel = demandedElts & ~knownZero;
			if (demandedSel != demandedElts)
			{
				if (SimplifyDemandedVectorElts(sel, demandedSel, ref undefSel, ref zeroSel, ref tlo, depth + 1))
					return true;
			}
		case ISD.VECTOR_SHUFFLE:
			var lhs = op[0];
			var rhs = op[1];
			let shuffleMask = ((ShuffleVectorSDNode)op.mNode).Mask;
			// Collect demanded elements from shuffle operands..
			var demandedLHS = APInt(numElts, 0);
			var demandedRHS = APInt(numElts, 0);
			for (int i < numElts)
			{
				let m = shuffleMask[i];
				if ((m < 0) || !demandedElts[i])
					continue;
				if (m < numElts)
					demandedLHS.SetBit(m);
				else
					demandedRHS.SetBit(m - numElts);
			}
			// If either side isn't demanded, replace it by UNDEF. We handle this
			// explicitly here to also simplify in case of multiple uses (on the
			// contrary to the SimplifyDemandedVectorElts calls below).
			let foldLHS = demandedLHS.IsZero && !lhs.IsUndef;
			let foldRHS = demandedRHS.IsZero && !rhs.IsUndef;
			if (foldLHS || foldRHS)
			{
				lhs = foldLHS ? tlo.mDAG.GetUndef(lhs.Type) : lhs;
				rhs = foldRHS ? tlo.mDAG.GetUndef(rhs.Type) : rhs;
				let newOp = tlo.mDAG.GetVectorShuffle(type, op, lhs, rhs, shuffleMask);
				return tlo.CombineTo(op, newOp);
			}
			// See if we can simplify either shuffle operand.
			APInt undefLHS = default;
			APInt zeroLHS = default;
			APInt undefRHS = default;
			APInt zeroRHS = default;
			if (SimplifyDemandedVectorElts(lhs, demandedLHS, ref undefLHS, ref zeroLHS, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, demandedRHS, ref undefRHS, ref zeroRHS, ref tlo, depth + 1))
				return true;
			// Simplify mask using undef elements from LHS/RHS.
			var updated = false;
			var identityLHS = true;
			var identityRHS = true;
			let newMask = scope List<int32>()..AddRange(shuffleMask);
			for (int i < numElts)
			{
				var m = ref newMask[i];
				if (m < 0)
					continue;
				if (!demandedElts[i] || ((m < numElts) && undefLHS[m]) || ((m >= numElts) && undefRHS[m - numElts]))
				{
					updated = true;
					m = -1;
				}
				identityLHS &= (m < 0) || (m == i);
				identityRHS &= (m < 0) || ((m - numElts) == i);
			}
			// Update legal shuffle masks based on demanded elements if it won't reduce
			// to Identity which can cause premature removal of the shuffle mask.
			if (updated && !identityLHS && !identityRHS && !tlo.mLegalOperations)
			{
				let legalShuffle = BuildLegalVectorShuffle(type, loc, lhs, rhs, newMask, tlo.mDAG);
				if (legalShuffle.IsValid)
					return tlo.CombineTo(op, legalShuffle);
			}
			// Propagate undef/zero elements from LHS/RHS.
			for (int i < numElts)
			{
				let m = shuffleMask[i];
				if (m < 0)
					knownUndef.SetBit(i);
				else if (m < numElts)
				{
					if (undefLHS[m])
						knownUndef.SetBit(i);
					if (zeroLHS[m])
						knownZero.SetBit(i);
				}
				else
				{
					if (undefRHS[m - numElts])
						knownUndef.SetBit(i);
					if (zeroRHS[m - numElts])
						knownZero.SetBit(i);
				}
			}
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			APInt srcUndef = default;
			APInt srcZero = default;
			let src = op[0];
			let numSrcElts = src.Type.Count;
			let demandedSrcElts = demandedElts.ZExt(numSrcElts);
			if (SimplifyDemandedVectorElts(src, demandedSrcElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
			knownZero = srcZero.ZExtOrTrunc(numElts);
			knownUndef = srcUndef.ZExtOrTrunc(numElts);
			if (isLE && (op.Opcode == ISD.ANY_EXTEND_VECTOR_INREG) && (op.Bits == src.Bits) && (demandedSrcElts == 1))
			{
				// aext - if we just need the bottom element then we can bitcast.
				return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, src));
			}
			if (op.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG)
			{
				// zext(undef) upper bits are guaranteed to be zero.
				if (demandedElts.IsSubsetOf(knownUndef))
					return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
				knownUndef.ClearAllBits();
				// zext - if we just need the bottom element then we can mask:
				// zext(and(x,c)) -> and(x,c') iff the zext is the only user of the and.
				if (isLE && (demandedSrcElts == 1) && (src.Opcode == ISD.AND) && op.mNode.IsOnlyUserOf(src.mNode) && (op.Bits == src.Bits))
				{
					SDLoc loc = op;
					let srcVT = src.Type;
					var srcSVT = srcVT.Scalar;
					// If we're after type legalization and SrcSVT is not legal, use the
					// promoted type for creating constants to avoid creating nodes with
					// illegal types.
					if (CombineLevel.AfterLegalizeTypes != 0)
						srcSVT = GetLegalTypeToTransformTo(srcSVT);
					let maskElts = scope List<SDValue>();
					maskElts.Add(tlo.mDAG.GetAllOnesConstant(loc, srcSVT));
					for (int i < numSrcElts - 1)
							maskElts.Add(tlo.mDAG.GetConstant(0, loc, srcSVT));
					let mask = tlo.mDAG.GetBuildVector(srcVT, loc, maskElts);
					var fold = tlo.mDAG.FoldConstantArithmetic(ISD.AND, loc, srcVT, SDValue[?](src[1], mask));
					if (fold.IsValid)
					{
						fold = tlo.mDAG.GetNode(ISD.AND, loc, srcVT, src[0], fold);
						return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, fold));
					}
				}
			}
		// TODO: There are more binop opcodes that could be handled here - MIN,
		// MAX, saturated math, etc.
		case ISD.ADD:
			let op0 = op[0];
			let op1 = op[1];
			if ((op0 == op1) && op.mNode.IsOnlyUserOf(op0.mNode))
			{
				APInt undefLHS = default;
				APInt zeroLHS = default;
				if (SimplifyDemandedVectorElts(op0, demandedElts, ref undefLHS, ref zeroLHS, ref tlo, depth + 1, true))
					return true;
			}
			fallthrough;
		case ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.OR, ISD.XOR, ISD.SUB, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM:
			let op0 = op[0];
			let op1 = op[1];
			APInt undefRHS = default;
			APInt zeroRHS = default;
			if (SimplifyDemandedVectorElts(op1, demandedElts, ref undefRHS, ref zeroRHS, ref tlo, depth + 1))
				return true;
			APInt undefLHS = default;
			APInt zeroLHS = default;
			if (SimplifyDemandedVectorElts(op0, demandedElts, ref undefLHS, ref zeroLHS, ref tlo, depth + 1))
				return true;
			knownZero = zeroLHS & zeroRHS;
			knownUndef = GetKnownUndefForVectorBinop(op, tlo.mDAG, undefLHS, undefRHS);
			// Attempt to avoid multi-use ops if we don't need anything from them.
			// TODO - use KnownUndef to relax the demandedelts?
			if (!demandedElts.IsAllOnes)
			{
				if (SimplifyDemandedVectorEltsBinOp(op0, op1))
					return true;
			}
		case ISD.SHL, ISD.SRL, ISD.SRA, ISD.ROTL, ISD.ROTR:
			let op0 = op[0];
			let op1 = op[1];
			APInt undefRHS = default;
			APInt zeroRHS = default;
			if (SimplifyDemandedVectorElts(op1, demandedElts, ref undefRHS, ref zeroRHS, ref tlo, depth + 1))
				return true;
			APInt undefLHS = default;
			APInt zeroLHS = default;
			if (SimplifyDemandedVectorElts(op0, demandedElts, ref undefLHS, ref zeroLHS, ref tlo, depth + 1))
				return true;
			knownZero = zeroLHS;
			knownUndef = undefLHS & undefRHS;
			// TODO: use getKnownUndefForVectorBinop?
			// Attempt to avoid multi-use ops if we don't need anything from them.
			// TODO - use KnownUndef to relax the demandedelts?
			if (!demandedElts.IsAllOnes)
			{
				if (SimplifyDemandedVectorEltsBinOp(op0, op1))
					return true;
			}
		case ISD.MUL, ISD.MULHU, ISD.MULHS, ISD.AND:
			let op0 = op[0];
			let op1 = op[1];
			APInt srcUndef = default;
			APInt srcZero = default;
			if (SimplifyDemandedVectorElts(op1, demandedElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
			// FIXME: If we know that a demanded element was zero in Op1 we don't need
			// to demand it in Op0 - its guaranteed to be zero. There is however a
			// restriction, as we must not make any of the originally demanded elements
			// more poisonous. We could reduce amount of elements demanded, but then we
			// also need a to inform SimplifyDemandedVectorElts that some elements must
			// not be made more poisonous.
			if (SimplifyDemandedVectorElts(op0, demandedElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			knownUndef &= demandedElts;
			knownZero &= demandedElts;
			// If every element pair has a zero/undef/poison then just fold to zero.
			// fold (and x, undef/poison) -> 0  /  (and x, 0) -> 0
			// fold (mul x, undef/poison) -> 0  /  (mul x, 0) -> 0
			if (demandedElts.IsSubsetOf(((srcZero | knownZero) | srcUndef) | knownUndef))
				return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
			// If either side has a zero element, then the result element is zero, even
			// if the other is an UNDEF.
			// TODO: Extend getKnownUndefForVectorBinop to also deal with known zeros
			// and then handle 'and' nodes with the rest of the binop opcodes.
			knownZero |= srcZero;
			knownUndef &= srcUndef;
			knownUndef &= ~knownZero;
			// Attempt to avoid multi-use ops if we don't need anything from them.
			if (!demandedElts.IsAllOnes)
			{
				if (SimplifyDemandedVectorEltsBinOp(op0, op1))
					return true;
			}
		case ISD.TRUNCATE, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
			if (SimplifyDemandedVectorElts(op[0], demandedElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			if (!demandedElts.IsAllOnes)
			{
				let newOp = SimplifyMultipleUseDemandedVectorElts(op[0], demandedElts, tlo.mDAG, depth + 1);
				if (newOp.IsValid)
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opcode, op, type, newOp));
			}
			if (op.Opcode == ISD.ZERO_EXTEND)
			{
				// zext(undef) upper bits are guaranteed to be zero.
				if (demandedElts.IsSubsetOf(knownUndef))
					return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
				knownUndef.ClearAllBits();
			}
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			if (SimplifyDemandedVectorElts(op[0], demandedElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			// Don't fall through to generic undef -> undef handling.
			return false;
		default:
			if (op.Opcode >= ISD.BUILTIN_OP_END)
			{
				if (SimplifyDemandedVectorEltsForTargetNode(op, demandedElts, ref knownUndef, ref knownZero, ref tlo, depth))
					return true;
			}
			else
			{
				KnownBits known = default;
				let demandedBits = APInt.AllOnes(eltSizeInBits);
				if (SimplifyDemandedBits(op, demandedBits, originalDemandedElts, ref known, ref tlo, depth, assumeSingleUse))
					return true;
			}
		}
		// Constant fold all undef cases.
		// TODO: Handle zero cases as well.
		if (demandedElts.IsSubsetOf(knownUndef))
			return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
		return false;
	}

	/// Determine which of the bits specified in Mask are known to be either zero or
	/// one and return them in the Known.
	public virtual void ComputeKnownBitsForTargetNode(SDValue op, ref KnownBits known, APInt demandedElts, SelectionDAG dag, int depth = 0)
	{
		known.ResetAll();
	}

	public virtual void ComputeKnownBitsForFrameIndex(int frameIdx, ref KnownBits known, MachineFunction mf)
	{
		// The low bits are known zero if the pointer is aligned.
		known.mZero.SetLowBits(MathExtras.Log2(mf.mFrame[frameIdx].mAlign));
	}

	/// This method can be implemented by targets that want to expose additional
	/// information about sign bits to the DAG Combiner.
	public virtual int ComputeNumSignBitsForTargetNode(SDValue op, APInt _, SelectionDAG _, int depth = 0)
	{
		return 1;
	}

	public virtual bool SimplifyDemandedVectorEltsForTargetNode(SDValue op, APInt demandedElts, ref APInt knownUndef, ref APInt knownZero, ref TargetLoweringOpt tlo,
		int depth = 0)
	{
		return false;
	}

	public virtual bool SimplifyDemandedBitsForTargetNode(SDValue op, APInt demandedBits, APInt demandedElts, ref KnownBits known, ref TargetLoweringOpt tlo,
		int depth = 0)
	{
		ComputeKnownBitsForTargetNode(op, ref known, demandedElts, tlo.mDAG, depth);
		return false;
	}

	public virtual SDValue SimplifyMultipleUseDemandedBitsForTargetNode(SDValue op, APInt demandedBits, APInt demandedElts, SelectionDAG dag, int depth)
	{
		return default;
	}

	public SDValue BuildLegalVectorShuffle(EVT type, SDLoc loc, SDValue n0, SDValue n1, Span<int32> mask, SelectionDAG dag)
	{
		var n0;
		var n1;
		var legalMask = IsShuffleMaskLegal(mask, type);
		if (!legalMask)
		{
			Swap!(n0, n1);
			ShuffleVectorSDNode.CommuteMask(mask);
			legalMask = IsShuffleMaskLegal(mask, type);
		}
		if (!legalMask)
			return default;
		return dag.GetVectorShuffle(type, loc, n0, n1, mask);
	}

	public virtual Constant GetTargetConstantFromLoad(LoadSDNode _) => null;

	public virtual bool IsGuaranteedNotToBeUndefOrPoisonForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, bool poisonOnly, int depth)
	{
		// If Op can't create undef/poison and none of its operands are undef/poison
		// then Op is never undef/poison.
		return !CanCreateUndefOrPoisonForTargetNode(op, demandedElts, dag, poisonOnly, true, depth) &&
			op.mNode.AllOperands(scope (v) => dag.IsGuaranteedNotToBeUndefOrPoison(v, poisonOnly, depth + 1));
	}

	public virtual bool CanCreateUndefOrPoisonForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, bool poisonOnly, bool considerFlags, int depth)
	{
		// Be conservative and return true.
		return true;
	}

	public virtual bool IsKnownNeverNaNForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, bool sNaN = false, int depth = 0)
	{
		return false;
	}

	public virtual bool IsSplatValueForTargetNode(SDValue op, APInt demandedElts, ref APInt undefElts, SelectionDAG dag, int depth = 0)
	{
		return false;
	}
}
