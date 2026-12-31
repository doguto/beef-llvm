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
	SDValue CombineConcatVectorOfScalars(SDNode n, SelectionDAG dag)
	{
		let tli = dag.mTLI;
		let opVT = n[0].Type;
		// If the operands are legal vectors, leave them alone.
		if (tli.IsTypeLegal(opVT) || opVT.IsScalableVector)
			return default;
		SDLoc loc = n;
		let type = n.GetType(0);
		let ops = scope List<SDValue>();
		var svt = EVT.Integer(opVT.Bits);
		// Keep track of what we encounter.
		EVT anyFPVT = default;
		for (let op in n.Operands)
		{
			if ((ISD.BITCAST == op.Opcode) && !op[0].Type.IsVector)
				ops.Add(op[0]);
			else if (op.IsUndef)
				ops.Add(dag.GetNode(op.Opcode, loc, svt));
			else
				return default;
			// Note whether we encounter an integer or floating point scalar.
			// If it's neither, bail out, it could be something weird like x86mmx.
			let lastOpVT = ops.Back.Type;
			if (lastOpVT.IsFloatingPoint)
				anyFPVT = lastOpVT;
			else if (!lastOpVT.IsInteger)
				return default;
		}
		// If any of the operands is a floating point scalar bitcast to a vector,
		// use floating point types throughout, and bitcast everything.
		// Replace UNDEFs by another scalar UNDEF node, of the final desired type.
		if (anyFPVT != EVT())
		{
			svt = anyFPVT;
			for (var op in ref ops)
			{
				if (op.Type == svt)
					continue;
				if (op.IsUndef)
					op = dag.GetNode(op.Opcode, loc, svt);
				else
					op = dag.GetBitcast(svt, op);
			}
		}
		let vecVT = EVT.Vector(svt, type.Bits / svt.Bits);
		return dag.GetBitcast(type, dag.GetBuildVector(vecVT, loc, ops));
	}

	/// Attempt to merge nested concat_vectors/undefs.
	/// Fold concat_vectors(concat_vectors(x,y,z,w),u,u,concat_vectors(a,b,c,d))
	///  --> concat_vectors(x,y,z,w,u,u,u,u,u,u,u,u,a,b,c,d)
	SDValue CombineConcatVectorOfConcatVectors(SDNode n, SelectionDAG dag)
	{
		let type = n.GetType(0);
		// Ensure we're concatenating UNDEF and CONCAT_VECTORS nodes of similar types.
		EVT subVT = default;
		SDValue firstConcat = default;
		for (let op in n.Operands)
		{
			if (op.IsUndef)
				continue;
			if (op.Opcode != ISD.CONCAT_VECTORS)
				return default;
			if (!firstConcat.IsValid)
			{
				subVT = op[0].Type;
				if (!dag.mTLI.IsTypeLegal(subVT))
					return default;
				firstConcat = op;
				continue;
			}
			if (subVT != op[0].Type)
				return default;
		}
		let concatOps = scope List<SDValue>();
		for (let op in n.Operands)
		{
			if (op.IsUndef)
			{
				concatOps.Resize(concatOps.Count + firstConcat.mNode.NumOperands, dag.GetUndef(subVT));
				continue;
			}
			concatOps.AddRange(op.mNode.Operands);
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, n, type, concatOps);
	}

	/// Check to see if this is a CONCAT_VECTORS of a bunch of EXTRACT_SUBVECTOR
	/// operations. If so, and if the EXTRACT_SUBVECTOR vector inputs come from at
	/// most two distinct vectors the same size as the result, attempt to turn this
	/// into a legal shuffle.
	SDValue CombineConcatVectorOfExtracts(SDNode n, SelectionDAG dag)
	{
		let type = n.GetType(0);
		let opVT = n[0].Type;
		// We currently can't generate an appropriate shuffle for a scalable vector.
		if (type.IsScalableVector)
			return default;
		let numElts = type.Count;
		let numOpElts = opVT.Count;
		var sv0 = dag.GetUndef(type);
		var sv1 = dag.GetUndef(type);
		let mask = scope List<int32>();
		for (let operand in n.Operands)
		{
			let op = SDPattern.PeekThroughBitcasts(operand);
			// UNDEF nodes convert to UNDEF shuffle mask values.
			if (op.IsUndef)
			{
				mask.Resize(mask.Count + numOpElts, -1);
				continue;
			}
			if (op.Opcode != ISD.EXTRACT_SUBVECTOR)
				return default;
			// What vector are we extracting the subvector from and at what index?
			var extVec = op[0];
			int extIdx = (int)op.GetConstantOperand(1);
			// We want the EVT of the original extraction to correctly scale the
			// extraction index.
			let extVT = extVec.Type;
			extVec = SDPattern.PeekThroughBitcasts(extVec);
			// UNDEF nodes convert to UNDEF shuffle mask values.
			if (extVec.IsUndef)
			{
				mask.Resize(mask.Count + numOpElts, -1);
				continue;
			}
			// Ensure that we are extracting a subvector from a vector the same
			// size as the result.
			if (extVT.Bits != type.Bits)
				return default;
			// Scale the subvector index to account for any bitcast.
			let numExtElts = extVT.Count;
			if (0 == (numExtElts % numElts))
				extIdx /= numExtElts / numElts;
			else if (0 == (numElts % numExtElts))
				extIdx *= numElts / numExtElts;
			else
				return default;
			// At most we can reference 2 inputs in the final shuffle.
			if (sv0.IsUndef || (sv0 == extVec))
			{
				sv0 = extVec;
				for (int i = 0; i != numOpElts; i++)
					mask.Add((int32)(i + extIdx));
			}
			else if (sv1.IsUndef || (sv1 == extVec))
			{
				sv1 = extVec;
				for (int i = 0; i != numOpElts; i++)
					mask.Add((int32)((i + extIdx) + numElts));
			}
			else
				return default;
		}
		let tli = dag.mTLI;
		return tli.BuildLegalVectorShuffle(type, n, dag.GetBitcast(type, sv0), dag.GetBitcast(type, sv1), mask, dag);
	}

	SDValue CombineConcatVectorOfCasts(SDNode n, SelectionDAG dag)
	{
		int32 castOpcode = n[0].Opcode;
		switch (castOpcode)
		{
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			break;
		default:
			return default;
		}
		let srcVT = n[0][0].Type;
		if (!srcVT.IsVector)
			return default;
		// All operands of the concat must be the same kind of cast from the same
		// source type.
		let srcOps = scope List<SDValue>();
		for (let op in n.Operands)
		{
			if ((op.Opcode != castOpcode) || !op.HasOneUse || (op[0].Type != srcVT))
				return default;
			srcOps.Add(op[0]);
		}
		// The wider cast must be supported by the target. This is unusual because
		// the operation support type parameter depends on the opcode. In addition,
		// check the other type in the cast to make sure this is really legal.
		let type = n.GetType(0);
		let srcEltVT = srcVT.Scalar;
		let numElts = srcVT.Count * n.NumOperands;
		let concatSrcVT = EVT.Vector(srcEltVT, numElts, srcVT.IsScalableVector);
		let tli = dag.mTLI;
		switch (castOpcode)
		{
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			if (!tli.IsOperationLegalOrCustom(castOpcode, concatSrcVT) || !tli.IsTypeLegal(type))
				return default;
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			if (!tli.IsOperationLegalOrCustom(castOpcode, type) || !tli.IsTypeLegal(concatSrcVT))
				return default;
		default:
			Runtime.FatalError("Unexpected cast opcode");
		}
		// concat (cast X), (cast Y)... -> cast (concat X, Y...)
		SDLoc loc = n;
		let newConcat = dag.GetNode(ISD.CONCAT_VECTORS, loc, concatSrcVT, srcOps);
		return dag.GetNode(castOpcode, loc, type, newConcat);
	}

	/// See if this is a simple CONCAT_VECTORS with no UNDEF operands, and if one of
	/// the operands is a SHUFFLE_VECTOR, and all other operands are also operands
	/// to that SHUFFLE_VECTOR, create wider SHUFFLE_VECTOR.
	SDValue CombineConcatVectorOfShuffleAndItsOperands(SDNode n, SelectionDAG dag, TargetLowering tli, bool legalTypes, bool legalOperations)
	{
		let type = n.GetType(0);
		let opVT = n[0].Type;
		if (type.IsScalableVector)
			return default;
		// For now, only allow simple 2-operand concatenations.
		if (n.NumOperands != 2)
			return default;
		// Don't create illegal types/shuffles when not allowed to.
		if ((legalTypes && !tli.IsTypeLegal(type)) || (legalOperations && !tli.IsOperationLegalOrCustom(ISD.VECTOR_SHUFFLE, type)))
			return default;
		// Analyze all of the operands of the CONCAT_VECTORS. Out of all of them,
		// we want to find one that is: (1) a SHUFFLE_VECTOR (2) only used by us,
		// and (3) all operands of CONCAT_VECTORS must be either that SHUFFLE_VECTOR,
		// or one of the operands of that SHUFFLE_VECTOR (but not UNDEF!).
		// (4) and for now, the SHUFFLE_VECTOR must be unary.
		ShuffleVectorSDNode svn = null;
		for (let op in n.Operands)
		{
			let curSVN = op.mNode as ShuffleVectorSDNode;
			if ((curSVN != null) && curSVN[1].IsUndef && n.IsOnlyUserOf(curSVN) && n.AllOperands(scope (op) => !op.IsUndef &&
				((op.mNode == curSVN) || curSVN.Operands.Contains(op))))
			{
				svn = curSVN;
				break;
			}
		}
		if (svn == null)
			return default;
		// We are going to pad the shuffle operands, so any indice, that was picking
		// from the second operand, must be adjusted.
		let adjustedMask = scope List<int32>(svn.Mask);
		// Identity masks for the operands of the (padded) shuffle.
		int32[] firstShufOpIdentityMask = scope .[opVT.Count];
		int32[] secondShufOpIdentityMask = scope .[opVT.Count];
		for (let i < opVT.Count)
		{
			firstShufOpIdentityMask[i] = (int32)i;
			secondShufOpIdentityMask[i] = (int32)(type.Count + i);
		}
		// New combined shuffle mask.
		let mask = scope List<int32>();
		mask.Reserve(type.Count);
		for (let op in n.Operands)
		{
			if (op.mNode == svn)
			{
				mask.AddRange(adjustedMask);
				continue;
			}
			if (op == svn[0])
			{
				mask.AddRange(firstShufOpIdentityMask);
				continue;
			}
			if (op == svn[1])
			{
				mask.AddRange(secondShufOpIdentityMask);
				continue;
			}
			Runtime.FatalError("Unexpected operand!");
		}
		// Don't create illegal shuffle masks.
		if (!tli.IsShuffleMaskLegal(mask, type))
			return default;
		// Pad the shuffle operands with UNDEF.
		SDLoc loc = n;
		SDValue[2] shufOps = ?;
		for (let i < 2)
		{
			let shufOp = svn[i];
			if (shufOp.IsUndef)
				shufOps[i] = dag.GetUndef(type);
			else
			{
				let shufOpParts = scope List<SDValue>()..Resize(n.NumOperands, dag.GetUndef(opVT));
				shufOpParts[0] = shufOp;
				shufOps[i] = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, shufOpParts);
			}
		}
		// Finally, create the new wide shuffle.
		return dag.GetVectorShuffle(type, loc, shufOps[0], shufOps[1], mask);
	}

	SDValue CombineConcatVectorOfSplats(SDNode n, SelectionDAG dag, TargetLowering tli, bool legalTypes, bool legalOperations)
	{
		let type = n.GetType(0);
		// Post-legalization we can only create wider SPLAT_VECTOR operations if both
		// the type and operation is legal. The Hexagon target has custom
		// legalization for SPLAT_VECTOR that splits the operation into two parts and
		// concatenates them. Therefore, custom lowering must also be rejected in
		// order to avoid an infinite loop.
		if ((legalTypes && !tli.IsTypeLegal(type)) || (legalOperations && !tli.IsOperationLegal(ISD.SPLAT_VECTOR, type)))
			return default;
		let op0 = n[0];
		if (!Algorithms.AllEqual(n.Operands) || (op0.Opcode != ISD.SPLAT_VECTOR))
			return default;
		return dag.GetNode(ISD.SPLAT_VECTOR, n, type, op0[0]);
	}

	SDValue VisitCONCATVECTORS(SDNode n)
	{
		// If we only have one input vector, we don't need to do any concatenation.
		if (n.NumOperands == 1)
			return n[0];
		// Check if all of the operands are undefs.
		let type = n.GetType(0);
		if (SDPattern.AllOperandsUndef(n))
			return mDAG.GetUndef(type);
		// Optimize concat_vectors where all but the first of the vectors are undef.
		if (Algorithms.AllOf(n.Operands.Skip(1), scope (op) => op.IsUndef))
		{
			let inValue = n[0];
			// If the input is a concat_vectors, just make a larger concat by padding
			// with smaller undefs.
			// Legalizing in AArch64TargetLowering::LowerCONCAT_VECTORS() and combining
			// here could cause an infinite loop. That legalizing happens when LegalDAG
			// is true and input of AArch64TargetLowering::LowerCONCAT_VECTORS() is
			// scalable.
			if ((inValue.Opcode == ISD.CONCAT_VECTORS) && inValue.HasOneUse && !(mLegalDAG && inValue.Type.IsScalableVector))
			{
				int numOps = n.NumOperands * inValue.NumOperands;
				let ops = scope List<SDValue>(inValue.mNode.Operands);
				ops.Resize(numOps, mDAG.GetUndef(ops[0].Type));
				return mDAG.GetNode(ISD.CONCAT_VECTORS, n, type, ops);
			}
			var scalar = SDPattern.PeekThroughOneUseBitcasts(inValue);
			// concat_vectors(scalar_to_vector(scalar), undef) ->
			//     scalar_to_vector(scalar)
			if (!mLegalOperations && (scalar.Opcode == ISD.SCALAR_TO_VECTOR) && scalar.HasOneUse)
			{
				let svt = scalar.Type.Scalar;
				if (svt == scalar[0].Type)
					scalar = scalar[0];
			}
			// concat_vectors(scalar, undef) -> scalar_to_vector(scalar)
			if (!scalar.Type.IsVector && inValue.HasOneUse)
			{
				// If the bitcast type isn't legal, it might be a trunc of a legal type;
				// look through the trunc so we can still do the transform:
				//   concat_vectors(trunc(scalar), undef) -> scalar_to_vector(scalar)
				// However, this is only equivalent on little-endian targets.
				if ((scalar.mNode.mOpcode == ISD.TRUNCATE) && !mTLI.IsTypeLegal(scalar.Type) && mTLI.IsTypeLegal(scalar.mNode[0].Type) &&
					!mDAG.mDataLayout.mBigEndian)
					scalar = scalar.mNode[0];
				let sclTy = scalar.Type;
				if (!sclTy.IsFloatingPoint && !sclTy.IsInteger)
					return default;
				// Bail out if the vector size is not a multiple of the scalar size.
				if ((type.Bits % sclTy.Bits) != 0)
					return default;
				int vntNumElms = type.Bits / sclTy.Bits;
				if (vntNumElms < 2)
					return default;
				let nvt = EVT.Vector(sclTy, vntNumElms);
				if (!mTLI.IsTypeLegal(nvt) || !mTLI.IsTypeLegal(scalar.Type))
					return default;
				let res = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, nvt, scalar);
				return mDAG.GetBitcast(type, res);
			}
		}
		// Fold any combination of BUILD_VECTOR or UNDEF nodes into one BUILD_VECTOR.
		// We have already tested above for an UNDEF only concatenation.
		// fold (concat_vectors (BUILD_VECTOR A, B, ...), (BUILD_VECTOR C, D, ...))
		// -> (BUILD_VECTOR A, B, ..., C, D, ...)
		bool IsBuildVectorOrUndef(SDValue op) => op.IsUndef || (ISD.BUILD_VECTOR == op.Opcode);
		if (n.AllOperands(scope => IsBuildVectorOrUndef))
		{
			let opnds = scope List<SDValue>();
			let svt = type.Scalar;
			var minVT = svt;
			if (!svt.IsFloatingPoint)
			{
				// If BUILD_VECTOR are from built from integer, they may have different
				// operand types. Get the smallest type and truncate all operands to it.
				var foundMinVT = false;
				for (let op in n.Operands)
				{
					if (ISD.BUILD_VECTOR == op.Opcode)
					{
						let opSVT = op[0].Type;
						minVT = (!foundMinVT || opSVT.BitsLE(minVT)) ? opSVT : minVT;
						foundMinVT = true;
					}
				}
			}
			for (let op in n.Operands)
			{
				let opVT = op.Type;
				let numElts = opVT.Count;
				if (op.IsUndef)
					for (int extra = numElts; extra > 0; extra--)
			opnds.Add(mDAG.GetUndef(minVT));
				if (ISD.BUILD_VECTOR == op.Opcode)
				{
					if (svt.IsFloatingPoint)
						opnds.AddRange(op.mNode.Operands);
					else
					{
						for (int i = 0; i != numElts; i++)
							opnds.Add(mDAG.GetNode(ISD.TRUNCATE, n, minVT, op[i]));
					}
				}
			}
			return mDAG.GetBuildVector(type, n, opnds);
		}
		let v = CombineConcatVectorOfSplats(n, mDAG, mTLI, mLegalTypes, mLegalOperations);
		if (v.IsValid)
			return v;
		// Fold CONCAT_VECTORS of only bitcast scalars (or undef) to BUILD_VECTOR.
		// FIXME: Add support for concat_vectors(bitcast(vec0),bitcast(vec1),...).
		let v = CombineConcatVectorOfScalars(n, mDAG);
		if (v.IsValid)
			return v;
		if ((mLevel <= CombineLevel.AfterLegalizeVectorOps) && mTLI.IsTypeLegal(type))
		{
			// Fold CONCAT_VECTORS of CONCAT_VECTORS (or undef) to VECTOR_SHUFFLE.
			let v = CombineConcatVectorOfConcatVectors(n, mDAG);
			if (v.IsValid)
				return v;
			// Fold CONCAT_VECTORS of EXTRACT_SUBVECTOR (or undef) to VECTOR_SHUFFLE.
			let v = CombineConcatVectorOfExtracts(n, mDAG);
			if (v.IsValid)
				return v;
		}
		let v = CombineConcatVectorOfCasts(n, mDAG);
		if (v.IsValid)
			return v;
		let v = CombineConcatVectorOfShuffleAndItsOperands(n, mDAG, mTLI, mLegalTypes, mLegalOperations);
		if (v.IsValid)
			return v;
		// Type legalization of vectors and DAG canonicalization of SHUFFLE_VECTOR
		// nodes often generate nop CONCAT_VECTOR nodes. Scan the CONCAT_VECTOR
		// operands and look for a CONCAT operations that place the incoming vectors
		// at the exact same location.
		// For scalable vectors, EXTRACT_SUBVECTOR indexes are implicitly scaled.
		SDValue singleSource = default;
		let partNumElem = n[0].Type.Count;
		let e = n.NumOperands;
		for (int i = 0; i != e; i++)
		{
			let op = n[i];
			if (op.IsUndef)
				continue;
			// Check if this is the identity extract:
			if (op.Opcode != ISD.EXTRACT_SUBVECTOR)
				return default;
			// Find the single incoming vector for the extract_subvector.
			if (singleSource.mNode != null)
			{
				if (op[0] != singleSource)
					return default;
			}
			else
			{
				singleSource = op[0];
				// Check the source type is the same as the type of the result.
				// If not, this concat may extend the vector, so we can not
				// optimize it away.
				if (singleSource.Type != n.GetType(0))
					return default;
			}
			// Check that we are reading from the identity index.
			int identityIndex = i * partNumElem;
			if (op.GetConstantOperandAPInt(1) != ((uint64)identityIndex))
				return default;
		}
		if (singleSource.mNode != null)
			return singleSource;
		return default;
	}

	SDValue VisitVECTORINTERLEAVE(SDNode n)
	{
		// Check to see if all operands are identical.
		if (!Algorithms.AllEqual(n.Operands))
			return default;
		// Check to see if the identical operand is a splat.
		if (!mDAG.IsSplatValue(n[0]))
			return default;
		// interleave splat(X), splat(X).... --> splat(X), splat(X)....
		let ops = scope List<SDValue>();
		ops.AddRange(n.Operands);
		return CombineTo(n, ops);
	}
}
