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
	/// Some bits of a vector that a node holds.
	struct ExtractedBits
	{
		public SDNode mProducer;
		public int mBitPos;
		// The producer may be wider than that.
		public int mNumBits;

		public this(SDNode producer, int bitPos, int numBits)
		{
			mProducer = producer;
			mBitPos = bitPos;
			mNumBits = numBits;
		}
	}

	/// Whether a shuffle takes the elements of its first operand in order, moved by one so that the given first or last one becomes free.
	bool IsShiftByOneMask(Span<int32> mask, int insIndex)
	{
		for (let i < mask.Length)
		{
			if ((i == insIndex) || (mask[i] < 0))
				continue;
			if (((insIndex == 0) && (mask[i] == i - 1)) || ((insIndex == mask.Length - 1) && (mask[i] == i + 1)))
				continue;
			return false;
		}
		return true;
	}

	/// Merge an insertion into an existing shuffle:
	/// (insert_vector_elt (vector_shuffle X, Y, Mask),
	///                   .(extract_vector_elt X, N), InsIndex)
	///   --> (vector_shuffle X, Y, NewMask)
	///  and variations where shuffle operands may be CONCAT_VECTORS.
	bool MergeEltWithShuffle(ref SDValue x, ref SDValue y, Span<int32> mask, List<int32> newMask, SDValue elt, int insIndex)
	{
		if ((elt.Opcode != ISD.EXTRACT_VECTOR_ELT) || !(elt[1].mNode is ConstantSDNode))
			return false;
		// Vec's operand 0 is using indices from 0 to N-1 and
		// operand 1 from N to 2N - 1, where N is the number of
		// elements in the vectors.
		let insertVal0 = elt[0];
		int elementOffset = -1;
		// We explore the inputs of the shuffle in order to see if we find the
		// source of the extract_vector_elt. If so, we can use it to modify the
		// shuffle rather than perform an insert_vector_elt.
		let argWorkList = scope List<(int, SDValue)>();
		argWorkList.Add((mask.Length, y));
		argWorkList.Add((0, x));
		while (!argWorkList.IsEmpty)
		{
			int argOffset = 0;
			SDValue argVal = default;
			(argOffset, argVal) = argWorkList.PopBack();
			if (argVal == insertVal0)
			{
				elementOffset = argOffset;
				break;
			}
			// Peek through concat_vector.
			if (argVal.Opcode == ISD.CONCAT_VECTORS)
			{
				int currentArgOffset = argOffset + argVal.Type.Count;
				let step = argVal[0].Type.Count;
				for (int i = argVal.NumOperands - 1; i >= 0; i--)
				{
					currentArgOffset -= step;
					argWorkList.Add((currentArgOffset, argVal[i]));
				}
				// Make sure we went through all the elements and did not screw up index
				// computation.
			}
		}
		// If we failed to find a match, see if we can replace an UNDEF shuffle
		// operand.
		if (elementOffset == -1)
		{
			if (!y.IsUndef || (insertVal0.Type != y.Type))
				return false;
			elementOffset = mask.Length;
			y = insertVal0;
		}
		newMask..Clear().AddRange(mask);
		newMask[insIndex] = (int32)((uint64)elementOffset + elt.GetConstantOperand(1));
		return true;
	}

	/// Merge an insertion into an existing shuffle:
	/// (insert_vector_elt (vector_shuffle X, Y), (extract_vector_elt X, N),
	/// InsIndex)
	///   --> (vector_shuffle X, Y) and variations where shuffle operands may be
	///   CONCAT_VECTORS.
	SDValue MergeInsertEltWithShuffle(SDNode n, int insIndex)
	{
		let insertVal = n[1];
		var vec = n[0];
		let svn = vec.mNode as ShuffleVectorSDNode;
		if ((svn == null) || !vec.HasOneUse)
			return default;
		let mask = svn.Mask;
		var x = vec[0];
		var y = vec[1];
		let newMask = scope List<int32>(mask);
		if (MergeEltWithShuffle(ref x, ref y, mask, newMask, insertVal, insIndex))
		{
			let legalShuffle = mTLI.BuildLegalVectorShuffle(vec.Type, n, x, y, newMask, mDAG);
			if (legalShuffle.IsValid)
				return legalShuffle;
		}
		return default;
	}

	/// Convert a disguised subvector insertion into a shuffle:
	/// insert_vector_elt V, (bitcast X from vector type), IdxC -->
	/// bitcast(shuffle (bitcast V), (extended X), Mask)
	/// Note: We do not use an insert_subvector node because that requires a
	/// legal subvector type.
	SDValue CombineInsertEltToShuffle(SDNode n, int insIndex)
	{
		let insertVal = n[1];
		if ((insertVal.Opcode != ISD.BITCAST) || !insertVal.HasOneUse || !insertVal[0].Type.IsVector)
			return default;
		let subVec = insertVal[0];
		let destVec = n[0];
		let subVecVT = subVec.Type;
		let type = destVec.Type;
		let numSrcElts = subVecVT.Count;
		// Bail out if the inserted value is larger than the vector element, as
		// insert_vector_elt performs an implicit truncation in this case.
		if (insertVal.Type != type.Scalar)
			return default;
		// If the source only has a single vector element, the cost of creating adding
		// it to a vector is likely to exceed the cost of a insert_vector_elt.
		if (numSrcElts == 1)
			return default;
		int extendRatio = type.Bits / subVecVT.Bits;
		int numMaskVals = extendRatio * numSrcElts;
		// Step 1: Create a shuffle mask that implements this insert operation. The
		// vector that we are inserting into will be operand 0 of the shuffle, so
		// those elements are just 'i'. The inserted subvector is in the first
		// positions of operand 1 of the shuffle. Example:
		// insert v4i32 V, (v2i16 X), 2 --> shuffle v8i16 V', X', {0,1,2,3,8,9,6,7}
		let mask = scope List<int32>()..Resize(numMaskVals);
		for (int i = 0; i != numMaskVals; i++)
		{
			if ((i / numSrcElts) == insIndex)
				mask[i] = (int32)((i % numSrcElts) + numMaskVals);
			else
				mask[i] = (int32)i;
		}
		// Bail out if the target can not handle the shuffle we want to create.
		let subVecEltVT = subVecVT.Scalar;
		let shufVT = EVT.Vector(subVecEltVT, numMaskVals, subVecVT.IsScalableVector);
		if (!mTLI.IsShuffleMaskLegal(mask, shufVT))
			return default;
		// Step 2: Create a wide vector from the inserted source vector by appending
		// undefined elements. This is the same size as our destination vector.
		SDLoc loc = n;
		let concatOps = scope List<SDValue>()..Resize(extendRatio, mDAG.GetUndef(subVecVT));
		concatOps[0] = subVec;
		let paddedSubV = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, shufVT, concatOps);
		// Step 3: Shuffle in the padded subvector.
		let destVecBC = mDAG.GetBitcast(shufVT, destVec);
		let shuf = mDAG.GetVectorShuffle(shufVT, loc, destVecBC, paddedSubV, mask);
		AddToWorklist(paddedSubV.mNode);
		AddToWorklist(destVecBC.mNode);
		AddToWorklist(shuf.mNode);
		return mDAG.GetBitcast(type, shuf);
	}

	/// Combine insert(shuffle(load, <u,0,1,2>), load, 0) into a single load if
	/// possible and the new load will be quick. We use more loads but less shuffles
	/// and inserts.
	SDValue CombineInsertEltToLoad(SDNode n, int insIndex)
	{
		let type = n.GetType(0);
		// InsIndex is expected to be the first of last lane.
		if (!type.IsFixedLengthVector || ((insIndex != 0) && (insIndex != (type.Count - 1))))
			return default;
		// Look for a shuffle with the mask u,0,1,2,3,4,5,6 or 1,2,3,4,5,6,7,u
		// depending on the InsIndex.
		let shuffle = n[0].mNode as ShuffleVectorSDNode;
		var scalar = n[1];
		if ((shuffle == null) || !IsShiftByOneMask(shuffle.Mask, insIndex))
			return default;
		// We optionally skip over an extend so long as both loads are extended in the
		// same way from the same type.
		int extend = 0;
		if ((scalar.Opcode == ISD.ZERO_EXTEND) || (scalar.Opcode == ISD.SIGN_EXTEND) || (scalar.Opcode == ISD.ANY_EXTEND))
		{
			extend = scalar.Opcode;
			scalar = scalar[0];
		}
		let scalarLoad = scalar.mNode as LoadSDNode;
		if (scalarLoad == null)
			return default;
		var vec = shuffle[0];
		if (extend != 0)
		{
			if (vec.Opcode != extend)
				return default;
			vec = vec[0];
		}
		let vecLoad = vec.mNode as LoadSDNode;
		if ((vecLoad == null) || (vec.Type.Scalar != scalar.Type))
			return default;
		int eltSize = scalarLoad.GetType(0).ScalarBits;
		if ((eltSize == 0) || ((eltSize % 8) != 0) || !scalarLoad.IsSimple || !vecLoad.IsSimple || (vecLoad.ExtensionType != LoadExtType.NonExtLoad) ||
			(scalarLoad.ExtensionType != LoadExtType.NonExtLoad) || (scalarLoad.AddressSpace != vecLoad.AddressSpace))
			return default;
		// Check that the offset between the pointers to produce a single continuous
		// load.
		if (insIndex == 0)
		{
			if (!mDAG.AreNonVolatileConsecutiveLoads(scalarLoad, vecLoad, eltSize / 8, -1))
				return default;
		}
		else
		{
			if (!mDAG.AreNonVolatileConsecutiveLoads(vecLoad, scalarLoad, (type.Count * eltSize) / 8, -1))
				return default;
		}
		// And that the new unaligned load will be fast.
		int isFast;
		let newAlign = MathExtras.CommonAlignment(vecLoad.Align, (uint64)(eltSize / 8));
		if (!mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, vec.Type, vecLoad.AddressSpace, newAlign, vecLoad.mMMO.mFlags, out isFast) || (isFast == 0))
			return default;
		// Calculate the new Ptr and create the new load.
		SDLoc loc = n;
		var ptr = scalarLoad.BasePtr;
		if (insIndex != 0)
			ptr = mDAG.GetNode(ISD.ADD, loc, ptr.Type, vecLoad.BasePtr, mDAG.GetConstant((uint64)(eltSize / 8), loc, ptr.Type));
		let ptrInfo = (insIndex == 0) ? scalarLoad.PointerInfo : vecLoad.PointerInfo.WithOffset(eltSize / 8);
		let load = mDAG.GetLoad(vecLoad.GetType(0), loc, scalarLoad.Chain, ptr, ptrInfo, newAlign);
		mDAG.MakeEquivalentMemoryOrdering(scalarLoad, load.GetValue(1));
		mDAG.MakeEquivalentMemoryOrdering(vecLoad, load.GetValue(1));
		return (extend != 0) ? mDAG.GetNode((int32)extend, loc, type, load) : load;
	}

	SDValue VisitINSERTVECTORELT(SDNode n)
	{
		let inVec = n[0];
		let inVal = n[1];
		var eltNo = n[2];
		SDLoc loc = n;
		var type = inVec.Type;
		let indexC = eltNo.mNode as ConstantSDNode;
		// Insert into out-of-bounds element is undefined.
		if ((indexC != null) && type.IsFixedLengthVector && (indexC.ZExtValue >= (uint64)type.Count))
			return mDAG.GetUndef(type);
		// Remove redundant insertions:
		// (insert_vector_elt x (extract_vector_elt x idx) idx) -> x
		if ((inVal.Opcode == ISD.EXTRACT_VECTOR_ELT) && (inVec == inVal[0]) && (eltNo == inVal[1]))
			return inVec;
		// Remove insert of UNDEF/POISON elements.
		if (inVal.IsUndef)
		{
			if ((inVal.Opcode == ISD.POISON) || (inVec.Opcode == ISD.UNDEF))
				return inVec;
			return mDAG.GetFreeze(inVec);
		}
		if (indexC == null)
		{
			// If this is variable insert to undef vector, it might be better to splat:
			// inselt undef, InVal, EltNo --> build_vector < InVal, InVal, ... >
			if (inVec.IsUndef && mTLI.ShouldSplatInsEltVarIndex(type))
				return mDAG.GetSplat(type, loc, inVal);
			// Extend this type to be byte-addressable
			let oldVT = type;
			var eltVT = type.Scalar;
			let isByteSized = eltVT.IsByteSized;
			if (!isByteSized)
			{
				eltVT = eltVT.ChangeTypeToInteger().RoundInteger;
				type = type.ChangeElementType(eltVT);
			}
			// Check if this operation will be handled the default way for its type.
			bool IsTypeDefaultHandled(EVT type) => (mTLI.GetTypeAction(type) == .SplitVector) ||
				mTLI.IsOperationExpand(ISD.INSERT_VECTOR_ELT, type);
			// Check if this operation is illegal and will be handled the default way,
			// even after extending the type to be byte-addressable.
			if (IsTypeDefaultHandled(oldVT) && IsTypeDefaultHandled(type))
			{
				// For each dynamic insertelt, the default way will save the vector to
				// the stack, store at an offset, and load the modified vector. This can
				// dramatically increase code size if we have a chain of insertelts on a
				// large vector: requiring O(V*C) stores/loads where V = length of
				// vector and C is length of chain. If each insertelt is only fed into the
				// next, the vector is write-only across this chain, and we can just
				// save once before the chain and load after in O(V + C) operations.
				let seq = scope List<SDNode>()..Add(n);
				int numDynamic = 1;
				while (true)
				{
					let inVec = seq.Back[0];
					if (inVec.Opcode != ISD.INSERT_VECTOR_ELT)
						break;
					seq.Add(inVec.mNode);
					numDynamic += (!(inVec[2].mNode is ConstantSDNode)) ? 1 : 0;
				}
				// It always and only makes sense to lower this sequence when we have more
				// than one dynamic insertelt, since we will not have more than V constant
				// insertelts, so we will be reducing the total number of stores+loads.
				if (numDynamic > 1)
				{
					// In cases where the vector is illegal it will be broken down into
					// parts and stored in parts - we should use the alignment for the
					// smallest part.
					let smallestAlign = mDAG.GetReducedAlign(type, false);
					let stackPtr = mDAG.CreateStackTemporary(type.StoreSize, smallestAlign);
					let mf = mDAG.mMF;
					let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
					let ptrInfo = MachinePointerInfo.FixedStack(mf, frameIndex);
					// Save the vector to the stack
					var inVec = seq.Back[0];
					if (!isByteSized)
						inVec = mDAG.GetNode(ISD.ANY_EXTEND, loc, type, inVec);
					var store = mDAG.GetStore(mDAG.EntryNode, loc, inVec, stackPtr, ptrInfo, smallestAlign);
					// Lower each dynamic insertelt to a store
					for (let n in seq.Reversed)
					{
						var elmnt = n[1];
						let index = n[2];
						// Check if we have to extend the element type
						if (!isByteSized && elmnt.Type.BitsLT(eltVT))
							elmnt = mDAG.GetNode(ISD.ANY_EXTEND, loc, eltVT, elmnt);
						// Store the new element. This may be larger than the vector element
						// type, so use a truncating store.
						let eltPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, type, index);
						let eltVT = elmnt.Type;
						store = mDAG.GetTruncStore(store, loc, elmnt, eltPtr, MachinePointerInfo.UnknownStack(mf), eltVT, MathExtras.CommonAlignment(smallestAlign,
							(uint64)(eltVT.Bits / 8)));
					}
					// Load the saved vector from the stack
					let load = mDAG.GetLoad(type, loc, store, stackPtr, ptrInfo, smallestAlign);
					let loadV = load.GetValue(0);
					return isByteSized ? loadV : mDAG.GetAnyExtOrTrunc(loadV, loc, oldVT);
				}
			}
			return default;
		}
		if (type.IsScalableVector)
			return default;
		let numElts = type.Count;
		// We must know which element is being inserted for folds below here.
		int elt = (int)indexC.ZExtValue;
		// Handle <1 x ???> vector insertion special cases.
		if (numElts == 1)
		{
			// insert_vector_elt(x, extract_vector_elt(y, 0), 0) -> y
			if ((inVal.Opcode == ISD.EXTRACT_VECTOR_ELT) && (inVal[0].Type == type) && SDPattern.IsNullConstant(inVal[1]))
				return inVal[0];
		}
		// Canonicalize insert_vector_elt dag nodes.
		// Example:
		// (insert_vector_elt (insert_vector_elt A, Idx0), Idx1)
		// -> (insert_vector_elt (insert_vector_elt A, Idx1), Idx0)
		// Do this only if the child insert_vector node has one use; also
		// do this only if indices are both constants and Idx1 < Idx0.
		if ((inVec.Opcode == ISD.INSERT_VECTOR_ELT) && inVec.HasOneUse && (inVec[2].mNode is ConstantSDNode))
		{
			int otherElt = (int)inVec.GetConstantOperand(2);
			if (elt < otherElt)
			{
				// Swap nodes.
				let newOp = mDAG.GetNode(ISD.INSERT_VECTOR_ELT, loc, type, inVec[0], inVal, eltNo);
				AddToWorklist(newOp.mNode);
				return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, inVec.mNode, type, newOp, inVec[1], inVec[2]);
			}
		}
		let shuf = MergeInsertEltWithShuffle(n, elt);
		if (shuf.IsValid)
			return shuf;
		let shuf = CombineInsertEltToShuffle(n, elt);
		if (shuf.IsValid)
			return shuf;
		let shuf = CombineInsertEltToLoad(n, elt);
		if (shuf.IsValid)
			return shuf;
		// Attempt to convert an insert_vector_elt chain into a legal build_vector.
		if (!mLegalOperations || mTLI.IsOperationLegal(ISD.BUILD_VECTOR, type))
		{
			// vXi1 vector - we don't need to recurse.
			if (numElts == 1)
				return mDAG.GetBuildVector(type, loc, SDValue[?](inVal));
			// If we haven't already collected the element, insert into the op list.
			var maxEltVT = inVal.Type;
			void AddBuildVectorOp(List<SDValue> ops, SDValue elt, int idx)
			{
				if (!ops[idx].IsValid)
				{
					ops[idx] = elt;
					if (type.IsInteger)
					{
						let eltVT = elt.Type;
						maxEltVT = maxEltVT.BitsGE(eltVT) ? maxEltVT : eltVT;
					}
				}
			}
			// Ensure all the operands are the same value type, fill any missing
			// operands with UNDEF and create the BUILD_VECTOR.
			SDValue CanonicalizeBuildVector(List<SDValue> ops, bool freezeUndef = false)
			{
				let undefOp = freezeUndef ? mDAG.GetFreeze(mDAG.GetUndef(maxEltVT)) : mDAG.GetUndef(maxEltVT);
				for (var op in ref ops)
				{
					if (op.IsValid)
						op = type.IsInteger ? mDAG.GetAnyExtOrTrunc(op, loc, maxEltVT) : op;
					else
						op = undefOp;
				}
				return mDAG.GetBuildVector(type, loc, ops);
			}
			let ops = scope List<SDValue>()..Resize(numElts, SDValue());
			ops[elt] = inVal;
			// Recurse up a INSERT_VECTOR_ELT chain to build a BUILD_VECTOR.
			for (var curVec = inVec; curVec.IsValid; )
			{
				// UNDEF - build new BUILD_VECTOR from already inserted operands.
				if (curVec.IsUndef)
					return CanonicalizeBuildVector(ops);
				// FREEZE(UNDEF) - build new BUILD_VECTOR from already inserted operands.
				if (SDPattern.IsFreezeUndef(curVec.mNode) && curVec.HasOneUse)
					return CanonicalizeBuildVector(ops, true);
				// BUILD_VECTOR - insert unused operands and build new BUILD_VECTOR.
				if ((curVec.Opcode == ISD.BUILD_VECTOR) && curVec.HasOneUse)
				{
					for (int i = 0; i != numElts; i++)
						AddBuildVectorOp(ops, curVec[i], i);
					return CanonicalizeBuildVector(ops);
				}
				// SCALAR_TO_VECTOR - insert unused scalar and build new BUILD_VECTOR.
				if ((curVec.Opcode == ISD.SCALAR_TO_VECTOR) && curVec.HasOneUse)
				{
					AddBuildVectorOp(ops, curVec[0], 0);
					return CanonicalizeBuildVector(ops);
				}
				// INSERT_VECTOR_ELT - insert operand and continue up the chain.
				if ((curVec.Opcode == ISD.INSERT_VECTOR_ELT) && curVec.HasOneUse)
				{
					if (let curIdx = curVec[2].mNode as ConstantSDNode)
					{
						if (curIdx.APIntValue.ULt((uint64)numElts))
						{
							int idx = (int)curIdx.ZExtValue;
							AddBuildVectorOp(ops, curVec[1], idx);
							// Found entire BUILD_VECTOR.
							if (Algorithms.AllOf(ops, scope (op) => op.IsValid))
								return CanonicalizeBuildVector(ops);
							curVec = curVec.mNode[0];
							continue;
						}
					}
				}
				// VECTOR_SHUFFLE - if all the operands match the shuffle's sources,
				// update the shuffle mask (and second operand if we started with unary
				// shuffle) and create a new legal shuffle.
				if ((curVec.Opcode == ISD.VECTOR_SHUFFLE) && curVec.HasOneUse)
				{
					let svn = (ShuffleVectorSDNode)curVec.mNode;
					var lhs = svn[0];
					var rhs = svn[1];
					let mask = scope List<int32>(svn.Mask);
					var merged = true;
					for (int i < ops.Count)
					{
						let op = ops[i];
						if (op.IsValid)
						{
							let newMask = scope List<int32>();
							if (!MergeEltWithShuffle(ref lhs, ref rhs, mask, newMask, op, i))
							{
								merged = false;
								break;
							}
							mask..Clear().AddRange(newMask);
						}
					}
					if (merged)
					{
						let newShuffle = mTLI.BuildLegalVectorShuffle(type, loc, lhs, rhs, mask, mDAG);
						if (newShuffle.IsValid)
							return newShuffle;
					}
				}
				if (!mLegalOperations)
				{
					let isNull = SDPattern.IsNullConstant(inVal);
					// We can convert to AND/OR mask if all insertions are zero or -1
					// respectively.
					if ((isNull || SDPattern.IsAllOnesConstant(inVal)) && Algorithms.AllOf(ops, scope (op) => !op.IsValid || (op == inVal)) &&
						(Algorithms.CountIf<SDValue>((Span<SDValue>)ops, scope (op) => op == inVal) >= 2))
					{
						let zero = mDAG.GetConstant(0, loc, maxEltVT);
						let allOnes = mDAG.GetAllOnesConstant(loc, maxEltVT);
						let mask = scope List<SDValue>()..Resize(numElts);
						// Build the mask and return the corresponding DAG node.
						SDValue BuildMaskAndNode(SDValue trueVal, SDValue falseVal, int32 maskOpcode)
						{
							var insertedEltMask = APInt.Zero(numElts);
							for (int i = 0; i != numElts; i++)
							{
								mask[i] = ops[i].IsValid ? trueVal : falseVal;
								if (ops[i].IsValid)
									insertedEltMask.SetBit(i);
							}
							// Make sure to freeze the source vector in case any of the elements
							// overwritten by the insert may be poison. Otherwise those elements
							// could end up being poison instead of 0/-1 after the AND/OR.
							curVec = mDAG.GetFreeze(curVec, insertedEltMask, true);
							return mDAG.GetNode(maskOpcode, loc, type, curVec, mDAG.GetBuildVector(type, loc, mask));
						}
						// If all elements are zero, we can use AND with all ones.
						if (isNull)
							return BuildMaskAndNode(zero, allOnes, ISD.AND);
						// If all elements are -1, we can use OR with zero.
						return BuildMaskAndNode(allOnes, zero, ISD.OR);
					}
				}
				// Failed to find a match in the chain - bail.
				break;
			}
			// See if we can fill in the missing constant elements as zeros.
			// TODO: Should we do this for any constant?
			var demandedZeroElts = APInt.Zero(numElts);
			for (int i = 0; i != numElts; i++)
			{
				if (!ops[i].IsValid)
					demandedZeroElts.SetBit(i);
			}
			if (mDAG.MaskedVectorIsZero(inVec, demandedZeroElts))
			{
				let zero = type.IsInteger ? mDAG.GetConstant(0, loc, maxEltVT) : mDAG.GetConstantFP(0, loc, maxEltVT);
				for (int i = 0; i != numElts; i++)
				{
					if (!ops[i].IsValid)
						ops[i] = zero;
				}
				return CanonicalizeBuildVector(ops);
			}
		}
		return default;
	}

	/// Transform a vector binary operation into a scalar binary operation by moving
	/// the math/logic after an extract element of a vector.
	SDValue ScalarizeExtractedBinOp(SDNode extElt, SelectionDAG dag, SDLoc loc, bool legalTypes)
	{
		let tli = dag.mTLI;
		let vec = extElt[0];
		var index = extElt[1];
		let indexC = index.mNode as ConstantSDNode;
		int32 opc = vec.Opcode;
		if ((indexC == null) || !vec.HasOneUse || (!tli.IsBinOp(opc) && (opc != ISD.SETCC)) || (vec.mNode.NumValues != 1))
			return default;
		// Targets may want to avoid this to prevent an expensive register transfer.
		if (!tli.ShouldScalarizeBinop(vec))
			return default;
		let resVT = extElt.GetType(0);
		if ((opc == ISD.SETCC) && ((resVT != vec.Type.Scalar) || legalTypes))
			return default;
		// Extracting an element of a vector constant is constant-folded, so this
		// transform is just replacing a vector op with a scalar op while moving the
		// extract.
		var op0 = vec[0];
		var op1 = vec[1];
		APInt splatVal = default;
		if (!IsAnyConstantBuildVector(op0, true) && !SDPattern.IsConstantSplatVector(op0.mNode, out splatVal) && !IsAnyConstantBuildVector(op1, true) &&
			!SDPattern.IsConstantSplatVector(op1.mNode, out splatVal))
			return default;
		// extractelt (op X, C), IndexC --> op (extractelt X, IndexC), C'
		// extractelt (op C, X), IndexC --> op C', (extractelt X, IndexC)
		if (opc == ISD.SETCC)
		{
			let opVT = op0.Type.Scalar;
			op0 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, opVT, op0, index);
			op1 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, opVT, op1, index);
			var newVal = dag.GetSetCC(loc, resVT, op0, op1, ((CondCodeSDNode)vec.mNode[2].mNode).mCondition);
			// We may need to sign- or zero-extend the result to match the same
			// behaviour as the vector version of SETCC.
			let vecBoolContents = tli.GetBooleanContents(vec.Type);
			if ((resVT != MVT.i1) && (vecBoolContents != BooleanContent.Undefined) && (vecBoolContents != tli.GetBooleanContents(resVT)))
			{
				if (vecBoolContents == BooleanContent.ZeroOrNegativeOne)
					newVal = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, resVT, newVal, dag.GetValueType(MVT.i1));
				else
					newVal = dag.GetZeroExtendInReg(newVal, loc, MVT.i1);
			}
			return newVal;
		}
		op0 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, resVT, op0, index);
		op1 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, resVT, op1, index);
		return dag.GetNode(opc, loc, resVT, op0, op1);
	}

	/// Given a ISD::EXTRACT_VECTOR_ELT, which is a glorified bit sequence extract,
	/// recursively analyse all of it's users. and try to model themselves as
	/// bit sequence extractions. If all of them agree on the new, narrower element
	/// type, and all of them can be modelled as ISD::EXTRACT_VECTOR_ELT's of that
	/// new element type, do so now.
	/// This is mainly useful to recover from legalization that scalarized
	/// the vector as wide elements, but tries to rebuild it with narrower elements.
	/// Some more nodes could be modelled if that helps cover interesting patterns.
	bool RefineExtractVectorEltIntoMultipleNarrowExtractVectorElts(SDNode n)
	{
		// We perform this optimization post type-legalization because
		// the type-legalizer often scalarizes integer-promoted vectors.
		// Performing this optimization before may cause legalizaton cycles.
		if ((mLevel != CombineLevel.AfterLegalizeVectorOps) && (mLevel != CombineLevel.AfterLegalizeTypes))
			return false;
		// TODO: Add support for big-endian.
		if (mDAG.mDataLayout.mBigEndian)
			return false;
		let vecOp = n[0];
		let vecVT = vecOp.Type;
		// We must start with a constant extraction index.
		let indexC = n[1].mNode as ConstantSDNode;
		if (indexC == null)
			return false;
		// TODO: deal with the case of implicit anyext of the extraction.
		int vecEltBitWidth = vecVT.ScalarBits;
		let scalarVT = n.GetType(0);
		if (vecVT.Scalar != scalarVT)
			return false;
		// TODO: deal with the cases other than everything being integer-typed.
		if (!scalarVT.IsScalarInteger)
			return false;
		let worklist = scope List<ExtractedBits>();
		let leafs = scope List<ExtractedBits>();
		// We start at the "root" ISD::EXTRACT_VECTOR_ELT.
		worklist.Add(.(n, vecEltBitWidth * (int)indexC.ZExtValue, vecEltBitWidth));
		while (!worklist.IsEmpty)
		{
			var e = worklist.PopBack();
			// Does the node not even use any of the VecOp bits?
			if (!((e.mNumBits > 0) && (e.mBitPos < vecVT.Bits) && ((e.mBitPos + e.mNumBits) <= vecVT.Bits)))
				return false;
			// Let's allow the other combines clean this up first.
			// Did we fail to model any of the users of the Producer?
			var producerIsLeaf = false;
			// Look at each user of this Producer.
			for (let user in e.mProducer.Users)
			{
				switch (user.mOpcode)
				{
				// TODO: support ISD::BITCAST
				// TODO: support ISD::ANY_EXTEND
				// TODO: support ISD::ZERO_EXTEND
				// TODO: support ISD::SIGN_EXTEND
				case ISD.TRUNCATE:
					worklist.Add(.(user, e.mBitPos, user.GetType(0).Bits));
				// TODO: support ISD::SRA
				// TODO: support ISD::SHL
				case ISD.SRL:
					let shAmtC = user[1].mNode as ConstantSDNode;
					if ((user[0].mNode == e.mProducer) && (shAmtC != null))
					{
						// Logical right-shift means that we start extraction later,
						// but stop it at the same position we did previously.
						int shAmt = (int)shAmtC.ZExtValue;
						worklist.Add(.(user, e.mBitPos + shAmt, e.mNumBits - shAmt));
						break;
					}
					fallthrough;
				default:
					producerIsLeaf = true;
					// Profitability check: all users that we can not model
					//                      must be ISD::BUILD_VECTOR's.
					if (user.mOpcode != ISD.BUILD_VECTOR)
						return false;
				}
			}
			if (producerIsLeaf)
				leafs.Add(e);
		}
		let newVecEltBitWidth = leafs.Front.mNumBits;
		// If we are still at the same element granularity, give up,
		if (newVecEltBitWidth == vecEltBitWidth)
			return false;
		// The vector width must be a multiple of the new element width.
		if ((vecVT.Bits % newVecEltBitWidth) != 0)
			return false;
		// All leafs must agree on the new element width.
		// All leafs must not expect any "padding" bits ontop of that width.
		// All leafs must start extraction from multiple of that width.
		if (!Algorithms.AllOf(leafs, scope (e) => (e.mNumBits == newVecEltBitWidth) && (e.mProducer.GetType(0).Bits == newVecEltBitWidth) &&
			((e.mBitPos % newVecEltBitWidth) == 0)))
			return false;
		let newScalarVT = EVT.Integer(newVecEltBitWidth);
		let newVecVT = EVT.Vector(newScalarVT, vecVT.Bits / newVecEltBitWidth);
		if (mLegalTypes && !(mTLI.IsTypeLegal(newScalarVT) && mTLI.IsTypeLegal(newVecVT)))
			return false;
		if (mLegalOperations && !(mTLI.IsOperationLegalOrCustom(ISD.BITCAST, newVecVT) && mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_VECTOR_ELT, newVecVT)))
			return false;
		let newVecOp = mDAG.GetBitcast(newVecVT, vecOp);
		for (let e in leafs)
		{
			SDLoc loc = e.mProducer;
			int newIndex = e.mBitPos / newVecEltBitWidth;
			let v = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, newScalarVT, newVecOp, mDAG.GetVectorIdxConstant((uint64)newIndex, loc));
			CombineTo(e.mProducer, v);
		}
		return true;
	}

	SDValue VisitEXTRACTVECTORELT(SDNode n)
	{
		var vecOp = n[0];
		var index = n[1];
		let scalarVT = n.GetType(0);
		let vecVT = vecOp.Type;
		if (vecOp.IsUndef)
			return mDAG.GetUndef(scalarVT);
		// extract_vector_elt (insert_vector_elt vec, val, idx), idx) -> val
		// This only really matters if the index is non-constant since other combines
		// on the constant elements already work.
		SDLoc loc = n;
		if ((vecOp.Opcode == ISD.INSERT_VECTOR_ELT) && (index == vecOp[2]))
		{
			let elt = vecOp[1];
			AddUsersToWorklist(vecOp.mNode);
			return vecVT.IsInteger ? mDAG.GetAnyExtOrTrunc(elt, loc, scalarVT) : elt;
		}
		// (vextract (scalar_to_vector val, 0) -> val
		if (vecOp.Opcode == ISD.SCALAR_TO_VECTOR)
		{
			// Only 0'th element of SCALAR_TO_VECTOR is defined.
			if (mDAG.IsKnownNeverZero(index))
				return mDAG.GetUndef(scalarVT);
			// Check if the result type doesn't match the inserted element type.
			// The inserted element and extracted element may have mismatched bitwidth.
			// As a result, EXTRACT_VECTOR_ELT may extend or truncate the extracted vector.
			let inOp = vecOp[0];
			if (inOp.Type != scalarVT)
			{
				if (inOp.Type.BitsGT(scalarVT))
					return mDAG.GetNode(ISD.TRUNCATE, loc, scalarVT, inOp);
				return mDAG.GetNode(ISD.ANY_EXTEND, loc, scalarVT, inOp);
			}
			return inOp;
		}
		// extract_vector_elt of out-of-bounds element -> UNDEF
		let indexC = index.mNode as ConstantSDNode;
		if ((indexC != null) && vecVT.IsFixedLengthVector && indexC.APIntValue.UGe((uint64)vecVT.Count))
			return mDAG.GetUndef(scalarVT);
		// extract_vector_elt (build_vector x, y), 1 -> y
		if ((((indexC != null) && (vecOp.Opcode == ISD.BUILD_VECTOR)) || (vecOp.Opcode == ISD.SPLAT_VECTOR)) && mTLI.IsTypeLegal(vecVT))
		{
			int32 indexVal = (vecOp.Opcode == ISD.BUILD_VECTOR) ? (int32)indexC.ZExtValue : 0;
			let elt = vecOp[indexVal];
			let inEltVT = elt.Type;
			if (vecOp.HasOneUse || mTLI.AggressivelyPreferBuildVectorSources(vecVT) || SDPattern.IsNullConstant(elt))
			{
				// Sometimes build_vector's scalar input types do not match result type.
				if (scalarVT == inEltVT)
					return elt;
				// TODO: It may be useful to truncate if free if the build_vector
				// implicitly converts.
			}
		}
		let bo = ScalarizeExtractedBinOp(n, mDAG, loc, mLegalTypes);
		if (bo.IsValid)
			return bo;
		if (vecVT.IsScalableVector)
			return default;
		// All the code from this point onwards assumes fixed width vectors, but it's
		// possible that some of the combinations could be made to work for scalable
		// vectors too.
		let numElts = vecVT.Count;
		int vecEltBitWidth = vecVT.ScalarBits;
		// See if the extracted element is constant, in which case fold it if its
		// a legal fp immediate.
		if ((indexC != null) && scalarVT.IsFloatingPoint)
		{
			let eltMask = APInt.OneBit(numElts, (int)indexC.ZExtValue);
			let knownElt = mDAG.ComputeKnownBits(vecOp, eltMask);
			if (knownElt.IsConstant)
			{
				let cstFP = APFloat(scalarVT.FloatKind, knownElt.Constant);
				if (mTLI.IsFPImmLegal(cstFP))
					return mDAG.GetConstantFP(cstFP, loc, scalarVT);
			}
		}
		// TODO: These transforms should not require the 'hasOneUse' restriction, but
		// there are regressions on multiple targets without it. We can end up with a
		// mess of scalar and vector code if we reduce only part of the DAG to scalar.
		if ((indexC != null) && (vecOp.Opcode == ISD.BITCAST) && vecVT.IsInteger && vecOp.HasOneUse)
		{
			// The vector index of the LSBs of the source depend on the endian-ness.
			let isLE = !mDAG.mDataLayout.mBigEndian;
			int extractIndex = (int)indexC.ZExtValue;
			// extract_elt (v2i32 (bitcast i64:x)), BCTruncElt -> i32 (trunc i64:x)
			int bcTruncElt = isLE ? 0 : (numElts - 1);
			let bcSrc = vecOp[0];
			if ((extractIndex == bcTruncElt) && bcSrc.Type.IsScalarInteger)
				return mDAG.GetAnyExtOrTrunc(bcSrc, loc, scalarVT);
			// TODO: Add support for SCALAR_TO_VECTOR implicit truncation.
			if (mLegalTypes && bcSrc.Type.IsInteger && (bcSrc.Opcode == ISD.SCALAR_TO_VECTOR) && (bcSrc.ScalarBits == bcSrc[0].ScalarBits))
			{
				// ext_elt (bitcast (scalar_to_vec i64 X to v2i64) to v4i32), TruncElt -->
				// trunc i64 X to i32
				var x = bcSrc[0];
				let xvt = x.Type;
				int xBitWidth = x.Bits;
				int scale = xBitWidth / vecEltBitWidth;
				bcTruncElt = isLE ? 0 : (scale - 1);
				// An extract element return value type can be wider than its vector
				// operand element type. In that case, the high bits are undefined, so
				// it's possible that we may need to extend rather than truncate.
				if ((extractIndex < scale) && (xBitWidth > vecEltBitWidth))
				{
					if (extractIndex != bcTruncElt)
					{
						int shiftIndex = isLE ? extractIndex : ((scale - 1) - extractIndex);
						x = mDAG.GetNode(ISD.SRL, loc, xvt, x, mDAG.GetShiftAmountConstant((uint64)(shiftIndex * vecEltBitWidth), xvt, loc));
					}
					return mDAG.GetAnyExtOrTrunc(x, loc, scalarVT);
				}
			}
		}
		// Transform: (EXTRACT_VECTOR_ELT( VECTOR_SHUFFLE )) -> EXTRACT_VECTOR_ELT.
		// We only perform this optimization before the op legalization phase because
		// we may introduce new vector instructions which are not backed by TD
		// patterns. For example on AVX, extracting elements from a wide vector
		// without using extract_subvector. However, if we can find an underlying
		// scalar value, then we can always use that.
		if ((indexC != null) && (vecOp.Opcode == ISD.VECTOR_SHUFFLE))
		{
			let shuf = (ShuffleVectorSDNode)vecOp.mNode;
			// Find the new index to extract from.
			var origElt = shuf.Mask[(int)indexC.ZExtValue];
			// Extracting an undef index is undef.
			if (origElt == -1)
				return mDAG.GetUndef(scalarVT);
			// Select the right vector half to extract from.
			SDValue svInVec = default;
			if (origElt < numElts)
				svInVec = vecOp[0];
			else
			{
				svInVec = vecOp[1];
				origElt -= (int32)numElts;
			}
			if (svInVec.Opcode == ISD.BUILD_VECTOR)
			{
				// TODO: Check if shuffle mask is legal?
				if (mLegalOperations && mTLI.IsOperationLegal(ISD.VECTOR_SHUFFLE, vecVT) && !vecOp.HasOneUse)
					return default;
				var inOp = svInVec[origElt];
				if (inOp.Type != scalarVT)
					inOp = mDAG.GetSExtOrTrunc(inOp, loc, scalarVT);
				return inOp;
			}
			// FIXME: We should handle recursing on other vector shuffles and
			// scalar_to_vector here as well.
			if (!mLegalOperations || mTLI.IsOperationLegal(ISD.EXTRACT_VECTOR_ELT, vecVT) || mTLI.IsOperationExpand(ISD.VECTOR_SHUFFLE, vecVT))
				return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, scalarVT, svInVec, mDAG.GetVectorIdxConstant((uint64)origElt, loc));
		}
		// If only EXTRACT_VECTOR_ELT nodes use the source vector we can
		// simplify it based on the (valid) extraction indices.
		if (Algorithms.AllOf(vecOp.mNode.Users, scope (use) => (use.mOpcode == ISD.EXTRACT_VECTOR_ELT) && (use[0] == vecOp) &&
			(use[1].mNode is ConstantSDNode)))
		{
			var demandedElts = APInt.Zero(numElts);
			for (let user in vecOp.mNode.Users)
			{
				let cstElt = (ConstantSDNode)user[1].mNode;
				if (cstElt.APIntValue.ULt((uint64)numElts))
					demandedElts.SetBit((int)cstElt.ZExtValue);
			}
			if (SimplifyDemandedVectorElts(vecOp, demandedElts, true))
			{
				// We simplified the vector operand of this extract element. If this
				// extract is not dead, visit it again so it is folded properly.
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
			let demandedBits = APInt.AllOnes(vecEltBitWidth);
			if (SimplifyDemandedBits(vecOp, demandedBits, demandedElts, true))
			{
				// We simplified the vector operand of this extract element. If this
				// extract is not dead, visit it again so it is folded properly.
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		if (RefineExtractVectorEltIntoMultipleNarrowExtractVectorElts(n))
			return SDValue(n, 0);
		// Everything under here is trying to match an extract of a loaded value.
		// If the result of load has to be truncated, then it's not necessarily
		// profitable.
		var bcNumEltsChanged = false;
		var extVT = vecVT.Scalar;
		let lvt = extVT;
		if (scalarVT.BitsLT(lvt) && !mTLI.IsTruncateFree(lvt, scalarVT))
			return default;
		if (vecOp.Opcode == ISD.BITCAST)
		{
			// Don't duplicate a load with other uses.
			if (!vecOp.HasOneUse)
				return default;
			let bcvt = vecOp[0].Type;
			if (!bcvt.IsVector || extVT.BitsGT(bcvt.Scalar))
				return default;
			if (numElts != bcvt.Count)
				bcNumEltsChanged = true;
			vecOp = vecOp[0];
			extVT = bcvt.Scalar;
		}
		// extract (vector load $addr), i --> load $addr + i * size
		if (!mLegalOperations && (indexC == null) && vecOp.HasOneUse && SDPattern.IsNormalLoad(vecOp.mNode) && !index.mNode.HasPredecessor(vecOp.mNode))
		{
			let vecLoad = vecOp.mNode as LoadSDNode;
			if ((vecLoad != null) && vecLoad.IsSimple)
			{
				let scalarized = mTLI.ScalarizeExtractedVectorLoad(scalarVT, n, vecVT, index, vecLoad, mDAG);
				if (scalarized.IsValid)
				{
					return scalarized;
				}
			}
		}
		// Perform only after legalization to ensure build_vector / vector_shuffle
		// optimizations have already been done.
		if (!mLegalOperations || (indexC == null))
			return default;
		// (vextract (v4f32 load $addr), c) -> (f32 load $addr+c*size)
		// (vextract (v4f32 s2v (f32 load $addr)), c) -> (f32 load $addr+c*size)
		// (vextract (v4f32 shuffle (load $addr), <1,u,u,u>), 0) -> (f32 load $addr)
		int elt = (int)indexC.ZExtValue;
		LoadSDNode ln0 = null;
		if (SDPattern.IsNormalLoad(vecOp.mNode))
			ln0 = (LoadSDNode)vecOp.mNode;
		else if ((vecOp.Opcode == ISD.SCALAR_TO_VECTOR) && (vecOp[0].Type == extVT) && SDPattern.IsNormalLoad(vecOp[0].mNode))
		{
			// Don't duplicate a load with other uses.
			if (!vecOp.HasOneUse)
				return default;
			ln0 = (LoadSDNode)vecOp[0].mNode;
		}
		if (let shuf = vecOp.mNode as ShuffleVectorSDNode)
		{
			// (vextract (vector_shuffle (load $addr), v2, <1, u, u, u>), 1)
			// =>
			// (load $addr+1*size)
			// Don't duplicate a load with other uses.
			if (!vecOp.HasOneUse)
				return default;
			// If the bit convert changed the number of elements, it is unsafe
			// to examine the mask.
			if (bcNumEltsChanged)
				return default;
			// Select the input vector, guarding against out of range extract vector.
			int idx = (elt > numElts) ? -1 : shuf.Mask[elt];
			vecOp = (idx < numElts) ? vecOp[0] : vecOp[1];
			if (vecOp.Opcode == ISD.BITCAST)
			{
				// Don't duplicate a load with other uses.
				if (!vecOp.HasOneUse)
					return default;
				vecOp = vecOp[0];
			}
			if (SDPattern.IsNormalLoad(vecOp.mNode))
			{
				ln0 = (LoadSDNode)vecOp.mNode;
				elt = (idx < numElts) ? idx : (idx - numElts);
				index = mDAG.GetConstant((uint64)elt, loc, index.Type);
			}
		}
		else if ((vecOp.Opcode == ISD.CONCAT_VECTORS) && !bcNumEltsChanged && (vecVT.Scalar == scalarVT) && (!mLegalTypes || mTLI.IsTypeLegal(vecOp[0].Type.Scalar)))
		{
			// extract_vector_elt (concat_vectors v2i16:a, v2i16:b), 0
			//      -> extract_vector_elt a, 0
			// extract_vector_elt (concat_vectors v2i16:a, v2i16:b), 1
			//      -> extract_vector_elt a, 1
			// extract_vector_elt (concat_vectors v2i16:a, v2i16:b), 2
			//      -> extract_vector_elt b, 0
			// extract_vector_elt (concat_vectors v2i16:a, v2i16:b), 3
			//      -> extract_vector_elt b, 1
			let concatVT = vecOp[0].Type;
			let concatNumElts = concatVT.Count;
			let newIdx = mDAG.GetConstant((uint64)(elt % concatNumElts), loc, index.Type);
			let concatOp = vecOp[elt / concatNumElts];
			let elt = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, concatVT.Scalar, concatOp, newIdx);
			return mDAG.GetNode(ISD.BITCAST, loc, scalarVT, elt);
		}
		// Make sure we found a non-volatile load and the extractelement is
		// the only use.
		if ((ln0 == null) || !ln0.HasNUsesOfValue(1, 0) || !ln0.IsSimple)
			return default;
		// If Idx was -1 above, Elt is going to be -1, so just return undef.
		if (elt == -1)
			return mDAG.GetUndef(lvt);
		let scalarized = mTLI.ScalarizeExtractedVectorLoad(lvt, loc, vecVT, index, ln0, mDAG);
		if (scalarized.IsValid)
		{
			return scalarized;
		}
		return default;
	}
}
