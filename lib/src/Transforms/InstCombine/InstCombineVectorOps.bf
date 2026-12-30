// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineVectorOps.cpp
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
	/// Return true if the value is cheaper to scalarize than it is to leave as a
	/// vector operation. If the extract index EI is a constant integer then
	/// some operations may be cheap to scalarize.
	///
	/// FIXME: It's possible to create more instructions than previously existed.
	static bool CheapToScalarize(Value v, Value ei)
	{
		let cei = ei as ConstantInt;

		// If we can pick a scalar constant value out of a vector, that is free.
		if (let c = v as Constant)
			return (cei != null) || (c.GetSplatValue() != null);

		if ((cei != null) && Match(v, m_Intrinsic(.Stepvector)))
		{
			let ec = v.mType.ElementCount;
			// Index needs to be lower than the minimum size of the vector, because
			// for scalable vector, the vector size is known at run time.
			return cei.mValue.ULt((uint64)ec);
		}

		// An insertelement to the same constant index as our extract will simplify
		// to the scalar inserted element. An insertelement to a different constant
		// index is irrelevant to our extract.
		if (Match(v, m_InsertElt(m_Value(), m_Value(), m_ConstantInt())))
			return cei != null;

		if (Match(v, m_OneUse(m_Load(m_Value()))))
			return true;

		if (Match(v, m_OneUse(m_UnOp())))
			return true;

		Value v0 = null;
		Value v1 = null;
		if (Match(v, m_OneUse(m_BinOp(m_Value(ref v0), m_Value(ref v1)))))
		{
			if (CheapToScalarize(v0, ei) || CheapToScalarize(v1, ei))
				return true;
		}

		SameSignPredicate unusedPred = .();
		if (Match(v, m_OneUse(m_Cmp(ref unusedPred, m_Value(ref v0), m_Value(ref v1)))))
		{
			if (CheapToScalarize(v0, ei) || CheapToScalarize(v1, ei))
				return true;
		}

		return false;
	}

	/// Find elements of V demanded by UserInstr. If returns false, we were not able
	/// to determine all elements.
	static bool FindDemandedEltsBySingleUser(Value v, Instruction userInstr, ref APInt unionUsedElts)
	{
		int vWidth = (int)v.mType.NumElements;

		switch (userInstr.mOpcode)
		{
		case .ExtractElement:
			let eei = userInstr;
			let eeiIndexC = eei.GetOperand(1) as ConstantInt;
			if ((eeiIndexC != null) && eeiIndexC.mValue.ULt((uint64)vWidth))
			{
				unionUsedElts.SetBit((int)eeiIndexC.ZExtValue);
				return true;
			}
		case .ShuffleVector:
			let shuffle = (ShuffleVectorInst)userInstr;
			int maskNumElts = (int)userInstr.mType.NumElements;

			for (int i < maskNumElts)
			{
				int maskVal = shuffle.mMask[i];
				if ((maskVal == (-1)) || (maskVal >= (2 * vWidth)))
					continue;
				if ((shuffle.GetOperand(0) == v) && (maskVal < vWidth))
					unionUsedElts.SetBit(maskVal);
				if ((shuffle.GetOperand(1) == v) && ((maskVal >= vWidth) && (maskVal < (2 * vWidth))))
					unionUsedElts.SetBit(maskVal - vWidth);
			}
			return true;
		default:
			break;
		}

		return false;
	}

	/// Find union of elements of V demanded by all its users.
	/// If it is known by querying findDemandedEltsBySingleUser that
	/// no user demands an element of V, then the corresponding bit
	/// remains unset in the returned value.
	static APInt FindDemandedEltsByAllUsers(Value v)
	{
		int vWidth = (int)v.mType.NumElements;

		var unionUsedElts = APInt(vWidth, 0);
		for (let u in v.Uses)
		{
			if (let inst = u.mUser as Instruction)
			{
				if (!FindDemandedEltsBySingleUser(v, inst, ref unionUsedElts))
					return APInt.AllOnes(vWidth);
			}
			else
			{
				unionUsedElts = APInt.AllOnes(vWidth);
				break;
			}

			if (unionUsedElts.IsAllOnes)
				break;
		}

		return unionUsedElts;
	}

	/// Given a constant index for a extractelement or insertelement instruction,
	/// return it with the canonical type if it isn't already canonical.  We
	/// arbitrarily pick 64 bit as our canonical type.  The actual bitwidth doesn't
	/// matter, we just want a consistent type to simplify CSE.
	static ConstantInt GetPreferredVectorIndex(ConstantInt indexC)
	{
		int indexBW = indexC.mValue.Width;
		if ((indexBW == 64) || (indexC.mValue.ActiveBits > 64))
			return null;
		return ConstantInt.Get(indexC.Context, indexC.mValue.ZExtOrTrunc(64));
	}

	/// If V is a shuffle of values that ONLY returns elements from either LHS or
	/// RHS, return the shuffle mask and true. Otherwise, return false.
	static bool CollectSingleShuffleElements(Value v, Value lhs, Value rhs, List<int32> mask)
	{
		int numElts = (int)v.mType.NumElements;

		if (Match(v, m_Poison()))
		{
			mask.Clear();
			mask.AddRepeated(numElts, -1);
			return true;
		}

		if (v == lhs)
		{
			for (int i = 0; i != numElts; i++)
				mask.Add((int32)i);
			return true;
		}

		if (v == rhs)
		{
			for (int i = 0; i != numElts; i++)
				mask.Add((int32)(i + numElts));
			return true;
		}

		if (let iei = AsInsertElementInst(v))
		{
			// If this is an insert of an extract from some other vector, include it.
			let vecOp = iei.GetOperand(0);
			let scalarOp = iei.GetOperand(1);
			let idxOp = iei.GetOperand(2);

			if (!(idxOp is ConstantInt))
				return false;
			int insertedIdx = (int)((ConstantInt)idxOp).ZExtValue;

			if (scalarOp is PoisonValue)
			{
				// inserting poison into vector.
				// We can handle this if the vector we are inserting into is
				// transitively ok.
				if (CollectSingleShuffleElements(vecOp, lhs, rhs, mask))
				{
					// If so, update the mask to reflect the inserted poison.
					mask[insertedIdx] = -1;
					return true;
				}
			}
			else if (let ei = AsExtractElementInst(scalarOp))
			{
				if (ei.GetOperand(1) is ConstantInt)
				{
					int extractedIdx = (int)((ConstantInt)ei.GetOperand(1)).ZExtValue;
					int numLHSElts = (int)lhs.mType.NumElements;

					// This must be extracting from either LHS or RHS.
					if ((ei.GetOperand(0) == lhs) || (ei.GetOperand(0) == rhs))
					{
						// We can handle this if the vector we are inserting into is
						// transitively ok.
						if (CollectSingleShuffleElements(vecOp, lhs, rhs, mask))
						{
							// If so, update the mask to reflect the inserted value.
							if (ei.GetOperand(0) == lhs)
								mask[insertedIdx % numElts] = (int32)(extractedIdx);
							else
								mask[insertedIdx % numElts] = (int32)(extractedIdx + numLHSElts);
							return true;
						}
					}
				}
			}
		}

		return false;
	}

	/// If we have insertion into a vector that is wider than the vector that we
	/// are extracting from, try to widen the source vector to allow a single
	/// shufflevector to replace one or more insert/extract pairs.
	static bool ReplaceExtractElements(Instruction insElt, Instruction extElt, InstCombiner ic)
	{
		let insVecType = insElt.mType;
		let extVecType = extElt.GetOperand(0).mType;
		int numInsElts = (int)insVecType.NumElements;
		int numExtElts = (int)extVecType.NumElements;

		// The inserted-to vector must be wider than the extracted-from vector.
		if ((insVecType.ElementType != extVecType.ElementType) || (numExtElts >= numInsElts))
			return false;

		let extVecOp = extElt.GetOperand(0);
		// Bail out on constant vectors.
		if (extVecOp is ConstantData)
			return false;

		// Create a shuffle mask to widen the extended-from vector using poison
		// values. The mask selects all of the values of the original vector followed
		// by as many poison values as needed to create a vector of the same length
		// as the inserted-to vector.
		let extendMask = scope List<int32>();
		for (int i = 0; i < numExtElts; i++)
			extendMask.Add((int32)i);
		for (int i = numExtElts; i < numInsElts; i++)
			extendMask.Add(-1);

		let extVecOpInst = extVecOp as Instruction;
		let insertionBlock = ((extVecOpInst != null) && (!(extVecOpInst is PHINode))) ? extVecOpInst.mParent : extElt.mParent;

		// TODO: This restriction matches the basic block check below when creating
		// new extractelement instructions. If that limitation is removed, this one
		// could also be removed. But for now, we just bail out to ensure that we
		// will replace the extractelement instruction that is feeding our
		// insertelement instruction. This allows the insertelement to then be
		// replaced by a shufflevector. If the insertelement is not replaced, we can
		// induce infinite looping because there's an optimization for extractelement
		// that will delete our widening shuffle. This would trigger another attempt
		// here to create that shuffle, and we spin forever.
		if (insertionBlock != insElt.mParent)
			return false;

		// TODO: This restriction matches the check in visitInsertElementInst() and
		// prevents an infinite loop caused by not turning the extract/insert pair
		// into a shuffle. We really should not need either check, but we're lacking
		// folds for shufflevectors because we're afraid to generate shuffle masks
		// that the backend can't handle.
		if (insElt.HasOneUse && IsInsertElementInst(insElt.UserBack))
			return false;

		let wideVec = ShuffleVectorInst.Create(extVecOp, extendMask);

		// Insert the new shuffle after the vector operand of the extract is defined
		// (as long as it's not a PHI) or at the start of the basic block of the
		// extract, so any subsequent extracts in the same basic block can use it.
		// TODO: Insert before the earliest ExtractElementInst that is replaced.
		if ((extVecOpInst != null) && (!(extVecOpInst is PHINode)))
			wideVec.InsertAfter(extVecOpInst);
		else
			ic.InsertNewInstWith(wideVec, extElt.mParent.FirstInsertionPt);

		// Replace extracts from the original narrow vector with extracts from the new
		// wide vector.
		for (let u in extVecOp.Users)
		{
			let oldExt = AsExtractElementInst(u);
			if ((oldExt == null) || (oldExt.mParent != wideVec.mParent))
				continue;
			let newExt = Instruction.CreateExtractElement(wideVec, oldExt.GetOperand(1));
			ic.InsertNewInstWith(newExt, oldExt);
			ic.ReplaceInstUsesWith(oldExt, newExt);
			// Add the old extracts to the worklist for DCE. We can't remove the
			// extracts directly, because they may still be used by the calling code.
			ic.AddToWorklist(oldExt);
		}

		return true;
	}

	/// We are building a shuffle to create V, which is a sequence of insertelement,
	/// extractelement pairs. If PermittedRHS is set, then we must either use it or
	/// not rely on the second vector source. Return a std::pair containing the
	/// left and right vectors of the proposed shuffle (or 0), and set the Mask
	/// parameter as required.
	///
	/// Note: we intentionally don't try to fold earlier shuffles since they have
	/// often been chosen carefully to be efficiently implementable on the target.
	static (Value, Value) CollectShuffleElements(Value v, List<int32> mask, Value permittedRHS, InstCombiner ic, ref bool rerun)
	{
		int numElts = (int)v.mType.NumElements;

		if (Match(v, m_Poison()))
		{
			mask.Clear();
			mask.AddRepeated(numElts, -1);
			return ((permittedRHS != null) ? PoisonValue.Get(permittedRHS.mType) : v, null);
		}

		if (v is ConstantAggregateZero)
		{
			mask.Clear();
			mask.AddRepeated(numElts, 0);
			return (v, null);
		}

		if (let iei = AsInsertElementInst(v))
		{
			// If this is an insert of an extract from some other vector, include it.
			let vecOp = iei.GetOperand(0);
			let scalarOp = iei.GetOperand(1);
			let idxOp = iei.GetOperand(2);

			if (let ei = AsExtractElementInst(scalarOp))
			{
				if ((ei.GetOperand(1) is ConstantInt) && (idxOp is ConstantInt))
				{
					int extractedIdx = (int)((ConstantInt)ei.GetOperand(1)).ZExtValue;
					int insertedIdx = (int)((ConstantInt)idxOp).ZExtValue;

					// Either the extracted from or inserted into vector must be RHSVec,
					// otherwise we'd end up with a shuffle of three inputs.
					if ((ei.GetOperand(0) == permittedRHS) || (permittedRHS == null))
					{
						var rhs = ei.GetOperand(0);
						var lr = CollectShuffleElements(vecOp, mask, rhs, ic, ref rerun);

						if (lr.0.mType != rhs.mType)
						{
							// Although we are giving up for now, see if we can create extracts
							// that match the inserts for another round of combining.
							if (ReplaceExtractElements(iei, ei, ic))
								rerun = true;

							// We tried our best, but we can't find anything compatible with RHS
							// further up the chain. Return a trivial shuffle.
							for (int i = 0; i < numElts; i++)
								mask[i] = (int32)i;
							return (v, null);
						}

						int numLHSElts = (int)rhs.mType.NumElements;
						mask[insertedIdx % numElts] = (int32)(numLHSElts + extractedIdx);
						return (lr.0, rhs);
					}

					if (vecOp == permittedRHS)
					{
						// We've gone as far as we can: anything on the other side of the
						// extractelement will already have been converted into a shuffle.
						int numLHSElts = (int)ei.GetOperand(0).mType.NumElements;
						for (int i = 0; i != numElts; i++)
							mask.Add((int32)((i == insertedIdx) ? extractedIdx : numLHSElts + i));
						return (ei.GetOperand(0), permittedRHS);
					}

					// If this insertelement is a chain that comes from exactly these two
					// vectors, return the vector and the effective shuffle.
					if ((ei.GetOperand(0).mType == permittedRHS.mType) && CollectSingleShuffleElements(iei, ei.GetOperand(0), permittedRHS, mask))
						return (ei.GetOperand(0), permittedRHS);
				}
			}
		}

		// Otherwise, we can't do anything fancy. Return an identity vector.
		for (int i = 0; i != numElts; i++)
			mask.Add((int32)i);
		return (v, null);
	}

	static bool IsShuffleEquivalentToSelect(ShuffleVectorInst shuf)
	{
		// Can not analyze scalable type, the number of elements is not a compile-time
		// constant.
		if (shuf.GetOperand(0).mType.IsScalableVector)
			return false;

		int maskSize = shuf.mMask.Length;
		int vecSize = (int)shuf.GetOperand(0).mType.NumElements;

		// A vector select does not change the size of the operands.
		if (maskSize != vecSize)
			return false;

		// Each mask element must be undefined or choose a vector element from one of
		// the source operands without crossing vector lanes.
		for (int i = 0; i != maskSize; i++)
		{
			int elt = shuf.mMask[i];
			if ((elt != (-1)) && (elt != i) && (elt != (i + vecSize)))
				return false;
		}

		return true;
	}

	/// Turn a chain of inserts that splats a value into an insert + shuffle:
	/// insertelt(insertelt(insertelt(insertelt X, %k, 0), %k, 1), %k, 2) ... ->
	/// shufflevector(insertelt(X, %k, 0), poison, zero)
	static Instruction FoldInsSequenceIntoSplat(Instruction insElt)
	{
		// We are interested in the last insert in a chain. So if this insert has a
		// single user and that user is an insert, bail.
		if (insElt.HasOneUse && IsInsertElementInst(insElt.UserBack))
			return null;

		let vecTy = insElt.mType;
		// Can not handle scalable type, the number of elements is not a compile-time
		// constant.
		if (vecTy.IsScalableVector)
			return null;
		int numElements = (int)vecTy.NumElements;

		// Do not try to do this for a one-element vector, since that's a nop,
		// and will cause an inf-loop.
		if (numElements == 1)
			return null;

		let splatVal = insElt.GetOperand(1);
		var currIE = insElt;
		let elementPresent = scope BitVector(numElements);
		Instruction firstIE = null;

		// Walk the chain backwards, keeping track of which indices we inserted into,
		// until we hit something that isn't an insert of the splatted value.
		while (currIE != null)
		{
			let idx = currIE.GetOperand(2) as ConstantInt;
			if ((idx == null) || (currIE.GetOperand(1) != splatVal))
				return null;

			let nextIE = AsInsertElementInst(currIE.GetOperand(0));
			// Check none of the intermediate steps have any additional uses, except
			// for the root insertelement instruction, which can be re-used, if it
			// inserts at position 0.
			if ((currIE != insElt) && (!currIE.HasOneUse && ((nextIE != null) || !idx.mValue.IsZero)))
				return null;

			elementPresent[(int)idx.ZExtValue] = true;
			firstIE = currIE;
			currIE = nextIE;
		}

		// If this is just a single insertelement (not a sequence), we are done.
		if (firstIE == insElt)
			return null;

		// If we are not inserting into a poison vector, make sure we've seen an
		// insert into every element.
		// TODO: If the base vector is not undef, it might be better to create a splat
		//       and then a select-shuffle (blend) with the base vector.
		if (!Match(firstIE.GetOperand(0), m_Poison()))
		{
			if (!elementPresent.IsFull)
				return null;
		}

		// Create the insert + shuffle.
		let int64Ty = insElt.Context.Int64Type;
		let poisonVec = PoisonValue.Get(vecTy);
		let zero = ConstantInt.Get(int64Ty, 0);
		if (!((ConstantInt)firstIE.GetOperand(2)).mValue.IsZero)
			firstIE = Instruction.CreateInsertElement(poisonVec, splatVal, zero);
		if (firstIE.mParent == null)
			InsertNamed(firstIE, insElt.mParent, insElt);

		// Splat from element 0, but replace absent elements with poison in the mask.
		let mask = scope List<int32>()..AddRepeated(numElements, 0);
		for (int i = 0; i != numElements; i++)
		{
			if (!elementPresent[i])
				mask[i] = -1;
		}

		return ShuffleVectorInst.Create(firstIE, mask);
	}

	/// Try to fold an insert element into an existing splat shuffle by changing
	/// the shuffle's mask to include the index of this insert element.
	static Instruction FoldInsEltIntoSplat(Instruction insElt)
	{
		// Check if the vector operand of this insert is a canonical splat shuffle.
		let shuf = insElt.GetOperand(0) as ShuffleVectorInst;
		if ((shuf == null) || !shuf.IsZeroEltSplat)
			return null;

		// Bail out early if shuffle is scalable type. The number of elements in
		// shuffle mask is unknown at compile-time.
		if (shuf.mType.IsScalableVector)
			return null;

		// Check for a constant insertion index.
		uint64 idxC = 0;
		if (!Match(insElt.GetOperand(2), m_ConstantInt(ref idxC)))
			return null;

		// Check if the splat shuffle's input is the same as this insert's scalar op.
		var x = insElt.GetOperand(1);
		let op0 = shuf.GetOperand(0);
		if (!Match(op0, m_InsertElt(m_Undef(), m_Specific(x), m_ZeroInt())))
			return null;

		// Replace the shuffle mask element at the index of this insert with a zero.
		// For example:
		// inselt (shuf (inselt undef, X, 0), _, <0,undef,0,undef>), X, 1
		//   --> shuf (inselt undef, X, 0), poison, <0,0,0,undef>
		int numMaskElts = (int)shuf.mType.NumElements;
		let newMask = scope List<int32>()..AddRepeated(numMaskElts, default);
		for (int i = 0; i != numMaskElts; i++)
			newMask[i] = (((uint64)i) == idxC) ? 0 : shuf.mMask[i];

		return ShuffleVectorInst.Create(op0, newMask);
	}

	/// Try to fold an extract+insert element into an existing identity shuffle by
	/// changing the shuffle's mask to include the index of this insert element.
	static Instruction FoldInsEltIntoIdentityShuffle(Instruction insElt)
	{
		// Check if the vector operand of this insert is an identity shuffle.
		let shuf = insElt.GetOperand(0) as ShuffleVectorInst;
		if ((shuf == null) || !Match(shuf.GetOperand(1), m_Poison()) || (!(shuf.IsIdentityWithExtract || shuf.IsIdentityWithPadding)))
			return null;

		// Bail out early if shuffle is scalable type. The number of elements in
		// shuffle mask is unknown at compile-time.
		if (shuf.mType.IsScalableVector)
			return null;

		// Check for a constant insertion index.
		uint64 idxC = 0;
		if (!Match(insElt.GetOperand(2), m_ConstantInt(ref idxC)))
			return null;

		// Check if this insert's scalar op is extracted from the identity shuffle's
		// input vector.
		let scalar = insElt.GetOperand(1);
		var x = shuf.GetOperand(0);
		if (!Match(scalar, m_ExtractElt(m_Specific(x), m_SpecificInt(idxC))))
			return null;

		// Replace the shuffle mask element at the index of this extract+insert with
		// that same index value.
		// For example:
		// inselt (shuf X, IdMask), (extelt X, IdxC), IdxC --> shuf X, IdMask'
		int numMaskElts = (int)shuf.mType.NumElements;
		let newMask = scope List<int32>()..AddRepeated(numMaskElts, default);
		let oldMask = shuf.mMask;
		for (int i = 0; i != numMaskElts; i++)
		{
			if (((uint64)i) != idxC)
			{
				// All mask elements besides the inserted element remain the same.
				newMask[i] = oldMask[i];
			}
			else if (oldMask[i] == ((int)idxC))
			{
				// If the mask element was already set, there's nothing to do
				// (demanded elements analysis may unset it later).
				return null;
			}
			else
				newMask[i] = (int32)idxC;
		}

		return ShuffleVectorInst.Create(x, shuf.GetOperand(1), newMask);
	}

	/// If we have an insertelement instruction feeding into another insertelement
	/// and the 2nd is inserting a constant into the vector, canonicalize that
	/// constant insertion before the insertion of a variable:
	///
	/// insertelement (insertelement X, Y, IdxC1), ScalarC, IdxC2 -->
	/// insertelement (insertelement X, ScalarC, IdxC2), Y, IdxC1
	///
	/// This has the potential of eliminating the 2nd insertelement instruction
	/// via constant folding of the scalar constant into a vector constant.
	static Instruction HoistInsEltConst(Instruction insElt2, FoldingBuilder builder)
	{
		let insElt1 = AsInsertElementInst(insElt2.GetOperand(0));
		if ((insElt1 == null) || !insElt1.HasOneUse)
			return null;

		Value x = null;
		Value y = null;
		Constant scalarC = null;
		ConstantInt idxC1 = null;
		ConstantInt idxC2 = null;
		if (Match(insElt1.GetOperand(0), m_Value(ref x)) && Match(insElt1.GetOperand(1), m_Value(ref y)) && (!(y is Constant)) &&
			Match(insElt1.GetOperand(2), m_ConstantInt(ref idxC1)) && Match(insElt2.GetOperand(1), m_Constant(ref scalarC)) &&
			Match(insElt2.GetOperand(2), m_ConstantInt(ref idxC2)) && (idxC1 != idxC2))
		{
			let newInsElt1 = builder.CreateInsertElement(x, scalarC, idxC2);
			return Instruction.CreateInsertElement(newInsElt1, y, idxC1);
		}

		return null;
	}

	/// insertelt (shufflevector X, CVec, Mask|insertelt X, C1, CIndex1), C, CIndex
	/// --> shufflevector X, CVec', Mask'
	static Instruction FoldConstantInsEltIntoShuffle(Instruction insElt)
	{
		let inst = insElt.GetOperand(0) as Instruction;
		// Bail out if the parent has more than one use. In that case, we'd be
		// replacing the insertelt with a shuffle, and that's not a clear win.
		if ((inst == null) || !inst.HasOneUse)
			return null;
		if (let shuf = insElt.GetOperand(0) as ShuffleVectorInst)
		{
			// The shuffle must have a constant vector operand. The insertelt must have
			// a constant scalar being inserted at a constant position in the vector.
			Constant shufConstVec = null;
			Constant insEltScalar = null;
			uint64 insEltIndex = 0;
			if (!Match(shuf.GetOperand(1), m_Constant(ref shufConstVec)) || !Match(insElt.GetOperand(1), m_Constant(ref insEltScalar)) ||
				!Match(insElt.GetOperand(2), m_ConstantInt(ref insEltIndex)))
				return null;

			// Adding an element to an arbitrary shuffle could be expensive, but a
			// shuffle that selects elements from vectors without crossing lanes is
			// assumed cheap.
			// If we're just adding a constant into that shuffle, it will still be
			// cheap.
			if (!IsShuffleEquivalentToSelect(shuf))
				return null;

			// From the above 'select' check, we know that the mask has the same number
			// of elements as the vector input operands. We also know that each constant
			// input element is used in its lane and can not be used more than once by
			// the shuffle. Therefore, replace the constant in the shuffle's constant
			// vector with the insertelt constant. Replace the constant in the shuffle's
			// mask vector with the insertelt index plus the length of the vector
			// (because the constant vector operand of a shuffle is always the 2nd
			// operand).
			let mask = shuf.mMask;
			int numElts = mask.Length;
			let newShufElts = scope List<Constant>()..AddRepeated(numElts, default);
			let newMaskElts = scope List<int32>()..AddRepeated(numElts, default);
			for (int i = 0; i != numElts; i++)
			{
				if (((uint64)i) == insEltIndex)
				{
					newShufElts[i] = insEltScalar;
					newMaskElts[i] = (int32)(insEltIndex + ((uint64)numElts));
				}
				else
				{
					// Copy over the existing values.
					newShufElts[i] = shufConstVec.GetAggregateElement(i);
					newMaskElts[i] = mask[i];
				}

				// Bail if we failed to find an element.
				if (newShufElts[i] == null)
					return null;
			}

			// Create new operands for a shuffle that includes the constant of the
			// original insertelt. The old shuffle will be dead now.
			return ShuffleVectorInst.Create(shuf.GetOperand(0), ConstantAggregate.Get(newShufElts), newMaskElts);
		}
		else if (let iei = AsInsertElementInst(inst))
		{
			// Transform sequences of insertelements ops with constant data/indexes into
			// a single shuffle op.
			// Can not handle scalable type, the number of elements needed to create
			// shuffle mask is not a compile-time constant.
			if (insElt.mType.IsScalableVector)
				return null;
			int numElts = (int)insElt.mType.NumElements;

			uint64[2] insertIdx = default;
			Constant[2] val = default;
			if (!Match(insElt.GetOperand(2), m_ConstantInt(ref insertIdx[0])) || !Match(insElt.GetOperand(1), m_Constant(ref val[0])) ||
				!Match(iei.GetOperand(2), m_ConstantInt(ref insertIdx[1])) || !Match(iei.GetOperand(1), m_Constant(ref val[1])))
				return null;
			let values = scope List<Constant>()..AddRepeated(numElts, default);
			let mask = scope List<int32>()..AddRepeated(numElts, default);
			// Generate new constant vector and mask.
			// We have 2 values/masks from the insertelements instructions. Insert them
			// into new value/mask vectors.
			for (int k < 2)
			{
				int i = (int)insertIdx[k];
				if (values[i] == null)
				{
					values[i] = val[k];
					mask[i] = (int32)(numElts + i);
				}
			}
			// Remaining values are filled with 'poison' values.
			for (int i = 0; i < numElts; i++)
			{
				if (values[i] == null)
				{
					values[i] = PoisonValue.Get(insElt.mType.ElementType);
					mask[i] = (int32)i;
				}
			}
			// Create new operands for a shuffle that includes the constant of the
			// original insertelt.
			return ShuffleVectorInst.Create(iei.GetOperand(0), ConstantAggregate.Get(values), mask);
		}
		return null;
	}

	/// If both the base vector and the inserted element are extended from the same
	/// type, do the insert element in the narrow source type followed by extend.
	/// TODO: This can be extended to include other cast opcodes, but particularly
	///       if we create a wider insertelement, make sure codegen is not harmed.
	static Instruction NarrowInsElt(Instruction insElt, FoldingBuilder builder)
	{
		// We are creating a vector extend. If the original vector extend has another
		// use, that would mean we end up with 2 vector extends, so avoid that.
		// TODO: We could ease the use-clause to "if at least one op has one use"
		//       (assuming that the source types match - see next TODO comment).
		let vec = insElt.GetOperand(0);
		if (!vec.HasOneUse)
			return null;

		let scalar = insElt.GetOperand(1);
		Value x = null;
		Value y = null;
		Opcode castOpcode = default;
		if (Match(vec, m_FPExt(m_Value(ref x))) && Match(scalar, m_FPExt(m_Value(ref y))))
			castOpcode = .FPExt;
		else if (Match(vec, m_SExt(m_Value(ref x))) && Match(scalar, m_SExt(m_Value(ref y))))
			castOpcode = .SExt;
		else if (Match(vec, m_ZExt(m_Value(ref x))) && Match(scalar, m_ZExt(m_Value(ref y))))
			castOpcode = .ZExt;
		else
			return null;

		// TODO: We can allow mismatched types by creating an intermediate cast.
		if (x.mType.ScalarType != y.mType)
			return null;

		// inselt (ext X), (ext Y), Index --> ext (inselt X, Y, Index)
		let newInsElt = builder.CreateInsertElement(x, y, insElt.GetOperand(2));
		return Instruction.CreateCast(castOpcode, newInsElt, insElt.mType);
	}

	/// If we are inserting 2 halves of a value into adjacent elements of a vector,
	/// try to convert to a single insert with appropriate bitcasts.
	static Instruction FoldTruncInsEltPair(Instruction insElt, bool isBigEndian, FoldingBuilder builder)
	{
		let vecOp = insElt.GetOperand(0);
		let scalarOp = insElt.GetOperand(1);
		let indexOp = insElt.GetOperand(2);

		// Pattern depends on endian because we expect lower index is inserted first.
		// Big endian:
		// inselt (inselt BaseVec, (trunc (lshr X, BW/2), Index0), (trunc X), Index1
		// Little endian:
		// inselt (inselt BaseVec, (trunc X), Index0), (trunc (lshr X, BW/2)), Index1
		// Note: It is not safe to do this transform with an arbitrary base vector
		//       because the bitcast of that vector to fewer/larger elements could
		//       allow poison to spill into an element that was not poison before.
		// TODO: Detect smaller fractions of the scalar.
		// TODO: One-use checks are conservative.
		let vTy = insElt.mType.AsFixedVector;
		Value scalar0 = null;
		Value baseVec = null;
		uint64 index0 = 0;
		uint64 index1 = 0;
		if ((vTy == null) || ((((int)vTy.NumElements) & 1) != 0) || !Match(indexOp, m_ConstantInt(ref index1)) ||
			(!Match(vecOp, m_InsertElt(m_Value(ref baseVec), m_Value(ref scalar0), m_ConstantInt(ref index0)))) || !Match(baseVec, m_Undef()))
			return null;

		// The first insert must be to the index one less than this one, and
		// the first insert must be to an even index.
		if (((index0 + 1) != index1) || ((index0 & 1) != 0))
			return null;

		// For big endian, the high half of the value should be inserted first.
		// For little endian, the low half of the value should be inserted first.
		Value x = null;
		uint64 shAmt = 0;
		if (isBigEndian)
		{
			if ((!Match(scalarOp, m_Trunc(m_Value(ref x)))) || (!Match(scalar0, m_Trunc(m_LShr(m_Specific(x), m_ConstantInt(ref shAmt))))))
				return null;
		}
		else
		{
			if ((!Match(scalar0, m_Trunc(m_Value(ref x)))) || (!Match(scalarOp, m_Trunc(m_LShr(m_Specific(x), m_ConstantInt(ref shAmt))))))
				return null;
		}

		let srcTy = x.mType;
		int scalarWidth = srcTy.ScalarSizeInBits;
		int vecEltWidth = vTy.ScalarSizeInBits;
		if ((scalarWidth != (vecEltWidth * 2)) || (shAmt != ((uint64)vecEltWidth)))
			return null;

		// Bitcast the base vector to a vector type with the source element type.
		let castTy = srcTy.mContext.GetVector(srcTy, (uint64)(((int)vTy.NumElements) / 2));
		let castBaseVec = builder.CreateBitCast(baseVec, castTy);

		// Scale the insert index for a vector with half as many elements.
		// bitcast (inselt (bitcast BaseVec), X, NewIndex)
		uint64 newIndex = isBigEndian ? index1 / 2 : index0 / 2;
		let newInsert = builder.CreateInsertElement(castBaseVec, x, newIndex);
		return Instruction.CreateCast(.BitCast, newInsert, vTy);
	}

	/// Return true if we can evaluate the specified expression tree if the vector
	/// elements were shuffled in a different order.
	static bool CanEvaluateShuffled(Value v, Span<int32> mask, int depth = 5)
	{
		// We can always reorder the elements of a constant.
		if (v is Constant)
			return true;

		// We won't reorder vector arguments. No IPO here.
		let inst = v as Instruction;
		if (inst == null)
			return false;

		// Two users may expect different orders of the elements. Don't try it.
		if (!inst.HasOneUse)
			return false;

		if (depth == 0)
			return false;

		switch (inst.mOpcode)
		{
		case .UDiv, .SDiv, .URem, .SRem:
			// Propagating an undefined shuffle mask element to integer div/rem is not
			// allowed because those opcodes can create immediate undefined behavior
			// from an undefined element in an operand.
			if (IsContained(mask, -1))
				return false;
			fallthrough;
		case .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .FDiv, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor, .ICmp, .FCmp, .Trunc, .ZExt, .SExt, .FPToUI,
			.FPToSI, .UIToFP, .SIToFP, .FPTrunc, .FPExt, .GetElementPtr:
			// Bail out if we would create longer vector ops. We could allow creating
			// longer vector ops, but that may result in more expensive codegen.
			let iTy = inst.mType;
			if (iTy.IsVector && (mask.Length > ((int)iTy.NumElements)))
				return false;
			for (let operand in inst.Operands)
			{
				if (!CanEvaluateShuffled(operand, mask, depth - 1))
					return false;
			}
			return true;
		case .InsertElement:
			let ci = inst.GetOperand(2) as ConstantInt;
			if (ci == null)
				return false;
			int elementNumber = (int)ci.mValue.LimitedValue();

			// Verify that 'CI' does not occur twice in Mask. A single 'insertelement'
			// can't put an element into multiple indices.
			bool seenOnce = false;
			for (let i in mask)
			{
				if (i == elementNumber)
				{
					if (seenOnce)
						return false;
					seenOnce = true;
				}
			}
			return CanEvaluateShuffled(inst.GetOperand(0), mask, depth - 1);
		default:
		}
		return false;
	}

	/// Rebuild a new instruction just like 'I' but with the new operands given.
	/// In the event of type mismatch, the type of the operands is correct.
	static Value BuildNew(Instruction inst, Span<Value> newOps, FoldingBuilder builder)
	{
		builder.SetInsertPoint(inst);
		switch (inst.mOpcode)
		{
		case .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor:
			let bo = inst;
			let new_ = builder.CreateBinOp(inst.mOpcode, newOps[0], newOps[1]);
			if (let newI = new_ as Instruction)
			{
				if (IsOverflowingBinaryOperator(bo))
				{
					newI.SetHasNoUnsignedWrap(bo.HasNoUnsignedWrap);
					newI.SetHasNoSignedWrap(bo.HasNoSignedWrap);
				}
				if (IsPossiblyExactOperator(bo))
					newI.SetIsExact(bo.IsExact);
				if (IsFPMathOperator(bo))
					newI.CopyFastMathFlags(inst);
			}
			return new_;
		case .ICmp:
			return builder.CreateICmp(((CmpInst)inst).mPredicate, newOps[0], newOps[1]);
		case .FCmp:
			return builder.CreateFCmp(((CmpInst)inst).mPredicate, newOps[0], newOps[1]);
		case .Trunc, .ZExt, .SExt, .FPToUI, .FPToSI, .UIToFP, .SIToFP, .FPTrunc, .FPExt:
			// It's possible that the mask has a different number of elements from
			// the original cast. We recompute the destination type to match the mask.
			let destTy = IRType.Vector(inst.mType.ScalarType, newOps[0].mType.ElementCount);
			return builder.CreateCast(inst.mOpcode, newOps[0], destTy);
		case .GetElementPtr:
			let ptr = newOps[0];
			let idx = newOps.Slice(1);
			return builder.CreateGEP(((User)inst).GEPSourceType, ptr, idx, "", ((User)inst).GEPFlags);
		default:
		}
		Runtime.FatalError("failed to rebuild vector instructions");
	}

	static Value EvaluateInDifferentElementOrder(Value v, Span<int32> mask, FoldingBuilder builder)
	{
		// Mask.size() does not need to be equal to the number of vector elements.
		let eltTy = v.mType.ScalarType;

		if (v is PoisonValue)
			return PoisonValue.Get(eltTy.mContext.GetVector(eltTy, (uint64)(mask.Length)));

		if (Match(v, m_Undef()))
			return UndefValue.Get(eltTy.mContext.GetVector(eltTy, (uint64)(mask.Length)));

		if (v is ConstantAggregateZero)
			return Constant.NullValue(eltTy.mContext.GetVector(eltTy, (uint64)(mask.Length)));

		if (let c = v as Constant)
			return ConstantExpr.ShuffleVector(c, PoisonValue.Get(c.mType), mask);

		let inst = (Instruction)v;
		switch (inst.mOpcode)
		{
		case .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor, .ICmp, .FCmp,
			.Trunc, .ZExt, .SExt, .FPToUI, .FPToSI, .UIToFP, .SIToFP, .FPTrunc, .FPExt, .Select, .GetElementPtr:
			let newOps = scope List<Value>();
			bool needsRebuild = mask.Length != ((int)inst.mType.NumElements);
			for (int i = 0, int e = inst.NumOperands; i != e; i++)
			{
				Value v = null;
				// Recursively call evaluateInDifferentElementOrder on vector arguments
				// as well. E.g. GetElementPtr may have scalar operands even if the
				// return value is a vector, so we need to examine the operand type.
				if (inst.GetOperand(i).mType.IsVector)
					v = EvaluateInDifferentElementOrder(inst.GetOperand(i), mask, builder);
				else
					v = inst.GetOperand(i);
				newOps.Add(v);
				needsRebuild |= v != inst.GetOperand(i);
			}
			if (needsRebuild)
				return BuildNew(inst, newOps, builder);
			return inst;
		case .InsertElement:
			int element = (int)((ConstantInt)inst.GetOperand(2)).mValue.LimitedValue();

			// The insertelement was inserting at Element. Figure out which element
			// that becomes after shuffling. The answer is guaranteed to be unique
			// by CanEvaluateShuffled.
			bool found = false;
			int index = 0;
			for (int e = mask.Length; index != e; index++)
			{
				if (mask[index] == element)
				{
					found = true;
					break;
				}
			}

			// If element is not in Mask, no need to handle the operand 1 (element to
			// be inserted). Just evaluate values in operand 0 according to Mask.
			if (!found)
				return EvaluateInDifferentElementOrder(inst.GetOperand(0), mask, builder);

			let v = EvaluateInDifferentElementOrder(inst.GetOperand(0), mask, builder);
			builder.SetInsertPoint(inst);
			return builder.CreateInsertElement(v, inst.GetOperand(1), (uint64)index);
		default:
		}
		Runtime.FatalError("failed to reorder elements of vector instruction!");
	}

	// Returns true if the shuffle is extracting a contiguous range of values from
	// LHS, for example:
	//                 +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
	//   Input:        |AA|BB|CC|DD|EE|FF|GG|HH|II|JJ|KK|LL|MM|NN|OO|PP|
	//   Shuffles to:  |EE|FF|GG|HH|
	//                 +--+--+--+--+
	static bool IsShuffleExtractingFromLHS(ShuffleVectorInst svi, Span<int32> mask)
	{
		int lhsElems = (int)svi.GetOperand(0).mType.NumElements;
		int maskElems = mask.Length;
		int begIdx = mask.Front;
		int endIdx = mask.Back;
		if ((begIdx > endIdx) || (endIdx >= lhsElems) || ((endIdx - begIdx) != (maskElems - 1)))
			return false;
		for (int i = 0; i != maskElems; i++)
		{
			if (((int)mask[i]) != (begIdx + i))
				return false;
		}
		return true;
	}

	/// These are the ingredients in an alternate form binary operator as described
	/// below.
	struct BinopElts
	{
		public Opcode mOpcode;
		public Value mOp0;
		public Value mOp1;

		public this(Opcode opc = (Opcode)0, Value v0 = null, Value v1 = null)
		{
			mOpcode = opc;
			mOp0 = v0;
			mOp1 = v1;
		}
	}

	/// Binops may be transformed into binops with different opcodes and operands.
	/// Reverse the usual canonicalization to enable folds with the non-canonical
	/// form of the binop. If a transform is possible, return the elements of the
	/// new binop. If not, return invalid elements.
	static BinopElts GetAlternateBinop(Instruction bo, DataLayout dl)
	{
		let bo0 = bo.GetOperand(0);
		let bo1 = bo.GetOperand(1);
		let ty = bo.mType;
		switch (bo.mOpcode)
		{
		case .Shl:
			// shl X, C --> mul X, (1 << C)
			Constant c = null;
			if (Match(bo1, m_ImmConstant(ref c)))
			{
				let shlOne = ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, ConstantInt.Get(ty, 1), c, dl);
				return BinopElts(.Mul, bo0, shlOne);
			}
		case .Or:
			// or disjoin X, C --> add X, C
			if (bo.IsDisjoint)
				return BinopElts(.Add, bo0, bo1);
		case .Sub:
			// sub 0, X --> mul X, -1
			if (Match(bo0, m_ZeroInt()))
				return BinopElts(.Mul, bo1, Constant.AllOnesValue(ty));
		default:
			break;
		}
		return BinopElts();
	}

	/// A select shuffle of a select shuffle with a shared operand can be reduced
	/// to a single select shuffle. This is an obvious improvement in IR, and the
	/// backend is expected to lower select shuffles efficiently.
	static Instruction FoldSelectShuffleOfSelectShuffle(ShuffleVectorInst shuf)
	{
		var op0 = shuf.GetOperand(0);
		var op1 = shuf.GetOperand(1);
		let mask = scope List<int32>()..AddRange(shuf.mMask);
		int numElts = mask.Count;

		// Canonicalize a select shuffle with common operand as Op1.
		var shufOp = op0 as ShuffleVectorInst;
		if ((shufOp != null) && shufOp.IsSelect && ((shufOp.GetOperand(0) == op1) || (shufOp.GetOperand(1) == op1)))
		{
			Swap!(op0, op1);
			ShuffleVectorInst.CommuteMask(mask, numElts);
		}

		shufOp = op1 as ShuffleVectorInst;
		if ((shufOp == null) || !shufOp.IsSelect || ((shufOp.GetOperand(0) != op0) && (shufOp.GetOperand(1) != op0)))
			return null;

		var x = shufOp.GetOperand(0);
		var y = shufOp.GetOperand(1);
		let mask1 = scope List<int32>()..AddRange(shufOp.mMask);

		// Canonicalize common operand (Op0) as X (first operand of first shuffle).
		if (y == op0)
		{
			Swap!(x, y);
			ShuffleVectorInst.CommuteMask(mask1, numElts);
		}

		// If the mask chooses from X (operand 0), it stays the same.
		// If the mask chooses from the earlier shuffle, the other mask value is
		// transferred to the combined select shuffle:
		// shuf X, (shuf X, Y, M1), M --> shuf X, Y, M'
		let newMask = scope List<int32>()..AddRepeated(numElts, default);
		for (int i = 0; i != numElts; i++)
			newMask[i] = (mask[i] < ((int)numElts)) ? mask[i] : mask1[i];

		// A select mask with undef elements might look like an identity mask.
		return ShuffleVectorInst.Create(x, y, newMask);
	}

	static Instruction FoldSelectShuffleWith1Binop(ShuffleVectorInst shuf, SimplifyQuery sq)
	{
		// Are we shuffling together some value and that same value after it has been
		// modified by a binop with a constant?
		var op0 = shuf.GetOperand(0);
		var op1 = shuf.GetOperand(1);
		Constant c = null;
		bool op0IsBinop = false;
		if (Match(op0, m_BinOp(m_Specific(op1), m_Constant(ref c))))
			op0IsBinop = true;
		else if (Match(op1, m_BinOp(m_Specific(op0), m_Constant(ref c))))
			op0IsBinop = false;
		else
			return null;

		// The identity constant for a binop leaves a variable operand unchanged. For
		// a vector, this is a splat of something like 0, -1, or 1.
		// If there's no identity constant for this binop, we're done.
		let bo = (Instruction)(op0IsBinop ? op0 : op1);
		Opcode bOpcode = bo.mOpcode;
		let idC = ConstantExpr.BinOpIdentity(bOpcode, shuf.mType, true);
		if (idC == null)
			return null;

		let x = op0IsBinop ? op1 : op0;

		// Prevent folding in the case the non-binop operand might have NaN values.
		// If X can have NaN elements then we have that the floating point math
		// operation in the transformed code may not preserve the exact NaN
		// bit-pattern -- e.g. `fadd sNaN, 0.0 -> qNaN`.
		// This makes the transformation incorrect since the original program would
		// have preserved the exact NaN bit-pattern.
		// Avoid the folding if X can have NaN elements.
		if (shuf.mType.ElementType.IsFloatingPoint && !IsKnownNeverNaN(x, sq))
			return null;

		// Shuffle identity constants into the lanes that return the original value.
		// Example: shuf (mul X, {-1,-2,-3,-4}), X, {0,5,6,3} --> mul X, {-1,1,1,-4}
		// Example: shuf X, (add X, {-1,-2,-3,-4}), {0,1,6,7} --> add X, {0,0,-3,-4}
		// The existing binop constant vector remains in the same operand position.
		var mask = shuf.mMask;
		var newC = op0IsBinop ? ConstantExpr.ShuffleVector(c, idC, mask) : ConstantExpr.ShuffleVector(idC, c, mask);

		bool mightCreatePoisonOrUB = IsContained(mask, ShuffleVectorInst.cPoison) && (bOpcode.IsIntDivRem || bOpcode.IsShift);
		if (mightCreatePoisonOrUB)
			newC = GetSafeVectorConstantForBinop(bOpcode, newC, true);

		// shuf (bop X, C), X, M --> bop X, C'
		// shuf X, (bop X, C), M --> bop X, C'
		let newBO = Instruction.CreateBinary(bOpcode, x, newC);
		newBO.CopyIRFlags(bo);

		// An undef shuffle mask element may propagate as an undef constant element in
		// the new binop. That would produce poison where the original code might not.
		// If we already made a safe constant, then there's no danger.
		if (IsContained(mask, ShuffleVectorInst.cPoison) && !mightCreatePoisonOrUB)
			newBO.DropPoisonGeneratingFlags();
		return newBO;
	}

	/// If we have an insert of a scalar to a non-zero element of an undefined
	/// vector and then shuffle that value, that's the same as inserting to the zero
	/// element and shuffling. Splatting from the zero element is recognized as the
	/// canonical form of splat.
	static Instruction CanonicalizeInsertSplat(ShuffleVectorInst shuf, FoldingBuilder builder)
	{
		let op0 = shuf.GetOperand(0);
		let op1 = shuf.GetOperand(1);
		let mask = shuf.mMask;
		Value x = null;
		uint64 indexC = 0;

		// Match a shuffle that is a splat to a non-zero element.
		if ((!Match(op0, m_OneUse(m_InsertElt(m_Poison(), m_Value(ref x), m_ConstantInt(ref indexC))))) || !Match(op1, m_Poison()) ||
			Match(mask, m_ZeroMask()) || (indexC == 0))
			return null;

		// Insert into element 0 of a poison vector.
		let poisonVec = PoisonValue.Get(shuf.mType);
		let newIns = builder.CreateInsertElement(poisonVec, x, (uint64)0);

		// Splat from element 0. Any mask element that is poison remains poison.
		// For example:
		// shuf (inselt poison, X, 2), _, <2,2,undef>
		//   --> shuf (inselt poison, X, 0), poison, <0,0,undef>
		int numMaskElts = (int)shuf.mType.NumElements;
		let newMask = scope List<int32>()..AddRepeated(numMaskElts, 0);
		for (int i = 0; i != numMaskElts; i++)
		{
			if (mask[i] == ShuffleVectorInst.cPoison)
				newMask[i] = mask[i];
		}

		return ShuffleVectorInst.Create(newIns, newMask);
	}

	/// Convert a narrowing shuffle of a bitcasted vector into a vector truncate.
	/// Example (little endian):
	/// shuf (bitcast <4 x i16> X to <8 x i8>), <0, 2, 4, 6> --> trunc X to <4 x i8>
	static Instruction FoldTruncShuffle(ShuffleVectorInst shuf, bool isBigEndian)
	{
		// This must be a bitcasted shuffle of 1 vector integer operand.
		let destType = shuf.mType;
		Value x = null;
		if ((!Match(shuf.GetOperand(0), m_BitCast(m_Value(ref x)))) || !Match(shuf.GetOperand(1), m_Poison()) || !destType.IsIntOrIntVector)
			return null;

		// The source type must have the same number of elements as the shuffle,
		// and the source element type must be larger than the shuffle element type.
		let srcType = x.mType;
		if (!srcType.IsVector || !srcType.IsIntOrIntVector || (((int)srcType.NumElements) != ((int)destType.NumElements)) ||
			((srcType.ScalarSizeInBits % destType.ScalarSizeInBits) != 0))
			return null;

		// Last, check that the mask chooses the correct low bits for each narrow
		// element in the result.
		uint64 truncRatio = (uint64)(srcType.ScalarSizeInBits / destType.ScalarSizeInBits);
		let mask = shuf.mMask;
		for (int i = 0, int e = mask.Length; i != e; i++)
		{
			if (mask[i] == ShuffleVectorInst.cPoison)
				continue;
			uint64 lsbIndex = isBigEndian ? (((uint64)(i + 1)) * truncRatio) - 1 : ((uint64)i) * truncRatio;
			if (mask[i] != ((int)lsbIndex))
				return null;
		}

		return Instruction.CreateCast(.Trunc, x, destType);
	}

	/// Match a shuffle-select-shuffle pattern where the shuffles are widening and
	/// narrowing (concatenating with poison and extracting back to the original
	/// length). This allows replacing the wide select with a narrow select.
	static Instruction NarrowVectorSelect(ShuffleVectorInst shuf, FoldingBuilder builder)
	{
		// This must be a narrowing identity shuffle. It extracts the 1st N elements
		// of the 1st vector operand of a shuffle.
		if (!Match(shuf.GetOperand(1), m_Poison()) || !shuf.IsIdentityWithExtract)
			return null;

		// The vector being shuffled must be a vector select that we can eliminate.
		// TODO: The one-use requirement could be eased if X and/or Y are constants.
		Value cond = null;
		Value x = null;
		Value y = null;
		if (!Match(shuf.GetOperand(0), m_OneUse(m_Select(m_Value(ref cond), m_Value(ref x), m_Value(ref y)))))
			return null;

		// We need a narrow condition value. It must be extended with poison elements
		// and have the same number of elements as this shuffle.
		int narrowNumElts = (int)shuf.mType.NumElements;
		Value narrowCond = null;
		if ((!Match(cond, m_OneUse(m_Shuffle(m_Value(ref narrowCond), m_Poison())))) || (((int)narrowCond.mType.NumElements) != narrowNumElts) ||
			(!((ShuffleVectorInst)cond).IsIdentityWithPadding))
			return null;

		// shuf (sel (shuf NarrowCond, poison, WideMask), X, Y), poison, NarrowMask)
		// -->
		// sel NarrowCond, (shuf X, poison, NarrowMask), (shuf Y, poison, NarrowMask)
		let narrowX = builder.CreateShuffleVector(x, shuf.mMask);
		let narrowY = builder.CreateShuffleVector(y, shuf.mMask);
		return Instruction.CreateSelect(narrowCond, narrowX, narrowY);
	}

	/// Canonicalize FP negate/abs after shuffle.
	static Instruction FoldShuffleOfUnaryOps(ShuffleVectorInst shuf, FoldingBuilder builder)
	{
		let s0 = shuf.GetOperand(0) as Instruction;
		Value x = null;
		if ((s0 == null) || (!Match(s0, m_CombineOr(m_FNeg(m_Value(ref x)), m_FAbs(m_Value(ref x))))))
			return null;

		bool isFNeg = s0.mOpcode == .FNeg;

		// Match 2-input (binary) shuffle.
		let s1 = shuf.GetOperand(1) as Instruction;
		Value y = null;
		if ((s1 == null) || (!Match(s1, m_CombineOr(m_FNeg(m_Value(ref y)), m_FAbs(m_Value(ref y))))) || (s0.mOpcode != s1.mOpcode) ||
			(!s0.HasOneUse && !s1.HasOneUse))
			return null;

		// shuf (fneg/fabs X), (fneg/fabs Y), Mask --> fneg/fabs (shuf X, Y, Mask)
		let newShuf = builder.CreateShuffleVector(x, y, shuf.mMask);
		Instruction newF = null;
		if (isFNeg)
			newF = Instruction.CreateFNeg(newShuf);
		else
		{
			let fAbs = Intrinsic.Get(IntrinsicID.Fabs).Declare(shuf.Module, params scope IRType[](shuf.mType));
			newF = CallBase.Create(fAbs, scope Value[](newShuf));
		}
		newF.CopyIRFlags(s0);
		newF.AndIRFlags(s1);
		return newF;
	}

	/// Canonicalize casts after shuffle.
	static Instruction FoldCastShuffle(ShuffleVectorInst shuf, FoldingBuilder builder)
	{
		let cast0 = AsCastInst(shuf.GetOperand(0));
		if (cast0 == null)
			return null;

		// TODO: Allow other opcodes? That would require easing the type restrictions
		//       below here.
		Opcode castOpcode = cast0.mOpcode;
		switch (castOpcode)
		{
		case .SExt, .ZExt, .FPToSI, .FPToUI, .SIToFP, .UIToFP:
			break;
		default:
			return null;
		}

		let castSrcTy = cast0.GetOperand(0).mType;
		let shufTy = shuf.mType;
		let shufOpTy = shuf.GetOperand(0).mType;

		// TODO: Allow length-increasing shuffles?
		if (shufTy.MinNumElements > shufOpTy.MinNumElements)
			return null;

		// shuffle (cast X), Poison, identity-with-extract-mask -->
		// cast (shuffle X, Poison, identity-with-extract-mask).
		if ((shuf.GetOperand(1) is PoisonValue) && cast0.HasOneUse && shuf.IsIdentityWithExtract)
		{
			let newIns = builder.CreateShuffleVector(cast0.GetOperand(0), PoisonValue.Get(castSrcTy), shuf.mMask);
			return Instruction.CreateCast(cast0.mOpcode, newIns, shuf.mType);
		}

		let cast1 = AsCastInst(shuf.GetOperand(1));
		// Do we have 2 matching cast operands?
		if ((cast1 == null) || (cast0.mOpcode != cast1.mOpcode) || (cast0.GetOperand(0).mType != cast1.GetOperand(0).mType))
			return null;

		// TODO: Allow element-size-decreasing casts (ex: fptosi float to i8)?
		if (((uint64)castSrcTy.PrimitiveSizeInBits) > ((uint64)shufOpTy.PrimitiveSizeInBits))
			return null;

		// At least one of the operands must have only one use (the shuffle).
		if (!cast0.HasOneUse && !cast1.HasOneUse)
			return null;

		// shuffle (cast X), (cast Y), Mask --> cast (shuffle X, Y, Mask)
		let x = cast0.GetOperand(0);
		let y = cast1.GetOperand(0);
		let newShuf = builder.CreateShuffleVector(x, y, shuf.mMask);
		return Instruction.CreateCast(castOpcode, newShuf, shufTy);
	}

	/// Try to fold an extract subvector operation.
	static Instruction FoldIdentityExtractShuffle(ShuffleVectorInst shuf)
	{
		let op0 = shuf.GetOperand(0);
		let op1 = shuf.GetOperand(1);
		if (!shuf.IsIdentityWithExtract || !Match(op1, m_Poison()))
			return null;

		// Check if we are extracting all bits of an inserted scalar:
		// extract-subvec (bitcast (inselt ?, X, 0) --> bitcast X to subvec type
		Value x = null;
		if (Match(op0, m_BitCast(m_InsertElt(m_Value(), m_Value(ref x), m_Zero()))) &&
			(((uint64)x.mType.PrimitiveSizeInBits) == ((uint64)shuf.mType.PrimitiveSizeInBits)))
			return Instruction.CreateCast(.BitCast, x, shuf.mType);

		// Try to combine 2 shuffles into 1 shuffle by concatenating a shuffle mask.
		Value y = null;
		Span<int32> mask = default;
		if (!Match(op0, m_Shuffle(m_Value(ref x), m_Value(ref y), m_Mask(ref mask))))
			return null;

		// Be conservative with shuffle transforms. If we can't kill the 1st shuffle,
		// then combining may result in worse codegen.
		if (!op0.HasOneUse)
			return null;

		// We are extracting a subvector from a shuffle. Remove excess elements from
		// the 1st shuffle mask to eliminate the extract.
		//
		// This transform is conservatively limited to identity extracts because we do
		// not allow arbitrary shuffle mask creation as a target-independent transform
		// (because we can't guarantee that will lower efficiently).
		//
		// If the extracting shuffle has an poison mask element, it transfers to the
		// new shuffle mask. Otherwise, copy the original mask element. Example:
		//   shuf (shuf X, Y, <C0, C1, C2, poison, C4>), poison, <0, poison, 2, 3> -->
		//   shuf X, Y, <C0, poison, C2, poison>
		int numElts = (int)shuf.mType.NumElements;
		let newMask = scope List<int32>()..AddRepeated(numElts, default);

		for (int i = 0; i != numElts; i++)
		{
			int extractMaskElt = shuf.mMask[i];
			int maskElt = mask[i];
			newMask[i] = (int32)((extractMaskElt == -1) ? extractMaskElt : maskElt);
		}
		return ShuffleVectorInst.Create(x, y, newMask);
	}

	/// Try to replace a shuffle with an insertelement or try to replace a shuffle
	/// operand with the operand of an insertelement.
	static Instruction FoldShuffleWithInsert(ShuffleVectorInst shuf, InstCombiner ic)
	{
		var v0 = shuf.GetOperand(0);
		var v1 = shuf.GetOperand(1);
		let mask = scope List<int32>()..AddRange(shuf.mMask);

		int numElts = mask.Count;
		int inpNumElts = (int)v0.mType.NumElements;

		// This is a specialization of a fold in SimplifyDemandedVectorElts. We may
		// not be able to handle it there if the insertelement has >1 use.
		// If the shuffle has an insertelement operand but does not choose the
		// inserted scalar element from that value, then we can replace that shuffle
		// operand with the source vector of the insertelement.
		Value x = null;
		uint64 idxC = 0;
		if (Match(v0, m_InsertElt(m_Value(ref x), m_Value(), m_ConstantInt(ref idxC))))
		{
			// shuf (inselt X, ?, IdxC), ?, Mask --> shuf X, ?, Mask
			if (!mask.Contains((int32)idxC))
				return ic.ReplaceOperand(shuf, 0, x);
		}
		if (Match(v1, m_InsertElt(m_Value(ref x), m_Value(), m_ConstantInt(ref idxC))))
		{
			// Offset the index constant by the vector width because we are checking for
			// accesses to the 2nd vector input of the shuffle.
			idxC += (uint64)inpNumElts;
			// shuf ?, (inselt X, ?, IdxC), Mask --> shuf ?, X, Mask
			if (!mask.Contains((int32)idxC))
				return ic.ReplaceOperand(shuf, 1, x);
		}
		// For the rest of the transform, the shuffle must not change vector sizes.
		// TODO: This restriction could be removed if the insert has only one use
		//       (because the transform would require a new length-changing shuffle).
		if (numElts != inpNumElts)
			return null;

		// shuffle (insert ?, Scalar, IndexC), V1, Mask --> insert V1, Scalar, IndexC'
		bool IsShufflingScalarIntoOp1(ref Value scalar, ref ConstantInt indexC)
		{
			// We need an insertelement with a constant index.
			if (!Match(v0, m_InsertElt(m_Value(), m_Value(ref scalar), m_ConstantInt(ref indexC))))
				return false;

			// Test the shuffle mask to see if it splices the inserted scalar into the
			// operand 1 vector of the shuffle.
			int newInsIndex = -1;
			for (int i = 0; i != numElts; i++)
			{
				// Ignore undef mask elements.
				if (mask[i] == (-1))
					continue;

				// The shuffle takes elements of operand 1 without lane changes.
				if (mask[i] == (numElts + i))
					continue;

				// The shuffle must choose the inserted scalar exactly once.
				if ((newInsIndex != (-1)) || (mask[i] != indexC.SExtValue))
					return false;

				// The shuffle is placing the inserted scalar into element i.
				newInsIndex = i;
			}

			// Index is updated to the potentially translated insertion lane.
			indexC = (ConstantInt)ConstantInt.Get(indexC.mType, (uint64)newInsIndex);
			return true;
		}

		// If the shuffle is unnecessary, insert the scalar operand directly into
		// operand 1 of the shuffle. Example:
		// shuffle (insert ?, S, 1), V1, <1, 5, 6, 7> --> insert V1, S, 0
		Value scalar = null;
		ConstantInt indexC = null;
		if (IsShufflingScalarIntoOp1(ref scalar, ref indexC))
			return Instruction.CreateInsertElement(v1, scalar, indexC);

		// Try again after commuting shuffle. Example:
		// shuffle V0, (insert ?, S, 0), <0, 1, 2, 4> -->
		// shuffle (insert ?, S, 0), V0, <4, 5, 6, 0> --> insert V0, S, 3
		Swap!(v0, v1);
		ShuffleVectorInst.CommuteMask(mask, numElts);
		if (IsShufflingScalarIntoOp1(ref scalar, ref indexC))
			return Instruction.CreateInsertElement(v1, scalar, indexC);

		return null;
	}

	static Instruction FoldIdentityPaddedShuffles(ShuffleVectorInst shuf)
	{
		// Match the operands as identity with padding (also known as concatenation
		// with undef) shuffles of the same source type. The backend is expected to
		// recreate these concatenations from a shuffle of narrow operands.
		let shuffle0 = shuf.GetOperand(0) as ShuffleVectorInst;
		let shuffle1 = shuf.GetOperand(1) as ShuffleVectorInst;
		if ((shuffle0 == null) || !shuffle0.IsIdentityWithPadding || (shuffle1 == null) || !shuffle1.IsIdentityWithPadding)
			return null;

		// We limit this transform to power-of-2 types because we expect that the
		// backend can convert the simplified IR patterns to identical nodes as the
		// original IR.
		// TODO: If we can verify the same behavior for arbitrary types, the
		//       power-of-2 checks can be removed.
		let x = shuffle0.GetOperand(0);
		let y = shuffle1.GetOperand(0);
		if ((x.mType != y.mType) || !MathExtras.IsPowerOf2((uint64)(int)shuf.mType.NumElements) ||
			!MathExtras.IsPowerOf2((uint64)(int)shuffle0.mType.NumElements) || !MathExtras.IsPowerOf2((uint64)(int)x.mType.NumElements) ||
			Match(x, m_Undef()) || Match(y, m_Undef()))
			return null;

		// This is a shuffle of 2 widening shuffles. We can shuffle the narrow source
		// operands directly by adjusting the shuffle mask to account for the narrower
		// types:
		// shuf (widen X), (widen Y), Mask --> shuf X, Y, Mask'
		int narrowElts = (int)x.mType.NumElements;
		int wideElts = (int)shuffle0.mType.NumElements;

		let mask = shuf.mMask;
		let newMask = scope List<int32>()..AddRepeated(mask.Length, -1);
		for (int i = 0, int e = mask.Length; i != e; i++)
		{
			if (mask[i] == (-1))
				continue;

			// If this shuffle is choosing an undef element from 1 of the sources, that
			// element is undef.
			if (mask[i] < wideElts)
			{
				if (shuffle0.mMask[mask[i]] == (-1))
					continue;
			}
			else
			{
				if (shuffle1.mMask[mask[i] - wideElts] == (-1))
					continue;
			}

			// If this shuffle is choosing from the 1st narrow op, the mask element is
			// the same. If this shuffle is choosing from the 2nd narrow op, the mask
			// element is offset down to adjust for the narrow vector widths.
			if (mask[i] < wideElts)
				newMask[i] = mask[i];
			else
				newMask[i] = (int32)(mask[i] - (wideElts - narrowElts));
		}
		return ShuffleVectorInst.Create(x, y, newMask);
	}

	// If we have a PHI node with a vector type that is only used to feed
	// itself and be an operand of extractelement at a constant location,
	// try to replace the PHI of the vector type with a PHI of a scalar type.
	public Instruction ScalarizePHI(Instruction ei, PHINode pn)
	{
		let extracts = scope List<Instruction>();
		// The users we want the PHI to have are:
		// 1) The EI ExtractElement (we already know this)
		// 2) Possibly more ExtractElements with the same index.
		// 3) Another operand, which will feed back into the PHI.
		Instruction phiUser = null;
		for (let u in pn.Users)
		{
			if (let eu = AsExtractElementInst(u))
			{
				if (ei.GetOperand(1) == eu.GetOperand(1))
					extracts.Add(eu);
				else
					return null;
			}
			else if (phiUser == null)
				phiUser = (Instruction)u;
			else
				return null;
		}

		if (phiUser == null)
			return null;

		// Verify that this PHI user has one use, which is the PHI itself,
		// and that it is a binary operation which is cheap to scalarize.
		// otherwise return nullptr.
		if (!phiUser.HasOneUse || (phiUser.UserBack != pn) || !IsBinaryOperator(phiUser) || !CheapToScalarize(phiUser, ei.GetOperand(1)))
			return null;

		// Create a scalar PHI node that will replace the vector PHI node
		// just before the current PHI node.
		let scalarPHI = (PHINode)InsertNewInstWith(PHINode.Create(ei.mType, ""), pn);
		// Scalarize each PHI operand.
		for (int i = 0; i < pn.NumIncoming; i++)
		{
			let phiInVal = pn.GetIncomingValue(i);
			let inBB = pn.GetIncomingBlock(i);
			let elt = ei.GetOperand(1);
			// If the operand is the PHI induction variable:
			if (phiInVal == phiUser)
			{
				// Scalarize the binary operation. One operand is the
				// scalar PHI, and the other is extracted from the other
				// vector operand.
				let b0 = phiUser;
				int opId = (b0.GetOperand(0) == pn) ? 1 : 0;
				let op = InsertNewInstWith(Instruction.CreateExtractElement(b0.GetOperand(opId), elt, scope $"{b0.GetOperand(opId).Name}.Elt"), b0);
				// Preserve operand order for binary operation to preserve semantics of
				// non-commutative operations.
				let firstOp = (b0.GetOperand(0) == pn) ? scalarPHI : op;
				let secondOp = (b0.GetOperand(0) == pn) ? op : scalarPHI;
				let newPHIUser = InsertNewInstWith(Instruction.CreateWithCopiedFlags(b0.mOpcode, firstOp, secondOp, b0), b0);
				scalarPHI.AddIncoming(newPHIUser, inBB);
			}
			else
			{
				// Scalarize PHI input:
				let newEI = Instruction.CreateExtractElement(phiInVal, elt, "");
				// Insert the new instruction into the predecessor basic block.
				let pos = phiInVal as Instruction;
				if ((pos != null) && (!(pos is PHINode)))
					InsertNewInstWith(newEI, pos.mNext);
				else
					InsertNewInstWith(newEI, inBB.FirstInsertionPt);

				scalarPHI.AddIncoming(newEI, inBB);
			}
		}

		for (let e in extracts)
		{
			ReplaceInstUsesWith(e, scalarPHI);
			// Add old extract to worklist for DCE.
			AddToWorklist(e);
		}

		return ei;
	}

	public Instruction FoldBitcastExtElt(Instruction ext)
	{
		Value x = null;
		uint64 extIndexC = 0;
		if ((!Match(ext.GetOperand(0), m_BitCast(m_Value(ref x)))) || !Match(ext.GetOperand(1), m_ConstantInt(ref extIndexC)))
			return null;

		let numElts = ext.GetOperand(0).mType.ElementCount;
		let destTy = ext.mType;
		int destWidth = (int)((uint64)destTy.PrimitiveSizeInBits);
		bool isBigEndian = mLayout.mBigEndian;

		// If we are casting an integer to vector and extracting a portion, that is
		// a shift-right and truncate.
		if (x.mType.IsInteger)
		{
			// Big endian requires adjusting the extract index since MSB is at index 0.
			// LittleEndian: extelt (bitcast i32 X to v4i8), 0 -> trunc i32 X to i8
			// BigEndian: extelt (bitcast i32 X to v4i8), 0 -> trunc i32 (X >> 24) to i8
			if (isBigEndian)
				extIndexC = ((uint64)(numElts - 1)) - extIndexC;
			int shiftAmountC = (int)(extIndexC * ((uint64)destWidth));
			if (((shiftAmountC == 0) || IsDesirableIntType((int)((uint64)x.mType.PrimitiveSizeInBits))) && ext.GetOperand(0).HasOneUse)
			{
				if (shiftAmountC != 0)
					x = mBuilder.CreateLShr(x, (uint64)shiftAmountC, "extelt.offset");
				if (destTy.IsFloatingPoint)
				{
					let dstIntTy = x.Context.GetInt(destWidth);
					let trunc = mBuilder.CreateTrunc(x, dstIntTy);
					return Instruction.CreateCast(.BitCast, trunc, destTy);
				}
				return Instruction.CreateCast(.Trunc, x, destTy);
			}
		}

		if (!x.mType.IsVector)
			return null;

		// If this extractelement is using a bitcast from a vector of the same number
		// of elements, see if we can find the source element from the source vector:
		// extelt (bitcast VecX), IndexC --> bitcast X[IndexC]
		let srcTy = x.mType;
		let numSrcElts = srcTy.ElementCount;
		if (numSrcElts == numElts)
		{
			if (let elt = FindScalarElement(x, (int)extIndexC))
				return Instruction.CreateCast(.BitCast, elt, destTy);
		}

		// If the source elements are wider than the destination, try to shift and
		// truncate a subset of scalar bits of an insert op.
		if (numSrcElts.mCount < numElts.mCount)
		{
			Value scalar = null;
			Value vec = null;
			uint64 insIndexC = 0;
			if (!Match(x, m_InsertElt(m_Value(ref vec), m_Value(ref scalar), m_ConstantInt(ref insIndexC))))
				return null;

			// The extract must be from the subset of vector elements that we inserted
			// into. Example: if we inserted element 1 of a <2 x i64> and we are
			// extracting an i16 (narrowing ratio = 4), then this extract must be from 1
			// of elements 4-7 of the bitcasted vector.
			int narrowingRatio = numElts / numSrcElts;

			if ((extIndexC / ((uint64)narrowingRatio)) != insIndexC)
			{
				// Remove insertelement, if we don't use the inserted element.
				// extractelement (bitcast (insertelement (Vec, b)), a) ->
				// extractelement (bitcast (Vec), a)
				// FIXME: this should be removed to SimplifyDemandedVectorElts,
				// once scale vectors are supported.
				if (x.HasOneUse && ext.GetOperand(0).HasOneUse)
				{
					let newBC = mBuilder.CreateBitCast(vec, ext.GetOperand(0).mType);
					return Instruction.CreateExtractElement(newBC, ext.GetOperand(1));
				}
				return null;
			}

			// We are extracting part of the original scalar. How that scalar is
			// inserted into the vector depends on the endian-ness. Example:
			//              Vector Byte Elt Index:    0  1  2  3  4  5  6  7
			//                                       +--+--+--+--+--+--+--+--+
			// inselt <2 x i32> V, <i32> S, 1:       |V0|V1|V2|V3|S0|S1|S2|S3|
			// extelt <4 x i16> V', 3:               |                 |S2|S3|
			//                                       +--+--+--+--+--+--+--+--+
			// If this is little-endian, S2|S3 are the MSB of the 32-bit 'S' value.
			// If this is big-endian, S2|S3 are the LSB of the 32-bit 'S' value.
			// In this example, we must right-shift little-endian. Big-endian is just a
			// truncate.
			int chunk = (int)(extIndexC % ((uint64)narrowingRatio));
			if (isBigEndian)
				chunk = (narrowingRatio - 1) - chunk;

			// Bail out if this is an FP vector to FP vector sequence. That would take
			// more instructions than we started with unless there is no shift, and it
			// may not be handled as well in the backend.
			bool needSrcBitcast = srcTy.ScalarType.IsFloatingPoint;
			bool needDestBitcast = destTy.IsFloatingPoint;
			if (needSrcBitcast && needDestBitcast)
				return null;

			int srcWidth = srcTy.ScalarSizeInBits;
			int shAmt = chunk * destWidth;

			// TODO: This limitation is more strict than necessary. We could sum the
			// number of new instructions and subtract the number eliminated to know if
			// we can proceed.
			if (!x.HasOneUse || (!ext.GetOperand(0).HasOneUse))
			{
				if (needSrcBitcast || needDestBitcast)
					return null;
			}

			if (needSrcBitcast)
			{
				let srcIntTy = scalar.Context.GetInt(srcWidth);
				scalar = mBuilder.CreateBitCast(scalar, srcIntTy);
			}

			if (shAmt != 0)
			{
				// Bail out if we could end with more instructions than we started with.
				if (!ext.GetOperand(0).HasOneUse)
					return null;
				scalar = mBuilder.CreateLShr(scalar, (uint64)shAmt);
			}

			if (needDestBitcast)
			{
				let destIntTy = scalar.Context.GetInt(destWidth);
				return Instruction.CreateCast(.BitCast, mBuilder.CreateTrunc(scalar, destIntTy), destTy);
			}
			return Instruction.CreateCast(.Trunc, scalar, destTy);
		}

		return null;
	}

	public Instruction VisitExtractElementInst(Instruction ei)
	{
		let srcVec = ei.GetOperand(0);
		let index = ei.GetOperand(1);
		if (let v = InstructionSimplify.SimplifyExtractElementInst(srcVec, index, mSQ.GetWithInstruction(ei)))
			return ReplaceInstUsesWith(ei, v);

		// extractelt (select %x, %vec1, %vec2), %const ->
		// select %x, %vec1[%const], %vec2[%const]
		// TODO: Support constant folding of multiple select operands:
		// extractelt (select %x, %vec1, %vec2), (select %x, %c1, %c2)
		// If the extractelement will for instance try to do out of bounds accesses
		// because of the values of %c1 and/or %c2, the sequence could be optimized
		// early. This is currently not possible because constant folding will reach
		// an unreachable assertion if it doesn't find a constant operand.
		if (let si = AsSelectInst(ei.GetOperand(0)))
		{
			if (si.GetOperand(0).mType.IsInteger && (ei.GetOperand(1) is Constant))
			{
				if (let r = FoldOpIntoSelect(ei, si))
					return r;
			}
		}

		// If extracting a specified index from the vector, see if we can recursively
		// find a previously computed scalar that was inserted into the vector.
		let indexC = index as ConstantInt;
		bool hasKnownValidIndex = false;
		if (indexC != null)
		{
			// Canonicalize type of constant indices to i64 to simplify CSE
			if (let newIdx = GetPreferredVectorIndex(indexC))
				return ReplaceOperand(ei, 1, newIdx);

			let ec = ei.GetOperand(0).mType.ElementCount;
			int numElts = (int)ec.mCount;
			hasKnownValidIndex = indexC.mValue.ULt((uint64)numElts);

			if (let ii = AsIntrinsicInst(srcVec))
			{
				IntrinsicID iid = ii.IntrinsicID;
				// Index needs to be lower than the minimum size of the vector, because
				// for scalable vector, the vector size is known at run time.
				if ((iid == .Stepvector) && indexC.mValue.ULt((uint64)numElts))
				{
					let ty = ei.mType;
					int bitWidth = ty.BitWidth;
					Value idx = null;
					// Return index when its value does not exceed the allowed limit
					// for the element type of the vector.
					// TODO: Truncate out-of-range values.
					if (indexC.mValue.ActiveBits <= bitWidth)
						idx = ConstantInt.Get(ty, indexC.mValue.ZExtOrTrunc(bitWidth));
					else
						return null;
					return ReplaceInstUsesWith(ei, idx);
				}
			}

			// InstSimplify should handle cases where the index is invalid.
			// For fixed-length vector, it's invalid to extract out-of-range element.
			if (!ec.IsScalable && indexC.mValue.UGe((uint64)numElts))
				return null;

			if (let inst = FoldBitcastExtElt(ei))
				return inst;

			// If there's a vector PHI feeding a scalar use through this extractelement
			// instruction, try to scalarize the PHI.
			if (let phi = srcVec as PHINode)
			{
				if (let scalarPHI = ScalarizePHI(ei, phi))
					return scalarPHI;
			}
		}

		// If SrcVec is a subvector starting at index 0, extract from the
		// wider source vector
		Value v = null;
		if (Match(srcVec, m_Intrinsic(.VectorExtract, m_Value(ref v), m_Zero())))
			return Instruction.CreateExtractElement(v, index);

		// TODO come up with a n-ary matcher that subsumes both unary and
		// binary matchers.
		Instruction uo = null;
		if (Match(srcVec, m_UnOp(ref uo)) && CheapToScalarize(srcVec, index))
		{
			// extelt (unop X), Index --> unop (extelt X, Index)
			let x = uo.GetOperand(0);
			let e = mBuilder.CreateExtractElement(x, index);
			return new Instruction(uo.mOpcode, e.mType, e)..CopyIRFlags(uo);
		}

		// If the binop is not speculatable, we cannot hoist the extractelement if
		// it may make the operand poison.
		Instruction bo = null;
		if (Match(srcVec, m_BinOp(ref bo)) && CheapToScalarize(srcVec, index) &&
			(hasKnownValidIndex || IsSafeToSpeculativelyExecuteWithVariableReplaced(bo)))
		{
			// extelt (binop X, Y), Index --> binop (extelt X, Index), (extelt Y, Index)
			let x = bo.GetOperand(0);
			let y = bo.GetOperand(1);
			let e0 = mBuilder.CreateExtractElement(x, index);
			let e1 = mBuilder.CreateExtractElement(y, index);
			return Instruction.CreateWithCopiedFlags(bo.mOpcode, e0, e1, bo);
		}

		Value x = null;
		Value y = null;
		SameSignPredicate pred = .();
		if (Match(srcVec, m_Cmp(ref pred, m_Value(ref x), m_Value(ref y))) && CheapToScalarize(srcVec, index))
		{
			// extelt (cmp X, Y), Index --> cmp (extelt X, Index), (extelt Y, Index)
			let e0 = mBuilder.CreateExtractElement(x, index);
			let e1 = mBuilder.CreateExtractElement(y, index);
			let srcCmpInst = (CmpInst)srcVec;
			return CmpInst.CreateWithCopiedFlags(pred, e0, e1, srcCmpInst);
		}

		if (let inst = srcVec as Instruction)
		{
			if (let ie = AsInsertElementInst(inst))
			{
				// instsimplify already handled the case where the indices are constants
				// and equal by value, if both are constants, they must not be the same
				// value, extract from the pre-inserted value instead.
				if ((ie.GetOperand(2) is Constant) && (indexC != null))
					return ReplaceOperand(ei, 0, ie.GetOperand(0));
			}
			else if (let gep = inst as GetElementPtrInst)
			{
				let vecType = gep.mType;
				let ec = vecType.ElementCount;
				uint64 idxVal = (indexC != null) ? indexC.ZExtValue : 0;
				if ((indexC != null) && (idxVal < ((uint64)ec)) && gep.HasOneUse)
				{
					// Find out why we have a vector result - these are a few examples:
					//  1. We have a scalar pointer and a vector of indices, or
					//  2. We have a vector of pointers and a scalar index, or
					//  3. We have a vector of pointers and a vector of indices, etc.
					// Here we only consider combining when there is exactly one vector
					// operand, since the optimization is less obviously a win due to
					// needing more than one extractelements.
					int vectorOps = CountIf(gep.Operands, scope (v) => v.mType.IsVector);
					if (vectorOps == 1)
					{
						var newPtr = gep.GetOperand(0);
						if (newPtr.mType.IsVector)
							newPtr = mBuilder.CreateExtractElement(newPtr, indexC);

						let newOps = scope List<Value>();
						for (int i = 1; i != gep.NumOperands; i++)
						{
							let op = gep.GetOperand(i);
							if (op.mType.IsVector)
								newOps.Add(mBuilder.CreateExtractElement(op, indexC));
							else
								newOps.Add(op);
						}

						let newGEP = GetElementPtrInst.Create(gep.GEPSourceType, newPtr, newOps);
						newGEP.SetNoWrapFlags(gep.GEPFlags);
						return newGEP;
					}
				}
			}
			else if (let svi = inst as ShuffleVectorInst)
			{
				int splatIndex = GetSplatIndex(svi.mMask);
				// We know the all-0 splat must be reading from the first operand, even
				// in the case of scalable vectors (vscale is always > 0).
				if (splatIndex == 0)
					return Instruction.CreateExtractElement(svi.GetOperand(0), mBuilder.GetInt64(0));

				if (svi.mType.IsFixedVector)
				{
					int? srcIdx = null;
					// getSplatIndex returns -1 to mean not-found.
					if (splatIndex != (-1))
						srcIdx = splatIndex;
					else if (let ci = index as ConstantInt)
						srcIdx = svi.mMask[(int)ci.ZExtValue];

					if (srcIdx.HasValue)
					{
						Value src = null;
						int lhsWidth = (int)svi.GetOperand(0).mType.NumElements;

						if (srcIdx.Value < 0)
							return ReplaceInstUsesWith(ei, PoisonValue.Get(ei.mType));
						if (srcIdx.Value < ((int)lhsWidth))
							src = svi.GetOperand(0);
						else
						{
							srcIdx = srcIdx.Value - lhsWidth;
							src = svi.GetOperand(1);
						}
						let int64Ty = ei.Context.Int64Type;
						return Instruction.CreateExtractElement(src, ConstantInt.Get(int64Ty, (uint64)srcIdx.Value, false));
					}
				}
			}
			else if (let ci = AsCastInst(inst))
			{
				// Canonicalize extractelement(cast) -> cast(extractelement).
				// Bitcasts can change the number of vector elements, and they cost
				// nothing.
				// If the CI has only one use, but that use is inside a loop, this
				// canonicalization is not profitable because it would turn a vector
				// operation into scalar operations inside the loop. Apply the transform
				// when:
				//  - the index is constant and CI has one use, or
				//  - the CI and EI are in the same basic block, so the cast won't be sunk
				//    into a loop.
				if (ci.HasOneUse && (ci.mOpcode != .BitCast) && ((ei.mParent == ci.mParent) || (index is ConstantInt)))
				{
					let ee = mBuilder.CreateExtractElement(ci.GetOperand(0), index);
					return Instruction.CreateCast(ci.mOpcode, ee, ei.mType);
				}
			}
		}

		// Run demanded elements after other transforms as this can drop flags on
		// binops.  If there's two paths to the same final result, we prefer the
		// one which doesn't force us to drop flags.
		if (indexC != null)
		{
			let ec = ei.GetOperand(0).mType.ElementCount;
			int numElts = (int)ec.mCount;
			// This instruction only demands the single element from the input vector.
			// Skip for scalable type, the number of elements is unknown at
			// compile-time.
			if (!ec.IsScalable && (numElts != 1))
			{
				// If the input vector has a single use, simplify it based on this use
				// property.
				if (srcVec.HasOneUse)
				{
					var poisonElts = APInt(numElts, 0);
					var demandedElts = APInt(numElts, 0);
					demandedElts.SetBit((int)indexC.ZExtValue);
					if (let v = SimplifyDemandedVectorElts(srcVec, demandedElts, ref poisonElts))
						return ReplaceOperand(ei, 0, v);
				}
				else
				{
					// If the input vector has multiple uses, simplify it based on a union
					// of all elements used.
					let demandedElts = FindDemandedEltsByAllUsers(srcVec);
					if (!demandedElts.IsAllOnes)
					{
						var poisonElts = APInt(numElts, 0);
						if (let v = SimplifyDemandedVectorElts(srcVec, demandedElts, ref poisonElts, 0, true))
						{
							if (v != srcVec)
							{
								mWorklist.AddValue(srcVec);
								srcVec.ReplaceAllUsesWith(v);
								return ei;
							}
						}
					}
				}
			}
		}
		return null;
	}

	enum AggregateDescription
	{
		/// When analyzing the value that was inserted into an aggregate, we did
		/// not manage to find defining `extractvalue` instruction to analyze.
		NotFound,
		/// When analyzing the value that was inserted into an aggregate, we did
		/// manage to find defining `extractvalue` instruction[s], and everything
		/// matched perfectly - aggregate type, element insertion/extraction index.
		Found,
		/// When analyzing the value that was inserted into an aggregate, we did
		/// manage to find defining `extractvalue` instruction, but there was
		/// a mismatch: either the source type from which the extraction was didn't
		/// match the aggregate type into which the insertion was,
		/// or the extraction/insertion channels mismatched,
		/// or different elements had different source aggregates.
		FoundMismatch
	}

	/// Look for chain of insertvalue's that fully define an aggregate, and trace
	/// back the values inserted, see if they are all were extractvalue'd from
	/// the same source aggregate from the exact same element indexes.
	/// If they were, just reuse the source aggregate.
	/// This potentially deals with PHI indirections.
	public Instruction FoldAggregateConstructionIntoAggregateReuse(ValueIndexInst origIVI)
	{
		let aggTy = origIVI.mType;
		int numAggElts = 0;
		switch (aggTy.mKind)
		{
		case .Struct:
			numAggElts = aggTy.mContained.Count;
		case .Array:
			numAggElts = (int)aggTy.NumElements;
		default:
			Runtime.FatalError("Unhandled aggregate type?");
		}

		// Arbitrary aggregate size cut-off. Motivation for limit of 2 is to be able
		// to handle clang C++ exception struct (which is hardcoded as {i8*, i32}),
		// FIXME: any interesting patterns to be caught with larger limit?
		if (numAggElts > 2)
			return null;

		// Try to find a value of each element of an aggregate.
		// FIXME: deal with more complex, not one-dimensional, aggregate types
		let aggElts = scope List<Instruction>()..AddRepeated(numAggElts, null);

		// Do we know values for each element of the aggregate?
		bool KnowAllElts() => !aggElts.Contains(null);

		int depth = 0;

		// Arbitrary `insertvalue` visitation depth limit. Let's be okay with
		// every element being overwritten twice, which should never happen.
		int depthLimit = 2 * numAggElts;

		// Recurse up the chain of `insertvalue` aggregate operands until either we've
		// reconstructed full initializer or can't visit any more `insertvalue`'s.
		for (var currIVI = origIVI; (depth < depthLimit) && (currIVI != null) && !KnowAllElts(); depth++)
		{
			let insertedValue = currIVI.GetOperand(1) as Instruction;
			// Inserted value must be produced by an instruction. Don't bother with more than single-level aggregates.
			if ((insertedValue == null) || (currIVI.mIndices.Count != 1))
				return null;

			// FIXME: deal with more complex aggregates?
			// Now, we may have already previously recorded the value for this element
			// of an aggregate. If we did, that means the CurrIVI will later be
			// overwritten with the already-recorded value. But if not, let's record it!
			if (aggElts[currIVI.mIndices[0]] == null)
				aggElts[currIVI.mIndices[0]] = insertedValue;
			// FIXME: should we handle chain-terminating undef base operand?
			currIVI = AsInsertValueInst(currIVI.GetOperand(0));
		}

		// Was that sufficient to deduce the full initializer for the aggregate?
		if (!KnowAllElts())
			return null;

		// Give up then.
		// We now want to find the source[s] of the aggregate elements we've found.
		// And with "source" we mean the original aggregate[s] from which
		// the inserted elements were extracted. This may require PHI translation.
		// If an aggregate element is defined in UseBB, we can't use it in PredBB.
		bool eltDefinedInUseBB = false;

		// Given the value Elt that was being inserted into element EltIdx of an
		// aggregate AggTy, see if Elt was originally defined by an
		// appropriate extractvalue (same element index, same aggregate type).
		// If found, return the source aggregate from which the extraction was.
		// If PredBB is provided, does PHI translation of an Elt first.
		AggregateDescription FindSourceAggregate(Instruction inserted, int eltIdx, BasicBlock useBB, BasicBlock predBB, out Value source)
		{
			source = null;
			var elt = inserted;
			// For now(?), only deal with, at most, a single level of PHI indirection.
			if ((useBB != null) && (predBB != null))
			{
				elt = elt.DoPHITranslation(useBB, predBB) as Instruction;
				if ((elt != null) && (elt.mParent == useBB))
					eltDefinedInUseBB = true;
			}

			// FIXME: deal with multiple levels of PHI indirection?
			// Did we find an extraction?
			let evi = AsExtractValueInst(elt);
			if (evi == null)
				return .NotFound;

			// Is the extraction from the same type into which the insertion was?
			// And the element index doesn't change between extraction and insertion?
			if ((evi.GetOperand(0).mType != aggTy) || (evi.mIndices.Count != 1) || (eltIdx != evi.mIndices[0]))
				return .FoundMismatch;
			source = evi.GetOperand(0);
			return .Found;
		}

		// Given elements AggElts that were constructing an aggregate OrigIVI,
		// see if we can find appropriate source aggregate for each of the elements,
		// and see it's the same aggregate for each element. If so, return it.
		AggregateDescription FindCommonSourceAggregate(BasicBlock useBB, BasicBlock predBB, out Value source)
		{
			source = null;
			for (int i < aggElts.Count)
			{
				// For this element, is there a plausible source aggregate?
				// FIXME: we could special-case undef element, IFF we know that in the
				//        source aggregate said element isn't poison.
				let found = FindSourceAggregate(aggElts[i], i, useBB, predBB, let candidate);
				if (found != .Found)
					return found;
				// Is this the same source aggregate we've found for other elements?
				if ((source != null) && (candidate != source))
					return .FoundMismatch;
				source = candidate;
			}
			return .Found;
		}

		// Can we find the source aggregate without looking at predecessors?
		switch (FindCommonSourceAggregate(null, null, let direct))
		{
		case .Found: return ReplaceInstUsesWith(origIVI, direct);
		// Conflicting source aggregates!
		case .FoundMismatch: return null;
		case .NotFound:
		}

		// Okay, apparently we need to look at predecessors.
		// We should be smart about picking the "use" basic block, which will be the
		// merge point for aggregate, where we'll insert the final PHI that will be
		// used instead of OrigIVI. Basic block of OrigIVI is *not* the right choice.
		// We should look in which blocks each of the AggElts is being defined,
		// they all should be defined in the same basic block.
		BasicBlock useBB = null;

		for (let i in aggElts)
		{
			let bb = i.mParent;
			// If it's the first instruction we've encountered, record the basic block.
			if (useBB == null)
			{
				useBB = bb;
				continue;
			}
			// Otherwise, this must be the same basic block we've seen previously.
			if (useBB != bb)
				return null;
		}

		// If *all* of the elements are basic-block-independent, meaning they are
		// either function arguments, or constant expressions, then if we didn't
		// handle them without predecessor-aware handling, we won't handle them now.
		if (useBB == null)
			return null;

		// If we didn't manage to find source aggregate without looking at
		// predecessors, and there are no predecessors to look at, then we're done.
		if (!useBB.HasPredecessors)
			return null;

		// Arbitrary predecessor count limit.
		int predCountLimit = 64;

		// Cache the (non-uniqified!) list of predecessors in a vector,
		// checking the limit at the same time for efficiency.
		// May have duplicates! FIXME: only count duplicates once?
		let preds = useBB.GetPredecessors(.. scope .());
		if (preds.Count > predCountLimit)
			return null;

		// For each predecessor, what is the source aggregate,
		// from which all the elements were originally extracted from?
		// Null where one has to be created. The order is that of the first appearance.
		let sourceAggregates = scope Dictionary<BasicBlock, Value>();
		let uniquePreds = scope List<BasicBlock>();
		bool foundSrcAgg = false;
		for (let pred in preds)
		{
			// Did we already evaluate this predecessor?
			if (!sourceAggregates.TryAdd(pred, null))
				continue;
			uniquePreds.Add(pred);

			// Let's hope that when coming from predecessor Pred, all elements of the
			// aggregate produced by OrigIVI must have been originally extracted from
			// the same aggregate. Is that so? Can we find said original aggregate?
			if (FindCommonSourceAggregate(useBB, pred, let source) == .Found)
			{
				foundSrcAgg = true;
				sourceAggregates[pred] = source;
			}
			else
			{
				// If UseBB is the single successor of Pred, we can add InsertValue to
				// Pred.
				let bi = AsBranchInst(pred.Terminator);
				if ((bi == null) || !bi.IsUnconditional)
					return null;
			}
		}

		if (!foundSrcAgg)
			return null;

		// Do some sanity check if we need to add insertvalue into predecessors.
		for (let pred in uniquePreds)
		{
			if (sourceAggregates[pred] != null)
				continue;

			// Element is defined in UseBB, so it can't be used in predecessors.
			if (eltDefinedInUseBB)
				return null;

			// Do this transformation cross loop boundary may cause dead loop. So we
			// should avoid this situation. But LoopInfo is not generally available, we
			// must be conservative here.
			// If OrigIVI is in UseBB and it's the only successor of PredBB, PredBB
			// can't be in inner loop.
			if (useBB != origIVI.mParent)
				return null;

			// Avoid constructing constant aggregate because constant value may expose
			// more optimizations.
			bool constAgg = true;
			for (let val in aggElts)
			{
				if (!(val.DoPHITranslation(useBB, pred) is Constant))
				{
					constAgg = false;
					break;
				}
			}
			if (constAgg)
				return null;
		}

		// For predecessors without appropriate source aggregate, create one in the
		// predecessor.
		for (let pred in uniquePreds)
		{
			if (sourceAggregates[pred] != null)
				continue;

			mBuilder.SetInsertPoint(pred.Terminator);
			Value v = PoisonValue.Get(aggTy);
			for (int i < aggElts.Count)
				v = mBuilder.CreateInsertValue(v, aggElts[i].DoPHITranslation(useBB, pred), i);
			sourceAggregates[pred] = v;
		}

		// All good! Now we just need to thread the source aggregates here.
		// Note that we have to insert the new PHI here, ourselves, because we can't
		// rely on InstCombinerImpl::run() inserting it into the right basic block.
		// Note that the same block can be a predecessor more than once,
		// and we need to preserve that invariant for the PHI node.
		let guard = scope InsertPointGuard(mBuilder);
		mBuilder.SetInsertPoint(useBB, useBB.FirstNonPHI, true);
		let phi = mBuilder.CreatePHI(aggTy, preds.Count, scope $"{origIVI.Name}.merged");
		for (let pred in preds)
			phi.AddIncoming(sourceAggregates[pred], pred);

		return ReplaceInstUsesWith(origIVI, phi);
	}

	/// Try to find redundant insertvalue instructions, like the following ones:
	///  %0 = insertvalue { i8, i32 } undef, i8 %x, 0
	///  %1 = insertvalue { i8, i32 } %0,    i8 %y, 0
	/// Here the second instruction inserts values at the same indices, as the
	/// first one, making the first one redundant.
	/// It should be transformed to:
	///  %0 = insertvalue { i8, i32 } undef, i8 %y, 0
	public Instruction VisitInsertValueInst(ValueIndexInst inst)
	{
		if (let v = InstructionSimplify.SimplifyInsertValueInst(inst.GetOperand(0), inst.GetOperand(1), inst.mIndices, mSQ.GetWithInstruction(inst)))
			return ReplaceInstUsesWith(inst, v);

		bool isRedundant = false;
		let firstIndices = inst.mIndices;

		// If there is a chain of insertvalue instructions (each of them except the
		// last one has only one use and it's another insertvalue insn from this
		// chain), check if any of the 'children' uses the same indices as the first
		// instruction. In this case, the first one is redundant.
		var v = inst;
		int depth = 0;
		while (v.HasOneUse && (depth < 10))
		{
			let u = v.UserBack;
			let userInsInst = AsInsertValueInst(u);
			if ((userInsInst == null) || (u.GetOperand(0) != v))
				break;
			if (((Span<uint32>)userInsInst.mIndices).SequenceEqual(firstIndices))
			{
				isRedundant = true;
				break;
			}
			v = userInsInst;
			depth++;
		}

		if (isRedundant)
			return ReplaceInstUsesWith(inst, inst.GetOperand(0));

		if (let newI = FoldAggregateConstructionIntoAggregateReuse(inst))
			return newI;

		return null;
	}

	public Instruction VisitInsertElementInst(Instruction ie)
	{
		let vecOp = ie.GetOperand(0);
		let scalarOp = ie.GetOperand(1);
		let idxOp = ie.GetOperand(2);

		if (let v = InstructionSimplify.SimplifyInsertElementInst(vecOp, scalarOp, idxOp, mSQ.GetWithInstruction(ie)))
			return ReplaceInstUsesWith(ie, v);

		// Canonicalize type of constant indices to i64 to simplify CSE
		if (let indexC = idxOp as ConstantInt)
		{
			if (let newIdx = GetPreferredVectorIndex(indexC))
				return ReplaceOperand(ie, 2, newIdx);

			Value baseVec = null;
			Value otherScalar = null;
			uint64 otherIndexVal = 0;
			if (Match(vecOp, m_OneUse(m_InsertElt(m_Value(ref baseVec), m_Value(ref otherScalar), m_ConstantInt(ref otherIndexVal)))) &&
				(!(otherScalar is Constant)) && (otherIndexVal > indexC.ZExtValue))
			{
				let newIns = mBuilder.CreateInsertElement(baseVec, scalarOp, idxOp);
				return Instruction.CreateInsertElement(newIns, otherScalar, mBuilder.GetInt64(otherIndexVal));
			}
		}

		// If the scalar is bitcast and inserted into undef, do the insert in the
		// source type followed by bitcast.
		// TODO: Generalize for insert into any constant, not just undef?
		Value scalarSrc = null;
		if (Match(vecOp, m_Undef()) && Match(scalarOp, m_OneUse(m_BitCast(m_Value(ref scalarSrc)))) &&
			(scalarSrc.mType.IsInteger || scalarSrc.mType.IsFloatingPoint))
		{
			// inselt undef, (bitcast ScalarSrc), IdxOp -->
			//   bitcast (inselt undef, ScalarSrc, IdxOp)
			let scalarTy = scalarSrc.mType;
			let vecTy = IRType.Vector(scalarTy, ie.mType.ElementCount);
			let newUndef = (vecOp is PoisonValue) ? PoisonValue.Get(vecTy) : UndefValue.Get(vecTy);
			let newInsElt = mBuilder.CreateInsertElement(newUndef, scalarSrc, idxOp);
			return Instruction.CreateCast(.BitCast, newInsElt, ie.mType);
		}

		// If the vector and scalar are both bitcast from the same element type, do
		// the insert in that source type followed by bitcast.
		Value vecSrc = null;
		if (Match(vecOp, m_BitCast(m_Value(ref vecSrc))) && Match(scalarOp, m_BitCast(m_Value(ref scalarSrc))) &&
			(vecOp.HasOneUse || scalarOp.HasOneUse) && vecSrc.mType.IsVector && !scalarSrc.mType.IsVector &&
			(vecSrc.mType.ElementType == scalarSrc.mType))
		{
			// inselt (bitcast VecSrc), (bitcast ScalarSrc), IdxOp -->
			//   bitcast (inselt VecSrc, ScalarSrc, IdxOp)
			let newInsElt = mBuilder.CreateInsertElement(vecSrc, scalarSrc, idxOp);
			return Instruction.CreateCast(.BitCast, newInsElt, ie.mType);
		}

		// If the inserted element was extracted from some other fixed-length vector
		// and both indexes are valid constants, try to turn this into a shuffle.
		// Can not handle scalable vector type, the number of elements needed to
		// create shuffle mask is not a compile-time constant.
		uint64 insertedIdx = 0;
		uint64 extractedIdx = 0;
		Value extVecOp = null;
		if (ie.mType.IsFixedVector && Match(idxOp, m_ConstantInt(ref insertedIdx)) &&
			Match(scalarOp, m_ExtractElt(m_Value(ref extVecOp), m_ConstantInt(ref extractedIdx))) && extVecOp.mType.IsFixedVector &&
			(extractedIdx < ((uint64)((int)extVecOp.mType.NumElements))))
		{
			// TODO: Looking at the user(s) to determine if this insert is a
			// fold-to-shuffle opportunity does not match the usual instcombine
			// constraints. We should decide if the transform is worthy based only
			// on this instruction and its operands, but that may not work currently.
			//
			// Here, we are trying to avoid creating shuffles before reaching
			// the end of a chain of extract-insert pairs. This is complicated because
			// we do not generally form arbitrary shuffle masks in instcombine
			// (because those may codegen poorly), but collectShuffleElements() does
			// exactly that.
			//
			// The rules for determining what is an acceptable target-independent
			// shuffle mask are fuzzy because they evolve based on the backend's
			// capabilities and real-world impact.
			bool IsShuffleRootCandidate(Instruction insert)
			{
				if (!insert.HasOneUse)
					return true;
				let insertUser = AsInsertElementInst(insert.UserBack);
				if (insertUser == null)
					return true;
				return false;
			}

			// Try to form a shuffle from a chain of extract-insert ops.
			if (IsShuffleRootCandidate(ie))
			{
				bool rerun = true;
				while (rerun)
				{
					rerun = false;

					let mask = scope List<int32>();
					var lr = CollectShuffleElements(ie, mask, null, this, ref rerun);

					// The proposed shuffle may be trivial, in which case we shouldn't
					// perform the combine.
					if ((lr.0 != ie) && (lr.1 != ie))
					{
						// We now have a shuffle of LHS, RHS, Mask.
						if (lr.1 == null)
							lr.1 = PoisonValue.Get(lr.0.mType);
						return ShuffleVectorInst.Create(lr.0, lr.1, mask);
					}
				}
			}
		}

		if (let vecTy = vecOp.mType.AsFixedVector)
		{
			int vWidth = (int)vecTy.NumElements;
			var poisonElts = APInt(vWidth, 0);
			let allOnesEltMask = APInt.AllOnes(vWidth);
			if (let v = SimplifyDemandedVectorElts(ie, allOnesEltMask, ref poisonElts))
			{
				if (v != ie)
					return ReplaceInstUsesWith(ie, v);
				return ie;
			}
		}

		if (let shuf = FoldConstantInsEltIntoShuffle(ie))
			return shuf;

		if (let newInsElt = HoistInsEltConst(ie, mBuilder))
			return newInsElt;

		if (let broadcast = FoldInsSequenceIntoSplat(ie))
			return broadcast;

		if (let splat = FoldInsEltIntoSplat(ie))
			return splat;

		if (let identityShuf = FoldInsEltIntoIdentityShuffle(ie))
			return identityShuf;

		if (let ext = NarrowInsElt(ie, mBuilder))
			return ext;

		if (let ext = FoldTruncInsEltPair(ie, mLayout.mBigEndian, mBuilder))
			return ext;

		return null;
	}

	/// Try to fold shuffles that are the equivalent of a vector select.
	public Instruction FoldSelectShuffle(ShuffleVectorInst shuf)
	{
		if (!shuf.IsSelect)
			return null;

		// Canonicalize to choose from operand 0 first unless operand 1 is undefined.
		// Commuting undef to operand 0 conflicts with another canonicalization.
		int numElts = (int)shuf.mType.NumElements;
		if (!Match(shuf.GetOperand(1), m_Undef()) && (shuf.mMask[0] >= ((int)numElts)))
		{
			// TODO: Can we assert that both operands of a shuffle-select are not undef
			// (otherwise, it would have been folded by instsimplify?
			shuf.Commute();
			return shuf;
		}

		if (let inst = FoldSelectShuffleOfSelectShuffle(shuf))
			return inst;

		if (let inst = FoldSelectShuffleWith1Binop(shuf, SimplifyQuery.GetWithInstruction(shuf)))
			return inst;

		Instruction b0 = null;
		Instruction b1 = null;
		if (!Match(shuf.GetOperand(0), m_BinOp(ref b0)) || !Match(shuf.GetOperand(1), m_BinOp(ref b1)))
			return null;

		// If one operand is "0 - X", allow that to be viewed as "X * -1"
		// (ConstantsAreOp1) by getAlternateBinop below. If the neg is not paired
		// with a multiply, we will exit because C0/C1 will not be set.
		Value x = null;
		Value y = null;
		Constant c0 = null;
		Constant c1 = null;
		bool constantsAreOp1 = false;
		if (Match(b0, m_BinOp(m_Constant(ref c0), m_Value(ref x))) && Match(b1, m_BinOp(m_Constant(ref c1), m_Value(ref y))))
			constantsAreOp1 = false;
		else if (Match(b0, m_CombineOr(m_BinOp(m_Value(ref x), m_Constant(ref c0)), m_Neg(m_Value(ref x)))) &&
			Match(b1, m_CombineOr(m_BinOp(m_Value(ref y), m_Constant(ref c1)), m_Neg(m_Value(ref y)))))
			constantsAreOp1 = true;
		else
			return null;

		// We need matching binops to fold the lanes together.
		Opcode opc0 = b0.mOpcode;
		Opcode opc1 = b1.mOpcode;
		bool dropNSW = false;
		if (constantsAreOp1 && (opc0 != opc1))
		{
			// TODO: We drop "nsw" if shift is converted into multiply because it may
			// not be correct when the shift amount is BitWidth - 1. We could examine
			// each vector element to determine if it is safe to keep that flag.
			if ((opc0 == .Shl) || (opc1 == .Shl))
				dropNSW = true;
			{
				let altB0 = GetAlternateBinop(b0, mLayout);
				if ((int)altB0.mOpcode != 0)
				{
					opc0 = altB0.mOpcode;
					c0 = (Constant)altB0.mOp1;
				}
				else
				{
					let altB1 = GetAlternateBinop(b1, mLayout);
					if ((int)altB1.mOpcode != 0)
					{
						opc1 = altB1.mOpcode;
						c1 = (Constant)altB1.mOp1;
					}
				}
			}
		}

		if ((opc0 != opc1) || (c0 == null) || (c1 == null))
			return null;

		// The opcodes must be the same. Use a new name to make that clear.
		Opcode bOpc = opc0;

		// Select the constant elements needed for the single binop.
		var mask = shuf.mMask;
		var newC = ConstantExpr.ShuffleVector(c0, c1, mask);

		// We are moving a binop after a shuffle. When a shuffle has an undefined
		// mask element, the result is undefined, but it is not poison or undefined
		// behavior. That is not necessarily true for div/rem/shift.
		bool mightCreatePoisonOrUB = IsContained(mask, ShuffleVectorInst.cPoison) && (bOpc.IsIntDivRem || bOpc.IsShift);
		if (mightCreatePoisonOrUB)
			newC = GetSafeVectorConstantForBinop(bOpc, newC, constantsAreOp1);

		Value v = null;
		if (x == y)
		{
			// Remove a binop and the shuffle by rearranging the constant:
			// shuffle (op V, C0), (op V, C1), M --> op V, C'
			// shuffle (op C0, V), (op C1, V), M --> op C', V
			v = x;
		}
		else
		{
			// If there are 2 different variable operands, we must create a new shuffle
			// (select) first, so check uses to ensure that we don't end up with more
			// instructions than we started with.
			if (!b0.HasOneUse && !b1.HasOneUse)
				return null;

			// If we use the original shuffle mask and op1 is *variable*, we would be
			// putting an undef into operand 1 of div/rem/shift. This is either UB or
			// poison. We do not have to guard against UB when *constants* are op1
			// because safe constants guarantee that we do not overflow sdiv/srem (and
			// there's no danger for other opcodes).
			// TODO: To allow this case, create a new shuffle mask with no undefs.
			if (mightCreatePoisonOrUB && !constantsAreOp1)
				return null;

			// Note: In general, we do not create new shuffles in InstCombine because we
			// do not know if a target can lower an arbitrary shuffle optimally. In this
			// case, the shuffle uses the existing mask, so there is no additional risk.
			// Select the variable vectors first, then perform the binop:
			// shuffle (op X, C0), (op Y, C1), M --> op (shuffle X, Y, M), C'
			// shuffle (op C0, X), (op C1, Y), M --> op C', (shuffle X, Y, M)
			v = mBuilder.CreateShuffleVector(x, y, mask);
		}

		let newBO = constantsAreOp1 ? mBuilder.CreateBinOp(bOpc, v, newC) : mBuilder.CreateBinOp(bOpc, newC, v);

		// Flags are intersected from the 2 source binops. But there are 2 exceptions:
		// 1. If we changed an opcode, poison conditions might have changed.
		// 2. If the shuffle had undef mask elements, the new binop might have undefs
		//    where the original code did not. But if we already made a safe constant,
		//    then there's no danger.
		if (let newI = newBO as Instruction)
		{
			newI.CopyIRFlags(b0);
			newI.AndIRFlags(b1);
			if (dropNSW)
				newI.SetHasNoSignedWrap(false);
			if (IsContained(mask, ShuffleVectorInst.cPoison) && !mightCreatePoisonOrUB)
				newI.DropPoisonGeneratingFlags();
		}
		return ReplaceInstUsesWith(shuf, newBO);
	}

	// Splatting the first element of the result of a BinOp, where any of the
	// BinOp's operands are the result of a first element splat can be simplified to
	// splatting the first element of the result of the BinOp
	public Instruction SimplifyBinOpSplats(ShuffleVectorInst svi)
	{
		if (!Match(svi.GetOperand(1), m_Poison()) || !Match(svi.mMask, m_ZeroMask()) || (!svi.GetOperand(0).HasOneUse))
			return null;

		let op0 = svi.GetOperand(0);
		Value x = null;
		Value y = null;
		if ((!Match(op0, m_BinOp(m_Shuffle(m_Value(ref x), m_Poison(), m_ZeroMask()), m_Value(ref y)))) &&
			(!Match(op0, m_BinOp(m_Value(ref x), m_Shuffle(m_Value(ref y), m_Poison(), m_ZeroMask())))))
			return null;
		if (x.mType != y.mType)
			return null;

		let binOp = (Instruction)op0;
		if (!IsSafeToSpeculativelyExecuteWithVariableReplaced(binOp))
			return null;

		let newBO = mBuilder.CreateBinOp(binOp.mOpcode, x, y);
		if (let newBOI = newBO as Instruction)
			newBOI.CopyIRFlags(binOp);

		return ShuffleVectorInst.Create(newBO, svi.mMask);
	}

	public Instruction VisitShuffleVectorInst(ShuffleVectorInst svi)
	{
		let lhs = svi.GetOperand(0);
		let rhs = svi.GetOperand(1);
		let shufQuery = mSQ.GetWithInstruction(svi);
		if (let v = InstructionSimplify.SimplifyShuffleVectorInst(lhs, rhs, svi.mMask, svi.mType, shufQuery))
			return ReplaceInstUsesWith(svi, v);

		if (let inst = SimplifyBinOpSplats(svi))
			return inst;

		// Canonicalize splat shuffle to use poison RHS. Handle this explicitly in
		// order to support scalable vectors.
		if (Match(svi.mMask, m_ZeroMask()) && (!(rhs is PoisonValue)))
			return ReplaceOperand(svi, 1, PoisonValue.Get(rhs.mType));

		if (lhs.mType.IsScalableVector)
			return null;

		int vWidth = (int)svi.mType.NumElements;
		int lhsWidth = (int)lhs.mType.NumElements;

		// shuffle (bitcast X), (bitcast Y), Mask --> bitcast (shuffle X, Y, Mask)
		//
		// if X and Y are of the same (vector) type, and the element size is not
		// changed by the bitcasts, we can distribute the bitcasts through the
		// shuffle, hopefully reducing the number of instructions. We make sure that
		// at least one bitcast only has one use, so we don't *increase* the number of
		// instructions here.
		Value x = null;
		Value y = null;
		if (Match(lhs, m_BitCast(m_Value(ref x))) && Match(rhs, m_BitCast(m_Value(ref y))) && x.mType.IsVector && (x.mType == y.mType) &&
			(x.mType.ScalarSizeInBits == svi.mType.ScalarSizeInBits) && (lhs.HasOneUse || rhs.HasOneUse))
		{
			let v = mBuilder.CreateShuffleVector(x, y, svi.mMask, scope $"{svi.Name}.uncasted");
			return Instruction.CreateCast(.BitCast, v, svi.mType);
		}

		let mask = svi.mMask;

		// Peek through a bitcasted shuffle operand by scaling the mask. If the
		// simulated shuffle can simplify, then this shuffle is unnecessary:
		// shuf (bitcast X), undef, Mask --> bitcast X'
		// TODO: This could be extended to allow length-changing shuffles.
		//       The transform might also be obsoleted if we allowed canonicalization
		//       of bitcasted shuffles.
		if (Match(lhs, m_BitCast(m_Value(ref x))) && Match(rhs, m_Undef()) && x.mType.IsVector && (vWidth == lhsWidth))
		{
			// Try to create a scaled mask constant.
			let xType = x.mType;
			int xNumElts = (int)xType.NumElements;
			let scaledMask = scope List<int32>();
			if (ScaleShuffleMaskElts(xNumElts, mask, scaledMask))
			{
				// If the shuffled source vector simplifies, cast that value to this
				// shuffle's type.
				if (let v = InstructionSimplify.SimplifyShuffleVectorInst(x, UndefValue.Get(xType), scaledMask, xType, shufQuery))
					return Instruction.CreateCast(.BitCast, v, svi.mType);
			}
		}

		// shuffle x, x, mask --> shuffle x, undef, mask'
		if (lhs == rhs)
		{
			let unaryMask = scope List<int32>();
			for (let elt in mask)
				unaryMask.Add((elt >= lhsWidth) ? (int32)(elt - lhsWidth) : elt);
			return ShuffleVectorInst.Create(lhs, unaryMask);
		}

		// shuffle undef, x, mask --> shuffle x, undef, mask'
		if (Match(lhs, m_Undef()))
		{
			svi.Commute();
			return svi;
		}

		if (let inst = CanonicalizeInsertSplat(svi, mBuilder))
			return inst;

		if (let inst = FoldSelectShuffle(svi))
			return inst;

		if (let inst = FoldTruncShuffle(svi, mLayout.mBigEndian))
			return inst;

		if (let inst = NarrowVectorSelect(svi, mBuilder))
			return inst;

		if (let inst = FoldShuffleOfUnaryOps(svi, mBuilder))
			return inst;

		if (let inst = FoldCastShuffle(svi, mBuilder))
			return inst;

		var poisonElts = APInt(vWidth, 0);
		let allOnesEltMask = APInt.AllOnes(vWidth);
		if (let v = SimplifyDemandedVectorElts(svi, allOnesEltMask, ref poisonElts))
		{
			if (v != svi)
				return ReplaceInstUsesWith(svi, v);
			return svi;
		}

		if (let inst = FoldIdentityExtractShuffle(svi))
			return inst;

		// These transforms have the potential to lose undef knowledge, so they are
		// intentionally placed after SimplifyDemandedVectorElts().
		if (let inst = FoldShuffleWithInsert(svi, this))
			return inst;
		if (let inst = FoldIdentityPaddedShuffles(svi))
			return inst;

		if (Match(rhs, m_Constant()))
		{
			if (let si = AsSelectInst(lhs))
			{
				// We cannot do this fold for elementwise select since ShuffleVector is
				// not elementwise.
				if (si.GetOperand(0).mType.IsInteger && ((rhs is PoisonValue) || IsGuaranteedNotToBePoison(si.GetOperand(0))))
				{
					if (let inst = FoldOpIntoSelect(svi, si))
						return inst;
				}
			}
			if (let pn = lhs as PHINode)
			{
				if (let inst = FoldOpIntoPhi(svi, pn, true))
					return inst;
			}
		}

		if (Match(rhs, m_Poison()) && CanEvaluateShuffled(lhs, mask))
		{
			let v = EvaluateInDifferentElementOrder(lhs, mask, mBuilder);
			return ReplaceInstUsesWith(svi, v);
		}

		// SROA generates shuffle+bitcast when the extracted sub-vector is bitcast to
		// a non-vector type. We can instead bitcast the original vector followed by
		// an extract of the desired element:
		//
		//   %sroa = shufflevector <16 x i8> %in, <16 x i8> undef,
		//                         <4 x i32> <i32 0, i32 1, i32 2, i32 3>
		//   %1 = bitcast <4 x i8> %sroa to i32
		// Becomes:
		//   %bc = bitcast <16 x i8> %in to <4 x i32>
		//   %ext = extractelement <4 x i32> %bc, i32 0
		//
		// If the shuffle is extracting a contiguous range of values from the input
		// vector then each use which is a bitcast of the extracted size can be
		// replaced. This will work if the vector types are compatible, and the begin
		// index is aligned to a value in the casted vector type. If the begin index
		// isn't aligned then we can shuffle the original vector (keeping the same
		// vector type) before extracting.
		//
		// This code will bail out if the target type is fundamentally incompatible
		// with vectors of the source type.
		//
		// Example of <16 x i8>, target type i32:
		// Index range [4,8):         v-----------v Will work.
		//                +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
		//     <16 x i8>: |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
		//     <4 x i32>: |           |           |           |           |
		//                +-----------+-----------+-----------+-----------+
		// Index range [6,10):              ^-----------^ Needs an extra shuffle.
		// Target type i40:           ^--------------^ Won't work, bail.
		bool madeChange = false;
		if (IsShuffleExtractingFromLHS(svi, mask))
		{
			var v = lhs;
			int maskElems = mask.Length;
			let srcTy = v.mType;
			int vecBitWidth = (int)mLayout.TypeSizeInBits(srcTy);
			int srcElemBitWidth = (int)mLayout.TypeSizeInBits(srcTy.ElementType);
			int srcNumElems = (int)srcTy.NumElements;
			let bCs = scope List<Instruction>();
			let newBCs = scope Dictionary<IRType, Value>();
			for (let u in svi.Users)
			{
				if (let bc = AsBitCastInst(u))
				{
					// Only visit bitcasts that weren't previously handled.
					if (!bc.HasUses)
						continue;
					// Prefer to combine bitcasts of bitcasts before attempting this fold.
					if (bc.HasOneUse)
					{
						let bc2 = AsBitCastInst(bc.UserBack);
						if ((bc2 != null) && IsEliminableCastPair(bc, bc2).HasValue)
							continue;
					}
					bCs.Add(bc);
				}
			}
			for (let bc in bCs)
			{
				int begIdx = mask.Front;
				let tgtTy = bc.mType;
				int tgtElemBitWidth = (int)mLayout.TypeSizeInBits(tgtTy);
				if (tgtElemBitWidth == 0)
					continue;
				int tgtNumElems = vecBitWidth / tgtElemBitWidth;
				bool vecBitWidthsEqual = vecBitWidth == (tgtNumElems * tgtElemBitWidth);
				bool begIsAligned = 0 == ((srcElemBitWidth * begIdx) % tgtElemBitWidth);
				if (!vecBitWidthsEqual)
					continue;
				if (!tgtTy.IsValidVectorElement)
					continue;
				let castSrcTy = tgtTy.mContext.GetVector(tgtTy, (uint64)(tgtNumElems));
				if (!begIsAligned)
				{
					// Shuffle the input so [0,NumElements) contains the output, and
					// [NumElems,SrcNumElems) is undef.
					let shuffleMask = scope List<int32>()..AddRepeated(srcNumElems, -1);
					for (int i = 0, int end = maskElems, int idx = begIdx; i != end; ++idx , ++i)
						shuffleMask[i] = (int32)idx;
					v = mBuilder.CreateShuffleVector(v, shuffleMask, scope $"{svi.Name}.extract");
					begIdx = 0;
				}
				int srcElemsPerTgtElem = tgtElemBitWidth / srcElemBitWidth;
				begIdx /= srcElemsPerTgtElem;
				if (!newBCs.TryGetValue(castSrcTy, var newBC))
				{
					newBC = mBuilder.CreateBitCast(v, castSrcTy, scope $"{svi.Name}.bc");
					newBCs[castSrcTy] = newBC;
				}
				let ext = mBuilder.CreateExtractElement(newBC, (uint64)begIdx, scope $"{svi.Name}.extract");
				// The shufflevector isn't being replaced: the bitcast that used it
				// is. InstCombine will visit the newly-created instructions.
				ReplaceInstUsesWith(bc, ext);
				madeChange = true;
			}
		}

		// If the LHS is a shufflevector itself, see if we can combine it with this
		// one without producing an unusual shuffle.
		// Cases that might be simplified:
		// 1.
		// x1=shuffle(v1,v2,mask1)
		//  x=shuffle(x1,undef,mask)
		//        ==>
		//  x=shuffle(v1,undef,newMask)
		// newMask[i] = (mask[i] < x1.size()) ? mask1[mask[i]] : -1
		// 2.
		// x1=shuffle(v1,undef,mask1)
		//  x=shuffle(x1,x2,mask)
		// where v1.size() == mask1.size()
		//        ==>
		//  x=shuffle(v1,x2,newMask)
		// newMask[i] = (mask[i] < x1.size()) ? mask1[mask[i]] : mask[i]
		// 3.
		// x2=shuffle(v2,undef,mask2)
		//  x=shuffle(x1,x2,mask)
		// where v2.size() == mask2.size()
		//        ==>
		//  x=shuffle(x1,v2,newMask)
		// newMask[i] = (mask[i] < x1.size())
		//              ? mask[i] : mask2[mask[i]-x1.size()]+x1.size()
		// 4.
		// x1=shuffle(v1,undef,mask1)
		// x2=shuffle(v2,undef,mask2)
		//  x=shuffle(x1,x2,mask)
		// where v1.size() == v2.size()
		//        ==>
		//  x=shuffle(v1,v2,newMask)
		// newMask[i] = (mask[i] < x1.size())
		//              ? mask1[mask[i]] : mask2[mask[i]-x1.size()]+v1.size()
		//
		// Here we are really conservative:
		// we are absolutely afraid of producing a shuffle mask not in the input
		// program, because the code gen may not be smart enough to turn a merged
		// shuffle into two specific shuffles: it may produce worse code.  As such,
		// we only merge two shuffles if the result is either a splat or one of the
		// input shuffle masks.  In this case, merging the shuffles just removes
		// one instruction, which we know is safe.  This is good for things like
		// turning: (splat(splat)) -> splat, or
		// merge(V[0..n], V[n+1..2n]) -> V[0..2n]
		var lhsShuffle = lhs as ShuffleVectorInst;
		var rhsShuffle = rhs as ShuffleVectorInst;
		if (lhsShuffle != null)
		{
			if (!Match(lhsShuffle.GetOperand(1), m_Poison()) && !Match(rhs, m_Poison()))
				lhsShuffle = null;
		}
		if (rhsShuffle != null)
		{
			if (!Match(rhsShuffle.GetOperand(1), m_Poison()))
				rhsShuffle = null;
		}
		if ((lhsShuffle == null) && (rhsShuffle == null))
			return madeChange ? svi : null;

		Value lhsOp0 = null;
		Value lhsOp1 = null;
		Value rhsOp0 = null;
		int lhsOp0Width = 0;
		int rhsOp0Width = 0;
		if (lhsShuffle != null)
		{
			lhsOp0 = lhsShuffle.GetOperand(0);
			lhsOp1 = lhsShuffle.GetOperand(1);
			lhsOp0Width = (int)lhsOp0.mType.NumElements;
		}
		if (rhsShuffle != null)
		{
			rhsOp0 = rhsShuffle.GetOperand(0);
			rhsOp0Width = (int)rhsOp0.mType.NumElements;
		}
		var newLHS = lhs;
		var newRHS = rhs;
		if (lhsShuffle != null)
		{
			// case 1
			if (Match(rhs, m_Poison()))
			{
				newLHS = lhsOp0;
				newRHS = lhsOp1;
			}
			else if (lhsOp0Width == lhsWidth)
			{
				// case 2 or 4
				newLHS = lhsOp0;
			}
		}
		// case 3 or 4
		if ((rhsShuffle != null) && (rhsOp0Width == lhsWidth))
			newRHS = rhsOp0;
		// case 4
		if (lhsOp0 == rhsOp0)
		{
			newLHS = lhsOp0;
			newRHS = null;
		}

		if ((newLHS == lhs) && (newRHS == rhs))
			return madeChange ? svi : null;

		Span<int32> lhsMask = default;
		Span<int32> rhsMask = default;
		if (newLHS != lhs)
			lhsMask = lhsShuffle.mMask;
		if ((rhsShuffle != null) && (newRHS != rhs))
			rhsMask = rhsShuffle.mMask;

		int newLHSWidth = (newLHS != lhs) ? lhsOp0Width : lhsWidth;
		let newMask = scope List<int32>();
		bool isSplat = true;
		int splatElt = -1;
		// Create a new mask for the new ShuffleVectorInst so that the new
		// ShuffleVectorInst is equivalent to the original one.
		for (int i2 = 0; i2 < vWidth; i2++)
		{
			int eltMask = 0;
			if (mask[i2] < 0)
			{
				// This element is a poison value.
				eltMask = -1;
			}
			else if (mask[i2] < ((int)lhsWidth))
			{
				// This element is from left hand side vector operand.
				//
				// If LHS is going to be replaced (case 1, 2, or 4), calculate the
				// new mask value for the element.
				if (newLHS != lhs)
				{
					eltMask = lhsMask[mask[i2]];
					// If the value selected is an poison value, explicitly specify it
					// with a -1 mask value.
					if ((eltMask >= ((int)lhsOp0Width)) && (lhsOp1 is PoisonValue))
						eltMask = -1;
				}
				else
					eltMask = mask[i2];
			}
			else
			{
				// This element is from right hand side vector operand
				//
				// If the value selected is a poison value, explicitly specify it
				// with a -1 mask value. (case 1)
				if (Match(rhs, m_Poison()))
					eltMask = -1;
				else if (newRHS != rhs)
				{
					// If RHS is going to be replaced (case 3 or 4), calculate the
					// new mask value for the element.
					eltMask = rhsMask[mask[i2] - lhsWidth];
					// If the value selected is an poison value, explicitly specify it
					// with a -1 mask value.
					if (eltMask >= ((int)rhsOp0Width))
						eltMask = -1;
				}
				else
					eltMask = mask[i2] - lhsWidth;

				// If LHS's width is changed, shift the mask value accordingly.
				// If newRHS == nullptr, i.e. LHSOp0 == RHSOp0, we want to remap any
				// references from RHSOp0 to LHSOp0, so we don't need to shift the mask.
				// If newRHS == newLHS, we want to remap any references from newRHS to
				// newLHS so that we can properly identify splats that may occur due to
				// obfuscation across the two vectors.
				if ((eltMask >= 0) && (newRHS != null) && (newLHS != newRHS))
					eltMask += newLHSWidth;
			}

			// Check if this could still be a splat.
			if (eltMask >= 0)
			{
				if ((splatElt >= 0) && (splatElt != eltMask))
					isSplat = false;
				splatElt = eltMask;
			}

			newMask.Add((int32)eltMask);
		}

		// If the result mask is equal to one of the original shuffle masks,
		// or is a splat, do the replacement.
		if (isSplat || ((Span<int32>)newMask).SequenceEqual(lhsMask) || ((Span<int32>)newMask).SequenceEqual(rhsMask) || ((Span<int32>)newMask).SequenceEqual(mask))
		{
			if (newRHS == null)
				newRHS = PoisonValue.Get(newLHS.mType);
			return ShuffleVectorInst.Create(newLHS, newRHS, newMask);
		}

		return madeChange ? svi : null;
	}
}
