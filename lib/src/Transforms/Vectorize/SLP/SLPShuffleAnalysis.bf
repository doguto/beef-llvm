// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BaseShuffleAnalysis
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	/// Checks if the mask is an identity mask. If strict, the mask size has to match the vector size.
	static bool IsIdentityMask(Span<int32> mask, IRType vectorType, bool isStrict)
	{
		let limit = mask.Length, vf = (int)vectorType.NumElements;
		if ((vf == limit) && ShuffleVectorInst.IsIdentityMask(mask, limit))
			return true;
		if (isStrict)
			return false;
		// Consider extract subvector starting from index 0.
		int index = -1;
		if (ShuffleVectorInst.IsExtractSubvectorMask(mask, vf, ref index) && (index == 0))
			return true;
		// All VF-size submasks are identity (e.g. <poison,poison,poison,poison,0,1,2,poison,poison,1,2,3> etc. for VF 4).
		if (limit % vf != 0)
			return false;
		for (int i < limit / vf)
		{
			let slice = mask.Slice(i * vf, vf);
			if (!IsAllPoison(slice) && !ShuffleVectorInst.IsIdentityMask(slice, vf))
				return false;
		}
		return true;
	}

	/// Tries to combine 2 different masks into single one. The mask may change the size of the vector, the local VF is the original size of the
	/// shuffled vector.
	static void CombineMasks(int localVF, List<int32> mask, Span<int32> extMask)
	{
		let vf = mask.Count;
		let result = scope List<int32>();
		for (let element in extMask)
		{
			let index = (element == cPoison) ? cPoison : mask[element % vf];
			result.Add((index == cPoison) ? cPoison : index % (int32)localVF);
		}
		Assign(mask, result);
	}

	static int ElementsOf(Value vector, int other) => vector.mType.IsFixedVector ? (int)vector.mType.NumElements : other;

	/// The elements of the operand of the shuffle that the mask has are poison.
	static bool IsPoisonOperand(ShuffleVectorInst shuffle, int operand, int vf, Span<int32> mask)
	{
		let useMask = scope BitVector();
		BuildUseMask(vf, mask, (operand == 0) ? .FirstArg : .SecondArg, useMask);
		return IsUndefVector(shuffle.GetOperand(operand), useMask, true);
	}

	/// The mask for the operands of the shuffle, given one for its result.
	static void LookThrough(ShuffleVectorInst shuffle, Span<int32> mask, List<int32> result)
	{
		result.Clear();
		for (let element in mask)
			result.Add(((element == cPoison) || (element >= shuffle.mMask.Count)) ? cPoison : shuffle.mMask[element]);
	}

	/// Looks through shuffles trying to reduce final number of shuffles in the code. The function looks through the previously emitted shuffle
	/// instructions and properly mark indices in mask as undef.
	/// For example, given the code
	///     %s1 = shufflevector <2 x ty> %0, poison, <1, 0>
	///     %s2 = shufflevector <2 x ty> %1, poison, <1, 0>
	/// and if need to emit shuffle of %s1 and %s2 with mask <1, 0, 3, 2>, it will look through %s1 and %s2 and select vectors %0 and %1 with mask
	/// <0, 1, 2, 3> for the shuffle.
	/// If 2 operands are of different size, the smallest one will be resized and the mask recalculated properly. So, it tries to transform
	/// permutations to simple vector merge, if possible.
	/// singlePermute: the shuffle operation is originally a single-value-permutation. In this case the look-through-shuffles procedure may look
	/// for resizing shuffles as the best candidates.
	/// Returns true if the shuffle results in the non-resizing identity shuffle (and thus can be ignored).
	static bool PeekThroughShuffles(ref Value vector, List<int32> mask, bool singlePermute)
	{
		Value op = vector;
		ShuffleVectorInst identityOp = null;
		let identityMask = scope List<int32>();
		while (true)
		{
			let shuffle = op as ShuffleVectorInst;
			if (shuffle == null)
				break;
			let type = shuffle.mType;
			// Exit if not a fixed vector type or changing size shuffle.
			if (!type.IsFixedVector)
				break;
			// Remember the identity or broadcast mask, if it is not a resizing shuffle. If no better candidates are found, this op and mask will be
			// used in the final shuffle.
			if (IsIdentityMask(mask, type, false) && ((identityOp == null) || !singlePermute ||
				(IsIdentityMask(mask, type, true) && !ShuffleVectorInst.IsZeroEltSplatMask(identityMask, identityMask.Count))))
			{
				identityOp = shuffle;
				// Store current mask so later we did not lose this info if this is selected as the best candidate for the permutation.
				Assign(identityMask, mask);
			}
			// Zero splat can be used as identity too, since it might be used with mask <0, 1, 2, ...>, i.e. identity mask without extra
			// reshuffling. E.g. if need to shuffle the vector with the mask <3, 1, 2, 0>, which is expensive, the analysis founds out, that the
			// source vector is just a broadcast, this original mask can be transformed to identity mask <0, 1, 2, 3>.
			if (shuffle.IsZeroEltSplat)
			{
				identityOp = shuffle;
				Assign(identityMask, mask);
			}
			let localVF = ElementsOf(shuffle.GetOperand(0), mask.Count);
			let extMask = scope List<int32>();
			LookThrough(shuffle, mask, extMask);
			let isOp1Undef = IsPoisonOperand(shuffle, 0, localVF, extMask);
			let isOp2Undef = IsPoisonOperand(shuffle, 1, localVF, extMask);
			if (!isOp1Undef && !isOp2Undef)
			{
				// Update mask and mark undef elems.
				for (var element in ref mask)
				{
					if ((element != cPoison) && (shuffle.mMask[element % shuffle.mMask.Count] == cPoison))
						element = cPoison;
				}
				break;
			}
			let shuffleMask = scope List<int32>();
			Assign(shuffleMask, shuffle.mMask);
			CombineMasks(localVF, shuffleMask, mask);
			Assign(mask, shuffleMask);
			op = shuffle.GetOperand(isOp2Undef ? 0 : 1);
		}
		if (!op.mType.IsFixedVector || !IsIdentityMask(mask, op.mType, singlePermute) || ShuffleVectorInst.IsZeroEltSplatMask(mask, mask.Count))
		{
			if (identityOp == null)
			{
				vector = op;
				return false;
			}
			vector = identityOp;
			// Clear known poison elements.
			for (int i < mask.Count)
			{
				if (mask[i] == cPoison)
					identityMask[i] = cPoison;
			}
			Assign(mask, identityMask);
			if (!singlePermute)
				return false;
			if (IsIdentityMask(mask, vector.mType, true))
				return true;
			if ((mask.Count != identityOp.mMask.Count) || !identityOp.IsZeroEltSplat || !ShuffleVectorInst.IsZeroEltSplatMask(mask, mask.Count))
				return false;
			for (int i < mask.Count)
			{
				if ((mask[i] != cPoison) && (identityOp.mMask[i] != 0))
					return false;
			}
			return true;
		}
		vector = op;
		return true;
	}

	/// Transforms mask per given mask to make proper set after shuffle emission.
	static void TransformMaskAfterShuffle(List<int32> commonMask, Span<int32> mask)
	{
		for (int i < commonMask.Count)
		{
			if (mask[i] != cPoison)
				commonMask[i] = (.)i;
		}
	}

	/// The base class for shuffle instruction emission and shuffle cost estimation: T is the value or the cost.
	abstract class BaseShuffleAnalysis<T>
	{
		protected BoUpSLP mR;
		protected IRType mScalarType;
		protected List<int32> mCommonMask = new .() ~ delete _;

		protected this(BoUpSLP r, IRType scalarType)
		{
			mR = r;
			mScalarType = scalarType;
		}

		/// The vector is expected to be a vectorized value. When REVEC is disabled, there is no difference between VF and the number of its elements.
		/// When REVEC is enabled, VF is that divided by the number of elements of the scalar type, e.g., if the scalar type is <4 x Ty> and the
		/// vector is <8 x Ty>, 2 is returned instead of 8.
		protected int GetVF(Value vector) => (int)vector.mType.NumElements / GetNumElements(mScalarType);

		// What createShuffle of upstream takes a builder for
		protected abstract T BuildShuffle(Value v1, Value v2, Span<int32> mask);
		protected abstract T BuildShuffle(Value v1, Span<int32> mask);
		protected abstract T BuildIdentity(Value vector);
		protected abstract T BuildPoison(IRType type, int vf);
		protected virtual void ResizeToMatch(ref Value v1, ref Value v2)
		{
		}

		/// Two shuffles that change the size of vectors of the same type: takes their operands instead.
		static void PeekThroughResizing(ref Value op1, ref Value op2, List<int32> mask1, List<int32> mask2)
		{
			let shuffle1 = op1 as ShuffleVectorInst, shuffle2 = op2 as ShuffleVectorInst;
			if ((shuffle1 == null) || (shuffle2 == null))
				return;
			let extMask1 = scope List<int32>(), extMask2 = scope List<int32>();
			for (let element in mask1)
				extMask1.Add((element == cPoison) ? cPoison : shuffle1.mMask[element]);
			for (let element in mask2)
				extMask2.Add((element == cPoison) ? cPoison : shuffle2.mMask[element]);
			let useMask1 = scope BitVector(), useMask2 = scope BitVector();
			BuildUseMask((.)shuffle1.GetOperand(1).mType.NumElements, extMask1, .SecondArg, useMask1);
			BuildUseMask((.)shuffle2.GetOperand(1).mType.NumElements, extMask2, .SecondArg, useMask2);
			let type = shuffle1.GetOperand(0).mType;
			if ((type != shuffle2.GetOperand(0).mType) || (type == shuffle1.mType) || !IsUndefVector(shuffle1.GetOperand(1), useMask1) ||
				!IsUndefVector(shuffle2.GetOperand(1), useMask2))
				return;
			op1 = shuffle1.GetOperand(0);
			op2 = shuffle2.GetOperand(0);
			let shuffleMask = scope List<int32>();
			Assign(shuffleMask, shuffle1.mMask);
			CombineMasks(ElementsOf(op1, shuffleMask.Count), shuffleMask, mask1);
			Assign(mask1, shuffleMask);
			Assign(shuffleMask, shuffle2.mMask);
			CombineMasks(ElementsOf(op2, shuffleMask.Count), shuffleMask, mask2);
			Assign(mask2, shuffleMask);
		}

		/// Smart shuffle instruction emission, walks through shuffles trees and tries to find the best matching vector for the actual shuffle
		/// instruction.
		protected T CreateBaseShuffle(Value first, Value second, Span<int32> originalMask)
		{
			var v1 = first, v2 = second;
			let mask = scope List<int32>();
			Assign(mask, originalMask);
			let numScalarElements = GetNumElements(mScalarType);
			if (numScalarElements != 1)
				TransformScalarShuffleIndicesToVector(numScalarElements, mask);
			if (v2 != null)
				ResizeToMatch(ref v1, ref v2);
			var vf = ElementsOf(v1, mask.Count);
			bool isTwoSources = v2 != null;
			if (isTwoSources)
			{
				let useMask = scope BitVector();
				BuildUseMask(vf, mask, .SecondArg, useMask);
				isTwoSources = !IsUndefVector(v2, useMask, true);
			}
			if (isTwoSources)
			{
				// Peek through shuffles.
				Value op1 = v1, op2 = v2;
				let mask1 = scope List<int32>(), mask2 = scope List<int32>();
				for (let element in mask)
				{
					mask1.Add((element < vf) ? element : cPoison);
					mask2.Add((element < vf) ? cPoison : element - (int32)vf);
				}
				Value previous1, previous2;
				repeat
				{
					previous1 = op1;
					previous2 = op2;
					PeekThroughShuffles(ref op1, mask1, false);
					PeekThroughShuffles(ref op2, mask2, false);
					// Check if we have 2 resizing shuffles - need to peek through operands again.
					PeekThroughResizing(ref op1, ref op2, mask1, mask2);
				}
				while ((previous1 != op1) || (previous2 != op2));
				ResizeToMatch(ref op1, ref op2);
				vf = Math.Max((int)op1.mType.NumElements, (int)op2.mType.NumElements);
				for (int i < mask.Count)
				{
					if (mask2[i] != cPoison)
						mask1[i] = mask2[i] + ((op1 == op2) ? 0 : (int32)vf);
				}
				if (op1 == op2)
				{
					if (ShuffleVectorInst.IsIdentityMask(mask1, vf))
						return BuildIdentity(op1);
					let shuffle = op1 as ShuffleVectorInst;
					if ((shuffle != null) && ShuffleVectorInst.IsZeroEltSplatMask(mask1, vf) && SameMask(shuffle.mMask, mask1))
						return BuildIdentity(op1);
				}
				return BuildShuffle(op1, (op1 == op2) ? PoisonValue.Get(op1.mType) : op2, mask1);
			}
			if (v1 is PoisonValue)
				return BuildPoison(v1.mType.ElementType, mask.Count);
			return PeekThroughShuffles(ref v1, mask, true) ? BuildIdentity(v1) : BuildShuffle(v1, mask);
		}
	}
}
