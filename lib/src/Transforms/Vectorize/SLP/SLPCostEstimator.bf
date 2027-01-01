// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::ShuffleCostEstimator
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
	delegate Value ShuffleGenerator(Value v1, Value v2, Span<int32> mask);
	delegate void FinalizeAction(ref Value vector, List<int32> mask, ShuffleGenerator generator);

	/// The interface for building a vector of gathered scalars out of parts, which either emits it or estimates the cost.
	abstract class GatherBuilder<T> : BaseShuffleAnalysis<T>
	{
		protected this(BoUpSLP r, IRType scalarType) : base(r, scalarType)
		{
		}

		public abstract Value AdjustExtracts(TreeEntry entry, List<int32> mask, List<ShuffleKind?> shuffleKinds, int numParts, out bool useVecBaseAsInput);
		/// Checks if the specified entry needs to be delayed because of its dependency nodes.
		public abstract bool NeedToDelay(TreeEntry entry, List<List<TreeEntry>> dependencies, out T result);
		/// Reset the builder to handle perfect diamond match.
		public abstract void ResetForSameNode();
		public abstract void Add(TreeEntry e1, TreeEntry e2, Span<int32> mask);
		public abstract void Add(TreeEntry e1, Span<int32> mask);
		/// Adds 2 input vectors and the mask for their shuffling.
		public abstract void Add(Value v1, Value v2, Span<int32> mask);
		/// Adds another one input vector and the mask for the shuffling.
		public abstract void Add(Value v1, Span<int32> mask, bool forExtracts = false);
		public abstract Value Gather(List<Value> values, int maskVF = 0, Value root = null);
		public abstract T CreateFreeze(T vector);
		/// Finalize emission of the shuffles.
		public abstract T Finalize(Span<int32> extMask, List<(TreeEntry entry, int index)> subVectors, Span<int32> subVectorsMask, int vf = 0,
			FinalizeAction action = null);
	}

	/// Merges shuffle masks and emits final shuffle instruction, if required. It supports shuffling of 2 input vectors. It implements lazy
	/// shuffles emission, when the actual shuffle instruction is generated only if this is actually required. Otherwise, the shuffle instruction
	/// emission is delayed till the end of the process, to reduce the number of emitted instructions and further analysis/transformations.
	class ShuffleCostEstimator : GatherBuilder<InstructionCost>
	{
		/// A vector or the vectorized scalars of an entry.
		struct Input
		{
			public Value mValue;
			public TreeEntry mEntry;

			public static implicit operator Self(Value value)
			{
				Self input = default;
				input.mValue = value;
				return input;
			}

			public static implicit operator Self(TreeEntry entry)
			{
				Self input = default;
				input.mEntry = entry;
				return input;
			}

			public bool IsNull => (mValue == null) && (mEntry == null);
		}

		const TargetCostKind cKind = .RecipThroughput;

		List<Input> mInVectors = new .() ~ delete _;
		InstructionCost mCost = 0;
		HashSet<Value> mVectorizedVals = new .() ~ delete _;
		HashSet<Value> mCheckedExtracts;
		/// While set, still trying to estimate the cost for the same nodes and we can delay actual cost estimation (virtual shuffle instruction
		/// emission). May help better estimate the cost if same nodes must be permuted + allows to move most of the long shuffles cost estimation
		/// to the target.
		bool mSameNodesEstimated = true;

		public this(BoUpSLP r, IRType scalarType, Span<Value> vectorizedVals, HashSet<Value> checkedExtracts) : base(r, scalarType)
		{
			for (let value in vectorizedVals)
				mVectorizedVals.Add(value);
			mCheckedExtracts = checkedExtracts;
		}

		Constant GetAllOnesValue(IRType type)
		{
			if (!type.ScalarType.IsPointer)
				return Constant.AllOnesValue(type);
			let element = ConstantFold.GetCast(.IntToPtr, Constant.AllOnesValue(type.mContext.GetInt((.)mR.mLayout.SizeInBits(type.ScalarType))), type.ScalarType);
			return type.IsVector ? type.mContext.GetSplat(type, element) : element;
		}

		InstructionCost GetBuildVectorCost(List<Value> values, Value root)
		{
			if (((root == null) && AllConstant(values)) || All(values, => IsUndef))
				return 0;
			let vectorType = GetWidenedType(mScalarType, values.Count);
			if ((root == null) && IsSplat(values))
			{
				// Found the broadcasting of the single scalar, calculate the cost as the broadcast.
				int position = 0;
				while (values[position] is UndefValue)
					position++;
				let splat = values[position];
				int count = 0;
				bool areOthersUndef = true;
				for (let value in values)
				{
					if (value == splat)
						count++;
					areOthersUndef &= (@value.Index == 0) || (value is UndefValue);
				}
				// Add broadcast for non-identity shuffle only.
				if ((count <= 1) || ((values[0] == splat) && areOthersUndef))
				{
					if (mScalarType.IsFixedVector)
						return mR.mTarget.GetShuffleCost(.InsertSubvector, vectorType, vectorType, default, cKind, position * GetNumElements(mScalarType), mScalarType);
					return mR.mTarget.GetVectorInstrCost(.InsertElement, vectorType, cKind, position, PoisonValue.Get(vectorType), splat);
				}
				let mask = scope List<int32>();
				for (let value in values)
					mask.Add((value is PoisonValue) ? cPoison : 0);
				return mR.mTarget.GetVectorInstrCost(.InsertElement, vectorType, cKind, 0, PoisonValue.Get(vectorType), splat) +
					mR.ShuffleCost(.Broadcast, vectorType, mask, cKind, 0, null, scope Value[](splat));
			}
			return mR.GetGatherCost(values, root == null, mScalarType);
		}

		static int32 MinIndex(Span<int32> mask)
		{
			int32 min = int32.MaxValue;
			for (let element in mask)
			{
				if (element != cPoison)
					min = Math.Min(min, element);
			}
			return min;
		}

		/// The mask reads at most two registers of the sources: makes it a shuffle of these, whose positions are given.
		static ShuffleKind? CheckPerRegistersShuffle(List<int32> mask, int numElements, int eltsPerVector, int numParts, List<int> indices, List<int> subVecSizes)
		{
			if (numElements <= eltsPerVector)
				return null;
			int AlignDown(int value) => value / eltsPerVector * eltsPerVector;
			let offset0 = AlignDown(MinIndex(mask));
			var offset1 = offset0;
			int RegisterOf(int element) => ((element - offset0) / numElements) * numParts + ((element - offset0) % numElements) / eltsPerVector;
			let registers = scope HashSet<int>();
			// Check that if trying to permute same single/2 input vectors.
			ShuffleKind kind = .PermuteSingleSrc;
			int firstRegister = -1;
			indices.Add(offset0);
			for (int i < mask.Count)
			{
				let element = mask[i];
				if (element == cPoison)
					continue;
				var index = element - offset0;
				let register = RegisterOf(element);
				if (firstRegister < 0)
					firstRegister = register;
				registers.Add(register);
				if (registers.Count > 2)
					return null;
				if (registers.Count == 2)
				{
					kind = .PermuteTwoSrc;
					if (indices.Count == 1)
					{
						int min = int32.MaxValue;
						for (int j = i; j < mask.Count; j++)
						{
							if ((mask[j] != cPoison) && (RegisterOf(mask[j]) != firstRegister))
								min = Math.Min(min, mask[j]);
						}
						offset1 = AlignDown(min);
						let start = offset1 % numElements;
						indices.Add(start);
						subVecSizes.Add(Math.Min(numElements - start, eltsPerVector));
					}
					index = element - offset1;
				}
				// Upstream calculates modulo 2^32 here, and the index is negative for the first register once there is a second one.
				mask[i] = (.)((int)((uint32)index % (uint32)numElements) % eltsPerVector + ((register == firstRegister) ? 0 : eltsPerVector));
			}
			return kind;
		}

		/// Compute the cost of creating a vector containing the extracted values.
		InstructionCost ComputeExtractCost(List<Value> values, List<int32> mask, List<ShuffleKind?> shuffleKinds, int numParts)
		{
			int numElements = 0;
			for (let value in values)
			{
				if (IsOpcode(value, .ExtractElement) && ((Instruction)value).GetOperand(0).mType.IsFixedVector)
					numElements = Math.Max(numElements, (int)((Instruction)value).GetOperand(0).mType.NumElements);
			}
			// FIXME: this must be moved to TTI for better estimation.
			let eltsPerVector = GetPartNumElems(values.Count, numParts);
			InstructionCost cost = 0;
			// Process extracts in blocks of EltsPerVector to check if the source vector operand can be re-used directly. If not, add the cost of
			// creating a shuffle to extract the values into a vector register.
			for (int part < numParts)
			{
				if (!shuffleKinds[part].HasValue)
					continue;
				let kind = shuffleKinds[part].Value;
				let slice = ((Span<int32>)mask).Slice(part * eltsPerVector, GetNumElems(mask.Count, eltsPerVector, part));
				let subMask = scope List<int32>();
				FillMask(subMask, eltsPerVector);
				for (int i < slice.Length)
					subMask[i] = slice[i];
				let indices = scope List<int>(), subVecSizes = scope List<int>();
				let registerKind = CheckPerRegistersShuffle(subMask, numElements, eltsPerVector, numParts, indices, subVecSizes);
				let wholeType = GetWidenedType(mScalarType, numElements);
				if (!registerKind.HasValue)
				{
					if ((kind != .PermuteSingleSrc) || !ShuffleVectorInst.IsIdentityMask(slice, Math.Max(numElements, slice.Length)))
						cost += mR.ShuffleCost(kind, wholeType, slice);
					continue;
				}
				if ((registerKind.Value != .PermuteSingleSrc) || !ShuffleVectorInst.IsIdentityMask(subMask, eltsPerVector))
					cost += mR.ShuffleCost(registerKind.Value, GetWidenedType(mScalarType, eltsPerVector), subMask);
				let baseVF = mR.GetFullVectorNumberOfElements(values[0].mType, DivideCeil(numElements, eltsPerVector) * eltsPerVector);
				for (int i < subVecSizes.Count)
					cost += mR.ShuffleCost(.ExtractSubvector, GetWidenedType(mScalarType, baseVF), default, cKind, indices[i],
						GetWidenedType(mScalarType, subVecSizes[i]));
				// Second attempt to check, if just a permute is better estimated than subvector extract.
				FillMask(subMask, numElements);
				for (int i < slice.Length)
					subMask[i] = slice[i];
				let originalCost = mR.ShuffleCost(kind, wholeType, subMask);
				if (originalCost < cost)
					cost = originalCost;
			}
			return cost;
		}

		InstructionCost ShuffleInputs() => CreateShuffle(mInVectors[0], (mInVectors.Count == 1) ? default : mInVectors.Back, mCommonMask);

		/// Adds the cost of reshuffling of one or two entries, using given mask, register number (part), that includes slice size elements.
		void EstimateNodesPermuteCost(TreeEntry e1, TreeEntry e2, Span<int32> mask, int part, int sliceSize)
		{
			if (mSameNodesEstimated)
			{
				// Delay the cost estimation if the same nodes are reshuffling. If we already requested the cost of reshuffling of E1 and E2 before, no
				// need to estimate another cost with the sub-Mask, instead include this sub-Mask into the CommonMask to estimate it later and avoid
				// double cost estimation.
				if (((mInVectors.Count == 2) && (mInVectors[0].mEntry == e1) && (mInVectors[1].mEntry == e2)) || ((e2 == null) && (mInVectors[0].mEntry == e1)))
				{
					let limit = GetNumElems(mask.Length, sliceSize, part);
					for (int i < limit)
						mCommonMask[part * sliceSize + i] = mask[part * sliceSize + i];
					return;
				}
				// Found non-matching nodes - need to estimate the cost for the matched and transform mask.
				mCost += ShuffleInputs();
				TransformMaskAfterShuffle(mCommonMask, mCommonMask);
			}
			else if (mInVectors.Count == 2)
			{
				mCost += ShuffleInputs();
				TransformMaskAfterShuffle(mCommonMask, mCommonMask);
			}
			mSameNodesEstimated = false;
			let input = mInVectors[0];
			if ((e2 == null) && (mInVectors.Count == 1))
			{
				let vf = Math.Max(e1.VectorFactor, (input.mValue != null) ? GetVF(input.mValue) : input.mEntry.VectorFactor);
				for (int i < mCommonMask.Count)
				{
					if ((mask[i] != cPoison) && (mCommonMask[i] == cPoison))
						mCommonMask[i] = mask[i] + (.)vf;
				}
				mCost += CreateShuffle(input, e1, mCommonMask);
			}
			else
			{
				mCost += CreateShuffle(e1, e2, mask);
				let vf = Math.Max(mask.Length, (input.mValue != null) ? GetNumElements(input.mValue.mType) : input.mEntry.VectorFactor);
				for (int i < mCommonMask.Count)
				{
					if (mask[i] != cPoison)
						mCommonMask[i] = (.)(i + vf);
				}
				mCost += CreateShuffle(input, mInVectors[0], mCommonMask);
			}
			TransformMaskAfterShuffle(mCommonMask, mCommonMask);
		}

		static bool IsEmptyOrIdentity(Span<int32> mask, int vf)
		{
			int index = -1;
			return mask.IsEmpty || ((vf == mask.Length) && ShuffleVectorInst.IsIdentityMask(mask, vf)) ||
				(ShuffleVectorInst.IsExtractSubvectorMask(mask, vf, ref index) && (index == 0));
		}

		// Empty mask or identity mask are free.
		protected override InstructionCost BuildShuffle(Value v1, Value v2, Span<int32> mask) =>
			IsEmptyOrIdentity(mask, (.)v1.mType.NumElements) ? 0 : mR.ShuffleCost(.PermuteTwoSrc, v1.mType, mask);
		protected override InstructionCost BuildShuffle(Value v1, Span<int32> mask) =>
			IsEmptyOrIdentity(mask, (.)v1.mType.NumElements) ? 0 : mR.ShuffleCost(.PermuteSingleSrc, v1.mType, mask);
		protected override InstructionCost BuildIdentity(Value vector) => 0;
		protected override InstructionCost BuildPoison(IRType type, int vf) => 0;

		InstructionCost GetResizeCost(IRType from, int vf, bool isSigned, CastContextHint hint = .None)
		{
			if (from == mScalarType)
				return 0;
			var opcode = Opcode.Trunc;
			if (mR.mLayout.SizeInBits(mScalarType) > mR.mLayout.SizeInBits(from))
				opcode = isSigned ? .SExt : .ZExt;
			return mR.mTarget.GetCastInstrCost(opcode, GetWidenedType(mScalarType, vf), GetWidenedType(from, vf), hint, cKind);
		}

		(IRType type, bool isSigned) TypeOf(TreeEntry entry)
		{
			let type = entry.mScalars[0].mType;
			if (mR.mMinBWs.TryGetValue(entry, let width))
				return (type.mContext.GetInt(width.bits), width.isSigned);
			return (type, true);
		}

		InstructionCost GetNodeMinBWAffectedCost(TreeEntry entry, int vf)
		{
			if (entry.IsGather && AllConstant(entry.mScalars))
				return 0;
			let (type, isSigned) = TypeOf(entry);
			return GetResizeCost(type, vf, isSigned);
		}

		InstructionCost GetValueMinBWAffectedCost(Value value)
		{
			if (value is Constant)
				return 0;
			let element = value.mType.ElementType;
			if (element == mScalarType)
				return 0;
			var opcode = Opcode.Trunc;
			if (mR.mLayout.SizeInBits(mScalarType) > mR.mLayout.SizeInBits(element))
				opcode = ValueTracking.IsKnownNonNegative(value, .(mR.mLayout)) ? .ZExt : .SExt;
			return mR.mTarget.GetCastInstrCost(opcode, mScalarType.mContext.GetVector(mScalarType, (.)value.mType.NumElements), value.mType, .None, cKind);
		}

		Value NullVector(int vf) => Constant.NullValue(GetWidenedType(mScalarType, vf));
		Value AllOnesVector(int vf) => GetAllOnesValue(GetWidenedType(mScalarType, vf));

		static bool IsNotIdentityOrBroadcast(List<int32> mask)
		{
			bool isIdentity = true, isBroadcast = true;
			for (int i < mask.Count)
			{
				isIdentity &= (mask[i] == cPoison) || (mask[i] == i);
				isBroadcast &= (mask[i] == cPoison) || (mask[i] == 0);
			}
			return !isIdentity && !isBroadcast;
		}

		/// Smart shuffle instruction emission, walks through shuffles trees and tries to find the best matching vector for the actual shuffle
		/// instruction. Entries are represented by constants.
		InstructionCost CreateShuffle(Input p1, Input p2, Span<int32> mask)
		{
			let commonMask = scope List<int32>();
			Assign(commonMask, mask);
			var v1 = p1.mValue, v2 = p2.mValue;
			let e1 = p1.mEntry, e2 = p2.mEntry;
			int commonVF = mask.Length;
			InstructionCost extraCost = 0;
			if ((e1 != null) && (e2 != null))
			{
				// Shuffle 2 entry nodes.
				commonVF = Math.Max(e1.VectorFactor, e2.VectorFactor);
				let count = e1.mScalars.Count;
				if (count == e2.mScalars.Count)
				{
					let mask1 = scope List<int32>(), mask2 = scope List<int32>();
					e1.GetCommonMask(mask1);
					e2.GetCommonMask(mask2);
					if (!mask1.IsEmpty || !mask2.IsEmpty)
					{
						for (var index in ref commonMask)
						{
							if (index == cPoison)
								continue;
							if (index >= commonVF)
								index = (mask2.IsEmpty ? index - (.)commonVF : mask2[index - commonVF]) + (.)count;
							else if (!mask1.IsEmpty)
								index = mask1[index];
						}
					}
					commonVF = count;
					extraCost += GetNodeMinBWAffectedCost(e1, commonVF) + GetNodeMinBWAffectedCost(e2, commonVF);
				}
				else
					extraCost += GetNodeMinBWAffectedCost(e1, e1.VectorFactor) + GetNodeMinBWAffectedCost(e2, e2.VectorFactor);
				v1 = NullVector(commonVF);
				v2 = AllOnesVector(commonVF);
			}
			else if ((e1 != null) && p2.IsNull)
			{
				// Shuffle single entry node.
				commonVF = e1.VectorFactor;
				if ((e1.mScalars.Count == mask.Length) && (commonVF != mask.Length))
				{
					let entryMask = scope List<int32>();
					e1.GetCommonMask(entryMask);
					for (var index in ref commonMask)
					{
						if (index != cPoison)
							index = entryMask[index];
					}
					commonVF = e1.mScalars.Count;
				}
				extraCost += GetNodeMinBWAffectedCost(e1, commonVF);
				v1 = NullVector(commonVF);
				// Not identity/broadcast? Try to see if the original vector is better.
				if (!e1.mReorderIndices.IsEmpty && (commonVF == e1.mReorderIndices.Count) && (commonVF == commonMask.Count) && IsNotIdentityOrBroadcast(commonMask))
				{
					let reorderMask = scope List<int32>();
					InversePermutation(e1.mReorderIndices, reorderMask);
					AddMask(commonMask, reorderMask);
				}
			}
			else if (p2.IsNull)
			{
				// Shuffle single vector.
				extraCost += GetValueMinBWAffectedCost(v1);
				commonVF = GetVF(v1);
			}
			else if ((e1 != null) || (e2 != null))
			{
				// Shuffle vector and tree node.
				let vector = v1 ?? v2;
				let entry = e1 ?? e2;
				let vf = GetVF(vector);
				commonVF = Math.Max(vf, entry.VectorFactor);
				if ((entry.mScalars.Count == vf) && (vf != commonVF))
				{
					let entryMask = scope List<int32>();
					entry.GetCommonMask(entryMask);
					for (var index in ref commonMask)
					{
						if (index == cPoison)
							continue;
						if (index >= commonVF)
							index = entryMask[index - commonVF] + (.)vf;
						else if (e1 != null)
							index = entryMask[index];
					}
					commonVF = vf;
				}
				extraCost += GetValueMinBWAffectedCost(vector) + GetNodeMinBWAffectedCost(entry, Math.Min(commonVF, entry.VectorFactor));
				v1 = NullVector(commonVF);
				v2 = AllOnesVector(commonVF);
			}
			else
			{
				commonVF = Math.Max(GetVF(v1), GetVF(v2));
				extraCost += GetValueMinBWAffectedCost(v1) + GetValueMinBWAffectedCost(v2);
				let areSame = v1.mType == v2.mType;
				if (!areSame || (v1.mType.ElementType != mScalarType))
					v1 = NullVector(commonVF);
				if (!areSame || (v2.mType.ElementType != mScalarType))
					v2 = AllOnesVector(commonVF);
			}
			mInVectors[0] = NullVector(commonMask.Count);
			if (mInVectors.Count == 2)
				mInVectors.PopBack();
			return extraCost + CreateBaseShuffle(v1, v2, commonMask);
		}

		/// Some node before the entry has the same extracts.
		bool HasPreviousNode(TreeEntry entry, List<Value> values, List<int32> mask)
		{
			for (int i < entry.mIdx)
			{
				let other = mR.mTree[i];
				if (!other.IsGather && (!other.HasState || other.IsAltShuffle || (other.Opcode != .ExtractElement)))
					continue;
				bool isSame = true;
				for (int j < other.mScalars.Count)
					isSame &= (values.Count > j) && ((mask[j] == cPoison) || (values[j] is UndefValue) || (other.mScalars[j] == values[j]));
				if (isSame)
					return true;
			}
			return false;
		}

		static int CountOf(List<Value> values, Value value)
		{
			int count = 0;
			for (let other in values)
			{
				if (other == value)
					count++;
			}
			return count;
		}

		static bool AreAllUsersGEPs(Instruction inst)
		{
			for (let use in inst.Uses)
			{
				if (!(use.mUser is GetElementPtrInst))
					return false;
			}
			return true;
		}

		/// The extract will be dead once its users are vectorized.
		bool IsExtractRemoved(TreeEntry entry, Instruction extract)
		{
			let entries = mR.GetTreeEntries(extract);
			if (!mCheckedExtracts.Add(extract) || !mR.AreAllUsersVectorized(extract, mVectorizedVals))
				return false;
			for (let other in entries)
			{
				if (mR.IsRemovedNode(other))
					return false;
			}
			let user = entry.mUserTreeIndex;
			if (user.IsValid && (user.mEdgeIdx == cPartEdge) && !mR.IsVectorized(extract) &&
				(CountOf(entry.mScalars, extract) != CountOf(user.mUserTE.mScalars, extract)))
				return false;
			for (let use in extract.Uses)
			{
				if ((use.mUser is GetElementPtrInst) && !mR.AreAllUsersVectorized((Instruction)use.mUser, mVectorizedVals))
					return false;
			}
			return entries.IsEmpty || ContainsEntry(entries, entry);
		}

		public override Value AdjustExtracts(TreeEntry entry, List<int32> mask, List<ShuffleKind?> shuffleKinds, int numParts, out bool useVecBaseAsInput)
		{
			useVecBaseAsInput = false;
			if (mask.IsEmpty)
				return null;
			Value vecBase = null;
			let values = scope List<Value>();
			Assign(values, entry.mScalars);
			if (!entry.mReorderIndices.IsEmpty)
			{
				let reorderMask = scope List<int32>();
				Assign(reorderMask, entry.mReorderIndices);
				ReorderScalars(values, reorderMask);
			}
			// Check if it can be considered reused if same extractelements were vectorized already.
			let isPreviousNodeFound = HasPreviousNode(entry, values, mask);
			let uniqueBases = scope HashSet<Value>();
			let demandedBases = scope List<Value>();
			let demandedElements = scope List<BitVector>();
			defer { ClearAndDeleteItems!(demandedElements); }
			for (int i < values.Count)
			{
				// Ignore non-extractelement scalars.
				if ((values[i] is UndefValue) || (mask[i] == cPoison))
					continue;
				// If all users of instruction are going to be vectorized and this instruction itself is not going to be vectorized, consider this
				// instruction as dead and remove its cost from the final cost of the vectorized tree. Also, avoid adjusting the cost for
				// extractelements with multiple uses in different graph entries.
				let extract = (Instruction)values[i];
				vecBase = extract.GetOperand(0);
				uniqueBases.Add(vecBase);
				if (!IsExtractRemoved(entry, extract))
					continue;
				let index = GetExtractIndex(extract);
				if (!index.HasValue)
					continue;
				// Take credit for instruction that will become dead.
				if ((extract.HasOneUse || !isPreviousNodeFound) && mR.SubtractExtendedExtract(extract, vecBase.mType, index.Value, ref mCost))
					continue;
				var position = demandedBases.IndexOf(vecBase);
				if (position < 0)
				{
					position = demandedBases.Count;
					demandedBases.Add(vecBase);
					demandedElements.Add(new .((.)vecBase.mType.NumElements));
				}
				demandedElements[position].Add(index.Value);
			}
			for (int i < demandedBases.Count)
				mCost -= mR.mTarget.GetScalarizationOverhead(demandedBases[i].mType, ToAPInt(demandedElements[i]), false, true, cKind);
			// Check that gather of extractelements can be represented as just a shuffle of a single/two vectors the scalars are extracted from. Found
			// the bunch of extractelement instructions that must be gathered into a vector and can be represented as a permutation elements in a
			// single input vector or of 2 input vectors. Done for reused if same extractelements were vectorized already.
			if (!isPreviousNodeFound)
				mCost += ComputeExtractCost(values, mask, shuffleKinds, numParts);
			mInVectors.Clear();
			mInVectors.Add(entry);
			Assign(mCommonMask, mask);
			TransformMaskAfterShuffle(mCommonMask, mCommonMask);
			mSameNodesEstimated = false;
			if ((numParts != 1) && (uniqueBases.Count != 1))
			{
				useVecBaseAsInput = true;
				vecBase = NullVector(mCommonMask.Count);
			}
			return vecBase;
		}

		// No need to delay the cost estimation during analysis.
		public override bool NeedToDelay(TreeEntry entry, List<List<TreeEntry>> dependencies, out InstructionCost result)
		{
			result = 0;
			return false;
		}

		public override void ResetForSameNode()
		{
			mCommonMask.Clear();
			mInVectors.Clear();
			mCost = 0;
			mVectorizedVals.Clear();
			mSameNodesEstimated = true;
		}

		(int part, int sliceSize) PartOf(Span<int32> mask)
		{
			let numParts = mR.GetNumberOfParts(GetWidenedType(mScalarType, mask.Length), mask.Length);
			let sliceSize = GetPartNumElems(mask.Length, numParts);
			int position = 0;
			while ((position < mask.Length) && (mask[position] == cPoison))
				position++;
			return (position / sliceSize, sliceSize);
		}

		public override void Add(TreeEntry e1, TreeEntry e2, Span<int32> mask)
		{
			if (e1 == e2)
			{
				Add(e1, mask);
				return;
			}
			if (mInVectors.IsEmpty)
			{
				Assign(mCommonMask, mask);
				mInVectors.Add(e1);
				mInVectors.Add(e2);
				return;
			}
			let (part, sliceSize) = PartOf(mask);
			EstimateNodesPermuteCost(e1, e2, mask, part, sliceSize);
		}

		public override void Add(TreeEntry e1, Span<int32> mask)
		{
			if (mInVectors.IsEmpty)
			{
				Assign(mCommonMask, mask);
				mInVectors.Add(e1);
				return;
			}
			let (part, sliceSize) = PartOf(mask);
			EstimateNodesPermuteCost(e1, null, mask, part, sliceSize);
			if (!mSameNodesEstimated && (mInVectors.Count == 1))
				mInVectors.Add(e1);
		}

		// May come only for shuffling of 2 vectors with extractelements, already handled in AdjustExtracts.
		public override void Add(Value v1, Value v2, Span<int32> mask)
		{
		}

		public override void Add(Value v1, Span<int32> mask, bool forExtracts = false)
		{
			if (mInVectors.IsEmpty)
			{
				Assign(mCommonMask, mask);
				mInVectors.Add(v1);
				return;
			}
			// No need to add vectors here, already handled them in AdjustExtracts.
			if (forExtracts)
				return;
			var vf = GetVF(v1);
			if (mInVectors.Count == 2)
			{
				mCost += ShuffleInputs();
				TransformMaskAfterShuffle(mCommonMask, mCommonMask);
				vf = Math.Max(vf, mCommonMask.Count);
			}
			else
				vf = Math.Max(vf, (mInVectors[0].mEntry != null) ? mInVectors[0].mEntry.VectorFactor : (int)mInVectors[0].mValue.mType.NumElements);
			mInVectors.Add(v1);
			for (int i < mCommonMask.Count)
			{
				if ((mask[i] != cPoison) && (mCommonMask[i] == cPoison))
					mCommonMask[i] = mask[i] + (.)vf;
			}
		}

		public override Value Gather(List<Value> values, int maskVF = 0, Value root = null)
		{
			mCost += GetBuildVectorCost(values, root);
			if (root != null)
				return mScalarType.mContext.GetSplat(mScalarType.mContext.GetVector(mScalarType.ScalarType, root.mType.NumElements),
					GetAllOnesValue(mScalarType.ScalarType));
			// FIXME: Need to find a way to avoid use of a null value here.
			let constants = scope List<Constant>();
			let type = values[0].mType;
			for (int i < (maskVF != 0) ? Math.Min(values.Count, maskVF) : values.Count)
			{
				let element = (values[i] is PoisonValue) ? PoisonValue.Get(type.ScalarType) : (values[i] is UndefValue) ? UndefValue.Get(type.ScalarType) :
					Constant.NullValue(type.ScalarType);
				// When REVEC is enabled, we need to expand vector types into scalar types.
				for (int j < GetNumElements(type))
					constants.Add(element);
			}
			return GetConstantVector(constants);
		}

		public override InstructionCost CreateFreeze(InstructionCost cost) => cost;

		public override InstructionCost Finalize(Span<int32> extMask, List<(TreeEntry entry, int index)> subVectors, Span<int32> subVectorsMask, int vf = 0,
			FinalizeAction action = null)
		{
			if (action != null)
			{
				mCost += ShuffleInputs();
				TransformMaskAfterShuffle(mCommonMask, mCommonMask);
				Value vector = mInVectors[0].mValue;
				action(ref vector, mCommonMask, scope [&] (v1, v2, mask) =>
					{
						mCost += CreateShuffle(v1, v2, mask);
						return v1;
					});
				mInVectors[0] = vector;
			}
			if (!subVectors.IsEmpty)
			{
				mCost += ShuffleInputs();
				TransformMaskAfterShuffle(mCommonMask, mCommonMask);
				let count = mCommonMask.Count;
				// Add subvectors permutation cost.
				if (!subVectorsMask.IsEmpty)
				{
					let mask = scope List<int32>();
					FillMask(mask, count);
					for (int i < subVectorsMask.Length)
						mask[i] = subVectorsMask[i];
					for (int i < count)
					{
						if (mCommonMask[i] != cPoison)
							mask[i] = mCommonMask[i] + (.)count;
					}
					mCost += mR.ShuffleCost(.PermuteTwoSrc, GetWidenedType(mScalarType, count), mask, cKind);
				}
				for (let (entry, index) in subVectors)
				{
					let (type, isSigned) = TypeOf(entry);
					mCost += GetResizeCost(type, entry.VectorFactor, isSigned, .Normal);
					mCost += mR.ShuffleCost(.InsertSubvector, GetWidenedType(mScalarType, count), default, cKind, index,
						GetWidenedType(mScalarType, entry.VectorFactor));
					for (int i < (count == 0) ? 0 : entry.VectorFactor)
						mCommonMask[index + i] = (.)(index + i);
				}
			}
			if (!extMask.IsEmpty)
			{
				if (mCommonMask.IsEmpty)
					Assign(mCommonMask, extMask);
				else
				{
					let mask = scope List<int32>();
					for (let element in extMask)
						mask.Add((element == cPoison) ? cPoison : mCommonMask[element]);
					Assign(mCommonMask, mask);
				}
			}
			return mCommonMask.IsEmpty ? mCost : mCost + ShuffleInputs();
		}
	}

	static APInt ToAPInt(BitVector bits)
	{
		APInt result = .((.)bits.Count, 0);
		for (int i < bits.Count)
		{
			if (bits[i])
				result.SetBit((.)i);
		}
		return result;
	}

	/// The only user of the extract is an extension that only GEPs use: takes the cost of both off. That of the extension is added again since it
	/// is subtracted separately.
	bool SubtractExtendedExtract(Instruction extract, IRType vectorType, int index, ref InstructionCost cost)
	{
		// The last user of the list is its first use here.
		let extension_ = (extract.mUseList != null) ? extract.mUseList.mUser as Instruction : null;
		if ((extension_ == null) || ((extension_.mOpcode != .SExt) && (extension_.mOpcode != .ZExt)))
			return false;
		for (let use in extension_.Uses)
		{
			if (!(use.mUser is GetElementPtrInst))
				return false;
		}
		let kind = TargetCostKind.RecipThroughput;
		cost -= mTarget.GetExtractWithExtendCost(extension_.mOpcode, extension_.mType, vectorType, index, kind);
		cost += mTarget.GetCastInstrCost(extension_.mOpcode, extension_.mType, extract.mType, TargetTransformInfo.GetCastContextHint(extension_), kind, extension_);
		return true;
	}
}
