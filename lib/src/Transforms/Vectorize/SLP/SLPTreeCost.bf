// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::calculateTreeCostAndTrimNonProfitable and getTreeCost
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

/// Data type for handling buildvector sequences with the reused scalars from other tree entries.
class ShuffledInsertData<T> where T : class
{
	/// List of insertelements to be replaced by shuffles.
	public List<Instruction> mInserts = new .() ~ delete _;
	/// The parent vectors and shuffle mask for the given list of inserts.
	public List<(T vector, List<int32> mask)> mValueMasks = new .() ~ { for (let item in _) delete item.mask; delete _; };

	/// The mask of the vector, which is new and empty at first.
	public List<int32> MaskOf(T vector)
	{
		for (let (known, mask) in mValueMasks)
		{
			if (known == vector)
				return mask;
		}
		let mask = new List<int32>();
		mValueMasks.Add((vector, mask));
		return mask;
	}
}

extension BoUpSLP
{
	/// Checks if the first instruction is followed by the second one in the buildvector sequence.
	static bool IsFirstInsertElement(Instruction insert1, Instruction insert2)
	{
		if (insert1 == insert2)
			return false;
		var current1 = insert1, current2 = insert2;
		let index1 = GetElementIndex(insert1).Value, index2 = GetElementIndex(insert2).Value;
		while (true)
		{
			if (current2 == insert1)
				return true;
			if (current1 == insert2)
				return false;
			let previous1 = current1, previous2 = current2;
			if ((current1 != null) && ((current1 == insert1) || current1.HasOneUse) && ((GetElementIndex(current1) ?? index2) != index2))
				current1 = InsertOf(current1.GetOperand(0));
			if ((current2 != null) && ((current2 == insert2) || current2.HasOneUse) && ((GetElementIndex(current2) ?? index1) != index1))
				current2 = InsertOf(current2.GetOperand(0));
			if (((current1 == null) || (previous1 == current1)) && ((current2 == null) || (previous2 == current2)))
				Runtime.FatalError("slp-vectorizer: two different buildvectors not expected");
		}
	}

	static Instruction InsertOf(Value value) => IsOpcode(value, .InsertElement) ? (Instruction)value : null;

	/// Does the analysis of the provided shuffle masks and performs the requested actions on the vectors with the given shuffle masks. It tries to
	/// do it in several steps.
	/// 1. If the base vector is not undef vector, resizing the very first mask to have common VF and perform action for 2 input vectors (including
	/// non-undef base). Other shuffle masks are combined with the resulting after the 1 stage and processed as a shuffle of 2 elements.
	/// 2. If the base is undef vector and have only 1 shuffle mask, perform the action only for 1 vector with the given mask, if it is not the
	/// identity mask.
	/// 3. If > 2 masks are used, perform the remaining shuffle actions for 2 vectors, combing the masks properly between the steps.
	static T PerformExtractsShuffleAction<T>(List<(T vector, List<int32> mask)> shuffles, Value baseVector, delegate int(T) getVF,
		delegate (T vector, bool isResized)(T vector, Span<int32> mask, bool forSingleMask) resize, delegate T(Span<int32> mask, Span<T> vectors) perform)
		where T : class
	{
		let first = shuffles[0].vector;
		let mask = scope List<int32>();
		Assign(mask, shuffles[0].mask);
		let vf = (int32)mask.Count;
		int next = 1;
		T previous = null;
		let useMask = scope BitVector(), isBaseUndef = scope BitVector();
		BuildUseMask(vf, mask, .UndefsAsMask, useMask);
		GetUndefVector(baseVector, isBaseUndef, useMask);
		if (!isBaseUndef.IsFull)
		{
			// Base is not undef, need to combine it with the next subvectors.
			let (vector, isResized) = resize(first, mask, false);
			let isBasePoison = scope BitVector();
			GetUndefVector(baseVector, isBasePoison, useMask, true);
			for (int32 i < vf)
				mask[i] = (mask[i] == cPoison) ? (isBasePoison[i] ? cPoison : i) : (isResized ? i : mask[i]) + vf;
			previous = perform(mask, scope T[](null, vector));
		}
		else if (shuffles.Count == 1)
		{
			// Base is undef and only 1 vector is shuffled - perform the action only for single vector, if the mask is not the identity mask.
			let (vector, isResized) = resize(first, mask, true);
			previous = isResized ? vector : perform(mask, scope T[](first));
		}
		else
		{
			// Base is undef and at least 2 input vectors shuffled - perform 2 vectors shuffles step by step, combining shuffle between the steps.
			let (second, secondMask) = shuffles[1];
			let vf1 = getVF(first);
			if (vf1 == getVF(second))
			{
				// No need to resize the input vectors since they are of the same size, we can shuffle them directly.
				for (int i < vf)
				{
					if (secondMask[i] != cPoison)
						mask[i] = secondMask[i] + (.)vf1;
				}
				previous = perform(mask, scope T[](first, second));
			}
			else
			{
				// Vectors of different sizes - resize and reshuffle.
				let (vector1, isResized1) = resize(first, mask, false);
				let (vector2, isResized2) = resize(second, secondMask, false);
				for (int32 i < vf)
				{
					if (mask[i] != cPoison)
					{
						if (isResized1)
							mask[i] = i;
					}
					else if (secondMask[i] != cPoison)
						mask[i] = (isResized2 ? i : secondMask[i]) + vf;
				}
				previous = perform(mask, scope T[](vector1, vector2));
			}
			next = 2;
		}
		// Perform requested actions for the remaining masks/vectors.
		for (; next < shuffles.Count; next++)
		{
			// Shuffle other input vectors, if any.
			let (vector, isResized) = resize(shuffles[next].vector, shuffles[next].mask, false);
			let secondMask = shuffles[next].mask;
			for (int32 i < vf)
			{
				if (secondMask[i] != cPoison)
					mask[i] = (isResized ? i : secondMask[i]) + vf;
				else if (mask[i] != cPoison)
					mask[i] = i;
			}
			previous = perform(mask, scope:: T[](previous, vector));
		}
		return previous;
	}

	/// The cost of the insertions and the shuffles that the node needs if it is gathered instead.
	InstructionCost GetConservativeGatherCost(TreeEntry entry)
	{
		let count = entry.mScalars.Count;
		var demanded = APInt.AllOnes(count);
		for (let value in entry.mScalars)
		{
			if (IsConstant(value))
				demanded.ClearBit(@value.Index);
		}
		let scalarType = GetValueType(entry.mScalars[0]);
		var cost = ScalarizationOverhead(scalarType, GetWidenedType(scalarType, count), demanded, true, false, .RecipThroughput);
		let mask = scope List<int32>();
		if (!entry.mReorderIndices.IsEmpty && (entry.mState != .CompressVectorize))
		{
			// For stores the order is actually a mask.
			if (entry.Opcode == .Store)
				Assign(mask, entry.mReorderIndices);
			else
				InversePermutation(entry.mReorderIndices, mask);
		}
		if (!entry.mReuseShuffleIndices.IsEmpty)
			AddMask(mask, entry.mReuseShuffleIndices);
		if (!mask.IsEmpty && !ShuffleVectorInst.IsIdentityMask(mask, entry.VectorFactor))
			cost += ShuffleCost(.PermuteSingleSrc, GetWidenedType(scalarType, entry.VectorFactor), mask);
		// If all scalars are reused in gather node(s) or other vector nodes, there might be extra cost for inserting them.
		for (let value in entry.mScalars)
		{
			if (!(entry.HasCopyableElements && entry.IsCopyableElement(value)) && !IsConstant(value) && !IsGathered(value) && (GetTreeEntries(value).Length <= 1))
				return cost;
		}
		return cost * 2;
	}

	/// The parent node is split node and any of scalars is used in other split nodes.
	bool IsInOtherSplitNodes(TreeEntry entry)
	{
		if (!entry.mUserTreeIndex.IsValid || (entry.mUserTreeIndex.mUserTE.mState != .SplitVectorize))
			return false;
		for (let value in entry.mScalars)
		{
			if (GetSplitTreeEntries(value).Length > 1)
				return true;
		}
		return false;
	}

	/// Calculates the cost of the subtrees, trims non-profitable ones and returns final cost.
	public InstructionCost CalculateTreeCostAndTrimNonProfitable(Span<Value> vectorizedVals = default)
	{
		let nodesCosts = scope Dictionary<TreeEntry, InstructionCost>();
		let checkedExtracts = scope HashSet<Value>();
		bool hasGatheredLoads = false;
		InstructionCost cost = 0;
		for (let entry in mTree)
		{
			// No need to count the cost for combined entries, they are combined and just skip their cost.
			if (entry.mState == .CombinedVectorize)
			{
				nodesCosts.TryAdd(entry, 0);
				continue;
			}
			if (entry.HasState && (entry.IsGather || (entry.mState == .SplitVectorize)))
			{
				let same = GetSameValuesTreeEntry(entry.MainOp, entry.mScalars);
				if ((same != null) && (same.VectorFactor == entry.VectorFactor))
				{
					// Some gather nodes might be absolutely the same as some vectorizable nodes after reordering, need to handle it.
					nodesCosts.TryAdd(entry, 0);
					continue;
				}
			}
			// Exclude cost of gather loads nodes which are not used. These nodes were built as part of the final attempt to vectorize gathered loads.
			let entryCost = GetEntryCost(entry, vectorizedVals, checkedExtracts);
			cost += entryCost;
			nodesCosts.TryAdd(entry, entryCost);
			// Remember gathered loads nodes for later processing.
			if ((entry.mIdx > 0) && !entry.mUserTreeIndex.IsValid && entry.HasOpcode(.Load))
				hasGatheredLoads = true;
		}
		// Bail out if the cost threshold is negative and cost already below it.
		let threshold = mOptions.CostThreshold;
		if (mOptions.mCostThreshold.HasValue && (threshold < 0) && (cost < -threshold))
			return cost;
		// Bail out, if gathered loads nodes are found.
		// TODO: add analysis for gathered load to include their cost correctly into the related subtrees.
		if (hasGatheredLoads)
			return cost;
		// The narrow non-profitable tree in loop? Skip, may cause regressions.
		const int cPartLimit = 2;
		let root = mTree[0];
		let minVF = GetMinVF(GetVectorElementSize(root.mScalars[0]));
		if ((cost >= -threshold) && (root.mScalars.Count * cPartLimit <= minVF) &&
			(!root.HasState || ((root.Opcode != .Store) && (mLoops.GetLoop(root.MainOp.mParent) != null))))
			return cost;
		let subtreeCosts = scope List<InstructionCost>();
		let subtrees = scope List<List<int>>();
		defer { ClearAndDeleteItems!(subtrees); }
		for (let entry in mTree)
		{
			subtreeCosts.Add(0);
			subtrees.Add(new .());
		}
		for (let entry in mTree)
		{
			let entryCost = nodesCosts[entry];
			subtreeCosts[entry.mIdx] += entryCost;
			for (var user = entry.mUserTreeIndex.mUserTE; user != null; user = user.mUserTreeIndex.mUserTE)
			{
				subtreeCosts[user.mIdx] += entryCost;
				subtrees[user.mIdx].Add(entry.mIdx);
			}
		}
		// The most expensive ones first, and of these the last. The order is total, so there is no need for a heap.
		let work = scope List<int>();
		for (int i < mTree.Count)
			work.Add(i);
		work.Sort(scope (a, b) => (subtreeCosts[a] == subtreeCosts[b]) ? b <=> a : (subtreeCosts[a] < subtreeCosts[b]) ? 1 : -1);
		// Narrow store trees with non-profitable immediate values - exit.
		if ((mUserIgnoreList == null) && (root.VectorFactor < minVF) && root.HasOpcode(.Store) && (work[0] <= 1))
			return cost;
		bool isChanged = false;
		for (let index in work)
		{
			if (!(subtreeCosts[index] > 0))
				break;
			let entry = mTree[index];
			// Exit early if the parent node is split node and any of scalars is used in other split nodes.
			if (entry.IsGather || (index == 0) || mDeletedNodes.Contains(entry) || IsInOtherSplitNodes(entry))
				continue;
			// Calculate the gather cost of the root node.
			var subtreeCost = subtreeCosts[index];
			if (subtreeCost < entry.mScalars.Count)
				continue;
			for (let child in subtrees[index])
			{
				if (mTransformedToGatherNodes.TryGetValue(mTree[child], let gatherCost))
				{
					subtreeCost -= subtreeCosts[child];
					subtreeCost += gatherCost;
				}
			}
			if ((subtreeCost < 0) || (subtreeCost < entry.mScalars.Count))
				continue;
			let gatherCost = GetConservativeGatherCost(entry);
			// Erase subtree if it is non-profitable.
			if (!(subtreeCost > gatherCost))
				continue;
			// If the remaining tree is just a buildvector - exit, it will cause enless attempts to vectorize.
			if (root.HasOpcode(.InsertElement) && (index == 1))
				return .Invalid;
			if (entry.mUserTreeIndex.IsValid)
				mTransformedToGatherNodes.TryAdd(entry, gatherCost);
			else
			{
				mDeletedNodes.Add(entry);
				mTransformedToGatherNodes.Remove(entry);
			}
			nodesCosts.Remove(entry);
			for (let child in subtrees[index])
			{
				mDeletedNodes.Add(mTree[child]);
				mTransformedToGatherNodes.Remove(mTree[child]);
				nodesCosts.Remove(mTree[child]);
			}
			isChanged = true;
		}
		if (!isChanged)
			return subtreeCosts[0];
		for (let entry in mTree)
		{
			if ((!entry.mUserTreeIndex.IsValid && mTransformedToGatherNodes.ContainsKey(entry)) || mDeletedNodes.Contains(entry) ||
				nodesCosts.ContainsKey(entry))
				continue;
			nodesCosts.TryAdd(entry, GetEntryCost(entry, vectorizedVals, checkedExtracts));
		}
		InstructionCost newCost = 0;
		for (let entryCost in nodesCosts.Values)
			newCost += entryCost;
		if (newCost >= cost)
		{
			mDeletedNodes.Clear();
			mTransformedToGatherNodes.Clear();
			newCost = cost;
		}
		return newCost;
	}

	/// The costs of the extracts for the external uses, and the choice between these and clones of the scalars.
	class ExternalUsesCost
	{
		const TargetCostKind cKind = .RecipThroughput;

		BoUpSLP mR;
		public InstructionCost mCost = 0;
		public List<ShuffledInsertData<TreeEntry>> mShuffledInserts = new .() ~ DeleteContainerAndItems!(_);
		public List<APInt> mDemandedElements = new .() ~ delete _;
		HashSet<Value> mUsedInserts = new .() ~ delete _;
		HashSet<SLPKey> mVectorCasts = new .() ~ delete _;
		/// The first use of the value in the list, without phis in loops.
		Dictionary<Value, int> mValueToUse ~ delete _;
		Dictionary<TreeEntry, HashSet<Value>> mExtracts = new .() ~ DeleteDictionaryAndValues!(_);
		SetVector<Value> mScalarOpsFromCasts = new .() ~ delete _;

		public this(BoUpSLP r)
		{
			mR = r;
		}

		/// The user is an insertion of the scalar: tries to detect it as a final shuffled/identity match instead of an extract. False if it is not a
		/// part of a buildvector.
		bool AddInsert(ExternalUser external, Instruction insert)
		{
			let type = insert.mType;
			if (!type.IsFixedVector)
				return false;
			if (!mUsedInserts.Add(insert))
				return true;
			let insertIndex = GetElementIndex(insert);
			if (!insertIndex.HasValue)
				return false;
			ShuffledInsertData<TreeEntry> data = null;
			int position = 0;
			for (; position < mShuffledInserts.Count; position++)
			{
				// Checks if 2 insertelements are from the same buildvector.
				if (AreTwoInsertFromSameBuildVector(insert, mShuffledInserts[position].mInserts[0], scope (inst) =>
					{
						let vector = inst.GetOperand(0);
						return (mR.IsVectorized(inst) && !mR.IsVectorized(vector)) ? null : vector;
					}))
				{
					data = mShuffledInserts[position];
					break;
				}
			}
			if (data == null)
			{
				data = new .();
				mShuffledInserts.Add(data);
				data.mInserts.Add(insert);
				mDemandedElements.Add(APInt.Zero((.)type.NumElements));
				if (mR.mMinBWs.TryGetValue(external.mE, let width))
				{
					if (mVectorCasts.Add(.(external.mE, 0, type.ElementType)))
					{
						let opcode = ((int)mR.mLayout.SizeInBits(type.ElementType) < width.bits) ? Opcode.Trunc : width.isSigned ? Opcode.SExt : Opcode.ZExt;
						mR.mInsertCastsCost += mR.mTarget.GetCastInstrCost(opcode, type, GetWidenedType(type.mContext.GetInt(width.bits), (.)type.NumElements), .None,
							cKind);
					}
				}
			}
			else if (IsFirstInsertElement(insert, data.mInserts[0]))
				data.mInserts[0] = insert;
			let mask = data.MaskOf(external.mE);
			if (mask.IsEmpty)
				FillMask(mask, (.)type.NumElements);
			mask[insertIndex.Value] = (.)external.mLane;
			mDemandedElements[position].SetBit(insertIndex.Value);
			return true;
		}

		/// Checks if the user of the external scalar is phi in loop body.
		bool IsPhiInLoop(ExternalUser external)
		{
			let phi = external.mUser as PHINode;
			if (phi == null)
				return false;
			let block = ((Instruction)external.mScalar).mParent;
			let loop = mR.mLoops.GetLoop(phi.mParent);
			return (loop != null) && ((phi.mParent == block) || (loop == mR.mLoops.GetLoop(block)));
		}

		bool IsOperandScalar(Value value)
		{
			if (mR.IsVectorized(value))
				return mValueToUse.ContainsKey(value);
			// Some extractelements might be not vectorized, but transformed into shuffle and removed from the function, consider it here.
			return !IsExtractElement(value) || !value.HasOneUse || !mR.mMustGather.Contains(value);
		}

		bool AreOperandsScalar(Instruction inst)
		{
			for (let operand in inst.Operands)
			{
				if (!IsOperandScalar(operand))
					return false;
			}
			return true;
		}

		/// Replace all uses to avoid compiler crash.
		void ForgetUsersOfOperands(Instruction inst)
		{
			for (let operand in inst.Operands)
			{
				if (mValueToUse.TryGetValue(operand, let index))
				{
					var external = mR.mExternalUses[index];
					external.mUser = null;
					mR.mExternalUses[index] = external;
				}
			}
		}

		int CountUsed(TreeEntry entry)
		{
			int count = 0;
			for (let value in entry.mScalars)
			{
				if (mValueToUse.ContainsKey(value))
					count++;
			}
			return count;
		}

		/// The user is the phi node from the same block as the root phis, currently vectorized.
		bool HasOnlyPhiUsers(Instruction inst)
		{
			let root = mR.mTree[0];
			if (!root.HasOpcode(.PHI) || inst.HasNUsesOrMore(cUsesLimit))
				return false;
			for (let use in inst.Uses)
			{
				let phi = use.mUser as PHINode;
				if (((phi == null) || (phi.mParent != root.MainOp.mParent)) && !mR.IsVectorized(use.mUser))
					return false;
			}
			return true;
		}

		/// Leaves the scalar instructions as is if they are cheaper than extracts.
		void TryKeepScalar(ExternalUser external, ref InstructionCost extraCost)
		{
			let entry = external.mE;
			if (mValueToUse == null)
			{
				mValueToUse = new .();
				for (let other in mR.mExternalUses)
				{
					// Ignore phis in loops.
					if (!IsPhiInLoop(other))
						mValueToUse.TryAdd(other.mScalar, @other.Index);
				}
			}
			// Can use original instruction, if no operands vectorized or they are marked as externally used already.
			let inst = (Instruction)external.mScalar;
			var scalarCost = mR.InstructionCostOf(inst, cKind);
			bool canBeUsed = AreOperandsScalar(inst);
			bool isCast = false;
			if (!canBeUsed && inst.IsCast)
			{
				let operand = inst.GetOperand(0) as Instruction;
				if ((operand != null) && AreOperandsScalar(operand))
				{
					InstructionCost operandCost = (mR.IsVectorized(operand) && !mValueToUse.ContainsKey(operand)) ? mR.InstructionCostOf(operand, cKind) : 0;
					if (scalarCost + operandCost <= extraCost)
					{
						canBeUsed = isCast = true;
						scalarCost += operandCost;
					}
				}
			}
			if (!canBeUsed)
				return;
			bool keepScalar = scalarCost <= extraCost;
			// Try to keep original scalar if the user is the phi node from the same block as the root phis, currently vectorized. It allows to keep better
			// ordering info of PHIs, being vectorized currently.
			if ((keepScalar || ((scalarCost - extraCost <= TargetTransformInfo.cBasic) && (mR.mTree[0].mScalars.Count > 2))) && HasOnlyPhiUsers(inst) &&
				(CountUsed(entry) <= 2))
				keepScalar = true;
			else if (keepScalar && (scalarCost != TargetTransformInfo.cFree) && (extraCost - scalarCost <= TargetTransformInfo.cBasic) &&
				(!mR.mGatheredLoadsEntriesFirst.HasValue || (entry.mIdx < mR.mGatheredLoadsEntriesFirst.Value)))
			{
				var count = CountUsed(entry);
				if (mExtracts.TryGetValue(entry, let extracts))
					count -= extracts.Count;
				// Keep original scalar if number of externally used instructions in the same entry is not power of 2. It may help to do some extra
				// vectorization for now.
				keepScalar = (count == 0) || (count == 1) || !IsPowerOf2(count);
			}
			if (!keepScalar)
				return;
			mR.mExternalUsesAsOriginalScalar.Add(inst);
			ForgetUsersOfOperands(inst);
			extraCost = scalarCost;
			if (!IsPhiInLoop(external))
			{
				if (!mExtracts.TryGetValue(entry, var extracts))
					mExtracts[entry] = extracts = new .();
				extracts.Add(inst);
			}
			if (isCast)
			{
				mScalarOpsFromCasts.Add(inst.GetOperand(0));
				// Update the users of the operands of the cast operand to avoid compiler crash.
				ForgetUsersOfOperands((Instruction)inst.GetOperand(0));
			}
		}

		public void Calculate()
		{
			let checkedUsers = scope HashSet<SLPKey>();
			let calculated = scope HashSet<Value>();
			let count = mR.mExternalUses.Count;
			for (int i < count)
			{
				// Uses by ephemeral values are free (because the ephemeral value will be removed prior to code generation, and so the extraction will be
				// removed as well).
				let external = mR.mExternalUses[i];
				let scalar = external.mScalar;
				let user = external.mUser as Instruction;
				if ((user != null) && mR.mEphValues.Contains(user))
					continue;
				// Check if the scalar for the given user or all users is accounted already.
				if (!checkedUsers.Add(.(scalar, 0, user)) || ((user != null) && checkedUsers.Contains(.(scalar, 0, null))))
					continue;
				// Used in unreachable blocks or in EH pads (rarely executed) or is terminated with unreachable instruction.
				let block = user?.mParent;
				if ((block != null) && (!mR.mDominators.IsReachable(block) || block.IsEHPad || (block.Terminator?.mOpcode == .Unreachable)))
					continue;
				// We only add extract cost once for the same scalar.
				let isInsert = IsOpcode(user, .InsertElement);
				if (!isInsert && !calculated.Add(scalar))
					continue;
				// No extract cost for vector "scalar" if REVEC is disabled
				if (!mR.mOptions.mReVec && scalar.mType.IsFixedVector)
					continue;
				// If found user is an insertelement, do not calculate extract cost but try to detect it as a final shuffled/identity match.
				if (isInsert && (user.GetOperand(1) == scalar) && AddInsert(external, user))
					continue;
				// If we plan to rewrite the tree in a smaller type, we will need to sign extend the extracted value back to the original type. Here, we
				// account for the extract and the added cost of the sign extend if needed.
				InstructionCost extraCost;
				let type = scalar.mType;
				let entry = external.mE;
				if (mR.mMinBWs.TryGetValue(entry, let width))
				{
					IRType narrow = type.mContext.GetInt(width.bits);
					if (type.IsFixedVector)
						narrow = GetWidenedType(narrow, (.)type.NumElements);
					let extend = ValueTracking.IsKnownNonNegative(scalar, .(mR.mLayout)) ? Opcode.ZExt : Opcode.SExt;
					extraCost = mR.ExtractWithExtendCost(extend, type, GetWidenedType(narrow, entry.VectorFactor), external.mLane);
				}
				else
					extraCost = mR.VectorInstrCost(type, .ExtractElement, GetWidenedType(type, entry.VectorFactor), cKind, external.mLane);
				if ((entry.mIdx != 0) || (entry.Opcode == .GetElementPtr) || (entry.Opcode == .Load))
					TryKeepScalar(external, ref extraCost);
				mCost += extraCost;
			}
			// Insert externals for extract of operands of casts to be emitted as scalars instead of extractelement.
			for (let value in mScalarOpsFromCasts)
			{
				mR.mExternalUsesAsOriginalScalar.Add(value);
				for (let entry in mR.GetTreeEntries(value))
				{
					if (!mR.IsRemovedNode(entry))
					{
						mR.mExternalUses.Add(.(value, null, entry, entry.FindLaneForValue(value)));
						break;
					}
				}
			}
		}
	}

	/// The cost of the casts in front of insertions, which getTreeCost adds to the total before anything else.
	InstructionCost mInsertCastsCost = 0;

	static bool HasLargeIndex(Span<int32> mask)
	{
		for (let element in mask)
		{
			if (element >= mask.Length)
				return true;
		}
		return false;
	}

	/// The mask that only moves the elements that the other one reads to their place.
	static void GetResizeMask(Span<int32> mask, List<int32> result)
	{
		FillMask(result, mask.Length);
		for (let element in mask)
		{
			if (element != cPoison)
				result[element] = element;
		}
	}

	/// The cost of the reshuffled vectors that replace a buildvector.
	InstructionCost GetShuffledInsertCost(ShuffledInsertData<TreeEntry> data, APInt demanded)
	{
		let costs = scope InstructionCost[1];
		costs[0] = 0;
		let vf = scope int[1];
		IRType TypeOf(TreeEntry entry, int count) => GetWidenedType(entry.MainOp.mType, count);
		PerformExtractsShuffleAction<TreeEntry>(data.mValueMasks, data.mInserts[0].GetOperand(0), scope (entry) => entry.VectorFactor,
			scope (entry, mask, forSingleMask) =>
			{
				let hasLargeIndex = HasLargeIndex(mask);
				let count = entry.VectorFactor;
				if (((mask.Length == count) || !hasLargeIndex) && ShuffleVectorInst.IsIdentityMask(mask, mask.Length))
					return (entry, false);
				if (hasLargeIndex)
				{
					let original = scope List<int32>();
					FillMask(original, count);
					for (int i < Math.Min(mask.Length, count))
						original[i] = mask[i];
					costs[0] += ShuffleCost(.PermuteSingleSrc, TypeOf(entry, count), original);
					return (entry, true);
				}
				if (!forSingleMask)
				{
					let resizeMask = scope List<int32>();
					GetResizeMask(mask, resizeMask);
					if (!ShuffleVectorInst.IsIdentityMask(resizeMask, mask.Length))
						costs[0] += ShuffleCost(.PermuteSingleSrc, TypeOf(entry, count), resizeMask);
				}
				return (entry, false);
			},
			scope (mask, entries) =>
			{
				let first = entries[0], last = entries[entries.Length - 1];
				if (entries.Length == 1)
				{
					if (vf[0] == 0)
						vf[0] = first.VectorFactor;
					bool isIdentity = ShuffleVectorInst.IsIdentityMask(mask, vf[0]);
					if (!isIdentity)
					{
						isIdentity = true;
						for (int i < mask.Length)
							isIdentity &= (mask[i] == cPoison) || ((i < vf[0]) && (mask[i] == i));
					}
					if (!isIdentity)
						costs[0] += ShuffleCost(.PermuteSingleSrc, GetWidenedType(last.mScalars[0].mType, vf[0]), mask);
				}
				else
				{
					if (vf[0] == 0)
						vf[0] = ((first != null) && (first.VectorFactor == last.VectorFactor)) ? first.VectorFactor : mask.Length;
					costs[0] += ShuffleCost(.PermuteTwoSrc, GetWidenedType(last.mScalars[0].mType, vf[0]), mask);
				}
				vf[0] = mask.Length;
				return last;
			});
		return costs[0] - mTarget.GetScalarizationOverhead(data.mInserts[0].mType, demanded, true, false, .RecipThroughput);
	}

	/// The cost for reduced value resize (if required).
	InstructionCost GetReductionResizeCost()
	{
		let root = mTree[0];
		if (!mMinBWs.TryGetValue(root, let width))
			return 0;
		if ((mReductionBitWidth == 0) || (width.bits == mReductionBitWidth))
			return 0;
		var opcode = Opcode.Trunc;
		if (width.bits < mReductionBitWidth)
		{
			// Handled by getExtendedReductionCost.
			bool isArithmetic = true;
			for (let value in mUserIgnoreList)
			{
				let used = OpcodeOf(value);
				isArithmetic &= (used == .Add) || (used == .FAdd) || (used == .Mul) || (used == .FMul) || (used == .And) || (used == .Or) || (used == .Xor);
			}
			if (isArithmetic)
				return 0;
			opcode = width.isSigned ? .SExt : .ZExt;
		}
		let context = mFunc.Context;
		var hint = GetCastContextHint(root);
		if ((root.Opcode == .SExt) || (root.Opcode == .ZExt) || (root.Opcode == .Trunc))
			hint = GetCastContextHint(GetOperandEntry(root, 0));
		return mTarget.GetCastInstrCost(opcode, GetWidenedType(context.GetInt(mReductionBitWidth), root.VectorFactor),
			GetWidenedType(context.GetInt(width.bits), root.VectorFactor), hint, .RecipThroughput);
	}

	/// The vectorization cost of the subtree that starts at the root. Negative numbers mean that this is profitable.
	public InstructionCost GetTreeCost(InstructionCost treeCost, Span<Value> vectorizedVals = default, InstructionCost reductionCost = 0)
	{
		var cost = treeCost + reductionCost;
		let threshold = mOptions.CostThreshold;
		if (cost >= -threshold)
		{
			bool hasInsert = false;
			for (let external in mExternalUses)
				hasInsert |= (external.mUser != null) && IsOpcode(external.mUser, .InsertElement);
			if (!hasInsert)
				return cost;
		}
		mInsertCastsCost = 0;
		let external = scope ExternalUsesCost(this);
		external.Calculate();
		cost += mInsertCastsCost;
		// Add reduced value cost, if resized.
		let root = mTree[0];
		if (!vectorizedVals.IsEmpty && mMinBWs.TryGetValue(root, let width))
		{
			let type = root.mScalars[0].mType;
			let size = (int)mLayout.SizeInBits(type.ScalarType);
			let sourceSize = (mReductionBitWidth == 0) ? width.bits : mReductionBitWidth;
			if (size != sourceSize)
			{
				let opcode = (size > sourceSize) ? (width.isSigned ? Opcode.SExt : Opcode.ZExt) : Opcode.Trunc;
				IRType sourceType = type.mContext.GetInt(sourceSize);
				if (type.IsFixedVector)
					sourceType = GetWidenedType(sourceType, (.)type.NumElements);
				cost += mTarget.GetCastInstrCost(opcode, type, sourceType, .None, .RecipThroughput);
			}
		}
		// Buildvector with externally used scalars, which should remain as scalars, should not be vectorized, the compiler may hang.
		if ((threshold < 0) && (mTree.Count > 1) && IsOpcode(root.mScalars[0], .InsertElement) && mTree[1].HasState && (mTree[1].mState == .Vectorize))
		{
			bool areAllKept = true;
			for (let value in mTree[1].mScalars)
				areAllKept &= mExternalUsesAsOriginalScalar.Contains(value);
			if (areAllKept)
				return .Invalid;
		}
		cost += external.mCost;
		// Calculate the cost of the reshuffled vectors, if any.
		for (int i < external.mShuffledInserts.Count)
			cost += GetShuffledInsertCost(external.mShuffledInserts[i], external.mDemandedElements[i]);
		cost += GetReductionResizeCost();
		if (cost < -threshold)
			cost += GetSpillCost();
		return cost;
	}
}
