// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::gather, ShuffleInstructionBuilder and processBuildVector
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
	/// The place where instructions are inserted, and their source location.
	struct SavedPoint
	{
		TargetBuilder mBuilder;
		BasicBlock mBlock;
		Instruction mBefore;
		bool mAtHead;
		MDNode mLocation;

		public this(TargetBuilder builder)
		{
			mBuilder = builder;
			mBlock = builder.mBlock;
			mBefore = builder.mBefore;
			mAtHead = builder.mAtHead;
			mLocation = builder.mLocation;
		}

		public void Restore()
		{
			mBuilder.mBlock = mBlock;
			mBuilder.mBefore = mBefore;
			mBuilder.mAtHead = mAtHead;
			mBuilder.mLocation = mLocation;
		}
	}

	/// Remembers an instruction that gathers, shuffles or extracts, for the final cleanup.
	void AddGatherInstruction(Value value)
	{
		if (let inst = value as Instruction)
		{
			mGatherShuffleExtractSeq.Add(inst);
			mCSEBlocks.Add(inst.mParent);
		}
	}

	/// Set the builder insert point to one after the last instruction in the bundle.
	void SetInsertPointAfterBundle(TreeEntry entry)
	{
		let last = GetLastInstructionInBundle(entry);
		let block = last.mParent;
		let isPhi = last is PHINode;
		// If the instruction is PHI, set the insert point after all the PHIs.
		var point = last;
		if (isPhi)
		{
			point = block.FirstNonPHI;
			if ((point != null) && (point is LandingPadInst))
				point = point.mNext;
		}
		if (isPhi || (!entry.IsGather && (entry.mState != .SplitVectorize) && (entry.mDoesNotNeedToSchedule ||
			(entry.HasCopyableElements && !entry.IsCopyableElement(last) && IsUsedOutsideBlock(last)))) ||
			(mGatheredLoadsEntriesFirst.HasValue && (entry.mIdx >= mGatheredLoadsEntriesFirst.Value) && !entry.IsGather && (entry.Opcode == .Load)))
			mBuilder.SetInsertPoint(block, point);
		else
		{
			// Set the insertion point after the last instruction in the bundle. It is marked by an instruction that is deleted at the end, which keeps
			// the order of what is inserted there.
			if (!mLastInstructionToPos.TryGetValue(last, var marker))
			{
				mBuilder.SetInsertPoint(block, last.mNext);
				let pointer = mFunc.Context.GetPointer(0);
				marker = mBuilder.CreateLoad(pointer, PoisonValue.Get(pointer));
				EraseInstruction(marker);
				mLastInstructionToPos[last] = marker;
			}
			mBuilder.SetInsertPoint(block, marker);
		}
		// Set the debug location to the main instruction.
		mBuilder.mLocation = entry.MainOp.DebugLoc;
	}

	bool IsInsertedLate(Instruction inst, Value root, Loop loop)
	{
		let block = mBuilder.mBlock;
		let visited = scope HashSet<BasicBlock>();
		var current = block;
		while ((current != null) && (current != inst.mParent) && visited.Add(current))
			current = current.SinglePredecessor;
		if ((current != null) && (current == inst.mParent))
			return true;
		return IsVectorized(inst) || ((loop != null) && ((root == null) || loop.IsInvariant(root)) && loop.Contains(inst.mParent));
	}

	Value CreateInsertElement(Value vector, Value value, int position, IRType type)
	{
		var scalar = value;
		if (value.mType != type)
		{
			var source = value;
			if (IsOpcode(value, .SExt) || IsOpcode(value, .ZExt))
			{
				let operand = ((Instruction)value).GetOperand(0);
				let inst = operand as Instruction;
				if ((inst == null) || !(IsDeleted(inst) || IsVectorized(inst)))
					source = operand;
			}
			scalar = mBuilder.CreateIntCast(source, type, !ValueTracking.IsKnownNonNegative(value, .(mLayout)));
		}
		Value result;
		if (scalar.mType.IsFixedVector)
			result = CreateInsertVector(mBuilder, vector, scalar, position * (.)scalar.mType.NumElements);
		else
			result = mBuilder.CreateInsertElement(vector, scalar, mBuilder.GetInt32(position));
		var insert = result as Instruction;
		if (insert == null)
			return result;
		AddGatherInstruction(insert);
		// Add to our 'need-to-extract' list.
		if (!(value is Instruction))
			return result;
		for (let entry in GetTreeEntries(value))
		{
			if (IsRemovedNode(entry))
				continue;
			// Find which lane we need to extract.
			User user = null;
			if (scalar != value)
				user = scalar as Instruction;
			else
			{
				if (value.mType.IsVector)
				{
					let shuffle = insert as ShuffleVectorInst;
					if ((shuffle != null) && (shuffle.GetOperand(0) != value) && (shuffle.GetOperand(1) != value))
					{
						// Find shufflevector, caused by resize.
						insert = null;
						for (int i < 2)
						{
							let operand = shuffle.GetOperand(i) as ShuffleVectorInst;
							if ((insert == null) && (operand != null) && ((operand.GetOperand(0) == value) || (operand.GetOperand(1) == value)))
								insert = operand;
						}
					}
				}
				user = insert;
			}
			if (user != null)
				mExternalUses.Add(.(value, user, entry, entry.FindLaneForValue(value)));
			break;
		}
		return result;
	}

	/// A vector with these values, based on the root if there is one.
	Value GatherValues(List<Value> values, Value originalRoot, IRType scalarType, ShuffleGenerator createShuffle)
	{
		// List of instructions/lanes from current block and/or the blocks which are part of the current loop. These instructions will be inserted at
		// the end to make it possible to optimize loops and hoist invariant instructions out of the loops body with better chances for success.
		let postponed = scope List<int>();
		let loop = mLoops.GetLoop(mBuilder.mBlock);
		let count = values.Count;
		for (int i < count)
		{
			let inst = values[i] as Instruction;
			if ((inst != null) && IsInsertedLate(inst, originalRoot, loop))
				postponed.Add(i);
		}
		let type = GetWidenedType(scalarType, count);
		Value vector = PoisonValue.Get(type);
		let nonConstants = scope List<int>();
		let mask = scope List<int32>();
		Iota(mask, count);
		var root = originalRoot;
		if (let shuffle = root as ShuffleVectorInst)
		{
			if ((shuffle.GetOperand(1) is PoisonValue) && (shuffle.GetOperand(0).mType == type))
			{
				root = shuffle.GetOperand(0);
				Assign(mask, shuffle.mMask);
			}
		}
		// Insert constant values at first.
		for (int i < count)
		{
			if (postponed.Contains(i))
				continue;
			if (!IsConstant(values[i]))
			{
				nonConstants.Add(i);
				continue;
			}
			if (values[i] is PoisonValue)
				continue;
			vector = CreateInsertElement(vector, values[i], i, scalarType);
			mask[i] = (.)(i + count);
		}
		if (root != null)
		{
			if (vector is PoisonValue)
				vector = originalRoot;
			else
			{
				vector = createShuffle(root, vector, mask);
				let inst = originalRoot as Instruction;
				if ((inst != null) && !inst.HasUses)
				{
					bool isVector = false;
					for (let entry in mTree)
						isVector |= entry.VectorizedValue == inst;
					if (!isVector)
						EraseInstruction(inst);
				}
			}
		}
		// Insert non-constant values.
		for (let i in nonConstants)
			vector = CreateInsertElement(vector, values[i], i, scalarType);
		// Append instructions, which are/may be part of the loop, in the end to make it possible to hoist non-loop-based instructions.
		for (let i in postponed)
			vector = CreateInsertElement(vector, values[i], i, scalarType);
		return vector;
	}

	/// Merges shuffle masks and emits final shuffle instruction, if required. It supports shuffling of 2 input vectors. It implements lazy
	/// shuffles emission, when the actual shuffle instruction is generated only if this is actually required. Otherwise, the shuffle instruction
	/// emission is delayed till the end of the process, to reduce the number of emitted instructions and further analysis/transformations.
	/// The class also will look through the previously emitted shuffle instructions and properly mark indices in mask as undef.
	/// If 2 operands are of different size, the smallest one will be resized and the mask recalculated properly.
	class ShuffleInstructionBuilder : GatherBuilder<Value>
	{
		/// List of operands for the shuffle vector instruction. It hold at max 2 operands, if the 3rd is going to be added, the first 2 are combined
		/// into shuffle with the common mask, the first operand sets to be the resulting shuffle and the second operand sets to be the newly added
		/// operand. The common mask is transformed in the proper way after that.
		List<Value> mInVectors = new .() ~ delete _;
		TargetBuilder mBuilder;

		public this(BoUpSLP r, IRType scalarType) : base(r, scalarType)
		{
			mBuilder = r.mBuilder;
		}

		protected override Value BuildShuffle(Value first, Value second, Span<int32> mask)
		{
			var v1 = first, v2 = second;
			if (v1.mType != v2.mType)
			{
				if (v2.mType.ElementType.BitWidth < v1.mType.ElementType.BitWidth)
					v2 = mBuilder.CreateIntCast(v2, v1.mType, !ValueTracking.IsKnownNonNegative(v2, .(mR.mLayout)));
				else
					v1 = mBuilder.CreateIntCast(v1, v2.mType, !ValueTracking.IsKnownNonNegative(v1, .(mR.mLayout)));
			}
			let vector = mBuilder.CreateShuffleVector(v1, v2, mask);
			mR.AddGatherInstruction(vector);
			return vector;
		}

		/// Creates permutation of the single vector operand with the given mask, if it is not identity mask.
		protected override Value BuildShuffle(Value v1, Span<int32> mask)
		{
			if (mask.IsEmpty || ((mask.Length == (.)v1.mType.NumElements) && ShuffleVectorInst.IsIdentityMask(mask, mask.Length)))
				return v1;
			let vector = mBuilder.CreateShuffleVector(v1, mask);
			mR.AddGatherInstruction(vector);
			return vector;
		}

		protected override Value BuildIdentity(Value vector) => vector;
		protected override Value BuildPoison(IRType type, int vf) => PoisonValue.Get(GetWidenedType(type, vf));

		/// Resizes 2 input vector to match the sizes, if the they are not equal yet. The smallest vector is resized to the size of the larger vector.
		protected override void ResizeToMatch(ref Value v1, ref Value v2)
		{
			if (v1.mType == v2.mType)
				return;
			let vf1 = (int)v1.mType.NumElements, vf2 = (int)v2.mType.NumElements;
			let mask = scope List<int32>();
			FillMask(mask, Math.Max(vf1, vf2));
			for (int i < Math.Min(vf1, vf2))
				mask[i] = (.)i;
			let resized = mBuilder.CreateShuffleVector((vf1 <= vf2) ? v1 : v2, mask);
			mR.AddGatherInstruction(resized);
			if (vf1 <= vf2)
				v1 = resized;
			else
				v2 = resized;
		}

		public Value CreateShuffle(Value v1, Value v2, Span<int32> mask) => CreateBaseShuffle(v1, v2, mask);

		/// Cast value to the vector type with the same number of elements, but the base type of this builder.
		Value CastToScalarTyElem(Value value, bool? isSigned = null)
		{
			let element = mScalarType.ScalarType;
			if (value.mType.ElementType == element)
				return value;
			return mBuilder.CreateIntCast(value, element.mContext.GetVector(element, value.mType.NumElements),
				isSigned ?? !ValueTracking.IsKnownNonNegative(value, .(mR.mLayout)));
		}

		Value GetVectorizedValue(TreeEntry entry)
		{
			let vector = entry.VectorizedValue;
			if (!vector.mType.IsIntOrIntVector)
				return vector;
			bool isSigned = false;
			for (let value in entry.mScalars)
				isSigned |= !(value is PoisonValue) && !ValueTracking.IsKnownNonNegative(value, .(mR.mLayout));
			return CastToScalarTyElem(vector, isSigned);
		}

		/// The value, or what it was vectorized into.
		Value VectorOf(Value value)
		{
			let entries = mR.GetTreeEntries(value);
			return entries.IsEmpty ? value : entries[0].VectorizedValue;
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

		/// The extract is used by something that stays.
		bool IsExtractKept(TreeEntry entry, List<Value> values, Instruction extract, int numParts)
		{
			let user = entry.mUserTreeIndex;
			if (!extract.HasOneUse || mR.mExternalUsesAsOriginalScalar.Contains(extract) || (user.IsValid && (user.mEdgeIdx == cPartEdge) &&
				!mR.IsVectorized(extract) && (CountOf(entry.mScalars, extract) != CountOf(user.mUserTE.mScalars, extract))) ||
				((numParts != 1) && (CountOf(values, extract) > 1)))
				return true;
			for (let use in extract.Uses)
			{
				let entries = mR.GetTreeEntries(use.mUser);
				if ((entries.Length != 1) || mR.IsRemovedNode(entries[0]))
					return true;
				if ((use.mUser is GetElementPtrInst) && !mR.AreAllUsersVectorized((Instruction)use.mUser))
					return true;
				int count = 0;
				for (let other in mR.mTree)
				{
					if (other.mUserTreeIndex.mUserTE == entries[0])
						count++;
				}
				if (count != 1)
					return true;
			}
			return false;
		}

		static void TransformToIdentity(Span<int32> mask)
		{
			for (int i < mask.Length)
			{
				if (mask[i] != cPoison)
					mask[i] = (.)i;
			}
		}

		/// Adjusts extractelements after reusing them.
		public override Value AdjustExtracts(TreeEntry entry, List<int32> mask, List<ShuffleKind?> shuffleKinds, int numParts, out bool useVecBaseAsInput)
		{
			useVecBaseAsInput = false;
			let uniqueBases = scope HashSet<Value>();
			Value vecBase = null;
			let values = scope List<Value>();
			Assign(values, entry.mScalars);
			if (!entry.mReorderIndices.IsEmpty)
			{
				let reorderMask = scope List<int32>();
				Assign(reorderMask, entry.mReorderIndices);
				ReorderScalars(values, reorderMask);
			}
			for (int i < mask.Count)
			{
				if (mask[i] == cPoison)
					continue;
				let extract = (Instruction)values[i];
				vecBase = VectorOf(extract.GetOperand(0));
				uniqueBases.Add(vecBase);
				// If the only one use is vectorized - can delete the extractelement itself.
				if (!IsExtractKept(entry, values, extract, numParts))
					mR.EraseInstruction(extract);
			}
			if ((numParts == 1) || (uniqueBases.Count == 1))
				return CastToScalarTyElem(vecBase);
			useVecBaseAsInput = true;
			// Perform multi-register vector shuffle, joining them into a single virtual long vector. Need to shuffle each part independently and then
			// insert all this parts into a long virtual vector register, forming the original vector.
			Value vector = null;
			let vecMask = scope List<int32>();
			FillMask(vecMask, mask.Count);
			let sliceSize = GetPartNumElems(values.Count, numParts);
			for (int part < numParts)
			{
				let start = part * sliceSize;
				let limit = GetNumElems(values.Count, sliceSize, part);
				let subMask = ((Span<int32>)mask).Slice(start, limit);
				int vf = 0;
				for (int i < limit)
				{
					if (subMask[i] != cPoison)
						vf = Math.Max(vf, (int)VectorOf(((Instruction)values[start + i]).GetOperand(0)).mType.NumElements);
				}
				Value base0 = null, base1 = null;
				for (int i < limit)
				{
					if (subMask[i] == cPoison)
						continue;
					let source = CastToScalarTyElem(VectorOf(((Instruction)values[start + i]).GetOperand(0)));
					if (subMask[i] / vf == 0)
						base0 = source;
					else
						base1 = source;
				}
				if (base0 == null)
					continue;
				var subVector = base0;
				if (base1 != null)
				{
					subVector = CreateShuffle(base0, base1, subMask);
					TransformToIdentity(subMask);
				}
				if (vector == null)
				{
					vector = subVector;
					for (int i < limit)
						vecMask[start + i] = subMask[i];
					continue;
				}
				let newVF = Math.Max((int)vector.mType.NumElements, (int)subVector.mType.NumElements);
				// Adjust the mask of the part.
				for (int i < limit)
				{
					if (subMask[i] != cPoison)
						subMask[i] += (.)newVF;
					vecMask[start + i] = subMask[i];
				}
				vector = CreateShuffle(vector, subVector, vecMask);
				TransformToIdentity(vecMask);
			}
			Assign(mask, vecMask);
			return vector;
		}

		public override bool NeedToDelay(TreeEntry entry, List<List<TreeEntry>> dependencies, out Value result)
		{
			result = null;
			// No need to delay emission if all deps are ready.
			bool isReady = true;
			for (let list in dependencies)
			{
				for (let dependency in list)
					isReady &= dependency.VectorizedValue != null;
			}
			if (isReady)
				return false;
			// Postpone gather emission, will be emitted after the end of the process to keep correct order.
			result = mBuilder.CreateLoad(GetWidenedType(mScalarType, entry.VectorFactor), PoisonValue.Get(mR.mFunc.Context.GetPointer(0)));
			return true;
		}

		public override void ResetForSameNode()
		{
			mCommonMask.Clear();
			mInVectors.Clear();
		}

		public override void Add(TreeEntry e1, TreeEntry e2, Span<int32> mask)
		{
			let v1 = GetVectorizedValue(e1);
			Add(v1, GetVectorizedValue(e2), mask);
		}

		public override void Add(TreeEntry e1, Span<int32> mask) => Add(GetVectorizedValue(e1), mask);

		/// Combines the vectors that are there if there are two, or the one that has to change its size.
		Value CombineInputs(int count)
		{
			var vector = mInVectors[0];
			if ((mInVectors.Count != 2) && ((int)vector.mType.NumElements == count))
				return vector;
			vector = CreateShuffle(vector, (mInVectors.Count == 2) ? mInVectors[1] : null, mCommonMask);
			TransformMaskAfterShuffle(mCommonMask, mCommonMask);
			return vector;
		}

		void SetInputs(Value v1, Value v2)
		{
			mInVectors.Clear();
			mInVectors.Add(v1);
			mInVectors.Add(v2);
		}

		public override void Add(Value first, Value second, Span<int32> mask)
		{
			let v1 = CastToScalarTyElem(first);
			let v2 = CastToScalarTyElem(second);
			if (mInVectors.IsEmpty)
			{
				SetInputs(v1, v2);
				Assign(mCommonMask, mask);
				return;
			}
			let vector = CombineInputs(mask.Length);
			let added = CreateShuffle(v1, v2, mask);
			let vf = Math.Max(GetVF(added), GetVF(vector));
			for (int i < mCommonMask.Count)
			{
				if (mask[i] != cPoison)
					mCommonMask[i] = (.)(i + vf);
			}
			SetInputs(vector, added);
		}

		public override void Add(Value first, Span<int32> mask, bool forExtracts = false)
		{
			var v1 = CastToScalarTyElem(first);
			if (mInVectors.IsEmpty)
			{
				mInVectors.Add(v1);
				Assign(mCommonMask, mask);
				return;
			}
			let known = mInVectors.IndexOf(v1);
			if (known < 0)
			{
				if ((mInVectors.Count == 2) || (mInVectors[0].mType != v1.mType))
				{
					let vector = CombineInputs(mCommonMask.Count);
					let vf = Math.Max(mCommonMask.Count, mask.Length);
					for (int i < mCommonMask.Count)
					{
						if ((mCommonMask[i] == cPoison) && (mask[i] != cPoison))
							mCommonMask[i] = (.)((vector.mType != v1.mType) ? i + vf : mask[i] + GetVF(v1));
					}
					if (vector.mType != v1.mType)
						v1 = CreateShuffle(v1, null, mask);
					SetInputs(vector, v1);
					return;
				}
				// Check if second vector is required if the used elements are already used from the first one.
				for (int i < mCommonMask.Count)
				{
					if ((mask[i] != cPoison) && (mCommonMask[i] == cPoison))
					{
						mInVectors.Add(v1);
						break;
					}
				}
			}
			int vf = 0;
			for (let vector in mInVectors)
				vf = Math.Max(vf, GetVF(vector));
			for (int i < mCommonMask.Count)
			{
				if ((mask[i] != cPoison) && (mCommonMask[i] == cPoison))
					mCommonMask[i] = mask[i] + ((known == 0) ? 0 : (int32)vf);
			}
		}

		/// Adds another one input vector and the order of its elements.
		public void AddOrdered(Value v1, Span<int32> order)
		{
			let mask = scope List<int32>();
			InversePermutation(order, mask);
			Add(v1, mask);
		}

		public override Value Gather(List<Value> values, int maskVF = 0, Value root = null) =>
			mR.GatherValues(values, root, mScalarType, scope => CreateShuffle);

		public override Value CreateFreeze(Value value) => mBuilder.CreateFreeze(value);

		Value ShuffleInputs()
		{
			let vector = CreateShuffle(mInVectors[0], (mInVectors.Count == 2) ? mInVectors[1] : null, mCommonMask);
			if (mInVectors.Count == 2)
				mInVectors.PopBack();
			TransformMaskAfterShuffle(mCommonMask, mCommonMask);
			return vector;
		}

		Value CreateSubVectors(Value start, List<(TreeEntry entry, int index)> subVectors)
		{
			var vector = start;
			for (let (entry, index) in subVectors)
			{
				let value = GetVectorizedValue(entry);
				let insertIndex = index * GetNumElements(mScalarType);
				// Use scalar version of the scalar type to correctly handle shuffles for revectorization. The revectorization mode operates by the vectors,
				// but here we need to operate on the scalars, because the masks were already transformed for the vector elements and we don't need doing
				// this transformation again.
				let original = mScalarType;
				mScalarType = mScalarType.ScalarType;
				vector = CreateInsertVector(mBuilder, vector, value, insertIndex, scope => CreateShuffle);
				mScalarType = original;
				for (int i < mCommonMask.IsEmpty ? 0 : entry.VectorFactor)
					mCommonMask[index + i] = (.)(index + i);
			}
			return vector;
		}

		public override Value Finalize(Span<int32> extMask, List<(TreeEntry entry, int index)> subVectors, Span<int32> subVectorsMask, int vf = 0,
			FinalizeAction action = null)
		{
			if (action != null)
			{
				var vector = ShuffleInputs();
				let count = (int)vector.mType.NumElements;
				if (count < vf)
				{
					let resizeMask = scope List<int32>();
					FillMask(resizeMask, vf);
					for (int i < count)
						resizeMask[i] = (.)i;
					vector = CreateShuffle(vector, null, resizeMask);
				}
				action(ref vector, mCommonMask, scope => CreateShuffle);
				mInVectors[0] = vector;
			}
			if (!subVectors.IsEmpty)
			{
				var vector = ShuffleInputs();
				if (subVectorsMask.IsEmpty)
					vector = CreateSubVectors(vector, subVectors);
				else
				{
					let count = (int32)mCommonMask.Count;
					let mask = scope List<int32>();
					FillMask(mask, count);
					for (int i < subVectorsMask.Length)
						mask[i] = subVectorsMask[i];
					for (int i < count)
					{
						if (mCommonMask[i] != cPoison)
							mask[i] = mCommonMask[i] + count;
					}
					let inserted = CreateSubVectors(PoisonValue.Get(vector.mType), subVectors);
					vector = CreateShuffle(inserted, vector, mask);
					TransformMaskAfterShuffle(mCommonMask, mask);
				}
				mInVectors[0] = vector;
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
			if (mCommonMask.IsEmpty)
				return mInVectors[0];
			return CreateShuffle(mInVectors[0], (mInVectors.Count == 2) ? mInVectors[1] : null, mCommonMask);
		}
	}

	/// Builds the vector of a gather node, or estimates what this costs.
	class BuildVectorProcessor<T>
	{
		BoUpSLP mR;
		TreeEntry mE;
		IRType mScalarType;
		GatherBuilder<T> mBuilder;
		int mVF;
		bool mNeedFreeze;
		IRType mOrigScalarType, mVectorType;
		List<Value> mGathered = new .() ~ delete _;
		/// The gathered scalars before some of them are taken from other vectors.
		List<Value> mStored = new .() ~ delete _;
		List<(TreeEntry entry, int index)> mSubVectors = new .() ~ delete _;
		List<int32> mSubVectorsMask = new .() ~ delete _;
		List<int32> mReorderMask = new .() ~ delete _;
		List<int32> mMask = new .() ~ delete _;
		List<int32> mExtractMask = new .() ~ delete _;
		List<ShuffleKind?> mExtractShuffles = new .() ~ delete _;
		List<ShuffleKind?> mGatherShuffles = new .() ~ delete _;
		List<List<TreeEntry>> mEntries = new .() ~ DeleteContainerAndItems!(_);
		Value mExtractVecBase;
		bool mUseVecBaseAsInput;
		int mNumParts;
		// State of the shuffle of the gathered scalars
		bool mIsNonPoisoned = true, mIsUsedInExpr = true;
		List<Value> mNonConstants = new .() ~ delete _;

		public this(BoUpSLP r, TreeEntry entry, IRType scalarType, GatherBuilder<T> builder)
		{
			mR = r;
			mE = entry;
			mScalarType = scalarType;
			mBuilder = builder;
		}

		Value Poison => PoisonValue.Get(mOrigScalarType);
		static bool IsPlainUndef(Value value) => (value is UndefValue) && !(value is PoisonValue);
		static bool IsPlainConstant(Value value) => (value is Constant) && !(value is UndefValue);
		static bool IsNotUndef(Value value) => !(value is UndefValue);
		static bool IsNonPoisonConstant(Value value) => (value is Constant) && !(value is PoisonValue);
		bool IsNotPoison(Value value) => ValueTracking.IsGuaranteedNotToBePoison(value, mR.mAssumptions);

		bool FindReusedSplat(List<int32> mask, int inputVF, int part, int sliceSize, bool isNotPoisonous)
		{
			if (!IsSplat(mE.mScalars) || !Any(mE.mScalars, => IsPlainUndef))
				return false;
			let user = mE.mUserTreeIndex.mUserTE;
			if (user.NumOperands != 2)
				return false;
			if (!isNotPoisonous)
			{
				TreeEntry other = null;
				for (int i = user.mIdx + 1; (i < mR.mTree.Count) && (other == null); i++)
				{
					let entry = mR.mTree[i];
					if ((entry.mUserTreeIndex.mUserTE == user) && (entry.mUserTreeIndex.mEdgeIdx != mE.mUserTreeIndex.mEdgeIdx))
						other = entry;
				}
				if (other == null)
					return false;
				let scalars = scope List<Value>();
				Assign(scalars, other.mScalars);
				if (!other.mReorderIndices.IsEmpty)
				{
					InversePermutation(other.mReorderIndices, mReorderMask);
					ReorderScalars(scalars, mReorderMask);
				}
				for (int i < Math.Min(mGathered.Count, scalars.Count))
				{
					if (IsPlainUndef(mGathered[i]) && !mE.mScalars.Contains(scalars[i]))
						return false;
				}
			}
			int index = 0;
			let start = part * sliceSize, count = GetNumElems(mask.Count, sliceSize, part);
			if (((mask.Count < inputVF) && ShuffleVectorInst.IsExtractSubvectorMask(mask, inputVF, ref index) && (index == 0)) ||
				((mask.Count == inputVF) && ShuffleVectorInst.IsIdentityMask(mask, mask.Count)))
			{
				for (int i < count)
					mask[start + i] = (.)i;
			}
			else
			{
				int32 first = cPoison;
				for (let element in mask)
				{
					if (element != cPoison)
					{
						first = element;
						break;
					}
				}
				for (int i < count)
					mask[start + i] = first;
			}
			return true;
		}

		/// The value is not poison, or it is used in the same operation of the other operand already.
		bool IsSafeToBroadcast(Value value)
		{
			if (value is UndefValue)
				return false;
			if (mR.IsVectorized(value) || IsNotPoison(value))
				return true;
			let user = mE.mUserTreeIndex;
			if (!user.IsValid)
				return false;
			for (let use in value.Uses)
			{
				if ((user.mEdgeIdx != use.OperandIndex) && user.mUserTE.mScalars.Contains(use.mUser))
					return true;
			}
			return false;
		}

		void TryPackScalars(List<Value> scalars, List<int32> reuseMask, bool isRootPoison)
		{
			// For splats with can emit broadcasts instead of gathers, so try to find such sequences.
			let isSplat = isRootPoison && IsSplat(scalars) && ((scalars.Count > 2) || (scalars[0] == scalars.Back));
			while (scalars.Count < mVF)
				scalars.Add(Poison);
			let undefPositions = scope List<int>();
			let uniquePositions = scope Dictionary<Value, int>();
			// Gather unique non-const values and all constant values. For repeated values, just shuffle them.
			int numNonConstants = 0, singlePosition = 0;
			for (int i < scalars.Count)
			{
				let value = scalars[i];
				if (value is UndefValue)
				{
					if (!(value is PoisonValue))
					{
						reuseMask[i] = (.)i;
						undefPositions.Add(i);
					}
					continue;
				}
				if (IsConstant(value))
				{
					reuseMask[i] = (.)i;
					continue;
				}
				numNonConstants++;
				singlePosition = i;
				scalars[i] = Poison;
				var position = 0;
				if (!isSplat)
				{
					if (!uniquePositions.TryGetValue(value, out position))
						uniquePositions[value] = position = i;
				}
				scalars[position] = value;
				reuseMask[i] = (.)position;
			}
			if (numNonConstants == 1)
			{
				// Restore single insert element.
				if (isSplat)
				{
					FillMask(reuseMask, mVF);
					let first = scalars[0];
					scalars[0] = scalars[singlePosition];
					scalars[singlePosition] = first;
					if (!undefPositions.IsEmpty && (undefPositions[0] == 0))
						scalars[0] = UndefValue.Get(mOrigScalarType);
				}
				reuseMask[singlePosition] = (.)singlePosition;
			}
			else if (!undefPositions.IsEmpty && isSplat)
			{
				// For undef values, try to replace them with the simple broadcast. We can do it if the broadcasted value is guaranteed to be non-poisonous,
				// or by freezing the incoming scalar value first.
				int position = 0;
				while ((position < scalars.Count) && !IsSafeToBroadcast(scalars[position]))
					position++;
				let isFound = position < scalars.Count;
				// Replace undefs by the non-poisoned scalars and emit broadcast, or by the poisons, and emit broadcast and then freeze.
				for (let i in undefPositions)
				{
					reuseMask[i] = isFound ? (.)position : cPoison;
					// Replace the undef by the poison, in the mask it is replaced by non-poisoned scalar already.
					if (isFound ? (i != position) : (scalars[i] is UndefValue))
						scalars[i] = Poison;
				}
				if (!isFound)
					mNeedFreeze = true;
			}
		}

		/// Takes what it can from other vectors. True if the node is finished.
		bool FindShuffles(out T result)
		{
			result = default;
			// Check for gathered extracts.
			bool isResized = false;
			mR.TryToGatherExtractElements(mGathered, mExtractMask, mNumParts, mExtractShuffles);
			if (!mExtractShuffles.IsEmpty)
			{
				let extractEntries = scope List<TreeEntry>();
				for (int i < mExtractMask.Count)
				{
					if (mExtractMask[i] != cPoison)
						extractEntries.AddRange(mR.GetTreeEntries(((Instruction)mStored[i]).GetOperand(0)));
				}
				if (mBuilder.NeedToDelay(mE, scope .() { extractEntries }, out result))
				{
					// Delay emission of gathers which are not ready yet. They will be emitted after the end of the process to keep correct order.
					mR.mPostponedGathers.Add(mE);
					return true;
				}
				mExtractVecBase = mBuilder.AdjustExtracts(mE, mExtractMask, mExtractShuffles, mNumParts, out mUseVecBaseAsInput);
				if ((mExtractVecBase != null) && mExtractVecBase.mType.IsFixedVector && (mVF == (.)mExtractVecBase.mType.NumElements) && (mGathered.Count != mVF))
				{
					isResized = true;
					while (mGathered.Count < mVF)
						mGathered.Add(Poison);
					mNumParts = mR.GetNumberOfParts(GetWidenedType(mOrigScalarType, mVF), mVF);
				}
			}
			// Gather extracts after we check for full matched gathers only.
			if (!mExtractShuffles.IsEmpty || !mE.HasOpcode(.Load) || IsAnyVectorizedLoad() || mE.IsAltShuffle || AreAllVectorized() || IsSplat(mE.mScalars) ||
				(!SameValues(mE.mScalars, mGathered) && (mGathered.Count <= 2)))
				mR.IsGatherShuffledEntry(mE, mGathered, mMask, mEntries, mNumParts, mGatherShuffles);
			if (mGatherShuffles.IsEmpty)
				return false;
			if (mBuilder.NeedToDelay(mE, mEntries, out result))
			{
				mR.mPostponedGathers.Add(mE);
				return true;
			}
			if ((mGatherShuffles.Count == 1) && (mGatherShuffles[0].Value == .PermuteSingleSrc) && mEntries[0][0].IsSame(mE.mScalars))
			{
				// Perfect match in the graph, will reuse the previously vectorized node. Cost is 0. Restore the mask for previous partially matched values.
				let front = mEntries[0][0];
				let count = mE.mScalars.Count;
				if (front.mReorderIndices.IsEmpty && ((front.mReuseShuffleIndices.IsEmpty && (count == front.mScalars.Count)) ||
					(count == front.mReuseShuffleIndices.Count)))
					Iota(mMask, count);
				else
				{
					mMask.Clear();
					for (let value in mE.mScalars)
						mMask.Add((value is PoisonValue) ? cPoison : (.)front.FindLaneForValue(value));
				}
				// Reset the builder(s) to correctly handle perfect diamond matched nodes.
				mBuilder.ResetForSameNode();
				mBuilder.Add(front, mMask);
				// Full matched entry found, no need to insert subvectors.
				let common = scope List<int32>();
				mE.GetCommonMask(common);
				result = mBuilder.Finalize(common, scope .(), default);
				return true;
			}
			if (!isResized && (mGathered.Count != mVF))
			{
				bool isAnyWhole = false;
				for (let list in mEntries)
				{
					for (let entry in list)
						isAnyWhole |= entry.VectorFactor == mVF;
				}
				while (isAnyWhole && (mGathered.Count < mVF))
					mGathered.Add(Poison);
			}
			// Remove shuffled elements from list of gathers.
			for (int i < mMask.Count)
			{
				if (mMask[i] != cPoison)
					mGathered[i] = Poison;
			}
			return false;
		}

		bool IsAnyVectorizedLoad()
		{
			for (let value in mE.mScalars)
			{
				if (IsOpcode(value, .Load) && mR.IsVectorized(value))
					return true;
			}
			return false;
		}

		bool AreAllVectorized()
		{
			for (let value in mE.mScalars)
			{
				if (!mR.IsVectorized(value))
					return false;
			}
			return true;
		}

		/// Gather of extractelements can be represented as just a shuffle of a single/two vectors the scalars are extracted from.
		void AddExtracts()
		{
			// Find input vectors.
			for (int i < mMask.IsEmpty ? 0 : mExtractMask.Count)
			{
				if (mMask[i] != cPoison)
					mExtractMask[i] = cPoison;
			}
			Value vec1 = null, vec2 = null;
			if (mUseVecBaseAsInput)
				vec1 = mExtractVecBase;
			else
			{
				for (int i < mExtractMask.Count)
				{
					if ((mExtractMask[i] == cPoison) || (mStored[i] is UndefValue))
						continue;
					var vector = ((Instruction)mStored[i]).GetOperand(0);
					let entries = mR.GetTreeEntries(vector);
					if (!entries.IsEmpty && (entries[0].VectorizedValue != null))
						vector = entries[0].VectorizedValue;
					if (vec1 == null)
						vec1 = vector;
					else if (vec1 != vector)
						vec2 = vector;
				}
			}
			if (vec2 != null)
			{
				mIsUsedInExpr = false;
				mIsNonPoisoned &= IsNotPoison(vec1) && IsNotPoison(vec2);
				mBuilder.Add(vec1, vec2, mExtractMask);
			}
			else if (vec1 != null)
			{
				let isNotPoisoned = IsNotPoison(vec1);
				// The call changes the mask, so it is not behind a condition.
				mIsUsedInExpr &= FindReusedSplat(mExtractMask, (.)vec1.mType.NumElements, 0, mExtractMask.Count, isNotPoisoned);
				mBuilder.Add(vec1, mExtractMask, true);
				mIsNonPoisoned &= isNotPoisoned;
			}
			else
			{
				mIsUsedInExpr = false;
				mBuilder.Add(PoisonValue.Get(mVectorType), mExtractMask, true);
			}
		}

		void AddShuffledEntries()
		{
			let sliceSize = GetPartNumElems(mE.mScalars.Count, mR.GetNumberOfParts(mVectorType, mE.mScalars.Count));
			let vecMask = scope List<int32>();
			for (let entries in mEntries)
			{
				if (entries.IsEmpty)
					continue;
				let part = @entries.Index;
				FillMask(vecMask, mMask.Count);
				for (int i < GetNumElems(mMask.Count, sliceSize, part))
					vecMask[part * sliceSize + i] = mMask[part * sliceSize + i];
				let first = entries[0];
				if (entries.Count == 1)
				{
					let isNotPoisoned = (first.VectorizedValue == null) || IsNotPoison(first.VectorizedValue);
					mIsUsedInExpr &= FindReusedSplat(vecMask, first.VectorFactor, part, sliceSize, isNotPoisoned);
					mBuilder.Add(first, vecMask);
					mIsNonPoisoned &= isNotPoisoned;
				}
				else
				{
					let last = entries.Back;
					mIsUsedInExpr = false;
					mBuilder.Add(first, last, vecMask);
					if ((first.VectorizedValue != null) && (last.VectorizedValue != null))
						mIsNonPoisoned &= IsNotPoison(first.VectorizedValue) && IsNotPoison(last.VectorizedValue);
				}
			}
		}

		static bool AreAllSingleSource(List<ShuffleKind?> kinds)
		{
			for (let kind in kinds)
			{
				if (!kind.HasValue || (kind.Value != .PermuteSingleSrc))
					return false;
			}
			return true;
		}

		/// The mask takes elements of the first source only, each at its place.
		static bool IsPlainIdentity(List<int32> mask)
		{
			for (let element in mask)
			{
				if (element >= mask.Count)
					return false;
			}
			return ShuffleVectorInst.IsIdentityMask(mask, mask.Count);
		}

		T Finish(FinalizeAction action = null) => mBuilder.Finalize(mE.mReuseShuffleIndices, mSubVectors, mSubVectorsMask,
			(action == null) ? 0 : mE.mScalars.Count, action);

		/// Inserts the remaining scalars into the vector.
		void InsertNonConstants(ref Value vector, List<int32> mask, ShuffleGenerator createShuffle)
		{
			let isSplat = IsSplat(mNonConstants);
			let packMask = scope List<int32>();
			FillMask(packMask, mask.Count);
			TryPackScalars(mNonConstants, packMask, false);
			if (!isSplat || (mask.Count <= 2) || !IsSplatProfitable(vector, mask, packMask))
			{
				for (int i < packMask.Count)
				{
					if (packMask[i] != cPoison)
						mask[i] = packMask[i];
				}
				vector = mBuilder.Gather(mNonConstants, mask.Count, vector);
				return;
			}
			let values = scope List<Value>();
			for (int i < mNonConstants.Count)
				values.Add(PoisonValue.Get(mScalarType));
			values[0] = FirstNonUndef(mNonConstants);
			var splat = mBuilder.Gather(values, packMask.Count);
			let splatMask = scope List<int32>();
			for (let element in packMask)
				splatMask.Add((element == cPoison) ? cPoison : 0);
			if (!ShuffleVectorInst.IsIdentityMask(splatMask, mVF))
				splat = createShuffle(splat, null, splatMask);
			for (int i < packMask.Count)
			{
				if (packMask[i] != cPoison)
					mask[i] = (.)(packMask.Count + i);
			}
			vector = createShuffle(vector, splat, mask);
			for (int i < mask.Count)
			{
				if (mask[i] != cPoison)
					mask[i] = (.)i;
			}
		}

		static Value FirstNonUndef(List<Value> values)
		{
			for (let value in values)
			{
				if (!(value is UndefValue))
					return value;
			}
			return null;
		}

		/// Estimates the cost of splatting + shuffle and compares with insert + shuffle.
		bool IsSplatProfitable(Value vector, List<int32> mask, List<int32> packMask)
		{
			let kind = TargetCostKind.RecipThroughput;
			let value = FirstNonUndef(mNonConstants);
			if (IsOpcode(value, .ExtractElement) || mR.IsVectorized(value))
				return false;
			var splatCost = mR.mTarget.GetVectorInstrCost(.InsertElement, mVectorType, kind, 0, PoisonValue.Get(mVectorType), value);
			let newMask = scope List<int32>();
			Assign(newMask, mask);
			int numPoison = 0;
			for (int i < packMask.Count)
			{
				if (packMask[i] != cPoison)
					newMask[i] = (.)mask.Count;
				else
					numPoison++;
			}
			splatCost += mR.ShuffleCost(.PermuteTwoSrc, mVectorType, newMask, kind);
			int32 first = cPoison;
			for (let element in mask)
			{
				if ((first == cPoison) && (element != cPoison))
					first = element;
			}
			var insertCost = mR.mTarget.GetVectorInstrCost(.InsertElement, mVectorType, kind, first, vector, value);
			// Shuffle required?
			if (numPoison < packMask.Count - 1)
			{
				Assign(newMask, mask);
				for (int i < packMask.Count)
				{
					if (packMask[i] != cPoison)
						newMask[i] = packMask[i];
				}
				insertCost += mR.ShuffleCost(.PermuteSingleSrc, mVectorType, newMask, kind);
			}
			return splatCost <= insertCost;
		}

		T ShuffleAndInsert()
		{
			if (!mExtractShuffles.IsEmpty)
				AddExtracts();
			if (!mGatherShuffles.IsEmpty)
				AddShuffledEntries();
			// Try to figure out best way to combine values: build a shuffle and insert elements or just build several shuffles. Insert non-constant
			// scalars.
			Assign(mNonConstants, mGathered);
			// Try to build constant vector and shuffle with it only if currently we have a single permutation and more than 1 scalar constants.
			let isSingleShuffle = mExtractShuffles.IsEmpty || mGatherShuffles.IsEmpty;
			let isIdentityShuffle = ((mUseVecBaseAsInput || AreAllSingleSource(mExtractShuffles)) && IsPlainIdentity(mExtractMask)) ||
				(!mGatherShuffles.IsEmpty && AreAllSingleSource(mGatherShuffles) && IsPlainIdentity(mMask));
			let hasEnoughConstants = isSingleShuffle && (!Any(mGathered, => IsPlainUndef) || Any(mGathered, => IsPlainConstant)) &&
				(!isIdentityShuffle || ((mGathered.Count == 2) && Any(mGathered, => IsNotUndef)) || (SLPUtils.CountOf(mGathered, => IsNonPoisonConstant) > 1));
			// The list of non-constants contains just non-constant values, the list of gathered ones contains only constant to build final vector and then
			// shuffle.
			for (int i < mGathered.Count)
			{
				if (hasEnoughConstants && (mGathered[i] is Constant))
					mNonConstants[i] = Poison;
				else
					mGathered[i] = Poison;
			}
			// Generate constants for final shuffle and build a mask for them.
			if (!All(mGathered, => IsPoison))
			{
				let packMask = scope List<int32>();
				FillMask(packMask, mGathered.Count);
				TryPackScalars(mGathered, packMask, true);
				mBuilder.Add(mBuilder.Gather(mGathered, packMask.Count), packMask);
			}
			let canDropUndefs = isSingleShuffle && ((isIdentityShuffle && mIsNonPoisoned) || mIsUsedInExpr);
			if (canDropUndefs ? All(mNonConstants, => IsUndef) : All(mNonConstants, => IsPoison))
				return Finish();
			return Finish(scope => InsertNonConstants);
		}

		public T Process()
		{
			mVF = mE.VectorFactor;
			Assign(mGathered, mE.mScalars);
			// Clear values, to be replaced by insertvector instructions.
			for (let (index, lane) in mE.mCombinedEntriesWithIndices)
			{
				let entry = mR.mTree[index];
				for (int i < entry.VectorFactor)
					mGathered[lane + i] = PoisonValue.Get(mGathered[lane + i].mType);
				mSubVectors.Add((entry, lane));
			}
			// Build a mask out of the reorder indices and reorder scalars per this mask.
			Assign(mReorderMask, mE.mReorderIndices);
			if (!mReorderMask.IsEmpty)
				ReorderScalars(mGathered, mReorderMask);
			InversePermutation(mE.mReorderIndices, mSubVectorsMask);
			// Transform non-clustered elements in the mask to poison (-1). "Clustered" operations will be reordered using this mask later.
			if (!mSubVectors.IsEmpty && !mSubVectorsMask.IsEmpty)
			{
				for (int i < mGathered.Count)
				{
					if (mE.mScalars[i] == mGathered[mReorderMask[i]])
						mSubVectorsMask[mReorderMask[i]] = cPoison;
				}
			}
			else
				mSubVectorsMask.Clear();
			Assign(mStored, mGathered);
			FillMask(mExtractMask, mGathered.Count);
			mOrigScalarType = mGathered[0].mType;
			mVectorType = GetWidenedType(mScalarType, mGathered.Count);
			mNumParts = mR.GetNumberOfParts(mVectorType, mGathered.Count);
			if (!All(mGathered, => IsUndef) && FindShuffles(var finished))
				return finished;
			T result;
			if (!mExtractShuffles.IsEmpty || !mGatherShuffles.IsEmpty)
				result = ShuffleAndInsert();
			else if (!AllConstant(mGathered))
			{
				// Gather unique scalars and all constants.
				let reuseMask = scope List<int32>();
				FillMask(reuseMask, mGathered.Count);
				TryPackScalars(mGathered, reuseMask, true);
				mBuilder.Add(mBuilder.Gather(mGathered, reuseMask.Count), reuseMask);
				result = Finish();
			}
			else
			{
				// Gather all constants.
				let mask = scope List<int32>();
				for (int i < mGathered.Count)
					mask.Add((mGathered[i] is PoisonValue) ? cPoison : (.)i);
				mBuilder.Add(mBuilder.Gather(mGathered), mask);
				result = Finish();
			}
			return mNeedFreeze ? mBuilder.CreateFreeze(result) : result;
		}
	}

	T ProcessBuildVector<T>(TreeEntry entry, IRType scalarType, GatherBuilder<T> builder) =>
		scope BuildVectorProcessor<T>(this, entry, scalarType, builder).Process();

	/// Create a new vector from a list of scalar values. Produces a sequence which exploits values reused across lanes, and arranges the inserts for
	/// ease of later optimization.
	Value CreateBuildVector(TreeEntry entry, IRType scalarType)
	{
		for (let (index, lane) in entry.mCombinedEntriesWithIndices)
			VectorizeTree(mTree[index]);
		return ProcessBuildVector<Value>(entry, scalarType, scope ShuffleInstructionBuilder(this, scalarType));
	}
}
