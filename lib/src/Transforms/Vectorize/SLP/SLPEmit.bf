// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::vectorizeTree and optimizeGatherSequence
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
	/// Vectorize the tree that starts with the elements of the list. Returns the vectorized root.
	public Value VectorizeTree() => scope TreeEmitter(this, null).Emit(default);

	/// Vectorize the tree but with the list of externally used values. Values that replace externally used ones are in place of these afterwards.
	public Value VectorizeTree(Instruction reductionRoot, Span<VectorValueAndScale> vectorValues) => scope TreeEmitter(this, reductionRoot).Emit(vectorValues);

	class TreeEmitter
	{
		BoUpSLP mR;
		TargetBuilder mBuilder;
		BasicBlock mEntryBlock;
		Instruction mReductionRoot;
		List<ShuffledInsertData<Value>> mShuffledInserts = new .() ~ DeleteContainerAndItems!(_);
		/// Maps extracted scalars to the corresponding extractelement instruction in the basic block, and what it was extended to. Only one
		/// extractelement per block should be emitted.
		Dictionary<SLPKey, (Value extract, Value extended)> mScalarToExtracts = new .() ~ delete _;
		HashSet<Value> mUsedInserts = new .() ~ delete _;
		Dictionary<SLPKey, Value> mVectorCasts = new .() ~ delete _;
		HashSet<Value> mScalarsWithoutUser = new .() ~ delete _;
		HashSet<Value> mIgnoredExtracts = new .() ~ delete _;

		public this(BoUpSLP r, Instruction reductionRoot)
		{
			mR = r;
			mBuilder = r.mBuilder;
			mEntryBlock = r.mFunc.mFirst;
			mReductionRoot = reductionRoot;
		}

		void InsertAtEntry() => mBuilder.SetInsertPoint(mEntryBlock, mEntryBlock.mFirst, true);

		static void InsertAfter(TargetBuilder builder, Instruction inst) => builder.SetInsertPoint(inst.mParent, inst.mNext);

		/// Vectorize gather operands of the nodes with the external uses only.
		void EmitGathersOfOutsideNodes()
		{
			let gathers = scope List<(TreeEntry entry, Instruction last)>();
			for (let entry in mR.mTree)
			{
				let user = entry.mUserTreeIndex.mUserTE;
				if (mR.mDeletedNodes.Contains(entry) || !entry.IsGather || (entry.VectorizedValue != null) || (user == null) || !user.HasState ||
					(user.mState != .Vectorize) || ((user.Opcode == .PHI) && !user.IsAltShuffle) || user.HasCopyableElements ||
					!All(user.mScalars, => IsUsedOutsideBlock))
					continue;
				gathers.Add((entry, mR.GetLastInstructionInBundle(user)));
			}
			for (let (entry, last) in gathers)
			{
				let point = SavedPoint(mBuilder);
				mBuilder.SetInsertPoint(last);
				mR.VectorizeTree(entry);
				point.Restore();
			}
		}

		bool GetSignedness(TreeEntry entry)
		{
			bool? isSigned = null;
			void Look(Span<TreeEntry> entries)
			{
				for (let other in entries)
				{
					if (mR.mMinBWs.TryGetValue(other, let width))
					{
						isSigned = (isSigned ?? false) || width.isSigned;
						if (isSigned.Value)
							return;
					}
				}
			}
			for (let value in entry.mScalars)
			{
				if (!mR.IsVectorized(value))
					continue;
				Look(mR.GetTreeEntries(value));
				if (isSigned ?? false)
					break;
				// Scan through gather nodes.
				if (mR.mValueToGatherNodes.TryGetValue(value, let gathers))
					Look(gathers.mItems);
				if (isSigned ?? false)
					break;
				if (IsOpcode(value, .ExtractElement))
					isSigned = (isSigned ?? false) || !ValueTracking.IsKnownNonNegative(((Instruction)value).GetOperand(0), .(mR.mLayout));
			}
			// Final attempt - check user node.
			if ((isSigned ?? false) && mR.mMinBWs.TryGetValue(entry.mUserTreeIndex.mUserTE, let width))
				isSigned = width.isSigned;
			if (!isSigned.HasValue)
				Runtime.FatalError("slp-vectorizer: the sign of a gathered vector is not known");
			return isSigned.Value;
		}

		/// Run through the list of postponed gathers and emit them, replacing the temp emitted loads with actual vector instructions.
		void EmitPostponedGathers()
		{
			let postponedValues = scope Dictionary<Value, List<TreeEntry>>();
			defer { for (let list in postponedValues.Values) delete list; }
			for (int index = 0; index < mR.mPostponedGathers.Count; index++)
			{
				let entry = mR.mPostponedGathers[index];
				let previous = (Instruction)entry.VectorizedValue;
				entry.VectorizedValue = null;
				let userEntry = entry.mUserTreeIndex.mUserTE;
				let user = (Instruction)userEntry.VectorizedValue;
				// If user is a PHI node, its vector code have to be inserted right before block terminator. Since the node was delayed, there were some
				// unresolved dependencies at the moment when stub instruction was emitted. In a case when any of these dependencies turn out an operand of
				// another PHI, coming from this same block, position of a stub instruction will become invalid. This is because source vector that supposed to
				// feed this gather node was inserted at the end of the block [after stub instruction]. So we need to adjust insertion point again to the end of
				// block.
				if ((user is PHINode) || userEntry.HasOpcode(.PHI))
				{
					// Insert before all users.
					var before = previous.mParent.Terminator;
					for (let use in previous.Uses)
					{
						let other = use.mUser as Instruction;
						if ((other == user) || (other == null) || (other is PHINode) || (other.mParent != before.mParent))
							continue;
						if (other.ComesBefore(before))
							before = other;
					}
					mBuilder.SetInsertPoint(before);
				}
				else
					mBuilder.SetInsertPoint(previous);
				mBuilder.mLocation = user.DebugLoc;
				var vector = mR.VectorizeTree(entry);
				if (let inst = vector as Instruction)
				{
					if ((inst.mParent == mBuilder.mBlock) && mBuilder.mBefore.ComesBefore(inst))
						inst.MoveBefore(mBuilder.mBefore, true);
				}
				if (vector.mType != previous.mType)
					vector = mBuilder.CreateIntCast(vector, previous.mType, GetSignedness(entry));
				previous.ReplaceAllUsesWith(vector);
				if (!postponedValues.TryGetValue(vector, var entries))
					postponedValues[vector] = entries = new .();
				entries.Add(entry);
				// Replace the stub vector node, if it was used before for one of the buildvector nodes already.
				if (postponedValues.TryGetValue(previous, let replaced))
				{
					for (let other in replaced)
						other.VectorizedValue = vector;
				}
				mR.EraseInstruction(previous);
			}
		}

		Value CreateExtract(ExternalUser external, Value vector, bool isReplaced)
		{
			let scalar = external.mScalar;
			let inst = scalar as Instruction;
			// "Reuse" the existing extract to improve final codegen.
			if (isReplaced)
			{
				// Leave the instruction as is, if it cheaper extracts and all operands are scalar.
				if (inst.mOpcode == .ExtractElement)
				{
					mIgnoredExtracts.Add(inst);
					return inst;
				}
				let clone = inst.Clone();
				clone.InsertBefore(inst);
				if (inst.HasName)
					clone.TakeName(inst);
				return clone;
			}
			if (IsOpcode(scalar, .ExtractElement) && (vector is Instruction))
			{
				var source = inst.GetOperand(0);
				let entries = mR.GetTreeEntries(source);
				if (!entries.IsEmpty)
					source = entries[0].VectorizedValue;
				let sourceInst = source as Instruction, vectorInst = (Instruction)vector;
				if ((sourceInst == null) || (sourceInst == vector) || (sourceInst.mParent != vectorInst.mParent) || sourceInst.ComesBefore(vectorInst))
					return mBuilder.CreateExtractElement(source, inst.GetOperand(1));
				return mBuilder.CreateExtractElement(vector, mBuilder.GetInt32(external.mLane));
			}
			if (scalar.mType.IsFixedVector)
			{
				// When vectors are vectorized, we need to extract a vector.
				// Note: The element size of the scalar may be different from the element size of the vector.
				let count = (int)scalar.mType.NumElements;
				return CreateExtractVector(mBuilder, vector, count, external.mLane * count);
			}
			return mBuilder.CreateExtractElement(vector, mBuilder.GetInt32(external.mLane));
		}

		Value ExtractAndExtendIfNeeded(ExternalUser external, Value vector)
		{
			let scalar = external.mScalar;
			if (scalar.mType == vector.mType)
				return vector;
			let inst = scalar as Instruction;
			let isReplaced = (inst != null) && mR.mExternalUsesAsOriginalScalar.Contains(inst);
			Value extract, extended;
			if (mScalarToExtracts.TryGetValue(.(scalar, 0, isReplaced ? inst.mParent : mBuilder.mBlock), let known))
			{
				// No need to emit many extracts, just move the only one in the current block.
				let previous = known.extract as Instruction;
				if ((previous != null) && !isReplaced && (mBuilder.mBefore != null) && mBuilder.mBefore.ComesBefore(previous))
				{
					previous.MoveBefore(mBuilder.mBefore);
					let cast = known.extended as Instruction;
					if ((cast != null) && (cast != previous))
						cast.MoveAfter(previous);
				}
				extract = known.extract;
				extended = known.extended;
			}
			else
			{
				extract = CreateExtract(external, vector, isReplaced);
				// If necessary, sign-extend or zero-extend to the larger type.
				extended = extract;
				if (scalar.mType != extract.mType)
					extended = mBuilder.CreateIntCast(extract, scalar.mType, !ValueTracking.IsKnownNonNegative(scalar, .(mR.mLayout)));
				let created = extract as Instruction;
				mScalarToExtracts.TryAdd(.(scalar, 0, (created != null) ? created.mParent : mEntryBlock), (extract, extended));
			}
			// It may be a constant, since operand 0 might be a constant.
			if (let created = extract as Instruction)
			{
				if (!(created is PHINode) && !ValueTracking.MayHaveNonDefUseDependency(created))
					mR.AddGatherInstruction(created);
			}
			return extended;
		}

		void InsertAfterVector(Instruction vector)
		{
			if (vector is PHINode)
			{
				let block = vector.mParent;
				if (block.IsLandingPad)
					InsertAfter(mBuilder, block.LandingPad);
				else
					mBuilder.SetInsertPoint(block, block.FirstNonPHI, true);
			}
			else
				InsertAfter(mBuilder, vector);
		}

		/// Takes note of an insertelement that uses the scalar. Buildvectors become shuffles later.
		bool AddShuffledInsert(ExternalUser external, Instruction insert, Value original)
		{
			let index = GetElementIndex(insert);
			var vector = original;
			// Need to use original vector, if the root is truncated.
			if (mR.mMinBWs.TryGetValue(external.mE, let width) && (vector.mType != insert.mType))
			{
				let scalarType = insert.mType.ElementType;
				let key = SLPKey(vector, 0, scalarType);
				if (!mVectorCasts.TryGetValue(key, var known))
				{
					let point = SavedPoint(mBuilder);
					let inst = vector as Instruction;
					if ((inst is PHINode) && !inst.mParent.IsLandingPad)
					{
						var first = inst.mParent.FirstNonPHI;
						while ((first.IntrinsicID == .LifetimeStart) || (first.IntrinsicID == .LifetimeEnd) || (first.IntrinsicID == .Pseudoprobe))
							first = first.mNext;
						mBuilder.SetInsertPoint(first);
					}
					else if (inst != null)
						InsertAfterVector(inst);
					known = mBuilder.CreateIntCast(vector, GetWidenedType(scalarType, (.)vector.mType.NumElements), width.isSigned);
					mVectorCasts[key] = known;
					point.Restore();
				}
				vector = known;
			}
			if (!index.HasValue)
			{
				mLastVector = vector;
				return false;
			}
			ShuffledInsertData<Value> data = null;
			for (let other in mShuffledInserts)
			{
				// Checks if 2 insertelements are from the same buildvector.
				if (AreTwoInsertFromSameBuildVector(insert, other.mInserts[0], scope (inst) => inst.GetOperand(0)))
				{
					data = other;
					break;
				}
			}
			if (data == null)
				mShuffledInserts.Add(data = new .());
			let mask = data.MaskOf(vector);
			if (mask.IsEmpty)
				FillMask(mask, (.)insert.mType.NumElements);
			mask[index.Value] = (.)external.mLane;
			data.mInserts.Add(insert);
			return true;
		}

		/// The vector that AddShuffledInsert leaves for an extract.
		Value mLastVector;

		/// Extract all of the elements with the external uses.
		void EmitExtracts()
		{
			for (let external in mR.mExternalUses)
			{
				let scalar = external.mScalar;
				let user = external.mUser;
				// Skip users that we already replaced. This happens when one instruction has multiple uses of the same value.
				if (user != null)
				{
					bool isUsed = false;
					for (let use in scalar.Uses)
					{
						if (use.mUser == user)
						{
							isUsed = true;
							break;
						}
					}
					if (!isUsed)
						continue;
				}
				let entry = external.mE;
				// Non-instruction pointers are not deleted, just skip them.
				if ((entry.Opcode == .GetElementPtr) && !(scalar is GetElementPtrInst))
					continue;
				var vector = entry.VectorizedValue;
				// Without a user, the scalar remains as scalar in vectorized instructions or is used as extra arg. Generate ExtractElement instruction and
				// update the record for this scalar.
				if (user == null)
				{
					if (!mScalarsWithoutUser.Add(scalar))
						continue;
					if (let inst = vector as Instruction)
						InsertAfterVector(inst);
					else
						InsertAtEntry();
					let created = ExtractAndExtendIfNeeded(external, vector);
					// Required to update internally referenced instructions.
					if (scalar != created)
						scalar.ReplaceAllUsesWith(created);
					continue;
				}
				let insert = InsertOf(user);
				// Skip if the scalar is another vector op or the vector is not an instruction.
				if ((insert != null) && (insert.GetOperand(1) == scalar) && !scalar.mType.IsVector && (vector is Instruction) && insert.mType.IsFixedVector)
				{
					if (!mUsedInserts.Add(insert))
						continue;
					if (AddShuffledInsert(external, insert, vector))
						continue;
					vector = mLastVector;
				}
				EmitExtractFor(external, vector);
			}
		}

		/// Generate extracts for out-of-tree users.
		void EmitExtractFor(ExternalUser external, Value vector)
		{
			// Find the insertion point for the extractelement lane.
			let scalar = external.mScalar;
			let user = (Instruction)external.mUser;
			let inst = vector as Instruction;
			let phi = user as PHINode;
			if ((inst != null) && (phi != null))
			{
				for (int i < phi.NumIncoming)
				{
					if (phi.GetIncomingValue(i) != scalar)
						continue;
					let terminator = phi.GetIncomingBlock(i).Terminator;
					if (terminator.mOpcode == .CatchSwitch)
						InsertAfter(mBuilder, inst);
					else
						mBuilder.SetInsertPoint(terminator);
					let created = ExtractAndExtendIfNeeded(external, vector);
					phi.SetIncomingValue(i, created);
				}
				return;
			}
			if (inst != null)
				mBuilder.SetInsertPoint(user);
			else
				InsertAtEntry();
			let created = ExtractAndExtendIfNeeded(external, vector);
			user.ReplaceUsesOfWith(scalar, created);
		}

		Value CreateShuffle(Value v1, Value v2, Span<int32> mask)
		{
			let mask1 = scope List<int32>(), mask2 = scope List<int32>();
			FillMask(mask1, mask.Length);
			FillMask(mask2, mask.Length);
			let vf = (int32)v1.mType.NumElements;
			for (int i < mask.Length)
			{
				if (mask[i] < vf)
					mask1[i] = mask[i];
				else
					mask2[i] = mask[i] - vf;
			}
			let builder = scope ShuffleInstructionBuilder(mR, v1.mType.ElementType);
			builder.Add(v1, mask1);
			if (v2 != null)
				builder.Add(v2, mask2);
			return builder.Finalize(default, scope .(), default);
		}

		(Value vector, bool isResized) Resize(Value vector, Span<int32> mask, bool forSingleMask)
		{
			let vf = mask.Length;
			if (vf == (.)vector.mType.NumElements)
				return (vector, false);
			for (let index in mask)
			{
				if (index >= vf)
					return (CreateShuffle(vector, null, mask), true);
			}
			if (forSingleMask)
				return (vector, false);
			let resizeMask = scope List<int32>();
			FillMask(resizeMask, vf);
			for (let index in mask)
			{
				if (index != cPoison)
					resizeMask[index] = index;
			}
			return (CreateShuffle(vector, null, resizeMask), false);
		}

		/// Perform shuffling of the vectorized tree entries for better handling of external extracts.
		void EmitShuffledInserts()
		{
			for (let data in mShuffledInserts)
			{
				// Find the first and the last instruction in the list of insertelements.
				let inserts = data.mInserts;
				UnstableSort.Sort<Instruction>(inserts, scope (a, b) => IsFirstInsertElement(a, b) ? -1 : (IsFirstInsertElement(b, a) ? 1 : 0));
				let first = inserts[0], last = inserts.Back;
				mBuilder.SetInsertPoint(last);
				let original = first.GetOperand(0);
				var created = PerformExtractsShuffleAction<Value>(data.mValueMasks, original, scope (vector) => (int)vector.mType.NumElements, scope => Resize,
					scope (mask, vectors) =>
					{
						if (vectors.Length == 1)
						{
							// Do not create shuffle if the mask is a simple identity non-resizing mask.
							if ((mask.Length != (.)vectors[0].mType.NumElements) || !ShuffleVectorInst.IsIdentityMask(mask, mask.Length))
								return CreateShuffle(vectors[0], null, mask);
							return vectors[0];
						}
						return CreateShuffle(vectors[0] ?? original, vectors[vectors.Length - 1], mask);
					});
				// Rebuild buildvector chain.
				let others = scope List<Instruction>();
				int position = inserts.Count - 1;
				var current = last;
				while (position >= 0)
				{
					if (inserts[position] == current)
						position--;
					else
						others.Add(current);
					current = InsertOf(current.GetOperand(0));
				}
				for (int i = others.Count - 1; i >= 0; i--)
				{
					let insert = others[i];
					insert.ReplaceUsesOfWith(insert.GetOperand(0), created);
					if (let inst = created as Instruction)
					{
						if ((insert.mParent == inst.mParent) && insert.ComesBefore(inst))
							insert.MoveAfter(inst);
					}
					created = insert;
				}
				last.ReplaceAllUsesWith(created);
				for (int i = inserts.Count - 1; i >= 0; i--)
				{
					let insert = inserts[i];
					insert.ReplaceUsesOfWith(insert.GetOperand(0), PoisonValue.Get(insert.GetOperand(0).mType));
					insert.ReplaceUsesOfWith(insert.GetOperand(1), PoisonValue.Get(insert.GetOperand(1).mType));
					mR.EraseInstruction(insert);
				}
				mR.mCSEBlocks.Add(last.mParent);
			}
		}

		/// The instruction is not an operand of the reduction itself.
		bool IsInsideTree(Instruction inst)
		{
			var entry = mR.GetTreeEntries(inst)[0];
			let split = mR.GetSplitTreeEntries(inst);
			if (!split.IsEmpty && (split[0].mIdx < entry.mIdx))
				entry = split[0];
			if (entry.mIdx == 0)
				return false;
			let root = mR.mTree[0];
			let user = entry.mUserTreeIndex;
			if (root.IsGather)
			{
				if (user.IsValid && ((mR.mValueToGatherNodes.TryGetValue(inst, let gathers) && gathers.Contains(root)) ||
					((user.mUserTE == root) && (user.mEdgeIdx == cPartEdge))))
					return false;
				return !(mR.mGatheredLoadsEntriesFirst.HasValue && (entry.mIdx >= mR.mGatheredLoadsEntriesFirst.Value) && root.mScalars.Contains(inst));
			}
			if ((root.mState == .SplitVectorize) && user.IsValid && root.mScalars.Contains(inst))
				return false;
			return !root.IsCopyableElement(inst);
		}

		/// Clear up reduction references, if any.
		void ClearReductionReferences(List<Value> removed)
		{
			for (let value in removed)
			{
				let inst = (Instruction)value;
				if (IsInsideTree(inst))
					continue;
				let selects = scope List<Instruction>();
				Local.ReplaceUsesWithIf(inst, PoisonValue.Get(inst.mType), scope (use) =>
					{
						// Do not replace condition of the logical op in form select <cond>.
						let user = (Instruction)use.mUser;
						if ((user.mOpcode == .Select) && (use.OperandIndex == 0) && (Match(user, m_LogicalAnd()) || Match(user, m_LogicalOr())))
						{
							selects.Add(user);
							return false;
						}
						return mR.mUserIgnoreList.Contains(user);
					});
				// Replace conditions of the poisoning logical ops with the non-poison constant value.
				for (let select in selects)
					select.SetOperand(0, Constant.NullValue(select.GetOperand(0).mType));
			}
		}

		void GetRemovedInstructions(List<Value> removed)
		{
			for (let entry in mR.mTree)
			{
				// No need to handle users of gathered values.
				if (entry.IsGather || (entry.mState == .SplitVectorize) || mR.mDeletedNodes.Contains(entry) || mR.mTransformedToGatherNodes.ContainsKey(entry))
					continue;
				for (let value in entry.mScalars)
				{
					if (((entry.Opcode == .GetElementPtr) && !(value is GetElementPtrInst)) || mIgnoredExtracts.Contains(value) || !(value is Instruction) ||
						entry.IsCopyableElement(value))
						continue;
					removed.Add(value);
				}
			}
		}

		public Value Emit(Span<VectorValueAndScale> vectorValues)
		{
			// Clean Entry-to-LastInstruction table. It can be affected after scheduling, need to rebuild it.
			for (let value in mR.mEntryToLastInstruction.Values)
				delete value;
			mR.mEntryToLastInstruction.Clear();
			// All blocks must be scheduled before any instructions are inserted.
			for (let schedule in mR.mBlocksSchedulesList)
				mR.ScheduleBlock(schedule);
			// Cache last instructions for the nodes to avoid side effects, which may appear during vectorization, like extra uses, etc.
			for (let entry in mR.mTree)
			{
				if (!entry.IsGather && !mR.mDeletedNodes.Contains(entry))
					mR.GetLastInstructionInBundle(entry);
			}
			if (mReductionRoot != null)
				mBuilder.SetInsertPoint(mReductionRoot);
			else
				InsertAtEntry();
			EmitGathersOfOutsideNodes();
			// Emit gathered loads first to emit better code for the users of those gathered loads.
			for (let entry in mR.mTree)
			{
				if (!mR.mDeletedNodes.Contains(entry) && mR.mGatheredLoadsEntriesFirst.HasValue && (entry.mIdx >= mR.mGatheredLoadsEntriesFirst.Value) &&
					(entry.VectorizedValue == null) && (!entry.IsGather || entry.mUserTreeIndex.IsValid))
					mR.VectorizeTree(entry);
			}
			let root = mR.mTree[0];
			mR.VectorizeTree(root);
			EmitPostponedGathers();
			EmitExtracts();
			EmitShuffledInserts();
			let removed = scope List<Value>();
			GetRemovedInstructions(removed);
			// Merge the DIAssignIDs from the about-to-be-deleted instructions into the new vector instruction.
			if (let inst = root.VectorizedValue as Instruction)
			{
				let insts = scope List<Instruction>();
				for (let value in removed)
					insts.Add((Instruction)value);
				Local.MergeDIAssignID(inst, params (Span<Instruction>)insts);
			}
			if (mR.mUserIgnoreList != null)
				ClearReductionReferences(removed);
			mR.RemoveInstructionsAndOperands(removed, vectorValues);
			mR.mInstrElementSize.Clear();
			var vector = root.VectorizedValue;
			if ((mR.mReductionBitWidth != 0) && mR.mMinBWs.TryGetValue(root, let width) && (mR.mReductionBitWidth != width.bits))
			{
				mBuilder.SetInsertPoint(mReductionRoot);
				let context = mR.mFunc.Context;
				vector = mBuilder.CreateIntCast(vector, context.GetVector(context.GetInt(mR.mReductionBitWidth), vector.mType.NumElements), width.isSigned);
			}
			return vector;
		}
	}

	/// Less defined shuffles can be replaced by the more defined copies. Between two shuffles one is less defined if it has the same vector operands
	/// and its mask indices are the same as in the first one or undefs. E.g. shuffle %0, poison, <0, 0, 0, undef> is less defined than shuffle %0,
	/// poison, <0, 0, 0, 0>.
	bool IsIdenticalOrLessDefined(Instruction inst1, Instruction inst2, List<int32> newMask)
	{
		newMask.Clear();
		if (inst1.mType != inst2.mType)
			return false;
		let shuffle1 = inst1 as ShuffleVectorInst, shuffle2 = inst2 as ShuffleVectorInst;
		if ((shuffle1 == null) || (shuffle2 == null))
			return inst1.IsIdenticalTo(inst2);
		if (shuffle1.IsIdenticalTo(shuffle2))
			return true;
		if ((shuffle1.GetOperand(0) != shuffle2.GetOperand(0)) || (shuffle1.GetOperand(1) != shuffle2.GetOperand(1)))
			return false;
		// Check if the second instruction is more defined than the first one.
		Assign(newMask, shuffle2.mMask);
		let mask1 = shuffle1.mMask;
		// Count trailing undefs in the mask to check the final number of used registers.
		int lastUndefs = 0;
		for (int i < newMask.Count)
		{
			lastUndefs = (mask1[i] == cPoison) ? lastUndefs + 1 : 0;
			if ((newMask[i] != cPoison) && (mask1[i] != cPoison) && (newMask[i] != mask1[i]))
				return false;
			if (newMask[i] == cPoison)
				newMask[i] = mask1[i];
		}
		// Check if the last undefs actually change the final number of used vector registers.
		let used = mask1.Count - lastUndefs;
		return (used > 1) && (GetNumberOfParts(shuffle1.mType) == GetNumberOfParts(GetWidenedType(shuffle1.mType.ElementType, used)));
	}

	static void UpdateMask(Instruction inst, List<int32> mask)
	{
		if (mask.IsEmpty)
			return;
		if (let shuffle = inst as ShuffleVectorInst)
			Assign(shuffle.mMask, mask);
	}

	/// Tries to replace the instruction by one that was visited, or one of these by it.
	bool ReplaceByVisited(Instruction inst, List<Instruction> visited)
	{
		let newMask = scope List<int32>();
		for (var other in ref visited)
		{
			if (IsIdenticalOrLessDefined(inst, other, newMask) && mDominators.Dominates(other.mParent, inst.mParent))
			{
				inst.ReplaceAllUsesWith(other);
				EraseInstruction(inst);
				UpdateMask(other, newMask);
				return true;
			}
			if ((inst is ShuffleVectorInst) && (other is ShuffleVectorInst) && mGatherShuffleExtractSeq.Contains(other) &&
				IsIdenticalOrLessDefined(other, inst, newMask) && mDominators.Dominates(inst.mParent, other.mParent))
			{
				inst.MoveAfter(other);
				other.ReplaceAllUsesWith(inst);
				EraseInstruction(other);
				UpdateMask(inst, newMask);
				other = inst;
				return true;
			}
		}
		return false;
	}

	/// Perform LICM and CSE on the newly generated gather sequences.
	public void OptimizeGatherSequence()
	{
		for (let inst in mGatherShuffleExtractSeq)
		{
			if (IsDeleted(inst))
				continue;
			// Check if this block is inside a loop, and if it has a preheader.
			let loop = mLoops.GetLoop(inst.mParent);
			let preheader = loop?.Preheader;
			if (preheader == null)
				continue;
			// If the vector or the element that we insert into it are instructions that are defined in this loop then we can't hoist this instruction.
			bool isVariant = false;
			for (let operand in inst.Operands)
			{
				let def = operand as Instruction;
				isVariant |= (def != null) && loop.Contains(def.mParent);
			}
			if (isVariant)
				continue;
			// We can hoist this instruction. Move it to the pre-header.
			inst.MoveBefore(preheader.Terminator);
			mCSEBlocks.Add(preheader);
		}
		// Make a list of all reachable blocks in our CSE queue. Sort blocks by domination. This ensures we visit a block after all blocks dominating it
		// are visited.
		let work = scope List<BasicBlock>();
		for (let block in mCSEBlocks)
		{
			if (mDominators.IsReachable(block))
				work.Add(block);
		}
		work.Sort(scope (a, b) => mDominators.GetNode(a).mDFSIn <=> mDominators.GetNode(b).mDFSIn);
		// Perform O(N^2) search over the gather/shuffle sequences and merge identical instructions.
		// TODO: We can further optimize this scan if we split the instructions into different buckets based on the insert lane.
		let visited = scope List<Instruction>();
		for (let block in work)
		{
			// For all instructions in blocks containing gather sequences:
			for (Instruction inst = block.mFirst, next = null; inst != null; inst = next)
			{
				next = inst.mNext;
				if (IsDeleted(inst))
					continue;
				let opcode = inst.mOpcode;
				if ((opcode != .InsertElement) && (opcode != .ExtractElement) && (opcode != .ShuffleVector) && !mGatherShuffleExtractSeq.Contains(inst))
					continue;
				// Check if we can replace this instruction with any of the visited instructions.
				if (!ReplaceByVisited(inst, visited))
					visited.Add(inst);
			}
		}
		mCSEBlocks.Clear();
		mGatherShuffleExtractSeq.Clear();
	}
}
