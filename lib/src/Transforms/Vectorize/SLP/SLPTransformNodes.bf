// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::transformNodes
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
	/// Scalars by their key and subkey, in the order of the first appearance.
	class ScalarGroups
	{
		public class Group
		{
			public int mKey;
			public List<int> mSubKeys = new .() ~ delete _;
			public List<List<Value>> mValues = new .() ~ DeleteContainerAndItems!(_);
		}

		public List<Group> mGroups = new .() ~ DeleteContainerAndItems!(_);
		Dictionary<int, Group> mByKey = new .() ~ delete _;

		public Group Get(int key)
		{
			if (!mByKey.TryGetValue(key, var group))
			{
				mByKey[key] = group = new .();
				group.mKey = key;
				mGroups.Add(group);
			}
			return group;
		}
	}

	/// Gives loads of one block whose distance is known the same key.
	public class LoadKeys
	{
		BoUpSLP mR;
		Dictionary<SLPKey, List<MemoryInst>> mLoads = new .() ~ DeleteDictionaryAndValues!(_);

		public this(BoUpSLP r)
		{
			mR = r;
		}

		public int KeyOf(int originalKey, MemoryInst load)
		{
			let key = Combine(HashOfObject(load.mParent), originalKey);
			let pointer = ValueTracking.GetUnderlyingObject(load.Pointer, mR.mOptions.mRecursionMaxDepth);
			let loads = ListOf(mLoads, SLPKey(pointer, key, null));
			for (let other in loads)
			{
				if (PointerDistance.GetPointersDiff(other.mType, other.Pointer, load.mType, load.Pointer, mR.mLayout, mR.mEvolution, true).HasValue)
					return HashOfObject(other.Pointer);
			}
			for (let other in loads)
			{
				if (mR.ArePointersCompatible(other.Pointer, load.Pointer))
					return HashOfObject(other.Pointer);
			}
			if (loads.Count > 2)
				return HashOfObject(loads.Back.Pointer);
			loads.Add(load);
			return HashOfObject(load.Pointer);
		}
	}

	/// Try to "cluster" scalar instructions of a gathered node, to be able to build extra vectorized nodes.
	void ReorderGatherNode(TreeEntry entry)
	{
		// Do not reorder nodes if it small (just 2 elements), all-constant or all instructions have same opcode already.
		let scalars = entry.mScalars;
		let count = scalars.Count;
		if ((count == 2) || (entry.HasState && !entry.IsAltShuffle) || AllConstant(scalars))
			return;
		for (int i < entry.mIdx)
		{
			if (mTree[i].IsSame(scalars))
				return;
		}
		let loadKeys = scope LoadKeys(this);
		let groups = scope ScalarGroups();
		let keyToIndex = scope Dictionary<Value, List<int>>();
		defer { for (let list in keyToIndex.Values) delete list; }
		bool isOrdered = true;
		int numInstructions = 0;
		for (int i < count)
		{
			let value = scalars[i];
			int key = 1, subKey = 1;
			let inst = value as Instruction;
			if ((inst != null) && (inst.mOpcode != .ExtractElement) && (inst.mOpcode != .Load) && !inst.IsCast && !IsDeleted(inst) && !IsVectorized(value))
			{
				(key, subKey) = GenerateKeySubkey(value, scope => loadKeys.KeyOf, false);
				numInstructions++;
			}
			let group = groups.Get(key);
			var position = group.mSubKeys.IndexOf(subKey);
			if (isOrdered && !keyToIndex.ContainsKey(value) && !(value is Constant) && !IsOpcode(value, .ExtractElement) && !IsVectorLikeInstWithConstOps(value) &&
				!group.mSubKeys.IsEmpty)
			{
				let previous = (position >= 0) ? group.mValues[position].Back : group.mValues.Back.Back;
				if (keyToIndex[previous].Back != i - 1)
					isOrdered = false;
			}
			let indices = ListOf(keyToIndex, value);
			if (position < 0)
			{
				position = group.mSubKeys.Count;
				group.mSubKeys.Add(subKey);
				group.mValues.Add(new .());
			}
			if (indices.IsEmpty)
				group.mValues[position].Add(value);
			indices.Add(i);
		}
		let subVectors = scope List<(int index, int size)>();
		APInt demanded = .AllOnes((.)count);
		let order = entry.mReorderIndices;
		if (!isOrdered && (numInstructions > 1))
		{
			int current = 0;
			FillMask(order, count, (.)count);
			for (let group in groups.mGroups)
			{
				for (let members in group.mValues)
				{
					int size = 0;
					for (let value in members)
					{
						for (let index in keyToIndex[value])
						{
							order[current] = (.)index;
							scalars[current] = value;
							current++;
							size++;
						}
					}
					if ((size > 1) && (members[0] is Instruction))
					{
						let subVF = GetFloorFullVectorNumberOfElements(scalars[0].mType, size);
						subVectors.Add((current - size, subVF));
						for (int i < subVF)
							demanded.ClearBit((.)(current - size + i));
					}
					else if (!members.IsEmpty && IsConstant(members[0]))
					{
						for (int i = current - size; i < current; i++)
							demanded.ClearBit((.)i);
					}
				}
			}
		}
		// Reuses always require shuffles, so consider it as profitable.
		if (!entry.mReuseShuffleIndices.IsEmpty || order.IsEmpty)
			return;
		// Do simple cost estimation.
		let kind = TargetCostKind.RecipThroughput;
		InstructionCost cost = 0;
		let type = scalars[0].mType;
		let vectorType = GetWidenedType(type, count);
		for (let (index, size) in subVectors)
			cost += ShuffleCost(.InsertSubvector, vectorType, default, kind, index, GetWidenedType(type, size));
		cost += ScalarizationOverhead(type, vectorType, demanded, true, false, kind);
		let mask = scope List<int32>();
		Assign(mask, order);
		bool isTwoSources = false;
		for (int i < count)
		{
			let value = entry.GetOrdered(i);
			if (value is PoisonValue)
				mask[i] = cPoison;
			else if (IsConstant(value) || demanded[i])
				mask[i] = (.)(i + count);
			isTwoSources |= mask[i] >= count;
		}
		cost += ShuffleCost(isTwoSources ? .PermuteTwoSrc : .PermuteSingleSrc, vectorType, mask);
		demanded = .AllOnes((.)count);
		FillMask(mask, count);
		for (int i < count)
		{
			let value = entry.GetOrdered(i);
			if (IsConstant(value))
			{
				demanded.ClearBit((.)i);
				if (!(value is PoisonValue))
					mask[i] = (.)i;
			}
			else
				mask[i] = (.)(i + count);
		}
		InstructionCost buildVectorCost = ScalarizationOverhead(type, vectorType, demanded, true, false, kind);
		if (!demanded.IsAllOnes)
			buildVectorCost += ShuffleCost(.PermuteTwoSrc, vectorType, mask);
		if (cost >= buildVectorCost)
			RestoreOrder(entry);
	}

	static void RestoreOrder(TreeEntry entry)
	{
		let mask = scope List<int32>();
		Assign(mask, entry.mReorderIndices);
		ReorderScalars(entry.mScalars, mask);
		entry.mReorderIndices.Clear();
	}

	static bool IsFPMathOperator(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .FNeg, .FAdd, .FSub, .FMul, .FDiv, .FRem, .FPTrunc, .FPExt, .FCmp: return true;
		case .PHI, .Select, .Call:
			var type = inst.mType;
			while (type.mKind == .Array)
				type = type.ElementType;
			if (type.mKind == .Struct)
			{
				if (type.mContained.IsEmpty)
					return false;
				for (let field in type.mContained)
				{
					if (field != type.mContained[0])
						return false;
				}
				type = type.mContained[0];
			}
			return type.IsFPOrFPVector;
		default: return false;
		}
	}

	public static void IntersectFastMath(ref InstFlags flags, Value value)
	{
		let inst = value as Instruction;
		if ((inst != null) && IsFPMathOperator(inst))
			flags &= inst.mFlags;
	}

	static bool AreContractable(Span<Value> values, InstructionsState state)
	{
		InstFlags flags = .FastMath;
		for (let value in values)
		{
			let inst = value as Instruction;
			if ((inst == null) || state.IsCopyableElement(inst))
				continue;
			let matching = state.GetMatchingMainOpOrAltOp(inst);
			if ((state.mMainOp == matching) || (state.mAltOp == matching))
				IntersectFastMath(ref flags, inst);
		}
		return flags.HasFlag(.AllowContract);
	}

	/// Check if we can convert fadd/fsub sequence to FMAD. Returns the cost of the FMAD, if conversion is possible, invalid cost otherwise.
	public InstructionCost CanConvertToFMA(Span<Value> values, InstructionsState state)
	{
		if (!AreContractable(values, state))
			return .Invalid;
		let operands = scope List<List<Value>>();
		defer { ClearAndDeleteItems!(operands); }
		BuildOperands(state, values, operands);
		let opState = GetSameOpcode(operands[0]);
		// Upstream asks with the state of the additions here, which ignores what the multiplications allow.
		if (!opState.IsValid || opState.IsAltShuffle || (opState.Opcode != .FMul) || !AreContractable(operands[0], state))
			return .Invalid;
		// Compare the costs.
		InstructionCost separateCost = 0, fusedCost = 0;
		let kind = TargetCostKind.RecipThroughput;
		InstFlags flags = .FastMath;
		for (let value in values)
		{
			let inst = value as Instruction;
			if (inst == null)
				continue;
			if (!state.IsCopyableElement(inst))
				IntersectFastMath(ref flags, inst);
			separateCost += InstructionCostOf(inst, kind);
		}
		int numOps = 0;
		for (int i < values.Length)
		{
			let value = values[i];
			if (state.IsCopyableElement(value))
				continue;
			let inst = operands[0][i] as Instruction;
			if ((inst == null) || !inst.HasOneUse || opState.IsCopyableElement(inst))
			{
				if (value is Instruction)
					fusedCost += InstructionCostOf((Instruction)value, kind);
				if (inst != null)
					fusedCost += InstructionCostOf(inst, kind);
				continue;
			}
			numOps++;
			IntersectFastMath(ref flags, inst);
			separateCost += InstructionCostOf(inst, kind);
		}
		fusedCost += numOps * GetFMulAddCost(values[0].mType, flags);
		return (fusedCost < separateCost) ? fusedCost : .Invalid;
	}

	InstructionCost GetFMulAddCost(IRType type, InstFlags flags) =>
		mTarget.GetIntrinsicCostWithLimit(.Fmuladd, type, scope IRType[](type, type, type), flags, .Invalid, .RecipThroughput);

	/// Operands are profitable if they are: 1. At least one constant or 2. Splats or 3. Results in good vectorization opportunity, i.e. may
	/// generate vector nodes and reduce cost of the graph.
	bool AreOperandsProfitable(Instruction inst1, Instruction inst2, InstructionsState state)
	{
		for (int i < OperandCountOf(state.mMainOp))
		{
			let first = OperandOf(inst1, i), second = OperandOf(inst2, i);
			if (!(first is Constant) && !(second is Constant) && (first != second) && (FindBestRootPair(scope (Value first, Value second)[]((first, second)), cScoreSplatLoads) < 0))
				return false;
		}
		return true;
	}

	bool AreReusedScalars(TreeEntry entry, Span<Value> values, Span<TreeEntry> entries, bool inSplitNodes)
	{
		if (entry.IsSame(values))
			return true;
		for (let value in values)
		{
			if (value is PoisonValue)
				continue;
			if (!(value is Instruction))
				return false;
			bool isFound = entry.mScalars.Contains(value);
			for (let other in inSplitNodes ? GetSplitTreeEntries(value) : GetTreeEntries(value))
				isFound |= ContainsEntry(entries, other);
			if (!isFound)
				return false;
		}
		return true;
	}

	/// Checks if the scalars are used in other node.
	bool HasSameVectorNode(TreeEntry entry)
	{
		let scalars = entry.mScalars;
		// Check if the gather node full copy of split node.
		let inst = entry.HasState ? entry.MainOp : FirstInstruction(scalars);
		if (inst == null)
			return false;
		if (entry.HasState)
		{
			let entries = GetTreeEntries(inst);
			for (let other in entries)
			{
				if (AreReusedScalars(other, scalars, entries, false))
					return true;
			}
		}
		let entries = GetSplitTreeEntries(inst);
		for (let other in entries)
		{
			if (AreReusedScalars(other, scalars, entries, true))
				return true;
		}
		return false;
	}

	bool AreAllUsersOfAllVectorized(Span<Value> values)
	{
		for (let value in values)
		{
			if (!(value is PoisonValue) && !AreAllUsersVectorized((Instruction)value, mUserIgnoreList))
				return false;
		}
		return true;
	}

	/// The slice of the gathered scalars is worth an attempt to vectorize it.
	bool IsSliceCandidate(TreeEntry entry, Span<Value> slice, bool isFirst, BitVector processed, int position, ref bool areAllStrided)
	{
		let vf = slice.Length;
		let first = slice[0];
		// If any instruction is vectorized already - do not try again. Reuse the existing node, if it fully matches the slice.
		if ((processed[position] || IsVectorized(first)) && (GetSameValuesTreeEntry(first, slice, true) == null))
			return false;
		// Constant already handled effectively - skip.
		if (AllConstant(slice))
			return false;
		// Do not try to vectorize small splats (less than vector register and only with the single non-undef element).
		let isSplat = IsSplat(slice);
		bool isTwoRegisterSplat = true;
		if (isSplat && (vf == 2))
			isTwoRegisterSplat = GetNumberOfParts(GetWidenedType(first.mType, 2 * vf)) == 2;
		int count = 0;
		for (let value in slice)
		{
			if (value == first)
				count++;
		}
		if (!isFirst && isSplat && isTwoRegisterSplat && (count != ((first is UndefValue) ? vf - 1 : 1)))
			return true;
		if (isSplat)
			return false;
		let state = GetSameOpcode(slice);
		if (!state.IsValid || !AllSameOpcode(slice) || !AllSameBlock(slice) ||
			((state.Opcode == .Load) ? AreKnownNonVectorizableLoads(slice) : !HasFullVectorsOrPowerOf2(first.mType, vf)))
			return false;
		if (vf != 2)
			return true;
		// Try to vectorize reduced values or if all users are vectorized. For expensive instructions extra extracts might be profitable.
		let isCheap = InstructionCostOf(state.mMainOp, .RecipThroughput) < TargetTransformInfo.cExpensive;
		if (((mUserIgnoreList == null) || (entry.mIdx != 0)) && isCheap && !AreAllUsersOfAllVectorized(slice))
			return false;
		if (state.Opcode == .Load)
		{
			let loads = CanVectorizeLoads(slice, first, scope .(), scope .());
			areAllStrided &= (loads == .ScatterVectorize) || (loads == .Gather);
			// Do not vectorize gathers.
			if (loads == .Gather)
			{
				RegisterNonVectorizableLoads(slice);
				// If reductions and the scalars from the root node are analyzed - mark as non-vectorizable reduction.
				if ((mUserIgnoreList != null) && (entry.mIdx == 0))
					AnalyzedReductionVals(slice);
			}
			return (loads != .ScatterVectorize) && (loads != .Gather);
		}
		// Do not vectorize extractelements (handled effectively alread). Do not vectorize non-profitable instructions (with low cost and
		// non-vectorizable operands.)
		if (state.Opcode == .ExtractElement)
			return false;
		let last = (slice[1] is Instruction) ? slice[1] : first;
		return !isCheap || AreOperandsProfitable(state.mMainOp, (Instruction)last, state);
	}

	/// Try to find vectorizable sequences and transform them into a series of insertvector instructions.
	void VectorizeGatheredSlices(TreeEntry entry)
	{
		let all = (Span<Value>)entry.mScalars;
		let type = all[0].mType;
		let minVF = GetMinVF(2 * GetVectorElementSize(all[0]));
		int startIndex = 0;
		int end = all.Length;
		let processed = scope BitVector(end);
		for (int vf = GetFloorFullVectorNumberOfElements(type, all.Length - 1); vf >= minVF; vf = GetFloorFullVectorNumberOfElements(type, vf - 1))
		{
			if (startIndex + vf > end)
				continue;
			let slices = scope List<int>();
			bool areAllStrided = true;
			for (int position = startIndex; position + vf <= end; position += vf)
			{
				if (IsSliceCandidate(entry, all.Slice(position, vf), slices.IsEmpty, processed, position, ref areAllStrided))
					slices.Add(position);
			}
			// Do not try to vectorize if all slides are strided or gathered with vector factor 2 and there are more than 2 slices. Better to handle
			// them in gathered loads analysis, may result in better vectorization.
			if ((vf == 2) && areAllStrided && (slices.Count > 2))
				continue;
			for (let position in slices)
			{
				let slice = all.Slice(position, vf);
				// If any instruction is vectorized already - do not try again.
				let first = FirstInstruction(slice);
				let sameEntry = (first != null) ? GetSameValuesTreeEntry(first, slice) : null;
				let previousSize = mTree.Count;
				BuildTreeRec(slice, 0, .(entry, cPartEdge));
				if ((previousSize + 1 == mTree.Count) && (sameEntry == null))
				{
					let added = mTree[previousSize];
					if (added.IsGather && added.HasState && (added.Opcode != .ExtractElement) && !IsSplat(slice))
					{
						if ((mUserIgnoreList != null) && (entry.mIdx == 0) && (vf == 2))
							AnalyzedReductionVals(slice);
						RemoveLastEntry();
						continue;
					}
				}
				entry.mCombinedEntriesWithIndices.Add((previousSize, position));
				for (int i < vf)
					processed.Add(position + i);
				if (startIndex == position)
					startIndex = position + vf;
				if (end == position + vf)
					end = position;
			}
		}
	}

	void RemoveLastEntry()
	{
		let entry = mTree.PopBack();
		let key = entry.mUserTreeIndex.KeyFor();
		if (mOperandsToTreeEntry.TryGetValue(key, let known) && (known == entry))
			mOperandsToTreeEntry.Remove(key);
		delete entry;
	}

	void CheckStridedAlternative(TreeEntry entry)
	{
		if (entry.mReorderIndices.IsEmpty)
			return;
		let isStore = entry.Opcode == .Store;
		let type = isStore ? entry.MainOp.GetOperand(0).mType : entry.MainOp.mType;
		let vectorType = GetWidenedType(type, entry.mScalars.Count);
		if (IsReverseOrder(entry.mReorderIndices))
			CheckNoStridedAccess(vectorType, ComputeCommonAlignment(entry.mScalars));
		else if (isStore && (entry.mReorderIndices.Count >= 4) && mTarget.IsLegalInterleavedAccessType(vectorType, 2, ((MemoryInst)entry.mScalars[0]).mAlign,
			((MemoryInst)entry.mScalars[0]).Pointer.mType.AddressSpace))
			Unsupported("interleaved stores");
	}

	/// Marks nodes whose operation is done together with that of the user.
	void CombineNode(TreeEntry entry)
	{
		if (entry.mState == .Vectorize)
		{
			switch (entry.Opcode)
			{
			case .Load:
				CheckStridedAlternative(entry);
			case .Select:
				let (id, selectOnly) = ValueTracking.CanConvertToMinOrMaxIntrinsic(entry.mScalars);
				if (id == .None)
					break;
				// This node is a minmax node.
				entry.mCombinedOp = .MinMax;
				let condition = GetOperandEntry(entry, 0);
				// The condition node is part of the combined minmax node.
				if (selectOnly && condition.mUserTreeIndex.IsValid && (condition.mState == .Vectorize))
					condition.mState = .CombinedVectorize;
			case .FSub, .FAdd:
				// Check if possible to convert (a*b)+c to fma.
				if (!entry.mS.IsAddSubLikeOp || !CanConvertToFMA(entry.mScalars, entry.mS).IsValid)
					break;
				// This node is a fmuladd node.
				entry.mCombinedOp = .FMulAdd;
				let product = GetOperandEntry(entry, 0);
				// The FMul node is part of the combined fmuladd node.
				if (product.mUserTreeIndex.IsValid && (product.mState == .Vectorize))
					product.mState = .CombinedVectorize;
			default:
			}
		}
		if (entry.Opcode == .Store)
			CheckStridedAlternative(entry);
	}

	static bool IsGatherOfLoads(TreeEntry entry) => entry.IsGather && entry.HasOpcode(.Load);

	/// The only gathered loads that were added to a small tree are of several blocks.
	bool HasOneNewGatherOfScatteredLoads(int maxSize)
	{
		if (!mTree[0].IsNonPowOf2Vec || (CanonicalGraphSize == TreeSize) || (CanonicalGraphSize > maxSize))
			return false;
		int count = 0;
		for (int i = CanonicalGraphSize; i < mTree.Count; i++)
		{
			if (IsGatherOfLoads(mTree[i]) && !AllSameBlock(mTree[i].mScalars))
				count++;
		}
		return count == 1;
	}

	/// Transforms graph nodes to target specific representations, if profitable.
	public void TransformNodes()
	{
		mBaseGraphSize = mTree.Count;
		// Turn graph transforming mode on and off, when done.
		mIsGraphTransformMode = true;
		defer { mIsGraphTransformMode = false; }
		// Try to reorder gather nodes for better vectorization opportunities.
		for (int i < mBaseGraphSize)
		{
			if (mTree[i].IsGather)
				ReorderGatherNode(mTree[i]);
		}
		// Better to use full gathered loads analysis, if there are only 2 loads gathered nodes each having less than 16 elements.
		int numSmallLoadGathers = 0;
		for (let entry in mTree)
		{
			if (IsGatherOfLoads(entry) && (entry.VectorFactor < 16))
				numSmallLoadGathers++;
		}
		// The tree may grow here, so iterate over nodes, built before.
		for (int i < mBaseGraphSize)
		{
			let entry = mTree[i];
			if (entry.IsGather)
			{
				let scalars = entry.mScalars;
				let isLoad = entry.HasOpcode(.Load);
				// Do not try partial vectorization for small nodes (<= 2), nodes with the same opcode and same parent block or all constants. We use
				// AllSameOpcode instead of IsAltShuffle because we don't want to use interchangeable instruction here.
				if ((scalars.Count <= 2) || mLoadEntriesToVectorize.Contains(i) ||
					(entry.HasState && !isLoad && AllSameOpcode(scalars) && AllSameBlock(scalars)) || AllConstant(scalars) || IsSplat(scalars) ||
					((numSmallLoadGathers == 2) && isLoad))
					continue;
				// Check if the node is a copy of other vector nodes.
				if (HasSameVectorNode(entry))
					continue;
				VectorizeGatheredSlices(entry);
				// Restore ordering, if no extra vectorization happened.
				if (entry.mCombinedEntriesWithIndices.IsEmpty && !entry.mReorderIndices.IsEmpty)
					RestoreOrder(entry);
			}
			if (entry.HasState)
				CombineNode(entry);
		}
		if (mLoadEntriesToVectorize.IsEmpty)
		{
			// Single load node - exit.
			if ((mTree.Count <= 1) && mTree[0].HasOpcode(.Load))
				return;
			// Small graph with small VF - exit.
			if (((mTree.Count <= 3) && (mTree[0].mScalars.Count == 2)) || ((mTree.Count <= 2) && (mUserIgnoreList != null)))
				return;
			if ((mUserIgnoreList != null) && HasOneNewGatherOfScatteredLoads(3))
				return;
		}
		// A list of loads to be gathered during the vectorization process. We can try to vectorize them at the end, if profitable.
		let gatheredLoads = scope List<List<LoadCluster>>();
		let positions = scope Dictionary<SLPKey, int>();
		for (let entry in mTree)
		{
			if (!entry.IsGather || IsSplat(entry.mScalars))
				continue;
			bool hasLoads = entry.HasOpcode(.Load);
			if (!entry.HasState)
			{
				for (let value in entry.mScalars)
					hasLoads |= IsOpcode(value, .Load) && !IsVectorized(value) && !IsDeleted((Instruction)value);
			}
			if (!hasLoads)
				continue;
			for (let value in entry.mScalars)
			{
				if (!IsOpcode(value, .Load))
					continue;
				let load = (MemoryInst)value;
				if (IsDeleted(load) || IsVectorized(load) || !load.IsSimple)
					continue;
				let object = ValueTracking.GetUnderlyingObject(load.Pointer, mOptions.mRecursionMaxDepth);
				let key = SLPKey(load.mParent, HashOfObject(load.mType), object);
				if (!positions.TryGetValue(key, var index))
				{
					positions[key] = index = gatheredLoads.Count;
					gatheredLoads.Add(new .());
				}
				GatherPossiblyVectorizableLoads(scope Value[](value), gatheredLoads[index]);
			}
		}
		// Try to vectorize gathered loads if this is not just a gather of loads.
		if (!gatheredLoads.IsEmpty)
			TryToVectorizeGatheredLoads(gatheredLoads);
		for (let list in gatheredLoads)
			DeleteContainerAndItems!(list);
	}
}
