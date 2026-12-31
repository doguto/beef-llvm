// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeVectorTypes.cpp (DAGTypeLegalizer::SplitVecRes_VECTOR_SHUFFLE)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// The low and high parts of the original input give four input vectors. This finds shuffles of them for each half of the result.
class ShuffleSplitter
{
	const int cInputs = 4;

	readonly SelectionDAG mDAG;
	readonly SDLoc mLoc;
	readonly EVT mType;
	readonly int mCount;
	SDValue[cInputs] mInputs;

	public this(SelectionDAG dag, SDLoc loc, SDValue[cInputs] inputs)
	{
		mDAG = dag;
		mLoc = loc;
		mInputs = inputs;
		mType = inputs[0].Type;
		mCount = mType.Count;
	}

	static bool IsConstant(SDValue value) => (value.mResNo == 0) && (SDPattern.IsConstantSplatVector(value.mNode, ?) || SDPattern.IsBuildVectorOfConstants(value.mNode));

	SDValue BuildVector(SDValue input1, SDValue input2, Span<int32> mask)
	{
		let elementType = mType.Scalar;
		let ops = scope List<SDValue>();
		for (int i < mCount)
		{
			let idx = mask[i];
			if (idx == -1)
			{
				ops.Add(mDAG.GetPoison(elementType));
				continue;
			}
			var op = (idx >= mCount) ? input2[idx - mCount] : input1[idx];
			// Make the type of all elements the same as the element type.
			if (op.Type.BitsGT(elementType))
				op = mDAG.GetNode(ISD.TRUNCATE, mLoc, elementType, op);
			ops.Add(op);
		}
		return mDAG.GetBuildVector(mType, mLoc, ops);
	}

	/// Try to pack incoming shuffles/inputs.
	void PeekThroughShuffles(List<int32> mask)
	{
		UniteShuffles(mask);
		SimplifyConcats(mask);
		while (RemoveShuffles(mask))
		{
		}
	}

	/// Uses the operands of shuffles instead of shuffles themselves, where there are two of the same operands.
	void UniteShuffles(List<int32> mask)
	{
		let keys = scope List<(SDValue, SDValue)>();
		let uses = scope List<List<int>>();
		defer { ClearAndDeleteItems!(uses); }
		List<int> GetUses(SDValue a, SDValue b)
		{
			for (int i < keys.Count)
			{
				if ((keys[i].0 == a) && (keys[i].1 == b))
					return uses[i];
			}
			keys.Add((a, b));
			uses.Add(new .());
			return uses.Back;
		}
		for (int idx < cInputs)
		{
			let shuffle = mInputs[idx].mNode as ShuffleVectorSDNode;
			if ((shuffle == null) || (shuffle[0].Type != mInputs[idx].Type))
				continue;
			GetUses(shuffle[0], shuffle[1]).Add(idx);
			GetUses(shuffle[1], shuffle[0]).Add(idx);
		}
		for (int k < keys.Count)
		{
			let key = keys[k];
			let indices = uses[k];
			if (indices.Count < 2)
				continue;
			// 1. Adjust mask.
			for (var idx in ref mask)
			{
				if (idx == -1)
					continue;
				int input = idx / mCount;
				if (mInputs[input].IsUndef)
				{
					idx = -1;
					continue;
				}
				let shuffle = mInputs[input].mNode as ShuffleVectorSDNode;
				if ((shuffle == null) || !indices.Contains(input))
					continue;
				int maskElt = shuffle.Mask[idx % mCount];
				idx = (maskElt == -1) ? -1 : (int32)(maskElt % mCount + indices[(shuffle[maskElt / mCount] == key.0) ? 0 : 1] * mCount);
			}
			// 2. Update inputs.
			mInputs[indices[0]] = key.0;
			mInputs[indices[1]] = key.1;
			// Clear the pair data.
			indices.Clear();
			GetUses(key.1, key.0).Clear();
		}
	}

	/// Check if any concat_vectors can be simplified.
	void SimplifyConcats(List<int32> mask)
	{
		bool[2 * cInputs] usedSubVector = default;
		int numUsed = 0;
		for (var idx in ref mask)
		{
			if (idx == -1)
				continue;
			int index = idx / mCount;
			let input = mInputs[index];
			if (input.IsUndef)
			{
				idx = -1;
				continue;
			}
			let typeAction = mDAG.mTLI.GetTypeAction(input.Type);
			if ((input.Opcode == ISD.CONCAT_VECTORS) && (input.NumOperands == 2) && !input[1].IsUndef && ((typeAction == .Legal) || (typeAction == .WidenVector)))
			{
				ref bool isUsed = ref usedSubVector[2 * index + (idx % mCount) / (mCount / 2)];
				if (!isUsed)
					numUsed++;
				isUsed = true;
			}
		}
		if (numUsed <= 1)
			return;
		// Inputs of which one half is used, and which half.
		let halves = scope List<(int input, int half)>();
		for (int i < cInputs)
		{
			if (usedSubVector[2 * i] != usedSubVector[2 * i + 1])
				halves.Add((i, usedSubVector[2 * i] ? 0 : 1));
		}
		if (halves.Count < 2)
			return;
		// Adjust mask.
		for (var idx in ref mask)
		{
			if (idx == -1)
				continue;
			int index = idx / mCount;
			for (int pair = 0; pair < halves.Count; pair += 2)
			{
				let first = halves[pair].input;
				let last = halves[Math.Min(pair + 1, halves.Count - 1)].input;
				if ((first != index) && (last != index))
					continue;
				idx = (int32)(first * mCount + (idx % mCount) % (mCount / 2) + ((index == first) ? 0 : (mCount / 2)));
				break;
			}
		}
		// Adjust inputs.
		for (int pair = 0; pair < halves.Count; pair += 2)
		{
			let first = halves[pair];
			let last = halves[Math.Min(pair + 1, halves.Count - 1)];
			mInputs[first.input] = mDAG.GetNode(ISD.CONCAT_VECTORS, mLoc, mInputs[first.input].Type, mInputs[first.input][first.half], mInputs[last.input][last.half]);
		}
	}

	/// Try to remove extra shuffles (except broadcasts) and shuffles with the reused operands.
	bool RemoveShuffles(List<int32> mask)
	{
		bool changed = false;
		for (int i < cInputs)
		{
			let shuffle = mInputs[i].mNode as ShuffleVectorSDNode;
			if ((shuffle == null) || (shuffle[0].Type != mType))
				continue;
			int op = -1;
			if (!mInputs[i].HasOneUse && shuffle[1].IsUndef && !shuffle.IsSplat)
				op = 0;
			else if (!mInputs[i].HasOneUse && !shuffle[1].IsUndef)
			{
				// Find the only used operand, if possible.
				for (var idx in ref mask)
				{
					if ((idx == -1) || (idx / mCount != i))
						continue;
					int maskElt = shuffle.Mask[idx % mCount];
					if (maskElt == -1)
					{
						idx = -1;
						continue;
					}
					int opIdx = maskElt / mCount;
					if (op == -1)
						op = opIdx;
					else if (op != opIdx)
					{
						op = -1;
						break;
					}
				}
			}
			if (op < 0)
			{
				// Try to check if one of the shuffle operands is used already.
				for (int opIdx < 2)
				{
					if (shuffle[opIdx].IsUndef)
						continue;
					int foundOp = 0;
					while ((foundOp < cInputs) && (mInputs[foundOp] != shuffle[opIdx]))
						foundOp++;
					if (foundOp == cInputs)
						continue;
					// Found that operand is used already.
					// 1. Fix the mask for the reused operand.
					for (var idx in ref mask)
					{
						if ((idx == -1) || (idx / mCount != i))
							continue;
						int maskElt = shuffle.Mask[idx % mCount];
						if (maskElt == -1)
							idx = -1;
						else if (opIdx == maskElt / mCount)
							idx = (int32)(maskElt % mCount + foundOp * mCount);
					}
					// 2. Set Op to the unused OpIdx.
					op = (opIdx + 1) % 2;
					break;
				}
			}
			if (op >= 0)
			{
				changed = true;
				mInputs[i] = shuffle[op];
				// Adjust mask.
				for (var idx in ref mask)
				{
					if ((idx == -1) || (idx / mCount != i))
						continue;
					int maskElt = shuffle.Mask[idx % mCount];
					// An undefined element belongs to no operand.
					if ((maskElt < 0) || (maskElt / mCount != op))
						continue;
					idx = (int32)(maskElt % mCount + i * mCount);
				}
			}
		}
		return changed;
	}

	/// Process unique inputs.
	void MakeUniqueInputs(List<int32> mask)
	{
		let uniqueInputs = scope SetVector<SDValue>();
		let uniqueConstantInputs = scope SetVector<SDValue>();
		for (let input in mInputs)
		{
			if (IsConstant(input))
				uniqueConstantInputs.Add(input);
			else if (!input.IsUndef)
				uniqueInputs.Add(input);
		}
		// Adjust mask in case of reused inputs. Also, need to insert constant inputs at first, otherwise it affects the final outcome.
		if (uniqueInputs.Count == cInputs)
			return;
		let constNum = uniqueConstantInputs.Count;
		for (var idx in ref mask)
		{
			if (idx == -1)
				continue;
			let input = mInputs[idx / mCount];
			if (input.IsUndef)
			{
				idx = -1;
				continue;
			}
			int position = uniqueConstantInputs.mItems.IndexOf(input);
			if (position < 0)
				position = uniqueInputs.mItems.IndexOf(input) + constNum;
			idx = (int32)(idx % mCount + mCount * position);
		}
		for (int i < constNum)
			mInputs[i] = uniqueConstantInputs.mItems[i];
		for (int i < uniqueInputs.Count)
			mInputs[i + constNum] = uniqueInputs.mItems[i];
	}

	SDValue Shuffle(SDValue a, SDValue b, Span<int32> mask) => ((a.Opcode == ISD.BUILD_VECTOR) && (b.Opcode == ISD.BUILD_VECTOR)) ? BuildVector(a, b, mask) :
		mDAG.GetVectorShuffle(mType, mLoc, a, b, mask);

	/// If Lo or Hi uses elements from at most two of the four input vectors, then express it as a vector shuffle of those two inputs. Otherwise extract the input
	/// elements by hand and construct the Lo/Hi output using a BUILD_VECTOR.
	public void Run(Span<int32> nodeMask, ref SDValue lo, ref SDValue hi)
	{
		let origMask = scope List<int32>()..AddRange(nodeMask);
		PeekThroughShuffles(origMask);
		MakeUniqueInputs(origMask);
		let origInputs = mInputs;
		for (int high < 2)
		{
			// Build a shuffle mask for the output, discovering on the fly which input vectors to use as shuffle operands.
			let mask = scope List<int32>();
			for (int i < mCount)
				mask.Add(origMask[high * mCount + i]);
			for (int i < mCount * (cInputs - 1))
				mask.Add(-1);
			PeekThroughShuffles(mask);
			MakeUniqueInputs(mask);
			let tmpInputs = mInputs;
			SDValue output = default;
			// Track changes in the output registers.
			int usedIdx = -1;
			var secondIteration = false;
			VectorUtils.ProcessShuffleMasks(mask, cInputs, cInputs, 1, scope [&] () => { output = mDAG.GetUndef(mType); },
				scope [&] (regMask, idx, dest) =>
				{
					if (mInputs[idx].Opcode == ISD.BUILD_VECTOR)
						output = BuildVector(mInputs[idx], mInputs[idx], regMask);
					else
						output = mDAG.GetVectorShuffle(mType, mLoc, mInputs[idx], mDAG.GetUndef(mType), regMask);
					mInputs[idx] = output;
				}, scope [&] (regMask, idx1, idx2, isNewReg) =>
				{
					if (usedIdx < 0)
						usedIdx = idx1;
					else if (usedIdx == idx1)
						secondIteration = true;
					output = secondIteration ? Shuffle(mInputs[idx1], mInputs[idx2], regMask) : Shuffle(tmpInputs[idx1], tmpInputs[idx2], regMask);
					mInputs[idx1] = output;
				});
			if (high == 0)
				lo = output;
			else
				hi = output;
			mInputs = origInputs;
		}
	}
}
