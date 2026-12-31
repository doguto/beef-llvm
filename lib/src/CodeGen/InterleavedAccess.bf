// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/InterleavedAccessPass.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

/// Turns wide loads whose lanes are taken apart, and wide stores of lanes put together, into what the target can do best.
///
/// Loads and stores with a mask, and the interleave intrinsics, stay as they are: no target here does more with them.
class InterleavedAccess
{
	DominatorTree mTree;
	TargetLowering mLowering;
	int mMaxFactor;
	List<Instruction> mDead = new .() ~ delete _;

	public static bool Run(IRFunction func, TargetLowering lowering, DominatorTree tree)
	{
		let pass = scope InterleavedAccess();
		pass.mTree = tree;
		pass.mLowering = lowering;
		pass.mMaxFactor = lowering.MaxSupportedInterleaveFactor;
		return pass.Run(func);
	}

	bool Run(IRFunction func)
	{
		bool changed = false;
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.mOpcode == .Load)
					changed |= LowerLoad((MemoryInst)inst);
				else if (inst.mOpcode == .Store)
					changed |= LowerStore((MemoryInst)inst);
			}
		}
		for (let inst in mDead)
			inst.EraseFromParent();
		return changed;
	}

	void AddDead(Instruction inst)
	{
		if (!mDead.Contains(inst))
			mDead.Add(inst);
	}

	bool LowerLoad(MemoryInst load)
	{
		if (!load.mType.IsVector || load.mType.IsScalableVector || !load.IsSimple)
			return false;
		// Extracts and binary operators can use the shuffles instead of the load, maybe.
		let shuffles = scope List<ShuffleVectorInst>();
		let extracts = scope List<Instruction>();
		let operatorShuffles = scope List<ShuffleVectorInst>();
		for (let user in load.Users)
		{
			let inst = user as Instruction;
			if ((inst != null) && (inst.mOpcode == .ExtractElement) && (inst.GetOperand(1) is ConstantInt))
			{
				extracts.Add(inst);
				continue;
			}
			if ((inst != null) && inst.IsBinaryOp && !inst.HasNUses(0))
			{
				bool onlyShuffles = true;
				for (let other in inst.Users)
				{
					let shuffle = other as ShuffleVectorInst;
					if ((shuffle == null) || !(shuffle.GetOperand(1) is UndefValue))
						onlyShuffles = false;
				}
				if (onlyShuffles)
				{
					for (let other in inst.Users)
					{
						if (!operatorShuffles.Contains((ShuffleVectorInst)other))
							operatorShuffles.Add((ShuffleVectorInst)other);
					}
					continue;
				}
			}
			let shuffle = user as ShuffleVectorInst;
			if ((shuffle == null) || !(shuffle.GetOperand(1) is UndefValue))
				return false;
			shuffles.Add(shuffle);
		}
		if (shuffles.IsEmpty && operatorShuffles.IsEmpty)
			return false;

		let first = shuffles.IsEmpty ? operatorShuffles[0] : shuffles[0];
		let factor = GetDeinterleaveFactor(first.mMask, (.)load.mType.NumElements);
		if (factor == 0)
			return false;
		// All have to have the same type and factor.
		let indices = scope List<int32>();
		for (let shuffle in shuffles)
		{
			let index = ShuffleVectorInst.DeinterleaveIndex(shuffle.mMask, factor);
			if ((shuffle.mType != first.mType) || (index < 0))
				return false;
			indices.Add((.)index);
		}
		for (let shuffle in operatorShuffles)
		{
			let index = ShuffleVectorInst.DeinterleaveIndex(shuffle.mMask, factor);
			if ((shuffle.mType != first.mType) || (index < 0))
				return false;
			let op = (Instruction)shuffle.GetOperand(0);
			if (op.GetOperand(0) == load)
				indices.Add((.)index);
			if (op.GetOperand(1) == load)
				indices.Add((.)index);
		}

		if (!ReplaceExtracts(extracts, shuffles))
			return false;
		ReplaceOperatorShuffles(operatorShuffles, shuffles, load);
		if (!mLowering.LowerInterleavedLoad(load, shuffles, indices, factor))
			return !extracts.IsEmpty || !operatorShuffles.IsEmpty;
		for (let shuffle in shuffles)
			AddDead(shuffle);
		AddDead(load);
		return true;
	}

	/// Every how many lanes the mask takes one, or 0.
	int GetDeinterleaveFactor(Span<int32> mask, int loadedCount)
	{
		if (mask.Length < 2)
			return 0;
		for (int factor = 2; factor <= mMaxFactor; factor++)
		{
			// The new load must not be wider.
			if (mask.Length * factor > loadedCount)
				return 0;
			if (ShuffleVectorInst.DeinterleaveIndex(mask, factor) >= 0)
				return factor;
		}
		return 0;
	}

	/// Turns shuffle(op(x, y)) into op(shuffle(x), shuffle(y)).
	void ReplaceOperatorShuffles(List<ShuffleVectorInst> operatorShuffles, List<ShuffleVectorInst> shuffles, Instruction load)
	{
		for (let shuffle in operatorShuffles)
		{
			let op = (Instruction)shuffle.GetOperand(0);
			ShuffleVectorInst Create(Value value)
			{
				let result = new ShuffleVectorInst(shuffle.mType, value, value.Context.GetPoison(value.mType), shuffle.mMask);
				result.InsertBefore(shuffle);
				result.SetName(shuffle.Name);
				return result;
			}
			let left = Create(op.GetOperand(0)), right = Create(op.GetOperand(1));
			let result = Instruction.CreateWithCopiedFlags(op.mOpcode, left, right, op);
			result.InsertBefore(shuffle);
			result.SetName(op.Name);
			shuffle.ReplaceAllUsesWith(result);
			Local.RecursivelyDeleteTriviallyDeadInstructions(shuffle);
			if (left.GetOperand(0) == load)
				shuffles.Add(left);
			if (right.GetOperand(0) == load)
				shuffles.Add(right);
		}
	}

	/// Takes elements from the shuffles instead of the load, if all of them can be found there.
	bool ReplaceExtracts(List<Instruction> extracts, List<ShuffleVectorInst> shuffles)
	{
		if (extracts.IsEmpty)
			return true;
		let replacements = scope List<(ShuffleVectorInst mShuffle, int mIndex)>();
		for (let extract in extracts)
		{
			let index = ((ConstantInt)extract.GetOperand(1)).mValue.SExtValue;
			bool found = false;
			for (let shuffle in shuffles)
			{
				if (!mTree.Dominates(shuffle, extract))
					continue;
				let position = (index == (int32)index) ? shuffle.mMask.IndexOf((int32)index) : -1;
				if (position < 0)
					continue;
				replacements.Add((shuffle, position));
				found = true;
				break;
			}
			if (!found)
				return false;
		}
		for (int i < extracts.Count)
		{
			let builder = scope FoldingBuilder(extracts[i]);
			extracts[i].ReplaceAllUsesWith(builder.CreateExtractElement(replacements[i].mShuffle, (uint64)replacements[i].mIndex));
			extracts[i].EraseFromParent();
		}
		return true;
	}

	bool LowerStore(MemoryInst store)
	{
		if (!store.IsSimple)
			return false;
		let shuffle = store.GetOperand(0) as ShuffleVectorInst;
		if ((shuffle == null) || !shuffle.HasOneUse || shuffle.mType.IsScalableVector || (shuffle.mMask.Count < 4))
			return false;
		for (int factor = 2; factor <= mMaxFactor; factor++)
		{
			if (!shuffle.IsInterleave(factor))
				continue;
			if (!mLowering.LowerInterleavedStore(store, shuffle, factor))
				return false;
			AddDead(store);
			AddDead(shuffle);
			return true;
		}
		return false;
	}
}
