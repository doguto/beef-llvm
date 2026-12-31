// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86PartialReduction.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.Target;

/// Finds sums over vectors, also ones that a loop accumulates, and changes their terms so that selection sees that pmaddwd or
/// psadbw can compute parts of the sum.
class X86PartialReduction
{
	X86Subtarget mSubtarget;
	DataLayout mLayout;

	public static bool Run(IRFunction func, X86Subtarget subtarget)
	{
		let pass = scope X86PartialReduction();
		pass.mSubtarget = subtarget;
		pass.mLayout = func.mFirst.mFirst.DataLayout;
		bool changed = false;
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.mOpcode != .ExtractElement)
					continue;
				let root = MatchAddReduction(inst, let inOneBlock);
				if (root == null)
					continue;
				let leaves = scope List<Instruction>();
				CollectLeaves(root, leaves);
				for (let leaf in leaves)
				{
					if (pass.ReplaceMultiplyAdd(leaf, inOneBlock))
						changed = true;
					// Selection handles sums of differences at the root better.
					else if ((leaf != root) && pass.ReplaceSumOfDifferences(leaf))
						changed = true;
				}
			}
		}
		return changed;
	}

	static bool IsExtension(Value value, BasicBlock block, int bits)
	{
		let cast = value as Instruction;
		return (cast != null) && (cast.mParent == block) && ((cast.mOpcode == .SExt) || (cast.mOpcode == .ZExt)) &&
			(cast.GetOperand(0).mType.ScalarSizeInBits <= bits);
	}
	static bool IsFreeTruncation(Value value, BasicBlock block, int bits) => IsExtension(value, block, bits) || (value is Constant);

	/// Whether selection will use vpdpbusd. Belongs together with what finds multiplications of extended values there.
	bool MatchesDotProduct(Instruction multiply)
	{
		if (!mSubtarget.HasVNNI && !mSubtarget.HasAVXVNNI)
			return false;
		var left = multiply.GetOperand(0), right = multiply.GetOperand(1);
		if (IsSExtInst(left))
			Swap!(left, right);
		// The first operand is unsigned, the other one signed.
		if (!IsFreeTruncation(left, multiply.mParent, 8) || (ValueTracking.ComputeKnownBits(left, mLayout).CountMaxActiveBits > 8))
			return false;
		return IsFreeTruncation(right, multiply.mParent, 8) && (ValueTracking.ComputeMaxSignificantBits(right, mLayout) <= 8);
	}

	bool CanShrink(Value value, Instruction multiply)
	{
		if (IsFreeTruncation(value, multiply.mParent, 16) && (ValueTracking.ComputeNumSignBits(value, mLayout, null, multiply) > 16))
			return true;
		// Selection can truncate through an addition or subtraction if that is free for the inputs.
		let op = value as Instruction;
		return (op != null) && op.IsBinaryOp && (op.mParent == multiply.mParent) && IsFreeTruncation(op.GetOperand(0), op.mParent, 16) &&
			IsFreeTruncation(op.GetOperand(1), op.mParent, 16) && (ValueTracking.ComputeNumSignBits(value, mLayout, null, multiply) > 16);
	}

	static bool HasInt32Elements(Instruction inst) => inst.mType.ScalarType.IsIntegerOf(32);

	bool ReplaceMultiplyAdd(Instruction multiply, bool inOneBlock)
	{
		if (!mSubtarget.HasSSE2 || ((int)multiply.mType.ElementCount.mCount < 8) || !HasInt32Elements(multiply) || (multiply.mOpcode != .Mul))
			return false;
		let left = multiply.GetOperand(0), right = multiply.GetOperand(1);
		// Selection does this within one block.
		if (inOneBlock && MatchesDotProduct(multiply))
			return false;
		// Without SSE4.1 the extensions need several steps, so that truncating them again costs nothing even if others use them.
		if (mSubtarget.HasSSE41)
		{
			if (left == right)
			{
				if (!(left is Constant) && !left.HasNUses(2))
					return false;
			}
			else if ((!(left is Constant) && !left.HasOneUse) || (!(right is Constant) && !right.HasOneUse))
				return false;
		}
		if (!CanShrink(left, multiply) && !CanShrink(right, multiply))
			return false;

		// Selection makes pmaddwd out of a sum of even and odd elements.
		let builder = scope FoldingBuilder(multiply);
		let count = (int)multiply.mType.ElementCount.mCount;
		let even = scope List<int32>(), odd = scope List<int32>(), all = scope List<int32>();
		for (int i < count / 2)
		{
			even.Add((.)(i * 2));
			odd.Add((.)(i * 2 + 1));
		}
		for (int i < count)
			all.Add((.)i);
		let product = builder.CreateMul(left, right);
		let evenElements = builder.CreateShuffleVector(product, product, even);
		let oddElements = builder.CreateShuffleVector(product, product, odd);
		let sum = builder.CreateAdd(evenElements, oddElements);
		multiply.ReplaceAllUsesWith(builder.CreateShuffleVector(sum, Constant.NullValue(sum.mType), all));
		multiply.EraseFromParent();
		return true;
	}

	/// The vector of bytes that value extends with zeros, or null.
	static Value ZeroExtendedBytes(Value value)
	{
		let widening = value as Instruction;
		return ((widening != null) && (widening.mOpcode == .ZExt) && widening.GetOperand(0).mType.ScalarType.IsIntegerOf(8)) ? widening.GetOperand(0) : null;
	}

	bool ReplaceSumOfDifferences(Instruction absolute)
	{
		if (!mSubtarget.HasSSE2 || !HasInt32Elements(absolute))
			return false;
		Value difference = null;
		let call = absolute as CallBase;
		if ((call != null) && (call.IntrinsicID == .Abs))
			difference = call.GetOperand(0);
		else
		{
			Value other = null;
			if ((absolute.mOpcode != .Select) || (ValueTracking.MatchSelectPattern(absolute, ref difference, ref other).mFlavor != .Abs))
				return false;
		}
		let subtraction = difference as Instruction;
		if ((subtraction == null) || (subtraction.mOpcode != .Sub))
			return false;
		var left = ZeroExtendedBytes(subtraction.GetOperand(0)), right = ZeroExtendedBytes(subtraction.GetOperand(1));
		if ((left == null) || (right == null))
			return false;

		let builder = scope FoldingBuilder(absolute);
		let originalCount = (int)absolute.mType.ElementCount.mCount;
		var count = originalCount;
		IntrinsicID intrinsic = .X86Sse2PsadBw;
		int width = 16;
		if (mSubtarget.HasBWI && (count >= 64))
		{
			intrinsic = .X86Avx512PsadBw512;
			width = 64;
		}
		else if (mSubtarget.HasAVX2 && (count >= 32))
		{
			intrinsic = .X86Avx2PsadBw;
			width = 32;
		}
		if (count < 16)
		{
			// Fill up with zeros.
			let mask = Widening(count, 16, scope .());
			let zero = Constant.NullValue(left.mType);
			left = builder.CreateShuffleVector(left, zero, mask);
			right = builder.CreateShuffleVector(right, zero, mask);
			count = 16;
		}
		let resultType = IRType.Vector(absolute.Context.GetInt(32), .((.)(width / 4), false));
		let parts = scope List<Value>();
		for (int i < count / width)
		{
			let mask = Sequence(i * width, width, scope .());
			let a = builder.CreateShuffleVector(left, left, mask);
			let b = builder.CreateShuffleVector(right, left, mask);
			parts.Add(builder.CreateBitCast(builder.CreateIntrinsic(intrinsic, default, scope Value[](a, b), .(), ""), resultType));
		}
		for (var pairs = parts.Count / 2; pairs > 0; pairs /= 2)
		{
			let mask = Sequence(0, (int)parts[0].mType.ElementCount.mCount * 2, scope .());
			for (int i < pairs)
				parts[i] = builder.CreateShuffleVector(parts[i * 2], parts[i * 2 + 1], mask);
		}
		// The result has a quarter of the elements. The rest is zero.
		var result = parts[0];
		if (originalCount == 2)
			result = builder.CreateShuffleVector(result, result, scope int32[](0, 1));
		else if (originalCount >= 8)
			result = builder.CreateShuffleVector(result, Constant.NullValue(result.mType),
				Widening((int)result.mType.ElementCount.mCount, originalCount, scope .()));
		absolute.ReplaceAllUsesWith(result);
		absolute.EraseFromParent();
		return true;
	}

	static List<int32> Sequence(int start, int count, List<int32> mask)
	{
		for (int i < count)
			mask.Add((.)(start + i));
		return mask;
	}

	/// All elements of the first input and then only ones of the second.
	static List<int32> Widening(int count, int newCount, List<int32> mask)
	{
		Sequence(0, count, mask);
		for (int i = count; i < newCount; i++)
			mask.Add((.)(i % count + count));
		return mask;
	}

	/// The vector whose elements a pyramid of shuffles and additions sums up in the extracted element, or null.
	static Value MatchAddReduction(Instruction extract, out bool inOneBlock)
	{
		inOneBlock = true;
		let index = extract.GetOperand(1) as ConstantInt;
		if ((index == null) || !index.mValue.IsZero)
			return null;
		let last = extract.GetOperand(0) as Instruction;
		if ((last == null) || (last.mOpcode != .Add) || !last.HasOneUse)
			return null;
		if (extract.mParent != last.mParent)
			inOneBlock = false;
		let count = (int)last.mType.ElementCount.mCount;
		if (!MathExtras.IsPowerOf2((.)count) || last.mType.IsScalableVector)
			return null;
		Value value = last;
		for (int width = 1; width < count; width *= 2)
		{
			let sum = value as Instruction;
			if ((sum == null) || (sum.mOpcode != .Add))
				return null;
			if (extract.mParent != sum.mParent)
				inOneBlock = false;
			// All but the last addition have two users: a shuffle and the next addition.
			if ((width != 1) && !sum.HasNUses(2))
				return null;
			var shuffle = sum.GetOperand(0) as ShuffleVectorInst;
			if (shuffle != null)
				value = sum.GetOperand(1);
			else
			{
				shuffle = sum.GetOperand(1) as ShuffleVectorInst;
				value = sum.GetOperand(0);
			}
			if ((shuffle == null) || (shuffle.GetOperand(0) != value))
				return null;
			for (int i < width)
			{
				if (shuffle.mMask[i] != width + i)
					return null;
			}
		}
		return value;
	}

	/// Whether a chain of operators without other users leads from the phi node to op.
	static bool IsReachableFromPhi(PHINode phi, Instruction op)
	{
		if (!phi.HasOneUse)
			return false;
		var user = (Instruction)phi.mUseList.mUser;
		if (user == op)
			return true;
		while (user.HasOneUse && (user.mOpcode == op.mOpcode))
			user = (Instruction)user.mUseList.mUser;
		return user == op;
	}

	/// The terms of the sum, also behind phi nodes. The root has one more use, in the shuffles.
	static void CollectLeaves(Value root, List<Instruction> leaves)
	{
		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>();
		worklist.Add(root);
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack() as Instruction;
			if ((inst == null) || !visited.Add(inst))
				continue;
			let extraUses = (inst == root) ? 1 : 0;
			if (let phi = inst as PHINode)
			{
				if (!phi.HasNUses(1 + extraUses))
					break;
				for (int i < phi.NumIncoming)
					worklist.Add(phi.GetIncomingValue(i));
				continue;
			}
			if (inst.mOpcode == .Add)
			{
				if (inst.HasNUses(1 + extraUses))
				{
					worklist.Add(inst.GetOperand(0));
					worklist.Add(inst.GetOperand(1));
					continue;
				}
				// The other use may be in a phi node that forms a loop with this addition.
				if (inst.HasNUses(2 + extraUses))
				{
					PHINode found = null;
					for (let user in inst.Users)
					{
						let phi = user as PHINode;
						if ((phi != null) && !visited.Contains(phi))
							found = phi;
					}
					if ((found == null) || (found.NumIncoming != 2) || !IsReachableFromPhi(found, inst))
						continue;
					worklist.Add(inst.GetOperand(0));
					worklist.Add(inst.GetOperand(1));
				}
			}
			if (inst.HasNUses(1 + extraUses))
				leaves.Add(inst);
		}
	}
}
