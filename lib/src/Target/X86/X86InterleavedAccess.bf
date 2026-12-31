// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InterleavedAccess.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// A wide load or store, and the shuffles that take its lanes apart or put them together.
class X86InterleavedAccessGroup
{
	MemoryInst mInst;
	Span<ShuffleVectorInst> mShuffles;
	Span<int32> mIndices;
	int mFactor;
	X86Subtarget mSubtarget;
	FoldingBuilder mBuilder ~ delete _;

	public this(MemoryInst inst, Span<ShuffleVectorInst> shuffles, Span<int32> indices, int factor, X86Subtarget subtarget)
	{
		mInst = inst;
		mShuffles = shuffles;
		mIndices = indices;
		mFactor = factor;
		mSubtarget = subtarget;
		mBuilder = new .(inst);
	}

	bool IsLoad => mInst.mOpcode == .Load;

	/// Whether there is a better sequence for the group.
	public bool IsSupported
	{
		get
		{
			if (!mSubtarget.HasAVX || ((mFactor != 4) && (mFactor != 3)))
				return false;
			let type = mShuffles[0].mType;
			let elementBits = Bits(type.ScalarType);
			if (IsLoad && (mInst.GetOperand(0).mType.AddressSpace != 0))
				return false;
			let bits = Bits(IsLoad ? mInst.mType : type);
			// Stride 4 of 64-bit elements, 4 of each.
			if ((elementBits == 64) && (bits == 1024) && (mFactor == 4))
				return true;
			if ((elementBits == 8) && !IsLoad && (mFactor == 4) && ((bits == 256) || (bits == 512) || (bits == 1024) || (bits == 2048)))
				return true;
			return (elementBits == 8) && (mFactor == 3) && ((bits == 384) || (bits == 768) || (bits == 1536));
		}
	}

	int Bits(IRType type) => (.)mInst.DataLayout.SizeInBits(type);

	Value Shuffle(Value a, Value b, Span<int32> mask) => mBuilder.CreateShuffleVector(a, b, mask);
	Value Shuffle(Value a, Span<int32> mask) => mBuilder.CreateShuffleVector(a, mask);

	/// Adds the numbers from start on.
	static void AddSequence(List<int32> mask, int start, int count)
	{
		for (int i < count)
			mask.Add((.)(start + i));
	}

	/// Takes a shuffle apart into its inputs, or a load into narrow ones.
	void Decompose(Instruction inst, int count, IRType partType, List<Value> parts)
	{
		if (let shuffle = inst as ShuffleVectorInst)
		{
			for (int i < count)
				parts.Add(Shuffle(shuffle.GetOperand(0), shuffle.GetOperand(1), AddSequence(.. scope .(), mIndices[i], (int)partType.NumElements)));
			return;
		}
		// Loads of <16 x i8> give the shuffles for three interleaved vectors what they need in each 128-bit lane.
		var type = partType;
		int loads = count;
		let bits = Bits(inst.mType);
		if ((bits == 768) || (bits == 1536))
		{
			type = IRType.Vector(inst.Context.GetInt(8), .(16, false));
			loads = count * (bits / 384);
		}
		let pointer = inst.GetOperand(0);
		var align = mInst.mAlign;
		let laterAlign = MathExtras.MinAlign(align, (.)(Bits(type) / 8));
		for (int i < loads)
		{
			let address = mBuilder.CreateGEP(type, pointer, scope Value[](mBuilder.GetInt32((.)i)));
			parts.Add(mBuilder.CreateAlignedLoad(type, address, align));
			align = laterAlign;
		}
	}

	static void AddUnpackMask(int count, int elementBits, List<int32> mask, bool isLow) =>
		X86TargetLowering.CreateUnpackShuffleMask(EVT.Vector(EVT.Integer(elementBits), count), mask, isLow, false);

	/// Applies one mask to all vectors, and then puts their 128-bit lanes in order.
	void ReorderSubVectors(Value[] result, Value[] vectors, Span<int32> mask, int count, int stride)
	{
		if (count == 16)
		{
			for (int i < stride)
				result[i] = Shuffle(vectors[i], mask);
			return;
		}
		let parts = scope Value[8];
		for (int i = 0; i < (count / 16) * stride; i += 2)
		{
			let both = scope List<int32>();
			for (let index in mask)
				both.Add((.)(index + (i / stride) * 16));
			for (let index in mask)
				both.Add((.)(index + (i + 1) / stride * 16 + count));
			parts[i / 2] = Shuffle(vectors[i % stride], vectors[(i + 1) % stride], both);
		}
		for (int i < stride)
			result[i] = (count == 32) ? parts[i] : Shuffle(parts[2 * i], parts[2 * i + 1], AddSequence(.. scope .(), 0, 64));
	}

	Value[] Interleave8BitStride4VF8(List<Value> matrix)
	{
		let both = scope List<int32>();
		for (int i < 8)
		{
			both.Add((.)i);
			both.Add((.)(i + 8));
		}
		let low = scope List<int32>(), high = scope List<int32>();
		VectorUtils.NarrowShuffleMaskElts(2, AddUnpackMask(8, 16, .. scope .(), true), low);
		VectorUtils.NarrowShuffleMaskElts(2, AddUnpackMask(8, 16, .. scope .(), false), high);
		let first = Shuffle(matrix[0], matrix[1], both);
		let second = Shuffle(matrix[2], matrix[3], both);
		let result = new Value[2];
		result[0] = Shuffle(first, second, low);
		result[1] = Shuffle(first, second, high);
		return result;
	}

	Value[] Interleave8BitStride4(List<Value> matrix, int count)
	{
		let low = scope List<int32>(), high = scope List<int32>();
		AddUnpackMask(count, 8, low, true);
		AddUnpackMask(count, 8, high, false);
		let wide = scope List<int32>[2](scope .(), scope .());
		VectorUtils.NarrowShuffleMaskElts(2, AddUnpackMask(count / 2, 16, .. scope .(), true), wide[0]);
		VectorUtils.NarrowShuffleMaskElts(2, AddUnpackMask(count / 2, 16, .. scope .(), false), wide[1]);
		let pairs = scope Value[4];
		pairs[0] = Shuffle(matrix[0], matrix[1], low);
		pairs[1] = Shuffle(matrix[0], matrix[1], high);
		pairs[2] = Shuffle(matrix[2], matrix[3], low);
		pairs[3] = Shuffle(matrix[2], matrix[3], high);
		let result = new Value[4];
		let vectors = scope Value[4];
		for (int i < 4)
			vectors[i] = Shuffle(pairs[i / 2], pairs[i / 2 + 2], wide[i % 2]);
		if (count == 16)
			vectors.CopyTo(result);
		else
			ReorderSubVectors(result, vectors, AddSequence(.. scope .(), 0, 16), count, 4);
		return result;
	}

	static int LaneCount(int count) => Math.Max(count * 8 / 128, 1);

	/// How many bytes of a 128-bit lane belong to each of three interleaved vectors.
	static void GetGroupSizes(int count, int[3] * sizes)
	{
		let laneSize = count / LaneCount(count);
		int first = 0;
		for (int i < 3)
		{
			let size = (laneSize - first + 2) / 3;
			(*sizes)[i] = size;
			first = (size * 3 + first) % laneSize;
		}
	}

	/// What palignr does with vectors of bytes.
	static void AddAlignMask(int count, int amount, List<int32> mask, bool isRight = true, bool isUnary = false)
	{
		let laneSize = count / LaneCount(count);
		let offset = isRight ? amount : (laneSize - amount);
		for (int lane = 0; lane < count; lane += laneSize)
		{
			for (int i < laneSize)
			{
				var index = i + offset;
				if (index >= laneSize)
					index = isUnary ? (index % laneSize) : (index + count - laneSize);
				mask.Add((.)(index + lane));
			}
		}
	}

	Value[] Deinterleave8BitStride3(List<Value> inputs, int count)
	{
		// The masks are for the type of the shuffles, which has the same number of elements.
		int[3] sizes = default;
		GetGroupSizes(count, &sizes);
		let stride = scope List<int32>();
		let laneSize = count / LaneCount(count);
		for (int lane < LaneCount(count))
		{
			for (int i < laneSize)
				stride.Add((.)((i * 3) % laneSize + laneSize * lane));
		}
		let vectors = scope Value[6];
		if (count <= 16)
		{
			for (int i < 3)
				vectors[i] = inputs[i];
		}
		else
		{
			for (int j < count / 32)
			{
				for (int i < 3)
					vectors[i + j * 3] = Shuffle(inputs[j * 6 + i], inputs[j * 6 + i + 3], AddSequence(.. scope .(), 0, 32));
			}
			if (count == 64)
			{
				for (int i < 3)
					vectors[i] = Shuffle(vectors[i], vectors[i + 3], AddSequence(.. scope .(), 0, 64));
			}
		}
		for (int i < 3)
			vectors[i] = Shuffle(vectors[i], stride);
		let temporary = scope Value[3];
		let align0 = AddAlignMask(count, sizes[2], .. scope .(), false);
		let align1 = AddAlignMask(count, sizes[1], .. scope .(), false);
		for (int i < 3)
			temporary[i] = Shuffle(vectors[(i + 2) % 3], vectors[i], align0);
		for (int i < 3)
			vectors[i] = Shuffle(temporary[(i + 1) % 3], temporary[i], align1);
		let last = Shuffle(vectors[1], AddAlignMask(count, sizes[1], .. scope .(), true, true));
		let result = new Value[3];
		result[0] = Shuffle(vectors[0], AddAlignMask(count, sizes[2] + sizes[1], .. scope .(), true, true));
		result[1] = (count == 8) ? vectors[2] : last;
		result[2] = (count == 8) ? last : vectors[2];
		return result;
	}

	Value[] Interleave8BitStride3(List<Value> inputs, int count)
	{
		int[3] sizes = default;
		GetGroupSizes(count, &sizes);
		let vectors = scope Value[3];
		vectors[0] = Shuffle(inputs[0], AddAlignMask(count, sizes[1] + sizes[2], .. scope .(), false, true));
		vectors[1] = Shuffle(inputs[1], AddAlignMask(count, sizes[1], .. scope .(), false, true));
		vectors[2] = inputs[2];
		let temporary = scope Value[3];
		let align1 = AddAlignMask(count, sizes[1], .. scope .());
		let align2 = AddAlignMask(count, sizes[2], .. scope .());
		for (int i < 3)
			temporary[i] = Shuffle(vectors[i], vectors[(i + 2) % 3], align1);
		for (int i < 3)
			vectors[i] = Shuffle(temporary[i], temporary[(i + 1) % 3], align2);

		// The bytes of the three groups take turns.
		let laneSize = count / LaneCount(count);
		int[3] next = default;
		int index = 0;
		for (int i < 3)
		{
			next[(index * 3) % laneSize] = index;
			index += sizes[i];
		}
		let mask = scope List<int32>();
		for (int i < laneSize)
			mask.Add((.)next[i % 3]++);
		let result = new Value[3];
		ReorderSubVectors(result, vectors, mask, count, 3);
		return result;
	}

	Value[] Transpose4x4(List<Value> matrix)
	{
		let low = scope int32[](0, 1, 4, 5), high = scope int32[](2, 3, 6, 7);
		let even = scope int32[](0, 4, 2, 6), odd = scope int32[](1, 5, 3, 7);
		let low02 = Shuffle(matrix[0], matrix[2], low);
		let low13 = Shuffle(matrix[1], matrix[3], low);
		let high02 = Shuffle(matrix[0], matrix[2], high);
		let high13 = Shuffle(matrix[1], matrix[3], high);
		let result = new Value[4];
		result[0] = Shuffle(low02, low13, even);
		result[2] = Shuffle(high02, high13, even);
		result[1] = Shuffle(low02, low13, odd);
		result[3] = Shuffle(high02, high13, odd);
		return result;
	}

	/// Puts vectors of one type behind each other. (concatenateVectors)
	Value Concatenate(Span<Value> vectors)
	{
		let rest = scope List<Value>();
		rest.AddRange(vectors);
		while (rest.Count > 1)
		{
			let next = scope:: List<Value>();
			for (int i = 0; i + 1 < rest.Count; i += 2)
			{
				var a = rest[i], b = rest[i + 1];
				let countA = (int)a.mType.NumElements, countB = (int)b.mType.NumElements;
				if (countA > countB)
				{
					let widen = AddSequence(.. scope .(), 0, countB);
					widen.Resize(countA, ShuffleVectorInst.cPoison);
					b = Shuffle(b, widen);
				}
				next.Add(Shuffle(a, b, AddSequence(.. scope .(), 0, countA + countB)));
			}
			if (rest.Count % 2 != 0)
				next.Add(rest.Back);
			rest.Clear();
			rest.AddRange(next);
		}
		return rest[0];
	}

	/// Replaces the group. The old instructions stay for the caller to delete.
	public bool Lower()
	{
		let parts = scope List<Value>();
		let type = mShuffles[0].mType;
		if (IsLoad)
		{
			let count = (int)mInst.mType.NumElements / mFactor;
			if (((count != 4) && (count != 8) && (count != 16) && (count != 32) && (count != 64)) || ((int)type.NumElements != count))
				return false;
			Decompose(mInst, mFactor, type, parts);
			let results = (count == 4) ? Transpose4x4(parts) : Deinterleave8BitStride3(parts, count);
			for (int i < mShuffles.Length)
				mShuffles[i].ReplaceAllUsesWith(results[mIndices[i]]);
			delete results;
			return true;
		}
		let count = (int)type.NumElements / mFactor;
		Decompose(mShuffles[0], mFactor, IRType.Vector(type.ScalarType, .((.)count, false)), parts);
		Value[] results;
		switch (count)
		{
		case 4: results = Transpose4x4(parts);
		case 8: results = Interleave8BitStride4VF8(parts);
		case 16, 32, 64: results = (mFactor == 4) ? Interleave8BitStride4(parts, count) : Interleave8BitStride3(parts, count);
		default: return false;
		}
		mBuilder.CreateAlignedStore(Concatenate(results), mInst.GetOperand(1), mInst.mAlign);
		delete results;
		return true;
	}
}

extension X86TargetLowering
{
	public override int MaxSupportedInterleaveFactor => 4;

	public override bool LowerInterleavedLoad(MemoryInst load, Span<ShuffleVectorInst> shuffles, Span<int32> indices, int factor)
	{
		let group = scope X86InterleavedAccessGroup(load, shuffles, indices, factor, mSubtarget);
		return group.IsSupported && group.Lower();
	}

	public override bool LowerInterleavedStore(MemoryInst store, ShuffleVectorInst shuffle, int factor)
	{
		let group = scope X86InterleavedAccessGroup(store, scope ShuffleVectorInst[](shuffle), ((Span<int32>)shuffle.mMask).Slice(0, factor), factor,
			mSubtarget);
		return group.IsSupported && group.Lower();
	}
}
