// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the interleaved masks in llvm/lib/IR/Instructions.cpp (ShuffleVectorInst)
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

extension ShuffleVectorInst
{
	/// Whether the lanes of several parts of the inputs alternate in the result, as in <0, 4, 1, 5, 2, 6, 3, 7>.
	/// Tells where each part starts.
	public static bool IsInterleaveMask(Span<int32> mask, int factor, int inputCount, List<int32> starts)
	{
		if (mask.Length % factor != 0)
			return false;
		let laneLength = mask.Length / factor;
		if (!MathExtras.IsPowerOf2((.)laneLength))
			return false;
		starts.Clear();
		for (int i < factor)
		{
			// The last known lane before unknown ones, and how many of them follow.
			int saved = 0, unknown = 0;
			for (int j < laneLength - 1)
			{
				let value = mask[j * factor + i], next = mask[(j + 1) * factor + i];
				if ((value >= 0) && (next >= 0) && (value + 1 != next))
					return false;
				if ((value >= 0) && (next < 0))
				{
					saved = value;
					unknown = 1;
				}
				if ((unknown > 0) && (value < 0))
				{
					unknown++;
					if ((next >= 0) && (saved + unknown != next))
						return false;
				}
			}
			int start = 0;
			let last = mask[(laneLength - 1) * factor + i];
			if (mask[i] >= 0)
				start = mask[i];
			else if (last >= 0)
				start = last - (laneLength - 1);
			else if (unknown > 0)
				start = saved - (laneLength - 1 - unknown);
			// Unknown lanes may be outside of the inputs.
			if ((start < 0) || (start + laneLength > inputCount))
				return false;
			starts.Add((.)start);
		}
		return true;
	}

	/// The same for the mask of this instruction.
	public bool IsInterleave(int factor)
	{
		let type = GetOperand(0).mType;
		if (type.IsScalableVector)
			return false;
		return IsInterleaveMask(mMask, factor, (.)type.NumElements * 2, scope .());
	}

	/// Whether the result has every lane whose number modulo the factor is the same, or -1 if not.
	public static int DeinterleaveIndex(Span<int32> mask, int factor)
	{
		search: for (int index < factor)
		{
			for (int i < mask.Length)
			{
				if ((mask[i] >= 0) && (mask[i] != index + i * factor))
					continue search;
			}
			return index;
		}
		return -1;
	}
}
