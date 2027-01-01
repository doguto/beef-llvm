// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/Utils/LongestCommonSequence.h
using System;
using System.Collections;

namespace BeefLLVM.Transforms.Utils;

static class LongestCommonSequence
{
	/// The greedy algorithm of Myers: step by step, it finds how far one gets in both lists while skipping as few elements as possible. Calls
	/// add with the positions of each pair, from the end to the start.
	public static void Find(int countA, int countB, delegate bool(int a, int b) matches, delegate void(int a, int b) add)
	{
		let max = countA + countB;
		if (max == 0)
			return;
		// How many of a are done, by the difference between those done of a and of b.
		let reached = scope int32[2 * max + 2];
		for (var x in ref reached)
			x = -1;
		reached[max + 1] = 0;
		let trace = scope List<int32[]>();
		defer { ClearAndDeleteItems!(trace); }
		static bool IsDown(int32[] reached, int max, int depth, int k) =>
			(k == -depth) || ((k != depth) && (reached[max + k - 1] < reached[max + k + 1]));
		for (int depth = 0; depth <= max; depth++)
		{
			let copy = new int32[reached.Count];
			reached.CopyTo(copy);
			trace.Add(copy);
			for (int k = -depth; k <= depth; k += 2)
			{
				int x = IsDown(reached, max, depth, k) ? reached[max + k + 1] : reached[max + k - 1] + 1;
				int y = x - k;
				while ((x < countA) && (y < countB) && matches(x, y))
				{
					x++;
					y++;
				}
				reached[max + k] = (.)x;
				if ((x >= countA) && (y >= countB))
				{
					Backtrack();
					return;
				}
			}
		}

		void Backtrack()
		{
			int x = countA, y = countB;
			for (int depth = trace.Count - 1; (x > 0) || (y > 0); depth--)
			{
				let earlier = trace[depth];
				let k = x - y;
				let previousK = IsDown(earlier, max, depth, k) ? k + 1 : k - 1;
				let previousX = earlier[max + previousK];
				let previousY = previousX - previousK;
				while ((x > previousX) && (y > previousY))
				{
					x--;
					y--;
					add(x, y);
				}
				if (depth == 0)
					break;
				x = previousX;
				y = previousY;
			}
		}
	}
}
