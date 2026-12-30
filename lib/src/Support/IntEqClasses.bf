// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/IntEqClasses.cpp
using System.Collections;

namespace BeefLLVM.Support;

/// Equivalence classes of the numbers from 0 to a limit.
class IntEqClasses
{
	/// A smaller member of the class, or the number itself for the smallest one. After Compress, the number of the class.
	List<int32> mClasses = new .() ~ delete _;
	/// How many classes there are, known after Compress.
	public int mCount;

	public this(int count)
	{
		for (int i < count)
			mClasses.Add((.)i);
	}

	public void Join(int first, int second)
	{
		var a = first, b = second;
		var classA = mClasses[a], classB = mClasses[b];
		// The larger leader is updated in the end; the paths to it get shorter on the way.
		while (classA != classB)
		{
			if (classA < classB)
			{
				mClasses[b] = classA;
				b = classB;
				classB = mClasses[b];
			}
			else
			{
				mClasses[a] = classB;
				a = classA;
				classA = mClasses[a];
			}
		}
	}

	/// The smallest member of a number's class.
	public int FindLeader(int number)
	{
		int leader = number;
		while (leader != mClasses[leader])
			leader = mClasses[leader];
		return leader;
	}

	/// Numbers the classes in the order of their leaders. Nothing can be joined after that.
	public void Compress()
	{
		for (int i < mClasses.Count)
			mClasses[i] = (mClasses[i] == i) ? (.)mCount++ : mClasses[mClasses[i]];
	}

	/// The class of a number after Compress.
	public int this[int number] => mClasses[number];
}
