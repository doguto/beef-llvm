// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCSchedule.h
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// Units of a processor that instructions need, like ports.
class MCProcResource
{
	public StringView mName;
	public int32 mNumUnits;
	/// The resource that contains this one, or 0.
	public int32 mSuper;
	/// How many instructions may wait for the units: 0 if they are reserved for an instruction while it runs, 1 if later instructions have to wait
	/// for its result, -1 if only the buffer of the processor limits it.
	public int32 mBufferSize;
	/// The resources that a group consists of. Empty for a resource with units of its own.
	public int32[] mSubUnits ~ delete _;

	/// Whether it is a group of resources of which an instruction reserves one.
	public bool IsReservedGroup => !mSubUnits.IsEmpty && (mBufferSize == 0);
}

/// How the instructions of a scheduling class run on a processor.
class MCSchedClass
{
	/// Use of a resource from the cycle acquire until the cycle release.
	public struct Write
	{
		public int32 mResource;
		public int32 mRelease;
		public int32 mAcquire;
	}

	public int32 mNumMicroOps;
	public bool mBeginsGroup;
	public bool mEndsGroup;
	public Write[] mWrites ~ delete _;
	/// By definition: when the result is there, and what kind of result it is.
	public (int32 mCycles, int32 mWrite)[] mLatencies ~ delete _;
	/// Uses that need results of some kind, or of all if that is 0, later than others. Sorted by use and then by cycles, the largest first.
	public (int32 mUse, int32 mWrite, int32 mCycles)[] mReadAdvances ~ delete _;
	/// If not null, the class depends on the instruction: it is that of the first condition that holds.
	public (int32 mCondition, int32 mClass)[] mVariants ~ delete _;

	/// The longest latency of a definition, or a negative number if that is not known.
	public int32 Latency
	{
		get
		{
			int32 result = 0;
			for (let latency in mLatencies)
			{
				if (latency.mCycles < 0)
					return latency.mCycles;
				result = Math.Max(result, latency.mCycles);
			}
			return result;
		}
	}

	/// How many cycles after the start of an instruction it reads a use.
	public int32 GetReadAdvance(int use, int write)
	{
		for (let advance in mReadAdvances)
		{
			if (advance.mUse > use)
				break;
			if ((advance.mUse == use) && ((advance.mWrite == 0) || (advance.mWrite == write)))
				return advance.mCycles;
		}
		return 0;
	}
}

/// What a scheduler has to know about a processor.
class MCSchedModel
{
	public StringView mName;
	/// How many micro operations start in a cycle.
	public int32 mIssueWidth = 1;
	/// How many wait for their operands. 0 for processors that run instructions in order.
	public int32 mMicroOpBufferSize;
	public int32 mLoopMicroOpBufferSize;
	/// Latencies of instructions without a class.
	public int32 mLoadLatency = 4;
	public int32 mHighLatency = 10;
	public int32 mMispredictPenalty = 10;
	/// Whether scheduling after the register allocation is worth it.
	public bool mPostRAScheduler;
	/// By number, from 1; the first is null. Empty if the model only has the numbers above.
	public List<MCProcResource> mResources = new .() ~ DeleteContainerAndItems!(_);
	/// By number, from 1; the first is null.
	public List<MCSchedClass> mDescriptions = new .() ~ DeleteContainerAndItems!(_);
	/// The number of the description for each class, or 0 if there is none.
	public uint16[] mClasses ~ delete _;
	/// The class for each opcode. Belongs to the target.
	public uint16[] mOpcodeClasses;

	public static readonly MCSchedModel sDefault = new .() ~ delete _;

	public bool HasClasses => mClasses != null;
	public bool IsOutOfOrder => mMicroOpBufferSize > 1;
	/// Null if the model does not know the class.
	public MCSchedClass GetClass(int number) => mDescriptions[mClasses[number]];

	/// The cycles from one instruction of a class to the next if there are only such ones. Classes that the model does not know, or that depend on the
	/// instruction, get the large numbers that upstream has for them.
	public double GetReciprocalThroughput(int number)
	{
		let schedClass = GetClass(number);
		double result = 0;
		if (schedClass != null)
		{
			for (let write in schedClass.mWrites)
			{
				if (write.mRelease > write.mAcquire)
					result = Math.Max(result, 1.0 / ((double)mResources[write.mResource].mNumUnits / (write.mRelease - write.mAcquire)));
			}
		}
		if (result != 0)
			return result;
		let microOps = (schedClass == null) ? 8191 : (schedClass.mVariants != null) ? 8190 : schedClass.mNumMicroOps;
		return (double)microOps / mIssueWidth;
	}

	/// The latency of the class itself, without looking at an instruction.
	public int32 GetLatency(int number) => GetClass(number)?.Latency ?? 0;
}
