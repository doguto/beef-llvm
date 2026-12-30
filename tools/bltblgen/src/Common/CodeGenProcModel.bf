// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the CodeGenProcModel parts of llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A register file of a processor.
class CodeGenRegisterFile
{
	public Record mDef;
	public int64 mMaxMovesEliminatedPerCycle;
	public bool mAllowsOnlyZeroMoveElimination;
	public int64 mPhysicalRegisterCount;
	/// The costs of register classes, empty if all have the default.
	public List<(Record cls, int64 cost, bool allowsMoveElimination)> mCosts = new .() ~ delete _;
}

/// How a processor executes instructions.
class CodeGenProcModel
{
	public int mIndex;
	public String mName = new .() ~ delete _;
	public Record mDef;
	public Record mItineraries;
	/// The itinerary for each class of instructions, null where there is none.
	public List<Record> mItineraryOfClass = new .() ~ delete _;
	public List<Record> mItinRWs = new .() ~ delete _;
	public List<Record> mUnsupportedFeatures = new .() ~ delete _;
	public List<Record> mWriteResources = new .() ~ delete _;
	public List<Record> mReadAdvances = new .() ~ delete _;
	/// The resources of the writes and reads that do not define them on their own.
	public Dictionary<Record, Record> mResourceOfWrite = new .() ~ delete _;
	public Dictionary<Record, Record> mAdvanceOfRead = new .() ~ delete _;
	/// The writes that some read distinguishes from others.
	public HashSet<Record> mReadWrites = new .() ~ delete _;
	public List<Record> mResources = new .() ~ delete _;
	public List<CodeGenRegisterFile> mRegisterFiles = new .() ~ DeleteContainerAndItems!(_);
	public Record mRetireControlUnit;
	public Record mLoadQueue;
	public Record mStoreQueue;

	public this(int index, StringView name, Record def, Record itineraries)
	{
		mIndex = index;
		mName.Set(name);
		mDef = def;
		mItineraries = itineraries;
	}

	public bool HasItineraries => mItineraries.GetList("IID").Elements.Length > 0;
	public bool HasInstrSchedModel => !mWriteResources.IsEmpty || !mItinRWs.IsEmpty;
	public bool HasExtraInfo => (mRetireControlUnit != null) || (mLoadQueue != null) || (mStoreQueue != null) || !mRegisterFiles.IsEmpty;

	/// The number of a resource. Zero is for an invalid one.
	public int GetResourceIndex(Record resource)
	{
		let index = mResources.IndexOf(resource);
		if (index < 0)
			mDef.mRecords.mDiag.Fatal(resource.mLocs, scope $"ProcResource def is not included in the ProcResources list for {mName}");
		return index + 1;
	}

	public bool IsUnsupported(CodeGenInstruction instruction)
	{
		if (mUnsupportedFeatures.IsEmpty)
			return false;
		for (let predicate in instruction.mDef.GetListOfDefs("Predicates", .. scope .()))
		{
			if (mUnsupportedFeatures.Contains(predicate))
				return true;
		}
		return false;
	}
}

/// A kind of write or read of an operand.
class CodeGenSchedRW
{
	public int mIndex;
	public String mName = new .() ~ delete _;
	/// Null for sequences that come from the expansion of variants.
	public Record mDef;
	public bool mIsAlias;
	public bool mHasVariants;
	public bool mIsVariadic;
	public bool mIsSequence;
	public List<int> mSequence = new .() ~ delete _;
	/// The SchedAlias records that replace this one.
	public List<Record> mAliases = new .() ~ delete _;

	public this(int index, Record def)
	{
		mIndex = index;
		mDef = def;
		if (def == null)
			return;
		mName.Set(def.Name);
		mHasVariants = def.IsSubClassOf("SchedVariant");
		mIsVariadic = mHasVariants && def.GetBit("Variadic");
		mIsSequence = def.IsSubClassOf("WriteSequence");
	}

	public int RepeatCount => (mDef == null) ? 1 : mDef.GetInt("Repeat");
}

/// A way out of a class of instructions whose timing depends on more than the opcode.
class CodeGenSchedTransition
{
	public int mTarget;
	public int mProcessor;
	/// All of these have to be true.
	public List<Record> mPredicates = new .() ~ delete _;
}

/// Instructions that have the same timing on all processors.
class CodeGenSchedClass
{
	public int mIndex;
	public String mName = new .() ~ delete _;
	/// Null for inferred classes.
	public Record mItinerary;
	public List<int> mWrites = new .() ~ delete _;
	public List<int> mReads = new .() ~ delete _;
	/// The processors that use the class, in ascending order. Zero stands for all.
	public List<int> mProcessors = new .() ~ delete _;
	public List<CodeGenSchedTransition> mTransitions = new .() ~ DeleteContainerAndItems!(_);
	/// The InstRW records for the instructions.
	public List<Record> mInstRWs = new .() ~ delete _;
	/// The processors of those records.
	public HashSet<int> mInstRWProcessors = new .() ~ delete _;

	public bool HasKey(Record itinerary, Span<int> writes, Span<int> reads)
	{
		return (mItinerary == itinerary) && IndexSet.IsSame(mWrites, writes) && IndexSet.IsSame(mReads, reads);
	}
}
