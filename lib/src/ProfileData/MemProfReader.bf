// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the reading functions in llvm/lib/ProfileData/IndexedMemProfData.cpp and of the converters in
// llvm/include/llvm/ProfileData/MemProfRadixTree.h
using System;
using System.Collections;

namespace BeefLLVM.ProfileData;

/// Reads the part of an indexed profile that is about allocations.
class IndexedMemProfReader
{
	/// A call in the code of a function, and what it calls: 0 stands for an allocation.
	public typealias CallEdge = (LineLocation place, uint64 callee);

	Span<uint8> mData;
	int mVersion;
	uint32 mFields;
	List<int> mFieldOrder = new .() ~ delete _;
	/// Positions of the tables behind their entries, and of the first entry of the one with the records
	int mRecords, mFirstRecord, mFrames, mStacks;
	/// Positions of the lists that newer versions have instead
	int mFrameList, mTree, mTreeEnd;
	public MemProfSummary mSummary ~ delete _;
	public DataAccessProfile mAccesses ~ delete _;

	bool IsInside(uint64 position, uint64 size) => (position <= (uint64)mData.Length) && (size <= (uint64)mData.Length - position);

	/// Returns false behind the end.
	bool Load(ref int position, out uint64 value, int size = 8)
	{
		value = 0;
		if ((position < 0) || !IsInside((.)position, (.)size))
			return false;
		for (int i < size)
			value |= (uint64)mData[position + i] << (i * 8);
		position += size;
		return true;
	}

	public InstrProfError Open(Span<uint8> data, uint64 start, String detail)
	{
		mData = data;
		var position = (int)start;
		if (start > (uint64)data.Length)
			return .Truncated;
		if (!Load(ref position, let version))
			return .Truncated;
		if ((version < 2) || (version > 4))
		{
			detail.Set(scope $"MemProf version {version} not supported; requires version between 2 and 4, inclusive");
			return .UnsupportedVersion;
		}
		mVersion = (.)version;
		let offsets = scope uint64[5];
		for (int i < ((mVersion == 2) ? 5 : (mVersion == 3) ? 3 : 4))
		{
			if (!Load(ref position, out offsets[i]))
				return .Truncated;
			if (offsets[i] > (uint64)data.Length)
				return .Malformed;
		}
		if (mVersion == 4)
		{
			if (!Load(ref position, let count, 4) || (count < MemProfSummary.cFields))
				return .Malformed;
			mSummary = new .();
			for (uint64 i < count)
			{
				if (!Load(ref position, let value))
					return .Truncated;
				if (i < MemProfSummary.cFields)
					mSummary.mValues[i] = value;
			}
			if (offsets[3] > offsets[2])
			{
				mAccesses = new .();
				if (!mAccesses.Read(data.Slice((.)offsets[3])))
					return .Malformed;
				mSummary.mAccesses = mAccesses;
			}
		}
		if (!Load(ref position, let fields) || (fields > MemInfo.cFields))
		{
			detail.Set("memprof schema invalid");
			return .Malformed;
		}
		for (uint64 i < fields)
		{
			if (!Load(ref position, let field) || (field == 0) || (field >= MemInfo.cFields))
			{
				detail.Set("memprof schema invalid");
				return .Malformed;
			}
			mFieldOrder.Add((.)field);
		}
		if (mVersion == 2)
		{
			mRecords = (.)offsets[0];
			mFirstRecord = position;
			mFrames = (.)offsets[2];
			mStacks = (.)offsets[4];
			return .Success;
		}
		mFrameList = position;
		mTree = (.)offsets[0];
		mTreeEnd = mFirstRecord = (.)offsets[1];
		mRecords = (.)offsets[2];
		return (mTree <= mTreeEnd) ? .Success : .Malformed;
	}

	/// The entry of a key in a table. end is only set for tables that have sizes of keys.
	bool Find(int table, uint64 key, bool hasKeySize, out int start, out uint64 size)
	{
		start = 0;
		size = 0;
		var position = table;
		if (!Load(ref position, let buckets) || (buckets == 0) || (buckets > (uint64)mData.Length))
			return false;
		position += 8 + (int)(key & (buckets - 1)) * 8;
		if (!Load(ref position, let offset) || (offset == 0) || (offset > (uint64)mData.Length))
			return false;
		position = (.)offset;
		if (!Load(ref position, let count, 2))
			return false;
		for (uint64 i < count)
		{
			uint64 found = 0;
			if (!Load(ref position, ?) || (hasKeySize && !Load(ref position, ?)) || !Load(ref position, out size) || !Load(ref position, out found) ||
				!IsInside((.)position, size))
				return false;
			if (found == key)
			{
				start = position;
				return true;
			}
			position += (.)size;
		}
		return false;
	}

	/// The keys of the functions, in the order of the file
	public void GetFunctions(List<uint64> keys)
	{
		var table = mRecords + 8;
		if (!Load(ref table, var left))
			return;
		var position = mFirstRecord;
		uint64 inBucket = 0;
		for (; left != 0; left--)
		{
			if ((inBucket == 0) && !Load(ref position, out inBucket, 2))
				return;
			inBucket--;
			position += 16;
			uint64 size = 0, key = 0;
			if (!Load(ref position, out size) || !Load(ref position, out key) || !IsInside((.)position, size))
				return;
			keys.Add(key);
			position += (.)size;
		}
	}

	bool ReadFrame(int start, out MemFrame frame)
	{
		frame = .(0, 0, 0, false);
		var position = start;
		uint64 func = 0, line = 0, column = 0, isInline = 0;
		if (!Load(ref position, out func) || !Load(ref position, out line, 4) || !Load(ref position, out column, 4) || !Load(ref position, out isInline, 1))
			return false;
		frame = .(func, (.)line, (.)column, isInline != 0);
		return true;
	}

	/// Calls visit with each call of a stack and its position, until that returns false.
	InstrProfError WalkTree(uint64 stack, delegate bool(MemFrame frame, int index) visit)
	{
		var position = mTree + (int)stack * 4;
		if (!Load(ref position, var count, 4))
			return .Malformed;
		for (; count != 0; count--)
		{
			var at = position;
			if (!Load(ref at, var element, 4))
				return .Malformed;
			if ((int32)(uint32)element < 0)
			{
				position += -(int)(int32)(uint32)element * 4;
				at = position;
				if (!Load(ref at, out element, 4) || ((int32)(uint32)element < 0))
					return .Malformed;
			}
			if (!ReadFrame(mFrameList + (int)element * MemFrame.cSize, let frame))
				return .Malformed;
			if (!visit(frame, (position - mTree) / 4))
				break;
			position += 4;
		}
		return .Success;
	}

	InstrProfError ReadStack(uint64 stack, List<MemFrame> frames, String detail)
	{
		if (mVersion > 2)
			return WalkTree(stack, scope (frame, index) =>
				{
					frames.Add(frame);
					return true;
				});
		if (!Find(mStacks, stack, false, var position, let size))
		{
			detail.Set(scope $"memprof call stack not found for call stack id {stack}");
			return .HashMismatch;
		}
		for (uint64 i < size / 8)
		{
			Load(ref position, let id);
			int start = 0;
			MemFrame frame = .(0, 0, 0, false);
			if (!Find(mFrames, id, true, out start, ?) || !ReadFrame(start, out frame))
			{
				detail.Set(scope $"memprof frame not found for frame id {id}");
				return .HashMismatch;
			}
			frames.Add(frame);
		}
		return .Success;
	}

	/// The stacks and what is known about each, and the other stacks with the functions that are called
	InstrProfError ReadRecord(int start, delegate InstrProfError(uint64 stack, MemInfo info) addAllocation,
		delegate InstrProfError(uint64 stack, List<uint64> callees) addCallSite)
	{
		var position = start;
		let idSize = (mVersion == 2) ? 8 : 4;
		if (!Load(ref position, let allocations))
			return .Truncated;
		for (uint64 i < allocations)
		{
			if (!Load(ref position, let stack, idSize))
				return .Truncated;
			MemInfo info = default;
			for (let field in mFieldOrder)
			{
				if (!Load(ref position, let value, MemInfo.GetSize(field)))
					return .Truncated;
				info.Set(field, value);
			}
			let error = addAllocation(stack, info);
			if (error != .Success)
				return error;
		}
		if (!Load(ref position, let sites))
			return .Truncated;
		let callees = scope List<uint64>();
		for (uint64 i < sites)
		{
			if (!Load(ref position, let stack, idSize))
				return .Truncated;
			callees.Clear();
			if (mVersion >= 4)
			{
				if (!Load(ref position, let count))
					return .Truncated;
				for (uint64 j < count)
				{
					if (!Load(ref position, let callee))
						return .Truncated;
					callees.Add(callee);
				}
			}
			let error = addCallSite(stack, callees);
			if (error != .Success)
				return error;
		}
		return .Success;
	}

	/// Returns a new record if there is no error.
	public Result<MemProfRecord, InstrProfError> GetRecord(uint64 func, String detail)
	{
		if (!Find(mRecords, func, true, let start, ?))
		{
			detail.Set(scope $"memprof record not found for function hash {func}");
			return .Err(.UnknownFunction);
		}
		let record = new MemProfRecord();
		record.mFunction = func;
		let error = ReadRecord(start, scope (stack, info) =>
			{
				let allocation = new MemProfRecord.Allocation();
				allocation.mInfo = info;
				record.mAllocations.Add(allocation);
				return ReadStack(stack, allocation.mStack, detail);
			}, scope (stack, callees) =>
			{
				let site = new MemProfRecord.CallSite();
				site.mCallees.AddRange(callees);
				record.mCallSites.Add(site);
				return ReadStack(stack, site.mStack, detail);
			});
		if (error == .Success)
			return .Ok(record);
		delete record;
		return .Err(error);
	}

	/// The calls that lead to allocations by the functions that they are in, sorted. The lists belong to the caller.
	public InstrProfError GetCalls(Dictionary<uint64, List<CallEdge>> result)
	{
		if (mVersion == 2)
			return .UnsupportedVersion;
		let stacks = scope HashSet<uint64>();
		let functions = scope List<uint64>()..Reserve(16);
		GetFunctions(functions);
		for (let func in functions)
		{
			if (!Find(mRecords, func, true, let start, ?))
				continue;
			let error = ReadRecord(start, scope (stack, info) =>
				{
					stacks.Add(stack);
					return .Success;
				}, scope (stack, callees) => InstrProfError.Success);
			if (error != .Success)
				return error;
		}
		let order = scope List<uint64>();
		for (let stack in stacks)
			order.Add(stack);
		order.Sort();
		let visited = scope HashSet<int>();
		for (let stack in order)
		{
			uint64 callee = 0;
			let error = WalkTree(stack, scope [&](frame, index) =>
				{
					if (result.TryAdd(frame.mFunction, ?, let calls))
						*calls = new .();
					(*calls).Add((.(frame.mLine, frame.mColumn), callee));
					callee = frame.mFunction;
					// The rest of the stack is one that was there before.
					return visited.Add(index);
				});
			if (error != .Success)
				return error;
		}
		for (let calls in result.Values)
			SortUnique(calls);
		return .Success;
	}

	public static void SortUnique(List<CallEdge> calls)
	{
		calls.Sort(scope (a, b) =>
			{
				let order = a.place <=> b.place;
				return (order != 0) ? order : a.callee <=> b.callee;
			});
		int count = 0;
		for (int i < calls.Count)
		{
			if ((count == 0) || ((calls[count - 1].place <=> calls[i].place) != 0) || (calls[count - 1].callee != calls[i].callee))
				calls[count++] = calls[i];
		}
		calls.RemoveRange(count, calls.Count - count);
	}
}
