// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of trackAssignments and what it uses in llvm/lib/IR/DebugInfo.cpp, and of collectEscapedLocals in llvm/lib/Transforms/Utils/InlineFunction.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Links stores to the variables that they assign.
static class AssignmentTracking
{
	/// The variables of the caller that lie in an alloca whose address a call gets
	class Storage
	{
		public AllocaInst mAlloca;
		/// The variable and a location without a line
		public List<(MDNode mVariable, MDNode mLocation)> mVariables = new .() ~ delete _;
	}

	/// The constant properties of the destination of a store
	struct Assignment
	{
		public AllocaInst mAlloca;
		public uint64 mOffset, mSize;
		public bool mIsWhole;
	}

	/// The stores from the block on, which were inlined for the call, become assignments of the variables passed to it.
	public static void TrackEscaped(CallBase call, BasicBlock first, DataLayout layout)
	{
		let storages = scope List<Storage>();
		defer { ClearAndDeleteItems!(storages); }
		CollectEscapedLocals(call, layout, storages);
		// Early-exit if there are no interesting variables.
		if (!storages.IsEmpty)
			Track(first, storages, layout);
	}

	static void CollectEscapedLocals(CallBase call, DataLayout layout, List<Storage> storages)
	{
		let seen = scope HashSet<AllocaInst>();
		for (int i < call.mNumArgs)
		{
			let inst = call.GetOperand(i) as Instruction;
			if ((inst == null) || !inst.mType.IsPointer)
				continue;
			// Walk back to the base storage.
			var offset = APInt(layout.IndexBits(inst.mType.AddressSpace), 0);
			let alloca = inst.StripAndAccumulateConstantOffsets(layout, ref offset, true) as AllocaInst;
			// We only need to process each base address once - skip any duplicates.
			if ((alloca == null) || !seen.Add(alloca))
				continue;
			// Find all local variables associated with the backing storage.
			Storage storage = null;
			for (let record in DebugInfo.GetAssignMarkers(alloca, .. scope .()))
			{
				// Skip variables from inlined functions - they are not local variables.
				if (DebugInfo.GetNode(record.DebugLoc, "inlinedAt") != null)
					continue;
				if (storage == null)
				{
					storage = new .() { mAlloca = alloca };
					storages.Add(storage);
				}
				let variable = (record.Variable, DebugInfo.GetLocation(call.Context, 0, 0, DebugInfo.GetNode(record.DebugLoc, "scope"), null));
				if (!storage.mVariables.Contains(variable))
					storage.mVariables.Add(variable);
			}
		}
	}

	/// Fails if any properties are not constants or the offset from the base pointer is negative.
	static Assignment? GetAssignment(DataLayout layout, Value destination, uint64 size)
	{
		var offset = APInt(layout.IndexBits(destination.mType.AddressSpace), 0);
		let alloca = destination.StripAndAccumulateConstantOffsets(layout, ref offset, true) as AllocaInst;
		if ((alloca == null) || offset.IsNegative || (offset.ActiveBits > 60))
			return null;
		let bits = offset.ZExtValue * 8;
		let type = alloca.mAllocatedType;
		return Assignment() { mAlloca = alloca, mOffset = bits, mSize = size, mIsWhole = (bits == 0) && !type.IsScalableVector && (size == layout.SizeInBits(type)) };
	}

	static void Track(BasicBlock first, List<Storage> storages, DataLayout layout)
	{
		let context = first.Context;
		// Poison type doesn't matter, so long as it isn't void. Let's just use i1.
		let poison = context.GetPoison(context.Int1Type);
		// Scan the instructions looking for stores to local variables' storage.
		for (var block = first; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				Assignment? info = null;
				Value value = poison, destination;
				if (let alloca = inst as AllocaInst)
				{
					// We want to track the variable's stack home from its alloca's position onwards so we treat it as an assignment (where the stored value is
					// poison).
					destination = alloca;
					if (!alloca.mAllocatedType.IsScalableVector)
						info = GetAssignment(layout, destination, layout.SizeInBits(alloca.mAllocatedType));
				}
				else if (inst.mOpcode == .Store)
				{
					value = inst.GetOperand(0);
					destination = inst.GetOperand(1);
					if (!value.mType.IsScalableVector)
						info = GetAssignment(layout, destination, layout.SizeInBits(value.mType));
				}
				else
				{
					switch (inst.IntrinsicID)
					{
					case .Memcpy, .MemcpyInline, .Memmove:
					case .Memset, .MemsetInline:
						// If we're zero-initing we can state the assigned value is zero, otherwise use undef.
						if (let constant = inst.GetOperand(1) as ConstantInt)
						{
							if (constant.mValue.IsZero)
								value = constant;
						}
					default: continue;
					}
					destination = inst.GetOperand(0);
					// We can't use a non-const size.
					if (let length = inst.GetOperand(2) as ConstantInt)
						info = GetAssignment(layout, destination, length.mValue.ZExtValue * 8);
				}
				if (!info.HasValue)
					continue;
				//  Check if the store destination is a local variable with debug info.
				for (let storage in storages)
				{
					if (storage.mAlloca != info.Value.mAlloca)
						continue;
					if (inst.GetMetadata((.)MDKind.DIAssignID) == null)
						inst.SetMetadata((.)MDKind.DIAssignID, DebugInfo.CreateAssignID(context));
					for (let variable in storage.mVariables)
						EmitAssign(info.Value, value, destination, inst, variable.mVariable, variable.mLocation);
					break;
				}
			}
		}
	}

	static void EmitAssign(Assignment info, Value value, Value destination, Instruction inst, MDNode variable, MDNode location)
	{
		let context = inst.Context;
		var end = info.mOffset + info.mSize;
		bool isWhole = info.mIsWhole;
		if (let size = DebugInfo.GetVariableSize(variable))
		{
			// NOTE: trackAssignments doesn't understand base expressions yet, so all variables that reach here are guaranteed to start at offset 0 in the alloca.
			end = Math.Min(end, size);
			// Discard stores to bits outside this variable.
			if (info.mOffset >= end)
				return;
			isWhole = (info.mOffset == 0) && (end >= size);
		}
		let empty = DIExpr.Get(context, default);
		let expression = isWhole ? empty : DIExpr.CreateFragment(empty, info.mOffset, end - info.mOffset);
		let record = new DbgRecord("assign", context.GetValueMetadata(value), variable, expression, inst.GetMetadata((.)MDKind.DIAssignID),
			context.GetValueMetadata(destination), empty, location);
		let next = inst.mNext;
		if (next.mDbgRecords == null)
			next.mDbgRecords = new .();
		next.mDbgRecords.Insert(0, record);
		record.Track(next);
	}
}
