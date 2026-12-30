// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of what llvm/lib/Transforms/Utils/ValueMapper.cpp does for single instructions, and of mapAtomInstance in
// llvm/lib/Transforms/Utils/CloneFunction.cpp
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Exchanges the operands of copied instructions.
class ValueMapper
{
	Dictionary<Value, Value> mValues = new .() ~ delete _;
	/// Groups of source locations that got a copy, by the call site they are inlined at.
	List<(MDNode inlinedAt, uint64 group, uint64 newGroup)> mAtoms = new .() ~ delete _;

	public void Add(Value from, Value to)
	{
		mValues[from] = to;
	}

	/// What stands for a value now. Null if it was not mapped.
	public Value Find(Value value) => mValues.TryGetValue(value, let mapped) ? mapped : null;

	/// Code with this location gets duplicated, so the copy needs an atom group of its own.
	public void MapAtom(MDNode location)
	{
		let group = DebugInfo.GetNumber(location, "atomGroup");
		if (group == 0)
			return;
		let inlinedAt = DebugInfo.GetNode(location, "inlinedAt");
		for (let atom in mAtoms)
		{
			if ((atom.inlinedAt == inlinedAt) && (atom.group == group))
				return;
		}
		mAtoms.Add((inlinedAt, group, ++location.mContext.mLastAtomGroup));
	}

	public void RemapAtom(Instruction inst)
	{
		let location = inst.DebugLoc;
		let group = DebugInfo.GetNumber(location, "atomGroup");
		if (group == 0)
			return;
		let inlinedAt = DebugInfo.GetNode(location, "inlinedAt");
		for (let atom in mAtoms)
		{
			if ((atom.inlinedAt != inlinedAt) || (atom.group != group))
				continue;
			inst.DebugLoc = DebugInfo.GetLocation(inst.Context, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
				DebugInfo.GetNode(location, "scope"), inlinedAt, location.GetField("isImplicitCode") != null, atom.newGroup,
				DebugInfo.GetNumber(location, "atomRank"));
			return;
		}
	}

	/// Values that are not in the map stay as they are.
	public void Remap(Instruction inst)
	{
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			if (let mapped = Find(operand))
				inst.SetOperand(i, mapped);
			else if (let wrapper = operand as MetadataAsValue)
			{
				let value = (wrapper.mMetadata as ValueAsMetadata)?.Value;
				let mappedValue = (value != null) ? Find(value) : null;
				if (mappedValue != null)
					inst.SetOperand(i, inst.Context.GetMetadataValue(inst.Context.GetValueMetadata(mappedValue)));
			}
		}
		RemapAtom(inst);
	}

	public void Remap(DbgRecord record)
	{
		if (record.IsLabel)
			return;
		let values = record.GetLocationValues(.. scope .());
		if (let address = record.IsAssign ? (record.Address as ValueAsMetadata)?.Value : null)
			values.Add(address);
		// All at once, as a value may be mapped to another one that is mapped as well.
		let inst = record.mInst;
		record.Untrack();
		void Exchange(ref Metadata metadata)
		{
			let value = (metadata as ValueAsMetadata)?.Value;
			let mapped = (value != null) ? Find(value) : null;
			if (mapped != null)
				metadata = value.Context.GetValueMetadata(mapped);
		}
		if (let list = record.Location as DIArgList)
		{
			for (var arg in ref list.mArgs)
			{
				Metadata metadata = arg;
				Exchange(ref metadata);
				arg = (ValueAsMetadata)metadata;
			}
		}
		else
			Exchange(ref record.mArgs[0]);
		if (record.IsAssign)
			Exchange(ref record.mArgs[4]);
		record.Track(inst);
	}
}
