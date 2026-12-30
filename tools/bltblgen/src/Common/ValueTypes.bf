// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of getValueType and getEnumName of llvm/utils/TableGen/Common/CodeGenTarget.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The machine value types, which upstream has as an enumeration generated from the same ValueTypes.td that every target includes.
class ValueTypes
{
	/// A type's number is the one it has in MVT::SimpleValueType; 0 is no type.
	List<Record> mTypes = new .() ~ delete _;
	Dictionary<StringView, int32> mNumbers = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		let defs = scope List<Record>();
		defs.AddRange(records.GetAllDerivedDefinitionsIfDefined("ValueType"));
		defs.Sort(scope (a, b) => a.mId <=> b.mId);
		mTypes.Add(null);
		mNumbers.Add("INVALID_SIMPLE_VALUE_TYPE", 0);
		for (let def in defs)
		{
			// Targets define further names for these types.
			if (mNumbers.TryAdd(def.GetString("LLVMName"), (.)mTypes.Count))
				mTypes.Add(def);
		}
	}

	public int32 GetNumber(StringView name) => mNumbers.TryGetValue(name, let number) ? number : 0;

	/// The number of the type that a ValueType record stands for.
	public int32 GetNumber(Record type) => GetNumber(type.GetString("LLVMName"));

	/// The ValueType record with a number.
	public Record this[int number] => mTypes[number];

	public StringView GetName(int number) => (number == 0) ? "INVALID_SIMPLE_VALUE_TYPE" : mTypes[number].GetString("LLVMName");
	public int GetSize(int number) => mTypes[number].GetInt("Size");
}
