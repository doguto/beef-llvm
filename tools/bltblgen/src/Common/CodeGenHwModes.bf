// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/CodeGenHwModes.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The hardware modes of a target. Mode 0 is the default one.
class CodeGenHwModes
{
	/// The HwMode records, from mode 1 on.
	public List<Record> mModes = new .() ~ delete _;
	Dictionary<Record, List<(int mode, Record object)>> mSelects = new .() ~ DeleteDictionaryAndValues!(_);
	/// The HwModeSelect records in the order of their names.
	public List<Record> mSelectRecords = new .() ~ delete _;
	RecordKeeper mRecords;

	public this(RecordKeeper records)
	{
		mRecords = records;
		for (let rec in records.GetAllDerivedDefinitions("HwMode"))
		{
			// Sources can only refer to the default mode if they define it as well.
			if (rec.Name != "DefaultMode")
				mModes.Add(rec);
		}
		for (let rec in records.GetAllDerivedDefinitions("HwModeSelect"))
		{
			let modes = rec.GetListOfDefs("Modes", .. scope .()), objects = rec.GetListOfDefs("Objects", .. scope .());
			// Target.td checks this too.
			Runtime.Assert(modes.Count == objects.Count);
			let items = new List<(int mode, Record object)>();
			for (int i < modes.Count)
				items.Add((GetId(modes[i]), objects[i]));
			mSelects.Add(rec, items);
			mSelectRecords.Add(rec);
		}
	}

	/// The number of modes with the default one.
	public int Count => mModes.Count + 1;

	public int GetId(Record mode) => mModes.IndexOf(mode) + 1;

	public StringView GetName(int id) => (id == 0) ? "DefaultMode" : mModes[id - 1].Name;

	/// What a HwModeSelect record chooses in each mode.
	public Span<(int mode, Record object)> GetSelect(Record rec) => mSelects[rec];
}
