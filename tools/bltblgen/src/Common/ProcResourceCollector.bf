// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenSchedModels::collectProcResources in llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Finds the resources that the reads and writes need on each processor.
class ProcResourceCollector
{
	RecordKeeper mRecords;
	CodeGenSchedModels mModels;

	public this(RecordKeeper records, CodeGenSchedModels models)
	{
		mRecords = records;
		mModels = models;
	}

	Diagnostics Diag => mRecords.mDiag;

	public void Run()
	{
		let writes = scope List<int>(), reads = scope List<int>();
		void AddOperands(Record def, CodeGenProcModel model)
		{
			writes.Clear();
			reads.Clear();
			mModels.FindRWs(def, "OperandReadWrites", writes, reads);
			AddRWs(writes, reads, .(&model.mIndex, 1));
		}
		for (let cls in mModels.mClasses)
		{
			if (cls.mItinerary != null)
			{
				for (let model in mModels.mModels)
				{
					if (let def = mModels.FindItinRW(model, cls.mItinerary))
						AddOperands(def, model);
				}
				continue;
			}
			for (let instRW in cls.mInstRWs)
				AddOperands(instRW, mModels.GetModel(instRW.GetDef("SchedModel")));
			AddRWs(cls.mWrites, cls.mReads, cls.mProcessors);
		}

		for (let def in mRecords.GetAllDerivedDefinitions("WriteRes"))
			AddWriteResources(def, mModels.GetModel(def.GetDef("SchedModel")));
		for (let def in mRecords.GetAllDerivedDefinitions("SchedWriteRes"))
			AddWriteResources(def, mModels.GetModel(def.GetDef("SchedModel")));
		for (let def in mRecords.GetAllDerivedDefinitions("ReadAdvance"))
			AddReadAdvance(def, mModels.GetModel(def.GetDef("SchedModel")));
		for (let def in mRecords.GetAllDerivedDefinitions("SchedReadAdvance"))
		{
			if (let model = mModels.GetModelOf(def))
				AddReadAdvance(def, model);
		}
		// Resources can matter without being used, for the size of their buffers.
		for (let kind in StringView[?]("ProcResGroup", "ProcResourceUnits"))
		{
			for (let def in mRecords.GetAllDerivedDefinitions(kind))
			{
				let model = mModels.GetModelOf(def);
				if ((model != null) && !model.mResources.Contains(def))
					model.mResources.Add(def);
			}
		}
		for (let model in mModels.mModels)
		{
			static int Compare(Record a, Record b) => Record.CompareNumeric(a.Name, b.Name);
			model.mWriteResources.Sort(scope => Compare);
			model.mReadAdvances.Sort(scope => Compare);
			model.mResources.Sort(scope => Compare);
			CheckGroups(model);
		}
	}

	void AddRWs(Span<int> writes, Span<int> reads, Span<int> processors)
	{
		for (let write in writes)
			AddRW(write, false, processors);
		for (let read in reads)
			AddRW(read, true, processors);
	}

	void AddRW(int index, bool isRead, Span<int> processors)
	{
		let rw = mModels.GetRW(index, isRead);
		if ((rw.mDef != null) && rw.mDef.IsSubClassOf(isRead ? "SchedReadAdvance" : "SchedWriteRes"))
		{
			for (let processor in processors)
			{
				if (isRead)
					AddReadAdvance(rw.mDef, mModels.mModels[processor]);
				else
					AddWriteResources(rw.mDef, mModels.mModels[processor]);
			}
		}
		for (let alias in rw.mAliases)
		{
			let model = mModels.GetModelOf(alias);
			let parts = mModels.ExpandSequence(mModels.GetRWIndex(alias.GetDef("AliasRW")), isRead, .. scope .());
			for (let part in parts)
				AddRW(part, isRead, (model != null) ? .(&model.mIndex, 1) : processors);
		}
	}

	void AddWriteResources(Record def, CodeGenProcModel model)
	{
		if (model.mWriteResources.Contains(def))
			return;
		model.mWriteResources.Add(def);
		if (def.IsSubClassOf("WriteRes"))
		{
			let write = def.GetDef("WriteType");
			if (!model.mResourceOfWrite.TryAdd(write, def))
				Diag.Fatal(def.mLocs, scope $"WriteType of {write.Name} already used in another WriteRes");
		}
		for (var kind in def.GetListOfDefs("ProcResources", .. scope .()))
		{
			while (true)
			{
				let units = mModels.FindUnits(kind, model, def.mLocs);
				if (model.mResources.Contains(units))
					break;
				model.mResources.Add(units);
				if (units.IsSubClassOf("ProcResGroup") || units.IsUnset("Super"))
					break;
				kind = units.GetDef("Super");
			}
		}
	}

	void AddReadAdvance(Record def, CodeGenProcModel model)
	{
		for (let write in def.GetListOfDefs("ValidWrites", .. scope .()))
		{
			if (mModels.GetRWIndex(write) == 0)
				Diag.Fatal(def.mLocs, scope $"ReadAdvance referencing a ValidWrite that is not used by any instruction ({write.Name})");
			model.mReadWrites.Add(write);
		}
		if (model.mReadAdvances.Contains(def))
			return;
		model.mReadAdvances.Add(def);
		if (def.IsSubClassOf("ReadAdvance"))
		{
			let read = def.GetDef("ReadType");
			if (!model.mAdvanceOfRead.TryAdd(read, def))
				Diag.Fatal(def.mLocs, scope $"ReadType of {read.Name} already used in another ReadAdvance");
		}
	}

	/// Two groups that have a unit in common need a group that contains both.
	void CheckGroups(CodeGenProcModel model)
	{
		let groups = scope List<Record>();
		let units = scope List<HashSet<Record>>();
		defer { ClearAndDeleteItems!(units); }
		for (let resource in model.mResources)
		{
			if (!resource.IsSubClassOf("ProcResGroup"))
				continue;
			groups.Add(resource);
			let set = new HashSet<Record>();
			for (let unit in resource.GetListOfDefs("Resources", .. scope .()))
				set.Add(unit);
			units.Add(set);
		}
		static bool ContainsAll(HashSet<Record> set, HashSet<Record> other)
		{
			for (let item in other)
			{
				if (!set.Contains(item))
					return false;
			}
			return true;
		}
		for (int i < groups.Count)
		{
			for (int j = i + 1; j < groups.Count; j++)
			{
				bool overlaps = false;
				for (let unit in units[i])
					overlaps |= units[j].Contains(unit);
				if (!overlaps)
					continue;
				bool hasSuperGroup = false;
				for (let set in units)
					hasSuperGroup |= ContainsAll(set, units[i]) && ContainsAll(set, units[j]);
				if (!hasSuperGroup)
					Diag.Fatal(groups[i].mLocs, scope $"proc resource group overlaps with {groups[j].Name} but no supergroup contains both.");
			}
		}
	}
}

extension CodeGenSchedModels
{
	/// The units of a processor for a kind of resource.
	public Record FindUnits(Record kind, CodeGenProcModel model, Span<SMLoc> loc)
	{
		if (kind.IsSubClassOf("ProcResourceUnits"))
			return kind;
		Record found = null;
		void Add(Record def)
		{
			if (found != null)
				Diag.Fatal(loc, scope $"Multiple ProcessorResourceUnits associated with {kind.Name}");
			found = def;
		}
		for (let def in mRecords.GetAllDerivedDefinitions("ProcResourceUnits"))
		{
			if ((def.GetDef("Kind") == kind) && (def.GetDef("SchedModel") == model.mDef))
				Add(def);
		}
		if (kind.IsSubClassOf("ProcResGroup") && (kind.GetDef("SchedModel") == model.mDef))
			Add(kind);
		if (found == null)
			Diag.Fatal(loc, scope $"No ProcessorResources associated with {kind.Name}");
		return found;
	}
}
