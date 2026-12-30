// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/ExegesisEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the performance counters of processors for llvm-exegesis.
class ExegesisEmitter
{
	struct ValidationCounter : this(int64 mEvent, StringView mEventName, int mNumber);

	RecordKeeper mRecords;
	StringView mTarget;
	/// The names of all counters, sorted.
	List<StringView> mCounters = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		let diag = records.mDiag;
		void AddCounter(Record def)
		{
			let name = def.GetString("Counter");
			if (!name.IsEmpty && !mCounters.Contains(name))
				mCounters.Add(name);
		}
		for (let def in records.GetAllDerivedDefinitions("ProcPfmCounters"))
		{
			let seen = scope HashSet<StringView>();
			for (let counter in def.GetListOfDefs("IssueCounters", .. scope .()))
			{
				let resource = counter.GetString("ResourceName");
				if (resource.IsEmpty)
					diag.Fatal(counter.mLocs, "invalid empty ResourceName");
				if (!seen.Add(resource))
					diag.Fatal(counter.mLocs, scope $"duplicate ResourceName {resource}");
				AddCounter(counter);
			}
			for (let counter in def.GetListOfDefs("ValidationCounters", .. scope .()))
				AddCounter(counter);
			AddCounter(def.GetDef("CycleCounter"));
			AddCounter(def.GetDef("UopsCounter"));
		}
		mCounters.Sort(scope (a, b) => StringView.Compare(a, b, false));

		let targets = records.GetAllDerivedDefinitions("Target");
		if (targets.IsEmpty)
			diag.Fatal("No 'Target' subclasses defined!");
		if (targets.Length != 1)
			diag.Fatal("Multiple subclasses of Target defined!");
		mTarget = targets[0].Name;
	}

	int GetNumber(StringView counter)
	{
		let number = mCounters.IndexOf(counter);
		if (number < 0)
			mRecords.mDiag.Fatal(scope $"no pfm counter id for {counter}");
		return number;
	}

	void EmitCounter(String os, Record def, StringView field, StringView kind)
	{
		let counter = def.GetDef(field).GetString("Counter");
		if (counter.IsEmpty)
			os.AppendF($"  nullptr,  // No {kind} counter.\n");
		else
			os.AppendF($"  {mTarget}PfmCounterNames[{GetNumber(counter)}],  // {(kind == "cycle") ? "Cycle" : "Uops"} counter\n");
	}

	void EmitProcessor(String os, Record def, ref int issueOffset)
	{
		let issueCount = def.GetListOfDefs("IssueCounters", .. scope .()).Count;
		let validations = scope List<ValidationCounter>();
		for (let counter in def.GetListOfDefs("ValidationCounters", .. scope .()))
		{
			let event = counter.GetDef("EventType");
			validations.Add(.(event.GetInt("EventNumber"), event.Name, GetNumber(counter.GetString("Counter"))));
		}
		StableSort.Sort(validations, scope (a, b) => a.mEvent <=> b.mEvent);
		if (!validations.IsEmpty)
		{
			os.AppendF($"\nstatic const std::pair<ValidationEvent, const char*> {mTarget}{def.Name}ValidationCounters[] = {{\n");
			for (let counter in validations)
				os.AppendF($"  {{ {counter.mEventName}, {mTarget}PfmCounterNames[{counter.mNumber}]}},\n");
			os.Append("};\n");
		}

		os.AppendF($"\nstatic const PfmCountersInfo {mTarget}{def.Name} = {{\n");
		EmitCounter(os, def, "CycleCounter", "cycle");
		EmitCounter(os, def, "UopsCounter", "uops");
		if (issueCount == 0)
			os.Append("  nullptr, 0, // No issue counters\n");
		else
			os.AppendF($"  {mTarget}PfmIssueCounters + {issueOffset}, {issueCount}, // Issue counters.\n");
		if (validations.IsEmpty)
			os.Append("  nullptr, 0 // No validation counters.\n");
		else
			os.AppendF($"  {mTarget}{def.Name}ValidationCounters, {validations.Count} // Validation counters.\n");
		os.Append("};\n");
		issueOffset += issueCount;
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Exegesis Tables");
		os.AppendF($"\nstatic const char *{mTarget}PfmCounterNames[] = {{\n");
		for (let counter in mCounters)
			os.AppendF($"  \"{counter}\", // {@counter.Index}\n");
		os.Append("};\n\n");

		let processors = mRecords.GetAllDerivedDefinitions("ProcPfmCounters");
		let issues = scope String();
		for (let def in processors)
		{
			for (let counter in def.GetListOfDefs("IssueCounters", .. scope .()))
				issues.AppendF($"  {{ {mTarget}PfmCounterNames[{GetNumber(counter.GetString("Counter"))}], \"{counter.GetString("ResourceName")}\"}},\n");
		}
		if (!issues.IsEmpty)
			os.AppendF($"static const PfmCountersInfo::IssueCounter {mTarget}PfmIssueCounters[] = {{\n{issues}}};\n");
		int issueOffset = 0;
		for (let def in processors)
			EmitProcessor(os, def, ref issueOffset);
		os.Append('\n');

		let bindings = scope List<Record>()..AddRange(mRecords.GetAllDerivedDefinitions("PfmCountersBinding"));
		StableSort.Sort(bindings, scope (a, b) => StringView.Compare(a.GetString("CpuName"), b.GetString("CpuName"), false));
		os.AppendF($"// Sorted (by CpuName) array of pfm counters.\nstatic const CpuAndPfmCounters {mTarget}CpuPfmCounters[] = {{\n");
		for (let binding in bindings)
			os.AppendF($"  {{ \"{binding.GetString("CpuName")}\", &{mTarget}{binding.GetDef("Counters").Name} }},\n");
		os.Append("};\n\n");
	}
}
