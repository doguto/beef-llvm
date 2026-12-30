// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the scheduling tables of llvm/utils/TableGen/SubtargetEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the tables for the scheduling models of a target.
class SubtargetSchedEmitter
{
	const int cInvalidMicroOps = (1 << 13) - 1;
	const int cVariantMicroOps = cInvalidMicroOps - 1;

	struct ProcResource : this(uint16 mIndex, uint16 mRelease, uint16 mAcquire), IEquatable<Self>
	{
		public bool Equals(Self other) => (mIndex == other.mIndex) && (mRelease == other.mRelease) && (mAcquire == other.mAcquire);
	}

	struct WriteLatency : this(int16 mCycles, uint16 mWrite), IEquatable<Self>
	{
		public bool Equals(Self other) => (mCycles == other.mCycles) && (mWrite == other.mWrite);
	}

	struct ReadAdvance : this(int mUse, int mWrite, int mCycles), IEquatable<Self>
	{
		public bool Equals(Self other) => (mUse == other.mUse) && (mWrite == other.mWrite) && (mCycles == other.mCycles);
	}

	/// What a processor needs for a class of instructions. The positions are those in the tables that all processors share.
	struct ClassDesc
	{
		public int mMicroOps;
		public bool mBeginGroup, mEndGroup, mRetireOOO;
		public uint16 mResource, mResourceCount, mLatency, mLatencyCount, mAdvance, mAdvanceCount;
	}

	RecordKeeper mRecords;
	StringView mTargetName;
	CodeGenSchedModels mModels;
	List<ProcResource> mResources = new .() ~ delete _;
	List<WriteLatency> mLatencies = new .() ~ delete _;
	/// The names of the writes for each latency.
	List<String> mWriterNames = new .() ~ DeleteContainerAndItems!(_);
	List<ReadAdvance> mAdvances = new .() ~ delete _;
	/// Null for models without tables.
	List<List<ClassDesc>> mDescs = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records, StringView targetName, CodeGenSchedModels models)
	{
		mRecords = records;
		mTargetName = targetName;
		mModels = models;
		// The first entries are invalid.
		mResources.Add(default);
		mLatencies.Add(default);
		mWriterNames.Add(new .("InvalidWrite"));
		mAdvances.Add(default);
	}

	Diagnostics Diag => mRecords.mDiag;

	public void Run(String os)
	{
		os.Append("""
			#ifdef DBGFIELD
			#error "<target>GenSubtargetInfo.inc requires a DBGFIELD macro"
			#endif
			#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
			#define DBGFIELD(x) x,
			#define DBGVAL_OR_NULLPTR(x) x
			#else
			#define DBGFIELD(x)
			#define DBGVAL_OR_NULLPTR(x) nullptr
			#endif

			""");
		if (mModels.HasItineraries)
			EmitItineraries(os);
		os.Append("\n// ===============================================================\n// Data tables for the new per-operand machine model.\n");
		for (let model in mModels.mModels)
			mDescs.Add(model.HasInstrSchedModel ? GetClassDescs(model, .. new .()) : null);
		EmitTables(os);
		for (let model in mModels.mModels)
			EmitModel(os, model);
		os.Append("\n#undef DBGFIELD\n\n#undef DBGVAL_OR_NULLPTR\n");
	}

	// Itineraries

	struct Itinerary : this(int16 mMicroOps, uint16 mFirstStage, uint16 mLastStage, uint16 mFirstCycle, uint16 mLastCycle);

	void EmitItineraries(String os)
	{
		// Processors can share itineraries.
		let seen = scope HashSet<Record>();
		for (let model in mModels.mModels)
		{
			let units = model.mItineraries.GetListOfDefs("FU", .. scope .());
			if (!seen.Add(model.mItineraries) || units.IsEmpty)
				continue;
			let name = model.mItineraries.Name;
			os.AppendF($"\n// Functional units for \"{name}\"\n");
			{
				let nameSpace = CodeScope.Namespace(os, scope $"{name}FU");
				for (let unit in units)
					os.AppendF($"  const InstrStage::FuncUnits {unit.Name} = 1ULL << {@unit.Index};\n");
				delete nameSpace;
			}
			let bypasses = model.mItineraries.GetListOfDefs("BP", .. scope .());
			if (bypasses.IsEmpty)
				continue;
			os.AppendF($"\n// Pipeline forwarding paths for itineraries \"{name}\"\n");
			let nameSpace = CodeScope.Namespace(os, scope $"{name}Bypass");
			os.Append("  const unsigned NoBypass = 0;\n");
			for (let bypass in bypasses)
				os.AppendF($"  const unsigned {bypass.Name} = 1 << {@bypass.Index};\n");
			delete nameSpace;
		}

		let stages = scope String(), cycles = scope String(), bypasses = scope String(), tables = scope String();
		stages.AppendF($"\nextern const llvm::InstrStage {mTargetName}Stages[] = {{\n  {{ 0, 0, 0, llvm::InstrStage::Required }}, // No itinerary\n");
		cycles.AppendF($"extern const unsigned {mTargetName}OperandCycles[] = {{\n  0, // No itinerary\n");
		bypasses.AppendF($"extern const unsigned {mTargetName}ForwardingPaths[] = {{\n 0, // No itinerary\n");
		int stageCount = 1, cycleCount = 1;
		let stageOfText = scope Dictionary<String, uint16>();
		defer
		{
			for (let key in stageOfText.Keys)
				delete key;
		}
		seen.Clear();
		for (let model in mModels.mModels)
		{
			if (!model.HasItineraries)
				continue;
			let isNew = seen.Add(model.mItineraries);
			if (isNew)
				tables.AppendF($"\nstatic constexpr llvm::InstrItinerary {model.mItineraries.Name}[] = {{\n");
			for (int i < mModels.mInstructionClassCount)
			{
				Itinerary itinerary = default;
				if (let data = model.mItineraryOfClass[i])
				{
					let name = model.mItineraries.Name;
					let text = scope String();
					let count = AppendStages(text, name, data);
					if ((count > 0) && !stageOfText.TryGetValue(text, out itinerary.mFirstStage))
					{
						stages.AppendF($"{text}, // ");
						AppendRange(stages, stageCount, count);
						itinerary.mFirstStage = (.)stageCount;
						stageOfText.Add(new .(text), itinerary.mFirstStage);
						stageCount += count;
					}
					// Unlike the stages, these get new entries each time. Upstream looks them up with another key than that of its insertion.
					let operandCycles = data.GetListOfInts("OperandCycles", .. scope .());
					if (!operandCycles.IsEmpty)
					{
						itinerary.mFirstCycle = (.)cycleCount;
						for (let cycle in operandCycles)
							cycles.AppendF($"{(@cycle.Index == 0) ? "" : ", "}  {cycle}");
						cycles.Append(", // ");
						AppendRange(cycles, cycleCount, operandCycles.Count);
						let paths = data.GetListOfDefs("Bypasses", .. scope .());
						for (int j < Math.Max(paths.Count, operandCycles.Count))
						{
							bypasses.Append((j == 0) ? "" : ", ");
							if (j < paths.Count)
								bypasses.AppendF($"{name}Bypass::{paths[j].Name}");
							else
								bypasses.Append(" 0");
						}
						bypasses.Append(", // ");
						AppendRange(bypasses, cycleCount, operandCycles.Count);
						cycleCount += operandCycles.Count;
					}
					itinerary.mLastStage = (.)(itinerary.mFirstStage + count);
					itinerary.mLastCycle = (.)(itinerary.mFirstCycle + operandCycles.Count);
					itinerary.mMicroOps = (.)data.GetInt("NumMicroOps");
				}
				if (isNew)
					tables.AppendF($"  {{ {itinerary.mMicroOps}, {itinerary.mFirstStage}, {itinerary.mLastStage}, {itinerary.mFirstCycle}, {itinerary.mLastCycle} }}, // {i} {mModels.mClasses[i].mName}\n");
			}
			if (isNew)
				tables.Append("  { 0, uint16_t(~0U), uint16_t(~0U), uint16_t(~0U), uint16_t(~0U) }// end marker\n};\n");
		}
		os.Append(stages);
		os.Append("  { 0, 0, 0, llvm::InstrStage::Required } // End stages\n};\n");
		os.Append(cycles);
		os.Append("  0 // End operand cycles\n};\n");
		os.Append(bypasses);
		os.Append(" 0 // End bypass tables\n};\n");
		os.Append(tables);
	}

	static void AppendRange(String text, int first, int count)
	{
		text.AppendF($"{first}");
		if (count > 1)
			text.AppendF($"-{first + count - 1}");
		text.Append('\n');
	}

	static int AppendStages(String text, StringView name, Record data)
	{
		let stages = data.GetListOfDefs("Stages", .. scope .());
		for (let stage in stages)
		{
			text.AppendF($"{(@stage.Index == 0) ? "" : ", "}  {{ {stage.GetInt("Cycles")}, ");
			for (let unit in stage.GetListOfDefs("Units", .. scope .()))
				text.AppendF($"{(@unit.Index == 0) ? "" : " | "}{name}FU::{unit.Name}");
			text.AppendF($", {stage.GetInt("TimeInc")}, (llvm::InstrStage::ReservationKinds){stage.GetInt("Kind")} }}");
		}
		return stages.Count;
	}

	// Classes

	/// The resources of a read or write on a processor.
	Record FindResources(CodeGenSchedRW rw, CodeGenProcModel model, bool isRead)
	{
		let direct = isRead ? "SchedReadAdvance" : "SchedWriteRes";
		if (rw.mDef.IsSubClassOf(direct))
			return rw.mDef;
		let alias = mModels.FindAlias(rw, model, true)?.mDef;
		if ((alias != null) && alias.IsSubClassOf(direct))
			return alias;
		let table = isRead ? model.mAdvanceOfRead : model.mResourceOfWrite;
		table.TryGetValue(rw.mDef, var result);
		if ((alias != null) && table.TryGetValue(alias, let ofAlias))
		{
			if (result != null)
				Diag.Fatal(ofAlias.mLocs, scope $"Resources are defined for both {isRead ? "SchedRead" : "SchedWrite"} and its alias on processor {model.mName}");
			result = ofAlias;
		}
		if ((result == null) && !(isRead && (rw.mDef.Name == "ReadDefault")))
			Diag.Fatal(model.mDef.mLocs, scope $"Processor does not define resources for {rw.mDef.Name}");
		return result;
	}

	struct ResourceUse : this(Record mResource, int64 mRelease, int64 mAcquire);

	/// Adds the groups and super resources that contain resources.
	void ExpandResources(List<ResourceUse> uses, CodeGenProcModel model)
	{
		let count = uses.Count;
		for (int i < count)
		{
			let use = uses[i];
			var def = use.mResource;
			let parts = scope List<Record>();
			if (def.IsSubClassOf("ProcResGroup"))
				def.GetListOfDefs("Resources", parts);
			else
			{
				parts.Add(def);
				def = mModels.FindUnits(def, model, def.mLocs);
				for (var part = def; !part.IsUnset("Super");)
				{
					if (part.IsSubClassOf("ProcResGroup"))
						Diag.Fatal(part.mLocs, "Processor resource group  cannot be a super resources.");
					part = mModels.FindUnits(part.GetDef("Super"), model, part.mLocs);
					uses.Add(.(part, use.mRelease, use.mAcquire));
				}
			}
			for (let group in model.mResources)
			{
				if ((group == def) || !group.IsSubClassOf("ProcResGroup"))
					continue;
				let members = group.GetListOfDefs("Resources", .. scope .());
				bool containsAll = true;
				for (let part in parts)
					containsAll &= members.Contains(part);
				if (containsAll)
					uses.Add(.(group, use.mRelease, use.mAcquire));
			}
		}
	}

	/// Appends what a write uses to resources, where each one stands once.
	void AddResources(Record def, CodeGenProcModel model, List<ProcResource> resources)
	{
		let kinds = def.GetListOfDefs("ProcResources", .. scope .());
		let release = def.GetListOfInts("ReleaseAtCycles", .. scope .()), acquire = def.GetListOfInts("AcquireAtCycles", .. scope .());
		if (!release.IsEmpty && (release.Count != kinds.Count))
			Diag.Fatal(def.mLocs, scope $"Inconsistent release at cycles: size(ReleaseAtCycles) != size(ProcResources): {kinds.Count} vs {release.Count}");
		if (!acquire.IsEmpty && (acquire.Count != kinds.Count))
			Diag.Fatal(def.mLocs, scope $"Inconsistent resource cycles: size(AcquireAtCycles) != size(ProcResources): {acquire.Count} vs {kinds.Count}");
		let uses = scope List<ResourceUse>();
		for (let kind in kinds)
			uses.Add(.(kind, release.IsEmpty ? 1 : release[@kind.Index], acquire.IsEmpty ? 0 : acquire[@kind.Index]));
		ExpandResources(uses, model);
		for (let use in uses)
		{
			let index = model.GetResourceIndex(use.mResource);
			if (use.mAcquire > use.mRelease)
				Diag.Fatal(def.mLocs, "Inconsistent resource cycles: AcquireAtCycles <= ReleaseAtCycles must hold.");
			if (use.mAcquire < 0)
				Diag.Fatal(def.mLocs, "Invalid value: AcquireAtCycle must be a non-negative value.");
			bool isKnown = false;
			for (var resource in ref resources)
			{
				if (resource.mIndex != index)
					continue;
				// Uses of the same resource come one after another.
				resource.mRelease = (.)(resource.mRelease + use.mRelease);
				isKnown = true;
				break;
			}
			if (!isKnown)
				resources.Add(.((.)index, (.)use.mRelease, (.)use.mAcquire));
		}
	}

	/// The reads and writes for a class on a processor.
	void FindOperands(CodeGenSchedClass cls, CodeGenProcModel model, List<int> writes, List<int> reads)
	{
		Record def = null;
		for (let instRW in cls.mInstRWs)
		{
			if (mModels.GetModel(instRW.GetDef("SchedModel")) == model)
			{
				def = instRW;
				break;
			}
		}
		if (def != null)
			mModels.FindRWs(def, "OperandReadWrites", writes, reads);
		else
		{
			writes.AddRange(cls.mWrites);
			reads.AddRange(cls.mReads);
		}
		if (!writes.IsEmpty)
			return;
		for (let itinRW in model.mItinRWs)
		{
			if (itinRW.GetListOfDefs("MatchedItinClasses", .. scope .()).Contains(cls.mItinerary))
			{
				mModels.FindRWs(itinRW, "OperandReadWrites", writes, reads);
				return;
			}
		}
	}

	/// Finds a list in a table, or appends it.
	static uint16 FindOrAdd<T>(List<T> table, List<T> items, out bool isNew) where T : IEquatable<T>
	{
		isNew = false;
		for (int start = 0; start + items.Count <= table.Count; start++)
		{
			int i = 0;
			while ((i < items.Count) && table[start + i].Equals(items[i]))
				i++;
			if (i == items.Count)
				return (.)start;
		}
		isNew = true;
		let result = table.Count;
		table.AddRange(items);
		return (.)result;
	}

	void GetClassDescs(CodeGenProcModel model, List<ClassDesc> result)
	{
		for (let cls in mModels.mClasses)
		{
			result.Add(default);
			ref ClassDesc desc = ref result.Back;
			bool hasVariants = false;
			for (let transition in cls.mTransitions)
				hasVariants |= transition.mProcessor == model.mIndex;
			if (hasVariants)
			{
				desc.mMicroOps = cVariantMicroOps;
				continue;
			}
			if ((cls.mProcessors[0] != 0) && !cls.mProcessors.Contains(model.mIndex))
				continue;
			let writes = scope List<int>(), reads = scope List<int>();
			FindOperands(cls, model, writes, reads);
			if (writes.IsEmpty)
				desc.mMicroOps = cInvalidMicroOps;

			let resources = scope List<ProcResource>();
			let latencies = scope List<WriteLatency>();
			let writerNames = scope List<StringView>();
			for (let write in writes)
			{
				let sequence = mModels.ExpandSequence(write, false, model, .. scope .());
				let last = mModels.GetRW(sequence.Back, false);
				writerNames.Add(last.mName);
				int cycles = 0;
				for (let part in sequence)
				{
					let def = FindResources(mModels.GetRW(part, false), model, false);
					if (def.GetBit("Unsupported"))
					{
						desc.mMicroOps = cInvalidMicroOps;
						break;
					}
					cycles += def.GetInt("Latency");
					// The field has 13 bits.
					desc.mMicroOps = (desc.mMicroOps + def.GetInt("NumMicroOps")) & cInvalidMicroOps;
					let isSingle = def.GetBit("SingleIssue");
					desc.mBeginGroup |= def.GetBit("BeginGroup") || isSingle;
					desc.mEndGroup |= def.GetBit("EndGroup") || isSingle;
					desc.mRetireOOO |= def.GetBit("RetireOOO");
					AddResources(def, model, resources);
				}
				// The write only matters if some read distinguishes it.
				let isRead = (last.mDef != null) && model.mReadWrites.Contains(last.mDef);
				latencies.Add(.((.)cycles, (.)(isRead ? last.mIndex : 0)));
			}

			let advances = scope List<ReadAdvance>();
			for (let read in reads)
			{
				let def = FindResources(mModels.GetRW(read, true), model, true);
				if (def == null)
					continue;
				if (def.GetBit("Unsupported"))
				{
					desc.mMicroOps = cInvalidMicroOps;
					break;
				}
				let validWrites = def.GetListOfDefs("ValidWrites", .. scope .());
				let tunables = def.GetListOfInts("CycleTunables", .. scope .());
				let start = advances.Count;
				let cycles = def.GetInt("Cycles");
				if (validWrites.IsEmpty)
					advances.Add(.(@read.Index, 0, cycles));
				for (let write in validWrites)
				{
					let tunable = (@write.Index < tunables.Count) ? tunables[@write.Index] : 0;
					ReadAdvance advance = .(@read.Index, mModels.GetRWIndex(write), cycles + tunable);
					int position = advances.Count;
					while ((position > start) && ((advances[position - 1].mWrite > advance.mWrite) ||
						((advances[position - 1].mWrite == advance.mWrite) && (advances[position - 1].mCycles > advance.mCycles))))
						position--;
					advances.Insert(position, advance);
				}
			}
			if (desc.mMicroOps == cInvalidMicroOps)
			{
				resources.Clear();
				latencies.Clear();
				advances.Clear();
			}

			resources.Sort(scope (a, b) => a.mIndex <=> b.mIndex);
			desc.mResourceCount = (.)resources.Count;
			desc.mResource = FindOrAdd(mResources, resources, ?);
			desc.mLatencyCount = (.)latencies.Count;
			desc.mLatency = FindOrAdd(mLatencies, latencies, let isNew);
			// The table keeps no names for a class that turns out to be invalid.
			for (int i < latencies.Count)
			{
				if (isNew)
					mWriterNames.Add(new .(writerNames[i]));
				else if (!mWriterNames[desc.mLatency + i].Contains(writerNames[i]))
					mWriterNames[desc.mLatency + i].AppendF($"_{writerNames[i]}");
			}
			desc.mAdvanceCount = (.)advances.Count;
			desc.mAdvance = FindOrAdd(mAdvances, advances, ?);
		}
	}

	/// Appends a number with a width of at least two.
	static void AppendPadded(String os, int value)
	{
		if ((value >= 0) && (value < 10))
			os.Append(' ');
		os.AppendF($"{value}");
	}

	void EmitTables(String os)
	{
		/// Appends one of the tables without its first entry, which is invalid.
		void EmitTable(StringView fields, StringView type, StringView name, StringView invalid, int count, delegate void(int index) appendEntry, List<String> comments)
		{
			os.AppendF($"\n// {{{fields}}}\nextern const llvm::{type} {mTargetName}{name}[] = {{\n  {invalid}, // Invalid\n");
			for (int i = 1; i < count; i++)
			{
				os.Append("  {");
				appendEntry(i);
				os.AppendF($"}}{(i + 1 < count) ? "," : ""} // #{i}");
				if (comments != null)
					os.AppendF($" {comments[i]}");
				os.Append('\n');
			}
			os.AppendF($"}}; // {mTargetName}{name}\n");
		}
		EmitTable("ProcResourceIdx, ReleaseAtCycle, AcquireAtCycle", "MCWriteProcResEntry", "WriteProcResTable", "{ 0,  0,  0 }", mResources.Count, scope (i) =>
			{
				AppendPadded(os, mResources[i].mIndex);
				os.Append(", ");
				AppendPadded(os, mResources[i].mRelease);
				os.Append(",  ");
				AppendPadded(os, mResources[i].mAcquire);
			}, null);
		EmitTable("Cycles, WriteResourceID", "MCWriteLatencyEntry", "WriteLatencyTable", "{ 0,  0}", mLatencies.Count, scope (i) =>
			{
				AppendPadded(os, mLatencies[i].mCycles);
				os.Append(", ");
				AppendPadded(os, mLatencies[i].mWrite);
			}, mWriterNames);
		EmitTable("UseIdx, WriteResourceID, Cycles", "MCReadAdvanceEntry", "ReadAdvanceTable", "{0,  0,  0}", mAdvances.Count, scope (i) =>
			{
				os.AppendF($"{mAdvances[i].mUse}, ");
				AppendPadded(os, mAdvances[i].mWrite);
				os.Append(", ");
				AppendPadded(os, mAdvances[i].mCycles);
			}, null);

		let names = scope StringToOffsetTable();
		let invalidName = names.Add("InvalidSchedClass");
		for (let model in mModels.mModels)
		{
			let descs = mDescs[@model.Index];
			if (descs == null)
				continue;
			os.Append("\n// {Name, NumMicroOps, BeginGroup, EndGroup, RetireOOO, WriteProcResIdx,#, WriteLatencyIdx,#, ReadAdvanceIdx,#}\n");
			os.AppendF($"static const llvm::MCSchedClassDesc {model.mName}SchedClasses[] = {{\n  {{DBGFIELD({invalidName})  {cInvalidMicroOps}, false, false, false, 0, 0,  0, 0,  0, 0}},\n");
			for (int i = 1; i < descs.Count; i++)
			{
				let desc = descs[i];
				let name = mModels.mClasses[i].mName;
				os.AppendF($"  {{DBGFIELD(/*{name}*/ {names.Add(name)}) ");
				os.Append(' ', Math.Max(18 - name.Length, 0));
				os.AppendF($"{desc.mMicroOps}, {desc.mBeginGroup ? "true" : "false"}, {desc.mEndGroup ? "true" : "false"}, {desc.mRetireOOO ? "true" : "false"}, ");
				AppendPadded(os, desc.mResource);
				os.AppendF($", {desc.mResourceCount}, ");
				AppendPadded(os, desc.mLatency);
				os.AppendF($", {desc.mLatencyCount}, ");
				AppendPadded(os, desc.mAdvance);
				os.AppendF($", {desc.mAdvanceCount}}}, // #{i}\n");
			}
			os.AppendF($"}}; // {model.mName}SchedClasses\n");
		}
		names.EmitDefinition(os, scope $"{mTargetName}SchedClassNames");
	}

	// Processors

	void EmitExtraInfo(String os, CodeGenProcModel model)
	{
		int costCount = 0;
		for (let file in model.mRegisterFiles)
			costCount += file.mCosts.Count;
		if (costCount > 0)
		{
			os.AppendF($"\n// {{RegisterClassID, Register Cost, AllowMoveElimination }}\nstatic const llvm::MCRegisterCostEntry {model.mName}RegisterCosts[] = {{\n");
			for (let file in model.mRegisterFiles)
			{
				for (let cost in file.mCosts)
				{
					os.Append("  { ");
					if (cost.cls.GetValue("Namespace") != null)
						os.AppendF($"{cost.cls.GetString("Namespace")}::");
					os.AppendF($"{cost.cls.Name}RegClassID, {cost.cost}, {cost.allowsMoveElimination ? 1 : 0}}},\n");
				}
			}
			os.Append("};\n\n // {Name, #PhysRegs, #CostEntries, IndexToCostTbl, MaxMovesEliminatedPerCycle, AllowZeroMoveEliminationOnly }\n");
			os.AppendF($"static const llvm::MCRegisterFileDesc {model.mName}RegisterFiles[] = {{\n  {{ \"InvalidRegisterFile\", 0, 0, 0, 0, 0 }},\n");
			int index = 0;
			for (let file in model.mRegisterFiles)
			{
				os.AppendF($"  {{ \"{file.mDef.Name}\", {file.mPhysicalRegisterCount}, {file.mCosts.Count}, {index}, {file.mMaxMovesEliminatedPerCycle}, {file.mAllowsOnlyZeroMoveElimination ? 1 : 0}}},\n");
				index += file.mCosts.Count;
			}
			os.Append("};\n");
		}

		int64 GetUnitInt(StringView field) => (model.mRetireControlUnit == null) ? 0 : Math.Max(model.mRetireControlUnit.GetInt(field), 0);
		os.AppendF($"\nstatic const llvm::MCExtraProcessorInfo {model.mName}ExtraInfo = {{\n  {GetUnitInt("ReorderBufferSize")}, // ReorderBufferSize\n  {GetUnitInt("MaxRetirePerCycle")}, // MaxRetirePerCycle\n  ");
		if (model.mRegisterFiles.IsEmpty)
			os.Append("nullptr,\n  0");
		else
			os.AppendF($"{model.mName}RegisterFiles,\n  {1 + model.mRegisterFiles.Count}");
		os.Append(", // Number of register files.\n  ");
		if (costCount > 0)
			os.AppendF($"{model.mName}RegisterCosts,\n  ");
		else
			os.Append("nullptr,\n  ");
		os.AppendF($"{costCount}, // Number of register cost entries.\n");
		int GetQueue(Record queue)
		{
			if (queue == null)
				return 0;
			let index = model.mResources.IndexOf(queue.GetDef("QueueDescriptor"));
			return 1 + ((index < 0) ? model.mResources.Count : index);
		}
		os.AppendF($"  {GetQueue(model.mLoadQueue)}, // Resource Descriptor for the Load Queue\n  {GetQueue(model.mStoreQueue)}, // Resource Descriptor for the Store Queue\n}};\n");
	}

	void EmitResources(String os, CodeGenProcModel model)
	{
		os.AppendF($"\nstatic const unsigned {model.mName}ProcResourceSubUnits[] = {{\n  0,  // Invalid\n");
		for (let resource in model.mResources)
		{
			if (!resource.IsSubClassOf("ProcResGroup"))
				continue;
			for (let part in resource.GetListOfDefs("Resources", .. scope .()))
			{
				let units = mModels.FindUnits(part, model, resource.mLocs);
				for (int i < units.GetInt("NumUnits"))
					os.AppendF($"  {model.GetResourceIndex(units)}, ");
			}
			os.AppendF($"  // {resource.Name}\n");
		}
		os.Append("};\n\n// {Name, NumUnits, SuperIdx, BufferSize, SubUnitsIdxBegin}\n");
		os.AppendF($"static const llvm::MCProcResourceDesc {model.mName}ProcResources[] = {{\n  {{\"InvalidUnit\", 0, 0, 0, 0}},\n");
		int64 offset = 1;
		for (let resource in model.mResources)
		{
			Record superDef = null;
			int64 unitCount = 0;
			let start = offset;
			if (resource.IsSubClassOf("ProcResGroup"))
			{
				for (let part in resource.GetListOfDefs("Resources", .. scope .()))
					unitCount += part.GetInt("NumUnits");
				offset += unitCount;
			}
			else
			{
				if (!resource.IsUnset("Super"))
					superDef = mModels.FindUnits(resource.GetDef("Super"), model, resource.mLocs);
				unitCount = resource.GetInt("NumUnits");
			}
			os.AppendF($"  {{\"{resource.Name}\", ");
			os.Append(' ', Math.Max(15 - resource.Name.Length, 0));
			os.AppendF($"{unitCount}, {(superDef == null) ? 0 : model.GetResourceIndex(superDef)}, {resource.GetInt("BufferSize")}, ");
			if (offset != start)
				os.AppendF($"{model.mName}ProcResourceSubUnits + {start}");
			else
				os.Append("nullptr");
			os.AppendF($"}}, // #{@resource.Index + 1}");
			if (superDef != null)
				os.AppendF($", Super={superDef.Name}");
			os.Append('\n');
		}
		os.Append("};\n");
	}

	void EmitModel(String os, CodeGenProcModel model)
	{
		if (model.HasExtraInfo)
			EmitExtraInfo(os, model);
		if (model.HasInstrSchedModel)
			EmitResources(os, model);
		else if (!model.mResources.IsEmpty)
			Diag.Fatal(model.mDef.mLocs, "SchedMachineModel defines ProcResources without defining WriteRes SchedWriteRes");
		os.AppendF($"\nstatic const llvm::MCSchedModel {model.mName} = {{\n");
		for (let field in StringView[?]("IssueWidth", "MicroOpBufferSize", "LoopMicroOpBufferSize", "LoadLatency", "HighLatency", "MispredictPenalty"))
		{
			let value = model.mDef.GetInt(field);
			if (value >= 0)
				os.AppendF($"  {value}, // {field}\n");
			else
				os.AppendF($"  MCSchedModel::Default{field},\n");
		}
		for (let field in StringView[?]("PostRAScheduler", "CompleteModel", "EnableIntervals"))
			os.AppendF($"  {model.mDef.GetBit(field) ? "true" : "false"}, // {field}\n");
		os.AppendF($"  {model.mIndex}, // Processor ID\n");
		if (model.HasInstrSchedModel)
			os.AppendF($"  {model.mName}ProcResources,\n  {model.mName}SchedClasses,\n  {model.mResources.Count + 1},\n  {mModels.mClasses.Count},\n");
		else
			os.Append("  nullptr, nullptr, 0, 0, // No instruction-level machine model.\n");
		os.AppendF($"  DBGVAL_OR_NULLPTR(&{mTargetName}SchedClassNames), // SchedClassNames\n");
		if (model.HasItineraries)
			os.AppendF($"  {model.mItineraries.Name},\n");
		else
			os.Append("  nullptr, // No Itinerary\n");
		if (model.HasExtraInfo)
			os.AppendF($"  &{model.mName}ExtraInfo,\n");
		else
			os.Append("  nullptr // No extra processor descriptor\n");
		os.Append("};\n");
	}
}
