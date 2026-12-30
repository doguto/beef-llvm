// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The scheduling models of a target.
class CodeGenSchedModels
{
	RecordKeeper mRecords;
	CodeGenTarget mTarget;
	SetTheory mSets ~ delete _;

	/// The first one is for processors without a model.
	public List<CodeGenProcModel> mModels = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Record, int> mModelIndices = new .() ~ delete _;
	// The first write and read are invalid.
	List<CodeGenSchedRW> mWrites = new .() ~ DeleteContainerAndItems!(_);
	List<CodeGenSchedRW> mReads = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Record, CodeGenSchedRW> mRWOfDef = new .() ~ delete _;

	public List<CodeGenSchedClass> mClasses = new .() ~ DeleteContainerAndItems!(_);
	/// The classes for each hash of their keys.
	Dictionary<int, List<int>> mClassesOfHash = new .() ~ DeleteDictionaryAndValues!(_);
	/// The classes up to here are not inferred from variants.
	public int mInstructionClassCount;
	Dictionary<Record, int> mClassOfInstruction = new .() ~ delete _;
	public List<STIPredicateFunction> mSTIPredicates = new .() ~ DeleteContainerAndItems!(_);

	Diagnostics Diag => mRecords.mDiag;

	public this(RecordKeeper records, CodeGenTarget target)
	{
		mRecords = records;
		mTarget = target;
		mSets = new .(records);
		mSets.AddFieldExpander("InstRW", "Instrs");
		InstructionSets.AddOperators(mSets, target);

		CollectModels();
		CollectRWs();
		CollectClasses();
		CollectItineraries();
		CollectItinRWs();
		for (let model in mModels)
			model.mDef.GetListOfDefs("UnsupportedFeatures", model.mUnsupportedFeatures);
		InferClasses();
		scope ProcResourceCollector(mRecords, this).Run();
		CollectRegisterFiles();
		CollectRetireControlUnits();
		CollectQueues();
		CheckCompleteness();
		CheckNames("TIIPredicate", "FunctionName", " is multiply defined.", scope (name, text) => text.AppendF($" Previous definition of {name} was here."));
		CheckNames("STIPredicateDecl", "Name", " multiply declared.", scope (name, text) => text.Append("Previous declaration was here."));
		for (let def in mRecords.GetAllDerivedDefinitions("InstructionEquivalenceClass"))
		{
			if (def.GetList("Opcodes").Elements.IsEmpty)
				Diag.Fatal(def.mLocs, "Invalid InstructionEquivalenceClass defined with an empty opcode list.");
		}
		CollectSTIPredicates();
	}

	/// Two definitions of a class must not have the same name in a field.
	void CheckNames(StringView className, StringView field, StringView problem, delegate void(StringView name, String text) appendNote)
	{
		let defOfName = scope Dictionary<StringView, Record>();
		for (let def in mRecords.GetAllDerivedDefinitions(className))
		{
			let name = def.GetString(field);
			if (defOfName.TryAdd(name, def))
				continue;
			Diag.Error(def.mLocs, scope $"{(className == "STIPredicateDecl") ? "STIPredicate" : className} {name}{problem}");
			Diag.FatalNote(defOfName[name].mLocs, appendNote(name, .. scope .()));
		}
	}

	void CollectSTIPredicates()
	{
		let functionOfDeclaration = scope Dictionary<Record, STIPredicateFunction>();
		for (let def in mRecords.GetAllDerivedDefinitions("STIPredicate"))
		{
			let declaration = def.GetDef("Declaration");
			if (!functionOfDeclaration.TryGetValue(declaration, var fn))
			{
				fn = new STIPredicateFunction(declaration);
				mSTIPredicates.Add(fn);
				functionOfDeclaration.Add(declaration, fn);
			}
			fn.mDefinitions.Add(def);
		}
		for (let fn in mSTIPredicates)
			fn.Process(mModelIndices);
	}

	// Processors

	/// The record that identifies the model of a processor: its itineraries if it has some.
	static Record GetModelKey(Record processor)
	{
		let itineraries = processor.GetDef("ProcItin");
		return itineraries.GetList("IID").Elements.IsEmpty ? processor.GetDef("SchedModel") : itineraries;
	}

	public CodeGenProcModel GetModelForProcessor(Record processor) => GetModel(GetModelKey(processor));
	public CodeGenProcModel GetModel(Record def)
	{
		if (!mModelIndices.TryGetValue(def, let index))
			Diag.Fatal(def.mLocs, scope $"No processor uses the machine model {def.Name}");
		return mModels[index];
	}

	/// The model that a record is for, or null if it is for all.
	public CodeGenProcModel GetModelOf(Record def) => def.IsUnset("SchedModel") ? null : GetModel(def.GetDef("SchedModel"));

	/// Sorts records by their field Name. Two of them must not have the same one.
	public static void SortAndCheckNames(List<Record> records, StringView kind)
	{
		records.Sort(scope (a, b) =>
			{
				let order = Record.CompareNames(a.GetString("Name"), b.GetString("Name"));
				return (order != 0) ? order : a.mId <=> b.mId;
			});
		for (int i = 1; i < records.Count; i++)
		{
			let name = records[i].GetString("Name");
			if (records[i - 1].GetString("Name") != name)
				continue;
			let diag = records[i].mRecords.mDiag;
			diag.Error(records[i].mLocs, scope $"{kind} `{name}` is already defined.");
			diag.FatalNote(records[i - 1].mLocs, "Previous definition here.");
		}
	}

	void CollectModels()
	{
		let processors = scope List<Record>();
		processors.AddRange(mRecords.GetAllDerivedDefinitions("Processor"));
		SortAndCheckNames(processors, "Processor");
		void Add(Record key, StringView name, Record def, Record itineraries)
		{
			mModelIndices[key] = mModels.Count;
			mModels.Add(new .(mModels.Count, name, def, itineraries));
		}
		let noModel = mRecords.GetDef("NoSchedModel");
		Add(noModel, "NoSchedModel", noModel, mRecords.GetDef("NoItineraries"));
		for (let processor in processors)
		{
			let key = GetModelKey(processor);
			if (mModelIndices.ContainsKey(key))
				continue;
			if (key.IsSubClassOf("SchedMachineModel"))
				Add(key, key.Name, key, key.GetDef("Itineraries"));
			else // Itineraries without a machine model.
				Add(key, scope $"{key.Name}Model", processor.GetDef("SchedModel"), key);
		}
	}

	void CollectRegisterFiles()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("RegisterFile"))
		{
			let file = new CodeGenRegisterFile();
			GetModel(def.GetDef("SchedModel")).mRegisterFiles.Add(file);
			file.mDef = def;
			file.mMaxMovesEliminatedPerCycle = def.GetInt("MaxMovesEliminatedPerCycle");
			file.mAllowsOnlyZeroMoveElimination = def.GetBit("AllowZeroMoveEliminationOnly");
			file.mPhysicalRegisterCount = def.GetInt("NumPhysRegs");
			if (file.mPhysicalRegisterCount == 0)
				Diag.Fatal(def.mLocs, "Invalid RegisterFile with zero physical registers");
			let costs = def.GetListOfInts("RegCosts", .. scope .());
			let eliminations = def.GetList("AllowMoveElimination").Elements;
			for (let cls in def.GetListOfDefs("RegClasses", .. scope .()))
			{
				let i = @cls.Index;
				file.mCosts.Add((cls, (i < costs.Count) ? costs[i] : 1, (i < eliminations.Length) && ((BitInit)eliminations[i]).mValue));
			}
		}
	}

	/// Sets a field of a model that can be defined only once.
	void SetOnce(ref Record field, Record def, StringView kind)
	{
		if (field != null)
		{
			Diag.Error(def.mLocs, scope $"Expected a single {kind} definition");
			Diag.Note(field.mLocs, scope $"Previous definition of {kind} was here");
		}
		field = def;
	}

	void CollectRetireControlUnits()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("RetireControlUnit"))
			SetOnce(ref GetModel(def.GetDef("SchedModel")).mRetireControlUnit, def, "RetireControlUnit");
	}

	void CollectQueues()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("MemoryQueue"))
		{
			let model = GetModel(def.GetDef("SchedModel"));
			if (def.IsSubClassOf("LoadQueue"))
				SetOnce(ref model.mLoadQueue, def, "LoadQueue");
			if (def.IsSubClassOf("StoreQueue"))
				SetOnce(ref model.mStoreQueue, def, "StoreQueue");
		}
	}

	// Reads and writes

	public CodeGenSchedRW GetRW(int index, bool isRead) => (isRead ? mReads : mWrites)[index];
	public CodeGenSchedRW GetRW(Record def) => mRWOfDef[def];

	/// The number of a read or write, or zero if nothing uses it.
	public int GetRWIndex(Record def)
	{
		mRWOfDef.TryGetValue(def, let rw);
		return rw?.mIndex ?? 0;
	}

	/// Adds the numbers of the reads or writes in a list of definitions.
	public void FindRWs(Record def, StringView field, bool isRead, List<int> result)
	{
		for (let rw in def.GetListOfDefs(field, .. scope .()))
		{
			if (rw.IsSubClassOf("SchedWrite") != isRead)
				result.Add(GetRWIndex(rw));
		}
	}

	public void FindRWs(Record def, StringView field, List<int> writes, List<int> reads)
	{
		FindRWs(def, field, false, writes);
		FindRWs(def, field, true, reads);
	}

	void CollectRWs()
	{
		// All that instructions, itineraries and aliases lead to.
		let writes = scope List<Record>(), reads = scope List<Record>();
		let seen = scope HashSet<Record>();
		void Visit(Record def, List<Record> result)
		{
			if (!seen.Add(def))
				return;
			result.Add(def);
			if (def.IsSubClassOf("WriteSequence"))
			{
				for (let part in def.GetListOfDefs("Writes", .. scope .()))
					Visit(part, result);
			}
			else if (def.IsSubClassOf("SchedVariant"))
			{
				for (let variant in def.GetListOfDefs("Variants", .. scope .()))
				{
					for (let selected in variant.GetListOfDefs("Selected", .. scope .()))
						Visit(selected, result);
				}
			}
		}
		void VisitList(Record def, StringView field)
		{
			for (let rw in def.GetListOfDefs(field, .. scope .()))
				Visit(rw, rw.IsSubClassOf("SchedWrite") ? writes : reads);
		}
		for (let instruction in mTarget.Instructions)
		{
			if (!instruction.mDef.IsUnset("SchedRW"))
				VisitList(instruction.mDef, "SchedRW");
		}
		for (let def in mRecords.GetAllDerivedDefinitions("InstRW"))
			VisitList(def, "OperandReadWrites");
		for (let def in mRecords.GetAllDerivedDefinitions("ItinRW"))
			VisitList(def, "OperandReadWrites");
		let aliases = mRecords.GetAllDerivedDefinitions("SchedAlias");
		for (let alias in aliases)
		{
			let replacement = alias.GetDef("AliasRW");
			let kind = alias.GetDef("MatchRW").IsSubClassOf("SchedWrite") ? "SchedWrite" : "SchedRead";
			if (!replacement.IsSubClassOf(kind))
				Diag.Fatal(alias.mLocs, scope $"{kind} Alias must be {kind}");
			Visit(replacement, (kind == "SchedWrite") ? writes : reads);
		}

		void AddAll(List<Record> defs, List<CodeGenSchedRW> result)
		{
			defs.Sort(scope (a, b) => Record.CompareNumeric(a.Name, b.Name));
			result.Add(new .(0, null));
			for (let def in defs)
			{
				let rw = new CodeGenSchedRW(result.Count, def);
				result.Add(rw);
				mRWOfDef.Add(def, rw);
			}
		}
		AddAll(writes, mWrites);
		AddAll(reads, mReads);
		for (let write in mWrites)
		{
			if (write.mIsSequence)
				FindRWs(write.mDef, "Writes", false, write.mSequence);
		}
		for (let alias in aliases)
		{
			GetRW(alias.GetDef("AliasRW")).mIsAlias = true;
			let match = alias.GetDef("MatchRW");
			if (!mRWOfDef.TryGetValue(match, let rw))
				continue; // Nothing uses it, so nothing is replaced.
			if (rw.mIsAlias)
				Diag.Fatal(alias.mLocs, "Cannot Alias an Alias");
			rw.mAliases.Add(alias);
		}
	}

	/// Appends a write or the parts of a sequence of writes.
	public void ExpandSequence(int index, bool isRead, List<int> result)
	{
		let rw = GetRW(index, isRead);
		if (!rw.mIsSequence)
		{
			result.Add(index);
			return;
		}
		for (int i < rw.RepeatCount)
		{
			for (let part in rw.mSequence)
				ExpandSequence(part, isRead, result);
		}
	}

	/// The alias that replaces a read or write on a processor, or null. A SchedAlias names its processor itself or through its replacement.
	public CodeGenSchedRW FindAlias(CodeGenSchedRW rw, CodeGenProcModel model, bool byReplacement)
	{
		CodeGenSchedRW found = null;
		for (let alias in rw.mAliases)
		{
			let replacement = GetRW(alias.GetDef("AliasRW"));
			let aliasModel = GetModelOf(byReplacement ? replacement.mDef : alias);
			if ((aliasModel != null) && (aliasModel != model))
				continue;
			if (found != null)
				Diag.Fatal(replacement.mDef.mLocs, scope $"Multiple aliases defined for processor {model.mName} Ensure only one SchedAlias exists per RW.");
			found = replacement;
		}
		return found;
	}

	/// Does the same with the aliases for a processor.
	public void ExpandSequence(int index, bool isRead, CodeGenProcModel model, List<int> result)
	{
		let rw = GetRW(index, isRead);
		if (let alias = FindAlias(rw, model, false))
		{
			ExpandSequence(alias.mIndex, isRead, model, result);
			return;
		}
		if (!rw.mIsSequence)
		{
			result.Add(index);
			return;
		}
		for (int i < rw.RepeatCount)
		{
			for (let part in rw.mSequence)
				ExpandSequence(part, isRead, model, result);
		}
	}

	/// The number for a sequence, which is added if it is new.
	public int FindOrAddSequence(List<int> sequence, bool isRead)
	{
		if (sequence.Count == 1)
			return sequence[0];
		let all = isRead ? mReads : mWrites;
		for (let rw in all)
		{
			if (IndexSet.IsSame(rw.mSequence, sequence))
				return @rw.Index;
		}
		let rw = new CodeGenSchedRW(all.Count, null);
		rw.mIsSequence = true;
		rw.mSequence.AddRange(sequence);
		rw.mName.Append('(');
		for (let part in sequence)
			rw.mName.AppendF($"{(@part.Index == 0) ? "" : "_"}{all[part].mName}");
		rw.mName.Append(')');
		all.Add(rw);
		return rw.mIndex;
	}

	// Classes

	public int GetClassOf(CodeGenInstruction instruction)
	{
		mClassOfInstruction.TryGetValue(instruction.mDef, let index);
		return index;
	}

	/// Finds or adds the class for an itinerary, writes and reads.
	public int AddClass(Record itinerary, Span<int> writes, Span<int> reads, int processor)
	{
		int hash = (itinerary == null) ? 0 : itinerary.mId;
		for (let write in writes)
			hash = (hash &* 31) &+ write;
		hash = (hash &* 31) &- 1;
		for (let read in reads)
			hash = (hash &* 31) &+ read;
		if (mClassesOfHash.TryAdd(hash, ?, let candidates))
			*candidates = new .();
		for (let index in *candidates)
		{
			if (mClasses[index].HasKey(itinerary, writes, reads))
			{
				IndexSet.Add(mClasses[index].mProcessors, processor);
				return index;
			}
		}

		let cls = new CodeGenSchedClass();
		cls.mIndex = mClasses.Count;
		(*candidates).Add(cls.mIndex);
		mClasses.Add(cls);
		cls.mItinerary = itinerary;
		cls.mWrites.AddRange(writes);
		cls.mReads.AddRange(reads);
		cls.mProcessors.Add(processor);
		if ((itinerary != null) && (itinerary.Name != "NoItinerary"))
			cls.mName.Append(itinerary.Name);
		for (let write in writes)
			cls.mName.AppendF($"{cls.mName.IsEmpty ? "" : "_"}{mWrites[write].mName}");
		for (let read in reads)
			cls.mName.AppendF($"_{mReads[read].mName}");
		return cls.mIndex;
	}

	void CollectClasses()
	{
		AddClass(mRecords.GetDef("NoItinerary"), .(), .(), 0);
		mClasses[0].mName.Set("NoInstrModel");
		let writes = scope List<int>(), reads = scope List<int>();
		for (let instruction in mTarget.Instructions)
		{
			writes.Clear();
			reads.Clear();
			if (!instruction.mDef.IsUnset("SchedRW"))
				FindRWs(instruction.mDef, "SchedRW", writes, reads);
			mClassOfInstruction[instruction.mDef] = AddClass(instruction.mDef.GetDef("Itinerary"), writes, reads, 0);
		}
		for (let def in mRecords.GetAllDerivedDefinitions("InstRW"))
			AddInstRWClasses(def);
		mInstructionClassCount = mClasses.Count;
	}

	/// Splits classes so that an InstRW record is for all instructions of a class or for none.
	void AddInstRWClasses(Record instRW)
	{
		let instructions = mSets.Expand(instRW);
		if (instructions.IsEmpty)
			Diag.Fatal(instRW.mLocs, "No matching instruction opcodes");
		let ofClass = scope Dictionary<int, List<Record>>();
		let order = scope List<int>();
		defer
		{
			for (let list in ofClass.Values)
				delete list;
		}
		for (let instruction in instructions)
		{
			if (!mClassOfInstruction.TryGetValue(instruction, let cls))
				Diag.Fatal(instruction.mLocs, "No sched class for instruction.");
			if (ofClass.TryAdd(cls, ?, let list))
			{
				*list = new .();
				order.Add(cls);
			}
			(*list).Add(instruction);
		}

		let model = instRW.GetDef("SchedModel");
		for (let oldIndex in order)
		{
			let defs = ofClass[oldIndex];
			let old = mClasses[oldIndex];
			void CheckOverlap(bool isFatal)
			{
				if (!isFatal)
					return;
				for (let other in old.mInstRWs)
				{
					if (other.GetDef("SchedModel") != model)
						continue;
					Diag.Error(instRW.mLocs, scope $"Overlapping InstRW definition for \"{defs[0].Name}\" also matches previous \"{other.GetValueInit("Instrs")}\".");
					Diag.FatalNote(other.mLocs, "Previous match was here.");
				}
			}
			if ((oldIndex != 0) && !old.mInstRWs.IsEmpty)
			{
				// Keep the class if the record is for all that is left in it.
				int count = 0;
				for (let instruction in mSets.Expand(old.mInstRWs[0]))
					count += (mClassOfInstruction[instruction] == oldIndex) ? 1 : 0;
				if (count == defs.Count)
				{
					CheckOverlap(model.GetBit("FullInstRWOverlapCheck"));
					old.mInstRWs.Add(instRW);
					continue;
				}
			}
			let cls = new CodeGenSchedClass();
			cls.mIndex = mClasses.Count;
			mClasses.Add(cls);
			for (let def in defs)
				cls.mName.AppendF($"{(@def.Index == 0) ? "" : "_"}{def.Name}");
			// Processors without such a record go on with what the instructions had before.
			cls.mItinerary = old.mItinerary;
			cls.mWrites.AddRange(old.mWrites);
			cls.mReads.AddRange(old.mReads);
			cls.mProcessors.Add(0);
			if (oldIndex != 0)
			{
				CheckOverlap(true);
				cls.mInstRWs.AddRange(old.mInstRWs);
			}
			for (let def in defs)
				mClassOfInstruction[def] = cls.mIndex;
			cls.mInstRWs.Add(instRW);
		}
	}

	// Itineraries

	public bool HasItineraries
	{
		get
		{
			for (let model in mModels)
			{
				if (model.HasItineraries)
					return true;
			}
			return false;
		}
	}

	void CollectItineraries()
	{
		for (let model in mModels)
		{
			if (!model.HasItineraries)
				continue;
			let dataOfItinerary = scope Dictionary<Record, Record>();
			for (let data in model.mItineraries.GetListOfDefs("IID", .. scope .()))
				dataOfItinerary[data.GetDef("TheClass")] = data;
			for (let cls in mClasses)
			{
				dataOfItinerary.TryGetValue(cls.mItinerary, let data);
				model.mItineraryOfClass.Add(data);
			}
		}
	}

	void CollectItinRWs()
	{
		for (let def in mRecords.GetAllDerivedDefinitions("ItinRW"))
		{
			if (def.IsUnset("SchedModel"))
				Diag.Fatal(def.mLocs, "SchedModel is undefined");
			let model = def.GetDef("SchedModel");
			if (!mModelIndices.TryGetValue(model, let index))
				Diag.Fatal(def.mLocs, scope $"Undefined SchedMachineModel {model.Name}");
			mModels[index].mItinRWs.Add(def);
		}
	}

	/// The ItinRW record of a processor for an itinerary, or null.
	public Record FindItinRW(CodeGenProcModel model, Record itinerary)
	{
		Record found = null;
		for (let def in model.mItinRWs)
		{
			if (!def.GetListOfDefs("MatchedItinClasses", .. scope .()).Contains(itinerary))
				continue;
			if (found != null)
				Diag.Fatal(def.mLocs, scope $"Duplicate itinerary class {itinerary.Name} in ItinResources for {model.mName}");
			found = def;
		}
		return found;
	}

	/// Adds classes for the variants of all classes.
	void InferClasses()
	{
		let writes = scope List<int>(), reads = scope List<int>();
		void FindOperands(Record def)
		{
			writes.Clear();
			reads.Clear();
			FindRWs(def, "OperandReadWrites", writes, reads);
		}
		// The list grows.
		for (int i = 0; i < mClasses.Count; i++)
		{
			let cls = mClasses[i];
			if (cls.mItinerary != null)
			{
				for (let model in mModels)
				{
					if (let def = FindItinRW(model, cls.mItinerary))
					{
						FindOperands(def);
						InferFromRWs(writes, reads, cls, .(&model.mIndex, 1));
					}
				}
			}
			for (let instRW in cls.mInstRWs)
			{
				// The class may have lost all its instructions.
				bool isUsed = false;
				for (let instruction in mSets.Expand(instRW))
				{
					if (mClassOfInstruction[instruction] == i)
					{
						isUsed = true;
						break;
					}
				}
				if (!isUsed)
					continue;
				FindOperands(instRW);
				var processor = GetModel(instRW.GetDef("SchedModel")).mIndex;
				InferFromRWs(writes, reads, cls, .(&processor, 1));
				cls.mInstRWProcessors.Add(processor);
			}
			if (!cls.mWrites.IsEmpty)
				InferFromRWs(cls.mWrites, cls.mReads, cls, cls.mProcessors);
		}
	}

	void InferFromRWs(Span<int> writes, Span<int> reads, CodeGenSchedClass from, Span<int> processors)
	{
		let variants = scope PredTransitions(this);
		if (!variants.AddSeed(writes, reads))
			return;
		let all = scope List<int>();
		if (processors[0] == 0)
		{
			for (int i = 1; i < mModels.Count; i++)
				all.Add(i);
		}
		else
			all.AddRange(processors);
		let transitions = variants.Expand(all, .. scope .());
		defer { ClearAndDeleteItems!(transitions); }
		for (let transition in transitions)
		{
			if (transition.mTerm.IsEmpty)
				continue;
			let newWrites = scope List<int>(), newReads = scope List<int>();
			void AddSequences(List<List<int>> sequences, bool isRead, List<int> result)
			{
				for (let sequence in sequences)
				{
					if (!sequence.IsEmpty)
						result.Add(FindOrAddSequence(sequence, isRead));
				}
			}
			AddSequences(transition.mWrites, false, newWrites);
			AddSequences(transition.mReads, true, newReads);
			// An InstRW record has priority.
			if (from.mInstRWProcessors.Contains(transition.mProcessor))
				continue;
			let result = new CodeGenSchedTransition();
			result.mProcessor = transition.mProcessor;
			result.mTarget = AddClass(null, newWrites, newReads, transition.mProcessor);
			for (let check in transition.mTerm)
			{
				if (result.mPredicates.IsEmpty || (result.mPredicates.Back != check.mPredicate))
					result.mPredicates.Add(check.mPredicate);
			}
			from.mTransitions.Add(result);
		}
	}

	void CheckCompleteness()
	{
		bool isComplete = true;
		for (let model in mModels)
		{
			if (!model.mDef.GetBit("CompleteModel"))
				continue;
			let hasItineraries = model.HasItineraries;
			for (let instruction in mTarget.Instructions)
			{
				let def = instruction.mDef;
				if (def.GetBit("hasNoSchedulingInfo") || model.IsUnsupported(instruction))
					continue;
				let cls = mClasses[GetClassOf(instruction)];
				if (cls.mIndex == 0)
				{
					if (def.IsUnset("SchedRW"))
					{
						Diag.Error(def.mLocs, scope $"No schedule information for instruction '{def.Name}' in SchedMachineModel '{model.mDef.Name}'");
						isComplete = false;
					}
					continue;
				}
				if (!cls.mWrites.IsEmpty || (hasItineraries && (cls.mItinerary != null) && (cls.mItinerary.Name != "NoItinerary")))
					continue;
				bool hasRecord = false;
				for (let instRW in cls.mInstRWs)
					hasRecord |= instRW.GetDef("SchedModel") == model.mDef;
				if (!hasRecord)
				{
					Diag.Error(def.mLocs, scope $"'{model.mName}' lacks information for '{def.Name}'");
					isComplete = false;
				}
			}
		}
		if (isComplete)
			return;
		Console.Error.Write("""


			Incomplete schedule models found.
			- Consider setting 'CompleteModel = 0' while developing new models.
			- Pseudo instructions can be marked with 'hasNoSchedulingInfo = 1'.
			- Instructions should usually have Sched<[...]> as a superclass, you may temporarily use an empty list.
			- Instructions related to unsupported features can be excluded with list<Predicate> UnsupportedFeatures = [HasA,..,HasY]; in the processor model.


			""");
		Diag.Fatal("Incomplete schedule model");
	}
}
