// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DFAPacketizerEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes automata that tell which instructions of a VLIW target fit into one packet, by the functional units they need.
class DFAPacketizerEmitter
{
	const int cMaxUnits = 64;

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	Dictionary<StringView, uint64> mBitOfUnit = new .() ~ delete _;
	/// The bits of a unit that stands for several ones and of those, by the bit of the unit.
	Dictionary<uint64, uint64> mCombos = new .() ~ delete _;
	/// The different needs of scheduling classes: the units of which one is needed, for each stage.
	List<List<uint64>> mResources = new .() ~ DeleteContainerAndItems!(_);
	/// For each scheduling class of each itinerary, the position of its needs plus one, or 0.
	List<int> mClassResources = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
	}

	uint64 GetBit(Record unit) => mBitOfUnit.TryGetValue(unit.Name, let bit) ? bit : 0;

	void ReadUnits(List<CodeGenProcModel> models)
	{
		void CheckCount(Record def, int count)
		{
			if (count > cMaxUnits)
				mRecords.mDiag.Fatal(def, scope $"'{def.Name}' has more than {cMaxUnits} functional units");
		}

		// Itineraries come in the order of their definition, which matters if they number a unit differently.
		let itineraries = scope List<Record>();
		for (let model in models)
		{
			if (!itineraries.Contains(model.mItineraries))
				itineraries.Add(model.mItineraries);
		}
		itineraries.Sort(scope (a, b) => a.mId <=> b.mId);
		for (let itinerary in itineraries)
		{
			let units = itinerary.GetListOfDefs("FU", .. scope .());
			CheckCount(itinerary, units.Count);
			for (let unit in units)
				mBitOfUnit[unit.Name] = 1UL << @unit.Index;
		}
		for (let def in mRecords.GetAllDerivedDefinitions("ComboFuncUnits"))
		{
			for (let combo in def.GetListOfDefs("CFD", .. scope .()))
			{
				let bit = GetBit(combo.GetDef("TheComboFunc"));
				var bits = bit;
				for (let unit in combo.GetListOfDefs("FuncList", .. scope .()))
					bits |= GetBit(unit);
				mCombos[bit] = bits;
			}
		}
	}

	/// The position of the needs of an itinerary plus one.
	int AddResources(Record itinerary)
	{
		let stages = new List<uint64>();
		for (let stage in itinerary.GetListOfDefs("Stages", .. scope .()))
		{
			uint64 units = 0;
			for (let unit in stage.GetListOfDefs("Units", .. scope .()))
				units |= GetBit(unit);
			if (units != 0)
				stages.Add(units);
		}
		search: for (let known in mResources)
		{
			if (known.Count != stages.Count)
				continue;
			for (int i < known.Count)
			{
				if (known[i] != stages[i])
					continue search;
			}
			delete stages;
			return @known.Index + 1;
		}
		mResources.Add(stages);
		return mResources.Count;
	}

	/// Appends all states that an instruction can lead to.
	void Apply(List<uint64> stages, uint64 state, List<uint64> result)
	{
		result.Add(state);
		int first = 0;
		for (let stage in stages)
		{
			let end = result.Count;
			for (int i = first; i < end; i++)
			{
				let old = result[i];
				for (int unit < cMaxUnits)
				{
					let bit = 1UL << unit;
					if ((stage & bit) == 0)
						continue;
					mCombos.TryGetValue(bit, let combo);
					if ((old & combo) != 0)
						continue;
					let next = old | bit | combo;
					if (next != old)
						result.Add(next);
				}
			}
			first = end;
		}
		result.RemoveRange(0, first);
	}

	void EmitAutomaton(String os, StringView name)
	{
		let emitter = scope DFAEmitter();
		let states = scope List<uint64>();
		let seen = scope HashSet<uint64>();
		let nextStates = scope List<uint64>();
		states.Add(0);
		seen.Add(0);
		for (int i < states.Count)
		{
			let state = states[i];
			search: for (let stages in mResources)
			{
				for (let units in stages)
				{
					if ((state | units) == state)
						continue search;
				}
				nextStates.Clear();
				Apply(stages, state, nextStates);
				for (let next in nextStates)
				{
					if (seen.Add(next))
						states.Add(next);
					emitter.AddTransition(state, next, (.)(@stages.Index + 1));
				}
			}
		}
		emitter.Emit(os, name);
	}

	void EmitItineraries(String os, StringView packetizer, List<CodeGenProcModel> models)
	{
		let name = scope $"{mTarget.Name}{packetizer}";
		os.Append("} // end namespace llvm\n\nnamespace {\n");
		ReadUnits(models);
		let starts = scope List<int>();
		for (let model in models)
		{
			starts.Add(mClassResources.Count);
			for (let itinerary in model.mItineraryOfClass)
				mClassResources.Add((itinerary == null) ? 0 : AddResources(itinerary));
		}

		os.AppendF($"constexpr unsigned {name}ResourceIndices[] = {{");
		for (let resources in mClassResources)
		{
			if (@resources.Index % 32 == 0)
				os.Append("\n  ");
			os.AppendF($"{resources}, ");
		}
		os.AppendF($"\n}};\n\nconstexpr unsigned {name}ProcResourceIndexStart[] = {{\n  0, // NoSchedModel\n");
		for (let model in models)
			os.AppendF($"  {starts[@model.Index]}, // {model.mName}\n");
		os.AppendF($"  {mClassResources.Count}\n}};\n\n");

		os.AppendF($"int {name}GetResourceIndex(unsigned ProcID) {{ \n  static const unsigned {name}ProcIdToProcResourceIdxTable[][2] = {{\n");
		for (let model in models)
			os.AppendF($"    {{ {model.mIndex},  {@model.Index + 1} }}, // {model.mName}\n");
		os.AppendF($"  }};\n  auto It = llvm::lower_bound({name}ProcIdToProcResourceIdxTable, ProcID,\n");
		os.Append("""
			      [](const unsigned LHS[], unsigned Val) { return LHS[0] < Val; });
			  assert(*It[0] == ProcID);
			  return (*It)[1];
			}


			""");
		EmitAutomaton(os, name);
		os.AppendF($"}} // end anonymous namespace\n\nnamespace llvm {{\nDFAPacketizer *{mTarget.Name}GenSubtargetInfo::create{packetizer}DFAPacketizer");
		os.Append("(const InstrItineraryData *IID) const {\n");
		os.AppendF($"  static Automaton<uint64_t> A(ArrayRef<{name}Transition>({name}Transitions), {name}TransitionInfo);\n");
		os.AppendF($"  unsigned Index = {name}GetResourceIndex(IID->SchedModel.ProcID);\n");
		os.AppendF($"  unsigned ProcResIdxStart = {name}ProcResourceIndexStart[Index];\n");
		os.AppendF($"  unsigned ProcResIdxNum = {name}ProcResourceIndexStart[Index + 1] - ProcResIdxStart;\n");
		os.AppendF($"  return new DFAPacketizer(IID, A, {{&{name}ResourceIndices[ProcResIdxStart], ProcResIdxNum}});\n\n}}\n\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Target DFA Packetizer Tables");
		os.Append("\n#include \"llvm/CodeGen/DFAPacketizer.h\"\nnamespace llvm {\n");
		let packetizers = scope List<StringView>();
		let modelsOfPacketizer = scope Dictionary<StringView, List<CodeGenProcModel>>();
		defer
		{
			for (let list in modelsOfPacketizer.Values)
				delete list;
		}
		for (let model in mTarget.SchedModels.mModels)
		{
			if (!model.HasItineraries)
				continue;
			let name = model.mItineraries.GetString("PacketizerNamespace");
			if (modelsOfPacketizer.TryAdd(name, ?, let list))
			{
				packetizers.Add(name);
				*list = new .();
			}
			(*list).Add(model);
		}
		// Upstream goes through a hash table that puts new names first.
		for (int i = packetizers.Count - 1; i >= 0; i--)
			EmitItineraries(os, packetizers[i], modelsOfPacketizer[packetizers[i]]);
		os.Append("} // end namespace llvm\n");
	}
}
