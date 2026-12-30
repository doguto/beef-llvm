// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DFAEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Turns a nondeterministic automaton into a deterministic one and writes its tables.
/// The states are numbers, and the first one is 0.
class DFAEmitter
{
	/// A transition of the nondeterministic automaton.
	public struct StatePair : this(uint64 mFrom, uint64 mTo)
	{
		public static int operator<=>(Self a, Self b) => (a.mFrom != b.mFrom) ? (a.mFrom <=> b.mFrom) : (a.mTo <=> b.mTo);
	}

	struct StateAction : this(uint64 mState, uint64 mAction), IHashable
	{
		public int GetHashCode() => (int)(mState &* 0x9E3779B97F4A7C15 &+ mAction);
	}

	/// The states of the other automaton that a state stands for, in order.
	class State : IHashable
	{
		public List<uint64> mStates = new .() ~ delete _;

		public int GetHashCode()
		{
			var hash = mStates.Count;
			for (let state in mStates)
				hash = hash &* 31 &+ (int)(state ^ (state >> 32));
			return hash;
		}

		public static bool operator==(State a, State b)
		{
			if (a === b)
				return true;
			if ((a === null) || (b === null) || (a.mStates.Count != b.mStates.Count))
				return false;
			for (int i < a.mStates.Count)
			{
				if (a.mStates[i] != b.mStates[i])
					return false;
			}
			return true;
		}
	}

	class Transition
	{
		public int mFrom;
		public uint64 mAction;
		public int mTo;
		/// All transitions of the other automaton that this one stands for, in order.
		public List<StatePair> mPairs = new .() ~ delete _;
	}

	HashSet<uint64> mActions = new .() ~ delete _;
	HashSet<uint64> mNfaStates = new .() ~ delete _;
	Dictionary<StateAction, List<uint64>> mNfaTransitions = new .() ~ DeleteDictionaryAndValues!(_);
	int mNfaTransitionCount;
	/// The numbers of the states in the tables start at 1.
	List<State> mStates = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<State, int> mStateNumbers = new .() ~ delete _;
	/// By their first state and then by the action.
	List<Transition> mTransitions = new .() ~ DeleteContainerAndItems!(_);

	/// The type of actions in C++.
	protected virtual void AppendActionType(String os) => os.Append("uint64_t");
	protected virtual void AppendAction(String os, uint64 action) => action.ToString(os);

	public void AddTransition(uint64 from, uint64 to, uint64 action)
	{
		mActions.Add(action);
		mNfaStates.Add(from);
		mNfaStates.Add(to);
		if (mNfaTransitions.TryAdd(.(from, action), ?, let list))
			*list = new .();
		(*list).Add(to);
		mNfaTransitionCount++;
	}

	/// The number of a state. This takes the ownership of the state.
	int AddState(State state)
	{
		if (mStateNumbers.TryGetValue(state, let number))
		{
			delete state;
			return number;
		}
		mStates.Add(state);
		mStateNumbers[state] = mStates.Count;
		return mStates.Count;
	}

	static void SortAndUnique<T>(List<T> list) where int : operator T <=> T where T : struct
	{
		list.Sort(scope (a, b) => a <=> b);
		int count = 0;
		for (int i < list.Count)
		{
			if ((count == 0) || ((list[count - 1] <=> list[i]) != 0))
				list[count++] = list[i];
		}
		list.Count = count;
	}

	void MakeDeterministic()
	{
		let actions = scope List<uint64>(mActions.GetEnumerator());
		actions.Sort();
		let start = new State();
		start.mStates.Add(0);
		AddState(start);
		for (int i < mStates.Count)
		{
			for (let action in actions)
			{
				State next = null;
				Transition transition = null;
				for (let from in mStates[i].mStates)
				{
					if (!mNfaTransitions.TryGetValue(.(from, action), let targets))
						continue;
					if (next == null)
					{
						next = new .();
						transition = new .();
					}
					for (let to in targets)
					{
						next.mStates.Add(to);
						transition.mPairs.Add(.(from, to));
					}
				}
				if (next == null)
					continue;
				SortAndUnique(next.mStates);
				SortAndUnique(transition.mPairs);
				transition.mFrom = i + 1;
				transition.mAction = action;
				transition.mTo = AddState(next);
				mTransitions.Add(transition);
			}
		}
	}

	public void Emit(String os, StringView name)
	{
		MakeDeterministic();
		os.AppendF($"// Input NFA has {mNfaStates.Count} states with {mNfaTransitionCount} transitions.\n");
		os.AppendF($"// Generated DFA has {mStates.Count} states with {mTransitions.Count} transitions.\n\n");
		os.Append("// A zero-terminated sequence of NFA state transitions. Every DFA\n");
		os.Append("// transition implies a set of NFA transitions. These are referred\n");
		os.AppendF($"// to by index in {name}Transitions[].\n");
		let table = scope SequenceToOffsetTable<StatePair>(StatePair(0, 0));
		for (let transition in mTransitions)
			table.Add(transition.mPairs);
		table.Layout();
		os.AppendF($"const std::array<NfaStatePair, {table.mCount}> {name}TransitionInfo = {{{{\n");
		table.Emit(os, scope (os, pair) => os.AppendF($"{{{pair.mFrom}, {pair.mTo}}}"));
		os.AppendF($"}}}};\n\n// A transition in the generated {name} DFA.\nstruct {name}Transition {{\n");
		os.Append("  unsigned FromDfaState; // The transitioned-from DFA state.\n  ");
		AppendActionType(os);
		os.Append(" Action;       // The input symbol that causes this transition.\n");
		os.Append("  unsigned ToDfaState;   // The transitioned-to DFA state.\n");
		os.AppendF($"  unsigned InfoIdx;      // Start index into {name}TransitionInfo.\n}};\n\n");

		os.Append("// A table of DFA transitions, ordered by {FromDfaState, Action}.\n// The initial state is 1, not zero.\n");
		os.AppendF($"const std::array<{name}Transition, {mTransitions.Count}> {name}Transitions = {{{{\n");
		for (let transition in mTransitions)
		{
			os.AppendF($"  {{{transition.mFrom}, ");
			AppendAction(os, transition.mAction);
			os.AppendF($", {transition.mTo}, {table.Get(transition.mPairs)}}},\n");
		}
		os.Append("\n}};\n\n");
	}
}

/// Writes the automata for GenericAutomaton records.
static class AutomatonEmitter
{
	/// An automaton whose actions are tuples of the fields of transitions.
	class TupleDFAEmitter : DFAEmitter
	{
		public StringView mName;
		/// The text of the tuples. The number of an action is its position plus one.
		public List<String> mTuples = new .() ~ DeleteContainerAndItems!(_);

		protected override void AppendActionType(String os) => os.AppendF($"{mName}Action");
		protected override void AppendAction(String os, uint64 action) => os.Append(mTuples[(int)action - 1]);

		public int AddTuple(StringView text)
		{
			for (let tuple in mTuples)
			{
				if (tuple == text)
					return @tuple.Index + 1;
			}
			mTuples.Add(new .(text));
			return mTuples.Count;
		}
	}

	struct Transition : this(uint64 mNewState, int mAction);

	static void Emit(String os, Record automaton)
	{
		let records = automaton.mRecords;
		let fields = automaton.GetListOfStrings("SymbolFields", .. scope .());
		let emitter = scope TupleDFAEmitter();
		emitter.mName = automaton.Name;
		let transitions = scope List<Transition>();
		let types = scope String();
		for (let def in records.GetAllDerivedDefinitions(automaton.GetString("TransitionClass")))
		{
			let bits = def.GetBits("NewState");
			if (((BitsRecTy)bits.mType).mSize > 64)
				records.mDiag.Fatal(def, scope $"the state of '{def.Name}' cannot be represented in 64 bits");
			let tuple = scope String();
			types.Clear();
			for (let field in fields)
			{
				if (@field.Index > 0)
				{
					tuple.Append(", ");
					types.Append(", ");
				}
				let value = def.GetValue(field);
				if (value == null)
					records.mDiag.Fatal(def, scope $"'{def.Name}' has no field '{field}'");
				let type = scope String();
				switch (value.mType.mKind)
				{
				case .Record:
					tuple.Append(def.GetDef(field).Name);
					value.mType.ToString(type);
				case .Int:
					((uint32)def.GetInt(field)).ToString(tuple);
					type.Append("unsigned");
				case .String:
					tuple.AppendF($"\"{def.GetString(field)}\"");
					type.Append("std::string");
				default:
					records.mDiag.Fatal(def, scope $"the type of the symbol '{field}' in '{def.Name}' is not supported");
				}
				let typeField = scope $"TypeOf_{field}";
				if ((automaton.GetValue(typeField) != null) && !automaton.GetString(typeField).IsEmpty)
					type.Set(automaton.GetString(typeField));
				types.Append(type);
			}
			if (fields.Count > 1)
			{
				tuple.Insert(0, "{");
				tuple.Append('}');
			}
			transitions.Add(.(bits.KnownBits, emitter.AddTuple(tuple)));
		}
		if (transitions.IsEmpty)
			records.mDiag.Fatal(automaton, scope $"the automaton '{automaton.Name}' has no transitions");

		let states = scope List<uint64>();
		let seen = scope HashSet<uint64>();
		states.Add(0);
		seen.Add(0);
		for (int i < states.Count)
		{
			let state = states[i];
			for (let transition in transitions)
			{
				if ((state & transition.mNewState) != 0)
					continue;
				let newState = state | transition.mNewState;
				if (seen.Add(newState))
					states.Add(newState);
				emitter.AddTransition(state, newState, (.)transition.mAction);
			}
		}

		os.AppendF($"// The type of an action in the {automaton.Name} automaton.\nusing {automaton.Name}Action = ");
		os.AppendF((fields.Count == 1) ? "{};\n\n" : "std::tuple<{}>;\n\n", types);
		emitter.Emit(os, automaton.Name);
	}

	public static void Emit(RecordKeeper records, String os)
	{
		for (let automaton in records.GetAllDerivedDefinitions("GenericAutomaton"))
		{
			os.AppendF($"#ifdef GET_{automaton.Name}_DECL\n");
			Emit(os, automaton);
			os.AppendF($"#endif  // GET_{automaton.Name}_DECL\n");
		}
	}
}
