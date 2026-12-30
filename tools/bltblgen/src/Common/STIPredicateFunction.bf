// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the STIPredicateFunction parts of llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A function that tells for each processor whether an instruction has some property.
class STIPredicateFunction
{
	/// The condition for an opcode on some processors.
	public class PredicateInfo
	{
		/// The indices of the processor models in ascending order.
		public List<int> mProcessors = new .() ~ delete _;
		public uint64 mOperandMask;
		public int mMaskBits;
		public Record mPredicate;

		public bool IsSame(PredicateInfo other)
		{
			return (mOperandMask == other.mOperandMask) && (mPredicate == other.mPredicate) && IndexSet.IsSame(mProcessors, other.mProcessors);
		}
	}

	/// Opcodes with the same conditions.
	public class OpcodeGroup
	{
		public List<Record> mOpcodes = new .() ~ delete _;
		public List<PredicateInfo> mPredicates ~ DeleteContainerAndItems!(_);

		public bool HasPredicates(List<PredicateInfo> predicates)
		{
			if (predicates.Count != mPredicates.Count)
				return false;
			for (int i < predicates.Count)
			{
				if (!predicates[i].IsSame(mPredicates[i]))
					return false;
			}
			return true;
		}
	}

	/// An opcode while the groups are not known yet.
	class OpcodeEntry
	{
		public Record mOpcode;
		public List<PredicateInfo> mInfos = new .() ~ DeleteContainerAndItems!(_);
		public List<int> mProcessors = new .() ~ delete _;
		public List<int> mPredicates = new .() ~ delete _;
	}

	public Record mDeclaration;
	public List<Record> mDefinitions = new .() ~ delete _;
	public List<OpcodeGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);

	public this(Record declaration)
	{
		mDeclaration = declaration;
	}

	/// Forms the groups from the definitions.
	public void Process(Dictionary<Record, int> modelIndices)
	{
		let numberOfPredicate = scope Dictionary<Record, int>();
		let entryOfOpcode = scope Dictionary<Record, OpcodeEntry>();
		let entries = scope List<OpcodeEntry>();
		defer { ClearAndDeleteItems!(entries); }
		for (let def in mDefinitions)
		{
			let processor = modelIndices[def.GetDef("SchedModel")];
			for (let cls in def.GetListOfDefs("Classes", .. scope .()))
			{
				let predicate = cls.GetDef("Predicate");
				numberOfPredicate.TryAdd(predicate, numberOfPredicate.Count);
				uint64 mask = 0;
				int maskBits = 1;
				for (let index in cls.GetListOfInts("OperandIndices", .. scope .()))
				{
					if ((index < 0) || (index > 63))
						def.mRecords.mDiag.Fatal(cls.mLocs, "Operand indices over 63 are not supported");
					mask |= (uint64)1 << index;
					maskBits = Math.Max(maskBits, (int)index + 1);
				}
				for (let opcode in cls.GetListOfDefs("Opcodes", .. scope .()))
				{
					if (!entryOfOpcode.TryGetValue(opcode, var entry))
					{
						entry = new OpcodeEntry();
						entry.mOpcode = opcode;
						entries.Add(entry);
						entryOfOpcode.Add(opcode, entry);
					}
					if (entry.mProcessors.Contains(processor))
						def.mRecords.mDiag.Fatal(cls.mLocs, scope $"Opcode {opcode.Name} used by multiple InstructionEquivalenceClass definitions.");
					IndexSet.Add(entry.mProcessors, processor);
					IndexSet.Add(entry.mPredicates, numberOfPredicate[predicate]);

					PredicateInfo info = null;
					for (let known in entry.mInfos)
					{
						if ((known.mPredicate == predicate) && (known.mOperandMask == mask))
						{
							info = known;
							break;
						}
					}
					if (info == null)
					{
						info = new .();
						info.mPredicate = predicate;
						info.mOperandMask = mask;
						info.mMaskBits = maskBits;
						entry.mInfos.Add(info);
					}
					IndexSet.Add(info.mProcessors, processor);
				}
			}
		}

		// Those with the same processors and predicates should be next to each other.
		static int Compare(List<int> a, List<int> b) => (a.Count != b.Count) ? (a.Count <=> b.Count) : (a.Back <=> b.Back);
		BeefLLVM.ADT.StableSort.Sort(entries, scope (a, b) =>
			{
				let order = Compare(a.mProcessors, b.mProcessors);
				return (order != 0) ? order : Compare(a.mPredicates, b.mPredicates);
			});
		for (let entry in entries)
		{
			if (mGroups.IsEmpty || !mGroups.Back.HasPredicates(entry.mInfos))
			{
				let group = new OpcodeGroup();
				group.mPredicates = entry.mInfos;
				entry.mInfos = null;
				mGroups.Add(group);
			}
			mGroups.Back.mOpcodes.Add(entry.mOpcode);
		}
	}
}

/// Operations on lists of indices in ascending order without duplicates.
static class IndexSet
{
	public static void Add(List<int> set, int index)
	{
		int position = set.Count;
		while ((position > 0) && (set[position - 1] > index))
			position--;
		if ((position == 0) || (set[position - 1] != index))
			set.Insert(position, index);
	}

	public static bool IsSame(Span<int> a, Span<int> b)
	{
		return (a.Length == b.Length) && (Internal.MemCmp(a.Ptr, b.Ptr, a.Length * strideof(int)) == 0);
	}
}
