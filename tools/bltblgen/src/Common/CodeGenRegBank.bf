// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenRegBank in llvm/utils/TableGen/Common/CodeGenRegisters.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The registers of a target and how they relate to each other.
class CodeGenRegBank
{
	public RecordKeeper mRecords;
	public CodeGenHwModes mModes;
	public ValueTypes mValueTypes;
	public SetTheory mSets ~ delete _;
	/// Owns everything below.
	public BumpAllocator mAlloc = new .() ~ delete _;

	/// The indices of the sources, then the inferred ones.
	public List<CodeGenSubRegIndex> mSubRegIndices = new .() ~ delete _;
	Dictionary<Record, CodeGenSubRegIndex> mIndexOfDef = new .() ~ delete _;
	/// The indices ordered so that one comes before those it leads to.
	List<CodeGenSubRegIndex> mSubRegIndicesRPOT = new .() ~ delete _;

	public List<CodeGenRegister> mRegisters = new .() ~ delete _;
	Dictionary<Record, CodeGenRegister> mRegOfDef = new .() ~ delete _;
	public Dictionary<StringView, CodeGenRegister> mRegistersByName = new .() ~ delete _;
	/// The number of each structure of sub-registers.
	Dictionary<String, int> mTopoSigs = new .() ~ DeleteDictionaryAndKeys!(_);

	/// The units of the registers, then those added to balance weights.
	public List<RegUnit> mRegUnits = new .() ~ delete _;
	public int mNativeRegUnitCount;

	public List<CodeGenRegisterClass> mRegClasses = new .() ~ delete _;
	Dictionary<Record, CodeGenRegisterClass> mClassOfDef = new .() ~ delete _;
	/// Classes by the hash of their members.
	Dictionary<int, CodeGenRegisterClass> mClassOfMembers = new .() ~ delete _;
	public List<CodeGenRegisterCategory> mRegCategories = new .() ~ delete _;

	/// The lanes that cover the registers they are in.
	public uint64 mCoveringLanes;

	public this(RecordKeeper records, CodeGenHwModes modes, ValueTypes types)
	{
		mRecords = records;
		mModes = modes;
		mValueTypes = types;
		mSets = new .(records);
		mSets.AddFieldExpander("RegisterClass", "MemberList");
		mSets.AddFieldExpander("CalleeSavedRegs", "SaveList");
		let tupleNames = new:mAlloc HashSet<StringView>();
		mSets.AddExpander("RegisterTuples", new (sets, def, result) => ExpandTuples(sets, def, result, tupleNames));

		for (let def in records.GetAllDerivedDefinitions("SubRegIndex"))
			GetSubRegIndex(def);
		for (int i = 0; i < mSubRegIndices.Count; i++)
			mSubRegIndices[i].UpdateComponents(this);

		ReadRegisters();
		for (int i = 0; i < mRegisters.Count; i++)
			mRegisters[i].BuildObjectGraph(this);
		for (let reg in mRegisters)
			mRegistersByName.TryAdd(reg.mDef.GetString("AsmName"), reg);
		for (let reg in mRegisters)
			reg.ComputeSubRegs(this);
		for (let index in mSubRegIndices)
		{
			index.ComputeConcatTransitiveClosure();
			if (!index.mConcatenationOf.IsEmpty)
				mConcatIndices.TryAdd(ConcatKey(index.mConcatenationOf, .. new .()), index);
		}
		for (let reg in mRegisters)
		{
			if (reg.mCoveredBySubRegs)
				reg.ComputeSecondarySubRegs(this);
		}
		for (let reg in mRegisters)
			reg.ComputeSuperRegs(this);
		for (let reg in mRegisters)
		{
			if (reg.mIsArtificial)
				continue;
			for (let (index, subReg) in reg.mSubRegs)
			{
				if (!subReg.mIsArtificial)
					index.mIsArtificial = false;
			}
		}
		ComputeSubRegIndicesRPOT();
		mNativeRegUnitCount = mRegUnits.Count;

		let classes = records.GetAllDerivedDefinitions("RegisterClass");
		if (classes.IsEmpty)
			records.mDiag.Fatal("No 'RegisterClass' subclasses defined!");
		for (let def in classes)
		{
			let cls = new:mAlloc CodeGenRegisterClass(this, def);
			mRegClasses.Add(cls);
			if (!cls.mIsArtificial)
				AddToMaps(cls);
		}
		ComputeInferredRegisterClasses();
		StableSort.Sort(mRegClasses, scope => CodeGenRegisterClass.Compare);
		for (let cls in mRegClasses)
			cls.mEnumValue = @cls.Index;
		CodeGenRegisterClass.ComputeSubClasses(this);
		for (let def in records.GetAllDerivedDefinitions("RegisterCategory"))
			mRegCategories.Add(new:mAlloc .(this, def));
	}

	/// Numbers the registers and those made from tuples.
	void ReadRegisters()
	{
		let regs = scope List<Record>();
		void Add(List<Record> list)
		{
			list.Sort(scope => Record.CompareRegisters);
			for (let def in list)
				GetReg(def);
		}
		regs.AddRange(mRecords.GetAllDerivedDefinitions("Register"));
		// X86 orders tuples and other registers together by their PositionOrder.
		let isX86 = !regs.IsEmpty && regs[0].IsSubClassOf("X86Reg");
		if (!isX86)
			Add(regs);
		for (let def in mRecords.GetAllDerivedDefinitions("RegisterTuples"))
		{
			let expansion = mSets.Expand(def);
			if (isX86)
			{
				regs.AddRange(expansion);
				continue;
			}
			let tuples = scope List<Record>();
			tuples.AddRange(expansion);
			Add(tuples);
		}
		if (isX86)
			Add(regs);
	}

	/// Makes the registers of a RegisterTuples definition, which zips lists of sub-registers.
	void ExpandTuples(SetTheory sets, Record def, RecSet result, HashSet<StringView> tupleNames)
	{
		let diag = mRecords.mDiag;
		let subRegs = def.GetList("SubRegs");
		let size = def.GetList("SubRegIndices").Count;
		if (size != subRegs.Count)
			diag.Fatal(def, "SubRegIndices and SubRegs size mismatch");
		if (size < 2)
			diag.Fatal(def, "Tuples must have at least 2 sub-registers");
		let lists = scope List<RecSet>();
		defer { ClearAndDeleteItems!(lists); }
		int length = int.MaxValue;
		for (let element in subRegs.Elements)
		{
			let list = new RecSet();
			lists.Add(list);
			sets.Evaluate(element, list, def.mLocs);
			length = Math.Min(length, list.Count);
		}
		if (length == 0)
			return;

		let registerClass = mRecords.GetClass("Register");
		let registerTy = mRecords.GetRecordTy(registerClass);
		let asmNames = def.GetListOfStrings("RegAsmNames", .. scope .());
		for (int n < length)
		{
			let name = scope String();
			let tuple = scope List<Init>();
			for (let list in lists)
			{
				if (@list.Index > 0)
					name.Append('_');
				name.Append(list.mItems[n].Name);
				tuple.Add(list.mItems[n].GetDefInit());
			}
			let first = lists[0].mItems[n];
			let costs = first.GetList("CostPerUse");
			if (!asmNames.IsEmpty && (asmNames.Count <= n))
				diag.Fatal(def, scope $"Register tuple definition missing name for '{name}'.");
			let asmName = mRecords.GetString(asmNames.IsEmpty ? "" : asmNames[n]);

			// The record is not added to the definitions; only CodeGenRegister uses it.
			let reg = mRecords.NewRecord(mRecords.GetString(name), def.mLocs, .Def);
			result.Add(reg);
			if (!tupleNames.Add(reg.Name))
				diag.Fatal(def, scope $"Register tuple redefines register '{name}'.");
			reg.mSuperClasses.AddRange(first.mSuperClasses);
			for (var value in first.mValues)
			{
				if (reg.GetValue(value.mName) != null)
					continue;
				switch (value.Name)
				{
				case "SubRegs": value.SetValue(ListInit.Get(tuple, registerTy));
				case "AsmName": value.SetValue(asmName);
				case "CostPerUse": value.SetValue(costs);
				case "CoveredBySubRegs": value.SetValue(mRecords.GetBit(true));
				case "SubRegIndices": value = *def.GetValue("SubRegIndices");
				case "DwarfNumbers", "DwarfAlias", "Aliases":
					// These do not carry over from the first register.
					let original = registerClass.GetValue(value.mName);
					if (original == null)
						continue;
					value = *original;
				}
				reg.mValues.Add(value);
			}
		}
	}

	CodeGenSubRegIndex CreateSubRegIndex(StringView name, StringView nameSpace)
	{
		let index = new:mAlloc CodeGenSubRegIndex(name, nameSpace, mSubRegIndices.Count + 1);
		mSubRegIndices.Add(index);
		return index;
	}

	/// The index for a record, made on the first use.
	public CodeGenSubRegIndex GetSubRegIndex(Record def)
	{
		if (mIndexOfDef.TryGetValue(def, let known))
			return known;
		let index = new:mAlloc CodeGenSubRegIndex(def, mSubRegIndices.Count + 1, mModes);
		mSubRegIndices.Add(index);
		mIndexOfDef.Add(def, index);
		return index;
	}

	/// The register for a record, made on the first use.
	public CodeGenRegister GetReg(Record def)
	{
		if (mRegOfDef.TryGetValue(def, let known))
			return known;
		let reg = new:mAlloc CodeGenRegister(def, mRegisters.Count + 1);
		mRegisters.Add(reg);
		mRegOfDef.Add(def, reg);
		return reg;
	}

	public int GetTopoSig(List<int32> signature)
	{
		let key = scope String();
		key.Append(StringView((char8*)signature.Ptr, signature.Count * sizeof(int32)));
		if (mTopoSigs.TryGetValue(key, let known))
			return known;
		mTopoSigs.Add(new .(key), mTopoSigs.Count);
		return mTopoSigs.Count - 1;
	}

	/// Makes a unit with one or two registers that contain it and are in no other such register.
	public int NewRegUnit(CodeGenRegister root, CodeGenRegister otherRoot = null)
	{
		let unit = new:mAlloc RegUnit();
		unit.mRoot = root;
		unit.mOtherRoot = otherRoot;
		unit.mIsArtificial = root.mIsArtificial || ((otherRoot != null) && otherRoot.mIsArtificial);
		mRegUnits.Add(unit);
		return mRegUnits.Count - 1;
	}

	void AddToMaps(CodeGenRegisterClass cls)
	{
		if (cls.mDef != null)
			mClassOfDef.TryAdd(cls.mDef, cls);
		if (FindClass(cls.mMemberBits, cls.mSizes) != null)
			return;
		if (mClassOfMembers.TryAdd(cls.mMemberBits.BitsHash, ?, let place))
			*place = null;
		cls.mNextWithHash = *place;
		*place = cls;
	}

	CodeGenRegisterClass FindClass(BitVector members, RegSizeInfoByHwMode sizes)
	{
		mClassOfMembers.TryGetValue(members.BitsHash, var cls);
		while ((cls != null) && !(cls.mMemberBits.HasSameBits(members) && (cls.mSizes.CompareTo(sizes) == 0)))
			cls = cls.mNextWithHash;
		return cls;
	}

	/// The class with some members of another class. It is made if there is none.
	CodeGenRegisterClass GetOrCreateSubClass(CodeGenRegisterClass cls, BitVector members, StringView name, out bool isNew)
	{
		isNew = false;
		if (let known = FindClass(members, cls.mSizes))
			return known;
		isNew = true;
		let created = new:mAlloc CodeGenRegisterClass(this, name, members, cls.mSizes);
		mRegClasses.Add(created);
		AddToMaps(created);
		return created;
	}

	public CodeGenRegisterClass GetRegClass(Record def, Span<SMLoc> locs = default)
	{
		if (mClassOfDef.TryGetValue(def, let cls))
			return cls;
		let place = locs.IsEmpty ? def.mLocs : locs;
		if (def.IsSubClassOf("RegClassByHwMode"))
			mRecords.mDiag.Error(place, scope $"cannot resolve HwMode for {def.Name}");
		else
			mRecords.mDiag.Error(place, scope $"{def.Name} is not a known RegisterClass!");
		mRecords.mDiag.FatalNote(def.mLocs, scope $"{def.Name} defined here");
	}

	/// The index that one followed by another makes. It is made if there is none.
	public CodeGenSubRegIndex GetCompositeSubRegIndex(CodeGenSubRegIndex a, CodeGenSubRegIndex b)
	{
		if (let known = a.Compose(b))
			return known;
		let composite = CreateSubRegIndex(scope $"{a.mName}_then_{b.mName}", a.mNamespace);
		a.AddComposite(b, composite, mModes);
		return composite;
	}

	/// Indices by the indices they concatenate.
	Dictionary<String, CodeGenSubRegIndex> mConcatIndices = new .() ~ DeleteDictionaryAndKeys!(_);

	static void ConcatKey(List<CodeGenSubRegIndex> parts, String key)
	{
		for (let part in parts)
			key.AppendF($"{part.mEnumValue} ");
	}

	/// The index for adjacent parts. It is made if there is none.
	public CodeGenSubRegIndex GetConcatSubRegIndex(List<CodeGenSubRegIndex> parts)
	{
		let key = ConcatKey(parts, .. scope .());
		if (mConcatIndices.TryGetValue(key, let known))
			return known;
		let name = scope String();
		for (let part in parts)
			name.AppendF($"{(@part.Index > 0) ? "_" : ""}{part.mName}");
		let index = CreateSubRegIndex(name, parts[0].mNamespace);
		index.mConcatenationOf.AddRange(parts);
		mConcatIndices.Add(new .(key), index);

		for (int mode < mModes.Count)
		{
			let first = parts[0].mRange[mode];
			int size = first.mSize;
			bool isContinuous = true;
			var last = first;
			for (let part in parts)
			{
				if (@part.Index == 0)
					continue;
				let range = part.mRange[mode];
				if ((size == SubRegRange.cUnknown) || (range.mSize == SubRegRange.cUnknown))
					size = SubRegRange.cUnknown;
				else
					size += range.mSize;
				if ((last.mSize == SubRegRange.cUnknown) || (range.mOffset != (int)last.mOffset + last.mSize))
					isContinuous = false;
				last = range;
			}
			*index.mRange.GetPlace(mode) = .((.)size, isContinuous ? first.mOffset : SubRegRange.cUnknown);
		}
		return index;
	}

	/// Orders the indices by a depth-first search through their compositions.
	void ComputeSubRegIndicesRPOT()
	{
		let visited = scope HashSet<CodeGenSubRegIndex>();
		void Visit(CodeGenSubRegIndex index)
		{
			if (!visited.Add(index))
				return;
			// Going backwards gives a more natural order in the end.
			for (let item in index.mComposed.mItems.Reversed)
				Visit(item.value);
			mSubRegIndicesRPOT.Add(index);
		}
		for (let index in mSubRegIndices.Reversed)
			Visit(index);
		for (int i = 0, int j = mSubRegIndicesRPOT.Count - 1; i < j; i++, j--)
			Swap!(mSubRegIndicesRPOT[i], mSubRegIndicesRPOT[j]);
	}

	// Inference of register classes. The numbers of the classes, and with them the sub-classes, are not known yet.

	/// Makes the intersections of a class with the others that exist now.
	void InferCommonSubClass(CodeGenRegisterClass cls)
	{
		let common = scope BitVector();
		let count = mRegClasses.Count;
		for (int i < count)
		{
			var a = cls, b = mRegClasses[i];
			if ((a == b) || !a.mMemberBits.Intersects(b.mMemberBits))
				continue;
			common.Set(a.mMemberBits);
			common.Intersect(b.mMemberBits);
			if (b.mSizes.HasStricterSpillThan(a.mSizes))
				Swap!(a, b);
			if (FindClass(common, a.mSizes) == null)
				GetOrCreateSubClass(a, common, scope $"{a.mName}_and_{b.mName}", ?);
		}
	}

	/// For each index, finds or makes the class of the registers in a class that have it.
	void InferSubClassWithSubReg(CodeGenRegisterClass cls)
	{
		let sets = scope Dictionary<CodeGenSubRegIndex, List<CodeGenRegister>>();
		defer
		{
			for (let list in sets.Values)
				delete list;
		}
		for (let reg in cls.mMembers)
		{
			if (reg.mIsArtificial)
				continue;
			for (let item in reg.mSubRegs)
			{
				if (sets.TryAdd(item.key, ?, let list))
					*list = new .();
				(*list).Add(reg);
			}
		}
		for (let index in mSubRegIndices)
		{
			if (!sets.TryGetValue(index, let regs))
				continue;
			if (regs.Count == cls.mMembers.Count)
			{
				cls.mSubClassWithSubReg[index] = cls;
				continue;
			}
			if (index.mIsArtificial)
				continue;
			let members = scope BitVector();
			for (let reg in regs)
				members.Add(reg.mEnumValue - 1);
			cls.mSubClassWithSubReg[index] = GetOrCreateSubClass(cls, members, scope $"{cls.mName}_with_{index.mName}", ?);
		}
	}

	/// For each index and each class from a position on, finds or makes the class of the registers whose sub-register is in that class.
	void InferMatchingSuperRegClass(CodeGenRegisterClass cls, int firstSubRegClass)
	{
		let implied = scope HashSet<CodeGenSubRegIndex>();
		let subRegs = scope List<CodeGenRegister>();
		let topoSigs = scope BitVector();
		let members = scope BitVector();
		// The larger indices are first. Often the smaller ones follow from them.
		for (let index in mSubRegIndicesRPOT)
		{
			if ((cls.GetSubClassWithSubReg(index) != cls) || implied.Contains(index))
				continue;
			subRegs.Clear();
			topoSigs.Clear();
			for (let reg in cls.mMembers)
			{
				reg.mSubRegs.TryGet(index, let subReg);
				subRegs.Add(subReg);
				topoSigs.Add(subReg.mTopoSig);
			}
			// The classes made in this loop would be of no use.
			let count = mRegClasses.Count;
			for (int i = firstSubRegClass; i < count; i++)
			{
				let subRegClass = mRegClasses[i];
				if (subRegClass.mIsArtificial || !topoSigs.Intersects(subRegClass.mTopoSigsWithSuperRegs))
					continue;
				members.Clear();
				int memberCount = 0;
				for (int j < subRegs.Count)
				{
					if (subRegClass.Contains(subRegs[j]))
					{
						members.Add(cls.mMembers[j].mEnumValue - 1);
						memberCount++;
					}
				}
				if (memberCount == 0)
					continue;
				if (memberCount == cls.mMembers.Count)
				{
					subRegClass.AddSuperRegClass(index, cls);
					// Indices that this one leads to need no check: calling this for subRegClass makes the same distinctions.
					for (let item in index.mComposed)
						implied.Add(item.value);
					continue;
				}
				// Name the class after the origin of an inferred class, not after its long name.
				var nameIndex = index;
				var nameClass = subRegClass;
				if ((subRegClass.mInferredFromIndex != null) && index.mComposed.TryGet(subRegClass.mInferredFromIndex, let composed))
				{
					nameIndex = composed;
					nameClass = subRegClass.mInferredFromClass;
				}
				if (FindClass(members, cls.mSizes) != null)
					continue;
				let created = GetOrCreateSubClass(cls, members, scope $"{cls.mName}_with_{nameIndex.mName}_in_{nameClass.mName}", ?);
				created.mInferredFromIndex = nameIndex;
				created.mInferredFromClass = nameClass;
			}
		}
	}

	/// Makes the register classes that are needed so that common sub-classes and the like always exist.
	void ComputeInferredRegisterClasses()
	{
		int firstNew = mRegClasses.Count - 1;
		for (int i = 0; i < mRegClasses.Count; i++)
		{
			let cls = mRegClasses[i];
			if (cls.mIsArtificial)
				continue;
			InferSubClassWithSubReg(cls);
			InferCommonSubClass(cls);
			InferMatchingSuperRegClass(cls, 0);
			// The earlier classes have not been matched with those made since.
			if (i == firstNew)
			{
				let nextNew = mRegClasses.Count - 1;
				for (int j <= firstNew)
					InferMatchingSuperRegClass(mRegClasses[j], firstNew + 1);
				firstNew = nextNew;
			}
		}
		// In this order one pass gives the transitive closure.
		for (let index in mSubRegIndicesRPOT)
		{
			for (let cls in mRegClasses)
				cls.ExtendSuperRegClasses(index);
		}
	}

	// Queries

	/// The class that contains a register: the largest if its classes contain each other and have the same types, otherwise null.
	public CodeGenRegisterClass GetRegClassForRegister(Record def)
	{
		let reg = GetReg(def);
		CodeGenRegisterClass found = null;
		for (let cls in mRegClasses)
		{
			if (!cls.Contains(reg))
				continue;
			if (found == null)
			{
				found = cls;
				continue;
			}
			if (cls.mTypes.Count != found.mTypes.Count)
				return null;
			for (int i < cls.mTypes.Count)
			{
				if (cls.mTypes[i].CompareTo(found.mTypes[i]) != 0)
					return null;
			}
			if (cls.HasSubClass(found))
				found = cls;
			else if (!found.HasSubClass(cls))
				return null;
		}
		return found;
	}

	/// The smallest class that contains a register and has a type, which may be null.
	public CodeGenRegisterClass GetMinimalPhysRegClass(Record def, ValueTypeByHwMode type = null)
	{
		let reg = GetReg(def);
		CodeGenRegisterClass best = null;
		for (let cls in mRegClasses)
		{
			if (((type == null) || cls.HasType(type)) && cls.Contains(reg) && ((best == null) || best.HasSubClass(cls)))
				best = cls;
		}
		return best;
	}

	/// The largest class that has a type and whose registers all have an index, or null.
	public CodeGenRegisterClass GetSuperRegForSubReg(ValueTypeByHwMode type, CodeGenSubRegIndex index, bool mustBeAllocatable = false)
	{
		CodeGenRegisterClass best = null;
		for (let cls in mRegClasses)
		{
			let candidate = cls.GetSubClassWithSubReg(index);
			if ((candidate == null) || (mustBeAllocatable && !candidate.mIsAllocatable))
				continue;
			bool hasType = false;
			for (let own in candidate.mTypes)
				hasType |= own.CompareTo(type) == 0;
			if (!hasType)
				continue;
			var order = (best == null) ? 1 : candidate.mMembers.Count <=> best.mMembers.Count;
			if (order == 0)
				order = Record.CompareNames(best.mName, candidate.mName);
			if (order > 0)
				best = candidate;
		}
		return best;
	}

	/// The numbers of some registers, their sub-registers and all registers that these cover. Used for call-preserved registers.
	public void ComputeCoveredRegisters(Span<Record> defs, BitVector covered)
	{
		let regs = scope SetVector<CodeGenRegister>();
		for (let def in defs)
		{
			let reg = GetReg(def);
			if (regs.Add(reg))
				reg.AddSubRegsPreOrder(regs);
		}
		for (int i = 0; i < regs.Count; i++)
		{
			for (let superReg in regs[i].mSuperRegs)
			{
				if (!superReg.mCoveredBySubRegs || regs.Contains(superReg))
					continue;
				bool hasAll = true;
				for (let item in superReg.mSubRegs)
					hasAll &= regs.Contains(item.value);
				if (hasAll)
					regs.Add(superReg);
			}
		}
		covered.Resize(mRegisters.Count + 1);
		for (let reg in regs)
			covered.Add(reg.mEnumValue);
	}
}
