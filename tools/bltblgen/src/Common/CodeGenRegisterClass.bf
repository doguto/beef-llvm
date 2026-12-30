// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenRegisterClass and CodeGenRegisterCategory in llvm/utils/TableGen/Common/CodeGenRegisters.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A set of registers that instructions can choose from, defined in the sources or inferred.
class CodeGenRegisterClass
{
	/// Null for inferred classes.
	public Record mDef;
	public String mName = new .() ~ delete _;
	public StringView mNamespace;
	/// Counts from 0 in the topological order.
	public int mEnumValue = -1;
	/// The registers in the order of their numbers.
	public List<CodeGenRegister> mMembers = new .() ~ delete _;
	/// The members by their number less one.
	public BitVector mMemberBits = new .() ~ delete _;
	/// The allocation orders. The first one has all members, in the order of the sources.
	public List<List<Record>> mOrders = new .() ~ DeleteContainerAndItems!(_);
	/// The numbers of the sub-classes and of the class itself.
	public BitVector mSubClasses = new .() ~ delete _;
	/// The larger ones first.
	public List<CodeGenRegisterClass> mSuperClasses = new .() ~ delete _;
	/// For each index, the largest sub-class where all registers have such a sub-register.
	public Dictionary<CodeGenSubRegIndex, CodeGenRegisterClass> mSubClassWithSubReg = new .() ~ delete _;
	/// For each index, all classes whose registers have only sub-registers of this class there.
	public Dictionary<CodeGenSubRegIndex, HashSet<CodeGenRegisterClass>> mSuperRegClasses = new .() ~ DeleteDictionaryAndValues!(_);
	/// The structures of the members that have super-registers.
	public BitVector mTopoSigsWithSuperRegs = new .() ~ delete _;
	/// Why a class was inferred for GetMatchingSuperRegClass.
	public CodeGenSubRegIndex mInferredFromIndex;
	public CodeGenRegisterClass mInferredFromClass;
	/// Another class with the same hash of the members.
	public CodeGenRegisterClass mNextWithHash;

	public List<ValueTypeByHwMode> mTypes = new .() ~ delete _;
	public RegSizeInfoByHwMode mSizes;
	public uint8 mCopyCost;
	public bool mIsAllocatable = true;
	public StringView mAltOrderSelect;
	public uint8 mAllocationPriority;
	public bool mGlobalPriority;
	public uint8 mTSFlags;
	public uint64 mLaneMask;
	public bool mHasDisjunctSubRegs;
	public bool mCoveredBySubRegs;
	/// Whether all members are artificial.
	public bool mIsArtificial = true;
	/// Whether to model the register pressure in this class and those inferred from it.
	public bool mGeneratePressureSet;

	public this(CodeGenRegBank bank, Record def)
	{
		let diag = def.mRecords.mDiag;
		mDef = def;
		mName.Set(def.Name);
		mGeneratePressureSet = def.GetBit("GeneratePressureSet");
		let types = def.GetListOfDefs("RegTypes", .. scope .());
		if (types.IsEmpty)
			diag.Fatal(def, "RegTypes list must not be empty!");
		for (let type in types)
		{
			if (!type.IsSubClassOf("ValueType"))
				diag.Fatal(def, scope $"RegTypes list member '{type.Name}' does not derive from the ValueType class!");
			mTypes.Add(new:(bank.mAlloc) .(type, bank.mModes, bank.mValueTypes));
		}

		let altOrders = def.GetList("AltOrders");
		let elements = new List<Record>();
		mOrders.Add(elements);
		elements.AddRange(bank.mSets.Expand(def));
		mMemberBits.Resize(bank.mRegisters.Count);
		for (let element in elements)
			mMemberBits.Add(bank.GetReg(element).mEnumValue - 1);
		SetMembers(bank);

		// The other orders may leave registers out.
		for (let altOrder in altOrders.Elements)
		{
			let order = scope RecSet();
			bank.mSets.Evaluate(altOrder, order, def.mLocs);
			let list = new List<Record>();
			list.AddRange(order.mItems);
			mOrders.Add(list);
			for (let element in order.mItems.Reversed)
			{
				if (!Contains(bank.GetReg(element)))
					diag.Fatal(def, scope $" AltOrder register {element.Name} is not a class member");
			}
		}

		mNamespace = def.GetString("Namespace");
		if (let sizes = def.GetOptionalDef("RegInfos"))
			mSizes = new:(bank.mAlloc) .(sizes, bank.mModes);
		else
			mSizes = new:(bank.mAlloc) .();
		var size = def.GetInt("Size");
		if (!mSizes.HasDefault)
		{
			if (size == 0)
			{
				if (!mTypes[0].IsSimple)
					diag.Fatal(def, "Impossible to determine register size");
				size = bank.mValueTypes.GetSize(mTypes[0][0]);
			}
			mSizes.TryAdd(0, .(size, size, def.GetInt("Alignment")));
		}

		let copyCost = def.GetInt("CopyCost");
		mIsAllocatable = def.GetBit("isAllocatable");
		mAltOrderSelect = def.GetString("AltOrderSelect");
		let priority = def.GetInt("AllocationPriority");
		if ((priority < 0) || (priority > 31))
			diag.Fatal(def, "AllocationPriority out of range [0,31]");
		mAllocationPriority = (.)priority;
		mGlobalPriority = def.GetBit("GlobalPriority");
		mTSFlags = (.)def.GetBits("TSFlags").KnownBits;
		// Upstream means to saturate negative costs, which it does for -1 only.
		if (copyCost > 255)
			diag.Fatal(def, "'CopyCost' must be an 8-bit value");
		mCopyCost = (.)copyCost;
	}

	/// Makes an inferred class. It gets most properties from a super-class later.
	public this(CodeGenRegBank bank, StringView name, BitVector members, RegSizeInfoByHwMode sizes)
	{
		mName.Set(name);
		mSizes = sizes;
		mMemberBits.Set(members);
		SetMembers(bank);
	}

	void SetMembers(CodeGenRegBank bank)
	{
		for (let index in mMemberBits)
		{
			let reg = bank.mRegisters[index];
			mMembers.Add(reg);
			mIsArtificial &= reg.mIsArtificial;
			if (!reg.mSuperRegs.IsEmpty)
				mTopoSigsWithSuperRegs.Add(reg.mTopoSig);
		}
	}

	/// Copies what an inferred class has in common with its super-classes.
	void InheritProperties(CodeGenRegBank bank)
	{
		// The last one is the smallest. An allocatable one is better.
		var source = mSuperClasses.Back;
		for (let cls in mSuperClasses.Reversed)
		{
			if (cls.mIsAllocatable)
			{
				source = cls;
				break;
			}
		}
		mNamespace = source.mNamespace;
		mTypes.Set(source.mTypes);
		mCopyCost = source.mCopyCost;
		mIsAllocatable = source.mIsAllocatable;
		mAltOrderSelect = source.mAltOrderSelect;
		mAllocationPriority = source.mAllocationPriority;
		mGlobalPriority = source.mGlobalPriority;
		mTSFlags = source.mTSFlags;
		mGeneratePressureSet |= source.mGeneratePressureSet;
		for (let order in source.mOrders)
		{
			let list = new List<Record>();
			mOrders.Add(list);
			for (let element in order)
			{
				if (Contains(bank.GetReg(element)))
					list.Add(element);
			}
		}
	}

	public bool Contains(CodeGenRegister reg) => mMemberBits[reg.mEnumValue - 1];

	/// Whether the class has a type in some mode.
	public bool HasType(ValueTypeByHwMode type)
	{
		for (let own in mTypes)
		{
			if (own.CompareTo(type) == 0)
				return true;
		}
		// RISC-V has registers with a plain i64 in classes that are i32 by default and i64 in a mode.
		if (type.IsSimple)
		{
			for (let own in mTypes)
			{
				for (let item in own.mItems)
				{
					if (item.value == type.mItems[0].value)
						return true;
				}
			}
		}
		return false;
	}

	/// Whether the class can be the answer of getPhysRegBaseClass. If so, BaseClassOrder tells which class is asked first.
	public bool HasBaseClassOrder => (mDef != null) && !mDef.IsUnset("BaseClassOrder");

	public int GetWeight(CodeGenRegBank bank)
	{
		if ((mDef != null) && !mDef.IsUnset("Weight"))
			return mDef.GetInt("Weight");
		return (mMembers.IsEmpty || mIsArtificial) ? 0 : mMembers[0].GetWeight(bank);
	}

	/// The order of the classes: small registers first, then large sets, then names. A class comes before its sub-classes.
	public static int Compare(CodeGenRegisterClass a, CodeGenRegisterClass b)
	{
		var order = a.mSizes.CompareTo(b.mSizes);
		if (order == 0)
			order = b.mMembers.Count <=> a.mMembers.Count;
		return (order != 0) ? order : Record.CompareNames(a.mName, b.mName);
	}

	public void AppendQualifiedName(String strBuffer)
	{
		if (!mNamespace.IsEmpty)
			strBuffer.AppendF($"{mNamespace}::");
		strBuffer.Append(mName);
	}

	/// Appends the name of the enumerator for the number of the class.
	public void AppendQualifiedIdName(String strBuffer)
	{
		AppendQualifiedName(strBuffer);
		strBuffer.Append("RegClassID");
	}

	/// Whether a class can replace this one in every operand.
	bool IsSuperClassOf(CodeGenRegisterClass other) => mSizes.IsSubClassOf(other.mSizes) && mMemberBits.Contains(other.mMemberBits);

	/// Finds the sub-classes and super-classes of all classes, which are in their final order.
	public static void ComputeSubClasses(CodeGenRegBank bank)
	{
		let classes = bank.mRegClasses;
		for (int i = classes.Count - 1; i >= 0; i--)
		{
			let cls = classes[i];
			cls.mSubClasses.Resize(classes.Count);
			cls.mSubClasses.Add(i);
			if (cls.mIsArtificial)
				continue;
			for (int j = i + 1; j < classes.Count; j++)
			{
				if (!cls.mSubClasses[j] && cls.IsSuperClassOf(classes[j]))
					cls.mSubClasses.Add(classes[j].mSubClasses);
			}
			// Classes that are the same but for their names are sub-classes of each other.
			for (int j = i - 1; (j >= 0) && cls.IsSuperClassOf(classes[j]); j--)
				cls.mSubClasses.Add(j);
		}
		for (let cls in classes)
		{
			for (let index in cls.mSubClasses)
			{
				if (classes[index] != cls)
					classes[index].mSuperClasses.Add(cls);
			}
		}
		for (let cls in classes)
		{
			if (cls.mDef == null)
				cls.InheritProperties(bank);
		}
	}

	public bool HasSubClass(CodeGenRegisterClass cls) => mSubClasses[cls.mEnumValue];

	public CodeGenRegisterClass GetSubClassWithSubReg(CodeGenSubRegIndex index)
	{
		mSubClassWithSubReg.TryGetValue(index, let cls);
		return cls;
	}

	public void AddSuperRegClass(CodeGenSubRegIndex index, CodeGenRegisterClass cls)
	{
		if (mSuperRegClasses.TryAdd(index, ?, let classes))
			*classes = new .();
		(*classes).Add(cls);
	}

	/// The numbers of the classes whose registers have only sub-registers of this class at an index.
	public void GetSuperRegClasses(CodeGenSubRegIndex index, BitVector numbers)
	{
		if (mSuperRegClasses.TryGetValue(index, let classes))
		{
			for (let cls in classes)
				numbers.Add(cls.mEnumValue);
		}
	}

	/// Finds the largest sub-class with an index for which there is a class with all its sub-registers and, if possible, no others.
	/// Used for copies of sub-registers. In X86, GR64 has sub_32bit throughout, but no class has all of these as GR32 lacks EIP;
	/// the sub-class GR64_with_sub_8bit, without RIP, goes with GR32.
	public bool GetMatchingSubClassWithSubRegs(CodeGenRegBank bank, CodeGenSubRegIndex index, out CodeGenRegisterClass superRegClass, out CodeGenRegisterClass subRegClass)
	{
		superRegClass = null;
		subRegClass = null;
		let largest = GetSubClassWithSubReg(index);
		if (largest == null)
			return false;
		/// Larger classes first. Of the same size, this one comes first.
		int CompareSizes(CodeGenRegisterClass a, CodeGenRegisterClass b)
		{
			let order = b.mMembers.Count <=> a.mMembers.Count;
			return (order != 0) ? order : (b == this ? 1 : 0) - (a == this ? 1 : 0);
		}
		let superRegClasses = scope List<CodeGenRegisterClass>();
		for (let number in largest.mSubClasses)
			superRegClasses.Add(bank.mRegClasses[number]);
		StableSort.Sort(superRegClasses, scope => CompareSizes);
		let subRegClasses = scope List<CodeGenRegisterClass>();
		for (let cls in bank.mRegClasses)
		{
			if (cls.mSuperRegClasses.ContainsKey(index))
				subRegClasses.Add(cls);
		}
		StableSort.Sort(subRegClasses, scope => CompareSizes);

		for (let superReg in superRegClasses)
		{
			for (let subReg in subRegClasses)
			{
				if (!subReg.mSuperRegClasses[index].Contains(superReg))
					continue;
				superRegClass = superReg;
				subRegClass = subReg;
				// A larger class has registers that are no such sub-registers. There may be a better one.
				if (superReg.mMembers.Count >= subReg.mMembers.Count)
					return true;
			}
			if (superRegClass != null)
				return true;
		}
		return false;
	}

	/// Adds the units of the members to a sorted list.
	public void BuildRegUnitSet(CodeGenRegBank bank, List<int32> units)
	{
		let bits = scope BitVector();
		for (let reg in mMembers)
			bits.Add(reg.mRegUnits);
		for (let unit in bits)
		{
			if (!bank.mRegUnits[unit].mIsArtificial)
				units.Add((.)unit);
		}
	}

	/// Adds the classes that lead here through another class to those with a composed index.
	public void ExtendSuperRegClasses(CodeGenSubRegIndex index)
	{
		if (!mSuperRegClasses.TryGetValue(index, let known))
			return;
		let middle = scope List<CodeGenRegisterClass>();
		for (let cls in known)
			middle.Add(cls);
		let added = scope List<(CodeGenSubRegIndex index, CodeGenRegisterClass cls)>();
		for (let cls in middle)
		{
			added.Clear();
			for (let (outer, classes) in cls.mSuperRegClasses)
			{
				let composed = outer.Compose(index);
				if (composed == null)
					continue;
				for (let superReg in classes)
					added.Add((composed, superReg));
			}
			for (let item in added)
				AddSuperRegClass(item.index, item.cls);
		}
	}
}

/// Register classes for a purpose that is the same on all targets, such as general purpose registers.
class CodeGenRegisterCategory
{
	public Record mDef;
	public List<CodeGenRegisterClass> mClasses = new .() ~ delete _;

	public this(CodeGenRegBank bank, Record def)
	{
		mDef = def;
		for (let cls in def.GetListOfDefs("Classes", .. scope .()))
			mClasses.Add(bank.GetRegClass(cls));
	}
}
