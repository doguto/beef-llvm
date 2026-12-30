// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CodeGenRegister in llvm/utils/TableGen/Common/CodeGenRegisters.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A register, defined in the sources or made from a RegisterTuples definition.
class CodeGenRegister
{
	public Record mDef;
	/// Counts from 1.
	public int mEnumValue;
	public List<int64> mCostPerUse = new .() ~ delete _;
	public bool mCoveredBySubRegs;
	/// Whether there are at least two sub-registers that do not overlap.
	public bool mHasDisjunctSubRegs;
	public bool mIsArtificial;
	public bool mIsConstant;

	/// All sub-registers, also those of sub-registers.
	public SubRegIndexMap<CodeGenRegister> mSubRegs = new .() ~ delete _;
	/// All super-registers, the smaller ones first.
	public List<CodeGenRegister> mSuperRegs = new .() ~ delete _;
	/// The units that the register consists of. Two registers overlap if they share a unit.
	public BitVector mRegUnits = new .() ~ delete _;
	/// The units without those added to give the register more weight.
	public BitVector mNativeRegUnits = new .() ~ delete _;
	/// The lanes that each of the units covers.
	public List<uint64> mRegUnitLaneMasks = new .() ~ delete _;
	/// Registers with the same number have the same structure of sub-registers.
	public int mTopoSig = 0xFFFFFFFF;

	bool mSubRegsComplete;
	bool mSuperRegsComplete;
	// The sub-registers named in the sources form a tree.
	List<CodeGenSubRegIndex> mExplicitIndices = new .() ~ delete _;
	List<CodeGenRegister> mExplicitSubRegs = new .() ~ delete _;
	/// The registers that the sources declare to overlap, in both directions.
	List<CodeGenRegister> mExplicitAliases = new .() ~ delete _;
	/// Registers that start with this one and are covered by their sub-registers.
	List<CodeGenRegister> mLeadingSuperRegs = new .() ~ delete _;
	Dictionary<CodeGenRegister, CodeGenSubRegIndex> mSubRegToIndex = new .() ~ delete _;

	public this(Record def, int enumValue)
	{
		mDef = def;
		mEnumValue = enumValue;
		def.GetListOfInts("CostPerUse", mCostPerUse);
		mCoveredBySubRegs = def.GetBit("CoveredBySubRegs");
		mIsConstant = def.GetBit("isConstant");
		mIsArtificial = def.GetBit("isArtificial");
	}

	public StringView Name => mDef.Name;

	/// The index of a sub-register, or null if the other register is none.
	public CodeGenSubRegIndex GetSubRegIndex(CodeGenRegister reg)
	{
		mSubRegToIndex.TryGetValue(reg, let index);
		return index;
	}

	/// Resolves the references to other registers once all of them exist.
	public void BuildObjectGraph(CodeGenRegBank bank)
	{
		let indices = mDef.GetListOfDefs("SubRegIndices", .. scope .()), subRegs = mDef.GetListOfDefs("SubRegs", .. scope .());
		if (indices.Count != subRegs.Count)
			mDef.mRecords.mDiag.Fatal(mDef, "SubRegs and SubRegIndices must have the same size");
		for (int i < indices.Count)
		{
			mExplicitIndices.Add(bank.GetSubRegIndex(indices[i]));
			mExplicitSubRegs.Add(bank.GetReg(subRegs[i]));
		}
		if (mCoveredBySubRegs && !mExplicitSubRegs.IsEmpty)
			mExplicitSubRegs[0].mLeadingSuperRegs.Add(this);
		for (let alias in mDef.GetListOfDefs("Aliases", .. scope .()))
		{
			let reg = bank.GetReg(alias);
			mExplicitAliases.Add(reg);
			reg.mExplicitAliases.Add(this);
		}
	}

	/// Takes over units that sub-registers have got. True if there are any.
	public bool InheritRegUnits()
	{
		bool changed = false;
		for (let item in mSubRegs)
			changed |= mRegUnits.Add(item.value.mRegUnits);
		return changed;
	}

	/// Finds all sub-registers and register units of the register, once.
	public void ComputeSubRegs(CodeGenRegBank bank)
	{
		if (mSubRegsComplete)
			return;
		mSubRegsComplete = true;
		mHasDisjunctSubRegs = mExplicitSubRegs.Count > 1;
		let diag = mDef.mRecords.mDiag;

		// The names of explicit sub-registers take precedence over inherited ones.
		for (int i < mExplicitSubRegs.Count)
		{
			let reg = mExplicitSubRegs[i];
			let index = mExplicitIndices[i];
			if (!reg.mIsArtificial)
				index.mIsArtificial = false;
			if (!mSubRegs.TryAdd(index, reg))
				diag.Fatal(mDef, scope $"SubRegIndex {index.mName} appears twice in Register {Name}");
			mSubRegToIndex.TryAdd(reg, index);
		}

		// Inherit sub-registers, the earlier ones first. Those whose index is taken need another name.
		let orphans = scope HashSet<CodeGenRegister>();
		for (let reg in mExplicitSubRegs)
		{
			reg.ComputeSubRegs(bank);
			mHasDisjunctSubRegs |= reg.mHasDisjunctSubRegs;
			for (let item in reg.mSubRegs)
			{
				if (!mSubRegs.TryAdd(item.key, item.value))
					orphans.Add(item.value);
			}
		}

		// Use known compositions of indices, also of those added here. If dsub_2 is composed of qsub_1 and dsub_0, a register with a
		// qsub_1 has a dsub_2.
		let indices = scope List<CodeGenSubRegIndex>();
		indices.AddRange(mExplicitIndices);
		for (int i = 0; i < indices.Count; i++)
		{
			mSubRegs.TryGet(indices[i], let reg);
			reg.ComputeSubRegs(bank);
			for (let item in indices[i].mComposed)
			{
				if (!reg.mSubRegs.TryGet(item.key, let subReg))
					continue;
				if (mSubRegs.Contains(item.value) || !orphans.Remove(subReg))
					continue;
				mSubRegs.TryAdd(item.value, subReg);
				indices.Add(item.value);
			}
		}

		// The rest gets inferred indices. Going backwards composes them bottom-up: with qsub_1 -> dsub_0 -> ssub_0 where the first two
		// make dsub_2, ssub_0 is named after dsub_2 and not qsub_1, as other registers may have a dsub_2 but no qsub_1.
		while (!indices.IsEmpty && !orphans.IsEmpty)
		{
			let index = indices.PopBack();
			mSubRegs.TryGet(index, let reg);
			for (let item in reg.mSubRegs)
			{
				if (orphans.Remove(item.value))
				{
					let composite = bank.GetCompositeSubRegIndex(index, item.key);
					mSubRegs.TryAdd(composite, item.value);
				}
			}
		}

		for (let (index, reg) in mSubRegs)
		{
			if (reg == this)
				diag.Fatal(mDef, scope $"Register {Name} has itself as a sub-register");
			if (!mCoveredBySubRegs)
				index.mAllSuperRegsCovered = false;
			if (mSubRegToIndex.TryAdd(reg, index))
				continue;
			let known = mSubRegToIndex[reg];
			if (known != index)
				diag.Fatal(mDef, scope $"Sub-register can't have two names: {reg.Name} available as {index.mName} and {known.mName}");
		}

		// Explicit sub-registers name the concatenation of their own sub-registers.
		for (int i < mExplicitSubRegs.Count)
		{
			let reg = mExplicitSubRegs[i];
			if (!reg.mCoveredBySubRegs || reg.mIsArtificial)
				continue;
			let parts = scope List<CodeGenSubRegIndex>();
			bool hasArtificial = false;
			for (int j < reg.mExplicitSubRegs.Count)
			{
				if (reg.mExplicitIndices[j].mIsArtificial)
				{
					hasArtificial = true;
					break;
				}
				parts.Add(GetSubRegIndex(reg.mExplicitSubRegs[j]));
			}
			if (!hasArtificial)
				mExplicitIndices[i].SetConcatenationOf(parts);
		}

		// One unit for each register without sub-registers, and one for each pair of explicit aliases.
		if (mExplicitSubRegs.IsEmpty)
			mRegUnits.Add(bank.NewRegUnit(this));
		else
		{
			for (let reg in mExplicitSubRegs)
				mRegUnits.Add(reg.mRegUnits);
		}
		for (let alias in mExplicitAliases)
		{
			// The register that comes second adds the unit.
			if (alias.mSubRegsComplete)
				continue;
			let unit = bank.NewRegUnit(this, alias);
			mRegUnits.Add(unit);
			alias.mRegUnits.Add(unit);
		}
		mNativeRegUnits.Set(mRegUnits);
	}

	/// Finds sub-registers that the sources do not name: if Q0 = {D0, D1} and Q1 = {D2, D3}, the register {Q0, Q1} also contains {D1, D2}.
	public void ComputeSecondarySubRegs(CodeGenRegBank bank)
	{
		let added = scope List<(CodeGenSubRegIndex index, CodeGenRegister reg)>();
		let queue = scope List<CodeGenRegister>();
		for (let item in mSubRegs)
			queue.Add(item.value);
		// Candidates are the registers that start with one of the sub-registers.
		for (int next = 0; next < queue.Count; next++)
		{
			for (let candidate in queue[next].mLeadingSuperRegs)
			{
				if ((candidate == this) || (GetSubRegIndex(candidate) != null) || (candidate.mExplicitSubRegs.Count == 1))
					continue;
				let parts = scope List<CodeGenSubRegIndex>();
				for (let part in candidate.mExplicitSubRegs)
				{
					let index = GetSubRegIndex(part);
					if (index == null)
					{
						parts.Clear();
						break;
					}
					if (index.mConcatenationOf.IsEmpty)
						parts.Add(index);
					else
						parts.AddRange(index.mConcatenationOf);
				}
				if (parts.IsEmpty)
					continue;
				let concat = bank.GetConcatSubRegIndex(parts);
				if (!mSubRegs.TryAdd(concat, candidate))
					continue;
				added.Add((concat, candidate));
				queue.Add(candidate);
				mSubRegToIndex.TryAdd(candidate, concat);
			}
		}

		for (let (newIndex, newReg) in added)
		{
			for (let (index, reg) in newReg.mSubRegs)
			{
				let composed = GetSubRegIndex(reg);
				if (composed == null)
					mDef.mRecords.mDiag.Fatal(mDef, scope $"No SubRegIndex for {reg.Name} in {Name}");
				newIndex.AddComposite(index, composed, bank.mModes);
			}
		}
	}

	/// Adds the register to the super-registers of its sub-registers, after those have done the same.
	public void ComputeSuperRegs(CodeGenRegBank bank)
	{
		if (mSuperRegsComplete)
			return;
		mSuperRegsComplete = true;
		for (let item in mSubRegs)
			item.value.ComputeSuperRegs(bank);
		let signature = scope List<int32>();
		for (let (index, reg) in mSubRegs)
		{
			signature.Add((.)index.mEnumValue);
			signature.Add((.)reg.mTopoSig);
			if (reg.mSuperRegs.IsEmpty || (reg.mSuperRegs.Back != this))
				reg.mSuperRegs.Add(this);
		}
		mTopoSig = bank.GetTopoSig(signature);
	}

	/// Adds the sub-registers to a set in the order of the sources.
	public void AddSubRegsPreOrder(SetVector<CodeGenRegister> regs)
	{
		for (let reg in mExplicitSubRegs)
		{
			if (regs.Add(reg))
				reg.AddSubRegsPreOrder(regs);
		}
		for (let item in mSubRegs)
			regs.Add(item.value);
	}

	/// The sum of the weights of the units.
	public int GetWeight(CodeGenRegBank bank)
	{
		int weight = 0;
		for (let unit in mRegUnits)
			weight += bank.mRegUnits[unit].mWeight;
		return weight;
	}
}
