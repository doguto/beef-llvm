// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExecutionDomainFix.cpp and llvm/include/llvm/CodeGen/ExecutionDomainFix.h
using System;
using System.Collections;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Chooses among instructions that do the same in different execution units, so that values stay in one unit, as moving them to another one takes time.
///
/// A value that has been computed by such an instruction does not have a domain yet. It gets one together with everything that it has been combined with
/// when an instruction needs it that has no alternatives.
class ExecutionDomainFix
{
	/// Values that should be in the same domain.
	class DomainValue
	{
		public int32 mRefs;
		/// Bit mask.
		public uint32 mDomains;
		/// What this one has been merged into.
		public DomainValue mNext;
		/// Those that wait for a decision. There are none if there is only one domain left.
		public List<MachineInstr> mInsts = new .() ~ delete _;

		public bool IsCollapsed => mInsts.IsEmpty;
		public bool Has(int domain) => (mDomains & (1 << domain)) != 0;
		public int First => MathExtras.CountTrailingZeros(mDomains);
	}

	readonly MachineFunction mFunc;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly TargetRegisterClass mClass;
	ReachingDefs mReachingDefs ~ delete _;
	/// For each register those of the class that overlap, as places in the class.
	List<int32>[] mPlaces ~ DeleteContainerAndItems!(_);
	List<DomainValue> mAllValues = new .() ~ DeleteContainerAndItems!(_);
	List<DomainValue> mFree = new .() ~ delete _;
	/// The values in the registers of the class, or null between blocks.
	DomainValue[] mLive;
	/// The same at the ends of blocks.
	DomainValue[][] mOut ~ DeleteContainerAndItems!(_);

	this(MachineFunction func, TargetRegisterClass regClass)
	{
		mFunc = func;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mClass = regClass;
		mReachingDefs = new .(func);
		mPlaces = new .[mRegisterInfo.NumRegisters];
		for (int32 i < (.)regClass.Count)
		{
			for (let alias in mRegisterInfo.Aliases(regClass.mRegisters[i]))
			{
				var places = ref mPlaces[alias];
				if (places == null)
					places = new .();
				places.Add(i);
			}
		}
		mOut = new .[func.NumBlockIDs];
	}

	public static void Run(MachineFunction func, TargetRegisterClass regClass)
	{
		if (func.SkipsOptimizations)
			return;
		for (int i < regClass.Count)
		{
			if (func.mRegInfo.IsPhysRegUsed(regClass.mRegisters[i]))
			{
				scope ExecutionDomainFix(func, regClass).Run();
				return;
			}
		}
	}

	void Run()
	{
		for (let step in LoopTraversal.GetOrder(mFunc, .. scope .()))
		{
			let block = step.mBlock;
			Enter(block);
			for (let inst in block.Instructions)
			{
				if (!inst.IsDebugInstr && step.mIsPrimary && !Visit(inst))
					KillDefs(inst);
			}
			if (let old = mOut[block.mNumber])
			{
				for (let value in old)
					Release(value);
				delete old;
			}
			mOut[block.mNumber] = mLive;
			mLive = null;
		}
		for (let values in mOut)
		{
			if (values == null)
				continue;
			for (let value in values)
				Release(value);
		}
	}

	Span<int32> GetPlaces(MachineOperand operand)
	{
		if (!operand.IsReg || !operand.Reg.IsValid)
			return default;
		let places = mPlaces[operand.Reg.Physical];
		return (places != null) ? places : default;
	}

	// Values

	DomainValue Allocate(uint32 domains)
	{
		var value = default(DomainValue);
		if (mFree.IsEmpty)
			mAllValues.Add(value = new .());
		else
			value = mFree.PopBack();
		value.mDomains = domains;
		return value;
	}

	static DomainValue Retain(DomainValue value)
	{
		if (value != null)
			value.mRefs++;
		return value;
	}

	void Release(DomainValue released)
	{
		var value = released;
		while (value != null)
		{
			if (--value.mRefs > 0)
				return;
			// Nobody cares about the domain any more.
			if ((value.mDomains != 0) && !value.IsCollapsed)
				Collapse(value, value.First);
			let next = value.mNext;
			value.mDomains = 0;
			value.mNext = null;
			value.mInsts.Clear();
			mFree.Add(value);
			value = next;
		}
	}

	/// Follows merged values.
	DomainValue Resolve(ref DomainValue value)
	{
		if (value?.mNext == null)
			return value;
		var last = value.mNext;
		while (last.mNext != null)
			last = last.mNext;
		Retain(last);
		Release(value);
		value = last;
		return last;
	}

	void SetLive(int place, DomainValue value)
	{
		if (mLive[place] == value)
			return;
		if (mLive[place] != null)
			Release(mLive[place]);
		mLive[place] = Retain(value);
	}

	void Kill(int place) => SetLive(place, null);

	/// The register is used in a domain.
	void Force(int place, int domain)
	{
		let value = mLive[place];
		if (value == null)
			SetLive(place, Allocate(1 << domain));
		else if (value.IsCollapsed)
			value.mDomains |= 1 << domain;
		else if (value.Has(domain))
			Collapse(value, domain);
		else
		{
			// It cannot be in this domain, so that it has to be moved.
			Collapse(value, value.First);
			mLive[place].mDomains |= 1 << domain;
		}
	}

	/// Decides for a domain.
	void Collapse(DomainValue value, int domain)
	{
		while (!value.mInsts.IsEmpty)
			mInstrInfo.SetExecutionDomain(value.mInsts.PopBack(), domain);
		value.mDomains = 1 << domain;
		// From now on the registers can differ.
		if ((mLive != null) && (value.mRefs > 1))
		{
			for (int i < mLive.Count)
			{
				if (mLive[i] == value)
					SetLive(i, Allocate(1 << domain));
			}
		}
	}

	/// Puts two values into the same domain if there is a common one.
	bool Merge(DomainValue a, DomainValue b)
	{
		if (a == b)
			return true;
		let common = a.mDomains & b.mDomains;
		if (common == 0)
			return false;
		a.mDomains = common;
		a.mInsts.AddRange(b.mInsts);
		b.mDomains = 0;
		b.mInsts.Clear();
		b.mNext = Retain(a);
		for (int i < mLive.Count)
		{
			if (mLive[i] == b)
				SetLive(i, a);
		}
		return true;
	}

	// Instructions

	void Enter(MachineBasicBlock block)
	{
		mLive = new .[mClass.Count];
		for (let pred in block.mPredecessors)
		{
			let incoming = mOut[pred.mNumber];
			if (incoming == null)
				continue;
			for (int i < mLive.Count)
			{
				let value = Resolve(ref incoming[i]);
				if (value == null)
					continue;
				let live = mLive[i];
				if (live == null)
					SetLive(i, value);
				else if (live.IsCollapsed)
				{
					// What comes from an earlier predecessor decides.
					if (!value.IsCollapsed && value.Has(live.First))
						Collapse(value, live.First);
				}
				else if (!value.IsCollapsed)
					Merge(live, value);
				else
					Force(i, value.First);
			}
		}
	}

	/// Returns false if the instruction does not belong to a domain.
	bool Visit(MachineInstr inst)
	{
		let (domain, alternatives) = mInstrInfo.GetExecutionDomain(inst);
		if (domain == 0)
			return false;
		if (alternatives != 0)
			VisitSoft(inst, alternatives);
		else
			VisitHard(inst, domain);
		return true;
	}

	void KillDefs(MachineInstr inst)
	{
		let count = inst.mDesc.IsVariadic ? inst.NumOperands : inst.mDesc.mNumDefs;
		for (int i < count)
		{
			if (!inst[i].IsReg || inst[i].IsUse)
				continue;
			for (let place in GetPlaces(inst[i]))
				Kill(place);
		}
	}

	void VisitHard(MachineInstr inst, int domain)
	{
		for (int i = inst.mDesc.mNumDefs; i < inst.mDesc.NumOperands; i++)
		{
			for (let place in GetPlaces(inst[i]))
				Force(place, domain);
		}
		for (int i < inst.mDesc.mNumDefs)
		{
			for (let place in GetPlaces(inst[i]))
			{
				Kill(place);
				Force(place, domain);
			}
		}
	}

	void VisitSoft(MachineInstr inst, uint32 domains)
	{
		var available = domains;
		let used = scope List<int32>();
		for (int i = inst.mDesc.mNumDefs; i < inst.mDesc.NumOperands; i++)
		{
			for (let place in GetPlaces(inst[i]))
			{
				let value = mLive[place];
				if (value == null)
					continue;
				let common = value.mDomains & available;
				if (value.IsCollapsed)
				{
					// It is best to follow what has been decided.
					if (common != 0)
						available = common;
				}
				else if (common != 0)
					used.Add(place);
				else
					Kill(place);
			}
		}
		if (MathExtras.IsPowerOf2(available))
		{
			let domain = MathExtras.CountTrailingZeros(available);
			mInstrInfo.SetExecutionDomain(inst, domain);
			VisitHard(inst, domain);
			return;
		}

		// Join the values of the operands, the last ones first.
		let sorted = scope List<(int32 mPlace, int32 mDef)>();
		for (let place in used)
		{
			if ((mLive[place].mDomains & available) == 0)
			{
				Kill(place);
				continue;
			}
			let def = mReachingDefs.GetReachingDef(inst, mClass.mRegisters[place]);
			int index = 0;
			while ((index < sorted.Count) && (sorted[index].mDef <= def))
				index++;
			sorted.Insert(index, (place, def));
		}
		DomainValue value = null;
		while (!sorted.IsEmpty)
		{
			let latest = mLive[sorted.PopBack().mPlace];
			if (value == null)
			{
				value = latest;
				value.mDomains &= available;
				continue;
			}
			if ((latest == value) || (latest.mNext != null) || Merge(value, latest))
				continue;
			for (let place in used)
			{
				if (mLive[place] == latest)
					Kill(place);
			}
		}
		if (value == null)
			value = Allocate(available);
		value.mInsts.Add(inst);
		for (let operand in ref inst.mOperands)
		{
			for (let place in GetPlaces(operand))
			{
				if ((mLive[place] == null) || (operand.IsDef && (mLive[place] != value)))
				{
					Kill(place);
					SetLive(place, value);
				}
			}
		}
	}
}
