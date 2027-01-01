// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AggressiveAntiDepBreaker.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Renames registers everywhere and not only on the critical path, together with their parts.
class AggressiveAntiDepBreaker : AntiDepBreaker
{
	const uint32 cNone = uint32.MaxValue;

	struct Reference
	{
		public MachineOperand* mOperand;
		/// Null if the operand can have any class.
		public TargetRegisterClass mClass;
	}

	/// Registers that have to be renamed together are in a group. For each node the one that it belongs to, or itself. The members of group 0 keep their
	/// names.
	List<uint32> mNodes = new .() ~ delete _;
	/// By register.
	uint32[] mNodeOf ~ delete _;
	List<Reference>[] mReferences ~ DeleteContainerAndItems!(_);
	/// The index of the instruction that reads a live register last, or cNone.
	uint32[] mKills ~ delete _;
	/// The index of the instruction that writes a dead register next, or cNone.
	uint32[] mDefs ~ delete _;
	/// Registers that are only renamed on the critical path.
	BitVector mCriticalOnly = new .() ~ delete _;
	bool mHasCriticalOnly;
	/// Registers that an instruction both reads and writes, so that they keep the same name.
	HashSet<MCRegister> mPassed = new .() ~ delete _;

	public this(MachineFunction func, RegisterClassInfo classInfo) : base(func, classInfo)
	{
		mNodeOf = new .[mNumRegisters];
		mReferences = new .[mNumRegisters];
		for (int i < mNumRegisters)
			mReferences[i] = new .();
		mKills = new .[mNumRegisters];
		mDefs = new .[mNumRegisters];
		let classes = scope List<TargetRegisterClass>();
		func.mSubtarget.AddCriticalPathClasses(classes);
		mHasCriticalOnly = !classes.IsEmpty;
		for (let regClass in classes)
		{
			let registers = scope BitVector();
			mRegisterInfo.GetAllocatableSet(func, registers, regClass);
			mCriticalOnly.Add(registers);
		}
	}

	// Groups

	uint32 GetGroup(MCRegister register)
	{
		var node = mNodeOf[register];
		while (mNodes[node] != node)
			node = mNodes[node];
		return node;
	}

	void Unite(MCRegister a, MCRegister b)
	{
		let groupA = GetGroup(a), groupB = GetGroup(b);
		if (groupA == 0)
			mNodes[groupB] = groupA;
		else
			mNodes[groupA] = groupB;
	}

	/// Others may still refer to the old node.
	void LeaveGroup(MCRegister register)
	{
		mNodeOf[register] = (.)mNodes.Count;
		mNodes.Add((.)mNodes.Count);
	}

	bool IsLive(MCRegister register) => (mKills[register] != cNone) && (mDefs[register] == cNone);

	// Liveness

	public override void StartBlock(MachineBasicBlock block, int size)
	{
		mNodes.Clear();
		for (int i < mNumRegisters)
		{
			mNodes.Add((.)i);
			mNodeOf[i] = (.)i;
			mKills[i] = cNone;
			mDefs[i] = (.)size;
			mReferences[i].Clear();
		}
		VisitLiveOuts(block, scope (register) =>
			{
				for (let alias in mRegisterInfo.Aliases(register))
				{
					Unite(alias, 0);
					mKills[alias] = (.)size;
					mDefs[alias] = cNone;
				}
			});
	}

	public override void Observe(MachineInstr inst, int count, int end)
	{
		FindPassed(inst);
		Prescan(inst, count);
		Scan(inst, count);
		for (int register = 1; register < mNumRegisters; register++)
		{
			// Nothing is known any more about how far the live ranges go, as the instructions below have been scheduled.
			if (IsLive((.)register))
				Unite((.)register, 0);
			else if ((mDefs[register] < (uint32)end) && (mDefs[register] >= (uint32)count))
				mDefs[register] = (.)count;
		}
	}

	static bool IsImplicitDefAndUse(MachineInstr inst, MachineOperand operand)
	{
		if (!operand.IsImplicit)
			return false;
		let other = operand.IsDef ? inst.FindUse(operand.Reg, null, true) : inst.FindDef(operand.Reg, null);
		return (other >= 0) && inst[other].IsImplicit;
	}

	void FindPassed(MachineInstr inst)
	{
		mPassed.Clear();
		for (int i < inst.NumOperands)
		{
			let operand = inst[i];
			if (!operand.IsReg || !operand.Reg.IsValid || !((operand.IsDef && inst.IsRegTiedToUse(i)) || IsImplicitDefAndUse(inst, operand)))
				continue;
			mPassed.Add(operand.Reg.Physical);
			for (let part in mRegisterInfo.SubRegs(operand.Reg.Physical))
				mPassed.Add(part);
		}
	}

	/// The register is needed until here, unless it is live already.
	void HandleLastUse(MCRegister register, uint32 index)
	{
		for (let outer in mRegisterInfo.SuperRegs(register))
		{
			if (IsLive(outer))
				return;
		}
		if (IsLive(register))
			return;
		void Start(MCRegister part)
		{
			mKills[part] = index;
			mDefs[part] = cNone;
			mReferences[part].Clear();
			LeaveGroup(part);
		}
		Start(register);
		for (let part in mRegisterInfo.SubRegs(register))
		{
			if (!IsLive(part))
				Start(part);
		}
	}

	void AddReference(MachineInstr inst, int operand)
	{
		let regClass = (operand < inst.mDesc.NumOperands) ? mInstrInfo.GetRegClass(inst.mDesc, operand) : null;
		mReferences[inst[operand].Reg.Physical].Add(.() { mOperand = &inst[operand], mClass = regClass });
	}

	/// Before the choice of registers to rename in the instruction.
	void Prescan(MachineInstr inst, int count)
	{
		// The value of a dead definition must not be taken for the one that is defined above.
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.IsDef && operand.Reg.IsValid)
				HandleLastUse(operand.Reg.Physical, (.)count + 1);
		}
		let isSpecial = inst.IsCall || inst.HasExtraDefRegAllocReq || mInstrInfo.IsPredicated(inst) || inst.IsInlineAsm;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsValid)
				continue;
			let register = operand.Reg.Physical;
			if (isSpecial)
				Unite(register, 0);
			// The instruction defines a part of these.
			for (let alias in mRegisterInfo.Aliases(register))
			{
				if ((alias != register) && IsLive(alias))
					Unite(register, alias);
			}
			AddReference(inst, i);
		}
		if (inst.IsKill)
			return;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsValid || mPassed.Contains(operand.Reg.Physical))
				continue;
			let register = operand.Reg.Physical;
			for (let alias in mRegisterInfo.Aliases(register))
			{
				// A live register that contains this one is not defined as a whole.
				if (!mRegisterInfo.IsSuperRegister(register, alias) || !IsLive(alias))
					mDefs[alias] = (.)count;
			}
		}
	}

	/// Goes above the instruction.
	void Scan(MachineInstr inst, int count)
	{
		let isSpecial = inst.IsCall || inst.HasExtraSrcRegAllocReq || mInstrInfo.IsPredicated(inst) || inst.IsInlineAsm;
		for (int i < inst.NumOperands)
		{
			let operand = ref inst[i];
			if (!operand.IsReg || !operand.IsUse || !operand.Reg.IsValid)
				continue;
			HandleLastUse(operand.Reg.Physical, (.)count);
			if (isSpecial)
				Unite(operand.Reg.Physical, 0);
			AddReference(inst, i);
		}
		if (!inst.IsKill)
			return;
		MCRegister first = 0;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (first != 0)
				Unite(first, operand.Reg.Physical);
			else
				first = operand.Reg.Physical;
		}
	}

	// Renaming

	/// The registers that all references allow.
	void GetCandidates(MCRegister register, BitVector candidates)
	{
		bool isFirst = true;
		for (let reference in mReferences[register])
		{
			if (reference.mClass == null)
				continue;
			let allowed = scope BitVector();
			mRegisterInfo.GetAllocatableSet(mFunc, allowed, reference.mClass);
			if (isFirst)
				candidates.Add(allowed);
			else
			{
				for (int i < candidates.Count)
				{
					if (!allowed[i])
						candidates.Remove(i);
				}
			}
			isFirst = false;
		}
	}

	bool CanRename(MCRegister register, MCRegister replacement)
	{
		// It must be dead at the last use of the register, and stay so until then.
		for (let alias in mRegisterInfo.Aliases(replacement))
		{
			if (IsLive(alias) || (mKills[register] > mDefs[alias]))
				return false;
		}
		for (let reference in mReferences[register])
		{
			let inst = reference.mOperand.mParent;
			let def = inst.FindDef(replacement, mRegisterInfo, false, true);
			if ((def >= 0) && inst[def].IsEarlyClobber)
				return false;
			if (reference.mOperand.IsDef && reference.mOperand.IsEarlyClobber && inst.ReadsRegister(replacement, mRegisterInfo))
				return false;
		}
		return true;
	}

	/// Finds other registers for the whole group of one, in a different order each time.
	bool FindFree(MCRegister register, uint32 group, Dictionary<TargetRegisterClass, int> places, List<(MCRegister mOld, MCRegister mNew)> replacements)
	{
		let members = scope List<MCRegister>();
		for (int i < mNumRegisters)
		{
			if ((GetGroup((.)i) == group) && !mReferences[i].IsEmpty)
				members.Add((.)i);
		}
		if (members.IsEmpty)
			return false;
		for (let member in members)
		{
			if ((member != register) && !mRegisterInfo.IsSubRegister(register, member))
				return false;
		}
		let candidates = scope List<BitVector>();
		defer { ClearAndDeleteItems!(candidates); }
		for (let member in members)
			GetCandidates(member, candidates.Add(.. new .()));

		let regClass = mRegisterInfo.GetMinimalClass(register);
		let order = mClassInfo.GetOrder(regClass);
		if (order.IsEmpty)
			return false;
		places.TryAdd(regClass, order.Length);
		let start = places[regClass];
		let end = (start == order.Length) ? 0 : start;
		var place = start;
		repeat
		{
			if (place == 0)
				place = order.Length;
			place--;
			let candidate = order[place];
			if (!mFunc.mRegInfo.IsAllocatable(candidate) || (candidate == register))
				continue;
			replacements.Clear();
			for (int i < members.Count)
			{
				let member = members[i];
				MCRegister replacement = candidate;
				if (member != register)
				{
					let index = mRegisterInfo.GetSubRegIndex(register, member);
					replacement = (index != 0) ? mRegisterInfo.GetSubReg(candidate, index) : 0;
				}
				if (!candidates[i][replacement] || !CanRename(member, replacement))
					break;
				replacements.Add((member, replacement));
			}
			if (replacements.Count < members.Count)
				continue;
			places[regClass] = place;
			return true;
		}
		while (place != end);
		return false;
	}

	/// The unit from which the longest path to this one comes, or null.
	static SUnit GetCriticalPred(SUnit unit)
	{
		SUnit result = null;
		int32 depth = 0;
		for (let pred in unit.mPreds)
		{
			let total = pred.mUnit.Depth + pred.mLatency;
			if ((depth < total) || ((depth == total) && (pred.mKind == .Anti)))
			{
				depth = total;
				result = pred.mUnit;
			}
		}
		return result;
	}

	/// Whether it is any use to break the dependency.
	bool IsWorthBreaking(SUnit unit, SDep edge, bool isCritical)
	{
		let register = edge.Register.Physical;
		if (!mFunc.mRegInfo.IsAllocatable(register) || (!isCritical && mCriticalOnly[register]) || mPassed.Contains(register))
			return false;
		let def = unit.mInstr.FindDef(register, null);
		if ((def < 0) || unit.mInstr[def].IsImplicit)
			return false;
		// It is in vain if there are other reasons to wait for the same instruction, or if the old value is needed.
		for (let pred in unit.mPreds)
		{
			if (pred.mUnit == edge.mUnit)
			{
				if ((pred.mKind != .Anti) || (pred.Register != register))
					return false;
			}
			else if ((pred.mKind == .Data) && (pred.Register == register))
				return false;
		}
		return true;
	}

	public override bool Break(ScheduleDAGInstrs graph, int end, List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues)
	{
		if (graph.mUnits.IsEmpty)
			return false;
		SUnit critical = null;
		if (mHasCriticalOnly)
		{
			for (let unit in graph.mUnits)
			{
				if ((critical == null) || (unit.Depth + unit.mLatency > critical.Depth + critical.mLatency))
					critical = unit;
			}
		}
		// By class: the place in its order where the search goes on.
		let places = scope Dictionary<TargetRegisterClass, int>();
		let edges = scope List<SDep>();
		let replacements = scope List<(MCRegister mOld, MCRegister mNew)>();
		bool hasChanged = false;
		int count = end - 1;
		for (var position = graph.mRegionEnd; position != graph.mRegionBegin; count--)
		{
			let inst = graph.mBlock.GetPrevious(position);
			position = inst;
			if (inst.IsDebugInstr)
				continue;
			FindPassed(inst);
			Prescan(inst, count);
			let unit = graph.GetUnit(inst);
			let isCritical = !mHasCriticalOnly || (unit == critical);
			if (mHasCriticalOnly && isCritical)
				critical = GetCriticalPred(critical);
			edges.Clear();
			// Kills only make groups.
			if ((unit != null) && !inst.IsKill)
			{
				Edges: for (let pred in unit.mPreds)
				{
					if ((pred.mKind != .Anti) && (pred.mKind != .Output))
						continue;
					for (let other in edges)
					{
						if (other.Register == pred.Register)
							continue Edges;
					}
					edges.Add(pred);
				}
			}
			for (let edge in edges)
			{
				if (!IsWorthBreaking(unit, edge, isCritical))
					continue;
				let group = GetGroup(edge.Register.Physical);
				if ((group == 0) || !FindFree(edge.Register.Physical, group, places, replacements))
					continue;
				for (let (old, replacement) in replacements)
					Rename(graph, edge.Register.Physical, old, replacement, debugValues);
				hasChanged = true;
			}
			Scan(inst, count);
		}
		return hasChanged;
	}

	void Rename(ScheduleDAGInstrs graph, MCRegister groupRegister, MCRegister old, MCRegister replacement, List<(MachineInstr mValue, MachineInstr mPrevious)> debugValues)
	{
		for (let reference in mReferences[old])
		{
			reference.mOperand.Reg = replacement;
			if (graph.GetUnit(reference.mOperand.mParent) != null)
				UpdateDebugValues(debugValues, reference.mOperand.mParent, groupRegister, replacement);
		}
		Unite(replacement, 0);
		mReferences[replacement].Clear();
		mDefs[replacement] = mDefs[old];
		mKills[replacement] = mKills[old];
		Unite(old, 0);
		mReferences[old].Clear();
		mDefs[old] = mKills[old];
		mKills[old] = cNone;
	}
}
