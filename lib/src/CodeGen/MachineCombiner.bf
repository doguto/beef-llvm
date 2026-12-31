// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineCombiner.cpp
// Port of llvm/include/llvm/CodeGen/MachineCombinerPattern.h
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Replaces instructions by others with the same result if that makes the path through the function shorter that they are on. What X86 has no use for is left out:
/// inverse operations, chains of accumulators, patterns that reduce register pressure or always pay off, and those with fewer instructions.
class MachineCombiner
{
	/// Blocks with more instructions than this only get the depths updated that are below a change.
	const int cIncrementalLimit = 500;

	readonly MachinePassManager mManager;
	readonly TargetInstrInfo mInstrInfo;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetSchedModel mModel ~ delete _;
	readonly MachineTraceMetrics mTraces ~ delete _;

	this(MachineFunction func, MachinePassManager manager)
	{
		mManager = manager;
		mInstrInfo = func.mInstrInfo;
		mRegisterInfo = func.mRegisterInfo;
		mRegInfo = func.mRegInfo;
		mModel = new .(func.mSubtarget);
		mTraces = new .(func, manager.Loops, mModel);
	}

	/// Whether the instruction, which can be a copy that will be coalesced, takes no time.
	bool IsTransient(MachineInstr inst)
	{
		if (!inst.IsCopy)
			return inst.IsTransient;
		let dest = inst[0].Reg;
		let source = inst[1].Reg;
		if (!inst.IsFullCopy)
		{
			return (inst[0].SubReg == 0) && source.IsVirtual && dest.IsVirtual &&
				(mRegisterInfo.GetMatchingSuperRegClass(mRegInfo.GetClass(source), mRegInfo.GetClass(dest), inst[1].SubReg) != null);
		}
		if (source.IsPhysical && dest.IsPhysical)
			return source == dest;
		if (source.IsVirtual && dest.IsVirtual)
		{
			let from = mRegInfo.GetClass(source);
			let to = mRegInfo.GetClass(dest);
			return from.HasSuperClassEq(to) || from.HasSubClassEq(to);
		}
		return source.IsVirtual ? mRegInfo.GetClass(source).Contains(dest.Physical) : mRegInfo.GetClass(dest).Contains(source.Physical);
	}

	/// When the last one of new instructions can start.
	uint32 GetDepth(List<MachineInstr> added)
	{
		let depths = scope List<uint32>();
		for (let inst in added)
		{
			uint32 depth = 0;
			for (int i < inst.NumOperands)
			{
				let operand = ref inst[i];
				if (!operand.IsUse || !operand.Reg.IsVirtual)
					continue;
				let register = operand.Reg;
				uint32 start = 0;
				var isTransient = false;
				MachineInstr def = null;
				for (int j < depths.Count)
				{
					if (added[j].FindDef(register, null) >= 0)
					{
						def = added[j];
						start = depths[j];
					}
				}
				if (def == null)
				{
					def = mRegInfo.GetUniqueDef(register);
					if (def == null)
						continue;
					start = mTraces.GetCycles(def).mDepth;
					isTransient = IsTransient(def);
				}
				if (!isTransient)
					start += (.)mModel.GetOperandLatency(def, def.FindDef(register, null), inst, inst.FindUse(register, null));
				depth = Math.Max(depth, start);
			}
			depths.Add(depth);
		}
		return depths.Back;
	}

	bool ImprovesPath(MachineInstr root, List<MachineInstr> added, MachineCombinerPattern pattern, bool isSlackAccurate)
	{
		let newDepth = GetDepth(added);
		let oldDepth = mTraces.GetCycles(root).mDepth;
		if (pattern.IsReassociation)
			return newDepth < oldDepth;
		return newDepth + (uint32)mModel.GetLatency(added.Back) <=
			oldDepth + (uint32)mModel.GetLatency(root) &+ (isSlackAccurate ? mTraces.GetSlack(root) : 0);
	}

	bool KeepsResourceLength(MachineBasicBlock block, List<MachineInstr> added, List<MachineInstr> removed) => !mModel.mModel.HasClasses ||
		(mTraces.GetResourceLength(block, added, removed) <= mTraces.GetResourceLength(block));

	static bool IsLarge(MachineBasicBlock block)
	{
		int count = 0;
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			if (++count > cIncrementalLimit)
				return true;
		}
		return false;
	}

	void CombineBlock(MachineBasicBlock block)
	{
		bool isIncremental = false;
		let isForSize = block.ShouldOptimizeForSize(mManager.ProfileFrequencies);
		// Depths are up to date above this one.
		MachineInstr upToDate = null;
		let units = scope MachineTraceMetrics.Units();
		let patterns = scope List<MachineCombinerPattern>();
		let added = scope List<MachineInstr>();
		let removed = scope List<MachineInstr>();
		MachineInstr next;
		for (var root = block.mFirst; root != null; root = next)
		{
			next = root.NextBundle;
			patterns.Clear();
			mInstrInfo.GetCombinerPatterns(root, patterns);
			for (let pattern in patterns)
			{
				added.Clear();
				removed.Clear();
				mInstrInfo.GenerateAlternative(root, pattern, added, removed);
				if (added.IsEmpty)
					continue;
				if (isIncremental && (upToDate != next))
				{
					mTraces.UpdateDepths(upToDate, next, units);
					upToDate = next;
				}
				mTraces.Compute(block);
				if (!(isForSize && (added.Count < removed.Count)) &&
					(!ImprovesPath(root, added, pattern, !isIncremental) || !KeepsResourceLength(block, added, removed)))
				{
					for (let inst in added)
						delete inst;
					continue;
				}
				if (isIncremental || IsLarge(block))
				{
					isIncremental = true;
					upToDate = next;
				}
				for (let inst in added)
					block.Insert(inst, root);
				for (let inst in removed)
				{
					let ended = scope List<uint16>();
					for (let (unit, state) in units)
					{
						if (state.mInst == inst)
							ended.Add(unit);
					}
					for (let unit in ended)
						units.Remove(unit);
					block.Erase(inst);
				}
				if (isIncremental)
				{
					for (let inst in added)
						mTraces.UpdateDepth(block, inst, units);
				}
				else
					mTraces.Invalidate(block);
				break;
			}
		}
		if (isIncremental)
			mTraces.Invalidate(block, true);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.mInstrInfo.UsesMachineCombiner)
			return;
		let combiner = scope MachineCombiner(func, manager);
		for (let block in func.Blocks)
			combiner.CombineBlock(block);
	}
}

/// What to do with an instruction and those that compute its operands. For a chain of two equal operations, the second of which is C = B op Y and the first
/// B = A op X, the name tells the order of the operands of each.
enum MachineCombinerPattern
{
	case AX_BY, AX_YB, XA_BY, XA_YB;
	/// Those of targets have numbers from this on.
	case FirstTarget;

	public bool IsReassociation => this < .FirstTarget;
}

extension TargetInstrInfo
{
	public virtual bool UsesMachineCombiner => false;
	public virtual bool IsAssociativeAndCommutative(MachineInstr inst) => false;

	/// Whether operations whose operands are computed by instructions can be put in another order. At least one of those must be in the block.
	public virtual bool HasReassociableOperands(MachineInstr inst, MachineBasicBlock block)
	{
		let regInfo = block.mFunc.mRegInfo;
		if (!inst[1].IsReg || !inst[1].Reg.IsVirtual || !inst[2].IsReg || !inst[2].Reg.IsVirtual)
			return false;
		let first = regInfo.GetUniqueDef(inst[1].Reg);
		let second = regInfo.GetUniqueDef(inst[2].Reg);
		return (first != null) && (second != null) && ((first.mParent == block) || (second.mParent == block));
	}

	/// The ways to replace an instruction, with the best one first.
	public virtual void GetCombinerPatterns(MachineInstr root, List<MachineCombinerPattern> patterns)
	{
		let block = root.mParent;
		if (!IsAssociativeAndCommutative(root) || !HasReassociableOperands(root, block))
			return;
		let regInfo = block.mFunc.mRegInfo;
		var previous = regInfo.GetUniqueDef(root[1].Reg);
		let second = regInfo.GetUniqueDef(root[2].Reg);
		let isCommuted = (previous.Opcode != root.Opcode) && (second.Opcode == root.Opcode);
		if (isCommuted)
			previous = second;
		if ((previous.Opcode != root.Opcode) || !IsAssociativeAndCommutative(previous) || !HasReassociableOperands(previous, block) ||
			!regInfo.HasOneUseNoDebug(previous[0].Reg))
			return;
		patterns.Add(isCommuted ? .AX_YB : .AX_BY);
		patterns.Add(isCommuted ? .XA_YB : .XA_BY);
	}

	/// Creates what replaces an instruction, without inserting it, and finds what is to be removed then. Adds nothing if the pattern does not work here.
	public virtual void GenerateAlternative(MachineInstr root, MachineCombinerPattern pattern, List<MachineInstr> added, List<MachineInstr> removed)
	{
		let func = root.Func;
		let regInfo = func.mRegInfo;
		let isAFirst = (pattern == .AX_BY) || (pattern == .AX_YB);
		let isBFirst = (pattern == .AX_BY) || (pattern == .XA_BY);
		let previous = regInfo.GetUniqueDef(root[isBFirst ? 1 : 2].Reg);
		if (previous.mParent != root.mParent)
			return;
		let a = previous[isAFirst ? 1 : 2];
		let x = previous[isAFirst ? 2 : 1];
		let y = root[isBFirst ? 2 : 1];

		let regClass = root.GetClassConstraint(0, this, func.mRegisterInfo);
		for (let register in Register[?](a.Reg, root[isBFirst ? 1 : 2].Reg, x.Reg, y.Reg, root[0].Reg))
		{
			if (register.IsVirtual)
				regInfo.ConstrainClass(register, regClass);
		}

		// C = A op (X op Y)
		let inner = regInfo.CreateVirtual(regClass);
		MachineInstr Create(MachineInstr original, Register dest, MachineOperand first, MachineOperand second)
		{
			let inst = new MachineInstr(Get(root.Opcode), false, original.mDebugLoc)..CopyMetadata(original);
			inst.Def(dest);
			for (let operand in MachineOperand[?](first, second))
				inst.Reg(operand.Reg, operand.IsKill ? .Kill : .None, operand.SubReg);
			inst.CopyImplicitOperands(original);
			inst.mFlags = root.mFlags & previous.mFlags & ~(MachineInstr.Flags)(.NoSWrap | .NoUWrap | .IsExact | .Disjoint);
			return inst;
		}
		added.Add(Create(previous, inner, isBFirst ? x : y, isBFirst ? y : x));
		let innerUse = MachineOperand.Reg(inner, .Kill);
		let result = Create(root, root[0].Reg, (pattern == .AX_BY) ? a : innerUse, (pattern == .AX_BY) ? innerUse : a);
		result.mDebugInstrNum = root.mDebugInstrNum;
		added.Add(result);
		removed.Add(previous);
		removed.Add(root);
	}
}
