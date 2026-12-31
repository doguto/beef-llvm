// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ImplicitNullChecks.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Turns explicit null checks of the form
///
///   test %r10, %r10
///   je throw_npe
///   movl (%r10), %esi
///
/// to
///
///   faulting_load_op("movl (%r10), %esi", throw_npe)
///
/// With the help of a runtime that understands the fault map section, this implements null checks without a test and a branch.
class ImplicitNullChecks
{
	/// In bytes, of the target.
	public static int sPageSize = 4096;
	/// The most instructions to consider hoisting loads over (the algorithm is quadratic over this number).
	public static int sMaxInstructions = 8;

	enum Suitability
	{
		case Suitable, Unsuitable, Impossible;
	}

	enum Aliasing
	{
		case NoAlias, MayAlias, WillAliasEverything;
	}

	/// Represents one null check that can be made implicit.
	struct NullCheck
	{
		/// The memory operation the null check can be folded into.
		public MachineInstr mMemory;
		/// The instruction actually doing the null check (Ptr != 0).
		public MachineInstr mCheck;
		/// The block the check resides in.
		public MachineBasicBlock mBlock;
		public MachineBasicBlock mNotNull, mNull;
		/// If this is non-null, then mMemory has a dependency on this instruction, which needs to be hoisted to execute before.
		public MachineInstr mDependency;
	}

	MachineFunction mFunc;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	AAResults mAliases;

	/// What the pipeline does, where an option has to ask for the pass.
	public static void RunIfEnabled(MachineFunction func, MachinePassManager manager)
	{
		if (func.TargetMachine.mOptions.mEnableImplicitNullChecks)
			Run(func, manager);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let pass = scope ImplicitNullChecks();
		pass.mFunc = func;
		pass.mInstrInfo = func.mInstrInfo;
		pass.mRegisterInfo = func.mRegisterInfo;
		pass.mAliases = manager.Aliases;
		let checks = scope List<NullCheck>();
		for (let block in func.Blocks)
			pass.Analyze(block, checks);
		for (let check in checks)
			pass.Rewrite(check);
	}

	/// Whether FindDependence can process the instruction.
	static bool CanHandle(MachineInstr inst)
	{
		if (inst.IsCall || inst.MayRaiseFPException || inst.HasUnmodeledSideEffects)
			return false;
		for (let memory in inst.MemOperands)
		{
			if (!memory.IsUnordered)
				return false;
		}
		return true;
	}

	/// Whether two instructions do not have any dependences between them, and can be re-ordered without changing program semantics.
	bool CanReorder(MachineInstr a, MachineInstr b)
	{
		for (let first in ref a.mOperands)
		{
			if (!first.IsReg || !first.Reg.IsValid)
				continue;
			for (let second in ref b.mOperands)
			{
				if (second.IsReg && second.Reg.IsValid && (first.IsDef || second.IsDef) && mRegisterInfo.Overlap(first.Reg, second.Reg))
					return false;
			}
		}
		return true;
	}

	/// Whether inst can go before the instructions with at most one dependency, which has the index dependence, or -1 if there is none.
	bool FindDependence(MachineInstr inst, Span<MachineInstr> instructions, out int dependence)
	{
		dependence = -1;
		for (int i < instructions.Length)
		{
			if (CanReorder(instructions[i], inst))
				continue;
			// We found two dependencies, so bail out.
			if (dependence >= 0)
				return false;
			dependence = i;
		}
		return true;
	}

	/// Whether the memory operation of inst aliases with that of previous.
	Aliasing GetAliasing(MachineInstr inst, MachineInstr previous)
	{
		// If it is not memory access, skip the check. Loads do not matter to each other.
		if (!previous.MayLoadOrStore || !(inst.MayStore || previous.MayStore))
			return .NoAlias;
		// We lost info, conservatively alias. If it was store then no sense to continue because we won't be able to check against it further.
		if (inst.MemOperands.IsEmpty)
			return inst.MayStore ? .WillAliasEverything : .MayAlias;
		if (previous.MemOperands.IsEmpty)
			return previous.MayStore ? .WillAliasEverything : .MayAlias;
		for (let first in inst.MemOperands)
		{
			for (let second in previous.MemOperands)
			{
				if (second.mPointer.mPseudo != null)
				{
					if (second.mPointer.mPseudo.MayAlias(mFunc))
						return .MayAlias;
				}
				else if ((first.mPointer.mValue == null) || (second.mPointer.mValue == null) ||
					!mAliases.IsNoAlias(MemoryLocation.GetAfter(first.mPointer.mValue, first.mAAInfo), MemoryLocation.GetAfter(second.mPointer.mValue, second.mAAInfo)))
					return .MayAlias;
			}
		}
		return .NoAlias;
	}

	/// Adds register * scale to the displacement if the register has a known value.
	bool AddConstant(MachineInstr inst, Register register, int64 scale, ref int64 displacement)
	{
		// The register can be missing. Consider `movq 8(,%rdi,8), %rax`, which has no base.
		if (!register.IsValid)
			return false;
		var definition = inst.PrevBundle;
		while ((definition != null) && !definition.ModifiesRegister(register, mRegisterInfo))
			definition = definition.PrevBundle;
		int64 value = 0;
		if ((definition == null) || !mInstrInfo.GetConstantDefinedInRegister(definition, register, out value))
			return false;
		let size = mRegisterInfo.GetRegSizeInBits(register, mFunc.mRegInfo);
		let product = APInt(size, (.)value, true).SMulOv(APInt(size, (.)scale), let overflows);
		if (overflows)
			return false;
		let sum = product.SExtValue + displacement;
		if ((product.SExtValue < 0) == (displacement < 0) && ((sum < 0) != (displacement < 0)))
			return false;
		displacement = sum;
		return true;
	}

	/// Whether a memory operation can be used to implicitly null check the pointer. previous has the instructions since the explicit check.
	Suitability GetSuitability(MachineInstr inst, Register pointer, List<MachineInstr> previous)
	{
		// Implementation restriction for faulting_op insertion
		if ((inst.mDesc.mNumDefs > 1) || !inst.MayLoadOrStore || inst.IsPredicable)
			return .Unsuitable;
		if (!mInstrInfo.GetAddressOfMemoryOp(inst, let baseReg, let scaled, let scale, var displacement))
			return .Unsuitable;
		// We need the base of the memory instruction to be same as the register where the null check is performed.
		if ((baseReg != pointer) && (scaled != pointer))
			return .Unsuitable;
		let size = mRegisterInfo.GetRegSizeInBits(pointer, mFunc.mRegInfo);
		if ((baseReg.IsValid && (mRegisterInfo.GetRegSizeInBits(baseReg, mFunc.mRegInfo) != size)) ||
			(scaled.IsValid && (mRegisterInfo.GetRegSizeInBits(scaled, mFunc.mRegInfo) != size)))
			return .Unsuitable;
		// If a register used in the address is constant, fold it's effect into the displacement for ease of analysis.
		let isBaseConstant = AddConstant(inst, baseReg, 1, ref displacement);
		let isScaledConstant = AddConstant(inst, scaled, scale, ref displacement);
		// The register which is not null checked should be part of the displacement calculation, otherwise we do not know whether the displacement is made up by some
		// symbolic values. We do not want to incorrectly assume that the load falls in the zeroth faulting page in the "sane offset check" below.
		if ((baseReg.IsValid && (baseReg != pointer) && !isBaseConstant) || (scaled.IsValid && (scaled != pointer) && !isScaledConstant))
			return .Unsuitable;
		// We want the mem access to be issued at a sane offset from the pointer, so that if it is null then the access reliably page faults.
		if ((displacement <= -sPageSize) || (displacement >= sPageSize))
			return .Unsuitable;
		// Finally, check whether the current memory access aliases with previous one.
		for (let other in previous)
		{
			switch (GetAliasing(inst, other))
			{
			case .WillAliasEverything: return .Impossible;
			case .MayAlias: return .Unsuitable;
			case .NoAlias:
			}
		}
		return .Suitable;
	}

	/// Make sure that we won't clobber any live ins to the sibling block by hoisting the dependency. This restriction does not apply to the faulting load because in
	/// case the pointer loaded from is in the null page, the load will not semantically execute, and affect machine state.
	bool ClobbersLiveIns(MachineInstr dependency, MachineBasicBlock nullBlock)
	{
		for (let operand in ref dependency.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			for (let alias in mRegisterInfo.Aliases(operand.Reg.Physical))
			{
				if (nullBlock.IsLiveIn(alias))
					return true;
			}
		}
		return false;
	}

	/// Whether the instruction can go before those seen. dependency is what has to go there too, or null.
	bool CanHoist(MachineInstr inst, List<MachineInstr> seen, MachineBasicBlock nullBlock, out MachineInstr dependency)
	{
		dependency = null;
		if (!FindDependence(inst, seen, let index))
			return false;
		if (index < 0)
			return true;
		// We don't want to reason about speculating loads. We also do not want to hoist stores because it might change the memory while inst may fault.
		let candidate = seen[index];
		if (candidate.MayLoadOrStore || ClobbersLiveIns(candidate, nullBlock))
			return false;
		if (!FindDependence(candidate, ((Span<MachineInstr>)seen).Slice(0, index), let other) || (other >= 0))
			return false;
		dependency = candidate;
		return true;
	}

	/// Checks if the terminating branch can be turned into an implicit null check. If yes, adds a description of it.
	void Analyze(MachineBasicBlock block, List<NullCheck> checks)
	{
		if (block.mSource?.Terminator.GetMetadata((.)MDKind.MakeImplicit) == null)
			return;
		if (mInstrInfo.AnalyzeBranchPredicate(block, let predicate, true))
			return;
		// Is the predicate comparing an integer to zero?
		if (!predicate.mLeft.IsReg || !predicate.mRight.IsImm || (predicate.mRight.Imm != 0) || (predicate.mPredicate == .Invalid))
			return;
		// If there is a separate condition generation instruction, we chose not to transform unless we can remove both condition and consuming branch.
		if ((predicate.mConditionDef != null) && !predicate.mIsSingleUse)
			return;
		let isNotEqual = predicate.mPredicate == .NotEqual;
		let notNull = isNotEqual ? predicate.mTrue : predicate.mFalse;
		let nullBlock = isNotEqual ? predicate.mFalse : predicate.mTrue;
		// We handle the simplest case for now. We can potentially do better by using the machine dominator tree.
		if (notNull.mPredecessors.Count != 1)
			return;
		let pointer = predicate.mLeft.Reg;
		if (predicate.mConditionDef != null)
		{
			// We must ensure that there are no instructions between the 'test' and conditional jump that modify the pointer.
			for (var inst = block.LastBundle; inst != predicate.mConditionDef; inst = inst.PrevBundle)
			{
				if (inst.ModifiesRegister(pointer, mRegisterInfo))
					return;
			}
		}
		// To see why hoisting a load to the check is legal, consider the two possibilities:
		//
		//  1. The pointer is null: since we constrain the offset to be less than the page size, the load instruction dereferences the null page, causing a
		//     segmentation fault.
		//
		//  2. It is not null: in this case we know that the load cannot fault, as otherwise the load would've faulted in the original program too and the original
		//     program would've been undefined.
		//
		// This reasoning cannot be extended to justify hoisting through arbitrary control flow.
		let seen = scope List<MachineInstr>();
		for (var inst = notNull.mFirst; inst != null; inst = inst.NextBundle)
		{
			if (!CanHandle(inst) || (seen.Count >= sMaxInstructions))
				return;
			let suitability = GetSuitability(inst, pointer, seen);
			if (suitability == .Impossible)
				return;
			if (suitability == .Suitable)
			{
				if (CanHoist(inst, seen, nullBlock, let dependency))
				{
					NullCheck check = ?;
					check.mMemory = inst;
					check.mCheck = predicate.mConditionDef;
					check.mBlock = block;
					check.mNotNull = notNull;
					check.mNull = nullBlock;
					check.mDependency = dependency;
					checks.Add(check);
					return;
				}
			}
			// If the pointer gets another value in a way that changes it if it was null, then we cannot move further.
			if (!mInstrInfo.PreservesZeroValueInRegister(inst, pointer, mRegisterInfo))
				return;
			seen.Add(inst);
		}
	}

	/// Wraps an instruction into one that does the same load or store (defining the same register), and branches to the handler if the access faults.
	MachineInstr InsertFaulting(MachineInstr inst, MachineBasicBlock block, MachineBasicBlock handler)
	{
		let hasDef = inst.mDesc.mNumDefs != 0;
		let kind = inst.MayLoad ? (inst.MayStore ? FaultMaps.Kind.LoadStore : FaultMaps.Kind.Load) : FaultMaps.Kind.Store;
		let result = mFunc.Build(block, null, TargetOpcode.FAULTING_OP).Def(hasDef ? inst[0].Reg : .None).Imm(kind.Underlying).Block(handler).Imm(inst.Opcode);
		for (int i = hasDef ? 1 : 0; i < inst.NumOperands; i++)
		{
			var operand = inst[i];
			if (operand.IsReg)
			{
				if (operand.IsUse)
					operand.IsKill = false;
				else
					operand.IsDead = false;
			}
			result.Add(operand);
		}
		result.CloneMemOperands(inst);
		return result;
	}

	void Rewrite(NullCheck check)
	{
		// Remove the conditional branch dependent on the null check.
		mInstrInfo.RemoveBranch(check.mBlock);
		let dependency = check.mDependency;
		if (dependency != null)
			check.mBlock.Insert(dependency.RemoveFromParent(), null);
		// Insert a faulting instruction where the conditional branch was originally. We do not touch the successors list for any basic block since we haven't changed
		// control flow, we've just made it implicit.
		let faulting = InsertFaulting(check.mMemory, check.mBlock, check.mNull);
		// Now the values defined by the operation, if any, are live-in of its block. It may define implicit-defs alongside the value.
		let block = check.mMemory.mParent;
		for (let operand in ref faulting.mOperands)
		{
			if (operand.IsReg && operand.IsDef && operand.Reg.IsValid && !block.IsLiveIn(operand.Reg.Physical))
				block.AddLiveIn(operand.Reg.Physical);
		}
		if (dependency != null)
		{
			for (let operand in ref dependency.mOperands)
			{
				if (operand.IsReg && operand.IsDef && operand.Reg.IsValid && !operand.IsDead && !check.mNotNull.IsLiveIn(operand.Reg.Physical))
					check.mNotNull.AddLiveIn(operand.Reg.Physical);
			}
		}
		check.mMemory.Erase();
		check.mCheck?.Erase();
		// Insert an *unconditional* branch to not-null successor - we expect block placement to remove fallthroughs later.
		mInstrInfo.InsertBranch(check.mBlock, check.mNotNull, null, .(), null);
	}
}
