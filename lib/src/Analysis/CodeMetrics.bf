// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CodeMetrics.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// Sums up what stands in the way of copying code, and its size.
struct CodeMetrics
{
	public enum ConvergenceKind
	{
		case None, Controlled, ExtendedLoop, Uncontrolled;
	}

	public bool mCannotDuplicate, mIsRecursive;
	public ConvergenceKind mConvergence;
	public int mNumCalls, mNumInlineCandidates;
	public InstructionCost mNumInsts;

	/// The loop is the one around the code, if there is one.
	public void Add(BasicBlock block, TargetTransformInfo target, HashSet<Value> ephemerals, bool prepareForLTO = false, Loop loop = null) mut
	{
		for (let inst in block.Instructions)
		{
			if (ephemerals.Contains(inst))
				continue;
			if (let call = inst as CallBase)
				AddCall(call, target, prepareForLTO, loop);
			if (inst.mType.IsToken && !IsConvergenceControl(inst) && inst.IsUsedOutsideOfBlock(block))
				mCannotDuplicate = true;
			mNumInsts += target.GetInstructionCost(inst, .CodeSize);
		}
		mCannotDuplicate |= block.Terminator.mOpcode == .IndirectBr;
	}

	void AddCall(CallBase call, TargetTransformInfo target, bool prepareForLTO, Loop loop) mut
	{
		if (let func = call.CalledFunction)
		{
			let isLowered = target.IsLoweredToCall(func);
			if (isLowered && !call.HasFnAttr(.NoInline) && (prepareForLTO || (func.mLinkage.IsLocal && func.HasOneUse)))
				mNumInlineCandidates++;
			mIsRecursive |= func == call.Func;
			if (isLowered)
				mNumCalls++;
		}
		else if (!(call.Callee is InlineAsm))
			mNumCalls++;
		mCannotDuplicate |= call.CannotDuplicate;
		if ((mConvergence > .Controlled) || !call.IsConvergent)
			return;
		if (!IsConvergenceControl(call) && !HasControlToken(call))
			mConvergence = .Uncontrolled;
		else
		{
			mConvergence = .Controlled;
			if ((loop == null) || !IsConvergenceControl(call))
				return;
			for (let use in call.Uses)
			{
				if (!loop.Contains(((Instruction)use.mUser).mParent))
					mConvergence = .ExtendedLoop;
			}
		}
	}

	public static bool HasControlToken(CallBase call)
	{
		if (call.mBundles == null)
			return false;
		for (let bundle in call.mBundles)
		{
			if (bundle.mTag == "convergencectrl")
				return true;
		}
		return false;
	}

	public static bool IsConvergenceControl(Instruction inst)
	{
		switch ((inst as CallBase)?.IntrinsicID)
		{
		case .ExperimentalConvergenceAnchor, .ExperimentalConvergenceEntry, .ExperimentalConvergenceLoop: return true;
		default: return false;
		}
	}

	/// Finds the values in the loop, or in the whole function without one, that are only computed for assumptions.
	public static void GetEphemeralValues(Loop loop, AssumptionCache assumptions, HashSet<Value> result)
	{
		let visited = scope HashSet<Value>();
		let work = scope List<Instruction>();
		void AddOperands(Instruction inst)
		{
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i) as Instruction;
				if ((operand != null) && visited.Add(operand) && !operand.MayHaveSideEffects && !operand.IsTerminator)
					work.Add(operand);
			}
		}
		for (let assume in assumptions.GetAssumptions(.. scope .()))
		{
			if (((loop == null) || loop.Contains(assume.mParent)) && result.Add(assume))
				AddOperands(assume);
		}
		for (int i = 0; i < work.Count; i++)
		{
			let inst = work[i];
			bool isEphemeral = true;
			for (let use in inst.Uses)
				isEphemeral &= (use.mUser is Instruction) && result.Contains((Instruction)use.mUser);
			if (!isEphemeral)
				continue;
			result.Add(inst);
			AddOperands(inst);
		}
	}
}
