// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/CanonicalizeFreezeInLoops.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// Canonicalizes freeze instructions in a loop by pushing them out to the preheader, which helps scalar evolution to analyze
/// expressions.
///
///   loop:
///     i = phi init, i.next
///     i.next = add nsw i, 1
///     i.next.fr = freeze i.next // push this out of this loop
///     use(i.next.fr)
///     br i1 (i.next <= N), loop, exit
class CanonicalizeFreezeInLoopsPass : LoopPass
{
	class FrozenPhi
	{
		/// A freeze instruction that uses an induction phi
		public Instruction mFreeze;
		/// The induction phi, step instruction, the operand idx of StepInst which is
		/// a step value
		public PHINode mPhi;
		public Instruction mStep;
		public int mStepOperand;
	}

	/// Can freeze instruction be pushed into operands of I?
	/// In order to do this, I should not create a poison after I's flags are
	/// stripped.
	static bool CanHandle(Instruction inst) => (inst.mOpcode == .Add) || (inst.mOpcode == .Sub) || (inst.mOpcode == .Mul);

	/// The instruction that steps an integer induction. Null for others.
	static Instruction GetInductionStep(PHINode phi, Loop loop, ScalarEvolution evolution)
	{
		if (!phi.mType.IsInteger)
			return null;
		let recurrence = evolution.GetSCEV(phi) as SCEVAddRecExpr;
		if ((recurrence == null) || !recurrence.IsAffine || (recurrence.mLoop != loop))
			return null;
		let step = phi.GetValueFor(loop.Latch) as Instruction;
		return ((step != null) && step.mOpcode.IsBinaryOp) ? step : null;
	}

	/// Replaces an operand by its frozen value and lets scalar evolution forget the user. The freeze is placed in the
	/// preheader.
	static void FreezeOperand(Use* use, Loop loop, LoopPassContext context)
	{
		let user = (Instruction)use.mUser;
		let value = use.mValue;
		if (ValueTracking.IsGuaranteedNotToBeUndefOrPoison(value, null, user, context.mTree))
			return;
		let freeze = new Instruction(.Freeze, value.mType, value);
		freeze.InsertBefore(loop.Preheader.Terminator);
		freeze.SetName(scope $"{value.Name}.frozen");
		use.Set(freeze);
		context.mEvolution.ForgetValue(user);
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		// The loop should be in LoopSimplify form.
		if (!loop.IsSimplifyForm)
			return false;
		let evolution = context.mEvolution;

		let candidates = scope List<FrozenPhi>();
		defer { ClearAndDeleteItems!(candidates); }
		let known = scope HashSet<Instruction>();
		for (var inst = loop.Header.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			let step = GetInductionStep(phi, loop, evolution);
			// The stepping instruction may have unknown form.
			if ((step == null) || !CanHandle(step))
				continue;
			let stepOperand = (step.GetOperand(0) == phi) ? 1 : 0;
			// If the step value is inside the loop, freezing it would introduce another freeze into the loop.
			let stepValue = step.GetOperand(stepOperand) as Instruction;
			if ((stepValue != null) && loop.Contains(stepValue.mParent))
				continue;

			void Visit(Value value)
			{
				for (let use in value.Uses)
				{
					let freeze = use.mUser as Instruction;
					if ((freeze != null) && (freeze.mOpcode == .Freeze) && known.Add(freeze))
						candidates.Add(new .() { mFreeze = freeze, mPhi = phi, mStep = step, mStepOperand = stepOperand });
				}
			}
			Visit(phi);
			Visit(step);
		}
		if (candidates.IsEmpty)
			return false;

		let processed = scope HashSet<PHINode>();
		for (let info in candidates)
		{
			let phi = info.mPhi;
			if (!processed.Add(phi))
				continue;
			let step = info.mStep;
			// Drop flags from the step instruction.
			if (!ValueTracking.IsGuaranteedNotToBeUndefOrPoison(step, null, step, context.mTree))
			{
				step.DropPoisonGeneratingFlags();
				evolution.ForgetValue(step);
			}
			FreezeOperand(&step.mOperands[info.mStepOperand], loop, context);
			FreezeOperand(&phi.mOperands[(phi.GetIncomingValue(0) == step) ? 2 : 0], loop, context);
		}

		// Finally, remove the old freeze instructions.
		for (let info in candidates)
		{
			evolution.ForgetValue(info.mFreeze);
			info.mFreeze.ReplaceAllUsesWith(info.mFreeze.GetOperand(0));
			info.mFreeze.EraseFromParent();
		}
		return true;
	}
}
