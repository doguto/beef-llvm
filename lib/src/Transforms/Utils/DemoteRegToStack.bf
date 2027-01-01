// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/DemoteRegToStack.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Moves values from registers to the stack, so that the control flow can change without regard to them.
static class DemoteRegToStack
{
	static AllocaInst CreateSlot(Value value, IRFunction func, Instruction place)
	{
		let builder = scope FoldingBuilder(place ?? func.mFirst.mFirst);
		builder.SetInsertPoint(place ?? func.mFirst.mFirst, place == null);
		builder.mLocation = null;
		return builder.CreateAlloca(value.mType, func.DataLayout.mAllocaAddressSpace, null, scope $"{value.Name}.reg2mem");
	}

	static MemoryInst Reload(Value value, AllocaInst slot, bool isVolatile, Instruction before)
	{
		let builder = scope FoldingBuilder(before);
		builder.mLocation = null;
		return builder.CreateAlignedLoad(value.mType, slot, 0, isVolatile, scope $"{value.Name}.reload");
	}

	static void Store(Value value, AllocaInst slot, Instruction before, bool atHead = false)
	{
		let builder = scope FoldingBuilder(before);
		builder.SetInsertPoint(before, atHead);
		builder.mLocation = null;
		builder.CreateStore(value, slot);
	}

	/// The first place from an instruction on that is not between PHI nodes or in front of a landingpad.
	static Instruction SkipStart(Instruction start)
	{
		var place = start;
		while (((place is PHINode) || place.IsEHPad) && (place.mOpcode != .CatchSwitch))
			place = place.mNext;
		return place;
	}

	/// This function takes a virtual register computed by an Instruction and replaces it with a slot in the stack frame, allocated via alloca. It returns
	/// the slot, or null if the value had no use and is gone.
	public static AllocaInst Demote(Instruction inst, bool volatileLoads = false, Instruction allocaPoint = null)
	{
		if (!inst.HasUses)
		{
			inst.EraseFromParent();
			return null;
		}
		let slot = CreateSlot(inst, inst.mParent.mFunc, allocaPoint);

		// We cannot demote invoke instructions to the stack if their normal edge is critical. Therefore, split the critical edge and create a basic block
		// into which the store can be inserted.
		if ((inst.mOpcode == .Invoke) || (inst.mOpcode == .CallBr))
		{
			for (int i < (inst.mOpcode == .Invoke) ? 1 : inst.NumSuccessors)
			{
				if (inst.GetSuccessor(i).SinglePredecessor == null)
					CriticalEdges.Split(inst, i, .(null, null));
			}
		}

		// Change all of the users of the instruction to read from the stack slot.
		while (inst.HasUses)
		{
			let user = (Instruction)inst.mUseList.mUser;
			if (let phi = user as PHINode)
			{
				// The load goes into the predecessor. If there are several edges from it, all of them have to use the same load.
				let loads = scope Dictionary<BasicBlock, Value>();
				for (int i < phi.NumIncoming)
				{
					if (phi.GetIncomingValue(i) != inst)
						continue;
					let pred = phi.GetIncomingBlock(i);
					if (!loads.TryGetValue(pred, var load))
					{
						load = Reload(inst, slot, volatileLoads, pred.Terminator);
						loads[pred] = load;
					}
					phi.SetIncomingValue(i, load);
				}
			}
			else
				user.ReplaceUsesOfWith(inst, Reload(inst, slot, volatileLoads, user));
		}

		// Insert stores of the computed value into the stack slot. We have to be careful if I is an invoke instruction, because we can't insert the store
		// AFTER the terminator instruction.
		if (inst.mOpcode == .Invoke)
			Store(inst, slot, inst.GetSuccessor(0).FirstInsertionPoint, true);
		else if (inst.mOpcode == .CallBr)
		{
			for (int i < inst.NumSuccessors)
				Store(inst, slot, inst.GetSuccessor(i).FirstInsertionPoint, true);
		}
		else
		{
			let place = SkipStart(inst.mNext);
			if (place.mOpcode == .CatchSwitch)
			{
				for (int i < place.NumSuccessors)
					Store(inst, slot, place.GetSuccessor(i).FirstInsertionPoint, true);
			}
			else
				Store(inst, slot, place);
		}
		return slot;
	}

	/// This function takes a virtual register computed by a PHI node and replaces it with a slot in the stack frame. The PHI node is deleted. It returns
	/// the slot, or null if the value had no use.
	public static AllocaInst Demote(PHINode phi, Instruction allocaPoint = null)
	{
		if (!phi.HasUses)
		{
			phi.EraseFromParent();
			return null;
		}
		let slot = CreateSlot(phi, phi.mParent.mFunc, allocaPoint);
		for (int i < phi.NumIncoming)
			Store(phi.GetIncomingValue(i), slot, phi.GetIncomingBlock(i).Terminator);
		let place = SkipStart(phi);
		if (place.mOpcode == .CatchSwitch)
		{
			// We need a separate load before each actual use of the PHI
			let users = scope List<Instruction>();
			for (let use in phi.Uses)
				users.Add((Instruction)use.mUser);
			for (let user in users)
				user.ReplaceUsesOfWith(phi, Reload(phi, slot, false, user));
		}
		else
			phi.ReplaceAllUsesWith(Reload(phi, slot, false, place));
		phi.EraseFromParent();
		return slot;
	}
}
