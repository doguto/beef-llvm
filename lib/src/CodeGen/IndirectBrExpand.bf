// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/IndirectBrExpandPass.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Replaces indirect branches by a switch, and addresses of blocks by numbers. This keeps the processor from guessing the target
/// where an attacker could make use of that.
static class IndirectBrExpand
{
	public static bool Run(IRFunction func)
	{
		let context = func.Context;
		let layout = func.mFirst.mFirst.DataLayout;
		let branches = scope List<Instruction>();
		let successors = scope HashSet<BasicBlock>();
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			let branch = block.Terminator;
			if (branch.mOpcode != .IndirectBr)
				continue;
			if (branch.NumSuccessors == 0)
			{
				ReplaceTerminator(branch, Instruction.CreateUnreachable(context));
				continue;
			}
			branches.Add(branch);
			for (let successor in block.GetSuccessors(.. scope .()))
				successors.Add(successor);
		}
		if (branches.IsEmpty)
			return false;

		// Block addresses become numbers from 1 on. Null has to stay different from all of them.
		let targets = scope List<BasicBlock>();
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			if (!successors.Contains(block))
				continue;
			BlockAddress address = null;
			for (let use in block.Uses)
			{
				if (let found = use.mUser as BlockAddress)
				{
					address = found;
					break;
				}
			}
			if ((address == null) || !IsConstantUsed(address))
				continue;
			targets.Add(block);
			let number = ConstantInt.Get(layout.GetIntPtrType(address.mType), (uint64)targets.Count);
			address.ReplaceAllUsesWith(context.GetExpr(.IntToPtr, address.mType, scope Constant[](number)));
		}
		if (targets.IsEmpty)
		{
			// Nothing has the address of a block, so there is nowhere to go.
			for (let branch in branches)
				ReplaceTerminator(branch, Instruction.CreateUnreachable(context));
			return true;
		}

		IRType type = null;
		for (let branch in branches)
		{
			let own = layout.GetIntPtrType(branch.GetOperand(0).mType);
			if ((type == null) || (own.ScalarSizeInBits > type.ScalarSizeInBits))
				type = own;
		}
		Value GetNumber(Instruction branch)
		{
			let address = branch.GetOperand(0);
			let cast = new Instruction(.PtrToInt, type, address);
			cast.InsertBefore(branch);
			cast.SetName(scope $"{address.Name}.switch_cast");
			return cast;
		}

		BasicBlock switchBlock;
		Value value;
		if (branches.Count == 1)
		{
			switchBlock = branches[0].mParent;
			value = GetNumber(branches[0]);
			branches[0].EraseFromParent();
		}
		else
		{
			// All jump to one block with the switch.
			switchBlock = func.AddBlock("switch_bb");
			let phi = new PHINode(type, branches.Count);
			Append(switchBlock, phi);
			phi.SetName("switch_value_phi");
			for (let branch in branches)
			{
				phi.AddIncoming(GetNumber(branch), branch.mParent);
				ReplaceTerminator(branch, Instruction.CreateBr(switchBlock));
			}
			value = phi;
		}
		let result = new Instruction(.Switch, context.VoidType, value, targets[0]);
		Append(switchBlock, result);
		for (int i = 1; i < targets.Count; i++)
		{
			result.AddOperand(ConstantInt.Get(type, (uint64)(i + 1)));
			result.AddOperand(targets[i]);
		}
		return true;
	}

	static void ReplaceTerminator(Instruction old, Instruction replacement)
	{
		replacement.InsertBefore(old);
		old.EraseFromParent();
	}

	/// Whether something other than a constant uses the constant, directly or not.
	static bool IsConstantUsed(Constant constant)
	{
		for (let use in constant.Uses)
		{
			let user = use.mUser as Constant;
			if ((user == null) || (user is GlobalValue) || IsConstantUsed(user))
				return true;
		}
		return false;
	}

	static void Append(BasicBlock block, Instruction inst)
	{
		let builder = scope IRBuilder(block.Context);
		builder.SetInsertPoint(block);
		builder.Insert(inst);
	}
}
