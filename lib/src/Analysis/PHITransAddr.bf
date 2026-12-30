// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/PHITransAddr.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// An address computation that is followed from a block into its predecessors, where phi nodes become their incoming
/// values. The parts of the expression that depend on phi nodes have to exist in the predecessor already.
class PHITransAddr
{
	public Value mAddr;
	readonly DataLayout mLayout;
	readonly AssumptionCache mAssumptions;
	/// The instructions that the expression starts from.
	List<Instruction> mInputs = new .() ~ delete _;

	public this(Value addr, DataLayout layout, AssumptionCache assumptions)
	{
		mAddr = addr;
		mLayout = layout;
		mAssumptions = assumptions;
		AddInput(addr);
	}

	public void CopyTo(Self other)
	{
		other.mAddr = mAddr;
		other.mInputs.Clear();
		other.mInputs.AddRange(mInputs);
	}

	/// The expression involves something in the block, so it changes on the way to a predecessor.
	public bool NeedsTranslationFrom(BasicBlock block)
	{
		for (let input in mInputs)
		{
			if (input.mParent == block)
				return true;
		}
		return false;
	}

	static bool CanTranslate(Instruction inst) =>
		(inst is PHINode) || (inst is GetElementPtrInst) || inst.mOpcode.IsCast || ((inst.mOpcode == .Add) && (inst.GetOperand(1) is ConstantInt));

	public bool IsPotentiallyTranslatable
	{
		get
		{
			let inst = mAddr as Instruction;
			return (inst == null) || CanTranslate(inst);
		}
	}

	Value AddInput(Value value)
	{
		if (let inst = value as Instruction)
			mInputs.Add(inst);
		return value;
	}

	void RemoveInputs(Value value)
	{
		let inst = value as Instruction;
		if ((inst == null) || mInputs.Remove(inst))
			return;
		for (int i < inst.NumOperands)
			RemoveInputs(inst.GetOperand(i));
	}

	Value TranslateExpr(Value value, BasicBlock from, BasicBlock to, DominatorTree tree)
	{
		let inst = value as Instruction;
		if (inst == null)
			return value;
		if (mInputs.Contains(inst))
		{
			if (inst.mParent != from)
				return inst;
			// Defined here, so it is replaced by what it is computed from.
			mInputs.Remove(inst);
			if (let phi = inst as PHINode)
				return AddInput(phi.GetValueFor(to));
			if (!CanTranslate(inst))
				return null;
			for (int i < inst.NumOperands)
				AddInput(inst.GetOperand(i));
		}

		bool IsUsable(Instruction found) => (found.Func == from.mFunc) && ((tree == null) || tree.Dominates(found.mParent, to));

		let query = SimplifyQuery(mLayout, tree, mAssumptions);
		if (inst.mOpcode.IsCast)
		{
			let source = TranslateExpr(inst.GetOperand(0), from, to, tree);
			if ((source == null) || (source == inst.GetOperand(0)))
				return (source == null) ? null : inst;
			if (let simple = InstructionSimplify.SimplifyCastInst(inst.mOpcode, source, inst.mType, query))
			{
				RemoveInputs(source);
				return AddInput(simple);
			}
			for (let use in source.Uses)
			{
				let user = use.mUser as Instruction;
				if ((user != null) && (user.mOpcode == inst.mOpcode) && (user.mType == inst.mType) && IsUsable(user))
					return user;
			}
			return null;
		}

		if (let gep = inst as GetElementPtrInst)
		{
			let operands = scope List<Value>();
			bool anyChanged = false;
			for (int i < gep.NumOperands)
			{
				let operand = TranslateExpr(gep.GetOperand(i), from, to, tree);
				if (operand == null)
					return null;
				anyChanged |= operand != gep.GetOperand(i);
				operands.Add(operand);
			}
			if (!anyChanged)
				return gep;
			if (let simple = InstructionSimplify.SimplifyGEPInst(gep.mSourceType, operands[0], .(operands.Ptr + 1, operands.Count - 1), .(gep.mFlags), query))
			{
				for (let operand in operands)
					RemoveInputs(operand);
				return AddInput(simple);
			}
			if ((operands[0] is Constant) && !operands[0].TracksUses)
				return null;
			for (let use in operands[0].Uses)
			{
				let user = use.mUser as GetElementPtrInst;
				if ((user == null) || (user.mType != gep.mType) || (user.mSourceType != gep.mSourceType) || (user.NumOperands != operands.Count)
					|| !IsUsable(user))
					continue;
				bool isSame = true;
				for (int i < operands.Count)
					isSame &= user.GetOperand(i) == operands[i];
				if (isSame)
					return user;
			}
			return null;
		}

		if ((inst.mOpcode == .Add) && (inst.GetOperand(1) is ConstantInt))
		{
			var right = (Constant)inst.GetOperand(1);
			bool nsw = inst.mFlags.HasFlag(.NSW), nuw = inst.mFlags.HasFlag(.NUW);
			var left = TranslateExpr(inst.GetOperand(0), from, to, tree);
			if (left == null)
				return null;
			// (x + c1) + c2 becomes x + (c1 + c2).
			if (let sum = left as Instruction)
			{
				if ((sum.mOpcode == .Add) && (sum.GetOperand(1) is ConstantInt))
				{
					left = sum.GetOperand(0);
					right = ConstantFold.GetBinary(.Add, right, (Constant)sum.GetOperand(1));
					nsw = nuw = false;
					if (mInputs.Contains(sum))
					{
						RemoveInputs(sum);
						AddInput(left);
					}
				}
			}
			if (let simple = InstructionSimplify.SimplifyAddInst(left, right, nsw, nuw, query))
			{
				RemoveInputs(left);
				return AddInput(simple);
			}
			if ((left == inst.GetOperand(0)) && (right == inst.GetOperand(1)))
				return inst;
			for (let use in left.Uses)
			{
				let user = use.mUser as Instruction;
				if ((user != null) && (user.mOpcode == .Add) && (user.GetOperand(0) == left) && (user.GetOperand(1) == right) && IsUsable(user))
					return user;
			}
		}
		return null;
	}

	/// Changes the address to what it is at the end of the predecessor. Null if that value does not exist there.
	public Value Translate(BasicBlock from, BasicBlock to, DominatorTree tree, bool mustDominate)
	{
		mAddr = ((tree != null) && tree.IsReachable(to)) ? TranslateExpr(mAddr, from, to, tree) : null;
		if (mustDominate)
		{
			if (let inst = mAddr as Instruction)
			{
				if (!tree.Dominates(inst.mParent, to))
					mAddr = null;
			}
		}
		return mAddr;
	}

	/// Like Translate, but computes missing parts at the end of the predecessor. Appends the new instructions.
	public Value TranslateWithInsertion(BasicBlock from, BasicBlock to, DominatorTree tree, List<Instruction> created)
	{
		let numBefore = created.Count;
		mAddr = InsertExpr(mAddr, from, to, tree, created);
		if (mAddr == null)
		{
			while (created.Count != numBefore)
				created.PopBack().EraseFromParent();
		}
		return mAddr;
	}

	Value InsertExpr(Value value, BasicBlock from, BasicBlock to, DominatorTree tree, List<Instruction> created)
	{
		let existing = scope Self(value, mLayout, mAssumptions);
		if (let translated = existing.Translate(from, to, tree, true))
			return translated;
		let inst = value as Instruction;
		if (inst == null)
			return null;

		T Insert<T>(T copy) where T : Instruction
		{
			to.Insert(copy, to.Terminator);
			to.mFunc.mSymbols.SetName(copy, scope $"{inst.Name}.phi.trans.insert");
			copy.DebugLoc = inst.DebugLoc;
			created.Add(copy);
			return copy;
		}

		if (inst.mOpcode.IsCast)
		{
			let source = InsertExpr(inst.GetOperand(0), from, to, tree, created);
			return (source == null) ? null : Insert(new Instruction(inst.mOpcode, inst.mType, source));
		}
		if (let gep = inst as GetElementPtrInst)
		{
			let operands = scope List<Value>();
			for (int i < gep.NumOperands)
			{
				let operand = InsertExpr(gep.GetOperand(i), gep.mParent, to, tree, created);
				if (operand == null)
					return null;
				operands.Add(operand);
			}
			let copy = Insert(new GetElementPtrInst(gep.mType, gep.mSourceType, params operands));
			copy.mFlags = gep.mFlags;
			return copy;
		}
		return null;
	}
}
