// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/DivRemPairs.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Scalar;

/// div-rem-pairs: brings divisions and remainders of the same operands together, or computes the remainder from the quotient
/// for targets without an instruction that gives both.
class DivRemPairsPass : FunctionPass
{
	struct Key : IHashable
	{
		public bool mIsSigned;
		public Value mDividend, mDivisor;

		public this(bool isSigned, Value dividend, Value divisor)
		{
			mIsSigned = isSigned;
			mDividend = dividend;
			mDivisor = divisor;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mDividend) &* 31 &+ (int)Internal.UnsafeCastToPtr(mDivisor) &+ (mIsSigned ? 1 : 0);
		public static bool operator==(Self a, Self b) => (a.mIsSigned == b.mIsSigned) && (a.mDividend == b.mDividend) && (a.mDivisor == b.mDivisor);
	}

	/// X - X / Y * Y
	static Key? MatchExpandedRem(Instruction inst)
	{
		if (inst.mOpcode != .Sub)
			return null;
		let dividend = inst.GetOperand(0);
		let product = inst.GetOperand(1) as User;
		if ((product == null) || (product.OperatorOpcode != .Mul))
			return null;
		for (int i < 2)
		{
			let division = product.GetOperand(i) as Instruction;
			if ((division != null) && ((division.mOpcode == .SDiv) || (division.mOpcode == .UDiv)) && (division.GetOperand(0) == dividend) &&
				(division.GetOperand(1) == product.GetOperand(1 - i)))
				return Key(division.mOpcode == .SDiv, dividend, division.GetOperand(1));
		}
		return null;
	}

	static void FindPairs(IRFunction func, List<(Instruction mDiv, Instruction mRem)> pairs)
	{
		let divisions = scope Dictionary<Key, Instruction>();
		// In order of the first remainder of the kind.
		let remainders = scope List<(Key mKey, Instruction mInst)>();
		let indices = scope Dictionary<Key, int>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				Key key;
				switch (inst.mOpcode)
				{
				case .SDiv, .UDiv:
					divisions[Key(inst.mOpcode == .SDiv, inst.GetOperand(0), inst.GetOperand(1))] = inst;
					continue;
				case .SRem, .URem: key = .(inst.mOpcode == .SRem, inst.GetOperand(0), inst.GetOperand(1));
				default:
					let match = MatchExpandedRem(inst);
					if (!match.HasValue)
						continue;
					key = match.Value;
				}
				if (indices.TryGetValue(key, let index))
					remainders[index].mInst = inst;
				else
				{
					indices[key] = remainders.Count;
					remainders.Add((key, inst));
				}
			}
		}
		for (let remainder in remainders)
		{
			if (divisions.TryGetValue(remainder.mKey, let division))
				pairs.Add((division, remainder.mInst));
		}
	}

	static bool IsSafeToHoist(Instruction inst)
	{
		for (var other = inst.mParent.mFirst; other != inst; other = other.mNext)
		{
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(other))
				return false;
		}
		return true;
	}

	/// The block before both, if everything that follows it computes one of them for sure.
	static BasicBlock FindCommonPredecessor(Instruction div, Instruction rem, bool hasBoth)
	{
		let divBlock = div.mParent, remBlock = rem.mParent;
		BasicBlock pred = null;
		if (remBlock.SingleSuccessor == divBlock)
			pred = remBlock.UniquePredecessor;
		else if (let remPred = remBlock.UniquePredecessor)
		{
			// Without such an instruction the path of the remainder would get longer.
			if (hasBoth && (remPred == divBlock.UniquePredecessor))
				pred = remPred;
		}
		if ((pred == null) || (pred.Terminator is CatchSwitchInst) || !ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(pred.Terminator) ||
			!IsSafeToHoist(rem) || !IsSafeToHoist(div))
			return null;
		for (let successor in pred.GetSuccessors(.. scope .()))
		{
			if ((successor != divBlock) && (successor != remBlock))
				return null;
		}
		for (let other in divBlock.GetPredecessors(.. scope .()))
		{
			if ((other != remBlock) && (other != pred))
				return null;
		}
		return pred;
	}

	static Value Freeze(Value value, Instruction before)
	{
		let result = Instruction.CreateFreeze(value, scope $"{value.Name}.frozen");
		result.InsertBefore(before);
		result.DebugLoc = before.DebugLoc;
		return result;
	}

	/// X % Y --> X - X / Y * Y
	static void Decompose(Instruction div, Instruction rem, bool divDominates, DominatorTree tree)
	{
		let dividend = div.GetOperand(0), divisor = div.GetOperand(1);
		let mul = Instruction.CreateMul(div, divisor);
		let sub = Instruction.CreateSub(dividend, mul);
		if (!divDominates)
			div.MoveBefore(rem);
		mul.InsertAfter(rem);
		mul.DebugLoc = rem.DebugLoc;
		sub.InsertAfter(mul);
		sub.DebugLoc = rem.DebugLoc;
		// The remainder need not be 0.
		div.DropPoisonGeneratingFlags();
		// Undefined values must look the same to all instructions.
		if (!ValueTracking.IsGuaranteedNotToBeUndef(dividend, null, div, tree))
		{
			let frozen = Freeze(dividend, div);
			div.SetOperand(0, frozen);
			sub.SetOperand(0, frozen);
		}
		if (!ValueTracking.IsGuaranteedNotToBeUndef(divisor, null, div, tree))
		{
			let frozen = Freeze(divisor, div);
			div.SetOperand(1, frozen);
			mul.SetOperand(1, frozen);
		}
		sub.SetName(scope $"{rem.Name}.decomposed");
		rem.ReplaceAllUsesWith(sub);
		rem.EraseFromParent();
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let target = analyses.Get<TargetTransformInfo>(func);
		let tree = analyses.Get<DominatorTree>(func);
		let pairs = scope List<(Instruction mDiv, Instruction mRem)>();
		FindPairs(func, pairs);
		bool changed = false;
		for (let (div, original) in pairs)
		{
			var rem = original;
			let isSigned = div.mOpcode == .SDiv;
			let hasBoth = target.HasDivRemOp(div.mType, isSigned);
			let isExpanded = (rem.mOpcode != .SRem) && (rem.mOpcode != .URem);
			if (hasBoth && isExpanded)
			{
				let dividend = div.GetOperand(0), divisor = div.GetOperand(1);
				let real = isSigned ? Instruction.CreateSRem(dividend, divisor) : Instruction.CreateURem(dividend, divisor);
				real.InsertAfter(rem);
				real.SetName(scope $"{rem.Name}.recomposed");
				rem.ReplaceAllUsesWith(real);
				real.DebugLoc = rem.DebugLoc;
				// Others may still be waiting to be paired with it, or name it as an operand.
				for (var pair in ref pairs)
				{
					if (pair.mRem == rem)
						pair.mRem = real;
				}
				rem.EraseFromParent();
				rem = real;
				changed = true;
			}
			if (hasBoth && (rem.mParent == div.mParent))
				continue;
			bool divDominates = tree.Dominates(div, rem);
			if (!divDominates && !tree.Dominates(rem, div))
			{
				let pred = FindCommonPredecessor(div, rem, hasBoth);
				if (pred == null)
					continue;
				divDominates = true;
				div.MoveBefore(pred.Terminator);
				changed = true;
				if (hasBoth)
				{
					rem.MoveBefore(pred.Terminator);
					continue;
				}
			}
			if (hasBoth)
			{
				if (divDominates)
					rem.MoveAfter(div);
				else
					div.MoveAfter(rem);
			}
			else if (isExpanded)
				continue;
			else
				Decompose(div, rem, divDominates, tree);
			changed = true;
		}
		return changed ? .CFG() : .All();
	}
}
