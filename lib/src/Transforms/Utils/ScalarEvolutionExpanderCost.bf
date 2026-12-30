// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/ScalarEvolutionExpander.cpp (isHighCostExpansion)
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

extension SCEVExpander
{
	/// An expression and the operand of an instruction it would become.
	/// The expressions asked for have .Ret, which has no immediate operands, and no operand number.
	struct CostItem : this(SCEV expr, Opcode parent, int operand);

	/// Whether it would take more than budget simple instructions to compute the expressions in front of at.
	public bool IsHighCostExpansion(Span<SCEV> exprs, Loop loop, int budget, TargetTransformInfo target, Instruction at)
	{
		let work = scope List<CostItem>();
		let processed = scope HashSet<SCEV>();
		let maxCost = (InstructionCost)(budget * TargetTransformInfo.cBasic);
		let kind = loop.Header.mFunc.mAttributes.HasFn(.MinSize) ? TargetCostKind.CodeSize : TargetCostKind.RecipThroughput;
		InstructionCost cost = 0;
		for (let expr in exprs)
			work.Add(.(expr, .Ret, -1));
		while (!work.IsEmpty)
		{
			if (cost > maxCost)
				return true;
			let item = work.PopBack();
			let s = item.expr;
			if ((!(s is SCEVConstant) && !processed.Add(s)) || HasRelatedExisting(s, at, loop))
				continue;
			switch (s.mKind)
			{
			case .Unknown, .VScale: continue;
			case .Constant:
				if (kind == .CodeSize)
					cost += target.GetIntImmCostInst(item.parent, item.operand, ((SCEVConstant)s).mValue.mValue, s.mType, kind);
			case .UDiv:
				// Rounded up counts have the quotient minus one.
				if (HasRelatedExisting(mSE.GetAddExpr(s, mSE.GetConstant(s.mType, 1)), at, loop))
					continue;
				cost += AddOperands(s, target, kind, work);
				continue;
			case .Truncate, .PtrToInt, .ZeroExtend, .SignExtend:
				cost += AddOperands(s, target, kind, work);
				continue;
			default:
				cost += AddOperands(s, target, kind, work);
			}
			if (cost > maxCost)
				return true;
		}
		return false;
	}

	/// The cost of the operation itself. Its operands are added to work.
	static InstructionCost AddOperands(SCEV s, TargetTransformInfo target, TargetCostKind kind, List<CostItem> work)
	{
		let operations = scope List<(Opcode opcode, int first, int last)>();
		let count = s.mOperands.Length;

		InstructionCost Cast(Opcode opcode)
		{
			operations.Add((opcode, 0, 0));
			return target.GetCastInstrCost(opcode, s.mType, s.mOperands[0].mType, .None, kind);
		}

		InstructionCost Arithmetic(Opcode opcode, int number)
		{
			operations.Add((opcode, 0, 1));
			return target.GetArithmeticInstrCost(opcode, s.mType, kind) * number;
		}

		InstructionCost CompareOrSelect(Opcode opcode, int number, int first, int last)
		{
			operations.Add((opcode, first, last));
			return target.GetCmpSelInstrCost(opcode, s.mType, s.mType.mContext.Int1Type, null, kind) * number;
		}

		InstructionCost cost = 0;
		switch (s.mKind)
		{
		case .PtrToInt: cost = Cast(.PtrToInt);
		case .Truncate: cost = Cast(.Trunc);
		case .ZeroExtend: cost = Cast(.ZExt);
		case .SignExtend: cost = Cast(.SExt);
		case .UDiv:
			let divisor = s.mOperands[1] as SCEVConstant;
			cost = Arithmetic(((divisor != null) && divisor.mValue.mValue.IsPowerOf2) ? .LShr : .UDiv, 1);
		case .Add: cost = Arithmetic(.Add, count - 1);
		case .Mul: cost = Arithmetic(.Mul, count - 1);
		case .SMax, .UMax, .SMin, .UMin, .SequentialUMin:
			cost += CompareOrSelect(.ICmp, count - 1, 0, 1);
			cost += CompareOrSelect(.Select, count - 1, 0, 2);
			if (s.mKind == .SequentialUMin)
			{
				cost += CompareOrSelect(.ICmp, count - 1, 0, 0);
				cost += Arithmetic(.Or, Math.Max(count - 2, 0));
				cost += CompareOrSelect(.Select, 1, 0, 1);
			}
		case .AddRec:
			// A phi node and an addition for each.
			cost += target.GetCFInstrCost(.PHI, kind) * (count - 1);
			cost += target.GetArithmeticInstrCost(.Add, s.mType, kind) * (count - 1);
			work.Add(.(s.mOperands[0], .PHI, 0));
			for (int i = 1; i < count; i++)
				work.Add(.(s.mOperands[i], .Add, 1));
		default: Runtime.FatalError("expression without operands");
		}
		for (let operation in operations)
		{
			for (int i < count)
				work.Add(.(s.mOperands[i], operation.opcode, Math.Min(Math.Max(i, operation.first), operation.last)));
		}
		return cost;
	}

	/// Whether an instruction with the value is known, without a search for each possible one.
	bool HasRelatedExisting(SCEV s, Instruction at, Loop loop)
	{
		for (let block in loop.GetExitingBlocks(.. scope .()))
		{
			let branch = block.Terminator;
			let compare = ((branch.mOpcode == .Br) && (branch.NumSuccessors == 2)) ? (branch.GetOperand(0) as CmpInst) : null;
			if ((compare == null) || (compare.mOpcode != .ICmp))
				continue;
			let a = compare.GetOperand(0) as Instruction, b = compare.GetOperand(1) as Instruction;
			if ((a == null) || (b == null) || !mSE.IsSCEVable(a.mType))
				continue;
			if (((mSE.GetSCEV(a) == s) && mSE.mTree.Dominates(a, at)) || ((mSE.GetSCEV(b) == s) && mSE.mTree.Dominates(b, at)))
				return true;
		}
		return FindExisting(s, at, scope .()) != null;
	}
}
