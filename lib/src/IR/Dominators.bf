// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/Dominators.h and llvm/lib/IR/Dominators.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

typealias DomNode = DomTreeNode<BasicBlock>;

class PostDominatorTree : GenericDomTree<BasicBlock>, IAnalysis<PostDominatorTree>
{
	public static PostDominatorTree Run(IRFunction func, AnalysisManager analyses) => new .(func);
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => false;

	public this(IRFunction func) : base(true)
	{
		Recalculate(func);
	}

	public void Recalculate(IRFunction func)
	{
		let blocks = scope List<BasicBlock>();
		for (let block in func.Blocks)
			blocks.Add(block);
		Calculate(blocks);
	}
}

class DominatorTree : GenericDomTree<BasicBlock>, IAnalysis<DominatorTree>
{
	public static DominatorTree Run(IRFunction func, AnalysisManager analyses) => new .(func);
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => false;

	public this(IRFunction func) : base(false)
	{
		Recalculate(func);
	}

	public void Recalculate(IRFunction func)
	{
		let blocks = scope List<BasicBlock>();
		for (let block in func.Blocks)
			blocks.Add(block);
		Calculate(blocks);
	}

	/// Whether every path to block goes over the edge from start to end.
	public bool EdgeDominates(BasicBlock start, BasicBlock end, BasicBlock block)
	{
		if (!Dominates(end, block))
			return false;
		let preds = scope List<BasicBlock>();
		end.GetPredecessors(preds);
		if (preds.Count == 1)
			return true;
		// Splitting the edge would leave a block that dominates end only if end dominates its other predecessors.
		bool seen = false;
		for (let pred in preds)
		{
			if (pred == start)
			{
				if (seen)
					return false;
				seen = true;
			}
			else if (!Dominates(end, pred))
				return false;
		}
		return true;
	}

	public bool EdgeDominates(BasicBlock start, BasicBlock end, Use* use)
	{
		let user = (Instruction)use.mUser;
		let useBlock = GetUseBlock(use);
		if ((user.mOpcode == .PHI) && (user.mParent == end) && (useBlock == start))
			return true;
		return EdgeDominates(start, end, useBlock);
	}

	/// Phi nodes use their operands at the end of the incoming block.
	public static BasicBlock GetUseBlock(Use* use)
	{
		let user = (Instruction)use.mUser;
		if (let phi = user as PHINode)
			return phi.GetIncomingBlock(use.OperandIndex / 2);
		return user.mParent;
	}

	/// Whether the definition is available everywhere in block.
	public bool Dominates(Instruction def, BasicBlock block)
	{
		if (!IsReachable(block))
			return true;
		if (!IsReachable(def.mParent) || (def.mParent == block))
			return false;
		if (def.mOpcode == .Invoke)
			return EdgeDominates(def.mParent, def.GetSuccessor(0), block);
		return Dominates(def.mParent, block);
	}

	/// Whether the value is available in front of user.
	public bool Dominates(Value value, Instruction user)
	{
		let def = value as Instruction;
		if (def == null)
			return true;
		if (!IsReachable(user.mParent))
			return true;
		if (!IsReachable(def.mParent) || (def == user))
			return false;
		if ((def.mOpcode == .Invoke) || (def.mOpcode == .CallBr) || (user.mOpcode == .PHI))
			return Dominates(def, user.mParent);
		if (def.mParent != user.mParent)
			return Dominates(def.mParent, user.mParent);
		return def.ComesBefore(user);
	}

	/// Whether the value is available where it is used.
	public bool Dominates(Value value, Use* use)
	{
		let def = value as Instruction;
		if (def == null)
			return true;
		let useBlock = GetUseBlock(use);
		if (!IsReachable(useBlock))
			return true;
		if (!IsReachable(def.mParent))
			return false;
		if (def.mOpcode == .Invoke)
			return EdgeDominates(def.mParent, def.GetSuccessor(0), use);
		if (def.mParent != useBlock)
			return Dominates(def.mParent, useBlock);
		let user = (Instruction)use.mUser;
		return (user.mOpcode == .PHI) || def.ComesBefore(user);
	}

	public Instruction FindNearestCommonDominator(Instruction a, Instruction b)
	{
		if (a.mParent == b.mParent)
			return a.ComesBefore(b) ? a : b;
		if (!IsReachable(b.mParent))
			return a;
		if (!IsReachable(a.mParent))
			return b;
		let block = FindNearestCommonDominator(a.mParent, b.mParent);
		return (block == a.mParent) ? a : (block == b.mParent) ? b : block.Terminator;
	}
}
