// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/LoopInfo.h and llvm/lib/Analysis/LoopInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

class Loop : GenericLoop<BasicBlock>
{
	public this(BasicBlock header) : base(header)
	{
	}

	public this()
	{
	}

	public Loop Parent => (Loop)mParent;

	/// The only block that branches to the header from outside and nowhere else, or null.
	public BasicBlock Preheader
	{
		get
		{
			let block = Predecessor;
			if ((block == null) || ((block.Terminator != null) && block.Terminator.IsSpecialTerminator))
				return null;
			return (block.GetSuccessors(.. scope .()).Count == 1) ? block : null;
		}
	}

	/// Has a preheader, one latch and exits of its own.
	public bool IsSimplifyForm => (Preheader != null) && (Latch != null) && HasDedicatedExits;

	public bool IsInvariant(Value value)
	{
		let inst = value as Instruction;
		return (inst == null) || !Contains(inst.mParent);
	}

	public bool HasInvariantOperands(Instruction inst)
	{
		for (int i < inst.NumOperands)
		{
			if (!IsInvariant(inst.GetOperand(i)))
				return false;
		}
		return true;
	}

	/// The !llvm.loop node every latch agrees on, or null.
	public MDNode LoopID
	{
		get
		{
			MDNode id = null;
			for (let pred in Header.GetPredecessors(.. scope .()))
			{
				if (!Contains(pred))
					continue;
				let node = pred.Terminator.GetMetadata(pred.Context.GetMDKind("llvm.loop"));
				if ((node == null) || ((id != null) && (node != id)))
					return null;
				id = node;
			}
			return ((id != null) && !id.mOperands.IsEmpty && (id.mOperands[0] == id)) ? id : null;
		}
	}

	/// Where the source of the loop starts, or null.
	public MDNode StartLocation
	{
		get
		{
			if (let id = LoopID)
			{
				for (int i = 1; i < id.mOperands.Count; i++)
				{
					let node = id.mOperands[i] as MDNode;
					if ((node?.mKind != null) && (node.mKind.mName == "DILocation"))
						return node;
				}
			}
			return Preheader?.Terminator.DebugLoc ?? Header.Terminator.DebugLoc;
		}
	}

	/// The option with this name on the loop, or null: !{!"name", ...}.
	public MDNode FindOption(StringView name)
	{
		let id = LoopID;
		if (id == null)
			return null;
		for (int i = 1; i < id.mOperands.Count; i++)
		{
			let node = id.mOperands[i] as MDNode;
			if ((node == null) || node.mOperands.IsEmpty)
				continue;
			let key = node.mOperands[0] as MDString;
			if ((key != null) && (key.mString == name))
				return node;
		}
		return null;
	}

	/// The loop is marked as finite unless it interacts with its environment.
	public bool HasMustProgress => FindOption("llvm.loop.mustprogress") != null;

	/// The value of a switch such as llvm.loop.vectorize.enable. A name without a value counts as true.
	public bool? GetBoolOption(StringView name)
	{
		let node = FindOption(name);
		if (node == null)
			return null;
		let value = (node.mOperands.Count == 2) ? (node.mOperands[1] as ValueAsMetadata)?.Value as ConstantInt : null;
		return (value == null) || !value.IsNullValue;
	}

	public bool HasTrueOption(StringView name) => GetBoolOption(name) == true;

	public int? GetIntOption(StringView name)
	{
		let node = FindOption(name);
		let value = ((node != null) && (node.mOperands.Count == 2)) ? (node.mOperands[1] as ValueAsMetadata)?.Value as ConstantInt : null;
		return (value != null) ? (int?)(int)value.mValue.SExtValue : null;
	}

	/// The source asks for vectorization. (hasVectorizeTransformation in LoopUtils.cpp)
	public bool IsVectorizeForced => HasTrueOption("llvm.loop.vectorize.enable") && !HasTrueOption("llvm.loop.isvectorized")
		&& !((GetIntOption("llvm.loop.vectorize.width") == 1) && (GetIntOption("llvm.loop.vectorize.scalable.enable").GetValueOrDefault() == 0)
		&& (GetIntOption("llvm.loop.interleave.count") == 1));

	/// All memory accesses are marked as free of dependences between iterations.
	public bool IsAnnotatedParallel
	{
		get
		{
			let id = LoopID;
			if (id == null)
				return false;
			let groups = scope HashSet<Metadata>();
			if (let accesses = FindOption("llvm.loop.parallel_accesses"))
			{
				for (int i = 1; i < accesses.mOperands.Count; i++)
					groups.Add(accesses.mOperands[i]);
			}
			let context = Header.Context;
			for (let block in mBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (!inst.MayReadMemory && !inst.MayWriteMemory)
						continue;
					if (let group = inst.GetMetadata(context.GetMDKind("llvm.access.group")))
					{
						if (group.mOperands.IsEmpty ? groups.Contains(group) : ContainsAny(groups, group.mOperands))
							continue;
					}
					let loops = inst.GetMetadata(context.GetMDKind("llvm.mem.parallel_loop_access"));
					if ((loops == null) || !loops.mOperands.Contains(id))
						return false;
				}
			}
			return true;
		}
	}

	/// The block that enters the loop and the only one that goes back, if there are just these.
	public bool GetIncomingAndBackEdge(out BasicBlock incoming, out BasicBlock backedge)
	{
		incoming = backedge = null;
		let preds = Header.GetPredecessors(.. scope .());
		if (preds.Count != 2)
			return false;
		incoming = preds[0];
		backedge = preds[1];
		if (Contains(incoming))
			Swap!(incoming, backedge);
		return !Contains(incoming) && Contains(backedge);
	}

	/// A phi node that starts at zero and is incremented by one.
	public PHINode CanonicalInductionVariable
	{
		get
		{
			if (!GetIncomingAndBackEdge(let incoming, let backedge))
				return null;
			for (let phi in Header.Phis)
			{
				let start = phi.GetValueFor(incoming) as ConstantInt;
				let next = phi.GetValueFor(backedge) as Instruction;
				if ((start == null) || !start.mValue.IsZero || (next == null) || (next.mOpcode != .Add) || (next.GetOperand(0) != phi))
					continue;
				let step = next.GetOperand(1) as ConstantInt;
				if ((step != null) && step.mValue.IsOne)
					return phi;
			}
			return null;
		}
	}

	static bool ContainsAny(HashSet<Metadata> set, List<Metadata> items)
	{
		for (let item in items)
		{
			if (set.Contains(item))
				return true;
		}
		return false;
	}

	protected override void PrintPrefix(String strBuffer)
	{
		if (IsAnnotatedParallel)
			strBuffer.Append("Parallel ");
	}
}

class LoopInfo : GenericLoopInfo<BasicBlock, Loop>, IAnalysis<LoopInfo>
{
	public this(DominatorTree tree) : base(=> CreateLoop)
	{
		Analyze(tree);
	}

	/// Whether inst can move in front of target without a use outside of a loop that defines the value.
	public bool MovementPreservesLCSSA(Instruction inst, Instruction target)
	{
		let block = target.mParent;
		if (inst.mParent == block)
			return true;
		let from = GetLoop(inst.mParent), to = GetLoop(block);
		if (from == to)
			return true;
		if ((to != null) && !to.Contains(from))
		{
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				let usedIn = (user is PHINode) ? ((PHINode)user).GetIncomingBlock(use.OperandIndex / 2) : user.mParent;
				if ((usedIn != block) && (GetLoop(usedIn) != to))
					return false;
			}
		}
		if ((from != null) && !from.Contains(to))
		{
			if (inst is PHINode)
				return false;
			for (let operand in inst.Operands)
			{
				let source = operand as Instruction;
				if ((source == null) || ((source.mParent != block) && (GetLoop(source.mParent) != to)))
					return false;
			}
		}
		return true;
	}

	/// Whether uses of from can be replaced by to without a use outside of a loop that defines to.
	public bool ReplacementPreservesLCSSA(Instruction from, Value to)
	{
		let inst = to as Instruction;
		if ((inst == null) || (inst.mParent == from.mParent))
			return true;
		let loop = GetLoop(inst.mParent);
		return (loop == null) || loop.Contains(GetLoop(from.mParent));
	}

	static Loop CreateLoop(BasicBlock header) => new .(header);
	public static LoopInfo Run(IRFunction func, AnalysisManager analyses) => new .(analyses.Get<DominatorTree>(func));
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => false;
}
