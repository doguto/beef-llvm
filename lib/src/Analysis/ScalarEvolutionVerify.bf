// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (ScalarEvolution::verify)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

extension ScalarEvolution
{
	/// Takes over expressions of another object.
	class SCEVMapper : SCEVRewriteVisitor
	{
		public this(ScalarEvolution se) : base(se) {}
		protected override SCEV VisitConstant(SCEVConstant s) => mSE.GetConstant(s.mValue.mValue);
		protected override SCEV VisitUnknown(SCEVUnknown s) => mSE.GetUnknown(s.mValue);
		protected override SCEV VisitCouldNotCompute(SCEVCouldNotCompute s) => mSE.CouldNotCompute;
	}

	/// Blocks that are not only behind branches with a known result.
	void GetReachableBlocks(HashSet<BasicBlock> result)
	{
		let work = scope List<BasicBlock>() { mFunc.mFirst };
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (!result.Add(block))
				continue;
			let branch = block.Terminator;
			if ((branch.mOpcode == .Br) && (branch.NumSuccessors == 2))
			{
				let compare = branch.GetOperand(0) as CmpInst;
				bool? known = null;
				if (let constant = branch.GetOperand(0) as ConstantInt)
					known = constant.mValue.IsOne;
				else if (compare?.mOpcode == .ICmp)
				{
					let left = GetSCEV(compare.GetOperand(0)), right = GetSCEV(compare.GetOperand(1));
					if (IsKnownPredicateViaConstantRanges(.(compare.mPredicate, compare.HasSameSign), left, right))
						known = true;
					else if (IsKnownPredicateViaConstantRanges(compare.mPredicate.Inverse, left, right))
						known = false;
				}
				if (known != null)
				{
					work.Add(branch.GetSuccessor(known.Value ? 0 : 1));
					continue;
				}
			}
			work.AddRange(block.GetSuccessors(.. scope .()));
		}
	}

	/// Whether everything that is cached still holds for the function. If a pass forgot to say what it changed, problems
	/// tells what is wrong.
	public bool Verify(String problems)
	{
		let fresh = scope ScalarEvolution(mFunc, mLibrary, mAssumptions, mTree, mLI);
		let mapper = scope SCEVMapper(fresh);
		// What is known about other blocks may contradict itself.
		let reachable = fresh.GetReachableBlocks(.. scope .());

		/// Differences that are not constant prove nothing.
		SCEV GetDelta(SCEV old, SCEV now)
		{
			if (ContainsUndefs(old) || ContainsUndefs(now))
				return null;
			let delta = fresh.GetMinusSCEV(old, now);
			return ((delta is SCEVConstant) && !delta.IsZero) ? delta : null;
		}

		let loops = scope List<Loop>();
		mLI.GetLoopsInPreorder(loops);
		let valid = scope HashSet<Loop>();
		for (let loop in loops)
		{
			valid.Add(loop);
			if (!reachable.Contains(loop.Header) || !mBackedgeTakenCounts.ContainsKey(loop))
				continue;
			var old = mapper.Visit(GetBackedgeTakenCount(loop));
			var now = fresh.GetBackedgeTakenCount(loop);
			if ((old is SCEVCouldNotCompute) || (now is SCEVCouldNotCompute))
				continue;
			let oldSize = GetTypeSizeInBits(old.mType), newSize = GetTypeSizeInBits(now.mType);
			if (oldSize > newSize)
				now = fresh.GetZeroExtendExpr(now, old.mType);
			else if (oldSize < newSize)
				old = fresh.GetZeroExtendExpr(old, now.mType);
			if (let delta = GetDelta(old, now))
				problems.AppendF($"Trip count for the loop at %{loop.Header.Name} changed!\nOld: {old}\nNew: {now}\nDelta: {delta}\n");
		}

		for (let (value, expr) in mValueExprMap)
		{
			let recurrence = expr as SCEVAddRecExpr;
			if ((recurrence != null) && !valid.Contains(recurrence.mLoop))
			{
				problems.AppendF($"A recurrence for %{value.Name} refers to a deleted loop\n");
				continue;
			}
			if (!mExprValueMap.TryGetValue(expr, let values) || !values.Contains(value))
				problems.AppendF($"%{value.Name} has an expression that does not list it\n");
			let inst = value as Instruction;
			if ((inst == null) || !reachable.Contains(inst.mParent))
				continue;
			let old = mapper.Visit(expr);
			let now = fresh.GetSCEV(inst);
			if (let delta = GetDelta(old, now))
				problems.AppendF($"The expression for %{value.Name} changed!\nOld: {old}\nNew: {now}\nDelta: {delta}\n");
		}
		for (let (expr, values) in mExprValueMap)
		{
			for (let value in values)
			{
				if (!mValueExprMap.TryGetValue(value, let mapped) || (mapped != expr))
					problems.AppendF($"%{value.Name} is listed for an expression that is not its own\n");
			}
		}

		for (let (expr, entries) in mLoopDispositions)
		{
			for (let (loop, disposition) in entries)
			{
				// Without a loop, everything is invariant.
				if ((loop != null) && !valid.Contains(loop))
					problems.AppendF($"The disposition of {expr} is cached for a deleted loop\n");
				else if (fresh.GetLoopDisposition(expr, loop) != disposition)
					problems.AppendF($"The cached disposition of {expr} for the loop at %{loop.Header.Name} is incorrect\n");
			}
		}
		for (let (expr, entries) in mBlockDispositions)
		{
			for (let (block, disposition) in entries)
			{
				if (fresh.GetBlockDisposition(expr, block) != disposition)
					problems.AppendF($"The cached disposition of {expr} for the block %{block.Name} is incorrect\n");
			}
		}
		return problems.IsEmpty;
	}
}

/// verify<scalar-evolution>: stops the program if the analysis is out of date.
class ScalarEvolutionVerifierPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let problems = scope String();
		if (!analyses.Get<ScalarEvolution>(func).Verify(problems))
		{
			Console.Error.Write(problems);
			Runtime.FatalError("ScalarEvolution verification failed");
		}
		return .All();
	}
}
