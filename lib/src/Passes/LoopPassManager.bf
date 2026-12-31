// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopPassManager.cpp and llvm/include/llvm/Transforms/Scalar/LoopPassManager.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Passes;

/// What a loop pass works with. It must keep the tree and the loops up to date and tell mEvolution what to forget.
class LoopPassContext
{
	public IRFunction mFunc;
	public AnalysisManager mAnalyses;
	public DominatorTree mTree;
	public LoopInfo mLoops;
	public ScalarEvolution mEvolution;
	/// Null in a pipeline without loop-mssa. Passes must keep it up to date otherwise.
	public MemorySSA mMemory;
	/// The loops left to visit; the last is next.
	List<Loop> mWork = new .() ~ delete _;
	HashSet<Loop> mQueued = new .() ~ delete _;
	public Loop mCurrent;
	/// indvars computed conditions in front of the loop, so unswitching may help now. This holds until the loop has been tried, and
	/// longer if it is visited again.
	public bool MakesUnswitchable => mUnswitchable.Contains(mCurrent);
	HashSet<Loop> mUnswitchable = new .() ~ delete _;
	/// The current loop is gone or will be visited again.
	public bool mSkipCurrent;

	public void MarkUnswitchable() => mUnswitchable.Add(mCurrent);
	public void ForgetUnswitchable() => mUnswitchable.Remove(mCurrent);

	public bool HasWork => !mWork.IsEmpty;

	void Add(Loop loop)
	{
		if (!mQueued.Add(loop))
			mWork.Remove(loop);
		mWork.Add(loop);
	}

	public Loop Next()
	{
		mCurrent = mWork.PopBack();
		mQueued.Remove(mCurrent);
		mSkipCurrent = false;
		return mCurrent;
	}

	/// Queues loops with those inside them, so that inner loops come before outer ones and first loops before later ones.
	/// The loops must be in reverse program order.
	public void AddReversed(List<Loop> loops)
	{
		let nested = scope List<Loop>();
		for (let root in loops)
		{
			nested.Add(root);
			while (!nested.IsEmpty)
			{
				let loop = nested.PopBack();
				for (let inner in loop.mSubLoops)
					nested.Add((Loop)inner);
				Add(loop);
			}
		}
	}

	public void MarkDeleted(Loop loop)
	{
		if (loop == mCurrent)
			mSkipCurrent = true;
		mUnswitchable.Remove(loop);
		if (mQueued.Remove(loop))
			mWork.Remove(loop);
	}

	/// The current loop is visited again after what is queued later.
	public void RevisitCurrent()
	{
		mSkipCurrent = true;
		Add(mCurrent);
	}
}

abstract class LoopPass
{
	/// Returns whether anything changed.
	public abstract bool Run(Loop loop, LoopPassContext context);
	public virtual bool IsRequired => false;
	public virtual bool NeedsMemorySSA => false;
}

/// Runs passes one after another on a loop.
class LoopPassManager : LoopPass
{
	public List<LoopPass> mPasses = new .() ~ DeleteContainerAndItems!(_);
	public override bool IsRequired => true;
	public override bool NeedsMemorySSA
	{
		get
		{
			for (let pass in mPasses)
			{
				if (pass.NeedsMemorySSA)
					return true;
			}
			return false;
		}
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		bool changed = false;
		for (let pass in mPasses)
		{
			if (!pass.IsRequired && context.mFunc.mAttributes.HasFn(.OptimizeNone))
				continue;
			changed |= pass.Run(loop, context);
			if (context.mSkipCurrent)
				break;
		}
		return changed;
	}
}

/// Brings the loops of a function into canonical form and runs loop passes on them, inner loops first.
class FunctionToLoopAdaptor : FunctionPass
{
	LoopPass mPass ~ delete _;
	bool mUseMemorySSA;
	bool mIsCodeGen;
	FunctionPassManager mCanonicalize = new .() ~ delete _;
	public override bool IsRequired => true;

	/// The passes of code generation do not need the LCSSA form. The last loop that is not in another comes first then, as in the
	/// pass manager that upstream still uses there.
	public this(LoopPass pass, bool useMemorySSA, bool useLCSSA = true)
	{
		mUseMemorySSA = useMemorySSA;
		mIsCodeGen = !useLCSSA;
		mPass = pass;
		mCanonicalize.mPasses.Add(new LoopSimplifyPass());
		if (useLCSSA)
			mCanonicalize.mPasses.Add(new LCSSAPass());
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let isCanonicalized = mCanonicalize.RunAndInvalidate(func, analyses);
		let loops = analyses.Get<LoopInfo>(func);
		if (loops.mTopLevel.IsEmpty)
			return .AllFunctions(isCanonicalized);
		let context = scope LoopPassContext() { mFunc = func, mAnalyses = analyses, mTree = analyses.Get<DominatorTree>(func), mLoops = loops,
			mEvolution = analyses.Get<ScalarEvolution>(func), mMemory = mUseMemorySSA ? analyses.Get<MemorySSA>(func) : null };
		bool changed = false;
		void RunAll()
		{
			while (context.HasWork)
			{
				let loop = context.Next();
				if (mPass.IsRequired || !func.mAttributes.HasFn(.OptimizeNone))
					changed |= mPass.Run(loop, context);
			}
		}
		if (mIsCodeGen)
		{
			for (let loop in scope List<Loop>(loops.mTopLevel.GetEnumerator()))
			{
				context.AddReversed(scope List<Loop>()..Add(loop));
				RunAll();
			}
		}
		else
		{
			context.AddReversed(loops.mTopLevel);
			RunAll();
		}
		if (!changed)
			return .AllFunctions(isCanonicalized);
		let preserved = PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<LoopInfo>().Preserve<ScalarEvolution>();
		return mUseMemorySSA ? preserved.Preserve<MemorySSA>() : preserved;
	}
}

/// no-op-loop
class NoOpLoopPass : LoopPass
{
	public override bool Run(Loop loop, LoopPassContext context) => false;
}

/// extra-simple-loop-unswitch-passes: runs passes if indvars sees use in it.
class ExtraUnswitchPass : LoopPass
{
	LoopPassManager mPasses ~ delete _;
	public override bool IsRequired => true;
	public override bool NeedsMemorySSA => mPasses.NeedsMemorySSA;

	/// Takes ownership.
	public this(LoopPassManager passes) { mPasses = passes; }

	public override bool Run(Loop loop, LoopPassContext context)
	{
		if (!context.MakesUnswitchable)
			return false;
		let changed = mPasses.Run(loop, context);
		if (!context.mSkipCurrent)
			context.ForgetUnswitchable();
		return changed;
	}
}
