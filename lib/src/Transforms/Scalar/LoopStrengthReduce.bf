// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (the pass, preparation of the loop, and the uses)
//
// This transformation analyzes and transforms the induction variables (and computations derived from them) into forms suitable
// for efficient execution on the target.
//
// This pass performs a strength reduction on array references inside loops that have as one or more of their components the loop
// induction variable, it rewrites expressions to take advantage of scaled-index addressing modes available on the target, and it
// performs a variety of other optimizations related to loop induction variables.
//
// Terminology note: this code has a lot of handling for "post-increment" or "post-inc" users. This is not talking about
// post-increment addressing modes; it is instead talking about code like this:
//
//   %i = phi [ 0, %entry ], [ %i.next, %latch ]
//   ...
//   %i.next = add %i, 1
//   %c = icmp eq %i.next, %n
//
// The SCEV for %i is {0,+,1}<%L>. The SCEV for %i.next is {1,+,1}<%L>, however it's useful to think about these as the same
// register, with some uses using the value of the register before the add and some using it after. In this example, the icmp is
// a post-increment user, since it uses %i.next, which is the value of the induction variable after the increment. The other
// common case of post-increment users is users outside the loop.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// loop-reduce: chooses the induction variables of a loop so that addresses, comparisons and other uses take few instructions
/// and registers.
class LoopStrengthReducePass : LoopPass
{
	public static readonly StringView[?] cOptions = .("enable-lsr-phielim", "lsr-insns-cost", "lsr-exp-narrow", "lsr-filter-same-scaled-reg",
		"lsr-preferred-addressing-mode", "lsr-complexity-limit", "lsr-setupcost-depth-limit", "lsr-drop-solution", "lsr-enable-vscale-immediates",
		"lsr-drop-scaled-reg-for-vscale", "stress-ivchain");

	public override bool Run(Loop loop, LoopPassContext context)
	{
		let analyses = context.mAnalyses;
		let evolution = context.mEvolution;
		let library = evolution.mLibrary;
		let target = analyses.Get<TargetTransformInfo>(context.mFunc);
		let updater = (context.mMemory != null) ? scope:: MemorySSAUpdater(context.mMemory) : null;
		delegate void(Instruction) aboutToDelete = (updater == null) ? null : scope:: (inst) => { updater.Remove(inst); };

		// Before we start removing anything, remember the debug records that can be salvaged.
		let salvager = scope LoopDebugSalvager(loop, evolution);
		let instance = scope LSRInstance(loop, evolution, target, analyses, updater, aboutToDelete);
		{
			let users = scope IVUsers(loop, evolution);
			instance.Run(users);
		}
		bool changed = instance.mChanged;

		void DeleteDead(WeakValueList dead)
		{
			while (!dead.IsEmpty)
				Local.RecursivelyDeleteTriviallyDeadInstructions(dead.PopBack(), library, aboutToDelete);
			BasicBlockUtils.DeleteDeadPHIs(loop.Header, library, aboutToDelete);
			changed = true;
		}

		// Remove any extra phis created by processing inner loops.
		changed |= BasicBlockUtils.DeleteDeadPHIs(loop.Header, library, aboutToDelete);
		if (LSRInstance.GetFlag(analyses, "enable-lsr-phielim", true) && loop.IsSimplifyForm)
		{
			let dead = scope WeakValueList();
			let expander = scope SCEVExpander(evolution, "lsr", false);
			let count = expander.ReplaceCongruentIVs(loop, dead, target);
			expander.Clear();
			if (count != 0)
				DeleteDead(dead);
		}
		// LSR may at times remove all uses of an induction variable from a loop. The only remaining use is the PHI in the exit
		// block. When this is the case, if the exit value of the IV can be calculated using SCEV, we can replace the exit block PHI
		// with the final value of the IV and skip the updates in each loop iteration.
		if ((loop.ExitBlock != null) && LCSSA.IsFormedRecursively(loop, context.mTree, context.mLoops))
		{
			let dead = scope WeakValueList();
			let expander = scope SCEVExpander(evolution, "lsr");
			let count = LoopUtils.RewriteLoopExitValues(loop, context.mLoops, library, evolution, target, expander, .UnusedIV, dead);
			expander.Clear();
			if (count != 0)
				DeleteDead(dead);
		}
		if (!salvager.IsEmpty)
			salvager.Rewrite(context.mLoops, instance);
		return changed;
	}
}

/// This class holds state for the main loop strength reduction logic.
class LSRInstance
{
	/// An arbitrary threshold that provides an early opportunity for bail out. This threshold is far beyond the number of users
	/// that LSR can conceivably solve, so it should not affect generated code, but catches the worst cases before LSR burns too
	/// much compile time and stack space.
	const int cMaxIVUsers = 200;

	/// What one use is made for.
	struct UseKey : IHashable
	{
		SCEV mExpr;
		LSRUseKind mKind;

		public this(SCEV expr, LSRUseKind kind)
		{
			mExpr = expr;
			mKind = kind;
		}

		public int GetHashCode() => mExpr.mId * 5 + (int)mKind;
		public static bool operator==(Self a, Self b) => (a.mExpr == b.mExpr) && (a.mKind == b.mKind);
	}

	IVUsers mIU;
	ScalarEvolution mSE;
	DominatorTree mTree;
	LoopInfo mLI;
	TargetLibraryInfo mLibrary;
	TargetTransformInfo mTTI;
	Loop mLoop;
	MemorySSAUpdater mUpdater;
	delegate void(Instruction) mAboutToDelete;
	AddressingModeKind mAMK;
	SCEVExpander mExpander ~ delete _;
	public bool mChanged;
	/// The phi nodes that the solution needed.
	public List<ErasableValue> mInsertedIVs = new .() ~ DeleteContainerAndItems!(_);

	// Options
	bool mInsnsCost;
	bool mComparesInsns;
	bool mNarrowByExpectation;
	bool mFilterSameScaledReg;
	bool mDropScaledForVScale;
	bool mStressChains;
	bool mDropsLessProfitable;
	int mComplexityLimit;
	int mSetupCostDepthLimit;

	/// This is the insert position that the current loop's induction variable increment should be placed. In simple loops, this
	/// is the latch block's terminator. But in more complicated cases, this is a position which will dominate all the in-loop
	/// post-increment users.
	Instruction mIncrementPos;
	/// Interesting factors between use strides.
	SetVector<int64> mFactors = new .() ~ delete _;
	/// The cost of the current SCEV, the best solution by LSR will be dropped if the solution is not profitable.
	LSRCost mBaselineCost;
	/// Interesting use types, to facilitate truncation reuse.
	SetVector<IRType> mTypes = new .() ~ delete _;
	/// The list of interesting uses.
	List<LSRUse> mUses = new .() ~ DeleteContainerAndItems!(_);
	/// Track which uses use which register candidates.
	RegUseTracker mRegUses = new .() ~ delete _;
	/// Uses by their expression and kind.
	Dictionary<UseKey, int> mUseMap = new .() ~ delete _;
	/// The IV chains that are worth it.
	List<IVChain> mChains = new .() ~ DeleteContainerAndItems!(_);
	/// The operands that chains give a new value.
	HashSet<ChainedOperand> mChainedOperands = new .() ~ delete _;
	/// New values from the loop that are used behind it.
	SetVector<Instruction> mInsertedNonLCSSA = new .() ~ delete _;

	public this(Loop loop, ScalarEvolution evolution, TargetTransformInfo target, AnalysisManager analyses, MemorySSAUpdater updater,
		delegate void(Instruction) aboutToDelete)
	{
		mLoop = loop;
		mSE = evolution;
		mTree = evolution.mTree;
		mLI = evolution.mLI;
		mLibrary = evolution.mLibrary;
		mTTI = target;
		mUpdater = updater;
		mAboutToDelete = aboutToDelete;
		mAMK = target.GetPreferredAddressingMode(loop, evolution);
		if (analyses.HasFlag("lsr-preferred-addressing-mode=none"))
			mAMK = .None;
		else if (analyses.HasFlag("lsr-preferred-addressing-mode=preindexed"))
			mAMK = .PreIndexed;
		else if (analyses.HasFlag("lsr-preferred-addressing-mode=postindexed"))
			mAMK = .PostIndexed;
		else if (analyses.HasFlag("lsr-preferred-addressing-mode=all"))
			mAMK = .All;
		mExpander = new .(evolution, "lsr", false);

		mInsnsCost = GetFlag(analyses, "lsr-insns-cost", true);
		mComparesInsns = GetFlag(analyses, "lsr-insns-cost", false);
		mNarrowByExpectation = GetFlag(analyses, "lsr-exp-narrow", false);
		mFilterSameScaledReg = GetFlag(analyses, "lsr-filter-same-scaled-reg", true);
		mDropScaledForVScale = GetFlag(analyses, "lsr-drop-scaled-reg-for-vscale", true);
		mStressChains = GetFlag(analyses, "stress-ivchain", false);
		mDropsLessProfitable = GetFlag(analyses, "lsr-drop-solution", target.ShouldDropLSRSolutionIfLessProfitable);
		mComplexityLimit = analyses.GetOption("lsr-complexity-limit", uint16.MaxValue);
		mSetupCostDepthLimit = analyses.GetOption("lsr-setupcost-depth-limit", 7);
		if (!GetFlag(analyses, "lsr-enable-vscale-immediates", true))
			analyses.ReportUnsupported("lsr-enable-vscale-immediates=false");
	}

	/// An option that is given as -name or -name=value.
	public static bool GetFlag(AnalysisManager analyses, StringView name, bool defaultValue) =>
		analyses.HasFlag(name) || (analyses.GetOption(name, defaultValue ? 1 : 0) != 0);

	public void Run(IVUsers users)
	{
		mIU = users;
		// If LoopSimplify form is not available, stay out of trouble.
		if (!mLoop.IsSimplifyForm)
			return;
		// If there's no interesting work to be done, or too much of it, bail early. We won't be able to model the problem anyway.
		if (mIU.mUses.IsEmpty)
			return;
		int count = 0;
		for (let use in mIU.mUses)
		{
			if (++count > cMaxIVUsers)
				return;
			// Bail out if we have a PHI on an EHPad that gets a value from a CatchSwitchInst. Because the CatchSwitchInst cannot be
			// split, there is no good place to stick any instructions.
			let phi = use.User as PHINode;
			if (phi == null)
				continue;
			let first = phi.mParent.FirstNonPhi.mOpcode;
			if ((first != .CleanupPad) && (first != .CatchPad) && (first != .CatchSwitch))
				continue;
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i).FirstNonPhi.mOpcode == .CatchSwitch)
					return;
			}
		}

		// Configure SCEVExpander already now, so the correct mode is used for IsSafeToExpand() checks.
		mExpander.DisableCanonicalMode();
		mExpander.EnableLSRMode();

		// First, perform some low-level loop optimizations.
		OptimizeShadowIV();
		OptimizeTermConditions();
		// If loop preparation eliminates all interesting IV users, bail.
		if (mIU.mUses.IsEmpty)
			return;
		// Skip nested loops until we can model them better with formulae.
		if (!mLoop.IsInnermost)
			return;

		// Start collecting data and preparing for the solver. If number of registers is not the major cost, we cannot benefit from
		// the current profitable chain optimization which is based on number of registers.
		if (mTTI.IsNumRegsMajorCostOfLSR || mStressChains)
			CollectChains();
		CollectInterestingTypesAndFactors();
		CollectFixupsAndInitialFormulae();
		CollectLoopInvariantFixupsAndFormulae();
		if (mUses.IsEmpty)
			return;

		// Now use the reuse data to generate a bunch of interesting ways to formulate the values needed for the uses.
		GenerateAllReuseFormulae();
		FilterOutUndesirableDedicatedRegisters();
		NarrowSearchSpaceUsingHeuristics();

		let solution = scope List<Formula>();
		Solve(solution);
		if (solution.IsEmpty)
			return;
		for (let use in mUses)
		{
			for (let formula in use.mFormulae)
				Runtime.Assert(IsLegalUse(use, formula), "Illegal formula generated!");
		}
		// Now that we've decided what we want, make it so.
		ImplementSolution(solution);
	}

	// Preparation of the loop

	/// If IV is used in a int-to-float cast inside the loop then try to eliminate the cast operation.
	///
	///   for (unsigned i = 0; i < n; ++i)
	///     foo((double)i);
	///
	/// is transformed into
	///
	///   double d = 0.0;
	///   for (unsigned i = 0; i < n; ++i, ++d)
	///     foo(d);
	void OptimizeShadowIV()
	{
		if (mSE.GetBackedgeTakenCount(mLoop) is SCEVCouldNotCompute)
			return;
		for (let use in mIU.mUses)
		{
			let cast = use.User;
			if ((cast.mOpcode != .UIToFP) && (cast.mOpcode != .SIToFP))
				continue;
			let isSigned = cast.mOpcode == .SIToFP;
			let type = cast.mType;
			// If target does not support DestTy natively then do not apply this transformation.
			if (!mTTI.IsTypeLegal(type) || !type.IsFloatingPoint)
				continue;
			let phi = cast.GetOperand(0) as PHINode;
			if ((phi == null) || (phi.NumIncoming != 2))
				continue;
			// If the calculation in integers overflows, the result in FP type will differ. So we only can do this transformation if
			// we are guaranteed to not deal with overflowing values
			let recurrence = mSE.GetSCEV(phi) as SCEVAddRecExpr;
			if ((recurrence == null) || !recurrence.HasFlag(isSigned ? .NSW : .NUW))
				continue;
			let kind = type.FloatKind;
			if (kind.IsPair || ((int)mSE.GetTypeSizeInBits(phi.mType) > kind.Precision))
				continue;
			let entry = (phi.GetIncomingBlock(0) == mLoop.Preheader) ? 0 : 1;
			let latch = 1 - entry;
			let start = phi.GetIncomingValue(entry) as ConstantInt;
			let increment = phi.GetIncomingValue(latch) as Instruction;
			if ((start == null) || (increment == null) || ((increment.mOpcode != .Add) && (increment.mOpcode != .Sub)))
				continue;
			Value stepValue;
			if (increment.GetOperand(0) == phi)
				stepValue = increment.GetOperand(1);
			else if (increment.GetOperand(1) == phi)
				stepValue = increment.GetOperand(0);
			else
				continue;
			let step = stepValue as ConstantInt;
			// Ignore negative constants, as the code below doesn't handle them correctly.
			if ((step == null) || step.mValue.IsNegative || step.mValue.IsZero)
				continue;

			let context = phi.Context;
			Constant GetFP(double value) => context.GetFP(type, APFloat.FromValue(kind, value));
			let newPhi = new PHINode(type, 2);
			newPhi.InsertBefore(phi);
			newPhi.SetName("IV.S.");
			newPhi.DebugLoc = phi.DebugLoc;
			let next = new Instruction((increment.mOpcode == .Add) ? .FAdd : .FSub, type, newPhi, GetFP((double)step.mValue.ZExtValue));
			next.InsertBefore(increment);
			next.SetName("IV.S.next.");
			next.DebugLoc = increment.DebugLoc;
			newPhi.AddIncoming(GetFP(isSigned ? (double)start.mValue.SExtValue : (double)start.mValue.ZExtValue), phi.GetIncomingBlock(entry));
			newPhi.AddIncoming(next, phi.GetIncomingBlock(latch));

			cast.ReplaceAllUsesWith(newPhi);
			cast.EraseFromParent();
			mChanged = true;
			break;
		}
	}

	/// The use of an expression of an IV by the condition, or null.
	IVStrideUse FindIVUse(Instruction condition)
	{
		for (let use in mIU.mUses)
		{
			if (use.User == condition)
				return use;
		}
		return null;
	}

	/// Rewrite the loop's terminating condition if it uses a max computation.
	///
	/// This is a narrow solution to a specific, but acute, problem. For loops like this:
	///
	///   i = 0;
	///   do {
	///     p[i] = 0.0;
	///   } while (++i < n);
	///
	/// the trip count isn't just 'n', because 'n' might not be positive. And unfortunately this can come up even for loops where
	/// the user didn't use a C do-while loop. For example, seemingly well-behaved top-test loops will commonly be lowered like
	/// this:
	///
	///   if (n > 0) {
	///     i = 0;
	///     do {
	///       p[i] = 0.0;
	///     } while (++i < n);
	///   }
	///
	/// and then it's possible for subsequent optimization to obscure the if test in such a way that indvars can't find it.
	///
	/// When indvars can't find the if test in loops like this, it creates a max expression, which allows it to give the loop a
	/// canonical induction variable:
	///
	///   i = 0;
	///   max = n < 1 ? 1 : n;
	///   do {
	///     p[i] = 0.0;
	///   } while (++i != max);
	///
	/// However, when it comes time to generate code, the maximum operation can be quite costly, especially if it's inside of an
	/// outer loop. This function solves this problem by detecting this type of loop and rewriting their conditions from ICMP_NE
	/// back to ICMP_SLT, and deleting the instructions for the maximum computation.
	CmpInst OptimizeMax(CmpInst condition, IVStrideUse use)
	{
		// Check that the loop matches the pattern we're looking for.
		if ((condition.mPredicate != .IEQ) && (condition.mPredicate != .INE))
			return condition;
		let select = condition.GetOperand(1) as Instruction;
		if ((select == null) || (select.mOpcode != .Select) || !select.HasOneUse)
			return condition;
		let taken = mSE.GetBackedgeTakenCount(mLoop);
		if (taken is SCEVCouldNotCompute)
			return condition;
		let one = mSE.GetConstant(taken.mType, 1);
		// Add one to the backedge-taken count to get the trip count.
		let iterations = mSE.GetAddExpr(one, taken);
		if (iterations != mSE.GetSCEV(select))
			return condition;

		// Check for a max calculation that matches the pattern. There's no check for ICMP_ULE here because the comparison would be
		// with zero, which isn't interesting.
		CmpPredicate predicate;
		SCEV max;
		if (taken is SCEVSMaxExpr)
		{
			predicate = .ISLE;
			max = taken;
		}
		else if (iterations is SCEVSMaxExpr)
		{
			predicate = .ISLT;
			max = iterations;
		}
		else if (iterations is SCEVUMaxExpr)
		{
			predicate = .IULT;
			max = iterations;
		}
		else
			return condition;
		// To handle a max with more than two operands, this optimization would require additional checking and setup.
		if (max.mOperands.Length != 2)
			return condition;
		// ScalarEvolution canonicalizes constants to the left. For < and >, look for a comparison with 1. For <= and >=, a
		// comparison with zero.
		if ((predicate == .ISLE) ? !max.mOperands[0].IsZero : (max.mOperands[0] != one))
			return condition;
		let bound = max.mOperands[1];

		// Check the relevant induction variable for conformance to the pattern.
		let recurrence = mSE.GetSCEV(condition.GetOperand(0)) as SCEVAddRecExpr;
		if ((recurrence == null) || !recurrence.IsAffine || !recurrence.mOperands[0].IsOne || !recurrence.mOperands[1].IsOne)
			return condition;

		// Check the right operand of the select, and remember it, as it will be used in the new comparison instruction.
		Value newBound = null;
		if (predicate == .ISLE)
		{
			// Look for n+1, and grab n.
			for (int i = 1; i <= 2; i++)
			{
				let sum = select.GetOperand(i) as User;
				if ((sum == null) || (sum.OperatorOpcode != .Add))
					continue;
				let addend = sum.GetOperand(1) as ConstantInt;
				if ((addend != null) && addend.mValue.IsOne && (mSE.GetSCEV(sum.GetOperand(0)) == bound))
					newBound = sum.GetOperand(0);
			}
			if (newBound == null)
				return condition;
		}
		else if (mSE.GetSCEV(select.GetOperand(1)) == bound)
			newBound = select.GetOperand(1);
		else if (mSE.GetSCEV(select.GetOperand(2)) == bound)
			newBound = select.GetOperand(2);
		else if (let unknown = bound as SCEVUnknown)
			newBound = unknown.mValue;
		else
			return condition;

		// Determine the new comparison opcode. It may be signed or unsigned, and the original comparison may be either equality or
		// inequality.
		if (condition.mPredicate == .IEQ)
			predicate = predicate.Inverse;
		// Ok, everything looks ok to change the condition into an SLT or SGE and delete the max calculation.
		let replacement = new CmpInst(predicate, condition.mType, condition.GetOperand(0), newBound);
		replacement.InsertBefore(condition);
		replacement.SetName("scmp");
		replacement.DebugLoc = condition.DebugLoc;
		condition.ReplaceAllUsesWith(replacement);
		use.SetUser(replacement);
		let compare = select.GetOperand(0) as Instruction;
		condition.EraseFromParent();
		select.EraseFromParent();
		if ((compare != null) && !compare.HasUses)
		{
			Local.SalvageDebugInfo(compare);
			compare.EraseFromParent();
		}
		return replacement;
	}

	/// Whether the value after the increment for the condition could keep another value of the recurrence alive.
	bool MayShareRecurrence(IVStrideUse conditionUse, BasicBlock exiting)
	{
		for (let use in mIU.mUses)
		{
			// Test if the use is reachable from the exiting block. This dominator query is a conservative approximation of
			// reachability.
			if ((use == conditionUse) || mTree.ProperlyDominates(use.User.mParent, exiting))
				continue;
			// Conservatively assume there may be reuse if the quotient of their strides could be a legal scale.
			var a = mIU.GetStride(conditionUse, mLoop);
			var b = mIU.GetStride(use, mLoop);
			if ((a == null) || (b == null))
				continue;
			ExtendToWider(ref a, ref b);
			let quotient = LSRExpressions.GetExactSDiv(b, a, mSE) as SCEVConstant;
			if (quotient == null)
				continue;
			let value = quotient.mValue.mValue;
			// Stride of one or negative one can have reuse with non-addresses. Avoid weird situations.
			if (value.IsOne || value.IsAllOnes || (value.SignificantBits >= 64) || value.IsSignedMin)
				return true;
			// Check for possible scaled-address reuse.
			if (IsAddressUse(use.User, use.Operand))
			{
				let accessTy = GetAccessType(use.User, use.Operand);
				let scale = value.SExtValue;
				if (IsLegalAddress(accessTy, null, .Zero, true, scale) || IsLegalAddress(accessTy, null, .Zero, true, -scale))
					return true;
			}
		}
		return false;
	}

	/// Extends the narrower one to the type of the other.
	void ExtendToWider(ref SCEV a, ref SCEV b)
	{
		let aBits = mSE.GetTypeSizeInBits(a.mType);
		let bBits = mSE.GetTypeSizeInBits(b.mType);
		if (aBits > bBits)
			b = mSE.GetSignExtendExpr(b, a.mType);
		else if (aBits < bBits)
			a = mSE.GetSignExtendExpr(a, b.mType);
	}

	/// Change loop terminating condition to use the postinc iv when possible.
	void OptimizeTermConditions()
	{
		// We need a different set of heuristics for rotated and non-rotated loops. If a loop is rotated then the latch is also the
		// backedge, so inserting post-inc expressions just before the latch is ideal. To reduce live ranges it also makes sense to
		// rewrite terminating conditions to use post-inc expressions.
		//
		// If the loop is not rotated then the latch is not a backedge; the latch check is done in the loop head. Adding post-inc
		// expressions before the latch will cause overlapping live-ranges of pre-inc and post-inc expressions in the loop body. In
		// this case we do *not* want to use post-inc expressions in the latch check, and we want to insert post-inc expressions
		// before the backedge.
		let latch = mLoop.Latch;
		mIncrementPos = latch.Terminator;
		let exitings = mLoop.GetExitingBlocks(.. scope .());
		if (!exitings.Contains(latch))
			return;

		let postIncs = scope SetVector<Instruction>();
		for (let exiting in exitings)
		{
			// Get the terminating condition for the loop if possible. If we can, we want to change it to use a post-incremented
			// version of its induction variable, to allow coalescing the live ranges for the IV into one register value.
			let branch = exiting.Terminator;
			if (!branch.IsConditional)
				continue;
			var condition = branch.GetOperand(0) as Instruction;
			// If the argument to TermBr is an extractelement, then the source of that instruction is what's generated the condition.
			let isExtract = (condition != null) && (condition.mOpcode == .ExtractElement);
			if (isExtract)
				condition = condition.GetOperand(0) as Instruction;
			if (condition == null)
				continue;
			// Search IVUsesByStride to find Cond's IVUse if there is one.
			var use = FindIVUse(condition);
			if (use == null)
				continue;
			// If the trip count is computed in terms of a max (due to ScalarEvolution being unable to find a sufficient guard, for
			// example), change the loop comparison to use SLT or ULT instead of NE. One consequence of doing this now is that it
			// disrupts the count-down optimization. That's not always a bad thing though, because in such cases it may still be
			// worthwhile to avoid a max.
			if (condition.mOpcode == .ICmp)
				condition = OptimizeMax((CmpInst)condition, use);

			// If this exiting block dominates the latch block, it may also use the post-inc value if it won't be shared with other
			// uses. Conservatively avoid trying to use the post-inc value in non-latch exits if there may be pre-inc users in
			// intervening blocks.
			if (!mTree.Dominates(exiting, latch) || ((latch != exiting) && MayShareRecurrence(use, exiting)))
				continue;

			// It's possible for the setcc instruction to be anywhere in the loop, and possible for it to have multiple users. If it is
			// not immediately before the exiting block branch, move it.
			if ((condition is CmpInst) && (condition.mNext != branch) && !isExtract)
			{
				if (condition.HasOneUse)
					condition.MoveBefore(branch);
				else
				{
					// Clone the terminating condition and insert into the loopend.
					let old = condition;
					condition = old.Clone();
					condition.InsertBefore(branch);
					condition.SetName(scope $"{mLoop.Header.Name}.termcond");
					// Clone the IVUse, as the old use still exists!
					use = mIU.AddUser(condition, use.Operand);
					branch.ReplaceUsesOfWith(old, condition);
				}
			}
			// If we get to here, we know that we can transform the setcc instruction to use the post-incremented version of the IV,
			// allowing us to coalesce the live ranges for the IV correctly.
			use.TransformToPostInc(mLoop);
			mChanged = true;
			postIncs.Add(condition);
		}

		// Determine an insertion point for the loop induction variable increment. It must dominate all the post-inc comparisons we
		// just set up, and it must dominate the loop latch edge.
		for (let inst in postIncs)
			mIncrementPos = mTree.FindNearestCommonDominator(mIncrementPos, inst);
	}

	// Uses

	/// Determine if the given use can accommodate a fixup at the given offset and other details. If so, update the use and return
	/// true.
	bool ReconcileNewOffset(LSRUse use, Immediate offset, bool hasBase, LSRUseKind kind, MemAccessTy accessTy)
	{
		// Check for a mismatched kind. It's tempting to collapse mismatched kinds to something conservative, however this can
		// pessimize in the case that one of the uses will have all its uses outside the loop, for example.
		if (use.mKind != kind)
			return false;
		var min = use.mMinOffset;
		var max = use.mMaxOffset;
		var newAccessTy = accessTy;
		// Check for a mismatched access type, and fall back conservatively as needed.
		if ((kind == .Address) && (accessTy.mType != use.mAccessTy.mType))
			newAccessTy = .(accessTy.mType.mContext.VoidType, accessTy.mAddressSpace);

		// Conservatively assume HasBaseReg is true for now.
		if (offset.IsKnownLess(min))
		{
			if (!IsAlwaysFoldable(kind, newAccessTy, null, max - offset, hasBase))
				return false;
			min = offset;
		}
		else if (offset.IsKnownGreater(max))
		{
			if (!IsAlwaysFoldable(kind, newAccessTy, null, offset - min, hasBase))
				return false;
			max = offset;
		}
		if ((newAccessTy.mType != null) && (newAccessTy.mType.mKind == .Void) && (min.mIsScalable || max.mIsScalable))
			return false;

		use.mMinOffset = min;
		use.mMaxOffset = max;
		use.mAccessTy = newAccessTy;
		return true;
	}

	/// Return an LSRUse index and an offset value for a fixup which needs the given expression, with the given kind and optional
	/// access type. Either reuse an existing use or create a new one, as needed.
	int GetUse(ref SCEV expr, LSRUseKind kind, MemAccessTy accessTy, out Immediate offset)
	{
		let original = expr;
		offset = ExtractImmediate(ref expr);
		// Basic uses can't accept any offset, for example.
		if (!IsAlwaysFoldable(kind, accessTy, null, offset, true))
		{
			expr = original;
			offset = .Zero;
		}
		// A use may exist already with this base.
		if (mUseMap.TryGetValue(.(expr, kind), let known) && ReconcileNewOffset(mUses[known], offset, true, kind, accessTy))
			return known;
		let index = mUses.Count;
		mUseMap[.(expr, kind)] = index;
		mUses.Add(new .(kind, accessTy) { mMinOffset = offset, mMaxOffset = offset });
		return index;
	}

	/// Delete the given use from the Uses list. The last one takes its place.
	void DeleteUse(int index)
	{
		delete mUses[index];
		mUses.RemoveAtFast(index);
		mRegUses.SwapAndDropUse(index, mUses.Count);
	}

	/// Look for a use distinct from the original one which is has a formula that has the same registers as the given formula.
	LSRUse FindUseWithSimilarFormula(Formula original, LSRUse originalUse)
	{
		for (let use in mUses)
		{
			// Check whether this use is close enough to OrigLU, to see whether it's worthwhile looking through its formulae. Ignore
			// ICmpZero uses because they may contain formulae generated by GenerateICmpZeroScales, in which case adding fixup offsets
			// may be invalid.
			if ((use == originalUse) || (use.mKind == .ICmpZero) || (use.mKind != originalUse.mKind) || !(originalUse.mAccessTy == use.mAccessTy) ||
				(use.mWidestFixupType != originalUse.mWidestFixupType) || !use.HasFormulaWithSameRegs(original))
				continue;
			for (let formula in use.mFormulae)
			{
				// Check to see if this formula has the same registers and symbols as the original one.
				if (!HasSameRegs(formula.mBaseRegs, original.mBaseRegs) || (formula.mScaledReg != original.mScaledReg) || (formula.mBaseGV != original.mBaseGV) ||
					(formula.mScale != original.mScale) || !(formula.mUnfoldedOffset == original.mUnfoldedOffset))
					continue;
				if (formula.mBaseOffset.IsZero)
					return use;
				// This is the formula where all the registers and symbols matched; there aren't going to be any others. Since we
				// declined it, we can skip the rest of the formulae and proceed to the next use.
				break;
			}
		}
		return null;
	}

	static bool HasSameRegs(List<SCEV> a, List<SCEV> b)
	{
		if (a.Count != b.Count)
			return false;
		for (int i < a.Count)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	void CollectInterestingTypesAndFactors()
	{
		let strides = scope SetVector<SCEV>();
		// Collect interesting types and strides.
		let work = scope List<SCEV>();
		for (let use in mIU.mUses)
		{
			let expr = mIU.GetExpr(use);
			if (expr == null)
				continue;
			mTypes.Add(mSE.GetEffectiveSCEVType(expr.mType));
			// Add strides for mentioned loops.
			work.Add(expr);
			while (!work.IsEmpty)
			{
				let s = work.PopBack();
				if (let recurrence = s as SCEVAddRecExpr)
				{
					if (recurrence.mLoop == mLoop)
						strides.Add(recurrence.GetStepRecurrence(mSE));
					work.Add(recurrence.mOperands[0]);
				}
				else if (s is SCEVAddExpr)
					work.AddRange(s.mOperands);
			}
		}

		// Compute interesting factors from the set of interesting strides.
		for (int i < strides.Count)
		{
			for (int j = i + 1; j < strides.Count; j++)
			{
				var old = strides[i];
				var stride = strides[j];
				ExtendToWider(ref old, ref stride);
				var factor = LSRExpressions.GetExactSDiv(stride, old, mSE, true) as SCEVConstant;
				if (factor == null)
					factor = LSRExpressions.GetExactSDiv(old, stride, mSE, true) as SCEVConstant;
				if ((factor != null) && (factor.mValue.mValue.SignificantBits <= 64) && !factor.IsZero)
					mFactors.Add(factor.mValue.mValue.SExtValue);
			}
		}
		// If all uses use the same type, don't bother looking for truncation-based reuse.
		if (mTypes.Count == 1)
			mTypes.Clear();
	}
}
