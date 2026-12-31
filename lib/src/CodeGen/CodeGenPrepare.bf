// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

/// What a transformation did to the dominator tree.
enum ModifyDT
{
	/// Not Modify any DT.
	case NotModifyDT;
	/// Modify the Basic Block Dominator Tree.
	case ModifyBBDT;
	/// Modify the Instruction Dominator in a Basic Block, This usually means we move/delete/insert instruction in a Basic
	/// Block. So we should re-iterate instructions in such Basic Block.
	case ModifyInstDT;
}

/// This pass munges the code in the input function to better prepare it for SelectionDAG-based code generation. This works
/// around limitations in it's basic-block-at-a-time approach. It should eventually be removed.
/// What no target of ours asks for ends in an error: splitting GEPs with large offsets, promotion of extended addresses,
/// multiplications with overflow from halves, store(extractelement), instructions that extract bits.
class CodeGenPrepare
{
	const int cHugeFuncThreshold = 10000;

	public TargetLowering mTLI;
	TargetTransformInfo mTTI;
	TargetLibraryInfo mTLInfo;
	public LoopInfo mLI ~ delete _;
	public BlockFrequencyInfo mBFI ~ delete _;
	BranchProbabilityInfo mBPI ~ delete _;
	public ProfileSummaryInfo mPSI;
	/// As we scan instructions optimizing them, this is the next instruction
	/// to optimize. Transforms that can invalidate this should update it.
	Instruction mCurInstIterator;
	/// Keeps track of non-local addresses that have been sunk into a block.
	/// This allows us to avoid inserting duplicate code for blocks with
	/// multiple load/stores of the same address.
	WeakValueMap mSunkAddrs = new .() ~ delete _;
	/// Keeps track of all instructions inserted for the current function.
	public HashSet<Instruction> mInsertedInsts = new .() ~ delete _;
	/// Keeps track of the type of the related instruction before their
	/// promotion for the current function.
	public Dictionary<Instruction, PromotedType> mPromotedInsts = new .() ~ delete _;
	/// Keep track of instructions removed during promotion.
	HashSet<Instruction> mRemovedInsts = new .() ~ delete _;
	/// True if the function has the OptSize attribute.
	bool mOptSize;
	/// DataLayout for the Function being processed.
	public DataLayout mDL;
	/// Building the dominator tree can be expensive, so we only build it
	/// lazily and update it when required.
	DominatorTree mDT ~ delete _;
	/// If encounter huge function, we need to limit the build time.
	bool mIsHugeFunc;
	/// FreshBBs is like worklist, it collected the updated BBs which need
	/// to be optimized again.
	/// Note: Consider building time in this pass, when a BB updated, we need
	/// to insert such BB into FreshBBs for huge function.
	HashSet<BasicBlock> mFreshBBs = new .() ~ delete _;

	/// Runs f, which may delete instructions of a block, also the next one to look at.
	void ResetIteratorIfInvalidatedWhileCalling(BasicBlock bb, delegate void() f)
	{
		// Substituting can cause recursive simplifications, which can invalidate
		// our iterator.  Use a WeakTrackingVH to hold onto it in case this
		// happens.
		let curValue = mCurInstIterator;
		let iterHandle = scope WeakValue(curValue);
		f();
		// If the iterator instruction was recursively deleted, start over at the
		// start of the block.
		if (iterHandle.Value != curValue)
		{
			mCurInstIterator = bb.mFirst;
			mSunkAddrs.Clear();
		}
	}

	/// Get the DominatorTree, building if necessary.
	public DominatorTree GetDT(IRFunction f)
	{
		if (mDT == null)
			mDT = new DominatorTree(f);
		return mDT;
	}

	/// SelectOptimize has decided about selects already.
	bool mAreSelectsDone;

	void ResetDT() => DeleteAndNullify!(mDT);

	/// Returns whether anything changed.
	public static bool Run(IRFunction func, TargetLowering lowering, AnalysisManager analyses)
	{
		let summary = scope ProfileSummaryInfo(func.mModule);
		let pass = scope CodeGenPrepare();
		pass.mDL = func.DataLayout;
		pass.mTLI = lowering;
		pass.mTLInfo = analyses.Get<TargetLibraryInfo>(func);
		pass.mTTI = analyses.Get<TargetTransformInfo>(func);
		pass.mPSI = summary;
		pass.mAreSelectsDone = SelectOptimize.IsEnabled(analyses);
		pass.mLI = new LoopInfo(pass.GetDT(func));
		pass.mBPI = new BranchProbabilityInfo(func, pass.mLI, null, pass.mDT, scope PostDominatorTree(func));
		pass.mBFI = new BlockFrequencyInfo(func, pass.mBPI, pass.mLI);
		return pass.Run(func);
	}

	static void SetSectionPrefix(IRFunction func, StringView prefix)
	{
		let context = func.Context;
		func.SetMetadata((.)MDKind.SectionPrefix, context.GetTuple(context.GetMDString("section_prefix"), context.GetMDString(prefix)));
	}

	bool Run(IRFunction f)
	{
		var everMadeChange = false;
		mOptSize = f.HasOptSize;
		// Use the basic-block-sections profile to promote hot functions to .text.hot.
		let machine = mTLI.mTM;
		if (CodeGenTuning.sUsesSectionsForPrefix && (machine.mOptions.mBlockSections == .List) && machine.GetBlockSectionsProfile(f.mModule).IsFunctionHot(f.Name))
			SetSectionPrefix(f, "hot");
		// The hot attribute overwrites profile count based hotness while profile
		// counts based hotness overwrite the cold attribute.
		// This is a conservative behabvior.
		else if (f.HasFnAttribute(.Hot) || mPSI.IsFunctionHotInCallGraph(f, mBFI))
			SetSectionPrefix(f, "hot");
		// If PSI shows this function is not hot, we will placed the function
		// into unlikely section if (1) PSI shows this is a cold function, or
		// (2) the function has a attribute of cold.
		else if (mPSI.IsFunctionColdInCallGraph(f, mBFI) || f.HasFnAttribute(.Cold))
			SetSectionPrefix(f, "unlikely");
		/// This optimization identifies DIV instructions that can be
		/// profitably bypassed and carried out with a shorter, faster divide.
		if (!mOptSize && !mPSI.HasHugeWorkingSetSize && !mTLI.mBypassSlowDivWidths.IsEmpty)
		{
			let bypassWidths = mTLI.mBypassSlowDivWidths;
			var bb = f.mFirst;
			while (bb != null)
			{
				// bypassSlowDivision may create new BBs, but we don't want to reapply the
				// optimization to those blocks.
				let next = bb.mNext;
				if (!mPSI.ShouldOptimizeForSize(bb, mBFI))
					everMadeChange |= BypassSlowDivision.Run(bb, bypassWidths);
				bb = next;
			}
		}
		// Get rid of @llvm.assume builtins before attempting to eliminate empty
		// blocks, since there might be blocks that only contain @llvm.assume calls
		// (plus arguments that we can get rid of).
		everMadeChange |= EliminateAssumptions(f);
		// Eliminate blocks that contain only PHI nodes and an
		// unconditional branch.
		everMadeChange |= EliminateMostlyEmptyBlocks(f);
		// Split conditions of branches early, so that FastISel can handle them.
		everMadeChange |= SplitBranchCondition(f);
		// Split some critical edges where one of the sources is an indirect branch,
		// to help generate sane code for PHIs involving such edges.
		everMadeChange |= CriticalEdges.SplitIndirectBr(f);
		// If we are optimzing huge function, we need to consider the build time.
		// Because the basic algorithm's complex is near O(N!).
		mIsHugeFunc = f.NumBlocks > cHugeFuncThreshold;
		// Transformations above may invalidate dominator tree and/or loop info.
		ResetDT();
		delete mLI;
		mLI = new LoopInfo(GetDT(f));
		var madeChange = true;
		var funcIterated = false;
		while (madeChange)
		{
			madeChange = false;
			BasicBlock nextBB;
			for (var bb = f.mFirst; bb != null; bb = nextBB)
			{
				nextBB = bb.mNext;
				if (funcIterated && !mFreshBBs.Contains(bb))
					continue;
				ModifyDT modifiedDTOnIteration = .NotModifyDT;
				let changed = OptimizeBlock(bb, ref modifiedDTOnIteration);
				if (modifiedDTOnIteration == .ModifyBBDT)
					ResetDT();
				madeChange |= changed;
				if (mIsHugeFunc)
				{
					// If the BB is updated, it may still has chance to be optimized.
					// This usually happen at sink optimization.
					// For example:
					// bb0：
					// %and = and i32 %a, 4
					// %cmp = icmp eq i32 %and, 0
					// If the %cmp sink to other BB, the %and will has chance to sink.
					if (changed)
						mFreshBBs.Add(bb);
					else if (funcIterated)
						mFreshBBs.Remove(bb);
				}
				else
				{
					// For small/normal functions, we restart BB iteration if the dominator
					// tree of the Function was changed.
					if (modifiedDTOnIteration != .NotModifyDT)
						break;
				}
			}
			// We have iterated all the BB in the (only work for huge) function.
			funcIterated = mIsHugeFunc;
			madeChange |= OptimizePhiTypes(f);
			if (madeChange)
				EliminateFallThrough(f, mDT);
			// Really free removed instructions during promotion.
			for (let i in mRemovedInsts)
				i.EraseFromParent();
			everMadeChange |= madeChange;
			mRemovedInsts.Clear();
		}
		mSunkAddrs.Clear();
		if (!CodeGenTuning.sDisablePrepareBranches)
		{
			madeChange = false;
			// Use a set vector to get deterministic iteration order. The order the
			// blocks are removed may affect whether or not PHI nodes in successors
			// are removed.
			let workList = scope SetVector<BasicBlock>();
			for (let bb in f.Blocks)
			{
				let successors = bb.GetSuccessors(.. scope .());
				madeChange |= Local.ConstantFoldTerminator(bb, true);
				if (!madeChange)
					continue;
				for (let succ in successors)
				{
					if (!succ.HasPredecessors)
						workList.Add(succ);
				}
			}
			// Delete the dead blocks and any of their dead successors.
			madeChange |= !workList.IsEmpty;
			while (!workList.IsEmpty)
			{
				let bb = workList.PopBack();
				let successors = bb.GetSuccessors(.. scope .());
				var dead = bb;
				BasicBlockUtils.DeleteDeadBlocks(.(&dead, 1));
				for (let succ in successors)
				{
					if (!succ.HasPredecessors)
						workList.Add(succ);
				}
			}
			// Merge pairs of basic blocks with unconditional branches, connected by
			// a single edge.
			if (everMadeChange || madeChange)
				madeChange |= EliminateFallThrough(f);
			everMadeChange |= madeChange;
		}
		if (!CodeGenTuning.sDisablePrepareRelocates)
			everMadeChange |= SimplifyRelocates(f);
		// Do this last to clean up use-before-def scenarios introduced by other
		// preparatory transforms.
		everMadeChange |= PlaceDbgValues(f);
		everMadeChange |= PlacePseudoProbes(f);
		return everMadeChange;
	}

	bool EliminateAssumptions(IRFunction f)
	{
		var madeChange = false;
		for (let bb in f.Blocks)
		{
			mCurInstIterator = bb.mFirst;
			while (mCurInstIterator != null)
			{
				let i = mCurInstIterator;
				mCurInstIterator = i.mNext;
				let assume = AsAssumeInst(i);
				if (assume != null)
				{
					madeChange = true;
					let operand = assume.GetOperand(0);
					assume.EraseFromParent();
					ResetIteratorIfInvalidatedWhileCalling(bb, scope () =>
					{
						Local.RecursivelyDeleteTriviallyDeadInstructions(operand, mTLInfo);
					});
				}
			}
		}
		return madeChange;
	}

	/// Merge basic blocks which are connected by a single edge, where one of the
	/// basic blocks has a single successor pointing to the other basic block,
	/// which has a single predecessor.
	bool EliminateFallThrough(IRFunction f, DominatorTree dt = null)
	{
		var changed = false;
		// Scan all of the blocks in the function, except for the entry block.
		// Use a temporary array to avoid iterator being invalidated when
		// deleting blocks.
		let blocks = scope List<BasicBlock>();
		for (var block = f.mFirst.mNext; block != null; block = block.mNext)
			blocks.Add(block);
		let preds = scope SetVector<BasicBlock>();
		for (let bb in blocks)
		{
			// If the destination block has a single pred, then this is a trivial
			// edge, just collapse it.
			let singlePred = bb.SinglePredecessor;
			// Don't merge if BB's address is taken.
			if ((singlePred == null) || (singlePred == bb) || bb.HasAddressTaken)
				continue;
			// Make an effort to skip unreachable blocks.
			if ((dt != null) && !dt.IsReachable(bb))
				continue;
			let term = AsBranchInst(singlePred.Terminator);
			if ((term != null) && (term.NumOperands != 3))
			{
				changed = true;
				// Merge BB into SinglePred and delete it.
				preds.Remove(bb);
				preds.Add(singlePred);
				if (mIsHugeFunc)
				{
					// Update FreshBBs to optimize the merged BB.
					mFreshBBs.Add(singlePred);
					mFreshBBs.Remove(bb);
				}
				BasicBlockUtils.MergeBlockIntoPredecessor(bb, dt, mLI);
			}
		}
		// (Repeatedly) merging blocks into their predecessors can create redundant
		// debug intrinsics.
		if (!preds.IsEmpty)
		{
			let linkedIDs = DebugInfo.GetLinkedIDs(f, .. scope .());
			for (let pred in preds)
				BasicBlockUtils.RemoveRedundantDbgRecords(pred, linkedIDs);
		}
		return changed;
	}

	/// Find a destination block from BB if BB is mergeable empty block.
	BasicBlock FindDestBlockOfMergeableEmptyBlock(BasicBlock bb)
	{
		// If this block doesn't end with an uncond branch, ignore it.
		let bi = AsBranchInst(bb.Terminator);
		if ((bi == null) || (bi.NumOperands != 1))
			return null;
		// If the instruction before the branch (skipping debug info) isn't a phi
		// node, then other stuff is happening here.
		Instruction bbi = bi;
		if (bbi != bb.mFirst)
		{
			bbi = bbi.mPrev;
			if (!(bbi is PHINode))
				return null;
		}
		// Do not break infinite loops.
		var destBB = bi.GetSuccessor(0);
		if (destBB == bb)
			return null;
		if (!CanMergeBlocks(bb, destBB))
			destBB = null;
		return destBB;
	}

	/// Eliminate blocks that contain only PHI nodes, debug info directives, and an
	/// unconditional branch. Passes before isel (e.g. LSR/loopsimplify) often split
	/// edges in ways that are non-optimal for isel. Start by eliminating these
	/// blocks so we can split them the way we want them.
	bool EliminateMostlyEmptyBlocks(IRFunction f)
	{
		let preheaders = scope HashSet<BasicBlock>();
		let loopList = scope List<Loop>();
		for (let loop in mLI.mTopLevel)
			loopList.Add(loop);
		while (!loopList.IsEmpty)
		{
			let l = loopList.PopBack();
			for (let inner in l.mSubLoops)
				loopList.Add((Loop)inner);
			let preheader = l.Preheader;
			if (preheader != null)
				preheaders.Add(preheader);
		}
		var madeChange = false;
		// Copy blocks into a temporary array to avoid iterator invalidation issues
		// as we remove them.
		// Note that this intentionally skips the entry block.
		let blocks = scope List<WeakValue>();
		defer { ClearAndDeleteItems!(blocks); }
		for (var block = f.mFirst.mNext; block != null; block = block.mNext)
		{
			// Delete phi nodes that could block deleting other empty blocks.
			if (!CodeGenTuning.sDisableDeletingPHIs)
				madeChange |= BasicBlockUtils.DeleteDeadPHIs(block, mTLInfo);
			blocks.Add(new WeakValue(block));
		}
		for (let block in blocks)
		{
			let bb = block.Value as BasicBlock;
			if (bb == null)
				continue;
			let destBB = FindDestBlockOfMergeableEmptyBlock(bb);
			if ((destBB == null) || !IsMergingEmptyBlockProfitable(bb, destBB, preheaders.Contains(bb)))
				continue;
			EliminateMostlyEmptyBlock(bb);
			madeChange = true;
		}
		return madeChange;
	}

	bool IsMergingEmptyBlockProfitable(BasicBlock bb, BasicBlock destBB, bool isPreheader)
	{
		// Do not delete loop preheaders if doing so would create a critical edge.
		// Loop preheaders can be good locations to spill registers. If the
		// preheader is deleted and we create a critical edge, registers may be
		// spilled in the loop body instead.
		if (!CodeGenTuning.sDisablePreheaderProtection && isPreheader && !((bb.SinglePredecessor != null) && (bb.SinglePredecessor.SingleSuccessor != null)))
			return false;
		// Skip merging if the block's successor is also a successor to any callbr
		// that leads to this block.
		// FIXME: Is this really needed? Is this a correctness issue?
		for (let pred in bb.GetPredecessors(.. scope .()))
		{
			if (IsCallBrInst(pred.Terminator) && pred.GetSuccessors(.. scope .()).Contains(destBB))
				return false;
		}
		// Try to skip merging if the unique predecessor of BB is terminated by a
		// switch or indirect branch instruction, and BB is used as an incoming block
		// of PHIs in DestBB. In such case, merging BB and DestBB would cause ISel to
		// add COPY instructions in the predecessor of BB instead of BB (if it is not
		// merged). Note that the critical edge created by merging such blocks wont be
		// split in MachineSink because the jump table is not analyzable. By keeping
		// such empty block (BB), ISel will place COPY instructions in BB, not in the
		// predecessor of BB.
		let pred = bb.UniquePredecessor;
		if ((pred == null) || !(IsSwitchInst(pred.Terminator) || IsIndirectBrInst(pred.Terminator)))
			return true;
		if (bb.Terminator != bb.FirstNonPhi)
			return true;
		// We use a simple cost heuristic which determine skipping merging is
		// profitable if the cost of skipping merging is less than the cost of
		// merging : Cost(skipping merging) < Cost(merging BB), where the
		// Cost(skipping merging) is Freq(BB) * (Cost(Copy) + Cost(Branch)), and
		// the Cost(merging BB) is Freq(Pred) * Cost(Copy).
		// Assuming Cost(Copy) == Cost(Branch), we could simplify it to :
		//   Freq(Pred) / Freq(BB) > 2.
		// Note that if there are multiple empty blocks sharing the same incoming
		// value for the PHIs in the DestBB, we consider them together. In such
		// case, Cost(merging BB) will be the sum of their frequencies.
		if (!(destBB.mFirst is PHINode))
			return true;
		let sameIncomingValueBBs = scope HashSet<BasicBlock>();
		// Find all other incoming blocks from which incoming values of all PHIs in
		// DestBB are the same as the ones from BB.
		for (let destBBPred in destBB.GetPredecessors(.. scope .()))
		{
			if (destBBPred == bb)
				continue;
			bool isSame = true;
			for (let destPN in destBB.Phis)
				isSame &= destPN.GetValueFor(bb) == destPN.GetValueFor(destBBPred);
			if (isSame)
				sameIncomingValueBBs.Add(destBBPred);
		}
		// See if all BB's incoming values are same as the value from Pred. In this
		// case, no reason to skip merging because COPYs are expected to be place in
		// Pred already.
		if (sameIncomingValueBBs.Contains(pred))
			return true;
		let predFreq = mBFI[pred];
		var bbFreq = mBFI[bb];
		for (let sameValueBB in sameIncomingValueBBs)
		{
			if ((sameValueBB.UniquePredecessor == pred) && (destBB == FindDestBlockOfMergeableEmptyBlock(sameValueBB)))
				bbFreq += mBFI[sameValueBB];
		}
		if (bbFreq.mValue > uint64.MaxValue / (uint64)CodeGenTuning.sFrequencyRatioToSkipMerge)
			return true;
		return predFreq.mValue <= bbFreq.mValue * (uint64)CodeGenTuning.sFrequencyRatioToSkipMerge;
	}

	/// Return true if we can merge BB into DestBB if there is a single
	/// unconditional branch between them, and BB contains no other non-phi
	/// instructions.
	bool CanMergeBlocks(BasicBlock bb, BasicBlock destBB)
	{
		// We only want to eliminate blocks whose phi nodes are used by phi nodes in
		// the successor.  If there are more complex condition (e.g. preheaders),
		// don't mess around with them.
		for (let pn in bb.Phis)
		{
			for (let u in pn.Users)
			{
				let ui = (Instruction)u;
				if ((ui.mParent != destBB) || !(ui is PHINode))
					return false;
				// If User is inside DestBB block and it is a PHINode then check
				// incoming value. If incoming value is not from BB then this is
				// a complex condition (e.g. preheaders) we want to avoid here.
				if (ui.mParent == destBB)
				{
					if (let upn = ui as PHINode)
					{
						for (int i < upn.NumIncoming)
						{
							let insn = upn.GetIncomingValue(i) as Instruction;
							if ((insn != null) && (insn.mParent == bb) && (insn.mParent != upn.GetIncomingBlock(i)))
								return false;
						}
					}
				}
			}
		}
		// If BB and DestBB contain any common predecessors, then the phi nodes in BB
		// and DestBB may have conflicting incoming values for the block.  If so, we
		// can't merge the block.
		let destBBPN = destBB.mFirst as PHINode;
		if (destBBPN == null)
			return true;
		// no conflict.
		// Collect the preds of BB.
		let bbPreds = scope HashSet<BasicBlock>();
		if (let bbpn = bb.mFirst as PHINode)
		{
			// It is faster to get preds from a PHI than with pred_iterator.
			for (int i < bbpn.NumIncoming)
				bbPreds.Add(bbpn.GetIncomingBlock(i));
		}
		else
			{
			for (let pred in bb.GetPredecessors(.. scope .()))
				bbPreds.Add(pred);
		}
		// Walk the preds of DestBB.
		for (int i < destBBPN.NumIncoming)
		{
			let pred = destBBPN.GetIncomingBlock(i);
			if (bbPreds.Contains(pred))
			{
				// Common predecessor?
				for (let pn in destBB.Phis)
				{
					let v1 = pn.GetValueFor(pred);
					var v2 = pn.GetValueFor(bb);
					// If V2 is a phi node in BB, look up what the mapped value will be.
					if (let v2pn = v2 as PHINode)
					{
						if (v2pn.mParent == bb)
							v2 = v2pn.GetValueFor(pred);
					}
					// If there is a conflict, bail out.
					if (v1 != v2)
						return false;
				}
			}
		}
		return true;
	}

	/// Replace all old uses with new ones, and push the updated BBs into FreshBBs.
	void ReplaceAllUses(Value old, Value newValue)
	{
		if (mIsHugeFunc && (old is Instruction))
		{
			for (let user in old.Users)
				mFreshBBs.Add(((Instruction)user).mParent);
		}
		old.ReplaceAllUsesWith(newValue);
	}

	/// Eliminate a basic block that has only phi's and an unconditional branch in
	/// it.
	void EliminateMostlyEmptyBlock(BasicBlock bb)
	{
		let bi = (Instruction)bb.Terminator;
		let destBB = bi.GetSuccessor(0);
		// If the destination block has a single pred, then this is a trivial edge,
		// just collapse it.
		let singlePred = destBB.SinglePredecessor;
		if (singlePred != null)
		{
			if (singlePred != destBB)
			{
				// Note: BB(=SinglePred) will not be deleted on this path.
				// DestBB(=its single successor) is the one that was deleted.
				if (mIsHugeFunc)
				{
					// Update FreshBBs to optimize the merged BB.
					mFreshBBs.Add(singlePred);
					mFreshBBs.Remove(destBB);
				}
				// Merge DestBB into SinglePred/BB and delete it.
				BasicBlockUtils.MergeBlockIntoPredecessor(destBB);
				return;
			}
		}
		// Otherwise, we have multiple predecessors of BB.  Update the PHIs in DestBB
		// to handle the new incoming edges it is about to have.
		for (let pn in destBB.Phis)
		{
			// Remove the incoming value for BB, and remember it.
			let inVal = pn.GetValueFor(bb);
			pn.RemoveIncoming(pn.GetBlockIndex(bb));
			// Two options: either the InVal is a phi node defined in BB or it is some
			// value that dominates BB.
			let inValPhi = inVal as PHINode;
			if ((inValPhi != null) && (inValPhi.mParent == bb))
			{
				// Add all of the input values of the input PHI as inputs of this phi.
				for (int i < inValPhi.NumIncoming)
					pn.AddIncoming(inValPhi.GetIncomingValue(i), inValPhi.GetIncomingBlock(i));
			}
			else
			{
				// Otherwise, add one instance of the dominating value for each edge that
				// we will be adding.
				if (let bbpn = bb.mFirst as PHINode)
				{
					for (int i < bbpn.NumIncoming)
						pn.AddIncoming(inVal, bbpn.GetIncomingBlock(i));
				}
				else
				{
					for (let pred in bb.GetPredecessors(.. scope .()))
						pn.AddIncoming(inVal, pred);
				}
			}
		}
		// Preserve loop Metadata.
		if (bi.GetMetadata((.)MDKind.Loop) != null)
		{
			for (let pred in bb.GetPredecessors(.. scope .()))
				pred.Terminator.CopyMetadata(bi, .Loop);
		}
		// The PHIs are now updated, change everything that refers to BB to use
		// DestBB and remove BB.
		bb.ReplaceAllUsesWith(destBB);
		bb.EraseFromParent();
	}

	bool OptimizeInst(Instruction i, ref ModifyDT modifiedDT)
	{
		var i;
		var anyChange = false;
		anyChange = FixupDbgVariableRecordsOnInst(i);
		// Bail out if we inserted the instruction to prevent optimizations from
		// stepping on each other's toes.
		if (mInsertedInsts.Contains(i))
			return anyChange;
		// TODO: Move into the switch on opcode below here.
		if (let p = i as PHINode)
		{
			// It is possible for very late stage optimizations (such as SimplifyCFG)
			// to introduce PHI nodes too late to be cleaned up.  If we detect such a
			// trivial PHI, go ahead and zap it here.
			let v = InstructionSimplify.Simplify(p, SimplifyQuery(mDL, mTLInfo));
			if (v != null)
			{
				ReplaceAllUses(p, v);
				p.EraseFromParent();
				return true;
			}
			return anyChange;
		}
		let ci = AsCastInst(i);
		if (ci != null)
		{
			// If the source of the cast is a constant, then this should have
			// already been constant folded.  The only reason NOT to constant fold
			// it is if something (e.g. LSR) was careful to place the constant
			// evaluation in a block other than then one that uses it (e.g. to hoist
			// the address of globals out of a loop).  If this is the case, we don't
			// want to forward-subst the cast.
			if (ci.GetOperand(0) is Constant)
				return anyChange;
			if (OptimizeNoopCopyExpression(ci))
				return true;
			if ((IsUIToFPInst(i) || IsSIToFPInst(i) || IsFPToUIInst(i) || IsTruncInst(i)) &&
				mTLI.OptimizeExtendOrTruncateConversion(i, mLI.GetLoop(i.mParent), mTTI))
				return true;
			if (IsZExtInst(i) || IsSExtInst(i))
			{
				/// Sink a zext or sext into its user blocks if the target type doesn't
				/// fit in one register
				if (mTLI.GetTypeAction(mTLI.GetValueType(mDL, ci.mType)) == .ExpandInteger)
					return SinkCast(ci);
				else
				{
					if (mTLI.OptimizeExtendOrTruncateConversion(i, mLI.GetLoop(i.mParent), mTTI))
						return true;
					let madeChange = OptimizeExt(ref i);
					return madeChange | OptimizeExtUses(i);
				}
			}
			return anyChange;
		}
		if (let cmp = i as CmpInst)
		{
			if (OptimizeCmp(cmp, ref modifiedDT))
				return true;
		}
		if (Match(i, m_URem(m_Value(), m_Value())))
		{
			if (OptimizeURem(i))
				return true;
		}
		let li = AsLoadInst(i);
		if (li != null)
		{
			li.SetMetadata((.)MDKind.InvariantGroup, null);
			var modified = OptimizeLoadExt(li);
			let asValue = li.Pointer.mType.AddressSpace;
			modified |= OptimizeMemoryInst(i, i.GetOperand(0), li.mType, asValue);
			return modified;
		}
		let si = AsStoreInst(i);
		if (si != null)
		{
			if (SplitMergedValStore(si))
				return true;
			si.SetMetadata((.)MDKind.InvariantGroup, null);
			let asValue = si.Pointer.mType.AddressSpace;
			return OptimizeMemoryInst(i, si.GetOperand(1), si.GetOperand(0).mType, asValue);
		}
		let rmw = AsAtomicRMWInst(i);
		if (rmw != null)
		{
			let asValue = rmw.Pointer.mType.AddressSpace;
			return OptimizeMemoryInst(i, rmw.Pointer, rmw.mType, asValue);
		}
		let cmpX = AsAtomicCmpXchgInst(i);
		if (cmpX != null)
		{
			let asValue = cmpX.Pointer.mType.AddressSpace;
			return OptimizeMemoryInst(i, cmpX.Pointer, cmpX.GetOperand(1).mType, asValue);
		}
		let binOp = AsBinaryOperator(i);
		if ((binOp != null) && (binOp.mOpcode == .And) && SinkAndCmp0Expression(binOp))
			return true;
		if ((binOp != null) && mTLI.mHasExtractBitsInsn && binOp.IsShift)
			CodeGenError.Fatal("sinking of shifts that extract bits");
		if (let gepi = i as GetElementPtrInst)
		{
			if (gepi.HasAllZeroIndices)
			{
				/// The GEP operand must be a pointer, so must its result -> BitCast
				let nc = new Instruction(.BitCast, gepi.mType, gepi.GetOperand(0));
				nc.InsertBefore(gepi);
				nc.SetName(gepi.Name);
				nc.DebugLoc = gepi.DebugLoc;
				ReplaceAllUses(gepi, nc);
				Local.RecursivelyDeleteTriviallyDeadInstructions(gepi, mTLInfo);
				OptimizeInst(nc, ref modifiedDT);
				return true;
			}
			if (TryUnmergingGEPsAcrossIndirectBr(gepi, mTTI))
				return true;
		}
		let fi = AsFreezeInst(i);
		if (fi != null)
		{
			// freeze(icmp a, const)) -> icmp (freeze a), const
			// This helps generate efficient conditional jumps.
			Instruction cmpI = null;
			let ii = AsICmpInst(fi.GetOperand(0));
			if (ii != null)
				cmpI = ii;
			else
			{
				let f = AsFCmpInst(fi.GetOperand(0));
				if (f != null)
					cmpI = (f.FastMathFlags.mFlags == .None) ? f : null;
			}
			if ((cmpI != null) && cmpI.HasOneUse)
			{
				let op0 = cmpI.GetOperand(0);
				let op1 = cmpI.GetOperand(1);
				let const0 = (op0 is ConstantInt) || (op0 is ConstantFP) || (op0 is ConstantPointerNull);
				let const1 = (op1 is ConstantInt) || (op1 is ConstantFP) || (op1 is ConstantPointerNull);
				if (const0 || const1)
				{
					if (!const0 || !const1)
					{
						let frozen = const0 ? op1 : op0;
						let f = new Instruction(.Freeze, frozen.mType, frozen);
						f.InsertBefore(cmpI);
						f.TakeName(fi);
						cmpI.SetOperand(const0 ? 1 : 0, f);
					}
					ReplaceAllUses(fi, cmpI);
					fi.EraseFromParent();
					return true;
				}
			}
			return anyChange;
		}
		if (TryToSinkFreeOperands(i))
			return true;
		switch (i.mOpcode)
		{
		case .Shl, .LShr, .AShr:
			return OptimizeShiftInst(i);
		case .Call:
			return OptimizeCallInst((CallBase)i, ref modifiedDT);
		case .Select:
			return OptimizeSelectInst(i);
		case .ShuffleVector:
			return OptimizeShuffleVectorInst((ShuffleVectorInst)i);
		case .Switch:
			return OptimizeSwitchInst(i);
		case .Br:
			if (mTLI.PreferZeroCompareBranch)
				CodeGenError.Fatal("branches on comparisons with zero");
		default:
		}
		return anyChange;
	}

	/// Given an OR instruction, check to see if this is a bitreverse
	/// idiom. If so, insert the new intrinsic and return true.
	bool MakeBitReverse(Instruction i)
	{
		if (!(i.mType.IsInteger) || !mTLI.IsOperationLegalOrCustom(ISD.BITREVERSE, mTLI.GetValueType(mDL, i.mType, true)))
			return false;
		let insts = scope List<Instruction>();
		if (!Local.RecognizeBSwapOrBitReverseIdiom(i, false, true, insts))
			return false;
		let lastInst = insts.Back;
		ReplaceAllUses(i, lastInst);
		Local.RecursivelyDeleteTriviallyDeadInstructions(i, mTLInfo);
		return true;
	}

	/// In this pass we look for GEP and cast instructions that are used
	/// across basic blocks and rewrite them to improve basic-block-at-a-time
	/// selection.
	bool OptimizeBlock(BasicBlock bb, ref ModifyDT modifiedDT)
	{
		mSunkAddrs.Clear();
		var madeChange = false;
		repeat
		{
			mCurInstIterator = bb.mFirst;
			modifiedDT = .NotModifyDT;
			while (mCurInstIterator != null)
			{
				let i = mCurInstIterator;
				mCurInstIterator = i.mNext;
				madeChange |= OptimizeInst(i, ref modifiedDT);
				if (modifiedDT != .NotModifyDT)
				{
					// For huge function we tend to quickly go though the inner optmization
					// opportunities in the BB. So we go back to the BB head to re-optimize
					// each instruction instead of go back to the function head.
					if (mIsHugeFunc)
					{
						ResetDT();
						GetDT(bb.mFunc);
						break;
					}
					else
						return true;
				}
			}
		}
		while (modifiedDT == .ModifyInstDT);
		var madeBitReverse = true;
		while (madeBitReverse)
		{
			madeBitReverse = false;
			for (var i = bb.mLast; i != null; i = i.mPrev)
			{
				if (MakeBitReverse(i))
				{
					madeBitReverse = true;
					madeChange = true;
					break;
				}
			}
		}
		madeChange |= DupRetToEnableTailCallOpts(bb, ref modifiedDT);
		return madeChange;
	}

	bool FixupDbgVariableRecordsOnInst(Instruction inst)
	{
		if (!inst.HasDbgRecords)
			return false;
		var anyChange = false;
		for (let record in inst.mDbgRecords)
		{
			if ((record.mKind == "value") || record.IsAssign)
				anyChange |= FixupDbgVariableRecord(record);
		}
		return anyChange;
	}

	/// FIXME: should updating debug-info really cause the "changed" flag to fire,
	/// which can cause a function to be reprocessed?
	bool FixupDbgVariableRecord(DbgRecord record)
	{
		// Does this DbgVariableRecord refer to a sunk address calculation?
		var anyChange = false;
		for (let location in record.GetLocationValues(.. scope .()))
		{
			let sunkAddr = mSunkAddrs[location];
			if (sunkAddr != null)
			{
				// Point dbg.value at locally computed address, which should give the best
				// opportunity to be accurately lowered. This update may change the type
				// of pointer being referred to; however this makes no difference to
				// debugging information, and we can't generate bitcasts that may affect
				// codegen.
				record.ReplaceLocationValue(location, sunkAddr);
				anyChange = true;
			}
		}
		return anyChange;
	}

	static void MoveBehind(DbgRecord record, Instruction inst)
	{
		record.mInst.mDbgRecords.Remove(record);
		let block = inst.mParent;
		let isPhi = inst is PHINode;
		let next = isPhi ? block.FirstInsertionPoint : inst.mNext;
		next.AbsorbDbgRecords(scope List<DbgRecord>()..Add(record), !isPhi);
	}

	/// A llvm.dbg.value may be using a value before its definition, due to
	/// optimizations in this pass and others. Scan for such dbg.values, and rescue
	/// them by moving the dbg.value to immediately after the value definition.
	/// FIXME: Ideally this should never be necessary, and this has the potential
	/// to re-order dbg.value intrinsics.
	bool PlaceDbgValues(IRFunction f)
	{
		var madeChange = false;
		let dt = scope DominatorTree(f);
		void Process(DbgRecord record, Instruction position)
		{
			let insts = scope List<Instruction>();
			for (let value in record.GetLocationValues(.. scope .()))
			{
				if (let inst = value as Instruction)
					insts.Add(inst);
			}
			// This item may depend on multiple instructions, complicating any
			// potential sink. This block takes the defensive approach, opting to
			// "undef" the item if it has more than one instruction and any of them do
			// not dominate iem.
			for (let inst in insts)
			{
				if (inst.IsTerminator)
					continue;
				// If VI is a phi in a block with an EHPad terminator, we can't insert
				// after it.
				if ((inst is PHINode) && inst.mParent.Terminator.IsEHPad)
					continue;
				// If the defining instruction dominates the dbg.value, we do not need
				// to move the dbg.value.
				if (dt.Dominates(inst, position))
					continue;
				// If we depend on multiple instructions and any of them doesn't
				// dominate this DVI, we probably can't salvage it: moving it to
				// after any of the instructions could cause us to lose the others.
				if (insts.Count > 1)
				{
					record.KillLocation();
					break;
				}
				MoveBehind(record, inst);
				madeChange = true;
			}
		}
		for (let bb in f.Blocks)
		{
			for (let inst in bb.Instructions)
			{
				if (!inst.HasDbgRecords)
					continue;
				for (let record in scope List<DbgRecord>(inst.mDbgRecords.GetEnumerator()))
				{
					if (record.mKind == "value")
						Process(record, inst);
				}
			}
		}
		return madeChange;
	}

	/// Group scattered pseudo probes in a block to favor SelectionDAG. Scattered
	/// probes can be chained dependencies of other regular DAG nodes and block DAG
	/// combine optimizations.
	bool PlacePseudoProbes(IRFunction f)
	{
		var madeChange = false;
		for (let block in f.Blocks)
		{
			// Move the rest probes to the beginning of the block.
			var firstInst = block.FirstInsertionPoint;
			while ((firstInst != null) && firstInst.IsDebugOrPseudoInst)
				firstInst = firstInst.mNext;
			var next = firstInst?.mNext;
			while (next != null)
			{
				let inst = next;
				next = inst.mNext;
				if (inst.IntrinsicID == .Pseudoprobe)
				{
					inst.MoveBefore(firstInst);
					madeChange = true;
				}
			}
		}
		return madeChange;
	}
}
