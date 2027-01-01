// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanConstruction.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

/// Builds a plan whose control flow is that of the original loop, with one VPInstruction for each instruction.
class PlainCFGBuilder
{
	Loop mLoop;
	LoopInfo mLoopInfo;
	/// Tells the scopes of accesses that runtime checks prove to be different. May be null.
	LoopVersioning mVersioning;
	VPlan mPlan;
	VPBuilder mBuilder = new .() ~ delete _;
	Dictionary<BasicBlock, VPBasicBlock> mBlocks = new .() ~ delete _;
	Dictionary<Value, VPValue> mValues = new .() ~ delete _;
	List<PHINode> mPhisToFix = new .() ~ delete _;

	public this(Loop loop, LoopInfo loopInfo, LoopVersioning versioning)
	{
		mLoop = loop;
		mLoopInfo = loopInfo;
		mVersioning = versioning;
	}

	void SetPredecessors(VPBasicBlock to, BasicBlock block)
	{
		let preds = scope List<BasicBlock>();
		block.GetPredecessors(preds);
		for (let pred in preds)
			to.mPreds.Add(GetBlock(pred));
	}

	bool IsHeader(BasicBlock block) => mLoopInfo.GetLoop(block)?.Header == block;

	void FixHeaderPhis()
	{
		for (let phi in mPhisToFix)
		{
			let recipe = (VPInstruction)mValues[phi];
			let preds = scope List<BasicBlock>();
			phi.mParent.GetPredecessors(preds);
			for (let pred in preds)
				recipe.AddOperand(GetOperand(phi.GetValueFor(pred)));
		}
	}

	VPBasicBlock GetBlock(BasicBlock block)
	{
		if (mBlocks.TryGetValue(block, let known))
			return known;
		let result = mPlan.CreateBasicBlock(block.Name);
		mBlocks[block] = result;
		return result;
	}

	/// Values without a recipe are from outside the loop.
	VPValue GetOperand(Value value)
	{
		if (mValues.TryGetValue(value, let known))
			return known;
		let result = mPlan.GetOrAddLiveIn(value);
		mValues[value] = result;
		return result;
	}

	void CreateInstructions(VPBasicBlock to, BasicBlock block)
	{
		mBuilder.SetInsertPoint(to);
		let operands = scope List<VPValue>();
		for (let inst in block.Instructions)
		{
			operands.Clear();
			var metadata = VPIRMetadata();
			defer delete metadata.mItems;
			if (inst.mOpcode == .Br)
			{
				if (inst.NumSuccessors == 1)
					continue;
				metadata.AddFrom(inst);
				mBuilder.CreateNaryOp(.BranchOnCond, .(scope VPValue[](GetOperand(inst.GetOperand(0)))), inst, .(), metadata, inst.DebugLoc);
				continue;
			}
			if (let phi = inst as PHINode)
			{
				let recipe = mBuilder.CreateScalarPhi(default, phi.DebugLoc, "vec.phi");
				recipe.SetUnderlying(phi);
				if (IsHeader(block))
					// Needs the values from the latch.
					mPhisToFix.Add(phi);
				else
				{
					for (let pred in to.mPreds)
					{
						for (int i < phi.NumIncoming)
						{
							if (mBlocks[phi.GetIncomingBlock(i)] == pred)
							{
								recipe.AddOperand(GetOperand(phi.GetIncomingValue(i)));
								break;
							}
						}
					}
				}
				mValues[inst] = recipe;
				continue;
			}
			metadata.AddFrom(inst);
			if (inst.mOpcode == .Switch)
			{
				let switchInst = inst;
				if (switchInst.NumCases == 0)
					continue;
				operands.Add(GetOperand(switchInst.GetOperand(0)));
				for (int i < switchInst.NumCases)
					operands.Add(GetOperand(switchInst.GetCaseValue(i)));
				mBuilder.CreateNaryOp(.Switch, operands, inst, .(), metadata, inst.DebugLoc);
				continue;
			}
			if ((mVersioning != null) && ((inst.mOpcode == .Load) || (inst.mOpcode == .Store)))
			{
				let (scopes, noAlias) = mVersioning.GetNoAliasMetadata((.)inst);
				if (scopes != null)
					metadata.Set((.)MDKind.AliasScope, scopes);
				if (noAlias != null)
					metadata.Set((.)MDKind.NoAlias, noAlias);
			}
			for (int i < inst.NumOperands)
				operands.Add(GetOperand(inst.GetOperand(i)));
			if (inst.mOpcode.IsCast)
			{
				let recipe = mBuilder.CreateScalarCast(.Of(inst.mOpcode), operands[0], inst.mType, inst.DebugLoc, .(inst), metadata);
				recipe.SetUnderlying(inst);
				mValues[inst] = recipe;
			}
			else
				mValues[inst] = mBuilder.CreateNaryOp(.Of(inst.mOpcode), operands, inst, .(inst), metadata, inst.DebugLoc);
		}
	}

	public VPlan Build()
	{
		mPlan = new VPlan(mLoop);
		let entry = (VPIRBasicBlock)mPlan.mEntry;
		mBlocks[entry.mBlock] = entry;
		for (let exit in mPlan.mExitBlocks)
			mBlocks[exit.mBlock] = exit;
		for (let inst in mLoop.Preheader.Instructions)
		{
			if (!inst.mType.IsVoid)
				mValues[inst] = mPlan.GetOrAddLiveIn(inst);
		}
		let order = scope LoopBlocksDFS(mLoop, mLoopInfo);
		for (int i = order.mPostOrder.Count - 1; i >= 0; i--)
		{
			let block = order.mPostOrder[i];
			let to = GetBlock(block);
			// In the order of the original ones
			SetPredecessors(to, block);
			CreateInstructions(to, block);
			if (block.Terminator.mOpcode == .Switch)
			{
				let switchInst = block.Terminator;
				to.mSuccs.Add(GetBlock((BasicBlock)switchInst.GetOperand(1)));
				for (int j < switchInst.NumCases)
					to.mSuccs.Add(GetBlock(switchInst.GetCaseBlock(j)));
				continue;
			}
			for (int j < block.Terminator.NumSuccessors)
				to.mSuccs.Add(GetBlock(block.Terminator.GetSuccessor(j)));
		}
		for (let exit in mPlan.mExitBlocks)
			SetPredecessors(exit, exit.mBlock);
		FixHeaderPhis();
		// The header has the edge already.
		entry.mSuccs.Add(GetBlock(mLoop.Header));

		for (let exit in mPlan.mExitBlocks)
		{
			let preds = scope List<BasicBlock>();
			exit.mBlock.GetPredecessors(preds);
			for (let recipe in exit.Phis)
			{
				let phi = (PHINode)((VPIRInstruction)recipe).mInst;
				for (let pred in preds)
					recipe.AddOperand(GetOperand(phi.GetValueFor(pred)));
			}
		}
		return mPlan;
	}
}

/// Changes of plans. The parts are in several files.
static class VPlanTransforms
{
	/// Puts the preheader first and the latch second among the predecessors of a header, and lets the latch leave the loop if its condition is true.
	static bool CanonicalizeHeaderAndLatch(VPBlock header, VPDominatorTree tree)
	{
		if (header.mPreds.Count != 2)
			return false;
		var preheader = header.mPreds[0];
		var latch = header.mPreds[1];
		if (!tree.Dominates(preheader, header) || !tree.Dominates(header, latch))
		{
			Swap!(preheader, latch);
			if (!tree.Dominates(preheader, header) || !tree.Dominates(header, latch))
				return false;
			header.SwapPredecessors();
			for (let phi in ((VPBasicBlock)header).Phis)
				phi.SwapOperands();
		}
		// The exit edge is not connected yet for top-level loops.
		if ((latch.mSuccs.Count == 1) || (latch.mSuccs[0] != header))
			return true;
		let term = ((VPBasicBlock)latch).Terminator;
		let not = new VPInstruction(.Not, .(scope VPValue[](term.GetOperand(0))));
		not.InsertBefore(term);
		term.SetOperand(0, not);
		latch.SwapSuccessors();
		return true;
	}

	static void CreateLoopRegion(VPlan plan, VPBlock header)
	{
		let preheader = header.mPreds[0];
		let latch = header.mPreds[1];
		VPBlock.Disconnect(preheader, header);
		VPBlock.Disconnect(latch, header);
		// Keeps the order of predecessors and successors.
		let region = plan.CreateLoopRegion();
		VPBlock.TransferSuccessors(latch, region);
		VPBlock.Connect(preheader, region);
		region.SetEntry(header);
		region.SetExiting(latch);
		for (let block in header.DepthFirst<VPBlock>(scope .()))
			block.mParent = region;
	}

	static void AddCanonicalIV(VPlan plan, VPBasicBlock header, VPBasicBlock latch, IRType type, MDNode location)
	{
		let phi = new VPCanonicalIVPHIRecipe(plan.GetConstantInt(type, 0), location);
		header.Insert(phi, header.mFirst);
		var latchLocation = location;
		if ((latch.mLast != null) && latch.mLast.IsInst(.BranchOnCond))
		{
			latchLocation = latch.mLast.mLocation;
			latch.mLast.EraseFromParent();
		}
		let builder = scope VPBuilder(latch);
		// Does not wrap as long as the tail is not folded.
		let next = builder.CreateOverflowingOp(.Add, phi, plan.mVFxUF, true, false, location, "index.next");
		phi.AddOperand(next);
		builder.CreateOp(.BranchOnCount, next, plan.mVectorTripCount, latchLocation);
	}

	static void CreateExtractsForLiveOuts(VPlan plan, VPBasicBlock middle)
	{
		let builder = scope VPBuilder(middle, middle.FirstNonPhi);
		for (let exit in plan.mExitBlocks)
		{
			if (exit.SinglePredecessor != middle)
				continue;
			for (let recipe in exit.Phis)
			{
				if (recipe.GetOperand(0).DefiningRecipe != null)
					((VPIRInstruction)recipe).ExtractLastLaneOfLastPartOfFirstOperand(builder);
			}
		}
	}

	static void AddInitialSkeleton(VPlan plan, IRType inductionType, MDNode location, PredicatedScalarEvolution evolution, Loop loop)
	{
		let tree = scope VPDominatorTree(plan);
		let header = (VPBasicBlock)plan.mEntry.SingleSuccessor;
		CanonicalizeHeaderAndLatch(header, tree);
		let latch = (VPBasicBlock)header.mPreds[1];

		let preheader = plan.CreateBasicBlock("vector.ph");
		preheader.InsertAfter(plan.mEntry);
		let middle = plan.CreateBasicBlock("middle.block");
		// The header is the last successor of the latch. Another one is an exit.
		if (latch.mSuccs.Count == 2)
			VPBlock.InsertOnEdge(latch, latch.mSuccs[0], middle);
		else
		{
			VPBlock.Connect(latch, middle);
			latch.SwapSuccessors();
		}
		AddCanonicalIV(plan, header, latch, inductionType, location);

		// The symbolic maximum works for loops with uncountable early exits, too.
		let tripCount = evolution.mSE.GetTripCountFromExitCount(evolution.GetSymbolicMaxBackedgeTakenCount(), inductionType, loop);
		plan.mTripCount = VPUtils.GetOrCreateForSCEV(plan, tripCount);

		let scalarPreheader = plan.CreateBasicBlock("scalar.ph");
		VPBlock.Connect(scalarPreheader, plan.mScalarHeader);
		// In the order of the operands of the branches
		VPBlock.Connect(middle, scalarPreheader);
		VPBlock.Connect(plan.mEntry, scalarPreheader);
		plan.mEntry.SwapSuccessors();

		CreateExtractsForLiveOuts(plan, middle);

		let builder = scope VPBuilder(scalarPreheader);
		// After the canonical induction
		var phi = header.mFirst.mNext;
		for (let scalarPhi in plan.mScalarHeader.Phis)
		{
			scalarPhi.AddOperand(builder.CreateScalarPhi(.(scope VPValue[](phi, phi.GetOperand(0))), phi.mLocation));
			phi = phi.mNext;
		}
	}

	static void SimplifyLiveInsWithSCEV(VPlan plan, PredicatedScalarEvolution evolution)
	{
		let liveIns = scope List<VPIRValue>();
		liveIns.AddRange(plan.mLiveIns);
		for (let liveIn in liveIns)
		{
			if (let constant = VPUtils.GetSCEV(liveIn, evolution, null) as SCEVConstant)
				liveIn.ReplaceAllUsesWith(plan.GetOrAddLiveIn(constant.mValue));
		}
	}

	/// The plan that all others are made from
	public static VPlan BuildInitialPlan(Loop loop, LoopInfo loopInfo, IRType inductionType, MDNode location, PredicatedScalarEvolution evolution,
		LoopVersioning versioning)
	{
		let plan = scope PlainCFGBuilder(loop, loopInfo, versioning).Build();
		AddInitialSkeleton(plan, inductionType, location, evolution, loop);
		SimplifyLiveInsWithSCEV(plan, evolution);
		return plan;
	}

	static VPHeaderPHIRecipe CreateWidenInduction(PHINode phi, VPInstruction recipe, VPValue start, InductionDescriptor induction, VPlan plan)
	{
		let step = VPUtils.GetOrCreateForSCEV(plan, induction.mStep);
		if (induction.mKind == .Pointer)
			return new VPWidenPointerInductionRecipe(phi, start, step, plan.mVFxUF, induction, recipe.mLocation);
		// The increment uses the same step, so that it can be found in the plan.
		let next = recipe.GetOperand(1);
		VPValue a = null;
		VPValue b = null;
		if (next.MatchOp(.Add, out a, out b) && (a == recipe))
			next.DefiningRecipe.SetOperand(1, step);
		// Flags are fine even with a folded tail, as the lanes that are off are never used.
		return new VPWidenIntOrFpInductionRecipe(phi, start, step, plan.mVF, induction, null, VPUtils.FlagsOf(induction), recipe.mLocation);
	}

	public static void CreateHeaderPhiRecipes(VPlan plan, LoopVectorizationLegality legality, HashSet<PHINode> inLoopReductions, bool allowReordering)
	{
		let header = (VPBasicBlock)plan.mEntry.mSuccs[1].SingleSuccessor;
		for (let recipe in header.Phis)
		{
			if (recipe.mKind == .CanonicalIVPHI)
				continue;
			let phi = (PHINode)recipe.mUnderlying;
			let start = recipe.GetOperand(0);
			VPHeaderPHIRecipe newRecipe;
			if (legality.IsFixedOrderRecurrence(phi))
				newRecipe = new VPFirstOrderRecurrencePHIRecipe(phi, start, recipe.GetOperand(1));
			else if (legality.mInductions.TryGetValue(phi, let induction))
				newRecipe = CreateWidenInduction(phi, (.)recipe, start, induction, plan);
			else
			{
				let reduction = legality.mReductions[phi];
				newRecipe = new VPReductionPHIRecipe(phi, reduction.mKind, start, recipe.GetOperand(1),
					.(inLoopReductions.Contains(phi), !allowReordering && reduction.mIsOrdered, 1), reduction.mPhiHasUsesOutsideReductionChain);
			}
			newRecipe.InsertBefore(recipe);
			recipe.ReplaceAllUsesWith(newRecipe);
			recipe.EraseFromParent();
		}
	}

	static FastMathFlags FlagsOfLink(VPRecipe link)
	{
		var flags = link.mFlags.mFlags & .FastMath;
		if (link.IsOp(.Select, 3))
			flags |= link.GetOperand(0).DefiningRecipe.mFlags.mFlags & .FastMath;
		return .(flags);
	}

	/// Turns the operations of reductions that stay in the loop into reduction recipes.
	public static void CreateInLoopReductionRecipes(VPlan plan, Dictionary<VPBasicBlock, VPValue> blockMasks, HashSet<BasicBlock> blocksNeedingPredication,
		ElementCount minVF)
	{
		let types = scope VPTypeAnalysis(plan);
		let toDelete = scope List<VPRecipe>();
		for (let headerPhi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			let phi = headerPhi as VPReductionPHIRecipe;
			if ((phi == null) || !phi.IsInLoop || (minVF.IsScalar && !phi.IsOrdered))
				continue;
			let kind = phi.mRecurKind;
			var flags = kind.IsFloatingPoint ? InstFlags.FastMath : InstFlags.None;
			// The chain of links from the phi on
			let worklist = scope List<VPRecipe>() { phi };
			for (int i = 0; i < worklist.Count; i++)
			{
				for (let user in worklist[i].mUsers)
				{
					// Stores will be sunk later.
					if ((user.mParent.EnclosingLoopRegion == null) || user.IsInst(.Store) || worklist.Contains(user))
						continue;
					worklist.Add(user);
				}
			}
			VPRecipe previous = phi;
			for (int i = 1; i < worklist.Count; i++)
			{
				let link = worklist[i];
				if (let blend = link as VPBlendRecipe)
				{
					// The reduction handles the condition.
					let index = (blend.GetBlendValue(0) == phi) ? 1 : 0;
					blend.ReplaceAllUsesWith(blend.GetBlendValue(index));
					continue;
				}
				if (kind.IsFloatingPoint)
					flags &= FlagsOfLink(link).mFlags;
				let inst = link.UnderlyingInstr;
				let block = link.mParent;
				VPValue vector = null;
				VPValue a = null;
				VPValue b = null;
				if (kind == .FMulAdd)
				{
					let mul = new VPInstruction(.FMul, .(scope VPValue[](link.GetOperand(0), link.GetOperand(1))), VPIRFlags(FastMathFlags(inst.mFlags)));
					mul.InsertBefore(link);
					vector = mul;
				}
				else if ((kind == .AddChainWithSubs) && link.MatchOp(.Sub, out a, out b))
				{
					let zero = plan.GetConstantInt(types.Infer(phi), 0);
					let sub = new VPInstruction(.Sub, .(scope VPValue[](zero, b)), VPIRFlags(), VPIRMetadata(), inst.DebugLoc);
					sub.mUnderlying = inst;
					sub.InsertBefore(link);
					vector = sub;
				}
				else
				{
					int first = 0;
					if (kind.IsMinMax)
					{
						if (link.IsOp(.ICmp, 2) || link.IsOp(.FCmp, 2))
							continue;
						first = 1;
					}
					vector = link.GetOperand((link.GetOperand(first) == previous) ? first + 1 : first);
				}
				VPValue condition = null;
				if (blocksNeedingPredication.Contains(inst.mParent))
					blockMasks.TryGetValue(block, out condition);
				let reduction = new VPReductionRecipe(kind, .(flags), inst, previous, vector, condition, .(true, phi.IsOrdered, 1), inst.DebugLoc);
				// At the end of the block, where the condition is known
				if (block.mSuccs.IsEmpty)
					reduction.InsertBefore(block.mLast.mPrev);
				else
					block.Append(reduction);
				link.ReplaceAllUsesWith(reduction);
				toDelete.Add(link);
				previous = reduction;
			}
		}
		for (let recipe in toDelete)
			recipe.EraseFromParent();
	}

	/// Leaves the latch as the only exit. Early exits are left to the scalar loop if they are countable, else the middle block decides where to go.
	public static void HandleEarlyExits(VPlan plan, bool hasUncountableEarlyExit)
	{
		let middle = (VPBasicBlock)plan.mScalarHeader.SinglePredecessor.mPreds[0];
		let latch = (VPBasicBlock)middle.SinglePredecessor;
		let header = (VPBasicBlock)latch.mSuccs[1];
		for (let exit in plan.mExitBlocks)
		{
			let preds = scope List<VPBlock>();
			preds.AddRange(exit.mPreds);
			for (let pred in preds)
			{
				if (pred == middle)
					continue;
				if (hasUncountableEarlyExit)
					HandleUncountableEarlyExit((.)pred, exit, plan, header, latch);
				else
				{
					for (let phi in exit.Phis)
						phi.RemoveIncomingValueFor(pred);
				}
				((VPBasicBlock)pred).Terminator.EraseFromParent();
				VPBlock.Disconnect(pred, exit);
			}
		}
	}

	/// Decides behind the vector loop whether the scalar one is needed.
	public static void AddMiddleCheck(VPlan plan, bool requiresScalarEpilogueCheck, bool isTailFolded)
	{
		let middle = (VPBasicBlock)plan.mScalarHeader.SinglePredecessor.mPreds[0];
		// The original loop does not exit from the latch then.
		if (middle.mSuccs.Count == 1)
			return;
		let latch = (VPBasicBlock)middle.SinglePredecessor;
		let location = latch.Terminator.mLocation;
		let builder = scope VPBuilder(middle);
		VPValue compare = null;
		if (!requiresScalarEpilogueCheck)
			compare = plan.False;
		else if (isTailFolded)
			compare = plan.True;
		else
			compare = builder.CreateICmp(.IEQ, plan.mTripCount, plan.mVectorTripCount, location, "cmp.n");
		builder.CreateOp(.BranchOnCond, compare, location);
	}

	public static void CreateLoopRegions(VPlan plan)
	{
		let tree = scope VPDominatorTree(plan);
		for (let block in plan.mEntry.PostOrder<VPBlock>(scope .()))
		{
			if (CanonicalizeHeaderAndLatch(block, tree))
				CreateLoopRegion(plan, block);
		}
		let region = plan.VectorLoopRegion;
		region.mName.Set("vector loop");
		region.EntryBasicBlock.mName.Set("vector.body");
	}

	/// Goes around the vector loop if the condition is true.
	public static void AttachCheckBlock(VPlan plan, Value condition, BasicBlock checkBlock, bool addBranchWeights)
	{
		let conditionValue = plan.GetOrAddLiveIn(condition);
		let block = plan.CreateIRBasicBlock(checkBlock);
		let preheader = plan.VectorPreheader;
		let scalarPreheader = plan.ScalarPreheader;
		VPBlock.InsertOnEdge(preheader.SinglePredecessor, preheader, block);
		VPBlock.Connect(block, scalarPreheader);
		block.SwapSuccessors();
		for (let phi in scalarPreheader.Phis)
			phi.AddOperand(phi.LastOperand);
		let branch = scope VPBuilder(block).CreateOp(.BranchOnCond, conditionValue, plan.VectorLoopRegion.CanonicalIV.mLocation);
		// A failing check is unlikely.
		if (addBranchWeights)
			branch.mMetadata.Set((.)MDKind.Prof, ProfData.CreateBranchWeights(plan.Context, scope uint64[](1, 127)));
	}

	/// Compares the trip count with the number of iterations that one iteration of the vector loop does. Also covers a trip count that wrapped to zero.
	public static void AddMinimumIterationCheck(VPlan plan, ElementCount count, int parts, ElementCount minProfitableTripCount, bool requiresScalarEpilogue,
		bool isTailFolded, bool needsCheckWithTailFolding, Loop loop, uint64[] bypassWeights, MDNode location, PredicatedScalarEvolution evolution)
	{
		let predicate = requiresScalarEpilogue ? CmpPredicate.IULE : CmpPredicate.IULT;
		let se = evolution.mSE;
		let tripCountValue = plan.mTripCount;
		var tripCount = VPUtils.GetSCEV(tripCountValue, evolution, null);
		let type = tripCount.mType;
		var step = se.GetElementCount(type, count.Times((.)parts), .NUW);
		if (count.mCount * (uint64)parts < minProfitableTripCount.mCount)
			step = se.GetUMaxExpr(se.GetElementCount(type, minProfitableTripCount, .NUW), step);
		let builder = scope VPBuilder(plan.mEntry);
		VPValue check = plan.False;
		if (isTailFolded)
		{
			// Without the check, folding the tail means that the vector loop does everything.
			if (needsCheckWithTailFolding)
			{
				let max = plan.GetOrAddLiveIn(type.mContext.GetAllOnes(type));
				let distance = builder.CreateOp(.Sub, max, tripCountValue);
				check = builder.CreateICmp(.IULT, distance, builder.CreateExpandSCEV(step), location);
			}
		}
		else
		{
			tripCount = se.ApplyLoopGuards(tripCount, loop);
			if (se.IsKnownPredicate(predicate, tripCount, step))
				check = plan.True;
			else if (!se.IsKnownPredicate(predicate.Inverse, tripCount, step))
				check = builder.CreateICmp(predicate, tripCountValue, builder.CreateExpandSCEV(step), location, "min.iters.check");
		}
		let branch = builder.CreateOp(.BranchOnCond, check, location);
		if (bypassWeights != null)
			branch.mMetadata.Set((.)MDKind.Prof, ProfData.CreateBranchWeights(plan.Context, bypassWeights));
	}

	public static void AddMinimumVectorEpilogueIterationCheck(VPlan plan, Value tripCount, Value vectorTripCount, bool requiresScalarEpilogue,
		ElementCount epilogueVF, int epilogueUF, int mainLoopStep, int epilogueLoopStep, ScalarEvolution evolution)
	{
		let total = plan.GetOrAddLiveIn(tripCount);
		let builder = scope VPBuilder(plan.mEntry);
		let step = builder.CreateExpandSCEV(evolution.GetElementCount(tripCount.mType, epilogueVF.Times((.)epilogueUF), .NUW));
		let remaining = builder.CreateOp(.Sub, total, plan.GetOrAddLiveIn(vectorTripCount), null, "n.vec.remaining");
		let check = builder.CreateICmp(requiresScalarEpilogue ? .IULE : .IULT, remaining, step, null, "min.epilog.iters.check");
		let branch = builder.CreateOp(.BranchOnCond, check);
		// The remaining count is assumed to be equally distributed.
		let skipped = Math.Min(mainLoopStep, epilogueLoopStep);
		branch.mMetadata.Set((.)MDKind.Prof, ProfData.CreateBranchWeights(plan.Context, scope uint64[]((.)skipped, (.)(mainLoopStep - skipped))));
	}

	static VPRecipe FindUser(VPValue value, VPOpcode opcode)
	{
		for (let user in value.mUsers)
		{
			if (user.IsInst(opcode))
				return user;
		}
		return null;
	}

	/// The value that the operation of a reduction by min or max compares with the phi, or null
	static VPValue GetMinMaxCompareValue(VPReductionPHIRecipe phi)
	{
		VPValue a = null;
		VPValue b = null;
		if (!phi.BackedgeValue.MatchIntrinsic(ReductionUtils.GetMinMaxIntrinsicID(phi.mRecurKind), out a, out b))
			return null;
		return (a == phi) ? b : a;
	}

	/// Leaves the vector loop if a minnum or maxnum reduction sees a NaN. Returns false if the plan cannot be used.
	public static bool HandleMaxMinNumReductions(VPlan plan)
	{
		let region = plan.VectorLoopRegion;
		let phis = scope List<VPReductionPHIRecipe>();
		let compared = scope List<VPValue>();
		bool hasUnsupportedPhi = false;
		for (let recipe in region.EntryBasicBlock.Phis)
		{
			if ((recipe.mKind == .CanonicalIVPHI) || (recipe.mKind == .WidenIntOrFpInduction))
				continue;
			let phi = recipe as VPReductionPHIRecipe;
			if ((phi == null) || !phi.mRecurKind.IsFPMinMaxNum)
			{
				hasUnsupportedPhi = true;
				continue;
			}
			let value = GetMinMaxCompareValue(phi);
			if (value == null)
				return false;
			phis.Add(phi);
			compared.Add(value);
		}
		if (phis.IsEmpty)
			return true;
		// The scalar loop has to go on from there.
		if (hasUnsupportedPhi || !plan.HasScalarTail)
			return false;
		for (let block in region.EntryBasicBlock.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (recipe.MayWriteMemory && !recipe.IsInst(.BranchOnCount))
					return false;
			}
		}

		let latch = region.ExitingBasicBlock;
		let latchBuilder = scope VPBuilder(latch.Terminator);
		VPValue allNaNLanes = null;
		for (let value in compared)
		{
			let lanes = latchBuilder.CreateFCmp(.UNO, value, value);
			allNaNLanes = (allNaNLanes != null) ? latchBuilder.CreateOr(allNaNLanes, lanes) : lanes;
		}
		let anyNaN = latchBuilder.CreateOp(.AnyOf, allNaNLanes);
		let middle = plan.MiddleBlock;
		let middleBuilder = scope VPBuilder(middle, middle.mFirst);
		let results = scope HashSet<VPValue>();
		for (let phi in phis)
		{
			// The result up to the iteration before the one with the NaN
			let result = FindUser(phi, .ComputeReductionResult);
			result.SetOperand(1, middleBuilder.CreateSelect(anyNaN, phi, result.GetOperand(1)));
			results.Add(result);
		}
		let branch = latch.Terminator;
		let isExitTaken = latchBuilder.CreateICmp(.IEQ, branch.GetOperand(0), branch.GetOperand(1));
		latchBuilder.CreateOp(.BranchOnCond, latchBuilder.CreateOp(.Or, anyNaN, isExitTaken));
		branch.EraseFromParent();

		// The scalar loop resumes at the start of the last vector iteration.
		for (let phi in plan.ScalarPreheader.Phis)
		{
			let value = phi.GetOperand(0);
			if (results.Contains(value))
				continue;
			if (let derived = value as VPDerivedIVRecipe)
			{
				if (derived.HasOneUse && (derived.GetOperand(1) == plan.mVectorTripCount))
				{
					let select = middleBuilder.CreateSelect(anyNaN, region.CanonicalIV, plan.mVectorTripCount);
					derived.MoveAfter((middleBuilder.mBefore != null) ? middleBuilder.mBefore : middle.mLast);
					derived.SetOperand(1, select);
					continue;
				}
			}
			if (value != plan.mVectorTripCount)
				return false;
			phi.SetOperand(0, middleBuilder.CreateSelect(anyNaN, region.CanonicalIV, value));
		}
		let term = middle.Terminator;
		middleBuilder.SetInsertPoint(term);
		term.SetOperand(0, middleBuilder.CreateAnd(term.GetOperand(0), middleBuilder.CreateNot(anyNaN)));
		return true;
	}

	/// Min or max reductions whose phi also decides about the last index that is found. Returns false if the plan cannot be used.
	public static bool HandleMultiUseReductions(VPlan plan)
	{
		for (let recipe in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			let phi = recipe as VPReductionPHIRecipe;
			if ((phi == null) || !phi.mHasUsesOutsideReductionChain)
				continue;
			let value = GetMinMaxCompareValue(phi);
			if (value == null)
				return false;
			VPRecipe compare = null;
			for (let user in phi.mUsers)
			{
				if (user.IsOp(.ICmp, 2) || user.IsOp(.FCmp, 2))
				{
					compare = user;
					break;
				}
			}
			if ((compare == null) || !compare.HasOneUse || ((compare.GetOperand(0) != value) && (compare.GetOperand(1) != value)))
				return false;
			var predicate = compare.mFlags.mPredicate;
			if (value != compare.GetOperand(1))
				predicate = predicate.Swapped;
			// The operation, the compare and the result
			if (phi.NumUsers != 3)
				return false;
			let result = FindUser(phi, .ComputeReductionResult);
			let select = compare.SingleUser;
			VPValue condition = null;
			VPValue iv = null;
			VPValue findIV = null;
			if (!select.MatchOp(.Select, out condition, out iv, out findIV) || (condition != compare) || (select.NumUsers != 2))
				return false;
			if (!(findIV is VPReductionPHIRecipe))
			{
				Swap!(findIV, iv);
				predicate = predicate.Inverse;
			}
			let findPhi = findIV as VPReductionPHIRecipe;
			if ((findPhi == null) || !findPhi.mRecurKind.IsFindLastIV)
				return false;
			VPValue inner = null;
			if (iv.MatchOp(.Trunc, out inner))
				iv = inner;
			if (iv.mKind != .WidenIntOrFpInduction)
				return false;
			CmpPredicate expected = default;
			switch (phi.mRecurKind)
			{
			case .UMin: expected = .IUGE;
			case .UMax: expected = .IULE;
			case .SMax: expected = .ISLE;
			case .SMin: expected = .ISGE;
			default: Runtime.FatalError("unhandled recurrence kind");
			}
			// A strict predicate would have to find the first index.
			if (predicate != expected)
				return false;
			// Only the lanes that have the final minimum or maximum count.
			let findResult = FindUser(findPhi, .ComputeFindIVResult);
			result.MoveBefore(findResult);
			let builder = scope VPBuilder(findResult);
			let isFinal = builder.CreateICmp(.IEQ, result.GetOperand(1), result);
			findResult.SetOperand(3, builder.CreateSelect(isFinal, findResult.GetOperand(3), findResult.GetOperand(2)));
		}
		return true;
	}
}
