// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanTransforms.cpp: what is done before a plan is executed
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Vectorize;

extension VFRange
{
	/// The decision for the first factor. Factors from the first one that differs are left out of the range.
	public bool Decide(delegate bool(ElementCount count) predicate) mut
	{
		bool decision = predicate(mStart);
		for (var count = mStart.Times(2); count.mCount < mEnd.mCount; count = count.Times(2))
		{
			if (predicate(count) != decision)
			{
				mEnd = count;
				break;
			}
		}
		return decision;
	}
}

extension VPlanTransforms
{
	static void ExpandWidenIntOrFpInduction(VPWidenIntOrFpInductionRecipe induction, VPTypeAnalysis types)
	{
		let plan = induction.mParent.mPlan;
		var start = induction.StartValue;
		var step = induction.StepValue;
		var count = induction.VFValue;
		let location = induction.mLocation;
		let type = types.Infer(induction);
		var flags = induction.mFlags;
		bool isInt = induction.mDescriptor.mKind == .Integer;
		VPOpcode addOp = isInt ? .Add : VPOpcode.Of(induction.mDescriptor.InductionOpcode.Value);
		VPOpcode mulOp = isInt ? .Mul : .FMul;

		let builder = scope VPBuilder(plan.VectorPreheader);
		var stepType = types.Infer(step);
		if (type.ScalarSizeInBits < stepType.ScalarSizeInBits)
		{
			step = builder.CreateScalarCast(.Trunc, step, type, location);
			start = builder.CreateScalarCast(.Trunc, start, type, location);
			flags.DropPoisonGeneratingFlags();
			stepType = type;
		}

		let intType = plan.Context.GetInt(stepType.ScalarSizeInBits);
		VPValue initial = builder.CreateTyped(.StepVector, default, intType);
		if (stepType.IsFloatingPoint)
			initial = builder.CreateWidenCast(.UIToFP, initial, stepType);
		let splatStart = builder.CreateOp(.Broadcast, start);
		let splatStep = builder.CreateOp(.Broadcast, step);
		initial = builder.CreateNaryOp(mulOp, .(scope VPValue[](initial, splatStep)), flags);
		initial = builder.CreateNaryOp(addOp, .(scope VPValue[](splatStart, initial)), flags, null, "induction");

		let phi = new VPWidenPHIRecipe(induction.Phi, initial, location, "vec.ind");
		phi.InsertBefore(induction);

		VPValue increment = null;
		VPValue previous = null;
		if (let splat = induction.SplatVFValue)
		{
			increment = splat;
			previous = induction.LastUnrolledPartOperand;
		}
		else
		{
			if (let recipe = count.DefiningRecipe)
				builder.SetInsertPoint(recipe.mParent, recipe.mNext);
			if (stepType.IsFloatingPoint)
				count = builder.CreateScalarCast(.UIToFP, count, stepType, location);
			else
				count = builder.CreateScalarZExtOrTrunc(count, stepType, types.Infer(count), location);
			increment = builder.CreateNaryOp(mulOp, .(scope VPValue[](step, count)), flags);
			increment = builder.CreateOp(.Broadcast, increment);
			previous = phi;
		}
		let exiting = plan.VectorLoopRegion.ExitingBasicBlock;
		builder.SetInsertPoint(exiting, exiting.Terminator);
		phi.AddOperand(builder.CreateNaryOp(addOp, .(scope VPValue[](previous, increment)), flags, location, "vec.ind.next"));
		induction.ReplaceAllUsesWith(phi);
	}

	static void ExpandWidenPointerInduction(VPWidenPointerInductionRecipe induction, VPTypeAnalysis types)
	{
		let plan = induction.mParent.mPlan;
		let step = induction.StepValue;
		var count = induction.VFValue;
		let location = induction.mLocation;
		let builder = scope VPBuilder(induction);
		let phi = builder.CreateScalarPhi(.(scope VPValue[](induction.StartValue)), location, "pointer.phi");
		builder.SetInsertPoint(induction.mParent, induction.mParent.FirstNonPhi);
		let stepType = types.Infer(step);
		VPValue offset = builder.CreateTyped(.StepVector, default, stepType);
		offset = builder.CreateOverflowingOp(.Mul, offset, step);
		induction.ReplaceAllUsesWith(builder.CreateOp(.WidePtrAdd, phi, offset, location, "vector.gep"));

		let exiting = plan.VectorLoopRegion.ExitingBasicBlock;
		builder.SetInsertPoint(exiting, exiting.Terminator);
		count = builder.CreateScalarZExtOrTrunc(count, stepType, types.Infer(count), location);
		let increment = builder.CreateOverflowingOp(.Mul, step, count);
		phi.AddOperand(builder.CreatePtrAdd(phi, increment, location, "ptr.ind"));
	}

	public static void DissolveLoopRegions(VPlan plan)
	{
		let regions = scope List<VPRegionBlock>();
		for (let region in plan.mEntry.DepthFirstDeep<VPRegionBlock>(scope .()))
		{
			if (!region.mIsReplicator)
				regions.Add(region);
		}
		for (let region in regions)
			region.DissolveToCFGLoop();
	}

	/// A branch with two conditions becomes one on either of them, and another that finds out which.
	public static void ExpandBranchOnTwoConds(VPlan plan)
	{
		let worklist = scope List<VPRecipe>();
		for (let block in plan.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			if (!block.IsEmpty && block.mLast.IsInst(.BranchOnTwoConds))
				worklist.Add(block.mLast);
		}
		for (let branch in worklist)
		{
			let location = branch.mLocation;
			let latch = branch.mParent;
			let succs = scope List<VPBlock>();
			succs.AddRange(latch.mSuccs);
			for (let succ in succs)
				VPBlock.Disconnect(latch, succ);
			let early = branch.GetOperand(0);
			let split = plan.CreateBasicBlock("middle.split");
			split.mParent = succs[1].mParent;
			let builder = scope VPBuilder(latch);
			let anyTaken = builder.CreateOp(.Or, early, branch.GetOperand(1), location);
			builder.CreateOp(.BranchOnCond, anyTaken, location);
			VPBlock.Connect(latch, split);
			VPBlock.Connect(latch, succs[2]);
			scope VPBuilder(split).CreateOp(.BranchOnCond, early, location);
			VPBlock.Connect(split, succs[0]);
			VPBlock.Connect(split, succs[1]);
			branch.EraseFromParent();
		}
	}

	/// Expands what has no code of its own.
	public static void ConvertToConcreteRecipes(VPlan plan)
	{
		let types = scope VPTypeAnalysis(plan);
		let dead = scope List<VPRecipe>();
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (let induction = recipe as VPWidenIntOrFpInductionRecipe)
				{
					ExpandWidenIntOrFpInduction(induction, types);
					dead.Add(recipe);
					continue;
				}
				let builder = scope VPBuilder(recipe);
				if (let induction = recipe as VPWidenPointerInductionRecipe)
				{
					if (induction.OnlyScalarsGenerated(plan.HasScalableVF))
						recipe.ReplaceAllUsesWith(ScalarizeWidenPointerInduction(induction, plan, builder));
					else
						ExpandWidenPointerInduction(induction, types);
					dead.Add(recipe);
					continue;
				}
				if (let blend = recipe as VPBlendRecipe)
				{
					var value = blend.GetBlendValue(0);
					for (int i = 1; i < blend.NumIncomingValues; i++)
						value = builder.CreateSelect(blend.GetMask(i), blend.GetBlendValue(i), value, recipe.mLocation, "predphi");
					recipe.ReplaceAllUsesWith(value);
					dead.Add(recipe);
					continue;
				}
				if (let expression = recipe as VPExpressionRecipe)
				{
					expression.Decompose();
					dead.Add(recipe);
					continue;
				}
				if (recipe.mKind != .Instruction)
					continue;
				switch (recipe.mOpcode)
				{
				case .LastActiveLane:
					// The lane before the first one that is off
					let masks = scope List<VPValue>();
					for (let op in recipe.Operands)
						masks.Add(builder.CreateNot(op, recipe.mLocation));
					let inactive = builder.CreateNaryOp(.FirstActiveLane, masks, recipe.mLocation, "first.inactive.lane");
					recipe.ReplaceAllUsesWith(builder.CreateOp(.Sub, inactive, plan.GetConstantInt(64, 1), recipe.mLocation, "last.active.lane"));
					dead.Add(recipe);
				case .BranchOnCount:
					let condition = builder.CreateICmp(.IEQ, recipe.GetOperand(0), recipe.GetOperand(1), recipe.mLocation);
					builder.CreateOp(.BranchOnCond, condition, recipe.mLocation);
					dead.Add(recipe);
				case .WideIVStep:
					let type = types.Infer(recipe);
					var vector = recipe.GetOperand(0);
					var scalar = recipe.GetOperand(1);
					if (types.Infer(vector) != type)
						vector = builder.CreateWidenCast(type.IsFloatingPoint ? .UIToFP : .Trunc, vector, type);
					if (types.Infer(scalar) != type)
						scalar = builder.CreateWidenCast(.Trunc, scalar, type);
					VPIRFlags flags = default;
					if (type.IsFloatingPoint)
						flags = VPIRFlags(recipe.mFlags.FastMathFlags);
					recipe.ReplaceAllUsesWith(builder.CreateNaryOp(type.IsFloatingPoint ? .FMul : .Mul, .(scope VPValue[](vector, scalar)), flags, recipe.mLocation));
					dead.Add(recipe);
				default:
				}
			}
		}
		for (let recipe in dead)
			recipe.EraseFromParent();
	}

	/// Leaves the vector loop from its latch if a lane takes the early exit.
	static void HandleUncountableEarlyExit(VPBasicBlock exiting, VPIRBasicBlock exit, VPlan plan, VPBasicBlock header, VPBasicBlock latch)
	{
		let middle = (VPBasicBlock)latch.mSuccs[0];
		// The value of the early exit shall be the last operand of the phis.
		if ((exit.mPreds.Count == 2) && (exit.mPreds[1] == middle))
		{
			for (let phi in exit.Phis)
				phi.SwapOperands();
		}
		let builder = scope VPBuilder(latch, latch.Terminator);
		var condition = exiting.Terminator.GetOperand(0);
		if (exiting.mSuccs[0] != exit)
			condition = builder.CreateNot(condition);
		let isEarlyTaken = builder.CreateOp(.AnyOf, condition);
		let earlyBlock = plan.CreateBasicBlock("vector.early.exit");
		earlyBlock.mParent = exit.mParent;
		VPBlock.Connect(earlyBlock, exit);

		let middleBuilder = scope VPBuilder(middle);
		let earlyBuilder = scope VPBuilder(earlyBlock);
		for (let phi in exit.Phis)
		{
			let index = phi.NumOperands - 1;
			if (phi.NumOperands != 1)
				((VPIRInstruction)phi).ExtractLastLaneOfLastPartOfFirstOperand(middleBuilder);
			let incoming = phi.GetOperand(index);
			if (incoming.mKind == .IRValue)
				continue;
			let lane = earlyBuilder.CreateOp(.FirstActiveLane, condition, null, "first.active.lane");
			phi.SetOperand(index, earlyBuilder.CreateOp(.ExtractLane, lane, incoming, null, "early.exit.value"));
		}

		let branch = latch.Terminator;
		let isLatchTaken = builder.CreateICmp(.IEQ, branch.GetOperand(0), branch.GetOperand(1));
		let location = branch.mLocation;
		branch.EraseFromParent();
		builder.SetInsertPoint(latch);
		builder.CreateOp(.BranchOnTwoConds, isEarlyTaken, isLatchTaken, location);
		latch.mSuccs.Clear();
		latch.mSuccs.Add(earlyBlock);
		latch.mSuccs.Add(middle);
		latch.mSuccs.Add(header);
		earlyBlock.mPreds.Add(latch);
	}

	static VPExpressionRecipe TryToCreateExtendedReduction(VPReductionRecipe reduction, VPCostContext context, ref VFRange range)
	{
		let type = context.mTypes.Infer(reduction);
		VPValue inner = null;
		if (!reduction.VecOp.MatchExtend(out inner))
			return null;
		let extend = (VPRecipe)reduction.VecOp;
		let sourceType = context.mTypes.Infer(inner);
		bool isProfitable = range.Decide(scope [&] (count) =>
			{
				if (!(extend is VPWidenCastRecipe))
					return false;
				let cost = context.mTarget.GetExtendedReductionCost(reduction.mRecurKind.Opcode, extend.mOpcode == .ZExt, type,
					VectorUtils.ToVectorizedType(sourceType, count), .RecipThroughput);
				return cost.IsValid && (cost < extend.ComputeCost(count, context) + reduction.ComputeCost(count, context));
			});
		return isProfitable ? new VPExpressionRecipe(.ExtendedReduction, .(scope VPRecipe[](extend, reduction))) : null;
	}

	/// The constant is the extension of its low bits.
	static bool CanConstantBeExtended(APInt constant, IRType narrowType, bool isSigned)
	{
		let narrow = constant.Trunc(narrowType.ScalarSizeInBits);
		return (isSigned ? narrow.SExt(constant.Width) : narrow.ZExt(constant.Width)) == constant;
	}

	static VPExpressionRecipe TryToCreateMulAccumulateReduction(VPReductionRecipe reduction, VPCostContext context, ref VFRange range)
	{
		let opcode = reduction.mRecurKind.Opcode;
		if ((opcode != .Add) && (opcode != .Sub))
			return null;
		let types = context.mTypes;
		let type = types.Infer(reduction);
		bool IsProfitable(VPRecipe mul, VPRecipe extend0, VPRecipe extend1, VPRecipe outer, ref VFRange range)
		{
			return range.Decide(scope [&] (count) =>
				{
					if ((extend0 != null) && (extend1 != null) && (extend0.mOpcode != extend1.mOpcode))
						return false;
					let sourceType = (extend0 != null) ? types.Infer(extend0.GetOperand(0)) : type;
					let cost = context.mTarget.GetMulAccReductionCost((extend0 == null) || (extend0.mOpcode == .ZExt), opcode, type,
						VectorUtils.ToVectorizedType(sourceType, count), .RecipThroughput);
					var separate = mul.ComputeCost(count, context) + reduction.ComputeCost(count, context);
					if (extend0 != null)
						separate += extend0.ComputeCost(count, context);
					if (extend1 != null)
						separate += extend1.ComputeCost(count, context);
					if (outer != null)
						separate += outer.ComputeCost(count, context);
					return cost.IsValid && (cost < separate);
				});
		}
		// A constant becomes an extension, too, if it can.
		void ExtendConstant(VPRecipe extend0, ref VPRecipe extend1, VPValue op, VPRecipe mul)
		{
			if ((extend0 == null) || (extend1 != null) || (op.mKind != .IRValue))
				return;
			let narrowType = types.Infer(extend0.GetOperand(0));
			let constant = op.IntConstant;
			if ((constant == null) || !CanConstantBeExtended(constant.mValue, narrowType, extend0.mOpcode == .SExt))
				return;
			let builder = scope VPBuilder(mul);
			let trunc = builder.CreateWidenCast(.Trunc, op, narrowType);
			extend1 = builder.CreateWidenCast(extend0.mOpcode, trunc, types.Infer(extend0));
			mul.SetOperand(1, extend1);
		}

		var vector = reduction.VecOp;
		VPRecipe sub = null;
		VPValue a = null;
		VPValue b = null;
		VPValue inner = null;
		if (vector.MatchOp(.Sub, out a, out b) && a.IsIntConstant(0))
		{
			sub = vector.DefiningRecipe;
			vector = b;
		}
		if (vector.MatchOp(.Mul, out a, out b))
		{
			let mul = vector as VPWidenRecipe;
			if (mul == null)
				return null;
			let extend0 = a as VPWidenCastRecipe;
			VPRecipe extend1 = b as VPWidenCastRecipe;
			ExtendConstant(extend0, ref extend1, b, mul);
			if ((extend0 != null) && (extend1 != null) && extend0.MatchExtend(out inner) && extend1.MatchExtend(out inner) &&
				IsProfitable(mul, extend0, extend1, null, ref range))
			{
				if (sub != null)
					return new VPExpressionRecipe(.ExtNegatedMulAccReduction, .(scope VPRecipe[](extend0, extend1, mul, sub, reduction)));
				return new VPExpressionRecipe(.ExtMulAccReduction, .(scope VPRecipe[](extend0, extend1, mul, reduction)));
			}
			if ((sub == null) && IsProfitable(mul, null, null, null, ref range))
				return new VPExpressionRecipe(.MulAccReduction, .(scope VPRecipe[](mul, reduction)));
		}
		if (sub != null)
			return null;
		// reduce(ext(mul(ext, ext))): the product does not wrap in the narrow type, so the inner extensions can go to the wide one.
		if (vector.MatchExtend(out inner) && inner.MatchOp(.Mul, out a, out b))
		{
			let outer = vector as VPWidenCastRecipe;
			let mul = inner as VPWidenRecipe;
			if ((outer == null) || (mul == null))
				return null;
			let extend0 = a as VPWidenCastRecipe;
			VPRecipe extend1 = b as VPWidenCastRecipe;
			ExtendConstant(extend0, ref extend1, b, mul);
			if ((extend0 != null) && (extend1 != null) && ((outer.mOpcode == extend0.mOpcode) || (extend0 == extend1)) && (extend0.mOpcode == extend1.mOpcode) &&
				IsProfitable(mul, extend0, extend1, outer, ref range) && mul.HasOneUse)
			{
				VPWidenCastRecipe Widen(VPRecipe extend)
				{
					let wide = new VPWidenCastRecipe(extend.mOpcode, extend.GetOperand(0), outer.mResultType, null, extend.mFlags, extend.mMetadata, extend.mLocation);
					wide.InsertBefore(extend);
					return wide;
				}
				let wide0 = Widen(extend0);
				let wide1 = (extend0 == extend1) ? wide0 : Widen(extend1);
				mul.SetOperand(0, wide0);
				mul.SetOperand(1, wide1);
				reduction.SetOperand(1, mul);
				return new VPExpressionRecipe(.ExtMulAccReduction, .(scope VPRecipe[](wide0, wide1, mul, reduction)));
			}
		}
		return null;
	}

	/// Bundles reductions with the extensions and multiplications that the target does along with them.
	public static void ConvertToAbstractRecipes(VPlan plan, VPCostContext context, ref VFRange range)
	{
		for (let block in plan.VectorLoopRegion.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				let reduction = recipe as VPReductionRecipe;
				if (reduction == null)
					continue;
				let next = reduction.mNext;
				let expression = TryToCreateMulAccumulateReduction(reduction, context, ref range) ??
					TryToCreateExtendedReduction(reduction, context, ref range);
				if (expression == null)
					continue;
				block.Insert(expression, next);
				reduction.ReplaceAllUsesWith(expression);
			}
		}
	}

	public static void MaterializeBroadcasts(VPlan plan)
	{
		if (plan.HasScalarVFOnly)
			return;
		let values = scope List<VPValue>();
		if (!plan.GetOrCreateBackedgeTakenCount().mUsers.IsEmpty)
			values.Add(plan.mBackedgeTakenCount);
		for (let liveIn in plan.mLiveIns)
			values.Add(liveIn);
		for (let recipe in plan.mEntry.Recipes)
		{
			for (int i < recipe.NumDefinedValues)
				values.Add(recipe.GetDefinedValue(i));
		}
		let preheader = plan.VectorPreheader;
		for (let value in values)
		{
			if (VPUtils.OnlyScalarValuesUsed(value) || ((value.mKind == .IRValue) && (value.mUnderlying is Constant)))
				continue;
			bool isUsedInPreheader = false;
			for (let user in value.mUsers)
				isUsedInPreheader |= !user.UsesScalars(value) && (user.mParent == preheader);
			let broadcast = scope VPBuilder(preheader, isUsedInPreheader ? preheader.mFirst : null).CreateOp(.Broadcast, value);
			value.ReplaceUsesWithIf(broadcast, scope [&] (user, index) => (user != broadcast) && !user.UsesScalars(value));
		}
	}

	/// The vector trip count is known if the one of the loop is.
	public static void MaterializeConstantVectorTripCount(VPlan plan, ElementCount bestVF, int bestUF, PredicatedScalarEvolution evolution)
	{
		if (!plan.HasScalarTail || (plan.MiddleBlock.SingleSuccessor == plan.ScalarPreheader) || (plan.mTripCount.mKind != .IRValue))
			return;
		let se = evolution.mSE;
		let count = se.GetSCEV(plan.mTripCount.mUnderlying) as SCEVConstant;
		if (count == null)
			return;
		let step = se.GetElementCount(count.mType, bestVF.Times((.)bestUF));
		if (let known = se.GetMulExpr(se.GetUDivExpr(count, step), step) as SCEVConstant)
			plan.mVectorTripCount.SetUnderlying(known.mValue);
	}

	public static void MaterializeBackedgeTakenCount(VPlan plan, VPBasicBlock preheader)
	{
		let count = plan.GetOrCreateBackedgeTakenCount();
		if (count.mUsers.IsEmpty)
			return;
		let type = scope VPTypeAnalysis(plan).Infer(plan.mTripCount);
		count.ReplaceAllUsesWith(scope VPBuilder(preheader, preheader.mFirst).CreateOp(.Sub, plan.mTripCount, plan.GetConstantInt(type, 1), null, "trip.count.minus.1"));
	}

	/// Adds the steps from scalars of each lane to vectors and back.
	public static void MaterializePacksAndUnpacks(VPlan plan)
	{
		if (plan.HasScalarVFOnly)
			return;
		let types = scope VPTypeAnalysis(plan);
		let region = plan.VectorLoopRegion;
		let inside = region.mEntry.DepthFirst<VPBasicBlock>(scope .());
		let all = plan.mEntry.DepthFirst<VPBasicBlock>(scope .());
		all.AddRange(inside);
		for (let block in all)
		{
			for (let recipe in block.Recipes)
			{
				if (let replicate = recipe as VPReplicateRecipe)
				{
					if (replicate.mIsSingleScalar)
						continue;
				}
				else if (let inst = recipe as VPInstruction)
				{
					if (VPUtils.OnlyFirstLaneUsed(inst) || !inst.DoesGeneratePerAllLanes)
						continue;
				}
				else
					continue;
				// Users in replicate regions take the lanes out of the vector for now.
				bool NeedsVector(VPRecipe user) => !user.UsesScalars(recipe) || (user.Region != region);
				bool isNeeded = false;
				for (let user in recipe.mUsers)
					isNeeded |= NeedsVector(user);
				if (!isNeeded)
					continue;
				let pack = new VPInstruction(types.Infer(recipe).IsStruct ? .BuildStructVector : .BuildVector, .(scope VPValue[](recipe)));
				pack.InsertAfter(recipe);
				recipe.ReplaceUsesWithIf(pack, scope [&] (user, index) => (user != pack) && NeedsVector(user));
			}
		}
		for (let block in inside)
		{
			for (let recipe in block.Recipes)
			{
				switch (recipe.mKind)
				{
				case .Replicate, .Instruction, .ScalarIVSteps, .DerivedIV, .CanonicalIVPHI: continue;
				default:
				}
				for (int i < recipe.NumDefinedValues)
				{
					let value = recipe.GetDefinedValue(i);
					if (VPUtils.IsSingleScalar(value) || VPUtils.OnlyFirstLaneUsed(value))
						continue;
					bool NeedsScalars(VPRecipe user) => user.UsesScalars(value) && ((user.Region == null) || !user.Region.mIsReplicator);
					bool isNeeded = false;
					for (let user in value.mUsers)
						isNeeded |= NeedsScalars(user);
					if (!isNeeded)
						continue;
					let unpack = new VPInstruction(.Unpack, .(scope VPValue[](value)));
					if (recipe.IsPhi)
						block.Insert(unpack, block.FirstNonPhi);
					else
						unpack.InsertAfter(recipe);
					// Unlike upstream's, this condition has to leave out the new user.
					value.ReplaceUsesWithIf(unpack, scope [&] (user, index) => (user != unpack) && NeedsScalars(user));
				}
			}
		}
	}

	public static void MaterializeVectorTripCount(VPlan plan, VPBasicBlock preheader, bool foldsTail, bool requiresScalarEpilogue)
	{
		let result = plan.mVectorTripCount;
		if (result.mUsers.IsEmpty || (result.mUnderlying != null))
			return;
		var count = plan.mTripCount;
		let type = scope VPTypeAnalysis(plan).Infer(count);
		let builder = scope VPBuilder(preheader, preheader.mFirst);
		VPValue step = plan.mVFxUF;
		// Rounded up if the tail is folded. It is fine if this wraps, as the induction does so, too.
		if (foldsTail)
			count = builder.CreateOp(.Add, count, builder.CreateOp(.Sub, step, plan.GetConstantInt(type, 1)), null, "n.rnd.up");
		VPValue rest = builder.CreateOp(.URem, count, step, null, "n.mod.vf");
		// At least one scalar iteration has to remain in some cases.
		if (requiresScalarEpilogue)
			rest = builder.CreateSelect(builder.CreateICmp(.IEQ, rest, plan.GetConstantInt(type, 0)), step, rest);
		result.ReplaceAllUsesWith(builder.CreateOp(.Sub, count, rest, null, "n.vec"));
	}

	public static void MaterializeVFAndVFxUF(VPlan plan, VPBasicBlock preheader, ElementCount count)
	{
		let builder = scope VPBuilder(preheader, preheader.mFirst);
		let type = scope VPTypeAnalysis(plan).Infer(plan.mTripCount);
		if (plan.mVF.mUsers.IsEmpty)
		{
			plan.mVFxUF.ReplaceAllUsesWith(builder.CreateElementCount(type, count.Times((.)plan.UF)));
			return;
		}
		let runtimeVF = builder.CreateElementCount(type, count);
		if (!VPUtils.OnlyScalarValuesUsed(plan.mVF))
		{
			let broadcast = builder.CreateOp(.Broadcast, runtimeVF);
			plan.mVF.ReplaceUsesWithIf(broadcast, scope [&] (user, index) => !user.UsesScalars(plan.mVF));
		}
		plan.mVF.ReplaceAllUsesWith(runtimeVF);
		plan.mVFxUF.ReplaceAllUsesWith(builder.CreateOverflowingOp(.Mul, runtimeVF, plan.GetConstantInt(type, (uint64)plan.UF), true, false));
	}

	/// Makes code for expressions at the end of the entry block, which the plan then sees as values from outside.
	public static void ExpandSCEVs(VPlan plan, ScalarEvolution evolution, Dictionary<SCEV, Value> expanded)
	{
		let expander = scope SCEVExpander(evolution, "induction", false);
		let entry = (VPIRBasicBlock)plan.mEntry;
		let block = entry.mBlock;
		for (let recipe in entry.Recipes)
		{
			if (recipe.mKind == .IRInstruction)
				continue;
			let expand = recipe as VPExpandSCEVRecipe;
			if (expand == null)
				break;
			let value = expander.ExpandCodeFor(expand.mExpr, expand.mExpr.mType, block.Terminator);
			expanded[expand.mExpr] = value;
			let liveIn = plan.GetOrAddLiveIn(value);
			expand.ReplaceAllUsesWith(liveIn);
			if (plan.mTripCount == expand)
				plan.mTripCount = liveIn;
			expand.EraseFromParent();
		}
		// The new instructions belong to the block of the plan, too.
		var position = entry.mFirst;
		for (let inst in block.Instructions)
		{
			if (inst == block.Terminator)
				break;
			if ((position != null) && (position.mKind == .IRInstruction) && (((VPIRInstruction)position).mInst == inst))
			{
				position = position.mNext;
				continue;
			}
			entry.Insert(new VPIRInstruction(inst), position);
		}
	}

	public static void AddBranchWeightToMiddleTerminator(VPlan plan, ElementCount count, int? vscaleForTuning)
	{
		let term = plan.MiddleBlock.Terminator;
		if (term == null)
			return;
		// All numbers of remaining iterations are taken to be equally likely.
		var step = (uint64)plan.UF * count.mCount;
		if (count.mScalable && vscaleForTuning.HasValue)
			step *= (.)vscaleForTuning.Value;
		term.mMetadata.Set((.)MDKind.Prof, ProfData.CreateBranchWeights(plan.Context, .(scope uint64[](1, step - 1))));
	}

	static VPValue TryToComputeEndValue(VPWidenInductionRecipe induction, VPBuilder builder, VPTypeAnalysis types, VPValue vectorTripCount)
	{
		let intOrFp = induction as VPWidenIntOrFpInductionRecipe;
		// Truncated ones go on from their last lane.
		if ((intOrFp != null) && (intOrFp.mTrunc != null))
			return null;
		VPValue end = vectorTripCount;
		if ((intOrFp == null) || !intOrFp.IsCanonical)
			end = builder.CreateDerivedIV(induction.mDescriptor.mKind, FPOperator(induction.mDescriptor.mInductionBinOp), induction.StartValue, vectorTripCount,
				induction.StepValue);
		let type = types.Infer(induction);
		if (type != types.Infer(end))
			end = builder.CreateScalarCast(.Trunc, end, type, induction.mLocation);
		return end;
	}

	/// Sets where the scalar loop goes on after the vector loop.
	public static void UpdateScalarResumePhis(VPlan plan, Dictionary<VPValue, VPValue> endValues)
	{
		let types = scope VPTypeAnalysis(plan);
		let scalarPreheader = plan.ScalarPreheader;
		let middle = (VPBasicBlock)scalarPreheader.mPreds[0];
		let preheaderBuilder = scope VPBuilder((VPBasicBlock)plan.VectorLoopRegion.SinglePredecessor);
		let middleBuilder = scope VPBuilder(middle, middle.FirstNonPhi);
		for (let recipe in scalarPreheader.Phis)
		{
			let resume = (VPInstruction)recipe;
			let phi = (VPHeaderPHIRecipe)resume.GetOperand(0);
			if (let induction = phi as VPWidenInductionRecipe)
			{
				if (let end = TryToComputeEndValue(induction, preheaderBuilder, types, plan.mVectorTripCount))
				{
					endValues[induction] = end;
					resume.SetOperand(0, end);
					resume.mName.Set("bc.resume.val");
				}
				continue;
			}
			bool isRecurrence = phi.mKind == .FirstOrderRecurrencePHI;
			var value = phi.BackedgeValue;
			if (isRecurrence)
				value = middleBuilder.CreateOp(.ExtractLastLane, middleBuilder.CreateOp(.ExtractLastPart, value), null, "vector.recur.extract");
			resume.mName.Set(isRecurrence ? "scalar.recur.init" : "bc.merge.rdx");
			resume.SetOperand(0, value);
		}
	}

	/// Users of a recurrence after the loop need the value before the last one.
	public static void AddExitUsersForFirstOrderRecurrences(VPlan plan, ref VFRange range)
	{
		let middle = plan.MiddleBlock;
		let builder = scope VPBuilder(middle, middle.FirstNonPhi);
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			if (phi.mKind != .FirstOrderRecurrencePHI)
				continue;
			for (let recipe in VPBasicBlock.RecipesFrom(middle.FirstNonPhi))
			{
				VPValue part = null;
				VPValue value = null;
				if (!recipe.MatchInst(.ExtractLastLane, out part) || !part.MatchInst(.ExtractLastPart, out value) || (value != phi))
					continue;
				if (range.Decide(scope (count) => count.mScalable && (count.mCount == 1)))
					return;
				recipe.ReplaceAllUsesWith(builder.CreateOp(.ExtractPenultimateElement, ((VPHeaderPHIRecipe)phi).BackedgeValue, null, "vector.recur.extract.for.phi"));
			}
		}
	}

	static VPRecipe AddLaneMaskPhiAndUpdateExitBranch(VPlan plan, bool withoutRuntimeCheck)
	{
		let region = plan.VectorLoopRegion;
		let exiting = region.ExitingBasicBlock;
		let induction = region.CanonicalIV;
		let increment = induction.BackedgeRecipe;
		increment.mFlags.DropPoisonGeneratingFlags();
		let location = increment.mLocation;
		let builder = scope VPBuilder(plan.VectorPreheader);
		let original = plan.mTripCount;
		// Without a check for overflow the trip count is reduced instead of adding to the induction first.
		VPValue tripCount = withoutRuntimeCheck ? builder.CreateOp(.CalculateTripCountMinusVF, original, location) : original;
		VPValue next = withoutRuntimeCheck ? induction : increment;
		let noWrap = VPIRFlags.Wrap(false, false);
		let entryIncrement = builder.CreateNaryOp(.CanonicalIVIncrementForPart, .(scope VPValue[](induction.StartValue)), noWrap, location, "index.part.next");
		let multiplier = plan.GetConstantInt(region.CanonicalIVType, 1);
		let entryMask = builder.CreateNaryOp(.ActiveLaneMask, .(scope VPValue[](entryIncrement, original, multiplier)), location, "active.lane.mask.entry");
		let phi = new VPActiveLaneMaskPHIRecipe(entryMask, null);
		phi.InsertAfter(induction);
		let term = exiting.Terminator;
		builder.SetInsertPoint(term);
		let loopIncrement = builder.CreateNaryOp(.CanonicalIVIncrementForPart, .(scope VPValue[](next)), noWrap, location);
		let mask = builder.CreateNaryOp(.ActiveLaneMask, .(scope VPValue[](loopIncrement, tripCount, multiplier)), location, "active.lane.mask.next");
		phi.AddOperand(mask);
		builder.CreateOp(.BranchOnCond, builder.CreateNot(mask, location), location);
		term.EraseFromParent();
		return phi;
	}

	static VPRecipe FindHeaderMask(VPlan plan)
	{
		let inductions = scope List<VPRecipe>();
		for (let user in plan.VectorLoopRegion.CanonicalIV.mUsers)
		{
			if (user.mKind == .WidenCanonicalIV)
				inductions.Add(user);
		}
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			if ((phi.mKind == .WidenIntOrFpInduction) && ((VPWidenIntOrFpInductionRecipe)phi).IsCanonical)
				inductions.Add(phi);
		}
		for (let induction in inductions)
		{
			for (let user in induction.mUsers)
			{
				if ((user.mKind == .Instruction) && VPUtils.IsHeaderMask(user, plan))
					return user;
			}
		}
		return null;
	}

	/// Uses the intrinsic for the mask of the header instead of a comparison.
	public static void AddActiveLaneMask(VPlan plan, bool forControlFlow, bool withoutRuntimeCheck)
	{
		VPRecipe wide = null;
		for (let user in plan.VectorLoopRegion.CanonicalIV.mUsers)
		{
			if (user.mKind == .WidenCanonicalIV)
			{
				wide = user;
				break;
			}
		}
		let headerMask = FindHeaderMask(plan);
		VPRecipe mask = null;
		if (forControlFlow)
			mask = AddLaneMaskPhiAndUpdateExitBranch(plan, withoutRuntimeCheck);
		else
		{
			let builder = scope VPBuilder();
			builder.SetInsertPointAfter(wide);
			mask = builder.CreateNaryOp(.ActiveLaneMask, .(scope VPValue[](wide, plan.mTripCount, plan.GetConstantInt(plan.VectorLoopRegion.CanonicalIVType, 1))), null,
				"active.lane.mask");
		}
		headerMask.ReplaceAllUsesWith(mask);
		headerMask.EraseFromParent();
	}
}
