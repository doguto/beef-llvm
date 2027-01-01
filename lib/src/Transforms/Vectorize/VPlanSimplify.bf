// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanTransforms.cpp: simplification of recipes
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Vectorize;

extension VPlanTransforms
{
	/// The value of a recipe whose operands are all values from outside the loop.
	static VPValue TryToFoldLiveIns(VPRecipe recipe, Span<VPValue> operands, DataLayout layout, VPTypeAnalysis types)
	{
		switch (recipe.mKind)
		{
		case .Instruction, .Widen, .WidenCast, .WidenGEP, .Replicate, .WidenIntrinsic:
		default: return null;
		}
		let ops = scope List<Value>();
		for (let operand in operands)
		{
			if (!operand.IsLiveIn || (operand.mUnderlying == null))
				return null;
			ops.Add(operand.mUnderlying);
		}
		let query = SimplifyQuery(layout);
		let opcode = recipe.mOpcode;
		Value result = null;
		if (let intrinsic = recipe as VPWidenIntrinsicRecipe)
		{
			if (ops.Count == 2)
				result = InstructionSimplify.SimplifyBinaryIntrinsic(intrinsic.mIntrinsic, types.Infer(recipe), ops[0], ops[1], query, null);
		}
		else if (opcode.IsBinaryOp)
			result = InstructionSimplify.SimplifyBinOp(opcode.IR, ops[0], ops[1], query);
		else if (opcode.IsCast)
			result = InstructionSimplify.SimplifyCastInst(opcode.IR, ops[0], types.Infer(recipe), query);
		else
		{
			let context = recipe.mParent.mPlan.Context;
			switch (opcode)
			{
			case .LogicalAnd: result = InstructionSimplify.SimplifySelectInst(ops[0], ops[1], context.GetNull(ops[1].mType), query);
			case .Not: result = InstructionSimplify.SimplifyBinOp(.Xor, ops[0], context.GetAllOnes(ops[0].mType), query);
			case .Select: result = InstructionSimplify.SimplifySelectInst(ops[0], ops[1], ops[2], query);
			case .ICmp, .FCmp: result = InstructionSimplify.SimplifyCmpInst(.(recipe.mFlags.mPredicate), ops[0], ops[1], query);
			case .GetElementPtr:
				let gep = (GetElementPtrInst)recipe.mUnderlying;
				result = InstructionSimplify.SimplifyGEPInst(gep.mSourceType, ops[0], .(ops.Ptr + 1, ops.Count - 1), recipe.mFlags.GEPFlags, query);
			case .PtrAdd, .WidePtrAdd:
				result = InstructionSimplify.SimplifyGEPInst(context.Int8Type, ops[0], .(ops.Ptr + 1, 1), recipe.mFlags.GEPFlags, query);
			case .ExtractElement: result = ops[0];
			default:
			}
		}
		return (result != null) ? recipe.mParent.mPlan.GetOrAddLiveIn(result) : null;
	}

	/// An unordered comparison of a value with itself
	static bool MatchIsNaN(VPValue value, out VPValue x)
	{
		VPValue y = null;
		return value.MatchOp(.FCmp, out x, out y) && (value.DefiningRecipe.mFlags.mPredicate == .UNO) && (x == y);
	}

	static bool IsBuildVector(VPValue value) => value.IsInst(.BuildVector);

	/// Turns a comparison around if all of its users want the opposite.
	static void FoldNotIntoCompare(VPRecipe not, VPValue value)
	{
		let compare = value.DefiningRecipe;
		if ((compare == null) || (!value.IsOp(.ICmp, 2) && !value.IsOp(.FCmp, 2)))
			return;
		VPValue a = null;
		VPValue b = null;
		VPValue c = null;
		for (let user in compare.mUsers)
		{
			if (user.MatchNot(out a) && (a == compare))
				continue;
			if (!user.MatchOp(.Select, out a, out b, out c) || (a != compare))
				return;
		}
		compare.mFlags.mPredicate = compare.mFlags.mPredicate.Inverse;
		let users = scope List<VPRecipe>();
		users.AddRange(compare.mUsers);
		for (let user in users)
		{
			if (user.MatchOp(.Select, out a, out b, out c) && (a == compare))
			{
				user.SetOperand(1, c);
				user.SetOperand(2, b);
			}
			else
				user.ReplaceAllUsesWith(compare);
		}
		if ((compare.mLocation == null) && (not.mLocation != null))
			compare.mLocation = not.mLocation;
	}

	static void SimplifyRecipe(VPRecipe def, VPTypeAnalysis types)
	{
		let plan = def.mParent.mPlan;
		if (let folded = TryToFoldLiveIns(def, def.Operands, plan.mScalarHeader.mBlock.DataLayout, types))
		{
			def.ReplaceAllUsesWith(folded);
			return;
		}
		if ((def.mKind == .PredInstPHI) && (def.GetOperand(0).mKind == .IRValue))
			def.ReplaceAllUsesWith(def.GetOperand(0));

		let builder = scope VPBuilder(def);
		VPValue a = null;
		VPValue b = null;
		VPValue c = null;
		VPValue x = null;
		VPValue y = null;
		VPValue z = null;
		VPValue w = null;
		if (def.MatchOp(.Trunc, out b) && b.MatchExtend(out a))
		{
			let type = types.Infer(def);
			let innerType = types.Infer(a);
			if (type == innerType)
				def.ReplaceAllUsesWith(a);
			else
			{
				if (def.mKind == .Replicate)
					return;
				if (innerType.ScalarSizeInBits < type.ScalarSizeInBits)
				{
					let extend = builder.CreateWidenCast(b.MatchOp(.SExt, out x) ? .SExt : .ZExt, a, type);
					// The underlying extension has another type; it is there for its cost.
					if (b.mUnderlying != null)
						extend.SetUnderlying(b.mUnderlying);
					def.ReplaceAllUsesWith(extend);
				}
				else if (innerType.ScalarSizeInBits > type.ScalarSizeInBits)
					def.ReplaceAllUsesWith(builder.CreateWidenCast(.Trunc, a, type));
			}
		}

		if (def.MatchOp(.Or, out a, out b))
		{
			// (x && y) || (x && !y)
			for (int order < 2)
			{
				let first = (order == 0) ? a : b;
				let second = (order == 0) ? b : a;
				if (first.MatchLogicalAnd(out x, out y) && second.MatchLogicalAnd(out z, out w) && (x == z) && w.MatchNot(out c) && (c == y))
				{
					def.ReplaceAllUsesWith(x);
					def.EraseFromParent();
					return;
				}
			}
			if (b.IsAllOnes || a.IsAllOnes)
			{
				def.ReplaceAllUsesWith(b.IsAllOnes ? b : a);
				return;
			}
			if (b.IsIntConstant(0) || a.IsIntConstant(0))
			{
				def.ReplaceAllUsesWith(b.IsIntConstant(0) ? a : b);
				return;
			}
		}
		if (def.MatchOp(.And, out a, out b) && (b.IsIntConstant(0) || a.IsIntConstant(0)))
		{
			def.ReplaceAllUsesWith(b.IsIntConstant(0) ? b : a);
			return;
		}
		if (def.MatchLogicalAnd(out x, out y) && y.IsFalse)
		{
			def.ReplaceAllUsesWith(def.GetOperand(1));
			return;
		}
		// (x && y) || (x && z) -> x && (y || z), unless it needs one more recipe
		if (def.MatchOp(.Or, out a, out b) && a.MatchLogicalAnd(out x, out y) && b.MatchLogicalAnd(out w, out z) && (x == w) &&
			(!a.HasMoreThanOneUniqueUser || !b.HasMoreThanOneUniqueUser))
		{
			def.ReplaceAllUsesWith(builder.CreateLogicalAnd(x, builder.CreateOr(y, z)));
			return;
		}
		if (def.MatchLogicalAnd(out x, out y) && y.MatchNot(out a) && (a == x))
		{
			def.ReplaceAllUsesWith(plan.False);
			return;
		}
		if (def.MatchOp(.Select, out c, out x, out y))
		{
			if (x == y)
			{
				def.ReplaceAllUsesWith(x);
				return;
			}
			if (c.MatchNot(out a))
			{
				def.SetOperand(0, a);
				def.SetOperand(1, y);
				def.SetOperand(2, x);
				return;
			}
		}
		// (x && y) && z -> x && (y && z): x may be the header mask, which can go away then
		if (def.MatchLogicalAnd(out a, out z) && a.MatchLogicalAnd(out x, out y) && x.HasMoreThanOneUniqueUser)
		{
			def.ReplaceAllUsesWith(builder.CreateLogicalAnd(x, builder.CreateLogicalAnd(y, z)));
			return;
		}
		if (def.MatchOp(.Add, out a, out b) && (b.IsIntConstant(0) || a.IsIntConstant(0)))
		{
			def.ReplaceAllUsesWith(b.IsIntConstant(0) ? a : b);
			return;
		}
		if (def.MatchOp(.Mul, out a, out b))
		{
			if (b.IsIntConstant(1) || a.IsIntConstant(1))
			{
				def.ReplaceAllUsesWith(b.IsIntConstant(1) ? a : b);
				return;
			}
			if (b.IsIntConstant(0) || a.IsIntConstant(0))
			{
				def.ReplaceAllUsesWith(b.IsIntConstant(0) ? b : a);
				return;
			}
			bool isSecond = b.IntConstant != null;
			let factor = isSecond ? b.IntConstant : a.IntConstant;
			if ((factor != null) && factor.mValue.IsPowerOf2)
			{
				let shift = plan.GetConstantInt(factor.mValue.Width, (uint64)factor.mValue.LogBase2);
				def.ReplaceAllUsesWith(builder.CreateNaryOp(.Shl, .(scope VPValue[](isSecond ? a : b, shift)), def.mFlags, def.mLocation));
				return;
			}
		}
		bool isInReplicateRegion = (def.Region != null) && def.Region.mIsReplicator;
		if (!isInReplicateRegion && def.MatchOp(.UDiv, out a, out b) && (b.IntConstant != null) && b.IntConstant.mValue.IsPowerOf2)
		{
			let divisor = b.IntConstant.mValue;
			def.ReplaceAllUsesWith(builder.CreateOp(.LShr, a, plan.GetConstantInt(divisor.Width, (uint64)divisor.LogBase2), def.mLocation));
			return;
		}
		if (def.MatchNot(out a))
		{
			if (a.MatchNot(out b))
			{
				def.ReplaceAllUsesWith(b);
				return;
			}
			FoldNotIntoCompare(def, a);
		}

		// Two checks for NaN can be one comparison.
		if (def.IsInst(.AnyOf))
		{
			let newOps = scope List<VPValue>();
			VPValue unpaired = null;
			for (let op in def.Operands)
			{
				if ((op.mUsers.Count > 1) || !MatchIsNaN(op, out x))
					newOps.Add(op);
				else if (unpaired == null)
					unpaired = op;
				else
				{
					newOps.Add(builder.CreateFCmp(.UNO, unpaired.DefiningRecipe.GetOperand(0), x));
					unpaired = null;
				}
			}
			if (unpaired != null)
				newOps.Add(unpaired);
			if (newOps.Count < def.NumOperands)
			{
				def.ReplaceAllUsesWith(builder.CreateNaryOp(.AnyOf, newOps));
				return;
			}
		}
		if (def.MatchOp(.Or, out a, out b) && MatchIsNaN(a, out x) && MatchIsNaN(b, out y))
		{
			def.ReplaceAllUsesWith(builder.CreateFCmp(.UNO, x, y));
			return;
		}

		if ((def.mKind == .DerivedIV) && def.GetOperand(0).IsIntConstant(0) && (def.GetOperand(2).IsIntConstant(1) || def.GetOperand(1).IsIntConstant(0)) &&
			(types.Infer(def.GetOperand(1)) == types.Infer(def)))
		{
			def.ReplaceAllUsesWith(def.GetOperand(1));
			return;
		}
		if (def.MatchInst(.WideIVStep, out x, out y) && y.IsIntConstant(1))
		{
			let type = types.Infer(def);
			if (types.Infer(x) != type)
				x = builder.CreateWidenCast(.Trunc, x, type);
			def.ReplaceAllUsesWith(x);
			return;
		}
		if (def.mKind == .FirstOrderRecurrencePHI)
		{
			if (def.GetOperand(0) == def.GetOperand(1))
				def.ReplaceAllUsesWith(def.GetOperand(0));
			return;
		}
		if (def.MatchInst(.ExtractLastLane, out a))
		{
			if (IsBuildVector(a))
			{
				def.ReplaceAllUsesWith(a.DefiningRecipe.LastOperand);
				return;
			}
			if (plan.HasScalarVFOnly)
			{
				def.ReplaceAllUsesWith(a);
				return;
			}
		}
		if (def.MatchInst(.ExtractPenultimateElement, out a) && IsBuildVector(a))
		{
			def.ReplaceAllUsesWith(a.DefiningRecipe.GetOperand(a.DefiningRecipe.NumOperands - 2));
			return;
		}
		if (def.MatchInst(.ExtractElement, out a, out b) && IsBuildVector(a) && (b.IntConstant != null))
		{
			def.ReplaceAllUsesWith(a.DefiningRecipe.GetOperand((int)b.IntConstant.mValue.ZExtValue));
			return;
		}
		if (IsBuildVector(def))
		{
			bool areEqual = true;
			for (let op in def.Operands)
				areEqual &= op == def.GetOperand(0);
			if (areEqual)
			{
				def.ReplaceAllUsesWith(builder.CreateOp(.Broadcast, def.GetOperand(0)));
				return;
			}
		}
		// The condition of a select can be a scalar.
		if (def.MatchOp(.Select, out a, out x, out y) && a.MatchInst(.Broadcast, out c))
		{
			def.SetOperand(0, c);
			return;
		}
		if (def.IsInst(.PHI))
		{
			if (def.NumOperands == 1)
				def.ReplaceAllUsesWith(def.GetOperand(0));
			return;
		}

		if (!plan.IsUnrolled)
			return;

		// After unrolling the first operand may be followed by several values; only one is handled.
		if (def.MatchInst(.ExtractLane, out b, out a) && VPUtils.IsSingleScalar(a))
		{
			def.ReplaceAllUsesWith(a);
			return;
		}
		// An invariant increment of a phi can be added to its start value.
		if (def.MatchOp(.Add, out x, out y) && (y.mKind == .IRValue) && x.IsInst(.PHI))
		{
			let phi = x.DefiningRecipe;
			if ((phi.GetOperand(1) != def) && phi.GetOperand(0).IsIntConstant(0) && (phi.SingleUser == def))
			{
				phi.SetOperand(0, y);
				def.ReplaceAllUsesWith(phi);
				return;
			}
		}
		if (let pointer = def as VPVectorPointerRecipe)
		{
			if ((pointer.Offset == null) || pointer.Offset.IsIntConstant(0))
			{
				def.ReplaceAllUsesWith(def.GetOperand(0));
				return;
			}
		}
		if (let steps = def as VPScalarIVStepsRecipe)
		{
			if ((steps.UnrollPart == 0) && VPUtils.OnlyFirstLaneUsed(steps))
			{
				def.ReplaceAllUsesWith(def.GetOperand(0));
				return;
			}
		}
		if (def.MatchInst(.ReductionStartVector, out a, out b, out c))
		{
			def.ReplaceUsesWithIf(a, scope (user, index) => (user.mKind == .ReductionPHI) && ((VPReductionPHIRecipe)user).IsInLoop);
			return;
		}
		if (def.MatchInst(.ExtractLastLane, out b))
		{
			if (b.MatchInst(.Broadcast, out a))
			{
				def.ReplaceAllUsesWith(a);
				return;
			}
			if (((b.mKind == .Instruction) && VPUtils.IsSingleScalar(b)) || ((b.mKind == .Replicate) && ((VPReplicateRecipe)b).mIsSingleScalar))
			{
				bool areScalar = true;
				for (let user in b.mUsers)
					areScalar &= (user == def) || user.UsesScalars(b);
				if (areScalar)
				{
					def.ReplaceAllUsesWith(b);
					return;
				}
			}
		}
		if ((plan.UF == 1) && def.MatchInst(.ExtractLastPart, out a))
			def.ReplaceAllUsesWith(a);
	}

	public static void SimplifyRecipes(VPlan plan)
	{
		let types = scope VPTypeAnalysis(plan);
		for (let block in plan.mEntry.ReversePostOrderDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (recipe.IsSingleDefKind)
					SimplifyRecipe(recipe, types);
			}
		}
	}

	/// Recipes that compute the same for all lanes become scalar.
	static void NarrowToSingleScalarRecipes(VPlan plan)
	{
		if (plan.HasScalarVFOnly)
			return;
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.ReverseRecipes)
			{
				switch (recipe.mKind)
				{
				case .Widen, .WidenGEP, .Replicate, .WidenStore:
				default: continue;
				}
				let replicate = recipe as VPReplicateRecipe;
				if ((replicate != null) && (replicate.mIsSingleScalar || replicate.mIsPredicated))
					continue;
				// A scatter to one address stores the last lane.
				if (let store = recipe as VPWidenStoreRecipe)
				{
					if (store.mIsConsecutive || (store.Mask != null) || !VPUtils.IsSingleScalar(store.Address))
						continue;
					let extract = scope VPBuilder(store).CreateOp(.ExtractLastLane, store.GetOperand(1));
					new VPReplicateRecipe(store.mIngredient, .(scope VPValue[](extract, store.Address)), true, null, .(), store.mMetadata).InsertBefore(store);
					store.EraseFromParent();
					continue;
				}
				if ((replicate != null) && (recipe.mOpcode == .Store) && VPUtils.IsSingleScalar(recipe.GetOperand(1)))
				{
					let clone = new VPReplicateRecipe(recipe.UnderlyingInstr, recipe.Operands, true, null, recipe.mFlags, recipe.mMetadata, recipe.mLocation);
					clone.InsertBefore(recipe);
					let builder = scope VPBuilder(clone);
					var extract = clone.GetOperand(0);
					if (VPUtils.IsUniformAcrossVFsAndUFs(recipe.GetOperand(1)))
						extract = builder.CreateOp(.ExtractLastPart, extract);
					extract = builder.CreateOp(.ExtractLastLane, extract);
					clone.SetOperand(0, extract);
					recipe.EraseFromParent();
					continue;
				}
				if (!VPUtils.IsSingleScalar(recipe))
					continue;
				// There must not be more broadcasts than before.
				bool areScalarsUsed = true;
				for (let user in recipe.mUsers)
					areScalarsUsed &= user.IsInst(.ExtractLastLane) || user.IsInst(.ExtractLastPart) || user.IsInst(.ExtractPenultimateElement) || user.UsesScalars(recipe);
				if (!areScalarsUsed)
				{
					bool savesBroadcast = false;
					for (let op in recipe.Operands)
					{
						if (op.SingleUser != recipe)
							continue;
						savesBroadcast |= ((op.mKind == .IRValue) && !(op.mUnderlying is Constant)) ||
							((op.mKind == .Replicate) && ((VPReplicateRecipe)op).mIsSingleScalar);
					}
					if (!savesBroadcast)
						continue;
				}
				let clone = new VPReplicateRecipe(recipe.UnderlyingInstr, recipe.Operands, true, null, recipe.mFlags);
				clone.InsertBefore(recipe);
				recipe.ReplaceAllUsesWith(clone);
				if (IsDead(recipe))
					recipe.EraseFromParent();
			}
		}
	}

	/// All masks are (common && x): x is enough.
	static void RemoveCommonBlendMask(VPBlendRecipe blend)
	{
		if (blend.IsNormalized)
			return;
		VPValue common = null;
		VPValue a = null;
		VPValue b = null;
		if (!blend.GetMask(0).MatchLogicalAnd(out common, out b))
			return;
		for (int i < blend.NumIncomingValues)
		{
			if (!blend.GetMask(i).MatchLogicalAnd(out a, out b) || (a != common))
				return;
		}
		for (int i < blend.NumIncomingValues)
			blend.SetMask(i, blend.GetMask(i).DefiningRecipe.GetOperand(1));
	}

	static void SimplifyBlends(VPlan plan)
	{
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				let blend = recipe as VPBlendRecipe;
				if (blend == null)
					continue;
				RemoveCommonBlendMask(blend);

				VPValue unique = null;
				int numUnique = 0;
				for (int i < blend.NumIncomingValues)
				{
					if (((i == 0) && blend.IsNormalized) || !blend.GetMask(i).IsFalse)
					{
						let value = blend.GetBlendValue(i);
						if (numUnique == 0)
						{
							unique = value;
							numUnique = 1;
						}
						else if (value != unique)
							numUnique = 2;
					}
				}
				if (numUnique == 1)
				{
					blend.ReplaceAllUsesWith(unique);
					blend.EraseFromParent();
					continue;
				}
				if (blend.IsNormalized)
					continue;

				// The first value needs no mask; best one whose mask is used only here.
				int start = 0;
				for (int i < blend.NumIncomingValues)
				{
					let mask = blend.GetMask(i);
					if ((mask.mUsers.Count == 1) && !mask.IsFalse)
					{
						start = i;
						break;
					}
				}
				let operands = scope List<VPValue>() { blend.GetBlendValue(start) };
				for (int i < blend.NumIncomingValues)
				{
					if (i == start)
						continue;
					operands.Add(blend.GetBlendValue(i));
					operands.Add(blend.GetMask(i));
				}
				let newBlend = new VPBlendRecipe(blend.mUnderlying as PHINode, operands, blend.mLocation);
				newBlend.InsertBefore(blend);
				let deadMask = blend.GetMask(start);
				blend.ReplaceAllUsesWith(newBlend);
				blend.EraseFromParent();
				RecursivelyDeleteDeadRecipes(deadMask);

				VPValue newMask = null;
				if ((newBlend.NumOperands == 3) && newBlend.GetMask(1).MatchNot(out newMask))
				{
					let first = newBlend.GetOperand(0);
					let second = newBlend.GetOperand(1);
					let oldMask = newBlend.GetOperand(2);
					newBlend.SetOperand(0, second);
					newBlend.SetOperand(1, first);
					newBlend.SetOperand(2, newMask);
					if (oldMask.mUsers.IsEmpty)
						oldMask.DefiningRecipe.EraseFromParent();
				}
			}
		}
	}

	/// The induction that is only compared with the backedge-taken count for the header mask gets the narrowest type that is wide enough.
	static bool OptimizeVectorInductionWidth(VPlan plan, ElementCount bestVF, int bestUF)
	{
		if (plan.VectorLoopRegion == null)
			return false;
		let tripCount = plan.mTripCount.IntConstant;
		if (bestVF.mScalable || (tripCount == null))
			return false;
		let count = tripCount.mValue;
		let align = APInt(count.Width, bestVF.mCount * (uint64)bestUF);
		APInt quotient;
		APInt remainder;
		APInt.UDivRem(count, align, out quotient, out remainder);
		if (!remainder.IsZero)
			quotient = quotient + 1;
		// Wraps around for a trip count of zero, which stands for 2^n.
		let activeBits = (quotient * align - 1).ActiveBits;
		int width = 8;
		while (width < activeBits)
			width *= 2;
		let type = plan.Context.GetInt(width);
		bool isChanged = false;
		for (let phi in plan.VectorLoopRegion.EntryBasicBlock.Phis)
		{
			let wide = phi as VPWidenIntOrFpInductionRecipe;
			if ((wide == null) || !wide.IsCanonical || wide.HasMoreThanOneUniqueUser || (wide.ScalarType == type))
				continue;
			let user = wide.SingleUser;
			CmpPredicate predicate = default;
			VPValue a = null;
			VPValue b = null;
			VPValue limit = null;
			if ((user == null) || !user.MatchICmp(out predicate, out a, out b) || (a != wide) || !b.MatchInst(.Broadcast, out limit) ||
				(limit != plan.GetOrCreateBackedgeTakenCount()))
				continue;
			wide.StartValue = plan.GetConstantInt(type, 0);
			wide.StepValue = plan.GetConstantInt(type, 1);
			let narrow = new VPWidenCastRecipe(.Trunc, limit, type);
			plan.VectorPreheader.Append(narrow);
			user.SetOperand(1, narrow);
			isChanged = true;
		}
		return isChanged;
	}
}
