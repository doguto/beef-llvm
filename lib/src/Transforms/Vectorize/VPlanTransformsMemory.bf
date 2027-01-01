// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanTransforms.cpp: memory accesses
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

extension VPlanTransforms
{
	/// Strides that are checked to be a constant before the loop are that constant inside.
	public static void ReplaceSymbolicStrides(VPlan plan, PredicatedScalarEvolution evolution, Dictionary<Value, SCEV> strides)
	{
		let preheader = plan.VectorPreheader;
		delegate bool(VPRecipe user, int index) isVersioned = scope (user, index) => (user.Region != null) || (user.mParent == preheader);
		let rewrites = scope Dictionary<Value, SCEV>();
		for (let stride in strides.Values)
		{
			let value = ((SCEVUnknown)stride).mValue;
			let constant = evolution.GetSCEV(value) as SCEVConstant;
			if (constant == null)
				continue;
			let number = constant.mValue.mValue;
			let known = plan.GetOrAddLiveIn(constant.mValue);
			plan.GetLiveIn(value)?.ReplaceUsesWithIf(known, isVersioned);
			// The loop may use an extension of it instead.
			for (let user in value.Users)
			{
				let extend = user as Instruction;
				if ((extend == null) || ((extend.mOpcode != .SExt) && (extend.mOpcode != .ZExt)))
					continue;
				let liveIn = plan.GetLiveIn(extend);
				if (liveIn == null)
					continue;
				let width = extend.mType.ScalarSizeInBits;
				let wide = (extend.mOpcode == .SExt) ? number.SExt(width) : number.ZExt(width);
				liveIn.ReplaceUsesWithIf(plan.GetOrAddLiveIn(plan.Context.GetInt(extend.mType, wide)), isVersioned);
			}
			rewrites[value] = constant;
		}
		for (let recipe in plan.mEntry.Recipes)
		{
			let expand = recipe as VPExpandSCEVRecipe;
			if (expand == null)
				continue;
			let newExpr = SCEVParameterRewriter.Rewrite(expand.mExpr, evolution.mSE, rewrites);
			if (newExpr == expand.mExpr)
				continue;
			let newValue = VPUtils.GetOrCreateForSCEV(plan, newExpr);
			expand.ReplaceAllUsesWith(newValue);
			if (plan.mTripCount == expand)
				plan.mTripCount = newValue;
		}
	}

	/// Addresses of accesses that were conditional are computed for all lanes now, and must not be poison because of a lane that is not accessed.
	public static void DropPoisonGeneratingRecipes(VPlan plan, delegate bool(BasicBlock block) needsPredication)
	{
		let visited = scope HashSet<VPRecipe>();
		void Collect(VPRecipe root)
		{
			let worklist = scope List<VPRecipe>() { root };
			while (!worklist.IsEmpty)
			{
				var current = worklist.PopBack();
				if (!visited.Add(current))
					continue;
				// Addresses that are loaded belong to gathers and scatters, which have masks.
				if ((current is VPWidenMemoryRecipe) || (current is VPInterleaveRecipe) || (current is VPScalarIVStepsRecipe) || (current is VPHeaderPHIRecipe))
					continue;
				if (current.HasIRFlags)
				{
					VPValue a = null;
					VPValue b = null;
					// Analyses may have seen an addition in a disjoint or. All users that matter look only at lanes where it is one.
					if (current.MatchOp(.Or, out a, out b) && current.mFlags.IsDisjoint)
					{
						let add = scope VPBuilder(current).CreateOverflowingOp(.Add, a, b, false, false, current.mLocation);
						if (current.mUnderlying != null)
							add.SetUnderlying(current.mUnderlying);
						current.ReplaceAllUsesWith(add);
						current.EraseFromParent();
						current = add;
					}
					else
						current.mFlags.DropPoisonGeneratingFlags();
				}
				for (let op in current.Operands)
				{
					if (let recipe = op.DefiningRecipe)
						worklist.Add(recipe);
				}
			}
		}
		for (let block in plan.mEntry.DepthFirstDeep<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				if (let memory = recipe as VPWidenMemoryRecipe)
				{
					let address = memory.Address.DefiningRecipe;
					if ((address != null) && memory.mIsConsecutive && needsPredication(memory.mIngredient.mParent))
						Collect(address);
				}
				else if (let interleave = recipe as VPInterleaveRecipe)
				{
					let address = interleave.Address.DefiningRecipe;
					if (address == null)
						continue;
					bool isPredicated = false;
					let group = interleave.mGroup;
					// As upstream, the last members of a group with gaps are not looked at.
					for (int i < group.NumMembers)
					{
						if (let member = group.GetMember(i))
							isPredicated |= needsPredication(member.mParent);
					}
					if (isPredicated)
						Collect(address);
				}
			}
		}
	}

	/// Replaces the accesses of each group by one recipe.
	public static void CreateInterleaveGroups(VPlan plan, List<InterleaveGroup> groups, VPRecipeBuilder recipes, bool isScalarEpilogueAllowed)
	{
		if (groups.IsEmpty)
			return;
		let tree = scope VPDominatorTree(plan);
		let layout = plan.mScalarHeader.mBlock.DataLayout;
		for (let group in groups)
		{
			let start = (VPWidenMemoryRecipe)recipes.GetRecipe(group.GetMember(0));
			VPIRMetadata metadata = default;
			defer { delete metadata.mItems; }
			metadata.AddFrom(start.mMetadata);
			let stored = scope List<VPValue>();
			for (int i < group.mFactor)
			{
				let member = group.GetMember(i);
				if (member == null)
					continue;
				let recipe = (VPWidenMemoryRecipe)recipes.GetRecipe(member);
				if (let store = recipe as VPWidenStoreRecipe)
					stored.Add(store.StoredValue);
				if (i > 0)
					metadata.Intersect(recipe.mMetadata);
			}
			bool needsMaskForGaps = (group.RequiresScalarEpilogue && !isScalarEpilogueAllowed) || (!stored.IsEmpty && !group.IsFull);

			let insertInst = (MemoryInst)group.mInsertPos;
			let insertPos = (VPWidenMemoryRecipe)recipes.GetRecipe(insertInst);
			GEPNoWrapFlags flags = .();
			if (let gep = insertInst.Pointer.StripPointerCasts() as GetElementPtrInst)
				flags = GEPNoWrapFlags(gep.mFlags).WithoutNoUnsignedWrap();

			var address = start.Address;
			let accessType = insertInst.AccessType;
			if ((address.DefiningRecipe != null) && !tree.ProperlyDominates(address.DefiningRecipe, insertPos))
			{
				// Goes back from the address at the insert position.
				let offset = (int64)layout.AllocSize(accessType) * group.GetIndex(insertInst);
				address = scope VPBuilder(insertPos).CreateNoWrapPtrAdd(insertPos.Address, plan.GetConstantInt(32, (uint32)(int32)(-offset)), flags);
			}
			// From the first lane to the last one, which comes first in memory
			if (group.mIsReverse)
			{
				let reverse = new VPVectorEndPointerRecipe(address, plan.mVF, accessType, -group.mFactor, flags, insertPos.mLocation);
				reverse.InsertBefore(insertPos);
				address = reverse;
			}
			let interleave = new VPInterleaveRecipe(group, address, stored, insertPos.Mask, needsMaskForGaps, metadata, insertPos.mLocation);
			interleave.InsertBefore(insertPos);
			int index = 0;
			for (int i < group.mFactor)
			{
				let member = group.GetMember(i);
				if (member == null)
					continue;
				let recipe = recipes.GetRecipe(member);
				if (!member.mType.IsVoid)
					recipe.ReplaceAllUsesWith(interleave.GetDefinedValue(index++));
				recipe.EraseFromParent();
			}
		}
	}

	/// Loads from one address that are known not to alias the stores of the loop go to the preheader.
	static void HoistInvariantLoads(VPlan plan)
	{
		let loads = scope List<(VPRecipe recipe, MemoryLocation location)>();
		let stores = scope List<MemoryLocation>();
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				MemoryLocation location;
				if (let replicate = recipe as VPReplicateRecipe)
				{
					if (replicate.mIsPredicated || !replicate.mIsSingleScalar || (replicate.mOpcode != .Load))
						continue;
					if (replicate.GetOperand(0).IsDefinedOutsideLoopRegions)
					{
						VPUtils.GetMemoryLocation(recipe, out location);
						if (location.mTags.mScope == null)
							continue;
						loads.Add((recipe, location));
					}
				}
				if (recipe.MayWriteMemory)
				{
					if (!VPUtils.GetMemoryLocation(recipe, out location) || (location.mTags.mScope == null) || (location.mTags.mNoAlias == null))
						return;
					stores.Add(location);
				}
			}
		}
		let preheader = plan.VectorPreheader;
		for (let load in loads)
		{
			bool mayAlias = false;
			for (let store in stores)
				mayAlias |= ScopedNoAliasAA.MayAliasInScopes(load.location.mTags.mScope, store.mTags.mNoAlias);
			if (!mayAlias)
				load.recipe.MoveBefore(preheader, preheader.FirstNonPhi);
		}
	}

	/// Groups of predicated loads or stores with the same address, such that one of them is executed for sure
	static void CollectComplementaryMemOps(VPlan plan, PredicatedScalarEvolution evolution, Loop loop, bool isLoad, List<List<VPReplicateRecipe>> groups)
	{
		let types = scope VPTypeAnalysis(plan);
		let addresses = scope List<SCEV>();
		let byAddress = scope Dictionary<SCEV, List<VPReplicateRecipe>>();
		defer
		{
			for (let list in byAddress.Values)
				delete list;
		}
		for (let block in plan.VectorLoopRegion.mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			for (let recipe in block.Recipes)
			{
				let replicate = recipe as VPReplicateRecipe;
				if ((replicate == null) || (replicate.mOpcode != (isLoad ? .Load : .Store)) || !replicate.mIsPredicated)
					continue;
				let address = VPUtils.GetSCEV(replicate.GetOperand(isLoad ? 0 : 1), evolution, loop);
				if (address is SCEVCouldNotCompute)
					continue;
				if (byAddress.TryGetValue(address, let list))
					list.Add(replicate);
				else
				{
					byAddress[address] = new .() { replicate };
					addresses.Add(address);
				}
			}
		}
		IRType TypeOf(VPReplicateRecipe recipe) => types.Infer(isLoad ? recipe : recipe.GetOperand(0));
		for (let address in addresses)
		{
			let recipes = byAddress[address];
			for (int i < recipes.Count)
			{
				let first = recipes[i];
				if (first == null)
					continue;
				let group = new List<VPReplicateRecipe>() { first };
				bool isComplementary = false;
				for (int j = i + 1; j < recipes.Count; j++)
				{
					let other = recipes[j];
					if ((other == null) || (TypeOf(other) != TypeOf(first)))
						continue;
					VPValue inner = null;
					isComplementary |= first.Mask.MatchNot(out inner) && (inner == other.Mask);
					isComplementary |= other.Mask.MatchNot(out inner) && (inner == first.Mask);
					group.Add(other);
					recipes[j] = null;
				}
				if (isComplementary)
					groups.Add(group);
				else
					delete group;
			}
		}
	}

	static void SortByDominance(List<VPReplicateRecipe> group, VPDominatorTree tree)
	{
		let recipes = scope List<VPRecipe>();
		for (let recipe in group)
			recipes.Add(recipe);
		SortByDominance(recipes, tree);
		for (int i < group.Count)
			group[i] = (.)recipes[i];
	}

	static Instruction WithMinAlign(List<VPReplicateRecipe> group)
	{
		var result = (MemoryInst)group[0].UnderlyingInstr;
		for (let recipe in group)
		{
			let inst = (MemoryInst)recipe.UnderlyingInstr;
			if (inst.mAlign < result.mAlign)
				result = inst;
		}
		return result;
	}

	static void AddCommonMetadata(List<VPReplicateRecipe> group, ref VPIRMetadata metadata)
	{
		metadata.AddFrom(group[0].mMetadata);
		for (int i = 1; i < group.Count; i++)
			metadata.Intersect(group[i].mMetadata);
	}

	/// Loads that are executed on one path or the other do not need a condition.
	public static void HoistPredicatedLoads(VPlan plan, PredicatedScalarEvolution evolution, Loop loop)
	{
		let groups = scope List<List<VPReplicateRecipe>>();
		defer { ClearAndDeleteItems!(groups); }
		CollectComplementaryMemOps(plan, evolution, loop, true, groups);
		if (groups.IsEmpty)
			return;
		let tree = scope VPDominatorTree(plan);
		for (let group in groups)
		{
			SortByDominance(group, tree);
			let first = group[0];
			MemoryLocation location;
			if (!VPUtils.GetMemoryLocation(first, out location) || !CanHoistOrSinkWithNoAliasCheck(location, first.mParent, group.Back.mParent))
				continue;
			VPIRMetadata metadata = default;
			AddCommonMetadata(group, ref metadata);
			let load = new VPReplicateRecipe(WithMinAlign(group), .(scope VPValue[](first.GetOperand(0))), false, null, first.mFlags, metadata);
			delete metadata.mItems;
			load.InsertBefore(first);
			for (let recipe in group)
			{
				recipe.ReplaceAllUsesWith(load);
				recipe.EraseFromParent();
			}
		}
	}

	/// Stores that are executed on one path or the other become one store of a selected value.
	public static void SinkPredicatedStores(VPlan plan, PredicatedScalarEvolution evolution, Loop loop)
	{
		let groups = scope List<List<VPReplicateRecipe>>();
		defer { ClearAndDeleteItems!(groups); }
		CollectComplementaryMemOps(plan, evolution, loop, false, groups);
		if (groups.IsEmpty)
			return;
		let tree = scope VPDominatorTree(plan);
		let types = scope VPTypeAnalysis(plan);
		for (let group in groups)
		{
			SortByDominance(group, tree);
			MemoryLocation location;
			if (!VPUtils.GetMemoryLocation(group[0], out location) || (location.mTags.mScope == null))
				continue;
			let members = scope HashSet<VPRecipe>();
			for (let recipe in group)
				members.Add(recipe);
			let sinkInfo = scope VPSinkStoreInfo(members, group[0], evolution, loop, types);
			if (!CanHoistOrSinkWithNoAliasCheck(location, group[0].mParent, group.Back.mParent, sinkInfo))
				continue;

			let last = group.Back;
			VPIRMetadata metadata = default;
			AddCommonMetadata(group, ref metadata);
			var value = group[0].GetOperand(0);
			let builder = scope VPBuilder(last);
			for (int i = 1; i < group.Count; i++)
				value = builder.CreateSelect(group[i].Mask, group[i].GetOperand(0), value, group[i].mLocation);
			let store = new VPReplicateRecipe(WithMinAlign(group), .(scope VPValue[](value, last.GetOperand(1))), false, null, last.mFlags, metadata);
			delete metadata.mItems;
			store.InsertBefore(last);
			for (let recipe in group)
				recipe.EraseFromParent();
		}
	}

	static bool CanNarrowLoad(VPRecipe firstMember, int opIndex, VPValue op, int index)
	{
		let firstOp = firstMember.GetOperand(opIndex);
		if (firstOp.DefiningRecipe == null)
			return firstOp == op;
		if (let load = firstOp as VPWidenLoadRecipe)
			return (load.Mask == null) && (firstOp == op);
		if (let interleave = firstOp.DefiningRecipe as VPInterleaveRecipe)
			return interleave.mGroup.IsFull && (interleave.GetDefinedValue(index) == op);
		return false;
	}

	/// One iteration fills a vector register.
	static bool IsConsecutiveInterleaveGroup(VPInterleaveRecipe interleave, ElementCount count, VPTypeAnalysis types, uint64 registerWidth)
	{
		if ((interleave.Mask != null) || count.mScalable)
			return false;
		IRType type = null;
		if (interleave.StoredValues.Length == 0)
		{
			for (int i < interleave.NumDefinedValues)
			{
				let memberType = types.Infer(interleave.GetDefinedValue(i));
				if (i == 0)
					type = memberType;
				else if (memberType != type)
					return false;
			}
		}
		else
		{
			for (let value in interleave.StoredValues)
			{
				let memberType = types.Infer(value);
				if (type == null)
					type = memberType;
				else if (memberType != type)
					return false;
			}
		}
		let group = interleave.mGroup;
		return (group.mFactor == (int)count.mCount) && (group.NumMembers == (int)count.mCount) && ((uint64)type.ScalarSizeInBits * count.mCount == registerWidth);
	}

	static bool IsAlreadyNarrow(VPValue value) =>
		(value.mKind == .IRValue) || ((value.mKind == .Replicate) && ((VPReplicateRecipe)value).mIsSingleScalar);

	static VPValue NarrowInterleaveGroupOp(VPValue value, HashSet<VPValue> narrowed)
	{
		let recipe = value.DefiningRecipe;
		if ((recipe == null) || narrowed.Contains(value) || IsAlreadyNarrow(value))
			return value;
		if (recipe.mKind == .Widen)
		{
			for (int i < recipe.NumOperands)
				recipe.SetOperand(i, NarrowInterleaveGroupOp(recipe.GetOperand(i), narrowed));
			return value;
		}
		if (let group = recipe as VPInterleaveRecipe)
		{
			// The load of one original iteration
			let load = new VPWidenLoadRecipe((.)group.mGroup.mInsertPos, group.Address, group.Mask, true, false, .(), group.mLocation);
			load.InsertBefore(group);
			narrowed.Add(load);
			return load;
		}
		let load = (VPWidenLoadRecipe)recipe;
		var pointer = load.Address;
		if (let vectorPointer = pointer as VPVectorPointerRecipe)
			pointer = vectorPointer.GetOperand(0);
		let scalar = new VPReplicateRecipe(load.mIngredient, .(scope VPValue[](pointer)), true, null, .(), load.mMetadata);
		scalar.InsertBefore(load);
		narrowed.Add(scalar);
		return scalar;
	}

	/// If all groups are as wide as a register and each lane is computed alike, the vector loop handles one iteration per part without shuffles.
	public static void NarrowInterleaveGroups(VPlan plan, ElementCount count, uint64 registerWidth)
	{
		let region = plan.VectorLoopRegion;
		if ((region == null) || !region.mEntry.mSuccs.IsEmpty)
			return;
		let types = scope VPTypeAnalysis(plan);
		let storeGroups = scope List<VPInterleaveRecipe>();
		for (let recipe in region.EntryBasicBlock.Recipes)
		{
			if (recipe.mKind == .CanonicalIVPHI)
				continue;
			if (((recipe.mKind == .DerivedIV) || (recipe.mKind == .ScalarIVSteps)) && VPUtils.OnlyFirstLaneUsed(recipe))
				continue;
			if (recipe.IsPhi)
				return;
			let interleave = recipe as VPInterleaveRecipe;
			if (recipe.MayWriteMemory && (interleave == null))
				return;
			// Uses the number of lanes on its own.
			if ((recipe.mKind == .VectorPointer) && (plan.UF > 1))
				return;
			if (interleave == null)
				continue;
			if (!IsConsecutiveInterleaveGroup(interleave, count, types, registerWidth))
				return;
			let stored = interleave.StoredValues;
			if (stored.Length == 0)
				continue;

			bool areSame = IsAlreadyNarrow(stored[0]);
			for (let value in stored)
				areSame &= value == stored[0];
			if (areSame)
			{
				storeGroups.Add(interleave);
				continue;
			}
			bool isCopy = true;
			for (int i < stored.Length)
			{
				let load = stored[i].DefiningRecipe as VPInterleaveRecipe;
				isCopy &= (load != null) && load.mGroup.IsFull && (load.GetDefinedValue(i) == stored[i]);
			}
			if (isCopy)
			{
				storeGroups.Add(interleave);
				continue;
			}
			let first = stored[0] as VPWidenRecipe;
			if (first == null)
				return;
			for (int i < stored.Length)
			{
				let member = stored[i] as VPWidenRecipe;
				if ((member == null) || (member.mOpcode != first.mOpcode) || (member.NumOperands > 2))
					return;
				for (int j < member.NumOperands)
				{
					if (!CanNarrowLoad(first, j, member.GetOperand(j), i))
						return;
				}
			}
			storeGroups.Add(interleave);
		}
		if (storeGroups.IsEmpty)
			return;

		let narrowed = scope HashSet<VPValue>();
		for (let group in storeGroups)
		{
			let value = NarrowInterleaveGroupOp(group.StoredValues[0], narrowed);
			let store = new VPWidenStoreRecipe((.)group.mGroup.mInsertPos, group.Address, value, null, true, false, .(), group.mLocation);
			store.InsertBefore(group);
			group.EraseFromParent();
		}
		// Each part handles one iteration now.
		let type = region.CanonicalIVType;
		region.CanonicalIV.BackedgeRecipe.SetOperand(1, plan.GetConstantInt(type, (uint64)plan.UF));
		plan.mVF.ReplaceAllUsesWith(plan.GetConstantInt(type, 1));
		RemoveDeadRecipes(plan);
	}
}
