// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/MoveAutoInit.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// move-auto-init: moves initialisations that the frontend added closer to where the variables are used.
class MoveAutoInitPass : FunctionPass
{
	static bool HasAutoInitMetadata(Instruction inst)
	{
		let node = inst.GetMetadata((.)MDKind.Annotation);
		if (node == null)
			return false;
		for (let operand in node.mOperands)
		{
			if ((let string = operand as MDString) && (string.mString == "auto-init"))
				return true;
		}
		return false;
	}

	static bool WritesToAlloca(Instruction inst, out MemoryLocation location)
	{
		location = default;
		if (InstCast.IsMemIntrinsic(inst))
			location = MemoryLocation.GetForDest((CallBase)inst);
		else if (inst.mOpcode == .Store)
			location = MemoryLocation.Get(inst);
		else
			return false;
		return ValueTracking.GetUnderlyingObject(location.mPtr) is AllocaInst;
	}

	/// The closest block that dominates all uses of the location, or null.
	static BasicBlock GetUsersDominator(MemoryLocation location, Instruction inst, DominatorTree tree, MemorySSA memory, int threshold)
	{
		BasicBlock dominator = null;
		let query = scope AAQuery(memory.mAA);
		let seen = scope HashSet<MemoryAccess>();
		let work = scope List<MemoryAccess>();
		void AddUsers(MemoryAccess access)
		{
			for (let use in access.Uses)
				work.Add((MemoryAccess)use.mUser);
		}
		AddUsers(memory.GetAccess(inst));
		while (!work.IsEmpty)
		{
			let access = work.PopBack();
			if (!seen.Add(access))
				continue;
			if (seen.Count > threshold)
				return null;
			if (let use = access as MemoryUseOrDef)
			{
				let user = use.mInst;
				if ((query.GetModRefInfo(user, location) != .NoModRef) && !user.IsLifetimeStartOrEnd && (user != inst))
				{
					dominator = (dominator != null) ? tree.FindNearestCommonDominator(dominator, user.mParent) : user.mParent;
					continue;
				}
			}
			AddUsers(access);
		}
		return dominator;
	}

	static BasicBlock FindPlace(BasicBlock users, BasicBlock entry, DominatorTree tree)
	{
		var place = users;
		// The initialisation must not become part of a loop.
		let after = scope HashSet<BasicBlock>();
		let work = scope List<BasicBlock>();
		place.GetSuccessors(work);
		bool hasCycle = false;
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			hasCycle |= block == place;
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (after.Add(successor))
					work.Add(successor);
			}
		}
		if (hasCycle)
		{
			var head = place;
			while (head.UniquePredecessor != null)
				head = head.UniquePredecessor;
			if (head == entry)
				return null;
			BasicBlock common = null;
			for (let pred in head.GetPredecessors(.. scope .()))
			{
				if (!after.Contains(pred) && tree.IsReachable(pred))
					common = (common != null) ? tree.FindNearestCommonDominator(common, pred) : pred;
			}
			if ((common == null) || (common == entry))
				return null;
			place = common;
		}
		while (place.FirstNonPhi is CatchSwitchInst)
		{
			for (let pred in place.GetPredecessors(.. scope .()))
			{
				if (tree.IsReachable(pred))
					place = tree.FindNearestCommonDominator(place, pred);
			}
		}
		return (place != entry) ? place : null;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let tree = analyses.Get<DominatorTree>(func);
		let memory = analyses.Get<MemorySSA>(func);
		let threshold = analyses.GetOption("move-auto-init-threshold", 128);
		let jobs = scope List<(Instruction mInst, BasicBlock mPlace)>();
		for (let inst in func.mFirst.Instructions)
		{
			if (!HasAutoInitMetadata(inst) || inst.IsVolatile || (InstCast.IsMemIntrinsic(inst) && ((CallBase)inst).IsVolatileIntrinsic))
				continue;
			if (!WritesToAlloca(inst, let location))
				continue;
			let users = GetUsersDominator(location, inst, tree, memory, threshold);
			if ((users == null) || (users == func.mFirst))
				continue;
			let place = FindPlace(users, func.mFirst, tree);
			if (place != null)
				jobs.Add((inst, place));
		}
		if (jobs.IsEmpty)
			return .All();
		let updater = scope MemorySSAUpdater(memory);
		for (int i = jobs.Count - 1; i >= 0; i--)
		{
			let (inst, place) = jobs[i];
			let point = place.FirstInsertionPt;
			inst.MoveTo(place, point.mInst, false, point.mAtHead);
			updater.MoveToPlace(memory.GetAccess(inst), place, .Beginning);
		}
		return .CFG()..Preserve<DominatorTree>()..Preserve<MemorySSA>();
	}
}
