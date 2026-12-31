// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/Legalizer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Replaces the generic instructions that the target can't select by others that it can.
static class Legalizer
{
	/// Keeps the worklists updated.
	class WorkListManager : GISelChangeObserver
	{
		GISelWorkList mInsts;
		GISelWorkList mArtifacts;

		public this(GISelWorkList insts, GISelWorkList artifacts)
		{
			mInsts = insts;
			mArtifacts = artifacts;
		}

		public override void CreatedInstr(MachineInstr inst)
		{
			// Only legalize pre-isel generic instructions.
			// Legalization process could generate Target specific pseudo instructions with generic types. Don't record them.
			if (!inst.IsPreISelGenericOpcode)
				return;
			if (IsArtifact(inst))
				mArtifacts.Insert(inst);
			else
				mInsts.Insert(inst);
		}

		public override void ErasingInstr(MachineInstr inst)
		{
			mInsts.Remove(inst);
			mArtifacts.Remove(inst);
		}

		public override void ChangingInstr(MachineInstr inst)
		{
		}

		/// When insts change, we want to revisit them to legalize them again. We'll consider them the same as created.
		public override void ChangedInstr(MachineInstr inst) => CreatedInstr(inst);
	}

	static bool IsArtifact(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case TargetOpcode.G_TRUNC, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_SEXT, TargetOpcode.G_MERGE_VALUES, TargetOpcode.G_UNMERGE_VALUES,
			TargetOpcode.G_CONCAT_VECTORS, TargetOpcode.G_BUILD_VECTOR, TargetOpcode.G_EXTRACT, TargetOpcode.G_INSERT: return true;
		default: return false;
		}
	}

	/// Returns the instruction that it failed on, or null.
	static MachineInstr LegalizeFunction(MachineFunction mf, LegalizerInfo li, Span<GISelChangeObserver> auxObservers, MachineIRBuilder mirBuilder,
		GISelValueTracking type)
	{
		mirBuilder.SetMF(mf);
		let mri = mf.mRegInfo;
		// Populate worklists.
		let instList = scope GISelWorkList();
		let artifactList = scope GISelWorkList();
		let rpot = scope List<MachineBasicBlock>();
		GraphUtils.GetReversePostOrder(mf.FirstBlock, rpot);
		// Perform legalization bottom up so we can DCE as we legalize.
		// Traverse BB in RPOT and within each basic block, add insts top down,
		// so when we pop_back_val in the legalization process, we traverse bottom-up.
		for (let mbb in rpot)
		{
			if (mbb.IsEmpty)
				continue;
			for (let mi in mbb.Instructions)
			{
				// Only legalize pre-isel generic instructions: others don't have types
				// and are assumed to be legal.
				if (!mi.IsPreISelGenericOpcode)
					continue;
				if (IsArtifact(mi))
					artifactList.DeferredInsert(mi);
				else
					instList.DeferredInsert(mi);
			}
		}
		artifactList.Complete();
		instList.Complete();
		// This observer keeps the worklists updated.
		let workListObserver = scope WorkListManager(instList, artifactList);
		// We want both WorkListObserver as well as all the auxiliary observers (e.g.
		// CSEInfo) to observe all changes. Use the wrapper observer.
		let wrapperObserver = scope GISelObserverWrapper(workListObserver);
		for (let observer in auxObservers)
			wrapperObserver.AddObserver(observer);
		// This will keep all the observers notified about new insertions/deletions.
		let previous = mf.mObserver;
		mf.mObserver = wrapperObserver;
		defer { mf.mObserver = previous; }
		let helper = scope LegalizerHelper(mf, li, wrapperObserver, mirBuilder);
		let artCombiner = scope LegalizationArtifactCombiner(mirBuilder, mri, li, type);
		let retryList = scope List<MachineInstr>();
		repeat
		{
			while (!instList.IsEmpty)
			{
				let mi = instList.Pop();
				if (GISel.IsTriviallyDead(mi, mri))
				{
					GISel.SalvageDebugInfo(mri, mi);
					GISel.EraseInstr(mi, mri);
					continue;
				}
				// Do the legalization for this instruction.
				let res = helper.LegalizeInstrStep(mi);
				// Error out if we couldn't legalize this instruction. We may want to
				// fall back to DAG ISel instead in the future.
				if (res == LegalizeResult.UnableToLegalize)
				{
					// Move illegal artifacts to RetryList instead of aborting because
					// legalizing InstList may generate artifacts that allow
					// ArtifactCombiner to combine away them.
					if (IsArtifact(mi))
					{
						retryList.Add(mi);
						continue;
					}
					helper.mMIRBuilder.mObserver = null;
					return mi;
				}
			}
			// Try to combine the instructions in RetryList again if there
			// are new artifacts. If not, stop legalizing.
			if (!retryList.IsEmpty)
			{
				if (!artifactList.IsEmpty)
				{
					while (!retryList.IsEmpty)
						artifactList.Insert(retryList.PopBack());
				}
				else
				{
					helper.mMIRBuilder.mObserver = null;
					return retryList.Front;
				}
			}
			while (!artifactList.IsEmpty)
			{
				let mi = artifactList.Pop();
				if (GISel.IsTriviallyDead(mi, mri))
				{
					GISel.SalvageDebugInfo(mri, mi);
					GISel.EraseInstr(mi, mri);
					continue;
				}
				let deadInstructions = scope List<MachineInstr>();
				if (artCombiner.TryCombineInstruction(mi, deadInstructions, wrapperObserver))
				{
					GISel.EraseInstrs(deadInstructions, mri);
					continue;
				}
				else
					instList.Insert(mi);
			}
		}
		while (!instList.IsEmpty);
		return null;
	}

	/// -enable-cse-in-legalizer, or null.
	public static bool? sCSE;

	public static void Run(MachineFunction func)
	{
		func.SetProperty(.NoPHIs | .NoVRegs, false);
		defer func.SetProperty(.Legalized);
		// If the ISel pipeline failed, do not bother running that pass.
		if (func.Has(.FailedISel))
			return;
		let shares = sCSE ?? true;
		let builder = shares ? scope:: CSEMIRBuilder() : scope:: MachineIRBuilder();
		// It observes all changes, like the worklists.
		let observers = scope List<GISelChangeObserver>();
		if (shares)
		{
			builder.mCSEInfo = scope:: GISelCSEInfo(func, GISelCSEInfo.IsFullFor(func.TargetMachine.mOptLevel));
			observers.Add(builder.mCSEInfo);
		}
		let failed = LegalizeFunction(func, func.mSubtarget.LegalizerInfo, observers, builder, scope GISelValueTracking(func));
		if (failed != null)
			GISel.ReportFailure(func, "unable to legalize instruction", failed);
	}
}
