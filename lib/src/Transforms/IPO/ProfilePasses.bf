// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/CGProfile.cpp and of MemProfRemoveInfo in
// llvm/lib/Transforms/IPO/MemProfContextDisambiguation.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Transforms.Instrumentation;

namespace BeefLLVM.Transforms.IPO;

/// memprof-remove-attributes: removes what a profile of allocations left on calls.
class MemProfRemoveInfoPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		for (let func in module.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if (call == null)
						continue;
					if (call.HasFnAttr("memprof"))
					{
						call.RemoveFnAttr((StringView)"memprof");
						changed = true;
					}
					if (call.GetMetadata((.)MDKind.CallSite) == null)
						continue;
					call.SetMetadata((.)MDKind.MemProf, null);
					call.SetMetadata((.)MDKind.CallSite, null);
					changed = true;
				}
			}
		}
		return changed ? .None() : .All();
	}
}

/// cg-profile: writes how often functions call each other into a module flag for the linker.
class CGProfilePass : ModulePass
{
	class Edge
	{
		public IRFunction mCaller, mCallee;
		public uint64 mCount;
	}

	/// Names of functions may have suffixes that were added for the link.
	bool mIsInLTO;

	public this(bool isInLTO = false)
	{
		mIsInLTO = isInLTO;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let edges = scope List<Edge>();
		defer { ClearAndDeleteItems!(edges); }
		PGOFunctionHashes functions = null;
		defer { delete functions; }
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration || (func.EntryCount == null))
				continue;
			let frequencies = analyses.Get<BlockFrequencyInfo>(func);
			let target = analyses.Get<TargetTransformInfo>(func);
			let known = scope Dictionary<IRFunction, Edge>();
			void Count(IRFunction callee, uint64 count)
			{
				if ((count == 0) || (callee == null) || !target.IsLoweredToCall(callee) || (callee.mDLLStorage == .Import))
					return;
				if (known.TryAdd(callee, ?, let edge))
					edges.Add(*edge = new .() { mCaller = func, mCallee = callee });
				let sum = (*edge).mCount &+ count;
				(*edge).mCount = (sum < count) ? uint64.MaxValue : sum;
			}
			for (let block in func.Blocks)
			{
				let count = frequencies.GetProfileCount(block);
				if (count == null)
					continue;
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if (call == null)
						continue;
					if (call.IsIndirectCall)
					{
						uint64 total = 0;
						let targets = ValueProfile.Get(call, .IndirectCallTarget, 8, ref total, .. scope .());
						if (!targets.IsEmpty && (functions == null))
							functions = new .(module, analyses, mIsInLTO);
						for (let entry in targets)
							Count(functions[entry.mValue], entry.mCount);
						continue;
					}
					Count(call.CalledFunction, count.Value);
				}
			}
		}
		if (edges.IsEmpty)
			return .All();
		let context = module.mContext;
		let profile = context.CreateNode();
		profile.mDistinct = true;
		for (let edge in edges)
		{
			profile.mOperands.Add(context.GetTuple(context.GetValueMetadata(edge.mCaller), context.GetValueMetadata(edge.mCallee),
				context.GetValueMetadata(context.GetInt(context.GetInt(64), edge.mCount))));
		}
		let flags = module.GetOrAddNamedMetadata("llvm.module.flags");
		// 5: lists of several modules are joined.
		flags.mOperands.Add(context.GetTuple(context.GetValueMetadata(context.GetInt(context.GetInt(32), 5)), context.GetMDString("CG Profile"), profile));
		return .All();
	}
}
