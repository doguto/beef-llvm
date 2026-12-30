// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/SimplifyCFGPass.cpp, and the options of the pass from llvm/lib/Passes/PassBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// simplifycfg: removes dead blocks, merges blocks, and turns control flow into simpler one or into selects.
class SimplifyCFGPass : FunctionPass
{
	SimplifyCFGOptions mOptions;

	public this(SimplifyCFGOptions options = .())
	{
		mOptions = options;
	}

	/// Sets one of the options as written in a pipeline. False if there is no such option.
	public static bool ParseOption(StringView text, ref SimplifyCFGOptions options)
	{
		const String cThreshold = "bonus-inst-threshold=";
		if (text.StartsWith(cThreshold))
		{
			if (!(int.Parse(text.Substring(cThreshold.Length)) case .Ok(let threshold)))
				return false;
			options.mBonusInstThreshold = threshold;
			return true;
		}
		let enable = !text.StartsWith("no-");
		switch (enable ? text : text.Substring(3))
		{
		case "speculate-blocks": options.mSpeculateBlocks = enable;
		case "simplify-cond-branch": options.mSimplifyCondBranch = enable;
		case "forward-switch-cond": options.mForwardSwitchCondToPhi = enable;
		case "switch-range-to-icmp": options.mConvertSwitchRangeToICmp = enable;
		case "switch-to-arithmetic": options.mConvertSwitchToArithmetic = enable;
		case "switch-to-lookup": options.mConvertSwitchToLookupTable = enable;
		case "keep-loops": options.mNeedCanonicalLoop = enable;
		case "hoist-common-insts": options.mHoistCommonInsts = enable;
		case "hoist-loads-stores-with-cond-faulting": options.mHoistLoadsStoresWithCondFaulting = enable;
		case "sink-common-insts": options.mSinkCommonInsts = enable;
		case "speculate-unpredictables": options.mSpeculateUnpredictables = enable;
		default: return false;
		}
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		var options = mOptions;
		for (let flag in analyses.mFlags)
			options.ApplyFlag(flag);
		bool changed = Local.RemoveUnreachableBlocks(func);
		changed |= MergeFunctionExits(func);
		changed |= SimplifyBlocks(func, analyses, options);
		if (!changed)
			return .All();
		// Loops may have become dead.
		if (Local.RemoveUnreachableBlocks(func))
		{
			while (SimplifyBlocks(func, analyses, options) | Local.RemoveUnreachableBlocks(func))
			{
			}
		}
		return .None();
	}

	/// Until nothing changes any more.
	bool SimplifyBlocks(IRFunction func, AnalysisManager analyses, SimplifyCFGOptions options)
	{
		let headers = scope LoopHeaders(func);
		let simplifier = scope SimplifyCFG(func, analyses, options, headers);
		bool changed = false;
		while (true)
		{
			bool changedNow = false;
			BasicBlock next;
			for (var block = func.mFirst; block != null; block = next)
			{
				next = block.mNext;
				changedNow |= simplifier.Run(block);
			}
			if (!changedNow)
				return changed;
			changed = true;
		}
	}

	/// Calls that have to stay in front of the return, which must not become a branch.
	static bool EndsWithTailCall(BasicBlock block)
	{
		let end = block.Terminator;
		if (end.mPrev == null)
			return false;
		let last = end.mPrev as CallBase;
		if ((last != null) && (last.IntrinsicBase == "llvm.experimental.deoptimize"))
			return true;
		if (end.mOpcode != .Ret)
			return false;
		var call = end.mPrev;
		if (end.NumOperands > 0)
		{
			if (end.GetOperand(0) != call)
				return false;
			if (call.mOpcode == .BitCast)
				call = call.mPrev;
		}
		return (call != null) && (call.mOpcode == .Call) && ((CallBase)call).IsMustTailCall;
	}

	/// Lets all returns share one, and all resumes.
	static bool MergeFunctionExits(IRFunction func)
	{
		let returns = scope List<BasicBlock>(), resumes = scope List<BasicBlock>();
		// In the order of their first block.
		bool returnsFirst = true;
		for (let block in func.Blocks)
		{
			let end = block.Terminator;
			if (((end.mOpcode != .Ret) && (end.mOpcode != .Resume)) || EndsWithTailCall(block))
				continue;
			if ((end.NumOperands > 0) && (end.GetOperand(0).mType.mKind == .Token))
				continue;
			if (returns.IsEmpty && resumes.IsEmpty)
				returnsFirst = end.mOpcode == .Ret;
			((end.mOpcode == .Ret) ? returns : resumes).Add(block);
		}
		let first = returnsFirst ? returns : resumes, second = returnsFirst ? resumes : returns;
		return MergeExits(func, first) | MergeExits(func, second);
	}

	static bool MergeExits(IRFunction func, List<BasicBlock> blocks)
	{
		if (blocks.Count < 2)
			return false;
		let context = func.mFirst.Context;
		let first = blocks[0].Terminator;
		let common = new BasicBlock(context);
		func.Insert(common, blocks[0]);
		func.mSymbols.SetName(common, (first.mOpcode == .Ret) ? "common.ret" : "common.resume");
		let end = first.Clone();
		common.Insert(end);
		PHINode phi = null;
		if (end.NumOperands > 0)
		{
			phi = new PHINode(end.GetOperand(0).mType);
			phi.InsertBefore(end);
			func.mSymbols.SetName(phi, scope $"{common.Name}.op");
			end.SetOperand(0, phi);
		}
		MDNode location = null;
		for (let block in blocks)
		{
			let old = block.Terminator;
			phi?.AddIncoming(old.GetOperand(0), block);
			location = (location == null) ? old.DebugLoc : DebugInfo.GetMergedLocation(location, old.DebugLoc);
			let jump = new Instruction(.Br, context.VoidType, common);
			let jumpLocation = old.DebugLoc;
			block.Insert(jump);
			jump.DebugLoc = jumpLocation;
			old.EraseFromParent();
		}
		end.DebugLoc = location;
		return true;
	}
}
