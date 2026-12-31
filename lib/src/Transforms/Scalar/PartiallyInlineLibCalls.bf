// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/PartiallyInlineLibCalls.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Tries to partially inline the fast path of well-known library functions, such as using square-root instructions for cases
/// where sqrt() does not need to set errno.
class PartiallyInlineLibCallsPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses) =>
		Run(func, analyses.Get<TargetLibraryInfo>(func), analyses.Get<TargetTransformInfo>(func)) ? PreservedAnalyses.None() : PreservedAnalyses.All();

	/// Returns the block to go on with, or null.
	static BasicBlock OptimizeSqrt(CallBase call, TargetTransformInfo target)
	{
		// There is no need to change the IR, since backend will emit sqrt
		// instruction if the call has already been marked read-only.
		if (call.OnlyReadsMemory())
			return null;

		// Do the following transformation:
		//
		// (before)
		// dst = sqrt(src)
		//
		// (after)
		// v0 = sqrt_noreadmem(src) # native sqrt instruction.
		// [if (v0 is a NaN) || if (src < 0)]
		//   v1 = sqrt(src)         # library call.
		// dst = phi(v0, v1)
		let head = call.mParent;
		let context = call.Context;
		let func = head.mFunc;
		let builder = scope FoldingBuilder(context);

		// Split CurrBB right after the call, create a 'then' block (that branches
		// back to split-off tail of CurrBB) into which we'll insert a libcall.
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(context.GetBool(true), call.mNext, false, null, let libCallBlock, let join);
		let headBranch = head.Terminator;
		// We want an 'else' block though, not a 'then' block.
		headBranch.SwapSuccessors();

		// Create phi that will merge results of either sqrt and replace all uses.
		join.SetName(scope $"{head.Name}.split");
		builder.SetInsertPoint(join, join.mFirst);
		let phi = builder.CreatePHI(call.mType, 2);
		call.ReplaceAllUsesWith(phi);

		// Finally, insert the libcall into 'else' block.
		libCallBlock.SetName("call.sqrt");
		let libCall = (CallBase)call.Clone();
		libCall.InsertBefore(libCallBlock.Terminator);

		// Add memory(none) attribute, so that the backend can use a native sqrt
		// instruction for this call.
		call.AddFnAttr(.Memory, 0);

		// Insert a FP compare instruction and use it as the CurrBB branch condition.
		builder.SetInsertPoint(headBranch);
		let compare = target.IsFCmpOrdCheaperThanFCmpZero(call.mType) ? builder.CreateFCmp(.ORD, call, call) :
			builder.CreateFCmp(.OGE, call.GetOperand(0), ConstantFP.Get(call.mType, 0.0));
		headBranch.SetOperand(0, compare);
		if (func.EntryCount != null)
		{
			// Presume the quick path - where we don't call the library call - is the
			// frequent one
			ProfData.Set(headBranch, scope uint64[]((1 << 20) - 1, 1));
		}

		// Add phi operands.
		phi.AddIncoming(call, head);
		phi.AddIncoming(libCall, libCallBlock);
		return join;
	}

	public static bool Run(IRFunction func, TargetLibraryInfo library, TargetTransformInfo target)
	{
		bool changed = false;
		BasicBlock next;
		for (var block = func.mFirst; block != null; block = next)
		{
			next = block.mNext;
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || (call.mOpcode != .Call))
					continue;
				let called = call.CalledFunction;
				if ((called == null) || call.IsNoBuiltin || call.IsStrictFP || call.IsMustTailCall)
					continue;
				// Skip if function either has local linkage or is not a known library
				// function.
				if (called.mLinkage.IsLocal)
					continue;
				if (!library.GetLibFunc(called, let which) || !library.Has(which))
					continue;
				if (((which != .Sqrt) && (which != .Sqrtf)) || !target.HaveFastSqrt(call.mType))
					continue;
				let join = OptimizeSqrt(call, target);
				if (join == null)
					continue;
				next = join;
				changed = true;
				break;
			}
		}
		return changed;
	}
}
