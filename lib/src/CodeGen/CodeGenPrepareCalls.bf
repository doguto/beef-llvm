// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for calls and returns in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// If counting leading or trailing zeros is an expensive operation and a zero
	/// input is defined, add a check for zero to avoid calling the intrinsic.
	/// We want to transform:
	///     %z = call i64 @llvm.cttz.i64(i64 %A, i1 false)
	/// into:
	///   entry:
	///     %cmpz = icmp eq i64 %A, 0
	///     br i1 %cmpz, label %cond.end, label %cond.false
	///   cond.false:
	///     %z = call i64 @llvm.cttz.i64(i64 %A, i1 true)
	///     br label %cond.end
	///   cond.end:
	///     %ctz = phi i64 [ 64, %entry ], [ %z, %cond.false ]
	/// If the transform is performed, return true and set ModifiedDT to true.
	bool DespeculateCountZeros(CallBase countZeros, ref ModifyDT modifiedDT)
	{
		// If a zero input is undefined, it doesn't make sense to despeculate that.
		if (Match(countZeros.GetOperand(1), m_One()))
			return false;
		// If it's cheap to speculate, there's nothing to do.
		let ty = countZeros.mType;
		let intrinsicID = countZeros.IntrinsicID;
		if (((intrinsicID == IntrinsicID.Cttz) && mTLI.IsCheapToSpeculateCttz(ty)) || ((intrinsicID == IntrinsicID.Ctlz) && mTLI.IsCheapToSpeculateCtlz(ty)))
			return false;
		// Only handle scalar cases. Anything else requires too much work.
		let sizeInBits = ty.ScalarSizeInBits;
		if (ty.IsVector)
			return false;
		// Bail if the value is never zero.
		var op = countZeros.GetOperand(0);
		if (ValueTracking.IsKnownNonZero(op, SimplifyQuery(mDL)))
			return false;
		// The intrinsic will be sunk behind a compare against zero and branch.
		let startBlock = countZeros.mParent;
		let callBlock = BasicBlockUtils.SplitBasicBlock(countZeros, "cond.false");
		if (mIsHugeFunc)
			mFreshBBs.Add(callBlock);
		// Create another block after the count zero intrinsic. A PHI will be added
		// in this block to select the result of the intrinsic or the bit-width
		// constant if the input to the intrinsic is zero.
		let splitPt = countZeros.mNext;
		let endBlock = BasicBlockUtils.SplitBasicBlock(splitPt, "cond.end", true);
		if (mIsHugeFunc)
			mFreshBBs.Add(endBlock);
		// Update the LoopInfo. The new blocks are in the same loop as the start
		// block.
		let l = mLI.GetLoop(startBlock);
		if (l != null)
		{
			mLI.AddBlock(callBlock, l);
			mLI.AddBlock(endBlock, l);
		}
		// Set up a builder to create a compare, conditional branch, and PHI.
		let builder = scope FoldingBuilder(countZeros.Context);
		builder.SetInsertPoint(startBlock.Terminator);
		builder.mLocation = countZeros.DebugLoc;
		// Replace the unconditional branch that was created by the first split with
		// a compare against zero and a conditional branch.
		let zero = Constant.NullValue(ty);
		// Avoid introducing branch on poison. This also replaces the ctz operand.
		if (!ValueTracking.IsGuaranteedNotToBeUndefOrPoison(op))
			op = builder.CreateFreeze(op, scope $"{op.Name}.fr");
		countZeros.SetOperand(0, op);
		let cmp = builder.Compare(.IEQ, op, zero, "cmpz");
		builder.CondBr(cmp, endBlock, callBlock);
		startBlock.Terminator.EraseFromParent();
		// Create a PHI in the end block to select either the output of the intrinsic
		// or the bit width of the operand.
		builder.SetInsertPoint(endBlock, endBlock.mFirst, true);
		let pn = builder.Phi(ty, "ctz");
		ReplaceAllUses(countZeros, pn);
		let bitWidth = ConstantInt.Get(ty, (uint64)sizeInBits);
		pn.AddIncoming(bitWidth, startBlock);
		pn.AddIncoming(countZeros, callBlock);
		// We are explicitly handling the zero case, so we can set the intrinsic's
		// undefined zero argument to 'true'. This will also prevent reprocessing the
		// intrinsic; we only despeculate when a zero input is defined.
		countZeros.SetOperand(1, countZeros.Context.GetBool(true));
		modifiedDT = .ModifyBBDT;
		return true;
	}

	bool OptimizeCallInst(CallBase ci, ref ModifyDT modifiedDT)
	{
		let bb = ci.mParent;
		// Sink address computing for memory operands into the block.
		if ((ci.Callee is InlineAsm) && OptimizeInlineAsmInst(ci))
			return true;
		// Align the pointer arguments to this call if the target thinks it's a good
		// idea
		if (mTLI.ShouldAlignPointerArgs(ci, ?, ?))
			CodeGenError.Fatal("alignment of the arguments of calls");
		// If this is a memcpy (or similar) then we may be able to improve the
		// alignment.
		if (AsMemIntrinsic(ci) != null)
		{
			let destAlign = Local.GetKnownAlignment(ci.GetOperand(0), mDL);
			if ((ci.DestAlign == 0) || (destAlign > ci.DestAlign))
				ci.SetParamAlign(0, destAlign);
			if (AsMemTransferInst(ci) != null)
			{
				let srcAlign = Local.GetKnownAlignment(ci.GetOperand(1), mDL);
				if ((ci.SourceAlign == 0) || (srcAlign > ci.SourceAlign))
					ci.SetParamAlign(1, srcAlign);
			}
		}
		// If we have a cold call site, try to sink addressing computation into the
		// cold block.  This interacts with our handling for loads and stores to
		// ensure that we can fold all uses of a potential addressing computation
		// into their uses.  TODO: generalize this to work over profiling data
		if (ci.HasFnAttr(.Cold) && !mPSI.ShouldOptimizeForSize(bb, mBFI))
		{
			for (let arg in ci.Args)
			{
				if (!arg.mType.IsPointer)
					continue;
				let asValue = arg.mType.AddressSpace;
				if (OptimizeMemoryInst(ci, arg, arg.mType, asValue))
					return true;
			}
		}
		let ii = AsIntrinsicInst(ci);
		if (ii != null)
		{
			switch (ii.IntrinsicID)
			{
			case .Assume:
				CodeGenError.Fatal("llvm.assume should have been removed already");
			case .AllowRuntimeCheck, .AllowUbsanCheck, .ExperimentalWidenableCondition:
				// Give up on future widening opportunities so that we can fold away dead
				// paths and merge blocks before going into block-local instruction
				// selection.
				if (!ii.HasUses)
				{
					ii.EraseFromParent();
					return true;
				}
				let retVal = ii.Context.GetBool(true);
				ResetIteratorIfInvalidatedWhileCalling(bb, scope () =>
				{
					InstructionSimplify.ReplaceAndRecursivelySimplify(ci, retVal, mTLInfo);
				});
				return true;
			case .Objectsize:
				CodeGenError.Fatal("llvm.objectsize.* should have been lowered already");
			case .IsConstant:
				CodeGenError.Fatal("llvm.is.constant.* should have been lowered already");
			case .LaunderInvariantGroup, .StripInvariantGroup:
				let argVal = ii.GetOperand(0);
				ReplaceAllUses(ii, argVal);
				ii.EraseFromParent();
				return true;
			case .Cttz, .Ctlz:
				return DespeculateCountZeros(ii, ref modifiedDT);
			case .Fshl, .Fshr:
				return OptimizeFunnelShift(ii);
			case .MaskedGather:
				return OptimizeGatherScatterInst(ii, ii.GetOperand(0));
			case .MaskedScatter:
				return OptimizeGatherScatterInst(ii, ii.GetOperand(1));
			case .MaskedLoad:
				{
					let type = ii.mType;
					if (type.IsVector && (type.NumElements == 1))
					{
						let ptrVal = ii.GetOperand(0);
						let asValue = ptrVal.mType.AddressSpace;
						if (OptimizeMemoryInst(ii, ptrVal, type.ElementType, asValue))
							return true;
					}
				}
				return false;
			case .MaskedStore:
				{
					let type = ii.GetOperand(0).mType;
					if (type.IsVector && (type.NumElements == 1))
					{
						let ptrVal = ii.GetOperand(1);
						let asValue = ptrVal.mType.AddressSpace;
						if (OptimizeMemoryInst(ii, ptrVal, type.ElementType, asValue))
							return true;
					}
				}
				return false;
			case .UmulWithOverflow, .SmulWithOverflow:
				if (mTLI.ShouldOptimizeMulOverflowWithZeroHighBits(ii.Context, mTLI.GetValueType(mDL, ii.mType.mContained[0])))
					CodeGenError.Fatal("multiplications with overflow from halves");
				return false;
			default:
			}
			let ptrOps = scope List<Value>();
			if (mTLI.GetAddrModeArguments(ii, ptrOps, let accessTy))
			{
				while (!ptrOps.IsEmpty)
				{
					let ptrVal = ptrOps.PopBack();
					let asValue = ptrVal.mType.AddressSpace;
					if (OptimizeMemoryInst(ii, ptrVal, accessTy, asValue))
						return true;
				}
			}
		}
		// From here on out we're working with named functions.
		let callee = ci.CalledFunction;
		if (callee == null)
			return false;
		// Lower all default uses of _chk calls.  This is very similar
		// to what InstCombineCalls does, but here we are only lowering calls
		// to fortified library functions (e.g. __memcpy_chk) that have the default
		// "don't know" as the objectsize.  Anything else should be left alone.
		let simplifier = scope FortifiedLibCallSimplifier(mTLInfo, true);
		let builder = scope FoldingBuilder(ci);
		let v = simplifier.OptimizeCall(ci, builder);
		if (v != null)
		{
			ReplaceAllUses(ci, v);
			ci.EraseFromParent();
			return true;
		}
		// SCCP may have propagated, among other things, C++ static variables across
		// calls. If this happens to be the case, we may want to undo it in order to
		// avoid redundant pointer computation of the constant, as the function method
		// returning the constant needs to be executed anyways.
		GlobalVariable GetUniformReturnValue(IRFunction f)
		{
			if (!f.ReturnType.IsPointer)
				return null;
			GlobalVariable uniformValue = null;
			for (let bb in f.Blocks)
			{
				let ri = AsReturnInst(bb.Terminator);
				if (ri != null)
				{
					if (let v = ((ri.NumOperands == 0) ? null : ri.GetOperand(0)) as GlobalVariable)
					{
						if (uniformValue == null)
							uniformValue = v;
						else if (v != uniformValue)
							return null;
					}
					else
						return null;
				}
			}
			return uniformValue;
		}
		if (callee.HasExactDefinition)
		{
			let rv = GetUniformReturnValue(callee);
			if (rv != null)
			{
				var madeChange = false;
				let uses = scope List<Use*>();
				for (let u in rv.Uses)
					uses.Add(u);
				for (let u in uses)
				{
					let i = u.mUser as Instruction;
					if ((i == null) || (i.mParent != ci.mParent))
					{
						// Limit to the same basic block to avoid extending the call-site live
						// range, which otherwise could increase register pressure.
						continue;
					}
					if (ci.ComesBefore(i))
					{
						u.Set(ci);
						madeChange = true;
					}
				}
				return madeChange;
			}
		}
		return false;
	}

	static bool IsIntrinsicOrLFToBeTailCalled(TargetLibraryInfo tlInfo, CallBase ci)
	{
		let ii = AsIntrinsicInst(ci);
		if (ii != null)
		{
			switch (ii.IntrinsicID)
			{
			case .Memset, .Memcpy, .Memmove:
				return true;
			default:
				return false;
			}
		}
		let callee = ci.CalledFunction;
		if ((callee != null) && (tlInfo != null) && tlInfo.GetLibFunc(callee, let lf))
		{
			switch (lf)
			{
			case .Strcpy, .Strncpy, .Strcat, .Strncat:
				return true;
			default:
				return false;
			}
		}
		return false;
	}

	/// Look for opportunities to duplicate return instructions to the predecessor
	/// to enable tail call optimizations. The case it is currently looking for is
	/// the following one. Known intrinsics or library function that may be tail
	/// called are taken into account as well.
	/// @code
	/// bb0:
	///   %tmp0 = tail call i32 @f0()
	///   br label %return
	/// bb1:
	///   %tmp1 = tail call i32 @f1()
	///   br label %return
	/// bb2:
	///   %tmp2 = tail call i32 @f2()
	///   br label %return
	/// return:
	///   %retval = phi i32 [ %tmp0, %bb0 ], [ %tmp1, %bb1 ], [ %tmp2, %bb2 ]
	///   ret i32 %retval
	/// @endcode
	/// =>
	/// @code
	/// bb0:
	///   %tmp0 = tail call i32 @f0()
	///   ret i32 %tmp0
	/// bb1:
	///   %tmp1 = tail call i32 @f1()
	///   ret i32 %tmp1
	/// bb2:
	///   %tmp2 = tail call i32 @f2()
	///   ret i32 %tmp2
	/// @endcode
	bool DupRetToEnableTailCallOpts(BasicBlock bb, ref ModifyDT modifiedDT)
	{
		if (bb.Terminator == null)
			return false;
		let retI = AsReturnInst(bb.Terminator);
		if (retI == null)
			return false;
		PHINode pn = null;
		ValueIndexInst evi = null;
		Instruction bci = null;
		var v = ((retI.NumOperands == 0) ? null : retI.GetOperand(0));
		if (v != null)
		{
			bci = AsBitCastInst(v);
			if (bci != null)
				v = bci.GetOperand(0);
			evi = AsExtractValueInst(v);
			if (evi != null)
			{
				v = evi.GetOperand(0);
				for (let index in evi.mIndices)
				{
					if (index != 0)
						return false;
				}
			}
			pn = v as PHINode;
		}
		if ((pn != null) && (pn.mParent != bb))
			return false;
		bool IsLifetimeEndOrBitCastFor(Instruction inst)
		{
			var inst;
			let bc = AsBitCastInst(inst);
			if ((bc != null) && bc.HasOneUse)
				inst = bc.UserBack;
			let ii = AsIntrinsicInst(inst);
			if (ii != null)
				return ii.IntrinsicID == .LifetimeEnd;
			return false;
		}
		let fakeUses = scope List<CallBase>();
		bool IsFakeUse(Instruction inst)
		{
			let ii = AsIntrinsicInst(inst);
			if ((ii != null) && (ii.IntrinsicID == .FakeUse))
			{
				// Record the instruction so it can be preserved when the exit block is
				// removed. Do not preserve the fake use that uses the result of the
				// PHI instruction.
				// Do not copy fake uses that use the result of a PHI node.
				// FIXME: If we do want to copy the fake use into the return blocks, we
				// have to figure out which of the PHI node operands to use for each
				// copy.
				if (!(ii.GetOperand(0) is PHINode))
					fakeUses.Add(ii);
				return true;
			}
			return false;
		}
		// Make sure there are no instructions between the first instruction
		// and return.
		var bi = bb.FirstNonPhi;
		// Skip over pseudo-probes and the bitcast.
		while ((bi == bci) || (bi == evi) || (bi.IntrinsicID == .Pseudoprobe) || IsLifetimeEndOrBitCastFor(bi) || IsFakeUse(bi))
			bi = bi.mNext;
		if (bi != retI)
			return false;
		/// Only dup the ReturnInst if the CallInst is likely to be emitted as a tail
		/// call.
		let f = bb.mFunc;
		let tailCallBBs = scope List<BasicBlock>();
		// Record the call instructions so we can insert any fake uses
		// that need to be preserved before them.
		let callInsts = scope List<CallBase>();
		if (pn != null)
		{
			for (int i < pn.NumIncoming)
			{
				// Look through bitcasts.
				let incomingVal = pn.GetIncomingValue(i).StripPointerCasts();
				var ci = AsCallInst(incomingVal);
				let predBB = pn.GetIncomingBlock(i);
				// Make sure the phi value is indeed produced by the tail call.
				if ((ci != null) && ci.HasOneUse && (ci.mParent == predBB) && mTLI.MayBeEmittedAsTailCall(ci) &&
					CodeGenAnalysis.AttributesPermitTailCall(f, ci, ?))
				{
					tailCallBBs.Add(predBB);
					callInsts.Add(ci);
				}
				else
				{
					// Consider the cases in which the phi value is indirectly produced by
					// the tail call, for example when encountering memset(), memmove(),
					// strcpy(), whose return value may have been optimized out. In such
					// cases, the value needs to be the first function argument.
					// bb0:
					//   tail call void @llvm.memset.p0.i64(ptr %0, i8 0, i64 %1)
					//   br label %return
					// return:
					//   %phi = phi ptr [ %0, %bb0 ], [ %2, %entry ]
					if ((predBB != null) && (predBB.SingleSuccessor == bb))
						ci = AsCallInst(predBB.mLast.mPrev);
					if ((ci != null) && !ci.HasUses && IsIntrinsicOrLFToBeTailCalled(mTLInfo, ci) && (incomingVal == ci.GetOperand(0)) &&
						mTLI.MayBeEmittedAsTailCall(ci) && CodeGenAnalysis.AttributesPermitTailCall(f, ci, ?))
					{
						tailCallBBs.Add(predBB);
						callInsts.Add(ci);
					}
				}
			}
		}
		else
		{
			let visitedBBs = scope HashSet<BasicBlock>();
			for (let pred in bb.GetPredecessors(.. scope .()))
			{
				if (!visitedBBs.Add(pred))
					continue;
				let i = pred.mLast.mPrev;
				if (i != null)
				{
					let ci = AsCallInst(i);
					if ((ci != null) && !ci.HasUses && mTLI.MayBeEmittedAsTailCall(ci) && CodeGenAnalysis.AttributesPermitTailCall(f, ci, ?))
					{
						// Either we return void or the return value must be the first
						// argument of a known intrinsic or library function.
						if ((v == null) || (v is UndefValue) || (IsIntrinsicOrLFToBeTailCalled(mTLInfo, ci) && (v == ci.GetOperand(0))))
						{
							tailCallBBs.Add(pred);
							callInsts.Add(ci);
						}
					}
				}
			}
		}
		var changed = false;
		for (let tailCallBB in tailCallBBs)
		{
			// Make sure the call instruction is followed by an unconditional branch to
			// the return block.
			let bi = AsBranchInst(tailCallBB.Terminator);
			if ((bi == null) || (bi.NumOperands != 1) || (bi.GetSuccessor(0) != bb))
				continue;
			// Duplicate the return into TailCallBB.
			BasicBlockUtils.FoldReturnIntoUncondBranch(retI, bb, tailCallBB);
			mBFI[bb] = .((mBFI[bb].mValue > mBFI[tailCallBB].mValue) ? (mBFI[bb].mValue - mBFI[tailCallBB].mValue) : 0);
			modifiedDT = .ModifyBBDT;
			changed = true;
		}
		// If we eliminated all predecessors of the block, delete the block now.
		if (changed && !bb.HasAddressTaken && !bb.HasPredecessors)
		{
			// Copy the fake uses found in the original return block to all blocks
			// that contain tail calls.
			for (let ci in callInsts)
			{
				for (let fakeUse in fakeUses)
				{
					let clonedInst = fakeUse.Clone();
					clonedInst.InsertBefore(ci);
				}
			}
			bb.EraseFromParent();
		}
		return changed;
	}
}
