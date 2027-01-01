// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp and llvm/lib/CodeGen/CodeGenCommonISel.cpp (checks of the stack protector)
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// The blocks of a check. First the block is selected as usual. Then what returns moves to the success block, and the check takes its place.
struct StackProtectorDescriptor
{
	public MachineBasicBlock mParent, mSuccess;
	/// One for the whole function.
	public MachineBasicBlock mFailure;

	static MachineBasicBlock AddSuccessor(BasicBlock source, MachineBasicBlock parent, bool isLikely, MachineBasicBlock known)
	{
		var block = known;
		if (block == null)
		{
			block = parent.mFunc.CreateBlock(source);
			parent.mFunc.InsertBlock(block, parent.mNext);
		}
		parent.AddSuccessor(block, .Get(isLikely ? ((1 << 20) - 1) : 1, 1 << 20));
		return block;
	}

	public void Initialize(BasicBlock source, MachineBasicBlock block) mut
	{
		mParent = block;
		mSuccess = AddSuccessor(source, block, true, null);
		mFailure = AddSuccessor(source, block, false, mFailure);
	}
}

extension SelectionDAGBuilder
{
	void VisitStackguard(CallBase call)
	{
		let chain = GetRoot();
		let global = TLI.GetSDagStackGuard(MF.mSource.mModule);
		if (global == null)
			CodeGenError.Fatal("unable to lower stackguard");
		let value = mDAG.GetLoad(TLI.GetValueType(mDAG.mDataLayout, call.mType), Loc, chain, GetValue(global), .(global, 0),
			mDAG.mDataLayout.PreferredAlign(global.mType), .Volatile);
		mDAG.SetRoot(chain);
		SetValue(call, value);
	}

	void VisitStackprotector(CallBase call)
	{
		let chain = GetRoot();
		let source = GetValue(call.GetOperand(0));
		let index = mFuncInfo.mStaticAllocaMap[(AllocaInst)call.GetOperand(1)];
		MF.mFrame.mStackProtectorIndex = index;
		let slot = mDAG.GetFrameIndex(index, TLI.GetFrameIndexTy(mDAG.mDataLayout));
		let store = mDAG.GetStore(chain, Loc, source, slot, .FixedStack(MF, index), 0, .Volatile);
		SetValue(call, store);
		mDAG.SetRoot(store);
	}

	/// Compares the slot with the guard at the end of the block.
	public void VisitSPDescriptorParent(StackProtectorDescriptor check)
	{
		let layout = mDAG.mDataLayout;
		let type = TLI.GetPointerMemTy(layout);
		let index = MF.mFrame.mStackProtectorIndex;
		let loc = Loc;
		let slot = mDAG.GetFrameIndex(index, TLI.GetFrameIndexTy(layout));
		let align = layout.PreferredAlign(MF.mSource.Context.GetPointer(0));
		let stored = mDAG.GetLoad(type, loc, mDAG.EntryNode, slot, .FixedStack(MF, index), align, .Volatile);
		let global = TLI.GetSDagStackGuard(MF.mSource.mModule);
		if (global == null)
			CodeGenError.Fatal("unable to lower stackguard");
		let guard = mDAG.GetLoad(type, loc, mDAG.EntryNode, GetValue(global), .(global, 0), align, .Volatile);
		let differs = mDAG.GetSetCC(loc, TLI.GetSetCCResultType(layout, guard.Type), guard, stored, .SETNE);
		let branch = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, GetControlRoot(), differs, mDAG.GetBasicBlock(check.mFailure));
		mDAG.SetRoot(mDAG.GetNode(ISD.BR, loc, MVT.Other, branch, mDAG.GetBasicBlock(check.mSuccess)));
	}

	/// Calls the handler, which does not return.
	public void VisitSPDescriptorFailure()
	{
		var options = MakeLibCallOptions();
		options.mDiscardResult = true;
		var chain = TLI.MakeLibCall(mDAG, .STACKPROTECTOR_CHECK_FAIL, MVT.isVoid, Span<SDValue>(), options, Loc).chain;
		let settings = TLI.mTM.mOptions;
		if (settings.mTrapUnreachable && !settings.mNoTrapAfterNoreturn)
			chain = mDAG.GetNode(ISD.TRAP, Loc, MVT.Other, chain);
		mDAG.SetRoot(chain);
	}
}

extension SelectionDAGISel
{
	SSPLayoutInfo mStackProtector;
	StackProtectorDescriptor mStackCheck;

	/// Whether the instruction, which is in front of some of the last ones, only sets up registers for the terminator.
	static bool IsInTerminatorSequence(MachineInstr inst)
	{
		if (inst.IsDebugInstr)
			return true;
		if (inst.Opcode == TargetOpcode.IMPLICIT_DEF)
			return true;
		if (!inst.IsCopy)
			return false;
		// Moving a physical register into a virtual one belongs to what was before.
		return !inst[0].Reg.IsVirtual || !inst[1].IsReg || inst[1].Reg.IsVirtual;
	}

	/// The first instruction that has to stay behind the check. Null means the end of the block.
	public static MachineInstr FindSplitPoint(MachineBasicBlock block, TargetInstrInfo info)
	{
		var point = block.FirstTerminator;
		let first = block.mFirst;
		if (point == first)
			return point;
		var previous = (point != null) ? point.mPrev : block.mLast;
		while ((previous != first) && previous.IsDebugInstr)
			previous = previous.mPrev;
		if ((point != null) && info.IsTailCall(point) && (previous.Opcode == info.mCallFrameDestroyOpcode))
		{
			// The call frame is that of the tail call, unless there is another call in it.
			repeat
			{
				previous = previous.mPrev;
				if (previous.IsCall)
					return point;
			}
			while (previous.Opcode != info.mCallFrameSetupOpcode);
			return previous;
		}
		while (IsInTerminatorSequence(previous))
		{
			point = previous;
			if (previous == first)
				break;
			previous = previous.mPrev;
		}
		return point;
	}

	void EmitStackCheck()
	{
		if (mStackCheck.mParent == null)
			return;
		let parent = mStackCheck.mParent;
		mStackCheck.mSuccess.Splice(null, parent, FindSplitPoint(parent, mMF.mInstrInfo), null);
		SetInsertPoint(parent);
		mSDB.VisitSPDescriptorParent(mStackCheck);
		EmitPart();
		let failure = mStackCheck.mFailure;
		if (failure.mFirst == null)
		{
			SetInsertPoint(failure);
			mSDB.VisitSPDescriptorFailure();
			EmitPart();
		}
		mStackCheck.mParent = mStackCheck.mSuccess = null;
	}
}
