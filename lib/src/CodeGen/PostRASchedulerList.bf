// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PostRASchedulerList.cpp and llvm/lib/CodeGen/LatencyPriorityQueue.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Schedules instructions once more after the register allocation, from the top, for processors whose model asks for it. Hazards are not modelled, as no
/// processor that the port knows has an itinerary.
class PostRASchedulerList : ScheduleDAGInstrs
{
	readonly CriticalAntiDepBreaker mBreaker ~ delete _;
	/// Units that could go into this cycle.
	List<SUnit> mAvailable = new .() ~ delete _;
	/// Units that wait for the latency of others only.
	List<SUnit> mPending = new .() ~ delete _;
	/// By unit: how many others wait only for it, as of when it became available.
	List<int32> mNumBlocked = new .() ~ delete _;
	List<SUnit> mSequence = new .() ~ delete _;

	this(MachineFunction func, RegisterClassInfo classInfo) : base(func)
	{
		mBreaker = new .(func, classInfo);
	}

	// Queue

	static SUnit GetSingleUnscheduledPred(SUnit unit)
	{
		SUnit result = null;
		for (let pred in unit.mPreds)
		{
			if (pred.mUnit.mIsScheduled)
				continue;
			if ((result != null) && (result != pred.mUnit))
				return null;
			result = pred.mUnit;
		}
		return result;
	}

	void CountBlocked(SUnit unit)
	{
		int32 count = 0;
		for (let succ in unit.mSuccs)
		{
			if (GetSingleUnscheduledPred(succ.mUnit) == unit)
				count++;
		}
		mNumBlocked[unit.mNodeNum] = count;
	}

	void Push(SUnit unit)
	{
		CountBlocked(unit);
		unit.mIsAvailable = true;
		mAvailable.Add(unit);
	}

	bool IsBetter(SUnit a, SUnit b)
	{
		if (a.mIsScheduleHigh != b.mIsScheduleHigh)
			return a.mIsScheduleHigh;
		if (a.Height != b.Height)
			return a.Height > b.Height;
		let blockedA = mNumBlocked[a.mNodeNum];
		let blockedB = mNumBlocked[b.mNodeNum];
		return (blockedA != blockedB) ? (blockedA > blockedB) : (a.mNodeNum < b.mNodeNum);
	}

	SUnit Pop()
	{
		int best = 0;
		for (int i = 1; i < mAvailable.Count; i++)
		{
			if (IsBetter(mAvailable[i], mAvailable[best]))
				best = i;
		}
		let result = mAvailable[best];
		mAvailable.RemoveAtFast(best);
		return result;
	}

	// Schedule

	void ReleaseSuccessors(SUnit unit)
	{
		for (let succ in unit.mSuccs)
		{
			if (succ.IsWeak)
				succ.mUnit.mWeakPredsLeft--;
			else if ((--succ.mUnit.mNumPredsLeft == 0) && (succ.mUnit != mExit))
				mPending.Add(succ.mUnit);
		}
	}

	void ScheduleUnit(SUnit unit, int32 cycle)
	{
		mSequence.Add(unit);
		unit.SetDepthToAtLeast(cycle);
		ReleaseSuccessors(unit);
		unit.mIsScheduled = true;
		for (let succ in unit.mSuccs)
		{
			if (succ.mUnit.mIsAvailable)
				continue;
			let pred = GetSingleUnscheduledPred(succ.mUnit);
			if ((pred != null) && pred.mIsAvailable)
				CountBlocked(pred);
		}
	}

	void ScheduleTopDown()
	{
		mNumBlocked.Resize(mUnits.Count);
		int32 cycle = 0;
		ReleaseSuccessors(mEntry);
		for (let unit in mUnits)
		{
			if ((unit.mNumPredsLeft == 0) && !unit.mIsAvailable)
				Push(unit);
		}
		while (!mAvailable.IsEmpty || !mPending.IsEmpty)
		{
			for (int i = 0; i < mPending.Count;)
			{
				if (mPending[i].Depth > cycle)
				{
					i++;
					continue;
				}
				Push(mPending[i]);
				mPending.RemoveAtFast(i);
			}
			if (!mAvailable.IsEmpty)
				ScheduleUnit(Pop(), cycle);
			else
				cycle++;
		}
	}

	void Schedule(MachineBasicBlock block, MachineInstr begin, MachineInstr end, int endIndex, int count)
	{
		if (begin == end)
			return;
		SetRegion(block, begin, end, count);
		Build();
		if (mBreaker.Break(this, endIndex, mDebugValues))
			Build();
		MacroFusion.Apply(this);
		mSequence.Clear();
		ScheduleTopDown();

		if (mFirstDebugValue != null)
			block.Splice(end, block, mFirstDebugValue, mFirstDebugValue.NextBundle);
		for (let unit in mSequence)
			block.Splice(end, block, unit.mInstr, unit.mInstr.NextBundle);
		// Debug values stay behind the instruction that they were behind.
		for (let (value, previous) in mDebugValues.Reversed)
			block.Splice(previous.NextBundle, block, value, value.NextBundle);
	}

	/// Kill flags may be on the wrong instruction after a move.
	void FixKills(MachineBasicBlock block, LiveRegUnits live)
	{
		live.Clear();
		live.AddLiveOuts(block);
		for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.IsDebugOrPseudoInstr)
				continue;
			for (let operand in ref inst.mOperands)
			{
				if (operand.IsRegMask)
					live.RemoveClobbered(operand.Mask);
				else if (operand.IsReg && operand.IsDef && operand.Reg.IsValid)
					live.Remove(operand.Reg.Physical);
			}
			for (var operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.ReadsReg || !operand.Reg.IsValid)
					continue;
				let register = operand.Reg.Physical;
				operand.IsKill = live.IsAvailable(register) && !mRegInfo.IsReserved(register);
				live.Add(register);
			}
		}
	}

	void ScheduleBlock(MachineBasicBlock block)
	{
		int count = 0;
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			if (inst.IsBundled)
				CodeGenError.Fatal("post-RA-sched: bundles are not supported yet");
			count++;
		}
		mBreaker.StartBlock(block, count);
		MachineInstr end = null;
		int endIndex = count;
		for (var inst = block.LastBundle; inst != null;)
		{
			let previous = inst.PrevBundle;
			count--;
			if (inst.IsCall || mTII.IsSchedulingBoundary(inst, block))
			{
				Schedule(block, inst.NextBundle, end, endIndex, endIndex - count - 1);
				end = inst;
				let observedEnd = endIndex;
				endIndex = count;
				mBreaker.Observe(inst, count, observedEnd);
			}
			inst = previous;
		}
		Schedule(block, block.mFirst, end, endIndex, endIndex);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.SkipsOptimizations || !(CodeGenTuning.sEnablePostRAScheduler ?? func.mSubtarget.SchedModel.mPostRAScheduler))
			return;
		let graph = scope PostRASchedulerList(func, scope:: RegisterClassInfo(func));
		let live = scope LiveRegUnits(func.mRegisterInfo);
		for (let block in func.Blocks)
		{
			graph.ScheduleBlock(block);
			graph.FixKills(block, live);
		}
	}
}
