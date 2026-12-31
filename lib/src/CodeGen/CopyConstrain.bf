// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CopyConstrain in llvm/lib/CodeGen/MachineScheduler.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Adds weak edges so that the ranges of the registers of a copy do not overlap, which would keep the copy from being removed.
static class CopyConstrain
{
	public static void Apply(ScheduleDAGMILive graph)
	{
		let first = MachineBasicBlock.SkipDebugForward(graph.mRegionBegin);
		let begin = graph.mIntervals.mIndexes[first];
		let end = graph.mIntervals.mIndexes[graph.GetPreviousReal(graph.mRegionEnd, graph.mRegionBegin)];
		for (let unit in graph.mUnits)
		{
			if (unit.mInstr.IsCopy)
				Constrain(graph, unit.mInstr, begin, end);
		}
	}

	static void Constrain(ScheduleDAGMILive graph, MachineInstr copy, SlotIndex begin, SlotIndex end)
	{
		let intervals = graph.mIntervals;
		if (!copy[1].Reg.IsVirtual || !copy[1].ReadsReg || !copy[0].Reg.IsVirtual || copy[0].IsDead)
			return;
		// One register has to live only within the region. The source is better, as its interval is below that of the other one then.
		var localRegister = copy[1].Reg, globalRegister = copy[0].Reg;
		if (!intervals[localRegister].IsLocal(begin, end))
		{
			Swap!(localRegister, globalRegister);
			if (!intervals[localRegister].IsLocal(begin, end))
				return;
		}
		let local = intervals[localRegister], global = intervals[globalRegister];
		// Find the definition of the global register that follows the start of the local one.
		var place = global.Find(local.Start);
		if (place == global.mSegments.Count)
			return;
		if (global.mSegments[place].Contains(local.Start))
			place++;
		if (place == global.mSegments.Count)
			return;
		if (place > 0)
		{
			let previous = global.mSegments[place - 1];
			// Two-address code, or the copy itself starts the other range.
			if (SlotIndex.IsSameInstr(previous.mEnd, global.mSegments[place].mStart) || SlotIndex.IsSameInstr(previous.mStart, local.Start))
				return;
		}
		let globalDef = intervals.mIndexes.GetInstr(global.mSegments[place].mStart);
		let globalUnit = (globalDef != null) ? graph.GetUnit(globalDef) : null;
		if (globalUnit == null)
			return;

		// The last uses of the local register should come before the global one is defined.
		let localUses = scope List<SUnit>();
		let lastDef = graph.GetUnit(intervals.mIndexes.GetInstr(local.GetValueBefore(local.End).mDef));
		for (let succ in lastDef.mSuccs)
		{
			if ((succ.mKind != .Data) || (succ.Register != localRegister) || (succ.mUnit == globalUnit))
				continue;
			if (!graph.CanAddEdge(globalUnit, succ.mUnit))
				return;
			localUses.Add(succ.mUnit);
		}
		// The uses of the global one before that should come before the local one is defined.
		let globalUses = scope List<SUnit>();
		let firstDef = graph.GetUnit(intervals.mIndexes.GetInstr(local.Start));
		for (let pred in globalUnit.mPreds)
		{
			if ((pred.mKind != .Anti) || (pred.Register != globalRegister) || (pred.mUnit == firstDef))
				continue;
			if (!graph.CanAddEdge(firstDef, pred.mUnit))
				return;
			globalUses.Add(pred.mUnit);
		}
		for (let use in localUses)
			graph.AddEdge(globalUnit, .(use, SDep.OrderKind.Weak));
		for (let use in globalUses)
			graph.AddEdge(firstDef, .(use, SDep.OrderKind.Weak));
	}
}
