// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MacroFusion.cpp, for branches
using System;

namespace BeefLLVM.CodeGen;

/// Keeps an instruction in front of the branch that the processor can run together with it.
static class MacroFusion
{
	static bool IsHazard(SDep dep) => (dep.mKind == .Anti) || (dep.mKind == .Output);

	public static void Apply(ScheduleDAGInstrs graph)
	{
		let exit = graph.mExit;
		let subtarget = graph.mMF.mSubtarget;
		if ((exit.mInstr == null) || !subtarget.CanFuse(null, exit.mInstr))
			return;
		for (int i < exit.mPreds.Count)
		{
			let pred = exit.mPreds[i];
			if (pred.IsWeak || IsHazard(pred) || pred.mUnit.IsBoundaryNode || !subtarget.CanFuse(pred.mUnit.mInstr, exit.mInstr))
				continue;
			Fuse(graph, pred.mUnit);
			return;
		}
	}

	static void Fuse(ScheduleDAGInstrs graph, SUnit unit)
	{
		let exit = graph.mExit;
		graph.AddEdge(exit, .(unit, SDep.OrderKind.Cluster));
		for (var succ in ref unit.mSuccs)
		{
			if (succ.mUnit == exit)
				succ.mLatency = 0;
		}
		for (var pred in ref exit.mPreds)
		{
			if (pred.mUnit == unit)
				pred.mLatency = 0;
		}
		// Everything else in the region has to come before it.
		for (let pred in exit.mPreds)
		{
			if (!pred.IsWeak && !IsHazard(pred) && (pred.mUnit != unit) && !unit.IsSucc(pred.mUnit))
				graph.AddEdge(unit, .(pred.mUnit, SDep.OrderKind.Artificial));
		}
		for (let other in graph.mUnits)
		{
			if (other.mSuccs.IsEmpty)
				graph.AddEdge(unit, .(other, SDep.OrderKind.Artificial));
		}
	}
}
