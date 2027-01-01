// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/Combiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Applies the rules of a match table to the instructions of a function until none fits any more. A derived class has the table.
abstract class Combiner : GIMatchTableExecutor
{
	/// Puts what a rule makes or changes on the worklist. This is upstream's basic level, the only one that x86 uses.
	class WorkListMaintainer : GISelChangeObserver
	{
		readonly GISelWorkList mWorkList;

		public this(GISelWorkList workList)
		{
			mWorkList = workList;
		}

		public override void ErasingInstr(MachineInstr inst) => mWorkList.Remove(inst);
		public override void CreatedInstr(MachineInstr inst) => mWorkList.Insert(inst);
		public override void ChangingInstr(MachineInstr inst)
		{
		}
		public override void ChangedInstr(MachineInstr inst) => mWorkList.Insert(inst);
	}

	protected CombinerHelper mHelper;

	public this(uint8[] table, Span<LLT> types) : base(table, types)
	{
	}

	protected override bool HasFeatures(int set)
	{
		Runtime.Assert(set == 0, "the rules of the combiner have no features");
		return true;
	}
	protected override bool TestImmediate(int predicate, int64 value) => Runtime.FatalError("unknown predicate");
	protected override bool TestImmediate(int predicate, APFloat value) => Runtime.FatalError("unknown predicate");
	protected override bool SelectComplex(int pattern, MachineOperand operand, List<MachineOperand> operands) => Runtime.FatalError("unknown pattern");

	static bool TryDCE(MachineInstr inst, MachineRegisterInfo regInfo)
	{
		if (!GISel.IsTriviallyDead(inst, regInfo))
			return false;
		GISel.SalvageDebugInfo(regInfo, inst);
		inst.Erase();
		return true;
	}

	public bool Combine(MachineFunction func)
	{
		SetupMF(func);
		let builder = scope CSEMIRBuilder();
		builder.SetMF(func);
		let cseInfo = scope GISelCSEInfo(func, GISelCSEInfo.IsFullFor(func.TargetMachine.mOptLevel));
		builder.mCSEInfo = cseInfo;
		let workList = scope GISelWorkList();
		let maintainer = scope WorkListMaintainer(workList);
		let observers = scope GISelObserverWrapper(cseInfo);
		builder.mObserver = observers;
		mHelper = scope CombinerHelper(builder, observers);
		let previous = func.mObserver;
		func.mObserver = observers;
		defer { func.mObserver = previous; }
		bool everChanged = false;
		while (true)
		{
			workList.Clear();
			for (let block in GraphUtils.GetPostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>()))
			{
				MachineInstr before;
				for (var inst = block.mLast; inst != null; inst = before)
				{
					before = inst.mPrev;
					if (!TryDCE(inst, mRegInfo))
						workList.DeferredInsert(inst);
				}
			}
			workList.Complete();
			// The worklist only follows the rules, not the collecting above.
			observers.AddObserver(maintainer);
			bool changed = false;
			// From the top down, as the collecting went up.
			while (!workList.IsEmpty)
			{
				let inst = workList.Pop();
				builder.SetInstrAndDebugLoc(inst);
				changed |= ExecuteMatchTable(inst, observers);
			}
			observers.RemoveObserver(maintainer);
			if (!changed)
				return everChanged;
			everChanged = true;
		}
	}
}
