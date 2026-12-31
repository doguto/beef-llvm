// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetMachine.cpp (addInstSelector) and the end of X86ISelDAGToDAG.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

/// The settings of code generation for x86-64 ELF.
class X86ELFMachine : TargetMachine
{
	public this(Module module)
	{
		mTriple.Set(module.mTargetTriple);
		let triple = Triple(mTriple);
		mOptions.mTrapUnreachable = triple.IsPS;
		mOptions.mEmulatedTLS = triple.HasDefaultEmulatedTLS;
	}
}

/// Selects instructions through a SelectionDAG.
static class X86SelectDAG
{
	/// Turns a function into machine instructions with virtual registers and hands them to use.
	public static void Run(IRFunction source, MCContext context, TargetMachine machine, AnalysisManager analyses, delegate void(MachineFunction) consume,
		delegate bool(SelectionDAG dag, MachineBasicBlock block) inspector = null)
	{
		let features = scope X86Subtarget(source, analyses, machine);
		let func = scope MachineFunction(source, context, scope X86CodeGenSubtarget(features));
		let lowering = scope X86TargetLowering(features);
		// This may add blocks, so it comes before the analyses.
		let protector = scope SSPLayoutInfo();
		StackProtector.Run(source, lowering, protector);
		if (protector.mHasPrologue)
			analyses.Clear(source);
		let level = source.HasFnAttribute(.OptimizeNone) ? CodeGenOptLevel.None : machine.mOptLevel;
		let dag = scope SelectionDAG(func, lowering, scope X86SelectionDAGInfo(features), level);
		let selector = scope X86DAGToDAGISel(machine, level);
		SelectionDAGISel.Analyses used = default;
		used.mLibrary = analyses.Get<TargetLibraryInfo>(source);
		used.mTransformInfo = analyses.Get<TargetTransformInfo>(source);
		used.mAssumptions = analyses.Get<AssumptionCache>(source);
		if (level != .None)
		{
			used.mAliases = analyses.Get<AAResults>(source);
			used.mProbabilities = analyses.Get<BranchProbabilityInfo>(source);
		}
		used.mStackProtector = protector;
		selector.mInspector = inspector;
		selector.RunOnMachineFunction(func, dag, used);
		consume(func);
	}
}
