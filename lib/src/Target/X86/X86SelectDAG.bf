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
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Scalar;

namespace BeefLLVM.Target;

/// The settings of code generation for x86-64 ELF.
class X86ELFMachine : TargetMachine
{
	public this(Module module)
	{
		mTriple.Set(module.mTargetTriple);
	}

	/// Address spaces from 256 on stand for segments, 270 and 271 for pointers with 32 bits.
	public override bool IsNoopAddrSpaceCast(int from, int to) => (from < 256) && (to < 256);
}

/// Expands the atomic operations that an x86 processor doesn't have.
class X86AtomicExpandPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = scope X86ELFMachine(func.mModule);
		let lowering = scope X86TargetLowering(scope X86Subtarget(func, analyses, machine));
		return AtomicExpand.Run(func, lowering) ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}
}

class X86CodeGenPreparePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = scope X86ELFMachine(func.mModule);
		let lowering = scope X86TargetLowering(scope X86Subtarget(func, analyses, machine));
		return CodeGenPrepare.Run(func, lowering, analyses) ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}
}

/// Selects instructions through a SelectionDAG.
static class X86SelectDAG
{
	/// Rewrites what the selection of instructions cannot handle.
	public static void PrepareIR(IRFunction source, AnalysisManager analyses)
	{
		void Run(FunctionPass pass)
		{
			let preserved = pass.Run(source, analyses);
			analyses.Invalidate(source, preserved);
			delete preserved;
		}

		Run(scope X86AtomicExpandPass());
		Run(scope ScalarizeMaskedMemIntrinPass());
	}

	/// Turns a function into machine instructions with virtual registers and hands them to use.
	public static void Run(IRFunction source, MCContext context, TargetMachine machine, AnalysisManager analyses, delegate void(MachineFunction) consume,
		delegate bool(SelectionDAG dag, MachineBasicBlock block) inspector = null)
	{
		let features = scope X86Subtarget(source, analyses, machine);
		let func = scope MachineFunction(source, context, scope X86CodeGenSubtarget(features));
		let lowering = scope X86TargetLowering(features);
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
		selector.mInspector = inspector;
		selector.RunOnMachineFunction(func, dag, used);
		consume(func);
	}
}
