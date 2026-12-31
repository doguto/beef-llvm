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
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Scalar;
using BeefLLVM.Transforms.Utils;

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

	/// The numbers from 256 on are segments, and 270 to 272 are pointers of other sizes.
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

/// Runs a function that needs to know what the target can do as a pass.
class X86LoweringPass : FunctionPass
{
	public function bool Body(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses);

	Body mBody;
	readonly bool mIsRequired;

	public this(Body body, bool isRequired = false)
	{
		mBody = body;
		mIsRequired = isRequired;
	}

	public override bool IsRequired => mIsRequired;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = scope X86ELFMachine(func.mModule);
		let lowering = scope X86TargetLowering(scope X86Subtarget(func, analyses, machine));
		return mBody(func, lowering, analyses) ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}

	public static bool RunInterleavedAccess(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) =>
		InterleavedAccess.Run(func, lowering, analyses.Get<DominatorTree>(func));
	public static bool RunLowerAMXIntrinsics(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) => X86LowerAMXIntrinsics.Run(func, true);
	public static bool RunLowerAMXIntrinsicsFast(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) =>
		X86LowerAMXIntrinsics.Run(func, false);
	public static bool RunLowerAMXType(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) => X86LowerAMXType.Run(func, .Default, analyses);
	public static bool RunLowerAMXTypeFast(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) => X86LowerAMXType.Run(func, .None, analyses);
	public static bool RunExpandIRInsts(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) => ExpandIRInsts.Run(func, lowering);
	public static bool RunPartialReduction(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) =>
		X86PartialReduction.Run(func, lowering.mSubtarget);
	public static bool RunIndirectBrExpand(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) =>
		lowering.mSubtarget.UseIndirectThunkBranches && IndirectBrExpand.Run(func);
	public static bool RunSafeStack(IRFunction func, X86TargetLowering lowering, AnalysisManager analyses) => SafeStack.Run(func, lowering, analyses);
}

/// select-optimize with what X86 supports.
class X86SelectOptimizePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = scope X86ELFMachine(func.mModule);
		let lowering = scope X86TargetLowering(scope X86Subtarget(func, analyses, machine));
		return scope SelectOptimize(func, lowering, analyses).Run() ? .None() : .All();
	}
}

/// Selects instructions through a SelectionDAG.
static class X86SelectDAG
{
	/// Expands intrinsics for the whole module. This comes before everything else.
	public static void PrepareModule(Module module, AnalysisManager analyses, TargetMachine machine)
	{
		if (machine.mOptions.mEmulatedTLS)
			LowerEmuTLS.Run(module);
		let preserved = scope PreISelIntrinsicLoweringPass().Run(module, analyses);
		delete preserved;
		scope ShadowStackGCLoweringPass().Initialize(module);
		analyses.Clear();
	}

	/// The passes between the optimizer and the selection. (TargetPassConfig::addISelPasses)
	public static void PrepareIR(IRFunction source, AnalysisManager analyses, CodeGenOptLevel level)
	{
		// These also expand what functions with optnone cannot keep.
		void Require(FunctionPass pass)
		{
			let preserved = pass.Run(source, analyses);
			analyses.Invalidate(source, preserved);
			delete preserved;
		}
		void Optimize(FunctionPass pass)
		{
			if (level != .None)
				pass.RunAndInvalidate(source, analyses);
		}

		Require(scope X86LoweringPass(=> X86LoweringPass.RunExpandIRInsts));
		Require(scope X86AtomicExpandPass());
		if (level == .None)
		{
			Require(scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXIntrinsicsFast));
			Require(scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXTypeFast));
		}
		else
		{
			Require(scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXIntrinsics));
			Require(scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXType));
		}
		if (!source.HasFnAttribute(.OptimizeNone) && !analyses.HasFlag("disable-lsr"))
		{
			let loopPasses = new LoopPassManager();
			loopPasses.mPasses.Add(new CanonicalizeFreezeInLoopsPass());
			loopPasses.mPasses.Add(new LoopStrengthReducePass());
			Optimize(scope FunctionToLoopAdaptor(loopPasses, false, false));
		}
		Optimize(scope MergeICmpsPass());
		Optimize(scope ExpandMemCmpPass());
		// Run GC lowering passes for builtin collectors
		Require(scope GCLoweringPass());
		if (ShadowStackGCLoweringPass.RunOnFunction(source))
			analyses.Clear(source);
		if (BasicBlockUtils.EliminateUnreachableBlocks(source))
			analyses.Clear(source);
		Optimize(scope ConstantHoistingPass());
		Optimize(scope PartiallyInlineLibCallsPass());
		Require(scope EntryExitInstrumenterPass(true));
		Require(scope ScalarizeMaskedMemIntrinPass());
		Require(scope ExpandReductionsPass());
		if (SelectOptimize.IsEnabled(analyses))
			Optimize(scope X86SelectOptimizePass());
		Optimize(scope X86LoweringPass(=> X86LoweringPass.RunInterleavedAccess));
		Optimize(scope X86LoweringPass(=> X86LoweringPass.RunPartialReduction));
		Require(scope X86LoweringPass(=> X86LoweringPass.RunIndirectBrExpand));
		Optimize(scope X86CodeGenPreparePass());
		Require(scope DwarfEHPreparePass(level));
		Require(scope CallBrPreparePass());
		if (source.HasFnAttribute(.SafeStack))
			Require(scope X86LoweringPass(=> X86LoweringPass.RunSafeStack));
	}

	/// Turns a function into machine instructions with virtual registers and hands them to consume. number tells the symbols of functions apart.
	public static void Run(IRFunction source, MCContext context, TargetMachine machine, AnalysisManager analyses, delegate void(MachineFunction) consume,
		delegate bool(SelectionDAG dag, MachineBasicBlock block) inspector = null, int number = 0)
	{
		machine.ResetTargetOptions(source);
		let features = scope X86Subtarget(source, analyses, machine);
		let func = scope MachineFunction(source, context, scope X86CodeGenSubtarget(features)) { mNumber = number };
		if (source.mGC != null)
			func.mGCInfo = new .();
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
		let profile = scope ProfileSummaryInfo(source.mModule);
		if (profile.HasProfileSummary && (level != .None))
		{
			used.mProfile = profile;
			used.mFrequencies = analyses.Get<BlockFrequencyInfo>(source);
		}
		selector.mInspector = inspector;
		// Functions that must not be optimized have it even if others do not.
		selector.mUseFastISel = (inspector == null) && (((level == .None) && (machine.mOptLevel != .None)) ? (machine.mOptions.mFastISel != false) : machine.EnablesFastISel);
		for (let arg in source.mArgs)
		{
			if (arg.HasAttribute(.SwiftAsync))
				selector.mUseFastISel = false;
		}
		selector.RunOnMachineFunction(func, dag, used);
		consume(func);
	}
}
