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
using BeefLLVM.Transforms;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Target;

/// The settings of code generation for x86.
class X86Machine : TargetMachine
{
	public this(Module module)
	{
		mTriple.Set(module.mTargetTriple);
		let triple = Triple(mTriple);
		mOptions.mTrapUnreachable = triple.IsPS;
		mOptions.mEmulatedTLS = triple.HasDefaultEmulatedTLS;
		// 32-bit code for MinGW has tables like that for other systems.
		if (triple.IsOSBinFormatCOFF && (triple.IsX86_64 || !(triple.IsCygMing || triple.IsWindowsItanium)))
			mOptions.mExceptionModel = .WinEH;
		mIsCOFF = triple.IsOSBinFormatCOFF;
		mIsCygMing = triple.IsCygMing;
	}

	readonly bool mIsCOFF, mIsCygMing;

	public override bool ShouldAssumeDSOLocal(GlobalValue global)
	{
		if (!mIsCOFF || (global == null) || global.mDSOLocal || global.ImpliesDSOLocal)
			return base.ShouldAssumeDSOLocal(global);
		// DLLImport explicitly marks the GV as external.
		if (global.mDLLStorage == .Import)
			return false;
		// On MinGW, variables that haven't been declared with DLLImport may still end up automatically imported by the linker. To make this feasible, don't
		// assume the variables to be DSO local unless we actually know that for sure. This only has to be done for variables; for functions the linker can
		// insert thunks for calling functions from another DLL.
		if (mIsCygMing && (global.IsDeclaration || (global.mLinkage == .AvailableExternally)) && (global is GlobalVariable))
			return false;
		// Don't mark 'extern_weak' symbols as DSO local. If these symbols remain unresolved in the link, they can be resolved to zero, which is outside the
		// current DSO.
		return global.mLinkage != .ExternalWeak;
	}

	/// The numbers from 256 on are segments, and 270 to 272 are pointers of other sizes.
	public override bool IsNoopAddrSpaceCast(int from, int to) => (from < 256) && (to < 256);
}

/// Expands the atomic operations that an x86 processor doesn't have.
class X86AtomicExpandPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = analyses.mMachine ?? scope X86Machine(func.mModule);
		let lowering = scope X86TargetLowering(scope X86Subtarget(func, analyses, machine));
		return AtomicExpand.Run(func, lowering) ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}
}

class X86CodeGenPreparePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let machine = analyses.mMachine ?? scope X86Machine(func.mModule);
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
		let machine = analyses.mMachine ?? scope X86Machine(func.mModule);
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
		let machine = analyses.mMachine ?? scope X86Machine(func.mModule);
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
		analyses.mMachine = machine;
		if (machine.mOptions.mEmulatedTLS)
			LowerEmuTLS.Run(module);
		machine.mPassRange?.Begin();
		if (machine.RunsPass("pre-isel-intrinsic-lowering"))
			delete scope PreISelIntrinsicLoweringPass().Run(module, analyses);
		machine.mPassRange?.EndModule();
		scope ShadowStackGCLoweringPass().Initialize(module);
		if (Triple(module.mTargetTriple).IsWindows)
			scope CFGuardPass(Triple(module.mTargetTriple).IsX86_64).Initialize(module);
		analyses.Clear();
	}

	/// The passes between the optimizer and the selection. (TargetPassConfig::addISelPasses)
	public static void PrepareIR(IRFunction source, AnalysisManager analyses, TargetMachine machine)
	{
		// Upstream makes these functions reach variables through pointers that the loader of patches can change.
		if (source.HasFnAttribute("marked_for_windows_hot_patching"))
			CodeGenError.Fatal(scope $"'{source.Name}': functions marked for hot patching of Windows are not supported yet");
		let level = machine.mOptLevel;
		analyses.mMachine = machine;
		// These also expand what functions with optnone cannot keep.
		void Require(StringView name, FunctionPass pass)
		{
			if (!machine.RunsPass(name))
				return;
			let preserved = pass.Run(source, analyses);
			analyses.Invalidate(source, preserved);
			delete preserved;
		}
		void Optimize(StringView name, FunctionPass pass)
		{
			if ((level != .None) && machine.RunsPass(name))
				pass.RunAndInvalidate(source, analyses);
		}

		Require("expand-ir-insts", scope X86LoweringPass(=> X86LoweringPass.RunExpandIRInsts));
		Require("atomic-expand", scope X86AtomicExpandPass());
		if (level == .None)
		{
			Require("x86-lower-amx-intrinsics", scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXIntrinsicsFast));
			Require("x86-lower-amx-type", scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXTypeFast));
		}
		else
		{
			Require("x86-lower-amx-intrinsics", scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXIntrinsics));
			Require("x86-lower-amx-type", scope X86LoweringPass(=> X86LoweringPass.RunLowerAMXType));
		}
		if (source.HasFnAttribute(.OptimizeNone) && !analyses.HasFlag("disable-lsr"))
			// What the loop passes need runs for all functions.
			Optimize("loop-reduce", scope LoopSimplifyPass(true));
		else if (!analyses.HasFlag("disable-lsr"))
		{
			let loopPasses = new LoopPassManager();
			loopPasses.mPasses.Add(new CanonicalizeFreezeInLoopsPass());
			loopPasses.mPasses.Add(new LoopStrengthReducePass());
			Optimize("loop-reduce", scope FunctionToLoopAdaptor(loopPasses, false, false));
		}
		Optimize("mergeicmps", scope MergeICmpsPass());
		Optimize("expand-memcmp", scope ExpandMemCmpPass());
		// Run GC lowering passes for builtin collectors
		Require("gc-lowering", scope GCLoweringPass());
		if (machine.RunsPass("shadow-stack-gc-lowering") && ShadowStackGCLoweringPass.RunOnFunction(source))
			analyses.Clear(source);
		if (machine.RunsPass("unreachableblockelim") && BasicBlockUtils.EliminateUnreachableBlocks(source))
			analyses.Clear(source);
		Optimize("consthoist", scope ConstantHoistingPass());
		Optimize("partially-inline-libcalls", scope PartiallyInlineLibCallsPass());
		Require("post-inline-ee-instrument", scope EntryExitInstrumenterPass(true));
		Require("scalarize-masked-mem-intrin", scope ScalarizeMaskedMemIntrinPass());
		Require("expand-reductions", scope ExpandReductionsPass());
		if (SelectOptimize.IsEnabled(analyses))
			Optimize("select-optimize", scope X86SelectOptimizePass());
		Optimize("interleaved-access", scope X86LoweringPass(=> X86LoweringPass.RunInterleavedAccess));
		Optimize("x86-partial-reduction", scope X86LoweringPass(=> X86LoweringPass.RunPartialReduction));
		Require("indirectbr-expand", scope X86LoweringPass(=> X86LoweringPass.RunIndirectBrExpand));
		if (Triple(source.mModule.mTargetTriple).IsWindows)
			Require("cfguard", scope CFGuardPass(Triple(source.mModule.mTargetTriple).IsX86_64));
		Optimize("codegenprepare", scope X86CodeGenPreparePass());
		let model = machine.mOptions.mExceptionModel;
		// Dwarf EH prepare needs to be run after SjLj prepare. Otherwise, catch info can get misplaced when a selector ends up more than one block removed
		// from the parent invoke(s). This could happen when a landing pad is shared by multiple invokes and is also a target of a normal edge from elsewhere.
		if (model == .SjLj)
			Require("sjlj-eh-prepare", scope SjLjEHPreparePass());
		if (model == .WinEH)
			Require("win-eh-prepare", scope WinEHPreparePass());
		Require("dwarf-eh-prepare", scope DwarfEHPreparePass(level, model));
		Require("callbrprepare", scope CallBrPreparePass());
		// It does nothing for other functions.
		Require("safe-stack", scope X86LoweringPass(=> X86LoweringPass.RunSafeStack));
		// Only 32-bit x86 Windows needs this.
		if (Triple(source.mModule.mTargetTriple).IsWindows && Triple(source.mModule.mTargetTriple).IsX86_32)
			Require("x86-winehstate", scope X86WinEHStatePass());
	}

	/// Runs what follows the translation to generic instructions in GlobalISel. Returns whether no further passes are asked for.
	public static bool FinishGlobalISel(MachineFunction func, TargetMachine machine, AnalysisManager analyses, bool verify)
	{
		let passes = scope MachinePassManager() { mSourceAnalyses = analyses, mVerify = verify };
		X86MachinePasses.Register();
		if (!X86MachinePasses.AddGlobalISel(passes, machine))
			CodeGenError.Fatal(passes.mError);
		passes.Limit(machine);
		if (!passes.Run(func))
			CodeGenError.Fatal(passes.mError);
		return (machine.mPassRange != null) && machine.mPassRange.IsStopped;
	}

	/// Turns a function into machine instructions with virtual registers and hands them to consume. They are gone afterwards unless there is an owner. number tells the symbols of functions apart.
	public static void Run(IRFunction source, MCContext context, TargetMachine machine, AnalysisManager analyses, delegate void(MachineFunction) consume,
		delegate bool(SelectionDAG dag, MachineBasicBlock block) inspector = null, int number = 0,
		MachineModuleInfo owner = null, bool verify = false)
	{
		machine.ResetTargetOptions(source);
		// A second one replaces the first one, which GlobalISel gave up on.
		MachineFunction CreateFunction(X86CodeGenSubtarget subtarget)
		{
			let result = (owner != null) ? owner.Recreate(source) : new MachineFunction(source, context, subtarget);
			result.mNumber = number;
			if ((source.mGC != null) && (result.mGCInfo == null))
				result.mGCInfo = new .();
			return result;
		}

		let subtarget = scope X86CodeGenSubtarget(scope X86Subtarget(source, analyses, machine));
		let features = subtarget.mFeatures;
		let lowering = scope X86TargetLowering(features);
		// This may add blocks, so it comes before the analyses.
		let protector = scope SSPLayoutInfo();
		if (machine.RunsPass("stack-protector"))
			StackProtector.Run(source, lowering, protector);
		if (protector.mHasPrologue)
			analyses.Clear(source);
		if (machine.EnablesGlobalISel)
		{
			let func = CreateFunction(subtarget);
			defer
			{
				if (owner == null)
					delete func;
			}
			if (machine.RunsPass("irtranslator"))
			{
				IRTranslator.Analyses used = default;
				used.mLibrary = analyses.Get<TargetLibraryInfo>(source);
				used.mAssumptions = analyses.Get<AssumptionCache>(source);
				if ((machine.mOptLevel != .None) && !source.HasFnAttribute(.OptimizeNone))
				{
					used.mAliases = analyses.Get<AAResults>(source);
					used.mProbabilities = analyses.Get<BranchProbabilityInfo>(source);
				}
				used.mStackProtector = protector;
				IRTranslator.Run(func, used);
			}
			else if (!machine.mPassRange.IsStopped)
				CodeGenError.Fatal("starting behind the translation to machine code needs machine IR as input");
			let isStopped = FinishGlobalISel(func, machine, analyses, verify);
			if (isStopped || !func.Has(.FailedISel))
			{
				if (!isStopped && !machine.mOptions.mGlobalISelAbort)
					machine.RunsPass("x86-isel");
				consume(func);
				return;
			}
		}
		let func = CreateFunction(subtarget);
		defer
		{
			if (owner == null)
				delete func;
		}
		if (!machine.RunsPass("x86-isel"))
		{
			if (!machine.mPassRange.IsStopped)
				CodeGenError.Fatal("starting behind instruction selection needs machine IR as input");
			consume(func);
			return;
		}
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
