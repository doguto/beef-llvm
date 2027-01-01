// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86.h
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// The machine passes that only exist for X86.
static class X86MachinePasses
{
	/// All passes that upstream runs at -O2 between instruction selection and the assembly printer, except those that do nothing for programs for Linux and
	/// functions that do not ask for special protection. For -run-pass.
	const String cPipelineName = "x86-machine-passes";
	const String cBeforeAllocation = "x86-missing-passes x86-local-dynamic-tls-cleanup x86-global-base-reg x86-argument-stack-rebase finalize-isel x86-domain-reassignment early-tailduplication opt-phis stack-coloring" +
		" dead-mi-elimination early-ifcvt machine-combiner x86-cmov-conversion early-machinelicm machine-cse machine-sink peephole-opt dead-mi-elimination optional-reg-usage-propagation lrshrink" +
		" x86-fixup-setcc x86-optimize-leas x86-cf-opt x86-avoid-sfb x86-suppress-apx-for-relocation x86-slh x86-flags-copy-lowering x86-dyn-alloca-expander tilepreconfig";
	const String cAllocation = " optional-fs-discriminators1 machine-loops init-undef processimpdefs unreachable-mbb-elimination livevars" +
		" phi-node-elimination twoaddressinstruction register-coalescer machine-scheduler greedy<tile-reg> x86-tile-config greedy virtregrewriter stack-slot-coloring machine-cp machinelicm";
	const String cAfterAllocation = " x86-lower-tile-copy x86-fp-stackifier removeredundantdebugvalues fixup-statepoint-caller-saved postra-machine-sink shrink-wrap prologepilog machine-latecleanup branch-folder tailduplication machine-cp postrapseudos" +
		" x86-expand-pseudo kcfi optional-implicit-null-checks post-RA-sched gc-analysis optional-fs-discriminators2 block-placement fentry-insert xray-instrumentation patchable-function x86-execution-domain-fix break-false-deps x86-indirect-branch-tracking x86-vzeroupper" +
		" x86-fixup-bw-insts x86-pad-short-functions x86-fixup-leas x86-fixup-inst-tuning x86-fixup-vector-constants x86-compress-evex x86-insert-wait" +
		" optional-reg-usage-collector remove-loads-into-fake-uses stackmap-liveness livedebugvalues optional-outliner optional-gc-empty-basic-blocks optional-fs-discriminators4 block-sections x86-seses x86-indirect-thunks x86-return-thunks cfi-instr-inserter x86-lvi-ret pseudo-probe-inserter unpack-mi-bundles";

	/// The same for -O0.
	const String cFastPipelineName = "x86-machine-passes-O0";
	const String cBeforeFastAllocation = "x86-missing-passes x86-global-base-reg x86-argument-stack-rebase finalize-isel optional-reg-usage-propagation x86-suppress-apx-for-relocation x86-slh x86-flags-copy-lowering x86-dyn-alloca-expander x86-fast-pre-tile-config";
	const String cFastAllocation = " optional-fs-discriminators1 phi-node-elimination twoaddressinstruction regallocfast x86-fast-tile-config";
	const String cAfterFastAllocation = " x86-lower-tile-copy x86-fp-stackifier removeredundantdebugvalues fixup-statepoint-caller-saved prologepilog postrapseudos x86-expand-pseudo kcfi gc-analysis fentry-insert xray-instrumentation patchable-function" +
		" x86-indirect-branch-tracking x86-vzeroupper x86-compress-evex x86-insert-wait optional-reg-usage-collector remove-loads-into-fake-uses stackmap-liveness livedebugvalues optional-gc-empty-basic-blocks optional-fs-discriminators4 block-sections x86-seses x86-indirect-thunks x86-return-thunks cfi-instr-inserter" +
		" x86-lvi-ret pseudo-probe-inserter unpack-mi-bundles";

	/// All passes that run between instruction selection and the assembly printer.
	public static bool AddPipeline(MachinePassManager manager, TargetMachine machine)
	{
		let isFast = machine.mOptLevel == .None;
		let optimizesAllocation = machine.mOptions.mOptimizeRegisterAllocation ?? !isFast;
		for (let part in scope String[](isFast ? cBeforeFastAllocation : cBeforeAllocation, optimizesAllocation ? cAllocation : cFastAllocation, isFast ? cAfterFastAllocation : cAfterAllocation))
		{
			for (let pass in part.Split(' ', .RemoveEmptyEntries))
			{
				var name = pass;
				if (name == "block-sections")
				{
					AddBlockSections(manager, machine.mOptions);
					continue;
				}
				if (name == "optional-outliner")
				{
					if ((CodeGenTuning.sOutlinerMode == .Default) || (CodeGenTuning.sOutlinerMode == .Never))
						continue;
					name = MachinePassManager.cOutliner;
				}
				if (name.StartsWith("optional-fs-discriminators") && !Discriminators.sIsFlowSensitive)
					continue;
				if (name.StartsWith("optional-reg-usage"))
				{
					if (!machine.mOptions.mEnableIPRA)
						continue;
					name = (name == "optional-reg-usage-collector") ? "RegUsageInfoCollector" : "reg-usage-propagation";
				}
				if ((name == "post-RA-sched") && CodeGenTuning.sUsesPostMachineScheduler)
					name = "postmisched";
				let allocator = machine.mOptions.mRegisterAllocator;
				if (!allocator.IsEmpty)
				{
					// Don't support tile RA when RA is specified by command line "-regalloc".
					if ((name == "greedy<tile-reg>") || (name == "x86-tile-config"))
						continue;
					if (name == "greedy")
						name = allocator;
				}
				if (!manager.Add(name))
					return false;
				if (MIRProfileLoader.sFile.IsEmpty)
					continue;
				if ((name == "optional-fs-discriminators1") && !MIRProfileLoader.sSkipsAllocation)
					manager.Add("fs-profile-loader1");
				if ((name == "optional-fs-discriminators2") && !MIRProfileLoader.sSkipsLayout)
					manager.Add("fs-profile-loader2");
			}
		}
		return true;
	}

	/// Adds the passes of GlobalISel behind the translation of the IR.
	public static bool AddGlobalISel(MachinePassManager manager, TargetMachine machine)
	{
		if ((machine.mOptLevel != .None) && !manager.Add("x86-prelegalizer-combiner"))
			return false;
		return manager.Add("legalizer") && manager.Add("regbankselect") && manager.Add("instruction-select") && manager.Add("resetmachinefunction");
	}

	static void AddBlockSections(MachinePassManager manager, TargetOptions options)
	{
		if ((options.mSplitsFunctions || options.mPartitionsStaticData) && !MIRProfileLoader.sFile.IsEmpty)
		{
			if (Discriminators.sIsFlowSensitive)
				manager.Add("fs-profile-loader4");
			else
				Console.Error.WriteLine("warning: Using AutoFDO without FSDiscriminator for MFS may regress performance.");
		}
		if (options.mSplitsFunctions)
			manager.Add("machine-function-splitter");
		if (options.mPartitionsStaticData)
			manager.Add("static-data-splitter");
		if (options.mBlockSections == .List)
		{
			manager.Add("bb-path-cloning");
			manager.Add("insert-code-prefetch");
		}
		if ((options.mBlockSections != .None) || options.mBlockAddressMap)
			manager.Add("bbsections-prepare");
	}

	/// Tiles get registers first, since the instructions that store their shapes need registers too.
	static void RunTileAllocation(MachineFunction func, MachinePassManager manager) =>
		RegAllocGreedy.Run(func, manager, func.mRegisterInfo.GetRegClass(X86RegClass.TILE));

	/// Makes them known by their names.
	public static void Register()
	{
		MachinePassManager.Register("x86-prelegalizer-combiner", (func, manager) => { X86PreLegalizerCombiner.Run(func); }, .CFG);
		MachinePassManager.Register("x86-missing-passes", => X86MissingPasses.Run, .All);
		MachinePassManager.Register("x86-suppress-apx-for-relocation", => X86SuppressAPXForReloc.Run, .CFG);
		MachinePassManager.Register("x86-fixup-setcc", => X86FixupSetCC.Run, .CFG);
		MachinePassManager.Register("x86-execution-domain-fix",
			(func, manager) => ExecutionDomainFix.Run(func, func.mRegisterInfo.GetRegClass(X86RegClass.VR128X)), .All);
		MachinePassManager.Register("x86-indirect-branch-tracking", => X86IndirectBranchTracking.Run, .CFG);
		MachinePassManager.Register("x86-vzeroupper", => X86VZeroUpper.Run, .CFG);
		MachinePassManager.Register("x86-fixup-bw-insts", => X86FixupBWInsts.Run, .CFG);
		MachinePassManager.Register("x86-pad-short-functions", => X86PadShortFunction.Run, .CFG);
		MachinePassManager.Register("x86-fixup-leas", => X86FixupLEAs.Run, .CFG);
		MachinePassManager.Register("x86-fixup-inst-tuning", => X86FixupInstTuning.Run, .CFG);
		MachinePassManager.Register("x86-fixup-vector-constants", => X86FixupVectorConstants.Run, .CFG);
		MachinePassManager.Register("x86-compress-evex", => X86CompressEVEX.Run, .CFG);
		MachinePassManager.Register("x86-insert-wait", => X86InsertWait.Run, .CFG);
		MachinePassManager.Register("x86-return-thunks", => X86ReturnThunks.Run, .CFG);
		MachinePassManager.Register("x86-cmov-conversion", => X86CmovConversion.Run, .None);
		MachinePassManager.Register("x86-optimize-leas", => X86OptimizeLEAs.Run, .CFG);
		MachinePassManager.Register("x86-avoid-sfb", => X86AvoidStoreForwardingBlocks.Run, .CFG);
		// Upstream has no names for these, which need what instruction selection has noted for the function.
		MachinePassManager.Register("x86-local-dynamic-tls-cleanup", => X86CleanupLocalDynamicTLS.Run, .CFG);
		MachinePassManager.Register("x86-global-base-reg", => X86GlobalBaseReg.Run, .CFG);
		MachinePassManager.Register("x86-argument-stack-rebase", => X86ArgumentStackSlotRebase.Run, .CFG);
		MachinePassManager.Register("x86-domain-reassignment", => X86DomainReassignment.Run, .CFG);
		MachinePassManager.Register("x86-cf-opt", => X86CallFrameOptimization.Run, .None);
		MachinePassManager.Register("x86-dyn-alloca-expander", => X86DynAllocaExpander.Run, .CFG);
		MachinePassManager.Register("tilepreconfig", => X86PreTileConfig.Run, .CFG);
		MachinePassManager.Register("greedy<tile-reg>", => RunTileAllocation, .CFG | .SlotIndexes | .LiveIntervals | .RegAllocation | .LiveStacks);
		MachinePassManager.Register("x86-tile-config", => X86TileConfig.Run, .CFG | .SlotIndexes | .LiveIntervals | .RegAllocation | .LiveStacks);
		MachinePassManager.Register("x86-lower-tile-copy", => X86LowerTileCopy.Run, .CFG);
		MachinePassManager.Register("x86-fast-pre-tile-config", => X86FastPreTileConfig.Run, .CFG);
		MachinePassManager.Register("x86-fast-tile-config", => X86TileConfig.RunFast, .CFG);
		MachinePassManager.Register("x86-slh", => X86SpeculativeLoadHardening.Run, .None);
		MachinePassManager.Register("x86-flags-copy-lowering", => X86FlagsCopyLowering.Run, .None);
		MachinePassManager.Register("x86-fp-stackifier", => X86FloatingPoint.Run, .CFG);
		MachinePassManager.Register("x86-expand-pseudo", => X86ExpandPseudo.Run, .None);
		MachinePassManager.Register("kcfi", => KCFI.Run, .CFG);
		MachinePassManager.Register("pseudo-probe-inserter", => PseudoProbeInserter.Run, .All);
		MachinePassManager.Register("unpack-mi-bundles", => KCFI.Unpack, .CFG);
		MachinePassManager.Register("x86-seses", => X86SpeculativeExecutionSideEffectSuppression.Run, .CFG);
		MachinePassManager.Register("x86-indirect-thunks", => X86IndirectThunks.Run, .None);
		MachinePassManager.Register("x86-lvi-ret", => X86LoadValueInjectionRetHardening.Run, .CFG);
		// AddPipeline puts the passes that options ask for here. The pipelines by name have none.
		MachinePassManager.Register("block-sections", (func, manager) => {}, .All);
		MachinePassManager.Register("optional-outliner", (func, manager) => {}, .All);
		// Upstream has one name for all three. Each has bits of its own in the discriminators.
		MachinePassManager.Register("optional-fs-discriminators1", (func, manager) => MIRFSDiscriminator.Run(func, 1), .CFG);
		MachinePassManager.Register("optional-fs-discriminators2", (func, manager) => MIRFSDiscriminator.Run(func, 2), .CFG);
		MachinePassManager.Register("optional-fs-discriminators4", (func, manager) => MIRFSDiscriminator.Run(func, 4), .CFG);
		MachinePassManager.Register("fs-profile-loader1", (func, manager) => MIRProfileLoader.Run(func, manager, 1), .All);
		MachinePassManager.Register("fs-profile-loader2", (func, manager) => MIRProfileLoader.Run(func, manager, 2), .All);
		MachinePassManager.Register("fs-profile-loader4", (func, manager) => MIRProfileLoader.Run(func, manager, 4), .All);
		MachinePassManager.Register("optional-reg-usage-propagation", (func, manager) => {}, .All);
		MachinePassManager.Register("optional-reg-usage-collector", (func, manager) => {}, .All);
		MachinePassManager.RegisterPipeline(cPipelineName, cBeforeAllocation + cAllocation + cAfterAllocation);
		MachinePassManager.RegisterPipeline(cFastPipelineName, cBeforeFastAllocation + cFastAllocation + cAfterFastAllocation);
	}
}
