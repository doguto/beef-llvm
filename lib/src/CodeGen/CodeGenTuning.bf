// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the options of passes in llvm/lib/CodeGen and llvm/lib/Target/X86, which are variables in the files of the passes there
using System;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Which dependences between uses and later definitions of physical registers the scheduler after the register allocation removes.
enum AntiDepMode : uint8
{
	case None, Critical, All;
}

/// Settings of code generation that the driver can change to try something. They hold for the whole process, as in upstream.
static class CodeGenTuning
{
	// Passes before instruction selection

	/// Null for the choice of the target.
	public static int? sMemcmpLoadsPerBlock, sMaxLoadsPerMemcmp, sMaxLoadsPerMemcmpForSize;
	public static bool sDisablePrepareBranches, sDisablePrepareRelocates, sDisablePrepareSelects, sDisablePreheaderProtection, sDisableDeletingPHIs, sForceSplitStore;
	public static bool sEnableEqualToLessThan;
	public static int sFrequencyRatioToSkipMerge = 2;
	/// Whether selection adds the checks of the stack protector.
	public static bool sEnableSelectionDAGStackProtector = true;
	public static bool sDisableNoReturnCheck;
	public static bool sSafeStackUsesPointerAddress;

	// Early if-conversion

	public static bool sX86EarlyIfConversion, sStressEarlyIfConversion;
	/// The number of instructions in a side.
	public static int sEarlyIfConversionLimit = 30;

	// Outlining

	public static OutlinerMode sOutlinerMode;
	public static bool sOutlinesFromLinkOnceODR, sOutlinerUsesLeafDescendants = true;
	/// How often it runs again as long as it finds something, and how many bytes an outlined function has to save.
	public static int sOutlinerReruns, sOutlinerThreshold = 1;

	// Register allocation

	/// Leaves only this many registers in each class if it is not 0, to test spilling.
	public static int sMaxRegistersPerClass;
	/// Whether parts of registers are live on their own. No CPU of this target does it by default.
	public static bool sTracksSubRegLiveness;

	// Selection and combination

	/// Exponential functions and logarithms of floats become polynomials that are exact to this many bits, if it is from 1 to 18.
	public static int sLimitFloatPrecision;
	public static int sTokenFactorInlineLimit = 2048;
	/// Null for the choice of the target.
	public static bool? sCombinerUsesAliasAnalysis;
	public static bool sStressesLoadSlicing;
	public static bool sX86PromotesAnyextLoads = true;
	/// Whether instructions sink into the least frequent block rather than into that in the fewest cycles.
	public static bool sSinkUsesFrequencies = true;

	// Block placement

	/// Whether loops are rotated by comparing the costs of all rotations, with a profile or always.
	public static bool sPreciseRotationCost, sForcePreciseRotationCost;
	public static uint32 sMisfetchCost = 1, sJumpCost = 1;
	/// By how many percent an exit may be rarer than another one if it does not change the order of the blocks.
	public static uint32 sExitBlockBias;

	// Output

	public static bool sEmitsJumpTableSizes;
	/// Whether the assembler computes the lengths in exception tables.
	public static bool sUsesLEB128Directives = true;

	// Selection

	/// None for the choice of the target.
	public static SchedPreference sPreRAScheduler;
	public static bool? sIsJumpExpensive;
	public static int sMinJumpTableEntries = 4;
	public static int sJumpTableDensity = 10, sJumpTableDensityForSize = 40;
	public static int sMaxJumpTableSize = uint32.MaxValue;
	/// How probable a case has to be to come first, in percent. Above 100, none does.
	public static int sSwitchPeelThreshold = 66;
	public static bool sEnableReduceLoadStoreWidth = true, sEnableShrinkLoadStore = true;
	public static bool sOptimizeConstantMultiplication = true;
	public static bool sUseFSRMForMemcpy;
	/// In bytes, or null for the choice of the target.
	public static uint64? sLoopAlignment;
	/// Power of two, or null for the choice of the target.
	public static int? sInnermostLoopAlignment;

	// Machine passes

	public static bool sDisablePeephole;
	public static bool? sEnableShrinkWrap;
	public static bool sDisableStackColoring, sStartLifetimeOnFirstUse = true;
	public static bool? sEnableTailMerge;
	public static int sTailMergeThreshold = 150;
	public static int sTailDuplicateSize = 2, sTailDuplicatePredecessors = 16, sTailDuplicateSuccessors = 16;
	public static bool sEnableTailDuplicatePlacement = true;
	public static int? sTailDuplicatePlacementSize;
	/// Block placement by the Ext-TSP model. Its weights are in CodeLayout.
	public static bool sPrintsRegisterUsage;
	public static bool? sEnableExtTSP;
	public static bool sExtTSPForSize, sExtTSPWithoutProfile = true;
	public static uint64 sExtTSPMaxBlocks = uint32.MaxValue;
	/// Power of two.
	public static int sAlignAllBlocks;
	public static bool? sEnablePostRAScheduler, sEnablePostMachineScheduler;
	public static AntiDepMode sAntiDepMode = .Critical;
	/// Whether schedulers know which resources instructions need.
	public static bool sUsesSchedModel = true;
	/// Whether schedulers ask the alias analysis, which no supported target wants.
	public static bool sUsesAliasesForScheduling;
	/// Whether the machine scheduler also does the work of the scheduler for the time after register allocation.
	public static bool sUsesPostMachineScheduler;
	public static MISchedChoice sMachineScheduler;
	public static MISchedDirection sPreRADirection, sPostRADirection;
	public static bool sSchedulesForPressure = true, sAnalyzesCyclicPath = true;
	/// More available units take too long to compare.
	public static int sReadyListLimit = 256;
	public static int sCombinerIncrementalThreshold = 500;
	public static bool sSplitsLiveOutPHIEdges;
	/// How far to look for stores in front of a load that could sink.
	public static int sSinkLoadInstrsPerBlock = 2000, sSinkLoadBlocks = 20;
	/// With more copies of a value that can be computed again, live intervals are updated later.
	public static int sLateRematerializationThreshold = 100;
	/// Intervals with more segments aren't split around regions if their value can be computed again.
	public static int sHugeSizeForSplit = 5000;
	public static bool sEraseEmptyBlocks;
	public static bool sUsesSectionsForPrefix = true, sDetectSourceDrift = true;
	public static String sColdTextPrefix = new .(".text.split.") ~ delete _;
	/// Blocks are cold that are not among those with this share of all counts, in millionths. 0 for the count alone.
	public static int sSplitterCutoff = 999950;
	public static int sSplitterColdCount = 1;
	public static bool sSplitsExceptionCode;
	/// What the address map has besides the addresses.
	public static bool sMapsEntryCount, sMapsFrequencies, sMapsProbabilities, sMapsProfile, sSkipsBlocksInMap, sAsksForProfileInMap;
	public static bool sFixupBWInstructions = true, sUseVZEROUPPER = true, sConvertCMOV = true, sConvertAllCMOV;
	public static bool sDisableCallFrameOptimization, sDisableStoreForwardingBlocks, sDisableLEAOptimization;
	public static bool sUseBasePointer = true;
	public static bool sEnableAPXForRelocation, sDisableNDDHints, sEnableIndirectBranchTracking, sVerifyCFI;
	/// Speculative load hardening for all functions, with fences instead of conditional moves, with fences at calls and returns, through calls, of loads, of
	/// their results and of indirect jumps.
	public static bool sHardensSpeculativeLoads, sSLHUsesFences, sSLHFencesCalls;
	public static bool sSLHIsInterprocedural = true, sSLHHardensLoads = true, sSLHHardensPostLoad = true, sSLHHardensIndirect = true;
	public static bool sEnableSESES, sSESESOneFencePerBlock, sSESESOnlyNonConstant, sSESESOmitBranchFences;
	public static bool sEnableBranchHint;
	public static int sBranchHintThreshold = 50;
	public static int sPartialRegisterUpdateClearance = 64, sUndefRegisterClearance = 128;

	/// Sets what an option stands for. The value is empty if there is none. Returns false if there is no such option or its value is wrong.
	public static bool Set(StringView option, StringView value)
	{
		bool isValid = true;
		bool Flag()
		{
			switch (value)
			{
			case "", "true", "TRUE", "True", "1": return true;
			case "false", "FALSE", "False", "0": return false;
			default:
				isValid = false;
				return false;
			}
		}
		int Number()
		{
			if (int.Parse(value) case .Ok(let number))
				return number;
			isValid = false;
			return 0;
		}
		double Real()
		{
			if (double.Parse(value) case .Ok(let number))
				return number;
			isValid = false;
			return 0;
		}
		switch (option)
		{
		case "memcmp-num-loads-per-block": sMemcmpLoadsPerBlock = Number();
		case "max-loads-per-memcmp": sMaxLoadsPerMemcmp = Number();
		case "max-loads-per-memcmp-opt-size": sMaxLoadsPerMemcmpForSize = Number();
		case "disable-cgp-branch-opts": sDisablePrepareBranches = Flag();
		case "disable-cgp-gc-opts": sDisablePrepareRelocates = Flag();
		case "disable-cgp-select2branch": sDisablePrepareSelects = Flag();
		case "disable-preheader-prot": sDisablePreheaderProtection = Flag();
		case "disable-cgp-delete-phis": sDisableDeletingPHIs = Flag();
		case "force-split-store": sForceSplitStore = Flag();
		case "cgp-icmp-eq2icmp-st": sEnableEqualToLessThan = Flag();
		case "cgp-freq-ratio-to-skip-merge": sFrequencyRatioToSkipMerge = Number();
		case "enable-selectiondag-sp": sEnableSelectionDAGStackProtector = Flag();
		case "disable-check-noreturn-call": sDisableNoReturnCheck = Flag();
		case "safestack-use-pointer-address": sSafeStackUsesPointerAddress = Flag();
		case "pre-RA-sched":
			switch (value)
			{
			case "default": sPreRAScheduler = .None;
			case "source": sPreRAScheduler = .Source;
			case "list-burr": sPreRAScheduler = .RegPressure;
			case "list-hybrid": sPreRAScheduler = .Hybrid;
			case "list-ilp": sPreRAScheduler = .ILP;
			case "vliw-td": sPreRAScheduler = .VLIW;
			case "fast": sPreRAScheduler = .Fast;
			case "linearize": sPreRAScheduler = .Linearize;
			default: return false;
			}
		case "jump-is-expensive": sIsJumpExpensive = Flag();
		case "min-jump-table-entries": sMinJumpTableEntries = Number();
		case "jump-table-density": sJumpTableDensity = Number();
		case "optsize-jump-table-density": sJumpTableDensityForSize = Number();
		case "max-jump-table-size": sMaxJumpTableSize = Number();
		case "switch-peel-threshold": sSwitchPeelThreshold = Number();
		case "combiner-reduce-load-op-store-width": sEnableReduceLoadStoreWidth = Flag();
		case "combiner-shrink-load-replace-store-with-store": sEnableShrinkLoadStore = Flag();
		case "mul-constant-optimization": sOptimizeConstantMultiplication = Flag();
		case "x86-use-fsrm-for-memcpy": sUseFSRMForMemcpy = Flag();
		case "align-loops": sLoopAlignment = (uint64)Number();
		case "x86-experimental-pref-innermost-loop-alignment": sInnermostLoopAlignment = Number();
		case "disable-peephole": sDisablePeephole = Flag();
		case "enable-shrink-wrap": sEnableShrinkWrap = Flag();
		case "no-stack-coloring": sDisableStackColoring = Flag();
		case "stackcoloring-lifetime-start-on-first-use": sStartLifetimeOnFirstUse = Flag();
		case "bbsections-guided-section-prefix": sUsesSectionsForPrefix = Flag();
		case "bbsections-detect-source-drift": sDetectSourceDrift = Flag();
		case "bbsections-cold-text-prefix": sColdTextPrefix.Set(value);
		case "mfs-psi-cutoff": sSplitterCutoff = Number();
		case "mfs-count-threshold": sSplitterColdCount = Number();
		case "mfs-split-ehcode": sSplitsExceptionCode = Flag();
		case "basic-block-address-map-skip-bb-entries": sSkipsBlocksInMap = Flag();
		case "pgo-analysis-map-emit-bb-sections-cfg": sMapsProfile = Flag();
		case "pgo-analysis-map":
			for (let feature in value.Split(','))
			{
				sAsksForProfileInMap = true;
				switch (feature)
				{
				case "none", "all":
					if (value != feature)
						CodeGenError.Fatal("-pgo-anaylsis-map can accept only all or none with no additional values.");
					sMapsEntryCount = sMapsFrequencies = sMapsProbabilities = feature == "all";
				case "func-entry-count": sMapsEntryCount = true;
				case "bb-freq": sMapsFrequencies = true;
				case "br-prob": sMapsProbabilities = true;
				default: return false;
				}
			}
		case "enable-tail-merge": sEnableTailMerge = Flag();
		case "tail-merge-threshold": sTailMergeThreshold = Number();
		case "tail-dup-size": sTailDuplicateSize = Number();
		case "tail-dup-pred-size": sTailDuplicatePredecessors = Number();
		case "tail-dup-succ-size": sTailDuplicateSuccessors = Number();
		case "enable-ext-tsp-block-placement": sEnableExtTSP = Flag();
		case "apply-ext-tsp-for-size": sExtTSPForSize = Flag();
		case "ext-tsp-apply-without-profile": sExtTSPWithoutProfile = Flag();
		case "ext-tsp-block-placement-max-blocks": sExtTSPMaxBlocks = (.)Number();
		case "ext-tsp-max-chain-size": CodeLayout.sMaxChainSize = Number();
		case "ext-tsp-chain-split-threshold": CodeLayout.sChainSplitThreshold = Number();
		case "ext-tsp-forward-distance": CodeLayout.sForwardDistance = (.)Number();
		case "ext-tsp-backward-distance": CodeLayout.sBackwardDistance = (.)Number();
		case "ext-tsp-max-merge-density-ratio": CodeLayout.sMaxMergeDensityRatio = Real();
		case "ext-tsp-forward-weight-cond": CodeLayout.sForwardWeightCond = Real();
		case "ext-tsp-forward-weight-uncond": CodeLayout.sForwardWeightUncond = Real();
		case "ext-tsp-backward-weight-cond": CodeLayout.sBackwardWeightCond = Real();
		case "ext-tsp-backward-weight-uncond": CodeLayout.sBackwardWeightUncond = Real();
		case "ext-tsp-fallthrough-weight-cond": CodeLayout.sFallthroughWeightCond = Real();
		case "ext-tsp-fallthrough-weight-uncond": CodeLayout.sFallthroughWeightUncond = Real();
		case "enable-fs-discriminator": Discriminators.sIsFlowSensitive = Flag();
		case "improved-fs-discriminator": MIRFSDiscriminator.sIsImproved = Flag();
		case "force-pgso": ProfileSummaryInfo.sForcesSize = Flag();
		case "pgso": ProfileSummaryInfo.sEnableSize = Flag();
		case "pgso-lwss-only": ProfileSummaryInfo.sSizeNeedsLargeWorkingSet = Flag();
		case "pgso-cold-code-only": ProfileSummaryInfo.sSizeOnlyColdCode = Flag();
		case "profile-summary-huge-working-set-size-threshold": ProfileSummaryInfo.sHugeWorkingSet = (.)Number();
		case "profile-summary-large-working-set-size-threshold": ProfileSummaryInfo.sLargeWorkingSet = (.)Number();
		case "profile-summary-cutoff-hot": ProfileSummaryInfo.sCutoffHot = (.)Number();
		case "profile-summary-cutoff-cold": ProfileSummaryInfo.sCutoffCold = (.)Number();
		case "profile-summary-hot-count": ProfileSummaryInfo.sHotCount = (uint64)Number();
		case "profile-summary-cold-count": ProfileSummaryInfo.sColdCount = (uint64)Number();
		case "use-iterative-bfi-inference": IterativeBlockFrequencyOptions.sIsUsed = Flag();
		case "profile-isfs": BeefLLVM.ProfileData.SampleProfileReader.sIsFS = Flag();
		case "fs-profile-file": MIRProfileLoader.sFile.Set(value);
		case "fs-remapping-file": MIRProfileLoader.sRemapFile.Set(value);
		case "disable-ra-fsprofile-loader": MIRProfileLoader.sSkipsAllocation = Flag();
		case "disable-layout-fsprofile-loader": MIRProfileLoader.sSkipsLayout = Flag();
		case "show-fs-branchprob": MIRProfileLoader.sShows = Flag();
		case "fs-profile-debug-prob-diff-threshold": MIRProfileLoader.sShownPercent = Number();
		case "fs-profile-debug-bw-threshold": MIRProfileLoader.sShownWeight = Number();
		// Checks of upstream in builds with assertions, or settings of other targets
		case "check-bfi-unknown-block-queries", "arm-atomic-cfg-tidy": Flag();
		case "print-regusage": sPrintsRegisterUsage = Flag();
		case "tail-dup-placement": sEnableTailDuplicatePlacement = Flag();
		case "tail-dup-placement-threshold": sTailDuplicatePlacementSize = Number();
		case "align-all-blocks": sAlignAllBlocks = Number();
		case "post-RA-scheduler": sEnablePostRAScheduler = Flag();
		case "schedmodel": sUsesSchedModel = Flag();
		case "enable-aa-sched-mi": sUsesAliasesForScheduling = Flag();
		case "break-anti-dependencies":
			switch (value)
			{
			case "critical": sAntiDepMode = .Critical;
			case "none": sAntiDepMode = .None;
			case "all": sAntiDepMode = .All;
			default: return false;
			}
		case "use-leb128-directives": sUsesLEB128Directives = Flag();
		case "precise-rotation-cost": sPreciseRotationCost = Flag();
		case "force-precise-rotation-cost": sForcePreciseRotationCost = Flag();
		case "enable-machine-outliner":
			switch (value)
			{
			case "always", "": sOutlinerMode = .Always;
			case "optimistic-pgo": sOutlinerMode = .OptimisticPGO;
			case "conservative-pgo": sOutlinerMode = .ConservativePGO;
			case "never": sOutlinerMode = .Never;
			default: return false;
			}
		case "enable-linkonceodr-outlining": sOutlinesFromLinkOnceODR = Flag();
		case "machine-outliner-reruns": sOutlinerReruns = Number();
		case "outliner-benefit-threshold": sOutlinerThreshold = Number();
		case "outliner-leaf-descendants": sOutlinerUsesLeafDescendants = Flag();
		case "x86-early-ifcvt": sX86EarlyIfConversion = Flag();
		case "stress-early-ifcvt": sStressEarlyIfConversion = Flag();
		case "early-ifcvt-limit": sEarlyIfConversionLimit = Number();
		case "stress-regalloc": sMaxRegistersPerClass = Number();
		case "enable-subreg-liveness": sTracksSubRegLiveness = Flag();
		case "limit-float-precision": sLimitFloatPrecision = Number();
		case "combiner-tokenfactor-inline-limit": sTokenFactorInlineLimit = Number();
		case "combiner-global-alias-analysis": sCombinerUsesAliasAnalysis = Flag();
		case "combiner-stress-load-slicing": sStressesLoadSlicing = Flag();
		case "x86-promote-anyext-load": sX86PromotesAnyextLoads = Flag();
		case "machine-sink-bfi": sSinkUsesFrequencies = Flag();
		case "emit-jump-table-sizes-section": sEmitsJumpTableSizes = Flag();
		case "misfetch-cost": sMisfetchCost = (uint32)Number();
		case "jump-inst-cost": sJumpCost = (uint32)Number();
		case "block-placement-exit-block-bias": sExitBlockBias = (uint32)Number();
		case "enable-post-misched": sEnablePostMachineScheduler = Flag();
		case "misched-postra": sUsesPostMachineScheduler = Flag();
		case "misched":
			switch (value)
			{
			case "default", "converge": sMachineScheduler = .Default;
			case "ilpmax": sMachineScheduler = .ILPMax;
			case "ilpmin": sMachineScheduler = .ILPMin;
			default: return false;
			}
		case "misched-prera-direction", "misched-postra-direction":
			MISchedDirection direction;
			switch (value)
			{
			case "topdown": direction = .TopDown;
			case "bottomup": direction = .BottomUp;
			case "bidirectional": direction = .Bidirectional;
			default: return false;
			}
			if (option.Contains("prera"))
				sPreRADirection = direction;
			else
				sPostRADirection = direction;
		case "misched-regpressure": sSchedulesForPressure = Flag();
		case "misched-cyclicpath": sAnalyzesCyclicPath = Flag();
		case "misched-limit": sReadyListLimit = Number();
		case "machine-combiner-inc-threshold": sCombinerIncrementalThreshold = Number();
		case "no-phi-elim-live-out-early-exit": sSplitsLiveOutPHIEdges = Flag();
		case "machine-sink-load-instrs-threshold": sSinkLoadInstrsPerBlock = Number();
		case "machine-sink-load-blocks-threshold": sSinkLoadBlocks = Number();
		case "late-remat-update-threshold": sLateRematerializationThreshold = Number();
		case "huge-size-for-split": sHugeSizeForSplit = Number();
		case "gc-empty-basic-blocks": sEraseEmptyBlocks = Flag();
		case "fixup-byte-word-insts": sFixupBWInstructions = Flag();
		case "x86-use-vzeroupper": sUseVZEROUPPER = Flag();
		case "verify-cfiinstrs": sVerifyCFI = Flag();
		case "x86-indirect-branch-tracking": sEnableIndirectBranchTracking = Flag();
		case "x86-enable-apx-for-relocation": sEnableAPXForRelocation = Flag();
		case "x86-disable-regalloc-hints-for-ndd": sDisableNDDHints = Flag();
		case "x86-cmov-converter": sConvertCMOV = Flag();
		case "x86-cmov-converter-force-all": sConvertAllCMOV = Flag();
		case "no-x86-call-frame-opt": sDisableCallFrameOptimization = Flag();
		case "x86-disable-avoid-SFB": sDisableStoreForwardingBlocks = Flag();
		case "disable-x86-lea-opt": sDisableLEAOptimization = Flag();
		case "x86-use-base-pointer": sUseBasePointer = Flag();
		case "x86-speculative-load-hardening": sHardensSpeculativeLoads = Flag();
		case "x86-slh-lfence": sSLHUsesFences = Flag();
		case "x86-slh-post-load": sSLHHardensPostLoad = Flag();
		case "x86-slh-fence-call-and-ret": sSLHFencesCalls = Flag();
		case "x86-slh-ip": sSLHIsInterprocedural = Flag();
		case "x86-slh-loads": sSLHHardensLoads = Flag();
		case "x86-slh-indirect": sSLHHardensIndirect = Flag();
		case "x86-seses-enable-without-lvi-cfi": sEnableSESES = Flag();
		case "x86-seses-one-lfence-per-bb": sSESESOneFencePerBlock = Flag();
		case "x86-seses-only-lfence-non-const": sSESESOnlyNonConstant = Flag();
		case "x86-seses-omit-branch-lfences": sSESESOmitBranchFences = Flag();
		case "enable-branch-hint": sEnableBranchHint = Flag();
		case "branch-hint-probability-threshold": sBranchHintThreshold = Number();
		case "partial-reg-update-clearance": sPartialRegisterUpdateClearance = Number();
		case "undef-reg-clearance": sUndefRegisterClearance = Number();
		default: return FlowFunction.ParseOption(option, value);
		}
		return isValid;
	}
}
