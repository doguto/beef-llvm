// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/CodeGen/TargetPassConfig.cpp and llvm/tools/llc/llc.cpp that run machine passes by name
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// What is known about a function besides its code.
enum MachineAnalyses : uint32
{
	case None = 0;
	case Dominators = 1;
	case PostDominators = 2;
	case Loops = 4;
	case LiveVariables = 8;
	case SlotIndexes = 16;
	case LiveIntervals = 32;
	case BlockFrequencies = 64;
	case RegAllocation = 128;
	case LiveStacks = 256;

	/// What only depends on blocks and the edges between them.
	public const MachineAnalyses CFG = Dominators | PostDominators | Loops | BlockFrequencies;
	public const MachineAnalyses All = CFG | LiveVariables | SlotIndexes | LiveIntervals | RegAllocation | LiveStacks;
}

/// Machine passes in the order in which they run, and what they share.
class MachinePassManager
{
	/// Errors go to manager.mError.
	public function void Pass(MachineFunction func, MachinePassManager manager);

	static Dictionary<StringView, (Pass mPass, MachineAnalyses mPreserved)> sPasses = new .() ~ delete _;
	static Dictionary<StringView, StringView> sPipelines = new .() ~ delete _;

	List<(StringView mName, Pass mPass, MachineAnalyses mPreserved)> mPasses = new .() ~ delete _;
	MachineFunction mFunc;

	/// What passes have found out about the function, or null.
	public MachineDominatorTree mDominators ~ delete _;
	public MachinePostDominatorTree mPostDominators ~ delete _;
	public MachineLoopInfo mLoops ~ delete _;
	public MachineBlockFrequencyInfo mFrequencies ~ delete _;
	public LiveVariables mLiveVariables ~ delete _;
	public SlotIndexes mSlotIndexes ~ delete _;
	public LiveIntervals mLiveIntervals ~ delete _;
	public RegAllocation mAllocation ~ delete _;
	public LiveStacks mStacks ~ delete _;

	/// Analyses of the function that the machine code comes from. Belongs to the owner of this.
	public AnalysisManager mSourceAnalyses;

	public String mError = new .() ~ delete _;
	/// What passes that print something have printed.
	public String mOutput = new .() ~ delete _;
	/// Whether there is a pass that prints something.
	public bool mPrints;
	/// Whether to check the machine code after each pass.
	public bool mVerify;

	static this()
	{
		Register("legalizer", (func, manager) => { Legalizer.Run(func); }, .None);
		Register("regbankselect", (func, manager) => { RegBankSelect.Run(func); }, .None);
		Register("instruction-select", (func, manager) => { InstructionSelect.Run(func); }, .None);
		Register("resetmachinefunction", => ResetMachineFunction, .None);
		Register("finalize-isel", => FinalizeISel.Run, .None);
		Register("opt-phis", => OptimizePHIs.Run, .CFG);
		Register("lrshrink", => LiveRangeShrink.Run, .CFG);
		Register("dead-mi-elimination", => DeadMachineInstructionElim.Run, .CFG);
		Register("early-tailduplication", => TailDuplicator.RunEarly, .None);
		Register("tailduplication", => TailDuplicator.RunLate, .None);
		Register("stack-coloring", => StackColoring.Run, .CFG);
		Register("machine-cse", => MachineCSE.Run, .CFG);
		Register("early-machinelicm", => MachineLICM.RunEarly, .Loops);
		Register("machinelicm", => MachineLICM.RunLate, .Loops);
		Register("machine-sink", => MachineSink.Run, .Loops);
		Register("postra-machine-sink", => PostRAMachineSink.Run, .CFG);
		Register("peephole-opt", => PeepholeOptimizer.Run, .CFG);
		Register("processimpdefs", => ProcessImplicitDefs.Run, .CFG);
		Register("unreachable-mbb-elimination", => UnreachableMachineBlockElim.Run, .CFG);
		Register("init-undef", => InitUndef.Run, .CFG);
		Register("livevars", => RunLiveVariables, .All);
		Register("phi-node-elimination", => PHIElimination.Run, .All);
		Register("gc-empty-basic-blocks", => GCEmptyBasicBlocks.Run, .None);
		Register("optional-gc-empty-basic-blocks", => GCEmptyBasicBlocks.RunIfEnabled, .None);
		Register("twoaddressinstruction", => TwoAddressInstructionPass.Run, .All);
		Register("register-coalescer", => RegisterCoalescer.Run, .CFG | .SlotIndexes | .LiveIntervals);
		Register("machine-scheduler", => MachineScheduler.Run, .CFG | .SlotIndexes | .LiveIntervals);
		Register("regallocfast", => RegAllocFast.Run, .CFG);
		Register("regallocbasic", => RegAllocBasic.Run, .CFG | .SlotIndexes | .LiveIntervals | .RegAllocation | .LiveStacks);
		Register("greedy", => RegAllocGreedy.Run, .CFG | .SlotIndexes | .LiveIntervals | .RegAllocation | .LiveStacks);
		Register("virtregrewriter", => VirtRegRewriter.Run, .CFG | .SlotIndexes | .LiveIntervals | .LiveStacks);
		Register("stack-slot-coloring", => StackSlotColoring.Run, .CFG | .SlotIndexes | .LiveIntervals);
		Register("machine-latecleanup", => MachineLateInstrsCleanup.Run, .CFG);
		Register("fentry-insert", => FunctionEntryPasses.InsertFEntry, .CFG);
		Register("xray-instrumentation", => XRayInstrumentation.Run, .CFG);
		Register("patchable-function", => FunctionEntryPasses.InsertPatchable, .CFG);
		Register("fixup-statepoint-caller-saved", => FixupStatepointCallerSaved.Run, .CFG);
		Register("gc-analysis", => GCMachineCodeAnalysis.Run, .All);
		Register("stackmap-liveness", => StackMapLiveness.Run, .All);
		Register("static-data-splitter", => StaticDataSplitter.Run, .All);
		Register("machine-function-splitter", => MachineFunctionSplitter.Run, .None);
		Register("bb-path-cloning", => BasicBlockPathCloning.Run, .None);
		Register("insert-code-prefetch", => BasicBlockSections.RunInsertPrefetch, .All);
		Register("bbsections-prepare", => BasicBlockSections.Run, .None);
		Register("machine-cp", => MachineCopyPropagation.Run, .CFG);
		Register("shrink-wrap", => ShrinkWrap.Run, .None);
		Register("prologepilog", => PrologEpilogInserter.Run, .None);
		Register("branch-folder", => BranchFolder.Run, .None);
		Register("implicit-null-checks", => ImplicitNullChecks.Run, .None);
		Register("optional-implicit-null-checks", => ImplicitNullChecks.RunIfEnabled, .None);
		Register("post-RA-sched", => PostRASchedulerList.Run, .CFG);
		Register("postmisched", => MachineScheduler.RunPostRA, .CFG);
		Register("break-false-deps", => BreakFalseDeps.Run, .CFG);
		Register("block-placement", => MachineBlockPlacement.Run, .None);
		Register("cfi-instr-inserter", => CFIInstrInserter.Run, .All);
		Register("removeredundantdebugvalues", (func, manager) => { RemoveRedundantDebugValues.Run(func); }, .CFG);
		Register("remove-loads-into-fake-uses", (func, manager) => { RemoveLoadsIntoFakeUses.Run(func); }, .CFG);
		Register("reg-usage-propagation", => RegisterUsageInfo.Propagate, .All);
		Register("RegUsageInfoCollector", => RegisterUsageInfo.Collect, .All);
		Register("livedebugvalues", (func, manager) => { LiveDebugValues.LiveDebugValues.Run(func); }, .CFG);
		Register(cOutliner, (func, manager) => manager.mError.Append("the outliner cannot run on a single function"), .All);
		Register("early-ifcvt", => EarlyIfConversion.Run, .CFG);
		Register("machine-combiner", => MachineCombiner.Run, .CFG);
		Register("postrapseudos", => ExpandPostRAPseudos.Run, .CFG);
		Register("slotindexes", (func, manager) => { let indexes = manager.Indexes; }, .All);
		Register("liveintervals", (func, manager) => { let intervals = manager.Intervals; }, .All);
		Register("print<live-intervals>", (func, manager) => manager.mOutput.AppendF($"Live intervals for machine function: {func.mSource.mName}:\n{manager.Intervals}"), .All);
		Register("machine-block-freq", (func, manager) => { let frequencies = manager.Frequencies; }, .All);
		Register("print<machine-block-freq>",
			(func, manager) => manager.mOutput.AppendF($"Machine block frequency for machine function: {func.mSource.mName}\n{manager.Frequencies}"), .All);
		Register("machinedomtree", (func, manager) => { let tree = manager.Dominators; }, .All);
		Register("machinepostdomtree", (func, manager) => { let tree = manager.PostDominators; }, .All);
		Register("machine-loops", (func, manager) => { let tree = manager.Loops; }, .All);
	}

	/// Adds a pass with the name for -run-pass, and says what is still right after it.
	public static void Register(StringView name, Pass pass, MachineAnalyses preserved) => sPasses[name] = (pass, preserved);

	/// Adds a name for several passes, whose names are separated by spaces.
	public static void RegisterPipeline(StringView name, StringView passes) => sPipelines[name] = passes;

	/// Adds a pass by the name it has in -run-pass.
	public bool Add(StringView name)
	{
		// The new pass manager calls some passes differently.
		switch (name)
		{
		case "process-imp-defs": return Add("processimpdefs");
		case "two-address-instruction": return Add("twoaddressinstruction");
		case "virt-reg-rewriter": return Add("virtregrewriter");
		case "prolog-epilog": return Add("prologepilog");
		default:
		}
		if (sPipelines.TryGetValue(name, let passes))
		{
			for (let pass in passes.Split(' '))
			{
				if (!Add(pass))
					return false;
			}
			return true;
		}
		// Does nothing, so that input is just read and printed.
		if (name == "none")
			return true;
		if (!(sPasses.TryGet(name, let known, let found)))
		{
			mError.AppendF($"machine pass '{name}' is not supported yet");
			return false;
		}
		mPasses.Add((known, found.mPass, found.mPreserved));
		mPrints |= known.StartsWith("print<");
		return true;
	}

	/// It works on all functions at once, so others have to split the pipeline there.
	public const String cOutliner = "machine-outliner";

	/// Moves the passes behind the outliner into another manager, and removes the outliner. Tells whether it should run, or returns null if there is none.
	public bool? SplitAtOutliner(MachinePassManager rest)
	{
		for (int i < mPasses.Count)
		{
			if (mPasses[i].mName != cOutliner)
				continue;
			let runs = mPasses[i].mPass != null;
			for (int j = i + 1; j < mPasses.Count; j++)
				rest.mPasses.Add(mPasses[j]);
			mPasses.RemoveRange(i, mPasses.Count - i);
			rest.mSourceAnalyses = mSourceAnalyses;
			rest.mVerify = mVerify;
			return runs;
		}
		return null;
	}

	public void ClearPasses() => mPasses.Clear();

	/// Takes over the passes of another manager.
	public void CopyPasses(MachinePassManager other)
	{
		mPasses.AddRange(other.mPasses);
		mSourceAnalyses = other.mSourceAnalyses;
		mVerify = other.mVerify;
	}

	/// One for each pass that gives instructions discriminators
	public MIRProfileLoader[] mProfileLoaders = new .[5] ~ DeleteContainerAndItems!(_);

	/// Passes of which upstream has several with one name
	public static StringView GetCommonName(StringView name) =>
		name.StartsWith("optional-fs-discriminators") ? "mirfs-discriminators" : name.StartsWith("fs-profile-loader") ? "fs-profile-loader" : name;

	/// Removes passes that do not run.
	public void Limit(TargetMachine machine)
	{
		for (int i = 0; i < mPasses.Count;)
		{
			if (machine.RunsPass(GetCommonName(mPasses[i].mName)))
				i++;
			// It stays the border between two parts.
			else if (mPasses[i].mName == cOutliner)
				mPasses[i++].mPass = null;
			else
				mPasses.RemoveAt(i);
		}
	}

	public bool Contains(StringView name)
	{
		for (let pass in mPasses)
		{
			if (pass.mName == name)
				return true;
		}
		return false;
	}

	/// Runs all passes on a function before the next function starts.
	public bool Run(MachineFunction func)
	{
		mFunc = func;
		defer Forget(.All);
		// Don't run the verifier before the pseudo instructions emitted by ISel are expanded.
		bool canVerify = !Contains("finalize-isel");
		for (let (name, pass, preserved) in mPasses)
		{
			MachinePassPrinting.Print(func, GetCommonName(name), true, mSlotIndexes);
			pass(func, this);
			Forget(~preserved);
			if (!mError.IsEmpty)
				return false;
			MachinePassPrinting.Print(func, GetCommonName(name), false, mSlotIndexes);
			if (name == "finalize-isel")
				canVerify = true;
			if (mVerify && canVerify && !func.Has(.FailsVerification) && !func.Has(.FailedISel) && !MachineVerifier.Verify(func, mError, scope $"After {name}"))
				return false;
		}
		return true;
	}

	public MachineDominatorTree Dominators => mDominators ?? (mDominators = new .(mFunc));
	public MachinePostDominatorTree PostDominators => mPostDominators ?? (mPostDominators = new .(mFunc));
	public SlotIndexes Indexes => mSlotIndexes ?? (mSlotIndexes = new .(mFunc));
	public bool HasLiveIntervals => mLiveIntervals != null;
	public LiveIntervals Intervals => mLiveIntervals ?? (mLiveIntervals = new .(mFunc, Indexes, Dominators));
	public MachineLoopInfo Loops => mLoops ?? (mLoops = new .(Dominators));

	public MachineBlockFrequencyInfo Frequencies => mFrequencies ?? (mFrequencies = new .(mFunc, Loops));

	/// Null without a profile of the whole program, for passes that only make cold blocks small.
	public MachineBlockFrequencyInfo ProfileFrequencies => mFunc.Profile.HasProfileSummary ? Frequencies : null;

	public RegAllocation Allocation => mAllocation ?? (mAllocation = new .(mFunc, Intervals));
	public LiveStacks Stacks => mStacks ?? (mStacks = new .(mFunc));

	public AAResults Aliases => mSourceAnalyses.Get<AAResults>(mFunc.mSource);

	/// Behind GlobalISel. The caller has to start again with another function if this one has .FailedISel. (ResetMachineFunctionPass.cpp)
	static void ResetMachineFunction(MachineFunction func, MachinePassManager manager)
	{
		func.mRegInfo.ClearTypes();
		if (!func.Has(.FailedISel))
			return;
		let options = func.TargetMachine.mOptions;
		if (options.mGlobalISelAbort)
			CodeGenError.Fatal("Instruction selection failed");
		if (options.mGlobalISelWarns)
			Console.Error.WriteLine(scope $"warning: Instruction selection used fallback path for {func.mSource.Name}");
	}

	static void RunLiveVariables(MachineFunction func, MachinePassManager manager)
	{
		UnreachableMachineBlockElim.Run(func, manager);
		manager.Forget(~.CFG);
		if (!func.Has(.IsSSA))
		{
			manager.mError.Append("live variables of machine code that is not in SSA form are not supported yet");
			return;
		}
		manager.mLiveVariables = new .(func);
	}

	/// Deletes analyses that are not right any more.
	public void Forget(MachineAnalyses analyses)
	{
		if (analyses.HasFlag(.Dominators))
			DeleteAndNullify!(mDominators);
		if (analyses.HasFlag(.PostDominators))
			DeleteAndNullify!(mPostDominators);
		// Frequencies keep the loops.
		if (analyses.HasFlag(.BlockFrequencies) || analyses.HasFlag(.Loops))
			DeleteAndNullify!(mFrequencies);
		if (analyses.HasFlag(.Loops))
			DeleteAndNullify!(mLoops);
		if (analyses.HasFlag(.RegAllocation) || analyses.HasFlag(.LiveIntervals) || analyses.HasFlag(.SlotIndexes))
			DeleteAndNullify!(mAllocation);
		if (analyses.HasFlag(.LiveStacks) || analyses.HasFlag(.SlotIndexes))
			DeleteAndNullify!(mStacks);
		// They refer to the indices.
		if (analyses.HasFlag(.LiveIntervals) || analyses.HasFlag(.SlotIndexes))
			DeleteAndNullify!(mLiveIntervals);
		if (analyses.HasFlag(.SlotIndexes))
			DeleteAndNullify!(mSlotIndexes);
		if (analyses.HasFlag(.LiveVariables))
			DeleteAndNullify!(mLiveVariables);
	}

	/// A new block is about to be put on an edge.
	public void OnEdgeSplitStart(MachineBasicBlock added)
	{
	}

	/// A new block is on an edge.
	public void OnEdgeSplit(MachineBasicBlock from, MachineBasicBlock added, MachineBasicBlock to)
	{
		mDominators?.SplitBlock(added);
		Forget(.PostDominators);
		mFrequencies?.OnEdgeSplit(from, added);
		let source = mLoops?.GetLoop(from);
		let dest = mLoops?.GetLoop(to);
		if ((source == null) || (dest == null))
			return;
		// The block belongs to the innermost loop around both ends. If neither loop is in the other, that is around the one of the end, which is its header.
		let loop = ((source == dest) || source.Contains(dest)) ? source : dest.Contains(source) ? dest : dest.Parent;
		if (loop != null)
			mLoops.AddBlock(added, loop);
	}
}
