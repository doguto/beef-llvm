// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/PGOInstrumentation.cpp and ValueProfileCollector.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.IPO;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// What is the same for all functions of a module
class PGOModule
{
	public AnalysisManager mAnalyses;
	public Module mModule;
	public bool mIsCS, mCountsSelects, mCountsMemOps, mCountsMemCmp, mCountsEntry, mCountsLoopEntries, mEntryCoverage, mBlockCoverage, mIsTemporal,
		mProfilesValues, mRenames, mRenamesMembers;
	Dictionary<Comdat, List<GlobalValue>> mComdatMembers = new .() ~ DeleteDictionaryAndValues!(_);

	public this(Module module, AnalysisManager analyses, bool isCS)
	{
		mModule = module;
		mAnalyses = analyses;
		mIsCS = isCS;
		mCountsSelects = PGOOptions.Is(analyses, "pgo-instr-select", true);
		mCountsMemOps = PGOOptions.Is(analyses, "pgo-instr-memop", true);
		mCountsMemCmp = PGOOptions.Is(analyses, "pgo-memop-optimize-memcmp-bcmp", true);
		mCountsEntry = PGOOptions.Is(analyses, "pgo-instrument-entry");
		mCountsLoopEntries = PGOOptions.Is(analyses, "pgo-instrument-loop-entries");
		mEntryCoverage = PGOOptions.Is(analyses, "pgo-function-entry-coverage");
		mBlockCoverage = PGOOptions.Is(analyses, "pgo-block-coverage");
		mIsTemporal = PGOOptions.Is(analyses, "pgo-temporal-instrumentation");
		mProfilesValues = !PGOOptions.Is(analyses, "disable-vp");
		mRenames = PGOOptions.Is(analyses, "do-comdat-renaming");
	}

	public void CollectComdatMembers()
	{
		if (!mRenames)
			return;
		void Add(Comdat comdat, GlobalValue value)
		{
			if (comdat == null)
				return;
			if (mComdatMembers.TryAdd(comdat, ?, let list))
				*list = new .();
			(*list).Add(value);
			mRenamesMembers = true;
		}
		for (let func in mModule.mFunctions)
			Add(func.mComdat, func);
		for (let global in mModule.mGlobals)
			Add(global.mComdat, global);
		for (let alias in mModule.mAliases)
			Add((alias.AliaseeObject as GlobalObject)?.mComdat, alias);
	}

	public List<GlobalValue> GetMembers(Comdat comdat)
	{
		if (comdat == null)
			return null;
		return mComdatMembers.TryGetValue(comdat, let list) ? list : null;
	}

	/// A change of a name that needs more than the function is not worth it.
	public bool CanRename(IRFunction func)
	{
		if (!mRenames || !mRenamesMembers || !PGOOptions.CanRename(func, true))
			return false;
		if (let members = GetMembers(func.mComdat))
		{
			for (let member in members)
			{
				if (member != func)
					return false;
			}
		}
		return true;
	}

	/// Tells the runtime library about the kind of the profile.
	public GlobalVariable CreateVersionVariable()
	{
		uint64 version = (.)InstrProfFormat.cRawVersion | (1UL << 56);
		if (mIsCS)
			version |= 1UL << 57;
		if (mCountsEntry)
			version |= 1UL << 58;
		if (mCountsLoopEntries)
			version |= 1UL << 55;
		if (PGOOptions.TryGet(mAnalyses, "profile-correlate", let correlation) && (correlation == "debug-info"))
			version |= 1UL << 59;
		if (mEntryCoverage)
			version |= 3UL << 60;
		if (mBlockCoverage)
			version |= 1UL << 60;
		if (mIsTemporal)
			version |= 1UL << 63;
		let type = mModule.mContext.Int64Type;
		let variable = mModule.AddGlobal(PGOOptions.cVersionVariable, type, true, .WeakAny, mModule.mContext.GetInt(type, version));
		PGOOptions.AddShared(mModule, PGOOptions.cVersionVariable, variable);
		return variable;
	}
}

/// A value of which the most frequent contents are recorded
struct ValueSite : this(Value mValue, Instruction mInst, Instruction mPoint)
{
	public this(Value value, Instruction inst) : this(value, inst, inst) {}
}

/// The places in a function that have counters
class PGOFunctionPlan
{
	public PGOModule mPlan;
	public IRFunction mFunc;
	public List<ValueSite>[InstrProfFormat.cValueKinds] mSites ~ { for (let list in _) delete list; };
	/// The loads of vtables in front of indirect calls. They are values to profile only on request.
	public List<ValueSite> mVTableSites = new .() ~ delete _;
	public int mSelectCount;
	public String mName = new .() ~ delete _;
	public String mOldName = new .() ~ delete _;
	public uint64 mHash;
	public CFGSpanningTree mTree ~ delete _;
	public BlockCoverageInference mCoverage ~ delete _;

	public this(PGOModule plan, IRFunction func, bool countsEntry, bool countsLoopEntries, bool hasSingleBytes)
	{
		mPlan = plan;
		mFunc = func;
		let analyses = plan.mAnalyses;
		let frequencies = analyses.Get<BlockFrequencyInfo>(func);
		mTree = new .(func, countsEntry, countsLoopEntries, analyses.Get<BranchProbabilityInfo>(func), frequencies, analyses.Get<LoopInfo>(func));
		if (hasSingleBytes)
			mCoverage = new .(func, countsEntry);
		for (int kind < mSites.Count)
			mSites[kind] = new .();
		let library = analyses.Get<TargetLibraryInfo>(func);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (IsCounted(inst))
					mSelectCount++;
				let call = inst as CallBase;
				if (call == null)
					continue;
				bool isSized = InstCast.IsMemIntrinsic(inst);
				if (plan.mCountsMemCmp && (call.mOpcode == .Call) && (call.CalledFunction != null) && library.GetLibFunc(call, let known))
					isSized |= (known == .Memcmp) || (known == .Bcmp);
				if (isSized)
				{
					if (!(call.GetOperand(2) is ConstantInt))
						mSites[InstrProfFormat.cMemOpSize].Add(.(call.GetOperand(2), call));
				}
				else if (!plan.mIsCS && call.IsIndirectCall)
				{
					mSites[InstrProfFormat.cIndirectCallTarget].Add(.(call.Callee, call));
					let table = GetVTable(call);
					var point = table?.mNext;
					while ((point != null) && ((point.mOpcode == .PHI) || point.IsEHPad))
						point = point.mNext;
					if (point != null)
						mVTableSites.Add(.(table, table, point));
				}
			}
		}
		if (!plan.mIsCS && PGOOptions.Is(analyses, "enable-vtable-value-profiling"))
			mSites[InstrProfFormat.cVTableTarget].AddRange(mVTableSites);
		PGOOptions.GetName(analyses, func, false, mName);
		PGOOptions.GetName(analyses, func, false, mOldName, true);
		ComputeHash();
		if (plan.CanRename(func))
			Rename();
	}

	/// What the pointer to the function is loaded from, which is probably a vtable
	public static Instruction GetVTable(CallBase call)
	{
		let load = call.Callee as MemoryInst;
		return ((load != null) && (load.mOpcode == .Load)) ? load.Pointer.StripInBoundsConstantOffsets() as Instruction : null;
	}

	public bool IsCounted(Instruction inst) =>
		(inst.mOpcode == .Select) && mPlan.mCountsSelects && !mPlan.mEntryCoverage && (mCoverage == null) && !inst.GetOperand(0).mType.IsVector;

	void ComputeHash()
	{
		var edges = JamCRC();
		let bytes = scope List<uint8>();
		for (let block in mFunc.Blocks)
		{
			let terminator = block.Terminator;
			for (int i < terminator.NumSuccessors)
			{
				let info = mTree.Find(terminator.GetSuccessor(i));
				if (info == null)
					continue;
				for (int shift < 4)
					bytes.Add((.)(info.mIndex >> (shift * 8)));
			}
		}
		edges.Update(bytes);

		var counts = JamCRC();
		for (var number in uint64[?]((.)mSelectCount, (.)mSites[InstrProfFormat.cIndirectCallTarget].Count, (.)mSites[InstrProfFormat.cMemOpSize].Count,
			(mCoverage != null) ? mCoverage.GetHash() : (.)mTree.mEdges.Count))
		{
			counts.Update(.((uint8*)&number, 8));
		}
		mHash = (((uint64)counts.mCRC << 28) + edges.mCRC) & 0x0FFFFFFFFFFFFFFF;
		if (mPlan.mIsCS)
			mHash |= InstrProfFormat.cCSFlag;
	}

	void Rename()
	{
		let module = mFunc.mModule;
		let oldName = scope String(mFunc.Name);
		let newName = scope String(oldName)..AppendF($".{mHash}");
		module.mSymbols.SetName(mFunc, newName);
		module.AddIndirect(oldName, false, mFunc.mValueType, .WeakAny, mFunc);
		mName.AppendF($".{mHash}");
		if (mFunc.mComdat == null)
		{
			mFunc.mLinkage = .LinkOnceODR;
			mFunc.mComdat = module.GetOrAddComdat(newName);
			return;
		}
		let old = mFunc.mComdat;
		let comdat = module.GetOrAddComdat(scope String(old.mName)..AppendF($".{mHash}"));
		comdat.mSelection.Set(old.mSelection);
		mFunc.mComdat = comdat;
	}

	/// Before the first instruction that does something, or null if there is none.
	public static Instruction GetCounterPoint(BasicBlock block)
	{
		var inst = block.FirstNonPHI;
		if (inst == null)
			return null;
		if (inst.IsEHPad)
			inst = inst.mNext;
		if (block == block.mFunc.mFirst)
		{
			while ((inst != null) && (((inst.mOpcode == .Alloca) && (inst.GetOperand(0) is ConstantInt)) ||
				((inst as CallBase)?.IntrinsicID == .Pseudoprobe)))
			{
				inst = inst.mNext;
			}
		}
		return inst;
	}

	static BasicBlock OrNull(BasicBlock block) => (GetCounterPoint(block) == null) ? null : block;

	/// The blocks that get counters, in their order. Splits critical edges.
	public void GetCountedBlocks(List<BasicBlock> blocks)
	{
		if (mCoverage != null)
		{
			for (let block in mFunc.Blocks)
			{
				if (mCoverage.ShouldInstrument(block))
					blocks.Add(block);
			}
			return;
		}
		let count = mTree.mEdges.Count;
		for (int i < count)
		{
			if (let block = GetCountedBlock(mTree.mEdges[i]))
				blocks.Add(block);
		}
	}

	BasicBlock GetCountedBlock(CFGEdge edge)
	{
		if (edge.mInTree || edge.mRemoved)
			return null;
		if (edge.mSource == null)
			return edge.mDest;
		if (edge.mDest == null)
			return edge.mSource;
		let terminator = edge.mSource.Terminator;
		if (terminator.NumSuccessors <= 1)
			return OrNull(edge.mSource);
		if (!edge.mIsCritical)
			return OrNull(edge.mDest);
		if (terminator.mOpcode == .IndirectBr)
			return null;
		let block = CriticalEdges.Split(terminator, GetSuccessorNumber(terminator, edge.mDest), .(null, null));
		if (block == null)
			return null;
		mTree.Add(edge.mSource, block, 0);
		mTree.Add(block, edge.mDest, 0).mInTree = true;
		edge.mRemoved = true;
		return OrNull(block);
	}

	public static int GetSuccessorNumber(Instruction terminator, BasicBlock target)
	{
		int index = 0;
		while (terminator.GetSuccessor(index) != target)
			index++;
		return index;
	}
}

/// pgo-instr-gen: adds calls of llvm.instrprof.*, which later become counters.
class PGOInstrumentationGenPass : ModulePass
{
	bool mIsCS;

	public this(bool isCS = false)
	{
		mIsCS = isCS;
	}

	/// Functions with very many critical edges take too long.
	public static bool IsSkipped(IRFunction func, AnalysisManager analyses)
	{
		if (func.IsDeclaration)
			return true;
		uint64 count = 0;
		for (let block in func.Blocks)
		{
			let terminator = block.Terminator;
			for (int i < terminator.NumSuccessors)
			{
				if (CriticalEdges.IsCritical(terminator, i))
					count++;
			}
		}
		return count > PGOOptions.Number(analyses, "pgo-critical-edge-threshold", 20000);
	}

	static bool IsSkippedForGen(IRFunction func, AnalysisManager analyses)
	{
		if (IsSkipped(func, analyses) || func.HasFnAttribute(.Naked) || func.HasFnAttribute(.NoProfile) || func.HasFnAttribute(.SkipProfile))
			return true;
		let threshold = PGOOptions.Number(analyses, "pgo-function-size-threshold", 0);
		if (threshold != 0)
		{
			uint64 size = 0;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
					size++;
			}
			if (size < threshold)
				return true;
		}
		if (!PGOOptions.Is(analyses, "pgo-instrument-cold-function-only"))
			return false;
		if (let count = func.EntryCount)
			return count.ZExtValue > PGOOptions.Number(analyses, "pgo-cold-instrument-entry-threshold", 0);
		return !PGOOptions.Is(analyses, "pgo-treat-unknown-as-cold");
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (PGOOptions.Is(analyses, "enable-vtable-value-profiling") && !scope Triple(module.mTargetTriple).IsOSBinFormatELF)
			PGOOptions.Warn(module.mIdentifier, "VTable value profiling is presently not supported for non-ELF object formats");
		let plan = scope PGOModule(module, analyses, mIsCS);
		if (!mIsCS)
			plan.CreateVersionVariable();
		plan.CollectComdatMembers();
		for (let func in module.mFunctions)
		{
			if (!IsSkippedForGen(func, analyses))
				Instrument(plan, func);
		}
		return .None();
	}

	static void Instrument(PGOModule plan, IRFunction func)
	{
		let analyses = plan.mAnalyses;
		if (!plan.mBlockCoverage)
			CriticalEdges.SplitIndirectBr(func, false, analyses.Get<BranchProbabilityInfo>(func), analyses.Get<BlockFrequencyInfo>(func));
		let info = scope PGOFunctionPlan(plan, func, plan.mCountsEntry, plan.mCountsLoopEntries, plan.mBlockCoverage);
		let name = PGOOptions.CreateNameVariable(func, info.mName);
		let context = func.mModule.mContext;
		let hash = context.GetInt(context.Int64Type, info.mHash);

		if (plan.mEntryCoverage)
		{
			let builder = scope FoldingBuilder(PGOFunctionPlan.GetCounterPoint(func.mFirst));
			builder.CreateIntrinsic(.InstrprofCover, .(), scope Value[](name, hash, builder.GetInt32(1), builder.GetInt32(0)));
			return;
		}
		let blocks = scope List<BasicBlock>();
		info.GetCountedBlocks(blocks);
		var count = blocks.Count + info.mSelectCount;
		int index = 0;
		if (plan.mIsTemporal)
		{
			let size = plan.mBlockCoverage ? 8 : 1;
			count += size;
			let builder = scope FoldingBuilder(PGOFunctionPlan.GetCounterPoint(func.mFirst));
			builder.CreateIntrinsic(.InstrprofTimestamp, .(), scope Value[](name, hash, builder.GetInt32((.)count), builder.GetInt32((.)index)));
			index += size;
		}
		for (let block in blocks)
		{
			let builder = scope FoldingBuilder(PGOFunctionPlan.GetCounterPoint(block));
			builder.CreateIntrinsic(plan.mBlockCoverage ? .InstrprofCover : .InstrprofIncrement, .(),
				scope Value[](name, hash, builder.GetInt32((.)count), builder.GetInt32((.)index++)));
		}
		if (info.mSelectCount > 0)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (!info.IsCounted(inst))
						continue;
					let builder = scope FoldingBuilder(inst);
					let step = builder.CreateZExt(inst.GetOperand(0), context.Int64Type);
					builder.CreateIntrinsic(.InstrprofIncrementStep, .(),
						scope Value[](name, hash, builder.GetInt32((.)count), builder.GetInt32((.)index++), step));
				}
			}
		}
		if (plan.mProfilesValues)
			InstrumentValues(plan, info, name);
	}

	static void InstrumentValues(PGOModule plan, PGOFunctionPlan info, GlobalVariable name)
	{
		let func = info.mFunc;
		Dictionary<BasicBlock, List<BasicBlock>> colors = null;
		defer { if (colors != null) DeleteDictionaryAndValues!(colors); }
		if ((func.Personality != null) && EHPersonality.Classify(func.Personality).IsScoped)
			colors = EHPersonality.ColorFunclets(func);
		for (int kind < info.mSites.Count)
		{
			if ((kind == InstrProfFormat.cMemOpSize) && !plan.mCountsMemOps)
				continue;
			int index = 0;
			for (let site in info.mSites[kind])
			{
				let builder = scope FoldingBuilder(site.mPoint);
				let wide = func.mModule.mContext.Int64Type;
				let value = site.mValue.mType.IsPointer ? builder.CreatePtrToInt(site.mValue, wide) : builder.CreateZExtOrTrunc(site.mValue, wide);
				let args = scope Value[](name, builder.GetInt64(info.mHash), value, builder.GetInt32((.)kind), builder.GetInt32((.)index++));
				let call = builder.CreateIntrinsic(.InstrprofValueProfile, .(), args);
				if (!(site.mInst is CallBase))
					continue;
				if (let pad = GetFunclet((.)site.mInst, colors))
					call.SetFunclet(pad);
			}
		}
	}

	static Instruction GetFunclet(CallBase call, Dictionary<BasicBlock, List<BasicBlock>> colors)
	{
		if (call.IntrinsicID == .None)
		{
			let bundle = call.GetOperandBundle("funclet");
			return bundle.HasValue ? (Instruction)call.GetBundleInput(bundle.Value, 0) : null;
		}
		if (colors == null)
			return null;
		if (!colors.TryGetValue(call.mParent, let blocks))
			return null;
		let pad = blocks[0].FirstNonPhi;
		return pad.IsEHPad ? pad : null;
	}
}

/// Only adds the variables for counters that are added after inlining, in front of the link.
class PGOInstrumentationGenCreateVarPass : ModulePass
{
	bool mSamples;
	String mFile ~ delete _;

	public this(StringView file, bool samples)
	{
		mFile = new .(file);
		mSamples = samples;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		PGOOptions.CreateFileName(module, mFile);
		ModuleUtils.AppendToCompilerUsed(module, scope PGOModule(module, analyses, true).CreateVersionVariable());
		if (mSamples)
			InstrProfilingPass.CreateSamplingVariable(module, analyses);
		return .None();
	}
}
