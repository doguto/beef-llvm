// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/InstrProfiling.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.ProfileData;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// instrprof: turns calls of llvm.instrprof.* into counters and describes them for the runtime library.
class InstrProfilingPass : ModulePass
{
	enum Section { Data, Counters, Bits, Names, Values, ValueNodes, VTables, VTableNames, CoverageData, CoverageNames }

	class FunctionData
	{
		public uint32[InstrProfFormat.cValueKinds] mSiteCounts;
		public GlobalVariable mCounters, mData, mBitmap;
		public uint64 mBitmapSize;
		public uint32 SiteCount => mSiteCounts[0] + mSiteCounts[1] + mSiteCounts[2];
	}

	// What the frontend or the pipeline wants
	bool mIsCS, mPromotes, mUsesFrequencies, mSamples;
	String mFile ~ delete _;

	AnalysisManager mAnalyses;
	Module mModule;
	Context mContext;
	Triple mTriple;
	bool mIsReferenced, mIsSampled, mIsAtomic, mFirstIsAtomic, mRelocates, mStaticValues, mSplitsByHash, mCorrelatesBinary;
	Dictionary<GlobalVariable, FunctionData> mFunctions = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<IRFunction, Value> mBiases = new .() ~ delete _;
	List<GlobalValue> mCompilerUsed = new .() ~ delete _, mUsed = new .() ~ delete _;
	List<GlobalVariable> mNames = new .() ~ delete _;
	List<String> mVTables = new .() ~ DeleteContainerAndItems!(_);
	List<CounterPromotion.Update> mUpdates = new .() ~ delete _;
	int64 mPromoted;

	public this(bool isCS = false, bool promotes = false, bool usesFrequencies = false, StringView file = "", bool samples = false)
	{
		mIsCS = isCS;
		mPromotes = promotes;
		mUsesFrequencies = usesFrequencies;
		mFile = new .(file);
		mSamples = samples;
	}

	bool Is(StringView name, bool fallback = false) => PGOOptions.Is(mAnalyses, name, fallback);

	static bool IsProfiling(Instruction inst)
	{
		switch ((inst as CallBase)?.IntrinsicID ?? .None)
		{
		case .InstrprofIncrement, .InstrprofIncrementStep, .InstrprofCover, .InstrprofTimestamp, .InstrprofValueProfile, .InstrprofMcdcParameters,
			.InstrprofMcdcTvbitmapUpdate:
			return true;
		default:
			return false;
		}
	}

	static GlobalVariable GetNameVariable(CallBase call) => (GlobalVariable)call.GetOperand(0).StripPointerCasts();
	static uint64 GetNumber(CallBase call, int index) => ((ConstantInt)call.GetOperand(index)).ZExtValue;

	FunctionData GetData(GlobalVariable name)
	{
		if (mFunctions.TryAdd(name, ?, let data))
			*data = new .();
		return *data;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		mModule = module;
		mContext = module.mContext;
		mTriple = .(module.mTargetTriple);
		for (let data in mFunctions.Values)
			delete data;
		mFunctions.Clear();
		mBiases.Clear();
		mCompilerUsed.Clear();
		mUsed.Clear();
		mNames.Clear();
		mPromoted = 0;
		let enabled = module.GetModuleFlag("EnableValueProfiling") as ConstantInt;
		mIsReferenced = PGOOptions.HasIRFlag(module) || ((enabled != null) && !enabled.mValue.IsZero);
		mIsSampled = Is("sampled-instrumentation", mSamples);
		mIsAtomic = Is("instrprof-atomic-counter-update-all");
		mFirstIsAtomic = Is("atomic-first-counter");
		mRelocates = !mTriple.IsMachO && Is("runtime-counter-relocation", mTriple.mOS.StartsWith("fuchsia"));
		mStaticValues = Is("vp-static-alloc", true);
		mSplitsByHash = Is("hash-based-counter-split", true);
		if (!PGOOptions.TryGet(analyses, "profile-correlate", var correlation))
			correlation = "";
		mCorrelatesBinary = correlation == "binary";
		if (correlation == "debug-info")
		{
			analyses.ReportUnsupported("correlation of profiles by debug info");
			return .All();
		}
		if (mTriple.IsAIX || mTriple.IsAMDGPU || mTriple.mArch.StartsWith("nvptx"))
		{
			analyses.ReportUnsupported("instrumentation for this target");
			return .All();
		}

		let needsHook = !mTriple.mOS.StartsWith("fuchsia");
		bool changed = needsHook && AddRuntimeHook();
		if (!mIsCS && mIsSampled)
			CreateSamplingVariable(module, analyses);
		bool isProfiled = false;
		for (let id in IntrinsicID[?](.InstrprofCover, .InstrprofIncrement, .InstrprofIncrementStep, .InstrprofTimestamp, .InstrprofValueProfile))
			isProfiled |= module.GetNamed(Intrinsic.Get(id).mName)?.HasUses ?? false;
		let coverageNames = module.GetGlobalVariable("__llvm_coverage_names");
		if (!isProfiled && (coverageNames == null))
			return changed ? .None() : .All();

		// The number of values has to be known before the data of a function is made.
		for (let func in module.mFunctions)
		{
			CallBase first = null;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (!IsProfiling(inst))
						continue;
					let call = (CallBase)inst;
					switch (call.IntrinsicID)
					{
					case .InstrprofValueProfile:
						let data = GetData(GetNameVariable(call));
						let kind = (int)GetNumber(call, 3);
						data.mSiteCounts[kind] = Math.Max(data.mSiteCounts[kind], (uint32)GetNumber(call, 4) + 1);
					case .InstrprofIncrement, .InstrprofIncrementStep, .InstrprofCover:
						if (first == null)
							first = call;
					case .InstrprofMcdcParameters:
						CreateBitmap(call);
					default:
					}
				}
			}
			if (first != null)
				GetCounters(first);
		}
		ClearAndDeleteItems!(mVTables);
		if (Is("enable-vtable-value-profiling"))
		{
			let tables = scope List<GlobalVariable>();
			for (let global in module.mGlobals)
			{
				if (global.GetMetadata((.)MDKind.Type) != null)
					tables.Add(global);
			}
			for (let table in tables)
				CreateVTableData(table);
		}
		for (let func in module.mFunctions)
			changed |= LowerFunction(func);
		if (coverageNames != null)
		{
			LowerCoverageNames(coverageNames);
			changed = true;
		}
		if (!changed)
			return .All();
		AddValueNodes();
		AddNames();
		AddVTableNames();
		if (!needsHook && isProfiled)
			AddRuntimeHook();
		// COFF has no way to keep a symbol for the compiler only if something refers to it.
		if (mTriple.IsOSBinFormatELF || mTriple.IsMachO || (mTriple.IsWindows && !mIsReferenced))
			ModuleUtils.AppendToCompilerUsed(module, params mCompilerUsed);
		else
			ModuleUtils.AppendToUsed(module, params mCompilerUsed);
		ModuleUtils.AppendToUsed(module, params mUsed);
		if (!mIsCS)
			PGOOptions.CreateFileName(module, mFile);
		return .None();
	}

	// Lowering

	bool LowerFunction(IRFunction func)
	{
		mUpdates.Clear();
		let calls = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (IsProfiling(inst))
					calls.Add((.)inst);
			}
		}
		if (calls.IsEmpty)
			return false;
		for (let call in calls)
		{
			if (mIsSampled)
				Sample(call);
			switch (call.IntrinsicID)
			{
			case .InstrprofIncrement, .InstrprofIncrementStep: LowerIncrement(call);
			case .InstrprofTimestamp: LowerTimestamp(call);
			case .InstrprofCover: LowerCover(call);
			case .InstrprofValueProfile: LowerValueProfile(call);
			case .InstrprofMcdcTvbitmapUpdate: LowerBitmapUpdate(call);
			default:
			}
			call.EraseFromParent();
		}
		if (Is("do-counter-promotion", mPromotes))
			Promote(func);
		return true;
	}

	void Promote(IRFunction func)
	{
		let tree = scope DominatorTree(func);
		let loops = scope LoopInfo(tree);
		BlockFrequencyInfo frequencies = null;
		if (mUsesFrequencies)
		{
			let probabilities = scope:: BranchProbabilityInfo(func, loops, mAnalyses.Get<TargetLibraryInfo>(func), tree, scope:: PostDominatorTree(func));
			frequencies = scope:: .(func, probabilities, loops);
		}
		scope CounterPromotion(mAnalyses, loops, frequencies).Run(mUpdates, ref mPromoted);
	}

	Value GetCounterAddress(CallBase call)
	{
		let counters = GetCounters(call);
		if (call.IntrinsicID == .InstrprofTimestamp)
			counters.mAlign = 8;
		let builder = scope FoldingBuilder(call);
		let address = builder.CreateInBoundsGEP(counters.mValueType, counters, scope Value[](builder.GetInt32(0), builder.GetInt32((.)GetNumber(call, 3))));
		if (!mRelocates)
			return address;
		let wide = mContext.Int64Type;
		let func = call.Func;
		if (mBiases.TryAdd(func, ?, let bias))
			*bias = LoadBias(func, "__llvm_profile_counter_bias", "profc_bias");
		return builder.CreateIntToPtr(builder.CreateAdd(builder.CreatePtrToInt(address, wide), *bias), address.mType);
	}

	/// The distance to where the runtime library has put the counters
	Value LoadBias(IRFunction func, StringView name, StringView valueName)
	{
		let wide = mContext.Int64Type;
		var variable = mModule.GetGlobalVariable(name);
		if (variable == null)
		{
			variable = mModule.AddGlobal(name, wide, false, .LinkOnceODR, Constant.NullValue(wide));
			variable.mVisibility = .Hidden;
			if (PGOOptions.SupportsComdat(mModule))
				variable.mComdat = mModule.GetOrAddComdat(name);
		}
		let load = scope FoldingBuilder(func.mFirst.mFirst).CreateLoad(wide, variable, valueName);
		load.SetMetadata((.)MDKind.InvariantLoad, mContext.GetTuple());
		return load;
	}

	void LowerIncrement(CallBase call)
	{
		let address = GetCounterAddress(call);
		let builder = scope FoldingBuilder(call);
		let step = (call.IntrinsicID == .InstrprofIncrementStep) ? call.GetOperand(4) : builder.GetInt64(1);
		if (mIsAtomic || (mFirstIsAtomic && (GetNumber(call, 3) == 0)))
		{
			builder.CreateAtomic(.Add, address, step, .Monotonic);
			return;
		}
		let load = builder.CreateLoad(step.mType, address, "pgocount");
		let store = builder.CreateStore(builder.CreateAdd(load, step), address);
		mUpdates.Add(.(load, store));
	}

	void LowerCover(CallBase call)
	{
		let address = GetCounterAddress(call);
		let builder = scope FoldingBuilder(call);
		if (Is("conditional-counter-update"))
		{
			let load = builder.CreateLoad(mContext.Int8Type, address, "pgocount");
			let condition = builder.CreateIsNotNull(load, "pgocount.ifnonzero");
			BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, call.mNext, false, null, let block, ?);
			builder.SetInsertPoint(block.Terminator);
		}
		builder.CreateStore(builder.GetInt8(0), address);
	}

	void LowerTimestamp(CallBase call)
	{
		let address = GetCounterAddress(call);
		let callee = GetFunction("__llvm_profile_set_timestamp", mContext.GetFunction(mContext.VoidType, scope IRType[](address.mType)));
		scope FoldingBuilder(call).CreateCall(callee, scope Value[](address));
	}

	IRFunction GetFunction(StringView name, IRType type) => (mModule.GetNamed(name) as IRFunction) ?? mModule.AddFunction(name, type);

	void LowerValueProfile(CallBase call)
	{
		let data = GetData(GetNameVariable(call));
		if (data.mData == null)
		{
			mAnalyses.ReportUnsupported("profiling of values in a function without counters");
			return;
		}
		let kind = (int)GetNumber(call, 3);
		var index = (uint32)GetNumber(call, 4);
		for (let i in 0 ..< kind)
			index += data.mSiteCounts[i];
		let widening = mAnalyses.Get<TargetLibraryInfo>(call.Func).GetExtAttrForI32Param(false);
		let type = mContext.GetFunction(mContext.VoidType, scope IRType[](mContext.Int64Type, mContext.GetPointer(), mContext.Int32Type));
		StringView name = (kind == InstrProfFormat.cMemOpSize) ? "__llvm_profile_instrument_memop" : "__llvm_profile_instrument_target";
		let isNew = mModule.GetNamed(name) == null;
		let callee = GetFunction(name, type);
		if (isNew && widening.HasValue)
			callee.AddParamAttr(2, widening.Value);
		let builder = scope FoldingBuilder(call);
		builder.mBundleSource = call;
		let result = builder.CreateCall(callee, scope Value[](call.GetOperand(2), data.mData, builder.GetInt32((.)index)));
		if (widening.HasValue)
			result.AddParamAttr(2, widening.Value);
	}

	void LowerBitmapUpdate(CallBase call)
	{
		let bitmap = CreateBitmap(call);
		let builder = scope FoldingBuilder(call);
		Value address = bitmap;
		if (mRelocates)
			address = builder.CreatePtrAdd(bitmap, LoadBias(call.Func, "__llvm_profile_bitmap_bias", "profbm_bias"), "profbm_addr");
		let narrow = mContext.Int8Type;
		let index = builder.CreateAdd(builder.CreateLoad(mContext.Int32Type, call.GetOperand(3), "mcdc.temp"), call.GetOperand(2));
		let offset = builder.CreateLShr(index, 3);
		let byteAddress = builder.CreateInBoundsGEP(narrow, address, scope Value[](offset));
		let bit = builder.CreateShl(builder.GetInt8(1), builder.CreateTrunc(builder.CreateAnd(index, 7), narrow));
		let bits = builder.CreateLoad(narrow, byteAddress, "mcdc.bits");
		if (!mIsAtomic)
		{
			builder.CreateStore(builder.CreateOr(bits, bit), byteAddress);
			return;
		}
		let condition = builder.CreateICmpNE(builder.CreateAnd(bits, bit), bit);
		// The bit is only missing the first time.
		let weights = ProfData.CreateBranchWeights(mContext, uint64[?](1, (1 << 20) - 1));
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, call, false, weights, let block, ?);
		builder.SetInsertPoint(block.Terminator);
		builder.CreateAtomic(.Or, byteAddress, bit, .Monotonic);
	}

	void LowerCoverageNames(GlobalVariable variable)
	{
		let initializer = variable.Initializer;
		for (int i < initializer.NumOperands)
		{
			let name = (GlobalVariable)initializer.GetOperand(i).StripPointerCasts();
			name.mLinkage = .Private;
			mNames.Add(name);
		}
		mModule.Erase(variable);
	}

	// Sampling: counts only for a burst out of every period.

	static bool GetSampling(AnalysisManager analyses, out uint64 burst, out uint64 period)
	{
		burst = PGOOptions.Number(analyses, "sampled-instr-burst-duration", 200);
		period = PGOOptions.Number(analyses, "sampled-instr-period", uint16.MaxValue + 1);
		if (burst > period)
			analyses.mUnsupported.Set("SampledBurstDuration must be less than or equal to SampledPeriod");
		else if (burst == 0)
			analyses.mUnsupported.Set("SampledPeriod and SampledBurstDuration must be greater than 0");
		// With a period of 65536 the counter of 16 bits starts again by itself.
		return (period <= uint16.MaxValue) || ((burst != 1) && (period == uint16.MaxValue + 1));
	}

	const String cSamplingVariable = "__llvm_profile_sampling";

	public static void CreateSamplingVariable(Module module, AnalysisManager analyses)
	{
		let type = module.mContext.GetInt(GetSampling(analyses, ?, ?) ? 16 : 32);
		let variable = module.AddGlobal(cSamplingVariable, type, false, .WeakAny, Constant.NullValue(type));
		variable.mThreadLocal = .GeneralDynamic;
		if (PGOOptions.SupportsComdat(module))
		{
			variable.mLinkage = .External;
			variable.mComdat = module.GetOrAddComdat(cSamplingVariable);
		}
		ModuleUtils.AppendToCompilerUsed(module, variable);
	}

	void Sample(CallBase call)
	{
		let type = mContext.GetInt(GetSampling(mAnalyses, let burst, let period) ? 16 : 32);
		let isSimple = burst == 1, isFast = !isSimple && (period == uint16.MaxValue + 1);
		let variable = mModule.GetGlobalVariable(cSamplingVariable);
		let builder = scope FoldingBuilder(call);
		let load = builder.CreateLoad(type, variable);
		BasicBlock counting = null;
		if (!isSimple)
		{
			let condition = builder.CreateICmpULE(load, mContext.GetInt(type, burst - 1));
			BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, call, false, ProfData.CreateBranchWeights(mContext, uint64[?](burst, period - burst)),
				out counting, ?);
			builder.SetInsertPoint(call);
		}
		let next = builder.CreateAdd(load, mContext.GetInt(type, 1));
		let store = builder.CreateStore(next, variable);
		if (!isSimple)
			call.MoveBefore(counting.Terminator);
		if (isFast)
			return;
		builder.SetInsertPoint(store);
		let isOver = builder.CreateICmpUGE(next, mContext.GetInt(type, period));
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(isOver, store, true, ProfData.CreateBranchWeights(mContext, uint64[?](1, period - 1)), let ifOver,
			let otherwise);
		if (isSimple)
			call.MoveBefore(ifOver.Terminator);
		builder.SetInsertPoint(ifOver.Terminator);
		builder.CreateStore(mContext.GetInt(type, 0), variable);
		store.MoveBefore(otherwise.Terminator);
	}

	// Variables

	void SetSection(GlobalVariable variable, Section section)
	{
		let common = StringView[?]("__llvm_prf_data", "__llvm_prf_cnts", "__llvm_prf_bits", "__llvm_prf_names", "__llvm_prf_vals", "__llvm_prf_vnds",
			"__llvm_prf_vtab", "__llvm_prf_vns", "__llvm_covdata", "__llvm_covnames");
		let coff = StringView[?](".lprfd$M", ".lprfc$M", ".lprfb$M", ".lprfn$M", ".lprfv$M", ".lprfnd$M", ".lprfvt$M", ".lprfvn$M", ".lcovd", ".lcovn");
		let name = new String();
		if (mTriple.IsMachO)
			name.Append((section >= .CoverageData) ? "__LLVM_COV," : "__DATA,");
		name.Append(mTriple.IsWindows ? coff[(.)section] : common[(.)section]);
		if (mTriple.IsMachO && (section == .Data))
			name.Append(",regular,live_support");
		delete variable.mSection;
		variable.mSection = name;
	}

	/// The variables of a function are kept or removed together.
	void SetComdat(GlobalVariable variable, GlobalObject func, StringView group)
	{
		let isNeeded = PGOOptions.NeedsCounterComdat(func);
		if (!isNeeded && !mTriple.IsOSBinFormatELF)
			return;
		// The linker of Windows keeps one of each, which has to have the name of its group.
		let comdat = mModule.GetOrAddComdat((mTriple.IsWindows && mIsReferenced) ? variable.Name : group);
		if (!isNeeded)
			comdat.mSelection.Set("nodeduplicate");
		variable.mComdat = comdat;
		if (mTriple.IsWindows && (variable.mLinkage == .Private))
			variable.mLinkage = .Internal;
	}

	/// Large code models may not reach these otherwise.
	void SetCodeModel(GlobalVariable variable)
	{
		if (!mTriple.IsX86_64 || !mTriple.IsOSBinFormatELF)
			return;
		let model = mModule.GetModuleFlag("Code Model") as ConstantInt;
		if ((model == null) || (model.ZExtValue < 3))
			return;
		delete variable.mCodeModel;
		variable.mCodeModel = new .("large");
	}

	/// Returns whether the hash of the function is part of the name, which it is for versions of an inline function.
	bool GetVariableName(CallBase call, StringView prefix, String result)
	{
		let name = GetNameVariable(call).Name.Substring("__profn_".Length);
		result.Append(prefix, name);
		if (!mSplitsByHash || !PGOOptions.HasIRFlag(mModule) || !PGOOptions.CanRename(call.Func))
			return false;
		let suffix = scope $".{GetNumber(call, 1)}";
		if (!name.EndsWith(suffix))
			result.Append(suffix);
		return true;
	}

	GlobalVariable CreateArray(CallBase call, StringView prefix, Section section, IRType element, uint64 count, bool isOnes,
		StringView group = "")
	{
		let name = GetNameVariable(call);
		let variableName = GetVariableName(call, prefix, .. scope .());
		let type = mContext.GetArray(element, count);
		let variable = mModule.AddGlobal(variableName, type, false, name.mLinkage, isOnes ? mContext.GetSplat(type, mContext.GetInt(element, uint64.MaxValue, true)) : Constant.NullValue(type));
		variable.mAlign = (.)element.BitWidth / 8;
		variable.mVisibility = name.mVisibility;
		SetSection(variable, section);
		SetComdat(variable, call.Func, group.IsEmpty ? variableName : group);
		return variable;
	}

	GlobalVariable CreateBitmap(CallBase call)
	{
		let data = GetData(GetNameVariable(call));
		if (data.mBitmap == null)
		{
			data.mBitmapSize = (GetNumber(call, 2) + 7) / 8;
			data.mBitmap = CreateArray(call, "__profbm_", .Bits, mContext.Int8Type, data.mBitmapSize, false);
		}
		return data.mBitmap;
	}

	GlobalVariable GetCounters(CallBase call)
	{
		let data = GetData(GetNameVariable(call));
		if (data.mCounters == null)
		{
			let isByte = call.IntrinsicID == .InstrprofCover;
			data.mCounters = CreateArray(call, "__profc_", .Counters, isByte ? mContext.Int8Type : mContext.Int64Type, GetNumber(call, 2), isByte);
			CreateData(call, data);
		}
		return data.mCounters;
	}

	/// The address for the targets of indirect calls, or null if the function can't be one.
	Constant GetFunctionAddress(IRFunction func)
	{
		let isLinkOnce = func.mLinkage.IsLinkOnce, isLocal = func.mLinkage.IsLocal, isExternal = func.mLinkage == .AvailableExternally;
		bool isRecorded = mIsReferenced;
		if (isLinkOnce || isLocal || isExternal)
		{
			isRecorded &= !isExternal || !func.HasFnAttribute(.AlwaysInline);
			// Such a function may be in a group that is not kept.
			isRecorded &= !isLocal || (func.mComdat == null);
			isRecorded &= func.HasAddressTaken || isLinkOnce;
		}
		if (!isRecorded)
			return Constant.NullValue(mContext.GetPointer());
		if (func.IsDeclaration || isExternal || isLocal || (func.GetMetadata((.)MDKind.Type) != null) ||
			((func.mComdat != null) && (func.mVisibility == .Hidden)))
		{
			return func;
		}
		// A symbol of its own needs no relocation at run time.
		let alias = mModule.AddIndirect(scope $"{func.Name}.local", false, func.mValueType, .Private, func);
		if (func.mComdat != null)
		{
			alias.mLinkage = func.mLinkage;
			alias.mVisibility = .Hidden;
		}
		return alias;
	}

	void CreateData(CallBase call, FunctionData data)
	{
		let name = GetNameVariable(call);
		let func = call.Func;
		var linkage = name.mLinkage;
		var visibility = name.mVisibility;
		let group = GetVariableName(call, "__profc_", .. scope .());
		let dataName = scope String();
		let isRenamed = GetVariableName(call, "__profd_", dataName);

		let pointer = mContext.GetPointer(), narrow = mContext.GetInt(16), half = mContext.Int32Type, wide = mContext.Int64Type;
		let siteCount = data.SiteCount;
		Constant values = Constant.NullValue(pointer);
		if ((siteCount > 0) && mStaticValues)
		{
			let variable = CreateArray(call, "__profvp_", .Values, wide, siteCount, false, group);
			SetCodeModel(variable);
			values = variable;
		}
		let address = GetFunctionAddress(func);
		if ((siteCount == 0) && !(mIsReferenced && PGOOptions.NeedsCounterComdat(func) && !isRenamed) &&
			(mTriple.IsOSBinFormatELF || (!mIsReferenced && mTriple.IsWindows)))
		{
			linkage = .Private;
			visibility = .Default;
		}
		let address64 = mModule.mDataLayout.GetIntPtrType(pointer);
		let sitesType = mContext.GetArray(narrow, InstrProfFormat.cValueKinds);
		let type = mContext.GetStruct(scope IRType[](wide, wide, address64, address64, pointer, pointer, half, sitesType, half));
		let variable = mModule.AddGlobal(dataName, type, false, linkage, null);

		Constant RelativeTo(GlobalVariable target)
		{
			if (target == null)
				return Constant.NullValue(address64);
			let end = mContext.GetExpr(.PtrToInt, address64, scope Constant[](target));
			if (mCorrelatesBinary)
				return end;
			return mContext.GetExpr(.Sub, address64, scope Constant[](end, mContext.GetExpr(.PtrToInt, address64, scope Constant[](variable))));
		}
		let sites = scope List<Constant>();
		for (let count in data.mSiteCounts)
			sites.Add(mContext.GetInt(narrow, count));
		let counterCount = GetNumber(call, 2);
		variable.Initializer = mContext.GetAggregate(type, scope Constant[](mContext.GetInt(wide, InstrProfFormat.Hash(GetText(name))),
			mContext.GetInt(wide, GetNumber(call, 1)), RelativeTo(data.mCounters), RelativeTo(data.mBitmap), address, values,
			mContext.GetInt(half, counterCount), mContext.GetAggregate(sitesType, sites), mContext.GetInt(half, data.mBitmapSize)));
		variable.mVisibility = visibility;
		SetSection(variable, mCorrelatesBinary ? .CoverageData : .Data);
		variable.mAlign = 8;
		SetComdat(variable, func, group);
		data.mData = variable;
		mCompilerUsed.Add(variable);
		// The names are collected into one variable.
		name.mLinkage = .Private;
		mNames.Add(name);
	}

	static StringView GetText(GlobalVariable name) => ((ConstantString)name.Initializer).mBytes;

	/// Places for values until the runtime library can allocate memory
	void AddValueNodes()
	{
		if (!mStaticValues)
			return;
		uint64 total = 0;
		for (let data in mFunctions.Values)
			total += data.SiteCount;
		if (total == 0)
			return;
		double perSite = 1.0;
		if (PGOOptions.TryGet(mAnalyses, "vp-counters-per-site", let text))
			perSite = Double.Parse(text).GetValueOrDefault();
		var count = (uint64)((double)total * perSite);
		if (count < 10)
			count = Math.Max(10, count * 2);
		let type = mContext.GetArray(mContext.GetStruct(scope IRType[](mContext.Int64Type, mContext.Int64Type, mContext.GetPointer())), count);
		let variable = mModule.AddGlobal("__llvm_prf_vnodes", type, false, .Private, Constant.NullValue(type));
		SetCodeModel(variable);
		SetSection(variable, .ValueNodes);
		variable.mAlign = mModule.mDataLayout.ABIAlign(type);
		mUsed.Add(variable);
	}

	/// Where a vtable is at run time, and its name
	void CreateVTableData(GlobalVariable table)
	{
		if (table.IsDeclaration || (table.mLinkage == .AvailableExternally))
			return;
		for (let prefix in StringView[?]("llvm.", "__llvm", "__prof"))
		{
			if (table.Name.StartsWith(prefix))
				return;
		}
		let wide = mContext.Int64Type, narrow = mContext.Int32Type, pointer = mContext.GetPointer();
		// The address of a local symbol in a comdat could be that of a part which the linker throws away.
		let hasAddress = mIsReferenced && !(table.mLinkage.IsLocal && (table.mComdat != null));
		let name = PGOOptions.GetName(mAnalyses, table, false, .. scope .());
		let type = mContext.GetStruct(scope IRType[](wide, pointer, narrow));
		let size = mContext.GetInt(narrow, (.)mModule.mDataLayout.AllocSize(table.mValueType));
		let variable = mModule.AddGlobal(scope $"__profvt_{name}", type, false, table.mLinkage, mContext.GetAggregate(type,
			scope Constant[](mContext.GetInt(wide, InstrProfFormat.Hash(name)), hasAddress ? table : Constant.NullValue(pointer), size)));
		variable.mVisibility = table.mVisibility;
		SetSection(variable, .VTables);
		variable.mAlign = 8;
		SetComdat(variable, table, variable.Name);
		mVTables.Add(new .(name));
		mUsed.Add(variable);
	}

	void AddVTableNames()
	{
		if (mVTables.IsEmpty)
			return;
		let texts = scope List<StringView>();
		for (let name in mVTables)
			texts.Add(name);
		let bytes = scope List<uint8>();
		InstrProfSymtab.WriteNames(texts, bytes);
		let value = mContext.GetString(.((char8*)bytes.Ptr, bytes.Count));
		let variable = mModule.AddGlobal("__llvm_prf_vnm", value.mType, true, .Private, value);
		SetSection(variable, .VTableNames);
		variable.mAlign = 1;
		mUsed.Add(variable);
	}

	/// Names are not compressed, as in a build of LLVM without zlib.
	void AddNames()
	{
		if (mNames.IsEmpty)
			return;
		let texts = scope List<StringView>();
		for (let name in mNames)
			texts.Add(GetText(name));
		let bytes = scope List<uint8>();
		InstrProfSymtab.WriteNames(texts, bytes);
		let value = mContext.GetString(.((char8*)bytes.Ptr, bytes.Count));
		let variable = mModule.AddGlobal("__llvm_prf_nm", value.mType, true, .Private, value);
		SetCodeModel(variable);
		SetSection(variable, mCorrelatesBinary ? .CoverageNames : .Names);
		variable.mAlign = 1;
		mUsed.Add(variable);
		for (let name in mNames)
			mModule.Erase(name);
	}

	/// A reference to the runtime library makes the linker take it in. On Linux, the driver passes an option for that.
	bool AddRuntimeHook()
	{
		const String cHook = "__llvm_profile_runtime";
		if (mTriple.mOS.StartsWith("linux") || (mModule.GetGlobalVariable(cHook) != null))
			return false;
		let type = mContext.Int32Type;
		let variable = mModule.AddGlobal(cHook, type, false, .External, null);
		variable.mVisibility = .Hidden;
		if (mTriple.IsOSBinFormatELF && !mTriple.IsPS)
		{
			mCompilerUsed.Add(variable);
			return true;
		}
		let user = mModule.AddFunction("__llvm_profile_runtime_user", mContext.GetFunction(type, .()), .LinkOnceODR);
		user.AddFnAttr(.NoInline);
		user.mVisibility = .Hidden;
		if (PGOOptions.SupportsComdat(mModule))
			user.mComdat = mModule.GetOrAddComdat(user.Name);
		InlineProfile.SetEntryCount(user, 0);
		let block = new BasicBlock(mContext);
		user.Insert(block, null);
		let end = new Instruction(.Ret, mContext.VoidType);
		block.Insert(end);
		let load = scope FoldingBuilder(end).CreateLoad(type, variable);
		block.Insert(new Instruction(.Ret, mContext.VoidType, load));
		end.EraseFromParent();
		mCompilerUsed.Add(user);
		return true;
	}
}
