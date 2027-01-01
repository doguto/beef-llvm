// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/MemProfInstrumentation.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

static class MemProfInstrumentation
{
	public const String cInit = "__memprof_init";

	public static readonly String[?] cOptions = .("memprof-guard-against-version-mismatch", "memprof-instrument-reads", "memprof-instrument-writes",
		"memprof-instrument-atomics", "memprof-use-callbacks", "memprof-memory-access-callback-prefix", "memprof-mapping-scale",
		"memprof-mapping-granularity", "memprof-instrument-stack", "memprof-debug", "memprof-debug-func", "memprof-debug-min", "memprof-debug-max",
		"memprof-histogram", "memprof-runtime-default-options");

	public static IRFunction GetFunction(Module module, StringView name, IRType result, params Span<IRType> parameters)
	{
		if (let existing = module.GetNamed(name) as IRFunction)
			return existing;
		return module.AddFunction(name, module.mContext.GetFunction(result, parameters));
	}
}

/// memprof: counts in shadow memory how often the program uses each piece of its memory.
class MemProfilerPass : FunctionPass
{
	struct Access
	{
		public Value mPointer, mMask;
		public IRType mType;
		public bool mIsWrite;
	}

	AnalysisManager mAnalyses;
	Module mModule;
	Context mContext;
	IRType mInt;
	Triple mTriple;
	Instruction mOffset;
	IRFunction[2] mCallbacks;
	IRFunction mMemmove, mMemcpy, mMemset;
	bool mReads, mWrites, mAtomics, mStack, mCalls, mHistogram;
	uint64 mScale, mGranularity;

	bool Is(StringView name, bool fallback) => PGOOptions.Is(mAnalyses, name, fallback);

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		mModule = func.mModule;
		mContext = mModule.mContext;
		mTriple = .(mModule.mTargetTriple);
		mInt = mContext.GetInt(mModule.mDataLayout.PointerBits(0));
		mOffset = null;
		mReads = Is("memprof-instrument-reads", true);
		mWrites = Is("memprof-instrument-writes", true);
		mAtomics = Is("memprof-instrument-atomics", true);
		mStack = Is("memprof-instrument-stack", false);
		mCalls = Is("memprof-use-callbacks", false);
		mHistogram = Is("memprof-histogram", false);
		mScale = PGOOptions.Number(analyses, "memprof-mapping-scale", 3);
		mGranularity = mHistogram ? 8 : PGOOptions.Number(analyses, "memprof-mapping-granularity", 64);

		if ((func.mLinkage == .AvailableExternally) || func.Name.StartsWith("__memprof_"))
			return .All();
		if (PGOOptions.TryGet(analyses, "memprof-debug-func", let skipped) && (skipped == func.Name))
			return .All();
		bool isChanged = false;
		// +load of a class can run before the constructors of the module.
		if (func.Name.Contains(" load]"))
		{
			let builder = scope FoldingBuilder(func.mFirst.mFirst);
			builder.CreateCall(MemProfInstrumentation.GetFunction(mModule, MemProfInstrumentation.cInit, mContext.VoidType), .());
			isChanged = true;
		}
		DeclareCallbacks();
		let insts = scope List<Instruction>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (GetAccess(inst, ?) || InstCast.IsMemIntrinsic(inst))
					insts.Add(inst);
			}
		}
		if (insts.IsEmpty)
			return isChanged ? .None() : .All();
		LoadOffset(func);
		let first = (int64)PGOOptions.Number(analyses, "memprof-debug-min", uint64.MaxValue);
		let last = (int64)PGOOptions.Number(analyses, "memprof-debug-max", uint64.MaxValue);
		for (let inst in insts)
		{
			if ((first >= 0) && (last >= 0) && ((@inst.Index < first) || (@inst.Index > last)))
				continue;
			if (GetAccess(inst, let access))
				Instrument(inst, access);
			else
				ReplaceIntrinsic((CallBase)inst);
		}
		return .None();
	}

	void DeclareCallbacks()
	{
		let prefix = PGOOptions.TryGet(mAnalyses, "memprof-memory-access-callback-prefix", let given) ? given : "__memprof_";
		let pointer = mContext.GetPointer();
		IRFunction Get(StringView name, IRType result, params Span<IRType> parameters) =>
			MemProfInstrumentation.GetFunction(mModule, scope $"{prefix}{name}", result, params parameters);
		mCallbacks[0] = Get(mHistogram ? "hist_load" : "load", mContext.VoidType, mInt);
		mCallbacks[1] = Get(mHistogram ? "hist_store" : "store", mContext.VoidType, mInt);
		mMemmove = Get("memmove", pointer, pointer, pointer, mInt);
		mMemcpy = Get("memcpy", pointer, pointer, pointer, mInt);
		mMemset = Get("memset", pointer, pointer, mContext.Int32Type, mInt);
	}

	void LoadOffset(IRFunction func)
	{
		const String cName = "__memprof_shadow_memory_dynamic_address";
		var variable = mModule.GetGlobalVariable(cName);
		if (variable == null)
			variable = mModule.AddGlobal(cName, mInt, false, .External, null);
		if (((mModule.GetModuleFlag("PIC Level") as ConstantInt)?.ZExtValue ?? 0) == 0)
			variable.mDSOLocal = true;
		mOffset = scope FoldingBuilder(func.mFirst.mFirst).CreateLoad(mInt, variable);
	}

	bool GetAccess(Instruction inst, out Access access)
	{
		access = .();
		if (let memory = inst as MemoryInst)
		{
			switch (inst.mOpcode)
			{
			case .Load:
				if (!mReads)
					return false;
			case .Store:
				if (!mWrites)
					return false;
			case .AtomicRMW, .AtomicCmpXchg:
				if (!mAtomics)
					return false;
			default: return false;
			}
			access.mPointer = memory.Pointer;
			access.mType = memory.AccessType;
			access.mIsWrite = inst.mOpcode != .Load;
		}
		else if (let call = inst as CallBase)
		{
			let isStore = call.IntrinsicID == .MaskedStore;
			if ((!isStore && (call.IntrinsicID != .MaskedLoad)) || !(isStore ? mWrites : mReads))
				return false;
			access.mPointer = call.GetOperand(isStore ? 1 : 0);
			access.mMask = call.GetOperand(isStore ? 2 : 1);
			access.mType = isStore ? call.GetOperand(0).mType : call.mType;
			access.mIsWrite = isStore;
		}
		else
			return false;
		if ((access.mPointer.mType.AddressSpace != 0) || access.mPointer.IsSwiftError)
			return false;
		// The compiler's own variables do not count.
		if (let global = access.mPointer.StripInBoundsOffsets() as GlobalVariable)
		{
			let section = mTriple.IsWindows ? ".lprfc$M" : "__llvm_prf_cnts";
			if (((StringView)(global.mSection ?? "")).EndsWith(section) || global.Name.StartsWith("__llvm"))
				return false;
		}
		return true;
	}

	void Instrument(Instruction inst, Access access)
	{
		if (!mStack && (ValueTracking.GetUnderlyingObject(access.mPointer) is AllocaInst))
			return;
		if (access.mMask == null)
		{
			Count(inst, access.mPointer, access.mIsWrite);
			return;
		}
		let constants = access.mMask as ConstantAggregate;
		for (int i < (int)access.mType.NumElements)
		{
			var before = inst;
			if (constants != null)
			{
				if ((constants.GetOperand(i) as ConstantInt)?.IsNullValue ?? false)
					continue;
			}
			else
			{
				let element = scope FoldingBuilder(inst).CreateExtractElement(access.mMask, (uint64)i);
				BasicBlockUtils.SplitBlockAndInsertIfThenElse(element, inst, false, null, let block, ?);
				before = block.Terminator;
			}
			let builder = scope FoldingBuilder(before);
			Count(before, builder.CreateGEP(access.mType, access.mPointer, Value[?](mContext.GetInt(mInt, 0), mContext.GetInt(mInt, (uint64)i))), access.mIsWrite);
		}
	}

	void Count(Instruction before, Value pointer, bool isWrite)
	{
		let builder = scope FoldingBuilder(before);
		let address = builder.CreatePointerCast(pointer, mInt);
		if (mCalls)
		{
			builder.CreateCall(mCallbacks[isWrite ? 1 : 0], Value[?](address));
			return;
		}
		let type = mHistogram ? mContext.GetInt(8) : mContext.Int64Type;
		let masked = builder.CreateAnd(address, mContext.GetInt(mInt, ~(mGranularity - 1)));
		let shadow = builder.CreateIntToPtr(builder.CreateAdd(builder.CreateLShr(masked, mScale), mOffset), mContext.GetPointer());
		Value count = builder.CreateLoad(type, shadow);
		if (mHistogram)
		{
			// The small counters stop at their maximum.
			BasicBlockUtils.SplitBlockAndInsertIfThenElse(builder.CreateICmpULT(count, mContext.GetInt(type, 255)), before, false, null, let block, ?);
			builder.SetInsertPoint(block.Terminator);
		}
		count = builder.CreateAdd(count, mContext.GetInt(type, 1));
		builder.CreateStore(count, shadow);
	}

	void ReplaceIntrinsic(CallBase call)
	{
		let builder = scope FoldingBuilder(call);
		let size = builder.CreateIntCast(call.GetOperand(2), mInt, false);
		if ((call.IntrinsicID == .Memset) || (call.IntrinsicID == .MemsetInline))
			builder.CreateCall(mMemset, Value[?](call.GetOperand(0), builder.CreateIntCast(call.GetOperand(1), mContext.Int32Type, false), size));
		else
			builder.CreateCall((call.IntrinsicID == .Memmove) ? mMemmove : mMemcpy, Value[?](call.GetOperand(0), call.GetOperand(1), size));
		call.EraseFromParent();
	}
}

/// memprof-module: starts the library that collects the counts of memprof.
class ModuleMemProfilerPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let context = module.mContext;
		let type = context.GetFunction(context.VoidType, .());
		let init = MemProfInstrumentation.GetFunction(module, MemProfInstrumentation.cInit, context.VoidType);
		let constructor = ModuleUtils.CreateWithDefaultAttributes(module, "memprof.module_ctor", type, .Internal);
		constructor.AddFnAttr(.NoUnwind);
		ModuleUtils.SetKCFIType(module, constructor, "_ZTSFvvE");
		let block = new BasicBlock(context);
		constructor.Insert(block, null);
		ModuleUtils.AppendToUsed(module, constructor);
		let builder = scope FoldingBuilder(context);
		builder.SetInsertPoint(block);
		builder.CreateCall(init, .());
		if (PGOOptions.Is(analyses, "memprof-guard-against-version-mismatch", true))
			builder.CreateCall(MemProfInstrumentation.GetFunction(module, "__memprof_version_mismatch_check_v1", context.VoidType), .());
		builder.Insert(new Instruction(.Ret, context.VoidType));
		ModuleUtils.AppendToGlobalCtors(module, constructor, Triple(module.mTargetTriple).IsEmscripten ? 50 : 1);

		if (let file = module.GetModuleFlagMetadata("MemProfProfileFilename") as MDString)
			AddVariable(module, "__memprof_profile_filename", GetText(context, file.mString));
		ModuleUtils.AppendToCompilerUsed(module, AddVariable(module, "__memprof_histogram",
			context.GetInt(context.GetInt(1), PGOOptions.Is(analyses, "memprof-histogram") ? 1 : 0)));
		if (!PGOOptions.TryGet(analyses, "memprof-runtime-default-options", var options))
			options = "";
		AddVariable(module, "__memprof_default_options_str", GetText(context, options));
		return .None();
	}

	static Constant GetText(Context context, StringView text)
	{
		let bytes = scope String(text)..Append('\0');
		return context.GetString(bytes);
	}

	static GlobalVariable AddVariable(Module module, StringView name, Constant value)
	{
		let variable = module.AddGlobal(name, value.mType, true, .WeakAny, value);
		if (PGOOptions.SupportsComdat(module))
		{
			variable.mLinkage = .External;
			variable.mComdat = module.GetOrAddComdat(name);
		}
		return variable;
	}
}
