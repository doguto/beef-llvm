// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/EntryExitInstrumenter.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// Calls a function of a profiler where functions start and end, as attributes ask for.
class EntryExitInstrumenterPass : FunctionPass
{
	/// Whether to look at the attributes for functions after inlining.
	bool mPostInlining;

	public this(bool postInlining)
	{
		mPostInlining = postInlining;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// The assembly of a naked function may expect the registers of the arguments to be intact. Functions that are available
		// externally may have no other definition.
		if (func.HasFnAttribute(.Naked) || (func.mLinkage == .AvailableExternally))
			return PreservedAnalyses.All();
		String entryAttribute = mPostInlining ? "instrument-function-entry-inlined" : "instrument-function-entry";
		String exitAttribute = mPostInlining ? "instrument-function-exit-inlined" : "instrument-function-exit";
		let entry = scope String(func.GetFnAttribute(entryAttribute)?.mString ?? "");
		let exit = scope String(func.GetFnAttribute(exitAttribute)?.mString ?? "");
		if (entry.IsEmpty && exit.IsEmpty)
			return PreservedAnalyses.All();
		let program = func.Subprogram;
		// The attributes go, so that another run does nothing.
		if (!entry.IsEmpty)
		{
			InsertCall(func, entry, func.mFirst.FirstInsertionPoint,
				(program != null) ? DebugInfo.GetLocation(func.Context, DebugInfo.GetNumber(program, "scopeLine"), 0, program, null, false) : null);
			func.RemoveFnAttr(entryAttribute);
		}
		if (!exit.IsEmpty)
		{
			for (var block = func.mFirst; block != null; block = block.mNext)
			{
				var place = block.Terminator;
				if (place.mOpcode != .Ret)
					continue;
				let call = place.mPrev as CallBase;
				if ((call != null) && call.IsMustTailCall)
					place = call;
				var location = place.DebugLoc;
				if ((location == null) && (program != null))
					location = DebugInfo.GetLocation(func.Context, 0, 0, program, null, false);
				InsertCall(func, exit, place, location);
			}
			func.RemoveFnAttr(exitAttribute);
		}
		return PreservedAnalyses.None();
	}

	static void InsertCall(IRFunction func, StringView name, Instruction before, MDNode location)
	{
		let module = func.mModule;
		let context = func.Context;
		let builder = scope FoldingBuilder(before);
		CallBase Call(IRType type, Span<Value> args)
		{
			let callee = module.GetNamed(name) ?? module.AddFunction(name, type);
			let call = builder.CreateCall(type, callee, args);
			call.DebugLoc = location;
			return call;
		}
		switch (name)
		{
		case "mcount", ".mcount", "llvm.arm.gnu.eabi.mcount", "\x01_mcount", "\x01mcount", "__mcount", "_mcount", "__cyg_profile_func_enter_bare":
			let triple = module.mTargetTriple ?? "";
			let pointer = context.GetPointer();
			if (triple.StartsWith("riscv") || triple.StartsWith("aarch64") || triple.StartsWith("arm64") || triple.StartsWith("loongarch"))
			{
				// The function cannot find out itself where its caller returns to.
				let address = builder.CreateIntrinsic(.Returnaddress, default, scope Value[](builder.GetInt32(0)), .(), "");
				((Instruction)address).DebugLoc = location;
				Call(context.GetFunction(context.VoidType, scope IRType[](pointer)), scope Value[](address));
				return;
			}
			if (triple.StartsWith("s390x"))
			{
				// The prologue has the call.
				func.AddFnAttr("systemz-instrument-function-entry", name);
				return;
			}
			if (triple.StartsWith("powerpc") && triple.Contains("aix") && (name == "__mcount"))
				BeefLLVM.CodeGen.CodeGenError.Fatal(scope $"{name} for {triple} is not supported yet");
			Call(context.GetFunction(context.VoidType, default), default);
		case "__cyg_profile_func_enter", "__cyg_profile_func_exit":
			let pointer = context.GetPointer();
			let type = context.GetFunction(context.VoidType, scope IRType[](pointer, pointer));
			// Comes before the intrinsic in the module.
			if (module.GetNamed(name) == null)
				module.AddFunction(name, type);
			let address = builder.CreateIntrinsic(.Returnaddress, default, scope Value[](builder.GetInt32(0)), .(), "");
			((Instruction)address).DebugLoc = location;
			Call(type, scope Value[](func, address));
		default:
			// Others expect arguments that nothing here knows.
			BeefLLVM.CodeGen.CodeGenError.Fatal(scope $"Unknown instrumentation function: '{name}'");
		}
	}
}
