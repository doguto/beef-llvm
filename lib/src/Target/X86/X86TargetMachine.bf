// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetMachine.cpp and llvm/lib/CodeGen/CodeGenTargetMachineImpl.cpp
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

static class X86TargetMachine
{
	public const String cDataLayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

	/// Whether there is code generation for a triple.
	public static bool IsSupported(StringView triple) => triple.IsEmpty || (triple.StartsWith("x86_64") && !triple.Contains("windows") && !triple.Contains("win32") &&
		!triple.Contains("darwin") && !triple.Contains("macos") && !triple.EndsWith("x32"));

	/// Compiles a module and sends the result to a streamer.
	public static Result<void> EmitModule(Module module, MCStreamer streamer, String error)
	{
		let triple = module.mTargetTriple;
		if (!IsSupported(triple))
		{
			error.AppendF($"target '{triple}' is not supported yet");
			return .Err;
		}
		if (module.mDataLayout.mText != cDataLayout)
		{
			error.AppendF($"data layout '{module.mDataLayout.mText}' does not fit the target");
			return .Err;
		}
		let instrInfo = scope X86SimpleTarget();
		let printer = scope X86AsmPrinter(module, streamer);
		bool failed = false;
		printer.Run(scope [&] (source) =>
			{
				if (failed)
					return;
				let features = scope X86Subtarget(source, null);
				let subtarget = scope X86CodeGenSubtarget(features);
				let func = scope MachineFunction(source, streamer.mContext, subtarget);
				if (X86ISel.Run(func, module, printer, error) case .Err)
				{
					failed = true;
					return;
				}
				SimpleDeadMachineInstructionElim.Run(func, instrInfo);
				SimpleRegAllocBasic.Run(func, instrInfo);
				instrInfo.LowerFrame(func);
				if (streamer.mContext.HadError)
					failed = true;
				else
					printer.EmitFunction(func);
			});
		for (let message in streamer.mContext.Errors)
		{
			if (!error.IsEmpty)
				error.Append('\n');
			error.Append(message);
		}
		return error.IsEmpty ? .Ok : .Err;
	}
}
