// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86IndirectThunks.cpp and llvm/include/llvm/CodeGen/IndirectThunks.h
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// The functions through which indirect calls and jumps go for retpolines and against load value injection.
static class X86IndirectThunks
{
	const String cRetpoline = "__llvm_retpoline_r11";
	const String cLVI = "__llvm_lvi_thunk_r11";

	/// Creates the functions that func needs and that do not exist yet. They are compiled like others, and Run fills them.
	public static void AddFunctions(MachineFunction func, List<IRFunction> added)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let name = func.mSource.Name;
		if (name.StartsWith("__llvm_retpoline_") || name.StartsWith("__llvm_lvi_thunk_"))
			return;
		if ((features.UseRetpolineIndirectCalls || features.UseRetpolineIndirectBranches) && !features.UseRetpolineExternalThunk)
			AddFunction(func.mSource.mModule, cRetpoline, added);
		if (features.UseLVIControlFlowIntegrity)
			AddFunction(func.mSource.mModule, cLVI, added);
	}

	static void AddFunction(Module module, StringView name, List<IRFunction> added)
	{
		for (let known in added)
		{
			if (known.Name == name)
				return;
		}
		let context = module.mContext;
		let func = module.AddFunction(name, context.GetFunction(context.VoidType, scope IRType[0]), .LinkOnceODR);
		func.mVisibility = .Hidden;
		func.mComdat = module.GetOrAddComdat(name);
		// Add attributes so that we don't create a frame, unwind information, or inline.
		func.AddFnAttr(.NoUnwind);
		func.AddFnAttr(.Naked);
		let block = func.AddBlock("entry");
		block.Insert(new Instruction(.Ret, context.VoidType));
		added.Add(func);
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		switch (func.mSource.Name)
		{
		case cLVI:
			// The value in the register is correct after the fence, even if it was loaded from memory.
			let block = func.FirstBlock;
			block.Clear();
			func.Build(block, null, X86.LFENCE, null);
			func.Build(block, null, X86.JMP64r, null).Reg(.(X86.R11));
			block.AddLiveIn(X86.R11);
		case cRetpoline: FillRetpoline(func);
		}
	}

	/// __llvm_retpoline_r11:
	///   callq .Lr11_call_target
	/// .Lr11_capture_spec:
	///   pause
	///   lfence
	///   jmp .Lr11_capture_spec
	/// .align 16
	/// .Lr11_call_target:
	///   movq %r11, (%rsp)
	///   retq
	static void FillRetpoline(MachineFunction func)
	{
		let entry = func.FirstBlock;
		entry.Clear();
		let capture = func.AddBlock(entry.mSource);
		let target = func.AddBlock(entry.mSource);
		let symbol = func.mContext.CreateTempSymbol();
		entry.AddLiveIn(X86.R11);
		func.Build(entry, null, X86.CALL64pcrel32, null).Add(.Symbol(symbol));
		// The verifier thinks that the call in the entry block falls through.
		entry.AddSuccessor(capture);
		// Stop the processor from speculating as fast as possible, whatever the implementation. PAUSE does that for Intel's, LFENCE for AMD's.
		func.Build(capture, null, X86.PAUSE, null);
		func.Build(capture, null, X86.LFENCE, null);
		func.Build(capture, null, X86.JMP_1, null).Block(capture);
		capture.mIsMachineBlockAddressTaken = true;
		capture.AddSuccessor(capture);
		target.AddLiveIn(X86.R11);
		target.mIsMachineBlockAddressTaken = true;
		target.mAlign = 16;
		// Overwrite the return address.
		let store = func.Build(target, null, X86.MOV64mr, null);
		X86InstrInfo.AddRegOffset(store, .(X86.RSP), false, 0).Reg(.(X86.R11));
		store.PreSymbol = symbol;
		func.Build(target, null, X86.RET64, null);
	}
}
