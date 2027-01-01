// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86IndirectThunks.cpp and llvm/include/llvm/CodeGen/IndirectThunks.h
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// The functions through which indirect calls and jumps go for retpolines and against load value injection.
static class X86IndirectThunks
{
	const String cRetpoline = "__llvm_retpoline_r11";
	/// Calls in 32-bit code can need any of these registers.
	static (StringView, MCRegister)[4] sRetpolines32 = .(("__llvm_retpoline_eax", X86.EAX), ("__llvm_retpoline_ecx", X86.ECX), ("__llvm_retpoline_edx", X86.EDX),
		("__llvm_retpoline_edi", X86.EDI));
	const String cLVI = "__llvm_lvi_thunk_r11";

	/// Creates the functions that func needs and that do not exist yet. They are compiled like others, and Run fills them.
	public static void AddFunctions(MachineFunction func, List<IRFunction> added)
	{
		let features = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		let name = func.mSource.Name;
		if (name.StartsWith("__llvm_retpoline_") || name.StartsWith("__llvm_lvi_thunk_"))
			return;
		if ((features.UseRetpolineIndirectCalls || features.UseRetpolineIndirectBranches) && !features.UseRetpolineExternalThunk)
		{
			if (features.Is64Bit)
				AddFunction(func.mSource.mModule, cRetpoline, added);
			else
			{
				for (let (name, register) in sRetpolines32)
					AddFunction(func.mSource.mModule, name, added);
			}
		}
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
		case cRetpoline: FillRetpoline(func, X86.R11);
		default:
			for (let (name, register) in sRetpolines32)
			{
				if (func.mSource.Name == name)
					FillRetpoline(func, register);
			}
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
	static void FillRetpoline(MachineFunction func, MCRegister register)
	{
		let is64Bit = X86RegisterInfo.Of(func).mIs64Bit;
		let entry = func.FirstBlock;
		entry.Clear();
		let capture = func.AddBlock(entry.mSource);
		let target = func.AddBlock(entry.mSource);
		let symbol = func.mContext.CreateTempSymbol();
		entry.AddLiveIn(register);
		func.Build(entry, null, is64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32, null).Add(.Symbol(symbol));
		// The verifier thinks that the call in the entry block falls through.
		entry.AddSuccessor(capture);
		// Stop the processor from speculating as fast as possible, whatever the implementation. PAUSE does that for Intel's, LFENCE for AMD's.
		func.Build(capture, null, X86.PAUSE, null);
		func.Build(capture, null, X86.LFENCE, null);
		func.Build(capture, null, X86.JMP_1, null).Block(capture);
		capture.mIsMachineBlockAddressTaken = true;
		capture.AddSuccessor(capture);
		target.AddLiveIn(register);
		target.mIsMachineBlockAddressTaken = true;
		target.mAlign = 16;
		// Overwrite the return address.
		let store = func.Build(target, null, is64Bit ? X86.MOV64mr : X86.MOV32mr, null);
		X86InstrInfo.AddRegOffset(store, .(is64Bit ? X86.RSP : X86.ESP), false, 0).Reg(.(register));
		store.PreSymbol = symbol;
		func.Build(target, null, is64Bit ? X86.RET64 : X86.RET32, null);
	}
}
