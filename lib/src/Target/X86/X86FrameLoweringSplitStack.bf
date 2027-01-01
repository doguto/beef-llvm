// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FrameLowering.cpp: split stacks and the prologue of HiPE, for Linux
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86FrameLowering
{
	/// The stack limit in the TCB is set to this many bytes above the actual stack limit.
	const int cSplitStackAvailable = 256;

	/// Puts two blocks in front of the prologue, which has their live registers too.
	static (MachineBasicBlock first, MachineBasicBlock second) AddBlocksBefore(MachineFunction func, MachineBasicBlock prologue)
	{
		// To support shrink-wrapping we would need to insert the new blocks at the right place and update the branches to the prologue.
		Runtime.Assert(func.FirstBlock == prologue, "Shrink-wrapping not supported yet");
		(MachineBasicBlock first, MachineBasicBlock second) result = (null, null);
		result.second = func.CreateBlock();
		result.first = func.CreateBlock();
		for (let liveIn in prologue.mLiveIns)
		{
			result.second.mLiveIns.Add(liveIn);
			result.first.mLiveIns.Add(liveIn);
		}
		func.InsertBlock(result.second, func.FirstBlock);
		func.InsertBlock(result.first, func.FirstBlock);
		return result;
	}

	static bool HasNestArgument(IRFunction func)
	{
		for (let arg in func.mArgs)
		{
			if (arg.HasUses && arg.HasAttribute(.Nest))
				return true;
		}
		return false;
	}

	/// A register for the prologue, which has no argument.
	static MCRegister GetScratchRegister(MachineFunction func, bool is64Bit, bool isLP64)
	{
		let convention = func.mSource.mCallingConv;
		if (convention == CallingConv.cHiPE)
			return is64Bit ? X86.R14 : X86.EBX;
		if (is64Bit)
			return isLP64 ? X86.R11 : X86.R11D;
		let isNested = HasNestArgument(func.mSource);
		if ((convention == CallingConv.cX86FastCall) || (convention == CallingConv.cFast) || (convention == CallingConv.cTail))
		{
			if (isNested)
				CodeGenError.Fatal("Segmented stacks does not support fastcall with nested function.");
			return X86.EAX;
		}
		return isNested ? X86.EDX : X86.ECX;
	}

	/// Lets the function get more stack from __morestack of libgcc if the stack is too small.
	public override void AdjustForSegmentedStacks(MachineFunction func, MachineBasicBlock prologue)
	{
		let source = func.mSource;
		if (source.mValueType.mVarArg)
			CodeGenError.Fatal("Segmented stacks do not support vararg functions.");
		if (!mSubtarget.IsTargetLinux && !mSubtarget.IsOSWindows)
			CodeGenError.Fatal("Segmented stacks not supported on this platform.");
		if (!func.mFrame.NeedsSplitStackPrologue)
			return;
		let isLP64 = mSubtarget.IsTarget64BitLP64;
		let stackSize = (int64)func.mFrame.mStackSize;
		// We need to know if the function has a nest argument only in 64-bit mode.
		let isNested = mIs64Bit && HasNestArgument(source);
		let (check, allocate) = AddBlocksBefore(func, prologue);
		if (isNested)
			allocate.AddLiveIn(isLP64 ? X86.R10 : X86.R10D);

		// When the frame size is less than 256 we just compare the stack boundary directly to the value of the stack pointer, per gcc.
		var limit = Register(isLP64 ? X86.RSP : X86.ESP);
		if (stackSize >= cSplitStackAvailable)
		{
			limit = GetScratchRegister(func, mIs64Bit, isLP64);
			func.Build(check, null, isLP64 ? X86.LEA64r : mIs64Bit ? X86.LEA64_32r : X86.LEA32r).Def(limit).Use(mIs64Bit ? X86.RSP : X86.ESP).Imm(1).Use(.None).Imm(-stackSize).Use(.None);
		}
		// Read the limit off the current stacklet off the stack_guard location.
		// On Windows that is pvArbitrary, which is reserved for the application.
		let isWindows = mSubtarget.IsOSWindows;
		func.Build(check, null, isLP64 ? X86.CMP64rm : X86.CMP32rm).Use(limit).Use(.None).Imm(mIs64Bit ? 1 : 0).Use(.None)
			.Imm(isWindows ? (mIs64Bit ? 0x28 : 0x14) : isLP64 ? 0x70 : mIs64Bit ? 0x40 : 0x30).Use((mIs64Bit != isWindows) ? X86.FS : X86.GS);
		// This jump is taken if SP >= (Stacklet Limit + Stack Space required). It jumps to normal execution of the function body.
		func.Build(check, null, X86.JCC_1).Block(prologue).Imm(X86.COND_A);

		// 64-bit code passes the stack frame size in r10 and the argument size in r11. Functions with nested arguments use r10, so it needs to be saved across the call.
		let reg10 = Register(isLP64 ? X86.R10 : X86.R10D);
		if (isNested)
			func.Build(allocate, null, isLP64 ? X86.MOV64rr : X86.MOV32rr).Def(Register(isLP64 ? X86.RAX : X86.EAX)).Use(reg10);
		int GetMoveOpcode(int64 value) => !isLP64 ? X86.MOV32ri : ((value >= 0) && (value <= uint32.MaxValue)) ? X86.MOV32ri64 :
			((value >= int32.MinValue) && (value < 0)) ? X86.MOV64ri32 : X86.MOV64ri;
		let argumentSize = Info(func).mArgumentStackSize;
		if (mIs64Bit)
		{
			func.Build(allocate, null, GetMoveOpcode(stackSize)).Def(reg10).Imm(stackSize);
			func.Build(allocate, null, GetMoveOpcode(argumentSize)).Def(Register(isLP64 ? X86.R11 : X86.R11D)).Imm(argumentSize);
		}
		else
		{
			func.Build(allocate, null, X86.PUSH32i).Imm(argumentSize);
			func.Build(allocate, null, X86.PUSH32i).Imm(stackSize);
		}

		if (mIs64Bit && func.TargetMachine.mCodeModel == .Large)
		{
			// Under the large code model, we cannot assume that __morestack lives within 2^31 bytes of the call site, so we cannot use pc-relative addressing. We
			// cannot perform the call via a temporary register, as all suitable registers may be used, nor use the stack, because __morestack manipulates it
			// directly. To avoid these issues, perform an indirect call via a read-only memory location containing the address.
			if (mSubtarget.UseIndirectThunkCalls)
				CodeGenError.Fatal("Emitting morestack calls on 64-bit with the large code model and thunks not yet implemented.");
			func.Build(allocate, null, X86.CALL64m).Use(X86.RIP).Imm(0).Use(.None).Add(.External("__morestack_addr")).Use(.None);
		}
		else
			func.Build(allocate, null, mIs64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32).Add(.External("__morestack"));
		func.Build(allocate, null, isNested ? X86.MORESTACK_RET_RESTORE_R10 : X86.MORESTACK_RET);

		allocate.AddSuccessor(prologue);
		check.AddSuccessor(allocate, .Zero);
		check.AddSuccessor(prologue, .One);
	}

	/// Looks up a parameter of the Erlang Runtime System in the named metadata node !hipe.literals, which has pairs of a name and a value.
	static int GetHiPELiteral(NamedMDNode literals, StringView name)
	{
		for (let node in literals.mOperands)
		{
			if (node.mOperands.Count != 2)
				continue;
			let text = node.mOperands[0] as MDString;
			let value = (node.mOperands[1] as ValueAsMetadata)?.mValue as ConstantInt;
			if ((text != null) && (value != null) && (text.mString == name))
				return (.)(uint32)value.mValue.ZExtValue;
		}
		CodeGenError.Fatal(scope $"HiPE literal {name} required but not provided");
	}

	/// Erlang programs may need a special prologue to handle the stack size they might need at runtime. That is because Erlang/OTP does not implement a C stack but
	/// uses a custom implementation of hybrid stack/heap architecture. (for more information see Eric Stenman's Ph.D. thesis:
	/// http://publications.uu.se/uu/fulltext/nbn_se_uu_diva-2688.pdf)
	///
	/// CheckStack:
	///       temp0 = sp - MaxStack
	///       if( temp0 < SP_LIMIT(P) ) goto IncStack else goto OldStart
	/// OldStart:
	///       ...
	/// IncStack:
	///       call inc_stack   # doubles the stack space
	///       temp0 = sp - MaxStack
	///       if( temp0 < SP_LIMIT(P) ) goto IncStack else goto OldStart
	public override void AdjustForHiPEPrologue(MachineFunction func, MachineBasicBlock prologue)
	{
		let registerArgs = mIs64Bit ? 6 : 5;
		NamedMDNode literals = null;
		for (let named in func.mSource.mModule.mNamedMetadata)
		{
			if (named.mName == "hipe.literals")
				literals = named;
		}
		if (literals == null)
			CodeGenError.Fatal("Can't generate HiPE prologue without runtime parameters");
		let leafWords = GetHiPELiteral(literals, mIs64Bit ? "AMD64_LEAF_WORDS" : "X86_LEAF_WORDS");
		var maxStack = (int)func.mFrame.mStackSize + (Math.Max(func.mSource.mArgs.Count - registerArgs, 0) + 1) * mSlotSize;
		// Compute the largest caller's frame that is needed to fit the callees' frames. It has
		// a) the fixed frame size, which is the space needed for all spilled temps,
		// b) outgoing on-stack parameter areas, and
		// c) the minimum stack space this function needs to make available for the functions it calls (a tunable ABI property).
		if (func.mFrame.mHasCalls)
		{
			int more = 0;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					// Only take account of global function calls (no closures etc.).
					if (!inst.IsCall || !inst[0].IsGlobal)
						continue;
					let callee = inst[0].Global as IRFunction;
					if (callee == null)
						continue;
					// Primitive and built-in functions are executed on another stack. Their names either start with "erlang."/"bif_" or do not have a ".", such as a
					// simple <Module>.<Function>.<Arity>, or an "_", such as the BIF "suspend_0".
					let name = StringView(callee.mName);
					if (name.Contains("erlang.") || name.Contains("bif_") || !(name.Contains('.') || name.Contains('_')))
						continue;
					let arity = Math.Max(callee.mArgs.Count - registerArgs, 0);
					if (leafWords - 1 > arity)
						more = Math.Max(more, (leafWords - 1 - arity) * mSlotSize);
				}
			}
			maxStack += more;
		}
		// If the stack frame needed is larger than the guaranteed then runtime checks and calls to "inc_stack_0" BIF should be inserted in the assembly prologue.
		if (maxStack <= leafWords * mSlotSize)
			return;
		let (check, increase) = AddBlocksBefore(func, prologue);
		let limitOffset = GetHiPELiteral(literals, "P_NSP_LIMIT");
		void Compare(MachineBasicBlock block)
		{
			let scratch = GetScratchRegister(func, mIs64Bit, mHas64BitPointers);
			func.Build(block, null, mIs64Bit ? X86.LEA64r : X86.LEA32r).Def(scratch).Use(mIs64Bit ? X86.RSP : X86.ESP).Imm(1).Use(.None).Imm(-maxStack).Use(.None);
			// The limit is in a fixed heap location (pointed by BP).
			func.Build(block, null, mIs64Bit ? X86.CMP64rm : X86.CMP32rm).Use(scratch).Use(mIs64Bit ? X86.RBP : X86.EBP).Imm(1).Use(.None).Imm(limitOffset).Use(.None);
		}
		Compare(check);
		func.Build(check, null, X86.JCC_1).Block(prologue).Imm(X86.COND_AE);
		func.Build(increase, null, mIs64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32).Add(.External("inc_stack_0"));
		Compare(increase);
		func.Build(increase, null, X86.JCC_1).Block(increase).Imm(X86.COND_LE);
		check.AddSuccessor(prologue, .Get(99, 100));
		check.AddSuccessor(increase, .Get(1, 100));
		increase.AddSuccessor(prologue, .Get(99, 100));
		increase.AddSuccessor(increase, .Get(1, 100));
	}
}
