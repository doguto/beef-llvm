// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FloatingPoint.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Puts the registers FP0 to FP6 that the allocator has given out onto the x87 register stack. All blocks that an edge bundle joins agree on the contents.
class X86FloatingPoint
{
	/// A number for a value that no operand names.
	const int cScratch = 7;
	const int cNoSlot = -1;

	struct LiveBundle
	{
		/// The registers that are live.
		public uint32 mMask;
		/// Their order, from the top of the stack, once a block has set it.
		public int mFixCount;
		public uint8[8] mFixStack;
	}

	readonly MachineFunction mFunc;
	readonly MachinePassManager mManager;
	readonly TargetInstrInfo mInstrInfo;
	readonly EdgeBundles mBundles;
	LiveBundle[] mLive ~ delete _;

	// While going over a block
	MachineBasicBlock mBlock;
	/// From the bottom.
	int[8] mStack;
	int mCount;
	/// The place of each register in the stack.
	int[8] mSlots;

	this(MachineFunction func, MachinePassManager manager, EdgeBundles bundles)
	{
		mFunc = func;
		mManager = manager;
		mInstrInfo = func.mInstrInfo;
		mBundles = bundles;
		mLive = new .[bundles.Count];
	}

	/// The number of the register, or -1 if the operand is not one of FP0 to FP6.
	static int GetNumber(MachineOperand operand)
	{
		if (!operand.IsReg || !operand.Reg.IsPhysical)
			return -1;
		let number = (int)operand.Reg.Physical - X86.FP0;
		return ((number >= 0) && (number <= 6)) ? number : -1;
	}

	static bool Kills(MachineInstr inst, int number) => inst.KillsRegister((MCRegister)(X86.FP0 + number), null);

	// The stack

	bool IsLive(int number) => (mSlots[number] >= 0) && (mSlots[number] < mCount) && (mStack[mSlots[number]] == number);

	int GetEntry(int depth)
	{
		if (depth >= mCount)
			Runtime.FatalError("Access past stack top!");
		return mStack[mCount - 1 - depth];
	}

	MCRegister GetSTReg(int number) => (.)(mCount - 1 - mSlots[number] + X86.ST0);

	void Push(int number)
	{
		if (mCount >= 8)
			Runtime.FatalError("Stack overflow!");
		mStack[mCount] = number;
		mSlots[number] = mCount++;
	}

	void Pop()
	{
		if (mCount == 0)
			Runtime.FatalError("Cannot pop empty stack!");
		mSlots[mStack[--mCount]] = cNoSlot;
	}

	void MoveToTop(int number, MachineInstr before)
	{
		if (mSlots[number] == mCount - 1)
			return;
		let register = GetSTReg(number);
		let top = GetEntry(0);
		Swap!(mSlots[number], mSlots[top]);
		if (mSlots[top] >= mCount)
			Runtime.FatalError("Access past stack top!");
		Swap!(mStack[mSlots[top]], mStack[mCount - 1]);
		mFunc.Build(mBlock, before, X86.XCH_F, before?.mDebugLoc).Reg(register);
	}

	void DuplicateToTop(int number, int newNumber, MachineInstr before)
	{
		let register = GetSTReg(number);
		Push(newNumber);
		mFunc.Build(mBlock, before, X86.LD_Frr, before?.mDebugLoc).Reg(register);
	}

	/// Pops the top behind the instruction, or makes the instruction do it. Goes on to the last instruction for that.
	void PopAfter(ref MachineInstr inst)
	{
		Pop();
		let opcode = X87Tables.GetPop(inst.Opcode);
		if (opcode != -1)
		{
			inst.mDesc = mInstrInfo.Get(opcode);
			if ((opcode == X86.FCOMPP) || (opcode == X86.UCOM_FPPr))
				inst.RemoveOperand(0);
			inst.mDebugInstrNum = 0;
			return;
		}
		let debugLoc = inst.mDebugLoc;
		let status = inst.FindDef((MCRegister)X86.FPSW, null);
		if ((status >= 0) && !inst[status].IsDead)
		{
			// The pop would change the status before it is read.
			var next = inst.NextBundle;
			while ((next != null) && !X86InstrInfo.IsX87(next))
				next = next.NextBundle;
			if ((next != null) && next.ReadsRegister((MCRegister)X86.FPSW, null))
				inst = next;
		}
		inst = mFunc.Build(mBlock, inst.NextBundle, X86.ST_FPrr, debugLoc).Reg(X86.ST0);
	}

	void FreeAfter(ref MachineInstr inst, int number)
	{
		if (GetEntry(0) == number)
			PopAfter(ref inst);
		else
			inst = FreeBefore(inst.NextBundle, number);
	}

	/// Stores the top over the register, which pops one value.
	MachineInstr FreeBefore(MachineInstr before, int number)
	{
		let register = GetSTReg(number);
		let slot = mSlots[number];
		let top = mStack[mCount - 1];
		mStack[slot] = top;
		mSlots[top] = slot;
		mSlots[number] = cNoSlot;
		mCount--;
		return mFunc.Build(mBlock, before, X86.ST_FPrr, null).Reg(register);
	}

	/// Makes exactly the registers of the mask live.
	void AdjustLive(uint32 mask, MachineInstr before)
	{
		var defs = mask;
		uint32 kills = 0;
		for (int i < mCount)
		{
			let bit = (uint32)1 << mStack[i];
			if ((defs & bit) == 0)
				kills |= bit;
			else
				defs &= ~bit;
		}
		// Values that are not needed serve as undefined ones that are.
		while ((kills != 0) && (defs != 0))
		{
			let kill = MathExtras.CountTrailingZeros(kills);
			let def = MathExtras.CountTrailingZeros(defs);
			// The new register has no place yet.
			mStack[mSlots[kill]] = def;
			mSlots[def] = mSlots[kill];
			mSlots[kill] = cNoSlot;
			kills &= kills - 1;
			defs &= defs - 1;
		}
		if ((kills != 0) && (before != mBlock.mFirst))
		{
			var last = (before != null) ? before.PrevBundle : mBlock.LastBundle;
			while (mCount != 0)
			{
				let bit = (uint32)1 << GetEntry(0);
				if ((kills & bit) == 0)
					break;
				PopAfter(ref last);
				kills &= ~bit;
			}
		}
		for (; kills != 0; kills &= kills - 1)
			FreeBefore(before, MathExtras.CountTrailingZeros(kills));
		for (; defs != 0; defs &= defs - 1)
		{
			mFunc.Build(mBlock, before, X86.LD_F0, null);
			Push(MathExtras.CountTrailingZeros(defs));
		}
	}

	/// Puts these registers on top.
	void Shuffle(uint8[8] order, int count, MachineInstr before)
	{
		for (int i = count - 1; i >= 0; i--)
		{
			let old = GetEntry(i);
			if (order[i] == old)
				continue;
			MoveToTop(order[i], before);
			if (i > 0)
				MoveToTop(old, before);
		}
	}

	// Blocks

	uint32 GetLiveIns(bool removes)
	{
		uint32 mask = 0;
		for (int i = 0; i < mBlock.mLiveIns.Count;)
		{
			let number = (int)mBlock.mLiveIns[i].mRegister - X86.FP0;
			if ((number < 0) || (number > 6))
			{
				i++;
				continue;
			}
			mask |= (uint32)1 << number;
			if (removes)
				mBlock.mLiveIns.RemoveAt(i);
			else
				i++;
		}
		return mask;
	}

	void SetKillFlags(LiveRegUnits live)
	{
		live.Clear();
		live.AddLiveOuts(mBlock);
		for (var inst = mBlock.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.IsDebugInstr)
				continue;
			uint32 defs = 0;
			for (var operand in ref inst.mOperands)
			{
				let number = GetNumber(operand);
				if ((number < 0) || !operand.IsDef)
					continue;
				defs |= (uint32)1 << number;
				if (live.IsAvailable(operand.Reg.Physical))
					operand.IsDead = true;
			}
			for (var operand in ref inst.mOperands)
			{
				let number = GetNumber(operand);
				if ((number >= 0) && operand.IsUse && ((((defs >> number) & 1) != 0) || live.IsAvailable(operand.Reg.Physical)))
					operand.IsKill = true;
			}
			live.StepBackward(inst);
		}
	}

	void StartBlock()
	{
		mCount = 0;
		let live = ref mLive[mBundles.GetBundle(mBlock.mNumber, false)];
		if (live.mMask == 0)
			return;
		for (int i = live.mFixCount - 1; i >= 0; i--)
			Push(live.mFixStack[i]);
		// Another block with the same predecessor may need more.
		AdjustLive(GetLiveIns(true), mBlock.mFirst);
	}

	void FinishBlock()
	{
		if (mBlock.mSuccessors.IsEmpty)
			return;
		var live = ref mLive[mBundles.GetBundle(mBlock.mNumber, true)];
		let terminator = mBlock.FirstTerminator;
		AdjustLive(live.mMask, terminator);
		if (live.mMask == 0)
			return;
		if (live.mFixCount != 0)
		{
			Shuffle(live.mFixStack, live.mFixCount, terminator);
			return;
		}
		live.mFixCount = mCount;
		for (int i < mCount)
			live.mFixStack[i] = (.)GetEntry(i);
	}

	static bool IsFPReg(MachineOperand operand) => GetNumber(operand) >= 0;

	/// One of the values of X86II.FPTypeMask.
	static uint64 GetKind(MachineInstr inst)
	{
		if (inst.IsInlineAsm || inst.IsCall || (inst.IsCopy && (IsFPReg(inst[0]) || IsFPReg(inst[1]))) || (inst.IsImplicitDef && IsFPReg(inst[0])))
			return X86II.SpecialFP;
		if (inst.IsFakeUse && IsFPReg(inst[0]))
		{
			if (inst[0].IsKill)
				return X86II.SpecialFP;
			inst.RemoveOperand(0);
		}
		return inst.mDesc.mTSFlags & X86II.FPTypeMask;
	}

	void RunOnBlock(MachineBasicBlock block)
	{
		mBlock = block;
		StartBlock();
		let dead = scope List<int>();
		for (var inst = block.mFirst; inst != null; inst = inst.NextBundle)
		{
			let kind = GetKind(inst);
			if (kind == X86II.NotFP)
				continue;
			dead.Clear();
			for (let operand in ref inst.mOperands)
			{
				if (IsFPReg(operand) && operand.IsDef && operand.IsDead)
					dead.Add(GetNumber(operand));
			}
			// Each of these goes on to the last instruction that it has made.
			switch (kind)
			{
			case X86II.ZeroArgFP: ExpandLoad(inst);
			case X86II.OneArgFP: ExpandStore(ref inst);
			case X86II.OneArgFPRW: ExpandUnary(inst);
			case X86II.TwoArgFP: ExpandBinary(ref inst);
			case X86II.CompareFP: ExpandCompare(ref inst);
			case X86II.CondMovFP: ExpandCondMove(ref inst);
			default: ExpandSpecial(ref inst);
			}
			for (let number in dead)
			{
				if (IsLive(number))
					FreeAfter(ref inst, number);
			}
		}
		FinishBlock();
	}

	// Instructions

	void SetConcrete(MachineInstr inst)
	{
		inst.mDesc = mInstrInfo.Get(X87Tables.GetConcrete(inst.Opcode));
		inst.mDebugInstrNum = 0;
	}

	void ExpandLoad(MachineInstr inst)
	{
		let dest = GetNumber(inst[0]);
		inst.RemoveOperand(0);
		SetConcrete(inst);
		inst.ImplicitDef(X86.ST0);
		Push(dest);
	}

	/// Instructions that exist only in a form that pops.
	static bool AlwaysPops(int opcode)
	{
		switch (opcode)
		{
		case X86.IST_FP64m, X86.ISTT_FP16m, X86.ISTT_FP32m, X86.ISTT_FP64m, X86.ST_FP80m: return true;
		default: return false;
		}
	}

	/// Stores and comparisons with 0.
	void ExpandStore(ref MachineInstr inst)
	{
		let last = inst.mDesc.NumOperands - 1;
		let source = GetNumber(inst[last]);
		let isKill = Kills(inst, source);
		let opcode = X87Tables.GetConcrete(inst.Opcode);
		if (!isKill && AlwaysPops(opcode))
			DuplicateToTop(source, cScratch, inst);
		else
			MoveToTop(source, inst);
		inst.RemoveOperand(last);
		SetConcrete(inst);
		inst.ImplicitUse(X86.ST0);
		if (AlwaysPops(opcode))
			mCount--;
		else if (isKill)
			PopAfter(ref inst);
	}

	void ExpandUnary(MachineInstr inst)
	{
		let dest = GetNumber(inst[0]);
		let source = GetNumber(inst[1]);
		if (Kills(inst, source))
		{
			MoveToTop(source, inst);
			mCount--;
			Push(dest);
		}
		else
			DuplicateToTop(source, dest, inst);
		inst.RemoveOperand(1);
		inst.RemoveOperand(0);
		SetConcrete(inst);
	}

	void ExpandBinary(ref MachineInstr inst)
	{
		let dest = GetNumber(inst[0]);
		var first = GetNumber(inst[1]);
		let second = GetNumber(inst[2]);
		var killsFirst = Kills(inst, first);
		let killsSecond = Kills(inst, second);
		var top = GetEntry(0);
		// One of the operands has to be at the top, and one of them has to die, as the result replaces it.
		let hasTop = (first == top) || (second == top);
		if (!hasTop && (killsFirst || killsSecond))
		{
			top = killsFirst ? first : second;
			MoveToTop(top, inst);
		}
		else if (!killsFirst && !killsSecond)
		{
			DuplicateToTop(first, dest, inst);
			first = dest;
			top = dest;
			killsFirst = true;
		}
		let isTopFirst = top == first;
		let updatesTop = isTopFirst ? !killsSecond : !killsFirst;
		let other = isTopFirst ? second : first;
		let old = inst;
		inst = mFunc.Build(mBlock, old, X87Tables.GetBinary(old.Opcode, updatesTop, isTopFirst), old.mDebugLoc).Reg(GetSTReg(other));
		if (!old.MayRaiseFPException)
			inst.mFlags |= .NoFPExcept;
		mBlock.Erase(old);
		if (killsFirst && killsSecond && (first != second))
			PopAfter(ref inst);
		let slot = mSlots[updatesTop ? top : other];
		mStack[slot] = dest;
		mSlots[dest] = slot;
	}

	void ExpandCompare(ref MachineInstr inst)
	{
		let first = GetNumber(inst[0]);
		let second = GetNumber(inst[1]);
		let killsFirst = Kills(inst, first);
		let killsSecond = Kills(inst, second);
		MoveToTop(first, inst);
		inst[0].Reg = GetSTReg(second);
		inst.RemoveOperand(1);
		SetConcrete(inst);
		if (killsFirst)
			FreeAfter(ref inst, first);
		if (killsSecond && (first != second))
			FreeAfter(ref inst, second);
	}

	void ExpandCondMove(ref MachineInstr inst)
	{
		let first = GetNumber(inst[0]);
		let second = GetNumber(inst[2]);
		let killsSecond = Kills(inst, second);
		MoveToTop(first, inst);
		inst.RemoveOperand(0);
		inst.RemoveOperand(1);
		inst[0].Reg = GetSTReg(second);
		SetConcrete(inst);
		if ((first != second) && killsSecond)
			FreeAfter(ref inst, second);
	}

	void ExpandCall(MachineInstr inst)
	{
		uint32 returns = 0;
		bool clobbersStack = false;
		for (int i = 0; i < inst.NumOperands;)
		{
			let operand = ref inst[i];
			if (operand.IsRegMask && MachineOperand.Clobbers(operand.Mask, X86.FP0))
				clobbersStack = true;
			let number = GetNumber(operand);
			if (number < 0)
			{
				i++;
				continue;
			}
			if (operand.IsDef)
				returns |= (uint32)1 << number;
			inst.RemoveOperand(i);
		}
		if (!clobbersStack)
			return;
		while (mCount != 0)
			Pop();
		for (int i = MathExtras.CountTrailingZeros(~returns) - 1; i >= 0; i--)
			Push(i);
		if (returns != 0)
			inst.mDebugInstrNum = 0;
	}

	void ExpandReturn(MachineInstr inst)
	{
		int first = -1;
		int second = -1;
		uint32 live = 0;
		for (int i = 0; i < inst.NumOperands;)
		{
			let number = GetNumber(inst[i]);
			if (number < 0)
			{
				i++;
				continue;
			}
			if (first < 0)
				first = number;
			else
				second = number;
			live |= (uint32)1 << number;
			inst.RemoveOperand(i);
		}
		AdjustLive(live, inst);
		if (live == 0)
			return;
		if (second >= 0)
		{
			if (mCount == 1)
			{
				// Both are the same value.
				DuplicateToTop(first, cScratch, inst);
				first = cScratch;
			}
			if (GetEntry(0) == second)
				MoveToTop(first, inst);
		}
		mCount = 0;
	}

	void ExpandSpecial(ref MachineInstr inst)
	{
		if (inst.IsCall)
		{
			ExpandCall(inst);
			return;
		}
		if (inst.IsReturn)
		{
			ExpandReturn(inst);
			return;
		}
		if (inst.IsInlineAsm)
		{
			ExpandInlineAsm(ref inst);
			return;
		}
		if (inst.IsFakeUse)
		{
			FreeBefore(inst, GetNumber(inst[0]));
			inst.RemoveOperand(0);
			return;
		}
		if (inst.IsCopy)
		{
			let dest = GetNumber(inst[0]);
			let source = GetNumber(inst[1]);
			if (Kills(inst, source))
			{
				let slot = mSlots[source];
				mStack[slot] = dest;
				mSlots[dest] = slot;
			}
			else
				DuplicateToTop(source, dest, inst);
		}
		else if (inst.IsImplicitDef)
		{
			mFunc.Build(mBlock, inst, X86.LD_F0, inst.mDebugLoc);
			Push(GetNumber(inst[0]));
		}
		else
			Runtime.FatalError("Unknown SpecialFP instruction!");
		let previous = inst.PrevBundle;
		let next = inst.NextBundle;
		mBlock.Erase(inst);
		// Upstream leaves this instruction where there is nothing in front.
		inst = (previous != null) ? previous : mFunc.Build(mBlock, next, TargetOpcode.KILL, null);
	}

	static bool IsMask(uint32 value) => (value & (value + 1)) == 0;

	void Error(StringView message)
	{
		if (mManager.mError.IsEmpty)
			mManager.mError.Append(message);
	}

	void ExpandInlineAsm(ref MachineInstr inst)
	{
		// Registers that the constraints "t" and "u" name, by what they are for.
		uint32 uses = 0;
		uint32 defs = 0;
		uint32 clobbers = 0;
		// Operands with the constraint "f", which may be anywhere on the stack.
		let anywhere = scope List<int>();
		int count;
		for (int i = InlineAsmFlag.cFirstOperand; (i < inst.NumOperands) && inst[i].IsImm; i += 1 + count)
		{
			let flag = InlineAsmFlag(inst[i].Imm);
			count = flag.mCount;
			if ((count != 1) || !inst[i + 1].IsReg)
				continue;
			let number = (int)inst[i + 1].Reg.PhysicalOrNone - X86.FP0;
			if ((number < 0) || (number >= 8))
				continue;
			// The number of a class is only there in groups with registers.
			if (((flag.mKind <= .Clobber)) && (flag.RegClass >= 0))
			{
				anywhere.Add(i + 1);
				continue;
			}
			let bit = (uint32)1 << number;
			switch (flag.mKind)
			{
			case .RegUse: uses |= bit;
			case .RegDef, .RegDefEarlyClobber: defs |= bit;
			case .Clobber: clobbers |= bit;
			default:
			}
		}
		if (!IsMask(uses))
			Error("fixed input regs must be last on the x87 stack");
		if (!IsMask(defs))
			Error("output regs must be last on the x87 stack");
		if ((clobbers != 0) && !IsMask(defs | clobbers))
			Error("clobbers must be last on the x87 stack");
		let popped = uses & (defs | clobbers);
		if (!IsMask(popped))
			Error("implicitly popped regs must be last on the x87 stack");
		if (!mManager.mError.IsEmpty)
			return;

		// What the text does not pop has to be freed behind it.
		uint32 kills = 0;
		for (let operand in ref inst.mOperands)
		{
			if (IsFPReg(operand) && operand.IsUse && operand.IsKill)
				kills |= (uint32)1 << GetNumber(operand);
		}
		kills &= ~(defs | clobbers);

		Shuffle(.(0, 1, 2, 3, 4, 5, 6, 7), MathExtras.CountTrailingZeros(~uses), inst);
		for (int i < inst.NumOperands)
		{
			let number = GetNumber(inst[i]);
			if (number >= 0)
				inst[i].Reg = anywhere.Contains(i) ? GetSTReg(number) : (MCRegister)(X86.ST0 + number);
		}
		mCount -= MathExtras.CountTrailingZeros(~popped);
		for (int i = MathExtras.CountTrailingZeros(~defs) - 1; i >= 0; i--)
			Push(i);
		for (; kills != 0; kills &= kills - 1)
		{
			let number = MathExtras.CountTrailingZeros(kills);
			if (IsLive(number))
				FreeAfter(ref inst, number);
		}
	}

	// Function

	void Run()
	{
		let live = scope LiveRegUnits(mFunc.mRegisterInfo);
		for (let block in mFunc.Blocks)
		{
			mBlock = block;
			SetKillFlags(live);
			mLive[mBundles.GetBundle(block.mNumber, false)].mMask |= GetLiveIns(false);
		}
		let entry = mFunc.FirstBlock;
		var entryLive = ref mLive[mBundles.GetBundle(entry.mNumber, false)];
		// The first argument may come in st(0).
		if ((mFunc.mSource.mCallingConv == CallingConv.cX86RegCall) && (entryLive.mMask != 0))
			entryLive.mFixCount = 1;

		// Depth first, so that a predecessor comes before each block that can be reached.
		let done = scope HashSet<MachineBasicBlock>();
		let path = scope List<(MachineBasicBlock mBlock, int mNext)>();
		done.Add(entry);
		RunOnBlock(entry);
		path.Add((entry, 0));
		while (!path.IsEmpty)
		{
			var top = ref path.Back;
			if (top.mNext == top.mBlock.mSuccessors.Count)
			{
				path.PopBack();
				continue;
			}
			let next = top.mBlock.mSuccessors[top.mNext++];
			if (!done.Add(next))
				continue;
			RunOnBlock(next);
			path.Add((next, 0));
		}
		for (let block in mFunc.Blocks)
		{
			if (done.Add(block))
				RunOnBlock(block);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		bool isUsed = false;
		for (int i <= 6)
			isUsed |= !func.mRegInfo.IsUnusedNoDebug((MCRegister)(X86.FP0 + i));
		if (isUsed)
			scope X86FloatingPoint(func, manager, scope:: EdgeBundles(func)).Run();
	}
}
