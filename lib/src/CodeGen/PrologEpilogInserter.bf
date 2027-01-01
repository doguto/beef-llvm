// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PrologEpilogInserter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Makes prologues and epilogues, gives the objects of the frame their places, and replaces them by addresses.
/// For stacks that grow down, without register scavenging, which means that all offsets have to fit into the instructions.
class PrologEpilogInserter
{
	/// Which registers zero-call-used-regs is about.
	enum ZeroRegsKind
	{
		case None = 0, OnlyGPR = 1, OnlyUsed = 2, OnlyArg = 4;
	}

	MachineFunction mFunc;
	MachineFrameInfo mFrame;
	TargetFrameLowering mLowering;
	TargetRegisterInfo mRegisterInfo;
	TargetInstrInfo mInstrInfo;
	List<MachineBasicBlock> mSaveBlocks = new .() ~ delete _;
	List<MachineBasicBlock> mRestoreBlocks = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mFrame = func.mFrame;
		mLowering = func.mFrameLowering;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		scope PrologEpilogInserter(func).Insert();
	}

	void Insert()
	{
		let isNaked = mFunc.mSource.HasFnAttribute(.Naked);
		mLowering.SpillFramePointers(mFunc);
		CalculateCallFrameInfo();
		CalculateSaveRestoreBlocks();
		// Debug values that should not be moved by the insertion of prologue code.
		let stashed = scope List<(MachineBasicBlock mBlock, List<MachineInstr> mValues)>();
		defer
		{
			for (let entry in stashed)
				delete entry.mValues;
		}
		for (let block in mSaveBlocks)
		{
			let values = new List<MachineInstr>();
			StashEntryDebugValues(block, values);
			stashed.Add((block, values));
		}
		SpillCalleeSavedRegs(isNaked);
		mLowering.ProcessBeforeFrameFinalized(mFunc);
		CalculateFrameObjectOffsets();
		if (!isNaked)
			InsertPrologEpilogCode();
		for (let (block, values) in stashed)
		{
			let first = block.mFirst;
			for (let inst in values)
				block.Insert(inst, first);
		}
		mLowering.ProcessBeforeFrameIndicesReplaced(mFunc);
		if (mLowering.NeedsFrameIndexResolution(mFunc))
			ReplaceFrameIndices();
		DeleteAndClearItems!(mFrame.mSavePoints);
		DeleteAndClearItems!(mFrame.mRestorePoints);
	}

	void CalculateCallFrameInfo()
	{
		let instructions = scope List<MachineInstr>();
		mFrame.ComputeMaxCallFrameSize(mFunc, instructions);
		// They must stay until frame indices are replaced if these depend on them.
		if (!mLowering.CanSimplifyCallFramePseudos(mFunc))
			return;
		for (let inst in instructions)
			mLowering.EliminateCallFramePseudo(mFunc, inst.mParent, inst);
		for (let block in mFunc.Blocks)
			block.mCallFrameSize = 0;
	}

	void CalculateSaveRestoreBlocks()
	{
		// Shrink wrapping has found better places.
		if (!mFrame.mSavePoints.IsEmpty)
		{
			if ((mFrame.mSavePoints.Count != 1) || (mFrame.mRestorePoints.Count != 1))
				CodeGenError.Fatal("several save or restore points are not supported yet");
			mSaveBlocks.Add(mFrame.mSavePoints[0].mBlock);
			let block = mFrame.mRestorePoints[0].mBlock;
			// A block without successors that does not return ends with something like a trap.
			if (!block.mSuccessors.IsEmpty || block.IsReturnBlock)
				mRestoreBlocks.Add(block);
			return;
		}
		mSaveBlocks.Add(mFunc.FirstBlock);
		for (let block in mFunc.Blocks)
		{
			if (block.mIsEHFuncletEntry)
				mSaveBlocks.Add(block);
			if (block.IsReturnBlock)
				mRestoreBlocks.Add(block);
		}
	}

	// Callee-saved registers

	void AssignCalleeSavedSpillSlots(BitVector saved)
	{
		let calleeSaved = scope BitVector();
		calleeSaved.Resize(mRegisterInfo.NumRegisters);
		for (let register in mFunc.mRegInfo.CalleeSavedRegs)
			calleeSaved.Add(register);
		let infos = scope List<CalleeSavedInfo>();
		for (let register in mFunc.mRegInfo.CalleeSavedRegs)
		{
			if (!saved[register])
				continue;
			// Saving a larger register is enough.
			bool isCovered = false;
			for (let around in mRegisterInfo.SuperRegs(register))
				isCovered |= saved[around] && calleeSaved[around];
			if (!isCovered)
				infos.Add(.(register));
		}
		mLowering.AssignCalleeSavedSpillSlots(mFunc, infos);
		mFrame.mCalleeSaved.Set(infos);
	}

	/// Saved registers are live into all blocks that are not between prologue and epilogue.
	void UpdateLiveness()
	{
		let visited = scope HashSet<MachineBasicBlock>();
		let order = scope List<MachineBasicBlock>();
		let worklist = scope List<MachineBasicBlock>();
		void Visit(MachineBasicBlock block)
		{
			if (visited.Add(block))
				order.Add(block);
		}
		let entry = mFunc.FirstBlock;
		let save = mFrame.mSavePoints.IsEmpty ? entry : mFrame.mSavePoints[0].mBlock;
		let restore = mFrame.mRestorePoints.IsEmpty ? null : mFrame.mRestorePoints[0].mBlock;
		if (entry != save)
		{
			worklist.Add(entry);
			Visit(entry);
		}
		Visit(save);
		if (restore != null)
			worklist.Add(restore);
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			// The region starts there. A region of one block ends there as well.
			if ((block == save) && (save != restore))
				continue;
			for (let successor in block.mSuccessors)
			{
				if (visited.Contains(successor))
					continue;
				Visit(successor);
				worklist.Add(successor);
			}
		}
		for (let info in mFrame.mCalleeSaved)
		{
			if (info.IsSpilledToReg)
				CodeGenError.Fatal("saving registers in other registers is not supported yet");
			if (mFunc.mRegInfo.IsReserved(info.mRegister))
				continue;
			for (let block in order)
			{
				if (!block.IsLiveIn(info.mRegister))
					block.AddLiveIn(info.mRegister);
			}
		}
	}

	void SpillCalleeSavedRegs(bool isNaked)
	{
		let saved = scope BitVector();
		mLowering.DetermineCalleeSaves(mFunc, saved);
		AssignCalleeSavedSpillSlots(saved);
		if (isNaked)
			return;
		mFrame.mIsCalleeSavedValid = true;
		if (mFrame.mCalleeSaved.IsEmpty)
			return;
		for (let block in mSaveBlocks)
			mLowering.SpillCalleeSavedRegisters(block, block.mFirst, mFrame.mCalleeSaved);
		UpdateLiveness();
		for (let block in mRestoreBlocks)
			mLowering.RestoreCalleeSavedRegisters(block, block.FirstTerminator, mFrame.mCalleeSaved);
	}

	// Layout

	void PlaceObject(int index, ref int64 offset, ref uint64 maxAlign)
	{
		var object = ref mFrame[index];
		maxAlign = Math.Max(maxAlign, object.mAlign);
		offset = (.)MathExtras.AlignTo((.)(offset + object.mSize), object.mAlign);
		object.mOffset = -offset;
	}

	void CalculateFrameObjectOffsets()
	{
		let localAreaOffset = -mLowering.mLocalAreaOffset;
		int64 offset = localAreaOffset;
		// Fixed objects have their places.
		for (int i = mFrame.IndexBegin; i < 0; i++)
		{
			if (mFrame[i].mStackID == 0)
				offset = Math.Max(offset, -mFrame[i].mOffset);
		}
		var maxAlign = mFrame.mMaxAlign;
		for (int i = mFrame.IndexBegin; i < mFrame.IndexEnd; i++)
		{
			if (mFrame[i].mIsCalleeSaved && (mFrame[i].mStackID == 0))
				PlaceObject(i, ref offset, ref maxAlign);
		}
		// Slots for scavenged registers must be near the register that addresses them.
		let slotsFirst = mLowering.HasFP(mFunc) && !mRegisterInfo.HasStackRealignment(mFunc);
		if (slotsFirst)
		{
			for (let slot in mFrame.mScavengingSlots)
				PlaceObject(slot, ref offset, ref maxAlign);
		}
		let isLocalBlockUsed = mFrame.mUseLocalStackAllocationBlock;
		if (isLocalBlockUsed)
		{
			offset = (.)MathExtras.AlignTo((.)offset, mFrame.mLocalFrameMaxAlign);
			for (let (index, local) in mFrame.mLocalObjects)
				mFrame[index].mOffset = local - offset;
			offset += mFrame.mLocalFrameSize;
			maxAlign = Math.Max(maxAlign, mFrame.mLocalFrameMaxAlign);
		}
		let protector = mFrame.mStackProtectorIndex;
		// The registration node for exception handling.
		let registration = (mFunc.mWinEHInfo != null) ? mFunc.mWinEHInfo.mEHRegNodeFrameIndex : WinEHFuncInfo.cNone;
		bool IsPlaced(int index)
		{
			let object = ref mFrame[index];
			return (object.mIsPreAllocated && isLocalBlockUsed) || object.mIsCalleeSaved || object.IsDead || (index == protector) || (index == registration) || (object.mStackID != 0) ||
				mFrame.mScavengingSlots.Contains((.)index);
		}
		let hasProtector = protector >= 0;
		if (hasProtector)
		{
			// Next to the return address, then the arrays which could overwrite it, so that they cannot reach the other objects.
			if ((mFrame[protector].mStackID == 0) && !isLocalBlockUsed)
				PlaceObject(protector, ref offset, ref maxAlign);
			for (let layout in FrameObject.SSPLayout[?](.LargeArray, .SmallArray, .AddrOf))
			{
				for (int i < mFrame.IndexEnd)
				{
					if ((mFrame[i].mSSPLayout == layout) && !IsPlaced(i))
						PlaceObject(i, ref offset, ref maxAlign);
				}
			}
		}
		let objects = scope List<int32>();
		for (int i < mFrame.IndexEnd)
		{
			if (!IsPlaced(i) && (!hasProtector || (mFrame[i].mSSPLayout == .None)))
				objects.Add((.)i);
		}
		if (registration != WinEHFuncInfo.cNone)
			PlaceObject(registration, ref offset, ref maxAlign);
		if ((mFunc.OptLevel != .None) && mFunc.TargetMachine.mOptions.mStackSymbolOrdering)
			mLowering.OrderFrameObjects(mFunc, objects);
		for (let index in objects)
			PlaceObject(index, ref offset, ref maxAlign);

		if (!slotsFirst)
		{
			for (let slot in mFrame.mScavengingSlots)
				PlaceObject(slot, ref offset, ref maxAlign);
		}
		// Room for the arguments of calls, unless every call makes its own.
		if (mFrame.mAdjustsStack && mLowering.HasReservedCallFrame(mFunc))
			offset += (.)mFrame.MaxCallFrameSize;
		// Leaf functions only need the alignment of their objects.
		let align = (mFrame.mAdjustsStack || mFrame.mHasVariableSizedObjects || (mRegisterInfo.HasStackRealignment(mFunc) && (mFrame.IndexEnd != 0))) ?
			mLowering.mStackAlign : mLowering.TransientStackAlign;
		let unaligned = offset;
		offset = (.)MathExtras.AlignTo((.)offset, Math.Max(align, maxAlign));
		if (!slotsFirst)
		{
			for (let slot in mFrame.mScavengingSlots)
				mFrame[slot].mOffset -= offset - unaligned;
		}
		mFrame.mStackSize = (.)(offset - localAreaOffset);
	}

	// Prologue and epilogue

	void InsertPrologEpilogCode()
	{
		for (let block in mSaveBlocks)
			mLowering.EmitPrologue(mFunc, block);
		for (let block in mRestoreBlocks)
			mLowering.EmitEpilogue(mFunc, block);
		InsertZeroCallUsedRegs();
		for (let block in mSaveBlocks)
			mLowering.InlineStackProbe(mFunc, block);
		// This, when linked with a runtime with support for segmented stacks (libgcc is one), will result in allocating stack space in small chunks instead of one large
		// contiguous block.
		if (mFunc.ShouldSplitStack)
		{
			for (let block in mSaveBlocks)
				mLowering.AdjustForSegmentedStacks(mFunc, block);
		}
		// The approach is rather similar to that of segmented stacks, but it uses a different conditional check and another function for allocating more stack space.
		if (mFunc.mSource.mCallingConv == CallingConv.cHiPE)
		{
			for (let block in mSaveBlocks)
				mLowering.AdjustForHiPEPrologue(mFunc, block);
		}
	}

	/// Clears registers before the function returns if an attribute asks for that.
	void InsertZeroCallUsedRegs()
	{
		let attribute = mFunc.mSource.GetFnAttribute("zero-call-used-regs");
		if (attribute == null)
			return;
		ZeroRegsKind kind = .None;
		switch (attribute.mString)
		{
		case "skip": return;
		case "used-gpr-arg": kind = .OnlyUsed | .OnlyGPR | .OnlyArg;
		case "used-gpr": kind = .OnlyUsed | .OnlyGPR;
		case "used-arg": kind = .OnlyUsed | .OnlyArg;
		case "used": kind = .OnlyUsed;
		case "all-gpr-arg": kind = .OnlyGPR | .OnlyArg;
		case "all-gpr": kind = .OnlyGPR;
		case "all-arg": kind = .OnlyArg;
		case "all":
		default: Runtime.FatalError("zero-call-used-regs has an unknown value");
		}
		let onlyUsed = kind.HasFlag(.OnlyUsed);
		let count = mRegisterInfo.NumRegisters;
		let used = scope BitVector();
		used.Resize(count);
		if (onlyUsed)
		{
			for (let block in mFunc.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst.IsDebugInstr)
						continue;
					for (int i < inst.NumOperands)
					{
						if (inst[i].IsReg && (inst[i].Reg != .None) && !inst[i].IsImplicit)
							used.Add(inst[i].Reg.Physical);
					}
				}
			}
		}
		let liveIns = scope BitVector();
		liveIns.Resize(count);
		for (let liveIn in mFunc.FirstBlock.mLiveIns)
			liveIns.Add(liveIn.mRegister);
		let registers = scope BitVector();
		registers.Resize(count);
		for (int i = 1; i < count; i++)
		{
			let register = (MCRegister)i;
			if (!mFunc.mRegInfo.IsAllocatable(register) || mRegisterInfo.IsFixedRegister(mFunc, register) || (onlyUsed && !used[i]) ||
				(kind.HasFlag(.OnlyGPR) && !mRegisterInfo.IsGeneralPurposeRegister(mFunc, register)))
				continue;
			if (kind.HasFlag(.OnlyArg) && !(onlyUsed ? liveIns[i] : mRegisterInfo.IsArgumentRegister(mFunc, register)))
				continue;
			registers.Add(i);
		}
		void Keep(MCRegister register)
		{
			registers.Remove(register);
			for (let part in mRegisterInfo.SubRegs(register))
				registers.Remove(part);
			for (let around in mRegisterInfo.SuperRegs(register))
				registers.Remove(around);
		}
		// What the function returns stays, and what the return itself needs.
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.FirstTerminator; inst != null; inst = inst.NextBundle)
			{
				if (!inst.IsReturn && !block.IsReturnBlock)
					continue;
				for (int i < inst.NumOperands)
				{
					if (!inst[i].IsReg || (inst[i].Reg == .None))
						continue;
					let register = inst[i].Reg.Physical;
					// Upstream also takes the numbers of units for those of registers.
					if (inst.IsReturn)
					{
						for (let unit in mRegisterInfo.GetUnits(register))
							registers.Remove(unit.mUnit);
					}
					Keep(register);
				}
			}
		}
		for (let register in mRegisterInfo.GetCalleeSavedRegs(mFunc))
			Keep(register);
		for (let block in mFunc.Blocks)
		{
			if (block.IsReturnBlock)
				mLowering.EmitZeroCallUsedRegs(registers, block);
		}
	}

	// Frame indices

	/// Takes debug values of parameters from the start of a block. They come back in front of the prologue.
	static void StashEntryDebugValues(MachineBasicBlock block, List<MachineInstr> values)
	{
		let frameValues = scope List<MachineInstr>();
		for (let inst in block.Instructions)
		{
			if (!inst.IsDebugInstr)
				break;
			if (!inst.IsDebugValue || !((MDNode)inst.DebugVariable.Metadata).IsParameter)
				continue;
			// We can only emit valid locations for frame indices after the frame setup, so do not stash away them.
			let (start, end) = inst.DebugOperandRange;
			bool hasFrameIndex = false;
			for (int i = start; i < end; i++)
				hasFrameIndex |= inst[i].IsFrameIndex;
			if (hasFrameIndex)
			{
				frameValues.Add(inst);
				continue;
			}
			// See if the debug value overlaps with any preceding debug value that will not be stashed. Then we would reorder the values at reinsertion.
			bool overlaps = false;
			for (let other in frameValues)
			{
				overlaps |= (inst.DebugVariable.Metadata == other.DebugVariable.Metadata) &&
					DIExpr.FragmentsOverlap((MDNode)inst.DebugExpression.Metadata, (MDNode)other.DebugExpression.Metadata);
			}
			if (!overlaps)
				values.Add(inst);
		}
		for (let inst in values)
			block.Remove(inst);
	}

	/// Replaces the frame index of a debug value by a register and an offset. The index of a DBG_PHI stays.
	void ReplaceDebugFrameIndex(MachineInstr inst, int operand)
	{
		if (!inst.IsDebugValue)
			return;
		let index = inst[operand].Index;
		let offset = mLowering.GetFrameIndexReference(mFunc, index, let register);
		inst[operand].ChangeToRegister(.(register), .Debug);
		var expression = (MDNode)inst.DebugExpression.Metadata;
		let ops = scope List<uint64>();
		if (inst.IsNonListDebugValue)
		{
			// If we have a direct DBG_VALUE, and its location expression isn't currently complex, then adding an offset will morph it into a complex location
			// that is interpreted as being a memory address. This changes a pointer-valued variable to dereference that pointer, which is incorrect. Fix by
			// adding DW_OP_stack_value.
			let isValue = !inst.IsIndirectDebugValue && !DIExpr.IsComplex(expression);
			// If we have DBG_VALUE that is indirect and has a Implicit location expression need to insert a deref before prepending a Memory location
			// expression. Also after doing this we change the DBG_VALUE to be direct.
			if (inst.IsIndirectDebugValue && DIExpr.IsImplicit(expression))
			{
				expression = DIExpr.Prepend(expression, scope List<uint64>()..AddRange(scope uint64[](DIExpr.cDerefSize, (.)mFrame[index].mSize)), true);
				inst[1].ChangeToRegister(.None, .Debug);
			}
			DIExpr.AppendOffset(ops, offset);
			expression = DIExpr.Prepend(expression, ops, isValue);
		}
		else
		{
			DIExpr.AppendOffset(ops, offset);
			expression = DIExpr.AppendOpsToArg(expression, ops, (.)(operand - inst.DebugOperandRange.first), false);
		}
		inst.DebugExpression.Metadata = expression;
	}

	void ReplaceFrameIndices()
	{
		for (let block in mFunc.Blocks)
		{
			// How much calls that are being set up have changed the stack pointer.
			var adjustment = (int64)mLowering.AlignSPAdjust(block.mCallFrameSize);
			ReplaceFrameIndices(block, ref adjustment);
			block.mCallFrameSize = 0;
		}
	}

	void ReplaceFrameIndices(MachineBasicBlock block, ref int64 adjustment)
	{
		bool isInCall = false;
		var inst = block.mFirst;
		while (inst != null)
		{
			if (mInstrInfo.IsFrameInstr(inst))
			{
				isInCall = mInstrInfo.IsFrameSetup(inst);
				adjustment += mInstrInfo.GetSPAdjust(inst);
				inst = mLowering.EliminateCallFramePseudo(mFunc, block, inst);
				continue;
			}
			int index = 0;
			while ((index < inst.NumOperands) && !inst[index].IsFrameIndex)
				index++;
			if (index < inst.NumOperands)
			{
				if (inst.IsDebugInstr)
				{
					for (; index < inst.NumOperands; index++)
					{
						if (inst[index].IsFrameIndex)
							ReplaceDebugFrameIndex(inst, index);
					}
					inst = inst.NextBundle;
					continue;
				}
				if (inst.Opcode == TargetOpcode.STATEPOINT)
				{
					let offset = mLowering.GetFrameIndexReferencePreferSP(mFunc, inst[index].Index, let register);
					inst[index + 1].Imm = inst[index + 1].Imm + offset + adjustment;
					inst[index].ChangeToRegister(register, .None);
					continue;
				}
				// It can be replaced by others, which can have further indices.
				let previous = block.GetPrevious(inst);
				mRegisterInfo.EliminateFrameIndex(inst, adjustment, index);
				inst = (previous != null) ? previous.NextBundle : block.mFirst;
				continue;
			}
			// Pushes and the like. Without a call around them they belong to the prologue.
			if (isInCall)
				adjustment += mInstrInfo.GetSPAdjust(inst);
			inst = inst.NextBundle;
		}
	}
}
