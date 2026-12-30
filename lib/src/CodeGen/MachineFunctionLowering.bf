// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/{MachineFunction,MachineFrameInfo,MachineBasicBlock}.h (what lowering to a SelectionDAG does with them)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension MachineBasicBlock
{
	/// Of mSuccessors, by index. Empty if they are not known.
	public List<BranchProbability> mSuccessorProbabilities = new .() ~ delete _;

	public void AddSuccessor(MachineBasicBlock block, BranchProbability probability)
	{
		let index = mSuccessors.IndexOf(block);
		if (index >= 0)
		{
			if ((index < mSuccessorProbabilities.Count) && !mSuccessorProbabilities[index].IsUnknown && !probability.IsUnknown)
				mSuccessorProbabilities[index] = mSuccessorProbabilities[index] + probability;
			return;
		}
		if (mSuccessorProbabilities.Count == mSuccessors.Count)
			mSuccessorProbabilities.Add(probability);
		AddSuccessor(block);
	}

	public void NormalizeProbabilities() => BranchProbability.Normalize(mSuccessorProbabilities);

	/// Takes the successors of a block that was split, together with their PHI nodes.
	public void TransferSuccessorsAndUpdatePHIs(MachineBasicBlock from)
	{
		for (let successor in from.mSuccessors)
		{
			AddSuccessor(successor, (@successor.Index < from.mSuccessorProbabilities.Count) ? from.mSuccessorProbabilities[@successor.Index] : .Unknown);
			successor.mPredecessors.Remove(from);
			for (let inst in successor.Instructions)
			{
				if (inst.Opcode != MachineFunction.cPHI)
					break;
				for (var operand in ref inst.mOperands)
				{
					if ((operand.mKind == .Block) && (operand.Block == from))
						operand.mObject = this;
				}
			}
		}
		from.mSuccessors.Clear();
		from.mSuccessorProbabilities.Clear();
	}
}

extension MachineFunction
{
	/// Every target has these with the same numbers.
	public const int cPHI = 0;
	public const int cEHLabel = 4;

	public DataLayout DataLayout => mSource.mModule.mDataLayout;

	// Blocks

	/// A block without a place in the function. InsertBlock has to follow.
	public MachineBasicBlock CreateBlock(BasicBlock source = null)
	{
		let block = new MachineBasicBlock();
		block.mFunc = this;
		block.mSource = source;
		return block;
	}

	public void InsertBlockAfter(MachineBasicBlock block, MachineBasicBlock after) => mBlocks.Insert(mBlocks.IndexOf(after) + 1, block);

	/// The block that follows in the order of the function, or null.
	public MachineBasicBlock BlockAfter(MachineBasicBlock block)
	{
		let index = mBlocks.IndexOf(block) + 1;
		return (index < mBlocks.Count) ? mBlocks[index] : null;
	}

	public MachineInstr BuildPHI(MachineBasicBlock block, Register register)
	{
		let phi = new MachineInstr(mInstrInfo.Get(cPHI));
		phi.Def(register);
		block.Insert(phi);
		return phi;
	}

	public static void AddIncoming(MachineInstr phi, Register register, MachineBasicBlock block) => phi.Use(register).Add(.Block(block));

	public void BuildEHLabel(MachineBasicBlock block, MCSymbol label)
	{
		let inst = new MachineInstr(mInstrInfo.Get(cEHLabel));
		inst.Add(.Symbol(label));
		block.Insert(inst);
	}

	public int CreateJumpTableIndex(List<MachineBasicBlock> blocks)
	{
		mJumpTables.Add(new .(blocks.GetEnumerator()));
		return mJumpTables.Count - 1;
	}

	// Registers

	/// Physical registers with a value on entry and the virtual ones that get it.
	public List<(MCRegister physical, Register register)> mEntryLiveIns = new .() ~ delete _;

	/// Masks made for calls, by the registers they were made from.
	public List<(Span<MCRegister> registers, uint8* mask)> mRegisterMasks = new .() ~ delete _;

	public Register AddLiveIn(MCRegister physical, MCRegisterClass regClass)
	{
		for (let known in mEntryLiveIns)
		{
			if (known.physical == physical)
				return known.register;
		}
		let register = CreateVirtual(regClass);
		mEntryLiveIns.Add((physical, register));
		return register;
	}

	// The frame

	public bool mIsFrameAddressTaken, mIsReturnAddressTaken, mHasStackMap, mHasPatchPoint, mHasOpaqueSPAdjustment, mHasCopyImplyingStackAdjustment;
	public bool mHasVAStart, mHasMustTailInVarArgFunc, mHasTailCall, mExposesReturnsTwice, mHasInlineAsm, mHasFakeUses;
	public int mStackProtectorIndex = -1;
	/// The largest alignment of an object.
	public uint64 mMaxAlign = 1;

	/// Whether the place of an object is given by the calling convention.
	public bool IsFixedObject(int frameIndex) => mFrameObjects[frameIndex].mIsFixed;
	public uint64 GetObjectAlign(int frameIndex) => mFrameObjects[frameIndex].mAlign;
	public int64 GetObjectSize(int frameIndex) => mFrameObjects[frameIndex].mSize;
	public int64 GetObjectOffset(int frameIndex) => mFrameObjects[frameIndex].mOffset;
	public void EnsureMaxAlign(uint64 alignment) => mMaxAlign = Math.Max(mMaxAlign, alignment);
	public void SetObjectAlign(int frameIndex, uint64 alignment)
	{
		mFrameObjects[frameIndex].mAlign = alignment;
		EnsureMaxAlign(alignment);
	}
	public void SetObjectExtension(int frameIndex, bool isZExt, bool isSExt)
	{
	}

	/// For an alloca, or for a temporary if that is null.
	public int CreateStackObject(int64 size, uint64 alignment, AllocaInst alloca = null)
	{
		let index = CreateFrameObject(size, alignment);
		mFrameObjects[index].mIsAliased = true;
		EnsureMaxAlign(alignment);
		return index;
	}

	public int CreateFixedObject(int64 size, int64 offset, bool isImmutable, bool isAliased = false)
	{
		let index = CreateFixedObject(size, offset);
		mFrameObjects[index].mIsImmutable = isImmutable;
		mFrameObjects[index].mIsAliased = isAliased;
		// What is known about the stack pointer on entry holds here too.
		mFrameObjects[index].mAlign = MathExtras.CommonAlignment(DataLayout.mStackAlign, (uint64)offset);
		return index;
	}

	public void CreateVariableSizedObject(uint64 alignment, AllocaInst alloca)
	{
		mHasVariableSizedObjects = true;
		EnsureMaxAlign(alignment);
	}

	/// Whether the prologue will align the stack more than callers do.
	public bool HasStackRealignment => mIsStackRealignable &&
		((mMaxAlign > DataLayout.mStackAlign) || mSource.HasFnAttribute(.StackAlignment) || mSource.HasFnAttribute("stackrealign"));
}
