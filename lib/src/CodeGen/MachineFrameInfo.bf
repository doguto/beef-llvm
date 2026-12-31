// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineFrameInfo.h and llvm/lib/CodeGen/MachineFrameInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Something in the stack frame.
struct FrameObject
{
	/// How it takes part in the protection against stack smashing.
	public enum SSPLayout : uint8
	{
		case None, LargeArray, SmallArray, AddrOf;
	}

	/// 0 for objects of variable size, cDead for objects that are gone.
	public int64 mSize;
	public uint64 mAlign = 1;
	/// Relative to the stack pointer before the call pushed the return address.
	public int64 mOffset;
	/// The alloca in IR, or null.
	public AllocaInst mAlloca;
	/// Nothing in the function writes it. Only for fixed objects.
	public bool mIsImmutable;
	/// Made for a spilled register.
	public bool mIsSpillSlot;
	public bool mIsStatepointSpillSlot;
	public bool mIsCalleeSaved;
	/// IR may have a pointer to it.
	public bool mIsAliased;
	/// Has its place in the block for local objects.
	public bool mIsPreAllocated;
	public bool mIsZExt;
	public bool mIsSExt;
	public SSPLayout mSSPLayout;
	/// The kind of stack, 0 for the usual one.
	public uint8 mStackID;

	public const int64 cDead = -1;
	public bool IsDead => mSize == cDead;
	public bool IsVariableSized => mSize == 0;
}

/// A register that the function must save.
struct CalleeSavedInfo
{
	public MCRegister mRegister;
	public int32 mFrameIndex;
	/// The register that it is copied to instead, or 0.
	public MCRegister mDestRegister;
	/// Whether the epilogue brings it back.
	public bool mIsRestored = true;

	public this(MCRegister register, int frameIndex = 0)
	{
		mRegister = register;
		mFrameIndex = (.)frameIndex;
		mDestRegister = 0;
	}
	public bool IsSpilledToReg => mDestRegister != 0;
}

/// A block with a prologue or an epilogue.
class SaveRestorePoint
{
	public MachineBasicBlock mBlock;
	/// The registers saved or restored there, if they are not the same everywhere.
	public List<CalleeSavedInfo> mRegisters = new .() ~ delete _;

	public this(MachineBasicBlock block)
	{
		mBlock = block;
	}
}

/// The stack frame of a function before it has a layout. Objects with fixed places, like arguments, have negative indices.
class MachineFrameInfo
{
	const uint64 cUnknownCallFrame = uint64.MaxValue;

	/// By -1 - index.
	List<FrameObject> mFixed = new .() ~ delete _;
	List<FrameObject> mObjects = new .() ~ delete _;
	/// On entry to a function.
	public readonly uint64 mStackAlign;
	/// Whether the stack pointer may be aligned more than on entry.
	public readonly bool mIsStackRealignable;
	/// Whether the function must align the stack pointer in any case.
	public readonly bool mIsForcedRealign;
	/// Largest alignment of any object.
	public uint64 mMaxAlign = 1;
	/// The stack pointer changes at run time, so that the frame has to be addressed another way.
	public bool mHasVariableSizedObjects;
	public bool mIsFrameAddressTaken;
	public bool mIsReturnAddressTaken;
	public bool mHasStackMap;
	public bool mHasPatchPoint;
	/// Calls, dynamic allocas or the like change the stack pointer.
	public bool mAdjustsStack;
	public bool mHasCalls;
	public bool mHasOpaqueSPAdjustment;
	public bool mHasCopyImplyingStackAdjustment;
	public bool mHasVAStart;
	public bool mHasMustTailInVarArgFunc;
	public bool mHasTailCall;
	/// Whether a function with split stacks has to check whether there is enough. Calls can be of functions without split stacks.
	public bool NeedsSplitStackPrologue => (mStackSize != 0) || mHasTailCall;
	/// Index of the slot with the stack protector's value, or -1.
	public int mStackProtectorIndex = -1;
	public int mFunctionContextIndex = -1;
	/// Slots in which a RegScavenger can save registers.
	public List<int32> mScavengingSlots = new .() ~ delete _;
	/// Of the final layout.
	public uint64 mStackSize;
	public int64 mOffsetAdjustment;
	public uint64 mUnsafeStackSize;
	uint64 mMaxCallFrame = cUnknownCallFrame;
	public uint32 mCVBytesOfCalleeSavedRegisters;
	public List<CalleeSavedInfo> mCalleeSaved = new .() ~ delete _;
	/// Whether mCalleeSaved is known, which it is once the prologue is made.
	public bool mIsCalleeSavedValid;
	/// Objects with a place in the block for local objects.
	public List<(int32 mIndex, int64 mOffset)> mLocalObjects = new .() ~ delete _;
	public int64 mLocalFrameSize;
	public uint64 mLocalFrameMaxAlign = 1;
	public bool mUseLocalStackAllocationBlock;
	/// Blocks that shrink wrapping chose for prologue and epilogues. Empty for the usual ones.
	public List<SaveRestorePoint> mSavePoints = new .() ~ DeleteContainerAndItems!(_);
	public List<SaveRestorePoint> mRestorePoints = new .() ~ DeleteContainerAndItems!(_);

	public this(uint64 stackAlign, bool isStackRealignable, bool isForcedRealign)
	{
		mStackAlign = stackAlign;
		mIsStackRealignable = isStackRealignable;
		mIsForcedRealign = isForcedRealign;
	}

	/// The first index, which is negative if there are fixed objects.
	public int IndexBegin => -mFixed.Count;
	public int IndexEnd => mObjects.Count;
	public int NumFixedObjects => mFixed.Count;
	public int NumObjects => mFixed.Count + mObjects.Count;
	public bool HasObjects => NumObjects != 0;
	public ref FrameObject this[int index]
	{
		get
		{
			if (index < 0)
				return ref mFixed[-1 - index];
			return ref mObjects[index];
		}
	}
	public static bool IsFixedIndex(int index) => index < 0;
	public bool IsValidIndex(int index) => (index >= IndexBegin) && (index < IndexEnd);
	/// Functions with tail calls may write to where their arguments came.
	public bool IsImmutable(int index) => (index < 0) && !mHasTailCall && this[index].mIsImmutable;

	public void EnsureMaxAlign(uint64 align)
	{
		if (!mIsStackRealignable)
			Runtime.Assert(align <= mStackAlign, "the stack cannot be aligned that much");
		mMaxAlign = Math.Max(mMaxAlign, align);
	}

	uint64 Clamp(uint64 align) => mIsStackRealignable ? align : Math.Min(align, mStackAlign);

	/// Only the usual stack has an influence on the alignment of the frame.
	public static bool ContributesToMaxAlign(uint8 stackID) => (stackID == 0) || (stackID == 2);

	public int CreateObject(int64 size, uint64 align, bool isSpillSlot = false, AllocaInst alloca = null, uint8 stackID = 0)
	{
		let clamped = Clamp(align);
		mObjects.Add(.() { mSize = size, mAlign = clamped, mIsSpillSlot = isSpillSlot, mAlloca = alloca, mIsAliased = !isSpillSlot, mStackID = stackID });
		if (ContributesToMaxAlign(stackID))
			EnsureMaxAlign(clamped);
		return mObjects.Count - 1;
	}
	public int CreateSpillObject(int64 size, uint64 align) => CreateObject(size, align, true);

	public int CreateVariableSizedObject(uint64 align, AllocaInst alloca)
	{
		mHasVariableSizedObjects = true;
		return CreateObject(0, align, false, alloca);
	}

	/// An object the caller put at an offset from the stack pointer before the call.
	public int CreateFixedObject(int64 size, int64 offset, bool isImmutable, bool isAliased = false, bool isSpillSlot = false)
	{
		// The alignment follows from the place.
		let known = (mIsForcedRealign ? 1 : mStackAlign) | (uint64)offset;
		let align = Clamp(known & (0 &- known));
		mFixed.Add(.() { mSize = size, mAlign = align, mOffset = offset, mIsImmutable = isImmutable, mIsAliased = isAliased, mIsSpillSlot = isSpillSlot });
		return -mFixed.Count;
	}
	public int CreateFixedSpillObject(int64 size, int64 offset, bool isImmutable = false) => CreateFixedObject(size, offset, isImmutable, false, true);

	public void RemoveObject(int index) => this[index].mSize = FrameObject.cDead;

	public void SetObjectAlign(int index, uint64 align)
	{
		this[index].mAlign = align;
		if (ContributesToMaxAlign(this[index].mStackID))
			EnsureMaxAlign(align);
	}

	/// Largest space needed for the arguments of a call. Setting it also makes it known.
	public uint64 MaxCallFrameSize
	{
		get
		{
			Runtime.Assert(IsMaxCallFrameSizeKnown, "the size of the call frames is not known yet");
			return mMaxCallFrame;
		}
		set => mMaxCallFrame = value;
	}
	public bool IsMaxCallFrameSizeKnown => mMaxCallFrame != cUnknownCallFrame;

	/// Finds the largest call frame, and all instructions that set up and destroy one if there is a list for them.
	public void ComputeMaxCallFrameSize(MachineFunction func, List<MachineInstr> instructions = null)
	{
		let instrInfo = func.mInstrInfo;
		mMaxCallFrame = 0;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!instrInfo.IsFrameInstr(inst))
					continue;
				mMaxCallFrame = Math.Max(mMaxCallFrame, (uint64)instrInfo.GetFrameSize(inst));
				if (instructions != null)
					instructions.Add(inst);
			}
		}
	}

	public bool ShouldRealignStack => (mMaxAlign > mStackAlign) || mIsForcedRealign;

	/// Callee-saved registers that the function does not save, which means that they still have the values of the caller.
	public void GetPristineRegs(MachineFunction func, BitVector registers)
	{
		let registerInfo = func.mRegisterInfo;
		registers.Resize(registerInfo.NumRegisters);
		registers.Clear();
		if (!mIsCalleeSavedValid)
			return;
		for (let register in func.mRegInfo.CalleeSavedRegs)
			registers.Add(register);
		for (let info in mCalleeSaved)
		{
			registers.Remove(info.mRegister);
			for (let part in registerInfo.SubRegs(info.mRegister))
				registers.Remove(part);
		}
	}

	/// The size of the frame before spill slots and padding are known.
	public uint64 EstimateStackSize(MachineFunction func)
	{
		let lowering = func.mFrameLowering;
		var maxAlign = mMaxAlign;
		int64 offset = 0;
		for (let object in mFixed)
		{
			if (object.mStackID == 0)
				offset = Math.Max(offset, -object.mOffset);
		}
		for (let object in mObjects)
		{
			if (object.IsDead || (object.mStackID != 0))
				continue;
			offset = (.)MathExtras.AlignTo((uint64)(offset + object.mSize), object.mAlign);
			maxAlign = Math.Max(maxAlign, object.mAlign);
		}
		if (mAdjustsStack && lowering.HasReservedCallFrame(func))
			offset += (.)MaxCallFrameSize;
		let align = (mAdjustsStack || mHasVariableSizedObjects || (func.mRegisterInfo.HasStackRealignment(func) && (IndexEnd != 0))) ?
			lowering.mStackAlign : lowering.TransientStackAlign;
		return MathExtras.AlignTo((.)offset, Math.Max(align, maxAlign));
	}
}
